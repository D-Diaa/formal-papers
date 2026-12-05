/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HermitianManifold.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Complex

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import all PaperLib.Geometry.Complex.HermitianForm
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Strict Separation Witnesses and the Punctured-`ℂ²` Hopf SKT and LCK Metric

Constructs explicit smooth separating witnesses under standard Lean axioms on `ℂ × ℂ` (`n = 2`),
`ℂ × (ℂ × ℂ)` (`n = 3`), and `(ℂ × ℂ) \ {0}` (`n = 2`), proving strictness of every inclusion in
`IsKahler ⊊ IsBalanced ⊊ IsGauduchon ⊊ IsHermitian` and exhibiting simultaneous strong Kähler with
torsion (`IsSKT`) and locally conformally Kähler (`IsLCKWith`) non-Kähler geometry:

1. **`IsGauduchon ⊊ IsHermitian` (`ℂ × ℂ`)**: `(1 + |z₁|²)(dx₁ ∧ dy₁ + dx₂ ∧ dy₂)` is Hermitian
   everywhere yet fails `d d^c σ = 0`.
2. **`IsBalanced ⊊ IsSKT = IsGauduchon` (`ℂ × ℂ`)**:
   `4 ω_std + Re(∂(cos(Re z₂) d z̄₁))` is SKT and Gauduchon yet neither balanced nor Kähler.
3. **`IsKahler ⊊ IsBalanced` (`ℂ × (ℂ × ℂ)`)**: `u⁻¹ ω₁ + u ω₂ + u ω₃` (`u = 2 + sin(Re z₂)`) is
   balanced and Gauduchon (`d(σ²) = 0`) while `dσ ≠ 0`.
4. **Punctured-`ℂ²` Hopf SKT & LCK metric (`(ℂ × ℂ) \ {0}`)**: `hopfTwoForm` (`(|z₁|² + |z₂|²)⁻¹`)
   is Hermitian, LCK with Lee `1`-form `-du`, SKT, and Gauduchon (`Δ(|z|⁻²) = 0` in `ℝ⁴`), yet
   neither balanced nor Kähler.

## Main declarations

- `HermitianManifold.isKahler_complexTwoSpaceStdKahlerForm`,
  `HermitianManifold.not_isGauduchon_complexTwoSpaceNonKahlerHermitianForm`,
  `HermitianManifold.complexTwoSpaceAeppliPerturbation`,
  `HermitianManifold.complexTwoSpaceGauduchonNotKahlerForm`,
  `HermitianManifold.complexThreeSpaceWeight`, `HermitianManifold.complexThreeSpaceInvWeight`,
  `HermitianManifold.complexThreeSpaceBalancedNotKahlerForm`,
  `HermitianManifold.isGauduchon_and_not_isBalanced_complexTwoSpaceGauduchonNotKahlerForm`,
  `HermitianManifold.isSKT_and_not_isBalanced_complexTwoSpaceGauduchonNotKahlerForm`,
  `HermitianManifold.isBalanced_and_not_isKahler_complexThreeSpaceBalancedNotKahlerForm`
- `HermitianManifold.hopfPuncturedSurface`, `HermitianManifold.hopfLogNormSq`,
  `HermitianManifold.hopfTwoForm`, `HermitianManifold.isLCKWith_hopfTwoForm`,
  `HermitianManifold.isHermitian_hopfTwoForm`, `HermitianManifold.not_isKahler_hopfTwoForm`,
  `HermitianManifold.not_isBalanced_hopfTwoForm`, `HermitianManifold.isSKT_hopfTwoForm`,
  `HermitianManifold.isGauduchon_hopfTwoForm`,
  `HermitianManifold.isSKT_and_isLCKWith_and_not_isKahler_hopfTwoForm`
-/

public section
noncomputable section

open Bundle Module Set TauCeti TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold Topology

namespace HermitianManifold

open SmoothAlmostComplexStructure

private abbrev clmRe₁ : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private abbrev clmIm₁ : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private abbrev clmRe₂ : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private abbrev clmIm₂ : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem clmRe₁_apply (w : ℂ × ℂ) : clmRe₁ w = w.1.re := rfl

private theorem clmIm₁_apply (w : ℂ × ℂ) : clmIm₁ w = w.1.im := rfl

private theorem clmRe₂_apply (w : ℂ × ℂ) : clmRe₂ w = w.2.re := rfl

private theorem clmIm₂_apply (w : ℂ × ℂ) : clmIm₂ w = w.2.im := rfl

private theorem fromTangentSpace_ofComplexManifold_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (p : V) (v : TangentSpace 𝓘(ℝ, V) p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p (ofComplexManifold V V p v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) p v :=
  (NormedSpace.fromTangentSpace_apply p _).trans
    ((ofComplexManifold_apply (E := V) (M := V) p v).trans
      (congrArg (Complex.I • ·) (NormedSpace.fromTangentSpace_apply p v).symm))

private theorem normSq_fst_add_normSq_snd_pos {u : ℂ × ℂ} (hu : u ≠ 0) :
    0 < Complex.normSq u.1 + Complex.normSq u.2 := by
  rcases not_and_or.mp (mt Prod.ext_iff.mpr hu) with h1 | h2
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h2)

private theorem isClosed_mpullback_complexPlaneKahlerForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : V → ℂ} (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g) :
    (SmoothForm.mpullback g hg complexPlaneKahlerForm).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp isKahler_complexPlaneKahlerForm.isClosed,
    LinearMap.map_zero]

/-! ### 1. Strict Hierarchy Separation Witnesses on `ℂ × ℂ` and `ℂ × (ℂ × ℂ)` -/

private theorem eval₂_funSMul_mpullback_complexPlaneKahlerForm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : V → ℂ}
    (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g) (L : V →L[ℝ] ℂ) (hL : ∀ x, HasFDerivAt g L x)
    (f : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯) (p : V) (v w : TangentSpace 𝓘(ℝ, V) p) :
    SmoothBundleForm.eval₂
      (SmoothForm.funSMulₗ f (SmoothForm.mpullback g hg complexPlaneKahlerForm)) p v w =
      f p * ((L (NormedSpace.fromTangentSpace p v)).re *
          (L (NormedSpace.fromTangentSpace p w)).im -
        (L (NormedSpace.fromTangentSpace p v)).im *
          (L (NormedSpace.fromTangentSpace p w)).re) := by
  have hmf (u : TangentSpace 𝓘(ℝ, V) p) :
      NormedSpace.fromTangentSpace (g p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) g p u) =
        L (NormedSpace.fromTangentSpace p u) := by
    rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_eq_fderiv, (hL p).fderiv]; rfl
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply,
    SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂, hmf, hmf]

private theorem extDeriv_twoForm_apply_of_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V} (hd : DifferentiableAt ℝ Ω x)
    {e₁ e₂ e₃ : V} (h13 : ∀ q, Ω q ![e₁, e₃] = 0) (h12 : ∀ q, Ω q ![e₁, e₂] = 0) :
    extDeriv Ω x ![e₁, e₂, e₃] = fderiv ℝ (fun q ↦ Ω q ![e₂, e₃]) x e₁ := by
  have hd_eq := extDeriv_apply hd ![e₁, e₂, e₃]
  have h₀ : Fin.removeNth 0 ![e₁, e₂, e₃] = ![e₂, e₃] := by funext i; fin_cases i <;> rfl
  have h₁ : Fin.removeNth 1 ![e₁, e₂, e₃] = ![e₁, e₃] := by funext i; fin_cases i <;> rfl
  have h₂ : Fin.removeNth 2 ![e₁, e₂, e₃] = ![e₁, e₂] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, h₀, h₁, h₂] at hd_eq
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two,
    Even.neg_pow, one_pow, one_smul, neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd_eq
  have hc13 : (fun q ↦ Ω q ![e₁, e₃]) = Function.const V 0 := funext h13
  have hc12 : (fun q ↦ Ω q ![e₁, e₂]) = Function.const V 0 := funext h12
  rw [hc13, hc12, fderiv_const] at hd_eq; simpa using hd_eq

private def twoSpaceMulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℂ ℂ).bilinearRestrictScalars ℝ

private theorem mapCoeff_ofReal_funSMul_eq_wedgeWith
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ M]
    (φ : C^∞⟮𝓘(ℝ, ℂ × ℂ), M; 𝓘(ℝ, ℝ), ℝ⟯) (σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) M) :
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ φ σ) =
      SmoothForm.wedgeWith twoSpaceMulCLM
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))
        (SmoothForm.mapCoeff Complex.ofRealCLM σ) := by
  ext p v
  have hφ0 : (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)).1 =
      RoughForm.ofFunction 𝓘(ℝ, ℂ × ℂ) (fun q ↦ (φ q : ℂ)) := by
    ext q u; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    SmoothForm.coe_wedgeWith, hφ0, RoughForm.wedgeWith_flip, RoughForm.wedgeWith_apply_zero_right]
  simp only [twoSpaceMulCLM, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    RoughForm.ofFunction_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearRestrictScalars_apply_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, Complex.ofReal_mul, zero_mul, pow_zero, one_smul]
  congr 2

private theorem wedgeWith_neg_I_mapCoeff_ofReal_eq_zero_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ M]
    (α σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) M) :
    SmoothForm.wedgeWith twoSpaceMulCLM
      ((-Complex.I) • SmoothForm.mapCoeff Complex.ofRealCLM α)
      (SmoothForm.mapCoeff Complex.ofRealCLM σ) = 0 ↔ SmoothForm.wedge α σ = 0 := by
  have hμ₁ (c a b : ℂ) : twoSpaceMulCLM (c • a) b = c • twoSpaceMulCLM a b := by
    simp [twoSpaceMulCLM, mul_assoc]
  have hpoint (p : M) (v : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      (SmoothForm.wedgeWith twoSpaceMulCLM ((-Complex.I) • SmoothForm.mapCoeff Complex.ofRealCLM α)
        (SmoothForm.mapCoeff Complex.ofRealCLM σ)).1 p v =
      (-Complex.I) * (((SmoothForm.wedge α σ).1 p v : ℝ) : ℂ) := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', SmoothForm.smul_toRoughForm,
      Pi.smul_apply, ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _
        (hμ₁ (-Complex.I)), ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.pairedWedge_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', ContinuousAlternatingMap.pairedWedge_apply, smul_eq_mul]
    congr 1
    rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun perm _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with hp | hp <;>
      simp [hp, twoSpaceMulCLM, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  constructor
  · intro h0; ext p v
    have hpv := congrArg (fun γ : SmoothForm 𝓘(ℝ, ℂ × ℂ) M ℂ 4 ↦ γ.1 p v) h0
    rw [hpoint p v, show (0 : SmoothForm 𝓘(ℝ, ℂ × ℂ) M ℂ 4).1 p v = 0 from rfl,
      mul_eq_zero] at hpv
    exact Complex.ofReal_eq_zero.mp (hpv.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  · intro h0; ext p v
    have hpv := congrArg (fun γ : SmoothForm 𝓘(ℝ, ℂ × ℂ) M ℝ 4 ↦ γ.1 p v) h0
    rw [show (0 : SmoothForm 𝓘(ℝ, ℂ × ℂ) M ℝ 4).1 p v = 0 from rfl] at hpv
    change (SmoothForm.wedgeWith twoSpaceMulCLM _ _).1 p v = 0
    rw [hpoint p v, hpv, Complex.ofReal_zero, mul_zero]

private theorem del_delBar_mapCoeff_funSMul_eq_zero_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ M]
    (φ : C^∞⟮𝓘(ℝ, ℂ × ℂ), M; 𝓘(ℝ, ℝ), ℝ⟯) {σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) M}
    (hσ_closed : σ.IsClosed) (hσ_r11 : σ.IsRealOneOne (ℂ × ℂ)) :
    (ofComplexManifold (ℂ × ℂ) M).del
      ((ofComplexManifold (ℂ × ℂ) M).delBar
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ φ σ))) = 0 ↔
      SmoothForm.wedge (realIDelDelBar (ℂ × ℂ) φ) σ = 0 := by
  have hμ₁ (c a b : ℂ) : twoSpaceMulCLM (c • a) b = c • twoSpaceMulCLM a b := by
    simp [twoSpaceMulCLM, mul_assoc]
  have hμ₂ (c a b : ℂ) : twoSpaceMulCLM a (c • b) = c • twoSpaceMulCLM a b := by
    simp [twoSpaceMulCLM, mul_left_comm]
  have hσ_type : (SmoothForm.mapCoeff Complex.ofRealCLM σ).IsOfType
      (ofComplexManifold (ℂ × ℂ) M) 1 1 :=
    SmoothTwoForm.isRealOneOne_iff_isOfType_one_one.mp hσ_r11
  have hσ_d0 : mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 2 (SmoothForm.mapCoeff Complex.ofRealCLM σ) = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mp hσ_closed, LinearMap.map_zero]
  have hσ_del0 : (ofComplexManifold (ℂ × ℂ) M).del (SmoothForm.mapCoeff Complex.ofRealCLM σ) = 0 :=
    by rw [hσ_type.del_eq, hσ_d0, LinearMap.map_zero]
  have hσ_delBar0 :
      (ofComplexManifold (ℂ × ℂ) M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ) = 0 := by
    rw [hσ_type.delBar_eq, hσ_d0, LinearMap.map_zero]
  have hcast_id {d : ℕ} (α : SmoothForm 𝓘(ℝ, ℂ × ℂ) M ℂ d) (hc : d = d) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, ℂ × ℂ) M ℂ q) hc α = α := rfl
  have hdd_eq : (ofComplexManifold (ℂ × ℂ) M).del ((ofComplexManifold (ℂ × ℂ) M).delBar
      (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) =
      (-Complex.I) • SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar (ℂ × ℂ) φ) := by
    rw [mapCoeff_ofReal_realIDelDelBar φ, ← smul_assoc, smul_eq_mul]; simp
  let φC := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)
  let σC := SmoothForm.mapCoeff Complex.ofRealCLM σ
  rw [mapCoeff_ofReal_funSMul_eq_wedgeWith,
    (ofComplexManifold (ℂ × ℂ) M).delBar_wedgeWith hμ₁ hμ₂ φC σC, hcast_id, hcast_id, hσ_delBar0,
    LinearMap.map_zero, smul_zero, add_zero,
    (ofComplexManifold (ℂ × ℂ) M).del_wedgeWith hμ₁ hμ₂ _ σC, hcast_id, hcast_id, hσ_del0,
    LinearMap.map_zero, smul_zero, add_zero, hdd_eq]
  exact wedgeWith_neg_I_mapCoeff_ofReal_eq_zero_iff (realIDelDelBar (ℂ × ℂ) φ) σ

private theorem realIDelDelBar_complexPlaneNegNormSq_zero :
    (realIDelDelBar ℂ complexPlaneNegNormSq).1 (0 : ℂ) ![(1 : ℂ), Complex.I] = -2 := by
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ complexPlaneNegNormSq).1
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1
      (realHalfDC ℂ complexPlaneNegNormSq).isSmoothForm).differentiable (by simp)
  have hcoord (u y : ℂ) : Θ y (fun _ ↦ u) = y.im * u.re - y.re * u.im := by
    have hv : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ) y)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u] := by
      ext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) y u).symm
    change (realHalfDC ℂ complexPlaneNegNormSq).1 y (fun _ ↦ u) = _
    rw [hv, realHalfDC_apply, mvfderiv_eq_fderiv_apply, funext complexPlaneNegNormSq_apply]
    have hvI' : ofComplexManifold ℂ ℂ y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Complex.I * u) := by
      refine (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective ?_
      rw [fromTangentSpace_ofComplexManifold_apply,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply, smul_eq_mul]
    have hd1 : HasFDerivAt (fun w : ℂ ↦ -(w.re * w.re + w.im * w.im))
        (-((y.re • Complex.reCLM + y.re • Complex.reCLM) +
          (y.im • Complex.imCLM + y.im • Complex.imCLM))) y :=
      (((Complex.reCLM.hasFDerivAt (x := y)).fun_mul (Complex.reCLM.hasFDerivAt (x := y))).add
        ((Complex.imCLM.hasFDerivAt (x := y)).fun_mul
          (Complex.imCLM.hasFDerivAt (x := y)))).neg
    rw [hvI', NormedSpace.fromTangentSpace_symm_apply, hd1.fderiv]
    simp only [_root_.neg_apply, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]; ring
  rw [coe_realIDelDelBar]
  refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![(1 : ℂ), Complex.I])
    (mextDeriv_eq_extDeriv (realHalfDC ℂ complexPlaneNegNormSq).1 (0 : ℂ))).trans
    (extDeriv_apply_pair_of_differentiableAt (hdΘ (0 : ℂ)) (1 : ℂ) Complex.I)).trans ?_
  have h1 : (fun y : ℂ ↦ Θ y fun _ ↦ Complex.I) = -Complex.reCLM := by funext y; simp [hcoord]
  have h2 : (fun y : ℂ ↦ Θ y fun _ ↦ (1 : ℂ)) = Complex.imCLM := by funext y; simp [hcoord]
  rw [h1, h2, ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).neg).fderiv,
    (Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).fderiv]; simp; norm_num

private theorem complexTwoSpaceStdKahlerForm_eval₂ (p : ℂ × ℂ)
    (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    complexTwoSpaceStdKahlerForm.eval₂ p v w =
      ((NormedSpace.fromTangentSpace p v).1.re * (NormedSpace.fromTangentSpace p w).1.im -
        (NormedSpace.fromTangentSpace p v).1.im * (NormedSpace.fromTangentSpace p w).1.re) +
      ((NormedSpace.fromTangentSpace p v).2.re * (NormedSpace.fromTangentSpace p w).2.im -
        (NormedSpace.fromTangentSpace p v).2.im * (NormedSpace.fromTangentSpace p w).2.re) := by
  have h1 := eval₂_funSMul_mpullback_complexPlaneKahlerForm contDiff_fst.contMDiff
    (ContinuousLinearMap.fst ℝ ℂ ℂ) (fun _ ↦ hasFDerivAt_fst) 1 p v w
  have h2 := eval₂_funSMul_mpullback_complexPlaneKahlerForm contDiff_snd.contMDiff
    (ContinuousLinearMap.snd ℝ ℂ ℂ) (fun _ ↦ hasFDerivAt_snd) 1 p v w
  have hdef : complexTwoSpaceStdKahlerForm =
      SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
        SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm := rfl
  have heq : complexTwoSpaceStdKahlerForm =
      SmoothForm.funSMulₗ 1 (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
        complexPlaneKahlerForm) +
      SmoothForm.funSMulₗ 1 (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff
        complexPlaneKahlerForm) := by
    ext q u; rw [hdef]; simp [SmoothForm.coe_funSMulₗ]
  rw [heq, SmoothBundleForm.eval₂_add, h1, h2]; simp

/-- Standard Euclidean form `TauCeti.complexTwoSpaceStdKahlerForm` is Kähler on `ℂ × ℂ`. -/
theorem isKahler_complexTwoSpaceStdKahlerForm :
    complexTwoSpaceStdKahlerForm.IsKahler (ℂ × ℂ) := by
  have hdef : complexTwoSpaceStdKahlerForm =
      SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
        SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm := rfl
  have hclosed : complexTwoSpaceStdKahlerForm.IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, hdef, map_add,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (isClosed_mpullback_complexPlaneKahlerForm contDiff_fst.contMDiff),
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (isClosed_mpullback_complexPlaneKahlerForm contDiff_snd.contMDiff), add_zero]
  have hinv : complexTwoSpaceStdKahlerForm.IsRealOneOne (ℂ × ℂ) := by
    rw [hdef]
    exact (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
      (contDiff_fst (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne).add
      (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
        (contDiff_snd (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne)
  refine SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian.mpr
    ⟨hclosed, SmoothTwoForm.isHermitian_iff.mpr
      ⟨SmoothTwoForm.isRealOneOne_iff.mp hinv, SmoothTwoForm.tames_iff.mpr fun p v hv ↦ ?_⟩⟩
  let u : ℂ × ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p v
  have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    (h0.trans (map_zero _).symm))
  rw [complexTwoSpaceStdKahlerForm_eval₂, fromTangentSpace_ofComplexManifold_apply]
  change (u.1.re * (Complex.I * u.1).im - u.1.im * (Complex.I * u.1).re) +
    (u.2.re * (Complex.I * u.2).im - u.2.im * (Complex.I * u.2).re) > 0
  have hsq := normSq_fst_add_normSq_snd_pos hu
  rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]; linarith

private def twoSpaceOmega1 : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm

private def twoSpaceOmega2 : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm

private def twoSpaceNormSqFst : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  -(complexPlaneNegNormSq.comp ⟨Prod.fst, contDiff_fst.contMDiff⟩)

private theorem twoSpaceNormSqFst_apply (p : ℂ × ℂ) :
    twoSpaceNormSqFst p = p.1.re * p.1.re + p.1.im * p.1.im := by
  change -(complexPlaneNegNormSq p.1) = _; rw [complexPlaneNegNormSq_apply, _root_.neg_neg]

private def twoSpaceWeightPlane : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ 1 + (z.re * z.re + z.im * z.im),
    (contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))).contMDiff⟩

private theorem twoSpaceHermitianNotGauduchon_split :
    complexTwoSpaceNonKahlerHermitianForm =
      SmoothForm.funSMulₗ complexTwoSpaceWeight twoSpaceOmega1 +
        (twoSpaceOmega2 + SmoothForm.funSMulₗ twoSpaceNormSqFst twoSpaceOmega2) := by
  have hdef : complexTwoSpaceNonKahlerHermitianForm =
      SmoothForm.funSMulₗ complexTwoSpaceWeight complexTwoSpaceStdKahlerForm := rfl
  have heuc : complexTwoSpaceStdKahlerForm = twoSpaceOmega1 + twoSpaceOmega2 := rfl
  rw [hdef, heuc]; ext p v
  simp only [SmoothForm.coe_funSMulₗ, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul,
    complexTwoSpaceWeight_apply, twoSpaceNormSqFst_apply]; ring

private theorem twoSpaceNormSqFst_pull_dd :
    realIDelDelBar (ℂ × ℂ) twoSpaceNormSqFst =
      -SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
        (realIDelDelBar ℂ complexPlaneNegNormSq) := by
  let J := ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)
  dsimp only [twoSpaceNormSqFst]; rw [LinearMap.map_neg]; congr 1
  let fstMap : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨Prod.fst, contDiff_fst.contMDiff⟩
  have hC : SmoothForm.mapCoeff Complex.ofRealCLM
      (realIDelDelBar (ℂ × ℂ) (complexPlaneNegNormSq.comp fstMap)) =
      SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
        (realIDelDelBar ℂ complexPlaneNegNormSq)) := by
    have hfJ : IsPseudoholomorphic J (ofComplexManifold ℂ ℂ) Prod.fst :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr
        (((contDiff_fst (𝕜 := ℂ)).contMDiff (n := ∞)).mdifferentiable (by simp))
    have h0_pull : SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.ofFunction (complexPlaneNegNormSq.comp fstMap)) =
        SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff (SmoothForm.mapCoeff
          Complex.ofRealCLM (SmoothForm.ofFunction complexPlaneNegNormSq)) := by
      ext p v; simp only [SmoothForm.mpullback_apply, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl
    rw [mapCoeff_ofReal_realIDelDelBar, h0_pull,
      ← J.mpullback_delBar contDiff_fst.contMDiff hfJ, ← J.mpullback_del contDiff_fst.contMDiff hfJ,
      ← SmoothForm.mpullback_smul, ← mapCoeff_ofReal_realIDelDelBar, SmoothForm.mpullback_mapCoeff]
  ext p v
  have hpv := congrArg (fun γ : SmoothForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ℂ 2 ↦ (γ.1 p v).re) hC
  simpa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using hpv

private theorem twoSpaceHermitianNotGauduchon_ddel_eq
    (hdd_zero : (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).del ((ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).delBar
      (SmoothForm.mapCoeff Complex.ofRealCLM complexTwoSpaceNonKahlerHermitianForm)) = 0) :
    SmoothForm.wedge (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
      (realIDelDelBar ℂ complexPlaneNegNormSq)) twoSpaceOmega2 = 0 := by
  let J := ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)
  have hw₁_eq : SmoothForm.funSMulₗ complexTwoSpaceWeight twoSpaceOmega1 =
      SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
        (SmoothForm.funSMulₗ twoSpaceWeightPlane complexPlaneKahlerForm) := by
    ext p v; dsimp only [twoSpaceOmega1]
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, SmoothForm.mpullback_apply,
      SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      complexTwoSpaceWeight_apply]; rfl
  have hw₁_closed : (SmoothForm.funSMulₗ complexTwoSpaceWeight twoSpaceOmega1).IsClosed := by
    rw [hw₁_eq]
    have hcPlane : (SmoothForm.funSMulₗ twoSpaceWeightPlane complexPlaneKahlerForm).IsClosed :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
        (SmoothForm.eq_zero_of_finrank_lt (by simp [Complex.finrank_real_complex]) _)
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp hcPlane, LinearMap.map_zero]
  have hω₂_closed : twoSpaceOmega2.IsClosed :=
    isClosed_mpullback_complexPlaneKahlerForm contDiff_snd.contMDiff
  have hω₂_r11 : twoSpaceOmega2.IsRealOneOne (ℂ × ℂ) :=
    SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic (contDiff_snd (𝕜 := ℂ)).contMDiff
      isHermitian_complexPlaneKahlerForm.isRealOneOne
  have hrem : J.del (J.delBar (SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.funSMulₗ twoSpaceNormSqFst twoSpaceOmega2))) = 0 := by
    rw [twoSpaceHermitianNotGauduchon_split, LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      del_delBar_mapCoeff_of_isClosed hw₁_closed,
      del_delBar_mapCoeff_of_isClosed hω₂_closed, zero_add, zero_add] at hdd_zero
    exact hdd_zero
  have hreal_dd :=
    (del_delBar_mapCoeff_funSMul_eq_zero_iff twoSpaceNormSqFst hω₂_closed hω₂_r11).mp hrem
  rwa [twoSpaceNormSqFst_pull_dd, LinearMap.map_neg₂, neg_eq_zero] at hreal_dd

/-- **Strict separation of `IsHermitian` and `IsGauduchon` on `ℂ × ℂ`**:
`TauCeti.complexTwoSpaceNonKahlerHermitianForm` is Hermitian on `ℂ × ℂ` yet fails the Gauduchon
condition (`d d^c σ ≠ 0`). -/
theorem not_isGauduchon_complexTwoSpaceNonKahlerHermitianForm (hn : finrank ℂ (ℂ × ℂ) = 2) :
    complexTwoSpaceNonKahlerHermitianForm.IsHermitian (ℂ × ℂ) ∧
      ¬ complexTwoSpaceNonKahlerHermitianForm.IsGauduchon (ℂ × ℂ) hn := by
  refine ⟨isHermitian_and_not_isKahler_complexTwoSpaceNonKahlerHermitianForm.1, fun hgaud ↦ ?_⟩
  have hskt := (SmoothTwoForm.isSKT_iff_isGauduchon_of_finrank_eq_two hn).mpr hgaud
  have hreal_dd := twoSpaceHermitianNotGauduchon_ddel_eq (SmoothTwoForm.isSKT_iff.mp hskt).2
  let sym0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ × ℂ)).symm
  let e₀ := sym0 (1, 0); let e₁ := sym0 (Complex.I, 0)
  let e₂ := sym0 (0, 1); let e₃ := sym0 (0, Complex.I)
  have heval0 := congrArg (fun β : SmoothForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ℝ 4 ↦
    β.1 (0 : ℂ × ℂ) ![e₀, e₁, e₂, e₃]) hreal_dd
  let α₁ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
    SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff (realIDelDelBar ℂ complexPlaneNegNormSq)
  have hmf1 (p : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst (0 : ℂ × ℂ) (sym0 p) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm p.1 := by
    rw [mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
  have hmf2 (p : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.snd (0 : ℂ × ℂ) (sym0 p) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm p.2 := by
    rw [mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv]; rfl
  have hα1_01 : α₁.1 (0 : ℂ × ℂ) ![e₀, e₁] = -2 := by
    rw [SmoothForm.mpullback_apply]
    have hv : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst (0 : ℂ × ℂ) (![e₀, e₁] i)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm 1,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm Complex.I] := by
      funext i; fin_cases i; exacts [hmf1 (1, 0), hmf1 (Complex.I, 0)]
    change (realIDelDelBar ℂ complexPlaneNegNormSq).1 (0 : ℂ) _ = -2
    rw [hv]; exact realIDelDelBar_complexPlaneNegNormSq_zero
  have hα1_z {u : TangentSpace 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ)}
      (hu : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst (0 : ℂ × ℂ) u = 0)
      (w : TangentSpace 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ)) : α₁.1 (0 : ℂ × ℂ) ![w, u] = 0 := by
    rw [SmoothForm.mpullback_apply]
    exact ((realIDelDelBar ℂ complexPlaneNegNormSq).1 0).map_coord_zero (1 : Fin 2) (by simp [hu])
  have hω2_23 : twoSpaceOmega2.1 (0 : ℂ × ℂ) ![e₂, e₃] = 1 := by
    dsimp only [twoSpaceOmega2, e₂, e₃]
    rw [← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback, hmf2, hmf2,
      complexPlaneKahlerForm_eval₂]; simp
  rw [show (0 : SmoothForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ℝ 4).1 0 ![e₀, e₁, e₂, e₃] = 0 from rfl,
    SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_mul_apply_two_two] at heval0
  have he2_0 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst (0 : ℂ × ℂ) e₂ = 0 := by simp [e₂, hmf1]
  have he3_0 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst (0 : ℂ × ℂ) e₃ = 0 := by simp [e₃, hmf1]
  rw [hα1_01, hω2_23, hα1_z he2_0 e₀, hα1_z he3_0 e₀,
    hα1_z he2_0 e₁, hα1_z he3_0 e₁, hα1_z he3_0 e₂] at heval0; linarith

/-- Smooth real `(1, 1)`-perturbation `Re(∂(cos(x₂) d z̄₁))` on `ℂ × ℂ`, which is Aeppli-exact
(hence `∂∂̄`-closed) with nonvanishing exterior derivative at `0`. -/
def complexTwoSpaceAeppliPerturbation : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  let cosX₂ : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun p ↦ Real.cos p.2.re,
      (Real.contDiff_cos.comp (Complex.reCLM.contDiff.comp contDiff_snd)).contMDiff⟩
  let dzBar₁ : SmoothForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ℂ 1 :=
    SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff SmoothForm.complexDzBar
  SmoothForm.mapCoeff Complex.reCLM
    ((ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).del (SmoothForm.funSMulₗ cosX₂ dzBar₁))

/-- Definitional formula for `HermitianManifold.complexTwoSpaceAeppliPerturbation`. -/
theorem complexTwoSpaceAeppliPerturbation_def :
    complexTwoSpaceAeppliPerturbation =
      SmoothForm.mapCoeff Complex.reCLM
        ((ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).del
          (SmoothForm.funSMulₗ
            ⟨fun p ↦ Real.cos p.2.re,
              (Real.contDiff_cos.comp (Complex.reCLM.contDiff.comp contDiff_snd)).contMDiff⟩
            (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff SmoothForm.complexDzBar))) := by
  rfl

/-- Explicit smooth `2`-form `4 ω_std + complexTwoSpaceAeppliPerturbation` on `ℂ × ℂ`, which is
Gauduchon and SKT everywhere on `ℂ × ℂ` yet neither balanced nor Kähler (`dσ ≠ 0`). -/
def complexTwoSpaceGauduchonNotKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  (4 : ℝ) • complexTwoSpaceStdKahlerForm + complexTwoSpaceAeppliPerturbation

/-- Definitional formula for `HermitianManifold.complexTwoSpaceGauduchonNotKahlerForm`. -/
theorem complexTwoSpaceGauduchonNotKahlerForm_def : complexTwoSpaceGauduchonNotKahlerForm =
    (4 : ℝ) • complexTwoSpaceStdKahlerForm + complexTwoSpaceAeppliPerturbation := by rfl

private theorem isOfType_complexDzBar :
    SmoothForm.complexDzBar.IsOfType (ofComplexManifold ℂ ℂ) 0 1 := by
  rw [SmoothForm.isOfType_iff_forall]; refine ⟨rfl, fun z ↦ ?_⟩
  rw [toEndomorphism_ofComplexManifold]
  refine (ContinuousAlternatingMap.isOfType_zero_one_iff
    (SmoothForm.complexDzBar.1 z : ℂ [⋀^Fin 1]→L[ℝ] ℂ)).mpr fun u ↦ ?_
  let w : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z u
  have hu : u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w := by simp [w]
  have hIu : (Complex.I • ContinuousLinearMap.id ℝ ℂ) u =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (Complex.I * w) := by
    rw [hu]
    exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) z w).symm ▸
      ((smul_eq_mul Complex.I w).trans
        (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) z (Complex.I * w)).symm)
  change SmoothForm.complexDzBar.1 z ![(Complex.I • ContinuousLinearMap.id ℝ ℂ) u] =
    -Complex.I • SmoothForm.complexDzBar.1 z ![u]
  rw [hIu, hu, SmoothForm.complexDzBar_apply, SmoothForm.complexDzBar_apply]; simp

private def twoSpaceCosX2 : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun q ↦ Real.cos q.2.re,
    (Real.contDiff_cos.comp (Complex.reCLM.contDiff.comp contDiff_snd)).contMDiff⟩

private def twoSpaceAlpha : SmoothForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ℂ 1 :=
  SmoothForm.funSMulₗ twoSpaceCosX2
    (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff SmoothForm.complexDzBar)

private theorem isOfType_twoSpaceAlpha :
    twoSpaceAlpha.IsOfType (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) 0 1 := by
  have hfJ : IsPseudoholomorphic (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) (ofComplexManifold ℂ ℂ)
      Prod.fst := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (((contDiff_fst (𝕜 := ℂ)).contMDiff (n := ∞)).mdifferentiable (by simp))
  rw [SmoothForm.isOfType_iff_forall]
  exact ⟨rfl, fun q ↦ by
    simpa only [twoSpaceAlpha, SmoothForm.coe_funSMulₗ, Complex.coe_smul] using
      ((isOfType_complexDzBar.mpullback contDiff_fst.contMDiff hfJ).apply q).smul
        (twoSpaceCosX2 q : ℂ)⟩

private theorem complexTwoSpaceAeppliPerturbation_coord (p u w : ℂ × ℂ) :
    complexTwoSpaceAeppliPerturbation.1 p
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w] =
      -(2⁻¹ : ℝ) * Real.sin p.2.re *
        ((u.2.re * w.1.re - w.2.re * u.1.re) + (u.2.im * w.1.im - w.2.im * u.1.im)) := by
  let J := ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)
  let Θ : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℂ := twoSpaceAlpha.1
  have hα_coord (q a : ℂ × ℂ) : Θ q (fun _ : Fin 1 ↦ a) = (Real.cos q.2.re : ℂ) * conj a.1 := by
    have hv : (fun _ : Fin 1 ↦ (a : TangentSpace 𝓘(ℝ, ℂ × ℂ) q)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm a] := by
      funext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q a).symm
    change twoSpaceAlpha.1 q (fun _ : Fin 1 ↦ (a : TangentSpace 𝓘(ℝ, ℂ × ℂ) q)) = _
    dsimp only [twoSpaceAlpha]
    rw [hv, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      SmoothForm.mpullback_apply, SmoothForm.complexDzBar_apply, Matrix.cons_val_zero]
    have hmf : NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst q
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm a)) = a.1 := by
      rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
    rw [hmf, Complex.real_smul]; rfl
  let β : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ := (mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 1 twoSpaceAlpha).1 p
  have hdα_coord (a b : ℂ × ℂ) : β ![a, b] =
      -(Real.sin p.2.re : ℂ) * ((a.2.re : ℂ) * conj b.1 - (b.2.re : ℂ) * conj a.1) := by
    have hdΘ : Differentiable ℝ Θ :=
      (isSmoothForm_modelSpace_iff.1 twoSpaceAlpha.isSmoothForm).differentiable (by simp)
    change (mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 1 twoSpaceAlpha).1 p
      (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) p) = _
    rw [mextDerivₗ_apply]
    refine ((congrArg (fun A : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ ↦ A ![a, b])
      (mextDeriv_eq_extDeriv twoSpaceAlpha.1 p)).trans
      (extDeriv_apply_pair_of_differentiableAt (hdΘ p) a b)).trans ?_
    have hval (c : ℂ × ℂ) : (fun y : ℂ × ℂ ↦ Θ y (fun _ ↦ c)) =
        fun y : ℂ × ℂ ↦ (Real.cos y.2.re : ℂ) * conj c.1 := funext fun y ↦ hα_coord y c
    rw [hval b, hval a]
    have hcosAt := (Real.hasDerivAt_cos (clmRe₂ p)).comp_hasFDerivAt p clmRe₂.hasFDerivAt
    let mulR (c : ℂ) : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.lsmul ℂ ℂ).flip c).restrictScalars ℝ
    have hC (c : ℂ) : HasFDerivAt (fun y : ℂ × ℂ ↦ (Real.cos y.2.re : ℂ) * c)
        ((mulR c).comp (Complex.ofRealCLM.comp ((-Real.sin (clmRe₂ p)) • clmRe₂))) p :=
      (mulR c).hasFDerivAt.comp p (Complex.ofRealCLM.hasFDerivAt.comp p hcosAt)
    have hsnd (q : ℂ × ℂ) : ContinuousLinearMap.snd ℝ ℂ ℂ q = q.2 := rfl
    rw [(hC (conj b.1)).fderiv, (hC (conj a.1)).fderiv]
    simp only [mulR, ContinuousLinearMap.comp_apply, smul_apply, hsnd, Complex.reCLM_apply,
      smul_eq_mul, Complex.ofRealCLM_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, Complex.ofReal_mul,
      Complex.ofReal_neg]; ring
  let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
  have hL (q : ℂ × ℂ) : L (L q) = -q := by ext <;> simp [L, ← mul_assoc]
  have hδ : ((J.del twoSpaceAlpha).1 p : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ) = L.typeProjection 1 1 β := by
    rw [isOfType_twoSpaceAlpha.del_eq, coe_typeProjection]
    exact congrArg (fun A : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ A.typeProjection 1 1 β)
      (toEndomorphism_ofComplexManifold (E := ℂ × ℂ) p)
  have hvec : (![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) p) =
      (![u, w] : Fin 2 → (ℂ × ℂ)) := by
    funext i; fin_cases i <;> exact NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) p _
  have hpert_eq : complexTwoSpaceAeppliPerturbation =
      SmoothForm.mapCoeff Complex.reCLM (J.del twoSpaceAlpha) := rfl
  rw [hpert_eq, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply, hvec]
  have hδ_eval : ((J.del twoSpaceAlpha).1 p : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![u, w] =
      (L.typeProjection 1 1 β : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![u, w] :=
    congrArg (fun γ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ ↦ γ ![u, w]) hδ
  change (((J.del twoSpaceAlpha).1 p : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![u, w]).re = _
  rw [hδ_eval, ContinuousLinearMap.typeProjection_one_one_apply hL, hdα_coord, hdα_coord]
  simp only [L, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.inv_im, Complex.im_ofNat]
  norm_num; ring

private theorem isSKT_complexTwoSpaceGauduchonNotKahlerForm :
    complexTwoSpaceGauduchonNotKahlerForm.IsSKT (ℂ × ℂ) := by
  let J := ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)
  have hconj_smul (c z : ℂ) :
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) = conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    map_mul (starRingEnd ℂ) c z
  have hre_ofReal : SmoothForm.mapCoeff Complex.ofRealCLM complexTwoSpaceAeppliPerturbation =
      (2⁻¹ : ℂ) • (J.del twoSpaceAlpha +
        J.delBar (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) twoSpaceAlpha)) := by
    rw [← J.mapCoeff_del_of_map_smul_conj hconj_smul twoSpaceAlpha]
    have hpert_eq : complexTwoSpaceAeppliPerturbation =
        SmoothForm.mapCoeff Complex.reCLM (J.del twoSpaceAlpha) := rfl
    rw [hpert_eq]; ext p v
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, SmoothForm.smul_toRoughForm,
      SmoothForm.add_toRoughForm, Pi.smul_apply, Pi.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
    apply Complex.ext; · simp; ring
    · simp
  have hpert_real11 : complexTwoSpaceAeppliPerturbation.IsRealOneOne (ℂ × ℂ) := by
    rw [SmoothTwoForm.isRealOneOne_iff_isOfType_one_one, hre_ofReal]
    exact (isOfType_twoSpaceAlpha.del.add
      ((isOfType_twoSpaceAlpha.mapCoeff_of_map_smul_conj hconj_smul).delBar)).smul _
  have hpert_dd0 : J.del (J.delBar
      (SmoothForm.mapCoeff Complex.ofRealCLM complexTwoSpaceAeppliPerturbation)) = 0 := by
    rw [hre_ofReal, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_add, LinearMap.map_add,
      delBar_del_ofComplexManifold, LinearMap.map_neg, del_del_ofComplexManifold,
      delBar_delBar_ofComplexManifold, neg_zero, LinearMap.map_zero, add_zero, smul_zero]
  have hform_herm : complexTwoSpaceGauduchonNotKahlerForm.IsHermitian (ℂ × ℂ) := by
    refine SmoothTwoForm.isHermitian_iff.mpr
      ⟨by rw [complexTwoSpaceGauduchonNotKahlerForm_def]
          exact SmoothTwoForm.isRealOneOne_iff.mp
            ((isKahler_complexTwoSpaceStdKahlerForm.isHermitian.isRealOneOne.smul 4).add
              hpert_real11),
        SmoothTwoForm.tames_iff.mpr fun p v hv ↦ ?_⟩
    let u : ℂ × ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p v
    have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
      (h0.trans (map_zero _).symm))
    have hJv := fromTangentSpace_ofComplexManifold_apply p v
    have hstd_val : complexTwoSpaceStdKahlerForm.eval₂ p v (J p v) =
        (u.1.re * u.1.re + u.1.im * u.1.im) + (u.2.re * u.2.re + u.2.im * u.2.im) := by
      rw [complexTwoSpaceStdKahlerForm_eval₂, hJv]
      change (u.1.re * (Complex.I * u.1).im - u.1.im * (Complex.I * u.1).re) +
        (u.2.re * (Complex.I * u.2).im - u.2.im * (Complex.I * u.2).re) = _
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    have hpert_val : complexTwoSpaceAeppliPerturbation.eval₂ p v (J p v) =
        -(Real.sin p.2.re) * (u.2.im * u.1.re - u.2.re * u.1.im) := by
      rw [SmoothBundleForm.eval₂_apply]
      have hvec : ![v, J p v] = ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (Complex.I • u)] := by
        ext i; fin_cases i; · simp [u]
        · dsimp only [J]; rw [← hJv]; simp [u]
      rw [hvec, complexTwoSpaceAeppliPerturbation_coord]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]; ring
    have hsmul4 : ((4 : ℝ) • complexTwoSpaceStdKahlerForm).eval₂ p v (J p v) =
        4 * complexTwoSpaceStdKahlerForm.eval₂ p v (J p v) := by
      rw [SmoothBundleForm.eval₂_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply]
    rw [complexTwoSpaceGauduchonNotKahlerForm_def, SmoothBundleForm.eval₂_add,
      hsmul4, hstd_val, hpert_val]
    have hsq_pos : 0 < (u.1.re * u.1.re + u.1.im * u.1.im) +
        (u.2.re * u.2.re + u.2.im * u.2.im) := by
      simpa [Complex.normSq_apply] using normSq_fst_add_normSq_snd_pos hu
    have hb1 : 0 ≤ (1 + Real.sin p.2.re) * ((u.2.im - u.1.re) ^ 2 + (u.2.re + u.1.im) ^ 2) :=
      mul_nonneg (by linarith [Real.neg_one_le_sin p.2.re]) (by positivity)
    have hb2 : 0 ≤ (1 - Real.sin p.2.re) * ((u.2.im + u.1.re) ^ 2 + (u.2.re - u.1.im) ^ 2) :=
      mul_nonneg (by linarith [Real.sin_le_one p.2.re]) (by positivity)
    set X : ℝ := (u.1.re * u.1.re + u.1.im * u.1.im) + (u.2.re * u.2.re + u.2.im * u.2.im)
    set Y : ℝ := -(Real.sin p.2.re) * (u.2.im * u.1.re - u.2.re * u.1.im)
    have hlin : (1 + Real.sin p.2.re) * ((u.2.im - u.1.re) ^ 2 + (u.2.re + u.1.im) ^ 2) +
        (1 - Real.sin p.2.re) * ((u.2.im + u.1.re) ^ 2 + (u.2.re - u.1.im) ^ 2) =
        2 * X + 4 * Y := by dsimp only [X, Y]; ring
    change 4 * X + Y > 0; linarith
  refine SmoothTwoForm.isSKT_iff.mpr ⟨hform_herm, ?_⟩
  have h4closed : ((4 : ℝ) • complexTwoSpaceStdKahlerForm).IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, LinearMap.map_smul,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        isKahler_complexTwoSpaceStdKahlerForm.isClosed, smul_zero]
  rw [complexTwoSpaceGauduchonNotKahlerForm_def, LinearMap.map_add, LinearMap.map_add,
    LinearMap.map_add, del_delBar_mapCoeff_of_isClosed h4closed, hpert_dd0,
    zero_add]

private theorem not_isKahler_complexTwoSpaceGauduchonNotKahlerForm :
    ¬ complexTwoSpaceGauduchonNotKahlerForm.IsKahler (ℂ × ℂ) := by
  intro hkah
  have hd_std : mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 2 ((4 : ℝ) • complexTwoSpaceStdKahlerForm) = 0 := by
    rw [LinearMap.map_smul, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
      isKahler_complexTwoSpaceStdKahlerForm.isClosed, smul_zero]
  have hd_pert : mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 2 complexTwoSpaceAeppliPerturbation = 0 := by
    have hd_tot := (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp hkah.isClosed
    rwa [complexTwoSpaceGauduchonNotKahlerForm_def, LinearMap.map_add, hd_std, zero_add] at hd_tot
  let e₁ : ℂ × ℂ := (0, 1); let e₂ : ℂ × ℂ := (0, Complex.I); let e₃ : ℂ × ℂ := (Complex.I, 0)
  let Ω : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := complexTwoSpaceAeppliPerturbation.1
  have hdΩ := (isSmoothForm_modelSpace_iff.1
    complexTwoSpaceAeppliPerturbation.isSmoothForm).differentiable (by simp)
  have hd0 : extDeriv Ω (0 : ℂ × ℂ) ![e₁, e₂, e₃] = 0 := by
    have h0 := congrArg (fun β : SmoothForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ℝ 3 ↦
      β.1 (0 : ℂ × ℂ) ![e₁, e₂, e₃]) hd_pert
    rwa [mextDerivₗ_apply, mextDeriv_eq_extDeriv] at h0
  have hpair (q a b : ℂ × ℂ) : Ω q ![a, b] = -(2⁻¹ : ℝ) * Real.sin q.2.re *
      ((a.2.re * b.1.re - b.2.re * a.1.re) + (a.2.im * b.1.im - b.2.im * a.1.im)) := by
    have hv : (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) q) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm a,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm b] := by
      funext i; fin_cases i <;> exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q _).symm
    change complexTwoSpaceAeppliPerturbation.1 q
      (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) q) = _
    rw [hv, complexTwoSpaceAeppliPerturbation_coord]
  have hd_eq := extDeriv_twoForm_apply_of_zero (hdΩ (0 : ℂ × ℂ)) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
    (fun q ↦ by rw [hpair]; dsimp only [e₁, e₃]; simp)
    (fun q ↦ by rw [hpair]; dsimp only [e₁, e₂]; simp)
  have h23 : (fun q : ℂ × ℂ ↦ Ω q ![e₂, e₃]) = (fun t : ℝ ↦ -(2⁻¹ : ℝ) * Real.sin t) ∘ clmRe₂ := by
    funext q; rw [hpair]; dsimp only [e₂, e₃]; simp
  rw [hd0, h23] at hd_eq
  have hsinAt := ((Real.hasDerivAt_sin (clmRe₂ (0 : ℂ × ℂ))).const_mul
    (-(2⁻¹ : ℝ))).comp_hasFDerivAt (0 : ℂ × ℂ) clmRe₂.hasFDerivAt
  rw [hsinAt.fderiv] at hd_eq; simp [e₁, Real.cos_zero] at hd_eq

/-- **Strict separation of `IsGauduchon` and `IsBalanced` / `IsKahler` on `ℂ × ℂ`**:
`complexTwoSpaceGauduchonNotKahlerForm` is Gauduchon and SKT on `ℂ × ℂ`, yet neither balanced nor
Kähler. -/
theorem isGauduchon_and_not_isBalanced_complexTwoSpaceGauduchonNotKahlerForm
    (hn : finrank ℂ (ℂ × ℂ) = 2) :
    complexTwoSpaceGauduchonNotKahlerForm.IsGauduchon (ℂ × ℂ) hn ∧
      complexTwoSpaceGauduchonNotKahlerForm.IsSKT (ℂ × ℂ) ∧
      ¬ complexTwoSpaceGauduchonNotKahlerForm.IsBalanced (ℂ × ℂ) hn ∧
      ¬ complexTwoSpaceGauduchonNotKahlerForm.IsKahler (ℂ × ℂ) :=
  let hskt := isSKT_complexTwoSpaceGauduchonNotKahlerForm
  let hnk := not_isKahler_complexTwoSpaceGauduchonNotKahlerForm
  ⟨(SmoothTwoForm.isSKT_iff_isGauduchon_of_finrank_eq_two hn).mp hskt, hskt,
    mt (SmoothTwoForm.isBalanced_iff_isKahler_of_finrank_eq_two hn).mp hnk, hnk⟩

/-- **Strict separation of `IsSKT` and `IsBalanced` / `IsKahler` on `ℂ × ℂ`**:
`complexTwoSpaceGauduchonNotKahlerForm` is SKT (pluriclosed) on `ℂ × ℂ` via
`isSKT_iff_isGauduchon_of_finrank_eq_two`, yet neither balanced nor Kähler. -/
theorem isSKT_and_not_isBalanced_complexTwoSpaceGauduchonNotKahlerForm
    (hn : finrank ℂ (ℂ × ℂ) = 2) :
    complexTwoSpaceGauduchonNotKahlerForm.IsSKT (ℂ × ℂ) ∧
      ¬ complexTwoSpaceGauduchonNotKahlerForm.IsBalanced (ℂ × ℂ) hn ∧
      ¬ complexTwoSpaceGauduchonNotKahlerForm.IsKahler (ℂ × ℂ) := by
  rcases isGauduchon_and_not_isBalanced_complexTwoSpaceGauduchonNotKahlerForm hn with
    ⟨hgaud, _, hnb, hnk⟩
  exact ⟨(SmoothTwoForm.isSKT_iff_isGauduchon_of_finrank_eq_two hn).mpr hgaud, hnb, hnk⟩

/-- Smooth positive weight `u(z₁, (z₂, z₃)) = 2 + sin(Re z₂) ≥ 1` on `ℂ × (ℂ × ℂ)`. -/
def complexThreeSpaceWeight : C^∞⟮𝓘(ℝ, ℂ × (ℂ × ℂ)), ℂ × (ℂ × ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ 2 + Real.sin p.2.1.re,
    (contDiff_const.add (Real.contDiff_sin.comp
      (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)))).contMDiff⟩

/-- Definitional formula for `HermitianManifold.complexThreeSpaceWeight`. -/
theorem complexThreeSpaceWeight_def :
    (complexThreeSpaceWeight : ℂ × (ℂ × ℂ) → ℝ) = fun p ↦ 2 + Real.sin p.2.1.re := by rfl

/-- Pointwise evaluation of `HermitianManifold.complexThreeSpaceWeight`. -/
@[simp, grind =]
theorem complexThreeSpaceWeight_apply (p : ℂ × (ℂ × ℂ)) :
    complexThreeSpaceWeight p = 2 + Real.sin p.2.1.re := by rfl

/-- Inverse weight `(2 + sin(Re z₂))⁻¹` on `ℂ × (ℂ × ℂ)`. -/
def complexThreeSpaceInvWeight : C^∞⟮𝓘(ℝ, ℂ × (ℂ × ℂ)), ℂ × (ℂ × ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ (2 + Real.sin p.2.1.re)⁻¹,
    ((contDiff_const.add (Real.contDiff_sin.comp
      (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)))).inv fun p ↦ by
        change 2 + Real.sin p.2.1.re ≠ 0
        linarith [Real.neg_one_le_sin p.2.1.re]).contMDiff⟩

/-- Definitional formula for `HermitianManifold.complexThreeSpaceInvWeight`. -/
theorem complexThreeSpaceInvWeight_def :
    (complexThreeSpaceInvWeight : ℂ × (ℂ × ℂ) → ℝ) = fun p ↦ (2 + Real.sin p.2.1.re)⁻¹ := by rfl

/-- Pointwise evaluation of `HermitianManifold.complexThreeSpaceInvWeight`. -/
@[simp, grind =]
theorem complexThreeSpaceInvWeight_apply (p : ℂ × (ℂ × ℂ)) :
    complexThreeSpaceInvWeight p = (2 + Real.sin p.2.1.re)⁻¹ := by rfl

/-- Explicit smooth `2`-form `u⁻¹ ω₁ + u ω₂ + u ω₃` (`u = 2 + sin(Re z₂)`) on `ℂ × (ℂ × ℂ)`,
which is balanced (hence Gauduchon) yet not Kähler. -/
def complexThreeSpaceBalancedNotKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ × (ℂ × ℂ)) (ℂ × (ℂ × ℂ)) :=
  SmoothForm.funSMulₗ complexThreeSpaceInvWeight
      (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm) +
    SmoothForm.funSMulₗ complexThreeSpaceWeight
      (SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contDiff_fst.comp contDiff_snd).contMDiff
        complexPlaneKahlerForm) +
    SmoothForm.funSMulₗ complexThreeSpaceWeight
      (SmoothForm.mpullback (Prod.snd ∘ Prod.snd) (contDiff_snd.comp contDiff_snd).contMDiff
        complexPlaneKahlerForm)

/-- Definitional formula for `HermitianManifold.complexThreeSpaceBalancedNotKahlerForm`. -/
theorem complexThreeSpaceBalancedNotKahlerForm_def :
    complexThreeSpaceBalancedNotKahlerForm =
      SmoothForm.funSMulₗ complexThreeSpaceInvWeight
          (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm) +
        SmoothForm.funSMulₗ complexThreeSpaceWeight
          (SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contDiff_fst.comp contDiff_snd).contMDiff
            complexPlaneKahlerForm) +
        SmoothForm.funSMulₗ complexThreeSpaceWeight
          (SmoothForm.mpullback (Prod.snd ∘ Prod.snd) (contDiff_snd.comp contDiff_snd).contMDiff
            complexPlaneKahlerForm) := by rfl

private abbrev E₃Space := ℂ × (ℂ × ℂ)

private abbrev threeSpaceL1 : E₃Space →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)

private abbrev threeSpaceL2 : E₃Space →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

private abbrev threeSpaceL3 : E₃Space →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

private theorem hasFDerivAt_threeSpace1 (q : E₃Space) : HasFDerivAt Prod.fst threeSpaceL1 q :=
  hasFDerivAt_fst

private theorem hasFDerivAt_threeSpace2 (q : E₃Space) :
    HasFDerivAt (Prod.fst ∘ Prod.snd) threeSpaceL2 q := hasFDerivAt_fst.comp q hasFDerivAt_snd

private theorem hasFDerivAt_threeSpace3 (q : E₃Space) :
    HasFDerivAt (Prod.snd ∘ Prod.snd) threeSpaceL3 q := hasFDerivAt_snd.comp q hasFDerivAt_snd

private def threeSpaceOmega1 : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm

private def threeSpaceOmega2 : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space :=
  SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contDiff_fst.comp contDiff_snd).contMDiff
    complexPlaneKahlerForm

private def threeSpaceOmega3 : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space :=
  SmoothForm.mpullback (Prod.snd ∘ Prod.snd) (contDiff_snd.comp contDiff_snd).contMDiff
    complexPlaneKahlerForm

private theorem isHermitian_complexThreeSpaceBalancedNotKahlerForm :
    complexThreeSpaceBalancedNotKahlerForm.IsHermitian (ℂ × (ℂ × ℂ)) := by
  have hu_pos (p : E₃Space) : 0 < complexThreeSpaceWeight p := by
    rw [complexThreeSpaceWeight_apply]; linarith [Real.neg_one_le_sin p.2.1.re]
  have huInv_pos (p : E₃Space) : 0 < complexThreeSpaceInvWeight p := by
    rw [complexThreeSpaceInvWeight_apply]
    exact inv_pos.mpr (by linarith [Real.neg_one_le_sin p.2.1.re])
  have hfun_r11 {f : C^∞⟮𝓘(ℝ, E₃Space), E₃Space; 𝓘(ℝ, ℝ), ℝ⟯}
      {τ : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space} (hτ : τ.IsRealOneOne E₃Space) :
      SmoothTwoForm.IsRealOneOne E₃Space (SmoothForm.funSMulₗ f τ) := by
    rw [SmoothTwoForm.isRealOneOne_iff, SmoothTwoForm.invariant_iff] at hτ ⊢; intro p u v
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, hτ p u v]
  have hω₁_r11 := SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
    (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ × ℂ)).contMDiff
    isHermitian_complexPlaneKahlerForm.isRealOneOne
  have hω₂_r11 := SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
    ((contDiff_fst (𝕜 := ℂ)).comp (contDiff_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ × ℂ))).contMDiff
    isHermitian_complexPlaneKahlerForm.isRealOneOne
  have hω₃_r11 := SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
    ((contDiff_snd (𝕜 := ℂ)).comp (contDiff_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ × ℂ))).contMDiff
    isHermitian_complexPlaneKahlerForm.isRealOneOne
  refine SmoothTwoForm.isHermitian_iff.mpr
    ⟨by rw [complexThreeSpaceBalancedNotKahlerForm_def]
        exact SmoothTwoForm.isRealOneOne_iff.mp
          (((hfun_r11 hω₁_r11).add (hfun_r11 hω₂_r11)).add (hfun_r11 hω₃_r11)),
      SmoothTwoForm.tames_iff.mpr fun p v hv ↦ ?_⟩
  let u : E₃Space := NormedSpace.fromTangentSpace (𝕜 := ℝ) p v
  have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    (h0.trans (map_zero _).symm))
  rw [complexThreeSpaceBalancedNotKahlerForm_def, SmoothBundleForm.eval₂_add,
    SmoothBundleForm.eval₂_add,
    eval₂_funSMul_mpullback_complexPlaneKahlerForm _ threeSpaceL1 hasFDerivAt_threeSpace1 _ p v _,
    eval₂_funSMul_mpullback_complexPlaneKahlerForm _ threeSpaceL2 hasFDerivAt_threeSpace2 _ p v _,
    eval₂_funSMul_mpullback_complexPlaneKahlerForm _ threeSpaceL3 hasFDerivAt_threeSpace3 _ p v _,
    fromTangentSpace_ofComplexManifold_apply]
  change 0 < complexThreeSpaceInvWeight p *
      (u.1.re * (Complex.I * u.1).im - u.1.im * (Complex.I * u.1).re) +
    complexThreeSpaceWeight p *
      (u.2.1.re * (Complex.I * u.2.1).im - u.2.1.im * (Complex.I * u.2.1).re) +
    complexThreeSpaceWeight p *
      (u.2.2.re * (Complex.I * u.2.2).im - u.2.2.im * (Complex.I * u.2.2).re)
  have hnorm (z : ℂ) : z.re * (Complex.I * z).im - z.im * (Complex.I * z).re =
      Complex.normSq z := by
    rw [Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  rw [hnorm, hnorm, hnorm]
  rcases not_and_or.mp (mt Prod.ext_iff.mpr hu) with h1 | h23
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (huInv_pos p) (Complex.normSq_pos.mpr h1))
        (mul_nonneg (hu_pos p).le (Complex.normSq_nonneg _)))
      (mul_nonneg (hu_pos p).le (Complex.normSq_nonneg _))
  · rcases not_and_or.mp (mt Prod.ext_iff.mpr h23) with h2 | h3
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg (huInv_pos p).le (Complex.normSq_nonneg _))
          (mul_pos (hu_pos p) (Complex.normSq_pos.mpr h2)))
        (mul_nonneg (hu_pos p).le (Complex.normSq_nonneg _))
    · exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (huInv_pos p).le (Complex.normSq_nonneg _))
          (mul_nonneg (hu_pos p).le (Complex.normSq_nonneg _)))
        (mul_pos (hu_pos p) (Complex.normSq_pos.mpr h3))

private theorem bilinear_three_diag_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (P : W → W → ℝ) (haddL : ∀ x y z, P (x + y) z = P x z + P y z)
    (haddR : ∀ x y z, P x (y + z) = P x y + P x z)
    (hsmulL : ∀ (r : ℝ) x y, P (r • x) y = r * P x y)
    (hsmulR : ∀ (r : ℝ) x y, P x (r • y) = r * P x y) (hcomm : ∀ x y, P y x = P x y)
    {a b c : W} (ha : P a a = 0) (hb : P b b = 0) (hc : P c c = 0) {r s : ℝ} (hrs : r * s = 1) :
    P (r • a + s • b + s • c) (r • a + s • b + s • c) =
      2 * (P a b + P a c + (s * s) * P b c) := by
  simp only [haddL, haddR, hsmulL, hsmulR, ha, hb, hc, mul_zero, add_zero, zero_add]
  simp only [hcomm a b, hcomm a c, hcomm b c]
  linear_combination 2 * (P a b + P a c) * hrs

private def threeSpaceUSqPlane : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ (2 + Real.sin z.re) * (2 + Real.sin z.re),
    ((contDiff_const.add (Real.contDiff_sin.comp Complex.reCLM.contDiff)).mul
      (contDiff_const.add (Real.contDiff_sin.comp Complex.reCLM.contDiff))).contMDiff⟩

private def threeSpaceOmega2Sq : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space :=
  SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contDiff_fst.comp contDiff_snd).contMDiff
    (SmoothForm.funSMulₗ threeSpaceUSqPlane complexPlaneKahlerForm)

private theorem complexThreeSpaceBalancedNotKahlerForm_wedgePow_two :
    complexThreeSpaceBalancedNotKahlerForm.wedgePow 2 =
      (2 : ℝ) • (SmoothForm.wedge threeSpaceOmega1 threeSpaceOmega2 +
        SmoothForm.wedge threeSpaceOmega1 threeSpaceOmega3 +
        SmoothForm.wedge threeSpaceOmega2Sq threeSpaceOmega3) := by
  have hplane_sq : SmoothForm.wedge complexPlaneKahlerForm complexPlaneKahlerForm = 0 :=
    SmoothForm.eq_zero_of_finrank_lt (by simp [Complex.finrank_real_complex]) _
  have hsq_pull {g : E₃Space → ℂ} (hg : ContMDiff 𝓘(ℝ, E₃Space) 𝓘(ℝ, ℂ) ∞ g) :
      SmoothForm.wedge (SmoothForm.mpullback g hg complexPlaneKahlerForm)
        (SmoothForm.mpullback g hg complexPlaneKahlerForm) = 0 := by
    rw [← SmoothForm.mpullback_wedge, hplane_sq, LinearMap.map_zero]
  ext p v; rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm]
  let P (x y : TangentSpace 𝓘(ℝ, E₃Space) p [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ x y v
  have hw_apply (A B : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space) :
      (SmoothForm.wedge A B).1 p v = P (A.1 p) (B.1 p) := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  have hcomm_P (x y : TangentSpace 𝓘(ℝ, E₃Space) p [⋀^Fin 2]→L[ℝ] ℝ) : P y x = P x y := by
    dsimp only [P]
    rw [ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (fun a b ↦ mul_comm a b) y x v]
    have hcast4 : v ∘ Fin.cast (Nat.add_comm 2 2) = v := by ext i; fin_cases i <;> rfl
    rw [hcast4]; norm_num
  have hdiag {g : E₃Space → ℂ} (hg : ContMDiff 𝓘(ℝ, E₃Space) 𝓘(ℝ, ℂ) ∞ g) :
      P ((SmoothForm.mpullback g hg complexPlaneKahlerForm).1 p)
        ((SmoothForm.mpullback g hg complexPlaneKahlerForm).1 p) = 0 := by
    rw [← hw_apply, hsq_pull hg]; rfl
  have hω₂Sq_pt : threeSpaceOmega2Sq.1 p =
      (complexThreeSpaceWeight p * complexThreeSpaceWeight p) • threeSpaceOmega2.1 p := by
    ext w; dsimp only [threeSpaceOmega2Sq, threeSpaceOmega2]
    rw [SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, SmoothForm.mpullback_apply]; rfl
  have hmul_inv : complexThreeSpaceInvWeight p * complexThreeSpaceWeight p = 1 :=
    inv_mul_cancel₀ (by linarith [Real.neg_one_le_sin p.2.1.re])
  have hform_pt : complexThreeSpaceBalancedNotKahlerForm.1 p =
      complexThreeSpaceInvWeight p • threeSpaceOmega1.1 p +
        complexThreeSpaceWeight p • threeSpaceOmega2.1 p +
        complexThreeSpaceWeight p • threeSpaceOmega3.1 p := by
    rw [complexThreeSpaceBalancedNotKahlerForm_def]; ext w
    simp [threeSpaceOmega1, threeSpaceOmega2, threeSpaceOmega3, SmoothForm.coe_funSMulₗ]
  rw [hw_apply, hform_pt, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, hw_apply, hw_apply, hw_apply, hω₂Sq_pt, smul_eq_mul]
  have hsmulL_P (r : ℝ) (x y : TangentSpace 𝓘(ℝ, E₃Space) p [⋀^Fin 2]→L[ℝ] ℝ) :
      P (r • x) y = r * P x y := by
    dsimp only [P]; rw [ContinuousAlternatingMap.pairedWedge_smul_left]; rfl
  have hsmulR_P (r : ℝ) (x y : TangentSpace 𝓘(ℝ, E₃Space) p [⋀^Fin 2]→L[ℝ] ℝ) :
      P x (r • y) = r * P x y := by
    dsimp only [P]; rw [ContinuousAlternatingMap.pairedWedge_smul_right]; rfl
  rw [hsmulL_P]
  exact bilinear_three_diag_zero P
    (fun x y z ↦ by dsimp only [P]; rw [ContinuousAlternatingMap.pairedWedge_add_left]; rfl)
    (fun x y z ↦ by dsimp only [P]; rw [ContinuousAlternatingMap.pairedWedge_add_right]; rfl)
    hsmulL_P hsmulR_P hcomm_P (hdiag contDiff_fst.contMDiff)
    (hdiag (contDiff_fst.comp contDiff_snd).contMDiff)
    (hdiag (contDiff_snd.comp contDiff_snd).contMDiff) hmul_inv

private theorem isBalanced_complexThreeSpaceBalancedNotKahlerForm
    (hn : finrank ℂ (ℂ × (ℂ × ℂ)) = 3) :
    complexThreeSpaceBalancedNotKahlerForm.IsBalanced (ℂ × (ℂ × ℂ)) hn := by
  have hω₂Sq_closed : threeSpaceOmega2Sq.IsClosed := by
    have hcPlane : (SmoothForm.funSMulₗ threeSpaceUSqPlane complexPlaneKahlerForm).IsClosed :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
        (SmoothForm.eq_zero_of_finrank_lt (by simp [Complex.finrank_real_complex]) _)
    dsimp only [threeSpaceOmega2Sq]
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp hcPlane, LinearMap.map_zero]
  have hwedge_closed {A B : SmoothTwoForm 𝓘(ℝ, E₃Space) E₃Space}
      (hA : A.IsClosed) (hB : B.IsClosed) : (SmoothForm.wedge A B).IsClosed :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr <|
      (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E₃Space) _).mp <|
        SmoothForm.wedge_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E₃Space) A).mpr (A.isClosed_def.mp hA))
          ((mem_closedForms 𝓘(ℝ, E₃Space) B).mpr (B.isClosed_def.mp hB))
  have hω₁_closed : threeSpaceOmega1.IsClosed :=
    isClosed_mpullback_complexPlaneKahlerForm contDiff_fst.contMDiff
  have hω₂_closed : threeSpaceOmega2.IsClosed :=
    isClosed_mpullback_complexPlaneKahlerForm (contDiff_fst.comp contDiff_snd).contMDiff
  have hω₃_closed : threeSpaceOmega3.IsClosed :=
    isClosed_mpullback_complexPlaneKahlerForm (contDiff_snd.comp contDiff_snd).contMDiff
  refine SmoothTwoForm.isBalanced_iff.mpr
    ⟨isHermitian_complexThreeSpaceBalancedNotKahlerForm, ?_⟩
  rw [show (3 - 1 : ℕ) = 2 from rfl, complexThreeSpaceBalancedNotKahlerForm_wedgePow_two,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, LinearMap.map_smul, LinearMap.map_add,
    LinearMap.map_add,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (hwedge_closed hω₁_closed hω₂_closed),
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (hwedge_closed hω₁_closed hω₃_closed),
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (hwedge_closed hω₂Sq_closed hω₃_closed),
    add_zero, add_zero, smul_zero]

private theorem not_isKahler_complexThreeSpaceBalancedNotKahlerForm :
    ¬ complexThreeSpaceBalancedNotKahlerForm.IsKahler (ℂ × (ℂ × ℂ)) := by
  intro hkah
  let e₁ : E₃Space := (0, (1, 0)); let e₂ : E₃Space := (0, (0, 1))
  let e₃ : E₃Space := (0, (0, Complex.I))
  let Ω : E₃Space → E₃Space [⋀^Fin 2]→L[ℝ] ℝ := complexThreeSpaceBalancedNotKahlerForm.1
  have hdΩ : Differentiable ℝ Ω :=
    (isSmoothForm_modelSpace_iff.1
      complexThreeSpaceBalancedNotKahlerForm.isSmoothForm).differentiable (by simp)
  have hd0 : extDeriv Ω (0 : E₃Space) ![e₁, e₂, e₃] = 0 := by
    have h0 := (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp hkah.isClosed
      (0 : E₃Space)
    rw [← mextDeriv_eq_extDeriv complexThreeSpaceBalancedNotKahlerForm.1 (0 : E₃Space), h0]; rfl
  have hpair (q a b : E₃Space) : Ω q ![a, b] =
      complexThreeSpaceInvWeight q * (a.1.re * b.1.im - a.1.im * b.1.re) +
        complexThreeSpaceWeight q * (a.2.1.re * b.2.1.im - a.2.1.im * b.2.1.re) +
        complexThreeSpaceWeight q * (a.2.2.re * b.2.2.im - a.2.2.im * b.2.2.re) := by
    have hvec : (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, E₃Space) q) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm a,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm b] := by
      ext i; fin_cases i <;> exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q _).symm
    change complexThreeSpaceBalancedNotKahlerForm.1 q
        (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, E₃Space) q) = _
    rw [hvec, ← SmoothBundleForm.eval₂_apply, complexThreeSpaceBalancedNotKahlerForm_def,
      SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_add,
      eval₂_funSMul_mpullback_complexPlaneKahlerForm _ threeSpaceL1 hasFDerivAt_threeSpace1 _ q _ _,
      eval₂_funSMul_mpullback_complexPlaneKahlerForm _ threeSpaceL2 hasFDerivAt_threeSpace2 _ q _ _,
      eval₂_funSMul_mpullback_complexPlaneKahlerForm _ threeSpaceL3 hasFDerivAt_threeSpace3 _ q _ _,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).apply_symm_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).apply_symm_apply]; rfl
  have hd_eq := extDeriv_twoForm_apply_of_zero (hdΩ (0 : E₃Space))
    (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
    (fun q ↦ by rw [hpair]; simp [e₁, e₃]) (fun q ↦ by rw [hpair]; simp [e₁, e₂])
  have h23 : (fun q : E₃Space ↦ Ω q ![e₂, e₃]) =
      (fun t : ℝ ↦ 2 + Real.sin t) ∘ (Complex.reCLM.comp threeSpaceL2) := by
    funext q; rw [hpair]; simp [e₂, e₃]
  rw [hd0, h23] at hd_eq
  have hsinAt := ((Real.hasDerivAt_sin ((Complex.reCLM.comp threeSpaceL2) (0 : E₃Space))).const_add
    2).comp_hasFDerivAt (0 : E₃Space) (Complex.reCLM.comp threeSpaceL2).hasFDerivAt
  rw [hsinAt.fderiv] at hd_eq
  have hL2_e1 : threeSpaceL2 e₁ = 1 := rfl
  simp [hL2_e1, Real.cos_zero] at hd_eq

/-- **Strict separation of `IsBalanced` and `IsKahler` on `ℂ × (ℂ × ℂ)` (`n = 3`)**:
`complexThreeSpaceBalancedNotKahlerForm` is balanced (and therefore Gauduchon) on `ℂ × (ℂ × ℂ)`,
yet not Kähler (`dσ ≠ 0`). -/
theorem isBalanced_and_not_isKahler_complexThreeSpaceBalancedNotKahlerForm
    (hn : finrank ℂ (ℂ × (ℂ × ℂ)) = 3) :
    complexThreeSpaceBalancedNotKahlerForm.IsBalanced (ℂ × (ℂ × ℂ)) hn ∧
      complexThreeSpaceBalancedNotKahlerForm.IsGauduchon (ℂ × (ℂ × ℂ)) hn ∧
      ¬ complexThreeSpaceBalancedNotKahlerForm.IsKahler (ℂ × (ℂ × ℂ)) :=
  let hbal := isBalanced_complexThreeSpaceBalancedNotKahlerForm hn
  ⟨hbal, hbal.isGauduchon, not_isKahler_complexThreeSpaceBalancedNotKahlerForm⟩

/-! ### 2. Punctured-`ℂ²` Hopf SKT and LCK Non-Kähler Metric -/

/-- Open punctured complex surface `(ℂ × ℂ) \ {0}`, universal cover of the compact Hopf surface. -/
def hopfPuncturedSurface : Opens (ℂ × ℂ) := ⟨{(0 : ℂ × ℂ)}ᶜ, isOpen_compl_singleton⟩

/-- Definitional formula for `HermitianManifold.hopfPuncturedSurface`. -/
theorem hopfPuncturedSurface_def :
    hopfPuncturedSurface = ⟨{(0 : ℂ × ℂ)}ᶜ, isOpen_compl_singleton⟩ := by rfl

/-- Membership characterization for `HermitianManifold.hopfPuncturedSurface`. -/
@[simp, grind =]
theorem mem_hopfPuncturedSurface_iff {p : ℂ × ℂ} : p ∈ hopfPuncturedSurface ↔ p ≠ 0 :=
  Set.mem_compl_singleton_iff

private def hopfNormSqFun (z : ℂ × ℂ) : ℝ := Complex.normSq z.1 + Complex.normSq z.2

private theorem contDiff_hopfNormSqFun : ContDiff ℝ ∞ hopfNormSqFun := by
  have heq : hopfNormSqFun = fun z : ℂ × ℂ ↦ (clmRe₁ z * clmRe₁ z + clmIm₁ z * clmIm₁ z) +
      (clmRe₂ z * clmRe₂ z + clmIm₂ z * clmIm₂ z) := by
    funext z; simp [hopfNormSqFun, Complex.normSq_apply]
  rw [heq]
  exact ((clmRe₁.contDiff.mul clmRe₁.contDiff).add (clmIm₁.contDiff.mul clmIm₁.contDiff)).add
    ((clmRe₂.contDiff.mul clmRe₂.contDiff).add (clmIm₂.contDiff.mul clmIm₂.contDiff))

private theorem hopfNormSqFun_pos (p : hopfPuncturedSurface) : 0 < hopfNormSqFun p.1 :=
  normSq_fst_add_normSq_snd_pos (mem_hopfPuncturedSurface_iff.mp p.2)

/-- Smooth radial logarithmic potential `u(z₁, z₂) = log(|z₁|² + |z₂|²)` on
`hopfPuncturedSurface`. -/
def hopfLogNormSq : C^∞⟮𝓘(ℝ, ℂ × ℂ), hopfPuncturedSurface; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ Real.log (Complex.normSq p.1.1 + Complex.normSq p.1.2), fun p ↦
    (((contDiff_hopfNormSqFun.contDiffAt).log
      (hopfNormSqFun_pos p).ne').contMDiffAt).comp p (contMDiff_subtype_val p)⟩

/-- Definitional formula for `HermitianManifold.hopfLogNormSq`. -/
theorem hopfLogNormSq_def : (hopfLogNormSq : hopfPuncturedSurface → ℝ) =
    fun p ↦ Real.log (Complex.normSq p.1.1 + Complex.normSq p.1.2) := by rfl

/-- Pointwise evaluation of `HermitianManifold.hopfLogNormSq`. -/
@[simp, grind =]
theorem hopfLogNormSq_apply (p : hopfPuncturedSurface) :
    hopfLogNormSq p = Real.log (Complex.normSq p.1.1 + Complex.normSq p.1.2) := by rfl

/-- Dilation-invariant Hopf Hermitian `2`-form `e^{-u} ω_std = (|z₁|² + |z₂|²)⁻¹ ω_std` on
`hopfPuncturedSurface`. -/
def hopfTwoForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) hopfPuncturedSurface :=
  SmoothForm.funSMulₗ (smoothExpReal (-hopfLogNormSq))
    (SmoothForm.mpullback Subtype.val contMDiff_subtype_val complexTwoSpaceStdKahlerForm)

/-- Definitional formula for `HermitianManifold.hopfTwoForm`. -/
theorem hopfTwoForm_def : hopfTwoForm = SmoothForm.funSMulₗ (smoothExpReal (-hopfLogNormSq))
    (SmoothForm.mpullback Subtype.val contMDiff_subtype_val
      complexTwoSpaceStdKahlerForm) := by rfl

private theorem isKahler_hopfBaseKahlerForm :
    SmoothTwoForm.IsKahler (ℂ × ℂ)
      (SmoothForm.mpullback (Subtype.val : hopfPuncturedSurface → ℂ × ℂ) contMDiff_subtype_val
        complexTwoSpaceStdKahlerForm) := by
  have hloc : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (Subtype.val : hopfPuncturedSurface → ℂ × ℂ) := isLocalDiffeomorph_subtype_val
  have heq : SmoothForm.mpullback (Subtype.val : hopfPuncturedSurface → ℂ × ℂ)
      contMDiff_subtype_val complexTwoSpaceStdKahlerForm =
      SmoothForm.mpullback Subtype.val (hloc.restrictScalars ℝ).contMDiff
        complexTwoSpaceStdKahlerForm := rfl
  rw [heq]; exact isKahler_complexTwoSpaceStdKahlerForm.mpullback_of_isLocalDiffeomorph hloc

private theorem hopfBaseKahlerForm_eval (p : hopfPuncturedSurface) (u w : ℂ × ℂ) :
    let τ : TangentSpace 𝓘(ℝ, ℂ × ℂ) p ≃L[ℝ] ℂ × ℂ :=
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) p).trans
        (NormedSpace.fromTangentSpace p.1)
    (SmoothForm.mpullback Subtype.val contMDiff_subtype_val
      complexTwoSpaceStdKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) hopfPuncturedSurface).1 p
      ![τ.symm u, τ.symm w] =
      (u.1.re * w.1.im - u.1.im * w.1.re) + (u.2.re * w.2.im - u.2.im * w.2.re) := by
  intro τ
  rw [← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val,
    complexTwoSpaceStdKahlerForm_eval₂]
  change (τ (τ.symm u)).1.re * (τ (τ.symm w)).1.im - (τ (τ.symm u)).1.im * (τ (τ.symm w)).1.re +
    ((τ (τ.symm u)).2.re * (τ (τ.symm w)).2.im - (τ (τ.symm u)).2.im * (τ (τ.symm w)).2.re) = _
  simp

/-- `hopfTwoForm` is locally conformally Kähler on `hopfPuncturedSurface` with exact Lee `1`-form
`-d(hopfLogNormSq)`. -/
theorem isLCKWith_hopfTwoForm :
    hopfTwoForm.IsLCKWith (ℂ × ℂ)
      (-mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction hopfLogNormSq)) := by
  have hc := isKahler_hopfBaseKahlerForm.isLCKWith_zero.conformal_exp (-hopfLogNormSq)
  have hneg : SmoothForm.ofFunction (-hopfLogNormSq) = -SmoothForm.ofFunction hopfLogNormSq := by
    ext p v; simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  rwa [zero_add, hneg, LinearMap.map_neg] at hc

/-- `hopfTwoForm` is a smooth Hermitian `2`-form on `hopfPuncturedSurface`. -/
theorem isHermitian_hopfTwoForm : hopfTwoForm.IsHermitian (ℂ × ℂ) :=
  isLCKWith_hopfTwoForm.isHermitian

private def hopfGradCLM (z : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  ((2 * z.1.re) • clmRe₁ + (2 * z.1.im) • clmIm₁) + ((2 * z.2.re) • clmRe₂ + (2 * z.2.im) • clmIm₂)

private theorem hasFDerivAt_hopfNormSqFun (z : ℂ × ℂ) :
    HasFDerivAt hopfNormSqFun (hopfGradCLM z) z := by
  have heq : hopfNormSqFun = fun w : ℂ × ℂ ↦ (clmRe₁ w * clmRe₁ w + clmIm₁ w * clmIm₁ w) +
      (clmRe₂ w * clmRe₂ w + clmIm₂ w * clmIm₂ w) := by
    funext w; simp [hopfNormSqFun, Complex.normSq_apply]
  rw [heq]
  refine ((((clmRe₁.hasFDerivAt.fun_mul clmRe₁.hasFDerivAt).add
    (clmIm₁.hasFDerivAt.fun_mul clmIm₁.hasFDerivAt)).add
    ((clmRe₂.hasFDerivAt.fun_mul clmRe₂.hasFDerivAt).add
      (clmIm₂.hasFDerivAt.fun_mul clmIm₂.hasFDerivAt)))).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro w
  simp only [hopfGradCLM, add_apply, smul_apply, clmRe₁_apply, clmIm₁_apply,
    clmRe₂_apply, clmIm₂_apply, smul_eq_mul]; ring

/-- `hopfTwoForm` is not Kähler on `hopfPuncturedSurface` (`d hopfTwoForm ≠ 0`). -/
theorem not_isKahler_hopfTwoForm : ¬ hopfTwoForm.IsKahler (ℂ × ℂ) := by
  intro hkah
  set θ : SmoothForm 𝓘(ℝ, ℂ × ℂ) hopfPuncturedSurface ℝ 1 :=
    -mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction hopfLogNormSq)
  have hd_zero := (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp hkah.isClosed
  have hd_lck : mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 2 hopfTwoForm = SmoothForm.wedge θ hopfTwoForm :=
    (SmoothTwoForm.isLCKWith_iff.mp isLCKWith_hopfTwoForm).2.2
  rw [hd_zero] at hd_lck
  let p₀ : hopfPuncturedSurface := ⟨((1 : ℂ), (0 : ℂ)), by simp⟩
  let τ : TangentSpace 𝓘(ℝ, ℂ × ℂ) p₀ ≃L[ℝ] ℂ × ℂ :=
    (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) p₀).trans (NormedSpace.fromTangentSpace p₀.1)
  let e₀ := τ.symm (1, 0); let e₂ := τ.symm (0, 1); let e₃ := τ.symm (0, Complex.I)
  have hθ_apply (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p₀) : θ.1 p₀ ![v] = -2 * (τ v).1.re := by
    have hlog : (hopfLogNormSq : hopfPuncturedSurface → ℝ) =
        (Real.log ∘ hopfNormSqFun) ∘ Subtype.val := rfl
    have hd_log := (Real.hasDerivAt_log (hopfNormSqFun_pos p₀).ne').comp_hasFDerivAt
      p₀.1 (hasFDerivAt_hopfNormSqFun p₀.1)
    rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero, hlog,
      mvfderiv_comp_apply_of_differentiableAt hd_log.differentiableAt
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      mvfderiv_apply_eq_mfderiv_apply, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      hd_log.fderiv]
    have hp₀_norm : hopfNormSqFun p₀.1 = 1 := by simp [p₀, hopfNormSqFun]
    have hτv : (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) p₀ v : ℂ × ℂ) = τ v := rfl
    rw [hp₀_norm, hτv]; simp [p₀, hopfGradCLM]
  have hσ23 : hopfTwoForm.1 p₀ ![e₂, e₃] = 1 := by
    rw [hopfTwoForm_def, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, smoothExpReal_apply, ContMDiffMap.coe_neg, Pi.neg_apply, hopfLogNormSq_apply]
    have hp₀_log : Real.exp (-Real.log (Complex.normSq p₀.1.1 + Complex.normSq p₀.1.2)) = 1 := by
      simp [p₀]
    rw [hp₀_log, one_mul]
    exact (hopfBaseKahlerForm_eval p₀ (0, 1) (0, Complex.I)).trans (by simp)
  have heval := congrArg (fun γ : SmoothForm 𝓘(ℝ, ℂ × ℂ) hopfPuncturedSurface ℝ 3 ↦
    γ.1 p₀ (Matrix.vecCons e₀ ![e₂, e₃] ∘ Fin.cast (Nat.add_comm 1 2))) hd_lck
  have hw_kill (i : Fin 2) : θ.1 p₀ ![![e₂, e₃] i] = 0 := by
    fin_cases i <;>
      · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [hθ_apply]; simp [e₂, e₃]
  rw [show (0 : SmoothForm 𝓘(ℝ, ℂ × ℂ) hopfPuncturedSurface ℝ 3).1 p₀ _ = 0 from rfl,
    SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall _ _ _ _ e₀ ![e₂, e₃] hw_kill,
    ContinuousLinearMap.mul_apply', hθ_apply e₀, hσ23] at heval
  simp [e₀] at heval

/-- `hopfTwoForm` is not balanced on `hopfPuncturedSurface` (`finrank ℂ (ℂ × ℂ) = 2`). -/
theorem not_isBalanced_hopfTwoForm (hn : finrank ℂ (ℂ × ℂ) = 2) :
    ¬ hopfTwoForm.IsBalanced (ℂ × ℂ) hn :=
  mt (SmoothTwoForm.isBalanced_iff_isKahler_of_finrank_eq_two hn).mp not_isKahler_hopfTwoForm

private def hopfHalfDCLinear (z : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (hopfNormSqFun z * hopfNormSqFun z)⁻¹ •
    ((z.1.im • clmRe₁ - z.1.re • clmIm₁) + (z.2.im • clmRe₂ - z.2.re • clmIm₂))

private theorem hopfRealHalfDC_inChartAt_eventuallyEq (p : hopfPuncturedSurface) :
    RoughForm.inChartAt (realHalfDC (ℂ × ℂ) (smoothExpReal (-hopfLogNormSq))).1 p =ᶠ[𝓝 p.1]
      fun z : ℂ × ℂ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1)
        (hopfHalfDCLinear z) := by
  let φ := smoothExpReal (-hopfLogNormSq)
  have hmem : (hopfPuncturedSurface : Set (ℂ × ℂ)) ∈ 𝓝 p.1 :=
    hopfPuncturedSurface.isOpen.mem_nhds p.2
  have hsymm_coe : ∀ᶠ w in 𝓝 p.1, ((extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm w : ℂ × ℂ) = w := by
    filter_upwards [hmem] with w hw
    have hw_t : w ∈ (extChartAt 𝓘(ℝ, ℂ × ℂ) p).target := by rwa [Opens.extChartAt_opens_target]
    exact (Opens.coe_extChartAt_symm_apply hopfPuncturedSurface p hw_t).trans (by simp)
  filter_upwards [hmem, hsymm_coe.eventually_nhds] with z hz hloc
  have hz_t : z ∈ (extChartAt 𝓘(ℝ, ℂ × ℂ) p).target := by rwa [Opens.extChartAt_opens_target]
  set q : hopfPuncturedSurface := (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm z
  have hqz : (q : ℂ × ℂ) = z :=
    (Opens.coe_extChartAt_symm_apply hopfPuncturedSurface p hz_t).trans (by simp)
  have hmf_symm (v : ℂ × ℂ) :
      Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) q
        (mfderivWithin 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm
          (range 𝓘(ℝ, ℂ × ℂ)) z v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).symm v := by
    refine (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).injective ?_
    rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).apply_symm_apply, modelWithCornersSelf_coe,
      range_id, mfderivWithin_univ]
    have hsd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm z :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) p z hz_t).mdifferentiableWithinAt
        (by simp) |>.mdifferentiableAt ((isOpen_extChartAt_target p).mem_nhds hz_t)
    have hcomp := mfderiv_comp_apply z
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero (x := q)) hsd
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
    have hid : (Subtype.val ∘ (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm : ℂ × ℂ → ℂ × ℂ) =ᶠ[𝓝 z] id := hloc
    have hlhs : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((Subtype.val ∘ (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm) z)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Subtype.val ∘ (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm) z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = v := by
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
        mvfderiv_eq_fderiv_apply, hid.fderiv_eq, fderiv_id,
        NormedSpace.fromTangentSpace_symm_apply, ContinuousLinearMap.id_apply]
    exact (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1) hcomp.symm).trans hlhs
  have hφ_eq : (φ : hopfPuncturedSurface → ℝ) =
      (fun w : ℂ × ℂ ↦ (hopfNormSqFun w)⁻¹) ∘ Subtype.val := by
    funext y; dsimp only [φ, Function.comp_apply]
    rw [smoothExpReal_apply, ContMDiffMap.coe_neg, Pi.neg_apply, hopfLogNormSq_apply,
      Real.exp_neg, show Complex.normSq y.1.1 + Complex.normSq y.1.2 = hopfNormSqFun y.1 from rfl,
      Real.exp_log (hopfNormSqFun_pos y)]
  have hd_inv : HasFDerivAt (fun w : ℂ × ℂ ↦ (hopfNormSqFun w)⁻¹)
      ((-(hopfNormSqFun q.1 ^ 2)⁻¹) • hopfGradCLM q.1) q.1 :=
    (hasDerivAt_inv (hopfNormSqFun_pos q).ne').comp_hasFDerivAt q.1
      (hasFDerivAt_hopfNormSqFun q.1)
  ext v
  set u₀ := mfderivWithin 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm
    (range 𝓘(ℝ, ℂ × ℂ)) z (v 0)
  have hv0 : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
      (extChartAt 𝓘(ℝ, ℂ × ℂ) p).symm (range 𝓘(ℝ, ℂ × ℂ)) z (v i)) = ![u₀] := by
    ext i; fin_cases i; rfl
  rw [RoughForm.inChartAt_apply, hv0, realHalfDC_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  have hJu : Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) q
      (ofComplexManifold (ℂ × ℂ) hopfPuncturedSurface q u₀) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).symm (Complex.I • v 0) := by
    have hJsub : IsPseudoholomorphic (ofComplexManifold (ℂ × ℂ) hopfPuncturedSurface)
        (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) Subtype.val :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr
        ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ × ℂ))
          (U := hopfPuncturedSurface)).mdifferentiable one_ne_zero)
    have hcomm := (isPseudoholomorphic_iff.mp hJsub q).mfderiv_apply_commute u₀
    rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, hmf_symm (v 0)] at hcomm
    rw [hcomm]
    refine (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).injective ?_
    rw [fromTangentSpace_ofComplexManifold_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).apply_symm_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).apply_symm_apply]
  change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, ℂ × ℂ) (φ : hopfPuncturedSurface → ℝ) q
    (ofComplexManifold (ℂ × ℂ) hopfPuncturedSurface q u₀) = _
  rw [hφ_eq, mvfderiv_comp_apply_of_differentiableAt hd_inv.differentiableAt
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    mvfderiv_apply_eq_mfderiv_apply, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    hJu, NormedSpace.fromTangentSpace_symm_apply, hd_inv.fderiv, hqz]
  simp only [hopfHalfDCLinear, hopfGradCLM, smul_apply, add_apply, sub_apply,
    clmRe₁_apply, clmIm₁_apply, clmRe₂_apply, clmIm₂_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, sq]; ring

private theorem hopfRealIDelDelBar_harmonic_sum (p : hopfPuncturedSurface) :
    let φ := smoothExpReal (-hopfLogNormSq)
    let τ : TangentSpace 𝓘(ℝ, ℂ × ℂ) p ≃L[ℝ] ℂ × ℂ :=
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) p).trans (NormedSpace.fromTangentSpace p.1)
    (realIDelDelBar (ℂ × ℂ) φ).1 p ![τ.symm (1, 0), τ.symm (Complex.I, 0)] +
      (realIDelDelBar (ℂ × ℂ) φ).1 p ![τ.symm (0, 1), τ.symm (0, Complex.I)] = 0 := by
  intro φ τ
  let Θ : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (hopfHalfDCLinear z)
  have hchart_self : extChartAt 𝓘(ℝ, ℂ × ℂ) p p = p.1 := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hmext : (realIDelDelBar (ℂ × ℂ) φ).1 p = extDeriv Θ p.1 := by
    rw [coe_realIDelDelBar, mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ,
      hchart_self]
    exact (hopfRealHalfDC_inChartAt_eventuallyEq p).extDeriv_eq
  have hR_pos : 0 < hopfNormSqFun p.1 := hopfNormSqFun_pos p
  have hR_sq_ne : hopfNormSqFun p.1 * hopfNormSqFun p.1 ≠ 0 := mul_ne_zero hR_pos.ne' hR_pos.ne'
  have hd_Theta : DifferentiableAt ℝ Θ p.1 := by
    have h1 := ((contDiff_hopfNormSqFun.mul contDiff_hopfNormSqFun).differentiable (by simp)
      p.1).inv hR_sq_ne
    have h2 : DifferentiableAt ℝ (fun z : ℂ × ℂ ↦ (z.1.im • clmRe₁ - z.1.re • clmIm₁) +
        (z.2.im • clmRe₂ - z.2.re • clmIm₂)) p.1 :=
      (((clmIm₁.differentiableAt.smul_const clmRe₁).sub
        (clmRe₁.differentiableAt.smul_const clmIm₁)).add
        ((clmIm₂.differentiableAt.smul_const clmRe₂).sub
          (clmRe₂.differentiableAt.smul_const clmIm₂)))
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp p.1 (h1.smul h2)
  have hτ_symm (a : ℂ × ℂ) : (τ.symm a : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) = a := by
    change (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) p).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm a) = a
    rw [Manifold.tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  have hτ_vec (u w : ℂ × ℂ) : (![τ.symm u, τ.symm w] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) p) =
      (![u, w] : Fin 2 → ℂ × ℂ) := by funext i; fin_cases i <;> exact hτ_symm _
  have hpair (u w : ℂ × ℂ) : (realIDelDelBar (ℂ × ℂ) φ).1 p ![τ.symm u, τ.symm w] =
      fderiv ℝ (fun z : ℂ × ℂ ↦ hopfHalfDCLinear z w) p.1 u -
        fderiv ℝ (fun z : ℂ × ℂ ↦ hopfHalfDCLinear z u) p.1 w := by
    rw [hτ_vec u w]
    exact (congrArg (fun A : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u, w]) hmext).trans
      (extDeriv_apply_pair_of_differentiableAt hd_Theta u w)
  rw [hpair (1, 0) (Complex.I, 0), hpair (0, 1) (0, Complex.I)]
  set R₀ := hopfNormSqFun p.1; let dR₀ := hopfGradCLM p.1
  have hd_inv2 : HasFDerivAt (fun z : ℂ × ℂ ↦ (hopfNormSqFun z * hopfNormSqFun z)⁻¹)
      ((-2 * R₀ * (R₀ * R₀)⁻¹ * (R₀ * R₀)⁻¹) • dR₀) p.1 := by
    have hsq : HasFDerivAt (fun z : ℂ × ℂ ↦ hopfNormSqFun z * hopfNormSqFun z) ((2 * R₀) • dR₀)
        p.1 := ((hasFDerivAt_hopfNormSqFun p.1).fun_mul
      (hasFDerivAt_hopfNormSqFun p.1)).congr_fderiv <| by
        apply ContinuousLinearMap.ext; intro w; simp [R₀, dR₀, smul_eq_mul]; ring
    refine ((hasDerivAt_inv hR_sq_ne).comp_hasFDerivAt p.1 hsq).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp [sq, smul_eq_mul]; ring
  let B (u : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
    (u.1.re • clmIm₁ - u.1.im • clmRe₁) + (u.2.re • clmIm₂ - u.2.im • clmRe₂)
  have hLz_deriv (u : ℂ × ℂ) : HasFDerivAt (fun z : ℂ × ℂ ↦ hopfHalfDCLinear z u)
      ((R₀ * R₀)⁻¹ • B u + (B u p.1 * (-2 * R₀ * (R₀ * R₀)⁻¹ * (R₀ * R₀)⁻¹)) • dR₀) p.1 := by
    have heq : (fun z : ℂ × ℂ ↦ hopfHalfDCLinear z u) =
        fun z ↦ (hopfNormSqFun z * hopfNormSqFun z)⁻¹ * B u z := by
      funext z; simp only [hopfHalfDCLinear, B, smul_apply, add_apply, sub_apply, clmRe₁_apply,
        clmIm₁_apply, clmRe₂_apply, clmIm₂_apply, smul_eq_mul]; ring
    rw [heq]; refine (hd_inv2.fun_mul (B u).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp [R₀, smul_eq_mul]; ring
  rw [(hLz_deriv (Complex.I, 0)).fderiv, (hLz_deriv (1, 0)).fderiv,
    (hLz_deriv (0, Complex.I)).fderiv, (hLz_deriv (0, 1)).fderiv]
  simp only [B, dR₀, hopfGradCLM, add_apply, sub_apply, smul_apply, clmRe₁_apply, clmIm₁_apply,
    clmRe₂_apply, clmIm₂_apply, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  have hsum_sq : p.1.1.re * p.1.1.re + p.1.1.im * p.1.1.im +
      (p.1.2.re * p.1.2.re + p.1.2.im * p.1.2.im) = R₀ := by
    simp [R₀, hopfNormSqFun, Complex.normSq_apply]
  have hinv_cancel : (R₀ * R₀) * (R₀ * R₀)⁻¹ = 1 := mul_inv_cancel₀ hR_sq_ne
  linear_combination
    4 * R₀ * (R₀ * R₀)⁻¹ * (R₀ * R₀)⁻¹ * hsum_sq + 4 * (R₀ * R₀)⁻¹ * hinv_cancel

private def complexTwoSpaceRealEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ where
  toFun f := (⟨f 0, f 1⟩, ⟨f 2, f 3⟩)
  invFun z := ![z.1.re, z.1.im, z.2.re, z.2.im]
  map_add' _ _ := by apply Prod.ext <;> apply Complex.ext <;> simp
  map_smul' _ _ := by apply Prod.ext <;> apply Complex.ext <;> simp
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv z := by apply Prod.ext <;> apply Complex.ext <;> rfl

/-- `hopfTwoForm` is strong Kähler with torsion (`IsSKT`) on `hopfPuncturedSurface`, because the
conformal factor `|z|⁻²` is harmonic in real dimension `4`. -/
theorem isSKT_hopfTwoForm : hopfTwoForm.IsSKT (ℂ × ℂ) := by
  refine SmoothTwoForm.isSKT_iff.mpr ⟨isHermitian_hopfTwoForm, ?_⟩
  rw [hopfTwoForm_def]
  refine (del_delBar_mapCoeff_funSMul_eq_zero_iff (smoothExpReal (-hopfLogNormSq))
    isKahler_hopfBaseKahlerForm.isClosed
    isKahler_hopfBaseKahlerForm.isHermitian.isRealOneOne).mpr ?_
  ext p v
  suffices hA : (SmoothForm.wedge (realIDelDelBar (ℂ × ℂ) (smoothExpReal (-hopfLogNormSq)))
      (SmoothForm.mpullback Subtype.val contMDiff_subtype_val
        complexTwoSpaceStdKahlerForm)).1 p = 0 by rw [hA]; rfl
  let τ : TangentSpace 𝓘(ℝ, ℂ × ℂ) p ≃L[ℝ] ℂ × ℂ :=
    (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) p).trans (NormedSpace.fromTangentSpace p.1)
  let bp : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
    ((Pi.basisFun ℝ (Fin 4)).map complexTwoSpaceRealEquiv).map τ.symm.toLinearEquiv
  refine (ContinuousAlternatingMap.map_basis_eq_zero_iff _ bp).mp ?_
  have hbp : (bp : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) p) =
      ![τ.symm (1, 0), τ.symm (Complex.I, 0), τ.symm (0, 1), τ.symm (0, Complex.I)] := by
    funext i; fin_cases i <;> (rw [Basis.map_apply, Basis.map_apply, Pi.basisFun_apply]; rfl)
  rw [hbp, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_mul_apply_two_two,
    hopfBaseKahlerForm_eval p (0, 1) (0, Complex.I),
    hopfBaseKahlerForm_eval p (Complex.I, 0) (0, Complex.I),
    hopfBaseKahlerForm_eval p (Complex.I, 0) (0, 1),
    hopfBaseKahlerForm_eval p (1, 0) (0, Complex.I),
    hopfBaseKahlerForm_eval p (1, 0) (0, 1),
    hopfBaseKahlerForm_eval p (1, 0) (Complex.I, 0)]
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
  linarith [hopfRealIDelDelBar_harmonic_sum p]

/-- `hopfTwoForm` is Gauduchon on `hopfPuncturedSurface` (`finrank ℂ (ℂ × ℂ) = 2`). -/
theorem isGauduchon_hopfTwoForm (hn : finrank ℂ (ℂ × ℂ) = 2) :
    hopfTwoForm.IsGauduchon (ℂ × ℂ) hn :=
  (SmoothTwoForm.isSKT_iff_isGauduchon_of_finrank_eq_two hn).mp isSKT_hopfTwoForm

/-- **Punctured-`ℂ²` Hopf SKT and LCK non-Kähler separation theorem**:
on `hopfPuncturedSurface = (ℂ × ℂ) \ {0}`, `hopfTwoForm = (|z₁|² + |z₂|²)⁻¹ ω_std` is
simultaneously Hermitian, locally conformally Kähler with Lee `1`-form `-d(hopfLogNormSq)`,
strong Kähler with torsion (`IsSKT`), and Gauduchon, yet neither balanced nor Kähler. -/
theorem isSKT_and_isLCKWith_and_not_isKahler_hopfTwoForm
    (hn : finrank ℂ (ℂ × ℂ) = 2) :
    hopfTwoForm.IsHermitian (ℂ × ℂ) ∧
      hopfTwoForm.IsLCKWith (ℂ × ℂ)
        (-mextDerivₗ 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.ofFunction hopfLogNormSq)) ∧
      hopfTwoForm.IsSKT (ℂ × ℂ) ∧
      hopfTwoForm.IsGauduchon (ℂ × ℂ) hn ∧
      ¬ hopfTwoForm.IsBalanced (ℂ × ℂ) hn ∧
      ¬ hopfTwoForm.IsKahler (ℂ × ℂ) :=
  ⟨isHermitian_hopfTwoForm, isLCKWith_hopfTwoForm, isSKT_hopfTwoForm,
    isGauduchon_hopfTwoForm hn, not_isBalanced_hopfTwoForm hn, not_isKahler_hopfTwoForm⟩

end HermitianManifold
