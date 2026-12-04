module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# `ℂℙⁿ` Holomorphic Form Vanishing and Holomorphic Kähler Normal Coordinates

This module provides two self-contained analytic and Kähler geometry building blocks (the companion
file `KollarFlatKahler.lean` develops the pointwise Hermitian exterior algebra, Enoki's pointwise
positivity identity, and the flat and normal-coordinate Kähler identities):

1. **Global holomorphic `(q, 0)`-form vanishing on `ℂℙⁿ` (`q ≥ 1`)**:
   `AlgebraicGeometry.Kollar.eq_zero_of_delBar_typeForm_complexProjectiveSpace`, proved
   elementarily via Liouville's theorem on affine coordinate lines.
2. **Explicit quadratic holomorphic Kähler normal coordinates** (Griffiths–Harris p. 107 /
   Huybrechts Prop. 3.1.12):
   * `AlgebraicGeometry.Kollar.exists_mul_conjTranspose_eq_one`: spectral normalization
     `B * h₀ * Bᴴ = 1` for any positive-definite Hermitian matrix `h₀`.
   * `AlgebraicGeometry.Kollar.kahler_closed_implies_deriv_symm`: closedness of the Hermitian
     `(1, 1)`-form `ω_h(z) = (i/2) ∑_{a,b} h_{ab}(z) dz_a ∧ d z̄_b` at `0` implies symmetry
     `∂h_{ij}/∂z_k(0) = ∂h_{kj}/∂z_i(0)`.
   * `AlgebraicGeometry.Kollar.kahler_normal_coordinates` and
     `AlgebraicGeometry.Kollar.kahler_normal_coordinates_of_closed`: explicit local
     biholomorphism `φ` at `0` (with holomorphic local inverse `ψ`) in which the pulled-back
     metric `h̃` satisfies `h̃(0) = 1` and all first derivatives of `h̃`, `h̃⁻¹`, and `det h̃`
     vanish at `0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Function Set Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate ComplexOrder Matrix

namespace AlgebraicGeometry.Kollar

/-! ### Part 1: Vanishing of global holomorphic `(q, 0)`-forms on `ℂℙⁿ` (`q ≥ 1`) -/

section ProjectiveVanishing

private lemma isOfType_zero_right_curryLeft_I {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {q : ℕ} {η : E [⋀^Fin (q + 1)]→L[ℝ] ℂ}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) (q + 1) 0) (v : E) :
    η.curryLeft (Complex.I • v) = Complex.I • η.curryLeft v := by
  let J : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have hJ : ∀ w : E, J (J w) = -w := fun w ↦ by simp [J, smul_smul]
  have hint (w : E) :
      (J.alternatingDerivation η).curryLeft w =
        J.alternatingDerivation (η.curryLeft w) + η.curryLeft (J w) := by
    ext u
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.add_apply, ContinuousLinearMap.alternatingDerivation_apply,
      Fin.sum_univ_succ, Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ,
      ← Fin.cons_update]
    exact add_comm _ _
  have h1 : J.alternatingDerivation (η.curryLeft v) =
      ((q + 1 : ℂ) * Complex.I) • η.curryLeft v - η.curryLeft (J v) := by
    have h := hint v
    rw [hη.alternatingDerivation_eq, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
    have h' : (((q : ℂ) + 1) * Complex.I) • η.curryLeft v =
        J.alternatingDerivation (η.curryLeft v) + η.curryLeft (J v) := by
      ext u
      have := congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ A u) h
      simpa using this
    exact eq_sub_of_add_eq h'.symm
  have h2 : J.alternatingDerivation (η.curryLeft (J v)) =
      ((q + 1 : ℂ) * Complex.I) • η.curryLeft (J v) + η.curryLeft v := by
    have h := hint (J v)
    rw [hη.alternatingDerivation_eq, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      hJ v, map_neg] at h
    have h' : (((q : ℂ) + 1) * Complex.I) • η.curryLeft (J v) =
        J.alternatingDerivation (η.curryLeft (J v)) - η.curryLeft v := by
      ext u
      have := congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ A u) h
      simpa [sub_eq_add_neg] using this
    exact eq_add_of_sub_eq h'.symm
  set ψ : E [⋀^Fin q]→L[ℝ] ℂ := η.curryLeft v + Complex.I • η.curryLeft (J v)
  have hderiv : J.alternatingDerivation ψ = ((q + 2 : ℂ) * Complex.I) • ψ := by
    ext u
    have ha := congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ A u) h1
    have hb := congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ A u) h2
    simp only [ψ, map_add, map_smul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply] at ha hb ⊢
    rw [ha, hb]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hψ : ψ = 0 := by
    rw [← J.sum_typeProjection ψ]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have heq := J.typeProjection_alternatingDerivation hJ (p := pq.1) (q := pq.2) ψ
    rw [hderiv, map_smul] at heq
    have hdiff : ((q + 2 : ℂ) * Complex.I - ((pq.1 : ℂ) - pq.2) * Complex.I) •
        J.typeProjection pq.1 pq.2 ψ = 0 := by
      ext u
      have hu := congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ A u) heq
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply, smul_eq_mul] at hu ⊢
      linear_combination hu
    refine (smul_eq_zero.mp hdiff).resolve_left fun hsc ↦ ?_
    have hmul : ((q + 2 : ℂ) - ((pq.1 : ℂ) - pq.2)) * Complex.I = 0 := by
      linear_combination hsc
    have hre := congrArg Complex.re ((mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero)
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.re_ofNat,
      Complex.zero_re] at hre
    have h1' : (pq.1 : ℝ) ≤ q := by exact_mod_cast (Nat.le.intro hpq)
    have h2' : (0 : ℝ) ≤ pq.2 := Nat.cast_nonneg pq.2
    linarith
  have hψ' : Complex.I • η.curryLeft (J v) = -η.curryLeft v := eq_neg_of_add_eq_zero_right hψ
  have := congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ (-Complex.I) • A) hψ'
  simpa [J, smul_smul] using this

private lemma isOfType_zero_right_map_smul_cons {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {q : ℕ} {η : E [⋀^Fin (q + 1)]→L[ℝ] ℂ}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) (q + 1) 0)
    (c : ℂ) (v : E) (w : Fin q → E) :
    η (Matrix.vecCons (c • v) w) = c * η (Matrix.vecCons v w) := by
  have hI : η (Matrix.vecCons (Complex.I • v) w) = Complex.I * η (Matrix.vecCons v w) := by
    simpa only [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
      congrArg (fun A : E [⋀^Fin q]→L[ℝ] ℂ ↦ A w) (isOfType_zero_right_curryLeft_I hη v)
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← Complex.re_smul_add_im_smul c v]
  rw [hc, ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
    ContinuousAlternatingMap.vecCons_smul, hI]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

private lemma isOfType_zero_right_map_update_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {q : ℕ} {η : E [⋀^Fin q]→L[ℝ] ℂ}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) q 0)
    {dec : DecidableEq (Fin q)} (i : Fin q) (c : ℂ) (u : Fin q → E) (x : E) :
    η (@Function.update _ _ dec u i (c • x)) = c * η (@Function.update _ _ dec u i x) := by
  obtain rfl : dec = instDecidableEqFin q := Subsingleton.elim _ _
  cases q with
  | zero => exact Fin.elim0 i
  | succ m =>
    let v : Fin m → E := i.removeNth u
    have hupd (y : E) : Function.update u i y = i.insertNth y v := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.succAbove_ne, v, Fin.removeNth]
    rw [hupd (c • x), hupd x, η.map_insertNth', η.map_insertNth',
      isOfType_zero_right_map_smul_cons hη]
    simp only [zsmul_eq_mul]
    ring

private def isOfType_zero_right_toComplexAlternatingMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {q : ℕ} {η : E [⋀^Fin q]→L[ℝ] ℂ}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) q 0) :
    AlternatingMap ℂ E ℂ (Fin q) where
  toFun := η
  map_update_add' u i x y := η.map_update_add u i x y
  map_update_smul' u i c x := isOfType_zero_right_map_update_smul hη i c u x
  map_eq_zero_of_eq' u _ _ h hij := η.map_eq_zero_of_eq u h hij

private lemma differentiableAt_complex_of_real_fderiv_I {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hI : ∀ u : E, fderiv ℝ f z (Complex.I • u) = Complex.I * fderiv ℝ f z u) :
    DifferentiableAt ℂ f z := by
  let L : E →L[ℂ] ℂ :=
    { toFun := fderiv ℝ f z
      map_add' := map_add _
      map_smul' := fun c u ↦ by
        have hc : c • u = c.re • u + c.im • (Complex.I • u) :=
          (Complex.re_smul_add_im_smul c u).symm
        rw [hc, map_add, map_smul, map_smul, hI u]
        simp only [Complex.real_smul, RingHom.id_apply]
        rw [← mul_assoc, ← add_mul, Complex.re_add_im]; rfl
      cont := (fderiv ℝ f z).continuous }
  have hL : HasFDerivAt f L z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    convert hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt using 1
  exact hL.differentiableAt

/-- On a complex normed space `E`, every constant-vector evaluation `z ↦ η_z(v)` of a `∂̄`-closed
smooth `(q, 0)`-form `η` is entire (`Differentiable ℂ`). -/
theorem holomorphic_apply_of_delBar_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ℕ} (η : SmoothForm 𝓘(ℝ, E) E ℂ q)
    (hη : η.IsOfType (ofComplexManifold E E) q 0)
    (hd : (ofComplexManifold E E).delBar η = 0) (v : Fin q → E) :
    Differentiable ℂ (fun z : E ↦ η.1 z v) := by
  intro z
  let J : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  let Θ : E → E [⋀^Fin q]→L[ℝ] ℂ := fun y ↦ η.1 y
  have hΘ_diff : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 η.isSmoothForm).differentiable (by simp)
  have hc_diff : DifferentiableAt ℝ (fun y : E ↦ Θ y v) z :=
    (ContinuousAlternatingMap.apply ℝ E ℂ v).differentiableAt.comp z (hΘ_diff z)
  have hd_eq : mextDerivₗ 𝓘(ℝ, E) q η = (ofComplexManifold E E).del η := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hd, add_zero]
  have hd_type : (mextDerivₗ 𝓘(ℝ, E) q η).IsOfType (ofComplexManifold E E) (q + 1) 0 := by
    rw [hd_eq]; exact hη.del
  have hd_type_z : (extDeriv Θ z).IsOfType J (q + 1) 0 := by
    have h1 := hd_type.apply z
    rw [toEndomorphism_ofComplexManifold, mextDerivₗ_apply] at h1
    rwa [mextDeriv_eq_extDeriv η.1 z] at h1
  have hderiv_type (w : E) : (fderiv ℝ Θ z w).IsOfType J q 0 := by
    let T := (ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM ℂ
      (ContinuousLinearMap.id ℝ E) (ι := Fin q)).flip J
    have hT (β : E [⋀^Fin q]→L[ℝ] ℂ) : T β = J.alternatingDerivation β := by
      simp only [T, ContinuousLinearMap.flip_apply,
        ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply,
        ← ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap]
    have hfun : (fun y : E ↦ T (Θ y)) = fun y : E ↦ (((q : ℂ) - (0 : ℕ)) * Complex.I) • Θ y := by
      funext y
      rw [hT]
      have hy := hη.apply y
      rw [toEndomorphism_ofComplexManifold] at hy
      exact hy.alternatingDerivation_eq
    have hD1 : HasFDerivAt (fun y : E ↦ T (Θ y)) (T.comp (fderiv ℝ Θ z)) z :=
      T.hasFDerivAt.comp z (hΘ_diff z).hasFDerivAt
    have hD2 : HasFDerivAt (fun y : E ↦ (((q : ℂ) - (0 : ℕ)) * Complex.I) • Θ y)
        ((((q : ℂ) - (0 : ℕ)) * Complex.I) • fderiv ℝ Θ z) z :=
      (hΘ_diff z).hasFDerivAt.fun_const_smul _
    rw [hfun] at hD1
    have hDeq := hD1.unique hD2
    refine ContinuousAlternatingMap.isOfType_iff.2 ⟨by omega, ?_⟩
    have := congrArg (fun L : E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℂ ↦ L w) hDeq
    simpa [hT] using this
  change DifferentiableAt ℂ (fun y : E ↦ Θ y v) z
  refine differentiableAt_complex_of_real_fderiv_I hc_diff fun u ↦ ?_
  cases q with
  | zero =>
    have hL : extDeriv Θ z ![Complex.I • u] = Complex.I * extDeriv Θ z ![u] :=
      isOfType_zero_right_map_smul_cons hd_type_z Complex.I u ![]
    have heval (w : E) : extDeriv Θ z ![w] = fderiv ℝ (fun y : E ↦ Θ y v) z w := by
      rw [extDeriv_apply_fin_one]
      have hv : v = ![] := Subsingleton.elim _ _
      subst hv
      have h1 : HasFDerivAt (fun y : E ↦ Θ y ![])
          ((ContinuousAlternatingMap.apply ℝ E ℂ ![]).comp (fderiv ℝ Θ z)) z :=
        (ContinuousAlternatingMap.apply ℝ E ℂ ![]).hasFDerivAt.comp z (hΘ_diff z).hasFDerivAt
      rw [h1.fderiv]
      rfl
    simpa only [heval] using hL
  | succ m =>
    have hexp (w : E) :
        extDeriv Θ z (Matrix.vecCons w v) =
          fderiv ℝ (fun y : E ↦ Θ y v) z w +
            ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.1 + 1) •
              fderiv ℝ Θ z (v j) (Matrix.vecCons w (j.removeNth v)) := by
      rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
        have hrm : (0 : Fin (m + 2)).removeNth (Matrix.vecCons w v) = v := by
          ext i; simp [Fin.removeNth]
        rw [hrm]
        have h1 : HasFDerivAt (fun y : E ↦ Θ y v)
            ((ContinuousAlternatingMap.apply ℝ E ℂ v).comp (fderiv ℝ Θ z)) z :=
          (ContinuousAlternatingMap.apply ℝ E ℂ v).hasFDerivAt.comp z (hΘ_diff z).hasFDerivAt
        rw [h1.fderiv]
        rfl
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, Matrix.cons_val_succ]
        have hrm : j.succ.removeNth (Matrix.vecCons w v) = Matrix.vecCons w (j.removeNth v) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [Fin.removeNth, Fin.succAbove]
          | succ k => simp [Fin.removeNth, Fin.succ_succAbove_succ]
        rw [hrm, ← Int.cast_smul_eq_zsmul ℝ]
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hL : extDeriv Θ z (Matrix.vecCons (Complex.I • u) v) =
        Complex.I * extDeriv Θ z (Matrix.vecCons u v) :=
      isOfType_zero_right_map_smul_cons hd_type_z Complex.I u v
    rw [hexp (Complex.I • u), hexp u, mul_add, Finset.mul_sum] at hL
    have hsum :
        ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.1 + 1) •
            fderiv ℝ Θ z (v j) (Matrix.vecCons (Complex.I • u) (j.removeNth v)) =
          ∑ j : Fin (m + 1), Complex.I * ((-1 : ℝ) ^ (j.1 + 1) •
            fderiv ℝ Θ z (v j) (Matrix.vecCons u (j.removeNth v))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [isOfType_zero_right_map_smul_cons (hderiv_type (v j)) Complex.I u (j.removeNth v)]
      simp only [Complex.real_smul]
      ring
    rw [hsum] at hL
    exact add_right_cancel hL

private lemma eq_zero_of_eq_neg_inv_pow_mul {f g : ℂ → ℂ} {m : ℕ} (hm : 0 < m)
    (hf : Differentiable ℂ f) (hg : ContinuousAt g 0)
    (h : ∀ s ≠ 0, f s = -(s ^ m)⁻¹ * g s⁻¹) (t : ℂ) : f t = 0 := by
  have hinv : Tendsto (fun s : ℂ ↦ s⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hpow : Tendsto (fun s : ℂ ↦ (s⁻¹) ^ m) (cocompact ℂ) (𝓝 0) := by
    simpa [zero_pow hm.ne'] using hinv.pow m
  have hlim : Tendsto (fun s : ℂ ↦ -((s⁻¹) ^ m) * g s⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using hpow.neg.mul (hg.tendsto.comp hinv)
  refine hf.apply_eq_of_tendsto_cocompact t (hlim.congr' ?_)
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with s hs
  rw [h s (mem_compl_singleton_iff.1 hs), inv_pow]

/-- **Vanishing of global holomorphic `(q, 0)`-forms on `ℂℙⁿ` (`q ≥ 1`).**
Every `∂̄`-closed smooth `(q, 0)`-form on `ComplexProjectiveSpace n` with `0 < q` vanishes
identically, proved directly from Liouville's theorem along affine coordinate lines. -/
theorem eq_zero_of_delBar_typeForm_complexProjectiveSpace (n q : ℕ) (hq : 0 < q)
    (φ : (ofComplexManifold (Fin n → ℂ)
      (ComplexProjectiveSpace n)).typeForms (F := ℂ) q 0)
    (hφ : (ofComplexManifold (Fin n → ℂ)
      (ComplexProjectiveSpace n)).delBarType q 0 φ = 0) :
    φ = 0 := by
  let J := ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)
  have hφ_type : φ.1.IsOfType J q 0 := (J.mem_typeForms q 0 φ.1).1 φ.2
  have hφ_delBar : J.delBar φ.1 = 0 := by
    simpa only [coe_delBarType, ZeroMemClass.coe_zero] using congrArg Subtype.val hφ
  have hparam_eq (k : Fin (n + 1)) :
      (ComplexProjectiveSpace.affineParam k : (Fin n → ℂ) → ComplexProjectiveSpace n) =
        (ComplexProjectiveSpace.affineChart k).symm :=
    funext fun z ↦ (ComplexProjectiveSpace.affineChart_symm_apply k z).symm
  have hcont_param (k : Fin (n + 1)) :
      ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (ComplexProjectiveSpace.affineParam k) := by
    rw [hparam_eq k]
    simpa only [modelWithCornersSelf_restrictScalars] using
      (ComplexProjectiveSpace.contMDiff_affineChart_symm (n := n) k ∞).restrictScalars ℝ
  have hpseudo_param (k : Fin (n + 1)) :
      IsPseudoholomorphic (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) J
        (ComplexProjectiveSpace.affineParam k) := by
    rw [hparam_eq k]
    exact isPseudoholomorphic_ofComplexManifold_iff.2
      ((ComplexProjectiveSpace.contMDiff_affineChart_symm (n := n) k ∞).mdifferentiable
        (by simp))
  let η (k : Fin (n + 1)) : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ q :=
    SmoothForm.mpullback (ComplexProjectiveSpace.affineParam k) (hcont_param k) φ.1
  have hη_type (k : Fin (n + 1)) :
      (η k).IsOfType (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) q 0 :=
    hφ_type.mpullback (hcont_param k) (hpseudo_param k)
  have hη_delBar (k : Fin (n + 1)) :
      (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).delBar (η k) = 0 := by
    rw [← (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).mpullback_delBar
      (hcont_param k) (hpseudo_param k), hφ_delBar, map_zero]
  have hη_zero (k₀ : Fin (n + 1)) (a : Fin n → ℂ) : (η k₀).1 a = 0 := by
    have ha_type : ((η k₀).1 a).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) q 0 :=
      by simpa only [toEndomorphism_ofComplexManifold] using (hη_type k₀).apply a
    let A : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin q) :=
      isOfType_zero_right_toComplexAlternatingMap ha_type
    suffices hA : A = 0 by
      ext u; exact congrArg (fun B : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin q) ↦ B u) hA
    apply AlternatingMap.coe_multilinearMap_injective
    refine Module.Basis.ext_multilinear (fun _ : Fin q ↦ Pi.basisFun ℂ (Fin n)) fun idx ↦ ?_
    simp only [AlternatingMap.coe_multilinearMap, zero_apply]
    have hpi : (fun m : Fin q ↦ (Pi.basisFun ℂ (Fin n)) (idx m)) =
        fun m : Fin q ↦ Pi.single (idx m) (1 : ℂ) :=
      funext fun m ↦ Pi.basisFun_apply ℂ (Fin n) (idx m)
    rw [hpi]
    change (η k₀).1 a (fun m ↦ Pi.single (idx m) (1 : ℂ)) = 0
    by_cases hinj : Injective idx
    · let m₀ : Fin q := ⟨0, hq⟩
      let r : Fin n := idx m₀
      let l : Fin (n + 1) := k₀.succAbove r
      have hlk₀ : l ≠ k₀ := Fin.succAbove_ne k₀ r
      obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hlk₀.symm
      have hσ_ex (i : Fin n) (hi : i ≠ r) : ∃ j : Fin n, l.succAbove j = k₀.succAbove i :=
        Fin.exists_succAbove_eq (fun heq ↦ hi (Fin.succAbove_right_injective heq))
      let a' : Fin n → ℂ := Function.update a r 0
      let u₀ : Fin n → ℂ := fun j ↦
        if l.succAbove j = k₀ then 1
        else Fin.insertNth (α := fun _ ↦ ℂ) k₀ 1 a' (l.succAbove j)
      let v : Fin q → (Fin n → ℂ) := fun m ↦ Pi.single (idx m) (1 : ℂ)
      let wVec : Fin q → (Fin n → ℂ) := fun m ↦
        if hm : m = m₀ then u₀
        else Pi.single (hσ_ex (idx m) (fun h ↦ hm (hinj h))).choose (1 : ℂ)
      let F : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦
        ComplexProjectiveSpace.affineChart k₀ (ComplexProjectiveSpace.affineParam l z)
      have hF_apply (z : Fin n → ℂ) (i : Fin n) :
          F z i = Fin.insertNth (α := fun _ ↦ ℂ) l 1 z (k₀.succAbove i) /
            Fin.insertNth (α := fun _ ↦ ℂ) l 1 z k₀ := by
        simpa only [F, ComplexProjectiveSpace.affineChart_symm_apply] using
          ComplexProjectiveSpace.affineChart_transition l k₀ z i
      have hF_denom (z : Fin n → ℂ) :
          Fin.insertNth (α := fun _ ↦ ℂ) l 1 z k₀ = z j₀ := by
        rw [← hj₀, Fin.insertNth_apply_succAbove]
      have hF_r (z : Fin n → ℂ) : F z r = (z j₀)⁻¹ := by
        rw [hF_apply, hF_denom]
        simp [l]
      have hF_other (z : Fin n → ℂ) (i : Fin n) (hi : i ≠ r) :
          F z i = z (hσ_ex i hi).choose / z j₀ := by
        rw [hF_apply, hF_denom]
        conv_lhs => rw [← (hσ_ex i hi).choose_spec]
        rw [Fin.insertNth_apply_succAbove]
      have hu₀_j₀ : u₀ j₀ = 1 := by simp [u₀, hj₀]
      have hu₀_other (i : Fin n) (hi : i ≠ r) : u₀ (hσ_ex i hi).choose = a i := by
        have hne : l.succAbove (hσ_ex i hi).choose ≠ k₀ := by
          rw [(hσ_ex i hi).choose_spec]; exact Fin.succAbove_ne k₀ i
        simp only [u₀, ite_eq_right_iff.2 fun h ↦ absurd h hne, (hσ_ex i hi).choose_spec,
          Fin.insertNth_apply_succAbove, a', Function.update_of_ne hi]
      have hF_smul (w : ℂ) (hw : w ≠ 0) : F (w • u₀) = a' + w⁻¹ • Pi.single r (1 : ℂ) := by
        ext i
        by_cases hi : i = r
        · subst hi
          rw [hF_r, Pi.smul_apply, hu₀_j₀, smul_eq_mul, mul_one]
          simp [a']
        · rw [hF_other _ i hi, Pi.smul_apply, Pi.smul_apply, hu₀_other i hi, hu₀_j₀,
            smul_eq_mul, smul_eq_mul, mul_one, mul_div_cancel_left₀ _ hw]
          simp [a', hi]
      have hF_diffC (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ F (w • u₀) := by
        have hopen : w • u₀ ∈ ((ComplexProjectiveSpace.affineChart l).symm.trans
            (ComplexProjectiveSpace.affineChart k₀)).source := by
          refine ⟨(ComplexProjectiveSpace.affineChart_target l).symm ▸ Set.mem_univ _, ?_⟩
          rw [Set.mem_preimage, OpenPartialHomeomorph.symm_symm,
            ComplexProjectiveSpace.affineChart_symm_apply,
            ComplexProjectiveSpace.affineChart_source,
            ComplexProjectiveSpace.affineParam_mem_affineOpen_iff, hF_denom,
            Pi.smul_apply, hu₀_j₀, smul_eq_mul, mul_one]
          exact hw
        have hC := (ComplexProjectiveSpace.contDiffOn_affineChart_transition l k₀ ∞).contDiffAt
          (OpenPartialHomeomorph.open_source _ |>.mem_nhds hopen)
        have hF_eq : (((ComplexProjectiveSpace.affineChart l).symm.trans
            (ComplexProjectiveSpace.affineChart k₀)) : (Fin n → ℂ) → (Fin n → ℂ)) = F := by
          funext z
          simp [F, ComplexProjectiveSpace.affineChart_symm_apply]
        rw [hF_eq] at hC
        exact hC.differentiableAt (by simp)
      have hF_diff (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℝ F (w • u₀) :=
        (hF_diffC w hw).restrictScalars ℝ
      have hF_fderiv (w : ℂ) (hw : w ≠ 0) (u : Fin n → ℂ) :
          fderiv ℝ F (w • u₀) u = fderiv ℂ F (w • u₀) u := by
        rw [((hF_diffC w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
        rfl
      have hDF_u₀ (w : ℂ) (hw : w ≠ 0) :
          fderiv ℝ F (w • u₀) u₀ = (-(w ^ 2)⁻¹) • Pi.single r (1 : ℂ) := by
        rw [hF_fderiv w hw]
        have h1 : HasDerivAt (fun s : ℂ ↦ F (s • u₀)) (fderiv ℂ F (w • u₀) u₀) w := by
          have hlin : HasDerivAt (fun s : ℂ ↦ s • u₀) u₀ w := by
            simpa using (hasDerivAt_id w).smul_const u₀
          exact (hF_diffC w hw).hasFDerivAt.comp_hasDerivAt w hlin
        have h2 : HasDerivAt (fun s : ℂ ↦ a' + s⁻¹ • Pi.single r (1 : ℂ))
            ((-(w ^ 2)⁻¹) • Pi.single r (1 : ℂ)) w := by
          have hinv : HasDerivAt (fun s : ℂ ↦ s⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw
          simpa using (hinv.smul_const (Pi.single r (1 : ℂ))).const_add a'
        have hev : (fun s : ℂ ↦ a' + s⁻¹ • Pi.single r (1 : ℂ)) =ᶠ[𝓝 w]
            fun s : ℂ ↦ F (s • u₀) := by
          filter_upwards [eventually_ne_nhds hw] with s hs using (hF_smul s hs).symm
        exact (h1.congr_of_eventuallyEq hev).unique h2
      have hDF_other (w : ℂ) (hw : w ≠ 0) (i : Fin n) (hi : i ≠ r) :
          fderiv ℝ F (w • u₀) (Pi.single (hσ_ex i hi).choose (1 : ℂ)) =
            w⁻¹ • Pi.single i (1 : ℂ) := by
        rw [hF_fderiv w hw]
        set j := (hσ_ex i hi).choose
        have hj_spec : l.succAbove j = k₀.succAbove i := (hσ_ex i hi).choose_spec
        have hjne : j ≠ j₀ := fun h ↦ by
          rw [h, hj₀] at hj_spec
          exact Fin.succAbove_ne k₀ i hj_spec.symm
        have h1 : HasDerivAt (fun s : ℂ ↦ F (w • u₀ + s • Pi.single j (1 : ℂ)))
            (fderiv ℂ F (w • u₀) (Pi.single j (1 : ℂ))) 0 := by
          have hlin : HasDerivAt (fun s : ℂ ↦ w • u₀ + s • Pi.single j (1 : ℂ))
              (Pi.single j (1 : ℂ)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ))).const_add
              (w • u₀)
          have h0 : w • u₀ + (0 : ℂ) • Pi.single j (1 : ℂ) = w • u₀ := by simp
          have hF' := (hF_diffC w hw).hasFDerivAt
          rw [← h0] at hF'
          have hcomp := hF'.comp_hasDerivAt (0 : ℂ) hlin
          rwa [h0] at hcomp
        have h2 : HasDerivAt (fun s : ℂ ↦ F (w • u₀) + (s / w) • Pi.single i (1 : ℂ))
            (w⁻¹ • Pi.single i (1 : ℂ)) 0 := by
          have hd0 : HasDerivAt (fun s : ℂ ↦ s / w) (1 / w) 0 := (hasDerivAt_id (0 : ℂ)).div_const w
          simpa [one_div] using (hd0.smul_const (Pi.single i (1 : ℂ))).const_add (F (w • u₀))
        have heq_line (s : ℂ) :
            F (w • u₀) + (s / w) • Pi.single i (1 : ℂ) =
              F (w • u₀ + s • (Pi.single j (1 : ℂ) : Fin n → ℂ)) := by
          ext i'
          have hden : (w • u₀ + s • (Pi.single j (1 : ℂ) : Fin n → ℂ)) j₀ = w := by
            simp only [Pi.add_apply, Pi.smul_apply, hu₀_j₀, smul_eq_mul, mul_one,
              Pi.single_eq_of_ne hjne.symm, mul_zero, add_zero]
          have hden0 : (w • u₀) j₀ = w := by simp [hu₀_j₀]
          by_cases hi' : i' = r
          · subst hi'
            simp [hF_r, hden, hden0, hi.symm]
          · simp only [Pi.add_apply, Pi.smul_apply, hF_other _ i' hi', hden, hden0]
            by_cases hii : i' = i
            · subst hii
              simp [j, add_div]
            · have hne' : (hσ_ex i' hi').choose ≠ j := fun h ↦ by
                have h1' := (hσ_ex i' hi').choose_spec
                rw [h, hj_spec] at h1'
                exact hii (Fin.succAbove_right_injective h1'.symm)
              simp [hii, hne']
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall heq_line)).unique h2
      have hrel (w : ℂ) (hw : w ≠ 0) :
          (η l).1 (w • u₀) wVec =
            (-(w ^ (q + 1))⁻¹) * (η k₀).1 (a' + w⁻¹ • Pi.single r (1 : ℂ)) v := by
        have hev : ComplexProjectiveSpace.affineParam l =ᶠ[𝓝 (w • u₀)]
            ComplexProjectiveSpace.affineParam k₀ ∘ F := by
          have hopen : IsOpen {z : Fin n → ℂ | z j₀ ≠ 0} :=
            isOpen_ne.preimage (continuous_apply j₀)
          have hmem : w • u₀ ∈ {z : Fin n → ℂ | z j₀ ≠ 0} := by
            change (w • u₀) j₀ ≠ 0
            simp [hu₀_j₀, hw]
          filter_upwards [hopen.mem_nhds hmem] with z hz
          have hmem' : ComplexProjectiveSpace.affineParam l z ∈
              (ComplexProjectiveSpace.affineChart k₀).source := by
            rw [ComplexProjectiveSpace.affineChart_source,
              ComplexProjectiveSpace.affineParam_mem_affineOpen_iff, hF_denom]
            exact hz
          have hinv := (ComplexProjectiveSpace.affineChart k₀).left_inv hmem'
          rw [ComplexProjectiveSpace.affineChart_symm_apply] at hinv
          exact hinv.symm
        have hmp : (η l).1 (w • u₀) =
            TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) F (η k₀).1 (w • u₀) := by
          simp only [η, SmoothForm.coe_mpullback]
          rw [hev.mpullback_eq,
            mpullback_comp_at (hF_diff w hw).mdifferentiableAt
              ((hcont_param k₀ _).mdifferentiableAt (by simp))]
        have heval : (η l).1 (w • u₀) wVec =
            (η k₀).1 (a' + w⁻¹ • Pi.single r (1 : ℂ))
              (fun m : Fin q ↦ mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) F (w • u₀) (wVec m)) := by
          have h1 := congrArg (fun B : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ ↦ B wVec) hmp
          have h2 := TauCeti.mpullback_apply (I := 𝓘(ℝ, Fin n → ℂ)) (I' := 𝓘(ℝ, Fin n → ℂ))
            F (η k₀).1 (w • u₀) wVec
          rw [hF_smul w hw] at h2
          exact h1.trans h2
        rw [heval]
        have hmf (u : Fin n → ℂ) :
            mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) F (w • u₀) u = fderiv ℝ F (w • u₀) u := by
          simp [mfderiv_eq_fderiv]; rfl
        have hcomp_vec : (fun m : Fin q ↦
            mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) F (w • u₀) (wVec m)) =
            fun m : Fin q ↦ (if m = m₀ then -(w ^ 2)⁻¹ else w⁻¹) • v m := by
          ext m
          rw [hmf]
          by_cases hm : m = m₀
          · subst hm
            simp only [wVec, dite_true, ↓reduceIte, v, r, hDF_u₀ w hw]
            rfl
          · simp only [wVec, hm, ↓reduceDIte, ↓reduceIte, v]
            exact hDF_other w hw (idx m) (fun h ↦ hm (hinj h))
        rw [hcomp_vec]
        have hty : ((η k₀).1 (a' + w⁻¹ • Pi.single r (1 : ℂ))).IsOfType
            (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) q 0 := by
          simpa only [toEndomorphism_ofComplexManifold] using (hη_type k₀).apply _
        let B : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin q) :=
          isOfType_zero_right_toComplexAlternatingMap hty
        change B (fun m : Fin q ↦ (if m = m₀ then -(w ^ 2)⁻¹ else w⁻¹) • v m) = _
        rw [B.map_smul_univ]
        change (∏ m : Fin q, if m = m₀ then -(w ^ 2)⁻¹ else w⁻¹) * _ = _
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
        simp only [↓reduceIte]
        have hprod : ∏ m ∈ Finset.univ.erase m₀, (if m = m₀ then -(w ^ 2)⁻¹ else w⁻¹) =
            (w⁻¹) ^ (q - 1) := by
          have hcongr : ∏ m ∈ Finset.univ.erase m₀, (if m = m₀ then -(w ^ 2)⁻¹ else w⁻¹) =
              ∏ _m ∈ Finset.univ.erase m₀, w⁻¹ :=
            Finset.prod_congr rfl fun m hm ↦
              ite_eq_right_iff.2 fun h ↦ absurd h (Finset.ne_of_mem_erase hm)
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m₀),
            Finset.card_fin]
        rw [hprod]
        have hq1 : 2 + (q - 1) = q + 1 := by omega
        rw [neg_mul, inv_pow, ← mul_inv, ← pow_add, hq1]
      let f : ℂ → ℂ := fun t ↦ (η k₀).1 (a' + t • Pi.single r (1 : ℂ)) v
      let g : ℂ → ℂ := fun w ↦ (η l).1 (w • u₀) wVec
      have hf : Differentiable ℂ f := by
        have hc := holomorphic_apply_of_delBar_eq_zero (η k₀) (hη_type k₀) (hη_delBar k₀) v
        have hlin : Differentiable ℂ (fun t : ℂ ↦ a' + t • Pi.single r (1 : ℂ)) :=
          (differentiable_const a').add (by
            have hsm := ((ContinuousLinearMap.id ℂ ℂ).smulRight
              (Pi.single r (1 : ℂ) : Fin n → ℂ)).differentiable
            exact hsm)
        exact hc.comp hlin
      have hg : ContinuousAt g 0 := by
        let ψ : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ := fun z ↦ (η l).1 z
        have hcont_η : Continuous ψ :=
          (isSmoothForm_modelSpace_iff.1 (η l).isSmoothForm).continuous
        have hg_cont : Continuous g :=
          ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ wVec).continuous.comp hcont_η).comp
            (continuous_id.smul continuous_const)
        exact hg_cont.continuousAt
      have hfg (s : ℂ) (hs : s ≠ 0) : f s = -(s ^ (q + 1))⁻¹ * g s⁻¹ := by
        have h := hrel s⁻¹ (inv_ne_zero hs)
        rw [inv_inv] at h
        have h1 : g s⁻¹ = -(s ^ (q + 1) * f s) := by
          simpa only [f, g, inv_pow, inv_inv, neg_mul] using h
        calc f s = (s ^ (q + 1))⁻¹ * ((s ^ (q + 1)) * f s) := by
              rw [inv_mul_cancel_left₀ (pow_ne_zero _ hs)]
          _ = -(s ^ (q + 1))⁻¹ * g s⁻¹ := by rw [h1]; ring
      have hf0 := eq_zero_of_eq_neg_inv_pow_mul (Nat.succ_pos q) hf hg hfg (a r)
      have har : a' + a r • Pi.single r (1 : ℂ) = a := by
        ext i
        by_cases hi : i = r
        · subst hi; simp [a']
        · simp [a', hi]
      change (η k₀).1 (a' + a r • Pi.single r (1 : ℂ)) v = 0 at hf0
      rwa [har] at hf0
    · rw [Injective] at hinj
      push Not at hinj
      obtain ⟨m₁, m₂, hEq, hne⟩ := hinj
      exact ((η k₀).1 a).map_eq_zero_of_eq _ (congrArg (fun i ↦ Pi.single i (1 : ℂ)) hEq) hne
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨k₀, hk₀⟩ := ComplexProjectiveSpace.exists_mem_affineOpen x
  obtain ⟨a, rfl⟩ : ∃ a : Fin n → ℂ, ComplexProjectiveSpace.affineParam k₀ a = x := by
    refine ⟨ComplexProjectiveSpace.affineChart k₀ x, ?_⟩
    have hinv := (ComplexProjectiveSpace.affineChart k₀).left_inv
      ((ComplexProjectiveSpace.affineChart_source k₀).symm ▸ hk₀)
    rwa [ComplexProjectiveSpace.affineChart_symm_apply] at hinv
  ext v
  have hmd_chart : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (ComplexProjectiveSpace.affineChart k₀) (ComplexProjectiveSpace.affineParam k₀ a) := by
    have hc := (ComplexProjectiveSpace.contMDiffOn_affineChart (n := n) k₀ ∞).contMDiffAt
      ((ComplexProjectiveSpace.isOpen_affineOpen k₀).mem_nhds hk₀)
    have hr : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
        (ComplexProjectiveSpace.affineChart k₀) (ComplexProjectiveSpace.affineParam k₀ a) := by
      simpa only [modelWithCornersSelf_restrictScalars] using hc.restrictScalars ℝ
    exact hr.mdifferentiableAt (by simp)
  have hsurj (u : TangentSpace 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineParam k₀ a)) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineParam k₀) a
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineChart k₀)
          (ComplexProjectiveSpace.affineParam k₀ a) u) = u := by
    have hcomp_eq : ComplexProjectiveSpace.affineParam k₀ ∘
        ComplexProjectiveSpace.affineChart k₀ =ᶠ[𝓝 (ComplexProjectiveSpace.affineParam k₀ a)]
          id := by
      filter_upwards [(ComplexProjectiveSpace.isOpen_affineOpen k₀).mem_nhds hk₀] with y hy
      have hinv := (ComplexProjectiveSpace.affineChart k₀).left_inv
        ((ComplexProjectiveSpace.affineChart_source k₀).symm ▸ hy)
      rwa [ComplexProjectiveSpace.affineChart_symm_apply] at hinv
    have hchart_a : ComplexProjectiveSpace.affineChart k₀
        (ComplexProjectiveSpace.affineParam k₀ a) = a := by
      have h := (ComplexProjectiveSpace.affineChart k₀).right_inv
        ((ComplexProjectiveSpace.affineChart_target k₀).symm ▸ Set.mem_univ a)
      rwa [ComplexProjectiveSpace.affineChart_symm_apply] at h
    have hid : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (ComplexProjectiveSpace.affineParam k₀ ∘ ComplexProjectiveSpace.affineChart k₀)
        (ComplexProjectiveSpace.affineParam k₀ a) (ContinuousLinearMap.id ℝ _) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, Fin n → ℂ))
        (x := ComplexProjectiveSpace.affineParam k₀ a)).congr_of_eventuallyEq hcomp_eq
    have h1 : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineParam k₀)
        (ComplexProjectiveSpace.affineChart k₀ (ComplexProjectiveSpace.affineParam k₀ a))
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineParam k₀)
          (ComplexProjectiveSpace.affineChart k₀ (ComplexProjectiveSpace.affineParam k₀ a))) :=
      ((hcont_param k₀ _).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp_mf := h1.comp (ComplexProjectiveSpace.affineParam k₀ a) hmd_chart.hasMFDerivAt
    have hEq := congrArg (fun L ↦ L u) (hcomp_mf.mfderiv.symm.trans hid.mfderiv)
    simp only [ContinuousLinearMap.comp_apply] at hEq
    have h1' : mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineParam k₀)
        (ComplexProjectiveSpace.affineChart k₀ (ComplexProjectiveSpace.affineParam k₀ a)) =
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineParam k₀) a := by
      rw [hchart_a]
    rw [h1'] at hEq
    exact hEq
  let w : Fin (q + 0) → TangentSpace 𝓘(ℝ, Fin n → ℂ) a := fun m ↦
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace.affineChart k₀)
      (ComplexProjectiveSpace.affineParam k₀ a) (v m)
  have h0 : (η k₀).1 a w = 0 :=
    congrArg (fun B : (Fin n → ℂ) [⋀^Fin q]→L[ℝ] ℂ ↦ B w) (hη_zero k₀ a)
  have hmp : (η k₀).1 a w =
      φ.1.1 (ComplexProjectiveSpace.affineParam k₀ a)
        (fun m ↦ mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
          (ComplexProjectiveSpace.affineParam k₀) a (w m)) :=
    SmoothForm.mpullback_apply _ (hcont_param k₀) φ.1 a w
  have hv_eq : (fun m : Fin (q + 0) ↦ mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (ComplexProjectiveSpace.affineParam k₀) a (w m)) = v := funext fun m ↦ hsurj (v m)
  rw [hv_eq] at hmp
  exact hmp.symm.trans h0

end ProjectiveVanishing

/-! ### Part 2: Holomorphic Kähler normal coordinates -/

section KahlerNormalCoordinates

/-- Every Hermitian positive-definite complex matrix `h₀` can be congregated to the identity:
there exists an invertible `B` with `B * h₀ * Bᴴ = 1`. -/
theorem exists_mul_conjTranspose_eq_one {d : ℕ} {h₀ : Matrix (Fin d) (Fin d) ℂ}
    (hh₀ : h₀.PosDef) : ∃ B : Matrix (Fin d) (Fin d) ℂ, IsUnit B ∧ B * h₀ * Bᴴ = 1 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hh₀.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hh₀.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin d, 0 < ev i := hh₀.eigenvalues_pos
  have hU_mem := hh₀.isHermitian.eigenvectorUnitary.2
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU_mem
  have hstar_mul_U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU_mem
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (ev i))⁻¹ : ℂ)
  let Dinv : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (ev i) : ℂ)
  have hD_herm : Dᴴ = D := by
    ext i j; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hsqrt_ne (i : Fin d) : (Real.sqrt (ev i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hev_pos i)).ne'
  have hD_sq (i : Fin d) : ((Real.sqrt (ev i))⁻¹ : ℂ) * (ev i : ℂ) *
      ((Real.sqrt (ev i))⁻¹ : ℂ) = 1 := by
    have hsq : (Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ) = (ev i : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hev_pos i).le
    have hne := hsqrt_ne i
    rw [← hsq]; field_simp
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simp [hsqrt_ne i]
    · rfl
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simp [hsqrt_ne i]
    · rfl
  let B : Matrix (Fin d) (Fin d) ℂ := D * Uᴴ
  refine ⟨B, isUnit_iff_exists.2 ⟨U * Dinv, ?_, ?_⟩, ?_⟩
  · calc B * (U * Dinv) = D * (Uᴴ * U) * Dinv := by simp only [B, Matrix.mul_assoc]
      _ = D * Dinv := by rw [hstar_mul_U, Matrix.mul_one]
      _ = 1 := hDDinv
  · calc (U * Dinv) * B = U * (Dinv * D) * Uᴴ := by simp only [B, Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hDinvD, Matrix.mul_one]
      _ = 1 := hU_mul_star
  · have hspec : h₀ = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc,
        Matrix.star_eq_conjTranspose] using hh₀.isHermitian.spectral_theorem
    have hBstar : Bᴴ = U * D := by
      simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm]
    calc B * h₀ * Bᴴ
        = D * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * (Uᴴ * U) * D := by
          rw [hspec, hBstar]; simp only [B, Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * D := by
          rw [hstar_mul_U, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases h : i = j
          · subst h; simp [hD_sq i]
          · simp [h]

/-- Entrywise holomorphic Wirtinger derivative `∂h_{ij}/∂z_k(z)` of a matrix-valued function `h`
on `Fin d → ℂ`. -/
def wirtingerDelMat {d : ℕ} (h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (k : Fin d) (z : Fin d → ℂ) (i j : Fin d) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ h y i j) z (Pi.single k (1 : ℂ)) -
    Complex.I * fderiv ℝ (fun y ↦ h y i j) z (Pi.single k Complex.I))

/-- Entrywise antiholomorphic Wirtinger derivative `∂h_{ij}/∂z̄_k(z)` of a matrix-valued function
`h` on `Fin d → ℂ`. -/
def wirtingerDelBarMat {d : ℕ} (h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (k : Fin d) (z : Fin d → ℂ) (i j : Fin d) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ h y i j) z (Pi.single k (1 : ℂ)) +
    Complex.I * fderiv ℝ (fun y ↦ h y i j) z (Pi.single k Complex.I))

/-- Elementary `(1, 1)`-form `dz_a ∧ d z̄_b` on `Fin d → ℂ`, sending `(u, v)` to
`u_a conj(v_b) - v_a conj(u_b)`. -/
def dzWedgeDzBar (d : ℕ) (a b : Fin d) : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousLinearMap.toSpanSingleton ℂ
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
        (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) b)))).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) a))

@[simp] theorem dzWedgeDzBar_apply {d : ℕ} (a b : Fin d) (u v : Fin d → ℂ) :
    dzWedgeDzBar d a b ![u, v] = u a * conj (v b) - v a * conj (u b) := by
  rw [dzWedgeDzBar, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
    ((ContinuousLinearMap.toSpanSingleton ℂ
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
        (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) b)))).restrictScalars ℝ
      (ContinuousLinearMap.proj (R := ℝ) a (![u, v] i))) (i.removeNth ![u, v]) = _
  rw [Fin.sum_univ_two]
  have hrm0 : (0 : Fin 2).removeNth ![u, v] 0 = v := rfl
  have hrm1 : (1 : Fin 2).removeNth ![u, v] 0 = u := rfl
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  change u a * conj ((0 : Fin 2).removeNth ![u, v] 0 b) +
      -(v a * conj ((1 : Fin 2).removeNth ![u, v] 0 b)) = _
  rw [hrm0, hrm1]; ring

/-- The Hermitian `(1, 1)`-form `ω_h(z) = (i/2) ∑_{a, b} h_{ab}(z) dz_a ∧ d z̄_b` associated to a
matrix-valued Hermitian metric `h` on `Fin d → ℂ`. -/
def hermitianKahlerForm {d : ℕ} (h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ∑ a : Fin d, ∑ b : Fin d, (Complex.I / 2 * h z a b) • dzWedgeDzBar d a b

@[simp] theorem hermitianKahlerForm_apply {d : ℕ}
    (h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ) (z u v : Fin d → ℂ) :
    hermitianKahlerForm h z ![u, v] = (Complex.I / 2) *
      ∑ a : Fin d, ∑ b : Fin d, h z a b * (u a * conj (v b) - v a * conj (u b)) := by
  simp only [hermitianKahlerForm, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, dzWedgeDzBar_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma fderiv_hermitianKahlerForm {d : ℕ}
    {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hh : ∀ a b : Fin d, DifferentiableAt ℝ (fun z ↦ h z a b) 0) (u v w : Fin d → ℂ) :
    fderiv ℝ (hermitianKahlerForm h) 0 u ![v, w] =
      (Complex.I / 2) * ∑ a : Fin d, ∑ b : Fin d,
        fderiv ℝ (fun z ↦ h z a b) 0 u * (v a * conj (w b) - w a * conj (v b)) := by
  have hhd : HasFDerivAt (hermitianKahlerForm h)
      (∑ a : Fin d, ∑ b : Fin d,
        ((ContinuousLinearMap.toSpanSingleton ℂ (dzWedgeDzBar d a b)).restrictScalars ℝ).comp
          (((Complex.I / 2 : ℂ) • fderiv ℝ (fun z ↦ h z a b) 0))) 0 := by
    refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ ?_
    have h1 := (hh a b).hasFDerivAt.const_mul (Complex.I / 2)
    exact ((ContinuousLinearMap.toSpanSingleton ℂ (dzWedgeDzBar d a b)).restrictScalars ℝ
      ).hasFDerivAt.comp 0 h1
  rw [hhd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, dzWedgeDzBar_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Kähler closedness symmetry** (Griffiths–Harris p. 107 / Huybrechts Prop. 3.1.12):
if the associated `(1, 1)`-form `ω_h` is closed at `0` (`extDeriv (hermitianKahlerForm h) 0 = 0`),
then the holomorphic first derivatives satisfy `∂h_{ij}/∂z_k(0) = ∂h_{kj}/∂z_i(0)`. -/
theorem kahler_closed_implies_deriv_symm {d : ℕ}
    {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hh : ∀ a b : Fin d, DifferentiableAt ℝ (fun z ↦ h z a b) 0)
    (hclosed : extDeriv (hermitianKahlerForm h) 0 = 0) (i j k : Fin d) :
    wirtingerDelMat h k 0 i j = wirtingerDelMat h i 0 k j := by
  let e (p : Fin d) : Fin d → ℂ := Pi.single p (1 : ℂ)
  let f (p : Fin d) : Fin d → ℂ := Pi.single p Complex.I
  let T : (Fin d → ℂ) [⋀^Fin 3]→L[ℝ] ℂ := extDeriv (hermitianKahlerForm h) 0
  have hT0 (u v w : Fin d → ℂ) : T ![u, v, w] = 0 := by
    change extDeriv (hermitianKahlerForm h) 0 ![u, v, w] = 0; rw [hclosed]; rfl
  have hcomb0 :
      T ![e k, e i, e j] - Complex.I * T ![f k, e i, e j] - Complex.I * T ![e k, f i, e j] -
      T ![f k, f i, e j] + Complex.I * T ![e k, e i, f j] + T ![f k, e i, f j] +
      T ![e k, f i, f j] - Complex.I * T ![f k, f i, f j] = 0 := by simp [hT0]
  have hT_apply (u v w : Fin d → ℂ) : T ![u, v, w] =
      fderiv ℝ (hermitianKahlerForm h) 0 u ![v, w] -
      fderiv ℝ (hermitianKahlerForm h) 0 v ![u, w] +
      fderiv ℝ (hermitianKahlerForm h) 0 w ![u, v] := by
    rw [show T = extDeriv (hermitianKahlerForm h) 0 from rfl, extDeriv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    change ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
      fderiv ℝ (hermitianKahlerForm h) 0 (![u, v, w] m) (m.removeNth ![u, v, w]) = _
    rw [Fin.sum_univ_three]
    have h0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by ext m; fin_cases m <;> rfl
    have h1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by ext m; fin_cases m <;> rfl
    have h2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by ext m; fin_cases m <;> rfl
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h0, h1, h2]
    norm_num; ring
  have hD_comb (u : Fin d → ℂ) (p q : Fin d) (s : ℂ) :
      fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, e q] -
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, e q] +
        s * (Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, f q] +
          fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, f q]) =
      (Complex.I / 2) * ∑ a : Fin d, ∑ b : Fin d, fderiv ℝ (fun z ↦ h z a b) 0 u *
        ((e p a * conj (e q b) - e q a * conj (e p b)) -
         Complex.I * (f p a * conj (e q b) - e q a * conj (f p b)) +
         s * (Complex.I * (e p a * conj (f q b) - f q a * conj (e p b)) +
           (f p a * conj (f q b) - f q a * conj (f p b)))) := by
    simp only [fderiv_hermitianKahlerForm hh, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hD_eval (u : Fin d → ℂ) (p q : Fin d) :
      fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, e q] -
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, e q] +
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, f q] +
        fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, f q] =
      (2 * Complex.I) * fderiv ℝ (fun z ↦ h z p q) 0 u := by
    have hc := hD_comb u p q 1
    simp only [one_mul] at hc
    have hlhs : fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, e q] -
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, e q] +
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, f q] +
        fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, f q] =
        (Complex.I / 2) * ∑ a : Fin d, ∑ b : Fin d, fderiv ℝ (fun z ↦ h z a b) 0 u *
          (if a = p ∧ b = q then 4 else 0) := by
      have hreassoc : fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, e q] -
          Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, e q] +
          Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, f q] +
          fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, f q] =
          (Complex.I / 2) * ∑ a : Fin d, ∑ b : Fin d, fderiv ℝ (fun z ↦ h z a b) 0 u *
            ((e p a * conj (e q b) - e q a * conj (e p b)) -
             Complex.I * (f p a * conj (e q b) - e q a * conj (f p b)) +
             (Complex.I * (e p a * conj (f q b) - f q a * conj (e p b)) +
               (f p a * conj (f q b) - f q a * conj (f p b)))) := by linear_combination hc
      rw [hreassoc]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      by_cases hap : a = p <;> by_cases hbq : b = q <;> by_cases haq : a = q <;>
        by_cases hbp : b = p <;> by_cases hpq : p = q <;>
        simp [e, f, hap, hbq, haq, hbp, hpq, Ne.symm, Complex.ext_iff] <;> norm_num
    rw [hlhs]; simp only [mul_ite, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp; ring
      · intro b _ hbq; simp [hbq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro a _ hap; simp [hap]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hD_hol_hol (u : Fin d → ℂ) (p q : Fin d) :
      fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, e q] -
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, e q] -
        Complex.I * fderiv ℝ (hermitianKahlerForm h) 0 u ![e p, f q] -
        fderiv ℝ (hermitianKahlerForm h) 0 u ![f p, f q] = 0 := by
    have hc := hD_comb u p q (-1)
    have hzero (a b : Fin d) :
        (e p a * conj (e q b) - e q a * conj (e p b)) -
        Complex.I * (f p a * conj (e q b) - e q a * conj (f p b)) +
        (-1 : ℂ) * (Complex.I * (e p a * conj (f q b) - f q a * conj (e p b)) +
          (f p a * conj (f q b) - f q a * conj (f p b))) = 0 := by
      by_cases hap : a = p <;> by_cases hbq : b = q <;> by_cases haq : a = q <;>
        by_cases hbp : b = p <;> by_cases hpq : p = q <;>
        simp [e, f, hap, hbq, haq, hbp, hpq, Ne.symm, Complex.ext_iff]
    simp only [hzero, mul_zero, Finset.sum_const_zero] at hc
    linear_combination hc
  simp only [hT_apply] at hcomb0
  have h1 := hD_eval (e k) i j; have h2 := hD_eval (f k) i j
  have h3 := hD_eval (e i) k j; have h4 := hD_eval (f i) k j
  have h5 := hD_hol_hol (e j) k i; have h6 := hD_hol_hol (f j) k i
  have hstep :
      (2 * Complex.I) * fderiv ℝ (fun z ↦ h z i j) 0 (e k) -
      Complex.I * ((2 * Complex.I) * fderiv ℝ (fun z ↦ h z i j) 0 (f k)) -
      (2 * Complex.I) * fderiv ℝ (fun z ↦ h z k j) 0 (e i) +
      Complex.I * ((2 * Complex.I) * fderiv ℝ (fun z ↦ h z k j) 0 (f i)) +
      0 + Complex.I * 0 = 0 := by
    rw [← h1, ← h2, ← h3, ← h4]
    nth_rw 1 [← h5]
    nth_rw 1 [← h6]
    rw [← hcomb0]
    ring_nf; simp [Complex.I_sq]; ring
  have hdiff : (4 * Complex.I) * (wirtingerDelMat h k 0 i j - wirtingerDelMat h i 0 k j) = 0 := by
    simp only [wirtingerDelMat]; linear_combination hstep
  have hne : (4 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hne)

/-- Complex Jacobian matrix `(J_φ w)_{ab} = (D_ℂ φ(w)(e_b))_a` of a map
`φ : (Fin d → ℂ) → (Fin d → ℂ)`. -/
def complexJacobian {d : ℕ} (φ : (Fin d → ℂ) → (Fin d → ℂ)) (w : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦ fderiv ℂ φ w (Pi.single b (1 : ℂ)) a

/-- Pullback of a Hermitian metric `h` along a holomorphic map `φ`:
`h̃(w) = (J_φ(w))ᵀ * h(φ(w)) * (J_φ(w))ᵀᴴ`, so `ω_{h̃} = φ^* ω_h`. -/
def pullbackHermitianMetric {d : ℕ}
    (h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ) (φ : (Fin d → ℂ) → (Fin d → ℂ))
    (w : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (complexJacobian φ w)ᵀ * h (φ w) * (complexJacobian φ w)ᵀᴴ

/-- Pulling back a Hermitian matrix produces a Hermitian matrix. -/
theorem pullbackHermitianMetric_isHermitian {d : ℕ}
    {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ} (φ : (Fin d → ℂ) → (Fin d → ℂ)) {w : Fin d → ℂ}
    (hh : (h (φ w)).IsHermitian) : (pullbackHermitianMetric h φ w).IsHermitian := by
  change (pullbackHermitianMetric h φ w)ᴴ = pullbackHermitianMetric h φ w
  simp only [pullbackHermitianMetric, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]

private lemma hasFDerivAt_finset_prod_zero {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin d → ℂ) → ℂ) (hg : ∀ i ∈ s, HasFDerivAt (g i) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) :
    HasFDerivAt (fun z ↦ ∏ i ∈ s, g i z) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasFDerivAt_const (1 : ℂ) (0 : Fin d → ℂ)
  | insert a t ha ih =>
    have hfun : (fun z ↦ ∏ i ∈ insert a t, g i z) = fun z ↦ g a z * ∏ i ∈ t, g i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hfun]
    have h1 := (hg a (Finset.mem_insert_self a t)).fun_mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have h0 : g a 0 • (0 : (Fin d → ℂ) →L[ℝ] ℂ) +
        (∏ i ∈ t, g i 0) • (0 : (Fin d → ℂ) →L[ℝ] ℂ) = 0 := by ext v; simp
    rwa [h0] at h1

/-- If every entry of a matrix-valued map `h` has zero Fréchet derivative at `0`, then
`z ↦ (h z).det` has zero Fréchet derivative at `0`. -/
theorem hasFDerivAt_det_zero {d : ℕ} {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hh : ∀ i j : Fin d, HasFDerivAt (fun z ↦ h z i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) :
    HasFDerivAt (fun z ↦ (h z).det) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
  have hfun : (fun z ↦ (h z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, h z (σ i) i :=
    funext fun z ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  have hterm (σ : Equiv.Perm (Fin d)) :
      HasFDerivAt (fun z ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, h z (σ i) i)
        (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
    have h1 := (hasFDerivAt_finset_prod_zero Finset.univ (fun i z ↦ h z (σ i) i)
      fun i _ ↦ hh (σ i) i).const_mul (Equiv.Perm.sign σ : ℂ)
    have h0 : (Equiv.Perm.sign σ : ℂ) • (0 : (Fin d → ℂ) →L[ℝ] ℂ) = 0 := by ext v; simp
    rwa [h0] at h1
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ hterm σ

/-- If `h 0 = 1` and every entry of `h` has zero Fréchet derivative at `0`, then every entry of
`z ↦ (h z)⁻¹` has zero Fréchet derivative at `0`. -/
theorem hasFDerivAt_inv_entry_zero {d : ℕ} {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hh0 : h 0 = 1)
    (hh : ∀ i j : Fin d, HasFDerivAt (fun z ↦ h z i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0)
    (i j : Fin d) :
    HasFDerivAt (fun z ↦ (h z)⁻¹ i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
  have hdet0 : (h 0).det ≠ 0 := by rw [hh0, Matrix.det_one]; exact one_ne_zero
  have hdet_inv : HasFDerivAt (fun z ↦ ((h z).det)⁻¹) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
    have hinv := ((hasDerivAt_inv hdet0).hasFDerivAt.restrictScalars ℝ).comp 0
      (hasFDerivAt_det_zero hh)
    rwa [ContinuousLinearMap.comp_zero] at hinv
  have hadj : HasFDerivAt (fun z ↦ (h z).adjugate i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
    have hfun : (fun z ↦ (h z).adjugate i j) =
        fun z ↦ ((h z).updateRow j (Pi.single i (1 : ℂ))).det :=
      funext fun z ↦ Matrix.adjugate_apply (h z) i j
    rw [hfun]
    refine hasFDerivAt_det_zero fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      simpa [Matrix.updateRow_self] using
        hasFDerivAt_const ((Pi.single i (1 : ℂ) : Fin d → ℂ) c) (0 : Fin d → ℂ)
    · simpa [Matrix.updateRow_ne hr] using hh r c
  have hfun_inv : (fun z ↦ (h z)⁻¹ i j) = fun z ↦ ((h z).det)⁻¹ * (h z).adjugate i j :=
    funext fun z ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun_inv]
  have h1 := hdet_inv.fun_mul hadj
  have h0 : ((h 0).det)⁻¹ • (0 : (Fin d → ℂ) →L[ℝ] ℂ) +
      (h 0).adjugate i j • (0 : (Fin d → ℂ) →L[ℝ] ℂ) = 0 := by ext v; simp
  rwa [h0] at h1

private lemma hasFDerivAt_zero_of_wirtinger_zero {d : ℕ} {g : (Fin d → ℂ) → ℂ}
    (hg : DifferentiableAt ℝ g 0)
    (hhol : ∀ k : Fin d, fderiv ℝ g 0 (Pi.single k (1 : ℂ)) -
      Complex.I * fderiv ℝ g 0 (Pi.single k Complex.I) = 0)
    (hantihol : ∀ k : Fin d, fderiv ℝ g 0 (Pi.single k (1 : ℂ)) +
      Complex.I * fderiv ℝ g 0 (Pi.single k Complex.I) = 0) :
    HasFDerivAt g (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
  have h0 : fderiv ℝ g 0 = 0 := by
    ext v
    have hv : v = ∑ k : Fin d,
        ((v k).re • (Pi.single k (1 : ℂ) : Fin d → ℂ) +
         (v k).im • (Pi.single k Complex.I : Fin d → ℂ)) := by
      ext b
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro a _ hab; simp [Pi.single_eq_of_ne hab.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hv, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    have hre : fderiv ℝ g 0 (Pi.single k (1 : ℂ)) = 0 := by
      linear_combination (1 / 2 : ℂ) * hhol k + (1 / 2 : ℂ) * hantihol k
    have him : fderiv ℝ g 0 (Pi.single k Complex.I) = 0 := by
      have h1 : Complex.I * fderiv ℝ g 0 (Pi.single k Complex.I) = 0 := by
        linear_combination (1 / 2 : ℂ) * hantihol k - (1 / 2 : ℂ) * hhol k
      exact (mul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
    rw [hre, him, smul_zero, smul_zero, add_zero]
  rw [← h0]; exact hg.hasFDerivAt

private lemma fderiv_conj_apply {d : ℕ} {g : (Fin d → ℂ) → ℂ}
    (hg : DifferentiableAt ℝ g 0) (v : Fin d → ℂ) :
    fderiv ℝ (fun z ↦ conj (g z)) 0 v = conj (fderiv ℝ g 0 v) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0 hg.hasFDerivAt).fderiv
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L v) h

/-- **Holomorphic Kähler normal coordinates** (Griffiths–Harris p. 107 / Huybrechts Prop. 3.1.12):
given a Hermitian metric `h` near `0 ∈ ℂᵈ` with `h(0)` positive-definite and symmetric first
holomorphic derivatives `∂h_{ij}/∂z_k(0) = ∂h_{kj}/∂z_i(0)`, there exists an explicit quadratic
holomorphic coordinate change `φ` with local holomorphic inverse `ψ` at `0` such that the
pulled-back metric `h̃ = pullbackHermitianMetric h φ` satisfies `h̃(0) = 1` and all first
derivatives of `h̃`, `h̃⁻¹`, and `det h̃` vanish at `0`. -/
theorem kahler_normal_coordinates {d : ℕ}
    {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hh_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun z ↦ h z i j) 0)
    (hh_herm : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), (h z).IsHermitian)
    (hh₀ : (h 0).PosDef)
    (hsym : ∀ i j k : Fin d, wirtingerDelMat h k 0 i j = wirtingerDelMat h i 0 k j) :
    ∃ (φ ψ : (Fin d → ℂ) → (Fin d → ℂ)),
      ContDiff ℂ (⊤ : ℕ∞) φ ∧ ContDiffAt ℂ (⊤ : ℕ∞) ψ 0 ∧
      φ 0 = 0 ∧ ψ 0 = 0 ∧
      (fun w ↦ ψ (φ w)) =ᶠ[𝓝 0] id ∧ (fun z ↦ φ (ψ z)) =ᶠ[𝓝 0] id ∧
      pullbackHermitianMetric h φ 0 = 1 ∧
      (∀ i j : Fin d,
        HasFDerivAt (fun w ↦ pullbackHermitianMetric h φ w i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) ∧
      (∀ i j : Fin d,
        HasFDerivAt (fun w ↦ (pullbackHermitianMetric h φ w)⁻¹ i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) ∧
      HasFDerivAt (fun w ↦ (pullbackHermitianMetric h φ w).det) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 ∧
      (∀ᶠ w in 𝓝 (0 : Fin d → ℂ), (pullbackHermitianMetric h φ w).IsHermitian) := by
  obtain ⟨B, hB_unit, hB_eq⟩ := exists_mul_conjTranspose_eq_one hh₀
  obtain ⟨Binv, hBBinv, hBinvB⟩ := isUnit_iff_exists.1 hB_unit
  let mkCLM (M : Matrix (Fin d) (Fin d) ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ j : Fin d, M i j • ContinuousLinearMap.proj j
  have hmkCLM_apply (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : mkCLM M v = M *ᵥ v := by
    ext i
    simp [mkCLM, Matrix.mulVec, dotProduct]
  let Lclm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := mkCLM Bᵀ
  let Linvclm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := mkCLM Binvᵀ
  let Lequiv : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    { toFun := Lclm
      map_add' := Lclm.map_add
      map_smul' := Lclm.map_smul
      invFun := Linvclm
      left_inv := fun v ↦ by
        rw [hmkCLM_apply, hmkCLM_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBBinv,
          Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        rw [hmkCLM_apply, hmkCLM_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBinvB,
          Matrix.transpose_one, Matrix.one_mulVec]
      continuous_toFun := Lclm.continuous
      continuous_invFun := Linvclm.continuous }
  let h₁ : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ := fun z ↦ B * h (Lclm z) * Bᴴ
  have hh₁_0 : h₁ 0 = 1 := by simp [h₁, hB_eq]
  have hh₁_entry (i j : Fin d) : (fun z ↦ h₁ z i j) =
      fun z ↦ ∑ a : Fin d, ∑ b : Fin d, (B i a * conj (B j b)) * h (Lclm z) a b := by
    ext z
    simp only [h₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hL_real_diff : DifferentiableAt ℝ (fun z ↦ Lclm z) 0 :=
    (Lclm.restrictScalars ℝ).differentiableAt
  have hh_comp_diff (a b : Fin d) : DifferentiableAt ℝ (fun z ↦ h (Lclm z) a b) 0 :=
    (show DifferentiableAt ℝ (fun z ↦ h z a b) (Lclm 0) by
      simpa [map_zero] using hh_diff a b).comp 0 hL_real_diff
  have hh₁_diff (i j : Fin d) : DifferentiableAt ℝ (fun z ↦ h₁ z i j) 0 := by
    rw [hh₁_entry i j]
    exact DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      (hh_comp_diff a b).const_mul _
  have hL_fderiv (a b : Fin d) (v : Fin d → ℂ) :
      fderiv ℝ (fun z ↦ h (Lclm z) a b) 0 v = fderiv ℝ (fun z ↦ h z a b) 0 (Lclm v) := by
    have hhd : HasFDerivAt (fun z ↦ h z a b) (fderiv ℝ (fun z ↦ h z a b) 0) (Lclm 0) := by
      simpa [map_zero] using (hh_diff a b).hasFDerivAt
    have hcomp := hhd.comp 0 (show HasFDerivAt (fun z ↦ Lclm z) (Lclm.restrictScalars ℝ) 0 from
      (Lclm.restrictScalars ℝ).hasFDerivAt)
    exact congrArg (fun M : (Fin d → ℂ) →L[ℝ] ℂ ↦ M v) hcomp.fderiv
  have hL_single (k : Fin d) (s : ℂ) :
      Lclm (Pi.single k s) = ∑ r : Fin d, B k r • (Pi.single r s : Fin d → ℂ) := by
    ext r
    rw [hmkCLM_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro a _ har; simp [Pi.single_eq_of_ne har.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro a _ hak; simp [Pi.single_eq_of_ne hak]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hh₁_del (k i j : Fin d) : wirtingerDelMat h₁ k 0 i j =
      ∑ a : Fin d, ∑ b : Fin d, ∑ r : Fin d,
        B i a * conj (B j b) * B k r * wirtingerDelMat h r 0 a b := by
    have hf1 (v : Fin d → ℂ) : fderiv ℝ (fun z ↦ h₁ z i j) 0 v =
        ∑ a : Fin d, ∑ b : Fin d,
          (B i a * conj (B j b)) * fderiv ℝ (fun z ↦ h z a b) 0 (Lclm v) := by
      rw [hh₁_entry i j]
      have hhd : HasFDerivAt
          (fun z ↦ ∑ a : Fin d, ∑ b : Fin d, (B i a * conj (B j b)) * h (Lclm z) a b)
          (∑ a : Fin d, ∑ b : Fin d,
            (B i a * conj (B j b)) • fderiv ℝ (fun z ↦ h (Lclm z) a b) 0) 0 :=
        HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
          (hh_comp_diff a b).hasFDerivAt.const_mul _
      rw [hhd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        hL_fderiv]
    have hlin (a b : Fin d) :
        (1 / 2 : ℂ) * (fderiv ℝ (fun z ↦ h z a b) 0 (Lclm (Pi.single k (1 : ℂ))) -
          Complex.I * fderiv ℝ (fun z ↦ h z a b) 0 (Lclm (Pi.single k Complex.I))) =
        ∑ r : Fin d, B k r * wirtingerDelMat h r 0 a b := by
      rw [hL_single k (1 : ℂ), hL_single k Complex.I, map_sum, map_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsm1 : B k r • (Pi.single r (1 : ℂ) : Fin d → ℂ) =
          (B k r).re • (Pi.single r (1 : ℂ) : Fin d → ℂ) +
          (B k r).im • (Pi.single r Complex.I : Fin d → ℂ) := by
        ext m; by_cases hm : m = r
        · subst hm; simp [Complex.real_smul, Complex.re_add_im]
        · simp [Pi.single_eq_of_ne hm]
      have hsm2 : B k r • (Pi.single r Complex.I : Fin d → ℂ) =
          (-(B k r).im) • (Pi.single r (1 : ℂ) : Fin d → ℂ) +
          (B k r).re • (Pi.single r Complex.I : Fin d → ℂ) := by
        ext m; by_cases hm : m = r
        · subst hm; apply Complex.ext <;> simp [Complex.real_smul]
        · simp [Pi.single_eq_of_ne hm]
      rw [hsm1, hsm2, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [wirtingerDelMat, Complex.real_smul, Complex.ofReal_neg]
      rw [← Complex.re_add_im (B k r)]; ring_nf; simp [Complex.I_sq]; ring
    rw [wirtingerDelMat, hf1, hf1]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hfac : (1 / 2 : ℂ) *
        ((B i a * conj (B j b)) * fderiv ℝ (fun z ↦ h z a b) 0 (Lclm (Pi.single k 1)) -
         Complex.I * ((B i a * conj (B j b)) *
           fderiv ℝ (fun z ↦ h z a b) 0 (Lclm (Pi.single k Complex.I)))) =
        (B i a * conj (B j b)) * ((1 / 2 : ℂ) *
          (fderiv ℝ (fun z ↦ h z a b) 0 (Lclm (Pi.single k 1)) -
           Complex.I * fderiv ℝ (fun z ↦ h z a b) 0 (Lclm (Pi.single k Complex.I)))) := by ring
    rw [hfac, hlin a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hh₁_sym (i j k : Fin d) : wirtingerDelMat h₁ k 0 i j = wirtingerDelMat h₁ i 0 k j := by
    rw [hh₁_del k i j, hh₁_del i k j]
    trans ∑ b : Fin d, ∑ a : Fin d, ∑ r : Fin d,
        B i a * conj (B j b) * B k r * wirtingerDelMat h r 0 a b
    · rw [Finset.sum_comm]
    · symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [hsym r b a]; ring
  let c : Fin d → Fin d → Fin d → ℂ := fun i j k ↦ -wirtingerDelMat h₁ k 0 j i
  have hc_sym (i j k : Fin d) : c i j k = c i k j := by
    change -wirtingerDelMat h₁ k 0 j i = -wirtingerDelMat h₁ j 0 k i
    rw [hh₁_sym j i k]
  let φQ : (Fin d → ℂ) → (Fin d → ℂ) := fun w i ↦
    w i + (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, c i j k * w j * w k
  let φ : (Fin d → ℂ) → (Fin d → ℂ) := fun w ↦ Lclm (φQ w)
  have hφQ_contDiff : ContDiff ℂ (⊤ : ℕ∞) φQ := by
    refine contDiff_pi.2 fun i ↦ (contDiff_apply ℂ (fun _ : Fin d ↦ ℂ) i).add ?_
    refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ?_)
    exact (contDiff_const.mul (contDiff_apply ℂ (fun _ : Fin d ↦ ℂ) j)).mul
      (contDiff_apply ℂ (fun _ : Fin d ↦ ℂ) k)
  have hφ_contDiff : ContDiff ℂ (⊤ : ℕ∞) φ := Lclm.contDiff.comp hφQ_contDiff
  have hφQ_0 : φQ 0 = 0 := by ext i; simp [φQ]
  have hφ_0 : φ 0 = 0 := by simp [φ, hφQ_0]
  have hφQ_fderiv (w : Fin d → ℂ) : HasFDerivAt φQ
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℂ) i +
          ∑ j : Fin d, ∑ k : Fin d,
            (c i j k * w k) • ContinuousLinearMap.proj (R := ℂ) j) w := by
    refine hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_apply i w).add ?_
    have hsum : HasFDerivAt
        (fun y : Fin d → ℂ ↦ ∑ j : Fin d, ∑ k : Fin d, c i j k * y j * y k)
        (∑ j : Fin d, ∑ k : Fin d,
          ((c i j k * w k) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j +
           (c i j k * w j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k)) w := by
      refine HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hj : HasFDerivAt (fun y : Fin d → ℂ ↦ y j)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) w := hasFDerivAt_apply j w
      have hk : HasFDerivAt (fun y : Fin d → ℂ ↦ y k)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k) w := hasFDerivAt_apply k w
      have hmul := (hj.const_mul (c i j k)).fun_mul hk
      have heq : (c i j k * w j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k +
          w k • (c i j k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) =
          (c i j k * w k) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j +
          (c i j k * w j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k := by
        ext v
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
      rwa [heq] at hmul
    have hhalf := hsum.const_mul (1 / 2 : ℂ)
    have heq : (1 / 2 : ℂ) • (∑ j : Fin d, ∑ k : Fin d,
        ((c i j k * w k) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j +
         (c i j k * w j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k)) =
        ∑ j : Fin d, ∑ k : Fin d,
          (c i j k * w k) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hswap : ∑ j : Fin d, ∑ k : Fin d, c i j k * w j * v k =
          ∑ j : Fin d, ∑ k : Fin d, c i j k * w k * v j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [hc_sym i k j]
      simp only [Finset.sum_add_distrib, hswap]; ring
    rwa [heq] at hhalf
  have hφQ_fderiv0 : HasFDerivAt φQ (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 := by
    have h0 := hφQ_fderiv 0
    have heq : (ContinuousLinearMap.pi fun i : Fin d ↦
        ContinuousLinearMap.proj (R := ℂ) i +
          ∑ j : Fin d, ∑ k : Fin d,
            (c i j k * (0 : Fin d → ℂ) k) • ContinuousLinearMap.proj (R := ℂ) j) =
        ContinuousLinearMap.id ℂ (Fin d → ℂ) := by ext v i; simp
    rwa [heq] at h0
  have hφ_fderiv0 : HasFDerivAt φ (Lequiv : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0 := by
    have h1 := Lclm.hasFDerivAt.comp 0 hφQ_fderiv0
    rw [ContinuousLinearMap.comp_id] at h1
    have hLeq : (Lequiv : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = Lclm := by ext v; rfl
    rwa [hLeq]
  let ψ : (Fin d → ℂ) → (Fin d → ℂ) :=
    hφ_contDiff.contDiffAt.localInverse hφ_fderiv0 (by simp)
  have hψ_contDiff : ContDiffAt ℂ (⊤ : ℕ∞) ψ 0 := by
    rw [← hφ_0]; exact hφ_contDiff.contDiffAt.to_localInverse hφ_fderiv0 (by simp)
  have hψ_0 : ψ 0 = 0 := by
    simpa [hφ_0] using hφ_contDiff.contDiffAt.localInverse_apply_image hφ_fderiv0 (by simp)
  have hleft : (fun w ↦ ψ (φ w)) =ᶠ[𝓝 0] id :=
    (hφ_contDiff.contDiffAt.hasStrictFDerivAt hφ_fderiv0 (by simp)).eventually_left_inverse
  have hright : (fun z ↦ φ (ψ z)) =ᶠ[𝓝 0] id := by
    have hr :=
      (hφ_contDiff.contDiffAt.hasStrictFDerivAt hφ_fderiv0 (by simp)).eventually_right_inverse
    rw [hφ_0] at hr
    exact hr
  have hJφQ (w : Fin d → ℂ) (a p : Fin d) :
      complexJacobian φQ w a p = (if a = p then 1 else 0) + ∑ k : Fin d, c a p k * w k := by
    simp only [complexJacobian, Matrix.of_apply, (hφQ_fderiv w).fderiv,
      ContinuousLinearMap.pi_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.proj_apply,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp
    · intro j _ hjp; simp [hjp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hJφ (w : Fin d → ℂ) : complexJacobian φ w = Bᵀ * complexJacobian φQ w := by
    have hf : fderiv ℂ φ w = Lclm.comp (fderiv ℂ φQ w) := by
      have h1 := (Lclm.hasFDerivAt.comp w (hφQ_fderiv w)).fderiv
      rwa [← (hφQ_fderiv w).fderiv] at h1
    ext a p
    simp only [complexJacobian, Matrix.of_apply, hf, ContinuousLinearMap.comp_apply, Lclm,
      hmkCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have hpb_eq (w : Fin d → ℂ) :
      pullbackHermitianMetric h φ w = pullbackHermitianMetric h₁ φQ w := by
    simp only [pullbackHermitianMetric, hJφ, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, h₁, φ]
  have hpb_0 : pullbackHermitianMetric h φ 0 = 1 := by
    rw [hpb_eq 0]
    have hJ0 : complexJacobian φQ 0 = 1 := by ext a p; simp [hJφQ, Matrix.one_apply]
    simp [pullbackHermitianMetric, hJ0, hφQ_0, hh₁_0]
  have hpb_herm : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), (pullbackHermitianMetric h φ w).IsHermitian := by
    have hcont : Tendsto φ (𝓝 (0 : Fin d → ℂ)) (𝓝 (φ 0)) := hφ_contDiff.continuous.continuousAt
    rw [hφ_0] at hcont
    filter_upwards [hcont.eventually hh_herm] with w hw
    exact pullbackHermitianMetric_isHermitian φ hw
  have hpb_fderiv_zero (p q : Fin d) :
      HasFDerivAt (fun w ↦ pullbackHermitianMetric h φ w p q) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 := by
    have hfun : (fun w ↦ pullbackHermitianMetric h φ w p q) = fun w ↦
        ∑ a : Fin d, ∑ b : Fin d,
          complexJacobian φQ w a p * h₁ (φQ w) a b * conj (complexJacobian φQ w b q) := by
      ext w
      rw [hpb_eq w]
      simp only [pullbackHermitianMetric, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hJ0 (a b : Fin d) : complexJacobian φQ 0 a b = if a = b then 1 else 0 := by simp [hJφQ]
    have hJ_der (a b : Fin d) : HasFDerivAt (fun w ↦ complexJacobian φQ w a b)
        (∑ k : Fin d, c a b k • ContinuousLinearMap.proj (R := ℝ) k) 0 := by
      have h : (fun w ↦ complexJacobian φQ w a b) =
          fun w ↦ (if a = b then 1 else 0) + ∑ k : Fin d, c a b k * w k :=
        funext fun w ↦ hJφQ w a b
      rw [h]
      have hsum : HasFDerivAt (fun w : Fin d → ℂ ↦ ∑ k : Fin d, c a b k * w k)
          (∑ k : Fin d, c a b k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) k)
          0 :=
        HasFDerivAt.fun_sum fun k _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) k).hasFDerivAt (x := 0)
            ).const_mul (c a b k)
      have hadd := (hasFDerivAt_const (if a = b then (1 : ℂ) else 0) (0 : Fin d → ℂ)).fun_add hsum
      rwa [zero_add] at hadd
    have hJbar_der (a b : Fin d) : HasFDerivAt (fun w ↦ conj (complexJacobian φQ w a b))
        (Complex.conjCLE.toContinuousLinearMap.comp
          (∑ k : Fin d, c a b k • ContinuousLinearMap.proj (R := ℝ) k)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0 (hJ_der a b)
    have hh1_der (a b : Fin d) : HasFDerivAt (fun w ↦ h₁ (φQ w) a b)
        (fderiv ℝ (fun z ↦ h₁ z a b) 0) 0 := by
      have hφQ_real : HasFDerivAt φQ (ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 :=
        hφQ_fderiv0.restrictScalars ℝ
      have hh1_at : HasFDerivAt (fun z ↦ h₁ z a b) (fderiv ℝ (fun z ↦ h₁ z a b) 0) (φQ 0) := by
        simpa [hφQ_0] using (hh₁_diff a b).hasFDerivAt
      have h1 := hh1_at.comp 0 hφQ_real
      rwa [ContinuousLinearMap.comp_id] at h1
    have hterm_hd (a b : Fin d) :=
      ((hJ_der a p).fun_mul (hh1_der a b)).fun_mul (hJbar_der b q)
    have hpb_diff : DifferentiableAt ℝ (fun w ↦ pullbackHermitianMetric h φ w p q) 0 := by
      rw [hfun]
      exact (HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
        (hterm_hd a b)).differentiableAt
    have hterm_der (a b : Fin d) (v : Fin d → ℂ) :
        fderiv ℝ (fun w ↦ complexJacobian φQ w a p * h₁ (φQ w) a b *
          conj (complexJacobian φQ w b q)) 0 v =
        (if a = b ∧ b = q then ∑ k : Fin d, c a p k * v k else 0) +
        (if a = p ∧ b = q then fderiv ℝ (fun z ↦ h₁ z a b) 0 v else 0) +
        (if a = p ∧ a = b then conj (∑ k : Fin d, c b q k * v k) else 0) := by
      rw [(hterm_hd a b).fderiv]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hJ0, hφQ_0, hh₁_0, Matrix.one_apply]
      by_cases hap : a = p <;> by_cases hab : a = b <;> by_cases hbq : b = q <;>
        simp [hap, hab, hbq] <;> ring
    have hf_pb (v : Fin d → ℂ) :
        fderiv ℝ (fun w ↦ pullbackHermitianMetric h φ w p q) 0 v =
          (∑ k : Fin d, c q p k * v k) + fderiv ℝ (fun z ↦ h₁ z p q) 0 v +
          conj (∑ k : Fin d, c p q k * v k) := by
      rw [hfun]
      have hsum_d : fderiv ℝ (fun w ↦ ∑ a : Fin d, ∑ b : Fin d,
            complexJacobian φQ w a p * h₁ (φQ w) a b * conj (complexJacobian φQ w b q)) 0 =
          ∑ a : Fin d, ∑ b : Fin d, fderiv ℝ (fun w ↦
            complexJacobian φQ w a p * h₁ (φQ w) a b * conj (complexJacobian φQ w b q)) 0 :=
        (HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
          (hterm_hd a b).differentiableAt.hasFDerivAt).fderiv
      rw [hsum_d]
      simp only [FunLike.coe_sum, Finset.sum_apply, hterm_der, Finset.sum_add_distrib]
      have hsum_pair (a₀ b₀ : Fin d) (F : Fin d → Fin d → ℂ) :
          ∑ a : Fin d, ∑ b : Fin d, (if a = a₀ ∧ b = b₀ then F a b else 0) = F a₀ b₀ := by
        rw [Finset.sum_eq_single a₀]
        · simp [Finset.sum_ite_eq']
        · intro a _ ha; simp [ha]
        · intro h0; exact absurd (Finset.mem_univ a₀) h0
      have s1 : ∑ a : Fin d, ∑ b : Fin d,
          (if a = b ∧ b = q then ∑ k : Fin d, c a p k * v k else 0) =
          ∑ k : Fin d, c q p k * v k := by
        have hrew (a b : Fin d) : (a = b ∧ b = q) ↔ (a = q ∧ b = q) :=
          ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h2⟩⟩
        simp only [hrew]
        exact hsum_pair q q fun a _ ↦ ∑ k : Fin d, c a p k * v k
      have s2 := hsum_pair p q fun a b ↦ fderiv ℝ (fun z ↦ h₁ z a b) 0 v
      have s3 : ∑ a : Fin d, ∑ b : Fin d,
          (if a = p ∧ a = b then conj (∑ k : Fin d, c b q k * v k) else 0) =
          conj (∑ k : Fin d, c p q k * v k) := by
        have hrew (a b : Fin d) : (a = p ∧ a = b) ↔ (a = p ∧ b = p) :=
          ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm.trans h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.trans h2.symm⟩⟩
        simp only [hrew]
        exact hsum_pair p p fun _ b ↦ conj (∑ k : Fin d, c b q k * v k)
      rw [s1, s2, s3]
    have hc_single (k a b : Fin d) (s : ℂ) :
        ∑ r : Fin d, c a b r * (Pi.single k s : Fin d → ℂ) r = c a b k * s := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [Pi.single_eq_of_ne hrk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hhol (k : Fin d) :
        fderiv ℝ (fun w ↦ pullbackHermitianMetric h φ w p q) 0 (Pi.single k (1 : ℂ)) -
        Complex.I * fderiv ℝ (fun w ↦ pullbackHermitianMetric h φ w p q) 0
          (Pi.single k Complex.I) = 0 := by
      simp only [hf_pb, hc_single, mul_one, map_mul, Complex.conj_I]
      have hcq : c q p k = -(1 / 2 : ℂ) *
          (fderiv ℝ (fun z ↦ h₁ z p q) 0 (Pi.single k (1 : ℂ)) -
           Complex.I * fderiv ℝ (fun z ↦ h₁ z p q) 0 (Pi.single k Complex.I)) := by
        simp only [c, wirtingerDelMat]; ring
      rw [hcq]; ring_nf; simp [Complex.I_sq]
    have hh₁_herm : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), (h₁ z).IsHermitian := by
      have hcont : Tendsto Lclm (𝓝 (0 : Fin d → ℂ)) (𝓝 (Lclm 0)) := Lclm.continuous.continuousAt
      rw [map_zero] at hcont
      filter_upwards [hcont.eventually hh_herm] with z hz
      change (B * h (Lclm z) * Bᴴ)ᴴ = B * h (Lclm z) * Bᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hz.eq,
        Matrix.mul_assoc]
    have hconj_sym (v : Fin d → ℂ) :
        fderiv ℝ (fun z ↦ h₁ z p q) 0 v = conj (fderiv ℝ (fun z ↦ h₁ z q p) 0 v) := by
      have hev : (fun z ↦ h₁ z p q) =ᶠ[𝓝 0] fun z ↦ conj (h₁ z q p) := by
        filter_upwards [hh₁_herm] with z hz
        have hqp := congrFun (congrFun hz.eq p) q
        simpa [Matrix.conjTranspose_apply] using hqp.symm
      rw [hev.fderiv_eq, fderiv_conj_apply (hh₁_diff q p) v]
    have hantihol (k : Fin d) :
        fderiv ℝ (fun w ↦ pullbackHermitianMetric h φ w p q) 0 (Pi.single k (1 : ℂ)) +
        Complex.I * fderiv ℝ (fun w ↦ pullbackHermitianMetric h φ w p q) 0
          (Pi.single k Complex.I) = 0 := by
      simp only [hf_pb, hc_single, mul_one, map_mul, Complex.conj_I,
        hconj_sym (Pi.single k (1 : ℂ)), hconj_sym (Pi.single k Complex.I)]
      have hcpq : conj (c p q k) = -(1 / 2 : ℂ) *
          (conj (fderiv ℝ (fun z ↦ h₁ z q p) 0 (Pi.single k (1 : ℂ))) +
           Complex.I * conj (fderiv ℝ (fun z ↦ h₁ z q p) 0 (Pi.single k Complex.I))) := by
        simp only [c, wirtingerDelMat, map_neg, map_mul, map_sub, map_div₀, map_one, map_ofNat,
          Complex.conj_I]
        ring
      rw [hcpq]; ring_nf; simp [Complex.I_sq]
    exact hasFDerivAt_zero_of_wirtinger_zero hpb_diff hhol hantihol
  exact ⟨φ, ψ, hφ_contDiff, hψ_contDiff, hφ_0, hψ_0, hleft, hright, hpb_0, hpb_fderiv_zero,
    fun i j ↦ hasFDerivAt_inv_entry_zero hpb_0 hpb_fderiv_zero i j,
    hasFDerivAt_det_zero hpb_fderiv_zero, hpb_herm⟩

/-- **Kähler normal coordinates from closedness of the Kähler form** (`dω_h(0) = 0`):
combines `kahler_closed_implies_deriv_symm` with `kahler_normal_coordinates`. -/
theorem kahler_normal_coordinates_of_closed {d : ℕ}
    {h : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hh_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun z ↦ h z i j) 0)
    (hh_herm : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), (h z).IsHermitian)
    (hh₀ : (h 0).PosDef)
    (hclosed : extDeriv (hermitianKahlerForm h) 0 = 0) :
    ∃ (φ ψ : (Fin d → ℂ) → (Fin d → ℂ)),
      ContDiff ℂ (⊤ : ℕ∞) φ ∧ ContDiffAt ℂ (⊤ : ℕ∞) ψ 0 ∧
      φ 0 = 0 ∧ ψ 0 = 0 ∧
      (fun w ↦ ψ (φ w)) =ᶠ[𝓝 0] id ∧ (fun z ↦ φ (ψ z)) =ᶠ[𝓝 0] id ∧
      pullbackHermitianMetric h φ 0 = 1 ∧
      (∀ i j : Fin d,
        HasFDerivAt (fun w ↦ pullbackHermitianMetric h φ w i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) ∧
      (∀ i j : Fin d,
        HasFDerivAt (fun w ↦ (pullbackHermitianMetric h φ w)⁻¹ i j) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0) ∧
      HasFDerivAt (fun w ↦ (pullbackHermitianMetric h φ w).det) (0 : (Fin d → ℂ) →L[ℝ] ℂ) 0 ∧
      (∀ᶠ w in 𝓝 (0 : Fin d → ℂ), (pullbackHermitianMetric h φ w).IsHermitian) :=
  kahler_normal_coordinates hh_diff hh_herm hh₀
    (kahler_closed_implies_deriv_symm hh_diff hclosed)

end KahlerNormalCoordinates

end AlgebraicGeometry.Kollar
