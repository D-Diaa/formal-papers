module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarChernCurvature
public import PaperLib.AlgebraicGeometry.Cohomology.KollarFlatKahler
public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeStar
public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerNormal

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
import TauCeti.LinearAlgebra.Complex.Orientation

/-!
# Global Lefschetz Operators and Biholomorphism Naturality on Kähler Manifolds

This module constructs the global Lefschetz operators `L_σ` (`lefschetzLSmooth`) and `Λ_σ`
(`lefschetzLambdaSmooth`) on smooth `ℂ`-valued differential forms over a Kähler `d`-manifold
`(M, σ)`, proves their pointwise Hermitian adjointness (`kahlerPointwiseInner_lefschetzLSmooth`),
bidegree, conjugation, and `C^∞`-linearity properties, establishes local biholomorphism naturality
of `⋆_ℂ`, `vol_σ`, `⟨·, ·⟩_σ`, `L_σ`, and `Λ_σ`, and proves the flat-point evaluation formulas
(`lefschetzLSmooth_eq_flat`, `lefschetzLambdaSmooth_eq_flat`) identifying `L_σ` and `Λ_σ` with
the flat Euclidean Lefschetz operators of `KollarFlatKahler` at any point where `σ` equals the
standard Kähler form.

## Main declarations

* `AlgebraicGeometry.Kollar.kahlerComplexForm`: complexified Kähler `(1, 1)`-form `σ_ℂ`.
* `AlgebraicGeometry.Kollar.lefschetzLSmooth`, `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth`:
  global Lefschetz operator `L_σ` and dual Lefschetz operator `Λ_σ = (-1)^k ⋆_ℂ ∘ L_σ ∘ ⋆_ℂ`.
* `AlgebraicGeometry.Kollar.kahlerPointwiseInner_lefschetzLSmooth`: pointwise Hermitian
  adjointness `⟨L_σ φ, ψ⟩_x = ⟨φ, Λ_σ ψ⟩_x`.
* `AlgebraicGeometry.Kollar.complexHodgeStar_mpullback`,
  `AlgebraicGeometry.Kollar.kahlerVolumeForm_mpullback`,
  `AlgebraicGeometry.Kollar.kahlerPointwiseInner_mpullback`,
  `AlgebraicGeometry.Kollar.lefschetzLSmooth_mpullback`,
  `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_mpullback`: naturality under local
  biholomorphisms.
* `AlgebraicGeometry.Kollar.lefschetzLSmooth_eq_flat`,
  `AlgebraicGeometry.Kollar.lefschetzLambdaSmooth_eq_flat`: flat-point evaluation formulas.
-/

@[expose] public section

noncomputable section

open Bundle Complex Filter Finset Function Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate Matrix
open scoped RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexKI (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-! ### 1. Global Lefschetz Operators `L_σ` and `Λ_σ` and Biholomorphism Naturality -/

section LefschetzOperators

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma wedgeWith_mulC_smul_right {k l : ℕ} (c : ℂ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l) :
    SmoothForm.wedgeWith mulℂ φ (c • ψ) = c • SmoothForm.wedgeWith mulℂ φ ψ :=
  SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right
    (μ := ContinuousLinearMap.mul ℂ ℂ) c φ ψ

private lemma wedgeWith_mulC_cast_left {k₁ k₂ l : ℕ} (hk : k₁ = k₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k₁) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l) :
    SmoothForm.wedgeWith mulℂ
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n) hk φ) ψ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n) (by omega)
        (SmoothForm.wedgeWith mulℂ φ ψ) := by subst hk; rfl

private lemma wedgeWith_mulC_cast_right {k l₁ l₂ : ℕ} (hl : l₁ = l₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l₁) :
    SmoothForm.wedgeWith mulℂ φ
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n) hl ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n) (by omega)
        (SmoothForm.wedgeWith mulℂ φ ψ) := by subst hl; rfl

private lemma conjForm_wedgeWith_mulC {k l : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l) :
    conjForm (SmoothForm.wedgeWith mulℂ φ ψ) =
      SmoothForm.wedgeWith mulℂ (conjForm φ) (conjForm ψ) :=
  SmoothForm.mapCoeff_wedgeWith mulℂ mulℂ conjCLM conjCLM conjCLM
    (fun a b ↦ map_mul (starRingEnd ℂ) a b) φ ψ

private lemma conjForm_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k₁) :
    conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n) hk φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n) hk
        (conjForm φ) := by
  subst hk; rfl

private lemma smoothForm_eq_zero_of_gt_dim {k : ℕ} (hk : 2 * d < k)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) : φ = 0 := by
  rw [← (ofComplexManifold (Fin d → ℂ) M).sum_typeProjection φ]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hsum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
  exact smoothForm_isOfType_eq_zero_of_lt
    ((ofComplexManifold (Fin d → ℂ) M).isOfType_typeProjection hsum φ) (by omega)

private lemma pairedWedge_one_apply_eq_wedgeOne {k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin (k + 1) → Fin d → ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η β
        (v ∘ Fin.cast (Nat.add_comm 1 k)) =
      wedgeOne η β v := by
  induction k with
  | zero =>
    have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    have hcomp : v ∘ Fin.cast (Nat.add_comm 1 0) = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    rw [hcomp, ContinuousAlternatingMap.pairedWedge_apply_zero_right, mulℂ_apply, hv,
      wedgeOne_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero]
    exact congrArg (η ![v 0] * β ·) (Subsingleton.elim _ _)
  | succ m ih =>
    have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Matrix.cons_head_tail v).symm
    let w : Fin (0 + 1 + m) → Fin d → ℂ := Fin.tail v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)
    have harg : v ∘ Fin.cast (Nat.add_comm 1 (m + 1)) = Matrix.vecCons (v 0) w := by
      funext a
      cases a using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Function.comp_apply, Matrix.cons_val_succ, w, Fin.tail]
        exact congrArg v (Fin.ext rfl)
    have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := m)
      mulℂ mulℂ.continuous₂ η β (v 0) w
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
    have hfirst : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          (η.curryLeftTopological (v 0)) β
          (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) =
        η ![v 0] * β (Fin.tail v) := by
      rw [ContinuousAlternatingMap.pairedWedge_apply]
      have h0 : (η.curryLeftTopological (v 0)) 0 = η ![v 0] := by
        rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        congr 1; ext a; fin_cases a; rfl
      have hperm (σ : Equiv.Perm (Fin (0 + (m + 1)))) :
          Equiv.Perm.sign σ • mulℂ
              (η.curryLeftTopological (v 0) fun i ↦
                (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) (σ (Fin.castAdd _ i)))
              (β fun j ↦
                (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) (σ (Fin.natAdd 0 j))) =
          η ![v 0] * β (Fin.tail v) := by
        have hi0 : (fun i : Fin 0 ↦ (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega))
            (σ (Fin.castAdd (m + 1) i))) = 0 := Subsingleton.elim _ _
        have hβarg : (fun j : Fin (m + 1) ↦ (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega))
            (σ (Fin.natAdd 0 j))) =
            Fin.tail v ∘ ((finCongr (Nat.zero_add (m + 1))).permCongr σ) := by
          funext j; simp only [Function.comp_apply, w, Equiv.permCongr_apply, finCongr_symm_apply,
            finCongr_apply]; exact congrArg v (Fin.ext (by simp))
        rw [hi0, h0, hβarg, mulℂ_apply]
        have hp := β.toAlternatingMap.map_perm (Fin.tail v)
          ((finCongr (Nat.zero_add (m + 1))).permCongr σ)
        change Equiv.Perm.sign σ • (η ![v 0] * β.toAlternatingMap _) = _
        rw [hp, Equiv.Perm.sign_permCongr, Units.smul_def, Units.smul_def, zsmul_eq_mul,
          zsmul_eq_mul]
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        linear_combination (η ![v 0] * β (Fin.tail v)) * hsq
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, Nat.factorial_zero, Nat.cast_one, one_mul, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      have hne : (Nat.factorial (m + 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      rw [show (0 + (m + 1)).factorial = (m + 1).factorial by simp, ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul]
    have hsec : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (β.curryLeftTopological (v 0)) w =
        wedgeOne η (β.curryLeft (v 0)) (Fin.tail v) := by
      have hw' : w = Fin.tail v ∘ Fin.cast (Nat.add_comm 1 m) := rfl
      have hcur_eq : β.curryLeftTopological (v 0) = β.curryLeft (v 0) := by
        ext u
        rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
          ContinuousAlternatingMap.curryLeft_apply_apply]
      rw [hw', hcur_eq]; exact ih (β.curryLeft (v 0)) (Fin.tail v)
    have hwc := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦ A (Fin.tail v))
      (curryLeft_wedgeOne η β (v 0))
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hv] at hwc
    rw [harg, hcur, hfirst, hsec, pow_one, neg_one_smul, ← sub_eq_add_neg, hwc]

/-- The complexified Kähler `(1, 1)`-form `σ_ℂ = SmoothForm.mapCoeff ofRealCLM σ` on `(M, σ)`. -/
def kahlerComplexForm {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) :
    (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) 1 1 :=
  ⟨SmoothForm.mapCoeff Complex.ofRealCLM σ,
    ((ofComplexManifold (Fin d → ℂ) M).mem_typeForms 1 1 _).mpr <|
      SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦
        ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, by
          ext v
          have hv : v = ![v 0, v 1] := funext fun a ↦ by fin_cases a <;> rfl
          let Jx := (ofComplexManifold (Fin d → ℂ) M).toEndomorphism x
          rw [hv, ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two,
            ContinuousAlternatingMap.smul_apply, sub_self, zero_mul, zero_smul]
          have h1 : Function.update ![v 0, v 1] 0 (Jx (![v 0, v 1] 0)) = ![Jx (v 0), v 1] := by
            ext a; fin_cases a <;> rfl
          have h2 : Function.update ![v 0, v 1] 1 (Jx (![v 0, v 1] 1)) = ![v 0, Jx (v 1)] := by
            ext a; fin_cases a <;> rfl
          change (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x
                (Function.update ![v 0, v 1] 0 (Jx (![v 0, v 1] 0))) +
              (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x
                (Function.update ![v 0, v 1] 1 (Jx (![v 0, v 1] 1))) = 0
          rw [h1, h2]
          simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
          have hinv := SmoothTwoForm.invariant_iff.mp hσ.invariant x (v 0) (Jx (v 1))
          have hJ2 : Jx (Jx (v 1)) = -(v 1) := by
            have hJu : ∀ u : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
                (Jx u : Fin d → ℂ) = fun a ↦ Complex.I * (u : Fin d → ℂ) a := fun u ↦ by
              change ((ofComplexManifold (Fin d → ℂ) M).toEndomorphism x u : Fin d → ℂ) = _
              rw [toEndomorphism_ofComplexManifold]; rfl
            change (Jx (Jx (v 1)) : Fin d → ℂ) = -(v 1 : Fin d → ℂ)
            funext a
            rw [hJu, hJu]
            simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul]; rfl
          have hinv' : σ.1 x ![Jx (v 0), -(v 1)] = σ.1 x ![v 0, Jx (v 1)] := by
            simpa [Jx, hJ2] using hinv
          have hneg : σ.1 x ![Jx (v 0), -(v 1)] = -(σ.1 x ![Jx (v 0), v 1]) := by
            have hupd1 : Function.update ![Jx (v 0), v 1] 1 (-(v 1)) = ![Jx (v 0), -(v 1)] := by
              ext a; fin_cases a <;> rfl
            have hupd2 : Function.update ![Jx (v 0), v 1] 1 (v 1) = ![Jx (v 0), v 1] := by
              ext a; fin_cases a <;> rfl
            have := (σ.1 x).map_update_neg ![Jx (v 0), v 1] 1 (v 1)
            rwa [hupd1, hupd2] at this
          rw [hneg] at hinv'
          rw [← Complex.ofReal_add, show σ.1 x ![Jx (v 0), v 1] + σ.1 x ![v 0, Jx (v 1)] = 0
            by linarith, Complex.ofReal_zero]⟩⟩⟩

/-- Pointwise evaluation of `kahlerComplexForm`. -/
@[simp] theorem kahlerComplexForm_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (kahlerComplexForm hσ).1.1 x v = (σ.1 x v : ℂ) := by
  change (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x v = _
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]; rfl

/-- `kahlerComplexForm hσ` is real (fixed by complex conjugation). -/
@[simp] theorem conjForm_kahlerComplexForm {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) :
    conjForm (kahlerComplexForm hσ).1 = (kahlerComplexForm hσ).1 := by
  ext x v; rw [conjForm_apply, kahlerComplexForm_apply, Complex.conj_ofReal]

/-- Global Lefschetz operator `L_σ φ = σ_ℂ ∧ φ` on smooth `ℂ`-valued `k`-forms, landing in degree
`k + 2`. -/
def lefschetzLSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2) where
  toFun φ := LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n)
    (Nat.add_comm 2 k) (SmoothForm.wedgeWith mulℂ (kahlerComplexForm hσ).1 φ)
  map_add' φ ψ := by rw [map_add, map_add]
  map_smul' c φ := by
    simp only [RingHom.id_apply, wedgeWith_mulC_smul_right]
    ext x v
    rw [SmoothForm.cast_apply, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
      Pi.smul_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, SmoothForm.cast_apply]

/-- Pointwise evaluation of `lefschetzLSmooth`. -/
@[simp] theorem lefschetzLSmooth_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k)
    (x : M) (v : Fin (k + 2) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (lefschetzLSmooth hσ k φ).1 x v =
      (SmoothForm.wedgeWith mulℂ (kahlerComplexForm hσ).1 φ).1 x
        (v ∘ Fin.cast (Nat.add_comm 2 k)) :=
  SmoothForm.cast_apply (Nat.add_comm 2 k) _ x v

/-- `lefschetzLSmooth` maps `(p, q)`-forms to `(p + 1, q + 1)`-forms. -/
theorem lefschetzLSmooth_isOfType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k p q : ℕ} {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p q) :
    (lefschetzLSmooth hσ k φ).IsOfType (ofComplexManifold (Fin d → ℂ) M) (p + 1) (q + 1) := by
  have h11 : (kahlerComplexForm hσ).1.IsOfType (ofComplexManifold (Fin d → ℂ) M) 1 1 :=
    ((ofComplexManifold (Fin d → ℂ) M).mem_typeForms 1 1 _).mp (kahlerComplexForm hσ).2
  have hw := (h11.wedgeWith mulℂ_smul_left mulℂ_smul_right hφ).cast (Nat.add_comm 2 k)
  refine SmoothForm.isOfType_iff_forall.mpr ⟨by have := hφ.add_eq; omega, fun x ↦ ?_⟩
  have hwx := (SmoothForm.isOfType_iff_forall.mp hw).2 x
  have h1p : 1 + p = p + 1 := Nat.add_comm 1 p
  have h1q : 1 + q = q + 1 := Nat.add_comm 1 q
  rw [h1p, h1q] at hwx
  exact hwx

/-- `lefschetzLSmooth` commutes with complex conjugation `conjForm`. -/
theorem conjForm_lefschetzLSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    conjForm (lefschetzLSmooth hσ k φ) = lefschetzLSmooth hσ k (conjForm φ) := by
  change conjForm (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ n)
    (Nat.add_comm 2 k) (SmoothForm.wedgeWith mulℂ (kahlerComplexForm hσ).1 φ)) = _
  rw [conjForm_cast, conjForm_wedgeWith_mulC, conjForm_kahlerComplexForm]; rfl

/-- `lefschetzLSmooth` is `C^∞(M, ℂ)`-linear at every point. -/
theorem lefschetzLSmooth_smulSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    (lefschetzLSmooth hσ k (smulSmoothForm g hg φ)).1 x = g x • (lefschetzLSmooth hσ k φ).1 x := by
  ext v
  rw [lefschetzLSmooth_apply, ContinuousAlternatingMap.smul_apply, lefschetzLSmooth_apply,
    SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply, smul_eq_mul, Complex.real_smul,
    Complex.real_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [mulℂ_apply, smulSmoothForm_apply, Units.smul_def, zsmul_eq_mul]; ring

/-- At a flat point where `σ_x = stdKahlerForm d`, `lefschetzLSmooth` agrees with
`KollarFlatKahler.lefschetzL`. -/
theorem lefschetzLSmooth_eq_flat {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M)
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 x ![u, v] : ℂ) = stdKahlerForm d ![u, v]) :
    (lefschetzLSmooth hσ k φ).1 x = lefschetzL (φ.1 x) := by
  let φx : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := φ.1 x
  have hσx : ((kahlerComplexForm hσ).1.1 x : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) = stdKahlerForm d := by
    ext v; have hv : v = ![v 0, v 1] := funext fun a ↦ by fin_cases a <;> rfl
    rw [hv, kahlerComplexForm_apply]; exact hflat (v 0) (v 1)
  ext v
  let v' : Fin (k + 2) → Fin d → ℂ := v
  have h1 : (lefschetzLSmooth hσ k φ).1 x v' =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (stdKahlerForm d) φx
        (v' ∘ Fin.cast (Nat.add_comm 2 k)) := by
    rw [lefschetzLSmooth_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
    change ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((kahlerComplexForm hσ).1.1 x : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) φx
        (v' ∘ Fin.cast (Nat.add_comm 2 k)) = _
    rw [hσx]; rfl
  change (lefschetzLSmooth hσ k φ).1 x v' = lefschetzL φx v'
  rw [h1, lefschetzL_apply, ContinuousAlternatingMap.sum_apply]
  change ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (∑ a : Fin d, (Complex.I / 2) • extDz a (dzBarForm d a)) φx
        (v' ∘ Fin.cast (Nat.add_comm 2 k)) = _
  rw [ContinuousAlternatingMap.pairedWedge_sum_left, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsmul : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((Complex.I / 2) • extDz a (dzBarForm d a)) φx =
      (Complex.I / 2) • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (extDz a (dzBarForm d a)) φx :=
    ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul mulℂ mulℂ.continuous₂
      (fun r s ↦ mul_assoc (Complex.I / 2) r s) (extDz a (dzBarForm d a)) φx
  rw [hsmul, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smul_eq_mul]
  congr 1
  have hdz : extDz a (dzBarForm d a) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (dzForm d a) (dzBarForm d a) := by
    ext u
    have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hu, ContinuousAlternatingMap.pairedWedge_apply_one_one, extDz_apply, wedgeOne_apply,
      Fin.sum_univ_two]
    simp [mulℂ_apply, Fin.removeNth]; ring
  rw [hdz, ContinuousAlternatingMap.pairedWedge_assoc mulℂ mulℂ mulℂ mulℂ
      mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂
      (fun r s t ↦ mul_assoc r s t)]
  have harg : (v' ∘ Fin.cast (Nat.add_comm 2 k)) ∘ Fin.cast (Nat.add_assoc 1 1 k).symm =
      (v' ∘ Fin.cast (show 1 + k + 1 = k + 2 by omega)) ∘ Fin.cast (Nat.add_comm 1 (1 + k)) :=
    funext fun i ↦ congrArg v' (Fin.ext rfl)
  rw [harg, pairedWedge_one_apply_eq_wedgeOne, extDz_apply, extDzBar_apply, wedgeOne_apply,
    wedgeOne_apply]
  refine Finset.sum_equiv (finCongr (show 1 + k + 1 = k + 2 by omega)) (fun _ ↦ by simp)
    (fun i _ ↦ ?_)
  simp only [Function.comp_apply, finCongr_apply, Fin.val_cast]
  refine congrArg₂ (· * ·) ?_ ?_
  · rfl
  · symm
    rw [← pairedWedge_one_apply_eq_wedgeOne (dzBarForm d a) φx]
    congr 1; funext j
    simp only [Function.comp_apply, Fin.removeNth, Fin.succAbove, Fin.lt_def,
      Fin.val_cast, Fin.val_castSucc]
    split_ifs <;> exact congrArg v' (Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ]))

/-- Global dual Lefschetz operator `Λ_σ = (-1)^k ⋆_ℂ ∘ L_σ ∘ ⋆_ℂ` on smooth `ℂ`-valued
`(k + 2)`-forms, landing in degree `k` (and `0` when `k + 2 > 2d`). -/
def lefschetzLambdaSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    (k : ℕ) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2) →ₗ[ℂ] SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k :=
  if h : k + 2 ≤ 2 * d then
    (-1 : ℂ) ^ k •
      ((complexHodgeStar hσ (show (2 * d - (k + 2) + 2) + k = 2 * d by omega)).comp
        ((lefschetzLSmooth hσ (2 * d - (k + 2))).comp
          (complexHodgeStar hσ (show (k + 2) + (2 * d - (k + 2)) = 2 * d by omega))))
  else 0

/-- Formula for `lefschetzLambdaSmooth` when `k + 2 ≤ 2d`. -/
theorem lefschetzLambdaSmooth_of_le {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : (k + 2) + l = 2 * d)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    lefschetzLambdaSmooth hσ k ψ =
      (-1 : ℂ) ^ k • complexHodgeStar hσ (show (l + 2) + k = 2 * d by omega)
        (lefschetzLSmooth hσ l (complexHodgeStar hσ hkl ψ)) := by
  have hk : k + 2 ≤ 2 * d := by omega
  have hl : 2 * d - (k + 2) = l := by omega
  simp only [lefschetzLambdaSmooth, hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply]
  congr 1; subst hl; rfl

/-- `lefschetzLambdaSmooth` vanishes when `2d < k + 2`. -/
@[simp] theorem lefschetzLambdaSmooth_of_gt {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (hk : 2 * d < k + 2)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    lefschetzLambdaSmooth hσ k ψ = 0 := by
  simp [lefschetzLambdaSmooth, not_le.mpr hk]

private lemma kahlerVolumeForm_ne_zero {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M) :
    ∃ v : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x, (kahlerVolumeForm hσ).1 x v ≠ 0 := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
  let o := (kahlerWithMetricOrientation hσ).orientationAt xg
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg)).reindex
    (finCongr (by rw [((kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg).out]))
  let v0 : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := fun i ↦ (b i : Fin d → ℂ)
  refine ⟨v0, ?_⟩
  rw [kahlerVolumeForm_apply]
  change riemannianVolumeForm (kahlerWithMetricOrientation hσ) xg b ≠ 0
  rw [riemannianVolumeForm_apply]
  intro hz
  have h1 := o.volumeForm_robust' b b
  rw [hz, abs_zero, ← b.coe_toBasis, b.toBasis.det_self, abs_one] at h1
  exact zero_ne_one h1

/-- **Pointwise Hermitian adjointness of `L_σ` and `Λ_σ`**:
`⟨L_σ φ, ψ⟩_x = ⟨φ, Λ_σ ψ⟩_x` at every point `x ∈ M`. -/
theorem kahlerPointwiseInner_lefschetzLSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) (x : M) :
    kahlerPointwiseInner hσ (lefschetzLSmooth hσ k φ) ψ x =
      kahlerPointwiseInner hσ φ (lefschetzLambdaSmooth hσ k ψ) x := by
  by_cases hk : k + 2 ≤ 2 * d
  swap
  · have hψ : ψ = 0 := smoothForm_eq_zero_of_gt_dim (not_le.mp hk) ψ
    subst hψ
    rw [map_zero, ← zero_smul ℂ (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)),
      kahlerPointwiseInner_smul_right, zero_mul,
      ← zero_smul ℂ (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k),
      kahlerPointwiseInner_smul_right, zero_mul]
  set l := 2 * d - (k + 2)
  have hkl : (k + 2) + l = 2 * d := by omega
  have hkl2 : k + (l + 2) = 2 * d := by omega
  obtain ⟨v₀, hv₀⟩ := kahlerVolumeForm_ne_zero hσ x
  have hv₀C : ((kahlerVolumeForm hσ).1 x v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  suffices hmul : kahlerPointwiseInner hσ (lefschetzLSmooth hσ k φ) ψ x *
        ((kahlerVolumeForm hσ).1 x v₀ : ℂ) =
      kahlerPointwiseInner hσ φ (lefschetzLambdaSmooth hσ k ψ) x *
        ((kahlerVolumeForm hσ).1 x v₀ : ℂ) from
    mul_right_cancel₀ hv₀C hmul
  have hL := wedgeC_conjForm_complexHodgeStar hσ hkl (lefschetzLSmooth hσ k φ) ψ x
    (v₀ ∘ finCongr hkl)
  have hR := wedgeC_conjForm_complexHodgeStar hσ hkl2 φ (lefschetzLambdaSmooth hσ k ψ) x
    (v₀ ∘ finCongr hkl2)
  have hcompL : (v₀ ∘ finCongr hkl) ∘ finCongr hkl.symm = v₀ := by
    ext a; simp [Function.comp_apply]
  have hcompR : (v₀ ∘ finCongr hkl2) ∘ finCongr hkl2.symm = v₀ := by
    ext a; simp [Function.comp_apply]
  rw [hcompL] at hL; rw [hcompR] at hR
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (l + 2) = 1 := by
    rw [← pow_add, hkl2, pow_mul, neg_one_sq, one_pow]
  rw [← hL, ← hR, lefschetzLambdaSmooth_of_le hσ hkl ψ, map_smul,
    complexHodgeStar_complexHodgeStar hσ (show (l + 2) + k = 2 * d by omega) hkl2,
    smul_smul, hsign, one_smul, conjForm_lefschetzLSmooth]
  let σC := (kahlerComplexForm hσ).1.1 x
  let cφ := (conjForm φ).1 x
  let sψ := (complexHodgeStar hσ hkl ψ).1 x
  have hP1 : (SmoothForm.wedgeWith mulℂ (lefschetzLSmooth hσ k (conjForm φ))
      (complexHodgeStar hσ hkl ψ)).1 x (v₀ ∘ finCongr hkl) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ cφ σC) sψ
        (v₀ ∘ finCongr hkl) := by
    rw [SmoothForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply]
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_; congr 1
    rw [lefschetzLSmooth_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_comm mulℂ.continuous₂
        (fun a b ↦ by simp [mulℂ_apply, mul_comm]),
      show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_smul]
    rfl
  have hP2 : (SmoothForm.wedgeWith mulℂ (conjForm φ)
      (lefschetzLSmooth hσ l (complexHodgeStar hσ hkl ψ))).1 x (v₀ ∘ finCongr hkl2) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ cφ
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ σC sψ)
        (v₀ ∘ finCongr hkl ∘ Fin.cast (Nat.add_assoc k 2 l).symm) := by
    rw [SmoothForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply]
    have hfac : ((Nat.factorial k * Nat.factorial (l + 2) : ℝ)⁻¹) =
        ((Nat.factorial k * Nat.factorial (2 + l) : ℝ)⁻¹) := by rw [Nat.add_comm 2 l]
    rw [hfac]; congr 1
    let eFin : Fin (k + (2 + l)) ≃ Fin (k + (l + 2)) := finCongr (by omega)
    refine (Fintype.sum_equiv eFin.permCongr _ _ fun τ ↦ ?_).symm
    rw [Equiv.Perm.sign_permCongr]
    refine congrArg (Equiv.Perm.sign τ • ·) (congrArg₂ (fun r s ↦ mulℂ r s) ?_ ?_)
    · exact congrArg cφ (funext fun i ↦ by
        simp only [Function.comp_apply, Equiv.permCongr_apply, eFin, finCongr_symm_apply,
          finCongr_apply]; exact congrArg v₀ (Fin.ext rfl))
    · rw [lefschetzLSmooth_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
      exact congrArg (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ σC sψ)
        (funext fun j ↦ by
          simp only [Function.comp_apply, Equiv.permCongr_apply, eFin, finCongr_symm_apply,
            finCongr_apply]
          have harg : Fin.natAdd k j =
              Fin.cast (show k + (l + 2) = k + (2 + l) by omega)
                (Fin.natAdd k (Fin.cast (Nat.add_comm 2 l) j)) := Fin.ext (by simp)
          exact congrArg v₀ (Fin.ext (congrArg (fun a ↦ (τ a).val) harg)))
  rw [hP1, hP2]
  exact ContinuousAlternatingMap.pairedWedge_assoc mulℂ mulℂ mulℂ mulℂ
    mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂
    (fun a b c ↦ by simp [mulℂ_apply, mul_assoc]) cφ σC sψ (v₀ ∘ finCongr hkl)

/-- `lefschetzLambdaSmooth` maps `(p + 1, q + 1)`-forms to `(p, q)`-forms. -/
theorem lefschetzLambdaSmooth_isOfType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k p q : ℕ} {ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)}
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) M) (p + 1) (q + 1)) :
    (lefschetzLambdaSmooth hσ k ψ).IsOfType (ofComplexManifold (Fin d → ℂ) M) p q := by
  have hpq : p + q = k := by have := hψ.add_eq; omega
  by_cases hbd : p + 1 ≤ d ∧ q + 1 ≤ d
  · obtain ⟨hp1, hq1⟩ := hbd
    rw [lefschetzLambdaSmooth_of_le hσ (show (k + 2) + ((d - (q + 1)) + (d - (p + 1))) = 2 * d
      by omega)]
    have h1 := complexHodgeStar_isOfType hσ
      (show (k + 2) + ((d - (q + 1)) + (d - (p + 1))) = 2 * d by omega) hp1 hq1 hψ
    have h2 := lefschetzLSmooth_isOfType hσ h1
    have h3 := complexHodgeStar_isOfType hσ
      (show (((d - (q + 1)) + (d - (p + 1))) + 2) + k = 2 * d by omega) (by omega) (by omega) h2
    have h4 : (d - (d - (p + 1) + 1)) = p := by omega
    have h5 : (d - (d - (q + 1) + 1)) = q := by omega
    rw [h4, h5] at h3
    exact h3.smul _
  · have hψ0 : ψ = 0 := smoothForm_isOfType_eq_zero_of_lt hψ (by omega)
    rw [hψ0, map_zero]
    exact SmoothForm.isOfType_iff_forall.mpr
      ⟨hpq, fun x ↦ ContinuousAlternatingMap.isOfType_iff.mpr ⟨hpq, by simp⟩⟩

/-- `lefschetzLambdaSmooth` annihilates `(p, 0)`-forms. -/
theorem lefschetzLambdaSmooth_eq_zero_of_isOfType_zero_right {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k p : ℕ} {ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)}
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p 0) :
    lefschetzLambdaSmooth hσ k ψ = 0 := by
  by_cases hp : p ≤ d
  · have hpk : p = k + 2 := by have := hψ.add_eq; omega
    rw [lefschetzLambdaSmooth_of_le hσ (show (k + 2) + (d + (d - p)) = 2 * d by omega)]
    have h1 := complexHodgeStar_isOfType hσ (show (k + 2) + (d + (d - p)) = 2 * d by omega)
      hp (Nat.zero_le d) hψ
    simp only [Nat.sub_zero] at h1
    have h2 := lefschetzLSmooth_isOfType hσ h1
    rw [smoothForm_isOfType_eq_zero_of_lt h2 (Or.inl (Nat.lt_succ_self d)), map_zero, smul_zero]
  · rw [smoothForm_isOfType_eq_zero_of_lt hψ (Or.inl (not_le.mp hp)), map_zero]

/-- `lefschetzLambdaSmooth` annihilates `(0, q)`-forms. -/
theorem lefschetzLambdaSmooth_eq_zero_of_isOfType_zero_left {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k q : ℕ} {ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)}
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) M) 0 q) :
    lefschetzLambdaSmooth hσ k ψ = 0 := by
  by_cases hq : q ≤ d
  · have hqk : q = k + 2 := by have := hψ.add_eq; omega
    rw [lefschetzLambdaSmooth_of_le hσ (show (k + 2) + ((d - q) + d) = 2 * d by omega)]
    have h1 := complexHodgeStar_isOfType hσ (show (k + 2) + ((d - q) + d) = 2 * d by omega)
      (Nat.zero_le d) hq hψ
    simp only [Nat.sub_zero] at h1
    have h2 := lefschetzLSmooth_isOfType hσ h1
    rw [smoothForm_isOfType_eq_zero_of_lt h2 (Or.inr (Nat.lt_succ_self d)), map_zero, smul_zero]
  · rw [smoothForm_isOfType_eq_zero_of_lt hψ (Or.inr (not_le.mp hq)), map_zero]

/-- `lefschetzLambdaSmooth` commutes with complex conjugation `conjForm`. -/
theorem conjForm_lefschetzLambdaSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    conjForm (lefschetzLambdaSmooth hσ k ψ) = lefschetzLambdaSmooth hσ k (conjForm ψ) := by
  by_cases hk : k + 2 ≤ 2 * d
  · set l := 2 * d - (k + 2)
    have hkl : (k + 2) + l = 2 * d := by omega
    rw [lefschetzLambdaSmooth_of_le hσ hkl, lefschetzLambdaSmooth_of_le hσ hkl, conjForm_smul,
      map_pow, map_neg, map_one, ← complexHodgeStar_conj hσ, conjForm_lefschetzLSmooth hσ,
      ← complexHodgeStar_conj hσ]
  · rw [lefschetzLambdaSmooth_of_gt hσ (not_le.mp hk),
      lefschetzLambdaSmooth_of_gt hσ (not_le.mp hk), map_zero]

/-- `lefschetzLambdaSmooth` is `C^∞(M, ℂ)`-linear at every point. -/
theorem lefschetzLambdaSmooth_smulSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) (x : M) :
    (lefschetzLambdaSmooth hσ k (smulSmoothForm g hg ψ)).1 x =
      g x • (lefschetzLambdaSmooth hσ k ψ).1 x := by
  by_cases hk : k + 2 ≤ 2 * d
  · set l := 2 * d - (k + 2)
    have hkl : (k + 2) + l = 2 * d := by omega
    have h1 : complexHodgeStar hσ hkl (smulSmoothForm g hg ψ) =
        smulSmoothForm g hg (complexHodgeStar hσ hkl ψ) := by
      ext y v; rw [complexHodgeStar_smulSmooth, smulSmoothForm_apply]; rfl
    have h2 : lefschetzLSmooth hσ l (smulSmoothForm g hg (complexHodgeStar hσ hkl ψ)) =
        smulSmoothForm g hg (lefschetzLSmooth hσ l (complexHodgeStar hσ hkl ψ)) := by
      ext y v; rw [lefschetzLSmooth_smulSmooth, smulSmoothForm_apply]; rfl
    rw [lefschetzLambdaSmooth_of_le hσ hkl, lefschetzLambdaSmooth_of_le hσ hkl, h1, h2]
    ext v
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      complexHodgeStar_smulSmooth, smul_eq_mul]; ring
  · rw [lefschetzLambdaSmooth_of_gt hσ (not_le.mp hk),
      lefschetzLambdaSmooth_of_gt hσ (not_le.mp hk)]
    ext v; simp

/-! ### 2. Naturality of `⋆_ℂ`, `⟨·, ·⟩`, `L_σ`, `Λ_σ` under Local Biholomorphisms -/

section LocalBiholomorphismNaturality

variable {N : Type} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N]

private lemma mfderiv_ofWithMetric_val' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (xg : WithMetric hσ.toContMDiffRiemannianMetric)
    (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → M) xg u :
        TangentSpace 𝓘(ℝ, Fin d → ℂ) xg.ofWithMetric) = (u : Fin d → ℂ) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) xg.ofWithMetric ↦ (L u : Fin d → ℂ))
    (WithMetric.mfderiv_ofWithMetric (g := hσ.toContMDiffRiemannianMetric) xg)

private lemma kahler_inner_eq' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    inner ℝ u v = (σ.1 x ![u, fun a ↦ Complex.I * v a] : ℝ) := by
  rw [WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply,
    mfderiv_ofWithMetric_val', mfderiv_ofWithMetric_val']
  let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := (u : Fin d → ℂ)
  let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := (v : Fin d → ℂ)
  have hJv : (ofComplexManifold (Fin d → ℂ) M).toEndomorphism x v' =
      ((fun a ↦ Complex.I * v a : Fin d → ℂ) : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := by
    rw [toEndomorphism_ofComplexManifold]; rfl
  change (σ.1 x ![u', (ofComplexManifold (Fin d → ℂ) M).toEndomorphism x v'] : ℝ) = _
  rw [hJv]

private lemma orientationAt_kahlerOrientation' {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X] (x : X) :
    (kahlerOrientation (d := d) (M := X)).orientationAt x =
      _root_.Orientation.reindex ℝ (Fin d → ℂ)
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
        (complexOrientation (Fin d → ℂ)) := by
  change ((complexManifoldOrientation (Fin d → ℂ) X).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))).orientationAt x = _
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]; rfl

private lemma alternatingFormEquiv_map_eq' {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    {α : V [⋀^Fin k]→L[ℝ] ℝ} {α' : W [⋀^Fin k]→L[ℝ] ℝ} {a : ⋀[ℝ]^k V}
    (ha : alternatingFormEquiv V k a = α) (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) :
    alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a) = α' := by
  ext w
  have h1 := congrArg (fun A : V [⋀^Fin k]→L[ℝ] ℝ ↦ A (e.symm ∘ w))
    (LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry a)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ha, hα (e.symm ∘ w)] at h1
  have hcomp : (fun i ↦ e.toLinearIsometry.toContinuousLinearMap (e.symm (w i))) = w :=
    funext fun i ↦ e.apply_symm_apply (w i)
  have hcomp' : (e : V → W) ∘ e.symm ∘ w = w := funext fun i ↦ e.apply_symm_apply (w i)
  change alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a)
    (fun i ↦ e.toLinearIsometry.toContinuousLinearMap (e.symm (w i))) = _ at h1
  rwa [hcomp, hcomp'] at h1

private lemma formHodgeStar_congr_isometry' {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m k l : ℕ}
    [Fact (Module.finrank ℝ V = m)] [Fact (Module.finrank ℝ W = m)]
    (hklV : k + l = Module.finrank ℝ V) (hklW : k + l = Module.finrank ℝ W)
    (e : V ≃ₗᵢ[ℝ] W) (oV : _root_.Orientation ℝ V (Fin m)) (oW : _root_.Orientation ℝ W (Fin m))
    (hor : _root_.Orientation.map (Fin m) e.toLinearEquiv oV = oW)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (α' : W [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) (v : Fin l → V) :
    oW.formHodgeStar hklW α' (e ∘ v) = oV.formHodgeStar hklV α v := by
  obtain ⟨a, ha⟩ := (alternatingFormEquiv V k).surjective α
  rw [← ha, ← alternatingFormEquiv_map_eq' e ha hα, Orientation.formHodgeStar_alternatingFormEquiv,
    Orientation.formHodgeStar_alternatingFormEquiv, ← hor, oV.hodgeStar_map e hklV hklW a]
  have h2 := congrArg (fun A : V [⋀^Fin l]→L[ℝ] ℝ ↦ A v)
    (LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry (oV.hodgeStar hklV a))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2; exact h2

private lemma alternatingFormInner_congr_isometry' {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}
    (e : V ≃ₗᵢ[ℝ] W) (α β : V [⋀^Fin k]→L[ℝ] ℝ) (α' β' : W [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) (hβ : ∀ w : Fin k → V, β w = β' (e ∘ w)) :
    alternatingFormInner V k α β = alternatingFormInner W k α' β' := by
  obtain ⟨a, ha⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨b, hb⟩ := (alternatingFormEquiv V k).surjective β
  rw [← ha, ← hb, ← alternatingFormEquiv_map_eq' e ha hα, ← alternatingFormEquiv_map_eq' e hb hβ,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv]
  exact (exteriorPower.inner_map_map e.toLinearIsometry a b).symm

private lemma toWithMetricForm_apply' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k)
    (xg : WithMetric hσ.toContMDiffRiemannianMetric)
    (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) :
    ((toWithMetricForm hσ α).1 xg v : ℝ) = α.1 xg.ofWithMetric (fun i ↦ (v i : Fin d → ℂ)) := by
  change (SmoothForm.mpullback (WithMetric.ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    (WithMetric.contMDiff_ofWithMetric (g := hσ.toContMDiffRiemannianMetric)) α).1 xg v = _
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  exact congrArg (α.1 xg.ofWithMetric) (funext fun i ↦ mfderiv_ofWithMetric_val' hσ xg (v i))

private lemma orientation_map_complexLinearEquiv (Dℂ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) :
    _root_.Orientation.map (Fin (2 * d)) (Dℂ.restrictScalars ℝ)
      (_root_.Orientation.reindex ℝ (Fin d → ℂ)
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
        (complexOrientation (Fin d → ℂ))) =
    _root_.Orientation.reindex ℝ (Fin d → ℂ)
      (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
      (complexOrientation (Fin d → ℂ)) := by
  have h := LinearEquiv.map_complexOrientation_self Dℂ
  have hcomm : ∀ o : _root_.Orientation ℝ (Fin d → ℂ) (Fin (2 * Module.finrank ℂ (Fin d → ℂ))),
      _root_.Orientation.map (Fin (2 * d)) (Dℂ.restrictScalars ℝ)
        (_root_.Orientation.reindex ℝ (Fin d → ℂ)
          (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ))) o) =
      _root_.Orientation.reindex ℝ (Fin d → ℂ)
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
        (_root_.Orientation.map (Fin (2 * Module.finrank ℂ (Fin d → ℂ)))
          (Dℂ.restrictScalars ℝ) o) := by
    intro o
    induction o using Module.Ray.ind with
    | h f hf =>
      rw [_root_.Orientation.reindex_apply, _root_.Orientation.map_apply,
        _root_.Orientation.map_apply, _root_.Orientation.reindex_apply]
      congr 1
  rw [hcomm, h]

private def tangentIsometryOfLinearEquiv
    (gN : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : N ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (gM : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x)) (xN : N) (xM : M)
    (Dℂ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hinner : ∀ u : Fin d → ℂ,
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gM xM)) _ (Dℂ u) (Dℂ u) =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gN xN)) _ u u) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gN xN) ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gM xM) where
  toLinearEquiv := Dℂ.restrictScalars ℝ
  norm_map' u := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1; exact hinner (u : Fin d → ℂ)

private lemma localBihol_inner_eq {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) (x : N) (u : Fin d → ℂ) :
    let Dℂ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
      ((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric (f x))) _ (Dℂ u) (Dℂ u) =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric
          (hσ.mpullback_of_isLocalDiffeomorph hf).toContMDiffRiemannianMetric x)) _ u u := by
  intro Dℂ
  let xN := WithMetric.toWithMetric
    (hσ.mpullback_of_isLocalDiffeomorph hf).toContMDiffRiemannianMetric x
  let xM := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric (f x)
  let DuC : Fin d → ℂ := Dℂ u
  let uN : TangentSpace 𝓘(ℝ, Fin d → ℂ) xN := u
  let Du : TangentSpace 𝓘(ℝ, Fin d → ℂ) xM := DuC
  change @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xM) _ Du Du =
    @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xN) _ uN uN
  rw [kahler_inner_eq' hσ, kahler_inner_eq' (hσ.mpullback_of_isLocalDiffeomorph hf)]
  have hDℂ : ∀ v : Fin d → ℂ, Dℂ v = mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x v := fun v ↦
    congrArg (fun L : TangentSpace 𝓘(ℂ, Fin d → ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) (f x) ↦
      (L v : Fin d → ℂ)) ((hf x).mfderivToContinuousLinearEquiv_coe (by simp))
  have hmfR : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x =
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x).restrictScalars ℝ :=
    ((hf x).contMDiffAt.mdifferentiableAt (by simp)).mfderiv_restrictScalars ℝ
  have hDu : DuC = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x u := by
    rw [hmfR]; exact hDℂ u
  have hDuI : (fun a ↦ Complex.I * DuC a) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (fun a ↦ Complex.I * u a) : Fin d → ℂ) := by
    have hsm : Complex.I • DuC = Dℂ (Complex.I • u) := (Dℂ.map_smul Complex.I u).symm
    rw [hDℂ (Complex.I • u)] at hsm
    change Complex.I • DuC = (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (Complex.I • u) :
      Fin d → ℂ)
    rw [hmfR]; exact hsm
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  have hvec : (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x
        (![u, fun a ↦ Complex.I * u a] i) : Fin d → ℂ)) =
      ![DuC, fun a ↦ Complex.I * DuC a] := by
    ext i; fin_cases i
    · exact hDu.symm
    · exact hDuI.symm
  exact congrArg (σ.1 (f x)) hvec.symm

private lemma kahlerRealHodgeStar_apply' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) (x : M) (v : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (kahlerRealHodgeStar hσ hkl α).1 x v =
      RoughForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α).1
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  change (SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric)
    WithMetric.contMDiff_toWithMetric
    (SmoothForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α))).1 x v = _
  rw [SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.coe_hodgeStar]
  refine congrArg (RoughForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl
    (toWithMetricForm hσ α).1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) ?_
  funext i
  rw [WithMetric.mfderiv_toWithMetric]; rfl

private lemma tangentIsometryOfLinearEquiv_toLinearEquiv
    (gN : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : N ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (gM : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x)) (xN : N) (xM : M)
    (Dℂ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hinner : ∀ u : Fin d → ℂ,
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gM xM)) _ (Dℂ u) (Dℂ u) =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gN xN)) _ u u) :
    (tangentIsometryOfLinearEquiv gN gM xN xM Dℂ hinner).toLinearEquiv = Dℂ.restrictScalars ℝ :=
  rfl

private lemma tangentIsometryOfLinearEquiv_apply
    (gN : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : N ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (gM : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x)) (xN : N) (xM : M)
    (Dℂ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hinner : ∀ u : Fin d → ℂ,
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gM xM)) _ (Dℂ u) (Dℂ u) =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gN xN)) _ u u)
    (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gN xN)) :
    (tangentIsometryOfLinearEquiv gN gM xN xM Dℂ hinner u : Fin d → ℂ) = Dℂ (u : Fin d → ℂ) :=
  rfl

private lemma kahlerRealHodgeStar_mpullback_aux {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {σN : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N} (hσN : σN.IsKahler (Fin d → ℂ))
    (hpbσ : SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ = σN)
    {k l : ℕ} (hkl : k + l = 2 * d) (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (kahlerRealHodgeStar hσ hkl α) =
      kahlerRealHodgeStar hσN hkl
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff α) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  ext x v
  let xN := WithMetric.toWithMetric hσN.toContMDiffRiemannianMetric x
  let xM := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric (f x)
  let Dℂ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    ((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hinner : ∀ u : Fin d → ℂ,
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xM) _ (Dℂ u) (Dℂ u) =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xN) _ u u := fun u ↦ by
    subst hpbσ
    exact localBihol_inner_eq hσ hf x u
  let e := tangentIsometryOfLinearEquiv hσN.toContMDiffRiemannianMetric
    hσ.toContMDiffRiemannianMetric x (f x) Dℂ hinner
  have he_eq : ∀ u : Fin d → ℂ, (e u : Fin d → ℂ) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x u : Fin d → ℂ) := fun u ↦ by
    have hmfR : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x =
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x).restrictScalars ℝ :=
      ((hf x).contMDiffAt.mdifferentiableAt (by simp)).mfderiv_restrictScalars ℝ
    rw [hmfR]
    exact (tangentIsometryOfLinearEquiv_apply _ _ _ _ _ _ u).trans
      (congrArg (fun L : TangentSpace 𝓘(ℂ, Fin d → ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) (f x) ↦
        (L u : Fin d → ℂ)) ((hf x).mfderivToContinuousLinearEquiv_coe (by simp)))
  have hor : _root_.Orientation.map (Fin (2 * d)) e.toLinearEquiv
      ((kahlerWithMetricOrientation hσN).orientationAt xN) =
      (kahlerWithMetricOrientation hσ).orientationAt xM := by
    have hL : (kahlerWithMetricOrientation hσN).orientationAt xN =
        _root_.Orientation.reindex ℝ (Fin d → ℂ)
          (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
          (complexOrientation (Fin d → ℂ)) :=
      (orientationAt_kahlerWithMetricOrientation hσN xN).trans (orientationAt_kahlerOrientation' x)
    have hR : (kahlerWithMetricOrientation hσ).orientationAt xM =
        _root_.Orientation.reindex ℝ (Fin d → ℂ)
          (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
          (complexOrientation (Fin d → ℂ)) :=
      (orientationAt_kahlerWithMetricOrientation hσ xM).trans
        (orientationAt_kahlerOrientation' (f x))
    have he_lin : e.toLinearEquiv = Dℂ.restrictScalars ℝ :=
      tangentIsometryOfLinearEquiv_toLinearEquiv _ _ _ _ _ _
    exact (congrArg (fun L ↦ _root_.Orientation.map (Fin (2 * d)) L
        ((kahlerWithMetricOrientation hσN).orientationAt xN)) he_lin).trans <|
      (congrArg (_root_.Orientation.map (Fin (2 * d)) (Dℂ.restrictScalars ℝ)) hL).trans <|
        (orientation_map_complexLinearEquiv Dℂ).trans hR.symm
  let _ := (kahlerWithMetricOrientation hσN).fact_finrank_tangentSpace xN
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xM
  have hα (w : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xN) :
      ((toWithMetricForm hσN (SmoothForm.mpullback f hfR α)).1 xN w : ℝ) =
      ((toWithMetricForm hσ α).1 xM (e ∘ w) : ℝ) :=
    let w0 : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := fun i ↦ (w i : Fin d → ℂ)
    (toWithMetricForm_apply' hσN (SmoothForm.mpullback f hfR α) xN w).trans <|
      (show (SmoothForm.mpullback f hfR α).1 x w0 =
          α.1 (f x) (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (w0 i)) by
        rw [SmoothForm.coe_mpullback, mpullback_apply]).trans <|
        (congrArg (α.1 (f x)) (funext fun i ↦ (he_eq (w i)).symm)).trans
          (toWithMetricForm_apply' hσ α xM (e ∘ w)).symm
  have hmain := formHodgeStar_congr_isometry'
    (hkl.trans ((kahlerWithMetricOrientation hσN).fact_finrank_tangentSpace xN).out.symm)
    (hkl.trans ((kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xM).out.symm)
    e _ _ hor _ _ hα v
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 (WithMetric hσ.toContMDiffRiemannianMetric) :=
    IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 (WithMetric hσN.toContMDiffRiemannianMetric) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hM := kahlerRealHodgeStar_apply' hσ hkl α (f x) (fun i ↦ (e (v i) : Fin d → ℂ))
  have hN := kahlerRealHodgeStar_apply' hσN hkl (SmoothForm.mpullback f hfR α) x v
  rw [RoughForm.hodgeStar_apply] at hM hN
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  have hv : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (v i)) =
      fun i ↦ (e (v i) : TangentSpace 𝓘(ℝ, Fin d → ℂ) (f x)) := funext fun i ↦ (he_eq (v i)).symm
  rw [hv]; exact hM.trans (hmain.trans hN.symm)

private lemma kahlerRealHodgeStar_mpullback {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) {k l : ℕ}
    (hkl : k + l = 2 * d) (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (kahlerRealHodgeStar hσ hkl α) =
      kahlerRealHodgeStar (hσ.mpullback_of_isLocalDiffeomorph hf) hkl
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff α) :=
  kahlerRealHodgeStar_mpullback_aux hσ hf (hσ.mpullback_of_isLocalDiffeomorph hf) rfl hkl α

/-- Pullback along a local biholomorphism commutes with `complexHodgeStar`. -/
theorem complexHodgeStar_mpullback {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) {k l : ℕ}
    (hkl : k + l = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (complexHodgeStar hσ hkl φ) =
      complexHodgeStar (hσ.mpullback_of_isLocalDiffeomorph hf) hkl
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  let hσN := hσ.mpullback_of_isLocalDiffeomorph hf
  have hpart (L : ℂ →L[ℝ] ℝ) (hL : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X] {τ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) X}
      (hτ : τ.IsKahler (Fin d → ℂ)) (γ : SmoothForm 𝓘(ℝ, Fin d → ℂ) X ℂ k),
      SmoothForm.mapCoeff L (complexHodgeStar hτ hkl γ) =
        kahlerRealHodgeStar hτ hkl (SmoothForm.mapCoeff L γ)) (x : N)
      (v : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
      L ((SmoothForm.mpullback f hfR (complexHodgeStar hσ hkl φ)).1 x v) =
        L ((complexHodgeStar hσN hkl (SmoothForm.mpullback f hfR φ)).1 x v) := by
    have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℝ l ↦ η.1 x v)
      (SmoothForm.mpullback_mapCoeff L f hfR (complexHodgeStar hσ hkl φ))
    have h2 := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℝ l ↦ η.1 x v)
      (kahlerRealHodgeStar_mpullback hσ hf hkl (SmoothForm.mapCoeff L φ))
    have h3 := SmoothForm.mpullback_mapCoeff L f hfR φ
    rw [← RoughForm.mapCoeff_apply, ← SmoothForm.coe_mapCoeff,
      ← RoughForm.mapCoeff_apply, ← SmoothForm.coe_mapCoeff, hL hσN, ← h3, ← h2, ← hL hσ, h1]
  ext x v
  exact Complex.ext
    (hpart Complex.reCLM (fun hτ γ ↦ mapCoeff_re_complexHodgeStar hτ hkl γ) x v)
    (hpart Complex.imCLM (fun hτ γ ↦ mapCoeff_im_complexHodgeStar hτ hkl γ) x v)

private lemma kahlerRealHodgeStar_one_eq_volumeForm {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X]
    {τ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) X} (hτ : τ.IsKahler (Fin d → ℂ)) :
    kahlerRealHodgeStar hτ (zero_add (2 * d))
        (SmoothForm.ofFunction
          (⟨fun _ : X ↦ (1 : ℝ), contMDiff_const⟩ : C^∞⟮𝓘(ℝ, Fin d → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯)) =
      kahlerVolumeForm hτ := by
  let f1 : C^∞⟮𝓘(ℝ, Fin d → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ : X ↦ (1 : ℝ), contMDiff_const⟩
  let oneX : SmoothForm 𝓘(ℝ, Fin d → ℂ) X ℝ 0 := SmoothForm.ofFunction f1
  ext x v
  have h1 := kahlerRealHodgeStar_apply' hτ (zero_add (2 * d)) oneX x v
  rw [RoughForm.hodgeStar_apply] at h1
  let xg := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  let vg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg := v
  let _ := (kahlerWithMetricOrientation hτ).fact_finrank_tangentSpace xg
  let o := (kahlerWithMetricOrientation hτ).orientationAt xg
  rw [kahlerVolumeForm_apply, h1]
  have hconst : (toWithMetricForm hτ oneX).1 xg =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) (Fin 0) 1 := by
    ext w
    rw [toWithMetricForm_apply', ContinuousAlternatingMap.constOfIsEmpty_apply]
    have h0 : (fun i : Fin 0 ↦ (w i : Fin d → ℂ)) =
        (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := funext fun i ↦ Fin.elim0 i
    change (SmoothForm.ofFunction f1).1 x (fun i ↦ (w i : Fin d → ℂ)) = 1
    rw [h0, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl
  change o.formHodgeStar _ ((toWithMetricForm hτ oneX).1 xg) vg =
    riemannianVolumeForm (kahlerWithMetricOrientation hτ) xg vg
  rw [riemannianVolumeForm_apply, hconst, o.formHodgeStar_constOfIsEmpty, one_smul]
  exact o.volumeFormL_apply vg

/-- Pullback along a local biholomorphism preserves `kahlerVolumeForm`. -/
theorem kahlerVolumeForm_mpullback {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (kahlerVolumeForm hσ) =
      kahlerVolumeForm (hσ.mpullback_of_isLocalDiffeomorph hf) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  let f1M : C^∞⟮𝓘(ℝ, Fin d → ℂ), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ : M ↦ (1 : ℝ), contMDiff_const⟩
  let f1N : C^∞⟮𝓘(ℝ, Fin d → ℂ), N; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ : N ↦ (1 : ℝ), contMDiff_const⟩
  let oneM : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ 0 := SmoothForm.ofFunction f1M
  let oneN : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℝ 0 := SmoothForm.ofFunction f1N
  have hpb_one : SmoothForm.mpullback f hfR oneM = oneN := by
    ext x v
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    change (SmoothForm.ofFunction f1M).1 (f x) _ = (SmoothForm.ofFunction f1N).1 x v
    rw [SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]; rfl
  rw [← kahlerRealHodgeStar_one_eq_volumeForm hσ,
    kahlerRealHodgeStar_mpullback hσ hf (zero_add (2 * d)) oneM, hpb_one,
    kahlerRealHodgeStar_one_eq_volumeForm (hσ.mpullback_of_isLocalDiffeomorph hf)]

/-- Pullback along a local biholomorphism preserves `kahlerPointwiseInner`. -/
theorem kahlerPointwiseInner_mpullback {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) {k : ℕ}
    (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : N) :
    kahlerPointwiseInner (hσ.mpullback_of_isLocalDiffeomorph hf)
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ)
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff ψ) x =
      kahlerPointwiseInner hσ φ ψ (f x) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  let hσN := hσ.mpullback_of_isLocalDiffeomorph hf
  by_cases hk : k ≤ 2 * d
  swap
  · have hφ : φ = 0 := smoothForm_eq_zero_of_gt_dim (not_le.mp hk) φ
    subst hφ
    rw [map_zero, ← zero_smul ℂ (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k),
      kahlerPointwiseInner_smul_left, map_zero, zero_mul,
      ← zero_smul ℂ (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k),
      kahlerPointwiseInner_smul_left, map_zero, zero_mul]
  set l := 2 * d - k
  have hkl : k + l = 2 * d := by omega
  obtain ⟨v₀, hv₀⟩ := kahlerVolumeForm_ne_zero hσN x
  have hv₀C : ((kahlerVolumeForm hσN).1 x v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  suffices hmul : kahlerPointwiseInner hσN (SmoothForm.mpullback f hfR φ)
        (SmoothForm.mpullback f hfR ψ) x * ((kahlerVolumeForm hσN).1 x v₀ : ℂ) =
      kahlerPointwiseInner hσ φ ψ (f x) * ((kahlerVolumeForm hσN).1 x v₀ : ℂ) from
    mul_right_cancel₀ hv₀C hmul
  have hN := wedgeC_conjForm_complexHodgeStar hσN hkl (SmoothForm.mpullback f hfR φ)
    (SmoothForm.mpullback f hfR ψ) x (v₀ ∘ finCongr hkl)
  have hM := wedgeC_conjForm_complexHodgeStar hσ hkl φ ψ (f x)
    ((fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (v₀ i)) ∘ finCongr hkl)
  have hcompN : (v₀ ∘ finCongr hkl) ∘ finCongr hkl.symm = v₀ := by ext a; simp [Function.comp_apply]
  have hcompM : ((fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (v₀ i)) ∘ finCongr hkl) ∘
      finCongr hkl.symm = fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (v₀ i) := by
    ext a; simp [Function.comp_apply]
  rw [hcompN] at hN; rw [hcompM] at hM
  have hvol : (kahlerVolumeForm hσ).1 (f x)
      (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (v₀ i)) =
      (kahlerVolumeForm hσN).1 x v₀ := by
    have hv := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℝ (2 * d) ↦ η.1 x v₀)
      (kahlerVolumeForm_mpullback hσ hf)
    rw [SmoothForm.coe_mpullback, mpullback_apply] at hv
    exact hv
  rw [hvol] at hM
  have hconj_pb : conjForm (SmoothForm.mpullback f hfR φ) =
      SmoothForm.mpullback f hfR (conjForm φ) := by
    ext y w; simp only [conjForm_apply, SmoothForm.coe_mpullback, mpullback_apply]
  rw [← hN, ← hM, ← complexHodgeStar_mpullback hσ hf hkl ψ, hconj_pb,
    ← SmoothForm.mpullback_wedgeWith mulℂ f hfR (conjForm φ) (complexHodgeStar hσ hkl ψ),
    SmoothForm.coe_mpullback, mpullback_apply]
  congr 1

/-- Pullback along a local biholomorphism commutes with `lefschetzLSmooth`. -/
theorem lefschetzLSmooth_mpullback {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (lefschetzLSmooth hσ k φ) =
      lefschetzLSmooth (hσ.mpullback_of_isLocalDiffeomorph hf) k
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  ext x v
  rw [SmoothForm.mpullback_apply, lefschetzLSmooth_apply, lefschetzLSmooth_apply]
  have hσmp : SmoothForm.mpullback f hfR (kahlerComplexForm hσ).1 =
      (kahlerComplexForm (hσ.mpullback_of_isLocalDiffeomorph hf)).1 := by
    ext y w; rw [SmoothForm.mpullback_apply, kahlerComplexForm_apply, kahlerComplexForm_apply,
      SmoothForm.mpullback_apply]
  rw [← hσmp]
  have hmp := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ (2 + k) ↦
    η.1 x (v ∘ Fin.cast (Nat.add_comm 2 k)))
    (SmoothForm.mpullback_wedgeWith mulℂ f hfR (kahlerComplexForm hσ).1 φ)
  rw [← hmp, SmoothForm.mpullback_apply]; rfl

/-- Pullback along a local biholomorphism commutes with `lefschetzLambdaSmooth`. -/
theorem lefschetzLambdaSmooth_mpullback {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) (k : ℕ)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (lefschetzLambdaSmooth hσ k ψ) =
      lefschetzLambdaSmooth (hσ.mpullback_of_isLocalDiffeomorph hf) k
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff ψ) := by
  by_cases hk : k + 2 ≤ 2 * d
  · set l := 2 * d - (k + 2)
    have hkl : (k + 2) + l = 2 * d := by omega
    rw [lefschetzLambdaSmooth_of_le hσ hkl,
      lefschetzLambdaSmooth_of_le (hσ.mpullback_of_isLocalDiffeomorph hf) hkl]
    have hsm : SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff
          ((-1 : ℂ) ^ k • complexHodgeStar hσ (show (l + 2) + k = 2 * d by omega)
            (lefschetzLSmooth hσ l (complexHodgeStar hσ hkl ψ))) =
        (-1 : ℂ) ^ k • SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff
          (complexHodgeStar hσ (show (l + 2) + k = 2 * d by omega)
            (lefschetzLSmooth hσ l (complexHodgeStar hσ hkl ψ))) := by
      ext y w
      rw [SmoothForm.mpullback_apply, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
        Pi.smul_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smul_apply, SmoothForm.mpullback_apply]
    rw [hsm, complexHodgeStar_mpullback hσ hf, lefschetzLSmooth_mpullback hσ hf,
      complexHodgeStar_mpullback hσ hf]
  · rw [lefschetzLambdaSmooth_of_gt hσ (not_le.mp hk),
      lefschetzLambdaSmooth_of_gt (hσ.mpullback_of_isLocalDiffeomorph hf) (not_le.mp hk), map_zero]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
private lemma mfderiv_subtypeVal_eq {U : Opens M} (y : U) (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Subtype.val : U → M) y u = (u : Fin d → ℂ) := by
  rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]

/-- At a flat point where `σ_x = stdKahlerForm d`, `lefschetzLambdaSmooth` agrees with
`KollarFlatKahler.lefschetzLambda`. -/
theorem lefschetzLambdaSmooth_eq_flat {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 2)) (x : M)
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 x ![u, v] : ℂ) = stdKahlerForm d ![u, v]) :
    (lefschetzLambdaSmooth hσ k ψ).1 x = lefschetzLambda (ψ.1 x) := by
  let lamx : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := (lefschetzLambdaSmooth hσ k ψ).1 x
  let ψx : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ := ψ.1 x
  let δ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := lamx - lefschetzLambda ψx
  suffices h0 : hermFormNormSq δ = 0 from sub_eq_zero.mp ((hermFormNormSq_eq_zero_iff δ).mp h0)
  rw [← Complex.ofReal_eq_zero, ← hermFormInner_self]
  let e := chartAt (Fin d → ℂ) x
  let U : Opens M := ⟨e.source, e.open_source⟩
  let xU : U := ⟨x, mem_chart_source (Fin d → ℂ) x⟩
  have hsub : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (Subtype.val : U → M) :=
    isLocalDiffeomorph_subtype_val
  have he_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun y : U ↦ e y.1) := by
    intro y
    have hc : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e y.1 :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) y.2
    exact hc.comp y (contMDiff_subtype_val y)
  let cδ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ k :=
    ⟨fun _ ↦ δ, (isSmoothForm_modelSpace_iff.mpr contDiff_const).mem_smoothBundleForms⟩
  let α : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k := SmoothForm.mpullback (fun y : U ↦ e y.1) he_sm cδ
  have hα_x : (α.1 xU : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) = δ := by
    ext v
    rw [SmoothForm.mpullback_apply]
    have hmf : ∀ u : TangentSpace 𝓘(ℝ, Fin d → ℂ) xU,
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y : U ↦ e y.1) xU u : Fin d → ℂ) =
          (u : Fin d → ℂ) := fun u ↦ by
      have h1 := mfderiv_comp xU
        (mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) x) (mem_chart_source (Fin d → ℂ) x))
        ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).mdifferentiable (by simp) xU)
      change (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (↑e ∘ Subtype.val) xU u : Fin d → ℂ) = _
      rw [h1, ContinuousLinearMap.comp_apply,
        mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, Fin d → ℂ)) (mem_chart_source _ x)]
      exact (tangentCoordChange_self (I := 𝓘(ℝ, Fin d → ℂ))
        (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) x)).trans (mfderiv_subtypeVal_eq xU u)
    have hv : (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y : U ↦ e y.1) xU (v i) :
        Fin d → ℂ)) = v := funext fun i ↦ hmf (v i)
    change δ (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y : U ↦ e y.1) xU (v i)) = δ v
    rw [hv]
  let hσU := hσ.mpullback_of_isLocalDiffeomorph hsub
  let ψU := SmoothForm.mpullback (Subtype.val : U → M) (hsub.restrictScalars ℝ).contMDiff ψ
  have hflatU : ∀ u v : Fin d → ℂ,
      ((SmoothForm.mpullback (Subtype.val : U → M) (hsub.restrictScalars ℝ).contMDiff σ).1 xU
        ![u, v] : ℂ) = stdKahlerForm d ![u, v] := fun u v ↦ by
    let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := u
    let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := v
    change ((SmoothForm.mpullback (Subtype.val : U → M) (hsub.restrictScalars ℝ).contMDiff σ).1 xU
      ![u', v'] : ℂ) = stdKahlerForm d ![u, v]
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hv : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Subtype.val : U → M) xU
        (![u', v'] i)) = ![u, v] := funext fun i ↦ mfderiv_subtypeVal_eq xU (![u', v'] i)
    rw [hv]; exact hflat u v
  have hψU : (ψU.1 xU : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) = ψx := by
    ext v
    let v' : Fin (k + 2) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := v
    change (SmoothForm.mpullback (Subtype.val : U → M)
      (hsub.restrictScalars ℝ).contMDiff ψ).1 xU v' = ψx v
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hv : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Subtype.val : U → M) xU (v' i)) =
        v := funext fun i ↦ mfderiv_subtypeVal_eq xU (v' i)
    rw [hv]; rfl
  have hlamU : ((lefschetzLambdaSmooth hσU k ψU).1 xU : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) = lamx := by
    rw [← lefschetzLambdaSmooth_mpullback hσ hsub k ψ]
    ext v
    let v' : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := v
    change (SmoothForm.mpullback (Subtype.val : U → M) (hsub.restrictScalars ℝ).contMDiff
      (lefschetzLambdaSmooth hσ k ψ)).1 xU v' = lamx v
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hv : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Subtype.val : U → M) xU (v' i)) =
        v := funext fun i ↦ mfderiv_subtypeVal_eq xU (v' i)
    rw [hv]; rfl
  have heq1 : hermFormInner δ lamx =
      kahlerPointwiseInner hσU α (lefschetzLambdaSmooth hσU k ψU) xU := by
    rw [kahlerPointwiseInner_eq_hermFormInner hσU α (lefschetzLambdaSmooth hσU k ψU) xU hflatU,
      hα_x, hlamU]
  have heq2 : kahlerPointwiseInner hσU (lefschetzLSmooth hσU k α) ψU xU =
      hermFormInner δ (lefschetzLambda ψx) := by
    rw [kahlerPointwiseInner_eq_hermFormInner hσU (lefschetzLSmooth hσU k α) ψU xU hflatU,
      lefschetzLSmooth_eq_flat hσU k α xU hflatU, hα_x, hψU, hermFormInner_lefschetzL]
  have hsub_inner : hermFormInner δ δ =
      hermFormInner δ lamx - hermFormInner δ (lefschetzLambda ψx) := by
    change inner ℂ (formCoords d k δ) (formCoords d k (lamx - lefschetzLambda ψx)) = _
    rw [map_sub, inner_sub_right]; rfl
  rw [hsub_inner, heq1, ← kahlerPointwiseInner_lefschetzLSmooth hσU α ψU xU, heq2, sub_self]

end LocalBiholomorphismNaturality

end LefschetzOperators

end AlgebraicGeometry.Kollar
