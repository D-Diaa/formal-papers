/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.CMField
public import PaperLib.NumberTheory.NumberField.TotallyRealBounded
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalHermitianDensity
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic

import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Definite Hermitian Spaces, Lattice Genera, and Volume Factors over General CM Extensions

Classical arithmetic theory of positive-definite Hermitian spaces and integral lattice genera over
an arbitrary CM quadratic extension $E / F$ of a totally real number field $F$ ($[E : F] = 2$,
$\sigma \in \mathrm{Gal}(E / F)$ nontrivial), extending `LocalHermitianDensity` ($F = \mathbb{Q}$)
following H. Braun (*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and
Eisenstein Series*, CBMS **93**, AMS, 1997), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ.
Math. Inst. Hautes Études Sci.* **93** (2001), 149–196, *Forum Math.* **13** (2001), 729–734, and
*Adv. Lect. Math.* **19** (2011), 183–200, Theorem 1.5). Proved under standard Lean axioms (`0`
megatheorems).

## Main declarations

* `PaperLib.UnitaryShimura.CMHermitianSpace`,
  `PaperLib.UnitaryShimura.CMHermitianSpace.IsTotallyPosDef`,
  `PaperLib.UnitaryShimura.cm_complexEmbedding_conj`, `PaperLib.UnitaryShimura.cmGramDet`.
* `PaperLib.UnitaryShimura.IsFullOELattice`, `PaperLib.UnitaryShimura.IsSelfDualOELattice`,
  `PaperLib.UnitaryShimura.CMLatticeAut`,
  `PaperLib.UnitaryShimura.InSameCMHermitianGenus`,
  `PaperLib.UnitaryShimura.CMHermitianGenusClass`,
  `PaperLib.UnitaryShimura.cmHermitianGenusMass`.
* `PaperLib.UnitaryShimura.finite_cmLatticeAut_of_isTotallyPosDef`,
  `PaperLib.UnitaryShimura.cmNormOneUnits_eq_torsion`,
  `PaperLib.UnitaryShimura.natCard_cmLatticeAut_rank_one_eq_torsionOrder`,
  `PaperLib.UnitaryShimura.cmVolFactorProd`,
  `PaperLib.UnitaryShimura.infinite_cmLatticeAut_cyclotomicEight_pell`.
-/

public section

open Complex Finset IsDedekindDomain NumberField UnitaryShimura
open scoped Matrix NumberField nonZeroDivisors Real TensorProduct

namespace PaperLib.UnitaryShimura
/-! ### 1. General-CM Hermitian Spaces, Induced `F`-Forms, and Total Positive-Definiteness -/

section CMHermitianFoundations
private lemma charZero_of_field_algebra (F E : Type*) [Field F] [CharZero F] [Field E]
    [Algebra F E] : CharZero E :=
  ⟨fun _ _ h ↦ (Nat.cast_inj (R := F)).mp ((algebraMap F E).injective (by simpa using h))⟩

section QuadFieldIdentities
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

/-- Every nontrivial `F`-automorphism of a quadratic extension `E / F` is an involution. -/
theorem cmInvolutive_of_ne_one (hσ : σ ≠ 1) : Function.Involutive σ := fun x ↦ by
  have htr := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ x
  have h1 := congrArg σ htr
  rw [σ.commutes, map_add] at h1
  linear_combination -(htr.symm.trans h1)

/-- Unique `F`-element `Algebra.trace F E x / 2` mapping to a `σ`-fixed `x ∈ E` (`CharZero F`). -/
@[expose] noncomputable def toBaseOfFixed (_hσ : σ ≠ 1) {x : E} (_hx : σ x = x) : F :=
  Algebra.trace F E x / 2

/-- `algebraMap F E (toBaseOfFixed hσ hx) = x` when `σ x = x`. -/
theorem algebraMap_toBaseOfFixed [CharZero F] (hσ : σ ≠ 1) {x : E} (hx : σ x = x) :
    algebraMap F E (toBaseOfFixed hσ hx) = x := by
  have : CharZero E := charZero_of_field_algebra F E
  rw [toBaseOfFixed, map_div₀, map_ofNat,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ x, hx, ← two_mul]
  field_simp [two_ne_zero (α := E)]

/-- Nonvanishing of `Algebra.norm F u` for `u ≠ 0` in `[Algebra.IsQuadraticExtension F E]`. -/
theorem norm_ne_zero_of_ne_zero_cm (hσ : σ ≠ 1) {u : E} (hu : u ≠ 0) :
    Algebra.norm F u ≠ 0 := fun h0 ↦ by
  have hm := Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ u
  rw [h0, map_zero] at hm
  rcases mul_eq_zero.mp hm.symm with h | h
  · exact hu h
  · exact hu (σ.injective (by rw [h, map_zero]))

/-- **CM Conjugation Intertwining**: in any CM quadratic extension `E / F`, `σ` acts as complex
conjugation under every complex embedding `φ : E →+* ℂ`. -/
theorem cm_complexEmbedding_conj [NumberField F] [IsTotallyReal F] [NumberField E]
    [IsTotallyComplex E] (hσ : σ ≠ 1) (φ : E →+* ℂ) (x : E) : φ (σ x) = star (φ x) := by
  have : IsCMField E := IsCMField.ofCMExtension F E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
  let τ : E ≃ₐ[F] E := { IsCMField.complexConj E with
      commutes' := fun y ↦ by
        rw [← CMExtension.equivMaximalRealSubfield_apply F E y]
        exact IsCMField.complexConj_apply_eq_self E (CMExtension.equivMaximalRealSubfield F E y) }
  have hτ_ne : τ ≠ 1 := fun h1 ↦
    IsCMField.complexConj_ne_one E (AlgEquiv.ext fun z ↦ DFunLike.congr_fun h1 z)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank F E, Algebra.IsQuadraticExtension.finrank_eq_two F E]
  obtain ⟨_, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).mp hcard
  rw [(huniq σ hσ).trans (huniq τ hτ_ne).symm]
  change φ (IsCMField.complexConj E x) = star (φ x)
  rw [IsCMField.complexEmbedding_complexConj, RCLike.star_def]
end QuadFieldIdentities

/-- A nondegenerate Hermitian space `(V, H)` over an extension `E / F` with `σ : E ≃ₐ[F] E`. -/
@[ext] structure CMHermitianSpace (F : Type*) [Field F] (E : Type*) [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (V : Type*) [AddCommGroup V] [Module E V] where
  /-- The Hermitian sesquilinear form on `V`. -/
  form : V →ₗ[E] V →ₛₗ[(σ : E →+* E)] E
  /-- Hermitian symmetry: `form y x = σ (form x y)`. -/
  symm : ∀ x y : V, form y x = σ (form x y)
  /-- Left nondegeneracy of the Hermitian form. -/
  nondegenerate : ∀ x : V, (∀ y : V, form x y = 0) → x = 0

namespace CMHermitianSpace
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
variable {V : Type*} [AddCommGroup V] [Module E V]

/-- Left `E`-linearity of `CMHermitianSpace.form`. -/
theorem form_smul_left (H : CMHermitianSpace F E σ V) (a : E) (x y : V) :
    H.form (a • x) y = a * H.form x y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Right `σ`-semilinearity of `CMHermitianSpace.form`. -/
theorem form_smul_right (H : CMHermitianSpace F E σ V) (a : E) (x y : V) :
    H.form x (a • y) = σ a * H.form x y := (map_smulₛₗ _ a y).trans (smul_eq_mul _ _)

theorem form_zero_left (H : CMHermitianSpace F E σ V) (y : V) : H.form 0 y = 0 := by
  rw [map_zero, LinearMap.zero_apply]

@[simp] theorem form_zero_right (H : CMHermitianSpace F E σ V) (x : V) : H.form x 0 = 0 :=
  map_zero (H.form x)

/-- Diagonal values `H.form x x` are fixed by `σ`. -/
theorem conj_form_self (H : CMHermitianSpace F E σ V) (x : V) : σ (H.form x x) = H.form x x :=
  (H.symm x x).symm

/-- Induced symmetric `F`-bilinear trace form `Tr_{E/F}(H.form x y)`. -/
@[expose] noncomputable def symmFForm [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) : LinearMap.BilinForm F V :=
  LinearMap.mk₂ F (fun x y ↦ Algebra.trace F E (H.form x y))
    (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply, map_add])
    (fun c x y ↦ by rw [← algebraMap_smul E c x, H.form_smul_left, ← Algebra.smul_def,
      LinearMap.map_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [map_add, map_add])
    (fun c x y ↦ by rw [← algebraMap_smul E c y, H.form_smul_right, σ.commutes,
      ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul])

@[simp] theorem symmFForm_apply [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (x y : V) :
    H.symmFForm x y = Algebra.trace F E (H.form x y) := rfl

/-- Induced `F`-quadratic form `Q_H(x) = (1 / 2) Tr_{E/F}(H.form x x)` in characteristic zero. -/
@[expose] noncomputable def quadFForm [CharZero F] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) : QuadraticForm F V :=
  have : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  LinearMap.BilinMap.toQuadraticMapLinearMap F F V ((1 / 2 : F) • H.symmFForm)

@[simp] theorem quadFForm_apply [CharZero F] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (x : V) :
    H.quadFForm x = (1 / 2 : F) * Algebra.trace F E (H.form x x) := rfl

/-- `algebraMap F E (H.quadFForm x) = H.form x x` when `[Algebra.IsQuadraticExtension F E]`. -/
theorem algebraMap_quadFForm [CharZero F] [Algebra.IsQuadraticExtension F E]
    [Module F V] [IsScalarTower F E V] (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1) (x : V) :
    algebraMap F E (H.quadFForm x) = H.form x x := by
  rw [show H.quadFForm x = toBaseOfFixed hσ (H.conj_form_self x) by
    rw [quadFForm_apply, toBaseOfFixed]
    ring, algebraMap_toBaseOfFixed]

/-- `H` is **positive definite at** `φ : E →+* ℂ` if `0 < (φ (H.form x x)).re` for all `x ≠ 0`. -/
@[expose] def IsPosDefAt (H : CMHermitianSpace F E σ V) (φ : E →+* ℂ) : Prop :=
  ∀ x : V, x ≠ 0 → 0 < (φ (H.form x x)).re

/-- `H` is **totally positive definite** if `F` admits a real embedding and `H` is positive
definite at every lift `φ : E →+* ℂ` of every real embedding `ι : F →+* ℝ`. -/
@[expose] def IsTotallyPosDef (H : CMHermitianSpace F E σ V) : Prop :=
  Nonempty (F →+* ℝ) ∧ ∀ (ι : F →+* ℝ) (φ : E →+* ℂ),
    φ.comp (algebraMap F E) = Complex.ofRealHom.comp ι → H.IsPosDefAt φ

/-- Over a totally real number field `F`, `H.IsTotallyPosDef ↔ ∀ φ : E →+* ℂ, H.IsPosDefAt φ`. -/
theorem isTotallyPosDef_iff_forall_complexEmbedding [NumberField F] [IsTotallyReal F]
    (H : CMHermitianSpace F E σ V) :
    H.IsTotallyPosDef ↔ ∀ φ : E →+* ℂ, H.IsPosDefAt φ := by
  refine ⟨fun h φ ↦ ?_, fun hall ↦
    ⟨IsTotallyReal.nonempty_ringHom_real, fun _ φ _ ↦ hall φ⟩⟩
  let φ₀ : F →+* ℂ := φ.comp (algebraMap F E)
  have hreal : ComplexEmbedding.IsReal φ₀ := IsTotallyReal.complexEmbedding_isReal φ₀
  have hw : (InfinitePlace.mk φ₀).IsReal := InfinitePlace.isReal_mk_iff.mpr hreal
  refine h.2 (InfinitePlace.embedding_of_isReal hw) φ (RingHom.ext fun y ↦ ?_)
  change φ₀ y = (InfinitePlace.embedding_of_isReal hw y : ℂ)
  rw [InfinitePlace.embedding_of_isReal_apply hw, InfinitePlace.embedding_mk_eq_of_isReal hreal]

/-- In a CM quadratic extension `E / F` (`σ ≠ 1`), `(φ (H.form x x)).im = 0`. -/
theorem im_complexEmbedding_form_self [NumberField F] [IsTotallyReal F] [NumberField E]
    [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E]
    (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1) (φ : E →+* ℂ) (x : V) :
    (φ (H.form x x)).im = 0 := by
  have hconj := cm_complexEmbedding_conj hσ φ (H.form x x)
  rw [H.conj_form_self] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

/-- Equivalence of `H.IsTotallyPosDef` with total positivity of `H.quadFForm x` for `x ≠ 0`. -/
theorem isTotallyPosDef_iff_isTotallyPositive_quadFForm [NumberField F] [IsTotallyReal F]
    [NumberField E] [Algebra.IsQuadraticExtension F E]
    [Module F V] [IsScalarTower F E V] (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1) :
    H.IsTotallyPosDef ↔ ∀ x : V, x ≠ 0 → IsTotallyPositive (H.quadFForm x) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  rw [IsTotallyPosDef]
  refine ⟨fun h x hx ↦ isTotallyPositive_iff_forall_ringHom_real.mpr fun ι ↦ ?_,
    fun htot ↦ ⟨IsTotallyReal.nonempty_ringHom_real, fun ι φ hcomp x hx ↦ ?_⟩⟩
  · let φ : E →+* ℂ := ComplexEmbedding.lift E (Complex.ofRealHom.comp ι)
    have hcomp : φ.comp (algebraMap F E) = Complex.ofRealHom.comp ι := RingHom.ext fun y ↦ by
      simp [φ]
    have hpos := h.2 ι φ hcomp x hx
    have hval := RingHom.congr_fun hcomp (H.quadFForm x)
    change φ (algebraMap F E (H.quadFForm x)) = (ι (H.quadFForm x) : ℂ) at hval
    rwa [← H.algebraMap_quadFForm hσ x, hval, Complex.ofReal_re] at hpos
  · have hval := RingHom.congr_fun hcomp (H.quadFForm x)
    change φ (algebraMap F E (H.quadFForm x)) = (ι (H.quadFForm x) : ℂ) at hval
    rw [← H.algebraMap_quadFForm hσ x, hval, Complex.ofReal_re]
    exact (htot x hx).pos_of_ringHom_real ι

/-- **Cauchy–Schwarz Inequality at a Definite Complex Place**. -/
theorem cauchy_schwarz_at [NumberField F] [IsTotallyReal F] [NumberField E] [IsTotallyComplex E]
    [Algebra.IsQuadraticExtension F E] (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1)
    {φ : E →+* ℂ} (hpos : H.IsPosDefAt φ) (v w : V) :
    ‖φ (H.form v w)‖ ^ 2 ≤ (φ (H.form v v)).re * (φ (H.form w w)).re := by
  have hnonneg : ∀ z : V, 0 ≤ (φ (H.form z z)).re := fun z ↦ by
    by_cases hz : z = 0
    · rw [hz, H.form_zero_left, map_zero, Complex.zero_re]
    · exact (hpos z hz).le
  by_cases hw : w = 0
  · rw [hw, H.form_zero_right, map_zero, norm_zero, zero_pow two_ne_zero, H.form_zero_left,
      map_zero, Complex.zero_re, mul_zero]
  · let a : E := H.form w w
    let b : E := H.form v w
    let z : V := a • v - b • w
    have hσa : σ a = a := H.conj_form_self w
    have hzz : H.form z z = a * (a * H.form v v - b * σ b) := by
      simp only [z, map_sub, LinearMap.sub_apply, H.form_smul_left, H.form_smul_right, hσa,
        H.symm v w, show H.form v w = b from rfl, show H.form w w = a from rfl]
      ring
    have hreal_self : ∀ u : V, φ (H.form u u) = ((φ (H.form u u)).re : ℂ) := fun u ↦ by
      conv_lhs => rw [← Complex.re_add_im (φ (H.form u u))]
      rw [H.im_complexEmbedding_form_self hσ φ u]
      simp
    have hb_norm : φ (b * σ b) = ((‖φ b‖ : ℂ) ^ 2) := by
      rw [map_mul, cm_complexEmbedding_conj hσ φ b, RCLike.star_def, Complex.mul_conj']
    have hre : (φ (H.form z z)).re = (φ a).re * ((φ a).re * (φ (H.form v v)).re - ‖φ b‖ ^ 2) := by
      rw [hzz, map_mul, map_sub, map_mul, hreal_self w, hreal_self v, hb_norm, ← Complex.ofReal_pow]
      norm_cast
    linarith [nonneg_of_mul_nonneg_right (hre ▸ hnonneg z) (hpos w hw)]
end CMHermitianSpace

section GramMatrix
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
variable {V : Type*} [AddCommGroup V] [Module E V] {ι : Type*}

/-- Gram matrix `(H.form (b i) (b j))` of a `CMHermitianSpace` in an `E`-basis `b`. -/
@[expose] noncomputable def cmGramMatrix (H : CMHermitianSpace F E σ V) (b : Module.Basis ι E V) :
    Matrix ι ι E := Matrix.of fun i j ↦ H.form (b i) (b j)

@[simp] theorem cmGramMatrix_apply (H : CMHermitianSpace F E σ V) (b : Module.Basis ι E V)
    (i j : ι) : cmGramMatrix H b i j = H.form (b i) (b j) := rfl

/-- `(cmGramMatrix H b).det` is fixed by `σ`. -/
theorem conj_det_cmGramMatrix [Fintype ι] [DecidableEq ι]
    (H : CMHermitianSpace F E σ V) (b : Module.Basis ι E V) :
    σ (cmGramMatrix H b).det = (cmGramMatrix H b).det := by
  have hmap : σ.toRingHom.mapMatrix (cmGramMatrix H b) = (cmGramMatrix H b)ᵀ :=
    Matrix.ext fun i j ↦ (H.symm (b i) (b j)).symm
  rw [show σ (cmGramMatrix H b).det = σ.toRingHom (cmGramMatrix H b).det from rfl,
    RingHom.map_det, hmap, Matrix.det_transpose]

/-- Nonvanishing of `(cmGramMatrix H b).det`. -/
theorem det_cmGramMatrix_ne_zero [Fintype ι] [DecidableEq ι]
    (H : CMHermitianSpace F E σ V) (b : Module.Basis ι E V) :
    (cmGramMatrix H b).det ≠ 0 := fun hdet ↦ by
  obtain ⟨v, hv0, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := (cmGramMatrix H b)ᵀ)).mpr
    ((Matrix.det_transpose _).trans hdet)
  let x : V := ∑ j, v j • b j
  have hx0 : x = 0 := H.nondegenerate x fun y ↦ by
    rw [← b.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hxi : H.form x (b i) = 0 := by
      simp only [x, map_sum, LinearMap.sum_apply, H.form_smul_left]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cmGramMatrix_apply, mul_comm] using
        congrFun hMv i
    rw [H.form_smul_right, hxi, mul_zero]
  exact hv0 (funext fun j ↦ by
    simpa [x, Finsupp.single_apply] using congrArg (fun u ↦ b.repr u j) hx0)

/-- Gram determinant of `H` in a finite `E`-basis `b`, descended to a unit in `Fˣ`. -/
@[expose] noncomputable def cmGramDet [CharZero F] [Algebra.IsQuadraticExtension F E]
    [Fintype ι] [DecidableEq ι] (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1)
    (b : Module.Basis ι E V) : Fˣ :=
  Units.mk0 (toBaseOfFixed hσ (conj_det_cmGramMatrix H b)) fun h0 ↦ det_cmGramMatrix_ne_zero H b
    (by rw [← algebraMap_toBaseOfFixed hσ (conj_det_cmGramMatrix H b), h0, map_zero])

/-- `algebraMap F E (cmGramDet H hσ b) = (cmGramMatrix H b).det`. -/
theorem algebraMap_cmGramDet [CharZero F] [Algebra.IsQuadraticExtension F E]
    [Fintype ι] [DecidableEq ι] (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1)
    (b : Module.Basis ι E V) : algebraMap F E (cmGramDet H hσ b : F) = (cmGramMatrix H b).det :=
  algebraMap_toBaseOfFixed hσ (conj_det_cmGramMatrix H b)

/-- Under a change of `E`-basis, `cmGramDet` changes by a nonzero relative norm `N_{E/F}(u)`. -/
theorem cmGramDet_change_basis [CharZero F] [Algebra.IsQuadraticExtension F E]
    [Fintype ι] [DecidableEq ι] (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1)
    (b b' : Module.Basis ι E V) :
    ∃ u : E, u ≠ 0 ∧ (cmGramDet H hσ b' : F) = Algebra.norm F u * (cmGramDet H hσ b : F) := by
  let P : Matrix ι ι E := (b.toMatrix b')ᵀ
  have hP : cmGramMatrix H b' = P * cmGramMatrix H b * (σ.toRingHom.mapMatrix P)ᵀ := by
    ext i j
    simp only [cmGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, P, Module.Basis.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (b' i), ← b.sum_repr (b' j)]
    rw [map_sum H.form, LinearMap.sum_apply]
    calc ∑ k, H.form (b.repr (b' i) k • b k) (∑ l, b.repr (b' j) l • b l)
        = ∑ k, ∑ l, b.repr (b' i) k * (σ (b.repr (b' j) l) * H.form (b k) (b l)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [H.form_smul_left, map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [H.form_smul_right]
      _ = ∑ l, (∑ k, b.repr (b' i) k * H.form (b k) (b l)) * σ (b.repr (b' j) l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ (Finset.sum_congr rfl fun k _ ↦ ?_).trans
            (Finset.sum_mul _ _ _).symm
          ring
  have hdet_map : (σ.toRingHom.mapMatrix P)ᵀ.det = σ P.det :=
    (Matrix.det_transpose _).trans (RingHom.map_det σ.toRingHom P).symm
  have hdet_eq : (cmGramMatrix H b').det = P.det * σ P.det * (cmGramMatrix H b).det := by
    rw [hP, Matrix.det_mul, Matrix.det_mul, hdet_map]
    ring
  refine ⟨P.det, fun h0 ↦ det_cmGramMatrix_ne_zero H b' (by rw [hdet_eq, h0, zero_mul, zero_mul]),
    (algebraMap F E).injective ?_⟩
  rw [map_mul, algebraMap_cmGramDet, algebraMap_cmGramDet,
    Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ, hdet_eq]
end GramMatrix
end CMHermitianFoundations

/-! ### 2. Full `(𝓞 E)`-Lattices, Self-Duality, Adic Genera, and `cmHermitianGenusMass` -/

section CMLatticesAndGenus
/-- A full `𝓞 E`-lattice in `V` is a finitely generated `𝓞 E`-submodule spanning `V` over `E`. -/
@[expose] def IsFullOELattice {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] (L : Submodule (𝓞 E) V) : Prop :=
  Submodule.span E (L : Set V) = ⊤ ∧ Module.Finite (𝓞 E) L

section FixedSpace
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
variable {V : Type*} [AddCommGroup V] [Module E V]

/-- Hermitian dual lattice `L^∨ = {x ∈ V | ∀ y ∈ L, H.form x y ∈ 𝓞 E}`. -/
@[expose] def cmHermitianDual [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) : Submodule (𝓞 E) V where
  carrier := {x : V | ∀ y ∈ L, H.form x y ∈ Set.range (algebraMap (𝓞 E) E)}
  zero_mem' _ _ := ⟨0, by rw [map_zero, H.form_zero_left]⟩
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by
    obtain ⟨a₁, ha₁⟩ := hx₁ y hy
    obtain ⟨a₂, ha₂⟩ := hx₂ y hy
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add, LinearMap.add_apply]⟩
  smul_mem' c {x} hx y hy := by
    obtain ⟨a, ha⟩ := hx y hy
    exact ⟨c * a, by rw [map_mul, ha, ← algebraMap_smul E c x, H.form_smul_left]⟩

theorem mem_cmHermitianDual_iff [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {L : Submodule (𝓞 E) V} {x : V} :
    x ∈ cmHermitianDual H L ↔ ∀ y ∈ L, H.form x y ∈ Set.range (algebraMap (𝓞 E) E) := Iff.rfl

/-- An `𝓞 E`-submodule `L ⊆ V` is **self-dual** for `H` if `cmHermitianDual H L = L`. -/
@[expose] def IsSelfDualOELattice [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) : Prop := cmHermitianDual H L = L

/-- Defining formula for `PaperLib.UnitaryShimura.IsSelfDualOELattice`. -/
theorem isSelfDualOELattice_def [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    IsSelfDualOELattice H L = (cmHermitianDual H L = L) := rfl

/-- Unitary automorphism group `Aut(H, L)` of an `𝓞 E`-lattice `L ⊆ V`. -/
@[expose] def CMLatticeAut [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) : Subgroup (V ≃ₗ[E] V) where
  carrier := {f : V ≃ₗ[E] V | (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧
    ∀ v : V, f v ∈ L ↔ v ∈ L}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨fun x y ↦ (hf.1 (g x) (g y)).trans (hg.1 x y), fun v ↦ (hf.2 (g v)).trans (hg.2 v)⟩
  inv_mem' {f} hf := ⟨fun x y ↦ by
        change H.form (f.symm x) (f.symm y) = H.form x y
        rw [← hf.1 (f.symm x) (f.symm y), f.apply_symm_apply, f.apply_symm_apply], fun v ↦ by
        change f.symm v ∈ L ↔ v ∈ L
        have hv := hf.2 (f.symm v)
        rw [f.apply_symm_apply] at hv
        exact hv.symm⟩

theorem mem_cmLatticeAut_iff [Module (𝓞 E) V]
    {H : CMHermitianSpace F E σ V} {L : Submodule (𝓞 E) V} {f : V ≃ₗ[E] V} :
    f ∈ CMLatticeAut H L ↔
      (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧ ∀ v : V, f v ∈ L ↔ v ∈ L := Iff.rfl

/-- Two `𝓞 E`-lattices `L₁, L₂ ⊆ V` are **globally isometric** in `(V, H)`. -/
@[expose] def IsCMLatticeIsometric [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L₁ L₂ : Submodule (𝓞 E) V) : Prop :=
  ∃ f : V ≃ₗ[E] V, (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧ ∀ v : V, f v ∈ L₂ ↔ v ∈ L₁

theorem IsCMLatticeIsometric.refl [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) : IsCMLatticeIsometric H L L :=
  ⟨LinearEquiv.refl E V, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩

theorem IsCMLatticeIsometric.symm [Module (𝓞 E) V] {H : CMHermitianSpace F E σ V}
    {L₁ L₂ : Submodule (𝓞 E) V} (h : IsCMLatticeIsometric H L₁ L₂) :
    IsCMLatticeIsometric H L₂ L₁ := by
  obtain ⟨f, hform, hlat⟩ := h
  refine ⟨f.symm, fun x y ↦ ?_, fun v ↦ ?_⟩
  · rw [← hform (f.symm x) (f.symm y), f.apply_symm_apply, f.apply_symm_apply]
  · have hv := hlat (f.symm v)
    rw [f.apply_symm_apply] at hv
    exact hv.symm

theorem IsCMLatticeIsometric.trans [Module (𝓞 E) V] {H : CMHermitianSpace F E σ V}
    {L₁ L₂ L₃ : Submodule (𝓞 E) V} (h₁₂ : IsCMLatticeIsometric H L₁ L₂)
    (h₂₃ : IsCMLatticeIsometric H L₂ L₃) : IsCMLatticeIsometric H L₁ L₃ := by
  obtain ⟨f, hf_form, hf_lat⟩ := h₁₂
  obtain ⟨g, hg_form, hg_lat⟩ := h₂₃
  exact ⟨f.trans g, fun x y ↦ (hg_form (f x) (f y)).trans (hf_form x y),
    fun v ↦ (hg_lat (f v)).trans (hf_lat v)⟩

/-- Globally isometric `𝓞 E`-lattices have isomorphic unitary automorphism groups. -/
@[expose] noncomputable def IsCMLatticeIsometric.cmLatticeAutMulEquiv [Module (𝓞 E) V]
    {H : CMHermitianSpace F E σ V} {L₁ L₂ : Submodule (𝓞 E) V}
    (h : IsCMLatticeIsometric H L₁ L₂) : CMLatticeAut H L₁ ≃* CMLatticeAut H L₂ := by
  let f := h.choose
  have hf_form := h.choose_spec.1
  have hf_lat := h.choose_spec.2
  have hconj : ∀ {M₁ M₂ : Submodule (𝓞 E) V} (e : V ≃ₗ[E] V),
      (∀ x y : V, H.form (e x) (e y) = H.form x y) → (∀ v : V, e v ∈ M₂ ↔ v ∈ M₁) →
      ∀ g : CMLatticeAut H M₁, e * g.1 * e⁻¹ ∈ CMLatticeAut H M₂ :=
    fun e he_f he_l g ↦ ⟨fun x y ↦ by
      change H.form (e (g.1 (e.symm x))) (e (g.1 (e.symm y))) = H.form x y
      rw [he_f, g.2.1, ← he_f (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply],
      fun v ↦ by
      change e (g.1 (e.symm v)) ∈ _ ↔ v ∈ _
      have hv := he_l (e.symm v)
      rw [e.apply_symm_apply] at hv
      exact (he_l _).trans ((g.2.2 _).trans hv.symm)⟩
  have hf_sym_f : ∀ x y : V, H.form (f.symm x) (f.symm y) = H.form x y := fun x y ↦ by
    rw [← hf_form (f.symm x) (f.symm y), f.apply_symm_apply, f.apply_symm_apply]
  have hf_sym_l : ∀ v : V, f.symm v ∈ L₁ ↔ v ∈ L₂ := fun v ↦ by
    have hv := hf_lat (f.symm v)
    rw [f.apply_symm_apply] at hv
    exact hv.symm
  exact { toFun := fun g ↦ ⟨f * g.1 * f⁻¹, hconj f hf_form hf_lat g⟩
          invFun := fun g ↦ ⟨f⁻¹ * g.1 * f, hconj f.symm hf_sym_f hf_sym_l g⟩
          left_inv := fun g ↦ Subtype.ext <| LinearEquiv.ext fun v ↦
            show f.symm (f (g.1 (f.symm (f v)))) = g.1 v by simp
          right_inv := fun g ↦ Subtype.ext <| LinearEquiv.ext fun v ↦
            show f (f.symm (g.1 (f (f.symm v)))) = g.1 v by simp
          map_mul' := fun g₁ g₂ ↦ Subtype.ext <| LinearEquiv.ext fun v ↦
            show f (g₁.1 (g₂.1 (f.symm v))) = f (g₁.1 (f.symm (f (g₂.1 (f.symm v))))) by
              rw [f.symm_apply_apply] }

theorem IsCMLatticeIsometric.natCard_cmLatticeAut_eq [Module (𝓞 E) V]
    {H : CMHermitianSpace F E σ V} {L₁ L₂ : Submodule (𝓞 E) V}
    (h : IsCMLatticeIsometric H L₁ L₂) :
    Nat.card (CMLatticeAut H L₁) = Nat.card (CMLatticeAut H L₂) :=
  Nat.card_congr h.cmLatticeAutMulEquiv.toEquiv
end FixedSpace

/-- The `𝓞_{F_𝔭}`-lattice spanned by `1 ⊗ L` inside `F_𝔭 ⊗[F] V` at `𝔭`. -/
@[expose] noncomputable def adicBaseLattice (F : Type*) [Field F] [NumberField F]
    {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module F V] [Module (𝓞 E) V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) V) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) :=
  Submodule.span (𝔭.adicCompletionIntegers F)
    ((fun v : V ↦ (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) '' (L : Set V))

section GenusCarrier
variable {F E : Type*} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
variable {V : Type*} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  [Module (𝓞 E) V]

/-- Two `𝓞 E`-lattices `L₁, L₂ ⊆ V` lie in the **same CM Hermitian genus** if at every finite
place `𝔭 : HeightOneSpectrum (𝓞 F)` an `E`-equivariant `F_𝔭`-linear isometry of
`H.quadFForm.baseChange` carries `adicBaseLattice F 𝔭 L₁` onto `adicBaseLattice F 𝔭 L₂`. -/
@[expose]
def InSameCMHermitianGenus (H : CMHermitianSpace F E σ V) (L₁ L₂ : Submodule (𝓞 E) V) : Prop :=
  ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
    ∃ f𝔭 : (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V),
      (∀ a : E, f𝔭.toLinearMap ∘ₗ
          ((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F) =
        ((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F) ∘ₗ
          f𝔭.toLinearMap) ∧
      (∀ z : 𝔭.adicCompletion F ⊗[F] V, H.quadFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z) =
        H.quadFForm.baseChange (𝔭.adicCompletion F) z) ∧
      ∀ z : 𝔭.adicCompletion F ⊗[F] V, f𝔭 z ∈ adicBaseLattice F 𝔭 L₂ ↔ z ∈ adicBaseLattice F 𝔭 L₁

theorem InSameCMHermitianGenus.refl (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    InSameCMHermitianGenus H L L :=
  fun _ ↦ ⟨LinearEquiv.refl _ _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩

theorem InSameCMHermitianGenus.symm {H : CMHermitianSpace F E σ V} {L₁ L₂ : Submodule (𝓞 E) V}
    (h : InSameCMHermitianGenus H L₁ L₂) : InSameCMHermitianGenus H L₂ L₁ := fun 𝔭 ↦ by
  obtain ⟨f𝔭, hcomm, hquad, hlat⟩ := h 𝔭
  refine ⟨f𝔭.symm, fun a ↦ LinearMap.ext fun z ↦ f𝔭.injective ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hz := LinearMap.congr_fun (hcomm a) (f𝔭.symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, f𝔭.apply_symm_apply] at hz ⊢
    exact hz.symm
  · rw [← hquad (f𝔭.symm z), f𝔭.apply_symm_apply]
  · have hz := hlat (f𝔭.symm z)
    rw [f𝔭.apply_symm_apply] at hz
    exact hz.symm

theorem InSameCMHermitianGenus.trans {H : CMHermitianSpace F E σ V}
    {L₁ L₂ L₃ : Submodule (𝓞 E) V} (h₁₂ : InSameCMHermitianGenus H L₁ L₂)
    (h₂₃ : InSameCMHermitianGenus H L₂ L₃) : InSameCMHermitianGenus H L₁ L₃ := fun 𝔭 ↦ by
  obtain ⟨f, hf_comm, hf_quad, hf_lat⟩ := h₁₂ 𝔭
  obtain ⟨g, hg_comm, hg_quad, hg_lat⟩ := h₂₃ 𝔭
  refine ⟨f.trans g, fun a ↦ LinearMap.ext fun z ↦ ?_,
    fun z ↦ (hg_quad (f z)).trans (hf_quad z), fun z ↦ (hg_lat (f z)).trans (hf_lat z)⟩
  have hg := LinearMap.congr_fun (hg_comm a) (f z)
  have hf := LinearMap.congr_fun (hf_comm a) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hg hf ⊢
  exact (congrArg g hf).trans hg

/-- Global lattice isometry implies local `𝔭`-adic genus equivalence at all finite places of `F`. -/
theorem IsCMLatticeIsometric.inSameCMHermitianGenus {H : CMHermitianSpace F E σ V}
    {L₁ L₂ : Submodule (𝓞 E) V} (h : IsCMLatticeIsometric H L₁ L₂) :
    InSameCMHermitianGenus H L₁ L₂ := fun 𝔭 ↦ by
  obtain ⟨f, hf_form, hf_lat⟩ := h
  let fF : V ≃ₗ[F] V := f.restrictScalars F
  let f𝔭 := fF.baseChange F (𝔭.adicCompletion F) V V
  have hcomp_quad : (H.quadFForm.baseChange (𝔭.adicCompletion F)).comp f𝔭.toLinearMap =
      H.quadFForm.baseChange (𝔭.adicCompletion F) := _root_.baseChange_ext fun v ↦ by
    change H.quadFForm.baseChange (𝔭.adicCompletion F) (f𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) =
      H.quadFForm.baseChange (𝔭.adicCompletion F) ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)
    simp [f𝔭, fF, LinearEquiv.baseChange, CMHermitianSpace.quadFForm_apply, hf_form v v]
  have hmap_le : ∀ (g : V ≃ₗ[E] V) (M₁ M₂ : Submodule (𝓞 E) V), (∀ v : V, v ∈ M₁ → g v ∈ M₂) →
      ∀ z ∈ adicBaseLattice F 𝔭 M₁,
        ((g.restrictScalars F).baseChange F (𝔭.adicCompletion F) V V) z ∈
          adicBaseLattice F 𝔭 M₂ := fun g M₁ M₂ hg z hz ↦
    (Submodule.span_le.mpr
      (fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ Submodule.subset_span ⟨g v, hg v hv, rfl⟩) :
      adicBaseLattice F 𝔭 M₁ ≤ (adicBaseLattice F 𝔭 M₂).comap
        ((((g.restrictScalars F).baseChange F (𝔭.adicCompletion F) V V).restrictScalars
          (𝔭.adicCompletionIntegers F)).toLinearMap)) hz
  refine ⟨f𝔭, fun a ↦ LinearMap.restrictScalars_injective F (TensorProduct.ext' fun r v ↦ ?_),
    fun z ↦ QuadraticMap.congr_fun hcomp_quad z,
    fun z ↦ ⟨fun hfz ↦ ?_, hmap_le f L₁ L₂ (fun v hv ↦ (hf_lat v).mpr hv) z⟩⟩
  · change f𝔭 (((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)
        (r ⊗ₜ[F] v)) = ((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)
        (f𝔭 (r ⊗ₜ[F] v))
    simp [f𝔭, fF, LinearEquiv.baseChange]
  · have hsym := hmap_le f.symm L₂ L₁ (fun v hv ↦ by
      have hfv := hf_lat (f.symm v)
      rw [f.apply_symm_apply] at hfv
      exact hfv.mp hv) (f𝔭 z) hfz
    rwa [show ((f.symm.restrictScalars F).baseChange F (𝔭.adicCompletion F) V V) (f𝔭 z) = z from
      f𝔭.symm_apply_apply z] at hsym

/-- Subtype of `𝓞 E`-lattices in `V` belonging to the CM Hermitian genus of `L`. -/
abbrev CMHermitianGenus (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) : Type _ :=
  {L' : Submodule (𝓞 E) V // InSameCMHermitianGenus H L L'}

/-- Global-isometry setoid on `CMHermitianGenus H L`. -/
abbrev cmHermitianGenusSetoid (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    Setoid (CMHermitianGenus H L) where
  r L₁ L₂ := IsCMLatticeIsometric H L₁.1 L₂.1
  iseqv := ⟨fun x ↦ IsCMLatticeIsometric.refl H x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Global isometry classes `[L'] ∈ gen(L)` inside the CM Hermitian genus of `L`. -/
abbrev CMHermitianGenusClass (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) : Type _ :=
  Quotient (cmHermitianGenusSetoid H L)

private def cmBaseGenusClass (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    CMHermitianGenusClass H L :=
  Quotient.mk (cmHermitianGenusSetoid H L) ⟨L, InSameCMHermitianGenus.refl H L⟩

instance instNonemptyCMHermitianGenusClass (H : CMHermitianSpace F E σ V)
    (L : Submodule (𝓞 E) V) : Nonempty (CMHermitianGenusClass H L) := ⟨cmBaseGenusClass H L⟩

/-- Unitary automorphism group cardinality `|Aut(H, L')|` on genus classes `[L'] ∈ gen(L)`. -/
@[expose]
noncomputable def cmGenusClassAutCard (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    CMHermitianGenusClass H L → ℕ :=
  Quotient.lift (fun L' : CMHermitianGenus H L ↦ Nat.card (CMLatticeAut H L'.1))
    (fun _ _ h ↦ IsCMLatticeIsometric.natCard_cmLatticeAut_eq h)

@[simp] theorem cmGenusClassAutCard_mk (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V)
    (L' : CMHermitianGenus H L) :
    cmGenusClassAutCard H L (Quotient.mk (cmHermitianGenusSetoid H L) L') =
      Nat.card (CMLatticeAut H L'.1) := rfl

/-- The **CM Hermitian genus mass**
$\mathrm{Mass}(L) = \sum_{[L'] \in \mathrm{gen}(L)} |\mathrm{Aut}(H, L')|^{-1} \in \mathbb{Q}$. -/
@[expose]
noncomputable def cmHermitianGenusMass (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) :
    ℚ := ∑ᶠ c : CMHermitianGenusClass H L, (cmGenusClassAutCard H L c : ℚ)⁻¹

/-- Finite-sum evaluation of `cmHermitianGenusMass` when `CMHermitianGenusClass H L` is finite. -/
theorem cmHermitianGenusMass_eq_sum_of_fintype (H : CMHermitianSpace F E σ V)
    (L : Submodule (𝓞 E) V) [Fintype (CMHermitianGenusClass H L)] :
    cmHermitianGenusMass H L = ∑ c : CMHermitianGenusClass H L, (cmGenusClassAutCard H L c : ℚ)⁻¹ :=
  finsum_eq_sum_of_fintype _

/-- **Single-class CM genus mass reduction**. -/
theorem cmHermitianGenusMass_eq_inv_of_forall_isometric (H : CMHermitianSpace F E σ V)
    (L : Submodule (𝓞 E) V) (hsingle : ∀ L' : Submodule (𝓞 E) V,
      InSameCMHermitianGenus H L L' → IsCMLatticeIsometric H L L') :
    cmHermitianGenusMass H L = (Nat.card (CMLatticeAut H L) : ℚ)⁻¹ := by
  have hall : ∀ c : CMHermitianGenusClass H L, c = cmBaseGenusClass H L := fun c ↦ by
    obtain ⟨L', rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound (hsingle L'.1 L'.2).symm
  have : Subsingleton (CMHermitianGenusClass H L) := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  let _ : Fintype (CMHermitianGenusClass H L) := Fintype.ofSubsingleton (cmBaseGenusClass H L)
  have huniv : (Finset.univ : Finset (CMHermitianGenusClass H L)) = {cmBaseGenusClass H L} :=
    Finset.ext fun c ↦ by simp [hall c]
  rw [cmHermitianGenusMass_eq_sum_of_fintype, huniv, Finset.sum_singleton]
  exact congrArg (fun n : ℕ ↦ (n : ℚ)⁻¹)
    (cmGenusClassAutCard_mk H L ⟨L, InSameCMHermitianGenus.refl H L⟩)
end GenusCarrier
end CMLatticesAndGenus

/-! ### 3. Unconditional Minkowski Automorphism Finiteness and Rank-`0` / Rank-`1` CM Base Cases -/

section MinkowskiAutomorphismFiniteness
private lemma exists_nonzero_int_mul_mem_ringOfIntegers {E : Type*} [Field E] [NumberField E]
    (x : E) : ∃ d : ℤ, d ≠ 0 ∧ (d : E) * x ∈ Set.range (algebraMap (𝓞 E) E) := by
  obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) x
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, y, ?_⟩
  have h1 : algebraMap (𝓞 E) E y = x * algebraMap (𝓞 E) E s := hy_eq.symm
  rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E, eq_intCast, mul_comm]

private lemma eq_on_fullOELattice_span {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V] {L : Submodule (𝓞 E) V}
    (hspan_E : Submodule.span E (L : Set V) = ⊤) {m : ℕ} {w : Fin m → L}
    (hw_span : Submodule.span (𝓞 E) (Set.range w) = ⊤)
    (S : Submodule E V) (hw : ∀ i : Fin m, (w i).1 ∈ S) : ∀ v : V, v ∈ S := by
  have hL_le : (L : Set V) ⊆ S := fun y hy ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨y, hy⟩ : L) ∈ _)
    have hval := congrArg Subtype.val hc
    rw [Finsupp.sum, Submodule.coe_sum] at hval
    change ∑ j ∈ c.support, (c j • w j).1 = y at hval
    rw [← hval]
    refine S.sum_mem fun j _ ↦ ?_
    rw [Submodule.coe_smul, ← algebraMap_smul E (c j)]
    exact S.smul_mem _ (hw j)
  have htop : S = ⊤ := eq_top_iff.mpr (hspan_E ▸ Submodule.span_le.mpr hL_le)
  exact fun v ↦ htop ▸ Submodule.mem_top

/-- **Minkowski Short-Vector Finiteness for Totally Positive-Definite `(𝓞 E)`-Lattices**. -/
theorem finite_bounded_cmLattice_vectors {F E : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {V : Type*} [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) (B : ℝ) :
    {v : V | v ∈ L ∧ ∀ φ : E →+* ℂ, (φ (H.form v v)).re ≤ B}.Finite := by
  have hall_pos : ∀ φ : E →+* ℂ, H.IsPosDefAt φ :=
    (H.isTotallyPosDef_iff_forall_complexEmbedding).mp hpos
  have : Module.Finite (𝓞 E) L := hfull.2
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := 𝓞 E) (M := L)
  choose dPair hdPair_ne hdPair_mem using fun p : Fin m × Fin m ↦
    exists_nonzero_int_mul_mem_ringOfIntegers (H.form (w p.1).1 (w p.2).1)
  let D : ℤ := ∏ p : Fin m × Fin m, dPair p
  have hDE_ne : (D : E) ≠ 0 :=
    Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hdPair_ne p)
  have hD_pair_mem : ∀ j i : Fin m,
      (D : E) * H.form (w j).1 (w i).1 ∈ Set.range (algebraMap (𝓞 E) E) := fun j i ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dPair (Finset.mem_univ (j, i))
    obtain ⟨r, hr⟩ := hdPair_mem (j, i)
    refine ⟨(q : 𝓞 E) * r, ?_⟩
    have hD_eq : (D : E) = (dPair (j, i) : E) * (q : E) := by exact_mod_cast hq
    rw [map_mul, map_intCast, hr, hD_eq]
    ring
  let P : V → (Fin m → E) := fun v i ↦ (D : E) * H.form v (w i).1
  have hP_inj : Function.Injective P := fun v₁ v₂ hv ↦ by
    let Ksub : Submodule E V :=
      { carrier := {y : V | H.form (v₁ - v₂) y = 0}, zero_mem' := H.form_zero_right _
        add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          change H.form (v₁ - v₂) (y₁ + y₂) = 0
          rw [map_add, hy₁, hy₂, add_zero]
        smul_mem' := fun c {y} hy ↦ by
          change H.form (v₁ - v₂) (c • y) = 0
          rw [H.form_smul_right, hy, mul_zero] }
    refine sub_eq_zero.mp (H.nondegenerate (v₁ - v₂)
      (eq_on_fullOELattice_span hfull.1 hw_span Ksub fun i ↦ ?_))
    have hi : (D : E) * H.form v₁ (w i).1 = (D : E) * H.form v₂ (w i).1 := congrFun hv i
    have hsub : (D : E) * H.form (v₁ - v₂) (w i).1 = 0 := by
      rw [map_sub, LinearMap.sub_apply, mul_sub, hi, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left hDE_ne
  have hw_nonneg : ∀ (φ : E →+* ℂ) (i : Fin m), 0 ≤ (φ (H.form (w i).1 (w i).1)).re := fun φ i ↦ by
    by_cases hi : (w i).1 = 0
    · rw [hi, H.form_zero_left, map_zero, Complex.zero_re]
    · exact (hall_pos φ (w i).1 hi).le
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : E →+* ℂ ↦
    ∑ i : Fin m, (φ (H.form (w i).1 (w i).1)).re
  have hM_ge : ∀ (φ : E →+* ℂ) (i : Fin m), (φ (H.form (w i).1 (w i).1)).re ≤ M := fun φ i ↦
    (Finset.single_le_sum (fun j _ ↦ hw_nonneg φ j) (Finset.mem_univ i)).trans
      (Finset.le_sup' (fun ψ : E →+* ℂ ↦ ∑ j : Fin m, (ψ (H.form (w j).1 (w j).1)).re)
        (Finset.mem_univ φ))
  have hM_nonneg : 0 ≤ M := let φ₀ : E →+* ℂ := Classical.arbitrary (E →+* ℂ)
    (Finset.sum_nonneg fun j _ ↦ hw_nonneg φ₀ j).trans
      (Finset.le_sup' (fun ψ : E →+* ℂ ↦ ∑ j : Fin m, (ψ (H.form (w j).1 (w j).1)).re)
        (Finset.mem_univ φ₀))
  let R : ℝ := |(D : ℝ)| * Real.sqrt (max B 0 * M)
  have hpi_fin : (Set.pi Set.univ fun _ : Fin m ↦
      {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ R}).Finite :=
    Set.Finite.pi fun _ ↦ Embeddings.finite_of_norm_le E ℂ R
  refine Set.Finite.of_finite_image (f := P) (hpi_fin.subset ?_) hP_inj.injOn
  rintro _ ⟨v, ⟨hvL, hvB⟩, rfl⟩ i -
  refine ⟨?_, fun φ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨v, hvL⟩ : L) ∈ _)
    have hval := congrArg Subtype.val hc
    rw [Finsupp.sum, Submodule.coe_sum] at hval
    change ∑ j ∈ c.support, (c j • w j).1 = v at hval
    choose f hf using fun j : Fin m ↦ hD_pair_mem j i
    have hexp : P v i = algebraMap (𝓞 E) E (∑ j ∈ c.support, c j * f j) := by
      change (D : E) * H.form v (w i).1 = _
      rw [← hval, map_sum, LinearMap.sum_apply, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Submodule.coe_smul, ← algebraMap_smul E (c j), H.form_smul_left, map_mul, hf j]
      ring
    rw [hexp]
    exact (∑ j ∈ c.support, c j * f j).isIntegral_coe
  · have hsq : ‖φ (H.form v (w i).1)‖ ^ 2 ≤ max B 0 * M :=
      (H.cauchy_schwarz_at hσ (hall_pos φ) v (w i).1).trans <|
        (mul_le_mul_of_nonneg_right ((hvB φ).trans (le_max_left B 0)) (hw_nonneg φ i)).trans
          (mul_le_mul_of_nonneg_left (hM_ge φ i) (le_max_right B 0))
    have hle := (Real.le_sqrt (norm_nonneg _) (mul_nonneg (le_max_right B 0) hM_nonneg)).mpr hsq
    change ‖φ ((D : E) * H.form v (w i).1)‖ ≤ |(D : ℝ)| * Real.sqrt (max B 0 * M)
    rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- **Unconditional Minkowski Finiteness of Unitary Lattice Automorphisms**: for any totally
positive-definite `CMHermitianSpace` over `E / F` (`σ ≠ 1`) and full `𝓞 E`-lattice `L`,
`Finite (CMLatticeAut H L)`. -/
theorem finite_cmLatticeAut_of_isTotallyPosDef {F E : Type*} [Field F] [NumberField F]
    [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {V : Type*} [AddCommGroup V]
    [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V] (H : CMHermitianSpace F E σ V)
    (hpos : H.IsTotallyPosDef) (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    Finite (CMLatticeAut H L) := by
  have : Module.Finite (𝓞 E) L := hfull.2
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := 𝓞 E) (M := L)
  let Bi : Fin m → ℝ := fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun φ : E →+* ℂ ↦ (φ (H.form (w i).1 (w i).1)).re
  let Si : Fin m → Set V := fun i ↦ {v : V | v ∈ L ∧ ∀ φ : E →+* ℂ, (φ (H.form v v)).re ≤ Bi i}
  have : ∀ i : Fin m, Finite (Si i) := fun i ↦
    (finite_bounded_cmLattice_vectors hσ H hpos L hfull (Bi i)).to_subtype
  let evalAut : CMLatticeAut H L → ∀ i : Fin m, Si i := fun g i ↦
    ⟨g.1 (w i).1, (g.2.2 (w i).1).mpr (w i).2, fun φ ↦ by
      rw [g.2.1 (w i).1 (w i).1]
      exact Finset.le_sup' (fun ψ : E →+* ℂ ↦ (ψ (H.form (w i).1 (w i).1)).re)
        (Finset.mem_univ φ)⟩
  refine Finite.of_injective evalAut fun g₁ g₂ heq ↦ Subtype.ext <| LinearEquiv.ext ?_
  let Ksub : Submodule E V :=
    { carrier := {y : V | g₁.1 y = g₂.1 y}, zero_mem' := by simp
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        change g₁.1 (y₁ + y₂) = g₂.1 (y₁ + y₂)
        rw [map_add, map_add, hy₁, hy₂]
      smul_mem' := fun c {y} hy ↦ by
        change g₁.1 (c • y) = g₂.1 (c • y)
        rw [g₁.1.map_smul, g₂.1.map_smul, hy] }
  exact eq_on_fullOELattice_span hfull.1 hw_span Ksub
    (fun i ↦ congrArg Subtype.val (congrFun heq i))

/-- Standard coordinate lattice `𝓞 E ^ n` inside `Fin n → E`. -/
@[expose] def stdOELattice (E : Type*) [Field E] (n : ℕ) : Submodule (𝓞 E) (Fin n → E) where
  carrier := {v : Fin n → E | ∀ i : Fin n, v i ∈ Set.range (algebraMap (𝓞 E) E)}
  zero_mem' _ := ⟨0, map_zero _⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  smul_mem' c {x} hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨c * a, (map_mul _ c a).trans (congrArg (algebraMap (𝓞 E) E c * ·) ha)⟩

/-- Diagonal `CMHermitianSpace` on `Fin n → E` with `σ`-fixed integral-unit weights. -/
@[expose] noncomputable def diagUnitCMHermitianSpace {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) {n : ℕ} (u : Fin n → (𝓞 E)ˣ)
    (hu : ∀ i : Fin n, σ (algebraMap (𝓞 E) E (u i)) = algebraMap (𝓞 E) E (u i)) :
    CMHermitianSpace F E σ (Fin n → E) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i : Fin n, algebraMap (𝓞 E) E (u i) * x i * σ (y i)
          map_add' := fun y₁ y₂ ↦ by simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
          map_smul' := fun c y ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          ← sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  symm x y := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, hu i, hσ (y i)]
    ring
  nondegenerate x hx := funext fun i ↦ by
    have hxi := hx (Pi.single i 1)
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hxi
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same, map_one, mul_one] at hxi
    exact (mul_eq_zero.mp hxi).resolve_left fun h0 ↦
      (u i).ne_zero (FaithfulSMul.algebraMap_injective (𝓞 E) E (h0.trans (map_zero _).symm))

@[simp] theorem diagUnitCMHermitianSpace_form {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) {n : ℕ} (u : Fin n → (𝓞 E)ˣ)
    (hu : ∀ i : Fin n, σ (algebraMap (𝓞 E) E (u i)) = algebraMap (𝓞 E) E (u i))
    (x y : Fin n → E) : (diagUnitCMHermitianSpace σ hσ u hu).form x y =
      ∑ i : Fin n, algebraMap (𝓞 E) E (u i) * x i * σ (y i) := rfl

/-- `stdOELattice E n` is full and self-dual for `diagUnitCMHermitianSpace σ hσ u hu`. -/
theorem stdOELattice_full_and_selfDual {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) {n : ℕ} (u : Fin n → (𝓞 E)ˣ)
    (hu : ∀ i : Fin n, σ (algebraMap (𝓞 E) E (u i)) = algebraMap (𝓞 E) E (u i)) :
    IsFullOELattice (E := E) (stdOELattice E n) ∧
      IsSelfDualOELattice (diagUnitCMHermitianSpace σ hσ u hu) (stdOELattice E n) := by
  let L := stdOELattice E n
  have hsingle : ∀ i : Fin n, (Pi.single i (1 : E) : Fin n → E) ∈ L := fun i j ↦
    if hji : j = i then hji ▸ ⟨1, by simp⟩ else ⟨0, by simp [Pi.single_eq_of_ne hji]⟩
  let incl : (Fin n → 𝓞 E) →ₗ[𝓞 E] ↥L :=
    { toFun := fun f ↦ ⟨fun i ↦ algebraMap (𝓞 E) E (f i), fun i ↦ ⟨f i, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ map_add _ _ _)
      map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ by
        change algebraMap (𝓞 E) E (c * f i) = c • algebraMap (𝓞 E) E (f i)
        rw [map_mul, Algebra.smul_def]) }
  have hfull : IsFullOELattice (E := E) L := ⟨eq_top_iff.mpr fun v _ ↦ by
      rw [show v = ∑ i : Fin n, v i • (Pi.single i (1 : E) : Fin n → E) from
        funext fun j ↦ by simp [Pi.single_apply]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i)
        (Submodule.subset_span (hsingle i)), Module.Finite.of_surjective incl fun v ↦
       ⟨fun i ↦ (v.2 i).choose, Subtype.ext (funext fun i ↦ (v.2 i).choose_spec)⟩⟩
  refine ⟨hfull, le_antisymm (fun x hx i ↦ ?_) (fun x hx y hy ↦ ?_)⟩
  · obtain ⟨c, hc⟩ := hx (Pi.single i (1 : E)) (hsingle i)
    rw [diagUnitCMHermitianSpace_form, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same, map_one, mul_one] at hc
    exact ⟨↑(u i)⁻¹ * c, by rw [map_mul, hc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
      one_mul]⟩
  · let σO : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    choose f hf using fun i : Fin n ↦ show ∃ c : 𝓞 E,
        algebraMap (𝓞 E) E c = algebraMap (𝓞 E) E (u i) * x i * σ (y i) by
      obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      refine ⟨↑(u i) * a * σO b, ?_⟩
      rw [map_mul, map_mul, ha, ← hb]
      rfl
    exact ⟨∑ i : Fin n, f i, (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ hf i)⟩

/-- **Rank-`0` CM Hermitian Genus Mass `= 1`**. -/
theorem cmHermitianGenusMass_fin_zero_eq_one {F E : Type*} [Field F] [NumberField F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) :
    let H0 := diagUnitCMHermitianSpace (F := F) σ hσ ![] (fun i ↦ Fin.elim0 i)
    cmHermitianGenusMass H0 (stdOELattice E 0) = 1 := by
  intro H0
  rw [cmHermitianGenusMass_eq_inv_of_forall_isometric _ _ fun L' _ ↦
    Subsingleton.elim L' (stdOELattice E 0) ▸ IsCMLatticeIsometric.refl _ _]
  have hsub : Subsingleton (CMLatticeAut H0 (stdOELattice E 0)) :=
    ⟨fun _ _ ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  have : Unique (CMLatticeAut H0 (stdOELattice E 0)) := ⟨⟨1⟩, fun f ↦ hsub.elim f 1⟩
  rw [Nat.card_unique]
  norm_num

/-- Subgroup `U(1)(𝓞 E) = {u ∈ (𝓞 E)ˣ | u * σ(u) = 1}` of relative norm-`1` integral units. -/
@[expose] def cmNormOneUnits (F E : Type*) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    Subgroup (𝓞 E)ˣ where
  carrier := {u : (𝓞 E)ˣ | algebraMap (𝓞 E) E u * σ (algebraMap (𝓞 E) E u) = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at hu hv ⊢
    linear_combination algebraMap (𝓞 E) E u * σ (algebraMap (𝓞 E) E u) * hv + hu
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hu_ne : algebraMap (𝓞 E) E u ≠ 0 := fun h0 ↦
      u.ne_zero (FaithfulSMul.algebraMap_injective (𝓞 E) E (h0.trans (map_zero _).symm))
    have hu_inv : algebraMap (𝓞 E) E (↑u⁻¹ : 𝓞 E) = (algebraMap (𝓞 E) E u)⁻¹ :=
      mul_left_cancel₀ hu_ne (by rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ hu_ne])
    rw [hu_inv, map_inv₀, ← mul_inv, hu, inv_one]

@[simp] theorem mem_cmNormOneUnits_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {u : (𝓞 E)ˣ} :
    u ∈ cmNormOneUnits F E σ ↔ algebraMap (𝓞 E) E u * σ (algebraMap (𝓞 E) E u) = 1 := Iff.rfl

/-- **Kronecker–CM Identification of Norm-`1` Integral Units**: `cmNormOneUnits F E σ` equals
`NumberField.Units.torsion E`, of cardinality `NumberField.Units.torsionOrder E`. -/
theorem cmNormOneUnits_eq_torsion {F E : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    cmNormOneUnits F E σ = Units.torsion E ∧
      Nat.card (cmNormOneUnits F E σ) = Units.torsionOrder E := by
  have hsub : cmNormOneUnits F E σ = Units.torsion E := by
    ext u
    change u ∈ cmNormOneUnits F E σ ↔ u ∈ CommGroup.torsion (𝓞 E)ˣ
    rw [mem_cmNormOneUnits_iff, CommGroup.mem_torsion]
    let uE : Eˣ := Units.map (algebraMap (𝓞 E) E).toMonoidHom u
    have huE_iff : IsOfFinOrder uE ↔ IsOfFinOrder u := by
      rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
      refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
      rw [← map_pow, ← map_one (Units.map (algebraMap (𝓞 E) E).toMonoidHom)]
      exact (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E)).eq_iff
    rw [← huE_iff, ← mem_unitCircleSubgroup_and_isIntegral_iff_isOfFinOrder (α := uE)]
    refine ⟨fun hnorm ↦ ⟨fun φ ↦ ?_, (u : 𝓞 E).isIntegral_coe⟩, fun h ↦ ?_⟩
    · have h1 := congrArg φ hnorm
      rw [map_mul, map_one, cm_complexEmbedding_conj hσ φ, RCLike.star_def,
        Complex.mul_conj', ← Complex.ofReal_pow] at h1
      exact (sq_eq_one_iff.mp (Complex.ofReal_injective h1)).resolve_right
        (by linarith [norm_nonneg (φ (algebraMap (𝓞 E) E u))])
    · let φ₀ : E →+* ℂ := Classical.arbitrary (E →+* ℂ)
      have hnorm1 : ‖φ₀ (algebraMap (𝓞 E) E u)‖ = 1 := h.1 φ₀
      apply φ₀.injective
      rw [map_mul, map_one, cm_complexEmbedding_conj hσ φ₀, RCLike.star_def, Complex.mul_conj',
        hnorm1]
      norm_num
  exact ⟨hsub, by rw [hsub, Units.torsionOrder]⟩

/-- Standard rank-`1` totally positive-definite CM Hermitian space `x₀ σ(y₀)` on `Fin 1 → E`. -/
@[expose] noncomputable def posDefRankOneCMSpace (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) : CMHermitianSpace F E σ (Fin 1 → E) :=
  diagUnitCMHermitianSpace σ hσ ![1] fun _ ↦ by simp

/-- `posDefRankOneCMSpace` is totally positive definite over any CM quadratic extension `E / F`. -/
theorem isTotallyPosDef_posDefRankOneCMSpace {F E : Type*} [Field F] [NumberField F]
    [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    (posDefRankOneCMSpace F E σ (cmInvolutive_of_ne_one hσ)).IsTotallyPosDef := by
  rw [CMHermitianSpace.isTotallyPosDef_iff_forall_complexEmbedding]
  intro φ x hx
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Fin.eq_zero i ▸ h0)
  rw [posDefRankOneCMSpace, diagUnitCMHermitianSpace_form, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Units.val_one, map_one, one_mul, map_mul,
    cm_complexEmbedding_conj hσ φ (x 0), RCLike.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero φ).mpr hx0))

/-- Group isomorphism `CMLatticeAut (posDefRankOneCMSpace ...) (stdOELattice E 1) ≃*
cmNormOneUnits F E σ`. -/
@[expose] noncomputable def cmLatticeAutRankOneEquivNormOneUnits {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ) :
    CMLatticeAut (posDefRankOneCMSpace F E σ hσ) (stdOELattice E 1) ≃* cmNormOneUnits F E σ := by
  let e0 : Fin 1 → E := fun _ ↦ 1
  have he0 : e0 ∈ stdOELattice E 1 := fun _ ↦ ⟨1, map_one _⟩
  have vec_smul : ∀ w : Fin 1 → E, w = (w 0) • e0 := fun w ↦
    funext fun i ↦ Fin.eq_zero i ▸ (mul_one (w 0)).symm
  have toUnit : ∀ g : CMLatticeAut (posDefRankOneCMSpace F E σ hσ) (stdOELattice E 1),
      ∃ u : cmNormOneUnits F E σ, algebraMap (𝓞 E) E u.1 = g.1 e0 0 := fun g ↦ by
    obtain ⟨a, ha⟩ := (g.2.2 e0).mpr he0 0
    obtain ⟨b, hb⟩ := (g.1.apply_symm_apply e0 ▸ g.2.2 (g.1.symm e0)).mp he0 0
    have hab : a * b = 1 := FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
      rw [map_mul, map_one, ha, hb, mul_comm]
      have h1 : g.1 ((g.1.symm e0 0) • e0) = (g.1.symm e0 0) • g.1 e0 :=
        g.1.map_smul (g.1.symm e0 0) e0
      rw [← vec_smul (g.1.symm e0), g.1.apply_symm_apply] at h1
      exact (congrFun h1 0).symm
    exact ⟨⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, by
      rw [mem_cmNormOneUnits_iff]
      change algebraMap (𝓞 E) E a * σ (algebraMap (𝓞 E) E a) = 1
      rw [ha]
      simpa [posDefRankOneCMSpace, e0] using g.2.1 e0 e0⟩, ha⟩
  let fromUnit : cmNormOneUnits F E σ →
      CMLatticeAut (posDefRankOneCMSpace F E σ hσ) (stdOELattice E 1) := fun u ↦
    let a : E := algebraMap (𝓞 E) E u.1
    have ha : a ≠ 0 := fun h0 ↦
      u.1.ne_zero (FaithfulSMul.algebraMap_injective (𝓞 E) E (h0.trans (map_zero _).symm))
    have ha_inv : a⁻¹ = algebraMap (𝓞 E) E (↑u.1⁻¹ : 𝓞 E) :=
      (mul_left_cancel₀ ha (by rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ ha])).symm
    ⟨{ toFun := (a • ·), invFun := (a⁻¹ • ·), map_add' := smul_add a
       map_smul' := fun c v ↦ smul_comm a c v
       left_inv := inv_smul_smul₀ ha, right_inv := smul_inv_smul₀ ha }, by
      rw [mem_cmLatticeAut_iff]
      refine ⟨fun x y ↦ ?_, fun v ↦ ⟨fun huv ↦ ?_, fun hv ↦ ?_⟩⟩
      · simp only [posDefRankOneCMSpace, diagUnitCMHermitianSpace_form, Fin.sum_univ_one,
          Matrix.cons_val_zero, Units.val_one, map_one, one_mul, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, map_mul]
        linear_combination (x 0 * σ (y 0)) * (mem_cmNormOneUnits_iff.mp u.2)
      · dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at huv
        have huv' := (stdOELattice E 1).smul_mem (↑u.1⁻¹ : 𝓞 E) huv
        rwa [← algebraMap_smul E, ← ha_inv, inv_smul_smul₀ ha] at huv'
      · simpa [a, ← algebraMap_smul E] using (stdOELattice E 1).smul_mem (u.1 : 𝓞 E) hv⟩
  exact
    { toFun := fun g ↦ (toUnit g).choose, invFun := fromUnit
      left_inv := fun g ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ funext fun i ↦ by
        rw [Fin.eq_zero i]
        change algebraMap (𝓞 E) E ((toUnit g).choose).1 * v 0 = g.1 v 0
        rw [(toUnit g).choose_spec]
        have h1 : g.1 (v 0 • e0) = v 0 • g.1 e0 := g.1.map_smul (v 0) e0
        rw [← vec_smul v] at h1
        exact (mul_comm _ _).trans (congrFun h1 0).symm
      right_inv := fun u ↦ Subtype.ext <| Units.ext <|
        FaithfulSMul.algebraMap_injective (𝓞 E) E <|
          ((toUnit (fromUnit u)).choose_spec).trans (mul_one _)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| Units.ext <|
        FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
          change algebraMap (𝓞 E) E ((toUnit (g₁ * g₂)).choose).1 =
            algebraMap (𝓞 E) E (((toUnit g₁).choose).1 * ((toUnit g₂).choose).1)
          rw [map_mul, (toUnit (g₁ * g₂)).choose_spec, (toUnit g₁).choose_spec,
            (toUnit g₂).choose_spec]
          have h1 : g₁.1 (g₂.1 e0 0 • e0) = g₂.1 e0 0 • g₁.1 e0 := g₁.1.map_smul (g₂.1 e0 0) e0
          rw [← vec_smul (g₂.1 e0)] at h1
          exact (congrFun h1 0).trans (mul_comm _ _) }

/-- **Rank-`1` CM Norm-`1` Unit Automorphism Cardinality & Single-Class Genus Mass Base Case**. -/
theorem natCard_cmLatticeAut_rank_one_eq_torsionOrder {F E : Type*} [Field F] [NumberField F]
    [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    let H1 := posDefRankOneCMSpace F E σ (cmInvolutive_of_ne_one hσ)
    Nat.card (CMLatticeAut H1 (stdOELattice E 1)) = Units.torsionOrder E ∧
      ((∀ L' : Submodule (𝓞 E) (Fin 1 → E), InSameCMHermitianGenus H1 (stdOELattice E 1) L' →
          IsCMLatticeIsometric H1 (stdOELattice E 1) L') →
        cmHermitianGenusMass H1 (stdOELattice E 1) = (Units.torsionOrder E : ℚ)⁻¹) := by
  intro H1
  have hcard : Nat.card (CMLatticeAut H1 (stdOELattice E 1)) = Units.torsionOrder E := by
    rw [Nat.card_congr (cmLatticeAutRankOneEquivNormOneUnits σ (cmInvolutive_of_ne_one hσ)).toEquiv,
      (cmNormOneUnits_eq_torsion hσ).2]
  exact ⟨hcard, fun hsingle ↦
    (cmHermitianGenusMass_eq_inv_of_forall_isometric _ _ hsingle).trans (by rw [hcard])⟩
end MinkowskiAutomorphismFiniteness

/-! ### 4. General-CM Local and Global Volume Factor Product `cmVolFactorProd` -/

section CMVolumeFactors
/-- Meromorphically continued alternating `L`-function `L(s, χ_{E/F}^k)` of `E / F`. -/
@[expose] noncomputable def cmUnitaryLFunc (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] (k : ℕ) (s : ℂ) : ℂ :=
  if Even k then TauCeti.LFunctions.dedekindZetaC F s
  else TauCeti.meromorphicContinuation 1 (fun z ↦ dedekindZeta E z / dedekindZeta F z) s

theorem cmUnitaryLFunc_even (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    {k : ℕ} (hk : Even k) (s : ℂ) :
    cmUnitaryLFunc F E k s = TauCeti.LFunctions.dedekindZetaC F s := by
  rw [cmUnitaryLFunc, ite_eq_left hk]

theorem cmUnitaryLFunc_odd (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    {k : ℕ} (hk : Odd k) (s : ℂ) : cmUnitaryLFunc F E k s =
      TauCeti.meromorphicContinuation 1 (fun z ↦ dedekindZeta E z / dedekindZeta F z) s := by
  rw [cmUnitaryLFunc, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

/-- General-CM archimedean / $L$-value volume factor $\mathbf{a}_{E/F, k}(s)$. -/
@[expose]
noncomputable def cmVolFactorA (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    (k : ℕ) (s : ℂ) : ℂ :=
  (((discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) * ((discr E).natAbs : ℂ) ^ ((k : ℂ) / 2) *
      Complex.Gamma (s + k) ^ Module.finrank ℚ F * cmUnitaryLFunc F E k (2 * s + k)) /
    ((2 : ℂ) ^ (k * Module.finrank ℚ F) * (Real.pi : ℂ) ^ ((s + k) * (Module.finrank ℚ F : ℂ)))

/-- Defining formula for `PaperLib.UnitaryShimura.cmVolFactorA`. -/
theorem cmVolFactorA_def (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    (k : ℕ) (s : ℂ) : cmVolFactorA F E k s =
      (((discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) * ((discr E).natAbs : ℂ) ^ ((k : ℂ) / 2) *
          Complex.Gamma (s + k) ^ Module.finrank ℚ F * cmUnitaryLFunc F E k (2 * s + k)) /
        ((2 : ℂ) ^ (k * Module.finrank ℚ F) *
          (Real.pi : ℂ) ^ ((s + k) * (Module.finrank ℚ F : ℂ))) := rfl

section DiscrHilbertInvariants
variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}

/-- Existence of a nonzero `σ`-anti-invariant `δ ∈ E` (`σ δ = -δ`) with `δ² ∈ Fˣ`. -/
theorem exists_cmDiscr_anti_inv (hσ : σ ≠ 1) :
    ∃ d : Fˣ, ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ ∧ δ ^ 2 = algebraMap F E (d : F) := by
  obtain ⟨x, hx⟩ : ∃ x : E, σ x ≠ x := by
    by_contra! hall
    exact hσ (AlgEquiv.ext hall)
  let δ : E := x - σ x
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hσδ : σ δ = -δ := by
    simp only [δ, map_sub, cmInvolutive_of_ne_one hσ x]
    ring
  have hfix : σ (δ ^ 2) = δ ^ 2 := by rw [map_pow, hσδ, neg_sq]
  let d₀ : F := toBaseOfFixed hσ hfix
  have hd₀_eq : algebraMap F E d₀ = δ ^ 2 := algebraMap_toBaseOfFixed hσ hfix
  exact ⟨Units.mk0 d₀ (fun h0 ↦ pow_ne_zero 2 hδ0 (hd₀_eq.symm.trans (by rw [h0, map_zero]))),
    δ, hδ0, hσδ, hd₀_eq.symm⟩

variable (F E) in
/-- Canonical quadratic square-class unit `d_{E/F} ∈ Fˣ` (`δ² = d_{E/F}` with `σ(δ) = -δ ≠ 0`). -/
@[expose] noncomputable def cmDiscrUnit (hσ : σ ≠ 1) : Fˣ := (exists_cmDiscr_anti_inv hσ).choose

/-- Square-class uniqueness of `cmDiscrUnit` in Hilbert symbols over any `F`-algebra field `L`. -/
theorem hilbertSymbol_cmDiscrUnit_eq {L : Type*} [Field L] [Algebra F L]
    (hσ : σ ≠ 1) (a : Lˣ) {d : Fˣ} {δ : E}
    (hδ0 : δ ≠ 0) (hσδ : σ δ = -δ) (hδ2 : δ ^ 2 = algebraMap F E (d : F)) :
    TauCeti.hilbertSymbol a (Units.map (algebraMap F L).toMonoidHom (cmDiscrUnit F E hσ)) =
      TauCeti.hilbertSymbol a (Units.map (algebraMap F L).toMonoidHom d) := by
  obtain ⟨δ₀, hδ₀0, hσδ₀, hδ₀2⟩ := (exists_cmDiscr_anti_inv hσ).choose_spec
  have hδ₀2' : algebraMap F E (cmDiscrUnit F E hσ : F) = δ₀ ^ 2 := hδ₀2.symm
  have hfix : σ (δ₀ / δ) = δ₀ / δ := by rw [map_div₀, hσδ₀, hσδ, neg_div_neg_eq]
  let c₀ : F := toBaseOfFixed hσ hfix
  have hc₀_eq : algebraMap F E c₀ = δ₀ / δ := algebraMap_toBaseOfFixed hσ hfix
  let c : Fˣ := Units.mk0 c₀ fun h0 ↦
    div_ne_zero hδ₀0 hδ0 (hc₀_eq.symm.trans (by rw [h0, map_zero]))
  have hd_rel : cmDiscrUnit F E hσ = d * c ^ 2 := Units.ext <| (algebraMap F E).injective <| by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hδ₀2', ← hδ2]
    change δ₀ ^ 2 = δ ^ 2 * (algebraMap F E c₀) ^ 2
    rw [hc₀_eq]
    field_simp [hδ0]
  rw [hd_rel, map_mul, map_pow, TauCeti.hilbertSymbol_mul_sq_right]

/-- Every nonzero relative norm `N_{E/F}(u)` has Hilbert symbol `(N(u), cmDiscrUnit) = 1`. -/
theorem cmHilbertSymbol_norm_eq_one {L : Type*} [Field L] [Algebra F L]
    (hσ : σ ≠ 1) {u : E} (hu : u ≠ 0) :
    TauCeti.hilbertSymbol
      (Units.map (algebraMap F L).toMonoidHom
        (Units.mk0 (Algebra.norm F u) (norm_ne_zero_of_ne_zero_cm hσ hu)))
      (Units.map (algebraMap F L).toMonoidHom (cmDiscrUnit F E hσ)) = 1 := by
  have : CharZero L := charZero_of_field_algebra F L
  have : CharZero E := charZero_of_field_algebra F E
  have : Invertible (2 : L) := invertibleOfNonzero (two_ne_zero : (2 : L) ≠ 0)
  obtain ⟨δ, hδ0, hσδ, hδ2⟩ := (exists_cmDiscr_anti_inv hσ).choose_spec
  have hδ2' : δ ^ 2 = algebraMap F E (cmDiscrUnit F E hσ : F) := hδ2
  have hδF : δ ∉ Set.range (algebraMap F E) := fun ⟨c, hc⟩ ↦ by
    have h1 : σ δ = δ := by rw [← hc, σ.commutes]
    rw [hσδ] at h1
    exact hδ0 ((mul_eq_zero.mp (show (2 : E) * δ = 0 by linear_combination -h1)).resolve_left
      two_ne_zero)
  rw [TauCeti.hilbertSymbol_comm, TauCeti.hilbertSymbol_eq_one_iff]
  obtain ⟨b, a, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F E hδF u
  have hnorm_eq : Algebra.norm F (algebraMap F E a + algebraMap F E b * δ) =
      a ^ 2 - (cmDiscrUnit F E hσ : F) * b ^ 2 := (algebraMap F E).injective <| by
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ, map_add, map_mul, σ.commutes,
      σ.commutes, hσδ, map_sub, map_pow, map_mul, map_pow]
    linear_combination -(algebraMap F E b) ^ 2 * hδ2'
  refine ⟨algebraMap F L a, algebraMap F L b, ?_⟩
  change algebraMap F L (Algebra.norm F (algebraMap F E a + algebraMap F E b * δ)) =
    algebraMap F L a ^ 2 - algebraMap F L (cmDiscrUnit F E hσ : F) * algebraMap F L b ^ 2
  rw [hnorm_eq, map_sub, map_pow, map_mul, map_pow]
end DiscrHilbertInvariants

private lemma hilbertSymbol_mul_left_of_eq_one {L : Type*} [Field L] [Invertible (2 : L)]
    {b a d : Lˣ} (hb : TauCeti.hilbertSymbol b d = 1) :
    TauCeti.hilbertSymbol (b * a) d = TauCeti.hilbertSymbol a d := by
  rw [TauCeti.hilbertSymbol_comm] at hb ⊢
  rw [TauCeti.hilbertSymbol_comm a d]
  obtain ⟨x, y, hxy⟩ := (TauCeti.hilbertSymbol_eq_one_iff d b).mp hb
  have hequiv : TauCeti.hilbertSymbol d (b * a) = 1 ↔ TauCeti.hilbertSymbol d a = 1 := by
    simp only [TauCeti.hilbertSymbol_eq_one_iff]
    refine ⟨fun ⟨z, w, hzw⟩ ↦ ⟨(x * z + d * y * w) / b, (x * w + y * z) / b, ?_⟩,
      fun ⟨u, v, huv⟩ ↦ ⟨x * u + d * y * v, x * v + y * u, ?_⟩⟩
    · have hb0 : (b : L) ≠ 0 := b.ne_zero
      field_simp [hb0]
      have hprod : (b : L) * ((b * a : Lˣ) : L) =
          (x ^ 2 - (d : L) * y ^ 2) * (z ^ 2 - (d : L) * w ^ 2) := by rw [← hxy, ← hzw]
      rw [Units.val_mul] at hprod
      linear_combination hprod
    · rw [Units.val_mul, hxy, huv]
      ring
  by_cases h1 : TauCeti.hilbertSymbol d (b * a) = 1
  · rw [h1, hequiv.mp h1]
  · rw [Int.units_ne_iff_eq_neg.mp h1, Int.units_ne_iff_eq_neg.mp (mt hequiv.mpr h1)]

section RamifiedLocalFactors
variable {F E : Type*} [Field F] [NumberField F] [Field E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E}

variable (F E) in
/-- Ramified local sign `(-1, cmDiscrUnit)_𝔭 ∈ {±1}` at `𝔭 : HeightOneSpectrum (𝓞 F)`. -/
@[expose] noncomputable def cmMinusOneLocalSign (hσ : σ ≠ 1) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℤˣ :=
  TauCeti.hilbertSymbol (-1)
    (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (cmDiscrUnit F E hσ))

variable (F E) in
/-- Defining formula for `PaperLib.UnitaryShimura.cmMinusOneLocalSign`. -/
theorem cmMinusOneLocalSign_def (hσ : σ ≠ 1) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    cmMinusOneLocalSign F E hσ 𝔭 = TauCeti.hilbertSymbol (-1)
      (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (cmDiscrUnit F E hσ)) := rfl

/-- Local Hilbert-symbol invariant `(det H, cmDiscrUnit)_𝔭 ∈ {±1}` at `𝔭`. -/
@[expose]
noncomputable def cmSpaceLocalInv {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℤˣ :=
  TauCeti.hilbertSymbol
    (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom
      (cmGramDet H hσ (Module.finBasis E V)))
    (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (cmDiscrUnit F E hσ))

/-- **Basis Independence of `cmSpaceLocalInv`**. -/
theorem cmSpaceLocalInv_eq_of_basis {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : CMHermitianSpace F E σ V) (hσ : σ ≠ 1) (b : Module.Basis ι E V)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    cmSpaceLocalInv H hσ 𝔭 = TauCeti.hilbertSymbol
        (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (cmGramDet H hσ b))
        (Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (cmDiscrUnit F E hσ)) := by
  have : CharZero (𝔭.adicCompletion F) := charZero_of_field_algebra F (𝔭.adicCompletion F)
  have : Invertible (2 : 𝔭.adicCompletion F) :=
    invertibleOfNonzero (two_ne_zero : (2 : 𝔭.adicCompletion F) ≠ 0)
  let e : Fin (Module.finrank E V) ≃ ι :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  let b' : Module.Basis (Fin (Module.finrank E V)) E V := b.reindex e.symm
  have hmat : cmGramMatrix H b' = (cmGramMatrix H b).submatrix e e := Matrix.ext fun _ _ ↦ by
    simp [b']
  have hdet_reindex : cmGramDet H hσ b' = cmGramDet H hσ b :=
    Units.ext <| (algebraMap F E).injective <| by
      rw [algebraMap_cmGramDet, algebraMap_cmGramDet, hmat, Matrix.det_submatrix_equiv_self]
  obtain ⟨u, hu, hchg⟩ := cmGramDet_change_basis H hσ b' (Module.finBasis E V)
  have hu_unit : cmGramDet H hσ (Module.finBasis E V) =
      Units.mk0 (Algebra.norm F u) (norm_ne_zero_of_ne_zero_cm hσ hu) * cmGramDet H hσ b :=
    hdet_reindex ▸ Units.ext hchg
  rw [cmSpaceLocalInv, hu_unit, map_mul]
  exact hilbertSymbol_mul_left_of_eq_one
    (cmHilbertSymbol_norm_eq_one (L := 𝔭.adicCompletion F) hσ hu)
end RamifiedLocalFactors

/-- **General-CM Total Volume Factor Product `cmVolFactorProd`** over `ramifiedSupport F E`. -/
@[expose] noncomputable def cmVolFactorProd (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (n : ℕ) (s : ℂ) : ℂ :=
  (∏ k ∈ Finset.Icc 1 n, cmVolFactorA F E k s) * if Even n then
      ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
        (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ (n / 2) *
          ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s - (n : ℂ) / 2))
    else 1

/-- Defining formula for `PaperLib.UnitaryShimura.cmVolFactorProd`. -/
theorem cmVolFactorProd_def (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (n : ℕ) (s : ℂ) :
    cmVolFactorProd F E hσ H n s = (∏ k ∈ Finset.Icc 1 n, cmVolFactorA F E k s) * if Even n then
        ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
          (1 + ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ (n / 2) *
            ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) *
              (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s - (n : ℂ) / 2))
      else 1 := rfl
end CMVolumeFactors

/-! ### 5. Indefiniteness Sharpness Counterexample (`ℤ[√2]` Pell Units on `CyclotomicField 8 ℚ`) -/

section SharpnessCounterexample
/-- **Indefiniteness Sharpness Counterexample (`ℤ[√2]` Pell Units Give Infinite `CMLatticeAut`)**:
on `E₈ := CyclotomicField 8 ℚ` over `F₈ := maximalRealSubfield E₈` (`ℚ(√2)`), `diag(1, 1 + √2)` is
positive definite at one real place (`√2 ↦ +√2`) yet not `IsTotallyPosDef` (indefinite at
`√2 ↦ -√2`), and `stdOELattice E₈ 2` is full and self-dual with **infinite** `CMLatticeAut`. -/
theorem infinite_cmLatticeAut_cyclotomicEight_pell :
    let E8 := CyclotomicField 8 ℚ
    let F8 := maximalRealSubfield E8
    have : IsCMField E8 := IsCMField.of_cyclotomicField 8 (by norm_num)
    let σ8 : E8 ≃ₐ[F8] E8 := IsCMField.complexConj E8
    ∃ H8 : CMHermitianSpace F8 E8 σ8 (Fin 2 → E8), (∃ (ι : F8 →+* ℝ) (φ : E8 →+* ℂ),
        φ.comp (algebraMap F8 E8) = Complex.ofRealHom.comp ι ∧ H8.IsPosDefAt φ) ∧
      ¬ H8.IsTotallyPosDef ∧ IsFullOELattice (E := E8) (stdOELattice E8 2) ∧
      IsSelfDualOELattice H8 (stdOELattice E8 2) ∧
      Infinite (CMLatticeAut H8 (stdOELattice E8 2)) := by
  let E8 := CyclotomicField 8 ℚ
  let F8 := maximalRealSubfield E8
  have : IsCMField E8 := IsCMField.of_cyclotomicField 8 (by norm_num)
  let σ8 : E8 ≃ₐ[F8] E8 := IsCMField.complexConj E8
  have hσ8_ne : σ8 ≠ 1 := IsCMField.complexConj_ne_one E8
  have : IsCyclotomicExtension ({8} : Set ℕ) ℚ E8 := CyclotomicField.isCyclotomicExtension 8 ℚ
  let ζ : E8 := IsCyclotomicExtension.zeta 8 ℚ E8
  have hζ : IsPrimitiveRoot ζ 8 := IsCyclotomicExtension.zeta_spec 8 ℚ E8
  have hζ8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  have hζ4 : ζ ^ 4 = -1 := (sq_eq_one_iff.mp (by rw [← pow_mul, hζ8])).resolve_left
    (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  let αE : E8 := ζ - ζ ^ 3
  have hαE_sq : αE ^ 2 = 2 := show (ζ - ζ ^ 3) ^ 2 = 2 by linear_combination (ζ ^ 2 - 2) * hζ4
  have hαE_mem : αE ∈ F8 := by
    rw [← IsCMField.complexConj_eq_self_iff E8]
    let φ₀ : E8 →+* ℂ := Classical.arbitrary (E8 →+* ℂ)
    apply φ₀.injective
    rw [IsCMField.complexEmbedding_complexConj, ← RCLike.star_def]
    have hnorm1 : ‖φ₀ ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).mp
      (by rw [← norm_pow, ← map_pow, hζ8, map_one, norm_one])
    have hconjζ : star (φ₀ ζ) = -φ₀ (ζ ^ 3) := by
      apply mul_left_cancel₀ ((map_ne_zero φ₀).mpr (hζ.ne_zero (by norm_num)))
      rw [RCLike.star_def, Complex.mul_conj', hnorm1, mul_neg, ← map_mul,
        show ζ * ζ ^ 3 = ζ ^ 4 by ring, hζ4, map_neg, map_one, neg_neg]
      norm_num
    have hconj3 : star (φ₀ (ζ ^ 3)) = -φ₀ ζ := neg_injective <| by
      rw [← star_neg, ← hconjζ, star_star, neg_neg]
    change star (φ₀ (ζ - ζ ^ 3)) = φ₀ (ζ - ζ ^ 3)
    rw [map_sub, star_sub, hconjζ, hconj3]
    ring
  let α : F8 := ⟨αE, hαE_mem⟩
  have hα_sq : α ^ 2 = 2 := Subtype.ext hαE_sq
  let αOE : 𝓞 E8 := ⟨αE, ⟨Polynomial.X ^ 2 - Polynomial.C 2,
    Polynomial.monic_X_pow_sub_C 2 two_ne_zero, by simp [hαE_sq]⟩⟩
  let u1 : (𝓞 E8)ˣ :=
    { val := 1 + αOE, inv := -1 + αOE
      val_inv := RingOfIntegers.ext <| show (1 + αE) * (-1 + αE) = 1 by linear_combination hαE_sq
      inv_val := RingOfIntegers.ext <| show (-1 + αE) * (1 + αE) = 1 by linear_combination hαE_sq }
  have hσαE : σ8 αE = αE := IsCMField.complexConj_apply_eq_self E8 α
  have hu_fix : ∀ i : Fin 2,
      σ8 (algebraMap (𝓞 E8) E8 (![1, u1] i)) = algebraMap (𝓞 E8) E8 (![1, u1] i) :=
    Fin.forall_fin_two.mpr ⟨by simp, show σ8 (1 + αE) = 1 + αE by rw [map_add, map_one, hσαE]⟩
  let H8 := diagUnitCMHermitianSpace σ8 (cmInvolutive_of_ne_one hσ8_ne) ![1, u1] hu_fix
  obtain ⟨hfull, hsd⟩ := stdOELattice_full_and_selfDual (F := F8) σ8
    (cmInvolutive_of_ne_one hσ8_ne) ![1, u1] hu_fix
  let τ : E8 ≃ₐ[ℚ] E8 := IsCyclotomicExtension.fromZetaAut
    (hζ.pow_of_coprime 3 (by norm_num)) (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  have hταE : τ αE = -αE := by
    change τ (ζ - ζ ^ 3) = -(ζ - ζ ^ 3)
    rw [map_sub, map_pow, IsCyclotomicExtension.fromZetaAut_spec _ _]
    linear_combination -ζ * hζ8
  have hres : ∀ ψ : E8 →+* ℂ, ∃ ι : F8 →+* ℝ,
      ψ.comp (algebraMap F8 E8) = Complex.ofRealHom.comp ι ∧ ψ αE = (ι α : ℂ) := fun ψ ↦ by
    let ψF : F8 →+* ℂ := ψ.comp (algebraMap F8 E8)
    have hreal : ComplexEmbedding.IsReal ψF := IsTotallyReal.complexEmbedding_isReal ψF
    have hw : (InfinitePlace.mk ψF).IsReal := InfinitePlace.isReal_mk_iff.mpr hreal
    let ι : F8 →+* ℝ := InfinitePlace.embedding_of_isReal hw
    have hcomp : ψ.comp (algebraMap F8 E8) = Complex.ofRealHom.comp ι := RingHom.ext fun y ↦ by
      change ψF y = (ι y : ℂ)
      rw [InfinitePlace.embedding_of_isReal_apply hw, InfinitePlace.embedding_mk_eq_of_isReal hreal]
    exact ⟨ι, hcomp, RingHom.congr_fun hcomp α⟩
  let φ₀ : E8 →+* ℂ := Classical.arbitrary (E8 →+* ℂ)
  let φ₁ : E8 →+* ℂ := φ₀.comp τ.toRingHom
  obtain ⟨ι₀, hcomp₀, hα₀⟩ := hres φ₀
  obtain ⟨ι₁, hcomp₁, hα₁⟩ := hres φ₁
  have hι₀_cases : ι₀ α = Real.sqrt 2 ∨ ι₀ α = -Real.sqrt 2 := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [← map_pow, hα_sq, map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hι₁_neg : ι₁ α = -ι₀ α := Complex.ofReal_injective <| by
    rw [Complex.ofReal_neg, ← hα₁, ← hα₀]
    change φ₀ (τ αE) = -φ₀ αE
    rw [hταE, map_neg]
  obtain ⟨⟨ιPos, φPos, hφPos_comp, hιPos_α⟩, ⟨ιNeg, φNeg, hφNeg_comp, hιNeg_α⟩⟩ :
      (∃ (ιPos : F8 →+* ℝ) (φPos : E8 →+* ℂ),
        φPos.comp (algebraMap F8 E8) = Complex.ofRealHom.comp ιPos ∧ ιPos α = Real.sqrt 2) ∧
      (∃ (ιNeg : F8 →+* ℝ) (φNeg : E8 →+* ℂ),
        φNeg.comp (algebraMap F8 E8) = Complex.ofRealHom.comp ιNeg ∧ ιNeg α = -Real.sqrt 2) := by
    rcases hι₀_cases with hp | hn
    · exact ⟨⟨ι₀, φ₀, hcomp₀, hp⟩, ⟨ι₁, φ₁, hcomp₁, hι₁_neg.trans (congrArg Neg.neg hp)⟩⟩
    · exact ⟨⟨ι₁, φ₁, hcomp₁, hι₁_neg.trans ((congrArg Neg.neg hn).trans (neg_neg _))⟩,
        ⟨ι₀, φ₀, hcomp₀, hn⟩⟩
  have hφPos_α : φPos αE = (Real.sqrt 2 : ℂ) :=
    (RingHom.congr_fun hφPos_comp α).trans (congrArg Complex.ofReal hιPos_α)
  have hφNeg_α : φNeg αE = -(Real.sqrt 2 : ℂ) :=
    (RingHom.congr_fun hφNeg_comp α).trans ((congrArg Complex.ofReal hιNeg_α).trans
      (Complex.ofReal_neg _))
  have hpos_at : H8.IsPosDefAt φPos := fun x hx ↦ by
    have hu1_val : algebraMap (𝓞 E8) E8 u1 = 1 + αE := rfl
    rw [diagUnitCMHermitianSpace_form, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, map_one, one_mul, hu1_val,
      map_add, map_mul, hφPos_α, cm_complexEmbedding_conj hσ8_ne φPos (x 0),
      cm_complexEmbedding_conj hσ8_ne φPos (x 1), RCLike.star_def,
      mul_assoc (1 + (Real.sqrt 2 : ℂ)), Complex.mul_conj', ← Complex.ofReal_pow]
    rw [show (((‖φPos (x 0)‖ ^ 2 : ℝ) : ℂ) +
        (1 + (Real.sqrt 2 : ℂ)) * ((‖φPos (x 1)‖ ^ 2 : ℝ) : ℂ)).re =
        ‖φPos (x 0)‖ ^ 2 + (1 + Real.sqrt 2) * ‖φPos (x 1)‖ ^ 2 by norm_cast]
    have h1s2 : 0 < 1 + Real.sqrt 2 := by positivity
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext <| Fin.forall_fin_two.mpr ⟨hx0, h1⟩)
      nlinarith [sq_nonneg ‖φPos (x 0)‖, sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero φPos).mpr
        hx1))]
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero φPos).mpr hx0)),
        mul_nonneg h1s2.le (sq_nonneg ‖φPos (x 1)‖)]
  have hnot_tot : ¬ H8.IsTotallyPosDef := fun ⟨_, hall⟩ ↦ by
    have hp := hall ιNeg φNeg hφNeg_comp ![0, 1] (fun h0 ↦ one_ne_zero (congrFun h0 1))
    have hu1_val : algebraMap (𝓞 E8) E8 u1 = 1 + αE := rfl
    rw [diagUnitCMHermitianSpace_form, Fin.sum_univ_two] at hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, map_one, map_zero,
      mul_zero, mul_one, zero_add, hu1_val, map_add, hφNeg_α] at hp
    have hre : (1 + -(Real.sqrt 2 : ℂ)).re = 1 - Real.sqrt 2 := by
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
      ring
    linarith [hre, show (1 : ℝ) < Real.sqrt 2 from
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]
  let pell : (Fin 2 → E8) ≃ₗ[E8] (Fin 2 → E8) :=
    { toFun := fun x ↦ ![(1 - αE) * x 0 - αE * x 1, (2 - αE) * x 0 + (1 - αE) * x 1]
      invFun := fun x ↦ ![(1 - αE) * x 0 + αE * x 1, (-2 + αE) * x 0 + (1 - αE) * x 1]
      map_add' := fun x y ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        simp only [Pi.add_apply, Matrix.cons_val_zero]
        ring, by
        simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring⟩
      map_smul' := fun c x ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero]
        ring, by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        ring⟩
      left_inv := fun x ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring, by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
      right_inv := fun x ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring, by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩ }
  let pellAut : CMLatticeAut H8 (stdOELattice E8 2) := ⟨pell, by
      rw [mem_cmLatticeAut_iff]
      refine ⟨fun x y ↦ ?_, fun v ↦ ⟨fun hpv ↦ ?_, fun hv ↦ ?_⟩⟩
      · have hu1_val : algebraMap (𝓞 E8) E8 u1 = 1 + αE := rfl
        rw [diagUnitCMHermitianSpace_form, diagUnitCMHermitianSpace_form,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [pell, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [Units.val_one, map_one, one_mul, hu1_val, map_add, map_sub, map_mul,
          map_ofNat, hσαE]
        linear_combination ((αE - 2) * x 0 * σ8 (y 0) - (1 - αE) * x 1 * σ8 (y 0) -
          (1 - αE) * x 0 * σ8 (y 1) + αE * x 1 * σ8 (y 1)) * hαE_sq
      · obtain ⟨c0, hc0⟩ := hpv 0
        obtain ⟨c1, hc1⟩ := hpv 1
        have hαOE : algebraMap (𝓞 E8) E8 αOE = αE := rfl
        rw [← pell.symm_apply_apply v]
        exact Fin.forall_fin_two.mpr
          ⟨⟨(1 - αOE) * c0 + αOE * c1, by simp [pell, hc0, hc1, hαOE]⟩,
           ⟨(-2 + αOE) * c0 + (1 - αOE) * c1, by simp [pell, hc0, hc1, hαOE, map_ofNat]⟩⟩
      · obtain ⟨c0, hc0⟩ := hv 0
        obtain ⟨c1, hc1⟩ := hv 1
        have hαOE : algebraMap (𝓞 E8) E8 αOE = αE := rfl
        exact Fin.forall_fin_two.mpr
          ⟨⟨(1 - αOE) * c0 - αOE * c1, by simp [pell, hc0, hc1, hαOE]⟩,
           ⟨(2 - αOE) * c0 + (1 - αOE) * c1, by simp [pell, hc0, hc1, hαOE, map_ofNat]⟩⟩⟩
  let seq : ℕ → F8 × F8 :=
    Nat.rec (1, 0) fun _ ab ↦ ((1 - α) * ab.1 - α * ab.2, (2 - α) * ab.1 + (1 - α) * ab.2)
  have hα_coe : αE = algebraMap F8 E8 α := rfl
  have hseq_eval : ∀ n : ℕ, (pellAut ^ n).1 ![1, 0] =
      ![algebraMap F8 E8 (seq n).1, algebraMap F8 E8 (seq n).2] := fun n ↦ by
    induction n with
    | zero => exact funext <| Fin.forall_fin_two.mpr ⟨by simp [seq], by simp [seq]⟩
    | succ n ih =>
      rw [pow_succ']
      change pellAut.1 ((pellAut ^ n).1 ![1, 0]) = _
      rw [ih]
      exact funext <| Fin.forall_fin_two.mpr ⟨by simp [pellAut, pell, seq, hα_coe],
        by simp [pellAut, pell, seq, hα_coe, map_ofNat]⟩
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hseq_step1 : ∀ n : ℕ,
      ιNeg (seq (n + 1)).1 = (1 + Real.sqrt 2) * ιNeg (seq n).1 + Real.sqrt 2 * ιNeg (seq n).2 :=
    fun n ↦ by
      change ιNeg ((1 - α) * (seq n).1 - α * (seq n).2) = _
      simp only [map_sub, map_mul, map_one, hιNeg_α]
      ring
  have hseq_bounds : ∀ n : ℕ, 1 ≤ ιNeg (seq n).1 ∧ 0 ≤ ιNeg (seq n).2 := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have h2 : ιNeg (seq (n + 1)).2 =
          (2 + Real.sqrt 2) * ιNeg (seq n).1 + (1 + Real.sqrt 2) * ιNeg (seq n).2 := by
        change ιNeg ((2 - α) * (seq n).1 + (1 - α) * (seq n).2) = _
        simp only [map_add, map_sub, map_mul, map_one, map_ofNat, hιNeg_α]
        ring
      rw [hseq_step1 n, h2]
      exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩
  have hseq_strict : StrictMono (fun n : ℕ ↦ ιNeg (seq n).1) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      obtain ⟨ha, hb⟩ := hseq_bounds n
      rw [hseq_step1 n]
      nlinarith
  refine ⟨H8, ⟨ιPos, φPos, hφPos_comp, hpos_at⟩, hnot_tot, hfull, hsd,
    Infinite.of_injective (fun n : ℕ ↦ pellAut ^ n) fun m n hmn ↦ ?_⟩
  have h0 := congrFun (congrArg (fun g : CMLatticeAut _ _ ↦ g.1 ![1, 0]) hmn) 0
  rw [hseq_eval m, hseq_eval n] at h0
  exact hseq_strict.injective (congrArg ιNeg ((algebraMap F8 E8).injective h0))
end SharpnessCounterexample
end PaperLib.UnitaryShimura
