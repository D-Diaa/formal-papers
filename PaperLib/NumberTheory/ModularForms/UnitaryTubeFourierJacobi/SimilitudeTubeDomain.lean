module

public import PaperLib.Geometry.BoundedSymmetricDomain.HermitianHalfSpace
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import PaperLib.NumberTheory.NumberField.CMField
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# CM Unitary Similitude Groups, `GU^+(n, n)` Actions, and Compact Stabilizers

This module extends the canonical unitary similitude groups (`UnitarySimilitude.GU`,
`UnitarySimilitude.U`) and the Type I Hermitian upper half-space (`Matrix.HermitianUpperHalfSpace`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **CM quadratic extensions and base change**: star-ring homomorphisms attached to complex
   embeddings of a CM field `K`, rationality of `UnitarySimilitude.similitude` in the maximal
   totally real subfield `K⁺`, and the positive-similitude subgroup
   `PaperLib.UnitarySimilitude.GUPos`.
2. **`GU^+(n, n)` action on `H_n` and denominator invertibility**: proof that `C Z + D`,
   `conj(C) Z^T + conj(D)`, and `conj(C) Z^H + conj(D)` are all invertible for every `Z ∈ H_n`,
   the positivity transformation law `(2i)⁻¹(g⟨Z⟩ - g⟨Z⟩^H) = ν(g) (μ^H)⁻¹ Im_H(Z) μ⁻¹`, and the
   bundled group action on `Matrix.HermitianUpperHalfSpace I`.
3. **Exact transitivity and compact stabilizer `U(n) × U(n)`**: transitivity of both `U(J_n)` and
   `GU^+(J_n)` on `Matrix.HermitianUpperHalfSpace I` via Hermitian positive-definite square roots,
   an explicit group isomorphism identifying `MulAction.stabilizer (U (Matrix.J I ℂ)) imagOne` with
   `Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ`, and compactness of the stabilizer.

## Main definitions

* `PaperLib.UnitarySimilitude.cmStarRingHom`, `PaperLib.UnitarySimilitude.cmGUMap`:
  star-algebra embedding and base-change homomorphism on `GU` for a CM number field.
* `PaperLib.UnitarySimilitude.GUPos`, `PaperLib.UnitarySimilitude.similitudeReal`,
  `PaperLib.UnitarySimilitude.uToGUPos`: positive-similitude subgroup `GU^+(J)`, positive real
  multiplier character, and inclusion `U J →* GUPos J`.
* `PaperLib.UnitarySimilitude.hermitianMu`, `PaperLib.UnitarySimilitude.hermitianLambda`,
  `PaperLib.UnitarySimilitude.hermitianConjDenom`: canonical denominator matrices on `H_n`.
* `PaperLib.UnitarySimilitude.hermitianGUPosAct`,
  `PaperLib.UnitarySimilitude.hermitianTransitivityElem`,
  `PaperLib.UnitarySimilitude.stabilizerImagOneMulEquivUnitaryProd`: transitive `GU^+(J_n)`
  action on `H_n` and compact stabilizer isomorphism `K_∞ ≃* U(n) × U(n)`.

## Main results

* `PaperLib.UnitarySimilitude.similitude_mem_maximalRealSubfield`,
  `PaperLib.UnitarySimilitude.im_complexEmbedding_similitude`: rationality of CM similitude
  multipliers in the maximal totally real subfield `K⁺`.
* `PaperLib.UnitarySimilitude.isUnit_hermitianMu_of_pos_similitude`,
  `PaperLib.UnitarySimilitude.isUnit_hermitianLambda_of_pos_similitude`,
  `PaperLib.UnitarySimilitude.isUnit_hermitianConjDenom_of_pos_similitude`: invertibility of all
  three canonical automorphy denominators on `H_n`.
* `PaperLib.UnitarySimilitude.hermitianIm_splitUnitaryAct_of_pos_similitude`,
  `PaperLib.UnitarySimilitude.isHermitianUpperHalf_splitUnitaryAct_of_pos_similitude`:
  positivity transformation law and domain preservation.
* `PaperLib.UnitarySimilitude.instIsPretransitiveUHermitianUpperHalfSpace`,
  `PaperLib.UnitarySimilitude.instIsPretransitiveGUPosHermitianUpperHalfSpace`,
  `PaperLib.UnitarySimilitude.isCompact_stabilizer_imagOne`: transitivity and compactness of the
  maximal compact stabilizer.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS (1997), ISBN 0-8218-0574-6.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs 82, AMS (2000), ISBN 0-8218-2671-9.
* M. Harris, J.-S. Li, and C. M. Skinner, *p-adic L-functions for unitary Shimura varieties I*,
  Doc. Math. Extra Vol. Coates (2006), 393–464.

## Tags

unitary similitude group, CM field, Hermitian upper half-space, compact stabilizer
-/

public section

open Matrix UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder NumberField

namespace PaperLib.UnitarySimilitude

section HermitianTranspose

variable {I : Type*}

/-- The Hermitian imaginary part of `Zᵀ` equals the entrywise conjugate of `Z.hermitianIm`. -/
theorem hermitianIm_transpose (Z : Matrix I I ℂ) :
    Zᵀ.hermitianIm = Z.hermitianIm.map (starRingEnd ℂ) := by
  ext i j
  simp only [hermitianIm_apply, transpose_apply, map_apply, map_mul, map_inv₀, map_sub,
    Complex.star_def, Complex.conj_I, map_ofNat, Complex.conj_conj]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2i]; ring

private lemma isHermitian_map_conj {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (A.map (starRingEnd ℂ)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_conj]
  simpa [conjTranspose_apply, Complex.star_def] using (congrFun (congrFun hA.eq j) i).symm

private lemma map_conj_quad_finsupp (A : Matrix I I ℂ) (x : I →₀ ℂ) :
    ((x.mapRange (starRingEnd ℂ) (map_zero _)).sum fun i xi ↦
        (x.mapRange (starRingEnd ℂ) (map_zero _)).sum fun j xj ↦
          star xi * (A.map (starRingEnd ℂ)) i j * xj) =
      star (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) := by
  have hinner : ∀ i : I, ∀ xi : ℂ,
      (x.mapRange (starRingEnd ℂ) (map_zero _)).sum
        (fun j xj ↦ star xi * (A.map (starRingEnd ℂ)) i j * xj) =
        x.sum (fun j xj ↦ star xi * (A.map (starRingEnd ℂ)) i j * starRingEnd ℂ xj) :=
    fun _ _ ↦ Finsupp.sum_mapRange_index (fun _ ↦ by simp)
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp [Finsupp.sum])]
  simp only [hinner]
  simp only [Complex.star_def, Matrix.map_apply, Finsupp.sum, map_sum, map_mul, Complex.conj_conj]

private lemma pos_star_iff {z : ℂ} : 0 < star z ↔ 0 < z := by
  nth_rw 1 [RCLike.pos_iff]
  nth_rw 2 [RCLike.pos_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_eq_zero]

/-- Entrywise complex conjugation preserves and reflects Hermitian positive definiteness. -/
theorem posDef_map_conj_iff {H : Matrix I I ℂ} :
    (H.map (starRingEnd ℂ)).PosDef ↔ H.PosDef := by
  have hid : ∀ A : Matrix I I ℂ, (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
    intro A; ext i j; simp
  have hmap_ne : ∀ {x : I →₀ ℂ}, x ≠ 0 → x.mapRange (starRingEnd ℂ) (map_zero _) ≠ 0 := by
    intro x hx h0; apply hx; ext i
    exact (map_eq_zero (starRingEnd ℂ)).mp (congrFun (congrArg DFunLike.coe h0) i)
  constructor
  · intro hHc
    refine ⟨by simpa [hid] using isHermitian_map_conj hHc.1, fun x hx ↦ ?_⟩
    have hpos := hHc.2 (hmap_ne hx); rw [map_conj_quad_finsupp H x] at hpos
    exact pos_star_iff.mp hpos
  · intro hH
    refine ⟨isHermitian_map_conj hH.1, fun x hx ↦ ?_⟩
    let xc : I →₀ ℂ := x.mapRange (starRingEnd ℂ) (map_zero _)
    have hxc_xc : xc.mapRange (starRingEnd ℂ) (map_zero _) = x := by ext i; simp [xc]
    have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (H.map (starRingEnd ℂ)) i j * xj) =
        star (xc.sum fun i xi ↦ xc.sum fun j xj ↦ star xi * H i j * xj) := by
      have h := map_conj_quad_finsupp H xc
      rw [hxc_xc] at h
      exact h
    rw [heq]; exact pos_star_iff.mpr (hH.2 (hmap_ne hx))

/-- Transposition preserves and reflects membership in the Type I Hermitian upper half-space. -/
theorem isHermitianUpperHalf_transpose_iff {Z : Matrix I I ℂ} :
    Zᵀ.IsHermitianUpperHalf ↔ Z.IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, isHermitianUpperHalf_iff, hermitianIm_transpose,
    posDef_map_conj_iff]

end HermitianTranspose

/-! ### 1. CM Quadratic Extensions, Base Change, and Positive-Similitude Subgroups -/

section CMExtension

/-- Complex embedding of a CM number field packaged as a `ℚ`-star-algebra homomorphism
`K →⋆ₐ[ℚ] ℂ` via `NumberField.IsCMField.complexEmbedding_complexConj`. -/
noncomputable def cmStarRingHom {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]
    [NumberField.IsCMField K] (φ : K →+* ℂ) : K →⋆ₐ[ℚ] ℂ where
  toAlgHom := φ.toRatAlgHom
  map_star' x := NumberField.IsCMField.complexEmbedding_complexConj K φ x

theorem cmStarRingHom_def {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]
    [NumberField.IsCMField K] (φ : K →+* ℂ) :
    (cmStarRingHom φ : K →+* ℂ) = φ := by
  ext x; rfl

@[simp, grind =]
theorem cmStarRingHom_apply {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]
    [NumberField.IsCMField K] (φ : K →+* ℂ) (x : K) :
    cmStarRingHom φ x = φ x := by rfl

/-- For any CM field `K` and any `g : GU J`, the similitude multiplier `similitude J g` lies in
the maximal totally real subfield `K⁺ = NumberField.maximalRealSubfield K`. -/
theorem similitude_mem_maximalRealSubfield {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (J : Matrix n n K) [HasFaithfulSMulForm J] (g : GU J) :
    (similitude J g : K) ∈ NumberField.maximalRealSubfield K := by
  rw [← NumberField.IsCMField.complexConj_eq_self_iff K]; exact star_similitude g

/-- The similitude multiplier of `g : GU J` over a CM field `K` lifts to a unit of `K⁺`. -/
theorem exists_unit_maximalRealSubfield_similitude {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (J : Matrix n n K) [HasFaithfulSMulForm J] (g : GU J) :
    ∃ ν : (NumberField.maximalRealSubfield K)ˣ,
      algebraMap (NumberField.maximalRealSubfield K) K ν = (similitude J g : K) := by
  let νval : NumberField.maximalRealSubfield K :=
    ⟨(similitude J g : K), similitude_mem_maximalRealSubfield J g⟩
  exact ⟨Units.mk0 νval (fun h0 ↦ (similitude J g).ne_zero (congrArg Subtype.val h0)), rfl⟩

/-- Under any complex embedding `φ : K →+* ℂ` of a CM field `K`, the similitude multiplier
`φ (similitude J g)` is purely real (`im = 0`). -/
@[simp]
theorem im_complexEmbedding_similitude {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (J : Matrix n n K) [HasFaithfulSMulForm J] (φ : K →+* ℂ) (g : GU J) :
    (φ (similitude J g : K)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star (cmStarRingHom φ (similitude J g : K)) = cmStarRingHom φ (similitude J g : K)
  rw [← map_star, star_similitude]

/-- Base change of `GU J` along a complex embedding `φ : K →+* ℂ` of a CM field `K`. -/
noncomputable def cmGUMap {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (φ : K →+* ℂ) (J : Matrix n n K) : GU J →* GU (J.map φ) where
  toFun g := ⟨(GU.map (cmStarRingHom φ) J g).1, by
    have hmap : J.map ⇑(cmStarRingHom φ) = J.map φ := by ext i j; rfl
    rw [← hmap]; exact (GU.map (cmStarRingHom φ) J g).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

@[simp, grind =]
theorem coe_cmGUMap {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]
    (φ : K →+* ℂ) (J : Matrix n n K) (g : GU J) :
    ((cmGUMap φ J g).1 : Matrix n n ℂ) = (g.1 : Matrix n n K).map φ := by
  change ((GU.map (cmStarRingHom φ) J g).1 : Matrix n n ℂ) = _
  rw [GU.coe_map]
  rfl

end CMExtension

section SkewInvolutiveAndGUPos

/-- Faithful scalar multiplication for `Matrix.J n R` when `n` is nonempty. -/
instance instHasFaithfulSMulFormJ {n R : Type*} [DecidableEq n] [Nonempty n] [CommRing R] :
    HasFaithfulSMulForm (Matrix.J n R) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine HasFaithfulSMulForm.of_exists_isUnit_entry ⟨Sum.inr i₀, Sum.inl i₀, ?_⟩
  simp [Matrix.J]

/-- For a skew-involutive form (`J * J = -1`), left and right unitary similitude conditions
`g * J * gᴴ = μ • J` and `gᴴ * J * g = μ • J` are equivalent for every `g : GL m R` and
`μ : Rˣ`. -/
theorem isUnitarySimilitude_iff_conjTranspose_mul_mul {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {J : Matrix m m R} (hJ : J * J = -1) {g : GL m R} {μ : Rˣ} :
    IsUnitarySimilitude J (g : Matrix m m R) (μ : R) ↔
      (g : Matrix m m R)ᴴ * J * (g : Matrix m m R) = (μ : R) • J := by
  have hg_inv_mul : ((g⁻¹ : GL m R) : Matrix m m R) * (g : Matrix m m R) = 1 := Units.inv_mul g
  have hg_mul_inv : (g : Matrix m m R) * ((g⁻¹ : GL m R) : Matrix m m R) = 1 := Units.mul_inv g
  constructor
  · intro hg
    rw [isUnitarySimilitude_iff] at hg
    have h1 : (g : Matrix m m R) * (J * (g : Matrix m m R)ᴴ * J) = -((μ : R) • 1) := by
      calc (g : Matrix m m R) * (J * (g : Matrix m m R)ᴴ * J)
          = ((g : Matrix m m R) * J * (g : Matrix m m R)ᴴ) * J := by
              simp only [Matrix.mul_assoc]
        _ = ((μ : R) • J) * J := by rw [hg]
        _ = -((μ : R) • 1) := by rw [Matrix.smul_mul, hJ, smul_neg]
    have h2 : J * (g : Matrix m m R)ᴴ * J * (g : Matrix m m R) = -((μ : R) • 1) := by
      calc J * (g : Matrix m m R)ᴴ * J * (g : Matrix m m R)
          = ((g⁻¹ : GL m R) : Matrix m m R) *
              ((g : Matrix m m R) * (J * (g : Matrix m m R)ᴴ * J)) * (g : Matrix m m R) := by
              simp only [← Matrix.mul_assoc, hg_inv_mul, Matrix.one_mul]
        _ = -((μ : R) • (1 : Matrix m m R)) := by
              rw [h1]
              calc ((g⁻¹ : GL m R) : Matrix m m R) * (-((μ : R) • (1 : Matrix m m R))) *
                    (g : Matrix m m R)
                  = -((μ : R) • (((g⁻¹ : GL m R) : Matrix m m R) * (g : Matrix m m R))) := by
                      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
                        Matrix.mul_one]
                _ = -((μ : R) • 1) := by rw [hg_inv_mul]
    calc (g : Matrix m m R)ᴴ * J * (g : Matrix m m R)
        = (-J) * (J * (g : Matrix m m R)ᴴ * J * (g : Matrix m m R)) := by
            simp only [Matrix.neg_mul, ← Matrix.mul_assoc, hJ, neg_neg, Matrix.one_mul]
      _ = (μ : R) • J := by rw [h2]; simp
  · intro hg
    rw [isUnitarySimilitude_iff]
    have h1 : (J * (g : Matrix m m R)ᴴ * J) * (g : Matrix m m R) = -((μ : R) • 1) := by
      calc (J * (g : Matrix m m R)ᴴ * J) * (g : Matrix m m R)
          = J * ((g : Matrix m m R)ᴴ * J * (g : Matrix m m R)) := by
              simp only [Matrix.mul_assoc]
        _ = J * ((μ : R) • J) := by rw [hg]
        _ = -((μ : R) • 1) := by rw [Matrix.mul_smul, hJ, smul_neg]
    have h2 : (g : Matrix m m R) * J * (g : Matrix m m R)ᴴ * J = -((μ : R) • 1) := by
      calc (g : Matrix m m R) * J * (g : Matrix m m R)ᴴ * J
          = ((g : Matrix m m R) * ((J * (g : Matrix m m R)ᴴ * J) * (g : Matrix m m R))) *
              ((g⁻¹ : GL m R) : Matrix m m R) := by
              simp only [Matrix.mul_assoc, hg_mul_inv, Matrix.mul_one]
        _ = -((μ : R) • (1 : Matrix m m R)) := by
              rw [h1]
              calc (g : Matrix m m R) * (-((μ : R) • (1 : Matrix m m R))) *
                    ((g⁻¹ : GL m R) : Matrix m m R)
                  = -((μ : R) • ((g : Matrix m m R) * ((g⁻¹ : GL m R) : Matrix m m R))) := by
                      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
                        Matrix.mul_one]
                _ = -((μ : R) • 1) := by rw [hg_mul_inv]
    calc (g : Matrix m m R) * J * (g : Matrix m m R)ᴴ
        = ((g : Matrix m m R) * J * (g : Matrix m m R)ᴴ * J) * (-J) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc, hJ, neg_neg, Matrix.mul_one]
      _ = (μ : R) • J := by rw [h2]; simp

/-- Membership in `U (Matrix.J n R)` agrees with `PaperLib.Matrix.IsSplitSkewUnitary`. -/
theorem mem_U_J_iff_isSplitSkewUnitary {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] {g : GL (n ⊕ n) R} :
    g ∈ U (Matrix.J n R) ↔
      PaperLib.Matrix.IsSplitSkewUnitary (g : Matrix (n ⊕ n) (n ⊕ n) R) := by
  rw [mem_U_iff]
  have hiff := isUnitarySimilitude_iff_conjTranspose_mul_mul (J_squared n R) (g := g) (μ := 1)
  rw [isUnitarySimilitude_iff, Units.val_one, one_smul] at hiff
  rw [hiff, PaperLib.Matrix.isSplitSkewUnitary_iff]

/-- Every element `g : GU (Matrix.J n R)` satisfies `gᴴ * J_n * g = similitude J_n g • J_n`. -/
theorem conjTranspose_mul_J_mul_of_mem_GU {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] [Nonempty n] (g : GU (Matrix.J n R)) :
    (g.1 : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ * Matrix.J n R * (g.1 : Matrix (n ⊕ n) (n ⊕ n) R) =
      (similitude (Matrix.J n R) g : R) • Matrix.J n R :=
  (isUnitarySimilitude_iff_conjTranspose_mul_mul (J_squared n R)).mp (by
    rw [isUnitarySimilitude_iff]; exact mul_form_mul_conjTranspose g)

end SkewInvolutiveAndGUPos

section GUPosComplex

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The subgroup `GU^+(J) ≤ GU(J)` of complex unitary similitudes with strictly positive real
similitude multiplier `ν(g) ∈ ℝ_{> 0}`. -/
def GUPos (J : Matrix m m ℂ) [HasFaithfulSMulForm J] : Subgroup (GU J) where
  carrier := {g | 0 < (similitude J g : ℂ).re}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha_im : (similitude J a : ℂ).im = 0 := Complex.conj_eq_iff_im.mp (star_similitude a)
    have hb_im : (similitude J b : ℂ).im = 0 := Complex.conj_eq_iff_im.mp (star_similitude b)
    change 0 < (similitude J (a * b) : ℂ).re
    rw [similitude_mul, Units.val_mul, Complex.mul_re, ha_im, hb_im, mul_zero, sub_zero]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    have ha_eq : (similitude J a : ℂ) = ((similitude J a : ℂ).re : ℂ) :=
      Complex.ext rfl (Complex.conj_eq_iff_im.mp (star_similitude a))
    change 0 < (similitude J a⁻¹ : ℂ).re
    rw [similitude_inv, Units.val_inv_eq_inv_val, ha_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr ha

theorem GUPos_def (J : Matrix m m ℂ) [HasFaithfulSMulForm J] :
    (GUPos J : Set (GU J)) = {g | 0 < (similitude J g : ℂ).re} := by rfl

@[simp, grind =]
theorem mem_GUPos_iff {J : Matrix m m ℂ} [HasFaithfulSMulForm J] {g : GU J} :
    g ∈ GUPos J ↔ 0 < (similitude J g : ℂ).re := Iff.rfl

/-- Real positive similitude character `ν(g) ∈ ℝ_{> 0}` on `GUPos J`. -/
noncomputable def similitudeReal {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : GUPos J) : ℝ :=
  (similitude J g.1 : ℂ).re

theorem similitudeReal_def {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : GUPos J) :
    similitudeReal g = (similitude J g.1 : ℂ).re := by rfl

theorem similitudeReal_pos {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : GUPos J) :
    0 < similitudeReal g := g.2

@[simp]
theorem ofReal_similitudeReal {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : GUPos J) :
    ((similitudeReal g : ℝ) : ℂ) = (similitude J g.1 : ℂ) :=
  Complex.ext rfl (Complex.conj_eq_iff_im.mp (star_similitude g.1)).symm

@[simp]
theorem similitudeReal_one {J : Matrix m m ℂ} [HasFaithfulSMulForm J] :
    similitudeReal (1 : GUPos J) = 1 := by simp [similitudeReal]

@[simp]
theorem similitudeReal_mul {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g₁ g₂ : GUPos J) :
    similitudeReal (g₁ * g₂) = similitudeReal g₁ * similitudeReal g₂ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_similitudeReal, ofReal_similitudeReal, ofReal_similitudeReal]
  simp [Subgroup.coe_mul]

@[simp]
theorem similitudeReal_inv {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : GUPos J) :
    similitudeReal g⁻¹ = (similitudeReal g)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv, ofReal_similitudeReal, ofReal_similitudeReal]; simp

/-- Canonical inclusion homomorphism `U J →* GUPos J` (elements with similitude `1 > 0`). -/
def uToGUPos (J : Matrix m m ℂ) [HasFaithfulSMulForm J] : U J →* GUPos J where
  toFun g := ⟨⟨g.1, U_le_GU J g.2⟩, by
    have h1 : similitude J ⟨g.1, U_le_GU J g.2⟩ = 1 :=
      (similitude_eq_iff _ 1).mpr (by simpa using mem_U_iff.mp g.2)
    rw [mem_GUPos_iff, h1]; simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_uToGUPos {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : U J) :
    ((uToGUPos J g).1.1 : Matrix m m ℂ) = (g.1 : Matrix m m ℂ) := by rfl

@[simp]
theorem similitudeReal_uToGUPos {J : Matrix m m ℂ} [HasFaithfulSMulForm J] (g : U J) :
    similitudeReal (uToGUPos J g) = 1 := by
  have h1 : similitude J (uToGUPos J g).1 = 1 :=
    (similitude_eq_iff _ 1).mpr (by simpa using mem_U_iff.mp g.2)
  simp [similitudeReal, h1]

theorem uToGUPos_injective (J : Matrix m m ℂ) [HasFaithfulSMulForm J] :
    Function.Injective (uToGUPos J) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : GUPos J ↦ x.1.1) h)

end GUPosComplex

/-! ### 2. `GU^+(n, n)` Action on `H_n` and All Three Denominator Invertibilities -/

section HermitianTubeAction

variable {I : Type*} [Fintype I]

/-- Second canonical automorphy factor `μ(g, Z) = C Z + D ∈ M_I(ℂ)` for a `(I ⊕ I) × (I ⊕ I)`
block matrix `g = fromBlocks A B C D`. -/
def hermitianMu (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  g.toBlocks₂₁ * Z + g.toBlocks₂₂

theorem hermitianMu_def (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) :
    hermitianMu g Z = g.toBlocks₂₁ * Z + g.toBlocks₂₂ := by rfl

@[simp, grind =]
theorem hermitianMu_fromBlocks (A B C D Z : Matrix I I ℂ) :
    hermitianMu (Matrix.fromBlocks A B C D) Z = C * Z + D := by rfl

@[simp]
theorem hermitianMu_one [DecidableEq I] (Z : Matrix I I ℂ) :
    hermitianMu (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) Z = 1 := by
  rw [← Matrix.fromBlocks_one (l := I) (m := I), hermitianMu_fromBlocks,
    Matrix.zero_mul, zero_add]

/-- First canonical automorphy factor `λ(g, Z) = conj(C) Z^T + conj(D) = (C Z^H + D).map conj`
in `M_I(ℂ)`. -/
def hermitianLambda (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  (g.toBlocks₂₁ * Zᴴ + g.toBlocks₂₂).map (starRingEnd ℂ)

theorem hermitianLambda_def (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) :
    hermitianLambda g Z = (g.toBlocks₂₁ * Zᴴ + g.toBlocks₂₂).map (starRingEnd ℂ) := by rfl

/-- Coordinate formula `λ(g, Z) = conj(C) * Zᵀ + conj(D)`. -/
theorem hermitianLambda_eq_conj_mul_transpose_add (g : Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (Z : Matrix I I ℂ) :
    hermitianLambda g Z =
      g.toBlocks₂₁.map (starRingEnd ℂ) * Zᵀ + g.toBlocks₂₂.map (starRingEnd ℂ) := by
  rw [hermitianLambda_def]; ext i j; simp [Matrix.mul_apply, conjTranspose_apply]

@[simp, grind =]
theorem hermitianLambda_fromBlocks (A B C D Z : Matrix I I ℂ) :
    hermitianLambda (Matrix.fromBlocks A B C D) Z =
      C.map (starRingEnd ℂ) * Zᵀ + D.map (starRingEnd ℂ) := by
  rw [hermitianLambda_eq_conj_mul_transpose_add]; simp

@[simp]
theorem hermitianLambda_one [DecidableEq I] (Z : Matrix I I ℂ) :
    hermitianLambda (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) Z = 1 := by
  rw [hermitianLambda_def]; ext i j
  simp only [toBlocks₂₁, toBlocks₂₂, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Conjugate-transpose denominator `conj(C) * Z^H + conj(D) = (C * Z^T + D).map conj`. -/
def hermitianConjDenom (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  g.toBlocks₂₁.map (starRingEnd ℂ) * Zᴴ + g.toBlocks₂₂.map (starRingEnd ℂ)

theorem hermitianConjDenom_eq_map_conj (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Z : Matrix I I ℂ) :
    hermitianConjDenom g Z = (g.toBlocks₂₁ * Zᵀ + g.toBlocks₂₂).map (starRingEnd ℂ) := by
  rw [hermitianConjDenom]; ext i j; simp [Matrix.mul_apply, conjTranspose_apply]

variable [DecidableEq I]

private lemma similitude_J_block_relations {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℂ}
    (hg : gᴴ * Matrix.J I ℂ * g = ν • Matrix.J I ℂ) :
    let A := g.toBlocks₁₁; let B := g.toBlocks₁₂
    let C := g.toBlocks₂₁; let D := g.toBlocks₂₂
    Cᴴ * A = Aᴴ * C ∧ Dᴴ * B = Bᴴ * D ∧ Aᴴ * D - Cᴴ * B = ν • 1 ∧ Dᴴ * A - Bᴴ * C = ν • 1 := by
  have hg' : (Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂)ᴴ *
      Matrix.J I ℂ * Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂ =
      ν • Matrix.J I ℂ := by rwa [g.fromBlocks_toBlocks]
  rw [Matrix.fromBlocks_conjTranspose, Matrix.J, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at hg'
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero, Matrix.neg_mul,
    ← sub_eq_add_neg, smul_zero, smul_neg, Matrix.fromBlocks_inj] at hg'
  rcases hg' with ⟨h1, h2, h3, h4⟩
  refine ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h4, ?_, h3⟩
  rw [← neg_sub (g.toBlocks₂₁ᴴ * g.toBlocks₁₂), h2, neg_neg]

/-- Fundamental sesquilinear identity for unitary similitudes of `J_n`:
`(C Z + D)^H (A Z + B) - (A Z + B)^H (C Z + D) = ν • (2i • Z.hermitianIm)`. -/
theorem hermitianMu_conjTranspose_mul_numer_sub {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℂ}
    (hg : gᴴ * Matrix.J I ℂ * g = ν • Matrix.J I ℂ) (Z : Matrix I I ℂ) :
    (hermitianMu g Z)ᴴ * (g.toBlocks₁₁ * Z + g.toBlocks₁₂) -
        (g.toBlocks₁₁ * Z + g.toBlocks₁₂)ᴴ * hermitianMu g Z =
      ν • ((2 * Complex.I) • Z.hermitianIm) := by
  obtain ⟨hCA, hDB, hAD, hDA⟩ := similitude_J_block_relations hg
  set A := g.toBlocks₁₁; set B := g.toBlocks₁₂; set C := g.toBlocks₂₁; set D := g.toBlocks₂₂
  have hCB : Cᴴ * B - Aᴴ * D = -(ν • 1) := by rw [← neg_sub, hAD]
  calc (C * Z + D)ᴴ * (A * Z + B) - (A * Z + B)ᴴ * (C * Z + D)
      = Zᴴ * (Cᴴ * A - Aᴴ * C) * Z + Zᴴ * (Cᴴ * B - Aᴴ * D) +
          (Dᴴ * A - Bᴴ * C) * Z + (Dᴴ * B - Bᴴ * D) := by
          simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = ν • (Z - Zᴴ) := by
          rw [sub_eq_zero.mpr hCA, sub_eq_zero.mpr hDB, hCB, hDA]
          simp [sub_eq_add_neg, add_comm]
    _ = ν • ((2 * Complex.I) • Z.hermitianIm) := by
          rw [sub_conjTranspose_eq_two_I_smul_hermitianIm Z]

private lemma isUnit_hermitianMu_of_posDef_signed_im {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν sgn : ℝ}
    (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {W : Matrix I I ℂ} (hW : (sgn • W.hermitianIm).PosDef) : IsUnit (hermitianMu g W) := by
  refine mulVec_injective_iff_isUnit.mp fun v₁ v₂ hv ↦ ?_
  by_contra hne
  let P := g.toBlocks₁₁ * W + g.toBlocks₁₂; let Q := hermitianMu g W; let v := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hQv : Q *ᵥ v = 0 := by rw [mulVec_sub, hv, sub_self]
  have hLHS : star v ⬝ᵥ ((Qᴴ * P - Pᴴ * Q) *ᵥ v) = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hQv, mulVec_zero, dotProduct_zero, sub_zero]
    rw [show star v ⬝ᵥ (Qᴴ *ᵥ (P *ᵥ v)) = star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) by
      rw [star_mulVec, dotProduct_mulVec], hQv, star_zero, zero_dotProduct]
  have hid := congrArg (fun M ↦ star v ⬝ᵥ (M *ᵥ v)) (hermitianMu_conjTranspose_mul_numer_sub hg W)
  rw [hLHS, smul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, eq_comm,
    mul_eq_zero_iff_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr hν.ne')
      (mul_ne_zero two_ne_zero Complex.I_ne_zero))] at hid
  have hpos : 0 < (star v ⬝ᵥ ((sgn • W.hermitianIm) *ᵥ v)).re :=
    (RCLike.pos_iff.mp (hW.dotProduct_mulVec_pos hv_ne)).1
  rw [Matrix.smul_mulVec, dotProduct_smul, hid, smul_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility of `μ(g, Z) = C Z + D` for every `g` with `gᴴ J g = ν J` (`ν > 0`) and
`Z ∈ H_n`. -/
theorem isUnit_hermitianMu_of_pos_similitude {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℝ}
    (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) : IsUnit (hermitianMu g Z) :=
  isUnit_hermitianMu_of_posDef_signed_im (sgn := 1) hν hg
    (by rw [one_smul]; exact hZ.posDef_hermitianIm)

/-- Invertibility of `λ(g, Z) = conj(C) Z^T + conj(D)` for every `g` with `gᴴ J g = ν J`
(`ν > 0`) and `Z ∈ H_n`. -/
theorem isUnit_hermitianLambda_of_pos_similitude {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℝ}
    (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) : IsUnit (hermitianLambda g Z) := by
  have hW : ((-1 : ℝ) • Zᴴ.hermitianIm).PosDef := by
    rw [hermitianIm_conjTranspose, neg_one_smul, neg_neg]; exact hZ.posDef_hermitianIm
  rw [hermitianLambda_def]
  exact (RingHom.mapMatrix (starRingEnd ℂ)).isUnit_map
    (isUnit_hermitianMu_of_posDef_signed_im hν hg hW)

/-- Invertibility of `conj(C) Z^H + conj(D)` for every `g` with `gᴴ J g = ν J` (`ν > 0`) and
`Z ∈ H_n`. -/
theorem isUnit_hermitianConjDenom_of_pos_similitude {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℝ}
    (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) : IsUnit (hermitianConjDenom g Z) := by
  rw [hermitianConjDenom_eq_map_conj]
  exact (RingHom.mapMatrix (starRingEnd ℂ)).isUnit_map
    (isUnit_hermitianMu_of_pos_similitude hν hg (isHermitianUpperHalf_transpose_iff.mpr hZ))

/-- Positivity transformation law for `GU^+(n, n)`:
`(2i)⁻¹(g⟨Z⟩ - g⟨Z⟩^H) = ν(g) • (μ(g, Z)⁻¹)^H ((2i)⁻¹(Z - Z^H)) μ(g, Z)⁻¹`. -/
theorem hermitianIm_splitUnitaryAct_of_pos_similitude {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} {ν : ℝ}
    (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) :
    (Matrix.splitUnitaryAct g Z).hermitianIm =
      (ν : ℂ) • (((hermitianMu g Z)⁻¹)ᴴ * Z.hermitianIm * (hermitianMu g Z)⁻¹) := by
  have hU := isUnit_hermitianMu_of_pos_similitude hν hg hZ
  have hdet : IsUnit (hermitianMu g Z).det := (isUnit_iff_isUnit_det _).mp hU
  set P := g.toBlocks₁₁ * Z + g.toBlocks₁₂; set Q := hermitianMu g Z
  have hQ1 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdet
  have hQ2 : (Q⁻¹)ᴴ * Qᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hQ1
  have hdiff : P * Q⁻¹ - (P * Q⁻¹)ᴴ =
      (2 * Complex.I) • ((ν : ℂ) • ((Q⁻¹)ᴴ * Z.hermitianIm * Q⁻¹)) := by
    calc P * Q⁻¹ - (P * Q⁻¹)ᴴ
        = ((Q⁻¹)ᴴ * Qᴴ) * P * Q⁻¹ - (Q⁻¹)ᴴ * Pᴴ * (Q * Q⁻¹) := by
            rw [hQ2, hQ1, Matrix.one_mul, Matrix.mul_one, conjTranspose_mul]
      _ = (Q⁻¹)ᴴ * (Qᴴ * P - Pᴴ * Q) * Q⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Q⁻¹)ᴴ * ((ν : ℂ) • ((2 * Complex.I) • Z.hermitianIm)) * Q⁻¹ := by
            rw [hermitianMu_conjTranspose_mul_numer_sub hg Z]
      _ = (2 * Complex.I) • ((ν : ℂ) • ((Q⁻¹)ᴴ * Z.hermitianIm * Q⁻¹)) := by
            rw [smul_comm (ν : ℂ) (2 * Complex.I), Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul]
  rw [splitUnitaryAct_def, show (g.toBlocks₁₁ * Z + g.toBlocks₁₂) *
      (g.toBlocks₂₁ * Z + g.toBlocks₂₂)⁻¹ = P * Q⁻¹ from rfl,
    hermitianIm_def, hdiff, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

/-- Every element of `GU^+(n, n)` preserves the Hermitian upper half-space `H_n`. -/
theorem isHermitianUpperHalf_splitUnitaryAct_of_pos_similitude {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {ν : ℝ} (hν : 0 < ν) (hg : gᴴ * Matrix.J I ℂ * g = (ν : ℂ) • Matrix.J I ℂ)
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitianUpperHalf) :
    (Matrix.splitUnitaryAct g Z).IsHermitianUpperHalf := by
  have hU_inv : IsUnit (hermitianMu g Z)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr (isUnit_hermitianMu_of_pos_similitude hν hg hZ)
  rw [isHermitianUpperHalf_iff, hermitianIm_splitUnitaryAct_of_pos_similitude hν hg hZ,
    Complex.coe_smul]
  exact (hZ.posDef_hermitianIm.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hU_inv)).smul hν

/-- Bundled fractional-linear action of `GUPos (Matrix.J I ℂ)` on
`Matrix.HermitianUpperHalfSpace I` when `I` is nonempty. -/
noncomputable def hermitianGUPosAct [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) : HermitianUpperHalfSpace I :=
  HermitianUpperHalfSpace.ofIsHermitianUpperHalf <|
    isHermitianUpperHalf_splitUnitaryAct_of_pos_similitude (similitudeReal_pos g)
      (by rw [ofReal_similitudeReal]; exact conjTranspose_mul_J_mul_of_mem_GU g.1)
      Z.isHermitianUpperHalf

/-- Left group action of `GUPos (Matrix.J I ℂ)` on `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable instance instMulActionGUPosHermitianUpperHalfSpace [Nonempty I] :
    MulAction (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) where
  smul := hermitianGUPosAct
  one_smul Z := by
    ext1; change (hermitianGUPosAct 1 Z).val = Z.val
    rw [hermitianGUPosAct, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
    exact Matrix.splitUnitaryAct_one Z.val
  mul_smul g₁ g₂ Z := by
    ext1
    change (hermitianGUPosAct (g₁ * g₂) Z).val = (hermitianGUPosAct g₁ (hermitianGUPosAct g₂ Z)).val
    simp only [hermitianGUPosAct, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
    change Matrix.splitUnitaryAct ((g₁.1.1 : Matrix _ _ ℂ) * (g₂.1.1 : Matrix _ _ ℂ)) Z.val =
      Matrix.splitUnitaryAct (g₁.1.1 : Matrix _ _ ℂ)
        (Matrix.splitUnitaryAct (g₂.1.1 : Matrix _ _ ℂ) Z.val)
    have hg₁ := conjTranspose_mul_J_mul_of_mem_GU g₁.1
    have hg₂ := conjTranspose_mul_J_mul_of_mem_GU g₂.1
    rw [← ofReal_similitudeReal g₁] at hg₁; rw [← ofReal_similitudeReal g₂] at hg₂
    exact Matrix.splitUnitaryAct_mul_of_isUnit
      (isUnit_hermitianMu_of_pos_similitude (similitudeReal_pos g₂) hg₂ Z.isHermitianUpperHalf)
      (isUnit_hermitianMu_of_pos_similitude (similitudeReal_pos g₁) hg₁
        (isHermitianUpperHalf_splitUnitaryAct_of_pos_similitude (similitudeReal_pos g₂) hg₂
          Z.isHermitianUpperHalf))

@[simp, grind =]
theorem val_smul_GUPos [Nonempty I] (g : GUPos (Matrix.J I ℂ))
    (Z : HermitianUpperHalfSpace I) :
    (g • Z).val = Matrix.splitUnitaryAct (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) Z.val := by
  rw [show g • Z = hermitianGUPosAct g Z from rfl, hermitianGUPosAct,
    HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]

/-- Left group action of `U (Matrix.J I ℂ)` on `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable instance instMulActionUHermitianUpperHalfSpace [Nonempty I] :
    MulAction (U (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) where
  smul g Z := uToGUPos (Matrix.J I ℂ) g • Z
  one_smul Z := by
    change uToGUPos (Matrix.J I ℂ) 1 • Z = Z
    rw [map_one, one_smul]
  mul_smul g₁ g₂ Z := by
    change uToGUPos (Matrix.J I ℂ) (g₁ * g₂) • Z =
      uToGUPos (Matrix.J I ℂ) g₁ • (uToGUPos (Matrix.J I ℂ) g₂ • Z)
    rw [map_mul, mul_smul]

@[simp, grind =]
theorem val_smul_U [Nonempty I] (g : U (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    (g • Z).val = Matrix.splitUnitaryAct (g.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) Z.val := by
  rw [show g • Z = uToGUPos (Matrix.J I ℂ) g • Z from rfl, val_smul_GUPos]; rfl

theorem uToGUPos_smul [Nonempty I] (g : U (Matrix.J I ℂ)) (Z : HermitianUpperHalfSpace I) :
    uToGUPos (Matrix.J I ℂ) g • Z = g • Z := by rfl

end HermitianTubeAction

/-! ### 3. Exact Transitivity and Compact Stabilizer `K_∞ ≃* U(I) × U(I)` -/

section CayleyFrame

/-- Cayley diagonalization frame `C_0 = [[i I, -i I], [I, I]]` sending `J_n` to diagonal form
`2i diag(I_n, -I_n)`. -/
def hermitianCayleyFrame (I : Type*) [DecidableEq I] : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (Complex.I • 1) (-Complex.I • 1) 1 1

theorem hermitianCayleyFrame_def (I : Type*) [DecidableEq I] :
    hermitianCayleyFrame I = Matrix.fromBlocks (Complex.I • 1) (-Complex.I • 1) 1 1 := by rfl

/-- Explicit inverse `((2 : ℂ)⁻¹ • [[-i I, I], [i I, I]])` of `hermitianCayleyFrame I`. -/
noncomputable def hermitianCayleyFrameInv (I : Type*) [DecidableEq I] :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  (2 : ℂ)⁻¹ • Matrix.fromBlocks (-Complex.I • 1) 1 (Complex.I • 1) 1

end CayleyFrame

section TransitivityAndStabilizer

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive-definite Hermitian matrix square root `Y^{1/2} ∈ GL I ℂ` via `CFC.sqrt`. -/
noncomputable def posDefSqrtGL {Y : Matrix I I ℂ} (hY : Y.PosDef) : GL I ℂ :=
  (hY.isStrictlyPositive.isUnit_cfcSqrt Y).unit

@[simp]
theorem coe_posDefSqrtGL {Y : Matrix I I ℂ} (hY : Y.PosDef) :
    (posDefSqrtGL hY : Matrix I I ℂ) = CFC.sqrt Y := by rfl

theorem isHermitian_posDefSqrtGL {Y : Matrix I I ℂ} (hY : Y.PosDef) :
    (posDefSqrtGL hY : Matrix I I ℂ).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian

theorem posDefSqrtGL_mul_self {Y : Matrix I I ℂ} (hY : Y.PosDef) :
    (posDefSqrtGL hY : Matrix I I ℂ) * (posDefSqrtGL hY : Matrix I I ℂ) = Y :=
  CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg

theorem posDefSqrtGL_mul_conjTranspose {Y : Matrix I I ℂ} (hY : Y.PosDef) :
    (posDefSqrtGL hY : Matrix I I ℂ) * (posDefSqrtGL hY : Matrix I I ℂ)ᴴ = Y := by
  rw [(isHermitian_posDefSqrtGL hY).eq, posDefSqrtGL_mul_self]

/-- Unitary element `siegelUnipotent Re_H(Z) * siegelLevi (Im_H(Z)^{1/2}) ∈ U (Matrix.J I ℂ)`
transporting the origin `imagOne = i • 1` to `Z`. -/
noncomputable def hermitianTransitivityElem (Z : HermitianUpperHalfSpace I) :
    U (Matrix.J I ℂ) :=
  let u := PaperLib.Matrix.siegelUnipotent Z.val.hermitianRe
  have hu_split : PaperLib.Matrix.IsSplitSkewUnitary u :=
    PaperLib.Matrix.isSplitSkewUnitary_siegelUnipotent_iff.mpr Z.val.isHermitian_hermitianRe
  let uGL : GL (I ⊕ I) ℂ :=
    { val := u
      inv := PaperLib.Matrix.siegelUnipotent (-Z.val.hermitianRe)
      val_inv := by simp [u, ← PaperLib.Matrix.siegelUnipotent_add]
      inv_val := by simp [u, ← PaperLib.Matrix.siegelUnipotent_add] }
  ⟨uGL * PaperLib.Matrix.siegelLeviGL (posDefSqrtGL Z.posDef_im),
    mem_U_J_iff_isSplitSkewUnitary.mpr
      (hu_split.mul (PaperLib.Matrix.isSplitSkewUnitary_siegelLevi _))⟩

@[simp]
theorem hermitianTransitivityElem_smul_imagOne [Nonempty I] (Z : HermitianUpperHalfSpace I) :
    hermitianTransitivityElem Z •
      (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I) = Z := by
  ext1; rw [val_smul_U]
  have hu :
      PaperLib.Matrix.IsSplitSkewUnitary (PaperLib.Matrix.siegelUnipotent Z.val.hermitianRe) :=
    PaperLib.Matrix.isSplitSkewUnitary_siegelUnipotent_iff.mpr Z.val.isHermitian_hermitianRe
  have hl :
      PaperLib.Matrix.IsSplitSkewUnitary (PaperLib.Matrix.siegelLevi (posDefSqrtGL Z.posDef_im)) :=
    PaperLib.Matrix.isSplitSkewUnitary_siegelLevi _
  change Matrix.splitUnitaryAct
      (PaperLib.Matrix.siegelUnipotent Z.val.hermitianRe *
        PaperLib.Matrix.siegelLevi (posDefSqrtGL Z.posDef_im))
      HermitianUpperHalfSpace.imagOne.val = Z.val
  rw [Matrix.IsSplitSkewUnitary.splitUnitaryAct_mul hu hl
      HermitianUpperHalfSpace.imagOne.isHermitianUpperHalf,
    Matrix.splitUnitaryAct_siegelLevi, HermitianUpperHalfSpace.val_imagOne,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, posDefSqrtGL_mul_conjTranspose,
    Matrix.splitUnitaryAct_siegelUnipotent, add_comm, Matrix.hermitianRe_add_I_smul_hermitianIm]

/-- `U (Matrix.J I ℂ)` acts transitively on `Matrix.HermitianUpperHalfSpace I`. -/
instance instIsPretransitiveUHermitianUpperHalfSpace [Nonempty I] :
    MulAction.IsPretransitive (U (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) where
  exists_smul_eq Z₁ Z₂ :=
    ⟨hermitianTransitivityElem Z₂ * (hermitianTransitivityElem Z₁)⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.mpr (hermitianTransitivityElem_smul_imagOne Z₁).symm,
        hermitianTransitivityElem_smul_imagOne]⟩

/-- `GU^+(Matrix.J I ℂ)` acts transitively on `Matrix.HermitianUpperHalfSpace I`. -/
instance instIsPretransitiveGUPosHermitianUpperHalfSpace [Nonempty I] :
    MulAction.IsPretransitive (GUPos (Matrix.J I ℂ)) (HermitianUpperHalfSpace I) where
  exists_smul_eq Z₁ Z₂ :=
    ⟨uToGUPos (Matrix.J I ℂ) (hermitianTransitivityElem Z₂ * (hermitianTransitivityElem Z₁)⁻¹), by
      rw [uToGUPos_smul, mul_smul,
        inv_smul_eq_iff.mpr (hermitianTransitivityElem_smul_imagOne Z₁).symm,
        hermitianTransitivityElem_smul_imagOne]⟩

private lemma hermitianCayleyFrame_mul_inv :
    hermitianCayleyFrame I * hermitianCayleyFrameInv I = 1 := by
  rw [hermitianCayleyFrame, hermitianCayleyFrameInv, Matrix.mul_smul, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := I) (m := I)]
  ext p q; rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.one_apply] <;> by_cases hij : i = j <;> simp [hij] <;> ring

private lemma hermitianCayleyFrameInv_mul :
    hermitianCayleyFrameInv I * hermitianCayleyFrame I = 1 := by
  rw [hermitianCayleyFrame, hermitianCayleyFrameInv, Matrix.smul_mul, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := I) (m := I)]
  ext p q; rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.one_apply] <;> by_cases hij : i = j <;> simp [hij] <;> ring

/-- `hermitianCayleyFrame I` packaged in `GL (I ⊕ I) ℂ`. -/
noncomputable def hermitianCayleyFrameGL : GL (I ⊕ I) ℂ where
  val := hermitianCayleyFrame I
  inv := hermitianCayleyFrameInv I
  val_inv := hermitianCayleyFrame_mul_inv
  inv_val := hermitianCayleyFrameInv_mul

private lemma conjTranspose_hermitianCayleyFrame_mul_J_mul :
    (hermitianCayleyFrame I)ᴴ * (-Complex.I • Matrix.J I ℂ) * hermitianCayleyFrame I =
      Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) := by
  rw [hermitianCayleyFrame, Matrix.fromBlocks_conjTranspose, Matrix.J,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext p q; rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.one_apply, Complex.conj_I] <;>
    by_cases hij : i = j <;> simp [hij] <;> linear_combination -2 * Complex.I_sq

private lemma hermitianCayleyFrame_mul_diag_unitary_conj_mem_U
    (u₁ u₂ : Matrix.unitaryGroup I ℂ) :
    let D := Matrix.fromBlocks (u₂ : Matrix I I ℂ) 0 0 ((u₁ : Matrix I I ℂ).map (starRingEnd ℂ))
    let G := hermitianCayleyFrame I * D * hermitianCayleyFrameInv I
    Gᴴ * Matrix.J I ℂ * G = Matrix.J I ℂ := by
  intro D G
  have hu₁_conj : ((u₁ : Matrix I I ℂ).map (starRingEnd ℂ)) ∈ Matrix.unitaryGroup I ℂ :=
    Matrix.map_star_mem_unitaryGroup_iff.mpr u₁.2
  have hu₂_sq : (u₂ : Matrix I I ℂ)ᴴ * (u₂ : Matrix I I ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using u₂.2.1
  have hu₁_sq : ((u₁ : Matrix I I ℂ).map (starRingEnd ℂ))ᴴ *
      ((u₁ : Matrix I I ℂ).map (starRingEnd ℂ)) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hu₁_conj.1
  have hdiag : Dᴴ * Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) * D =
      Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) := by
    simp only [D, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_zero, neg_zero, neg_smul,
      Matrix.mul_neg, Matrix.neg_mul, hu₂_sq, hu₁_sq]
  have hC : (hermitianCayleyFrameInv I)ᴴ *
      Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) * hermitianCayleyFrameInv I =
      -Complex.I • Matrix.J I ℂ := by
    calc (hermitianCayleyFrameInv I)ᴴ *
          Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) * hermitianCayleyFrameInv I
        = (hermitianCayleyFrame I * hermitianCayleyFrameInv I)ᴴ *
            (-Complex.I • Matrix.J I ℂ) * (hermitianCayleyFrame I * hermitianCayleyFrameInv I) := by
            rw [← conjTranspose_hermitianCayleyFrame_mul_J_mul]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = -Complex.I • Matrix.J I ℂ := by
            rw [hermitianCayleyFrame_mul_inv, Matrix.conjTranspose_one, Matrix.one_mul,
              Matrix.mul_one]
  apply smul_right_injective (Matrix (I ⊕ I) (I ⊕ I) ℂ) (neg_ne_zero.mpr Complex.I_ne_zero)
  calc (-Complex.I) • (Gᴴ * Matrix.J I ℂ * G)
      = (hermitianCayleyFrameInv I)ᴴ *
          (Dᴴ * ((hermitianCayleyFrame I)ᴴ * (-Complex.I • Matrix.J I ℂ) *
            hermitianCayleyFrame I) * D) * hermitianCayleyFrameInv I := by
          simp only [G, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
    _ = -Complex.I • Matrix.J I ℂ := by
          rw [conjTranspose_hermitianCayleyFrame_mul_J_mul, hdiag, hC]

private lemma stabilizer_mem_splitUnitaryAct [Nonempty I] {g : U (Matrix.J I ℂ)}
    (hg : g ∈ MulAction.stabilizer (U (Matrix.J I ℂ))
      (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I)) :
    Matrix.splitUnitaryAct (g.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1) = Complex.I • 1 := by
  simpa [val_smul_U, HermitianUpperHalfSpace.val_imagOne] using
    congrArg HermitianUpperHalfSpace.val (MulAction.mem_stabilizer_iff.mp hg)

private lemma stabilizer_imagOne_mul_frame {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    (hgJ : gᴴ * Matrix.J I ℂ * g = Matrix.J I ℂ)
    (hfix : Matrix.splitUnitaryAct g (Complex.I • 1) = Complex.I • 1) :
    let u₂ := hermitianMu g (Complex.I • 1)
    let u₁c := (hermitianLambda g (Complex.I • 1)).map (starRingEnd ℂ)
    g * hermitianCayleyFrame I = hermitianCayleyFrame I * Matrix.fromBlocks u₂ 0 0 u₁c ∧
      u₂ ∈ Matrix.unitaryGroup I ℂ ∧
        hermitianLambda g (Complex.I • 1) ∈ Matrix.unitaryGroup I ℂ := by
  intro u₂ u₁c
  have hμ_unit := isUnit_hermitianMu_of_pos_similitude one_pos (by simpa using hgJ)
    IsHermitianUpperHalf.I_smul_one
  have hlam_unit := isUnit_hermitianLambda_of_pos_similitude one_pos (by simpa using hgJ)
    IsHermitianUpperHalf.I_smul_one
  have hU_mul : u₂ * u₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hμ_unit)
  have hu1c_eq : u₁c = g.toBlocks₂₁ * (-Complex.I • 1) + g.toBlocks₂₂ := by
    rw [show u₁c = (hermitianLambda g (Complex.I • 1)).map (starRingEnd ℂ) from rfl,
      hermitianLambda_def, Matrix.map_map,
      show (Complex.I • (1 : Matrix I I ℂ))ᴴ = -Complex.I • 1 by
        simp [Matrix.conjTranspose_smul, Complex.conj_I]]
    ext i j; simp
  have hcol1_top : g.toBlocks₁₁ * (Complex.I • 1) + g.toBlocks₁₂ = (Complex.I • 1) * u₂ := by
    have hU_inv_mul : u₂⁻¹ * u₂ = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hμ_unit)
    calc g.toBlocks₁₁ * (Complex.I • 1) + g.toBlocks₁₂
        = (g.toBlocks₁₁ * (Complex.I • 1) + g.toBlocks₁₂) * (u₂⁻¹ * u₂) := by
            rw [hU_inv_mul, Matrix.mul_one]
      _ = ((g.toBlocks₁₁ * (Complex.I • 1) + g.toBlocks₁₂) * u₂⁻¹) * u₂ := by
            rw [Matrix.mul_assoc]
      _ = Matrix.splitUnitaryAct g (Complex.I • 1) * u₂ := by
            rw [Matrix.splitUnitaryAct_def]; rfl
      _ = (Complex.I • 1) * u₂ := by rw [hfix]
  have hcol2_rel : u₁cᴴ * ((Complex.I • 1) * u₂) =
      (g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂)ᴴ * u₂ := by
    rw [hu1c_eq, ← hcol1_top]
    obtain ⟨hCA, hDB, hAD, hDA⟩ := similitude_J_block_relations (ν := 1) (by simpa using hgJ)
    have hCB : g.toBlocks₂₁ᴴ * g.toBlocks₁₂ - g.toBlocks₁₁ᴴ * g.toBlocks₂₂ = -1 := by
      rw [← neg_sub, hAD, one_smul]
    rw [one_smul] at hDA
    set A := g.toBlocks₁₁; set B := g.toBlocks₁₂; set C := g.toBlocks₂₁; set D := g.toBlocks₂₂
    have hZ : (-Complex.I • (1 : Matrix I I ℂ))ᴴ = Complex.I • 1 := by
      simp [Matrix.conjTranspose_smul, Complex.conj_I]
    exact sub_eq_zero.mp <| calc
      (C * (-Complex.I • 1) + D)ᴴ * (A * (Complex.I • 1) + B) -
          (A * (-Complex.I • 1) + B)ᴴ * (C * (Complex.I • 1) + D)
        = (Complex.I • 1) * (Cᴴ * A - Aᴴ * C) * (Complex.I • 1) +
            (Complex.I • 1) * (Cᴴ * B - Aᴴ * D) +
            (Dᴴ * A - Bᴴ * C) * (Complex.I • 1) + (Dᴴ * B - Bᴴ * D) := by
            simp only [conjTranspose_add, conjTranspose_mul, hZ, Matrix.add_mul, Matrix.mul_add,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = 0 := by rw [sub_eq_zero.mpr hCA, sub_eq_zero.mpr hDB, hCB, hDA]; simp
  have hcol2_top : g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂ = (-Complex.I • 1) * u₁c := by
    have hu1c_unit : IsUnit u₁c := (RingHom.mapMatrix (starRingEnd ℂ)).isUnit_map hlam_unit
    have hu1c_inv : (u₁c⁻¹)ᴴ * u₁cᴴ = 1 := by
      rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu1c_unit),
        conjTranspose_one]
    have hstep : (Complex.I • (1 : Matrix I I ℂ)) =
        (u₁c⁻¹)ᴴ * (g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂)ᴴ := by
      calc (Complex.I • (1 : Matrix I I ℂ))
          = ((u₁c⁻¹)ᴴ * u₁cᴴ) * ((Complex.I • 1) * (u₂ * u₂⁻¹)) := by
              rw [hu1c_inv, hU_mul, Matrix.one_mul, Matrix.mul_one]
        _ = ((u₁c⁻¹)ᴴ * (u₁cᴴ * ((Complex.I • 1) * u₂))) * u₂⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = ((u₁c⁻¹)ᴴ * ((g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂)ᴴ * u₂)) * u₂⁻¹ := by
              rw [hcol2_rel]
        _ = (u₁c⁻¹)ᴴ * (g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂)ᴴ := by
              simp only [Matrix.mul_assoc, hU_mul, Matrix.mul_one]
    have hstepH := congrArg conjTranspose hstep
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      show (Complex.I • (1 : Matrix I I ℂ))ᴴ = -Complex.I • 1 by
        simp [Matrix.conjTranspose_smul, Complex.conj_I]] at hstepH
    have hu1c_mul : u₁c⁻¹ * u₁c = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu1c_unit)
    calc g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂
        = ((g.toBlocks₁₁ * (-Complex.I • 1) + g.toBlocks₁₂) * u₁c⁻¹) * u₁c := by
            rw [Matrix.mul_assoc, hu1c_mul, Matrix.mul_one]
      _ = (-Complex.I • 1) * u₁c := by rw [← hstepH]
  have hmul : g * hermitianCayleyFrame I =
      hermitianCayleyFrame I * Matrix.fromBlocks u₂ 0 0 u₁c := by
    rw [← g.fromBlocks_toBlocks, hermitianCayleyFrame, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hcol1_top, hcol2_top, ← hermitianMu_def g (Complex.I • 1), ← hu1c_eq]
  have him_trans := hermitianIm_splitUnitaryAct_of_pos_similitude one_pos (by simpa using hgJ)
    IsHermitianUpperHalf.I_smul_one
  rw [hfix, Complex.ofReal_one, one_smul, hermitianIm_I_smul_one] at him_trans
  have hu₂_mem : u₂ ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hL : u₂ᴴ * u₂⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hμ_unit),
        conjTranspose_one]
    have hR : u₂⁻¹ * u₂ = 1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hμ_unit)
    calc u₂ᴴ * u₂ = u₂ᴴ * (1 : Matrix I I ℂ) * u₂ := by simp
      _ = u₂ᴴ * ((u₂⁻¹)ᴴ * 1 * u₂⁻¹) * u₂ := by rw [← him_trans]
      _ = (u₂ᴴ * (u₂⁻¹)ᴴ) * (u₂⁻¹ * u₂) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hL, hR, Matrix.one_mul]
  have hu₁c_mem : u₁c ∈ Matrix.unitaryGroup I ℂ := by
    have hD_conj : (Matrix.fromBlocks u₂ 0 0 u₁c)ᴴ *
        Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) * Matrix.fromBlocks u₂ 0 0 u₁c =
        Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) := by
      calc (Matrix.fromBlocks u₂ 0 0 u₁c)ᴴ *
            Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) *
            Matrix.fromBlocks u₂ 0 0 u₁c
          = (hermitianCayleyFrame I * Matrix.fromBlocks u₂ 0 0 u₁c)ᴴ *
              (-Complex.I • Matrix.J I ℂ) *
              (hermitianCayleyFrame I * Matrix.fromBlocks u₂ 0 0 u₁c) := by
              rw [← conjTranspose_hermitianCayleyFrame_mul_J_mul]
              simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (hermitianCayleyFrame I)ᴴ * (-Complex.I • (gᴴ * Matrix.J I ℂ * g)) *
              hermitianCayleyFrame I := by
              rw [← hmul]; simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 (-(2 : ℂ) • 1) := by
              rw [hgJ, conjTranspose_hermitianCayleyFrame_mul_J_mul]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hD_conj
    have h22 := hD_conj.2.2.2
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one] at h22
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact smul_right_injective (Matrix I I ℂ) (by norm_num : (-2 : ℂ) ≠ 0)
      (by simpa [neg_smul] using h22)
  exact ⟨hmul, hu₂_mem, (Matrix.map_star_mem_unitaryGroup_iff (α := ℂ)).mp hu₁c_mem⟩

variable (I) in
/-- Canonical group isomorphism identifying the compact stabilizer `K_∞` of `imagOne = i • 1` in
`U (Matrix.J I ℂ)` with `Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ` via
`g ↦ (λ(g, i I), μ(g, i I))`. -/
noncomputable def stabilizerImagOneMulEquivUnitaryProd [Nonempty I] :
    MulAction.stabilizer (U (Matrix.J I ℂ))
        (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I) ≃*
      Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup I ℂ where
  toFun g :=
    let h := stabilizer_imagOne_mul_frame
      (mem_U_J_iff_isSplitSkewUnitary.mp g.1.2) (stabilizer_mem_splitUnitaryAct g.2)
    (⟨hermitianLambda (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1), h.2.2⟩,
     ⟨hermitianMu (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1), h.2.1⟩)
  invFun p :=
    let u₁c := (p.1 : Matrix I I ℂ).map (starRingEnd ℂ)
    let D := Matrix.fromBlocks (p.2 : Matrix I I ℂ) 0 0 u₁c
    let Dinv := Matrix.fromBlocks ((p.2⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) 0 0
      (((p.1⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ).map (starRingEnd ℂ))
    have hp1_mul : (p.1 : Matrix I I ℂ) * (p.1⁻¹ : Matrix.unitaryGroup I ℂ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel p.1)
    have hp1_inv_mul : ((p.1⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) * p.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel p.1)
    have hp2_mul : (p.2 : Matrix I I ℂ) * (p.2⁻¹ : Matrix.unitaryGroup I ℂ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel p.2)
    have hp2_inv_mul : ((p.2⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) * p.2 = 1 :=
      congrArg Subtype.val (inv_mul_cancel p.2)
    have hD_inv : D * Dinv = 1 := by
      have hu1 : u₁c * (((p.1⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ).map (starRingEnd ℂ)) =
          1 := by
        rw [← Matrix.map_mul, hp1_mul]
        exact RingHom.map_one (RingHom.mapMatrix (starRingEnd ℂ))
      rw [← Matrix.fromBlocks_one (l := I) (m := I), Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hp2_mul, hu1]
    have hinv_D : Dinv * D = 1 := by
      have hu1 : (((p.1⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ).map (starRingEnd ℂ)) * u₁c =
          1 := by
        rw [← Matrix.map_mul, hp1_inv_mul]
        exact RingHom.map_one (RingHom.mapMatrix (starRingEnd ℂ))
      rw [← Matrix.fromBlocks_one (l := I) (m := I), Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hp2_inv_mul, hu1]
    let DGL : GL (I ⊕ I) ℂ := ⟨D, Dinv, hD_inv, hinv_D⟩
    let GGL : GL (I ⊕ I) ℂ :=
      hermitianCayleyFrameGL (I := I) * DGL * (hermitianCayleyFrameGL (I := I))⁻¹
    have hG_coe : (GGL : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
        hermitianCayleyFrame I * D * hermitianCayleyFrameInv I := rfl
    have hG_split : PaperLib.Matrix.IsSplitSkewUnitary (GGL : Matrix (I ⊕ I) (I ⊕ I) ℂ) := by
      rw [hG_coe, PaperLib.Matrix.isSplitSkewUnitary_iff]
      exact hermitianCayleyFrame_mul_diag_unitary_conj_mem_U p.1 p.2
    let gU : U (Matrix.J I ℂ) := ⟨GGL, mem_U_J_iff_isSplitSkewUnitary.mpr hG_split⟩
    ⟨gU, by
      rw [MulAction.mem_stabilizer_iff]; ext1
      rw [val_smul_U, HermitianUpperHalfSpace.val_imagOne]
      have hGmul : (gU.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) * hermitianCayleyFrame I =
          hermitianCayleyFrame I * D := by
        change (hermitianCayleyFrame I * D * hermitianCayleyFrameInv I) * hermitianCayleyFrame I = _
        rw [Matrix.mul_assoc, hermitianCayleyFrameInv_mul, Matrix.mul_one]
      conv_lhs at hGmul =>
        rw [← (gU.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).fromBlocks_toBlocks, hermitianCayleyFrame,
          Matrix.fromBlocks_multiply]
      rw [hermitianCayleyFrame, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hGmul
      have hcol1 : (gU.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).toBlocks₁₁ * (Complex.I • 1) +
            (gU.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).toBlocks₁₂ = (Complex.I • 1) * p.2.1 := by
        simpa using hGmul.1
      have hcol2 : hermitianMu (gU.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1) = p.2.1 := by
        simpa [hermitianMu_def] using hGmul.2.2.1
      have hdet : IsUnit (p.2 : Matrix I I ℂ).det := (Matrix.isUnit_iff_isUnit_det _).mp
        ⟨⟨p.2.1, (p.2⁻¹ : Matrix.unitaryGroup I ℂ).1, p.2.2.2, p.2.2.1⟩, rfl⟩
      rw [Matrix.splitUnitaryAct_def, ← hermitianMu_def, hcol1, hcol2, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]⟩
  left_inv g := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    have h := stabilizer_imagOne_mul_frame
      (mem_U_J_iff_isSplitSkewUnitary.mp g.1.2) (stabilizer_mem_splitUnitaryAct g.2)
    change hermitianCayleyFrame I *
        Matrix.fromBlocks (hermitianMu (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1)) 0 0
          ((hermitianLambda (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1)).map
            (starRingEnd ℂ)) * hermitianCayleyFrameInv I = (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)
    rw [← h.1, Matrix.mul_assoc, hermitianCayleyFrame_mul_inv, Matrix.mul_one]
  right_inv p := by
    let D := Matrix.fromBlocks (p.2 : Matrix I I ℂ) 0 0
      ((p.1 : Matrix I I ℂ).map (starRingEnd ℂ))
    let G := hermitianCayleyFrame I * D * hermitianCayleyFrameInv I
    have hGblocks : G * hermitianCayleyFrame I = hermitianCayleyFrame I * D := by
      simp only [G, Matrix.mul_assoc, hermitianCayleyFrameInv_mul, Matrix.mul_one]
    conv_lhs at hGblocks =>
      rw [← G.fromBlocks_toBlocks, hermitianCayleyFrame, Matrix.fromBlocks_multiply]
    rw [hermitianCayleyFrame, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hGblocks
    have hL : hermitianLambda G (Complex.I • 1) = p.1.1 := by
      rw [hermitianLambda_def, show (Complex.I • (1 : Matrix I I ℂ))ᴴ = -Complex.I • 1 by
        simp [Matrix.conjTranspose_smul, Complex.conj_I], ← hermitianMu_def,
        show hermitianMu G (-Complex.I • 1) = (p.1 : Matrix I I ℂ).map (starRingEnd ℂ) by
          simpa [hermitianMu_def] using hGblocks.2.2.2, Matrix.map_map]
      ext a b; simp
    have hR : hermitianMu G (Complex.I • 1) = p.2.1 := by
      simpa [hermitianMu_def] using hGblocks.2.2.1
    have hG_eq : ((hermitianCayleyFrameGL (I := I) : Matrix (I ⊕ I) (I ⊕ I) ℂ) * D *
        (((hermitianCayleyFrameGL (I := I))⁻¹ : GL (I ⊕ I) ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ)) =
        G := rfl
    ext1
    · refine Subtype.ext ?_
      change hermitianLambda ((hermitianCayleyFrameGL (I := I) : Matrix (I ⊕ I) (I ⊕ I) ℂ) * D *
        (((hermitianCayleyFrameGL (I := I))⁻¹ : GL (I ⊕ I) ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ))
        (Complex.I • 1) = p.1.1
      rw [hG_eq, hL]
    · refine Subtype.ext ?_
      change hermitianMu ((hermitianCayleyFrameGL (I := I) : Matrix (I ⊕ I) (I ⊕ I) ℂ) * D *
        (((hermitianCayleyFrameGL (I := I))⁻¹ : GL (I ⊕ I) ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ))
        (Complex.I • 1) = p.2.1
      rw [hG_eq, hR]
  map_mul' g₁ g₂ := by
    have h₁ := stabilizer_imagOne_mul_frame
      (mem_U_J_iff_isSplitSkewUnitary.mp g₁.1.2) (stabilizer_mem_splitUnitaryAct g₁.2)
    have h₂ := stabilizer_imagOne_mul_frame
      (mem_U_J_iff_isSplitSkewUnitary.mp g₂.1.2) (stabilizer_mem_splitUnitaryAct g₂.2)
    have h₁₂ := stabilizer_imagOne_mul_frame
      (mem_U_J_iff_isSplitSkewUnitary.mp (g₁ * g₂).1.2)
      (stabilizer_mem_splitUnitaryAct (g₁ * g₂).2)
    have hprod : hermitianCayleyFrame I *
        Matrix.fromBlocks (hermitianMu ((g₁ * g₂).1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1))
          0 0 ((hermitianLambda ((g₁ * g₂).1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)
            (Complex.I • 1)).map (starRingEnd ℂ)) =
        hermitianCayleyFrame I * Matrix.fromBlocks
          (hermitianMu (g₁.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1) *
            hermitianMu (g₂.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1)) 0 0
          ((hermitianLambda (g₁.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1) *
            hermitianLambda (g₂.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1)).map
            (starRingEnd ℂ)) := by
      have hmul_val : ((g₁ * g₂).1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
          (g₁.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) * (g₂.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) := rfl
      rw [← h₁₂.1, hmul_val, Matrix.mul_assoc, h₂.1, ← Matrix.mul_assoc, h₁.1, Matrix.mul_assoc,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.map_mul]
    have hcancel := congrArg (hermitianCayleyFrameInv I * ·) hprod
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hermitianCayleyFrameInv_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.fromBlocks_inj] at hcancel
    ext i j
    · have hcc := congrArg (fun M : Matrix I I ℂ ↦ M.map (starRingEnd ℂ)) hcancel.2.2.2
      rw [Matrix.map_map, Matrix.map_map] at hcc
      have hid : ∀ M : Matrix I I ℂ,
          M.map (⇑(starRingEnd ℂ) ∘ ⇑(starRingEnd ℂ)) = M := fun M ↦ by ext a b; simp
      rw [hid, hid] at hcc; exact congrFun (congrFun hcc i) j
    · exact congrFun (congrFun hcancel.1 i) j

@[simp]
theorem stabilizerImagOneMulEquivUnitaryProd_apply_fst [Nonempty I]
    (g : MulAction.stabilizer (U (Matrix.J I ℂ))
      (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I)) :
    ((stabilizerImagOneMulEquivUnitaryProd I g).1 : Matrix I I ℂ) =
      hermitianLambda (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1) := by rfl

@[simp]
theorem stabilizerImagOneMulEquivUnitaryProd_apply_snd [Nonempty I]
    (g : MulAction.stabilizer (U (Matrix.J I ℂ))
      (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I)) :
    ((stabilizerImagOneMulEquivUnitaryProd I g).2 : Matrix I I ℂ) =
      hermitianMu (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) (Complex.I • 1) := by rfl

/-- The compact stabilizer `K_∞ = Stab_{U(n,n)}(i I_n)` is compact as a subset of
`Matrix (I ⊕ I) (I ⊕ I) ℂ`. -/
theorem isCompact_stabilizer_imagOne [Nonempty I] :
    IsCompact (Set.range fun g : MulAction.stabilizer (U (Matrix.J I ℂ))
        (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I) ↦
      (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)) := by
  let f : Matrix I I ℂ × Matrix I I ℂ → Matrix (I ⊕ I) (I ⊕ I) ℂ := fun p ↦
    hermitianCayleyFrame I * Matrix.fromBlocks p.2 0 0 (p.1.map (starRingEnd ℂ)) *
      hermitianCayleyFrameInv I
  have hcont : Continuous f := by
    refine (continuous_const.mul ?_).mul continuous_const
    refine continuous_matrix fun a b ↦ ?_
    rcases a with i | i <;> rcases b with j | j
    · exact ((continuous_apply_apply i j).comp continuous_snd).congr fun p ↦ by
        simp [Matrix.fromBlocks_apply₁₁]
    · exact continuous_const.congr fun p ↦ (Matrix.fromBlocks_apply₁₂ _ _ _ _ i j).symm
    · exact continuous_const.congr fun p ↦ (Matrix.fromBlocks_apply₂₁ _ _ _ _ i j).symm
    · exact (Complex.continuous_conj.comp
        ((continuous_apply_apply i j).comp continuous_fst)).congr fun p ↦ by
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.map_apply]; rfl
  let K : Set (Matrix I I ℂ × Matrix I I ℂ) :=
    (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) ×ˢ
      (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ))
  have hK : IsCompact K := TauCeti.Matrix.isCompact_unitaryGroup.prod
    TauCeti.Matrix.isCompact_unitaryGroup
  have hrange : Set.range (fun g : MulAction.stabilizer (U (Matrix.J I ℂ))
      (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace I) ↦
      (g.1.1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)) = f '' K := by
    ext M; constructor
    · rintro ⟨g, rfl⟩
      let p := stabilizerImagOneMulEquivUnitaryProd I g
      refine ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, ?_⟩
      have h := stabilizer_imagOne_mul_frame
        (mem_U_J_iff_isSplitSkewUnitary.mp g.1.2) (stabilizer_mem_splitUnitaryAct g.2)
      dsimp only [f, p]
      rw [stabilizerImagOneMulEquivUnitaryProd_apply_fst,
        stabilizerImagOneMulEquivUnitaryProd_apply_snd, ← h.1, Matrix.mul_assoc,
        hermitianCayleyFrame_mul_inv, Matrix.mul_one]
    · rintro ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩
      exact ⟨(stabilizerImagOneMulEquivUnitaryProd I).symm (⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), rfl⟩
  rw [hrange]; exact hK.image hcont

end TransitivityAndStabilizer

section CMGUPosAndExamples

/-- Subgroup of CM unitary similitudes whose multiplier is positive at a complex embedding `φ`. -/
def cmGUPos {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K] (φ : K →+* ℂ) (J : Matrix n n K)
    [HasFaithfulSMulForm J] : Subgroup (GU J) where
  carrier := {g | 0 < (φ (similitude J g : K)).re}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha_im : (φ (similitude J a : K)).im = 0 := im_complexEmbedding_similitude J φ a
    have hb_im : (φ (similitude J b : K)).im = 0 := im_complexEmbedding_similitude J φ b
    change 0 < (φ (similitude J (a * b) : K)).re
    rw [similitude_mul, Units.val_mul, map_mul, Complex.mul_re, ha_im, hb_im, mul_zero, sub_zero]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    have ha_im : (φ (similitude J a : K)).im = 0 := im_complexEmbedding_similitude J φ a
    have ha_eq : φ (similitude J a : K) = ((φ (similitude J a : K)).re : ℂ) :=
      Complex.ext rfl ha_im
    change 0 < (φ (similitude J a⁻¹ : K)).re
    rw [similitude_inv, Units.val_inv_eq_inv_val, map_inv₀, ha_eq, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    exact inv_pos.mpr ha

/-- Base-change homomorphism from `cmGUPos φ J` to `GUPos (J.map φ)`. -/
noncomputable def cmGUPosMap {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K] (φ : K →+* ℂ) (J : Matrix n n K)
    [HasFaithfulSMulForm J] [HasFaithfulSMulForm (J.map φ)] :
    cmGUPos φ J →* GUPos (J.map φ) where
  toFun g := ⟨cmGUMap φ J g.1, by
    let μ := Units.map (cmStarRingHom φ : K →* ℂ) (similitude J g.1)
    have hsim : ((cmGUMap φ J g.1).1 : Matrix n n ℂ) * J.map φ *
        ((cmGUMap φ J g.1).1 : Matrix n n ℂ)ᴴ = (μ : ℂ) • J.map φ := by
      have hm := congrArg (Matrix.map · φ) (mul_form_mul_conjTranspose g.1)
      have hmap_conj : ((g.1.1 : Matrix n n K).map φ)ᴴ = ((g.1.1 : Matrix n n K)ᴴ).map φ := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def]
        exact (NumberField.IsCMField.complexEmbedding_complexConj K φ _).symm
      have hmap_smul : ((similitude J g.1 : K) • J).map φ = (μ : ℂ) • J.map φ := by
        ext i j; simp [μ, cmStarRingHom_apply]
      rw [coe_cmGUMap, hmap_conj, ← Matrix.map_mul, ← Matrix.map_mul, hm, hmap_smul]
    have heq := (similitude_eq_iff (cmGUMap φ J g.1) μ).mpr hsim
    rw [mem_GUPos_iff, heq]; exact g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

-- Sanity witness on `GU^+(1, 1)` (`Fin 1`): action of `diag(2, 1)` on `i ∈ H_1` and Cayley ball.
example :
    let gl : GL (Fin 1 ⊕ Fin 1) ℂ :=
      { val := Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 1
        inv := Matrix.fromBlocks ((2⁻¹ : ℂ) • 1) 0 0 1
        val_inv := by rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]; simp [smul_smul]
        inv_val := by rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]; simp [smul_smul] }
    let gGU : GU (Matrix.J (Fin 1) ℂ) := ⟨gl, mem_GU_iff.mpr ⟨Units.mk0 2 (by norm_num),
      by simp, by simp [gl, Matrix.J, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_smul]⟩⟩
    let g : GUPos (Matrix.J (Fin 1) ℂ) := ⟨gGU, by
      rw [mem_GUPos_iff, (similitude_eq_iff gGU (Units.mk0 2 (by norm_num))).mpr
        (by simp [gGU, gl, Matrix.J, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_smul])]
      simp⟩
    (g • (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace (Fin 1))).val =
        (2 * Complex.I) • 1 ∧
      Matrix.cayleyToBall (g • (HermitianUpperHalfSpace.imagOne :
        HermitianUpperHalfSpace (Fin 1))).val = (3⁻¹ : ℂ) • 1 := by
  intro gl gGU g
  have hact : (g • (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace (Fin 1))).val =
      (2 * Complex.I) • 1 := by
    rw [val_smul_GUPos, Matrix.splitUnitaryAct_def]
    dsimp [g, gGU, gl]
    simp only [Matrix.zero_mul, zero_add, add_zero, inv_one, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, HermitianUpperHalfSpace.val_imagOne, smul_smul]
  refine ⟨hact, ?_⟩
  rw [hact, Matrix.cayleyToBall_def]
  have hadd : (2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.I • 1 =
      (3 * Complex.I) • 1 := by rw [← add_smul]; ring_nf
  have hsub : (2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Complex.I • 1 =
      Complex.I • 1 := by rw [← sub_smul]; ring_nf
  have hinv : ((3 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (3 * Complex.I)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), one_smul]
  rw [hadd, hsub, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  congr 1; field_simp [Complex.I_ne_zero]

-- Sanity witness on `GU^+(2, 2)` (`Fin 2`): action, positivity, and Cayley ball.
example :
    let gl : GL (Fin 2 ⊕ Fin 2) ℂ :=
      { val := Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 1
        inv := Matrix.fromBlocks ((2⁻¹ : ℂ) • 1) 0 0 1
        val_inv := by rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]; simp [smul_smul]
        inv_val := by rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]; simp [smul_smul] }
    let gGU : GU (Matrix.J (Fin 2) ℂ) := ⟨gl, mem_GU_iff.mpr ⟨Units.mk0 2 (by norm_num),
      by simp, by simp [gl, Matrix.J, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_smul]⟩⟩
    let g : GUPos (Matrix.J (Fin 2) ℂ) := ⟨gGU, by
      rw [mem_GUPos_iff, (similitude_eq_iff gGU (Units.mk0 2 (by norm_num))).mpr
        (by simp [gGU, gl, Matrix.J, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_smul])]
      simp⟩
    let Z' := g • (HermitianUpperHalfSpace.imagOne : HermitianUpperHalfSpace (Fin 2))
    Z'.val.hermitianIm = (2 : ℂ) • 1 ∧
      (1 - (Matrix.cayleyToBall Z'.val)ᴴ * Matrix.cayleyToBall Z'.val).PosDef := by
  intro gl gGU g Z'
  have hact : Z'.val = (2 * Complex.I) • 1 := by
    dsimp [Z']; rw [val_smul_GUPos, Matrix.splitUnitaryAct_def]
    simp only [g, gGU, gl, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add,
      add_zero, inv_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      HermitianUpperHalfSpace.val_imagOne, smul_smul]
  refine ⟨?_, Z'.isHermitianUpperHalf.posDef_one_sub_conjTranspose_cayleyToBall_mul⟩
  rw [hact, show (2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.I • ((2 : ℂ) • 1) by rw [smul_smul, mul_comm],
    Matrix.hermitianIm_I_smul,
    show ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).hermitianRe = (2 : ℂ) • 1 by
      exact (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (by norm_num))).hermitianRe]

end CMGUPosAndExamples

end PaperLib.UnitarySimilitude
