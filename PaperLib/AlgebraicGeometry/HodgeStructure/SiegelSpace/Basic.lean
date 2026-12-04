module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Complex.BigOperators

/-!
# The Siegel Upper Half-Space: Basic Definitions and Symmetries

For a finite index type `I`, this module develops the Siegel upper half-space
`Matrix.SiegelUpperHalfSpace I` of complex `I × I` symmetric matrices with positive definite
entrywise imaginary part, together with its convex-cone, real symmetric translation,
`GL_I(ℝ)` congruence, invertibility, and involutive Weyl inversion symmetries.

## Main declarations

- `Matrix.IsSiegelUpperHalf`, `Matrix.siegelUpperHalfSpace`, `Matrix.SiegelUpperHalfSpace`:
  predicate, carrier set, and bundled type of complex `I × I` period matrices `τ` satisfying
  `τᵀ = τ` and `(τ.map Complex.im).PosDef`, together with the explicit real quadratic-form
  characterization `Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec`.
- `Matrix.IsSiegelUpperHalf.I_smul_one`, `Matrix.IsSiegelUpperHalf.smul_add_smul`,
  `Matrix.IsSiegelUpperHalf.ofReal_smul_add_smul`, `Matrix.IsSiegelUpperHalf.add_map_ofReal`,
  `Matrix.IsSiegelUpperHalf.conj_generalLinearGroup`: basepoint `i I_I`, conic combinations
  `a • τ + b • τ'` (`0 < a`, `0 ≤ b`), real symmetric translations `τ + B`, and `GL_I(ℝ)`
  congruence `A τ Aᵀ`, with bundled operations on `Matrix.SiegelUpperHalfSpace`.
- `Matrix.IsSiegelUpperHalf.isUnit`, `Matrix.IsSiegelUpperHalf.isUnit_det`,
  `Matrix.IsSiegelUpperHalf.det_ne_zero`, `Matrix.IsSiegelUpperHalf.neg_inv`,
  `Matrix.SiegelUpperHalfSpace.weylInv`, `Matrix.SiegelUpperHalfSpace.weylInv_weylInv`,
  `Matrix.SiegelUpperHalfSpace.weylInvEquiv`: invertibility of matrices in the Siegel upper
  half-space and involutive Weyl inversion `τ ↦ -τ⁻¹`.
- `Matrix.SiegelUpperHalfSpace.instNontrivial`, `Matrix.nonSymmUpperHalfWitness`:
  non-vacuity and symmetry-independence witnesses.
-/

public section

namespace Matrix

section DefsUnconstrained

variable {I : Type*}

/-- A complex `I × I` matrix `τ` belongs to the Siegel upper half-space if `τ` is symmetric
(`τᵀ = τ`) and its entrywise imaginary part `τ.map Complex.im` is positive definite. -/
def IsSiegelUpperHalf (τ : Matrix I I ℂ) : Prop :=
  τ.IsSymm ∧ (τ.map Complex.im).PosDef

/-- Unfolding identity for `Matrix.IsSiegelUpperHalf`. -/
theorem isSiegelUpperHalf_def (τ : Matrix I I ℂ) :
    τ.IsSiegelUpperHalf = (τ.IsSymm ∧ (τ.map Complex.im).PosDef) := (rfl)

/-- Membership in the Siegel upper half-space in terms of symmetry and positive-definite imaginary
part. -/
@[simp, grind =]
theorem isSiegelUpperHalf_iff {τ : Matrix I I ℂ} :
    τ.IsSiegelUpperHalf ↔ τ.IsSymm ∧ (τ.map Complex.im).PosDef := Iff.rfl

/-- Any matrix in the Siegel upper half-space is symmetric. -/
theorem IsSiegelUpperHalf.isSymm {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) : τ.IsSymm :=
  hτ.1

/-- Any matrix in the Siegel upper half-space has positive-definite entrywise imaginary part. -/
theorem IsSiegelUpperHalf.posDef_im {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (τ.map Complex.im).PosDef :=
  hτ.2

/-- The entrywise imaginary part of a matrix in the Siegel upper half-space is symmetric. -/
theorem IsSiegelUpperHalf.isSymm_im {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (τ.map Complex.im).IsSymm :=
  hτ.1.map Complex.im

variable (I) in
/-- The Siegel upper half-space `{τ : Matrix I I ℂ | τ.IsSiegelUpperHalf}` as a subset of
`Matrix I I ℂ`. -/
def siegelUpperHalfSpace : Set (Matrix I I ℂ) :=
  {τ | τ.IsSiegelUpperHalf}

/-- Unfolding identity for `Matrix.siegelUpperHalfSpace I`. -/
theorem siegelUpperHalfSpace_def :
    siegelUpperHalfSpace I = {τ : Matrix I I ℂ | τ.IsSiegelUpperHalf} := (rfl)

/-- Membership criterion for `Matrix.siegelUpperHalfSpace I`. -/
@[simp, grind =]
theorem mem_siegelUpperHalfSpace_iff {τ : Matrix I I ℂ} :
    τ ∈ siegelUpperHalfSpace I ↔ τ.IsSiegelUpperHalf := Iff.rfl

end DefsUnconstrained

section DefsFintype

variable {I : Type*} [Fintype I]

/-- Explicit real quadratic-form characterization of membership in the Siegel upper half-space:
`τ` is symmetric, its entrywise imaginary part is symmetric, and `0 < x ⬝ᵥ (Im(τ) *ᵥ x)` for every
nonzero `x : I → ℝ`. -/
theorem isSiegelUpperHalf_iff_dotProduct_mulVec {τ : Matrix I I ℂ} :
    τ.IsSiegelUpperHalf ↔
      τ.IsSymm ∧ (τ.map Complex.im).IsSymm ∧
        ∀ x : I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((τ.map Complex.im) *ᵥ x) := by
  rw [isSiegelUpperHalf_iff, posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp

/-- Positivity of the real quadratic form `x ⬝ᵥ (Im(τ) *ᵥ x)` for nonzero `x : I → ℝ`. -/
theorem IsSiegelUpperHalf.dotProduct_im_mulVec_pos {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf)
    {x : I → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((τ.map Complex.im) *ᵥ x) := by
  simpa using hτ.posDef_im.dotProduct_mulVec_pos hx

end DefsFintype

/-- The bundled Siegel upper half-space `𝔖_I` of symmetric complex `I × I` matrices with positive
definite imaginary part. -/
@[ext]
structure SiegelUpperHalfSpace (I : Type*) [Fintype I] where
  /-- The underlying complex `I × I` period matrix. -/
  val : Matrix I I ℂ
  /-- Symmetry `valᵀ = val`. -/
  isSymm : val.IsSymm
  /-- Positive definiteness of the entrywise imaginary part `val.map Complex.im`. -/
  posDef_im : (val.map Complex.im).PosDef

section BundledBasic

variable {I : Type*} [Fintype I]

namespace SiegelUpperHalfSpace

attribute [coe] SiegelUpperHalfSpace.val

/-- Coercion from `Matrix.SiegelUpperHalfSpace I` to `Matrix I I ℂ`. -/
instance instCoeOut : CoeOut (SiegelUpperHalfSpace I) (Matrix I I ℂ) :=
  ⟨SiegelUpperHalfSpace.val⟩

/-- Two elements of `SiegelUpperHalfSpace I` are equal iff their underlying matrices are equal. -/
@[simp, norm_cast]
theorem coe_inj {τ₁ τ₂ : SiegelUpperHalfSpace I} :
    (τ₁ : Matrix I I ℂ) = (τ₂ : Matrix I I ℂ) ↔ τ₁ = τ₂ :=
  SiegelUpperHalfSpace.ext_iff.symm

/-- The coercion `SiegelUpperHalfSpace.val` to `Matrix I I ℂ` is injective. -/
theorem coe_injective :
    Function.Injective (SiegelUpperHalfSpace.val : SiegelUpperHalfSpace I → Matrix I I ℂ) :=
  fun _ _ ↦ SiegelUpperHalfSpace.ext

/-- Coercion of `SiegelUpperHalfSpace.mk` recovers the underlying matrix. -/
@[simp]
theorem coe_mk (τ : Matrix I I ℂ) (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef) :
    ((⟨τ, hs, hp⟩ : SiegelUpperHalfSpace I) : Matrix I I ℂ) = τ := (rfl)

/-- Construct an element of `Matrix.SiegelUpperHalfSpace I` from `Matrix.IsSiegelUpperHalf`. -/
def ofIsSiegelUpperHalf {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    SiegelUpperHalfSpace I :=
  ⟨τ, hτ.isSymm, hτ.posDef_im⟩

/-- Unfolding identity for `SiegelUpperHalfSpace.ofIsSiegelUpperHalf`. -/
theorem ofIsSiegelUpperHalf_def {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    ofIsSiegelUpperHalf hτ = ⟨τ, hτ.isSymm, hτ.posDef_im⟩ := (rfl)

/-- Underlying matrix of `SiegelUpperHalfSpace.ofIsSiegelUpperHalf hτ`. -/
@[simp, grind =]
theorem val_ofIsSiegelUpperHalf {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (ofIsSiegelUpperHalf hτ).val = τ := (rfl)

/-- Every `τ : Matrix.SiegelUpperHalfSpace I` satisfies `Matrix.IsSiegelUpperHalf`. -/
theorem isSiegelUpperHalf (τ : SiegelUpperHalfSpace I) :
    (τ : Matrix I I ℂ).IsSiegelUpperHalf :=
  ⟨τ.isSymm, τ.posDef_im⟩

/-- The underlying complex matrix of `τ : SiegelUpperHalfSpace I` is symmetric. -/
@[simp]
theorem isSymm_val (τ : SiegelUpperHalfSpace I) : (τ : Matrix I I ℂ).IsSymm :=
  τ.isSymm

/-- The entrywise imaginary part of `τ : SiegelUpperHalfSpace I` is positive definite. -/
@[simp]
theorem posDef_im_val (τ : SiegelUpperHalfSpace I) : ((τ : Matrix I I ℂ).map Complex.im).PosDef :=
  τ.posDef_im

/-- The underlying matrix of `τ : SiegelUpperHalfSpace I` lies in `siegelUpperHalfSpace I`. -/
theorem mem_siegelUpperHalfSpace (τ : SiegelUpperHalfSpace I) :
    (τ : Matrix I I ℂ) ∈ siegelUpperHalfSpace I :=
  τ.isSiegelUpperHalf

/-- Entrywise real part `Re(τ)` of `τ : Matrix.SiegelUpperHalfSpace I`. -/
def re (τ : SiegelUpperHalfSpace I) : Matrix I I ℝ :=
  τ.val.map Complex.re

/-- Unfolding identity for `SiegelUpperHalfSpace.re`. -/
theorem re_def (τ : SiegelUpperHalfSpace I) : τ.re = τ.val.map Complex.re := (rfl)

/-- Entrywise evaluation of `SiegelUpperHalfSpace.re`. -/
@[simp, grind =]
theorem re_apply (τ : SiegelUpperHalfSpace I) (i j : I) :
    τ.re i j = (τ.val i j).re := (rfl)

/-- Entrywise imaginary part `Im(τ)` of `τ : Matrix.SiegelUpperHalfSpace I`. -/
def im (τ : SiegelUpperHalfSpace I) : Matrix I I ℝ :=
  τ.val.map Complex.im

/-- Unfolding identity for `SiegelUpperHalfSpace.im`. -/
theorem im_def (τ : SiegelUpperHalfSpace I) : τ.im = τ.val.map Complex.im := (rfl)

/-- Entrywise evaluation of `SiegelUpperHalfSpace.im`. -/
@[simp, grind =]
theorem im_apply (τ : SiegelUpperHalfSpace I) (i j : I) :
    τ.im i j = (τ.val i j).im := (rfl)

/-- The entrywise real part `τ.re` of `τ : SiegelUpperHalfSpace I` is symmetric. -/
theorem isSymm_re (τ : SiegelUpperHalfSpace I) : τ.re.IsSymm :=
  τ.isSymm.map Complex.re

/-- The entrywise imaginary part `τ.im` of `τ : SiegelUpperHalfSpace I` is symmetric. -/
theorem isSymm_im (τ : SiegelUpperHalfSpace I) : τ.im.IsSymm :=
  τ.isSymm.map Complex.im

end SiegelUpperHalfSpace

end BundledBasic

/-! ### Convexity, Real Symmetric Translation, Congruence, Invertibility, and Weyl Inversion -/

section OperationsNoDecidable

variable {I : Type*}

/-- Conic combination closure in `ℝ`-scalar form: if `τ` and `τ'` belong to the Siegel upper
half-space and `0 < a`, `0 ≤ b` in `ℝ`, then `a • τ + b • τ'` belongs to the Siegel upper
half-space. -/
theorem IsSiegelUpperHalf.smul_add_smul {τ τ' : Matrix I I ℂ}
    (hτ : τ.IsSiegelUpperHalf) (hτ' : τ'.IsSiegelUpperHalf)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a • τ + b • τ').IsSiegelUpperHalf := by
  refine ⟨(hτ.isSymm.smul a).add (hτ'.isSymm.smul b), ?_⟩
  have him : (a • τ + b • τ').map Complex.im = a • τ.map Complex.im + b • τ'.map Complex.im := by
    ext i j; simp
  rw [him]
  exact (hτ.posDef_im.smul ha).add_posSemidef (hτ'.posDef_im.posSemidef.smul hb)

/-- Conic combination closure in `ℂ`-coerced real scalar form: if `τ` and `τ'` belong to the
Siegel upper half-space and `0 < a`, `0 ≤ b` in `ℝ`, then `(a : ℂ) • τ + (b : ℂ) • τ'` belongs
to the Siegel upper half-space. -/
theorem IsSiegelUpperHalf.ofReal_smul_add_smul {τ τ' : Matrix I I ℂ}
    (hτ : τ.IsSiegelUpperHalf) (hτ' : τ'.IsSiegelUpperHalf)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ((a : ℂ) • τ + (b : ℂ) • τ').IsSiegelUpperHalf := by
  simpa only [Complex.coe_smul] using hτ.smul_add_smul hτ' ha hb

/-- The Siegel upper half-space is closed under matrix addition. -/
theorem IsSiegelUpperHalf.add {τ τ' : Matrix I I ℂ}
    (hτ : τ.IsSiegelUpperHalf) (hτ' : τ'.IsSiegelUpperHalf) :
    (τ + τ').IsSiegelUpperHalf := by
  simpa using hτ.smul_add_smul hτ' zero_lt_one zero_le_one

/-- The Siegel upper half-space is closed under scaling by positive real numbers. -/
theorem IsSiegelUpperHalf.smul {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf)
    {a : ℝ} (ha : 0 < a) :
    (a • τ).IsSiegelUpperHalf := by
  simpa using hτ.smul_add_smul hτ ha le_rfl

/-- Real symmetric translation: if `τ` belongs to the Siegel upper half-space and
`B : Matrix I I ℝ` is symmetric, then `τ + B.map Complex.ofReal` belongs to the Siegel upper
half-space. -/
theorem IsSiegelUpperHalf.add_map_ofReal {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf)
    {B : Matrix I I ℝ} (hB : B.IsSymm) :
    (τ + B.map Complex.ofReal).IsSiegelUpperHalf := by
  refine ⟨hτ.isSymm.add (hB.map Complex.ofReal), ?_⟩
  have him : (τ + B.map Complex.ofReal).map Complex.im = τ.map Complex.im := by
    ext i j; simp
  rw [him]
  exact hτ.posDef_im

/-- On any nonempty index set `I`, the zero matrix does not belong to the Siegel upper
half-space. -/
theorem not_isSiegelUpperHalf_zero [Nonempty I] :
    ¬ (0 : Matrix I I ℂ).IsSiegelUpperHalf := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  have hd := h.posDef_im.diag_pos (i := i)
  simp at hd

end OperationsNoDecidable

section OperationsFintype

variable {I : Type*} [Fintype I]

private lemma im_star_dotProduct_mulVec_of_isSymm {τ : Matrix I I ℂ} (hτ : τ.IsSymm)
    (z : I → ℂ) :
    (star z ⬝ᵥ (τ *ᵥ z)).im =
      (fun i ↦ (z i).re) ⬝ᵥ ((τ.map Complex.im) *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ ((τ.map Complex.im) *ᵥ fun i ↦ (z i).im) := by
  let u : I → ℝ := fun i ↦ (z i).re
  let v : I → ℝ := fun i ↦ (z i).im
  let X : Matrix I I ℝ := τ.map Complex.re
  let Y : Matrix I I ℝ := τ.map Complex.im
  have hcalc : (star z ⬝ᵥ (τ *ᵥ z)).im =
      (u ⬝ᵥ (Y *ᵥ u) + v ⬝ᵥ (Y *ᵥ v)) + (u ⬝ᵥ (X *ᵥ v) - v ⬝ᵥ (X *ᵥ u)) := by
    simp only [u, v, X, Y, dotProduct, mulVec, map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.im_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hcalc, (hτ.map Complex.re).dotProduct_mulVec_comm, sub_self, add_zero]

/-- For `τ` in the Siegel upper half-space and every nonzero `z : I → ℂ`, the Hermitian-like
pairing `star z ⬝ᵥ (τ *ᵥ z)` has strictly positive imaginary part. -/
theorem IsSiegelUpperHalf.im_star_dotProduct_mulVec_pos {τ : Matrix I I ℂ}
    (hτ : τ.IsSiegelUpperHalf) {z : I → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (τ *ᵥ z)).im := by
  rw [im_star_dotProduct_mulVec_of_isSymm hτ.isSymm z]
  let u : I → ℝ := fun i ↦ (z i).re
  let v : I → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    exact hz (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (hτ.posDef_im.dotProduct_mulVec_pos hu)
      (hτ.posDef_im.posSemidef.dotProduct_mulVec_nonneg v)
  · exact add_pos_of_nonneg_of_pos (hτ.posDef_im.posSemidef.dotProduct_mulVec_nonneg u)
      (hτ.posDef_im.dotProduct_mulVec_pos hv)

/-- Left matrix-vector multiplication by any `τ` in the Siegel upper half-space is injective on
`I → ℂ`. -/
theorem IsSiegelUpperHalf.mulVec_injective {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    Function.Injective τ.mulVec := by
  intro z₁ z₂ h
  by_contra hne
  have hsub : τ *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, h, sub_self]
  have hpos := hτ.im_star_dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hsub, dotProduct_zero, Complex.zero_im] at hpos
  exact lt_irrefl 0 hpos

namespace SiegelUpperHalfSpace

/-- Bundled conic combination `a • τ + b • τ'` (`0 < a`, `0 ≤ b`) on
`Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def conicComb (τ τ' : SiegelUpperHalfSpace I) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    SiegelUpperHalfSpace I :=
  ofIsSiegelUpperHalf (τ.isSiegelUpperHalf.smul_add_smul τ'.isSiegelUpperHalf ha hb)

/-- Unfolding identity for `SiegelUpperHalfSpace.conicComb`. -/
theorem conicComb_def (τ τ' : SiegelUpperHalfSpace I) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    conicComb τ τ' ha hb =
      ofIsSiegelUpperHalf (τ.isSiegelUpperHalf.smul_add_smul τ'.isSiegelUpperHalf ha hb) := (rfl)

/-- Underlying matrix of `SiegelUpperHalfSpace.conicComb τ τ' ha hb`. -/
@[simp, grind =]
theorem val_conicComb (τ τ' : SiegelUpperHalfSpace I) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (conicComb τ τ' ha hb).val = a • τ.val + b • τ'.val := (rfl)

/-- Bundled translation `τ + B` of `τ : Matrix.SiegelUpperHalfSpace I` by a real symmetric matrix
`B : Matrix I I ℝ`. -/
noncomputable def vaddSymm (τ : SiegelUpperHalfSpace I) (B : Matrix I I ℝ) (hB : B.IsSymm) :
    SiegelUpperHalfSpace I :=
  ofIsSiegelUpperHalf (τ.isSiegelUpperHalf.add_map_ofReal hB)

/-- Unfolding identity for `SiegelUpperHalfSpace.vaddSymm`. -/
theorem vaddSymm_def (τ : SiegelUpperHalfSpace I) (B : Matrix I I ℝ) (hB : B.IsSymm) :
    vaddSymm τ B hB = ofIsSiegelUpperHalf (τ.isSiegelUpperHalf.add_map_ofReal hB) := (rfl)

/-- Underlying matrix of `SiegelUpperHalfSpace.vaddSymm τ B hB`. -/
@[simp, grind =]
theorem val_vaddSymm (τ : SiegelUpperHalfSpace I) (B : Matrix I I ℝ) (hB : B.IsSymm) :
    (vaddSymm τ B hB).val = τ.val + B.map Complex.ofReal := (rfl)

end SiegelUpperHalfSpace

end OperationsFintype

section OperationsDecidableOnly

variable {I : Type*} [DecidableEq I]

/-- The imaginary identity matrix `Complex.I • 1` belongs to the Siegel upper half-space. -/
theorem IsSiegelUpperHalf.I_smul_one :
    (Complex.I • (1 : Matrix I I ℂ)).IsSiegelUpperHalf := by
  refine ⟨isSymm_one.smul Complex.I, ?_⟩
  have him : (Complex.I • (1 : Matrix I I ℂ)).map Complex.im = (1 : Matrix I I ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [him]
  exact PosDef.one

/-- On any nonempty index set `I`, `-Complex.I • 1` is symmetric with negative definite imaginary
part and therefore does not belong to the Siegel upper half-space. -/
theorem not_isSiegelUpperHalf_neg_I_smul_one [Nonempty I] :
    ¬ (-(Complex.I • (1 : Matrix I I ℂ))).IsSiegelUpperHalf := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  have hd := h.posDef_im.diag_pos (i := i)
  have him : ((-(Complex.I • (1 : Matrix I I ℂ))).map Complex.im) i i = -1 := by
    simp
  rw [him] at hd
  linarith

end OperationsDecidableOnly

section OperationsDecidableFintype

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Real congruence closure: if `τ` belongs to the Siegel upper half-space and
`A : Matrix.GeneralLinearGroup I ℝ`, then `A τ Aᵀ` (embedded via `Complex.ofReal`) belongs to the
Siegel upper half-space. -/
theorem IsSiegelUpperHalf.conj_generalLinearGroup {τ : Matrix I I ℂ}
    (hτ : τ.IsSiegelUpperHalf) (A : GeneralLinearGroup I ℝ) :
    (((A : Matrix I I ℝ).map Complex.ofReal) * τ *
      ((A : Matrix I I ℝ)ᵀ.map Complex.ofReal)).IsSiegelUpperHalf := by
  let Ac : Matrix I I ℂ := (A : Matrix I I ℝ).map Complex.ofReal
  have hsymm : (Ac * τ * ((A : Matrix I I ℝ)ᵀ.map Complex.ofReal)).IsSymm := by
    rw [IsSymm, transpose_map, transpose_mul, transpose_mul, transpose_transpose, hτ.isSymm.eq,
      Matrix.mul_assoc]
  refine ⟨hsymm, ?_⟩
  have him : (Ac * τ * ((A : Matrix I I ℝ)ᵀ.map Complex.ofReal)).map Complex.im =
      (A : Matrix I I ℝ) * (τ.map Complex.im) * (A : Matrix I I ℝ)ᵀ := by
    ext i j; simp [Ac, Matrix.mul_apply, Finset.sum_mul]
  rw [him]
  have hconj : (A : Matrix I I ℝ)ᵀ = (A : Matrix I I ℝ)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial]
  rw [hconj]
  exact hτ.posDef_im.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit A.isUnit)

/-- Every matrix `τ` in the Siegel upper half-space is invertible in `Matrix I I ℂ`. -/
theorem IsSiegelUpperHalf.isUnit {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    IsUnit τ :=
  mulVec_injective_iff_isUnit.mp hτ.mulVec_injective

/-- Every matrix `τ` in the Siegel upper half-space has invertible determinant. -/
theorem IsSiegelUpperHalf.isUnit_det {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    IsUnit τ.det :=
  (isUnit_iff_isUnit_det τ).mp hτ.isUnit

/-- Every matrix `τ` in the Siegel upper half-space has nonzero determinant. -/
theorem IsSiegelUpperHalf.det_ne_zero {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    τ.det ≠ 0 :=
  hτ.isUnit_det.ne_zero

/-- Weyl inversion: if `τ` belongs to the Siegel upper half-space, then `-τ⁻¹` belongs to the
Siegel upper half-space. -/
theorem IsSiegelUpperHalf.neg_inv {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (-τ⁻¹).IsSiegelUpperHalf := by
  have hdet : IsUnit τ.det := hτ.isUnit_det
  have hnsym : (-τ⁻¹).IsSymm := by
    rw [IsSymm, transpose_neg, transpose_nonsing_inv, hτ.isSymm.eq]
  refine ⟨hnsym, PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hnsym.map Complex.im)) fun x hx ↦ ?_⟩
  change 0 < x ⬝ᵥ ((-τ⁻¹).map Complex.im *ᵥ x)
  let xc : I → ℂ := fun i ↦ (x i : ℂ)
  let z : I → ℂ := τ⁻¹ *ᵥ xc
  have hτz : τ *ᵥ z = xc := by
    rw [mulVec_mulVec, mul_nonsing_inv τ hdet, one_mulVec]
  have hz : z ≠ 0 := by
    intro hz0
    apply hx
    ext i
    have hi := congrFun hτz i
    rw [hz0, mulVec_zero, Pi.zero_apply] at hi
    exact Complex.ofReal_injective hi.symm
  have h1 : x ⬝ᵥ ((-τ⁻¹).map Complex.im *ᵥ x) = (xc ⬝ᵥ (-z)).im := by
    simp [xc, z, dotProduct, mulVec]
  have h2 : xc ⬝ᵥ (-z) = -star (star z ⬝ᵥ (τ *ᵥ z)) := by
    rw [← hτz]
    simp only [dotProduct, Pi.neg_apply, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_neg, Finset.sum_neg_distrib]
    have hconj_τz : ∀ i, (starRingEnd ℂ) ((τ *ᵥ z) i) = xc i := fun i ↦ by rw [hτz]; simp [xc]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hconj_τz i, ← hτz, mul_comm]
  rw [h1, h2, Complex.star_def, Complex.neg_im, Complex.conj_im, neg_neg]
  exact hτ.im_star_dotProduct_mulVec_pos hz

namespace SiegelUpperHalfSpace

/-- The basepoint `Complex.I • 1` in `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def imagOne : SiegelUpperHalfSpace I :=
  ofIsSiegelUpperHalf IsSiegelUpperHalf.I_smul_one

/-- Unfolding identity for `SiegelUpperHalfSpace.imagOne`. -/
theorem imagOne_def :
    (imagOne : SiegelUpperHalfSpace I) =
      ofIsSiegelUpperHalf IsSiegelUpperHalf.I_smul_one := (rfl)

/-- Underlying matrix of `SiegelUpperHalfSpace.imagOne`. -/
@[simp, grind =]
theorem val_imagOne :
    (imagOne : SiegelUpperHalfSpace I).val = Complex.I • (1 : Matrix I I ℂ) := (rfl)

/-- The Siegel upper half-space is inhabited by `Complex.I • 1`. -/
noncomputable instance instInhabited : Inhabited (SiegelUpperHalfSpace I) :=
  ⟨imagOne⟩

/-- Bundled `GL_I(ℝ)` congruence `A τ Aᵀ` on `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def conjGL (A : GeneralLinearGroup I ℝ) (τ : SiegelUpperHalfSpace I) :
    SiegelUpperHalfSpace I :=
  ofIsSiegelUpperHalf (τ.isSiegelUpperHalf.conj_generalLinearGroup A)

/-- Unfolding identity for `SiegelUpperHalfSpace.conjGL`. -/
theorem conjGL_def (A : GeneralLinearGroup I ℝ) (τ : SiegelUpperHalfSpace I) :
    conjGL A τ = ofIsSiegelUpperHalf (τ.isSiegelUpperHalf.conj_generalLinearGroup A) := (rfl)

/-- Underlying matrix of `SiegelUpperHalfSpace.conjGL A τ`. -/
@[simp, grind =]
theorem val_conjGL (A : GeneralLinearGroup I ℝ) (τ : SiegelUpperHalfSpace I) :
    (conjGL A τ).val =
      ((A : Matrix I I ℝ).map Complex.ofReal) * τ.val *
        ((A : Matrix I I ℝ)ᵀ.map Complex.ofReal) := (rfl)

/-- Bundled Weyl inversion `τ ↦ -τ⁻¹` on `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def weylInv (τ : SiegelUpperHalfSpace I) : SiegelUpperHalfSpace I :=
  ofIsSiegelUpperHalf τ.isSiegelUpperHalf.neg_inv

/-- Unfolding identity for `SiegelUpperHalfSpace.weylInv`. -/
theorem weylInv_def (τ : SiegelUpperHalfSpace I) :
    weylInv τ = ofIsSiegelUpperHalf τ.isSiegelUpperHalf.neg_inv := (rfl)

/-- Underlying matrix of `SiegelUpperHalfSpace.weylInv τ`. -/
@[simp, grind =]
theorem val_weylInv (τ : SiegelUpperHalfSpace I) :
    (weylInv τ).val = -τ.val⁻¹ := (rfl)

/-- Weyl inversion `τ ↦ -τ⁻¹` is an involution on `Matrix.SiegelUpperHalfSpace I`. -/
@[simp]
theorem weylInv_weylInv (τ : SiegelUpperHalfSpace I) :
    weylInv (weylInv τ) = τ := by
  ext1
  simp only [val_weylInv]
  have hdet : IsUnit τ.val.det := τ.isSiegelUpperHalf.isUnit_det
  have hdet_neg : IsUnit (-τ.val⁻¹).det := τ.isSiegelUpperHalf.neg_inv.isUnit_det
  have hmul : (-τ.val⁻¹) * (-τ.val) = 1 := by
    rw [neg_mul_neg, nonsing_inv_mul τ.val hdet]
  have hinv := congrArg ((-τ.val⁻¹)⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet_neg, Matrix.one_mul, Matrix.mul_one] at hinv
  rw [← hinv, neg_neg]

variable (I) in
/-- Weyl inversion packaged as a self-equivalence of `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def weylInvEquiv :
    SiegelUpperHalfSpace I ≃ SiegelUpperHalfSpace I where
  toFun := weylInv
  invFun := weylInv
  left_inv := weylInv_weylInv
  right_inv := weylInv_weylInv

/-- Evaluation of `weylInvEquiv I` at `τ : SiegelUpperHalfSpace I`. -/
@[simp]
theorem weylInvEquiv_apply (τ : SiegelUpperHalfSpace I) :
    weylInvEquiv I τ = weylInv τ := (rfl)

variable (I) in
/-- The inverse of `weylInvEquiv I` is `weylInvEquiv I`. -/
@[simp]
theorem weylInvEquiv_symm :
    (weylInvEquiv I).symm = weylInvEquiv I := (rfl)

end SiegelUpperHalfSpace

end OperationsDecidableFintype

section NontrivialFintype

variable {I : Type*} [Fintype I]

namespace SiegelUpperHalfSpace

/-- On any nonempty finite index set `I`, `Matrix.SiegelUpperHalfSpace I` is nontrivial (for
instance `Complex.I • 1 ≠ (2 : ℝ) • (Complex.I • 1)`). -/
instance instNontrivial [Nonempty I] :
    Nontrivial (SiegelUpperHalfSpace I) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨imagOne,
    ofIsSiegelUpperHalf (IsSiegelUpperHalf.I_smul_one.smul (a := 2) zero_lt_two), fun h ↦ ?_⟩
  have hii := congrArg (fun τ : SiegelUpperHalfSpace I ↦ (τ.val i i).im) h
  simp at hii

end SiegelUpperHalfSpace

end NontrivialFintype

/-! ### Concrete Non-Vacuity and Non-Tautology Witnesses -/

/-- Concrete `2 × 2` complex matrix with positive definite imaginary part `I_2` that fails
symmetry (`M 0 1 = 1 ≠ 0 = M 1 0`), witnessing independence of the symmetry condition in
`Matrix.IsSiegelUpperHalf`. -/
def nonSymmUpperHalfWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then Complex.I else 0

/-- The entrywise imaginary part of `nonSymmUpperHalfWitness` is positive definite (in fact `1`). -/
theorem posDef_im_nonSymmUpperHalfWitness :
    (nonSymmUpperHalfWitness.map Complex.im).PosDef := by
  have him : nonSymmUpperHalfWitness.map Complex.im = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonSymmUpperHalfWitness]
  rw [him]
  exact PosDef.one

/-- `nonSymmUpperHalfWitness` does not belong to the Siegel upper half-space because it fails
symmetry. -/
theorem not_isSiegelUpperHalf_nonSymmUpperHalfWitness :
    ¬ nonSymmUpperHalfWitness.IsSiegelUpperHalf := by
  intro h
  have h01 := h.isSymm.apply 0 1
  simp [nonSymmUpperHalfWitness] at h01

end Matrix
