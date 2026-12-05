module

public import PaperLib.NumberTheory.Automorphic.Factor
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Picard Complex `2`-Ball, Automorphy Factors, and Holomorphic Jacobian

Holomorphic geometry and automorphy factors on the Picard complex `2`-ball
`ball = {(u, v) ∈ ℂ × ℂ | 2 Re(v) + |u|² < 0}` associated to the signature-`(2, 1)` Hermitian
matrix `H = !![0, 1, 0; 1, 0, 0; 0, 0, 1]`. We construct the positive-similitude unitary group
`GUPlus ≤ GL(3, ℂ)` containing `UnitarySimilitude.U H`, prove non-vanishing of the automorphy
denominator `denom` and invariance of `ball` under the fractional linear action `rawAct`, build the
scalar factor of automorphy `scalarFactor`, the holomorphic `2 × 2` Jacobian `jacobianMat` with
exact determinant `det(jacobianMat g z) = det(g) * denom(g, z)⁻³`, second-derivative identities
for `jacobianMat`, the contragredient rank-`2` factor of automorphy `rank2Factor`, the spaces of
weight-`(0, k)` and weight-`(1, k)` Picard modular forms `PicardScalarForm` and `PicardForm1k`,
and the explicit unitary involution witness `swapElem`.

## Main declarations

- `PicardBall.H`, `PicardBall.HGL`, `PicardBall.GUPlus`, `PicardBall.uToGUPlus`,
  `PicardBall.conjTranspose_mul_H_mul`
- `PicardBall.ball`, `PicardBall.isOpen_ball`, `PicardBall.projLift`, `PicardBall.denom`,
  `PicardBall.rawAct`, `PicardBall.denom_ne_zero`, `PicardBall.rawAct_mem_ball`,
  `PicardBall.scalarFactor`
- `PicardBall.partialU`, `PicardBall.partialV`, `PicardBall.partialCoord`, `PicardBall.denomGrad`,
  `PicardBall.jacobianMat`, `PicardBall.det_jacobianMat`, `PicardBall.jacobianMat_mul`,
  `PicardBall.partialCoord_jacobianMat`, `PicardBall.jacobianGL`, `PicardBall.rank2Factor`,
  `PicardBall.det_rank2Factor`
- `PicardBall.PicardScalarForm`, `PicardBall.PicardForm1k`, `PicardBall.swapElem`,
  `PicardBall.jacobianMat_H_zero_neg_one`, `PicardBall.rank2Factor_swapElem_zero_neg_one`
-/

@[expose] public section

open Matrix

namespace PicardBall

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-! ### Signature-`(2, 1)` Hermitian form, `GU⁺(H)`, and `U(H)` -/

/-- The signature-`(2, 1)` Hermitian matrix `!![0, 1, 0; 1, 0, 0; 0, 0, 1]` over `ℂ`. -/
def H : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- Definitional unfolding of `PicardBall.H`. -/
theorem H_def : H = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by rfl

@[simp, grind =] theorem H_apply (i j : Fin 3) :
    H i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `H` is Hermitian (`Hᴴ = H`). -/
@[simp] theorem H_conjTranspose : Hᴴ = H := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-- `H` is symmetric (`Hᵀ = H`). -/
@[simp] theorem H_transpose : Hᵀ = H := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transpose_apply]

/-- `H` is involutive (`H * H = 1`). -/
@[simp] theorem H_mul_H : H * H = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `H` has determinant `-1` (signature `(2, 1)`). -/
@[simp] theorem det_H : H.det = -1 := by rw [Matrix.det_fin_three]; simp

/-- `H` bundled as an involutive element of `GL (Fin 3) ℂ`. -/
def HGL : GL (Fin 3) ℂ := ⟨H, H, H_mul_H, H_mul_H⟩

/-- Definitional unfolding of `PicardBall.HGL`. -/
theorem HGL_def : HGL = ⟨H, H, H_mul_H, H_mul_H⟩ := by rfl

@[simp, grind =] theorem coe_HGL : (HGL : Matrix (Fin 3) (Fin 3) ℂ) = H := by rfl

@[simp] theorem HGL_mul_self : HGL * HGL = 1 := Units.ext H_mul_H

@[simp] theorem HGL_inv : HGL⁻¹ = HGL := inv_eq_of_mul_eq_one_right HGL_mul_self

/-- `H` is a unit in `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem isUnit_H : IsUnit H := HGL.isUnit

/-- Scalar multiplication on `H` is faithful. -/
instance instHasFaithfulSMulFormH : UnitarySimilitude.HasFaithfulSMulForm H :=
  UnitarySimilitude.HasFaithfulSMulForm.of_isUnit isUnit_H

/-- Subgroup `GU⁺(H) ≤ GL(3, ℂ)` of unitary similitudes of `H` with positive real multiplier. -/
def GUPlus : Subgroup (GL (Fin 3) ℂ) where
  carrier := {g | ∃ hg : g ∈ UnitarySimilitude.GU H,
    (UnitarySimilitude.similitude H ⟨g, hg⟩ : ℂ).im = 0 ∧
      0 < (UnitarySimilitude.similitude H ⟨g, hg⟩ : ℂ).re}
  one_mem' := ⟨(UnitarySimilitude.GU H).one_mem,
    by change (UnitarySimilitude.similitude H 1 : ℂ).im = 0; simp,
    by change 0 < (UnitarySimilitude.similitude H 1 : ℂ).re; simp⟩
  mul_mem' := by
    rintro a b ⟨ha, haim, hare⟩ ⟨hb, hbim, hbre⟩
    have hm : (⟨a * b, (UnitarySimilitude.GU H).mul_mem ha hb⟩ : UnitarySimilitude.GU H) =
        ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    refine ⟨(UnitarySimilitude.GU H).mul_mem ha hb, ?_, ?_⟩
    · rw [hm, UnitarySimilitude.similitude_mul, Units.val_mul, Complex.mul_im, haim, hbim]; ring
    · rw [hm, UnitarySimilitude.similitude_mul, Units.val_mul, Complex.mul_re, haim, hbim,
        mul_zero, sub_zero]
      exact mul_pos hare hbre
  inv_mem' := by
    rintro g ⟨hg, hgim, hgre⟩
    have hi : (⟨g⁻¹, (UnitarySimilitude.GU H).inv_mem hg⟩ : UnitarySimilitude.GU H) =
        ⟨g, hg⟩⁻¹ := rfl
    refine ⟨(UnitarySimilitude.GU H).inv_mem hg, ?_, ?_⟩
    · rw [hi, UnitarySimilitude.similitude_inv, Units.val_inv_eq_inv_val, Complex.inv_im, hgim,
        neg_zero, zero_div]
    · rw [hi, UnitarySimilitude.similitude_inv, Units.val_inv_eq_inv_val, Complex.inv_re]
      exact div_pos hgre (Complex.normSq_pos.mpr (Units.ne_zero _))

/-- Definitional unfolding of the carrier of `GUPlus`. -/
theorem GUPlus_def : (GUPlus : Set (GL (Fin 3) ℂ)) =
    {g | ∃ hg : g ∈ UnitarySimilitude.GU H,
      (UnitarySimilitude.similitude H ⟨g, hg⟩ : ℂ).im = 0 ∧
        0 < (UnitarySimilitude.similitude H ⟨g, hg⟩ : ℂ).re} := by rfl

@[simp, grind =] theorem mem_GUPlus_iff {g : GL (Fin 3) ℂ} :
    g ∈ GUPlus ↔ ∃ hg : g ∈ UnitarySimilitude.GU H,
      (UnitarySimilitude.similitude H ⟨g, hg⟩ : ℂ).im = 0 ∧
        0 < (UnitarySimilitude.similitude H ⟨g, hg⟩ : ℂ).re := Iff.rfl

/-- `GUPlus` is contained in `UnitarySimilitude.GU H`. -/
theorem GUPlus_le_GU : GUPlus ≤ UnitarySimilitude.GU H := fun _ hg ↦ hg.1

/-- Inclusion homomorphism `GUPlus →* UnitarySimilitude.GU H`. -/
def guPlusToGU : GUPlus →* UnitarySimilitude.GU H := Subgroup.inclusion GUPlus_le_GU

/-- Definitional unfolding of `guPlusToGU`. -/
theorem guPlusToGU_def : guPlusToGU = Subgroup.inclusion GUPlus_le_GU := by rfl

@[simp, grind =] theorem coe_guPlusToGU (g : GUPlus) : (guPlusToGU g).1 = g.1 := by rfl

/-- The similitude multiplier of `g : GUPlus` has zero imaginary part. -/
theorem im_similitude (g : GUPlus) :
    (UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩ : ℂ).im = 0 := g.2.2.1

/-- The similitude multiplier of `g : GUPlus` has strictly positive real part. -/
theorem re_similitude_pos (g : GUPlus) :
    0 < (UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩ : ℂ).re := g.2.2.2

/-- The unitary group `UnitarySimilitude.U H` is a subgroup of `GUPlus`. -/
theorem U_le_GUPlus : UnitarySimilitude.U H ≤ GUPlus := fun g hg ↦ by
  obtain ⟨hgGU, hsim⟩ := UnitarySimilitude.mem_U_iff_mem_GU_and_similitude_eq_one.mp hg
  exact ⟨hgGU, by simp [hsim], by simp [hsim]⟩

/-- Inclusion homomorphism `UnitarySimilitude.U H →* GUPlus`. -/
def uToGUPlus : UnitarySimilitude.U H →* GUPlus := Subgroup.inclusion U_le_GUPlus

/-- Definitional unfolding of `uToGUPlus`. -/
theorem uToGUPlus_def : uToGUPlus = Subgroup.inclusion U_le_GUPlus := by rfl

@[simp, grind =] theorem coe_uToGUPlus (g : UnitarySimilitude.U H) : (uToGUPlus g).1 = g.1 := by rfl

/-- Adjoint similitude identity `gᴴ * H * g = μ • H` for `g : GUPlus`. -/
theorem conjTranspose_mul_H_mul (g : GUPlus) :
    g.1.1ᴴ * H * g.1.1 = (UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩ : ℂ) • H := by
  set μ : ℂˣ := UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩
  have hrel : g.1.1 * H * g.1.1ᴴ = (μ : ℂ) • H :=
    UnitarySimilitude.mul_form_mul_conjTranspose ⟨g.1, g.2.1⟩
  have hleft : (((μ⁻¹ : ℂˣ) : ℂ) • (g.1.1 * H)) * (g.1.1ᴴ * H) = 1 := calc
    (((μ⁻¹ : ℂˣ) : ℂ) • (g.1.1 * H)) * (g.1.1ᴴ * H)
        = ((μ⁻¹ : ℂˣ) : ℂ) • ((g.1.1 * H * g.1.1ᴴ) * H) := by simp [Matrix.mul_assoc]
    _ = (((μ⁻¹ : ℂˣ) : ℂ) * (μ : ℂ)) • (H * H) := by rw [hrel, Matrix.smul_mul, smul_smul]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, H_mul_H, one_smul]
  have hmul := congrArg (· * ((μ : ℂ) • H)) (mul_eq_one_comm.mp hleft)
  simpa [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← Units.val_mul] using hmul

/-! ### The Picard complex `2`-ball, projective lift, and `GUPlus`-action -/

/-- The Picard complex `2`-ball `{(u, v) ∈ ℂ × ℂ | Re(v + star v + u * star u) < 0}`. -/
def ball : Set (ℂ × ℂ) := {z | (z.2 + star z.2 + z.1 * star z.1).re < 0}

/-- Definitional unfolding of `PicardBall.ball`. -/
theorem ball_def : ball = {z | (z.2 + star z.2 + z.1 * star z.1).re < 0} := by rfl

/-- The Hermitian quadratic expression `v + star v + u * star u` is purely real. -/
theorem im_hermitianQuad (z : ℂ × ℂ) : (z.2 + star z.2 + z.1 * star z.1).im = 0 := by
  simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.conj_re]
  ring

/-- Explicit real-part formula `Re(v + star v + u * star u) = 2 * Re(v) + normSq(u)`. -/
theorem re_hermitianQuad (z : ℂ × ℂ) :
    (z.2 + star z.2 + z.1 * star z.1).re = 2 * z.2.re + Complex.normSq z.1 := by
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re, Complex.conj_im,
    Complex.normSq_apply]; ring

/-- Membership in `ball` characterized by `2 * z.2.re + Complex.normSq z.1 < 0`. -/
@[simp, grind =] theorem mem_ball_iff {z : ℂ × ℂ} :
    z ∈ ball ↔ 2 * z.2.re + Complex.normSq z.1 < 0 := by
  rw [ball_def, Set.mem_ofPred_eq, re_hermitianQuad]

/-- Defining real-part characterization of `z ∈ ball`. -/
theorem mem_ball_iff_re {z : ℂ × ℂ} :
    z ∈ ball ↔ (z.2 + star z.2 + z.1 * star z.1).re < 0 := Iff.rfl

/-- The Picard complex `2`-ball is an open subset of `ℂ × ℂ`. -/
theorem isOpen_ball : IsOpen ball := by
  have hcont : Continuous (fun z : ℂ × ℂ ↦ 2 * z.2.re + Complex.normSq z.1) :=
    (continuous_const.mul (Complex.continuous_re.comp continuous_snd)).add
      (Complex.continuous_normSq.comp continuous_fst)
  have heq : ball = (fun z : ℂ × ℂ ↦ 2 * z.2.re + Complex.normSq z.1) ⁻¹' Set.Iio 0 := by
    ext z; simp
  exact heq ▸ isOpen_Iio.preimage hcont

/-- Explicit basepoint `(0, -1) ∈ ball`. -/
theorem zero_neg_one_mem_ball : ((0 : ℂ), (-1 : ℂ)) ∈ ball := by simp

/-- Second explicit point `(1, -2) ∈ ball`. -/
theorem one_neg_two_mem_ball : ((1 : ℂ), (-2 : ℂ)) ∈ ball := by norm_num [mem_ball_iff]

/-- `ball` is nonempty. -/
theorem ball_nonempty : ball.Nonempty := ⟨(0, -1), zero_neg_one_mem_ball⟩

/-- Projective lift `projLift (u, v) = ![v, 1, u]` in `ℂ³`. -/
def projLift (z : ℂ × ℂ) : Fin 3 → ℂ := ![z.2, 1, z.1]

/-- Definitional unfolding of `projLift`. -/
theorem projLift_def (z : ℂ × ℂ) : projLift z = ![z.2, 1, z.1] := by rfl

@[simp, grind =] theorem projLift_zero (z : ℂ × ℂ) : projLift z 0 = z.2 := by rfl

@[simp, grind =] theorem projLift_one (z : ℂ × ℂ) : projLift z 1 = 1 := by rfl

@[simp, grind =] theorem projLift_two (z : ℂ × ℂ) : projLift z 2 = z.1 := by rfl

/-- Injectivity of `projLift : ℂ × ℂ → (Fin 3 → ℂ)`. -/
theorem projLift_injective : Function.Injective projLift := fun _ _ h ↦
  Prod.ext (by simpa using congrFun h 2) (by simpa using congrFun h 0)

private lemma star_dotProduct_H_mulVec (w : Fin 3 → ℂ) :
    star w ⬝ᵥ (H *ᵥ w) = star (w 0) * w 1 + star (w 1) * w 0 + star (w 2) * w 2 := by
  have hw0 : (H *ᵥ w) 0 = w 1 := by simp [mulVec, dotProduct]
  have hw1 : (H *ᵥ w) 1 = w 0 := by simp [mulVec, dotProduct]
  have hw2 : (H *ᵥ w) 2 = w 2 := by simp [mulVec, dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, hw0, hw1, hw2]

/-- Hermitian pairing `star (projLift z) ⬝ᵥ (H *ᵥ projLift z) = z.2 + star z.2 + z.1 * star z.1`. -/
theorem star_projLift_dotProduct_H_mulVec (z : ℂ × ℂ) :
    star (projLift z) ⬝ᵥ (H *ᵥ projLift z) = z.2 + star z.2 + z.1 * star z.1 := by
  rw [star_dotProduct_H_mulVec]; simp only [projLift_zero, projLift_one, projLift_two, star_one]
  ring

/-- Automorphy denominator `denom g (u, v) = g 1 0 * v + g 1 1 + g 1 2 * u`. -/
def denom (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) : ℂ := g 1 0 * z.2 + g 1 1 + g 1 2 * z.1

/-- Definitional unfolding of `denom`. -/
theorem denom_def (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    denom g z = g 1 0 * z.2 + g 1 1 + g 1 2 * z.1 := by rfl

@[simp, grind =] theorem denom_one (z : ℂ × ℂ) : denom 1 z = 1 := by simp [denom_def]

/-- Component `0` of `g *ᵥ projLift z`. -/
theorem mulVec_projLift_zero (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    (g *ᵥ projLift z) 0 = g 0 0 * z.2 + g 0 1 + g 0 2 * z.1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Component `1` of `g *ᵥ projLift z` equals `denom g z`. -/
theorem mulVec_projLift_one (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    (g *ᵥ projLift z) 1 = denom g z := by
  simp [mulVec, dotProduct, Fin.sum_univ_three, denom_def]

/-- Component `2` of `g *ᵥ projLift z`. -/
theorem mulVec_projLift_two (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    (g *ᵥ projLift z) 2 = g 2 0 * z.2 + g 2 1 + g 2 2 * z.1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Fractional linear map `rawAct g (u, v)` on `ℂ × ℂ` associated to `g : Matrix (Fin 3) (Fin 3) ℂ`.
-/
noncomputable def rawAct (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) / denom g z,
   (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) / denom g z)

/-- Definitional unfolding of `rawAct`. -/
theorem rawAct_def (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    rawAct g z = ((g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) / denom g z,
      (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) / denom g z) := by rfl

@[simp, grind =] theorem fst_rawAct (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    (rawAct g z).1 = (g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) / denom g z := by rfl

@[simp, grind =] theorem snd_rawAct (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    (rawAct g z).2 = (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) / denom g z := by rfl

@[simp, grind =] theorem rawAct_one (z : ℂ × ℂ) : rawAct 1 z = z := by ext <;> simp [rawAct_def]

/-- Projective equivariance `projLift (rawAct g z) = (denom g z)⁻¹ • (g *ᵥ projLift z)`. -/
theorem projLift_rawAct {g : Matrix (Fin 3) (Fin 3) ℂ} {z : ℂ × ℂ} (hz : denom g z ≠ 0) :
    projLift (rawAct g z) = (denom g z)⁻¹ • (g *ᵥ projLift z) := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl
  · simp [projLift_zero, snd_rawAct, mulVec_projLift_zero, div_eq_inv_mul]
  · simp [projLift_one, mulVec_projLift_one, inv_mul_cancel₀ hz]
  · simp [projLift_two, fst_rawAct, mulVec_projLift_two, div_eq_inv_mul]

/-- Cocycle multiplicativity of `denom` whenever `denom g₂ z ≠ 0`. -/
theorem denom_mul {g₁ g₂ : Matrix (Fin 3) (Fin 3) ℂ} {z : ℂ × ℂ} (hz : denom g₂ z ≠ 0) :
    denom (g₁ * g₂) z = denom g₁ (rawAct g₂ z) * denom g₂ z := by
  have h := congrFun (congrArg (g₁ *ᵥ ·) (projLift_rawAct hz)) 1
  rw [mulVec_smul, mulVec_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_projLift_one,
    mulVec_projLift_one] at h
  calc
    denom (g₁ * g₂) z = denom g₂ z * ((denom g₂ z)⁻¹ * denom (g₁ * g₂) z) := by
      rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    _ = denom g₁ (rawAct g₂ z) * denom g₂ z := by rw [← h, mul_comm]

/-- Composition law `rawAct (g₁ * g₂) z = rawAct g₁ (rawAct g₂ z)` when denominators are nonzero. -/
theorem rawAct_mul {g₁ g₂ : Matrix (Fin 3) (Fin 3) ℂ} {z : ℂ × ℂ} (hz₂ : denom g₂ z ≠ 0)
    (hz₁ : denom g₁ (rawAct g₂ z) ≠ 0) :
    rawAct (g₁ * g₂) z = rawAct g₁ (rawAct g₂ z) := by
  apply projLift_injective
  have h12 : denom (g₁ * g₂) z ≠ 0 := by rw [denom_mul hz₂]; exact mul_ne_zero hz₁ hz₂
  rw [projLift_rawAct h12, projLift_rawAct hz₁, projLift_rawAct hz₂, mulVec_smul, mulVec_mulVec,
    smul_smul, denom_mul hz₂, mul_inv]

private lemma re_star_mulVec_dotProduct_H_lt_zero (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) :
    (star (g.1.1 *ᵥ projLift z) ⬝ᵥ (H *ᵥ (g.1.1 *ᵥ projLift z))).re < 0 := by
  have hadj : star (g.1.1 *ᵥ projLift z) ⬝ᵥ (H *ᵥ (g.1.1 *ᵥ projLift z)) =
      (UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩ : ℂ) *
        (z.2 + star z.2 + z.1 * star z.1) := calc
    star (g.1.1 *ᵥ projLift z) ⬝ᵥ (H *ᵥ (g.1.1 *ᵥ projLift z))
        = star (projLift z) ⬝ᵥ ((g.1.1ᴴ * H * g.1.1) *ᵥ projLift z) := by
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
    _ = star (projLift z) ⬝ᵥ
          (((UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩ : ℂ) • H) *ᵥ projLift z) := by
          rw [conjTranspose_mul_H_mul g]
    _ = (UnitarySimilitude.similitude H ⟨g.1, g.2.1⟩ : ℂ) *
          (z.2 + star z.2 + z.1 * star z.1) := by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, star_projLift_dotProduct_H_mulVec]
  rw [hadj, Complex.mul_re, im_similitude g, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg (re_similitude_pos g) (mem_ball_iff_re.mp hz)

/-- Non-vanishing of the automorphy denominator `denom g.1.1 z ≠ 0` for `g : GUPlus` and `z ∈ ball`.
-/
theorem denom_ne_zero (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) : denom g.1.1 z ≠ 0 := by
  intro hzero
  have hlt := re_star_mulVec_dotProduct_H_lt_zero g hz
  rw [star_dotProduct_H_mulVec, mulVec_projLift_one, hzero, star_zero, mul_zero, zero_mul, add_zero,
    zero_add] at hlt
  have hge : 0 ≤ (star ((g.1.1 *ᵥ projLift z) 2) * (g.1.1 *ᵥ projLift z) 2).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  linarith

/-- `rawAct g.1.1` maps `ball` into `ball` for every `g : GUPlus`. -/
theorem rawAct_mem_ball (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) : rawAct g.1.1 z ∈ ball := by
  rw [mem_ball_iff_re, ← star_projLift_dotProduct_H_mulVec, projLift_rawAct (denom_ne_zero g hz)]
  set w := g.1.1 *ᵥ projLift z
  set j := denom g.1.1 z
  have hj : j ≠ 0 := denom_ne_zero g hz
  have hscale : star (j⁻¹ • w) ⬝ᵥ (H *ᵥ (j⁻¹ • w)) =
      (((Complex.normSq j)⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ (H *ᵥ w)) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [star_inv₀, mul_comm, ← mul_inv, Complex.star_def, Complex.mul_conj, Complex.ofReal_inv]
  rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Complex.normSq_pos.mpr hj))
    (re_star_mulVec_dotProduct_H_lt_zero g hz)

/-- Left group action of `GUPlus` on `↥ball` via `rawAct`. -/
noncomputable instance instMulActionGUPlusBall : MulAction GUPlus ↥ball where
  smul g z := ⟨rawAct g.1.1 z.1, rawAct_mem_ball g z.2⟩
  one_smul z := Subtype.ext (rawAct_one z.1)
  mul_smul g₁ g₂ z := Subtype.ext <|
    rawAct_mul (denom_ne_zero g₂ z.2) (denom_ne_zero g₁ (rawAct_mem_ball g₂ z.2))

@[simp, grind =] theorem coe_smul_ball (g : GUPlus) (z : ↥ball) :
    ((g • z : ↥ball) : ℂ × ℂ) = rawAct g.1.1 z.1 := by rfl

/-- Restricted left group action of `UnitarySimilitude.U H` on `↥ball` along `uToGUPlus`. -/
noncomputable instance instMulActionUBall : MulAction (UnitarySimilitude.U H) ↥ball :=
  MulAction.compHom ↥ball uToGUPlus

/-- Definitional unfolding of the `UnitarySimilitude.U H`-action on `↥ball`. -/
theorem u_smul_ball_def (g : UnitarySimilitude.U H) (z : ↥ball) : g • z = uToGUPlus g • z := by rfl

@[simp, grind =] theorem coe_u_smul_ball (g : UnitarySimilitude.U H) (z : ↥ball) :
    ((g • z : ↥ball) : ℂ × ℂ) = rawAct g.1.1 z.1 := by rfl

/-- `denom g` is entire (`Differentiable ℂ`) on `ℂ × ℂ`. -/
theorem differentiable_denom (g : Matrix (Fin 3) (Fin 3) ℂ) : Differentiable ℂ (denom g) := fun _ ↦
  ((((differentiableAt_const (g 1 0)).fun_mul differentiableAt_snd).fun_add
    (differentiableAt_const (g 1 1))).fun_add
    ((differentiableAt_const (g 1 2)).fun_mul differentiableAt_fst))

/-- `rawAct g` is complex-differentiable at `z` whenever `denom g z ≠ 0`. -/
theorem differentiableAt_rawAct {g : Matrix (Fin 3) (Fin 3) ℂ} {z : ℂ × ℂ} (hz : denom g z ≠ 0) :
    DifferentiableAt ℂ (rawAct g) z := by
  have hnum2 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ g 2 0 * w.2 + g 2 1 + g 2 2 * w.1) z :=
    (((differentiableAt_const (g 2 0)).fun_mul differentiableAt_snd).fun_add
      (differentiableAt_const (g 2 1))).fun_add
      ((differentiableAt_const (g 2 2)).fun_mul differentiableAt_fst)
  have hnum0 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ g 0 0 * w.2 + g 0 1 + g 0 2 * w.1) z :=
    (((differentiableAt_const (g 0 0)).fun_mul differentiableAt_snd).fun_add
      (differentiableAt_const (g 0 1))).fun_add
      ((differentiableAt_const (g 0 2)).fun_mul differentiableAt_fst)
  have hinv : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ (denom g w)⁻¹) z :=
    (differentiable_denom g z).inv hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ (rawAct g w).1) z := by
    simpa only [fst_rawAct, div_eq_mul_inv] using hnum2.fun_mul hinv
  have h2 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ (rawAct g w).2) z := by
    simpa only [snd_rawAct, div_eq_mul_inv] using hnum0.fun_mul hinv
  exact h1.prodMk h2

/-- `rawAct g.1.1` is holomorphic (`DifferentiableOn ℂ`) on `ball` for every `g : GUPlus`. -/
theorem differentiableOn_rawAct (g : GUPlus) : DifferentiableOn ℂ (rawAct g.1.1) ball :=
  fun _ hz ↦ (differentiableAt_rawAct (denom_ne_zero g hz)).differentiableWithinAt

/-- Scalar factor of automorphy `j_P : AutomorphyFactor GUPlus ↥ball ℂˣ` given by `denom`. -/
noncomputable def scalarFactor : AutomorphyFactor GUPlus ↥ball ℂˣ where
  toFun g z := Units.mk0 (denom g.1.1 z.1) (denom_ne_zero g z.2)
  map_one' z := Units.ext (denom_one z.1)
  map_mul' _ g₂ z := Units.ext (denom_mul (denom_ne_zero g₂ z.2))

/-- Definitional unfolding of `scalarFactor` at `(g, z)`. -/
theorem scalarFactor_def (g : GUPlus) (z : ↥ball) :
    scalarFactor g z = Units.mk0 (denom g.1.1 z.1) (denom_ne_zero g z.2) := by rfl

@[simp, grind =] theorem val_scalarFactor_apply (g : GUPlus) (z : ↥ball) :
    ((scalarFactor g z : ℂˣ) : ℂ) = denom g.1.1 z.1 := by rfl

/-! ### Holomorphic partial derivatives, Jacobian matrix, and rank-`2` automorphy factor -/

/-- Complex partial derivative `∂φ/∂u` at `z = (u, v) ∈ ℂ × ℂ`. -/
noncomputable def partialU (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := deriv (fun u : ℂ ↦ φ (u, z.2)) z.1

/-- Complex partial derivative `∂φ/∂v` at `z = (u, v) ∈ ℂ × ℂ`. -/
noncomputable def partialV (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := deriv (fun v : ℂ ↦ φ (z.1, v)) z.2

/-- Definitional unfolding of `partialU`. -/
theorem partialU_def (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    partialU φ z = deriv (fun u : ℂ ↦ φ (u, z.2)) z.1 := by rfl

/-- Definitional unfolding of `partialV`. -/
theorem partialV_def (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    partialV φ z = deriv (fun v : ℂ ↦ φ (z.1, v)) z.2 := by rfl

/-- When `φ` is complex-differentiable at `z`, `partialU φ z = fderiv ℂ φ z (1, 0)`. -/
theorem partialU_eq_fderiv {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hφ : DifferentiableAt ℂ φ z) :
    partialU φ z = fderiv ℂ φ z (1, 0) :=
  ((hφ.hasFDerivAt).comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

/-- When `φ` is complex-differentiable at `z`, `partialV φ z = fderiv ℂ φ z (0, 1)`. -/
theorem partialV_eq_fderiv {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hφ : DifferentiableAt ℂ φ z) :
    partialV φ z = fderiv ℂ φ z (0, 1) :=
  ((hφ.hasFDerivAt).comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

/-- Decomposition `fderiv ℂ φ z (du, dv) = partialU φ z * du + partialV φ z * dv`. -/
theorem fderiv_apply_eq_partialU_add_partialV {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hφ : DifferentiableAt ℂ φ z) (du dv : ℂ) :
    fderiv ℂ φ z (du, dv) = partialU φ z * du + partialV φ z * dv := by
  have hvec : (du, dv) = du • ((1 : ℂ), (0 : ℂ)) + dv • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [hvec, (fderiv ℂ φ z).map_add, (fderiv ℂ φ z).map_smul, (fderiv ℂ φ z).map_smul,
    ← partialU_eq_fderiv hφ, ← partialV_eq_fderiv hφ, smul_eq_mul, smul_eq_mul]; ring

/-- If `φ : ℂ × ℂ → ℂ` is holomorphic on `ball`, then `partialU φ` is holomorphic on `ball`. -/
theorem differentiableOn_partialU {φ : ℂ × ℂ → ℂ} (hφ : DifferentiableOn ℂ φ ball) :
    DifferentiableOn ℂ (partialU φ) ball :=
  (((hφ.analyticOnNhd_of_finiteDimensional isOpen_ball).fderiv.differentiableOn).clm_apply
    (differentiableOn_const ((1 : ℂ), (0 : ℂ)))).congr fun _ hz ↦
      partialU_eq_fderiv (hφ.differentiableAt (isOpen_ball.mem_nhds hz))

/-- If `φ : ℂ × ℂ → ℂ` is holomorphic on `ball`, then `partialV φ` is holomorphic on `ball`. -/
theorem differentiableOn_partialV {φ : ℂ × ℂ → ℂ} (hφ : DifferentiableOn ℂ φ ball) :
    DifferentiableOn ℂ (partialV φ) ball :=
  (((hφ.analyticOnNhd_of_finiteDimensional isOpen_ball).fderiv.differentiableOn).clm_apply
    (differentiableOn_const ((0 : ℂ), (1 : ℂ)))).congr fun _ hz ↦
      partialV_eq_fderiv (hφ.differentiableAt (isOpen_ball.mem_nhds hz))

/-- Congruence for `partialU` on `ball`. -/
theorem partialU_congr_on_ball {φ₁ φ₂ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hz : z ∈ ball)
    (h : Set.EqOn φ₁ φ₂ ball) : partialU φ₁ z = partialU φ₂ z := by
  have hcont : ContinuousAt (fun u : ℂ ↦ (u, z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have hev : (fun u ↦ φ₁ (u, z.2)) =ᶠ[nhds z.1] (fun u ↦ φ₂ (u, z.2)) :=
    Filter.eventually_of_mem (hcont.preimage_mem_nhds (isOpen_ball.mem_nhds hz)) fun _ hu ↦ h hu
  exact hev.deriv_eq

/-- Congruence for `partialV` on `ball`. -/
theorem partialV_congr_on_ball {φ₁ φ₂ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hz : z ∈ ball)
    (h : Set.EqOn φ₁ φ₂ ball) : partialV φ₁ z = partialV φ₂ z := by
  have hcont : ContinuousAt (fun v : ℂ ↦ (z.1, v)) z.2 := continuousAt_const.prodMk continuousAt_id
  have hev : (fun v ↦ φ₁ (z.1, v)) =ᶠ[nhds z.2] (fun v ↦ φ₂ (z.1, v)) :=
    Filter.eventually_of_mem (hcont.preimage_mem_nhds (isOpen_ball.mem_nhds hz)) fun _ hv ↦ h hv
  exact hev.deriv_eq

private lemma hasDerivAt_slice_u {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ φ z) :
    HasDerivAt (fun u ↦ φ (u, z.2)) (partialU φ z) z.1 := by
  rw [partialU_eq_fderiv h]
  exact h.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

private lemma hasDerivAt_slice_v {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : DifferentiableAt ℂ φ z) :
    HasDerivAt (fun v ↦ φ (z.1, v)) (partialV φ z) z.2 := by
  rw [partialV_eq_fderiv h]
  exact h.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))

/-- Chain rule for `partialU` of a holomorphic composition `φ ∘ ψ`. -/
theorem partialU_comp {φ : ℂ × ℂ → ℂ} {ψ : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ}
    (hφ : DifferentiableAt ℂ φ (ψ z)) (hψ : DifferentiableAt ℂ ψ z) :
    partialU (φ ∘ ψ) z =
      partialU φ (ψ z) * partialU (fun w ↦ (ψ w).1) z +
        partialV φ (ψ z) * partialU (fun w ↦ (ψ w).2) z :=
  ((hφ.hasFDerivAt).comp_hasDerivAt z.1
    ((hasDerivAt_slice_u hψ.fst).prodMk (hasDerivAt_slice_u hψ.snd))).deriv.trans
    (fderiv_apply_eq_partialU_add_partialV hφ _ _)

/-- Chain rule for `partialV` of a holomorphic composition `φ ∘ ψ`. -/
theorem partialV_comp {φ : ℂ × ℂ → ℂ} {ψ : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ}
    (hφ : DifferentiableAt ℂ φ (ψ z)) (hψ : DifferentiableAt ℂ ψ z) :
    partialV (φ ∘ ψ) z =
      partialU φ (ψ z) * partialV (fun w ↦ (ψ w).1) z +
        partialV φ (ψ z) * partialV (fun w ↦ (ψ w).2) z :=
  ((hφ.hasFDerivAt).comp_hasDerivAt z.2
    ((hasDerivAt_slice_v hψ.fst).prodMk (hasDerivAt_slice_v hψ.snd))).deriv.trans
    (fderiv_apply_eq_partialU_add_partialV hφ _ _)

/-- Indexed complex partial derivative on `ℂ × ℂ` (`0 ↦ ∂/∂u`, `1 ↦ ∂/∂v`). -/
noncomputable def partialCoord : Fin 2 → (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ
  | 0 => partialU
  | 1 => partialV

@[simp, grind =] theorem partialCoord_zero (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    partialCoord 0 φ z = partialU φ z := by rfl

@[simp, grind =] theorem partialCoord_one (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    partialCoord 1 φ z = partialV φ z := by rfl

/-- Congruence on `ball` for `partialCoord`. -/
theorem partialCoord_congr_on_ball (q : Fin 2) {φ₁ φ₂ : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hz : z ∈ ball) (h : Set.EqOn φ₁ φ₂ ball) :
    partialCoord q φ₁ z = partialCoord q φ₂ z := by
  rcases fin2_cases q with rfl | rfl
  · exact partialU_congr_on_ball hz h
  · exact partialV_congr_on_ball hz h

/-- `partialCoord` annihilates constant functions. -/
@[simp] theorem partialCoord_const (q : Fin 2) (c : ℂ) (z : ℂ × ℂ) :
    partialCoord q (fun _ : ℂ × ℂ ↦ c) z = 0 := by
  rcases fin2_cases q with rfl | rfl <;> simp [partialCoord_zero, partialCoord_one,
    partialU_def, partialV_def]

/-- Additivity of `partialCoord` for complex-differentiable functions. -/
theorem partialCoord_add {φ₁ φ₂ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (q : Fin 2)
    (h₁ : DifferentiableAt ℂ φ₁ z) (h₂ : DifferentiableAt ℂ φ₂ z) :
    partialCoord q (fun w ↦ φ₁ w + φ₂ w) z = partialCoord q φ₁ z + partialCoord q φ₂ z := by
  rcases fin2_cases q with rfl | rfl
  · exact ((hasDerivAt_slice_u h₁).fun_add (hasDerivAt_slice_u h₂)).deriv
  · exact ((hasDerivAt_slice_v h₁).fun_add (hasDerivAt_slice_v h₂)).deriv

/-- Product rule for `partialCoord` of complex-differentiable functions. -/
theorem partialCoord_mul {φ₁ φ₂ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (q : Fin 2)
    (h₁ : DifferentiableAt ℂ φ₁ z) (h₂ : DifferentiableAt ℂ φ₂ z) :
    partialCoord q (fun w ↦ φ₁ w * φ₂ w) z =
      partialCoord q φ₁ z * φ₂ z + φ₁ z * partialCoord q φ₂ z := by
  rcases fin2_cases q with rfl | rfl
  · exact ((hasDerivAt_slice_u h₁).fun_mul (hasDerivAt_slice_u h₂)).deriv
  · exact ((hasDerivAt_slice_v h₁).fun_mul (hasDerivAt_slice_v h₂)).deriv

/-- Constant gradient vector `![g 1 2, g 1 0]` of `(u, v) ↦ denom g (u, v)`. -/
def denomGrad (g : Matrix (Fin 3) (Fin 3) ℂ) : Fin 2 → ℂ := ![g 1 2, g 1 0]

/-- Definitional unfolding of `denomGrad`. -/
theorem denomGrad_def (g : Matrix (Fin 3) (Fin 3) ℂ) : denomGrad g = ![g 1 2, g 1 0] := by rfl

@[simp, grind =] theorem denomGrad_zero (g : Matrix (Fin 3) (Fin 3) ℂ) :
    denomGrad g 0 = g 1 2 := by rfl

@[simp, grind =] theorem denomGrad_one (g : Matrix (Fin 3) (Fin 3) ℂ) :
    denomGrad g 1 = g 1 0 := by rfl

/-- Holomorphic `2 × 2` Jacobian matrix of `rawAct g` at `z = (u, v)`. -/
noncomputable def jacobianMat (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![partialU (fun w ↦ (rawAct g w).1) z, partialV (fun w ↦ (rawAct g w).1) z;
     partialU (fun w ↦ (rawAct g w).2) z, partialV (fun w ↦ (rawAct g w).2) z]

/-- Definitional unfolding of `jacobianMat`. -/
theorem jacobianMat_def (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    jacobianMat g z =
      !![partialU (fun w ↦ (rawAct g w).1) z, partialV (fun w ↦ (rawAct g w).1) z;
         partialU (fun w ↦ (rawAct g w).2) z, partialV (fun w ↦ (rawAct g w).2) z] := by rfl

@[simp, grind =] theorem jacobianMat_zero_zero (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    jacobianMat g z 0 0 = partialU (fun w ↦ (rawAct g w).1) z := by rfl

@[simp, grind =] theorem jacobianMat_zero_one (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    jacobianMat g z 0 1 = partialV (fun w ↦ (rawAct g w).1) z := by rfl

@[simp, grind =] theorem jacobianMat_one_zero (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    jacobianMat g z 1 0 = partialU (fun w ↦ (rawAct g w).2) z := by rfl

@[simp, grind =] theorem jacobianMat_one_one (g : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ × ℂ) :
    jacobianMat g z 1 1 = partialV (fun w ↦ (rawAct g w).2) z := by rfl

@[simp] theorem jacobianMat_one (z : ℂ × ℂ) : jacobianMat 1 z = 1 := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [partialU_def, partialV_def]

private lemma hasDerivAt_affine (α β x : ℂ) : HasDerivAt (fun t : ℂ ↦ α * t + β) α x := by
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' x).const_mul α).fun_add
    (hasDerivAt_const x β)

private lemma deriv_affine_div (α β γ δ x : ℂ) (h : γ * x + δ ≠ 0) :
    deriv (fun t : ℂ ↦ (α * t + β) / (γ * t + δ)) x =
      (α * (γ * x + δ) - (α * x + β) * γ) / (γ * x + δ) ^ 2 :=
  ((hasDerivAt_affine α β x).fun_div (hasDerivAt_affine γ δ x) h).deriv

private lemma partialU_affine_div_denom (g : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3)
    {z : ℂ × ℂ} (hz : denom g z ≠ 0) :
    partialU (fun w ↦ (g a 0 * w.2 + g a 1 + g a 2 * w.1) / denom g w) z =
      (g a 2 * denom g z - (g a 0 * z.2 + g a 1 + g a 2 * z.1) * g 1 2) / denom g z ^ 2 := by
  have hju : g 1 2 * z.1 + (g 1 0 * z.2 + g 1 1) ≠ 0 := by
    simpa [denom_def, add_comm, add_left_comm, add_assoc] using hz
  rw [partialU_def]
  have hf : (fun u : ℂ ↦ (g a 0 * z.2 + g a 1 + g a 2 * u) / denom g (u, z.2)) =
      fun u : ℂ ↦ (g a 2 * u + (g a 0 * z.2 + g a 1)) / (g 1 2 * u + (g 1 0 * z.2 + g 1 1)) := by
    ext u; simp only [denom_def]; congr 1 <;> ring
  rw [hf, deriv_affine_div _ _ _ _ _ hju]; congr 1 <;> simp only [denom_def] <;> ring

private lemma partialV_affine_div_denom (g : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3)
    {z : ℂ × ℂ} (hz : denom g z ≠ 0) :
    partialV (fun w ↦ (g a 0 * w.2 + g a 1 + g a 2 * w.1) / denom g w) z =
      (g a 0 * denom g z - (g a 0 * z.2 + g a 1 + g a 2 * z.1) * g 1 0) / denom g z ^ 2 := by
  have hjv : g 1 0 * z.2 + (g 1 1 + g 1 2 * z.1) ≠ 0 := by
    simpa [denom_def, add_assoc] using hz
  rw [partialV_def]
  have hf : (fun v : ℂ ↦ (g a 0 * v + g a 1 + g a 2 * z.1) / denom g (z.1, v)) =
      fun v : ℂ ↦ (g a 0 * v + (g a 1 + g a 2 * z.1)) / (g 1 0 * v + (g 1 1 + g 1 2 * z.1)) := by
    ext v; simp only [denom_def]; congr 1 <;> ring
  rw [hf, deriv_affine_div _ _ _ _ _ hjv]; congr 1 <;> simp only [denom_def] <;> ring

/-- Explicit rational formula for `denom g z ^ 2 • jacobianMat g z` whenever `denom g z ≠ 0`. -/
theorem denom_sq_smul_jacobianMat_of_denom_ne_zero {g : Matrix (Fin 3) (Fin 3) ℂ} {z : ℂ × ℂ}
    (hz : denom g z ≠ 0) :
    denom g z ^ 2 • jacobianMat g z =
      !![g 2 2 * denom g z - (g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) * g 1 2,
         g 2 0 * denom g z - (g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) * g 1 0;
         g 0 2 * denom g z - (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) * g 1 2,
         g 0 0 * denom g z - (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) * g 1 0] := by
  have hsq : denom g z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp [jacobianMat_zero_zero, fst_rawAct, partialU_affine_div_denom g 2 hz,
      mul_div_cancel₀ _ hsq]
  · simp [jacobianMat_zero_one, fst_rawAct, partialV_affine_div_denom g 2 hz,
      mul_div_cancel₀ _ hsq]
  · simp [jacobianMat_one_zero, snd_rawAct, partialU_affine_div_denom g 0 hz,
      mul_div_cancel₀ _ hsq]
  · simp [jacobianMat_one_one, snd_rawAct, partialV_affine_div_denom g 0 hz,
      mul_div_cancel₀ _ hsq]

/-- Explicit rational formula for `denom g.1.1 z ^ 2 • jacobianMat g.1.1 z` on `ball`. -/
theorem denom_sq_smul_jacobianMat (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) :
    denom g.1.1 z ^ 2 • jacobianMat g.1.1 z =
      !![g.1.1 2 2 * denom g.1.1 z - (g.1.1 2 0 * z.2 + g.1.1 2 1 + g.1.1 2 2 * z.1) * g.1.1 1 2,
         g.1.1 2 0 * denom g.1.1 z - (g.1.1 2 0 * z.2 + g.1.1 2 1 + g.1.1 2 2 * z.1) * g.1.1 1 0;
         g.1.1 0 2 * denom g.1.1 z - (g.1.1 0 0 * z.2 + g.1.1 0 1 + g.1.1 0 2 * z.1) * g.1.1 1 2,
         g.1.1 0 0 * denom g.1.1 z - (g.1.1 0 0 * z.2 + g.1.1 0 1 + g.1.1 0 2 * z.1) * g.1.1 1 0] :=
  denom_sq_smul_jacobianMat_of_denom_ne_zero (denom_ne_zero g hz)

/-- Exact Jacobian determinant identity `det (jacobianMat g z) = det g * (denom g z)⁻¹ ^ 3`
whenever `denom g z ≠ 0`. -/
theorem det_jacobianMat_of_denom_ne_zero {g : Matrix (Fin 3) (Fin 3) ℂ} {z : ℂ × ℂ}
    (hz : denom g z ≠ 0) :
    Matrix.det (jacobianMat g z) = g.det * (denom g z)⁻¹ ^ 3 := by
  have hscaled := congrArg Matrix.det (denom_sq_smul_jacobianMat_of_denom_ne_zero hz)
  rw [Matrix.det_smul, Fintype.card_fin] at hscaled
  have hrhs :
      Matrix.det
        !![g 2 2 * denom g z - (g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) * g 1 2,
           g 2 0 * denom g z - (g 2 0 * z.2 + g 2 1 + g 2 2 * z.1) * g 1 0;
           g 0 2 * denom g z - (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) * g 1 2,
           g 0 0 * denom g z - (g 0 0 * z.2 + g 0 1 + g 0 2 * z.1) * g 1 0] =
        g.det * denom g z := by
    rw [Matrix.det_fin_two, Matrix.det_fin_three]; simp only [of_apply, cons_val_zero,
      cons_val_one, denom_def]; ring
  rw [hrhs] at hscaled
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hz))
  rw [hscaled]; field_simp [hz]

/-- Exact Jacobian determinant identity `det (jacobianMat g.1.1 z) = det g.1.1 * (denom g.1.1 z)⁻³`
for `g : GUPlus` and `z ∈ ball`. -/
theorem det_jacobianMat (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) :
    Matrix.det (jacobianMat g.1.1 z) = g.1.1.det * (denom g.1.1 z)⁻¹ ^ 3 :=
  det_jacobianMat_of_denom_ne_zero (denom_ne_zero g hz)

/-- Non-vanishing of `det (jacobianMat g.1.1 z)` for `g : GUPlus` and `z ∈ ball`. -/
theorem det_jacobianMat_ne_zero (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) :
    Matrix.det (jacobianMat g.1.1 z) ≠ 0 := by
  rw [det_jacobianMat g hz]
  exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g.1)
    (pow_ne_zero 3 (inv_ne_zero (denom_ne_zero g hz)))

/-- Holomorphic chain rule `jacobianMat (g₁ * g₂).1.1 z = jacobianMat g₁.1.1 (rawAct g₂.1.1 z) *
jacobianMat g₂.1.1 z` for `g₁, g₂ : GUPlus` and `z ∈ ball`. -/
theorem jacobianMat_mul (g₁ g₂ : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) :
    jacobianMat (g₁ * g₂).1.1 z =
      jacobianMat g₁.1.1 (rawAct g₂.1.1 z) * jacobianMat g₂.1.1 z := by
  have heq1 : Set.EqOn (fun w ↦ (rawAct (g₁ * g₂).1.1 w).1)
      ((fun w ↦ (rawAct g₁.1.1 w).1) ∘ rawAct g₂.1.1) ball := fun w hw ↦ by
    change (rawAct (g₁.1.1 * g₂.1.1) w).1 = (rawAct g₁.1.1 (rawAct g₂.1.1 w)).1
    rw [rawAct_mul (denom_ne_zero g₂ hw) (denom_ne_zero g₁ (rawAct_mem_ball g₂ hw))]
  have heq2 : Set.EqOn (fun w ↦ (rawAct (g₁ * g₂).1.1 w).2)
      ((fun w ↦ (rawAct g₁.1.1 w).2) ∘ rawAct g₂.1.1) ball := fun w hw ↦ by
    change (rawAct (g₁.1.1 * g₂.1.1) w).2 = (rawAct g₁.1.1 (rawAct g₂.1.1 w)).2
    rw [rawAct_mul (denom_ne_zero g₂ hw) (denom_ne_zero g₁ (rawAct_mem_ball g₂ hw))]
  have hd2 : DifferentiableAt ℂ (rawAct g₂.1.1) z :=
    differentiableAt_rawAct (denom_ne_zero g₂ hz)
  have hd1 : DifferentiableAt ℂ (rawAct g₁.1.1) (rawAct g₂.1.1 z) :=
    differentiableAt_rawAct (denom_ne_zero g₁ (rawAct_mem_ball g₂ hz))
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp only [jacobianMat_zero_zero, Matrix.mul_apply, Fin.sum_univ_two, jacobianMat_zero_one,
      jacobianMat_one_zero]
    rw [partialU_congr_on_ball hz heq1, partialU_comp hd1.fst hd2]
  · simp only [jacobianMat_zero_one, Matrix.mul_apply, Fin.sum_univ_two, jacobianMat_zero_zero,
      jacobianMat_one_one]
    rw [partialV_congr_on_ball hz heq1, partialV_comp hd1.fst hd2]
  · simp only [jacobianMat_one_zero, Matrix.mul_apply, Fin.sum_univ_two, jacobianMat_one_one,
      jacobianMat_zero_zero]
    rw [partialU_congr_on_ball hz heq2, partialU_comp hd1.snd hd2]
  · simp only [jacobianMat_one_one, Matrix.mul_apply, Fin.sum_univ_two, jacobianMat_one_zero,
      jacobianMat_zero_one]
    rw [partialV_congr_on_ball hz heq2, partialV_comp hd1.snd hd2]

/-- Partial derivative of `w ↦ denom g.1.1 w ^ m` on `ball`. -/
theorem partialCoord_denom_zpow (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) (m : ℤ) (q : Fin 2) :
    partialCoord q (fun w ↦ denom g.1.1 w ^ m) z =
      (m : ℂ) * denom g.1.1 z ^ (m - 1) * denomGrad g.1.1 q := by
  have hj : denom g.1.1 z ≠ 0 := denom_ne_zero g hz
  rcases fin2_cases q with rfl | rfl
  · have hdu : HasDerivAt (fun u : ℂ ↦ denom g.1.1 (u, z.2)) (g.1.1 1 2) z.1 := by
      have hf : (fun u : ℂ ↦ denom g.1.1 (u, z.2)) =
          fun u : ℂ ↦ g.1.1 1 2 * u + (g.1.1 1 0 * z.2 + g.1.1 1 1) := by
        ext u; simp only [denom_def]; ring
      exact hf ▸ hasDerivAt_affine _ _ z.1
    exact ((hasDerivAt_zpow m (denom g.1.1 z) (Or.inl hj)).comp z.1 hdu).deriv
  · have hdv : HasDerivAt (fun v : ℂ ↦ denom g.1.1 (z.1, v)) (g.1.1 1 0) z.2 := by
      have hf : (fun v : ℂ ↦ denom g.1.1 (z.1, v)) =
          fun v : ℂ ↦ g.1.1 1 0 * v + (g.1.1 1 1 + g.1.1 1 2 * z.1) := by
        ext v; simp only [denom_def]; ring
      exact hf ▸ hasDerivAt_affine _ _ z.2
    exact ((hasDerivAt_zpow m (denom g.1.1 z) (Or.inl hj)).comp z.2 hdv).deriv

private lemma deriv_numer_div_sq (Np jp α β γ δ x : ℂ) (hj : γ * x + δ ≠ 0) :
    deriv (fun t : ℂ ↦ (Np * (γ * t + δ) - (α * t + β) * jp) / (γ * t + δ) ^ 2) x =
      -(γ * x + δ)⁻¹ *
        (γ * ((Np * (γ * x + δ) - (α * x + β) * jp) / (γ * x + δ) ^ 2) +
          jp * ((α * (γ * x + δ) - (α * x + β) * γ) / (γ * x + δ) ^ 2)) := by
  have hd := hasDerivAt_affine γ δ x
  have hn := hasDerivAt_affine α β x
  have hnum := (hd.const_mul Np).fun_sub (hn.mul_const jp)
  have hden : HasDerivAt (fun t : ℂ ↦ (γ * t + δ) ^ 2)
      (γ * (γ * x + δ) + (γ * x + δ) * γ) x := by
    simpa only [sq] using hd.fun_mul hd
  rw [(hnum.fun_div hden (pow_ne_zero 2 hj)).deriv]; field_simp [hj]; ring

private lemma partialCoord_affine_second (g : GUPlus) (a : Fin 3) {z : ℂ × ℂ} (hz : z ∈ ball)
    (p q : Fin 2) :
    partialCoord q (fun w ↦ partialCoord p
      (fun w' ↦ (g.1.1 a 0 * w'.2 + g.1.1 a 1 + g.1.1 a 2 * w'.1) / denom g.1.1 w') w) z =
      -(denom g.1.1 z)⁻¹ *
        (denomGrad g.1.1 q * partialCoord p
          (fun w' ↦ (g.1.1 a 0 * w'.2 + g.1.1 a 1 + g.1.1 a 2 * w'.1) / denom g.1.1 w') z +
        denomGrad g.1.1 p * partialCoord q
          (fun w' ↦ (g.1.1 a 0 * w'.2 + g.1.1 a 1 + g.1.1 a 2 * w'.1) / denom g.1.1 w') z) := by
  have hj : denom g.1.1 z ≠ 0 := denom_ne_zero g hz
  have hdu (Np jp : ℂ) : deriv (fun u : ℂ ↦ (Np * denom g.1.1 (u, z.2) -
      (g.1.1 a 0 * z.2 + g.1.1 a 1 + g.1.1 a 2 * u) * jp) / denom g.1.1 (u, z.2) ^ 2) z.1 =
      -(denom g.1.1 z)⁻¹ * (g.1.1 1 2 * ((Np * denom g.1.1 z -
        (g.1.1 a 0 * z.2 + g.1.1 a 1 + g.1.1 a 2 * z.1) * jp) / denom g.1.1 z ^ 2) +
        jp * ((g.1.1 a 2 * denom g.1.1 z -
          (g.1.1 a 0 * z.2 + g.1.1 a 1 + g.1.1 a 2 * z.1) * g.1.1 1 2) / denom g.1.1 z ^ 2)) := by
    have hd_eq : g.1.1 1 2 * z.1 + (g.1.1 1 0 * z.2 + g.1.1 1 1) = denom g.1.1 z := by
      simp only [denom_def]; ring
    have hf : (fun u : ℂ ↦ (Np * denom g.1.1 (u, z.2) -
        (g.1.1 a 0 * z.2 + g.1.1 a 1 + g.1.1 a 2 * u) * jp) / denom g.1.1 (u, z.2) ^ 2) =
        fun u : ℂ ↦ (Np * (g.1.1 1 2 * u + (g.1.1 1 0 * z.2 + g.1.1 1 1)) -
          (g.1.1 a 2 * u + (g.1.1 a 0 * z.2 + g.1.1 a 1)) * jp) /
          (g.1.1 1 2 * u + (g.1.1 1 0 * z.2 + g.1.1 1 1)) ^ 2 := by
      ext u; simp only [denom_def]; congr 1 <;> ring
    rw [hf, deriv_numer_div_sq _ _ _ _ _ _ _ (by rwa [hd_eq]), hd_eq]
    simp only [div_eq_mul_inv]; ring
  have hdv (Np jp : ℂ) : deriv (fun v : ℂ ↦ (Np * denom g.1.1 (z.1, v) -
      (g.1.1 a 0 * v + g.1.1 a 1 + g.1.1 a 2 * z.1) * jp) / denom g.1.1 (z.1, v) ^ 2) z.2 =
      -(denom g.1.1 z)⁻¹ * (g.1.1 1 0 * ((Np * denom g.1.1 z -
        (g.1.1 a 0 * z.2 + g.1.1 a 1 + g.1.1 a 2 * z.1) * jp) / denom g.1.1 z ^ 2) +
        jp * ((g.1.1 a 0 * denom g.1.1 z -
          (g.1.1 a 0 * z.2 + g.1.1 a 1 + g.1.1 a 2 * z.1) * g.1.1 1 0) / denom g.1.1 z ^ 2)) := by
    have hd_eq : g.1.1 1 0 * z.2 + (g.1.1 1 1 + g.1.1 1 2 * z.1) = denom g.1.1 z := by
      simp only [denom_def]; ring
    have hf : (fun v : ℂ ↦ (Np * denom g.1.1 (z.1, v) -
        (g.1.1 a 0 * v + g.1.1 a 1 + g.1.1 a 2 * z.1) * jp) / denom g.1.1 (z.1, v) ^ 2) =
        fun v : ℂ ↦ (Np * (g.1.1 1 0 * v + (g.1.1 1 1 + g.1.1 1 2 * z.1)) -
          (g.1.1 a 0 * v + (g.1.1 a 1 + g.1.1 a 2 * z.1)) * jp) /
          (g.1.1 1 0 * v + (g.1.1 1 1 + g.1.1 1 2 * z.1)) ^ 2 := by
      ext v; simp only [denom_def]; congr 1 <;> ring
    rw [hf, deriv_numer_div_sq _ _ _ _ _ _ _ (by rwa [hd_eq]), hd_eq]
    simp only [div_eq_mul_inv]; ring
  have heqU : Set.EqOn
      (fun w ↦ partialU (fun w' ↦ (g.1.1 a 0 * w'.2 + g.1.1 a 1 + g.1.1 a 2 * w'.1) /
        denom g.1.1 w') w)
      (fun w ↦ (g.1.1 a 2 * denom g.1.1 w -
        (g.1.1 a 0 * w.2 + g.1.1 a 1 + g.1.1 a 2 * w.1) * g.1.1 1 2) / denom g.1.1 w ^ 2) ball :=
    fun _ hw ↦ partialU_affine_div_denom g.1.1 a (denom_ne_zero g hw)
  have heqV : Set.EqOn
      (fun w ↦ partialV (fun w' ↦ (g.1.1 a 0 * w'.2 + g.1.1 a 1 + g.1.1 a 2 * w'.1) /
        denom g.1.1 w') w)
      (fun w ↦ (g.1.1 a 0 * denom g.1.1 w -
        (g.1.1 a 0 * w.2 + g.1.1 a 1 + g.1.1 a 2 * w.1) * g.1.1 1 0) / denom g.1.1 w ^ 2) ball :=
    fun _ hw ↦ partialV_affine_div_denom g.1.1 a (denom_ne_zero g hw)
  rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
  · dsimp only [partialCoord, denomGrad, Matrix.cons_val_zero]
    rw [partialU_congr_on_ball hz heqU, partialU_affine_div_denom g.1.1 a hj, partialU_def, hdu]
  · dsimp only [partialCoord, denomGrad, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [partialV_congr_on_ball hz heqU, partialU_affine_div_denom g.1.1 a hj,
      partialV_affine_div_denom g.1.1 a hj, partialV_def, hdv]
  · dsimp only [partialCoord, denomGrad, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [partialU_congr_on_ball hz heqV, partialV_affine_div_denom g.1.1 a hj,
      partialU_affine_div_denom g.1.1 a hj, partialU_def, hdu]
  · dsimp only [partialCoord, denomGrad, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [partialV_congr_on_ball hz heqV, partialV_affine_div_denom g.1.1 a hj, partialV_def, hdv]

/-- Every entry of `jacobianMat g.1.1` is complex-differentiable at each `z ∈ ball`. -/
theorem differentiableAt_jacobianMat (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) (r p : Fin 2) :
    DifferentiableAt ℂ (fun w ↦ jacobianMat g.1.1 w r p) z := by
  have h1 := differentiableOn_fst.comp (differentiableOn_rawAct g) (Set.mapsTo_univ _ _)
  have h2 := differentiableOn_snd.comp (differentiableOn_rawAct g) (Set.mapsTo_univ _ _)
  rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases p with rfl | rfl
  · exact (differentiableOn_partialU h1).differentiableAt (isOpen_ball.mem_nhds hz)
  · exact (differentiableOn_partialV h1).differentiableAt (isOpen_ball.mem_nhds hz)
  · exact (differentiableOn_partialU h2).differentiableAt (isOpen_ball.mem_nhds hz)
  · exact (differentiableOn_partialV h2).differentiableAt (isOpen_ball.mem_nhds hz)

/-- Exact second-derivative identity for the entries of `jacobianMat g.1.1` on `ball`. -/
theorem partialCoord_jacobianMat (g : GUPlus) {z : ℂ × ℂ} (hz : z ∈ ball) (r p q : Fin 2) :
    partialCoord q (fun w ↦ jacobianMat g.1.1 w r p) z =
      -(denom g.1.1 z)⁻¹ *
        (denomGrad g.1.1 q * jacobianMat g.1.1 z r p +
          denomGrad g.1.1 p * jacobianMat g.1.1 z r q) := by
  rcases fin2_cases r with rfl | rfl
  · have hJ (s : Fin 2) (w : ℂ × ℂ) :
        jacobianMat g.1.1 w 0 s = partialCoord s (fun w' ↦ (rawAct g.1.1 w').1) w := by
      rcases fin2_cases s with rfl | rfl <;> rfl
    simp only [hJ, fst_rawAct]; exact partialCoord_affine_second g 2 hz p q
  · have hJ (s : Fin 2) (w : ℂ × ℂ) :
        jacobianMat g.1.1 w 1 s = partialCoord s (fun w' ↦ (rawAct g.1.1 w').2) w := by
      rcases fin2_cases s with rfl | rfl <;> rfl
    simp only [hJ, snd_rawAct]; exact partialCoord_affine_second g 0 hz p q

/-- Invertible `2 × 2` Jacobian `jacobianGL g z : GL (Fin 2) ℂ` for `g : GUPlus` and `z : ↥ball`. -/
noncomputable def jacobianGL (g : GUPlus) (z : ↥ball) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (jacobianMat g.1.1 z.1) (det_jacobianMat_ne_zero g z.2)

/-- Definitional unfolding of `jacobianGL`. -/
theorem jacobianGL_def (g : GUPlus) (z : ↥ball) :
    jacobianGL g z =
      Matrix.GeneralLinearGroup.mkOfDetNeZero (jacobianMat g.1.1 z.1)
        (det_jacobianMat_ne_zero g z.2) := by rfl

@[simp, grind =] theorem coe_jacobianGL (g : GUPlus) (z : ↥ball) :
    (jacobianGL g z : Matrix (Fin 2) (Fin 2) ℂ) = jacobianMat g.1.1 z.1 := by rfl

@[simp] theorem jacobianGL_one (z : ↥ball) : jacobianGL 1 z = 1 :=
  Units.ext (jacobianMat_one z.1)

/-- Chain rule `jacobianGL (g₁ * g₂) z = jacobianGL g₁ (g₂ • z) * jacobianGL g₂ z` in
`GL (Fin 2) ℂ`. -/
theorem jacobianGL_mul (g₁ g₂ : GUPlus) (z : ↥ball) :
    jacobianGL (g₁ * g₂) z = jacobianGL g₁ (g₂ • z) * jacobianGL g₂ z :=
  Units.ext (jacobianMat_mul g₁ g₂ z.2)

/-- Determinant formula `((jacobianGL g z).det : ℂ) = g.1.1.det * (denom g.1.1 z.1)⁻¹ ^ 3`. -/
theorem val_det_jacobianGL (g : GUPlus) (z : ↥ball) :
    ((jacobianGL g z).det : ℂ) = g.1.1.det * (denom g.1.1 z.1)⁻¹ ^ 3 :=
  det_jacobianMat g z.2

/-- Bundled `GL (Fin 2) ℂ`-valued Jacobian factor of automorphy on `(GUPlus, ↥ball)`. -/
noncomputable def jacobianFactor : AutomorphyFactor GUPlus ↥ball (GL (Fin 2) ℂ) where
  toFun := jacobianGL
  map_one' := jacobianGL_one
  map_mul' := jacobianGL_mul

@[simp, grind =] theorem jacobianFactor_apply (g : GUPlus) (z : ↥ball) :
    jacobianFactor g z = jacobianGL g z := by rfl

/-- Rank-`2` contragredient factor of automorphy
`A_W(g, z) = (denom g.1.1 z.1)⁻¹ • inverseTranspose (jacobianGL g z)` in `GL (Fin 2) ℂ`. -/
noncomputable def rank2Factor : AutomorphyFactor GUPlus ↥ball (GL (Fin 2) ℂ) where
  toFun g z :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g z)⁻¹ *
      Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g z)
  map_one' z := by simp
  map_mul' g₁ g₂ z := by
    simp only [scalarFactor.apply_mul, mul_inv, map_mul, jacobianGL_mul]
    have hcomm := Matrix.GeneralLinearGroup.scalar_commute (scalarFactor g₂ z)⁻¹
      (Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₁ (g₂ • z)))
    calc
      (Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g₁ (g₂ • z))⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g₂ z)⁻¹) *
          (Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₁ (g₂ • z)) *
            Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₂ z))
          = Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g₁ (g₂ • z))⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g₂ z)⁻¹ *
                Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₁ (g₂ • z))) *
              Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₂ z) := by
            simp only [mul_assoc]
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g₁ (g₂ • z))⁻¹ *
            Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₁ (g₂ • z))) *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g₂ z)⁻¹ *
            Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g₂ z)) := by
          rw [hcomm]; simp only [mul_assoc]

/-- Definitional unfolding of `rank2Factor` at `(g, z)`. -/
theorem rank2Factor_def (g : GUPlus) (z : ↥ball) :
    rank2Factor g z =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (scalarFactor g z)⁻¹ *
        Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g z) := by rfl

/-- Underlying `2 × 2` matrix of `rank2Factor g z` via `inverseTranspose (jacobianGL g z)`. -/
@[simp, grind =] theorem coe_rank2Factor (g : GUPlus) (z : ↥ball) :
    (rank2Factor g z : Matrix (Fin 2) (Fin 2) ℂ) =
      (denom g.1.1 z.1)⁻¹ •
        (Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g z) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [rank2Factor_def, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Units.val_inv_eq_inv_val, val_scalarFactor_apply, Matrix.scalar_apply, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]

/-- Underlying `2 × 2` matrix of `rank2Factor g z` as `(denom g.1.1 z.1)⁻¹ • (jacobianMat)ᵀ⁻¹`. -/
theorem coe_rank2Factor_eq_jacobianMat (g : GUPlus) (z : ↥ball) :
    (rank2Factor g z : Matrix (Fin 2) (Fin 2) ℂ) =
      (denom g.1.1 z.1)⁻¹ • (jacobianMat g.1.1 z.1)ᵀ⁻¹ := by
  rw [coe_rank2Factor, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    Matrix.GeneralLinearGroup.coe_inv, coe_jacobianGL, Matrix.transpose_nonsing_inv]

/-- Duality `(jacobianMat g.1.1 z.1)ᵀ * (rank2Factor g z).1 = (denom g.1.1 z.1)⁻¹ • 1`. -/
theorem transpose_jacobianMat_mul_rank2Factor (g : GUPlus) (z : ↥ball) :
    (jacobianMat g.1.1 z.1)ᵀ * (rank2Factor g z : Matrix (Fin 2) (Fin 2) ℂ) =
      (denom g.1.1 z.1)⁻¹ • 1 := by
  rw [coe_rank2Factor, Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.mul_smul,
    ← coe_jacobianGL, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Exact determinant formula `((rank2Factor g z).det : ℂ) = (g.1.1.det)⁻¹ * denom g.1.1 z.1`. -/
theorem det_rank2Factor (g : GUPlus) (z : ↥ball) :
    ((rank2Factor g z).det : ℂ) = (g.1.1.det)⁻¹ * denom g.1.1 z.1 := by
  have hj : denom g.1.1 z.1 ≠ 0 := denom_ne_zero g z.2
  have hdetg : g.1.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g.1
  have hIT : ((Matrix.GeneralLinearGroup.inverseTranspose (jacobianGL g z)).det : ℂ) =
      ((jacobianGL g z).det : ℂ)⁻¹ := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.det_transpose, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv,
      Units.val_inv_eq_inv_val]
  rw [rank2Factor_def, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, val_scalarFactor_apply,
    hIT, val_det_jacobianGL]
  field_simp [hj, hdetg]

/-! ### Weight-`(0, k)` scalar forms and weight-`(1, k)` Picard modular forms -/

/-- Holomorphic scalar Picard modular form of weight `(0, k)` for `Γ ≤ GUPlus` and character `χ`. -/
structure PicardScalarForm (Γ : Subgroup GUPlus) (χ : Γ →* ℂˣ) (k : ℤ) where
  /-- Underlying function `ℂ × ℂ → ℂ`. -/
  toFun : ℂ × ℂ → ℂ
  /-- Holomorphicity on `ball`. -/
  holo' : DifferentiableOn ℂ toFun ball
  /-- Scalar weight-`(0, k)` transformation law under `Γ`. -/
  automorphic' : ∀ (γ : Γ) (z : ↥ball),
    toFun ((γ : GUPlus) • z).1 = (χ γ : ℂ) * denom γ.1.1.1 z.1 ^ k * toFun z.1

namespace PicardScalarForm

section Module
variable {Γ : Subgroup GUPlus} {χ : Γ →* ℂˣ} {k : ℤ}
/-- Function-like coercion for `PicardScalarForm Γ χ k`. -/
instance instFunLike : FunLike (PicardScalarForm Γ χ k) (ℂ × ℂ) ℂ where
  coe := toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

@[ext] theorem ext {f₁ f₂ : PicardScalarForm Γ χ k} (h : ∀ z, f₁ z = f₂ z) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Every `PicardScalarForm` is holomorphic on `ball`. -/
theorem differentiableOn_ball (f : PicardScalarForm Γ χ k) : DifferentiableOn ℂ f ball := f.holo'

/-- Automorphy transformation law for `f : PicardScalarForm Γ χ k`. -/
theorem automorphic (f : PicardScalarForm Γ χ k) (γ : Γ) (z : ↥ball) :
    f ((γ : GUPlus) • z).1 = (χ γ : ℂ) * denom γ.1.1.1 z.1 ^ k * f z.1 := f.automorphic' γ z

/-- Zero scalar Picard modular form. -/
instance instZero : Zero (PicardScalarForm Γ χ k) :=
  ⟨⟨0, differentiableOn_const 0, fun _ _ ↦ by simp⟩⟩

@[simp, grind =] theorem zero_apply (z : ℂ × ℂ) : (0 : PicardScalarForm Γ χ k) z = 0 := by rfl

/-- Pointwise addition of scalar Picard modular forms. -/
instance instAdd : Add (PicardScalarForm Γ χ k) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁ + f₂, by exact DifferentiableOn.add f₁.holo' f₂.holo', fun γ z ↦ by
    simp only [Pi.add_apply, f₁.automorphic γ z, f₂.automorphic γ z]; ring⟩⟩

@[simp, grind =] theorem add_apply (f₁ f₂ : PicardScalarForm Γ χ k) (z : ℂ × ℂ) :
    (f₁ + f₂) z = f₁ z + f₂ z := by rfl

/-- Pointwise negation of scalar Picard modular forms. -/
instance instNeg : Neg (PicardScalarForm Γ χ k) :=
  ⟨fun f ↦ ⟨-f, by exact DifferentiableOn.neg f.holo', fun γ z ↦ by
    simp only [Pi.neg_apply, f.automorphic γ z]; ring⟩⟩

@[simp, grind =] theorem neg_apply (f : PicardScalarForm Γ χ k) (z : ℂ × ℂ) :
    (-f) z = -f z := by rfl

/-- Pointwise subtraction of scalar Picard modular forms. -/
instance instSub : Sub (PicardScalarForm Γ χ k) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁ - f₂, by exact DifferentiableOn.sub f₁.holo' f₂.holo', fun γ z ↦ by
    simp only [Pi.sub_apply, f₁.automorphic γ z, f₂.automorphic γ z]; ring⟩⟩

@[simp, grind =] theorem sub_apply (f₁ f₂ : PicardScalarForm Γ χ k) (z : ℂ × ℂ) :
    (f₁ - f₂) z = f₁ z - f₂ z := by rfl

/-- Scalar multiplication by `c : ℂ` on `PicardScalarForm Γ χ k`. -/
instance instSMulComplex : SMul ℂ (PicardScalarForm Γ χ k) :=
  ⟨fun c f ↦ ⟨c • f, by exact DifferentiableOn.const_smul f.holo' c, fun γ z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, f.automorphic γ z]; ring⟩⟩

@[simp, grind =] theorem smul_apply (c : ℂ) (f : PicardScalarForm Γ χ k) (z : ℂ × ℂ) :
    (c • f) z = c * f z := by rfl

/-- `PicardScalarForm Γ χ k` forms an additive commutative group. -/
instance instAddCommGroup : AddCommGroup (PicardScalarForm Γ χ k) where
  add_assoc a b c := by ext z; exact add_assoc (a z) (b z) (c z)
  zero_add a := by ext z; exact zero_add (a z)
  add_zero a := by ext z; exact add_zero (a z)
  nsmul n a := (n : ℂ) • a
  nsmul_zero a := by ext z; change ((0 : ℕ) : ℂ) * a z = 0; simp
  nsmul_succ n a := by
    ext z; change ((n + 1 : ℕ) : ℂ) * a z = (n : ℂ) * a z + a z; push_cast; ring
  zsmul n a := (n : ℂ) • a
  zsmul_zero' a := by ext z; change ((0 : ℤ) : ℂ) * a z = 0; simp
  zsmul_succ' n a := by
    ext z; change ((n.succ : ℤ) : ℂ) * a z = (n : ℤ) * a z + a z; push_cast; ring
  zsmul_neg' n a := by
    ext z; change (Int.negSucc n : ℂ) * a z = -(((n + 1 : ℕ) : ℂ) * a z); push_cast; ring
  neg_add_cancel a := by ext z; exact neg_add_cancel (a z)
  add_comm a b := by ext z; exact add_comm (a z) (b z)
  sub_eq_add_neg a b := by ext z; exact sub_eq_add_neg (a z) (b z)

/-- `PicardScalarForm Γ χ k` is a `ℂ`-module. -/
instance instModuleComplex : Module ℂ (PicardScalarForm Γ χ k) where
  one_smul a := by ext z; simp
  mul_smul c₁ c₂ a := by ext z; simp [mul_assoc]
  smul_zero c := by ext z; simp
  smul_add c a b := by ext z; simp [mul_add]
  add_smul c₁ c₂ a := by ext z; simp [add_mul]
  zero_smul a := by ext z; simp

end Module

/-- Constant-`1` scalar Picard modular form of weight `(0, 0)` and trivial character. -/
def one (Γ : Subgroup GUPlus) : PicardScalarForm Γ 1 0 :=
  ⟨fun _ ↦ 1, differentiableOn_const 1, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem one_apply (Γ : Subgroup GUPlus) (z : ℂ × ℂ) : one Γ z = 1 := by rfl

/-- Graded multiplication of scalar Picard modular forms. -/
def mul {Γ : Subgroup GUPlus} {χ₁ χ₂ : Γ →* ℂˣ} {k₁ k₂ : ℤ}
    (s₁ : PicardScalarForm Γ χ₁ k₁) (s₂ : PicardScalarForm Γ χ₂ k₂) :
    PicardScalarForm Γ (χ₁ * χ₂) (k₁ + k₂) where
  toFun z := s₁ z * s₂ z
  holo' := by exact DifferentiableOn.fun_mul s₁.holo' s₂.holo'
  automorphic' γ z := by
    rw [s₁.automorphic γ z, s₂.automorphic γ z, zpow_add₀ (denom_ne_zero (γ : GUPlus) z.2),
      MonoidHom.mul_apply, Units.val_mul]; ring

@[simp, grind =] theorem mul_apply {Γ : Subgroup GUPlus} {χ₁ χ₂ : Γ →* ℂˣ} {k₁ k₂ : ℤ}
    (s₁ : PicardScalarForm Γ χ₁ k₁) (s₂ : PicardScalarForm Γ χ₂ k₂) (z : ℂ × ℂ) :
    s₁.mul s₂ z = s₁ z * s₂ z := by rfl

end PicardScalarForm

/-- Holomorphic vector-valued Picard modular form of weight `(1, k)` for `Γ ≤ GUPlus` and character
`χ : Γ →* ℂˣ`, valued in `Fin 2 → ℂ`. -/
structure PicardForm1k (Γ : Subgroup GUPlus) (χ : Γ →* ℂˣ) (k : ℤ) where
  /-- Underlying vector-valued map `ℂ × ℂ → (Fin 2 → ℂ)`. -/
  toFun : ℂ × ℂ → (Fin 2 → ℂ)
  /-- Holomorphicity on `ball`. -/
  holo' : DifferentiableOn ℂ toFun ball
  /-- Weight-`(1, k)` transformation law with `rank2Factor`. -/
  automorphic' : ∀ (γ : Γ) (z : ↥ball),
    toFun ((γ : GUPlus) • z).1 =
      (χ γ : ℂ) • (denom γ.1.1.1 z.1 ^ k) • ((rank2Factor (γ : GUPlus) z).1 *ᵥ toFun z.1)

namespace PicardForm1k

section Module
variable {Γ : Subgroup GUPlus} {χ : Γ →* ℂˣ} {k : ℤ}
/-- Function-like coercion for `PicardForm1k Γ χ k`. -/
instance instFunLike : FunLike (PicardForm1k Γ χ k) (ℂ × ℂ) (Fin 2 → ℂ) where
  coe := toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

@[ext] theorem ext {f₁ f₂ : PicardForm1k Γ χ k} (h : ∀ z i, f₁ z i = f₂ z i) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ fun z ↦ funext (h z)

/-- Every `PicardForm1k` is holomorphic on `ball`. -/
theorem differentiableOn_ball (f : PicardForm1k Γ χ k) : DifferentiableOn ℂ f ball := f.holo'

/-- Each coordinate `w ↦ f w i` of `f : PicardForm1k Γ χ k` is holomorphic on `ball`. -/
theorem differentiableOn_coord (f : PicardForm1k Γ χ k) (i : Fin 2) :
    DifferentiableOn ℂ (fun w ↦ f w i) ball := differentiableOn_pi.mp f.holo' i

/-- Weight-`(1, k)` automorphy transformation law for `f : PicardForm1k Γ χ k`. -/
theorem automorphic (f : PicardForm1k Γ χ k) (γ : Γ) (z : ↥ball) :
    f ((γ : GUPlus) • z).1 =
      (χ γ : ℂ) • (denom γ.1.1.1 z.1 ^ k) • ((rank2Factor (γ : GUPlus) z).1 *ᵥ f z.1) :=
  f.automorphic' γ z

/-- Zero weight-`(1, k)` Picard modular form. -/
instance instZero : Zero (PicardForm1k Γ χ k) :=
  ⟨⟨0, differentiableOn_const 0, fun _ _ ↦ by simp⟩⟩

@[simp, grind =] theorem zero_apply (z : ℂ × ℂ) : (0 : PicardForm1k Γ χ k) z = 0 := by rfl

/-- Pointwise addition of weight-`(1, k)` Picard modular forms. -/
instance instAdd : Add (PicardForm1k Γ χ k) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁ + f₂, by exact DifferentiableOn.add f₁.holo' f₂.holo', fun γ z ↦ by
    simp only [Pi.add_apply, f₁.automorphic γ z, f₂.automorphic γ z, mulVec_add, smul_add]⟩⟩

@[simp, grind =] theorem add_apply (f₁ f₂ : PicardForm1k Γ χ k) (z : ℂ × ℂ) :
    (f₁ + f₂) z = f₁ z + f₂ z := by rfl

/-- Pointwise negation of weight-`(1, k)` Picard modular forms. -/
instance instNeg : Neg (PicardForm1k Γ χ k) :=
  ⟨fun f ↦ ⟨-f, by exact DifferentiableOn.neg f.holo', fun γ z ↦ by
    simp only [Pi.neg_apply, f.automorphic γ z, mulVec_neg, smul_neg]⟩⟩

@[simp, grind =] theorem neg_apply (f : PicardForm1k Γ χ k) (z : ℂ × ℂ) : (-f) z = -f z := by rfl

/-- Pointwise subtraction of weight-`(1, k)` Picard modular forms. -/
instance instSub : Sub (PicardForm1k Γ χ k) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁ - f₂, by exact DifferentiableOn.sub f₁.holo' f₂.holo', fun γ z ↦ by
    simp only [Pi.sub_apply, sub_eq_add_neg, f₁.automorphic γ z, f₂.automorphic γ z,
      mulVec_add, mulVec_neg, smul_add, smul_neg]⟩⟩

@[simp, grind =] theorem sub_apply (f₁ f₂ : PicardForm1k Γ χ k) (z : ℂ × ℂ) :
    (f₁ - f₂) z = f₁ z - f₂ z := by rfl

/-- Scalar multiplication by `c : ℂ` on `PicardForm1k Γ χ k`. -/
instance instSMulComplex : SMul ℂ (PicardForm1k Γ χ k) :=
  ⟨fun c f ↦ ⟨c • f, by exact DifferentiableOn.const_smul f.holo' c, fun γ z ↦ by
    simp only [Pi.smul_apply, f.automorphic γ z, mulVec_smul, smul_smul]; ac_rfl⟩⟩

@[simp, grind =] theorem smul_apply (c : ℂ) (f : PicardForm1k Γ χ k) (z : ℂ × ℂ) :
    (c • f) z = c • f z := by rfl

/-- `PicardForm1k Γ χ k` forms an additive commutative group. -/
instance instAddCommGroup : AddCommGroup (PicardForm1k Γ χ k) where
  add_assoc a b c := by ext z i; exact add_assoc (a z i) (b z i) (c z i)
  zero_add a := by ext z i; exact zero_add (a z i)
  add_zero a := by ext z i; exact add_zero (a z i)
  nsmul n a := (n : ℂ) • a
  nsmul_zero a := by ext z i; change ((0 : ℕ) : ℂ) * a z i = 0; simp
  nsmul_succ n a := by
    ext z i; change ((n + 1 : ℕ) : ℂ) * a z i = (n : ℂ) * a z i + a z i; push_cast; ring
  zsmul n a := (n : ℂ) • a
  zsmul_zero' a := by ext z i; change ((0 : ℤ) : ℂ) * a z i = 0; simp
  zsmul_succ' n a := by
    ext z i; change ((n.succ : ℤ) : ℂ) * a z i = (n : ℤ) * a z i + a z i; push_cast; ring
  zsmul_neg' n a := by
    ext z i; change (Int.negSucc n : ℂ) * a z i = -(((n + 1 : ℕ) : ℂ) * a z i); push_cast; ring
  neg_add_cancel a := by ext z i; exact neg_add_cancel (a z i)
  add_comm a b := by ext z i; exact add_comm (a z i) (b z i)
  sub_eq_add_neg a b := by ext z i; exact sub_eq_add_neg (a z i) (b z i)

/-- `PicardForm1k Γ χ k` is a `ℂ`-module. -/
instance instModuleComplex : Module ℂ (PicardForm1k Γ χ k) where
  one_smul a := by ext z i; simp
  mul_smul c₁ c₂ a := by ext z i; simp [mul_assoc]
  smul_zero c := by ext z i; simp
  smul_add c a b := by ext z i; simp [mul_add]
  add_smul c₁ c₂ a := by ext z i; simp [add_mul]
  zero_smul a := by ext z i; simp

end Module

/-- Graded scalar-times-vector multiplication of `PicardScalarForm` on `PicardForm1k`. -/
def smulScalarForm {Γ : Subgroup GUPlus} {χ₁ χ₂ : Γ →* ℂˣ} {k₁ k₂ : ℤ}
    (s : PicardScalarForm Γ χ₁ k₁) (f : PicardForm1k Γ χ₂ k₂) :
    PicardForm1k Γ (χ₁ * χ₂) (k₁ + k₂) where
  toFun z := s z • f z
  holo' := by exact DifferentiableOn.fun_smul s.holo' f.holo'
  automorphic' γ z := by
    rw [s.automorphic γ z, f.automorphic γ z, zpow_add₀ (denom_ne_zero (γ : GUPlus) z.2),
      MonoidHom.mul_apply, Units.val_mul, mulVec_smul]
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem smulScalarForm_apply {Γ : Subgroup GUPlus} {χ₁ χ₂ : Γ →* ℂˣ} {k₁ k₂ : ℤ}
    (s : PicardScalarForm Γ χ₁ k₁) (f : PicardForm1k Γ χ₂ k₂) (z : ℂ × ℂ) :
    smulScalarForm s f z = s z • f z := by rfl

end PicardForm1k

/-! ### Explicit non-trivial unitary involution witness `swapElem` -/

/-- `HGL` belongs to the unitary group `UnitarySimilitude.U H`. -/
theorem HGL_mem_U : HGL ∈ UnitarySimilitude.U H := by
  rw [UnitarySimilitude.mem_U_iff, coe_HGL, H_conjTranspose, H_mul_H, Matrix.one_mul]

/-- Explicit non-trivial unitary involution `swapElem : GUPlus` with underlying matrix `H`. -/
def swapElem : GUPlus := uToGUPlus ⟨HGL, HGL_mem_U⟩

/-- Definitional unfolding of `swapElem`. -/
theorem swapElem_def : swapElem = uToGUPlus ⟨HGL, HGL_mem_U⟩ := by rfl

@[simp, grind =] theorem coe_swapElem : (swapElem.1 : Matrix (Fin 3) (Fin 3) ℂ) = H := by rfl

/-- `swapElem` lies in `UnitarySimilitude.U H`. -/
theorem swapElem_mem_U : swapElem.1 ∈ UnitarySimilitude.U H := HGL_mem_U

/-- `swapElem` is an involution (`swapElem * swapElem = 1`) in `GUPlus`. -/
@[simp] theorem swapElem_mul_self : swapElem * swapElem = 1 := by ext : 1; exact HGL_mul_self

/-- `swapElem` is non-trivial (`swapElem ≠ 1`). -/
theorem swapElem_ne_one : swapElem ≠ 1 := fun h ↦ by
  have h00 : H 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 :=
    congrFun (congrFun (congrArg (fun g : GUPlus ↦ g.1.1) h) 0) 0
  simp at h00

/-- Automorphy denominator of `H` at `(u, v)` equals `v`. -/
@[simp, grind =] theorem denom_H (u v : ℂ) : denom H (u, v) = v := by simp [denom_def]

/-- Fractional linear action of `H` at `(u, v)` equals `(u / v, 1 / v)`. -/
@[simp, grind =] theorem rawAct_H (u v : ℂ) : rawAct H (u, v) = (u / v, 1 / v) := by
  simp [rawAct_def]

/-- The basepoint `(0, -1) ∈ ball` is fixed by `swapElem`. -/
theorem swapElem_smul_zero_neg_one :
    swapElem • (⟨(0, -1), zero_neg_one_mem_ball⟩ : ↥ball) =
      ⟨(0, -1), zero_neg_one_mem_ball⟩ := by
  apply Subtype.ext
  change rawAct H (0, -1) = (0, -1)
  simp

/-- The Jacobian of `rawAct H` at `(0, -1)` equals `-1`. -/
theorem jacobianMat_H_zero_neg_one : jacobianMat H (0, -1) = -1 := by
  have hsq := denom_sq_smul_jacobianMat swapElem zero_neg_one_mem_ball
  simp only [coe_swapElem, denom_H] at hsq
  have h1 : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  rw [h1, one_smul] at hsq
  rw [hsq]
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

/-- At `(0, -1) ∈ ball`, the rank-`2` factor `rank2Factor swapElem` equals the identity matrix. -/
theorem rank2Factor_swapElem_zero_neg_one :
    (rank2Factor swapElem ⟨(0, -1), zero_neg_one_mem_ball⟩ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have htr := transpose_jacobianMat_mul_rank2Factor swapElem ⟨(0, -1), zero_neg_one_mem_ball⟩
  rw [coe_swapElem, jacobianMat_H_zero_neg_one, denom_H] at htr
  have hneg := congrArg Neg.neg htr
  simpa [Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul] using hneg

end PicardBall
