module

public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import PaperLib.NumberTheory.Automorphic.PicardBall
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bellaïche–Chenevier Constant Term, Bruhat Decomposition, and DVR Congruence Length

Foundations for the anti-diagonal realization of $\mathrm{U}(2, 1)$, its Borel subgroup
$B = T \ltimes N$ with two-step nilpotent Heisenberg unipotent radical, the Keys–Rogawski Bruhat
identity on the big cell, unramified inert and split Gindikin–Karpelevich factors, the algebraic
Borel constant term and its functional equation, discrete valuation ring congruence-quotient length
formulas, and inhomogeneous $1$-cocycle extraction from upper-triangular $2$-by-$2$ matrix
representations.

## Main definitions

* `PaperLib.PicardPelShimura.picardAntiDiag`, `PaperLib.PicardPelShimura.picardSwapMat`,
  `PaperLib.PicardPelShimura.uPicardBallEquivAntiDiag`: anti-diagonal Hermitian form for
  $\mathrm{U}(2, 1)$ and its permutation isomorphism with `PicardBall.H`.
* `PaperLib.PicardPelShimura.picardTorusHom`, `PaperLib.PicardPelShimura.PicardHeisenberg`,
  `PaperLib.PicardPelShimura.PicardHeisenberg.toU`, `PaperLib.PicardPelShimura.picardWeyl`:
  maximal torus, Heisenberg unipotent radical, and Weyl reflection in $\mathrm{U}(2, 1)$.
* `PaperLib.PicardPelShimura.inertGKFactor`, `PaperLib.PicardPelShimura.splitGKFactor`,
  `PaperLib.PicardPelShimura.eisensteinBorelConstTerm`: unramified Gindikin–Karpelevich factors
  and the algebraic Borel constant term.
* `PaperLib.PicardPelShimura.upperTriCocycle`, `PaperLib.PicardPelShimura.IsUpperTriRep`,
  `PaperLib.PicardPelShimura.IsUpperTriCoboundary`: inhomogeneous $1$-cocycles attached to
  reducible upper-triangular representations.

## Main results

* `PaperLib.PicardPelShimura.picardBruhatFactorization`: exact Keys–Rogawski Bruhat factorization
  on the big cell of $\mathrm{U}(2, 1)$ over any commutative `StarRing`.
* `PaperLib.PicardPelShimura.inertGKFactor_ne_zero_of_re_pos`,
  `PaperLib.PicardPelShimura.splitGKFactor_ne_zero_of_re_pos`,
  `PaperLib.PicardPelShimura.eisensteinBorelConstTerm_reflection`: regularity and functional
  equation of the unramified intertwining factors and constant term.
* `PaperLib.PicardPelShimura.length_quotient_span_pow`,
  `PaperLib.PicardPelShimura.length_congruence_quotient_of_constTerm`: exact DVR module length of
  cyclic quotients and constant-term congruence quotients.
* `PaperLib.PicardPelShimura.upperTriCocycle_mul`,
  `PaperLib.PicardPelShimura.isUpperTriCoboundary_iff_conj_diag`: $1$-cocycle identity and
  coboundary-splitting equivalence.

## References

* J. Bellaïche and G. Chenevier, *Formes non tempérées pour $\mathrm{U}(3)$ et conjectures de
  Bloch–Kato*, Ann. Sci. École Norm. Sup. (4) **37** (2004), 611–662,
  DOI `10.1016/j.ansens.2004.04.001`.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990, ISBN `978-0-691-08587-6`.
* C. D. Keys, *Principal series representations of special unitary groups over local fields*,
  Amer. J. Math. **105** (1983), 427–447.

## Tags

unitary group, Bruhat decomposition, Gindikin-Karpelevich factor, Eisenstein series,
discrete valuation ring, congruence module, Galois cohomology
-/

public section

namespace PaperLib.PicardPelShimura

universe u v

open Matrix

/-! ### Anti-Diagonal `U(2, 1)` Form, Torus, Heisenberg Radical, and Bruhat Factorization -/

section AntiDiagU21

/-- Anti-diagonal signature-`(2, 1)` Hermitian matrix `!![0, 0, 1; 0, 1, 0; 1, 0, 0]`. -/
def picardAntiDiag (R : Type u) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- Entrywise evaluation of `picardAntiDiag R`. -/
@[simp, grind =]
theorem picardAntiDiag_apply (R : Type u) [CommRing R] (i j : Fin 3) :
    picardAntiDiag R i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `picardAntiDiag R` is Hermitian (`Jᴴ = J`). -/
@[simp]
theorem picardAntiDiag_conjTranspose (R : Type u) [CommRing R] [StarRing R] :
    (picardAntiDiag R)ᴴ = picardAntiDiag R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-- `picardAntiDiag R` is symmetric (`Jᵀ = J`). -/
@[simp]
theorem picardAntiDiag_transpose (R : Type u) [CommRing R] :
    (picardAntiDiag R)ᵀ = picardAntiDiag R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transpose_apply]

/-- `picardAntiDiag R` is involutive (`J * J = 1`). -/
@[simp]
theorem picardAntiDiag_mul_self (R : Type u) [CommRing R] :
    picardAntiDiag R * picardAntiDiag R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `picardAntiDiag R` has determinant `-1`. -/
@[simp]
theorem det_picardAntiDiag (R : Type u) [CommRing R] : (picardAntiDiag R).det = -1 := by
  rw [Matrix.det_fin_three]; simp

/-- Permutation matrix swapping the second and third basis vectors (`e₁ ↔ e₂`). -/
def picardSwapMat (R : Type u) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Entrywise evaluation of `picardSwapMat R`. -/
@[simp, grind =]
theorem picardSwapMat_apply (R : Type u) [CommRing R] (i j : Fin 3) :
    picardSwapMat R i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `picardSwapMat R` is involutive (`P * P = 1`). -/
@[simp]
theorem picardSwapMat_mul_self (R : Type u) [CommRing R] :
    picardSwapMat R * picardSwapMat R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `picardSwapMat R` is Hermitian (`Pᴴ = P`). -/
@[simp]
theorem picardSwapMat_conjTranspose (R : Type u) [CommRing R] [StarRing R] :
    (picardSwapMat R)ᴴ = picardSwapMat R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-- Conjugation by `picardSwapMat ℂ` transforms `PicardBall.H` into `picardAntiDiag ℂ`. -/
theorem picardSwapMat_mul_H_mul_picardSwapMat :
    picardSwapMat ℂ * PicardBall.H * picardSwapMat ℂ = picardAntiDiag ℂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, PicardBall.H_apply]

/-- Conjugation by `picardSwapMat ℂ` transforms `picardAntiDiag ℂ` into `PicardBall.H`. -/
theorem picardSwapMat_mul_antiDiag_mul_picardSwapMat :
    picardSwapMat ℂ * picardAntiDiag ℂ * picardSwapMat ℂ = PicardBall.H := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, PicardBall.H_apply]

private def picardSwapMatGL : GL (Fin 3) ℂ :=
  ⟨picardSwapMat ℂ, picardSwapMat ℂ, picardSwapMat_mul_self ℂ, picardSwapMat_mul_self ℂ⟩

private lemma picardSwapMatGL_conj_mem {J₁ J₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (h12 : picardSwapMat ℂ * J₁ * picardSwapMat ℂ = J₂)
    (h21 : picardSwapMat ℂ * J₂ * picardSwapMat ℂ = J₁)
    {g : GL (Fin 3) ℂ} (hg : g ∈ UnitarySimilitude.U J₁) :
    picardSwapMatGL * g * picardSwapMatGL ∈ UnitarySimilitude.U J₂ := by
  rw [UnitarySimilitude.mem_U_iff] at hg ⊢
  calc ((picardSwapMatGL * g * picardSwapMatGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * J₂ *
        ((picardSwapMatGL * g * picardSwapMatGL : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ
      = picardSwapMat ℂ * (g : Matrix (Fin 3) (Fin 3) ℂ) *
          (picardSwapMat ℂ * J₂ * picardSwapMat ℂ) *
          (g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * picardSwapMat ℂ := by
        simp [picardSwapMatGL, conjTranspose_mul, Matrix.mul_assoc]
    _ = picardSwapMat ℂ * ((g : Matrix (Fin 3) (Fin 3) ℂ) * J₁ * (g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) *
          picardSwapMat ℂ := by rw [h21]; simp only [Matrix.mul_assoc]
    _ = J₂ := by rw [hg, h12]

private lemma picardSwapMatGL_conj_invol (g : GL (Fin 3) ℂ) :
    picardSwapMatGL * (picardSwapMatGL * g * picardSwapMatGL) * picardSwapMatGL = g := by
  have hp : picardSwapMatGL * picardSwapMatGL = 1 := Units.ext (picardSwapMat_mul_self ℂ)
  calc picardSwapMatGL * (picardSwapMatGL * g * picardSwapMatGL) * picardSwapMatGL
      = (picardSwapMatGL * picardSwapMatGL) * g * (picardSwapMatGL * picardSwapMatGL) := by
        simp only [mul_assoc]
    _ = g := by rw [hp, one_mul, mul_one]

/-- Group isomorphism `U(PicardBall.H) ≃* U(picardAntiDiag ℂ)` via permutation conjugacy. -/
def uPicardBallEquivAntiDiag :
    UnitarySimilitude.U PicardBall.H ≃* UnitarySimilitude.U (picardAntiDiag ℂ) where
  toFun g := ⟨picardSwapMatGL * g.1 * picardSwapMatGL,
    picardSwapMatGL_conj_mem picardSwapMat_mul_H_mul_picardSwapMat
      picardSwapMat_mul_antiDiag_mul_picardSwapMat g.2⟩
  invFun g := ⟨picardSwapMatGL * g.1 * picardSwapMatGL,
    picardSwapMatGL_conj_mem picardSwapMat_mul_antiDiag_mul_picardSwapMat
      picardSwapMat_mul_H_mul_picardSwapMat g.2⟩
  left_inv g := Subtype.ext (picardSwapMatGL_conj_invol g.1)
  right_inv g := Subtype.ext (picardSwapMatGL_conj_invol g.1)
  map_mul' a b := Subtype.ext <| by
    have hp : picardSwapMatGL * picardSwapMatGL = 1 := Units.ext (picardSwapMat_mul_self ℂ)
    calc picardSwapMatGL * (a.1 * b.1) * picardSwapMatGL
        = picardSwapMatGL * a.1 * (picardSwapMatGL * picardSwapMatGL) * b.1 * picardSwapMatGL := by
          rw [hp]; simp [mul_assoc]
      _ = (picardSwapMatGL * a.1 * picardSwapMatGL) *
            (picardSwapMatGL * b.1 * picardSwapMatGL) := by simp [mul_assoc]

/-- Matrix representation of `uPicardBallEquivAntiDiag g`. -/
@[simp, grind =]
theorem coe_uPicardBallEquivAntiDiag (g : UnitarySimilitude.U PicardBall.H) :
    ((uPicardBallEquivAntiDiag g).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      picardSwapMat ℂ * (g.1 : Matrix (Fin 3) (Fin 3) ℂ) * picardSwapMat ℂ := by rfl

/-- Matrix representation of `uPicardBallEquivAntiDiag.symm g`. -/
@[simp, grind =]
theorem coe_uPicardBallEquivAntiDiag_symm (g : UnitarySimilitude.U (picardAntiDiag ℂ)) :
    ((uPicardBallEquivAntiDiag.symm g).1 : Matrix (Fin 3) (Fin 3) ℂ) =
      picardSwapMat ℂ * (g.1 : Matrix (Fin 3) (Fin 3) ℂ) * picardSwapMat ℂ := by rfl

/-- Group homomorphism `a ↦ star a` on `Rˣ`. -/
def starUnitsMap (R : Type u) [CommRing R] [StarRing R] : Rˣ →* Rˣ where
  toFun a := ⟨star (a : R), star ((a⁻¹ : Rˣ) : R),
    by rw [← star_mul, Units.inv_mul, star_one],
    by rw [← star_mul, Units.mul_inv, star_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp)

/-- Underlying ring value of `starUnitsMap R a`. -/
@[simp]
theorem coe_starUnitsMap (R : Type u) [CommRing R] [StarRing R] (a : Rˣ) :
    ((starUnitsMap R a : Rˣ) : R) = star (a : R) := by rfl

/-- Underlying ring value of `(starUnitsMap R a)⁻¹`. -/
@[simp]
theorem coe_starUnitsMap_inv (R : Type u) [CommRing R] [StarRing R] (a : Rˣ) :
    (((starUnitsMap R a)⁻¹ : Rˣ) : R) = star ((a⁻¹ : Rˣ) : R) := by
  rw [← map_inv, coe_starUnitsMap]

private def picardTorusMat (R : Type u) [CommRing R] [StarRing R]
    (p : Rˣ × unitary R) : Matrix (Fin 3) (Fin 3) R :=
  !![(p.1 : R), 0, 0; 0, (p.2 : R), 0; 0, 0, star ((p.1⁻¹ : Rˣ) : R)]

private def picardTorusInvMat (R : Type u) [CommRing R] [StarRing R]
    (p : Rˣ × unitary R) : Matrix (Fin 3) (Fin 3) R :=
  !![((p.1⁻¹ : Rˣ) : R), 0, 0; 0, ((p.2⁻¹ : unitary R) : R), 0; 0, 0, star (p.1 : R)]

private lemma picardTorusMat_mul_inv (R : Type u) [CommRing R] [StarRing R]
    (p : Rˣ × unitary R) : picardTorusMat R p * picardTorusInvMat R p = 1 := by
  have hs' : star ((p.1⁻¹ : Rˣ) : R) * star (p.1 : R) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  have hu : (p.2 : R) * ((p.2⁻¹ : unitary R) : R) = 1 := Unitary.coe_mul_star_self p.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [picardTorusMat, picardTorusInvMat, Matrix.mul_apply, Fin.sum_univ_three, hs', hu]

private lemma picardTorusInvMat_mul (R : Type u) [CommRing R] [StarRing R]
    (p : Rˣ × unitary R) : picardTorusInvMat R p * picardTorusMat R p = 1 := by
  have hs : star (p.1 : R) * star ((p.1⁻¹ : Rˣ) : R) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have hu : ((p.2⁻¹ : unitary R) : R) * (p.2 : R) = 1 := Unitary.coe_star_mul_self p.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [picardTorusMat, picardTorusInvMat, Matrix.mul_apply, Fin.sum_univ_three, hs, hu]

private lemma picardTorusMat_unitary (R : Type u) [CommRing R] [StarRing R]
    (p : Rˣ × unitary R) :
    picardTorusMat R p * picardAntiDiag R * (picardTorusMat R p)ᴴ = picardAntiDiag R := by
  have ha1 : (p.1 : R) * ((p.1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv p.1
  have hsa2 : star ((p.1⁻¹ : Rˣ) : R) * star (p.1 : R) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  have hu : (p.2 : R) * star (p.2 : R) = 1 := Unitary.coe_mul_star_self p.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [picardTorusMat, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,
      Fin.sum_univ_three, conjTranspose_apply, ha1, hsa2, hu]

/-- Maximal torus embedding `Rˣ × unitary R →* U(picardAntiDiag R)` given by
`(a, u) ↦ diag(a, u, (star a)⁻¹)`. -/
def picardTorusHom (R : Type u) [CommRing R] [StarRing R] :
    Rˣ × unitary R →* UnitarySimilitude.U (picardAntiDiag R) where
  toFun p := ⟨⟨picardTorusMat R p, picardTorusInvMat R p,
      picardTorusMat_mul_inv R p, picardTorusInvMat_mul R p⟩,
    UnitarySimilitude.mem_U_iff.mpr (picardTorusMat_unitary R p)⟩
  map_one' := Subtype.ext <| Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [picardTorusMat]
  map_mul' p q := Subtype.ext <| Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [picardTorusMat, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Matrix representation of `picardTorusHom R p`. -/
@[simp, grind =]
theorem coe_picardTorusHom (R : Type u) [CommRing R] [StarRing R] (p : Rˣ × unitary R) :
    ((picardTorusHom R p).1 : Matrix (Fin 3) (Fin 3) R) =
      !![(p.1 : R), 0, 0; 0, (p.2 : R), 0; 0, 0, star ((p.1⁻¹ : Rˣ) : R)] := by rfl

/-- The maximal torus homomorphism `picardTorusHom R` is injective. -/
theorem picardTorusHom_injective (R : Type u) [CommRing R] [StarRing R] :
    Function.Injective (picardTorusHom R) := by
  intro p q hpq
  have hmat := congrArg (fun g : UnitarySimilitude.U (picardAntiDiag R) ↦
    (g.1 : Matrix (Fin 3) (Fin 3) R)) hpq
  have h00 := congrFun (congrFun hmat 0) 0
  have h11 := congrFun (congrFun hmat 1) 1
  simp only [coe_picardTorusHom, of_apply, cons_val_zero, cons_val_one] at h00 h11
  ext
  · exact h00
  · exact h11

/-- Picard Heisenberg unipotent radical `N` for `U(2, 1)` over a commutative `StarRing R`,
parameterized by `(x, y) ∈ R × R` satisfying `y + star y + star x * x = 0`. -/
@[ext]
structure PicardHeisenberg (R : Type u) [CommRing R] [StarRing R] where
  /-- Superdiagonal `(1, 2)` coordinate `x`. -/
  x : R
  /-- Corner `(0, 2)` coordinate `y`. -/
  y : R
  /-- Unitary trace condition `y + star y + star x * x = 0`. -/
  trace_eq : y + star y + star x * x = 0

namespace PicardHeisenberg

variable {R : Type u} [CommRing R] [StarRing R]

private lemma mul_trace_eq (a b : PicardHeisenberg R) :
    (a.y + b.y - star a.x * b.x) + star (a.y + b.y - star a.x * b.x) +
      star (a.x + b.x) * (a.x + b.x) = 0 := by
  have ha := a.trace_eq; have hb := b.trace_eq
  simp only [star_add, star_sub, star_mul, star_star]
  linear_combination ha + hb

private lemma inv_trace_eq (a : PicardHeisenberg R) :
    star a.y + star (star a.y) + star (-a.x) * (-a.x) = 0 := by
  have ha := a.trace_eq
  simp only [star_neg, neg_mul, mul_neg, neg_neg, star_star]
  linear_combination ha

/-- Group structure on `PicardHeisenberg R` with
`(x₁, y₁) * (x₂, y₂) = (x₁ + x₂, y₁ + y₂ - x₁* x₂)`. -/
instance instGroup : Group (PicardHeisenberg R) where
  mul a b := ⟨a.x + b.x, a.y + b.y - star a.x * b.x, by exact mul_trace_eq a b⟩
  one := ⟨0, 0, by simp⟩
  inv a := ⟨-a.x, star a.y, by exact inv_trace_eq a⟩
  mul_assoc a b c := by
    ext
    · change a.x + b.x + c.x = a.x + (b.x + c.x); ring
    · change a.y + b.y - star a.x * b.x + c.y - star (a.x + b.x) * c.x =
        a.y + (b.y + c.y - star b.x * c.x) - star a.x * (b.x + c.x)
      simp only [star_add]; ring
  one_mul a := by
    ext
    · change 0 + a.x = a.x; ring
    · change 0 + a.y - star (0 : R) * a.x = a.y; simp
  mul_one a := by
    ext
    · change a.x + 0 = a.x; ring
    · change a.y + 0 - star a.x * 0 = a.y; simp
  inv_mul_cancel a := by
    ext
    · change -a.x + a.x = 0; ring
    · change star a.y + a.y - star (-a.x) * a.x = 0
      have ha := a.trace_eq
      simp only [star_neg, neg_mul, sub_neg_eq_add]
      linear_combination ha

/-- First coordinate of `1 : PicardHeisenberg R`. -/
@[simp] theorem one_x : (1 : PicardHeisenberg R).x = 0 := by rfl

/-- Second coordinate of `1 : PicardHeisenberg R`. -/
@[simp] theorem one_y : (1 : PicardHeisenberg R).y = 0 := by rfl

/-- First coordinate of a product in `PicardHeisenberg R`. -/
@[simp] theorem mul_x (a b : PicardHeisenberg R) : (a * b).x = a.x + b.x := by rfl

/-- Second coordinate of a product in `PicardHeisenberg R`. -/
@[simp] theorem mul_y (a b : PicardHeisenberg R) : (a * b).y = a.y + b.y - star a.x * b.x := by rfl

/-- First coordinate of an inverse in `PicardHeisenberg R`. -/
@[simp] theorem inv_x (a : PicardHeisenberg R) : a⁻¹.x = -a.x := by rfl

/-- Second coordinate of an inverse in `PicardHeisenberg R`. -/
@[simp] theorem inv_y (a : PicardHeisenberg R) : a⁻¹.y = star a.y := by rfl

/-- Group commutator bracket on `PicardHeisenberg R`. -/
instance instBracket : Bracket (PicardHeisenberg R) (PicardHeisenberg R) := commutatorElement

/-- Exact commutator formula in `PicardHeisenberg R`:
`⁅a, b⁆ = (0, star b.x * a.x - star a.x * b.x)`. -/
theorem commutatorElement_eq (a b : PicardHeisenberg R) :
    (⁅a, b⁆).x = 0 ∧ (⁅a, b⁆).y = star b.x * a.x - star a.x * b.x := by
  refine ⟨by simp [commutatorElement_def], ?_⟩
  have ha := a.trace_eq; have hb := b.trace_eq
  simp only [commutatorElement_def, mul_y, mul_x, inv_y, inv_x, star_add, star_neg, mul_neg]
  linear_combination ha + hb

/-- Any element with `x = 0` is central in `PicardHeisenberg R`. -/
theorem commute_of_x_eq_zero {z : PicardHeisenberg R} (hz : z.x = 0) (a : PicardHeisenberg R) :
    Commute z a := by
  ext <;> simp [hz, add_comm]

private def toMat (n : PicardHeisenberg R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, -star n.x, n.y; 0, 1, n.x; 0, 0, 1]

private lemma toMat_mul (a b : PicardHeisenberg R) : toMat (a * b) = toMat a * toMat b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.mul_apply, Fin.sum_univ_three, star_add] <;> ring

private lemma toMat_one : toMat (1 : PicardHeisenberg R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat]

private lemma toMat_unitary (n : PicardHeisenberg R) :
    toMat n * picardAntiDiag R * (toMat n)ᴴ = picardAntiDiag R := by
  have htr := n.trace_eq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMat, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,
      Fin.sum_univ_three, conjTranspose_apply]
  linear_combination htr

/-- Canonical embedding `PicardHeisenberg R →* U(picardAntiDiag R)` sending
`(x, y) ↦ !![1, -star x, y; 0, 1, x; 0, 0, 1]`. -/
def toU : PicardHeisenberg R →* UnitarySimilitude.U (picardAntiDiag R) where
  toFun n := ⟨⟨toMat n, toMat n⁻¹,
      by rw [← toMat_mul, mul_inv_cancel, toMat_one],
      by rw [← toMat_mul, inv_mul_cancel, toMat_one]⟩,
    UnitarySimilitude.mem_U_iff.mpr (toMat_unitary n)⟩
  map_one' := Subtype.ext <| Units.ext toMat_one
  map_mul' a b := Subtype.ext <| Units.ext (toMat_mul a b)

/-- Matrix representation of `n.toU`. -/
@[simp, grind =]
theorem coe_toU (n : PicardHeisenberg R) :
    ((n.toU).1 : Matrix (Fin 3) (Fin 3) R) = !![1, -star n.x, n.y; 0, 1, n.x; 0, 0, 1] := by rfl

/-- The embedding `PicardHeisenberg.toU` is injective. -/
theorem toU_injective : Function.Injective (toU (R := R)) := by
  intro a b hab
  have hmat := congrArg (fun g : UnitarySimilitude.U (picardAntiDiag R) ↦
    (g.1 : Matrix (Fin 3) (Fin 3) R)) hab
  have hx := congrFun (congrFun hmat 1) 2
  have hy := congrFun (congrFun hmat 0) 2
  simp at hx hy
  ext <;> assumption

private lemma torusConj_trace_eq (a : Rˣ) (u : unitary R) (n : PicardHeisenberg R) :
    (a : R) * star (a : R) * n.y + star ((a : R) * star (a : R) * n.y) +
      star ((u : R) * star (a : R) * n.x) * ((u : R) * star (a : R) * n.x) = 0 := by
  have hn := n.trace_eq
  have hu : star (u : R) * (u : R) = 1 := Unitary.coe_star_mul_self u
  calc (a : R) * star (a : R) * n.y + star ((a : R) * star (a : R) * n.y) +
        star ((u : R) * star (a : R) * n.x) * ((u : R) * star (a : R) * n.x)
      = (a : R) * star (a : R) * (n.y + star n.y) +
          (star (u : R) * (u : R)) * ((a : R) * star (a : R)) * (star n.x * n.x) := by
        simp only [star_mul, star_star]; ring
    _ = (a : R) * star (a : R) * (n.y + star n.y + star n.x * n.x) := by rw [hu, one_mul]; ring
    _ = 0 := by rw [hn, mul_zero]

/-- Conjugation action of the maximal torus `(a, u)` on `PicardHeisenberg R`:
`(x, y) ↦ (u * star a * x, a * star a * y)`. -/
def torusConj (a : Rˣ) (u : unitary R) (n : PicardHeisenberg R) : PicardHeisenberg R :=
  ⟨(u : R) * star (a : R) * n.x, (a : R) * star (a : R) * n.y, by exact torusConj_trace_eq a u n⟩

/-- First coordinate of `torusConj a u n`. -/
@[simp] theorem torusConj_x (a : Rˣ) (u : unitary R) (n : PicardHeisenberg R) :
    (torusConj a u n).x = (u : R) * star (a : R) * n.x := by rfl

/-- Second coordinate of `torusConj a u n`. -/
@[simp] theorem torusConj_y (a : Rˣ) (u : unitary R) (n : PicardHeisenberg R) :
    (torusConj a u n).y = (a : R) * star (a : R) * n.y := by rfl

end PicardHeisenberg

/-- Exact torus conjugation formula in `U(picardAntiDiag R)`:
`t(a, u) * n * t(a, u)⁻¹ = torusConj a u n`. -/
theorem picardTorusHom_conj_heisenberg {R : Type u} [CommRing R] [StarRing R]
    (a : Rˣ) (u : unitary R) (n : PicardHeisenberg R) :
    picardTorusHom R (a, u) * n.toU * (picardTorusHom R (a, u))⁻¹ =
      (PicardHeisenberg.torusConj a u n).toU := by
  apply Subtype.ext; apply Units.ext
  have hcoeInv : (((picardTorusHom R (a, u))⁻¹.1 : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      ((picardTorusHom R (a⁻¹, u⁻¹)).1 : Matrix (Fin 3) (Fin 3) R) := by
    have hmap := map_inv (picardTorusHom R) (a, u)
    simpa using (congrArg (fun g : UnitarySimilitude.U (picardAntiDiag R) ↦
      (g.1 : Matrix (Fin 3) (Fin 3) R)) hmap).symm
  have hu : ((u⁻¹ : unitary R) : R) = star (u : R) := rfl
  have ha1 : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  have hsa2 : star ((a⁻¹ : Rˣ) : R) * star (a : R) = 1 := by rw [← star_mul, ha1, star_one]
  have hu1 : (u : R) * star (u : R) = 1 := Unitary.coe_mul_star_self u
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, hcoeInv,
    coe_picardTorusHom, coe_picardTorusHom, PicardHeisenberg.coe_toU, PicardHeisenberg.coe_toU]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hu, ha1, hsa2, hu1]
  · ring
  · ring
  · ring

/-- The Weyl reflection `w = picardAntiDiag R` in `U(picardAntiDiag R)`. -/
def picardWeyl (R : Type u) [CommRing R] [StarRing R] :
    UnitarySimilitude.U (picardAntiDiag R) :=
  ⟨⟨picardAntiDiag R, picardAntiDiag R, picardAntiDiag_mul_self R, picardAntiDiag_mul_self R⟩, by
    rw [UnitarySimilitude.mem_U_iff]; simp⟩

/-- Matrix representation of `picardWeyl R`. -/
@[simp, grind =]
theorem coe_picardWeyl (R : Type u) [CommRing R] [StarRing R] :
    ((picardWeyl R).1 : Matrix (Fin 3) (Fin 3) R) = picardAntiDiag R := by rfl

/-- The Weyl reflection `picardWeyl R` is an involution. -/
@[simp]
theorem picardWeyl_mul_self (R : Type u) [CommRing R] [StarRing R] :
    picardWeyl R * picardWeyl R = 1 :=
  Subtype.ext <| Units.ext (picardAntiDiag_mul_self R)

/-- Inverse of `picardWeyl R` equals `picardWeyl R`. -/
@[simp]
theorem picardWeyl_inv (R : Type u) [CommRing R] [StarRing R] :
    (picardWeyl R)⁻¹ = picardWeyl R :=
  inv_eq_of_mul_eq_one_right (picardWeyl_mul_self R)

/-- Weyl conjugation on the maximal torus: `w * t(a, u) * w⁻¹ = t((star a)⁻¹, u)`. -/
theorem picardWeyl_conj_torus {R : Type u} [CommRing R] [StarRing R]
    (a : Rˣ) (u : unitary R) :
    picardWeyl R * picardTorusHom R (a, u) * (picardWeyl R)⁻¹ =
      picardTorusHom R ((starUnitsMap R a)⁻¹, u) := by
  apply Subtype.ext; apply Units.ext; rw [picardWeyl_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]

private lemma bruhat_trace_scaled {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) :
    ((yU⁻¹ : Rˣ) : R) + star ((yU⁻¹ : Rˣ) : R) +
      star n.x * n.x * (((yU⁻¹ : Rˣ) : R) * star ((yU⁻¹ : Rˣ) : R)) = 0 := by
  have hn : (yU : R) + star (yU : R) + star n.x * n.x = 0 := by rw [hy]; exact n.trace_eq
  have hy1 : (yU : R) * ((yU⁻¹ : Rˣ) : R) = 1 := Units.mul_inv yU
  have hsy1 : star (yU : R) * star ((yU⁻¹ : Rˣ) : R) = 1 := by
    rw [← star_mul, mul_comm, hy1, star_one]
  calc ((yU⁻¹ : Rˣ) : R) + star ((yU⁻¹ : Rˣ) : R) +
        star n.x * n.x * (((yU⁻¹ : Rˣ) : R) * star ((yU⁻¹ : Rˣ) : R))
      = ((yU : R) * ((yU⁻¹ : Rˣ) : R)) * star ((yU⁻¹ : Rˣ) : R) +
          (star (yU : R) * star ((yU⁻¹ : Rˣ) : R)) * ((yU⁻¹ : Rˣ) : R) +
          star n.x * n.x * (((yU⁻¹ : Rˣ) : R) * star ((yU⁻¹ : Rˣ) : R)) := by
        rw [hy1, hsy1]; ring
    _ = ((yU : R) + star (yU : R) + star n.x * n.x) *
          (((yU⁻¹ : Rˣ) : R) * star ((yU⁻¹ : Rˣ) : R)) := by ring
    _ = 0 := by rw [hn, zero_mul]

private lemma bruhat_unitary_mem {R : Type u} [CommRing R] [StarRing R] (yU : Rˣ) :
    -star (yU : R) * ((yU⁻¹ : Rˣ) : R) ∈ unitary R := by
  rw [Unitary.mem_iff]
  have hy1 : (yU : R) * ((yU⁻¹ : Rˣ) : R) = 1 := Units.mul_inv yU
  have hsy1 : star (yU : R) * star ((yU⁻¹ : Rˣ) : R) = 1 := by
    rw [← star_mul, mul_comm, hy1, star_one]
  have hcalc : star (-star (yU : R) * ((yU⁻¹ : Rˣ) : R)) * (-star (yU : R) * ((yU⁻¹ : Rˣ) : R)) =
      1 := by
    calc star (-star (yU : R) * ((yU⁻¹ : Rˣ) : R)) * (-star (yU : R) * ((yU⁻¹ : Rˣ) : R))
        = ((yU : R) * ((yU⁻¹ : Rˣ) : R)) * (star (yU : R) * star ((yU⁻¹ : Rˣ) : R)) := by
          simp only [star_mul, star_neg, star_star, neg_mul, mul_neg, neg_neg]; ring
      _ = 1 := by rw [hy1, hsy1, mul_one]
  exact ⟨hcalc, by rw [mul_comm]; exact hcalc⟩

/-- Unitary torus parameter `-star(yU) * yU⁻¹ ∈ unitary R` appearing in the Bruhat identity. -/
def bruhatTorusUnit {R : Type u} [CommRing R] [StarRing R] (yU : Rˣ) : unitary R :=
  ⟨-star (yU : R) * ((yU⁻¹ : Rˣ) : R), by exact bruhat_unitary_mem yU⟩

/-- Underlying ring value of `bruhatTorusUnit yU`. -/
@[simp]
theorem coe_bruhatTorusUnit {R : Type u} [CommRing R] [StarRing R] (yU : Rˣ) :
    (bruhatTorusUnit yU : R) = -star (yU : R) * ((yU⁻¹ : Rˣ) : R) := by rfl

/-- Left unipotent factor `(x * y⁻¹, y⁻¹)` in the `U(2, 1)` Bruhat decomposition. -/
def PicardHeisenberg.bruhatLeft {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) : PicardHeisenberg R :=
  ⟨n.x * ((yU⁻¹ : Rˣ) : R), ((yU⁻¹ : Rˣ) : R), by
    simpa [star_mul, mul_assoc, mul_left_comm, mul_comm] using bruhat_trace_scaled n yU hy⟩

/-- First coordinate of `n.bruhatLeft yU hy`. -/
@[simp]
theorem PicardHeisenberg.bruhatLeft_x {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) :
    (n.bruhatLeft yU hy).x = n.x * ((yU⁻¹ : Rˣ) : R) := by rfl

/-- Second coordinate of `n.bruhatLeft yU hy`. -/
@[simp]
theorem PicardHeisenberg.bruhatLeft_y {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) :
    (n.bruhatLeft yU hy).y = ((yU⁻¹ : Rˣ) : R) := by rfl

/-- Right unipotent factor `(x * (star y)⁻¹, y⁻¹)` in the `U(2, 1)` Bruhat decomposition. -/
def PicardHeisenberg.bruhatRight {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) : PicardHeisenberg R :=
  ⟨n.x * star ((yU⁻¹ : Rˣ) : R), ((yU⁻¹ : Rˣ) : R), by
    simpa [star_mul, star_star, mul_assoc, mul_left_comm, mul_comm] using
      bruhat_trace_scaled n yU hy⟩

/-- First coordinate of `n.bruhatRight yU hy`. -/
@[simp]
theorem PicardHeisenberg.bruhatRight_x {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) :
    (n.bruhatRight yU hy).x = n.x * star ((yU⁻¹ : Rˣ) : R) := by rfl

/-- Second coordinate of `n.bruhatRight yU hy`. -/
@[simp]
theorem PicardHeisenberg.bruhatRight_y {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) :
    (n.bruhatRight yU hy).y = ((yU⁻¹ : Rˣ) : R) := by rfl

private lemma bruhat_lhs_eq {R : Type u} [CommRing R] [StarRing R] (n : PicardHeisenberg R) :
    ((picardWeyl R * n.toU * picardWeyl R).1 : Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; n.x, 1, 0; n.y, -star n.x, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]

private lemma bruhat_mid_eq {R : Type u} [CommRing R] [StarRing R] (yU : Rˣ) :
    ((picardWeyl R * picardTorusHom R (yU, bruhatTorusUnit yU)).1 : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, star ((yU⁻¹ : Rˣ) : R); 0, -star (yU : R) * ((yU⁻¹ : Rˣ) : R), 0;
        (yU : R), 0, 0] := by
  rw [Subgroup.coe_mul, Units.val_mul, coe_picardWeyl, coe_picardTorusHom, coe_bruhatTorusUnit]
  ext i j; fin_cases i <;> fin_cases j <;> simp [picardAntiDiag_apply, Matrix.mul_apply]

/-- Exact Keys–Rogawski Bruhat factorization on the big cell of `U(2, 1)`:
for any `n : PicardHeisenberg R` whose corner coordinate `n.y` is a unit `yU`,
`w * n * w = n₁ * w * t(yU, -star(yU) * yU⁻¹) * n₂`. -/
theorem picardBruhatFactorization {R : Type u} [CommRing R] [StarRing R]
    (n : PicardHeisenberg R) (yU : Rˣ) (hy : (yU : R) = n.y) :
    picardWeyl R * n.toU * picardWeyl R =
      (n.bruhatLeft yU hy).toU * picardWeyl R *
        picardTorusHom R (yU, bruhatTorusUnit yU) * (n.bruhatRight yU hy).toU := by
  apply Subtype.ext; apply Units.ext
  rw [bruhat_lhs_eq, mul_assoc (n.bruhatLeft yU hy).toU, Subgroup.coe_mul, Subgroup.coe_mul,
    Units.val_mul, Units.val_mul, bruhat_mid_eq yU, PicardHeisenberg.coe_toU,
    PicardHeisenberg.coe_toU]
  have hn : (yU : R) + star (yU : R) + star n.x * n.x = 0 := by rw [hy]; exact n.trace_eq
  have hy1 : (yU : R) * ((yU⁻¹ : Rˣ) : R) = 1 := Units.mul_inv yU
  have hsy1 : star (yU : R) * star ((yU⁻¹ : Rˣ) : R) = 1 := by
    rw [← star_mul, mul_comm, hy1, star_one]
  have hmid := bruhat_trace_scaled n yU hy
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices (0 : R) = -(((yU⁻¹ : Rˣ) : R) * star n.x) +
        star ((yU⁻¹ : Rˣ) : R) * star n.x * (star (yU : R) * ((yU⁻¹ : Rˣ) : R)) by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, star_mul, star_star]
    calc (0 : R) = -(((yU⁻¹ : Rˣ) : R) * star n.x) +
            (star (yU : R) * star ((yU⁻¹ : Rˣ) : R)) * (((yU⁻¹ : Rˣ) : R) * star n.x) := by
          rw [hsy1, one_mul]; ring
      _ = -(((yU⁻¹ : Rˣ) : R) * star n.x) +
            star ((yU⁻¹ : Rˣ) : R) * star n.x * (star (yU : R) * ((yU⁻¹ : Rˣ) : R)) := by ring
  · suffices (0 : R) = ((yU⁻¹ : Rˣ) : R) +
        star ((yU⁻¹ : Rˣ) : R) * star n.x * (star (yU : R) * ((yU⁻¹ : Rˣ) : R)) *
          (n.x * star ((yU⁻¹ : Rˣ) : R)) + star ((yU⁻¹ : Rˣ) : R) by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, star_mul, star_star]
    calc (0 : R) = ((yU⁻¹ : Rˣ) : R) + (star (yU : R) * star ((yU⁻¹ : Rˣ) : R)) *
            (star n.x * n.x * (((yU⁻¹ : Rˣ) : R) * star ((yU⁻¹ : Rˣ) : R))) +
            star ((yU⁻¹ : Rˣ) : R) := by rw [hsy1, one_mul]; linear_combination -hmid
      _ = ((yU⁻¹ : Rˣ) : R) +
            star ((yU⁻¹ : Rˣ) : R) * star n.x * (star (yU : R) * ((yU⁻¹ : Rˣ) : R)) *
              (n.x * star ((yU⁻¹ : Rˣ) : R)) + star ((yU⁻¹ : Rˣ) : R) := by ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices (1 : R) = -(n.x * (((yU⁻¹ : Rˣ) : R) * star n.x)) +
        -(star (yU : R) * ((yU⁻¹ : Rˣ) : R)) by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, star_mul, star_star]
    have hstar_eq : -(star (yU : R) + star n.x * n.x) = (yU : R) := by linear_combination -hn
    calc (1 : R) = (yU : R) * ((yU⁻¹ : Rˣ) : R) := hy1.symm
      _ = -(star (yU : R) + star n.x * n.x) * ((yU⁻¹ : Rˣ) : R) := by rw [hstar_eq]
      _ = -(n.x * (((yU⁻¹ : Rˣ) : R) * star n.x)) + -(star (yU : R) * ((yU⁻¹ : Rˣ) : R)) := by ring
  · suffices (0 : R) = n.x * ((yU⁻¹ : Rˣ) : R) +
        -(star (yU : R) * ((yU⁻¹ : Rˣ) : R) * (n.x * star ((yU⁻¹ : Rˣ) : R))) by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, star_mul, star_star]
    calc (0 : R) = n.x * ((yU⁻¹ : Rˣ) : R) -
            n.x * ((yU⁻¹ : Rˣ) : R) * (star (yU : R) * star ((yU⁻¹ : Rˣ) : R)) := by
          rw [hsy1, mul_one, sub_self]
      _ = n.x * ((yU⁻¹ : Rˣ) : R) +
            -(star (yU : R) * ((yU⁻¹ : Rˣ) : R) * (n.x * star ((yU⁻¹ : Rˣ) : R))) := by ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hy.symm]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, star_mul, star_star]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]

end AntiDiagU21

/-! ### Unramified Gindikin–Karpelevich Factors and Algebraic Borel Constant Term -/

section GindikinKarpelevich

/-- Unramified inert Gindikin–Karpelevich factor at residue size `q` and Satake parameter `α`:
`((1 - α q^{-(2s+2)})(1 + α q^{-(2s+1)})) / ((1 - α q^{-2s})(1 + α q^{-2s}))`. -/
@[expose]
noncomputable def inertGKFactor (q α s : ℂ) : ℂ :=
  ((1 - α * q ^ (-(2 * s + 2))) * (1 + α * q ^ (-(2 * s + 1)))) /
    ((1 - α * q ^ (-(2 * s))) * (1 + α * q ^ (-(2 * s))))

/-- Unramified split Gindikin–Karpelevich factor at residue size `q` and parameters `α₁, α₂`:
`((1 - α₁ q^{-(s+1)})(1 - α₂ q^{-(s+1)})(1 - α₁ α₂ q^{-(2s+1)})) /
 ((1 - α₁ q^{-s})(1 - α₂ q^{-s})(1 - α₁ α₂ q^{-2s}))`. -/
@[expose]
noncomputable def splitGKFactor (q α₁ α₂ s : ℂ) : ℂ :=
  ((1 - α₁ * q ^ (-(s + 1))) * (1 - α₂ * q ^ (-(s + 1))) *
      (1 - α₁ * α₂ * q ^ (-(2 * s + 1)))) /
    ((1 - α₁ * q ^ (-s)) * (1 - α₂ * q ^ (-s)) * (1 - α₁ * α₂ * q ^ (-(2 * s))))

private lemma cpow_two_mul (q z : ℂ) : q ^ z * q ^ z = q ^ (2 * z) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hz : z = 0
    · subst hz; simp
    · have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
      simp [Complex.zero_cpow hz, Complex.zero_cpow h2z]
  · rw [← Complex.cpow_add _ _ hq, two_mul]

private lemma cpow_neg_two_add (q z : ℂ) : q ^ (-z) * q ^ (-z) = q ^ (-(2 * z)) := by
  simpa [neg_mul] using cpow_two_mul q (-z)

/-- Exact difference-of-squares denominator identity for `inertGKFactor`. -/
theorem inertGKFactor_denom_eq (q α s : ℂ) :
    (1 - α * q ^ (-(2 * s))) * (1 + α * q ^ (-(2 * s))) = 1 - α ^ 2 * q ^ (-(4 * s)) := by
  have hpow : q ^ (-(2 * s)) * q ^ (-(2 * s)) = q ^ (-(4 * s)) := by
    simpa [show (2 : ℂ) * (2 * s) = 4 * s by ring] using cpow_neg_two_add q (2 * s)
  calc (1 - α * q ^ (-(2 * s))) * (1 + α * q ^ (-(2 * s)))
      = 1 - (α * α) * (q ^ (-(2 * s)) * q ^ (-(2 * s))) := by ring
    _ = 1 - α ^ 2 * q ^ (-(4 * s)) := by rw [hpow, sq]

/-- Quadratic base-change specialization relating `splitGKFactor` and `inertGKFactor`:
`splitGKFactor q β (-β) s = inertGKFactor q (β ^ 2) s`. -/
theorem inertGKFactor_eq_splitGKFactor (q β s : ℂ) :
    splitGKFactor q β (-β) s = inertGKFactor q (β ^ 2) s := by
  have hs : q ^ (-s) * q ^ (-s) = q ^ (-(2 * s)) := cpow_neg_two_add q s
  have hs1 : q ^ (-(s + 1)) * q ^ (-(s + 1)) = q ^ (-(2 * s + 2)) := by
    simpa [show (2 : ℂ) * (s + 1) = 2 * s + 2 by ring] using cpow_neg_two_add q (s + 1)
  simp only [splitGKFactor, inertGKFactor]
  congr 1
  · calc (1 - β * q ^ (-(s + 1))) * (1 - -β * q ^ (-(s + 1))) *
          (1 - β * -β * q ^ (-(2 * s + 1)))
        = (1 - (β * β) * (q ^ (-(s + 1)) * q ^ (-(s + 1)))) *
            (1 + (β * β) * q ^ (-(2 * s + 1))) := by ring
      _ = (1 - β ^ 2 * q ^ (-(2 * s + 2))) * (1 + β ^ 2 * q ^ (-(2 * s + 1))) := by rw [hs1, sq]
  · calc (1 - β * q ^ (-s)) * (1 - -β * q ^ (-s)) * (1 - β * -β * q ^ (-(2 * s)))
        = (1 - (β * β) * (q ^ (-s) * q ^ (-s))) * (1 + (β * β) * q ^ (-(2 * s))) := by ring
      _ = (1 - β ^ 2 * q ^ (-(2 * s))) * (1 + β ^ 2 * q ^ (-(2 * s))) := by rw [hs, sq]

/-- Evaluation of `inertGKFactor` at `s = 0`. -/
theorem inertGKFactor_zero (q α : ℂ) :
    inertGKFactor q α 0 =
      ((1 - α * q ^ (-2 : ℂ)) * (1 + α * q ^ (-1 : ℂ))) / (1 - α ^ 2) := by
  simp [inertGKFactor]; ring

/-- Evaluation of `splitGKFactor` at `s = 0`. -/
theorem splitGKFactor_zero (q α₁ α₂ : ℂ) :
    splitGKFactor q α₁ α₂ 0 =
      ((1 - α₁ * q ^ (-1 : ℂ)) * (1 - α₂ * q ^ (-1 : ℂ)) * (1 - α₁ * α₂ * q ^ (-1 : ℂ))) /
        ((1 - α₁) * (1 - α₂) * (1 - α₁ * α₂)) := by
  simp [splitGKFactor]

private lemma one_sub_cpow_ne_zero {q : ℝ} (hq : 1 < q) {α z : ℂ}
    (hα : ‖α‖ = 1) (hz : z.re < 0) : 1 - α * (q : ℂ) ^ z ≠ 0 := by
  intro h
  have h1 : ‖α * (q : ℂ) ^ z‖ < 1 := by
    rw [norm_mul, hα, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq hz
  have heq : α * (q : ℂ) ^ z = 1 := (sub_eq_zero.mp h).symm
  rw [heq, norm_one] at h1
  exact lt_irrefl _ h1

private lemma one_add_cpow_ne_zero {q : ℝ} (hq : 1 < q) {α z : ℂ}
    (hα : ‖α‖ = 1) (hz : z.re < 0) : 1 + α * (q : ℂ) ^ z ≠ 0 := by
  simpa [sub_neg_eq_add, neg_mul] using one_sub_cpow_ne_zero hq (α := -α) (by simpa using hα) hz

/-- Nonvanishing and regularity of `inertGKFactor q α s` in `Re(s) > 0` for `q > 1` and
`|α| = 1`. -/
theorem inertGKFactor_ne_zero_of_re_pos {q : ℝ} (hq : 1 < q) {α s : ℂ}
    (hα : ‖α‖ = 1) (hs : 0 < s.re) : inertGKFactor q α s ≠ 0 :=
  div_ne_zero
    (mul_ne_zero
      (one_sub_cpow_ne_zero hq hα (by simp; linarith))
      (one_add_cpow_ne_zero hq hα (by simp; linarith)))
    (mul_ne_zero
      (one_sub_cpow_ne_zero hq hα (by simp; linarith))
      (one_add_cpow_ne_zero hq hα (by simp; linarith)))

/-- Nonvanishing and regularity of `splitGKFactor q α₁ α₂ s` in `Re(s) > 0` for `q > 1` and
`|α₁| = |α₂| = 1`. -/
theorem splitGKFactor_ne_zero_of_re_pos {q : ℝ} (hq : 1 < q) {α₁ α₂ s : ℂ}
    (hα₁ : ‖α₁‖ = 1) (hα₂ : ‖α₂‖ = 1) (hs : 0 < s.re) :
    splitGKFactor q α₁ α₂ s ≠ 0 := by
  have hα₁₂ : ‖α₁ * α₂‖ = 1 := by rw [norm_mul, hα₁, hα₂, one_mul]
  exact div_ne_zero
    (mul_ne_zero
      (mul_ne_zero (one_sub_cpow_ne_zero hq hα₁ (by simp; linarith))
        (one_sub_cpow_ne_zero hq hα₂ (by simp; linarith)))
      (one_sub_cpow_ne_zero hq hα₁₂ (by simp; linarith)))
    (mul_ne_zero
      (mul_ne_zero (one_sub_cpow_ne_zero hq hα₁ (by simp; linarith))
        (one_sub_cpow_ne_zero hq hα₂ (by simp; linarith)))
      (one_sub_cpow_ne_zero hq hα₁₂ (by simp; linarith)))

/-- Algebraic Borel constant term of an Eisenstein series along a torus `T`:
`δ_B^{1/2}(t) * (χ(t) + c · χ^w(t))`. -/
@[expose]
def eisensteinBorelConstTerm {T : Type u} (modHalf chi chiWeyl : T → ℂ)
    (intertwiner : ℂ) (t : T) : ℂ :=
  modHalf t * (chi t + intertwiner * chiWeyl t)

/-- Evaluation of `eisensteinBorelConstTerm` at zero intertwiner. -/
@[simp]
theorem eisensteinBorelConstTerm_zero_intertwiner {T : Type u} (modHalf chi chiWeyl : T → ℂ)
    (t : T) :
    eisensteinBorelConstTerm modHalf chi chiWeyl 0 t = modHalf t * chi t := by
  simp [eisensteinBorelConstTerm]

/-- Functional equation of the algebraic Borel constant term under Weyl reflection when
`intertwiner * intertwinerDual = 1`. -/
theorem eisensteinBorelConstTerm_reflection {T : Type u} (modHalf chi chiWeyl : T → ℂ)
    {intertwiner intertwinerDual : ℂ} (hinv : intertwiner * intertwinerDual = 1) (t : T) :
    intertwiner * eisensteinBorelConstTerm modHalf chiWeyl chi intertwinerDual t =
      eisensteinBorelConstTerm modHalf chi chiWeyl intertwiner t := by
  simp only [eisensteinBorelConstTerm]
  calc intertwiner * (modHalf t * (chiWeyl t + intertwinerDual * chi t))
      = modHalf t * ((intertwiner * intertwinerDual) * chi t + intertwiner * chiWeyl t) := by ring
    _ = modHalf t * (chi t + intertwiner * chiWeyl t) := by rw [hinv, one_mul]

/-- Bellaïche–Chenevier constant-term congruence principle: after clearing the intertwining
denominator `d`, reducing modulo an ideal `I` containing `d` isolates the Weyl-reflected term
`num * chiWeyl t`, so the cleared constant term vanishes modulo `I` iff `num * chiWeyl t ∈ I`. -/
theorem eisensteinBorelConstTerm_cleared_pole_vanishing {R : Type u} {T : Type v}
    [CommRing R] (I : Ideal R) {d num : R} (hd : d ∈ I) (chi chiWeyl : T → R) (t : T) :
    (Ideal.Quotient.mk I (d * chi t + num * chiWeyl t) =
      Ideal.Quotient.mk I (num * chiWeyl t)) ∧
      (d * chi t + num * chiWeyl t ∈ I ↔ num * chiWeyl t ∈ I) := by
  have hdI : d * chi t ∈ I := I.mul_mem_right (chi t) hd
  refine ⟨Ideal.Quotient.eq.mpr (by simpa [add_sub_cancel_right] using hdI),
    fun h ↦ by simpa [add_sub_cancel_left] using I.sub_mem h hdI,
    fun h ↦ I.add_mem hdI h⟩

end GindikinKarpelevich

/-! ### DVR Cyclic Quotient Length, Congruence Modules, and Galois 1-Cocycle Extraction -/

section CongruenceLengthAndCocycle

section DVRLengthHelpers

variable {R : Type u} [CommRing R]

private lemma pow_succ_mul_sub_pow {ϖ : R} (n : ℕ) :
    Ideal.span ({ϖ ^ (n + 1)} : Set R) ≤ Ideal.span ({ϖ ^ n} : Set R) := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨ϖ, by rw [pow_succ]⟩

/-- Surjectivity of an `R`-linear functional from an element hitting a unit. -/
theorem surjective_of_isUnit_apply {M : Type v} [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) {e₀ : M} (hu : IsUnit (φ e₀)) : Function.Surjective φ := by
  intro r; rcases hu with ⟨u, hu⟩
  exact ⟨(r * ((u⁻¹ : Rˣ) : R)) • e₀, by simp [smul_eq_mul, ← hu, mul_assoc]⟩

end DVRLengthHelpers

section DVRLength

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma ideal_span_irreducible_isMaximal {ϖ : R} (hϖ : Irreducible ϖ) :
    (Ideal.span {ϖ}).IsMaximal := by
  rw [← hϖ.maximalIdeal_eq]
  exact IsLocalRing.maximalIdeal.isMaximal R

/-- Exact `R`-module length of the cyclic DVR quotient `R ⧸ (ϖ ^ n)` equals `n`. -/
theorem length_quotient_span_pow {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    Module.length R (R ⧸ Ideal.span ({ϖ ^ n} : Set R)) = n := by
  induction n with
  | zero =>
    rw [show Ideal.span ({ϖ ^ 0} : Set R) = ⊤ by simp]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp
  | succ n ih =>
    let I : Ideal R := Ideal.span ({ϖ ^ n} : Set R)
    let J : Ideal R := Ideal.span ({ϖ ^ (n + 1)} : Set R)
    have hJI : J ≤ I := pow_succ_mul_sub_pow n
    let K : Submodule R (R ⧸ J) := Submodule.map J.mkQ (I : Submodule R R)
    have hker : LinearMap.ker (Submodule.factor hJI) = K := by
      refine Submodule.ext fun x ↦ ?_
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        rw [LinearMap.mem_ker]
        change (Submodule.factor hJI) (J.mkQ x) = 0 ↔
          J.mkQ x ∈ Submodule.map J.mkQ (I : Submodule R R)
        rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change x ∈ I ↔ J.mkQ x ∈ Submodule.map J.mkQ (I : Submodule R R)
        refine ⟨fun hx ↦ Submodule.mem_map.mpr ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
        rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
        simpa [sub_sub_cancel] using I.sub_mem hy (hJI ((Submodule.Quotient.eq J).mp hyx))
    have hquot : ((R ⧸ J) ⧸ K) ≃ₗ[R] (R ⧸ I) :=
      (Submodule.quotEquivOfEq K _ hker.symm).trans
        (LinearMap.quotKerEquivOfSurjective (Submodule.factor hJI)
          (Submodule.factor_surjective hJI))
    have hlen_add : Module.length R (R ⧸ J) =
        Module.length R K + Module.length R ((R ⧸ J) ⧸ K) :=
      Module.length_eq_add_of_exact K.subtype K.mkQ
        K.subtype_injective K.mkQ_surjective (LinearMap.exact_subtype_mkQ K)
    let φ : R →ₗ[R] K :=
      { toFun := fun r ↦ ⟨J.mkQ (r * ϖ ^ n), Submodule.mem_map.mpr
          ⟨r * ϖ ^ n, Ideal.mem_span_singleton.mpr ⟨r, mul_comm _ _⟩, rfl⟩⟩
        map_add' := fun r s ↦ Subtype.ext <| by simp [add_mul, map_add]
        map_smul' := fun c r ↦ Subtype.ext <| by
          simp only [RingHom.id_apply, Submodule.mkQ_apply, Submodule.coe_smul_of_tower,
            ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_assoc] }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
      rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
      exact ⟨r, Subtype.ext (by simpa [φ, mul_comm] using hyx)⟩
    have hφ_ker : LinearMap.ker φ = Ideal.span ({ϖ} : Set R) := by
      ext r
      rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
      change J.mkQ (r * ϖ ^ n) = 0 ↔ r ∈ Ideal.span ({ϖ} : Set R)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, mul_right_cancel₀ (pow_ne_zero n hϖ.ne_zero) <| by
          calc r * ϖ ^ n = ϖ ^ (n + 1) * q := hq
            _ = (ϖ * q) * ϖ ^ n := by rw [pow_succ]; ring⟩,
        fun ⟨q, hr⟩ ↦ ⟨q, by rw [hr, pow_succ]; ring⟩⟩
    have hK_iso : (R ⧸ Ideal.span ({ϖ} : Set R)) ≃ₗ[R] K :=
      (Submodule.quotEquivOfEq (Ideal.span ({ϖ} : Set R)) _ hφ_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
    have hlen_K : Module.length R K = 1 :=
      (Module.length_eq_one_iff (R := R) (M := K)).mpr <|
        (isSimpleModule_iff_quot_maximal (R := R) (M := K)).mpr
          ⟨Ideal.span ({ϖ} : Set R), ideal_span_irreducible_isMaximal hϖ, ⟨hK_iso.symm⟩⟩
    rw [hlen_add, hlen_K, hquot.length_eq, ih, add_comm]
    norm_cast

/-- Exact `R`-module length of `R ⧸ (x)` for any element `x = u * ϖ ^ n` with `u : Rˣ`. -/
theorem length_quotient_span_of_associated {ϖ : R} (hϖ : Irreducible ϖ) {x : R}
    (u : Rˣ) (n : ℕ) (hx : x = (u : R) * ϖ ^ n) :
    Module.length R (R ⧸ Ideal.span ({x} : Set R)) = n := by
  have hspan : Ideal.span ({x} : Set R) = Ideal.span ({ϖ ^ n} : Set R) := by
    rw [hx, Ideal.span_singleton_eq_span_singleton]
    exact ⟨u⁻¹, by rw [mul_comm (u : R) (ϖ ^ n), mul_assoc, Units.mul_inv, mul_one]⟩
  rw [hspan]
  exact length_quotient_span_pow hϖ n

/-- Exact congruence-quotient isomorphism `M ⧸ (ker φ ⊔ R · e) ≃ₗ[R] R ⧸ (ϖ ^ n)` for a
surjective constant-term functional `φ : M →ₗ[R] R` with `φ e = u * ϖ ^ n`. -/
noncomputable def congruenceQuotientEquiv {M : Type v} [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (hφ : Function.Surjective φ) {e : M} {ϖ : R} (u : Rˣ) (n : ℕ)
    (he : φ e = (u : R) * ϖ ^ n) :
    (M ⧸ (LinearMap.ker φ ⊔ Submodule.span R ({e} : Set M))) ≃ₗ[R]
      (R ⧸ Ideal.span ({ϖ ^ n} : Set R)) := by
  let I : Ideal R := Ideal.span ({ϖ ^ n} : Set R)
  let ψ : M →ₗ[R] (R ⧸ I) := I.mkQ.comp φ
  have hker : LinearMap.ker ψ = LinearMap.ker φ ⊔ Submodule.span R ({e} : Set M) := by
    ext m
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ψ, I, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      have h1 : m - (r * ((u⁻¹ : Rˣ) : R)) • e ∈ LinearMap.ker φ := by
        change φ (m - (r * ((u⁻¹ : Rˣ) : R)) • e) = 0
        simp only [map_sub, map_smul, smul_eq_mul, he, hr]
        calc ϖ ^ n * r - r * ((u⁻¹ : Rˣ) : R) * ((u : R) * ϖ ^ n)
            = ϖ ^ n * r - r * (((u⁻¹ : Rˣ) : R) * (u : R)) * ϖ ^ n := by ring
          _ = 0 := by rw [Units.inv_mul, mul_one]; ring
      have h2 : (r * ((u⁻¹ : Rˣ) : R)) • e ∈ Submodule.span R ({e} : Set M) :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      simpa [sub_add_cancel] using Submodule.add_mem_sup h1 h2
    · intro hm
      rcases Submodule.mem_sup.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hm₂ with ⟨r, rfl⟩
      have hm₁' : φ m₁ = 0 := hm₁
      exact ⟨r * (u : R), by simp only [map_add, hm₁', zero_add, map_smul, smul_eq_mul, he]; ring⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ ((Submodule.Quotient.mk_surjective I).comp hφ))

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Evaluation of `congruenceQuotientEquiv` on a quotient representative `m : M`. -/
@[simp]
theorem congruenceQuotientEquiv_mk {M : Type v} [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (hφ : Function.Surjective φ) {e : M} {ϖ : R} (u : Rˣ) (n : ℕ)
    (he : φ e = (u : R) * ϖ ^ n) (m : M) :
    congruenceQuotientEquiv φ hφ u n he (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (φ m) := by
  simp [congruenceQuotientEquiv]; rfl

/-- Exact Ribet / Bellaïche–Chenevier DVR congruence length theorem:
if `φ : M →ₗ[R] R` is surjective and `φ e = u * ϖ ^ n`, then
`Module.length R (M ⧸ (ker φ ⊔ R · e)) = n`. -/
theorem length_congruence_quotient_of_constTerm {M : Type v} [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (hφ : Function.Surjective φ) {e : M} {ϖ : R} (hϖ : Irreducible ϖ)
    (u : Rˣ) (n : ℕ) (he : φ e = (u : R) * ϖ ^ n) :
    Module.length R (M ⧸ (LinearMap.ker φ ⊔ Submodule.span R ({e} : Set M))) = n := by
  rw [(congruenceQuotientEquiv φ hφ u n he).length_eq]
  exact length_quotient_span_pow hϖ n

end DVRLength

section UpperTriCocycle

variable {G : Type u} [Group G] {R : Type v} [CommRing R]

/-- Predicate asserting that `ρ : G →* GL (Fin 2) R` is upper-triangular with diagonal
`(χ₁, χ₂)`. -/
@[expose]
def IsUpperTriRep (χ₁ χ₂ : G →* Rˣ) (ρ : G →* GL (Fin 2) R) : Prop :=
  ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 = (χ₁ g : R) ∧
    (ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 = (χ₂ g : R)

/-- Characterization of an upper-triangular `2 × 2` representation entrywise. -/
theorem isUpperTriRep_iff (χ₁ χ₂ : G →* Rˣ) (ρ : G →* GL (Fin 2) R) :
    IsUpperTriRep χ₁ χ₂ ρ ↔
      ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 = (χ₁ g : R) ∧
        (ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
        (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 = (χ₂ g : R) :=
  Iff.rfl

/-- Upper-left diagonal entry of an upper-triangular representation. -/
theorem IsUpperTriRep.apply_zero_zero {χ₁ χ₂ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ₁ χ₂ ρ) (g : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 = (χ₁ g : R) := (hρ g).1

/-- Lower-left vanishing entry of an upper-triangular representation. -/
theorem IsUpperTriRep.apply_one_zero {χ₁ χ₂ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ₁ χ₂ ρ) (g : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := (hρ g).2.1

/-- Lower-right diagonal entry of an upper-triangular representation. -/
theorem IsUpperTriRep.apply_one_one {χ₁ χ₂ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ₁ χ₂ ρ) (g : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 = (χ₂ g : R) := (hρ g).2.2

/-- Inhomogeneous $1$-cocycle `c(g) = (ρ g)₀₁ · χ₂(g)⁻¹` extracted from an upper-triangular
`2 × 2` representation `ρ`. -/
@[expose]
def upperTriCocycle (χ₂ : G →* Rˣ) (ρ : G →* GL (Fin 2) R) (g : G) : R :=
  (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * ((χ₂ g)⁻¹ : Rˣ)

/-- Value of `upperTriCocycle` at the identity element. -/
@[simp]
theorem upperTriCocycle_one (χ₂ : G →* Rˣ) (ρ : G →* GL (Fin 2) R) :
    upperTriCocycle χ₂ ρ 1 = 0 := by simp [upperTriCocycle]

/-- Exact inhomogeneous $1$-cocycle identity for `upperTriCocycle`:
`c(g h) = c(g) + (χ₁ g / χ₂ g) · c(h)`. -/
theorem upperTriCocycle_mul {χ₁ χ₂ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ₁ χ₂ ρ) (g h : G) :
    upperTriCocycle χ₂ ρ (g * h) =
      upperTriCocycle χ₂ ρ g + (χ₁ g : R) * ((χ₂ g)⁻¹ : Rˣ) * upperTriCocycle χ₂ ρ h := by
  simp only [upperTriCocycle, map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue]
  rw [hρ.apply_zero_zero g, hρ.apply_one_one h]
  have hχ₂h : (χ₂ h : R) * ((χ₂ h)⁻¹ : Rˣ) = 1 := Units.mul_inv (χ₂ h)
  calc ((χ₁ g : R) * (ρ h : Matrix (Fin 2) (Fin 2) R) 0 1 +
          (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * (χ₂ h : R)) *
        (((χ₂ h)⁻¹ : Rˣ) * ((χ₂ g)⁻¹ : Rˣ))
      = (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * ((χ₂ g)⁻¹ : Rˣ) *
          ((χ₂ h : R) * ((χ₂ h)⁻¹ : Rˣ)) +
          (χ₁ g : R) * ((χ₂ g)⁻¹ : Rˣ) *
            ((ρ h : Matrix (Fin 2) (Fin 2) R) 0 1 * ((χ₂ h)⁻¹ : Rˣ)) := by ring
    _ = (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * ((χ₂ g)⁻¹ : Rˣ) +
          (χ₁ g : R) * ((χ₂ g)⁻¹ : Rˣ) *
            ((ρ h : Matrix (Fin 2) (Fin 2) R) 0 1 * ((χ₂ h)⁻¹ : Rˣ)) := by rw [hχ₂h, mul_one]

/-- Predicate asserting that `c : G → R` is a $1$-coboundary for the character `χ₁ / χ₂`:
`c(g) = (χ₁(g) χ₂(g)⁻¹ - 1) · v` for some `v : R`. -/
@[expose]
def IsUpperTriCoboundary (χ₁ χ₂ : G →* Rˣ) (c : G → R) : Prop :=
  ∃ v : R, ∀ g : G, c g = ((χ₁ g : R) * ((χ₂ g)⁻¹ : Rˣ) - 1) * v

/-- Entrywise characterization of `IsUpperTriCoboundary`. -/
theorem isUpperTriCoboundary_iff (χ₁ χ₂ : G →* Rˣ) (c : G → R) :
    IsUpperTriCoboundary χ₁ χ₂ c ↔
      ∃ v : R, ∀ g : G, c g = ((χ₁ g : R) * ((χ₂ g)⁻¹ : Rˣ) - 1) * v :=
  Iff.rfl

/-- The zero cochain is always a $1$-coboundary. -/
@[simp]
theorem isUpperTriCoboundary_zero (χ₁ χ₂ : G →* Rˣ) :
    IsUpperTriCoboundary χ₁ χ₂ (0 : G → R) :=
  ⟨0, fun _ ↦ by simp⟩

/-- Upper-triangular unipotent matrix `!![1, -v; 0, 1]` in `GL (Fin 2) R`. -/
def unipotentUpper2 (v : R) : GL (Fin 2) R :=
  ⟨!![1, -v; 0, 1], !![1, v; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Matrix representation of `unipotentUpper2 v`. -/
@[simp, grind =]
theorem coe_unipotentUpper2 (v : R) :
    (unipotentUpper2 v : Matrix (Fin 2) (Fin 2) R) = !![1, -v; 0, 1] := by rfl

/-- Matrix representation of `(unipotentUpper2 v)⁻¹`. -/
@[grind =]
theorem coe_unipotentUpper2_inv (v : R) :
    (((unipotentUpper2 v)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, v; 0, 1] := by rfl

/-- Diagonal `2 × 2` representation `g ↦ diag(χ₁ g, χ₂ g)` in `GL (Fin 2) R`. -/
def diagRep (χ₁ χ₂ : G →* Rˣ) : G →* GL (Fin 2) R where
  toFun g :=
    ⟨!![(χ₁ g : R), 0; 0, (χ₂ g : R)], !![((χ₁ g)⁻¹ : Rˣ), 0; 0, ((χ₂ g)⁻¹ : Rˣ)],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  map_one' := Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix representation of `diagRep χ₁ χ₂ g`. -/
@[simp, grind =]
theorem coe_diagRep (χ₁ χ₂ : G →* Rˣ) (g : G) :
    (diagRep χ₁ χ₂ g : Matrix (Fin 2) (Fin 2) R) = !![(χ₁ g : R), 0; 0, (χ₂ g : R)] := by rfl

/-- Every diagonal representation `diagRep χ₁ χ₂` is upper-triangular with diagonal
`(χ₁, χ₂)`. -/
@[simp]
theorem isUpperTriRep_diagRep (χ₁ χ₂ : G →* Rˣ) :
    IsUpperTriRep χ₁ χ₂ (diagRep χ₁ χ₂) := by
  intro g
  simp [coe_diagRep]

/-- The extracted $1$-cocycle of `diagRep χ₁ χ₂` vanishes identically. -/
@[simp]
theorem upperTriCocycle_diagRep (χ₁ χ₂ : G →* Rˣ) (g : G) :
    upperTriCocycle χ₂ (diagRep χ₁ χ₂) g = 0 := by
  simp [upperTriCocycle, coe_diagRep]

/-- Exact coboundary-splitting equivalence: `upperTriCocycle χ₂ ρ` is a coboundary iff `ρ` is
conjugate by an upper-triangular unipotent matrix `!![1, -v; 0, 1]` to `diag(χ₁, χ₂)`. -/
theorem isUpperTriCoboundary_iff_conj_diag {χ₁ χ₂ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ₁ χ₂ ρ) :
    IsUpperTriCoboundary χ₁ χ₂ (upperTriCocycle χ₂ ρ) ↔
      ∃ v : R, ∀ g : G, ρ g = unipotentUpper2 v * diagRep χ₁ χ₂ g * (unipotentUpper2 v)⁻¹ := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun g ↦ Units.ext ?_⟩
    have hvg : (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * (((χ₂ g)⁻¹ : Rˣ) : R) =
        ((χ₁ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R) - 1) * v := hv g
    have h1 : (((χ₂ g)⁻¹ : Rˣ) : R) * (χ₂ g : R) = 1 := Units.inv_mul (χ₂ g)
    have h01 : (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 = ((χ₁ g : R) - (χ₂ g : R)) * v := by
      calc (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1
          = ((ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * (((χ₂ g)⁻¹ : Rˣ) : R)) * (χ₂ g : R) := by
            rw [mul_assoc, h1, mul_one]
        _ = (((χ₁ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R) - 1) * v) * (χ₂ g : R) :=
            congrArg (· * (χ₂ g : R)) hvg
        _ = ((χ₁ g : R) * ((((χ₂ g)⁻¹ : Rˣ) : R) * (χ₂ g : R)) - (χ₂ g : R)) * v := by ring
        _ = ((χ₁ g : R) - (χ₂ g : R)) * v := by rw [h1, mul_one]
    rw [Units.val_mul, Units.val_mul, coe_unipotentUpper2, coe_diagRep, coe_unipotentUpper2_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hρ.apply_zero_zero g, hρ.apply_one_zero g, hρ.apply_one_one g, h01,
        Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rintro ⟨v, hv⟩
    refine ⟨v, fun g ↦ ?_⟩
    have hmat := congrArg (fun x : GL (Fin 2) R ↦ (x : Matrix (Fin 2) (Fin 2) R)) (hv g)
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [Units.val_mul, coe_unipotentUpper2, coe_diagRep, coe_unipotentUpper2_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero, cons_val_one]
      at h01
    have h1 : (χ₂ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (χ₂ g)
    simp only [upperTriCocycle, h01]
    calc ((1 * (χ₁ g : R) + -v * 0) * v + (1 * 0 + -v * (χ₂ g : R)) * 1) *
          (((χ₂ g)⁻¹ : Rˣ) : R)
        = (χ₁ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R) * v -
            ((χ₂ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R)) * v := by ring
      _ = ((χ₁ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R) - 1) * v := by rw [h1]; ring

/-- If `ρ` is not upper-triangularly diagonalizable, its extracted $1$-cocycle is non-coboundary. -/
theorem not_isUpperTriCoboundary_of_not_conj_diag {χ₁ χ₂ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ₁ χ₂ ρ)
    (hns : ¬ ∃ v : R, ∀ g : G, ρ g = unipotentUpper2 v * diagRep χ₁ χ₂ g * (unipotentUpper2 v)⁻¹) :
    ¬ IsUpperTriCoboundary χ₁ χ₂ (upperTriCocycle χ₂ ρ) :=
  mt (isUpperTriCoboundary_iff_conj_diag hρ).mp hns

/-- When `χ₁ = χ₂ = χ`, `upperTriCocycle χ ρ` is an additive homomorphism `G → R`. -/
theorem upperTriCocycle_add_of_eq {χ : G →* Rˣ} {ρ : G →* GL (Fin 2) R}
    (hρ : IsUpperTriRep χ χ ρ) (g h : G) :
    upperTriCocycle χ ρ (g * h) = upperTriCocycle χ ρ g + upperTriCocycle χ ρ h := by
  simpa using upperTriCocycle_mul hρ g h

/-- When `χ₁ = χ₂ = χ`, `upperTriCocycle χ ρ` is a coboundary iff it vanishes identically. -/
theorem isUpperTriCoboundary_self_iff_eq_zero {χ : G →* Rˣ} (ρ : G →* GL (Fin 2) R) :
    IsUpperTriCoboundary χ χ (upperTriCocycle χ ρ) ↔
      ∀ g : G, upperTriCocycle χ ρ g = 0 := by
  simp [IsUpperTriCoboundary]

/-- Non-split cocycle extraction for equal diagonal characters: if `χ₁ = χ₂` and some `ρ g`
has nonzero `(0, 1)` entry, then `upperTriCocycle χ₂ ρ` is a non-coboundary additive
homomorphism. -/
theorem not_isUpperTriCoboundary_of_offDiag_ne_zero_of_eq_chars {χ : G →* Rˣ}
    {ρ : G →* GL (Fin 2) R} (h01 : ∃ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 ≠ 0) :
    ¬ IsUpperTriCoboundary χ χ (upperTriCocycle χ ρ) := by
  rw [isUpperTriCoboundary_self_iff_eq_zero]
  intro hzero
  rcases h01 with ⟨g, hg⟩
  have hmul := congrArg (· * (χ g : R)) (show (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 *
    (((χ g)⁻¹ : Rˣ) : R) = 0 from hzero g)
  rw [mul_assoc, Units.inv_mul, mul_one, zero_mul] at hmul
  exact hg hmul

end UpperTriCocycle

end CongruenceLengthAndCocycle

/-! ### Private Non-Degenerate & Sharpness Witnesses -/

section Witnesses

private example :
    let x : ℂ := 1 + Complex.I
    let y : ℂ := -1 + Complex.I
    let n : PicardHeisenberg ℂ := ⟨x, y, by
      simp only [x, y, star_add, star_neg, star_one, Complex.star_def, Complex.conj_I]
      linear_combination -Complex.I_sq⟩
    let yU : ℂˣ := Units.mk0 y (by intro h; have := congrArg Complex.re h; simp [y] at this)
    picardWeyl ℂ * n.toU * picardWeyl ℂ =
      (n.bruhatLeft yU rfl).toU * picardWeyl ℂ *
        picardTorusHom ℂ (yU, bruhatTorusUnit yU) * (n.bruhatRight yU rfl).toU :=
  picardBruhatFactorization _ _ rfl

private example : inertGKFactor 3 (-1) (1 / 2) ≠ 0 :=
  inertGKFactor_ne_zero_of_re_pos (q := 3) (by norm_num) (by simp) (by norm_num)

private example : splitGKFactor 3 1 (-1) 1 ≠ 0 :=
  splitGKFactor_ne_zero_of_re_pos (q := 3) (by norm_num) (by simp) (by simp) (by norm_num)

private def witnessUpperTriMod5 : Multiplicative (ZMod 5) →* GL (Fin 2) (ZMod 5) where
  toFun a := unipotentUpper2 (-Multiplicative.toAdd a)
  map_one' := Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma witnessUpperTriMod5_isUpperTri :
    IsUpperTriRep (1 : Multiplicative (ZMod 5) →* (ZMod 5)ˣ) 1 witnessUpperTriMod5 := by
  intro a
  simp [witnessUpperTriMod5]

private example (a b : Multiplicative (ZMod 5)) :
    upperTriCocycle 1 witnessUpperTriMod5 (a * b) =
      upperTriCocycle 1 witnessUpperTriMod5 a + upperTriCocycle 1 witnessUpperTriMod5 b :=
  upperTriCocycle_add_of_eq witnessUpperTriMod5_isUpperTri a b

private example :
    ¬ IsUpperTriCoboundary (1 : Multiplicative (ZMod 5) →* (ZMod 5)ˣ) 1
        (upperTriCocycle 1 witnessUpperTriMod5) := by
  apply not_isUpperTriCoboundary_of_offDiag_ne_zero_of_eq_chars
  refine ⟨Multiplicative.ofAdd 1, ?_⟩
  simp only [witnessUpperTriMod5, MonoidHom.coe_mk, OneHom.coe_mk, coe_unipotentUpper2,
    toAdd_ofAdd, of_apply, cons_val_zero, cons_val_one, neg_neg, ne_eq]
  decide

private example :
    let M : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
    M * picardAntiDiag ℂ * Mᴴ ≠ picardAntiDiag ℂ := by
  intro M h
  have h00 := congrFun (congrFun h 0) 0
  simp [M, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,
    Fin.sum_univ_three, conjTranspose_apply] at h00

end Witnesses

end PaperLib.PicardPelShimura
