module

public import PaperLib.Algebra.NonAssociative.Structurable.AdmissibleTriple
public import PaperLib.Algebra.NonAssociative.Structurable.Simple

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Structurability and Simplicity of Matrix Algebras of Admissible Cubic Triples

Over a commutative ring `F` in which `2` and `6` are invertible, every admissible cubic triple
`t : CubicTriple F J J'` (`IsAdmissibleTriple t`) defines a structurable matrix algebra
`AdmissibleMatrix t` (`PaperLib.StructurableAlgebra.IsAdmissibleTriple.isStructurable`), and over
any field `K` in which `2` and `6` are invertible, `AdmissibleMatrix t` is star-simple
(`PaperLib.StructurableAlgebra.IsAdmissibleTriple.isSimple`) and belongs to Smirnov's fifth simple
class `IsSmirnovSimple K (AdmissibleMatrix t)`. All results are proved under standard Lean axioms.

The proof proceeds in four self-contained stages:
1. **Dual cubic triple and swap equivalence**: `CubicTriple.symm` exchanges `(J, J')`, flips
   `traceForm`, and swaps `(crossJ, norm)` with `(crossJ', norm')`, preserving admissibility
   (`PaperLib.StructurableAlgebra.IsAdmissibleTriple.symm`) and inducing a multiplicative
   star-equivalence `AdmissibleMatrix.swapEquiv` between `AdmissibleMatrix t` and
   `AdmissibleMatrix (CubicTriple.symm t)` that exchanges `e22`/`ofJ'` with `e11`/`ofJ`.
2. **Polarized cubic-triple identities**: Extracting the degree-1 Vandermonde combination from
   $3 (a \times a) \times' (a \times a) = 4 N(a, a, a) a$ and its trace pairing
   $3 N'(a \times a, a \times a, j') = 4 N(a, a, a) T(a, j')$, followed by inclusion-exclusion
   polarization in three variables, establishes the 4-linear identity `crossJ'_crossJ_four` and the
   $(3, 1)$ Springer cross-product identity `crossJ_crossJ'_crossJ_three`.
3. **General structurability**: Checking Allison's derivation identity on `z = e11 t` and
   `z = ofJ t m`, transporting `z = e22 t` and `z = ofJ' t m'` from `CubicTriple.symm t` via
   `swapEquiv`, and summing along `AdmissibleMatrix.eq_add_units` proves
   `PaperLib.StructurableAlgebra.IsAdmissibleTriple.isStructurable`.
4. **Star-simplicity and hypothesis sharpness**: Nondegeneracy of `traceForm` forces every nonzero
   star-ideal of `AdmissibleMatrix t` over a field to contain `e11 t`, `e22 t`, and `1`, proving
   `PaperLib.StructurableAlgebra.IsAdmissibleTriple.isSimple`. Conversely, the unscaled
   non-admissible triple `unitCubicTriple R` (which satisfies trace nondegeneracy, norm duality,
   symmetry, and nontriviality, failing only the cubic adjoint identity) fails `IsStructurable R`
   over every nontrivial commutative ring `R`.

## Main declarations

- `PaperLib.StructurableAlgebra.CubicTriple.symm`,
  `PaperLib.StructurableAlgebra.IsAdmissibleTriple.symm`,
  `PaperLib.StructurableAlgebra.AdmissibleMatrix.toProdLinearEquiv`,
  `PaperLib.StructurableAlgebra.AdmissibleMatrix.instModuleFinite`,
  `PaperLib.StructurableAlgebra.AdmissibleMatrix.swapEquiv`,
  `PaperLib.StructurableAlgebra.AdmissibleMatrix.swapEquiv_mul`,
  `PaperLib.StructurableAlgebra.AdmissibleMatrix.swapEquiv_star`
- `PaperLib.StructurableAlgebra.IsAdmissibleTriple.three_smul_crossJ'_crossJ_self`,
  `PaperLib.StructurableAlgebra.IsAdmissibleTriple.crossJ'_crossJ_four`,
  `PaperLib.StructurableAlgebra.IsAdmissibleTriple.three_mul_norm'_crossJ_self`,
  `PaperLib.StructurableAlgebra.IsAdmissibleTriple.crossJ_crossJ'_crossJ_three`
- `PaperLib.StructurableAlgebra.IsAdmissibleTriple.isStructurable`,
  `PaperLib.StructurableAlgebra.IsAdmissibleTriple.isSimple`,
  `PaperLib.StructurableAlgebra.IsAdmissibleTriple.isSmirnovSimple`,
  `PaperLib.StructurableAlgebra.isSimple_zornTriple`
- `PaperLib.StructurableAlgebra.not_isStructurable_unitCubicTriple`
- `PaperLib.StructurableAlgebra.instIsLinearStarProd`,
  `PaperLib.StructurableAlgebra.instIsStructurableProd`

## References

- B. N. Allison, *A class of nonassociative algebras with involution containing the class of Jordan
  algebras*, Math. Ann. **237** (1978), 133--156, DOI 10.1007/bf01351677.
- B. N. Allison, *Models of isotropic simple Lie algebras*, Comm. Algebra **7** (1979), no. 17,
  1835--1875, DOI 10.1080/00927877908822432.
- O. N. Smirnov, *Simple and semisimple structurable algebras*, Algebra and Logic **29** (1990),
  377--394, DOI 10.1007/bf02215286.
-/

public section

namespace PaperLib.StructurableAlgebra

open _root_.StructurableAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Dual cubic triple and matrix swap equivalence -/

namespace CubicTriple

variable {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
  [AddCommGroup J'] [Module F J']

/-- Dual cubic triple on `(J', J)` obtained by flipping `traceForm` and exchanging `(crossJ, norm)`
with `(crossJ', norm')`. -/
@[expose] def symm (t : CubicTriple F J J') : CubicTriple F J' J where
  traceForm := t.traceForm.flip
  crossJ := t.crossJ'
  crossJ' := t.crossJ
  norm := t.norm'
  norm' := t.norm
  crossJ_comm := t.crossJ'_comm
  crossJ'_comm := t.crossJ_comm

@[simp, grind =] theorem symm_traceForm_apply (t : CubicTriple F J J') (j' : J') (j : J) :
    (symm t).traceForm j' j = t.traceForm j j' := rfl

@[simp, grind =] theorem symm_crossJ (t : CubicTriple F J J') : (symm t).crossJ = t.crossJ' := rfl

@[simp, grind =] theorem symm_crossJ' (t : CubicTriple F J J') : (symm t).crossJ' = t.crossJ := rfl

@[simp, grind =] theorem symm_norm (t : CubicTriple F J J') : (symm t).norm = t.norm' := rfl

@[simp, grind =] theorem symm_norm' (t : CubicTriple F J J') : (symm t).norm' = t.norm := rfl

@[simp, grind =] theorem symm_sharpJ [Invertible (2 : F)] (t : CubicTriple F J J') (j' : J') :
    (symm t).sharpJ j' = t.sharpJ' j' := rfl

@[simp, grind =] theorem symm_sharpJ' [Invertible (2 : F)] (t : CubicTriple F J J') (j : J) :
    (symm t).sharpJ' j = t.sharpJ j := rfl

end CubicTriple

/-- Dualizing an admissible cubic triple preserves admissibility. -/
theorem IsAdmissibleTriple.symm {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
    {t : CubicTriple F J J'} (ht : IsAdmissibleTriple t) :
    IsAdmissibleTriple (CubicTriple.symm t) where
  traceForm_nondeg_left := ht.traceForm_nondeg_right
  traceForm_nondeg_right := ht.traceForm_nondeg_left
  traceForm_crossJ j' k' l' := ht.traceForm_crossJ' j' k' l'
  traceForm_crossJ' j k l := ht.traceForm_crossJ j k l
  norm_symm_23 := ht.norm'_symm_23
  norm'_symm_23 := ht.norm_symm_23
  norm_nontrivial := ht.norm'_nontrivial
  norm'_nontrivial := ht.norm_nontrivial
  adjoint_J := ht.adjoint_J'
  adjoint_J' := ht.adjoint_J

namespace AdmissibleMatrix

variable {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
  [AddCommGroup J'] [Module F J']

/-- Underlying `F`-linear equivalence `AdmissibleMatrix t ≃ₗ[F] (F × J) × (J' × F)` exposing the
four matrix entries `(a, j, j', b)`. -/
@[expose] def toProdLinearEquiv (t : CubicTriple F J J') :
    AdmissibleMatrix t ≃ₗ[F] (F × J) × (J' × F) where
  toFun x := ((x.a, x.j), (x.j', x.b))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (t : CubicTriple F J J') (x : AdmissibleMatrix t) :
    toProdLinearEquiv t x = ((x.a, x.j), (x.j', x.b)) := rfl

/-- `AdmissibleMatrix t` is a finite `F`-module (in particular finite-dimensional when `F` is a
field) whenever `J` and `J'` are finite `F`-modules. -/
instance instModuleFinite [Module.Finite F J] [Module.Finite F J'] (t : CubicTriple F J J') :
    Module.Finite F (AdmissibleMatrix t) :=
  Module.Finite.equiv (toProdLinearEquiv t).symm

/-- Canonical `F`-linear equivalence exchanging `(a, j, j', b)` in `AdmissibleMatrix t` with
`(b, j', j, a)` in `AdmissibleMatrix (CubicTriple.symm t)`. -/
@[expose] def swapEquiv (t : CubicTriple F J J') :
    AdmissibleMatrix t ≃ₗ[F] AdmissibleMatrix (CubicTriple.symm t) where
  toFun x := ⟨x.b, x.j', x.j, x.a⟩
  invFun y := ⟨y.b, y.j', y.j, y.a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem swapEquiv_a (t : CubicTriple F J J') (x : AdmissibleMatrix t) :
    (swapEquiv t x).a = x.b := rfl

@[simp, grind =] theorem swapEquiv_j (t : CubicTriple F J J') (x : AdmissibleMatrix t) :
    (swapEquiv t x).j = x.j' := rfl

@[simp, grind =] theorem swapEquiv_j' (t : CubicTriple F J J') (x : AdmissibleMatrix t) :
    (swapEquiv t x).j' = x.j := rfl

@[simp, grind =] theorem swapEquiv_b (t : CubicTriple F J J') (x : AdmissibleMatrix t) :
    (swapEquiv t x).b = x.a := rfl

/-- `swapEquiv t` preserves matrix multiplication. -/
@[simp, grind =] theorem swapEquiv_mul (t : CubicTriple F J J') (x y : AdmissibleMatrix t) :
    swapEquiv t (x * y) = swapEquiv t x * swapEquiv t y := by
  ext
  · simp only [swapEquiv_a, _root_.StructurableAlgebra.AdmissibleMatrix.mul_b,
      _root_.StructurableAlgebra.AdmissibleMatrix.mul_a, swapEquiv_j, swapEquiv_j',
      CubicTriple.symm_traceForm_apply]; ring
  · simp only [swapEquiv_j, _root_.StructurableAlgebra.AdmissibleMatrix.mul_j',
      _root_.StructurableAlgebra.AdmissibleMatrix.mul_j, swapEquiv_a, swapEquiv_b, swapEquiv_j',
      CubicTriple.symm_crossJ']; abel
  · simp only [swapEquiv_j', _root_.StructurableAlgebra.AdmissibleMatrix.mul_j,
      _root_.StructurableAlgebra.AdmissibleMatrix.mul_j', swapEquiv_a, swapEquiv_b, swapEquiv_j,
      CubicTriple.symm_crossJ]; abel
  · simp only [swapEquiv_b, _root_.StructurableAlgebra.AdmissibleMatrix.mul_a,
      _root_.StructurableAlgebra.AdmissibleMatrix.mul_b, swapEquiv_j, swapEquiv_j',
      CubicTriple.symm_traceForm_apply]; ring

/-- `swapEquiv t` preserves the diagonal-exchange involution `star`. -/
@[simp, grind =] theorem swapEquiv_star (t : CubicTriple F J J') (x : AdmissibleMatrix t) :
    swapEquiv t (star x) = star (swapEquiv t x) := rfl

@[simp] theorem swapEquiv_e22 (t : CubicTriple F J J') :
    swapEquiv t (_root_.StructurableAlgebra.AdmissibleMatrix.e22 t) =
      _root_.StructurableAlgebra.AdmissibleMatrix.e11 (CubicTriple.symm t) := rfl

@[simp] theorem swapEquiv_ofJ' (t : CubicTriple F J J') (j' : J') :
    swapEquiv t (_root_.StructurableAlgebra.AdmissibleMatrix.ofJ' t j') =
      _root_.StructurableAlgebra.AdmissibleMatrix.ofJ (CubicTriple.symm t) j' := rfl

end AdmissibleMatrix

/-! ### 2. Polarized admissible-triple identities -/

section PolarizationHelpers

private lemma deg4_coeff1_eq_zero {F M : Type*} [CommRing F] [Invertible (2 : F)]
    [Invertible (6 : F)] [AddCommGroup M] [Module F M] (c₀ c₁ c₂ c₃ c₄ : M)
    (h : ∀ r : F, c₀ + r • c₁ + (r ^ 2) • c₂ + (r ^ 3) • c₃ + (r ^ 4) • c₄ = 0) :
    c₁ = 0 := by
  have h12 : (12 : F) • c₁ =
      (8 : F) • ((c₀ + (1 : F) • c₁ + ((1 : F) ^ 2) • c₂ + ((1 : F) ^ 3) • c₃ +
          ((1 : F) ^ 4) • c₄) -
        (c₀ + (-1 : F) • c₁ + ((-1 : F) ^ 2) • c₂ + ((-1 : F) ^ 3) • c₃ +
          ((-1 : F) ^ 4) • c₄)) -
      ((c₀ + (2 : F) • c₁ + ((2 : F) ^ 2) • c₂ + ((2 : F) ^ 3) • c₃ + ((2 : F) ^ 4) • c₄) -
        (c₀ + (-2 : F) • c₁ + ((-2 : F) ^ 2) • c₂ + ((-2 : F) ^ 3) • c₃ +
          ((-2 : F) ^ 4) • c₄)) := by module
  rw [h 1, h (-1), h 2, h (-2), sub_self, smul_zero, sub_zero] at h12
  have hinv : (⅟(2 : F) * ⅟(6 : F)) * (12 : F) = 1 := by
    calc (⅟(2 : F) * ⅟(6 : F)) * 12 = (⅟(2 : F) * 2) * (⅟(6 : F) * 6) := by ring
      _ = 1 := by rw [invOf_mul_self, invOf_mul_self, mul_one]
  simpa only [smul_smul, hinv, one_smul, smul_zero] using
    congrArg ((⅟(2 : F) * ⅟(6 : F)) • ·) h12

private lemma eq_zero_of_four_smul {F M : Type*} [CommRing F] [Invertible (2 : F)]
    [AddCommGroup M] [Module F M] {m : M} (h : (4 : F) • m = 0) : m = 0 := by
  have hinv : (⅟(2 : F) * ⅟(2 : F)) * (4 : F) = 1 := by
    calc (⅟(2 : F) * ⅟(2 : F)) * 4 = (⅟(2 : F) * 2) * (⅟(2 : F) * 2) := by ring
      _ = 1 := by rw [invOf_mul_self, mul_one]
  simpa only [smul_smul, hinv, one_smul, smul_zero] using
    congrArg ((⅟(2 : F) * ⅟(2 : F)) • ·) h

private lemma eq_zero_of_six_smul {F M : Type*} [CommRing F] [Invertible (6 : F)]
    [AddCommGroup M] [Module F M] {m : M} (h : (6 : F) • m = 0) : m = 0 := by
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using congrArg (⅟(6 : F) • ·) h

end PolarizationHelpers

namespace IsAdmissibleTriple

variable {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
  [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
  {t : CubicTriple F J J'}

/-- Denominator-free cubic adjoint identity
$3 (a \times a) \times' (a \times a) = 4 N(a, a, a) a$. -/
theorem three_smul_crossJ'_crossJ_self (ht : IsAdmissibleTriple t) (a : J) :
    (3 : F) • t.crossJ' (t.crossJ a a) (t.crossJ a a) = (4 * t.norm a a a) • a := by
  have hadj := congrArg ((24 : F) • ·) (ht.adjoint_J a)
  simp only [CubicTriple.sharpJ_def, CubicTriple.sharpJ'_def, map_smul, LinearMap.smul_apply,
    smul_smul] at hadj
  have hL : (24 : F) * (⅟(2 : F) * (⅟(2 : F) * ⅟(2 : F))) = 3 := by
    calc (24 : F) * (⅟(2 : F) * (⅟(2 : F) * ⅟(2 : F)))
        = 3 * ((2 * ⅟(2 : F)) * ((2 * ⅟(2 : F)) * (2 * ⅟(2 : F)))) := by ring
      _ = 3 := by rw [mul_invOf_self, mul_one, mul_one, mul_one]
  have hR : (24 : F) * (⅟(6 : F) * t.norm a a a) = 4 * t.norm a a a := by
    calc (24 : F) * (⅟(6 : F) * t.norm a a a) = 4 * (6 * ⅟(6 : F)) * t.norm a a a := by ring
      _ = 4 * t.norm a a a := by rw [mul_invOf_self, mul_one]
  rwa [hL, hR] at hadj

omit [Invertible (2 : F)] [Invertible (6 : F)] in
private lemma crossJ_add_smul_self (t : CubicTriple F J J') (j l : J) (r : F) :
    t.crossJ (j + r • l) (j + r • l) =
      t.crossJ j j + (2 * r) • t.crossJ j l + (r ^ 2) • t.crossJ l l := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, t.crossJ_comm l j]
  module

private lemma norm_add_smul_self (ht : IsAdmissibleTriple t) (j l : J) (r : F) :
    t.norm (j + r • l) (j + r • l) (j + r • l) =
      t.norm j j j + (3 * r) * t.norm j j l + (3 * r ^ 2) * t.norm j l l +
        (r ^ 3) * t.norm l l l := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ht.norm_symm_12 l j, ht.norm_symm_23 j l j, ht.norm_symm_23 l l j]
  ring

private lemma crossJ'_crossJ_three_one (ht : IsAdmissibleTriple t) (j l : J) :
    (3 : F) • t.crossJ' (t.crossJ j j) (t.crossJ j l) =
      (3 * t.norm j j l) • j + t.norm j j j • l := by
  apply sub_eq_zero.mp
  apply eq_zero_of_four_smul (F := F)
  let c₀ : J := (3 : F) • t.crossJ' (t.crossJ j j) (t.crossJ j j) - (4 * t.norm j j j) • j
  let c₁ : J := (4 : F) • ((3 : F) • t.crossJ' (t.crossJ j j) (t.crossJ j l) -
      ((3 * t.norm j j l) • j + t.norm j j j • l))
  let c₂ : J := (6 : F) • t.crossJ' (t.crossJ j j) (t.crossJ l l) +
      (12 : F) • t.crossJ' (t.crossJ j l) (t.crossJ j l) -
      (12 * t.norm j l l) • j - (12 * t.norm j j l) • l
  let c₃ : J := (12 : F) • t.crossJ' (t.crossJ j l) (t.crossJ l l) -
      (4 * t.norm l l l) • j - (12 * t.norm j l l) • l
  let c₄ : J := (3 : F) • t.crossJ' (t.crossJ l l) (t.crossJ l l) - (4 * t.norm l l l) • l
  refine deg4_coeff1_eq_zero (F := F) c₀ c₁ c₂ c₃ c₄ fun r ↦ ?_
  have hr := sub_eq_zero.mpr (three_smul_crossJ'_crossJ_self ht (j + r • l))
  rw [← hr, crossJ_add_smul_self, norm_add_smul_self ht]
  simp only [c₀, c₁, c₂, c₃, c₄, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    t.crossJ'_comm (t.crossJ l l) (t.crossJ j j), t.crossJ'_comm (t.crossJ j l) (t.crossJ j j),
    t.crossJ'_comm (t.crossJ l l) (t.crossJ j l)]
  module

/-- **Polarized 4-linear cross-product identity** for an admissible cubic triple:
$(j_1 \times j_2) \times' (j_3 \times j_4) + (j_1 \times j_3) \times' (j_2 \times j_4) +
(j_1 \times j_4) \times' (j_2 \times j_3) = N(j_2, j_3, j_4) j_1 + N(j_1, j_3, j_4) j_2 +
N(j_1, j_2, j_4) j_3 + N(j_1, j_2, j_3) j_4$. -/
theorem crossJ'_crossJ_four (ht : IsAdmissibleTriple t) (j₁ j₂ j₃ j₄ : J) :
    t.crossJ' (t.crossJ j₁ j₂) (t.crossJ j₃ j₄) +
      t.crossJ' (t.crossJ j₁ j₃) (t.crossJ j₂ j₄) +
      t.crossJ' (t.crossJ j₁ j₄) (t.crossJ j₂ j₃) =
      t.norm j₂ j₃ j₄ • j₁ + t.norm j₁ j₃ j₄ • j₂ +
        t.norm j₁ j₂ j₄ • j₃ + t.norm j₁ j₂ j₃ • j₄ := by
  apply sub_eq_zero.mp
  apply eq_zero_of_six_smul (F := F)
  let P : J → J := fun j ↦ (3 : F) • t.crossJ' (t.crossJ j j) (t.crossJ j j₄) -
      ((3 * t.norm j j j₄) • j + t.norm j j j • j₄)
  have hP : ∀ j, P j = 0 := fun j ↦ sub_eq_zero.mpr (crossJ'_crossJ_three_one ht j j₄)
  have h0 : P (j₁ + j₂ + j₃) - P (j₁ + j₂) - P (j₁ + j₃) - P (j₂ + j₃) +
      P j₁ + P j₂ + P j₃ = 0 := by simp only [hP, sub_zero, add_zero]
  convert h0 using 1
  simp only [P, map_add, LinearMap.add_apply,
    t.crossJ_comm j₂ j₁, t.crossJ_comm j₃ j₁, t.crossJ_comm j₃ j₂,
    t.crossJ'_comm (t.crossJ j₂ j₃) (t.crossJ j₁ j₄),
    ht.norm_symm_12 j₂ j₁, ht.norm_symm_12 j₃ j₁, ht.norm_symm_12 j₃ j₂,
    ht.norm_symm_23 j₁ j₂ j₁, ht.norm_symm_23 j₁ j₃ j₁, ht.norm_symm_23 j₂ j₃ j₂,
    ht.norm_symm_23 j₂ j₂ j₁, ht.norm_symm_23 j₃ j₃ j₁, ht.norm_symm_23 j₃ j₃ j₂,
    ht.norm_symm_23 j₁ j₃ j₂, ht.norm_symm_23 j₂ j₃ j₁]
  module

/-- Trace-norm identity $3 N'(a \times a, a \times a, j') = 4 N(a, a, a) T(a, j')$. -/
theorem three_mul_norm'_crossJ_self (ht : IsAdmissibleTriple t) (a : J) (j' : J') :
    3 * t.norm' (t.crossJ a a) (t.crossJ a a) j' = 4 * t.norm a a a * t.traceForm a j' := by
  have h := congrArg (fun u ↦ t.traceForm u j') (three_smul_crossJ'_crossJ_self ht a)
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, ht.traceForm_crossJ', mul_assoc] using h

private lemma three_smul_crossJ_crossJ'_crossJ_self (ht : IsAdmissibleTriple t) (j : J)
    (j' : J') :
    (3 : F) • t.crossJ (t.crossJ' (t.crossJ j j) j') j =
      (3 * t.traceForm j j') • t.crossJ j j + t.norm j j j • j' := by
  apply sub_eq_zero.mp
  apply ht.traceForm_nondeg_right
  intro l
  apply eq_zero_of_four_smul (F := F)
  let c₀ : F := 3 * t.norm' (t.crossJ j j) (t.crossJ j j) j' - 4 * t.norm j j j * t.traceForm j j'
  let c₁ : F := 4 * (3 * t.norm' (t.crossJ j j) (t.crossJ j l) j' -
      (3 * t.norm j j l * t.traceForm j j' + t.norm j j j * t.traceForm l j'))
  let c₂ : F := 6 * t.norm' (t.crossJ j j) (t.crossJ l l) j' +
      12 * t.norm' (t.crossJ j l) (t.crossJ j l) j' -
      12 * t.norm j l l * t.traceForm j j' - 12 * t.norm j j l * t.traceForm l j'
  let c₃ : F := 12 * t.norm' (t.crossJ j l) (t.crossJ l l) j' -
      4 * t.norm l l l * t.traceForm j j' - 12 * t.norm j l l * t.traceForm l j'
  let c₄ : F := 3 * t.norm' (t.crossJ l l) (t.crossJ l l) j' - 4 * t.norm l l l * t.traceForm l j'
  have hc₁ : c₁ = 0 := by
    refine deg4_coeff1_eq_zero (F := F) c₀ c₁ c₂ c₃ c₄ fun r ↦ ?_
    have hr := sub_eq_zero.mpr (three_mul_norm'_crossJ_self ht (j + r • l) j')
    rw [← hr, crossJ_add_smul_self, norm_add_smul_self ht]
    simp only [c₀, c₁, c₂, c₃, c₄, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ht.norm'_symm_12 (t.crossJ l l) (t.crossJ j j),
      ht.norm'_symm_12 (t.crossJ j l) (t.crossJ j j),
      ht.norm'_symm_12 (t.crossJ l l) (t.crossJ j l)]
    ring
  have htrace : t.traceForm l (t.crossJ (t.crossJ' (t.crossJ j j) j') j) =
      t.norm' (t.crossJ j j) (t.crossJ j l) j' := by
    rw [ht.traceForm_crossJ, ht.norm_cycle, ← ht.traceForm_crossJ, ht.traceForm_crossJ',
      ht.norm'_symm_23]
  rw [← hc₁]
  simp only [c₁, map_sub, map_add, map_smul, smul_eq_mul, htrace, ht.traceForm_crossJ]
  ring

/-- **Polarized $(3, 1)$ Springer cross-product identity** for an admissible cubic triple:
$((j_1 \times j_2) \times' j') \times j_3 + ((j_2 \times j_3) \times' j') \times j_1 +
((j_3 \times j_1) \times' j') \times j_2 = T(j_1, j') (j_2 \times j_3) +
T(j_2, j') (j_3 \times j_1) + T(j_3, j') (j_1 \times j_2) + N(j_1, j_2, j_3) j'$. -/
theorem crossJ_crossJ'_crossJ_three (ht : IsAdmissibleTriple t) (j₁ j₂ j₃ : J) (j' : J') :
    t.crossJ (t.crossJ' (t.crossJ j₁ j₂) j') j₃ +
      t.crossJ (t.crossJ' (t.crossJ j₂ j₃) j') j₁ +
      t.crossJ (t.crossJ' (t.crossJ j₃ j₁) j') j₂ =
      t.traceForm j₁ j' • t.crossJ j₂ j₃ +
        t.traceForm j₂ j' • t.crossJ j₃ j₁ +
        t.traceForm j₃ j' • t.crossJ j₁ j₂ +
        t.norm j₁ j₂ j₃ • j' := by
  apply sub_eq_zero.mp
  apply eq_zero_of_six_smul (F := F)
  let Q : J → J' := fun j ↦ (3 : F) • t.crossJ (t.crossJ' (t.crossJ j j) j') j -
      ((3 * t.traceForm j j') • t.crossJ j j + t.norm j j j • j')
  have hQ : ∀ j, Q j = 0 := fun j ↦
    sub_eq_zero.mpr (three_smul_crossJ_crossJ'_crossJ_self ht j j')
  have h0 : Q (j₁ + j₂ + j₃) - Q (j₁ + j₂) - Q (j₁ + j₃) - Q (j₂ + j₃) +
      Q j₁ + Q j₂ + Q j₃ = 0 := by simp only [hQ, sub_zero, add_zero]
  convert h0 using 1
  simp only [Q, map_add, LinearMap.add_apply,
    t.crossJ_comm j₂ j₁, t.crossJ_comm j₃ j₁, t.crossJ_comm j₃ j₂,
    ht.norm_symm_12 j₂ j₁, ht.norm_symm_12 j₃ j₁, ht.norm_symm_12 j₃ j₂,
    ht.norm_symm_23 j₁ j₂ j₁, ht.norm_symm_23 j₁ j₃ j₁, ht.norm_symm_23 j₂ j₃ j₂,
    ht.norm_symm_23 j₂ j₂ j₁, ht.norm_symm_23 j₃ j₃ j₁, ht.norm_symm_23 j₃ j₃ j₂,
    ht.norm_symm_23 j₁ j₃ j₂, ht.norm_symm_23 j₂ j₃ j₁]
  module

end IsAdmissibleTriple

/-! ### 3. Structurability of `AdmissibleMatrix t` for admissible triples -/

section AdmissibleStructurable

private lemma lie_leftOp_tripleOp_add {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {z₁ z₂ : A}
    (h₁ : ∀ x y : A, ⁅leftOp R z₁, tripleOp R x y⁆ =
      tripleOp R (leftOp R z₁ x) y - tripleOp R x (leftOp R (star z₁) y))
    (h₂ : ∀ x y : A, ⁅leftOp R z₂, tripleOp R x y⁆ =
      tripleOp R (leftOp R z₂ x) y - tripleOp R x (leftOp R (star z₂) y)) (x y : A) :
    ⁅leftOp R (z₁ + z₂), tripleOp R x y⁆ =
      tripleOp R (leftOp R (z₁ + z₂) x) y - tripleOp R x (leftOp R (star (z₁ + z₂)) y) := by
  have hlie : ⁅leftOp R z₁ + leftOp R z₂, tripleOp R x y⁆ =
      ⁅leftOp R z₁, tripleOp R x y⁆ + ⁅leftOp R z₂, tripleOp R x y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]; abel
  rw [leftOp_add, star_add, leftOp_add, LinearMap.add_apply, LinearMap.add_apply,
    tripleOp_add_left, tripleOp_add_right, hlie, h₁ x y, h₂ x y]
  abel

private lemma lie_leftOp_tripleOp_smul {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A] (c : R) {z : A}
    (hz : ∀ x y : A, ⁅leftOp R z, tripleOp R x y⁆ =
      tripleOp R (leftOp R z x) y - tripleOp R x (leftOp R (star z) y)) (x y : A) :
    ⁅leftOp R (c • z), tripleOp R x y⁆ =
      tripleOp R (leftOp R (c • z) x) y - tripleOp R x (leftOp R (star (c • z)) y) := by
  have hlie : ⁅c • leftOp R z, tripleOp R x y⁆ = c • ⁅leftOp R z, tripleOp R x y⁆ := by
    ext w
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, LinearMap.smul_apply,
      map_smul, smul_sub]
  rw [leftOp_smul, IsLinearStar.star_smul, leftOp_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    tripleOp_smul_left, tripleOp_smul_right, hlie, hz x y, smul_sub]

private lemma lie_leftOp_tripleOp_e11 {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] (t : CubicTriple F J J') (x y : AdmissibleMatrix t) :
    ⁅leftOp F (AdmissibleMatrix.e11 t), tripleOp F x y⁆ =
      tripleOp F (leftOp F (AdmissibleMatrix.e11 t) x) y -
        tripleOp F x (leftOp F (star (AdmissibleMatrix.e11 t)) y) := by
  ext w
  · simp [Ring.lie_def, _root_.mul_apply_eq_comp]; ring
  · simp [Ring.lie_def, _root_.mul_apply_eq_comp]; module
  · simp [Ring.lie_def, _root_.mul_apply_eq_comp]; module
  · simp [Ring.lie_def, _root_.mul_apply_eq_comp]; ring

private lemma lie_leftOp_tripleOp_ofJ {F J J' : Type*} [CommRing F] [AddCommGroup J] [Module F J]
    [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
    {t : CubicTriple F J J'} (ht : IsAdmissibleTriple t) (m : J) (x y : AdmissibleMatrix t) :
    ⁅leftOp F (AdmissibleMatrix.ofJ t m), tripleOp F x y⁆ =
      tripleOp F (leftOp F (AdmissibleMatrix.ofJ t m) x) y -
        tripleOp F x (leftOp F (star (AdmissibleMatrix.ofJ t m)) y) := by
  ext w
  · simp [Ring.lie_def, _root_.mul_apply_eq_comp, ht.traceForm_crossJ, ht.traceForm_crossJ']
    have hn1 : ∀ u v : J, ∀ p' q' : J',
        t.norm (t.crossJ' p' q') u v = t.norm' p' q' (t.crossJ u v) := fun u v p' q' ↦ by
      rw [ht.norm_cycle, ← ht.traceForm_crossJ, ht.traceForm_crossJ']
    have hn3 : ∀ u v : J, ∀ p' q' : J',
        t.norm u v (t.crossJ' p' q') = t.norm' p' q' (t.crossJ u v) := fun u v p' q' ↦ by
      rw [← ht.traceForm_crossJ, ht.traceForm_crossJ']
    simp only [hn1, hn3,
      t.crossJ_comm x.j m, t.crossJ_comm y.j m, t.crossJ_comm w.j m,
      ht.norm_symm_12 x.j m, ht.norm_symm_12 y.j m,
      ht.norm_symm_12 y.j x.j, ht.norm_symm_12 w.j x.j, ht.norm_symm_12 w.j y.j,
      ht.norm_symm_23 _ y.j m, ht.norm_symm_23 _ w.j m,
      ht.norm_symm_23 _ y.j x.j, ht.norm_symm_23 _ w.j x.j, ht.norm_symm_23 _ w.j y.j,
      ht.norm'_symm_12 (t.crossJ m _) x.j', ht.norm'_symm_12 (t.crossJ m _) y.j',
      ht.norm'_symm_23 _ (t.crossJ m _) x.j', ht.norm'_symm_23 _ (t.crossJ m _) y.j',
      ht.norm'_symm_23 _ (t.crossJ m _) w.j',
      ht.norm'_symm_12 y.j' x.j', ht.norm'_symm_12 w.j' x.j', ht.norm'_symm_12 w.j' y.j']
    ring
  · have h4 := sub_eq_zero.mpr (IsAdmissibleTriple.crossJ'_crossJ_four ht m x.j y.j w.j)
    rw [← sub_eq_zero]
    convert neg_eq_zero.mpr h4 using 1
    simp [Ring.lie_def, _root_.mul_apply_eq_comp, ht.traceForm_crossJ]
    simp only [t.crossJ_comm x.j m, t.crossJ_comm y.j m, t.crossJ_comm w.j m,
      t.crossJ_comm w.j x.j, t.crossJ_comm w.j y.j,
      t.crossJ'_comm (t.crossJ x.j w.j) (t.crossJ m y.j),
      t.crossJ'_comm (t.crossJ y.j w.j) (t.crossJ m x.j),
      t.crossJ'_comm (t.crossJ x.j y.j) (t.crossJ m w.j),
      t.crossJ'_comm (t.crossJ m _) x.j', t.crossJ'_comm (t.crossJ m _) y.j',
      t.crossJ'_comm (t.crossJ m _) w.j',
      ht.norm_symm_12 x.j m, ht.norm_symm_12 y.j m,
      ht.norm_symm_12 y.j x.j, ht.norm_symm_12 w.j x.j, ht.norm_symm_12 w.j y.j,
      ht.norm_symm_23 _ y.j x.j, ht.norm_symm_23 _ w.j x.j, ht.norm_symm_23 _ w.j y.j]
    module
  · have hs1 := sub_eq_zero.mpr (IsAdmissibleTriple.crossJ_crossJ'_crossJ_three ht m x.j y.j w.j')
    have hs2 := sub_eq_zero.mpr (IsAdmissibleTriple.crossJ_crossJ'_crossJ_three ht m w.j y.j x.j')
    have hs3 := sub_eq_zero.mpr (IsAdmissibleTriple.crossJ_crossJ'_crossJ_three ht m w.j x.j y.j')
    have hsum : (t.crossJ (t.crossJ' (t.crossJ m x.j) w.j') y.j +
          t.crossJ (t.crossJ' (t.crossJ x.j y.j) w.j') m +
          t.crossJ (t.crossJ' (t.crossJ y.j m) w.j') x.j -
          (t.traceForm m w.j' • t.crossJ x.j y.j + t.traceForm x.j w.j' • t.crossJ y.j m +
            t.traceForm y.j w.j' • t.crossJ m x.j + t.norm m x.j y.j • w.j')) +
        (t.crossJ (t.crossJ' (t.crossJ m w.j) x.j') y.j +
          t.crossJ (t.crossJ' (t.crossJ w.j y.j) x.j') m +
          t.crossJ (t.crossJ' (t.crossJ y.j m) x.j') w.j -
          (t.traceForm m x.j' • t.crossJ w.j y.j + t.traceForm w.j x.j' • t.crossJ y.j m +
            t.traceForm y.j x.j' • t.crossJ m w.j + t.norm m w.j y.j • x.j')) -
        (t.crossJ (t.crossJ' (t.crossJ m w.j) y.j') x.j +
          t.crossJ (t.crossJ' (t.crossJ w.j x.j) y.j') m +
          t.crossJ (t.crossJ' (t.crossJ x.j m) y.j') w.j -
          (t.traceForm m y.j' • t.crossJ w.j x.j + t.traceForm w.j y.j' • t.crossJ x.j m +
            t.traceForm x.j y.j' • t.crossJ m w.j + t.norm m w.j x.j • y.j')) = 0 := by
      rw [hs1, hs2, hs3, add_zero, sub_zero]
    rw [← sub_eq_zero]
    convert hsum using 1
    simp [Ring.lie_def, _root_.mul_apply_eq_comp, ht.traceForm_crossJ]
    simp only [t.crossJ_comm x.j m, t.crossJ_comm y.j m, t.crossJ_comm w.j m,
      t.crossJ_comm y.j x.j, t.crossJ_comm w.j x.j, t.crossJ_comm w.j y.j,
      t.crossJ'_comm x.j' (t.crossJ _ _), t.crossJ'_comm w.j' (t.crossJ _ _),
      t.crossJ'_comm y.j' x.j', t.crossJ'_comm w.j' x.j', t.crossJ'_comm w.j' y.j',
      t.crossJ_comm m (t.crossJ' _ _),
      ht.norm_symm_23 _ w.j x.j, ht.norm_symm_23 _ w.j y.j]
    module
  · simp [Ring.lie_def, _root_.mul_apply_eq_comp, ht.traceForm_crossJ]
    simp only [ht.norm_symm_12 x.j m, ht.norm_symm_12 y.j m, ht.norm_symm_12 w.j m,
      ht.norm_symm_12 w.j x.j, ht.norm_symm_12 w.j y.j,
      ht.norm_symm_23 _ y.j m, ht.norm_symm_23 _ w.j m,
      ht.norm_symm_23 _ y.j x.j, ht.norm_symm_23 _ w.j x.j, ht.norm_symm_23 _ w.j y.j]
    ring

private lemma lie_leftOp_tripleOp_of_swapEquiv {F J J' : Type*} [CommRing F] [AddCommGroup J]
    [Module F J] [AddCommGroup J'] [Module F J'] {t : CubicTriple F J J'} {z : AdmissibleMatrix t}
    (hz : ∀ x' y' : AdmissibleMatrix (CubicTriple.symm t),
      ⁅leftOp F (AdmissibleMatrix.swapEquiv t z), tripleOp F x' y'⁆ =
        tripleOp F (leftOp F (AdmissibleMatrix.swapEquiv t z) x') y' -
          tripleOp F x' (leftOp F (star (AdmissibleMatrix.swapEquiv t z)) y'))
    (x y : AdmissibleMatrix t) :
    ⁅leftOp F z, tripleOp F x y⁆ =
      tripleOp F (leftOp F z x) y - tripleOp F x (leftOp F (star z) y) := by
  let e := AdmissibleMatrix.swapEquiv t
  have hm := AdmissibleMatrix.swapEquiv_mul t
  have hs := AdmissibleMatrix.swapEquiv_star t
  apply LinearMap.ext; intro w
  apply e.injective
  have hB := DFunLike.congr_fun (hz (e x) (e y)) (e w)
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp] at hB ⊢
  rw [map_sub, leftOp_map_of_linearEquiv e hm hs, tripleOp_map_of_linearEquiv e hm hs,
    tripleOp_map_of_linearEquiv e hm hs, leftOp_map_of_linearEquiv e hm hs, hB,
    map_sub, tripleOp_map_of_linearEquiv e hm hs, tripleOp_map_of_linearEquiv e hm hs,
    leftOp_map_of_linearEquiv e hm hs, leftOp_map_of_linearEquiv e hm hs, hs]

/-- **Structurability of matrix algebras of admissible cubic triples** (Allison): over any
commutative ring `F` in which `2` and `6` are invertible, `AdmissibleMatrix t` is structurable
whenever `IsAdmissibleTriple t` holds. -/
theorem IsAdmissibleTriple.isStructurable {F J J' : Type*} [CommRing F] [AddCommGroup J]
    [Module F J] [AddCommGroup J'] [Module F J'] [Invertible (2 : F)] [Invertible (6 : F)]
    {t : CubicTriple F J J'} (ht : IsAdmissibleTriple t) :
    IsStructurable F (AdmissibleMatrix t) where
  lie_leftOp_tripleOp x y z := by
    have he22 : ∀ u v : AdmissibleMatrix t,
        ⁅leftOp F (AdmissibleMatrix.e22 t), tripleOp F u v⁆ =
          tripleOp F (leftOp F (AdmissibleMatrix.e22 t) u) v -
            tripleOp F u (leftOp F (star (AdmissibleMatrix.e22 t)) v) :=
      lie_leftOp_tripleOp_of_swapEquiv (lie_leftOp_tripleOp_e11 (CubicTriple.symm t))
    have hofJ' : ∀ m' : J', ∀ u v : AdmissibleMatrix t,
        ⁅leftOp F (AdmissibleMatrix.ofJ' t m'), tripleOp F u v⁆ =
          tripleOp F (leftOp F (AdmissibleMatrix.ofJ' t m') u) v -
            tripleOp F u (leftOp F (star (AdmissibleMatrix.ofJ' t m')) v) := fun m' ↦
      lie_leftOp_tripleOp_of_swapEquiv (lie_leftOp_tripleOp_ofJ (IsAdmissibleTriple.symm ht) m')
    rw [AdmissibleMatrix.eq_add_units t z]
    exact lie_leftOp_tripleOp_add
      (lie_leftOp_tripleOp_add
        (lie_leftOp_tripleOp_add
          (lie_leftOp_tripleOp_smul z.a (lie_leftOp_tripleOp_e11 t))
          (lie_leftOp_tripleOp_ofJ ht z.j))
        (hofJ' z.j'))
      (lie_leftOp_tripleOp_smul z.b he22) x y

end AdmissibleStructurable

/-! ### 4. Star-simplicity over fields and hypothesis-sharpness counterexample -/

/-- **Simplicity of matrix algebras of admissible cubic triples**: over any field `K` in which `2`
and `6` are invertible, `AdmissibleMatrix t` is star-simple whenever `IsAdmissibleTriple t`
holds. -/
theorem IsAdmissibleTriple.isSimple {K J J' : Type*} [Field K] [AddCommGroup J] [Module K J]
    [AddCommGroup J'] [Module K J'] [Invertible (2 : K)] [Invertible (6 : K)]
    {t : CubicTriple K J J'} (ht : IsAdmissibleTriple t) :
    IsSimple K (AdmissibleMatrix t) := by
  refine ⟨hasNonZeroMul_of_nontrivial (AdmissibleMatrix t), fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have he11_of_smul : ∀ c : K, c ≠ 0 → c • AdmissibleMatrix.e11 t ∈ I →
        AdmissibleMatrix.e11 t ∈ I := fun c hc hmem ↦ by
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using I.smul_mem c⁻¹ hmem
    have he11_of_a : ∀ y ∈ I, y.a ≠ 0 → AdmissibleMatrix.e11 t ∈ I := fun y hyI hya ↦ by
      have hprod : (AdmissibleMatrix.e11 t * y) * AdmissibleMatrix.e11 t =
          y.a • AdmissibleMatrix.e11 t := by ext <;> simp
      exact he11_of_smul y.a hya (hprod ▸ hI.2.1 _ (hI.1 _ y hyI) (AdmissibleMatrix.e11 t))
    have he11 : AdmissibleMatrix.e11 t ∈ I := by
      by_cases hxa : x.a = 0
      · by_cases hxb : x.b = 0
        · by_cases hxj : x.j = 0
          · have hxj' : x.j' ≠ 0 := fun hxj' ↦ hx0 (by ext <;> simp [hxa, hxb, hxj, hxj'])
            have hex : ∃ k : J, t.traceForm k x.j' ≠ 0 := by
              by_contra! hall
              exact hxj' (ht.traceForm_nondeg_right x.j' hall)
            obtain ⟨k, hk⟩ := hex
            have hprod : AdmissibleMatrix.ofJ t k * (x * AdmissibleMatrix.e11 t) =
                t.traceForm k x.j' • AdmissibleMatrix.e11 t := by
              ext <;> simp [hxa]
            exact he11_of_smul _ hk (hprod ▸ hI.1 _ _ (hI.2.1 x hxI _))
          · have hex : ∃ k' : J', t.traceForm x.j k' ≠ 0 := by
              by_contra! hall
              exact hxj (ht.traceForm_nondeg_left x.j hall)
            obtain ⟨k', hk'⟩ := hex
            have hprod : (AdmissibleMatrix.e11 t * x) * AdmissibleMatrix.ofJ' t k' =
                t.traceForm x.j k' • AdmissibleMatrix.e11 t := by
              ext <;> simp [hxa]
            exact he11_of_smul _ hk' (hprod ▸ hI.2.1 _ (hI.1 _ x hxI) _)
        · exact he11_of_a (star x) (hI.2.2 x hxI) hxb
      · exact he11_of_a x hxI hxa
    have he22 : AdmissibleMatrix.e22 t ∈ I := AdmissibleMatrix.star_e11 t ▸ hI.2.2 _ he11
    have hone : (1 : AdmissibleMatrix t) ∈ I :=
      AdmissibleMatrix.e11_add_e22 t ▸ I.add_mem he11 he22
    rw [eq_top_iff]
    intro y _
    simpa only [mul_one] using hI.1 y 1 hone

/-- Over any field `K` in universe `u` with `2` and `6` invertible, every admissible triple `t` on
`K`-modules `(J, J')` in universe `u` defines an algebra in Smirnov's simple list
`IsSmirnovSimple K (AdmissibleMatrix t)`. -/
theorem IsAdmissibleTriple.isSmirnovSimple.{u} {K J J' : Type u} [Field K] [AddCommGroup J]
    [Module K J] [AddCommGroup J'] [Module K J'] [Invertible (2 : K)] [Invertible (6 : K)]
    {t : CubicTriple K J J'} (ht : IsAdmissibleTriple t) :
    IsSmirnovSimple K (AdmissibleMatrix t) := by
  refine ⟨inferInstance, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨inferInstance, J, J', inferInstance, inferInstance, inferInstance, inferInstance, t,
      LinearEquiv.refl K _, ?_, isMulStarEquiv_refl K _⟩⟩
  convert ht
  calc (3 * ⅟(6 : K)) = (3 * ⅟(6 : K)) * (2 * ⅟(2 : K)) := by rw [mul_invOf_self, mul_one]
    _ = (6 * ⅟(6 : K)) * ⅟(2 : K) := by ring
    _ = ⅟(2 : K) := by rw [mul_invOf_self, one_mul]

/-- Over any field `K` with `2` and `6` invertible, Zorn's 4-dimensional matrix structurable
algebra `AdmissibleMatrix (zornTriple K)` is star-simple. -/
theorem isSimple_zornTriple (K : Type*) [Field K] [Invertible (2 : K)] [Invertible (6 : K)] :
    IsSimple K (AdmissibleMatrix (zornTriple K)) :=
  IsAdmissibleTriple.isSimple (isAdmissibleTriple_zornTriple K)

/-- **Hypothesis-sharpness counterexample**: over any nontrivial commutative ring `R`, the unscaled
cubic triple `unitCubicTriple R` (which satisfies nondegeneracy of `traceForm`, trace-cross duality,
full $S_3$-symmetry, and nontriviality of `norm`/`norm'`, failing only the cubic adjoint identity)
does NOT yield a structurable matrix algebra. -/
theorem not_isStructurable_unitCubicTriple (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsStructurable R (AdmissibleMatrix (unitCubicTriple R)) := by
  intro hstr
  let t := unitCubicTriple R
  let u : AdmissibleMatrix t := AdmissibleMatrix.ofJ t 1
  have h := congrArg AdmissibleMatrix.j
    (DFunLike.congr_fun (hstr.lie_leftOp_tripleOp u u u) u)
  simp [u, t, Ring.lie_def, _root_.mul_apply_eq_comp] at h

/-- Componentwise `R`-linearity of `star` on a binary product `A × B`. -/
instance instIsLinearStarProd {R A B : Type*} [SMul R A] [Star A] [IsLinearStar R A]
    [SMul R B] [Star B] [IsLinearStar R B] : IsLinearStar R (A × B) :=
  ⟨fun r x ↦ Prod.ext (IsLinearStar.star_smul r x.1) (IsLinearStar.star_smul r x.2)⟩

/-- Binary direct product `A × B` of two structurable `R`-algebras is structurable over `R`. -/
instance instIsStructurableProd {R A B : Type*} [CommRing R]
    [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [IsStructurable R A]
    [NonAssocRing B] [StarRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    [IsStructurable R B] : IsStructurable R (A × B) where
  lie_leftOp_tripleOp x y z := by
    apply LinearMap.ext; intro w
    have h₁ := DFunLike.congr_fun (IsStructurable.lie_leftOp_tripleOp (R := R) x.1 y.1 z.1) w.1
    have h₂ := DFunLike.congr_fun (IsStructurable.lie_leftOp_tripleOp (R := R) x.2 y.2 z.2) w.2
    simp only [Ring.lie_def, _root_.mul_apply_eq_comp, LinearMap.sub_apply, leftOp_apply,
      tripleOp_apply] at h₁ h₂ ⊢
    exact Prod.ext h₁ h₂

end PaperLib.StructurableAlgebra
