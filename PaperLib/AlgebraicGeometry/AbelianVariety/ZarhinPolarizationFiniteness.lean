/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.SumFourSquares
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.DualTorus
public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyCategory
public import PaperLib.AlgebraicGeometry.HodgeStructure.Zarhin
public import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.Shafarevich

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zarhin's Principal Polarization Trick and Zarhin–Faltings Polarization / Isogeny Finiteness

Develops Zarhin's trick and Zarhin–Faltings finiteness for polarized abelian varieties under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Quaternion Four-Square & Zarhin Block Matrices** (`zarhinQuatMatrix`,
   `exists_zarhinQuatMatrix_of_pos`, `zarhinBlockMatrix`, `not_exists_three_squares_eq_seven`).
2. **Scheme-Theoretic Zarhin Block Isomorphism** (`zarhinAbelianBlockIso`,
   `zarhin_exists_powFour_iso`, `braiding_not_zarhinBlock_of_ne_one`).
3. **Analytic Zarhin Principal Polarization Trick** (`zarhin_principal_polarization_trick`,
   `isPrincipalPolarization_zarhinHermitianForm`).
4. **Rosati Endomorphisms, Bounded Polarizations, Isogenies, and Zarhin–Faltings Finiteness**
   (`finite_rosati_bounded_endomorphisms`, `finite_bounded_hermitianPolarizations`,
   `finite_submodules_bounded_index`, `zarhin_faltings_polarization_finiteness`).

## References
* Yu. G. Zarhin, *A remark on endomorphisms of abelian varieties over function fields*, Math. USSR
  Izv. **8** (1974), 477–480.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. **73**
  (1983), 349–366, §§2–3.
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press, 1970, Ch. IV (§21).
* Ch. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Ch. 5 (§5.2).
-/

public noncomputable section

open CategoryTheory Set
open scoped BigOperators Matrix ComplexOrder
universe u
namespace PaperLib.AlgebraicGeometry.AbelianVariety
/-! ### 1. Hamilton quaternion four-square matrices and algebraic Zarhin block identities -/
section ZarhinQuaternionMatrices
/-- The `4 × 4` integer left-multiplication matrix of the Hamilton quaternion `a + b i + c j + d k`
satisfying `Mᵀ * M = M * Mᵀ = (a^2 + b^2 + c^2 + d^2) • 1`. -/
def zarhinQuatMatrix (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

theorem zarhinQuatMatrix_def (a b c d : ℤ) :
    zarhinQuatMatrix a b c d = !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a] := by rfl

@[simp] theorem zarhinQuatMatrix_transpose_mul (a b c d : ℤ) :
    (zarhinQuatMatrix a b c d)ᵀ * zarhinQuatMatrix a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zarhinQuatMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

@[simp] theorem zarhinQuatMatrix_mul_transpose (a b c d : ℤ) :
    zarhinQuatMatrix a b c d * (zarhinQuatMatrix a b c d)ᵀ =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zarhinQuatMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Determinant of the Hamilton quaternion matrix: `det M = (a^2 + b^2 + c^2 + d^2)^2`. -/
@[simp] theorem zarhinQuatMatrix_det (a b c d : ℤ) :
    (zarhinQuatMatrix a b c d).det = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [zarhinQuatMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [Fin.lt_def]; ring

/-- **Lagrange four-square matrix realization**: for every integer `m ≥ 1`, there exists an integer
`4 × 4` matrix `M` with `Mᵀ * M = M * Mᵀ = (m - 1) • 1`. -/
theorem exists_zarhinQuatMatrix_of_pos {m : ℕ} (_hm : 1 ≤ m) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ,
      Mᵀ * M = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
        M * Mᵀ = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  obtain ⟨a, b, c, d, hsq⟩ := Nat.sum_four_squares (m - 1)
  have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = ((m - 1 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m - 1)
  exact ⟨zarhinQuatMatrix a b c d, by rw [zarhinQuatMatrix_transpose_mul, hcast],
    by rw [zarhinQuatMatrix_mul_transpose, hcast]⟩

/-- The `8 × 8` Zarhin block matrix `[[l I_4, M], [Mᵀ, u I_4]]`. -/
def zarhinBlockMatrix (l u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ := Matrix.fromBlocks (l • 1) M Mᵀ (u • 1)

/-- The explicit inverse block matrix `[[u I_4, -M], [-Mᵀ, l I_4]]` of `zarhinBlockMatrix l u M`. -/
def zarhinBlockInvMatrix (l u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ := Matrix.fromBlocks (u • 1) (-M) (-Mᵀ) (l • 1)

theorem zarhinBlockMatrix_def (l u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    zarhinBlockMatrix l u M = Matrix.fromBlocks (l • 1) M Mᵀ (u • 1) := by rfl

theorem zarhinBlockInvMatrix_def (l u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    zarhinBlockInvMatrix l u M = Matrix.fromBlocks (u • 1) (-M) (-Mᵀ) (l • 1) := by rfl

/-- Right inverse identity `zarhinBlockMatrix l u M * zarhinBlockInvMatrix l u M = 1`. -/
theorem zarhinBlockMatrix_mul_inv (l u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMMT : M * Mᵀ = (l * u - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hMTM : Mᵀ * M = (l * u - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    zarhinBlockMatrix l u M * zarhinBlockInvMatrix l u M = 1 := by
  rw [zarhinBlockMatrix_def, zarhinBlockInvMatrix_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]; congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.mul_neg, hMMT,
      ← sub_eq_add_neg, ← sub_smul]; ring_nf; simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_neg, neg_add_cancel]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_neg, add_neg_cancel]
  · rw [Matrix.mul_neg, hMTM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_comm u l, add_comm, ← sub_eq_add_neg, ← sub_smul]; ring_nf; simp

/-- Left inverse identity `zarhinBlockInvMatrix l u M * zarhinBlockMatrix l u M = 1`. -/
theorem zarhinBlockInvMatrix_mul (l u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMMT : M * Mᵀ = (l * u - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hMTM : Mᵀ * M = (l * u - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    zarhinBlockInvMatrix l u M * zarhinBlockMatrix l u M = 1 := by
  rw [zarhinBlockInvMatrix_def, zarhinBlockMatrix_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]; congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm u l, Matrix.neg_mul,
      hMMT, ← sub_eq_add_neg, ← sub_smul]; ring_nf; simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_neg, add_neg_cancel]
  · rw [Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      neg_add_cancel]
  · rw [Matrix.neg_mul, hMTM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      add_comm, ← sub_eq_add_neg, ← sub_smul]; ring_nf; simp

/-- When `l = 1` and `Mᵀ * M = (u - 1) • 1`, `zarhinBlockMatrix 1 u M` is unimodular (`det = 1`).
-/
theorem zarhinBlockMatrix_one_det (u : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMTM : Mᵀ * M = (u - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    (zarhinBlockMatrix 1 u M).det = 1 := by
  rw [zarhinBlockMatrix_def, one_smul, Matrix.det_fromBlocks_one₁₁, hMTM, ← sub_smul]; simp

/-- **Sharpness of exponent `4` in Zarhin's trick**: `7` is not a sum of three integer squares,
showing that `m = 8` requires four squares (`(A × A^∨)^4`) rather than three. -/
theorem not_exists_three_squares_eq_seven : ¬ ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 7 := by
  rintro ⟨a, b, c, h⟩
  have h8 : (a : ZMod 8) ^ 2 + (b : ZMod 8) ^ 2 + (c : ZMod 8) ^ 2 = 7 := by
    have := congrArg (Int.cast (R := ZMod 8)) h; simpa using this
  have hsq (x : ZMod 8) : x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by
    fin_cases x <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl)
  rcases hsq a with ha | ha | ha <;> rcases hsq b with hb | hb | hb <;>
    rcases hsq c with hc | hc | hc <;> rw [ha, hb, hc] at h8 <;> cases h8
end ZarhinQuaternionMatrices

/-! ### 2. Scheme-theoretic Zarhin block isomorphism on `AbelianVariety` -/
section SchemeZarhinBlockIso
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom
variable {K : Type u} [Field K]
private def postCompMonoidHom {X A B : AbelianVariety K} (g : A ⟶ B) : (X ⟶ A) →* (X ⟶ B) :=
  ⟨⟨fun f ↦ f ≫ g, Hom.one_comp g⟩, fun f₁ f₂ ↦ Hom.mul_comp f₁ f₂ g⟩

private def preCompMonoidHom {X Y A : AbelianVariety K} (f : X ⟶ Y) : (Y ⟶ A) →* (X ⟶ A) :=
  ⟨⟨fun g ↦ f ≫ g, Hom.comp_one f⟩, fun g₁ g₂ ↦ Hom.comp_mul f g₁ g₂⟩

private lemma finset_prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι)
    (a : G) (f : ι → ℤ) : (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

/-- Balanced fourfold product `(A × A) × (A × A)` of an abelian variety `A` over `K`. -/
@[expose] def fourProd (A : AbelianVariety K) : AbelianVariety K := (A.prod A).prod (A.prod A)

theorem fourProd_def (A : AbelianVariety K) : fourProd A = (A.prod A).prod (A.prod A) := by rfl

/-- The `i`-th projection `fourProd A ⟶ A` (`i : Fin 4`). -/
@[expose] def fourProdProj (A : AbelianVariety K) : Fin 4 → (fourProd A ⟶ A)
  | 0 => prod.fst _ _ ≫ prod.fst _ _ | 1 => prod.fst _ _ ≫ prod.snd _ _
  | 2 => prod.snd _ _ ≫ prod.fst _ _ | 3 => prod.snd _ _ ≫ prod.snd _ _

/-- Universal pairing `X ⟶ fourProd A` from four morphisms `Fin 4 → (X ⟶ A)`. -/
def fourProdLift {X A : AbelianVariety K} (f : Fin 4 → (X ⟶ A)) : X ⟶ fourProd A :=
  prod.lift (prod.lift (f 0) (f 1)) (prod.lift (f 2) (f 3))

@[simp] theorem fourProdLift_proj {X A : AbelianVariety K} (f : Fin 4 → (X ⟶ A)) (i : Fin 4) :
    fourProdLift f ≫ fourProdProj A i = f i := by
  fin_cases i <;>
    (dsimp only [fourProd, fourProdLift, fourProdProj]; rw [← Category.assoc]
     first | (rw [prod.lift_fst, prod.lift_fst]; rfl) | (rw [prod.lift_fst, prod.lift_snd]; rfl)
           | (rw [prod.lift_snd, prod.lift_fst]; rfl) | (rw [prod.lift_snd, prod.lift_snd]; rfl))

theorem fourProd_hom_ext {X A : AbelianVariety K} {f g : X ⟶ fourProd A}
    (h : ∀ i : Fin 4, f ≫ fourProdProj A i = g ≫ fourProdProj A i) : f = g := by
  dsimp only [fourProd] at f g h ⊢
  apply prod.hom_ext <;> apply prod.hom_ext <;>
    (rw [Category.assoc, Category.assoc]; first | exact h 0 | exact h 1 | exact h 2 | exact h 3)

/-- Unfolding of the iterated fourth power `pow A 4` as nested binary products. -/
theorem pow_four_eq (A : AbelianVariety K) :
    pow A 4 = ((((AbelianVariety.trivial K).prod A).prod A).prod A).prod A := by
  simp only [pow_succ, pow_zero]

/-- Canonical isomorphism `pow A 4 ≅ fourProd A`. -/
def powFourIsoFourProd (A : AbelianVariety K) : pow A 4 ≅ fourProd A :=
  eqToIso (pow_four_eq A) ≪≫
    { hom := fourProdLift fun
        | 0 => prod.fst _ _ ≫ prod.fst _ _ ≫ prod.fst _ _ ≫ prod.snd _ _
        | 1 => prod.fst _ _ ≫ prod.fst _ _ ≫ prod.snd _ _
        | 2 => prod.fst _ _ ≫ prod.snd _ _ | 3 => prod.snd _ _
      inv := prod.lift (prod.lift (prod.lift
        (prod.lift (1 : fourProd A ⟶ AbelianVariety.trivial K) (fourProdProj A 0))
        (fourProdProj A 1)) (fourProdProj A 2)) (fourProdProj A 3)
      hom_inv_id := by
        apply prod.hom_ext; swap; · simp
        apply prod.hom_ext; swap; · simp
        apply prod.hom_ext; swap; · simp [Category.assoc]
        apply prod.hom_ext; swap; · simp [Category.assoc]
        exact Hom.toOverHom_injective ((isTerminalTrivialToOver K).hom_ext _ _)
      inv_hom_id := fourProd_hom_ext fun i ↦ by
        rw [Category.assoc, fourProdLift_proj, Category.id_comp]
        fin_cases i
        · rw [← Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_fst,
            ← Category.assoc, prod.lift_fst, prod.lift_snd]; rfl
        · rw [← Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_fst, prod.lift_snd]; rfl
        · rw [← Category.assoc, prod.lift_fst, prod.lift_snd]; rfl
        · exact prod.lift_snd _ _ }

/-- Explicit forward morphism of `powFourIsoFourProd`. -/
theorem powFourIsoFourProd_hom (A : AbelianVariety K) :
    (powFourIsoFourProd A).hom = eqToHom (pow_four_eq A) ≫ fourProdLift fun
      | 0 => prod.fst _ _ ≫ prod.fst _ _ ≫ prod.fst _ _ ≫ prod.snd _ _
      | 1 => prod.fst _ _ ≫ prod.fst _ _ ≫ prod.snd _ _
      | 2 => prod.fst _ _ ≫ prod.snd _ _ | 3 => prod.snd _ _ := by rfl

/-- Explicit inverse morphism of `powFourIsoFourProd`. -/
theorem powFourIsoFourProd_inv (A : AbelianVariety K) :
    (powFourIsoFourProd A).inv = prod.lift (prod.lift (prod.lift
      (prod.lift (1 : fourProd A ⟶ AbelianVariety.trivial K) (fourProdProj A 0))
      (fourProdProj A 1)) (fourProdProj A 2)) (fourProdProj A 3) ≫
      eqToHom (pow_four_eq A).symm := by rfl

/-- Componentwise fourfold map `fourProd A ⟶ fourProd B` induced by `f : A ⟶ B`. -/
def fourProdMap {A B : AbelianVariety K} (f : A ⟶ B) : fourProd A ⟶ fourProd B :=
  fourProdLift fun i ↦ fourProdProj A i ≫ f

@[simp] theorem fourProdMap_proj {A B : AbelianVariety K} (f : A ⟶ B) (i : Fin 4) :
    fourProdMap f ≫ fourProdProj B i = fourProdProj A i ≫ f := fourProdLift_proj _ i

theorem fourProdMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    fourProdMap f ≫ fourProdMap g = fourProdMap (f ≫ g) := fourProd_hom_ext fun i ↦ by
  rw [Category.assoc, fourProdMap_proj, fourProdMap_proj, ← Category.assoc, fourProdMap_proj,
    Category.assoc]

/-- Action of a `4 × 4` integer matrix `M` on `fourProd A`: `(M · x)_i = ∏_j x_j ^ (M i j)`. -/
def fourProdMatrixHom (A : AbelianVariety K) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    fourProd A ⟶ fourProd A := fourProdLift fun i ↦ ∏ j : Fin 4, (fourProdProj A j) ^ (M i j)

@[simp] theorem fourProdMatrixHom_proj (A : AbelianVariety K) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (i : Fin 4) : fourProdMatrixHom A M ≫ fourProdProj A i =
      ∏ j : Fin 4, (fourProdProj A j) ^ (M i j) := fourProdLift_proj _ i

private lemma fourProdMatrixHom_zero (A : AbelianVariety K) : fourProdMatrixHom A 0 = 1 :=
  fourProd_hom_ext fun i ↦ by simp [fourProdMatrixHom_proj, Hom.one_comp]

@[simp] theorem fourProdMatrixHom_one (A : AbelianVariety K) :
    fourProdMatrixHom A 1 = 𝟙 (fourProd A) := fourProd_hom_ext fun i ↦ by
  rw [fourProdMatrixHom_proj, Category.id_comp, Finset.prod_eq_single i (fun j _ hji ↦ by
    simp [Matrix.one_apply_ne (Ne.symm hji)]) (by simp)]; simp

theorem fourProdMatrixHom_smul_one (A : AbelianVariety K) (n : ℤ) :
    fourProdMatrixHom A (n • 1) = mulBy (fourProd A) n := fourProd_hom_ext fun i ↦ by
  rw [fourProdMatrixHom_proj, mulBy_eq_zpow, Hom.zpow_comp, Category.id_comp,
    Finset.prod_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)]) (by simp)]
  simp

theorem fourProdMatrixHom_add (A : AbelianVariety K) (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℤ) :
    fourProdMatrixHom A (M₁ + M₂) = fourProdMatrixHom A M₁ * fourProdMatrixHom A M₂ :=
  fourProd_hom_ext fun i ↦ by
    rw [fourProdMatrixHom_proj, Hom.mul_comp, fourProdMatrixHom_proj, fourProdMatrixHom_proj,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Matrix.add_apply, zpow_add]

theorem fourProdMatrixHom_neg (A : AbelianVariety K) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    fourProdMatrixHom A (-M) = (fourProdMatrixHom A M)⁻¹ := eq_inv_of_mul_eq_one_left <| by
  rw [← fourProdMatrixHom_add, neg_add_cancel, fourProdMatrixHom_zero]

theorem fourProdMatrixHom_mul (A : AbelianVariety K) (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℤ) :
    fourProdMatrixHom A M₂ ≫ fourProdMatrixHom A M₁ = fourProdMatrixHom A (M₁ * M₂) :=
  fourProd_hom_ext fun i ↦ by
    rw [Category.assoc, fourProdMatrixHom_proj, fourProdMatrixHom_proj]
    change preCompMonoidHom (fourProdMatrixHom A M₂)
      (∏ k : Fin 4, (fourProdProj A k) ^ (M₁ i k)) = _
    rw [map_prod, Finset.prod_congr rfl fun k _ ↦ show
        preCompMonoidHom (fourProdMatrixHom A M₂) ((fourProdProj A k) ^ (M₁ i k)) =
          ∏ j : Fin 4, (fourProdProj A j) ^ (M₁ i k * M₂ k j) by
      change fourProdMatrixHom A M₂ ≫ (fourProdProj A k) ^ (M₁ i k) = _
      rw [Hom.comp_zpow, fourProdMatrixHom_proj, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm (M₂ k j) (M₁ i k)],
      Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, finset_prod_zpow_eq_zpow_sum]

theorem fourProdMatrixHom_comp_fourProdMap {A B : AbelianVariety K} (f : A ⟶ B)
    (M : Matrix (Fin 4) (Fin 4) ℤ) :
    fourProdMatrixHom A M ≫ fourProdMap f = fourProdMap f ≫ fourProdMatrixHom B M :=
  fourProd_hom_ext fun i ↦ by
    rw [Category.assoc, fourProdMap_proj, ← Category.assoc, fourProdMatrixHom_proj, Category.assoc,
      fourProdMatrixHom_proj]
    trans ∏ j : Fin 4, (fourProdProj A j ≫ f) ^ (M i j)
    · change postCompMonoidHom f (∏ j : Fin 4, (fourProdProj A j) ^ (M i j)) = _
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ map_zpow (postCompMonoidHom f) _ _
    · symm; change preCompMonoidHom (fourProdMap f) (∏ j, (fourProdProj B j) ^ (M i j)) = _
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
        change fourProdMap f ≫ (fourProdProj B j) ^ (M i j) = _
        rw [Hom.comp_zpow, fourProdMap_proj]

theorem fourProdMap_mulBy (A : AbelianVariety K) (n : ℤ) :
    fourProdMap (mulBy A n) = mulBy (fourProd A) n := fourProd_hom_ext fun i ↦ by
  rw [fourProdMap_proj, mulBy_eq_zpow, mulBy_eq_zpow, Hom.comp_zpow, Hom.zpow_comp,
    Category.comp_id, Category.id_comp]

private lemma prod_block_comp {X Y Z W U V : AbelianVariety K}
    (f₁ : X ⟶ Z) (g₁ : Y ⟶ Z) (f₂ : X ⟶ W) (g₂ : Y ⟶ W)
    (h₁ : Z ⟶ U) (k₁ : W ⟶ U) (h₂ : Z ⟶ V) (k₂ : W ⟶ V) :
    prod.lift ((prod.fst X Y ≫ f₁) * (prod.snd X Y ≫ g₁))
      ((prod.fst X Y ≫ f₂) * (prod.snd X Y ≫ g₂)) ≫
    prod.lift ((prod.fst Z W ≫ h₁) * (prod.snd Z W ≫ k₁))
      ((prod.fst Z W ≫ h₂) * (prod.snd Z W ≫ k₂)) =
    prod.lift
      ((prod.fst X Y ≫ ((f₁ ≫ h₁) * (f₂ ≫ k₁))) * (prod.snd X Y ≫ ((g₁ ≫ h₁) * (g₂ ≫ k₁))))
      ((prod.fst X Y ≫ ((f₁ ≫ h₂) * (f₂ ≫ k₂))) * (prod.snd X Y ≫ ((g₁ ≫ h₂) * (g₂ ≫ k₂)))) := by
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, Hom.comp_mul, ← Category.assoc, prod.lift_fst,
      ← Category.assoc, prod.lift_snd, Hom.mul_comp, Hom.mul_comp, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Hom.comp_mul, Hom.comp_mul]; ac_rfl
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Hom.comp_mul, ← Category.assoc, prod.lift_fst,
      ← Category.assoc, prod.lift_snd, Hom.mul_comp, Hom.mul_comp, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Hom.comp_mul, Hom.comp_mul]; ac_rfl

/-- **Scheme-theoretic Zarhin block isomorphism on `AbelianVariety K`**: given any isogeny
`f : A ⟶ B` (`d = degree f ≥ 1`) and `M` with `Mᵀ * M = M * Mᵀ = (d - 1) • 1`, the block morphism
`(x, y) ↦ (f_4 x + M y, Mᵀ x + f̂_4 y)` is an isomorphism `(A⁴ × B⁴) ≅ (B⁴ × A⁴)`. -/
def zarhinAbelianBlockIso {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f)
    (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMTM : Mᵀ * M = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hMMT : M * Mᵀ = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    (fourProd A).prod (fourProd B) ≅ (fourProd B).prod (fourProd A) := by
  have hd_sub : ((degree f : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) + -(((degree f - 1 : ℕ) : ℤ) • 1)
      = 1 := by
    have := IsIsogeny.degree_pos hf
    rw [← neg_smul, ← add_smul, show (degree f : ℤ) + -((degree f - 1 : ℕ) : ℤ) = 1 by omega,
      one_smul]
  refine
    { hom := prod.lift
        ((prod.fst _ _ ≫ fourProdMap f) * (prod.snd _ _ ≫ fourProdMatrixHom B M))
        ((prod.fst _ _ ≫ fourProdMatrixHom A Mᵀ) *
          (prod.snd _ _ ≫ fourProdMap (IsIsogeny.dual hf)))
      inv := prod.lift
        ((prod.fst _ _ ≫ fourProdMap (IsIsogeny.dual hf)) *
          (prod.snd _ _ ≫ fourProdMatrixHom A (-M)))
        ((prod.fst _ _ ≫ fourProdMatrixHom B (-Mᵀ)) * (prod.snd _ _ ≫ fourProdMap f))
      hom_inv_id := by
        rw [prod_block_comp, fourProdMap_comp, IsIsogeny.comp_dual hf, fourProdMap_comp,
          IsIsogeny.dual_comp hf, fourProdMap_mulBy, fourProdMap_mulBy,
          ← fourProdMatrixHom_smul_one, ← fourProdMatrixHom_smul_one, fourProdMatrixHom_mul,
          fourProdMatrixHom_mul, Matrix.neg_mul, Matrix.neg_mul, hMMT, hMTM,
          ← fourProdMatrixHom_add, hd_sub, fourProdMatrixHom_one, mul_comm (fourProdMatrixHom B _),
          ← fourProdMatrixHom_add, hd_sub, fourProdMatrixHom_one,
          fourProdMatrixHom_comp_fourProdMap, ← Hom.comp_mul, ← fourProdMatrixHom_add,
          add_neg_cancel, fourProdMatrixHom_zero, Hom.comp_one,
          ← fourProdMatrixHom_comp_fourProdMap, ← Hom.mul_comp, ← fourProdMatrixHom_add,
          neg_add_cancel, fourProdMatrixHom_zero, Hom.one_comp]
        apply prod.hom_ext <;> simp [Hom.comp_one]
      inv_hom_id := by
        rw [prod_block_comp, fourProdMap_comp, IsIsogeny.dual_comp hf, fourProdMap_comp,
          IsIsogeny.comp_dual hf, fourProdMap_mulBy, fourProdMap_mulBy,
          ← fourProdMatrixHom_smul_one, ← fourProdMatrixHom_smul_one, fourProdMatrixHom_mul,
          fourProdMatrixHom_mul, Matrix.mul_neg, Matrix.mul_neg, hMMT, hMTM,
          ← fourProdMatrixHom_add, hd_sub, fourProdMatrixHom_one, mul_comm (fourProdMatrixHom A _),
          ← fourProdMatrixHom_add, hd_sub, fourProdMatrixHom_one,
          fourProdMatrixHom_comp_fourProdMap, ← Hom.comp_mul, ← fourProdMatrixHom_add,
          neg_add_cancel, fourProdMatrixHom_zero, Hom.comp_one,
          ← fourProdMatrixHom_comp_fourProdMap, ← Hom.mul_comp, ← fourProdMatrixHom_add,
          add_neg_cancel, fourProdMatrixHom_zero, Hom.one_comp]
        apply prod.hom_ext <;> simp [Hom.comp_one] }

/-- Explicit forward block morphism of `zarhinAbelianBlockIso`. -/
theorem zarhinAbelianBlockIso_hom {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f)
    (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMTM : Mᵀ * M = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hMMT : M * Mᵀ = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    (zarhinAbelianBlockIso hf M hMTM hMMT).hom = prod.lift
      ((prod.fst _ _ ≫ fourProdMap f) * (prod.snd _ _ ≫ fourProdMatrixHom B M))
      ((prod.fst _ _ ≫ fourProdMatrixHom A Mᵀ) *
        (prod.snd _ _ ≫ fourProdMap (IsIsogeny.dual hf))) := by rfl

/-- Explicit inverse block morphism of `zarhinAbelianBlockIso`. -/
theorem zarhinAbelianBlockIso_inv {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f)
    (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hMTM : Mᵀ * M = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hMMT : M * Mᵀ = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    (zarhinAbelianBlockIso hf M hMTM hMMT).inv = prod.lift
      ((prod.fst _ _ ≫ fourProdMap (IsIsogeny.dual hf)) *
        (prod.snd _ _ ≫ fourProdMatrixHom A (-M)))
      ((prod.fst _ _ ≫ fourProdMatrixHom B (-Mᵀ)) * (prod.snd _ _ ≫ fourProdMap f)) := by rfl

/-- Canonical distributivity isomorphism `fourProd (A.prod B) ≅ (fourProd A).prod (fourProd B)`. -/
def fourProdProdIso (A B : AbelianVariety K) :
    fourProd (A.prod B) ≅ (fourProd A).prod (fourProd B) where
  hom := prod.lift (fourProdLift fun i ↦ fourProdProj (A.prod B) i ≫ prod.fst A B)
    (fourProdLift fun i ↦ fourProdProj (A.prod B) i ≫ prod.snd A B)
  inv := fourProdLift fun i ↦
    prod.lift (prod.fst _ _ ≫ fourProdProj A i) (prod.snd _ _ ≫ fourProdProj B i)
  hom_inv_id := fourProd_hom_ext fun i ↦ by
    rw [Category.assoc, fourProdLift_proj, Category.id_comp]; apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_fst, fourProdLift_proj]
    · rw [Category.assoc, prod.lift_snd, ← Category.assoc, prod.lift_snd, fourProdLift_proj]
  inv_hom_id := prod.hom_ext
    (fourProd_hom_ext fun i ↦ by
      rw [Category.assoc _ _ (prod.fst _ _), prod.lift_fst, Category.assoc, fourProdLift_proj,
        ← Category.assoc, fourProdLift_proj, prod.lift_fst, Category.id_comp])
    (fourProd_hom_ext fun i ↦ by
      rw [Category.assoc _ _ (prod.snd _ _), prod.lift_snd, Category.assoc, fourProdLift_proj,
        ← Category.assoc, fourProdLift_proj, prod.lift_snd, Category.id_comp])

/-- Explicit forward morphism of `fourProdProdIso`. -/
theorem fourProdProdIso_hom (A B : AbelianVariety K) :
    (fourProdProdIso A B).hom = prod.lift
      (fourProdLift fun i ↦ fourProdProj (A.prod B) i ≫ prod.fst A B)
      (fourProdLift fun i ↦ fourProdProj (A.prod B) i ≫ prod.snd A B) := by rfl

/-- Explicit inverse morphism of `fourProdProdIso`. -/
theorem fourProdProdIso_inv (A B : AbelianVariety K) :
    (fourProdProdIso A B).inv = fourProdLift fun i ↦
      prod.lift (prod.fst _ _ ≫ fourProdProj A i) (prod.snd _ _ ≫ fourProdProj B i) := by rfl

/-- **Scheme-theoretic Zarhin fourfold-power block isomorphism**: any isogeny `f : A ⟶ B`
(`d = degree f ≥ 1`) admits a `4 × 4` quaternion matrix `M` (`Mᵀ * M = M * Mᵀ = (d - 1) • 1`) and
an isomorphism `e : pow (A.prod B) 4 ≅ pow (B.prod A) 4` whose transport to
`(fourProd A).prod (fourProd B) ≅ (fourProd B).prod (fourProd A)` has exact `2 × 2` Zarhin block
entries `(f_4, M; Mᵀ, f̂_4)` and inverse `(f̂_4, -M; -Mᵀ, f_4)`. -/
theorem zarhin_exists_powFour_iso {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℤ) (e : pow (A.prod B) 4 ≅ pow (B.prod A) 4),
      Mᵀ * M = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      M * Mᵀ = ((degree f - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      let φ := (fourProdProdIso A B).symm ≪≫ (powFourIsoFourProd (A.prod B)).symm ≪≫ e ≪≫
        powFourIsoFourProd (B.prod A) ≪≫ fourProdProdIso B A
      φ.hom ≫ prod.fst (fourProd B) (fourProd A) =
        (prod.fst _ _ ≫ fourProdMap f) * (prod.snd _ _ ≫ fourProdMatrixHom B M) ∧
      φ.hom ≫ prod.snd (fourProd B) (fourProd A) =
        (prod.fst _ _ ≫ fourProdMatrixHom A Mᵀ) *
          (prod.snd _ _ ≫ fourProdMap (IsIsogeny.dual hf)) ∧
      φ.inv ≫ prod.fst (fourProd A) (fourProd B) =
        (prod.fst _ _ ≫ fourProdMap (IsIsogeny.dual hf)) *
          (prod.snd _ _ ≫ fourProdMatrixHom A (-M)) ∧
      φ.inv ≫ prod.snd (fourProd A) (fourProd B) =
        (prod.fst _ _ ≫ fourProdMatrixHom B (-Mᵀ)) * (prod.snd _ _ ≫ fourProdMap f) := by
  obtain ⟨M, hMTM, hMMT⟩ := exists_zarhinQuatMatrix_of_pos (IsIsogeny.degree_pos hf)
  let Z := zarhinAbelianBlockIso hf M hMTM hMMT
  let e : pow (A.prod B) 4 ≅ pow (B.prod A) 4 := powFourIsoFourProd (A.prod B) ≪≫
    fourProdProdIso A B ≪≫ Z ≪≫ (fourProdProdIso B A).symm ≪≫ (powFourIsoFourProd (B.prod A)).symm
  have hφ : (fourProdProdIso A B).symm ≪≫ (powFourIsoFourProd (A.prod B)).symm ≪≫ e ≪≫
      powFourIsoFourProd (B.prod A) ≪≫ fourProdProdIso B A = Z := by apply Iso.ext; simp [e]
  exact ⟨M, e, hMTM, hMMT, by rw [hφ, zarhinAbelianBlockIso_hom, prod.lift_fst],
    by rw [hφ, zarhinAbelianBlockIso_hom, prod.lift_snd],
    by rw [hφ, zarhinAbelianBlockIso_inv, prod.lift_fst],
    by rw [hφ, zarhinAbelianBlockIso_inv, prod.lift_snd]⟩

/-- **Non-triviality vs. trivial coordinate braiding**: for any nonzero morphism `f : A ⟶ B`
(`f ≠ 1` in the homomorphism group), the trivial braiding `prod.lift (prod.snd _ _) (prod.fst _ _)`
cannot satisfy the Zarhin block characterization of `zarhin_exists_powFour_iso` for any `M`. -/
theorem braiding_not_zarhinBlock_of_ne_one {A B : AbelianVariety K} {f : A ⟶ B} (hf : f ≠ 1)
    (M : Matrix (Fin 4) (Fin 4) ℤ) :
    prod.lift (prod.snd (fourProd A) (fourProd B)) (prod.fst (fourProd A) (fourProd B)) ≫
        prod.fst (fourProd B) (fourProd A) ≠
      (prod.fst (fourProd A) (fourProd B) ≫ fourProdMap f) *
        (prod.snd (fourProd A) (fourProd B) ≫ fourProdMatrixHom B M) := fun h ↦ by
  let ι : A ⟶ (fourProd A).prod (fourProd B) :=
    prod.lift (fourProdLift fun _ ↦ 𝟙 A) (1 : A ⟶ fourProd B)
  have h1 := congrArg (fun g ↦ ι ≫ g ≫ fourProdProj B 0) h
  simp only [prod.lift_fst, Hom.mul_comp, Hom.comp_mul, Category.assoc] at h1
  rw [show ι ≫ prod.snd _ _ ≫ fourProdProj B 0 = 1 by
      rw [← Category.assoc, prod.lift_snd, Hom.one_comp],
    show ι ≫ prod.fst _ _ ≫ fourProdMap f ≫ fourProdProj B 0 = f by
      rw [← Category.assoc, prod.lift_fst, fourProdMap_proj, ← Category.assoc, fourProdLift_proj,
        Category.id_comp],
    show ι ≫ prod.snd _ _ ≫ fourProdMatrixHom B M ≫ fourProdProj B 0 = 1 by
      rw [← Category.assoc, prod.lift_snd, Hom.one_comp], mul_one] at h1
  exact hf h1.symm
end SchemeZarhinBlockIso

/-! ### 3. Analytic Zarhin principal polarization trick on complex abelian varieties -/
section AnalyticZarhinTrick
open PaperLib.AlgebraicGeometry
section LatticeDualAndBidual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
/-- **Finite exponent of `polarizationDualLattice Γ H / Γ`**: for any Hermitian polarization `H`
on a full discrete `ℤ`-lattice `Γ ⊂ V`, there exists an integer `m ≥ 1` such that
`m • polarizationDualLattice Γ H ≤ Γ` (given explicitly by `|det G|` of the Gram matrix `G`). -/
theorem exists_pos_smul_polarizationDualLattice_le {Γ : Submodule ℤ V} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ w ∈ polarizationDualLattice Γ H, (m : ℤ) • w ∈ Γ := by
  classical
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let b := Module.Free.chooseBasis ℤ Γ; let bℝ := b.ofZLatticeBasis ℝ Γ
  let G : Matrix _ _ ℤ := LinearMap.BilinForm.toMatrix b (hermitianImIntForm Γ H hH)
  let Gℝ : Matrix _ _ ℝ := G.map (Int.castRingHom ℝ)
  have hGℝ_eq : Gℝ = LinearMap.BilinForm.toMatrix bℝ (hermitianImForm H) := by
    ext i j; simp [Gℝ, G, cast_hermitianImIntForm_apply, hermitianImForm_apply, bℝ]
  have hdet_ne : G.det ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc0, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr <| by
      rw [show Gℝ.det = (G.det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) G).symm, h0,
        Int.cast_zero]
    refine (fun hv0 ↦ hc0 (funext (Fintype.linearIndependent_iff.mp bℝ.linearIndependent c hv0))) <|
      hH.isHermitianMetric.nondegenerate_hermitianImForm.2 (∑ j, c j • bℝ j) fun u ↦ by
        rw [← bℝ.sum_repr u, map_sum (hermitianImForm H), LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
          show hermitianImForm H (bℝ i) (∑ j, c j • bℝ j) = 0 by
            have hgi := congrFun hGc i; rw [hGℝ_eq] at hgi
            simpa [Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm] using hgi, mul_zero]
  refine ⟨G.det.natAbs, Int.natAbs_pos.mpr hdet_ne, fun w hw ↦ ?_⟩
  let c : _ → ℝ := fun j ↦ bℝ.repr w j
  have hr_exists (i) : ∃ k : ℤ, hermitianImForm H (bℝ i) w = (k : ℝ) :=
    let ⟨k, hk⟩ := mem_polarizationDualLattice_iff.mp hw (b i : V) (b i).2
    ⟨-k, by rw [← hH.isHermitianMetric.isAlt_hermitianImForm.neg_eq w (bℝ i)]
            simp [hermitianImForm_apply, bℝ, hk]⟩
  choose r hr using hr_exists
  have hGc_eq : Gℝ.mulVec c = fun i ↦ (r i : ℝ) := funext fun i ↦ by
    rw [hGℝ_eq, ← hr i]; conv_rhs => rw [← bℝ.sum_repr w]
    simp only [Matrix.mulVec, dotProduct, LinearMap.BilinForm.toMatrix_apply, c, map_sum,
      map_smul, smul_eq_mul, mul_comm]
  have hcr (j) : (G.det : ℝ) * c j = ((G.adjugate.mulVec r j : ℤ) : ℝ) := by
    have h1 := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      show Gℝ.det = (G.det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) G).symm,
      Matrix.smul_mulVec, Matrix.one_mulVec] : Gℝ.adjugate.mulVec (Gℝ.mulVec c) = (G.det : ℝ) • c) j
    rw [hGc_eq, show Gℝ.adjugate = G.adjugate.map (Int.castRingHom ℝ) from
        (RingHom.map_adjugate (Int.castRingHom ℝ) G).symm,
      show (G.adjugate.map (Int.castRingHom ℝ)).mulVec (fun i ↦ (r i : ℝ)) j =
        ((G.adjugate.mulVec r j : ℤ) : ℝ) by simp [Matrix.mulVec, dotProduct]] at h1
    simpa [Pi.smul_apply, smul_eq_mul] using h1.symm
  let s : ℤ := if 0 ≤ G.det then 1 else -1
  have hs_mul : (G.det.natAbs : ℤ) = s * G.det := by
    by_cases hpos : 0 ≤ G.det <;> simp [s, hpos]; omega
  rw [show ((G.det.natAbs : ℕ) : ℤ) • w = ∑ j, (s * G.adjugate.mulVec r j) • (b j : V) by
    conv_lhs => rw [← bℝ.sum_repr w]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, hs_mul, Int.cast_mul, mul_assoc]
    change ((s : ℝ) * ((G.det : ℝ) * c j)) • bℝ j = _
    rw [hcr j, ← Int.cast_mul, Int.cast_smul_eq_zsmul ℝ]
    exact congrArg _ (b.ofZLatticeBasis_apply ℝ Γ j)]
  exact Submodule.sum_mem Γ fun j _ ↦ Γ.smul_mem _ (b j).2

/-- **Lattice biduality**: for a full discrete `ℤ`-lattice `Γ ⊂ V`, a vector `v ∈ V` lies in `Γ`
if and only if `(ℓ v).im ∈ ℤ` for every `ℓ ∈ dualTorusLattice Γ`. -/
theorem mem_lattice_iff_forall_dualTorusLattice {Γ : Submodule ℤ V} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (v : V) :
    v ∈ Γ ↔ ∀ ℓ ∈ dualTorusLattice Γ, ∃ m : ℤ, (ℓ v).im = m := by
  refine ⟨fun hv ℓ hℓ ↦ (mem_dualTorusLattice_iff.mp hℓ) v hv, fun h ↦ ?_⟩
  classical
  obtain ⟨ι, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  let _ := Fintype.ofFinite ι
  exact (b.mem_span_iff_repr_mem ℤ v).mpr fun i ↦ by
    let ℓ : V →L⋆[ℂ] ℂ := antilinearDualEquivRealDual.symm (b.dualBasis i)
    obtain ⟨m, hm⟩ := h ℓ (mem_dualTorusLattice_iff.mpr fun γ hγ ↦ by
      obtain ⟨m, hm⟩ := ((b.mem_span_iff_repr_mem ℤ γ).mp hγ) i
      exact ⟨m, by simpa [ℓ, ← antilinearDualEquivRealDual_apply] using hm.symm⟩)
    exact ⟨m, by simpa [ℓ, ← antilinearDualEquivRealDual_apply] using hm.symm⟩
end LatticeDualAndBidual
section ZarhinProductLatticeDef
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- The product lattice `(Γ × Γ̂)⁴` inside `Fin 4 → (V × (V →L⋆[ℂ] ℂ))` underlying `(A × A^∨)^4`. -/
def zarhinProdLattice (Γ : Submodule ℤ V) : Submodule ℤ (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) where
  carrier := {p | ∀ i : Fin 4, (p i).1 ∈ Γ ∧ (p i).2 ∈ dualTorusLattice Γ}
  zero_mem' _ := ⟨Γ.zero_mem, (dualTorusLattice Γ).zero_mem⟩
  add_mem' hp hq i := ⟨Γ.add_mem (hp i).1 (hq i).1, (dualTorusLattice Γ).add_mem (hp i).2 (hq i).2⟩
  smul_mem' k _ hp i := ⟨Γ.smul_mem k (hp i).1, (dualTorusLattice Γ).smul_mem k (hp i).2⟩

theorem zarhinProdLattice_def (Γ : Submodule ℤ V) :
    (zarhinProdLattice Γ : Set (Fin 4 → (V × (V →L⋆[ℂ] ℂ)))) =
      {p | ∀ i : Fin 4, (p i).1 ∈ Γ ∧ (p i).2 ∈ dualTorusLattice Γ} := by rfl

@[grind =] theorem mem_zarhinProdLattice_iff (Γ : Submodule ℤ V)
    (p : Fin 4 → (V × (V →L⋆[ℂ] ℂ))) :
    p ∈ zarhinProdLattice Γ ↔ ∀ i : Fin 4, (p i).1 ∈ Γ ∧ (p i).2 ∈ dualTorusLattice Γ := Iff.rfl

end ZarhinProductLatticeDef

section ZarhinProductPolarization

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]

private lemma zarhinProdLattice_eq_span_basis (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] :
    ∃ (ι : Type u) (_ : Fintype ι) (B : Module.Basis ι ℝ (Fin 4 → (V × (V →L⋆[ℂ] ℂ)))),
      zarhinProdLattice Γ = Submodule.span ℤ (Set.range B) := by
  classical
  obtain ⟨ι₁, _, _, b₁, hb₁⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  obtain ⟨ι₂, _, _, b₂, hb₂⟩ := ZLattice.exists_basis_span_eq ℝ (dualTorusLattice Γ)
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  let B : Module.Basis (Σ _ : Fin 4, (ι₁ ⊕ ι₂)) ℝ (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) :=
    Pi.basis fun _ : Fin 4 ↦ b₁.prod b₂
  refine ⟨_, inferInstance, B, ?_⟩
  ext p; rw [mem_zarhinProdLattice_iff, B.mem_span_iff_repr_mem ℤ p]
  simp only [← hb₂, b₂.mem_span_iff_repr_mem ℤ]; simp only [← hb₁, b₁.mem_span_iff_repr_mem ℤ]
  exact ⟨fun hp ⟨i, x⟩ ↦ by cases x with
    | inl j => simpa [B, Pi.basis_repr, Module.Basis.prod_repr_inl] using (hp i).1 j
    | inr k => simpa [B, Pi.basis_repr, Module.Basis.prod_repr_inr] using (hp i).2 k,
    fun hp i ↦
      ⟨fun j ↦ by simpa [B, Pi.basis_repr, Module.Basis.prod_repr_inl] using hp ⟨i, .inl j⟩,
        fun k ↦ by simpa [B, Pi.basis_repr, Module.Basis.prod_repr_inr] using hp ⟨i, .inr k⟩⟩⟩

instance instDiscreteTopologyZarhinProdLattice (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] : DiscreteTopology (zarhinProdLattice Γ) := by
  obtain ⟨_, _, _, hB⟩ := zarhinProdLattice_eq_span_basis Γ; rw [hB]; infer_instance

instance instIsZLatticeZarhinProdLattice (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] : IsZLattice ℝ (zarhinProdLattice Γ) :=
  ⟨by obtain ⟨_, _, B, hB⟩ := zarhinProdLattice_eq_span_basis Γ; rw [hB]; exact ZSpan.span_top B⟩

/-- **Zarhin's Hermitian form** on `(V × (V →L⋆[ℂ] ℂ))⁴` for Hermitian metric `H`, `m : ℕ`, `M`. -/
def zarhinHermitianForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianMetric H) (m : ℕ)
    (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) →ₗ[ℂ] (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) →ₗ⋆[ℂ] ℂ :=
  let e := LinearEquiv.ofBijective (polarizationLinearMap H) hH.bijective_polarizationLinearMap
  { toFun := fun p ↦
      { toFun := fun q ↦
          (∑ i : Fin 4, H (p i).1 (q i).1) +
          (∑ i : Fin 4, ∑ j : Fin 4, (M i j : ℂ) * H (e.symm (p j).2) (q i).1) +
          (∑ i : Fin 4, ∑ j : Fin 4, (M i j : ℂ) * H (p i).1 (e.symm (q j).2)) +
          (m : ℂ) * (∑ i : Fin 4, H (e.symm (p i).2) (e.symm (q i).2))
        map_add' := fun _ _ ↦ by
          simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, mul_add,
            Finset.sum_add_distrib]; ring
        map_smul' := fun c _ ↦ by
          simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.map_smulₛₗ,
            LinearEquiv.map_smul, smul_eq_mul, starRingEnd_apply, ← Finset.mul_sum]
          simp_rw [← mul_left_comm (star c), ← Finset.mul_sum]; ring }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, Prod.fst_add,
        Prod.snd_add, map_add, mul_add, Finset.sum_add_distrib]; ring
    map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
        Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, ← Finset.mul_sum]
      simp_rw [← mul_left_comm c, ← Finset.mul_sum]; ring }

/-- Explicit evaluation formula for `zarhinHermitianForm`. -/
theorem zarhinHermitianForm_apply (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianMetric H) (m : ℕ)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (p q : Fin 4 → (V × (V →L⋆[ℂ] ℂ))) :
    let e := LinearEquiv.ofBijective (polarizationLinearMap H) hH.bijective_polarizationLinearMap
    zarhinHermitianForm H hH m M p q =
      (∑ i : Fin 4, H (p i).1 (q i).1) +
      (∑ i : Fin 4, ∑ j : Fin 4, (M i j : ℂ) * H (e.symm (p j).2) (q i).1) +
      (∑ i : Fin 4, ∑ j : Fin 4, (M i j : ℂ) * H (p i).1 (e.symm (q j).2)) +
      (m : ℂ) * (∑ i : Fin 4, H (e.symm (p i).2) (e.symm (q i).2)) := by rfl

/-- Complete-the-square diagonal identity for `zarhinHermitianForm` (`Mᵀ * M = (m - 1) • 1`). -/
theorem zarhinHermitianForm_self_eq (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianMetric H)
    {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMTM : Mᵀ * M = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (p : Fin 4 → (V × (V →L⋆[ℂ] ℂ))) :
    let e := LinearEquiv.ofBijective (polarizationLinearMap H) hH.bijective_polarizationLinearMap
    zarhinHermitianForm H hH m M p p =
      (∑ i : Fin 4, H ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)
        ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)) +
      ∑ j : Fin 4, H (e.symm (p j).2) (e.symm (p j).2) := by
  intro e; set w : Fin 4 → V := fun j ↦ e.symm (p j).2
  have hexpand (i : Fin 4) :
      H ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • w j) ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • w j) =
        H (p i).1 (p i).1 + (∑ j : Fin 4, (M i j : ℂ) * H (w j) (p i).1) +
        (∑ j : Fin 4, (M i j : ℂ) * H (p i).1 (w j)) +
        ∑ j : Fin 4, ∑ k : Fin 4, (M i j : ℂ) * (M i k : ℂ) * H (w j) (w k) := by
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul, map_intCast, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
    rw [show (∑ j : Fin 4, ∑ k : Fin 4, (M i j : ℂ) * (M i k : ℂ) * H (w k) (w j)) =
        ∑ j : Fin 4, ∑ k : Fin 4, (M i j : ℂ) * (M i k : ℂ) * H (w j) (w k) by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring]; ring
  have htriple : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        (M i j : ℂ) * (M i k : ℂ) * H (w j) (w k)) =
      (((m - 1 : ℕ) : ℤ) : ℂ) * ∑ j : Fin 4, H (w j) (w j) := by
    calc _ = ∑ j : Fin 4, ∑ k : Fin 4, ((∑ i : Fin 4, (M i j : ℂ) * (M i k : ℂ)) * H (w j) (w k)) :=
        by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
           rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
      _ = ∑ j : Fin 4, ∑ k : Fin 4, (((Mᵀ * M) j k : ℤ) : ℂ) * H (w j) (w k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]
      _ = _ := by
          rw [hMTM, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.one_apply_ne (Ne.symm hkj)])
            (by simp)]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ hexpand i]; simp only [Finset.sum_add_distrib]
  rw [htriple, zarhinHermitianForm_apply,
    show (m : ℂ) = (((m - 1 : ℕ) : ℤ) : ℂ) + 1 by exact_mod_cast (by omega : m = m - 1 + 1)]; ring

/-- When `1 ≤ m`, `Mᵀ * M = (m - 1) • 1`, `zarhinHermitianForm H hH m M` is a Hermitian metric. -/
theorem isHermitianMetric_zarhinHermitianForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianMetric H)
    {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMTM : Mᵀ * M = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    IsHermitianMetric (zarhinHermitianForm H hH m M) := by
  let e := LinearEquiv.ofBijective (polarizationLinearMap H) hH.bijective_polarizationLinearMap
  rw [isHermitianMetric_iff]; refine ⟨fun p q ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [zarhinHermitianForm_apply, star_add, star_sum, star_mul', star_natCast,
      star_intCast, hH.conj_symm]; ring
  · rw [zarhinHermitianForm_self_eq H hH hm hMTM p, Complex.add_re, Complex.re_sum, Complex.re_sum]
    change 0 < (∑ i : Fin 4, (H ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)
        ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)).re) +
      ∑ j : Fin 4, (H (e.symm (p j).2) (e.symm (p j).2)).re
    by_contra hle
    have hnn1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      hH.self_re_nonneg ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)
    have hnn2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hH.self_re_nonneg (e.symm (p j).2)
    have hsum2 : (∑ j : Fin 4, (H (e.symm (p j).2) (e.symm (p j).2)).re) = 0 := by linarith
    have hsum1 : (∑ i : Fin 4, (H ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)
        ((p i).1 + ∑ j : Fin 4, (M i j : ℂ) • e.symm (p j).2)).re) = 0 := by linarith
    have hw0 (j : Fin 4) : e.symm (p j).2 = 0 := hH.self_re_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ hH.self_re_nonneg _)).mp hsum2 j
        (Finset.mem_univ j)
    have hx0 (i : Fin 4) : (p i).1 = 0 := by
      simpa [hw0] using hH.self_re_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ hH.self_re_nonneg _)).mp hsum1 i
          (Finset.mem_univ i)
    exact hp <| funext fun i ↦ Prod.ext (hx0 i) (by simpa using congrArg e (hw0 i))

/-- **Principal polarization theorem for `zarhinHermitianForm`**: whenever `m ≥ 1` clears
`polarizationDualLattice Γ H` into `Γ` and `Mᵀ * M = M * Mᵀ = (m - 1) • 1`,
`zarhinHermitianForm H hH.isHermitianMetric m M` is a **principal polarization** on
`zarhinProdLattice Γ`. -/
theorem isPrincipalPolarization_zarhinHermitianForm {Γ : Submodule ℤ V} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H)
    {m : ℕ} (hm : 1 ≤ m) (hm_le : ∀ w ∈ polarizationDualLattice Γ H, (m : ℤ) • w ∈ Γ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMTM : Mᵀ * M = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hMMT : M * Mᵀ = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    IsPrincipalPolarization (zarhinProdLattice Γ)
      (zarhinHermitianForm H hH.isHermitianMetric m M) := by
  let e := LinearEquiv.ofBijective (polarizationLinearMap H)
    hH.isHermitianMetric.bijective_polarizationLinearMap
  have hmem_dual (ℓ : V →L⋆[ℂ] ℂ) :
      ℓ ∈ dualTorusLattice Γ ↔ e.symm ℓ ∈ polarizationDualLattice Γ H := by
    rw [← comap_dualTorusLattice_polarizationLinearMap Γ H, Submodule.mem_comap]
    change ℓ ∈ dualTorusLattice Γ ↔ polarizationLinearMap H (e.symm ℓ) ∈ dualTorusLattice Γ
    rw [show polarizationLinearMap H (e.symm ℓ) = ℓ from e.apply_symm_apply ℓ]
  have hskew_all (x y : V) : (H x y).im = -(H y x).im := by
    simpa only [hermitianImForm_apply] using
      (hH.isHermitianMetric.isAlt_hermitianImForm.neg_eq y x).symm
  have hpol : IsHermitianPolarization (zarhinProdLattice Γ)
      (zarhinHermitianForm H hH.isHermitianMetric m M) := by
    rw [isHermitianPolarization_iff]
    refine ⟨isHermitianMetric_zarhinHermitianForm H hH.isHermitianMetric hm hMTM,
      fun p hp q hq ↦ ?_⟩
    rw [zarhinHermitianForm_apply]
    change ∃ k : ℤ, ((∑ i, H (p i).1 (q i).1) +
      (∑ i, ∑ j, (M i j : ℂ) * H (e.symm (p j).2) (q i).1) +
      (∑ i, ∑ j, (M i j : ℂ) * H (p i).1 (e.symm (q j).2)) +
      (m : ℂ) * (∑ i, H (e.symm (p i).2) (e.symm (q i).2))).im = k
    have h1 (i) : ∃ k : ℤ, (H (p i).1 (q i).1).im = k := hH.exists_int_im (hp i).1 (hq i).1
    have h2 (i j) : ∃ k : ℤ, ((M i j : ℂ) * H (e.symm (p j).2) (q i).1).im = k :=
      let ⟨k, hk⟩ := (mem_polarizationDualLattice_iff.mp ((hmem_dual _).mp (hp j).2)) _ (hq i).1
      ⟨M i j * k, by simp [hk]⟩
    have h3 (i j) : ∃ k : ℤ, ((M i j : ℂ) * H (p i).1 (e.symm (q j).2)).im = k :=
      let ⟨k, hk⟩ := (mem_polarizationDualLattice_iff.mp ((hmem_dual _).mp (hq j).2)) _ (hp i).1
      ⟨-(M i j * k), by simp [hskew_all (p i).1, hk]⟩
    have h4 (i) : ∃ k : ℤ, ((m : ℂ) * H (e.symm (p i).2) (e.symm (q i).2)).im = k :=
      let ⟨k, hk⟩ := (mem_polarizationDualLattice_iff.mp ((hmem_dual _).mp (hq i).2))
        ((m : ℤ) • e.symm (p i).2) (hm_le _ ((hmem_dual _).mp (hp i).2))
      ⟨-k, by rw [show (m : ℂ) * H (e.symm (p i).2) (e.symm (q i).2) =
                H ((m : ℤ) • e.symm (p i).2) (e.symm (q i).2) by
              rw [← Int.cast_smul_eq_zsmul ℂ, map_smul]; simp,
            hskew_all ((m : ℤ) • e.symm (p i).2), hk]; push_cast; rfl⟩
    choose k1 hk1 using h1; choose k2 hk2 using h2; choose k3 hk3 using h3; choose k4 hk4 using h4
    refine ⟨(∑ i, k1 i) + (∑ i, ∑ j, k2 i j) + (∑ i, ∑ j, k3 i j) + (∑ i, k4 i), ?_⟩
    simp only [Complex.add_im, Complex.im_sum, Finset.mul_sum, hk1, hk2, hk3, hk4]; push_cast; rfl
  rw [isPrincipalPolarization_iff_polarizationDualLattice_eq]
  refine ⟨hpol, le_antisymm (fun p hp ↦ ?_) hpol.le_polarizationDualLattice⟩
  let w : Fin 4 → V := fun i ↦ e.symm (p i).2
  let u : Fin 4 → V := fun i ↦ (p i).1 + ∑ j : Fin 4, (M i j : ℂ) • w j
  let v : Fin 4 → V := fun j ↦ (∑ i : Fin 4, (M i j : ℂ) • (p i).1) + (m : ℂ) • w j
  have hu_mem (i₀ : Fin 4) : u i₀ ∈ polarizationDualLattice Γ H := by
    rw [mem_polarizationDualLattice_iff]; intro γ hγ
    let q : Fin 4 → (V × (V →L⋆[ℂ] ℂ)) := Pi.single i₀ (γ, 0)
    obtain ⟨k, hk⟩ := (mem_polarizationDualLattice_iff.mp hp) q
      (fun i ↦ by by_cases hi : i = i₀ <;> simp [q, hi, hγ])
    refine ⟨k, ?_⟩; rw [← hk, zarhinHermitianForm_apply]
    change _ = ((∑ i, H (p i).1 (q i).1) + (∑ i, ∑ j, (M i j : ℂ) * H (w j) (q i).1) +
      (∑ i, ∑ j, (M i j : ℂ) * H (p i).1 (e.symm (q j).2)) +
      (m : ℂ) * (∑ i, H (w i) (e.symm (q i).2))).im
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [q, hi]) (by simp),
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [q, hi]) (by simp)]
    simp only [show ∀ i j : Fin 4, (M i j : ℂ) * H (p i).1 (e.symm (q j).2) = 0 from
        fun i j ↦ by by_cases hj : j = i₀ <;> simp [q, hj],
      show ∀ i : Fin 4, H (w i) (e.symm (q i).2) = 0 from
        fun i ↦ by by_cases hi : i = i₀ <;> simp [q, hi],
      Finset.sum_const_zero, mul_zero, add_zero]
    simp [q, u, map_add, map_sum, map_smul]
  have hv_mem (j₀ : Fin 4) : v j₀ ∈ Γ := by
    rw [mem_lattice_iff_forall_dualTorusLattice]; intro η hη
    let q : Fin 4 → (V × (V →L⋆[ℂ] ℂ)) := Pi.single j₀ (0, η)
    obtain ⟨k, hk⟩ := (mem_polarizationDualLattice_iff.mp hp) q
      (fun i ↦ by by_cases hi : i = j₀ <;> simp [q, hi, hη])
    have hval : zarhinHermitianForm H hH.isHermitianMetric m M p q = H (v j₀) (e.symm η) := by
      rw [zarhinHermitianForm_apply]
      change (∑ i, H (p i).1 (q i).1) + (∑ i, ∑ j, (M i j : ℂ) * H (w j) (q i).1) +
        (∑ i, ∑ j, (M i j : ℂ) * H (p i).1 (e.symm (q j).2)) +
        (m : ℂ) * (∑ i, H (w i) (e.symm (q i).2)) = _
      simp only [show ∀ i : Fin 4, H (p i).1 (q i).1 = 0 from
          fun i ↦ by by_cases hi : i = j₀ <;> simp [q, hi],
        show ∀ i j : Fin 4, (M i j : ℂ) * H (w j) (q i).1 = 0 from
          fun i j ↦ by by_cases hi : i = j₀ <;> simp [q, hi], Finset.sum_const_zero, zero_add]
      rw [show (∑ i, ∑ j, (M i j : ℂ) * H (p i).1 (e.symm (q j).2)) =
            ∑ i, (M i j₀ : ℂ) * H (p i).1 (e.symm η) from Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [q, hj]) (by simp)]; simp [q],
        show (∑ i, H (w i) (e.symm (q i).2)) = H (w j₀) (e.symm η) by
          rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ by simp [q, hi]) (by simp)]; simp [q]]
      simp [v, map_add, map_sum, map_smul]
    have hη_eq : η (v j₀) = H (e.symm η) (v j₀) := by
      conv_lhs => rw [← e.apply_symm_apply η]; exact polarizationLinearMap_apply H (e.symm η) (v j₀)
    exact ⟨-k, by rw [hη_eq, hskew_all (e.symm η) (v j₀), ← hval, hk]; push_cast; rfl⟩
  have hsum_mat (A B : Matrix (Fin 4) (Fin 4) ℤ) (f : Fin 4 → V) (i : Fin 4)
      (hAB : A * B = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
      (∑ j : Fin 4, ∑ k : Fin 4, ((A i j : ℂ) * (B j k : ℂ)) • f k) =
        (((m - 1 : ℕ) : ℤ) : ℂ) • f i := by
    rw [Finset.sum_comm]; simp_rw [show ∀ k : Fin 4, (∑ j : Fin 4, ((A i j : ℂ) * (B j k : ℂ)) •
      f k) = (((A * B) i k : ℤ) : ℂ) • f k from fun k ↦ by
        rw [← Finset.sum_smul]; congr 1; simp [Matrix.mul_apply], hAB]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Matrix.one_apply_ne (Ne.symm hki)])
      (by simp)]; simp
  intro i
  have hm_cast : (m : ℂ) - (((m - 1 : ℕ) : ℤ) : ℂ) = 1 := by
    exact_mod_cast (by omega : (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1)
  have hsm (a : ℤ) (x : V) : a • x = (a : ℂ) • x := (Int.cast_smul_eq_zsmul ℂ a x).symm
  have hx_eq : (p i).1 = (m : ℤ) • u i - ∑ j : Fin 4, (M i j : ℤ) • v j := by
    simp only [hsm, u, v, smul_add, Finset.smul_sum, smul_smul, Int.cast_natCast,
      Finset.sum_add_distrib]
    rw [show (∑ j, ∑ k, ((M i j : ℂ) * (M k j : ℂ)) • (p k).1) = (((m - 1 : ℕ) : ℤ) : ℂ) • (p i).1
        from hsum_mat M Mᵀ (fun k ↦ (p k).1) i hMMT,
      show (∑ j : Fin 4, ((m : ℂ) * (M i j : ℂ)) • w j) =
        ∑ j : Fin 4, ((M i j : ℂ) * (m : ℂ)) • w j from
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm],
      add_sub_add_right_eq_sub, ← sub_smul, hm_cast, one_smul]
  have hw_eq : w i = v i - ∑ j : Fin 4, (M j i : ℤ) • u j := by
    simp only [hsm, u, v, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    rw [show (∑ j, ∑ k, ((M j i : ℂ) * (M j k : ℂ)) • w k) = (((m - 1 : ℕ) : ℤ) : ℂ) • w i from
        hsum_mat Mᵀ M w i hMTM, add_sub_add_left_eq_sub, ← sub_smul, hm_cast, one_smul]
  refine ⟨by rw [hx_eq]
             exact Γ.sub_mem (hm_le _ (hu_mem i))
               (Submodule.sum_mem Γ fun j _ ↦ Γ.smul_mem _ (hv_mem j)),
    (hmem_dual _).mpr <| by
      change w i ∈ polarizationDualLattice Γ H; rw [hw_eq]
      exact (polarizationDualLattice Γ H).sub_mem (hH.le_polarizationDualLattice (hv_mem i))
        (Submodule.sum_mem _ fun j _ ↦ (polarizationDualLattice Γ H).smul_mem _ (hu_mem j))⟩

/-- **Zarhin's Principal Polarization Trick (Zarhin 1974; Birkenhake–Lange §5.2)**:
for any Hermitian polarization `hH` on a complex abelian variety `A = V / Γ`, the eightfold
`(A × A^∨)^4 = (V × (V →L⋆[ℂ] ℂ))⁴ / zarhinProdLattice Γ` admits a **principal polarization** `ℋ`
with bijective `polarizationTorusHom`. -/
theorem zarhin_principal_polarization_trick {Γ : Submodule ℤ V} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H) :
    ∃ (ℋ : (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) →ₗ[ℂ] (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) →ₗ⋆[ℂ] ℂ),
      ∃ hP : IsPrincipalPolarization (zarhinProdLattice Γ) ℋ,
        Function.Bijective
          (polarizationTorusHom (zarhinProdLattice Γ) ℋ hP.isHermitianPolarization) := by
  obtain ⟨m, hm, hm_le⟩ := exists_pos_smul_polarizationDualLattice_le hH
  obtain ⟨M, hMTM, hMMT⟩ := exists_zarhinQuatMatrix_of_pos hm
  have hP := isPrincipalPolarization_zarhinHermitianForm hH hm hm_le hMTM hMMT
  exact ⟨zarhinHermitianForm H hH.isHermitianMetric m M, hP,
    (bijective_polarizationTorusHom_iff_isPrincipalPolarization hP.isHermitianPolarization).mpr hP⟩

end ZarhinProductPolarization

end AnalyticZarhinTrick

/-! ### 4. Rosati endomorphisms, bounded polarizations, isogenies, and Zarhin–Faltings finiteness -/

section RosatiAndPolarizationFiniteness

private lemma exists_ortho_basis_rat_posDef (d : ℕ) :
    ∀ (E : Type*) [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E],
      Module.finrank ℚ E = d →
      ∀ (Q : LinearMap.BilinForm ℚ E), Q.IsSymm → (∀ x : E, x ≠ 0 → 0 < Q x x) →
        ∃ b : Module.Basis (Fin d) ℚ E, ∀ i j : Fin d, i ≠ j → Q (b i) (b j) = 0 := by
  induction d with
  | zero =>
    intro E _ _ _ hd _ _ _; have : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨Module.Basis.empty E, fun i ↦ isEmptyElim i⟩
  | succ d ih =>
    intro E _ _ _ hd Q hsymm hpos; have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hd
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : E); have hq0 : Q e₀ e₀ ≠ 0 := (hpos e₀ he₀).ne'
    let W : Submodule ℚ E := LinearMap.ker (Q e₀)
    have hdisj : Disjoint (Submodule.span ℚ {e₀}) W := Submodule.disjoint_def.mpr fun x h1 h2 ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
      have hc : c * Q e₀ e₀ = 0 := by simpa [W] using LinearMap.mem_ker.mp h2
      rw [(mul_eq_zero.mp hc).resolve_right hq0, zero_smul]
    have hcodisj : Submodule.span ℚ {e₀} ⊔ W = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      let c : ℚ := Q e₀ x / Q e₀ e₀; rw [show x = c • e₀ + (x - c • e₀) by abel]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e₀))
        (by rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]; simp [c, div_mul_cancel₀ _ hq0])
    have hdimW : Module.finrank ℚ W = d := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℚ {e₀}) W
      rw [hcodisj, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, finrank_span_singleton he₀,
        hd] at h1; omega
    obtain ⟨bW, hbW⟩ := ih W hdimW (Q.restrict W) ⟨fun x y ↦ hsymm.eq x.1 y.1⟩
      (fun x hx ↦ hpos x.1 (Subtype.coe_ne_coe.mpr hx))
    let eSpan := LinearEquiv.toSpanNonzeroSingleton ℚ E e₀ he₀
    let eFin : (ℚ × W) ≃ₗ[ℚ] E := (LinearEquiv.prodCongr eSpan (LinearEquiv.refl ℚ W)).trans
      (Submodule.prodEquivOfIsCompl _ _ ⟨hdisj, codisjoint_iff.mpr hcodisj⟩)
    let b : Module.Basis (Fin (d + 1)) ℚ E := ((((Module.Basis.singleton Unit ℚ).prod bW).map
      eFin).reindex ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit (Fin d)).symm)).reindex
        (finSuccEquiv d).symm
    have hb0 : b 0 = e₀ := by simp [b, eFin, eSpan, finSuccEquiv, Equiv.optionEquivSumPUnit]
    have hbs (k : Fin d) : b k.succ = (bW k : E) := by
      simp [b, eFin, eSpan, finSuccEquiv_succ, Equiv.optionEquivSumPUnit]
    refine ⟨b, fun i j hij ↦ ?_⟩
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k => rw [hb0, hbs k]; exact LinearMap.mem_ker.mp (bW k).2
    | succ k => cases j using Fin.cases with
      | zero => rw [hb0, hbs k, hsymm.eq]; exact LinearMap.mem_ker.mp (bW k).2
      | succ l => rw [hbs k, hbs l]; exact hbW k l fun hkl ↦ hij (congrArg Fin.succ hkl)

/-- **Rational positive-definite quadratic finiteness on finitely generated `ℤ`-lattices**:
for symmetric positive-definite `Q` on finite-dimensional `E/ℚ` and f.g. `ℤ`-submodule `L ≤ E`,
`{x ∈ L | Q x x ≤ C}` is finite. -/
theorem finite_posDef_quadratic_le_on_fg_intSubmodule {E : Type*} [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] (Q : LinearMap.BilinForm ℚ E) (hsymm : Q.IsSymm)
    (hpos : ∀ x : E, x ≠ 0 → 0 < Q x x) {L : Submodule ℤ E} (hL : L.FG) (C : ℚ) :
    {x : E | x ∈ L ∧ Q x x ≤ C}.Finite := by
  classical
  obtain ⟨b, hb_orth⟩ := exists_ortho_basis_rat_posDef (Module.finrank ℚ E) E rfl Q hsymm hpos
  obtain ⟨S, hS⟩ := hL
  let D : ℕ := ∏ s ∈ S, ∏ i : Fin (Module.finrank ℚ E), (b.repr s i).den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ ↦ Finset.prod_pos fun i _ ↦ (b.repr s i).pos
  have hD_int (x) (hx : x ∈ L) (i) : ∃ k : ℤ, (k : ℚ) = (D : ℚ) * b.repr x i :=
    Submodule.span_induction (p := fun y _ ↦ ∃ k : ℤ, (k : ℚ) = (D : ℚ) * b.repr y i)
      (fun s hs ↦ by
        obtain ⟨q, hq⟩ : (b.repr s i).den ∣ D := dvd_trans
          (Finset.dvd_prod_of_mem (fun i ↦ (b.repr s i).den) (Finset.mem_univ i))
          (Finset.dvd_prod_of_mem (fun s ↦ ∏ i, (b.repr s i).den) hs)
        refine ⟨(q : ℤ) * (b.repr s i).num, ?_⟩
        have hden0 : ((b.repr s i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b.repr s i).den_nz
        rw [hq, Nat.cast_mul]; conv_rhs => arg 2; rw [← Rat.num_div_den (b.repr s i)]
        push_cast; field_simp [hden0])
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
        push_cast; rw [map_add, Finsupp.add_apply, mul_add, hk₁, hk₂]⟩)
      (fun a _ _ ⟨k, hk⟩ ↦ ⟨a * k, by
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul]; push_cast; rw [hk]; ring⟩)
      (hS ▸ hx)
  have hQ_diag (x : E) : Q x x = ∑ i, (b.repr x i) ^ 2 * Q (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum Q, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, map_sum,
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [map_smul, hb_orth i j (Ne.symm hji), smul_zero])
        (by simp), map_smul, smul_eq_mul, smul_eq_mul]; ring
  have ha_pos (i) : 0 < Q (b i) (b i) := hpos (b i) (b.ne_zero i)
  let B (i) : ℤ := ⌈max 0 ((D : ℚ) ^ 2 * C / Q (b i) (b i))⌉ + 1
  let box : Set (Fin (Module.finrank ℚ E) → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (-B i) (B i)
  have _ : Finite box := Set.Finite.to_subtype (Set.Finite.pi fun i ↦ Set.finite_Icc (-B i) (B i))
  let Φ : {x : E | x ∈ L ∧ Q x x ≤ C} → (Fin (Module.finrank ℚ E) → ℤ) :=
    fun x i ↦ (hD_int x.1 x.2.1 i).choose
  have hΦ_spec (x : {x : E | x ∈ L ∧ Q x x ≤ C}) (i) : (Φ x i : ℚ) = (D : ℚ) * b.repr x.1 i :=
    (hD_int x.1 x.2.1 i).choose_spec
  refine Set.finite_coe_iff.mp <| Finite.of_injective (fun x ↦ (⟨Φ x, fun i _ ↦ ?_⟩ : box))
    (fun _ _ h ↦ Subtype.ext <| b.repr.injective <| Finsupp.ext fun i ↦
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne') <| by
        simpa [hΦ_spec] using congrArg (Int.cast (R := ℚ)) (congrFun (congrArg Subtype.val h) i))
  have hterm : (b.repr x.1 i) ^ 2 * Q (b i) (b i) ≤ C :=
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (sq_nonneg _) (ha_pos j).le)
      (Finset.mem_univ i)).trans (hQ_diag x.1 ▸ x.2.2)
  have hsq : ((Φ x i : ℚ)) ^ 2 ≤ (D : ℚ) ^ 2 * C / Q (b i) (b i) := by
    rw [hΦ_spec x i, mul_pow, le_div_iff₀ (ha_pos i), mul_assoc]
    exact mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
  have hceil := Int.le_ceil (max 0 ((D : ℚ) ^ 2 * C / Q (b i) (b i)))
  have hB1 : (1 : ℚ) ≤ (B i : ℚ) := by
    simp only [B]; push_cast; linarith [le_max_left (0 : ℚ) ((D : ℚ) ^ 2 * C / Q (b i) (b i))]
  have hB_ge : (D : ℚ) ^ 2 * C / Q (b i) (b i) ≤ (B i : ℚ) := by
    simp only [B]; push_cast; linarith [le_max_right (0 : ℚ) ((D : ℚ) ^ 2 * C / Q (b i) (b i))]
  have habs : |(Φ x i : ℚ)| ≤ (B i : ℚ) := by
    have : |(Φ x i : ℚ)| ^ 2 ≤ (B i : ℚ) ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (Φ x i : ℚ)]
  rw [abs_le] at habs; exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

/-- **Rosati-bounded endomorphism finiteness**: for any rationally polarized pure Hodge structure
`P` and f.g. `ℤ`-sublattice `L ≤ ratHodgeEndSubalgebra`, `{x ∈ L | P.rosatiTraceForm x x ≤ C}` is
finite. -/
theorem finite_rosati_bounded_endomorphisms {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : TauCeti.Hodge.HodgeStructure hℂ n}
    (P : TauCeti.Hodge.RatPolarization hℚ hℂ hs)
    {L : Submodule ℤ (TauCeti.Hodge.ratHodgeEndSubalgebra hℚ hℂ hs)} (hL : L.FG) (C : ℚ) :
    {x : TauCeti.Hodge.ratHodgeEndSubalgebra hℚ hℂ hs | x ∈ L ∧ P.rosatiTraceForm x x ≤ C}.Finite :=
  finite_posDef_quadratic_le_on_fg_intSubmodule P.rosatiTraceForm P.isSymm_rosatiTraceForm
    (fun _ hx ↦ P.rosatiTraceForm_self_pos hx) hL C

/-- **Zarhin transcendental endomorphism finiteness**: for any K3-type ample Hodge pairing `hA` and
f.g. `ℤ`-sublattice `L ≤ hA.transcendentalEndSubalgebra`, `{x ∈ L | rosatiTraceForm x x ≤ C}` is
finite. -/
theorem finite_zarhin_transcendental_bounded_endomorphisms {Vℤ Vℚ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : TauCeti.Hodge.HodgeStructure hℂ n}
    {Q : LinearMap.BilinForm ℚ Vℚ} {ℓ : Vℚ} {hn : n = 2 * (1 : ℤ)}
    (hA : PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    {L : Submodule ℤ hA.transcendentalEndSubalgebra} (hL : L.FG) (C : ℚ) :
    {x : hA.transcendentalEndSubalgebra |
      x ∈ L ∧ hA.transcendentalPolarization.rosatiTraceForm x x ≤ C}.Finite :=
  finite_rosati_bounded_endomorphisms hA.transcendentalPolarization hL C

section BoundedComplexPolarizations

open PaperLib.AlgebraicGeometry

private lemma hermitianMetric_im_sq_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H) (x y : V) :
    ((H x y).im) ^ 2 ≤ (H x x).re * (H y y).re := by
  have hquad (t : ℝ) : 0 ≤ (H x x).re + 2 * t * (H x y).im + t ^ 2 * (H y y).re := by
    have hnn := hH.self_re_nonneg (x + ((t : ℂ) * Complex.I) • y)
    rw [show H (x + ((t : ℂ) * Complex.I) • y) (x + ((t : ℂ) * Complex.I) • y) =
          H x x + ((t : ℂ) * Complex.I) * H y x + (star ((t : ℂ) * Complex.I)) * H x y +
          (((t : ℂ) * Complex.I) * star ((t : ℂ) * Complex.I)) * H y y by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          LinearMap.map_smulₛₗ, smul_eq_mul, starRingEnd_apply]; ring, ← hH.conj_symm y x] at hnn
    simp [hH.self_im_eq_zero] at hnn; linarith
  rcases eq_or_ne (H y y).re 0 with hy0 | hy0
  · simp [hH.self_re_eq_zero_iff.mp hy0]
  · have hy_pos : 0 < (H y y).re := lt_of_le_of_ne (hH.self_re_nonneg y) hy0.symm
    have hmul := mul_nonneg (hquad (-(H x y).im / (H y y).re)) hy_pos.le
    rw [show ((H x x).re + 2 * (-(H x y).im / (H y y).re) * (H x y).im +
        (-(H x y).im / (H y y).re) ^ 2 * (H y y).re) * (H y y).re =
        (H x x).re * (H y y).re - ((H x y).im) ^ 2 by field_simp [hy_pos.ne']; ring] at hmul
    linarith

private lemma finite_of_int_matrix_bound {T ι : Type*} [Finite ι] (Φ : T → ι → ι → ℤ)
    (hΦ_inj : Function.Injective Φ) (M : ℤ) (hM_nn : (0 : ℝ) ≤ (M : ℝ))
    (hbound : ∀ x i j, |(Φ x i j : ℝ)| ^ 2 ≤ (M : ℝ) ^ 2) : Finite T := by
  let _ := Fintype.ofFinite ι
  let box : Set (ι → ι → ℤ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-M) M
  have _ : Finite box :=
    Set.Finite.to_subtype (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M)
  refine Finite.of_injective (fun x ↦ (⟨Φ x, fun i _ j _ ↦ ?_⟩ : box))
    (fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h))
  have habs : |(Φ x i j : ℝ)| ≤ (M : ℝ) := by nlinarith [hbound x i j, abs_nonneg (Φ x i j : ℝ)]
  rw [abs_le] at habs; exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

/-- **Finiteness of `H₀`-bounded Hermitian polarizations on a fixed complex torus**:
for any complex torus `(V, Γ)` with reference Hermitian metric `H₀` and upper bound `C : ℝ`, there
are only finitely many quadratic-form-bounded Hermitian polarizations `H` on `(V, Γ)` satisfying
`(H v v).re ≤ C * (H₀ v v).re` for all `v : V`. -/
theorem finite_bounded_hermitianPolarizations {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H₀ : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH₀ : IsHermitianMetric H₀) (C : ℝ) :
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ |
      IsHermitianPolarization Γ H ∧ ∀ v : V, (H v v).re ≤ C * (H₀ v v).re}.Finite := by
  classical
  obtain ⟨ι, _, _, b, hb⟩ := ZLattice.exists_basis_span_eq ℝ Γ; let _ := Fintype.ofFinite ι
  let S₀ : ℝ := Finset.univ.sum fun i : ι ↦ (H₀ (b i) (b i)).re; let M : ℤ := ⌈max 0 C * S₀⌉ + 1
  let T := {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ |
    IsHermitianPolarization Γ H ∧ ∀ v : V, (H v v).re ≤ C * (H₀ v v).re}
  have hb_mem (i : ι) : b i ∈ Γ := hb ▸ Submodule.subset_span (Set.mem_range_self i)
  let Φ : T → (ι → ι → ℤ) := fun H i j ↦ (H.2.1.exists_int_im (hb_mem i) (hb_mem j)).choose
  have hΦ_spec (H : T) (i j : ι) : (H.1 (b i) (b j)).im = (Φ H i j : ℝ) :=
    (H.2.1.exists_int_im (hb_mem i) (hb_mem j)).choose_spec
  have hM_ge : max 0 C * S₀ ≤ (M : ℝ) := by
    have := Int.le_ceil (max 0 C * S₀); simp only [M]; push_cast; linarith
  have hS_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k _ ↦ hH₀.self_re_nonneg (b k)
  refine Set.finite_coe_iff.mp <| finite_of_int_matrix_bound Φ
    (fun H₁ H₂ h ↦ Subtype.ext <| hermitianImForm_injective <| b.ext fun i ↦ b.ext fun j ↦ by
      simp only [hermitianImForm_apply, hΦ_spec, congrFun (congrFun h i) j])
    M (by nlinarith [le_max_left (0 : ℝ) C]) fun H i j ↦ by
      have hle (k : ι) : (H.1 (b k) (b k)).re ≤ max 0 C * S₀ := (H.2.2 (b k)).trans <|
        (mul_le_mul_of_nonneg_right (le_max_right 0 C) (hH₀.self_re_nonneg _)).trans <|
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ ↦ hH₀.self_re_nonneg (b l))
            (Finset.mem_univ k)) (le_max_left 0 C)
      rw [sq_abs, ← hΦ_spec H i j]
      have := hermitianMetric_im_sq_le H.2.1.isHermitianMetric (b i) (b j)
      nlinarith [hle i, hle j, H.2.1.isHermitianMetric.self_re_nonneg (b i),
        H.2.1.isHermitianMetric.self_re_nonneg (b j)]

end BoundedComplexPolarizations

/-- **Finiteness of bounded-index isogeny sublattices**: any finitely generated `ℤ`-module `Γ`
admits only finitely many submodules `Λ ≤ Γ` of finite index `1 ≤ [Γ : Λ] ≤ D`. -/
theorem finite_submodules_bounded_index {Γ : Type*} [AddCommGroup Γ] [Module.Finite ℤ Γ] (D : ℕ) :
    {Λ : Submodule ℤ Γ | 1 ≤ Nat.card (Γ ⧸ Λ) ∧ Nat.card (Γ ⧸ Λ) ≤ D}.Finite := by
  have hfixed (d : ℕ) (hd : 1 ≤ d) : {Λ : Submodule ℤ Γ | Nat.card (Γ ⧸ Λ) = d}.Finite := by
    let I : Submodule ℤ Γ := LinearMap.range ((d : ℤ) • (LinearMap.id : Γ →ₗ[ℤ] Γ))
    have hI_le (Λ : Submodule ℤ Γ) (hcard : Nat.card (Γ ⧸ Λ) = d) : I ≤ Λ := by
      have _ : Finite (Γ ⧸ Λ) := Nat.finite_of_card_ne_zero (by omega)
      let _ : Fintype (Γ ⧸ Λ) := Fintype.ofFinite _
      rintro _ ⟨x, rfl⟩; change (d : ℤ) • x ∈ Λ
      rw [← Submodule.Quotient.mk_eq_zero Λ, Submodule.Quotient.mk_smul, natCast_zsmul,
        ← show Fintype.card (Γ ⧸ Λ) = d by rw [← Nat.card_eq_fintype_card, hcard]]
      exact card_nsmul_eq_zero
    have hfinQ : Finite (Γ ⧸ I) := by
      obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ Γ).FG)
      have _ : NeZero d := ⟨by omega⟩
      exact Finite.of_surjective (fun c : S → ZMod d ↦
          (Submodule.Quotient.mk (∑ s : S, ((c s).val : ℤ) • (s : Γ)) : Γ ⧸ I)) fun q ↦ by
        induction q using Quotient.inductionOn with | _ x =>
        obtain ⟨g, -, hg⟩ :=
          Submodule.mem_span_finset.mp (hS.symm ▸ trivial : x ∈ Submodule.span ℤ S)
        refine ⟨fun s ↦ (g s.1 : ZMod d), ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, ← hg, ← Finset.sum_coe_sort S (fun y ↦ g y • y),
          ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem I fun s _ ↦ ?_; rw [← sub_smul]
        obtain ⟨k, hk⟩ : (d : ℤ) ∣ (((g s.1 : ZMod d).val : ℤ) - g s.1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        exact ⟨k • (s : Γ), by change (d : ℤ) • (k • (s : Γ)) = _; rw [← mul_smul, ← hk]⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective
      (fun Λ : {Λ : Submodule ℤ Γ | Nat.card (Γ ⧸ Λ) = d} ↦
        (Λ.1.map (Submodule.mkQ I) : Set (Γ ⧸ I))) fun Λ₁ Λ₂ h ↦ Subtype.ext <| by
      have hc (Λ : {Λ : Submodule ℤ Γ | Nat.card (Γ ⧸ Λ) = d}) :
          (Λ.1.map (Submodule.mkQ I)).comap (Submodule.mkQ I) = Λ.1 := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr (hI_le Λ.1 Λ.2)]
      rw [← hc Λ₁, ← hc Λ₂, SetLike.coe_injective h])
  exact ((Finset.finite_toSet (Finset.Icc 1 D)).biUnion fun d hd ↦
    hfixed d (Finset.mem_Icc.mp hd).1).subset fun Λ ⟨h1, h2⟩ ↦
      Set.mem_biUnion (Finset.mem_Icc.mpr ⟨h1, h2⟩) rfl

/-- **Isogeny-factor multiplicity cancellation for `(A × A^∨)^4`**: multiplication by `8` on formal
`ℕ`-linear combinations of simple isogeny factors is injective. -/
theorem isogenyFactor_cancel_eight {ι : Type*} {μ₁ μ₂ : ι →₀ ℕ} (h : 8 • μ₁ = 8 • μ₂) :
    μ₁ = μ₂ := by
  ext i; have hi := DFunLike.congr_fun h i; simp at hi; omega

private lemma isDiscrete_and_isZLattice_of_finite_index_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Γ Λ : Submodule ℤ V} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (hle : Λ ≤ Γ) (hpos : 1 ≤ Nat.card (Γ ⧸ Λ.comap Γ.subtype)) :
    ∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ := by
  have hdisc : DiscreteTopology Λ := discreteTopology_iff_forall_isOpen.mpr fun s ↦ by
    let f : Λ → Γ := fun x ↦ ⟨x.1, hle x.2⟩
    have hpre : f ⁻¹' (f '' s) = s :=
      Set.preimage_image_eq s fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Γ → V) h)
    exact hpre ▸ (isOpen_discrete (f '' s)).preimage (continuous_subtype_val.subtype_mk _)
  have _ : Finite (Γ ⧸ Λ.comap Γ.subtype) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (Γ ⧸ Λ.comap Γ.subtype) := Fintype.ofFinite _
  let d : ℕ := Fintype.card (Γ ⧸ Λ.comap Γ.subtype)
  have hd_pos : 0 < d := by dsimp only [d]; rw [← Nat.card_eq_fintype_card]; omega
  refine ⟨hdisc, ⟨eq_top_iff.mpr <| by
    rw [← IsZLattice.span_top (K := ℝ) (L := Γ), Submodule.span_le]; intro γ hγ
    have hd_mem : (d : ℤ) • γ ∈ Λ := by
      have h0 : d • (Submodule.Quotient.mk ⟨γ, hγ⟩ : Γ ⧸ Λ.comap Γ.subtype) = 0 :=
        card_nsmul_eq_zero
      rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
      simpa [Submodule.mem_comap] using h0
    rw [show γ = (d : ℝ)⁻¹ • ((d : ℤ) • γ) by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_natCast,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hd_mem)⟩⟩

private lemma finite_bounded_complexTorusEnd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H₀ : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH₀ : IsHermitianPolarization Γ H₀) (C : ℝ) :
    {φ : ComplexTorusEnd Γ | ∀ v : V, (H₀ (analyticRep Γ φ v) (analyticRep Γ φ v)).re ≤
      C * (H₀ v v).re}.Finite := by
  classical
  obtain ⟨ι, _, _, b, hb⟩ := ZLattice.exists_basis_span_eq ℝ Γ; let _ := Fintype.ofFinite ι
  have hb_mem (i : ι) : b i ∈ Γ := hb ▸ Submodule.subset_span (Set.mem_range_self i)
  let S₀ : ℝ := Finset.univ.sum fun i : ι ↦ (H₀ (b i) (b i)).re
  let M : ℤ := ⌈max 1 (max 0 C) * S₀⌉ + 1
  let T := {φ : ComplexTorusEnd Γ | ∀ v : V,
    (H₀ (analyticRep Γ φ v) (analyticRep Γ φ v)).re ≤ C * (H₀ v v).re}
  let Φ : T → (ι → ι → ℤ) := fun φ i j ↦
    (hH₀.exists_int_im (φ.1.liftLinearMap_mem_comap (hb_mem i)) (hb_mem j)).choose
  have hΦ_spec (φ : T) (i j : ι) : (H₀ (analyticRep Γ φ.1 (b i)) (b j)).im = (Φ φ i j : ℝ) :=
    (hH₀.exists_int_im (φ.1.liftLinearMap_mem_comap (hb_mem i)) (hb_mem j)).choose_spec
  have hS_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k _ ↦ hH₀.isHermitianMetric.self_re_nonneg (b k)
  have hM_ge : max 1 (max 0 C) * S₀ ≤ (M : ℝ) := by
    have := Int.le_ceil (max 1 (max 0 C) * S₀); simp only [M]; push_cast; linarith
  refine Set.finite_coe_iff.mp <| finite_of_int_matrix_bound Φ
    (fun φ₁ φ₂ h ↦ Subtype.ext <| analyticRep_injective Γ <| LinearMap.ext fun v ↦
      DFunLike.congr_fun (b.ext fun i ↦ sub_eq_zero.mp <|
        hH₀.isHermitianMetric.nondegenerate_hermitianImForm.1 _ fun w ↦
          DFunLike.congr_fun (b.ext fun j ↦ by
            simp only [hermitianImForm_apply, map_sub, LinearMap.sub_apply, hΦ_spec,
              congrFun (congrFun h i) j, sub_self, LinearMap.zero_apply] :
            hermitianImForm H₀ (analyticRep Γ φ₁.1 (b i) - analyticRep Γ φ₂.1 (b i)) = 0) w :
        (analyticRep Γ φ₁.1).restrictScalars ℝ = (analyticRep Γ φ₂.1).restrictScalars ℝ) v)
    M (by nlinarith [le_max_left (1 : ℝ) (max 0 C)]) fun φ i j ↦ by
      have hle (k : ι) : (H₀ (b k) (b k)).re ≤ S₀ := Finset.single_le_sum
        (fun l _ ↦ hH₀.isHermitianMetric.self_re_nonneg (b l)) (Finset.mem_univ k)
      have hC : C ≤ max 1 (max 0 C) := (le_max_right 0 C).trans (le_max_right 1 _)
      have h1 : (H₀ (analyticRep Γ φ.1 (b i)) (analyticRep Γ φ.1 (b i))).re ≤ (M : ℝ) := by
        nlinarith [φ.2 (b i), hle i, hH₀.isHermitianMetric.self_re_nonneg (b i),
          le_max_left (1 : ℝ) (max 0 C)]
      have h2 : (H₀ (b j) (b j)).re ≤ (M : ℝ) := by nlinarith [hle j, le_max_left (1 : ℝ) (max 0 C)]
      rw [sq_abs, ← hΦ_spec φ i j]
      have := hermitianMetric_im_sq_le hH₀.isHermitianMetric (analyticRep Γ φ.1 (b i)) (b j)
      nlinarith [hH₀.isHermitianMetric.self_re_nonneg (analyticRep Γ φ.1 (b i)),
        hH₀.isHermitianMetric.self_re_nonneg (b j)]

/-- **Zarhin–Faltings Polarization, Endomorphism, and Uniform 8-Fold Principalization Finiteness
(Zarhin 1974; Faltings 1983, §§2–3)**: for any polarized complex abelian variety `(V / Γ, H₀)`,
metric bound `C : ℝ`, and index bound `D : ℕ`, the sets of bounded-index sublattices `S_Λ`,
bounded polarizations `S_pol`, and bounded-norm endomorphisms of `V / Γ` are all finite, and a
**single uniform** pair `(m, M)` (`1 ≤ m`, `Mᵀ * M = M * Mᵀ = (m - 1) • 1`) principalizes every
`(Λ, H) ∈ S_pol` simultaneously on `(V/Λ × (V/Λ)^∨)^4`, yielding finitely many Zarhin 8-fold PPAVs.
-/
theorem zarhin_faltings_polarization_finiteness {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {H₀ : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH₀ : IsHermitianPolarization Γ H₀)
    (C : ℝ) (D : ℕ) :
    let S_Λ : Set (Submodule ℤ V) :=
      {Λ | Λ ≤ Γ ∧ 1 ≤ Nat.card (Γ ⧸ Λ.comap Γ.subtype) ∧ Nat.card (Γ ⧸ Λ.comap Γ.subtype) ≤ D}
    let S_pol : Set (Submodule ℤ V × (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)) :=
      {p | p.1 ∈ S_Λ ∧ IsHermitianPolarization p.1 p.2 ∧ ∀ v : V, (p.2 v v).re ≤ C * (H₀ v v).re}
    S_Λ.Finite ∧ S_pol.Finite ∧
      {φ : ComplexTorusEnd Γ | ∀ v : V,
        (H₀ (analyticRep Γ φ v) (analyticRep Γ φ v)).re ≤ C * (H₀ v v).re}.Finite ∧
      ∃ (m : ℕ) (M : Matrix (Fin 4) (Fin 4) ℤ), 1 ≤ m ∧
        Mᵀ * M = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
        M * Mᵀ = ((m - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
        (∀ (Λ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hp : (Λ, H) ∈ S_pol),
          ∃ (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
            (hP : IsPrincipalPolarization (zarhinProdLattice Λ)
              (zarhinHermitianForm H hp.2.1.isHermitianMetric m M)),
            Function.Bijective (polarizationTorusHom (zarhinProdLattice Λ)
              (zarhinHermitianForm H hp.2.1.isHermitianMetric m M) hP.isHermitianPolarization)) ∧
        {z : Submodule ℤ (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) ×
            ((Fin 4 → (V × (V →L⋆[ℂ] ℂ))) →ₗ[ℂ] (Fin 4 → (V × (V →L⋆[ℂ] ℂ))) →ₗ⋆[ℂ] ℂ) |
          ∃ (Λ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hp : (Λ, H) ∈ S_pol),
            z = (zarhinProdLattice Λ,
              zarhinHermitianForm H hp.2.1.isHermitianMetric m M)}.Finite := by
  classical
  intro S_Λ S_pol; have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have hSΛ_fin : S_Λ.Finite := ((finite_submodules_bounded_index (Γ := Γ) D).image _).subset
    fun Λ ⟨hle, h1, h2⟩ ↦ ⟨Λ.comap Γ.subtype, ⟨h1, h2⟩,
      Submodule.map_comap_eq_self (by simpa using hle)⟩
  have hSpol_fin : S_pol.Finite := by
    rw [show S_pol = ⋃ Λ ∈ S_Λ, (Prod.mk Λ) '' {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ |
        IsHermitianPolarization Λ H ∧ ∀ v : V, (H v v).re ≤ C * (H₀ v v).re} by
      ext ⟨Λ, H⟩; simp only [S_pol, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
        Prod.mk.injEq, exists_prop]
      exact ⟨fun ⟨hΛ, hH, hb⟩ ↦ ⟨Λ, hΛ, H, ⟨hH, hb⟩, rfl, rfl⟩,
        fun ⟨_, hΛ', _, ⟨hH', hb'⟩, h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨hΛ', hH', hb'⟩⟩]
    refine hSΛ_fin.biUnion fun Λ hΛ ↦ ?_
    obtain ⟨hdisc, hlat⟩ := isDiscrete_and_isZLattice_of_finite_index_le hΛ.1 hΛ.2.1
    have : DiscreteTopology Λ := hdisc; have : IsZLattice ℝ Λ := hlat
    exact (finite_bounded_hermitianPolarizations Λ hH₀.isHermitianMetric C).image _
  have hexp : ∀ p : S_pol, ∃ m : ℕ, 1 ≤ m ∧
      ∀ w ∈ polarizationDualLattice p.1.1 p.1.2, (m : ℤ) • w ∈ p.1.1 := fun ⟨⟨Λ, H⟩, hp⟩ ↦ by
    obtain ⟨hdisc, hlat⟩ := isDiscrete_and_isZLattice_of_finite_index_le hp.1.1 hp.1.2.1
    have : DiscreteTopology Λ := hdisc; have : IsZLattice ℝ Λ := hlat
    exact exists_pos_smul_polarizationDualLattice_le hp.2.1
  choose mp hmp_pos hmp_le using hexp; have _ : Fintype S_pol := hSpol_fin.fintype
  let m : ℕ := ∏ p : S_pol, mp p
  have hm_pos : 1 ≤ m := Finset.one_le_prod fun p _ ↦ hmp_pos p
  obtain ⟨M, hMTM, hMMT⟩ := exists_zarhinQuatMatrix_of_pos hm_pos
  refine ⟨hSΛ_fin, hSpol_fin, finite_bounded_complexTorusEnd Γ hH₀ C, m, M, hm_pos, hMTM, hMMT,
    fun Λ H hp ↦ ?_, (Set.finite_range fun p : S_pol ↦ (zarhinProdLattice p.1.1,
      zarhinHermitianForm p.1.2 p.2.2.1.isHermitianMetric m M)).subset fun _ ⟨Λ, H, hp, hz⟩ ↦
        ⟨⟨(Λ, H), hp⟩, hz.symm⟩⟩
  obtain ⟨hdisc, hlat⟩ := isDiscrete_and_isZLattice_of_finite_index_le hp.1.1 hp.1.2.1
  have : DiscreteTopology Λ := hdisc; have : IsZLattice ℝ Λ := hlat
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mp (Finset.mem_univ (⟨(Λ, H), hp⟩ : S_pol))
  have hP := isPrincipalPolarization_zarhinHermitianForm hp.2.1 hm_pos (fun w hw ↦ by
    dsimp only [m]; rw [hk, Nat.cast_mul, mul_comm, mul_smul]
    exact Λ.smul_mem (k : ℤ) (hmp_le ⟨(Λ, H), hp⟩ w hw)) hMTM hMMT
  exact ⟨hdisc, hlat, hP,
    (bijective_polarizationTorusHom_iff_isPrincipalPolarization hP.isHermitianPolarization).mpr hP⟩

end RosatiAndPolarizationFiniteness

/-! ### 5. Non-vacuity ground witnesses and drop-one sharpness checks -/

section WitnessesAndSharpness

open PaperLib.AlgebraicGeometry
open PaperLib.Geometry.Complex (gaussianLattice)
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

/-- Concrete `g = 1, 2` Zarhin principalization witnesses (`2 • complexStdHermitian` non-principal,
`(1, 3)` diagonal on `gaussianPiLattice 2`), `Y² = X³ - X` over `ℚ` non-braiding block witness,
`gaussianLattice` Zarhin–Faltings finiteness, and unbounded-`C` / singular-block sharpness. -/
example (C : ℝ) (D : ℕ) :
    let H1 := (2 : ℂ) • complexStdHermitian
    IsHermitianPolarization gaussianLattice H1 ∧ ¬ IsPrincipalPolarization gaussianLattice H1 ∧
      (∃ ℋ, ∃ hP : IsPrincipalPolarization (zarhinProdLattice gaussianLattice) ℋ,
        Function.Bijective (polarizationTorusHom (zarhinProdLattice gaussianLattice) ℋ
          hP.isHermitianPolarization)) ∧
      (∃ ℋ, ∃ hP : IsPrincipalPolarization (zarhinProdLattice (gaussianPiLattice 2)) ℋ,
        Function.Bijective (polarizationTorusHom (zarhinProdLattice (gaussianPiLattice 2)) ℋ
          hP.isHermitianPolarization)) ∧
      (∃ (E : TauCeti.AlgebraicGeometry.AbelianVariety ℚ) (M : Matrix (Fin 4) (Fin 4) ℤ),
        Mᵀ * M = (3 : ℤ) • 1 ∧
        prod.lift (prod.snd (fourProd E) (fourProd E)) (prod.fst (fourProd E) (fourProd E)) ≫
          prod.fst (fourProd E) (fourProd E) ≠
          (prod.fst (fourProd E) (fourProd E) ≫ fourProdMap (mulBy E 2)) *
          (prod.snd (fourProd E) (fourProd E) ≫ fourProdMatrixHom E M)) ∧
      {Λ : Submodule ℤ ℂ | Λ ≤ gaussianLattice ∧
        1 ≤ Nat.card (gaussianLattice ⧸ Λ.comap gaussianLattice.subtype) ∧
        Nat.card (gaussianLattice ⧸ Λ.comap gaussianLattice.subtype) ≤ D}.Finite ∧
      {H : ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ | IsHermitianPolarization gaussianLattice H}.Infinite ∧
      (zarhinBlockMatrix 1 1 (zarhinQuatMatrix 1 0 0 0)).det = 0 := by
  intro H1
  let H2 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ⋆[ℂ] ℂ :=
    { toFun := fun u ↦ { toFun := fun v ↦ u 0 * star (v 0) + 3 * (u 1 * star (v 1))
                         map_add' := fun _ _ ↦ by simp; ring
                         map_smul' := fun _ _ ↦ by simp [star_mul']; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  have hc := isPrincipalPolarization_complexStdHermitian_gaussianLattice.isHermitianPolarization
  have hsmul (n : ℕ) :
      IsHermitianPolarization gaussianLattice (((n + 1 : ℕ) : ℂ) • complexStdHermitian) := by
    rw [isHermitianPolarization_iff, isHermitianMetric_iff]
    refine ⟨⟨fun x y ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, star_mul', star_natCast,
          hc.isHermitianMetric.conj_symm],
      fun x hx ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.natCast_re,
          Complex.natCast_im, zero_mul, sub_zero]
        exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (hc.isHermitianMetric.self_re_pos hx)⟩,
      fun x hx y hy ↦ let ⟨k, hk⟩ := hc.exists_int_im hx hy; ⟨((n + 1 : ℕ) : ℤ) * k, by
        simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_im, Complex.natCast_re,
          Complex.natCast_im, zero_mul, add_zero, hk]; push_cast; ring⟩⟩
  have h1 : IsHermitianPolarization gaussianLattice H1 := by simpa [H1] using hsmul 1
  have hnot : ¬ IsPrincipalPolarization gaussianLattice H1 := by
    rw [isPrincipalPolarization_iff_polarizationDualLattice_eq]; rintro ⟨_, heq⟩
    obtain ⟨ι, _, _, b, hb⟩ := ZLattice.exists_basis_span_eq ℝ gaussianLattice
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h
      exact one_ne_zero (by rw [← b.sum_repr (1 : ℂ)]; simp)
    have hhalf : ((1 / 2 : ℝ) : ℂ) • b i ∈ polarizationDualLattice gaussianLattice H1 := by
      rw [mem_polarizationDualLattice_iff]; intro γ hγ
      obtain ⟨m, hm⟩ := hc.exists_int_im (hb ▸ Submodule.subset_span (Set.mem_range_self i)) hγ
      exact ⟨m, by rw [show H1 (((1 / 2 : ℝ) : ℂ) • b i) γ = complexStdHermitian (b i) γ by
        simp [H1, complexStdHermitian_apply]; ring, hm]⟩
    rw [heq, ← hb, b.mem_span_iff_repr_mem ℤ] at hhalf; obtain ⟨n, hn⟩ := hhalf i
    rw [show b.repr (((1 / 2 : ℝ) : ℂ) • b i) i = 1 / 2 by
      rw [show ((1 / 2 : ℝ) : ℂ) • b i = (1 / 2 : ℝ) • b i from rfl, map_smul, b.repr_self]; simp,
      eq_intCast] at hn
    have : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = 1)
    omega
  have hH2 : IsHermitianPolarization (gaussianPiLattice 2) H2 := by
    rw [isHermitianPolarization_iff, isHermitianMetric_iff]
    refine ⟨⟨fun u v ↦ by simp [H2, mul_comm], fun u hu ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
    · have hnn (i : Fin 2) : 0 ≤ (u i * star (u i)).re := by
        simpa [Complex.mul_conj] using Complex.normSq_nonneg (u i)
      have hre : (H2 u u).re = (u 0 * star (u 0)).re + 3 * (u 1 * star (u 1)).re := by
        change (u 0 * star (u 0) + 3 * (u 1 * star (u 1))).re = _; simp
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hu (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
      rw [hre]; rcases hne with h0 | h1
      · linarith [hnn 1, show 0 < (u 0 * star (u 0)).re by
          simpa [Complex.mul_conj] using Complex.normSq_pos.mpr h0]
      · linarith [hnn 0, show 0 < (u 1 * star (u 1)).re by
          simpa [Complex.mul_conj] using Complex.normSq_pos.mpr h1]
    · obtain ⟨m0, hm0⟩ := hc.exists_int_im (mem_gaussianPiLattice_iff.mp hu 0)
        (mem_gaussianPiLattice_iff.mp hv 0)
      obtain ⟨m1, hm1⟩ := hc.exists_int_im (mem_gaussianPiLattice_iff.mp hu 1)
        (mem_gaussianPiLattice_iff.mp hv 1)
      simp only [complexStdHermitian_apply] at hm0 hm1
      exact ⟨m0 + 3 * m1, by
        simp only [H2, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_im, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, hm0, hm1]; push_cast; ring⟩
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hW : W.IsElliptic := ⟨Ne.isUnit <| by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩
  let E : TauCeti.AlgebraicGeometry.AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hisog2 : IsIsogeny (mulBy E 2) :=
    @isIsogeny_mulBy_toAbelianVariety ℚ _ W hW 2 (by norm_num)
  have hne1 : mulBy E 2 ≠ 1 := fun h1 ↦ (by
    rw [isIsogeny_mulBy_zero_iff, @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW]
    exact one_ne_zero : ¬ IsIsogeny (mulBy E 0)) ((by rw [mulBy_eq_zpow]; simp : mulBy E 0 = 1) ▸
      h1 ▸ hisog2)
  obtain ⟨M, _, hMTM, _, _⟩ := zarhin_exists_powFour_iso hisog2
  rw [@degree_mulBy_toAbelianVariety ℚ _ W hW 2 (by norm_num)] at hMTM
  exact ⟨h1, hnot, zarhin_principal_polarization_trick h1, zarhin_principal_polarization_trick hH2,
    ⟨E, M, by simpa using hMTM, braiding_not_zarhinBlock_of_ne_one hne1 M⟩,
    (zarhin_faltings_polarization_finiteness gaussianLattice hc C D).1,
    Set.infinite_of_injective_forall_mem (fun m n hmn ↦ by
      simpa [complexStdHermitian_apply] using
        congrArg (fun H : ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ ↦ (H 1 1).re) hmn) hsmul,
    by rw [zarhinBlockMatrix_def, one_smul, Matrix.det_fromBlocks_one₁₁,
         zarhinQuatMatrix_transpose_mul]; norm_num [Matrix.det_zero]⟩

end WitnessesAndSharpness

end PaperLib.AlgebraicGeometry.AbelianVariety
