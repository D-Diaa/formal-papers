/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanWeightLift
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Archimedean Borel Weight Characters, Regular $C$-Algebraic Rigidity, and Isobaric Block Weights

Algebraic theory of archimedean Borel highest-weight characters, regular $C$-algebraic
conjugate-self-dual weights, Clozel shift parity, and endoscopic / isobaric block weight
compatibility over CM number fields (Clozel 1990, §§1–3; Harris–Taylor 2001, Ch. III;
Labesse 2011, §§3–5):

1. **Borel weight characters, diagonal tori, and reversal-negation duality**:
   diagonal torus embedding `diagToBorel`, holomorphic Borel character `borelAlgWeightChar`,
   Cartan–Weyl involution `borelCartanWeylEquiv` ($b \mapsto w_0 (b^{-1})^{\mathsf{T}} w_0^{-1}$
   with $w_0 = \mathrm{permutationGL}(\mathrm{Fin.revPerm})$), reversal-negation duality,
   determinantal scalar-shift covariance, unipotent invariance, and character-group uniqueness.
2. **Regular $C$-algebraic rigidity, odd-rank center vanishing, and Clozel shift parity**:
   bijective doubled Harish-Chandra characterization (`weightOfHarishChandraDoubledParam`),
   strict antitone separation ($2 \mu_\tau(j) + 2 \le 2 \mu_\tau(i)$), conjugate-paired parameter
   sum vanishing, odd-rank self-conjugate center vanishing, and Clozel shift parity
   $(n - m) / 2 \in \mathbb{Z} \iff m \equiv n \pmod 2$.
3. **Endoscopic and isobaric block weight compatibility**:
   `shiftedBlockHarishChandraParam`, `IsIsobaricBlockWeightCompatible`, and
   `IsBinaryEndoscopicWeightCompatible`, proving Clozel parity forcing, cross-block disjointness,
   parameter sum preservation, and unique regular $C$-algebraic assembly under block duality
   permutations $\sigma \in S_r$.
4. **Concrete realizations and sharpness counterexamples**:
   zero weight at all ranks, CM-type signs `exists_cmTypeSign`, asymmetric strictly decreasing
   regular $C$-algebraic weights for all ranks $n \ge 1$ (specialized to $n = 2, 3, 4$ and
   $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$), and sharpness counterexamples for
   antitonicity, CM-conjugation symmetry, and the $\mathrm{U}(2) \times \mathrm{U}(1)
   \hookrightarrow \mathrm{U}(3)$ parity obstruction $(3 - 2) / 2 \notin \mathbb{Z}$.

## Main definitions

- `diagToBorel`, `borelAlgWeightChar`, `borelCartanWeylEquiv`, `weightOfHarishChandraDoubledParam`,
  `shiftedBlockHarishChandraParam`, `IsIsobaricBlockWeightCompatible`,
  `IsBinaryEndoscopicWeightCompatible`

## Main results

- `det_eq_prod_borelDiagUnit`, `borelWeightChar_diagToBorel`, `borelWeightChar_of_unitriangular`,
  `borelAlgWeightChar_add_const`, `borelAlgWeightChar_rev_neg`, `borelWeightChar_rev_neg`,
  `borelWeightChar_rev_neg_diagToBorel`, `borelWeightChar_add_const`, `borelWeightChar_eq_iff`
- `harishChandraDoubledParam_add_two_le_of_lt`,
  `strictAnti_harishChandraDoubledParam_iff_antitone`,
  `isRegularCAlgebraicWeight_iff_harishChandraDoubledParam`,
  `isRegularCAlgebraicWeight_weightOfHarishChandraDoubledParam`,
  `sum_harishChandraDoubledParam_add_conj`, `middle_weight_eq_zero_of_selfConj`,
  `harishChandraDoubledParam_modEq_two`, `clozelHalfShift_mem_range_intCast_iff`
- `blockShift_modEq_of_isIsobaricBlockWeightCompatible`,
  `existsUnique_regularCAlgebraicWeight_of_isobaricBlocks`,
  `existsUnique_regularCAlgebraicWeight_of_binaryEndoscopicSplit`,
  `existsUnique_regularCAlgebraicWeight_of_dualPairSplit`
- `isRegularCAlgebraicWeight_zero`, `isCMField_cyclotomicField_four`, `exists_cmTypeSign`,
  `exists_asymmetric_strictAnti_regularCAlgebraicWeight`,
  `exists_asymmetric_strictAnti_regularCAlgebraicWeight_gaussianRat`,
  `exists_not_antitone_harishChandra_collision_rankTwo`,
  `exists_antitone_not_conjNegation_harishChandra`, `clozelHalfShift_three_two_not_int`,
  `not_untwisted_binaryEndoscopicWeightCompatible_two_one`,
  `exists_twisted_binaryEndoscopicWeightCompatible_two_one`

## References

- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*,
  Perspectives in Mathematics **10**, Academic Press (1990), §§1–3, 77–159.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies **151**, Princeton University Press (2001),
  ISBN 978-0-691-09090-0, Ch. III.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336**, SMF (2011),
  ISBN 978-2-85629-304-1, §§3–5.
- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*,
  Annals of Mathematics Studies **123**, Princeton University Press (1990),
  ISBN 978-0-691-08587-6, §4.6 and §11.

## Tags

Borel weight character, regular C-algebraic weight, Harish-Chandra parameter, Clozel shift parity,
isobaric decomposition, endoscopic weight compatibility, CM field
-/

public noncomputable section

open Complex NumberField
open scoped BigOperators ComplexConjugate Matrix MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Borel Weight Characters, Diagonal Tori, and Reversal-Negation Duality -/

section BorelCharacterDuality

private lemma starRingEnd_comp_involutive {E : Type*} [Field E] (τ : E →+* ℂ) :
    (starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ) = τ := by
  ext x; exact star_star (τ x)

private lemma coe_prod_units {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → Rˣ) :
    ((∏ k : Fin n, f k : Rˣ) : R) = ∏ k : Fin n, (f k : R) :=
  map_prod (Units.coeHom R) f Finset.univ

private lemma revPerm_inv {n : ℕ} : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
  inv_eq_of_mul_eq_one_right (Equiv.ext fun k ↦ Fin.rev_rev k)

private lemma permutationGL_revPerm_inv (n : ℕ) (R : Type*) [CommRing R] :
    (TauCeti.permutationGL (k := R) (Fin.revPerm (n := n)))⁻¹ =
      TauCeti.permutationGL (k := R) Fin.revPerm := by
  rw [← map_inv, revPerm_inv]

/-- For any upper-triangular matrix `b ∈ B_n(R)`, its determinant unit equals
`∏ k, borelDiagUnit k b`. -/
theorem det_eq_prod_borelDiagUnit {n : ℕ} {R : Type*} [CommRing R]
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    Matrix.GeneralLinearGroup.det b.1 = ∏ k : Fin n, borelDiagUnit k b := by
  apply Units.ext
  have htri : b.1.val.IsUpperTriangular := mem_borel_iff_isUpperTriangular.mp b.2
  change b.1.val.det = ((∏ k : Fin n, borelDiagUnit k b : Rˣ) : R)
  rw [Matrix.det_of_isUpperTriangular htri, coe_prod_units]
  exact Finset.prod_congr rfl fun k _ ↦ (coe_borelDiagUnit k b).symm

/-- Diagonal torus group homomorphism `(Fin n → Rˣ) →* B_n(R)` embedding `TauCeti.diagGL t` into
the upper-triangular Borel subgroup. -/
def diagToBorel (n : ℕ) (R : Type*) [CommRing R] :
    (Fin n → Rˣ) →* AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R where
  toFun t := ⟨TauCeti.diagGL t, by
    rw [mem_borel_iff_isUpperTriangular, TauCeti.diagGL_coe]
    exact fun _ _ hji ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hji)⟩
  map_one' := Subtype.ext (map_one TauCeti.diagGL)
  map_mul' t₁ t₂ := Subtype.ext (map_mul TauCeti.diagGL t₁ t₂)

@[simp]
theorem coe_diagToBorel {n : ℕ} {R : Type*} [CommRing R] (t : Fin n → Rˣ) :
    (diagToBorel n R t).1 = TauCeti.diagGL t := by rfl

@[simp]
theorem borelDiagUnit_diagToBorel {n : ℕ} {R : Type*} [CommRing R]
    (k : Fin n) (t : Fin n → Rˣ) :
    borelDiagUnit k (diagToBorel n R t) = t k := by
  apply Units.ext
  rw [coe_borelDiagUnit, coe_diagToBorel, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]

/-- Injectivity of the diagonal torus embedding `diagToBorel n R`. -/
theorem diagToBorel_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (diagToBorel n R) := fun _ _ h ↦
  TauCeti.diagGL_injective (congrArg Subtype.val h)

/-- Compatibility of `compactTorusToBorel n` with `diagToBorel n ℂ`. -/
theorem compactTorusToBorel_eq_diagToBorel {n : ℕ} (z : Fin n → Circle) :
    compactTorusToBorel n z = diagToBorel n ℂ (fun k ↦ Circle.toUnits (z k)) := by
  apply Subtype.ext; apply Units.ext
  rw [coe_compactTorusToBorel, compactUnitaryTorus_val, coe_diagToBorel, TauCeti.diagGL_coe]; rfl

/-- Exact evaluation of `borelWeightChar a τ` on diagonal matrices
`diagToBorel n ℂ t`. -/
theorem borelWeightChar_diagToBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (t : Fin n → ℂˣ) :
    borelWeightChar a τ (diagToBorel n ℂ t) =
      ∏ k : Fin n,
        t k ^ (-a τ k) *
          (Units.map (starRingEnd ℂ).toMonoidHom (t k)) ^
            (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) := by
  rw [borelWeightChar_eq_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [borelDiagUnit_diagToBorel]

/-- Multiplicativity of `borelWeightChar` on upper-triangular matrices. -/
theorem borelWeightChar_mul {E : Type*} [Field E] {n : ℕ} (a : (E →+* ℂ) → Fin n → ℤ)
    (τ : E →+* ℂ) (b₁ b₂ : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelWeightChar a τ (b₁ * b₂) =
      borelWeightChar a τ b₁ * borelWeightChar a τ b₂ :=
  map_mul (borelWeightChar a τ) b₁ b₂

/-- `borelWeightChar a τ` depends solely on the diagonal entries of
$b \in B_n(\mathbb{C})$. -/
theorem borelWeightChar_eq_of_diag_eq {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {b₁ b₂ : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hdiag : ∀ k : Fin n, b₁.1.val k k = b₂.1.val k k) :
    borelWeightChar a τ b₁ = borelWeightChar a τ b₂ := by
  rw [borelWeightChar_eq_prod, borelWeightChar_eq_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [show borelDiagUnit k b₁ = borelDiagUnit k b₂ from
      Units.ext (by rw [coe_borelDiagUnit, coe_borelDiagUnit]; exact hdiag k)]

/-- Unipotent invariance: `borelWeightChar a τ` is trivial on upper unitriangular
matrices ($b_{k, k} = 1$). -/
theorem borelWeightChar_of_unitriangular {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : ∀ k : Fin n, b.1.val k k = 1) :
    borelWeightChar a τ b = 1 := by
  rw [borelWeightChar_eq_of_diag_eq a τ (b₁ := b) (b₂ := 1)
    fun k ↦ by rw [hb k]; exact (Matrix.one_apply_eq k).symm, map_one]

/-- Algebraic (holomorphic) Borel highest-weight character $\psi_w : B_n(R) \to R^\times$ sending
$b$ to $\prod_{k = 0}^{n - 1} b_{k, k}^{w(k)}$. -/
def borelAlgWeightChar {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → ℤ) :
    AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R →* Rˣ where
  toFun b := ∏ k : Fin n, borelDiagUnit k b ^ w k
  map_one' := by simp
  map_mul' b₁ b₂ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [map_mul, mul_zpow]

@[simp]
theorem borelAlgWeightChar_diagToBorel {n : ℕ} {R : Type*} [CommRing R]
    (w : Fin n → ℤ) (t : Fin n → Rˣ) :
    borelAlgWeightChar w (diagToBorel n R t) = ∏ k : Fin n, t k ^ w k := by
  change (∏ k : Fin n, borelDiagUnit k (diagToBorel n R t) ^ w k) = _
  exact Finset.prod_congr rfl fun k _ ↦ by rw [borelDiagUnit_diagToBorel]

/-- **Determinantal scalar-shift covariance for `borelAlgWeightChar`**: shifting `w` by `c : ℤ`
multiplies `borelAlgWeightChar w b` by `(det b) ^ c`. -/
theorem borelAlgWeightChar_add_const {n : ℕ} {R : Type*} [CommRing R]
    (w : Fin n → ℤ) (c : ℤ) (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    borelAlgWeightChar (fun k ↦ w k + c) b =
      borelAlgWeightChar w b * (Matrix.GeneralLinearGroup.det b.1) ^ c := by
  rw [det_eq_prod_borelDiagUnit, ← Finset.prod_zpow]
  change (∏ k : Fin n, borelDiagUnit k b ^ (w k + c)) =
    (∏ k : Fin n, borelDiagUnit k b ^ w k) * ∏ k : Fin n, borelDiagUnit k b ^ c
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ zpow_add _ _ _

private def transposeInvGL (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R ≃* GL (Fin n) R :=
  let f : GL (Fin n) R → GL (Fin n) R := fun g ↦ ⟨((g⁻¹).val)ᵀ, g.valᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  { toFun := f, invFun := f
    left_inv := fun g ↦ Units.ext (Matrix.transpose_transpose g.val)
    right_inv := fun g ↦ Units.ext (Matrix.transpose_transpose g.val)
    map_mul' := fun g h ↦ Units.ext <| by
      change (((g * h)⁻¹).val)ᵀ = ((g⁻¹).val)ᵀ * ((h⁻¹).val)ᵀ
      rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul] }

private def cartanWeylGLAux (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R ≃* GL (Fin n) R :=
  (transposeInvGL n R).trans (MulAut.conj (TauCeti.permutationGL (k := R) Fin.revPerm))

private lemma cartanWeylGLAux_val_apply {n : ℕ} {R : Type*} [CommRing R]
    (g : GL (Fin n) R) (i j : Fin n) :
    (cartanWeylGLAux n R g).val i j = (g⁻¹).val (Fin.rev j) (Fin.rev i) := by
  have heq : cartanWeylGLAux n R g =
      (TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ * transposeInvGL n R g *
        TauCeti.permutationGL (k := R) Fin.revPerm := by
    change TauCeti.permutationGL (k := R) Fin.revPerm * transposeInvGL n R g *
      (TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ = _
    rw [permutationGL_revPerm_inv]
  rw [heq, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
  exact Matrix.transpose_apply (g⁻¹).val (Fin.rev i) (Fin.rev j)

private lemma cartanWeylGLAux_involutive {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    cartanWeylGLAux n R (cartanWeylGLAux n R g) = g := by
  apply Units.ext; ext i j
  have hinv : (cartanWeylGLAux n R g)⁻¹ = cartanWeylGLAux n R g⁻¹ :=
    (map_inv (cartanWeylGLAux n R) g).symm
  rw [cartanWeylGLAux_val_apply, hinv, cartanWeylGLAux_val_apply, inv_inv, Fin.rev_rev, Fin.rev_rev]

private lemma cartanWeylGLAux_mem_borel {n : ℕ} {R : Type*} [CommRing R]
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    cartanWeylGLAux n R b.1 ∈ AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R := by
  rw [mem_borel_iff_isUpperTriangular]
  intro i j hji
  rw [cartanWeylGLAux_val_apply, b.2.2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hji)]

/-- Algebraic Cartan–Weyl outer involution $b \mapsto w_0 (b^{-1})^{\mathsf{T}} w_0^{-1}$ on
$B_n(R)$ over any commutative ring $R$, with $w_0 = \mathrm{permutationGL}(\mathrm{Fin.revPerm})$.
-/
def borelCartanWeylEquiv (n : ℕ) (R : Type*) [CommRing R] :
    AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R ≃*
      AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R where
  toFun b := ⟨cartanWeylGLAux n R b.1, cartanWeylGLAux_mem_borel b⟩
  invFun b := ⟨cartanWeylGLAux n R b.1, cartanWeylGLAux_mem_borel b⟩
  left_inv b := Subtype.ext (cartanWeylGLAux_involutive b.1)
  right_inv b := Subtype.ext (cartanWeylGLAux_involutive b.1)
  map_mul' a b := Subtype.ext (map_mul (cartanWeylGLAux n R) a.1 b.1)

@[simp]
theorem borelCartanWeylEquiv_involutive {n : ℕ} {R : Type*} [CommRing R]
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    borelCartanWeylEquiv n R (borelCartanWeylEquiv n R b) = b :=
  Subtype.ext (cartanWeylGLAux_involutive b.1)

@[simp]
theorem borelDiagUnit_borelCartanWeylEquiv {n : ℕ} {R : Type*} [CommRing R]
    (k : Fin n) (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    borelDiagUnit k (borelCartanWeylEquiv n R b) = (borelDiagUnit (Fin.rev k) b)⁻¹ := by
  apply Units.ext
  rw [coe_borelDiagUnit, coe_inv_borelDiagUnit]
  exact cartanWeylGLAux_val_apply b.1 k k

/-- On diagonal matrices, `borelCartanWeylEquiv n R` reverses and inverts diagonal entries. -/
theorem borelCartanWeylEquiv_diagToBorel {n : ℕ} {R : Type*} [CommRing R] (t : Fin n → Rˣ) :
    borelCartanWeylEquiv n R (diagToBorel n R t) =
      diagToBorel n R (fun k ↦ (t (Fin.rev k))⁻¹) := by
  apply Subtype.ext; apply Units.ext; ext i j
  change (cartanWeylGLAux n R (TauCeti.diagGL t)).val i j =
    (TauCeti.diagGL (fun k ↦ (t (Fin.rev k))⁻¹)).val i j
  rw [cartanWeylGLAux_val_apply, ← map_inv TauCeti.diagGL, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hrev : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_injective h).symm
    simp [hij, hrev]

/-- Anti-diagonal conjugation formula on diagonal matrices via `TauCeti.permutationGL Fin.revPerm`.
-/
theorem coe_borelCartanWeylEquiv_diagToBorel_eq_conj {n : ℕ} {R : Type*} [CommRing R]
    (t : Fin n → Rˣ) :
    (borelCartanWeylEquiv n R (diagToBorel n R t)).1 =
      TauCeti.permutationGL (k := R) Fin.revPerm * (TauCeti.diagGL t)⁻¹ *
        (TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ := by
  rw [borelCartanWeylEquiv_diagToBorel, coe_diagToBorel, ← map_inv TauCeti.diagGL,
    TauCeti.permutationGL_mul_diagGL_mul_inv]
  rfl

/-- **Reversal-negation duality for `borelAlgWeightChar`**: replacing `w` by
`fun k ↦ -w (Fin.rev k)` equals precomposing with `borelCartanWeylEquiv n R`. -/
theorem borelAlgWeightChar_rev_neg {n : ℕ} {R : Type*} [CommRing R]
    (w : Fin n → ℤ) (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ R) :
    borelAlgWeightChar (fun k ↦ -w (Fin.rev k)) b =
      borelAlgWeightChar w (borelCartanWeylEquiv n R b) := by
  change (∏ k : Fin n, borelDiagUnit k b ^ (-w (Fin.rev k))) =
    ∏ k : Fin n, borelDiagUnit k (borelCartanWeylEquiv n R b) ^ w k
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change borelDiagUnit (Fin.rev k) b ^ (-w (Fin.rev (Fin.rev k))) = _
  rw [Fin.rev_rev, borelDiagUnit_borelCartanWeylEquiv, inv_zpow']

/-- **Reversal-negation duality for `borelWeightChar`**: replacing $a_\tau(k)$ by
$-a_\tau(n - 1 - k)$ corresponds on $B_n(\mathbb{C})$ to precomposing with
`borelCartanWeylEquiv n ℂ`. -/
theorem borelWeightChar_rev_neg {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelWeightChar (fun σ k ↦ -a σ (Fin.rev k)) τ b =
      borelWeightChar a τ (borelCartanWeylEquiv n ℂ b) := by
  rw [borelWeightChar_eq_prod, borelWeightChar_eq_prod, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change borelDiagUnit (Fin.rev j) b ^ (-(-a τ (Fin.rev (Fin.rev j)))) *
      (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit (Fin.rev j) b)) ^
        (-a τ (Fin.rev (Fin.rev j)) + ((n : ℤ) - 1 - 2 * ((Fin.rev j).1 : ℤ))) =
    borelDiagUnit j (borelCartanWeylEquiv n ℂ b) ^ (-a τ j) *
      (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit j (borelCartanWeylEquiv n ℂ b))) ^
        (a τ j + ((n : ℤ) - 1 - 2 * (j.1 : ℤ)))
  rw [Fin.rev_rev, borelDiagUnit_borelCartanWeylEquiv, map_inv, neg_neg, inv_zpow', inv_zpow',
    neg_neg]
  have hj : j.1 < n := j.2
  have hrev : ((Fin.rev j).1 : ℤ) = (n : ℤ) - 1 - (j.1 : ℤ) := by rw [Fin.val_rev]; omega
  rw [hrev]; congr 2; ring

/-- Reversal-negation duality on diagonal matrices via `TauCeti.permutationGL (k := ℂ) Fin.revPerm`.
-/
theorem borelWeightChar_rev_neg_diagToBorel {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (t : Fin n → ℂˣ) :
    borelWeightChar (fun σ k ↦ -a σ (Fin.rev k)) τ (diagToBorel n ℂ t) =
      borelWeightChar a τ
        ⟨TauCeti.permutationGL (k := ℂ) Fin.revPerm * (TauCeti.diagGL t)⁻¹ *
            (TauCeti.permutationGL (k := ℂ) Fin.revPerm)⁻¹,
          by
            rw [← coe_borelCartanWeylEquiv_diagToBorel_eq_conj]
            exact (borelCartanWeylEquiv n ℂ (diagToBorel n ℂ t)).2⟩ := by
  rw [borelWeightChar_rev_neg]; congr 1
  exact Subtype.ext (coe_borelCartanWeylEquiv_diagToBorel_eq_conj t)

/-- For any regular $C$-algebraic weight `a`, conjugating $\tau$ in `borelWeightChar a τ` is given
by precomposing with `borelCartanWeylEquiv n ℂ`. -/
theorem borelWeightChar_conj_eq_cartanWeyl {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelWeightChar a ((starRingEnd ℂ).comp τ) b =
      borelWeightChar a τ (borelCartanWeylEquiv n ℂ b) := by
  have hsym := ((isRegularCAlgebraicWeight_iff a).mp ha).2
  have hrew : borelWeightChar a ((starRingEnd ℂ).comp τ) b =
      borelWeightChar (fun σ k ↦ -a σ (Fin.rev k)) τ b := by
    rw [borelWeightChar_eq_prod, borelWeightChar_eq_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : a ((starRingEnd ℂ).comp τ) k = -a τ (Fin.rev k) := by
      have h := hsym τ (Fin.rev k); rw [Fin.rev_rev] at h; linarith
    rw [hk]
  rw [hrew, borelWeightChar_rev_neg]

/-- **Determinantal scalar-shift covariance for `borelWeightChar`**: shifting $a$
by $c \in \mathbb{Z}$ multiplies `borelWeightChar a τ b` by
$(\overline{\det b} \cdot (\det b)^{-1})^c$. -/
theorem borelWeightChar_add_const {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (c : ℤ) (τ : E →+* ℂ)
    (b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    borelWeightChar (fun σ k ↦ a σ k + c) τ b =
      borelWeightChar a τ b *
        (Units.map (starRingEnd ℂ).toMonoidHom (Matrix.GeneralLinearGroup.det b.1) *
          (Matrix.GeneralLinearGroup.det b.1)⁻¹) ^ c := by
  rw [det_eq_prod_borelDiagUnit, map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_zpow, borelWeightChar_eq_prod, borelWeightChar_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set d := borelDiagUnit k b
  set ds := Units.map (starRingEnd ℂ).toMonoidHom d
  rw [mul_zpow, inv_zpow', mul_comm (ds ^ c) (d ^ (-c)), mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  congr 2 <;> ring

/-- On unitary-diagonal elements ($\|b_{k, k}\| = 1$), shifting $a$ by $c \in \mathbb{Z}$ multiplies
`borelWeightChar a τ b` by $(\det b)^{-2 c}$. -/
theorem borelWeightChar_add_const_of_norm_diag_eq_one {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (c : ℤ) (τ : E →+* ℂ)
    {b : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ}
    (hb : ∀ k : Fin n, ‖b.1.val k k‖ = 1) :
    borelWeightChar (fun σ k ↦ a σ k + c) τ b =
      borelWeightChar a τ b * (Matrix.GeneralLinearGroup.det b.1) ^ (-2 * c) := by
  rw [borelWeightChar_add_const]; congr 1
  have hdet_star : Units.map (starRingEnd ℂ).toMonoidHom (Matrix.GeneralLinearGroup.det b.1) =
      (Matrix.GeneralLinearGroup.det b.1)⁻¹ := by
    rw [det_eq_prod_borelDiagUnit, map_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ mul_eq_one_iff_eq_inv'.mp (Units.ext ?_)
    rw [Units.val_mul, Units.coe_map, coe_borelDiagUnit, Units.val_one]
    change b.1.val k k * (starRingEnd ℂ) (b.1.val k k) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb k, one_pow, Complex.ofReal_one]
  rw [hdet_star, ← zpow_neg_one, ← zpow_add, ← zpow_mul]
  congr 1

/-- **Character-group uniqueness for `borelAlgWeightChar` on the complex diagonal torus**. -/
theorem eq_of_borelAlgWeightChar_diagToBorel_eq {n : ℕ} {w₁ w₂ : Fin n → ℤ}
    (h : ∀ t : Fin n → ℂˣ,
      borelAlgWeightChar w₁ (diagToBorel n ℂ t) = borelAlgWeightChar w₂ (diagToBorel n ℂ t)) :
    w₁ = w₂ := by
  refine eq_of_forall_circle_prod_zpow_eq fun z ↦ ?_
  have hz := congrArg (Units.val : ℂˣ → ℂ) (h (fun k ↦ Circle.toUnits (z k)))
  rw [borelAlgWeightChar_diagToBorel, borelAlgWeightChar_diagToBorel, coe_prod_units,
    coe_prod_units] at hz
  simp only [Units.val_zpow_eq_zpow_val] at hz
  exact hz

/-- Injectivity of `w ↦ borelAlgWeightChar w` over $\mathbb{C}$. -/
theorem borelAlgWeightChar_eq_iff {n : ℕ} {w₁ w₂ : Fin n → ℤ} :
    borelAlgWeightChar (R := ℂ) w₁ = borelAlgWeightChar (R := ℂ) w₂ ↔ w₁ = w₂ :=
  ⟨fun h ↦ eq_of_borelAlgWeightChar_diagToBorel_eq fun t ↦
      congrArg (fun χ : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ →* ℂˣ ↦
        χ (diagToBorel n ℂ t)) h,
   fun h ↦ by rw [h]⟩

private lemma harishChandraDoubledParam_eq {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    harishChandraDoubledParam a τ k = 2 * a τ k + (n : ℤ) - 1 - 2 * (k.1 : ℤ) := rfl

/-- **Character-group uniqueness for `borelWeightChar` on the complex diagonal
torus**. -/
theorem eq_of_borelWeightChar_diagToBorel_eq {E : Type*} [Field E] {n : ℕ}
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ}
    (h : ∀ t : Fin n → ℂˣ,
      borelWeightChar a₁ τ (diagToBorel n ℂ t) =
        borelWeightChar a₂ τ (diagToBorel n ℂ t)) :
    a₁ τ = a₂ τ := by
  have hhc : (fun k : Fin n ↦ -harishChandraDoubledParam a₁ τ k) =
      fun k : Fin n ↦ -harishChandraDoubledParam a₂ τ k := by
    refine eq_of_forall_circle_prod_zpow_eq fun z ↦ ?_
    have hz := congrArg (Units.val : ℂˣ → ℂ) (h (fun k ↦ Circle.toUnits (z k)))
    rw [← compactTorusToBorel_eq_diagToBorel, borelWeightChar_compactTorusToBorel,
      borelWeightChar_compactTorusToBorel, coe_prod_units, coe_prod_units] at hz
    simp only [Units.val_zpow_eq_zpow_val] at hz
    exact hz
  funext k; have hk := congrFun hhc k
  rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq] at hk; omega

/-- Two weight tuples define the same `borelWeightChar` at $\tau$ iff they agree
at $\tau$. -/
theorem borelWeightChar_eq_iff {E : Type*} [Field E] {n : ℕ}
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} :
    borelWeightChar a₁ τ = borelWeightChar a₂ τ ↔ a₁ τ = a₂ τ := by
  refine ⟨fun h ↦ eq_of_borelWeightChar_diagToBorel_eq fun t ↦
      congrArg (fun χ : AutomorphicForm.blockParabolicSubgroup ⟨n, id⟩ ℂ →* ℂˣ ↦
        χ (diagToBorel n ℂ t)) h, fun h ↦ ?_⟩
  ext b
  exact congrArg (Units.val : ℂˣ → ℂ)
    (show borelWeightChar a₁ τ b = borelWeightChar a₂ τ b by
      rw [borelWeightChar_eq_prod, borelWeightChar_eq_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [h])

end BorelCharacterDuality

/-! ### 2. Regular $C$-Algebraic Rigidity, Odd-Rank Center Vanishing, and Clozel Shift Parity -/

section RegularWeightRigidity

/-- Quantitative antitone separation: for `Antitone (a τ)` and $i \le j$,
$2 \mu_\tau(j) + 2 (j - i) \le 2 \mu_\tau(i)$. -/
theorem harishChandraDoubledParam_sep_of_antitone {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} {τ : E →+* ℂ} (ha : Antitone (a τ))
    {i j : Fin n} (hij : i ≤ j) :
    harishChandraDoubledParam a τ j + 2 * ((j.1 : ℤ) - (i.1 : ℤ)) ≤
      harishChandraDoubledParam a τ i := by
  have haij : a τ j ≤ a τ i := ha hij
  rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq]; omega

/-- Strict antitone gap of at least $2$ for regular $C$-algebraic weights:
$i < j \implies 2 \mu_\tau(j) + 2 \le 2 \mu_\tau(i)$. -/
theorem harishChandraDoubledParam_add_two_le_of_lt {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) {i j : Fin n} (hij : i < j) :
    harishChandraDoubledParam a τ j + 2 ≤ harishChandraDoubledParam a τ i := by
  have hsep := harishChandraDoubledParam_sep_of_antitone
    (((isRegularCAlgebraicWeight_iff a).mp ha).1 τ) (le_of_lt hij)
  have _ : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
  omega

/-- Exact equivalence between `StrictAnti (harishChandraDoubledParam a τ)` and `Antitone (a τ)`. -/
theorem strictAnti_harishChandraDoubledParam_iff_antitone {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    StrictAnti (harishChandraDoubledParam a τ) ↔ Antitone (a τ) := by
  refine ⟨fun h i j hij ↦ ?_, strictAnti_harishChandraDoubledParam_of_antitone⟩
  have hstep : ∀ d : ℕ, ∀ i j : Fin n, j.1 = i.1 + d → a τ j ≤ a τ i := fun d ↦ by
    induction d with
    | zero => intro i j hji; exact (Fin.ext (by omega) : i = j) ▸ le_rfl
    | succ d ih =>
      intro i j hji
      let mid : Fin n := ⟨i.1 + d, by have _ := j.2; omega⟩
      have hmid_val : mid.1 = i.1 + d := rfl
      have hhc := h (show mid < j from by change i.1 + d < j.1; omega)
      rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq] at hhc
      exact (show a τ j ≤ a τ mid by omega).trans (ih i mid rfl)
  exact hstep (j.1 - i.1) i j (by have : i.1 ≤ j.1 := hij; omega)

/-- Conjugate-negation reversal at index $k$:
`harishChandraDoubledParam a (star ∘ τ) k = -harishChandraDoubledParam a τ (Fin.rev k)`. -/
theorem harishChandraDoubledParam_conj {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) :
    harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) k =
      -harishChandraDoubledParam a τ (Fin.rev k) := by
  have h := harishChandraDoubledParam_conj_rev ha τ (Fin.rev k)
  rwa [Fin.rev_rev] at h

/-- **Harish-Chandra characterization of regular $C$-algebraic weights**. -/
theorem isRegularCAlgebraicWeight_iff_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    IsRegularCAlgebraicWeight a ↔
      (∀ τ : E →+* ℂ, StrictAnti (harishChandraDoubledParam a τ)) ∧
      ∀ (τ : E →+* ℂ) (k : Fin n),
        harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) (Fin.rev k) +
          harishChandraDoubledParam a τ k = 0 := by
  refine ⟨fun ha ↦ ⟨strictAnti_harishChandraDoubledParam ha, fun τ k ↦ by
      linarith [harishChandraDoubledParam_conj_rev ha τ k]⟩,
    fun ⟨hstrict, hsym⟩ ↦ (isRegularCAlgebraicWeight_iff a).mpr
      ⟨fun τ ↦ (strictAnti_harishChandraDoubledParam_iff_antitone a τ).mp (hstrict τ),
        fun τ k ↦ ?_⟩⟩
  have hk : k.1 < n := k.2
  have hrev : ((Fin.rev k).1 : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by rw [Fin.val_rev]; omega
  have h := hsym τ k
  rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq, hrev] at h; omega

/-- Exact Clozel parity invariance: $2 \mu_\tau(k) \equiv n - 1 \pmod 2$. -/
theorem harishChandraDoubledParam_modEq_two {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) :
    harishChandraDoubledParam a τ k ≡ (n : ℤ) - 1 [ZMOD 2] := by
  obtain ⟨m, hm⟩ := even_harishChandraDoubledParam_sub a τ k
  exact Int.modEq_iff_dvd.mpr ⟨-m, by omega⟩

/-- Inverse recovery of an integer weight tuple from a doubled Harish-Chandra parameter tuple. -/
@[expose]
def weightOfHarishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (μ : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (k : Fin n) : ℤ :=
  (μ τ k - ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) / 2

theorem weightOfHarishChandraDoubledParam_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    weightOfHarishChandraDoubledParam (harishChandraDoubledParam a) = a := by
  funext τ k; dsimp only [weightOfHarishChandraDoubledParam]
  rw [harishChandraDoubledParam_eq]; omega

/-- Any tuple $\mu$ obeying $\mu_\tau(k) \equiv n - 1 \pmod 2$ is recovered as
`harishChandraDoubledParam (weightOfHarishChandraDoubledParam μ)`. -/
theorem harishChandraDoubledParam_weightOfHarishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    {μ : (E →+* ℂ) → Fin n → ℤ}
    (hpar : ∀ (τ : E →+* ℂ) (k : Fin n), μ τ k ≡ (n : ℤ) - 1 [ZMOD 2]) :
    harishChandraDoubledParam (weightOfHarishChandraDoubledParam μ) = μ := by
  funext τ k; have hmod : μ τ k % 2 = ((n : ℤ) - 1) % 2 := hpar τ k
  rw [harishChandraDoubledParam_eq]; dsimp only [weightOfHarishChandraDoubledParam]; omega

/-- **Regular $C$-algebraic reconstruction from doubled Harish-Chandra parameters**. -/
theorem isRegularCAlgebraicWeight_weightOfHarishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    {μ : (E →+* ℂ) → Fin n → ℤ}
    (hstrict : ∀ τ : E →+* ℂ, StrictAnti (μ τ))
    (hpar : ∀ (τ : E →+* ℂ) (k : Fin n), μ τ k ≡ (n : ℤ) - 1 [ZMOD 2])
    (hsym : ∀ (τ : E →+* ℂ) (k : Fin n),
      μ ((starRingEnd ℂ).comp τ) (Fin.rev k) + μ τ k = 0) :
    IsRegularCAlgebraicWeight (weightOfHarishChandraDoubledParam μ) := by
  rw [isRegularCAlgebraicWeight_iff_harishChandraDoubledParam,
    harishChandraDoubledParam_weightOfHarishChandraDoubledParam hpar]
  exact ⟨hstrict, hsym⟩

/-- The symmetric Weyl staircase shift $k \mapsto n - 1 - 2k$ sums to $0$ over `Fin n`. -/
theorem sum_weylShift_eq_zero (n : ℕ) :
    ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) = 0 := by
  have hrev : (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) =
      ∑ k : Fin n, -((n : ℤ) - 1 - 2 * (k.1 : ℤ)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 < n := k.2
    change (n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ) = _; rw [Fin.val_rev]; omega
  rw [Finset.sum_neg_distrib] at hrev; omega

/-- The sum of doubled Harish-Chandra coordinates equals twice the sum of weight coordinates. -/
theorem sum_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    ∑ k : Fin n, harishChandraDoubledParam a τ k = 2 * ∑ k : Fin n, a τ k := by
  have hsplit : (∑ k : Fin n, harishChandraDoubledParam a τ k) =
      (∑ k : Fin n, 2 * a τ k) + ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [harishChandraDoubledParam_eq]; ring
  rw [hsplit, sum_weylShift_eq_zero, add_zero, ← Finset.mul_sum]

/-- **Conjugate-paired parameter sum vanishing**:
$\sum_{k = 0}^{n - 1} (2 \mu_\tau(k) + 2 \mu_{\bar{\tau}}(k)) = 0$. -/
theorem sum_harishChandraDoubledParam_add_conj {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    ∑ k : Fin n,
      (harishChandraDoubledParam a τ k +
        harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) k) = 0 := by
  rw [Finset.sum_add_distrib]
  have hrev : (∑ k : Fin n, harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) k) =
      ∑ k : Fin n, -harishChandraDoubledParam a τ k := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun k _ ↦ harishChandraDoubledParam_conj_rev ha τ k
  rw [hrev, Finset.sum_neg_distrib, add_neg_cancel]

/-- Conjugate-paired weight sum vanishing: $\sum_k (a_\tau(k) + a_{\bar{\tau}}(k)) = 0$. -/
theorem sum_weight_add_conj {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    ∑ k : Fin n, (a τ k + a ((starRingEnd ℂ).comp τ) k) = 0 := by
  have h := sum_harishChandraDoubledParam_add_conj ha τ
  rw [Finset.sum_add_distrib, sum_harishChandraDoubledParam, sum_harishChandraDoubledParam] at h
  rw [Finset.sum_add_distrib]; omega

/-- For a self-conjugate embedding ($a_{\bar{\tau}} = a_\tau$), both the weight sum and doubled
Harish-Chandra sum vanish. -/
theorem sum_harishChandraDoubledParam_eq_zero_of_selfConj {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    {τ : E →+* ℂ} (hself : a ((starRingEnd ℂ).comp τ) = a τ) :
    (∑ k : Fin n, harishChandraDoubledParam a τ k = 0) ∧ (∑ k : Fin n, a τ k = 0) := by
  have hw := sum_weight_add_conj ha τ
  rw [hself, Finset.sum_add_distrib] at hw
  have hsum_a : ∑ k : Fin n, a τ k = 0 := by omega
  exact ⟨by rw [sum_harishChandraDoubledParam, hsum_a, mul_zero], hsum_a⟩

/-- **Odd-rank self-conjugate center vanishing**: at odd rank $n = 2 m + 1$, if
$a_{\bar{\tau}} = a_\tau$ for a regular $C$-algebraic weight `a`, then both $a_\tau(m) = 0$ and
$\lambda^{\mathrm{HC}}_{a, \tau}(m) = 0$. -/
theorem middle_weight_eq_zero_of_selfConj {E : Type*} [Field E] {m : ℕ}
    {a : (E →+* ℂ) → Fin (2 * m + 1) → ℤ} (ha : IsRegularCAlgebraicWeight a)
    {τ : E →+* ℂ} (hself : a ((starRingEnd ℂ).comp τ) = a τ) :
    a τ ⟨m, by omega⟩ = 0 ∧ harishChandraDoubledParam a τ ⟨m, by omega⟩ = 0 := by
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hrev : Fin.rev mid = mid := Fin.ext (by simp only [Fin.val_rev, mid]; omega)
  have hsym := ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ mid
  rw [hrev, congrFun hself mid] at hsym
  have ha0 : a τ mid = 0 := by omega
  refine ⟨ha0, ?_⟩
  rw [harishChandraDoubledParam_eq, show a τ ⟨m, by omega⟩ = 0 from ha0]; dsimp only; omega

/-- **Zero weight regularity**: for every field $E$ and every rank $n \in \mathbb{N}$, the zero
weight `fun _ _ ↦ 0` satisfies `IsRegularCAlgebraicWeight`. -/
theorem isRegularCAlgebraicWeight_zero (E : Type*) [Field E] (n : ℕ) :
    IsRegularCAlgebraicWeight (fun (_ : E →+* ℂ) (_ : Fin n) ↦ (0 : ℤ)) :=
  (isRegularCAlgebraicWeight_iff _).mpr
    ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩

/-- Cone closure under addition and nonnegative integer scaling. -/
theorem isRegularCAlgebraicWeight_add_smul {E : Type*} [Field E] {n : ℕ}
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ}
    (h₁ : IsRegularCAlgebraicWeight a₁)
    (h₂ : IsRegularCAlgebraicWeight a₂) {c : ℤ} (hc : 0 ≤ c) :
    IsRegularCAlgebraicWeight (fun τ k ↦ a₁ τ k + c * a₂ τ k) := by
  rw [isRegularCAlgebraicWeight_iff] at h₁ h₂ ⊢
  refine ⟨fun τ i j hij ↦ add_le_add (h₁.1 τ hij) (mul_le_mul_of_nonneg_left (h₂.1 τ hij) hc),
    fun τ k ↦ ?_⟩
  have h2 : c * a₂ ((starRingEnd ℂ).comp τ) (Fin.rev k) + c * a₂ τ k = 0 := by
    rw [← mul_add, h₂.2 τ k, mul_zero]
  linarith [h₁.2 τ k]

/-- **Cross-rank Clozel parity matching**: doubled Harish-Chandra parameters at ranks $m$ and $n$
agree modulo $2$ iff $m \equiv n \pmod 2$. -/
theorem harishChandraDoubledParam_modEq_two_iff {E : Type*} [Field E] {m n : ℕ}
    (a_m : (E →+* ℂ) → Fin m → ℤ) (a_n : (E →+* ℂ) → Fin n → ℤ)
    (τ : E →+* ℂ) (k₁ : Fin m) (k₂ : Fin n) :
    harishChandraDoubledParam a_m τ k₁ ≡ harishChandraDoubledParam a_n τ k₂ [ZMOD 2] ↔
      m ≡ n [MOD 2] := by
  have hm : harishChandraDoubledParam a_m τ k₁ % 2 = ((m : ℤ) - 1) % 2 :=
    harishChandraDoubledParam_modEq_two a_m τ k₁
  have hn : harishChandraDoubledParam a_n τ k₂ % 2 = ((n : ℤ) - 1) % 2 :=
    harishChandraDoubledParam_modEq_two a_n τ k₂
  change harishChandraDoubledParam a_m τ k₁ % 2 = harishChandraDoubledParam a_n τ k₂ % 2 ↔
    m % 2 = n % 2
  omega

/-- **Clozel $C$-algebraic versus $L$-algebraic half-integer shift criterion** (Clozel 1990, §1.2):
$(n - m) / 2 \in \mathbb{Q}$ is an integer iff $m \equiv n \pmod 2$. -/
theorem clozelHalfShift_mem_range_intCast_iff (m n : ℕ) :
    (((n : ℚ) - (m : ℚ)) / 2) ∈ Set.range ((↑) : ℤ → ℚ) ↔ m ≡ n [MOD 2] := by
  change (∃ z : ℤ, (z : ℚ) = ((n : ℚ) - (m : ℚ)) / 2) ↔ m % 2 = n % 2
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨((n : ℤ) - (m : ℤ)) / 2, ?_⟩⟩
  · have hi : 2 * z = (n : ℤ) - (m : ℤ) := Int.cast_injective (α := ℚ) (by push_cast; linarith)
    omega
  · have hq : ((2 * (((n : ℤ) - (m : ℤ)) / 2) : ℤ) : ℚ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℚ) := by
      congr 1; omega
    push_cast at hq; linarith

/-- Shifted parity criterion: $\lambda^{\mathrm{HC}}_{a_m, \tau}(j) + s \equiv n - 1 \pmod 2$ iff
$s \equiv n - m \pmod 2$. -/
theorem harishChandraDoubledParam_add_shift_modEq_two_iff {E : Type*} [Field E] {m n : ℕ}
    (a_m : (E →+* ℂ) → Fin m → ℤ) (τ : E →+* ℂ) (j : Fin m) (s : ℤ) :
    harishChandraDoubledParam a_m τ j + s ≡ (n : ℤ) - 1 [ZMOD 2] ↔
      s ≡ (n : ℤ) - (m : ℤ) [ZMOD 2] := by
  have hm : harishChandraDoubledParam a_m τ j % 2 = ((m : ℤ) - 1) % 2 :=
    harishChandraDoubledParam_modEq_two a_m τ j
  change (harishChandraDoubledParam a_m τ j + s) % 2 = ((n : ℤ) - 1) % 2 ↔
    s % 2 = ((n : ℤ) - (m : ℤ)) % 2
  omega

end RegularWeightRigidity

/-! ### 3. Endoscopic and Isobaric Block Weight Compatibility -/

section IsobaricAndEndoscopicBlocks

/-- Shifted doubled Harish-Chandra parameter in an $r$-block partition $n = \sum_{i} m_i$. -/
@[expose]
def shiftedBlockHarishChandraParam {E : Type*} [Field E] {r : ℕ} {m : Fin r → ℕ}
    (a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ)
    (s_blk : Fin r → (E →+* ℂ) → ℤ) (τ : E →+* ℂ)
    (p : (i : Fin r) × Fin (m i)) : ℤ :=
  harishChandraDoubledParam (a_blk p.1) τ p.2 + s_blk p.1 τ

/-- **Isobaric block weight compatibility**: an ambient rank-$n$ weight `a` matches sub-block
weights `a_blk` with shifts `s_blk` along a partition `m : Fin r → ℕ`. -/
def IsIsobaricBlockWeightCompatible {E : Type*} [Field E] {n r : ℕ} {m : Fin r → ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ)
    (a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ)
    (s_blk : Fin r → (E →+* ℂ) → ℤ) : Prop :=
  ∀ τ : E →+* ℂ, ∃ e : ((i : Fin r) × Fin (m i)) ≃ Fin n,
    ∀ p : (i : Fin r) × Fin (m i),
      harishChandraDoubledParam a τ (e p) = shiftedBlockHarishChandraParam a_blk s_blk τ p

private lemma shiftedBlock_dual_neg {E : Type*} [Field E] {r : ℕ} {m : Fin r → ℕ}
    (a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ)
    (s_blk : Fin r → (E →+* ℂ) → ℤ)
    (σ : Equiv.Perm (Fin r)) (hm_σ : ∀ i : Fin r, m (σ i) = m i)
    (hdual_a : ∀ (τ : E →+* ℂ) (i : Fin r) (j : Fin (m i)),
      a_blk (σ i) ((starRingEnd ℂ).comp τ) (Fin.rev (j.cast (hm_σ i).symm)) + a_blk i τ j = 0)
    (hdual_s : ∀ (τ : E →+* ℂ) (i : Fin r),
      s_blk (σ i) ((starRingEnd ℂ).comp τ) + s_blk i τ = 0)
    (τ : E →+* ℂ) (i : Fin r) (j : Fin (m i)) :
    shiftedBlockHarishChandraParam a_blk s_blk ((starRingEnd ℂ).comp τ)
        ⟨σ i, Fin.rev (j.cast (hm_σ i).symm)⟩ =
      -shiftedBlockHarishChandraParam a_blk s_blk τ ⟨i, j⟩ := by
  dsimp only [shiftedBlockHarishChandraParam]
  rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq]
  have ha := hdual_a τ i j; have hs := hdual_s τ i; have hmi := hm_σ i; have hj : j.1 < m i := j.2
  have hrev : ((Fin.rev (j.cast hmi.symm)).1 : ℤ) = (m (σ i) : ℤ) - 1 - (j.1 : ℤ) := by
    rw [Fin.val_rev, Fin.val_cast]; omega
  rw [hrev]; omega

/-- **Clozel parity forcing on every nonempty block**: compatibility with an ambient rank-$n$
weight forces $s_i(\tau) \equiv n - m_i \pmod 2$ whenever $0 < m_i$. -/
theorem blockShift_modEq_of_isIsobaricBlockWeightCompatible {E : Type*} [Field E]
    {n r : ℕ} {m : Fin r → ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    {a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ} {s_blk : Fin r → (E →+* ℂ) → ℤ}
    (hcomp : IsIsobaricBlockWeightCompatible a a_blk s_blk) (τ : E →+* ℂ) {i : Fin r}
    (hmi : 0 < m i) : s_blk i τ ≡ (n : ℤ) - (m i : ℤ) [ZMOD 2] := by
  obtain ⟨e, he⟩ := hcomp τ; have hmatch := he ⟨i, ⟨0, hmi⟩⟩
  dsimp only [shiftedBlockHarishChandraParam] at hmatch
  rw [← harishChandraDoubledParam_add_shift_modEq_two_iff (a_blk i) τ ⟨0, hmi⟩ (s_blk i τ),
    ← hmatch]
  exact harishChandraDoubledParam_modEq_two a τ (e ⟨i, ⟨0, hmi⟩⟩)

/-- Untwisted ($s_i(\tau) = 0$) compatibility forces $m_i \equiv n \pmod 2$ for $0 < m_i$. -/
theorem blockRank_modEq_of_untwisted_isIsobaricBlockWeightCompatible {E : Type*} [Field E]
    {n r : ℕ} {m : Fin r → ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    {a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ} {s_blk : Fin r → (E →+* ℂ) → ℤ}
    (hcomp : IsIsobaricBlockWeightCompatible a a_blk s_blk) (τ : E →+* ℂ) {i : Fin r}
    (hmi : 0 < m i) (hs0 : s_blk i τ = 0) : m i ≡ n [MOD 2] := by
  have hmod := blockShift_modEq_of_isIsobaricBlockWeightCompatible hcomp τ hmi
  rw [hs0] at hmod
  change (0 : ℤ) % 2 = ((n : ℤ) - (m i : ℤ)) % 2 at hmod; change m i % 2 = n % 2; omega

/-- Ambient regularity forces injectivity of the shifted block parameter family (internal
regularity of each block and pairwise disjointness across distinct blocks). -/
theorem injective_shiftedBlockHarishChandraParam_of_compatible {E : Type*} [Field E]
    {n r : ℕ} {m : Fin r → ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    {a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ} {s_blk : Fin r → (E →+* ℂ) → ℤ}
    (hcomp : IsIsobaricBlockWeightCompatible a a_blk s_blk) {τ : E →+* ℂ} (ha : Antitone (a τ)) :
    Function.Injective (shiftedBlockHarishChandraParam a_blk s_blk τ) := by
  obtain ⟨e, he⟩ := hcomp τ
  rw [show shiftedBlockHarishChandraParam a_blk s_blk τ = (harishChandraDoubledParam a τ) ∘ e from
    funext fun p ↦ (he p).symm]
  exact (strictAnti_harishChandraDoubledParam_of_antitone ha).injective.comp e.injective

/-- **Total doubled Harish-Chandra parameter sum preservation** across an $r$-block partition. -/
theorem sum_harishChandraDoubledParam_of_isIsobaricBlockWeightCompatible {E : Type*} [Field E]
    {n r : ℕ} {m : Fin r → ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    {a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ} {s_blk : Fin r → (E →+* ℂ) → ℤ}
    (hcomp : IsIsobaricBlockWeightCompatible a a_blk s_blk) (τ : E →+* ℂ) :
    ∑ k : Fin n, harishChandraDoubledParam a τ k =
      ∑ i : Fin r,
        ((∑ j : Fin (m i), harishChandraDoubledParam (a_blk i) τ j) + (m i : ℤ) * s_blk i τ) := by
  obtain ⟨e, he⟩ := hcomp τ
  rw [← Equiv.sum_comp e]; simp_rw [he, shiftedBlockHarishChandraParam, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Total weight sum relation under isobaric block compatibility. -/
theorem two_mul_sum_weight_of_isIsobaricBlockWeightCompatible {E : Type*} [Field E]
    {n r : ℕ} {m : Fin r → ℕ} {a : (E →+* ℂ) → Fin n → ℤ}
    {a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ} {s_blk : Fin r → (E →+* ℂ) → ℤ}
    (hcomp : IsIsobaricBlockWeightCompatible a a_blk s_blk) (τ : E →+* ℂ) :
    2 * ∑ k : Fin n, a τ k =
      ∑ i : Fin r, (2 * (∑ j : Fin (m i), a_blk i τ j) + (m i : ℤ) * s_blk i τ) := by
  rw [← sum_harishChandraDoubledParam,
    sum_harishChandraDoubledParam_of_isIsobaricBlockWeightCompatible hcomp τ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_harishChandraDoubledParam]

/-- Two strictly decreasing integer tuples on `Fin n` with equal image finsets coincide. -/
theorem strictAnti_eq_of_image_eq {n : ℕ} {f g : Fin n → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hf_rev : StrictMono (f ∘ Fin.rev) := fun _ _ hij ↦ hf (Fin.rev_lt_rev.mpr hij)
  have hg_rev : StrictMono (g ∘ Fin.rev) := fun _ _ hij ↦ hg (Fin.rev_lt_rev.mpr hij)
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hf_mem : ∀ k, (f ∘ Fin.rev) k ∈ Finset.univ.image f :=
    fun k ↦ Finset.mem_image_of_mem f (Finset.mem_univ (Fin.rev k))
  have hg_mem : ∀ k, (g ∘ Fin.rev) k ∈ Finset.univ.image f := fun k ↦ by
    rw [himg]; exact Finset.mem_image_of_mem g (Finset.mem_univ (Fin.rev k))
  have heq_rev := (Finset.orderEmbOfFin_unique hcard hf_mem hf_rev).trans
    (Finset.orderEmbOfFin_unique hcard hg_mem hg_rev).symm
  funext k; simpa only [Function.comp_apply, Fin.rev_rev] using congrFun heq_rev (Fin.rev k)

/-- Conjugate-paired total shifted parameter sum vanishes under a rank-preserving block duality
permutation $\sigma \in S_r$. -/
theorem sum_shiftedBlock_add_conj_eq_zero {E : Type*} [Field E] {r : ℕ} {m : Fin r → ℕ}
    (a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ) (s_blk : Fin r → (E →+* ℂ) → ℤ)
    (σ : Equiv.Perm (Fin r)) (hm_σ : ∀ i : Fin r, m (σ i) = m i)
    (hdual_a : ∀ (τ : E →+* ℂ) (i : Fin r) (j : Fin (m i)),
      a_blk (σ i) ((starRingEnd ℂ).comp τ) (Fin.rev (j.cast (hm_σ i).symm)) + a_blk i τ j = 0)
    (hdual_s : ∀ (τ : E →+* ℂ) (i : Fin r), s_blk (σ i) ((starRingEnd ℂ).comp τ) + s_blk i τ = 0)
    (τ : E →+* ℂ) :
    ∑ p : (i : Fin r) × Fin (m i),
      (shiftedBlockHarishChandraParam a_blk s_blk τ p +
        shiftedBlockHarishChandraParam a_blk s_blk ((starRingEnd ℂ).comp τ) p) = 0 := by
  let dualEquiv : ((i : Fin r) × Fin (m i)) ≃ ((i : Fin r) × Fin (m i)) :=
    Equiv.sigmaCongr σ (fun i ↦ (Fin.castOrderIso (hm_σ i).symm).toEquiv.trans Fin.revPerm)
  rw [Finset.sum_add_distrib]
  have hsum2 : (∑ p, shiftedBlockHarishChandraParam a_blk s_blk ((starRingEnd ℂ).comp τ) p) =
      ∑ p, -shiftedBlockHarishChandraParam a_blk s_blk τ p := by
    rw [← Equiv.sum_comp dualEquiv]
    exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦
      shiftedBlock_dual_neg a_blk s_blk σ hm_σ hdual_a hdual_s τ i j
  rw [hsum2, Finset.sum_neg_distrib, add_neg_cancel]

/-- **Isobaric block weight assembly and uniqueness theorem**: given $n = \sum_{i = 0}^{r - 1} m_i$,
antitone block weights `a_blk`, Clozel-parity shifts $s_i(\tau) \equiv n - m_i \pmod 2$,
cross-block disjointness, and conjugate-self-dual pairing under a rank-preserving permutation
$\sigma \in S_r$, there exists a **unique** ambient regular $C$-algebraic weight `a` of rank $n$
compatible with `(a_blk, s_blk)`. -/
theorem existsUnique_regularCAlgebraicWeight_of_isobaricBlocks {E : Type*} [Field E]
    {n r : ℕ} {m : Fin r → ℕ} (hsum : (∑ i : Fin r, m i) = n)
    (a_blk : ∀ i : Fin r, (E →+* ℂ) → Fin (m i) → ℤ)
    (s_blk : Fin r → (E →+* ℂ) → ℤ)
    (σ : Equiv.Perm (Fin r)) (hm_σ : ∀ i : Fin r, m (σ i) = m i)
    (hpar : ∀ (τ : E →+* ℂ) (i : Fin r), s_blk i τ ≡ (n : ℤ) - (m i : ℤ) [ZMOD 2])
    (hanti : ∀ (τ : E →+* ℂ) (i : Fin r), Antitone (a_blk i τ))
    (hdisj : ∀ (τ : E →+* ℂ) (i₁ i₂ : Fin r) (j₁ : Fin (m i₁)) (j₂ : Fin (m i₂)),
      i₁ ≠ i₂ →
        shiftedBlockHarishChandraParam a_blk s_blk τ ⟨i₁, j₁⟩ ≠
          shiftedBlockHarishChandraParam a_blk s_blk τ ⟨i₂, j₂⟩)
    (hdual_a : ∀ (τ : E →+* ℂ) (i : Fin r) (j : Fin (m i)),
      a_blk (σ i) ((starRingEnd ℂ).comp τ) (Fin.rev (j.cast (hm_σ i).symm)) + a_blk i τ j = 0)
    (hdual_s : ∀ (τ : E →+* ℂ) (i : Fin r),
      s_blk (σ i) ((starRingEnd ℂ).comp τ) + s_blk i τ = 0) :
    ∃! a : (E →+* ℂ) → Fin n → ℤ,
      IsRegularCAlgebraicWeight a ∧
        IsIsobaricBlockWeightCompatible a a_blk s_blk := by
  let f := shiftedBlockHarishChandraParam a_blk s_blk
  have hf_inj : ∀ τ, Function.Injective (f τ) := fun τ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
    by_cases hi : i₁ = i₂
    · subst hi
      have hj := (strictAnti_harishChandraDoubledParam_of_antitone (hanti τ i₁)).injective
        (add_right_cancel heq)
      subst hj; rfl
    · exact False.elim (hdisj τ i₁ i₂ j₁ j₂ hi heq)
  let S : (E →+* ℂ) → Finset ℤ := fun τ ↦ Finset.univ.image (f τ)
  have hcard : ∀ τ, (S τ).card = n := fun τ ↦ by
    rw [Finset.card_image_of_injective _ (hf_inj τ), Finset.card_univ, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hsum
  let μ : (E →+* ℂ) → Fin n → ℤ := fun τ k ↦ (S τ).orderEmbOfFin (hcard τ) (Fin.rev k)
  have hμ_strict : ∀ τ, StrictAnti (μ τ) := fun τ i j hij ↦
    ((S τ).orderEmbOfFin (hcard τ)).strictMono (Fin.rev_lt_rev.mpr hij)
  have hμ_mem : ∀ τ k, μ τ k ∈ S τ := fun τ k ↦ Finset.orderEmbOfFin_mem (S τ) (hcard τ) (Fin.rev k)
  have hμ_par : ∀ τ k, μ τ k ≡ (n : ℤ) - 1 [ZMOD 2] := fun τ k ↦ by
    obtain ⟨⟨i, j⟩, _, hp⟩ := Finset.mem_image.mp (hμ_mem τ k); rw [← hp]
    exact (harishChandraDoubledParam_add_shift_modEq_two_iff (a_blk i) τ j (s_blk i τ)).mpr
      (hpar τ i)
  have hS_conj : ∀ τ, S ((starRingEnd ℂ).comp τ) = (S τ).image Neg.neg := fun τ ↦ by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨⟨σ i, Fin.rev (j.cast (hm_σ i).symm)⟩, Finset.mem_univ _,
        shiftedBlock_dual_neg a_blk s_blk σ hm_σ hdual_a hdual_s τ i j⟩
    · rw [Finset.card_image_of_injective _ neg_injective, hcard, hcard]
  have hμ_img : ∀ τ', Finset.univ.image (μ τ') = S τ' := fun τ' ↦
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦ hμ_mem τ' j)
      (by rw [Finset.card_image_of_injective _ (hμ_strict τ').injective, Finset.card_univ,
        Fintype.card_fin, hcard])
  have hμ_sym : ∀ τ k, μ ((starRingEnd ℂ).comp τ) (Fin.rev k) + μ τ k = 0 := fun τ k ↦ by
    let g : Fin n → ℤ := fun j ↦ -μ τ (Fin.rev j)
    have hg_strict : StrictAnti g := fun i j hij ↦ neg_lt_neg (hμ_strict τ (Fin.rev_lt_rev.mpr hij))
    have hg_img : Finset.univ.image g = S ((starRingEnd ℂ).comp τ) := by
      rw [hS_conj τ]
      exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦
        Finset.mem_image_of_mem Neg.neg (hμ_mem τ (Fin.rev j)))
        (by rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ,
          Fintype.card_fin, Finset.card_image_of_injective _ neg_injective, hcard])
    have hk := congrFun
      (strictAnti_eq_of_image_eq (hμ_strict _) hg_strict ((hμ_img _).trans hg_img.symm)) (Fin.rev k)
    dsimp only [g] at hk; rw [Fin.rev_rev] at hk; linarith
  let a := weightOfHarishChandraDoubledParam μ
  have ha_reg := isRegularCAlgebraicWeight_weightOfHarishChandraDoubledParam hμ_strict hμ_par hμ_sym
  have ha_hc := harishChandraDoubledParam_weightOfHarishChandraDoubledParam hμ_par
  have ha_comp : IsIsobaricBlockWeightCompatible a a_blk s_blk := fun τ ↦ by
    have hsurj : ∀ p : (i : Fin r) × Fin (m i), ∃ k : Fin n, μ τ k = f τ p := fun p ↦ by
      have hp : f τ p ∈ (S τ : Set ℤ) := Finset.mem_image_of_mem (f τ) (Finset.mem_univ p)
      rw [← Finset.range_orderEmbOfFin (S τ) (hcard τ)] at hp
      obtain ⟨j, hj⟩ := hp; exact ⟨Fin.rev j, by dsimp only [μ]; rw [Fin.rev_rev]; exact hj⟩
    let toF := fun p ↦ (hsurj p).choose
    have hspec : ∀ p, μ τ (toF p) = f τ p := fun p ↦ (hsurj p).choose_spec
    have hinj : Function.Injective toF := fun p₁ p₂ h ↦
      hf_inj τ ((hspec p₁).symm.trans ((congrArg (μ τ) h).trans (hspec p₂)))
    have hcard_eq : Fintype.card ((i : Fin r) × Fin (m i)) = Fintype.card (Fin n) := by
      rw [Fintype.card_sigma, Fintype.card_fin]; simpa only [Fintype.card_fin] using hsum
    refine ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨hinj, hcard_eq⟩), fun p ↦ by rw [ha_hc]; exact hspec p⟩
  refine ⟨a, ⟨ha_reg, ha_comp⟩, fun a' ⟨ha'_reg, ha'_comp⟩ ↦ ?_⟩
  have hhc_eq : harishChandraDoubledParam a' = harishChandraDoubledParam a := funext fun τ ↦ by
    obtain ⟨e, he⟩ := ha'_comp τ
    have himg' : Finset.univ.image (harishChandraDoubledParam a' τ) = S τ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, by
          dsimp only [f]; rw [← he (e.symm k), Equiv.apply_symm_apply, hk]⟩,
        fun ⟨p, hp⟩ ↦ ⟨e p, (he p).trans hp⟩⟩
    exact strictAnti_eq_of_image_eq (strictAnti_harishChandraDoubledParam ha'_reg τ)
      (strictAnti_harishChandraDoubledParam ha_reg τ) (himg'.trans (by rw [ha_hc, hμ_img]))
  rw [← weightOfHarishChandraDoubledParam_harishChandraDoubledParam a', hhc_eq,
    weightOfHarishChandraDoubledParam_harishChandraDoubledParam]

/-- **Binary endoscopic block weight compatibility** for $H = \mathrm{U}(n_1) \times \mathrm{U}(n_2)
\hookrightarrow \mathrm{U}(n_1 + n_2)$. -/
def IsBinaryEndoscopicWeightCompatible {E : Type*} [Field E] {n₁ n₂ : ℕ}
    (a : (E →+* ℂ) → Fin (n₁ + n₂) → ℤ)
    (a₁ : (E →+* ℂ) → Fin n₁ → ℤ) (a₂ : (E →+* ℂ) → Fin n₂ → ℤ)
    (s₁ s₂ : (E →+* ℂ) → ℤ) : Prop :=
  ∀ τ : E →+* ℂ, ∃ e : (Fin n₁ ⊕ Fin n₂) ≃ Fin (n₁ + n₂),
    (∀ i : Fin n₁,
      harishChandraDoubledParam a τ (e (Sum.inl i)) = harishChandraDoubledParam a₁ τ i + s₁ τ) ∧
    (∀ j : Fin n₂,
      harishChandraDoubledParam a τ (e (Sum.inr j)) = harishChandraDoubledParam a₂ τ j + s₂ τ)

/-- Exact Clozel parity constraints for a binary endoscopic split $n = n_1 + n_2$. -/
theorem binaryEndoscopicSplit_parity {E : Type*} [Field E] {n₁ n₂ : ℕ}
    {a : (E →+* ℂ) → Fin (n₁ + n₂) → ℤ}
    {a₁ : (E →+* ℂ) → Fin n₁ → ℤ} {a₂ : (E →+* ℂ) → Fin n₂ → ℤ} {s₁ s₂ : (E →+* ℂ) → ℤ}
    (hcomp : IsBinaryEndoscopicWeightCompatible a a₁ a₂ s₁ s₂) (τ : E →+* ℂ) :
    (0 < n₁ → s₁ τ ≡ (n₂ : ℤ) [ZMOD 2]) ∧ (0 < n₂ → s₂ τ ≡ (n₁ : ℤ) [ZMOD 2]) := by
  obtain ⟨e, he₁, he₂⟩ := hcomp τ
  refine ⟨fun hn₁ ↦ ?_, fun hn₂ ↦ ?_⟩
  · have hm := (harishChandraDoubledParam_add_shift_modEq_two_iff a₁ τ ⟨0, hn₁⟩ (s₁ τ)).mp
      (by rw [← he₁ ⟨0, hn₁⟩]; exact harishChandraDoubledParam_modEq_two a τ (e (Sum.inl ⟨0, hn₁⟩)))
    rwa [show ((n₁ + n₂ : ℕ) : ℤ) - (n₁ : ℤ) = (n₂ : ℤ) by push_cast; ring] at hm
  · have hm := (harishChandraDoubledParam_add_shift_modEq_two_iff a₂ τ ⟨0, hn₂⟩ (s₂ τ)).mp
      (by rw [← he₂ ⟨0, hn₂⟩]; exact harishChandraDoubledParam_modEq_two a τ (e (Sum.inr ⟨0, hn₂⟩)))
    rwa [show ((n₁ + n₂ : ℕ) : ℤ) - (n₂ : ℤ) = (n₁ : ℤ) by push_cast; ring] at hm

/-- Total doubled Harish-Chandra parameter sum across a binary endoscopic split $n_1 + n_2$. -/
theorem sum_harishChandraDoubledParam_binaryEndoscopic {E : Type*} [Field E] {n₁ n₂ : ℕ}
    {a : (E →+* ℂ) → Fin (n₁ + n₂) → ℤ}
    {a₁ : (E →+* ℂ) → Fin n₁ → ℤ} {a₂ : (E →+* ℂ) → Fin n₂ → ℤ} {s₁ s₂ : (E →+* ℂ) → ℤ}
    (hcomp : IsBinaryEndoscopicWeightCompatible a a₁ a₂ s₁ s₂) (τ : E →+* ℂ) :
    ∑ k : Fin (n₁ + n₂), harishChandraDoubledParam a τ k =
      ((∑ i : Fin n₁, harishChandraDoubledParam a₁ τ i) + (n₁ : ℤ) * s₁ τ) +
      ((∑ j : Fin n₂, harishChandraDoubledParam a₂ τ j) + (n₂ : ℤ) * s₂ τ) := by
  obtain ⟨e, he₁, he₂⟩ := hcomp τ
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [he₁, he₂, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private def twoRank (n₁ n₂ : ℕ) : Fin 2 → ℕ | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₂

private def twoBlockEquivSum (n₁ n₂ : ℕ) :
    ((i : Fin 2) × Fin (twoRank n₁ n₂ i)) ≃ (Fin n₁ ⊕ Fin n₂) where
  toFun | ⟨⟨0, _⟩, j⟩ => Sum.inl j | ⟨⟨1, _⟩, j⟩ => Sum.inr j
  invFun | Sum.inl i => ⟨0, i⟩ | Sum.inr j => ⟨1, j⟩
  left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun s ↦ by rcases s with _ | _ <;> rfl

/-- **Binary endoscopic assembly and uniqueness** (self-dual blocks, $\sigma = 1$). -/
theorem existsUnique_regularCAlgebraicWeight_of_binaryEndoscopicSplit {E : Type*} [Field E]
    {n₁ n₂ : ℕ} {a₁ : (E →+* ℂ) → Fin n₁ → ℤ} {a₂ : (E →+* ℂ) → Fin n₂ → ℤ}
    (ha₁ : IsRegularCAlgebraicWeight a₁)
    (ha₂ : IsRegularCAlgebraicWeight a₂) (s₁ s₂ : (E →+* ℂ) → ℤ)
    (hs₁_par : ∀ τ, s₁ τ ≡ (n₂ : ℤ) [ZMOD 2]) (hs₂_par : ∀ τ, s₂ τ ≡ (n₁ : ℤ) [ZMOD 2])
    (hs₁_sym : ∀ τ, s₁ ((starRingEnd ℂ).comp τ) + s₁ τ = 0)
    (hs₂_sym : ∀ τ, s₂ ((starRingEnd ℂ).comp τ) + s₂ τ = 0)
    (hdisj : ∀ (τ : E →+* ℂ) (i : Fin n₁) (j : Fin n₂),
      harishChandraDoubledParam a₁ τ i + s₁ τ ≠ harishChandraDoubledParam a₂ τ j + s₂ τ) :
    ∃! a : (E →+* ℂ) → Fin (n₁ + n₂) → ℤ,
      IsRegularCAlgebraicWeight a ∧
        IsBinaryEndoscopicWeightCompatible a a₁ a₂ s₁ s₂ := by
  let a_blk : ∀ i : Fin 2, (E →+* ℂ) → Fin (twoRank n₁ n₂ i) → ℤ | ⟨0, _⟩ => a₁ | ⟨1, _⟩ => a₂
  let s_blk : Fin 2 → (E →+* ℂ) → ℤ | ⟨0, _⟩ => s₁ | ⟨1, _⟩ => s₂
  have hcompat : ∀ a, IsIsobaricBlockWeightCompatible a a_blk s_blk ↔
      IsBinaryEndoscopicWeightCompatible a a₁ a₂ s₁ s₂ := fun a ↦
    ⟨fun h τ ↦ let ⟨e, he⟩ := h τ; ⟨(twoBlockEquivSum n₁ n₂).symm.trans e,
        fun i ↦ he ⟨0, i⟩, fun j ↦ he ⟨1, j⟩⟩,
     fun h τ ↦ let ⟨e, he₁, he₂⟩ := h τ; ⟨(twoBlockEquivSum n₁ n₂).trans e,
        fun ⟨i, j⟩ ↦ by
          fin_cases i
          · exact he₁ j
          · exact he₂ j⟩⟩
  obtain ⟨a, ⟨hreg, hcomp⟩, huniq⟩ := existsUnique_regularCAlgebraicWeight_of_isobaricBlocks
    (by rw [Fin.sum_univ_two]; rfl : (∑ i : Fin 2, twoRank n₁ n₂ i) = n₁ + n₂)
    a_blk s_blk (1 : Equiv.Perm (Fin 2)) (fun _ ↦ rfl)
    (fun τ i ↦ by
      fin_cases i
      · change s₁ τ ≡ ((n₁ + n₂ : ℕ) : ℤ) - (n₁ : ℤ) [ZMOD 2]
        rw [show ((n₁ + n₂ : ℕ) : ℤ) - (n₁ : ℤ) = (n₂ : ℤ) by push_cast; ring]; exact hs₁_par τ
      · change s₂ τ ≡ ((n₁ + n₂ : ℕ) : ℤ) - (n₂ : ℤ) [ZMOD 2]
        rw [show ((n₁ + n₂ : ℕ) : ℤ) - (n₂ : ℤ) = (n₁ : ℤ) by push_cast; ring]; exact hs₂_par τ)
    (fun τ i ↦ by
      fin_cases i
      · exact ((isRegularCAlgebraicWeight_iff a₁).mp ha₁).1 τ
      · exact ((isRegularCAlgebraicWeight_iff a₂).mp ha₂).1 τ)
    (fun τ i₁ i₂ j₁ j₂ hne ↦ by
      fin_cases i₁ <;> fin_cases i₂
      · exact False.elim (hne rfl)
      · exact hdisj τ j₁ j₂
      · exact (hdisj τ j₂ j₁).symm
      · exact False.elim (hne rfl))
    (fun τ i j ↦ by
      fin_cases i
      · exact ((isRegularCAlgebraicWeight_iff a₁).mp ha₁).2 τ j
      · exact ((isRegularCAlgebraicWeight_iff a₂).mp ha₂).2 τ j)
    (fun τ i ↦ by
      fin_cases i
      · exact hs₁_sym τ
      · exact hs₂_sym τ)
  exact ⟨a, ⟨hreg, (hcompat a).mp hcomp⟩,
    fun a' ⟨hreg', hcomp'⟩ ↦ huniq a' ⟨hreg', (hcompat a').mpr hcomp'⟩⟩

/-- **Swapped equal-rank conjugate-dual block assembly** ($\sigma = \mathrm{swap}$ on $n = m + m$):
an antitone rank-$m$ weight `a₁` with $s_1(\tau) \equiv m \pmod 2$ paired with its conjugate dual
uniquely assembles into a regular $C$-algebraic weight of rank $m + m$. -/
theorem existsUnique_regularCAlgebraicWeight_of_dualPairSplit {E : Type*} [Field E] {m : ℕ}
    (a₁ : (E →+* ℂ) → Fin m → ℤ) (s₁ : (E →+* ℂ) → ℤ)
    (hanti : ∀ τ, Antitone (a₁ τ)) (hpar : ∀ τ, s₁ τ ≡ (m : ℤ) [ZMOD 2])
    (hdisj : ∀ (τ : E →+* ℂ) (i j : Fin m),
      harishChandraDoubledParam a₁ τ i + s₁ τ ≠
        -harishChandraDoubledParam a₁ ((starRingEnd ℂ).comp τ) (Fin.rev j) -
          s₁ ((starRingEnd ℂ).comp τ)) :
    let a₂ : (E →+* ℂ) → Fin m → ℤ := fun τ j ↦ -a₁ ((starRingEnd ℂ).comp τ) (Fin.rev j)
    let s₂ : (E →+* ℂ) → ℤ := fun τ ↦ -s₁ ((starRingEnd ℂ).comp τ)
    ∃! a : (E →+* ℂ) → Fin (m + m) → ℤ,
      IsRegularCAlgebraicWeight a ∧
        IsBinaryEndoscopicWeightCompatible a a₁ a₂ s₁ s₂ := by
  intro a₂ s₂
  let a_blk : ∀ _ : Fin 2, (E →+* ℂ) → Fin m → ℤ | ⟨0, _⟩ => a₁ | ⟨1, _⟩ => a₂
  let s_blk : Fin 2 → (E →+* ℂ) → ℤ | ⟨0, _⟩ => s₁ | ⟨1, _⟩ => s₂
  have ha₂_hc : ∀ τ j, harishChandraDoubledParam a₂ τ j =
      -harishChandraDoubledParam a₁ ((starRingEnd ℂ).comp τ) (Fin.rev j) := fun τ j ↦ by
    rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq]; dsimp only [a₂]
    have hj : j.1 < m := j.2
    rw [show ((Fin.rev j).1 : ℤ) = (m : ℤ) - 1 - (j.1 : ℤ) by rw [Fin.val_rev]; omega]; ring
  let eqSum : ((_ : Fin 2) × Fin m) ≃ (Fin m ⊕ Fin m) :=
    { toFun := fun | ⟨⟨0, _⟩, j⟩ => Sum.inl j | ⟨⟨1, _⟩, j⟩ => Sum.inr j
      invFun := fun | Sum.inl i => ⟨0, i⟩ | Sum.inr j => ⟨1, j⟩
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with _ | _ <;> rfl }
  have hcompat : ∀ a, IsIsobaricBlockWeightCompatible (m := fun _ : Fin 2 ↦ m) a a_blk s_blk ↔
      IsBinaryEndoscopicWeightCompatible a a₁ a₂ s₁ s₂ := fun a ↦
    ⟨fun h τ ↦ let ⟨e, he⟩ := h τ; ⟨eqSum.symm.trans e, fun i ↦ he ⟨0, i⟩, fun j ↦ he ⟨1, j⟩⟩,
     fun h τ ↦ let ⟨e, he₁, he₂⟩ := h τ; ⟨eqSum.trans e,
        fun ⟨i, j⟩ ↦ by
          fin_cases i
          · exact he₁ j
          · exact he₂ j⟩⟩
  obtain ⟨a, ⟨hreg, hcomp⟩, huniq⟩ := existsUnique_regularCAlgebraicWeight_of_isobaricBlocks
    (m := fun _ : Fin 2 ↦ m) (by rw [Fin.sum_univ_two]) a_blk s_blk
    (Equiv.swap (0 : Fin 2) 1) (fun _ ↦ rfl)
    (fun τ i ↦ by
      have hsub : ((m + m : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) := by push_cast; ring
      fin_cases i
      · change s₁ τ ≡ ((m + m : ℕ) : ℤ) - (m : ℤ) [ZMOD 2]; rw [hsub]; exact hpar τ
      · have hp : s₁ ((starRingEnd ℂ).comp τ) % 2 = (m : ℤ) % 2 := hpar _
        change (-s₁ ((starRingEnd ℂ).comp τ)) % 2 = (((m + m : ℕ) : ℤ) - (m : ℤ)) % 2
        rw [hsub]; omega)
    (fun τ i ↦ by
      fin_cases i
      · exact hanti τ
      · exact fun _ _ hj ↦ neg_le_neg (hanti _ (Fin.rev_le_rev.mpr hj)))
    (fun τ i₁ i₂ j₁ j₂ hne ↦ by
      fin_cases i₁ <;> fin_cases i₂
      · exact False.elim (hne rfl)
      · change harishChandraDoubledParam a₁ τ j₁ + s₁ τ ≠
          harishChandraDoubledParam a₂ τ j₂ + s₂ τ
        rw [ha₂_hc τ j₂]; simpa only [s₂, sub_eq_add_neg] using hdisj τ j₁ j₂
      · change harishChandraDoubledParam a₂ τ j₁ + s₂ τ ≠
          harishChandraDoubledParam a₁ τ j₂ + s₁ τ
        rw [ha₂_hc τ j₁]
        exact (by simpa only [s₂, sub_eq_add_neg] using hdisj τ j₂ j₁ : _ ≠ _).symm
      · exact False.elim (hne rfl))
    (fun τ i j ↦ by
      fin_cases i
      · change -a₁ ((starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ)) (Fin.rev (Fin.rev j)) +
          a₁ τ j = 0
        rw [starRingEnd_comp_involutive, Fin.rev_rev, neg_add_cancel]
      · exact add_neg_cancel _)
    (fun τ i ↦ by
      fin_cases i
      · change -s₁ ((starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ)) + s₁ τ = 0
        rw [starRingEnd_comp_involutive, neg_add_cancel]
      · exact add_neg_cancel _)
  exact ⟨a, ⟨hreg, (hcompat a).mp hcomp⟩,
    fun a' ⟨hreg', hcomp'⟩ ↦ huniq a' ⟨hreg', (hcompat a').mpr hcomp'⟩⟩

end IsobaricAndEndoscopicBlocks

/-! ### 4. Concrete Realizations (Arbitrary CM Fields & $\mathbb{Q}(i)$) and Sharpness -/

section RealizationsAndSharpness

/-- The Gaussian rational field $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ is a
CM number field. -/
theorem isCMField_cyclotomicField_four :
    NumberField.IsCMField (CyclotomicField 4 ℚ) := by
  have : NeZero (4 : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ)
    ⟨4, Set.mem_singleton 4, by norm_num⟩

/-- **Existence of a CM-type sign function**: over every CM number field $E$, complex conjugation
acts without fixed points on `E →+* ℂ`, yielding $\varepsilon : (E \to+* \mathbb{C}) \to \mathbb{Z}$
valued in $\{+1, -1\}$ with $\varepsilon(\bar{\tau}) = -\varepsilon(\tau)$. -/
theorem exists_cmTypeSign (E : Type*) [Field E] [NumberField E] [NumberField.IsCMField E] :
    ∃ ε : (E →+* ℂ) → ℤ,
      (∀ τ : E →+* ℂ, ε τ = 1 ∨ ε τ = -1) ∧
      ∀ τ : E →+* ℂ, ε ((starRingEnd ℂ).comp τ) = -ε τ := by
  classical
  let ι : (E →+* ℂ) → (E →+* ℂ) := fun τ ↦ (starRingEnd ℂ).comp τ
  have hι_inv : ∀ τ : E →+* ℂ, ι (ι τ) = τ := starRingEnd_comp_involutive
  have hι_ne : ∀ τ : E →+* ℂ, ι τ ≠ τ := fun τ h ↦ by
    apply NumberField.IsCMField.complexConj_ne_one E
    ext x; apply τ.injective
    rw [NumberField.IsCMField.complexEmbedding_complexConj E τ x]
    exact congrArg (fun f : E →+* ℂ ↦ f x) h
  let s : Setoid (E →+* ℂ) :=
    { r := fun x y ↦ x = y ∨ x = ι y
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm)
            (fun hxy ↦ Or.inr (by rw [hxy, hι_inv]))
          trans := fun {x y z} hxy hyz ↦ by
            rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hι_inv z) } }
  let ε : (E →+* ℂ) → ℤ := fun τ ↦ if τ = Quotient.out (Quotient.mk s τ) then 1 else -1
  refine ⟨ε, fun τ ↦ by dsimp only [ε]; split_ifs <;> simp, fun τ ↦ ?_⟩
  have hq_eq : Quotient.mk s (ι τ) = Quotient.mk s τ := Quotient.sound (Or.inr rfl)
  have hrel : Quotient.out (Quotient.mk s τ) = τ ∨ Quotient.out (Quotient.mk s τ) = ι τ :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s τ))
  dsimp only [ε]; rw [hq_eq]
  rcases hrel with h1 | h2
  · rw [h1, ite_eq_left rfl, ite_eq_right (hι_ne τ)]
  · rw [h2, ite_eq_left rfl, ite_eq_right (hι_ne τ).symm]; norm_num

/-- **Nontrivial asymmetric strictly decreasing regular $C$-algebraic weights at every rank
$n \ge 1$ over every CM number field $E$**: $a_\tau(k) = (n - 1 - 2k) + \varepsilon(\tau)$ is
strictly decreasing, regular $C$-algebraic, and satisfies $a_{\bar{\tau}} \neq a_\tau$ at every
$\tau$ (and for odd $n = 2 m + 1$, $a_\tau(m) = \varepsilon(\tau) \neq 0$, showing sharpness of
self-conjugacy in `middle_weight_eq_zero_of_selfConj`). -/
theorem exists_asymmetric_strictAnti_regularCAlgebraicWeight
    (E : Type*) [Field E] [NumberField E] [NumberField.IsCMField E] {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : (E →+* ℂ) → Fin n → ℤ,
      IsRegularCAlgebraicWeight a ∧
      (∀ τ, StrictAnti (a τ)) ∧
      (∀ τ, a ((starRingEnd ℂ).comp τ) ≠ a τ) ∧
      ∀ (m : ℕ) (hm : n = 2 * m + 1) (τ : E →+* ℂ), a τ ⟨m, by omega⟩ ≠ 0 := by
  obtain ⟨ε, hε_val, hε_conj⟩ := exists_cmTypeSign E
  have hε_ne0 : ∀ τ : E →+* ℂ, ε τ ≠ 0 := fun τ ↦ by rcases hε_val τ with h | h <;> omega
  let a : (E →+* ℂ) → Fin n → ℤ := fun τ k ↦ ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) + ε τ
  have hstrict : ∀ τ : E →+* ℂ, StrictAnti (a τ) := fun τ i j hij ↦ by
    have _ : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
    dsimp only [a]; omega
  refine ⟨a, (isRegularCAlgebraicWeight_iff a).mpr
      ⟨fun τ ↦ (hstrict τ).antitone, fun τ k ↦ ?_⟩, hstrict, fun τ heq ↦ ?_, fun m hm τ ↦ ?_⟩
  · have hk : k.1 < n := k.2
    have hrev : ((Fin.rev k).1 : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by rw [Fin.val_rev]; omega
    dsimp only [a]; rw [hrev, hε_conj τ]; ring
  · have h0 := congrFun heq ⟨0, hn⟩; dsimp only [a] at h0; rw [hε_conj τ] at h0
    have := hε_ne0 τ; omega
  · dsimp only [a]; subst hm; have := hε_ne0 τ; omega

/-- Concrete realizations at ranks $n = 2, 3, 4$ over arbitrary CM number fields $E$. -/
theorem exists_asymmetric_strictAnti_regularCAlgebraicWeight_ranks_two_three_four
    (E : Type*) [Field E] [NumberField E] [NumberField.IsCMField E] :
    (∃ a₂ : (E →+* ℂ) → Fin 2 → ℤ, IsRegularCAlgebraicWeight a₂ ∧
      (∀ τ, StrictAnti (a₂ τ)) ∧ ∀ τ, a₂ ((starRingEnd ℂ).comp τ) ≠ a₂ τ) ∧
    (∃ a₃ : (E →+* ℂ) → Fin 3 → ℤ, IsRegularCAlgebraicWeight a₃ ∧
      (∀ τ, StrictAnti (a₃ τ)) ∧ (∀ τ, a₃ ((starRingEnd ℂ).comp τ) ≠ a₃ τ) ∧
      ∀ τ, a₃ τ 1 ≠ 0) ∧
    (∃ a₄ : (E →+* ℂ) → Fin 4 → ℤ, IsRegularCAlgebraicWeight a₄ ∧
      (∀ τ, StrictAnti (a₄ τ)) ∧ ∀ τ, a₄ ((starRingEnd ℂ).comp τ) ≠ a₄ τ) := by
  obtain ⟨a₂, h2a, h2b, h2c, _⟩ := exists_asymmetric_strictAnti_regularCAlgebraicWeight E (n := 2)
    (by norm_num)
  obtain ⟨a₃, h3a, h3b, h3c, h3m⟩ := exists_asymmetric_strictAnti_regularCAlgebraicWeight E (n := 3)
    (by norm_num)
  obtain ⟨a₄, h4a, h4b, h4c, _⟩ := exists_asymmetric_strictAnti_regularCAlgebraicWeight E (n := 4)
    (by norm_num)
  exact ⟨⟨a₂, h2a, h2b, h2c⟩, ⟨a₃, h3a, h3b, h3c, fun τ ↦ h3m 1 rfl τ⟩, ⟨a₄, h4a, h4b, h4c⟩⟩

/-- Specialization of zero-weight regularity and asymmetric regular $C$-algebraic weights at ranks
$n = 2, 3, 4$ to $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$. -/
theorem exists_asymmetric_strictAnti_regularCAlgebraicWeight_gaussianRat :
    (∀ n : ℕ, IsRegularCAlgebraicWeight
      (fun (_ : CyclotomicField 4 ℚ →+* ℂ) (_ : Fin n) ↦ (0 : ℤ))) ∧
    (∃ a₂ : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℤ, IsRegularCAlgebraicWeight a₂ ∧
      (∀ τ, StrictAnti (a₂ τ)) ∧ ∀ τ, a₂ ((starRingEnd ℂ).comp τ) ≠ a₂ τ) ∧
    (∃ a₃ : (CyclotomicField 4 ℚ →+* ℂ) → Fin 3 → ℤ, IsRegularCAlgebraicWeight a₃ ∧
      (∀ τ, StrictAnti (a₃ τ)) ∧ (∀ τ, a₃ ((starRingEnd ℂ).comp τ) ≠ a₃ τ) ∧
      ∀ τ, a₃ τ 1 ≠ 0) ∧
    (∃ a₄ : (CyclotomicField 4 ℚ →+* ℂ) → Fin 4 → ℤ, IsRegularCAlgebraicWeight a₄ ∧
      (∀ τ, StrictAnti (a₄ τ)) ∧ ∀ τ, a₄ ((starRingEnd ℂ).comp τ) ≠ a₄ τ) := by
  have : NumberField.IsCMField (CyclotomicField 4 ℚ) := isCMField_cyclotomicField_four
  exact ⟨fun n ↦ isRegularCAlgebraicWeight_zero (CyclotomicField 4 ℚ) n,
    exists_asymmetric_strictAnti_regularCAlgebraicWeight_ranks_two_three_four
      (CyclotomicField 4 ℚ)⟩

/-- **Sharpness of `Antitone` at minimal rank $n = 2$**: over every CM number field $E$, there
exists a conjugate-self-dual weight violating `Antitone` whose doubled Harish-Chandra coordinates
collide at every $\tau$. -/
theorem exists_not_antitone_harishChandra_collision_rankTwo
    (E : Type*) [Field E] [NumberField E] [NumberField.IsCMField E] :
    ∃ a : (E →+* ℂ) → Fin 2 → ℤ,
      (∀ (τ : E →+* ℂ) (k : Fin 2), a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0) ∧
      (∀ τ : E →+* ℂ, ¬ Antitone (a τ)) ∧
      (∀ τ : E →+* ℂ, harishChandraDoubledParam a τ 0 = harishChandraDoubledParam a τ 1) ∧
      ∀ τ : E →+* ℂ, ¬ Function.Injective (harishChandraDoubledParam a τ) := by
  obtain ⟨ε, hε_val, hε_conj⟩ := exists_cmTypeSign E
  let a : (E →+* ℂ) → Fin 2 → ℤ := fun τ ↦ if ε τ = 1 then ![0, 1] else ![-1, 0]
  have h01 : ∀ τ, harishChandraDoubledParam a τ 0 = harishChandraDoubledParam a τ 1 := fun τ ↦ by
    rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq]; dsimp only [a]
    split_ifs <;> norm_num
  refine ⟨a, fun τ k ↦ ?_, fun τ hanti ↦ ?_, h01, fun τ hinj ↦ Fin.zero_ne_one (hinj (h01 τ))⟩
  · rcases hε_val τ with h1 | h1
    · have h2 : ε ((starRingEnd ℂ).comp τ) = -1 := by rw [hε_conj, h1]
      fin_cases k <;> simp [a, h1, h2, Fin.rev]
    · have h2 : ε ((starRingEnd ℂ).comp τ) = 1 := by rw [hε_conj, h1]; norm_num
      fin_cases k <;> simp [a, h1, h2, Fin.rev]
  · have hle := hanti (by omega : (0 : Fin 2) ≤ 1); dsimp only [a] at hle; split_ifs at hle <;>
      simp at hle

/-- **Sharpness of CM-conjugation symmetry**: for every $n \ge 1$ and number field $E$,
`a = fun _ _ ↦ 1` is antitone with strictly decreasing doubled Harish-Chandra parameters yet
violates conjugate-negation reversal and conjugate-paired sum vanishing. -/
theorem exists_antitone_not_conjNegation_harishChandra
    (E : Type*) [Field E] {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : (E →+* ℂ) → Fin n → ℤ,
      (∀ τ, Antitone (a τ)) ∧ (∀ τ, StrictAnti (harishChandraDoubledParam a τ)) ∧
      (∀ (τ : E →+* ℂ) (k : Fin n),
        harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) (Fin.rev k) ≠
          -harishChandraDoubledParam a τ k) ∧
      ∀ τ : E →+* ℂ,
        ∑ k : Fin n, (harishChandraDoubledParam a τ k +
          harishChandraDoubledParam a ((starRingEnd ℂ).comp τ) k) ≠ 0 := by
  let a : (E →+* ℂ) → Fin n → ℤ := fun _ _ ↦ 1
  refine ⟨a, fun _ ↦ antitone_const,
    fun _ ↦ strictAnti_harishChandraDoubledParam_of_antitone antitone_const,
    fun τ k heq ↦ ?_, fun τ hsum ↦ ?_⟩
  · have hk : k.1 < n := k.2
    have hrev : ((Fin.rev k).1 : ℤ) = (n : ℤ) - 1 - (k.1 : ℤ) := by rw [Fin.val_rev]; omega
    rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq, hrev] at heq
    dsimp only [a] at heq; omega
  · rw [Finset.sum_add_distrib, sum_harishChandraDoubledParam, sum_harishChandraDoubledParam]
      at hsum
    simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      at hsum
    omega

/-- **Explicit Clozel half-integer parity obstruction for $\mathrm{U}(2) \times \mathrm{U}(1)
\hookrightarrow \mathrm{U}(3)$**: $(3 - 2) / 2 = 1 / 2 \notin \mathbb{Z}$. -/
theorem clozelHalfShift_three_two_not_int :
    (((3 : ℚ) - (2 : ℚ)) / 2) ∉ Set.range ((↑) : ℤ → ℚ) := by
  have h := clozelHalfShift_mem_range_intCast_iff 2 3
  push_cast at h; rw [h]; change ¬ (2 % 2 = 3 % 2); norm_num

/-- **Untwisted parity obstruction for $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow
\mathrm{U}(3)$**: no rank-$2$, rank-$1$, and rank-$3$ weights can be untwisted-compatible. -/
theorem not_untwisted_binaryEndoscopicWeightCompatible_two_one
    (E : Type*) [Field E] [NumberField E] (a₃ : (E →+* ℂ) → Fin 3 → ℤ)
    (a₂ : (E →+* ℂ) → Fin 2 → ℤ) (a₁ : (E →+* ℂ) → Fin 1 → ℤ) :
    ¬ IsBinaryEndoscopicWeightCompatible a₃ a₂ a₁ (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro hcomp
  have hpar := (binaryEndoscopicSplit_parity hcomp
    (Classical.arbitrary (InfinitePlace E)).embedding).1 (by norm_num)
  change (0 : ℤ) % 2 = (1 : ℤ) % 2 at hpar; norm_num at hpar

/-- **Twisted Clozel resolution for $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow
\mathrm{U}(3)$**: over every CM number field $E$, an odd CM-type twist
$s_1(\tau) = \varepsilon(\tau) \in \{+1, -1\}$ on $a_2 = 0$ with untwisted
$a_1(\tau, 0) = -2 \varepsilon(\tau)$ assembles into a regular $C$-algebraic rank-$3$ weight. -/
theorem exists_twisted_binaryEndoscopicWeightCompatible_two_one
    (E : Type*) [Field E] [NumberField E] [NumberField.IsCMField E] :
    ∃ (a₂ : (E →+* ℂ) → Fin 2 → ℤ) (a₁ : (E →+* ℂ) → Fin 1 → ℤ)
      (s₁ s₂ : (E →+* ℂ) → ℤ) (a₃ : (E →+* ℂ) → Fin 3 → ℤ),
      IsRegularCAlgebraicWeight a₂ ∧ IsRegularCAlgebraicWeight a₁ ∧
      IsRegularCAlgebraicWeight a₃ ∧ (∀ τ, s₁ τ = 1 ∨ s₁ τ = -1) ∧
      (∀ τ, s₂ τ = 0) ∧ IsBinaryEndoscopicWeightCompatible a₃ a₂ a₁ s₁ s₂ := by
  obtain ⟨ε, hε_val, hε_conj⟩ := exists_cmTypeSign E
  let a₂ : (E →+* ℂ) → Fin 2 → ℤ := fun _ _ ↦ 0
  let a₁ : (E →+* ℂ) → Fin 1 → ℤ := fun τ _ ↦ -2 * ε τ
  have ha₂ := isRegularCAlgebraicWeight_zero E 2
  have ha₁ : IsRegularCAlgebraicWeight a₁ :=
    (isRegularCAlgebraicWeight_iff _).mpr
      ⟨fun _ ↦ antitone_const, fun τ k ↦ by fin_cases k; dsimp only [a₁]; rw [hε_conj τ]; ring⟩
  obtain ⟨a₃, ⟨ha₃, hcomp⟩, _⟩ :=
    existsUnique_regularCAlgebraicWeight_of_binaryEndoscopicSplit ha₂ ha₁ ε (fun _ ↦ 0)
      (fun τ ↦ by change ε τ % 2 = (1 : ℤ) % 2; rcases hε_val τ with h | h <;> simp [h])
      (fun _ ↦ by change (0 : ℤ) % 2 = (2 : ℤ) % 2; norm_num)
      (fun τ ↦ by rw [hε_conj τ]; ring) (fun _ ↦ by norm_num)
      (fun τ i j ↦ by
        fin_cases i <;> fin_cases j <;>
          rw [harishChandraDoubledParam_eq, harishChandraDoubledParam_eq] <;>
          dsimp only [a₂, a₁] <;> rcases hε_val τ with h | h <;> omega)
  exact ⟨a₂, a₁, ε, fun _ ↦ 0, a₃, ha₂, ha₁, ha₃, hε_val, fun _ ↦ rfl, hcomp⟩

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
