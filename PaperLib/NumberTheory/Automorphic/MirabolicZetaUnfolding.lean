module

public import PaperLib.NumberTheory.Automorphic.ContragredientResidue
public import PaperLib.NumberTheory.Automorphic.LocalRankinFactor
public import PaperLib.NumberTheory.Automorphic.MirabolicSubgroup
public import PaperLib.NumberTheory.Automorphic.PrimeDirichletPole
public import PaperLib.NumberTheory.Automorphic.ShalikaFourier
public import PaperLib.NumberTheory.Automorphic.UnramifiedShintani

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Whittaker–Mirabolic Unfolding and the Contragredient Simple-Pole Dichotomy

Capstone synthesis unifying the algebraic, local unramified, and global real-analytic pillars of
the Rankin–Selberg method for $\mathrm{GL}_n \times \mathrm{GL}_m$ following Jacquet and Shalika
(1981, Part I, Sections 1–4; Part II, Section 1) and Bump (1997, Chapter 3):
1. **Mirabolic–Unipotent Subgroup and Generic Whittaker Homomorphism** (`MirabolicSubgroup` +
   `ShalikaFourier`): `isUpperUnipotent_iff_isUnitUpperTriangular`, `upperUnipotentWhittakerHom`,
   `glEquivMirabolicProdNonzeroVec`, and finite-field mirabolic Eisenstein–Rankin–Selberg unfolding.
2. **Shintani–Whittaker to Local Rankin–Selberg Bridge** (`UnramifiedShintani` +
   `LocalRankinFactor`): Newton–Girard bridges, all-rank $\mathrm{GL}_n \times \mathrm{GL}_1$
   Shintani–Rankin unfolding, and $\mathrm{GL}_2 \times \mathrm{GL}_2$ unfolding across `1 ≤ s.re`.
3. **Global Unfolded Whittaker Profiles and Simple-Pole Dichotomy at $s = 1$**
   (`ContragredientResidue` + `PrimeDirichletPole` + `LocalRankinFactor`):
   `CuspidalWhittakerSeries`, involutive `contragredient`, self-pair simple pole and bad-place
   invariance, `AreRankinOrthogonal`, and `hasPoleOrder_one_whittakerRankin_iff_eq`.
4. **Concrete Ground Producers and Stein Boundary Sharpness**: multi-rank profiles
   `gl1TrivialProfile`, `gl2AlternatingProfile`, `gl3ModFourProfile`, `canonicalProfileFamily`, and
   Stein boundary $\theta = \frac{1}{2}$ sharpness at $p = 2$ ($q = 4$) yielding `HasPoleOrder · 2`.

## Main declarations

- `Automorphic.MirabolicZetaUnfolding.isUpperUnipotent_iff_isUnitUpperTriangular`,
  `upperUnipotentWhittakerHom`, `glEquivMirabolicProdNonzeroVec`,
  `sum_quotient_mirabolic_rankinSelberg_poincare2`, `sum_gl2_mirabolicEisenstein_rankinSelberg`
- `Automorphic.MirabolicZetaUnfolding.completeSymPoly_one_eq_tuplePowerSum_one`,
  `tsum_completeSymPoly_gl1_eq_localRankinFactor`,
  `inv_central_mul_tsum_completeSymPoly_two_eq_localRankinFactor`,
  `tsum_completeSymPoly_two_eq_localRankinL_of_one_le_re`
- `Automorphic.MirabolicZetaUnfolding.CuspidalWhittakerSeries`,
  `CuspidalWhittakerSeries.contragredient`, `hasPoleOrderAtOne_self_whittakerRankin`,
  `isRegularNonvanishingAtOne_localRankinL`, `hasPoleOrderAtOne_partial_self_whittakerRankin`,
  `AreRankinOrthogonal`, `hasPoleOrder_one_whittakerRankin_iff_eq`
- `Automorphic.MirabolicZetaUnfolding.gl1TrivialProfile`, `gl2AlternatingProfile`,
  `gl3ModFourProfile`, `canonicalProfileFamily`, `hasPoleOrder_two_div_steinBoundary_denom`,
  `not_hasPoleOrder_one_div_steinBoundary_denom`
-/

@[expose] public section

open Filter Finset
open scoped Matrix Topology BigOperators
open Automorphic.MirabolicSubgroup Automorphic.ShalikaFourier Automorphic.UnramifiedShintani
open Automorphic.LocalRankinFactor Automorphic.ContragredientResidue Automorphic.PrimeDirichletPole
open scoped Automorphic.MirabolicSubgroup Automorphic.ShalikaFourier Automorphic.UnramifiedShintani
open scoped Automorphic.LocalRankinFactor Automorphic.ContragredientResidue
open scoped Automorphic.PrimeDirichletPole

namespace Automorphic.MirabolicZetaUnfolding

/-! ### 1. Mirabolic–Unipotent Subgroup, Generic Whittaker Homomorphism, and Finite Unfolding -/
/-- Equivalence across all ranks `n + 1` between `IsUpperUnipotent` and `IsUnitUpperTriangular`. -/
theorem isUpperUnipotent_iff_isUnitUpperTriangular (n : ℕ) {R : Type*} [Semiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsUpperUnipotent n M ↔ IsUnitUpperTriangular n M := by
  refine ⟨fun h ↦ ⟨fun i ↦ h.diag_eq_one i, fun i j hij ↦ h.eq_zero_of_lt hij⟩, ?_⟩
  rintro ⟨hdiag, hlow⟩ i j hij
  by_cases heq : i = j
  · subst heq
    simpa using hdiag i
  · simpa [heq] using hlow i j (lt_of_le_of_ne hij (Ne.symm heq))
/-- Every unit upper-triangular `(n + 1) × (n + 1)` matrix is mirabolic. -/
theorem _root_.Automorphic.ShalikaFourier.IsUnitUpperTriangular.isMirabolicMatrix {n : ℕ}
    {R : Type*} [Semiring R] {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : IsUnitUpperTriangular n M) : IsMirabolicMatrix n M :=
  ((isUpperUnipotent_iff_isUnitUpperTriangular n M).mpr hM).isMirabolicMatrix
/-- Membership in `upperUnipotentSubgroup n R` is equivalent to `IsUnitUpperTriangular`. -/
theorem mem_upperUnipotentSubgroup_iff_isUnitUpperTriangular {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ upperUnipotentSubgroup n R ↔ IsUnitUpperTriangular n g.val :=
  isUpperUnipotent_iff_isUnitUpperTriangular n g.val
private lemma elemUnip_mul {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (s t : R) :
    elemUnip i s * elemUnip i t = elemUnip i (s + t) := by
  have hprod : Matrix.single i.castSucc i.succ s * Matrix.single i.castSucc i.succ t = 0 := by
    ext r c
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i.succ
    · subst hk
      have hne : i.castSucc ≠ i.succ := fun h ↦ by
        have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
        omega
      simp [Matrix.single_apply, hne]
    · simp [Matrix.single_apply, Ne.symm hk]
  ext r c
  rw [elemUnip_def, elemUnip_def, elemUnip_def, add_mul, one_mul, mul_add, mul_one, hprod,
    add_zero,
    Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply,
    Matrix.single_apply]
  by_cases hrc : i.castSucc = r ∧ i.succ = c
  · simp [hrc, add_assoc, add_comm t s]
  · simp [hrc]
/-- Root-subgroup homomorphism `Multiplicative R →* upperUnipotentSubgroup n R` along `i`. -/
def elemUnipHom (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    Multiplicative R →* upperUnipotentSubgroup n R where
  toFun t :=
    ⟨⟨elemUnip i (Multiplicative.toAdd t), elemUnip i (-Multiplicative.toAdd t),
        by rw [elemUnip_mul, add_neg_cancel, elemUnip_def, Matrix.single_zero, add_zero],
        by rw [elemUnip_mul, neg_add_cancel, elemUnip_def, Matrix.single_zero, add_zero]⟩,
      (isUpperUnipotent_iff_isUnitUpperTriangular n _).mpr
        (isUnitUpperTriangular_elemUnip i (Multiplicative.toAdd t))⟩
  map_one' := by
    ext r c
    change elemUnip i 0 r c = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) r c
    rw [elemUnip_def, Matrix.single_zero, add_zero]
  map_mul' s t := by
    ext r c
    change elemUnip i (Multiplicative.toAdd s + Multiplicative.toAdd t) r c =
      (elemUnip i (Multiplicative.toAdd s) * elemUnip i (Multiplicative.toAdd t)) r c
    rw [elemUnip_mul]
/-- Underlying matrix of `elemUnipHom n R i t`. -/
@[scoped simp] theorem coe_elemUnipHom_val (n : ℕ) (R : Type*) [CommRing R] (i : Fin n)
    (t : Multiplicative R) :
    ((elemUnipHom n R i t : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = elemUnip i (Multiplicative.toAdd t) := rfl
/-- Underlying matrix of `u⁻¹` in `upperUnipotentSubgroup n R` equals `(u.val.val)⁻¹`. -/
theorem inv_val_eq_nonsing_inv_of_mem_upperUnipotentSubgroup {n : ℕ} {R : Type*} [CommRing R]
    (u : upperUnipotentSubgroup n R) :
    ((u⁻¹ : upperUnipotentSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val =
      (u.val.val)⁻¹ := by
  have hU := (isUpperUnipotent_iff_isUnitUpperTriangular n u.val.val).mp u.prop
  have hdet : IsUnit u.val.val.det := hU.det_eq_one ▸ isUnit_one
  have hmul : ((u⁻¹ : upperUnipotentSubgroup n R) :
      Matrix.GeneralLinearGroup (Fin (n + 1)) R).val * u.val.val = 1 := by
    rw [Subgroup.coe_inv]
    exact Units.inv_mul u.val
  calc
    ((u⁻¹ : upperUnipotentSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val
      = ((u⁻¹ : upperUnipotentSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val *
          (u.val.val * (u.val.val)⁻¹) := by
          rw [Matrix.mul_nonsing_inv u.val.val hdet, Matrix.mul_one]
    _ = ((((u⁻¹ : upperUnipotentSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val *
          u.val.val) * (u.val.val)⁻¹) := by rw [Matrix.mul_assoc]
    _ = (u.val.val)⁻¹ := by rw [hmul, Matrix.one_mul]
/-- Group inversion in `upperUnipotentSubgroup n R` negates `superdiagSum n`. -/
@[scoped simp] theorem superdiagSum_inv_upperUnipotent {n : ℕ} {R : Type*} [CommRing R]
    (u : upperUnipotentSubgroup n R) :
    superdiagSum n
        (((u⁻¹ : upperUnipotentSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val) =
      -superdiagSum n u.val.val := by
  have hU := (isUpperUnipotent_iff_isUnitUpperTriangular n u.val.val).mp u.prop
  rw [inv_val_eq_nonsing_inv_of_mem_upperUnipotentSubgroup u,
    superdiagSum_inv_of_isUnitUpperTriangular hU]
/-- Multiplicative generic Shalika–Whittaker homomorphism `upperUnipotentSubgroup n R →* ℂˣ`. -/
noncomputable def upperUnipotentWhittakerHom (n : ℕ) {R : Type*} [CommRing R]
    (ψ : AddChar R ℂ) : upperUnipotentSubgroup n R →* ℂˣ where
  toFun u :=
    ⟨genericWhittakerChar n ψ u.val.val,
      genericWhittakerChar n ψ
        (((u⁻¹ : upperUnipotentSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val),
      by
        have hU := (isUpperUnipotent_iff_isUnitUpperTriangular n u.val.val).mp u.prop
        have hUinv := (isUpperUnipotent_iff_isUnitUpperTriangular n
          (((u⁻¹ : upperUnipotentSubgroup n R) :
            Matrix.GeneralLinearGroup (Fin (n + 1)) R).val)).mp u⁻¹.prop
        rw [← genericWhittakerChar_mul n ψ hU hUinv, Subgroup.coe_inv]
        change genericWhittakerChar n ψ (u.val * (u.val)⁻¹).val = 1
        rw [mul_inv_cancel, Units.val_one, genericWhittakerChar_one],
      by
        have hU := (isUpperUnipotent_iff_isUnitUpperTriangular n u.val.val).mp u.prop
        have hUinv := (isUpperUnipotent_iff_isUnitUpperTriangular n
          (((u⁻¹ : upperUnipotentSubgroup n R) :
            Matrix.GeneralLinearGroup (Fin (n + 1)) R).val)).mp u⁻¹.prop
        rw [← genericWhittakerChar_mul n ψ hUinv hU, Subgroup.coe_inv]
        change genericWhittakerChar n ψ ((u.val)⁻¹ * u.val).val = 1
        rw [inv_mul_cancel, Units.val_one, genericWhittakerChar_one]⟩
  map_one' := Units.ext (genericWhittakerChar_one n ψ)
  map_mul' u v := Units.ext (genericWhittakerChar_mul n ψ
    ((isUpperUnipotent_iff_isUnitUpperTriangular n u.val.val).mp u.prop)
    ((isUpperUnipotent_iff_isUnitUpperTriangular n v.val.val).mp v.prop))
/-- Coercing `upperUnipotentWhittakerHom n ψ u` to `ℂ` recovers `genericWhittakerChar n ψ`. -/
@[scoped simp] theorem coe_upperUnipotentWhittakerHom_apply (n : ℕ) {R : Type*} [CommRing R]
    (ψ : AddChar R ℂ) (u : upperUnipotentSubgroup n R) :
    ((upperUnipotentWhittakerHom n ψ u : ℂˣ) : ℂ) = genericWhittakerChar n ψ u.val.val := rfl
/-- Evaluating `upperUnipotentWhittakerHom n ψ` at `u⁻¹` yields `ψ (-superdiagSum n u.val.val)`. -/
theorem upperUnipotentWhittakerHom_inv_apply (n : ℕ) {R : Type*} [CommRing R]
    (ψ : AddChar R ℂ) (u : upperUnipotentSubgroup n R) :
    ((upperUnipotentWhittakerHom n ψ u⁻¹ : ℂˣ) : ℂ) = ψ (-superdiagSum n u.val.val) := by
  rw [coe_upperUnipotentWhittakerHom_apply, genericWhittakerChar_apply,
    superdiagSum_inv_upperUnipotent]
/-- Over any finite commutative ring `R`, `upperUnipotentWhittakerHom n ψ u` has norm `1`. -/
theorem norm_upperUnipotentWhittakerHom_eq_one (n : ℕ) {R : Type*} [CommRing R] [Finite R]
    (ψ : AddChar R ℂ) (u : upperUnipotentSubgroup n R) :
    ‖((upperUnipotentWhittakerHom n ψ u : ℂˣ) : ℂ)‖ = 1 :=
  norm_genericWhittakerChar_eq_one n ψ u.val.val
/-- Along `elemUnipHom n R i`, `upperUnipotentWhittakerHom` evaluates `ψ` on the root parameter. -/
@[scoped simp] theorem upperUnipotentWhittakerHom_elemUnipHom (n : ℕ) {R : Type*} [CommRing R]
    (ψ : AddChar R ℂ) (i : Fin n) (t : Multiplicative R) :
    ((upperUnipotentWhittakerHom n ψ (elemUnipHom n R i t) : ℂˣ) : ℂ) =
      ψ (Multiplicative.toAdd t) := by
  rw [coe_upperUnipotentWhittakerHom_apply, coe_elemUnipHom_val, genericWhittakerChar_apply,
    superdiagSum_elemUnip]
/-- On `mirabolicBlockMatrix 1 v` in rank `n + 2`, `superdiagSum` extracts `v (Fin.last n)`. -/
@[scoped simp] theorem superdiagSum_mirabolicBlockMatrix_one (n : ℕ) {R : Type*} [Semiring R]
    (v : Fin (n + 1) → R) :
    superdiagSum (n + 1)
        (mirabolicBlockMatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) v) =
      v (Fin.last n) := by
  rw [superdiagSum_def, Fin.sum_univ_castSucc]
  have hzero : (∑ k : Fin n, mirabolicBlockMatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) v
      k.castSucc.castSucc k.castSucc.succ) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsucc : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
    rw [hsucc, mirabolicBlockMatrix_castSucc_castSucc]
    refine Matrix.one_apply_ne fun h ↦ ?_
    have hv : (k : ℕ) = (k : ℕ) + 1 := congrArg Fin.val h
    omega
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  rw [hzero, zero_add, hlast, mirabolicBlockMatrix_castSucc_last]
/-- Restricting `genericWhittakerChar` to `unipotentRadEmbed` yields `ψ` at `Fin.last n`. -/
@[scoped simp] theorem genericWhittakerChar_unipotentRadEmbed (n : ℕ) {R : Type*} [CommRing R]
    (ψ : AddChar R ℂ) (v : Multiplicative (Fin (n + 1) → R)) :
    genericWhittakerChar (n + 1) ψ
        ((unipotentRadEmbed (n + 1) R v : Matrix.GeneralLinearGroup (Fin (n + 2)) R).val) =
      ψ (Multiplicative.toAdd v (Fin.last n)) := by
  rw [coe_unipotentRadEmbed_val, genericWhittakerChar_apply,
    superdiagSum_mirabolicBlockMatrix_one]
/-- Restricting `upperUnipotentWhittakerHom` to `unipotentRadEmbed` yields `ψ` at `Fin.last n`. -/
theorem upperUnipotentWhittakerHom_unipotentRadEmbed (n : ℕ) {R : Type*} [CommRing R]
    (ψ : AddChar R ℂ) (v : Multiplicative (Fin (n + 1) → R)) :
    ((upperUnipotentWhittakerHom (n + 1) ψ
        ⟨(unipotentRadEmbed (n + 1) R v).val,
          unipotentRadEmbed_mem_upperUnipotentSubgroup v⟩ : ℂˣ) : ℂ) =
      ψ (Multiplicative.toAdd v (Fin.last n)) :=
  genericWhittakerChar_unipotentRadEmbed n ψ v
/-- Nonzero bottom row `e_{n+1} ᵥ* g ∈ K^{n+1} \ {0}` of `g ∈ GL_{n+1}(K)`. -/
noncomputable def bottomRowNonzero {n : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) K) : {v : Fin (n + 1) → K // v ≠ 0} :=
  ⟨Matrix.vecMul (Pi.single (Fin.last n) 1) g.val, single_last_vecMul_ne_zero g⟩
/-- Right-multiplying `g` by `(rowTargetGL (bottomRowNonzero g))⁻¹` lands in `mirabolicSubgroup`. -/
theorem mul_rowTargetGL_inv_mem_mirabolic {n : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) K) :
    g * (rowTargetGL (bottomRowNonzero g).1 (bottomRowNonzero g).2)⁻¹ ∈
      mirabolicSubgroup n K := by
  rw [mem_mirabolicSubgroup_iff_vecMul_single_last, Units.val_mul, ← Matrix.vecMul_vecMul]
  change Matrix.vecMul (bottomRowNonzero g).1
    ((rowTargetGL (bottomRowNonzero g).1 (bottomRowNonzero g).2)⁻¹).val = Pi.single (Fin.last n) 1
  calc
    Matrix.vecMul (bottomRowNonzero g).1
        ((rowTargetGL (bottomRowNonzero g).1 (bottomRowNonzero g).2)⁻¹).val
      = Matrix.vecMul
          (Matrix.vecMul (Pi.single (Fin.last n) 1)
            (rowTargetGL (bottomRowNonzero g).1 (bottomRowNonzero g).2).val)
          ((rowTargetGL (bottomRowNonzero g).1 (bottomRowNonzero g).2)⁻¹).val := by
        rw [vecMul_single_last_rowTargetGL]
    _ = Pi.single (Fin.last n) 1 := by
        rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
/-- `bottomRowNonzero` on `p * rowTargetGL v` recovers `v`. -/
theorem bottomRowNonzero_mul_rowTargetGL {n : ℕ} {K : Type*} [Field K]
    (p : mirabolicSubgroup n K) (v : {v : Fin (n + 1) → K // v ≠ 0}) :
    bottomRowNonzero (p.val * rowTargetGL v.1 v.2) = v := by
  apply Subtype.ext
  change Matrix.vecMul (Pi.single (Fin.last n) 1) (p.val * rowTargetGL v.1 v.2).val = v.1
  rw [Units.val_mul, ← Matrix.vecMul_vecMul,
    mem_mirabolicSubgroup_iff_vecMul_single_last.mp p.prop, vecMul_single_last_rowTargetGL]
/-- Constructive right-coset decomposition `GL_{n+1}(K) ≃ P_{n+1}(K) × (K^{n+1} \ {0})`. -/
noncomputable def glEquivMirabolicProdNonzeroVec (n : ℕ) (K : Type*) [Field K] :
    Matrix.GeneralLinearGroup (Fin (n + 1)) K ≃
      mirabolicSubgroup n K × {v : Fin (n + 1) → K // v ≠ 0} where
  toFun g :=
    (⟨g * (rowTargetGL (bottomRowNonzero g).1 (bottomRowNonzero g).2)⁻¹,
      mul_rowTargetGL_inv_mem_mirabolic g⟩, bottomRowNonzero g)
  invFun pv := pv.1.val * rowTargetGL pv.2.1 pv.2.2
  left_inv g := inv_mul_cancel_right g _
  right_inv := fun ⟨p, v⟩ ↦ by
    refine Prod.ext (Subtype.ext ?_) (bottomRowNonzero_mul_rowTargetGL p v)
    dsimp only
    rw [bottomRowNonzero_mul_rowTargetGL p v]
    exact mul_inv_cancel_right p.val (rowTargetGL v.1 v.2)
/-- Inverse formula for `glEquivMirabolicProdNonzeroVec`. -/
@[scoped simp] theorem glEquivMirabolicProdNonzeroVec_symm_apply (n : ℕ) (K : Type*) [Field K]
    (pv : mirabolicSubgroup n K × {v : Fin (n + 1) → K // v ≠ 0}) :
    (glEquivMirabolicProdNonzeroVec n K).symm pv = pv.1.val * rowTargetGL pv.2.1 pv.2.2 := rfl
/-- Second projection of `glEquivMirabolicProdNonzeroVec` extracts the nonzero bottom row. -/
@[scoped simp] theorem glEquivMirabolicProdNonzeroVec_snd (n : ℕ) (K : Type*) [Field K]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) K) :
    ((glEquivMirabolicProdNonzeroVec n K g).2 : Fin (n + 1) → K) =
      Matrix.vecMul (Pi.single (Fin.last n) 1) g.val := rfl
/-- Coset-sum transport along `quotientMirabolicEquivNonzeroVec`. -/
theorem sum_quotient_mirabolic_eq_sum_nonzeroVec (n : ℕ) {K : Type*} [Field K]
    [Fintype (Matrix.GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup n K)]
    [Fintype {v : Fin (n + 1) → K // v ≠ 0}] (H : {v : Fin (n + 1) → K // v ≠ 0} → ℂ) :
    (∑ q : (Matrix.GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup n K),
        H (quotientMirabolicEquivNonzeroVec n K q)) =
      ∑ v : {v : Fin (n + 1) → K // v ≠ 0}, H v :=
  Fintype.sum_equiv (quotientMirabolicEquivNonzeroVec n K) _ _ fun _ ↦ rfl
/-- Every `GL_2(R)` upper unipotent shear `unipShear2 x` lies in `upperUnipotentSubgroup 1 R`. -/
theorem unipShear2_mem_upperUnipotentSubgroup {R : Type*} [CommRing R] (x : R) :
    unipShear2 x ∈ upperUnipotentSubgroup 1 R :=
  mem_upperUnipotentSubgroup_iff_isUnitUpperTriangular.mpr (isUnitUpperTriangular_unipShear2 x)
/-- Every `GL_2(R)` upper unipotent shear `unipShear2 x` lies in `mirabolicSubgroup 1 R`. -/
theorem unipShear2_mem_mirabolicSubgroup {R : Type*} [CommRing R] (x : R) :
    unipShear2 x ∈ mirabolicSubgroup 1 R :=
  upperUnipotent_le_mirabolic 1 R (unipShear2_mem_upperUnipotentSubgroup x)
/-- Every `GL_2(R)` diagonal torus element `diagLift2 a` lies in `mirabolicSubgroup 1 R`. -/
theorem diagLift2_mem_mirabolicSubgroup {R : Type*} [CommRing R] (a : Rˣ) :
    diagLift2 a ∈ mirabolicSubgroup 1 R := by
  intro j
  fin_cases j
  · rfl
  · rfl
/-- Top-left unit entry `p_{0, 0} ∈ Rˣ` extracted from `p : mirabolicSubgroup 1 R`. -/
def mirabolicTopUnit2 {R : Type*} [CommRing R] (p : mirabolicSubgroup 1 R) : Rˣ where
  val := (leviProj 1 R p).val 0 0
  inv := (leviProj 1 R p).inv 0 0
  val_inv := by
    have h := congrFun (congrFun (leviProj 1 R p).val_inv 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one] at h
  inv_val := by
    have h := congrFun (congrFun (leviProj 1 R p).inv_val 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one] at h
/-- Explicit Iwasawa–mirabolic coordinates `mirabolicSubgroup 1 R ≃ Rˣ × R` (`p = t(b) n(x)`). -/
def mirabolicSubgroupTwoEquiv (R : Type*) [CommRing R] :
    mirabolicSubgroup 1 R ≃ Rˣ × R where
  toFun p := (mirabolicTopUnit2 p, ((mirabolicTopUnit2 p)⁻¹).val * p.val.val 0 1)
  invFun bx :=
    ⟨diagLift2 bx.1 * unipShear2 bx.2,
      (mirabolicSubgroup 1 R).mul_mem
        (diagLift2_mem_mirabolicSubgroup bx.1) (unipShear2_mem_mirabolicSubgroup bx.2)⟩
  left_inv p := by
    apply Subtype.ext
    apply Units.ext
    change (diagLift2 (mirabolicTopUnit2 p)).val *
      (unipShear2 (((mirabolicTopUnit2 p)⁻¹).val * p.val.val 0 1)).val = p.val.val
    have h10 : p.val.val 1 0 = 0 := p.prop.apply_castSucc 0
    have h11 : p.val.val 1 1 = 1 := p.prop.apply_last
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, coe_diagLift2, coe_unipShear2, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      zero_mul, mul_zero, add_zero, zero_add, h10, h11, and_true]
    exact ⟨rfl, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
  right_inv bx := by
    rcases bx with ⟨b, x⟩
    have hb : mirabolicTopUnit2 ⟨diagLift2 b * unipShear2 x,
        (mirabolicSubgroup 1 R).mul_mem
          (diagLift2_mem_mirabolicSubgroup b) (unipShear2_mem_mirabolicSubgroup x)⟩ = b := by
      apply Units.ext
      change ((diagLift2 b).val * (unipShear2 x).val) 0 0 = b.val
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine Prod.ext hb ?_
    dsimp only
    rw [hb]
    change (b⁻¹).val * ((diagLift2 b).val * (unipShear2 x).val) 0 1 = x
    simp only [coe_diagLift2, coe_unipShear2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, add_zero]
    rw [← mul_assoc, Units.inv_mul, one_mul]
/-- Underlying `GL_2(R)` element of `(mirabolicSubgroupTwoEquiv R).symm (b, x)`. -/
@[scoped simp] theorem mirabolicSubgroupTwoEquiv_symm_val {R : Type*} [CommRing R] (bx : Rˣ × R) :
    (((mirabolicSubgroupTwoEquiv R).symm bx : mirabolicSubgroup 1 R) :
      Matrix.GeneralLinearGroup (Fin 2) R) = diagLift2 bx.1 * unipShear2 bx.2 := rfl
/-- Finite-model coset-indexed mirabolic Poincaré–Eisenstein unfolding on `GL_2(Fq) ⧸ P_2(Fq)`. -/
theorem sum_quotient_mirabolic_rankinSelberg_poincare2 {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Fintype (Matrix.GeneralLinearGroup (Fin 2) Fq ⧸ mirabolicSubgroup 1 Fq)]
    (ψ : AddChar Fq ℂ) {f₁ W₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ}
    (ht₁ : IsMirabolicTorusInvariant2 f₁) (hW₂ : IsWhittakerFunction2 ψ W₂)
    (Φ : (Fin 2 → Fq) → ℂ) (ω : Fqˣ → ℂ) :
    (∑ q : (Matrix.GeneralLinearGroup (Fin 2) Fq ⧸ mirabolicSubgroup 1 Fq),
        Φ (quotientMirabolicEquivNonzeroVec 1 Fq q).1 *
          ∑ x : Fq,
            f₁ (unipShear2 x * rowTargetGL (quotientMirabolicEquivNonzeroVec 1 Fq q).1
                (quotientMirabolicEquivNonzeroVec 1 Fq q).2) *
              starRingEnd ℂ (mirabolicPoincare2 (fun a ↦ starRingEnd ℂ (ω a)) W₂
                (unipShear2 x * rowTargetGL (quotientMirabolicEquivNonzeroVec 1 Fq q).1
                  (quotientMirabolicEquivNonzeroVec 1 Fq q).2))) =
      (Fintype.card Fq : ℂ) * ∑ v : {v : Fin 2 → Fq // v ≠ 0},
        Φ v.1 * ∑ a : Fqˣ, ω a * whittakerCoeff2 ψ f₁ (diagLift2 a * rowTargetGL v.1 v.2) *
          starRingEnd ℂ (W₂ (diagLift2 a * rowTargetGL v.1 v.2)) := by
  rw [sum_quotient_mirabolic_eq_sum_nonzeroVec 1 (fun v : {v : Fin 2 → Fq // v ≠ 0} ↦
    Φ v.1 * ∑ x : Fq, f₁ (unipShear2 x * rowTargetGL v.1 v.2) *
      starRingEnd ℂ (mirabolicPoincare2 (fun a ↦ starRingEnd ℂ (ω a)) W₂
        (unipShear2 x * rowTargetGL v.1 v.2))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mirabolic_rankinSelberg_poincare2 ψ ht₁ hW₂ ω (rowTargetGL v.1 v.2)]
  ring
/-- Global finite-model `GL_2(Fq)` mirabolic Eisenstein–Rankin–Selberg unfolding theorem. -/
theorem sum_gl2_mirabolicEisenstein_rankinSelberg {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hf₁ : IsUnipotentCuspidal2 f₁)
    (ht₁ : IsMirabolicTorusInvariant2 f₁) (ht₂ : IsMirabolicTorusInvariant2 f₂)
    (Φ : (Fin 2 → Fq) → ℂ) :
    (∑ g : Matrix.GeneralLinearGroup (Fin 2) Fq,
        f₁ g * starRingEnd ℂ (f₂ g) * Φ (Matrix.vecMul (Pi.single (Fin.last 1) 1) g.val)) =
      (Fintype.card Fq : ℂ) * (Fintype.card Fqˣ : ℂ) *
        ∑ v : {v : Fin 2 → Fq // v ≠ 0}, Φ v.1 * ∑ a : Fqˣ,
          whittakerCoeff2 ψ f₁ (diagLift2 a * rowTargetGL v.1 v.2) *
            starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 a * rowTargetGL v.1 v.2)) := by
  classical
  rw [← Fintype.sum_equiv (glEquivMirabolicProdNonzeroVec 1 Fq).symm _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type_right]
  have houter : ∀ v : {v : Fin 2 → Fq // v ≠ 0},
      (∑ p : mirabolicSubgroup 1 Fq,
          f₁ ((glEquivMirabolicProdNonzeroVec 1 Fq).symm (p, v)) *
            starRingEnd ℂ (f₂ ((glEquivMirabolicProdNonzeroVec 1 Fq).symm (p, v))) *
            Φ (Matrix.vecMul (Pi.single (Fin.last 1) 1)
              ((glEquivMirabolicProdNonzeroVec 1 Fq).symm (p, v)).val)) =
        (Fintype.card Fq : ℂ) * (Fintype.card Fqˣ : ℂ) *
          (Φ v.1 * ∑ a : Fqˣ, whittakerCoeff2 ψ f₁ (diagLift2 a * rowTargetGL v.1 v.2) *
            starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 a * rowTargetGL v.1 v.2))) := by
    intro v
    simp only [glEquivMirabolicProdNonzeroVec_symm_apply]
    have hrow : ∀ p : mirabolicSubgroup 1 Fq,
        Matrix.vecMul (Pi.single (Fin.last 1) 1) (p.val * rowTargetGL v.1 v.2).val = v.1 :=
      fun p ↦ by
        rw [Units.val_mul, ← Matrix.vecMul_vecMul,
          mem_mirabolicSubgroup_iff_vecMul_single_last.mp p.prop, vecMul_single_last_rowTargetGL]
    simp_rw [hrow]
    rw [← Fintype.sum_equiv (mirabolicSubgroupTwoEquiv Fq).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have htor : ∀ b : Fqˣ,
        (∑ x : Fq, f₁ (((mirabolicSubgroupTwoEquiv Fq).symm (b, x)).val * rowTargetGL v.1 v.2) *
            starRingEnd ℂ
              (f₂ (((mirabolicSubgroupTwoEquiv Fq).symm (b, x)).val * rowTargetGL v.1 v.2)) *
            Φ v.1) =
          Φ v.1 * ((Fintype.card Fq : ℂ) * ∑ a : Fqˣ,
            whittakerCoeff2 ψ f₁ (diagLift2 a * rowTargetGL v.1 v.2) *
              starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 a * rowTargetGL v.1 v.2))) := by
      intro b
      simp only [mirabolicSubgroupTwoEquiv_symm_val]
      rw [← Finset.sum_mul, mul_comm _ (Φ v.1)]
      congr 1
      have hstrip :
          (∑ x : Fq, f₁ ((diagLift2 b * unipShear2 x) * rowTargetGL v.1 v.2) *
              starRingEnd ℂ (f₂ ((diagLift2 b * unipShear2 x) * rowTargetGL v.1 v.2))) =
            ∑ x : Fq, f₁ (unipShear2 x * rowTargetGL v.1 v.2) *
              starRingEnd ℂ (f₂ (unipShear2 x * rowTargetGL v.1 v.2)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_assoc (diagLift2 b), ht₁ b (unipShear2 x * rowTargetGL v.1 v.2),
          ht₂ b (unipShear2 x * rowTargetGL v.1 v.2)]
      rw [hstrip, mirabolic_parseval2 hψ hf₁ ht₁ ht₂ (rowTargetGL v.1 v.2)]
    rw [Finset.sum_congr rfl fun b _ ↦ htor b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun v _ ↦ houter v, ← Finset.mul_sum]
/-- Constant-weight `Φ = 1` specialization bringing out `(mirabolicSubgroup 1 Fq).index`. -/
theorem sum_gl2_const_rankinSelberg_eq_index_mul {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hf₁ : IsUnipotentCuspidal2 f₁)
    (ht₁ : IsMirabolicTorusInvariant2 f₁) (ht₂ : IsMirabolicTorusInvariant2 f₂) {C : ℂ}
    (hconst : ∀ g : Matrix.GeneralLinearGroup (Fin 2) Fq,
      (∑ a : Fqˣ, whittakerCoeff2 ψ f₁ (diagLift2 a * g) *
        starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 a * g))) = C) :
    (∑ g : Matrix.GeneralLinearGroup (Fin 2) Fq, f₁ g * starRingEnd ℂ (f₂ g)) =
      ((mirabolicSubgroup 1 Fq).index : ℂ) * (Fintype.card Fq : ℂ) *
        (Fintype.card Fqˣ : ℂ) * C := by
  have heis := sum_gl2_mirabolicEisenstein_rankinSelberg hψ hf₁ ht₁ ht₂ (fun _ ↦ (1 : ℂ))
  simp only [mul_one, one_mul] at heis
  rw [heis, Finset.sum_congr rfl fun v _ ↦ hconst (rowTargetGL v.1 v.2), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_nonzeroVec 1 Fq, index_mirabolicSubgroup 1 Fq]
  ring

/-! ### 2. Shintani–Whittaker to Local Rankin–Selberg Euler Factor Synthesis -/
/-- Degree-`1` Shintani complete symmetric polynomial coincides with `tuplePowerSum α 1`. -/
@[scoped simp] theorem completeSymPoly_one_eq_tuplePowerSum_one (n : ℕ) (α : Fin n → ℂ) :
    completeSymPoly n 1 α = tuplePowerSum α 1 := by
  rw [completeSymPoly_one_deg, tuplePowerSum_one]
/-- Degree-`2` Newton–Girard bridge `2 * completeSymPoly n 2 α = p_1(α)^2 + p_2(α)`. -/
theorem two_mul_completeSymPoly_two_eq_tuplePowerSum (n : ℕ) (α : Fin n → ℂ) :
    2 * completeSymPoly n 2 α = tuplePowerSum α 1 ^ 2 + tuplePowerSum α 2 := by
  rw [completeSymPoly_two_deg, tuplePowerSum_one, tuplePowerSum_def]
/-- Divided Newton–Girard formula `completeSymPoly n 2 α = (p_1(α)^2 + p_2(α)) / 2`. -/
theorem completeSymPoly_two_eq_div_tuplePowerSum (n : ℕ) (α : Fin n → ℂ) :
    completeSymPoly n 2 α = (tuplePowerSum α 1 ^ 2 + tuplePowerSum α 2) / 2 := by
  linear_combination (1 / 2 : ℂ) * two_mul_completeSymPoly_two_eq_tuplePowerSum n α
/-- Compatibility of `completeSymPoly` with `LocalRankinFactor.contragredientTuple`. -/
theorem completeSymPoly_contragredientTuple (n d : ℕ) (α : Fin n → ℂ) :
    completeSymPoly n d (contragredientTuple α) = starRingEnd ℂ (completeSymPoly n d α) :=
  completeSymPoly_conj n d α
/-- Stars-and-bars Shintani Whittaker bound under `HasJacquetShalikaBound q θ α`. -/
theorem _root_.Automorphic.LocalRankinFactor.HasJacquetShalikaBound.norm_completeSymPoly_le
    {n : ℕ} {q θ : ℝ} {α : Fin n → ℂ} (hα : HasJacquetShalikaBound q θ α) (d : ℕ) :
    ‖completeSymPoly n d α‖ ≤ (Nat.choose (d + n - 1) d : ℝ) * (q ^ θ) ^ d :=
  Automorphic.UnramifiedShintani.norm_completeSymPoly_le hα.norm_le_upper
/-- All-rank $\mathrm{GL}_n \times \mathrm{GL}_1$ Shintani unfolding to `localRankinFactor`. -/
theorem tsum_completeSymPoly_gl1_eq_localRankinFactor {n : ℕ} {α : Fin n → ℂ} {β : Fin 1 → ℂ}
    {X : ℂ} (hX : ∀ i : Fin n, ‖α i * β 0 * X‖ < 1) :
    (∑' d : ℕ, completeSymPoly n d α * (β 0) ^ d * X ^ d) = localRankinFactor α β X := by
  rw [tsum_completeSymPoly_mul_gl1 hX, localRankinFactor_def, localRankinDenom_fin_one_right,
    Finset.prod_inv_distrib]
/-- Summability of the $\mathrm{GL}_n \times \mathrm{GL}_1$ Shintani series across `1 ≤ s.re`. -/
theorem summable_completeSymPoly_gl1_cpow_of_one_le_re {n : ℕ} {q θ₁ θ₂ : ℝ}
    {α : Fin n → ℂ} {β : Fin 1 → ℂ} {s : ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    Summable (fun d : ℕ ↦ completeSymPoly n d α * (β 0) ^ d * ((q : ℂ) ^ (-s)) ^ d) := by
  have hXle : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-s.re) := (norm_cpow_neg_eq_rpow_neg_re hα.q_pos s).le
  exact summable_completeSymPoly_mul_gl1 fun i ↦
    norm_entry_mul_lt_one_of_hasJacquetShalikaBound hα hβ hs hXle i 0
/-- Closed half-plane $\mathrm{GL}_n \times \mathrm{GL}_1$ Shintani–Rankin theorem (`1 ≤ s.re`). -/
theorem tsum_completeSymPoly_gl1_eq_localRankinL_of_one_le_re {n : ℕ} {q θ₁ θ₂ : ℝ}
    {α : Fin n → ℂ} {β : Fin 1 → ℂ} {s : ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    (∑' d : ℕ, completeSymPoly n d α * (β 0) ^ d * ((q : ℂ) ^ (-s)) ^ d) =
        localRankinL q α β s ∧ localRankinL q α β s ≠ 0 := by
  have hXle : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-s.re) := (norm_cpow_neg_eq_rpow_neg_re hα.q_pos s).le
  refine ⟨?_, localRankinL_ne_zero_of_one_le_re hα hβ hs⟩
  rw [localRankinL_def]
  exact tsum_completeSymPoly_gl1_eq_localRankinFactor fun i ↦
    norm_entry_mul_lt_one_of_hasJacquetShalikaBound hα hβ hs hXle i 0
private lemma fin_two_eta (γ : Fin 2 → ℂ) : ![γ 0, γ 1] = γ := by
  ext i
  fin_cases i
  · rfl
  · rfl
/-- Identification of `completeSymPoly 2 d α` with `shintaniRankTwo (α 0) (α 1) d`. -/
@[scoped simp] theorem completeSymPoly_fin_two_eq_shintaniRankTwo (α : Fin 2 → ℂ) (d : ℕ) :
    completeSymPoly 2 d α = shintaniRankTwo (α 0) (α 1) d := by
  rw [← fin_two_eta α, completeSymPoly_two_eq_shintaniRankTwo]
  rfl
/-- Summability of the $\mathrm{GL}_2 \times \mathrm{GL}_2$ Shintani series on the disk. -/
theorem summable_completeSymPoly_two_mul_pow {α β : Fin 2 → ℂ} {X : ℂ}
    (hX : max ‖α 0‖ ‖α 1‖ * max ‖β 0‖ ‖β 1‖ * ‖X‖ < 1) :
    Summable (fun d : ℕ ↦ completeSymPoly 2 d α * completeSymPoly 2 d β * X ^ d) := by
  simp_rw [completeSymPoly_fin_two_eq_shintaniRankTwo]
  exact summable_shintaniRankTwo_mul_pow hX
/-- $\mathrm{GL}_2 \times \mathrm{GL}_2$ Shintani–Rankin Unfolding Identity on the disk. -/
theorem inv_central_mul_tsum_completeSymPoly_two_eq_localRankinFactor {α β : Fin 2 → ℂ} {X : ℂ}
    (hX : max ‖α 0‖ ‖α 1‖ * max ‖β 0‖ ‖β 1‖ * ‖X‖ < 1) :
    (1 - α 0 * α 1 * β 0 * β 1 * X ^ 2)⁻¹ *
        (∑' d : ℕ, completeSymPoly 2 d α * completeSymPoly 2 d β * X ^ d) =
      localRankinFactor α β X := by
  simp_rw [completeSymPoly_fin_two_eq_shintaniRankTwo]
  rw [inv_central_mul_tsum_shintaniRankTwo hX, localRankinFactor_def,
    localRankinDenom_fin_two_fin_two, mul_inv, mul_inv, mul_inv]
  ring
/-- Joint spectral radius `< 1` across `1 ≤ s.re` under `HasJacquetShalikaBound` in rank `2`. -/
theorem max_norm_mul_cpow_lt_one_of_one_le_re {q θ₁ θ₂ : ℝ} {α β : Fin 2 → ℂ} {s : ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    max ‖α 0‖ ‖α 1‖ * max ‖β 0‖ ‖β 1‖ * ‖(q : ℂ) ^ (-s)‖ < 1 := by
  have hq_pos : 0 < q := hα.q_pos
  have hmax_α : max ‖α 0‖ ‖α 1‖ ≤ q ^ θ₁ := max_le (hα.norm_le_upper 0) (hα.norm_le_upper 1)
  have hmax_β : max ‖β 0‖ ‖β 1‖ ≤ q ^ θ₂ := max_le (hβ.norm_le_upper 0) (hβ.norm_le_upper 1)
  have hmax_β_nn : 0 ≤ max ‖β 0‖ ‖β 1‖ := le_trans (norm_nonneg (β 0)) (le_max_left _ _)
  have hprod1 : max ‖α 0‖ ‖α 1‖ * max ‖β 0‖ ‖β 1‖ ≤ q ^ θ₁ * q ^ θ₂ :=
    mul_le_mul hmax_α hmax_β hmax_β_nn (Real.rpow_pos_of_pos hq_pos θ₁).le
  rw [norm_cpow_neg_eq_rpow_neg_re hq_pos s]
  have hprod2 :
      max ‖α 0‖ ‖α 1‖ * max ‖β 0‖ ‖β 1‖ * q ^ (-s.re) ≤ q ^ θ₁ * q ^ θ₂ * q ^ (-s.re) :=
    mul_le_mul_of_nonneg_right hprod1 (Real.rpow_pos_of_pos hq_pos (-s.re)).le
  have hrpow_eq : q ^ θ₁ * q ^ θ₂ * q ^ (-s.re) = q ^ (θ₁ + θ₂ - s.re) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, sub_eq_add_neg]
  rw [hrpow_eq] at hprod2
  have hlt := rpow_theta_add_sub_le_and_lt_one hα.one_lt_q
    (theta_add_lt_one_of_hasJacquetShalikaBound hα hβ) hs
  exact lt_of_le_of_lt (hprod2.trans hlt.1) hlt.2
/-- Summability of the $\mathrm{GL}_2 \times \mathrm{GL}_2$ Shintani series across `1 ≤ s.re`. -/
theorem summable_completeSymPoly_two_cpow_of_one_le_re {q θ₁ θ₂ : ℝ} {α β : Fin 2 → ℂ} {s : ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    Summable (fun d : ℕ ↦ completeSymPoly 2 d α * completeSymPoly 2 d β * ((q : ℂ) ^ (-s)) ^ d) :=
  summable_completeSymPoly_two_mul_pow (max_norm_mul_cpow_lt_one_of_one_le_re hα hβ hs)
/-- Closed half-plane $\mathrm{GL}_2 \times \mathrm{GL}_2$ Shintani unfolding (`1 ≤ s.re`). -/
theorem tsum_completeSymPoly_two_eq_localRankinL_of_one_le_re {q θ₁ θ₂ : ℝ}
    {α β : Fin 2 → ℂ} {s : ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    (1 - α 0 * α 1 * β 0 * β 1 * ((q : ℂ) ^ (-s)) ^ 2)⁻¹ *
        (∑' d : ℕ, completeSymPoly 2 d α * completeSymPoly 2 d β * ((q : ℂ) ^ (-s)) ^ d) =
        localRankinL q α β s ∧ localRankinL q α β s ≠ 0 := by
  refine ⟨?_, localRankinL_ne_zero_of_one_le_re hα hβ hs⟩
  rw [localRankinL_def]
  exact inv_central_mul_tsum_completeSymPoly_two_eq_localRankinFactor
    (max_norm_mul_cpow_lt_one_of_one_le_re hα hβ hs)
/-- Tempered self-contragredient $\mathrm{GL}_2 \times \mathrm{GL}_2$ identity across `1 ≤ s.re`. -/
theorem tsum_completeSymPoly_two_contragredient_of_isTemperedTuple {q : ℝ} (hq : 1 < q)
    {α : Fin 2 → ℂ} (hα : IsTemperedTuple α) {s : ℂ} (hs : 1 ≤ s.re) :
    (1 - ((q : ℂ) ^ (-s)) ^ 2)⁻¹ *
        (∑' d : ℕ, (‖completeSymPoly 2 d α‖ : ℂ) ^ 2 * ((q : ℂ) ^ (-s)) ^ d) =
      localRankinL q α (contragredientTuple α) s := by
  have hjs : HasJacquetShalikaBound q 0 α := hα.hasJacquetShalikaBound hq le_rfl (by norm_num)
  have hmain := (tsum_completeSymPoly_two_eq_localRankinL_of_one_le_re hjs hjs.contragredient hs).1
  have h0 : α 0 * contragredientTuple α 0 = 1 := by
    rw [contragredientTuple_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα 0]
    norm_num
  have h1 : α 1 * contragredientTuple α 1 = 1 := by
    rw [contragredientTuple_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα 1]
    norm_num
  have hcent :
      α 0 * α 1 * contragredientTuple α 0 * contragredientTuple α 1 * ((q : ℂ) ^ (-s)) ^ 2 =
        ((q : ℂ) ^ (-s)) ^ 2 := by
    linear_combination (α 1 * contragredientTuple α 1 * ((q : ℂ) ^ (-s)) ^ 2) * h0 +
      ((q : ℂ) ^ (-s)) ^ 2 * h1
  have hterm : (fun d : ℕ ↦ completeSymPoly 2 d α * completeSymPoly 2 d (contragredientTuple α) *
      ((q : ℂ) ^ (-s)) ^ d) =
      fun d : ℕ ↦ (‖completeSymPoly 2 d α‖ : ℂ) ^ 2 * ((q : ℂ) ^ (-s)) ^ d := by
    ext d
    rw [completeSymPoly_contragredientTuple, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hcent, hterm] at hmain
  exact hmain

/-! ### 3. Global Unfolded Whittaker Profiles & Contragredient Simple-Pole Dichotomy -/
/-- Global arithmetic Whittaker profile of a generic cuspidal automorphic representation of linear
rank `rankOf ≥ 1` with positive Petersson norm `peterssonNorm > 0`. -/
structure CuspidalWhittakerSeries where
  /-- Linear degree `r ≥ 1` of the underlying cuspidal representation of `GL_r`. -/
  rankOf : ℕ
  /-- Strict positivity `0 < rankOf`. -/
  rankOf_pos : 0 < rankOf
  /-- Arithmetic Whittaker Fourier coefficient sequence `ℕ → ℂ`. -/
  whittakerCoeff : ℕ → ℂ
  /-- Uniform Ramanujan–Selberg coefficient boundedness on `n + 1 ≥ 1`. -/
  ramanujan_bounded : IsRamanujanBounded whittakerCoeff
  /-- Positive Petersson–Whittaker self-correlation mean density. -/
  peterssonNorm : ℝ
  /-- Strict positivity `0 < peterssonNorm`. -/
  peterssonNorm_pos : 0 < peterssonNorm
  /-- Bounded-remainder mean-square asymptotic with density `peterssonNorm`. -/
  self_mean_remainder :
    HasBoundedMeanRemainder
      (fun k ↦ whittakerCoeff k * starRingEnd ℂ (whittakerCoeff k)) (peterssonNorm : ℂ)

namespace CuspidalWhittakerSeries

/-- `peterssonNorm` is uniquely determined by `whittakerCoeff` on `k + 1 ≥ 1`. -/
theorem peterssonNorm_eq_of_whittakerCoeff_eq {P₁ P₂ : CuspidalWhittakerSeries}
    (hW : ∀ k : ℕ, P₁.whittakerCoeff (k + 1) = P₂.whittakerCoeff (k + 1)) :
    P₁.peterssonNorm = P₂.peterssonNorm := by
  have hcongr : HasBoundedMeanRemainder
      (fun k ↦ P₂.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) (P₁.peterssonNorm : ℂ) :=
    P₁.self_mean_remainder.congr fun k ↦ by simp only [hW k]
  exact Complex.ofReal_inj.mp (hcongr.unique P₂.self_mean_remainder)
/-- Extensionality for `CuspidalWhittakerSeries` from `rankOf` and `whittakerCoeff`. -/
theorem ext {P₁ P₂ : CuspidalWhittakerSeries}
    (hr : P₁.rankOf = P₂.rankOf) (hW : P₁.whittakerCoeff = P₂.whittakerCoeff) : P₁ = P₂ := by
  have hp := peterssonNorm_eq_of_whittakerCoeff_eq fun k ↦ congrFun hW (k + 1)
  cases P₁
  cases P₂
  dsimp only at hr hW hp
  subst hr hW hp
  rfl
/-- Every `CuspidalWhittakerSeries` has at least one nonzero coefficient on `n + 1 ≥ 1`. -/
theorem exists_whittakerCoeff_succ_ne_zero (P : CuspidalWhittakerSeries) :
    ∃ n : ℕ, P.whittakerCoeff (n + 1) ≠ 0 := by
  by_contra hall
  have hall_zero : ∀ k : ℕ, P.whittakerCoeff (k + 1) = 0 :=
    fun k ↦ not_ne_iff.mp fun hk ↦ hall ⟨k, hk⟩
  have hzero : HasBoundedMeanRemainder
      (fun k ↦ P.whittakerCoeff k * starRingEnd ℂ (P.whittakerCoeff k)) 0 :=
    hasBoundedMeanRemainder_zero.congr fun k ↦ by simp [hall_zero k]
  exact P.peterssonNorm_pos.ne' (Complex.ofReal_inj.mp (P.self_mean_remainder.unique hzero))
/-- For every `P : CuspidalWhittakerSeries` and `1 < σ`, `(whittakerRankinReal P P σ).re > 0`. -/
theorem whittakerRankinReal_self_re_pos_of_one_lt (P : CuspidalWhittakerSeries) {σ : ℝ}
    (hσ : 1 < σ) : 0 < (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ).re := by
  obtain ⟨n₀, hn₀⟩ := P.exists_whittakerCoeff_succ_ne_zero
  exact whittakerRankinReal_self_re_pos P.ramanujan_bounded hσ hn₀
/-- Contragredient cuspidal Whittaker profile acting by complex conjugation on `whittakerCoeff`. -/
noncomputable def contragredient (P : CuspidalWhittakerSeries) : CuspidalWhittakerSeries where
  rankOf := P.rankOf
  rankOf_pos := P.rankOf_pos
  whittakerCoeff k := starRingEnd ℂ (P.whittakerCoeff k)
  ramanujan_bounded := P.ramanujan_bounded.conj
  peterssonNorm := P.peterssonNorm
  peterssonNorm_pos := P.peterssonNorm_pos
  self_mean_remainder := P.self_mean_remainder.congr fun _ ↦ by
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
/-- `contragredient` preserves `rankOf`. -/
@[scoped simp] theorem contragredient_rankOf (P : CuspidalWhittakerSeries) :
    P.contragredient.rankOf = P.rankOf := rfl
/-- `contragredient` conjugates `whittakerCoeff` pointwise. -/
@[scoped simp] theorem contragredient_whittakerCoeff (P : CuspidalWhittakerSeries) (k : ℕ) :
    P.contragredient.whittakerCoeff k = starRingEnd ℂ (P.whittakerCoeff k) := rfl
/-- `contragredient` preserves `peterssonNorm`. -/
@[scoped simp] theorem contragredient_peterssonNorm (P : CuspidalWhittakerSeries) :
    P.contragredient.peterssonNorm = P.peterssonNorm := rfl
/-- Contragredient duality on `CuspidalWhittakerSeries` is strictly involutive. -/
@[scoped simp] theorem contragredient_contragredient (P : CuspidalWhittakerSeries) :
    P.contragredient.contragredient = P := by
  refine ext rfl ?_
  funext k
  simp [contragredient]
/-- `Function.Involutive` packaging of `CuspidalWhittakerSeries.contragredient`. -/
theorem contragredient_involutive : Function.Involutive contragredient :=
  contragredient_contragredient
/-- Self-correlation unfolded series of `P.contragredient` coincides with that of `P`. -/
@[scoped simp] theorem whittakerRankinReal_contragredient_self (P : CuspidalWhittakerSeries)
    (σ : ℝ) :
    whittakerRankinReal P.contragredient.whittakerCoeff P.contragredient.whittakerCoeff σ =
      whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ := by
  rw [whittakerRankinReal_def, whittakerRankinReal_def]
  refine tsum_congr fun n ↦ ?_
  simp only [whittakerCorrelationTerm_apply, contragredient_whittakerCoeff,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

end CuspidalWhittakerSeries

/-- **Theorem A (Part 1)**: Every self-pair unfolded series has `HasPoleOrderAtOne · 1 κ_P`. -/
theorem hasPoleOrderAtOne_self_whittakerRankin (P : CuspidalWhittakerSeries) :
    HasPoleOrderAtOne (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
      1 (P.peterssonNorm : ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.mpr P.peterssonNorm_pos.ne', ?_⟩
  refine (tendsto_sub_one_mul_whittakerRankinReal P.self_mean_remainder).congr fun σ ↦ ?_
  rw [zpow_one]
/-- Existential `HasPoleOrder · 1` for every self-pair unfolded Whittaker series. -/
theorem hasPoleOrder_self_whittakerRankin (P : CuspidalWhittakerSeries) :
    HasPoleOrder (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff) 1 :=
  (hasPoleOrderAtOne_self_whittakerRankin P).hasPoleOrder
/-- `whittakerRankinReal P.whittakerCoeff P.whittakerCoeff` has no pole order `m ≠ 1`. -/
theorem not_hasPoleOrder_self_whittakerRankin_of_ne_one (P : CuspidalWhittakerSeries)
    {m : ℤ} (hm : m ≠ 1) :
    ¬ HasPoleOrder (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff) m :=
  fun h ↦ hm (h.unique (hasPoleOrder_self_whittakerRankin P))
private lemma continuous_ofReal_rpow_neg {q : ℝ} (hq : 0 < q) :
    Continuous (fun σ : ℝ ↦ (q : ℂ) ^ (-(σ : ℂ))) := by
  have hexp : Continuous (fun σ : ℝ ↦ Real.exp (Real.log q * (-σ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_neg)
  have hrpow : Continuous (fun σ : ℝ ↦ q ^ (-σ)) :=
    hexp.congr fun σ ↦ (Real.rpow_def_of_pos hq (-σ)).symm
  refine (Complex.continuous_ofReal.comp hrpow).congr fun σ ↦ ?_
  simp only [Function.comp_apply]
  rw [Complex.ofReal_cpow hq.le (-σ), Complex.ofReal_neg]
private lemma continuous_finset_prod_complex {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun σ : ℝ ↦ ∏ i ∈ S, f i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ))
  | @insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hmul.congr fun σ ↦ by rw [Pi.mul_apply, Finset.prod_insert ha]
private lemma continuous_localRankinDenom_cpow {n m : ℕ} {q : ℝ} (hq : 0 < q)
    (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Continuous (fun σ : ℝ ↦ localRankinDenom α β ((q : ℂ) ^ (-(σ : ℂ)))) := by
  simp_rw [localRankinDenom_def]
  refine continuous_finset_prod_complex Finset.univ fun _ _ ↦ ?_
  refine continuous_finset_prod_complex Finset.univ fun _ _ ↦ ?_
  exact continuous_const.sub (continuous_const.mul (continuous_ofReal_rpow_neg hq))
/-- **Jacquet–Shalika Local Regularity at $s = 1$**: under `HasJacquetShalikaBound`, the real-axis
local Euler factor `σ ↦ localRankinL q α β (σ : ℂ)` satisfies `IsRegularNonvanishingAtOne`. -/
theorem isRegularNonvanishingAtOne_localRankinL {n m : ℕ} {q θ₁ θ₂ : ℝ}
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) :
    IsRegularNonvanishingAtOne (fun σ : ℝ ↦ localRankinL q α β (σ : ℂ)) := by
  have h1_ne : localRankinL q α β ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_one]
    exact localRankinL_one_ne_zero hα hβ
  have hden_ne : localRankinDenom α β ((q : ℂ) ^ (-((1 : ℝ) : ℂ))) ≠ 0 := by
    rw [Complex.ofReal_one]
    exact localRankinDenom_cpow_ne_zero_of_one_le_re hα hβ (by simp)
  have hcont_den := continuous_localRankinDenom_cpow hα.q_pos α β
  exact ⟨h1_ne, tendsto_nhdsWithin_of_tendsto_nhds ((hcont_den.tendsto 1).inv₀ hden_ne)⟩
/-- Prime specialization of `isRegularNonvanishingAtOne_localRankinL` for `p : Nat.Primes`. -/
theorem isRegularNonvanishingAtOne_prime_localRankinL {n m : ℕ} (p : Nat.Primes)
    {θ₁ θ₂ : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : HasJacquetShalikaBound (p : ℝ) θ₁ α) (hβ : HasJacquetShalikaBound (p : ℝ) θ₂ β) :
    IsRegularNonvanishingAtOne (fun σ : ℝ ↦ localRankinL (p : ℝ) α β (σ : ℂ)) :=
  isRegularNonvanishingAtOne_localRankinL hα hβ
/-- **Theorem A (Part 2 — Partial Rankin–Selberg Bad-Place Simple-Pole Theorem)**: removing any
Jacquet–Shalika-bounded finite set `S` of primes preserves `HasPoleOrderAtOne · 1` with explicit
nonzero residue `(P.peterssonNorm : ℂ) * ∏ p ∈ S, localRankinDenom (α p) (β p) (p⁻¹)`. -/
theorem hasPoleOrderAtOne_partial_self_whittakerRankin {n m : ℕ}
    (P : CuspidalWhittakerSeries) (S : Finset Nat.Primes)
    (θ₁ θ₂ : Nat.Primes → ℝ) (α : Nat.Primes → Fin n → ℂ) (β : Nat.Primes → Fin m → ℂ)
    (hα : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α p))
    (hβ : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β p)) :
    HasPoleOrderAtOne
      (partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
        (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)) S) 1
      ((P.peterssonNorm : ℂ) *
        ∏ p ∈ S, localRankinDenom (α p) (β p) ((p : ℂ) ^ (-(1 : ℂ)))) := by
  let L_loc : Nat.Primes → ℝ → ℂ := fun p σ ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)
  have hev : partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff) L_loc ∅
      =ᶠ[nhdsWithin 1 (Set.Ioi 1)] whittakerRankinReal P.whittakerCoeff P.whittakerCoeff :=
    Filter.Eventually.of_forall fun σ ↦ partialEulerProduct_empty _ _ σ
  have hbase :=
    (HasPoleOrderAtOne.congr_eventually hev).mpr (hasPoleOrderAtOne_self_whittakerRankin P)
  have hstep := hasPoleOrderAtOne_partialEulerProduct_subset (Finset.empty_subset S)
    (fun p hp ↦ isRegularNonvanishingAtOne_prime_localRankinL p
      (hα p (Finset.mem_sdiff.mp hp).1) (hβ p (Finset.mem_sdiff.mp hp).1)) hbase
  have hcoeff : (P.peterssonNorm : ℂ) * (∏ p ∈ S \ ∅, (L_loc p 1)⁻¹) =
      (P.peterssonNorm : ℂ) * ∏ p ∈ S, localRankinDenom (α p) (β p) ((p : ℂ) ^ (-(1 : ℂ))) := by
    rw [Finset.sdiff_empty]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp only [L_loc]
    rw [localRankinL_def, localRankinFactor_def, inv_inv, Complex.ofReal_one,
      Complex.ofReal_natCast]
  rwa [hcoeff] at hstep
/-- Existential `HasPoleOrder · 1` form of the partial bad-place simple-pole theorem. -/
theorem hasPoleOrder_partial_self_whittakerRankin {n m : ℕ}
    (P : CuspidalWhittakerSeries) (S : Finset Nat.Primes)
    (θ₁ θ₂ : Nat.Primes → ℝ) (α : Nat.Primes → Fin n → ℂ) (β : Nat.Primes → Fin m → ℂ)
    (hα : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α p))
    (hβ : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β p)) :
    HasPoleOrder
      (partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
        (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)) S) 1 :=
  (hasPoleOrderAtOne_partial_self_whittakerRankin P S θ₁ θ₂ α β hα hβ).hasPoleOrder
/-- Symmetric bad-place pole-order invariance across arbitrary finite prime sets `S₁, S₂`. -/
theorem hasPoleOrder_partial_whittakerRankin_iff_of_finset {n m : ℕ}
    (P₁ P₂ : CuspidalWhittakerSeries) (S₁ S₂ : Finset Nat.Primes) (ord : ℤ)
    (θ₁ θ₂ : Nat.Primes → ℝ) (α : Nat.Primes → Fin n → ℂ) (β : Nat.Primes → Fin m → ℂ)
    (hα : ∀ p : Nat.Primes, p ∉ S₁ ∩ S₂ → HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α p))
    (hβ : ∀ p : Nat.Primes, p ∉ S₁ ∩ S₂ → HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β p)) :
    HasPoleOrder
        (partialEulerProduct (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff)
          (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)) S₁) ord ↔
      HasPoleOrder
        (partialEulerProduct (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff)
          (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)) S₂) ord :=
  hasPoleOrder_partialEulerProduct_iff S₁ S₂ ord fun p hp ↦
    isRegularNonvanishingAtOne_prime_localRankinL p (hα p hp) (hβ p hp)
/-- Asymptotic Rankin–Selberg orthogonality of two cuspidal Whittaker profiles (density `0`). -/
def AreRankinOrthogonal (P₁ P₂ : CuspidalWhittakerSeries) : Prop :=
  HasBoundedMeanRemainder (fun k ↦ P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) 0
/-- Definitional unfolding of `AreRankinOrthogonal`. -/
theorem areRankinOrthogonal_def (P₁ P₂ : CuspidalWhittakerSeries) :
    AreRankinOrthogonal P₁ P₂ = HasBoundedMeanRemainder
      (fun k ↦ P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) 0 := rfl
/-- Hermitian symmetry of `AreRankinOrthogonal`. -/
theorem AreRankinOrthogonal.symm {P₁ P₂ : CuspidalWhittakerSeries}
    (h : AreRankinOrthogonal P₁ P₂) : AreRankinOrthogonal P₂ P₁ := by
  have hc : HasBoundedMeanRemainder
      (fun k ↦ starRingEnd ℂ (P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k))) 0 := by
    simpa only [map_zero] using h.conj
  exact hc.congr fun k ↦ whittakerPairCoeff_conj P₁.whittakerCoeff P₂.whittakerCoeff (k + 1)
/-- Symmetric equivalence `AreRankinOrthogonal P₁ P₂ ↔ AreRankinOrthogonal P₂ P₁`. -/
theorem areRankinOrthogonal_comm (P₁ P₂ : CuspidalWhittakerSeries) :
    AreRankinOrthogonal P₁ P₂ ↔ AreRankinOrthogonal P₂ P₁ :=
  ⟨AreRankinOrthogonal.symm, AreRankinOrthogonal.symm⟩
/-- Irreflexivity of `AreRankinOrthogonal`: no profile is Rankin-orthogonal to itself. -/
theorem not_areRankinOrthogonal_self (P : CuspidalWhittakerSeries) :
    ¬ AreRankinOrthogonal P P :=
  fun horth ↦ P.peterssonNorm_pos.ne' (Complex.ofReal_inj.mp (P.self_mean_remainder.unique horth))
/-- **Theorem B (Part 1)**: Orthogonal pairs have no positive integer pole order `0 < m` at `1⁺`. -/
theorem not_hasPoleOrder_of_pos_of_areRankinOrthogonal {P₁ P₂ : CuspidalWhittakerSeries}
    (horth : AreRankinOrthogonal P₁ P₂) {m : ℤ} (hm : 0 < m) :
    ¬ HasPoleOrder (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) m := by
  rintro ⟨c, hc⟩
  obtain ⟨M, _, hM⟩ := exists_norm_whittakerRankinReal_le_orthog horth
  have hev1 := (hc.tendsto_norm_atTop_of_pos hm).eventually_ge_atTop (M + 1)
  have hev2 : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
      ‖whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff σ‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact hM σ hσ
  have hneBot : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨σ, h1, h2⟩ := (hev1.and hev2).exists
  linarith
/-- If `AreRankinOrthogonal P₁ P₂`, then `whittakerRankinReal P₁ P₂` has NO simple pole at `1⁺`. -/
theorem not_hasPoleOrder_one_of_areRankinOrthogonal {P₁ P₂ : CuspidalWhittakerSeries}
    (horth : AreRankinOrthogonal P₁ P₂) :
    ¬ HasPoleOrder (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) 1 :=
  not_hasPoleOrder_of_pos_of_areRankinOrthogonal horth zero_lt_one
/-- Partial Euler-product absence of a simple pole for any orthogonal pair `(P₁, P₂)`. -/
theorem not_hasPoleOrder_one_partial_of_areRankinOrthogonal {n m : ℕ}
    {P₁ P₂ : CuspidalWhittakerSeries} (horth : AreRankinOrthogonal P₁ P₂)
    (S : Finset Nat.Primes) (θ₁ θ₂ : Nat.Primes → ℝ)
    (α : Nat.Primes → Fin n → ℂ) (β : Nat.Primes → Fin m → ℂ)
    (hα : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α p))
    (hβ : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β p)) :
    ¬ HasPoleOrder
        (partialEulerProduct (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff)
          (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)) S) 1 := by
  let L_loc : Nat.Primes → ℝ → ℂ := fun p σ ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)
  have hiff := hasPoleOrder_partialEulerProduct_iff_of_subset
    (F := whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) (L_loc := L_loc) (m := 1)
    (Finset.empty_subset S) fun p hp ↦
      isRegularNonvanishingAtOne_prime_localRankinL p
        (hα p (Finset.mem_sdiff.mp hp).1) (hβ p (Finset.mem_sdiff.mp hp).1)
  have hev : partialEulerProduct (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) L_loc ∅
      =ᶠ[nhdsWithin 1 (Set.Ioi 1)] whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff :=
    Filter.Eventually.of_forall fun σ ↦ partialEulerProduct_empty _ _ σ
  exact fun hpole ↦ not_hasPoleOrder_one_of_areRankinOrthogonal horth
    ((HasPoleOrder.congr_eventually hev).mp (hiff.mpr hpole))
/-- **Theorem B (Part 2)**: Nonzero Abel value at `σ = 1` gives `HasPoleOrderAtOne · 0`. -/
theorem hasPoleOrderAtOne_zero_of_areRankinOrthogonal {P₁ P₂ : CuspidalWhittakerSeries}
    (horth : AreRankinOrthogonal P₁ P₂)
    (hval : abelDirichletSeries
      (fun k ↦ P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) 1 ≠ 0) :
    HasPoleOrderAtOne (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) 0
      (abelDirichletSeries
        (fun k ↦ P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) 1) :=
  (hasPoleOrderAtOne_zero_iff _ _).mpr ⟨hval, tendsto_whittakerRankinReal_orthog horth⟩
/-- Existential `HasPoleOrder · 0` for any orthogonal pair with nonzero Abel value at `σ = 1`. -/
theorem hasPoleOrder_zero_of_areRankinOrthogonal {P₁ P₂ : CuspidalWhittakerSeries}
    (horth : AreRankinOrthogonal P₁ P₂)
    (hval : abelDirichletSeries
      (fun k ↦ P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) 1 ≠ 0) :
    HasPoleOrder (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) 0 :=
  (hasPoleOrderAtOne_zero_of_areRankinOrthogonal horth hval).hasPoleOrder
/-- Partial Euler-product transfer of `HasPoleOrder · 0` across any Jacquet–Shalika-bounded `S`. -/
theorem hasPoleOrder_zero_partial_of_areRankinOrthogonal {n m : ℕ}
    {P₁ P₂ : CuspidalWhittakerSeries} (horth : AreRankinOrthogonal P₁ P₂)
    (hval : abelDirichletSeries
      (fun k ↦ P₁.whittakerCoeff k * starRingEnd ℂ (P₂.whittakerCoeff k)) 1 ≠ 0)
    (S : Finset Nat.Primes) (θ₁ θ₂ : Nat.Primes → ℝ)
    (α : Nat.Primes → Fin n → ℂ) (β : Nat.Primes → Fin m → ℂ)
    (hα : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α p))
    (hβ : ∀ p ∈ S, HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β p)) :
    HasPoleOrder
      (partialEulerProduct (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff)
        (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)) S) 0 := by
  let L_loc : Nat.Primes → ℝ → ℂ := fun p σ ↦ localRankinL (p : ℝ) (α p) (β p) (σ : ℂ)
  have hiff := hasPoleOrder_partialEulerProduct_iff_of_subset
    (F := whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) (L_loc := L_loc) (m := 0)
    (Finset.empty_subset S) fun p hp ↦
      isRegularNonvanishingAtOne_prime_localRankinL p
        (hα p (Finset.mem_sdiff.mp hp).1) (hβ p (Finset.mem_sdiff.mp hp).1)
  have hev : partialEulerProduct (whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff) L_loc ∅
      =ᶠ[nhdsWithin 1 (Set.Ioi 1)] whittakerRankinReal P₁.whittakerCoeff P₂.whittakerCoeff :=
    Filter.Eventually.of_forall fun σ ↦ partialEulerProduct_empty _ _ σ
  exact hiff.mp ((HasPoleOrder.congr_eventually hev).mpr
    (hasPoleOrder_zero_of_areRankinOrthogonal horth hval))
/-- Every pairwise-orthogonal indexed family `fam : ι → CuspidalWhittakerSeries` is injective. -/
theorem injective_of_pairwise_areRankinOrthogonal {ι : Type*}
    {fam : ι → CuspidalWhittakerSeries}
    (horth : ∀ i j : ι, i ≠ j → AreRankinOrthogonal (fam i) (fam j)) :
    Function.Injective fam := by
  intro i j hij
  by_contra hne
  have ho := horth i j hne
  rw [hij] at ho
  exact not_areRankinOrthogonal_self (fam j) ho
/-- **Theorem B (Part 3 — Global Simple-Pole Contragredient Dichotomy)**: on any pairwise
Rankin-orthogonal family `fam`, `HasPoleOrder (whittakerRankinReal (fam i) (fam j)) 1 ↔ i = j`. -/
theorem hasPoleOrder_one_whittakerRankin_iff_eq {ι : Type*} {fam : ι → CuspidalWhittakerSeries}
    (horth : ∀ i j : ι, i ≠ j → AreRankinOrthogonal (fam i) (fam j)) (i j : ι) :
    HasPoleOrder (whittakerRankinReal (fam i).whittakerCoeff (fam j).whittakerCoeff) 1 ↔
      i = j := by
  refine ⟨fun hpole ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    exact not_hasPoleOrder_one_of_areRankinOrthogonal (horth i j hne) hpole
  · subst heq
    exact hasPoleOrder_self_whittakerRankin (fam i)
/-- **Partial Euler-Product Simple-Pole Contragredient Dichotomy** across any finite `S`. -/
theorem hasPoleOrder_one_partial_whittakerRankin_iff_eq {ι : Type*} {n m : ℕ}
    {fam : ι → CuspidalWhittakerSeries}
    (horth : ∀ i j : ι, i ≠ j → AreRankinOrthogonal (fam i) (fam j))
    (S : Finset Nat.Primes) (θ₁ θ₂ : Nat.Primes → ℝ)
    (α : ι → Nat.Primes → Fin n → ℂ) (β : ι → Nat.Primes → Fin m → ℂ)
    (hα : ∀ (i : ι) (p : Nat.Primes), p ∈ S → HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α i p))
    (hβ : ∀ (j : ι) (p : Nat.Primes), p ∈ S → HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β j p))
    (i j : ι) :
    HasPoleOrder
        (partialEulerProduct
          (whittakerRankinReal (fam i).whittakerCoeff (fam j).whittakerCoeff)
          (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α i p) (β j p) (σ : ℂ)) S) 1 ↔
      i = j := by
  refine ⟨fun hpole ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    exact not_hasPoleOrder_one_partial_of_areRankinOrthogonal (horth i j hne) S θ₁ θ₂
      (α i) (β j) (hα i) (hβ j) hpole
  · subst heq
    exact hasPoleOrder_partial_self_whittakerRankin (fam i) S θ₁ θ₂ (α i) (β i) (hα i) (hβ i)
/-- Bilinear `L(s, π_i × π_j)` contragredient form of the simple-pole dichotomy (`i = dual j`). -/
theorem hasPoleOrder_one_bilinear_contragredient_iff {ι : Type*}
    {fam : ι → CuspidalWhittakerSeries}
    (horth : ∀ i j : ι, i ≠ j → AreRankinOrthogonal (fam i) (fam j))
    {dual : ι → ι} (hdual : ∀ j : ι, fam (dual j) = (fam j).contragredient) (i j : ι) :
    HasPoleOrder
        (whittakerRankinReal (fam i).whittakerCoeff (fam j).contragredient.whittakerCoeff) 1 ↔
      i = dual j := by
  rw [← hdual j]
  exact hasPoleOrder_one_whittakerRankin_iff_eq horth i (dual j)

/-! ### 4. Concrete `0`-Axiom Ground Producers, Orthogonal `Fin 3` Family, and Stein Sharpness -/
/-- Concrete rank-`1` cuspidal Whittaker profile from `unitWhittaker` (`peterssonNorm = 1`). -/
noncomputable def gl1TrivialProfile : CuspidalWhittakerSeries where
  rankOf := 1
  rankOf_pos := by decide
  whittakerCoeff := unitWhittaker
  ramanujan_bounded := isRamanujanBounded_unitWhittaker
  peterssonNorm := 1
  peterssonNorm_pos := zero_lt_one
  self_mean_remainder :=
    hasBoundedMeanRemainder_unitWhittaker.congr fun _ ↦ by simp [unitWhittaker_apply]
/-- Concrete rank-`2` cuspidal Whittaker profile from `altWhittaker` (`peterssonNorm = 1`). -/
noncomputable def gl2AlternatingProfile : CuspidalWhittakerSeries where
  rankOf := 2
  rankOf_pos := by decide
  whittakerCoeff := altWhittaker
  ramanujan_bounded := isRamanujanBounded_altWhittaker
  peterssonNorm := 1
  peterssonNorm_pos := zero_lt_one
  self_mean_remainder := by simpa only [Complex.ofReal_one] using hasBoundedMeanRemainder_alt_self
/-- Concrete rank-`3` cuspidal Whittaker profile from `modFourWhittaker` (`peterssonNorm = 1/2`). -/
noncomputable def gl3ModFourProfile : CuspidalWhittakerSeries where
  rankOf := 3
  rankOf_pos := by decide
  whittakerCoeff := modFourWhittaker
  ramanujan_bounded := isRamanujanBounded_modFourWhittaker
  peterssonNorm := 1 / 2
  peterssonNorm_pos := by norm_num
  self_mean_remainder := by
    have hcast : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [hcast]
    exact hasBoundedMeanRemainder_modFour_self
/-- `gl1TrivialProfile` is self-contragredient. -/
@[scoped simp] theorem gl1TrivialProfile_contragredient :
    gl1TrivialProfile.contragredient = gl1TrivialProfile :=
  CuspidalWhittakerSeries.ext rfl
    (funext fun _ ↦ by simp [CuspidalWhittakerSeries.contragredient, gl1TrivialProfile,
      unitWhittaker_apply])
/-- `gl2AlternatingProfile` is self-contragredient. -/
@[scoped simp] theorem gl2AlternatingProfile_contragredient :
    gl2AlternatingProfile.contragredient = gl2AlternatingProfile :=
  CuspidalWhittakerSeries.ext rfl
    (funext fun _ ↦ by simp [CuspidalWhittakerSeries.contragredient, gl2AlternatingProfile,
      altWhittaker_apply])
/-- `gl3ModFourProfile` is self-contragredient. -/
@[scoped simp] theorem gl3ModFourProfile_contragredient :
    gl3ModFourProfile.contragredient = gl3ModFourProfile := by
  refine CuspidalWhittakerSeries.ext rfl (funext fun k ↦ ?_)
  change starRingEnd ℂ (modFourWhittaker k) = modFourWhittaker k
  rw [modFourWhittaker_apply]
  split_ifs
  · simp
  · simp
  · simp
/-- `gl1TrivialProfile` and `gl2AlternatingProfile` are Rankin-orthogonal. -/
theorem areRankinOrthogonal_gl1_gl2 : AreRankinOrthogonal gl1TrivialProfile gl2AlternatingProfile :=
  hasBoundedMeanRemainder_unit_alt_orthog
/-- `gl1TrivialProfile` and `gl3ModFourProfile` are Rankin-orthogonal. -/
theorem areRankinOrthogonal_gl1_gl3 : AreRankinOrthogonal gl1TrivialProfile gl3ModFourProfile :=
  hasBoundedMeanRemainder_unit_modFour_orthog
/-- `gl2AlternatingProfile` and `gl3ModFourProfile` are Rankin-orthogonal. -/
theorem areRankinOrthogonal_gl2_gl3 :
    AreRankinOrthogonal gl2AlternatingProfile gl3ModFourProfile :=
  hasBoundedMeanRemainder_alt_modFour_orthog
private lemma partialSum_altWhittaker_re_nonpos (m : ℕ) : (partialSum altWhittaker m).re ≤ 0 := by
  have hpair : ∀ k : ℕ, partialSum altWhittaker (2 * k) = 0 ∧
      partialSum altWhittaker (2 * k + 1) = -1 := fun k ↦ by
    induction k with
    | zero => simp [partialSum_def, altWhittaker_apply]
    | succ k ih =>
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have heven : altWhittaker (2 * k + 2) = 1 := by
        simp only [altWhittaker_apply, show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
        norm_num
      have hodd : altWhittaker (2 * (k + 1) + 1) = -1 := by
        simp only [altWhittaker_apply, pow_add, pow_mul]
        norm_num
      refine ⟨?_, ?_⟩
      · rw [h1, partialSum_succ, ih.2, show 2 * k + 1 + 1 = 2 * k + 2 by omega, heven]
        ring
      · rw [partialSum_succ, h1, partialSum_succ, ih.2,
          show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega, heven, hodd]
        ring
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [(hpair k).1]
    norm_num
  · rw [(hpair k).2]
    norm_num
/-- Nonvanishing of `abelDirichletSeries` at `1` on `(gl1TrivialProfile, gl2AlternatingProfile)`. -/
theorem abelDirichletSeries_gl1_gl2_at_one_ne_zero :
    abelDirichletSeries
        (fun k ↦ gl1TrivialProfile.whittakerCoeff k *
          starRingEnd ℂ (gl2AlternatingProfile.whittakerCoeff k)) 1 ≠ 0 := by
  have hseq : (fun k ↦ gl1TrivialProfile.whittakerCoeff k *
      starRingEnd ℂ (gl2AlternatingProfile.whittakerCoeff k)) = altWhittaker :=
    funext fun _ ↦ by
      simp [gl1TrivialProfile, gl2AlternatingProfile, unitWhittaker_apply, altWhittaker_apply]
  rw [hseq]
  have hs := summable_abelDirichletTerm hasBoundedMeanRemainder_altWhittaker zero_lt_one
  have hs_neg : Summable (fun n : ℕ ↦ -(abelDirichletTerm altWhittaker 1 n).re) :=
    (Complex.reCLM.summable hs).neg
  have hterm_nn : ∀ n : ℕ, 0 ≤ -(abelDirichletTerm altWhittaker 1 n).re := fun n ↦ by
    rw [abelDirichletTerm_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg (partialSum_altWhittaker_re_nonpos (n + 1))
      (abelWeightDiff_nonneg zero_le_one n)
  have h0 : (1 / 2 : ℝ) ≤ -(abelDirichletTerm altWhittaker 1 0).re := by
    rw [abelDirichletTerm_apply, partialSum_def, Finset.range_one, Finset.sum_singleton,
      altWhittaker_apply,
      pow_one, abelWeightDiff_apply]
    norm_num
  have htsum_ge : (1 / 2 : ℝ) ≤ ∑' n : ℕ, -(abelDirichletTerm altWhittaker 1 n).re :=
    h0.trans (hs_neg.le_tsum 0 fun n _ ↦ hterm_nn n)
  have hre_eq : (∑' n : ℕ, -(abelDirichletTerm altWhittaker 1 n).re) =
      -(abelDirichletSeries altWhittaker 1).re := by
    rw [tsum_neg, abelDirichletSeries_def]
    simpa only [Complex.reCLM_apply] using congrArg Neg.neg (Complex.reCLM.map_tsum hs).symm
  rw [hre_eq] at htsum_ge
  intro hzero
  rw [hzero, Complex.zero_re, neg_zero] at htsum_ge
  linarith
/-- Concrete witness of `HasPoleOrder · 0` on `(gl1TrivialProfile, gl2AlternatingProfile)`. -/
theorem hasPoleOrder_zero_gl1_gl2 :
    HasPoleOrder
      (whittakerRankinReal gl1TrivialProfile.whittakerCoeff gl2AlternatingProfile.whittakerCoeff)
      0 :=
  hasPoleOrder_zero_of_areRankinOrthogonal areRankinOrthogonal_gl1_gl2
    abelDirichletSeries_gl1_gl2_at_one_ne_zero
/-- Multi-rank (`1, 2, 3`) orthogonal family `Fin 3 → CuspidalWhittakerSeries`. -/
noncomputable def canonicalProfileFamily : Fin 3 → CuspidalWhittakerSeries
  | 0 => gl1TrivialProfile
  | 1 => gl2AlternatingProfile
  | 2 => gl3ModFourProfile
/-- Linear degree `(canonicalProfileFamily i).rankOf` equals `i.val + 1` (`1, 2, 3`). -/
@[scoped simp] theorem canonicalProfileFamily_rankOf (i : Fin 3) :
    (canonicalProfileFamily i).rankOf = i.val + 1 := by
  fin_cases i
  · rfl
  · rfl
  · rfl
/-- Pairwise Rankin orthogonality across all distinct indices `i ≠ j` in `Fin 3`. -/
theorem areRankinOrthogonal_canonicalProfileFamily {i j : Fin 3} (hij : i ≠ j) :
    AreRankinOrthogonal (canonicalProfileFamily i) (canonicalProfileFamily j) := by
  fin_cases i
  · fin_cases j
    · exact False.elim (hij rfl)
    · exact areRankinOrthogonal_gl1_gl2
    · exact areRankinOrthogonal_gl1_gl3
  · fin_cases j
    · exact areRankinOrthogonal_gl1_gl2.symm
    · exact False.elim (hij rfl)
    · exact areRankinOrthogonal_gl2_gl3
  · fin_cases j
    · exact areRankinOrthogonal_gl1_gl3.symm
    · exact areRankinOrthogonal_gl2_gl3.symm
    · exact False.elim (hij rfl)
/-- Unconditional `Fin 3` simple-pole contragredient dichotomy on `canonicalProfileFamily`. -/
theorem hasPoleOrder_one_canonicalProfileFamily_iff (i j : Fin 3) :
    HasPoleOrder
        (whittakerRankinReal (canonicalProfileFamily i).whittakerCoeff
          (canonicalProfileFamily j).whittakerCoeff) 1 ↔ i = j :=
  hasPoleOrder_one_whittakerRankin_iff_eq
    (fun _ _ hne ↦ areRankinOrthogonal_canonicalProfileFamily hne) i j
/-- Partial Euler-product `Fin 3` simple-pole dichotomy on `canonicalProfileFamily`. -/
theorem hasPoleOrder_one_partial_canonicalProfileFamily_iff {n m : ℕ}
    (S : Finset Nat.Primes) (θ₁ θ₂ : Nat.Primes → ℝ)
    (α : Fin 3 → Nat.Primes → Fin n → ℂ) (β : Fin 3 → Nat.Primes → Fin m → ℂ)
    (hα : ∀ (i : Fin 3) (p : Nat.Primes), p ∈ S → HasJacquetShalikaBound (p : ℝ) (θ₁ p) (α i p))
    (hβ : ∀ (j : Fin 3) (p : Nat.Primes), p ∈ S → HasJacquetShalikaBound (p : ℝ) (θ₂ p) (β j p))
    (i j : Fin 3) :
    HasPoleOrder
        (partialEulerProduct
          (whittakerRankinReal (canonicalProfileFamily i).whittakerCoeff
            (canonicalProfileFamily j).whittakerCoeff)
          (fun (p : Nat.Primes) (σ : ℝ) ↦ localRankinL (p : ℝ) (α i p) (β j p) (σ : ℂ)) S) 1 ↔
      i = j :=
  hasPoleOrder_one_partial_whittakerRankin_iff_eq
    (fun _ _ hne ↦ areRankinOrthogonal_canonicalProfileFamily hne) S θ₁ θ₂ α β hα hβ i j
/-- Nonvanishing cofactor of `localRankinDenom steinBoundaryTuple steinBoundaryTuple (4^{-σ})`. -/
noncomputable def steinRegularCofactor (σ : ℝ) : ℂ :=
  (1 + (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ)) * (1 - (((4 : ℝ) ^ (-σ) : ℝ) : ℂ)) ^ 2 *
    (1 - (1 / 4 : ℂ) * (((4 : ℝ) ^ (-σ) : ℝ) : ℂ))
/-- Unfolding formula for `steinRegularCofactor`. -/
@[scoped simp] theorem steinRegularCofactor_apply (σ : ℝ) :
    steinRegularCofactor σ =
      (1 + (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ)) * (1 - (((4 : ℝ) ^ (-σ) : ℝ) : ℂ)) ^ 2 *
        (1 - (1 / 4 : ℂ) * (((4 : ℝ) ^ (-σ) : ℝ) : ℂ)) := rfl
private lemma steinRegularCofactor_one : steinRegularCofactor 1 = (135 / 128 : ℂ) := by
  rw [steinRegularCofactor_apply, sub_self, Real.rpow_zero, Real.rpow_neg_one]
  norm_num
/-- `steinRegularCofactor` is regular and nonvanishing at `σ = 1⁺` (`value = 135 / 128`). -/
theorem isRegularNonvanishingAtOne_steinRegularCofactor :
    IsRegularNonvanishingAtOne steinRegularCofactor := by
  have h1_ne : steinRegularCofactor 1 ≠ 0 := by
    rw [steinRegularCofactor_one]
    norm_num
  have hc2 : Continuous (fun σ : ℝ ↦ (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).congr
        fun σ ↦ (Real.rpow_def_of_pos zero_lt_two (1 - σ)).symm)
  have hc4 : Continuous (fun σ : ℝ ↦ (((4 : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_neg)).congr
        fun σ ↦ (Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 4) (-σ)).symm)
  have hcont : Continuous steinRegularCofactor :=
    ((continuous_const.add hc2).mul ((continuous_const.sub hc4).pow 2)).mul
      (continuous_const.sub (continuous_const.mul hc4))
  exact ⟨h1_ne, tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)⟩
/-- Real-axis factorization of the Stein boundary $\theta = \frac{1}{2}$ denominator at $q = 4$. -/
theorem localRankinDenom_steinBoundaryTuple_cpow_eq (σ : ℝ) :
    localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))) =
      vanishingDyadicInvFactor σ * steinRegularCofactor σ := by
  have h4c : ((4 : ℂ) ^ (-(σ : ℂ))) = (((4 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) from rfl,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4) (-σ), Complex.ofReal_neg]
  have h4_mul : (4 : ℝ) * (4 : ℝ) ^ (-σ) = ((2 : ℝ) ^ (1 - σ)) ^ 2 := by
    have hstep1 : (4 : ℝ) * (4 : ℝ) ^ (-σ) = (4 : ℝ) ^ (1 - σ) := by
      nth_rw 1 [← Real.rpow_one 4]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 4), sub_eq_add_neg]
    have hstep2 : (4 : ℝ) ^ (1 - σ) = ((2 : ℝ) ^ (1 - σ)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    exact hstep1.trans hstep2
  have h4_c : (4 : ℂ) * (((4 : ℝ) ^ (-σ) : ℝ) : ℂ) = ((((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ)) ^ 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow] using
      congrArg (fun x : ℝ ↦ (x : ℂ)) h4_mul
  rw [h4c, localRankinDenom_fin_two_fin_two, vanishingDyadicInvFactor_apply,
    steinRegularCofactor_apply]
  simp only [steinBoundaryTuple_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -((1 - (((4 : ℝ) ^ (-σ) : ℝ) : ℂ)) ^ 2 *
    (1 - (1 / 4 : ℂ) * (((4 : ℝ) ^ (-σ) : ℝ) : ℂ))) * h4_c
/-- At the Stein boundary $\theta = \frac{1}{2}$ ($q = 4$), `localRankinDenom` has order `-1`. -/
theorem hasPoleOrderAtOne_steinBoundary_denom :
    HasPoleOrderAtOne
      (fun σ : ℝ ↦
        localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))))
      (-1) (((Real.log 2 : ℝ) : ℂ) * (135 / 128 : ℂ)) := by
  have hvan : HasPoleOrderAtOne vanishingDyadicInvFactor (-1) ((Real.log 2 : ℝ) : ℂ) := by
    have hinv := hasPoleOrderAtOne_badDyadicFactor.inv
    rw [Complex.ofReal_inv, inv_inv] at hinv
    have hev : (fun σ : ℝ ↦ (badDyadicFactor σ)⁻¹) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
        vanishingDyadicInvFactor :=
      Filter.Eventually.of_forall fun σ ↦ by
        dsimp only
        rw [badDyadicFactor_apply, vanishingDyadicInvFactor_apply, inv_inv]
    exact (HasPoleOrderAtOne.congr_eventually hev).mp hinv
  have hcof : HasPoleOrderAtOne steinRegularCofactor 0 (135 / 128 : ℂ) := by
    have hr := isRegularNonvanishingAtOne_steinRegularCofactor.hasPoleOrderAtOne
    rwa [steinRegularCofactor_one] at hr
  have hmul := hvan.mul hcof
  rw [add_zero] at hmul
  have heq : (fun σ : ℝ ↦ vanishingDyadicInvFactor σ * steinRegularCofactor σ)
      =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      (fun σ : ℝ ↦ localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ)))) :=
    Filter.Eventually.of_forall fun σ ↦ (localRankinDenom_steinBoundaryTuple_cpow_eq σ).symm
  exact (HasPoleOrderAtOne.congr_eventually heq).mp hmul
/-- `localRankinL 4 steinBoundaryTuple steinBoundaryTuple` develops a simple pole at `σ = 1⁺`. -/
theorem hasPoleOrderAtOne_steinBoundary_localRankinL :
    HasPoleOrderAtOne
      (fun σ : ℝ ↦ localRankinL 4 steinBoundaryTuple steinBoundaryTuple (σ : ℂ))
      1 ((((Real.log 2 : ℝ) : ℂ) * (135 / 128 : ℂ))⁻¹) := by
  have hinv := hasPoleOrderAtOne_steinBoundary_denom.inv
  rwa [neg_neg] at hinv
/-- `localRankinL 4 steinBoundaryTuple steinBoundaryTuple` fails `IsRegularNonvanishingAtOne`. -/
theorem not_isRegularNonvanishingAtOne_steinBoundary_localRankinL :
    ¬ IsRegularNonvanishingAtOne
        (fun σ : ℝ ↦ localRankinL 4 steinBoundaryTuple steinBoundaryTuple (σ : ℂ)) := by
  intro hreg
  have heq : (0 : ℤ) = 1 := hreg.hasPoleOrderAtOne.hasPoleOrder.unique
    hasPoleOrderAtOne_steinBoundary_localRankinL.hasPoleOrder
  omega
/-- **Stein Boundary $\theta = \frac{1}{2}$ Sharpness**: dividing by the Stein boundary denominator
at $p = 2$ ($q = 4$) shifts the global pole order from `1` to `2` at `σ = 1⁺`. -/
theorem hasPoleOrderAtOne_div_steinBoundary_denom (P : CuspidalWhittakerSeries) :
    HasPoleOrderAtOne
      (fun σ : ℝ ↦ whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ /
        localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ)))) 2
      ((P.peterssonNorm : ℂ) / (((Real.log 2 : ℝ) : ℂ) * (135 / 128 : ℂ))) := by
  simpa only [show (1 : ℤ) - (-1 : ℤ) = 2 from rfl] using
    (hasPoleOrderAtOne_self_whittakerRankin P).div hasPoleOrderAtOne_steinBoundary_denom
/-- Dividing by the Stein boundary denominator at $q = 4$ yields `HasPoleOrder · 2`. -/
theorem hasPoleOrder_two_div_steinBoundary_denom (P : CuspidalWhittakerSeries) :
    HasPoleOrder
      (fun σ : ℝ ↦ whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ /
        localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ)))) 2 :=
  (hasPoleOrderAtOne_div_steinBoundary_denom P).hasPoleOrder
/-- Dividing by the Stein boundary denominator at $q = 4$ destroys `HasPoleOrder · 1`. -/
theorem not_hasPoleOrder_one_div_steinBoundary_denom (P : CuspidalWhittakerSeries) :
    ¬ HasPoleOrder
        (fun σ : ℝ ↦ whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ /
          localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ)))) 1 := by
  intro h1
  have heq : (1 : ℤ) = 2 := h1.unique (hasPoleOrder_two_div_steinBoundary_denom P)
  omega
/-- The dyadic prime `2` bundled in `Nat.Primes` (quadratic unramified cardinality `q = 4`). -/
def dyadicPrime : Nat.Primes := ⟨2, Nat.prime_two⟩
/-- `partialEulerProduct` at `dyadicPrime`: Stein denominator yields `HasPoleOrder · 2`. -/
theorem hasPoleOrder_two_partial_steinBoundary_denom (P : CuspidalWhittakerSeries) :
    HasPoleOrder
      (partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
        (fun _ : Nat.Primes ↦ fun σ : ℝ ↦
          localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))))
        ({dyadicPrime} : Finset Nat.Primes)) 2 := by
  have hev : (fun σ : ℝ ↦ whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ /
      localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))))
      =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
        (fun _ : Nat.Primes ↦ fun σ : ℝ ↦
          localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))))
        ({dyadicPrime} : Finset Nat.Primes) :=
    Filter.Eventually.of_forall fun σ ↦ by
      simp only [partialEulerProduct_apply, Finset.prod_singleton, div_eq_mul_inv]
  exact (HasPoleOrder.congr_eventually hev).mp (hasPoleOrder_two_div_steinBoundary_denom P)
/-- `partialEulerProduct` at `dyadicPrime`: Stein denominator destroys `HasPoleOrder · 1`. -/
theorem not_hasPoleOrder_one_partial_steinBoundary_denom (P : CuspidalWhittakerSeries) :
    ¬ HasPoleOrder
        (partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
          (fun _ : Nat.Primes ↦ fun σ : ℝ ↦
            localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))))
          ({dyadicPrime} : Finset Nat.Primes)) 1 := by
  intro h1
  have heq : (1 : ℤ) = 2 := h1.unique (hasPoleOrder_two_partial_steinBoundary_denom P)
  omega
/-- Dual Stein-boundary failure: omitting `localRankinL 4 steinBoundaryTuple steinBoundaryTuple`
cancels the global simple pole to `HasPoleOrder · 0`. -/
theorem hasPoleOrder_zero_partial_steinBoundary_localRankinL (P : CuspidalWhittakerSeries) :
    HasPoleOrder
      (partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
        (fun _ : Nat.Primes ↦ fun σ : ℝ ↦
          localRankinL 4 steinBoundaryTuple steinBoundaryTuple (σ : ℂ))
        ({dyadicPrime} : Finset Nat.Primes)) 0 := by
  have hmul := (hasPoleOrderAtOne_self_whittakerRankin P).mul hasPoleOrderAtOne_steinBoundary_denom
  rw [add_neg_cancel] at hmul
  have hev : (fun σ : ℝ ↦ whittakerRankinReal P.whittakerCoeff P.whittakerCoeff σ *
      localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(σ : ℂ))))
      =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
        (fun _ : Nat.Primes ↦ fun σ : ℝ ↦
          localRankinL 4 steinBoundaryTuple steinBoundaryTuple (σ : ℂ))
        ({dyadicPrime} : Finset Nat.Primes) :=
    Filter.Eventually.of_forall fun σ ↦ by
      simp only [partialEulerProduct_apply, Finset.prod_singleton, localRankinL_def,
        localRankinFactor_def, inv_inv, Complex.ofReal_ofNat]
  exact ((HasPoleOrderAtOne.congr_eventually hev).mp hmul).hasPoleOrder
/-- Omitting `localRankinL 4 steinBoundaryTuple steinBoundaryTuple` destroys `HasPoleOrder · 1`. -/
theorem not_hasPoleOrder_one_partial_steinBoundary_localRankinL (P : CuspidalWhittakerSeries) :
    ¬ HasPoleOrder
        (partialEulerProduct (whittakerRankinReal P.whittakerCoeff P.whittakerCoeff)
          (fun _ : Nat.Primes ↦ fun σ : ℝ ↦
            localRankinL 4 steinBoundaryTuple steinBoundaryTuple (σ : ℂ))
          ({dyadicPrime} : Finset Nat.Primes)) 1 := by
  intro h1
  have heq : (1 : ℤ) = 0 := h1.unique (hasPoleOrder_zero_partial_steinBoundary_localRankinL P)
  omega

end Automorphic.MirabolicZetaUnfolding
