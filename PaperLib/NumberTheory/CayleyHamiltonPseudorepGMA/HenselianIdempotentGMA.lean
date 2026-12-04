module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.CayleyHamiltonQuotient
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GeneralizedMatrixAlgebra
public import Mathlib.Data.Matrix.Block
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral

/-!
# Henselian Idempotent Lifting and Characteristic-Free Rank-One Corners

This file develops the characteristic-free lifting and corner-algebra foundations underlying
Bellaïche–Chenevier Theorem 1.4.4 (2009, Chapter 1, §1.4) using standard Lean axioms:

1. **Unit, Orthogonal Idempotent, and Matrix-Unit Lifting** (`isUnit_of_isUnit_ground`,
   `isUnit_of_isUnit_residue_ground`, `isUnit_of_map_eq_one_local`, `lift_orthogonalIdempotents`,
   `lift_completeOrthogonalIdempotents_of_pos`, `lift_completeOrthogonalIdempotents`,
   `lift_completeOrthogonalIdempotents_fintype`, `lift_matrixUnits_block`): lifting units,
   complete orthogonal idempotent families, and full block matrix units over Henselian local
   rings for integral and Cayley–Hamilton algebras.
2. **Characteristic-Free Rank-One Corner Theorem** (`eval_idem_X_add_one_sub_eq_pow`,
   `trace_eq_one_of_eval_idem_eq_X`, `rankOne_corner_eq_smul`, `rankOneCornerAlgEquiv`,
   `rankOneCornerAlgEquiv_apply`, `rankOneCornerAlgEquiv_symm_val`): over any commutative ring `A`,
   if `(R, D)` is Cayley–Hamilton and `e ∈ R` is an idempotent with `D(X e + (1 - e)) = X`, then
   `e R e = A • e ≃ₐ[A] A` via `D.trace`.
3. **Matrix Cayley–Hamilton & Non-Vacuity Witness** (`isCayleyHamilton_ofMatrixDet`,
   `exists_henselian_rankOne_corner_and_lift_witness`): verifies that `ofMatrixDet A I` is
   Cayley–Hamilton and instantiates both Henselian lifting and the rank-one corner theorem on
   `Matrix (Fin 2) (Fin 2) ℤ_[2]`.
-/

open scoped TensorProduct Matrix Polynomial
open Polynomial TensorProduct

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

/-! ### 1. Unit, Orthogonal Idempotent, and Matrix-Unit Lifting -/

section UnitAndIdempotentLifting

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

/-- In a Cayley–Hamilton `A`-algebra `(R, D)`, an element whose determinant `D.ground x` is a unit
in `A` is itself a unit in `R`. -/
theorem isUnit_of_isUnit_ground {D : PolynomialLaw.DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) {x : R} (hx : IsUnit (D.ground x)) : IsUnit x := by
  have h0 : aeval x (D.charpoly x) = 0 := hCH.aeval_charpoly_eq_zero x
  have hunit_c : IsUnit ((D.charpoly x).coeff 0) := by
    rw [D.coeff_charpoly_zero x]
    exact (isUnit_one.neg.pow d).mul hx
  rcases hunit_c with ⟨u, hu⟩
  let q : R := aeval x (D.charpoly x).divX
  have hleft : q * x = -(algebraMap A R u.1) := by
    have hdiv := congrArg (aeval x) (Polynomial.divX_mul_X_add (D.charpoly x))
    simp only [map_add, map_mul, aeval_X, aeval_C, h0, ← hu] at hdiv
    exact eq_neg_of_add_eq_zero_left hdiv
  have hright : x * q = -(algebraMap A R u.1) := by
    have hdiv := congrArg (aeval x) (Polynomial.X_mul_divX_add (D.charpoly x))
    simp only [map_add, map_mul, aeval_X, aeval_C, h0, ← hu] at hdiv
    exact eq_neg_of_add_eq_zero_left hdiv
  let invx : R := -(u⁻¹.1 • q)
  refine ⟨⟨x, invx, ?_, ?_⟩, rfl⟩
  · change x * (-(u⁻¹.1 • q)) = 1
    rw [mul_neg, mul_smul_comm, hright, smul_neg, neg_neg, Algebra.smul_def, ← map_mul,
      Units.inv_mul, map_one]
  · change (-(u⁻¹.1 • q)) * x = 1
    rw [neg_mul, smul_mul_assoc, hleft, smul_neg, neg_neg, Algebra.smul_def, ← map_mul,
      Units.inv_mul, map_one]

/-- Over a local ring `A`, in a Cayley–Hamilton algebra `(R, D)`, an element whose determinant maps
to a unit in the residue field is a unit in `R`. -/
theorem isUnit_of_isUnit_residue_ground [IsLocalRing A]
    {D : PolynomialLaw.DeterminantLaw A R d} (hCH : D.IsCayleyHamilton)
    {x : R} (hx : IsUnit (IsLocalRing.residue A (D.ground x))) : IsUnit x :=
  isUnit_of_isUnit_ground hCH (isUnit_of_map_unit (IsLocalRing.residue A) (D.ground x) hx)

/-- Over a local ring `A`, if `D` is Cayley–Hamilton and compatible modulo `maximalIdeal A` with
a determinant law `D_k` along `π : R →ₐ[A] B`, then every element mapping to `1` under `π` is a
unit in `R`. -/
theorem isUnit_of_map_eq_one_local [IsLocalRing A]
    {D : PolynomialLaw.DeterminantLaw A R d} (hCH : D.IsCayleyHamilton)
    {B : Type*} [Ring B] [Algebra (IsLocalRing.ResidueField A) B] [Algebra A B]
    (π : R →ₐ[A] B) (D_k : PolynomialLaw.DeterminantLaw (IsLocalRing.ResidueField A) B d)
    (hcompat : ∀ r : R, IsLocalRing.residue A (D.ground r) = D_k.ground (π r))
    {x : R} (hx : π x = 1) : IsUnit x := by
  refine isUnit_of_isUnit_residue_ground hCH ?_
  rw [hcompat x, hx, D_k.ground_one]
  exact isUnit_one

private lemma isUnit_corner_of_isUnit_add_one_sub {e : R} (he : IsIdempotentElem e)
    (y : he.Corner) (hu : IsUnit (y.1 + (1 - e))) :
    IsUnit y := by
  have h1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have he1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  rcases hu with ⟨u, hu⟩
  refine ⟨⟨y, he.compress u.2, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
      IsIdempotentElem.Corner.val_one]
    have hmul : e * (y.1 + (1 - e)) = y.1 := by rw [mul_add, he.mul_corner_val y, h1e, add_zero]
    calc
      y.1 * (e * u.2 * e) = (y.1 * e) * u.2 * e := by simp only [mul_assoc]
      _ = y.1 * u.2 * e := by rw [he.corner_val_mul y]
      _ = (e * (y.1 + (1 - e))) * u.2 * e := by rw [hmul]
      _ = e * (u.1 * u.2) * e := by rw [← hu]; simp only [mul_assoc]
      _ = e := by rw [u.val_inv, mul_one, he.eq]
  · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
      IsIdempotentElem.Corner.val_one]
    have hmul : (y.1 + (1 - e)) * e = y.1 := by rw [add_mul, he.corner_val_mul y, he1, add_zero]
    calc
      e * u.2 * e * y.1 = e * u.2 * (e * y.1) := by simp only [mul_assoc]
      _ = e * u.2 * y.1 := by rw [he.mul_corner_val y]
      _ = e * u.2 * ((y.1 + (1 - e)) * e) := by rw [hmul]
      _ = e * (u.2 * u.1) * e := by rw [← hu]; simp only [mul_assoc]
      _ = e := by rw [u.inv_val, mul_one, he.eq]

private lemma val_corner_pow_succ {e : R} (he : IsIdempotentElem e) (y : he.Corner) :
    ∀ n : ℕ, (y ^ (n + 1)).1 = y.1 ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ y (n + 1), pow_succ y.1 (n + 1), IsIdempotentElem.Corner.val_mul]
    exact congrArg (· * y.1) (val_corner_pow_succ he y n)

private lemma val_aeval_corner {e : R} (he : IsIdempotentElem e) (y : he.Corner)
    (P : Polynomial A) :
    (aeval y P).1 = e * aeval y.1 P := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, IsIdempotentElem.Corner.val_add, mul_add, h₁, h₂]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial]
    rcases n with _ | n
    · rw [pow_zero, pow_zero, mul_one, mul_one, IsIdempotentElem.Corner.val_algebraMap,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_algebraMap,
        val_corner_pow_succ he y n, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        smul_mul_assoc, one_mul, mul_smul_comm, pow_succ', ← mul_assoc, he.mul_corner_val y]

private lemma isIntegral_corner {e : R} (he : IsIdempotentElem e) (y : he.Corner)
    (hy : IsIntegral A y.1) : IsIntegral A y := by
  rcases hy with ⟨P, hP, hPy⟩
  change aeval y.1 P = 0 at hPy
  refine ⟨P, hP, Subtype.ext ?_⟩
  change (aeval y P).1 = (0 : he.Corner).1
  rw [val_aeval_corner he y P, hPy, mul_zero, IsIdempotentElem.Corner.val_zero]

private def cornerAlgHom {B : Type*} [Ring B] [Algebra A B] (π : R →ₐ[A] B) {e : R}
    (he : IsIdempotentElem e) : he.Corner →ₐ[A] (he.map π.toRingHom).Corner where
  toRingHom := he.cornerMap π.toRingHom.toNonUnitalRingHom
  commutes' a := Subtype.ext <| by
    change (he.cornerMap π.toRingHom.toNonUnitalRingHom (algebraMap A he.Corner a)).1 = _
    rw [IsIdempotentElem.val_cornerMap, IsIdempotentElem.Corner.val_algebraMap,
      IsIdempotentElem.Corner.val_algebraMap]
    change π (a • e) = a • π e
    exact map_smul π a e

private lemma val_cornerAlgHom {B : Type*} [Ring B] [Algebra A B] (π : R →ₐ[A] B) {e : R}
    (he : IsIdempotentElem e) (y : he.Corner) :
    (cornerAlgHom π he y).1 = π y.1 :=
  IsIdempotentElem.val_cornerMap he π.toRingHom.toNonUnitalRingHom y

private lemma isIdempotentElem_sum_orthogonal {ι : Type*} [Fintype ι] {e : ι → R}
    (he : OrthogonalIdempotents e) : IsIdempotentElem (∑ i : ι, e i) := by
  classical
  change (∑ i : ι, e i) * (∑ j : ι, e j) = ∑ i : ι, e i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact (he.idem i).eq
  · intro j _ hji; exact he.ortho hji.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma mul_sum_orthogonal_eq_self {ι : Type*} [Fintype ι] {e : ι → R}
    (he : OrthogonalIdempotents e) (i : ι) :
    e i * (∑ j : ι, e j) = e i := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact (he.idem i).eq
  · intro j _ hji; exact he.ortho hji.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_orthogonal_mul_eq_self {ι : Type*} [Fintype ι] {e : ι → R}
    (he : OrthogonalIdempotents e) (i : ι) :
    (∑ j : ι, e j) * e i = e i := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · exact (he.idem i).eq
  · intro j _ hji; exact he.ortho hji
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Lifting any finite orthogonal family of idempotents along a surjective `A`-algebra map killing
the maximal ideal of a Henselian local ring `A`, when every element of `R` is integral over `A`. -/
theorem lift_orthogonalIdempotents [HenselianLocalRing A]
    {B : Type*} [Ring B] [Algebra A B]
    (hB : ∀ a ∈ IsLocalRing.maximalIdeal A, algebraMap A B a = 0)
    (hInt : ∀ x : R, IsIntegral A x)
    (π : R →ₐ[A] B) (hπ : Function.Surjective π) :
    ∀ {n : ℕ} (eBar : Fin n → B), OrthogonalIdempotents eBar →
      ∃ e : Fin n → R, OrthogonalIdempotents e ∧ ∀ i, π (e i) = eBar i
  | 0, _, _ => ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | n + 1, eBar, heBar => by
    have heBar_init : OrthogonalIdempotents (fun j : Fin n ↦ eBar j.castSucc) :=
      ⟨fun j ↦ heBar.idem j.castSucc,
        fun i j hij ↦ heBar.ortho (fun h ↦ hij (Fin.castSucc_injective n h))⟩
    obtain ⟨e₀, he₀, hπe₀⟩ := lift_orthogonalIdempotents hB hInt π hπ _ heBar_init
    let s : R := ∑ j : Fin n, e₀ j
    have hs : IsIdempotentElem s := isIdempotentElem_sum_orthogonal he₀
    let c : R := 1 - s
    have hc : IsIdempotentElem c := hs.one_sub
    have hce₀ : ∀ j : Fin n, c * e₀ j = 0 := fun j ↦ by
      rw [sub_mul, one_mul, sum_orthogonal_mul_eq_self he₀ j, sub_self]
    have he₀c : ∀ j : Fin n, e₀ j * c = 0 := fun j ↦ by
      rw [mul_sub, mul_one, mul_sum_orthogonal_eq_self he₀ j, sub_self]
    obtain ⟨x, hx⟩ := hπ (eBar (Fin.last n))
    let y : hc.Corner := hc.compress x
    have hπy : π y.1 = eBar (Fin.last n) := by
      rw [IsIdempotentElem.val_compress, map_mul, map_mul, hx]
      have hπc : π c = 1 - ∑ j : Fin n, eBar j.castSucc := by
        simp [c, s, map_sub, map_one, map_sum, hπe₀]
      have hleft : π c * eBar (Fin.last n) = eBar (Fin.last n) := by
        rw [hπc, sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero (fun j _ ↦
          heBar.ortho (Fin.castSucc_ne_last j)), sub_zero]
      have hright : eBar (Fin.last n) * π c = eBar (Fin.last n) := by
        rw [hπc, mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero (fun j _ ↦
          heBar.ortho (Fin.castSucc_ne_last j).symm), sub_zero]
      rw [hleft, hright]
    let πc : hc.Corner →ₐ[A] (hc.map π.toRingHom).Corner := cornerAlgHom π hc
    have hBc : ∀ a ∈ IsLocalRing.maximalIdeal A,
        algebraMap A (hc.map π.toRingHom).Corner a = 0 := fun a ha ↦ Subtype.ext <| by
      rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_zero,
        Algebra.smul_def, hB a ha, zero_mul]
    have hπcy_idem : IsIdempotentElem (πc y) := by
      change πc y * πc y = πc y
      apply Subtype.ext
      rw [IsIdempotentElem.Corner.val_mul, val_cornerAlgHom, hπy]
      exact (heBar.idem (Fin.last n)).eq
    obtain ⟨eLast, heLast, hπLast⟩ := TauCeti.exists_isIdempotentElem_eq_of_isIntegral
      hBc πc (isIntegral_corner hc y (hInt y.1)) hπcy_idem
    have hπLast_val : π eLast.1 = eBar (Fin.last n) := by
      have h := congrArg Subtype.val hπLast
      rw [val_cornerAlgHom, val_cornerAlgHom] at h
      exact h.trans hπy
    refine ⟨Fin.snoc e₀ eLast.1, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]
        exact congrArg Subtype.val heLast.eq
      · intro j; rw [Fin.snoc_castSucc]; exact he₀.idem j
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        rw [Fin.snoc_last, Fin.snoc_castSucc, ← hc.corner_val_mul eLast, mul_assoc, hce₀ j',
          mul_zero]
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
        · rw [Fin.snoc_castSucc, Fin.snoc_last, ← hc.mul_corner_val eLast, ← mul_assoc, he₀c i',
            zero_mul]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact he₀.ortho (fun h' ↦ h (congrArg Fin.castSucc h'))
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hπLast_val
      · rw [Fin.snoc_castSucc]; exact hπe₀ j

/-- Lifting a nonempty complete orthogonal family of idempotents along a surjective `A`-algebra map
killing the maximal ideal of a Henselian local ring `A`, when every element of `R` is integral. -/
theorem lift_completeOrthogonalIdempotents_of_pos [HenselianLocalRing A]
    {B : Type*} [Ring B] [Algebra A B]
    (hB : ∀ a ∈ IsLocalRing.maximalIdeal A, algebraMap A B a = 0)
    (hInt : ∀ x : R, IsIntegral A x)
    (π : R →ₐ[A] B) (hπ : Function.Surjective π)
    {n : ℕ} (hn : 0 < n) (eBar : Fin n → B) (heBar : CompleteOrthogonalIdempotents eBar) :
    ∃ e : Fin n → R, CompleteOrthogonalIdempotents e ∧ ∀ i, π (e i) = eBar i := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  have heBar_init : OrthogonalIdempotents (fun j : Fin m ↦ eBar j.castSucc) :=
    ⟨fun j ↦ heBar.idem j.castSucc,
      fun i j hij ↦ heBar.ortho (fun h ↦ hij (Fin.castSucc_injective m h))⟩
  obtain ⟨e₀, he₀, hπe₀⟩ := lift_orthogonalIdempotents hB hInt π hπ _ heBar_init
  let s : R := ∑ j : Fin m, e₀ j
  have hs : IsIdempotentElem s := isIdempotentElem_sum_orthogonal he₀
  let c : R := 1 - s
  have hc : IsIdempotentElem c := hs.one_sub
  refine ⟨Fin.snoc e₀ c, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; exact hc
    · rw [Fin.snoc_castSucc]; exact he₀.idem j
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc, sub_mul, one_mul,
        sum_orthogonal_mul_eq_self he₀ j', sub_self]
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last, mul_sub, mul_one,
          mul_sum_orthogonal_eq_self he₀ i', sub_self]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact he₀.ortho (fun h' ↦ h (congrArg Fin.castSucc h'))
  · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    have hinit : ∑ j : Fin m, (Fin.snoc e₀ c : Fin (m + 1) → R) j.castSucc = s :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc]
    rw [hinit, add_sub_cancel]
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, map_sub, map_one, map_sum]
      have hsum := heBar.complete
      rw [Fin.sum_univ_castSucc] at hsum
      have hinit : ∑ j : Fin m, π (e₀ j) = ∑ j : Fin m, eBar j.castSucc :=
        Finset.sum_congr rfl fun j _ ↦ hπe₀ j
      rw [hinit]
      exact sub_eq_of_eq_add' hsum.symm
    · rw [Fin.snoc_castSucc]; exact hπe₀ j

/-- Lifting an arbitrary (possibly empty) complete orthogonal family of idempotents indexed by
`Fin n`, assuming elements mapping to `1` are units in `R`. -/
theorem lift_completeOrthogonalIdempotents [HenselianLocalRing A]
    {B : Type*} [Ring B] [Algebra A B]
    (hB : ∀ a ∈ IsLocalRing.maximalIdeal A, algebraMap A B a = 0)
    (hInt : ∀ x : R, IsIntegral A x)
    (π : R →ₐ[A] B) (hπ : Function.Surjective π)
    (hunit : ∀ x : R, π x = 1 → IsUnit x)
    {n : ℕ} (eBar : Fin n → B) (heBar : CompleteOrthogonalIdempotents eBar) :
    ∃ e : Fin n → R, CompleteOrthogonalIdempotents e ∧ ∀ i, π (e i) = eBar i := by
  rcases n with _ | m
  · have h01B : (0 : B) = 1 := by simpa using heBar.complete
    have hu0 : IsUnit (0 : R) := hunit 0 (by rw [map_zero, h01B])
    have : Subsingleton R := subsingleton_of_zero_eq_one (by
      rcases hu0 with ⟨u, hu⟩
      have h := u.val_inv
      rw [hu, zero_mul] at h
      exact h)
    exact ⟨Fin.elim0, ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, Subsingleton.elim _ _⟩,
      fun i ↦ i.elim0⟩
  · exact lift_completeOrthogonalIdempotents_of_pos hB hInt π hπ (Nat.succ_pos m) eBar heBar

/-- Lifting a complete orthogonal family of idempotents indexed by an arbitrary finite type `ι`. -/
theorem lift_completeOrthogonalIdempotents_fintype [HenselianLocalRing A]
    {B : Type*} [Ring B] [Algebra A B]
    (hB : ∀ a ∈ IsLocalRing.maximalIdeal A, algebraMap A B a = 0)
    (hInt : ∀ x : R, IsIntegral A x)
    (π : R →ₐ[A] B) (hπ : Function.Surjective π)
    (hunit : ∀ x : R, π x = 1 → IsUnit x)
    {ι : Type*} [Fintype ι] (eBar : ι → B) (heBar : CompleteOrthogonalIdempotents eBar) :
    ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧ ∀ i, π (e i) = eBar i := by
  let eqv := Fintype.equivFin ι
  have heBar' : CompleteOrthogonalIdempotents (fun j ↦ eBar (eqv.symm j)) := by
    refine ⟨⟨fun j ↦ heBar.idem (eqv.symm j),
      fun i j hij ↦ heBar.ortho (fun h ↦ hij (eqv.symm.injective h))⟩, ?_⟩
    rw [Equiv.sum_comp eqv.symm eBar]
    exact heBar.complete
  obtain ⟨e', he', hπe'⟩ := lift_completeOrthogonalIdempotents hB hInt π hπ hunit _ heBar'
  refine ⟨fun i ↦ e' (eqv i), ⟨⟨fun i ↦ he'.idem (eqv i),
    fun i j hij ↦ he'.ortho (fun h ↦ hij (eqv.injective h))⟩, ?_⟩, fun i ↦ ?_⟩
  · rw [Equiv.sum_comp eqv e']
    exact he'.complete
  · simpa using hπe' (eqv i)

/-- Lifting full block matrix units `E_i^{a, b}` in `R` from lifted orthogonal diagonal idempotents
mapping to the standard diagonal matrix units in `∏ i, M_{d_i}(k)`. -/
theorem lift_matrixUnits_block {k : Type*} [CommRing k] [Algebra A k] {r : ℕ} {d : Fin r → ℕ}
    (π : R →ₐ[A] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k))
    (hπ : Function.Surjective π)
    (hunit : ∀ x : R, π x = 1 → IsUnit x)
    (f : (Σ i : Fin r, Fin (d i)) → R) (hf : CompleteOrthogonalIdempotents f)
    (hπf : ∀ i a, π (f ⟨i, a⟩) = Pi.single i (Matrix.single a a (1 : k))) :
    ∃ E : ∀ i : Fin r, Fin (d i) → Fin (d i) → R,
      (∀ i j a b c g, E i a b * E j c g =
        if h : i = j then if b = h ▸ c then E i a (h ▸ g) else 0 else 0) ∧
      (∀ i a, E i a a = f ⟨i, a⟩) ∧
      (∀ i a b, π (E i a b) = Pi.single i (Matrix.single a b (1 : k))) := by
  have hsingle_mul : ∀ (i : Fin r) (a b c : Fin (d i)),
      (Pi.single i (Matrix.single a b (1 : k)) :
          ∀ j : Fin r, Matrix (Fin (d j)) (Fin (d j)) k) *
        Pi.single i (Matrix.single b c (1 : k)) =
      Pi.single i (Matrix.single a c (1 : k)) := fun i a b c ↦ by
    ext j p q
    by_cases hji : j = i
    · subst hji; simp [Matrix.single_mul_single_same]
    · simp [Pi.single_eq_of_ne hji]
  have hpair : ∀ (i : Fin r) (a : Fin (d i)),
      let a₀ : Fin (d i) := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
      ∃ u v : R,
        f ⟨i, a₀⟩ * u = u ∧ u * f ⟨i, a⟩ = u ∧
        f ⟨i, a⟩ * v = v ∧ v * f ⟨i, a₀⟩ = v ∧
        u * v = f ⟨i, a₀⟩ ∧ v * u = f ⟨i, a⟩ ∧
        π u = Pi.single i (Matrix.single a₀ a (1 : k)) ∧
        π v = Pi.single i (Matrix.single a a₀ (1 : k)) := by
    intro i a
    let a₀ : Fin (d i) := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
    obtain ⟨u₀, hu₀⟩ := hπ (Pi.single i (Matrix.single a₀ a (1 : k)))
    obtain ⟨v₀, hv₀⟩ := hπ (Pi.single i (Matrix.single a a₀ (1 : k)))
    let u : R := f ⟨i, a₀⟩ * u₀ * f ⟨i, a⟩
    let v₁ : R := f ⟨i, a⟩ * v₀ * f ⟨i, a₀⟩
    have hfu : f ⟨i, a₀⟩ * u = u := by
      simp only [u, ← mul_assoc, (hf.idem ⟨i, a₀⟩).eq]
    have huf : u * f ⟨i, a⟩ = u := by
      simp only [u, mul_assoc, (hf.idem ⟨i, a⟩).eq]
    have hfv₁ : f ⟨i, a⟩ * v₁ = v₁ := by
      simp only [v₁, ← mul_assoc, (hf.idem ⟨i, a⟩).eq]
    have hv₁f : v₁ * f ⟨i, a₀⟩ = v₁ := by
      simp only [v₁, mul_assoc, (hf.idem ⟨i, a₀⟩).eq]
    have hπu : π u = Pi.single i (Matrix.single a₀ a (1 : k)) := by
      simp only [u, map_mul, hπf, hu₀, hsingle_mul]
    have hπv₁ : π v₁ = Pi.single i (Matrix.single a a₀ (1 : k)) := by
      simp only [v₁, map_mul, hπf, hv₀, hsingle_mul]
    let z : R := u * v₁
    let zc : (hf.idem ⟨i, a₀⟩).Corner :=
      ⟨z, (Subsemigroup.mem_corner_iff (hf.idem ⟨i, a₀⟩)).mpr
        ⟨by rw [← mul_assoc, hfu], by rw [mul_assoc, hv₁f]⟩⟩
    have hπz : π z = π (f ⟨i, a₀⟩) := by
      rw [map_mul, hπu, hπv₁, hsingle_mul, hπf]
    have hz_unit : IsUnit zc :=
      isUnit_corner_of_isUnit_add_one_sub (hf.idem ⟨i, a₀⟩) zc
        (hunit _ (by rw [map_add, map_sub, map_one, hπz, add_sub_cancel]))
    rcases hz_unit with ⟨w, hw⟩
    let winv : R := w⁻¹.1.1
    have hfw : f ⟨i, a₀⟩ * winv = winv := (hf.idem ⟨i, a₀⟩).mul_corner_val w⁻¹.1
    have hwf : winv * f ⟨i, a₀⟩ = winv := (hf.idem ⟨i, a₀⟩).corner_val_mul w⁻¹.1
    have hzw : z * winv = f ⟨i, a₀⟩ := by
      have h := congrArg Subtype.val w.val_inv
      rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one, hw] at h
      exact h
    have hπwinv : π winv = Pi.single i (Matrix.single a₀ a₀ (1 : k)) := by
      have h1 : π winv = π (f ⟨i, a₀⟩) * π winv := by rw [← map_mul, hfw]
      rw [h1, ← hπz, ← map_mul, hzw, hπf]
    let v : R := v₁ * winv
    have hfv : f ⟨i, a⟩ * v = v := by simp only [v, ← mul_assoc, hfv₁]
    have hvf : v * f ⟨i, a₀⟩ = v := by simp only [v, mul_assoc, hwf]
    have huv : u * v = f ⟨i, a₀⟩ := by rw [← mul_assoc]; exact hzw
    have hπv : π v = Pi.single i (Matrix.single a a₀ (1 : k)) := by
      rw [map_mul, hπv₁, hπwinv, hsingle_mul]
    have hvu : v * u = f ⟨i, a⟩ := by
      let p : R := f ⟨i, a⟩ - v * u
      have hfp : f ⟨i, a⟩ * (v * u) = v * u := by rw [← mul_assoc, hfv]
      have hpf : (v * u) * f ⟨i, a⟩ = v * u := by rw [mul_assoc, huf]
      have hvuidem : (v * u) * (v * u) = v * u := by
        rw [mul_assoc v u, ← mul_assoc u v u, huv, hfu]
      have hp_idem : p * p = p := by
        simp only [p, mul_sub, sub_mul, (hf.idem ⟨i, a⟩).eq, hfp, hpf, hvuidem]
        abel
      have hπp : π p = 0 := by
        rw [map_sub, map_mul, hπv, hπu, hsingle_mul, hπf, sub_self]
      have h1p_unit : IsUnit (1 - p) := hunit (1 - p) (by rw [map_sub, map_one, hπp, sub_zero])
      have hp0 : p = 0 := by
        have hmul0 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp_idem, sub_self]
        rcases h1p_unit with ⟨q, hq⟩
        have h := congrArg (· * q.2) hmul0
        rw [zero_mul, mul_assoc, ← hq, q.val_inv, mul_one] at h
        exact h
      exact (sub_eq_zero.mp hp0).symm
    exact ⟨u, v, hfu, huf, hfv, hvf, huv, hvu, hπu, hπv⟩
  choose u v hfu huf hfv hvf huv hvu hπu hπv using hpair
  refine ⟨fun i a b ↦ v i a * u i b, ?_, ?_, ?_⟩
  · intro i j a b c g
    split_ifs with hij hbc
    · subst hij; subst hbc
      rw [mul_assoc (v i a), ← mul_assoc (u i b), huv i b, hfu i g]
    · subst hij
      have hne : (⟨i, b⟩ : Σ l : Fin r, Fin (d l)) ≠ ⟨i, c⟩ := fun h ↦ hbc (by simpa using h)
      rw [mul_assoc (v i a), ← mul_assoc (u i b), ← huf i b, mul_assoc (u i b),
        ← hfv i c, ← mul_assoc (f ⟨i, b⟩), hf.ortho hne, zero_mul, mul_zero, zero_mul, mul_zero]
    · have hne : (⟨i, b⟩ : Σ l : Fin r, Fin (d l)) ≠ ⟨j, c⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      rw [mul_assoc (v i a), ← mul_assoc (u i b), ← huf i b, mul_assoc (u i b),
        ← hfv j c, ← mul_assoc (f ⟨i, b⟩), hf.ortho hne, zero_mul, mul_zero, zero_mul, mul_zero]
  · intro i a; exact hvu i a
  · intro i a b; rw [map_mul, hπv i a, hπu i b, hsingle_mul]

end UnitAndIdempotentLifting

/-! ### 2. Characteristic-Free Rank-One Corner Theorem -/

section RankOneCorner

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

private lemma coeff_eval_idem_eq_zero_of_lt (D : PolynomialLaw.DeterminantLaw A R d) (e : R)
    {n : ℕ} (hn : d < n) :
    (D.eval (Polynomial A)
      (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))).coeff n = 0 := by
  let P : MvPolynomial (Fin 2) A :=
    D.eval (MvPolynomial (Fin 2) A)
      (MvPolynomial.X 0 ⊗ₜ[A] e + MvPolynomial.X 1 ⊗ₜ[A] (1 - e))
  let ev : MvPolynomial (Fin 2) A →ₐ[A] Polynomial A :=
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial A)]
  have hev : ev P =
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) := by
    rw [D.eval_isCompat ev]; simp [ev, map_add]
  have hP : P = (PolynomialLaw.coeff A A ![e, 1 - e] D.toPolynomialLaw).sum fun m a ↦
      MvPolynomial.monomial m a := by
    dsimp only [P]
    rw [PolynomialLaw.DeterminantLaw.eval_def,
      show MvPolynomial.X (R := A) (0 : Fin 2) ⊗ₜ[A] e + MvPolynomial.X 1 ⊗ₜ[A] (1 - e) =
        ∑ j : Fin 2, MvPolynomial.X j ⊗ₜ[A] (![e, 1 - e] j) by simp [Fin.sum_univ_two],
      PolynomialLaw.toFun_sum_X_tmul, map_finsuppSum]
    exact Finsupp.sum_congr fun _ _ ↦ by
      simp [MvPolynomial.monomial_eq, Algebra.smul_def, mul_comm]
  rw [← hev, hP, map_finsuppSum, Finsupp.sum,
    show (∑ m ∈ (PolynomialLaw.coeff A A ![e, 1 - e] D.toPolynomialLaw).support,
      ev (MvPolynomial.monomial m _)).coeff n = _ from map_sum (lcoeff A n) _ _]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : m 0 + m 1 = d := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hm)
      (D.isHomogeneous.coeff_eq_zero ![e, 1 - e] (by simpa [Fin.sum_univ_two] using hne))
  simp [ev, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
    show n ≠ m 0 by omega]

private lemma coeff_eval_idem_mul_coeff (D : PolynomialLaw.DeterminantLaw A R d) {e : R}
    (he : IsIdempotentElem e) (i j : ℕ) :
    let f := D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
    f.coeff i * f.coeff j = if i = j then f.coeff i else 0 := by
  intro f
  let S := Polynomial (Polynomial A)
  let X0 : S := C Polynomial.X
  let X1 : S := Polynomial.X
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h1e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hmul_t :
      (X0 ⊗ₜ[A] e + (1 : S) ⊗ₜ[A] (1 - e)) * (X1 ⊗ₜ[A] e + (1 : S) ⊗ₜ[A] (1 - e)) =
        (X0 * X1) ⊗ₜ[A] e + (1 : S) ⊗ₜ[A] (1 - e) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, he.eq, he1, h1e,
      he.one_sub.eq, TensorProduct.tmul_zero, mul_one, add_zero, zero_add]
  have hD := congrArg (D.eval S) hmul_t
  rw [D.eval_mul] at hD
  have hev : ∀ p : S,
      (Polynomial.aeval p : Polynomial A →ₐ[A] S) f =
        D.eval S (p ⊗ₜ[A] e + (1 : S) ⊗ₜ[A] (1 - e)) := fun p ↦ by
    dsimp only [f]; rw [D.eval_isCompat (Polynomial.aeval p)]; simp [map_add]
  rw [← hev X0, ← hev X1, ← hev (X0 * X1)] at hD
  have h0 : (Polynomial.aeval X0 : Polynomial A →ₐ[A] S) f = C f := by
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a =>
      rw [aeval_monomial, show (algebraMap A S) a = C (C a) from rfl,
        show X0 ^ n = C (Polynomial.X ^ n) from (map_pow C Polynomial.X n).symm,
        ← map_mul, C_mul_X_pow_eq_monomial]
  have h1 : (Polynomial.aeval X1 : Polynomial A →ₐ[A] S) f = f.map C := by
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a =>
      rw [aeval_monomial, show (algebraMap A S) a = C (C a) from rfl,
        Polynomial.map_monomial, C_mul_X_pow_eq_monomial]
  have h01 : ∀ p : Polynomial A,
      (((Polynomial.aeval (X0 * X1) : Polynomial A →ₐ[A] S) p).coeff j).coeff i =
        if i = j then p.coeff i else 0 := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial n a =>
      rw [aeval_monomial, mul_pow, show (algebraMap A S) a = C (C a) from rfl, ← mul_assoc,
        show X0 ^ n = C (Polynomial.X ^ n) from (map_pow C Polynomial.X n).symm, ← map_mul,
        Polynomial.coeff_C_mul_X_pow]
      by_cases hjn : j = n
      · subst hjn
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_monomial]
        by_cases hij : i = j <;> simp [hij]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn), Polynomial.coeff_zero,
          Polynomial.coeff_monomial]
        by_cases hij : i = j
        · subst hij; simp [Ne.symm hjn]
        · simp [hij]
  have hcoeff := congrArg (fun P : S ↦ (P.coeff j).coeff i) hD
  rw [h0, h1, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C, h01 f] at hcoeff
  exact hcoeff

/-- Over a local ring `A`, for any degree-`d` determinant law `D` and any idempotent `e ∈ R`, there
is a unique `k ≤ d` such that `D(X e + (1 - e)) = X ^ k`. -/
theorem eval_idem_X_add_one_sub_eq_pow [IsLocalRing A]
    (D : PolynomialLaw.DeterminantLaw A R d) {e : R} (he : IsIdempotentElem e) :
    ∃! k : ℕ, k ≤ d ∧
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
        Polynomial.X ^ k := by
  let f : Polynomial A :=
    D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
  have hdeg : ∀ n, d < n → f.coeff n = 0 := fun n hn ↦ coeff_eval_idem_eq_zero_of_lt D e hn
  have hortho : ∀ i j, f.coeff i * f.coeff j = if i = j then f.coeff i else 0 :=
    fun i j ↦ coeff_eval_idem_mul_coeff D he i j
  have hev1 : f.eval 1 = 1 := by
    let ev1 : Polynomial A →ₐ[A] A := Polynomial.aeval 1
    have h1 := D.eval_isCompat ev1 (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
    change ev1 f = _ at h1
    have harg : ev1.toLinearMap.rTensor R
        (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) = 1 := by
      rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, map_one, show ev1 Polynomial.X = 1 by simp [ev1],
        ← TensorProduct.tmul_add, add_sub_cancel]; rfl
    rw [harg, D.eval_one] at h1
    simpa [ev1] using h1
  have hsum : ∑ k ∈ Finset.range (d + 1), f.coeff k = 1 := by
    rw [← hev1, Polynomial.eval_eq_sum_range' (n := d + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg))]
    simp
  have hex : ∃ k ∈ Finset.range (d + 1), f.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k ∈ Finset.range (d + 1), f.coeff k = 0 := Finset.sum_eq_zero hall
    rw [hsum] at h0
    exact one_ne_zero h0
  rcases hex with ⟨k, hk, hfk⟩
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk_eq : f.coeff k = 1 := by
    have hidem : f.coeff k * f.coeff k = f.coeff k := by simpa using hortho k k
    have hprod : f.coeff k * (1 - f.coeff k) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (f.coeff k) with hu | hu
    · exact (sub_eq_zero.mp (hu.mul_left_cancel (by rw [hprod, mul_zero]))).symm
    · exact absurd (hu.mul_right_cancel (by rw [hprod, zero_mul])) hfk
  have hfeq : f = Polynomial.X ^ k := by
    ext n
    rw [Polynomial.coeff_X_pow]
    split_ifs with hnk
    · subst hnk; exact hfk_eq
    · have h0 := hortho k n
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnk), hfk_eq, one_mul] at h0
      exact h0
  refine ⟨k, ⟨hkle, hfeq⟩, ?_⟩
  rintro k' ⟨_, hk'⟩
  have hpow : (Polynomial.X : Polynomial A) ^ k' = Polynomial.X ^ k := hk'.symm.trans hfeq
  simpa [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hpow

/-- If `D(X e + (1 - e)) = X` for an element `e ∈ R`, then `D.trace e = 1`. -/
theorem trace_eq_one_of_eval_idem_eq_X (D : PolynomialLaw.DeterminantLaw A R d) {e : R}
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X) :
    D.trace e = 1 := by
  have hrev : D.charpolyRev e = 1 - Polynomial.X := by
    let ev : Polynomial A →ₐ[A] Polynomial A := Polynomial.aeval (1 - Polynomial.X)
    have h := D.eval_isCompat ev (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
    rw [hrank, Polynomial.aeval_X] at h
    rw [PolynomialLaw.DeterminantLaw.charpolyRev_def, h]
    congr 1
    rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_one, show ev Polynomial.X = 1 - Polynomial.X by simp [ev],
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  rw [D.trace_eq_neg_coeff_charpolyRev_one, hrev, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X_one]
  simp

private lemma eval_one_idem_add_X_one_sub (D : PolynomialLaw.DeterminantLaw A R d) {e : R}
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X) (hd : 1 ≤ d) :
    D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] e + Polynomial.X ⊗ₜ[A] (1 - e)) =
      Polynomial.X ^ (d - 1) := by
  let L := LaurentPolynomial A
  let toL : Polynomial A →ₐ[A] L := Polynomial.toLaurentAlg (R := A)
  have hinj : Function.Injective toL := fun p q hpq ↦ by
    have h := congrArg LaurentPolynomial.trunc hpq
    change LaurentPolynomial.trunc (Polynomial.toLaurent p) =
      LaurentPolynomial.trunc (Polynomial.toLaurent q) at h
    rwa [Polynomial.trunc_toLaurent, Polynomial.trunc_toLaurent] at h
  apply hinj
  let t : L := LaurentPolynomial.T 1
  let ti : L := LaurentPolynomial.T (-1)
  have htti : t * ti = 1 := by
    change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = 1
    rw [← LaurentPolynomial.T_add]; simp
  have harg : (1 : L) ⊗ₜ[A] e + t ⊗ₜ[A] (1 - e) =
      t • (ti ⊗ₜ[A] e + (1 : L) ⊗ₜ[A] (1 - e)) := by
    rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      htti, mul_one]
  have hL : toL (D.eval (Polynomial A)
      ((1 : Polynomial A) ⊗ₜ[A] e + Polynomial.X ⊗ₜ[A] (1 - e))) =
      D.eval L ((1 : L) ⊗ₜ[A] e + t ⊗ₜ[A] (1 - e)) := by
    rw [D.eval_isCompat toL]; congr 1
    rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_one, show toL Polynomial.X = t from Polynomial.toLaurent_X]
  have hti : D.eval L (ti ⊗ₜ[A] e + (1 : L) ⊗ₜ[A] (1 - e)) = ti := by
    let evti : Polynomial A →ₐ[A] L := Polynomial.aeval ti
    have h0 := D.eval_isCompat evti (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
    rw [hrank, Polynomial.aeval_X] at h0
    exact (congrArg (D.eval L) (by simp [evti, map_add])).trans h0.symm
  rw [hL, harg, D.eval_smul, hti, map_pow, show toL Polynomial.X = t from Polynomial.toLaurent_X]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd) with ⟨m, rfl⟩
  rw [Nat.succ_sub_one, pow_succ, mul_assoc, htti, mul_one]

private lemma eval_X_idem_sub_x_add_one_sub (D : PolynomialLaw.DeterminantLaw A R d)
    {e x : R} (hex : e * x = x)
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X) :
    D.eval (Polynomial A)
        (Polynomial.X ⊗ₜ[A] e - (1 : Polynomial A) ⊗ₜ[A] x + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X - C (D.trace x) := by
  let L := LaurentPolynomial A
  let toL : Polynomial A →ₐ[A] L := Polynomial.toLaurentAlg (R := A)
  let t : L := LaurentPolynomial.T 1
  let ti : L := LaurentPolynomial.T (-1)
  have htti : t * ti = 1 := by
    change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = 1
    rw [← LaurentPolynomial.T_add]; simp
  have h1x : (1 - e) * x = 0 := by rw [sub_mul, one_mul, hex, sub_self]
  have hmul :
      (t ⊗ₜ[A] e + (1 : L) ⊗ₜ[A] (1 - e)) * ((1 : L) ⊗ₜ[A] (1 : R) - ti ⊗ₜ[A] x) =
        t ⊗ₜ[A] e - (1 : L) ⊗ₜ[A] x + (1 : L) ⊗ₜ[A] (1 - e) := by
    simp only [add_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, htti, hex, h1x,
      TensorProduct.tmul_zero, mul_one]
    abel
  let q : Polynomial A :=
    D.eval (Polynomial A)
      (Polynomial.X ⊗ₜ[A] e - (1 : Polynomial A) ⊗ₜ[A] x + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
  have hqL : toL q = t * (Polynomial.aeval ti : Polynomial A →ₐ[A] L) (D.charpolyRev x) := by
    have hL1 : toL q = D.eval L (t ⊗ₜ[A] e - (1 : L) ⊗ₜ[A] x + (1 : L) ⊗ₜ[A] (1 - e)) := by
      dsimp only [q]; rw [D.eval_isCompat toL]; congr 1
      simp only [map_add, map_sub, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
        show toL Polynomial.X = t from Polynomial.toLaurent_X]
    have hL2 : D.eval L (t ⊗ₜ[A] e + (1 : L) ⊗ₜ[A] (1 - e)) = t := by
      have h0 := D.eval_isCompat toL (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
      rw [hrank, show toL Polynomial.X = t from Polynomial.toLaurent_X] at h0
      exact (congrArg (D.eval L) (by
        rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, map_one,
          show toL Polynomial.X = t from Polynomial.toLaurent_X])).trans h0.symm
    have hL3 : (Polynomial.aeval ti : Polynomial A →ₐ[A] L) (D.charpolyRev x) =
        D.eval L ((1 : L) ⊗ₜ[A] (1 : R) - ti ⊗ₜ[A] x) := by
      rw [PolynomialLaw.DeterminantLaw.charpolyRev_def, D.eval_isCompat (Polynomial.aeval ti)]
      simp [map_sub]
    rw [hL1, ← hmul, D.eval_mul, hL2, hL3]
  have hcoeff_rhs : ∀ (p : Polynomial A) (n : ℕ),
      (t * (Polynomial.aeval ti : Polynomial A →ₐ[A] L) p).coeff (n : ℤ) =
        if n = 0 then p.coeff 1 else if n = 1 then p.coeff 0 else 0 := fun p n ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂,
        Polynomial.coeff_add, Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial k a =>
      rw [aeval_monomial, show (algebraMap A L) a = LaurentPolynomial.C a from rfl,
        show ti ^ k = LaurentPolynomial.T (-(k : ℤ)) by
          change (LaurentPolynomial.T (-1 : ℤ)) ^ k = _
          rw [LaurentPolynomial.T_pow]; simp,
        mul_left_comm, show t * LaurentPolynomial.T (-(k : ℤ)) =
          LaurentPolynomial.T (1 - (k : ℤ)) by
          change LaurentPolynomial.T 1 * LaurentPolynomial.T (-(k : ℤ)) = _
          rw [← LaurentPolynomial.T_add]; ring_nf,
        ← LaurentPolynomial.single_eq_C_mul_T]
      rw [show (AddMonoidAlgebra.single (1 - (k : ℤ)) a : L).coeff (n : ℤ) =
          if 1 - (k : ℤ) = n then a else 0 from Finsupp.single_apply,
        Polynomial.coeff_monomial]
      simp only [Finsupp.single_apply]
      split_ifs <;> first | rfl | omega
  ext n
  have hc := congrArg (fun z : L ↦ z.coeff (n : ℤ)) hqL
  have htoL_coeff : (toL q).coeff (n : ℤ) = q.coeff n := by
    change (Polynomial.toLaurent q).coeff (n : ℤ) = q.coeff n
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
  rw [htoL_coeff, hcoeff_rhs] at hc
  rw [hc, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
    D.coeff_charpolyRev_zero, D.trace_eq_neg_coeff_charpolyRev_one]
  rcases n with _ | _ | n <;> simp

private def polyCoeffLinearMap (k : ℕ) : Polynomial A ⊗[A] R →ₗ[A] R :=
  (TensorProduct.lid A R).toLinearMap.comp ((Polynomial.lcoeff A k).rTensor R)

private lemma polyCoeffLinearMap_tmul (k : ℕ) (p : Polynomial A) (r : R) :
    polyCoeffLinearMap (A := A) k (p ⊗ₜ[A] r) = p.coeff k • r := by
  simp [polyCoeffLinearMap]

private lemma polyCoeffLinearMap_X_smul (k : ℕ) (z : Polynomial A ⊗[A] R) :
    polyCoeffLinearMap (A := A) (k + 1) ((Polynomial.X : Polynomial A) • z) =
      polyCoeffLinearMap (A := A) k z := by
  induction z using TensorProduct.inductionOn with
  | tmul p r =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, polyCoeffLinearMap_tmul, polyCoeffLinearMap_tmul,
      Polynomial.coeff_X_mul]
  | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

private lemma polyCoeffLinearMap_rankOne_pow {e x : R} (he : IsIdempotentElem e)
    (hxe : x * e = x) :
    ∀ (m : ℕ) (u : R), u * e = u →
      (∀ k, m < k →
        polyCoeffLinearMap (A := A) k
          (((1 : Polynomial A) ⊗ₜ[A] u) *
            ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ m) = 0) ∧
      polyCoeffLinearMap (A := A) m
        (((1 : Polynomial A) ⊗ₜ[A] u) *
          ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ m) = (-1 : A) ^ m • u
  | 0, u, _ => by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [pow_zero, mul_one, polyCoeffLinearMap_tmul, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hk)), zero_smul]
    · rw [pow_zero, mul_one, polyCoeffLinearMap_tmul, Polynomial.coeff_one, pow_zero]; simp
  | m + 1, u, hue => by
    have hstep :
        ((1 : Polynomial A) ⊗ₜ[A] u) *
            ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ (m + 1) =
          ((1 : Polynomial A) ⊗ₜ[A] (u * x)) *
              ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ m -
            (Polynomial.X : Polynomial A) •
              (((1 : Polynomial A) ⊗ₜ[A] u) *
                ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ m) := by
      rw [pow_succ', ← mul_assoc, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, hue, sub_mul,
        show (Polynomial.X ⊗ₜ[A] u) * ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ m =
          (Polynomial.X : Polynomial A) • (((1 : Polynomial A) ⊗ₜ[A] u) *
            ((1 : Polynomial A) ⊗ₜ[A] x - Polynomial.X ⊗ₜ[A] e) ^ m) by
          rw [← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    have huxe : (u * x) * e = u * x := by rw [mul_assoc, hxe]
    have ih1 := polyCoeffLinearMap_rankOne_pow he hxe m (u * x) huxe
    have ih2 := polyCoeffLinearMap_rankOne_pow he hxe m u hue
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases k with _ | k
      · omega
      · rw [hstep, map_sub, polyCoeffLinearMap_X_smul, ih1.1 (k + 1) (by omega),
          ih2.1 k (by omega), sub_zero]
    · rw [hstep, map_sub, polyCoeffLinearMap_X_smul, ih1.1 (m + 1) (Nat.lt_succ_self m),
        ih2.2, zero_sub, pow_succ, mul_smul, neg_one_smul, smul_neg]

/-- **Characteristic-Free Rank-One Corner Theorem**: in any Cayley–Hamilton algebra `(R, D)` over
any commutative ring `A`, if `e ∈ R` is an idempotent with `D(X e + (1 - e)) = X`, then every
element `x ∈ e R e` equals `(D.trace x) • e`. -/
theorem rankOne_corner_eq_smul {D : PolynomialLaw.DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) {e : R} (he : IsIdempotentElem e)
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X)
    {x : R} (hex : e * x = x) (hxe : x * e = x) :
    x = D.trace x • e := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1X : (1 : Polynomial A) = Polynomial.X := by rw [← hrank, D.eval_of_deg_zero]
    have h10 : (1 : A) = 0 := by simpa using congrArg (Polynomial.eval (0 : A)) h1X
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    have : Subsingleton R := Module.subsingleton A R
    exact Subsingleton.elim _ _
  let S := Polynomial A
  let T : S := Polynomial.X
  let y : S ⊗[A] R := (1 : S) ⊗ₜ[A] x + T ⊗ₜ[A] (1 - e)
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h1e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hx1 : x * (1 - e) = 0 := by rw [mul_sub, mul_one, hxe, sub_self]
  have hcp : (D.baseChange S).charpoly y =
      (Polynomial.X - C (C (D.trace x))) * (Polynomial.X - C T) ^ (d - 1) := by
    rw [PolynomialLaw.DeterminantLaw.charpoly_def, PolynomialLaw.DeterminantLaw.eval_baseChange]
    have harg : TensorProduct.AlgebraTensorModule.cancelBaseChange A S (Polynomial S) (Polynomial S)
        R (Polynomial.X ⊗ₜ[S] (1 : S ⊗[A] R) - (1 : Polynomial S) ⊗ₜ[S] y) =
        (Polynomial.X ⊗ₜ[A] e - (1 : Polynomial S) ⊗ₜ[A] x + (1 : Polynomial S) ⊗ₜ[A] (1 - e)) *
          ((1 : Polynomial S) ⊗ₜ[A] e + (Polynomial.X - C T) ⊗ₜ[A] (1 - e)) := by
      have hlhs : TensorProduct.AlgebraTensorModule.cancelBaseChange A S (Polynomial S)
          (Polynomial S) R (Polynomial.X ⊗ₜ[S] (1 : S ⊗[A] R) - (1 : Polynomial S) ⊗ₜ[S] y) =
          Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial S) ⊗ₜ[A] x - C T ⊗ₜ[A] (1 - e) := by
        rw [map_sub, TensorProduct.tmul_add, map_add]
        simp only [show (1 : S ⊗[A] R) = (1 : S) ⊗ₜ[A] (1 : R) from rfl,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, map_one,
          mul_one, one_mul, Polynomial.algebraMap_eq]
        abel
      rw [hlhs]
      simp only [add_mul, mul_add, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, he.eq, hxe,
        h1e, he1, hx1, he.one_sub.eq, TensorProduct.tmul_zero, mul_one, one_mul, add_zero,
        zero_add, sub_zero]
      rw [TensorProduct.sub_tmul,
        show Polynomial.X ⊗ₜ[A] (1 : R) = Polynomial.X ⊗ₜ[A] e + Polynomial.X ⊗ₜ[A] (1 - e) by
          rw [← TensorProduct.tmul_add, add_sub_cancel]]
      abel
    rw [harg, D.eval_mul]
    have hfac1 : D.eval (Polynomial S)
        (Polynomial.X ⊗ₜ[A] e - (1 : Polynomial S) ⊗ₜ[A] x + (1 : Polynomial S) ⊗ₜ[A] (1 - e)) =
        Polynomial.X - C (C (D.trace x)) := by
      let φ : Polynomial A →ₐ[A] Polynomial S := Polynomial.mapAlgHom (Polynomial.CAlgHom (R := A))
      have h1 := D.eval_isCompat φ
        (Polynomial.X ⊗ₜ[A] e - (1 : Polynomial A) ⊗ₜ[A] x + (1 : Polynomial A) ⊗ₜ[A] (1 - e))
      rw [eval_X_idem_sub_x_add_one_sub D hex hrank] at h1
      have hφ_lhs : φ (Polynomial.X - C (D.trace x)) = Polynomial.X - C (C (D.trace x)) := by
        change (Polynomial.X - C (D.trace x)).map C = Polynomial.X - C (C (D.trace x)); simp
      rw [← hφ_lhs, h1]; congr 1; simp [φ, map_add, map_sub]
    have hfac2 : D.eval (Polynomial S)
        ((1 : Polynomial S) ⊗ₜ[A] e + (Polynomial.X - C T) ⊗ₜ[A] (1 - e)) =
        (Polynomial.X - C T) ^ (d - 1) := by
      let ev : Polynomial A →ₐ[A] Polynomial S := Polynomial.aeval (Polynomial.X - C T)
      have h2 := D.eval_isCompat ev
        ((1 : Polynomial A) ⊗ₜ[A] e + Polynomial.X ⊗ₜ[A] (1 - e))
      rw [eval_one_idem_add_X_one_sub D hrank hd] at h2
      have hev_lhs : ev (Polynomial.X ^ (d - 1)) = (Polynomial.X - C T) ^ (d - 1) := by
        simp [ev, map_pow]
      rw [← hev_lhs, h2]; congr 1; simp [ev, map_add]
    rw [hfac1, hfac2]
  have hzero : ((1 : S) ⊗ₜ[A] (x - D.trace x • e)) *
      ((1 : S) ⊗ₜ[A] x - T ⊗ₜ[A] e) ^ (d - 1) = 0 := by
    have hch0 := hCH.charpolyEval_eq_zero S y
    rw [PolynomialLaw.DeterminantLaw.charpolyEval_def, hcp, map_mul, map_pow, map_sub, map_sub,
      aeval_X, aeval_C, aeval_C] at hch0
    let eS : S ⊗[A] R := (1 : S) ⊗ₜ[A] e
    have heSy : eS * y = (1 : S) ⊗ₜ[A] x := by
      simp only [eS, y, mul_add, Algebra.TensorProduct.tmul_mul_tmul, hex, he1,
        TensorProduct.tmul_zero, one_mul, add_zero]
    have hfirst : eS * (y - algebraMap S (S ⊗[A] R) (C (D.trace x))) =
        (1 : S) ⊗ₜ[A] (x - D.trace x • e) := by
      rw [mul_sub, heSy, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_self,
        RingHom.id_apply,
        show C (D.trace x) ⊗ₜ[A] e = (1 : S) ⊗ₜ[A] (D.trace x • e) by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
            Polynomial.algebraMap_eq, mul_one],
        TensorProduct.tmul_sub]
    have hpow_step : ∀ (m : ℕ) (z : S ⊗[A] R), z * eS = z →
        z * (y - algebraMap S (S ⊗[A] R) T) ^ m =
          z * ((1 : S) ⊗ₜ[A] x - T ⊗ₜ[A] e) ^ m := by
      intro m; induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        have hstep1 : z * (y - algebraMap S (S ⊗[A] R) T) =
            z * ((1 : S) ⊗ₜ[A] x - T ⊗ₜ[A] e) := by
          conv_lhs => rw [← hz]
          rw [mul_assoc z eS, mul_sub, heSy, Algebra.TensorProduct.algebraMap_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_self,
            RingHom.id_apply]
        have hstep2 : (z * ((1 : S) ⊗ₜ[A] x - T ⊗ₜ[A] e)) * eS =
            z * ((1 : S) ⊗ₜ[A] x - T ⊗ₜ[A] e) := by
          rw [mul_assoc, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, hxe, he.eq]
        rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc, hstep1, ih _ hstep2]
    have hfirst_e : ((1 : S) ⊗ₜ[A] (x - D.trace x • e)) * eS =
        (1 : S) ⊗ₜ[A] (x - D.trace x • e) := by
      simp only [eS, Algebra.TensorProduct.tmul_mul_tmul, mul_one, sub_mul, hxe, smul_mul_assoc,
        he.eq]
    have hmul0 := congrArg (eS * ·) hch0
    rw [mul_zero, ← mul_assoc, hfirst, hpow_step (d - 1) _ hfirst_e] at hmul0
    exact hmul0
  have hue : (x - D.trace x • e) * e = x - D.trace x • e := by
    rw [sub_mul, hxe, smul_mul_assoc, he.eq]
  have hcoeff := (polyCoeffLinearMap_rankOne_pow (A := A) he hxe (d - 1)
    (x - D.trace x • e) hue).2
  rw [hzero, map_zero] at hcoeff
  have hcancel := congrArg ((-1 : A) ^ (d - 1) • ·) hcoeff.symm
  rw [smul_zero, smul_smul, ← mul_pow, show (-1 : A) * (-1 : A) = 1 by ring, one_pow,
    one_smul] at hcancel
  exact sub_eq_zero.mp hcancel

/-- For a rank-one idempotent `e ∈ R` in a Cayley–Hamilton algebra `(R, D)`, the corner algebra
`e R e` is canonically isomorphic to `A` via `x ↦ D.trace x` with inverse `a ↦ a • e`. -/
def rankOneCornerAlgEquiv {D : PolynomialLaw.DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) {e : R} (he : IsIdempotentElem e)
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X) :
    he.Corner ≃ₐ[A] A where
  toFun x := D.trace x.1
  invFun a := ⟨a • e, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
  left_inv x := Subtype.ext <|
    (rankOne_corner_eq_smul hCH he hrank (he.mul_corner_val x) (he.corner_val_mul x)).symm
  right_inv a := by simp [map_smul, trace_eq_one_of_eval_idem_eq_X D hrank]
  map_mul' x y := by
    have hx := rankOne_corner_eq_smul hCH he hrank (he.mul_corner_val x) (he.corner_val_mul x)
    have hy := rankOne_corner_eq_smul hCH he hrank (he.mul_corner_val y) (he.corner_val_mul y)
    rw [IsIdempotentElem.Corner.val_mul]
    conv_lhs => rw [hx, hy]
    rw [smul_mul_smul_comm, he.eq, map_smul, smul_eq_mul,
      trace_eq_one_of_eval_idem_eq_X D hrank, mul_one]
  map_add' x y := by rw [IsIdempotentElem.Corner.val_add, map_add]
  commutes' a := by
    change D.trace (algebraMap A he.Corner a).1 = a
    rw [IsIdempotentElem.Corner.val_algebraMap, map_smul, smul_eq_mul,
      trace_eq_one_of_eval_idem_eq_X D hrank, mul_one]

@[simp]
theorem rankOneCornerAlgEquiv_apply {D : PolynomialLaw.DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) {e : R} (he : IsIdempotentElem e)
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X)
    (x : he.Corner) :
    rankOneCornerAlgEquiv hCH he hrank x = D.trace x.1 := by
  exact Eq.symm rfl

@[simp]
theorem rankOneCornerAlgEquiv_symm_val {D : PolynomialLaw.DeterminantLaw A R d}
    (hCH : D.IsCayleyHamilton) {e : R} (he : IsIdempotentElem e)
    (hrank : D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] e + (1 : Polynomial A) ⊗ₜ[A] (1 - e)) =
      Polynomial.X)
    (a : A) :
    ((rankOneCornerAlgEquiv hCH he hrank).symm a).1 = a • e := by
  exact Eq.symm rfl

end RankOneCorner

/-! ### 3. Matrix Cayley–Hamilton and Concrete Non-Vacuity Witness -/

section ConcreteWitness

/-- The standard matrix determinant law `ofMatrixDet A I` is Cayley–Hamilton over every commutative
ring `A` and finite index type `I`. -/
theorem isCayleyHamilton_ofMatrixDet (A : Type u) [CommRing A]
    (I : Type*) [Fintype I] [DecidableEq I] :
    (PolynomialLaw.DeterminantLaw.ofMatrixDet A I).IsCayleyHamilton := by
  rw [PolynomialLaw.DeterminantLaw.isCayleyHamilton_def]
  intro S _ _ x
  rw [PolynomialLaw.DeterminantLaw.charpolyEval_def]
  let eS : Matrix I I S ≃ₐ[A] S ⊗[A] Matrix I I A := matrixEquivTensor I A S
  let M : Matrix I I S := eS.symm x
  have hφ_comm : ∀ s : S, eS.symm (algebraMap S (S ⊗[A] Matrix I I A) s) =
      algebraMap S (Matrix I I S) s := fun s ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      matrixEquivTensor_apply_symm, Matrix.map_one (algebraMap A S) (map_zero _) (map_one _),
      Algebra.algebraMap_eq_smul_one]
  let φ : S ⊗[A] Matrix I I A →ₐ[S] Matrix I I S :=
    { eS.symm.toRingHom with commutes' := hφ_comm }
  have hcp : ((PolynomialLaw.DeterminantLaw.ofMatrixDet A I).baseChange S).charpoly x =
      M.charpoly := by
    rw [PolynomialLaw.DeterminantLaw.charpoly_def, PolynomialLaw.DeterminantLaw.eval_baseChange,
      PolynomialLaw.DeterminantLaw.eval_ofMatrixDet]
    congr 1
    have hmap : ∀ z : S ⊗[A] Matrix I I A,
        (matrixEquivTensor I A (Polynomial S)).symm
            (TensorProduct.AlgebraTensorModule.cancelBaseChange A S (Polynomial S) (Polynomial S)
              (Matrix I I A) ((1 : Polynomial S) ⊗ₜ[S] z)) =
          (eS.symm z).map Polynomial.C := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s N =>
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
          Polynomial.algebraMap_eq, matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm]
        ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
          IsScalarTower.algebraMap_apply A S (Polynomial S), Polynomial.algebraMap_eq]
      | add z₁ z₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add,
          Matrix.map_add _ (map_add Polynomial.C), h₁, h₂]
    rw [map_sub, map_sub, hmap x]
    have hX : (matrixEquivTensor I A (Polynomial S)).symm
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A S (Polynomial S) (Polynomial S)
          (Matrix I I A) (Polynomial.X ⊗ₜ[S] (1 : S ⊗[A] Matrix I I A))) =
        Matrix.scalar I Polynomial.X := by
      change (matrixEquivTensor I A (Polynomial S)).symm
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A S (Polynomial S) (Polynomial S)
          (Matrix I I A) (Polynomial.X ⊗ₜ[S] ((1 : S) ⊗ₜ[A] (1 : Matrix I I A)))) = _
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
        matrixEquivTensor_apply_symm, Matrix.map_one (algebraMap A (Polynomial S)) (map_zero _)
          (map_one _)]
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
    rw [hX]
    rfl
  apply eS.symm.injective
  change φ (aeval x (((PolynomialLaw.DeterminantLaw.ofMatrixDet A I).baseChange S).charpoly x)) =
    φ 0
  rw [map_zero, hcp, ← Polynomial.aeval_algHom_apply]
  exact Matrix.aeval_self_charpoly M

/-- Concrete non-vacuity witness over the Henselian local ring `ℤ_[2]`: on
`R = Matrix (Fin 2) (Fin 2) ℤ_[2]` with its standard degree-2 determinant law `D`, the idempotent
`e = E_{0, 0}` is nontrivial (`e ≠ 0`, `e ≠ 1`) of rank one (`D(X e + (1 - e)) = X`), its corner
satisfies `e R e = ℤ_[2] • e ≃ₐ[ℤ_[2]] ℤ_[2]`, and the residual diagonal idempotents over the
residue field lift to a complete orthogonal family of idempotents in `R`. -/
theorem exists_henselian_rankOne_corner_and_lift_witness :
    let D := PolynomialLaw.DeterminantLaw.ofMatrixDet ℤ_[2] (Fin 2)
    let e : Matrix (Fin 2) (Fin 2) ℤ_[2] := Matrix.single 0 0 1
    let π : Matrix (Fin 2) (Fin 2) ℤ_[2] →ₐ[ℤ_[2]]
        Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField ℤ_[2]) :=
      (IsScalarTower.toAlgHom ℤ_[2] ℤ_[2] (IsLocalRing.ResidueField ℤ_[2])).mapMatrix
    D.IsCayleyHamilton ∧
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 ∧
      D.eval (Polynomial ℤ_[2]) (Polynomial.X ⊗ₜ[ℤ_[2]] e +
        (1 : Polynomial ℤ_[2]) ⊗ₜ[ℤ_[2]] (1 - e)) = Polynomial.X ∧
      D.trace e = 1 ∧
      (∀ x : Matrix (Fin 2) (Fin 2) ℤ_[2], e * x = x → x * e = x → x = D.trace x • e) ∧
      ∃ f : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2],
        CompleteOrthogonalIdempotents f ∧
        ∀ i : Fin 2, π (f i) = Matrix.single i i 1 := by
  intro D e π
  have hCH : D.IsCayleyHamilton := isCayleyHamilton_ofMatrixDet ℤ_[2] (Fin 2)
  have he : IsIdempotentElem e := by
    change e * e = e
    simp [e, Matrix.single_mul_single_same]
  have he0 : e ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[2] ↦ M 0 0) h
    simp [e] at h00
  have he1 : e ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[2] ↦ M 1 1) h
    simp [e] at h11
  have hrank : D.eval (Polynomial ℤ_[2])
      (Polynomial.X ⊗ₜ[ℤ_[2]] e + (1 : Polynomial ℤ_[2]) ⊗ₜ[ℤ_[2]] (1 - e)) = Polynomial.X := by
    rw [PolynomialLaw.DeterminantLaw.eval_ofMatrixDet, map_add, matrixEquivTensor_apply_symm,
      matrixEquivTensor_apply_symm, one_smul]
    rw [Matrix.det_fin_two]
    simp [e, Matrix.map_apply]
  have htr : D.trace e = 1 := trace_eq_one_of_eval_idem_eq_X D hrank
  have hcorner : ∀ x : Matrix (Fin 2) (Fin 2) ℤ_[2],
      e * x = x → x * e = x → x = D.trace x • e := fun x hex hxe ↦
    rankOne_corner_eq_smul hCH he hrank hex hxe
  have hB : ∀ a ∈ IsLocalRing.maximalIdeal ℤ_[2],
      algebraMap ℤ_[2] (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField ℤ_[2])) a = 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply ℤ_[2] (IsLocalRing.ResidueField ℤ_[2])]
    change algebraMap (IsLocalRing.ResidueField ℤ_[2]) _ (IsLocalRing.residue ℤ_[2] a) = 0
    rw [(IsLocalRing.residue_eq_zero_iff a).mpr ha, map_zero]
  have hπ_surj : Function.Surjective π := fun M ↦ by
    choose g hg using fun i j ↦ IsLocalRing.residue_surjective (M i j)
    refine ⟨Matrix.of g, ?_⟩
    ext i j
    exact hg i j
  have hunit : ∀ x : Matrix (Fin 2) (Fin 2) ℤ_[2], π x = 1 → IsUnit x := fun x hx ↦
    isUnit_of_map_eq_one_local hCH π
      (PolynomialLaw.DeterminantLaw.ofMatrixDet (IsLocalRing.ResidueField ℤ_[2]) (Fin 2))
      (fun M ↦ by
        rw [PolynomialLaw.DeterminantLaw.ground_ofMatrixDet,
          PolynomialLaw.DeterminantLaw.ground_ofMatrixDet]
        exact (RingHom.map_det (IsLocalRing.residue ℤ_[2]) M).symm)
      hx
  have heBar : CompleteOrthogonalIdempotents
      (fun i : Fin 2 ↦ (Matrix.single i i 1 :
        Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField ℤ_[2]))) := by
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · change Matrix.single i i 1 * Matrix.single i i 1 = Matrix.single i i 1
      simp [Matrix.single_mul_single_same]
    · ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [Matrix.single_apply]
      split_ifs with h1 h2
      · exact absurd (h1.2.trans h2.1.symm) hij
      · exact mul_zero _
      · exact zero_mul _
      · exact mul_zero _
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  have hlift := lift_completeOrthogonalIdempotents hB (fun x ↦ hCH.isIntegral x) π hπ_surj hunit
    _ heBar
  exact ⟨hCH, he, he0, he1, hrank, htr, hcorner, hlift⟩

end ConcreteWitness

end

end GeneralizedMatrixAlgebra
