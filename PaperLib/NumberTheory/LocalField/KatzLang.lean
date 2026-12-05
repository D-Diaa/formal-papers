module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Katz--Lang Congruence Subgroups and Two-Dimensional Lattice Theorems

Pure-formalization under standard Lean axioms of Katz--Lang congruence-subgroup theorems (Katz
1981, *Invent. Math.* 62,
481--502): congruence subgroups and DVR quotient cardinalities, characteristic-free singular `2 × 2`
matrix lemmas, integral-domain and local-field Katz--Lang theorems, and `ℤ_[3]` witnesses.

## Main declarations

* `Matrix.katzLangSublattice`, `Matrix.katzLangSubgroup`, `Matrix.katzLangLatticeQuotientEquiv`,
  `Matrix.sub_one_mulVec_mem_katzLangSublattice`, `Matrix.mk_mulVec_eq_mk_of_mem_katzLangSubgroup`,
  `Matrix.pow_add_dvd_det_one_sub_of_mem_katzLangSubgroup`,
  `Matrix.natCard_katzLangLatticeQuotient_eq_mul`, `Ideal.natCard_quotient_span_pow_of_irreducible`,
  `Matrix.natCard_katzLangLatticeQuotient_eq_pow_add`.
* `Matrix.exists_right_or_left_kernel_of_det_eq_zero`,
  `Matrix.exists_fixed_vec_or_covec_of_det_one_sub_eq_zero`,
  `Matrix.exists_katzLangSubgroup_step_zero`, `Matrix.exists_katzLangSubgroup_of_dvd_det_one_sub`.
* `TauCeti.ContinuousRep.exists_basis_katzLangSubgroup_of_dvd_det_one_sub`,
  `TauCeti.ContinuousRep.exists_stable_lattice_quotient_trivial_action`.
* `Matrix.exists_nontrivial_mem_katzLangSubgroup_padicInt_three`,
  `Matrix.natCard_katzLangLatticeQuotient_padicInt_three`,
  `Matrix.exists_not_dvd_det_one_sub_padicInt_three`.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Private 2×2 Matrix Helpers -/

section PrivateHelpers

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a | ⟨0, _⟩, ⟨1, _⟩ => b | ⟨1, _⟩, ⟨0, _⟩ => c | ⟨1, _⟩, ⟨1, _⟩ => d

@[simp] private lemma mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl

@[simp] private lemma mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl

@[simp] private lemma mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl

@[simp] private lemma mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

variable {R : Type*} [CommRing R]

private lemma det_mat2 (a b c d : R) : (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

private lemma mat2_mul (a b c d e f g h : R) : mat2 a b c d * mat2 e f g h =
    mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one : mat2 (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private def shearLower (c : R) : GL (Fin 2) R :=
  ⟨mat2 1 0 c 1, mat2 1 0 (-c) 1, by simp [mat2_mul, mat2_one], by simp [mat2_mul, mat2_one]⟩

private def shearUpper (c : R) : GL (Fin 2) R :=
  ⟨mat2 1 c 0 1, mat2 1 (-c) 0 1, by simp [mat2_mul, mat2_one], by simp [mat2_mul, mat2_one]⟩

private def swapGL : GL (Fin 2) R :=
  ⟨mat2 0 1 1 0, mat2 0 1 1 0, by simp [mat2_mul, mat2_one], by simp [mat2_mul, mat2_one]⟩

private lemma shearLower_conj (c : R) (g : GL (Fin 2) R) : ((shearLower c)⁻¹ * g * shearLower c).1 =
    mat2 (g.1 0 0 + c * g.1 0 1) (g.1 0 1)
         (g.1 1 0 + c * g.1 1 1 - c * (g.1 0 0 + c * g.1 0 1)) (g.1 1 1 - c * g.1 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shearLower, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma shearUpper_conj (c : R) (g : GL (Fin 2) R) : ((shearUpper c)⁻¹ * g * shearUpper c).1 =
    mat2 (g.1 0 0 - c * g.1 1 0) (c * (g.1 0 0 - c * g.1 1 0) + g.1 0 1 - c * g.1 1 1)
         (g.1 1 0) (g.1 1 1 + c * g.1 1 0) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shearUpper, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma swapGL_conj (g : GL (Fin 2) R) :
    (swapGL⁻¹ * g * swapGL).1 = mat2 (g.1 1 1) (g.1 1 0) (g.1 0 1) (g.1 0 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_map_eq {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

private lemma det_conj_gl (P : GL (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) R) :
    (P⁻¹.1 * M * P.1).det = M.det := by
  have hP : P⁻¹.1.det * P.1.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hP, one_mul]

private lemma det_one_sub_conj (P g : GL (Fin 2) R) :
    (1 - (P⁻¹ * g * P).1).det = (1 - g.1).det := by
  rw [show 1 - (P⁻¹ * g * P).1 = P⁻¹.1 * (1 - g.1) * P.1 by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc], det_conj_gl]

private lemma mul_conj_eq (P g : GL (Fin 2) R) {B : Matrix (Fin 2) (Fin 2) R} {h : GL (Fin 2) R}
    (hmul : (P⁻¹ * g * P).1 * B = B * h.1) : g.1 * (P.1 * B) = (P.1 * B) * h.1 := by
  rw [← Matrix.mul_assoc, show g.1 * P.1 = P.1 * (P⁻¹ * g * P).1 by simp [Matrix.mul_assoc],
    Matrix.mul_assoc, hmul, Matrix.mul_assoc]

private lemma isUnit_det_gl (P : GL (Fin 2) R) : IsUnit P.1.det :=
  isUnit_iff_exists_inv.mpr ⟨P⁻¹.1.det, by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩

private lemma det_gl_mul_diag_right (P : GL (Fin 2) R) (π : R) :
    (P.1 * mat2 1 0 0 π).det = P.1.det * π := by rw [Matrix.det_mul, det_mat2]; ring

private lemma mul_left_cancel_of_det_ne_zero [IsDomain R] {A X Y : Matrix (Fin 2) (Fin 2) R}
    (hA : A.det ≠ 0) (h : A * X = A * Y) : X = Y := by
  have h1 := congrArg (A.adjugate * ·) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.one_mul] at h1
  ext i j; exact mul_left_cancel₀ hA (congrFun (congrFun h1 i) j)

private lemma det_eq_of_mul_eq [IsDomain R] {A X Y : Matrix (Fin 2) (Fin 2) R} (hA : A.det ≠ 0)
    (h : X * A = A * Y) : X.det = Y.det := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm X.det A.det] at hdet; exact mul_left_cancel₀ hA hdet

private lemma det_one_sub_eq_of_mul_eq [IsDomain R] {A X Y : Matrix (Fin 2) (Fin 2) R}
    (hA : A.det ≠ 0) (h : X * A = A * Y) : (1 - X).det = (1 - Y).det :=
  det_eq_of_mul_eq hA (by rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, h])

private lemma gl_of_mul_eq [IsDomain R] {A M : Matrix (Fin 2) (Fin 2) R} {g : GL (Fin 2) R}
    (hA : A.det ≠ 0) (h : g.1 * A = A * M) : ∃ h' : GL (Fin 2) R, h'.1 = M :=
  ⟨Matrix.nonsingInvUnit M <| (det_eq_of_mul_eq hA h) ▸ isUnit_det_gl g, rfl⟩

end PrivateHelpers

/-! ### Part 1: Katz--Lang Sublattices, Congruence Subgroups, and Quotients -/

section CongruenceSubgroups

variable {R : Type*} [CommRing R]

/-- The Katz--Lang sublattice `π ^ a • R ⊕ π ^ b • R` inside `Fin 2 → R`. -/
@[expose] def katzLangSublattice (π : R) (a b : ℕ) : Submodule R (Fin 2 → R) where
  carrier := {v | π ^ a ∣ v 0 ∧ π ^ b ∣ v 1}
  zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
  add_mem' hx hy := ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨dvd_mul_of_dvd_right hx.1 r, dvd_mul_of_dvd_right hx.2 r⟩

/-- Defining formula for `Matrix.katzLangSublattice`. -/
theorem katzLangSublattice_def (π : R) (a b : ℕ) :
    (katzLangSublattice π a b : Set (Fin 2 → R)) = {v | π ^ a ∣ v 0 ∧ π ^ b ∣ v 1} := rfl

@[simp, grind =] theorem mem_katzLangSublattice_iff {π : R} {a b : ℕ} {v : Fin 2 → R} :
    v ∈ katzLangSublattice π a b ↔ π ^ a ∣ v 0 ∧ π ^ b ∣ v 1 := Iff.rfl

/-- Characterization of entrywise Katz--Lang congruence via action on `Fin 2 → R`. -/
theorem forall_mulVec_sub_mem_katzLangSublattice_iff {π : R} {a b : ℕ}
    {M : Matrix (Fin 2) (Fin 2) R} :
    (∀ v : Fin 2 → R, M *ᵥ v - v ∈ katzLangSublattice π a b) ↔
      π ^ a ∣ (M 0 0 - 1) ∧ π ^ a ∣ M 0 1 ∧ π ^ b ∣ M 1 0 ∧ π ^ b ∣ (M 1 1 - 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01, h10, h11⟩ v ↦ ⟨?_, ?_⟩⟩
  · have h0 := h ![1, 0]; have h1 := h ![0, 1]
    simp only [mem_katzLangSublattice_iff, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      zero_add, sub_zero] at h0 h1; exact ⟨h0.1, h1.1, h0.2, h1.2⟩
  · rw [show (M *ᵥ v - v) 0 = (M 0 0 - 1) * v 0 + M 0 1 * v 1 by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
    exact dvd_add (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
  · rw [show (M *ᵥ v - v) 1 = M 1 0 * v 0 + (M 1 1 - 1) * v 1 by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
    exact dvd_add (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_left h11 _)

/-- The Katz--Lang congruence subgroup of `GL (Fin 2) R` of level `(a, b)`. -/
@[expose] def katzLangSubgroup (π : R) (a b : ℕ) : Subgroup (GL (Fin 2) R) where
  carrier := {g | π ^ a ∣ (g.1 0 0 - 1) ∧ π ^ a ∣ g.1 0 1 ∧
      π ^ b ∣ g.1 1 0 ∧ π ^ b ∣ (g.1 1 1 - 1)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := forall_mulVec_sub_mem_katzLangSublattice_iff.mp fun v ↦ by
    simpa [Matrix.mulVec_mulVec] using add_mem
      (forall_mulVec_sub_mem_katzLangSublattice_iff.mpr hg (h.1 *ᵥ v))
      (forall_mulVec_sub_mem_katzLangSublattice_iff.mpr hh v)
  inv_mem' {g} hg := forall_mulVec_sub_mem_katzLangSublattice_iff.mp fun v ↦ by
    simpa [Matrix.mulVec_mulVec] using neg_mem
      (forall_mulVec_sub_mem_katzLangSublattice_iff.mpr hg (g⁻¹.1 *ᵥ v))

/-- Defining formula for `Matrix.katzLangSubgroup`. -/
theorem katzLangSubgroup_def (π : R) (a b : ℕ) :
    (katzLangSubgroup π a b : Set (GL (Fin 2) R)) =
      {g | π ^ a ∣ (g.1 0 0 - 1) ∧ π ^ a ∣ g.1 0 1 ∧
        π ^ b ∣ g.1 1 0 ∧ π ^ b ∣ (g.1 1 1 - 1)} := rfl

@[simp, grind =] theorem mem_katzLangSubgroup_iff {π : R} {a b : ℕ} {g : GL (Fin 2) R} :
    g ∈ katzLangSubgroup π a b ↔
      π ^ a ∣ (g.1 0 0 - 1) ∧ π ^ a ∣ g.1 0 1 ∧ π ^ b ∣ g.1 1 0 ∧ π ^ b ∣ (g.1 1 1 - 1) := Iff.rfl

/-- Every `g ∈ katzLangSubgroup π a b` satisfies `g *ᵥ v - v ∈ katzLangSublattice π a b`. -/
theorem sub_one_mulVec_mem_katzLangSublattice {π : R} {a b : ℕ} {g : GL (Fin 2) R}
    (hg : g ∈ katzLangSubgroup π a b) (v : Fin 2 → R) :
    g.1 *ᵥ v - v ∈ katzLangSublattice π a b := forall_mulVec_sub_mem_katzLangSublattice_iff.mpr hg v

/-- Every `g ∈ katzLangSubgroup π a b` acts trivially on
`(Fin 2 → R) ⧸ katzLangSublattice π a b`. -/
theorem mk_mulVec_eq_mk_of_mem_katzLangSubgroup {π : R} {a b : ℕ} {g : GL (Fin 2) R}
    (hg : g ∈ katzLangSubgroup π a b) (v : Fin 2 → R) :
    Submodule.Quotient.mk (p := katzLangSublattice π a b) (g.1 *ᵥ v) =
      Submodule.Quotient.mk (p := katzLangSublattice π a b) v :=
  (Submodule.Quotient.eq _).mpr (sub_one_mulVec_mem_katzLangSublattice hg v)

/-- Every `g ∈ katzLangSubgroup π a b` satisfies `π ^ (a + b) ∣ det (1 - g)`. -/
theorem pow_add_dvd_det_one_sub_of_mem_katzLangSubgroup {π : R} {a b : ℕ} {g : GL (Fin 2) R}
    (hg : g ∈ katzLangSubgroup π a b) : π ^ (a + b) ∣ (1 - g.1).det := by
  rcases hg with ⟨h00, h01, h10, h11⟩
  rw [show (1 - g.1).det = (g.1 0 0 - 1) * (g.1 1 1 - 1) - g.1 0 1 * g.1 1 0 by
    simp [Matrix.det_fin_two]; ring, pow_add]
  exact dvd_sub (mul_dvd_mul h00 h11) (mul_dvd_mul h01 h10)

/-- Explicit `R`-linear equivalence `(Fin 2 → R) ⧸ katzLangSublattice π a b ≃ₗ[R]
(R ⧸ Ideal.span {π ^ a}) × (R ⧸ Ideal.span {π ^ b})`. -/
@[expose] noncomputable def katzLangLatticeQuotientEquiv (π : R) (a b : ℕ) :
    ((Fin 2 → R) ⧸ katzLangSublattice π a b) ≃ₗ[R]
      (R ⧸ Ideal.span {π ^ a}) × (R ⧸ Ideal.span {π ^ b}) :=
  let fwd : (Fin 2 → R) →ₗ[R] (R ⧸ Ideal.span {π ^ a}) × (R ⧸ Ideal.span {π ^ b}) :=
    (Submodule.mkQ (Ideal.span {π ^ a}) ∘ₗ LinearMap.proj 0).prod
      (Submodule.mkQ (Ideal.span {π ^ b}) ∘ₗ LinearMap.proj 1)
  (Submodule.quotEquivOfEq _ _ <| by
    ext v; simp [fwd, LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]).trans <|
    fwd.quotKerEquivOfSurjective fun ⟨x, y⟩ ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨![r, s], rfl⟩

@[simp, grind =] theorem katzLangLatticeQuotientEquiv_apply (π : R) (a b : ℕ) (v : Fin 2 → R) :
    katzLangLatticeQuotientEquiv π a b (Submodule.Quotient.mk v) =
      (Ideal.Quotient.mk (Ideal.span {π ^ a}) (v 0),
        Ideal.Quotient.mk (Ideal.span {π ^ b}) (v 1)) := rfl

@[simp, grind =] theorem katzLangLatticeQuotientEquiv_symm_apply (π : R) (a b : ℕ) (r s : R) :
    (katzLangLatticeQuotientEquiv π a b).symm
      (Ideal.Quotient.mk (Ideal.span {π ^ a}) r, Ideal.Quotient.mk (Ideal.span {π ^ b}) s) =
      Submodule.Quotient.mk ![r, s] := (katzLangLatticeQuotientEquiv π a b).injective (by simp)

/-- Product cardinality formula for `(Fin 2 → R) ⧸ katzLangSublattice π a b`. -/
theorem natCard_katzLangLatticeQuotient_eq_mul (π : R) (a b : ℕ) :
    Nat.card ((Fin 2 → R) ⧸ katzLangSublattice π a b) =
      Nat.card (R ⧸ Ideal.span {π ^ a}) * Nat.card (R ⧸ Ideal.span {π ^ b}) := by
  rw [Nat.card_congr (katzLangLatticeQuotientEquiv π a b).toEquiv, Nat.card_prod]

end CongruenceSubgroups
end Matrix

namespace Ideal
/-- Over a DVR, `R ⧸ (π ^ k)` for irreducible `π` has cardinality `(Nat.card (R ⧸ (π))) ^ k`. -/
theorem natCard_quotient_span_pow_of_irreducible {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (k : ℕ) :
    Nat.card (R ⧸ Ideal.span {π ^ k}) = (Nat.card (R ⧸ Ideal.span {π})) ^ k := by
  rw [show Ideal.span {π ^ k} = IsLocalRing.maximalIdeal R ^ k by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow],
    show Ideal.span {π} = IsLocalRing.maximalIdeal R from hπ.maximalIdeal_eq.symm]
  exact TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow k
end Ideal

namespace Matrix
/-- Over a DVR with uniformizer `π`, `(Fin 2 → R) ⧸ katzLangSublattice π a b` has cardinality
`(Nat.card (R ⧸ Ideal.span {π})) ^ (a + b)`. -/
theorem natCard_katzLangLatticeQuotient_eq_pow_add {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (a b : ℕ) :
    Nat.card ((Fin 2 → R) ⧸ katzLangSublattice π a b) =
      (Nat.card (R ⧸ Ideal.span {π})) ^ (a + b) := by
  rw [natCard_katzLangLatticeQuotient_eq_mul, Ideal.natCard_quotient_span_pow_of_irreducible hπ,
    Ideal.natCard_quotient_span_pow_of_irreducible hπ, ← pow_add]

/-! ### Part 2: Katz's Singular 2×2 Matrix Lemmas -/

section SingularLemmas

variable {k : Type*} [Field k]

private lemma mulVec_ne_zero_of_gl (P : GL (Fin 2) k) {v : Fin 2 → k} (hv : v ≠ 0) :
    P.1 *ᵥ v ≠ 0 := fun h ↦ hv (by simpa [Matrix.mulVec_mulVec] using congrArg (P⁻¹.1 *ᵥ ·) h)

private lemma vecMul_ne_zero_of_gl (P : GL (Fin 2) k) {w : Fin 2 → k} (hw : w ≠ 0) :
    w ᵥ* P.1 ≠ 0 := fun h ↦ hw (by simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* P⁻¹.1) h)

private lemma exists_gl_mul_eq_e00 {M : Matrix (Fin 2) (Fin 2) k} (hM : M ≠ 0) (hdet : M.det = 0) :
    ∃ P Q : GL (Fin 2) k, P.1 * M * Q.1 = mat2 1 0 0 0 := by
  have step (N : Matrix (Fin 2) (Fin 2) k) (hNdet : N.det = 0) (hN00 : N 0 0 ≠ 0) :
      ∃ P Q : GL (Fin 2) k, P.1 * N * Q.1 = mat2 1 0 0 0 := by
    let P := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (mat2 (N 0 0)⁻¹ 0 (-N 1 0 * (N 0 0)⁻¹) 1) (by rw [det_mat2]; simp [hN00])
    have hdet' : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by simpa [Matrix.det_fin_two] using hNdet
    refine ⟨P, shearUpper (-(N 0 0)⁻¹ * N 0 1), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, shearUpper, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hN00]
    · ring
    · ring
    · linear_combination hdet'
  have hnz : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h; push Not at h; exact hM (by ext i j; fin_cases i <;> fin_cases j <;> simp [h])
  let J : GL (Fin 2) k := swapGL
  rcases hnz with h00 | h01 | h10 | h11
  · exact step M hdet h00
  · obtain ⟨P, Q, h⟩ := step (M * J.1) (by simp [hdet])
      (by simpa [J, swapGL, Matrix.mul_apply, Fin.sum_univ_two] using h01)
    exact ⟨P, J * Q, by simpa [Matrix.mul_assoc] using h⟩
  · obtain ⟨P, Q, h⟩ := step (J.1 * M) (by simp [hdet])
      (by simpa [J, swapGL, Matrix.mul_apply, Fin.sum_univ_two] using h10)
    exact ⟨P * J, Q, by simpa [Matrix.mul_assoc] using h⟩
  · obtain ⟨P, Q, h⟩ := step (J.1 * M * J.1) (by simp [hdet])
      (by simpa [J, swapGL, Matrix.mul_apply, Fin.sum_univ_two] using h11)
    exact ⟨P * J, J * Q, by simpa [Matrix.mul_assoc] using h⟩

/-- **Katz's additive singular 2×2 matrix lemma** (characteristic-free): every additive subgroup of
singular `2 × 2` matrices over a field admits a common nonzero right or left kernel vector. -/
theorem exists_right_or_left_kernel_of_det_eq_zero
    (S : AddSubgroup (Matrix (Fin 2) (Fin 2) k)) (hdet : ∀ M ∈ S, M.det = 0) :
    (∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ M ∈ S, M *ᵥ v = 0) ∨
      (∃ w : Fin 2 → k, w ≠ 0 ∧ ∀ M ∈ S, w ᵥ* M = 0) := by
  by_cases hzero : ∀ M ∈ S, M = 0
  · exact Or.inl ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0),
      fun M hM ↦ by rw [hzero M hM, Matrix.zero_mulVec]⟩
  push Not at hzero; obtain ⟨M₀, hM₀S, hM₀ne⟩ := hzero
  obtain ⟨P, Q, hPQ⟩ := exists_gl_mul_eq_e00 hM₀ne (hdet M₀ hM₀S)
  have hN11 {M} (hM : M ∈ S) : (P.1 * M * Q.1) 1 1 = 0 := by
    have h1 : (P.1 * M * Q.1).det = 0 := by simp [hdet M hM]
    have h2 : (P.1 * M * Q.1 + mat2 1 0 0 0).det = 0 := by
      rw [← hPQ, ← Matrix.add_mul, ← Matrix.mul_add]; simp [hdet _ (S.add_mem hM hM₀S)]
    simp only [Matrix.det_fin_two, Matrix.add_apply, mat2_00, mat2_01, mat2_10, mat2_11,
      add_zero] at h1 h2; linear_combination h2 - h1
  have hprod {M} (hM : M ∈ S) : (P.1 * M * Q.1) 0 1 = 0 ∨ (P.1 * M * Q.1) 1 0 = 0 := by
    have h1 : (P.1 * M * Q.1).det = 0 := by simp [hdet M hM]
    rw [Matrix.det_fin_two, hN11 hM] at h1; exact mul_eq_zero.mp (by linear_combination -h1)
  by_cases h01 : ∀ M ∈ S, (P.1 * M * Q.1) 0 1 = 0
  · refine Or.inl ⟨Q.1 *ᵥ ![0, 1], mulVec_ne_zero_of_gl Q (fun h ↦ one_ne_zero (congrFun h 1)),
      fun M hM ↦ ?_⟩
    simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrArg (P⁻¹.1 *ᵥ ·)
      (show (P.1 * M * Q.1) *ᵥ ![0, 1] = 0 by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01 M hM,
          hN11 hM])
  · push Not at h01; obtain ⟨M₁, hM₁S, hM₁01⟩ := h01
    have h10 {M} (hM : M ∈ S) : (P.1 * M * Q.1) 1 0 = 0 := by
      by_contra hM10; rcases hprod (S.add_mem hM₁S hM) with hs | hs
      · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, (hprod hM).resolve_right hM10,
          add_zero] at hs; exact hM₁01 hs
      · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, (hprod hM₁S).resolve_left hM₁01,
          zero_add] at hs; exact hM10 hs
    refine Or.inr ⟨![0, 1] ᵥ* P.1, vecMul_ne_zero_of_gl P (fun h ↦ one_ne_zero (congrFun h 1)),
      fun M hM ↦ ?_⟩
    simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc] using congrArg (· ᵥ* Q⁻¹.1)
      (show ![0, 1] ᵥ* (P.1 * M * Q.1) = 0 by
        ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10 hM, hN11 hM])

private lemma exists_conj_upper_of_det_one_sub_eq_zero {g : GL (Fin 2) k}
    (h1 : (1 - g.1).det = 0) :
    ∃ P : GL (Fin 2) k, (P⁻¹ * g * P).1 0 0 = 1 ∧ (P⁻¹ * g * P).1 1 0 = 0 ∧
      (P⁻¹ * g * P).1 1 1 = g.1.det := by
  have h1' : (1 - g.1 0 0) * (1 - g.1 1 1) - (-g.1 0 1) * (-g.1 1 0) = 0 := by
    simpa [Matrix.det_fin_two] using h1
  by_cases h01 : g.1 0 1 ≠ 0
  · refine ⟨shearLower ((1 - g.1 0 0) * (g.1 0 1)⁻¹),
      by rw [shearLower_conj]; simp only [mat2_00]; field_simp [h01]; ring,
      by rw [shearLower_conj]; simp only [mat2_10]; field_simp [h01]; linear_combination -h1',
      by rw [shearLower_conj]; simp only [mat2_11, Matrix.det_fin_two]; field_simp [h01]
         linear_combination -h1'⟩
  · push Not at h01; by_cases hw1 : g.1 1 1 = 1
    · exact ⟨swapGL, by rw [swapGL_conj]; simp [hw1], by rw [swapGL_conj]; simp [h01],
        by rw [swapGL_conj]; simp [Matrix.det_fin_two, h01, hw1]⟩
    · rw [h01, neg_zero, zero_mul, sub_zero, mul_eq_zero] at h1'
      have hg00 : g.1 0 0 = 1 :=
        (sub_eq_zero.mp (h1'.resolve_right (sub_ne_zero.mpr (Ne.symm hw1)))).symm
      refine ⟨shearLower (g.1 1 0 * (1 - g.1 1 1)⁻¹), by rw [shearLower_conj]; simp [hg00, h01],
        by rw [shearLower_conj]; simp only [mat2_10, hg00, h01, mul_zero, add_zero]
           field_simp [sub_ne_zero.mpr (Ne.symm hw1)]; ring,
        by rw [shearLower_conj]; simp [Matrix.det_fin_two, hg00, h01]⟩

/-- **Katz's eigenvalue-1 subgroup lemma** (characteristic-free): every subgroup `H ≤ GL (Fin 2) k`
with `det (1 - g) = 0` for all `g ∈ H` admits a common nonzero fixed vector or covector. -/
theorem exists_fixed_vec_or_covec_of_det_one_sub_eq_zero
    (H : Subgroup (GL (Fin 2) k)) (hdet : ∀ g ∈ H, (1 - g.1).det = 0) :
    (∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ g ∈ H, g.1 *ᵥ v = v) ∨
      (∃ w : Fin 2 → k, w ≠ 0 ∧ ∀ g ∈ H, w ᵥ* g.1 = w) := by
  have hfix_vec (P : GL (Fin 2) k)
      (hP : ∀ g ∈ H, (P⁻¹ * g * P).1 0 0 = 1 ∧ (P⁻¹ * g * P).1 1 0 = 0) :
      ∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ g ∈ H, g.1 *ᵥ v = v :=
    ⟨P.1 *ᵥ ![1, 0], mulVec_ne_zero_of_gl P (fun h ↦ one_ne_zero (congrFun h 0)), fun g hg ↦ by
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrArg (P.1 *ᵥ ·)
        (show (P⁻¹ * g * P).1 *ᵥ ![1, 0] = ![1, 0] by
          ext i; fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
          · exact (hP g hg).1
          · exact (hP g hg).2)⟩
  by_cases htriv : ∀ g ∈ H, g = 1
  · exact Or.inl ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0),
      fun g hg ↦ by rw [htriv g hg, Units.val_one, Matrix.one_mulVec]⟩
  by_cases hdet1 : ∃ g₀ ∈ H, g₀.1.det ≠ 1
  · obtain ⟨g₀, hg₀H, hg₀det⟩ := hdet1
    obtain ⟨P₀, h00, h10, h11⟩ := exists_conj_upper_of_det_one_sub_eq_zero (hdet g₀ hg₀H)
    let Q := shearUpper ((P₀⁻¹ * g₀ * P₀).1 0 1 * (g₀.1.det - 1)⁻¹); let P := P₀ * Q
    have hP : (P⁻¹ * g₀ * P).1 = mat2 1 0 0 g₀.1.det := by
      rw [show P⁻¹ * g₀ * P = Q⁻¹ * (P₀⁻¹ * g₀ * P₀) * Q by simp [P, mul_assoc],
        shearUpper_conj, h00, h10, h11]
      ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [sub_ne_zero.mpr hg₀det]; ring
    have h00_prod {g} (hg : g ∈ H) :
        (P⁻¹ * g * P).1 0 0 = 1 ∧ ((P⁻¹ * g * P).1 0 1 = 0 ∨ (P⁻¹ * g * P).1 1 0 = 0) := by
      let h := (P⁻¹ * g * P).1
      have h1' : (1 - h 0 0) * (1 - h 1 1) - (-h 0 1) * (-h 1 0) = 0 := by
        simpa [h, Matrix.det_fin_two] using (det_one_sub_conj P g).trans (hdet g hg)
      have h2' : (1 - h 0 0) * (1 - g₀.1.det * h 1 1) - (-h 0 1) * (-(g₀.1.det * h 1 0)) = 0 := by
        have := (det_one_sub_conj P (g₀ * g)).trans (hdet _ (H.mul_mem hg₀H hg))
        rw [show (P⁻¹ * (g₀ * g) * P).1 = mat2 1 0 0 g₀.1.det * h by
          rw [show P⁻¹ * (g₀ * g) * P = (P⁻¹ * g₀ * P) * (P⁻¹ * g * P) by group, Units.val_mul,
            hP]] at this
        simpa [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using this
      have hde : h 0 0 * h 1 1 - h 0 1 * h 1 0 = h 1 1 := sub_eq_zero.mp <| (mul_eq_zero.mp
        (by linear_combination h2' - h1' : (g₀.1.det - 1) * (h 0 0 * h 1 1 - h 0 1 * h 1 0 - h 1 1)
          = 0)).resolve_left (sub_ne_zero.mpr hg₀det)
      have hx : h 0 0 = 1 := by linear_combination hde - h1'
      exact ⟨hx, mul_eq_zero.mp (by linear_combination -hde + h 1 1 * hx)⟩
    by_cases h10' : ∀ g ∈ H, (P⁻¹ * g * P).1 1 0 = 0
    · exact Or.inl (hfix_vec P fun g hg ↦ ⟨(h00_prod hg).1, h10' g hg⟩)
    · push Not at h10'; obtain ⟨g₂, hg₂H, hg₂10⟩ := h10'
      have h01 {g} (hg : g ∈ H) : (P⁻¹ * g * P).1 0 1 = 0 := by
        by_contra hg01; have hm := (h00_prod (H.mul_mem hg hg₂H)).1
        rw [show (P⁻¹ * (g * g₂) * P).1 = (P⁻¹ * g * P).1 * (P⁻¹ * g₂ * P).1 by
            rw [show P⁻¹ * (g * g₂) * P = (P⁻¹ * g * P) * (P⁻¹ * g₂ * P) by group]; rfl,
          Matrix.mul_apply, Fin.sum_univ_two, (h00_prod hg).1, (h00_prod hg₂H).1, one_mul] at hm
        exact (mul_eq_zero.mp (by linear_combination hm)).elim hg01 hg₂10
      refine Or.inr ⟨![1, 0] ᵥ* P⁻¹.1,
        vecMul_ne_zero_of_gl P⁻¹ (fun h ↦ one_ne_zero (congrFun h 0)), fun g hg ↦ ?_⟩
      simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc] using congrArg (· ᵥ* P⁻¹.1)
        (show ![1, 0] ᵥ* (P⁻¹ * g * P).1 = ![1, 0] by
          ext j; fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
          · exact (h00_prod hg).1
          · exact h01 hg)
  · push Not at hdet1 htriv; obtain ⟨g₀, hg₀H, hg₀ne⟩ := htriv
    obtain ⟨P, h00, h10, h11⟩ := exists_conj_upper_of_det_one_sub_eq_zero (hdet g₀ hg₀H)
    rw [hdet1 g₀ hg₀H] at h11; let b := (P⁻¹ * g₀ * P).1 0 1
    have hb : b ≠ 0 := fun hb0 ↦ hg₀ne <| by
      have h1 : P⁻¹ * g₀ * P = 1 := Units.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, hb0, b]
      calc g₀ = P * (P⁻¹ * g₀ * P) * P⁻¹ := by group
        _ = 1 := by rw [h1]; group
    have hdet_p {g} (hg : g ∈ H) : (P⁻¹ * g * P).1.det = 1 := (det_conj_gl P g.1).trans (hdet1 g hg)
    have htr {g} (hg : g ∈ H) : (P⁻¹ * g * P).1 0 0 + (P⁻¹ * g * P).1 1 1 = 2 := by
      have hd := hdet_p hg; have h1 := (det_one_sub_conj P g).trans (hdet g hg)
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub] at hd h1
      linear_combination hd - h1
    refine Or.inl (hfix_vec P fun g hg ↦ ?_)
    have htr1 := htr hg; have htr2 := htr (H.mul_mem hg₀H hg)
    rw [show (P⁻¹ * (g₀ * g) * P).1 = mat2 1 b 0 1 * (P⁻¹ * g * P).1 by
      rw [show P⁻¹ * (g₀ * g) * P = (P⁻¹ * g₀ * P) * (P⁻¹ * g * P) by group, Units.val_mul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, b]] at htr2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11,
      one_mul, zero_mul, zero_add] at htr2
    have hz : (P⁻¹ * g * P).1 1 0 = 0 := (mul_eq_zero.mp
      (by linear_combination htr2 - htr1 : b * (P⁻¹ * g * P).1 1 0 = 0)).resolve_left hb
    have hd := hdet_p hg; rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hd
    exact ⟨sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 2)
      (by linear_combination (P⁻¹ * g * P).1 0 0 * htr1 - hd), hz⟩

end SingularLemmas

/-! ### Part 3: Katz--Lang Congruence Theorem Over Integral Domains -/

section IntegralDomain

variable {R : Type*} [CommRing R]

private lemma qmk_eq_zero {π x : R} : Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma dvd_pow_succ_of_qmk {π x y : R} {a : ℕ} (hx : x = π ^ a * y)
    (hq : Ideal.Quotient.mk (Ideal.span {π}) y = 0) : π ^ (a + 1) ∣ x := by
  obtain ⟨t, ht⟩ := qmk_eq_zero.mp hq; exact ⟨t, by rw [hx, ht, pow_succ]; ring⟩

private lemma exists_lift_ker_right {π : R} [(Ideal.span {π}).IsMaximal]
    {v : Fin 2 → R ⧸ Ideal.span {π}} (hv0 : v 0 ≠ 0) :
    ∃ c : R, ∀ x y : R, Ideal.Quotient.mk (Ideal.span {π}) x * v 0 +
      Ideal.Quotient.mk (Ideal.span {π}) y * v 1 = 0 → π ∣ x + c * y := by
  let _ := Ideal.Quotient.field (Ideal.span {π})
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (v 1 * (v 0)⁻¹)
  refine ⟨c, fun x y h ↦ qmk_eq_zero.mp (mul_right_cancel₀ hv0 ?_)⟩
  rw [zero_mul, map_add, map_mul, hc]; field_simp [hv0]; linear_combination h

private lemma exists_lift_ker_left {π : R} [(Ideal.span {π}).IsMaximal]
    {w : Fin 2 → R ⧸ Ideal.span {π}} (hw0 : w 0 ≠ 0) :
    ∃ c : R, ∀ x y : R, w 0 * Ideal.Quotient.mk (Ideal.span {π}) x +
      w 1 * Ideal.Quotient.mk (Ideal.span {π}) y = 0 → π ∣ x - c * y := by
  let _ := Ideal.Quotient.field (Ideal.span {π})
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (-(w 1 * (w 0)⁻¹))
  refine ⟨c, fun x y h ↦ qmk_eq_zero.mp (mul_left_cancel₀ hw0 ?_)⟩
  rw [mul_zero, map_sub, map_mul, hc]; field_simp [hw0]; linear_combination h

variable [IsDomain R]

private lemma conj_diag_right {π : R} (hπ : π ≠ 0) {g : GL (Fin 2) R} (h10 : π ∣ g.1 1 0) :
    ∃ h : GL (Fin 2) R, g.1 * mat2 1 0 0 π = mat2 1 0 0 π * h.1 ∧
      h.1 0 0 = g.1 0 0 ∧ h.1 0 1 = π * g.1 0 1 ∧ π * h.1 1 0 = g.1 1 0 ∧ h.1 1 1 = g.1 1 1 := by
  obtain ⟨c, hc⟩ := h10; let M := mat2 (g.1 0 0) (π * g.1 0 1) c (g.1 1 1)
  have hmul : g.1 * mat2 1 0 0 π = mat2 1 0 0 π * M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hc, mul_comm]
  obtain ⟨h, hh⟩ := gl_of_mul_eq (by simp [det_mat2, hπ]) hmul
  exact ⟨h, hh ▸ hmul, by simp [hh, M], by simp [hh, M], by simp [hh, M, hc], by simp [hh, M]⟩

private lemma conj_diag_left {π : R} (hπ : π ≠ 0) {g : GL (Fin 2) R} (h01 : π ∣ g.1 0 1) :
    ∃ h : GL (Fin 2) R, g.1 * mat2 π 0 0 1 = mat2 π 0 0 1 * h.1 ∧
      h.1 0 0 = g.1 0 0 ∧ π * h.1 0 1 = g.1 0 1 ∧ h.1 1 0 = π * g.1 1 0 ∧ h.1 1 1 = g.1 1 1 := by
  obtain ⟨b, hb⟩ := h01; let M := mat2 (g.1 0 0) b (π * g.1 1 0) (g.1 1 1)
  have hmul : g.1 * mat2 π 0 0 1 = mat2 π 0 0 1 * M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hb, mul_comm]
  obtain ⟨h, hh⟩ := gl_of_mul_eq (by simp [det_mat2, hπ]) hmul
  exact ⟨h, hh ▸ hmul, by simp [hh, M], by simp [hh, M, hb], by simp [hh, M], by simp [hh, M]⟩

private lemma exists_katzLangSubgroup_step_zero_zero {π : R} (hπ : π ≠ 0)
    [(Ideal.span {π}).IsMaximal] {G : Subgroup (GL (Fin 2) R)}
    (hdvd : ∀ g ∈ G, π ∣ (1 - g.1).det) :
    ∃ a' b' : ℕ, a' + b' = 1 ∧ ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det ∣ π ∧ A.det ≠ 0 ∧ ∀ g ∈ G, ∃ h ∈ katzLangSubgroup π a' b', g.1 * A = A * h.1 := by
  let _ := Ideal.Quotient.field (Ideal.span {π})
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let red := Matrix.GeneralLinearGroup.map (n := Fin 2) q
  have hdet_red : ∀ h ∈ G.map red, (1 - h.1).det = 0 := by
    rintro _ ⟨g, hg, rfl⟩
    rw [show 1 - (red g).1 = (1 - g.1).map q by ext i j; fin_cases i <;> fin_cases j <;> simp [red],
      det_map_eq, qmk_eq_zero]; exact hdvd g hg
  rcases exists_fixed_vec_or_covec_of_det_one_sub_eq_zero (G.map red) hdet_red with
    ⟨v, hv0, hv⟩ | ⟨w, hw0, hw⟩
  · have ⟨P, s, hPv⟩ : ∃ (P : GL (Fin 2) R) (s : R ⧸ Ideal.span {π}),
        P.1.map q *ᵥ ![1, 0] = s • v := by
      by_cases h0 : v 0 ≠ 0
      · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (v 1 * (v 0)⁻¹)
        exact ⟨shearLower c, (v 0)⁻¹, by ext i; fin_cases i <;>
          simp [q, shearLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc, h0, mul_comm]⟩
      · push Not at h0; have h1 : v 1 ≠ 0 := fun h1 ↦ hv0 (by ext i; fin_cases i <;> assumption)
        exact ⟨swapGL, (v 1)⁻¹, by ext i; fin_cases i <;>
          simp [swapGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]⟩
    refine ⟨1, 0, rfl, P.1 * mat2 1 0 0 π,
      by rw [det_gl_mul_diag_right]; exact (isUnit_det_gl P).mul_left_dvd.mpr dvd_rfl,
      by rw [det_gl_mul_diag_right]; exact mul_ne_zero (isUnit_det_gl P).ne_zero hπ, fun g hg ↦ ?_⟩
    have hfix : (P⁻¹ * g * P).1.map q *ᵥ ![1, 0] = ![1, 0] := by
      have h1 : (P.1.map q) *ᵥ ((P⁻¹ * g * P).1.map q *ᵥ ![1, 0]) = (P.1.map q) *ᵥ ![1, 0] := by
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,
          show P.1 * (P⁻¹ * g * P).1 = g.1 * P.1 by simp [Matrix.mul_assoc],
          Matrix.map_mul, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul]
        exact congrArg (s • ·) (hv (red g) ⟨g, hg, rfl⟩)
      simpa [Matrix.mulVec_mulVec, ← Matrix.map_mul] using congrArg (P⁻¹.1.map q *ᵥ ·) h1
    have h0 : q ((P⁻¹ * g * P).1 0 0) = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix 0
    have h1 : q ((P⁻¹ * g * P).1 1 0) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix 1
    obtain ⟨h, hmul, hh00, hh01, _, _⟩ := conj_diag_right hπ (qmk_eq_zero.mp h1)
    exact ⟨h, ⟨by rw [pow_one, hh00, ← qmk_eq_zero, map_sub, map_one, h0, sub_self],
      by simp [hh01], by simp, by simp⟩, mul_conj_eq P g hmul⟩
  · have ⟨Q, s, hQw⟩ : ∃ (Q : GL (Fin 2) R) (s : R ⧸ Ideal.span {π}),
        (s • w) ᵥ* Q.1.map q = ![1, 0] := by
      by_cases h0 : w 0 ≠ 0
      · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (-(w 1 * (w 0)⁻¹))
        exact ⟨shearUpper c, (w 0)⁻¹, by ext j; fin_cases j <;>
          simp [q, shearUpper, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc, h0]; ring⟩
      · push Not at h0; have h1 : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext i; fin_cases i <;> assumption)
        exact ⟨swapGL, (w 1)⁻¹, by ext j; fin_cases j <;>
          simp [swapGL, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1]⟩
    refine ⟨1, 0, rfl, Q.1, (isUnit_det_gl Q).dvd, (isUnit_det_gl Q).ne_zero, fun g hg ↦ ?_⟩
    let h := Q⁻¹ * g * Q; have hwg : w ᵥ* g.1.map q = w := hw (red g) ⟨g, hg, rfl⟩
    have hfix : ![1, 0] ᵥ* h.1.map q = ![1, 0] := by
      rw [← hQw, Matrix.vecMul_vecMul, ← Matrix.map_mul,
        show Q.1 * h.1 = g.1 * Q.1 by simp [h, Matrix.mul_assoc],
        Matrix.map_mul, ← Matrix.vecMul_vecMul, Matrix.smul_vecMul, hwg, hQw]
    have h0 : q (h.1 0 0) = 1 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hfix 0
    have h1 : q (h.1 0 1) = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hfix 1
    exact ⟨h, ⟨by rw [pow_one, ← qmk_eq_zero, map_sub, map_one, h0, sub_self],
      by simpa using qmk_eq_zero.mp h1, by simp, by simp⟩, by simp [h, Matrix.mul_assoc]⟩

/-- **Katz's twisted-product step (`a ≥ 1, b = 0`)**: lifting a subgroup of `katzLangSubgroup π a 0`
satisfying `π ^ (a + 1) ∣ det (1 - g)` into `katzLangSubgroup π (a + 1) 0` or
`katzLangSubgroup π a 1`. -/
theorem exists_katzLangSubgroup_step_zero {π : R} (hπ : π ≠ 0) [(Ideal.span {π}).IsMaximal]
    {G : Subgroup (GL (Fin 2) R)} {a : ℕ} (ha : 1 ≤ a) (hG : G ≤ katzLangSubgroup π a 0)
    (hdvd : ∀ g ∈ G, π ^ (a + 1) ∣ (1 - g.1).det) :
    ∃ a' b' : ℕ, a' + b' = a + 1 ∧ ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det ∣ π ∧ A.det ≠ 0 ∧ ∀ g ∈ G, ∃ h ∈ katzLangSubgroup π a' b', g.1 * A = A * h.1 := by
  classical
  let _ := Ideal.Quotient.field (Ideal.span {π})
  let q := Ideal.Quotient.mk (Ideal.span {π}); have hπa : π ^ a ≠ 0 := pow_ne_zero a hπ
  have hqπa : q (π ^ a) = 0 := qmk_eq_zero.mpr (dvd_pow_self π (by omega))
  let α {g : GL (Fin 2) R} (hg : g ∈ katzLangSubgroup π a 0) : R := Classical.choose hg.1
  let β {g : GL (Fin 2) R} (hg : g ∈ katzLangSubgroup π a 0) : R := Classical.choose hg.2.1
  have hα {g} (hg : g ∈ katzLangSubgroup π a 0) : g.1 0 0 - 1 = π ^ a * α hg :=
    Classical.choose_spec hg.1
  have hβ {g} (hg : g ∈ katzLangSubgroup π a 0) : g.1 0 1 = π ^ a * β hg :=
    Classical.choose_spec hg.2.1
  have hα_dvd {g} (hg : g ∈ katzLangSubgroup π a 0) : π ^ (a + 1) ∣ g.1 0 0 - 1 ↔ q (α hg) = 0 := by
    rw [qmk_eq_zero, hα hg, pow_succ, mul_dvd_mul_iff_left hπa]
  have hβ_dvd {g} (hg : g ∈ katzLangSubgroup π a 0) : π ^ (a + 1) ∣ g.1 0 1 ↔ q (β hg) = 0 := by
    rw [qmk_eq_zero, hβ hg, pow_succ, mul_dvd_mul_iff_left hπa]
  have mul_mod {g₁ g₂} (h₁ : g₁ ∈ katzLangSubgroup π a 0) (h₂ : g₂ ∈ katzLangSubgroup π a 0) :
      let hm := (katzLangSubgroup π a 0).mul_mem h₁ h₂
      q (α hm) = q (α h₁) + q (α h₂) + q (β h₁) * q (g₂.1 1 0) ∧
      q (β hm) = q (β h₂) + q (β h₁) * q (g₂.1 1 1) ∧
      q ((g₁ * g₂).1 1 0) = q (g₁.1 1 0) + q (g₁.1 1 1) * q (g₂.1 1 0) ∧
      q ((g₁ * g₂).1 1 1) = q (g₁.1 1 1) * q (g₂.1 1 1) := by
    intro hm
    have hg₁ : g₁.1 0 0 = 1 + π ^ a * α h₁ := by linear_combination hα h₁
    have hg₂ : g₂.1 0 0 = 1 + π ^ a * α h₂ := by linear_combination hα h₂
    refine ⟨by simpa [hqπa] using congrArg q (mul_left_cancel₀ hπa (show π ^ a * α hm =
        π ^ a * (α h₁ + α h₂ + β h₁ * g₂.1 1 0 + π ^ a * α h₁ * α h₂) by
      rw [← hα hm]; simp [Matrix.mul_apply, Fin.sum_univ_two, hg₁, hg₂, hβ h₁]; ring)),
      by simpa [hqπa] using congrArg q (mul_left_cancel₀ hπa (show π ^ a * β hm =
        π ^ a * (β h₂ + β h₁ * g₂.1 1 1 + π ^ a * α h₁ * β h₂) by
      rw [← hβ hm]; simp [Matrix.mul_apply, Fin.sum_univ_two, hg₁, hβ h₁, hβ h₂]; ring)),
      by rw [show (g₁ * g₂).1 1 0 = g₁.1 1 0 * (1 + π ^ a * α h₂) + g₁.1 1 1 * g₂.1 1 0
          by simp [Matrix.mul_apply, Fin.sum_univ_two, hg₂]]; simp [hqπa],
      by rw [show (g₁ * g₂).1 1 1 = g₁.1 1 0 * (π ^ a * β h₂) + g₁.1 1 1 * g₂.1 1 1
          by simp [Matrix.mul_apply, Fin.sum_univ_two, hβ h₂]]; simp [hqπa]⟩
  have det_rel {g} (hg : g ∈ katzLangSubgroup π a 0) (hd : π ^ (a + 1) ∣ (1 - g.1).det) :
      q (α hg) * (1 - q (g.1 1 1)) + q (β hg) * q (g.1 1 0) = 0 := by
    obtain ⟨r, hr⟩ := hd; rw [pow_succ] at hr
    have h1 : (1 - g.1).det = -(π ^ a * (α hg * (1 - g.1 1 1) + β hg * g.1 1 0)) := by
      have hg00 : 1 - g.1 0 0 = -(π ^ a * α hg) := by linear_combination -hα hg
      simp [Matrix.det_fin_two, hg00, hβ hg]; ring
    have h3 : α hg * (1 - g.1 1 1) + β hg * g.1 1 0 = -(π * r) :=
      mul_left_cancel₀ hπa (by linear_combination h1 - hr)
    simpa only [map_add, map_mul, map_sub, map_one] using
      (qmk_eq_zero.mpr ⟨-r, by linear_combination h3⟩ :
        q (α hg * (1 - g.1 1 1) + β hg * g.1 1 0) = 0)
  by_cases hδ1 : ∀ g ∈ G, q (g.1 1 1) = 1
  · have hβγ {g} (hg : g ∈ G) : q (β (hG hg)) = 0 ∨ q (g.1 1 0) = 0 := by
      have hr := det_rel (hG hg) (hdvd g hg); rw [hδ1 g hg, sub_self, mul_zero, zero_add] at hr
      exact mul_eq_zero.mp hr
    by_cases hγ0 : ∀ g ∈ G, π ∣ g.1 1 0
    · exact ⟨a, 1, rfl, 1, by simp, by simp, fun g hg ↦ ⟨g, ⟨(hG hg).1, (hG hg).2.1,
        by simpa using hγ0 g hg,
        by rw [pow_one, ← qmk_eq_zero, map_sub, map_one, hδ1 g hg, sub_self]⟩, by simp⟩⟩
    · push Not at hγ0; obtain ⟨g₂, hg₂G, hg₂γ⟩ := hγ0
      have hqγ₂ : q (g₂.1 1 0) ≠ 0 := mt qmk_eq_zero.mp hg₂γ
      have hβ0 {g} (hg : g ∈ G) : π ^ (a + 1) ∣ g.1 0 1 := (hβ_dvd (hG hg)).mpr <| by
        by_contra hqβ; obtain ⟨_, hqβm, hqγm, _⟩ := mul_mod (hG hg) (hG hg₂G)
        rcases hβγ (G.mul_mem hg hg₂G) with hmβ | hmγ
        · rw [hmβ, (hβγ hg₂G).resolve_right hqγ₂, zero_add, hδ1 g₂ hg₂G, mul_one] at hqβm
          exact hqβ hqβm.symm
        · rw [hmγ, (hβγ hg).resolve_left hqβ, hδ1 g hg, one_mul, zero_add] at hqγm
          exact hqγ₂ hqγm.symm
      refine ⟨a, 1, rfl, mat2 π 0 0 1, by simp [det_mat2], by simp [det_mat2, hπ], fun g hg ↦ ?_⟩
      obtain ⟨h, hmul, hh00, hh01, hh10, hh11⟩ :=
        conj_diag_left hπ (dvd_trans (dvd_pow_self π (by omega)) (hβ0 hg))
      exact ⟨h, ⟨hh00 ▸ (hG hg).1,
        (mul_dvd_mul_iff_left hπ).mp (by rw [hh01, ← pow_succ']; exact hβ0 hg),
        by rw [pow_one, hh10]; exact dvd_mul_right π _,
        by rw [pow_one, hh11, ← qmk_eq_zero, map_sub, map_one, hδ1 g hg, sub_self]⟩, hmul⟩
  · push Not at hδ1; obtain ⟨g₀, hg₀G, hg₀δ⟩ := hδ1
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (-q (g₀.1 1 0) * (q (g₀.1 1 1) - 1)⁻¹)
    let U := shearLower c; let g₁ := U⁻¹ * g₀ * U
    have hUmem {g} (hg : g ∈ G) : U⁻¹ * g * U ∈ katzLangSubgroup π a 0 := by
      rw [mem_katzLangSubgroup_iff, shearLower_conj]
      exact ⟨⟨α (hG hg) + c * β (hG hg), by simp; linear_combination hα (hG hg) + c * hβ (hG hg)⟩,
        ⟨β (hG hg), by simp [hβ (hG hg)]⟩, by simp, by simp⟩
    have hg₁δ : q (g₁.1 1 1) = q (g₀.1 1 1) := by
      rw [show g₁.1 1 1 = g₀.1 1 1 - c * (π ^ a * β (hG hg₀G)) by
        rw [shearLower_conj]; simp [hβ (hG hg₀G)]]; simp [q, hqπa]
    have hg₁γ : q (g₁.1 1 0) = 0 := by
      rw [show g₁.1 1 0 = g₀.1 1 0 + c * (g₀.1 1 1 - 1) - c * (π ^ a * (α (hG hg₀G) +
          c * β (hG hg₀G))) by
        rw [shearLower_conj]; simp; linear_combination -c * hα (hG hg₀G) - c * c * hβ (hG hg₀G)]
      rw [map_sub, map_add, map_mul, map_sub, map_one, map_mul, map_mul, hqπa, zero_mul, mul_zero,
        sub_zero, show q c = -q (g₀.1 1 0) * (q (g₀.1 1 1) - 1)⁻¹ from hc]
      field_simp [sub_ne_zero.mpr hg₀δ]; ring
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (-q (β (hUmem hg₀G)) * (1 - q (g₀.1 1 1))⁻¹)
    let V := shearUpper (π ^ a * d); let P : GL (Fin 2) R := U * V
    let conjP : GL (Fin 2) R →* GL (Fin 2) R := (MulAut.conj P⁻¹).toMonoidHom; let H := G.map conjP
    have hconj (g : GL (Fin 2) R) : conjP g = V⁻¹ * (U⁻¹ * g * U) * V := by
      simp [conjP, P, mul_assoc]
    have hH : H ≤ katzLangSubgroup π a 0 := by
      rintro _ ⟨g, hg, rfl⟩; rw [hconj g]; let gu := U⁻¹ * g * U; have hgu := hUmem hg
      change V⁻¹ * gu * V ∈ katzLangSubgroup π a 0; rw [mem_katzLangSubgroup_iff, shearUpper_conj]
      exact ⟨⟨α hgu - d * gu.1 1 0, by simp; linear_combination hα hgu⟩,
        ⟨β hgu + d * (1 - gu.1 1 1) + π ^ a * d * (α hgu - d * gu.1 1 0),
          by simp; linear_combination π ^ a * d * hα hgu + hβ hgu⟩, by simp, by simp⟩
    have hHdvd : ∀ h ∈ H, π ^ (a + 1) ∣ (1 - h.1).det := by
      rintro _ ⟨g, hg, rfl⟩
      rw [show conjP g = P⁻¹ * g * P by simp [conjP, mul_assoc], det_one_sub_conj]; exact hdvd g hg
    let g₂ := conjP g₀; have hg₂H : g₂ ∈ H := ⟨g₀, hg₀G, rfl⟩
    have hg₂eq : g₂ = V⁻¹ * g₁ * V := hconj g₀
    have hg₂δ : q (g₂.1 1 1) = q (g₀.1 1 1) := by
      rw [show g₂.1 1 1 = g₁.1 1 1 + π ^ a * d * g₁.1 1 0 by rw [hg₂eq, shearUpper_conj]; simp]
      simp [q, hqπa, hg₁δ]
    have hg₂γ : q (g₂.1 1 0) = 0 := by
      rw [show g₂.1 1 0 = g₁.1 1 0 by rw [hg₂eq, shearUpper_conj]; simp]; exact hg₁γ
    have hg₂β : q (β (hH hg₂H)) = 0 := (hβ_dvd (hH hg₂H)).mp <| dvd_pow_succ_of_qmk
      (show g₂.1 0 1 = π ^ a * (β (hUmem hg₀G) + d * (1 - g₁.1 1 1) +
          π ^ a * d * (α (hUmem hg₀G) - d * g₁.1 1 0)) by
        rw [hg₂eq, shearUpper_conj]; simp
        linear_combination π ^ a * d * hα (hUmem hg₀G) + hβ (hUmem hg₀G)) <| by
      rw [map_add, map_add, map_mul, map_sub, map_one, map_mul, map_mul, hqπa, zero_mul, zero_mul,
        add_zero, hg₁δ, show q d = -q (β (hUmem hg₀G)) * (1 - q (g₀.1 1 1))⁻¹ from hd]
      field_simp [sub_ne_zero.mpr hg₀δ.symm]; ring
    have hg₂α : q (α (hH hg₂H)) = 0 := by
      have hr := det_rel (hH hg₂H) (hHdvd g₂ hg₂H); rw [hg₂δ, hg₂γ, mul_zero, add_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr hg₀δ.symm)
    have hα_all {g} (hg : g ∈ H) : q (α (hH hg)) = 0 := by
      have hrel1 := det_rel (hH hg) (hHdvd g hg)
      have hrel2 := det_rel (hH (H.mul_mem hg₂H hg)) (hHdvd _ (H.mul_mem hg₂H hg))
      obtain ⟨hqαp, hqβp, hqγp, hqδp⟩ := mul_mod (hH hg₂H) (hH hg)
      simp only [hg₂α, hg₂β, hg₂γ, zero_mul, zero_add, add_zero] at hqαp hqβp hqγp
      rw [hqαp, hqβp, hqγp, hqδp, hg₂δ] at hrel2
      exact (mul_eq_zero.mp (by linear_combination hrel2 - q (g₀.1 1 1) * hrel1 :
        q (α (hH hg)) * (1 - q (g₀.1 1 1)) = 0)).resolve_right (sub_ne_zero.mpr hg₀δ.symm)
    by_cases hβall : ∀ g ∈ H, π ^ (a + 1) ∣ g.1 0 1
    · exact ⟨a + 1, 0, rfl, P.1, (isUnit_det_gl P).dvd, (isUnit_det_gl P).ne_zero,
        fun g hg ↦ ⟨conjP g, ⟨(hα_dvd (hH ⟨g, hg, rfl⟩)).mpr (hα_all ⟨g, hg, rfl⟩),
          hβall _ ⟨g, hg, rfl⟩, by simp, by simp⟩, by simp [conjP, Matrix.mul_assoc]⟩⟩
    · push Not at hβall; obtain ⟨g₃, hg₃H, hg₃β⟩ := hβall
      have hγall {g} (hg : g ∈ H) : π ∣ g.1 1 0 := qmk_eq_zero.mp <| by
        obtain ⟨hqm, _, _, _⟩ := mul_mod (hH hg₃H) (hH hg)
        rw [hα_all (H.mul_mem hg₃H hg), hα_all hg₃H, hα_all hg, zero_add, zero_add] at hqm
        exact (mul_eq_zero.mp hqm.symm).resolve_left (mt (hβ_dvd (hH hg₃H)).mpr hg₃β)
      refine ⟨a + 1, 0, rfl, P.1 * mat2 1 0 0 π,
        by rw [det_gl_mul_diag_right]; exact (isUnit_det_gl P).mul_left_dvd.mpr dvd_rfl,
        by rw [det_gl_mul_diag_right]; exact mul_ne_zero (isUnit_det_gl P).ne_zero hπ,
        fun g hg ↦ ?_⟩
      obtain ⟨h, hmul, hh00, hh01, _, _⟩ := conj_diag_right hπ (hγall ⟨g, hg, rfl⟩)
      exact ⟨h, ⟨hh00 ▸ (hα_dvd (hH ⟨g, hg, rfl⟩)).mpr (hα_all ⟨g, hg, rfl⟩),
        by rw [hh01, pow_succ']; exact mul_dvd_mul_left π (hH ⟨g, hg, rfl⟩).2.1, by simp, by simp⟩,
        mul_conj_eq P g (by simpa [conjP, mul_assoc] using hmul)⟩

private lemma exists_mem_katzLangSubgroup_of_mul_diag {π : R} {a' b' : ℕ}
    {A M : Matrix (Fin 2) (Fin 2) R} {g : GL (Fin 2) R} (hA : A.det ≠ 0)
    (hmul : (g.1 - 1) * A = A * (mat2 (π ^ a') 0 0 (π ^ b') * M)) :
    ∃ h ∈ katzLangSubgroup π a' b', g.1 * A = A * h.1 := by
  have h1 : g.1 * A = A * (1 + mat2 (π ^ a') 0 0 (π ^ b') * M) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← hmul, Matrix.sub_mul, Matrix.one_mul]; abel
  obtain ⟨h, hh⟩ := gl_of_mul_eq hA h1
  refine ⟨h, ?_, hh ▸ h1⟩
  rw [mem_katzLangSubgroup_iff, hh]
  refine ⟨⟨M 0 0, ?_⟩, ⟨M 0 1, ?_⟩, ⟨M 1 0, ?_⟩, ⟨M 1 1, ?_⟩⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma exists_katzLangSubgroup_step_pos_le {π : R} (hπ : π ≠ 0)
    [(Ideal.span {π}).IsMaximal] {G : Subgroup (GL (Fin 2) R)} {a b : ℕ}
    (hb : 1 ≤ b) (hba : b ≤ a) (hG : G ≤ katzLangSubgroup π a b)
    (hdvd : ∀ g ∈ G, π ^ (a + b + 1) ∣ (1 - g.1).det) :
    ∃ a' b' : ℕ, a' + b' = a + b + 1 ∧ ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det ∣ π ∧ A.det ≠ 0 ∧ ∀ g ∈ G, ∃ h ∈ katzLangSubgroup π a' b', g.1 * A = A * h.1 := by
  classical
  let _ := Ideal.Quotient.field (Ideal.span {π}); let q := Ideal.Quotient.mk (Ideal.span {π})
  have hπa : π ^ a ≠ 0 := pow_ne_zero a hπ; have hπb : π ^ b ≠ 0 := pow_ne_zero b hπ
  have hqπa : q (π ^ a) = 0 := qmk_eq_zero.mpr (dvd_pow_self π (by omega))
  have hqπb : q (π ^ b) = 0 := qmk_eq_zero.mpr (dvd_pow_self π (by omega))
  have hpow : π ^ (a - b) * π ^ b = π ^ a := by rw [← pow_add, Nat.sub_add_cancel hba]
  let D := mat2 (π ^ a) 0 0 (π ^ b); have hDdet : D.det ≠ 0 := by rw [det_mat2]; simp [hπa, hπb]
  let ex : G → Matrix (Fin 2) (Fin 2) R := fun g ↦
    mat2 (Classical.choose (hG g.2).1) (Classical.choose (hG g.2).2.1)
      (Classical.choose (hG g.2).2.2.1) (Classical.choose (hG g.2).2.2.2)
  have hD_ex (g : G) : g.1.1 = 1 + D * ex g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, ex, Matrix.mul_apply, Fin.sum_univ_two,
      ← Classical.choose_spec (hG g.2).1, ← Classical.choose_spec (hG g.2).2.1,
      ← Classical.choose_spec (hG g.2).2.2.1, ← Classical.choose_spec (hG g.2).2.2.2]
  have hsub_ex (g : G) : g.1.1 - 1 = D * ex g := by rw [hD_ex g]; abel
  let Mbar : G → Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span {π}) := fun g ↦ (ex g).map q
  have hMbar_one : Mbar 1 = 0 := by
    have h1 := hD_ex 1; simp only [OneMemClass.coe_one, Units.val_one, left_eq_add] at h1
    have h0 : ex 1 = 0 := mul_left_cancel_of_det_ne_zero hDdet (by rw [h1, Matrix.mul_zero])
    ext i j; simp [Mbar, h0]
  have hMbar_mul (g₁ g₂ : G) : Mbar (g₁ * g₂) = Mbar g₁ + Mbar g₂ := by
    have hex_mul : ex (g₁ * g₂) = ex g₁ + ex g₂ + ex g₁ * D * ex g₂ :=
      mul_left_cancel_of_det_ne_zero hDdet <| add_left_cancel (a := (1 : Matrix (Fin 2) (Fin 2) R))
        <| by
          rw [← hD_ex (g₁ * g₂), Subgroup.coe_mul, Units.val_mul, hD_ex g₁, hD_ex g₂]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
    ext i j; simp [Mbar, hex_mul, Matrix.mul_apply, Fin.sum_univ_two, D, hqπa, hqπb]
  let S : AddSubgroup (Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span {π})) :=
    { carrier := Set.range Mbar, zero_mem' := ⟨1, hMbar_one⟩
      add_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, hMbar_mul g₁ g₂⟩
      neg_mem' := by rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, eq_neg_of_add_eq_zero_right
        (by rw [← hMbar_mul, mul_inv_cancel, hMbar_one])⟩ }
  have hSdet : ∀ M ∈ S, M.det = 0 := by
    rintro _ ⟨g, rfl⟩; rw [det_map_eq, qmk_eq_zero]; obtain ⟨r, hr⟩ := hdvd g.1 g.2
    have h1 : (1 - g.1.1).det = π ^ (a + b) * (ex g).det := by
      rw [show 1 - g.1.1 = -(D * ex g) by rw [hD_ex g]; abel, Matrix.det_neg, Fintype.card_fin,
        Matrix.det_mul, det_mat2]; simp [pow_add]
    rw [pow_succ] at hr
    exact ⟨r, mul_left_cancel₀ (pow_ne_zero (a + b) hπ) (by linear_combination -h1 + hr)⟩
  rcases exists_right_or_left_kernel_of_det_eq_zero S hSdet with ⟨v, hv0, hv⟩ | ⟨w, hw0, hw⟩
  · by_cases hv00 : v 0 ≠ 0
    · obtain ⟨c, hker⟩ := exists_lift_ker_right hv00
      refine ⟨a + 1, b, by omega, mat2 1 0 c π, by simp [det_mat2], by simp [det_mat2, hπ],
        fun g hg ↦ ?_⟩
      let E := ex ⟨g, hg⟩; have hkv := hv (Mbar ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨r0, hr0⟩ := hker (E 0 0) (E 0 1) <| by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mbar, E, q] using congrFun hkv 0
      obtain ⟨r1, hr1⟩ := hker (E 1 0) (E 1 1) <| by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mbar, E, q] using congrFun hkv 1
      refine exists_mem_katzLangSubgroup_of_mul_diag (by simp [det_mat2, hπ])
        (M := mat2 r0 (E 0 1) (r1 - c * π ^ (a - b) * r0) (E 1 1 - c * π ^ (a - b) * E 0 1)) ?_
      rw [hsub_ex ⟨g, hg⟩]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, E, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      · linear_combination π ^ a * hr0
      · ring
      · linear_combination π ^ b * hr1 + c * π * r0 * hpow
      · linear_combination c * π * E 0 1 * hpow
    · push Not at hv00; have hv1 : v 1 ≠ 0 := fun h1 ↦ hv0 (by ext i; fin_cases i <;> assumption)
      refine ⟨a, b + 1, by omega, mat2 π 0 0 1, by simp [det_mat2], by simp [det_mat2, hπ],
        fun g hg ↦ ?_⟩
      let E := ex ⟨g, hg⟩; have hkv := hv (Mbar ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨r0, hr0⟩ := qmk_eq_zero.mp <| (mul_eq_zero.mp <| by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mbar, hv00] using
          congrFun hkv 0).resolve_right hv1
      obtain ⟨r1, hr1⟩ := qmk_eq_zero.mp <| (mul_eq_zero.mp <| by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mbar, hv00] using
          congrFun hkv 1).resolve_right hv1
      refine exists_mem_katzLangSubgroup_of_mul_diag (by simp [det_mat2, hπ])
        (M := mat2 (E 0 0) r0 (E 1 0) r1) ?_
      rw [hsub_ex ⟨g, hg⟩]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, E, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, hr0, hr1] <;> ring
  · by_cases hw00 : w 0 ≠ 0
    · obtain ⟨c, hker⟩ := exists_lift_ker_left hw00; let d := c * π ^ (a - b)
      refine ⟨a + 1, b, by omega, mat2 1 d 0 1, by simp [det_mat2], by simp [det_mat2],
        fun g hg ↦ ?_⟩
      let E := ex ⟨g, hg⟩; have hkw := hw (Mbar ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨r0, hr0⟩ := hker (E 0 0) (E 1 0) <| by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Mbar, E, q] using congrFun hkw 0
      obtain ⟨r1, hr1⟩ := hker (E 0 1) (E 1 1) <| by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Mbar, E, q] using congrFun hkw 1
      refine exists_mem_katzLangSubgroup_of_mul_diag (by simp [det_mat2])
        (M := mat2 r0 (d * r0 + r1) (E 1 0) (d * E 1 0 + E 1 1)) ?_
      rw [hsub_ex ⟨g, hg⟩]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, E, d, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      · linear_combination π ^ a * hr0 - c * E 1 0 * hpow
      · linear_combination c * π ^ (a - b) * π ^ a * hr0 + π ^ a * hr1 -
          (c * E 1 1 + c * c * π ^ (a - b) * E 1 0) * hpow
      · ring
    · push Not at hw00; have hw1 : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext i; fin_cases i <;> assumption)
      refine ⟨a, b + 1, by omega, 1, by simp, by simp, fun g hg ↦ ?_⟩
      let E := ex ⟨g, hg⟩; have hkw := hw (Mbar ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨r0, hr0⟩ := qmk_eq_zero.mp <| (mul_eq_zero.mp <| by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Mbar, hw00] using
          congrFun hkw 0).resolve_left hw1
      obtain ⟨r1, hr1⟩ := qmk_eq_zero.mp <| (mul_eq_zero.mp <| by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Mbar, hw00] using
          congrFun hkw 1).resolve_left hw1
      refine exists_mem_katzLangSubgroup_of_mul_diag (by simp)
        (M := mat2 (E 0 0) (E 0 1) r0 r1) ?_
      rw [hsub_ex ⟨g, hg⟩]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, E, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, hr0, hr1] <;> ring

private lemma exists_katzLangSubgroup_step {π : R} (hπ : π ≠ 0) [(Ideal.span {π}).IsMaximal]
    {G : Subgroup (GL (Fin 2) R)} {a b : ℕ} (hG : G ≤ katzLangSubgroup π a b)
    (hdvd : ∀ g ∈ G, π ^ (a + b + 1) ∣ (1 - g.1).det) :
    ∃ a' b' : ℕ, a' + b' = a + b + 1 ∧ ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det ∣ π ∧ A.det ≠ 0 ∧ ∀ g ∈ G, ∃ h ∈ katzLangSubgroup π a' b', g.1 * A = A * h.1 := by
  by_cases hba : b ≤ a
  · rcases eq_or_ne b 0 with rfl | hb0
    · rcases eq_or_ne a 0 with rfl | ha0
      · exact exists_katzLangSubgroup_step_zero_zero hπ (fun g hg ↦ by simpa using hdvd g hg)
      · exact exists_katzLangSubgroup_step_zero hπ (Nat.pos_of_ne_zero ha0) hG hdvd
    · exact exists_katzLangSubgroup_step_pos_le hπ (Nat.pos_of_ne_zero hb0) hba hG hdvd
  · let J : GL (Fin 2) R := swapGL
    let conjJ := (MulAut.conj J⁻¹).toMonoidHom; let G' := G.map conjJ
    have hG' : G' ≤ katzLangSubgroup π b a := by
      rintro _ ⟨g, hg, rfl⟩
      rw [show conjJ g = J⁻¹ * g * J by simp [conjJ, mul_assoc], mem_katzLangSubgroup_iff,
        swapGL_conj]; exact ⟨(hG hg).2.2.2, (hG hg).2.2.1, (hG hg).2.1, (hG hg).1⟩
    have hdvd' : ∀ g' ∈ G', π ^ (b + a + 1) ∣ (1 - g'.1).det := by
      rintro _ ⟨g, hg, rfl⟩
      rw [show conjJ g = J⁻¹ * g * J by simp [conjJ, mul_assoc], det_one_sub_conj, add_comm b a]
      exact hdvd g hg
    obtain ⟨a', b', hab', B, hBdet, hBne, hB⟩ : ∃ a' b' : ℕ, a' + b' = b + a + 1 ∧
        ∃ B : Matrix (Fin 2) (Fin 2) R, B.det ∣ π ∧ B.det ≠ 0 ∧
          ∀ g' ∈ G', ∃ h ∈ katzLangSubgroup π a' b', g'.1 * B = B * h.1 := by
      rcases eq_or_ne a 0 with rfl | ha0
      · exact exists_katzLangSubgroup_step_zero hπ (by omega) hG' (by simpa using hdvd')
      · exact exists_katzLangSubgroup_step_pos_le hπ (Nat.pos_of_ne_zero ha0) (by omega) hG' hdvd'
    refine ⟨a', b', by omega, J.1 * B,
      by rw [Matrix.det_mul]; exact (isUnit_det_gl J).mul_left_dvd.mpr hBdet,
      by rw [Matrix.det_mul]; exact mul_ne_zero (isUnit_det_gl J).ne_zero hBne, fun g hg ↦ ?_⟩
    obtain ⟨h, hh, hmul⟩ := hB (conjJ g) ⟨g, hg, rfl⟩
    exact ⟨h, hh, mul_conj_eq J g (by simpa [conjJ, mul_assoc] using hmul)⟩

/-- **Katz--Lang congruence theorem (integral domain form)**: over any integral domain `R` with
nonzero `π : R` generating a maximal ideal, any subgroup `G ≤ GL (Fin 2) R` satisfying
`π ^ n ∣ det (1 - g)` for all `g ∈ G` conjugates via a matrix `A : Matrix (Fin 2) (Fin 2) R` with
`A.det ∣ π ^ n` and `A.det ≠ 0` into `katzLangSubgroup π a b` for some `a + b = n`. -/
theorem exists_katzLangSubgroup_of_dvd_det_one_sub {π : R} (hπ : π ≠ 0)
    [(Ideal.span {π}).IsMaximal] {G : Subgroup (GL (Fin 2) R)} {n : ℕ}
    (hdvd : ∀ g ∈ G, π ^ n ∣ (1 - g.1).det) :
    ∃ a b : ℕ, a + b = n ∧ ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det ∣ π ^ n ∧ A.det ≠ 0 ∧ ∀ g ∈ G, ∃ h ∈ katzLangSubgroup π a b, g.1 * A = A * h.1 := by
  classical
  suffices h : ∀ k ≤ n, ∃ a b : ℕ, a + b = k ∧ ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det ∣ π ^ k ∧ A.det ≠ 0 ∧ ∀ g ∈ G, ∃ h ∈ katzLangSubgroup π a b, g.1 * A = A * h.1 from
    h n le_rfl
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨0, 0, rfl, 1, by simp, by simp, fun g _ ↦ ⟨g, by simp, by simp⟩⟩
  | succ k ih =>
    intro hkn; obtain ⟨a, b, hab, A, hAdet, hAne, hA⟩ := ih (Nat.le_of_succ_le hkn)
    let f : G → GL (Fin 2) R := fun g ↦ Classical.choose (hA g.1 g.2)
    have hf_mem (g : G) : f g ∈ katzLangSubgroup π a b := (Classical.choose_spec (hA g.1 g.2)).1
    have hf_mul (g : G) : g.1.1 * A = A * (f g).1 := (Classical.choose_spec (hA g.1 g.2)).2
    let φ : G →* GL (Fin 2) R :=
      { toFun := f
        map_one' := Units.ext <| mul_left_cancel_of_det_ne_zero hAne <| by
          simpa using (hf_mul 1).symm
        map_mul' := fun g₁ g₂ ↦ Units.ext <| mul_left_cancel_of_det_ne_zero hAne <| by
          calc A * (f (g₁ * g₂)).1 = (g₁ * g₂).1.1 * A := (hf_mul (g₁ * g₂)).symm
            _ = g₁.1.1 * (A * (f g₂).1) := by rw [← hf_mul g₂]; simp [Matrix.mul_assoc]
            _ = A * ((f g₁).1 * (f g₂).1) := by
                rw [← Matrix.mul_assoc, hf_mul g₁, Matrix.mul_assoc] }
    have hGkdvd : ∀ g' ∈ φ.range, π ^ (a + b + 1) ∣ (1 - g'.1).det := by
      rintro _ ⟨g, rfl⟩; change π ^ (a + b + 1) ∣ (1 - (f g).1).det
      rw [← det_one_sub_eq_of_mul_eq hAne (hf_mul g), hab]
      exact dvd_trans (pow_dvd_pow π hkn) (hdvd g.1 g.2)
    obtain ⟨a', b', hab', B, hBdet, hBne, hB⟩ :=
      exists_katzLangSubgroup_step hπ (by rintro _ ⟨g, rfl⟩; exact hf_mem g) hGkdvd
    refine ⟨a', b', by omega, A * B,
      by rw [Matrix.det_mul, pow_succ]; exact mul_dvd_mul hAdet hBdet,
      by rw [Matrix.det_mul]; exact mul_ne_zero hAne hBne, fun g hg ↦ ?_⟩
    obtain ⟨h, hh, hmulB⟩ := hB (φ ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
    change (f ⟨g, hg⟩).1 * B = B * h.1 at hmulB
    exact ⟨h, hh, by rw [← Matrix.mul_assoc, hf_mul ⟨g, hg⟩, Matrix.mul_assoc, hmulB,
      Matrix.mul_assoc]⟩

end IntegralDomain
end Matrix

/-! ### Part 4: Nonarchimedean Local-Field Vector-Space Forms -/

namespace TauCeti.ContinuousRep

open ValuativeRel

section LocalFieldKatzLang

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {V : Type*} [AddCommGroup V] [Module L V] [Module 𝒪[L] V] [IsScalarTower 𝒪[L] L V]
  [TopologicalSpace V] [IsModuleTopology L V] [FiniteDimensional L V]

/-- **Katz--Lang congruence theorem (local-field basis form)**: for a jointly continuous
2-dimensional representation `ρ` of a compact group `Γ` over a nonarchimedean local field `L` with
uniformizer `π : 𝒪[L]`, if `det (1 - ρ γ) ∈ π ^ n 𝒪[L]` for every `γ ∈ Γ`, then there exist
`a + b = n` and an `L`-basis `e` of `V` in which every `ρ γ` lies in
`Matrix.katzLangSubgroup π a b`. -/
theorem exists_basis_katzLangSubgroup_of_dvd_det_one_sub
    {π : 𝒪[L]} (hπ : Irreducible π) (hdim : Module.finrank L V = 2)
    (ρ : TauCeti.ContinuousRep Γ L V) {n : ℕ}
    (hdvd : ∀ γ : Γ, ∃ r : 𝒪[L], (1 - ρ γ).det = algebraMap 𝒪[L] L (π ^ n * r)) :
    ∃ a b : ℕ, a + b = n ∧ ∃ e : Module.Basis (Fin 2) L V,
      ∀ γ : Γ, ∃ h ∈ Matrix.katzLangSubgroup π a b,
        LinearMap.toMatrix e e (ρ γ) = h.1.map (algebraMap 𝒪[L] L) := by
  classical
  obtain ⟨Λ₀⟩ := TauCeti.GaloisLattice.IntegralModel.nonempty ρ
  have : Module.Free 𝒪[L] Λ₀.lattice := Submodule.IsLattice.free L Λ₀.lattice
  have hfin : Module.finrank 𝒪[L] Λ₀.lattice = 2 := by
    rw [Submodule.finrank_eq_finrank L Λ₀.lattice (Submodule.IsFullLattice.span_eq_top (A :=
      L)), hdim]
  let b₀ := Module.finBasisOfFinrankEq 𝒪[L] Λ₀.lattice hfin; let e₀ := b₀.extendOfIsFullLattice L
  have hmul (γ₁ γ₂ : Γ) : LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep (γ₁ * γ₂)) =
      LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep γ₁) *
        LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep γ₂) := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b₀ b₀ b₀]
  have hone : LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep 1) = 1 := by
    rw [map_one, Module.End.one_eq_id, LinearMap.toMatrix_id]
  let toGL : Γ →* GL (Fin 2) 𝒪[L] :=
    { toFun := fun γ ↦ ⟨LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep γ),
        LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep γ⁻¹),
        by rw [← hmul, mul_inv_cancel, hone], by rw [← hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone, map_mul' := fun γ₁ γ₂ ↦ Units.ext (hmul γ₁ γ₂) }
  have hmat_e₀ (γ : Γ) : LinearMap.toMatrix e₀ e₀ (ρ γ) = (toGL γ).1.map (algebraMap 𝒪[L] L) := by
    ext i j; have hej : ρ γ (e₀ j) = ∑ k, algebraMap 𝒪[L] L ((toGL γ).1 k j) • e₀ k := by
      rw [Module.Basis.extendOfIsFullLattice_apply,
        ← TauCeti.GaloisLattice.IntegralModel.coe_toContinuousRep_apply,
        ← b₀.sum_repr (Λ₀.toContinuousRep γ (b₀ j)), Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, algebraMap_smul, Module.Basis.extendOfIsFullLattice_apply]
      change (b₀.repr (Λ₀.toContinuousRep γ (b₀ j))) k • (b₀ k : V) =
        LinearMap.toMatrix b₀ b₀ (Λ₀.toContinuousRep γ) k j • (b₀ k : V)
      rw [LinearMap.toMatrix_apply]
    rw [LinearMap.toMatrix_apply, hej, Fin.sum_univ_two, map_add, map_smul, map_smul]
    fin_cases i <;> simp [Algebra.smul_def]
  have : (Ideal.span {π}).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]; exact IsLocalRing.maximalIdeal.isMaximal 𝒪[L]
  have hdvdG : ∀ g ∈ toGL.range, π ^ n ∣ (1 - g.1).det := by
    rintro _ ⟨γ, rfl⟩; obtain ⟨r, hr⟩ := hdvd γ
    refine ⟨r, Subtype.val_injective (Eq.trans ?_ hr)⟩
    rw [← LinearMap.det_toMatrix e₀, show LinearMap.toMatrix e₀ e₀ (1 - ρ γ) =
      (1 - (toGL γ).1).map (algebraMap 𝒪[L] L) by
        rw [map_sub, LinearMap.toMatrix_one, hmat_e₀ γ]; ext i j; fin_cases i <;> fin_cases j <;>
          simp]
    exact RingHom.map_det (algebraMap 𝒪[L] L) (1 - (toGL γ).1)
  obtain ⟨a, b, hab, A, _, hAne, hA⟩ :=
    Matrix.exists_katzLangSubgroup_of_dvd_det_one_sub hπ.ne_zero hdvdG
  let AL := A.map (algebraMap 𝒪[L] L)
  have hALdet : AL.det ≠ 0 := fun h0 ↦ hAne <| Subtype.val_injective <| by
    exact (RingHom.map_det (algebraMap 𝒪[L] L) A).trans h0
  let ALu := Matrix.GeneralLinearGroup.mkOfDetNeZero AL hALdet
  let T : V ≃ₗ[L] V := LinearEquiv.ofLinearMap (Matrix.toLin e₀ e₀ ALu.1)
    (Matrix.toLin e₀ e₀ ALu⁻¹.1) (by rw [← Matrix.toLin_mul, Units.mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Units.inv_mul, Matrix.toLin_one])
  refine ⟨a, b, hab, e₀.map T, fun γ ↦ ?_⟩
  obtain ⟨h, hh, hmulA⟩ := hA (toGL γ) ⟨γ, rfl⟩; refine ⟨h, hh, ?_⟩
  have hmulL : (toGL γ).1.map (algebraMap 𝒪[L] L) * ALu.1 =
      ALu.1 * h.1.map (algebraMap 𝒪[L] L) := by
    simpa [ALu, AL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.map_mul] using
      congrArg (Matrix.map · (algebraMap 𝒪[L] L)) hmulA
  rw [show LinearMap.toMatrix (e₀.map T) (e₀.map T) (ρ γ) =
      LinearMap.toMatrix e₀ e₀ (T.symm.toLinearMap ∘ₗ ρ γ ∘ₗ T.toLinearMap) by
        ext i j; simp [LinearMap.toMatrix_apply],
    LinearMap.toMatrix_comp e₀ e₀ e₀, LinearMap.toMatrix_comp e₀ e₀ e₀,
    show LinearMap.toMatrix e₀ e₀ T.toLinearMap = ALu.1 from LinearMap.toMatrix_toLin e₀ e₀ ALu.1,
    show LinearMap.toMatrix e₀ e₀ T.symm.toLinearMap = ALu⁻¹.1 from
      LinearMap.toMatrix_toLin e₀ e₀ ALu⁻¹.1, hmat_e₀ γ, hmulL, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- **Katz--Lang congruence theorem (local-field stable-lattice quotient form)**: under the
hypotheses of `exists_basis_katzLangSubgroup_of_dvd_det_one_sub`, there exist `Γ`-stable integral
models `Λ' ≤ Λ` of `ρ` over `𝒪[L]` such that `Γ` acts trivially on `Λ / Λ'` and
`Nat.card (Λ / Λ') = (Nat.card 𝓀[L]) ^ n`. -/
theorem exists_stable_lattice_quotient_trivial_action
    {π : 𝒪[L]} (hπ : Irreducible π) (hdim : Module.finrank L V = 2)
    (ρ : TauCeti.ContinuousRep Γ L V) {n : ℕ}
    (hdvd : ∀ γ : Γ, ∃ r : 𝒪[L], (1 - ρ γ).det = algebraMap 𝒪[L] L (π ^ n * r)) :
    ∃ Λ Λ' : TauCeti.GaloisLattice.IntegralModel 𝒪[L] ρ,
      Λ' ≤ Λ ∧
      (∀ γ : Γ, ∀ x : Λ.lattice,
        Submodule.Quotient.mk (p := Λ'.lattice.comap Λ.lattice.subtype) (Λ.toContinuousRep γ x) =
        Submodule.Quotient.mk (p := Λ'.lattice.comap Λ.lattice.subtype) x) ∧
      Nat.card (Λ.lattice ⧸ Λ'.lattice.comap Λ.lattice.subtype) = (Nat.card 𝓀[L]) ^ n := by
  obtain ⟨a, b, hab, e, he⟩ := exists_basis_katzLangSubgroup_of_dvd_det_one_sub hπ hdim ρ hdvd
  let coord : (Fin 2 → 𝒪[L]) →ₗ[𝒪[L]] V := Fintype.linearCombination 𝒪[L] e
  let ψ : (Fin 2 → 𝒪[L]) ≃ₗ[𝒪[L]] Submodule.span 𝒪[L] (Set.range e) :=
    (LinearEquiv.ofInjective coord fun v w hvw ↦ funext fun i ↦ Subtype.val_injective <| congrFun
      (e.linearIndependent.fintypeLinearCombination_injective
        (by simpa [coord, Fintype.linearCombination_apply, algebraMap_smul] using hvw :
          Fintype.linearCombination L e (fun i ↦ algebraMap 𝒪[L] L (v i)) =
            Fintype.linearCombination L e (fun i ↦ algebraMap 𝒪[L] L (w i)))) i).trans
      (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination 𝒪[L] e))
  have hψ (v : Fin 2 → 𝒪[L]) : (ψ v : V) = ∑ i, v i • e i :=
    Fintype.linearCombination_apply 𝒪[L] e v
  have hact {γ : Γ} {h : GL (Fin 2) 𝒪[L]}
      (hm : LinearMap.toMatrix e e (ρ γ) = h.1.map (algebraMap 𝒪[L] L)) (v : Fin 2 → 𝒪[L]) :
      ρ γ (ψ v : V) = (ψ (h.1 *ᵥ v) : V) := by
    rw [hψ, hψ, map_sum]
    have hej (j : Fin 2) : ρ γ (e j) = ∑ i, h.1 i j • e i := by
      rw [(e.sum_repr (ρ γ (e j))).symm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show e.repr (ρ γ (e j)) i = algebraMap 𝒪[L] L (h.1 i j) by
        simpa [LinearMap.toMatrix_apply, Matrix.map_apply] using congrFun (congrFun hm i) j,
        algebraMap_smul]
    calc ∑ j, ρ γ (v j • e j) = ∑ j, v j • (∑ i, h.1 i j • e i) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [(ρ γ).map_smul_of_tower, hej j]
      _ = ∑ i, ∑ j, (h.1 i j * v j) • e i := by rw [Finset.sum_comm]; simp [smul_smul, mul_comm]
      _ = ∑ i, (h.1 *ᵥ v) i • e i := Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul ..).symm
  let Λ : TauCeti.GaloisLattice.IntegralModel 𝒪[L] ρ :=
    { lattice := Submodule.span 𝒪[L] (Set.range e)
      isFullLattice := Submodule.isFullLattice_span (Set.finite_range e) e.span_eq
      stable := fun γ x hx ↦ by
        obtain ⟨h, _, hm⟩ := he γ; let v := ψ.symm ⟨x, hx⟩
        rw [← show (ψ v : V) = x from congrArg Subtype.val (ψ.apply_symm_apply ⟨x, hx⟩),
          hact hm v]; exact (ψ (h.1 *ᵥ v)).2 }
  let Λ'sub := (Matrix.katzLangSublattice π a b).map (Λ.lattice.subtype.comp ψ.toLinearMap)
  have hΛ'le : Λ'sub ≤ Λ.lattice := by rintro _ ⟨v, _, rfl⟩; exact (ψ v).2
  have hΛ'lat : Λ'sub.IsFullLattice L := by
    have hne (k : ℕ) : algebraMap 𝒪[L] L (π ^ k) ≠ 0 :=
      fun h0 ↦ pow_ne_zero k hπ.ne_zero (Subtype.val_injective (by simpa using h0))
    let u : Fin 2 → Lˣ := ![Units.mk0 _ (hne a), Units.mk0 _ (hne b)]
    let e' := e.unitsSMul u
    suffices Λ'sub = Submodule.span 𝒪[L] (Set.range e') by
      rw [this]; exact Submodule.isFullLattice_span (Set.finite_range e') e'.span_eq
    apply le_antisymm
    · rintro _ ⟨v, ⟨⟨r, hr⟩, ⟨s, hs⟩⟩, rfl⟩
      rw [show (Λ.lattice.subtype.comp ψ.toLinearMap) v = r • e' 0 + s • e' 1 by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
          hψ, Fin.sum_univ_two, hr, hs, e', Module.Basis.unitsSMul_apply, u, Units.smul_def,
          Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0, algebraMap_smul, smul_smul,
          mul_comm]]
      exact add_mem (Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ s (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i (π ^ ![a, b] i), by fin_cases i <;> simp, ?_⟩
      change (ψ (Pi.single i (π ^ ![a, b] i)) : V) = e' i
      rw [hψ, Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne hj, ← algebraMap_smul L (0 : 𝒪[L]), (algebraMap 𝒪[L] L).map_zero,
          zero_smul]) (by simp)]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.single_eq_same, e', u,
        Module.Basis.unitsSMul_apply, Units.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_mk0, algebraMap_smul]
  have hcomap : Λ'sub.comap Λ.lattice.subtype =
      (Matrix.katzLangSublattice π a b).map ψ.toLinearMap := by
    ext x; simp only [Submodule.mem_comap, Submodule.subtype_apply, Λ'sub, Submodule.mem_map,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Subtype.ext_iff]
  have htriv (γ : Γ) (x : Λ.lattice) :
      Λ.toContinuousRep γ x - x ∈ Λ'sub.comap Λ.lattice.subtype := by
    obtain ⟨h, hh, hm⟩ := he γ; let v := ψ.symm x; have hv : ψ v = x := ψ.apply_symm_apply x
    rw [hcomap, show Λ.toContinuousRep γ x = ψ (h.1 *ᵥ v) from Subtype.ext <| by
        rw [TauCeti.GaloisLattice.IntegralModel.coe_toContinuousRep_apply, ← hv]; exact hact hm v,
      ← hv, ← map_sub]
    exact Submodule.mem_map_of_mem (Matrix.sub_one_mulVec_mem_katzLangSublattice hh v)
  let Λ' : TauCeti.GaloisLattice.IntegralModel 𝒪[L] ρ :=
    { lattice := Λ'sub, isFullLattice := hΛ'lat
      stable := fun γ x hx ↦ by
        rw [show ρ γ x = (ρ γ x - x) + x by abel]
        have hmem := htriv γ ⟨x, hΛ'le hx⟩
        rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          TauCeti.GaloisLattice.IntegralModel.coe_toContinuousRep_apply] at hmem
        exact add_mem hmem hx }
  refine ⟨Λ, Λ', hΛ'le, fun γ x ↦ (Submodule.Quotient.eq _).mpr (htriv γ x), ?_⟩
  rw [← Nat.card_congr (Submodule.Quotient.equiv (Matrix.katzLangSublattice π a b)
      (Λ'.lattice.comap Λ.lattice.subtype) ψ hcomap.symm).toEquiv,
    Matrix.natCard_katzLangLatticeQuotient_eq_pow_add hπ a b, hab,
    show Ideal.span {π} = IsLocalRing.maximalIdeal 𝒪[L] from hπ.maximalIdeal_eq.symm]; rfl

end LocalFieldKatzLang
end TauCeti.ContinuousRep

/-! ### Part 5: Non-Vacuity and Sharpness Witnesses on `ℤ_[3]` -/

namespace Matrix

/-- Positive witness: `katzLangSubgroup (3 : ℤ_[3]) 1 1` contains a nontrivial matrix. -/
theorem exists_nontrivial_mem_katzLangSubgroup_padicInt_three :
    ∃ g : GL (Fin 2) ℤ_[3], g ≠ 1 ∧ g ∈ katzLangSubgroup (3 : ℤ_[3]) 1 1 :=
  ⟨shearUpper 3, fun h1 ↦ (PadicInt.irreducible_p (p := 3)).ne_zero
    (by simpa [shearUpper] using congrArg (fun u : GL (Fin 2) ℤ_[3] ↦ u.1 0 1) h1),
    by simp [shearUpper]⟩

/-- Concrete cardinality witness: `(Fin 2 → ℤ_[3]) ⧸ katzLangSublattice (3 : ℤ_[3]) 1 1` has
cardinality `9`. -/
theorem natCard_katzLangLatticeQuotient_padicInt_three :
    Nat.card ((Fin 2 → ℤ_[3]) ⧸ katzLangSublattice (3 : ℤ_[3]) 1 1) = 9 := by
  have hπ : Irreducible (3 : ℤ_[3]) := PadicInt.irreducible_p (p := 3)
  rw [natCard_katzLangLatticeQuotient_eq_pow_add hπ 1 1,
    show Ideal.span {(3 : ℤ_[3])} = IsLocalRing.maximalIdeal ℤ_[3] from hπ.maximalIdeal_eq.symm]
  change (Nat.card (IsLocalRing.ResidueField ℤ_[3])) ^ 2 = 9; rw [PadicInt.card_residueField]
  norm_num

/-- Negative sharpness witness: `-1 ∈ GL (Fin 2) ℤ_[3]` satisfies `3 ∤ det (1 - (-1)) = 4`, so no
nonsingular `A` conjugates it into `katzLangSubgroup 3 a b` for `a + b ≥ 1`. -/
theorem exists_not_dvd_det_one_sub_padicInt_three :
    ∃ g : GL (Fin 2) ℤ_[3], ¬ ((3 : ℤ_[3]) ∣ (1 - g.1).det) ∧
      ∀ a b : ℕ, 1 ≤ a + b → ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[3], A.det ≠ 0 →
        ∀ h ∈ katzLangSubgroup (3 : ℤ_[3]) a b, g.1 * A ≠ A * h.1 := by
  let g : GL (Fin 2) ℤ_[3] := -1
  have hnotdvd : ¬ ((3 : ℤ_[3]) ∣ (1 - g.1).det) := fun hdvd ↦ by
    rw [show (1 - g.1).det = (4 : ℤ_[3]) by simp [g, Matrix.det_fin_two]; norm_num] at hdvd
    exact (PadicInt.irreducible_p (p := 3)).not_isUnit (isUnit_of_dvd_one
      (by rw [show (1 : ℤ_[3]) = 4 - 3 by norm_num]; exact dvd_sub hdvd (dvd_refl _)))
  refine ⟨g, hnotdvd, fun a b hab A hAne h hh hmul ↦ hnotdvd ?_⟩
  rw [det_one_sub_eq_of_mul_eq hAne hmul]
  exact dvd_trans (dvd_pow_self (3 : ℤ_[3]) (by omega))
    (pow_add_dvd_det_one_sub_of_mem_katzLangSubgroup hh)

end Matrix
