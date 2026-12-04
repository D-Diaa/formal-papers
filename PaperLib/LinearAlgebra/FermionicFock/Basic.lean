module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Finite-Mode Fermionic Fock Space on the Exterior Algebra

This module formalizes finite-mode fermionic Fock space canonically as `ExteriorAlgebra R (I → R)`
(algebraically over any `[CommRing R]`) and `ExteriorAlgebra ℂ (I → ℂ)` (as a complex Hilbert space
in `scoped[FermionicFock]`).

## Main declarations

- **Fock vacuum, creation, annihilation, transfer, and number operators**:
  `ExteriorAlgebra.fockVacuum`, `ExteriorAlgebra.createOp`, `ExteriorAlgebra.annihOp`,
  `ExteriorAlgebra.transferOp`, `ExteriorAlgebra.numberOp`, `ExteriorAlgebra.totalNumberOp`.
- **Canonical anticommutation relations (CAR) and quadratic commutators**:
  `ExteriorAlgebra.createOp_mul_createOp_add`, `ExteriorAlgebra.createOp_sq`,
  `ExteriorAlgebra.annihOp_mul_annihOp_add`, `ExteriorAlgebra.annihOp_sq`,
  `ExteriorAlgebra.createOp_mul_annihOp_add`, `ExteriorAlgebra.annihOp_mul_createOp_add`,
  `ExteriorAlgebra.annihOp_fockVacuum`, `ExteriorAlgebra.numberOp_basis`,
  `ExteriorAlgebra.totalNumberOp_basis`, `ExteriorAlgebra.createOp_basis_of_mem`,
  `ExteriorAlgebra.annihOp_basis_of_notMem`, `ExteriorAlgebra.createOp_basis_of_notMem`,
  `ExteriorAlgebra.annihOp_basis_of_mem`, `ExteriorAlgebra.commutator_transferOp`,
  `ExteriorAlgebra.commutator_numberOp_transferOp`, `ExteriorAlgebra.commute_numberOp`,
  `ExteriorAlgebra.numberOp_mul_self`, `ExteriorAlgebra.commute_totalNumberOp_transferOp`,
  `ExteriorAlgebra.commutator_apply_eq_zero_of_eigenvector`.
- **Complex Hilbert space structure and adjointness (`scoped[FermionicFock]`)**:
  `ExteriorAlgebra.fockInnerCore`, `ExteriorAlgebra.fockOrthonormalBasis`,
  `ExteriorAlgebra.finiteDimensional_exteriorAlgebra_pi`,
  `ExteriorAlgebra.finrank_exteriorAlgebra_pi`, `ExteriorAlgebra.inner_createOp_left`,
  `ExteriorAlgebra.inner_annihOp_left`, `ExteriorAlgebra.adjoint_createOp`,
  `ExteriorAlgebra.adjoint_annihOp`, `ExteriorAlgebra.adjoint_transferOp`,
  `ExteriorAlgebra.isSymmetric_numberOp`, `ExteriorAlgebra.isSelfAdjoint_numberOp`,
  `ExteriorAlgebra.isSymmetric_totalNumberOp`, `ExteriorAlgebra.isSelfAdjoint_totalNumberOp`,
  `ExteriorAlgebra.inner_adjoint_mul_self_eq_norm_sq`,
  `ExteriorAlgebra.inner_eq_zero_of_eigenvector_ne`.
- **Second quantization of linear and unitary mode transformations**:
  `ExteriorAlgebra.secondQuantAlgHom`, `ExteriorAlgebra.secondQuantAlgHom_createOp`,
  `ExteriorAlgebra.secondQuantGLRep`, `ExteriorAlgebra.secondQuantGLRep_mul_createOp_mul_inv`,
  `ExteriorAlgebra.secondQuantGLRep_mul_annihOp_mul_inv`,
  `ExteriorAlgebra.secondQuantUnitaryRep`, `ExteriorAlgebra.blockGL`,
  `ExteriorAlgebra.blockUnitary`, `ExteriorAlgebra.commute_secondQuantGLRep_blockGL_sum_transferOp`,
  `ExteriorAlgebra.commute_secondQuantUnitaryRep_blockGL_sum_transferOp`.
- **Concrete non-vacuity witness on `Fin 2`**: `ExteriorAlgebra.fockWitnessFinTwo`.
-/

@[expose] public section

open CliffordAlgebra Module

namespace ExteriorAlgebra

/-! ### 1. Creation, Annihilation, Transfer, and Number Operators -/

section AlgebraicOperators

variable (R I : Type*) [CommRing R]

/-- The Fock vacuum vector `1` in `ExteriorAlgebra R (I → R)`. -/
def fockVacuum : ExteriorAlgebra R (I → R) := 1

/-- Definitional unfolding of `ExteriorAlgebra.fockVacuum`. -/
theorem fockVacuum_def : fockVacuum R I = (1 : ExteriorAlgebra R (I → R)) := rfl

variable {I}

/-- Fermionic annihilation operator `f_i` on `ExteriorAlgebra R (I → R)` given by left Clifford
contraction with the `i`-th coordinate projection `LinearMap.proj i`. -/
noncomputable def annihOp (i : I) : Module.End R (ExteriorAlgebra R (I → R)) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (I → R))) (LinearMap.proj i)

/-- Definitional unfolding of `ExteriorAlgebra.annihOp`. -/
theorem annihOp_def (i : I) :
    annihOp R i =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (I → R))) (LinearMap.proj i) :=
  rfl

/-- Evaluation of `ExteriorAlgebra.annihOp`. -/
@[simp, grind =]
theorem annihOp_apply (i : I) (x : ExteriorAlgebra R (I → R)) :
    annihOp R i x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (I → R))) (LinearMap.proj i) x :=
  rfl

/-- Canonical anticommutation relation `f_i f_j + f_j f_i = 0` for annihilation operators. -/
theorem annihOp_mul_annihOp_add (i j : I) :
    annihOp R i * annihOp R j + annihOp R j * annihOp R i = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, annihOp_apply, annihOp_apply,
    annihOp_apply, annihOp_apply, LinearMap.zero_apply,
    CliffordAlgebra.contractLeft_comm, neg_add_cancel]

/-- Pauli exclusion for annihilation operators: `(f_i)^2 = 0`. -/
@[simp, grind =]
theorem annihOp_sq (i : I) : annihOp R i * annihOp R i = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [mul_apply_eq_comp, annihOp_apply, annihOp_apply, LinearMap.zero_apply]
  exact CliffordAlgebra.contractLeft_contractLeft _ x

/-- Annihilation operators kill the Fock vacuum `1`. -/
@[grind =]
theorem annihOp_fockVacuum (i : I) : annihOp R i (fockVacuum R I) = 0 := by
  rw [annihOp_apply, fockVacuum_def, CliffordAlgebra.contractLeft_one]

section DecidableMode

variable [DecidableEq I]

/-- Fermionic creation operator `f†_i` on `ExteriorAlgebra R (I → R)` given by left exterior
multiplication with the `i`-th standard basis vector `Pi.single i 1`. -/
noncomputable def createOp (i : I) : Module.End R (ExteriorAlgebra R (I → R)) :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single i (1 : R)))

/-- Definitional unfolding of `ExteriorAlgebra.createOp`. -/
theorem createOp_def (i : I) :
    createOp R i = LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single i (1 : R))) := rfl

/-- Evaluation of `ExteriorAlgebra.createOp`. -/
@[simp, grind =]
theorem createOp_apply (i : I) (x : ExteriorAlgebra R (I → R)) :
    createOp R i x = ExteriorAlgebra.ι R (Pi.single i (1 : R)) * x := rfl

/-- Canonical anticommutation relation `f†_i f†_j + f†_j f†_i = 0` for creation operators. -/
theorem createOp_mul_createOp_add (i j : I) :
    createOp R i * createOp R j + createOp R j * createOp R i = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, createOp_apply, createOp_apply,
    createOp_apply, createOp_apply, LinearMap.zero_apply, ← mul_assoc, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Pauli exclusion for creation operators: `(f†_i)^2 = 0`. -/
@[simp, grind =]
theorem createOp_sq (i : I) : createOp R i * createOp R i = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [mul_apply_eq_comp, createOp_apply, createOp_apply, LinearMap.zero_apply, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul]

/-- Canonical anticommutation relation `f†_i f_j + f_j f†_i = δ_{i,j} 1`. -/
theorem createOp_mul_annihOp_add (i j : I) :
    createOp R i * annihOp R j + annihOp R j * createOp R i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, createOp_apply, annihOp_apply,
    annihOp_apply, createOp_apply, CliffordAlgebra.contractLeft_ι_mul, LinearMap.proj_apply,
    add_sub_cancel]
  split_ifs with h
  · subst h
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

/-- Canonical anticommutation relation `f_i f†_j + f†_j f_i = δ_{i,j} 1`. -/
theorem annihOp_mul_createOp_add (i j : I) :
    annihOp R i * createOp R j + createOp R j * annihOp R i = if i = j then 1 else 0 := by
  rw [add_comm, createOp_mul_annihOp_add]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Quadratic mode transfer operator `f†_i f_j`. -/
noncomputable def transferOp (i j : I) : Module.End R (ExteriorAlgebra R (I → R)) :=
  createOp R i * annihOp R j

/-- Definitional unfolding of `ExteriorAlgebra.transferOp`. -/
theorem transferOp_def (i j : I) : transferOp R i j = createOp R i * annihOp R j := rfl

/-- Evaluation of `ExteriorAlgebra.transferOp`. -/
@[simp, grind =]
theorem transferOp_apply (i j : I) (x : ExteriorAlgebra R (I → R)) :
    transferOp R i j x = createOp R i (annihOp R j x) := rfl

/-- Mode occupation number operator `n_i = f†_i f_i`. -/
noncomputable def numberOp (i : I) : Module.End R (ExteriorAlgebra R (I → R)) :=
  transferOp R i i

/-- Definitional unfolding of `ExteriorAlgebra.numberOp`. -/
theorem numberOp_def (i : I) : numberOp R i = transferOp R i i := rfl

/-- Evaluation of `ExteriorAlgebra.numberOp`. -/
@[simp, grind =]
theorem numberOp_apply (i : I) (x : ExteriorAlgebra R (I → R)) :
    numberOp R i x = createOp R i (annihOp R i x) := rfl

/-- Total fermionic number operator `N = ∑ i, n_i`. -/
noncomputable def totalNumberOp [Fintype I] : Module.End R (ExteriorAlgebra R (I → R)) :=
  ∑ i : I, numberOp R i

/-- Definitional unfolding of `ExteriorAlgebra.totalNumberOp`. -/
theorem totalNumberOp_def [Fintype I] :
    totalNumberOp R (I := I) = ∑ i : I, numberOp R i := rfl

/-- Evaluation of `ExteriorAlgebra.totalNumberOp`. -/
@[simp, grind =]
theorem totalNumberOp_apply [Fintype I] (x : ExteriorAlgebra R (I → R)) :
    totalNumberOp R x = ∑ i : I, numberOp R i x := by
  rw [totalNumberOp_def, LinearMap.sum_apply]

end DecidableMode

end AlgebraicOperators

section BasisAction

variable {R I : Type*} [CommRing R] [LinearOrder I]

private lemma basisFun_coord_eq_proj [Finite I] (i : I) :
    (Pi.basisFun R I).coord i = LinearMap.proj i := by
  ext x
  simp

private lemma units_neg_one_pow_zsmul {M : Type*} [AddCommGroup M] [Module R M]
    (n : ℕ) (x : M) :
    (((-1 : ℤˣ) ^ n : ℤˣ) • x) = (-1 : R) ^ n • x := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  simp

/-- Action of `numberOp R i` on an exterior basis vector `(Pi.basisFun R I).ExteriorAlgebra S`. -/
theorem numberOp_basis [Finite I] (i : I) (S : Finset I) :
    numberOp R i ((Pi.basisFun R I).ExteriorAlgebra S) =
      if i ∈ S then (Pi.basisFun R I).ExteriorAlgebra S else 0 := by
  rw [numberOp_def, transferOp_apply, createOp_apply, annihOp_apply, ← basisFun_coord_eq_proj,
    ← Pi.basisFun_apply R I i]
  exact TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis (Pi.basisFun R I) i S

/-- Action of `totalNumberOp R` on an exterior basis vector scales by `S.card`. -/
theorem totalNumberOp_basis [Fintype I] (S : Finset I) :
    totalNumberOp R ((Pi.basisFun R I).ExteriorAlgebra S) =
      (S.card : R) • (Pi.basisFun R I).ExteriorAlgebra S := by
  rw [totalNumberOp_apply]
  simp_rw [numberOp_basis, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_smul_eq_nsmul]

/-- Creation at an already-occupied mode `i ∈ S` annihilates the basis vector. -/
theorem createOp_basis_of_mem [Finite I] {i : I} {S : Finset I} (hi : i ∈ S) :
    createOp R i ((Pi.basisFun R I).ExteriorAlgebra S) = 0 := by
  rw [createOp_apply, ← Pi.basisFun_apply R I i, TauCeti.ExteriorAlgebra.ι_mul_basis,
    ite_eq_left hi]

/-- Annihilation at an unoccupied mode `i ∉ S` annihilates the basis vector. -/
theorem annihOp_basis_of_notMem [Finite I] {i : I} {S : Finset I} (hi : i ∉ S) :
    annihOp R i ((Pi.basisFun R I).ExteriorAlgebra S) = 0 := by
  rw [annihOp_apply, ← basisFun_coord_eq_proj, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
    ite_eq_right hi]

/-- Creation at an unoccupied mode `i ∉ S` inserts `i` into `S` with the shuffle sign
`(-1) ^ #{j ∈ S | j < i}`. -/
theorem createOp_basis_of_notMem [Finite I] {i : I} {S : Finset I} (hi : i ∉ S) :
    createOp R i ((Pi.basisFun R I).ExteriorAlgebra S) =
      (-1 : R) ^ (S.filter (· < i)).card • (Pi.basisFun R I).ExteriorAlgebra (insert i S) := by
  rw [createOp_apply, ← Pi.basisFun_apply R I i, TauCeti.ExteriorAlgebra.ι_mul_basis,
    ite_eq_right hi, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hfilt : (insert i S).filter (· < i) = S.filter (· < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left hlt.ne, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩
  rw [hfilt, units_neg_one_pow_zsmul (R := R)]

/-- Annihilation at an occupied mode `i ∈ S` erases `i` from `S` with the shuffle sign
`(-1) ^ #{j ∈ S | j < i}`. -/
theorem annihOp_basis_of_mem [Finite I] {i : I} {S : Finset I} (hi : i ∈ S) :
    annihOp R i ((Pi.basisFun R I).ExteriorAlgebra S) =
      (-1 : R) ^ (S.filter (· < i)).card • (Pi.basisFun R I).ExteriorAlgebra (S.erase i) := by
  rw [annihOp_apply, ← basisFun_coord_eq_proj, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
    ite_eq_left hi, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    units_neg_one_pow_zsmul (R := R)]

end BasisAction

section QuadraticCommutators

variable (R : Type*) {I : Type*} [CommRing R] [DecidableEq I]

/-- Commutator of quadratic transfer operators:
`[f†_i f_j, f†_k f_l] = δ_{j,k} f†_i f_l - δ_{l,i} f†_k f_j`. -/
theorem commutator_transferOp (i j k l : I) :
    transferOp R i j * transferOp R k l - transferOp R k l * transferOp R i j =
      (if j = k then transferOp R i l else 0) - (if l = i then transferOp R k j else 0) := by
  let A := createOp R i
  let B := annihOp R j
  let C := createOp R k
  let D := annihOp R l
  have hBC : B * C = (if j = k then 1 else 0) - C * B := by
    simpa only [eq_comm] using eq_sub_of_add_eq' (createOp_mul_annihOp_add R k j)
  have hAD : A * D = (if i = l then 1 else 0) - D * A :=
    eq_sub_of_add_eq (createOp_mul_annihOp_add R i l)
  have hAC : A * C = -(C * A) := eq_neg_of_add_eq_zero_left (createOp_mul_createOp_add R i k)
  have hBD : B * D = -(D * B) := eq_neg_of_add_eq_zero_left (annihOp_mul_annihOp_add R j l)
  have hmid : A * (C * B * D) = C * (A * D) * B := by
    rw [show A * (C * B * D) = (A * C) * (B * D) by simp only [mul_assoc], hAC, hBD, neg_mul_neg]
    simp only [mul_assoc]
  have hCAD : C * (A * D) * B =
      (if i = l then C * B else 0) - C * D * (A * B) := by
    rw [hAD]
    split_ifs <;> simp [sub_mul, mul_sub, mul_assoc]
  have hBAD : A * ((if j = k then (1 : Module.End R (ExteriorAlgebra R (I → R))) else 0) * D) =
      if j = k then A * D else 0 := by
    split_ifs <;> simp
  change A * B * (C * D) - C * D * (A * B) = _
  rw [mul_assoc A B (C * D), ← mul_assoc B C D, hBC, sub_mul, mul_sub, hmid, hCAD, hBAD,
    sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right]
  have hli : (l = i) ↔ (i = l) := eq_comm
  simp only [hli, transferOp_def, A, B, C, D]

/-- Commutator between a mode number operator and a transfer operator. -/
theorem commutator_numberOp_transferOp (i j k : I) :
    numberOp R i * transferOp R j k - transferOp R j k * numberOp R i =
      (if i = j then transferOp R j k else 0) - (if i = k then transferOp R j k else 0) := by
  rw [numberOp_def, commutator_transferOp]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij hik
    simp
  · subst hij
    have hki : k ≠ i := fun h ↦ hik h.symm
    simp [hik, hki]
  · subst hik
    simp [hij]
  · simp [hij, Ne.symm hik, hik]

/-- Mode number operators pairwise commute. -/
theorem commute_numberOp (i j : I) : Commute (numberOp R i) (numberOp R j) := by
  rw [commute_iff_eq, ← sub_eq_zero, numberOp_def, numberOp_def, commutator_transferOp]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- Mode number operators are idempotent: `n_i^2 = n_i`. -/
@[simp, grind =]
theorem numberOp_mul_self (i : I) : numberOp R i * numberOp R i = numberOp R i := by
  rw [numberOp_def, transferOp_def]
  have h1 : annihOp R i * createOp R i = 1 - createOp R i * annihOp R i := by
    have hadd := annihOp_mul_createOp_add R i i
    rw [ite_eq_left rfl] at hadd
    exact eq_sub_of_add_eq hadd
  calc
    createOp R i * annihOp R i * (createOp R i * annihOp R i)
      = createOp R i * (annihOp R i * createOp R i) * annihOp R i := by simp only [mul_assoc]
    _ = createOp R i * (1 - createOp R i * annihOp R i) * annihOp R i := by rw [h1]
    _ = createOp R i * annihOp R i -
          (createOp R i * createOp R i) * (annihOp R i * annihOp R i) := by
        simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    _ = createOp R i * annihOp R i := by rw [createOp_sq, annihOp_sq, zero_mul, sub_zero]

/-- The total number operator commutes with every mode transfer operator `f†_i f_j`. -/
theorem commute_totalNumberOp_transferOp [Fintype I] (i j : I) :
    Commute (totalNumberOp R) (transferOp R i j) := by
  rw [commute_iff_eq, ← sub_eq_zero, totalNumberOp_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [commutator_numberOp_transferOp]
  rw [Finset.sum_sub_distrib]
  simp

/-- If `v` is a simultaneous eigenvector of `A` and `B`, then the commutator `A * B - B * A`
annihilates `v`. -/
theorem commutator_apply_eq_zero_of_eigenvector {M : Type*} [AddCommGroup M] [Module R M]
    (A B : Module.End R M) {v : M} {a b : R} (hA : A v = a • v) (hB : B v = b • v) :
    (A * B - B * A) v = 0 := by
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hA, hB, map_smul, smul_comm a b, sub_self]

end QuadraticCommutators

/-! ### 2. Complex Hilbert Space Structure and Adjointness -/

section HilbertSpace

open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The `InnerProductSpace.Core ℂ` structure on `ExteriorAlgebra ℂ (I → ℂ)` making the exterior
basis `(Pi.basisFun ℂ I).ExteriorAlgebra` orthonormal. -/
@[instance_reducible]
noncomputable def fockInnerCore : InnerProductSpace.Core ℂ (ExteriorAlgebra ℂ (I → ℂ)) where
  inner x y :=
    ∑ S : Finset I,
      starRingEnd ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) *
        (Pi.basisFun ℂ I).ExteriorAlgebra.repr y S
  conj_inner_symm x y := by
    simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ Complex.re
      (∑ S : Finset I,
        starRingEnd ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) *
          (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S)
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    have hconj : starRingEnd ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) *
        (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S =
          ((Complex.normSq ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hconj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  definite x hx := by
    have hre : ∑ S : Finset I,
        Complex.normSq ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) = 0 := by
      have h0 : (∑ S : Finset I,
            starRingEnd ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) *
              (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S).re = 0 := by
        simpa using congrArg Complex.re hx
      rw [Complex.re_sum] at h0
      refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans h0
      have hconj : starRingEnd ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) *
          (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S =
            ((Complex.normSq ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [hconj, Complex.ofReal_re]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦ Complex.normSq_nonneg _] at hre
    refine (Pi.basisFun ℂ I).ExteriorAlgebra.ext_elem fun S ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    exact Complex.normSq_eq_zero.mp (hre S (Finset.mem_univ S))
  add_left x y z := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      Finset.mul_sum]

/-- Scoped `NormedAddCommGroup` instance on `ExteriorAlgebra ℂ (I → ℂ)` induced by
`ExteriorAlgebra.fockInnerCore`. -/
@[instance_reducible]
noncomputable def fockNormedAddCommGroup :
    NormedAddCommGroup (ExteriorAlgebra ℂ (I → ℂ)) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (ExteriorAlgebra ℂ (I → ℂ)) _ _ _
    (fockInnerCore (I := I))

scoped[FermionicFock] attribute [instance] ExteriorAlgebra.fockNormedAddCommGroup

/-- Scoped `InnerProductSpace ℂ` instance on `ExteriorAlgebra ℂ (I → ℂ)` induced by
`ExteriorAlgebra.fockInnerCore`. -/
@[instance_reducible]
noncomputable def fockInnerProductSpace :
    let _ := fockNormedAddCommGroup (I := I)
    InnerProductSpace ℂ (ExteriorAlgebra ℂ (I → ℂ)) :=
  @InnerProductSpace.ofCore ℂ (ExteriorAlgebra ℂ (I → ℂ)) _ _ _
    (fockInnerCore (I := I)).toCore

scoped[FermionicFock] attribute [instance] ExteriorAlgebra.fockInnerProductSpace

section ScopedHilbert

open scoped FermionicFock

/-- Orthonormality of the exterior basis `(Pi.basisFun ℂ I).ExteriorAlgebra` for the scoped Fock
inner product. -/
theorem orthonormal_exteriorBasis :
    Orthonormal ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra :
      Finset I → ExteriorAlgebra ℂ (I → ℂ)) := by
  rw [orthonormal_iff_ite]
  intro S T
  change ∑ U : Finset I,
      starRingEnd ℂ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr
        ((Pi.basisFun ℂ I).ExteriorAlgebra S) U) *
      (Pi.basisFun ℂ I).ExteriorAlgebra.repr
        ((Pi.basisFun ℂ I).ExteriorAlgebra T) U = if S = T then 1 else 0
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hST : S = T
  · subst hST
    simp
  · rw [ite_eq_right hST]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    by_cases hSU : S = U
    · subst hSU
      simp [Ne.symm hST]
    · simp [hSU]

/-- The exterior basis `(Pi.basisFun ℂ I).ExteriorAlgebra` bundled as an `OrthonormalBasis` of
`ExteriorAlgebra ℂ (I → ℂ)` under `scoped[FermionicFock]`. -/
noncomputable def fockOrthonormalBasis :
    OrthonormalBasis (Finset I) ℂ (ExteriorAlgebra ℂ (I → ℂ)) :=
  (Pi.basisFun ℂ I).ExteriorAlgebra.toOrthonormalBasis orthonormal_exteriorBasis

/-- `toBasis` of `fockOrthonormalBasis` is `(Pi.basisFun ℂ I).ExteriorAlgebra`. -/
@[simp]
theorem toBasis_fockOrthonormalBasis :
    (fockOrthonormalBasis (I := I)).toBasis = (Pi.basisFun ℂ I).ExteriorAlgebra :=
  (Pi.basisFun ℂ I).ExteriorAlgebra.toBasis_toOrthonormalBasis orthonormal_exteriorBasis

/-- Coercion of `fockOrthonormalBasis` agrees with `(Pi.basisFun ℂ I).ExteriorAlgebra`. -/
@[simp]
theorem coe_fockOrthonormalBasis :
    ⇑(fockOrthonormalBasis (I := I)) = ⇑(Pi.basisFun ℂ I).ExteriorAlgebra :=
  (Pi.basisFun ℂ I).ExteriorAlgebra.coe_toOrthonormalBasis orthonormal_exteriorBasis

/-- Scoped finite-dimensionality of `ExteriorAlgebra ℂ (I → ℂ)`. -/
theorem finiteDimensional_exteriorAlgebra_pi :
    FiniteDimensional ℂ (ExteriorAlgebra ℂ (I → ℂ)) :=
  Module.Finite.of_basis (fockOrthonormalBasis (I := I)).toBasis

scoped[FermionicFock] attribute [instance] ExteriorAlgebra.finiteDimensional_exteriorAlgebra_pi

/-- Dimension formula `Module.finrank ℂ (ExteriorAlgebra ℂ (I → ℂ)) = 2 ^ Fintype.card I`. -/
theorem finrank_exteriorAlgebra_pi :
    Module.finrank ℂ (ExteriorAlgebra ℂ (I → ℂ)) = 2 ^ Fintype.card I := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ I).ExteriorAlgebra, Fintype.card_finset]

private lemma inner_exteriorBasis (S T : Finset I) :
    ⟪(Pi.basisFun ℂ I).ExteriorAlgebra S, (Pi.basisFun ℂ I).ExteriorAlgebra T⟫_ℂ =
      if S = T then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_exteriorBasis S T

/-- Creation operator `createOp ℂ i` is left-adjoint to annihilation operator `annihOp ℂ i`. -/
theorem inner_createOp_left (i : I) (x y : ExteriorAlgebra ℂ (I → ℂ)) :
    ⟪createOp ℂ i x, y⟫_ℂ = ⟪x, annihOp ℂ i y⟫_ℂ := by
  classical
  have key : (innerₛₗ ℂ : ExteriorAlgebra ℂ (I → ℂ) →ₗ⋆[ℂ] _).comp
        (createOp ℂ i) =
      ((innerₛₗ ℂ : ExteriorAlgebra ℂ (I → ℂ) →ₗ⋆[ℂ] _).compl₂ (annihOp ℂ i)) := by
    refine (Pi.basisFun ℂ I).ExteriorAlgebra.ext fun S ↦
      (Pi.basisFun ℂ I).ExteriorAlgebra.ext fun T ↦ ?_
    change ⟪createOp ℂ i ((Pi.basisFun ℂ I).ExteriorAlgebra S),
        (Pi.basisFun ℂ I).ExteriorAlgebra T⟫_ℂ =
      ⟪(Pi.basisFun ℂ I).ExteriorAlgebra S,
        annihOp ℂ i ((Pi.basisFun ℂ I).ExteriorAlgebra T)⟫_ℂ
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · simp only [createOp_basis_of_mem hiS, annihOp_basis_of_mem hiT, inner_zero_left,
        inner_smul_right, inner_exteriorBasis]
      have hne : S ≠ T.erase i := fun h ↦ Finset.notMem_erase i T (h ▸ hiS)
      simp [hne]
    · simp [createOp_basis_of_mem hiS, annihOp_basis_of_notMem hiT]
    · simp only [createOp_basis_of_notMem hiS, annihOp_basis_of_mem hiT, inner_smul_left,
        inner_smul_right, inner_exteriorBasis]
      by_cases hST : insert i S = T
      · subst hST
        simp only [Finset.erase_insert hiS, ↓reduceIte, mul_one]
        have hfilt : (insert i S).filter (· < i) = S.filter (· < i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left hlt.ne, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩
        rw [hfilt, map_pow, map_neg, map_one]
      · have hne : S ≠ T.erase i := fun h ↦ hST (by rw [h, Finset.insert_erase hiT])
        simp [hST, hne]
    · simp only [createOp_basis_of_notMem hiS, annihOp_basis_of_notMem hiT, inner_smul_left,
        inner_zero_right, inner_exteriorBasis]
      have hne : insert i S ≠ T := fun h ↦ hiT (h ▸ Finset.mem_insert_self i S)
      simp [hne]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- Annihilation operator `annihOp ℂ i` is left-adjoint to creation operator `createOp ℂ i`. -/
theorem inner_annihOp_left (i : I) (x y : ExteriorAlgebra ℂ (I → ℂ)) :
    ⟪annihOp ℂ i x, y⟫_ℂ = ⟪x, createOp ℂ i y⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_createOp_left, inner_conj_symm]

/-- `LinearMap.adjoint (createOp ℂ i) = annihOp ℂ i`. -/
@[simp, grind =]
theorem adjoint_createOp (i : I) :
    LinearMap.adjoint (createOp ℂ i) = annihOp ℂ i :=
  ((LinearMap.eq_adjoint_iff (annihOp ℂ i) (createOp ℂ i)).mpr
    (inner_annihOp_left i)).symm

/-- `LinearMap.adjoint (annihOp ℂ i) = createOp ℂ i`. -/
@[simp, grind =]
theorem adjoint_annihOp (i : I) :
    LinearMap.adjoint (annihOp ℂ i) = createOp ℂ i :=
  ((LinearMap.eq_adjoint_iff (createOp ℂ i) (annihOp ℂ i)).mpr
    (inner_createOp_left i)).symm

/-- `LinearMap.adjoint (transferOp ℂ i j) = transferOp ℂ j i`. -/
@[simp, grind =]
theorem adjoint_transferOp (i j : I) :
    LinearMap.adjoint (transferOp ℂ i j) = transferOp ℂ j i := by
  rw [transferOp_def, Module.End.mul_eq_comp, LinearMap.adjoint_comp, adjoint_annihOp,
    adjoint_createOp, ← Module.End.mul_eq_comp, ← transferOp_def]

/-- Each mode number operator `numberOp ℂ i` is symmetric. -/
theorem isSymmetric_numberOp (i : I) : (numberOp ℂ i).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', numberOp_def,
    adjoint_transferOp]

/-- Each mode number operator `numberOp ℂ i` is self-adjoint. -/
theorem isSelfAdjoint_numberOp (i : I) : IsSelfAdjoint (numberOp ℂ i) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (isSymmetric_numberOp i)

/-- The total number operator `totalNumberOp ℂ` is symmetric. -/
theorem isSymmetric_totalNumberOp : (totalNumberOp ℂ (I := I)).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', totalNumberOp_def,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ isSelfAdjoint_numberOp i

/-- The total number operator `totalNumberOp ℂ` is self-adjoint. -/
theorem isSelfAdjoint_totalNumberOp : IsSelfAdjoint (totalNumberOp ℂ (I := I)) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp isSymmetric_totalNumberOp

/-- For any endomorphism `A` of a finite-dimensional complex inner product space `E`,
`⟪x, (A† A) x⟫_ℂ = (‖A x‖ ^ 2 : ℂ)`. -/
theorem inner_adjoint_mul_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (A : Module.End ℂ E) (x : E) :
    ⟪x, (LinearMap.adjoint A * A) x⟫_ℂ = (‖A x‖ ^ 2 : ℂ) := by
  rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Eigenvectors of a symmetric operator corresponding to distinct eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_eigenvector_ne {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A : Module.End 𝕜 E} (hA : A.IsSymmetric) {x y : E} {a b : 𝕜}
    (hx : A x = a • x) (hy : A y = b • y) (hab : a ≠ b) : ⟪x, y⟫_𝕜 = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hconj : starRingEnd 𝕜 a = a := by
    have hself := hA x x
    rw [hx, inner_smul_left, inner_smul_right] at hself
    have hnorm : ⟪x, x⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr hx0
    exact mul_right_cancel₀ hnorm hself
  have hxy : a * ⟪x, y⟫_𝕜 = b * ⟪x, y⟫_𝕜 := by
    have hsym := hA x y
    rw [hx, hy, inner_smul_left, inner_smul_right, hconj] at hsym
    exact hsym
  have hsub : (a - b) * ⟪x, y⟫_𝕜 = 0 := by
    rw [sub_mul, hxy, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab)

end ScopedHilbert

end HilbertSpace

/-! ### 3. Second Quantization of Linear and Unitary Mode Transformations -/

section SecondQuantization

section MatrixMap

variable {R I : Type*} [CommRing R] [Fintype I]

/-- Second quantization `R`-algebra endomorphism `ExteriorAlgebra.map M.mulVecLin` of a single-mode
linear map `M : Matrix I I R`. -/
noncomputable def secondQuantAlgHom (M : Matrix I I R) :
    ExteriorAlgebra R (I → R) →ₐ[R] ExteriorAlgebra R (I → R) :=
  ExteriorAlgebra.map M.mulVecLin

/-- Definitional unfolding of `ExteriorAlgebra.secondQuantAlgHom`. -/
theorem secondQuantAlgHom_def (M : Matrix I I R) :
    secondQuantAlgHom M = ExteriorAlgebra.map M.mulVecLin := rfl

/-- Second quantization of the identity matrix is the identity algebra hom. -/
@[simp, grind =]
theorem secondQuantAlgHom_one [DecidableEq I] :
    secondQuantAlgHom (1 : Matrix I I R) = AlgHom.id R (ExteriorAlgebra R (I → R)) := by
  rw [secondQuantAlgHom_def, Matrix.mulVecLin_one, ExteriorAlgebra.map_id]

/-- Second quantization turns matrix multiplication into composition:
`secondQuantAlgHom (M * N) = (secondQuantAlgHom M).comp (secondQuantAlgHom N)`. -/
theorem secondQuantAlgHom_mul (M N : Matrix I I R) :
    secondQuantAlgHom (M * N) = (secondQuantAlgHom M).comp (secondQuantAlgHom N) := by
  rw [secondQuantAlgHom_def, Matrix.mulVecLin_mul, ← ExteriorAlgebra.map_comp_map]
  rfl

/-- Second quantization fixes the Fock vacuum `1`. -/
@[simp, grind =]
theorem secondQuantAlgHom_fockVacuum (M : Matrix I I R) :
    secondQuantAlgHom M (fockVacuum R I) = fockVacuum R I := by
  rw [fockVacuum_def, map_one]

/-- Conjugation law for creation operators under second quantization of `M : Matrix I I R`:
`Γ(M) (f†_j x) = (∑ i, M i j • f†_i) (Γ(M) x)`. -/
theorem secondQuantAlgHom_createOp [DecidableEq I] (M : Matrix I I R) (j : I)
    (x : ExteriorAlgebra R (I → R)) :
    secondQuantAlgHom M (createOp R j x) =
      (∑ i : I, M i j • createOp R i) (secondQuantAlgHom M x) := by
  rw [createOp_apply, secondQuantAlgHom_def, map_mul, ExteriorAlgebra.map_apply_ι,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  have hcol : M.col j = ∑ i : I, M i j • Pi.single i (1 : R) := by
    ext k
    simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
  rw [hcol, map_sum, Finset.sum_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_mul_assoc, LinearMap.smul_apply, createOp_apply]

end MatrixMap

section GLRep

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Second-quantized representation of `Matrix.GeneralLinearGroup I R` on
`ExteriorAlgebra R (I → R)` sending `g` to `secondQuantAlgHom (g : Matrix I I R)`. -/
noncomputable def secondQuantGLRep :
    Representation R (Matrix.GeneralLinearGroup I R) (ExteriorAlgebra R (I → R)) where
  toFun g := (secondQuantAlgHom (g : Matrix I I R)).toLinearMap
  map_one' := by
    rw [Matrix.GeneralLinearGroup.coe_one, secondQuantAlgHom_one]
    rfl
  map_mul' g h := by
    rw [Matrix.GeneralLinearGroup.coe_mul, secondQuantAlgHom_mul]
    rfl

/-- Evaluation of `ExteriorAlgebra.secondQuantGLRep`. -/
@[simp, grind =]
theorem secondQuantGLRep_apply (g : Matrix.GeneralLinearGroup I R)
    (x : ExteriorAlgebra R (I → R)) :
    secondQuantGLRep g x = secondQuantAlgHom (g : Matrix I I R) x := rfl

private lemma secondQuantGLRep_mul_inv_apply (g : Matrix.GeneralLinearGroup I R)
    (x : ExteriorAlgebra R (I → R)) :
    secondQuantAlgHom (g : Matrix I I R)
        (secondQuantAlgHom ((g⁻¹ : Matrix.GeneralLinearGroup I R) : Matrix I I R) x) =
      x := by
  rw [← secondQuantGLRep_apply g, ← secondQuantGLRep_apply g⁻¹, ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- Adjoint transformation law of creation operators under `secondQuantGLRep`:
`Γ(g) f†_j Γ(g)⁻¹ = ∑ i, g_{ij} f†_i`. -/
theorem secondQuantGLRep_mul_createOp_mul_inv (g : Matrix.GeneralLinearGroup I R) (j : I) :
    secondQuantGLRep g * createOp R j * secondQuantGLRep g⁻¹ =
      ∑ i : I, (g : Matrix I I R) i j • createOp R i := by
  refine LinearMap.ext fun x ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, secondQuantGLRep_apply, secondQuantGLRep_apply,
    secondQuantAlgHom_createOp]
  exact congrArg (⇑(∑ i : I, (g : Matrix I I R) i j • createOp R i))
    (secondQuantGLRep_mul_inv_apply g x)

/-- Adjoint transformation law of annihilation operators under `secondQuantGLRep`:
`Γ(g) f_j Γ(g)⁻¹ = ∑ i, (g⁻¹)_{ji} f_i`. -/
theorem secondQuantGLRep_mul_annihOp_mul_inv (g : Matrix.GeneralLinearGroup I R) (j : I) :
    secondQuantGLRep g * annihOp R j * secondQuantGLRep g⁻¹ =
      ∑ i : I, ((g⁻¹ : Matrix.GeneralLinearGroup I R) : Matrix I I R) j i • annihOp R i := by
  refine LinearMap.ext fun x ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, secondQuantGLRep_apply, secondQuantGLRep_apply,
    annihOp_apply, secondQuantAlgHom_def (g : Matrix I I R),
    secondQuantAlgHom_def ((g⁻¹ : Matrix.GeneralLinearGroup I R) : Matrix I I R),
    ExteriorAlgebra.contractLeft_map, ← secondQuantAlgHom_def, ← secondQuantAlgHom_def,
    secondQuantGLRep_mul_inv_apply]
  have hproj :
      (LinearMap.proj j).comp ((g⁻¹ : Matrix.GeneralLinearGroup I R) : Matrix I I R).mulVecLin =
      ∑ i : I, ((g⁻¹ : Matrix.GeneralLinearGroup I R) : Matrix I I R) j i •
        (LinearMap.proj i : (I → R) →ₗ[R] R) := by
    ext v
    simp [Matrix.mulVec, dotProduct]
  rw [hproj, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, annihOp_apply]

/-- Canonical monoid homomorphism embedding `Matrix.unitaryGroup I ℂ` into
`Matrix.GeneralLinearGroup I ℂ`. -/
noncomputable def unitaryToGLHom :
    Matrix.unitaryGroup I ℂ →* Matrix.GeneralLinearGroup I ℂ where
  toFun U :=
    { val := (U : Matrix I I ℂ)
      inv := (U⁻¹ : Matrix.unitaryGroup I ℂ)
      val_inv := by
        rw [← Matrix.UnitaryGroup.mul_val, mul_inv_cancel, Matrix.UnitaryGroup.one_val]
      inv_val := by
        rw [← Matrix.UnitaryGroup.mul_val, inv_mul_cancel, Matrix.UnitaryGroup.one_val] }
  map_one' := by ext i j; rfl
  map_mul' _ _ := by ext i j; rfl

/-- Underlying matrix of `unitaryToGLHom U` is `(U : Matrix I I ℂ)`. -/
@[simp, grind =]
theorem coe_unitaryToGLHom (U : Matrix.unitaryGroup I ℂ) :
    (unitaryToGLHom U : Matrix I I ℂ) = (U : Matrix I I ℂ) := rfl

/-- Second-quantized complex representation of `Matrix.unitaryGroup I ℂ` on
`ExteriorAlgebra ℂ (I → ℂ)`. -/
noncomputable def secondQuantUnitaryRep :
    Representation ℂ (Matrix.unitaryGroup I ℂ) (ExteriorAlgebra ℂ (I → ℂ)) :=
  secondQuantGLRep.comp unitaryToGLHom

/-- Evaluation of `ExteriorAlgebra.secondQuantUnitaryRep`. -/
@[simp, grind =]
theorem secondQuantUnitaryRep_apply (U : Matrix.unitaryGroup I ℂ)
    (x : ExteriorAlgebra ℂ (I → ℂ)) :
    secondQuantUnitaryRep U x = secondQuantAlgHom (U : Matrix I I ℂ) x := by
  change secondQuantGLRep (unitaryToGLHom U) x = _
  rw [secondQuantGLRep_apply, coe_unitaryToGLHom]

end GLRep

section BlockInvariance

variable {R F K : Type*} [CommRing R] [Fintype F] [DecidableEq F] [DecidableEq K]

/-- Embeds `g : GL F R` as the block-diagonal invertible matrix acting by `g` on each `F`-fiber
and trivially on the `K`-factor of `F × K`. -/
noncomputable def blockGL [Fintype K] (g : Matrix.GeneralLinearGroup F R) :
    Matrix.GeneralLinearGroup (F × K) R where
  val := Matrix.blockDiagonal fun _ : K ↦ (g : Matrix F F R)
  inv := Matrix.blockDiagonal fun _ : K ↦ ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R)
  val_inv := by
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext _
    exact Units.mul_inv g
  inv_val := by
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext _
    exact Units.inv_mul g

/-- Entrywise evaluation of `ExteriorAlgebra.blockGL`. -/
@[simp, grind =]
theorem blockGL_apply [Fintype K] (g : Matrix.GeneralLinearGroup F R) (i j : F) (k l : K) :
    (blockGL (K := K) g : Matrix (F × K) (F × K) R) (i, k) (j, l) =
      if k = l then (g : Matrix F F R) i j else 0 :=
  rfl

/-- Inverse entrywise evaluation of `ExteriorAlgebra.blockGL`. -/
@[simp, grind =]
theorem blockGL_inv_apply [Fintype K] (g : Matrix.GeneralLinearGroup F R) (i j : F) (k l : K) :
    (((blockGL (K := K) g)⁻¹ : Matrix.GeneralLinearGroup (F × K) R) :
        Matrix (F × K) (F × K) R) (i, k) (j, l) =
      if k = l then ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) i j else 0 :=
  rfl

/-- Block-diagonal mode invariance: `Γ(blockGL g)` commutes with the `F`-summed transfer operator
`∑ m : F, transferOp R (m, k) (m, k')` for all `k, k' : K`. -/
theorem commute_secondQuantGLRep_blockGL_sum_transferOp [Fintype K]
    (g : Matrix.GeneralLinearGroup F R) (k k' : K) :
    Commute (secondQuantGLRep (blockGL (K := K) g))
      (∑ m : F, transferOp R (m, k) (m, k')) := by
  rw [commute_iff_eq]
  have hinv_conj :
      secondQuantGLRep (blockGL (K := K) g) * (∑ m : F, transferOp R (m, k) (m, k')) *
          secondQuantGLRep (blockGL (K := K) g)⁻¹ =
        ∑ m : F, transferOp R (m, k) (m, k') := by
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ m : F,
        secondQuantGLRep (blockGL (K := K) g) * transferOp R (m, k) (m, k') *
            secondQuantGLRep (blockGL (K := K) g)⁻¹ =
          (∑ p : F, (g : Matrix F F R) p m • createOp R (p, k)) *
            (∑ q : F, ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q •
              annihOp R (q, k')) := fun m ↦ by
      have h1 := secondQuantGLRep_mul_createOp_mul_inv (R := R) (blockGL (K := K) g) (m, k)
      have h2 := secondQuantGLRep_mul_annihOp_mul_inv (R := R) (blockGL (K := K) g) (m, k')
      have h1' : ∑ i : F × K, (blockGL (K := K) g : Matrix (F × K) (F × K) R) i (m, k) •
            createOp R i = ∑ p : F, (g : Matrix F F R) p m • createOp R (p, k) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change ∑ l : K, (blockGL (K := K) g : Matrix (F × K) (F × K) R) (p, l) (m, k) •
              createOp R (p, l) = (g : Matrix F F R) p m • createOp R (p, k)
        simp_rw [blockGL_apply]; simp
      have h2' : ∑ i : F × K,
            (((blockGL (K := K) g)⁻¹ : Matrix.GeneralLinearGroup (F × K) R) :
              Matrix (F × K) (F × K) R) (m, k') i • annihOp R i =
          ∑ q : F, ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q •
            annihOp R (q, k') := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        change ∑ l : K,
              (((blockGL (K := K) g)⁻¹ : Matrix.GeneralLinearGroup (F × K) R) :
                Matrix (F × K) (F × K) R) (m, k') (q, l) • annihOp R (q, l) =
            ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q • annihOp R (q, k')
        simp_rw [blockGL_inv_apply]; simp
      calc
        secondQuantGLRep (blockGL (K := K) g) * transferOp R (m, k) (m, k') *
            secondQuantGLRep (blockGL (K := K) g)⁻¹
          = (secondQuantGLRep (blockGL (K := K) g) * createOp R (m, k) *
                secondQuantGLRep (blockGL (K := K) g)⁻¹) *
              (secondQuantGLRep (blockGL (K := K) g) * annihOp R (m, k') *
                secondQuantGLRep (blockGL (K := K) g)⁻¹) := by
            rw [transferOp_def]; simp only [mul_assoc]; congr 2
            rw [← mul_assoc (secondQuantGLRep (blockGL (K := K) g)⁻¹), ← map_mul, inv_mul_cancel,
              map_one, one_mul]
        _ = _ := by rw [h1, h2, h1', h2']
    simp_rw [hterm, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    have hswap : ∀ p : F,
        ∑ m : F, ∑ q : F,
          ((g : Matrix F F R) p m *
              ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q) •
            (createOp R (p, k) * annihOp R (q, k')) =
        ∑ q : F, ∑ m : F,
          ((g : Matrix F F R) p m *
              ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q) •
            (createOp R (p, k) * annihOp R (q, k')) := fun p ↦ Finset.sum_comm
    simp_rw [hswap]
    have hcollapse : ∀ p q : F,
        (∑ m : F, ((g : Matrix F F R) p m *
              ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q) •
            (createOp R (p, k) * annihOp R (q, k'))) =
          if p = q then createOp R (p, k) * annihOp R (q, k') else 0 := fun p q ↦ by
      rw [← Finset.sum_smul]
      have hmul : ∑ m : F, (g : Matrix F F R) p m *
            ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) m q =
          if p = q then 1 else 0 := by
        have hunit : (g : Matrix F F R) *
            ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R) = 1 :=
          Units.mul_inv g
        change ((g : Matrix F F R) *
            ((g⁻¹ : Matrix.GeneralLinearGroup F R) : Matrix F F R)) p q = _
        rw [hunit, Matrix.one_apply]
      rw [hmul]; split_ifs <;> simp
    simp_rw [hcollapse]; simp [transferOp_def]
  calc
    secondQuantGLRep (blockGL (K := K) g) * ∑ m : F, transferOp R (m, k) (m, k')
      = (secondQuantGLRep (blockGL (K := K) g) * (∑ m : F, transferOp R (m, k) (m, k')) *
          secondQuantGLRep (blockGL (K := K) g)⁻¹) * secondQuantGLRep (blockGL (K := K) g) := by
        simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = (∑ m : F, transferOp R (m, k) (m, k')) * secondQuantGLRep (blockGL (K := K) g) := by
        rw [hinv_conj]

/-- Embeds `U : Matrix.unitaryGroup F ℂ` as a block-diagonal unitary matrix on `F × K`. -/
noncomputable def blockUnitary [Fintype K] (U : Matrix.unitaryGroup F ℂ) :
    Matrix.unitaryGroup (F × K) ℂ :=
  ⟨Matrix.blockDiagonal fun _ : K ↦ (U : Matrix F F ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (Matrix.blockDiagonal fun _ : K ↦ (U : Matrix F F ℂ)) =
        Matrix.blockDiagonal fun _ : K ↦ star (U : Matrix F F ℂ) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases hkl : k = l
      · subst hkl
        simp [Matrix.blockDiagonal_apply]
      · have hlk : l ≠ k := fun h ↦ hkl h.symm
        simp [Matrix.blockDiagonal_apply, hkl, hlk]
    rw [hstar, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext _
    exact Matrix.mem_unitaryGroup_iff.mp U.2⟩

/-- Entrywise evaluation of `ExteriorAlgebra.blockUnitary`. -/
@[simp, grind =]
theorem blockUnitary_apply [Fintype K] (U : Matrix.unitaryGroup F ℂ) (i j : F) (k l : K) :
    (blockUnitary (K := K) U : Matrix (F × K) (F × K) ℂ) (i, k) (j, l) =
      if k = l then (U : Matrix F F ℂ) i j else 0 :=
  rfl

/-- `unitaryToGLHom` sends `blockUnitary U` to `blockGL (unitaryToGLHom U)`. -/
theorem unitaryToGLHom_blockUnitary [Fintype K] (U : Matrix.unitaryGroup F ℂ) :
    unitaryToGLHom (blockUnitary (K := K) U) = blockGL (K := K) (unitaryToGLHom U) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

/-- Unitary block-diagonal mode invariance: for `U : Matrix.unitaryGroup F ℂ`,
`secondQuantUnitaryRep (blockUnitary U)` commutes with `∑ m : F, transferOp ℂ (m, k) (m, k')`. -/
theorem commute_secondQuantUnitaryRep_blockGL_sum_transferOp [Fintype K]
    (U : Matrix.unitaryGroup F ℂ) (k k' : K) :
    Commute (secondQuantUnitaryRep (blockUnitary (K := K) U))
      (∑ m : F, transferOp ℂ (m, k) (m, k')) := by
  change Commute (secondQuantGLRep (unitaryToGLHom (blockUnitary (K := K) U))) _
  rw [unitaryToGLHom_blockUnitary]
  exact commute_secondQuantGLRep_blockGL_sum_transferOp (unitaryToGLHom U) k k'

end BlockInvariance

end SecondQuantization

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witness

open scoped FermionicFock

/-- Concrete two-mode non-vacuity witness on `Fin 2`: the two-fermion state
`createOp ℂ (0 : Fin 2) (createOp ℂ (1 : Fin 2) (fockVacuum ℂ (Fin 2)))` is nonzero, has unit norm
under `scoped[FermionicFock]`, and satisfies the occupation-number and CAR identities. -/
theorem fockWitnessFinTwo :
    let ψ : ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
      createOp ℂ (0 : Fin 2) (createOp ℂ (1 : Fin 2) (fockVacuum ℂ (Fin 2)))
    ψ ≠ 0 ∧
      ‖ψ‖ = 1 ∧
      numberOp ℂ (0 : Fin 2) ψ = ψ ∧
      numberOp ℂ (1 : Fin 2) ψ = ψ ∧
      totalNumberOp ℂ ψ = (2 : ℂ) • ψ ∧
      (createOp ℂ (0 : Fin 2) * annihOp ℂ (1 : Fin 2) +
        annihOp ℂ (1 : Fin 2) * createOp ℂ (0 : Fin 2)) ψ = 0 ∧
      (createOp ℂ (0 : Fin 2) * annihOp ℂ (0 : Fin 2) +
        annihOp ℂ (0 : Fin 2) * createOp ℂ (0 : Fin 2)) ψ = ψ := by
  dsimp only
  set ψ : ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
    createOp ℂ (0 : Fin 2) (createOp ℂ (1 : Fin 2) (fockVacuum ℂ (Fin 2)))
  have hvac : (fockVacuum ℂ (Fin 2) : ExteriorAlgebra ℂ (Fin 2 → ℂ)) =
      (Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra ∅ := by
    rw [fockVacuum_def, Module.Basis.exteriorAlgebra_eq_prod_map_sort]
    simp
  have hψ_basis : ψ = (Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra ({0, 1} : Finset (Fin 2)) := by
    have h1 : createOp ℂ (1 : Fin 2) (fockVacuum ℂ (Fin 2)) =
        (Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra ({1} : Finset (Fin 2)) := by
      rw [hvac, createOp_basis_of_notMem (by simp)]
      simp
    have h2 : createOp ℂ (0 : Fin 2) ((Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra {1}) =
        (Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra ({0, 1} : Finset (Fin 2)) := by
      rw [createOp_basis_of_notMem (by decide)]
      simp
    simpa [ψ, h1] using h2
  have hne : ψ ≠ 0 := by
    rw [hψ_basis]
    exact (Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra.ne_zero {0, 1}
  have hnorm : ‖ψ‖ = 1 := by
    rw [hψ_basis]
    exact orthonormal_exteriorBasis.norm_eq_one {0, 1}
  have hn0 : numberOp ℂ (0 : Fin 2) ψ = ψ := by
    rw [hψ_basis, numberOp_basis]
    simp
  have hn1 : numberOp ℂ (1 : Fin 2) ψ = ψ := by
    rw [hψ_basis, numberOp_basis]
    simp
  have htot : totalNumberOp ℂ ψ = (2 : ℂ) • ψ := by
    rw [hψ_basis, totalNumberOp_basis]
    simp
  have hcar01 : (createOp ℂ (0 : Fin 2) * annihOp ℂ (1 : Fin 2) +
      annihOp ℂ (1 : Fin 2) * createOp ℂ (0 : Fin 2)) ψ = 0 := by
    rw [createOp_mul_annihOp_add ℂ (0 : Fin 2) (1 : Fin 2)]
    simp
  have hcar00 : (createOp ℂ (0 : Fin 2) * annihOp ℂ (0 : Fin 2) +
      annihOp ℂ (0 : Fin 2) * createOp ℂ (0 : Fin 2)) ψ = ψ := by
    rw [createOp_mul_annihOp_add ℂ (0 : Fin 2) (0 : Fin 2)]
    simp
  exact ⟨hne, hnorm, hn0, hn1, htot, hcar01, hcar00⟩

end Witness

end ExteriorAlgebra
