module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Laurent Split-Torus Characters, Dual Points, and Finite-Index Lattice Duality

This module develops the dual character theory of finite-index additive sublattices
`L ≤ (ι → ℤ)` (for finite `ι`) over the complex numbers, bridging the Laurent pairing
`latticeChar z v = ∏ i, z i ^ v i` with `TauCeti.torusAnnihilator`
(`TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient`) and finite abelian Pontryagin duality:

1. **Laurent characters and the complex unit torus**:
   - `latticeChar z v`: product evaluation `∏ i, z i ^ v i` for `z : ι → K` in a
     `CommGroupWithZero` and `v : ι → ℤ`, with `_def`, algebraic laws in `z` and `v`, and
     identification with `TauCeti.torusCharacter` on unit-valued points;
   - `complexTorus ι`: the unit torus `{z : ι → ℂ | ∀ i, ‖z i‖ = 1}`, with membership, closure,
     nonvanishing, and unit-modulus character identities.
2. **Dual points, root-of-unity containment, and torus-annihilator equivalence**:
   - `AddSubgroup.IsDualPoint L z` and `AddSubgroup.dualPointSet L`: points `z : ι → ℂ`
     satisfying `latticeChar z v = 1` for all `v ∈ L`;
   - under `[L.FiniteIndex]`, every `z ∈ L.dualPointSet` has `z i ^ L.index = 1` and
     `‖z i‖ = 1` (`L.dualPointSet ⊆ complexTorus ι`), making `L.dualPointSet` a `CommGroup`;
   - `AddSubgroup.dualPointMulEquivTorusAnnihilator`, `AddSubgroup.quotientEquivIntSubmodule`,
     `AddChar.unitsMulEquiv`, and `AddSubgroup.dualPointMulEquivAddChar`: canonical multiplicative
     isomorphisms `L.dualPointSet ≃* TauCeti.torusAnnihilator (R := ℂ) L.toIntSubmodule` and
     `L.dualPointSet ≃* AddChar ((ι → ℤ) ⧸ L) ℂ`.
3. **Finiteness, cardinality, and finite abelian duality**:
   - `AddSubgroup.finite_dualPointSet`, `AddSubgroup.natCard_dualPointSet`,
     `AddSubgroup.ncard_dualPointSet`, and `AddSubgroup.card_dualPointSet`:
     `L.dualPointSet` is finite of cardinality `L.index`;
   - `AddCommGroup.nonempty_mulEquiv_addChar`, `AddCommGroup.nonempty_addEquiv_addChar`, and
     `AddSubgroup.nonempty_mulEquiv_quotient_dualPointSet`: general finite abelian character
     duality specialized to `(ι → ℤ) ⧸ L` and `L.dualPointSet`.
4. **Character orthogonality, point separation, and Galois inclusion reversal**:
   - Coset-transversal orthogonality (`sum_latticeChar_transversal_eq_ite`,
     `sum_latticeChar_bijOn_eq_ite`, `sum_latticeChar_transversal_eq_zero_of_ne_one`) and
     dual-point orthogonality (`sum_dualPointSet_latticeChar_eq_ite`,
     `sum_dualPointSet_latticeChar_eq_zero_of_notMem`, `sum_finset_latticeChar_eq_ite`);
   - separation (`exists_mem_dualPointSet_latticeChar_ne_one_of_notMem`,
     `mem_iff_forall_mem_dualPointSet_latticeChar_eq_one`), Galois reversal
     (`dualPointSet_antitone`, `dualPointSet_subset_dualPointSet_iff`,
     `dualPointSet_eq_dualPointSet_iff`), and concrete index-`2` parity-sublattice witnesses on
     `Fin 2 → ℤ`.

## Main declarations

- `latticeChar`, `latticeChar_def`, `latticeChar_add`, `latticeChar_torusCharacter`.
- `complexTorus`, `complexTorus_def`, `mem_complexTorus_iff`,
  `norm_latticeChar_eq_one_of_mem_complexTorus`.
- `AddSubgroup.IsDualPoint`, `AddSubgroup.isDualPoint_def`, `AddSubgroup.isDualPoint_iff`,
  `AddSubgroup.dualPointSet`, `AddSubgroup.dualPointSet_def`, `AddSubgroup.mem_dualPointSet_iff`,
  `AddSubgroup.dualPointSet_subset_complexTorus`, `AddSubgroup.instCommGroupDualPointSet`.
- `AddSubgroup.dualPointMulEquivTorusAnnihilator`, `AddSubgroup.quotientEquivIntSubmodule`,
  `AddChar.unitsMulEquiv`, `AddSubgroup.dualPointMulEquivAddChar`.
- `AddSubgroup.finite_dualPointSet`, `AddSubgroup.natCard_dualPointSet`,
  `AddSubgroup.ncard_dualPointSet`, `AddSubgroup.card_dualPointSet`,
  `AddCommGroup.nonempty_mulEquiv_addChar`, `AddCommGroup.nonempty_addEquiv_addChar`,
  `AddSubgroup.nonempty_mulEquiv_quotient_dualPointSet`.
- `AddSubgroup.sum_latticeChar_transversal_eq_ite`, `AddSubgroup.sum_latticeChar_bijOn_eq_ite`,
  `AddSubgroup.sum_dualPointSet_latticeChar_eq_ite`,
  `AddSubgroup.exists_mem_dualPointSet_latticeChar_ne_one_of_notMem`,
  `AddSubgroup.mem_iff_forall_mem_dualPointSet_latticeChar_eq_one`,
  `AddSubgroup.dualPointSet_subset_dualPointSet_iff`,
  `AddSubgroup.dualPointSet_eq_dualPointSet_iff`, `AddSubgroup.isDualPoint_sup_iff`,
  `AddSubgroup.dualPointSet_sup`, `AddSubgroup.evenSumSublattice`,
  `AddSubgroup.index_evenSumSublattice`.
-/

@[expose] public section

/-! ### Laurent characters and the complex unit torus -/

section LaurentCharacter

variable {ι K : Type*} [Fintype ι] [CommGroupWithZero K]

/-- The Laurent character pairing evaluating `z : ι → K` at exponent vector `v : ι → ℤ`,
given by `∏ i, z i ^ v i`. -/
def latticeChar (z : ι → K) (v : ι → ℤ) : K :=
  ∏ i : ι, z i ^ v i

/-- Definitional equation for `latticeChar`. -/
theorem latticeChar_def (z : ι → K) (v : ι → ℤ) :
    latticeChar z v = ∏ i : ι, z i ^ v i :=
  rfl

/-- Evaluating any Laurent character at the zero exponent vector gives `1`. -/
@[simp, grind =]
theorem latticeChar_zero (z : ι → K) :
    latticeChar z (0 : ι → ℤ) = 1 := by
  simp [latticeChar_def]

/-- Evaluating the unit-point Laurent character `z = 1` at any exponent vector gives `1`. -/
@[simp, grind =]
theorem latticeChar_one_left (v : ι → ℤ) :
    latticeChar (1 : ι → K) v = 1 := by
  simp [latticeChar_def]

/-- Evaluating `latticeChar z` at a single-coordinate vector `Pi.single j k` gives `z j ^ k`. -/
@[simp, grind =]
theorem latticeChar_single [DecidableEq ι] (z : ι → K) (j : ι) (k : ℤ) :
    latticeChar z (Pi.single j k) = z j ^ k := by
  rw [latticeChar_def, Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Evaluating `latticeChar z` at the `j`-th standard basis vector `Pi.single j 1` gives `z j`. -/
@[grind =]
theorem latticeChar_single_one [DecidableEq ι] (z : ι → K) (j : ι) :
    latticeChar z (Pi.single j (1 : ℤ)) = z j := by
  simp

/-- Pointwise multiplication of base points multiplies the resulting Laurent characters. -/
theorem latticeChar_mul_left (z w : ι → K) (v : ι → ℤ) :
    latticeChar (z * w) v = latticeChar z v * latticeChar w v := by
  simp [latticeChar_def, mul_zpow, Finset.prod_mul_distrib]

/-- Raising the base point to a natural power raises `latticeChar` to that power. -/
theorem latticeChar_pow_left (z : ι → K) (n : ℕ) (v : ι → ℤ) :
    latticeChar (z ^ n) v = latticeChar z v ^ n := by
  rw [latticeChar_def, latticeChar_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.pow_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- Pointwise inversion of the base point inverts `latticeChar`. -/
theorem latticeChar_inv_left (z : ι → K) (v : ι → ℤ) :
    latticeChar z⁻¹ v = (latticeChar z v)⁻¹ := by
  simp [latticeChar_def, Finset.prod_inv_distrib]

/-- Exponent additivity of `latticeChar` when every coordinate `z i` is nonzero. -/
theorem latticeChar_add {z : ι → K} (hz : ∀ i : ι, z i ≠ 0) (u v : ι → ℤ) :
    latticeChar z (u + v) = latticeChar z u * latticeChar z v := by
  simp [latticeChar_def, zpow_add₀ (hz _), Finset.prod_mul_distrib]

/-- Negating the exponent vector inverts `latticeChar`. -/
theorem latticeChar_neg (z : ι → K) (v : ι → ℤ) :
    latticeChar z (-v) = (latticeChar z v)⁻¹ := by
  simp [latticeChar_def, zpow_neg, Finset.prod_inv_distrib]

/-- Exponent subtraction law for `latticeChar` when every coordinate `z i` is nonzero. -/
theorem latticeChar_sub {z : ι → K} (hz : ∀ i : ι, z i ≠ 0) (u v : ι → ℤ) :
    latticeChar z (u - v) = latticeChar z u / latticeChar z v := by
  rw [sub_eq_add_neg, latticeChar_add hz, latticeChar_neg, div_eq_mul_inv]

/-- Natural scalar multiplication in the exponent raises `latticeChar` to that power. -/
theorem latticeChar_nsmul (z : ι → K) (n : ℕ) (v : ι → ℤ) :
    latticeChar z (n • v) = latticeChar z v ^ n := by
  rw [latticeChar_def, latticeChar_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm (n : ℤ) (v i), zpow_mul, zpow_natCast]

/-- Integer scalar multiplication in the exponent raises `latticeChar` to that integer power. -/
theorem latticeChar_zsmul (z : ι → K) (k : ℤ) (v : ι → ℤ) :
    latticeChar z (k • v) = latticeChar z v ^ k := by
  simp only [latticeChar_def, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm, zpow_mul]

/-- On unit-valued points `s : ι → Rˣ` over a field `R`, `latticeChar` agrees with
the unit-coercion of `TauCeti.torusCharacter s v`. -/
theorem latticeChar_torusCharacter {R : Type*} [Field R] (s : ι → Rˣ) (v : ι → ℤ) :
    latticeChar (fun i ↦ (s i : R)) v = (TauCeti.torusCharacter s v : R) := by
  rw [latticeChar_def, TauCeti.torusCharacter_def, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ((Units.coeHom R).map_zpow (s i) (v i)).symm

end LaurentCharacter

section ComplexTorus

variable {ι : Type*}

/-- The complex unit torus of rank `ι`, consisting of all `z : ι → ℂ` with `‖z i‖ = 1`
for every coordinate `i`. -/
def complexTorus (ι : Type*) : Set (ι → ℂ) :=
  {z : ι → ℂ | ∀ i : ι, ‖z i‖ = 1}

/-- Definitional characterization of `complexTorus`. -/
theorem complexTorus_def (ι : Type*) :
    complexTorus ι = {z : ι → ℂ | ∀ i : ι, ‖z i‖ = 1} :=
  rfl

/-- Membership criterion for `complexTorus ι`. -/
@[simp, grind =]
theorem mem_complexTorus_iff {z : ι → ℂ} :
    z ∈ complexTorus ι ↔ ∀ i : ι, ‖z i‖ = 1 :=
  Iff.rfl

/-- The identity point `1 : ι → ℂ` lies in `complexTorus ι`. -/
theorem one_mem_complexTorus : (1 : ι → ℂ) ∈ complexTorus ι := by
  simp [mem_complexTorus_iff]

/-- `complexTorus ι` is closed under pointwise multiplication. -/
theorem mul_mem_complexTorus {z w : ι → ℂ} (hz : z ∈ complexTorus ι) (hw : w ∈ complexTorus ι) :
    z * w ∈ complexTorus ι := by
  intro i
  simp [hz i, hw i]

/-- `complexTorus ι` is closed under pointwise inversion. -/
theorem inv_mem_complexTorus {z : ι → ℂ} (hz : z ∈ complexTorus ι) :
    z⁻¹ ∈ complexTorus ι := by
  intro i
  simp [norm_inv, hz i]

/-- `complexTorus ι` is closed under natural powers. -/
theorem pow_mem_complexTorus {z : ι → ℂ} (hz : z ∈ complexTorus ι) (n : ℕ) :
    z ^ n ∈ complexTorus ι := by
  intro i
  simp [norm_pow, hz i]

/-- Every coordinate of a point on `complexTorus ι` is nonzero. -/
theorem apply_ne_zero_of_mem_complexTorus {z : ι → ℂ} (hz : z ∈ complexTorus ι) (i : ι) :
    z i ≠ 0 := by
  intro h0
  have hnorm := hz i
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Evaluating `latticeChar z v` at a point `z ∈ complexTorus ι` produces a complex number of
modulus `1`. -/
theorem norm_latticeChar_eq_one_of_mem_complexTorus [Fintype ι] {z : ι → ℂ}
    (hz : z ∈ complexTorus ι) (v : ι → ℤ) :
    ‖latticeChar z v‖ = 1 := by
  rw [latticeChar_def, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [norm_zpow, hz i]

end ComplexTorus

/-! ### Dual points and bridge to `TauCeti.torusAnnihilator` and `AddChar` -/

namespace AddChar

/-- Unit-valued additive characters `AddChar A Mˣ` on an additive group `A` identify
multiplicatively with all `M`-valued additive characters `AddChar A M`, because every value of an
additive character on a group is automatically a unit (`AddChar.val_isUnit`). -/
noncomputable def unitsMulEquiv {A M : Type*} [AddGroup A] [CommMonoid M] :
    AddChar A Mˣ ≃* AddChar A M where
  toFun χ := (Units.coeHom M).compAddChar χ
  invFun ψ :=
    { toFun := fun a ↦ (ψ.val_isUnit a).unit
      map_zero_eq_one' := Units.ext (by simp)
      map_add_eq_mul' := fun a b ↦ Units.ext (by simp [AddChar.map_add_eq_mul]) }
  left_inv χ := by ext a; rfl
  right_inv ψ := by ext a; rfl
  map_mul' χ₁ χ₂ := by
    ext a
    simp only [AddChar.mul_eq_add, AddChar.add_apply, MonoidHom.compAddChar_apply,
      Function.comp_apply, Units.coeHom_apply, Units.val_mul]

/-- Forward evaluation of `AddChar.unitsMulEquiv`. -/
@[simp]
theorem unitsMulEquiv_apply {A M : Type*} [AddGroup A] [CommMonoid M] (χ : AddChar A Mˣ) (a : A) :
    unitsMulEquiv χ a = (χ a : M) :=
  rfl

/-- Inverse evaluation of `AddChar.unitsMulEquiv`. -/
@[simp]
theorem coe_unitsMulEquiv_symm_apply {A M : Type*} [AddGroup A] [CommMonoid M]
    (ψ : AddChar A M) (a : A) :
    (unitsMulEquiv.symm ψ a : M) = ψ a :=
  rfl

end AddChar

namespace AddSubgroup

section DualPoints

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that `z : ι → ℂ` is a dual point of `L : AddSubgroup (ι → ℤ)`, i.e.
`latticeChar z v = 1` for every `v ∈ L`. -/
def IsDualPoint (L : AddSubgroup (ι → ℤ)) (z : ι → ℂ) : Prop :=
  ∀ v ∈ L, latticeChar z v = 1

/-- Definitional equation for `AddSubgroup.IsDualPoint`. -/
theorem isDualPoint_def (L : AddSubgroup (ι → ℤ)) (z : ι → ℂ) :
    L.IsDualPoint z ↔ ∀ v ∈ L, latticeChar z v = 1 :=
  Iff.rfl

/-- Unfolded membership criterion for `AddSubgroup.IsDualPoint`. -/
@[simp, grind =]
theorem isDualPoint_iff (L : AddSubgroup (ι → ℤ)) (z : ι → ℂ) :
    L.IsDualPoint z ↔ ∀ v ∈ L, latticeChar z v = 1 :=
  Iff.rfl

/-- The dual point set of `L : AddSubgroup (ι → ℤ)` inside `ι → ℂ`, consisting of all
`z : ι → ℂ` annihilating `L` under `latticeChar`. -/
def dualPointSet (L : AddSubgroup (ι → ℤ)) : Set (ι → ℂ) :=
  {z : ι → ℂ | L.IsDualPoint z}

/-- Definitional equation for `AddSubgroup.dualPointSet`. -/
theorem dualPointSet_def (L : AddSubgroup (ι → ℤ)) :
    L.dualPointSet = {z : ι → ℂ | L.IsDualPoint z} :=
  rfl

/-- Membership in `L.dualPointSet` means `∀ v ∈ L, latticeChar z v = 1`. -/
@[simp, grind =]
theorem mem_dualPointSet_iff {L : AddSubgroup (ι → ℤ)} {z : ι → ℂ} :
    z ∈ L.dualPointSet ↔ ∀ v ∈ L, latticeChar z v = 1 :=
  Iff.rfl

/-- Every coordinate `z i` of a dual point `z` of `L` satisfies `z i ^ L.index = 1`. -/
theorem IsDualPoint.pow_index_eq_one {L : AddSubgroup (ι → ℤ)} {z : ι → ℂ}
    (hz : L.IsDualPoint z) (i : ι) :
    z i ^ L.index = 1 := by
  classical
  have hmem : Pi.single i (L.index : ℤ) ∈ L := by
    have h := L.nsmul_index_mem (Pi.single i (1 : ℤ))
    have hsmul : L.index • (Pi.single i (1 : ℤ) : ι → ℤ) = Pi.single i (L.index : ℤ) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    exact hsmul ▸ h
  simpa [← zpow_natCast] using hz (Pi.single i (L.index : ℤ)) hmem

/-- When `[L.FiniteIndex]`, every coordinate `z i` of a dual point `z` of `L` is nonzero. -/
theorem IsDualPoint.apply_ne_zero {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex] {z : ι → ℂ}
    (hz : L.IsDualPoint z) (i : ι) :
    z i ≠ 0 := by
  intro h0
  have hpow := hz.pow_index_eq_one i
  rw [h0, zero_pow L.index_pos.ne'] at hpow
  exact zero_ne_one hpow

/-- Under `[L.FiniteIndex]`, every dual point `z` of `L` lies in the complex unit torus
`complexTorus ι`. -/
theorem IsDualPoint.mem_complexTorus {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex] {z : ι → ℂ}
    (hz : L.IsDualPoint z) :
    z ∈ complexTorus ι := by
  intro i
  have hpow : ‖z i‖ ^ L.index = 1 := by
    rw [← norm_pow, hz.pow_index_eq_one i, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (z i)) L.index_pos.ne').mp hpow

/-- Under `[L.FiniteIndex]`, the dual point set `L.dualPointSet` is contained in
`complexTorus ι`. -/
theorem dualPointSet_subset_complexTorus (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.dualPointSet ⊆ complexTorus ι :=
  fun _ hz ↦ IsDualPoint.mem_complexTorus hz

/-- For any `z` annihilating `L` and any `v : ι → ℤ`, `latticeChar z v ^ L.index = 1`. -/
theorem IsDualPoint.latticeChar_pow_index_eq_one {L : AddSubgroup (ι → ℤ)} {z : ι → ℂ}
    (hz : L.IsDualPoint z) (v : ι → ℤ) :
    latticeChar z v ^ L.index = 1 := by
  rw [← latticeChar_nsmul]
  exact hz (L.index • v) (L.nsmul_index_mem v)

/-- The identity point `1 : ι → ℂ` always belongs to `L.dualPointSet`. -/
theorem one_mem_dualPointSet (L : AddSubgroup (ι → ℤ)) :
    (1 : ι → ℂ) ∈ L.dualPointSet := by
  intro v _
  exact latticeChar_one_left v

/-- `L.dualPointSet` is closed under pointwise multiplication. -/
theorem mul_mem_dualPointSet {L : AddSubgroup (ι → ℤ)} {z w : ι → ℂ}
    (hz : z ∈ L.dualPointSet) (hw : w ∈ L.dualPointSet) :
    z * w ∈ L.dualPointSet := by
  intro v hv
  rw [latticeChar_mul_left, hz v hv, hw v hv, mul_one]

/-- `L.dualPointSet` is closed under pointwise inversion. -/
theorem inv_mem_dualPointSet {L : AddSubgroup (ι → ℤ)} {z : ι → ℂ}
    (hz : z ∈ L.dualPointSet) :
    z⁻¹ ∈ L.dualPointSet := by
  intro v hv
  rw [latticeChar_inv_left, hz v hv, inv_one]

/-- `L.dualPointSet` is closed under natural powers. -/
theorem pow_mem_dualPointSet {L : AddSubgroup (ι → ℤ)} {z : ι → ℂ}
    (hz : z ∈ L.dualPointSet) (n : ℕ) :
    z ^ n ∈ L.dualPointSet := by
  intro v hv
  rw [latticeChar_pow_left, hz v hv, one_pow]

/-- Coset invariance of `latticeChar z` along `L` whenever every coordinate `z i` is nonzero. -/
theorem latticeChar_eq_of_sub_mem_of_ne_zero {L : AddSubgroup (ι → ℤ)} {z : ι → ℂ}
    (hz : z ∈ L.dualPointSet) (hne : ∀ i : ι, z i ≠ 0) {w v : ι → ℤ} (hsub : w - v ∈ L) :
    latticeChar z w = latticeChar z v := by
  have hdiv : latticeChar z w / latticeChar z v = 1 := by
    rw [← latticeChar_sub hne]
    exact hz (w - v) hsub
  have hv_ne : latticeChar z v ≠ 0 := by
    rw [latticeChar_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero (v i) (hne i)
  exact eq_of_div_eq_one hdiv

/-- Coset invariance of `latticeChar z` along any finite-index sublattice `L ≤ (ι → ℤ)`. -/
theorem latticeChar_eq_of_sub_mem {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex] {z : ι → ℂ}
    (hz : z ∈ L.dualPointSet) {w v : ι → ℤ} (hsub : w - v ∈ L) :
    latticeChar z w = latticeChar z v :=
  latticeChar_eq_of_sub_mem_of_ne_zero hz (IsDualPoint.apply_ne_zero hz) hsub

/-- Multiplicative commutative group structure on `L.dualPointSet` under `[L.FiniteIndex]`. -/
noncomputable instance instCommGroupDualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    CommGroup L.dualPointSet where
  one := ⟨1, L.one_mem_dualPointSet⟩
  mul z w := ⟨z.1 * w.1, mul_mem_dualPointSet z.2 w.2⟩
  inv z := ⟨z.1⁻¹, inv_mem_dualPointSet z.2⟩
  mul_assoc a b c := by ext i; exact mul_assoc (a.1 i) (b.1 i) (c.1 i)
  one_mul a := by ext i; exact one_mul (a.1 i)
  mul_one a := by ext i; exact mul_one (a.1 i)
  inv_mul_cancel a := by
    ext i
    exact inv_mul_cancel₀ (IsDualPoint.apply_ne_zero a.2 i)
  mul_comm a b := by ext i; exact mul_comm (a.1 i) (b.1 i)

/-- The identity element of `L.dualPointSet` coerces to `1 : ι → ℂ`. -/
@[simp]
theorem coe_one_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    ((1 : L.dualPointSet) : ι → ℂ) = 1 :=
  rfl

/-- Multiplication in `L.dualPointSet` coerces to pointwise multiplication in `ι → ℂ`. -/
@[simp]
theorem coe_mul_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (z w : L.dualPointSet) :
    ((z * w : L.dualPointSet) : ι → ℂ) = z.1 * w.1 :=
  rfl

/-- Inversion in `L.dualPointSet` coerces to pointwise inversion in `ι → ℂ`. -/
@[simp]
theorem coe_inv_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (z : L.dualPointSet) :
    ((z⁻¹ : L.dualPointSet) : ι → ℂ) = z.1⁻¹ :=
  rfl

/-- Natural powers in `L.dualPointSet` coerce to pointwise powers in `ι → ℂ`. -/
@[simp]
theorem coe_pow_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] (z : L.dualPointSet)
    (n : ℕ) :
    ((z ^ n : L.dualPointSet) : ι → ℂ) = z.1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

end DualPoints

section TorusAnnihilatorBridge

/-- Canonical additive isomorphism identifying the subgroup quotient `(ι → ℤ) ⧸ L` with the
`ℤ`-submodule quotient `(ι → ℤ) ⧸ L.toIntSubmodule`. -/
def quotientEquivIntSubmodule {ι : Type*} (L : AddSubgroup (ι → ℤ)) :
    ((ι → ℤ) ⧸ L) ≃+ ((ι → ℤ) ⧸ L.toIntSubmodule) where
  toFun :=
    QuotientAddGroup.lift L (L.toIntSubmodule.mkQ : (ι → ℤ) →+ (ι → ℤ) ⧸ L.toIntSubmodule)
      fun x hx ↦ (Submodule.Quotient.mk_eq_zero L.toIntSubmodule).mpr hx
  invFun :=
    (L.toIntSubmodule.liftQ (QuotientAddGroup.mk' L).toIntLinearMap fun x hx ↦
      LinearMap.mem_ker.mpr ((QuotientAddGroup.eq_zero_iff x).mpr hx)).toAddMonoidHom
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => rfl
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | _ x => rfl
  map_add' q₁ q₂ := map_add _ q₁ q₂

/-- Forward evaluation of `AddSubgroup.quotientEquivIntSubmodule` on coset representatives. -/
@[simp]
theorem quotientEquivIntSubmodule_apply_mk {ι : Type*} (L : AddSubgroup (ι → ℤ)) (v : ι → ℤ) :
    L.quotientEquivIntSubmodule (QuotientAddGroup.mk v) = Submodule.Quotient.mk v :=
  rfl

/-- Inverse evaluation of `AddSubgroup.quotientEquivIntSubmodule` on quotient classes. -/
@[simp]
theorem quotientEquivIntSubmodule_symm_apply_mk {ι : Type*} (L : AddSubgroup (ι → ℤ))
    (v : ι → ℤ) :
    L.quotientEquivIntSubmodule.symm (Submodule.Quotient.mk v) = QuotientAddGroup.mk v :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- Canonical multiplicative isomorphism identifying `L.dualPointSet` with the split-torus
annihilator `TauCeti.torusAnnihilator (R := ℂ) L.toIntSubmodule`. -/
noncomputable def dualPointMulEquivTorusAnnihilator (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.dualPointSet ≃* TauCeti.torusAnnihilator (R := ℂ) L.toIntSubmodule where
  toFun z :=
    ⟨fun i ↦ Units.mk0 (z.1 i) (IsDualPoint.apply_ne_zero z.2 i), by
      rw [TauCeti.mem_torusAnnihilator]
      intro v hv
      apply Units.ext
      rw [Units.val_one, ← latticeChar_torusCharacter]
      exact z.2 v hv⟩
  invFun s :=
    ⟨fun i ↦ (s.1 i : ℂ), by
      intro v hv
      rw [latticeChar_torusCharacter,
        (TauCeti.mem_torusAnnihilator (R := ℂ) L.toIntSubmodule s.1).mp s.2 v hv,
        Units.val_one]⟩
  left_inv z := by ext i; rfl
  right_inv s := by ext i; rfl
  map_mul' z w := by ext i; simp

/-- Forward coordinate evaluation of `AddSubgroup.dualPointMulEquivTorusAnnihilator`. -/
@[simp]
theorem coe_dualPointMulEquivTorusAnnihilator_apply (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (z : L.dualPointSet) (i : ι) :
    ((L.dualPointMulEquivTorusAnnihilator z).1 i : ℂ) = z.1 i :=
  rfl

/-- Inverse coordinate evaluation of `AddSubgroup.dualPointMulEquivTorusAnnihilator`. -/
@[simp]
theorem coe_dualPointMulEquivTorusAnnihilator_symm_apply (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (s : TauCeti.torusAnnihilator (R := ℂ) L.toIntSubmodule) (i : ι) :
    ((L.dualPointMulEquivTorusAnnihilator.symm s).1 i) = (s.1 i : ℂ) :=
  rfl

/-- Canonical multiplicative isomorphism between the dual point group `L.dualPointSet` and the
complex character group `AddChar ((ι → ℤ) ⧸ L) ℂ` of the quotient lattice, obtained by bridging
`AddSubgroup.dualPointMulEquivTorusAnnihilator`, `TauCeti.torusAnnihilatorEquiv`,
`AddChar.unitsMulEquiv`, and `AddSubgroup.quotientEquivIntSubmodule`. -/
noncomputable def dualPointMulEquivAddChar (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.dualPointSet ≃* AddChar ((ι → ℤ) ⧸ L) ℂ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let e₁ :
      TauCeti.torusAnnihilator (R := ℂ) L.toIntSubmodule ≃*
        AddChar ((ι → ℤ) ⧸ L.toIntSubmodule) ℂˣ :=
    (TauCeti.torusAnnihilatorEquiv (R := ℂ) L.toIntSubmodule).symm
  let e₂ :
      AddChar ((ι → ℤ) ⧸ L.toIntSubmodule) ℂˣ ≃*
        AddChar ((ι → ℤ) ⧸ L.toIntSubmodule) ℂ :=
    AddChar.unitsMulEquiv
  let e₃ :
      AddChar ((ι → ℤ) ⧸ L.toIntSubmodule) ℂ ≃*
        AddChar ((ι → ℤ) ⧸ L) ℂ :=
    { toFun := fun ψ ↦ ψ.compAddMonoidHom L.quotientEquivIntSubmodule.toAddMonoidHom
      invFun := fun φ ↦ φ.compAddMonoidHom L.quotientEquivIntSubmodule.symm.toAddMonoidHom
      left_inv := fun ψ ↦ by ext q; simp
      right_inv := fun φ ↦ by ext q; simp
      map_mul' := fun ψ₁ ψ₂ ↦ by
        ext q
        simp only [AddChar.mul_eq_add, AddChar.add_apply, AddChar.compAddMonoidHom_apply] }
  L.dualPointMulEquivTorusAnnihilator.trans (e₁.trans (e₂.trans e₃))

/-- Defining factorization of `AddSubgroup.dualPointMulEquivAddChar`. -/
theorem dualPointMulEquivAddChar_apply_mk (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (z : L.dualPointSet) (v : ι → ℤ) :
    L.dualPointMulEquivAddChar z (QuotientAddGroup.mk v) = latticeChar z.1 v := by
  let _ : DecidableEq ι := Classical.decEq ι
  change
    ((TauCeti.torusAnnihilatorEquiv (R := ℂ) L.toIntSubmodule).symm
      (L.dualPointMulEquivTorusAnnihilator z) (Submodule.Quotient.mk v) : ℂ) = latticeChar z.1 v
  rw [TauCeti.torusAnnihilatorEquiv_symm_apply_mk, ← latticeChar_torusCharacter]
  rfl

/-- Coordinate formula for the inverse of `AddSubgroup.dualPointMulEquivAddChar`. -/
@[simp]
theorem coe_dualPointMulEquivAddChar_symm_apply [DecidableEq ι] (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] (ψ : AddChar ((ι → ℤ) ⧸ L) ℂ) (i : ι) :
    (L.dualPointMulEquivAddChar.symm ψ).1 i = ψ (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) := by
  have hsingle :=
    (L.dualPointMulEquivAddChar_apply_mk (L.dualPointMulEquivAddChar.symm ψ)
      (Pi.single i (1 : ℤ))).symm
  rw [MulEquiv.apply_symm_apply] at hsingle
  simpa [latticeChar_single_one] using hsingle

/-- Evaluating `latticeChar` at `(L.dualPointMulEquivAddChar.symm ψ).1` recovers `ψ` on
quotient cosets `QuotientAddGroup.mk v`. -/
@[simp]
theorem latticeChar_dualPointMulEquivAddChar_symm (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (ψ : AddChar ((ι → ℤ) ⧸ L) ℂ) (v : ι → ℤ) :
    latticeChar (L.dualPointMulEquivAddChar.symm ψ).1 v = ψ (QuotientAddGroup.mk v) := by
  have h :=
    (L.dualPointMulEquivAddChar_apply_mk (L.dualPointMulEquivAddChar.symm ψ) v).symm
  rwa [MulEquiv.apply_symm_apply] at h

/-- A dual point `z : L.dualPointSet` maps to the trivial character `0` under
`AddSubgroup.dualPointMulEquivAddChar` if and only if `z = 1`. -/
@[simp]
theorem dualPointMulEquivAddChar_eq_zero_iff (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    (z : L.dualPointSet) :
    L.dualPointMulEquivAddChar z = 0 ↔ z = 1 :=
  L.dualPointMulEquivAddChar.map_eq_one_iff

end TorusAnnihilatorBridge

end AddSubgroup

/-! ### Finiteness, cardinality, and general finite abelian duality -/

section FiniteAbelianDuality

/-- Every finite additive commutative group `G` is noncanonically multiplicatively isomorphic (as
`Multiplicative G`) to its complex character group `AddChar G ℂ`. -/
theorem _root_.AddCommGroup.nonempty_mulEquiv_addChar (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (Multiplicative G ≃* AddChar G ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : NeZero ((Monoid.exponent (Multiplicative G) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative G)) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative G))
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G := Multiplicative G)
    (M := ℂ)
  exact ⟨e.symm.trans (AddChar.toMonoidHomMulEquiv.symm.trans AddChar.unitsMulEquiv)⟩

/-- Every finite additive commutative group `G` is noncanonically additively isomorphic to its
complex character group `AddChar G ℂ`. -/
theorem _root_.AddCommGroup.nonempty_addEquiv_addChar (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (G ≃+ AddChar G ℂ) := by
  obtain ⟨e⟩ := AddCommGroup.nonempty_mulEquiv_addChar G
  refine ⟨{
    toFun := fun g ↦ e (Multiplicative.ofAdd g)
    invFun := fun ψ ↦ (e.symm ψ).toAdd
    left_inv := fun g ↦ by simp
    right_inv := fun ψ ↦ by simp
    map_add' := fun g h ↦ by
      rw [ofAdd_add, map_mul, AddChar.mul_eq_add] }⟩

end FiniteAbelianDuality

namespace AddSubgroup

section DualPointCardinality

variable {ι : Type*} [Fintype ι]

/-- Under `[L.FiniteIndex]`, the dual point set `L.dualPointSet` is finite. -/
theorem finite_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.dualPointSet.Finite := by
  have _ : Finite ((ι → ℤ) ⧸ L) := L.finite_quotient_of_finiteIndex
  exact (Equiv.finite_iff L.dualPointMulEquivAddChar.toEquiv).mpr inferInstance

/-- Canonical `Fintype` instance on `L.dualPointSet` under `[L.FiniteIndex]`. -/
noncomputable instance instFintypeDualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    Fintype L.dualPointSet :=
  let _ : Finite L.dualPointSet := L.finite_dualPointSet
  Fintype.ofFinite _

/-- The `Nat.card` of `L.dualPointSet` equals `L.index`. -/
theorem natCard_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    Nat.card L.dualPointSet = L.index := by
  let _ : Fintype ((ι → ℤ) ⧸ L) := AddSubgroup.fintypeQuotientOfFiniteIndex
  rw [Nat.card_congr L.dualPointMulEquivAddChar.toEquiv, Nat.card_eq_fintype_card,
    AddChar.card_eq, ← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]

/-- The `Set.ncard` of `L.dualPointSet` equals `L.index`. -/
theorem ncard_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    L.dualPointSet.ncard = L.index := by
  rw [← Nat.card_coe_set_eq, natCard_dualPointSet]

/-- The `Fintype.card` of `L.dualPointSet` equals `L.index`. -/
theorem card_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] [Fintype L.dualPointSet] :
    Fintype.card L.dualPointSet = L.index := by
  rw [← Nat.card_eq_fintype_card, natCard_dualPointSet]

/-- Under `[L.FiniteIndex]`, `Multiplicative ((ι → ℤ) ⧸ L)` is noncanonically isomorphic as a
multiplicative group to `L.dualPointSet`. -/
theorem nonempty_mulEquiv_quotient_dualPointSet (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex] :
    Nonempty (Multiplicative ((ι → ℤ) ⧸ L) ≃* L.dualPointSet) := by
  have _ : Finite ((ι → ℤ) ⧸ L) := L.finite_quotient_of_finiteIndex
  obtain ⟨e⟩ := AddCommGroup.nonempty_mulEquiv_addChar ((ι → ℤ) ⧸ L)
  exact ⟨e.trans L.dualPointMulEquivAddChar.symm⟩

end DualPointCardinality

/-! ### Character orthogonality, point separation, and Galois inclusion reversal -/

section OrthogonalityAndDuality

variable {ι : Type*} [Fintype ι]

/-- **Coset-transversal orthogonality**: for any finite subset `R : Finset (ι → ℤ)` mapping
bijectively onto `(ι → ℤ) ⧸ L` under `QuotientAddGroup.mk` and any dual point `z ∈ L.dualPointSet`,
`∑ w ∈ R, latticeChar z w` equals `(L.index : ℂ)` when `z = 1` and `0` otherwise. -/
theorem sum_latticeChar_transversal_eq_ite {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex]
    {R : Finset (ι → ℤ)}
    (hR : Function.Bijective (fun w : R ↦ (QuotientAddGroup.mk w.1 : (ι → ℤ) ⧸ L)))
    {z : ι → ℂ} (hz : z ∈ L.dualPointSet) :
    ∑ w ∈ R, latticeChar z w = if z = 1 then (L.index : ℂ) else 0 := by
  let _ : Fintype ((ι → ℤ) ⧸ L) := AddSubgroup.fintypeQuotientOfFiniteIndex
  let e : R ≃ (ι → ℤ) ⧸ L := Equiv.ofBijective _ hR
  let ψ : AddChar ((ι → ℤ) ⧸ L) ℂ := L.dualPointMulEquivAddChar ⟨z, hz⟩
  have hsum : ∑ w ∈ R, latticeChar z w = ∑ q : (ι → ℤ) ⧸ L, ψ q := by
    rw [← Finset.sum_coe_sort R (fun w ↦ latticeChar z w)]
    refine Fintype.sum_equiv e (fun w ↦ latticeChar z w.1) ψ fun w ↦ ?_
    change latticeChar z w.1 = L.dualPointMulEquivAddChar ⟨z, hz⟩ (QuotientAddGroup.mk w.1)
    exact (L.dualPointMulEquivAddChar_apply_mk ⟨z, hz⟩ w.1).symm
  rw [hsum]
  let _ : Decidable (ψ = 0) := Classical.dec _
  rw [AddChar.sum_eq_ite ψ]
  have hzero : ψ = 0 ↔ z = 1 := by
    rw [show ψ = L.dualPointMulEquivAddChar ⟨z, hz⟩ from rfl,
      L.dualPointMulEquivAddChar_eq_zero_iff, Subtype.ext_iff, coe_one_dualPointSet]
  have hcard : Fintype.card ((ι → ℤ) ⧸ L) = L.index := by
    rw [← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]
  simp only [hzero, hcard]

/-- `Set.BijOn` variant of coset-transversal orthogonality: if `QuotientAddGroup.mk` maps
`(R : Set (ι → ℤ))` bijectively onto `Set.univ : Set ((ι → ℤ) ⧸ L)`, then for any
`z ∈ L.dualPointSet`, `∑ w ∈ R, latticeChar z w` equals `(L.index : ℂ)` when `z = 1` and `0`
otherwise. -/
theorem sum_latticeChar_bijOn_eq_ite {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex]
    {R : Finset (ι → ℤ)}
    (hR : Set.BijOn (QuotientAddGroup.mk : (ι → ℤ) → (ι → ℤ) ⧸ L) (R : Set (ι → ℤ)) Set.univ)
    {z : ι → ℂ} (hz : z ∈ L.dualPointSet) :
    ∑ w ∈ R, latticeChar z w = if z = 1 then (L.index : ℂ) else 0 := by
  refine sum_latticeChar_transversal_eq_ite ?_ hz
  refine ⟨fun w₁ w₂ h ↦ Subtype.ext (hR.injOn w₁.2 w₂.2 h), fun q ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hR.surjOn (Set.mem_univ q)
  exact ⟨⟨w, hw⟩, rfl⟩

/-- Punctured coset-transversal orthogonality: if `z ∈ L.dualPointSet` and `z ≠ 1`, then
`∑ w ∈ R, latticeChar z w = 0`. -/
theorem sum_latticeChar_transversal_eq_zero_of_ne_one {L : AddSubgroup (ι → ℤ)} [L.FiniteIndex]
    {R : Finset (ι → ℤ)}
    (hR : Function.Bijective (fun w : R ↦ (QuotientAddGroup.mk w.1 : (ι → ℤ) ⧸ L)))
    {z : ι → ℂ} (hz : z ∈ L.dualPointSet) (hne : z ≠ 1) :
    ∑ w ∈ R, latticeChar z w = 0 := by
  simp [sum_latticeChar_transversal_eq_ite hR hz, hne]

/-- **Dual-point orthogonality**: summing `latticeChar z.1 v` over all dual points
`z : L.dualPointSet` yields `(L.index : ℂ)` when `v ∈ L` and `0` when `v ∉ L`. -/
theorem sum_dualPointSet_latticeChar_eq_ite (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    [DecidablePred (· ∈ L)] (v : ι → ℤ) :
    ∑ z : L.dualPointSet, latticeChar z.1 v = if v ∈ L then (L.index : ℂ) else 0 := by
  classical
  let _ : Fintype ((ι → ℤ) ⧸ L) := AddSubgroup.fintypeQuotientOfFiniteIndex
  have hsum :
      ∑ z : L.dualPointSet, latticeChar z.1 v =
        ∑ ψ : AddChar ((ι → ℤ) ⧸ L) ℂ, ψ (QuotientAddGroup.mk v) := by
    refine Fintype.sum_equiv L.dualPointMulEquivAddChar.toEquiv
      (fun z ↦ latticeChar z.1 v) (fun ψ ↦ ψ (QuotientAddGroup.mk v)) fun z ↦ ?_
    exact (L.dualPointMulEquivAddChar_apply_mk z v).symm
  rw [hsum, AddChar.sum_apply_eq_ite]
  have hcard : Fintype.card ((ι → ℤ) ⧸ L) = L.index := by
    rw [← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]
  simp only [QuotientAddGroup.eq_zero_iff, hcard]

/-- Punctured dual-point orthogonality: for any `v ∉ L`, `∑ z : L.dualPointSet, latticeChar z.1 v`
vanishes. -/
theorem sum_dualPointSet_latticeChar_eq_zero_of_notMem (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    {v : ι → ℤ} (hv : v ∉ L) :
    ∑ z : L.dualPointSet, latticeChar z.1 v = 0 := by
  classical
  simp [sum_dualPointSet_latticeChar_eq_ite, hv]

/-- `Finset` form of dual-point orthogonality: for any `s : Finset (ι → ℂ)` whose carrier set
equals `L.dualPointSet`, `∑ z ∈ s, latticeChar z v = if v ∈ L then (L.index : ℂ) else 0`. -/
theorem sum_finset_latticeChar_eq_ite (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]
    [DecidablePred (· ∈ L)] {s : Finset (ι → ℂ)} (hs : (s : Set (ι → ℂ)) = L.dualPointSet)
    (v : ι → ℤ) :
    ∑ z ∈ s, latticeChar z v = if v ∈ L then (L.index : ℂ) else 0 := by
  let heqv : s ≃ L.dualPointSet := Equiv.subtypeEquivRight fun z ↦ by
    rw [← Finset.mem_coe, hs]
  rw [← Finset.sum_coe_sort s (fun z ↦ latticeChar z v),
    Fintype.sum_equiv heqv (fun z ↦ latticeChar z.1 v) (fun z ↦ latticeChar z.1 v) (fun _ ↦ rfl),
    sum_dualPointSet_latticeChar_eq_ite]

/-- Point separation outside `L`: if `[L.FiniteIndex]` and `v ∉ L`, there exists a dual point
`z ∈ L.dualPointSet` with `latticeChar z v ≠ 1`. -/
theorem exists_mem_dualPointSet_latticeChar_ne_one_of_notMem (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] {v : ι → ℤ} (hv : v ∉ L) :
    ∃ z ∈ L.dualPointSet, latticeChar z v ≠ 1 := by
  have _ : Finite ((ι → ℤ) ⧸ L) := L.finite_quotient_of_finiteIndex
  have hmk : (QuotientAddGroup.mk v : (ι → ℤ) ⧸ L) ≠ 0 := by
    simpa [QuotientAddGroup.eq_zero_iff] using hv
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hmk
  refine ⟨(L.dualPointMulEquivAddChar.symm ψ).1, (L.dualPointMulEquivAddChar.symm ψ).2, ?_⟩
  simpa using hψ

/-- Double-dual characterization for finite-index sublattices `L ≤ (ι → ℤ)`: `v ∈ L` if and only
if `latticeChar z v = 1` for every dual point `z ∈ L.dualPointSet`. -/
theorem mem_iff_forall_mem_dualPointSet_latticeChar_eq_one (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] (v : ι → ℤ) :
    v ∈ L ↔ ∀ z ∈ L.dualPointSet, latticeChar z v = 1 := by
  refine ⟨fun hv z hz ↦ hz v hv, fun h ↦ ?_⟩
  by_contra hv
  obtain ⟨z, hz, hne⟩ := exists_mem_dualPointSet_latticeChar_ne_one_of_notMem L hv
  exact hne (h z hz)

/-- Antitonicity of `AddSubgroup.dualPointSet`: `L₁ ≤ L₂` implies
`L₂.dualPointSet ⊆ L₁.dualPointSet`. -/
theorem dualPointSet_antitone {L₁ L₂ : AddSubgroup (ι → ℤ)} (hle : L₁ ≤ L₂) :
    L₂.dualPointSet ⊆ L₁.dualPointSet :=
  fun _ hz v hv ↦ hz v (hle hv)

/-- Galois inclusion reversal for `AddSubgroup.dualPointSet`: when `[L₁.FiniteIndex]`,
`L₁.dualPointSet ⊆ L₂.dualPointSet ↔ L₂ ≤ L₁`. -/
theorem dualPointSet_subset_dualPointSet_iff {L₁ L₂ : AddSubgroup (ι → ℤ)} [L₁.FiniteIndex] :
    L₁.dualPointSet ⊆ L₂.dualPointSet ↔ L₂ ≤ L₁ := by
  refine ⟨fun hsub v hv₂ ↦ ?_, dualPointSet_antitone⟩
  exact (L₁.mem_iff_forall_mem_dualPointSet_latticeChar_eq_one v).mpr
    fun z hz₁ ↦ hsub hz₁ v hv₂

/-- Dual point sets identify finite-index sublattices uniquely: when `[L₁.FiniteIndex]` and
`[L₂.FiniteIndex]`, `L₁.dualPointSet = L₂.dualPointSet ↔ L₁ = L₂`. -/
theorem dualPointSet_eq_dualPointSet_iff {L₁ L₂ : AddSubgroup (ι → ℤ)} [L₁.FiniteIndex]
    [L₂.FiniteIndex] :
    L₁.dualPointSet = L₂.dualPointSet ↔ L₁ = L₂ := by
  constructor
  · intro hEq
    exact le_antisymm
      (dualPointSet_subset_dualPointSet_iff.mp (le_of_eq hEq.symm))
      (dualPointSet_subset_dualPointSet_iff.mp (le_of_eq hEq))
  · rintro rfl
    rfl

/-- A vector `z` is a dual point of `L₁ ⊔ L₂` (with `[L₁.FiniteIndex]`) iff it is a dual point of
both `L₁` and `L₂`. -/
theorem isDualPoint_sup_iff (L₁ L₂ : AddSubgroup (ι → ℤ)) [L₁.FiniteIndex] (z : ι → ℂ) :
    (L₁ ⊔ L₂).IsDualPoint z ↔ L₁.IsDualPoint z ∧ L₂.IsDualPoint z := by
  refine ⟨fun h ↦ ⟨fun v hv ↦ h v (AddSubgroup.mem_sup_left hv),
    fun v hv ↦ h v (AddSubgroup.mem_sup_right hv)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ v hv
  rcases AddSubgroup.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
  rw [latticeChar_add h₁.apply_ne_zero, h₁ u hu, h₂ w hw, mul_one]

/-- The dual point set of `L₁ ⊔ L₂` (with `[L₁.FiniteIndex]`) is the intersection
`L₁.dualPointSet ∩ L₂.dualPointSet`. -/
@[simp]
theorem dualPointSet_sup (L₁ L₂ : AddSubgroup (ι → ℤ)) [L₁.FiniteIndex] :
    (L₁ ⊔ L₂).dualPointSet = L₁.dualPointSet ∩ L₂.dualPointSet := by
  ext z
  exact isDualPoint_sup_iff L₁ L₂ z

end OrthogonalityAndDuality

/-! ### Index-2 parity sublattice witnesses on `ℤ²` -/

section ParityWitnesses

/-- The index-`2` checkerboard (even coordinate-sum) sublattice of `Fin 2 → ℤ`:
`{(x₀, x₁) | 2 ∣ x₀ + x₁}`. -/
def evenSumSublattice : AddSubgroup (Fin 2 → ℤ) where
  carrier := {x : Fin 2 → ℤ | (2 : ℤ) ∣ x 0 + x 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hsum : (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1) := by ring
    simpa [hsum] using dvd_add hx hy
  neg_mem' {x} hx := by
    have hneg : (-x 0) + (-x 1) = -(x 0 + x 1) := by ring
    simpa [hneg] using dvd_neg.mpr hx

/-- Membership criterion for `AddSubgroup.evenSumSublattice`. -/
@[simp, grind =]
theorem mem_evenSumSublattice_iff {x : Fin 2 → ℤ} :
    x ∈ evenSumSublattice ↔ (2 : ℤ) ∣ x 0 + x 1 :=
  Iff.rfl

/-- The checkerboard sublattice `AddSubgroup.evenSumSublattice` has index `2` in `Fin 2 → ℤ`. -/
theorem index_evenSumSublattice : evenSumSublattice.index = 2 := by
  let f : (Fin 2 → ℤ) →+ ZMod 2 :=
    { toFun := fun x ↦ ((x 0 + x 1 : ℤ) : ZMod 2)
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply]
        push_cast
        ring }
  have hker : f.ker = evenSumSublattice := by
    ext x
    change ((x 0 + x 1 : ℤ) : ZMod 2) = 0 ↔ (2 : ℤ) ∣ x 0 + x 1
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hsurj : Function.Surjective f := by
    intro r
    rcases ZMod.intCast_surjective r with ⟨k, rfl⟩
    refine ⟨![k, 0], ?_⟩
    simp [f]
  have heqv : ((Fin 2 → ℤ) ⧸ evenSumSublattice) ≃+ ZMod 2 :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)
  rw [AddSubgroup.index_eq_card, Nat.card_congr heqv.toEquiv, Nat.card_zmod]

/-- `evenSumSublattice` has finite index. -/
theorem finiteIndex_evenSumSublattice : evenSumSublattice.FiniteIndex :=
  ⟨by rw [index_evenSumSublattice]; exact two_ne_zero⟩

/-- Positive witness: `(-1, -1)` is a dual point of `AddSubgroup.evenSumSublattice`. -/
theorem neg_one_mem_dualPointSet_evenSumSublattice :
    (![(-1 : ℂ), -1] : Fin 2 → ℂ) ∈ evenSumSublattice.dualPointSet := by
  intro v hv
  obtain ⟨k, hk⟩ := mem_evenSumSublattice_iff.mp hv
  rw [latticeChar_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    hk, zpow_mul]
  norm_num

/-- Negative witness: `(1, -1)` is not a dual point of `AddSubgroup.evenSumSublattice`, failing on
`(1, 1) ∈ evenSumSublattice`. -/
theorem one_neg_one_notMem_dualPointSet_evenSumSublattice :
    (![(1 : ℂ), -1] : Fin 2 → ℂ) ∉ evenSumSublattice.dualPointSet := by
  intro hz
  have h11 : (![(1 : ℤ), 1] : Fin 2 → ℤ) ∈ evenSumSublattice := by
    simp [mem_evenSumSublattice_iff]
  have heval := hz _ h11
  rw [latticeChar_def, Fin.prod_univ_two] at heval
  norm_num at heval

/-- Separation witness: `Pi.single 0 1` lies outside `AddSubgroup.evenSumSublattice`, and the
dual point `(-1, -1)` separates it from `1`. -/
theorem piSingle_zero_one_notMem_evenSumSublattice :
    Pi.single (0 : Fin 2) (1 : ℤ) ∉ evenSumSublattice ∧
      latticeChar (![(-1 : ℂ), -1] : Fin 2 → ℂ) (Pi.single (0 : Fin 2) (1 : ℤ)) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · simp [mem_evenSumSublattice_iff]
  · rw [latticeChar_single_one]
    norm_num

end ParityWitnesses

end AddSubgroup
