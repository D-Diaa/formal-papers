module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moonen's Unitary PEL Formal-Torus Matrix Isomorphism on `GU(r, s)`

This module develops the formal-torus coordinate structure of ordinary Serre-Tate deformation
spaces for unitary PEL Shimura data of indefinite signature `(r, s)` at an odd split prime `p`,
following Ben Moonen (*Ann. Sci. Éc. Norm. Supér.* (4) 37 (2004), 223-269, Theorem 3.2.4 and
Section 4.3) and Nicholas M. Katz (*Lecture Notes in Math.* 868 (1981), 138-202).

At an odd prime `p ≥ 3` splitting as `p 𝒪_K = 𝔲 · 𝔲^c` in an imaginary quadratic field `K`, the
ordinary physical Tate lattice splits into `(Fin r → ℤ) × (Fin s → ℤ)` and the dual Tate lattice
into `(Fin s → ℤ) × (Fin r → ℤ)`. Compatibility with `𝒪_K`-endomorphisms forces both diagonal
blocks of an ambient `(r + s) × (r + s)` Serre-Tate pairing to equal `1`, while unitary
polarization symmetry identifies the lower-left `s × r` block with the transpose (or unimodularly
twisted transpose) of the upper-right `r × s` block. Thus PEL Serre-Tate pairings correspond
canonically to unconstrained `r × s` matrices of formal-torus units, universally parameterized over
`MvPowerSeries (Fin r × Fin s) W` by `1 + X (i, j)`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AlgebraicGeometry.AbelianVarieties.PelTorusMatrix

/-! ### 1. Indefinite Unitary PEL Signatures and Split-Prime Tate Lattices -/

/-- Arithmetic invariants `(r, s, p, m)` of a unitary PEL datum at a split prime `primeBase`. -/
structure UnitaryPelSig where
  /-- Rank `r` of the `𝔲`-idempotent eigenspace on the physical Tate module. -/
  posRank : ℕ
  /-- Rank `s` of the `𝔲^c`-idempotent eigenspace on the physical Tate module. -/
  negRank : ℕ
  /-- Rational prime `p` splitting in the imaginary quadratic reflex field. -/
  primeBase : ℕ
  /-- Torsion exponent `m` for finite Artin level `p ^ m`. -/
  levelExp : ℕ
@[scoped ext]
theorem unitaryPelSig_ext {S₁ S₂ : UnitaryPelSig} (hr : S₁.posRank = S₂.posRank)
    (hs : S₁.negRank = S₂.negRank) (hp : S₁.primeBase = S₂.primeBase)
    (hm : S₁.levelExp = S₂.levelExp) : S₁ = S₂ := by
  rcases S₁ with ⟨_, _, _, _⟩
  rcases S₂ with ⟨_, _, _, _⟩
  congr
/-- Ambient abelian variety dimension `g = r + s` of a unitary PEL signature. -/
def pelAbelianDim (S : UnitaryPelSig) : ℕ := S.posRank + S.negRank
/-- Formal Serre-Tate PEL torus rank `r * s` of a unitary PEL signature `(r, s)`. -/
def pelTorusRank (S : UnitaryPelSig) : ℕ := S.posRank * S.negRank
/-- Unconstrained ambient Serre-Tate torus rank `(r + s) ^ 2` prior to PEL relations. -/
def pelAmbientRank (S : UnitaryPelSig) : ℕ := (S.posRank + S.negRank) ^ 2
/-- Codimension `r ^ 2 + r * s + s ^ 2` excised from `(r + s) ^ 2` by PEL relations. -/
def pelEndoCodim (S : UnitaryPelSig) : ℕ :=
  S.posRank ^ 2 + S.posRank * S.negRank + S.negRank ^ 2
/-- Finite Artin torsion modulus `p ^ m` associated with a unitary PEL signature. -/
def pelModulus (S : UnitaryPelSig) : ℕ := S.primeBase ^ S.levelExp
/-- Indefinite unitary PEL signature condition `2 ≤ r`, `2 ≤ s` at an odd prime `p ≥ 3`. -/
def IsIndefSig (S : UnitaryPelSig) : Prop :=
  2 ≤ S.posRank ∧ 2 ≤ S.negRank ∧ Nat.Prime S.primeBase ∧ 3 ≤ S.primeBase
@[scoped simp]
theorem card_torusIdx_eq (S : UnitaryPelSig) :
    Fintype.card (Fin S.posRank × Fin S.negRank) = pelTorusRank S := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pelTorusRank]
@[scoped simp]
theorem card_tateIdx_eq (S : UnitaryPelSig) :
    Fintype.card (Fin S.posRank ⊕ Fin S.negRank) = pelAbelianDim S := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pelAbelianDim]
theorem pelAbelianDim_ge_four {S : UnitaryPelSig} (hS : IsIndefSig S) : 4 ≤ pelAbelianDim S := by
  rcases hS with ⟨hr, hs, -, -⟩
  rw [pelAbelianDim]
  omega
theorem pelTorusRank_ge_four {S : UnitaryPelSig} (hS : IsIndefSig S) : 4 ≤ pelTorusRank S := by
  rcases hS with ⟨hr, hs, -, -⟩
  rw [pelTorusRank]
  nlinarith
theorem pelAmbientRank_decomp (S : UnitaryPelSig) :
    pelAmbientRank S = pelTorusRank S + pelEndoCodim S := by
  rw [pelAmbientRank, pelTorusRank, pelEndoCodim]
  ring
theorem pelTorusRank_le_ambient (S : UnitaryPelSig) : pelTorusRank S ≤ pelAmbientRank S := by
  rw [pelAmbientRank_decomp]
  exact Nat.le_add_right (pelTorusRank S) (pelEndoCodim S)
theorem pelEndoCodim_eq_sub (S : UnitaryPelSig) :
    pelEndoCodim S = pelAmbientRank S - pelTorusRank S := by
  rw [pelAmbientRank_decomp, Nat.add_sub_cancel_left]
theorem pelEndoCodim_ge_three {S : UnitaryPelSig} (hr : 1 ≤ S.posRank) (hs : 1 ≤ S.negRank) :
    3 ≤ pelEndoCodim S := by
  rw [pelEndoCodim]
  nlinarith
theorem pelTorusRank_lt_ambient {S : UnitaryPelSig} (hr : 1 ≤ S.posRank) (hs : 1 ≤ S.negRank) :
    pelTorusRank S < pelAmbientRank S := by
  have hge : 3 ≤ pelEndoCodim S := pelEndoCodim_ge_three hr hs
  rw [pelAmbientRank_decomp]
  omega
private theorem odd_prime_of_ge_three {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd
theorem odd_pelModulus {S : UnitaryPelSig} (hS : IsIndefSig S) : Odd (pelModulus S) := by
  rcases hS with ⟨-, -, hp, hp3⟩
  rw [pelModulus]
  exact Odd.pow (odd_prime_of_ge_three hp hp3)
theorem isUnit_two_pelModulus {S : UnitaryPelSig} (hS : IsIndefSig S) :
    IsUnit (2 : ZMod (pelModulus S)) := by
  have hodd : Odd (pelModulus S) := odd_pelModulus hS
  have hcop : Nat.Coprime 2 (pelModulus S) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hdvd => by
      rcases hodd with ⟨k, hk⟩
      omega)
  exact (ZMod.isUnit_iff_coprime 2 (pelModulus S)).mpr hcop

/-- Split-prime `𝒪_K`-action of `(c_+, c_-) ∈ ℤ × ℤ` on `(Fin r → ℤ) × (Fin s → ℤ)`. -/
def splitAct {r s : ℕ} (c : ℤ × ℤ) (x : (Fin r → ℤ) × (Fin s → ℤ)) :
    (Fin r → ℤ) × (Fin s → ℤ) := (c.1 • x.1, c.2 • x.2)
/-- Rosati-conjugate split-prime `𝒪_K`-action swapping `(c_+, c_-) ↦ (c_-, c_+)`. -/
def rosatiAct {r s : ℕ} (c : ℤ × ℤ) (y : (Fin r → ℤ) × (Fin s → ℤ)) :
    (Fin r → ℤ) × (Fin s → ℤ) := (c.2 • y.1, c.1 • y.2)
/-- Canonical Cartier/Rosati duality swap on the split dual Tate lattice
`(Fin s → ℤ) × (Fin r → ℤ) ≃+ (Fin r → ℤ) × (Fin s → ℤ)`. -/
def dualTateSwap (r s : ℕ) :
    ((Fin s → ℤ) × (Fin r → ℤ)) ≃+ ((Fin r → ℤ) × (Fin s → ℤ)) := AddEquiv.prodComm

@[scoped simp]
theorem splitAct_idemp_orthog {r s : ℕ} (x : (Fin r → ℤ) × (Fin s → ℤ)) :
    splitAct (1, 0) (splitAct (0, 1) x) = 0 :=
  Prod.ext (by simp [splitAct]) (by simp [splitAct])
theorem splitAct_decomp {r s : ℕ} (x : (Fin r → ℤ) × (Fin s → ℤ)) :
    splitAct (1, 0) x + splitAct (0, 1) x = x :=
  Prod.ext (by simp [splitAct]) (by simp [splitAct])
theorem dualTateSwap_covariant {r s : ℕ} (c : ℤ × ℤ) (w : (Fin s → ℤ) × (Fin r → ℤ)) :
    dualTateSwap r s (splitAct c w) = rosatiAct c (dualTateSwap r s w) := rfl

/-! ### 2. Ambient `(r + s) × (r + s)` Block Serre-Tate Pairings and Moonen's Equivalence -/

/-- Multiplicative identity matrix of formal-torus units with all entries equal to `1`. -/
def unitOneMat (m n : Type*) (R : Type*) [CommRing R] : Matrix m n Rˣ := Matrix.of fun _ _ => 1
/-- Entrywise (Hadamard) product of two `m × n` matrices of units in `Rˣ`. -/
def hadamardUnits {m n : Type*} {R : Type*} [CommRing R] (M N : Matrix m n Rˣ) : Matrix m n Rˣ :=
  Matrix.of fun i j => M i j * N i j
/-- Entrywise multiplicative inverse of an `m × n` matrix of units in `Rˣ`. -/
def invUnitsMat {m n : Type*} {R : Type*} [CommRing R] (M : Matrix m n Rˣ) : Matrix m n Rˣ :=
  Matrix.of fun i j => (M i j)⁻¹

@[scoped simp]
theorem unitOneMat_apply (m n : Type*) (R : Type*) [CommRing R] (i : m) (j : n) :
    unitOneMat m n R i j = 1 := rfl
@[scoped simp]
theorem hadamardUnits_apply {m n : Type*} {R : Type*} [CommRing R]
    (M N : Matrix m n Rˣ) (i : m) (j : n) : hadamardUnits M N i j = M i j * N i j := rfl
@[scoped simp]
theorem invUnitsMat_apply {m n : Type*} {R : Type*} [CommRing R]
    (M : Matrix m n Rˣ) (i : m) (j : n) : invUnitsMat M i j = (M i j)⁻¹ := rfl

/-- Four-block representation `(A_{++}, A_{+-}, A_{-+}, A_{--})` of an ambient `(r + s) × (r + s)`
Serre-Tate pairing with values in `Rˣ` on a split Tate lattice of signature `(r, s)`. -/
structure PelBlockPair (r s : ℕ) (R : Type*) [CommRing R] where
  /-- Upper-left `r × r` diagonal block `A_{++}` on `(T_+, λ(T_+))`. -/
  blockPP : Matrix (Fin r) (Fin r) Rˣ
  /-- Upper-right `r × s` off-diagonal block `A_{+-}` on `(T_+, λ(T_-))`. -/
  blockPM : Matrix (Fin r) (Fin s) Rˣ
  /-- Lower-left `s × r` off-diagonal block `A_{-+}` on `(T_-, λ(T_+))`. -/
  blockMP : Matrix (Fin s) (Fin r) Rˣ
  /-- Lower-right `s × s` diagonal block `A_{--}` on `(T_-, λ(T_-))`. -/
  blockMM : Matrix (Fin s) (Fin s) Rˣ

@[scoped ext]
theorem pelBlockPair_ext {r s : ℕ} {R : Type*} [CommRing R] {B₁ B₂ : PelBlockPair r s R}
    (hPP : B₁.blockPP = B₂.blockPP) (hPM : B₁.blockPM = B₂.blockPM)
    (hMP : B₁.blockMP = B₂.blockMP) (hMM : B₁.blockMM = B₂.blockMM) : B₁ = B₂ := by
  rcases B₁ with ⟨_, _, _, _⟩
  rcases B₂ with ⟨_, _, _, _⟩
  congr
/-- Canonical trivial (CM lift) Serre-Tate block pairing with all four blocks equal to `1`. -/
def unitOnePair (r s : ℕ) (R : Type*) [CommRing R] : PelBlockPair r s R :=
  ⟨unitOneMat (Fin r) (Fin r) R, unitOneMat (Fin r) (Fin s) R,
    unitOneMat (Fin s) (Fin r) R, unitOneMat (Fin s) (Fin s) R⟩
/-- Entrywise commutative group structure on four-block Serre-Tate pairings. -/
scoped instance instCommGroupPelBlockPair {r s : ℕ} {R : Type*} [CommRing R] :
    CommGroup (PelBlockPair r s R) where
  mul B₁ B₂ := ⟨hadamardUnits B₁.blockPP B₂.blockPP, hadamardUnits B₁.blockPM B₂.blockPM,
    hadamardUnits B₁.blockMP B₂.blockMP, hadamardUnits B₁.blockMM B₂.blockMM⟩
  one := unitOnePair r s R
  inv B := ⟨invUnitsMat B.blockPP, invUnitsMat B.blockPM,
    invUnitsMat B.blockMP, invUnitsMat B.blockMM⟩
  mul_assoc A B C := pelBlockPair_ext
    (Matrix.ext fun _ _ => mul_assoc _ _ _) (Matrix.ext fun _ _ => mul_assoc _ _ _)
    (Matrix.ext fun _ _ => mul_assoc _ _ _) (Matrix.ext fun _ _ => mul_assoc _ _ _)
  one_mul B := pelBlockPair_ext
    (Matrix.ext fun _ _ => one_mul _) (Matrix.ext fun _ _ => one_mul _)
    (Matrix.ext fun _ _ => one_mul _) (Matrix.ext fun _ _ => one_mul _)
  mul_one B := pelBlockPair_ext
    (Matrix.ext fun _ _ => mul_one _) (Matrix.ext fun _ _ => mul_one _)
    (Matrix.ext fun _ _ => mul_one _) (Matrix.ext fun _ _ => mul_one _)
  inv_mul_cancel B := pelBlockPair_ext
    (Matrix.ext fun i j => inv_mul_cancel (B.blockPP i j))
    (Matrix.ext fun i j => inv_mul_cancel (B.blockPM i j))
    (Matrix.ext fun i j => inv_mul_cancel (B.blockMP i j))
    (Matrix.ext fun i j => inv_mul_cancel (B.blockMM i j))
  mul_comm A B := pelBlockPair_ext
    (Matrix.ext fun _ _ => mul_comm _ _) (Matrix.ext fun _ _ => mul_comm _ _)
    (Matrix.ext fun _ _ => mul_comm _ _) (Matrix.ext fun _ _ => mul_comm _ _)

/-- Assembly of a four-block Serre-Tate pairing into a `(Fin r ⊕ Fin s)` ambient unit matrix. -/
def toAmbientMat {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) Rˣ :=
  Matrix.fromBlocks B.blockPP B.blockPM B.blockMP B.blockMM
/-- Extraction of the four split Serre-Tate blocks from an ambient `(Fin r ⊕ Fin s)` unit matrix. -/
def ofAmbientMat {r s : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) Rˣ) : PelBlockPair r s R :=
  ⟨A.toBlocks₁₁, A.toBlocks₁₂, A.toBlocks₂₁, A.toBlocks₂₂⟩
/-- Canonical bijection between `PelBlockPair r s R` and ambient `(Fin r ⊕ Fin s)` unit matrices. -/
def ambientMatEquiv (r s : ℕ) (R : Type*) [CommRing R] :
    PelBlockPair r s R ≃ Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) Rˣ where
  toFun := toAmbientMat
  invFun := ofAmbientMat
  left_inv B := by
    cases B
    rfl
  right_inv A := Matrix.fromBlocks_toBlocks A
@[scoped simp]
theorem ambientMatEquiv_apply {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R) :
    ambientMatEquiv r s R B = toAmbientMat B := rfl
@[scoped simp]
theorem ambientMatEquiv_symm {r s : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) Rˣ) :
    (ambientMatEquiv r s R).symm A = ofAmbientMat A := rfl
theorem card_ambientEntries_eq (S : UnitaryPelSig) :
    Fintype.card ((Fin S.posRank ⊕ Fin S.negRank) × (Fin S.posRank ⊕ Fin S.negRank)) =
      pelAmbientRank S := by
  rw [Fintype.card_prod, card_tateIdx_eq, pelAbelianDim, pelAmbientRank, sq]

private theorem prod_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    (u : G) (f : ι → ℤ) : (∏ i : ι, u ^ (f i)) = u ^ (∑ i : ι, f i) := by
  have h : ∀ s : Finset ι, (∏ i ∈ s, u ^ (f i)) = u ^ (∑ i ∈ s, f i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
  exact h Finset.univ
private theorem prod_single_single {G : Type*} [CommGroup G] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) G) (a : Fin m) (b : Fin n) :
    (∏ i : Fin m, ∏ j : Fin n,
      (M i j) ^ ((Pi.single a (1 : ℤ) : Fin m → ℤ) i *
        (Pi.single b (1 : ℤ) : Fin n → ℤ) j)) = M a b := by
  rw [Finset.prod_eq_single a]
  · rw [Finset.prod_eq_single b]
    · simp
    · exact fun j _ hj => by simp [Pi.single_eq_of_ne hj]
    · exact fun hb => False.elim (hb (Finset.mem_univ b))
  · exact fun i _ hi => Finset.prod_eq_one fun j _ => by simp [Pi.single_eq_of_ne hi]
  · exact fun ha => False.elim (ha (Finset.mem_univ a))
private theorem prod_transpose_swap {G : Type*} [CommGroup G] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) G) (u : Fin n → ℤ) (v : Fin m → ℤ) :
    (∏ i : Fin n, ∏ j : Fin m, (M j i) ^ (u i * v j)) =
      ∏ j : Fin m, ∏ i : Fin n, (M j i) ^ (v j * u i) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm (u i) (v j)]
/-- Multiplicative `ℤ`-bilinear Serre-Tate pairing on `((Fin r → ℤ) × (Fin s → ℤ))` induced by a
four-block unit matrix `B : PelBlockPair r s R`. -/
def evalBlockPair {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (x y : (Fin r → ℤ) × (Fin s → ℤ)) : Rˣ :=
  (∏ i : Fin r, ∏ j : Fin r, (B.blockPP i j) ^ (x.1 i * y.1 j)) *
  (∏ i : Fin r, ∏ j : Fin s, (B.blockPM i j) ^ (x.1 i * y.2 j)) *
  (∏ i : Fin s, ∏ j : Fin r, (B.blockMP i j) ^ (x.2 i * y.1 j)) *
  (∏ i : Fin s, ∏ j : Fin s, (B.blockMM i j) ^ (x.2 i * y.2 j))
/-- Unpolarized Serre-Tate pairing between `(Fin r → ℤ) × (Fin s → ℤ)` and the conjugate-ordered
dual Tate lattice `(Fin s → ℤ) × (Fin r → ℤ)`. -/
def evalDualTate {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R)
    (x : (Fin r → ℤ) × (Fin s → ℤ)) (w : (Fin s → ℤ) × (Fin r → ℤ)) : Rˣ :=
  evalBlockPair B x (dualTateSwap r s w)
@[scoped simp]
theorem evalBlockPair_zero_left {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (y : (Fin r → ℤ) × (Fin s → ℤ)) : evalBlockPair B 0 y = 1 := by
  simp [evalBlockPair]
@[scoped simp]
theorem evalBlockPair_zero_right {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (x : (Fin r → ℤ) × (Fin s → ℤ)) : evalBlockPair B x 0 = 1 := by
  simp [evalBlockPair]
private theorem prod_zpow_add_left {G : Type*} [CommGroup G] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) G) (u₁ u₂ : Fin m → ℤ) (v : Fin n → ℤ) :
    (∏ i : Fin m, ∏ j : Fin n, (M i j) ^ ((u₁ i + u₂ i) * v j)) =
      (∏ i : Fin m, ∏ j : Fin n, (M i j) ^ (u₁ i * v j)) *
      (∏ i : Fin m, ∏ j : Fin n, (M i j) ^ (u₂ i * v j)) := by
  simp only [add_mul, zpow_add, Finset.prod_mul_distrib]
private theorem prod_zpow_add_right {G : Type*} [CommGroup G] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) G) (u : Fin m → ℤ) (v₁ v₂ : Fin n → ℤ) :
    (∏ i : Fin m, ∏ j : Fin n, (M i j) ^ (u i * (v₁ j + v₂ j))) =
      (∏ i : Fin m, ∏ j : Fin n, (M i j) ^ (u i * v₁ j)) *
      (∏ i : Fin m, ∏ j : Fin n, (M i j) ^ (u i * v₂ j)) := by
  simp only [mul_add, zpow_add, Finset.prod_mul_distrib]
theorem evalBlockPair_add_left {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (x₁ x₂ y : (Fin r → ℤ) × (Fin s → ℤ)) :
    evalBlockPair B (x₁ + x₂) y = evalBlockPair B x₁ y * evalBlockPair B x₂ y := by
  dsimp only [evalBlockPair, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [prod_zpow_add_left B.blockPP, prod_zpow_add_left B.blockPM,
    prod_zpow_add_left B.blockMP, prod_zpow_add_left B.blockMM]
  ac_rfl
theorem evalBlockPair_add_right {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (x y₁ y₂ : (Fin r → ℤ) × (Fin s → ℤ)) :
    evalBlockPair B x (y₁ + y₂) = evalBlockPair B x y₁ * evalBlockPair B x y₂ := by
  dsimp only [evalBlockPair, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [prod_zpow_add_right B.blockPP, prod_zpow_add_right B.blockPM,
    prod_zpow_add_right B.blockMP, prod_zpow_add_right B.blockMM]
  ac_rfl
theorem evalBlockPair_basis_pp {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (i j : Fin r) :
    evalBlockPair B (Pi.single i 1, 0) (Pi.single j 1, 0) = B.blockPP i j := by
  simp [evalBlockPair, prod_single_single B.blockPP i j]
theorem evalBlockPair_basis_pm {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (i : Fin r) (j : Fin s) :
    evalBlockPair B (Pi.single i 1, 0) (0, Pi.single j 1) = B.blockPM i j := by
  simp [evalBlockPair, prod_single_single B.blockPM i j]
theorem evalBlockPair_basis_mp {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (i : Fin s) (j : Fin r) :
    evalBlockPair B (0, Pi.single i 1) (Pi.single j 1, 0) = B.blockMP i j := by
  simp [evalBlockPair, prod_single_single B.blockMP i j]
theorem evalBlockPair_basis_mm {r s : ℕ} {R : Type*} [CommRing R]
    (B : PelBlockPair r s R) (i j : Fin s) :
    evalBlockPair B (0, Pi.single i 1) (0, Pi.single j 1) = B.blockMM i j := by
  simp [evalBlockPair, prod_single_single B.blockMM i j]
theorem evalBlockPair_inj {r s : ℕ} {R : Type*} [CommRing R] {B₁ B₂ : PelBlockPair r s R}
    (h : ∀ x y : (Fin r → ℤ) × (Fin s → ℤ), evalBlockPair B₁ x y = evalBlockPair B₂ x y) :
    B₁ = B₂ := by
  refine pelBlockPair_ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
    (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
  · rw [← evalBlockPair_basis_pp B₁ i j, ← evalBlockPair_basis_pp B₂ i j, h]
  · rw [← evalBlockPair_basis_pm B₁ i j, ← evalBlockPair_basis_pm B₂ i j, h]
  · rw [← evalBlockPair_basis_mp B₁ i j, ← evalBlockPair_basis_mp B₂ i j, h]
  · rw [← evalBlockPair_basis_mm B₁ i j, ← evalBlockPair_basis_mm B₂ i j, h]
/-- Intrinsic `𝒪_K`-split endomorphism compatibility: every split scalar `c ∈ ℤ × ℤ` is adjoint to
its Rosati conjugate `rosatiAct c` under `evalBlockPair B`. -/
def IsSplitLinear {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R) : Prop :=
  ∀ (c : ℤ × ℤ) (x y : (Fin r → ℤ) × (Fin s → ℤ)),
    evalBlockPair B (splitAct c x) y = evalBlockPair B x (rosatiAct c y)
/-- Intrinsic principal unitary polarization symmetry of a Serre-Tate block pairing. -/
def IsPolSymmetric {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R) : Prop :=
  ∀ x y : (Fin r → ℤ) × (Fin s → ℤ), evalBlockPair B x y = evalBlockPair B y x
/-- Admissibility of a unitary PEL Serre-Tate block pairing (Moonen Theorem 3.2.4 / Section 4.3). -/
def IsPelPaired {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R) : Prop :=
  IsSplitLinear B ∧ IsPolSymmetric B
theorem isSplitLinear_dualTate_eq {r s : ℕ} {R : Type*} [CommRing R] {B : PelBlockPair r s R}
    (hB : IsSplitLinear B) (c : ℤ × ℤ) (x : (Fin r → ℤ) × (Fin s → ℤ))
    (w : (Fin s → ℤ) × (Fin r → ℤ)) :
    evalDualTate B (splitAct c x) w = evalDualTate B x (splitAct c w) := by
  rw [evalDualTate, evalDualTate, dualTateSwap_covariant]
  exact hB c x (dualTateSwap r s w)
/-- **Moonen's `𝒪_K`-Linear Diagonal Vanishing Theorem**: `IsSplitLinear B` holds if and only if
both diagonal blocks `B.blockPP` (`r × r`) and `B.blockMM` (`s × s`) are identically `1`. -/
theorem isSplitLinear_iff_diag_one {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R) :
    IsSplitLinear B ↔
      B.blockPP = unitOneMat (Fin r) (Fin r) R ∧ B.blockMM = unitOneMat (Fin s) (Fin s) R := by
  constructor
  · intro hlin
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · have h1 := hlin (1, 0) (Pi.single i 1, 0) (Pi.single j 1, 0)
      have hl : splitAct (1, 0) ((Pi.single i (1 : ℤ) : Fin r → ℤ), (0 : Fin s → ℤ)) =
          (Pi.single i 1, 0) := Prod.ext (by simp [splitAct]) (by simp [splitAct])
      have hr : rosatiAct (1, 0) ((Pi.single j (1 : ℤ) : Fin r → ℤ), (0 : Fin s → ℤ)) = 0 :=
        Prod.ext (by simp [rosatiAct]) (by simp [rosatiAct])
      rw [hl, hr, evalBlockPair_basis_pp, evalBlockPair_zero_right] at h1
      exact h1
    · have h2 := hlin (0, 1) (0, Pi.single i 1) (0, Pi.single j 1)
      have hl : splitAct (0, 1) ((0 : Fin r → ℤ), (Pi.single i (1 : ℤ) : Fin s → ℤ)) =
          (0, Pi.single i 1) := Prod.ext (by simp [splitAct]) (by simp [splitAct])
      have hr : rosatiAct (0, 1) ((0 : Fin r → ℤ), (Pi.single j (1 : ℤ) : Fin s → ℤ)) = 0 :=
        Prod.ext (by simp [rosatiAct]) (by simp [rosatiAct])
      rw [hl, hr, evalBlockPair_basis_mm, evalBlockPair_zero_right] at h2
      exact h2
  · rintro ⟨hPP, hMM⟩ c x y
    dsimp only [evalBlockPair, splitAct, rosatiAct, Pi.smul_apply, smul_eq_mul]
    rw [hPP, hMM]
    simp only [unitOneMat_apply, one_zpow, Finset.prod_const_one, one_mul, mul_one]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      congr 1
      ring
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      congr 1
      ring
/-- **Moonen's Polarized Block Characterization**: `IsPelPaired B` holds if and only if
`B.blockPP = 1`, `B.blockMM = 1`, and `B.blockMP = B.blockPM.transpose`. -/
theorem isPelPaired_iff_blocks {r s : ℕ} {R : Type*} [CommRing R] (B : PelBlockPair r s R) :
    IsPelPaired B ↔
      B.blockPP = unitOneMat (Fin r) (Fin r) R ∧
      B.blockMM = unitOneMat (Fin s) (Fin s) R ∧
      B.blockMP = B.blockPM.transpose := by
  constructor
  · rintro ⟨hlin, hsym⟩
    rcases (isSplitLinear_iff_diag_one B).mp hlin with ⟨hPP, hMM⟩
    refine ⟨hPP, hMM, Matrix.ext fun i j => ?_⟩
    have hmp := hsym (0, Pi.single i 1) (Pi.single j 1, 0)
    rw [evalBlockPair_basis_mp, evalBlockPair_basis_pm] at hmp
    exact hmp
  · rintro ⟨hPP, hMM, hMP⟩
    refine ⟨(isSplitLinear_iff_diag_one B).mpr ⟨hPP, hMM⟩, fun x y => ?_⟩
    dsimp only [evalBlockPair]
    rw [hPP, hMM, hMP]
    simp only [unitOneMat_apply, one_zpow, Finset.prod_const_one, one_mul, mul_one,
      Matrix.transpose_apply]
    rw [prod_transpose_swap B.blockPM x.2 y.1, prod_transpose_swap B.blockPM y.2 x.1, mul_comm]
/-- Canonical lift of an unconstrained `r × s` unit matrix `M` to `(1, M, Mᵀ, 1)`. -/
def pelPairOf {r s : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin r) (Fin s) Rˣ) :
    PelBlockPair r s R :=
  ⟨unitOneMat (Fin r) (Fin r) R, M, M.transpose, unitOneMat (Fin s) (Fin s) R⟩
@[scoped simp]
theorem pelPairOf_blockPM {r s : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin r) (Fin s) Rˣ) :
    (pelPairOf M).blockPM = M := rfl
@[scoped simp]
theorem pelPairOf_blockMP {r s : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin r) (Fin s) Rˣ) :
    (pelPairOf M).blockMP = M.transpose := rfl
theorem isSplitLinear_pelPairOf {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) : IsSplitLinear (pelPairOf M) :=
  (isSplitLinear_iff_diag_one (pelPairOf M)).mpr ⟨rfl, rfl⟩
theorem isPolSymmetric_pelPairOf {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) : IsPolSymmetric (pelPairOf M) :=
  ((isPelPaired_iff_blocks (pelPairOf M)).mpr ⟨rfl, rfl, rfl⟩).2
theorem isPelPaired_pelPairOf {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) : IsPelPaired (pelPairOf M) :=
  (isPelPaired_iff_blocks (pelPairOf M)).mpr ⟨rfl, rfl, rfl⟩
theorem pelPairOf_unitOneMat (r s : ℕ) (R : Type*) [CommRing R] :
    pelPairOf (unitOneMat (Fin r) (Fin s) R) = unitOnePair r s R :=
  pelBlockPair_ext rfl rfl (Matrix.ext fun _ _ => rfl) rfl
theorem pelPairOf_hadamard {r s : ℕ} {R : Type*} [CommRing R] (M N : Matrix (Fin r) (Fin s) Rˣ) :
    pelPairOf (hadamardUnits M N) = pelPairOf M * pelPairOf N :=
  pelBlockPair_ext
    (Matrix.ext fun _ _ => (one_mul 1).symm) rfl
    (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => (one_mul 1).symm)
/-- Commutative group structure on admissible unitary PEL Serre-Tate pairings. -/
scoped instance instCommGroupPelSubtype {r s : ℕ} {R : Type*} [CommRing R] :
    CommGroup {B : PelBlockPair r s R // IsPelPaired B} where
  mul P Q := ⟨P.1 * Q.1, by
    rcases (isPelPaired_iff_blocks P.1).mp P.2 with ⟨hPP1, hMM1, hMP1⟩
    rcases (isPelPaired_iff_blocks Q.1).mp Q.2 with ⟨hPP2, hMM2, hMP2⟩
    rw [isPelPaired_iff_blocks]
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · change P.1.blockPP i j * Q.1.blockPP i j = 1
      rw [hPP1, hPP2, unitOneMat_apply, mul_one]
    · change P.1.blockMM i j * Q.1.blockMM i j = 1
      rw [hMM1, hMM2, unitOneMat_apply, mul_one]
    · change P.1.blockMP i j * Q.1.blockMP i j = P.1.blockPM j i * Q.1.blockPM j i
      rw [hMP1, hMP2]
      rfl⟩
  one := ⟨unitOnePair r s R, by
    rw [← pelPairOf_unitOneMat]
    exact isPelPaired_pelPairOf _⟩
  inv P := ⟨P.1⁻¹, by
    rcases (isPelPaired_iff_blocks P.1).mp P.2 with ⟨hPP, hMM, hMP⟩
    rw [isPelPaired_iff_blocks]
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · change (P.1.blockPP i j)⁻¹ = 1
      rw [hPP, unitOneMat_apply, inv_one]
    · change (P.1.blockMM i j)⁻¹ = 1
      rw [hMM, unitOneMat_apply, inv_one]
    · change (P.1.blockMP i j)⁻¹ = (P.1.blockPM j i)⁻¹
      rw [hMP]
      rfl⟩
  mul_assoc P Q S := Subtype.ext (mul_assoc P.1 Q.1 S.1)
  one_mul P := Subtype.ext (one_mul P.1)
  mul_one P := Subtype.ext (mul_one P.1)
  inv_mul_cancel P := Subtype.ext (inv_mul_cancel P.1)
  mul_comm P Q := Subtype.ext (mul_comm P.1 Q.1)

/-- **Moonen's Multiplicative Formal-Torus Group Isomorphism** (Moonen 2004, Theorem 3.2.4):
admissible PEL Serre-Tate pairings on the split rank-`(r + s)` Tate lattice are multiplicatively
isomorphic to unconstrained `Fin r → Fin s → Rˣ` formal-torus unit families. -/
def moonenMulEquiv (r s : ℕ) (R : Type*) [CommRing R] :
    {B : PelBlockPair r s R // IsPelPaired B} ≃* (Fin r → Fin s → Rˣ) where
  toFun P i j := P.1.blockPM i j
  invFun f := ⟨pelPairOf (Matrix.of f), isPelPaired_pelPairOf (Matrix.of f)⟩
  left_inv P := by
    apply Subtype.ext
    rcases (isPelPaired_iff_blocks P.1).mp P.2 with ⟨hPP, hMM, hMP⟩
    exact pelBlockPair_ext hPP.symm rfl hMP.symm hMM.symm
  right_inv _ := rfl
  map_mul' _ _ := rfl
/-- **Moonen's Matrix Formal-Torus Equivalence** (`moonenMatrixEquiv`): canonical bijection between
admissible `(r + s) × (r + s)` PEL Serre-Tate block pairings and unconstrained `r × s` matrices of
formal-torus units `Matrix (Fin r) (Fin s) Rˣ`. -/
def moonenMatrixEquiv (r s : ℕ) (R : Type*) [CommRing R] :
    {B : PelBlockPair r s R // IsPelPaired B} ≃ Matrix (Fin r) (Fin s) Rˣ :=
  (moonenMulEquiv r s R).toEquiv.trans Matrix.of
@[scoped simp]
theorem moonenMulEquiv_apply {r s : ℕ} {R : Type*} [CommRing R]
    (P : {B : PelBlockPair r s R // IsPelPaired B}) (i : Fin r) (j : Fin s) :
    moonenMulEquiv r s R P i j = P.1.blockPM i j := rfl
@[scoped simp]
theorem moonenMatrixEquiv_apply {r s : ℕ} {R : Type*} [CommRing R]
    (P : {B : PelBlockPair r s R // IsPelPaired B}) : moonenMatrixEquiv r s R P = P.1.blockPM :=
  rfl
@[scoped simp]
theorem moonenMatrixEquiv_symm_val {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) : ((moonenMatrixEquiv r s R).symm M).1 = pelPairOf M := rfl
theorem moonenMatrixEquiv_mul {r s : ℕ} {R : Type*} [CommRing R]
    (P Q : {B : PelBlockPair r s R // IsPelPaired B}) :
    moonenMatrixEquiv r s R (P * Q) =
      hadamardUnits (moonenMatrixEquiv r s R P) (moonenMatrixEquiv r s R Q) :=
  Matrix.ext fun _ _ => rfl
theorem moonenMatrixEquiv_one (r s : ℕ) (R : Type*) [CommRing R] :
    moonenMatrixEquiv r s R 1 = unitOneMat (Fin r) (Fin s) R := rfl

/-! ### 3. `GL(r, ℤ) × GL(s, ℤ)` Tate Basis Transitions and Twisted Polarizations -/

/-- Multiplicative integer bimodule action on `M : Matrix (Fin r) (Fin s) Rˣ` along integer
transition matrices `Gpos` and `Gneg` (additive `Gpos * M * Gnegᵀ`). -/
def torusBimAct {r r' s s' : ℕ} {R : Type*} [CommRing R]
    (Gpos : Matrix (Fin r') (Fin r) ℤ) (Gneg : Matrix (Fin s') (Fin s) ℤ)
    (M : Matrix (Fin r) (Fin s) Rˣ) : Matrix (Fin r') (Fin s') Rˣ :=
  Matrix.of fun a b => ∏ i : Fin r, ∏ j : Fin s, (M i j) ^ (Gpos a i * Gneg b j)
@[scoped simp]
theorem torusBimAct_one {r s : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin r) (Fin s) Rˣ) :
    torusBimAct (1 : Matrix (Fin r) (Fin r) ℤ) (1 : Matrix (Fin s) (Fin s) ℤ) M = M := by
  apply Matrix.ext
  intro a b
  dsimp only [torusBimAct, Matrix.of_apply]
  rw [Finset.prod_eq_single a]
  · rw [Finset.prod_eq_single b]
    · simp
    · intro j _ hj
      rw [Matrix.one_apply_ne (Ne.symm hj), mul_zero, zpow_zero]
    · exact fun hb => False.elim (hb (Finset.mem_univ b))
  · intro i _ hi
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hi), zero_mul, zpow_zero]
  · exact fun ha => False.elim (ha (Finset.mem_univ a))
@[scoped simp]
theorem torusBimAct_unitOne {r r' s s' : ℕ} {R : Type*} [CommRing R]
    (Gpos : Matrix (Fin r') (Fin r) ℤ) (Gneg : Matrix (Fin s') (Fin s) ℤ) :
    torusBimAct Gpos Gneg (unitOneMat (Fin r) (Fin s) R) = unitOneMat (Fin r') (Fin s') R :=
  Matrix.ext fun _ _ => by simp [torusBimAct]
theorem torusBimAct_transpose {r r' s s' : ℕ} {R : Type*} [CommRing R]
    (Gpos : Matrix (Fin r') (Fin r) ℤ) (Gneg : Matrix (Fin s') (Fin s) ℤ)
    (M : Matrix (Fin r) (Fin s) Rˣ) :
    (torusBimAct Gpos Gneg M).transpose = torusBimAct Gneg Gpos M.transpose := by
  apply Matrix.ext
  intro b a
  dsimp only [Matrix.transpose_apply, torusBimAct, Matrix.of_apply]
  exact prod_transpose_swap M.transpose (fun j => Gpos a j) (fun i => Gneg b i)
private theorem prod_comm_four {G : Type*} [CommGroup G] {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → G) :
    (∏ a : α, ∏ b : β, ∏ c : γ, ∏ d : δ, f a b c d) =
      ∏ c : γ, ∏ d : δ, ∏ a : α, ∏ b : β, f a b c d := by
  trans (∏ p : α × β, ∏ q : γ × δ, f p.1 p.2 q.1 q.2)
  · rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ =>
      Finset.prod_congr rfl fun b _ =>
        (Fintype.prod_prod_type (fun q : γ × δ => f a b q.1 q.2)).symm
  · rw [Finset.prod_comm, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun c _ =>
      Finset.prod_congr rfl fun d _ =>
        Fintype.prod_prod_type (fun p : α × β => f p.1 p.2 c d)

theorem torusBimAct_comp {r r' r'' s s' s'' : ℕ} {R : Type*} [CommRing R]
    (Hpos : Matrix (Fin r'') (Fin r') ℤ) (Hneg : Matrix (Fin s'') (Fin s') ℤ)
    (Gpos : Matrix (Fin r') (Fin r) ℤ) (Gneg : Matrix (Fin s') (Fin s) ℤ)
    (M : Matrix (Fin r) (Fin s) Rˣ) :
    torusBimAct Hpos Hneg (torusBimAct Gpos Gneg M) =
      torusBimAct (Hpos * Gpos) (Hneg * Gneg) M := by
  apply Matrix.ext
  intro c d
  dsimp only [torusBimAct, Matrix.of_apply]
  have h1 : (∏ a : Fin r', ∏ b : Fin s',
      (∏ i : Fin r, ∏ j : Fin s, (M i j) ^ (Gpos a i * Gneg b j)) ^ (Hpos c a * Hneg d b)) =
      ∏ a : Fin r', ∏ b : Fin s', ∏ i : Fin r, ∏ j : Fin s,
        (M i j) ^ ((Gpos a i * Gneg b j) * (Hpos c a * Hneg d b)) := by
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_mul]
  rw [h1, prod_comm_four]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  trans (∏ a : Fin r', (M i j) ^ (∑ b : Fin s', (Gpos a i * Gneg b j) * (Hpos c a * Hneg d b)))
  · exact Finset.prod_congr rfl fun a _ => prod_zpow_sum (M i j) _
  · rw [prod_zpow_sum]
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- Action of a split ordinary Tate basis change `g ∈ GL(r, ℤ) × GL(s, ℤ)` on `r × s` formal-torus
unit matrices. -/
def torusGlAct {r s : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin r) ℤ × Matrix.GeneralLinearGroup (Fin s) ℤ)
    (M : Matrix (Fin r) (Fin s) Rˣ) : Matrix (Fin r) (Fin s) Rˣ :=
  torusBimAct g.1.val g.2.val M
theorem torusGlAct_one {r s : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin r) (Fin s) Rˣ) :
    torusGlAct 1 M = M := torusBimAct_one M
theorem torusGlAct_mul {r s : ℕ} {R : Type*} [CommRing R]
    (h g : Matrix.GeneralLinearGroup (Fin r) ℤ × Matrix.GeneralLinearGroup (Fin s) ℤ)
    (M : Matrix (Fin r) (Fin s) Rˣ) :
    torusGlAct (h * g) M = torusGlAct h (torusGlAct g M) :=
  (torusBimAct_comp h.1.val h.2.val g.1.val g.2.val M).symm
theorem torusGlAct_preserves_cmLift {r s : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin r) ℤ × Matrix.GeneralLinearGroup (Fin s) ℤ) :
    torusGlAct g (unitOneMat (Fin r) (Fin s) R) = unitOneMat (Fin r) (Fin s) R :=
  torusBimAct_unitOne g.1.val g.2.val
/-- Invertible formal-torus coordinate transition induced by `g ∈ GL(r, ℤ) × GL(s, ℤ)`. -/
def torusGlEquiv {r s : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin r) ℤ × Matrix.GeneralLinearGroup (Fin s) ℤ) :
    Matrix (Fin r) (Fin s) Rˣ ≃ Matrix (Fin r) (Fin s) Rˣ where
  toFun := torusGlAct g
  invFun := torusGlAct g⁻¹
  left_inv M := by rw [← torusGlAct_mul, inv_mul_cancel, torusGlAct_one]
  right_inv M := by rw [← torusGlAct_mul, mul_inv_cancel, torusGlAct_one]
@[scoped simp]
theorem torusGlEquiv_apply {r s : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin r) ℤ × Matrix.GeneralLinearGroup (Fin s) ℤ)
    (M : Matrix (Fin r) (Fin s) Rˣ) : torusGlEquiv g M = torusGlAct g M := rfl

/-- Unimodular split unitary polarization transitions `(P_+, P_-) ∈ GL(r, ℤ) × GL(s, ℤ)`. -/
structure PelPolChart (r s : ℕ) where
  /-- Invertible polarization block `P_+ ∈ GL(r, ℤ)` on the `𝔲`-component. -/
  posPol : Matrix.GeneralLinearGroup (Fin r) ℤ
  /-- Invertible polarization block `P_- ∈ GL(s, ℤ)` on the `𝔲^c`-component. -/
  negPol : Matrix.GeneralLinearGroup (Fin s) ℤ
@[scoped ext]
theorem pelPolChart_ext {r s : ℕ} {P₁ P₂ : PelPolChart r s}
    (hpos : P₁.posPol = P₂.posPol) (hneg : P₁.negPol = P₂.negPol) : P₁ = P₂ := by
  cases P₁
  cases P₂
  subst hpos
  subst hneg
  rfl
/-- Canonical principal unitary polarization chart `(1, 1) ∈ GL(r, ℤ) × GL(s, ℤ)`. -/
def principalPol (r s : ℕ) : PelPolChart r s := ⟨1, 1⟩
/-- Twisted unitary polarization symmetry `q(x, P · y) = q(y, P · x)` on the split Tate lattice. -/
def IsTwistedSym {r s : ℕ} {R : Type*} [CommRing R]
    (P : PelPolChart r s) (B : PelBlockPair r s R) : Prop :=
  ∀ x y : (Fin r → ℤ) × (Fin s → ℤ),
    evalBlockPair B x (P.posPol.val.mulVec y.1, P.negPol.val.mulVec y.2) =
    evalBlockPair B y (P.posPol.val.mulVec x.1, P.negPol.val.mulVec x.2)
/-- Lift of `M : Matrix (Fin r) (Fin s) Rˣ` to `(1, M, P_-ᵀ * Mᵀ * (P_+)⁻¹, 1)`. -/
def twistedPairOf {r s : ℕ} {R : Type*} [CommRing R]
    (P : PelPolChart r s) (M : Matrix (Fin r) (Fin s) Rˣ) : PelBlockPair r s R where
  blockPP := unitOneMat (Fin r) (Fin r) R
  blockPM := M
  blockMP := torusBimAct P.negPol.val.transpose (P.posPol⁻¹).val.transpose M.transpose
  blockMM := unitOneMat (Fin s) (Fin s) R
theorem twistedPairOf_principal {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) : twistedPairOf (principalPol r s) M = pelPairOf M := by
  refine pelBlockPair_ext rfl rfl ?_ rfl
  change torusBimAct (1 : Matrix (Fin s) (Fin s) ℤ).transpose
    (1 : Matrix (Fin r) (Fin r) ℤ).transpose M.transpose = M.transpose
  rw [Matrix.transpose_one, Matrix.transpose_one, torusBimAct_one]

private theorem eval_pm_mulVec_right {r s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) (Q : Matrix (Fin s) (Fin s) ℤ)
    (u : Fin r → ℤ) (v : Fin s → ℤ) :
    (∏ i : Fin r, ∏ b : Fin s, (M i b) ^ (u i * (Q.mulVec v) b)) =
      ∏ i : Fin r, ∏ j : Fin s,
        (torusBimAct (1 : Matrix (Fin r) (Fin r) ℤ) Q.transpose M i j) ^ (u i * v j) := by
  have h1 : ∀ i : Fin r, (∏ b : Fin s, (M i b) ^ (u i * (Q.mulVec v) b)) =
      ∏ j : Fin s, (∏ b : Fin s, (M i b) ^ (Q b j)) ^ (u i * v j) := by
    intro i
    trans (∏ b : Fin s, ∏ j : Fin s, (M i b) ^ (Q b j * (u i * v j)))
    · refine Finset.prod_congr rfl fun b _ => ?_
      rw [prod_zpow_sum]
      congr 1
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← zpow_mul]
  trans (∏ i : Fin r, ∏ j : Fin s, (∏ b : Fin s, (M i b) ^ (Q b j)) ^ (u i * v j))
  · exact Finset.prod_congr rfl fun i _ => h1 i
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    congr 1
    dsimp only [torusBimAct, Matrix.of_apply, Matrix.transpose_apply]
    rw [Finset.prod_eq_single i]
    · exact Finset.prod_congr rfl fun b _ => by simp
    · intro a _ ha
      refine Finset.prod_eq_one fun b _ => ?_
      rw [Matrix.one_apply_ne (Ne.symm ha), zero_mul, zpow_zero]
    · exact fun hi => False.elim (hi (Finset.mem_univ i))
theorem isSplitLinear_and_twistedSym_iff {r s : ℕ} {R : Type*} [CommRing R]
    (P : PelPolChart r s) (B : PelBlockPair r s R) :
    (IsSplitLinear B ∧ IsTwistedSym P B) ↔ B = twistedPairOf P B.blockPM := by
  constructor
  · rintro ⟨hlin, htw⟩
    rcases (isSplitLinear_iff_diag_one B).mp hlin with ⟨hPP, hMM⟩
    have hrel :
        torusBimAct (1 : Matrix (Fin s) (Fin s) ℤ) P.posPol.val.transpose B.blockMP =
          (torusBimAct (1 : Matrix (Fin r) (Fin r) ℤ)
            P.negPol.val.transpose B.blockPM).transpose := by
      apply Matrix.ext
      intro j i
      have hxy := htw (Pi.single i 1, 0) (0, Pi.single j 1)
      dsimp only [evalBlockPair] at hxy
      rw [hPP, hMM] at hxy
      simp only [unitOneMat_apply, one_zpow, Finset.prod_const_one, one_mul, mul_one,
        Matrix.mulVec_zero, Pi.zero_apply, zero_mul, zpow_zero] at hxy
      rw [eval_pm_mulVec_right B.blockPM P.negPol.val,
        eval_pm_mulVec_right B.blockMP P.posPol.val,
        prod_single_single _ i j, prod_single_single _ j i] at hxy
      exact hxy.symm
    have hMP : B.blockMP =
        torusBimAct P.negPol.val.transpose (P.posPol⁻¹).val.transpose B.blockPM.transpose := by
      have hact := congrArg
        (torusBimAct (1 : Matrix (Fin s) (Fin s) ℤ) (P.posPol⁻¹).val.transpose) hrel
      rw [torusBimAct_comp, mul_one, ← Matrix.transpose_mul, Units.mul_inv,
        Matrix.transpose_one, torusBimAct_one, torusBimAct_transpose,
        torusBimAct_comp, one_mul, Matrix.mul_one] at hact
      exact hact
    exact pelBlockPair_ext hPP rfl hMP hMM
  · intro hB
    rw [hB]
    refine ⟨(isSplitLinear_iff_diag_one _).mpr ⟨rfl, rfl⟩, fun x y => ?_⟩
    dsimp only [evalBlockPair, twistedPairOf]
    simp only [unitOneMat_apply, one_zpow, Finset.prod_const_one, one_mul, mul_one]
    rw [eval_pm_mulVec_right B.blockPM P.negPol.val, eval_pm_mulVec_right _ P.posPol.val,
      eval_pm_mulVec_right B.blockPM P.negPol.val, eval_pm_mulVec_right _ P.posPol.val]
    have hcancel :
        torusBimAct (1 : Matrix (Fin s) (Fin s) ℤ) P.posPol.val.transpose
          (torusBimAct P.negPol.val.transpose (P.posPol⁻¹).val.transpose B.blockPM.transpose) =
          (torusBimAct (1 : Matrix (Fin r) (Fin r) ℤ)
            P.negPol.val.transpose B.blockPM).transpose := by
      rw [torusBimAct_comp, one_mul, ← Matrix.transpose_mul, Units.inv_mul,
        Matrix.transpose_one, torusBimAct_transpose]
    rw [hcancel]
    set N := torusBimAct (1 : Matrix (Fin r) (Fin r) ℤ) P.negPol.val.transpose B.blockPM
    dsimp only [Matrix.transpose_apply]
    rw [prod_transpose_swap N x.2 y.1, prod_transpose_swap N y.2 x.1, mul_comm]
theorem isTwistedSym_twistedPairOf {r s : ℕ} {R : Type*} [CommRing R]
    (P : PelPolChart r s) (M : Matrix (Fin r) (Fin s) Rˣ) :
    IsTwistedSym P (twistedPairOf P M) :=
  ((isSplitLinear_and_twistedSym_iff P (twistedPairOf P M)).mpr rfl).2
/-- **Twisted Moonen Formal-Torus Matrix Equivalence**: for any unimodular split polarization
`P : PelPolChart r s`, `𝒪_K`-linear `P`-symmetric Serre-Tate block pairings are canonically
bijective with unconstrained `r × s` matrices of formal-torus units. -/
def twistedMoonenEquiv {r s : ℕ} (P : PelPolChart r s) (R : Type*) [CommRing R] :
    {B : PelBlockPair r s R // IsSplitLinear B ∧ IsTwistedSym P B} ≃
      Matrix (Fin r) (Fin s) Rˣ where
  toFun Q := Q.1.blockPM
  invFun M := ⟨twistedPairOf P M, (isSplitLinear_and_twistedSym_iff P (twistedPairOf P M)).mpr rfl⟩
  left_inv Q := Subtype.ext ((isSplitLinear_and_twistedSym_iff P Q.1).mp Q.2).symm
  right_inv _ := rfl
@[scoped simp]
theorem twistedMoonenEquiv_apply {r s : ℕ} (P : PelPolChart r s) (R : Type*) [CommRing R]
    (Q : {B : PelBlockPair r s R // IsSplitLinear B ∧ IsTwistedSym P B}) :
    twistedMoonenEquiv P R Q = Q.1.blockPM := rfl
@[scoped simp]
theorem twistedMoonenEquiv_symm_val {r s : ℕ} (P : PelPolChart r s) (R : Type*) [CommRing R]
    (M : Matrix (Fin r) (Fin s) Rˣ) :
    ((twistedMoonenEquiv P R).symm M).1 = twistedPairOf P M := rfl

/-! ### 4. Universal Formal-Torus Ring `MvPowerSeries (Fin r × Fin s) W` and Tangent Basis -/

/-- The `(i, j)`-th universal formal-torus multiplicative coordinate unit `1 + X (i, j)` in
`(MvPowerSeries (Fin r × Fin s) W)ˣ`, inverted via `MvPowerSeries.invOfUnit`. -/
noncomputable def univCoordUnit {r s : ℕ} (W : Type*) [CommRing W]
    (i : Fin r) (j : Fin s) : (MvPowerSeries (Fin r × Fin s) W)ˣ where
  val := 1 + MvPowerSeries.X (i, j)
  inv := MvPowerSeries.invOfUnit (1 + MvPowerSeries.X (i, j)) 1
  val_inv := MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.X (i, j)) 1 (by simp)
  inv_val := MvPowerSeries.invOfUnit_mul (1 + MvPowerSeries.X (i, j)) 1 (by simp)
/-- Universal `r × s` matrix of formal-torus coordinate units `1 + X (i, j)` over
`MvPowerSeries (Fin r × Fin s) W` (`Spf W[[T_{i,j}]]`). -/
noncomputable def univTorusMat (r s : ℕ) (W : Type*) [CommRing W] :
    Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) W)ˣ :=
  Matrix.of fun i j => univCoordUnit W i j
/-- Universal admissible `(r + s) × (r + s)` PEL Serre-Tate block pairing over
`MvPowerSeries (Fin r × Fin s) W`. -/
noncomputable def univPelPair (r s : ℕ) (W : Type*) [CommRing W] :
    PelBlockPair r s (MvPowerSeries (Fin r × Fin s) W) :=
  pelPairOf (univTorusMat r s W)
@[scoped simp]
theorem univCoordUnit_val {r s : ℕ} (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    (univCoordUnit W i j).val = 1 + MvPowerSeries.X (i, j) := rfl
@[scoped simp]
theorem univTorusMat_val (r s : ℕ) (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    (univTorusMat r s W i j).val = 1 + MvPowerSeries.X (i, j) := rfl
theorem univTorusMat_inv_val (r s : ℕ) (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    (↑(univTorusMat r s W i j)⁻¹ : MvPowerSeries (Fin r × Fin s) W) =
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.X (i, j)) 1 := rfl
@[scoped simp]
theorem constantCoeff_univTorusMat (r s : ℕ) (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    MvPowerSeries.constantCoeff (univTorusMat r s W i j).val = 1 := by
  simp [univTorusMat_val]
theorem isPelPaired_univPelPair (r s : ℕ) (W : Type*) [CommRing W] :
    IsPelPaired (univPelPair r s W) := isPelPaired_pelPairOf (univTorusMat r s W)
/-- Substitutional `W`-algebra homomorphism mapping `1 + X (i, j)` to `u i j` whenever
`u i j - 1` satisfies `MvPowerSeries.HasSubst`. -/
noncomputable def substTorusHom {r s : ℕ} {W τ S : Type*} [CommRing W] [CommRing S] [Algebra W S]
    {u : Fin r → Fin s → MvPowerSeries τ S}
    (hu : MvPowerSeries.HasSubst (fun p : Fin r × Fin s => u p.1 p.2 - 1)) :
    MvPowerSeries (Fin r × Fin s) W →ₐ[W] MvPowerSeries τ S :=
  MvPowerSeries.substAlgHom hu
@[scoped simp]
theorem substTorusHom_univTorusMat {r s : ℕ} {W τ S : Type*}
    [CommRing W] [CommRing S] [Algebra W S] {u : Fin r → Fin s → MvPowerSeries τ S}
    (hu : MvPowerSeries.HasSubst (fun p : Fin r × Fin s => u p.1 p.2 - 1))
    (i : Fin r) (j : Fin s) :
    substTorusHom hu (univTorusMat r s W i j).val = u i j := by
  rw [univTorusMat_val, map_add, map_one, substTorusHom, MvPowerSeries.substAlgHom_X]
  exact add_sub_cancel 1 (u i j)
theorem substTorusHom_self (r s : ℕ) (W : Type*) [CommRing W] :
    substTorusHom (W := W) (u := fun i j => (univTorusMat r s W i j).val)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun p => by
        rw [map_sub, constantCoeff_univTorusMat, map_one, sub_self]) =
      AlgHom.id W (MvPowerSeries (Fin r × Fin s) W) := by
  ext f
  have hX : (fun p : Fin r × Fin s => (univTorusMat r s W p.1 p.2).val - 1) =
      (MvPowerSeries.X : Fin r × Fin s → MvPowerSeries (Fin r × Fin s) W) :=
    funext fun p => by rw [univTorusMat_val, add_sub_cancel_left]
  rw [substTorusHom, MvPowerSeries.substAlgHom_apply, hX, MvPowerSeries.subst_self]
  rfl
/-- Canonical origin specialization (`X (i, j) ↦ 0` / `constantCoeff`) as a `W`-algebra morphism
`MvPowerSeries (Fin r × Fin s) W →ₐ[W] W`, recovering the Serre-Tate CM lift `1`. -/
noncomputable def constTorusHom (r s : ℕ) (W : Type*) [CommRing W] :
    MvPowerSeries (Fin r × Fin s) W →ₐ[W] W where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' _ := MvPowerSeries.constantCoeff_C _
@[scoped simp]
theorem constTorusHom_apply (r s : ℕ) (W : Type*) [CommRing W]
    (f : MvPowerSeries (Fin r × Fin s) W) :
    constTorusHom r s W f = MvPowerSeries.constantCoeff f := rfl
theorem constTorusHom_univTorusMat (r s : ℕ) (W : Type*) [CommRing W] :
    Matrix.of (fun i j => Units.map (constTorusHom r s W).toMonoidHom (univTorusMat r s W i j)) =
      unitOneMat (Fin r) (Fin s) W :=
  Matrix.ext fun i j => Units.ext (constantCoeff_univTorusMat r s W i j)
/-- Purely algebraic universal formal-torus `W`-algebra evaluation into any commutative `W`-algebra
`S` at a nilpotent-augmented family `u : Fin r → Fin s → S` (`∀ i j, IsNilpotent (u i j - 1)`). -/
noncomputable def nilpTorusHom {r s : ℕ} {W S : Type*} [CommRing W] [CommRing S] [Algebra W S]
    {u : Fin r → Fin s → S} (hu : ∀ i j, IsNilpotent (u i j - 1)) :
    MvPowerSeries (Fin r × Fin s) W →ₐ[W] S :=
  ((constTorusHom 2 2 S).restrictScalars W).comp
    (MvPowerSeries.substAlgHom (R := W)
      (MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
        (a := fun p : Fin r × Fin s =>
          (MvPowerSeries.C (u p.1 p.2 - 1) : MvPowerSeries (Fin 2 × Fin 2) S))
        fun p => (MvPowerSeries.constantCoeff_C (u p.1 p.2 - 1)).symm ▸ hu p.1 p.2))
@[scoped simp]
theorem nilpTorusHom_univTorusMat {r s : ℕ} {W S : Type*} [CommRing W] [CommRing S] [Algebra W S]
    {u : Fin r → Fin s → S} (hu : ∀ i j, IsNilpotent (u i j - 1)) (i : Fin r) (j : Fin s) :
    nilpTorusHom (W := W) hu (univTorusMat r s W i j).val = u i j := by
  rw [univTorusMat_val, map_add, map_one, nilpTorusHom, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, constTorusHom_apply, MvPowerSeries.substAlgHom_X,
    MvPowerSeries.constantCoeff_C, add_sub_cancel]

/-- **Universal Formal-Torus Existence and Uniqueness Property**: for every complete separated
linear-topological `W`-algebra `S` and every family `u : Fin r → Fin s → S` with
`MvPowerSeries.HasEval (fun p => u p.1 p.2 - 1)`, there exists a unique continuous `W`-algebra
homomorphism mapping `(univTorusMat r s W i j).val = 1 + X (i, j)` to `u i j`. -/
theorem existsUnique_torusAlgHom {r s : ℕ} {W S : Type*}
    [CommRing W] [UniformSpace W] [IsTopologicalSemiring W] [IsUniformAddGroup W]
    [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsLinearTopology S S] [T2Space S] [CompleteSpace S] [Algebra W S] [ContinuousSMul W S]
    (u : Fin r → Fin s → S) (hu : MvPowerSeries.HasEval (fun p : Fin r × Fin s => u p.1 p.2 - 1)) :
    ∃! φ : MvPowerSeries (Fin r × Fin s) W →ₐ[W] S,
      @Continuous _ _ (MvPowerSeries.WithPiTopology.instTopologicalSpace W) _ φ ∧
      ∀ (i : Fin r) (j : Fin s), φ (univTorusMat r s W i j).val = u i j := by
  open MvPowerSeries.WithPiTopology in
  refine ⟨MvPowerSeries.aeval hu, ⟨MvPowerSeries.continuous_aeval hu, ?_⟩, ?_⟩
  · intro i j
    rw [univTorusMat_val, map_add, map_one, MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X,
      add_sub_cancel]
  · rintro ψ ⟨hψ, hval⟩
    rw [(MvPowerSeries.aeval_unique hψ).symm]
    ext f
    simp only [MvPowerSeries.coe_aeval]
    have hfun : (fun p : Fin r × Fin s => ψ.toRingHom (MvPowerSeries.X p)) =
        (fun p : Fin r × Fin s => u p.1 p.2 - 1) := by
      funext p
      have hv := hval p.1 p.2
      rw [univTorusMat_val, map_add, map_one] at hv
      change ψ (MvPowerSeries.X (p.1, p.2)) = u p.1 p.2 - 1
      exact eq_sub_of_add_eq' hv
    rw [hfun]

/-- The `(i, j)`-th invariant formal-torus vector field
`D_{i,j} = (1 + X (i, j)) • ∂ / ∂(X (i, j))` on `MvPowerSeries (Fin r × Fin s) W`. -/
noncomputable def invarDeriv {r s : ℕ} (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    Derivation W (MvPowerSeries (Fin r × Fin s) W) (MvPowerSeries (Fin r × Fin s) W) :=
  ((1 : MvPowerSeries (Fin r × Fin s) W) + MvPowerSeries.X (i, j)) • MvPowerSeries.pderiv (i, j)
@[scoped simp]
theorem invarDeriv_self {r s : ℕ} (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    invarDeriv W i j ((univTorusMat r s W i j).val) = (univTorusMat r s W i j).val := by
  simp [invarDeriv, univTorusMat_val]
theorem invarDeriv_of_ne {r s : ℕ} (W : Type*) [CommRing W]
    {i a : Fin r} {j b : Fin s} (h : (a, b) ≠ (i, j)) :
    invarDeriv W i j ((univTorusMat r s W a b).val) = 0 := by
  simp [invarDeriv, univTorusMat_val, MvPowerSeries.pderiv_X_of_ne h]
theorem logDeriv_univTorusMat_self {r s : ℕ} (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    (↑(univTorusMat r s W i j)⁻¹ : MvPowerSeries (Fin r × Fin s) W) *
      invarDeriv W i j ((univTorusMat r s W i j).val) = 1 := by
  rw [invarDeriv_self, Units.inv_mul]
theorem invarDeriv_inv_self {r s : ℕ} (W : Type*) [CommRing W] (i : Fin r) (j : Fin s) :
    invarDeriv W i j (↑(univTorusMat r s W i j)⁻¹ : MvPowerSeries (Fin r × Fin s) W) =
      -(↑(univTorusMat r s W i j)⁻¹ : MvPowerSeries (Fin r × Fin s) W) := by
  change ((1 : MvPowerSeries (Fin r × Fin s) W) + MvPowerSeries.X (i, j)) *
      MvPowerSeries.pderiv (i, j) ↑(univTorusMat r s W i j)⁻¹ = _
  rw [MvPowerSeries.pderiv_inv, show ((1 : MvPowerSeries (Fin r × Fin s) W) +
      MvPowerSeries.X (i, j)) = (univTorusMat r s W i j).val from rfl]
  have hp : MvPowerSeries.pderiv (i, j) ((univTorusMat r s W i j).val) = 1 := by
    simp [univTorusMat_val]
  rw [hp, mul_one, sq, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
/-- `W`-linear combination of the `r * s` invariant formal-torus derivations. -/
noncomputable def derivCombo {r s : ℕ} (W : Type*) [CommRing W] :
    ((Fin r × Fin s) → W) →ₗ[W]
      Derivation W (MvPowerSeries (Fin r × Fin s) W) (MvPowerSeries (Fin r × Fin s) W) where
  toFun c := ∑ p : Fin r × Fin s, c p • invarDeriv W p.1 p.2
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' w c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
/-- Tangent coordinate extraction evaluating a `W`-derivation on `1 + X (i, j)` at `0`. -/
noncomputable def tangentEval {r s : ℕ} (W : Type*) [CommRing W] :
    Derivation W (MvPowerSeries (Fin r × Fin s) W) (MvPowerSeries (Fin r × Fin s) W) →ₗ[W]
      ((Fin r × Fin s) → W) where
  toFun D p := MvPowerSeries.constantCoeff (D ((univTorusMat r s W p.1 p.2).val))
  map_add' D₁ D₂ := funext fun _ => by simp
  map_smul' w D := funext fun p => by
    change MvPowerSeries.constantCoeff (w • D ((univTorusMat r s W p.1 p.2).val)) =
      w * MvPowerSeries.constantCoeff (D ((univTorusMat r s W p.1 p.2).val))
    rw [Algebra.smul_def, map_mul]
    congr 1
@[scoped simp]
theorem tangentEval_derivCombo {r s : ℕ} (W : Type*) [CommRing W] (c : (Fin r × Fin s) → W) :
    tangentEval W (derivCombo W c) = c := by
  ext ⟨i, j⟩
  rw [show derivCombo W c = ∑ p : Fin r × Fin s, c p • invarDeriv W p.1 p.2 from rfl, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (i, j)]
  · change c (i, j) *
      MvPowerSeries.constantCoeff (invarDeriv W i j ((univTorusMat r s W i j).val)) = c (i, j)
    rw [invarDeriv_self, constantCoeff_univTorusMat, mul_one]
  · intro p _ hp
    change c p *
      MvPowerSeries.constantCoeff (invarDeriv W p.1 p.2 ((univTorusMat r s W i j).val)) = 0
    have hne : (i, j) ≠ (p.1, p.2) := fun heq => hp heq.symm
    rw [invarDeriv_of_ne W hne, map_zero, mul_zero]
  · exact fun hij => False.elim (hij (Finset.mem_univ (i, j)))

/-- **Linear Independence of Invariant Formal-Torus Vector Fields**: the `r * s` derivations
`(1 + X (i, j)) • pderiv (i, j)` are `W`-linearly independent over every `CommRing W`. -/
theorem linearIndependent_invarDeriv (r s : ℕ) (W : Type*) [CommRing W] :
    LinearIndependent W (fun p : Fin r × Fin s => invarDeriv W p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : tangentEval W (derivCombo W c) = 0 := by
    change tangentEval W (∑ p : Fin r × Fin s, c p • invarDeriv W p.1 p.2) = 0
    rw [hc, map_zero]
  rw [tangentEval_derivCombo] at h0
  exact fun p => congrFun h0 p

/-- **Exact `r * s` Matrix Isomorphism of the PEL Serre-Tate Invariant Tangent Span**: the
`W`-submodule spanned by `invarDeriv W i j` is `W`-isomorphic to `Matrix (Fin r) (Fin s) W`. -/
noncomputable def tangentEquiv (r s : ℕ) (W : Type*) [CommRing W] :
    LinearMap.range (derivCombo (r := r) (s := s) W) ≃ₗ[W] Matrix (Fin r) (Fin s) W where
  toFun D := Matrix.of fun i j => tangentEval W D.1 (i, j)
  map_add' D₁ D₂ := Matrix.ext fun i j => congrFun (map_add (tangentEval W) D₁.1 D₂.1) (i, j)
  map_smul' w D := Matrix.ext fun i j => congrFun (map_smul (tangentEval W) w D.1) (i, j)
  invFun M := ⟨derivCombo W (fun p => M p.1 p.2), ⟨fun p => M p.1 p.2, rfl⟩⟩
  left_inv D := by
    rcases D with ⟨_, ⟨c, rfl⟩⟩
    apply Subtype.ext
    have hc : (fun p : Fin r × Fin s => tangentEval W (derivCombo W c) (p.1, p.2)) = c := by
      rw [tangentEval_derivCombo]
    exact congrArg (derivCombo W) hc
  right_inv M := Matrix.ext fun i j =>
    congrFun (tangentEval_derivCombo W (fun p : Fin r × Fin s => M p.1 p.2)) (i, j)

@[scoped simp]
theorem tangentEquiv_symm_val (r s : ℕ) (W : Type*) [CommRing W] (M : Matrix (Fin r) (Fin s) W) :
    ((tangentEquiv r s W).symm M).1 = derivCombo W (fun p => M p.1 p.2) := rfl

/-! ### 5. Closed Non-Diagonal Ground Realizations and Sharpness Obstructions -/

/-- Canonical signature `(2, 2)` at split prime `p = 3`, torsion exponent `m = 2` (`p ^ m = 9`). -/
def sig22 : UnitaryPelSig := ⟨2, 2, 3, 2⟩
/-- Canonical signature `(3, 2)` at split prime `p = 5`, torsion exponent `m = 2` (`p ^ m = 25`). -/
def sig32 : UnitaryPelSig := ⟨3, 2, 5, 2⟩
theorem sig22_ne_sig32 : sig22 ≠ sig32 := by
  intro h
  have hr : sig22.posRank = sig32.posRank := congrArg UnitaryPelSig.posRank h
  change 2 = 3 at hr
  omega
theorem isIndefSig_sig22 : IsIndefSig sig22 :=
  ⟨by norm_num [sig22], by norm_num [sig22], Nat.prime_three, by norm_num [sig22]⟩
theorem isIndefSig_sig32 : IsIndefSig sig32 :=
  ⟨by norm_num [sig32], by norm_num [sig32], by decide, by norm_num [sig32]⟩
theorem ranks_sig22 :
    pelAbelianDim sig22 = 4 ∧ pelTorusRank sig22 = 4 ∧
      pelAmbientRank sig22 = 16 ∧ pelEndoCodim sig22 = 12 := ⟨rfl, rfl, rfl, rfl⟩
theorem ranks_sig32 :
    pelAbelianDim sig32 = 5 ∧ pelTorusRank sig32 = 6 ∧
      pelAmbientRank sig32 = 25 ∧ pelEndoCodim sig32 = 19 := ⟨rfl, rfl, rfl, rfl⟩
theorem modulus_sig22_and_sig32 : pelModulus sig22 = 9 ∧ pelModulus sig32 = 25 := ⟨rfl, rfl⟩
/-- First closed non-diagonal `2 × 2` formal-torus unit matrix at level `3 ^ 2 = 9`. -/
def mat22First : Matrix (Fin 2) (Fin 2) (ZMod 9)ˣ :=
  ![![⟨2, 5, by decide, by decide⟩, ⟨4, 7, by decide, by decide⟩],
    ![⟨7, 4, by decide, by decide⟩, ⟨8, 8, by decide, by decide⟩]]
/-- Second closed non-diagonal `2 × 2` formal-torus unit matrix at level `3 ^ 2 = 9`. -/
def mat22Second : Matrix (Fin 2) (Fin 2) (ZMod 9)ˣ :=
  ![![⟨5, 2, by decide, by decide⟩, ⟨7, 4, by decide, by decide⟩],
    ![⟨2, 5, by decide, by decide⟩, ⟨4, 7, by decide, by decide⟩]]
/-- First closed coordinate-varied `3 × 2` formal-torus unit matrix at level `5 ^ 2 = 25`. -/
def mat32First : Matrix (Fin 3) (Fin 2) (ZMod 25)ˣ :=
  ![![⟨2, 13, by decide, by decide⟩, ⟨3, 17, by decide, by decide⟩],
    ![⟨4, 19, by decide, by decide⟩, ⟨6, 21, by decide, by decide⟩],
    ![⟨7, 18, by decide, by decide⟩, ⟨8, 22, by decide, by decide⟩]]
/-- Second closed coordinate-varied `3 × 2` formal-torus unit matrix at level `5 ^ 2 = 25`. -/
def mat32Second : Matrix (Fin 3) (Fin 2) (ZMod 25)ˣ :=
  ![![⟨3, 17, by decide, by decide⟩, ⟨7, 18, by decide, by decide⟩],
    ![⟨9, 14, by decide, by decide⟩, ⟨2, 13, by decide, by decide⟩],
    ![⟨11, 16, by decide, by decide⟩, ⟨4, 19, by decide, by decide⟩]]
/-- First closed admissible `4 × 4` PEL Serre-Tate block pairing in signature `(2, 2)`. -/
def pair22First : PelBlockPair 2 2 (ZMod 9) := pelPairOf mat22First
/-- Second closed admissible `4 × 4` PEL Serre-Tate block pairing in signature `(2, 2)`. -/
def pair22Second : PelBlockPair 2 2 (ZMod 9) := pelPairOf mat22Second
/-- First closed admissible `5 × 5` PEL Serre-Tate block pairing in signature `(3, 2)`. -/
def pair32First : PelBlockPair 3 2 (ZMod 25) := pelPairOf mat32First
/-- Second closed admissible `5 × 5` PEL Serre-Tate block pairing in signature `(3, 2)`. -/
def pair32Second : PelBlockPair 3 2 (ZMod 25) := pelPairOf mat32Second
theorem isPelPaired_pair22First : IsPelPaired pair22First := isPelPaired_pelPairOf mat22First
theorem isPelPaired_pair22Second : IsPelPaired pair22Second := isPelPaired_pelPairOf mat22Second
theorem isPelPaired_pair32First : IsPelPaired pair32First := isPelPaired_pelPairOf mat32First
theorem isPelPaired_pair32Second : IsPelPaired pair32Second := isPelPaired_pelPairOf mat32Second
theorem ground_pairs_22_distinct_nondiag :
    pair22First ≠ pair22Second ∧ (mat22First 0 1).val = 4 ∧
      (mat22First 1 0).val = 7 ∧ (mat22Second 0 1).val = 7 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro h
  have h00 : (pair22First.blockPM 0 0).val = (pair22Second.blockPM 0 0).val := by rw [h]
  change (2 : ZMod 9) = 5 at h00
  exact absurd h00 (by decide)
theorem ground_pairs_32_distinct_nondiag :
    pair32First ≠ pair32Second ∧ (mat32First 0 1).val = 3 ∧
      (mat32First 2 0).val = 7 ∧ (mat32Second 1 0).val = 9 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro h
  have h00 : (pair32First.blockPM 0 0).val = (pair32Second.blockPM 0 0).val := by rw [h]
  change (2 : ZMod 25) = 3 at h00
  exact absurd h00 (by decide)

/-- First non-diagonal unimodular polarization chart in signature `(2, 2)`. -/
def pol22First : PelPolChart 2 2 where
  posPol := ⟨![![1, 1], ![0, 1]], ![![1, -1], ![0, 1]], by decide, by decide⟩
  negPol := ⟨![![1, 0], ![2, 1]], ![![1, 0], ![-2, 1]], by decide, by decide⟩
/-- Second non-diagonal unimodular polarization chart in signature `(2, 2)`. -/
def pol22Second : PelPolChart 2 2 where
  posPol := ⟨![![1, 2], ![1, 3]], ![![3, -2], ![-1, 1]], by decide, by decide⟩
  negPol := ⟨![![1, 1], ![0, 1]], ![![1, -1], ![0, 1]], by decide, by decide⟩
/-- First non-diagonal unimodular polarization chart in signature `(3, 2)`. -/
def pol32First : PelPolChart 3 2 where
  posPol := ⟨![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]],
    ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]], by decide, by decide⟩
  negPol := ⟨![![1, 1], ![0, 1]], ![![1, -1], ![0, 1]], by decide, by decide⟩
/-- Second non-diagonal unimodular polarization chart in signature `(3, 2)`. -/
def pol32Second : PelPolChart 3 2 where
  posPol := ⟨![![1, 0, 0], ![1, 1, 0], ![2, 1, 1]],
    ![![1, 0, 0], ![-1, 1, 0], ![-1, -1, 1]], by decide, by decide⟩
  negPol := ⟨![![1, 2], ![1, 3]], ![![3, -2], ![-1, 1]], by decide, by decide⟩
theorem polCharts_22_and_32_distinct :
    pol22First ≠ pol22Second ∧ pol32First ≠ pol32Second ∧
      pol22Second.posPol.val 0 1 = 2 ∧ pol32Second.posPol.val 2 0 = 2 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro h
    have h10 : pol22First.posPol.val 1 0 = pol22Second.posPol.val 1 0 := by rw [h]
    change (0 : ℤ) = 1 at h10
    omega
  · intro h
    have h20 : pol32First.posPol.val 2 0 = pol32Second.posPol.val 2 0 := by rw [h]
    change (0 : ℤ) = 2 at h20
    omega
theorem isTwistedSym_pol22First :
    IsTwistedSym pol22First (twistedPairOf pol22First mat22First) :=
  isTwistedSym_twistedPairOf pol22First mat22First
theorem isTwistedSym_pol32First :
    IsTwistedSym pol32First (twistedPairOf pol32First mat32First) :=
  isTwistedSym_twistedPairOf pol32First mat32First

/-- **Sharpness Obstruction I (General Diagonal Endomorphism Incompatibility)**: any nontrivial
entry in `B.blockPP` or `B.blockMM` violates `IsSplitLinear B`. -/
theorem not_isSplitLinear_of_diag_ne_one {r s : ℕ} {R : Type*} [CommRing R]
    {B : PelBlockPair r s R}
    (hdiag : (∃ i j : Fin r, B.blockPP i j ≠ 1) ∨ (∃ i j : Fin s, B.blockMM i j ≠ 1)) :
    ¬ IsSplitLinear B := by
  intro hlin
  rcases (isSplitLinear_iff_diag_one B).mp hlin with ⟨hPP, hMM⟩
  rcases hdiag with ⟨i, j, hij⟩ | ⟨i, j, hij⟩
  · exact hij (by rw [hPP, unitOneMat_apply])
  · exact hij (by rw [hMM, unitOneMat_apply])

/-- Closed ground obstruction in signature `(2, 2)` over `ZMod 9`: satisfies polarization symmetry
`IsPolSymmetric`, yet violates `𝒪_K`-endomorphism compatibility `IsSplitLinear`. -/
def diagObs22 : PelBlockPair 2 2 (ZMod 9) where
  blockPP :=
    ![![⟨2, 5, by decide, by decide⟩, ⟨4, 7, by decide, by decide⟩],
      ![⟨4, 7, by decide, by decide⟩, ⟨8, 8, by decide, by decide⟩]]
  blockPM := mat22First
  blockMP := mat22First.transpose
  blockMM := unitOneMat (Fin 2) (Fin 2) (ZMod 9)
theorem isPolSymmetric_diagObs22 : IsPolSymmetric diagObs22 := by
  intro x y
  have hsym : ∀ i j : Fin 2, diagObs22.blockPP i j = diagObs22.blockPP j i := by
    intro i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have hPP : (∏ i : Fin 2, ∏ j : Fin 2, (diagObs22.blockPP i j) ^ (x.1 i * y.1 j)) =
      ∏ j : Fin 2, ∏ i : Fin 2, (diagObs22.blockPP j i) ^ (y.1 j * x.1 i) := by
    trans (∏ i : Fin 2, ∏ j : Fin 2, (diagObs22.blockPP j i) ^ (x.1 i * y.1 j))
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [hsym i j]
    · exact prod_transpose_swap diagObs22.blockPP x.1 y.1
  have hMM1 : (∏ i : Fin 2, ∏ j : Fin 2, (diagObs22.blockMM i j) ^ (x.2 i * y.2 j)) = 1 := by
    simp [diagObs22]
  have hMM2 : (∏ i : Fin 2, ∏ j : Fin 2, (diagObs22.blockMM i j) ^ (y.2 i * x.2 j)) = 1 := by
    simp [diagObs22]
  have hMP1 : (∏ i : Fin 2, ∏ j : Fin 2, (diagObs22.blockMP i j) ^ (x.2 i * y.1 j)) =
      ∏ j : Fin 2, ∏ i : Fin 2, (diagObs22.blockPM j i) ^ (y.1 j * x.2 i) :=
    prod_transpose_swap mat22First x.2 y.1
  have hMP2 : (∏ i : Fin 2, ∏ j : Fin 2, (diagObs22.blockMP i j) ^ (y.2 i * x.1 j)) =
      ∏ j : Fin 2, ∏ i : Fin 2, (diagObs22.blockPM j i) ^ (x.1 j * y.2 i) :=
    prod_transpose_swap mat22First y.2 x.1
  dsimp only [evalBlockPair]
  rw [hMM1, hMM2, mul_one, mul_one, hPP, hMP1, hMP2]
  ac_rfl
theorem not_isSplitLinear_diagObs22 :
    IsPolSymmetric diagObs22 ∧ ¬ IsSplitLinear diagObs22 ∧ ¬ IsPelPaired diagObs22 := by
  have hne : diagObs22.blockPP 0 1 ≠ 1 := by
    intro h
    have hv : (diagObs22.blockPP 0 1).val = (1 : (ZMod 9)ˣ).val := congrArg Units.val h
    change (4 : ZMod 9) = 1 at hv
    exact absurd hv (by decide)
  have hnot : ¬ IsSplitLinear diagObs22 :=
    not_isSplitLinear_of_diag_ne_one (Or.inl ⟨0, 1, hne⟩)
  exact ⟨isPolSymmetric_diagObs22, hnot, fun hp => hnot hp.1⟩
/-- **Sharpness Obstruction II (General Polarization Asymmetry)**: any four-block pairing with
`B.blockMP ≠ B.blockPM.transpose` violates principal polarization symmetry `IsPolSymmetric`. -/
theorem not_isPolSymmetric_of_transpose_ne {r s : ℕ} {R : Type*} [CommRing R]
    {B : PelBlockPair r s R} (hne : B.blockMP ≠ B.blockPM.transpose) :
    ¬ IsPolSymmetric B := by
  intro hsym
  apply hne
  apply Matrix.ext
  intro i j
  have hmp := hsym (0, Pi.single i 1) (Pi.single j 1, 0)
  rw [evalBlockPair_basis_mp, evalBlockPair_basis_pm] at hmp
  exact hmp
/-- Closed polarization-asymmetry obstruction in signature `(2, 2)` over `ZMod 9`. -/
def polObs22 : PelBlockPair 2 2 (ZMod 9) :=
  ⟨unitOneMat (Fin 2) (Fin 2) (ZMod 9), mat22First, mat22Second,
    unitOneMat (Fin 2) (Fin 2) (ZMod 9)⟩
/-- Closed polarization-asymmetry obstruction in signature `(3, 2)` over `ZMod 25`. -/
def polObs32 : PelBlockPair 3 2 (ZMod 25) :=
  ⟨unitOneMat (Fin 3) (Fin 3) (ZMod 25), mat32First, mat32Second.transpose,
    unitOneMat (Fin 2) (Fin 2) (ZMod 25)⟩
theorem isSplitLinear_polObs22 : IsSplitLinear polObs22 :=
  (isSplitLinear_iff_diag_one polObs22).mpr ⟨rfl, rfl⟩
theorem isSplitLinear_polObs32 : IsSplitLinear polObs32 :=
  (isSplitLinear_iff_diag_one polObs32).mpr ⟨rfl, rfl⟩
theorem polObs22_and_polObs32_asymmetric :
    ¬ IsPolSymmetric polObs22 ∧ ¬ IsPelPaired polObs22 ∧
      ¬ IsPolSymmetric polObs32 ∧ ¬ IsPelPaired polObs32 := by
  have hne22 : polObs22.blockMP ≠ polObs22.blockPM.transpose := by
    intro h
    have h00 : (polObs22.blockMP 0 0).val = (polObs22.blockPM.transpose 0 0).val := by rw [h]
    change (5 : ZMod 9) = 2 at h00
    exact absurd h00 (by decide)
  have hne32 : polObs32.blockMP ≠ polObs32.blockPM.transpose := by
    intro h
    have h00 : (polObs32.blockMP 0 0).val = (polObs32.blockPM.transpose 0 0).val := by rw [h]
    change (3 : ZMod 25) = 2 at h00
    exact absurd h00 (by decide)
  exact ⟨not_isPolSymmetric_of_transpose_ne hne22,
    fun hp => not_isPolSymmetric_of_transpose_ne hne22 hp.2,
    not_isPolSymmetric_of_transpose_ne hne32,
    fun hp => not_isPolSymmetric_of_transpose_ne hne32 hp.2⟩

/-- Symmetric PEL-polarized tangent projection `(X + Yᵀ) / 2` in characteristic zero. -/
noncomputable def symPart {r s : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : Matrix (Fin r) (Fin s) K) (Y : Matrix (Fin s) (Fin r) K) : Matrix (Fin r) (Fin s) K :=
  Matrix.of fun i j => ↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ * (X i j + Y j i)
/-- Skew-transpose polarization-obstruction component `(X - Yᵀ) / 2` in characteristic zero. -/
noncomputable def skewPart {r s : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : Matrix (Fin r) (Fin s) K) (Y : Matrix (Fin s) (Fin r) K) : Matrix (Fin r) (Fin s) K :=
  Matrix.of fun i j => ↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ * (X i j - Y j i)
/-- Characteristic-zero skew-symmetric perturbation `(B - Bᵀ) / 2` of a square `r × r` matrix. -/
noncomputable def skewSquare {r : ℕ} {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K := skewPart B B
/-- Closed asymmetric `2 × 2` matrix `[[1, 3], [0, 2]]` over `ℚ` with nonzero `(B - Bᵀ) / 2`. -/
def skewMat22 : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 3], ![0, 2]]
theorem sym_skew_decomp {r s : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : Matrix (Fin r) (Fin s) K) (Y : Matrix (Fin s) (Fin r) K) :
    X = symPart X Y + skewPart X Y ∧
      Y = (symPart X Y).transpose - (skewPart X Y).transpose := by
  have hinv : (↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) * 2 = 1 :=
    Units.inv_mul (Units.mk0 (2 : K) two_ne_zero)
  refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun j i => ?_⟩
  · dsimp only [Matrix.add_apply, symPart, skewPart, Matrix.of_apply]
    have hring : (↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) * (X i j + Y j i) +
        ↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ * (X i j - Y j i) =
        ((↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) * 2) * X i j := by ring
    rw [hring, hinv, one_mul]
  · dsimp only [Matrix.sub_apply, Matrix.transpose_apply, symPart, skewPart, Matrix.of_apply]
    have hring : (↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) * (X i j + Y j i) -
        ↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ * (X i j - Y j i) =
        ((↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) * 2) * Y j i := by ring
    rw [hring, hinv, one_mul]
theorem skewPart_eq_zero_iff {r s : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : Matrix (Fin r) (Fin s) K) (Y : Matrix (Fin s) (Fin r) K) :
    skewPart X Y = 0 ↔ Y = X.transpose := by
  have hmul : (2 : K) * ↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ = 1 :=
    Units.mul_inv (Units.mk0 (2 : K) two_ne_zero)
  constructor
  · intro h0
    apply Matrix.ext
    intro j i
    have hij : skewPart X Y i j = 0 := congrFun (congrFun h0 i) j
    dsimp only [skewPart, Matrix.of_apply] at hij
    have hsub : X i j - Y j i = 0 := by
      calc X i j - Y j i
        _ = ((2 : K) * ↑(Units.mk0 (2 : K) two_ne_zero)⁻¹) * (X i j - Y j i) := by
            rw [hmul, one_mul]
        _ = (2 : K) * ((↑(Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) * (X i j - Y j i)) :=
            mul_assoc _ _ _
        _ = (2 : K) * 0 := by rw [hij]
        _ = 0 := mul_zero _
    exact (sub_eq_zero.mp hsub).symm
  · intro hY
    exact Matrix.ext fun i j => by simp [skewPart, hY]
theorem skewSquare_transpose_neg {r : ℕ} {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin r) (Fin r) K) :
    (skewSquare B).transpose = -skewSquare B ∧ (skewSquare B = 0 ↔ B = B.transpose) := by
  refine ⟨Matrix.ext fun i j => ?_, skewPart_eq_zero_iff B B⟩
  dsimp only [Matrix.transpose_apply, Matrix.neg_apply, skewSquare, skewPart, Matrix.of_apply]
  ring
theorem skewSquare_skewMat22_obstruction :
    skewSquare skewMat22 ≠ 0 ∧ skewSquare skewMat22 0 1 = (3 : ℚ) / 2 ∧
      (skewSquare skewMat22).transpose ≠ skewSquare skewMat22 := by
  have hval : skewSquare skewMat22 0 1 = (3 : ℚ) / 2 := by
    have hmul : (2 : ℚ) * ↑(Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ = 1 :=
      Units.mul_inv (Units.mk0 (2 : ℚ) two_ne_zero)
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0)
    dsimp only [skewSquare, skewPart, skewMat22, Matrix.of_apply]
    rw [← mul_assoc, hmul]
    norm_num
  refine ⟨fun h0 => ?_, hval, fun hsym => ?_⟩
  · have h01 : skewSquare skewMat22 0 1 = 0 := congrFun (congrFun h0 0) 1
    rw [hval] at h01
    norm_num at h01
  · have hneg : (skewSquare skewMat22).transpose = -skewSquare skewMat22 :=
      (skewSquare_transpose_neg skewMat22).1
    have h01 : (-skewSquare skewMat22) 0 1 = skewSquare skewMat22 0 1 := by
      rw [← hneg]
      exact congrFun (congrFun hsym 0) 1
    dsimp only [Matrix.neg_apply] at h01
    rw [hval] at h01
    norm_num at h01

end AlgebraicGeometry.AbelianVarieties.PelTorusMatrix
