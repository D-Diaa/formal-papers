module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalized Unitary Doubling Intertwining Operators and Local Proportionality

In the Piatetski-Shapiro and Rallis doubling method for classical and unitary groups, as developed
by Lapid and Rallis (2005) and Yamana (2014), local $L$-factors and $\gamma$-factors of an
irreducible representation $\pi_v$ of a unitary group $G_v$ twisted by a character $\chi_v$ are
constructed by embedding $G_v \times G_v$ into a doubled unitary group $H_v$ preserving a split
skew-Hermitian form $J_n$. On the doubled group $H_v$, the degenerate principal series induced from
the Siegel parabolic subgroup $P_v = M_v \ltimes N_v$ admits an unnormalized intertwining operator
$M_v(s, \chi_v)$ whose rational or meromorphic singularities are cancelled by a local normalizing
factor $r_v(s, \chi_v)$, yielding $M_v^*(s, \chi_v) = r_v(s, \chi_v)^{-1} M_v(s, \chi_v)$.

Pulling back the local doubling zeta integral $Z_v(s, \Phi_v, v_1, v_2)$ along $M_v^*(s, \chi_v)$
within a multiplicity-one space of $(G_v \times G_v)$-equivariant trilinear forms produces a unique
proportionality scalar $\gamma_v(s + \tfrac{1}{2}, \pi_v \times \chi_v, \psi_v)$, satisfying the
local functional involution $\gamma_v(w, \pi_v \times \chi_v, \psi_v) \,
\gamma_v^\vee(1 - w, \pi_v^\vee \times \chi_v^{-1}, \psi_v^{-1}) = 1$ across $w = s + \tfrac{1}{2}$.
-/

@[expose] public section
namespace RepresentationTheory.ClassicalGroups.DoublingIntertwinerNorm

/-! ### 1. Doubled unitary geometry and Siegel parabolic block structure -/

/-- A ring endomorphism `σ : E →+* E` is involutive when `σ (σ x) = x` for every `x : E`. -/
def IsRingInvolution {E : Type*} [CommRing E] (σ : E →+* E) : Prop := ∀ x : E, σ (σ x) = x
/-- The identity ring endomorphism on a commutative ring is a ring involution. -/
theorem isRingInvolution_ringHomId (E : Type*) [CommRing E] :
    IsRingInvolution (RingHom.id E) := fun _ ↦ rfl
/-- Coordinate-swap Galois involution `(x, y) ↦ (y, x)` on the split quadratic algebra `E × E`. -/
def splitSwapRingHom (E : Type*) [CommRing E] : E × E →+* E × E :=
  { toFun := fun p ↦ (p.2, p.1), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
/-- Coordinate evaluation of `splitSwapRingHom`. -/
@[scoped simp] theorem splitSwapRingHom_apply {E : Type*} [CommRing E] (p : E × E) :
    splitSwapRingHom E p = (p.2, p.1) := rfl
/-- `splitSwapRingHom ℚ` is a non-identity ring involution on `ℚ × ℚ`. -/
theorem isRingInvolution_splitSwap :
    IsRingInvolution (splitSwapRingHom ℚ) ∧ splitSwapRingHom ℚ ≠ RingHom.id (ℚ × ℚ) := by
  refine ⟨fun ⟨_, _⟩ ↦ rfl, fun h ↦ ?_⟩
  have hfst := congr_arg Prod.fst (congr_fun (congr_arg DFunLike.coe h) (1, 0))
  norm_num [splitSwapRingHom_apply] at hfst

section UnitaryBlocks
variable {l m n : ℕ} {E : Type*} [CommRing E]

/-- The `σ`-conjugate transpose `A†` of an `m × n` matrix `A`, with `(i, j)`-entry `σ (A j i)`. -/
def conjTrans (σ : E →+* E) (A : Matrix (Fin m) (Fin n) E) : Matrix (Fin n) (Fin m) E :=
  Matrix.of fun i j ↦ σ (A j i)
/-- Entrywise evaluation of `conjTrans`. -/
@[scoped simp] theorem conjTrans_apply (σ : E →+* E) (A : Matrix (Fin m) (Fin n) E)
    (i : Fin n) (j : Fin m) : conjTrans σ A i j = σ (A j i) := rfl
/-- Conjugate transpose maps `0` to `0`. -/
@[scoped simp] theorem conjTrans_zero (σ : E →+* E) :
    conjTrans σ (0 : Matrix (Fin m) (Fin n) E) = 0 := Matrix.ext fun _ _ ↦ map_zero σ
/-- Conjugate transpose preserves the `n × n` identity matrix. -/
@[scoped simp] theorem conjTrans_one (σ : E →+* E) :
    conjTrans σ (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  ext i j
  by_cases hij : j = i
  · subst hij
    simp [conjTrans_apply]
  · rw [conjTrans_apply, Matrix.one_apply_ne hij, map_zero, Matrix.one_apply_ne (Ne.symm hij)]
/-- Conjugate transpose commutes with addition and negation. -/
theorem conjTrans_add_and_neg (σ : E →+* E) (A B : Matrix (Fin m) (Fin n) E) :
    conjTrans σ (A + B) = conjTrans σ A + conjTrans σ B ∧ conjTrans σ (-A) = -conjTrans σ A :=
  ⟨Matrix.ext fun _ _ ↦ map_add σ _ _, Matrix.ext fun _ _ ↦ map_neg σ _⟩
/-- Conjugate transpose reverses matrix multiplication over a commutative ring. -/
theorem conjTrans_mul (σ : E →+* E) (A : Matrix (Fin l) (Fin m) E)
    (B : Matrix (Fin m) (Fin n) E) : conjTrans σ (A * B) = conjTrans σ B * conjTrans σ A := by
  ext i j
  simp only [conjTrans_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Applying `conjTrans σ` twice recovers `A` whenever `σ` is an involution. -/
theorem conjTrans_conjTrans {σ : E →+* E} (hσ : IsRingInvolution σ)
    (A : Matrix (Fin m) (Fin n) E) : conjTrans σ (conjTrans σ A) = A :=
  Matrix.ext fun i j ↦ hσ (A i j)
/-- Determinant of the `σ`-conjugate transpose equals `σ (A.det)`. -/
theorem det_conjTrans (σ : E →+* E) (A : Matrix (Fin n) (Fin n) E) :
    (conjTrans σ A).det = σ A.det := by
  change (RingHom.mapMatrix σ A.transpose).det = σ A.det
  rw [← RingHom.map_det, Matrix.det_transpose]
/-- Conjugate-inverse `(A†)⁻¹` of an invertible matrix unit `A : (Matrix (Fin n) (Fin n) E)ˣ`. -/
def unitConjInv (σ : E →+* E) (A : (Matrix (Fin n) (Fin n) E)ˣ) : (Matrix (Fin n) (Fin n) E)ˣ :=
  { val := conjTrans σ (↑A⁻¹ : Matrix (Fin n) (Fin n) E), inv := conjTrans σ A.val,
    val_inv := by rw [← conjTrans_mul, Units.mul_inv, conjTrans_one],
    inv_val := by rw [← conjTrans_mul, Units.inv_mul, conjTrans_one] }
/-- Underlying matrix of `unitConjInv σ A`. -/
@[scoped simp] theorem unitConjInv_val (σ : E →+* E) (A : (Matrix (Fin n) (Fin n) E)ˣ) :
    (unitConjInv σ A).val = conjTrans σ (↑A⁻¹ : Matrix (Fin n) (Fin n) E) := rfl
/-- Left and right inverse identities `(A†)⁻¹ * A† = 1` and `A† * (A†)⁻¹ = 1`. -/
theorem unitConjInv_mul_conjTrans (σ : E →+* E) (A : (Matrix (Fin n) (Fin n) E)ˣ) :
    (unitConjInv σ A).val * conjTrans σ A.val = 1 ∧
      conjTrans σ A.val * (unitConjInv σ A).val = 1 :=
  ⟨(unitConjInv σ A).val_inv, (unitConjInv σ A).inv_val⟩
/-- Multiplicativity `unitConjInv σ (A * B) = unitConjInv σ A * unitConjInv σ B`. -/
theorem unitConjInv_mul (σ : E →+* E) (A B : (Matrix (Fin n) (Fin n) E)ˣ) :
    unitConjInv σ (A * B) = unitConjInv σ A * unitConjInv σ B := by
  apply Units.ext
  simp only [unitConjInv_val, mul_inv_rev, Units.val_mul]
  exact conjTrans_mul σ (↑B⁻¹ : Matrix (Fin n) (Fin n) E) (↑A⁻¹ : Matrix (Fin n) (Fin n) E)
/-- An `n × n` matrix `B` is `σ`-Hermitian if `B† = B`. -/
def IsHermitianMat (σ : E →+* E) (B : Matrix (Fin n) (Fin n) E) : Prop := conjTrans σ B = B
/-- `1` is `σ`-Hermitian, and `IsHermitianMat` is closed under addition. -/
theorem isHermitianMat_one_and_add {σ : E →+* E} {B₁ B₂ : Matrix (Fin n) (Fin n) E}
    (h₁ : IsHermitianMat σ B₁) (h₂ : IsHermitianMat σ B₂) :
    IsHermitianMat σ (1 : Matrix (Fin n) (Fin n) E) ∧ IsHermitianMat σ (B₁ + B₂) := by
  unfold IsHermitianMat at *
  refine ⟨conjTrans_one σ, ?_⟩
  rw [(conjTrans_add_and_neg σ B₁ B₂).1, h₁, h₂]
/-- Congruence `A * B * A†` preserves `σ`-Hermiticity when `σ` is involutive. -/
theorem isHermitianMat_conj {σ : E →+* E} (hσ : IsRingInvolution σ)
    (A : Matrix (Fin n) (Fin n) E) {B : Matrix (Fin n) (Fin n) E} (hB : IsHermitianMat σ B) :
    IsHermitianMat σ (A * B * conjTrans σ A) := by
  unfold IsHermitianMat at *
  rw [conjTrans_mul, conjTrans_mul, conjTrans_conjTrans hσ, hB, Matrix.mul_assoc]
end UnitaryBlocks
/-- Standard split skew-Hermitian `2 × 2`-block form `J_n = [[0, I_n], [-I_n, 0]]`. -/
def splitSkewForm (n : ℕ) (E : Type*) [CommRing E] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks 0 1 (-1) 0
section UnitaryBlocksB
variable {n : ℕ} {E : Type*} [CommRing E]
/-- Conjugate transpose on `2 × 2`-block matrices indexed by `Fin n ⊕ Fin n`. -/
def conjTransSum (σ : E →+* E) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.of fun i j ↦ σ (M j i)
/-- Blockwise formula for `conjTransSum` on `Matrix.fromBlocks A B C D`. -/
@[scoped simp] theorem conjTransSum_fromBlocks (σ : E →+* E) (A B C D : Matrix (Fin n) (Fin n) E) :
    conjTransSum σ (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (conjTrans σ A) (conjTrans σ C) (conjTrans σ B) (conjTrans σ D) :=
  Matrix.ext fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ | Sum.inl _, Sum.inr _
    | Sum.inr _, Sum.inl _ | Sum.inr _, Sum.inr _ => rfl
/-- `conjTransSum` reverses block-matrix multiplication. -/
theorem conjTransSum_mul (σ : E →+* E) (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    conjTransSum σ (M * N) = conjTransSum σ N * conjTransSum σ M := by
  ext i j
  simp only [conjTransSum, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Skew-Hermiticity `(J_n)† = -J_n` and complex-structure square `J_n^2 = -I_{2n}`. -/
theorem splitSkewForm_skew_and_sq (σ : E →+* E) :
    conjTransSum σ (splitSkewForm n E) = -splitSkewForm n E ∧
      splitSkewForm n E * splitSkewForm n E = -1 := by
  have hneg1 : conjTrans σ (-1 : Matrix (Fin n) (Fin n) E) = -1 := by
    rw [(conjTrans_add_and_neg σ 1 1).2, conjTrans_one]
  refine ⟨?_, ?_⟩
  · dsimp only [splitSkewForm]
    rw [conjTransSum_fromBlocks, conjTrans_zero, conjTrans_one, hneg1, Matrix.fromBlocks_neg,
      neg_zero, neg_neg]
  · dsimp only [splitSkewForm]
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_zero]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
/-- A `2n × 2n` block matrix `g` preserves `J_n` if `g† * J_n * g = J_n`. -/
def PreservesSkewForm (σ : E →+* E) (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) : Prop :=
  conjTransSum σ g * splitSkewForm n E * g = splitSkewForm n E
/-- Identity preservation and multiplicative closure of `PreservesSkewForm`. -/
theorem preservesSkewForm_one_and_mul {σ : E →+* E}
    {g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E}
    (h₁ : PreservesSkewForm σ g₁) (h₂ : PreservesSkewForm σ g₂) :
    PreservesSkewForm σ (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) ∧
      PreservesSkewForm σ (g₁ * g₂) := by
  unfold PreservesSkewForm at *
  refine ⟨?_, ?_⟩
  · have h1 : conjTransSum σ (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) = 1 := by
      rw [← Matrix.fromBlocks_one, conjTransSum_fromBlocks]
      simp [Matrix.fromBlocks_one]
    rw [h1, one_mul, mul_one]
  · calc
      conjTransSum σ (g₁ * g₂) * splitSkewForm n E * (g₁ * g₂)
        = conjTransSum σ g₂ * (conjTransSum σ g₁ * splitSkewForm n E * g₁) * g₂ := by
            rw [conjTransSum_mul]
            simp only [Matrix.mul_assoc]
      _ = splitSkewForm n E := by rw [h₁, h₂]
/-- Siegel Levi block matrix `m_σ(A) = diag(A, (A†)⁻¹)` attached to `A ∈ GL_n(E)`. -/
def siegelLevi (σ : E →+* E) (A : (Matrix (Fin n) (Fin n) E)ˣ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks A.val 0 0 (unitConjInv σ A).val
/-- `siegelLevi` sends `1` to `1`. -/
@[scoped simp] theorem siegelLevi_one (σ : E →+* E) :
    siegelLevi σ (1 : (Matrix (Fin n) (Fin n) E)ˣ) = 1 := by
  simp [siegelLevi, unitConjInv, Matrix.fromBlocks_one]
/-- Multiplicativity `m_σ(A * B) = m_σ(A) * m_σ(B)` and two-sided inversion of `siegelLevi`. -/
theorem siegelLevi_mul_and_inv (σ : E →+* E) (A B : (Matrix (Fin n) (Fin n) E)ˣ) :
    siegelLevi σ (A * B) = siegelLevi σ A * siegelLevi σ B ∧
      siegelLevi σ A⁻¹ * siegelLevi σ A = 1 ∧ siegelLevi σ A * siegelLevi σ A⁻¹ = 1 := by
  have hmul : ∀ X Y : (Matrix (Fin n) (Fin n) E)ˣ,
      siegelLevi σ (X * Y) = siegelLevi σ X * siegelLevi σ Y := fun X Y ↦ by
    dsimp only [siegelLevi]
    rw [unitConjInv_mul]
    simp [Matrix.fromBlocks_multiply]
  exact ⟨hmul A B, by rw [← hmul, inv_mul_cancel, siegelLevi_one],
    by rw [← hmul, mul_inv_cancel, siegelLevi_one]⟩
/-- Every Siegel Levi matrix `m_σ(A)` preserves `J_n` when `σ` is involutive. -/
theorem preservesSkewForm_siegelLevi {σ : E →+* E} (hσ : IsRingInvolution σ)
    (A : (Matrix (Fin n) (Fin n) E)ˣ) : PreservesSkewForm σ (siegelLevi σ A) := by
  unfold PreservesSkewForm
  dsimp only [siegelLevi, splitSkewForm]
  rw [conjTransSum_fromBlocks]
  simp only [conjTrans_zero, unitConjInv_val, conjTrans_conjTrans hσ, Matrix.fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_zero]
  have htr : conjTrans σ A.val * conjTrans σ (↑A⁻¹ : Matrix (Fin n) (Fin n) E) = 1 := by
    rw [← conjTrans_mul, Units.inv_mul, conjTrans_one]
  rw [htr, neg_mul, Units.inv_mul]
/-- Siegel unipotent upper-triangular block matrix `u(B) = [[I_n, B], [0, I_n]]`. -/
def siegelUnip (B : Matrix (Fin n) (Fin n) E) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  Matrix.fromBlocks 1 B 0 1
/-- `siegelUnip 0` equals `1`. -/
@[scoped simp] theorem siegelUnip_zero : siegelUnip (0 : Matrix (Fin n) (Fin n) E) = 1 := by
  simp [siegelUnip, Matrix.fromBlocks_one]
/-- Additive-to-multiplicative group law `u(B₁ + B₂) = u(B₁) * u(B₂)` and inversion `u(-B)`. -/
theorem siegelUnip_add_and_neg (B₁ B₂ : Matrix (Fin n) (Fin n) E) :
    siegelUnip (B₁ + B₂) = siegelUnip B₁ * siegelUnip B₂ ∧
      siegelUnip (-B₁) * siegelUnip B₁ = 1 ∧ siegelUnip B₁ * siegelUnip (-B₁) = 1 := by
  have hadd : ∀ X Y : Matrix (Fin n) (Fin n) E,
      siegelUnip (X + Y) = siegelUnip X * siegelUnip Y := fun X Y ↦ by
    simp [siegelUnip, Matrix.fromBlocks_multiply, add_comm]
  exact ⟨hadd B₁ B₂, by rw [← hadd, neg_add_cancel, siegelUnip_zero],
    by rw [← hadd, add_neg_cancel, siegelUnip_zero]⟩
/-- If `B` is `σ`-Hermitian, then the Siegel unipotent matrix `u(B)` preserves `J_n`. -/
theorem preservesSkewForm_siegelUnip {σ : E →+* E} {B : Matrix (Fin n) (Fin n) E}
    (hB : IsHermitianMat σ B) : PreservesSkewForm σ (siegelUnip B) := by
  unfold PreservesSkewForm IsHermitianMat at *
  dsimp only [siegelUnip, splitSkewForm]
  rw [conjTransSum_fromBlocks]
  simp [conjTrans_one, conjTrans_zero, Matrix.fromBlocks_multiply, hB]
/-- Exact characterization: `u(B)` preserves `J_n` if and only if `B` is `σ`-Hermitian. -/
theorem preservesSkewForm_unip_iff {σ : E →+* E} (B : Matrix (Fin n) (Fin n) E) :
    PreservesSkewForm σ (siegelUnip B) ↔ IsHermitianMat σ B := by
  refine ⟨fun h ↦ ?_, preservesSkewForm_siegelUnip⟩
  unfold PreservesSkewForm at h
  dsimp only [siegelUnip, splitSkewForm] at h
  rw [conjTransSum_fromBlocks] at h
  simp only [conjTrans_one, conjTrans_zero, Matrix.fromBlocks_multiply, mul_zero, zero_mul,
    add_zero, zero_add, one_mul, mul_one, neg_mul, Matrix.fromBlocks_inj] at h
  refine Matrix.ext fun i j ↦ ?_
  have hij := congr_fun (congr_fun h.2.2.2 i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij
  exact (neg_add_eq_zero.mp hij).symm
/-- Levi conjugation action `m_σ(A) * u(B) * m_σ(A⁻¹) = u(A * B * A†)` on Siegel unipotents. -/
theorem siegelLevi_conj_siegelUnip (σ : E →+* E) (A : (Matrix (Fin n) (Fin n) E)ˣ)
    (B : Matrix (Fin n) (Fin n) E) :
    siegelLevi σ A * siegelUnip B * siegelLevi σ A⁻¹ =
      siegelUnip (A.val * B * conjTrans σ A.val) := by
  dsimp only [siegelLevi, siegelUnip]
  have hInv : (unitConjInv σ A⁻¹).val = conjTrans σ A.val := by simp [unitConjInv_val]
  simp only [hInv, Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    Units.mul_inv, (unitConjInv_mul_conjTrans σ A).1]
end UnitaryBlocksB
/-- Concrete coordinate pair `(A, B)` parameterizing `m_σ(A) * u(B)` in `P = M ⋉ N`. -/
structure SiegelBlockPair (n : ℕ) (E : Type*) [CommRing E] where
  /-- Invertible `n × n` Levi matrix unit `A ∈ GL_n(E)`. -/
  leviUnit : (Matrix (Fin n) (Fin n) E)ˣ
  /-- Upper-triangular `n × n` Siegel unipotent block `B ∈ M_n(E)`. -/
  unipMat : Matrix (Fin n) (Fin n) E
section UnitaryBlocksC
variable {n : ℕ} {E : Type*} [CommRing E]
/-- Extensionality for `SiegelBlockPair`. -/
@[scoped ext] theorem siegelBlockPair_ext {p₁ p₂ : SiegelBlockPair n E}
    (hL : p₁.leviUnit = p₂.leviUnit) (hU : p₁.unipMat = p₂.unipMat) : p₁ = p₂ :=
  congrArg₂ SiegelBlockPair.mk hL hU
/-- The `2n × 2n` Siegel parabolic matrix `m_σ(p.leviUnit) * u(p.unipMat)` realized by `p`. -/
def siegelParabolicMat (σ : E →+* E) (p : SiegelBlockPair n E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := siegelLevi σ p.leviUnit * siegelUnip p.unipMat
/-- Semidirect parabolic product `(A₁, B₁) ⋆ (A₂, B₂) = (A₁ A₂, A₂⁻¹ B₁ (A₂⁻¹)† + B₂)`. -/
def siegelPairMul (σ : E →+* E) (p₁ p₂ : SiegelBlockPair n E) : SiegelBlockPair n E where
  leviUnit := p₁.leviUnit * p₂.leviUnit
  unipMat := (↑p₂.leviUnit⁻¹ : Matrix (Fin n) (Fin n) E) * p₁.unipMat *
      (unitConjInv σ p₂.leviUnit).val + p₂.unipMat
/-- `siegelParabolicMat` is multiplicative under the semidirect product `siegelPairMul`. -/
theorem siegelParabolicMat_mul (σ : E →+* E) (p₁ p₂ : SiegelBlockPair n E) :
    siegelParabolicMat σ (siegelPairMul σ p₁ p₂) =
      siegelParabolicMat σ p₁ * siegelParabolicMat σ p₂ := by
  dsimp only [siegelParabolicMat, siegelPairMul]
  rw [(siegelLevi_mul_and_inv σ _ _).1, (siegelUnip_add_and_neg _ _).1]
  have hconj := siegelLevi_conj_siegelUnip σ p₂.leviUnit⁻¹ p₁.unipMat
  simp only [inv_inv, unitConjInv_val] at hconj ⊢
  rw [← hconj]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (siegelLevi σ p₁.leviUnit), (siegelLevi_mul_and_inv σ p₂.leviUnit 1).2.2,
    mul_one]
/-- Every Siegel parabolic element with `σ`-Hermitian unipotent component preserves `J_n`. -/
theorem preservesSkewForm_parabolic {σ : E →+* E} (hσ : IsRingInvolution σ)
    {p : SiegelBlockPair n E} (hU : IsHermitianMat σ p.unipMat) :
    PreservesSkewForm σ (siegelParabolicMat σ p) :=
  (preservesSkewForm_one_and_mul (preservesSkewForm_siegelLevi hσ p.leviUnit)
    (preservesSkewForm_siegelUnip hU)).2
/-- A matrix unit `g ∈ GL_n(E)` is unitary for the identity Hermitian form if `g† * g = I_n`. -/
def IsUnitaryUnit (σ : E →+* E) (g : (Matrix (Fin n) (Fin n) E)ˣ) : Prop :=
  conjTrans σ g.val * g.val = 1
/-- The identity unit of `GL_n(E)` satisfies `IsUnitaryUnit`. -/
theorem isUnitaryUnit_one (σ : E →+* E) :
    IsUnitaryUnit σ (1 : (Matrix (Fin n) (Fin n) E)ˣ) := by simp [IsUnitaryUnit]
/-- Unitary units are closed under multiplication and satisfy `(g†)⁻¹ = g`. -/
theorem isUnitaryUnit_mul_and_inv {σ : E →+* E} {g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ}
    (h₁ : IsUnitaryUnit σ g₁) (h₂ : IsUnitaryUnit σ g₂) :
    IsUnitaryUnit σ (g₁ * g₂) ∧ unitConjInv σ g₁ = g₁ := by
  unfold IsUnitaryUnit at *
  refine ⟨?_, Units.ext ?_⟩
  · rw [Units.val_mul, conjTrans_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (conjTrans σ g₁.val),
      h₁, one_mul, h₂]
  · rw [← mul_one (unitConjInv σ g₁).val, ← h₁, ← Matrix.mul_assoc,
      (unitConjInv_mul_conjTrans σ g₁).1, one_mul]
end UnitaryBlocksC
/-- Doubled split Hermitian signature matrix `diag(I_n, -I_n)` on `Fin n ⊕ Fin n`. -/
def doubledHermForm (n : ℕ) (E : Type*) [CommRing E] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks 1 0 0 (-1)
section UnitaryBlocksD
variable {n : ℕ} {E : Type*} [CommRing E]
/-- Block-diagonal doubling embedding `(g₁, g₂) ↦ diag(g₁, g₂)` of `GL_n(E) × GL_n(E)`. -/
def doubledEmbed (g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks g₁.val 0 0 g₂.val
/-- Unitary pairs `(g₁, g₂)` preserve the doubled Hermitian form `diag(I_n, -I_n)`. -/
theorem doubledEmbed_preserves_herm {σ : E →+* E} {g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ}
    (h₁ : IsUnitaryUnit σ g₁) (h₂ : IsUnitaryUnit σ g₂) :
    conjTransSum σ (doubledEmbed g₁ g₂) * doubledHermForm n E * doubledEmbed g₁ g₂ =
      doubledHermForm n E := by
  unfold IsUnitaryUnit at h₁ h₂
  dsimp only [doubledEmbed, doubledHermForm]
  rw [conjTransSum_fromBlocks]
  simp [Matrix.fromBlocks_multiply, h₁, h₂]
/-- Diagonal doubling embedding `g ↦ diag(g, g)` of `GL_n(E)` into `M_{2n}(E)`. -/
def diagDoubling (g : (Matrix (Fin n) (Fin n) E)ˣ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := doubledEmbed g g
/-- Doubling-Siegel compatibility: on unitary `g`, `diag(g, g) = siegelLevi σ g` and preserves
`J_n`. -/
theorem diagDoubling_siegel_compat {σ : E →+* E} (hσ : IsRingInvolution σ)
    {g : (Matrix (Fin n) (Fin n) E)ˣ} (hg : IsUnitaryUnit σ g) :
    PreservesSkewForm σ (diagDoubling g) ∧ diagDoubling g = siegelLevi σ g := by
  have hEq : diagDoubling g = siegelLevi σ g := by
    dsimp only [diagDoubling, doubledEmbed, siegelLevi]
    rw [(isUnitaryUnit_mul_and_inv hg hg).2]
  exact ⟨hEq ▸ preservesSkewForm_siegelLevi hσ g, hEq⟩
/-- For unitary `g₁`, `doubledEmbed g₁ g₂` preserves `J_n` if and only if `g₁ = g₂`. -/
theorem preservesSkewForm_doubled_iff {σ : E →+* E} (hσ : IsRingInvolution σ)
    {g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ} (h₁ : IsUnitaryUnit σ g₁) :
    PreservesSkewForm σ (doubledEmbed g₁ g₂) ↔ g₁ = g₂ := by
  refine ⟨fun hJ ↦ ?_, fun hEq ↦ hEq ▸ (diagDoubling_siegel_compat hσ h₁).1⟩
  unfold PreservesSkewForm IsUnitaryUnit at *
  dsimp only [doubledEmbed, splitSkewForm] at hJ
  rw [conjTransSum_fromBlocks] at hJ
  simp only [conjTrans_zero, Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, mul_neg, neg_zero, Matrix.fromBlocks_inj] at hJ
  have hg1inv : conjTrans σ g₁.val = (↑g₁⁻¹ : Matrix (Fin n) (Fin n) E) := by
    rw [← mul_one (conjTrans σ g₁.val), ← Units.mul_inv g₁, ← Matrix.mul_assoc, h₁, one_mul]
  apply Units.ext
  rw [← mul_one g₁.val, ← hJ.2.1, hg1inv, ← Matrix.mul_assoc, Units.mul_inv, one_mul]
end UnitaryBlocksD

/-! ### 2. Normalized Siegel intertwining operators, pole cancellation, and Gamma ratios -/

private theorem mat2_ext {R : Type*} (M N : Matrix (Fin 2) (Fin 2) R)
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N :=
  Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩,
    Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)
private theorem vec2_ext {R : Type*} (u v : Fin 2 → R)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Rational Gindikin-Karpelevich normalizing factor `P_num(X) / P_den(X)` over `[CharZero K]`. -/
structure RationalNormFactor (K : Type*) [Field K] [CharZero K] where
  /-- Local residue cardinality base parameter `q_v`. -/
  qBase : ℕ
  /-- Numerator polynomial `P_num(X)` in `X = q_v^{-s}`. -/
  numPoly : Polynomial K
  /-- Denominator polynomial `P_den(X)` in `X = q_v^{-s}`. -/
  denPoly : Polynomial K
/-- Extensionality for `RationalNormFactor`. -/
@[scoped ext] theorem rationalNormFactor_ext {K : Type*} [Field K] [CharZero K]
    {r₁ r₂ : RationalNormFactor K} (hq : r₁.qBase = r₂.qBase)
    (hn : r₁.numPoly = r₂.numPoly) (hd : r₁.denPoly = r₂.denPoly) : r₁ = r₂ :=
  match r₁, r₂, hq, hn, hd with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Evaluation `P_num(X) / P_den(X)` of a rational normalizing factor at `X ∈ K`. -/
noncomputable def evalNormFactor {K : Type*} [Field K] [CharZero K]
    (r : RationalNormFactor K) (X : K) : K := r.numPoly.eval X / r.denPoly.eval X
/-- Unramified first-order Euler normalizing factor `(1 - q⁻¹ a X) / (1 - a X)`. -/
noncomputable def eulerNormFactor (K : Type*) [Field K] [CharZero K] (q : ℕ) (a : K) :
    RationalNormFactor K :=
  ⟨q, 1 - Polynomial.C ((q : K)⁻¹ * a) * Polynomial.X, 1 - Polynomial.C a * Polynomial.X⟩
/-- Closed rational value `(1 - q⁻¹ a X) / (1 - a X)` of `eulerNormFactor`. -/
theorem eval_eulerNormFactor {K : Type*} [Field K] [CharZero K] (q : ℕ) (a X : K) :
    evalNormFactor (eulerNormFactor K q a) X = (1 - (q : K)⁻¹ * a * X) / (1 - a * X) := by
  simp [evalNormFactor, eulerNormFactor, mul_assoc]
/-- For `2 ≤ q` in characteristic zero, `denPoly.eval 1 = 0` while `numPoly.eval 1 ≠ 0`. -/
theorem eulerNormFactor_num_at_pole {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) :
    (eulerNormFactor K q 1).denPoly.eval 1 = 0 ∧
      (eulerNormFactor K q 1).numPoly.eval 1 ≠ 0 := by
  refine ⟨by simp [eulerNormFactor], fun hsub ↦ ?_⟩
  simp only [eulerNormFactor, mul_one, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one] at hsub
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : K) ≠ 1 := fun h1 ↦ by
    have hnat : q = 1 := Nat.cast_injective (by simpa using h1 : (q : K) = ((1 : ℕ) : K))
    omega
  have hmul := congr_arg ((q : K) * ·) ((sub_eq_zero.mp hsub).symm)
  rw [mul_inv_cancel₀ hq0, mul_one] at hmul
  exact hq1 hmul.symm
/-- Entrywise evaluation of a polynomial matrix `N` at spectral point `X ∈ K`. -/
noncomputable def evalPolyMat {m : ℕ} {K : Type*} [Field K]
    (N : Matrix (Fin m) (Fin m) (Polynomial K)) (X : K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (N i j).eval X
/-- Entrywise evaluation formula for `evalPolyMat`. -/
@[scoped simp] theorem evalPolyMat_apply {m : ℕ} {K : Type*} [Field K]
    (N : Matrix (Fin m) (Fin m) (Polynomial K)) (X : K) (i j : Fin m) :
    evalPolyMat N X i j = (N i j).eval X := rfl
/-- Holistic first-order pole cancellation of `(1 - a X)` in normalized polynomial matrices. -/
theorem holisticPoleCancel_mat {m : ℕ} {K : Type*} [Field K]
    (N : Matrix (Fin m) (Fin m) (Polynomial K)) (Pnum Qden : Polynomial K) (a X : K)
    (hPole : 1 - a * X ≠ 0) (hNum : Pnum.eval X ≠ 0) (hDen : Qden.eval X ≠ 0) :
    (Pnum.eval X / (((1 - Polynomial.C a * Polynomial.X) * Qden).eval X))⁻¹ •
      ((1 - a * X)⁻¹ • evalPolyMat N X) =
      (Qden.eval X / Pnum.eval X) • evalPolyMat N X := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, evalPolyMat_apply, smul_eq_mul]
  have hProd : (1 - a * X) * Qden.eval X ≠ 0 := mul_ne_zero hPole hDen
  field_simp [hPole, hNum, hDen, hProd]

/-- Concrete section-space intertwining operator frame on `Fin m → K` over `[CharZero K]`. -/
structure IntertwiningFrame (m : ℕ) (K : Type*) [Field K] [CharZero K] where
  /-- Local residue cardinality base parameter `q_v`. -/
  qBase : ℕ
  /-- Invertible spectral parameter `X = q_v^{-s} ∈ Kˣ`. -/
  spectralUnit : Kˣ
  /-- Unnormalized forward intertwining operator `M(X)` on `Fin m → K`. -/
  rawOp : (Fin m → K) →ₗ[K] (Fin m → K)
  /-- Unnormalized dual intertwining operator `M^∨(X⁻¹)` on `Fin m → K`. -/
  dualRawOp : (Fin m → K) →ₗ[K] (Fin m → K)
  /-- Forward normalizing scalar `r(X) ∈ K`. -/
  normScalar : K
  /-- Dual normalizing scalar `r^∨(X⁻¹) ∈ K`. -/
  dualNormScalar : K
/-- Extensionality for `IntertwiningFrame`. -/
@[scoped ext] theorem intertwiningFrame_ext {m : ℕ} {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : IntertwiningFrame m K}
    (hq : F₁.qBase = F₂.qBase) (hs : F₁.spectralUnit = F₂.spectralUnit)
    (hr : F₁.rawOp = F₂.rawOp) (hd : F₁.dualRawOp = F₂.dualRawOp)
    (hn : F₁.normScalar = F₂.normScalar) (hdn : F₁.dualNormScalar = F₂.dualNormScalar) :
    F₁ = F₂ :=
  match F₁, F₂, hq, hs, hr, hd, hn, hdn with
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl => rfl
/-- Normalized forward intertwining operator `M^*(X) = r(X)⁻¹ • M(X)`. -/
noncomputable def normIntertwiner {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : IntertwiningFrame m K) : (Fin m → K) →ₗ[K] (Fin m → K) := F.normScalar⁻¹ • F.rawOp
/-- Pointwise evaluation of `normIntertwiner`. -/
@[scoped simp] theorem normIntertwiner_apply {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : IntertwiningFrame m K) (f : Fin m → K) :
    normIntertwiner F f = F.normScalar⁻¹ • F.rawOp f := rfl
/-- Normalized dual intertwining operator `M^{*,∨}(X⁻¹) = r^∨(X⁻¹)⁻¹ • M^∨(X⁻¹)`. -/
noncomputable def dualNormIntertwiner {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : IntertwiningFrame m K) : (Fin m → K) →ₗ[K] (Fin m → K) :=
  F.dualNormScalar⁻¹ • F.dualRawOp
/-- Pointwise evaluation of `dualNormIntertwiner`. -/
@[scoped simp] theorem dualNormIntertwiner_apply {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : IntertwiningFrame m K) (f : Fin m → K) :
    dualNormIntertwiner F f = F.dualNormScalar⁻¹ • F.dualRawOp f := rfl
/-- Normalized involutivity predicate `M^{*,∨} ∘ M^* = id` and `M^* ∘ M^{*,∨} = id`. -/
def IsNormalizedInvolution {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : IntertwiningFrame m K) : Prop :=
  dualNormIntertwiner F ∘ₗ normIntertwiner F = LinearMap.id ∧
    normIntertwiner F ∘ₗ dualNormIntertwiner F = LinearMap.id
/-- Genuine non-scalarity predicate: there exists a section `v` that is not an eigenvector. -/
def IsNonScalarOp {m : ℕ} {K : Type*} [Field K]
    (T : (Fin m → K) →ₗ[K] (Fin m → K)) : Prop := ∃ v : Fin m → K, ∀ c : K, T v ≠ c • v
/-- General normalization involution theorem from raw composite scaling by `r(X) * r^∨(X⁻¹)`. -/
theorem isNormalizedInvolution_of_raw {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : IntertwiningFrame m K) (h1 : F.normScalar ≠ 0) (h2 : F.dualNormScalar ≠ 0)
    (hLeft : ∀ f : Fin m → K, F.dualRawOp (F.rawOp f) = (F.normScalar * F.dualNormScalar) • f)
    (hRight : ∀ f : Fin m → K, F.rawOp (F.dualRawOp f) = (F.normScalar * F.dualNormScalar) • f) :
    IsNormalizedInvolution F := by
  have hc1 : F.normScalar⁻¹ * (F.dualNormScalar⁻¹ * (F.normScalar * F.dualNormScalar)) = 1 := by
    field_simp [h1, h2]
  have hc2 : F.dualNormScalar⁻¹ * (F.normScalar⁻¹ * (F.normScalar * F.dualNormScalar)) = 1 := by
    field_simp [h1, h2]
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · simp [normIntertwiner_apply, dualNormIntertwiner_apply, hLeft, smul_smul, hc1]
  · simp [normIntertwiner_apply, dualNormIntertwiner_apply, hRight, smul_smul, hc2]

/-- Casselman's unnormalized `2 × 2` Iwahori intertwining matrix at residue base `q` and `X`. -/
noncomputable def iwahoriRawMat (K : Type*) [Field K] (q : ℕ) (X : K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![((1 - (q : K)⁻¹) * X) / (1 - X), 1], ![(q : K)⁻¹, (1 - (q : K)⁻¹) / (1 - X)]]
/-- Pole-cancelled normalized `2 × 2` Iwahori intertwining matrix `M^*(X) = r(X)⁻¹ M(X)`. -/
noncomputable def iwahoriRegMat (K : Type*) [Field K] (q : ℕ) (X : K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![((1 - (q : K)⁻¹) * X) / (1 - (q : K)⁻¹ * X), (1 - X) / (1 - (q : K)⁻¹ * X)],
    ![((q : K)⁻¹ * (1 - X)) / (1 - (q : K)⁻¹ * X), (1 - (q : K)⁻¹) / (1 - (q : K)⁻¹ * X)]]
/-- Holistic pole cancellation on the Iwahori section space away from `X = 1` and `X = q`. -/
theorem iwahoriPoleCancel {K : Type*} [Field K] [CharZero K] (q : ℕ) (X : K)
    (hX1 : 1 - X ≠ 0) (hXq : 1 - (q : K)⁻¹ * X ≠ 0) :
    evalNormFactor (eulerNormFactor K q 1) X ≠ 0 ∧
      (evalNormFactor (eulerNormFactor K q 1) X)⁻¹ • iwahoriRawMat K q X =
        iwahoriRegMat K q X := by
  rw [eval_eulerNormFactor]
  simp only [mul_one, one_mul]
  refine ⟨div_ne_zero hXq hX1, mat2_ext _ _ ?_ ?_ ?_ ?_⟩
  · simp only [iwahoriRawMat, iwahoriRegMat, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hX1]
  · simp only [iwahoriRawMat, iwahoriRegMat, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp [hX1]
  · simp only [iwahoriRawMat, iwahoriRegMat, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [hX1]
  · simp only [iwahoriRawMat, iwahoriRegMat, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp [hX1]
/-- Regularity at the cancelled pole `X = 1`: for every `2 ≤ q`, `iwahoriRegMat K q 1 = I_2`. -/
theorem iwahoriRegMat_at_one {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) :
    iwahoriRegMat K q 1 = 1 := by
  have hPole := (eulerNormFactor_num_at_pole (K := K) hq).2
  simp only [eulerNormFactor, mul_one, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hPole
  refine mat2_ext _ _ ?_ (by simp [iwahoriRegMat]) (by simp [iwahoriRegMat]) ?_
  · simp [iwahoriRegMat, div_self hPole]
  · simp [iwahoriRegMat, div_self hPole]
/-- Non-scalarity of the normalized Iwahori intertwining operator for `2 ≤ q` and `X ≠ 1`. -/
theorem isNonScalarOp_iwahoriReg {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    {X : K} (hX1 : 1 - X ≠ 0) (hXq : 1 - (q : K)⁻¹ * X ≠ 0) :
    IsNonScalarOp (Matrix.mulVecLin (iwahoriRegMat K q X)) := by
  refine ⟨![1, 0], fun c hc ↦ ?_⟩
  have h1 := congr_fun hc 1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    iwahoriRegMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at h1
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_ne_zero (mul_ne_zero (inv_ne_zero hq0) hX1) hXq h1
/-- Exact matrix involution `M^*(X⁻¹) * M^*(X) = I_2` for `iwahoriRegMat` with `2 ≤ q`. -/
theorem iwahoriRegMat_involution {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    (X : Kˣ) (hXq : 1 - (q : K)⁻¹ * X.val ≠ 0) (hXiq : 1 - (q : K)⁻¹ * (↑X⁻¹ : K) ≠ 0) :
    (q : K) ≠ 0 ∧ iwahoriRegMat K q (↑X⁻¹ : K) * iwahoriRegMat K q X.val = 1 := by
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hInvMul : (↑X⁻¹ : K) * X.val = 1 := Units.inv_mul X
  have hDen : (1 - (q : K)⁻¹ * (↑X⁻¹ : K)) * (1 - (q : K)⁻¹ * X.val) ≠ 0 := mul_ne_zero hXiq hXq
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hDiag : (1 - (q : K)⁻¹) ^ 2 * ((↑X⁻¹ : K) * X.val) +
      (q : K)⁻¹ * (1 - X.val - (↑X⁻¹ : K) + (↑X⁻¹ : K) * X.val) =
      (1 - (q : K)⁻¹ * (↑X⁻¹ : K)) * (1 - (q : K)⁻¹ * X.val) := by
    have hR : (1 - (q : K)⁻¹ * (↑X⁻¹ : K)) * (1 - (q : K)⁻¹ * X.val) =
        1 - (q : K)⁻¹ * X.val - (q : K)⁻¹ * (↑X⁻¹ : K) +
          (q : K)⁻¹ ^ 2 * ((↑X⁻¹ : K) * X.val) := by ring
    rw [hR, hInvMul]
    ring
  refine ⟨hq0, mat2_ext _ _ ?_ ?_ ?_ ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      div_mul_div_comm, ← add_div]
    rw [div_eq_one_iff_eq hDen, ← hDiag]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne h01, div_mul_div_comm, ← add_div]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    calc
      (1 - (q : K)⁻¹) * (↑X⁻¹ : K) * (1 - X.val) + (1 - (↑X⁻¹ : K)) * (1 - (q : K)⁻¹)
        = (1 - (q : K)⁻¹) * (1 - (↑X⁻¹ : K) * X.val) := by ring
      _ = 0 := by rw [hInvMul, sub_self, mul_zero]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne h10, div_mul_div_comm, ← add_div]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    calc
      (q : K)⁻¹ * (1 - (↑X⁻¹ : K)) * ((1 - (q : K)⁻¹) * X.val) +
          (1 - (q : K)⁻¹) * ((q : K)⁻¹ * (1 - X.val))
        = (q : K)⁻¹ * (1 - (q : K)⁻¹) * (1 - (↑X⁻¹ : K) * X.val) := by ring
      _ = 0 := by rw [hInvMul, sub_self, mul_zero]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      div_mul_div_comm, ← add_div]
    rw [div_eq_one_iff_eq hDen]
    calc
      (q : K)⁻¹ * (1 - (↑X⁻¹ : K)) * (1 - X.val) + (1 - (q : K)⁻¹) * (1 - (q : K)⁻¹)
        = (1 - (q : K)⁻¹) ^ 2 * 1 + (q : K)⁻¹ * (1 - X.val - (↑X⁻¹ : K) + (↑X⁻¹ : K) * X.val) := by
            ring
      _ = (1 - (q : K)⁻¹) ^ 2 * ((↑X⁻¹ : K) * X.val) +
            (q : K)⁻¹ * (1 - X.val - (↑X⁻¹ : K) + (↑X⁻¹ : K) * X.val) := by rw [hInvMul]
      _ = (1 - (q : K)⁻¹ * (↑X⁻¹ : K)) * (1 - (q : K)⁻¹ * X.val) := hDiag
/-- Unramified spherical section `Φ_sph = (1, 1)` in the `2`-dimensional Iwahori space. -/
def iwahoriSphVec (K : Type*) [Field K] : Fin 2 → K := ![1, 1]
/-- Gindikin-Karpelevich spherical action `M(X) Φ_sph = r(X) • Φ_sph` and `M^*(X) Φ_sph = Φ_sph`. -/
theorem iwahoriSphVec_eigen {K : Type*} [Field K] [CharZero K] (q : ℕ) (X : K)
    (hX1 : 1 - X ≠ 0) (hXq : 1 - (q : K)⁻¹ * X ≠ 0) :
    Matrix.mulVecLin (iwahoriRawMat K q X) (iwahoriSphVec K) =
        evalNormFactor (eulerNormFactor K q 1) X • iwahoriSphVec K ∧
      Matrix.mulVecLin (iwahoriRegMat K q X) (iwahoriSphVec K) = iwahoriSphVec K := by
  rw [eval_eulerNormFactor]
  simp only [mul_one, one_mul]
  refine ⟨vec2_ext _ _ ?_ ?_, vec2_ext _ _ ?_ ?_⟩
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      iwahoriRawMat, iwahoriSphVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, Pi.smul_apply, smul_eq_mul, div_add_one hX1]
    exact congrArg (· / (1 - X)) (by ring)
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      iwahoriRawMat, iwahoriSphVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, Pi.smul_apply, smul_eq_mul, add_div' _ _ _ hX1]
    exact congrArg (· / (1 - X)) (by ring)
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      iwahoriRegMat, iwahoriSphVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, ← add_div]
    exact (div_eq_one_iff_eq hXq).mpr (by ring)
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      iwahoriRegMat, iwahoriSphVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, ← add_div]
    exact (div_eq_one_iff_eq hXq).mpr (by ring)
/-- Steinberg anti-spherical linear functional `Φ ↦ Φ 0 - Φ 1` on `Fin 2 → K`. -/
def steinbergFunc (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] K where
  toFun Φ := Φ 0 - Φ 1
  map_add' f g := by
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Evaluation of `steinbergFunc`. -/
@[scoped simp] theorem steinbergFunc_apply {K : Type*} [Field K] (Φ : Fin 2 → K) :
    steinbergFunc K Φ = Φ 0 - Φ 1 := rfl
/-- Pulling back `steinbergFunc` along `iwahoriRegMat K q X` scales by `(X - q⁻¹) / (1 - q⁻¹ X)`. -/
theorem steinberg_comp_iwahoriReg {K : Type*} [Field K] (q : ℕ) (X : K)
    (hXq : 1 - (q : K)⁻¹ * X ≠ 0) (Φ : Fin 2 → K) :
    steinbergFunc K (Matrix.mulVecLin (iwahoriRegMat K q X) Φ) =
      ((X - (q : K)⁻¹) / (1 - (q : K)⁻¹ * X)) * steinbergFunc K Φ := by
  simp only [steinbergFunc_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, div_mul_eq_mul_div, ← add_div, ← sub_div]
  exact (div_eq_div_iff hXq hXq).mpr (by ring)
/-- Canonical Casselman-Iwahori `IntertwiningFrame` at residue base `q` and `X ∈ Kˣ`. -/
noncomputable def iwahoriFrame (K : Type*) [Field K] [CharZero K] (q : ℕ) (X : Kˣ) :
    IntertwiningFrame 2 K :=
  ⟨q, X, Matrix.mulVecLin (iwahoriRawMat K q X.val),
    Matrix.mulVecLin (iwahoriRawMat K q (↑X⁻¹ : K)),
    evalNormFactor (eulerNormFactor K q 1) X.val,
    evalNormFactor (eulerNormFactor K q 1) (↑X⁻¹ : K)⟩
/-- Away from `X = 1` and `X = q`, `normIntertwiner (iwahoriFrame K q X)` equals
`Matrix.mulVecLin (iwahoriRegMat K q X.val)`. -/
theorem normIntertwiner_iwahoriFrame {K : Type*} [Field K] [CharZero K] (q : ℕ) (X : Kˣ)
    (hX1 : 1 - X.val ≠ 0) (hXq : 1 - (q : K)⁻¹ * X.val ≠ 0) :
    normIntertwiner (iwahoriFrame K q X) = Matrix.mulVecLin (iwahoriRegMat K q X.val) :=
  LinearMap.ext fun f ↦ by
    rw [normIntertwiner_apply]
    dsimp only [iwahoriFrame]
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.smul_mulVec,
      (iwahoriPoleCancel q X.val hX1 hXq).2]
/-- Normalized involutivity of `iwahoriFrame K q X` for every `2 ≤ q` and non-polar `X ∈ Kˣ`. -/
theorem isNormalizedInv_iwahoriFrame {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    (X : Kˣ) (hX1 : 1 - X.val ≠ 0) (hXq : 1 - (q : K)⁻¹ * X.val ≠ 0)
    (hXiq : 1 - (q : K)⁻¹ * (↑X⁻¹ : K) ≠ 0) :
    IsNormalizedInvolution (iwahoriFrame K q X) := by
  have hXi1 : 1 - (↑X⁻¹ : K) ≠ 0 := fun h0 ↦ by
    have hmul := congr_arg (X.val * ·) ((sub_eq_zero.mp h0).symm)
    rw [Units.mul_inv, mul_one] at hmul
    exact hX1 (by rw [← hmul, sub_self])
  have hFwd := normIntertwiner_iwahoriFrame q X hX1 hXq
  have hDual : dualNormIntertwiner (iwahoriFrame K q X) =
      Matrix.mulVecLin (iwahoriRegMat K q (↑X⁻¹ : K)) := LinearMap.ext fun f ↦ by
    rw [dualNormIntertwiner_apply]
    dsimp only [iwahoriFrame]
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.smul_mulVec,
      (iwahoriPoleCancel q (↑X⁻¹ : K) hXi1 hXiq).2]
  have hRev := (iwahoriRegMat_involution hq X⁻¹ hXiq (by simpa using hXq)).2
  simp only [inv_inv] at hRev
  exact ⟨by rw [hFwd, hDual, ← Matrix.mulVecLin_mul, (iwahoriRegMat_involution hq X hXq hXiq).2,
    Matrix.mulVecLin_one], by rw [hFwd, hDual, ← Matrix.mulVecLin_mul, hRev, Matrix.mulVecLin_one]⟩
/-- Archimedean rising Pochhammer Gamma-shift product `∏_{k = 0}^{m - 1} (s + k)`. -/
def archShiftProd {K : Type*} [Field K] (s : K) (m : ℕ) : K :=
  ∏ k ∈ Finset.range m, (s + (k : K))
/-- Empty archimedean Gamma-shift product equals `1`. -/
@[scoped simp] theorem archShiftProd_zero {K : Type*} [Field K] (s : K) :
    archShiftProd s 0 = 1 := by simp [archShiftProd]
/-- Step recurrence `archShiftProd s (m + 1) = archShiftProd s m * (s + m)`. -/
theorem archShiftProd_succ {K : Type*} [Field K] (s : K) (m : ℕ) :
    archShiftProd s (m + 1) = archShiftProd s m * (s + (m : K)) := by
  simp [archShiftProd, Finset.prod_range_succ]
/-- Telescoping shift ratio `(s + m) / s` and non-vanishing under non-polar guard `s + k ≠ 0`. -/
theorem archShiftProd_step_ratio {K : Type*} [Field K] {s : K} {m : ℕ}
    (hm : 1 ≤ m) (hNonPolar : ∀ k ∈ Finset.range m, s + (k : K) ≠ 0) :
    archShiftProd s m ≠ 0 ∧
      archShiftProd (s + 1) m / archShiftProd s m = (s + (m : K)) / s := by
  have hs0 : s ≠ 0 := by simpa using hNonPolar 0 (Finset.mem_range.mpr (by omega))
  have hDen : archShiftProd s m ≠ 0 := Finset.prod_ne_zero_iff.mpr hNonPolar
  have hTel : ∀ n : ℕ, archShiftProd (s + 1) n * s = (s + (n : K)) * archShiftProd s n := by
    intro n
    induction n with
    | zero => simp [archShiftProd_zero]
    | succ n ih =>
      rw [archShiftProd_succ, archShiftProd_succ]
      push_cast
      calc
        archShiftProd (s + 1) n * (s + 1 + (n : K)) * s
          = (archShiftProd (s + 1) n * s) * (s + (n : K) + 1) := by ring
        _ = ((s + (n : K)) * archShiftProd s n) * (s + (n : K) + 1) := by rw [ih]
        _ = (s + ((n : K) + 1)) * (archShiftProd s n * (s + (n : K))) := by ring
  exact ⟨hDen, (div_eq_div_iff hDen hs0).mpr (hTel m)⟩
/-- Archimedean half-integer Gamma-shift ratio `(∏ (s - 1/2 - k)) / (∏ (s + 1/2 + k))`. -/
noncomputable def archGammaRatio {K : Type*} [Field K] [CharZero K] (s : K) (m : ℕ) : K :=
  (∏ k ∈ Finset.range m, (s - (1 : K) / (Units.mk0 (2 : K) two_ne_zero).val - (k : K))) /
    (∏ k ∈ Finset.range m, (s + (1 : K) / (Units.mk0 (2 : K) two_ne_zero).val + (k : K)))
/-- Archimedean Gamma-ratio involution `r_{∞, m}(s) * r_{∞, m}(-s) = 1` away from poles. -/
theorem archGammaRatio_involution {K : Type*} [Field K] [CharZero K] {s : K} {m : ℕ}
    (hPos : ∀ k ∈ Finset.range m, s + (1 : K) / 2 + (k : K) ≠ 0)
    (hNeg : ∀ k ∈ Finset.range m, -s + (1 : K) / 2 + (k : K) ≠ 0) :
    archGammaRatio s m * archGammaRatio (-s) m = 1 := by
  dsimp only [archGammaRatio, Units.val_mk0]
  rw [div_mul_div_comm]
  have hDen := mul_ne_zero (Finset.prod_ne_zero_iff.mpr hPos) (Finset.prod_ne_zero_iff.mpr hNeg)
  rw [div_eq_one_iff_eq hDen, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-! ### 3. Doubling zeta integrals, Theorem 3 proportionality, and functional involution -/

/-- Canonical contragredient representation `ρ^∨(g)(φ)(w) = φ(ρ(g⁻¹) w)` on `W →ₗ[K] K`. -/
def contragredientRep (G : Type*) [Group G] (K : Type*) [Field K]
    (W : Type*) [AddCommGroup W] [Module K W]
    (ρ : G →* (W →ₗ[K] W)) : G →* ((W →ₗ[K] K) →ₗ[K] (W →ₗ[K] K)) where
  toFun g :=
    { toFun := fun φ ↦ φ.comp (ρ g⁻¹)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_inv_rev]
/-- Pointwise evaluation of `contragredientRep`. -/
@[scoped simp] theorem contragredientRep_apply {G : Type*} [Group G]
    {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : G →* (W →ₗ[K] W)) (g : G) (φ : W →ₗ[K] K) (w : W) :
    contragredientRep G K W ρ g φ w = φ (ρ g⁻¹ w) := rfl
/-- Canonical bilinear evaluation pairing `(w, φ) ↦ φ w` between `W` and `W →ₗ[K] K`. -/
def canonicalDualPair (K : Type*) [Field K]
    (W : Type*) [AddCommGroup W] [Module K W] : W →ₗ[K] (W →ₗ[K] K) →ₗ[K] K :=
  LinearMap.flip LinearMap.id
/-- Pointwise evaluation of `canonicalDualPair`. -/
@[scoped simp] theorem canonicalDualPair_apply {K : Type*} [Field K]
    {W : Type*} [AddCommGroup W] [Module K W] (w : W) (φ : W →ₗ[K] K) :
    canonicalDualPair K W w φ = φ w := rfl
/-- Diagonal `G`-invariance `B (ρ(g) v₁) (ρ^∨(g) v₂) = B v₁ v₂` of a bilinear pairing. -/
def IsInvariantPairing {G : Type*} [Group G] {K : Type*} [Field K]
    {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (ρ : G →* (W →ₗ[K] W)) (ρDual : G →* (W' →ₗ[K] W')) (B : W →ₗ[K] W' →ₗ[K] K) : Prop :=
  ∀ (g : G) (v₁ : W) (v₂ : W'), B (ρ g v₁) (ρDual g v₂) = B v₁ v₂
/-- `canonicalDualPair` is `G`-invariant for any representation `ρ` and its contragredient. -/
theorem isInvariantPairing_canonical {G : Type*} [Group G] {K : Type*} [Field K]
    {W : Type*} [AddCommGroup W] [Module K W] (ρ : G →* (W →ₗ[K] W)) :
    IsInvariantPairing ρ (contragredientRep G K W ρ) (canonicalDualPair K W) := fun g v₁ φ ↦ by
  simp only [canonicalDualPair_apply, contragredientRep_apply]
  change φ ((ρ g⁻¹ * ρ g) v₁) = φ v₁
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

section OrbitalZeta
variable {G : Type*} [Group G] {K : Type*} [Field K]
  {W W' Sec : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W'] [AddCommGroup Sec] [Module K Sec]

/-- Matrix coefficient `g ↦ B (ρ(g) v₁) v₂` associated with `ρ` and pairing `B`. -/
def matrixCoeff (ρ : G →* (W →ₗ[K] W)) (B : W →ₗ[K] W' →ₗ[K] K)
    (v₁ : W) (v₂ : W') (g : G) : K := B (ρ g v₁) v₂
/-- Evaluation of `matrixCoeff`. -/
@[scoped simp] theorem matrixCoeff_apply (ρ : G →* (W →ₗ[K] W)) (B : W →ₗ[K] W' →ₗ[K] K)
    (v₁ : W) (v₂ : W') (g : G) : matrixCoeff ρ B v₁ v₂ g = B (ρ g v₁) v₂ := rfl
/-- Right- and left-translation equivariance laws for `matrixCoeff`. -/
theorem matrixCoeff_translations {ρ : G →* (W →ₗ[K] W)} {ρDual : G →* (W' →ₗ[K] W')}
    {B : W →ₗ[K] W' →ₗ[K] K} (hInv : IsInvariantPairing ρ ρDual B)
    (v₁ : W) (v₂ : W') (g h : G) :
    matrixCoeff ρ B v₁ v₂ (g * h) = matrixCoeff ρ B (ρ h v₁) v₂ g ∧
      matrixCoeff ρ B v₁ v₂ (h⁻¹ * g) = matrixCoeff ρ B v₁ (ρDual h v₂) g := by
  refine ⟨by simp [matrixCoeff_apply, map_mul], ?_⟩
  rw [matrixCoeff_apply, matrixCoeff_apply, map_mul]
  change B (ρ h⁻¹ (ρ g v₁)) v₂ = B (ρ g v₁) (ρDual h v₂)
  rw [← hInv h (ρ h⁻¹ (ρ g v₁)) v₂]
  change B ((ρ h * ρ h⁻¹) (ρ g v₁)) (ρDual h v₂) = _
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl
/-- Concrete local doubling zeta integral `Z_v(s, Φ, v₁, v₂)` over `Finset G`. -/
def doublingZeta (supp : Finset G) (ρ : G →* (W →ₗ[K] W)) (B : W →ₗ[K] W' →ₗ[K] K)
    (ev : K → Sec →ₗ[K] (G → K)) (s : K) (Φ : Sec) (v₁ : W) (v₂ : W') : K :=
  ∑ g ∈ supp, ev s Φ g * matrixCoeff ρ B v₁ v₂ g
/-- Trilinearity of `doublingZeta` in the section `Φ` and representation vectors `v₁, v₂`. -/
theorem doublingZeta_trilinear (supp : Finset G) (ρ : G →* (W →ₗ[K] W))
    (B : W →ₗ[K] W' →ₗ[K] K) (ev : K → Sec →ₗ[K] (G → K)) (s c : K)
    (Φ₁ Φ₂ : Sec) (v₁ w₁ : W) (v₂ w₂ : W') :
    doublingZeta supp ρ B ev s (c • Φ₁ + Φ₂) v₁ v₂ =
        c * doublingZeta supp ρ B ev s Φ₁ v₁ v₂ + doublingZeta supp ρ B ev s Φ₂ v₁ v₂ ∧
      doublingZeta supp ρ B ev s Φ₁ (v₁ + w₁) v₂ =
        doublingZeta supp ρ B ev s Φ₁ v₁ v₂ + doublingZeta supp ρ B ev s Φ₁ w₁ v₂ ∧
      doublingZeta supp ρ B ev s Φ₁ v₁ (v₂ + w₂) =
        doublingZeta supp ρ B ev s Φ₁ v₁ v₂ + doublingZeta supp ρ B ev s Φ₁ v₁ w₂ :=
  ⟨by simp only [doublingZeta, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum],
   by simp only [doublingZeta, matrixCoeff_apply, map_add, LinearMap.add_apply, mul_add,
    Finset.sum_add_distrib],
   by simp only [doublingZeta, matrixCoeff_apply, map_add, mul_add, Finset.sum_add_distrib]⟩
/-- Right `G`-equivariance of `doublingZeta` on right-`h`-invariant orbital supports. -/
theorem doublingZeta_right_equivar (supp : Finset G) (ρ : G →* (W →ₗ[K] W))
    (B : W →ₗ[K] W' →ₗ[K] K) (ev : K → Sec →ₗ[K] (G → K)) (s : K) (h : G)
    (hSupp : ∀ g : G, g ∈ supp ↔ g * h ∈ supp)
    (Φ Φh : Sec) (hShift : ∀ g : G, ev s Φh g = ev s Φ (g * h)) (v₁ : W) (v₂ : W') :
    doublingZeta supp ρ B ev s Φh (ρ h v₁) v₂ = doublingZeta supp ρ B ev s Φ v₁ v₂ := by
  dsimp only [doublingZeta]
  refine Finset.sum_bij (fun g _ ↦ g * h) (fun g hg ↦ (hSupp g).mp hg)
    (fun _ _ _ _ hEq ↦ mul_right_cancel hEq) (fun y hy ↦ ⟨y * h⁻¹, ?_, inv_mul_cancel_right y h⟩)
    (fun g _ ↦ by simp [hShift g, matrixCoeff_apply, map_mul])
  exact (hSupp (y * h⁻¹)).mpr (by simpa using hy)
/-- Left `G`-equivariance of `doublingZeta` under `IsInvariantPairing ρ ρDual B`. -/
theorem doublingZeta_left_equivar (supp : Finset G)
    {ρ : G →* (W →ₗ[K] W)} {ρDual : G →* (W' →ₗ[K] W')}
    {B : W →ₗ[K] W' →ₗ[K] K} (hInv : IsInvariantPairing ρ ρDual B)
    (ev : K → Sec →ₗ[K] (G → K)) (s : K) (h : G)
    (hSupp : ∀ g : G, g ∈ supp ↔ h⁻¹ * g ∈ supp)
    (Φ Φh : Sec) (hShift : ∀ g : G, ev s Φh g = ev s Φ (h⁻¹ * g)) (v₁ : W) (v₂ : W') :
    doublingZeta supp ρ B ev s Φh v₁ (ρDual h v₂) = doublingZeta supp ρ B ev s Φ v₁ v₂ := by
  dsimp only [doublingZeta]
  refine Finset.sum_bij (fun g _ ↦ h⁻¹ * g) (fun g hg ↦ (hSupp g).mp hg)
    (fun _ _ _ _ hEq ↦ mul_left_cancel hEq) (fun y hy ↦ ⟨h * y, ?_, inv_mul_cancel_left h y⟩)
    (fun g _ ↦ by rw [hShift g, (matrixCoeff_translations hInv v₁ v₂ g h).2])
  exact (hSupp (h * y)).mpr (by simpa using hy)
end OrbitalZeta

/-- Multiplicity-one Wronskian rank-at-most-one relation between `Z₁` and `Z₂`. -/
def IsZetaRankOne {K : Type*} [Field K] {Sec W W' : Type*}
    (Z₁ Z₂ : Sec → W → W' → K) : Prop :=
  ∀ (Φ Ψ : Sec) (v₁ w₁ : W) (v₂ w₂ : W'),
    Z₂ Φ v₁ v₂ * Z₁ Ψ w₁ w₂ = Z₁ Φ v₁ v₂ * Z₂ Ψ w₁ w₂
/-- Doubling proportionality relation `Z₂(Φ, v₁, v₂) = γ * Z₁(Φ, v₁, v₂)` with scalar `γ ∈ K`. -/
def IsDoublingProportional {K : Type*} [Field K] {Sec W W' : Type*}
    (Z₁ Z₂ : Sec → W → W' → K) (γ : K) : Prop :=
  ∀ (Φ : Sec) (v₁ : W) (v₂ : W'), Z₂ Φ v₁ v₂ = γ * Z₁ Φ v₁ v₂
/-- Lapid-Rallis Theorem 3(1): unique gamma scalar `γ ∈ K` for `IsDoublingProportional Z₁ Z₂ γ`. -/
theorem lapidRallis_proportionality {K : Type*} [Field K] {Sec W W' : Type*}
    {Z₁ Z₂ : Sec → W → W' → K} (hRank : IsZetaRankOne Z₁ Z₂)
    {Φ₀ : Sec} {u₁ : W} {u₂ : W'} (hNonZero : Z₁ Φ₀ u₁ u₂ ≠ 0) :
    ∃! γ : K, IsDoublingProportional Z₁ Z₂ γ :=
  ⟨Z₂ Φ₀ u₁ u₂ / Z₁ Φ₀ u₁ u₂,
    fun Φ v₁ v₂ ↦ by rw [div_mul_eq_mul_div, eq_div_iff hNonZero, hRank Φ Φ₀ v₁ u₁ v₂ u₂, mul_comm],
    fun _ hγ' ↦ by rw [eq_div_iff hNonZero, ← hγ' Φ₀ u₁ u₂]⟩
/-- Witness extraction formula `γ = Z₂(Φ₀, u₁, u₂) / Z₁(Φ₀, u₁, u₂)` and test-datum independence. -/
theorem lapidRallis_gamma_formula {K : Type*} [Field K] {Sec W W' : Type*}
    {Z₁ Z₂ : Sec → W → W' → K} (hRank : IsZetaRankOne Z₁ Z₂) {γ : K}
    (hProp : IsDoublingProportional Z₁ Z₂ γ)
    {Φ₀ Ψ₀ : Sec} {u₁ w₁ : W} {u₂ w₂ : W'}
    (h₀ : Z₁ Φ₀ u₁ u₂ ≠ 0) (h₁ : Z₁ Ψ₀ w₁ w₂ ≠ 0) :
    γ = Z₂ Φ₀ u₁ u₂ / Z₁ Φ₀ u₁ u₂ ∧
      Z₂ Φ₀ u₁ u₂ / Z₁ Φ₀ u₁ u₂ = Z₂ Ψ₀ w₁ w₂ / Z₁ Ψ₀ w₁ w₂ :=
  ⟨by rw [eq_div_iff h₀, ← hProp Φ₀ u₁ u₂],
   (div_eq_div_iff h₀ h₁).mpr ((hRank Φ₀ Ψ₀ u₁ w₁ u₂ w₂).trans (mul_comm _ _))⟩
/-- Critical-line shift equivalence `s ↦ s + 1/2` with inverse `w ↦ w - 1/2`. -/
noncomputable def criticalShiftEquiv (K : Type*) [Field K] [CharZero K] : K ≃ K :=
  { toFun := fun s ↦ s + (1 : K) / 2, invFun := fun w ↦ w - (1 : K) / 2,
    left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring }
/-- Inverse evaluation of `criticalShiftEquiv`. -/
@[scoped simp] theorem criticalShiftEquiv_symm {K : Type*} [Field K] [CharZero K] (w : K) :
    (criticalShiftEquiv K).symm w = w - (1 : K) / 2 := rfl
/-- Critical reflection `-(w - 1/2) + 1/2 = 1 - w` and center `1 - 1/2 = 1/2` in `[CharZero K]`. -/
theorem criticalShift_mirror {K : Type*} [Field K] [CharZero K] (w : K) :
    -((criticalShiftEquiv K).symm w) + (1 : K) / 2 = 1 - w ∧
      (1 : K) - (1 : K) / 2 = (1 : K) / 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [criticalShiftEquiv_symm]
    field_simp [h2]
    ring
  · field_simp [h2]
    ring
/-- Critical-line gamma functional involution transported along `criticalShiftEquiv`. -/
def IsGammaInvolution {K : Type*} [Field K] [CharZero K] (γ γDual : K → K) (w : K) : Prop :=
  γ (criticalShiftEquiv K ((criticalShiftEquiv K).symm w)) *
    γDual (criticalShiftEquiv K (-((criticalShiftEquiv K).symm w))) = 1
/-- Characterization `IsGammaInvolution γ γDual w ↔ γ(w) * γ^∨(1 - w) = 1` over `[CharZero K]`. -/
@[scoped simp] theorem isGammaInvolution_iff {K : Type*} [Field K] [CharZero K]
    (γ γDual : K → K) (w : K) :
    IsGammaInvolution γ γDual w ↔ γ w * γDual (1 - w) = 1 := by
  unfold IsGammaInvolution
  change γ ((criticalShiftEquiv K).symm w + (1 : K) / 2) *
      γDual (-((criticalShiftEquiv K).symm w) + (1 : K) / 2) = 1 ↔ _
  have hw : (criticalShiftEquiv K).symm w + (1 : K) / 2 = w := by
    rw [criticalShiftEquiv_symm]
    ring
  rw [hw, (criticalShift_mirror w).1]
/-- Lapid-Rallis Theorem 3(2) in `s`: `γ(s + 1/2) * γ^∨(-s + 1/2) = 1`, `γ(s + 1/2) ≠ 0`, and
characteristic-zero shift-sum identity `(s + 1/2) + (-s + 1/2) = 1`. -/
theorem lapidRallis_involution_s {K : Type*} [Field K] [CharZero K]
    {Sec Sec' W W' : Type*} [AddCommGroup Sec] [Module K Sec] [AddCommGroup Sec'] [Module K Sec']
    (Z : K → Sec → W → W' → K) (ZDual : K → Sec' → W → W' → K)
    (Mstar : K → Sec →ₗ[K] Sec') (MstarDual : K → Sec' →ₗ[K] Sec)
    (γ γDual : K → K) (s : K)
    (hFwd : ∀ (Φ : Sec) (v₁ : W) (v₂ : W'),
      ZDual (-s) (Mstar s Φ) v₁ v₂ = γ (s + (1 : K) / 2) * Z s Φ v₁ v₂)
    (hBwd : ∀ (Ψ : Sec') (v₁ : W) (v₂ : W'),
      Z s (MstarDual (-s) Ψ) v₁ v₂ = γDual (-s + (1 : K) / 2) * ZDual (-s) Ψ v₁ v₂)
    (hInv : ∀ Φ : Sec, MstarDual (-s) (Mstar s Φ) = Φ)
    {Φ₀ : Sec} {u₁ : W} {u₂ : W'} (hNonZero : Z s Φ₀ u₁ u₂ ≠ 0) :
    γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2) = 1 ∧ γ (s + (1 : K) / 2) ≠ 0 ∧
      (s + (1 : K) / 2) + (-s + (1 : K) / 2) = 1 := by
  have hIter : Z s Φ₀ u₁ u₂ =
      (γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2)) * Z s Φ₀ u₁ u₂ := by
    calc
      Z s Φ₀ u₁ u₂ = Z s (MstarDual (-s) (Mstar s Φ₀)) u₁ u₂ := by rw [hInv Φ₀]
      _ = γDual (-s + (1 : K) / 2) * (γ (s + (1 : K) / 2) * Z s Φ₀ u₁ u₂) := by rw [hBwd, hFwd]
      _ = (γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2)) * Z s Φ₀ u₁ u₂ := by ring
  have hDiff : (γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2) - 1) * Z s Φ₀ u₁ u₂ = 0 := by
    calc
      (γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2) - 1) * Z s Φ₀ u₁ u₂
        = (γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2)) * Z s Φ₀ u₁ u₂ -
            Z s Φ₀ u₁ u₂ := by ring
      _ = 0 := by rw [← hIter, sub_self]
  have hProd : γ (s + (1 : K) / 2) * γDual (-s + (1 : K) / 2) = 1 :=
    (mul_eq_zero.mp hDiff).elim sub_eq_zero.mp fun hZ ↦ False.elim (hNonZero hZ)
  have hSum : (s + (1 : K) / 2) + (-s + (1 : K) / 2) = 1 := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring
  exact ⟨hProd, fun hZero ↦ zero_ne_one ((zero_mul _).symm.trans (hZero ▸ hProd)), hSum⟩
/-- Lapid-Rallis Theorem 3(2) in `w = s + 1/2`: `IsGammaInvolution γ γDual w` and `γ(w) ≠ 0`. -/
theorem lapidRallis_involution_w {K : Type*} [Field K] [CharZero K]
    {Sec Sec' W W' : Type*} [AddCommGroup Sec] [Module K Sec] [AddCommGroup Sec'] [Module K Sec']
    (Z : K → Sec → W → W' → K) (ZDual : K → Sec' → W → W' → K)
    (Mstar : K → Sec →ₗ[K] Sec') (MstarDual : K → Sec' →ₗ[K] Sec)
    (γ γDual : K → K) (w : K)
    (hFwd : ∀ (Φ : Sec) (v₁ : W) (v₂ : W'),
      ZDual (-((criticalShiftEquiv K).symm w)) (Mstar ((criticalShiftEquiv K).symm w) Φ) v₁ v₂ =
        γ ((criticalShiftEquiv K).symm w + (1 : K) / 2) *
          Z ((criticalShiftEquiv K).symm w) Φ v₁ v₂)
    (hBwd : ∀ (Ψ : Sec') (v₁ : W) (v₂ : W'),
      Z ((criticalShiftEquiv K).symm w) (MstarDual (-((criticalShiftEquiv K).symm w)) Ψ) v₁ v₂ =
        γDual (-((criticalShiftEquiv K).symm w) + (1 : K) / 2) *
          ZDual (-((criticalShiftEquiv K).symm w)) Ψ v₁ v₂)
    (hInv : ∀ Φ : Sec,
      MstarDual (-((criticalShiftEquiv K).symm w)) (Mstar ((criticalShiftEquiv K).symm w) Φ) = Φ)
    {Φ₀ : Sec} {u₁ : W} {u₂ : W'}
    (hNonZero : Z ((criticalShiftEquiv K).symm w) Φ₀ u₁ u₂ ≠ 0) :
    IsGammaInvolution γ γDual w ∧ γ w ≠ 0 := by
  have hS := lapidRallis_involution_s Z ZDual Mstar MstarDual γ γDual
    ((criticalShiftEquiv K).symm w) hFwd hBwd hInv hNonZero
  have hw1 : (criticalShiftEquiv K).symm w + (1 : K) / 2 = w := by
    rw [criticalShiftEquiv_symm]
    ring
  exact ⟨hS.1, hw1 ▸ hS.2.1⟩
/-- Self-dual central sign dichotomy: `IsGammaInvolution γ γ (1 / 2)` implies `γ(1 / 2) = ±1`. -/
theorem lapidRallis_central_sign {K : Type*} [Field K] [CharZero K] {γ : K → K}
    (hHalf : IsGammaInvolution γ γ ((1 : K) / 2)) :
    γ ((1 : K) / 2) = 1 ∨ γ ((1 : K) / 2) = -1 := by
  rw [isGammaInvolution_iff, (criticalShift_mirror ((1 : K) / 2)).2] at hHalf
  have hFac : (γ ((1 : K) / 2) - 1) * (γ ((1 : K) / 2) + 1) = 0 := by
    calc
      (γ ((1 : K) / 2) - 1) * (γ ((1 : K) / 2) + 1)
        = γ ((1 : K) / 2) * γ ((1 : K) / 2) - 1 := by ring
      _ = 0 := by rw [hHalf, sub_self]
  exact (mul_eq_zero.mp hFac).imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
/-- Unramified rank-`n` Satake gamma factor `∏_{j < n} (1 - q⁻¹ α_j⁻¹ X⁻¹) / (1 - α_j X)`. -/
noncomputable def unramSatakeGamma {n : ℕ} {K : Type*} [Field K]
    (α : Fin n → Kˣ) (q : ℕ) (X : Kˣ) : K :=
  ∏ j : Fin n, (1 - (q : K)⁻¹ * (↑(α j)⁻¹ : K) * (↑X⁻¹ : K)) / (1 - (α j).val * X.val)
/-- Unramified Satake functional equation across arbitrary rank `n` for `2 ≤ q`. -/
theorem unramSatakeGamma_involution {n : ℕ} {K : Type*} [Field K] [CharZero K] {q : ℕ}
    (hq : 2 ≤ q) (α : Fin n → Kˣ) (X : Kˣ)
    (hDen1 : ∀ j : Fin n, 1 - (α j).val * X.val ≠ 0)
    (hDen2 : ∀ j : Fin n, 1 - (q : K)⁻¹ * (↑(α j)⁻¹ : K) * (↑X⁻¹ : K) ≠ 0) :
    unramSatakeGamma α q X * unramSatakeGamma (fun j ↦ (α j)⁻¹) q
      ((Units.mk0 (q : K) (Nat.cast_ne_zero.mpr (by omega)) * X)⁻¹) = 1 := by
  dsimp only [unramSatakeGamma]
  rw [← Finset.prod_mul_distrib]
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqInv : (↑(Units.mk0 (q : K) hq0)⁻¹ : K) = (q : K)⁻¹ :=
    Units.val_inv_eq_inv_val (Units.mk0 (q : K) hq0)
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp only [inv_inv, mul_inv_rev, Units.val_mul, Units.val_mk0, hqInv]
  have hnum : 1 - (q : K)⁻¹ * (α j).val * ((q : K) * X.val) = 1 - (α j).val * X.val := by
    field_simp [hq0]
  have hden : 1 - (↑(α j)⁻¹ : K) * ((↑X⁻¹ : K) * (q : K)⁻¹) =
      1 - (q : K)⁻¹ * (↑(α j)⁻¹ : K) * (↑X⁻¹ : K) := by ring
  rw [hnum, hden, div_mul_div_comm, mul_comm, div_self (mul_ne_zero (hDen1 j) (hDen2 j))]
/-- Unramified spherical vector evaluation identifying `γ = unramSatakeGamma α q X`. -/
theorem unramSpherical_gamma_eval {n : ℕ} {K : Type*} [Field K]
    {Sec Sec' W W' : Type*} [AddCommGroup Sec] [Module K Sec] [AddCommGroup Sec'] [Module K Sec']
    {Z : Sec → W → W' → K} {ZDual : Sec' → W → W' → K}
    (hLin : ∀ (c : K) (Ψ : Sec') (v₁ : W) (v₂ : W'), ZDual (c • Ψ) v₁ v₂ = c * ZDual Ψ v₁ v₂)
    (Mstar : Sec →ₗ[K] Sec') (α : Fin n → Kˣ) (q : ℕ) (X : Kˣ)
    {Φsph : Sec} {ΦsphDual : Sec'} {u₁ : W} {u₂ : W'}
    (hSph : Mstar Φsph = unramSatakeGamma α q X • ΦsphDual)
    (hNormEq : ZDual ΦsphDual u₁ u₂ = Z Φsph u₁ u₂) (hNonZero : Z Φsph u₁ u₂ ≠ 0)
    {γ : K} (hProp : IsDoublingProportional Z (fun Φ v₁ v₂ ↦ ZDual (Mstar Φ) v₁ v₂) γ) :
    γ = unramSatakeGamma α q X := by
  have hEval := hProp Φsph u₁ u₂
  dsimp only at hEval
  rw [hSph, hLin, hNormEq] at hEval
  exact mul_right_cancel₀ hNonZero hEval.symm

/-- Standard linear action of `GL_n(K)` on `Fin n → K` via `Matrix.mulVecLin`. -/
def stdGLRep (n : ℕ) (K : Type*) [Field K] :
    (Matrix (Fin n) (Fin n) K)ˣ →* ((Fin n → K) →ₗ[K] (Fin n → K)) :=
  { toFun := fun g ↦ Matrix.mulVecLin g.val, map_one' := LinearMap.ext fun _ ↦ by simp,
    map_mul' := fun g₁ g₂ ↦ Matrix.mulVecLin_mul g₁.val g₂.val }
/-- Pointwise evaluation of `stdGLRep`. -/
@[scoped simp] theorem stdGLRep_apply {n : ℕ} {K : Type*} [Field K]
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (v : Fin n → K) :
    stdGLRep n K g v = Matrix.mulVec g.val v := rfl
/-- Contragredient transpose-inverse representation `g ↦ (g⁻¹)ᵀ` of `GL_n(K)` on `Fin n → K`. -/
def stdDualGLRep (n : ℕ) (K : Type*) [Field K] :
    (Matrix (Fin n) (Fin n) K)ˣ →* ((Fin n → K) →ₗ[K] (Fin n → K)) where
  toFun g := Matrix.mulVecLin (↑g⁻¹ : Matrix (Fin n) (Fin n) K).transpose
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := by
    simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
    exact Matrix.mulVecLin_mul _ _
/-- Pointwise evaluation of `stdDualGLRep`. -/
@[scoped simp] theorem stdDualGLRep_apply {n : ℕ} {K : Type*} [Field K]
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (v : Fin n → K) :
    stdDualGLRep n K g v = Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) K).transpose v := rfl
/-- Standard bilinear dot-product pairing `(v₁, v₂) ↦ v₁ ⬝ᵥ v₂` on `Fin n → K`. -/
def stdDotPair (n : ℕ) (K : Type*) [Field K] :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K where
  toFun v₁ :=
    { toFun := dotProduct v₁
      map_add' := dotProduct_add v₁
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  map_add' v₁ w₁ := LinearMap.ext fun v₂ ↦ add_dotProduct v₁ w₁ v₂
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_dotProduct]
/-- Pointwise evaluation of `stdDotPair`. -/
@[scoped simp] theorem stdDotPair_apply {n : ℕ} {K : Type*} [Field K]
    (v₁ v₂ : Fin n → K) : stdDotPair n K v₁ v₂ = dotProduct v₁ v₂ := rfl
/-- Diagonal `GL_n(K)`-invariance of `stdDotPair` between `stdGLRep` and `stdDualGLRep`. -/
theorem isInvariantPairing_stdGL (n : ℕ) (K : Type*) [Field K] :
    IsInvariantPairing (stdGLRep n K) (stdDualGLRep n K) (stdDotPair n K) := fun g v₁ v₂ ↦ by
  simp only [stdDotPair_apply, stdGLRep_apply, stdDualGLRep_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Units.inv_mul,
    Matrix.one_mulVec]

/-- Concrete local doubling zeta frame over `GL_n(K)` and section space `Fin m → K`. -/
structure DoublingZetaFrame (m n : ℕ) (K : Type*) [Field K] [CharZero K] where
  /-- Local residue cardinality base parameter `q_v`. -/
  qBase : ℕ
  /-- Finite orbital summation support in `GL_n(K)`. -/
  orbitSet : Finset (Matrix (Fin n) (Fin n) K)ˣ
  /-- Linear section evaluation functional on `Fin m → K`. -/
  secFunctional : (Fin m → K) →ₗ[K] K
  /-- Normalized forward intertwining operator on `Fin m → K`. -/
  intertwiner : (Fin m → K) →ₗ[K] (Fin m → K)
  /-- Normalized dual intertwining operator on `Fin m → K`. -/
  dualIntertwiner : (Fin m → K) →ₗ[K] (Fin m → K)
  /-- Distinguished test section in `Fin m → K`. -/
  testSec : Fin m → K
  /-- Distinguished left representation vector in `Fin n → K`. -/
  vecLeft : Fin n → K
  /-- Distinguished right dual representation vector in `Fin n → K`. -/
  vecRight : Fin n → K
/-- Extensionality for `DoublingZetaFrame`. -/
@[scoped ext] theorem doublingZetaFrame_ext {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    {D₁ D₂ : DoublingZetaFrame m n K}
    (hq : D₁.qBase = D₂.qBase) (ho : D₁.orbitSet = D₂.orbitSet)
    (hs : D₁.secFunctional = D₂.secFunctional)
    (hi : D₁.intertwiner = D₂.intertwiner) (hd : D₁.dualIntertwiner = D₂.dualIntertwiner)
    (ht : D₁.testSec = D₂.testSec) (hl : D₁.vecLeft = D₂.vecLeft)
    (hr : D₁.vecRight = D₂.vecRight) : D₁ = D₂ :=
  match D₁, D₂, hq, ho, hs, hi, hd, ht, hl, hr with
  | ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl
/-- Concrete zeta integral of a `DoublingZetaFrame` via `doublingZeta` on `stdGLRep`. -/
def frameZeta {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (D : DoublingZetaFrame m n K) (Φ : Fin m → K) (v₁ v₂ : Fin n → K) : K :=
  doublingZeta D.orbitSet (stdGLRep n K) (stdDotPair n K)
    (fun _ ↦ LinearMap.pi fun _ ↦ D.secFunctional) 0 Φ v₁ v₂
/-- Factored orbital sum formula for `frameZeta`. -/
@[scoped simp] theorem frameZeta_eq {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (D : DoublingZetaFrame m n K) (Φ : Fin m → K) (v₁ v₂ : Fin n → K) :
    frameZeta D Φ v₁ v₂ =
      D.secFunctional Φ * ∑ g ∈ D.orbitSet, dotProduct (Matrix.mulVec g.val v₁) v₂ := by
  simp only [frameZeta, doublingZeta, LinearMap.pi_apply, matrixCoeff_apply, stdDotPair_apply,
    stdGLRep_apply, Finset.mul_sum]
/-- Eigenfunctional compatibility implies both `IsZetaRankOne` and `IsDoublingProportional`. -/
theorem isZetaRankOne_frameZeta {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (D : DoublingZetaFrame m n K) {γ : K}
    (hEig : ∀ Φ : Fin m → K, D.secFunctional (D.intertwiner Φ) = γ * D.secFunctional Φ) :
    IsZetaRankOne (frameZeta D) (fun Φ v₁ v₂ ↦ frameZeta D (D.intertwiner Φ) v₁ v₂) ∧
      IsDoublingProportional (frameZeta D)
        (fun Φ v₁ v₂ ↦ frameZeta D (D.intertwiner Φ) v₁ v₂) γ := by
  refine ⟨fun Φ Ψ v₁ w₁ v₂ w₂ ↦ ?_, fun Φ v₁ v₂ ↦ ?_⟩
  · simp only [frameZeta_eq, hEig]
    ring
  · simp only [frameZeta_eq, hEig]
    ring

/-! ### 4. Concrete ground producers over `ℚ` and sharpness counterexamples -/

private theorem frameZeta_prop_of_op {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (D : DoublingZetaFrame m n K) (T : (Fin m → K) →ₗ[K] (Fin m → K)) {γ : K}
    (hEig : ∀ Φ : Fin m → K, D.secFunctional (T Φ) = γ * D.secFunctional Φ) :
    IsDoublingProportional (frameZeta D) (fun Φ v₁ v₂ ↦ frameZeta D (T Φ) v₁ v₂) γ :=
  fun Φ v₁ v₂ ↦ by
    simp only [frameZeta_eq, hEig]
    ring
private theorem steinberg_q_eval (q : ℕ) (X γ : ℚ) (hXq : 1 - (q : ℚ)⁻¹ * X ≠ 0)
    (hγ : (X - (q : ℚ)⁻¹) / (1 - (q : ℚ)⁻¹ * X) = γ) (Φ : Fin 2 → ℚ) :
    steinbergFunc ℚ (Matrix.mulVecLin (iwahoriRegMat ℚ q X) Φ) = γ * steinbergFunc ℚ Φ := by
  rw [steinberg_comp_iwahoriReg q X hXq Φ, hγ]
private theorem unitMat2_01 {u v : (Matrix (Fin 2) (Fin 2) ℚ)ˣ} (h : u = v) :
    u.val 0 1 = v.val 0 1 := by rw [h]
/-- Upper-triangular `2 × 2` unipotent shear unit `[[1, a], [0, 1]] ∈ GL_2(E)`. -/
def upperShearUnit {E : Type*} [CommRing E] (a : E) : (Matrix (Fin 2) (Fin 2) E)ˣ where
  val := Matrix.of ![![1, a], ![0, 1]]
  inv := Matrix.of ![![1, -a], ![0, 1]]
  val_inv := Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩)
  inv_val := Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩)
/-- Underlying matrix of `upperShearUnit` and homomorphic additivity `u(a + b) = u(a) * u(b)`. -/
theorem upperShearUnit_mul {E : Type*} [CommRing E] (a b : E) :
    (upperShearUnit a).val 0 1 = a ∧
      upperShearUnit (a + b) = upperShearUnit a * upperShearUnit b :=
  ⟨rfl, Units.ext (mat2_ext _ _ (by simp [upperShearUnit, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearUnit, Matrix.mul_apply, Fin.sum_univ_two, add_comm])
    (by simp [upperShearUnit, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearUnit, Matrix.mul_apply, Fin.sum_univ_two]))⟩
/-- First ground producer of `SiegelBlockPair 2 ℚ` with shear Levi and symmetric unipotent. -/
def siegelPairQ3 : SiegelBlockPair 2 ℚ := ⟨upperShearUnit 3, Matrix.of ![![3, 2], ![2, 5]]⟩
/-- Second ground producer of `SiegelBlockPair 2 ℚ` varying both Levi and unipotent fields. -/
def siegelPairQ5 : SiegelBlockPair 2 ℚ := ⟨upperShearUnit 5, Matrix.of ![![5, -1], ![-1, 4]]⟩
/-- Fieldwise distinctness of `siegelPairQ3` and `siegelPairQ5`. -/
theorem siegelPairQ3_ne_Q5 :
    siegelPairQ3.leviUnit ≠ siegelPairQ5.leviUnit ∧
      siegelPairQ3.unipMat ≠ siegelPairQ5.unipMat ∧ siegelPairQ3 ≠ siegelPairQ5 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : siegelPairQ3.leviUnit.val = siegelPairQ5.leviUnit.val := congr_arg Units.val h
    have h01 : siegelPairQ3.leviUnit.val 0 1 = siegelPairQ5.leviUnit.val 0 1 := by rw [hm]
    norm_num [siegelPairQ3, siegelPairQ5, upperShearUnit] at h01
  · have h00 : siegelPairQ3.unipMat 0 0 = siegelPairQ5.unipMat 0 0 := by rw [h]
    norm_num [siegelPairQ3, siegelPairQ5] at h00
  · have h00 : siegelPairQ3.unipMat 0 0 = siegelPairQ5.unipMat 0 0 := by rw [h]
    norm_num [siegelPairQ3, siegelPairQ5] at h00
/-- Both ground `SiegelBlockPair 2 ℚ` producers have Hermitian unipotents and preserve `J_2`. -/
theorem preservesSkewForm_pairsQ :
    IsHermitianMat (RingHom.id ℚ) siegelPairQ3.unipMat ∧
      PreservesSkewForm (RingHom.id ℚ) (siegelParabolicMat (RingHom.id ℚ) siegelPairQ3) ∧
      PreservesSkewForm (RingHom.id ℚ) (siegelParabolicMat (RingHom.id ℚ) siegelPairQ5) := by
  have hH3 : IsHermitianMat (RingHom.id ℚ) siegelPairQ3.unipMat := mat2_ext _ _ rfl rfl rfl rfl
  have hH5 : IsHermitianMat (RingHom.id ℚ) siegelPairQ5.unipMat := mat2_ext _ _ rfl rfl rfl rfl
  exact ⟨hH3, preservesSkewForm_parabolic (isRingInvolution_ringHomId ℚ) hH3,
    preservesSkewForm_parabolic (isRingInvolution_ringHomId ℚ) hH5⟩
/-- First ground producer of `RationalNormFactor ℚ` at `(q_v, a) = (3, 1)`. -/
noncomputable def eulerFactorQ3 : RationalNormFactor ℚ := eulerNormFactor ℚ 3 1
/-- Second ground producer of `RationalNormFactor ℚ` at `(q_v, a) = (5, 2)`, varying every field. -/
noncomputable def eulerFactorQ5 : RationalNormFactor ℚ := eulerNormFactor ℚ 5 2
/-- Fieldwise distinctness and exact rational evaluation of `eulerFactorQ3` and `eulerFactorQ5`. -/
theorem eulerFactorQ3_ne_Q5 :
    eulerFactorQ3.qBase ≠ eulerFactorQ5.qBase ∧
      eulerFactorQ3.numPoly ≠ eulerFactorQ5.numPoly ∧
      eulerFactorQ3.denPoly ≠ eulerFactorQ5.denPoly ∧
      evalNormFactor eulerFactorQ3 2 = -1 / 3 := by
  refine ⟨by decide, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have hev := congr_arg (Polynomial.eval 1) h
    norm_num [eulerFactorQ3, eulerFactorQ5, eulerNormFactor] at hev
  · have hev := congr_arg (Polynomial.eval 1) h
    norm_num [eulerFactorQ3, eulerFactorQ5, eulerNormFactor] at hev
  · rw [eulerFactorQ3, eval_eulerNormFactor]
    norm_num
/-- Explicit evaluation of `eulerFactorQ5` at `X = 2`. -/
theorem eval_eulerFactorQ5_two : evalNormFactor eulerFactorQ5 2 = -1 / 15 := by
  rw [eulerFactorQ5, eval_eulerNormFactor]
  norm_num

/-- First ground producer of `IntertwiningFrame 2 ℚ` at `(q_v, X) = (3, 2)`. -/
noncomputable def iwahoriFrameQ3 : IntertwiningFrame 2 ℚ :=
  iwahoriFrame ℚ 3 (Units.mk0 2 (by norm_num))
/-- Second ground producer of `IntertwiningFrame 2 ℚ` at `(q_v, X) = (5, 3)`. -/
noncomputable def iwahoriFrameQ5 : IntertwiningFrame 2 ℚ :=
  iwahoriFrame ℚ 5 (Units.mk0 3 (by norm_num))
/-- First three fieldwise distinctness checks between `iwahoriFrameQ3` and `iwahoriFrameQ5`. -/
theorem iwahoriFrameQ3_ne_Q5_a :
    iwahoriFrameQ3.qBase ≠ iwahoriFrameQ5.qBase ∧
      iwahoriFrameQ3.spectralUnit ≠ iwahoriFrameQ5.spectralUnit ∧
      iwahoriFrameQ3.rawOp ≠ iwahoriFrameQ5.rawOp := by
  refine ⟨by decide, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congr_arg Units.val h
    norm_num [iwahoriFrameQ3, iwahoriFrameQ5, iwahoriFrame] at hv
  · have hv := congr_fun (LinearMap.congr_fun h ![0, 1]) 1
    simp only [iwahoriFrameQ3, iwahoriFrameQ5, iwahoriFrame, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, iwahoriRawMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
    norm_num at hv
/-- Remaining three fieldwise distinctness checks between `iwahoriFrameQ3` and `iwahoriFrameQ5`. -/
theorem iwahoriFrameQ3_ne_Q5_b :
    iwahoriFrameQ3.dualRawOp ≠ iwahoriFrameQ5.dualRawOp ∧
      iwahoriFrameQ3.normScalar ≠ iwahoriFrameQ5.normScalar ∧
      iwahoriFrameQ3.dualNormScalar ≠ iwahoriFrameQ5.dualNormScalar := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congr_fun (LinearMap.congr_fun h ![1, 0]) 1
    simp only [iwahoriFrameQ3, iwahoriFrameQ5, iwahoriFrame, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, iwahoriRawMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
    norm_num at hv
  · simp only [iwahoriFrameQ3, iwahoriFrameQ5, iwahoriFrame, eval_eulerNormFactor] at h
    norm_num at h
  · simp only [iwahoriFrameQ3, iwahoriFrameQ5, iwahoriFrame, eval_eulerNormFactor] at h
    norm_num at h
/-- Both ground `IntertwiningFrame 2 ℚ` producers satisfy `IsNormalizedInvolution` and
`IsNonScalarOp`. -/
theorem isNormalized_framesQ :
    IsNormalizedInvolution iwahoriFrameQ3 ∧ IsNormalizedInvolution iwahoriFrameQ5 ∧
      IsNonScalarOp (normIntertwiner iwahoriFrameQ3) ∧
      IsNonScalarOp (normIntertwiner iwahoriFrameQ5) := by
  dsimp only [iwahoriFrameQ3, iwahoriFrameQ5]
  have hEq3 := normIntertwiner_iwahoriFrame (K := ℚ) 3 (Units.mk0 (2 : ℚ) (by norm_num))
    (by norm_num) (by norm_num)
  have hEq5 := normIntertwiner_iwahoriFrame (K := ℚ) 5 (Units.mk0 (3 : ℚ) (by norm_num))
    (by norm_num) (by norm_num)
  exact ⟨isNormalizedInv_iwahoriFrame (K := ℚ) (q := 3) (by decide)
      (Units.mk0 (2 : ℚ) (by norm_num)) (by norm_num) (by norm_num) (by norm_num),
    isNormalizedInv_iwahoriFrame (K := ℚ) (q := 5) (by decide)
      (Units.mk0 (3 : ℚ) (by norm_num)) (by norm_num) (by norm_num) (by norm_num),
    hEq3 ▸ isNonScalarOp_iwahoriReg (K := ℚ) (q := 3) (by decide) (by norm_num) (by norm_num),
    hEq5 ▸ isNonScalarOp_iwahoriReg (K := ℚ) (q := 5) (by decide) (by norm_num) (by norm_num)⟩

/-- First ground producer of `DoublingZetaFrame 2 2 ℚ` at `(q_v, n, X) = (3, 2, 2)`. -/
noncomputable def zetaFrameQ3 : DoublingZetaFrame 2 2 ℚ :=
  ⟨3, {1, upperShearUnit 1}, steinbergFunc ℚ, Matrix.mulVecLin (iwahoriRegMat ℚ 3 2),
    Matrix.mulVecLin (iwahoriRegMat ℚ 3 (1 / 2)), ![2, 1], ![1, 2], ![3, 1]⟩
/-- Second ground producer of `DoublingZetaFrame 2 2 ℚ` at `(q_v, n, X) = (5, 2, 3)`. -/
noncomputable def zetaFrameQ5 : DoublingZetaFrame 2 2 ℚ :=
  ⟨5, {1, upperShearUnit 2}, (2 : ℚ) • steinbergFunc ℚ, Matrix.mulVecLin (iwahoriRegMat ℚ 5 3),
    Matrix.mulVecLin (iwahoriRegMat ℚ 5 (1 / 3)), ![3, 1], ![2, 1], ![1, 4]⟩
/-- First four fieldwise distinctness checks between `zetaFrameQ3` and `zetaFrameQ5`. -/
theorem zetaFrameQ3_ne_Q5_a :
    zetaFrameQ3.qBase ≠ zetaFrameQ5.qBase ∧
      zetaFrameQ3.orbitSet ≠ zetaFrameQ5.orbitSet ∧
      zetaFrameQ3.secFunctional ≠ zetaFrameQ5.secFunctional ∧
      zetaFrameQ3.intertwiner ≠ zetaFrameQ5.intertwiner := by
  refine ⟨by decide, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : upperShearUnit (1 : ℚ) ∈ zetaFrameQ5.orbitSet :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [zetaFrameQ5, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have h01 := unitMat2_01 h1
      simp [upperShearUnit] at h01
    · have h01 := unitMat2_01 h2
      norm_num [upperShearUnit] at h01
  · have hv := LinearMap.congr_fun h ![1, 0]
    norm_num [zetaFrameQ3, zetaFrameQ5, steinbergFunc_apply] at hv
  · have hv := congr_fun (LinearMap.congr_fun h ![1, 0]) 0
    simp only [zetaFrameQ3, zetaFrameQ5, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv
    norm_num at hv
/-- Remaining four fieldwise distinctness checks between `zetaFrameQ3` and `zetaFrameQ5`. -/
theorem zetaFrameQ3_ne_Q5_b :
    zetaFrameQ3.dualIntertwiner ≠ zetaFrameQ5.dualIntertwiner ∧
      zetaFrameQ3.testSec ≠ zetaFrameQ5.testSec ∧
      zetaFrameQ3.vecLeft ≠ zetaFrameQ5.vecLeft ∧
      zetaFrameQ3.vecRight ≠ zetaFrameQ5.vecRight := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congr_fun (LinearMap.congr_fun h ![1, 0]) 0
    simp only [zetaFrameQ3, zetaFrameQ5, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, iwahoriRegMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv
    norm_num at hv
  · have hv := congr_fun h 0
    norm_num [zetaFrameQ3, zetaFrameQ5] at hv
  · have hv := congr_fun h 0
    norm_num [zetaFrameQ3, zetaFrameQ5] at hv
  · have hv := congr_fun h 0
    norm_num [zetaFrameQ3, zetaFrameQ5] at hv
/-- Ground verification of Theorem 3 on `zetaFrameQ3`: test evaluation `frameZeta = 16`, unique
proportionality scalar `γ = 5`, and dual scalar `γ^∨ = 1/5` (`5 * (1/5) = 1`). -/
theorem zetaFrameQ3_thm3 :
    IsDoublingProportional (frameZeta zetaFrameQ3)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ3 (zetaFrameQ3.intertwiner Φ) v₁ v₂) 5 ∧
      IsDoublingProportional (frameZeta zetaFrameQ3)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ3 (zetaFrameQ3.dualIntertwiner Φ) v₁ v₂) (1 / 5) ∧
      frameZeta zetaFrameQ3 zetaFrameQ3.testSec zetaFrameQ3.vecLeft zetaFrameQ3.vecRight = 16 ∧
      (∃! γ : ℚ, IsDoublingProportional (frameZeta zetaFrameQ3)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ3 (zetaFrameQ3.intertwiner Φ) v₁ v₂) γ) := by
  have hEigFwd := steinberg_q_eval 3 2 5 (by norm_num) (by norm_num)
  have hEigDual := steinberg_q_eval 3 (1 / 2) (1 / 5) (by norm_num) (by norm_num)
  have hVal : frameZeta zetaFrameQ3 zetaFrameQ3.testSec zetaFrameQ3.vecLeft
      zetaFrameQ3.vecRight = 16 := by
    have hNe : (1 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ≠ upperShearUnit 1 := fun h ↦ by
      have h01 := unitMat2_01 h
      simp [upperShearUnit] at h01
    rw [frameZeta_eq]
    dsimp only [zetaFrameQ3]
    rw [Finset.sum_pair hNe, Units.val_one, Matrix.one_mulVec]
    simp only [steinbergFunc_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      upperShearUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hR := isZetaRankOne_frameZeta zetaFrameQ3 hEigFwd
  have hNZ :
      frameZeta zetaFrameQ3 zetaFrameQ3.testSec zetaFrameQ3.vecLeft zetaFrameQ3.vecRight ≠ 0 := by
    rw [hVal]
    norm_num
  exact ⟨hR.2, frameZeta_prop_of_op zetaFrameQ3 zetaFrameQ3.dualIntertwiner hEigDual, hVal,
    lapidRallis_proportionality hR.1 hNZ⟩
/-- Ground verification of Theorem 3 on `zetaFrameQ5`: test evaluation `frameZeta = 56`,
proportionality scalar `γ = 7`, dual scalar `γ^∨ = 1/7`, and `IsGammaInvolution` at `w = 1/2`. -/
theorem zetaFrameQ5_thm3 :
    IsDoublingProportional (frameZeta zetaFrameQ5)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ5 (zetaFrameQ5.intertwiner Φ) v₁ v₂) 7 ∧
      IsDoublingProportional (frameZeta zetaFrameQ5)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ5 (zetaFrameQ5.dualIntertwiner Φ) v₁ v₂) (1 / 7) ∧
      frameZeta zetaFrameQ5 zetaFrameQ5.testSec zetaFrameQ5.vecLeft zetaFrameQ5.vecRight = 56 ∧
      IsGammaInvolution (fun w : ℚ ↦ 7 + (w - (1 : ℚ) / 2))
        (fun w : ℚ ↦ ((7 : ℚ) - (w - (1 : ℚ) / 2))⁻¹) ((1 : ℚ) / 2) := by
  have hEigFwd : ∀ Φ : Fin 2 → ℚ,
      zetaFrameQ5.secFunctional (zetaFrameQ5.intertwiner Φ) = 7 * zetaFrameQ5.secFunctional Φ := by
    intro Φ
    have h := steinberg_q_eval 5 3 7 (by norm_num) (by norm_num) Φ
    simp only [zetaFrameQ5, LinearMap.smul_apply, smul_eq_mul, h]
    ring
  have hEigDual : ∀ Φ : Fin 2 → ℚ,
      zetaFrameQ5.secFunctional (zetaFrameQ5.dualIntertwiner Φ) =
        (1 / 7 : ℚ) * zetaFrameQ5.secFunctional Φ := by
    intro Φ
    have h := steinberg_q_eval 5 (1 / 3) (1 / 7) (by norm_num) (by norm_num) Φ
    simp only [zetaFrameQ5, LinearMap.smul_apply, smul_eq_mul, h]
    ring
  have hVal : frameZeta zetaFrameQ5 zetaFrameQ5.testSec zetaFrameQ5.vecLeft
      zetaFrameQ5.vecRight = 56 := by
    have hNe : (1 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ≠ upperShearUnit 2 := fun h ↦ by
      have h01 := unitMat2_01 h
      simp [upperShearUnit] at h01
    rw [frameZeta_eq]
    dsimp only [zetaFrameQ5]
    rw [Finset.sum_pair hNe, Units.val_one, Matrix.one_mulVec]
    simp only [LinearMap.smul_apply, steinbergFunc_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, upperShearUnit, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨(isZetaRankOne_frameZeta zetaFrameQ5 hEigFwd).2,
    frameZeta_prop_of_op zetaFrameQ5 zetaFrameQ5.dualIntertwiner hEigDual, hVal, ?_⟩
  rw [isGammaInvolution_iff]
  norm_num

/-- Sharpness counterexample (a): raw Iwahori operators give `-5/3 * 1/3 = -5/9 ≠ 1`. -/
theorem sharpness_unnormalized_q3 :
    IsDoublingProportional (frameZeta zetaFrameQ3)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ3 (iwahoriFrameQ3.rawOp Φ) v₁ v₂) (-5 / 3) ∧
      IsDoublingProportional (frameZeta zetaFrameQ3)
        (fun Φ v₁ v₂ ↦ frameZeta zetaFrameQ3 (iwahoriFrameQ3.dualRawOp Φ) v₁ v₂) (1 / 3) ∧
      ((-5 / 3 : ℚ) * (1 / 3 : ℚ) ≠ 1) := by
  have hRawFwd : ∀ Φ : Fin 2 → ℚ,
      zetaFrameQ3.secFunctional (iwahoriFrameQ3.rawOp Φ) =
        (-5 / 3 : ℚ) * zetaFrameQ3.secFunctional Φ := fun Φ ↦ by
    simp only [zetaFrameQ3, iwahoriFrameQ3, iwahoriFrame, steinbergFunc_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      iwahoriRawMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
    ring
  have hRawDual : ∀ Φ : Fin 2 → ℚ,
      zetaFrameQ3.secFunctional (iwahoriFrameQ3.dualRawOp Φ) =
        (1 / 3 : ℚ) * zetaFrameQ3.secFunctional Φ := fun Φ ↦ by
    simp only [zetaFrameQ3, iwahoriFrameQ3, iwahoriFrame, steinbergFunc_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      iwahoriRawMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
    ring
  exact ⟨frameZeta_prop_of_op zetaFrameQ3 iwahoriFrameQ3.rawOp hRawFwd,
    frameZeta_prop_of_op zetaFrameQ3 iwahoriFrameQ3.dualRawOp hRawDual, by norm_num⟩
/-- Sharpness counterexample (b): identically zero zeta on `∅` breaks uniqueness of `γ`. -/
theorem sharpness_zero_zeta_nonuniq {K : Type*} [Field K] [CharZero K]
    (Mstar : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :
    ∃ γ₁ γ₂ : K, γ₁ ≠ γ₂ ∧
      IsDoublingProportional
        (frameZeta ⟨2, ∅, steinbergFunc K, Mstar, Mstar, ![1, 0], ![1, 0], ![1, 0]⟩)
        (fun Φ v₁ v₂ ↦ frameZeta ⟨2, ∅, steinbergFunc K, Mstar, Mstar, ![1, 0], ![1, 0], ![1, 0]⟩
          (Mstar Φ) v₁ v₂) γ₁ ∧
      IsDoublingProportional
        (frameZeta ⟨2, ∅, steinbergFunc K, Mstar, Mstar, ![1, 0], ![1, 0], ![1, 0]⟩)
        (fun Φ v₁ v₂ ↦ frameZeta ⟨2, ∅, steinbergFunc K, Mstar, Mstar, ![1, 0], ![1, 0], ![1, 0]⟩
          (Mstar Φ) v₁ v₂) γ₂ :=
  ⟨0, 1, zero_ne_one, fun _ _ _ ↦ by simp [frameZeta_eq], fun _ _ _ ↦ by simp [frameZeta_eq]⟩
/-- Sharpness counterexample (c): at `q = 1`, Euler numerator and denominator vanish at `1`. -/
theorem sharpness_q_eq_one_euler :
    (eulerNormFactor ℚ 1 1).denPoly.eval 1 = 0 ∧
      (eulerNormFactor ℚ 1 1).numPoly.eval 1 = 0 ∧
      (1 : ℚ) - ((1 : ℕ) : ℚ)⁻¹ * 1 = 0 :=
  ⟨by simp [eulerNormFactor], by simp [eulerNormFactor], by norm_num⟩
/-- Sharpness counterexample (d): non-Hermitian `[[1, 2], [0, 1]]` breaks `PreservesSkewForm`. -/
theorem sharpness_nonHermitian_unip :
    ¬ IsHermitianMat (RingHom.id ℚ) (Matrix.of ![![1, 2], ![0, 1]]) ∧
      ¬ PreservesSkewForm (RingHom.id ℚ) (siegelUnip (Matrix.of ![![1, 2], ![0, 1]])) := by
  have hNotHerm : ¬ IsHermitianMat (RingHom.id ℚ) (Matrix.of ![![1, 2], ![0, 1]]) := fun hH ↦ by
    have h01 := congr_fun (congr_fun hH 0) 1
    norm_num [conjTrans_apply] at h01
  exact ⟨hNotHerm, fun hPres ↦ hNotHerm ((preservesSkewForm_unip_iff _).mp hPres)⟩

end RepresentationTheory.ClassicalGroups.DoublingIntertwinerNorm
