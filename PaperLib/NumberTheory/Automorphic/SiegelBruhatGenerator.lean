module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Siegel Parabolic Generators, Bruhat Identities, and Unitary Weil Operators

Block-matrix algebra of $U(r, r)$ over a commutative star-ring $E$, paired with André Weil's and
Atsushi Ichino's operator formulas for the unitary oscillator representation $\omega_{V, \chi}$ on
$r$-tuples in a Hermitian module $(V, H)$: Siegel parabolic and Weyl generators, single-cell Bruhat
factorization, Gram equivariance, Plancherel inversion, unit-norm Gauss sums, and counterexamples.

## References

- André Weil, *Acta Math.* 111 (1964), 143--211, and *Acta Math.* 113 (1965), 1--87.
- Atsushi Ichino, *Math. Z.* 247 (2004), 241--277, Sections 1.1--1.2.
-/

@[expose] public section

namespace NumberTheory.Automorphic.SiegelBruhatGenerator

open Matrix
open scoped BigOperators

/-- Predicate stating that an $r \times r$ matrix over a star-ring $E$ is Hermitian. -/
def IsHermitianMat {r : ℕ} {E : Type*} [Star E] (b : Matrix (Fin r) (Fin r) E) : Prop := bᴴ = b
/-- Unfolding characterization of `IsHermitianMat`. -/
@[scoped simp] theorem isHermitianMat_iff {r : ℕ} {E : Type*} [Star E]
    {b : Matrix (Fin r) (Fin r) E} : IsHermitianMat b ↔ bᴴ = b := Iff.rfl
/-- The identity $r \times r$ matrix is Hermitian. -/
theorem isHermitianMat_one {r : ℕ} {E : Type*} [Semiring E] [StarRing E] :
    IsHermitianMat (1 : Matrix (Fin r) (Fin r) E) := conjTranspose_one
/-- Negation preserves Hermitian matrices. -/
theorem isHermitianMat_neg {r : ℕ} {E : Type*} [Ring E] [StarRing E]
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) : IsHermitianMat (-b) := by
  rw [isHermitianMat_iff, conjTranspose_neg, isHermitianMat_iff.mp hb]
/-- Nonsingular matrix inversion preserves Hermitian matrices when $\det(b)$ is a unit. -/
theorem isHermitianMat_inv {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) (hdet : IsUnit b.det) :
    IsHermitianMat b⁻¹ := by
  have hmul : b⁻¹ᴴ * b = 1 := by
    calc b⁻¹ᴴ * b = b⁻¹ᴴ * bᴴ := congrArg (b⁻¹ᴴ * ·) (isHermitianMat_iff.mp hb).symm
      _ = (b * b⁻¹)ᴴ := (conjTranspose_mul b b⁻¹).symm
      _ = 1 := by rw [mul_nonsing_inv b hdet, conjTranspose_one]
  exact isHermitianMat_iff.mpr (inv_eq_left_inv hmul).symm
/-- Concrete $2r \times 2r$ skew-Hermitian split form $J_r$ on `Fin r ⊕ Fin r`. -/
def splitForm (r : ℕ) (E : Type*) [CommRing E] : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- The split form satisfies $J_r^2 = -I_{2r}$. -/
theorem splitForm_sq (r : ℕ) (E : Type*) [CommRing E] : splitForm r E * splitForm r E = -1 := by
  rw [splitForm, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add]
  rw [← fromBlocks_one, fromBlocks_neg, neg_zero]
/-- The split form is skew-Hermitian: $J_r^\star = -J_r$. -/
theorem splitForm_conjTranspose (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    (splitForm r E)ᴴ = -splitForm r E := by
  rw [splitForm, fromBlocks_conjTranspose, fromBlocks_neg]
  simp only [conjTranspose_zero, conjTranspose_one, conjTranspose_neg, neg_zero, neg_neg]
/-- The nonsingular inverse of $J_r$ equals $-J_r$. -/
theorem splitForm_inv (r : ℕ) (E : Type*) [CommRing E] : (splitForm r E)⁻¹ = -splitForm r E :=
  inv_eq_right_inv (by rw [Matrix.mul_neg, splitForm_sq, neg_neg])
/-- Split unitary group predicate $g^\star J_r g = J_r$ in block coordinates `Fin r ⊕ Fin r`. -/
def IsSplitUnitary {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) : Prop := gᴴ * splitForm r E * g = splitForm r E
/-- Unfolding characterization of `IsSplitUnitary`. -/
@[scoped simp] theorem isSplitUnitary_iff {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E} :
    IsSplitUnitary g ↔ gᴴ * splitForm r E * g = splitForm r E := Iff.rfl
/-- The identity block matrix belongs to $U(r, r)$. -/
theorem isSplitUnitary_one (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    IsSplitUnitary (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) := by
  rw [isSplitUnitary_iff, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
/-- Reindexing map from block matrices on `Fin r ⊕ Fin r` to `Fin (2 * r)` matrices. -/
def toFinTwo {r : ℕ} {E : Type*} (M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) E :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.two_mul r).symm))
    (finSumFinEquiv.trans (finCongr (Nat.two_mul r).symm)) M
/-- `toFinTwo` preserves the identity matrix. -/
@[scoped simp] theorem toFinTwo_one (r : ℕ) (E : Type*) [CommRing E] :
    toFinTwo (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) = 1 := by
  simp only [toFinTwo, reindex_apply, submatrix_one_equiv]
/-- `toFinTwo` preserves matrix multiplication. -/
theorem toFinTwo_mul {r : ℕ} {E : Type*} [CommRing E]
    (M N : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) :
    toFinTwo (M * N) = toFinTwo M * toFinTwo N := by
  simp only [toFinTwo, reindex_apply, submatrix_mul_equiv]
private theorem toFinTwo_conj {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) : (toFinTwo M)ᴴ = toFinTwo Mᴴ := by
  simp only [toFinTwo, reindex_apply, conjTranspose_submatrix]
private theorem toFinTwo_neg {r : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) : toFinTwo (-M) = -toFinTwo M :=
  Matrix.ext fun _ _ ↦ rfl
/-- Skew-Hermitian split form in `Matrix (Fin (2 * r)) (Fin (2 * r)) E`. -/
def splitForm2r (r : ℕ) (E : Type*) [CommRing E] : Matrix (Fin (2 * r)) (Fin (2 * r)) E :=
  toFinTwo (splitForm r E)
/-- In `Fin (2 * r)` coordinates, $J_r^2 = -I_{2r}$ and $J_r^\star = -J_r$. -/
theorem splitForm2r_props (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    splitForm2r r E * splitForm2r r E = -1 ∧ (splitForm2r r E)ᴴ = -splitForm2r r E :=
  ⟨by rw [splitForm2r, ← toFinTwo_mul, splitForm_sq, toFinTwo_neg, toFinTwo_one],
   by rw [splitForm2r, toFinTwo_conj, splitForm_conjTranspose, toFinTwo_neg]⟩
/-- Split unitary predicate $g^\star J_r g = J_r$ on `Matrix (Fin (2 * r)) (Fin (2 * r)) E`. -/
def IsSplitUnitary2r {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (g : Matrix (Fin (2 * r)) (Fin (2 * r)) E) : Prop :=
  gᴴ * splitForm2r r E * g = splitForm2r r E
/-- `toFinTwo` preserves the split unitary group relation. -/
theorem isSplitUnitary2r_toFinTwo {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E} (hg : IsSplitUnitary g) :
    IsSplitUnitary2r (toFinTwo g) := by
  rw [IsSplitUnitary2r, splitForm2r, toFinTwo_conj, ← toFinTwo_mul, ← toFinTwo_mul, hg]
/-- The split unitary group $U(r, r)$ as a concrete `Subgroup` of $\mathrm{GL}_{2r}(E)$. -/
def splitUnitarySubgroup (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * r)) E) where
  carrier := {g | IsSplitUnitary2r (g : Matrix (Fin (2 * r)) (Fin (2 * r)) E)}
  one_mem' := show IsSplitUnitary2r 1 from
    toFinTwo_one r E ▸ isSplitUnitary2r_toFinTwo (isSplitUnitary_one r E)
  mul_mem' {g h} hg hh := by
    change IsSplitUnitary2r (g.val * h.val)
    unfold IsSplitUnitary2r at hg hh ⊢
    calc _ = h.valᴴ * (g.valᴴ * splitForm2r r E * g.val) * h.val := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = splitForm2r r E := by rw [hg, hh]
  inv_mem' {g} hg := by
    change IsSplitUnitary2r g⁻¹.val
    unfold IsSplitUnitary2r at hg ⊢
    have hconj : g⁻¹.valᴴ * g.valᴴ = 1 := by
      rw [← conjTranspose_mul, Units.mul_inv g, conjTranspose_one]
    calc _ = g⁻¹.valᴴ * (g.valᴴ * splitForm2r r E * g.val) * g⁻¹.val := by rw [hg]
      _ = (g⁻¹.valᴴ * g.valᴴ) * splitForm2r r E * (g.val * g⁻¹.val) := by
          simp only [Matrix.mul_assoc]
      _ = splitForm2r r E := by rw [hconj, Units.mul_inv g, Matrix.one_mul, Matrix.mul_one]
/-- Membership characterization for `splitUnitarySubgroup`. -/
@[scoped simp] theorem mem_splitUnitarySubgroup {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {g : Matrix.GeneralLinearGroup (Fin (2 * r)) E} : g ∈ splitUnitarySubgroup r E ↔
      IsSplitUnitary2r (g : Matrix (Fin (2 * r)) (Fin (2 * r)) E) := Iff.rfl
/-- Two-parameter block Siegel Levi matrix $\mathrm{diag}(a, d)$. -/
def siegelLeviMat {r : ℕ} {E : Type*} [Zero E] (a aInvStar : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks a 0 0 aInvStar
/-- Standard Siegel Levi embedding $m(a) = \mathrm{diag}(a, (a^\star)^{-1})$. -/
noncomputable def leviMat {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : Matrix (Fin r) (Fin r) E) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  siegelLeviMat a (aᴴ)⁻¹
/-- `siegelLeviMat` maps $(I_r, I_r)$ to $I_{2r}$. -/
@[scoped simp] theorem siegelLeviMat_one (r : ℕ) (E : Type*) [CommRing E] :
    siegelLeviMat (1 : Matrix (Fin r) (Fin r) E) 1 = 1 := fromBlocks_one
/-- `leviMat` maps $I_r$ to $I_{2r}$. -/
theorem leviMat_one (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    leviMat (1 : Matrix (Fin r) (Fin r) E) = 1 := by
  rw [leviMat, conjTranspose_one, inv_one, siegelLeviMat_one]
/-- Block multiplication law for `siegelLeviMat`. -/
theorem siegelLeviMat_mul {r : ℕ} {E : Type*} [CommRing E]
    (a₁ d₁ a₂ d₂ : Matrix (Fin r) (Fin r) E) :
    siegelLeviMat a₁ d₁ * siegelLeviMat a₂ d₂ = siegelLeviMat (a₁ * a₂) (d₁ * d₂) := by
  rw [siegelLeviMat, siegelLeviMat, siegelLeviMat, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
private theorem isUnit_det_conj {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) : IsUnit aᴴ.det :=
  det_conjTranspose a ▸ ha.star
/-- Covariant homomorphism law $m(a b) = m(a) m(b)$ for nonsingular $a, b \in \mathrm{GL}_r(E)$. -/
theorem leviMat_mul {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a b : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) (hb : IsUnit b.det) :
    leviMat (a * b) = leviMat a * leviMat b := by
  rw [leviMat, leviMat, leviMat, siegelLeviMat_mul, conjTranspose_mul]
  congr 1
  refine inv_eq_right_inv ?_
  calc (bᴴ * aᴴ) * ((aᴴ)⁻¹ * (bᴴ)⁻¹)
      = bᴴ * (aᴴ * (aᴴ)⁻¹) * (bᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [mul_nonsing_inv aᴴ (isUnit_det_conj ha), Matrix.mul_one,
        mul_nonsing_inv bᴴ (isUnit_det_conj hb)]
/-- `siegelLeviMat a d` has unit determinant whenever $a$ and $d$ have unit determinants. -/
theorem isUnit_det_siegelLeviMat {r : ℕ} {E : Type*} [CommRing E]
    {a d : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) (hd : IsUnit d.det) :
    IsUnit (siegelLeviMat a d).det := by
  rw [siegelLeviMat, det_fromBlocks_zero₂₁]
  exact ha.mul hd
/-- `siegelLeviMat a d` belongs to $U(r, r)$ whenever $a^\star d = I_r$. -/
theorem isSplitUnitary_siegelLevi {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a d : Matrix (Fin r) (Fin r) E} (had : aᴴ * d = 1) : IsSplitUnitary (siegelLeviMat a d) := by
  have hda : dᴴ * a = 1 := by
    rw [← conjTranspose_conjTranspose a, ← conjTranspose_mul, had, conjTranspose_one]
  rw [isSplitUnitary_iff, siegelLeviMat, splitForm, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add, neg_zero, had, hda]
/-- For every nonsingular $a \in \mathrm{GL}_r(E)$, `leviMat a` lies in $U(r, r)$. -/
theorem isSplitUnitary_leviMat {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) : IsSplitUnitary (leviMat a) :=
  isSplitUnitary_siegelLevi (mul_nonsing_inv aᴴ (isUnit_det_conj ha))
/-- Inverse formula `(leviMat a)⁻¹ = leviMat a⁻¹` when $\det(a)$ is a unit. -/
theorem leviMat_inv {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) : (leviMat a)⁻¹ = leviMat a⁻¹ := by
  have haInv : IsUnit (a⁻¹).det :=
    IsUnit.of_mul_eq_one a.det (by rw [← det_mul, nonsing_inv_mul a ha, det_one])
  exact inv_eq_right_inv (by rw [← leviMat_mul ha haInv, mul_nonsing_inv a ha, leviMat_one])
/-- Siegel unipotent generator $n(b) = \begin{pmatrix} I_r & b \\ 0 & I_r \end{pmatrix}$. -/
def siegelUnipMat {r : ℕ} {E : Type*} [CommRing E] (b : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks 1 b 0 1
/-- `siegelUnipMat` maps $0$ to $I_{2r}$. -/
@[scoped simp] theorem siegelUnipMat_zero (r : ℕ) (E : Type*) [CommRing E] :
    siegelUnipMat (0 : Matrix (Fin r) (Fin r) E) = 1 := fromBlocks_one
/-- Additive homomorphism law $n(b_1 + b_2) = n(b_1) n(b_2)$. -/
theorem siegelUnipMat_add {r : ℕ} {E : Type*} [CommRing E] (b₁ b₂ : Matrix (Fin r) (Fin r) E) :
    siegelUnipMat (b₁ + b₂) = siegelUnipMat b₁ * siegelUnipMat b₂ := by
  rw [siegelUnipMat, siegelUnipMat, siegelUnipMat, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [add_comm b₂ b₁]
/-- Nonsingular inverse law $n(b)^{-1} = n(-b)$. -/
theorem siegelUnipMat_inv {r : ℕ} {E : Type*} [CommRing E] (b : Matrix (Fin r) (Fin r) E) :
    (siegelUnipMat b)⁻¹ = siegelUnipMat (-b) :=
  inv_eq_right_inv (by rw [← siegelUnipMat_add, add_neg_cancel, siegelUnipMat_zero])
/-- A Hermitian matrix $b^\star = b$ defines a split unitary element $n(b) \in U(r, r)$. -/
theorem isSplitUnitary_siegelUnip {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) : IsSplitUnitary (siegelUnipMat b) := by
  rw [isSplitUnitary_iff, siegelUnipMat, splitForm, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add,
    isHermitianMat_iff.mp hb, neg_add_cancel]
/-- Exact characterization: $n(b) \in U(r, r)$ if and only if $b^\star = b$. -/
theorem isSplitUnitary_siegelUnip_iff {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {b : Matrix (Fin r) (Fin r) E} : IsSplitUnitary (siegelUnipMat b) ↔ IsHermitianMat b := by
  refine ⟨fun h ↦ ?_, isSplitUnitary_siegelUnip⟩
  rw [isSplitUnitary_iff, siegelUnipMat, splitForm, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add, fromBlocks_inj,
    true_and] at h
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm, h])
/-- Exact Levi-unipotent conjugation $m(a) n(b) m(a)^{-1} = n(a b a^\star)$. -/
theorem leviMat_conj_siegelUnip {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) (b : Matrix (Fin r) (Fin r) E) :
    leviMat a * siegelUnipMat b * (leviMat a)⁻¹ = siegelUnipMat (a * b * aᴴ) := by
  rw [leviMat_inv ha]
  unfold leviMat siegelLeviMat siegelUnipMat
  have haH := isUnit_det_conj ha
  have hinv : ((a⁻¹)ᴴ)⁻¹ = aᴴ :=
    conjTranspose_nonsing_inv a ▸ inv_eq_right_inv (nonsing_inv_mul aᴴ haH)
  rw [hinv, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_assoc, mul_nonsing_inv a ha, nonsing_inv_mul aᴴ haH]
/-- Long Weyl inversion element $w_r = J_r = \begin{pmatrix} 0 & I_r \\ -I_r & 0 \end{pmatrix}$. -/
def siegelWeylMat (r : ℕ) (E : Type*) [CommRing E] :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := splitForm r E
/-- The long Weyl element $w_r$ belongs to $U(r, r)$. -/
theorem isSplitUnitary_siegelWeyl (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    IsSplitUnitary (siegelWeylMat r E) := by
  rw [isSplitUnitary_iff, siegelWeylMat, splitForm_conjTranspose, Matrix.mul_assoc,
    splitForm_sq, neg_mul_neg, Matrix.mul_one]
/-- The long Weyl element satisfies $w_r^2 = -I_{2r}$ and $w_r^{-1} = -w_r$. -/
theorem siegelWeylMat_sq_and_inv (r : ℕ) (E : Type*) [CommRing E] :
    siegelWeylMat r E * siegelWeylMat r E = -1 ∧ (siegelWeylMat r E)⁻¹ = -siegelWeylMat r E :=
  ⟨splitForm_sq r E, splitForm_inv r E⟩
/-- Weyl-Levi conjugation $w_r m(a) w_r^{-1} = m((a^\star)^{-1})$ for $a \in \mathrm{GL}_r(E)$. -/
theorem weyl_conj_leviMat {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) :
    siegelWeylMat r E * leviMat a * (siegelWeylMat r E)⁻¹ = leviMat (aᴴ)⁻¹ := by
  rw [(siegelWeylMat_sq_and_inv r E).2]
  unfold siegelWeylMat splitForm leviMat siegelLeviMat
  rw [fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
  simp only [neg_zero, neg_neg, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add]
  congr 1
  rw [conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
  exact (inv_eq_right_inv (nonsing_inv_mul a ha)).symm
/-- Weil's single-cell Bruhat block identity for mutually inverse $b, b_{\mathrm{inv}}$. -/
theorem bruhat_single_cell_block {r : ℕ} {E : Type*} [CommRing E]
    {b bInv : Matrix (Fin r) (Fin r) E} (hR : b * bInv = 1) (hL : bInv * b = 1) :
    siegelWeylMat r E * siegelUnipMat b * (-siegelWeylMat r E) =
      siegelLeviMat (-bInv) (-b) * siegelUnipMat (-b) *
        (-siegelWeylMat r E) * siegelUnipMat (-bInv) := by
  unfold siegelWeylMat splitForm siegelUnipMat siegelLeviMat
  rw [fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [neg_zero, neg_neg, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add, hL, hR, neg_add_cancel]
/-- Single-cell Bruhat decomposition inside $U(r, r)$ for nonsingular Hermitian $b$. -/
theorem bruhat_hermitian_inv {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) (hdet : IsUnit b.det) :
    siegelWeylMat r E * siegelUnipMat b * (siegelWeylMat r E)⁻¹ =
        leviMat (-b⁻¹) * siegelUnipMat (-b) * (siegelWeylMat r E)⁻¹ * siegelUnipMat (-b⁻¹) ∧
      siegelWeylMat r E * siegelUnipMat b * (siegelWeylMat r E)⁻¹ =
        siegelUnipMat (-b⁻¹) * leviMat (-b⁻¹) * (siegelWeylMat r E)⁻¹ * siegelUnipMat (-b⁻¹) := by
  have hinv : ((-b⁻¹)ᴴ)⁻¹ = -b := by
    rw [conjTranspose_neg, conjTranspose_nonsing_inv, isHermitianMat_iff.mp hb]
    exact inv_eq_right_inv (by rw [neg_mul_neg, nonsing_inv_mul b hdet])
  have h1 : siegelWeylMat r E * siegelUnipMat b * (siegelWeylMat r E)⁻¹ =
      leviMat (-b⁻¹) * siegelUnipMat (-b) * (siegelWeylMat r E)⁻¹ * siegelUnipMat (-b⁻¹) := by
    rw [(siegelWeylMat_sq_and_inv r E).2,
      bruhat_single_cell_block (mul_nonsing_inv b hdet) (nonsing_inv_mul b hdet), leviMat, hinv]
  refine ⟨h1, h1.trans ?_⟩
  congr 2
  unfold leviMat siegelLeviMat siegelUnipMat
  rw [hinv, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    neg_mul_neg, nonsing_inv_mul b hdet]
/-- Predicate stating that $H \in \mathrm{M}_m(E)$ is a non-degenerate Hermitian form. -/
def IsHermitianForm {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : Prop := IsHermitianMat H ∧ IsUnit H.det
/-- The $m \times m$ identity matrix defines a non-degenerate Hermitian form. -/
theorem isHermitianForm_one (m : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    IsHermitianForm (1 : Matrix (Fin m) (Fin m) E) :=
  ⟨isHermitianMat_one, det_one (n := Fin m) (R := E) ▸ isUnit_one⟩
/-- Predicate stating that $u \in \mathrm{M}_m(E)$ preserves $H$ ($u^\star H u = H$). -/
def IsFormUnitary {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H u : Matrix (Fin m) (Fin m) E) : Prop := uᴴ * H * u = H
/-- The identity matrix preserves any Hermitian form $H$. -/
theorem isFormUnitary_one {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : IsFormUnitary H 1 := by
  rw [IsFormUnitary, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
/-- Right $\mathrm{M}_r(E)$-action $(x \cdot a)_{q, i} = \sum_k x_{k, i} a_{k, q}$ on $V^r$. -/
def rightTupleAct {r m : ℕ} {E : Type*} [CommRing E]
    (x : Fin r → Fin m → E) (a : Matrix (Fin r) (Fin r) E) : Fin r → Fin m → E :=
  fun q i ↦ ∑ k : Fin r, x k i * a k q
/-- Left $\mathrm{M}_m(E)$-action $(u \cdot x)_{p, i} = \sum_k u_{i, k} x_{p, k}$ on $V^r$. -/
def leftUnitaryAct {r m : ℕ} {E : Type*} [CommRing E]
    (u : Matrix (Fin m) (Fin m) E) (x : Fin r → Fin m → E) : Fin r → Fin m → E :=
  fun p i ↦ ∑ k : Fin m, u i k * x p k
/-- Right action by $I_r$ is the identity on $V^r$. -/
@[scoped simp] theorem rightTupleAct_one {r m : ℕ} {E : Type*} [CommRing E]
    (x : Fin r → Fin m → E) : rightTupleAct x 1 = x := by
  ext q i
  simp only [rightTupleAct, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
/-- Associativity $(x \cdot a) \cdot b = x \cdot (a b)$ of `rightTupleAct`. -/
theorem rightTupleAct_mul {r m : ℕ} {E : Type*} [CommRing E]
    (x : Fin r → Fin m → E) (a b : Matrix (Fin r) (Fin r) E) :
    rightTupleAct (rightTupleAct x a) b = rightTupleAct x (a * b) := by
  ext q i
  simp_rw [rightTupleAct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
private theorem leftUnitaryAct_one {r m : ℕ} {E : Type*} [CommRing E]
    (x : Fin r → Fin m → E) : leftUnitaryAct 1 x = x := by
  ext p i
  simp only [leftUnitaryAct, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
private theorem leftUnitaryAct_mul {r m : ℕ} {E : Type*} [CommRing E]
    (u v : Matrix (Fin m) (Fin m) E) (x : Fin r → Fin m → E) :
    leftUnitaryAct (u * v) x = leftUnitaryAct u (leftUnitaryAct v x) := by
  ext p i
  simp_rw [leftUnitaryAct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
private theorem left_right_tuple_comm {r m : ℕ} {E : Type*} [CommRing E]
    (u : Matrix (Fin m) (Fin m) E) (x : Fin r → Fin m → E) (a : Matrix (Fin r) (Fin r) E) :
    leftUnitaryAct u (rightTupleAct x a) = rightTupleAct (leftUnitaryAct u x) a := by
  ext q i
  unfold leftUnitaryAct rightTupleAct
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Sesquilinear $r \times r$ cross-Gram matrix $\langle x, y \rangle_H$ on $V^r$. -/
def hermCrossMat {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x y : Fin r → Fin m → E) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun p q ↦ ∑ i : Fin m, ∑ j : Fin m, star (x p i) * H i j * y q j
/-- Concrete $r \times r$ Hermitian Gram matrix $\langle x, x \rangle_H$ on $V^r$. -/
def hermGramMat {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x : Fin r → Fin m → E) : Matrix (Fin r) (Fin r) E :=
  hermCrossMat H x x
private def colMat {r m : ℕ} {E : Type*} (x : Fin r → Fin m → E) : Matrix (Fin m) (Fin r) E :=
  Matrix.of fun i p ↦ x p i
private theorem hermCrossMat_eq_colMat {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x y : Fin r → Fin m → E) :
    hermCrossMat H x y = (colMat x)ᴴ * H * colMat y := by
  ext p q
  simp only [hermCrossMat, colMat, of_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
private theorem hermCrossMat_conjTranspose {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianMat H) (x y : Fin r → Fin m → E) :
    (hermCrossMat H x y)ᴴ = hermCrossMat H y x := by
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, isHermitianMat_iff.mp hH, Matrix.mul_assoc]
/-- For any Hermitian matrix $H$, the $r \times r$ Gram matrix `hermGramMat H x` is Hermitian. -/
theorem isHermitianMat_hermGram {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianMat H) (x : Fin r → Fin m → E) :
    IsHermitianMat (hermGramMat H x) := hermCrossMat_conjTranspose hH x x
private theorem hermCrossMat_right_act {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x y : Fin r → Fin m → E) (a b : Matrix (Fin r) (Fin r) E) :
    hermCrossMat H (rightTupleAct x a) (rightTupleAct y b) = aᴴ * hermCrossMat H x y * b := by
  have hx : colMat (rightTupleAct x a) = colMat x * a := Matrix.ext fun _ _ ↦ rfl
  have hy : colMat (rightTupleAct y b) = colMat y * b := Matrix.ext fun _ _ ↦ rfl
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hx, hy, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
/-- Right $\mathrm{M}_r(E)$-equivariance of `hermGramMat`. -/
theorem hermGramMat_right_act {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x : Fin r → Fin m → E) (a : Matrix (Fin r) (Fin r) E) :
    hermGramMat H (rightTupleAct x a) = aᴴ * hermGramMat H x * a :=
  hermCrossMat_right_act H x x a a
private theorem hermCrossMat_left_unitary {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H u : Matrix (Fin m) (Fin m) E} (hu : IsFormUnitary H u) (x y : Fin r → Fin m → E) :
    hermCrossMat H (leftUnitaryAct u x) (leftUnitaryAct u y) = hermCrossMat H x y := by
  have hx : colMat (leftUnitaryAct u x) = u * colMat x := Matrix.ext fun _ _ ↦ rfl
  have hy : colMat (leftUnitaryAct u y) = u * colMat y := Matrix.ext fun _ _ ↦ rfl
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hx, hy, conjTranspose_mul]
  calc (colMat x)ᴴ * uᴴ * H * (u * colMat y)
      = (colMat x)ᴴ * (uᴴ * H * u) * colMat y := by simp only [Matrix.mul_assoc]
    _ = (colMat x)ᴴ * H * colMat y := by rw [hu]
/-- Left $U(V)$-isometry invariance of `hermGramMat` when $u^\star H u = H$. -/
theorem hermGramMat_left_unitary {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H u : Matrix (Fin m) (Fin m) E} (hu : IsFormUnitary H u) (x : Fin r → Fin m → E) :
    hermGramMat H (leftUnitaryAct u x) = hermGramMat H x :=
  hermCrossMat_left_unitary hu x x
private noncomputable def rightTupleEquiv {r m : ℕ} {E : Type*} [CommRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) :
    (Fin r → Fin m → E) ≃ (Fin r → Fin m → E) where
  toFun x := rightTupleAct x a
  invFun y := rightTupleAct y a⁻¹
  left_inv x := by
    dsimp only
    rw [rightTupleAct_mul, mul_nonsing_inv a ha, rightTupleAct_one]
  right_inv y := by
    dsimp only
    rw [rightTupleAct_mul, nonsing_inv_mul a ha, rightTupleAct_one]
private noncomputable def leftUnitaryEquiv {r m : ℕ} {E : Type*} [CommRing E]
    {u : Matrix (Fin m) (Fin m) E} (hu : IsUnit u.det) :
    (Fin r → Fin m → E) ≃ (Fin r → Fin m → E) where
  toFun x := leftUnitaryAct u x
  invFun y := leftUnitaryAct u⁻¹ y
  left_inv x := by
    dsimp only
    rw [← leftUnitaryAct_mul, nonsing_inv_mul u hu, leftUnitaryAct_one]
  right_inv y := by
    dsimp only
    rw [← leftUnitaryAct_mul, mul_nonsing_inv u hu, leftUnitaryAct_one]
/-- Splitting character condition $\chi_E|_{F^\times} = \omega_{E/F}^m$ along $\iota : F \to E$. -/
def IsSplittingChar {F E : Type*} [CommRing F] [CommRing E]
    (ι : F →+* E) (omegaEF : F → ℂ) (m : ℕ) (chiE : E → ℂ) : Prop :=
  (∀ x y : E, chiE (x * y) = chiE x * chiE y) ∧ chiE 1 = 1 ∧
    (∀ z : E, IsUnit z → ‖chiE z‖ = 1) ∧ ∀ t : F, IsUnit t → chiE (ι t) = (omegaEF t) ^ m
/-- Multiplicative character trivial on Hermitian norms $z z^\star$ for units $z \in E^\times$. -/
def IsNormTrivial {E : Type*} [CommRing E] [StarRing E] (chiE : E → ℂ) : Prop :=
  (∀ x y : E, chiE (x * y) = chiE x * chiE y) ∧ chiE 1 = 1 ∧
    ∀ z : E, IsUnit z → chiE (z * star z) = 1
/-- Siegel Levi oscillator operator $\omega(m(a))$ on $V^r \to \mathbb{C}$. -/
noncomputable def leviOscAct {r m : ℕ} {E : Type*} [CommRing E]
    (detNorm : ℝ) (chiE : E → ℂ) (a : Matrix (Fin r) (Fin r) E)
    (Φ : (Fin r → Fin m → E) → ℂ) (x : Fin r → Fin m → E) : ℂ :=
  ((detNorm ^ ((m : ℝ) / 2) : ℝ) : ℂ) * chiE a.det * Φ (rightTupleAct x a)
/-- Identity action of `leviOscAct` at `detNorm = 1` and $a = I_r$. -/
@[scoped simp] theorem leviOscAct_one {r m : ℕ} {E : Type*} [CommRing E]
    {chiE : E → ℂ} (h1 : chiE 1 = 1) (Φ : (Fin r → Fin m → E) → ℂ) :
    leviOscAct 1 chiE 1 Φ = Φ := by
  ext x
  rw [leviOscAct, Real.one_rpow, Complex.ofReal_one, det_one, h1, one_mul, one_mul,
    rightTupleAct_one]
/-- Covariant composition law for `leviOscAct` under positive determinant norms. -/
theorem leviOscAct_comp {r m : ℕ} {E : Type*} [CommRing E]
    (d₁ d₂ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {chiE : E → ℂ}
    (hmul : ∀ x y : E, chiE (x * y) = chiE x * chiE y)
    (a b : Matrix (Fin r) (Fin r) E) (Φ : (Fin r → Fin m → E) → ℂ) :
    leviOscAct d₁ chiE a (leviOscAct d₂ chiE b Φ) = leviOscAct (d₁ * d₂) chiE (a * b) Φ := by
  ext x
  simp only [leviOscAct, Real.mul_rpow hd₁.le hd₂.le, Complex.ofReal_mul, det_mul, hmul,
    rightTupleAct_mul]
  ring
/-- Scalar center action of `leviOscAct` at $a = \iota(t) I_r$ under `IsSplittingChar`. -/
theorem leviOscAct_center {r m : ℕ} {F E : Type*} [CommRing F] [CommRing E]
    (ι : F →+* E) (omegaEF : F → ℂ) {chiE : E → ℂ} (hsplit : IsSplittingChar ι omegaEF m chiE)
    {t : F} (ht : IsUnit t) (detNorm : ℝ) (Φ : (Fin r → Fin m → E) → ℂ) (x : Fin r → Fin m → E) :
    leviOscAct detNorm chiE (ι t • (1 : Matrix (Fin r) (Fin r) E)) Φ x =
      ((detNorm ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (omegaEF t) ^ (m * r) *
        Φ (rightTupleAct x (ι t • 1)) := by
  have hpow : ∀ k : ℕ, chiE ((ι t) ^ k) = (chiE (ι t)) ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, hsplit.2.1]
    | succ k ih => rw [pow_succ, pow_succ, hsplit.1, ih]
  rw [leviOscAct, det_smul, Fintype.card_fin, det_one, mul_one, hpow r, hsplit.2.2.2 t ht,
    ← pow_mul]
/-- Weighted $L^2$-norm scaling of `leviOscAct` for $0 < \mathrm{detNorm}$ and unit $\det(a)$. -/
theorem leviOscAct_weighted_l2 {r m : ℕ} {E : Type*} [CommRing E] [Fintype E]
    (detNorm : ℝ) (hd : 0 < detNorm) {chiE : E → ℂ} {a : Matrix (Fin r) (Fin r) E}
    (ha : IsUnit a.det) (hnorm : ‖chiE a.det‖ = 1) (Φ : (Fin r → Fin m → E) → ℂ) :
    detNorm⁻¹ ^ m * ∑ x : Fin r → Fin m → E, ‖leviOscAct detNorm chiE a Φ x‖ ^ 2 =
      ∑ x : Fin r → Fin m → E, ‖Φ x‖ ^ 2 := by
  have hrpow_sq : (detNorm ^ ((m : ℝ) / 2)) ^ 2 = detNorm ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.le]
    have h2 : (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) := by
      push_cast
      ring
    rw [h2, Real.rpow_natCast]
  have hpt : ∀ x, ‖leviOscAct detNorm chiE a Φ x‖ ^ 2 =
      detNorm ^ m * ‖Φ (rightTupleAct x a)‖ ^ 2 := fun x ↦ by
    rw [leviOscAct, norm_mul, norm_mul, hnorm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hd.le _), mul_pow, hrpow_sq]
  simp_rw [hpt, ← Finset.mul_sum]
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hd.ne'), one_mul]
  exact Fintype.sum_equiv (rightTupleEquiv ha) _ (fun y ↦ ‖Φ y‖ ^ 2) (fun _ ↦ rfl)
/-- Unitary $L^2$-norm preservation of `leviOscAct` at `detNorm = 1`. -/
theorem leviOscAct_unit_l2 {r m : ℕ} {E : Type*} [CommRing E] [Fintype E]
    {chiE : E → ℂ} {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det)
    (hnorm : ‖chiE a.det‖ = 1) (Φ : (Fin r → Fin m → E) → ℂ) :
    (∑ x : Fin r → Fin m → E, ‖leviOscAct 1 chiE a Φ x‖ ^ 2) =
      ∑ x : Fin r → Fin m → E, ‖Φ x‖ ^ 2 := by
  simpa only [inv_one, one_pow, one_mul] using leviOscAct_weighted_l2 1 zero_lt_one ha hnorm Φ
/-- Predicate for a unitary additive character $\psi : E \to \mathbb{C}$. -/
def IsAdditiveChar {E : Type*} [AddZeroClass E] (ψ : E → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ s t : E, ψ (s + t) = ψ s * ψ t) ∧ ∀ t : E, ‖ψ t‖ = 1
/-- Unipotent Hermitian-moment oscillator operator $\omega(n(b))$ on $V^r \to \mathbb{C}$. -/
def unipOscAct {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ) (b : Matrix (Fin r) (Fin r) E)
    (Φ : (Fin r → Fin m → E) → ℂ) (x : Fin r → Fin m → E) : ℂ :=
  ψ ((b * hermGramMat H x).trace) * Φ x
/-- Identity action $\omega(n(0))\Phi = \Phi$ when $\psi(0) = 1$. -/
@[scoped simp] theorem unipOscAct_zero {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) {ψ : E → ℂ} (h0 : ψ 0 = 1) (Φ : (Fin r → Fin m → E) → ℂ) :
    unipOscAct H ψ 0 Φ = Φ := by
  ext x
  rw [unipOscAct, Matrix.zero_mul, trace_zero, h0, one_mul]
/-- Additive homomorphism $\omega(n(b_1 + b_2)) = \omega(n(b_1)) \circ \omega(n(b_2))$. -/
theorem unipOscAct_add {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) {ψ : E → ℂ} (hψ : IsAdditiveChar ψ)
    (b₁ b₂ : Matrix (Fin r) (Fin r) E) (Φ : (Fin r → Fin m → E) → ℂ) :
    unipOscAct H ψ (b₁ + b₂) Φ = unipOscAct H ψ b₁ (unipOscAct H ψ b₂ Φ) := by
  ext x
  simp only [unipOscAct, Matrix.add_mul, trace_add, hψ.2.1, mul_assoc]
/-- Pointwise norm preservation $\|\omega(n(b))\Phi(x)\| = \|\Phi(x)\|$. -/
theorem norm_unipOscAct {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) {ψ : E → ℂ} (hψ : IsAdditiveChar ψ)
    (b : Matrix (Fin r) (Fin r) E) (Φ : (Fin r → Fin m → E) → ℂ) (x : Fin r → Fin m → E) :
    ‖unipOscAct H ψ b Φ x‖ = ‖Φ x‖ := by rw [unipOscAct, norm_mul, hψ.2.2, one_mul]
/-- Finite $L^2$-norm isometry of `unipOscAct`. -/
theorem unipOscAct_l2_isometry {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) {ψ : E → ℂ} (hψ : IsAdditiveChar ψ)
    (b : Matrix (Fin r) (Fin r) E) (Φ : (Fin r → Fin m → E) → ℂ) :
    (∑ x : Fin r → Fin m → E, ‖unipOscAct H ψ b Φ x‖ ^ 2) = ∑ x : Fin r → Fin m → E, ‖Φ x‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [norm_unipOscAct H hψ]
/-- Left pullback action of $\mathrm{M}_m(E)$ on functions $\Phi : V^r \to \mathbb{C}$. -/
def unitaryPullback {r m : ℕ} {E : Type*} [CommRing E]
    (u : Matrix (Fin m) (Fin m) E) (Φ : (Fin r → Fin m → E) → ℂ)
    (x : Fin r → Fin m → E) : ℂ := Φ (leftUnitaryAct u x)
/-- `unitaryPullback` commutes with `leviOscAct` and `unipOscAct` under $u^\star H u = H$. -/
theorem unitaryPullback_parabolic {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H u : Matrix (Fin m) (Fin m) E} (hu : IsFormUnitary H u) (detNorm : ℝ) (chiE ψ : E → ℂ)
    (a b : Matrix (Fin r) (Fin r) E) (Φ : (Fin r → Fin m → E) → ℂ) :
    unitaryPullback u (leviOscAct detNorm chiE a Φ) =
        leviOscAct detNorm chiE a (unitaryPullback u Φ) ∧ unitaryPullback u (unipOscAct H ψ b Φ) =
        unipOscAct H ψ b (unitaryPullback u Φ) := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · simp only [unitaryPullback, leviOscAct, left_right_tuple_comm]
  · simp only [unitaryPullback, unipOscAct, hermGramMat_left_unitary hu]
/-- Exact operator Levi-unipotent intertwining for `leviOscAct` and `unipOscAct`. -/
theorem levi_conj_unipOscAct {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ) (detNorm : ℝ) (hd : 0 < detNorm)
    {chiE : E → ℂ} (hmul : ∀ x y : E, chiE (x * y) = chiE x * chiE y) (h1 : chiE 1 = 1)
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) (b : Matrix (Fin r) (Fin r) E)
    (Φ : (Fin r → Fin m → E) → ℂ) :
    leviOscAct detNorm chiE a (unipOscAct H ψ b (leviOscAct detNorm⁻¹ chiE a⁻¹ Φ)) =
      unipOscAct H ψ (a * b * aᴴ) Φ := by
  ext x
  simp only [leviOscAct, unipOscAct, rightTupleAct_mul, mul_nonsing_inv a ha, rightTupleAct_one]
  have hrpow : detNorm ^ ((m : ℝ) / 2) * detNorm⁻¹ ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow hd.le (inv_pos.mpr hd).le, mul_inv_cancel₀ hd.ne', Real.one_rpow]
  have hchi : chiE a.det * chiE (a⁻¹).det = 1 := by
    rw [← hmul, ← det_mul, mul_nonsing_inv a ha, det_one, h1]
  have htr : (b * hermGramMat H (rightTupleAct x a)).trace =
      ((a * b * aᴴ) * hermGramMat H x).trace := by
    rw [hermGramMat_right_act, ← Matrix.mul_assoc b, trace_mul_comm _ a]
    simp only [Matrix.mul_assoc]
  rw [htr]
  calc _ = (((detNorm ^ ((m : ℝ) / 2) * detNorm⁻¹ ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          (chiE a.det * chiE a⁻¹.det) * (ψ ((a * b * aᴴ * hermGramMat H x).trace) * Φ x) := by
        push_cast
        ring
    _ = ψ ((a * b * aᴴ * hermGramMat H x).trace) * Φ x := by
        rw [hrpow, hchi, Complex.ofReal_one, one_mul, one_mul]
/-- Involution-symmetrized matrix trace $\mathrm{tr}(M) + \mathrm{tr}(M)^\star$. -/
def starTrace {r : ℕ} {E : Type*} [AddCommMonoid E] [StarAddMonoid E]
    (M : Matrix (Fin r) (Fin r) E) : E := M.trace + star M.trace
/-- Non-degenerate unitary additive character with respect to $(w, c) \mapsto w c + (w c)^\star$. -/
def IsTraceNondeg {E : Type*} [CommRing E] [StarRing E] (ψ : E → ℂ) : Prop :=
  IsAdditiveChar ψ ∧ ∀ w : E, w ≠ 0 → ∃ c : E, ψ (w * c + star (w * c)) ≠ 1
/-- Finite $L^2$-inner product on $V^r \to \mathbb{C}$. -/
def oscInner {r m : ℕ} {E : Type*} [Fintype E] (Φ₁ Φ₂ : (Fin r → Fin m → E) → ℂ) : ℂ :=
  ∑ x : Fin r → Fin m → E, star (Φ₁ x) * Φ₂ x
/-- Normalized unitary Hermitian Fourier transform on $V^r$. -/
noncomputable def hermFourier {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ)
    (Φ : (Fin r → Fin m → E) → ℂ) (y : Fin r → Fin m → E) : ℂ :=
  (((Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ : ℝ) : ℂ) *
    ∑ x : Fin r → Fin m → E, Φ x * ψ (starTrace (hermCrossMat H x y))
/-- Inverse unitary Hermitian Fourier transform on $V^r$. -/
noncomputable def invFourier {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ)
    (Φ : (Fin r → Fin m → E) → ℂ) (x : Fin r → Fin m → E) : ℂ :=
  (((Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ : ℝ) : ℂ) *
    ∑ y : Fin r → Fin m → E, Φ y * ψ (-starTrace (hermCrossMat H y x))
/-- Long Weyl oscillator operator $(\omega(w_r)\Phi)(y) = \gamma^{-r} \widehat{\Phi}(y)$. -/
noncomputable def weylOscAct {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (γ : ℂ) (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ)
    (Φ : (Fin r → Fin m → E) → ℂ) (y : Fin r → Fin m → E) : ℂ :=
  (γ⁻¹) ^ r * hermFourier H ψ Φ y
/-- Inverse Weyl oscillator operator $\gamma^r (\mathcal{F}^{-1}\Phi)(x)$. -/
noncomputable def invWeylAct {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (γ : ℂ) (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ)
    (Φ : (Fin r → Fin m → E) → ℂ) (x : Fin r → Fin m → E) : ℂ :=
  γ ^ r * invFourier H ψ Φ x
/-- Equivalence of the square-root normalization $(|E|^{mr})^{-1/2}$ and $|E|^{-(mr)/2}$. -/
theorem hermFourier_scale_rpow (r m : ℕ) (E : Type*) [CommRing E] [Fintype E] :
    (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ =
      (Fintype.card E : ℝ) ^ (-(m * r : ℝ) / 2) := by
  have hpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
  congr 1
  push_cast
  ring
private theorem star_psi_eq_neg {E : Type*} [AddCommGroup E] {ψ : E → ℂ}
    (hψ : IsAdditiveChar ψ) (t : E) : star (ψ t) = ψ (-t) := by
  rw [eq_inv_of_mul_eq_one_left (by rw [← hψ.2.1, neg_add_cancel, hψ.1] : ψ (-t) * ψ t = 1)]
  refine eq_inv_of_mul_eq_one_left ?_
  change starRingEnd ℂ (ψ t) * ψ t = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.2.2, one_pow, Complex.ofReal_one]
private theorem starTrace_add {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (M N : Matrix (Fin r) (Fin r) E) : starTrace (M + N) = starTrace M + starTrace N := by
  simp only [starTrace, trace_add, star_add]
  ring
private theorem starTrace_neg {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (M : Matrix (Fin r) (Fin r) E) : starTrace (-M) = -starTrace M := by
  simp only [starTrace, trace_neg, star_neg]
  ring
private theorem starTrace_conj {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (M : Matrix (Fin r) (Fin r) E) : starTrace Mᴴ = starTrace M := by
  rw [starTrace, starTrace, trace_conjTranspose, star_star, add_comm]
private theorem hermCross_add_r {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x y₁ y₂ : Fin r → Fin m → E) :
    hermCrossMat H x (y₁ + y₂) = hermCrossMat H x y₁ + hermCrossMat H x y₂ := by
  have hc : colMat (y₁ + y₂) = colMat y₁ + colMat y₂ := Matrix.ext fun _ _ ↦ rfl
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hc, Matrix.mul_add]
private theorem hermCross_add_l {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x₁ x₂ y : Fin r → Fin m → E) :
    hermCrossMat H (x₁ + x₂) y = hermCrossMat H x₁ y + hermCrossMat H x₂ y := by
  have hc : colMat (x₁ + x₂) = colMat x₁ + colMat x₂ := Matrix.ext fun _ _ ↦ rfl
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hc,
    conjTranspose_add, Matrix.add_mul, Matrix.add_mul]
private theorem hermCross_neg_l {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x y : Fin r → Fin m → E) :
    hermCrossMat H (-x) y = -hermCrossMat H x y := by
  have hc : colMat (-x) = -colMat x := Matrix.ext fun _ _ ↦ rfl
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hc, conjTranspose_neg, Matrix.neg_mul,
    Matrix.neg_mul]
private theorem hermCross_neg_r {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x y : Fin r → Fin m → E) :
    hermCrossMat H x (-y) = -hermCrossMat H x y := by
  have hc : colMat (-y) = -colMat y := Matrix.ext fun _ _ ↦ rfl
  rw [hermCrossMat_eq_colMat, hermCrossMat_eq_colMat, hc, Matrix.mul_neg]
/-- Reflection identity relating `invFourier` and `hermFourier`. -/
theorem invFourier_eq_neg {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ) (Φ : (Fin r → Fin m → E) → ℂ)
    (x : Fin r → Fin m → E) : invFourier H ψ Φ x = hermFourier H ψ Φ (-x) :=
  congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [hermCross_neg_r, starTrace_neg])
/-- Character orthogonality for the Hermitian trace pairing over $V^r$. -/
theorem sum_psi_trace_orthog {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    [DecidableEq E] {H : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) (x₁ x₂ : Fin r → Fin m → E) :
    (∑ y : Fin r → Fin m → E, ψ (starTrace (hermCrossMat H (x₁ - x₂) y))) =
      if x₁ = x₂ then (Fintype.card E : ℂ) ^ (m * r) else 0 := by
  by_cases hxeq : x₁ = x₂
  · simp only [hxeq, sub_self, ↓reduceIte]
    have hz0 : ∀ y : Fin r → Fin m → E, starTrace (hermCrossMat H 0 y) = 0 := fun y ↦ by
      rw [hermCrossMat_eq_colMat, show colMat (0 : Fin r → Fin m → E) = 0 from rfl,
        conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, starTrace, trace_zero, star_zero,
        add_zero]
    simp_rw [hz0, hψ.1.1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul]
    norm_cast
  · simp only [hxeq, ↓reduceIte]
    set z := x₁ - x₂
    have hex : ∃ p₀ : Fin r, ∃ i₀ : Fin m, z p₀ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact (sub_ne_zero.mpr hxeq) (funext fun p ↦ funext fun i ↦ hall p i)
    rcases hex with ⟨p₀, i₀, hpz⟩
    have hw_ex : ∃ j₀ : Fin m, (∑ i : Fin m, star (z p₀ i) * H i j₀) ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have h1 : ((colMat z)ᴴ * H * H⁻¹) p₀ i₀ = star (z p₀ i₀) := by
        rw [Matrix.mul_assoc, mul_nonsing_inv H hH, Matrix.mul_one]
        rfl
      simp only [Matrix.mul_apply, conjTranspose_apply, colMat, of_apply, hzero, zero_mul,
        Finset.sum_const_zero] at h1
      exact hpz (star_eq_zero.mp h1.symm)
    rcases hw_ex with ⟨j₀, hw₀⟩
    rcases hψ.2 _ hw₀ with ⟨c, hc⟩
    let y₀ : Fin r → Fin m → E := fun p j ↦ if p = p₀ ∧ j = j₀ then c else 0
    have htr_y₀ : (hermCrossMat H z y₀).trace = (∑ i : Fin m, star (z p₀ i) * H i j₀) * c := by
      simp only [hermCrossMat, trace, diag_apply, of_apply, y₀, mul_ite, mul_zero]
      have h_p : ∀ p : Fin r,
          (∑ i : Fin m, ∑ j : Fin m, if p = p₀ ∧ j = j₀ then star (z p i) * H i j * c else 0) =
          if p = p₀ then (∑ i : Fin m, star (z p₀ i) * H i j₀) * c else 0 := fun p ↦ by
        by_cases hp : p = p₀
        · subst hp
          simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_mul]
        · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp only [h_p, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hshift : ψ (starTrace (hermCrossMat H z y₀)) *
        (∑ y : Fin r → Fin m → E, ψ (starTrace (hermCrossMat H z y))) =
        ∑ y : Fin r → Fin m → E, ψ (starTrace (hermCrossMat H z y)) := by
      rw [Finset.mul_sum]
      simp_rw [← hψ.1.2.1, ← starTrace_add, ← hermCross_add_r]
      exact Fintype.sum_equiv (Equiv.addLeft y₀) _
        (fun y ↦ ψ (starTrace (hermCrossMat H z y))) (fun _ ↦ rfl)
    have hne1 : ψ (starTrace (hermCrossMat H z y₀)) ≠ 1 := fun h1 ↦ hc (htr_y₀ ▸ h1)
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left
      (sub_ne_zero.mpr hne1)
private theorem sqrt_card_inv_sq {r m : ℕ} {E : Type*} [CommRing E] [Fintype E] :
    (((Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ : ℝ) : ℂ) *
      ((Fintype.card E : ℂ) ^ (m * r)) = 1 := by
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) ^ (m * r) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (m * r)
  have hr : (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ *
      (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ * ((Fintype.card E : ℝ) ^ (m * r)) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_one] using congr_arg Complex.ofReal hr
/-- Plancherel inner-product unitarity of `hermFourier`. -/
theorem hermFourier_plancherel {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) (Φ₁ Φ₂ : (Fin r → Fin m → E) → ℂ) :
    oscInner (hermFourier H ψ Φ₁) (hermFourier H ψ Φ₂) = oscInner Φ₁ Φ₂ := by
  classical
  set cR : ℝ := (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹
  have hcR : star (cR : ℂ) = (cR : ℂ) := Complex.conj_ofReal cR
  unfold oscInner hermFourier
  have hstep : ∀ y : Fin r → Fin m → E,
      star ((cR : ℂ) * ∑ x₁, Φ₁ x₁ * ψ (starTrace (hermCrossMat H x₁ y))) *
        ((cR : ℂ) * ∑ x₂, Φ₂ x₂ * ψ (starTrace (hermCrossMat H x₂ y))) =
      ((cR : ℂ) * (cR : ℂ)) * ∑ x₁, ∑ x₂,
        (star (Φ₁ x₁) * Φ₂ x₂) * ψ (starTrace (hermCrossMat H (x₂ - x₁) y)) := fun y ↦ by
    rw [star_mul, hcR, star_sum]
    have hm1 : ((∑ x₁, star (Φ₁ x₁ * ψ (starTrace (hermCrossMat H x₁ y)))) * (cR : ℂ)) *
        ((cR : ℂ) * ∑ x₂, Φ₂ x₂ * ψ (starTrace (hermCrossMat H x₂ y))) =
      ((cR : ℂ) * (cR : ℂ)) * ((∑ x₁, star (Φ₁ x₁ * ψ (starTrace (hermCrossMat H x₁ y)))) *
        (∑ x₂, Φ₂ x₂ * ψ (starTrace (hermCrossMat H x₂ y)))) := by ring
    rw [hm1]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [star_mul, star_psi_eq_neg hψ.1]
    have hphase : ψ (-starTrace (hermCrossMat H x₁ y)) * ψ (starTrace (hermCrossMat H x₂ y)) =
        ψ (starTrace (hermCrossMat H (x₂ - x₁) y)) := by
      rw [← hψ.1.2.1, ← starTrace_neg, ← starTrace_add, ← hermCross_neg_l, ← hermCross_add_l,
        neg_add_eq_sub]
    calc _ = (star (Φ₁ x₁) * Φ₂ x₂) *
            (ψ (-starTrace (hermCrossMat H x₁ y)) * ψ (starTrace (hermCrossMat H x₂ y))) := by ring
      _ = (star (Φ₁ x₁) * Φ₂ x₂) * ψ (starTrace (hermCrossMat H (x₂ - x₁) y)) := by rw [hphase]
  rw [Finset.sum_congr rfl fun y _ ↦ hstep y, ← Finset.mul_sum, Finset.sum_comm,
    show (∑ x₁, ∑ y, ∑ x₂,
      (star (Φ₁ x₁) * Φ₂ x₂) * ψ (starTrace (hermCrossMat H (x₂ - x₁) y))) =
      ∑ x₁, ∑ x₂, (star (Φ₁ x₁) * Φ₂ x₂) * (∑ y, ψ (starTrace (hermCrossMat H (x₂ - x₁) y))) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)]
  simp_rw [sum_psi_trace_orthog hH hψ]
  have hdiag : (∑ x₁, ∑ x₂,
      (star (Φ₁ x₁) * Φ₂ x₂) * (if x₂ = x₁ then (Fintype.card E : ℂ) ^ (m * r) else 0)) =
      ((Fintype.card E : ℂ) ^ (m * r)) * ∑ x₁, star (Φ₁ x₁) * Φ₂ x₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdiag, ← mul_assoc, sqrt_card_inv_sq, one_mul]
/-- Plancherel $L^2$-norm identity $\sum_y \|\widehat{\Phi}(y)\|^2 = \sum_x \|\Phi(x)\|^2$. -/
theorem hermFourier_l2_norm {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) (Φ : (Fin r → Fin m → E) → ℂ) :
    (∑ y : Fin r → Fin m → E, ‖hermFourier H ψ Φ y‖ ^ 2) = ∑ x : Fin r → Fin m → E, ‖Φ x‖ ^ 2 := by
  have h := congr_arg Complex.re (hermFourier_plancherel hH hψ Φ Φ)
  have hterm : ∀ f : (Fin r → Fin m → E) → ℂ, (oscInner f f).re = ∑ x, ‖f x‖ ^ 2 := fun f ↦ by
    rw [oscInner, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (starRingEnd ℂ (f x) * f x).re = ‖f x‖ ^ 2
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [hterm] using h
/-- Fourier inversion $\widehat{\widehat{\Phi}}(z) = \Phi(-z)$ for non-degenerate Hermitian $H$. -/
theorem hermFourier_inversion {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) (Φ : (Fin r → Fin m → E) → ℂ)
    (z : Fin r → Fin m → E) : hermFourier H ψ (hermFourier H ψ Φ) z = Φ (-z) := by
  classical
  set cR : ℝ := (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹
  unfold hermFourier
  have hpull : (cR : ℂ) * ∑ y, ((cR : ℂ) * ∑ x, Φ x * ψ (starTrace (hermCrossMat H x y))) *
        ψ (starTrace (hermCrossMat H y z)) =
      ((cR : ℂ) * (cR : ℂ)) * ∑ x, Φ x *
        (∑ y, ψ (starTrace (hermCrossMat H (x - (-z)) y))) := by
    have hy_in : ∀ y, ((cR : ℂ) * ∑ x, Φ x * ψ (starTrace (hermCrossMat H x y))) *
        ψ (starTrace (hermCrossMat H y z)) =
        (cR : ℂ) * ∑ x, Φ x *
          (ψ (starTrace (hermCrossMat H x y)) * ψ (starTrace (hermCrossMat H y z))) := fun y ↦ by
      rw [mul_assoc, Finset.sum_mul]
      simp_rw [mul_assoc]
    simp_rw [hy_in]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← hermCrossMat_conjTranspose hH.1 z y, starTrace_conj, ← hψ.1.2.1, ← starTrace_add,
      ← hermCross_add_l, sub_neg_eq_add]
  rw [hpull]
  simp only [sum_psi_trace_orthog hH.2 hψ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [mul_comm (Φ (-z)), ← mul_assoc, sqrt_card_inv_sq, one_mul]
private theorem hermFourier_comp_neg {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ)
    (Φ : (Fin r → Fin m → E) → ℂ) (y : Fin r → Fin m → E) :
    hermFourier H ψ (fun x ↦ Φ (-x)) y = hermFourier H ψ Φ (-y) :=
  congr_arg _ <| Fintype.sum_equiv (Equiv.neg (Fin r → Fin m → E)) _ _ fun x ↦ by
    simp only [Equiv.neg_apply, hermCross_neg_l, hermCross_neg_r, neg_neg]
/-- Two-sided inverse laws for `weylOscAct` and `invWeylAct` when $\gamma \neq 0$. -/
theorem weylOscAct_inv_cancel {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {γ : ℂ} (hγ : γ ≠ 0) {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) (Φ : (Fin r → Fin m → E) → ℂ) :
    weylOscAct γ H ψ (invWeylAct γ H ψ Φ) = Φ ∧ invWeylAct γ H ψ (weylOscAct γ H ψ Φ) = Φ := by
  have hlin : ∀ (c : ℂ) (f : (Fin r → Fin m → E) → ℂ) (w : Fin r → Fin m → E),
      hermFourier H ψ (fun x ↦ c * f x) w = c * hermFourier H ψ f w := fun c f w ↦ by
    unfold hermFourier
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_⟩
  · unfold weylOscAct invWeylAct
    rw [hlin, funext (invFourier_eq_neg H ψ Φ), hermFourier_comp_neg, hermFourier_inversion hH hψ,
      neg_neg, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ, one_pow, one_mul]
  · unfold invWeylAct
    rw [invFourier_eq_neg]
    unfold weylOscAct
    rw [hlin, hermFourier_inversion hH hψ, neg_neg, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ,
      one_pow, one_mul]
/-- Fourier-Levi intertwining for `weylOscAct` and `leviOscAct` under `IsNormTrivial`. -/
theorem weylOscAct_levi_intertwine {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (γ : ℂ) (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ) {chiE : E → ℂ} (hchi : IsNormTrivial chiE)
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) (Φ : (Fin r → Fin m → E) → ℂ) :
    weylOscAct γ H ψ (leviOscAct 1 chiE a Φ) = leviOscAct 1 chiE (aᴴ)⁻¹ (weylOscAct γ H ψ Φ) := by
  have haH := isUnit_det_conj ha
  have hchi_eq : chiE a.det = chiE ((aᴴ)⁻¹).det := by
    have hunit : chiE a.det * chiE (star a.det) = 1 := hchi.1 _ _ ▸ hchi.2.2 a.det ha
    have hinv : chiE (star a.det) * chiE ((aᴴ)⁻¹).det = 1 := by
      rw [← det_conjTranspose, ← hchi.1, ← det_mul, mul_nonsing_inv aᴴ haH, det_one, hchi.2.1]
    calc chiE a.det = chiE a.det * (chiE (star a.det) * chiE ((aᴴ)⁻¹).det) := by rw [hinv, mul_one]
      _ = (chiE a.det * chiE (star a.det)) * chiE ((aᴴ)⁻¹).det := by ring
      _ = chiE ((aᴴ)⁻¹).det := by rw [hunit, one_mul]
  ext y
  simp only [weylOscAct, leviOscAct, hermFourier, Real.one_rpow, Complex.ofReal_one, one_mul]
  rw [Fintype.sum_equiv (rightTupleEquiv ha)
    (fun x ↦ (chiE a.det * Φ (rightTupleAct x a)) * ψ (starTrace (hermCrossMat H x y)))
    (fun x' ↦ (chiE a.det * Φ x') *
      ψ (starTrace (hermCrossMat H x' (rightTupleAct y (aᴴ)⁻¹)))) (fun x ↦ by
      dsimp only [rightTupleEquiv, Equiv.coe_fn_mk]
      congr 2
      have h1 := hermCrossMat_right_act H (rightTupleAct x a) y a⁻¹ 1
      have h2 := hermCrossMat_right_act H (rightTupleAct x a) y 1 (aᴴ)⁻¹
      rw [rightTupleAct_mul, mul_nonsing_inv a ha, rightTupleAct_one, rightTupleAct_one,
        Matrix.mul_one, conjTranspose_nonsing_inv] at h1
      rw [rightTupleAct_one, conjTranspose_one, Matrix.one_mul] at h2
      rw [starTrace, starTrace, h1, h2, trace_mul_comm])]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hchi_eq]
  ring
/-- Left $U(V)$-commutation with the Weyl oscillator action $\omega(w_r)$. -/
theorem unitaryPullback_weylOscAct {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H u : Matrix (Fin m) (Fin m) E} (hu : IsFormUnitary H u) (hdet : IsUnit u.det)
    (γ : ℂ) (ψ : E → ℂ) (Φ : (Fin r → Fin m → E) → ℂ) :
    unitaryPullback u (weylOscAct γ H ψ Φ) = weylOscAct γ H ψ (unitaryPullback u Φ) := by
  ext y
  simp only [unitaryPullback, weylOscAct, hermFourier]
  congr 2
  refine (Fintype.sum_equiv (leftUnitaryEquiv hdet) _ _ (fun x ↦ ?_)).symm
  dsimp only [leftUnitaryEquiv, Equiv.coe_fn_mk]
  rw [hermCrossMat_left_unitary hu]
/-- Normalized $r$-fold Hermitian quadratic Gauss sum on $V^r$. -/
noncomputable def weilGaussSum {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ) (b : Matrix (Fin r) (Fin r) E) : ℂ :=
  (((Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ : ℝ) : ℂ) *
    ∑ x : Fin r → Fin m → E, ψ ((b * hermGramMat H x).trace)
/-- Normalized single-vector Hermitian quadratic Gauss sum on $V = \mathrm{Fin}\,m \to E$. -/
noncomputable def singleGaussSum {m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ : E → ℂ) : ℂ :=
  (((Real.sqrt ((Fintype.card E : ℝ) ^ m))⁻¹ : ℝ) : ℂ) *
    ∑ v : Fin m → E, ψ (∑ i : Fin m, ∑ j : Fin m, star (v i) * H i j * v j)
private theorem trace_herm_cross_sym {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianMat H)
    {c : Matrix (Fin r) (Fin r) E} (hc : IsHermitianMat c) (u v : Fin r → Fin m → E) :
    (c * hermCrossMat H u v).trace + (c * hermCrossMat H v u).trace =
      starTrace (hermCrossMat H u (rightTupleAct v c)) := by
  have hr := hermCrossMat_right_act H u v 1 c
  rw [rightTupleAct_one, conjTranspose_one, Matrix.one_mul] at hr
  have hc1 : (c * hermCrossMat H u v).trace = (hermCrossMat H u (rightTupleAct v c)).trace := by
    rw [trace_mul_comm, ← hr]
  have hc2 : (c * hermCrossMat H v u).trace =
      star ((hermCrossMat H u (rightTupleAct v c)).trace) := by
    rw [← hermCrossMat_conjTranspose hH u v]
    have hconj : c * (hermCrossMat H u v)ᴴ = (hermCrossMat H u v * c)ᴴ := by
      rw [conjTranspose_mul, isHermitianMat_iff.mp hc]
    rw [hconj, ← hr, trace_conjTranspose]
  rw [starTrace, hc1, hc2]
/-- Exact Hermitian completing-the-square trace identity over any commutative star-ring $E$. -/
theorem hermGram_complete_square {r m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianMat H)
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) (hdet : IsUnit b.det)
    (x y z : Fin r → Fin m → E) :
    (b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y)) =
      (b * hermGramMat H (x + rightTupleAct (z - y) b⁻¹)).trace +
        ((-b⁻¹) * hermGramMat H z).trace + ((-b⁻¹) * hermGramMat H y).trace +
        starTrace (hermCrossMat H y (rightTupleAct z b⁻¹)) := by
  set w := z - y
  set u := rightTupleAct w b⁻¹
  have hub : rightTupleAct u b = w := by
    unfold u
    rw [rightTupleAct_mul, nonsing_inv_mul b hdet, rightTupleAct_one]
  have hexp1 : hermGramMat H (x + u) =
      hermGramMat H x + hermCrossMat H x u + hermCrossMat H u x + hermGramMat H u := by
    unfold hermGramMat
    rw [hermCross_add_l, hermCross_add_r, hermCross_add_r]
    abel
  have htr_xu : (b * hermCrossMat H x u).trace + (b * hermCrossMat H u x).trace =
      starTrace (hermCrossMat H x w) := by rw [trace_herm_cross_sym hH hb x u, hub]
  have htr_uu : (b * hermGramMat H u).trace = (b⁻¹ * hermGramMat H w).trace := by
    unfold u
    rw [hermGramMat_right_act, isHermitianMat_iff.mp (isHermitianMat_inv hb hdet)]
    calc (b * (b⁻¹ * hermGramMat H w * b⁻¹)).trace
        = ((b * b⁻¹) * hermGramMat H w * b⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (b⁻¹ * hermGramMat H w).trace := by
          rw [mul_nonsing_inv b hdet, Matrix.one_mul, trace_mul_comm]
  have hgw : hermGramMat H w =
      hermGramMat H z - (hermCrossMat H y z + hermCrossMat H z y) + hermGramMat H y := by
    unfold w hermGramMat
    rw [sub_eq_add_neg, hermCross_add_l, hermCross_add_r, hermCross_add_r,
      hermCross_neg_l, hermCross_neg_l, hermCross_neg_r, hermCross_neg_r, neg_neg]
    abel
  have hexp_w : (b⁻¹ * hermGramMat H w).trace =
      (b⁻¹ * hermGramMat H z).trace + (b⁻¹ * hermGramMat H y).trace -
        starTrace (hermCrossMat H y (rightTupleAct z b⁻¹)) := by
    rw [hgw, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, trace_add, trace_sub, trace_add,
      trace_herm_cross_sym hH (isHermitianMat_inv hb hdet) y z]
    ring
  rw [hexp1, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
    add_assoc ((b * hermGramMat H x).trace), htr_xu, htr_uu, hexp_w, Matrix.neg_mul,
    Matrix.neg_mul, trace_neg, trace_neg]
  ring
/-- General Gaussian Bruhat intertwining theorem on $V^r$. -/
theorem weyl_conj_unip_gauss {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {γ : ℂ} (hγ : γ ≠ 0) {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ)
    {chiE : E → ℂ} (hmul : ∀ x y : E, chiE (x * y) = chiE x * chiE y) (h1 : chiE 1 = 1)
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) (hdet : IsUnit b.det)
    (Φ : (Fin r → Fin m → E) → ℂ) (z : Fin r → Fin m → E) :
    weylOscAct γ H ψ (unipOscAct H ψ b (invWeylAct γ H ψ Φ)) z =
      (weilGaussSum H ψ b * (γ⁻¹) ^ r * chiE (-b).det) * unipOscAct H ψ (-b⁻¹)
          (leviOscAct 1 chiE (-b⁻¹) (invWeylAct γ H ψ (unipOscAct H ψ (-b⁻¹) Φ))) z := by
  set cR : ℝ := (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹
  have hγ_cancel : (γ⁻¹) ^ r * γ ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hγ, one_pow]
  have hchi_cancel : chiE (-b).det * chiE (-b⁻¹).det = 1 := by
    rw [← hmul, ← det_mul, neg_mul_neg, mul_nonsing_inv b hdet, det_one, h1]
  have hlhs : weylOscAct γ H ψ (unipOscAct H ψ b (invWeylAct γ H ψ Φ)) z =
      ((cR : ℂ) * (cR : ℂ)) * ∑ y, Φ y *
        (∑ x, ψ ((b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y)))) := by
    simp only [weylOscAct, unipOscAct, invWeylAct, hermFourier, invFourier]
    have hstep1 : ∀ x, (ψ ((b * hermGramMat H x).trace) *
          (γ ^ r * ((cR : ℂ) * ∑ y, Φ y * ψ (-starTrace (hermCrossMat H y x))))) *
          ψ (starTrace (hermCrossMat H x z)) =
        (γ ^ r * (cR : ℂ)) * ∑ y, Φ y *
          ψ ((b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y))) := fun x ↦ by
      have hy_sum : (∑ y, Φ y * ψ (-starTrace (hermCrossMat H y x))) *
          (ψ ((b * hermGramMat H x).trace) * ψ (starTrace (hermCrossMat H x z))) =
          ∑ y, Φ y * ψ ((b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← hermCrossMat_conjTranspose hH.1 x y, starTrace_conj, mul_assoc, ← hψ.1.2.1,
          ← hψ.1.2.1]
        congr 2
        rw [← starTrace_neg, add_left_comm, ← starTrace_add, ← hermCross_neg_r, ← hermCross_add_r,
          neg_add_eq_sub]
      rw [← hy_sum]
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hstep1 x, ← Finset.mul_sum, Finset.sum_comm]
    calc _ = ((γ⁻¹) ^ r * γ ^ r) * ((cR : ℂ) * (cR : ℂ)) * ∑ y, ∑ x, Φ y *
            ψ ((b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y))) := by ring
      _ = ((cR : ℂ) * (cR : ℂ)) * ∑ y, Φ y * ∑ x,
            ψ ((b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y))) := by
          rw [hγ_cancel, one_mul]
          exact congr_arg _ (Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [hlhs]
  have hinner : ∀ y,
      (∑ x, ψ ((b * hermGramMat H x).trace + starTrace (hermCrossMat H x (z - y)))) =
      (∑ x', ψ ((b * hermGramMat H x').trace)) * ψ (((-b⁻¹) * hermGramMat H z).trace) *
        ψ (((-b⁻¹) * hermGramMat H y).trace) *
        ψ (starTrace (hermCrossMat H y (rightTupleAct z b⁻¹))) := fun y ↦ by
    simp_rw [hermGram_complete_square hH.1 hb hdet _ y z, hψ.1.2.1, ← Finset.sum_mul]
    congr 3
    exact Fintype.sum_equiv (Equiv.addRight (rightTupleAct (z - y) b⁻¹)) _
      (fun x' ↦ ψ ((b * hermGramMat H x').trace)) (fun _ ↦ rfl)
  simp_rw [hinner]
  have hrhs : unipOscAct H ψ (-b⁻¹)
        (leviOscAct 1 chiE (-b⁻¹) (invWeylAct γ H ψ (unipOscAct H ψ (-b⁻¹) Φ))) z =
      ψ (((-b⁻¹) * hermGramMat H z).trace) * (chiE (-b⁻¹).det * (γ ^ r * ((cR : ℂ) * ∑ y,
          (ψ (((-b⁻¹) * hermGramMat H y).trace) * Φ y) *
          ψ (starTrace (hermCrossMat H y (rightTupleAct z b⁻¹)))))) := by
    simp only [unipOscAct, leviOscAct, invWeylAct, invFourier]
    rw [Real.one_rpow, Complex.ofReal_one, one_mul, show rightTupleAct z (-b⁻¹) =
      -rightTupleAct z b⁻¹ from funext fun _ ↦ funext fun _ ↦ by
        simp only [rightTupleAct, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, Pi.neg_apply]]
    simp_rw [hermCross_neg_r, starTrace_neg, neg_neg]
    rfl
  rw [hrhs]
  set G := ∑ x', ψ ((b * hermGramMat H x').trace)
  set Pz := ψ (((-b⁻¹) * hermGramMat H z).trace)
  have hsum_pull : (∑ y, Φ y * ((G * Pz * ψ (((-b⁻¹) * hermGramMat H y).trace)) *
        ψ (starTrace (hermCrossMat H y (rightTupleAct z b⁻¹))))) =
      G * Pz * ∑ y, (ψ (((-b⁻¹) * hermGramMat H y).trace) * Φ y) *
        ψ (starTrace (hermCrossMat H y (rightTupleAct z b⁻¹))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_pull, show weilGaussSum H ψ b = (cR : ℂ) * G from rfl]
  calc _ = (((cR : ℂ) * G) * Pz * ((cR : ℂ) * ∑ y, (ψ (((-b⁻¹) * hermGramMat H y).trace) * Φ y) *
          ψ (starTrace (hermCrossMat H y (rightTupleAct z b⁻¹))))) *
          ((γ⁻¹) ^ r * γ ^ r) * (chiE (-b).det * chiE (-b⁻¹).det) := by
        rw [hγ_cancel, hchi_cancel, mul_one, mul_one]
        ring
    _ = ((cR : ℂ) * G * (γ⁻¹) ^ r * chiE (-b).det) * (Pz * (chiE (-b⁻¹).det * (γ ^ r *
          ((cR : ℂ) * ∑ y, (ψ (((-b⁻¹) * hermGramMat H y).trace) * Φ y) *
            ψ (starTrace (hermCrossMat H y (rightTupleAct z b⁻¹))))))) := by ring
/-- Every multi-dimensional Hermitian quadratic Gauss sum over nonsingular $H, b$ has norm $1$. -/
theorem norm_weilGaussSum_eq_one {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H) {ψ : E → ℂ} (hψ : IsTraceNondeg ψ)
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) (hdet : IsUnit b.det) :
    ‖weilGaussSum H ψ b‖ = 1 := by
  classical
  let δ : (Fin r → Fin m → E) → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hnorm_δ : (∑ x : Fin r → Fin m → E, ‖δ x‖ ^ 2) = 1 := by
    simp only [δ, apply_ite norm, norm_one, norm_zero, ite_pow, one_pow]
    rw [zero_pow (by norm_num : 2 ≠ 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbi_det : IsUnit (-b⁻¹).det :=
    IsUnit.of_mul_eq_one (-b).det (by rw [← det_mul, neg_mul_neg, nonsing_inv_mul b hdet, det_one])
  have hinv_norm : ∀ f : (Fin r → Fin m → E) → ℂ,
      (∑ z, ‖invWeylAct 1 H ψ f z‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := fun f ↦ by
    simp_rw [invWeylAct, one_pow, one_mul, invFourier_eq_neg]
    rw [Fintype.sum_equiv (Equiv.neg (Fin r → Fin m → E))
      (fun x ↦ ‖hermFourier H ψ f (-x)‖ ^ 2) (fun x ↦ ‖hermFourier H ψ f x‖ ^ 2) (fun _ ↦ rfl),
      hermFourier_l2_norm hH.2 hψ]
  let LHS := weylOscAct 1 H ψ (unipOscAct H ψ b (invWeylAct 1 H ψ δ))
  let RHS := unipOscAct H ψ (-b⁻¹)
    (leviOscAct 1 (fun _ ↦ 1) (-b⁻¹) (invWeylAct 1 H ψ (unipOscAct H ψ (-b⁻¹) δ)))
  have heq : ∀ z, LHS z = weilGaussSum H ψ b * RHS z := fun z ↦ by
    simpa only [inv_one, one_pow, mul_one] using weyl_conj_unip_gauss (chiE := fun _ ↦ 1)
      one_ne_zero hH hψ (fun _ _ ↦ (mul_one 1).symm) rfl hb hdet δ z
  have hLHS_norm : (∑ z, ‖LHS z‖ ^ 2) = 1 := by
    simp_rw [LHS, weylOscAct, inv_one, one_pow, one_mul]
    rw [hermFourier_l2_norm hH.2 hψ, unipOscAct_l2_isometry H hψ.1, hinv_norm, hnorm_δ]
  have hRHS_norm : (∑ z, ‖RHS z‖ ^ 2) = 1 := by
    rw [unipOscAct_l2_isometry H hψ.1, leviOscAct_unit_l2 hbi_det norm_one, hinv_norm,
      unipOscAct_l2_isometry H hψ.1, hnorm_δ]
  have hsq : ‖weilGaussSum H ψ b‖ ^ 2 = 1 := by
    calc _ = ‖weilGaussSum H ψ b‖ ^ 2 * ∑ z, ‖RHS z‖ ^ 2 := by rw [hRHS_norm, mul_one]
      _ = ∑ z, ‖LHS z‖ ^ 2 := (Finset.mul_sum _ _ _).trans
          (Finset.sum_congr rfl fun z _ ↦ by rw [heq z, norm_mul, mul_pow])
      _ = 1 := hLHS_norm
  nlinarith [norm_nonneg (weilGaussSum H ψ b)]
/-- Tensor-power factorization $\mathcal{G}(H, \psi, I_r) = \gamma_0(H, \psi)^r$. -/
theorem weilGaussSum_one_eq_pow {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) {ψ : E → ℂ} (hψ : IsAdditiveChar ψ) :
    weilGaussSum H ψ (1 : Matrix (Fin r) (Fin r) E) = (singleGaussSum H ψ) ^ r := by
  have hpsi_sum : ∀ f : Fin r → E, ψ (∑ p : Fin r, f p) = ∏ p : Fin r, ψ (f p) := fun f ↦
    Finset.induction_on Finset.univ (by rw [Finset.sum_empty, Finset.prod_empty, hψ.1])
      fun a t hat ih ↦ by rw [Finset.sum_insert hat, Finset.prod_insert hat, hψ.2.1, ih]
  have hscale : (((Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ : ℝ) : ℂ) =
      ((((Real.sqrt ((Fintype.card E : ℝ) ^ m))⁻¹ : ℝ) : ℂ)) ^ r := by
    have hpos : (0 : ℝ) ≤ (Fintype.card E : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg _) m
    have hr : (Real.sqrt ((Fintype.card E : ℝ) ^ (m * r)))⁻¹ =
        ((Real.sqrt ((Fintype.card E : ℝ) ^ m))⁻¹) ^ r := by
      rw [pow_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ r,
        ← Real.rpow_mul hpos, mul_comm (r : ℝ), Real.rpow_mul hpos, Real.rpow_natCast, inv_pow]
    simpa only [Complex.ofReal_pow] using congr_arg Complex.ofReal hr
  unfold weilGaussSum singleGaussSum
  rw [mul_pow, hscale]
  congr 1
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.one_mul, ← hpsi_sum]
  rfl
/-- Single-vector Hermitian quadratic Gauss sums over nonsingular $H$ have norm $1$. -/
theorem norm_singleGaussSum {m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) : ‖singleGaussSum H ψ‖ = 1 := by
  have h1 := norm_weilGaussSum_eq_one (r := 2) hH hψ isHermitianMat_one
    (det_one (n := Fin 2) (R := E) ▸ isUnit_one)
  rw [weilGaussSum_one_eq_pow H hψ.1, norm_pow] at h1
  nlinarith [norm_nonneg (singleGaussSum H ψ)]
/-- Weil's local root/index relation $\mathcal{G}(H, \psi, b) \gamma^{-r} \chi_E(\det(-b)) = 1$. -/
def IsWeilIndex {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (H : Matrix (Fin m) (Fin m) E) (ψ chiE : E → ℂ) (γ : ℂ)
    (b : Matrix (Fin r) (Fin r) E) : Prop :=
  ‖γ‖ = 1 ∧ weilGaussSum H ψ b * (γ⁻¹) ^ r * chiE (-b).det = 1
/-- Unconditional Weil index identity at $b = -I_r$ with $\gamma = \gamma_0(-H, \psi)$. -/
theorem isWeilIndex_neg_one_mat {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) {chiE : E → ℂ} (h1 : chiE 1 = 1) :
    IsWeilIndex H ψ chiE (singleGaussSum (-H) ψ) (-1 : Matrix (Fin r) (Fin r) E) := by
  have hnegH : IsHermitianForm (-H) := ⟨isHermitianMat_neg hH.1, by
    rw [show (-H) = (-1 : E) • H from Matrix.ext fun _ _ ↦ by
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul], det_smul]
    exact (IsUnit.pow _ isUnit_neg_one).mul hH.2⟩
  have hnorm : ‖singleGaussSum (-H) ψ‖ = 1 := norm_singleGaussSum hnegH hψ
  have hne : singleGaussSum (-H) ψ ≠ 0 :=
    fun hz ↦ one_ne_zero (hnorm.symm.trans (hz.symm ▸ norm_zero))
  have hgauss_eq : weilGaussSum H ψ (-1 : Matrix (Fin r) (Fin r) E) =
      weilGaussSum (-H) ψ (1 : Matrix (Fin r) (Fin r) E) := by
    unfold weilGaussSum
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Matrix.neg_mul, Matrix.one_mul, Matrix.one_mul, show hermGramMat (-H) x = -hermGramMat H x
        from Matrix.ext fun _ _ ↦ by
          simp only [hermGramMat, hermCrossMat, of_apply, Matrix.neg_apply, mul_neg, neg_mul,
            Finset.sum_neg_distrib]]
  refine ⟨hnorm, ?_⟩
  rw [hgauss_eq, weilGaussSum_one_eq_pow (-H) hψ.1, neg_neg, det_one, h1, mul_one, ← mul_pow,
    mul_inv_cancel₀ hne, one_pow]
/-- Exact cocycle-free Bruhat operator intertwining under `IsWeilIndex`. -/
theorem bruhat_osc_intertwine {r m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    {γ : ℂ} {H : Matrix (Fin m) (Fin m) E} (hH : IsHermitianForm H)
    {ψ : E → ℂ} (hψ : IsTraceNondeg ψ) {chiE : E → ℂ} (hchi : IsNormTrivial chiE)
    {b : Matrix (Fin r) (Fin r) E} (hb : IsHermitianMat b) (hdet : IsUnit b.det)
    (hw : IsWeilIndex H ψ chiE γ b) (Φ : (Fin r → Fin m → E) → ℂ) :
    weylOscAct γ H ψ (unipOscAct H ψ b (invWeylAct γ H ψ Φ)) = unipOscAct H ψ (-b⁻¹)
        (leviOscAct 1 chiE (-b⁻¹) (invWeylAct γ H ψ (unipOscAct H ψ (-b⁻¹) Φ))) := by
  have hγ_ne : γ ≠ 0 := fun hz ↦ one_ne_zero (hw.1.symm.trans (hz.symm ▸ norm_zero))
  exact funext fun z ↦ by
    rw [weyl_conj_unip_gauss hγ_ne hH hψ hchi.1 hchi.2.1 hb hdet Φ z, hw.2, one_mul]
/-- Trivial `StarRing` structure on `ZMod n` via commutativity. -/
scoped instance instStarMod (n : ℕ) : StarRing (ZMod n) := starRingOfComm
/-- Pure-data Bruhat cell triple $(b, -b^{-1}, -b)$ parameterizing $w_r n(b) w_r^{-1}$. -/
structure BruhatCell (r : ℕ) (E : Type*) where
  /-- Hermitian unipotent seed matrix $b \in \mathrm{M}_r(E)$. -/
  seedMat : Matrix (Fin r) (Fin r) E
  /-- Upper Levi block $-b^{-1} \in \mathrm{M}_r(E)$. -/
  leviBlock : Matrix (Fin r) (Fin r) E
  /-- Middle unipotent block $-b \in \mathrm{M}_r(E)$. -/
  rightUnip : Matrix (Fin r) (Fin r) E
/-- Well-formedness predicate exercising every field of `BruhatCell`. -/
def IsBruhatCell {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (P : BruhatCell r E) : Prop :=
  IsHermitianMat P.seedMat ∧ P.seedMat * (-P.leviBlock) = 1 ∧
    (-P.leviBlock) * P.seedMat = 1 ∧ P.rightUnip = -P.seedMat
/-- Every valid `BruhatCell` realizes Weil's single-cell Bruhat factorization in $U(r, r)$. -/
theorem bruhatCell_factorization {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {P : BruhatCell r E} (hP : IsBruhatCell P) :
    siegelWeylMat r E * siegelUnipMat P.seedMat * (-siegelWeylMat r E) =
      siegelLeviMat P.leviBlock P.rightUnip * siegelUnipMat P.rightUnip *
        (-siegelWeylMat r E) * siegelUnipMat P.leviBlock := by
  have h := bruhat_single_cell_block hP.2.1 hP.2.2.1
  rw [neg_neg] at h
  rw [hP.2.2.2, h]
/-- Ground `BruhatCell` producer of rank $r = 2$ over $\mathbb{Z}/3\mathbb{Z}$. -/
def zmod3Bruhat : BruhatCell 2 (ZMod 3) :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = j then 0 else 1,
   Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else if i = j then 1 else 2,
   Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = j then 0 else 2⟩
/-- Ground `BruhatCell` producer of rank $r = 2$ over $\mathbb{Z}/5\mathbb{Z}$. -/
def zmod5Bruhat : BruhatCell 2 (ZMod 5) :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else 2, Matrix.of fun i j ↦ if i = j then 2 else 1,
   Matrix.of fun i j ↦ if i = j then 4 else 3⟩
/-- Closed verification that `zmod3Bruhat` satisfies `IsBruhatCell`. -/
theorem isBruhatCell_zmod3 : IsBruhatCell zmod3Bruhat :=
  show zmod3Bruhat.seedMatᴴ = _ ∧ _ by decide
/-- Closed verification that `zmod5Bruhat` satisfies `IsBruhatCell`. -/
theorem isBruhatCell_zmod5 : IsBruhatCell zmod5Bruhat :=
  show zmod5Bruhat.seedMatᴴ = _ ∧ _ by decide
/-- Closed ground theorem exercising every field of `zmod3Bruhat` and `zmod5Bruhat`. -/
theorem bruhat_ground_distinct : zmod3Bruhat.seedMat ≠ zmod3Bruhat.leviBlock ∧
      zmod3Bruhat.leviBlock ≠ zmod3Bruhat.rightUnip ∧ zmod5Bruhat.seedMat ≠ zmod5Bruhat.leviBlock ∧
      zmod5Bruhat.leviBlock ≠ zmod5Bruhat.rightUnip := by decide
/-- Pure-data oscillator generator quadruple $(H, \psi, \chi_E, \gamma_V)$ on $V = E^m$. -/
structure OscillatorKernel (m : ℕ) (E : Type*) where
  /-- Hermitian Gram matrix $H \in \mathrm{M}_m(E)$. -/
  gramForm : Matrix (Fin m) (Fin m) E
  /-- Additive character $\psi : E \to \mathbb{C}$. -/
  addChar : E → ℂ
  /-- Multiplicative character $\chi_E : E \to \mathbb{C}$. -/
  splitChar : E → ℂ
  /-- Unitary Weil index factor $\gamma_V \in \mathbb{C}$. -/
  weilFactor : ℂ
/-- Admissibility predicate exercising every field of `OscillatorKernel`. -/
def IsAdmissibleOsc {m : ℕ} {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    (Q : OscillatorKernel m E) : Prop :=
  IsHermitianForm Q.gramForm ∧ IsTraceNondeg Q.addChar ∧
    IsNormTrivial Q.splitChar ∧ Q.weilFactor = singleGaussSum Q.gramForm Q.addChar
/-- Standard unitary additive character on $\mathbb{Z}/n\mathbb{Z}$ for $n \neq 0$. -/
noncomputable def zmodAddChar (n : ℕ) [NeZero n] (t : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((⟨t.val, ZMod.val_lt t⟩ : Fin n).val : ℂ) / (n : ℂ))
/-- For every $n \neq 0$, `zmodAddChar n` is a unitary additive character. -/
theorem isAdditiveChar_zmod (n : ℕ) [NeZero n] : IsAdditiveChar (zmodAddChar n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨by
      dsimp only [zmodAddChar]
      rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero],
    fun s t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [zmodAddChar]
    have hmod : ((s + t).val : ℂ) + (n : ℂ) * (((s.val + t.val) / n : ℕ) : ℂ) =
        (s.val : ℂ) + (t.val : ℂ) := by
      exact_mod_cast (ZMod.val_add s t ▸ Nat.mod_add_div (s.val + t.val) n)
    have hexp : 2 * Real.pi * Complex.I * ((s.val : ℂ) + (t.val : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I * ((s + t).val : ℂ) / (n : ℂ) +
          (((s.val + t.val) / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hmod]
      field_simp [hn]
    have hsum : 2 * Real.pi * Complex.I * (s.val : ℂ) / (n : ℂ) +
        2 * Real.pi * Complex.I * (t.val : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * ((s.val : ℂ) + (t.val : ℂ)) / (n : ℂ) := by ring
    rw [← Complex.exp_add, hsum, hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · dsimp only [zmodAddChar]
    have harg : 2 * Real.pi * Complex.I * (t.val : ℂ) / (n : ℂ) =
        (((2 * Real.pi * (t.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
private theorem zmodAddChar_ne_one {n : ℕ} [NeZero n] {t : ZMod n} (ht : t ≠ 0) :
    zmodAddChar n t ≠ 1 := by
  intro heq
  dsimp only [zmodAddChar] at heq
  rcases Complex.exp_eq_one_iff.mp heq with ⟨k, hk⟩
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hval : (t.val : ℂ) = (k : ℂ) * (n : ℂ) := mul_left_cancel₀ h2pi <| by
    rw [← div_mul_cancel₀ (2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ)) hn, hk]
    ring
  have hre := congr_arg Complex.re hval
  simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_im, mul_zero, sub_zero] at hre
  have hint : (t.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hre
  have hpos : 0 < t.val := Nat.pos_of_ne_zero fun hz ↦ ht (by
    rw [← ZMod.natCast_zmod_val t, hz, Nat.cast_zero])
  have hk_pos : 0 < k := by
    by_contra hle
    have hnp := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Nat.cast_nonneg n)
    omega
  nlinarith [ZMod.val_lt t]
/-- Trace non-degeneracy of `zmodAddChar 3` on $\mathbb{Z}/3\mathbb{Z}$. -/
theorem isTraceNondeg_zmod3 : IsTraceNondeg (zmodAddChar 3) :=
  ⟨isAdditiveChar_zmod 3, fun w hw ↦ ⟨1, zmodAddChar_ne_one
    ((by decide : ∀ x : ZMod 3, x ≠ 0 → x * 1 + star (x * 1) ≠ 0) w hw)⟩⟩
/-- Trace non-degeneracy of `zmodAddChar 5` on $\mathbb{Z}/5\mathbb{Z}$. -/
theorem isTraceNondeg_zmod5 : IsTraceNondeg (zmodAddChar 5) :=
  ⟨isAdditiveChar_zmod 5, fun w hw ↦ ⟨1, zmodAddChar_ne_one
    ((by decide : ∀ x : ZMod 5, x ≠ 0 → x * 1 + star (x * 1) ≠ 0) w hw)⟩⟩
/-- Quadratic Legendre character on $\mathbb{Z}/3\mathbb{Z}$ valued in $\mathbb{C}$. -/
def zmod3Char (x : ZMod 3) : ℂ := if x = 0 then 0 else if x = 1 then 1 else -1
/-- Quadratic Legendre character on $\mathbb{Z}/5\mathbb{Z}$ valued in $\mathbb{C}$. -/
def zmod5Char (x : ZMod 5) : ℂ := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
/-- Sign character $t \mapsto (t : \mathbb{C})$ on $\mathbb{Z}$. -/
def intSignChar (t : ℤ) : ℂ := (t : ℂ)
private def zmod3Sign (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1
private def zmod5Sign (x : ZMod 5) : ℤ := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
private theorem zmod3Char_eq (x : ZMod 3) : zmod3Char x = (zmod3Sign x : ℂ) := by
  unfold zmod3Char zmod3Sign
  split_ifs
  · norm_num
  · norm_num
  · norm_num
private theorem zmod5Char_eq (x : ZMod 5) : zmod5Char x = (zmod5Sign x : ℂ) := by
  unfold zmod5Char zmod5Sign
  split_ifs
  · norm_num
  · norm_num
  · norm_num
private theorem zmod3_ne_zero {z : ZMod 3} (hz : IsUnit z) : z ≠ 0 := fun h0 ↦
  (by decide : ¬ IsUnit (0 : ZMod 3)) (h0 ▸ hz)
private theorem zmod5_ne_zero {z : ZMod 5} (hz : IsUnit z) : z ≠ 0 := fun h0 ↦
  (by decide : ¬ IsUnit (0 : ZMod 5)) (h0 ▸ hz)
/-- `zmod3Char` is multiplicative and norm-trivial on $(\mathbb{Z}/3\mathbb{Z})^\times$. -/
theorem isNormTrivial_zmod3Char : IsNormTrivial zmod3Char := by
  have hmul : ∀ x y : ZMod 3, zmod3Sign (x * y) = zmod3Sign x * zmod3Sign y := by decide
  have hnm : ∀ z : ZMod 3, z ≠ 0 → zmod3Sign (z * star z) = 1 := by decide
  refine ⟨fun x y ↦ ?_, by rw [zmod3Char_eq, show zmod3Sign 1 = 1 by decide, Int.cast_one],
    fun z hz ↦ ?_⟩
  · rw [zmod3Char_eq, zmod3Char_eq, zmod3Char_eq]
    exact_mod_cast hmul x y
  · rw [zmod3Char_eq]
    exact_mod_cast hnm z (zmod3_ne_zero hz)
/-- `zmod5Char` is multiplicative and norm-trivial on $(\mathbb{Z}/5\mathbb{Z})^\times$. -/
theorem isNormTrivial_zmod5Char : IsNormTrivial zmod5Char := by
  have hmul : ∀ x y : ZMod 5, zmod5Sign (x * y) = zmod5Sign x * zmod5Sign y := by decide
  have hnm : ∀ z : ZMod 5, z ≠ 0 → zmod5Sign (z * star z) = 1 := by decide
  refine ⟨fun x y ↦ ?_, by rw [zmod5Char_eq, show zmod5Sign 1 = 1 by decide, Int.cast_one],
    fun z hz ↦ ?_⟩
  · rw [zmod5Char_eq, zmod5Char_eq, zmod5Char_eq]
    exact_mod_cast hmul x y
  · rw [zmod5Char_eq]
    exact_mod_cast hnm z (zmod5_ne_zero hz)
/-- Splitting character verification for `zmod5Char` in even Hermitian dimension $m = 2$. -/
theorem isSplittingChar_zmod5 :
    IsSplittingChar (Int.castRingHom (ZMod 5)) intSignChar 2 zmod5Char := by
  have habs : ∀ z : ZMod 5, z ≠ 0 → zmod5Sign z = 1 ∨ zmod5Sign z = -1 := by decide
  refine ⟨isNormTrivial_zmod5Char.1, isNormTrivial_zmod5Char.2.1, fun z hz ↦ ?_, fun t ht ↦ ?_⟩
  · rcases habs z (zmod5_ne_zero hz) with h1 | hm1
    · rw [zmod5Char_eq, h1, Int.cast_one, norm_one]
    · rw [zmod5Char_eq, hm1, Int.cast_neg, Int.cast_one, norm_neg, norm_one]
  · rcases Int.isUnit_iff.mp ht with rfl | rfl
    · rw [map_one, isNormTrivial_zmod5Char.2.1]
      norm_num [intSignChar]
    · rw [map_neg, map_one, zmod5Char_eq, show zmod5Sign (-1 : ZMod 5) = 1 by decide]
      norm_num [intSignChar]
/-- Splitting character verification for `zmod3Char` in odd Hermitian dimension $m = 3$. -/
theorem isSplittingChar_zmod3 :
    IsSplittingChar (Int.castRingHom (ZMod 3)) intSignChar 3 zmod3Char := by
  have habs : ∀ z : ZMod 3, z ≠ 0 → zmod3Sign z = 1 ∨ zmod3Sign z = -1 := by decide
  refine ⟨isNormTrivial_zmod3Char.1, isNormTrivial_zmod3Char.2.1, fun z hz ↦ ?_, fun t ht ↦ ?_⟩
  · rcases habs z (zmod3_ne_zero hz) with h1 | hm1
    · rw [zmod3Char_eq, h1, Int.cast_one, norm_one]
    · rw [zmod3Char_eq, hm1, Int.cast_neg, Int.cast_one, norm_neg, norm_one]
  · rcases Int.isUnit_iff.mp ht with rfl | rfl
    · rw [map_one, isNormTrivial_zmod3Char.2.1]
      norm_num [intSignChar]
    · rw [map_neg, map_one, zmod3Char_eq, show zmod3Sign (-1 : ZMod 3) = -1 by decide]
      norm_num [intSignChar]
/-- Ground `OscillatorKernel` producer of dimension $m = 2$ over $\mathbb{Z}/5\mathbb{Z}$. -/
noncomputable def zmod5Kernel : OscillatorKernel 2 (ZMod 5) :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = j then 3 else 2, zmodAddChar 5,
   zmod5Char, singleGaussSum
     (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then 1 else if i = j then 3 else 2)
     (zmodAddChar 5)⟩
/-- Ground `OscillatorKernel` producer of dimension $m = 3$ over $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def zmod3Kernel : OscillatorKernel 3 (ZMod 3) :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = j then 2
     else if (i.val + j.val = 1) ∨ (i.val + j.val = 3) then 1 else 0, zmodAddChar 3, zmod3Char,
   singleGaussSum (Matrix.of fun (i j : Fin 3) ↦ if i = 0 ∧ j = 0 then 1 else if i = j then 2
     else if (i.val + j.val = 1) ∨ (i.val + j.val = 3) then 1 else 0) (zmodAddChar 3)⟩
/-- Closed verification that `zmod5Kernel` is an admissible oscillator kernel. -/
theorem isAdmissibleOsc_zmod5 : IsAdmissibleOsc zmod5Kernel :=
  ⟨⟨show zmod5Kernel.gramFormᴴ = _ by decide,
    (show zmod5Kernel.gramForm.det = 4 by decide) ▸ (by decide : IsUnit (4 : ZMod 5))⟩,
   isTraceNondeg_zmod5, isNormTrivial_zmod5Char, rfl⟩
/-- Closed verification that `zmod3Kernel` is an admissible oscillator kernel. -/
theorem isAdmissibleOsc_zmod3 : IsAdmissibleOsc zmod3Kernel :=
  ⟨⟨show zmod3Kernel.gramFormᴴ = _ by decide,
    (show zmod3Kernel.gramForm.det = 1 by decide) ▸ isUnit_one⟩,
   isTraceNondeg_zmod3, isNormTrivial_zmod3Char, rfl⟩
/-- Closed theorem exercising every field of `zmod5Kernel`. -/
theorem zmod5Kernel_props : zmod5Kernel.gramForm.det = 4 ∧ zmod5Kernel.addChar 0 = 1 ∧
      zmod5Kernel.splitChar 2 = -1 ∧ ‖zmod5Kernel.weilFactor‖ = 1 :=
  ⟨by decide, (isAdditiveChar_zmod 5).1, by
    rw [show zmod5Kernel.splitChar 2 = zmod5Char 2 from rfl, zmod5Char_eq,
      show zmod5Sign 2 = -1 by decide, Int.cast_neg, Int.cast_one],
    isAdmissibleOsc_zmod5.2.2.2 ▸ norm_singleGaussSum isAdmissibleOsc_zmod5.1 isTraceNondeg_zmod5⟩
/-- Closed theorem exercising every field of `zmod3Kernel`. -/
theorem zmod3Kernel_props : zmod3Kernel.gramForm.det = 1 ∧ zmod3Kernel.addChar 0 = 1 ∧
      zmod3Kernel.splitChar 2 = -1 ∧ ‖zmod3Kernel.weilFactor‖ = 1 :=
  ⟨by decide, (isAdditiveChar_zmod 3).1, by
    rw [show zmod3Kernel.splitChar 2 = zmod3Char 2 from rfl, zmod3Char_eq,
      show zmod3Sign 2 = -1 by decide, Int.cast_neg, Int.cast_one],
    isAdmissibleOsc_zmod3.2.2.2 ▸ norm_singleGaussSum isAdmissibleOsc_zmod3.1 isTraceNondeg_zmod3⟩
/-- Sharpness counterexample 1: parity obstruction $\chi_3(-1) = -1 \neq (-1)^2$ at $m = 2$. -/
theorem not_isSplittingChar_zmod3 :
    ¬ IsSplittingChar (Int.castRingHom (ZMod 3)) intSignChar 2 zmod3Char := by
  intro hsplit
  have hneg1 := hsplit.2.2.2 (-1 : ℤ) (Int.isUnit_iff.mpr (Or.inr rfl))
  rw [map_neg, map_one, zmod3Char_eq, show zmod3Sign (-1 : ZMod 3) = -1 by decide] at hneg1
  norm_num [intSignChar] at hneg1
/-- Sharpness counterexample 2: for $r \ge 2$, a non-Hermitian $b$ fails $n(b) \in U(r, r)$. -/
theorem exists_unip_not_unitary {r : ℕ} (hr : 2 ≤ r) (E : Type*) [CommRing E] [StarRing E]
    [Nontrivial E] :
    ∃ b : Matrix (Fin r) (Fin r) E, ¬ IsHermitianMat b ∧ ¬ IsSplitUnitary (siegelUnipMat b) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by norm_num [i₀, i₁])
  let b : Matrix (Fin r) (Fin r) E := Matrix.of fun i j ↦ if i = i₀ ∧ j = i₁ then 1 else 0
  have hnotH : ¬ IsHermitianMat b := fun hb ↦ zero_ne_one <| by
    simpa only [conjTranspose_apply, b, of_apply, hne.symm, false_and, ↓reduceIte, star_zero,
      and_self] using congr_fun (congr_fun (isHermitianMat_iff.mp hb) i₀) i₁
  exact ⟨b, hnotH, fun hu ↦ hnotH (isSplitUnitary_siegelUnip_iff.mp hu)⟩
/-- Sharpness counterexample 3: singular $n(0) = I_{2r}$ fails single-cell Bruhat factorization. -/
theorem zero_unip_not_bruhat {r : ℕ} (hr : 2 ≤ r) {E : Type*} [CommRing E] [Nontrivial E]
    (a u d c : Matrix (Fin r) (Fin r) E) (hd : IsUnit d.det) :
    siegelWeylMat r E * siegelUnipMat 0 * (-siegelWeylMat r E) ≠
      Matrix.fromBlocks a u 0 d * (-siegelWeylMat r E) * siegelUnipMat c := by
  intro heq
  rw [siegelUnipMat_zero, Matrix.mul_one, siegelWeylMat, Matrix.mul_neg, splitForm_sq, neg_neg,
    splitForm, siegelUnipMat, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply,
    ← fromBlocks_one] at heq
  simp only [neg_zero, neg_neg, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero,
    zero_add, fromBlocks_inj] at heq
  have h0sm : (0 : Matrix (Fin r) (Fin r) E) = (0 : E) • (1 : Matrix (Fin r) (Fin r) E) :=
    Matrix.ext fun _ _ ↦ by simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_mul]
  have hd0 : (0 : Matrix (Fin r) (Fin r) E).det = 0 := by
    rw [h0sm, det_smul, Fintype.card_fin, det_one, mul_one, zero_pow (by omega : r ≠ 0)]
  exact not_isUnit_zero (hd0 ▸ heq.2.2.1 ▸ hd)

end NumberTheory.Automorphic.SiegelBruhatGenerator
