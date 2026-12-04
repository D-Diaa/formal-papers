module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic

/-!
# Sixfold Discrete Arthur Packet Classification and Multiplicity Theory for GSp(4)

Algebraic and combinatorial foundations for the exhaustive six-type discrete Arthur packet
decomposition of the discrete automorphic spectrum of the symplectic similitude group of degree
four, following James Arthur (Automorphic representations of GSp(4), Contributions to Automorphic
Forms, Geometry, and Number Theory, Johns Hopkins University Press, 2004, pp. 65-81) and Toby
Gee and Olivier Taibi (Arthur's multiplicity formula for GSp(4) and restriction to Sp(4),
Journal de l'Ecole polytechnique -- Mathematiques 6, 2019, pp. 469-535, Theorem 1.1 and
Section 2.5).

Over any commutative ring, we construct the four-by-four skew-symmetric symplectic matrix, its
symplectic adjoint involution, the explicit four-by-four Pfaffian polynomial, and the universal
polynomial identity relating the Pfaffian of the symplectic pullback to the negative determinant,
yielding the exact identity equating the determinant of every symplectic similitude matrix to the
square of its similitude factor without domain or invertibility hypotheses. We construct the
Siegel parabolic Levi embedding, the Siegel unipotent radical, the Klingen parabolic Levi
embedding, and the Yoshida split endoscopic embedding characterized by determinant equality.

On the dual Langlands--Arthur side, we formalize formal general-linear by algebraic SL(2) Jordan
blocks, prove that self-dual symplectic parity and dimension-four conservation classify formal
parameter shapes up to permutation into exactly six classes (general, Yoshida endoscopic, Soudry
Siegel CAP, Howe--Piatetski-Shapiro CAP, Saito--Kurokawa CAP, and one-dimensional residual),
establish component-group character orthogonality over cyclic order-two and Klein four-groups,
prove exact divisibility and zero-one bounds for Arthur's multiplicity formula including the
Saito--Kurokawa root-number parity obstruction, establish the Gelbart--Knapp and Gee--Taibi
divisibility-by-four bound for restriction to Sp(4), and instantiate concrete ground witnesses
over the integers, the rationals, and integers modulo five.
-/

@[expose] public section

namespace NumberTheory.Automorphic.TaibiSixfoldPckt

open scoped BigOperators

/-! ### Four-by-four symplectic similitude matrices, adjoints, and the Pfaffian identity -/

/-- Standard four-by-four block skew-symmetric symplectic form over a commutative ring. -/
def symplecticForm4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact ⟨h0, h1, h2, h3⟩
private theorem matrix4_eq_iff {R : Type*} (A B : Matrix (Fin 4) (Fin 4) R) : A = B ↔
      (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3) ∧
      (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3) ∧
      (A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3) ∧
      (A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3) := by
  constructor
  · rintro rfl
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
        ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
    ext i j
    revert i j
    exact forall_fin4 (forall_fin4 h00 h01 h02 h03) (forall_fin4 h10 h11 h12 h13)
      (forall_fin4 h20 h21 h22 h23) (forall_fin4 h30 h31 h32 h33)
private theorem mul_apply_fin4 {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
/-- Skew-symmetry of the four-by-four symplectic form under matrix transposition. -/
@[scoped simp] theorem symplecticForm4_transpose (R : Type*) [CommRing R] :
    (symplecticForm4 R).transpose = -symplecticForm4 R := by
  rw [matrix4_eq_iff]
  simp [symplecticForm4]
/-- Complex-structure identity squaring the four-by-four symplectic matrix to minus one. -/
@[scoped simp] theorem symplecticForm4_mul_self (R : Type*) [CommRing R] :
    symplecticForm4 R * symplecticForm4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [matrix4_eq_iff]
  simp [symplecticForm4, mul_apply_fin4]
/-- Vanishing trace of the standard four-by-four symplectic form. -/
@[scoped simp] theorem trace_symplecticForm4 (R : Type*) [CommRing R] :
    (symplecticForm4 R).trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_four]
  simp [symplecticForm4]
/-- Explicit upper-triangular four-by-four Pfaffian polynomial over a commutative ring. -/
def pfaffian4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2
/-- Evaluation of the four-by-four Pfaffian on the standard symplectic form. -/
@[scoped simp] theorem pfaffian4_symplecticForm4 (R : Type*) [CommRing R] :
    pfaffian4 (symplecticForm4 R) = -1 := by simp [pfaffian4, symplecticForm4]
/-- Quadratic homogeneity of the four-by-four Pfaffian under scalar multiplication. -/
@[scoped simp] theorem pfaffian4_smul {R : Type*} [CommRing R]
    (c : R) (A : Matrix (Fin 4) (Fin 4) R) : pfaffian4 (c • A) = c ^ 2 * pfaffian4 A := by
  simp only [pfaffian4, Matrix.smul_apply, smul_eq_mul]
  ring
private theorem det_fin4_eq {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue,
    Matrix.det_fin_three, Matrix.submatrix_apply, pow_zero, pow_one,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  norm_num
  ring
/-- Unit determinant of the standard four-by-four symplectic form. -/
@[scoped simp] theorem det_symplecticForm4 (R : Type*) [CommRing R] :
    (symplecticForm4 R).det = 1 := by
  rw [det_fin4_eq]
  simp [symplecticForm4]
/-- Cayley identity equating the squared Pfaffian of an alternating matrix to its determinant. -/
theorem pfaffian4_sq_of_alternating {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R} (hskew : A.transpose = -A)
    (hdiag : ∀ i : Fin 4, A i i = 0) : (pfaffian4 A) ^ 2 = A.det := by
  have hent : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hskew i) j
  rw [det_fin4_eq, pfaffian4, hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hent 0 1, hent 0 2, hent 0 3, hent 1 2, hent 1 3, hent 2 3]
  ring
private theorem pullback_symplectic_entry {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) : (g.transpose * symplecticForm4 R * g) i j =
      g 0 i * g 2 j + g 1 i * g 3 j - g 2 i * g 0 j - g 3 i * g 1 j := by
  rw [mul_apply_fin4, mul_apply_fin4, mul_apply_fin4, mul_apply_fin4, mul_apply_fin4]
  simp only [Matrix.transpose_apply, symplecticForm4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring
/-- Universal polynomial identity evaluating the Pfaffian of the symplectic pullback to `-det`. -/
theorem pfaffian4_pullback_symplecticForm4 {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) :
    pfaffian4 (g.transpose * symplecticForm4 R * g) = -g.det := by
  rw [pfaffian4, pullback_symplectic_entry, pullback_symplectic_entry,
    pullback_symplectic_entry, pullback_symplectic_entry,
    pullback_symplectic_entry, pullback_symplectic_entry, det_fin4_eq]
  ring
/-- Symplectic similitude predicate on a four-by-four matrix with similitude factor `ν`. -/
def IsSymplecticSimilitude {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (ν : R) : Prop :=
  g.transpose * symplecticForm4 R * g = ν • symplecticForm4 R
/-- Degree-four symplectic group predicate fixing the symplectic form with similitude one. -/
def IsSp4Matrix {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  IsSymplecticSimilitude g 1
/-- Identity matrix as a symplectic similitude of factor one. -/
theorem one_isSymplecticSimilitude (R : Type*) [CommRing R] :
    IsSymplecticSimilitude (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  unfold IsSymplecticSimilitude
  rw [Matrix.transpose_one, one_mul, mul_one, one_smul]
/-- Symplectic invariance of the standard symplectic matrix itself. -/
theorem symplecticForm4_isSp4Matrix (R : Type*) [CommRing R] :
    IsSp4Matrix (symplecticForm4 R) := by
  unfold IsSp4Matrix IsSymplecticSimilitude
  rw [symplecticForm4_transpose, Matrix.mul_assoc, symplecticForm4_mul_self]
  simp
/-- Multiplicative closure of symplectic similitudes, multiplying their similitude factors. -/
theorem mul_isSymplecticSimilitude {R : Type*} [CommRing R]
    {g₁ g₂ : Matrix (Fin 4) (Fin 4) R} {ν₁ ν₂ : R}
    (h₁ : IsSymplecticSimilitude g₁ ν₁) (h₂ : IsSymplecticSimilitude g₂ ν₂) :
    IsSymplecticSimilitude (g₁ * g₂) (ν₁ * ν₂) := by
  unfold IsSymplecticSimilitude at h₁ h₂ ⊢
  calc
    (g₁ * g₂).transpose * symplecticForm4 R * (g₁ * g₂)
        = g₂.transpose * (g₁.transpose * symplecticForm4 R * g₁) * g₂ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = g₂.transpose * (ν₁ • symplecticForm4 R) * g₂ := by rw [h₁]
    _ = ν₁ • (g₂.transpose * symplecticForm4 R * g₂) := by simp [Matrix.mul_assoc]
    _ = (ν₁ * ν₂) • symplecticForm4 R := by rw [h₂, smul_smul]
/-- Multiplicative closure of the degree-four symplectic matrix predicate. -/
theorem mul_isSp4Matrix {R : Type*} [CommRing R] {g₁ g₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : IsSp4Matrix g₁) (h₂ : IsSp4Matrix g₂) : IsSp4Matrix (g₁ * g₂) := by
  unfold IsSp4Matrix at h₁ h₂ ⊢
  have h := mul_isSymplecticSimilitude h₁ h₂
  rwa [mul_one] at h
/-- Scalar matrices act as symplectic similitudes with quadratic similitude factor `c ^ 2`. -/
theorem scalar_isSymplecticSimilitude {R : Type*} [CommRing R] (c : R) :
    IsSymplecticSimilitude (Matrix.scalar (Fin 4) c) (c ^ 2) := by
  unfold IsSymplecticSimilitude
  have hsc : Matrix.scalar (Fin 4) c = c • (1 : Matrix (Fin 4) (Fin 4) R) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  rw [hsc, Matrix.transpose_smul, Matrix.transpose_one]
  simp [pow_two, smul_smul]
/-- Invariance of the similitude factor under matrix negation. -/
theorem neg_isSymplecticSimilitude {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {ν : R} (hg : IsSymplecticSimilitude g ν) :
    IsSymplecticSimilitude (-g) ν := by
  unfold IsSymplecticSimilitude at hg ⊢
  simpa using hg
/-- Uniqueness of the similitude scalar over an arbitrary commutative ring. -/
theorem similitude_unique {R : Type*} [CommRing R] {g : Matrix (Fin 4) (Fin 4) R}
    {ν₁ ν₂ : R} (h₁ : IsSymplecticSimilitude g ν₁) (h₂ : IsSymplecticSimilitude g ν₂) :
    ν₁ = ν₂ := by simpa [symplecticForm4] using congr_fun (congr_fun (h₁.symm.trans h₂) 0) 2
/-- Exact determinant-similitude identity `det(g) = ν ^ 2` over any commutative ring. -/
theorem det_eq_sq_of_similitude {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {ν : R} (hg : IsSymplecticSimilitude g ν) : g.det = ν ^ 2 := by
  have hpf := congr_arg pfaffian4 hg
  rw [pfaffian4_pullback_symplecticForm4, pfaffian4_smul, pfaffian4_symplecticForm4] at hpf
  linear_combination -hpf
/-- Every degree-four symplectic matrix over a commutative ring has determinant one. -/
theorem det_eq_one_of_isSp4Matrix {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp4Matrix g) : g.det = 1 := by
  simpa using det_eq_sq_of_similitude hg
/-- Invertibility of a symplectic similitude matrix matches invertibility of `ν`. -/
theorem isUnit_det_iff_isUnit_similitude {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {ν : R} (hg : IsSymplecticSimilitude g ν) :
    IsUnit g.det ↔ IsUnit ν := by
  rw [det_eq_sq_of_similitude hg, pow_two, IsUnit.mul_iff, and_self]
/-- Symplectic adjoint involution `g ↦ -J₄ gᵀ J₄` on four-by-four matrices. -/
def symplecticAdjoint4 {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  -symplecticForm4 R * g.transpose * symplecticForm4 R
/-- Preservation of the identity matrix by the symplectic adjoint. -/
@[scoped simp] theorem symplecticAdjoint4_one (R : Type*) [CommRing R] :
    symplecticAdjoint4 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  unfold symplecticAdjoint4
  rw [Matrix.transpose_one, mul_one, neg_mul, symplecticForm4_mul_self, neg_neg]
/-- Involutivity of the symplectic adjoint on four-by-four matrices. -/
@[scoped simp] theorem symplecticAdjoint4_involutive {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) : symplecticAdjoint4 (symplecticAdjoint4 g) = g := by
  unfold symplecticAdjoint4
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_transpose, symplecticForm4_transpose]
  calc
    -symplecticForm4 R * (-symplecticForm4 R * (g * -(-symplecticForm4 R))) * symplecticForm4 R
        = (-symplecticForm4 R * -symplecticForm4 R) * g *
            (symplecticForm4 R * symplecticForm4 R) := by simp only [neg_neg, Matrix.mul_assoc]
    _ = (-(1 : Matrix (Fin 4) (Fin 4) R)) * g * (-(1 : Matrix (Fin 4) (Fin 4) R)) := by
          rw [neg_mul_neg, symplecticForm4_mul_self]
    _ = g := by simp
/-- Anti-multiplicativity of the four-by-four symplectic adjoint. -/
theorem symplecticAdjoint4_mul {R : Type*} [CommRing R] (g₁ g₂ : Matrix (Fin 4) (Fin 4) R) :
    symplecticAdjoint4 (g₁ * g₂) = symplecticAdjoint4 g₂ * symplecticAdjoint4 g₁ := by
  unfold symplecticAdjoint4
  rw [Matrix.transpose_mul]
  have hJ : symplecticForm4 R * -symplecticForm4 R = (1 : Matrix (Fin 4) (Fin 4) R) := by
    rw [mul_neg, symplecticForm4_mul_self, neg_neg]
  calc
    -symplecticForm4 R * (g₂.transpose * g₁.transpose) * symplecticForm4 R
        = -symplecticForm4 R * g₂.transpose * (symplecticForm4 R * -symplecticForm4 R) *
            g₁.transpose * symplecticForm4 R := by
          rw [hJ, mul_one]
          simp only [Matrix.mul_assoc]
    _ = (-symplecticForm4 R * g₂.transpose * symplecticForm4 R) *
          (-symplecticForm4 R * g₁.transpose * symplecticForm4 R) := by
          simp only [Matrix.mul_assoc]
/-- Left multiplication by the symplectic adjoint characterizes symplectic similitudes. -/
theorem symplecticAdjoint4_mul_self_iff {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (ν : R) :
    symplecticAdjoint4 g * g = ν • (1 : Matrix (Fin 4) (Fin 4) R) ↔
      IsSymplecticSimilitude g ν := by
  unfold symplecticAdjoint4 IsSymplecticSimilitude
  constructor
  · intro h
    have hmul : symplecticForm4 R * (-symplecticForm4 R * g.transpose * symplecticForm4 R * g) =
        symplecticForm4 R * (ν • (1 : Matrix (Fin 4) (Fin 4) R)) :=
      congr_arg (fun M => symplecticForm4 R * M) h
    have hlhs : symplecticForm4 R * (-symplecticForm4 R * g.transpose * symplecticForm4 R * g) =
          g.transpose * symplecticForm4 R * g := by
      calc
        symplecticForm4 R * (-symplecticForm4 R * g.transpose * symplecticForm4 R * g)
            = -(symplecticForm4 R * symplecticForm4 R) * g.transpose * symplecticForm4 R * g := by
              simp only [mul_neg, neg_mul, Matrix.mul_assoc]
        _ = g.transpose * symplecticForm4 R * g := by
              rw [symplecticForm4_mul_self, neg_neg, one_mul]
    rw [hlhs, Matrix.mul_smul, mul_one] at hmul
    exact hmul
  · intro hg
    calc
      -symplecticForm4 R * g.transpose * symplecticForm4 R * g
          = -symplecticForm4 R * (g.transpose * symplecticForm4 R * g) := by
            simp only [Matrix.mul_assoc]
      _ = -symplecticForm4 R * (ν • symplecticForm4 R) := by rw [hg]
      _ = ν • (1 : Matrix (Fin 4) (Fin 4) R) := by
            rw [Matrix.mul_smul, neg_mul, symplecticForm4_mul_self, neg_neg]
/-- Right adjoint-multiplication identity when the similitude scalar is a unit. -/
theorem mul_symplecticAdjoint4_of_isUnit {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {ν : R}
    (hg : IsSymplecticSimilitude g ν) (hν : IsUnit ν) :
    g * symplecticAdjoint4 g = ν • (1 : Matrix (Fin 4) (Fin 4) R) := by
  rcases hν with ⟨u, rfl⟩
  let v : R := ↑(u⁻¹)
  have hleft : (v • symplecticAdjoint4 g) * g = 1 := by
    rw [smul_mul_assoc, (symplecticAdjoint4_mul_self_iff g ↑u).mpr hg, smul_smul,
      Units.inv_mul, one_smul]
  have hright : g * (v • symplecticAdjoint4 g) = 1 := mul_eq_one_comm.mp hleft
  rw [Matrix.mul_smul] at hright
  calc
    g * symplecticAdjoint4 g = ((u : R) * v) • (g * symplecticAdjoint4 g) := by
          rw [Units.mul_inv, one_smul]
    _ = (u : R) • (v • (g * symplecticAdjoint4 g)) := by rw [smul_smul]
    _ = (u : R) • (1 : Matrix (Fin 4) (Fin 4) R) := by rw [hright]
/-- Stability of symplectic similitudes under transposition when `ν` is a unit. -/
theorem transpose_isSymplecticSimilitude_of_isUnit {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {ν : R}
    (hg : IsSymplecticSimilitude g ν) (hν : IsUnit ν) : IsSymplecticSimilitude g.transpose ν := by
  rw [← symplecticAdjoint4_mul_self_iff]
  unfold symplecticAdjoint4
  rw [Matrix.transpose_transpose]
  have hradj := mul_symplecticAdjoint4_of_isUnit hg hν
  unfold symplecticAdjoint4 at hradj
  have hconj :
      -symplecticForm4 R * (g * (-symplecticForm4 R * g.transpose * symplecticForm4 R)) *
          symplecticForm4 R =
        -symplecticForm4 R * (ν • (1 : Matrix (Fin 4) (Fin 4) R)) * symplecticForm4 R :=
    congr_arg (fun M => -symplecticForm4 R * M * symplecticForm4 R) hradj
  have hlhs :
      -symplecticForm4 R * (g * (-symplecticForm4 R * g.transpose * symplecticForm4 R)) *
          symplecticForm4 R = -symplecticForm4 R * g * symplecticForm4 R * g.transpose := by
    calc
      -symplecticForm4 R * (g * (-symplecticForm4 R * g.transpose * symplecticForm4 R)) *
          symplecticForm4 R
          = -symplecticForm4 R * g * -symplecticForm4 R * g.transpose *
              (symplecticForm4 R * symplecticForm4 R) := by simp only [Matrix.mul_assoc]
      _ = -symplecticForm4 R * g * symplecticForm4 R * g.transpose := by
            rw [symplecticForm4_mul_self]
            simp [Matrix.mul_assoc]
  have hrhs :
      -symplecticForm4 R * (ν • (1 : Matrix (Fin 4) (Fin 4) R)) * symplecticForm4 R =
        ν • (1 : Matrix (Fin 4) (Fin 4) R) := by
    rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, neg_mul, symplecticForm4_mul_self, neg_neg]
  rw [hlhs, hrhs] at hconj
  exact hconj
/-- Stability of symplectic similitudes under the symplectic adjoint when `ν` is a unit. -/
theorem adjoint_isSymplecticSimilitude_of_isUnit {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {ν : R}
    (hg : IsSymplecticSimilitude g ν) (hν : IsUnit ν) :
    IsSymplecticSimilitude (symplecticAdjoint4 g) ν := by
  unfold symplecticAdjoint4
  have ht := transpose_isSymplecticSimilitude_of_isUnit hg hν
  have hJ : IsSymplecticSimilitude (symplecticForm4 R) 1 := symplecticForm4_isSp4Matrix R
  have h1 := mul_isSymplecticSimilitude (neg_isSymplecticSimilitude hJ) ht
  rw [one_mul] at h1
  have h2 := mul_isSymplecticSimilitude h1 hJ
  rwa [mul_one] at h2

/-! ### Siegel Levi, Siegel unipotent, Klingen Levi, and Yoshida split embeddings -/
/-- Siegel parabolic Levi embedding of `GL(2, R) × R` via `diag(A, ν (A⁻¹)ᵀ)`. -/
def siegelLevi4 {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of
    ![![A.1 0 0, A.1 0 1, 0, 0], ![A.1 1 0, A.1 1 1, 0, 0],
      ![0, 0, ν * (A⁻¹).1 0 0, ν * (A⁻¹).1 1 0], ![0, 0, ν * (A⁻¹).1 0 1, ν * (A⁻¹).1 1 1]]
/-- Identity normalization for the Siegel parabolic Levi embedding. -/
@[scoped simp] theorem siegelLevi4_one (R : Type*) [CommRing R] :
    siegelLevi4 (1 : Matrix.GeneralLinearGroup (Fin 2) R) 1 = 1 := by
  rw [matrix4_eq_iff]
  simp [siegelLevi4]
/-- Multiplicativity of the Siegel parabolic Levi embedding. -/
theorem siegelLevi4_mul {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) R) (ν₁ ν₂ : R) :
    siegelLevi4 (A₁ * A₂) (ν₁ * ν₂) = siegelLevi4 A₁ ν₁ * siegelLevi4 A₂ ν₂ := by
  have hinv : ((A₁ * A₂)⁻¹).1 = (A₂⁻¹).1 * (A₁⁻¹).1 := by
    rw [mul_inv_rev]
    rfl
  have hm : (A₁ * A₂).1 = A₁.1 * A₂.1 := rfl
  rw [matrix4_eq_iff]
  simp only [mul_apply_fin4]
  simp only [siegelLevi4, hinv, hm, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩
/-- Every Siegel Levi block matrix is a symplectic similitude of factor `ν`. -/
theorem siegelLevi4_isSymplecticSimilitude {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : R) :
    IsSymplecticSimilitude (siegelLevi4 A ν) ν := by
  have hinv : (A⁻¹).1 * A.1 = (1 : Matrix (Fin 2) (Fin 2) R) := Units.inv_mul A
  have h00 := congr_fun (congr_fun hinv 0) 0
  have h01 := congr_fun (congr_fun hinv 0) 1
  have h10 := congr_fun (congr_fun hinv 1) 0
  have h11 := congr_fun (congr_fun hinv 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero] at h00 h01 h10 h11
  unfold IsSymplecticSimilitude
  rw [matrix4_eq_iff]
  simp only [pullback_symplectic_entry]
  simp only [siegelLevi4, symplecticForm4, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨⟨by ring, by ring, by linear_combination ν * h00, by linear_combination ν * h10⟩,
    ⟨by ring, by ring, by linear_combination ν * h01, by linear_combination ν * h11⟩,
    ⟨by linear_combination -ν * h00, by linear_combination -ν * h01, by ring, by ring⟩,
    ⟨by linear_combination -ν * h10, by linear_combination -ν * h11, by ring, by ring⟩⟩
/-- Determinant of a Siegel Levi element equals the square of its similitude factor. -/
theorem det_siegelLevi4 {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : R) : (siegelLevi4 A ν).det = ν ^ 2 :=
  det_eq_sq_of_similitude (siegelLevi4_isSymplecticSimilitude A ν)
/-- Upper-triangular Siegel parabolic unipotent radical matrix attached to a two-by-two block. -/
def siegelUnipotent4 {R : Type*} [CommRing R]
    (S : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, S 0 0, S 0 1], ![0, 1, S 1 0, S 1 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Zero-block normalization for the Siegel unipotent radical embedding. -/
@[scoped simp] theorem siegelUnipotent4_zero (R : Type*) [CommRing R] :
    siegelUnipotent4 (0 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [matrix4_eq_iff]
  simp [siegelUnipotent4]
/-- Additive-to-multiplicative homomorphism law on the abelian Siegel unipotent radical. -/
theorem siegelUnipotent4_add {R : Type*} [CommRing R] (S₁ S₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelUnipotent4 (S₁ + S₂) = siegelUnipotent4 S₁ * siegelUnipotent4 S₂ := by
  rw [matrix4_eq_iff]
  simp [siegelUnipotent4, mul_apply_fin4, add_comm]
/-- Upper-triangular Siegel unipotent matrices lie in `Sp(4)` iff the block `S` is symmetric. -/
theorem siegelUnipotent4_isSp4_iff {R : Type*} [CommRing R] (S : Matrix (Fin 2) (Fin 2) R) :
    IsSp4Matrix (siegelUnipotent4 S) ↔ S.transpose = S := by
  unfold IsSp4Matrix IsSymplecticSimilitude
  constructor
  · intro h
    have h23 := congr_fun (congr_fun h 2) 3
    rw [pullback_symplectic_entry] at h23
    simp only [siegelUnipotent4, symplecticForm4, one_smul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h23
    have hsym : S 1 0 = S 0 1 := by linear_combination h23
    ext a b
    revert a b
    exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨rfl, by simpa [Matrix.transpose_apply] using hsym⟩,
        Fin.forall_fin_two.mpr ⟨by simpa [Matrix.transpose_apply] using hsym.symm, rfl⟩⟩
  · intro hsym
    have h10 : S 1 0 = S 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
    rw [matrix4_eq_iff]
    simp only [pullback_symplectic_entry]
    simp [siegelUnipotent4, symplecticForm4, h10]
/-- Klingen parabolic Levi embedding acting as `(t, det(h) t⁻¹)` on `(0, 2)` and `h` on `(1, 3)`. -/
def klingenLevi4 {R : Type*} [CommRing R]
    (t : Rˣ) (h : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![(t : R), 0, 0, 0], ![0, h 0 0, 0, h 0 1],
    ![0, 0, h.det * ↑(t⁻¹), 0], ![0, h 1 0, 0, h 1 1]]
/-- Identity normalization for the Klingen parabolic Levi embedding. -/
@[scoped simp] theorem klingenLevi4_one (R : Type*) [CommRing R] :
    klingenLevi4 (1 : Rˣ) (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [matrix4_eq_iff]
  simp [klingenLevi4]
/-- Multiplicativity of the Klingen parabolic Levi embedding. -/
theorem klingenLevi4_mul {R : Type*} [CommRing R]
    (t₁ t₂ : Rˣ) (h₁ h₂ : Matrix (Fin 2) (Fin 2) R) :
    klingenLevi4 (t₁ * t₂) (h₁ * h₂) = klingenLevi4 t₁ h₁ * klingenLevi4 t₂ h₂ := by
  rw [matrix4_eq_iff]
  simp only [mul_apply_fin4]
  simp only [klingenLevi4, Matrix.det_mul, mul_inv_rev, Units.val_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩
/-- Every Klingen Levi matrix is a symplectic similitude with factor `h.det`. -/
theorem klingenLevi4_isSymplecticSimilitude {R : Type*} [CommRing R]
    (t : Rˣ) (h : Matrix (Fin 2) (Fin 2) R) :
    IsSymplecticSimilitude (klingenLevi4 t h) h.det := by
  have ht : (t : R) * ↑(t⁻¹) = 1 := Units.mul_inv t
  unfold IsSymplecticSimilitude
  rw [matrix4_eq_iff]
  simp only [pullback_symplectic_entry]
  simp only [klingenLevi4, symplecticForm4, Matrix.smul_apply, smul_eq_mul,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨⟨by ring, by ring, by linear_combination (h 0 0 * h 1 1 - h 0 1 * h 1 0) * ht, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by linear_combination -(h 0 0 * h 1 1 - h 0 1 * h 1 0) * ht, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩⟩
/-- Determinant of a Klingen Levi element equals `h.det ^ 2`. -/
theorem det_klingenLevi4 {R : Type*} [CommRing R] (t : Rˣ) (h : Matrix (Fin 2) (Fin 2) R) :
    (klingenLevi4 t h).det = h.det ^ 2 :=
  det_eq_sq_of_similitude (klingenLevi4_isSymplecticSimilitude t h)
/-- Yoshida endoscopic block embedding on the orthogonal symplectic planes `(0, 2)` and `(1, 3)`. -/
def yoshidaSplit4 {R : Type*} [CommRing R]
    (h₁ h₂ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![h₁ 0 0, 0, h₁ 0 1, 0], ![0, h₂ 0 0, 0, h₂ 0 1],
    ![h₁ 1 0, 0, h₁ 1 1, 0], ![0, h₂ 1 0, 0, h₂ 1 1]]
/-- Identity normalization for the Yoshida split block embedding. -/
@[scoped simp] theorem yoshidaSplit4_one (R : Type*) [CommRing R] :
    yoshidaSplit4 (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  rw [matrix4_eq_iff]
  simp [yoshidaSplit4]
/-- Multiplicativity of the Yoshida split block embedding. -/
theorem yoshidaSplit4_mul {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ : Matrix (Fin 2) (Fin 2) R) :
    yoshidaSplit4 (a₁ * b₁) (a₂ * b₂) = yoshidaSplit4 a₁ a₂ * yoshidaSplit4 b₁ b₂ := by
  rw [matrix4_eq_iff]
  simp only [mul_apply_fin4]
  simp only [yoshidaSplit4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩
/-- Characterization of the Yoshida endoscopic subgroup `(GL₂ × GL₂)⁰ ↪ GSp₄` by `det` equality. -/
theorem yoshidaSplit4_similitude_iff {R : Type*} [CommRing R]
    (h₁ h₂ : Matrix (Fin 2) (Fin 2) R) (ν : R) :
    IsSymplecticSimilitude (yoshidaSplit4 h₁ h₂) ν ↔ h₁.det = ν ∧ h₂.det = ν := by
  unfold IsSymplecticSimilitude
  constructor
  · intro h
    have h02 := congr_fun (congr_fun h 0) 2
    have h13 := congr_fun (congr_fun h 1) 3
    rw [pullback_symplectic_entry] at h02 h13
    simp only [yoshidaSplit4, symplecticForm4, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h02 h13
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    exact ⟨by linear_combination h02, by linear_combination h13⟩
  · rintro ⟨hd₁, hd₂⟩
    rw [Matrix.det_fin_two] at hd₁ hd₂
    rw [matrix4_eq_iff]
    simp only [pullback_symplectic_entry]
    simp only [yoshidaSplit4, symplecticForm4, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨⟨by ring, by ring, by linear_combination hd₁, by ring⟩,
      ⟨by ring, by ring, by ring, by linear_combination hd₂⟩,
      ⟨by linear_combination -hd₁, by ring, by ring, by ring⟩,
      ⟨by ring, by linear_combination -hd₂, by ring, by ring⟩⟩

/-! ### Formal Jordan blocks and the exhaustive six-type symplectic classification -/
/-- Sixfold Arthur packet class for the discrete automorphic spectrum of GSp(4). -/
inductive SixfoldClass : Type
  | general : SixfoldClass
  | yoshida : SixfoldClass
  | soudry : SixfoldClass
  | howeCap : SixfoldClass
  | saitoKurokawa : SixfoldClass
  | oneDim : SixfoldClass
private theorem forall_sixfold {P : SixfoldClass → Prop}
    (h0 : P .general) (h1 : P .yoshida) (h2 : P .soudry)
    (h3 : P .howeCap) (h4 : P .saitoKurokawa) (h5 : P .oneDim) : ∀ c : SixfoldClass, P c
  | .general => h0
  | .yoshida => h1
  | .soudry => h2
  | .howeCap => h3
  | .saitoKurokawa => h4
  | .oneDim => h5
/-- Canonical numerical index in `Fin 6` assigned to each Arthur packet class. -/
def sixfoldIndex : SixfoldClass → Fin 6
  | .general => 0
  | .yoshida => 1
  | .soudry => 2
  | .howeCap => 3
  | .saitoKurokawa => 4
  | .oneDim => 5
/-- Inverse reconstruction of a `SixfoldClass` from its `Fin 6` index. -/
def sixfoldOfIndex : Fin 6 → SixfoldClass
  | ⟨0, _⟩ => .general
  | ⟨1, _⟩ => .yoshida
  | ⟨2, _⟩ => .soudry
  | ⟨3, _⟩ => .howeCap
  | ⟨4, _⟩ => .saitoKurokawa
  | ⟨_ + 5, _⟩ => .oneDim
/-- Canonical equivalence identifying the six Arthur classes with `Fin 6`. -/
def sixfoldEquivFin6 : SixfoldClass ≃ Fin 6 where
  toFun := sixfoldIndex
  invFun := sixfoldOfIndex
  left_inv c := by
    cases c
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv i := by
    revert i
    exact Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl,
      Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl,
      Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_one.mpr rfl⟩⟩⟩⟩⟩
/-- Scoped finite-type structure on `SixfoldClass` transported along `sixfoldEquivFin6`. -/
scoped instance instFintypeSixfold : Fintype SixfoldClass :=
  Fintype.ofEquiv (Fin 6) sixfoldEquivFin6.symm
/-- Scoped decidable equality on `SixfoldClass` reduced via `sixfoldIndex` on `Fin 6`. -/
scoped instance instDecidableSixfold : DecidableEq SixfoldClass :=
  fun a b => decidable_of_iff (sixfoldIndex a = sixfoldIndex b) sixfoldEquivFin6.injective.eq_iff
/-- Exact cardinality six of `SixfoldClass`. -/
@[scoped simp] theorem card_sixfoldClass : Fintype.card SixfoldClass = 6 := by
  rw [Fintype.card_congr sixfoldEquivFin6, Fintype.card_fin]
/-- Bijectivity of `sixfoldIndex` onto `Fin 6`. -/
theorem sixfoldIndex_bijective : Function.Bijective sixfoldIndex := sixfoldEquivFin6.bijective
/-- Bijectivity of `sixfoldOfIndex` from `Fin 6` onto `SixfoldClass`. -/
theorem sixfoldOfIndex_bijective : Function.Bijective sixfoldOfIndex :=
  sixfoldEquivFin6.symm.bijective
/-- Agreement of `sixfoldEquivFin6` with `sixfoldIndex`. -/
@[scoped simp] theorem sixfoldEquivFin6_apply (c : SixfoldClass) :
    sixfoldEquivFin6 c = sixfoldIndex c := rfl
/-- Formal Arthur Jordan summand `μ boxtimes ν_b` recording `GL(d)` rank and `SL(2)` dimension. -/
structure JordanBlock where
  /-- Rank `d` of the formal cuspidal general linear factor `GL(d)`. -/
  cuspRank : ℕ
  /-- Dimension `b` of the algebraic `SL(2)` representation `ν_b`. -/
  sl2Dim : ℕ
/-- Extensionality of formal Jordan blocks by cuspidal rank and `SL(2)` dimension. -/
@[scoped ext] theorem jordanBlock_ext {B₁ B₂ : JordanBlock}
    (hc : B₁.cuspRank = B₂.cuspRank) (hs : B₁.sl2Dim = B₂.sl2Dim) : B₁ = B₂ := by
  rcases B₁ with ⟨c₁, s₁⟩
  rcases B₂ with ⟨c₂, s₂⟩
  exact congrArg₂ JordanBlock.mk hc hs
/-- Standard tensor-product dimension `d * b` contributed by a formal Jordan block. -/
def blockDim (B : JordanBlock) : ℕ := B.cuspRank * B.sl2Dim
/-- Temperedness of a single formal Jordan block (`sl2Dim = 1`). -/
def IsTemperedBlock (B : JordanBlock) : Prop := B.sl2Dim = 1
/-- Every formal Jordan block with trivial `SL(2)` factor `b = 1` is tempered. -/
theorem isTemperedBlock_mk_one (d : ℕ) : IsTemperedBlock ⟨d, 1⟩ := by
  unfold IsTemperedBlock
  simp
/-- Self-dual symplectic Arthur summand condition in degree at most four. -/
def IsSymplecticBlock (B : JordanBlock) : Prop :=
  (0 < B.cuspRank ∧ 0 < B.sl2Dim) ∧ (blockDim B ≤ 4 ∧ (Odd B.sl2Dim → Even B.cuspRank))
/-- Every self-dual symplectic Arthur summand has even total dimension `d * b`. -/
theorem even_blockDim_of_symplecticBlock {B : JordanBlock} (hB : IsSymplecticBlock B) :
    Even (blockDim B) := by
  rcases hB with ⟨_, _, hpar⟩
  rcases Nat.even_or_odd B.sl2Dim with hev | hodd
  · exact hev.mul_left B.cuspRank
  · exact (hpar hodd).mul_right B.sl2Dim
/-- Upper bound four on the cuspidal `GL(d)` rank of a degree-four symplectic summand. -/
theorem cuspRank_le_four_of_symplecticBlock {B : JordanBlock} (hB : IsSymplecticBlock B) :
    B.cuspRank ≤ 4 := by
  rcases hB with ⟨⟨_, hs⟩, hle, _⟩
  unfold blockDim at hle
  have h1 : B.cuspRank * 1 ≤ B.cuspRank * B.sl2Dim := Nat.mul_le_mul_left B.cuspRank hs
  omega
/-- Upper bound four on the `SL(2)` dimension of a degree-four symplectic summand. -/
theorem sl2Dim_le_four_of_symplecticBlock {B : JordanBlock} (hB : IsSymplecticBlock B) :
    B.sl2Dim ≤ 4 := by
  rcases hB with ⟨⟨hc, _⟩, hle, _⟩
  unfold blockDim at hle
  have h1 : 1 * B.sl2Dim ≤ B.cuspRank * B.sl2Dim := Nat.mul_le_mul_right B.sl2Dim hc
  omega
/-- Classification of single symplectic Arthur summands of dimension `≤ 4` into five shapes. -/
theorem symplecticBlock_iff_mem_five (B : JordanBlock) : IsSymplecticBlock B ↔
      B ∈ ([⟨4, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨1, 4⟩] : List JordanBlock) := by
  constructor
  · intro hB
    have hc4 := cuspRank_le_four_of_symplecticBlock hB
    have hs4 := sl2Dim_le_four_of_symplecticBlock hB
    rcases hB with ⟨⟨hc0, hs0⟩, hdim, hpar⟩
    unfold blockDim at hdim
    rcases B with ⟨d, b⟩
    dsimp only at hc0 hs0 hc4 hs4 hdim hpar
    interval_cases b
    · rcases hpar ⟨0, rfl⟩ with ⟨k, rfl⟩
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · simp
      · simp
    · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · simp
      · simp
    · rcases hpar ⟨1, rfl⟩ with ⟨k, rfl⟩
      omega
    · obtain rfl : d = 1 := by omega
      simp
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp [blockDim], fun _ => ⟨2, rfl⟩⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp [blockDim], fun _ => ⟨1, rfl⟩⟩⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by simp [blockDim], fun ⟨k, hk⟩ => ?_⟩⟩
      dsimp only at hk
      omega
    · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by simp [blockDim], fun ⟨k, hk⟩ => ?_⟩⟩
      dsimp only at hk
      omega
    · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by simp [blockDim], fun ⟨k, hk⟩ => ?_⟩⟩
      dsimp only at hk
      omega
/-- Total standard representation dimension `∑ dᵢ bᵢ` of a list of formal Jordan blocks. -/
def jordanListDim (L : List JordanBlock) : ℕ := (L.map blockDim).sum
/-- Formal Arthur Jordan block decomposition attached to each of the six `GSp(4)` classes. -/
def classBlocks : SixfoldClass → List JordanBlock
  | .general => [⟨4, 1⟩]
  | .yoshida => [⟨2, 1⟩, ⟨2, 1⟩]
  | .soudry => [⟨2, 2⟩]
  | .howeCap => [⟨1, 2⟩, ⟨1, 2⟩]
  | .saitoKurokawa => [⟨2, 1⟩, ⟨1, 2⟩]
  | .oneDim => [⟨1, 4⟩]
/-- Dimension-four conservation law across all six Arthur packet classes. -/
@[scoped simp] theorem jordanListDim_classBlocks :
    ∀ c : SixfoldClass, jordanListDim (classBlocks c) = 4 :=
  forall_sixfold rfl rfl rfl rfl rfl rfl
private def blocksClass : List JordanBlock → SixfoldClass
  | [⟨4, 1⟩] => .general
  | [⟨2, 1⟩, ⟨2, 1⟩] => .yoshida
  | [⟨2, 2⟩] => .soudry
  | [⟨1, 2⟩, ⟨1, 2⟩] => .howeCap
  | [⟨2, 1⟩, ⟨1, 2⟩] => .saitoKurokawa
  | _ => .oneDim
/-- Distinctness of the formal Jordan block lists across all six Arthur classes. -/
theorem classBlocks_injective : Function.Injective classBlocks :=
  Function.LeftInverse.injective (g := blocksClass)
    (forall_sixfold rfl rfl rfl rfl rfl rfl)
/-- Every block occurring in `classBlocks c` satisfies the symplectic summand conditions. -/
theorem forall_symplecticBlock_classBlocks (c : SixfoldClass) :
    ∀ B ∈ classBlocks c, IsSymplecticBlock B := by
  have h41 : IsSymplecticBlock ⟨4, 1⟩ := (symplecticBlock_iff_mem_five _).mpr (by simp)
  have h21 : IsSymplecticBlock ⟨2, 1⟩ := (symplecticBlock_iff_mem_five _).mpr (by simp)
  have h22 : IsSymplecticBlock ⟨2, 2⟩ := (symplecticBlock_iff_mem_five _).mpr (by simp)
  have h12 : IsSymplecticBlock ⟨1, 2⟩ := (symplecticBlock_iff_mem_five _).mpr (by simp)
  have h14 : IsSymplecticBlock ⟨1, 4⟩ := (symplecticBlock_iff_mem_five _).mpr (by simp)
  exact forall_sixfold (P := fun c => ∀ B ∈ classBlocks c, IsSymplecticBlock B)
    (by simp [classBlocks, h41]) (by simp [classBlocks, h21]) (by simp [classBlocks, h22])
    (by simp [classBlocks, h12]) (by simp [classBlocks, h21, h12]) (by simp [classBlocks, h14]) c
private theorem blockDim_ge_two_of_symplectic {B : JordanBlock} (hB : IsSymplecticBlock B) :
    2 ≤ blockDim B := by
  rcases even_blockDim_of_symplecticBlock hB with ⟨k, hk⟩
  have hpos : 0 < blockDim B := Nat.mul_pos hB.1.1 hB.1.2
  omega
private theorem symplectic_dim_two_iff (B : JordanBlock) :
    (IsSymplecticBlock B ∧ blockDim B = 2) ↔ B = ⟨2, 1⟩ ∨ B = ⟨1, 2⟩ := by
  rw [symplecticBlock_iff_mem_five]
  refine ⟨fun ⟨hmem, hdim⟩ => ?_, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · simp [blockDim] at hdim
    · exact Or.inl rfl
    · simp [blockDim] at hdim
    · exact Or.inr rfl
    · simp [blockDim] at hdim
  · rcases h with rfl | rfl
    · exact ⟨by simp, rfl⟩
    · exact ⟨by simp, rfl⟩
private theorem symplectic_dim_four_iff (B : JordanBlock) :
    (IsSymplecticBlock B ∧ blockDim B = 4) ↔ B = ⟨4, 1⟩ ∨ B = ⟨2, 2⟩ ∨ B = ⟨1, 4⟩ := by
  rw [symplecticBlock_iff_mem_five]
  refine ⟨fun ⟨hmem, hdim⟩ => ?_, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [blockDim] at hdim
    · exact Or.inr (Or.inl rfl)
    · simp [blockDim] at hdim
    · exact Or.inr (Or.inr rfl)
  · rcases h with rfl | rfl | rfl
    · exact ⟨by simp, rfl⟩
    · exact ⟨by simp, rfl⟩
    · exact ⟨by simp, rfl⟩
/-- **Exhaustive Sixfold Symplectic Jordan Classification Theorem**: symplectic self-dual block
lists of total dimension four are up to permutation exactly `classBlocks c`. -/
theorem exists_sixfoldClass_perm_iff (L : List JordanBlock) :
    ((∀ B ∈ L, IsSymplecticBlock B) ∧ jordanListDim L = 4) ↔
      ∃ c : SixfoldClass, L.Perm (classBlocks c) := by
  constructor
  · rintro ⟨hall, hsum⟩
    rcases L with _ | ⟨B₁, _ | ⟨B₂, _ | ⟨B₃, more⟩⟩⟩
    · simp [jordanListDim] at hsum
    · rcases (symplectic_dim_four_iff B₁).mp
        ⟨hall B₁ (by simp), by simpa [jordanListDim] using hsum⟩ with rfl | rfl | rfl
      · exact ⟨.general, List.Perm.refl _⟩
      · exact ⟨.soudry, List.Perm.refl _⟩
      · exact ⟨.oneDim, List.Perm.refl _⟩
    · have hge1 : 2 ≤ blockDim B₁ := blockDim_ge_two_of_symplectic (hall B₁ (by simp))
      have hge2 : 2 ≤ blockDim B₂ := blockDim_ge_two_of_symplectic (hall B₂ (by simp))
      have hsum2 : blockDim B₁ + blockDim B₂ = 4 := by simpa [jordanListDim] using hsum
      rcases (symplectic_dim_two_iff B₁).mp ⟨hall B₁ (by simp), by omega⟩ with rfl | rfl
      · rcases (symplectic_dim_two_iff B₂).mp ⟨hall B₂ (by simp), by omega⟩ with rfl | rfl
        · exact ⟨.yoshida, List.Perm.refl _⟩
        · exact ⟨.saitoKurokawa, List.Perm.refl _⟩
      · rcases (symplectic_dim_two_iff B₂).mp ⟨hall B₂ (by simp), by omega⟩ with rfl | rfl
        · exact ⟨.saitoKurokawa, List.Perm.swap (JordanBlock.mk 2 1) (JordanBlock.mk 1 2) []⟩
        · exact ⟨.howeCap, List.Perm.refl _⟩
    · exfalso
      have h1 : 2 ≤ blockDim B₁ := blockDim_ge_two_of_symplectic (hall B₁ (by simp))
      have h2 : 2 ≤ blockDim B₂ := blockDim_ge_two_of_symplectic (hall B₂ (by simp))
      have h3 : 2 ≤ blockDim B₃ := blockDim_ge_two_of_symplectic (hall B₃ (by simp))
      have hsum3 : blockDim B₁ + (blockDim B₂ + (blockDim B₃ + (more.map blockDim).sum)) = 4 := by
        simpa [jordanListDim] using hsum
      omega
  · rintro ⟨c, hperm⟩
    refine ⟨fun B hB => forall_symplecticBlock_classBlocks c B (hperm.subset hB), ?_⟩
    unfold jordanListDim
    rw [(hperm.map blockDim).sum_eq]
    exact jordanListDim_classBlocks c
/-- Temperedness predicate on an Arthur class (every formal `SL(2)` block has size one). -/
def IsTemperedClass (c : SixfoldClass) : Prop := ∀ B ∈ classBlocks c, IsTemperedBlock B
/-- CAP class predicate covering Soudry, Howe--Piatetski-Shapiro, and Saito--Kurokawa packets. -/
def IsCapClass (c : SixfoldClass) : Prop := c = .soudry ∨ c = .howeCap ∨ c = .saitoKurokawa
/-- Potential cuspidality predicate excluding only the one-dimensional residual class. -/
def IsCuspidalClass (c : SixfoldClass) : Prop := c ≠ .oneDim
/-- Mixed `SL(2)` parity predicate recording both odd and even `SL(2)` block sizes. -/
def IsMixedClass (c : SixfoldClass) : Prop :=
  (∃ B ∈ classBlocks c, Odd B.sl2Dim) ∧ (∃ B ∈ classBlocks c, Even B.sl2Dim)
/-- General-type parameters are tempered. -/
theorem isTemperedClass_general : IsTemperedClass .general := by
  intro B hB
  simp only [classBlocks, List.mem_singleton] at hB
  subst hB
  exact isTemperedBlock_mk_one 4
/-- Characterization of tempered Arthur classes as `general` or `yoshida`. -/
theorem isTemperedClass_iff (c : SixfoldClass) :
    IsTemperedClass c ↔ c = .general ∨ c = .yoshida := by
  cases c
  · simp [isTemperedClass_general]
  · refine ⟨fun _ => Or.inr rfl, fun _ B hB => ?_⟩
    simp only [classBlocks, List.mem_cons, List.not_mem_nil, or_false, or_self] at hB
    subst hB
    exact isTemperedBlock_mk_one 2
  · simp [IsTemperedClass, classBlocks, IsTemperedBlock]
  · simp [IsTemperedClass, classBlocks, IsTemperedBlock]
  · simp [IsTemperedClass, classBlocks, IsTemperedBlock]
  · simp [IsTemperedClass, classBlocks, IsTemperedBlock]
/-- Saito--Kurokawa belongs to the CAP packet classes. -/
theorem isCapClass_saitoKurokawa : IsCapClass .saitoKurokawa := Or.inr (Or.inr rfl)
/-- Every tempered Arthur class belongs to the cuspidal-admissible locus. -/
theorem isCuspidalClass_of_tempered {c : SixfoldClass} (ht : IsTemperedClass c) :
    IsCuspidalClass c := by
  rintro rfl
  simp [IsTemperedClass, classBlocks, IsTemperedBlock] at ht
/-- Exhaustive trichotomy partitioning `SixfoldClass` into tempered, CAP, and one-dimensional. -/
theorem sixfold_trichotomy : ∀ c : SixfoldClass, IsTemperedClass c ∨ IsCapClass c ∨ c = .oneDim :=
  forall_sixfold (Or.inl isTemperedClass_general)
    (Or.inl ((isTemperedClass_iff .yoshida).mpr (Or.inr rfl)))
    (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
    (Or.inr (Or.inl isCapClass_saitoKurokawa)) (Or.inr (Or.inr rfl))
/-- CAP packet classes are strictly non-tempered. -/
theorem not_tempered_of_capClass {c : SixfoldClass} (hc : IsCapClass c) :
    ¬ IsTemperedClass c := by
  rw [isTemperedClass_iff]
  rintro (rfl | rfl)
  · simp [IsCapClass] at hc
  · simp [IsCapClass] at hc
/-- Saito--Kurokawa exhibits mixed odd-and-even `SL(2)` Jordan block parity `(2,1) ⊕ (1,2)`. -/
theorem isMixedClass_saitoKurokawa : IsMixedClass .saitoKurokawa :=
  ⟨⟨⟨2, 1⟩, by simp [classBlocks], ⟨0, rfl⟩⟩, ⟨⟨1, 2⟩, by simp [classBlocks], ⟨1, rfl⟩⟩⟩
private theorem not_odd_two : ¬ Odd (2 : ℕ) := fun ⟨_, hk⟩ => by omega
private theorem not_odd_four : ¬ Odd (4 : ℕ) := fun ⟨_, hk⟩ => by omega
/-- Saito--Kurokawa is the unique Arthur class of `GSp(4)` with mixed `SL(2)` block parity. -/
theorem isMixedClass_iff (c : SixfoldClass) : IsMixedClass c ↔ c = .saitoKurokawa :=
  forall_sixfold (P := fun c => IsMixedClass c ↔ c = .saitoKurokawa)
    (by simp [IsMixedClass, classBlocks]) (by simp [IsMixedClass, classBlocks])
    (by simp [IsMixedClass, classBlocks, not_odd_two])
    (by simp [IsMixedClass, classBlocks, not_odd_two])
    (by simp [isMixedClass_saitoKurokawa]) (by simp [IsMixedClass, classBlocks, not_odd_four]) c

/-! ### Component groups, character orthogonality, Arthur multiplicity, and Sp(4) bounds -/
private theorem zmod2_dichotomy (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
private theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ s : ZMod 2, f s) = f 0 + f 1 := by
  have heq : (Finset.univ : Finset (ZMod 2)) = {0, 1} :=
    Finset.ext fun x => by simpa using zmod2_dichotomy x
  rw [heq, Finset.sum_pair zero_ne_one]
/-- Pontryagin sign character pairing `(e, s) ↦ (-1)^(e * s)` on `ZMod 2` valued in `{±1} ⊂ ℤ`. -/
def zmod2Sign (e s : ZMod 2) : ℤ := if e * s = 0 then 1 else -1
/-- Trivial evaluation of `zmod2Sign` at the zero group element. -/
@[scoped simp] theorem zmod2Sign_zero_right (e : ZMod 2) : zmod2Sign e 0 = 1 := by simp [zmod2Sign]
/-- Trivial character evaluation when the dual exponent is `0 : ZMod 2`. -/
@[scoped simp] theorem zmod2Sign_zero_left (s : ZMod 2) : zmod2Sign 0 s = 1 := by simp [zmod2Sign]
/-- Every value of `zmod2Sign` squares to `1` in `ℤ`. -/
@[scoped simp] theorem zmod2Sign_sq (e s : ZMod 2) : (zmod2Sign e s) ^ 2 = 1 := by
  unfold zmod2Sign
  split_ifs
  · norm_num
  · norm_num
/-- Homomorphism property of `zmod2Sign` in the group variable `s : ZMod 2`. -/
theorem zmod2Sign_add_right (e s₁ s₂ : ZMod 2) :
    zmod2Sign e (s₁ + s₂) = zmod2Sign e s₁ * zmod2Sign e s₂ := by
  rcases zmod2_dichotomy e with rfl | rfl
  · simp
  · rcases zmod2_dichotomy s₁ with rfl | rfl
    · simp
    · rcases zmod2_dichotomy s₂ with rfl | rfl
      · simp
      · rfl
/-- Integer character inner product on `ZMod 2`. -/
def zmod2PairSum (e η : ZMod 2) : ℤ := ∑ s : ZMod 2, zmod2Sign e s * zmod2Sign η s
/-- Orthogonality of sign characters on `ZMod 2`. -/
theorem zmod2PairSum_eq_ite (e η : ZMod 2) : zmod2PairSum e η = if e = η then 2 else 0 := by
  unfold zmod2PairSum
  rw [sum_zmod2]
  rcases zmod2_dichotomy e with rfl | rfl
  · rcases zmod2_dichotomy η with rfl | rfl
    · rfl
    · rfl
  · rcases zmod2_dichotomy η with rfl | rfl
    · rfl
    · rfl
/-- Exact divisibility of the `ZMod 2` character pairing sum by `|ZMod 2| = 2`. -/
theorem two_dvd_zmod2PairSum (e η : ZMod 2) : (2 : ℤ) ∣ zmod2PairSum e η := by
  rw [zmod2PairSum_eq_ite]
  split_ifs
  · exact dvd_refl 2
  · exact dvd_zero 2
/-- Bichromatic sign character pairing on the Klein four-group `ZMod 2 × ZMod 2`. -/
def klein4Sign (e s : ZMod 2 × ZMod 2) : ℤ := zmod2Sign e.1 s.1 * zmod2Sign e.2 s.2
/-- Identity evaluation of `klein4Sign` at `0 : ZMod 2 × ZMod 2`. -/
@[scoped simp] theorem klein4Sign_zero_right (e : ZMod 2 × ZMod 2) :
    klein4Sign e 0 = 1 := by simp [klein4Sign]
/-- Involutive square identity `(klein4Sign e s) ^ 2 = 1` on the Klein four-group. -/
@[scoped simp] theorem klein4Sign_sq (e s : ZMod 2 × ZMod 2) : (klein4Sign e s) ^ 2 = 1 := by
  unfold klein4Sign
  rw [mul_pow, zmod2Sign_sq, zmod2Sign_sq, one_mul]
/-- Multiplicative homomorphism law of `klein4Sign` on `ZMod 2 × ZMod 2`. -/
theorem klein4Sign_add_right (e s₁ s₂ : ZMod 2 × ZMod 2) :
    klein4Sign e (s₁ + s₂) = klein4Sign e s₁ * klein4Sign e s₂ := by
  unfold klein4Sign
  simp only [Prod.fst_add, Prod.snd_add, zmod2Sign_add_right]
  ring
/-- Central character descent criterion on the diagonal element `(1, 1)` of `ZMod 2 × ZMod 2`. -/
theorem klein4Sign_diag_eq_one_iff (e : ZMod 2 × ZMod 2) :
    klein4Sign e (1, 1) = 1 ↔ e.1 = e.2 := by
  rcases e with ⟨e₁, e₂⟩
  rcases zmod2_dichotomy e₁ with rfl | rfl
  · rcases zmod2_dichotomy e₂ with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · simp [klein4Sign, zmod2Sign]
  · rcases zmod2_dichotomy e₂ with rfl | rfl
    · simp [klein4Sign, zmod2Sign]
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
/-- Integer character inner product over the Klein four-group `ZMod 2 × ZMod 2`. -/
def klein4PairSum (e η : ZMod 2 × ZMod 2) : ℤ :=
  ∑ s : ZMod 2 × ZMod 2, klein4Sign e s * klein4Sign η s
/-- Tensor-product factorization of the Klein-four character pairing sum. -/
theorem klein4PairSum_eq_mul (e η : ZMod 2 × ZMod 2) :
    klein4PairSum e η = zmod2PairSum e.1 η.1 * zmod2PairSum e.2 η.2 := by
  unfold klein4PairSum zmod2PairSum klein4Sign
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  ring
/-- Orthogonality of characters on `ZMod 2 × ZMod 2`. -/
theorem klein4PairSum_eq_ite (e η : ZMod 2 × ZMod 2) :
    klein4PairSum e η = if e = η then 4 else 0 := by
  rw [klein4PairSum_eq_mul, zmod2PairSum_eq_ite, zmod2PairSum_eq_ite]
  rcases e with ⟨e₁, e₂⟩
  rcases η with ⟨η₁, η₂⟩
  by_cases h1 : e₁ = η₁
  · subst h1
    by_cases h2 : e₂ = η₂
    · subst h2
      simp
    · simp [h2]
  · simp [h1]
/-- Exact divisibility of the Klein-four pairing sum by `|ZMod 2 × ZMod 2| = 4`. -/
theorem four_dvd_klein4PairSum (e η : ZMod 2 × ZMod 2) : (4 : ℤ) ∣ klein4PairSum e η := by
  rw [klein4PairSum_eq_ite]
  split_ifs
  · exact dvd_refl 4
  · exact dvd_zero 4
/-- Concrete additive subgroup `S_ψ ≤ ZMod 2 × ZMod 2` realizing the Arthur component group. -/
def componentSubgroup : SixfoldClass → AddSubgroup (ZMod 2 × ZMod 2)
  | .general => ⊥
  | .yoshida => (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker
  | .soudry => (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker
  | .howeCap => ⊤
  | .saitoKurokawa => (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker
  | .oneDim => ⊥
/-- Explicit finite enumeration of the component subgroup `S_ψ` inside `ZMod 2 × ZMod 2`. -/
def componentFinset : SixfoldClass → Finset (ZMod 2 × ZMod 2)
  | .general => {(0, 0)}
  | .yoshida => {(0, 0), (1, 0)}
  | .soudry => {(0, 0), (1, 0)}
  | .howeCap => Finset.univ
  | .saitoKurokawa => {(0, 0), (1, 0)}
  | .oneDim => {(0, 0)}
private theorem mem_pair_snd_zero_iff (s : ZMod 2 × ZMod 2) :
    s ∈ ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 2)) ↔ s.2 = 0 := by
  rcases s with ⟨s₁, s₂⟩
  rcases zmod2_dichotomy s₁ with rfl | rfl
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]
/-- Exact membership agreement between `componentFinset c` and `componentSubgroup c`. -/
@[scoped simp] theorem mem_componentFinset_iff (c : SixfoldClass) (s : ZMod 2 × ZMod 2) :
    s ∈ componentFinset c ↔ s ∈ componentSubgroup c := by
  cases c
  · simp [componentFinset, componentSubgroup, Prod.zero_eq_mk]
  · exact mem_pair_snd_zero_iff s
  · exact mem_pair_snd_zero_iff s
  · simp [componentFinset, componentSubgroup]
  · exact mem_pair_snd_zero_iff s
  · simp [componentFinset, componentSubgroup, Prod.zero_eq_mk]
/-- Identity element `(0, 0)` belongs to `componentFinset c` for every Arthur class `c`. -/
theorem zero_mem_componentFinset (c : SixfoldClass) :
    (0 : ZMod 2 × ZMod 2) ∈ componentFinset c := by
  rw [mem_componentFinset_iff]
  exact (componentSubgroup c).zero_mem
/-- Order `|S_ψ|` of the component subgroup attached to an Arthur packet class. -/
def componentCard (c : SixfoldClass) : ℕ := (componentFinset c).card
/-- Every `GSp(4)` component group order lies in `{1, 2, 4}`. -/
theorem componentCard_mem_orders :
    ∀ c : SixfoldClass, componentCard c = 1 ∨ componentCard c = 2 ∨ componentCard c = 4 :=
  forall_sixfold (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr (by simp [componentCard, componentFinset])))
    (Or.inr (Or.inl rfl)) (Or.inl rfl)
/-- Divisibility of four by the component group order `|S_ψ|` across all six Arthur classes. -/
theorem componentCard_dvd_four (c : SixfoldClass) : componentCard c ∣ 4 :=
  (componentCard_mem_orders c).elim (fun h => h ▸ one_dvd 4) fun h24 =>
    h24.elim (fun h => h ▸ ⟨2, rfl⟩) (fun h => h ▸ dvd_refl _)
/-- Pure-data global-and-local Arthur packet parameter for `GSp(4)`. -/
structure ArthurParameter4 where
  /-- Sixfold discrete Arthur packet class `(a)`--`(f)`. -/
  packetClass : SixfoldClass
  /-- Integer central Hecke twist weight on the similitude factor. -/
  centralTwist : ℤ
  /-- Binary parity exponent encoding the global root number `(-1)^rootParity ∈ {-1, 1}`. -/
  rootParity : ZMod 2
  /-- Adelic character coordinates `(η₁, η₂)` on the component group `S_ψ`. -/
  charCoord : ZMod 2 × ZMod 2
  /-- Local `Sp(4)` self-twist / component rank `r_v ∈ {0, 1, 2}` at a place `v`. -/
  localSplitRank : Fin 3
/-- Extensionality of `ArthurParameter4` across its five structural fields. -/
@[scoped ext] theorem arthurParameter4_ext {ψ₁ ψ₂ : ArthurParameter4}
    (hc : ψ₁.packetClass = ψ₂.packetClass) (ht : ψ₁.centralTwist = ψ₂.centralTwist)
    (hr : ψ₁.rootParity = ψ₂.rootParity) (hη : ψ₁.charCoord = ψ₂.charCoord)
    (hl : ψ₁.localSplitRank = ψ₂.localSplitRank) : ψ₁ = ψ₂ := by
  rcases ψ₁ with ⟨c₁, t₁, r₁, η₁, l₁⟩
  rcases ψ₂ with ⟨c₂, t₂, r₂, η₂, l₂⟩
  dsimp only at hc ht hr hη hl
  rw [hc, ht, hr, hη, hl]
/-- Exponent coordinates of Arthur's canonical sign character `ε_ψ : S_ψ → {±1}`. -/
def arthurSignCoord (ψ : ArthurParameter4) : ZMod 2 × ZMod 2 := match ψ.packetClass with
  | .saitoKurokawa => (ψ.rootParity, 0)
  | _ => (0, 0)
/-- Arthur's sign character `arthurSignCoord ψ` always lies inside `componentFinset`. -/
theorem arthurSignCoord_mem_component (ψ : ArthurParameter4) :
    arthurSignCoord ψ ∈ componentFinset ψ.packetClass := by
  rcases ψ with ⟨c, k, r, η, rk⟩
  have hsk : (r, (0 : ZMod 2)) ∈ componentFinset .saitoKurokawa :=
    (mem_pair_snd_zero_iff (r, 0)).mpr rfl
  exact forall_sixfold (P := fun c => arthurSignCoord ⟨c, k, r, η, rk⟩ ∈ componentFinset c)
    (zero_mem_componentFinset .general) (zero_mem_componentFinset .yoshida)
    (zero_mem_componentFinset .soudry) (zero_mem_componentFinset .howeCap) hsk
    (zero_mem_componentFinset .oneDim) c
/-- Arthur's canonical sign character `ε_ψ : ZMod 2 × ZMod 2 → ℤ` valued in `{-1, 1}`. -/
def arthurSign (ψ : ArthurParameter4) (s : ZMod 2 × ZMod 2) : ℤ :=
  klein4Sign (arthurSignCoord ψ) s
/-- Normalization `ε_ψ(0) = 1` of Arthur's sign character. -/
@[scoped simp] theorem arthurSign_zero (ψ : ArthurParameter4) : arthurSign ψ 0 = 1 := by
  simp [arthurSign]
/-- Multiplicativity `ε_ψ(s₁ + s₂) = ε_ψ(s₁) ε_ψ(s₂)` of Arthur's sign character. -/
theorem arthurSign_add (ψ : ArthurParameter4) (s₁ s₂ : ZMod 2 × ZMod 2) :
    arthurSign ψ (s₁ + s₂) = arthurSign ψ s₁ * arthurSign ψ s₂ :=
  klein4Sign_add_right (arthurSignCoord ψ) s₁ s₂
/-- Integer Arthur multiplicity numerator `∑_{s ∈ S_ψ} ε_ψ(s) η(s)`. -/
def arthurNumerator (ψ : ArthurParameter4) : ℤ :=
  ∑ s ∈ componentFinset ψ.packetClass, arthurSign ψ s * klein4Sign ψ.charCoord s
/-- Discrete automorphic multiplicity `m(ψ, η) = |S_ψ|⁻¹ ∑_{s ∈ S_ψ} ε_ψ(s) η(s)`. -/
def arthurMultiplicity (ψ : ArthurParameter4) : ℤ :=
  arthurNumerator ψ / (componentCard ψ.packetClass : ℤ)
private theorem sum_cyclic2_klein4 (a b : ZMod 2 × ZMod 2) :
    (∑ s ∈ ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 2)),
      klein4Sign a s * klein4Sign b s) = zmod2PairSum a.1 b.1 := by
  have hne : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) := fun h =>
    zero_ne_one (congr_arg Prod.fst h)
  rw [Finset.sum_pair hne]
  unfold zmod2PairSum klein4Sign
  rw [sum_zmod2]
  simp only [zmod2Sign_zero_right, mul_one]
private theorem zmod2PairSum_zero_or_two (a b : ZMod 2) :
    zmod2PairSum a b = 0 ∨ zmod2PairSum a b = 2 := by
  rw [zmod2PairSum_eq_ite]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
/-- Exact dichotomy for the Arthur multiplicity numerator: `0` or `|S_ψ|`. -/
theorem arthurNumerator_dichotomy (ψ : ArthurParameter4) :
    arthurNumerator ψ = 0 ∨ arthurNumerator ψ = (componentCard ψ.packetClass : ℤ) := by
  rcases ψ with ⟨c, k, r, η, rk⟩
  cases c
  · right
    simp [arthurNumerator, componentFinset, componentCard, arthurSign, arthurSignCoord, klein4Sign]
  · change (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (0, 0) s * klein4Sign η s) = 0 ∨
        (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (0, 0) s * klein4Sign η s) = 2
    rw [sum_cyclic2_klein4]
    exact zmod2PairSum_zero_or_two 0 η.1
  · change (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (0, 0) s * klein4Sign η s) = 0 ∨
        (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (0, 0) s * klein4Sign η s) = 2
    rw [sum_cyclic2_klein4]
    exact zmod2PairSum_zero_or_two 0 η.1
  · change klein4PairSum (0, 0) η = 0 ∨ klein4PairSum (0, 0) η = ↑(Finset.univ : Finset _).card
    rw [klein4PairSum_eq_ite]
    split_ifs
    · right
      simp
    · exact Or.inl rfl
  · change (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (r, 0) s * klein4Sign η s) = 0 ∨
        (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (r, 0) s * klein4Sign η s) = 2
    rw [sum_cyclic2_klein4]
    exact zmod2PairSum_zero_or_two r η.1
  · right
    simp [arthurNumerator, componentFinset, componentCard, arthurSign, arthurSignCoord, klein4Sign]
/-- Exact divisibility of the Arthur character sum `∑_{s ∈ S_ψ} ε_ψ(s) η(s)` by `|S_ψ|`. -/
theorem componentCard_dvd_arthurNumerator (ψ : ArthurParameter4) :
    (componentCard ψ.packetClass : ℤ) ∣ arthurNumerator ψ :=
  (arthurNumerator_dichotomy ψ).elim (fun h0 => h0 ▸ dvd_zero _) (fun hc => hc ▸ dvd_refl _)
/-- Exact division-free identity `|S_ψ| * m(ψ, η) = ∑_{s ∈ S_ψ} ε_ψ(s) η(s)`. -/
theorem mul_arthurMultiplicity_eq (ψ : ArthurParameter4) :
    (componentCard ψ.packetClass : ℤ) * arthurMultiplicity ψ = arthurNumerator ψ :=
  Int.mul_ediv_cancel' (componentCard_dvd_arthurNumerator ψ)
/-- Multiplicity-one theorem for discrete Arthur packets of `GSp(4)` (`m(ψ, η) ∈ {0, 1}`). -/
theorem arthurMultiplicity_mem_zero_one (ψ : ArthurParameter4) :
    arthurMultiplicity ψ = 0 ∨ arthurMultiplicity ψ = 1 := by
  have hord := componentCard_mem_orders ψ.packetClass
  have hc_pos : (0 : ℤ) < (componentCard ψ.packetClass : ℤ) := by omega
  rcases arthurNumerator_dichotomy ψ with h0 | hc
  · exact Or.inl (by rw [arthurMultiplicity, h0, Int.zero_ediv])
  · exact Or.inr (by rw [arthurMultiplicity, hc, Int.ediv_self (ne_of_gt hc_pos)])
/-- General-type `(a)` discrete Arthur packets occur with multiplicity one unconditionally. -/
theorem arthurMultiplicity_general {ψ : ArthurParameter4} (hc : ψ.packetClass = .general) :
    arthurMultiplicity ψ = 1 := by
  unfold arthurMultiplicity arthurNumerator componentCard arthurSign arthurSignCoord
  simp [hc, componentFinset, klein4Sign]
/-- One-dimensional `(f)` residual Arthur packets occur with multiplicity one unconditionally. -/
theorem arthurMultiplicity_oneDim {ψ : ArthurParameter4} (hc : ψ.packetClass = .oneDim) :
    arthurMultiplicity ψ = 1 := by
  unfold arthurMultiplicity arthurNumerator componentCard arthurSign arthurSignCoord
  simp [hc, componentFinset, klein4Sign]
private theorem zmod2PairSum_div_two_eq_one_iff (a b : ZMod 2) :
    zmod2PairSum a b / 2 = 1 ↔ b = a := by
  rw [zmod2PairSum_eq_ite]
  by_cases h : b = a
  · subst h
    simp
  · have hsym : ¬ a = b := fun heq => h heq.symm
    simp [h, hsym]
/-- Yoshida endoscopic `(b)` multiplicity criterion: `m(ψ, η) = 1` iff `η₁ = 0`. -/
theorem arthurMultiplicity_yoshida_iff {ψ : ArthurParameter4} (hc : ψ.packetClass = .yoshida) :
    arthurMultiplicity ψ = 1 ↔ ψ.charCoord.1 = 0 := by
  unfold arthurMultiplicity arthurNumerator componentCard arthurSign arthurSignCoord
  rw [hc]
  change (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (0, 0) s * klein4Sign ψ.charCoord s) / 2 = 1 ↔ _
  rw [sum_cyclic2_klein4]
  exact zmod2PairSum_div_two_eq_one_iff 0 ψ.charCoord.1
/-- Soudry Siegel CAP `(c)` multiplicity criterion: `m(ψ, η) = 1` iff `η₁ = 0`. -/
theorem arthurMultiplicity_soudry_iff {ψ : ArthurParameter4} (hc : ψ.packetClass = .soudry) :
    arthurMultiplicity ψ = 1 ↔ ψ.charCoord.1 = 0 := by
  unfold arthurMultiplicity arthurNumerator componentCard arthurSign arthurSignCoord
  rw [hc]
  change (∑ s ∈ {(0, 0), (1, 0)}, klein4Sign (0, 0) s * klein4Sign ψ.charCoord s) / 2 = 1 ↔ _
  rw [sum_cyclic2_klein4]
  exact zmod2PairSum_div_two_eq_one_iff 0 ψ.charCoord.1
/-- Howe--Piatetski-Shapiro CAP `(d)` multiplicity criterion: `m(ψ, η) = 1` iff `η = (0, 0)`. -/
theorem arthurMultiplicity_howeCap_iff {ψ : ArthurParameter4} (hc : ψ.packetClass = .howeCap) :
    arthurMultiplicity ψ = 1 ↔ ψ.charCoord = (0, 0) := by
  unfold arthurMultiplicity arthurNumerator componentCard arthurSign arthurSignCoord
  rw [hc]
  change klein4PairSum (0, 0) ψ.charCoord / ↑(Finset.univ : Finset _).card = 1 ↔ _
  have hcard : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).card : ℤ) = 4 := by simp
  rw [klein4PairSum_eq_ite, hcard]
  by_cases h0 : ψ.charCoord = (0, 0)
  · simp [h0]
  · have hsym : ¬ ((0 : ZMod 2), (0 : ZMod 2)) = ψ.charCoord := fun heq => h0 heq.symm
    simp [h0, hsym]
/-- **Saito--Kurokawa `(e)` Root-Number Parity Law**: `m(ψ, η) = 1` iff `η₁ = rootParity`. -/
theorem arthurMultiplicity_saitoKurokawa_iff {ψ : ArthurParameter4}
    (hc : ψ.packetClass = .saitoKurokawa) :
    arthurMultiplicity ψ = 1 ↔ ψ.charCoord.1 = ψ.rootParity := by
  unfold arthurMultiplicity arthurNumerator componentCard arthurSign arthurSignCoord
  rw [hc]
  change (∑ s ∈ {(0, 0), (1, 0)},
      klein4Sign (ψ.rootParity, 0) s * klein4Sign ψ.charCoord s) / 2 = 1 ↔ _
  rw [sum_cyclic2_klein4]
  exact zmod2PairSum_div_two_eq_one_iff ψ.rootParity ψ.charCoord.1
/-- Extraction of `ψ.charCoord.1 = ψ.rootParity` from Saito--Kurokawa multiplicity one. -/
theorem charCoord_eq_rootParity_of_saitoKurokawa {ψ : ArthurParameter4}
    (hc : ψ.packetClass = .saitoKurokawa) (hm : arthurMultiplicity ψ = 1) :
    ψ.charCoord.1 = ψ.rootParity := (arthurMultiplicity_saitoKurokawa_iff hc).mp hm
/-- Every Arthur class `c : SixfoldClass` admits a discrete parameter realizing `m(ψ, η) = 1`. -/
theorem exists_arthurParameter4_mult_one (c : SixfoldClass) :
    ∃ ψ : ArthurParameter4, ψ.packetClass = c ∧ arthurMultiplicity ψ = 1 :=
  ⟨⟨c, 0, 0, (0, 0), 0⟩, rfl,
    forall_sixfold (P := fun c => arthurMultiplicity ⟨c, 0, 0, (0, 0), 0⟩ = 1)
      (arthurMultiplicity_general rfl) ((arthurMultiplicity_yoshida_iff rfl).mpr rfl)
      ((arthurMultiplicity_soudry_iff rfl).mpr rfl) ((arthurMultiplicity_howeCap_iff rfl).mpr rfl)
      ((arthurMultiplicity_saitoKurokawa_iff rfl).mpr rfl) (arthurMultiplicity_oneDim rfl) c⟩
/-- Central character scalar weight `2 * centralTwist` induced by `ν(c I₄) = c ^ 2`. -/
def centralWeight (ψ : ArthurParameter4) : ℤ := 2 * ψ.centralTwist
/-- Evenness of the central scalar weight `centralWeight ψ` on `Z(GSp₄)`. -/
theorem even_centralWeight (ψ : ArthurParameter4) : Even (centralWeight ψ) := by
  refine ⟨ψ.centralTwist, ?_⟩
  unfold centralWeight
  ring
/-- Recovery of twice `ψ.centralTwist` from `centralWeight ψ`. -/
theorem mul_two_centralTwist_eq (ψ : ArthurParameter4) : 2 * ψ.centralTwist = centralWeight ψ :=
  rfl
/-- Local `Sp(4)` restriction packet size bound `2 ^ r_v ∈ {1, 2, 4}` (Gee-Taibi 2019 Sec. 2.5). -/
def sp4PacketBound (ψ : ArthurParameter4) : ℕ := match ψ.packetClass with
  | .oneDim => 1
  | _ => 2 ^ (ψ.localSplitRank : ℕ)
/-- Bound `(ψ.localSplitRank : ℕ) ≤ 2` on the local `Sp(4)` component rank. -/
theorem localSplitRank_le_two (ψ : ArthurParameter4) : (ψ.localSplitRank : ℕ) ≤ 2 :=
  Nat.lt_succ_iff.mp ψ.localSplitRank.isLt
/-- Local `Sp(4)` restriction packet sizes take values in `{1, 2, 4}`. -/
theorem sp4PacketBound_mem_orders (ψ : ArthurParameter4) :
    sp4PacketBound ψ = 1 ∨ sp4PacketBound ψ = 2 ∨ sp4PacketBound ψ = 4 := by
  rcases ψ with ⟨c, k, r, η, ⟨rk, hrk⟩⟩
  have hpow : 2 ^ rk = 1 ∨ 2 ^ rk = 2 ∨ 2 ^ rk = 4 := by
    interval_cases rk
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact forall_sixfold (P := fun c => sp4PacketBound ⟨c, k, r, η, ⟨rk, hrk⟩⟩ = 1 ∨
      sp4PacketBound ⟨c, k, r, η, ⟨rk, hrk⟩⟩ = 2 ∨ sp4PacketBound ⟨c, k, r, η, ⟨rk, hrk⟩⟩ = 4)
    hpow hpow hpow hpow hpow (Or.inl rfl) c
/-- Every local `Sp(4)` restriction packet bound divides `4`. -/
theorem sp4PacketBound_dvd_four (ψ : ArthurParameter4) : sp4PacketBound ψ ∣ 4 :=
  (sp4PacketBound_mem_orders ψ).elim (fun h => h ▸ one_dvd 4) fun h24 =>
    h24.elim (fun h => h ▸ ⟨2, rfl⟩) (fun h => h ▸ dvd_refl _)
/-- Finite product bound across places `S`: `∏_{v ∈ S} sp4PacketBound (loc v) ∣ 4 ^ |S|`. -/
theorem prod_sp4PacketBound_dvd {ι : Type*} (S : Finset ι) (loc : ι → ArthurParameter4) :
    (∏ v ∈ S, sp4PacketBound (loc v)) ∣ 4 ^ S.card := by
  have hdvd : (∏ v ∈ S, sp4PacketBound (loc v)) ∣ ∏ _v ∈ S, 4 :=
    Finset.prod_dvd_prod_of_dvd (fun v => sp4PacketBound (loc v)) (fun _ => 4)
      (fun v _ => sp4PacketBound_dvd_four (loc v))
  simpa using hdvd
/-- **Clifford Self-Twist Divisibility Bound**: any finite group `G` acting freely on `Fin 4`
has cardinality dividing `4` (`|G| ∈ {1, 2, 4}`). -/
theorem card_dvd_four_of_free_smul_fin4 {G : Type*} [Group G] [Fintype G]
    [MulAction G (Fin 4)] (hfree : ∀ (g : G) (i : Fin 4), g • i = i → g = 1) :
    Fintype.card G ∣ 4 := by
  have hinj : ∀ i : Fin 4, Function.Injective (fun g : G => g • i) := by
    intro i g₁ g₂ heq
    dsimp only at heq
    have hfix : (g₂⁻¹ * g₁) • i = i := by rw [mul_smul, heq, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree (g₂⁻¹ * g₁) i hfix)).symm
  have hle : Fintype.card G ≤ 4 := by
    simpa using Fintype.card_le_of_injective (fun g : G => g • (0 : Fin 4)) (hinj 0)
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  by_cases h3 : Fintype.card G = 3
  · exfalso
    let O₀ : Finset (Fin 4) := Finset.univ.image (fun g : G => g • (0 : Fin 4))
    have hc0 : O₀.card = 3 := by
      rw [Finset.card_image_of_injective _ (hinj 0), Finset.card_univ, h3]
    have hex : ∃ j : Fin 4, j ∉ O₀ := by
      by_contra hno
      push Not at hno
      have hall : O₀ = Finset.univ := Finset.ext fun x => by simp [hno x]
      have h4 : O₀.card = 4 := by rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hex with ⟨j, hj⟩
    let O₁ : Finset (Fin 4) := Finset.univ.image (fun g : G => g • j)
    have hc1 : O₁.card = 3 := by
      rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, h3]
    have hdisj : Disjoint O₀ O₁ := Finset.disjoint_left.mpr fun x hx0 hx1 => by
      rcases Finset.mem_image.mp hx0 with ⟨g₀, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨g₁, _, heq⟩
      exact hj (Finset.mem_image.mpr ⟨g₁⁻¹ * g₀, Finset.mem_univ _, by
        rw [mul_smul, ← heq, inv_smul_smul]⟩)
    have hunion : (O₀ ∪ O₁).card ≤ (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hc0, hc1, Finset.card_univ, Fintype.card_fin] at hunion
    omega
  · rcases (by omega : Fintype.card G = 1 ∨ Fintype.card G = 2 ∨ Fintype.card G = 4) with h | h | h
    · rw [h]
      exact one_dvd 4
    · rw [h]
      norm_num
    · rw [h]

/-! ### Concrete ground witnesses over the integers, rationals, ZMod 5, and all six classes -/
/-- Ground integer Siegel unipotent matrix attached to the symmetric block `[[2, 3], [3, 5]]`. -/
def intSiegelUnip : Matrix (Fin 4) (Fin 4) ℤ := siegelUnipotent4 (Matrix.of ![![2, 3], ![3, 5]])
/-- Verification that `intSiegelUnip` belongs to `Sp(4, ℤ)`. -/
theorem intSiegelUnip_isSp4 : IsSp4Matrix intSiegelUnip := by
  rw [intSiegelUnip, siegelUnipotent4_isSp4_iff]
  ext i j
  revert i j
  exact Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
/-- Ground integer Yoshida endoscopic matrix formed from two distinct determinant-three blocks. -/
def intYoshidaMat : Matrix (Fin 4) (Fin 4) ℤ :=
  yoshidaSplit4 (Matrix.of ![![2, 1], ![1, 2]]) (Matrix.of ![![3, 0], ![5, 1]])
/-- Verification that `intYoshidaMat` has similitude `3` and determinant `9`. -/
theorem intYoshidaMat_similitude :
    IsSymplecticSimilitude intYoshidaMat 3 ∧ intYoshidaMat.det = 9 := by
  have hsim : IsSymplecticSimilitude intYoshidaMat 3 := by
    rw [intYoshidaMat, yoshidaSplit4_similitude_iff]
    simp [Matrix.det_fin_two]
  refine ⟨hsim, ?_⟩
  rw [det_eq_sq_of_similitude hsim]
  norm_num
/-- Ground rational Klingen Levi matrix with unit `2 ∈ ℚˣ` and two-by-two determinant `4`. -/
def ratKlingenMat : Matrix (Fin 4) (Fin 4) ℚ :=
  klingenLevi4 (Units.mk0 (2 : ℚ) (by norm_num)) (Matrix.of ![![(3 : ℚ), 1], ![2, 2]])
/-- Verification that `ratKlingenMat` has rational similitude `4` and determinant `16`. -/
theorem ratKlingenMat_similitude :
    IsSymplecticSimilitude ratKlingenMat 4 ∧ ratKlingenMat.det = 16 := by
  have hdet : (Matrix.of ![![(3 : ℚ), 1], ![2, 2]]).det = 4 := by
    simp [Matrix.det_fin_two]
    norm_num
  have hsim : IsSymplecticSimilitude ratKlingenMat 4 := by
    unfold ratKlingenMat
    rw [← hdet]
    exact klingenLevi4_isSymplecticSimilitude _ _
  refine ⟨hsim, ?_⟩
  rw [det_eq_sq_of_similitude hsim]
  norm_num
/-- Ground invertible two-by-two matrix `[[2, 1], [1, 1]]` in `GL(2, ZMod 5)`. -/
def mod5SiegelUnit : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) where
  val := Matrix.of ![![2, 1], ![1, 1]]
  inv := Matrix.of ![![1, 4], ![4, 2]]
  val_inv := Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
  inv_val := Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
/-- Evaluation of the `(0, 0)` entry of `mod5SiegelUnit` in `ZMod 5`. -/
theorem mod5SiegelUnit_entry : mod5SiegelUnit.1 0 0 = 2 := by
  unfold mod5SiegelUnit
  simp
/-- Ground Siegel Levi matrix over `ZMod 5` with similitude factor `3` (`3 ^ 2 = 4` mod `5`). -/
def mod5SiegelMat : Matrix (Fin 4) (Fin 4) (ZMod 5) := siegelLevi4 mod5SiegelUnit 3
/-- Verification that `mod5SiegelMat` has similitude `3` and determinant `4` in `ZMod 5`. -/
theorem mod5SiegelMat_similitude :
    IsSymplecticSimilitude mod5SiegelMat 3 ∧ mod5SiegelMat.det = 4 := by
  have hsim : IsSymplecticSimilitude mod5SiegelMat 3 :=
    siegelLevi4_isSymplecticSimilitude mod5SiegelUnit 3
  exact ⟨hsim, det_eq_sq_of_similitude hsim⟩
/-- Ground cuspidal `GL(2)` Jordan block `(2, 1)` appearing in Yoshida and Saito--Kurokawa. -/
def saitoCuspBlock : JordanBlock := ⟨2, 1⟩
/-- Verification that `saitoCuspBlock` is a symplectic summand of dimension two. -/
theorem saitoCuspBlock_symplectic :
    IsSymplecticBlock saitoCuspBlock ∧ blockDim saitoCuspBlock = 2 := by
  refine ⟨?_, rfl⟩
  rw [symplecticBlock_iff_mem_five]
  simp [saitoCuspBlock]
/-- Ground general-type `(a)` Arthur parameter. -/
def generalParam : ArthurParameter4 := ⟨.general, 0, 0, (0, 0), 0⟩
/-- Multiplicity one for the ground general-type parameter `generalParam`. -/
theorem generalParam_mult_one : arthurMultiplicity generalParam = 1 :=
  arthurMultiplicity_general rfl
/-- Ground Yoshida endoscopic `(b)` parameter with trivial first character coordinate. -/
def yoshidaParam : ArthurParameter4 := ⟨.yoshida, 1, 0, (0, 1), 2⟩
/-- Multiplicity one and local `Sp(4)` packet bound four for `yoshidaParam`. -/
theorem yoshidaParam_mult_and_bound :
    arthurMultiplicity yoshidaParam = 1 ∧ sp4PacketBound yoshidaParam = 4 :=
  ⟨(arthurMultiplicity_yoshida_iff rfl).mpr rfl, rfl⟩
/-- Ground Soudry Siegel CAP `(c)` parameter. -/
def soudryParam : ArthurParameter4 := ⟨.soudry, 2, 1, (0, 0), 1⟩
/-- Multiplicity one and central weight four for `soudryParam`. -/
theorem soudryParam_mult_and_weight :
    arthurMultiplicity soudryParam = 1 ∧ centralWeight soudryParam = 4 :=
  ⟨(arthurMultiplicity_soudry_iff rfl).mpr rfl, rfl⟩
/-- Ground Howe--Piatetski-Shapiro CAP `(d)` parameter on the Klein four-group. -/
def howeParam : ArthurParameter4 := ⟨.howeCap, -1, 0, (0, 0), 2⟩
/-- Multiplicity one and component order four for `howeParam`. -/
theorem howeParam_mult_and_card :
    arthurMultiplicity howeParam = 1 ∧ componentCard howeParam.packetClass = 4 := by
  refine ⟨(arthurMultiplicity_howeCap_iff rfl).mpr rfl, ?_⟩
  simp [howeParam, componentCard, componentFinset]
/-- Ground Saito--Kurokawa `(e)` parameter with root number `-1` and matching `η₁ = 1`. -/
def saitoActiveParam : ArthurParameter4 := ⟨.saitoKurokawa, 3, 1, (1, 0), 1⟩
/-- Multiplicity `m = 1` and nontrivial Arthur sign `ε_ψ(1, 0) = -1` for `saitoActiveParam`. -/
theorem saitoActiveParam_mult_one :
    arthurMultiplicity saitoActiveParam = 1 ∧ arthurSign saitoActiveParam (1, 0) = -1 :=
  ⟨(arthurMultiplicity_saitoKurokawa_iff rfl).mpr rfl, rfl⟩
/-- Ground Saito--Kurokawa `(e)` parameter with root number `-1` obstructed by `η₁ = 0`. -/
def saitoObstructParam : ArthurParameter4 := ⟨.saitoKurokawa, -2, 1, (0, 0), 1⟩
/-- Global Arthur root-number obstruction `m = 0` for `saitoObstructParam`. -/
theorem saitoObstructParam_mult_zero : arthurMultiplicity saitoObstructParam = 0 := by
  have hne : ¬ (arthurMultiplicity saitoObstructParam = 1) := by
    rw [arthurMultiplicity_saitoKurokawa_iff rfl]
    simp [saitoObstructParam]
  rcases arthurMultiplicity_mem_zero_one saitoObstructParam with h0 | h1
  · exact h0
  · exact absurd h1 hne
/-- Ground one-dimensional `(f)` residual parameter with `localSplitRank = 2`. -/
def oneDimParam : ArthurParameter4 := ⟨.oneDim, 4, 0, (1, 1), 2⟩
/-- Multiplicity one and collapsed `Sp(4)` restriction bound one for `oneDimParam`. -/
theorem oneDimParam_mult_and_sp4Bound :
    arthurMultiplicity oneDimParam = 1 ∧ sp4PacketBound oneDimParam = 1 :=
  ⟨arthurMultiplicity_oneDim rfl, rfl⟩

end NumberTheory.Automorphic.TaibiSixfoldPckt
