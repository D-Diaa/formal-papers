module
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Garrett-Shimura Double-Coset Classification and Unitary Siegel Pullback
Concrete matrix-theoretic, linear-algebraic, and finite-orbital development of the Garrett-Shimura
pullback of unitary Siegel Eisenstein series along Rallis's doubling embedding, following
P. B. Garrett (1984), G. Shimura (1997, Ch. VI, Sec. 21-22), and J.-S. Li (1992, Sec. 2-3).
-/

@[expose] public section
open Matrix
namespace NumberTheory.Automorphic.DoubleCosetPullback

/-! ### 1. Quadratic Involutions, Conjugate Transpose, and Unitary Subgroups -/
/-- Pure-data pair of matrices $(J, J^{-1})$ representing an invertible Gram form on $E^n$. -/
structure GramPair (n : Type*) (E : Type*) where
  /-- The Gram matrix $J \in \mathrm{M}_n(E)$. -/
  gram : Matrix n n E
  /-- The explicit inverse matrix $J^{-1} \in \mathrm{M}_n(E)$. -/
  invGram : Matrix n n E
/-- Extensionality for `GramPair`. -/
@[scoped ext] theorem gramPair_ext {n E : Type*} {P Q : GramPair n E} (h₁ : P.gram = Q.gram) (h₂ :
    P.invGram = Q.invGram) : P = Q := by
  cases P
  cases Q
  congr
section InvolutiveRing
variable {E : Type*} [CommRing E]
/-- Predicate that a ring endomorphism $\sigma : E \to+* E$ is an involution. -/
def IsInvolutive (σ : E →+* E) : Prop := ∀ x : E, σ (σ x) = x
/-- The identity endomorphism and complex conjugation on $\mathbb{C}$ are involutive. -/
theorem isInvolutive_id_and_complex : IsInvolutive (RingHom.id E) ∧ IsInvolutive (starRingEnd ℂ) :=
  ⟨fun _ => rfl, star_star⟩
/-- Every involutive ring endomorphism is injective. -/
theorem isInvolutive_injective {σ : E →+* E} (hσ : IsInvolutive σ) : Function.Injective σ :=
  fun x y h => (hσ x).symm.trans ((congrArg σ h).trans (hσ y))
/-- The $\sigma$-conjugate transpose $A^\dagger$ of an $m \times n$ matrix $A$. -/
def conjTrans {m n : Type*} (σ : E →+* E) (A : Matrix m n E) : Matrix n m E :=
  Matrix.of fun i j => σ (A j i)
/-- Entrywise evaluation of `conjTrans`. -/
@[scoped simp] theorem conjTrans_apply {m n : Type*} (σ : E →+* E) (A : Matrix m n E) (i : n) (j :
  m) : conjTrans σ A i j = σ (A j i) := rfl
/-- `conjTrans` preserves the zero matrix. -/
@[scoped simp] theorem conjTrans_zero {m n : Type*} (σ : E →+* E) : conjTrans σ (0 : Matrix m n E) =
  0 := Matrix.ext fun _ _ => map_zero σ
/-- `conjTrans` preserves the identity matrix. -/
@[scoped simp] theorem conjTrans_one {n : Type*} [DecidableEq n] (σ : E →+* E) : conjTrans σ (1 :
    Matrix n n E) = 1 :=
  Matrix.ext fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [conjTrans_apply]
    · simp [conjTrans_apply, hij, Ne.symm hij]
/-- `conjTrans` commutes with matrix negation. -/
@[scoped simp] theorem conjTrans_neg {m n : Type*} (σ : E →+* E) (A : Matrix m n E) : conjTrans σ
  (-A) = -conjTrans σ A := Matrix.ext fun i j => map_neg σ (A j i)
/-- `conjTrans` reverses matrix multiplication over a commutative ring. -/
@[scoped simp] theorem conjTrans_mul {l m n : Type*} [Fintype m] (σ : E →+* E) (A : Matrix l m E) (B
    : Matrix m n E) : conjTrans σ (A * B) = conjTrans σ B * conjTrans σ A :=
  Matrix.ext fun i j => by
    simp only [conjTrans_apply, Matrix.mul_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
/-- `conjTrans` is involutive on matrices whenever $\sigma$ is involutive. -/
theorem conjTrans_conjTrans {m n : Type*} {σ : E →+* E} (hσ : IsInvolutive σ) (A : Matrix m n E) :
  conjTrans σ (conjTrans σ A) = A := Matrix.ext fun i j => hσ (A i j)
/-- Block-matrix formula for `conjTrans` on $2 \times 2$ block matrices. -/
@[scoped simp] theorem conjTrans_fromBlocks {m n p q : Type*} (σ : E →+* E) (A : Matrix m p E) (B :
    Matrix m q E) (C : Matrix n p E) (D : Matrix n q E) : conjTrans σ (fromBlocks A B C D) =
    fromBlocks (conjTrans σ A) (conjTrans σ C) (conjTrans σ B) (conjTrans σ D) :=
  Matrix.ext fun i j => Sum.casesOn i (fun _ => Sum.casesOn j (fun _ => rfl) (fun _ => rfl)) (fun _
    => Sum.casesOn j (fun _ => rfl) (fun _ => rfl))
/-- Determinant of `conjTrans`: $\det(A^\dagger) = \sigma(\det A)$. -/
theorem det_conjTrans {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (A : Matrix n n E) :
    (conjTrans σ A).det = σ A.det := by
  rw [← det_transpose, show (conjTrans σ A).transpose = σ.mapMatrix A from rfl, ← RingHom.map_det]
/-- Predicate that a square matrix $J$ is $\sigma$-Hermitian ($J^\dagger = J$). -/
def IsHermitian {n : Type*} (σ : E →+* E) (J : Matrix n n E) : Prop := conjTrans σ J = J
/-- Predicate that a square matrix $B$ is $\sigma$-skew-Hermitian ($B^\dagger = -B$). -/
def IsSkewHerm {n : Type*} (σ : E →+* E) (B : Matrix n n E) : Prop := conjTrans σ B = -B
/-- Basic $\sigma$-Hermitian and $\sigma$-skew-Hermitian closure properties. -/
theorem isHermitian_and_skewHerm {n : Type*} [DecidableEq n] (σ : E →+* E) (J : Matrix n n E) :
    IsHermitian σ (1 : Matrix n n E) ∧ IsSkewHerm σ (0 : Matrix n n E) ∧ (IsHermitian σ J →
    IsHermitian σ (-J)) :=
  ⟨conjTrans_one σ, by rw [IsSkewHerm, conjTrans_zero, neg_zero],
    fun hJ => by rw [IsHermitian, conjTrans_neg, hJ]⟩
/-- Predicate that $g \in \mathrm{M}_n(E)$ lies in the unitary group of $J$: $g^\dagger J g = J$. -/
def IsUnitary {n : Type*} [Fintype n] (σ : E →+* E) (J g : Matrix n n E) : Prop :=
  conjTrans σ g * J * g = J
/-- The identity matrix is unitary for every Gram matrix $J$. -/
theorem isUnitary_one {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n n E) :
    IsUnitary σ J (1 : Matrix n n E) := by
  rw [IsUnitary, conjTrans_one, Matrix.one_mul, Matrix.mul_one]
/-- Closure of `IsUnitary` under matrix multiplication. -/
theorem isUnitary_mul {n : Type*} [Fintype n] {σ : E →+* E} {J g₁ g₂ : Matrix n n E}
    (hg₁ : IsUnitary σ J g₁) (hg₂ : IsUnitary σ J g₂) : IsUnitary σ J (g₁ * g₂) := by
  have h1 : conjTrans σ (g₁ * g₂) * J * (g₁ * g₂) =
      conjTrans σ g₂ * (conjTrans σ g₁ * J * g₁) * g₂ := by
    simp only [conjTrans_mul, Matrix.mul_assoc]
  rw [IsUnitary, h1, hg₁, hg₂]
/-- Unitarity with respect to $-J$ is equivalent to unitarity with respect to $J$. -/
@[scoped simp] theorem isUnitary_neg_iff {n : Type*} [Fintype n] (σ : E →+* E) (J g : Matrix n n E)
    : IsUnitary σ (-J) g ↔ IsUnitary σ J g := by
  simp only [IsUnitary, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
private theorem mul_eq_one_symm {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n E} (hAB :
    A * B = 1) : B * A = 1 := by
  have hA : IsUnit A.det := isUnit_iff_exists_inv.mpr
    ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
  exact (show B = A⁻¹ by rw [← Matrix.one_mul B, ← nonsing_inv_mul A hA, Matrix.mul_assoc, hAB,
    Matrix.mul_one]) ▸ nonsing_inv_mul A hA
private theorem gl_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] (a : GeneralLinearGroup n E) :
  IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det a.val).mp a.isUnit
private theorem gl_inv_val {n : Type*} [Fintype n] [DecidableEq n] (a : GeneralLinearGroup n E) :
    (a⁻¹ : GeneralLinearGroup n E).val = a.val⁻¹ := by
  rw [← Matrix.one_mul (a⁻¹ : GeneralLinearGroup n E).val, ← nonsing_inv_mul a.val (gl_isUnit_det
    a), Matrix.mul_assoc, Units.mul_inv a, Matrix.mul_one]
private theorem mulVec_single_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n E) (i j :
    n) : (M *ᵥ Pi.single j 1) i = M i j := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single j (fun _ hx => by simp [hx])]
  simp
private theorem isUnitary_of_mul_one {n : Type*} [Fintype n] [DecidableEq n] {σ : E →+* E} {J g h :
    Matrix n n E} (hg : IsUnitary σ J g) (hgh : g * h = 1) : IsUnitary σ J h := by
  have hct : conjTrans σ h * conjTrans σ g = 1 := by rw [← conjTrans_mul, hgh, conjTrans_one]
  have h1 : conjTrans σ h * J * h = (conjTrans σ h * conjTrans σ g) * J * (g * h) := by
    nth_rw 1 [← hg]
    simp only [Matrix.mul_assoc]
  rw [IsUnitary, h1, hct, hgh, Matrix.one_mul, Matrix.mul_one]
/-- Norm-one determinant law, unit determinant, and inverse closure for `IsUnitary`. -/
theorem isUnit_det_of_isUnitary {n : Type*} [Fintype n] [DecidableEq n] {σ : E →+* E} {J g : Matrix
    n n E} (hJ : IsUnit J.det) (hg : IsUnitary σ J g) : g.det * σ g.det = 1 ∧ IsUnit g.det ∧
    IsUnitary σ J g⁻¹ := by
  rcases hJ with ⟨u, hu⟩
  have hdet : σ g.det * (u : E) * g.det = (u : E) := by
    simpa [Matrix.det_mul, det_conjTrans, ← hu] using congrArg Matrix.det hg
  have hnorm : g.det * σ g.det = 1 := by
    simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Eˣ) : E))
      ((by ring : (g.det * σ g.det) * (u : E) = σ g.det * (u : E) * g.det).trans hdet)
  have hgu : IsUnit g.det := isUnit_iff_exists_inv.mpr ⟨σ g.det, hnorm⟩
  exact ⟨hnorm, hgu, isUnitary_of_mul_one hg (mul_nonsing_inv g hgu)⟩
/-- Upgrade a unitary matrix $g$ (under `IsUnit J.det`) to `GeneralLinearGroup n E`. -/
noncomputable def unitaryElem {n : Type*} [Fintype n] [DecidableEq n] {σ : E →+* E} {J : Matrix n n
    E} (hJ : IsUnit J.det) (g : Matrix n n E) (hg : IsUnitary σ J g) : GeneralLinearGroup n E :=
  GeneralLinearGroup.mk'' g (isUnit_det_of_isUnitary hJ hg).2.1
/-- Concrete unitary subgroup $\mathrm{U}(J) \le \mathrm{GL}_n(E)$ where $g^\dagger J g = J$. -/
def unitarySub {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n n E) : Subgroup
    (GeneralLinearGroup n E) where
  carrier := {g | IsUnitary σ J (g : Matrix n n E)}
  one_mem' := isUnitary_one σ J
  mul_mem' {a b} ha hb := isUnitary_mul ha hb
  inv_mem' {a} ha := by exact isUnitary_of_mul_one ha (Units.mul_inv a)
/-- Negation on `GramPair`, sending $(J, J^{-1}) \mapsto (-J, -J^{-1})$ for $-V$. -/
scoped instance instNegGram {n : Type*} : Neg (GramPair n E) where
  neg P := { gram := -P.gram, invGram := -P.invGram }
/-- Predicate that a `GramPair` consists of a $\sigma$-Hermitian matrix and its inverse. -/
def IsHermGram {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (P : GramPair n E) : Prop :=
  IsHermitian σ P.gram ∧ P.gram * P.invGram = 1 ∧ P.invGram * P.gram = 1
/-- Negation closure and determinant invertibility for `IsHermGram`. -/
theorem isHermGram_neg_and_det {n : Type*} [Fintype n] [DecidableEq n] {σ : E →+* E} {P : GramPair n
    E} (hP : IsHermGram σ P) : IsHermGram σ (-P) ∧ IsUnit P.gram.det :=
  ⟨⟨(isHermitian_and_skewHerm σ P.gram).2.2 hP.1, (neg_mul_neg P.gram P.invGram).trans hP.2.1,
    (neg_mul_neg P.invGram P.gram).trans hP.2.2⟩,
   isUnit_iff_exists_inv.mpr ⟨P.invGram.det, by rw [← Matrix.det_mul, hP.2.1, Matrix.det_one]⟩⟩
end InvolutiveRing
private theorem mat_fin2_eq {E : Type*} {A B : Matrix (Fin 2) (Fin 2) E} (h00 : A 0 0 = B 0 0) (h01
    : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr
    ⟨h10, h11⟩⟩)
private theorem mat_fin2_all {E : Type*} {A B : Matrix (Fin 2) (Fin 2) E} (h : (A 0 0 = B 0 0 ∧ A 0
  1 = B 0 1) ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1) : A = B := mat_fin2_eq h.1.1 h.1.2 h.2.1 h.2.2
/-- Concrete rank-2 non-diagonal symmetric unimodular `GramPair` over $\mathbb{Q}$. -/
def gramRank2 : GramPair (Fin 2) ℚ := ⟨Matrix.of ![![2, 1], ![1, 1]], Matrix.of ![![1, -1], ![-1,
  2]]⟩
/-- Concrete rank-2 non-diagonal Hermitian `GramPair` over $\mathbb{C}$. -/
noncomputable def gramHerm2 : GramPair (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, Complex.I], ![-Complex.I, 2]], Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]⟩
/-- Ground verification for `gramRank2` over $\mathbb{Q}$. -/
theorem isHermGram_gramRank2 : (GramPair.gram gramRank2).det = 1 ∧ GramPair.gram gramRank2 ≠
    GramPair.invGram gramRank2 ∧ IsHermGram (RingHom.id ℚ) gramRank2 := by
  have hm : gramRank2.gram * gramRank2.invGram = 1 := mat_fin2_all
    (by norm_num [gramRank2, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨by norm_num [det_fin_two, gramRank2], fun h => ?_,
    ⟨mat_fin2_eq rfl rfl rfl rfl, hm, mul_eq_one_symm hm⟩⟩
  exact absurd (congrFun (congrFun h 0) 0) (by norm_num [gramRank2])
/-- Ground verification for `gramHerm2` over $(\mathbb{C}, \overline{\,\cdot\,})$. -/
theorem isHermGram_gramHerm2 : (GramPair.gram gramHerm2).det = 1 ∧ GramPair.gram gramHerm2 ≠
    GramPair.invGram gramHerm2 ∧ IsHermGram (starRingEnd ℂ) gramHerm2 := by
  have hh : IsHermitian (starRingEnd ℂ) gramHerm2.gram := mat_fin2_all
    (by simp [gramHerm2, map_ofNat])
  have hm : gramHerm2.gram * gramHerm2.invGram = 1 := mat_fin2_eq
    (by norm_num [gramHerm2, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [gramHerm2, Matrix.mul_apply, Fin.sum_univ_two])
    (by
      simp [gramHerm2, Matrix.mul_apply, Fin.sum_univ_two]
      ring)
    (by norm_num [gramHerm2, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨by norm_num [det_fin_two, gramHerm2], fun h => ?_, ⟨hh, hm, mul_eq_one_symm hm⟩⟩
  exact absurd (congrFun (congrFun h 0) 0) (by norm_num [gramHerm2])

/-! ### 2. Rallis Doubling Space, Polarization, and Characteristic-2 Sharpness -/
section DoublingRing
variable {E : Type*} [CommRing E]
/-- Rallis's doubled Gram matrix $J_{2n} = \mathrm{diag}(J, -J)$ on $E^{n \oplus n}$. -/
def doubledGram {n : Type*} (J : Matrix n n E) : Matrix (n ⊕ n) (n ⊕ n) E := fromBlocks J 0 0 (-J)
/-- Determinant formula, unit preservation, and Hermitian symmetry for `doubledGram J`. -/
theorem doubledGram_det_and_herm {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n
    n E) : (doubledGram J).det = J.det * (-J).det ∧ (IsHermitian σ J → IsHermitian σ (doubledGram
    J)) ∧ (IsUnit J.det → IsUnit (doubledGram J).det) := by
  have hd : (doubledGram J).det = J.det * (-J).det := det_fromBlocks_zero₂₁ J 0 (-J)
  have hn : (-J).det = (-1 : E) ^ Fintype.card n * J.det := by simpa using det_smul J (-1)
  exact ⟨hd, fun hJ => by rw [IsHermitian, doubledGram, conjTrans_fromBlocks, conjTrans_zero,
    conjTrans_neg, hJ], fun hJ => hd ▸ hn ▸ hJ.mul ((IsUnit.pow _ isUnit_neg_one).mul hJ)⟩
/-- Rallis's block-diagonal doubling embedding $\iota(g_1, g_2) = \mathrm{diag}(g_1, g_2)$. -/
def diagEmbed {n : Type*} (g₁ g₂ : Matrix n n E) : Matrix (n ⊕ n) (n ⊕ n) E := fromBlocks g₁ 0 0 g₂
/-- `diagEmbed` sends $(1, 1)$ to the identity matrix on $n \oplus n$. -/
@[scoped simp] theorem diagEmbed_one {n : Type*} [DecidableEq n] : diagEmbed (1 : Matrix n n E) (1 :
  Matrix n n E) = 1 := fromBlocks_one
/-- `diagEmbed` commutes with blockwise matrix multiplication. -/
@[scoped simp] theorem diagEmbed_mul {n : Type*} [Fintype n] (g₁ g₂ h₁ h₂ : Matrix n n E) :
    diagEmbed (g₁ * h₁) (g₂ * h₂) = diagEmbed g₁ g₂ * diagEmbed h₁ h₂ := by
  simp [diagEmbed, fromBlocks_multiply]
/-- Determinant of `diagEmbed g₁ g₂` equals $\det(g_1) \det(g_2)$. -/
@[scoped simp] theorem det_diagEmbed {n : Type*} [Fintype n] [DecidableEq n] (g₁ g₂ : Matrix n n E)
  : (diagEmbed g₁ g₂).det = g₁.det * g₂.det := det_fromBlocks_zero₂₁ g₁ 0 g₂
/-- Unitarity of `diagEmbed`: $\iota(g_1, g_2) \in \mathrm{U}(J_{2n})$ iff $g_1, g_2$ are unitary.
-/
@[scoped simp] theorem isUnitary_diagEmbed_iff {n : Type*} [Fintype n] (σ : E →+* E) (J g₁ g₂ :
    Matrix n n E) : IsUnitary σ (doubledGram J) (diagEmbed g₁ g₂) ↔ IsUnitary σ J g₁ ∧ IsUnitary σ
    (-J) g₂ := by
  rw [IsUnitary, doubledGram, diagEmbed, conjTrans_fromBlocks, conjTrans_zero]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact ⟨fun h => ⟨Matrix.ext fun i j => congrFun (congrFun h (Sum.inl i)) (Sum.inl j),
    Matrix.ext fun i j => congrFun (congrFun h (Sum.inr i)) (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
/-- Group homomorphism $\mathrm{U}(J) \times \mathrm{U}(-J) \to \mathrm{U}(J_{2n})$. -/
noncomputable def doublingHom {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n n
    E) : unitarySub σ J × unitarySub σ (-J) →* unitarySub σ (doubledGram J) where
  toFun p := ⟨GeneralLinearGroup.mk'' (diagEmbed p.1.1.val p.2.1.val) (by
    rw [det_diagEmbed]
    exact (gl_isUnit_det p.1.1).mul (gl_isUnit_det p.2.1)),
    (isUnitary_diagEmbed_iff σ J p.1.1.val p.2.1.val).mpr ⟨p.1.2, p.2.2⟩⟩
  map_one' := Subtype.ext <| Units.ext <| diagEmbed_one
  map_mul' p q := Subtype.ext <| Units.ext <| diagEmbed_mul p.1.1.val p.2.1.val q.1.1.val q.2.1.val
/-- Entrywise $\sigma$-conjugation on vectors $x : m \to E$. -/
def starVec {m : Type*} (σ : E →+* E) (x : m → E) : m → E := fun i => σ (x i)
/-- `starVec` is involutive on vectors whenever $\sigma$ is involutive. -/
theorem starVec_starVec {m : Type*} {σ : E →+* E} (hσ : IsInvolutive σ) (x : m → E) : starVec σ
  (starVec σ x) = x := funext fun i => hσ (x i)
/-- $\sigma$-sesquilinear pairing $\langle x, y \rangle_M = x^\dagger M y$ on $E^m$. -/
def hermPair {m : Type*} [Fintype m] (σ : E →+* E) (M : Matrix m m E) (x y : m → E) : E :=
  dotProduct (starVec σ x) (M *ᵥ y)
private theorem hermPair_neg_neg {m : Type*} [Fintype m] (σ : E →+* E) (M : Matrix m m E) (u v : m →
    E) : hermPair σ M (-u) (-v) = hermPair σ M u v := by
  have hst : starVec σ (-u) = -starVec σ u := funext fun i => by simp [starVec]
  rw [hermPair, hst, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl
private theorem hermPair_single_left {m : Type*} [Fintype m] [DecidableEq m] (σ : E →+* E) (M :
    Matrix m m E) (i : m) (y : m → E) : hermPair σ M (Pi.single i 1) y = (M *ᵥ y) i := by
  rw [hermPair, dotProduct, Fintype.sum_eq_single i (fun a ha => by simp [starVec, ha])]
  simp [starVec]
private theorem hermPair_single {m : Type*} [Fintype m] [DecidableEq m] (σ : E →+* E) (M : Matrix m
    m E) (i j : m) : hermPair σ M (Pi.single i 1) (Pi.single j 1) = M i j :=
  (hermPair_single_left σ M i (Pi.single j 1)).trans (mulVec_single_one M i j)
private theorem hermPair_mulVec_mat {n : Type*} [Fintype n] (σ : E →+* E) (M A : Matrix n n E) (x y
    : n → E) : hermPair σ M (A *ᵥ x) (A *ᵥ y) = hermPair σ (conjTrans σ A * M * A) x y := by
  have hst : starVec σ (A *ᵥ x) = starVec σ x ᵥ* conjTrans σ A := funext fun j => by
    simp only [starVec, mulVec, vecMul, dotProduct, conjTrans_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold hermPair
  rw [hst, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, ← Matrix.mul_assoc, ← dotProduct_mulVec]
/-- Hermitian symmetry $\langle y, x \rangle_J = \sigma(\langle x, y \rangle_J)$. -/
theorem hermPair_symm {m : Type*} [Fintype m] {σ : E →+* E} (hσ : IsInvolutive σ) {J : Matrix m m E}
    (hJ : IsHermitian σ J) (x y : m → E) : hermPair σ J y x = σ (hermPair σ J x y) := by
  simp only [hermPair, mulVec, dotProduct, starVec, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hJji : σ (J j i) = J i j := by rw [← conjTrans_apply, hJ]
  rw [hσ (x j), hJji]
  ring
/-- Unitary matrices preserve `hermPair` on all vectors $x, y \in E^n$. -/
theorem hermPair_mulVec_of_isUnitary {n : Type*} [Fintype n] {σ : E →+* E} {J g : Matrix n n E} (hg
  : IsUnitary σ J g) (x y : n → E) : hermPair σ J (g *ᵥ x) (g *ᵥ y) = hermPair σ J x y := by rw
  [hermPair_mulVec_mat, hg]
/-- Splitting formula for `hermPair` on $W = V \oplus (-V)$. -/
theorem hermPair_doubledGram {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E) (u₁ v₁ u₂ v₂ :
    n → E) : hermPair σ (doubledGram J) (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = hermPair σ J u₁ u₂ -
    hermPair σ J v₁ v₂ := by
  have hst : starVec σ (Sum.elim u₁ v₁) = Sum.elim (starVec σ u₁) (starVec σ v₁) := funext fun k =>
    Sum.casesOn k (fun _ => rfl) (fun _ => rfl)
  simp [hermPair, doubledGram, fromBlocks_mulVec, hst, dotProduct, neg_mulVec, sub_eq_add_neg]
/-- Predicate that a submodule $S \le E^m$ is totally isotropic for `hermPair σ M`. -/
def IsIsotropic {m : Type*} [Fintype m] (σ : E →+* E) (M : Matrix m m E) (S : Submodule E (m → E)) :
  Prop := ∀ x ∈ S, ∀ y ∈ S, hermPair σ M x y = 0
end DoublingRing
/-- Linear projection $\pi_1 : E^{n \oplus n} \to E^n$ onto $V \oplus 0$. -/
def projLeft (E : Type*) [CommRing E] (n : Type*) : (n ⊕ n → E) →ₗ[E] (n → E) :=
  { toFun := fun w i => w (Sum.inl i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- Linear projection $\pi_2 : E^{n \oplus n} \to E^n$ onto $0 \oplus (-V)$. -/
def projRight (E : Type*) [CommRing E] (n : Type*) : (n ⊕ n → E) →ₗ[E] (n → E) :=
  { toFun := fun w i => w (Sum.inr i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- First-summand submodule $V \oplus 0 = \ker(\pi_2) \le E^{n \oplus n}$. -/
def inlSub (E : Type*) [CommRing E] (n : Type*) : Submodule E (n ⊕ n → E) := (projRight E n).ker
/-- Second-summand submodule $0 \oplus (-V) = \ker(\pi_1) \le E^{n \oplus n}$. -/
def inrSub (E : Type*) [CommRing E] (n : Type*) : Submodule E (n ⊕ n → E) := (projLeft E n).ker
/-- Linear injection $v \mapsto (v, v)$ parameterizing $V^\Delta$. -/
def diagInj (E : Type*) [CommRing E] (n : Type*) : (n → E) →ₗ[E] (n ⊕ n → E) where
  toFun v := Sum.elim v v
  map_add' _ _ := funext fun k => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)
  map_smul' _ _ := funext fun k => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)
/-- Linear injection $v \mapsto (v, -v)$ parameterizing $V^\nabla$. -/
def antiInj (E : Type*) [CommRing E] (n : Type*) : (n → E) →ₗ[E] (n ⊕ n → E) :=
  { toFun := fun v => Sum.elim v (-v), map_smul' := fun _ _ => funext fun k => Sum.casesOn k
      (fun _ => rfl) (fun _ => by simp), map_add' := fun _ _ => funext fun k => Sum.casesOn k
      (fun _ => rfl) (fun _ => by simp [add_comm]) }
/-- Maximal isotropic diagonal submodule $V^\Delta = \{(v, v) : v \in E^n\}$. -/
def diagSub (E : Type*) [CommRing E] (n : Type*) : Submodule E (n ⊕ n → E) := (diagInj E n).range
/-- Maximal isotropic anti-diagonal submodule $V^\nabla = \{(v, -v) : v \in E^n\}$. -/
def antiSub (E : Type*) [CommRing E] (n : Type*) : Submodule E (n ⊕ n → E) := (antiInj E n).range
section DoublingSubmodules
variable {E : Type*} [CommRing E]
/-- Decomposition of any vector in $E^{n \oplus n}$ into its `projLeft` and `projRight` halves. -/
theorem sum_elim_projLeft_projRight {n : Type*} (w : n ⊕ n → E) : Sum.elim (projLeft E n w)
  (projRight E n w) = w := funext fun k => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)
/-- Characterization of membership in $V^\Delta$: $w \in V^\Delta \iff \pi_2(w) = \pi_1(w)$. -/
theorem mem_diagSub_iff {n : Type*} (w : n ⊕ n → E) : w ∈ diagSub E n ↔ ∀ i : n, w (Sum.inr i) = w
    (Sum.inl i) :=
  ⟨fun ⟨_, h⟩ _ => h ▸ rfl, fun hw => ⟨projLeft E n w, funext fun k => Sum.casesOn k (fun _ => rfl)
    fun i => (hw i).symm⟩⟩
/-- Characterization of membership in $V^\nabla$: $w \in V^\nabla \iff \pi_2(w) = -\pi_1(w)$. -/
theorem mem_antiSub_iff {n : Type*} (w : n ⊕ n → E) : w ∈ antiSub E n ↔ ∀ i : n, w (Sum.inr i) = -w
    (Sum.inl i) :=
  ⟨fun ⟨_, h⟩ _ => h ▸ rfl, fun hw => ⟨projLeft E n w, funext fun k => Sum.casesOn k (fun _ => rfl)
    fun i => (hw i).symm⟩⟩
/-- Transversality of $V^\nabla$ to both direct summands $V \oplus 0$ and $0 \oplus (-V)$. -/
theorem inf_antiSub_summands (n : Type*) : antiSub E n ⊓ inlSub E n = ⊥ ∧ antiSub E n ⊓ inrSub E n =
    ⊥ := by
  refine ⟨eq_bot_iff.mpr fun w ⟨ha, hr⟩ => ?_, eq_bot_iff.mpr fun w ⟨ha, hl⟩ => ?_⟩
  · have hinr : ∀ i : n, w (Sum.inr i) = 0 := fun i => congrFun hr i
    exact funext fun k => Sum.casesOn k (fun i => neg_eq_zero.mp ((((mem_antiSub_iff w).mp ha)
      i).symm.trans (hinr i))) hinr
  · have hinl : ∀ i : n, w (Sum.inl i) = 0 := fun i => congrFun hl i
    exact funext fun k => Sum.casesOn k hinl fun i => by
      simp [((mem_antiSub_iff w).mp ha) i, hinl i]
/-- Total isotropy of both $V^\Delta$ and $V^\nabla$ for `doubledGram J`. -/
theorem isIsotropic_diagSub_and_antiSub {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E) :
    IsIsotropic σ (doubledGram J) (diagSub E n) ∧ IsIsotropic σ (doubledGram J) (antiSub E n) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact (hermPair_doubledGram σ J u u v v).trans (sub_self _)
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact (hermPair_doubledGram σ J u (-u) v (-v)).trans (sub_eq_zero.mpr (hermPair_neg_neg σ J u
      v).symm)
/-- Self-orthogonality $(V^\nabla)^\perp = V^\nabla$ when `IsUnit J.det`. -/
theorem mem_antiSub_iff_forall_orth {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) {J :
    Matrix n n E} (hJ : IsUnit J.det) (w : n ⊕ n → E) : w ∈ antiSub E n ↔ ∀ v : n → E, hermPair σ
    (doubledGram J) (antiInj E n v) w = 0 := by
  refine ⟨fun hw v => (isIsotropic_diagSub_and_antiSub σ J).2 _ ⟨v, rfl⟩ w hw, fun horth => ?_⟩
  have hmul : J *ᵥ (projLeft E n w + projRight E n w) = 0 := funext fun i => by
    have hi := horth (Pi.single i 1)
    rw [← sum_elim_projLeft_projRight w] at hi
    change hermPair σ (doubledGram J) (Sum.elim (Pi.single i 1) (-Pi.single i 1)) (Sum.elim
      (projLeft E n w) (projRight E n w)) = 0 at hi
    have hnl : hermPair σ J (-Pi.single i 1) (projRight E n w) = -hermPair σ J (Pi.single i 1)
        (projRight E n w) := by
      have hst : starVec σ (-Pi.single i (1 : E)) = -starVec σ (Pi.single i 1) :=
        funext fun _ => by simp [starVec]
      rw [hermPair, hst, neg_dotProduct]
      rfl
    rw [hermPair_doubledGram, hnl, sub_neg_eq_add, hermPair_single_left, hermPair_single_left] at hi
    simpa [mulVec_add] using hi
  have hsum : projLeft E n w + projRight E n w = 0 := by
    rw [← one_mulVec (projLeft E n w + projRight E n w), ← nonsing_inv_mul J hJ, ← mulVec_mulVec,
      hmul, mulVec_zero]
  exact (mem_antiSub_iff w).mpr fun i => by
    have hi : w (Sum.inl i) + w (Sum.inr i) = 0 := congrFun hsum i
    linear_combination hi
end DoublingSubmodules
section DoublingPolarization
variable {K : Type*} [Field K] [CharZero K]
/-- Diagonal polarization component $w_+ = 2^{-1}(\pi_1(w) + \pi_2(w))$ over `[CharZero K]`. -/
def polarPlus {n : Type*} (w : n ⊕ n → K) (i : n) : K := (2 : K)⁻¹ * (w (Sum.inl i) + w (Sum.inr i))
/-- Anti-diagonal polarization $w_- = 2^{-1}(\pi_1(w) - \pi_2(w))$ over `[CharZero K]`. -/
def polarMinus {n : Type*} (w : n ⊕ n → K) (i : n) : K := (2 : K)⁻¹ * (w (Sum.inl i) - w (Sum.inr
  i))
/-- Exact `[CharZero K]` polarization decomposition $w = (w_+, w_+) + (w_-, -w_-)$. -/
theorem polarPlus_add_polarMinus {n : Type*} (w : n ⊕ n → K) : diagInj K n (polarPlus w) + antiInj K
    n (polarMinus w) = w := by
  have h2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  refine funext fun k => Sum.casesOn k (fun i => ?_) (fun i => ?_)
  · simp only [diagInj, antiInj, polarPlus, polarMinus, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Sum.elim_inl]
    linear_combination (w (Sum.inl i)) * h2
  · simp only [diagInj, antiInj, polarPlus, polarMinus, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.neg_apply, Sum.elim_inr]
    linear_combination (w (Sum.inr i)) * h2
/-- Over a field of characteristic zero, $W = V^\Delta \oplus V^\nabla$ (`IsCompl`). -/
theorem isCompl_diagSub_antiSub (n : Type*) : IsCompl (diagSub K n) (antiSub K n) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun w ⟨hd, ha⟩ => ?_, eq_top_iff.mpr fun w _ => polarPlus_add_polarMinus w
    ▸ Submodule.add_mem_sup ⟨polarPlus w, rfl⟩ ⟨polarMinus w, rfl⟩⟩
  have hd' := (mem_diagSub_iff w).mp hd
  have ha' := (mem_antiSub_iff w).mp ha
  have hinl : ∀ i : n, w (Sum.inl i) = 0 := fun i =>
    (mul_eq_zero.mp (by linear_combination (hd' i).symm.trans (ha' i) :
      (2 : K) * w (Sum.inl i) = 0)).resolve_left two_ne_zero
  exact funext fun k => Sum.casesOn k hinl fun i => by simp [hd' i, hinl i]
end DoublingPolarization
/-- Nonzero diagonal vector $((1, 0), (1, 0))$ in `(Fin 2 ⊕ Fin 2) → ZMod 2`. -/
def charTwoDiag : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![1, 0] ![1, 0]
/-- First-summand basis vector $((1, 0), (0, 0))$ in `(Fin 2 ⊕ Fin 2) → ZMod 2`. -/
def charTwoInl : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![1, 0] ![0, 0]
/-- Characteristic-2 sharpness (`ZMod 2`): $V^\Delta = V^\nabla$ fails to span $W$. -/
theorem charTwo_polarization_fails : diagSub (ZMod 2) (Fin 2) = antiSub (ZMod 2) (Fin 2) ∧
    charTwoDiag ≠ 0 ∧ charTwoDiag ∈ diagSub (ZMod 2) (Fin 2) ⊓ antiSub (ZMod 2) (Fin 2) ∧ charTwoInl
    ∉ diagSub (ZMod 2) (Fin 2) ⊔ antiSub (ZMod 2) (Fin 2) := by
  have hEq : diagSub (ZMod 2) (Fin 2) = antiSub (ZMod 2) (Fin 2) := Submodule.ext fun w => by
    simp [mem_diagSub_iff, mem_antiSub_iff, ZMod.neg_eq_self_mod_two]
  have hm : charTwoDiag ∈ diagSub (ZMod 2) (Fin 2) := ⟨![1, 0], rfl⟩
  refine ⟨hEq, fun h0 => one_ne_zero (congrFun h0 (Sum.inl 0)), ⟨hm, hEq ▸ hm⟩, ?_⟩
  rw [← hEq, sup_idem, mem_diagSub_iff]
  exact fun hall => zero_ne_one (hall 0)

/-! ### 3. Siegel Parabolic Subgroup, Levi Restriction, and Unipotent Radical -/
/-- Pure-data Levi-unipotent coordinates $(A, A^{-1}, S)$ parameterizing Siegel elements. -/
structure SiegelCoord (n : Type*) (E : Type*) where
  /-- Levi matrix $A \in \mathrm{M}_n(E)$ acting on $V^\nabla$. -/
  levi : Matrix n n E
  /-- Explicit inverse matrix $A^{-1} \in \mathrm{M}_n(E)$. -/
  invLevi : Matrix n n E
  /-- $\sigma$-skew-Hermitian unipotent coordinate $S \in \mathrm{M}_n(E)$. -/
  skew : Matrix n n E
/-- Extensionality for `SiegelCoord`. -/
@[scoped ext] theorem siegelCoord_ext {n E : Type*} {C₁ C₂ : SiegelCoord n E} (h₁ : C₁.levi =
    C₂.levi) (h₂ : C₁.invLevi = C₂.invLevi) (h₃ : C₁.skew = C₂.skew) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
section SiegelRing
variable {E : Type*} [CommRing E]
/-- Predicate that $p \in \mathrm{M}_{n \oplus n}(E)$ stabilizes $V^\nabla$. -/
def IsSiegelStab {n : Type*} [Fintype n] (p : Matrix (n ⊕ n) (n ⊕ n) E) : Prop :=
  ∀ w ∈ antiSub E n, p *ᵥ w ∈ antiSub E n
/-- Predicate that $p \in \mathrm{M}_{n \oplus n}(E)$ lies in $P_{2n}(E)$. -/
def IsSiegelElem {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E) (p : Matrix (n ⊕ n) (n ⊕
  n) E) : Prop := IsUnitary σ (doubledGram J) p ∧ IsSiegelStab p
/-- Identity and multiplicative closure for `IsSiegelStab` and `IsSiegelElem`. -/
theorem isSiegelElem_one_and_mul {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n
    n E) (p q : Matrix (n ⊕ n) (n ⊕ n) E) : IsSiegelStab (1 : Matrix (n ⊕ n) (n ⊕ n) E) ∧
    IsSiegelElem σ J (1 : Matrix (n ⊕ n) (n ⊕ n) E) ∧ (IsSiegelElem σ J p → IsSiegelElem σ J q →
    IsSiegelElem σ J (p * q)) := by
  have h1 : IsSiegelStab (1 : Matrix (n ⊕ n) (n ⊕ n) E) := fun _ hw => by simpa using hw
  refine ⟨h1, ⟨isUnitary_one σ (doubledGram J), h1⟩, fun hp hq => ⟨isUnitary_mul hp.1 hq.1, ?_⟩⟩
  intro w hw
  rw [← mulVec_mulVec]
  exact hp.2 (q *ᵥ w) (hq.2 w hw)
/-- Levi restriction matrix $\mathrm{leviBlock}(p) = p_{11} - p_{12} \in \mathrm{M}_n(E)$. -/
def leviBlock {n : Type*} (p : Matrix (n ⊕ n) (n ⊕ n) E) : Matrix n n E :=
  fun i j => p (Sum.inl i) (Sum.inl j) - p (Sum.inl i) (Sum.inr j)
/-- `leviBlock` of the identity matrix is $I_n$. -/
@[scoped simp] theorem leviBlock_one {n : Type*} [DecidableEq n] : leviBlock (1 : Matrix (n ⊕ n) (n
    ⊕ n) E) = 1 :=
  Matrix.ext fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [leviBlock]
    · simp [leviBlock, hij]
private theorem mulVec_antiInj_inl {n : Type*} [Fintype n] (p : Matrix (n ⊕ n) (n ⊕ n) E) (v : n →
    E) (i : n) : (p *ᵥ antiInj E n v) (Sum.inl i) = (leviBlock p *ᵥ v) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, antiInj, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, leviBlock, sub_mul,
    Finset.sum_sub_distrib, ← sub_eq_add_neg]
private theorem fromBlocks_mulVec_antiInj {n : Type*} [Fintype n] (A B C D : Matrix n n E) (v : n →
    E) : fromBlocks A B C D *ᵥ antiInj E n v = Sum.elim ((A - B) *ᵥ v) ((C - D) *ᵥ v) := by
  change fromBlocks A B C D *ᵥ Sum.elim v (-v) = _
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, mulVec_neg, ←
    sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mulVec, ← sub_mulVec]
/-- Action of any $V^\nabla$-stabilizing matrix $p$ on $(v, -v)$ is intertwined by `leviBlock p`. -/
theorem mulVec_antiInj_of_isSiegelStab {n : Type*} [Fintype n] {p : Matrix (n ⊕ n) (n ⊕ n) E} (hp :
    IsSiegelStab p) (v : n → E) : p *ᵥ antiInj E n v = antiInj E n (leviBlock p *ᵥ v) := by
  have hmem := (mem_antiSub_iff _).mp (hp (antiInj E n v) ⟨v, rfl⟩)
  exact funext fun k => Sum.casesOn k (mulVec_antiInj_inl p v) fun i => by
    rw [hmem i, mulVec_antiInj_inl p v i]
    rfl
/-- Block matrix $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ stabilizes $V^\nabla$ iff $C - D =
-(A - B)$. -/
theorem isSiegelStab_fromBlocks_iff {n : Type*} [Fintype n] (A B C D : Matrix n n E) :
    IsSiegelStab (fromBlocks A B C D) ↔ C - D = -(A - B) := by
  classical
  refine ⟨fun hp => Matrix.ext fun i j => ?_, ?_⟩
  · have hr := congrFun (mulVec_antiInj_of_isSiegelStab hp (Pi.single j 1)) (Sum.inr i)
    have hlev : leviBlock (fromBlocks A B C D) = A - B := rfl
    rw [fromBlocks_mulVec_antiInj, hlev] at hr
    change ((C - D) *ᵥ Pi.single j 1) i = -(((A - B) *ᵥ Pi.single j 1) i) at hr
    rwa [mulVec_single_one, mulVec_single_one] at hr
  · rintro hCD _ ⟨v, rfl⟩
    rw [fromBlocks_mulVec_antiInj, hCD, neg_mulVec]
    exact ⟨(A - B) *ᵥ v, rfl⟩
/-- Multiplicativity of `leviBlock` whenever the right factor stabilizes $V^\nabla$. -/
theorem leviBlock_mul_of_isSiegelStab {n : Type*} [Fintype n] (p : Matrix (n ⊕ n) (n ⊕ n) E)
    {q : Matrix (n ⊕ n) (n ⊕ n) E} (hq : IsSiegelStab q) :
    leviBlock (p * q) = leviBlock p * leviBlock q :=
  Matrix.ext fun i j => by
    classical
    have h1 := mulVec_antiInj_inl (p * q) (Pi.single j 1) i
    rw [mulVec_single_one] at h1
    rw [← h1, ← mulVec_mulVec, mulVec_antiInj_of_isSiegelStab hq, mulVec_antiInj_inl, mulVec_mulVec,
      mulVec_single_one]
/-- `leviBlock (diagEmbed g₁ g₂)` equals $g_1$. -/
@[scoped simp] theorem leviBlock_diagEmbed {n : Type*} (g₁ g₂ : Matrix n n E) :
    leviBlock (diagEmbed g₁ g₂) = g₁ := Matrix.ext fun i j => by simp [leviBlock, diagEmbed]
/-- Invertibility of `leviBlock p` and inverse stability under `IsSiegelStab p`. -/
theorem isUnit_det_leviBlock_and_inv_stab {n : Type*} [Fintype n] [DecidableEq n] {p : Matrix (n ⊕
    n) (n ⊕ n) E} (hp_det : IsUnit p.det) (hp : IsSiegelStab p) : IsUnit (leviBlock p).det ∧
    IsSiegelStab p⁻¹ := by
  let T : Matrix (n ⊕ n) (n ⊕ n) E := fromBlocks 1 0 (-1) 1
  let Tinv : Matrix (n ⊕ n) (n ⊕ n) E := fromBlocks 1 0 1 1
  have hTT : Tinv * T = 1 := by simp [T, Tinv, fromBlocks_multiply]
  have hrel : p.toBlocks₂₁ - p.toBlocks₂₂ = -(p.toBlocks₁₁ - p.toBlocks₁₂) :=
    (isSiegelStab_fromBlocks_iff _ _ _ _).mp ((fromBlocks_toBlocks p).symm ▸ hp)
  have hconj : Tinv * p * T = fromBlocks (leviBlock p) p.toBlocks₁₂ 0 (p.toBlocks₁₂ + p.toBlocks₂₂)
      := by
    nth_rw 1 [(fromBlocks_toBlocks p).symm]
    simp only [T, Tinv, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_neg, add_zero, zero_add]
    congr 1
    · exact (sub_eq_add_neg _ _).symm
    · exact (by abel : p.toBlocks₁₁ + p.toBlocks₂₁ + -(p.toBlocks₁₂ + p.toBlocks₂₂) =
        (p.toBlocks₁₁ - p.toBlocks₁₂) + (p.toBlocks₂₁ - p.toBlocks₂₂)).trans
          (by rw [hrel, add_neg_cancel])
  have hd1 : (Tinv * p * T).det = p.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hTT, Matrix.det_one,
      one_mul]
  rcases hp_det with ⟨u, hu⟩
  have hlu : IsUnit (leviBlock p).det := isUnit_iff_exists_inv.mpr
    ⟨(p.toBlocks₁₂ + p.toBlocks₂₂).det * ((u⁻¹ : Eˣ) : E), by
      rw [← mul_assoc, ← det_fromBlocks_zero₂₁ (leviBlock p) p.toBlocks₁₂, ← hconj, hd1, ← hu,
        Units.mul_inv]⟩
  refine ⟨hlu, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hpw : p *ᵥ antiInj E n ((leviBlock p)⁻¹ *ᵥ v) = antiInj E n v := by
    rw [mulVec_antiInj_of_isSiegelStab hp]
    rw [mulVec_mulVec, mul_nonsing_inv (leviBlock p) hlu, one_mulVec]
  rw [← hpw, mulVec_mulVec, nonsing_inv_mul p ⟨u, hu⟩, one_mulVec]
  exact ⟨(leviBlock p)⁻¹ *ᵥ v, rfl⟩
/-- Concrete Siegel parabolic subgroup $P_{2n}(E) \le \mathrm{GL}_{n \oplus n}(E)$. -/
def siegelSub {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n n E) : Subgroup
    (GeneralLinearGroup (n ⊕ n) E) where
  carrier := {p | IsSiegelElem σ J (p : Matrix (n ⊕ n) (n ⊕ n) E)}
  one_mem' := (isSiegelElem_one_and_mul σ J 1 1).2.1
  mul_mem' {a b} ha hb := (isSiegelElem_one_and_mul σ J a.val b.val).2.2 ha hb
  inv_mem' {a} ha := ⟨(unitarySub σ (doubledGram J)).inv_mem ha.1, by
    change IsSiegelStab (a⁻¹ : GeneralLinearGroup (n ⊕ n) E).val
    rw [gl_inv_val a]
    exact (isUnit_det_leviBlock_and_inv_stab (gl_isUnit_det a) ha.2).2⟩
/-- Concrete Siegel unipotent radical subgroup $N_{P_{2n}}(E) \le \mathrm{GL}_{n \oplus n}(E)$. -/
def siegelUnip {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n n E) : Subgroup
    (GeneralLinearGroup (n ⊕ n) E) where
  carrier := {p | IsSiegelElem σ J (p : Matrix (n ⊕ n) (n ⊕ n) E) ∧ leviBlock (p : Matrix (n ⊕ n) (n
    ⊕ n) E) = 1}
  one_mem' := ⟨(siegelSub σ J).one_mem, leviBlock_one⟩
  mul_mem' {a b} ha hb := ⟨(siegelSub σ J).mul_mem ha.1 hb.1, (leviBlock_mul_of_isSiegelStab a.val
    hb.1.2).trans (by rw [ha.2, hb.2, Matrix.mul_one]) ⟩
  inv_mem' {a} ha := ⟨(siegelSub σ J).inv_mem ha.1, by
    have hm : leviBlock ((a⁻¹ : GeneralLinearGroup (n ⊕ n) E).val * a.val) = 1 := by
      rw [Units.inv_mul a, leviBlock_one]
    rwa [leviBlock_mul_of_isSiegelStab _ ha.1.2, ha.2, Matrix.mul_one] at hm⟩
/-- Subgroup chain $N_{P_{2n}}(E) \le P_{2n}(E) \le \mathrm{U}(J_{2n})$. -/
theorem siegelUnip_le_siegelSub {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n
    n E) : siegelUnip σ J ≤ siegelSub σ J ∧ siegelSub σ J ≤ unitarySub σ (doubledGram J) :=
  ⟨fun _ hp => hp.1, fun _ hp => hp.1⟩
/-- Diagonal intersection: `diagEmbed g₁ g₂` stabilizes $V^\nabla$ iff $g_1 = g_2$. -/
@[scoped simp] theorem isSiegelStab_diagEmbed_iff {n : Type*} [Fintype n] (g₁ g₂ : Matrix n n E) :
    IsSiegelStab (diagEmbed g₁ g₂) ↔ g₁ = g₂ := by
  rw [diagEmbed, isSiegelStab_fromBlocks_iff, sub_zero, zero_sub, neg_inj, eq_comm]
/-- In $P_{2n}(E)$, `diagEmbed g₁ g₂` lies in $P_{2n}$ iff $g_1 = g_2 \in \mathrm{U}(J)$. -/
theorem isSiegelElem_diagEmbed_iff {n : Type*} [Fintype n] (σ : E →+* E) (J g₁ g₂ : Matrix n n E) :
    IsSiegelElem σ J (diagEmbed g₁ g₂) ↔ IsUnitary σ J g₁ ∧ g₁ = g₂ := by
  rw [IsSiegelElem, isUnitary_diagEmbed_iff, isUnitary_neg_iff, isSiegelStab_diagEmbed_iff]
  exact ⟨fun ⟨⟨h1, _⟩, rfl⟩ => ⟨h1, rfl⟩, fun ⟨h1, rfl⟩ => ⟨⟨h1, h1⟩, rfl⟩⟩
/-- Validity predicate on `SiegelCoord`: inverse Levi blocks and skew-Hermitian `skew`. -/
def IsSiegelCoord {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (C : SiegelCoord n E) : Prop
  := C.levi * C.invLevi = 1 ∧ C.invLevi * C.levi = 1 ∧ IsSkewHerm σ C.skew
/-- Block upper-triangular Siegel matrix in the Cayley polarization basis. -/
def siegelUpper {n : Type*} [Fintype n] (σ : E →+* E) (P : GramPair n E) (C : SiegelCoord n E) :
    Matrix (n ⊕ n) (n ⊕ n) E :=
  fromBlocks C.levi (C.levi * P.invGram * C.skew) 0 (P.invGram * conjTrans σ C.invLevi * P.gram)
/-- Cayley polarization basis matrix $C_{2n}$. -/
def cayleyMat (R : Type*) [CommRing R] (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 1 (-1) 1
/-- In the Cayley basis, `doubledGram J` transforms into split hyperbolic block form. -/
theorem conjTrans_cayleyMat_doubledGram {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E) (J :
    Matrix n n E) : conjTrans σ (cayleyMat E n) * doubledGram J * cayleyMat E n = fromBlocks 0 ((2 :
    E) • J) ((2 : E) • J) 0 := by
  have htwo : J + J = (2 : E) • J := (two_smul E J).symm
  simp [cayleyMat, doubledGram, fromBlocks_multiply, htwo]
end SiegelRing
/-- Explicit inverse $C_{2n}^{-1}$ over `[Field K] [CharZero K]`. -/
def cayleyInv (K : Type*) [Field K] [CharZero K] (n : Type*) [DecidableEq n] :
    Matrix (n ⊕ n) (n ⊕ n) K :=
  let c : K := ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ)
  fromBlocks (c • 1) (-(c • 1)) (c • 1) (c • 1)
section SiegelCayley
variable {K : Type*} [Field K] [CharZero K]
/-- Two-sided inverse relation `cayleyMat * cayleyInv = 1` and `cayleyInv * cayleyMat = 1`. -/
theorem cayleyMat_mul_cayleyInv {n : Type*} [Fintype n] [DecidableEq n] : cayleyMat K n * cayleyInv
    K n = 1 ∧ cayleyInv K n * cayleyMat K n = 1 := by
  have hh : (2 : K)⁻¹ • (1 : Matrix n n K) + (2 : K)⁻¹ • (1 : Matrix n n K) = 1 := by
    rw [← add_smul, (by ring : (2 : K)⁻¹ + (2 : K)⁻¹ = (2 : K)⁻¹ * 2) , inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hL : cayleyMat K n * cayleyInv K n = 1 := by
    simp [cayleyMat, cayleyInv, fromBlocks_multiply, hh]
  exact ⟨hL, mul_eq_one_symm hL⟩
/-- Siegel parabolic element $C_{2n} \cdot \mathrm{siegelUpper}(\sigma, P, C) \cdot C_{2n}^{-1}$. -/
def siegelElem {n : Type*} [Fintype n] [DecidableEq n] (σ : K →+* K) (P : GramPair n K) (C :
  SiegelCoord n K) : Matrix (n ⊕ n) (n ⊕ n) K := cayleyMat K n * siegelUpper σ P C * cayleyInv K n
/-- Intertwining identity `siegelElem σ P C * cayleyMat K n = cayleyMat K n * siegelUpper σ P C`. -/
theorem siegelElem_mul_cayleyMat {n : Type*} [Fintype n] [DecidableEq n] (σ : K →+* K) (P : GramPair
    n K) (C : SiegelCoord n K) : siegelElem σ P C * cayleyMat K n = cayleyMat K n * siegelUpper σ P
    C := by
  rw [siegelElem, Matrix.mul_assoc, (cayleyMat_mul_cayleyInv (K := K) (n := n)).2, Matrix.mul_one]
/-- Every valid `SiegelCoord` produces an element of $P_{2n}(K)$ with `leviBlock = C.levi`. -/
theorem isSiegelElem_siegelElem {n : Type*} [Fintype n] [DecidableEq n] {σ : K →+* K} (hσ :
    IsInvolutive σ) {P : GramPair n K} (hP : IsHermGram σ P) {C : SiegelCoord n K} (hC :
    IsSiegelCoord σ C) : IsSiegelElem σ P.gram (siegelElem σ P C) ∧ leviBlock (siegelElem σ P C) =
    C.levi := by
  rcases cayleyMat_mul_cayleyInv (K := K) (n := n) with ⟨hCCi, hCiC⟩
  have hPinv_herm : conjTrans σ P.invGram = P.invGram := by
    have h1 : conjTrans σ P.invGram * P.gram = 1 := by
      rw [← hP.1, ← conjTrans_mul, hP.2.1, conjTrans_one]
    rw [← Matrix.mul_one (conjTrans σ P.invGram), ← hP.2.1, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  let D : Matrix n n K := P.invGram * conjTrans σ C.invLevi * P.gram
  let B : Matrix n n K := C.levi * P.invGram * C.skew
  have hskew : conjTrans σ C.skew = -C.skew := hC.2.2
  have hci : conjTrans σ C.levi * conjTrans σ C.invLevi = 1 := by
    rw [← conjTrans_mul, hC.2.1, conjTrans_one]
  have hAJD : conjTrans σ C.levi * (P.gram * D) = P.gram := by
    dsimp only [D]
    rw [← Matrix.mul_assoc P.gram, ← Matrix.mul_assoc P.gram, hP.2.1, Matrix.one_mul, ←
      Matrix.mul_assoc, hci, Matrix.one_mul]
  have hDJA : conjTrans σ D * (P.gram * C.levi) = P.gram := by
    have hd : conjTrans σ D * (P.gram * C.levi) = conjTrans σ (conjTrans σ C.levi * (P.gram * D))
        := by
      simp only [conjTrans_mul, conjTrans_conjTrans hσ, Matrix.mul_assoc]
      rw [hP.1]
    rw [hd, hAJD, hP.1]
  have hBJD : conjTrans σ B * (P.gram * D) = -C.skew := by
    simp only [B, D, conjTrans_mul, hskew, hPinv_herm, Matrix.neg_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ P.gram P.invGram, hP.2.1, Matrix.mul_one, Matrix.mul_assoc _ (conjTrans σ
      C.levi), hci, Matrix.mul_one, Matrix.mul_assoc _ P.invGram P.gram, hP.2.2, Matrix.mul_one]
  have hDJB : conjTrans σ D * (P.gram * B) = C.skew := by
    have hd : conjTrans σ D * (P.gram * B) = conjTrans σ (conjTrans σ B * (P.gram * D)) := by
      simp only [conjTrans_mul, conjTrans_conjTrans hσ, Matrix.mul_assoc]
      rw [hP.1]
    rw [hd, hBJD, conjTrans_neg, hskew, neg_neg]
  have hupper_split : conjTrans σ (siegelUpper σ P C) * (fromBlocks 0 ((2 : K) • P.gram) ((2 : K) •
      P.gram) 0) * siegelUpper σ P C = fromBlocks 0 ((2 : K) • P.gram) ((2 : K) • P.gram) 0 := by
    change conjTrans σ (fromBlocks C.levi B 0 D) * (fromBlocks 0 ((2 : K) • P.gram) ((2 : K) •
      P.gram) 0) * fromBlocks C.levi B 0 D = _
    rw [conjTrans_fromBlocks, conjTrans_zero]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hAJD, hDJA, hDJB, hBJD]
    simp only [smul_zero, zero_add, ← smul_add, add_neg_cancel]
  have hunit : IsUnitary σ (doubledGram P.gram) (siegelElem σ P C) := by
    have hct : conjTrans σ (cayleyInv K n) * conjTrans σ (cayleyMat K n) = 1 := by
      rw [← conjTrans_mul, hCCi, conjTrans_one]
    have h1 : conjTrans σ (siegelElem σ P C) * doubledGram P.gram * siegelElem σ P C = conjTrans σ
        (cayleyInv K n) * (conjTrans σ (siegelUpper σ P C) * (conjTrans σ (cayleyMat K n) *
        doubledGram P.gram * cayleyMat K n) * siegelUpper σ P C) * cayleyInv K n := by
            simp only [siegelElem, conjTrans_mul, Matrix.mul_assoc]
    rw [IsUnitary, h1, conjTrans_cayleyMat_doubledGram, hupper_split, ←
      conjTrans_cayleyMat_doubledGram σ P.gram]
    simp only [← Matrix.mul_assoc]
    rw [hct, Matrix.one_mul, Matrix.mul_assoc, hCCi, Matrix.mul_one]
  have hact : ∀ v : n → K, siegelElem σ P C *ᵥ antiInj K n v = antiInj K n (C.levi *ᵥ v) := fun v
      => by
    have hc : ∀ u : n → K, cayleyMat K n *ᵥ Sum.elim u 0 = antiInj K n u := fun u => by
      simp [cayleyMat, fromBlocks_mulVec, neg_mulVec, one_mulVec, antiInj]
    have hci : cayleyInv K n *ᵥ antiInj K n v = Sum.elim v 0 := by
      rw [← hc v, mulVec_mulVec, hCiC, one_mulVec]
    rw [siegelElem, ← mulVec_mulVec, hci, ← mulVec_mulVec]
    simpa [siegelUpper, fromBlocks_mulVec] using hc (C.levi *ᵥ v)
  have hstab : IsSiegelStab (siegelElem σ P C) := by
    rintro _ ⟨v, rfl⟩
    exact hact v ▸ ⟨C.levi *ᵥ v, rfl⟩
  refine ⟨⟨hunit, hstab⟩, Matrix.ext fun i j => ?_⟩
  have hv := congrFun (hact (Pi.single j 1)) (Sum.inl i)
  rw [mulVec_antiInj_of_isSiegelStab hstab (Pi.single j 1)] at hv
  change (leviBlock (siegelElem σ P C) *ᵥ Pi.single j 1) i = (C.levi *ᵥ Pi.single j 1) i at hv
  rwa [mulVec_single_one, mulVec_single_one] at hv
end SiegelCayley
/-- Concrete rank-2 Levi-unipotent coordinate ground producer over $\mathbb{Q}$. -/
def coordRank2 : SiegelCoord (Fin 2) ℚ :=
  ⟨Matrix.of ![![2, 1], ![1, 1]], Matrix.of ![![1, -1], ![-1, 2]], Matrix.of ![![0, 3], ![-3, 0]]⟩
/-- Concrete rank-2 complex Levi-unipotent coordinate ground producer over $\mathbb{C}$. -/
def coordHerm2 : SiegelCoord (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, Complex.I], ![0, 1]], Matrix.of ![![1, -Complex.I], ![0, 1]], Matrix.of
    ![![Complex.I, 2], ![-2, Complex.I]]⟩
/-- Ground verification for `coordRank2` over $\mathbb{Q}$. -/
theorem isSiegelCoord_coordRank2 : IsSiegelCoord (RingHom.id ℚ) coordRank2 ∧ SiegelCoord.levi
    coordRank2 ≠ SiegelCoord.invLevi coordRank2 ∧ SiegelCoord.levi coordRank2 ≠ SiegelCoord.skew
    coordRank2 ∧ IsSiegelElem (RingHom.id ℚ) (GramPair.gram gramRank2) (siegelElem (RingHom.id ℚ)
    gramRank2 coordRank2) := by
  have hm : coordRank2.levi * coordRank2.invLevi = 1 := mat_fin2_all
    (by norm_num [coordRank2, Matrix.mul_apply, Fin.sum_univ_two])
  have hC : IsSiegelCoord (RingHom.id ℚ) coordRank2 := ⟨hm, mul_eq_one_symm hm, mat_fin2_all
    (by norm_num [coordRank2, conjTrans_apply]) ⟩
  refine ⟨hC, fun h => ?_, fun h => ?_, (isSiegelElem_siegelElem isInvolutive_id_and_complex.1
    isHermGram_gramRank2.2.2 hC).1⟩
  · exact absurd (congrFun (congrFun h 0) 0) (by norm_num [coordRank2])
  · exact absurd (congrFun (congrFun h 0) 0) (by norm_num [coordRank2])
/-- Ground verification for `coordHerm2` over $(\mathbb{C}, \overline{\,\cdot\,})$. -/
theorem isSiegelCoord_coordHerm2 : IsSiegelCoord (starRingEnd ℂ) coordHerm2 ∧ SiegelCoord.levi
    coordHerm2 ≠ SiegelCoord.invLevi coordHerm2 ∧ SiegelCoord.levi coordHerm2 ≠ SiegelCoord.skew
    coordHerm2 ∧ IsSiegelElem (starRingEnd ℂ) (GramPair.gram gramHerm2) (siegelElem (starRingEnd ℂ)
    gramHerm2 coordHerm2) := by
  have hm : coordHerm2.levi * coordHerm2.invLevi = 1 := mat_fin2_all
    (by simp [coordHerm2, Matrix.mul_apply, Fin.sum_univ_two])
  have hC : IsSiegelCoord (starRingEnd ℂ) coordHerm2 := ⟨hm, mul_eq_one_symm hm, mat_fin2_all
    (by simp [coordHerm2, map_ofNat]) ⟩
  refine ⟨hC, fun h => ?_, fun h => ?_, (isSiegelElem_siegelElem (isInvolutive_id_and_complex (E :=
    ℂ)).2 isHermGram_gramHerm2.2.2 hC).1⟩
  · exact absurd (congrArg Complex.im (congrFun (congrFun h 0) 1)) (by norm_num [coordHerm2])
  · exact absurd (congrArg Complex.re (congrFun (congrFun h 0) 0)) (by norm_num [coordHerm2])
/-- Non-unitary $V^\nabla$-stabilizing block perturbation on `Fin 2 ⊕ Fin 2` over $\mathbb{Q}$. -/
def nonSkewMat2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  fromBlocks (Matrix.of ![![2, 0], ![0, 2]]) (Matrix.of ![![1, 0], ![0, 1]]) 0 (Matrix.of ![![1, 0],
    ![0, 1]])
/-- Coordinate-swap orthogonal matrix on `Fin 2` over $\mathbb{Q}$. -/
def swapMat2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0]]
/-- Perturbation sharpness: neither `nonSkewMat2` nor `diagEmbed swapMat2 1` lies in $P_4$. -/
theorem siegel_perturbation_sharpness : IsSiegelStab nonSkewMat2 ∧ ¬ IsUnitary (RingHom.id ℚ)
    (doubledGram (1 : Matrix (Fin 2) (Fin 2) ℚ)) nonSkewMat2 ∧ IsUnitary (RingHom.id ℚ) (doubledGram
    (1 : Matrix (Fin 2) (Fin 2) ℚ)) (diagEmbed swapMat2 1) ∧ ¬ IsSiegelStab (diagEmbed swapMat2 1)
    := by
  refine ⟨(isSiegelStab_fromBlocks_iff _ _ _ _).mpr (mat_fin2_all (by norm_num)), fun hU => ?_,
    (isUnitary_diagEmbed_iff _ _ _ _).mpr ⟨mat_fin2_all (by norm_num [swapMat2, conjTrans_apply,
      Matrix.mul_apply, Fin.sum_univ_two]), (isUnitary_neg_iff _ _ _).mpr (isUnitary_one _ 1)⟩,
    fun hS => ?_⟩
  · exact absurd (congrFun (congrFun hU (Sum.inl 0)) (Sum.inl 0)) (by norm_num [nonSkewMat2,
      doubledGram, fromBlocks_multiply, conjTrans_apply, Matrix.mul_apply, Fin.sum_univ_two])
  · exact absurd (congrFun (congrFun ((isSiegelStab_diagEmbed_iff _ _).mp hS) 0) 0)
      (by norm_num [swapMat2])

/-! ### 4. Garrett-Shimura-Li Orbit Rank Invariant and Boundary Unipotent Stabilizers -/
section OrbitClassification
variable {K : Type*} [Field K]
/-- Pulled-back isotropic flag submodule $L(\gamma) = \gamma^{-1}(V^\nabla) \le K^{n \oplus n}$. -/
def orbitSub {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Submodule K (Fin n ⊕ Fin n →
  K) := (antiSub K (Fin n)).comap (mulVecLin γ)
/-- First-factor isotropic kernel $X_1(\gamma) = \pi_1(L(\gamma) \cap (V \oplus 0))$. -/
def leftKer {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Submodule K (Fin n → K) :=
  (orbitSub γ ⊓ inlSub K (Fin n)).map (projLeft K (Fin n))
/-- Second-factor isotropic kernel $X_2(\gamma) = \pi_2(L(\gamma) \cap (0 \oplus (-V)))$. -/
def rightKer {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Submodule K (Fin n → K) :=
  (orbitSub γ ⊓ inrSub K (Fin n)).map (projRight K (Fin n))
private theorem mem_leftKer_iff {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (u : Fin n →
    K) : u ∈ leftKer γ ↔ Sum.elim u (0 : Fin n → K) ∈ orbitSub γ := by
  refine ⟨?_, fun hu => ⟨Sum.elim u 0, ⟨hu, rfl⟩, rfl⟩⟩
  rintro ⟨w, ⟨hw, hwr⟩, rfl⟩
  rwa [show Sum.elim (projLeft K (Fin n) w) (0 : Fin n → K) = w from (hwr : projRight K (Fin n) w =
    0) ▸ sum_elim_projLeft_projRight w]
private theorem mem_rightKer_iff {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (v : Fin n →
    K) : v ∈ rightKer γ ↔ Sum.elim (0 : Fin n → K) v ∈ orbitSub γ := by
  refine ⟨?_, fun hv => ⟨Sum.elim 0 v, ⟨hv, rfl⟩, rfl⟩⟩
  rintro ⟨w, ⟨hw, hwl⟩, rfl⟩
  rwa [show Sum.elim (0 : Fin n → K) (projRight K (Fin n) w) = w from (hwl : projLeft K (Fin n) w =
    0) ▸ sum_elim_projLeft_projRight w]
/-- Garrett-Shimura-Li coupling rank $r(\gamma) = \dim_K \pi_1(\gamma^{-1}(V^\nabla))$. -/
noncomputable def orbitRank {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : ℕ :=
  Module.finrank K ↥((orbitSub γ).map (projLeft K (Fin n)))
/-- Isotropic transverse defect $d(\gamma)$ of $\gamma^{-1}(V^\nabla)$ along $0 \oplus (-V)$. -/
noncomputable def orbitDefect {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : ℕ :=
  Module.finrank K ↥(orbitSub γ ⊓ inrSub K (Fin n))
/-- Upper bound `orbitRank γ ≤ n` for every matrix $\gamma$. -/
theorem orbitRank_le {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : orbitRank γ ≤ n :=
  (Submodule.finrank_le ((orbitSub γ).map (projLeft K (Fin n)))).trans_eq (Module.finrank_fin_fun K)
/-- Both `leftKer γ` and `rightKer γ` are totally isotropic subspaces of $(K^n, J)$. -/
theorem isIsotropic_leftKer_and_rightKer {n : ℕ} {σ : K →+* K} {J : Matrix (Fin n) (Fin n) K} {γ :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hγ : IsUnitary σ (doubledGram J) γ) : IsIsotropic σ J
    (leftKer γ) ∧ IsIsotropic σ J (rightKer γ) := by
  have hiso_orb : IsIsotropic σ (doubledGram J) (orbitSub γ) := fun x hx y hy =>
    (hermPair_mulVec_of_isUnitary hγ x y).symm.trans ((isIsotropic_diagSub_and_antiSub σ J).2 (γ *ᵥ
    x) hx (γ *ᵥ y) hy)
  have hz : hermPair σ J (0 : Fin n → K) 0 = 0 := by simp [hermPair]
  refine ⟨fun u hu v hv => ?_, fun u hu v hv => ?_⟩
  · have h0 := hiso_orb _ ((mem_leftKer_iff γ u).mp hu) _ ((mem_leftKer_iff γ v).mp hv)
    rwa [hermPair_doubledGram, hz, sub_zero] at h0
  · have h0 := hiso_orb _ ((mem_rightKer_iff γ u).mp hu) _ ((mem_rightKer_iff γ v).mp hv)
    rwa [hermPair_doubledGram, hz, zero_sub, neg_eq_zero] at h0
private noncomputable def orbitSubEquiv {n : ℕ} {γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hγ :
    IsUnit γ.det) : (Fin n → K) ≃ₗ[K] orbitSub γ :=
  LinearEquiv.ofLinearMap
    { toFun := fun v => ⟨γ⁻¹ *ᵥ antiInj K (Fin n) v, by
        change γ *ᵥ (γ⁻¹ *ᵥ antiInj K (Fin n) v) ∈ antiSub K (Fin n)
        rw [mulVec_mulVec, mul_nonsing_inv γ hγ, one_mulVec]
        exact ⟨v, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (by simp [mulVec_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [mulVec_smul]) }
    { toFun := fun w => projLeft K (Fin n) (γ *ᵥ w.1)
      map_add' := fun _ _ => by simp [mulVec_add]
      map_smul' := fun _ _ => by simp [mulVec_smul] }
    (LinearMap.ext fun w => Subtype.ext <| by
      rcases w.2 with ⟨v, hv⟩
      have hgw : γ *ᵥ w.1 = antiInj K (Fin n) v := hv.symm
      have hproj : projLeft K (Fin n) (γ *ᵥ w.1) = v := hgw ▸ rfl
      change γ⁻¹ *ᵥ antiInj K (Fin n) (projLeft K (Fin n) (γ *ᵥ w.1)) = w.1
      rw [hproj, ← hgw, mulVec_mulVec, nonsing_inv_mul γ hγ, one_mulVec])
    (LinearMap.ext fun v => by
      change projLeft K (Fin n) (γ *ᵥ (γ⁻¹ *ᵥ antiInj K (Fin n) v)) = v
      rw [mulVec_mulVec, mul_nonsing_inv γ hγ, one_mulVec]
      rfl)
/-- Rank-nullity identity `orbitRank γ + orbitDefect γ = n` and guarded subtraction formula. -/
theorem orbitRank_add_orbitDefect {n : ℕ} {γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hγ :
    IsUnit γ.det) (hr : orbitRank γ ≤ n) : orbitRank γ + orbitDefect γ = n ∧ orbitDefect γ = n -
    orbitRank γ := by
  let f : orbitSub γ →ₗ[K] (Fin n → K) := (projLeft K (Fin n)).domRestrict (orbitSub γ)
  let e : LinearMap.ker f ≃ₗ[K] ↥(orbitSub γ ⊓ inrSub K (Fin n)) :=
    LinearEquiv.ofLinearMap
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
  have hrn : orbitRank γ + orbitDefect γ = n := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rwa [show LinearMap.range f = (orbitSub γ).map (projLeft K (Fin n)) from Submodule.ext fun _ =>
      by simp [f], e.finrank_eq, ← (orbitSubEquiv hγ).finrank_eq, Module.finrank_fin_fun K] at h
  have _ := hr
  exact ⟨hrn, by omega⟩
/-- Left `siegelSub`-invariance of `orbitSub`, `orbitRank`, and `orbitDefect`. -/
theorem orbitRank_siegel_mul {n : ℕ} {p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hp_det : IsUnit
    p.det) (hp : IsSiegelStab p) (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : orbitSub (p * γ) =
    orbitSub γ ∧ orbitRank (p * γ) = orbitRank γ ∧ orbitDefect (p * γ) = orbitDefect γ := by
  have hp_inv : IsSiegelStab p⁻¹ := (isUnit_det_leviBlock_and_inv_stab hp_det hp).2
  have hsub : orbitSub (p * γ) = orbitSub γ := Submodule.ext fun w => by
    change (p * γ) *ᵥ w ∈ antiSub K (Fin n) ↔ γ *ᵥ w ∈ antiSub K (Fin n)
    rw [← mulVec_mulVec]
    refine ⟨fun hpw => ?_, fun hgw => hp (γ *ᵥ w) hgw⟩
    have hpinv := hp_inv (p *ᵥ (γ *ᵥ w)) hpw
    rwa [mulVec_mulVec, nonsing_inv_mul p hp_det, one_mulVec] at hpinv
  exact ⟨hsub, congrArg (fun S : Submodule K _ => Module.finrank K ↥(S.map (projLeft K (Fin n))))
    hsub, congrArg (fun S : Submodule K _ => Module.finrank K ↥(S ⊓ inrSub K (Fin n))) hsub⟩
/-- Right $\iota(\mathrm{GL}_n(K) \times \mathrm{GL}_n(K))$-invariance of `orbitRank`. -/
private theorem orbitRank_mul_diagEmbed_le {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    {g₁ : Matrix (Fin n) (Fin n) K} (hg₁ : IsUnit g₁.det) (g₂ : Matrix (Fin n) (Fin n) K) :
    orbitRank (γ * diagEmbed g₁ g₂) ≤ orbitRank γ := by
  have hsub : (orbitSub (γ * diagEmbed g₁ g₂)).map (projLeft K (Fin n)) ≤ ((orbitSub γ).map
      (projLeft K (Fin n))).map (mulVecLin g₁⁻¹) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨g₁ *ᵥ projLeft K (Fin n) w, ⟨diagEmbed g₁ g₂ *ᵥ w, ?_, ?_⟩, ?_⟩
    · change γ *ᵥ (diagEmbed g₁ g₂ *ᵥ w) ∈ antiSub K (Fin n)
      rwa [mulVec_mulVec]
    · nth_rw 1 [← sum_elim_projLeft_projRight w]
      simp [diagEmbed, fromBlocks_mulVec, projLeft]
    · change g₁⁻¹ *ᵥ (g₁ *ᵥ projLeft K (Fin n) w) = projLeft K (Fin n) w
      rw [mulVec_mulVec, nonsing_inv_mul g₁ hg₁, one_mulVec]
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
theorem orbitRank_mul_diagEmbed {n : ℕ} (γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) {g₁ g₂ :
    Matrix (Fin n) (Fin n) K} (hg₁ : IsUnit g₁.det) (hg₂ : IsUnit g₂.det) : orbitRank (γ * diagEmbed
    g₁ g₂) = orbitRank γ := by
  have hg₁i : IsUnit g₁⁻¹.det := isUnit_iff_exists_inv.mpr
    ⟨g₁.det, by rw [← Matrix.det_mul, nonsing_inv_mul g₁ hg₁, Matrix.det_one]⟩
  refine le_antisymm (orbitRank_mul_diagEmbed_le γ hg₁ g₂) ?_
  have hle := orbitRank_mul_diagEmbed_le (γ * diagEmbed g₁ g₂) hg₁i g₂⁻¹
  rwa [Matrix.mul_assoc, ← diagEmbed_mul, mul_nonsing_inv g₁ hg₁, mul_nonsing_inv g₂ hg₂,
    diagEmbed_one, Matrix.mul_one] at hle
/-- The identity matrix lies in the open regular cell `orbitRank 1 = n`. -/
@[scoped simp] theorem orbitRank_one (n : ℕ) : orbitRank (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
    K) = n := by
  have htop : (orbitSub (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).map (projLeft K (Fin n)) =
      ⊤ := eq_top_iff.mpr fun u _ => ⟨antiInj K (Fin n) u, by simp [orbitSub, antiSub], rfl⟩
  rw [orbitRank, htop, finrank_top, Module.finrank_fin_fun K]
/-- Open Dense Regular Cell Theorem ($r = n$): `orbitRank γ = n` characterizes the main coset. -/
theorem orbitRank_eq_iff_main_doubleCoset {n : ℕ} {σ : K →+* K} {J : Matrix (Fin n) (Fin n) K} (hJ :
    IsUnit J.det) {γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hγ : IsUnitary σ (doubledGram J)
    γ) : orbitRank γ = n ↔ ∃ p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K, IsSiegelElem σ J p ∧ ∃ g₁
    g₂ : Matrix (Fin n) (Fin n) K, IsUnitary σ J g₁ ∧ IsUnitary σ (-J) g₂ ∧ γ = p * diagEmbed g₁ g₂
    := by
  have hJ2 : IsUnit (doubledGram J).det := (doubledGram_det_and_herm σ J).2.2 hJ
  have hγ_det : IsUnit γ.det := (isUnit_det_of_isUnitary hJ2 hγ).2.1
  refine ⟨fun hr => ?_, ?_⟩
  · have hdef0 : Module.finrank K ↥(orbitSub γ ⊓ inrSub K (Fin n)) = 0 := by
      have hsum := (orbitRank_add_orbitDefect hγ_det (orbitRank_le _)).1
      unfold orbitDefect at hsum
      omega
    have hker_bot : orbitSub γ ⊓ inrSub K (Fin n) = ⊥ := Submodule.finrank_eq_zero.mp hdef0
    have hmap_top : (orbitSub γ).map (projLeft K (Fin n)) = ⊤ := Submodule.eq_top_of_finrank_eq
      (hr.trans (Module.finrank_fin_fun K).symm)
    let f : orbitSub γ →ₗ[K] (Fin n → K) := (projLeft K (Fin n)).domRestrict (orbitSub γ)
    have hbij : Function.Bijective f := ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hmem : x.1 ∈ orbitSub γ ⊓ inrSub K (Fin n) := ⟨x.2, hx⟩
      rw [hker_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem, fun u => by
        rcases (hmap_top ▸ Submodule.mem_top : u ∈ (orbitSub γ).map (projLeft K (Fin n))) with
          ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩⟩
    let ψ : (Fin n → K) ≃ₗ[K] orbitSub γ := (LinearEquiv.ofBijective f hbij).symm
    let g₀ : Matrix (Fin n) (Fin n) K := Matrix.toLin'.symm (-(projRight K (Fin n)).comp ((orbitSub
      γ).subtype.comp ψ.toLinearMap))
    have hdm : ∀ u : Fin n → K, diagEmbed (1 : Matrix (Fin n) (Fin n) K) g₀ *ᵥ antiInj K (Fin n) u =
        Sum.elim u (-(g₀ *ᵥ u)) := fun u => by
      simp [diagEmbed, antiInj, fromBlocks_mulVec, mulVec_neg]
    have hψ_proj : ∀ u : Fin n → K, projLeft K (Fin n) (ψ u).1 = u := fun u =>
      (LinearEquiv.ofBijective f hbij).apply_symm_apply u
    have hψ_eq : ∀ u : Fin n → K, (ψ u).1 = diagEmbed 1 g₀ *ᵥ antiInj K (Fin n) u := fun u => by
      have hmv : g₀ *ᵥ u = -projRight K (Fin n) (ψ u).1 := by
        change Matrix.toLin' g₀ u = _
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [← sum_elim_projLeft_projRight (ψ u).1, hψ_proj u, hdm u, hmv, neg_neg]
    have hg₀_u : IsUnitary σ J g₀ := Matrix.ext fun i j => by
      have hiso : hermPair σ (doubledGram J) (ψ (Pi.single i 1)).1 (ψ (Pi.single j 1)).1 = 0 :=
        (hermPair_mulVec_of_isUnitary hγ _ _).symm.trans ((isIsotropic_diagSub_and_antiSub σ J).2 _
        (ψ (Pi.single i 1)).2 _ (ψ (Pi.single j 1)).2)
      rw [hψ_eq, hψ_eq, hdm, hdm, hermPair_doubledGram, hermPair_neg_neg, hermPair_mulVec_mat,
        hermPair_single, hermPair_single] at hiso
      exact (sub_eq_zero.mp hiso).symm
    refine ⟨γ * diagEmbed 1 g₀, ⟨isUnitary_mul hγ ((isUnitary_diagEmbed_iff σ J 1 g₀).mpr
      ⟨isUnitary_one σ J, (isUnitary_neg_iff σ J g₀).mpr hg₀_u⟩), ?_⟩, 1, g₀⁻¹, isUnitary_one σ J,
      (isUnitary_neg_iff σ J g₀⁻¹).mpr (isUnit_det_of_isUnitary hJ hg₀_u).2.2, ?_⟩
    · rintro _ ⟨u, rfl⟩
      rw [← mulVec_mulVec, ← hψ_eq u]
      exact (ψ u).2
    · simp only [Matrix.mul_assoc, ← diagEmbed_mul, Matrix.mul_one, mul_nonsing_inv g₀
        (isUnit_det_of_isUnitary hJ hg₀_u).2.1, diagEmbed_one]
  · rintro ⟨p, hp, g₁, g₂, hg₁, hg₂, rfl⟩
    rw [(orbitRank_siegel_mul (isUnit_det_of_isUnitary hJ2 hp.1).2.1 hp.2 (diagEmbed g₁ g₂)).2.1, ←
      Matrix.one_mul (diagEmbed g₁ g₂), orbitRank_mul_diagEmbed 1 (isUnit_det_of_isUnitary hJ
      hg₁).2.1 (isUnit_det_of_isUnitary hJ ((isUnitary_neg_iff σ J g₂).mp hg₂)).2.1, orbitRank_one]
/-- Coset stabilizer subgroup of $\gamma \in \mathrm{U}(J_{2n})$. -/
noncomputable def orbitStab {n : ℕ} (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) (γ : unitarySub σ
    (doubledGram J)) : Subgroup (unitarySub σ J × unitarySub σ (-J)) :=
  (siegelSub σ J).comap ((MulAut.conj γ.1).toMonoidHom.comp ((unitarySub σ (doubledGram
    J)).subtype.comp (doublingHom σ J)))
/-- Diagonal unitary subgroup $\mathrm{U}(J)^\Delta \le \mathrm{U}(J) \times \mathrm{U}(-J)$. -/
def diagUnitary {n : ℕ} (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) : Subgroup (unitarySub σ J ×
    unitarySub σ (-J)) where
  carrier := {q | q.1.1 = q.2.1}
  one_mem' := rfl
  mul_mem' {_ _} ha hb := congrArg₂ (· * ·) ha hb
  inv_mem' {_} ha := congrArg Inv.inv ha
/-- Main-Cell Stabilizer Theorem ($r = n$): `orbitStab σ J 1 = diagUnitary σ J`. -/
theorem orbitStab_one_eq_diagUnitary {n : ℕ} (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) :
    orbitStab σ J 1 = diagUnitary σ J := Subgroup.ext fun q => by
  change IsSiegelElem σ J ((1 * (doublingHom σ J q).1 * 1⁻¹).val) ↔ q.1.1 = q.2.1
  simp only [one_mul, inv_one, mul_one]
  exact (isSiegelElem_diagEmbed_iff σ J q.1.1.val q.2.1.val).trans ⟨fun ⟨_, h⟩ => Units.ext h, fun h
    => ⟨q.1.2, congrArg Units.val h⟩⟩
/-- Eichler-Siegel rank-one transvection matrix $I_n + \tau z (z^\dagger J)$ on $E^n$. -/
def eichlerMat {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [CommRing E] (σ : E →+* E) (J :
    Matrix n n E) (τ : E) (z : n → E) : Matrix n n E :=
  1 + Matrix.of fun i j => τ * z i * (starVec σ z ᵥ* J) j
/-- Vector action of `eichlerMat`: $u_{\tau, z}(x) = x + (\tau \langle z, x \rangle_J) z$. -/
theorem eichlerMat_mulVec {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [CommRing E] (σ : E
    →+* E) (J : Matrix n n E) (τ : E) (z x : n → E) : eichlerMat σ J τ z *ᵥ x = x + (τ * hermPair σ
    J z x) • z := by
  have hdp : dotProduct (starVec σ z ᵥ* J) x = hermPair σ J z x := (dotProduct_mulVec (starVec σ z)
    J x).symm
  rw [eichlerMat, add_mulVec, one_mulVec, ← hdp]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)
/-- `eichlerMat` at parameter $\tau = 0$ is the identity matrix. -/
@[scoped simp] theorem eichlerMat_zero {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [CommRing
    E] (σ : E →+* E) (J : Matrix n n E) (z : n → E) : eichlerMat σ J 0 z = 1 :=
  Matrix.ext fun _ _ => by simp [eichlerMat]
/-- Additive law and unipotency $(u - 1)^2 = 0$ of `eichlerMat` for isotropic $z$. -/
theorem eichlerMat_mul_and_unipotent {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [CommRing
    E] (σ : E →+* E) (J : Matrix n n E) {z : n → E} (hz : hermPair σ J z z = 0) (τ₁ τ₂ : E) :
    eichlerMat σ J τ₁ z * eichlerMat σ J τ₂ z = eichlerMat σ J (τ₁ + τ₂) z ∧ (eichlerMat σ J τ₁ z -
    1) * (eichlerMat σ J τ₁ z - 1) = 0 := by
  have hzs : ∀ c : E, hermPair σ J z (c • z) = 0 := fun c => by
    simp [hermPair, mulVec_smul, dotProduct_smul, show dotProduct (starVec σ z) (J *ᵥ z) = 0 from
      hz]
  refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · rw [← mulVec_single_one (_ * _) i j, ← mulVec_single_one (eichlerMat _ _ _ _) i j, ←
      mulVec_mulVec, eichlerMat_mulVec, eichlerMat_mulVec, eichlerMat_mulVec]
    have hlin : hermPair σ J z (Pi.single j 1 + (τ₂ * hermPair σ J z (Pi.single j 1)) • z) =
        hermPair σ J z (Pi.single j 1) := by
      have ha : hermPair σ J z (Pi.single j 1 + (τ₂ * hermPair σ J z (Pi.single j 1)) • z) =
          hermPair σ J z (Pi.single j 1) + hermPair σ J z ((τ₂ * hermPair σ J z (Pi.single j 1)) •
          z) := by simp only [hermPair, mulVec_add, dotProduct_add]
      rw [ha, hzs, add_zero]
    rw [hlin]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [← mulVec_single_one (_ * _) i j, ← mulVec_mulVec, sub_mulVec, one_mulVec, eichlerMat_mulVec,
      add_sub_cancel_left, sub_mulVec, one_mulVec, eichlerMat_mulVec, add_sub_cancel_left, hzs]
    simp
/-- `eichlerMat` is unitary when $\sigma$ is involutive, $J^\dagger = J$, and $\sigma(\tau) =
-\tau$. -/
theorem isUnitary_eichlerMat {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [CommRing E] {σ : E
    →+* E} (hσ : IsInvolutive σ) {J : Matrix n n E} (hJ : IsHermitian σ J) {z : n → E} (hz :
    hermPair σ J z z = 0) {τ : E} (hτ : σ τ = -τ) : IsUnitary σ J (eichlerMat σ J τ z) := by
  have hst : ∀ (c : E) (u v : n → E), starVec σ (u + c • v) = starVec σ u + σ c • starVec σ v :=
    fun _ _ _ => funext fun _ => by simp [starVec]
  ext i j
  rw [← hermPair_single σ (_ * J * _) i j, ← hermPair_mulVec_mat, ← hermPair_single σ J i j,
    eichlerMat_mulVec, eichlerMat_mulVec]
  have h1 : hermPair σ J (Pi.single i 1 + (τ * hermPair σ J z (Pi.single i 1)) • z) (Pi.single j 1 +
      (τ * hermPair σ J z (Pi.single j 1)) • z) = hermPair σ J (Pi.single i 1) (Pi.single j 1) + τ *
      hermPair σ J z (Pi.single j 1) * hermPair σ J (Pi.single i 1) z + σ (τ * hermPair σ J z
      (Pi.single i 1)) * hermPair σ J z (Pi.single j 1) + σ (τ * hermPair σ J z (Pi.single i 1)) *
      (τ * hermPair σ J z (Pi.single j 1)) * hermPair σ J z z := by
    simp only [hermPair, hst, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [h1, hz, mul_zero, add_zero, map_mul, hτ, ← hermPair_symm hσ hJ z (Pi.single i 1)]
  ring
/-- Nontriviality of `eichlerMat` over `[Field K]` when $\tau \neq 0$ and $z \neq 0$. -/
theorem eichlerMat_ne_one {n : Type*} [Fintype n] [DecidableEq n] {σ : K →+* K} (hσ : IsInvolutive
    σ) {J : Matrix n n K} (hJ : IsUnit J.det) {τ : K} (hτ : τ ≠ 0) {z : n → K} (hz : z ≠ 0) :
    eichlerMat σ J τ z ≠ 1 := by
  rcases Function.ne_iff.mp hz with ⟨i₀, hi₀⟩
  have hvm : starVec σ z ᵥ* J ≠ 0 := fun h0 => hi₀ <| isInvolutive_injective hσ <| by
    have hst : starVec σ z = 0 := by
      rw [← vecMul_one (starVec σ z), ← mul_nonsing_inv J hJ, ← vecMul_vecMul, h0, zero_vecMul]
    simpa [starVec] using congrFun hst i₀
  rcases Function.ne_iff.mp hvm with ⟨j₀, hj₀⟩
  intro hEq
  have hentry : (eichlerMat σ J τ z - 1) i₀ j₀ = 0 := by rw [hEq, sub_self, Matrix.zero_apply]
  have hval : (eichlerMat σ J τ z - 1) i₀ j₀ = τ * z i₀ * (starVec σ z ᵥ* J) j₀ := by
    simp [eichlerMat]
  exact mul_ne_zero (mul_ne_zero hτ hi₀) hj₀ (hval ▸ hentry)
/-- Concrete Eichler-Siegel unipotent subgroup $N_z \le \mathrm{U}(J)$. -/
def eichlerSub {n : ℕ} {σ : K →+* K} (hσ : IsInvolutive σ) {J : Matrix (Fin n) (Fin n) K} (hJ_det :
    IsUnit J.det) (hJ_herm : IsHermitian σ J) {z : Fin n → K} (hz : hermPair σ J z z = 0) : Subgroup
    (unitarySub σ J) where
  carrier := {u | ∃ τ : K, σ τ = -τ ∧ u.1.val = eichlerMat σ J τ z}
  one_mem' := ⟨0, by simp, (eichlerMat_zero σ J z).symm⟩
  mul_mem' {a b} := fun ⟨τ₁, h₁, ha⟩ ⟨τ₂, h₂, hb⟩ => ⟨τ₁ + τ₂, by rw [map_add, h₁, h₂, neg_add],
    (show a.1.val * b.1.val = _ by rw [ha, hb, (eichlerMat_mul_and_unipotent σ J hz τ₁ τ₂).1])⟩
  inv_mem' {a} := fun ⟨τ, hτ, ha⟩ => by
    have hu : IsUnitary σ J (eichlerMat σ J (-τ) z) := isUnitary_eichlerMat hσ hJ_herm hz
      (by rw [map_neg, hτ, neg_neg])
    have hm : a * ⟨unitaryElem hJ_det _ hu, hu⟩ = 1 := Subtype.ext <| Units.ext <| by
      change a.1.val * eichlerMat σ J (-τ) z = 1
      rw [ha, (eichlerMat_mul_and_unipotent σ J hz τ (-τ)).1, add_neg_cancel, eichlerMat_zero]
    exact ⟨-τ, by rw [map_neg, hτ, neg_neg], (inv_eq_of_mul_eq_one_right hm) ▸ rfl⟩
/-- Every skew-trace scalar $\sigma(\tau) = -\tau$ lifts `eichlerMat` into `eichlerSub`. -/
theorem mem_eichlerSub_of_skew {n : ℕ} {σ : K →+* K} (hσ : IsInvolutive σ) {J : Matrix (Fin n) (Fin
  n) K} (hJ_det : IsUnit J.det) (hJ_herm : IsHermitian σ J) {z : Fin n → K} (hz : hermPair σ J z z =
  0) {τ : K} (hτ : σ τ = -τ) : (⟨unitaryElem hJ_det (eichlerMat σ J τ z) (isUnitary_eichlerMat hσ
  hJ_herm hz hτ), isUnitary_eichlerMat hσ hJ_herm hz hτ⟩ : unitarySub σ J) ∈ eichlerSub hσ hJ_det
  hJ_herm hz := ⟨τ, hτ, rfl⟩
/-- Boundary Unipotent Stabilizer Theorem ($0 \le r < n$): `eichlerSub` maps into `siegelUnip`. -/
theorem boundary_orbit_unipotent_stabilizer {n : ℕ} {σ : K →+* K} (hσ : IsInvolutive σ) (hη : ∃ η :
    K, σ η ≠ η) {J : Matrix (Fin n) (Fin n) K} (hJ_det : IsUnit J.det) (hJ_herm : IsHermitian σ J)
    {γ : GeneralLinearGroup (Fin n ⊕ Fin n) K} (hγ : γ ∈ unitarySub σ (doubledGram J)) (hr_le :
    orbitRank γ.val ≤ n) (hr_lt : orbitRank γ.val < n) : 1 ≤ n - orbitRank γ.val ∧ ∃ (z₀ : Fin n →
    K) (hz₀ : hermPair σ J z₀ z₀ = 0), z₀ ∈ leftKer γ.val ∧ eichlerSub hσ hJ_det hJ_herm hz₀ ≠ ⊥ ∧ ∀
    u ∈ eichlerSub hσ hJ_det hJ_herm hz₀, γ * (doublingHom σ J (u, 1)).1 * γ⁻¹ ∈ siegelUnip σ J
    := by
  have h1 : 1 ≤ n - orbitRank γ.val := by
    have _ := hr_le
    omega
  have hγ_det : IsUnit γ.val.det := gl_isUnit_det γ
  let R₁ : Submodule K (Fin n → K) := (orbitSub γ.val).map (projLeft K (Fin n))
  let B : (Fin n → K) →ₗ[K] Module.Dual K R₁ :=
    { toFun := fun v =>
        { toFun := fun r => dotProduct v (J *ᵥ r.1)
          map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
          map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker B) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B
    rw [Module.finrank_fin_fun K] at hrn
    have hrng : Module.finrank K (LinearMap.range B) ≤ orbitRank γ.val := (Submodule.finrank_le
      (LinearMap.range B)).trans_eq (Subspace.dual_finrank_eq (K := K) (V := R₁))
    omega
  have hker_ne : LinearMap.ker B ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  rcases (Submodule.ne_bot_iff _).mp hker_ne with ⟨v₀, hv₀_ker, hv₀_ne⟩
  let z₀ : Fin n → K := starVec σ v₀
  have hst_z₀ : starVec σ z₀ = v₀ := starVec_starVec hσ v₀
  have hz₀_ne : z₀ ≠ 0 := fun hz0 => hv₀_ne <| by
    rw [← hst_z₀, hz0]
    ext i
    simp [starVec]
  have hz₀_orth : ∀ w ∈ orbitSub γ.val, hermPair σ J z₀ (projLeft K (Fin n) w) = 0 := fun w hw => by
    have h0 : B v₀ = 0 := hv₀_ker
    have hBv : (B v₀) ⟨projLeft K (Fin n) w, w, hw, rfl⟩ = 0 := h0 ▸ rfl
    simpa [B, hermPair, hst_z₀] using hBv
  have hz₀_left : z₀ ∈ leftKer γ.val := by
    rw [mem_leftKer_iff]
    change γ.val *ᵥ Sum.elim z₀ (0 : Fin n → K) ∈ antiSub K (Fin n)
    rw [mem_antiSub_iff_forall_orth σ hJ_det]
    intro v
    have hw : γ.val⁻¹ *ᵥ antiInj K (Fin n) v ∈ orbitSub γ.val := by
      change γ.val *ᵥ (γ.val⁻¹ *ᵥ antiInj K (Fin n) v) ∈ antiSub K (Fin n)
      rw [mulVec_mulVec, mul_nonsing_inv γ.val hγ_det, one_mulVec]
      exact ⟨v, rfl⟩
    have hv_eq : antiInj K (Fin n) v = γ.val *ᵥ (γ.val⁻¹ *ᵥ antiInj K (Fin n) v) := by
      rw [mulVec_mulVec, mul_nonsing_inv γ.val hγ_det, one_mulVec]
    rw [hv_eq, hermPair_mulVec_of_isUnitary hγ, ← sum_elim_projLeft_projRight (γ.val⁻¹ *ᵥ antiInj K
      (Fin n) v), hermPair_doubledGram]
    have hz0_r : hermPair σ J (projRight K (Fin n) (γ.val⁻¹ *ᵥ antiInj K (Fin n) v)) 0 = 0 := by
      simp [hermPair]
    rw [hz0_r, sub_zero, hermPair_symm hσ hJ_herm, hz₀_orth _ hw, map_zero]
  have hz₀_iso : hermPair σ J z₀ z₀ = 0 := (isIsotropic_leftKer_and_rightKer hγ).1 z₀ hz₀_left z₀
    hz₀_left
  rcases hη with ⟨η, hη_ne⟩
  have hτ₀ : σ (η - σ η) = -(η - σ η) := by
    rw [map_sub, hσ η]
    ring
  have hne : eichlerSub hσ hJ_det hJ_herm hz₀_iso ≠ ⊥ := fun hbot => by
    have hm := mem_eichlerSub_of_skew hσ hJ_det hJ_herm hz₀_iso hτ₀
    rw [hbot, Subgroup.mem_bot] at hm
    exact eichlerMat_ne_one hσ hJ_det (sub_ne_zero.mpr hη_ne.symm) hz₀_ne (congrArg (fun x :
      unitarySub σ J => x.1.val) hm)
  refine ⟨h1, z₀, hz₀_iso, hz₀_left, hne, ?_⟩
  rintro u ⟨τ, _, hu_eq⟩
  let P_gl : GeneralLinearGroup (Fin n ⊕ Fin n) K := γ * (doublingHom σ J (u, 1)).1 * γ⁻¹
  have hval_P : P_gl.val = γ.val * diagEmbed u.1.val 1 * γ.val⁻¹ := by
    change (γ.val * (doublingHom σ J (u, 1)).1.val) * (γ⁻¹ : GeneralLinearGroup _ K).val = _
    rw [gl_inv_val γ]
    rfl
  have hP_unit : IsUnitary σ (doubledGram J) P_gl.val := (unitarySub σ (doubledGram J)).mul_mem
    ((unitarySub σ (doubledGram J)).mul_mem hγ (doublingHom σ J (u, 1)).2) ((unitarySub σ
    (doubledGram J)).inv_mem hγ)
  have hfix : ∀ w ∈ antiSub K (Fin n), P_gl.val *ᵥ w = w := fun w hw => by
    let w' : Fin n ⊕ Fin n → K := γ.val⁻¹ *ᵥ w
    have hw' : w' ∈ orbitSub γ.val := by
      change γ.val *ᵥ (γ.val⁻¹ *ᵥ w) ∈ antiSub K (Fin n)
      rwa [mulVec_mulVec, mul_nonsing_inv γ.val hγ_det, one_mulVec]
    have hu_fix : diagEmbed u.1.val 1 *ᵥ w' = w' := by
      rw [← sum_elim_projLeft_projRight w', hu_eq]
      have he : eichlerMat σ J τ z₀ *ᵥ projLeft K (Fin n) w' = projLeft K (Fin n) w' := by
        rw [eichlerMat_mulVec, hz₀_orth w' hw', mul_zero, zero_smul, add_zero]
      simp [diagEmbed, fromBlocks_mulVec, he]
    rw [hval_P, ← mulVec_mulVec, ← mulVec_mulVec, hu_fix]
    change γ.val *ᵥ (γ.val⁻¹ *ᵥ w) = w
    rw [mulVec_mulVec, mul_nonsing_inv γ.val hγ_det, one_mulVec]
  have hP_stab : IsSiegelStab P_gl.val := fun w hw => (hfix w hw).symm ▸ hw
  have hP_levi : leviBlock P_gl.val = 1 := Matrix.ext fun i j => by
    have hv := congrFun (hfix (antiInj K (Fin n) (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩) (Sum.inl i)
    rw [mulVec_antiInj_of_isSiegelStab hP_stab (Pi.single j 1)] at hv
    change (leviBlock P_gl.val *ᵥ Pi.single j 1) i = (Pi.single j 1 : Fin n → K) i at hv
    rw [mulVec_single_one] at hv
    rcases eq_or_ne i j with rfl | hij
    · simpa using hv
    · simpa [hij, Ne.symm hij] using hv
  exact ⟨⟨hP_unit, hP_stab⟩, hP_levi⟩
end OrbitClassification

/-! ### 5. Orbital Unfolding, Doubling Zeta Integral, and Garrett-Shimura Pullback -/
/-- Bridge from left `siegelUnip`-invariance to boundary `eichlerSub`-invariance. -/
theorem siegel_section_boundary_unip_invariant {n : ℕ} {K V : Type*} [Field K] {σ : K →+* K} (hσ :
    IsInvolutive σ) (hη : ∃ η : K, σ η ≠ η) {J : Matrix (Fin n) (Fin n) K} (hJ_det : IsUnit J.det)
    (hJ_herm : IsHermitian σ J) {γ : GeneralLinearGroup (Fin n ⊕ Fin n) K} (hγ : γ ∈ unitarySub σ
    (doubledGram J)) (hr_le : orbitRank γ.val ≤ n) (hr_lt : orbitRank γ.val < n) {Φ :
    GeneralLinearGroup (Fin n ⊕ Fin n) K → V} (hΦ : ∀ p ∈ siegelUnip σ J, ∀ g, Φ (p * g) = Φ g) : ∃
    (z₀ : Fin n → K) (hz₀ : hermPair σ J z₀ z₀ = 0), eichlerSub hσ hJ_det hJ_herm hz₀ ≠ ⊥ ∧ ∀ u ∈
    eichlerSub hσ hJ_det hJ_herm hz₀, ∀ q : unitarySub σ J × unitarySub σ (-J), Φ (γ * (doublingHom
    σ J (u * q.1, q.2)).1) = Φ (γ * (doublingHom σ J q).1) := by
  rcases boundary_orbit_unipotent_stabilizer hσ hη hJ_det hJ_herm hγ hr_le hr_lt with
    ⟨_, z₀, hz₀, _, hne, hconj⟩
  refine ⟨z₀, hz₀, hne, fun u hu q => ?_⟩
  rw [show (u * q.1, q.2) = (u, (1 : unitarySub σ (-J))) * q from Prod.ext rfl (one_mul q.2).symm,
    map_mul, Subgroup.coe_mul, show γ * ((doublingHom σ J (u, 1)).1 * (doublingHom σ J q).1) =
      (γ * (doublingHom σ J (u, 1)).1 * γ⁻¹) * (γ * (doublingHom σ J q).1) by simp [mul_assoc],
    hΦ _ (hconj u hu)]
section PullbackUnfolding
variable {U R : Type*} [Group U]
/-- Left $\Gamma$-automorphy predicate on functions $f : U \to R$. -/
def IsAutoForm (Γ : Subgroup U) (f : U → R) : Prop := ∀ γ ∈ Γ, ∀ g : U, f (γ * g) = f g
/-- Diagonal left $\Gamma$-invariance $\Phi(\gamma g_1, \gamma g_2) = \Phi(g_1, g_2)$. -/
def IsDiagInv (Γ : Subgroup U) (Φ : U → U → R) : Prop :=
  ∀ γ ∈ Γ, ∀ g₁ g₂ : U, Φ (γ * g₁) (γ * g₂) = Φ g₁ g₂
/-- Left unipotent invariance $\Psi(u g_1, g_2) = \Psi(g_1, g_2)$ along $N \le U$. -/
def IsUnipInv (N : Subgroup U) (Ψ : U → U → R) : Prop := ∀ u ∈ N, ∀ g₁ g₂, Ψ (u * g₁) g₂ = Ψ g₁ g₂
/-- Constant term $\sum_{u \in N} f(u g)$ of $f : U \to R$ along $N \le U$. -/
def constTerm [AddCommMonoid R] (N : Subgroup U) [Fintype N] (f : U → R) (g : U) : R :=
  ∑ u : N, f ((u : U) * g)
/-- Cuspidality predicate asserting vanishing of `constTerm N f` at every $g \in U$. -/
def IsCuspForm [AddCommMonoid R] (N : Subgroup U) [Fintype N] (f : U → R) : Prop :=
  ∀ g : U, constTerm N f g = 0
/-- Main-cell ($r = n$) orbital Eisenstein sum $\sum_{\gamma \in \Gamma} \Phi(\gamma g_1, g_2)$. -/
def mainSeries [AddCommMonoid R] (Γ : Subgroup U) [Fintype Γ] (Φ : U → U → R) (g₁ g₂ : U) : R :=
  ∑ γ : Γ, Φ ((γ : U) * g₁) g₂
/-- Boundary ($0 \le r < n$) orbital Eisenstein sum over $S \subseteq \Gamma \times \Gamma$. -/
def orbitSeries [AddCommMonoid R] (S : Finset (U × U)) (Ψ : U → U → R) (g₁ g₂ : U) : R :=
  ∑ δ ∈ S, Ψ (δ.1 * g₁) (δ.2 * g₂)
/-- Full pulled-back Siegel Eisenstein decomposition $\sum_{r = 0}^n E_r(g_1, g_2)$. -/
def pullbackSum [AddCommMonoid R] (n : ℕ) (Γ : Subgroup U) [Fintype Γ] (S : ℕ → Finset (U × U)) (Ψ :
    ℕ → U → U → R) (Φ : U → U → R) (g₁ g₂ : U) : R :=
  ∑ r ∈ Finset.range (n + 1), if r < n then orbitSeries (S r) (Ψ r) g₁ g₂ else mainSeries Γ Φ g₁ g₂
/-- Left $\Gamma \times \Gamma$-automorphy of `mainSeries` when `IsDiagInv Γ Φ`. -/
theorem isAutoForm_mainSeries [AddCommMonoid R] {Γ : Subgroup U} [Fintype Γ] {Φ : U → U → R} (hΦ :
    IsDiagInv Γ Φ) : (∀ g₂ : U, IsAutoForm Γ fun g₁ => mainSeries Γ Φ g₁ g₂) ∧ (∀ g₁ : U, IsAutoForm
    Γ fun g₂ => mainSeries Γ Φ g₁ g₂) := by
  refine ⟨fun g₂ γ₀ hγ₀ g₁ => ?_, fun g₁ γ₀ hγ₀ g₂ => ?_⟩
  · change (∑ γ : Γ, Φ ((γ : U) * (γ₀ * g₁)) g₂) = ∑ γ : Γ, Φ ((γ : U) * g₁) g₂
    rw [← Equiv.sum_comp (Equiv.mulRight (⟨γ₀, hγ₀⟩ : Γ)) (fun γ : Γ => Φ ((γ : U) * g₁) g₂)]
    exact Finset.sum_congr rfl fun γ _ => by
      change Φ ((γ : U) * (γ₀ * g₁)) g₂ = Φ (((γ * ⟨γ₀, hγ₀⟩ : Γ) : U) * g₁) g₂
      rw [Subgroup.coe_mul, mul_assoc]
  · change (∑ γ : Γ, Φ ((γ : U) * g₁) (γ₀ * g₂)) = ∑ γ : Γ, Φ ((γ : U) * g₁) g₂
    rw [← Equiv.sum_comp (Equiv.mulLeft (⟨γ₀, hγ₀⟩ : Γ)) (fun γ : Γ => Φ ((γ : U) * g₁) (γ₀ * g₂))]
    exact Finset.sum_congr rfl fun γ _ => by
      change Φ (((⟨γ₀, hγ₀⟩ * γ : Γ) : U) * g₁) (γ₀ * g₂) = Φ ((γ : U) * g₁) g₂
      rw [Subgroup.coe_mul, mul_assoc, hΦ γ₀ hγ₀ ((γ : U) * g₁) g₂]
/-- Normalized quotient sum $|\Gamma|^{-1} \sum_{g \in U} F(g)$ on $\Gamma \backslash U$. -/
def quotAvg [Fintype U] [Field R] (Γ : Subgroup U) [Fintype Γ] (F : U → R) : R :=
  (Fintype.card Γ : R)⁻¹ * ∑ g : U, F g
/-- Double Petersson-type pairing on $(\Gamma \backslash U) \times (\Gamma \backslash U)$. -/
def doublePair [Fintype U] [Field R] [StarRing R] (Γ : Subgroup U) [Fintype Γ] (K : U → U → R) (f₁
  f₂ : U → R) : R := quotAvg Γ fun g₂ => quotAvg Γ fun g₁ => K g₁ g₂ * f₁ g₁ * star (f₂ g₂)
/-- Global/finite Piatetski-Shapiro-Rallis doubling zeta integral. -/
def zetaInt [Fintype U] [Field R] [StarRing R] (Γ : Subgroup U) [Fintype Γ] (Φ : U → U → R) (f₁ f₂ :
  U → R) : R := quotAvg Γ fun g₂ => ∑ g₁ : U, Φ g₁ g₂ * f₁ g₁ * star (f₂ g₂)
/-- Clearing the subgroup-order denominator in `quotAvg Γ F` over `[CharZero R]`. -/
theorem card_mul_quotAvg [Fintype U] [Field R] [CharZero R] (Γ : Subgroup U) [Fintype Γ]
    (F : U → R) : (Fintype.card Γ : R) * quotAvg Γ F = ∑ g : U, F g :=
  mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _
/-- Main-Cell Unfolding Theorem ($r = n$): `doublePair` on `mainSeries` equals `zetaInt`. -/
theorem doublePair_mainSeries_eq_zetaInt [Fintype U] [Field R] [CharZero R] [StarRing R] (Γ :
    Subgroup U) [Fintype Γ] (Φ : U → U → R) {f₁ : U → R} (hf₁ : IsAutoForm Γ f₁) (f₂ : U → R) :
    doublePair Γ (mainSeries Γ Φ) f₁ f₂ = zetaInt Γ Φ f₁ f₂ := by
  have hcard_ne : (Fintype.card Γ : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [doublePair, zetaInt, quotAvg]
  congr 1
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  have hinner : (∑ g₁ : U, mainSeries Γ Φ g₁ g₂ * f₁ g₁ * star (f₂ g₂)) = (Fintype.card Γ : R) * ∑
      g₁ : U, Φ g₁ g₂ * f₁ g₁ * star (f₂ g₂) := by
    simp only [mainSeries, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hshift : ∀ γ : Γ, (∑ x : U, Φ ((γ : U) * x) g₂ * f₁ x * star (f₂ g₂)) = ∑ g₁ : U, Φ g₁ g₂ *
        f₁ g₁ * star (f₂ g₂) := fun γ => by
      have hc : (∑ x : U, Φ ((γ : U) * x) g₂ * f₁ x * star (f₂ g₂)) = ∑ x : U, Φ ((γ : U) * x) g₂ *
          f₁ ((γ : U) * x) * star (f₂ g₂) :=
        Finset.sum_congr rfl fun x _ => by rw [hf₁ γ.1 γ.2 x]
      rw [hc]
      exact Equiv.sum_comp (Equiv.mulLeft (γ : U)) (fun g₁ : U => Φ g₁ g₂ * f₁ g₁ * star (f₂ g₂))
    simp_rw [hshift]
    simp
  rw [hinner, inv_mul_cancel_left₀ hcard_ne]
/-- Boundary Cuspidal Annihilation ($0 \le r < n$): `doublePair` vanishes on `orbitSeries`. -/
theorem doublePair_orbitSeries_eq_zero [Fintype U] [Field R] [CharZero R] [StarRing R] (Γ N :
    Subgroup U) [Fintype Γ] [Fintype N] {S : Finset (U × U)} (hS : ∀ δ ∈ S, δ.1 ∈ Γ ∧ δ.2 ∈ Γ) {Ψ :
    U → U → R} (hΨ : IsUnipInv N Ψ) {f₁ : U → R} (hf₁_auto : IsAutoForm Γ f₁) (hf₁_cusp : IsCuspForm
    N f₁) {f₂ : U → R} (hf₂_auto : IsAutoForm Γ f₂) : doublePair Γ (orbitSeries S Ψ) f₁ f₂ = 0 := by
  have hN_ne : (Fintype.card N : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hzero_g2 : ∀ g₂ : U, (∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁) = 0 := fun g₂ => by
    have hshift : ∀ u : N, (∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁) = ∑ g₁ : U, Ψ g₁ g₂ * f₁ ((u : U) * g₁) :=
      fun u => (Equiv.sum_comp (Equiv.mulLeft (u : U)) (fun g₁ : U => Ψ g₁ g₂ * f₁ g₁)).symm.trans
        (Finset.sum_congr rfl fun g₁ _ => by
          change Ψ ((u : U) * g₁) g₂ * f₁ ((u : U) * g₁) = _
          rw [hΨ u.1 u.2 g₁ g₂])
    have hconst : (∑ u : N, ∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁) =
        (Fintype.card N : R) * ∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁ := by simp
    have havg : (Fintype.card N : R) * (∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁) = 0 := by
      rw [← hconst, Finset.sum_congr rfl fun u _ => hshift u, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hcusp0 : ∀ g₁ : U, (∑ u : N, f₁ ((u : U) * g₁)) = 0 := hf₁_cusp
      simp [hcusp0]
    exact (mul_eq_zero.mp havg).resolve_left hN_ne
  have hd0 : (∑ g₂ : U, ∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁ * star (f₂ g₂)) = 0 :=
    Finset.sum_eq_zero fun g₂ _ => by rw [← Finset.sum_mul, hzero_g2 g₂, zero_mul]
  simp only [doublePair, quotAvg, orbitSeries, Finset.sum_mul]
  have hswap : (∑ g₂ : U, (Fintype.card Γ : R)⁻¹ * ∑ g₁ : U, ∑ δ ∈ S, Ψ (δ.1 * g₁) (δ.2 * g₂) * f₁
      g₁ * star (f₂ g₂)) = (Fintype.card Γ : R)⁻¹ * ∑ δ ∈ S, ∑ g₂ : U, ∑ g₁ : U, Ψ (δ.1 * g₁) (δ.2 *
      g₂) * f₁ g₁ * star (f₂ g₂) := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  rw [hswap]
  have hterm0 : ∀ δ ∈ S, (∑ g₂ : U, ∑ g₁ : U, Ψ (δ.1 * g₁) (δ.2 * g₂) * f₁ g₁ * star (f₂ g₂)) = 0 :=
    fun δ hδ => by
      rcases hS δ hδ with ⟨hδ₁, hδ₂⟩
      have hc : (∑ g₂ : U, ∑ g₁ : U, Ψ (δ.1 * g₁) (δ.2 * g₂) * f₁ g₁ * star (f₂ g₂)) = ∑ g₂ : U, ∑
          g₁ : U, Ψ (δ.1 * g₁) (δ.2 * g₂) * f₁ (δ.1 * g₁) * star (f₂ (δ.2 * g₂)) :=
        Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun g₁ _ => by
          rw [hf₁_auto δ.1 hδ₁ g₁, hf₂_auto δ.2 hδ₂ g₂]
      have h1 : ∀ g₂ : U, (∑ g₁ : U, Ψ (δ.1 * g₁) (δ.2 * g₂) * f₁ (δ.1 * g₁) *
          star (f₂ (δ.2 * g₂))) = ∑ g₁ : U, Ψ g₁ (δ.2 * g₂) * f₁ g₁ * star (f₂ (δ.2 * g₂)) :=
        fun g₂ => Equiv.sum_comp (Equiv.mulLeft δ.1)
          (fun g₁ : U => Ψ g₁ (δ.2 * g₂) * f₁ g₁ * star (f₂ (δ.2 * g₂)))
      rw [hc]
      simp_rw [h1]
      exact (Equiv.sum_comp (Equiv.mulLeft δ.2) (fun g₂ : U => ∑ g₁ : U, Ψ g₁ g₂ * f₁ g₁ * star (f₂
        g₂))).trans hd0
  rw [Finset.sum_eq_zero hterm0, mul_zero, mul_zero]
/-- Garrett-Shimura Pullback Theorem: cuspidality kills boundary strata and leaves `zetaInt`. -/
theorem garrett_shimura_pullback [Fintype U] [Field R] [CharZero R] [StarRing R] (n : ℕ) (Γ :
    Subgroup U) [Fintype Γ] (N : ℕ → Subgroup U) [∀ r, Fintype (N r)] (S : ℕ → Finset (U × U)) (Ψ :
    ℕ → U → U → R) (Φ : U → U → R) {f₁ f₂ : U → R} (hf₁_auto : IsAutoForm Γ f₁) (hf₂_auto :
    IsAutoForm Γ f₂) (hS : ∀ r < n, ∀ δ ∈ S r, δ.1 ∈ Γ ∧ δ.2 ∈ Γ) (hN_nontriv : ∀ r : ℕ, r ≤ n → r <
    n → 1 ≤ n - r ∧ N r ≠ ⊥) (hΨ : ∀ r < n, IsUnipInv (N r) (Ψ r)) (hf₁_cusp : ∀ r < n, IsCuspForm
    (N r) f₁) : (∀ r < n, doublePair Γ (orbitSeries (S r) (Ψ r)) f₁ f₂ = 0) ∧ doublePair Γ
    (pullbackSum n Γ S Ψ Φ) f₁ f₂ = zetaInt Γ Φ f₁ f₂ := by
  have hbdry : ∀ r < n, doublePair Γ (orbitSeries (S r) (Ψ r)) f₁ f₂ = 0 := fun r hr => by
    have _ := hN_nontriv r (Nat.le_of_lt hr) hr
    exact doublePair_orbitSeries_eq_zero Γ (N r) (hS r hr) (hΨ r hr) hf₁_auto (hf₁_cusp r hr)
      hf₂_auto
  have hsplit : ∀ g₁ g₂ : U, pullbackSum n Γ S Ψ Φ g₁ g₂ = (∑ r ∈ Finset.range n, orbitSeries (S r)
      (Ψ r) g₁ g₂) + mainSeries Γ Φ g₁ g₂ := fun g₁ g₂ => by
    rw [pullbackSum, Finset.sum_range_succ]
    simp only [lt_irrefl, ↓reduceIte]
    exact congrArg (· + _) (Finset.sum_congr rfl fun r hr => by simp [Finset.mem_range.mp hr])
  have hlin : doublePair Γ (pullbackSum n Γ S Ψ Φ) f₁ f₂ = (∑ r ∈ Finset.range n, doublePair Γ
      (orbitSeries (S r) (Ψ r)) f₁ f₂) + doublePair Γ (mainSeries Γ Φ) f₁ f₂ := by
    simp only [doublePair, quotAvg]
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    simp_rw [Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.range n),
      Finset.mul_sum]
    exact Finset.sum_comm
  exact ⟨hbdry, by rw [hlin, Finset.sum_eq_zero (fun r hr => hbdry r (Finset.mem_range.mp hr)),
    zero_add, doublePair_mainSeries_eq_zetaInt Γ Φ hf₁_auto f₂]⟩
end PullbackUnfolding
/-- Upper-triangular order-2 unipotent element in $\mathrm{GL}_2(\mathbb{F}_2)$. -/
def unipElemF2 : GeneralLinearGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 1], ![0, 1]], by decide, by decide⟩
/-- Nontrivial order-2 unipotent subgroup $N_0 \le \mathrm{GL}_2(\mathbb{F}_2)$. -/
def unipSubF2 : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 2)) where
  carrier := {g | g = 1 ∨ g = unipElemF2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have hsq : unipElemF2 * unipElemF2 = 1 := by decide
    rcases ha with rfl | rfl
    · simpa using hb
    · rcases hb with rfl | rfl
      · exact Or.inr (mul_one _)
      · exact Or.inl hsq
  inv_mem' {a} ha := by
    have hinv : unipElemF2⁻¹ = unipElemF2 := inv_eq_of_mul_eq_one_right (by decide)
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr hinv
/-- Finite-type instance on `unipSubF2`. -/
scoped instance instFintypeUnip : Fintype unipSubF2 :=
  @Subtype.fintype _ (fun g => g ∈ unipSubF2) (fun g => inferInstanceAs (Decidable (g = 1 ∨ g =
    unipElemF2))) inferInstance
/-- Nonzero cuspidal function on $\mathrm{GL}_2(\mathbb{F}_2)$ supported on $N_0$. -/
def cuspFuncF2 (g : GeneralLinearGroup (Fin 2) (ZMod 2)) : ℚ :=
  if g = 1 then 1 else if g = unipElemF2 then -1 else 0
/-- Constant non-cuspidal function $1$ on $\mathrm{GL}_2(\mathbb{F}_2)$. -/
def constFuncF2 : GeneralLinearGroup (Fin 2) (ZMod 2) → ℚ := fun _ => 1
/-- Positive diagonal kernel on $\mathrm{GL}_2(\mathbb{F}_2)$. -/
def mainKernF2 (g₁ g₂ : GeneralLinearGroup (Fin 2) (ZMod 2)) : ℚ := if g₁ = g₂ then 1 else 0
/-- Constant left-$N_0$-invariant boundary kernel on $\mathrm{GL}_2(\mathbb{F}_2)$. -/
def bdryKernF2 (_ _ : GeneralLinearGroup (Fin 2) (ZMod 2)) : ℚ := 1
private theorem sum_unipSubF2 (F : GeneralLinearGroup (Fin 2) (ZMod 2) → ℚ) : (∑ u : unipSubF2, F (u
    : GeneralLinearGroup (Fin 2) (ZMod 2))) = F 1 + F unipElemF2 := by
  have hne : unipElemF2 ≠ 1 := by decide
  have hbij : Finset.univ.image (Subtype.val : unipSubF2 → _) = {1, unipElemF2} :=
    Finset.ext fun u => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨u, h, rfl⟩⟩
  rw [← Finset.sum_image (f := F) (fun _ _ _ _ h => Subtype.ext h), hbij, Finset.sum_pair hne.symm]
/-- Ground realization on $\mathrm{GL}_2(\mathbb{F}_2)$: cuspidal form with `zetaInt = 2`. -/
theorem cuspFuncF2_zetaInt : unipElemF2 ≠ 1 ∧ unipSubF2 ≠ ⊥ ∧ IsCuspForm unipSubF2 cuspFuncF2 ∧
    zetaInt ⊥ mainKernF2 cuspFuncF2 cuspFuncF2 = 2 := by
  have hne : unipElemF2 ≠ 1 := by decide
  have hsq : unipElemF2 * unipElemF2 = 1 := by decide
  have hsub : unipSubF2 ≠ ⊥ := fun hbot => by
    have hm : unipElemF2 ∈ unipSubF2 := Or.inr rfl
    rw [hbot, Subgroup.mem_bot] at hm
    exact hne hm
  have hcusp : IsCuspForm unipSubF2 cuspFuncF2 := fun g => by
    rw [constTerm, sum_unipSubF2 (fun u => cuspFuncF2 (u * g)), one_mul]
    rcases eq_or_ne g 1 with rfl | hg1
    · simp [cuspFuncF2, hne]
    · rcases eq_or_ne g unipElemF2 with rfl | hgu
      · simp [cuspFuncF2, hsq, hne]
      · have h1 : unipElemF2 * g ≠ 1 := fun h => hgu
          (by rw [← one_mul g, ← hsq, mul_assoc, h, mul_one])
        have h2 : unipElemF2 * g ≠ unipElemF2 := fun h => hg1 (mul_left_cancel (h.trans (mul_one
          unipElemF2).symm))
        simp [cuspFuncF2, hg1, hgu, h1, h2]
  have hc1 : Fintype.card (⊥ : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 2))) = 1 := by decide
  refine ⟨hne, hsub, hcusp, ?_⟩
  rw [zetaInt, quotAvg, hc1]
  have hd : ∀ g₂, (∑ g₁, mainKernF2 g₁ g₂ * cuspFuncF2 g₁ * star (cuspFuncF2 g₂)) = cuspFuncF2 g₂ *
      cuspFuncF2 g₂ := fun g₂ => by
    have hi : ∀ g₁, mainKernF2 g₁ g₂ * cuspFuncF2 g₁ * star (cuspFuncF2 g₂) = if g₁ = g₂ then
        cuspFuncF2 g₂ * cuspFuncF2 g₂ else 0 := fun g₁ => by
      rcases eq_or_ne g₁ g₂ with rfl | h
      · simp [mainKernF2]
      · simp [mainKernF2, h]
    simp_rw [hi]
    simp
  simp_rw [hd]
  have hsupp : (∑ g : GeneralLinearGroup (Fin 2) (ZMod 2), cuspFuncF2 g * cuspFuncF2 g) =
      ∑ g ∈ ({1, unipElemF2} : Finset _), cuspFuncF2 g * cuspFuncF2 g :=
    (Finset.sum_subset (Finset.subset_univ _) fun g _ hg => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      simp [cuspFuncF2, hg.1, hg.2]).symm
  rw [hsupp, Finset.sum_pair hne.symm]
  norm_num [cuspFuncF2, hne]
/-- Boundary sharpness on $\mathrm{GL}_2(\mathbb{F}_2)$: nonzero boundary pairing `36`. -/
theorem unipF2_boundary_sharpness : constTerm unipSubF2 constFuncF2 1 = 2 ∧ doublePair ⊥
    (orbitSeries {(1, 1)} bdryKernF2) constFuncF2 constFuncF2 = 36 ∧ IsDiagInv unipSubF2 mainKernF2
    ∧ IsUnipInv unipSubF2 bdryKernF2 := by
  have hct : constTerm unipSubF2 constFuncF2 1 = 2 := by
    rw [constTerm, sum_unipSubF2 (fun u => constFuncF2 (u * 1))]
    norm_num [constFuncF2]
  have hc1 : Fintype.card (⊥ : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 2))) = 1 := by decide
  have hcG : Fintype.card (GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by decide
  refine ⟨hct, ?_, fun _ _ _ _ => by simp [mainKernF2, mul_right_inj], fun _ _ _ _ => rfl⟩
  simp only [doublePair, quotAvg, hc1, orbitSeries, bdryKernF2, constFuncF2, star_one, mul_one,
    Finset.sum_const, Finset.card_singleton, Finset.card_univ, hcG]
  norm_num

end NumberTheory.Automorphic.DoubleCosetPullback
