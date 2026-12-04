module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubled $\varepsilon$-Hermitian Spaces, Hyperbolic Polarization, and Siegel Parabolics

This module establishes the sesquilinear, polarization, and Siegel parabolic foundations of the
unitary doubling method of S. Rallis (1984, *Compositio Mathematica* 51, 333-399) and
I. Piatetski-Shapiro and S. Rallis (1987, *Lecture Notes in Mathematics* 1254, Springer-Verlag,
Part A):

1. $\varepsilon$-Hermitian Gram matrices, $\sigma$-sesquilinear pairings on $E^n$, and the doubled
   difference pairing represented by $J^\square = \mathrm{diag}(J, -J)$ on $E^{n \oplus n}$,
   together with determinant, symmetry, and nondegeneracy characterizations.
2. Maximal totally isotropic diagonal and anti-diagonal subspaces $W^\Delta$ and $W^\nabla$, the
   cross-pairing identity $\langle \delta_+(u), \delta_-(v) \rangle_{J^\square} =
   2 \langle u, v \rangle_J$, internal direct-sum polarization when $2 \in E^\times$, and the
   Cayley polarization matrix transforming $J^\square$ into the split Siegel form
   $J_{\mathrm{split}} = \begin{psmallmatrix} 0 & J \\ J & 0 \end{psmallmatrix}$.
3. Unitary matrix groups $\mathrm{U}_\sigma(J)$, the injective diagonal embedding
   $\iota_J : \mathrm{U}_\sigma(J) \times \mathrm{U}_\sigma(J) \to \mathrm{U}_\sigma(J^\square)$,
   the Siegel parabolic Levi--unipotent semidirect decomposition, Rallis's exact stabilizer
   intersection $P_{W^\Delta} \cap \iota_J(\mathrm{U}_\sigma(J) \times \mathrm{U}_\sigma(J)) =
   \Delta(\mathrm{U}_\sigma(J))$, and concrete Hermitian and skew-Hermitian ground producers.

## Main declarations

* `UnitaryShimura.RallisDoubling.lowerLeftBlock`,
  `UnitaryShimura.RallisDoubling.sigmaConjTranspose`,
  `UnitaryShimura.RallisDoubling.IsEpsHermitian`, `UnitaryShimura.RallisDoubling.sesqPairing`,
  `UnitaryShimura.RallisDoubling.doubledPairing`,
  `UnitaryShimura.RallisDoubling.doubledGram`, `UnitaryShimura.RallisDoubling.det_doubledGram`,
  `UnitaryShimura.RallisDoubling.isUnit_det_doubledGram_iff`,
  `UnitaryShimura.RallisDoubling.sesqPairing_nondegenerate_iff_isUnit_det`.
* `UnitaryShimura.RallisDoubling.diagEmbed`, `UnitaryShimura.RallisDoubling.antiDiagEmbed`,
  `UnitaryShimura.RallisDoubling.diagSubspace`,
  `UnitaryShimura.RallisDoubling.antiDiagSubspace`, `UnitaryShimura.RallisDoubling.splitSiegelGram`,
  `UnitaryShimura.RallisDoubling.polMatrix`,
  `UnitaryShimura.RallisDoubling.polMatrixInv`,
  `UnitaryShimura.RallisDoubling.isCompl_diagSubspace_antiDiagSubspace`,
  `UnitaryShimura.RallisDoubling.polMatrix_congruence_doubledGram`.
* `UnitaryShimura.RallisDoubling.IsUnitaryMatrix`, `UnitaryShimura.RallisDoubling.unitarySubgroup`,
  `UnitaryShimura.RallisDoubling.diagBlockMatrix`, `UnitaryShimura.RallisDoubling.diagUnitaryHom`,
  `UnitaryShimura.RallisDoubling.IsSiegelParabolicBlock`,
  `UnitaryShimura.RallisDoubling.siegelLeviMatrix`,
  `UnitaryShimura.RallisDoubling.siegelUnipotentMatrix`,
  `UnitaryShimura.RallisDoubling.siegelParabolic_levi_unipotent_decomp`,
  `UnitaryShimura.RallisDoubling.diagBlockMatrix_stabilizes_diagSubspace_iff`,
  `UnitaryShimura.RallisDoubling.polConj_diagBlockMatrix`,
  `UnitaryShimura.RallisDoubling.isEpsHermitian_unitRankOneGram`,
  `UnitaryShimura.RallisDoubling.isEpsHermitian_skewImagRankOneGram`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace UnitaryShimura.RallisDoubling

/-! ### 1. Conjugate Transpose, $\varepsilon$-Hermitian Gram Matrices, and Doubled Pairings -/

/-- Extraction of the lower-left $n \times n$ block $C(g)$ of a matrix on $n \oplus n$. -/
def lowerLeftBlock {E n : Type*} (g : Matrix (n ⊕ n) (n ⊕ n) E) : Matrix n n E :=
  fun i j ↦ g (Sum.inr i) (Sum.inl j)

/-- Entrywise formula for `UnitaryShimura.RallisDoubling.lowerLeftBlock`. -/
@[scoped simp, scoped grind =]
theorem lowerLeftBlock_apply {E n : Type*} (g : Matrix (n ⊕ n) (n ⊕ n) E) (i j : n) :
    lowerLeftBlock g i j = g (Sum.inr i) (Sum.inl j) := rfl

/-- `lowerLeftBlock` of `Matrix.fromBlocks A B C D` is `C`. -/
@[scoped simp, scoped grind =]
theorem lowerLeftBlock_fromBlocks {E n : Type*} (A B C D : Matrix n n E) :
    lowerLeftBlock (Matrix.fromBlocks A B C D) = C := rfl

variable {E : Type*} [CommRing E]

/-- The $\sigma$-conjugate transpose $(M^*)_{i j} = \sigma(M_{j i})$ of a matrix `M`. -/
def sigmaConjTranspose {m n : Type*} (σ : E →+* E) (M : Matrix m n E) : Matrix n m E :=
  (M.map σ)ᵀ

/-- Definitional formula for `UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
theorem sigmaConjTranspose_def {m n : Type*} (σ : E →+* E) (M : Matrix m n E) :
    sigmaConjTranspose σ M = (M.map σ)ᵀ := rfl

/-- Entrywise formula for `UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
@[scoped simp, scoped grind =]
theorem sigmaConjTranspose_apply {m n : Type*} (σ : E →+* E) (M : Matrix m n E) (i : n) (j : m) :
    sigmaConjTranspose σ M i j = σ (M j i) := rfl

/-- Zero matrix preservation under `UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
@[scoped simp, scoped grind =]
theorem sigmaConjTranspose_zero {m n : Type*} (σ : E →+* E) :
    sigmaConjTranspose σ (0 : Matrix m n E) = 0 := by
  ext i j
  simp [sigmaConjTranspose_apply]

/-- Identity matrix preservation under `UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
@[scoped simp, scoped grind =]
theorem sigmaConjTranspose_one {n : Type*} [DecidableEq n] (σ : E →+* E) :
    sigmaConjTranspose σ (1 : Matrix n n E) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [sigmaConjTranspose_apply]
  · have hij : i ≠ j := Ne.symm h
    simp [sigmaConjTranspose_apply, h, hij]

/-- Additivity of `UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
@[scoped simp, scoped grind =]
theorem sigmaConjTranspose_add {m n : Type*} (σ : E →+* E) (A B : Matrix m n E) :
    sigmaConjTranspose σ (A + B) = sigmaConjTranspose σ A + sigmaConjTranspose σ B := by
  ext i j
  simp [sigmaConjTranspose_apply]

/-- Negation compatibility of `UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
@[scoped simp, scoped grind =]
theorem sigmaConjTranspose_neg {m n : Type*} (σ : E →+* E) (A : Matrix m n E) :
    sigmaConjTranspose σ (-A) = -sigmaConjTranspose σ A := by
  ext i j
  simp [sigmaConjTranspose_apply]

/-- Scalar multiplication law `(c • A)^* = σ(c) • A^*` for
`UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
theorem sigmaConjTranspose_smul {m n : Type*} (σ : E →+* E) (c : E) (A : Matrix m n E) :
    sigmaConjTranspose σ (c • A) = σ c • sigmaConjTranspose σ A := by
  ext i j
  simp [sigmaConjTranspose_apply]

/-- Anti-multiplicativity `(A * B)^* = B^* * A^*` of
`UnitaryShimura.RallisDoubling.sigmaConjTranspose`. -/
theorem sigmaConjTranspose_mul {l m n : Type*} [Fintype m] (σ : E →+* E)
    (A : Matrix l m E) (B : Matrix m n E) :
    sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ B * sigmaConjTranspose σ A := by
  ext i j
  simp only [sigmaConjTranspose_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Involutivity `(M^*)^* = M` when $\sigma$ is involutive. -/
theorem sigmaConjTranspose_involutive {m n : Type*} {σ : E →+* E} (hσ : Function.Involutive σ)
    (M : Matrix m n E) :
    sigmaConjTranspose σ (sigmaConjTranspose σ M) = M := by
  ext i j
  exact hσ (M i j)

/-- Determinant of the $\sigma$-conjugate transpose: $\det(A^*) = \sigma(\det A)$. -/
theorem det_sigmaConjTranspose {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    (A : Matrix n n E) :
    (sigmaConjTranspose σ A).det = σ A.det := by
  rw [sigmaConjTranspose_def, Matrix.det_transpose]
  exact (RingHom.map_det σ A).symm

/-- Block formula for `UnitaryShimura.RallisDoubling.sigmaConjTranspose` on `Matrix.fromBlocks`. -/
theorem sigmaConjTranspose_fromBlocks {m n p q : Type*} (σ : E →+* E)
    (A : Matrix m p E) (B : Matrix m q E) (C : Matrix n p E) (D : Matrix n q E) :
    sigmaConjTranspose σ (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (sigmaConjTranspose σ A) (sigmaConjTranspose σ C)
        (sigmaConjTranspose σ B) (sigmaConjTranspose σ D) := by
  ext i j
  cases i with
  | inl _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl
  | inr _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl

/-- Nonsingular inverse compatibility `(A⁻¹)^* = (A^*)⁻¹` for
`UnitaryShimura.RallisDoubling.sigmaConjTranspose`.
-/
theorem sigmaConjTranspose_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] (σ : E ≃+* E)
    (A : Matrix n n E) (hA : IsUnit A.det) :
    sigmaConjTranspose (σ : E →+* E) A⁻¹ = (sigmaConjTranspose (σ : E →+* E) A)⁻¹ := by
  have hmul : sigmaConjTranspose (σ : E →+* E) A * sigmaConjTranspose (σ : E →+* E) A⁻¹ = 1 := by
    rw [← sigmaConjTranspose_mul, Matrix.nonsing_inv_mul A hA, sigmaConjTranspose_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Predicate that `J` is $\varepsilon$-Hermitian with respect to $\sigma$: $J^* = \varepsilon J$.
-/
def IsEpsHermitian {n : Type*} (σ : E →+* E) (ε : E) (J : Matrix n n E) : Prop :=
  sigmaConjTranspose σ J = ε • J

/-- Definitional characterization of `UnitaryShimura.RallisDoubling.IsEpsHermitian`. -/
@[scoped simp, scoped grind =]
theorem isEpsHermitian_iff {n : Type*} (σ : E →+* E) (ε : E) (J : Matrix n n E) :
    IsEpsHermitian σ ε J ↔ sigmaConjTranspose σ J = ε • J := Iff.rfl

/-- The $\sigma$-sesquilinear pairing $\langle u, v \rangle_J = \sum_i \sigma(u_i) (J v)_i$,
$\sigma$-semilinear in `u` and $E$-linear in `v`. -/
def sesqPairing {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E) (u v : n → E) : E :=
  dotProduct (fun i ↦ σ (u i)) (J.mulVec v)

/-- Definitional formula for `UnitaryShimura.RallisDoubling.sesqPairing`. -/
theorem sesqPairing_def {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E) (u v : n → E) :
    sesqPairing σ J u v = dotProduct (fun i ↦ σ (u i)) (J.mulVec v) := rfl

/-- Left zero law for `UnitaryShimura.RallisDoubling.sesqPairing`. -/
@[scoped simp, scoped grind =]
theorem sesqPairing_zero_left {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (v : n → E) :
    sesqPairing σ J 0 v = 0 := by
  simp [sesqPairing_def]

/-- Right zero law for `UnitaryShimura.RallisDoubling.sesqPairing`. -/
@[scoped simp, scoped grind =]
theorem sesqPairing_zero_right {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (u : n → E) :
    sesqPairing σ J u 0 = 0 := by
  simp [sesqPairing_def]

/-- Left negation law for `UnitaryShimura.RallisDoubling.sesqPairing`. -/
@[scoped simp, scoped grind =]
theorem sesqPairing_neg_left {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (u v : n → E) :
    sesqPairing σ J (-u) v = -sesqPairing σ J u v := by
  simp [sesqPairing_def, dotProduct]

/-- Right negation law for `UnitaryShimura.RallisDoubling.sesqPairing`. -/
@[scoped simp, scoped grind =]
theorem sesqPairing_neg_right {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (u v : n → E) :
    sesqPairing σ J u (-v) = -sesqPairing σ J u v := by
  rw [sesqPairing_def, Matrix.mulVec_neg, dotProduct_neg]
  rfl

/-- Evaluating `sesqPairing` on standard basis vectors extracts the `(i, j)`-entry of `J`. -/
theorem sesqPairing_single_single {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    (J : Matrix n n E) (i j : n) :
    sesqPairing σ J (Pi.single i 1) (Pi.single j 1) = J i j := by
  simp [sesqPairing_def, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Two matrices define identical $\sigma$-sesquilinear pairings if and only if they are equal. -/
theorem eq_of_forall_sesqPairing_eq {n : Type*} [Fintype n] {σ : E →+* E} {J₁ J₂ : Matrix n n E}
    (h : ∀ u v : n → E, sesqPairing σ J₁ u v = sesqPairing σ J₂ u v) :
    J₁ = J₂ := by
  classical
  ext i j
  rw [← sesqPairing_single_single σ J₁ i j, ← sesqPairing_single_single σ J₂ i j, h]

/-- Action of left matrix multiplication on `UnitaryShimura.RallisDoubling.sesqPairing`:
$\langle g u, g v \rangle_J = \langle u, v \rangle_{g^* J g}$. -/
theorem sesqPairing_mulVec {m n : Type*} [Fintype m] [Fintype n] (σ : E →+* E)
    (J : Matrix m m E) (g : Matrix m n E) (u v : n → E) :
    sesqPairing σ J (g.mulVec u) (g.mulVec v) =
      sesqPairing σ (sigmaConjTranspose σ g * J * g) u v := by
  have hmap : (fun i : m ↦ σ ((g.mulVec u) i)) = (g.map σ).mulVec (fun k : n ↦ σ (u k)) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have htr : ∀ (A : Matrix m n E) (x : n → E) (y : m → E),
      dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := fun A x y ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [sesqPairing_def, hmap, htr, ← sigmaConjTranspose_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← sesqPairing_def]

/-- $\varepsilon$-Hermitian symmetry of `UnitaryShimura.RallisDoubling.sesqPairing`:
$\sigma(\langle u, v \rangle_J) = \varepsilon \langle v, u \rangle_J$. -/
theorem sesqPairing_symm {n : Type*} [Fintype n] {σ : E →+* E} {ε : E} {J : Matrix n n E}
    (hσ : Function.Involutive σ) (hJ : IsEpsHermitian σ ε J) (u v : n → E) :
    σ (sesqPairing σ J u v) = ε * sesqPairing σ J v u := by
  simp only [sesqPairing_def, dotProduct, Matrix.mulVec, map_sum, map_mul]
  calc
    ∑ i : n, σ (σ (u i)) * ∑ j : n, σ (J i j) * σ (v j)
      = ∑ i : n, u i * ∑ j : n, (ε * J j i) * σ (v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσ (u i)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hJ j) i
      simp only [sigmaConjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at hij
      rw [hij]
    _ = ε * ∑ j : n, σ (v j) * ∑ i : n, J j i * u i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      ring

/-- The doubled difference pairing $\langle (u_1, u_2), (v_1, v_2) \rangle_J =
\langle u_1, v_1 \rangle_J - \langle u_2, v_2 \rangle_J$ on $(E^n) \times (E^n)$. -/
def doubledPairing {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (u v : (n → E) × (n → E)) : E :=
  sesqPairing σ J u.1 v.1 - sesqPairing σ J u.2 v.2

/-- Definitional formula for `UnitaryShimura.RallisDoubling.doubledPairing`. -/
@[scoped simp, scoped grind =]
theorem doubledPairing_apply {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (u₁ u₂ v₁ v₂ : n → E) :
    doubledPairing σ J (u₁, u₂) (v₁, v₂) = sesqPairing σ J u₁ v₁ - sesqPairing σ J u₂ v₂ := rfl

/-- The doubled block-diagonal Gram matrix $J^\square = \mathrm{diag}(J, -J)$ on $n \oplus n$. -/
def doubledGram {n : Type*} (J : Matrix n n E) : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks J 0 0 (-J)

/-- Definitional formula for `UnitaryShimura.RallisDoubling.doubledGram`. -/
theorem doubledGram_def {n : Type*} (J : Matrix n n E) :
    doubledGram J = Matrix.fromBlocks J 0 0 (-J) := rfl

/-- Agreement between `sesqPairing` for `doubledGram J` on `Sum.elim` and `doubledPairing`. -/
theorem sesqPairing_doubledGram_sumElim {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    (u₁ u₂ v₁ v₂ : n → E) :
    sesqPairing σ (doubledGram J) (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) =
      doubledPairing σ J (u₁, u₂) (v₁, v₂) := by
  rw [sesqPairing_def, doubledGram_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib, doubledPairing_apply, sesqPairing_def]
  ring

/-- `doubledGram J` is $\varepsilon$-Hermitian if and only if `J` is $\varepsilon$-Hermitian. -/
theorem isEpsHermitian_doubledGram_iff {n : Type*} (σ : E →+* E) (ε : E) (J : Matrix n n E) :
    IsEpsHermitian σ ε (doubledGram J) ↔ IsEpsHermitian σ ε J := by
  rw [isEpsHermitian_iff, isEpsHermitian_iff, doubledGram_def, sigmaConjTranspose_fromBlocks,
    sigmaConjTranspose_zero, sigmaConjTranspose_neg]
  constructor
  · intro h
    ext i j
    exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · intro h
    rw [h]
    ext i j
    cases i with
    | inl _ =>
      cases j with
      | inl _ => simp [Matrix.fromBlocks]
      | inr _ => simp [Matrix.fromBlocks]
    | inr _ =>
      cases j with
      | inl _ => simp [Matrix.fromBlocks]
      | inr _ => simp [Matrix.fromBlocks]

/-- Determinant of `doubledGram J`: $\det(J^\square) = (-1)^{|n|} (\det J)^2$. -/
theorem det_doubledGram {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n E) :
    (doubledGram J).det = (-1 : E) ^ Fintype.card n * J.det ^ 2 := by
  rw [doubledGram_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg]
  ring

/-- Nonsingularity equivalence: $\det(J^\square) \in E^\times \iff \det J \in E^\times$. -/
theorem isUnit_det_doubledGram_iff {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n E) :
    IsUnit (doubledGram J).det ↔ IsUnit J.det := by
  rw [det_doubledGram, IsUnit.mul_iff, and_iff_right (IsUnit.pow _ isUnit_neg_one), sq,
    IsUnit.mul_iff, and_self]

end UnitaryShimura.RallisDoubling

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [Field E]

/-- Over a field $E$, right nondegeneracy of `sesqPairing σ J` holds iff $\det J \in E^\times$. -/
theorem sesqPairing_nondegenerate_iff_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E →+* E) (J : Matrix n n E) :
    (∀ v : n → E, (∀ u : n → E, sesqPairing σ J u v = 0) → v = 0) ↔ IsUnit J.det := by
  have hall_iff : ∀ v : n → E, (∀ u : n → E, sesqPairing σ J u v = 0) ↔ J.mulVec v = 0 := by
    intro v
    refine ⟨fun hv ↦ ?_, fun hv u ↦ by rw [sesqPairing_def, hv, dotProduct_zero]⟩
    ext i
    simpa [sesqPairing_def, dotProduct, Pi.single_apply] using hv (Pi.single i 1)
  simp_rw [hall_iff]
  rw [← Matrix.isUnit_iff_isUnit_det]
  have heqv : IsUnit J ↔ IsUnit (Matrix.toLinAlgEquiv' J : Module.End E (n → E)) :=
    ⟨fun h ↦ h.map Matrix.toLinAlgEquiv', fun h ↦ by simpa using h.map Matrix.toLinAlgEquiv'.symm⟩
  rw [heqv, Module.End.isUnit_iff]
  have hbij : Function.Bijective (Matrix.mulVecLin J) ↔ Function.Injective (Matrix.mulVecLin J) :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  change (∀ v : n → E, Matrix.mulVecLin J v = 0 → v = 0) ↔ Function.Bijective (Matrix.mulVecLin J)
  rw [hbij, injective_iff_map_eq_zero]

end UnitaryShimura.RallisDoubling

/-! ### 2. Diagonal and Anti-Diagonal Isotropic Subspaces and Split Siegel Polarization -/

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [CommRing E]

/-- Diagonal $E$-linear embedding $\delta_+(w) = \mathrm{Sum.elim}(w, w)$ into $E^{n \oplus n}$. -/
def diagEmbed {n : Type*} : (n → E) →ₗ[E] (n ⊕ n → E) where
  toFun w := Sum.elim w w
  map_add' _ _ := by
    ext k
    cases k with
    | inl _ => rfl
    | inr _ => rfl
  map_smul' _ _ := by
    ext k
    cases k with
    | inl _ => rfl
    | inr _ => rfl

/-- Evaluation formula for `UnitaryShimura.RallisDoubling.diagEmbed`. -/
@[scoped simp, scoped grind =]
theorem diagEmbed_apply {n : Type*} (w : n → E) : diagEmbed w = Sum.elim w w := rfl

/-- Anti-diagonal $E$-linear embedding $\delta_-(w) = \mathrm{Sum.elim}(w, -w)$ into
$E^{n \oplus n}$. -/
def antiDiagEmbed {n : Type*} : (n → E) →ₗ[E] (n ⊕ n → E) where
  toFun w := Sum.elim w (-w)
  map_add' _ _ := by
    ext k
    cases k with
    | inl _ => rfl
    | inr _ => simp [add_comm]
  map_smul' _ _ := by
    ext k
    cases k with
    | inl _ => rfl
    | inr _ => simp

/-- Evaluation formula for `UnitaryShimura.RallisDoubling.antiDiagEmbed`. -/
@[scoped simp, scoped grind =]
theorem antiDiagEmbed_apply {n : Type*} (w : n → E) : antiDiagEmbed w = Sum.elim w (-w) := rfl

/-- The diagonal isotropic subspace $W^\Delta = \{(w, w) : w \in E^n\} \le E^{n \oplus n}$. -/
def diagSubspace {n : Type*} : Submodule E (n ⊕ n → E) :=
  LinearMap.range (diagEmbed (E := E) (n := n))

/-- Membership characterization for `UnitaryShimura.RallisDoubling.diagSubspace`. -/
@[scoped simp, scoped grind =]
theorem mem_diagSubspace_iff {n : Type*} {z : n ⊕ n → E} :
    z ∈ diagSubspace (E := E) (n := n) ↔ z ∘ Sum.inl = z ∘ Sum.inr := by
  rw [diagSubspace, LinearMap.mem_range]
  refine ⟨?_, fun hz ↦ ⟨z ∘ Sum.inl, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    rfl
  · ext k
    cases k with
    | inl _ => rfl
    | inr i => exact congrFun hz i

/-- The anti-diagonal isotropic subspace $W^\nabla = \{(w, -w) : w \in E^n\} \le E^{n \oplus n}$. -/
def antiDiagSubspace {n : Type*} : Submodule E (n ⊕ n → E) :=
  LinearMap.range (antiDiagEmbed (E := E) (n := n))

/-- Membership characterization for `UnitaryShimura.RallisDoubling.antiDiagSubspace`. -/
@[scoped simp, scoped grind =]
theorem mem_antiDiagSubspace_iff {n : Type*} {z : n ⊕ n → E} :
    z ∈ antiDiagSubspace (E := E) (n := n) ↔ z ∘ Sum.inr = -(z ∘ Sum.inl) := by
  rw [antiDiagSubspace, LinearMap.mem_range]
  refine ⟨?_, fun hz ↦ ⟨z ∘ Sum.inl, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    rfl
  · ext k
    cases k with
    | inl _ => rfl
    | inr i => exact (congrFun hz i).symm

/-- Total isotropy of the diagonal subspace $W^\Delta$ under `doubledGram J`. -/
theorem diagSubspace_isotropic {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    {x y : n ⊕ n → E} (hx : x ∈ diagSubspace (E := E) (n := n))
    (hy : y ∈ diagSubspace (E := E) (n := n)) :
    sesqPairing σ (doubledGram J) x y = 0 := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  rw [diagEmbed_apply, diagEmbed_apply, sesqPairing_doubledGram_sumElim, doubledPairing_apply,
    sub_self]

/-- Total isotropy of the anti-diagonal subspace $W^\nabla$ under `doubledGram J`. -/
theorem antiDiagSubspace_isotropic {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E)
    {x y : n ⊕ n → E} (hx : x ∈ antiDiagSubspace (E := E) (n := n))
    (hy : y ∈ antiDiagSubspace (E := E) (n := n)) :
    sesqPairing σ (doubledGram J) x y = 0 := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  rw [antiDiagEmbed_apply, antiDiagEmbed_apply, sesqPairing_doubledGram_sumElim,
    doubledPairing_apply, sesqPairing_neg_left, sesqPairing_neg_right, neg_neg, sub_self]

/-- Cross-pairing identity $\langle \delta_+(u), \delta_-(v) \rangle_{J^\square} =
2 \langle u, v \rangle_J$. -/
theorem sesqPairing_doubledGram_diag_antiDiag {n : Type*} [Fintype n] (σ : E →+* E)
    (J : Matrix n n E) (u v : n → E) :
    sesqPairing σ (doubledGram J) (diagEmbed u) (antiDiagEmbed v) = 2 * sesqPairing σ J u v := by
  rw [diagEmbed_apply, antiDiagEmbed_apply, sesqPairing_doubledGram_sumElim, doubledPairing_apply,
    sesqPairing_neg_right]
  ring

/-- Disjointness $W^\Delta \cap W^\nabla = \{0\}$ whenever $2 \in E^\times$. -/
theorem diagSubspace_inf_antiDiagSubspace_eq_bot {n : Type*} (h2 : IsUnit (2 : E)) :
    diagSubspace (E := E) (n := n) ⊓ antiDiagSubspace (E := E) (n := n) = ⊥ := by
  rcases h2 with ⟨u2, hu2⟩
  rw [Submodule.eq_bot_iff]
  intro z hz
  have h1 := mem_diagSubspace_iff.mp hz.1
  have h2eq := mem_antiDiagSubspace_iff.mp hz.2
  have hzero : ∀ i : n, z (Sum.inl i) = 0 := fun i ↦ by
    have h1i : z (Sum.inl i) = z (Sum.inr i) := congrFun h1 i
    have h2i : z (Sum.inr i) = -z (Sum.inl i) := congrFun h2eq i
    have hsum : (2 : E) * z (Sum.inl i) = 0 := by
      calc
        (2 : E) * z (Sum.inl i) = z (Sum.inl i) + z (Sum.inl i) := two_mul _
        _ = -z (Sum.inl i) + z (Sum.inl i) := by rw [← h2i, ← h1i]
        _ = 0 := neg_add_cancel _
    calc
      z (Sum.inl i) = (↑u2⁻¹ * (2 : E)) * z (Sum.inl i) := by rw [← hu2, Units.inv_mul, one_mul]
      _ = ↑u2⁻¹ * ((2 : E) * z (Sum.inl i)) := by ring
      _ = 0 := by rw [hsum, mul_zero]
  ext k
  cases k with
  | inl i => exact hzero i
  | inr i =>
    change z (Sum.inr i) = 0
    have h1i : z (Sum.inl i) = z (Sum.inr i) := congrFun h1 i
    rw [← h1i, hzero i]

/-- Direct-sum polarization `IsCompl diagSubspace antiDiagSubspace` whenever $2 \in E^\times$. -/
theorem isCompl_diagSubspace_antiDiagSubspace {n : Type*} (h2 : IsUnit (2 : E)) :
    IsCompl (diagSubspace (E := E) (n := n)) (antiDiagSubspace (E := E) (n := n)) := by
  refine IsCompl.of_eq (diagSubspace_inf_antiDiagSubspace_eq_bot h2) ?_
  rcases h2 with ⟨u2, hu2⟩
  rw [eq_top_iff]
  intro z _
  rw [Submodule.mem_sup]
  let a : n → E := fun i ↦ (↑u2⁻¹ : E) * (z (Sum.inl i) + z (Sum.inr i))
  let b : n → E := fun i ↦ (↑u2⁻¹ : E) * (z (Sum.inl i) - z (Sum.inr i))
  refine ⟨diagEmbed a, ⟨a, rfl⟩, antiDiagEmbed b, ⟨b, rfl⟩, ?_⟩
  have h2inv : (2 : E) * (↑u2⁻¹ : E) = 1 := by rw [← hu2, Units.mul_inv]
  ext k
  cases k with
  | inl i =>
    change a i + b i = z (Sum.inl i)
    dsimp only [a, b]
    calc
      (↑u2⁻¹ : E) * (z (Sum.inl i) + z (Sum.inr i)) +
          (↑u2⁻¹ : E) * (z (Sum.inl i) - z (Sum.inr i))
        = ((2 : E) * (↑u2⁻¹ : E)) * z (Sum.inl i) := by ring
      _ = z (Sum.inl i) := by rw [h2inv, one_mul]
  | inr i =>
    change a i + (-b i) = z (Sum.inr i)
    dsimp only [a, b]
    calc
      (↑u2⁻¹ : E) * (z (Sum.inl i) + z (Sum.inr i)) +
          -((↑u2⁻¹ : E) * (z (Sum.inl i) - z (Sum.inr i)))
        = ((2 : E) * (↑u2⁻¹ : E)) * z (Sum.inr i) := by ring
      _ = z (Sum.inr i) := by rw [h2inv, one_mul]

/-- The split Siegel Gram matrix $J_{\mathrm{split}} = \begin{psmallmatrix} 0 & J \\ J & 0
\end{psmallmatrix}$ on $n \oplus n$. -/
def splitSiegelGram {n : Type*} (J : Matrix n n E) : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks 0 J J 0

/-- Definitional formula for `UnitaryShimura.RallisDoubling.splitSiegelGram`. -/
theorem splitSiegelGram_def {n : Type*} (J : Matrix n n E) :
    splitSiegelGram J = Matrix.fromBlocks 0 J J 0 := rfl

end UnitaryShimura.RallisDoubling

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [Field E]

/-- The Cayley polarization matrix $P_{\mathrm{pol}} =
\begin{psmallmatrix} I & \frac{1}{2} I \\ I & -\frac{1}{2} I \end{psmallmatrix}$. -/
def polMatrix (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks 1 ((2 : E)⁻¹ • (1 : Matrix n n E)) 1 (-(2 : E)⁻¹ • (1 : Matrix n n E))

/-- The inverse Cayley polarization matrix $P_{\mathrm{pol}}^{-1} =
\begin{psmallmatrix} \frac{1}{2} I & \frac{1}{2} I \\ I & -I \end{psmallmatrix}$. -/
def polMatrixInv (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks ((2 : E)⁻¹ • (1 : Matrix n n E)) ((2 : E)⁻¹ • (1 : Matrix n n E)) 1 (-1)

/-- Two-sided inverse identity $P_{\mathrm{pol}} P_{\mathrm{pol}}^{-1} = I$ and
$P_{\mathrm{pol}}^{-1} P_{\mathrm{pol}} = I$ when $2 \ne 0$. -/
theorem polMatrix_mul_polMatrixInv {n : Type*} [Fintype n] [DecidableEq n] (h2 : (2 : E) ≠ 0) :
    polMatrix (E := E) n * polMatrixInv (E := E) n = 1 ∧
      polMatrixInv (E := E) n * polMatrix (E := E) n = 1 := by
  have hhalf : (2 : E)⁻¹ + (2 : E)⁻¹ = 1 := by
    field_simp [h2]
    ring
  constructor
  · rw [polMatrix, polMatrixInv, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp [← add_smul, hhalf]
    · simp
    · simp
    · simp [← add_smul, hhalf]
  · rw [polMatrixInv, polMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp [← add_smul, hhalf]
    · simp
    · simp
    · simp [← add_smul, hhalf]

/-- Cayley congruence identity $P_{\mathrm{pol}}^* J^\square P_{\mathrm{pol}} = J_{\mathrm{split}}$
transforming the doubled form into the split Siegel form. -/
theorem polMatrix_congruence_doubledGram {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    (h2 : (2 : E) ≠ 0) (J : Matrix n n E) :
    sigmaConjTranspose σ (polMatrix (E := E) n) * doubledGram J * polMatrix (E := E) n =
      splitSiegelGram J := by
  have hσ2 : σ ((2 : E)⁻¹) = (2 : E)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hhalf : (2 : E)⁻¹ + (2 : E)⁻¹ = 1 := by
    field_simp [h2]
    ring
  rw [polMatrix, sigmaConjTranspose_fromBlocks, sigmaConjTranspose_one, sigmaConjTranspose_smul,
    neg_smul, sigmaConjTranspose_neg, sigmaConjTranspose_smul, sigmaConjTranspose_one, hσ2,
    doubledGram_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, splitSiegelGram_def]
  congr 1
  · simp
  · simp [← add_smul, hhalf]
  · simp [← add_smul, hhalf]
  · simp

end UnitaryShimura.RallisDoubling

/-! ### 3. Unitary Groups, Diagonal Embedding, Siegel Parabolic Subgroup, and Stabilizer -/

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [CommRing E]

/-- Predicate that $g \in \mathrm{Mat}_{m \times m}(E)$ preserves $J$: $g^* J g = J$. -/
def IsUnitaryMatrix {m : Type*} [Fintype m] (σ : E →+* E) (J g : Matrix m m E) : Prop :=
  sigmaConjTranspose σ g * J * g = J

/-- Definitional characterization of `UnitaryShimura.RallisDoubling.IsUnitaryMatrix`. -/
@[scoped simp, scoped grind =]
theorem isUnitaryMatrix_iff {m : Type*} [Fintype m] (σ : E →+* E) (J g : Matrix m m E) :
    IsUnitaryMatrix σ J g ↔ sigmaConjTranspose σ g * J * g = J := Iff.rfl

/-- The identity matrix belongs to `IsUnitaryMatrix`. -/
theorem isUnitaryMatrix_one {m : Type*} [Fintype m] [DecidableEq m] (σ : E →+* E)
    (J : Matrix m m E) :
    IsUnitaryMatrix σ J 1 := by
  rw [isUnitaryMatrix_iff, sigmaConjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Closure of `IsUnitaryMatrix` under matrix multiplication. -/
theorem IsUnitaryMatrix.mul {m : Type*} [Fintype m] {σ : E →+* E} {J g₁ g₂ : Matrix m m E}
    (h₁ : IsUnitaryMatrix σ J g₁) (h₂ : IsUnitaryMatrix σ J g₂) :
    IsUnitaryMatrix σ J (g₁ * g₂) := by
  rw [isUnitaryMatrix_iff, sigmaConjTranspose_mul]
  calc
    sigmaConjTranspose σ g₂ * sigmaConjTranspose σ g₁ * J * (g₁ * g₂)
      = sigmaConjTranspose σ g₂ * (sigmaConjTranspose σ g₁ * J * g₁) * g₂ := by
      simp only [Matrix.mul_assoc]
    _ = sigmaConjTranspose σ g₂ * J * g₂ := by rw [h₁]
    _ = J := h₂

/-- A matrix satisfies `IsUnitaryMatrix σ J g` iff `g.mulVec` preserves `sesqPairing σ J`. -/
theorem isUnitaryMatrix_iff_preserves_sesqPairing {m : Type*} [Fintype m] (σ : E →+* E)
    (J g : Matrix m m E) :
    IsUnitaryMatrix σ J g ↔
      ∀ u v : m → E, sesqPairing σ J (g.mulVec u) (g.mulVec v) = sesqPairing σ J u v := by
  refine ⟨fun hg u v ↦ by rw [sesqPairing_mulVec, hg], fun h ↦ ?_⟩
  refine eq_of_forall_sesqPairing_eq (σ := σ) fun u v ↦ ?_
  rw [← sesqPairing_mulVec]
  exact h u v

/-- Any matrix preserving a nonsingular Gram matrix `J` automatically has unit determinant. -/
theorem IsUnitaryMatrix.isUnit_det {m : Type*} [Fintype m] [DecidableEq m] {σ : E →+* E}
    {J g : Matrix m m E} (hg : IsUnitaryMatrix σ J g) (hJ : IsUnit J.det) :
    IsUnit g.det := by
  rcases hJ with ⟨uJ, huJ⟩
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, det_sigmaConjTranspose, ← huJ] at hdet
  have hprod : g.det * σ g.det = 1 := by
    calc
      g.det * σ g.det = σ g.det * g.det * (↑uJ * ↑uJ⁻¹) := by
        rw [Units.mul_inv, mul_one, mul_comm]
      _ = (σ g.det * ↑uJ * g.det) * ↑uJ⁻¹ := by ring
      _ = ↑uJ * ↑uJ⁻¹ := by rw [hdet]
      _ = 1 := Units.mul_inv uJ
  exact IsUnit.of_mul_eq_one (σ g.det) hprod

/-- Closure of `IsUnitaryMatrix` under nonsingular matrix inversion. -/
theorem IsUnitaryMatrix.nonsing_inv {m : Type*} [Fintype m] [DecidableEq m] {σ : E ≃+* E}
    {J g : Matrix m m E} (hg : IsUnitaryMatrix (σ : E →+* E) J g) (hdet : IsUnit g.det) :
    IsUnitaryMatrix (σ : E →+* E) J g⁻¹ := by
  rw [isUnitaryMatrix_iff]
  have hdetStar : IsUnit (sigmaConjTranspose (σ : E →+* E) g).det := by
    rw [det_sigmaConjTranspose]
    exact hdet.map (σ : E →+* E)
  calc
    sigmaConjTranspose (σ : E →+* E) g⁻¹ * J * g⁻¹
      = (sigmaConjTranspose (σ : E →+* E) g)⁻¹ *
          (sigmaConjTranspose (σ : E →+* E) g * J * g) * g⁻¹ := by
      rw [sigmaConjTranspose_nonsing_inv σ g hdet, hg]
    _ = ((sigmaConjTranspose (σ : E →+* E) g)⁻¹ * sigmaConjTranspose (σ : E →+* E) g) *
          J * (g * g⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = J := by
      rw [Matrix.nonsing_inv_mul _ hdetStar, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
        Matrix.mul_one]

/-- The unitary group $\mathrm{U}_\sigma(J) \le \mathrm{GL}_m(E)$ of invertible matrices preserving
$J$. -/
def unitarySubgroup {m : Type*} [Fintype m] [DecidableEq m] (σ : E ≃+* E) (J : Matrix m m E) :
    Subgroup (Matrix.GeneralLinearGroup m E) where
  carrier := {g | IsUnitaryMatrix (σ : E →+* E) J (g : Matrix m m E)}
  one_mem' := isUnitaryMatrix_one (σ : E →+* E) J
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' {g} hg := by
    change IsUnitaryMatrix (σ : E →+* E) J (↑g⁻¹ : Matrix m m E)
    rw [Matrix.coe_units_inv]
    exact hg.nonsing_inv g.det.isUnit

/-- Membership characterization for `UnitaryShimura.RallisDoubling.unitarySubgroup`. -/
@[scoped simp, scoped grind =]
theorem mem_unitarySubgroup_iff {m : Type*} [Fintype m] [DecidableEq m] (σ : E ≃+* E)
    (J : Matrix m m E) (g : Matrix.GeneralLinearGroup m E) :
    g ∈ unitarySubgroup σ J ↔ IsUnitaryMatrix (σ : E →+* E) J (g : Matrix m m E) := Iff.rfl

/-- Block-diagonal matrix $\iota_{\mathrm{mat}}(g_1, g_2) = \mathrm{diag}(g_1, g_2)$ on
$n \oplus n$. -/
def diagBlockMatrix {n : Type*} (g₁ g₂ : Matrix n n E) : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks g₁ 0 0 g₂

/-- Definitional formula for `UnitaryShimura.RallisDoubling.diagBlockMatrix`. -/
theorem diagBlockMatrix_def {n : Type*} (g₁ g₂ : Matrix n n E) :
    diagBlockMatrix g₁ g₂ = Matrix.fromBlocks g₁ 0 0 g₂ := rfl

/-- Identity law $\iota_{\mathrm{mat}}(1, 1) = 1$. -/
@[scoped simp, scoped grind =]
theorem diagBlockMatrix_one {n : Type*} [DecidableEq n] :
    diagBlockMatrix (1 : Matrix n n E) 1 = 1 := Matrix.fromBlocks_one

/-- Multiplicativity $\iota_{\mathrm{mat}}(g_1 h_1, g_2 h_2) =
\iota_{\mathrm{mat}}(g_1, g_2) \iota_{\mathrm{mat}}(h_1, h_2)$. -/
theorem diagBlockMatrix_mul {n : Type*} [Fintype n] (g₁ g₂ h₁ h₂ : Matrix n n E) :
    diagBlockMatrix (g₁ * h₁) (g₂ * h₂) = diagBlockMatrix g₁ g₂ * diagBlockMatrix h₁ h₂ := by
  rw [diagBlockMatrix_def, diagBlockMatrix_def, diagBlockMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Unitary equivalence for `diagBlockMatrix` on `doubledGram J`. -/
theorem isUnitaryMatrix_diagBlockMatrix_iff {n : Type*} [Fintype n] (σ : E →+* E)
    (J g₁ g₂ : Matrix n n E) :
    IsUnitaryMatrix σ (doubledGram J) (diagBlockMatrix g₁ g₂) ↔
      IsUnitaryMatrix σ J g₁ ∧ IsUnitaryMatrix σ J g₂ := by
  rw [isUnitaryMatrix_iff, isUnitaryMatrix_iff, isUnitaryMatrix_iff, diagBlockMatrix_def,
    doubledGram_def, sigmaConjTranspose_fromBlocks, sigmaConjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    neg_zero]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · ext i j
    exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · ext i j
    simpa [Matrix.fromBlocks] using neg_inj.mp (congrFun (congrFun h (Sum.inr i)) (Sum.inr j))

/-- The diagonal unitary group embedding
$\iota_J : \mathrm{U}_\sigma(J) \times \mathrm{U}_\sigma(J) \to* \mathrm{U}_\sigma(J^\square)$. -/
def diagUnitaryHom {n : Type*} [Fintype n] [DecidableEq n] (σ : E ≃+* E) (J : Matrix n n E) :
    unitarySubgroup σ J × unitarySubgroup σ J →* unitarySubgroup σ (doubledGram J) where
  toFun p :=
    ⟨⟨diagBlockMatrix (p.1.1 : Matrix n n E) (p.2.1 : Matrix n n E),
      diagBlockMatrix (↑p.1.1⁻¹ : Matrix n n E) (↑p.2.1⁻¹ : Matrix n n E),
      by rw [← diagBlockMatrix_mul, Units.mul_inv, Units.mul_inv, diagBlockMatrix_one],
      by rw [← diagBlockMatrix_mul, Units.inv_mul, Units.inv_mul, diagBlockMatrix_one]⟩,
      (isUnitaryMatrix_diagBlockMatrix_iff (σ : E →+* E) J _ _).mpr ⟨p.1.2, p.2.2⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact diagBlockMatrix_one
  map_mul' _ _ := by
    apply Subtype.ext
    apply Units.ext
    exact diagBlockMatrix_mul _ _ _ _

/-- Matrix coercion formula for `UnitaryShimura.RallisDoubling.diagUnitaryHom`. -/
@[scoped simp, scoped grind =]
theorem coe_diagUnitaryHom {n : Type*} [Fintype n] [DecidableEq n] (σ : E ≃+* E)
    (J : Matrix n n E) (g₁ g₂ : unitarySubgroup σ J) :
    (((diagUnitaryHom σ J (g₁, g₂)).1 : Matrix.GeneralLinearGroup (n ⊕ n) E) :
      Matrix (n ⊕ n) (n ⊕ n) E) =
        diagBlockMatrix (g₁.1 : Matrix n n E) (g₂.1 : Matrix n n E) := rfl

/-- Injectivity of the diagonal unitary group embedding `diagUnitaryHom`. -/
theorem diagUnitaryHom_injective {n : Type*} [Fintype n] [DecidableEq n] (σ : E ≃+* E)
    (J : Matrix n n E) :
    Function.Injective (diagUnitaryHom σ J) := by
  intro p q hpq
  have hmat : diagBlockMatrix (p.1.1 : Matrix n n E) (p.2.1 : Matrix n n E) =
      diagBlockMatrix (q.1.1 : Matrix n n E) (q.2.1 : Matrix n n E) :=
    congrArg (fun x : unitarySubgroup σ (doubledGram J) ↦ (x.1 : Matrix (n ⊕ n) (n ⊕ n) E)) hpq
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · ext i j
    exact congrFun (congrFun hmat (Sum.inl i)) (Sum.inl j)
  · ext i j
    exact congrFun (congrFun hmat (Sum.inr i)) (Sum.inr j)

/-- The first coordinate Lagrangian subspace $L_1 = \{z \in E^{n \oplus n} : z \circ \mathrm{inr} =
0\}$ in split Siegel coordinates. -/
def firstLagSubspace {n : Type*} : Submodule E (n ⊕ n → E) where
  carrier := {z | z ∘ Sum.inr = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    ext i
    exact congr_arg₂ (· + ·) (congrFun hx i) (congrFun hy i) |>.trans (add_zero 0)
  smul_mem' c {x} hx := by
    ext i
    exact congrArg (c * ·) (congrFun hx i) |>.trans (mul_zero c)

/-- Membership characterization for `UnitaryShimura.RallisDoubling.firstLagSubspace`. -/
@[scoped simp, scoped grind =]
theorem mem_firstLagSubspace_iff {n : Type*} {z : n ⊕ n → E} :
    z ∈ firstLagSubspace (E := E) (n := n) ↔ z ∘ Sum.inr = 0 := Iff.rfl

/-- Predicate that a $2 \times 2$ block matrix on $n \oplus n$ is Siegel block upper-triangular
(vanishing lower-left block). -/
def IsSiegelParabolicBlock {n : Type*} (M : Matrix (n ⊕ n) (n ⊕ n) E) : Prop :=
  ∀ i j : n, M (Sum.inr i) (Sum.inl j) = 0

/-- Definitional characterization of `UnitaryShimura.RallisDoubling.IsSiegelParabolicBlock`. -/
@[scoped simp, scoped grind =]
theorem isSiegelParabolicBlock_iff {n : Type*} (M : Matrix (n ⊕ n) (n ⊕ n) E) :
    IsSiegelParabolicBlock M ↔ ∀ i j : n, M (Sum.inr i) (Sum.inl j) = 0 := Iff.rfl

/-- A matrix maps `firstLagSubspace` into itself iff it satisfies `IsSiegelParabolicBlock`. -/
theorem mem_stabilizer_firstLagSubspace_iff {n : Type*} [Fintype n]
    (M : Matrix (n ⊕ n) (n ⊕ n) E) :
    (∀ z ∈ firstLagSubspace (E := E) (n := n), M.mulVec z ∈ firstLagSubspace (E := E) (n := n)) ↔
      IsSiegelParabolicBlock M := by
  classical
  constructor
  · intro h i j
    have hz : Sum.elim (Pi.single j (1 : E)) 0 ∈ firstLagSubspace (E := E) (n := n) := rfl
    have hm := congrFun (mem_firstLagSubspace_iff.mp (h _ hz)) i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply] at hm
    simpa [Pi.single_apply] using hm
  · intro h z hz
    rw [mem_firstLagSubspace_iff] at hz ⊢
    ext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
    have h1 : ∑ j : n, M (Sum.inr i) (Sum.inl j) * z (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [h i j, zero_mul]
    have h2 : ∑ j : n, M (Sum.inr i) (Sum.inr j) * z (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hzj : z (Sum.inr j) = 0 := congrFun hz j
        rw [hzj, mul_zero]
    rw [h1, h2, add_zero]

/-- The Siegel Levi matrix $m_J(a) = \mathrm{diag}(a, J^{-1} (a^{-1})^* J)$ for $a \in
\mathrm{GL}_n(E)$. -/
noncomputable def siegelLeviMatrix {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    (J : Matrix n n E) (a : Matrix.GeneralLinearGroup n E) : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks (a : Matrix n n E) 0 0
    (J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J)

/-- Definitional formula for `UnitaryShimura.RallisDoubling.siegelLeviMatrix`. -/
theorem siegelLeviMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    (J : Matrix n n E) (a : Matrix.GeneralLinearGroup n E) :
    siegelLeviMatrix σ J a =
      Matrix.fromBlocks (a : Matrix n n E) 0 0
        (J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J) := rfl

/-- Identity law `siegelLeviMatrix σ J 1 = 1` when $\det J \in E^\times$. -/
theorem siegelLeviMatrix_one {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    {J : Matrix n n E} (hJ : IsUnit J.det) :
    siegelLeviMatrix σ J 1 = 1 := by
  rw [siegelLeviMatrix_def]
  simp only [inv_one, Units.val_one, sigmaConjTranspose_one, Matrix.mul_one,
    Matrix.nonsing_inv_mul J hJ]
  exact Matrix.fromBlocks_one

/-- Multiplicativity $m_J(a_1 a_2) = m_J(a_1) m_J(a_2)$ when $\det J \in E^\times$. -/
theorem siegelLeviMatrix_mul {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    {J : Matrix n n E} (hJ : IsUnit J.det) (a₁ a₂ : Matrix.GeneralLinearGroup n E) :
    siegelLeviMatrix σ J (a₁ * a₂) = siegelLeviMatrix σ J a₁ * siegelLeviMatrix σ J a₂ := by
  rw [siegelLeviMatrix_def, siegelLeviMatrix_def, siegelLeviMatrix_def, Matrix.fromBlocks_multiply]
  have hinv : (↑(a₁ * a₂)⁻¹ : Matrix n n E) = (↑a₂⁻¹ : Matrix n n E) * (↑a₁⁻¹ : Matrix n n E) := by
    rw [_root_.mul_inv_rev]
    rfl
  rw [hinv, sigmaConjTranspose_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  calc
    J⁻¹ * (sigmaConjTranspose σ (↑a₁⁻¹ : Matrix n n E) *
        sigmaConjTranspose σ (↑a₂⁻¹ : Matrix n n E)) * J
      = J⁻¹ * sigmaConjTranspose σ (↑a₁⁻¹ : Matrix n n E) * (J * J⁻¹) *
          sigmaConjTranspose σ (↑a₂⁻¹ : Matrix n n E) * J := by
      rw [Matrix.mul_nonsing_inv J hJ, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = (J⁻¹ * sigmaConjTranspose σ (↑a₁⁻¹ : Matrix n n E) * J) *
          (J⁻¹ * sigmaConjTranspose σ (↑a₂⁻¹ : Matrix n n E) * J) := by
      simp only [Matrix.mul_assoc]

/-- The Siegel unipotent matrix $u_{\mathrm{Sieg}}(b) = \begin{psmallmatrix} I & b \\ 0 & I
\end{psmallmatrix}$. -/
def siegelUnipotentMatrix {n : Type*} [DecidableEq n] (b : Matrix n n E) :
    Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks 1 b 0 1

/-- Definitional formula for `UnitaryShimura.RallisDoubling.siegelUnipotentMatrix`. -/
theorem siegelUnipotentMatrix_def {n : Type*} [DecidableEq n] (b : Matrix n n E) :
    siegelUnipotentMatrix b = Matrix.fromBlocks 1 b 0 1 := rfl

/-- Identity law `siegelUnipotentMatrix 0 = 1`. -/
@[scoped simp, scoped grind =]
theorem siegelUnipotentMatrix_zero {n : Type*} [DecidableEq n] :
    siegelUnipotentMatrix (0 : Matrix n n E) = 1 := Matrix.fromBlocks_one

/-- Additive group homomorphism law
$u_{\mathrm{Sieg}}(b_1 + b_2) = u_{\mathrm{Sieg}}(b_1) u_{\mathrm{Sieg}}(b_2)$. -/
theorem siegelUnipotentMatrix_add {n : Type*} [Fintype n] [DecidableEq n]
    (b₁ b₂ : Matrix n n E) :
    siegelUnipotentMatrix (b₁ + b₂) = siegelUnipotentMatrix b₁ * siegelUnipotentMatrix b₂ := by
  rw [siegelUnipotentMatrix_def, siegelUnipotentMatrix_def, siegelUnipotentMatrix_def,
    Matrix.fromBlocks_multiply]
  simp [add_comm]

/-- Every Siegel Levi matrix `siegelLeviMatrix σ J a` is Siegel block upper-triangular. -/
theorem isSiegelParabolicBlock_siegelLeviMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E →+* E) (J : Matrix n n E) (a : Matrix.GeneralLinearGroup n E) :
    IsSiegelParabolicBlock (siegelLeviMatrix σ J a) := fun _ _ ↦ rfl

/-- Every Siegel unipotent matrix `siegelUnipotentMatrix b` is Siegel block upper-triangular. -/
theorem isSiegelParabolicBlock_siegelUnipotentMatrix {n : Type*} [DecidableEq n]
    (b : Matrix n n E) :
    IsSiegelParabolicBlock (siegelUnipotentMatrix b) := fun _ _ ↦ rfl

/-- Every Siegel Levi matrix preserves `splitSiegelGram J` when $J$ is nonsingular and
$\varepsilon$-Hermitian. -/
theorem isUnitaryMatrix_siegelLeviMatrix {n : Type*} [Fintype n] [DecidableEq n] {σ : E →+* E}
    {ε : E} {J : Matrix n n E} (hσ : Function.Involutive σ) (hε2 : ε * ε = 1)
    (hJ : IsEpsHermitian σ ε J) (hdet : IsUnit J.det) (a : Matrix.GeneralLinearGroup n E) :
    IsUnitaryMatrix σ (splitSiegelGram J) (siegelLeviMatrix σ J a) := by
  set d : Matrix n n E := J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J
  have had : sigmaConjTranspose σ (a : Matrix n n E) * J * d = J := by
    calc
      sigmaConjTranspose σ (a : Matrix n n E) * J *
          (J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J)
        = (sigmaConjTranspose σ (a : Matrix n n E) * (J * J⁻¹) *
            sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E)) * J := by
        simp only [Matrix.mul_assoc]
      _ = sigmaConjTranspose σ ((↑a⁻¹ : Matrix n n E) * (a : Matrix n n E)) * J := by
        rw [Matrix.mul_nonsing_inv J hdet, Matrix.mul_one, ← sigmaConjTranspose_mul]
      _ = J := by
        have hmul : (↑a⁻¹ : Matrix n n E) * (a : Matrix n n E) = 1 := Units.inv_mul a
        rw [hmul, sigmaConjTranspose_one, Matrix.one_mul]
  have hda : sigmaConjTranspose σ d * J * (a : Matrix n n E) = J := by
    have hstar : sigmaConjTranspose σ ((sigmaConjTranspose σ (a : Matrix n n E) * J) * d) =
        sigmaConjTranspose σ J :=
      congrArg (sigmaConjTranspose σ) had
    rw [sigmaConjTranspose_mul (A := sigmaConjTranspose σ (a : Matrix n n E) * J) (B := d),
      sigmaConjTranspose_mul (A := sigmaConjTranspose σ (a : Matrix n n E)) (B := J),
      sigmaConjTranspose_involutive hσ, hJ] at hstar
    have hstar' : sigmaConjTranspose σ d * (ε • J * (a : Matrix n n E)) = ε • J := by
      simpa [Matrix.mul_assoc] using hstar
    calc
      sigmaConjTranspose σ d * J * (a : Matrix n n E)
        = (ε * ε) • (sigmaConjTranspose σ d * J * (a : Matrix n n E)) := by rw [hε2, one_smul]
      _ = ε • (sigmaConjTranspose σ d * (ε • J * (a : Matrix n n E))) := by
        rw [smul_mul_assoc, Matrix.mul_assoc, mul_smul_comm, smul_smul]
      _ = ε • (ε • J) := by rw [hstar']
      _ = J := by rw [smul_smul, hε2, one_smul]
  rw [isUnitaryMatrix_iff, splitSiegelGram_def, siegelLeviMatrix_def,
    sigmaConjTranspose_fromBlocks, sigmaConjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  change Matrix.fromBlocks 0 (sigmaConjTranspose σ (a : Matrix n n E) * J * d)
    (sigmaConjTranspose σ d * J * (a : Matrix n n E)) 0 = Matrix.fromBlocks 0 J J 0
  rw [had, hda]

/-- Unitary criterion for `siegelUnipotentMatrix b` on `splitSiegelGram J`:
$u_{\mathrm{Sieg}}(b) \in \mathrm{U}_\sigma(J_{\mathrm{split}}) \iff J b + b^* J = 0$. -/
theorem isUnitaryMatrix_siegelUnipotentMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E →+* E) (J b : Matrix n n E) :
    IsUnitaryMatrix σ (splitSiegelGram J) (siegelUnipotentMatrix b) ↔
      J * b + sigmaConjTranspose σ b * J = 0 := by
  rw [isUnitaryMatrix_iff, splitSiegelGram_def, siegelUnipotentMatrix_def,
    sigmaConjTranspose_fromBlocks, sigmaConjTranspose_one, sigmaConjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i j
  exact congrFun (congrFun h (Sum.inr i)) (Sum.inr j)

/-- Levi conjugation law on the Siegel unipotent radical:
$m_J(a)\,u_{\mathrm{Sieg}}(b)\,m_J(a^{-1}) = u_{\mathrm{Sieg}}(a b J^{-1} a^* J)$. -/
theorem siegelLeviMatrix_conj_siegelUnipotentMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E →+* E) {J : Matrix n n E} (hdet : IsUnit J.det) (a : Matrix.GeneralLinearGroup n E)
    (b : Matrix n n E) :
    siegelLeviMatrix σ J a * siegelUnipotentMatrix b * siegelLeviMatrix σ J a⁻¹ =
      siegelUnipotentMatrix
        ((a : Matrix n n E) * b * J⁻¹ * sigmaConjTranspose σ (a : Matrix n n E) * J) := by
  have hmul_a : (a : Matrix n n E) * (↑a⁻¹ : Matrix n n E) = 1 := Units.mul_inv a
  have hd_mul :
      (J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J) *
          (J⁻¹ * sigmaConjTranspose σ (a : Matrix n n E) * J) = 1 := by
    calc
      (J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J) *
          (J⁻¹ * sigmaConjTranspose σ (a : Matrix n n E) * J)
        = J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * (J * J⁻¹) *
            sigmaConjTranspose σ (a : Matrix n n E) * J := by
        simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (sigmaConjTranspose σ ((a : Matrix n n E) * (↑a⁻¹ : Matrix n n E))) * J := by
        rw [Matrix.mul_nonsing_inv J hdet, Matrix.mul_one, sigmaConjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hmul_a, sigmaConjTranspose_one, Matrix.mul_one, Matrix.nonsing_inv_mul J hdet]
  rw [siegelLeviMatrix_def, siegelUnipotentMatrix_def, siegelLeviMatrix_def, inv_inv,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, siegelUnipotentMatrix_def]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero, hd_mul, hmul_a]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Levi--unipotent semidirect decomposition of any Siegel block upper-triangular unitary matrix
$p = \begin{psmallmatrix} A & B \\ 0 & D \end{psmallmatrix} \in
\mathrm{U}_\sigma(J_{\mathrm{split}})$. -/
theorem siegelParabolic_levi_unipotent_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {σ : E →+* E} {ε : E} {J B D : Matrix n n E} (hσ : Function.Involutive σ) (hε2 : ε * ε = 1)
    (hJ : IsEpsHermitian σ ε J) (hdet : IsUnit J.det) (a : Matrix.GeneralLinearGroup n E)
    (hp : IsUnitaryMatrix σ (splitSiegelGram J) (Matrix.fromBlocks (a : Matrix n n E) B 0 D)) :
    Matrix.fromBlocks (a : Matrix n n E) B 0 D =
        siegelLeviMatrix σ J a * siegelUnipotentMatrix ((↑a⁻¹ : Matrix n n E) * B) ∧
      J * ((↑a⁻¹ : Matrix n n E) * B) +
        sigmaConjTranspose σ ((↑a⁻¹ : Matrix n n E) * B) * J = 0 := by
  have hp_eq := isUnitaryMatrix_iff _ _ _ |>.mp hp
  rw [splitSiegelGram_def, sigmaConjTranspose_fromBlocks, sigmaConjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hp_eq
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hp_eq
  have had : sigmaConjTranspose σ (a : Matrix n n E) * J * D = J := by
    ext i j
    exact congrFun (congrFun hp_eq (Sum.inl i)) (Sum.inr j)
  have hmul_a : (a : Matrix n n E) * (↑a⁻¹ : Matrix n n E) = 1 := Units.mul_inv a
  have hD : D = J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J := by
    calc
      D = (J⁻¹ * J) * D := by rw [Matrix.nonsing_inv_mul J hdet, Matrix.one_mul]
      _ = (J⁻¹ * (sigmaConjTranspose σ ((a : Matrix n n E) * (↑a⁻¹ : Matrix n n E)) * J)) * D := by
        rw [hmul_a, sigmaConjTranspose_one, Matrix.one_mul]
      _ = (J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E)) *
            (sigmaConjTranspose σ (a : Matrix n n E) * J * D) := by
        rw [sigmaConjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = J⁻¹ * sigmaConjTranspose σ (↑a⁻¹ : Matrix n n E) * J := by rw [had]
  have hdecomp : Matrix.fromBlocks (a : Matrix n n E) B 0 D =
      siegelLeviMatrix σ J a * siegelUnipotentMatrix ((↑a⁻¹ : Matrix n n E) * B) := by
    rw [siegelLeviMatrix_def, siegelUnipotentMatrix_def, Matrix.fromBlocks_multiply]
    have haB : (a : Matrix n n E) * ((↑a⁻¹ : Matrix n n E) * B) = B := by
      rw [← Matrix.mul_assoc, hmul_a, Matrix.one_mul]
    simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, haB, hD]
  refine ⟨hdecomp, ?_⟩
  have hlevi_inv : IsUnitaryMatrix σ (splitSiegelGram J) (siegelLeviMatrix σ J a⁻¹) :=
    isUnitaryMatrix_siegelLeviMatrix hσ hε2 hJ hdet a⁻¹
  have hprod : siegelLeviMatrix σ J a⁻¹ * Matrix.fromBlocks (a : Matrix n n E) B 0 D =
      siegelUnipotentMatrix ((↑a⁻¹ : Matrix n n E) * B) := by
    rw [hdecomp, ← Matrix.mul_assoc, ← siegelLeviMatrix_mul σ hdet, inv_mul_cancel,
      siegelLeviMatrix_one σ hdet, Matrix.one_mul]
  have huni : IsUnitaryMatrix σ (splitSiegelGram J)
      (siegelUnipotentMatrix ((↑a⁻¹ : Matrix n n E) * B)) := by
    rw [← hprod]
    exact hlevi_inv.mul hp
  exact (isUnitaryMatrix_siegelUnipotentMatrix_iff σ J ((↑a⁻¹ : Matrix n n E) * B)).mp huni

/-- **Exact Stabilizer Intersection Theorem** in doubling coordinates:
$\iota_{\mathrm{mat}}(g_1, g_2)$ maps $W^\Delta$ into $W^\Delta$ if and only if $g_1 = g_2$. -/
theorem diagBlockMatrix_stabilizes_diagSubspace_iff {n : Type*} [Fintype n]
    (g₁ g₂ : Matrix n n E) :
    (∀ z ∈ diagSubspace (E := E) (n := n),
        (diagBlockMatrix g₁ g₂).mulVec z ∈ diagSubspace (E := E) (n := n)) ↔
      g₁ = g₂ := by
  classical
  constructor
  · intro h
    ext i j
    have hz : diagEmbed (Pi.single j (1 : E)) ∈ diagSubspace (E := E) (n := n) := ⟨_, rfl⟩
    have hm := congrFun (mem_diagSubspace_iff.mp (h _ hz)) i
    rw [diagEmbed_apply, diagBlockMatrix_def, Matrix.fromBlocks_mulVec] at hm
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hm
  · rintro rfl z ⟨w, rfl⟩
    rw [diagEmbed_apply, diagBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp

end UnitaryShimura.RallisDoubling

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [Field E]

/-- Cayley conjugation of $\iota_{\mathrm{mat}}(g_1, g_2)$ into split Siegel coordinates has
lower-left block literally equal to $g_1 - g_2$. -/
theorem polConj_diagBlockMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (g₁ g₂ : Matrix n n E) :
    polMatrixInv (E := E) n * diagBlockMatrix g₁ g₂ * polMatrix (E := E) n =
      Matrix.fromBlocks ((2 : E)⁻¹ • (g₁ + g₂)) ((4 : E)⁻¹ • (g₁ - g₂))
        (g₁ - g₂) ((2 : E)⁻¹ • (g₁ + g₂)) := by
  have h4 : (4 : E)⁻¹ = (2 : E)⁻¹ * (2 : E)⁻¹ := by
    rw [show (4 : E) = 2 * 2 by ring, mul_inv]
  rw [polMatrixInv, diagBlockMatrix_def, polMatrix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 1
  · ext i j
    simp [smul_eq_mul, mul_add]
  · ext i j
    simp [smul_eq_mul, h4]
    ring
  · ext i j
    simp [sub_eq_add_neg]
  · ext i j
    simp [smul_eq_mul, mul_add]

/-- In split Siegel coordinates, $P_{\mathrm{pol}}^{-1} \iota_{\mathrm{mat}}(g_1, g_2)
P_{\mathrm{pol}}$ is block upper-triangular if and only if $g_1 = g_2$. -/
theorem isSiegelParabolicBlock_polConj_diagBlockMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (g₁ g₂ : Matrix n n E) :
    IsSiegelParabolicBlock
        (polMatrixInv (E := E) n * diagBlockMatrix g₁ g₂ * polMatrix (E := E) n) ↔
      g₁ = g₂ := by
  rw [polConj_diagBlockMatrix]
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i j
    exact sub_eq_zero.mp (h i j)
  · rintro rfl i j
    simp [Matrix.fromBlocks]

end UnitaryShimura.RallisDoubling

namespace UnitaryShimura.RallisDoubling

/-- Complex conjugation packaged as a ring automorphism $\mathbb{C} \simeq+* \mathbb{C}$. -/
def complexConjEquiv : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv

/-- Pointwise evaluation of `UnitaryShimura.RallisDoubling.complexConjEquiv`. -/
@[scoped simp, scoped grind =]
theorem complexConjEquiv_apply (z : ℂ) : complexConjEquiv z = (starRingEnd ℂ) z := rfl

/-- Rank-$1$ positive-definite Hermitian Gram matrix
$J_1 = (1) \in \mathrm{Mat}_{1 \times 1}(\mathbb{C})$. -/
def unitRankOneGram : Matrix (Fin 1) (Fin 1) ℂ := 1

/-- Definitional formula for `UnitaryShimura.RallisDoubling.unitRankOneGram`. -/
theorem unitRankOneGram_def : unitRankOneGram = 1 := rfl

/-- Rank-$1$ skew-Hermitian Gram matrix
$J_1^{\mathrm{skew}} = (i) \in \mathrm{Mat}_{1 \times 1}(\mathbb{C})$. -/
def skewImagRankOneGram : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![Complex.I]]

/-- Concrete ground producer 1 for `IsEpsHermitian`: `unitRankOneGram` is $1$-Hermitian with unit
determinant. -/
theorem isEpsHermitian_unitRankOneGram :
    IsEpsHermitian (complexConjEquiv : ℂ →+* ℂ) 1 unitRankOneGram ∧
      IsUnit unitRankOneGram.det := by
  refine ⟨?_, ?_⟩
  · rw [isEpsHermitian_iff, unitRankOneGram, sigmaConjTranspose_one, one_smul]
  · rw [unitRankOneGram, Matrix.det_one]
    exact isUnit_one

/-- Concrete ground producer 2 for `IsEpsHermitian`: `skewImagRankOneGram` is $(-1)$-Hermitian
(skew-Hermitian) with unit determinant. -/
theorem isEpsHermitian_skewImagRankOneGram :
    IsEpsHermitian (complexConjEquiv : ℂ →+* ℂ) (-1) skewImagRankOneGram ∧
      IsUnit skewImagRankOneGram.det := by
  refine ⟨?_, ?_⟩
  · rw [isEpsHermitian_iff]
    ext a b
    fin_cases a
    fin_cases b
    simp [skewImagRankOneGram, sigmaConjTranspose_apply, complexConjEquiv]
  · have hdet : skewImagRankOneGram.det = Complex.I := by simp [skewImagRankOneGram]
    rw [hdet]
    exact Complex.I_ne_zero.isUnit

end UnitaryShimura.RallisDoubling
