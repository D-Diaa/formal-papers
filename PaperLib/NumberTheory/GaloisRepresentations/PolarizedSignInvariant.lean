module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intrinsic Symmetry Signs of Polarized Conjugate-Self-Dual Galois Representations

This module develops the algebraic and representation-theoretic theory of intrinsic symmetry signs
attached to conjugate-self-dual representations and proves Theorem 1.1 of J. Bellaïche and
G. Chenevier (*The sign of Galois representations attached to automorphic forms for unitary
groups*, Compos. Math. 147 (2011), 1337–1352) together with its dictionary to the extended-group
oddness condition of L. Clozel, M. Harris, and R. Taylor (*Automorphy for some `l`-adic lifts of
automorphic mod `l` Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), §2.1):

1. **Nondegenerate matrix bilinear pairings**: constructs `matrixBilinPair J` on `Fin n → K`,
   proves `matrixBilinPair_swap`, `matrixBilinPair_congr`, `matrixBilinPair_inj`, and equivalences
   between `LinearMap.SeparatingLeft`, `LinearMap.SeparatingRight`, and `IsUnit J.det`.
2. **Characteristic-zero signs and transpose projections**: proves `two_ne_zero_charZero`,
   `one_ne_neg_one_charZero`, and `sq_eq_one_iff_sign`, defines `symPart` and `skewPart`, and
   establishes unique transpose decomposition, `transpose_sign_unique`, `transpose_sign_dichotomy`.
3. **Conjugate-self-dual polarized pairings and Schur uniqueness**: defines `IsPolarizedPairing`,
   `polarizedSubmodule`, `HasSymmetrySign`, `IsSchurIrreducible`, `commutantSubmodule`, and
   `IsOuterConjCompat`, proving `hasSymmetrySign_iff_pair`, `schur_polarized_unique`, and
   `intrinsic_symmetry_sign_unique`.
4. **Clozel–Harris–Taylor dictionary and Bellaïche–Chenevier Theorem 1.1**: defines
   `HasChtMultiplier`, `asaiParityExp`, `asaiSwapOp`, `twistedAsaiConjOp`, `asaiInvariantSubmodule`,
   and `HasAsaiPoleAtOne`, proving `sign_eq_one_iff_cht_odd`, `bellaiche_chenevier_sign`, and
   `bellaiche_chenevier_cht_odd` for all `1 ≤ n`.
5. **Closed rational ground configurations and sharpness counterexamples**: defines pure data
   `PolarizedRepConfig` with `PolarizedConfigValid` and `HasCanonicalAsaiConfig`, constructs
   `symplecticRankTwoConfig` and `orthogonalRankThreeConfig` over `ℚ`, and proves four sharpness
   counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.PolarizedSignInvariant

open Matrix

/-! ### 1. Nondegenerate Matrix Bilinear Pairings and Transpose Symmetry -/

section MatrixBilinPair

variable {n : ℕ} {K : Type*} [Field K]

/-- The `K`-bilinear form `(x, y) ↦ x ⬝ᵥ (J *ᵥ y)` on `Fin n → K` associated with `J`. -/
def matrixBilinPair (J : Matrix (Fin n) (Fin n) K) : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ x ⬝ᵥ (J *ᵥ y)
      map_add' := fun y₁ y₂ ↦ by rw [mulVec_add, dotProduct_add]
      map_smul' := fun c y ↦ by rw [mulVec_smul, dotProduct_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ add_dotProduct x₁ x₂ (J *ᵥ y)
  map_smul' c x := LinearMap.ext fun y ↦ smul_dotProduct c x (J *ᵥ y)

/-- Pointwise evaluation of `matrixBilinPair J` as `x ⬝ᵥ (J *ᵥ y)`. -/
@[scoped simp] theorem matrixBilinPair_apply (J : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    matrixBilinPair J x y = x ⬝ᵥ (J *ᵥ y) := rfl

/-- The zero matrix induces the identically zero bilinear pairing. -/
@[scoped simp] theorem matrixBilinPair_zero : matrixBilinPair (0 : Matrix (Fin n) (Fin n) K) = 0 :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    rw [matrixBilinPair_apply, zero_mulVec, dotProduct_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]

/-- The identity matrix induces the standard dot-product pairing `x ⬝ᵥ y`. -/
@[scoped simp] theorem matrixBilinPair_one (x y : Fin n → K) :
    matrixBilinPair (1 : Matrix (Fin n) (Fin n) K) x y = x ⬝ᵥ y := by
  rw [matrixBilinPair_apply, one_mulVec]

/-- Additivity of `matrixBilinPair` in the defining matrix `J`. -/
theorem matrixBilinPair_add (J₁ J₂ : Matrix (Fin n) (Fin n) K) :
    matrixBilinPair (J₁ + J₂) = matrixBilinPair J₁ + matrixBilinPair J₂ :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [matrixBilinPair_apply, LinearMap.add_apply, add_mulVec, dotProduct_add]

/-- Scalar linearity of `matrixBilinPair` in the defining matrix `J`. -/
theorem matrixBilinPair_smul (c : K) (J : Matrix (Fin n) (Fin n) K) :
    matrixBilinPair (c • J) = c • matrixBilinPair J :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [matrixBilinPair_apply, LinearMap.smul_apply, smul_mulVec, dotProduct_smul,
      smul_eq_mul]

/-- Negation covariance of `matrixBilinPair` in the defining matrix `J`. -/
theorem matrixBilinPair_neg (J : Matrix (Fin n) (Fin n) K) :
    matrixBilinPair (-J) = -matrixBilinPair J :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [matrixBilinPair_apply, LinearMap.neg_apply, neg_mulVec, dotProduct_neg]

/-- Subtraction linearity of `matrixBilinPair` in the defining matrix `J`. -/
theorem matrixBilinPair_sub (J₁ J₂ : Matrix (Fin n) (Fin n) K) :
    matrixBilinPair (J₁ - J₂) = matrixBilinPair J₁ - matrixBilinPair J₂ :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [matrixBilinPair_apply, LinearMap.sub_apply, sub_mulVec, dotProduct_sub]

/-- Evaluating `matrixBilinPair J` on standard basis vectors recovers the `(i, j)` matrix entry. -/
@[scoped simp] theorem matrixBilinPair_single (J : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    matrixBilinPair J (Pi.single i 1) (Pi.single j 1) = J i j := by
  simp [matrixBilinPair_apply, mulVec_single]

/-- Private entrywise equality criterion for matrices from bilinear values. -/
private theorem mat_eq_pair {J₁ J₂ : Matrix (Fin n) (Fin n) K}
    (h : ∀ x y : Fin n → K, matrixBilinPair J₁ x y = matrixBilinPair J₂ x y) : J₁ = J₂ := by
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rwa [matrixBilinPair_single, matrixBilinPair_single] at hij

/-- Two `n × n` matrices induce the same bilinear form if and only if they are equal. -/
theorem matrixBilinPair_inj (J₁ J₂ : Matrix (Fin n) (Fin n) K) :
    matrixBilinPair J₁ = matrixBilinPair J₂ ↔ J₁ = J₂ :=
  ⟨fun h ↦ mat_eq_pair fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h x) y,
    fun h ↦ by rw [h]⟩

/-- `matrixBilinPair J` vanishes if and only if `J = 0`. -/
theorem matrixBilinPair_eq_zero_iff (J : Matrix (Fin n) (Fin n) K) :
    matrixBilinPair J = 0 ↔ J = 0 := by
  rw [← matrixBilinPair_zero, matrixBilinPair_inj]

/-- Swapping arguments in `matrixBilinPair J` replaces `J` by its transpose `Jᵀ`. -/
theorem matrixBilinPair_swap (J : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    matrixBilinPair J y x = matrixBilinPair Jᵀ x y := by
  rw [matrixBilinPair_apply, matrixBilinPair_apply, dotProduct_mulVec, dotProduct_comm,
    mulVec_transpose]

/-- Congruence identity for `matrixBilinPair (Aᵀ * J * B)` applied to `x` and `y`. -/
theorem matrixBilinPair_congr (A J B : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    matrixBilinPair (Aᵀ * J * B) x y = matrixBilinPair J (A *ᵥ x) (B *ᵥ y) := by
  rw [matrixBilinPair_apply, matrixBilinPair_apply, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Left congruence specialization `matrixBilinPair (Aᵀ * J) x y = matrixBilinPair J (A *ᵥ x) y`. -/
theorem matrixBilinPair_congr_left (A J : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    matrixBilinPair (Aᵀ * J) x y = matrixBilinPair J (A *ᵥ x) y := by
  simpa only [Matrix.mul_one, one_mulVec] using matrixBilinPair_congr A J 1 x y

/-- Private vector vanishing helper from vanishing against all standard basis vectors. -/
private theorem vec_eq_dot {v : Fin n → K} (hv : ∀ x : Fin n → K, x ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hi := hv (Pi.single i 1)
  rwa [single_dotProduct, one_mul] at hi

/-- If `J` has invertible determinant, then `matrixBilinPair J` is left-separating. -/
theorem separatingLeft_matrixBilinPair {J : Matrix (Fin n) (Fin n) K} (hJ : IsUnit J.det) :
    (matrixBilinPair J).SeparatingLeft := by
  intro x hx
  ext i
  have hy := hx (J⁻¹ *ᵥ Pi.single i 1)
  rwa [matrixBilinPair_apply, mulVec_mulVec, Matrix.mul_nonsing_inv J hJ,
    one_mulVec, dotProduct_single, mul_one] at hy

/-- If `J` has invertible determinant, then `matrixBilinPair J` is right-separating. -/
theorem separatingRight_matrixBilinPair {J : Matrix (Fin n) (Fin n) K} (hJ : IsUnit J.det) :
    (matrixBilinPair J).SeparatingRight := by
  intro y hy
  have hJy : J *ᵥ y = 0 := vec_eq_dot fun x ↦ by simpa only [matrixBilinPair_apply] using hy x
  calc
    y = (J⁻¹ * J) *ᵥ y := by rw [Matrix.nonsing_inv_mul J hJ, one_mulVec]
    _ = J⁻¹ *ᵥ (J *ᵥ y) := (mulVec_mulVec y J⁻¹ J).symm
    _ = 0 := by rw [hJy, mulVec_zero]

/-- Conversely, right-separation of `matrixBilinPair J` over a field implies `IsUnit J.det`. -/
theorem isUnit_det_of_separatingRight {J : Matrix (Fin n) (Fin n) K}
    (hsep : (matrixBilinPair J).SeparatingRight) : IsUnit J.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro y₁ y₂ hy
  have hdiff : J *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
  refine sub_eq_zero.mp (hsep (y₁ - y₂) fun x ↦ ?_)
  rw [matrixBilinPair_apply, hdiff, dotProduct_zero]

/-- Conversely, left-separation of `matrixBilinPair J` over a field implies `IsUnit J.det`. -/
theorem isUnit_det_of_separatingLeft {J : Matrix (Fin n) (Fin n) K}
    (hsep : (matrixBilinPair J).SeparatingLeft) : IsUnit J.det := by
  have hr : (matrixBilinPair Jᵀ).SeparatingRight := fun x hx ↦
    hsep x fun y ↦ (matrixBilinPair_swap J y x).trans (hx y)
  have hdetT : IsUnit Jᵀ.det := isUnit_det_of_separatingRight hr
  rwa [det_transpose] at hdetT

/-- Equivalence between left-separation of `matrixBilinPair J` and `IsUnit J.det`. -/
theorem separatingLeft_iff_isUnit_det (J : Matrix (Fin n) (Fin n) K) :
    (matrixBilinPair J).SeparatingLeft ↔ IsUnit J.det :=
  ⟨isUnit_det_of_separatingLeft, separatingLeft_matrixBilinPair⟩

/-- Equivalence between right-separation of `matrixBilinPair J` and `IsUnit J.det`. -/
theorem separatingRight_iff_isUnit_det (J : Matrix (Fin n) (Fin n) K) :
    (matrixBilinPair J).SeparatingRight ↔ IsUnit J.det :=
  ⟨isUnit_det_of_separatingRight, separatingRight_matrixBilinPair⟩

/-- Equivalence between left-separation and right-separation of `matrixBilinPair J` over `K`. -/
theorem separatingLeft_iff_right (J : Matrix (Fin n) (Fin n) K) :
    (matrixBilinPair J).SeparatingLeft ↔ (matrixBilinPair J).SeparatingRight := by
  rw [separatingLeft_iff_isUnit_det, separatingRight_iff_isUnit_det]

end MatrixBilinPair

/-! ### 2. Characteristic-Zero Involutive Signs and Symmetric/Skew Decomposition -/

section SignAndDecomposition

variable {n : ℕ} {K : Type*} [Field K]

/-- In characteristic zero, `2` is nonzero in `K`. -/
theorem two_ne_zero_charZero [CharZero K] : (2 : K) ≠ 0 := by norm_num

/-- In characteristic zero, the signs `1` and `-1` are distinct in `K`. -/
theorem one_ne_neg_one_charZero [CharZero K] : (1 : K) ≠ -1 := by
  intro h
  have htwo : (2 : K) = 0 := by
    calc
      (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by nth_rw 1 [h]
      _ = 0 := neg_add_cancel 1
  exact two_ne_zero_charZero htwo

/-- Over a field, `s ^ 2 = 1` holds if and only if `s = 1` or `s = -1`. -/
theorem sq_eq_one_iff_sign (s : K) : s ^ 2 = 1 ↔ s = 1 ∨ s = -1 := sq_eq_one_iff

/-- Symmetric projection `(2 : K)⁻¹ • (M + Mᵀ)` of an `n × n` matrix in characteristic zero. -/
noncomputable def symPart [CharZero K] (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (Units.mk0 (2 : K) two_ne_zero_charZero).inv • (M + Mᵀ)

/-- Skew-symmetric projection `(2 : K)⁻¹ • (M - Mᵀ)` of an `n × n` matrix in characteristic zero. -/
noncomputable def skewPart [CharZero K] (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (Units.mk0 (2 : K) two_ne_zero_charZero).inv • (M - Mᵀ)

/-- Private scalar-unit unfolding for `symPart`. -/
private theorem symPart_eq [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    symPart M = (2 : K)⁻¹ • (M + Mᵀ) := rfl

/-- Private scalar-unit unfolding for `skewPart`. -/
private theorem skewPart_eq [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    skewPart M = (2 : K)⁻¹ • (M - Mᵀ) := rfl

/-- The symmetric part `symPart M` is invariant under matrix transpose. -/
@[scoped simp] theorem symPart_transpose [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    (symPart M)ᵀ = symPart M := by
  rw [symPart_eq, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- The skew-symmetric part `skewPart M` is negated under matrix transpose. -/
@[scoped simp] theorem skewPart_transpose [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    (skewPart M)ᵀ = -skewPart M := by
  rw [skewPart_eq, transpose_smul, transpose_sub, transpose_transpose,
    ← smul_neg, neg_sub]

/-- Every `n × n` matrix in characteristic zero equals `symPart M + skewPart M`. -/
theorem symPart_add_skewPart [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    symPart M + skewPart M = M := by
  rw [symPart_eq, skewPart_eq, ← smul_add, add_add_sub_cancel,
    ← two_smul K M, smul_smul, inv_mul_cancel₀ two_ne_zero_charZero, one_smul]

/-- Uniqueness of the decomposition into transpose-symmetric and transpose-skew matrices. -/
theorem eq_symPart_and_skewPart [CharZero K] {M S A : Matrix (Fin n) (Fin n) K}
    (hS : Sᵀ = S) (hA : Aᵀ = -A) (hsum : S + A = M) :
    S = symPart M ∧ A = skewPart M := by
  have hMT : Mᵀ = S - A := by rw [← hsum, transpose_add, hS, hA, sub_eq_add_neg]
  constructor
  · rw [symPart_eq, hMT, ← hsum, add_add_sub_cancel, ← two_smul K S, smul_smul,
      inv_mul_cancel₀ two_ne_zero_charZero, one_smul]
  · rw [skewPart_eq, hMT, ← hsum, add_sub_sub_cancel, ← two_smul K A, smul_smul,
      inv_mul_cancel₀ two_ne_zero_charZero, one_smul]

/-- A matrix equals its symmetric part if and only if `Mᵀ = M`. -/
theorem symPart_eq_self_iff [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    symPart M = M ↔ Mᵀ = M :=
  ⟨fun h ↦ by rw [← h, symPart_transpose],
    fun h ↦ (eq_symPart_and_skewPart h (by simp) (add_zero M)).1.symm⟩

/-- A matrix equals its skew-symmetric part if and only if `Mᵀ = -M`. -/
theorem skewPart_eq_self_iff [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    skewPart M = M ↔ Mᵀ = -M :=
  ⟨fun h ↦ by rw [← h, skewPart_transpose],
    fun h ↦ (eq_symPart_and_skewPart (by simp) h (zero_add M)).2.symm⟩

/-- Private nonzero-matrix scalar cancellation over a field. -/
private theorem scalar_eq_smul {J : Matrix (Fin n) (Fin n) K} (hJ : J ≠ 0) {a b : K}
    (hab : a • J = b • J) : a = b := by
  have hsub : (a - b) • J = 0 := by rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | hJzero
  · exact sub_eq_zero.mp hzero
  · exact False.elim (hJ hJzero)

/-- Uniqueness of transpose symmetry scalar: `J ≠ 0`, `Jᵀ = s₁ • J`, and `Jᵀ = s₂ • J` give
`s₁ = s₂`. -/
theorem transpose_sign_unique {J : Matrix (Fin n) (Fin n) K} (hJ : J ≠ 0) {s₁ s₂ : K}
    (h₁ : Jᵀ = s₁ • J) (h₂ : Jᵀ = s₂ • J) : s₁ = s₂ :=
  scalar_eq_smul hJ (h₁.symm.trans h₂)

/-- Double-transpose involutivity: if `J ≠ 0` and `Jᵀ = s • J`, then `s ^ 2 = 1`. -/
theorem transpose_sign_sq_eq_one {J : Matrix (Fin n) (Fin n) K} (hJ : J ≠ 0) {s : K}
    (hs : Jᵀ = s • J) : s ^ 2 = 1 := by
  have hJJ : (s ^ 2) • J = (1 : K) • J := by
    calc
      (s ^ 2) • J = s • (s • J) := by rw [sq, mul_smul]
      _ = s • Jᵀ := by rw [hs]
      _ = (s • J)ᵀ := (transpose_smul s J).symm
      _ = (Jᵀ)ᵀ := by rw [hs]
      _ = (1 : K) • J := by rw [transpose_transpose, one_smul]
  exact scalar_eq_smul hJ hJJ

/-- Transpose symmetry dichotomy: a nonzero matrix with `Jᵀ = s • J` satisfies `s = 1 ∨ s = -1`. -/
theorem transpose_sign_dichotomy {J : Matrix (Fin n) (Fin n) K} (hJ : J ≠ 0) {s : K}
    (hs : Jᵀ = s • J) : s = 1 ∨ s = -1 :=
  (sq_eq_one_iff_sign s).mp (transpose_sign_sq_eq_one hJ hs)

end SignAndDecomposition

/-! ### 3. Conjugate-Self-Dual Equivariant Pairings and Schur Uniqueness -/

section PolarizedPairingsAndSchur

variable {G : Type*} {n : ℕ} {K : Type*} [Field K]

/-- Equivariant polarized pairing relation `(ρ (conjG g))ᵀ * J * ρ g = μ g • J`. -/
def IsPolarizedPairing (ρ : G → Matrix (Fin n) (Fin n) K) (conjG : G → G) (μ : G → K)
    (J : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ g : G, (ρ (conjG g))ᵀ * J * ρ g = μ g • J

/-- The `K`-submodule of all matrices `J` satisfying `IsPolarizedPairing ρ conjG μ J`. -/
def polarizedSubmodule (ρ : G → Matrix (Fin n) (Fin n) K) (conjG : G → G) (μ : G → K) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { J | IsPolarizedPairing ρ conjG μ J }
  zero_mem' g := by simp
  add_mem' {J₁ J₂} h₁ h₂ g := by rw [Matrix.mul_add, Matrix.add_mul, h₁ g, h₂ g, smul_add]
  smul_mem' c {J} hJ g := by rw [Matrix.mul_smul, Matrix.smul_mul, hJ g, smul_comm]

/-- Membership in `polarizedSubmodule ρ conjG μ` is equivalent to `IsPolarizedPairing`. -/
@[scoped simp] theorem mem_polarizedSubmodule (ρ : G → Matrix (Fin n) (Fin n) K)
    (conjG : G → G) (μ : G → K) (J : Matrix (Fin n) (Fin n) K) :
    J ∈ polarizedSubmodule ρ conjG μ ↔ IsPolarizedPairing ρ conjG μ J := Iff.rfl

/-- Characterization of `IsPolarizedPairing` in terms of `matrixBilinPair J`. -/
theorem isPolarizedPairing_iff_bilin (ρ : G → Matrix (Fin n) (Fin n) K) (conjG : G → G)
    (μ : G → K) (J : Matrix (Fin n) (Fin n) K) :
    IsPolarizedPairing ρ conjG μ J ↔
      ∀ (g : G) (x y : Fin n → K),
        matrixBilinPair J (ρ (conjG g) *ᵥ x) (ρ g *ᵥ y) = μ g * matrixBilinPair J x y := by
  constructor
  · intro h g x y
    rw [← matrixBilinPair_congr, h g, matrixBilinPair_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul]
  · intro h g
    exact mat_eq_pair fun x y ↦ by
      rw [matrixBilinPair_congr, h g x y, matrixBilinPair_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul]

/-- Scalar multiples of a polarized pairing remain polarized pairings. -/
theorem isPolarizedPairing_smul {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G} {μ : G → K}
    {J : Matrix (Fin n) (Fin n) K} (c : K) (hJ : IsPolarizedPairing ρ conjG μ J) :
    IsPolarizedPairing ρ conjG μ (c • J) :=
  (polarizedSubmodule ρ conjG μ).smul_mem c hJ

/-- The right kernel of any polarized pairing `J` is invariant under `ρ g` when `ρ (conjG g)` is
invertible. -/
theorem mulVec_eq_zero_of_polarized {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {J : Matrix (Fin n) (Fin n) K}
    (hp : IsPolarizedPairing ρ conjG μ J) (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det)
    {v : Fin n → K} (hv : J *ᵥ v = 0) (g : G) : J *ᵥ (ρ g *ᵥ v) = 0 := by
  have hcT : IsUnit (ρ (conjG g))ᵀ.det := (det_transpose (ρ (conjG g))).symm ▸ hρ g
  have hmul : ((ρ (conjG g))ᵀ * J * ρ g) *ᵥ v = (μ g • J) *ᵥ v := by rw [hp g]
  rw [smul_mulVec, hv, smul_zero, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hmul
  calc
    J *ᵥ (ρ g *ᵥ v) = ((ρ (conjG g))ᵀ⁻¹ * (ρ (conjG g))ᵀ) *ᵥ (J *ᵥ (ρ g *ᵥ v)) := by
      rw [Matrix.nonsing_inv_mul (ρ (conjG g))ᵀ hcT, one_mulVec]
    _ = (ρ (conjG g))ᵀ⁻¹ *ᵥ ((ρ (conjG g))ᵀ *ᵥ (J *ᵥ (ρ g *ᵥ v))) :=
      (mulVec_mulVec (J *ᵥ (ρ g *ᵥ v)) (ρ (conjG g))ᵀ⁻¹ (ρ (conjG g))ᵀ).symm
    _ = 0 := by rw [hmul, mulVec_zero]

/-- Conjugate-self-dual symmetry sign relation `Jᵀ = s • (cSqᵀ * J)` relative to `cSq`. -/
def HasSymmetrySign (cSq J : Matrix (Fin n) (Fin n) K) (s : K) : Prop :=
  Jᵀ = s • (cSqᵀ * J)

/-- Bilinear-form characterization of `HasSymmetrySign cSq J s`. -/
theorem hasSymmetrySign_iff_pair (cSq J : Matrix (Fin n) (Fin n) K) (s : K) :
    HasSymmetrySign cSq J s ↔
      ∀ x y : Fin n → K, matrixBilinPair J y x = s * matrixBilinPair J (cSq *ᵥ x) y := by
  constructor
  · intro hs x y
    rw [matrixBilinPair_swap, hs, matrixBilinPair_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, matrixBilinPair_congr_left]
  · intro h
    exact mat_eq_pair fun x y ↦ by
      rw [← matrixBilinPair_swap, h x y, matrixBilinPair_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, matrixBilinPair_congr_left]

/-- Nonzero scalar rescaling of `J` preserves `HasSymmetrySign cSq J s`. -/
theorem hasSymmetrySign_smul_iff {cSq J : Matrix (Fin n) (Fin n) K} {c s : K} (hc : c ≠ 0) :
    HasSymmetrySign cSq (c • J) s ↔ HasSymmetrySign cSq J s := by
  unfold HasSymmetrySign
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [transpose_smul, Matrix.mul_smul, smul_comm s c] at h
    exact (smul_right_inj hc).mp h
  · rw [transpose_smul, Matrix.mul_smul, smul_comm s c, h]

/-- Private helper: `cSqᵀ * J ≠ 0` whenever `IsUnit cSq.det` and `J ≠ 0`. -/
private theorem mul_ne_zero {cSq J : Matrix (Fin n) (Fin n) K}
    (hcSq : IsUnit cSq.det) (hJ : J ≠ 0) : cSqᵀ * J ≠ 0 := by
  intro hzero
  have hcT : IsUnit cSqᵀ.det := by rwa [det_transpose]
  have hJzero : J = 0 := by
    calc
      J = (cSqᵀ⁻¹ * cSqᵀ) * J := by rw [Matrix.nonsing_inv_mul cSqᵀ hcT, Matrix.one_mul]
      _ = cSqᵀ⁻¹ * (cSqᵀ * J) := Matrix.mul_assoc cSqᵀ⁻¹ cSqᵀ J
      _ = 0 := by rw [hzero, Matrix.mul_zero]
  exact hJ hJzero

/-- Uniqueness of the symmetry sign `s` for a nonzero matrix `J` and invertible `cSq`. -/
theorem hasSymmetrySign_unique {cSq J : Matrix (Fin n) (Fin n) K}
    (hcSq : IsUnit cSq.det) (hJ : J ≠ 0) {s₁ s₂ : K}
    (h₁ : HasSymmetrySign cSq J s₁) (h₂ : HasSymmetrySign cSq J s₂) : s₁ = s₂ :=
  scalar_eq_smul (mul_ne_zero hcSq hJ) (h₁.symm.trans h₂)

/-- Double-transpose involutivity: if `J ≠ 0`, `cSqᵀ * J * cSq = J`, and `HasSymmetrySign cSq J s`,
then `s ^ 2 = 1`. -/
theorem hasSymmetrySign_sq_eq_one {cSq J : Matrix (Fin n) (Fin n) K}
    (hJ : J ≠ 0) (hcompat : cSqᵀ * J * cSq = J) {s : K} (hs : HasSymmetrySign cSq J s) :
    s ^ 2 = 1 := by
  have hJJ : (s ^ 2) • J = (1 : K) • J := by
    calc
      (s ^ 2) • J = (s ^ 2) • (cSqᵀ * J * cSq) := by rw [hcompat]
      _ = s • ((s • (cSqᵀ * J)) * cSq) := by rw [sq, mul_smul, Matrix.smul_mul]
      _ = s • (Jᵀ * cSq) := by rw [← hs]
      _ = (s • (cSqᵀ * J))ᵀ := by rw [transpose_smul, transpose_mul, transpose_transpose]
      _ = (Jᵀ)ᵀ := by rw [← hs]
      _ = (1 : K) • J := by rw [transpose_transpose, one_smul]
  exact scalar_eq_smul hJ hJJ

/-- Sign dichotomy: if `J ≠ 0`, `cSqᵀ * J * cSq = J`, and `HasSymmetrySign cSq J s`, then
`s = 1 ∨ s = -1`. -/
theorem hasSymmetrySign_dichotomy {cSq J : Matrix (Fin n) (Fin n) K}
    (hJ : J ≠ 0) (hcompat : cSqᵀ * J * cSq = J) {s : K} (hs : HasSymmetrySign cSq J s) :
    s = 1 ∨ s = -1 :=
  (sq_eq_one_iff_sign s).mp (hasSymmetrySign_sq_eq_one hJ hcompat hs)

/-- Private helper: on `Fin n` with `1 ≤ n`, any matrix with invertible determinant is nonzero. -/
private theorem mat_ne_zero {n : ℕ} (hn : 1 ≤ n) {J : Matrix (Fin n) (Fin n) K}
    (hJ : IsUnit J.det) : J ≠ 0 := by
  intro hzero
  let i₀ : Fin n := ⟨0, by omega⟩
  have h1 := congrArg (fun M ↦ M i₀ i₀) (Matrix.mul_nonsing_inv J hJ)
  rw [hzero, Matrix.zero_mul] at h1
  simp at h1

/-- Schur irreducibility (centralizer scalar rigidity): every matrix commuting with all `ρ g` is a
scalar multiple of `1`. -/
def IsSchurIrreducible (ρ : G → Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) K, (∀ g : G, T * ρ g = ρ g * T) → ∃ α : K, T = α • 1

/-- The `K`-submodule of matrices commuting with every `ρ g` (the endomorphism commutant). -/
def commutantSubmodule (ρ : G → Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { T | ∀ g : G, T * ρ g = ρ g * T }
  zero_mem' g := by simp
  add_mem' {T₁ T₂} h₁ h₂ g := by rw [Matrix.add_mul, Matrix.mul_add, h₁ g, h₂ g]
  smul_mem' c {T} hT g := by rw [Matrix.smul_mul, Matrix.mul_smul, hT g]

/-- Membership in `commutantSubmodule ρ` is pointwise commutation with `ρ`. -/
@[scoped simp] theorem mem_commutantSubmodule (ρ : G → Matrix (Fin n) (Fin n) K)
    (T : Matrix (Fin n) (Fin n) K) :
    T ∈ commutantSubmodule ρ ↔ ∀ g : G, T * ρ g = ρ g * T := Iff.rfl

/-- Characterization of `IsSchurIrreducible ρ` via `commutantSubmodule ρ = Submodule.span K {1}`. -/
theorem commutantSubmodule_eq_span_one (ρ : G → Matrix (Fin n) (Fin n) K) :
    IsSchurIrreducible ρ ↔ commutantSubmodule ρ = Submodule.span K {1} := by
  constructor
  · intro hschur
    ext T
    rw [mem_commutantSubmodule, Submodule.mem_span_singleton]
    refine ⟨fun hT ↦ ?_, ?_⟩
    · obtain ⟨α, rfl⟩ := hschur T hT
      exact ⟨α, rfl⟩
    · rintro ⟨α, rfl⟩ g
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · intro hspan T hT
    have hmem : T ∈ Submodule.span K {(1 : Matrix (Fin n) (Fin n) K)} := by
      rwa [← hspan, mem_commutantSubmodule]
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨α, hα.symm⟩

/-- Intertwiner commutation: if `J₁` and `J₂` are polarized pairings for `(ρ, conjG, μ)`,
`IsUnit J₁.det`, and `IsUnit (ρ (conjG g)).det`, any `T` with `J₁ * T = J₂` commutes with `ρ g`. -/
theorem intertwiner_comm_of_polarized {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {J₁ J₂ T : Matrix (Fin n) (Fin n) K}
    (hJ₁ : IsUnit J₁.det) (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det)
    (hp₁ : IsPolarizedPairing ρ conjG μ J₁) (hp₂ : IsPolarizedPairing ρ conjG μ J₂)
    (hT : J₁ * T = J₂) (g : G) : T * ρ g = ρ g * T := by
  let A : Matrix (Fin n) (Fin n) K := (ρ (conjG g))ᵀ * J₁
  have hAdet : IsUnit A.det := by
    rw [show A = (ρ (conjG g))ᵀ * J₁ from rfl, det_mul, det_transpose]
    exact (hρ g).mul hJ₁
  have hmul : A * (T * ρ g) = A * (ρ g * T) := by
    calc
      A * (T * ρ g) = (ρ (conjG g))ᵀ * (J₁ * T) * ρ g := by
        simp only [A, Matrix.mul_assoc]
      _ = (ρ (conjG g))ᵀ * J₂ * ρ g := by rw [hT]
      _ = μ g • (J₁ * T) := by rw [hp₂ g, hT]
      _ = ((ρ (conjG g))ᵀ * J₁ * ρ g) * T := by rw [hp₁ g, Matrix.smul_mul]
      _ = A * (ρ g * T) := by
        simp only [A, Matrix.mul_assoc]
  calc
    T * ρ g = (A⁻¹ * A) * (T * ρ g) := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]
    _ = A⁻¹ * (A * (T * ρ g)) := Matrix.mul_assoc A⁻¹ A (T * ρ g)
    _ = A⁻¹ * (A * (ρ g * T)) := by rw [hmul]
    _ = (A⁻¹ * A) * (ρ g * T) := (Matrix.mul_assoc A⁻¹ A (ρ g * T)).symm
    _ = ρ g * T := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]

/-- **Schur Uniqueness of Polarized Pairings**: for a Schur-irreducible `ρ` of rank `1 ≤ n`, any
polarized pairing `J₂` is a unique scalar multiple `J₂ = α • J₁` of a nondegenerate one `J₁`. -/
theorem schur_polarized_unique {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G} {μ : G → K}
    {J₁ J₂ : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hJ₁ : IsUnit J₁.det) (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det)
    (hp₁ : IsPolarizedPairing ρ conjG μ J₁) (hp₂ : IsPolarizedPairing ρ conjG μ J₂) :
    ∃! α : K, J₂ = α • J₁ := by
  let T : Matrix (Fin n) (Fin n) K := J₁⁻¹ * J₂
  have hJ₁T : J₁ * T = J₂ := by
    dsimp [T]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv J₁ hJ₁, Matrix.one_mul]
  obtain ⟨α, hα⟩ := hschur T (intertwiner_comm_of_polarized hJ₁ hρ hp₁ hp₂ hJ₁T)
  have hαJ : J₂ = α • J₁ := by rw [← hJ₁T, hα, Matrix.mul_smul, Matrix.mul_one]
  exact ⟨α, hαJ, fun β hβ ↦ scalar_eq_smul (mat_ne_zero hn hJ₁) (hβ.symm.trans hαJ)⟩

/-- For a Schur-irreducible `ρ` of rank `1 ≤ n` with nondegenerate polarized pairing `J₁`,
`polarizedSubmodule ρ conjG μ` equals `Submodule.span K {J₁}`. -/
theorem polarizedSubmodule_eq_span {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {J₁ : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hJ₁ : IsUnit J₁.det) (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det)
    (hp₁ : IsPolarizedPairing ρ conjG μ J₁) :
    polarizedSubmodule ρ conjG μ = Submodule.span K {J₁} := by
  ext J₂
  rw [mem_polarizedSubmodule, Submodule.mem_span_singleton]
  refine ⟨fun hp₂ ↦ ?_, ?_⟩
  · obtain ⟨α, hα, -⟩ := schur_polarized_unique hn hschur hJ₁ hρ hp₁ hp₂
    exact ⟨α, hα.symm⟩
  · rintro ⟨α, rfl⟩
    exact isPolarizedPairing_smul α hp₁

/-- **Canonical Intrinsic Sign Uniqueness**: for a Schur-irreducible `ρ` of rank `1 ≤ n`, any two
nondegenerate polarized pairings `J₁, J₂` have the exact same symmetry sign `s₁ = s₂`. -/
theorem intrinsic_symmetry_sign_unique {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J₁ J₂ : Matrix (Fin n) (Fin n) K} {s₁ s₂ : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hcSq : IsUnit cSq.det)
    (hJ₁ : IsUnit J₁.det) (hJ₂ : IsUnit J₂.det)
    (hp₁ : IsPolarizedPairing ρ conjG μ J₁) (hp₂ : IsPolarizedPairing ρ conjG μ J₂)
    (hs₁ : HasSymmetrySign cSq J₁ s₁) (hs₂ : HasSymmetrySign cSq J₂ s₂) : s₁ = s₂ := by
  obtain ⟨α, hα, -⟩ := schur_polarized_unique hn hschur hJ₁ hρ hp₁ hp₂
  have hJ₂_ne : J₂ ≠ 0 := mat_ne_zero hn hJ₂
  have hα_ne : α ≠ 0 := fun hzero ↦ hJ₂_ne (by rwa [hzero, zero_smul] at hα)
  rw [hα] at hs₂
  exact hasSymmetrySign_unique hcSq (mat_ne_zero hn hJ₁) hs₁
    ((hasSymmetrySign_smul_iff hα_ne).mp hs₂)

/-- Compatibility between an outer conjugation action `conjG` and central square `cSq = ρ(c²)`. -/
def IsOuterConjCompat (ρ : G → Matrix (Fin n) (Fin n) K) (conjG : G → G) (μ : G → K)
    (cSq : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ g : G, ρ (conjG (conjG g)) * cSq = cSq * ρ g) ∧ (∀ g : G, μ (conjG g) = μ g)

/-- Under outer-conjugation compatibility, `Jᵀ * cSq` is again a polarized pairing. -/
theorem isPolarizedPairing_transpose_mul {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K}
    (houter : IsOuterConjCompat ρ conjG μ cSq) (hp : IsPolarizedPairing ρ conjG μ J) :
    IsPolarizedPairing ρ conjG μ (Jᵀ * cSq) := by
  intro g
  have hcg := congrArg Matrix.transpose (hp (conjG g))
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_smul, houter.2 g,
    ← Matrix.mul_assoc] at hcg
  calc
    (ρ (conjG g))ᵀ * (Jᵀ * cSq) * ρ g = (ρ (conjG g))ᵀ * Jᵀ * (cSq * ρ g) := by
      simp only [Matrix.mul_assoc]
    _ = ((ρ (conjG g))ᵀ * Jᵀ * ρ (conjG (conjG g))) * cSq := by
      rw [← houter.1 g]
      simp only [Matrix.mul_assoc]
    _ = μ g • (Jᵀ * cSq) := by rw [hcg, Matrix.smul_mul]

/-- **Existence and Uniqueness of the Intrinsic Symmetry Sign**: every nondegenerate polarized
pairing `J` of a Schur-irreducible outer-compatible representation admits a unique sign `s`. -/
theorem exists_unique_symmetry_sign {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n)
    (hschur : IsSchurIrreducible ρ) (houter : IsOuterConjCompat ρ conjG μ cSq)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hcSq : IsUnit cSq.det)
    (hJ : IsUnit J.det) (hp : IsPolarizedPairing ρ conjG μ J)
    (hcompat : cSqᵀ * J * cSq = J) : ∃! s : K, HasSymmetrySign cSq J s := by
  obtain ⟨s, hs, -⟩ :=
    schur_polarized_unique hn hschur hJ hρ hp (isPolarizedPairing_transpose_mul houter hp)
  have hJT : Jᵀ = cSqᵀ * Jᵀ * cSq := by
    have ht := congrArg Matrix.transpose hcompat
    rw [transpose_mul, transpose_mul, transpose_transpose] at ht
    simpa only [← Matrix.mul_assoc] using ht.symm
  have hsign : HasSymmetrySign cSq J s := by
    unfold HasSymmetrySign
    calc
      Jᵀ = cSqᵀ * (Jᵀ * cSq) := hJT.trans (Matrix.mul_assoc cSqᵀ Jᵀ cSq)
      _ = s • (cSqᵀ * J) := by rw [hs, Matrix.mul_smul]
  exact ⟨s, hsign, fun s' hs' ↦ hasSymmetrySign_unique hcSq (mat_ne_zero hn hJ) hs' hsign⟩

end PolarizedPairingsAndSchur

/-! ### 4. Clozel–Harris–Taylor Multiplier Dictionary and Bellaïche–Chenevier Theorem 1.1 -/

section ChtAndBellaicheChenevier

variable {G : Type*} {n : ℕ} {K : Type*} [Field K]

/-- Clozel–Harris–Taylor complex-conjugation multiplier relation `Jᵀ = (-νc) • (cSqᵀ * J)`. -/
def HasChtMultiplier (cSq J : Matrix (Fin n) (Fin n) K) (νc : K) : Prop :=
  Jᵀ = (-νc) • (cSqᵀ * J)

/-- Dictionary equivalence: `HasSymmetrySign cSq J s ↔ HasChtMultiplier cSq J (-s)`. -/
theorem hasSymmetrySign_iff_cht (cSq J : Matrix (Fin n) (Fin n) K) (s : K) :
    HasSymmetrySign cSq J s ↔ HasChtMultiplier cSq J (-s) := by
  unfold HasSymmetrySign HasChtMultiplier
  rw [neg_neg]

/-- Dictionary equivalence: `HasChtMultiplier cSq J νc ↔ HasSymmetrySign cSq J (-νc)`. -/
theorem hasChtMultiplier_iff_sign (cSq J : Matrix (Fin n) (Fin n) K) (νc : K) :
    HasChtMultiplier cSq J νc ↔ HasSymmetrySign cSq J (-νc) := Iff.rfl

/-- Nonzero scalar rescaling of `J` preserves `HasChtMultiplier cSq J νc`. -/
theorem hasChtMultiplier_smul_iff {cSq J : Matrix (Fin n) (Fin n) K} {c νc : K} (hc : c ≠ 0) :
    HasChtMultiplier cSq (c • J) νc ↔ HasChtMultiplier cSq J νc := by
  rw [hasChtMultiplier_iff_sign, hasChtMultiplier_iff_sign, hasSymmetrySign_smul_iff hc]

/-- For nonzero `J` and invertible `cSq`, the CHT multiplier satisfies `νc = -s`. -/
theorem chtMultiplier_eq_neg_sign {cSq J : Matrix (Fin n) (Fin n) K} {s νc : K}
    (hcSq : IsUnit cSq.det) (hJ : J ≠ 0)
    (hs : HasSymmetrySign cSq J s) (hν : HasChtMultiplier cSq J νc) : νc = -s := by
  have heq : s = -νc :=
    hasSymmetrySign_unique hcSq hJ hs ((hasChtMultiplier_iff_sign cSq J νc).mp hν)
  rw [heq, neg_neg]

/-- **CHT Oddness Dictionary**: `s = 1` holds iff the CHT multiplier is odd (`νc = -1`). -/
theorem sign_eq_one_iff_cht_odd {cSq J : Matrix (Fin n) (Fin n) K} {s νc : K}
    (hcSq : IsUnit cSq.det) (hJ : J ≠ 0)
    (hs : HasSymmetrySign cSq J s) (hν : HasChtMultiplier cSq J νc) : s = 1 ↔ νc = -1 := by
  have hrel : νc = -s := chtMultiplier_eq_neg_sign hcSq hJ hs hν
  exact ⟨fun hs1 ↦ by rw [hrel, hs1], fun hν1 ↦ neg_inj.mp (hrel.symm.trans hν1)⟩

/-- Double-transpose involutivity for the CHT multiplier: `νc ^ 2 = 1`. -/
theorem chtMultiplier_sq_eq_one {cSq J : Matrix (Fin n) (Fin n) K}
    (hJ : J ≠ 0) (hcompat : cSqᵀ * J * cSq = J) {νc : K} (hν : HasChtMultiplier cSq J νc) :
    νc ^ 2 = 1 := by
  have hsq : (-νc) ^ 2 = 1 :=
    hasSymmetrySign_sq_eq_one hJ hcompat ((hasChtMultiplier_iff_sign cSq J νc).mp hν)
  rwa [neg_sq] at hsq

/-- Intrinsic uniqueness of the CHT multiplier across nondegenerate polarized pairings. -/
theorem intrinsic_chtMultiplier_unique {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J₁ J₂ : Matrix (Fin n) (Fin n) K} {ν₁ ν₂ : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hcSq : IsUnit cSq.det)
    (hJ₁ : IsUnit J₁.det) (hJ₂ : IsUnit J₂.det)
    (hp₁ : IsPolarizedPairing ρ conjG μ J₁) (hp₂ : IsPolarizedPairing ρ conjG μ J₂)
    (hν₁ : HasChtMultiplier cSq J₁ ν₁) (hν₂ : HasChtMultiplier cSq J₂ ν₂) : ν₁ = ν₂ :=
  neg_inj.mp <| intrinsic_symmetry_sign_unique hn hschur hρ hcSq hJ₁ hJ₂ hp₁ hp₂
    ((hasChtMultiplier_iff_sign cSq J₁ ν₁).mp hν₁)
    ((hasChtMultiplier_iff_sign cSq J₂ ν₂).mp hν₂)

/-- The Asai parity sign `(-1) ^ (n - 1) ∈ ℤ` for rank `n ≥ 1`, totalized at `0` by `1`. -/
def asaiParityExp (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | m + 1 => (-1 : ℤ) ^ m

/-- At rank `n = 1`, the Asai parity sign is `+1`. -/
@[scoped simp] theorem asaiParityExp_one : asaiParityExp 1 = 1 := rfl

/-- At rank `n = 2`, the Asai parity sign is `-1`. -/
@[scoped simp] theorem asaiParityExp_two : asaiParityExp 2 = -1 := rfl

/-- At rank `n = 3`, the Asai parity sign is `+1`. -/
@[scoped simp] theorem asaiParityExp_three : asaiParityExp 3 = 1 := rfl

/-- Guarded closed-form expression `asaiParityExp n = (-1 : ℤ) ^ (n - 1)` for `1 ≤ n`. -/
theorem asaiParityExp_eq_pow {n : ℕ} (hn : 1 ≤ n) : asaiParityExp n = (-1 : ℤ) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Alternating recurrence `asaiParityExp (n + 1) = -asaiParityExp n` for `1 ≤ n`. -/
theorem asaiParityExp_step {n : ℕ} (hn : 1 ≤ n) : asaiParityExp (n + 1) = -asaiParityExp n := by
  cases n with
  | zero => omega
  | succ m =>
    change (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m)
    rw [pow_succ]
    ring

/-- The Asai parity sign squares to `1` in `ℤ` for all `n : ℕ`. -/
@[scoped simp] theorem asaiParityExp_sq (n : ℕ) : asaiParityExp n ^ 2 = 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    change ((-1 : ℤ) ^ m) ^ 2 = 1
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨m, by ring⟩

/-- Cast into any field `K`, `asaiParityExp n` is self-inverse under multiplication. -/
@[scoped simp] theorem asaiParityExp_cast_mul_self (n : ℕ) :
    (asaiParityExp n : K) * (asaiParityExp n : K) = 1 := by
  have hsq : ((asaiParityExp n ^ 2 : ℤ) : K) = 1 := by rw [asaiParityExp_sq, Int.cast_one]
  rwa [sq, Int.cast_mul] at hsq

/-- For odd rank `n`, `asaiParityExp n = 1` (selecting `As⁺`). -/
theorem asaiParityExp_of_odd {n : ℕ} (hodd : Odd n) : asaiParityExp n = 1 := by
  rcases hodd with ⟨k, rfl⟩
  change (-1 : ℤ) ^ (2 * k) = 1
  exact Even.neg_one_pow ⟨k, by ring⟩

/-- For positive even rank `n`, `asaiParityExp n = -1` (selecting `As⁻`). -/
theorem asaiParityExp_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) : asaiParityExp n = -1 := by
  rcases heven with ⟨k, hk⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hn_eq : n = (2 * m + 1) + 1 := by omega
  rw [hn_eq]
  change (-1 : ℤ) ^ (2 * m + 1) = -1
  exact Odd.neg_one_pow ⟨m, rfl⟩

/-- The untwisted Asai tensor swap operator `M ↦ Mᵀ * cSq` on `n × n` matrices. -/
def asaiSwapOp (cSq : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun M := Mᵀ * cSq
  map_add' M₁ M₂ := by rw [transpose_add, Matrix.add_mul]
  map_smul' c M := by rw [transpose_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Pointwise evaluation of `asaiSwapOp cSq`. -/
@[scoped simp] theorem asaiSwapOp_apply (cSq M : Matrix (Fin n) (Fin n) K) :
    asaiSwapOp cSq M = Mᵀ * cSq := rfl

/-- On any matrix `J` with `cSqᵀ * J * cSq = J` and `HasSymmetrySign cSq J s`, `asaiSwapOp cSq J`
equals `s • J`. -/
theorem asaiSwapOp_eq_smul {cSq J : Matrix (Fin n) (Fin n) K} {s : K}
    (hcompat : cSqᵀ * J * cSq = J) (hs : HasSymmetrySign cSq J s) :
    asaiSwapOp cSq J = s • J := by
  rw [asaiSwapOp_apply, hs, Matrix.smul_mul, hcompat]

/-- The `η`-twisted Galois Asai conjugation operator on `Matrix (Fin n) (Fin n) K`. -/
def twistedAsaiConjOp (n : ℕ) (cSq : Matrix (Fin n) (Fin n) K) (η : K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
  ((asaiParityExp n : K) * η) • asaiSwapOp cSq

/-- Pointwise evaluation of `twistedAsaiConjOp n cSq η`. -/
@[scoped simp] theorem twistedAsaiConjOp_apply (n : ℕ) (cSq : Matrix (Fin n) (Fin n) K) (η : K)
    (M : Matrix (Fin n) (Fin n) K) :
    twistedAsaiConjOp n cSq η M = ((asaiParityExp n : K) * η) • (Mᵀ * cSq) := rfl

/-- Eigenvalue of `twistedAsaiConjOp n cSq η` on `J` with symmetry sign `s`. -/
theorem twistedAsaiConjOp_eigenvalue {cSq J : Matrix (Fin n) (Fin n) K} {s : K} (η : K)
    (hcompat : cSqᵀ * J * cSq = J) (hs : HasSymmetrySign cSq J s) :
    twistedAsaiConjOp n cSq η J = (s * ((asaiParityExp n : K) * η)) • J := by
  unfold twistedAsaiConjOp
  rw [LinearMap.smul_apply, asaiSwapOp_eq_smul hcompat hs, smul_smul, mul_comm]

/-- **Canonical Twisted Asai Eigenvalue Identity**: at `η = (asaiParityExp n : K)`, the conjugation
eigenvalue on `J` equals `s` unconditionally in every rank `n`. -/
theorem canonical_asai_eigenvalue {cSq J : Matrix (Fin n) (Fin n) K} {s : K}
    (hcompat : cSqᵀ * J * cSq = J) (hs : HasSymmetrySign cSq J s) :
    twistedAsaiConjOp n cSq (asaiParityExp n : K) J = s • J := by
  rw [twistedAsaiConjOp_eigenvalue (asaiParityExp n : K) hcompat hs,
    asaiParityExp_cast_mul_self, mul_one]

/-- The `K`-submodule of `(G, c)`-invariant twisted Asai forms. -/
def asaiInvariantSubmodule (n : ℕ) (ρ : G → Matrix (Fin n) (Fin n) K) (conjG : G → G)
    (μ : G → K) (cSq : Matrix (Fin n) (Fin n) K) (η : K) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { M | IsPolarizedPairing ρ conjG μ M ∧ twistedAsaiConjOp n cSq η M = M }
  zero_mem' := ⟨(polarizedSubmodule ρ conjG μ).zero_mem, map_zero (twistedAsaiConjOp n cSq η)⟩
  add_mem' {M₁ M₂} h₁ h₂ :=
    ⟨(polarizedSubmodule ρ conjG μ).add_mem h₁.1 h₂.1, by rw [map_add, h₁.2, h₂.2]⟩
  smul_mem' c {M} hM :=
    ⟨(polarizedSubmodule ρ conjG μ).smul_mem c hM.1, by rw [map_smul, hM.2]⟩

/-- Membership in `asaiInvariantSubmodule` unpacks to `IsPolarizedPairing` and conjugation
invariance. -/
@[scoped simp] theorem mem_asaiInvariantSubmodule (n : ℕ) (ρ : G → Matrix (Fin n) (Fin n) K)
    (conjG : G → G) (μ : G → K) (cSq : Matrix (Fin n) (Fin n) K) (η : K)
    (M : Matrix (Fin n) (Fin n) K) :
    M ∈ asaiInvariantSubmodule n ρ conjG μ cSq η ↔
      IsPolarizedPairing ρ conjG μ M ∧ twistedAsaiConjOp n cSq η M = M := Iff.rfl

/-- Cohomological pole condition modeling a pole of `L(s, Π, As^η)` at `s = 1`. -/
def HasAsaiPoleAtOne (n : ℕ) (ρ : G → Matrix (Fin n) (Fin n) K) (conjG : G → G)
    (μ : G → K) (cSq : Matrix (Fin n) (Fin n) K) (η : K) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) K, M ≠ 0 ∧ M ∈ asaiInvariantSubmodule n ρ conjG μ cSq η

/-- General twisted Asai eigenvalue law: `HasAsaiPoleAtOne n ρ conjG μ cSq η` forces
`s * ((asaiParityExp n : K) * η) = 1`. -/
theorem asai_pole_eigenvalue_eq_one {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K} {s η : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J) (hcompat : cSqᵀ * J * cSq = J)
    (hs : HasSymmetrySign cSq J s) (hpole : HasAsaiPoleAtOne n ρ conjG μ cSq η) :
    s * ((asaiParityExp n : K) * η) = 1 := by
  obtain ⟨M, hM_ne, hpM, hfix⟩ := hpole
  obtain ⟨α, hα, -⟩ := schur_polarized_unique hn hschur hJ hρ hp hpM
  have heq : (s * ((asaiParityExp n : K) * η)) • M = (1 : K) • M := by
    calc
      (s * ((asaiParityExp n : K) * η)) • M =
          α • ((s * ((asaiParityExp n : K) * η)) • J) := by rw [hα, smul_comm]
      _ = α • twistedAsaiConjOp n cSq η J := by rw [twistedAsaiConjOp_eigenvalue η hcompat hs]
      _ = twistedAsaiConjOp n cSq η M := by rw [← map_smul, ← hα]
      _ = (1 : K) • M := by rw [hfix, one_smul]
  exact scalar_eq_smul hM_ne heq

/-- **Bellaïche–Chenevier Theorem 1.1**: for any Schur-irreducible `ρ` of rank `1 ≤ n` with a
nondegenerate polarized pairing `J`, a pole of `As^{(-1)^{n-1}}` at `s = 1` forces `s = 1`! -/
theorem bellaiche_chenevier_sign {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K} {s : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J) (hcompat : cSqᵀ * J * cSq = J)
    (hs : HasSymmetrySign cSq J s)
    (hpole : HasAsaiPoleAtOne n ρ conjG μ cSq (asaiParityExp n : K)) : s = 1 := by
  have heig := asai_pole_eigenvalue_eq_one hn hschur hρ hJ hp hcompat hs hpole
  rwa [asaiParityExp_cast_mul_self, mul_one] at heig

/-- **Bellaïche–Chenevier CHT Oddness Theorem**: under Theorem 1.1, `s = 1` and `νc = -1` hold in
every rank `1 ≤ n`. -/
theorem bellaiche_chenevier_cht_odd {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K} {s νc : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hcSq : IsUnit cSq.det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J) (hcompat : cSqᵀ * J * cSq = J)
    (hs : HasSymmetrySign cSq J s) (hν : HasChtMultiplier cSq J νc)
    (hpole : HasAsaiPoleAtOne n ρ conjG μ cSq (asaiParityExp n : K)) : s = 1 ∧ νc = -1 := by
  have hs1 : s = 1 := bellaiche_chenevier_sign hn hschur hρ hJ hp hcompat hs hpole
  exact ⟨hs1, (sign_eq_one_iff_cht_odd hcSq (mat_ne_zero hn hJ) hs hν).mp hs1⟩

/-- When `s = 1`, the canonical twisted Asai invariant submodule equals `Submodule.span K {J}`. -/
theorem asaiInvariant_span_of_sign_one {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J) (hcompat : cSqᵀ * J * cSq = J)
    (hs1 : HasSymmetrySign cSq J 1) :
    asaiInvariantSubmodule n ρ conjG μ cSq (asaiParityExp n : K) = Submodule.span K {J} := by
  ext M
  rw [mem_asaiInvariantSubmodule, Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpM, -⟩
    obtain ⟨α, hα, -⟩ := schur_polarized_unique hn hschur hJ hρ hp hpM
    exact ⟨α, hα.symm⟩
  · rintro ⟨α, rfl⟩
    exact ⟨isPolarizedPairing_smul α hp,
      by rw [map_smul, canonical_asai_eigenvalue hcompat hs1, one_smul]⟩

/-- In characteristic zero, when `HasSymmetrySign cSq J 1` holds, the opposite-parity Asai
invariant submodule vanishes (`⊥`). -/
theorem asaiInvariant_bot_opposite [CharZero K] {ρ : G → Matrix (Fin n) (Fin n) K}
    {conjG : G → G} {μ : G → K} {cSq J : Matrix (Fin n) (Fin n) K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J) (hcompat : cSqᵀ * J * cSq = J)
    (hs1 : HasSymmetrySign cSq J 1) :
    asaiInvariantSubmodule n ρ conjG μ cSq (-(asaiParityExp n : K)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro M hM
  by_contra hM_ne
  have heig : (1 : K) * ((asaiParityExp n : K) * -(asaiParityExp n : K)) = 1 :=
    asai_pole_eigenvalue_eq_one hn hschur hρ hJ hp hcompat hs1 ⟨M, hM_ne, hM⟩
  rw [one_mul, mul_neg, asaiParityExp_cast_mul_self] at heig
  exact one_ne_neg_one_charZero heig.symm

/-- **Orthogonal Specialization (`cSq = 1`)**: yields `s = 1`, `νc = -1`, and `Jᵀ = J`. -/
theorem orthogonal_of_cSq_one {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {J : Matrix (Fin n) (Fin n) K} {s νc : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J)
    (hs : HasSymmetrySign 1 J s) (hν : HasChtMultiplier 1 J νc)
    (hpole : HasAsaiPoleAtOne n ρ conjG μ 1 (asaiParityExp n : K)) :
    s = 1 ∧ νc = -1 ∧ Jᵀ = J := by
  obtain ⟨hs1, hν1⟩ :=
    bellaiche_chenevier_cht_odd hn hschur hρ (by simp) hJ hp (by simp) hs hν hpole
  unfold HasSymmetrySign at hs
  rw [hs1, transpose_one, Matrix.one_mul, one_smul] at hs
  exact ⟨hs1, hν1, hs⟩

/-- **Symplectic Specialization (`cSq = -1`)**: yields `s = 1` and `νc = -1` while `Jᵀ = -J`! -/
theorem symplectic_of_cSq_neg_one {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G}
    {μ : G → K} {J : Matrix (Fin n) (Fin n) K} {s νc : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J)
    (hs : HasSymmetrySign (-1) J s) (hν : HasChtMultiplier (-1) J νc)
    (hpole : HasAsaiPoleAtOne n ρ conjG μ (-1) (asaiParityExp n : K)) :
    s = 1 ∧ νc = -1 ∧ Jᵀ = -J := by
  have hdet_mul :
      (-1 : Matrix (Fin n) (Fin n) K).det * (-1 : Matrix (Fin n) (Fin n) K).det = 1 := by
    rw [← det_mul, neg_mul_neg, Matrix.mul_one, det_one]
  obtain ⟨hs1, hν1⟩ := bellaiche_chenevier_cht_odd hn hschur hρ
    (IsUnit.of_mul_eq_one _ hdet_mul) hJ hp (by simp) hs hν hpole
  unfold HasSymmetrySign at hs
  rw [hs1, transpose_neg, transpose_one, Matrix.neg_mul, Matrix.one_mul, one_smul] at hs
  exact ⟨hs1, hν1, hs⟩

end ChtAndBellaicheChenevier

/-! ### 5. Pure-Data Configurations and Closed Ground Producers Over `ℚ` -/

section GroundProducers

/-- Pure-data configuration tuple for a polarized conjugate-self-dual matrix representation. -/
structure PolarizedRepConfig (G : Type*) (n : ℕ) (K : Type*) where
  /-- Matrix representation `ρ : G → Matrix (Fin n) (Fin n) K`. -/
  rep : G → Matrix (Fin n) (Fin n) K
  /-- Outer conjugation map on `G`. -/
  conj : G → G
  /-- Multiplier function `μ : G → K`. -/
  mult : G → K
  /-- Central conjugation-square matrix `cSq`. -/
  cSq : Matrix (Fin n) (Fin n) K
  /-- Polarizing matrix `J`. -/
  form : Matrix (Fin n) (Fin n) K
  /-- Intrinsic symmetry sign scalar `s`. -/
  sign : K
  /-- Clozel–Harris–Taylor multiplier scalar `νc`. -/
  chtMult : K

/-- Core admissibility predicate for `PolarizedRepConfig`. -/
def PolarizedConfigValid {G : Type*} {n : ℕ} {K : Type*} [Field K]
    (C : PolarizedRepConfig G n K) : Prop :=
  IsSchurIrreducible C.rep ∧ IsUnit C.form.det ∧
    IsPolarizedPairing C.rep C.conj C.mult C.form ∧
    HasSymmetrySign C.cSq C.form C.sign

/-- Canonical CHT and Asai pole compatibility predicate for `PolarizedRepConfig`. -/
def HasCanonicalAsaiConfig {G : Type*} {n : ℕ} {K : Type*} [Field K]
    (C : PolarizedRepConfig G n K) : Prop :=
  HasChtMultiplier C.cSq C.form C.chtMult ∧
    C.cSqᵀ * C.form * C.cSq = C.form ∧
    HasAsaiPoleAtOne n C.rep C.conj C.mult C.cSq (asaiParityExp n : K)

/-- Any valid positive-rank `PolarizedRepConfig` with `HasCanonicalAsaiConfig` has `C.sign = 1` and
`C.chtMult = -1`. -/
theorem config_sign_one_cht_odd {G : Type*} {n : ℕ} {K : Type*} [Field K]
    {C : PolarizedRepConfig G n K} (hn : 1 ≤ n)
    (hρ : ∀ g : G, IsUnit (C.rep (C.conj g)).det) (hcSq : IsUnit C.cSq.det)
    (hval : PolarizedConfigValid C) (hasai : HasCanonicalAsaiConfig C) :
    C.sign = 1 ∧ C.chtMult = -1 :=
  bellaiche_chenevier_cht_odd hn hval.1 hρ hcSq hval.2.1 hval.2.2.1
    hasai.2.1 hval.2.2.2 hasai.1 hasai.2.2

/-- Private `2 × 2` matrix extensionality helper on `Fin 2`. -/
private theorem mat_two_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Private `3`-vector extensionality helper on `Fin 3`. -/
private theorem vec_three_ext {R : Type*} {u v : Fin 3 → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- Private `3 × 3` matrix extensionality helper from row equalities. -/
private theorem mat_three_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (hr0 : ∀ j : Fin 3, A 0 j = B 0 j) (hr1 : ∀ j : Fin 3, A 1 j = B 1 j)
    (hr2 : ∀ j : Fin 3, A 2 j = B 2 j) : A = B := by
  ext i j
  fin_cases i
  · exact hr0 j
  · exact hr1 j
  · exact hr2 j

/-- Standard `2 × 2` symplectic form `Matrix.of ![![0, 1], ![-1, 0]]` over `ℚ`. -/
def symplecticTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![-1, 0]]

/-- Quarter-turn rotation matrix `Matrix.of ![![0, -1], ![1, 0]]` on `Fin 2 → ℚ`. -/
def rotMatTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![1, 0]]

/-- Reflection matrix `Matrix.of ![![1, 0], ![0, -1]]` on `Fin 2 → ℚ`. -/
def reflMatTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, -1]]

/-- Inverse identity `rotMatTwo * symplecticTwo = 1` on `Fin 2 → ℚ`. -/
theorem rotMatTwo_mul_symplectic : rotMatTwo * symplecticTwo = 1 := by
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals norm_num [rotMatTwo, symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Inverse identity `symplecticTwo * rotMatTwo = 1` on `Fin 2 → ℚ`. -/
theorem symplectic_mul_rotMatTwo : symplecticTwo * rotMatTwo = 1 := by
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals norm_num [rotMatTwo, symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Involution identity `reflMatTwo * reflMatTwo = 1` on `Fin 2 → ℚ`. -/
theorem reflMatTwo_mul_self : reflMatTwo * reflMatTwo = 1 := by
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals norm_num [reflMatTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Quarter-turn rotation packaged as a matrix unit in `(Matrix (Fin 2) (Fin 2) ℚ)ˣ`. -/
def rotUnitTwo : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨rotMatTwo, symplecticTwo, rotMatTwo_mul_symplectic, symplectic_mul_rotMatTwo⟩

/-- Reflection packaged as a matrix unit in `(Matrix (Fin 2) (Fin 2) ℚ)ˣ`. -/
def reflUnitTwo : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨reflMatTwo, reflMatTwo, reflMatTwo_mul_self, reflMatTwo_mul_self⟩

/-- Dihedral subgroup of `(Matrix (Fin 2) (Fin 2) ℚ)ˣ` generated by `rotUnitTwo`, `reflUnitTwo`. -/
def dihedralTwoSubgroup : Subgroup (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  Subgroup.closure {rotUnitTwo, reflUnitTwo}

/-- Membership of `rotUnitTwo` in `dihedralTwoSubgroup`. -/
theorem rotUnitTwo_mem_dihedral : rotUnitTwo ∈ dihedralTwoSubgroup :=
  Subgroup.subset_closure (Set.mem_insert rotUnitTwo {reflUnitTwo})

/-- Membership of `reflUnitTwo` in `dihedralTwoSubgroup`. -/
theorem reflUnitTwo_mem_dihedral : reflUnitTwo ∈ dihedralTwoSubgroup :=
  Subgroup.subset_closure (Set.mem_insert_of_mem rotUnitTwo rfl)

/-- Closed rank-`2` symplectic dihedral configuration over `ℚ` with `cSq = -1` and `sign = 1`. -/
def symplecticRankTwoConfig : PolarizedRepConfig ↥dihedralTwoSubgroup 2 ℚ :=
  ⟨fun g ↦ g.val.val, id, fun g ↦ g.val.val.det, -1, symplecticTwo, 1, -1⟩

/-- `symplecticTwo` has determinant `1`, hence invertible determinant. -/
theorem isUnit_det_symplecticTwo : IsUnit symplecticTwo.det := by
  have hdet : symplecticTwo.det = 1 := by norm_num [det_fin_two, symplecticTwo]
  exact hdet.symm ▸ isUnit_one

/-- Private universal `2 × 2` symplectic determinant identity. -/
private theorem symplectic_congr_det (A : Matrix (Fin 2) (Fin 2) ℚ) :
    Aᵀ * symplecticTwo * A = A.det • symplecticTwo := by
  rw [det_fin_two]
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals
    simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Schur irreducibility of the rank-`2` dihedral representation over `ℚ`. -/
theorem schurIrreducible_symplecticTwo : IsSchurIrreducible symplecticRankTwoConfig.rep := by
  intro T hT
  have hrot : T * rotMatTwo = rotMatTwo * T := hT ⟨rotUnitTwo, rotUnitTwo_mem_dihedral⟩
  have hrefl : T * reflMatTwo = reflMatTwo * T := hT ⟨reflUnitTwo, reflUnitTwo_mem_dihedral⟩
  have h01 : T 0 1 = 0 := by
    linarith [show -T 0 1 = T 0 1 by
      simpa [reflMatTwo, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 1) hrefl]
  have h10 : T 1 0 = 0 := by
    linarith [show T 1 0 = -T 1 0 by
      simpa [reflMatTwo, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 1 0) hrefl]
  have hdiag : T 1 1 = T 0 0 := by
    linarith [show -T 0 0 = -T 1 1 by
      simpa [rotMatTwo, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 1) hrot]
  exact ⟨T 0 0, mat_two_ext (by simp) (by simp [h01]) (by simp [h10]) (by simp [hdiag])⟩

/-- Relative to `cSq = -1`, `symplecticTwo` has intrinsic Bellaïche–Chenevier symmetry sign `+1`. -/
theorem hasSymmetrySign_symplecticTwo : HasSymmetrySign (-1) symplecticTwo 1 := by
  unfold HasSymmetrySign
  exact mat_two_ext (by norm_num [symplecticTwo]) (by norm_num [symplecticTwo])
    (by norm_num [symplecticTwo]) (by norm_num [symplecticTwo])

/-- Relative to `cSq = -1`, `symplecticTwo` has odd CHT multiplier `-1`. -/
theorem hasChtMultiplier_symplecticTwo : HasChtMultiplier (-1) symplecticTwo (-1) :=
  (hasSymmetrySign_iff_cht (-1) symplecticTwo 1).mp hasSymmetrySign_symplecticTwo

/-- Outer-conjugation compatibility of `symplecticRankTwoConfig`. -/
theorem outerConjCompat_symplecticTwo :
    IsOuterConjCompat symplecticRankTwoConfig.rep symplecticRankTwoConfig.conj
      symplecticRankTwoConfig.mult symplecticRankTwoConfig.cSq := by
  refine ⟨fun g ↦ ?_, fun _ ↦ rfl⟩
  change g.val.val * (-1) = (-1) * g.val.val
  simp

/-- Validity of the closed rank-`2` symplectic dihedral configuration over `ℚ`. -/
theorem symplecticRankTwoConfig_valid : PolarizedConfigValid symplecticRankTwoConfig :=
  ⟨schurIrreducible_symplecticTwo, isUnit_det_symplecticTwo,
    fun g ↦ symplectic_congr_det g.val.val, hasSymmetrySign_symplecticTwo⟩

/-- Canonical CHT and Asai pole compatibility of `symplecticRankTwoConfig` over `ℚ`. -/
theorem symplecticRankTwoConfig_asai : HasCanonicalAsaiConfig symplecticRankTwoConfig := by
  have hcompat : (-1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * symplecticTwo * (-1) = symplecticTwo := by simp
  refine ⟨hasChtMultiplier_symplecticTwo, hcompat, symplecticTwo,
    mat_ne_zero (by omega) isUnit_det_symplecticTwo, ?_⟩
  rw [mem_asaiInvariantSubmodule]
  refine ⟨symplecticRankTwoConfig_valid.2.2.1, ?_⟩
  change twistedAsaiConjOp 2 (-1) (asaiParityExp 2 : ℚ) symplecticTwo = symplecticTwo
  rw [canonical_asai_eigenvalue hcompat hasSymmetrySign_symplecticTwo, one_smul]

/-- Cyclic coordinate shift matrix `Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]` on `Fin 3`. -/
def cycleMatThree : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- First-axis reflection matrix `Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]` on `Fin 3`. -/
def signMatThree : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Right orthogonality identity `cycleMatThree * cycleMatThreeᵀ = 1`. -/
theorem cycleMatThree_mul_transpose : cycleMatThree * cycleMatThreeᵀ = 1 := by
  refine mat_three_ext (congrFun (vec_three_ext ?_ ?_ ?_))
    (congrFun (vec_three_ext ?_ ?_ ?_)) (congrFun (vec_three_ext ?_ ?_ ?_))
  all_goals norm_num [cycleMatThree, Matrix.mul_apply, Fin.sum_univ_three]

/-- Left orthogonality identity `cycleMatThreeᵀ * cycleMatThree = 1`. -/
theorem transpose_mul_cycleMatThree : cycleMatThreeᵀ * cycleMatThree = 1 := by
  refine mat_three_ext (congrFun (vec_three_ext ?_ ?_ ?_))
    (congrFun (vec_three_ext ?_ ?_ ?_)) (congrFun (vec_three_ext ?_ ?_ ?_))
  all_goals norm_num [cycleMatThree, Matrix.mul_apply, Fin.sum_univ_three]

/-- Involution identity `signMatThree * signMatThree = 1`. -/
theorem signMatThree_mul_self : signMatThree * signMatThree = 1 := by
  refine mat_three_ext (congrFun (vec_three_ext ?_ ?_ ?_))
    (congrFun (vec_three_ext ?_ ?_ ?_)) (congrFun (vec_three_ext ?_ ?_ ?_))
  all_goals norm_num [signMatThree, Matrix.mul_apply, Fin.sum_univ_three]

/-- Private symmetric check `signMatThreeᵀ = signMatThree`. -/
private theorem sign_transpose_eq : signMatThreeᵀ = signMatThree :=
  mat_three_ext (congrFun (vec_three_ext rfl rfl rfl))
    (congrFun (vec_three_ext rfl rfl rfl)) (congrFun (vec_three_ext rfl rfl rfl))

/-- Cyclic shift packaged as a unit in `(Matrix (Fin 3) (Fin 3) ℚ)ˣ`. -/
def cycleUnitThree : (Matrix (Fin 3) (Fin 3) ℚ)ˣ :=
  ⟨cycleMatThree, cycleMatThreeᵀ, cycleMatThree_mul_transpose, transpose_mul_cycleMatThree⟩

/-- First-axis reflection packaged as a unit in `(Matrix (Fin 3) (Fin 3) ℚ)ˣ`. -/
def signUnitThree : (Matrix (Fin 3) (Fin 3) ℚ)ˣ :=
  ⟨signMatThree, signMatThree, signMatThree_mul_self, signMatThree_mul_self⟩

/-- Octahedral signed-permutation subgroup of `(Matrix (Fin 3) (Fin 3) ℚ)ˣ`. -/
def octahedralThreeSubgroup : Subgroup (Matrix (Fin 3) (Fin 3) ℚ)ˣ :=
  Subgroup.closure {cycleUnitThree, signUnitThree}

/-- Membership of `cycleUnitThree` in `octahedralThreeSubgroup`. -/
theorem cycleUnitThree_mem_octahedral : cycleUnitThree ∈ octahedralThreeSubgroup :=
  Subgroup.subset_closure (Set.mem_insert cycleUnitThree {signUnitThree})

/-- Membership of `signUnitThree` in `octahedralThreeSubgroup`. -/
theorem signUnitThree_mem_octahedral : signUnitThree ∈ octahedralThreeSubgroup :=
  Subgroup.subset_closure (Set.mem_insert_of_mem cycleUnitThree rfl)

/-- Closed rank-`3` orthogonal octahedral configuration over `ℚ` with `cSq = 1` and `sign = 1`. -/
def orthogonalRankThreeConfig : PolarizedRepConfig ↥octahedralThreeSubgroup 3 ℚ :=
  ⟨fun g ↦ g.val.val, id, fun g ↦ g.val.val.det ^ 2, 1, 1, 1, -1⟩

/-- Private orthogonality preservation `u.valᵀ * u.val = 1` across `octahedralThreeSubgroup`. -/
private theorem ortho_mem_closure {u : (Matrix (Fin 3) (Fin 3) ℚ)ˣ}
    (hu : u ∈ octahedralThreeSubgroup) : u.valᵀ * u.val = 1 := by
  refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ hu
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact transpose_mul_cycleMatThree
    · rw [Set.mem_singleton_iff.mp hx']
      change signMatThreeᵀ * signMatThree = 1
      rw [sign_transpose_eq]
      exact signMatThree_mul_self
  · rintro x y - - ihx ihy
    calc
      (x * y).valᵀ * (x * y).val = y.valᵀ * (x.valᵀ * x.val) * y.val := by
        simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [ihx, Matrix.mul_one, ihy]
  · rintro x - ihx
    calc
      (x⁻¹).valᵀ * (x⁻¹).val = (x⁻¹).valᵀ * ((x.valᵀ * x.val) * (x⁻¹).val) := by
        rw [ihx, Matrix.one_mul]
      _ = ((x.val * (x⁻¹).val)ᵀ) * (x.val * (x⁻¹).val) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one, Matrix.one_mul]

/-- Private `3 × 3` entry expansion helper for matrix products. -/
private theorem mul_entry_three (A B : Matrix (Fin 3) (Fin 3) ℚ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

/-- Schur irreducibility of the rank-`3` octahedral representation over `ℚ`. -/
theorem schurIrreducible_orthogonalThree : IsSchurIrreducible orthogonalRankThreeConfig.rep := by
  intro T hT
  have hcyc : T * cycleMatThree = cycleMatThree * T :=
    hT ⟨cycleUnitThree, cycleUnitThree_mem_octahedral⟩
  have hsgn : T * signMatThree = signMatThree * T :=
    hT ⟨signUnitThree, signUnitThree_mem_octahedral⟩
  have es (i j : Fin 3) :
      T i 0 * signMatThree 0 j + T i 1 * signMatThree 1 j + T i 2 * signMatThree 2 j =
        signMatThree i 0 * T 0 j + signMatThree i 1 * T 1 j + signMatThree i 2 * T 2 j := by
    rw [← mul_entry_three, ← mul_entry_three, hsgn]
  have ec (i j : Fin 3) :
      T i 0 * cycleMatThree 0 j + T i 1 * cycleMatThree 1 j + T i 2 * cycleMatThree 2 j =
        cycleMatThree i 0 * T 0 j + cycleMatThree i 1 * T 1 j + cycleMatThree i 2 * T 2 j := by
    rw [← mul_entry_three, ← mul_entry_three, hcyc]
  have h01 : T 0 1 = 0 := by
    linarith [show T 0 1 = -T 0 1 by simpa [signMatThree] using es 0 1]
  have h02 : T 0 2 = 0 := by
    linarith [show T 0 2 = -T 0 2 by simpa [signMatThree] using es 0 2]
  have h10 : T 1 0 = 0 := by
    linarith [show -T 1 0 = T 1 0 by simpa [signMatThree] using es 1 0]
  have h20 : T 2 0 = 0 := by
    linarith [show -T 2 0 = T 2 0 by simpa [signMatThree] using es 2 0]
  have h12 : T 1 2 = 0 := by simpa [cycleMatThree, h01] using ec 1 1
  have h21 : T 2 1 = 0 := by simpa [cycleMatThree, h10] using ec 2 0
  have hd1 : T 1 1 = T 0 0 := by simpa [cycleMatThree] using ec 1 0
  have hd2 : T 2 2 = T 0 0 := (by simpa [cycleMatThree] using ec 0 2 : T 0 0 = T 2 2).symm
  exact ⟨T 0 0, mat_three_ext
    (congrFun (vec_three_ext (by simp) (by simp [h01]) (by simp [h02])))
    (congrFun (vec_three_ext (by simp [h10]) (by simp [hd1]) (by simp [h12])))
    (congrFun (vec_three_ext (by simp [h20]) (by simp [h21]) (by simp [hd2])))⟩

/-- Relative to `cSq = 1`, the rank-`3` identity pairing has intrinsic symmetry sign `+1`. -/
theorem hasSymmetrySign_orthogonalThree : HasSymmetrySign (1 : Matrix (Fin 3) (Fin 3) ℚ) 1 1 := by
  simp [HasSymmetrySign]

/-- Relative to `cSq = 1`, the rank-`3` identity pairing has odd CHT multiplier `-1`. -/
theorem hasChtMultiplier_orthogonalThree :
    HasChtMultiplier (1 : Matrix (Fin 3) (Fin 3) ℚ) 1 (-1) :=
  (hasSymmetrySign_iff_cht 1 (1 : Matrix (Fin 3) (Fin 3) ℚ) 1).mp hasSymmetrySign_orthogonalThree

/-- Outer-conjugation compatibility of `orthogonalRankThreeConfig`. -/
theorem outerConjCompat_orthogonalThree :
    IsOuterConjCompat orthogonalRankThreeConfig.rep orthogonalRankThreeConfig.conj
      orthogonalRankThreeConfig.mult orthogonalRankThreeConfig.cSq := by
  refine ⟨fun g ↦ ?_, fun _ ↦ rfl⟩
  change g.val.val * 1 = 1 * g.val.val
  simp

/-- Validity of the closed rank-`3` orthogonal octahedral configuration over `ℚ`. -/
theorem orthogonalRankThreeConfig_valid : PolarizedConfigValid orthogonalRankThreeConfig := by
  have hdet : IsUnit orthogonalRankThreeConfig.form.det := by
    change IsUnit (1 : Matrix (Fin 3) (Fin 3) ℚ).det
    simp
  refine ⟨schurIrreducible_orthogonalThree, hdet, fun g ↦ ?_, hasSymmetrySign_orthogonalThree⟩
  have hortho : g.val.valᵀ * g.val.val = 1 := ortho_mem_closure g.property
  have hdet_sq : g.val.val.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hortho
    rwa [det_mul, det_transpose, det_one, ← sq] at hd
  change g.val.valᵀ * 1 * g.val.val = (g.val.val.det ^ 2) • 1
  rw [Matrix.mul_one, hortho, hdet_sq, one_smul]

/-- Canonical CHT and Asai pole compatibility of `orthogonalRankThreeConfig` over `ℚ`. -/
theorem orthogonalRankThreeConfig_asai : HasCanonicalAsaiConfig orthogonalRankThreeConfig := by
  have hcompat : (1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ * 1 * 1 = 1 := by simp
  refine ⟨hasChtMultiplier_orthogonalThree, hcompat, 1,
    mat_ne_zero (by omega) (by simp), ?_⟩
  rw [mem_asaiInvariantSubmodule]
  refine ⟨orthogonalRankThreeConfig_valid.2.2.1, ?_⟩
  change twistedAsaiConjOp 3 1 (asaiParityExp 3 : ℚ) 1 = 1
  rw [canonical_asai_eigenvalue hcompat hasSymmetrySign_orthogonalThree, one_smul]

end GroundProducers

/-! ### 6. Hypothesis-Sharpness Counterexamples Over `ℚ` -/

section SharpnessCounterexamples

/-- Reducible rank-`2` diagonal representation `u ↦ Matrix.of ![![(u : ℚ), 0], ![0, (u : ℚ)]]`. -/
def reducibleDiagRep (u : ℚˣ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(u : ℚ), 0], ![0, (u : ℚ)]]

/-- Quadratic multiplier character `u ↦ (u : ℚ) ^ 2` on `ℚˣ`. -/
def reducibleSqMult (u : ℚˣ) : ℚ := (u : ℚ) ^ 2

/-- Private helper rewriting `reducibleDiagRep u` as `(u : ℚ) • 1`. -/
private theorem reducible_eq_smul (u : ℚˣ) :
    reducibleDiagRep u = (u : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals simp [reducibleDiagRep]

/-- **Sharpness 1a (Reducibility breaks scalar uniqueness)**: `reducibleDiagRep` polarizes both
`1` and `symplecticTwo` simultaneously with multiplier `reducibleSqMult`. -/
theorem reducible_polarizes_both :
    IsPolarizedPairing reducibleDiagRep id reducibleSqMult (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsPolarizedPairing reducibleDiagRep id reducibleSqMult symplecticTwo := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · change (reducibleDiagRep u)ᵀ * 1 * reducibleDiagRep u = ((u : ℚ) ^ 2) • 1
    rw [reducible_eq_smul, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq]
  · change (reducibleDiagRep u)ᵀ * symplecticTwo * reducibleDiagRep u =
      ((u : ℚ) ^ 2) • symplecticTwo
    rw [reducible_eq_smul, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]

/-- **Sharpness 1b (Reducibility breaks intrinsic sign uniqueness)**: `reducibleDiagRep` fails
`IsSchurIrreducible` and admits nondegenerate pairings of opposite signs `+1` and `-1`! -/
theorem reducible_opposite_signs :
    HasSymmetrySign (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 ∧
      HasSymmetrySign (1 : Matrix (Fin 2) (Fin 2) ℚ) symplecticTwo (-1) ∧
      ¬ IsSchurIrreducible reducibleDiagRep := by
  refine ⟨by simp [HasSymmetrySign], ?_, ?_⟩
  · unfold HasSymmetrySign
    exact mat_two_ext (by norm_num [symplecticTwo]) (by norm_num [symplecticTwo])
      (by norm_num [symplecticTwo]) (by norm_num [symplecticTwo])
  · intro hschur
    have hcomm : ∀ u : ℚˣ, symplecticTwo * reducibleDiagRep u =
        reducibleDiagRep u * symplecticTwo := fun u ↦ by
      rw [reducible_eq_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    obtain ⟨α, hα⟩ := hschur symplecticTwo hcomm
    have h01 := congrArg (fun M ↦ M 0 1) hα
    simp [symplecticTwo] at h01

/-- **Sharpness 2a (Opposite Asai pole parity forces `s = -1` and `νc = 1`)**: if
`As^{-(-1)^{n-1}}` has a pole at `s = 1`, then `s = -1` and `νc = 1` (violating CHT oddness). -/
theorem opposite_asai_pole_sign {G : Type*} {n : ℕ} {K : Type*} [Field K]
    {ρ : G → Matrix (Fin n) (Fin n) K} {conjG : G → G} {μ : G → K}
    {cSq J : Matrix (Fin n) (Fin n) K} {s νc : K}
    (hn : 1 ≤ n) (hschur : IsSchurIrreducible ρ)
    (hρ : ∀ g : G, IsUnit (ρ (conjG g)).det) (hcSq : IsUnit cSq.det) (hJ : IsUnit J.det)
    (hp : IsPolarizedPairing ρ conjG μ J) (hcompat : cSqᵀ * J * cSq = J)
    (hs : HasSymmetrySign cSq J s) (hν : HasChtMultiplier cSq J νc)
    (hpole : HasAsaiPoleAtOne n ρ conjG μ cSq (-(asaiParityExp n : K))) :
    s = -1 ∧ νc = 1 := by
  have heig := asai_pole_eigenvalue_eq_one hn hschur hρ hJ hp hcompat hs hpole
  rw [mul_neg, asaiParityExp_cast_mul_self, mul_neg, mul_one] at heig
  have hs_neg : s = -1 := neg_eq_iff_eq_neg.mp heig
  have hrel : νc = -s := chtMultiplier_eq_neg_sign hcSq (mat_ne_zero hn hJ) hs hν
  exact ⟨hs_neg, by rw [hrel, hs_neg, neg_neg]⟩

/-- **Sharpness 2b (Closed rational realization of opposite Asai pole)**: relative to `cSq = 1`,
`symplecticRankTwoConfig.rep` realizes `HasAsaiPoleAtOne` at `-(asaiParityExp 2 : ℚ)` with `s = -1`
and `νc = 1`. -/
theorem opposite_pole_rank_two_rat :
    HasAsaiPoleAtOne 2 symplecticRankTwoConfig.rep id symplecticRankTwoConfig.mult 1
        (-(asaiParityExp 2 : ℚ)) ∧
      HasSymmetrySign 1 symplecticTwo (-1) ∧
      HasChtMultiplier 1 symplecticTwo 1 := by
  have hs : HasSymmetrySign (1 : Matrix (Fin 2) (Fin 2) ℚ) symplecticTwo (-1) :=
    reducible_opposite_signs.2.1
  have hν : HasChtMultiplier (1 : Matrix (Fin 2) (Fin 2) ℚ) symplecticTwo 1 :=
    (hasChtMultiplier_iff_sign 1 symplecticTwo 1).mpr hs
  refine ⟨⟨symplecticTwo, mat_ne_zero (by omega) isUnit_det_symplecticTwo, ?_⟩, hs, hν⟩
  rw [mem_asaiInvariantSubmodule]
  refine ⟨symplecticRankTwoConfig_valid.2.2.1, ?_⟩
  have hcompat : (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * symplecticTwo * 1 = symplecticTwo := by simp
  rw [twistedAsaiConjOp_eigenvalue (-(asaiParityExp 2 : ℚ)) hcompat hs]
  norm_num [asaiParityExp_two]

/-- Rank-`1` degenerate projection matrix `Matrix.of ![![1, 0], ![0, 0]]` on `Fin 2 → ℚ`. -/
def degenerateRankOneTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]

/-- **Sharpness 3a (Degenerate determinant fails separation)**: `degenerateRankOneTwo` has zero
determinant and fails both `SeparatingLeft` and `SeparatingRight`. -/
theorem degenerate_fails_separating :
    degenerateRankOneTwo.det = 0 ∧ ¬ IsUnit degenerateRankOneTwo.det ∧
      ¬ (matrixBilinPair degenerateRankOneTwo).SeparatingLeft ∧
      ¬ (matrixBilinPair degenerateRankOneTwo).SeparatingRight := by
  have hdet : degenerateRankOneTwo.det = 0 := by norm_num [det_fin_two, degenerateRankOneTwo]
  have hnu : ¬ IsUnit degenerateRankOneTwo.det := hdet.symm ▸ not_isUnit_zero
  exact ⟨hdet, hnu, mt (separatingLeft_iff_isUnit_det _).mp hnu,
    mt (separatingRight_iff_isUnit_det _).mp hnu⟩

/-- **Sharpness 3b (Dropping `IsUnit J₁.det` breaks scalar uniqueness)**: `degenerateRankOneTwo`
and `1` are both polarized pairings for `reducibleDiagRep`, yet `1 ≠ α • degenerateRankOneTwo`. -/
theorem degenerate_breaks_scalar_unique :
    IsPolarizedPairing reducibleDiagRep id reducibleSqMult degenerateRankOneTwo ∧
      IsPolarizedPairing reducibleDiagRep id reducibleSqMult 1 ∧
      ¬ ∃ α : ℚ, (1 : Matrix (Fin 2) (Fin 2) ℚ) = α • degenerateRankOneTwo := by
  refine ⟨fun u ↦ ?_, reducible_polarizes_both.1, ?_⟩
  · change (reducibleDiagRep u)ᵀ * degenerateRankOneTwo * reducibleDiagRep u =
      ((u : ℚ) ^ 2) • degenerateRankOneTwo
    rw [reducible_eq_smul, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  · rintro ⟨α, hα⟩
    have h11 := congrArg (fun M ↦ M 1 1) hα
    simp [degenerateRankOneTwo] at h11

/-- Non-involutive invertible scalar matrix `Matrix.of ![![2, 0], ![0, 2]]` on `Fin 2 → ℚ`. -/
def scaledTwoMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 0], ![0, 2]]

/-- `scaledTwoMat` has invertible determinant `4`, yet `scaledTwoMat ^ 2 ≠ 1`. -/
theorem isUnit_det_scaledTwoMat : IsUnit scaledTwoMat.det ∧ scaledTwoMat ^ 2 ≠ 1 := by
  refine ⟨?_, ?_⟩
  · have hdet : scaledTwoMat.det = 4 := by norm_num [det_fin_two, scaledTwoMat]
    rw [hdet]
    norm_num
  · intro hsq
    have h00 := congrArg (fun M ↦ M 0 0) hsq
    rw [sq] at h00
    simp [scaledTwoMat, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

/-- **Sharpness 4 (Non-involutive `cSq` breaks sign quantization)**: relative to `scaledTwoMat`,
`J = 1` satisfies `HasSymmetrySign scaledTwoMat 1 (2⁻¹ : ℚ)` with `2⁻¹ ∉ {1, -1}`! -/
theorem noninvolutive_cSq_breaks_sign :
    HasSymmetrySign scaledTwoMat (1 : Matrix (Fin 2) (Fin 2) ℚ) (2⁻¹ : ℚ) ∧
      (2⁻¹ : ℚ) ≠ 1 ∧ (2⁻¹ : ℚ) ≠ -1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals norm_num [scaledTwoMat]

end SharpnessCounterexamples

end NumberTheory.GaloisRepresentations.PolarizedSignInvariant
