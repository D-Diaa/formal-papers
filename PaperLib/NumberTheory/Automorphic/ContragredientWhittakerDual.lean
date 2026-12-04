module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Contragredient Whittaker Involution and Laurent Schur Character Duality

In the local theory of Jacquet, Piatetski-Shapiro, and Shalika (1983, §2.7) and the unramified
Whittaker formula of Casselman and Shalika (1980, §§4–5), passing from an irreducible generic
representation `π` of `GL_n(F)` to its contragredient `π̃` on the Whittaker model `𝒲(π, ψ)` is
governed by the **Gelfand–Kazhdan outer Cartan–Weyl involution**

`g^ι := w₀ · (g⁻¹)ᵀ · w₀`,

where `w₀` is the longest Weyl permutation matrix `(w₀)_{i,j} = δ_{j, n-1-i}`. Conjugation by
`w₀` restores upper-triangularity after transpose-inversion, reverses the simple roots of the
maximal unipotent subgroup `U_n`, and negates the generic superdiagonal sum `∑_k u_{k, k+1}` so
that `W̃(g) := W(g^ι)` transforms under the inverse additive character `ψ⁻¹`. On the diagonal
torus and dominant coweight cone `λ₁ ≥ ⋯ ≥ λₙ`, `ι` induces the contragredient involution
`λ ↦ -w₀(λ) = (-λₙ, …, -λ₁)`, under which the Borel modulus pairing `⟨2ρ, λ⟩` is invariant and
the Laurent Schur character satisfies the unconditional identity `χ_{-w₀ λ}(α) = χ_λ(α⁻¹)`.

## Main definitions

* `Automorphic.ContragredientDual.longestWeylMat`, `Automorphic.ContragredientDual.longestWeylUnit`:
  the longest Weyl reversal permutation matrix `w₀` and its `GL_n(R)` unit.
* `Automorphic.ContragredientDual.transposeInvEquiv`,
  `Automorphic.ContragredientDual.cartanWeylInvolution`: naive transpose-inversion `g ↦ (g⁻¹)ᵀ`
  and the Gelfand–Kazhdan outer Cartan–Weyl `MulEquiv` `g ↦ w₀ · (g⁻¹)ᵀ · w₀`.
* `Automorphic.ContragredientDual.IsUpperUnipotent`, `Automorphic.ContragredientDual.superdiagSum`,
  `Automorphic.ContragredientDual.simpleRootUnit`,
  `Automorphic.ContragredientDual.diagonalTorusUnit`: upper-triangular unipotent matrices, the
  generic Whittaker superdiagonal linear functional, simple-root unipotent units, and diagonal
  torus units.
* `Automorphic.ContragredientDual.dualDominantWeight`,
  `Automorphic.ContragredientDual.dualDominantWeightPerm`: the contragredient involution
  `λ ↦ -w₀(λ)` on `TauCeti.DominantWeight n`.
* `Automorphic.ContragredientDual.dualLaurentSchurEval`: determinant-twist normalized Laurent
  Schur character `χ_λ(α)` of a rational dominant weight at torus units `α : Fin n → Rˣ`.

## Main results

* `Automorphic.ContragredientDual.cartanWeylInvolution_cartanWeylInvolution`,
  `Automorphic.ContragredientDual.IsUpperUnipotent.cartanWeylInvolution`,
  `Automorphic.ContragredientDual.superdiagSum_cartanWeylInvolution`,
  `Automorphic.ContragredientDual.cartanWeylInvolution_simpleRootUnit`,
  `Automorphic.ContragredientDual.cartanWeylInvolution_diagonalTorusUnit`: involutivity, Borel
  unipotent preservation, generic character negation, simple-root reversal, and torus inversion.
* `Automorphic.ContragredientDual.sum_twoRho_mul_dualDominantWeight`: Borel `2ρ`-pairing
  invariance under `λ ↦ -w₀(λ)`.
* `Automorphic.ContragredientDual.dualLaurentSchurEval_dualDominantWeight`: unconditional
  contragredient Laurent Schur identity `χ_{-w₀ λ}(α) = χ_λ(α⁻¹)` over any commutative ring.
* `Automorphic.ContragredientDual.dualLaurentSchurEval_dualDominantWeight_of_norm_eq_one`,
  `Automorphic.ContragredientDual.mul_dualLaurentSchurEval_dualDominantWeight_eq_normSq`:
  complex conjugation symmetry and Rankin–Selberg diagonal nonnegativity for unitary Satake
  parameters.
* `Automorphic.ContragredientDual.padicGL2UnipotentWitness`,
  `Automorphic.ContragredientDual.padicGL3HeisenbergWitness`,
  `Automorphic.ContragredientDual.adjointWeight2_eval`,
  `Automorphic.ContragredientDual.mixedAsymWeight2_rat_witness`,
  `Automorphic.ContragredientDual.adjointWeight3_eval`: explicit `p`-adic `GL_2(ℚ_p)` and
  `GL_3(ℚ_p)` matrix witnesses and mixed-sign non-polynomial dominant weight evaluations.
* `Automorphic.ContragredientDual.not_isUpperUnipotent_transposeInvEquiv_simpleRootUnit`,
  `Automorphic.ContragredientDual.not_antitone_neg_fundamentalFirstWeight`: sharpness witnesses
  showing naive transpose-inversion without `w₀` breaks upper-unipotence and chamber dominance.

## References

* W. Casselman and J. Shalika, *The unramified principal series of p-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), no. 2, 207–231, §§4–5.
* H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J.
  Math. **105** (1983), no. 2, 367–464, §2.7.
-/

@[expose] public section

open Finset MvPolynomial

namespace Automorphic.ContragredientDual

/-! ### 1. Longest Weyl Matrix and the Outer Cartan–Weyl Involution -/

/-- The **longest Weyl permutation matrix** `w₀` in `M_n(R)`, reversing the standard basis via
`Fin.rev` so that `(w₀)_{i, j} = 1` when `Fin.rev i = j` and `0` otherwise. -/
def longestWeylMat (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) Fin.rev id

/-- Entry formula `(w₀)_{i, j} = if j = Fin.rev i then 1 else 0` for `longestWeylMat`. -/
@[simp]
theorem longestWeylMat_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    longestWeylMat n R i j = if j = Fin.rev i then 1 else 0 := by
  simp [longestWeylMat, Matrix.one_apply, eq_comm]

/-- The longest Weyl permutation matrix is symmetric. -/
@[scoped simp]
theorem transpose_longestWeylMat (n : ℕ) (R : Type*) [CommRing R] :
    (longestWeylMat n R).transpose = longestWeylMat n R := by
  ext i j
  rw [Matrix.transpose_apply, longestWeylMat_apply, longestWeylMat_apply]
  have hiff : (i = Fin.rev j) ↔ (j = Fin.rev i) :=
    ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp [hiff]

/-- Left multiplication by `longestWeylMat` reverses row indices via `Fin.rev`. -/
@[scoped simp]
theorem longestWeylMat_mul_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (longestWeylMat n R * A) i j = A (Fin.rev i) j := by
  rw [Matrix.mul_apply]
  simp only [longestWeylMat_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- Right multiplication by `longestWeylMat` reverses column indices via `Fin.rev`. -/
@[scoped simp]
theorem mul_longestWeylMat_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * longestWeylMat n R) i j = A i (Fin.rev j) := by
  change (A * longestWeylMat n R).transpose j i = A.transpose (Fin.rev j) i
  rw [Matrix.transpose_mul, transpose_longestWeylMat, longestWeylMat_mul_apply]

/-- The longest Weyl matrix is an involution: `w₀ * w₀ = 1`. -/
@[scoped simp]
theorem longestWeylMat_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    longestWeylMat n R * longestWeylMat n R = 1 := by
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- The longest Weyl permutation matrix packaged as a unit `w₀ ∈ GL_n(R)`. -/
def longestWeylUnit (n : ℕ) (R : Type*) [CommRing R] : (Matrix (Fin n) (Fin n) R)ˣ where
  val := longestWeylMat n R
  inv := longestWeylMat n R
  val_inv := longestWeylMat_mul_self n R
  inv_val := longestWeylMat_mul_self n R

/-- Underlying matrix of `longestWeylUnit`. -/
@[scoped simp]
theorem val_longestWeylUnit (n : ℕ) (R : Type*) [CommRing R] :
    (longestWeylUnit n R : Matrix (Fin n) (Fin n) R) = longestWeylMat n R :=
  rfl

/-- Inverse of `longestWeylUnit` equals itself. -/
@[scoped simp]
theorem longestWeylUnit_inv (n : ℕ) (R : Type*) [CommRing R] :
    (longestWeylUnit n R)⁻¹ = longestWeylUnit n R :=
  Units.ext rfl

/-- Squaring `longestWeylUnit` yields `1` in `GL_n(R)`. -/
@[scoped simp]
theorem longestWeylUnit_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    longestWeylUnit n R * longestWeylUnit n R = 1 :=
  Units.ext (longestWeylMat_mul_self n R)

/-- The **naive transpose-inverse automorphism** `g ↦ (g⁻¹)ᵀ` of `(Matrix (Fin n) (Fin n) R)ˣ`
over a commutative ring `R`. -/
def transposeInvEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix (Fin n) (Fin n) R)ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun g :=
    { val := (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose
      inv := (g : Matrix (Fin n) (Fin n) R).transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  invFun g :=
    { val := (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose
      inv := (g : Matrix (Fin n) (Fin n) R).transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv g := Units.ext (Matrix.transpose_transpose (g : Matrix (Fin n) (Fin n) R))
  right_inv g := Units.ext (Matrix.transpose_transpose (g : Matrix (Fin n) (Fin n) R))
  map_mul' g h := by
    apply Units.ext
    change (↑(g * h)⁻¹ : Matrix (Fin n) (Fin n) R).transpose =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose *
        (↑h⁻¹ : Matrix (Fin n) (Fin n) R).transpose
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Underlying matrix of `transposeInvEquiv n R g` is `(g⁻¹)ᵀ`. -/
@[scoped simp]
theorem val_transposeInvEquiv (n : ℕ) (R : Type*) [CommRing R]
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    (transposeInvEquiv n R g : Matrix (Fin n) (Fin n) R) =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose :=
  rfl

/-- Naive transpose-inversion is involutive. -/
@[scoped simp]
theorem transposeInvEquiv_transposeInvEquiv (n : ℕ) (R : Type*) [CommRing R]
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    transposeInvEquiv n R (transposeInvEquiv n R g) = g :=
  (transposeInvEquiv n R).left_inv g

/-- The **Gelfand–Kazhdan outer Cartan–Weyl involution** `g^ι = w₀ · (g⁻¹)ᵀ · w₀` on
`(Matrix (Fin n) (Fin n) R)ˣ`, realized as a multiplicative group equivalence. -/
def cartanWeylInvolution (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix (Fin n) (Fin n) R)ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun g := longestWeylUnit n R * transposeInvEquiv n R g * longestWeylUnit n R
  invFun g := longestWeylUnit n R * transposeInvEquiv n R g * longestWeylUnit n R
  left_inv g := by
    dsimp only
    have hw : transposeInvEquiv n R (longestWeylUnit n R) = longestWeylUnit n R :=
      Units.ext (transpose_longestWeylMat n R)
    rw [map_mul, map_mul, hw, transposeInvEquiv_transposeInvEquiv]
    simp only [mul_assoc, longestWeylUnit_mul_self, mul_one]
    rw [← mul_assoc (longestWeylUnit n R) (longestWeylUnit n R) g,
      longestWeylUnit_mul_self, one_mul]
  right_inv g := by
    dsimp only
    have hw : transposeInvEquiv n R (longestWeylUnit n R) = longestWeylUnit n R :=
      Units.ext (transpose_longestWeylMat n R)
    rw [map_mul, map_mul, hw, transposeInvEquiv_transposeInvEquiv]
    simp only [mul_assoc, longestWeylUnit_mul_self, mul_one]
    rw [← mul_assoc (longestWeylUnit n R) (longestWeylUnit n R) g,
      longestWeylUnit_mul_self, one_mul]
  map_mul' g h := by
    rw [map_mul]
    calc longestWeylUnit n R * (transposeInvEquiv n R g * transposeInvEquiv n R h) *
          longestWeylUnit n R
        = longestWeylUnit n R * transposeInvEquiv n R g * 1 *
            (transposeInvEquiv n R h * longestWeylUnit n R) := by
          simp only [mul_assoc, mul_one]
      _ = (longestWeylUnit n R * transposeInvEquiv n R g * longestWeylUnit n R) *
            (longestWeylUnit n R * transposeInvEquiv n R h * longestWeylUnit n R) := by
          rw [← longestWeylUnit_mul_self n R]
          simp only [mul_assoc]

/-- Factorization of `cartanWeylInvolution` as `w₀ * (g⁻¹)ᵀ * w₀` in `GL_n(R)`. -/
theorem cartanWeylInvolution_eq_conj (n : ℕ) (R : Type*) [CommRing R]
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    cartanWeylInvolution n R g =
      longestWeylUnit n R * transposeInvEquiv n R g * longestWeylUnit n R :=
  rfl

/-- Matrix-level formula `(g^ι) = w₀ * (g⁻¹)ᵀ * w₀`. -/
theorem val_cartanWeylInvolution {n : ℕ} {R : Type*} [CommRing R]
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    (cartanWeylInvolution n R g : Matrix (Fin n) (Fin n) R) =
      longestWeylMat n R * (↑g⁻¹ : Matrix (Fin n) (Fin n) R).transpose * longestWeylMat n R :=
  rfl

/-- Entrywise anti-diagonal reflection of the inverse:
`(g^ι)_{i, j} = (g⁻¹)_{Fin.rev j, Fin.rev i}`. -/
@[scoped simp]
theorem cartanWeylInvolution_entry {n : ℕ} {R : Type*} [CommRing R]
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (i j : Fin n) :
    (cartanWeylInvolution n R g : Matrix (Fin n) (Fin n) R) i j =
      (↑g⁻¹ : Matrix (Fin n) (Fin n) R) (Fin.rev j) (Fin.rev i) := by
  rw [val_cartanWeylInvolution, mul_longestWeylMat_apply, longestWeylMat_mul_apply,
    Matrix.transpose_apply]

/-- The outer Cartan–Weyl automorphism is involutive: `(g^ι)^ι = g`. -/
@[scoped simp]
theorem cartanWeylInvolution_cartanWeylInvolution {n : ℕ} {R : Type*} [CommRing R]
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    cartanWeylInvolution n R (cartanWeylInvolution n R g) = g :=
  (cartanWeylInvolution n R).left_inv g

/-- The inverse equivalence of `cartanWeylInvolution` is itself. -/
@[scoped simp]
theorem cartanWeylInvolution_symm (n : ℕ) (R : Type*) [CommRing R] :
    (cartanWeylInvolution n R).symm = cartanWeylInvolution n R :=
  rfl

/-! ### 2. Upper-Unipotent Preservation, Simple-Root Reversal, and Torus Inversion -/

/-- A matrix `M : Matrix (Fin n) (Fin n) R` is **upper-triangular unipotent** if all entries
strictly below the main diagonal vanish and all diagonal entries equal `1`. -/
def IsUpperUnipotent {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, j < i → M i j = 0) ∧ ∀ i : Fin n, M i i = 1

/-- Unfolding characterization of `IsUpperUnipotent`. -/
@[simp]
theorem isUpperUnipotent_iff {n : ℕ} {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R} :
    IsUpperUnipotent M ↔ (∀ i j : Fin n, j < i → M i j = 0) ∧ ∀ i : Fin n, M i i = 1 :=
  Iff.rfl

/-- Inverse of an upper-triangular unipotent unit in `GL_n(R)` remains upper-triangular
unipotent. -/
theorem IsUpperUnipotent.inv_unit {n : ℕ} {R : Type*} [CommRing R]
    {u : (Matrix (Fin n) (Fin n) R)ˣ}
    (hu : IsUpperUnipotent (u : Matrix (Fin n) (Fin n) R)) :
    IsUpperUnipotent (↑u⁻¹ : Matrix (Fin n) (Fin n) R) := by
  have hmul : (↑u⁻¹ : Matrix (Fin n) (Fin n) R) * (u : Matrix (Fin n) (Fin n) R) = 1 :=
    Units.inv_mul u
  have hsub : ∀ (m : ℕ) (hm : m < n) (i : Fin n),
      (⟨m, hm⟩ : Fin n) < i → (↑u⁻¹ : Matrix (Fin n) (Fin n) R) i ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm i hlt
      let j : Fin n := ⟨m, hm⟩
      have hij_ne : i ≠ j := hlt.ne'
      have hzero :
          ((↑u⁻¹ : Matrix (Fin n) (Fin n) R) * (u : Matrix (Fin n) (Fin n) R)) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne hij_ne]
      rw [Matrix.mul_apply] at hzero
      have hrest : ∑ k ∈ univ.erase j,
          (↑u⁻¹ : Matrix (Fin n) (Fin n) R) i k * (u : Matrix (Fin n) (Fin n) R) k j = 0 := by
        refine sum_eq_zero fun k hk => ?_
        rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with hkj | hjk
        · rw [ih k.1 hkj k.2 i (hkj.trans hlt), zero_mul]
        · rw [hu.1 k j hjk, mul_zero]
      rw [← add_sum_erase _ _ (mem_univ j), hrest, add_zero, hu.2 j, mul_one] at hzero
      exact hzero
  have hsub_all : ∀ i j : Fin n, j < i → (↑u⁻¹ : Matrix (Fin n) (Fin n) R) i j = 0 :=
    fun i j hji => hsub j.1 j.2 i hji
  refine ⟨hsub_all, fun i => ?_⟩
  have hdiag : ((↑u⁻¹ : Matrix (Fin n) (Fin n) R) * (u : Matrix (Fin n) (Fin n) R)) i i = 1 := by
    rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hdiag
  have hrest : ∑ k ∈ univ.erase i,
      (↑u⁻¹ : Matrix (Fin n) (Fin n) R) i k * (u : Matrix (Fin n) (Fin n) R) k i = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with hki | hik
    · rw [hsub_all i k hki, zero_mul]
    · rw [hu.1 k i hik, mul_zero]
  rw [← add_sum_erase _ _ (mem_univ i), hrest, add_zero, hu.2 i, mul_one] at hdiag
  exact hdiag

/-- **Upper-unipotent invariance**: the outer Cartan–Weyl involution preserves the maximal
upper-triangular unipotent subgroup. -/
theorem IsUpperUnipotent.cartanWeylInvolution {n : ℕ} {R : Type*} [CommRing R]
    {u : (Matrix (Fin n) (Fin n) R)ˣ}
    (hu : IsUpperUnipotent (u : Matrix (Fin n) (Fin n) R)) :
    IsUpperUnipotent
      (Automorphic.ContragredientDual.cartanWeylInvolution n R u : Matrix (Fin n) (Fin n) R) := by
  have hinv := hu.inv_unit
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [cartanWeylInvolution_entry]
    exact hinv.1 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hji)
  · rw [cartanWeylInvolution_entry]
    exact hinv.2 (Fin.rev i)

/-- The **generic Whittaker superdiagonal sum** `∑_{k=0}^{n-2} M_{k, k+1}` of an `n × n` matrix,
vanishing for `n ≤ 1`. -/
def superdiagSum : {n : ℕ} → {R : Type*} → [CommRing R] → Matrix (Fin n) (Fin n) R → R
  | 0, _, _, _ => 0
  | _ + 1, _, _, M => ∑ k : Fin _, M k.castSucc k.succ

/-- Superdiagonal sum on the `0 × 0` matrix is `0`. -/
@[simp]
theorem superdiagSum_zero {R : Type*} [CommRing R] (M : Matrix (Fin 0) (Fin 0) R) :
    superdiagSum M = 0 :=
  rfl

/-- Superdiagonal sum on `(m + 1) × (m + 1)` matrices unfolds to
`∑ k : Fin m, M k.castSucc k.succ`. -/
@[simp]
theorem superdiagSum_succ {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    superdiagSum M = ∑ k : Fin m, M k.castSucc k.succ :=
  rfl

/-- Inverting an upper-triangular unipotent unit negates every first-superdiagonal entry. -/
theorem IsUpperUnipotent.inv_superdiag_entry {m : ℕ} {R : Type*} [CommRing R]
    {u : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ}
    (hu : IsUpperUnipotent (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) (k : Fin m) :
    (↑u⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ =
      -(u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ := by
  have hinv := hu.inv_unit
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  have hzero : ((↑u⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *
      (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) k.castSucc k.succ = 0 := by
    rw [Units.inv_mul, Matrix.one_apply_ne hne]
  rw [Matrix.mul_apply] at hzero
  have hrest : ∑ c ∈ (univ.erase k.castSucc).erase k.succ,
      (↑u⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc c *
        (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) c k.succ = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have hc1 : c ≠ k.succ := (mem_erase.mp hc).1
    have hc2 : c ≠ k.castSucc := (mem_erase.mp (mem_erase.mp hc).2).1
    by_cases hlt : c < k.castSucc
    · rw [hinv.1 k.castSucc c hlt, zero_mul]
    · have hgt : k.succ < c := by
        have hle : (k.1 : ℕ) ≤ (c : ℕ) := Fin.le_def.mp (le_of_not_gt hlt)
        have hne1 : (c : ℕ) ≠ k.1 := fun h => hc2 (Fin.ext h)
        have hne2 : (c : ℕ) ≠ k.1 + 1 := fun h => hc1 (Fin.ext h)
        have hgt_nat : (k.succ : ℕ) < (c : ℕ) := by
          rw [Fin.val_succ]
          omega
        exact Fin.lt_def.mpr hgt_nat
      rw [hu.1 c k.succ hgt, mul_zero]
  have hmem_succ : k.succ ∈ univ.erase k.castSucc := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ k.castSucc), ← add_sum_erase _ _ hmem_succ,
    hrest, add_zero, hinv.2 k.castSucc, one_mul, hu.2 k.succ, mul_one] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- On any upper-unipotent unit, `cartanWeylInvolution` reverses and negates the superdiagonal
entries: `(u^ι)_{k, k+1} = -u_{m-1-k, m-k}`. -/
theorem IsUpperUnipotent.cartanWeylInvolution_superdiag_entry {m : ℕ} {R : Type*} [CommRing R]
    {u : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ}
    (hu : IsUpperUnipotent (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) (k : Fin m) :
    (Automorphic.ContragredientDual.cartanWeylInvolution (m + 1) R u :
        Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ =
      -(u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.rev k).castSucc (Fin.rev k).succ := by
  have hrev_succ : Fin.rev k.succ = (Fin.rev k).castSucc := by
    ext
    have hk := k.isLt
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega
  have hrev_cs : Fin.rev k.castSucc = (Fin.rev k).succ := by
    ext
    have hk := k.isLt
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [cartanWeylInvolution_entry, hrev_succ, hrev_cs, hu.inv_superdiag_entry]

/-- **Generic Whittaker character negation**: for every upper-triangular unipotent `u ∈ GL_n(R)`,
`superdiagSum (u^ι) = - superdiagSum u`, explaining why `W̃(g) := W(g^ι)` transforms by `ψ⁻¹`. -/
theorem superdiagSum_cartanWeylInvolution {n : ℕ} {R : Type*} [CommRing R]
    {u : (Matrix (Fin n) (Fin n) R)ˣ}
    (hu : IsUpperUnipotent (u : Matrix (Fin n) (Fin n) R)) :
    superdiagSum (cartanWeylInvolution n R u : Matrix (Fin n) (Fin n) R) =
      -superdiagSum (u : Matrix (Fin n) (Fin n) R) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [superdiagSum_succ, superdiagSum_succ]
    have hcongr : ∑ k : Fin m,
        (cartanWeylInvolution (m + 1) R u :
            Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ =
        -∑ k : Fin m,
          (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.rev k).castSucc (Fin.rev k).succ := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k _ => hu.cartanWeylInvolution_superdiag_entry k
    rw [hcongr]
    congr 1
    exact Equiv.sum_comp Fin.revPerm fun k : Fin m =>
      (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ

/-- Nilpotent single-entry helper:
`(I + x E_{i, i+1}) * (I + y E_{i, i+1}) = I + (x + y) E_{i, i+1}`. -/
private theorem one_add_single_castSucc_succ_mul (m : ℕ) {R : Type*} [CommRing R]
    (i : Fin m) (x y : R) :
    (1 + Matrix.single i.castSucc i.succ x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *
      (1 + Matrix.single i.castSucc i.succ y) =
      1 + Matrix.single i.castSucc i.succ (x + y) := by
  have hsq : (Matrix.single i.castSucc i.succ x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *
      Matrix.single i.castSucc i.succ y = 0 :=
    Matrix.single_mul_single_of_ne x i.castSucc i.succ i.castSucc Fin.castSucc_lt_succ.ne' y
  rw [mul_add, mul_one, add_mul, one_mul, hsq, add_zero, add_assoc, ← Matrix.single_add]

/-- The **simple-root unipotent unit** `I + x E_{i, i+1} ∈ GL_{m+1}(R)` for `i : Fin m`. -/
def simpleRootUnit (m : ℕ) (R : Type*) [CommRing R] (i : Fin m) (x : R) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ where
  val := 1 + Matrix.single i.castSucc i.succ x
  inv := 1 + Matrix.single i.castSucc i.succ (-x)
  val_inv := by
    rw [one_add_single_castSucc_succ_mul, add_neg_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    rw [one_add_single_castSucc_succ_mul, neg_add_cancel, Matrix.single_zero, add_zero]

/-- Underlying matrix of `simpleRootUnit m R i x` is `1 + Matrix.single i.castSucc i.succ x`. -/
@[scoped simp]
theorem val_simpleRootUnit (m : ℕ) (R : Type*) [CommRing R] (i : Fin m) (x : R) :
    (simpleRootUnit m R i x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      1 + Matrix.single i.castSucc i.succ x :=
  rfl

/-- Inverse of `simpleRootUnit m R i x` is `simpleRootUnit m R i (-x)`. -/
@[scoped simp]
theorem simpleRootUnit_inv (m : ℕ) (R : Type*) [CommRing R] (i : Fin m) (x : R) :
    (simpleRootUnit m R i x)⁻¹ = simpleRootUnit m R i (-x) :=
  Units.ext rfl

/-- Every simple-root unipotent element `I + x E_{i, i+1}` is upper-triangular unipotent. -/
theorem isUpperUnipotent_simpleRootUnit (m : ℕ) (R : Type*) [CommRing R] (i : Fin m) (x : R) :
    IsUpperUnipotent (simpleRootUnit m R i x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · rw [val_simpleRootUnit, Matrix.add_apply, Matrix.one_apply_ne hba.ne', Matrix.single_apply]
    have hne : ¬(i.castSucc = a ∧ i.succ = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hba Fin.castSucc_lt_succ
    simp [hne]
  · rw [val_simpleRootUnit, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    have hne : ¬(i.castSucc = a ∧ i.succ = a) := by
      rintro ⟨h1, h2⟩
      exact Fin.castSucc_lt_succ.ne (h1.trans h2.symm)
    simp [hne]

/-- Superdiagonal sum of `I + x E_{i, i+1}` equals `x`. -/
theorem superdiagSum_simpleRootUnit (m : ℕ) (R : Type*) [CommRing R] (i : Fin m) (x : R) :
    superdiagSum (simpleRootUnit m R i x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = x := by
  rw [superdiagSum_succ]
  have hterm : ∀ k : Fin m,
      (simpleRootUnit m R i x : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ =
        if i = k then x else 0 := by
    intro k
    rw [val_simpleRootUnit, Matrix.add_apply, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne,
      zero_add, Matrix.single_apply]
    simp
  simp only [hterm, sum_ite_eq, mem_univ, ite_true]

/-- **Simple-root reversal**: `cartanWeylInvolution` maps `I + x E_{i, i+1}` to
`I - x E_{Fin.rev i, Fin.rev i + 1}`, reversing the simple roots and negating the parameter. -/
@[scoped simp]
theorem cartanWeylInvolution_simpleRootUnit (m : ℕ) (R : Type*) [CommRing R]
    (i : Fin m) (x : R) :
    cartanWeylInvolution (m + 1) R (simpleRootUnit m R i x) =
      simpleRootUnit m R (Fin.rev i) (-x) := by
  have hcs : Fin.rev (Fin.rev i).castSucc = i.succ := by
    ext
    have hi := i.isLt
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  have hsc : Fin.rev (Fin.rev i).succ = i.castSucc := by
    ext
    have hi := i.isLt
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  apply Units.ext
  ext a b
  rw [cartanWeylInvolution_entry, simpleRootUnit_inv, val_simpleRootUnit, val_simpleRootUnit,
    Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.single_apply]
  have hdiag_iff : (Fin.rev b = Fin.rev a) ↔ a = b :=
    ⟨fun h => (Fin.rev_injective h).symm, fun h => by rw [h]⟩
  have hsingle_iff :
      (i.castSucc = Fin.rev b ∧ i.succ = Fin.rev a) ↔
        ((Fin.rev i).castSucc = a ∧ (Fin.rev i).succ = b) := by
    refine ⟨fun ⟨hb, ha⟩ => ⟨?_, ?_⟩, fun ⟨ha, hb⟩ => ⟨?_, ?_⟩⟩
    · apply Fin.rev_injective
      rw [hcs, ← ha]
    · apply Fin.rev_injective
      rw [hsc, ← hb]
    · rw [← hb, hsc]
    · rw [← ha, hcs]
  simp [hdiag_iff, hsingle_iff]

/-- The **diagonal torus embedding** `(Fin n → Rˣ) →* GL_n(R)` defined via
`Units.map (Matrix.diagonalRingHom (Fin n) R).toMonoidHom` composed with `MulEquiv.piUnits.symm`. -/
def diagonalTorusUnit {n : ℕ} {R : Type*} [CommRing R] :
    (Fin n → Rˣ) →* (Matrix (Fin n) (Fin n) R)ˣ :=
  (Units.map (Matrix.diagonalRingHom (Fin n) R).toMonoidHom).comp
    (MulEquiv.piUnits (ι := Fin n) (M := fun _ => R)).symm.toMonoidHom

/-- Underlying matrix of `diagonalTorusUnit d` is `Matrix.diagonal (fun i => (d i : R))`. -/
@[scoped simp]
theorem val_diagonalTorusUnit {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagonalTorusUnit d : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun i => (d i : R)) :=
  rfl

/-- **Diagonal torus action of the outer Cartan–Weyl involution**: on diagonal torus units,
`cartanWeylInvolution` acts by `d ↦ (d ∘ Fin.rev)⁻¹`. -/
@[scoped simp]
theorem cartanWeylInvolution_diagonalTorusUnit {n : ℕ} {R : Type*} [CommRing R]
    (d : Fin n → Rˣ) :
    cartanWeylInvolution n R (diagonalTorusUnit d) = diagonalTorusUnit (d ∘ Fin.rev)⁻¹ := by
  have hinv_d : (diagonalTorusUnit d)⁻¹ = diagonalTorusUnit d⁻¹ :=
    (map_inv diagonalTorusUnit d).symm
  apply Units.ext
  ext i j
  rw [cartanWeylInvolution_entry, hinv_d, val_diagonalTorusUnit, val_diagonalTorusUnit]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · have hrev_ne : Fin.rev j ≠ Fin.rev i := fun hr => hij (Fin.rev_injective hr).symm
    rw [Matrix.diagonal_apply_ne _ hrev_ne, Matrix.diagonal_apply_ne _ hij]

/-! ### 3. Contragredient Dominant Coweight Involution on `TauCeti.DominantWeight n` -/

/-- Reversing and negating a dominant weight `λ₁ ≥ ⋯ ≥ λₙ` preserves the `Antitone` condition. -/
theorem antitone_neg_comp_rev {n : ℕ} (lam : TauCeti.DominantWeight n) :
    Antitone (fun i : Fin n => -lam.1 (Fin.rev i)) :=
  fun _ _ hij => neg_le_neg (lam.antitone (Fin.rev_le_rev.mpr hij))

/-- The **contragredient dominant weight** `-w₀(λ) = (-λₙ, …, -λ₁)` of `lam : DominantWeight n`,
indexing the contragredient rational representation and dual Satake coweight of `GL_n`. -/
def dualDominantWeight {n : ℕ} (lam : TauCeti.DominantWeight n) : TauCeti.DominantWeight n :=
  ⟨fun i => -lam.1 (Fin.rev i), antitone_neg_comp_rev lam⟩

/-- Entrywise formula `(dualDominantWeight lam).1 i = -lam.1 (Fin.rev i)`. -/
@[scoped simp]
theorem dualDominantWeight_apply {n : ℕ} (lam : TauCeti.DominantWeight n) (i : Fin n) :
    (dualDominantWeight lam).1 i = -lam.1 (Fin.rev i) :=
  rfl

/-- The contragredient coweight map is involutive: `-w₀(-w₀ λ) = λ`. -/
@[simp]
theorem dualDominantWeight_dualDominantWeight {n : ℕ} (lam : TauCeti.DominantWeight n) :
    dualDominantWeight (dualDominantWeight lam) = lam := by
  ext i
  rw [dualDominantWeight_apply, dualDominantWeight_apply, neg_neg, Fin.rev_rev]

/-- The contragredient dominant weight involution packaged as a permutation of
`TauCeti.DominantWeight n`. -/
def dualDominantWeightPerm (n : ℕ) : Equiv.Perm (TauCeti.DominantWeight n) where
  toFun := dualDominantWeight
  invFun := dualDominantWeight
  left_inv := dualDominantWeight_dualDominantWeight
  right_inv := dualDominantWeight_dualDominantWeight

/-- Coercion of `dualDominantWeightPerm n` is `dualDominantWeight`. -/
@[scoped simp]
theorem dualDominantWeightPerm_apply {n : ℕ} (lam : TauCeti.DominantWeight n) :
    dualDominantWeightPerm n lam = dualDominantWeight lam :=
  rfl

/-- Total degree (central character exponent) is negated under `dualDominantWeight`. -/
theorem sum_dualDominantWeight {n : ℕ} (lam : TauCeti.DominantWeight n) :
    ∑ i : Fin n, (dualDominantWeight lam).1 i = -∑ i : Fin n, lam.1 i := by
  simp only [dualDominantWeight_apply, sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm fun i : Fin n => lam.1 i

/-- **Borel `2ρ`-invariance**: the pairing `⟨2ρ, λ⟩ = ∑_i (n - 1 - 2i) λ_i` governing the Borel
modulus factor `δ_B^{1/2}(ϖ^λ)` in the Casselman–Shalika normalization is invariant under
`dualDominantWeight`. -/
theorem sum_twoRho_mul_dualDominantWeight {n : ℕ} (lam : TauCeti.DominantWeight n) :
    ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (dualDominantWeight lam).1 i =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam.1 i := by
  rw [← Equiv.sum_comp Fin.revPerm
    (fun i : Fin n => ((n : ℤ) - 1 - 2 * (i : ℤ)) * (dualDominantWeight lam).1 i)]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hrev_nat : ((Fin.revPerm i : Fin n) : ℕ) = n - 1 - (i : ℕ) := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hrev_int : (((Fin.revPerm i : Fin n) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
    rw [hrev_nat]
    omega
  rw [hrev_int, Fin.revPerm_apply, dualDominantWeight_apply, Fin.rev_rev]
  ring

/-- Determinant shifts anti-commute with `dualDominantWeight`:
`dualDominantWeight (lam.shift m) = (dualDominantWeight lam).shift (-m)`. -/
@[simp]
theorem dualDominantWeight_shift {n : ℕ} (lam : TauCeti.DominantWeight n) (m : ℤ) :
    dualDominantWeight (lam.shift m) = (dualDominantWeight lam).shift (-m) := by
  ext i
  rw [dualDominantWeight_apply, TauCeti.DominantWeight.shift_apply,
    TauCeti.DominantWeight.shift_apply, dualDominantWeight_apply]
  omega

/-- On a nonempty weight `lam : DominantWeight (n + 1)`, the determinant-twist exponent
`(dualDominantWeight lam).detShift` equals `-lam.1 0`, the negated highest weight entry. -/
theorem detShift_dualDominantWeight_succ {n : ℕ} (lam : TauCeti.DominantWeight (n + 1)) :
    (dualDominantWeight lam).detShift = -lam.1 0 := by
  rw [TauCeti.DominantWeight.detShift_succ, dualDominantWeight_apply, Fin.rev_last]

/-- Symmetrically, the leading entry `(dualDominantWeight lam).1 0` equals `-lam.detShift`. -/
theorem dualDominantWeight_apply_zero_succ {n : ℕ} (lam : TauCeti.DominantWeight (n + 1)) :
    (dualDominantWeight lam).1 0 = -lam.detShift := by
  rw [dualDominantWeight_apply, Fin.rev_zero, TauCeti.DominantWeight.detShift_succ]

/-- Row lengths of the polynomial part `(dualDominantWeight lam).detShiftShape` are the
complementary box lengths `lam.1 0 - lam.1 (Fin.rev i)`. -/
theorem natCast_rowLen_detShiftShape_dualDominantWeight {n : ℕ}
    (lam : TauCeti.DominantWeight (n + 1)) (i : Fin (n + 1)) :
    (((dualDominantWeight lam).detShiftShape).rowLen i : ℤ) = lam.1 0 - lam.1 (Fin.rev i) := by
  have h := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift
    (dualDominantWeight lam) i
  rw [detShift_dualDominantWeight_succ, dualDominantWeight_apply] at h
  omega

/-! ### 4. Contragredient Laurent Schur Character Identity `χ_{-w₀ λ}(α) = χ_λ(α⁻¹)` -/

/-- The **Laurent Schur character evaluation** `χ_λ(α)` of a rational dominant weight
`lam : TauCeti.DominantWeight n` at torus units `alpha : Fin n → Rˣ`, defined via the canonical
determinant-twist decomposition `λ = detShiftShape(λ) + detShift(λ) · (1, …, 1)`:
`χ_λ(α) := (∏_i α_i)^{λₙ} · s_{detShiftShape(λ)}(α₀, …, α_{n-1})`. -/
noncomputable def dualLaurentSchurEval {n : ℕ} {R : Type*} [CommRing R]
    (lam : TauCeti.DominantWeight n) (alpha : Fin n → Rˣ) : R :=
  (((∏ i : Fin n, alpha i) ^ lam.detShift : Rˣ) : R) *
    eval (fun i : Fin n => (alpha i : R)) (TauCeti.diagramSchurPoly n R lam.detShiftShape)

/-- Unfolding theorem for `dualLaurentSchurEval`. -/
theorem dualLaurentSchurEval_def {n : ℕ} {R : Type*} [CommRing R]
    (lam : TauCeti.DominantWeight n) (alpha : Fin n → Rˣ) :
    dualLaurentSchurEval lam alpha =
      (((∏ i : Fin n, alpha i) ^ lam.detShift : Rˣ) : R) *
        eval (fun i : Fin n => (alpha i : R)) (TauCeti.diagramSchurPoly n R lam.detShiftShape) :=
  rfl

/-- **Shift-independence of Laurent Schur evaluation**: if `μ` is *any* Young diagram with at most
`n` rows and `m : ℤ` satisfies `μ_i + m = λ_i` for every `i : Fin n`, then
`dualLaurentSchurEval lam alpha = (∏_i α_i)^m · s_μ(α)`. -/
theorem dualLaurentSchurEval_eq_of_rowLen_add {n : ℕ} {R : Type*} [CommRing R]
    (lam : TauCeti.DominantWeight n) (alpha : Fin n → Rˣ) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {m : ℤ} (hm : ∀ i : Fin n, (μ.rowLen i : ℤ) + m = lam.1 i) :
    dualLaurentSchurEval lam alpha =
      (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) *
        eval (fun i : Fin n => (alpha i : R)) (TauCeti.diagramSchurPoly n R μ) := by
  cases n with
  | zero =>
    have hbot : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i =>
      Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hμ0 : μ = ⊥ := YoungDiagram.rowLen_injective (funext fun i => by
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.zero_le i)), hbot])
    have hd0 : lam.detShiftShape = ⊥ := YoungDiagram.rowLen_injective (funext fun i => by
      rw [TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le lam (Nat.zero_le i), hbot])
    rw [dualLaurentSchurEval_def, hμ0, hd0]
    simp [TauCeti.diagramSchurPoly_bot]
  | succ k =>
    have hlast := hm (Fin.last k)
    rw [← TauCeti.DominantWeight.detShift_succ] at hlast
    set c : ℕ := μ.rowLen (Fin.last k)
    have hmc : m + (c : ℤ) = lam.detShift := by
      omega
    have hrow : ∀ j < k + 1, μ.rowLen j = lam.detShiftShape.rowLen j + c := by
      intro j hj
      have h1 := hm ⟨j, hj⟩
      have h2 := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift lam ⟨j, hj⟩
      dsimp only at h1 h2
      omega
    have hd_col : lam.detShiftShape.colLen 0 ≤ k + 1 :=
      TauCeti.DominantWeight.colLen_zero_detShiftShape_le lam
    have hpoly := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R hd_col hμ hrow
    have hval_prod : ((∏ i : Fin (k + 1), alpha i : Rˣ) : R) = ∏ i : Fin (k + 1), (alpha i : R) :=
      map_prod (Units.coeHom R) alpha univ
    rw [hpoly, map_mul, map_pow, map_prod]
    simp only [eval_X]
    rw [dualLaurentSchurEval_def, ← hmc, zpow_add, Units.val_mul, zpow_natCast,
      Units.val_pow_eq_pow_val, hval_prod, mul_assoc]

/-- On a polynomial dominant weight `lam`, `dualLaurentSchurEval` agrees directly with evaluating
the ordinary Schur polynomial `TauCeti.diagramSchurPoly n R lam.shape`. -/
theorem dualLaurentSchurEval_of_isPolynomial {n : ℕ} {R : Type*} [CommRing R]
    {lam : TauCeti.DominantWeight n} (hl : lam.IsPolynomial) (alpha : Fin n → Rˣ) :
    dualLaurentSchurEval lam alpha =
      eval (fun i : Fin n => (alpha i : R)) (TauCeti.diagramSchurPoly n R lam.shape) := by
  have h := dualLaurentSchurEval_eq_of_rowLen_add lam alpha
    (TauCeti.DominantWeight.colLen_zero_shape_le lam) (m := 0) (fun i => by
      rw [add_zero, TauCeti.DominantWeight.natCast_rowLen_shape hl])
  rw [h, zpow_zero, Units.val_one, one_mul]

/-- Shifting `lam` by `m · (1, …, 1)` multiplies `dualLaurentSchurEval` by `(∏_i α_i)^m`. -/
@[simp]
theorem dualLaurentSchurEval_shift {n : ℕ} {R : Type*} [CommRing R]
    (lam : TauCeti.DominantWeight n) (m : ℤ) (alpha : Fin n → Rˣ) :
    dualLaurentSchurEval (lam.shift m) alpha =
      (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) * dualLaurentSchurEval lam alpha := by
  have h := dualLaurentSchurEval_eq_of_rowLen_add (lam.shift m) alpha
    (TauCeti.DominantWeight.colLen_zero_detShiftShape_le lam) (m := lam.detShift + m) (fun i => by
      rw [TauCeti.DominantWeight.shift_apply, ← add_assoc,
        TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift])
  rw [h, add_comm lam.detShift m, zpow_add, Units.val_mul, mul_assoc, ← dualLaurentSchurEval_def]

/-- Ring homomorphisms commute with `dualLaurentSchurEval`. -/
theorem map_dualLaurentSchurEval {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (lam : TauCeti.DominantWeight n) (alpha : Fin n → Rˣ) :
    φ (dualLaurentSchurEval lam alpha) =
      dualLaurentSchurEval lam (fun i => Units.map φ.toMonoidHom (alpha i)) := by
  have hunit_zpow : ∀ (u : Rˣ) (k : ℤ),
      φ ((u ^ k : Rˣ) : R) = (((Units.map φ.toMonoidHom u) ^ k : Sˣ) : S) := by
    intro u k
    rw [← map_zpow]
    rfl
  rw [dualLaurentSchurEval_def, dualLaurentSchurEval_def, map_mul, hunit_zpow, map_prod]
  congr 1
  rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly, map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [map_prod]
  exact prod_congr rfl fun i _ => map_pow φ _ _

/-- Universal polynomial identity over `MvPolynomial (Fin n) ℤ`: complementing a bounded Young
diagram `μ` inside an `n × C` rectangle (`C = μ.card + μ.rowLen 0`) sends `s_μ` to the tableau sum
with complemented letter weights `C - weight T i`, proved via Jacobi's bialternant identity in the
fraction field `FractionRing (MvPolynomial (Fin n) ℤ)`. -/
private theorem diagramSchurPoly_complement_eq_flip {n : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) :
    let C := μ.card + μ.rowLen 0
    let hanti : Antitone (fun i : Fin n => C - μ.rowLen (Fin.rev i)) :=
      fun _ _ hij => Nat.sub_le_sub_left (μ.rowLen_anti _ _ (Fin.rev_le_rev.mpr hij)) C
    let ν := YoungDiagram.ofRowLensFin (fun i : Fin n => C - μ.rowLen (Fin.rev i)) hanti
    TauCeti.diagramSchurPoly n ℤ ν =
      ∑ T : TauCeti.BoundedSSYT n μ,
        monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin n => C - TauCeti.BoundedSSYT.weight T i)
          (1 : ℤ) := by
  intro C hanti ν
  let A := MvPolynomial (Fin n) ℤ
  let K := FractionRing A
  refine IsFractionRing.injective A K ?_
  let x : Fin n → K := fun i => algebraMap A K (X i)
  have hx_ne : ∀ i : Fin n, x i ≠ 0 := by
    intro i hz
    have hX : (X i : A) = 0 := IsFractionRing.injective A K (hz.trans (map_zero _).symm)
    exact X_ne_zero i hX
  let y : Fin n → K := fun i => (x i)⁻¹
  have halg_eq_eval : ∀ p : A, algebraMap A K p = eval x (MvPolynomial.map (algebraMap ℤ K) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C, eval_C]
      exact (IsScalarTower.algebraMap_apply ℤ A K a).symm
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.map_X, map_mul, eval_X, hp]
  have hlhs : algebraMap A K (TauCeti.diagramSchurPoly n ℤ ν) =
      eval x (TauCeti.diagramSchurPoly n K ν) := by
    rw [halg_eq_eval, TauCeti.map_diagramSchurPoly]
  have hrhs : algebraMap A K (∑ T : TauCeti.BoundedSSYT n μ,
        monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin n => C - TauCeti.BoundedSSYT.weight T i)
          (1 : ℤ)) =
      (∏ i : Fin n, x i) ^ C * eval y (TauCeti.diagramSchurPoly n K μ) := by
    rw [halg_eq_eval, TauCeti.eval_diagramSchurPoly, map_sum, map_sum, Finset.mul_sum,
      ← prod_pow]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_monomial, map_one, eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hw : TauCeti.BoundedSSYT.weight T i ≤ C := by
      have hsum : ∑ j : Fin n, TauCeti.BoundedSSYT.weight T j = μ.card :=
        TauCeti.BoundedSSYT.sum_weight T
      have h1 : TauCeti.BoundedSSYT.weight T i ≤ μ.card := by
        rw [← hsum]
        exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact h1.trans (Nat.le_add_right _ _)
    change x i ^ (C - TauCeti.BoundedSSYT.weight T i) =
      x i ^ C * y i ^ TauCeti.BoundedSSYT.weight T i
    have hsplit : C = (C - TauCeti.BoundedSSYT.weight T i) + TauCeti.BoundedSSYT.weight T i := by
      omega
    conv_rhs =>
      rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hx_ne i), one_pow, mul_one]
  rw [hlhs, hrhs]
  have hν_col : ν.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti
  have hVx_eq : eval x (TauCeti.alternant (Fin n) K (fun j => n - 1 - (j : ℕ))) =
      algebraMap A K (TauCeti.alternant (Fin n) ℤ (fun j => n - 1 - (j : ℕ))) := by
    rw [halg_eq_eval]
    congr 1
    rw [TauCeti.alternant_def, TauCeti.alternant_def, RingHom.map_det]
    congr 1
    ext i j
    simp
  have hVx_ne : eval x (TauCeti.alternant (Fin n) K (fun j => n - 1 - (j : ℕ))) ≠ 0 := by
    rw [hVx_eq]
    intro hz
    exact TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase n)
      (IsFractionRing.injective A K (hz.trans (map_zero _).symm))
  refine mul_right_cancel₀ hVx_ne ?_
  have hbi_ν := congrArg (eval x) (TauCeti.diagramSchurPoly_mul_alternant (R := K) n ν hν_col)
  rw [map_mul] at hbi_ν
  have hbi_μ := congrArg (eval y) (TauCeti.diagramSchurPoly_mul_alternant (R := K) n μ hμ)
  rw [map_mul] at hbi_μ
  have heval_alt : ∀ (z : Fin n → K) (e : Fin n → ℕ),
      eval z (TauCeti.alternant (Fin n) K e) = (Matrix.of fun i j : Fin n => z i ^ e j).det := by
    intro z e
    rw [TauCeti.alternant_def, RingHom.map_det]
    congr 1
    ext i j
    simp
  have hdet_flip : ∀ (e e' : Fin n → ℕ) (M : ℕ),
      (∀ j : Fin n, e j + e' (Fin.rev j) = M) →
      (Matrix.of fun i j : Fin n => x i ^ e j).det =
        (∏ i : Fin n, x i) ^ M * ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
          (Matrix.of fun i j : Fin n => y i ^ e' j).det := by
    intro e e' M hsum
    have hmat : (Matrix.of fun i j : Fin n => x i ^ e j) =
        Matrix.of fun i j : Fin n => x i ^ M *
          ((Matrix.of fun a b : Fin n => y a ^ e' b).submatrix id Fin.revPerm) i j := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply]
      have hj := hsum j
      have hpow : x i ^ M = x i ^ e j * x i ^ e' (Fin.rev j) := by
        rw [← hj, pow_add]
      rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hx_ne i), one_pow, mul_one]
    rw [hmat, Matrix.det_mul_column, prod_pow, Matrix.det_permute']
    ring
  have hV_rel : eval x (TauCeti.alternant (Fin n) K (fun j => n - 1 - (j : ℕ))) =
      (∏ i : Fin n, x i) ^ (n - 1) *
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
          eval y (TauCeti.alternant (Fin n) K (fun j => n - 1 - (j : ℕ))) := by
    rw [heval_alt, heval_alt]
    refine hdet_flip _ _ (n - 1) fun j => ?_
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  have hN_rel : eval x (TauCeti.alternant (Fin n) K (fun j => ν.betaNumber n j)) =
      (∏ i : Fin n, x i) ^ (C + (n - 1)) *
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
          eval y (TauCeti.alternant (Fin n) K (fun j => μ.betaNumber n j)) := by
    rw [heval_alt, heval_alt]
    refine hdet_flip _ _ (C + (n - 1)) fun j => ?_
    have hj := j.isLt
    set r := μ.rowLen (Fin.rev j)
    have hr : r ≤ C := (μ.rowLen_anti 0 _ (Nat.zero_le _)).trans (Nat.le_add_left _ _)
    have hrev : (Fin.rev j : ℕ) = n - 1 - (j : ℕ) := by
      rw [Fin.val_rev]
      omega
    rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def,
      YoungDiagram.rowLen_ofRowLensFin]
    change (C - r) + (n - 1 - (j : ℕ)) + (r + (n - 1 - (Fin.rev j : ℕ))) = C + (n - 1)
    rw [hrev]
    omega
  rw [hbi_ν, hN_rel, ← hbi_μ, hV_rel]
  ring

/-- **Contragredient Laurent Schur Character Identity**: for every commutative ring `R`, dominant
weight `lam : TauCeti.DominantWeight n`, and torus units `alpha : Fin n → Rˣ`,
`χ_{-w₀ λ}(α) = χ_λ(α⁻¹)` unconditionally (without regularity or domain hypotheses on `R`). -/
@[simp]
theorem dualLaurentSchurEval_dualDominantWeight {n : ℕ} {R : Type*} [CommRing R]
    (lam : TauCeti.DominantWeight n) (alpha : Fin n → Rˣ) :
    dualLaurentSchurEval (dualDominantWeight lam) alpha =
      dualLaurentSchurEval lam (fun i => (alpha i)⁻¹) := by
  let μ := lam.detShiftShape
  have hμ : μ.colLen 0 ≤ n := TauCeti.DominantWeight.colLen_zero_detShiftShape_le lam
  have hdecomp : (TauCeti.weightOfShape n μ).shift lam.detShift = lam :=
    TauCeti.DominantWeight.shift_weightOfShape_detShiftShape lam
  conv_lhs => rw [← hdecomp, dualDominantWeight_shift, dualLaurentSchurEval_shift]
  conv_rhs => rw [← hdecomp, dualLaurentSchurEval_shift]
  have hprod_inv : (((∏ i : Fin n, (alpha i)⁻¹) ^ lam.detShift : Rˣ) : R) =
      (((∏ i : Fin n, alpha i) ^ (-lam.detShift) : Rˣ) : R) := by
    rw [prod_inv_distrib, inv_zpow', zpow_neg]
  rw [hprod_inv]
  congr 1
  set C := μ.card + μ.rowLen 0
  have hanti : Antitone (fun i : Fin n => C - μ.rowLen (Fin.rev i)) :=
    fun _ _ hij => Nat.sub_le_sub_left (μ.rowLen_anti _ _ (Fin.rev_le_rev.mpr hij)) C
  set ν := YoungDiagram.ofRowLensFin (fun i : Fin n => C - μ.rowLen (Fin.rev i)) hanti
  have hν_col : ν.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti
  have hrow_dual : ∀ i : Fin n,
      (ν.rowLen i : ℤ) + -(C : ℤ) = (dualDominantWeight (TauCeti.weightOfShape n μ)).1 i := by
    intro i
    have hle : μ.rowLen (Fin.rev i) ≤ C :=
      (μ.rowLen_anti 0 _ (Nat.zero_le _)).trans (Nat.le_add_left _ _)
    rw [YoungDiagram.rowLen_ofRowLensFin, dualDominantWeight_apply, TauCeti.weightOfShape_apply]
    omega
  rw [dualLaurentSchurEval_eq_of_rowLen_add _ alpha hν_col hrow_dual,
    dualLaurentSchurEval_of_isPolynomial (TauCeti.isPolynomial_weightOfShape n μ),
    TauCeti.shape_weightOfShape hμ]
  have hpoly_R := congrArg (MvPolynomial.map (Int.castRingHom R))
    (diagramSchurPoly_complement_eq_flip μ hμ)
  rw [TauCeti.map_diagramSchurPoly] at hpoly_R
  have heval_ν := congrArg (eval (fun i : Fin n => (alpha i : R))) hpoly_R
  have hval_prod : ((∏ i : Fin n, alpha i : Rˣ) : R) = ∏ i : Fin n, (alpha i : R) :=
    map_prod (Units.coeHom R) alpha univ
  have heval_rhs : eval (fun i : Fin n => (alpha i : R))
      (MvPolynomial.map (Int.castRingHom R) (∑ T : TauCeti.BoundedSSYT n μ,
        monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin n => C - TauCeti.BoundedSSYT.weight T i)
          (1 : ℤ))) =
      (((∏ i : Fin n, alpha i) ^ (C : ℤ) : Rˣ) : R) *
        eval (fun i : Fin n => (((alpha i)⁻¹ : Rˣ) : R)) (TauCeti.diagramSchurPoly n R μ) := by
    rw [TauCeti.eval_diagramSchurPoly, map_sum, map_sum, Finset.mul_sum, zpow_natCast,
      Units.val_pow_eq_pow_val, hval_prod, ← prod_pow]
    refine sum_congr rfl fun T _ => ?_
    rw [map_monomial, map_one, eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hw : TauCeti.BoundedSSYT.weight T i ≤ C := by
      have hsum : ∑ j : Fin n, TauCeti.BoundedSSYT.weight T j = μ.card :=
        TauCeti.BoundedSSYT.sum_weight T
      have h1 : TauCeti.BoundedSSYT.weight T i ≤ μ.card := by
        rw [← hsum]
        exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact h1.trans (Nat.le_add_right _ _)
    change (alpha i : R) ^ (C - TauCeti.BoundedSSYT.weight T i) =
      (alpha i : R) ^ C * (((alpha i)⁻¹ : Rˣ) : R) ^ TauCeti.BoundedSSYT.weight T i
    have hsplit : C = (C - TauCeti.BoundedSSYT.weight T i) + TauCeti.BoundedSSYT.weight T i := by
      omega
    conv_rhs =>
      rw [hsplit, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [heval_ν, heval_rhs, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_mul]

/-! ### 5. Unitary Complex Satake Symmetry and Concrete Witnesses -/

/-- **Unitary Satake conjugation symmetry**: for complex Satake parameters `alpha : Fin n → ℂˣ`
lying on the unit circle `‖(alpha i : ℂ)‖ = 1`, contragredient Laurent Schur evaluation equals the
complex conjugate `star (dualLaurentSchurEval lam alpha)`. -/
theorem dualLaurentSchurEval_dualDominantWeight_of_norm_eq_one {n : ℕ}
    (lam : TauCeti.DominantWeight n) (alpha : Fin n → ℂˣ)
    (hunit : ∀ i : Fin n, ‖(alpha i : ℂ)‖ = 1) :
    dualLaurentSchurEval (dualDominantWeight lam) alpha =
      star (dualLaurentSchurEval lam alpha) := by
  have hstar_eq : star (dualLaurentSchurEval lam alpha) =
      dualLaurentSchurEval lam (fun i => Units.map (starRingEnd ℂ).toMonoidHom (alpha i)) :=
    map_dualLaurentSchurEval (starRingEnd ℂ) lam alpha
  rw [dualLaurentSchurEval_dualDominantWeight, hstar_eq]
  congr 1
  funext i
  apply Units.ext
  have hmul : (alpha i : ℂ) * (Units.map (starRingEnd ℂ).toMonoidHom (alpha i) : ℂ) = 1 := by
    change (alpha i : ℂ) * (starRingEnd ℂ) (alpha i : ℂ) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit i, one_pow, Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_right (Units.ext hmul) |> congrArg Units.val

/-- **Rankin–Selberg diagonal positivity**: for unitary complex Satake parameters `‖α_i‖ = 1`,
`χ_λ(α) · χ_{-w₀ λ}(α) = Complex.normSq (χ_λ(α))` with nonnegative real part. -/
theorem mul_dualLaurentSchurEval_dualDominantWeight_eq_normSq {n : ℕ}
    (lam : TauCeti.DominantWeight n) (alpha : Fin n → ℂˣ)
    (hunit : ∀ i : Fin n, ‖(alpha i : ℂ)‖ = 1) :
    dualLaurentSchurEval lam alpha * dualLaurentSchurEval (dualDominantWeight lam) alpha =
      (Complex.normSq (dualLaurentSchurEval lam alpha) : ℂ) ∧
    0 ≤ (dualLaurentSchurEval lam alpha *
      dualLaurentSchurEval (dualDominantWeight lam) alpha).re := by
  rw [dualLaurentSchurEval_dualDominantWeight_of_norm_eq_one lam alpha hunit]
  have hmul : dualLaurentSchurEval lam alpha * star (dualLaurentSchurEval lam alpha) =
      (Complex.normSq (dualLaurentSchurEval lam alpha) : ℂ) :=
    Complex.mul_conj (dualLaurentSchurEval lam alpha)
  refine ⟨hmul, ?_⟩
  rw [hmul, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Multiplication law for upper-triangular `3 × 3` Heisenberg matrices
`I + a E_{0,1} + b E_{1,2} + c E_{0,2}`. -/
private theorem heisenberg_mat_mul {R : Type*} [CommRing R] (a b c a' b' c' : R) :
    (1 + Matrix.single 0 1 a + Matrix.single 1 2 b + Matrix.single 0 2 c :
        Matrix (Fin 3) (Fin 3) R) *
      (1 + Matrix.single 0 1 a' + Matrix.single 1 2 b' + Matrix.single 0 2 c') =
      1 + Matrix.single 0 1 (a + a') + Matrix.single 1 2 (b + b') +
        Matrix.single 0 2 (c + c' + a * b') := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · fin_cases j
    · simp
    · simp
      ring
    · simp
      ring
  · fin_cases j
    · simp
    · simp
    · simp
      ring
  · fin_cases j
    · simp
    · simp
    · simp

/-- Upper-triangular `3 × 3` Heisenberg unipotent unit `I + a E_{0,1} + b E_{1,2} + c E_{0,2}`
over any commutative ring `R`, with inverse `I - a E_{0,1} - b E_{1,2} + (ab - c) E_{0,2}`. -/
def heisenbergUnit {R : Type*} [CommRing R] (a b c : R) :
    (Matrix (Fin 3) (Fin 3) R)ˣ where
  val := 1 + Matrix.single 0 1 a + Matrix.single 1 2 b + Matrix.single 0 2 c
  inv := 1 + Matrix.single 0 1 (-a) + Matrix.single 1 2 (-b) + Matrix.single 0 2 (a * b - c)
  val_inv := by
    have hc : c + (a * b - c) + a * (-b) = 0 := by ring
    rw [heisenberg_mat_mul, add_neg_cancel, add_neg_cancel, hc, Matrix.single_zero,
      Matrix.single_zero, Matrix.single_zero, add_zero, add_zero, add_zero]
  inv_val := by
    have hc : (a * b - c) + c + (-a) * b = 0 := by ring
    rw [heisenberg_mat_mul, neg_add_cancel, neg_add_cancel, hc, Matrix.single_zero,
      Matrix.single_zero, Matrix.single_zero, add_zero, add_zero, add_zero]

/-- Concrete `p`-adic witness in `GL_2(ℚ_p)`: for every prime `p`, the unipotent root element
`I + p E_{0,1} ∈ GL_2(ℚ_p)` is upper-unipotent with nonzero superdiagonal sum `p`, and
`cartanWeylInvolution` maps it to `I - p E_{0,1}` with strictly distinct negated superdiagonal sum
`-p ≠ p`. -/
theorem padicGL2UnipotentWitness (p : ℕ) [hp : Fact p.Prime] :
    let u := simpleRootUnit 1 ℚ_[p] 0 (p : ℚ_[p])
    IsUpperUnipotent (cartanWeylInvolution 2 ℚ_[p] u : Matrix (Fin 2) (Fin 2) ℚ_[p]) ∧
      cartanWeylInvolution 2 ℚ_[p] u = simpleRootUnit 1 ℚ_[p] 0 (-(p : ℚ_[p])) ∧
      superdiagSum (cartanWeylInvolution 2 ℚ_[p] u : Matrix (Fin 2) (Fin 2) ℚ_[p]) = -(p : ℚ_[p]) ∧
      superdiagSum (cartanWeylInvolution 2 ℚ_[p] u : Matrix (Fin 2) (Fin 2) ℚ_[p]) ≠
        superdiagSum (u : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  intro u
  have hu : IsUpperUnipotent (u : Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    isUpperUnipotent_simpleRootUnit 1 ℚ_[p] 0 (p : ℚ_[p])
  have hrev0 : (Fin.rev (0 : Fin 1)) = 0 := Subsingleton.elim _ _
  have himg : cartanWeylInvolution 2 ℚ_[p] u = simpleRootUnit 1 ℚ_[p] 0 (-(p : ℚ_[p])) := by
    rw [cartanWeylInvolution_simpleRootUnit, hrev0]
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have htwo_ne : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  refine ⟨hu.cartanWeylInvolution, himg, ?_, ?_⟩
  · rw [himg, superdiagSum_simpleRootUnit]
  · rw [himg, superdiagSum_simpleRootUnit, superdiagSum_simpleRootUnit]
    intro heq
    have h2p : (2 : ℚ_[p]) * (p : ℚ_[p]) = 0 := by
      linear_combination -heq
    exact mul_ne_zero htwo_ne hp_ne h2p

/-- Concrete `p`-adic Heisenberg witness in `GL_3(ℚ_p)`: `cartanWeylInvolution 3 ℚ_p` maps
`heisenbergUnit 1 p 0` to `heisenbergUnit (-p) (-1) p`, swapping and negating the simple-root
entries `(1, p) ↦ (-p, -1)` while generating a nonzero commutator corner `(u^ι)_{0, 2} = p ≠ 0`. -/
theorem padicGL3HeisenbergWitness (p : ℕ) [hp : Fact p.Prime] :
    let u := heisenbergUnit (1 : ℚ_[p]) (p : ℚ_[p]) 0
    cartanWeylInvolution 3 ℚ_[p] u = heisenbergUnit (-(p : ℚ_[p])) (-1) (p : ℚ_[p]) ∧
      (cartanWeylInvolution 3 ℚ_[p] u : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 2 = (p : ℚ_[p]) ∧
      (cartanWeylInvolution 3 ℚ_[p] u : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 2 ≠ 0 ∧
      superdiagSum (cartanWeylInvolution 3 ℚ_[p] u : Matrix (Fin 3) (Fin 3) ℚ_[p]) =
        -(1 + (p : ℚ_[p])) := by
  intro u
  let M_inv : Matrix (Fin 3) (Fin 3) ℚ_[p] :=
    1 + Matrix.single 0 1 (-1 : ℚ_[p]) + Matrix.single 1 2 (-(p : ℚ_[p])) +
      Matrix.single 0 2 ((1 : ℚ_[p]) * (p : ℚ_[p]) - 0)
  let M_out : Matrix (Fin 3) (Fin 3) ℚ_[p] :=
    1 + Matrix.single 0 1 (-(p : ℚ_[p])) + Matrix.single 1 2 (-1 : ℚ_[p]) +
      Matrix.single 0 2 (p : ℚ_[p])
  have himg : cartanWeylInvolution 3 ℚ_[p] u = heisenbergUnit (-(p : ℚ_[p])) (-1) (p : ℚ_[p]) := by
    apply Units.ext
    ext i j
    rw [cartanWeylInvolution_entry]
    change M_inv (Fin.rev j) (Fin.rev i) = M_out i j
    fin_cases i
    · fin_cases j
      · simp [M_inv, M_out, Fin.rev]
      · simp [M_inv, M_out, Fin.rev]
      · simp [M_inv, M_out, Fin.rev]
    · fin_cases j
      · simp [M_inv, M_out, Fin.rev]
      · simp [M_inv, M_out, Fin.rev]
      · simp [M_inv, M_out, Fin.rev]
    · fin_cases j
      · simp [M_inv, M_out, Fin.rev]
      · simp [M_inv, M_out, Fin.rev]
      · simp [M_inv, M_out, Fin.rev]
  have hcorner :
      (heisenbergUnit (-(p : ℚ_[p])) (-1) (p : ℚ_[p]) : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 2 =
        (p : ℚ_[p]) := by
    change M_out 0 2 = (p : ℚ_[p])
    simp [M_out]
  have hsup : superdiagSum
      (heisenbergUnit (-(p : ℚ_[p])) (-1) (p : ℚ_[p]) : Matrix (Fin 3) (Fin 3) ℚ_[p]) =
      -(1 + (p : ℚ_[p])) := by
    rw [superdiagSum_succ, Fin.sum_univ_two]
    change M_out 0 1 + M_out 1 2 = -(1 + (p : ℚ_[p]))
    simp [M_out]
  refine ⟨himg, ?_, ?_, ?_⟩
  · rw [himg, hcorner]
  · rw [himg, hcorner]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  · rw [himg, hsup]

/-- Non-polynomial self-dual mixed-sign dominant weight `λ = (1, -1)` for `GL_2`, corresponding to
the `3`-dimensional adjoint representation `𝔰𝔩_2`. -/
def adjointWeight2 : TauCeti.DominantWeight 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 1 else -1, fun i j hij => by
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · exact absurd hij (by decide)
      · decide⟩

/-- Explicit closed-form Laurent Schur character for the non-polynomial mixed-sign weight
`adjointWeight2 = (1, -1)`: `χ_{(1, -1)}(α₀, α₁) = α₀ α₁⁻¹ + 1 + α₀⁻¹ α₁`, self-dual under
`dualDominantWeight`. -/
theorem adjointWeight2_eval {R : Type*} [CommRing R] (alpha : Fin 2 → Rˣ) :
    ¬adjointWeight2.IsPolynomial ∧
      dualDominantWeight adjointWeight2 = adjointWeight2 ∧
      dualLaurentSchurEval adjointWeight2 alpha =
        (alpha 0 : R) * (((alpha 1)⁻¹ : Rˣ) : R) + 1 +
          (((alpha 0)⁻¹ : Rˣ) : R) * (alpha 1 : R) := by
  have hnot_poly : ¬adjointWeight2.IsPolynomial := by
    rw [TauCeti.DominantWeight.isPolynomial_def]
    intro h
    have h1 : (0 : ℤ) ≤ adjointWeight2.1 1 := h 1
    change (0 : ℤ) ≤ -1 at h1
    omega
  have hself : dualDominantWeight adjointWeight2 = adjointWeight2 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hschur2 : TauCeti.diagramSchurPoly 2 ℤ adjointWeight2.detShiftShape =
      X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
    have hcol : adjointWeight2.detShiftShape.colLen 0 ≤ 2 :=
      TauCeti.DominantWeight.colLen_zero_detShiftShape_le adjointWeight2
    refine mul_right_cancel₀
      (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 2)) ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 2 adjointWeight2.detShiftShape hcol,
      TauCeti.alternant_def, TauCeti.alternant_def, Matrix.det_fin_two, Matrix.det_fin_two]
    have hb0 : adjointWeight2.detShiftShape.betaNumber 2 0 = 3 := by
      rw [YoungDiagram.betaNumber_def,
        show (0 : ℕ) = ((0 : Fin 2) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    have hb1 : adjointWeight2.detShiftShape.betaNumber 2 1 = 0 := by
      rw [YoungDiagram.betaNumber_def,
        show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hb0, hb1, pow_zero]
    ring
  refine ⟨hnot_poly, hself, ?_⟩
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hschur2
  rw [TauCeti.map_diagramSchurPoly] at hmap
  rw [dualLaurentSchurEval_def, hmap]
  have hdet : adjointWeight2.detShift = -1 := rfl
  rw [hdet, zpow_neg_one, Fin.prod_univ_two, mul_inv_rev, Units.val_mul]
  simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, eval_X]
  calc ((((alpha 1)⁻¹ : Rˣ) : R) * (((alpha 0)⁻¹ : Rˣ) : R)) *
        ((alpha 0 : R) ^ 2 + (alpha 0 : R) * (alpha 1 : R) + (alpha 1 : R) ^ 2)
      = (alpha 0 : R) * ((alpha 0 : R) * (((alpha 0)⁻¹ : Rˣ) : R)) * (((alpha 1)⁻¹ : Rˣ) : R) +
          ((alpha 0 : R) * (((alpha 0)⁻¹ : Rˣ) : R)) *
            ((alpha 1 : R) * (((alpha 1)⁻¹ : Rˣ) : R)) +
          (((alpha 0)⁻¹ : Rˣ) : R) * (alpha 1 : R) *
            ((alpha 1 : R) * (((alpha 1)⁻¹ : Rˣ) : R)) := by
        ring
    _ = (alpha 0 : R) * (((alpha 1)⁻¹ : Rˣ) : R) + 1 +
          (((alpha 0)⁻¹ : Rˣ) : R) * (alpha 1 : R) := by
        rw [Units.mul_inv, Units.mul_inv]
        ring

/-- Non-polynomial asymmetric mixed-sign dominant weight `λ = (2, -1)` for `GL_2`, whose
contragredient dual is `dualDominantWeight λ = (1, -2) ≠ λ`. -/
def mixedAsymWeight2 : TauCeti.DominantWeight 2 :=
  ⟨fun i => if (i : ℕ) = 0 then 2 else -1, fun i j hij => by
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · exact absurd hij (by decide)
      · decide⟩

/-- Concrete rational Satake evaluation on `mixedAsymWeight2 = (2, -1)` at `α = (2, 3) ∈ (ℚˣ)²`:
`λ` is mixed-sign and non-self-dual, `χ_{(2,-1)}(2, 3) = 65 / 6`, while
`χ_{(1,-2)}(2, 3) = χ_{(2,-1)}(1/2, 1/3) = 65 / 36 ≠ 65 / 6`. -/
theorem mixedAsymWeight2_rat_witness :
    let alpha : Fin 2 → ℚˣ :=
      fun i => if (i : ℕ) = 0 then Units.mk0 2 (by norm_num) else Units.mk0 3 (by norm_num)
    ¬mixedAsymWeight2.IsPolynomial ∧
      dualDominantWeight mixedAsymWeight2 ≠ mixedAsymWeight2 ∧
      dualLaurentSchurEval mixedAsymWeight2 alpha = 65 / 6 ∧
      dualLaurentSchurEval (dualDominantWeight mixedAsymWeight2) alpha = 65 / 36 ∧
      dualLaurentSchurEval mixedAsymWeight2 (fun i => (alpha i)⁻¹) = 65 / 36 := by
  intro alpha
  have hnot_poly : ¬mixedAsymWeight2.IsPolynomial := by
    rw [TauCeti.DominantWeight.isPolynomial_def]
    intro h
    have h1 : (0 : ℤ) ≤ mixedAsymWeight2.1 1 := h 1
    change (0 : ℤ) ≤ -1 at h1
    omega
  have hne_dual : dualDominantWeight mixedAsymWeight2 ≠ mixedAsymWeight2 := by
    intro heq
    have h0 := congrArg (fun w : TauCeti.DominantWeight 2 => w.1 0) heq
    change (1 : ℤ) = 2 at h0
    omega
  have hschur3 : TauCeti.diagramSchurPoly 2 ℤ mixedAsymWeight2.detShiftShape =
      X 0 ^ 3 + X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 + X 1 ^ 3 := by
    have hcol : mixedAsymWeight2.detShiftShape.colLen 0 ≤ 2 :=
      TauCeti.DominantWeight.colLen_zero_detShiftShape_le mixedAsymWeight2
    refine mul_right_cancel₀
      (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 2)) ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 2 mixedAsymWeight2.detShiftShape hcol,
      TauCeti.alternant_def, TauCeti.alternant_def, Matrix.det_fin_two, Matrix.det_fin_two]
    have hb0 : mixedAsymWeight2.detShiftShape.betaNumber 2 0 = 4 := by
      rw [YoungDiagram.betaNumber_def,
        show (0 : ℕ) = ((0 : Fin 2) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    have hb1 : mixedAsymWeight2.detShiftShape.betaNumber 2 1 = 0 := by
      rw [YoungDiagram.betaNumber_def,
        show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hb0, hb1, pow_zero]
    ring
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hschur3
  rw [TauCeti.map_diagramSchurPoly] at hmap
  have heval_pos : dualLaurentSchurEval mixedAsymWeight2 alpha = 65 / 6 := by
    rw [dualLaurentSchurEval_def, hmap]
    have hdet : mixedAsymWeight2.detShift = -1 := rfl
    rw [hdet, zpow_neg_one, Fin.prod_univ_two, mul_inv_rev, Units.val_mul]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, eval_X, alpha, Fin.val_zero,
      Fin.val_one]
    norm_num
  have heval_inv : dualLaurentSchurEval mixedAsymWeight2 (fun i => (alpha i)⁻¹) = 65 / 36 := by
    rw [dualLaurentSchurEval_def, hmap]
    have hdet : mixedAsymWeight2.detShift = -1 := rfl
    rw [hdet, zpow_neg_one, Fin.prod_univ_two, mul_inv_rev, inv_inv, inv_inv, Units.val_mul]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, eval_X, alpha, Fin.val_zero,
      Fin.val_one]
    norm_num
  refine ⟨hnot_poly, hne_dual, heval_pos, ?_, heval_inv⟩
  rw [dualLaurentSchurEval_dualDominantWeight, heval_inv]

/-- Non-polynomial mixed-sign dominant weight `λ = (1, 0, -1)` for `GL_3`, indexing the
`8`-dimensional adjoint representation `𝔰𝔩_3`. -/
def adjointWeight3 : TauCeti.DominantWeight 3 :=
  ⟨fun i => 1 - (i : ℤ), fun i j hij => by
    have hle : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    dsimp only
    omega⟩

/-- Explicit closed-form `GL_3` Laurent Schur character for `adjointWeight3 = (1, 0, -1)`:
`χ_{(1, 0, -1)}(α) = (α₀ α₁ α₂)⁻¹ (α₀ + α₁)(α₀ + α₂)(α₁ + α₂)`, equal to `8 = dim 𝔰𝔩_3` at `1`. -/
theorem adjointWeight3_eval {R : Type*} [CommRing R] (alpha : Fin 3 → Rˣ) :
    ¬adjointWeight3.IsPolynomial ∧
      dualDominantWeight adjointWeight3 = adjointWeight3 ∧
      dualLaurentSchurEval adjointWeight3 alpha =
        (((alpha 0 * alpha 1 * alpha 2)⁻¹ : Rˣ) : R) *
          ((alpha 0 : R) + (alpha 1 : R)) *
            ((alpha 0 : R) + (alpha 2 : R)) * ((alpha 1 : R) + (alpha 2 : R)) ∧
      dualLaurentSchurEval adjointWeight3 (fun _ => (1 : Rˣ)) = (8 : R) := by
  have hnot_poly : ¬adjointWeight3.IsPolynomial := by
    rw [TauCeti.DominantWeight.isPolynomial_def]
    intro h
    have h2 : (0 : ℤ) ≤ adjointWeight3.1 2 := h 2
    change (0 : ℤ) ≤ 1 - 2 at h2
    omega
  have hself : dualDominantWeight adjointWeight3 = adjointWeight3 := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hschur210 : TauCeti.diagramSchurPoly 3 ℤ adjointWeight3.detShiftShape =
      (X 0 + X 1) * (X 0 + X 2) * (X 1 + X 2) := by
    have hcol : adjointWeight3.detShiftShape.colLen 0 ≤ 3 :=
      TauCeti.DominantWeight.colLen_zero_detShiftShape_le adjointWeight3
    refine mul_right_cancel₀
      (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 3)) ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 3 adjointWeight3.detShiftShape hcol,
      TauCeti.alternant_def, TauCeti.alternant_def, Matrix.det_fin_three, Matrix.det_fin_three]
    have hb0 : adjointWeight3.detShiftShape.betaNumber 3 0 = 4 := by
      rw [YoungDiagram.betaNumber_def,
        show (0 : ℕ) = ((0 : Fin 3) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    have hb1 : adjointWeight3.detShiftShape.betaNumber 3 1 = 2 := by
      rw [YoungDiagram.betaNumber_def,
        show (1 : ℕ) = ((1 : Fin 3) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    have hb2 : adjointWeight3.detShiftShape.betaNumber 3 2 = 0 := by
      rw [YoungDiagram.betaNumber_def,
        show (2 : ℕ) = ((2 : Fin 3) : ℕ) from rfl,
        TauCeti.DominantWeight.rowLen_detShiftShape]
      rfl
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hb0, hb1, hb2, pow_zero]
    ring
  have hformula : ∀ β : Fin 3 → Rˣ,
      dualLaurentSchurEval adjointWeight3 β =
        (((β 0 * β 1 * β 2)⁻¹ : Rˣ) : R) *
          ((β 0 : R) + (β 1 : R)) * ((β 0 : R) + (β 2 : R)) * ((β 1 : R) + (β 2 : R)) := by
    intro β
    have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hschur210
    rw [TauCeti.map_diagramSchurPoly] at hmap
    rw [dualLaurentSchurEval_def, hmap]
    have hdet : adjointWeight3.detShift = -1 := rfl
    rw [hdet, zpow_neg_one, Fin.prod_univ_three]
    simp only [map_mul, map_add, MvPolynomial.map_X, eval_X, mul_assoc]
  refine ⟨hnot_poly, hself, hformula alpha, ?_⟩
  rw [hformula]
  simp only [mul_one, inv_one, Units.val_one]
  norm_num

/-! ### 6. Sharpness of Longest Weyl Conjugation `w₀` -/

/-- Without `longestWeylUnit` conjugation, naive `transposeInvEquiv` sends the upper-triangular
simple-root matrix `I + x E_{0,1} ∈ GL_{m+2}(R)` to `I - x E_{1,0}`, creating the subdiagonal
entry `-x` at `(1, 0)`. -/
theorem transposeInvEquiv_simpleRootUnit_subdiag (m : ℕ) (R : Type*) [CommRing R] (x : R) :
    (transposeInvEquiv (m + 2) R (simpleRootUnit (m + 1) R 0 x) :
        Matrix (Fin (m + 2)) (Fin (m + 2)) R) 1 0 = -x := by
  rw [val_transposeInvEquiv, simpleRootUnit_inv, val_simpleRootUnit, Matrix.transpose_apply,
    Matrix.add_apply]
  have hne : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  have hcs0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have hsc0 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
  rw [Matrix.one_apply_ne hne, hcs0, hsc0, Matrix.single_apply_same, zero_add]

/-- **Sharpness on the Borel unipotent subgroup**: for every `n = m + 2 ≥ 2` over any nontrivial
commutative ring `R`, naive transpose-inversion `g ↦ (g⁻¹)ᵀ` fails to preserve
`IsUpperUnipotent` on `I + E_{0,1}`. -/
theorem not_isUpperUnipotent_transposeInvEquiv_simpleRootUnit (m : ℕ) (R : Type*)
    [CommRing R] [Nontrivial R] :
    ¬IsUpperUnipotent
      (transposeInvEquiv (m + 2) R (simpleRootUnit (m + 1) R 0 1) :
        Matrix (Fin (m + 2)) (Fin (m + 2)) R) := by
  intro hu
  have hlt : (0 : Fin (m + 2)) < 1 := Fin.zero_lt_one
  have hzero := hu.1 1 0 hlt
  rw [transposeInvEquiv_simpleRootUnit_subdiag] at hzero
  have hone : (1 : R) = 0 := neg_eq_zero.mp hzero
  exact one_ne_zero hone

/-- The strict fundamental dominant weight `λ = (1, 0, …, 0)` in
`TauCeti.DominantWeight (m + 2)`. -/
def fundamentalFirstWeight (m : ℕ) : TauCeti.DominantWeight (m + 2) :=
  ⟨fun i => if (i : ℕ) = 0 then 1 else 0, fun i j hij => by
    dsimp only
    have hle : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    split_ifs
    · omega
    · omega
    · omega
    · omega⟩

/-- **Sharpness on the dominant coweight chamber**: for every `n = m + 2 ≥ 2`,
`fundamentalFirstWeight m` is strictly dominant (`λ_{m+1} < λ_0`), and naive negation `λ ↦ -λ`
without longest Weyl reversal `Fin.rev` yields `(-1, 0, …, 0)`, which is *not* `Antitone`. -/
theorem not_antitone_neg_fundamentalFirstWeight (m : ℕ) :
    (fundamentalFirstWeight m).1 (Fin.last (m + 1)) < (fundamentalFirstWeight m).1 0 ∧
      ¬Antitone (fun i : Fin (m + 2) => -(fundamentalFirstWeight m).1 i) := by
  have h0 : (fundamentalFirstWeight m).1 0 = 1 := rfl
  have h1 : (fundamentalFirstWeight m).1 1 = 0 := rfl
  have hlast : (fundamentalFirstWeight m).1 (Fin.last (m + 1)) = 0 := by
    change (if ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = 0 then (1 : ℤ) else 0) = 0
    simp [Fin.val_last]
  have hlt_strict : (fundamentalFirstWeight m).1 (Fin.last (m + 1)) <
      (fundamentalFirstWeight m).1 0 := by
    rw [hlast, h0]
    decide
  refine ⟨hlt_strict, fun hanti => ?_⟩
  have hle : (0 : Fin (m + 2)) ≤ 1 := Fin.zero_le 1
  have hineq := hanti hle
  dsimp only at hineq
  rw [h0, h1] at hineq
  omega

end Automorphic.ContragredientDual
