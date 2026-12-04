module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Langlands Dual Group of Unramified Unitary Groups and Twisted-Conjugacy Base Change

Concrete linear-algebraic construction of the Kottwitz--Shelstad--Goldberg alternating antidiagonal
pinning matrix $\Phi_n \in \mathrm{SL}_n(C)$, the pinned Langlands outer involution
$\theta_n(g) = \Phi_n (g^\top)^{-1} \Phi_n^{-1}$ on $\mathrm{GL}_n(C)$, the semidirect $L$-group
${}^L U_n(C) = \mathrm{GL}_n(C) \rtimes_{\theta_n} (\mathbb{Z}/2\mathbb{Z})$, $\theta_n$-twisted
conjugacy, and the unramified $L$-group base change map $\mathrm{BC}_n(g) = g\,\theta_n(g)$ arising
from squaring the Frobenius coset $(g, 1) \in {}^L U_n(C)$ (Cartier 1979, §3.9, Goldberg 1994,
§§1--2).

## Main declarations

- `UnramifiedUnitarySatake.LanglandsDualTransfer.pinnedPhi`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.pinnedPhiGL`:
  alternating antidiagonal pinning matrix $\Phi_n \in \mathrm{SL}_n(C)$ over any commutative ring.
- `UnramifiedUnitarySatake.LanglandsDualTransfer.transposeGL`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.outerTheta`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.outerThetaBorel`:
  Kottwitz--Shelstad--Goldberg pinned outer involution preserving the standard Borel subgroup
  $B_n(C)$, fixing positive simple-root transvection coordinates, and inverting-and-reversing the
  diagonal maximal torus.
- `UnramifiedUnitarySatake.LanglandsDualTransfer.UnitaryLGroup`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.inlGL`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.frobSection`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.frobHom`:
  semidirect $L$-group ${}^L U_n(C) = \mathrm{GL}_n(C) \rtimes_{\theta_n} (\mathbb{Z}/2\mathbb{Z})$
  and its split short exact sequence.
- `UnramifiedUnitarySatake.LanglandsDualTransfer.baseChangeGL`,
  `UnramifiedUnitarySatake.LanglandsDualTransfer.IsTwistedConj`:
  Frobenius-coset square $\mathrm{BC}_n(g) = g\,\theta_n(g)$, twisted-to-ordinary conjugacy
  transfer, unit determinant, automatic self-contragredience
  $\mathrm{charpoly}(\mathrm{BC}_n(g)) = \mathrm{charpoly}(\mathrm{BC}_n(g)^{-1})$, non-diagonal
  Borel witness, and integral sharpness witness for non-invariance of raw trace under
  $\theta_2$-twisted conjugation.

## References

* P. Cartier, *Representations of $\mathfrak{p}$-adic groups: a survey*, Proc. Sympos. Pure Math.,
  vol. 33, part 1, Amer. Math. Soc., 1979, pp. 111--155, §3.9.
* D. Goldberg, *Some results on reducibility for unitary groups and local Asai $L$-functions*,
  J. Reine Angew. Math. **448** (1994), 65--95, §§1--2.
-/

@[expose] public section

open Matrix Polynomial

namespace UnramifiedUnitarySatake.LanglandsDualTransfer

/-! ### 1. Alternating antidiagonal pinning matrix $\Phi_n$ -/

/-- The alternating antidiagonal pinning matrix $\Phi_n \in \mathrm{M}_n(C)$ with entries
$(\Phi_n)_{i, j} = (-1)^i$ on the antidiagonal $i = \mathrm{rev}(j)$ and $0$ elsewhere. -/
def pinnedPhi (n : ℕ) (C : Type*) [CommRing C] : Matrix (Fin n) (Fin n) C :=
  Matrix.of (fun i j ↦ if i = Fin.rev j then (-1 : C) ^ (i : ℕ) else 0)

/-- Definitional unfolding of `pinnedPhi`. -/
theorem pinnedPhi_def (n : ℕ) (C : Type*) [CommRing C] :
    pinnedPhi n C = Matrix.of (fun i j ↦ if i = Fin.rev j then (-1 : C) ^ (i : ℕ) else 0) := rfl

/-- Entrywise formula for `pinnedPhi`. -/
@[simp] theorem pinnedPhi_apply (n : ℕ) (C : Type*) [CommRing C] (i j : Fin n) :
    pinnedPhi n C i j = if i = Fin.rev j then (-1 : C) ^ (i : ℕ) else 0 := rfl

/-- Antidiagonal entry of `pinnedPhi` at `(i, i.rev)`. -/
theorem pinnedPhi_apply_rev (n : ℕ) (C : Type*) [CommRing C] (i : Fin n) :
    pinnedPhi n C i (Fin.rev i) = (-1 : C) ^ (i : ℕ) := by simp [Fin.rev_rev]

/-- Off-antidiagonal entries of `pinnedPhi` vanish. -/
theorem pinnedPhi_apply_of_ne {n : ℕ} (C : Type*) [CommRing C] {i j : Fin n}
    (h : i ≠ Fin.rev j) : pinnedPhi n C i j = 0 := by simp [h]

/-- In rank `0`, the unique `0 × 0` matrix `pinnedPhi 0 C` equals `1` (and `0`). -/
@[simp] theorem pinnedPhi_zero (C : Type*) [CommRing C] : pinnedPhi 0 C = 1 := by
  ext i
  exact Fin.elim0 i

private lemma add_val_rev_eq_pred {n : ℕ} (i : Fin n) :
    (i : ℕ) + (Fin.rev i : ℕ) = n - 1 := by
  have hi : (i : ℕ) < n := i.isLt
  rw [Fin.val_rev]
  omega

/-- Squaring `pinnedPhi n C` yields `(-1)^(n - 1) • 1` in all ranks `n ≥ 0` (at `n = 0`,
`0 = 1` in `Matrix (Fin 0) (Fin 0) C`, so `pinnedPhi 0 C * pinnedPhi 0 C = 1`). -/
@[simp] theorem pinnedPhi_mul_self (n : ℕ) (C : Type*) [CommRing C] :
    pinnedPhi n C * pinnedPhi n C = (-1 : C) ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) C) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single (Fin.rev i)]
  · by_cases hik : i = k
    · subst hik
      simp only [pinnedPhi_apply, Fin.rev_rev, ↓reduceIte, Matrix.one_apply_eq, mul_one]
      rw [← pow_add, add_val_rev_eq_pred]
    · have hrev : Fin.rev i ≠ Fin.rev k := Fin.rev_injective.ne hik
      simp [pinnedPhi_apply, Fin.rev_rev, hik, hrev]
  · intro j _ hj
    have hij : i ≠ Fin.rev j := fun heq ↦ hj (by rw [heq, Fin.rev_rev])
    simp [pinnedPhi_apply, hij]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Explicit rank-`0` check: `pinnedPhi 0 C * pinnedPhi 0 C = 1`. -/
theorem pinnedPhi_zero_mul_self (C : Type*) [CommRing C] :
    pinnedPhi 0 C * pinnedPhi 0 C = 1 := by simp

/-- The transpose of `pinnedPhi n C` is `(-1)^(n - 1) • pinnedPhi n C`. -/
theorem transpose_pinnedPhi (n : ℕ) (C : Type*) [CommRing C] :
    (pinnedPhi n C).transpose = (-1 : C) ^ (n - 1) • pinnedPhi n C := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hj : j = Fin.rev i
  · subst hj
    rw [pinnedPhi_apply_rev]
    simp only [pinnedPhi_apply, ↓reduceIte]
    have hsum : (n - 1) + (i : ℕ) = (Fin.rev i : ℕ) + 2 * (i : ℕ) := by
      have hi : (i : ℕ) < n := i.isLt
      rw [Fin.val_rev]
      omega
    rw [← pow_add, hsum, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · have hi : i ≠ Fin.rev j := fun heq ↦ hj (by rw [heq, Fin.rev_rev])
    simp [pinnedPhi_apply, hj, hi]

/-- Right orthogonality `pinnedPhi n C * (pinnedPhi n C)ᵀ = 1`. -/
@[simp] theorem pinnedPhi_mul_transpose (n : ℕ) (C : Type*) [CommRing C] :
    pinnedPhi n C * (pinnedPhi n C).transpose = 1 := by
  rw [transpose_pinnedPhi, Matrix.mul_smul, pinnedPhi_mul_self, smul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]

/-- Left orthogonality `(pinnedPhi n C)ᵀ * pinnedPhi n C = 1`. -/
@[simp] theorem transpose_mul_pinnedPhi (n : ℕ) (C : Type*) [CommRing C] :
    (pinnedPhi n C).transpose * pinnedPhi n C = 1 := by
  rw [transpose_pinnedPhi, Matrix.smul_mul, pinnedPhi_mul_self, smul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]

/-- `pinnedPhi n C` bundled as an explicit invertible matrix in `GL_n(C)` with inverse
`(pinnedPhi n C)ᵀ = (-1)^(n - 1) • pinnedPhi n C`. -/
def pinnedPhiGL (n : ℕ) (C : Type*) [CommRing C] : Matrix.GeneralLinearGroup (Fin n) C where
  val := pinnedPhi n C
  inv := (pinnedPhi n C).transpose
  val_inv := pinnedPhi_mul_transpose n C
  inv_val := transpose_mul_pinnedPhi n C

/-- Underlying matrix of `pinnedPhiGL n C`. -/
@[simp] theorem val_pinnedPhiGL (n : ℕ) (C : Type*) [CommRing C] :
    (pinnedPhiGL n C).val = pinnedPhi n C := rfl

/-- Underlying matrix of `(pinnedPhiGL n C)⁻¹` is `(pinnedPhi n C)ᵀ`. -/
@[simp] theorem val_inv_pinnedPhiGL (n : ℕ) (C : Type*) [CommRing C] :
    ((pinnedPhiGL n C)⁻¹).val = (pinnedPhi n C).transpose := rfl

/-- Explicit signed formula for `(pinnedPhiGL n C)⁻¹` as a scalar multiple of `pinnedPhiGL n C`. -/
theorem inv_pinnedPhiGL_eq_scalar_mul (n : ℕ) (C : Type*) [CommRing C] :
    (pinnedPhiGL n C)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) ((-1 : Cˣ) ^ (n - 1)) * pinnedPhiGL n C := by
  apply Units.ext
  rw [val_inv_pinnedPhiGL, transpose_pinnedPhi, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_scalar, val_pinnedPhiGL]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Squaring `pinnedPhiGL n C` in `GL_n(C)` gives the central sign `(-1)^(n - 1) I_n`. -/
theorem pinnedPhiGL_mul_self (n : ℕ) (C : Type*) [CommRing C] :
    pinnedPhiGL n C * pinnedPhiGL n C =
      Matrix.GeneralLinearGroup.scalar (Fin n) ((-1 : Cˣ) ^ (n - 1)) := by
  apply Units.ext
  rw [Units.val_mul, val_pinnedPhiGL, pinnedPhi_mul_self, Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, hij]

/-- Ring homomorphisms preserve `pinnedPhi` entrywise. -/
@[simp] theorem map_pinnedPhi (n : ℕ) {C C' : Type*} [CommRing C] [CommRing C'] (f : C →+* C') :
    (pinnedPhi n C).map f = pinnedPhi n C' := by
  ext i j
  by_cases h : i = Fin.rev j
  · simp [pinnedPhi_apply, h]
  · simp [pinnedPhi_apply, h]

/-- Ring homomorphisms preserve `pinnedPhiGL`. -/
@[simp] theorem map_pinnedPhiGL (n : ℕ) {C C' : Type*} [CommRing C] [CommRing C'] (f : C →+* C') :
    Matrix.GeneralLinearGroup.map f (pinnedPhiGL n C) = pinnedPhiGL n C' :=
  Units.ext (map_pinnedPhi n f)

/-- Every alternating antidiagonal pinning matrix `pinnedPhi n C` has determinant `1`. -/
@[simp] theorem det_pinnedPhi (n : ℕ) (C : Type*) [CommRing C] : (pinnedPhi n C).det = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last m)]
    · have hsub :
          (pinnedPhi (m + 1) C).submatrix Fin.succ (Fin.last m).succAbove = -pinnedPhi m C := by
        ext i j
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.neg_apply]
        simp only [pinnedPhi_apply, Fin.rev_castSucc, Fin.succ_inj, Fin.val_succ]
        by_cases hij : i = Fin.rev j
        · simp [hij, pow_succ]
        · simp [hij]
      have h0 : pinnedPhi (m + 1) C 0 (Fin.last m) = 1 := by
        rw [← Fin.rev_zero, pinnedPhi_apply_rev, Fin.val_zero, pow_zero]
      rw [h0, mul_one, hsub, Matrix.det_neg, ih]
      simp only [Fin.val_last, Fintype.card_fin, mul_one]
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · intro j _ hj
      have h0 : (0 : Fin (m + 1)) ≠ Fin.rev j :=
        fun heq ↦ hj (by simpa using (congrArg Fin.rev heq).symm)
      simp [pinnedPhi_apply, h0]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- `pinnedPhiGL n C` has unit determinant `1` in `Cˣ`. -/
@[simp] theorem det_pinnedPhiGL (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup.det (pinnedPhiGL n C) = 1 := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply]

/-! ### 2. Kottwitz--Shelstad--Goldberg pinned outer involution $\theta_n$ on $\mathrm{GL}_n(C)$ -/

/-- The transpose of an invertible matrix `g ∈ GL_n(C)` as an element of `GL_n(C)`. -/
def transposeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) : Matrix.GeneralLinearGroup (Fin n) C :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop

/-- Underlying matrix of `transposeGL g` is `g.val.transpose`. -/
@[simp] theorem val_transposeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (transposeGL g).val = g.val.transpose := rfl

/-- `transposeGL` fixes `1`. -/
@[simp] theorem transposeGL_one {n : ℕ} {C : Type*} [CommRing C] :
    transposeGL (1 : Matrix.GeneralLinearGroup (Fin n) C) = 1 := Units.ext (by simp)

/-- `transposeGL` reverses multiplication (`(g * h)ᵀ = hᵀ * gᵀ`). -/
theorem transposeGL_mul {n : ℕ} {C : Type*} [CommRing C]
    (g h : Matrix.GeneralLinearGroup (Fin n) C) :
    transposeGL (g * h) = transposeGL h * transposeGL g :=
  Units.ext (by simp [Matrix.transpose_mul])

/-- `transposeGL` is an involution on `GL_n(C)`. -/
@[simp] theorem transposeGL_transposeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    transposeGL (transposeGL g) = g := Units.ext (by simp)

/-- `transposeGL` commutes with group inversion. -/
theorem transposeGL_inv {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (transposeGL g)⁻¹ = transposeGL g⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← transposeGL_mul, inv_mul_cancel, transposeGL_one]

/-- `(transposeGL g)⁻¹` agrees with `Matrix.GeneralLinearGroup.inverseTranspose g`. -/
theorem inv_transposeGL_eq_inverseTranspose {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (transposeGL g)⁻¹ = Matrix.GeneralLinearGroup.inverseTranspose g := by
  apply Units.ext
  rw [transposeGL_inv, val_transposeGL, Matrix.GeneralLinearGroup.coe_inverseTranspose]

/-- The Kottwitz--Shelstad--Goldberg pinned Langlands outer automorphism
$\theta_n : \mathrm{GL}_n(C) \simeq_* \mathrm{GL}_n(C)$ given by
$\theta_n(g) = \Phi_n (g^\top)^{-1} \Phi_n^{-1}$. -/
def outerTheta (n : ℕ) {C : Type*} [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C ≃* Matrix.GeneralLinearGroup (Fin n) C :=
  ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n)).trans
    (MulEquiv.inv' (Matrix.GeneralLinearGroup (Fin n) C)).symm).trans
    (MulAut.conj (pinnedPhiGL n C))

/-- Explicit conjugation formula
`outerTheta n g = pinnedPhiGL n C * (transposeGL g)⁻¹ * (pinnedPhiGL n C)⁻¹`. -/
theorem outerTheta_apply (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    outerTheta n g = pinnedPhiGL n C * (transposeGL g)⁻¹ * (pinnedPhiGL n C)⁻¹ := rfl

/-- `outerTheta (r + 1)` agrees with `TauCeti.typeAGraphAutomorphism r C`. -/
theorem outerTheta_succ_eq_typeAGraphAutomorphism (r : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin (r + 1)) C) :
    outerTheta (r + 1) g = TauCeti.typeAGraphAutomorphism r C g := by
  have hphi : pinnedPhiGL (r + 1) C = TauCeti.typeAGraphConjugator r C := by
    apply Units.ext
    ext i j
    have hrev : (i = Fin.rev j) ↔ (j = Fin.rev i) := by rw [← Fin.rev_eq_iff, eq_comm]
    simp [pinnedPhi_apply, TauCeti.typeAGraphConjugator_apply, hrev]
  rw [outerTheta_apply, TauCeti.typeAGraphAutomorphism_apply, hphi,
    inv_transposeGL_eq_inverseTranspose]

/-- Entrywise formula for `outerTheta n g` in terms of `(g⁻¹).val` at reversed indices. -/
theorem outerTheta_apply_entry (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) (i j : Fin n) :
    (outerTheta n g).val i j =
      (-1 : C) ^ (i : ℕ) * (g⁻¹).val (Fin.rev j) (Fin.rev i) * (-1 : C) ^ (j : ℕ) := by
  have hmat : (outerTheta n g).val =
      pinnedPhi n C * (g⁻¹).val.transpose * (pinnedPhi n C).transpose := by
    rw [outerTheta_apply, transposeGL_inv, Units.val_mul, Units.val_mul, val_pinnedPhiGL,
      val_transposeGL, val_inv_pinnedPhiGL]
  rw [hmat, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · simp [pinnedPhi_apply, Fin.rev_rev, mul_assoc]
    · intro l _ hl
      have hil : i ≠ Fin.rev l := fun heq ↦ hl (by rw [heq, Fin.rev_rev])
      simp [pinnedPhi_apply, hil]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · intro k _ hk
    have hjk : j ≠ Fin.rev k := fun heq ↦ hk (by rw [heq, Fin.rev_rev])
    simp [Matrix.transpose_apply, pinnedPhi_apply, hjk]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- `outerTheta n` fixes the pinning matrix `pinnedPhiGL n C`. -/
@[simp] theorem outerTheta_pinnedPhiGL (n : ℕ) (C : Type*) [CommRing C] :
    outerTheta n (pinnedPhiGL n C) = pinnedPhiGL n C := by
  have hinvT : (transposeGL (pinnedPhiGL n C))⁻¹ = pinnedPhiGL n C := by
    rw [transposeGL_inv]
    apply Units.ext
    rw [val_transposeGL, val_inv_pinnedPhiGL, Matrix.transpose_transpose, val_pinnedPhiGL]
  rw [outerTheta_apply, hinvT, mul_inv_cancel_right]

/-- `outerTheta n` is a strict involution on `GL_n(C)` (`θ_n(θ_n(g)) = g`) in every rank `n`. -/
@[simp] theorem outerTheta_outerTheta (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    outerTheta n (outerTheta n g) = g := by
  have hinvT_phi :
      Matrix.GeneralLinearGroup.inverseTranspose (pinnedPhiGL n C) = pinnedPhiGL n C := by
    rw [← inv_transposeGL_eq_inverseTranspose, transposeGL_inv]
    apply Units.ext
    rw [val_transposeGL, val_inv_pinnedPhiGL, Matrix.transpose_transpose, val_pinnedPhiGL]
  have htheta_it : ∀ x : Matrix.GeneralLinearGroup (Fin n) C,
      outerTheta n x =
        pinnedPhiGL n C * Matrix.GeneralLinearGroup.inverseTranspose x * (pinnedPhiGL n C)⁻¹ :=
    fun x ↦ by rw [outerTheta_apply, inv_transposeGL_eq_inverseTranspose]
  calc
    outerTheta n (outerTheta n g)
        = pinnedPhiGL n C *
            Matrix.GeneralLinearGroup.inverseTranspose
              (pinnedPhiGL n C * Matrix.GeneralLinearGroup.inverseTranspose g *
                (pinnedPhiGL n C)⁻¹) *
            (pinnedPhiGL n C)⁻¹ := by rw [htheta_it, htheta_it]
    _ = (pinnedPhiGL n C * pinnedPhiGL n C) * g *
          (pinnedPhiGL n C * pinnedPhiGL n C)⁻¹ := by
        rw [map_mul, map_mul, map_inv, hinvT_phi,
          Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
        group
    _ = Matrix.GeneralLinearGroup.scalar (Fin n) ((-1 : Cˣ) ^ (n - 1)) * g *
          (Matrix.GeneralLinearGroup.scalar (Fin n) ((-1 : Cˣ) ^ (n - 1)))⁻¹ := by
        rw [pinnedPhiGL_mul_self]
    _ = g := by
        rw [Matrix.GeneralLinearGroup.scalar_commute]
        group

/-- As a multiplicative equivalence, `(outerTheta n).symm` equals `outerTheta n`. -/
@[simp] theorem outerTheta_symm (n : ℕ) {C : Type*} [CommRing C] :
    (outerTheta n (C := C)).symm = outerTheta n :=
  MulEquiv.ext fun g ↦ (outerTheta n).symm_apply_eq.mpr (outerTheta_outerTheta n g).symm

/-- Action of `outerTheta n` on the diagonal maximal torus: the alternating `(-1)^i` signs cancel
identically on the diagonal, sending `diag(d_0, …, d_{n-1})` to `diag(d_{n-1}⁻¹, …, d_0⁻¹)`. -/
@[simp] theorem outerTheta_diagGL (n : ℕ) {C : Type*} [CommRing C] (d : Fin n → Cˣ) :
    outerTheta n (TauCeti.diagGL d) = TauCeti.diagGL (fun i ↦ (d (Fin.rev i))⁻¹) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [outerTheta_apply_entry, ← map_inv]
  change (-1 : C) ^ (i : ℕ) * TauCeti.diagGL d⁻¹ (Fin.rev j) (Fin.rev i) * (-1 : C) ^ (j : ℕ) =
    TauCeti.diagGL (fun k ↦ (d (Fin.rev k))⁻¹) i j
  rw [TauCeti.diagGL_apply, TauCeti.diagGL_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Pi.inv_apply]
    calc
      (-1 : C) ^ (i : ℕ) * (((d (Fin.rev i))⁻¹ : Cˣ) : C) * (-1 : C) ^ (i : ℕ)
          = ((-1 : C) ^ (i : ℕ) * (-1 : C) ^ (i : ℕ)) * (((d (Fin.rev i))⁻¹ : Cˣ) : C) := by ring
      _ = (((d (Fin.rev i))⁻¹ : Cˣ) : C) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · have hrev : Fin.rev j ≠ Fin.rev i := Fin.rev_injective.ne (Ne.symm hij)
    simp [hij, hrev]

/-- `outerTheta n` inverts central scalar matrices `u • I_n ↦ u⁻¹ • I_n`. -/
@[simp] theorem outerTheta_scalar (n : ℕ) {C : Type*} [CommRing C] (u : Cˣ) :
    outerTheta n (Matrix.GeneralLinearGroup.scalar (Fin n) u) =
      Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ := by
  rw [← TauCeti.diagGL_const, outerTheta_diagGL, TauCeti.diagGL_const]

/-- Conjugating a diagonal matrix `diagGL d` by `pinnedPhiGL n C` reverses its diagonal entries. -/
theorem conj_pinnedPhiGL_diagGL (n : ℕ) {C : Type*} [CommRing C] (d : Fin n → Cˣ) :
    pinnedPhiGL n C * TauCeti.diagGL d * (pinnedPhiGL n C)⁻¹ =
      TauCeti.diagGL (fun i ↦ d (Fin.rev i)) := by
  have hd : (transposeGL (TauCeti.diagGL d⁻¹))⁻¹ = TauCeti.diagGL d := by
    rw [inv_transposeGL_eq_inverseTranspose, TauCeti.inverseTranspose_diagGL]
    simp
  rw [← hd, ← outerTheta_apply, outerTheta_diagGL]
  simp

/-- `outerTheta n` preserves upper-triangularity of the underlying matrix (`B_n` maps to `B_n`). -/
@[simp] theorem isUpperTriangular_outerTheta_iff (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (outerTheta n g).val.IsUpperTriangular ↔ g.val.IsUpperTriangular := by
  have hpres : ∀ h : Matrix.GeneralLinearGroup (Fin n) C,
      h.val.IsUpperTriangular → (outerTheta n h).val.IsUpperTriangular := by
    intro h hh i j hji
    have hinv : (h⁻¹).val.IsUpperTriangular := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hh
    have hz : (h⁻¹).val (Fin.rev j) (Fin.rev i) = 0 := hinv (Fin.rev_lt_rev.mpr hji)
    rw [outerTheta_apply_entry, hz, mul_zero, zero_mul]
  refine ⟨fun h ↦ ?_, hpres g⟩
  simpa only [outerTheta_outerTheta] using hpres (outerTheta n g) h

/-- `outerTheta n` preserves the upper-triangular Borel subgroup `TauCeti.upperTriangularGroup`. -/
theorem outerTheta_mem_upperTriangularGroup_iff (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    outerTheta n g ∈ TauCeti.upperTriangularGroup (Fin n) C ↔
      g ∈ TauCeti.upperTriangularGroup (Fin n) C := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, TauCeti.UpperTriangularGroup.mem_iff]
  exact isUpperTriangular_outerTheta_iff n g

/-- Restriction of `outerTheta n` to an involutive automorphism of the standard Borel subgroup
`B_n(C) = TauCeti.upperTriangularGroup (Fin n) C`. -/
def outerThetaBorel (n : ℕ) (C : Type*) [CommRing C] :
    TauCeti.upperTriangularGroup (Fin n) C ≃* TauCeti.upperTriangularGroup (Fin n) C where
  toFun b := ⟨outerTheta n b.1, (outerTheta_mem_upperTriangularGroup_iff n b.1).mpr b.2⟩
  invFun b := ⟨outerTheta n b.1, (outerTheta_mem_upperTriangularGroup_iff n b.1).mpr b.2⟩
  left_inv b := Subtype.ext (outerTheta_outerTheta n b.1)
  right_inv b := Subtype.ext (outerTheta_outerTheta n b.1)
  map_mul' b₁ b₂ := Subtype.ext (map_mul (outerTheta n) b₁.1 b₂.1)

/-- On the Borel subgroup `B_n(C)`, `outerThetaBorel` acts on the Levi torus quotient
`B_n(C) → (Fin n → Cˣ)` by `d ↦ (i ↦ (d (Fin.rev i))⁻¹)`. -/
@[simp] theorem diag_outerThetaBorel (n : ℕ) {C : Type*} [CommRing C]
    (b : TauCeti.upperTriangularGroup (Fin n) C) (i : Fin n) :
    TauCeti.UpperTriangularGroup.diag (outerThetaBorel n C b) i =
      (TauCeti.UpperTriangularGroup.diag b (Fin.rev i))⁻¹ := by
  apply Units.ext
  rw [TauCeti.UpperTriangularGroup.diag_apply_val]
  have hdiag_inv : ((b.1)⁻¹).val (Fin.rev i) (Fin.rev i) =
      (((TauCeti.UpperTriangularGroup.diag b (Fin.rev i))⁻¹ : Cˣ) : C) := by
    have hb : (b.1)⁻¹ = (b⁻¹ : TauCeti.upperTriangularGroup (Fin n) C).1 := rfl
    rw [hb, ← TauCeti.UpperTriangularGroup.diag_apply_val b⁻¹ (Fin.rev i), map_inv, Pi.inv_apply]
  change (outerTheta n b.1).val i i = _
  rw [outerTheta_apply_entry, hdiag_inv]
  calc
    (-1 : C) ^ (i : ℕ) * (((TauCeti.UpperTriangularGroup.diag b (Fin.rev i))⁻¹ : Cˣ) : C) *
        (-1 : C) ^ (i : ℕ)
        = ((-1 : C) ^ (i : ℕ) * (-1 : C) ^ (i : ℕ)) *
            (((TauCeti.UpperTriangularGroup.diag b (Fin.rev i))⁻¹ : Cˣ) : C) := by ring
    _ = (((TauCeti.UpperTriangularGroup.diag b (Fin.rev i))⁻¹ : Cˣ) : C) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Pinning preservation on positive simple-root transvections: `outerTheta (r + 1)` carries the
simple-root subgroup at `(i.castSucc, i.succ)` to the reversed simple-root subgroup without negating
its additive coordinate `c`. -/
theorem outerTheta_simple_transvectionUnit (r : ℕ) {C : Type*} [CommRing C] (i : Fin r) (c : C) :
    outerTheta (r + 1) (TauCeti.transvectionUnit (Fin.castSucc_lt_succ (i := i)).ne c) =
      TauCeti.transvectionUnit (Fin.castSucc_lt_succ (i := Fin.rev i)).ne c := by
  rw [outerTheta_succ_eq_typeAGraphAutomorphism]
  exact TauCeti.typeAGraphAutomorphism_transvectionUnit r i c

/-- `outerTheta n` inverts determinants: `det (θ_n(g)) = (det g)⁻¹`. -/
@[simp] theorem det_outerTheta (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup.det (outerTheta n g) = (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  rw [outerTheta_apply, map_mul, map_mul, map_inv, map_inv, det_pinnedPhiGL, inv_one, one_mul,
    mul_one]
  exact Units.ext (by simp [transposeGL])

/-- Characteristic polynomial of `outerTheta n g` equals the characteristic polynomial of `g⁻¹`. -/
theorem charpoly_outerTheta (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (outerTheta n g).val.charpoly = (g⁻¹).val.charpoly := by
  have hval : (outerTheta n g).val =
      (pinnedPhiGL n C).val * (g⁻¹).val.transpose * (pinnedPhiGL n C).val⁻¹ := by
    rw [outerTheta_apply, transposeGL_inv, Units.val_mul, Units.val_mul, val_transposeGL,
      Matrix.GeneralLinearGroup.coe_inv (pinnedPhiGL n C)]
  rw [hval, Matrix.charpoly_units_conj, Matrix.charpoly_transpose]

/-- Trace of `outerTheta n g` equals the trace of `g⁻¹`. -/
theorem trace_outerTheta (n : ℕ) {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.trace (outerTheta n g).val = Matrix.trace (g⁻¹).val := by
  have hval : (outerTheta n g).val =
      (pinnedPhiGL n C).val * (g⁻¹).val.transpose * ((pinnedPhiGL n C)⁻¹).val := by
    rw [outerTheta_apply, transposeGL_inv, Units.val_mul, Units.val_mul, val_transposeGL]
  rw [hval, Matrix.trace_mul_cycle, Units.inv_mul, one_mul, Matrix.trace_transpose]

/-- Ring homomorphisms commute with `outerTheta n`. -/
@[simp] theorem map_outerTheta (n : ℕ) {C C' : Type*} [CommRing C] [CommRing C'] (f : C →+* C')
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup.map f (outerTheta n g) =
      outerTheta n (Matrix.GeneralLinearGroup.map f g) := by
  rw [outerTheta_apply, outerTheta_apply, inv_transposeGL_eq_inverseTranspose,
    inv_transposeGL_eq_inverseTranspose, map_mul, map_mul, map_inv, map_pinnedPhiGL]
  congr 2
  exact Matrix.GeneralLinearGroup.map_inverseTranspose f g

/-! ### 3. Concrete semidirect $L$-group ${}^L U_n(C)$ and unramified base change -/

/-- The unramified Langlands $L$-group ${}^L U_n(C) = \mathrm{GL}_n(C) \rtimes_{\theta_n}
(\mathbb{Z}/2\mathbb{Z})$ of a quasi-split unitary group $U(n)$ associated to an unramified
quadratic extension, realized with explicit Galois component `frob : ZMod 2`. -/
@[ext]
structure UnitaryLGroup (n : ℕ) (C : Type*) [CommRing C] where
  /-- Connected dual-group component in `GL_n(C)`. -/
  mat : Matrix.GeneralLinearGroup (Fin n) C
  /-- Galois / Frobenius coset component in `ℤ/2ℤ`. -/
  frob : ZMod 2

private lemma zmod2_eq_zero_or_one (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  fin_cases ε
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_neg_eq_self (ε : ZMod 2) : -ε = ε := by
  rcases zmod2_eq_zero_or_one ε with rfl | rfl
  · rfl
  · decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

instance instOneUnitaryLGroup (n : ℕ) (C : Type*) [CommRing C] : One (UnitaryLGroup n C) where
  one := ⟨1, 0⟩

instance instMulUnitaryLGroup (n : ℕ) (C : Type*) [CommRing C] : Mul (UnitaryLGroup n C) where
  mul x y := ⟨x.mat * (if x.frob = 0 then y.mat else outerTheta n y.mat), x.frob + y.frob⟩

instance instInvUnitaryLGroup (n : ℕ) (C : Type*) [CommRing C] : Inv (UnitaryLGroup n C) where
  inv x := ⟨if x.frob = 0 then x.mat⁻¹ else outerTheta n x.mat⁻¹, -x.frob⟩

/-- Identity matrix component in `UnitaryLGroup n C`. -/
@[simp] theorem UnitaryLGroup.one_mat (n : ℕ) (C : Type*) [CommRing C] :
    (1 : UnitaryLGroup n C).mat = 1 := rfl

/-- Identity Frobenius component in `UnitaryLGroup n C`. -/
@[simp] theorem UnitaryLGroup.one_frob (n : ℕ) (C : Type*) [CommRing C] :
    (1 : UnitaryLGroup n C).frob = 0 := rfl

/-- Semidirect product matrix law `(g₁, ε₁) * (g₂, ε₂) = (g₁ * (if ε₁ = 0 then g₂ else θ_n g₂),
ε₁ + ε₂)`. -/
@[simp] theorem UnitaryLGroup.mul_mat {n : ℕ} {C : Type*} [CommRing C] (x y : UnitaryLGroup n C) :
    (x * y).mat = x.mat * (if x.frob = 0 then y.mat else outerTheta n y.mat) := rfl

/-- Semidirect product Frobenius law `(x * y).frob = x.frob + y.frob`. -/
@[simp] theorem UnitaryLGroup.mul_frob {n : ℕ} {C : Type*} [CommRing C] (x y : UnitaryLGroup n C) :
    (x * y).frob = x.frob + y.frob := rfl

/-- Explicit inverse matrix component in `UnitaryLGroup n C`. -/
@[simp] theorem UnitaryLGroup.inv_mat {n : ℕ} {C : Type*} [CommRing C] (x : UnitaryLGroup n C) :
    (x⁻¹).mat = if x.frob = 0 then x.mat⁻¹ else outerTheta n x.mat⁻¹ := rfl

/-- Explicit inverse Frobenius component in `UnitaryLGroup n C`. -/
@[simp] theorem UnitaryLGroup.inv_frob {n : ℕ} {C : Type*} [CommRing C] (x : UnitaryLGroup n C) :
    (x⁻¹).frob = -x.frob := rfl

/-- `UnitaryLGroup n C` is a group under the $\theta_n$-semidirect multiplication. -/
instance instGroupUnitaryLGroup (n : ℕ) (C : Type*) [CommRing C] : Group (UnitaryLGroup n C) where
  mul_assoc x y z := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    ext1
    · simp only [UnitaryLGroup.mul_mat, UnitaryLGroup.mul_frob]
      rcases zmod2_eq_zero_or_one x.frob with hx | hx
      · rcases zmod2_eq_zero_or_one y.frob with hy | hy
        · simp [hx, hy, mul_assoc]
        · simp [hx, hy, h10, mul_assoc]
      · rcases zmod2_eq_zero_or_one y.frob with hy | hy
        · simp [hx, hy, h10, map_mul, mul_assoc]
        · simp [hx, hy, h10, zmod2_one_add_one, map_mul, outerTheta_outerTheta, mul_assoc]
    · exact add_assoc x.frob y.frob z.frob
  one_mul x := by
    ext1
    · simp
    · exact zero_add x.frob
  mul_one x := by
    ext1
    · rcases zmod2_eq_zero_or_one x.frob with hx | hx
      · simp [hx]
      · simp [hx]
    · exact add_zero x.frob
  inv_mul_cancel x := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    ext1
    · simp only [UnitaryLGroup.mul_mat, UnitaryLGroup.inv_mat, UnitaryLGroup.inv_frob,
        UnitaryLGroup.one_mat, zmod2_neg_eq_self]
      rcases zmod2_eq_zero_or_one x.frob with hx | hx
      · simp [hx]
      · simp [hx, h10]
    · exact neg_add_cancel x.frob

/-- Inclusion of the connected dual group `GL_n(C) ↪ {}^L U_n(C)` via `g ↦ (g, 0)`. -/
def inlGL (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C →* UnitaryLGroup n C where
  toFun g := ⟨g, 0⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext1
    · simp
    · simp

/-- `inlGL n C` is injective. -/
theorem inlGL_injective (n : ℕ) (C : Type*) [CommRing C] :
    Function.Injective (inlGL n C) := fun _ _ h ↦ congrArg UnitaryLGroup.mat h

/-- Canonical Galois splitting `Multiplicative (ZMod 2) →* UnitaryLGroup n C` (`ε ↦ (1, ε)`). -/
def frobSection (n : ℕ) (C : Type*) [CommRing C] :
    Multiplicative (ZMod 2) →* UnitaryLGroup n C where
  toFun ε := ⟨1, Multiplicative.toAdd ε⟩
  map_one' := rfl
  map_mul' ε₁ _ := by
    ext1
    · rcases zmod2_eq_zero_or_one (Multiplicative.toAdd ε₁) with h | h
      · simp [h]
      · simp [h]
    · rfl

/-- Galois / Frobenius projection homomorphism `UnitaryLGroup n C →* Multiplicative (ZMod 2)`. -/
def frobHom (n : ℕ) (C : Type*) [CommRing C] :
    UnitaryLGroup n C →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd x.frob
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `frobHom` splits via `frobSection`. -/
@[simp] theorem frobHom_comp_frobSection (n : ℕ) (C : Type*) [CommRing C] :
    (frobHom n C).comp (frobSection n C) = MonoidHom.id (Multiplicative (ZMod 2)) := by
  ext
  rfl

/-- Exactness at `GL_n(C)` in `1 → GL_n(C) → {}^L U_n(C) → ℤ/2ℤ → 1`:
`ker frobHom = range inlGL`. -/
theorem ker_frobHom_eq_range_inlGL (n : ℕ) (C : Type*) [CommRing C] :
    (frobHom n C).ker = (inlGL n C).range := by
  ext x
  simp only [MonoidHom.mem_ker, frobHom, MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one,
    MonoidHom.mem_range, inlGL]
  refine ⟨fun hx ↦ ⟨x.mat, ?_⟩, ?_⟩
  · ext1
    · rfl
    · exact hx.symm
  · rintro ⟨_, rfl⟩
    rfl

/-- Unramified $L$-group base change map $\mathrm{BC}_n : \mathrm{GL}_n(C) \to \mathrm{GL}_n(C)$
defined by $\mathrm{BC}_n(g) = g\,\theta_n(g)$. -/
def baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) : Matrix.GeneralLinearGroup (Fin n) C :=
  g * outerTheta n g

/-- Definitional unfolding of `baseChangeGL`. -/
theorem baseChangeGL_def {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) : baseChangeGL g = g * outerTheta n g := rfl

/-- `baseChangeGL` maps `1` to `1`. -/
@[simp] theorem baseChangeGL_one (n : ℕ) (C : Type*) [CommRing C] :
    baseChangeGL (1 : Matrix.GeneralLinearGroup (Fin n) C) = 1 := by simp [baseChangeGL]

/-- **Frobenius-coset square (Unramified Base Change Map)**: squaring `⟨g, 1⟩ ∈ {}^L U_n(C)`
lands in `frob = 0` with matrix `g * outerTheta n g = baseChangeGL g`. -/
@[simp] theorem frob_one_mul_self {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g, 1⟩ : UnitaryLGroup n C) * ⟨g, 1⟩ = ⟨g * outerTheta n g, 0⟩ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  ext1
  · simp [h10]
  · exact zmod2_one_add_one

/-- Pow-`2` form of the Frobenius-coset base-change square in `UnitaryLGroup n C`. -/
theorem frob_one_sq {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g, 1⟩ : UnitaryLGroup n C) ^ 2 = inlGL n C (baseChangeGL g) := by
  rw [sq, frob_one_mul_self]
  rfl

/-- $\theta_n$-twisted conjugacy on `GL_n(C)`: `g' = h * g * (outerTheta n h)⁻¹` for some `h`. -/
def IsTwistedConj {n : ℕ} {C : Type*} [CommRing C]
    (g g' : Matrix.GeneralLinearGroup (Fin n) C) : Prop :=
  ∃ h : Matrix.GeneralLinearGroup (Fin n) C, g' = h * g * (outerTheta n h)⁻¹

/-- Reflexivity of $\theta_n$-twisted conjugacy (`h = 1`). -/
theorem IsTwistedConj.refl {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) : IsTwistedConj g g := ⟨1, by simp⟩

/-- Symmetry of $\theta_n$-twisted conjugacy (`h ↦ h⁻¹`). -/
theorem IsTwistedConj.symm {n : ℕ} {C : Type*} [CommRing C]
    {g g' : Matrix.GeneralLinearGroup (Fin n) C} (h : IsTwistedConj g g') :
    IsTwistedConj g' g := by
  rcases h with ⟨u, rfl⟩
  refine ⟨u⁻¹, ?_⟩
  rw [map_inv]
  group

/-- Transitivity of $\theta_n$-twisted conjugacy (`(u₁, u₂) ↦ u₂ * u₁`). -/
theorem IsTwistedConj.trans {n : ℕ} {C : Type*} [CommRing C]
    {g₁ g₂ g₃ : Matrix.GeneralLinearGroup (Fin n) C}
    (h₁₂ : IsTwistedConj g₁ g₂) (h₂₃ : IsTwistedConj g₂ g₃) : IsTwistedConj g₁ g₃ := by
  rcases h₁₂ with ⟨u₁, rfl⟩
  rcases h₂₃ with ⟨u₂, rfl⟩
  refine ⟨u₂ * u₁, ?_⟩
  rw [map_mul]
  group

/-- `IsTwistedConj` is an equivalence relation on `GL_n(C)`. -/
theorem equivalence_isTwistedConj (n : ℕ) (C : Type*) [CommRing C] :
    Equivalence (IsTwistedConj (n := n) (C := C)) :=
  ⟨IsTwistedConj.refl, IsTwistedConj.symm, IsTwistedConj.trans⟩

/-- Conjugating `(g, 1)` by `(h, 0) ∈ GL_n(C) ≤ {}^L U_n(C)` produces `(h * g * (θ_n h)⁻¹, 1)`. -/
theorem conj_inlGL_frob_one {n : ℕ} {C : Type*} [CommRing C]
    (g h : Matrix.GeneralLinearGroup (Fin n) C) :
    inlGL n C h * (⟨g, 1⟩ : UnitaryLGroup n C) * (inlGL n C h)⁻¹ =
      ⟨h * g * (outerTheta n h)⁻¹, 1⟩ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [← map_inv]
  ext1
  · simp [inlGL, h10, map_inv, mul_assoc]
  · simp [inlGL]

/-- `(g, 1)` and `(g', 1)` are `GL_n(C)`-conjugate in ${}^L U_n(C)` iff `IsTwistedConj g g'`. -/
theorem exists_conj_inlGL_frob_one_iff_isTwistedConj {n : ℕ} {C : Type*} [CommRing C]
    (g g' : Matrix.GeneralLinearGroup (Fin n) C) :
    (∃ h : Matrix.GeneralLinearGroup (Fin n) C,
      inlGL n C h * (⟨g, 1⟩ : UnitaryLGroup n C) * (inlGL n C h)⁻¹ = ⟨g', 1⟩) ↔
      IsTwistedConj g g' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    rw [conj_inlGL_frob_one] at hh
    exact ⟨h, (congrArg UnitaryLGroup.mat hh).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, conj_inlGL_frob_one g h⟩

/-- **Twisted-conjugacy to ordinary-conjugacy transfer**: if `g' = h * g * (outerTheta n h)⁻¹`,
then `baseChangeGL g' = h * baseChangeGL g * h⁻¹`. -/
theorem baseChangeGL_twistedConj_eq {n : ℕ} {C : Type*} [CommRing C]
    (g h : Matrix.GeneralLinearGroup (Fin n) C) :
    baseChangeGL (h * g * (outerTheta n h)⁻¹) = h * baseChangeGL g * h⁻¹ := by
  rw [baseChangeGL_def, baseChangeGL_def, map_mul, map_mul, map_inv, outerTheta_outerTheta]
  group

/-- $\theta_n$-twisted conjugate elements map under `baseChangeGL` to conjugate elements. -/
theorem IsTwistedConj.isConj_baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    {g g' : Matrix.GeneralLinearGroup (Fin n) C} (h : IsTwistedConj g g') :
    IsConj (baseChangeGL g) (baseChangeGL g') := by
  rcases h with ⟨u, rfl⟩
  exact isConj_iff.mpr ⟨u, (baseChangeGL_twistedConj_eq g u).symm⟩

/-- Characteristic polynomial invariance of `baseChangeGL` under $\theta_n$-twisted conjugacy. -/
theorem IsTwistedConj.charpoly_baseChangeGL_eq {n : ℕ} {C : Type*} [CommRing C]
    {g g' : Matrix.GeneralLinearGroup (Fin n) C} (h : IsTwistedConj g g') :
    (baseChangeGL g').val.charpoly = (baseChangeGL g).val.charpoly := by
  rcases h with ⟨u, rfl⟩
  rw [baseChangeGL_twistedConj_eq, Units.val_mul, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_inv, Matrix.charpoly_units_conj]

/-- Trace invariance of `baseChangeGL` under $\theta_n$-twisted conjugacy. -/
theorem IsTwistedConj.trace_baseChangeGL_eq {n : ℕ} {C : Type*} [CommRing C]
    {g g' : Matrix.GeneralLinearGroup (Fin n) C} (h : IsTwistedConj g g') :
    Matrix.trace (baseChangeGL g').val = Matrix.trace (baseChangeGL g).val := by
  rcases h with ⟨u, rfl⟩
  rw [baseChangeGL_twistedConj_eq, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
    Units.inv_mul, one_mul]

/-- Every base-change element `baseChangeGL g = g * θ_n(g)` has unit determinant `1`. -/
@[simp] theorem det_baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup.det (baseChangeGL g) = 1 := by
  rw [baseChangeGL_def, map_mul, det_outerTheta, mul_inv_cancel]

/-- **Automatic $\theta_n$-conjugacy of Base Change**: `θ_n(BC_n(g)) = g⁻¹ * BC_n(g) * g`. -/
theorem outerTheta_baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    outerTheta n (baseChangeGL g) = g⁻¹ * baseChangeGL g * g := by
  rw [baseChangeGL_def, map_mul, outerTheta_outerTheta]
  group

/-- When `g` commutes with `outerTheta n g`, `baseChangeGL g` is fixed by `outerTheta n`. -/
theorem outerTheta_baseChangeGL_of_commute {n : ℕ} {C : Type*} [CommRing C]
    {g : Matrix.GeneralLinearGroup (Fin n) C} (hc : Commute g (outerTheta n g)) :
    outerTheta n (baseChangeGL g) = baseChangeGL g := by
  rw [baseChangeGL_def, map_mul, outerTheta_outerTheta, hc.symm.eq]

/-- Conjugating `transposeGL (baseChangeGL g)⁻¹` by `pinnedPhiGL n C` gives
`g⁻¹ * baseChangeGL g * g`. -/
theorem conj_pinnedPhiGL_transposeGL_inv_baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    pinnedPhiGL n C * transposeGL (baseChangeGL g)⁻¹ * (pinnedPhiGL n C)⁻¹ =
      g⁻¹ * baseChangeGL g * g := by
  rw [← transposeGL_inv, ← outerTheta_apply, outerTheta_baseChangeGL]

/-- Explicit `GL_n(C)`-conjugacy between `transposeGL (baseChangeGL g)⁻¹` and `baseChangeGL g`
via `g * pinnedPhiGL n C`. -/
theorem conj_mul_pinnedPhiGL_transposeGL_inv_baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (g * pinnedPhiGL n C) * transposeGL (baseChangeGL g)⁻¹ * (g * pinnedPhiGL n C)⁻¹ =
      baseChangeGL g := by
  calc
    (g * pinnedPhiGL n C) * transposeGL (baseChangeGL g)⁻¹ * (g * pinnedPhiGL n C)⁻¹
        = g * (pinnedPhiGL n C * transposeGL (baseChangeGL g)⁻¹ * (pinnedPhiGL n C)⁻¹) * g⁻¹ := by
          group
    _ = g * (g⁻¹ * baseChangeGL g * g) * g⁻¹ := by
          rw [conj_pinnedPhiGL_transposeGL_inv_baseChangeGL]
    _ = baseChangeGL g := by group

/-- `transposeGL (baseChangeGL g)⁻¹` is `GL_n(C)`-conjugate to `baseChangeGL g`. -/
theorem isConj_transposeGL_inv_baseChangeGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    IsConj (transposeGL (baseChangeGL g)⁻¹) (baseChangeGL g) :=
  isConj_iff.mpr ⟨g * pinnedPhiGL n C, conj_mul_pinnedPhiGL_transposeGL_inv_baseChangeGL g⟩

/-- **Automatic self-contragredience (self-reciprocity) of Base Change**: for every
`g ∈ GL_n(C)`, `baseChangeGL g` and `(baseChangeGL g)⁻¹` have identical characteristic
polynomials. -/
theorem charpoly_baseChangeGL_eq_charpoly_inv {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (baseChangeGL g).val.charpoly = ((baseChangeGL g)⁻¹).val.charpoly := by
  calc
    (baseChangeGL g).val.charpoly
        = ((g * pinnedPhiGL n C) * transposeGL (baseChangeGL g)⁻¹ *
            (g * pinnedPhiGL n C)⁻¹).val.charpoly := by
          rw [conj_mul_pinnedPhiGL_transposeGL_inv_baseChangeGL]
    _ = (transposeGL (baseChangeGL g)⁻¹).val.charpoly := by
          rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inv,
            Matrix.charpoly_units_conj]
    _ = ((baseChangeGL g)⁻¹).val.charpoly := by rw [val_transposeGL, Matrix.charpoly_transpose]

/-- Trace of `baseChangeGL g` equals the trace of `(baseChangeGL g)⁻¹`. -/
theorem trace_baseChangeGL_eq_trace_inv {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.trace (baseChangeGL g).val = Matrix.trace ((baseChangeGL g)⁻¹).val := by
  rw [← trace_outerTheta n (baseChangeGL g), outerTheta_baseChangeGL, Units.val_mul, Units.val_mul,
    Matrix.trace_mul_cycle, Units.mul_inv, one_mul]

/-- `baseChangeGL` preserves the upper-triangular Borel subgroup `B_n(C)`. -/
theorem baseChangeGL_mem_upperTriangularGroup {n : ℕ} {C : Type*} [CommRing C]
    {g : Matrix.GeneralLinearGroup (Fin n) C}
    (hg : g ∈ TauCeti.upperTriangularGroup (Fin n) C) :
    baseChangeGL g ∈ TauCeti.upperTriangularGroup (Fin n) C :=
  (TauCeti.upperTriangularGroup (Fin n) C).mul_mem hg
    ((outerTheta_mem_upperTriangularGroup_iff n g).mpr hg)

/-! ### 4. Non-diagonal Borel and integral twisted-conjugacy sharpness witnesses -/

/-- Non-diagonal Borel witness `of ![![2, 3], ![0, 1]] ∈ B_2(ℚ)`: `outerTheta 2` preserves upper
triangularity while sending it to the non-diagonal Borel matrix `of ![![1, 3/2], ![0, 1/2]]`. -/
def nonDiagBorelQ2 : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of ![![2, 3], ![0, 1]]
  inv := Matrix.of ![![1 / 2, -3 / 2], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit verification of non-diagonality and Borel invariance on `nonDiagBorelQ2`. -/
theorem witness_nonDiagBorelQ2 :
    ¬ nonDiagBorelQ2.val.IsDiag ∧
      nonDiagBorelQ2 ∈ TauCeti.upperTriangularGroup (Fin 2) ℚ ∧
      outerTheta 2 nonDiagBorelQ2 ∈ TauCeti.upperTriangularGroup (Fin 2) ℚ ∧
      (outerTheta 2 nonDiagBorelQ2).val = Matrix.of ![![(1 : ℚ), 3 / 2], ![0, 1 / 2]] := by
  have hmem : nonDiagBorelQ2 ∈ TauCeti.upperTriangularGroup (Fin 2) ℚ := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]
    intro i j
    fin_cases i
    · fin_cases j
      · exact fun hij ↦ absurd hij (by decide)
      · exact fun hij ↦ absurd hij (by decide)
    · fin_cases j
      · exact fun _ ↦ rfl
      · exact fun hij ↦ absurd hij (by decide)
  refine ⟨?_, hmem, (outerTheta_mem_upperTriangularGroup_iff 2 nonDiagBorelQ2).mpr hmem, ?_⟩
  · intro hdiag
    have h01 : nonDiagBorelQ2.val 0 1 = 0 := hdiag (by decide)
    change (3 : ℚ) = 0 at h01
    norm_num at h01
  · ext i j
    fin_cases i
    · fin_cases j
      · rw [outerTheta_apply_entry]
        change (-1 : ℚ) ^ 0 * (nonDiagBorelQ2⁻¹).val 1 1 * (-1 : ℚ) ^ 0 = 1
        simp [nonDiagBorelQ2]
      · rw [outerTheta_apply_entry]
        change (-1 : ℚ) ^ 0 * (nonDiagBorelQ2⁻¹).val 0 1 * (-1 : ℚ) ^ 1 = 3 / 2
        simp only [nonDiagBorelQ2]
        norm_num
    · fin_cases j
      · rw [outerTheta_apply_entry]
        change (-1 : ℚ) ^ 1 * (nonDiagBorelQ2⁻¹).val 1 0 * (-1 : ℚ) ^ 0 = 0
        simp [nonDiagBorelQ2]
      · rw [outerTheta_apply_entry]
        change (-1 : ℚ) ^ 1 * (nonDiagBorelQ2⁻¹).val 0 0 * (-1 : ℚ) ^ 1 = 1 / 2
        simp only [nonDiagBorelQ2]
        norm_num

/-- Integral sharpness witness over `ℤ`: `I_2` and `-I_2` are $\theta_2$-twisted conjugate in
`GL_2(ℤ)` via `diag(-1, 1)` yet have distinct traces (`2 ≠ -2`), while `baseChangeGL` sends both
to `I_2`. -/
theorem not_twistedConj_invariant_trace_int :
    ∃ g g' : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      IsTwistedConj g g' ∧
        Matrix.trace g.val ≠ Matrix.trace g'.val ∧
        baseChangeGL g = 1 ∧
        baseChangeGL g' = 1 := by
  let g : Matrix.GeneralLinearGroup (Fin 2) ℤ := 1
  let g' : Matrix.GeneralLinearGroup (Fin 2) ℤ := Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)
  let h : Matrix.GeneralLinearGroup (Fin 2) ℤ := TauCeti.diagGL ![-1, 1]
  have htw : IsTwistedConj g g' := by
    refine ⟨h, ?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i
    · fin_cases j
      · simp [g, g', h, outerTheta_diagGL, ← map_inv, ← map_mul]
      · simp [g, g', h, outerTheta_diagGL, ← map_inv, ← map_mul]
    · fin_cases j
      · simp [g, g', h, outerTheta_diagGL, ← map_inv, ← map_mul]
      · simp [g, g', h, outerTheta_diagGL, ← map_inv, ← map_mul]
  refine ⟨g, g', htw, ?_, baseChangeGL_one 2 ℤ, ?_⟩
  · have htrg : Matrix.trace g.val = 2 := by simp [g, Matrix.trace]
    have htrg' : Matrix.trace g'.val = -2 := by
      simp [g', Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace]
    omega
  · simp [g', baseChangeGL_def, outerTheta_scalar, ← map_mul]

/-- Rational non-diagonal witness in `UnitaryLGroup 2 ℚ` and `IsTwistedConj`: the Frobenius lift
`(nonDiagBorelQ2, 1)` squares to `inlGL 2 ℚ (baseChangeGL nonDiagBorelQ2)`, and `nonDiagBorelQ2`
is $\theta_2$-twisted conjugate (via `nonDiagBorelQ2⁻¹`) to `outerTheta 2 nonDiagBorelQ2 ≠
nonDiagBorelQ2`. -/
theorem witness_unitaryLGroup_and_twistedConj_rat :
    (⟨nonDiagBorelQ2, 1⟩ : UnitaryLGroup 2 ℚ) * ⟨nonDiagBorelQ2, 1⟩ =
        inlGL 2 ℚ (baseChangeGL nonDiagBorelQ2) ∧
      IsTwistedConj nonDiagBorelQ2 (outerTheta 2 nonDiagBorelQ2) ∧
      nonDiagBorelQ2 ≠ outerTheta 2 nonDiagBorelQ2 := by
  refine ⟨by
      rw [← sq]
      exact frob_one_sq nonDiagBorelQ2, ⟨nonDiagBorelQ2⁻¹, ?_⟩, fun heq ↦ ?_⟩
  · rw [inv_mul_cancel, one_mul, map_inv, inv_inv]
  · have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ g.val 0 0) heq
    rw [witness_nonDiagBorelQ2.2.2.2] at h00
    change (2 : ℚ) = 1 at h00
    norm_num at h00

end UnramifiedUnitarySatake.LanglandsDualTransfer

end
