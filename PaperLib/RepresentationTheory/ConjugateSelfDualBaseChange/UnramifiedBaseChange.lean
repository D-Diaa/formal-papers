module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.SatakeOrbit
public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Local Unramified Base Change for Quasi-Split Unitary Groups

This module establishes the local unramified foundations for conjugate self-dual base change
from quasi-split unitary groups $U_{E/F}(n)$ to $\mathrm{Res}_{E/F} \mathrm{GL}_n$:

1. **Twisted involution and conjugate self-duality parity**: the alternating anti-diagonal
   matrix $J_n \in \mathrm{GL}_n(R)$ satisfies $J_n^T = (-1)^{n-1} J_n$, inducing the
   involutive automorphism $\theta_n(g) = J_n (\sigma(g^{-1}))^T J_n^{-1}$ of
   $\mathrm{GL}_n(E)$ whose fixed-point subgroup is the quasi-split unitary group
   $U_{E/F}(n)$, together with the alternating parity sign $\varepsilon_n = (-1)^{n-1}$
   separating conjugate-orthogonal ($n$ odd) from conjugate-symplectic ($n$ even) parameters.
2. **Relative Weyl group**: the hyperoctahedral group `SignedPerm m` of order $m! \cdot 2^m$
   acting on the relative coweight lattice $\mathbb{Z}^m$ ($m = \lfloor n/2 \rfloor$).
3. **Split local unramified base change**: $s \mapsto (s, s^\vee)$ maps $\mathrm{GL}_n(F_v)$
   Satake parameters bijectively onto conjugate-self-dual pairs, dual to the spherical Hecke
   transfer $p_1 \otimes p_2 \mapsto p_1 \cdot p_2^\vee$, preserving twisted inverse
   $L$-polynomials.
4. **Inert local unramified base change**: for any twist scalar $\eta \in S^\times$ ($\eta = 1$
   standard, $\eta = -1$ $\mu$-twisted), constructs `inertBaseChangeSatake` and its dual
   spherical Hecke algebra homomorphism `inertHeckeTransfer`, proves self-duality of the image
   when $\eta^2 = 1$, and establishes exact equality of twisted inverse $L$-polynomials.
-/

public section

open Polynomial
open scoped BigOperators HeckeCosetModule Matrix

namespace ConjugateSelfDualBaseChange

/-! ### Section 1: Conjugate self-duality parity sign and the twisted involution $\theta_n$ -/

section ParityAndTheta

/-- The conjugate self-duality parity sign $(-1)^{n - 1} \in \{\pm 1\}$ for rank $n$:
$+1$ (conjugate-orthogonal) for odd $n$ and $-1$ (conjugate-symplectic) for even $n \ge 2$. -/
def conjugateSelfDualSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n - 1)

theorem conjugateSelfDualSign_def (n : ℕ) :
    conjugateSelfDualSign n = (-1 : ℤ) ^ (n - 1) := (rfl)

@[simp, grind =]
theorem conjugateSelfDualSign_zero : conjugateSelfDualSign 0 = 1 := (rfl)

@[simp, grind =]
theorem conjugateSelfDualSign_one : conjugateSelfDualSign 1 = 1 := (rfl)

@[simp, grind =]
theorem conjugateSelfDualSign_two : conjugateSelfDualSign 2 = -1 := (rfl)

@[simp, grind =]
theorem conjugateSelfDualSign_three : conjugateSelfDualSign 3 = 1 := (rfl)

theorem conjugateSelfDualSign_sq (n : ℕ) : conjugateSelfDualSign n ^ 2 = 1 := by
  rw [conjugateSelfDualSign_def, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem conjugateSelfDualSign_odd {n : ℕ} (hn : Odd n) : conjugateSelfDualSign n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [conjugateSelfDualSign_def]
  have h : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h, pow_mul]
  norm_num

theorem conjugateSelfDualSign_even {n : ℕ} (hn : Even n) (hpos : 0 < n) :
    conjugateSelfDualSign n = -1 := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [conjugateSelfDualSign_def]
  have h : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h, pow_add, pow_mul]
  norm_num

/-- The parity twist sign $(-1)^{n - k} \in \mathbb{Z}^\times$ governing standard ($+1$, $n - k$
even) versus $\mu$-twisted ($-1$, $n - k$ odd) base change on an endoscopic factor of rank $k$
inside $U(n)$. -/
def factorTwistSign (n k : ℕ) : ℤˣ := (-1 : ℤˣ) ^ (n - k)

theorem factorTwistSign_def (n k : ℕ) :
    factorTwistSign n k = (-1 : ℤˣ) ^ (n - k) := (rfl)

@[simp, grind =]
theorem factorTwistSign_self (n : ℕ) : factorTwistSign n n = 1 := by
  simp [factorTwistSign_def]

@[grind =]
theorem factorTwistSign_sq (n k : ℕ) : factorTwistSign n k ^ 2 = 1 := by
  rw [factorTwistSign_def, ← pow_mul, mul_comm, pow_mul]
  simp

/-- Exact parity compatibility for endoscopic base change: twisting a rank-$k$ parameter of sign
$(-1)^{k-1}$ by the parity shift $(-1)^{n - k}$ produces a parameter of sign $(-1)^{n-1}$. -/
theorem conjugateSelfDualSign_mul_factorTwistSign {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    conjugateSelfDualSign k * (factorTwistSign n k : ℤ) = conjugateSelfDualSign n := by
  rw [conjugateSelfDualSign_def, conjugateSelfDualSign_def, factorTwistSign_def]
  have hcast : (((-1 : ℤˣ) ^ (n - k) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n - k) := by
    rw [Units.val_pow_eq_pow_val]; rfl
  rw [hcast, ← pow_add]
  congr 1
  omega

/-- The standard alternating anti-diagonal matrix $J_n \in M_n(R)$ with entry $(-1)^i$ at
$(i, n - 1 - i)$ and $0$ elsewhere. -/
def antiDiagAltMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then (-1 : R) ^ i.1 else 0

theorem antiDiagAltMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    antiDiagAltMatrix R n =
      Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then (-1 : R) ^ i.1 else 0 := (rfl)

@[simp, grind =]
theorem antiDiagAltMatrix_apply {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) :
    antiDiagAltMatrix R n i j = if i.1 + j.1 + 1 = n then (-1 : R) ^ i.1 else 0 := (rfl)

private lemma neg_one_pow_sub_eq {R : Type*} [CommRing R] {n a b : ℕ} (h : a + b + 1 = n) :
    (-1 : R) ^ b = (-1 : R) ^ (n - 1) * (-1 : R) ^ a := by
  have h1 : n - 1 = a + b := by omega
  rw [h1, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The alternating anti-diagonal matrix satisfies $J_n^T = (-1)^{n-1} J_n$. -/
theorem antiDiagAltMatrix_transpose (R : Type*) [CommRing R] (n : ℕ) :
    (antiDiagAltMatrix R n)ᵀ = ((-1 : R) ^ (n - 1)) • antiDiagAltMatrix R n := by
  ext i j
  simp only [Matrix.transpose_apply, antiDiagAltMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.1 + j.1 + 1 = n
  · have h' : j.1 + i.1 + 1 = n := by omega
    simp [h, h', neg_one_pow_sub_eq h]
  · have h' : ¬ (j.1 + i.1 + 1 = n) := by omega
    simp [h, h']

/-- $J_n^2 = (-1)^{n-1} I_n$. -/
theorem antiDiagAltMatrix_mul_self (R : Type*) [CommRing R] (n : ℕ) :
    antiDiagAltMatrix R n * antiDiagAltMatrix R n =
      ((-1 : R) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp only [Matrix.mul_apply, antiDiagAltMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  let k0 : Fin n := ⟨n - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single k0]
  · have hik : i.1 + k0.1 + 1 = n := by simp [k0]; omega
    simp only [hik, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have hki : k0.1 + i.1 + 1 = n := by omega
      have hexp : i.1 + k0.1 = n - 1 := by simp [k0]; omega
      simp [hki, ← pow_add, hexp]
    · have hkj : ¬ (k0.1 + j.1 + 1 = n) := by
        intro hEq; apply hij; ext; simp only [k0] at hEq; omega
      simp [hkj, hij]
  · intro k _ hk
    have hik : ¬ (i.1 + k.1 + 1 = n) := by
      intro hEq; apply hk; ext; simp only [k0]; omega
    simp [hik]
  · intro hk0; exact absurd (Finset.mem_univ k0) hk0

/-- The inverse of $J_n$ is $J_n^T = (-1)^{n-1} J_n$. -/
theorem antiDiagAltMatrix_mul_transpose (R : Type*) [CommRing R] (n : ℕ) :
    antiDiagAltMatrix R n * (antiDiagAltMatrix R n)ᵀ = 1 := by
  rw [antiDiagAltMatrix_transpose, Matrix.mul_smul, antiDiagAltMatrix_mul_self, smul_smul,
    ← pow_add, ← two_mul, pow_mul]
  simp

theorem antiDiagAltMatrix_transpose_mul (R : Type*) [CommRing R] (n : ℕ) :
    (antiDiagAltMatrix R n)ᵀ * antiDiagAltMatrix R n = 1 := by
  rw [antiDiagAltMatrix_transpose, Matrix.smul_mul, antiDiagAltMatrix_mul_self, smul_smul,
    ← pow_add, ← two_mul, pow_mul]
  simp

/-- The alternating anti-diagonal matrix $J_n$ as an element of $\mathrm{GL}_n(R)$. -/
def antiDiagAltGL (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R where
  val := antiDiagAltMatrix R n
  inv := (antiDiagAltMatrix R n)ᵀ
  val_inv := antiDiagAltMatrix_mul_transpose R n
  inv_val := antiDiagAltMatrix_transpose_mul R n

@[simp, grind =]
theorem antiDiagAltGL_val (R : Type*) [CommRing R] (n : ℕ) :
    (antiDiagAltGL R n : Matrix (Fin n) (Fin n) R) = antiDiagAltMatrix R n := (rfl)

@[grind =]
theorem antiDiagAltGL_inv_val (R : Type*) [CommRing R] (n : ℕ) :
    (((antiDiagAltGL R n)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (antiDiagAltMatrix R n)ᵀ := (rfl)

theorem antiDiagAltMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (antiDiagAltMatrix R n).map f = antiDiagAltMatrix S n := by
  ext i j
  simp only [Matrix.map_apply, antiDiagAltMatrix_apply]
  split_ifs <;> simp

/-- Given a ring involution $\sigma : E \simeq+* E$, the transpose-inverse conjugation
$g \mapsto \sigma(g^{-1})^T$ as a group automorphism of $\mathrm{GL}_n(E)$. -/
def conjTransposeInvEquiv {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (n : ℕ) : GL (Fin n) E ≃* GL (Fin n) E where
  toFun g :=
    { val := (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ
      inv := ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
          Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one] }
  invFun g :=
    { val := (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ
      inv := ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
          Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one] }
  left_inv g := by
    apply Units.ext; ext i j
    change σ (σ ((g : Matrix (Fin n) (Fin n) E) i j)) = _
    exact hσ _
  right_inv g := by
    apply Units.ext; ext i j
    change σ (σ ((g : Matrix (Fin n) (Fin n) E) i j)) = _
    exact hσ _
  map_mul' g₁ g₂ := by
    apply Units.ext; ext i j
    change ((((g₁ * g₂)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ i j =
      ((((g₁⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
        (((g₂⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ) i j
    rw [mul_inv_rev, Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]

/-- The **twisted involution** $\theta_n(g) = J_n \, \sigma(g^{-1})^T \, J_n^{-1}$ on
$\mathrm{GL}_n(E)$ attached to a ring involution $\sigma$ of $E$. -/
def thetaInvolution {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (n : ℕ) : GL (Fin n) E ≃* GL (Fin n) E :=
  (conjTransposeInvEquiv σ hσ n).trans (MulAut.conj (antiDiagAltGL E n))

@[simp, grind =]
theorem thetaInvolution_val {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (n : ℕ) (g : GL (Fin n) E) :
    (thetaInvolution σ hσ n g : Matrix (Fin n) (Fin n) E) =
      antiDiagAltMatrix E n *
        (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
        (antiDiagAltMatrix E n)ᵀ := (rfl)

/-- The twisted involution $\theta_n$ is involutive: $\theta_n(\theta_n(g)) = g$. -/
theorem thetaInvolution_involutive {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (n : ℕ) :
    Function.Involutive (thetaInvolution σ hσ n) := by
  intro g
  apply Units.ext
  have hinv : (((thetaInvolution σ hσ n g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      antiDiagAltMatrix E n * ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
        (antiDiagAltMatrix E n)ᵀ := by
    have h1 : (thetaInvolution σ hσ n g)⁻¹ = thetaInvolution σ hσ n g⁻¹ := (map_inv _ g).symm
    rw [h1, thetaInvolution_val, inv_inv]
  rw [thetaInvolution_val, hinv]
  have hmap :
      (antiDiagAltMatrix E n * ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
        (antiDiagAltMatrix E n)ᵀ).map σ =
      antiDiagAltMatrix E n * (g : Matrix (Fin n) (Fin n) E)ᵀ * (antiDiagAltMatrix E n)ᵀ := by
    rw [Matrix.map_mul, Matrix.map_mul]
    have hJ : (antiDiagAltMatrix E n).map σ = antiDiagAltMatrix E n :=
      antiDiagAltMatrix_map σ.toRingHom n
    have htr : ((antiDiagAltMatrix E n)ᵀ).map σ = (antiDiagAltMatrix E n)ᵀ := by
      ext i j; simp only [Matrix.map_apply, Matrix.transpose_apply, antiDiagAltMatrix_apply]
      split_ifs <;> simp
    have hgt : (((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ).map σ =
        (g : Matrix (Fin n) (Fin n) E)ᵀ := by
      ext i j; exact hσ _
    rw [hJ, htr, hgt]
  rw [hmap, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  calc
    antiDiagAltMatrix E n *
        (antiDiagAltMatrix E n * ((g : Matrix (Fin n) (Fin n) E) * (antiDiagAltMatrix E n)ᵀ)) *
        (antiDiagAltMatrix E n)ᵀ
      = (antiDiagAltMatrix E n * antiDiagAltMatrix E n) *
          (g : Matrix (Fin n) (Fin n) E) *
          ((antiDiagAltMatrix E n)ᵀ * (antiDiagAltMatrix E n)ᵀ) := by
            simp [Matrix.mul_assoc]
    _ = (((-1 : E) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) E)) *
          (g : Matrix (Fin n) (Fin n) E) *
          (((((-1 : E) ^ (n - 1)) • antiDiagAltMatrix E n) *
            (((-1 : E) ^ (n - 1)) • antiDiagAltMatrix E n))) := by
            rw [antiDiagAltMatrix_mul_self, antiDiagAltMatrix_transpose]
    _ = (((-1 : E) ^ (n - 1)) ^ 4) • (g : Matrix (Fin n) (Fin n) E) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, antiDiagAltMatrix_mul_self,
              Matrix.mul_one, smul_smul]
            congr 1; ring
    _ = (g : Matrix (Fin n) (Fin n) E) := by
            have h4 : ((-1 : E) ^ (n - 1)) ^ 4 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4, one_smul]

theorem thetaInvolution_symm {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (n : ℕ) :
    (thetaInvolution σ hσ n).symm = thetaInvolution σ hσ n := by
  apply MulEquiv.ext
  intro g
  exact (thetaInvolution σ hσ n).injective
    (by rw [MulEquiv.apply_symm_apply, thetaInvolution_involutive])

/-- The **quasi-split unitary group** $U_{E/F}(n)$ realized as the fixed-point subgroup of
$\theta_n$ in $\mathrm{GL}_n(E)$. -/
def quasiSplitUnitaryGroup {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (n : ℕ) : Subgroup (GL (Fin n) E) where
  carrier := {g | thetaInvolution σ hσ n g = g}
  mul_mem' {a b} ha hb := by
    change thetaInvolution σ hσ n (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one _
  inv_mem' {a} ha := by
    change thetaInvolution σ hσ n a⁻¹ = a⁻¹
    rw [map_inv, ha]

theorem mem_quasiSplitUnitaryGroup_iff {E : Type*} [CommRing E] {σ : E ≃+* E}
    {hσ : Function.Involutive σ} {n : ℕ} {g : GL (Fin n) E} :
    g ∈ quasiSplitUnitaryGroup σ hσ n ↔ thetaInvolution σ hσ n g = g := (Iff.rfl)

/-- Characterization of the quasi-split unitary group by preservation of $J_n$:
$g \in U_{E/F}(n) \iff \sigma(g)^T J_n g = J_n$. -/
theorem mem_quasiSplitUnitaryGroup_iff_form {E : Type*} [CommRing E] {σ : E ≃+* E}
    {hσ : Function.Involutive σ} {n : ℕ} {g : GL (Fin n) E} :
    g ∈ quasiSplitUnitaryGroup σ hσ n ↔
      ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * antiDiagAltMatrix E n *
        (g : Matrix (Fin n) (Fin n) E) = antiDiagAltMatrix E n := by
  rw [mem_quasiSplitUnitaryGroup_iff]
  constructor
  · intro h
    have hval := congrArg (fun x : GL (Fin n) E ↦ (x : Matrix (Fin n) (Fin n) E)) h
    rw [thetaInvolution_val] at hval
    have hleft :
        ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
          (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
        Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
    have h1 := congrArg (fun M ↦
      (antiDiagAltMatrix E n)ᵀ * M * antiDiagAltMatrix E n) hval
    rw [Matrix.mul_assoc, Matrix.mul_assoc, antiDiagAltMatrix_transpose_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, antiDiagAltMatrix_transpose_mul, Matrix.one_mul] at h1
    have h2 := congrArg (fun M ↦
      ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * M) h1.symm
    have h3 : ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * (antiDiagAltMatrix E n)ᵀ *
        (g : Matrix (Fin n) (Fin n) E) * antiDiagAltMatrix E n = 1 := by
      rw [hleft] at h2
      simpa [Matrix.mul_assoc] using h2
    have h4 := congrArg (fun M ↦ M * (antiDiagAltMatrix E n)ᵀ) h3
    rw [Matrix.mul_assoc, antiDiagAltMatrix_mul_transpose, Matrix.mul_one, Matrix.one_mul] at h4
    rw [antiDiagAltMatrix_transpose] at h4
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h4
    have h5 := congrArg (fun M ↦ ((-1 : E) ^ (n - 1)) • M) h4
    rw [smul_smul, smul_smul, ← pow_add, ← two_mul, pow_mul] at h5
    simpa [Matrix.mul_assoc] using h5
  · intro hform
    apply Units.ext
    rw [thetaInvolution_val]
    have hright :
        (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
          ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
    have h1 := congrArg (fun M ↦
      antiDiagAltMatrix E n *
        (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * M) hform
    have hlhs :
        antiDiagAltMatrix E n *
          (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
          (((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * antiDiagAltMatrix E n *
            (g : Matrix (Fin n) (Fin n) E)) =
        ((-1 : E) ^ (n - 1)) • (g : Matrix (Fin n) (Fin n) E) := by
      calc
        antiDiagAltMatrix E n *
            (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
            (((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * antiDiagAltMatrix E n *
              (g : Matrix (Fin n) (Fin n) E))
          = antiDiagAltMatrix E n *
              ((((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
                ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ) *
              antiDiagAltMatrix E n * (g : Matrix (Fin n) (Fin n) E) := by
                simp [Matrix.mul_assoc]
        _ = (antiDiagAltMatrix E n * antiDiagAltMatrix E n) *
              (g : Matrix (Fin n) (Fin n) E) := by rw [hright, Matrix.mul_one]
        _ = ((-1 : E) ^ (n - 1)) • (g : Matrix (Fin n) (Fin n) E) := by
              rw [antiDiagAltMatrix_mul_self, Matrix.smul_mul, Matrix.one_mul]
    rw [hlhs] at h1
    have h2 := congrArg (fun M ↦ ((-1 : E) ^ (n - 1)) • M) h1.symm
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul] at h2
    simp only [neg_one_sq, one_pow, one_smul] at h2
    rw [← h2, antiDiagAltMatrix_transpose, Matrix.mul_smul]

end ParityAndTheta

/-! ### Section 2: Relative Weyl group (signed permutations) and Satake carriers -/

section SignedPermutations

/-- Helper lifting a `W`-invariant function on `Λ →* Sˣ` to `SatakeOrbit`
using only the public quotient API (`surjective_mk`, `mk_eq_mk_iff`). -/
private noncomputable def liftSatake {W Λ S α : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [Monoid S] (f : (Λ →* Sˣ) → α)
    (_hf : ∀ (w : W) (χ : Λ →* Sˣ), f (HeckeCosetModule.wOrbitChar w χ) = f χ)
    (s : SatakeOrbit W Λ S) : α :=
  f (SatakeOrbit.surjective_mk s).choose

private lemma liftSatake_mk {W Λ S α : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [Monoid S] (f : (Λ →* Sˣ) → α)
    (hf : ∀ (w : W) (χ : Λ →* Sˣ), f (HeckeCosetModule.wOrbitChar w χ) = f χ)
    (χ : Λ →* Sˣ) :
    liftSatake f hf (SatakeOrbit.mk (W := W) χ) = f χ := by
  unfold liftSatake
  have hspec := (SatakeOrbit.surjective_mk
    (SatakeOrbit.mk (W := W) χ)).choose_spec
  obtain ⟨w, hw⟩ := SatakeOrbit.mk_eq_mk_iff.mp hspec
  exact (hf w _).symm.trans (congrArg f hw)

private def boolSignInt (b : Bool) : ℤ := if b then -1 else 1

private lemma boolSignInt_xor (a b : Bool) :
    boolSignInt (xor a b) = boolSignInt a * boolSignInt b := by
  cases a <;> cases b <;> rfl

/-- Scoped canonical action of the hyperoctahedral signed-permutation group `SignedPerm m`
(`PaperLib.Combinatorics.SignedPermutation.Basic`) on the relative coweight lattice
`Multiplicative (Fin m → ℤ)` by permuting and negating coordinates. -/
scoped instance instMulDistribMulActionSignedPerm {m : ℕ} :
    MulDistribMulAction (SignedPerm m) (Multiplicative (Fin m → ℤ)) where
  smul w ν :=
    Multiplicative.ofAdd fun i ↦
      (if w.sign (w.perm⁻¹ i) then (-1 : ℤ) else 1) * Multiplicative.toAdd ν (w.perm⁻¹ i)
  one_smul ν := by
    apply Multiplicative.toAdd.injective; ext i
    change (if (1 : SignedPerm m).sign ((1 : SignedPerm m).perm⁻¹ i) then (-1 : ℤ) else 1) *
      Multiplicative.toAdd ν ((1 : SignedPerm m).perm⁻¹ i) = Multiplicative.toAdd ν i
    simp [SignedPerm.one_perm, SignedPerm.one_sign]
  mul_smul w₁ w₂ ν := by
    apply Multiplicative.toAdd.injective; ext i
    change boolSignInt ((w₁ * w₂).sign ((w₁ * w₂).perm⁻¹ i)) *
        Multiplicative.toAdd ν ((w₁ * w₂).perm⁻¹ i) =
      boolSignInt (w₁.sign (w₁.perm⁻¹ i)) *
        (boolSignInt (w₂.sign (w₂.perm⁻¹ (w₁.perm⁻¹ i))) *
          Multiplicative.toAdd ν (w₂.perm⁻¹ (w₁.perm⁻¹ i)))
    rw [SignedPerm.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply, SignedPerm.mul_sign,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply, boolSignInt_xor, mul_assoc]
  smul_one w := by
    apply Multiplicative.toAdd.injective; ext i
    change (if w.sign (w.perm⁻¹ i) then (-1 : ℤ) else 1) * 0 = 0
    simp
  smul_mul w ν₁ ν₂ := by
    apply Multiplicative.toAdd.injective; ext i
    change (if w.sign (w.perm⁻¹ i) then (-1 : ℤ) else 1) *
        (Multiplicative.toAdd ν₁ (w.perm⁻¹ i) + Multiplicative.toAdd ν₂ (w.perm⁻¹ i)) =
      (if w.sign (w.perm⁻¹ i) then (-1 : ℤ) else 1) * Multiplicative.toAdd ν₁ (w.perm⁻¹ i) +
      (if w.sign (w.perm⁻¹ i) then (-1 : ℤ) else 1) * Multiplicative.toAdd ν₂ (w.perm⁻¹ i)
    ring

@[simp, grind =]
theorem signedPerm_smul_toAdd_apply {m : ℕ} (w : SignedPerm m)
    (ν : Multiplicative (Fin m → ℤ)) (i : Fin m) :
    Multiplicative.toAdd (w • ν) i =
      (if w.sign (w.perm⁻¹ i) then (-1 : ℤ) else 1) * Multiplicative.toAdd ν (w.perm⁻¹ i) := (rfl)

/-- Standard Satake parameter carrier for $\mathrm{GL}_n$ with coefficients in `S`. -/
abbrev GLSatakeParam (n : ℕ) (S : Type*) [Monoid S] : Type _ :=
  SatakeOrbit (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) S

/-- Unramified Satake parameter carrier for quasi-split $U_n$ at an inert place, of relative
rank $\lfloor n / 2 \rfloor$. -/
abbrev UnitarySatakeParam (n : ℕ) (S : Type*) [Monoid S] : Type _ :=
  SatakeOrbit (SignedPerm (n / 2)) (Multiplicative (Fin (n / 2) → ℤ)) S

/-- Standard `i`-th coordinate basis vector in `Multiplicative (Fin n → ℤ)`. -/
def stdCoweight (n : ℕ) (i : Fin n) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd (Pi.single i (1 : ℤ))

@[simp, grind =]
theorem stdCoweight_toAdd_apply (n : ℕ) (i j : Fin n) :
    Multiplicative.toAdd (stdCoweight n i) j = if j = i then 1 else 0 := by
  simp [stdCoweight, Pi.single_apply]

theorem perm_smul_stdCoweight {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w • stdCoweight n i = stdCoweight n (w i) := by
  apply Multiplicative.toAdd.injective; ext j
  rw [HeckeCosetModule.perm_smul_multiplicative_apply, stdCoweight_toAdd_apply,
    stdCoweight_toAdd_apply]
  by_cases h : j = w i
  · subst h; simp
  · have h' : w.symm j ≠ i := fun heq ↦ h (by rw [← heq]; simp)
    simp [h, h']

theorem eq_prod_stdCoweight_zpow {n : ℕ} (ν : Multiplicative (Fin n → ℤ)) :
    ν = ∏ i : Fin n, stdCoweight n i ^ (Multiplicative.toAdd ν i) := by
  apply Multiplicative.toAdd.injective; ext j
  rw [toAdd_prod]
  simp only [Finset.sum_apply, toAdd_zpow, Pi.smul_apply, smul_eq_mul, stdCoweight_toAdd_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem char_apply_eq_prod {n : ℕ} {S : Type*} [CommMonoid S]
    (χ : Multiplicative (Fin n → ℤ) →* Sˣ) (ν : Multiplicative (Fin n → ℤ)) :
    χ ν = ∏ i : Fin n, χ (stdCoweight n i) ^ (Multiplicative.toAdd ν i) := by
  conv_lhs => rw [eq_prod_stdCoweight_zpow ν]
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ map_zpow χ _ _

/-- Construct a character `Multiplicative (Fin n → ℤ) →* Sˣ` from its values on the `n`
standard basis coweights. -/
def charOfTuple {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) :
    Multiplicative (Fin n → ℤ) →* Sˣ where
  toFun ν := ∏ i : Fin n, α i ^ (Multiplicative.toAdd ν i)
  map_one' := by simp
  map_mul' ν₁ ν₂ := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem charOfTuple_apply {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ)
    (ν : Multiplicative (Fin n → ℤ)) :
    charOfTuple α ν = ∏ i : Fin n, α i ^ (Multiplicative.toAdd ν i) := (rfl)

@[grind =]
theorem charOfTuple_stdCoweight {n : ℕ} {S : Type*} [CommMonoid S] (α : Fin n → Sˣ) (i : Fin n) :
    charOfTuple α (stdCoweight n i) = α i := by
  rw [charOfTuple_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem charOfTuple_comp_stdCoweight {n : ℕ} {S : Type*} [CommMonoid S]
    (χ : Multiplicative (Fin n → ℤ) →* Sˣ) :
    charOfTuple (fun i ↦ χ (stdCoweight n i)) = χ := by
  apply MonoidHom.ext; intro ν
  exact (char_apply_eq_prod χ ν).symm

/-- Contragredient (dual) involution on `GL_n` Satake parameters, descending `χ ↦ χ⁻¹`. -/
noncomputable def glSatakeDual {n : ℕ} {S : Type*} [CommMonoid S] :
    GLSatakeParam n S → GLSatakeParam n S :=
  liftSatake (fun χ ↦ SatakeOrbit.mk (W := Equiv.Perm (Fin n)) χ⁻¹)
    fun w χ ↦ by
      rw [SatakeOrbit.mk_eq_mk_iff]
      refine ⟨w⁻¹, ?_⟩
      apply MonoidHom.ext; intro ν
      simp [HeckeCosetModule.wOrbitChar_apply]

@[simp, grind =]
theorem glSatakeDual_mk {n : ℕ} {S : Type*} [CommMonoid S]
    (χ : Multiplicative (Fin n → ℤ) →* Sˣ) :
    glSatakeDual (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) χ) =
      SatakeOrbit.mk (W := Equiv.Perm (Fin n)) χ⁻¹ :=
  liftSatake_mk _ _ χ

@[simp, grind =]
theorem glSatakeDual_involutive {n : ℕ} {S : Type*} [CommMonoid S] (s : GLSatakeParam n S) :
    glSatakeDual (glSatakeDual s) = s := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  simp [glSatakeDual_mk]

/-- Twisting a `GL_n` Satake parameter by an unramified scalar `c : Sˣ` (multiplying every
eigenvalue by `c`). -/
noncomputable def glSatakeTwist {n : ℕ} {S : Type*} [CommMonoid S] (c : Sˣ) :
    GLSatakeParam n S → GLSatakeParam n S :=
  liftSatake
    (fun χ ↦ SatakeOrbit.mk (W := Equiv.Perm (Fin n))
      (charOfTuple fun i ↦ c * χ (stdCoweight n i)))
    fun w χ ↦ by
      rw [SatakeOrbit.mk_eq_mk_iff]
      refine ⟨w⁻¹, ?_⟩
      apply MonoidHom.ext; intro ν
      rw [HeckeCosetModule.wOrbitChar_apply, charOfTuple_apply, charOfTuple_apply]
      have hterm : ∀ i : Fin n,
          (c * HeckeCosetModule.wOrbitChar w χ (stdCoweight n i)) ^
              Multiplicative.toAdd (w⁻¹⁻¹ • ν) i =
          (c * χ (stdCoweight n (w⁻¹ i))) ^ Multiplicative.toAdd ν (w⁻¹ i) := by
        intro i
        rw [inv_inv, HeckeCosetModule.perm_smul_multiplicative_apply,
          HeckeCosetModule.wOrbitChar_apply, perm_smul_stdCoweight]
      simp_rw [hterm]
      exact Equiv.prod_comp w⁻¹ fun j ↦ (c * χ (stdCoweight n j)) ^ Multiplicative.toAdd ν j

@[simp, grind =]
theorem glSatakeTwist_mk {n : ℕ} {S : Type*} [CommMonoid S] (c : Sˣ)
    (χ : Multiplicative (Fin n → ℤ) →* Sˣ) :
    glSatakeTwist c (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) χ) =
      SatakeOrbit.mk (W := Equiv.Perm (Fin n))
        (charOfTuple fun i ↦ c * χ (stdCoweight n i)) :=
  liftSatake_mk _ _ χ

@[simp, grind =]
theorem glSatakeTwist_one {n : ℕ} {S : Type*} [CommMonoid S] (s : GLSatakeParam n S) :
    glSatakeTwist (1 : Sˣ) s = s := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  rw [glSatakeTwist_mk]
  congr 1
  simp [charOfTuple_comp_stdCoweight]

theorem glSatakeTwist_mul {n : ℕ} {S : Type*} [CommMonoid S] (c₁ c₂ : Sˣ)
    (s : GLSatakeParam n S) :
    glSatakeTwist c₁ (glSatakeTwist c₂ s) = glSatakeTwist (c₁ * c₂) s := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  simp only [glSatakeTwist_mk, charOfTuple_stdCoweight, mul_assoc]

/-- The standard inverse $L$-polynomial $L^{-1}(X, s) = \prod_{i=1}^n (1 - \alpha_i X)$ of a
`GL_n` Satake parameter `s`, using `satakeOrbitInvLPoly`. -/
noncomputable def glSatakeInvLPoly {n : ℕ} {k : Type*} [CommRing k] :
    GLSatakeParam n k → k[X] :=
  satakeOrbitInvLPoly (W := Equiv.Perm (Fin n)) (μ := stdCoweight n)
    fun w i ↦ (perm_smul_stdCoweight w i).symm

@[simp, grind =]
theorem glSatakeInvLPoly_mk {n : ℕ} {k : Type*} [CommRing k]
    (χ : Multiplicative (Fin n → ℤ) →* kˣ) :
    glSatakeInvLPoly (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) χ) =
      satakeInvLPoly χ (stdCoweight n) :=
  satakeOrbitInvLPoly_mk _ χ

end SignedPermutations

/-! ### Section 3: Local unramified base change at split places -/

section SplitBaseChange

/-- The conjugate-dual involution $(s_1, s_2) \mapsto (s_2^\vee, s_1^\vee)$ on
$\mathrm{GL}_n(E_v) \cong \mathrm{GL}_n(F_v) \times \mathrm{GL}_n(F_v)$ Satake parameters at a
split place $v$. -/
noncomputable def splitConjugateDual {n : ℕ} {S : Type*} [CommMonoid S]
    (p : GLSatakeParam n S × GLSatakeParam n S) :
    GLSatakeParam n S × GLSatakeParam n S :=
  (glSatakeDual p.2, glSatakeDual p.1)

@[simp, grind =]
theorem splitConjugateDual_involutive {n : ℕ} {S : Type*} [CommMonoid S]
    (p : GLSatakeParam n S × GLSatakeParam n S) :
    splitConjugateDual (splitConjugateDual p) = p := by
  ext <;> simp [splitConjugateDual]

/-- A split-place $\mathrm{GL}_n(E_v)$ Satake parameter $(s_1, s_2)$ is **conjugate-self-dual**
if $(s_2^\vee, s_1^\vee) = (s_1, s_2)$, equivalently $s_2 = s_1^\vee$. -/
def IsSplitConjugateSelfDual {n : ℕ} {S : Type*} [CommMonoid S]
    (p : GLSatakeParam n S × GLSatakeParam n S) : Prop :=
  splitConjugateDual p = p

theorem isSplitConjugateSelfDual_iff {n : ℕ} {S : Type*} [CommMonoid S]
    {p : GLSatakeParam n S × GLSatakeParam n S} :
    IsSplitConjugateSelfDual p ↔ p.2 = glSatakeDual p.1 := by
  constructor
  · intro h; exact (congrArg Prod.snd h).symm
  · intro h; ext <;> simp [splitConjugateDual, h]

/-- **Split local unramified base change** $\mathrm{BC}_v^{\mathrm{split}}(s) = (s, s^\vee)$
sending a $U_n(F_v) \cong \mathrm{GL}_n(F_v)$ Satake parameter to a conjugate-self-dual pair on
$\mathrm{GL}_n(E_v) \cong \mathrm{GL}_n(F_v) \times \mathrm{GL}_n(F_v)$. -/
noncomputable def splitBaseChangeSatake {n : ℕ} {S : Type*} [CommMonoid S]
    (s : GLSatakeParam n S) : GLSatakeParam n S × GLSatakeParam n S :=
  (s, glSatakeDual s)

@[simp, grind =]
theorem splitBaseChangeSatake_fst {n : ℕ} {S : Type*} [CommMonoid S] (s : GLSatakeParam n S) :
    (splitBaseChangeSatake s).1 = s := (rfl)

@[simp, grind =]
theorem splitBaseChangeSatake_snd {n : ℕ} {S : Type*} [CommMonoid S] (s : GLSatakeParam n S) :
    (splitBaseChangeSatake s).2 = glSatakeDual s := (rfl)

theorem isSplitConjugateSelfDual_splitBaseChangeSatake {n : ℕ} {S : Type*} [CommMonoid S]
    (s : GLSatakeParam n S) :
    IsSplitConjugateSelfDual (splitBaseChangeSatake s) :=
  isSplitConjugateSelfDual_iff.mpr rfl

theorem splitBaseChangeSatake_injective {n : ℕ} {S : Type*} [CommMonoid S] :
    Function.Injective (splitBaseChangeSatake (n := n) (S := S)) :=
  fun _ _ h ↦ congrArg Prod.fst h

theorem mem_range_splitBaseChangeSatake_iff {n : ℕ} {S : Type*} [CommMonoid S]
    {p : GLSatakeParam n S × GLSatakeParam n S} :
    p ∈ Set.range (splitBaseChangeSatake (n := n) (S := S)) ↔ IsSplitConjugateSelfDual p := by
  rw [isSplitConjugateSelfDual_iff]
  constructor
  · rintro ⟨s, rfl⟩; rfl
  · intro h; exact ⟨p.1, Prod.ext rfl h.symm⟩

/-- Contragredient involution on the `S_n`-invariant spherical Hecke algebra sending
$\nu \mapsto \nu^{-1}$. -/
noncomputable def glHeckeDual (n : ℕ) (R : Type*) [CommSemiring R] :
    HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) →ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) :=
  AlgHom.codRestrict
    ((MonoidAlgebra.domCongr R R (MulEquiv.inv (Multiplicative (Fin n → ℤ)))).toAlgHom.comp
      (Subalgebra.val _))
    (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)))
    fun p ↦ by
      rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr]
      intro w
      have hcomm :
          (MonoidAlgebra.domCongr R R
            (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)).toAlgHom.comp
              (MonoidAlgebra.domCongr R R
                (MulEquiv.inv (Multiplicative (Fin n → ℤ)))).toAlgHom =
          (MonoidAlgebra.domCongr R R
            (MulEquiv.inv (Multiplicative (Fin n → ℤ)))).toAlgHom.comp
              (MonoidAlgebra.domCongr R R
                (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ)) w)).toAlgHom := by
        apply MonoidAlgebra.algHom_ext
        · intro ν; simp [smul_inv']
        · ext
      have hp := (HeckeCosetModule.mem_wInvariantSubalgebra_domCongr.mp p.2) w
      have hval := AlgHom.congr_fun hcomm p.1
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hp] using hval

theorem satakeCharHom_glSatakeDual {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] (s : GLSatakeParam n S)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :
    satakeCharHom R (glSatakeDual s) p =
      satakeCharHom R s (glHeckeDual n R p) := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  rw [glSatakeDual_mk, satakeCharHom_mk, satakeCharHom_mk,
    HeckeCosetModule.wOrbitAlgHom_apply, HeckeCosetModule.wOrbitAlgHom_apply]
  change MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ)) ((Units.coeHom S).comp χ⁻¹) p.1 =
    MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ)) ((Units.coeHom S).comp χ)
      ((MonoidAlgebra.domCongr R R (MulEquiv.inv (Multiplicative (Fin n → ℤ)))) p.1)
  have hcomp :
      (MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ)) ((Units.coeHom S).comp χ)).comp
        (MonoidAlgebra.domCongr R R (MulEquiv.inv (Multiplicative (Fin n → ℤ)))).toAlgHom =
      MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ)) ((Units.coeHom S).comp χ⁻¹) := by
    apply MonoidAlgebra.algHom_ext
    · intro ν; simp
    · ext
  exact (AlgHom.congr_fun hcomp p.1).symm

/-- **Split spherical Hecke transfer** $b_v^{\mathrm{split}}(p_1, p_2) = p_1 \cdot p_2^\vee$ on
the `S_n`-invariant Laurent algebra. -/
noncomputable def splitHeckeTransfer {n : ℕ} {R : Type*} [CommSemiring R]
    (p₁ p₂ : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :
    HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) :=
  p₁ * glHeckeDual n R p₂

/-- Exact duality between `splitBaseChangeSatake` and `splitHeckeTransfer`. -/
theorem satakeCharHom_splitHeckeTransfer {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] (s : GLSatakeParam n S)
    (p₁ p₂ : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :
    satakeCharHom R s (splitHeckeTransfer p₁ p₂) =
      satakeCharHom R (splitBaseChangeSatake s).1 p₁ *
        satakeCharHom R (splitBaseChangeSatake s).2 p₂ := by
  rw [splitHeckeTransfer, map_mul, splitBaseChangeSatake_fst, splitBaseChangeSatake_snd,
    satakeCharHom_glSatakeDual]

/-- Exact split-place $L$-factor equality for any twist character $\chi_v = (c_1, c_2)$ of
$E_v^\times \cong F_v^\times \times F_v^\times$. -/
theorem splitBaseChange_invLPoly {n : ℕ} {k : Type*} [CommRing k]
    (s : GLSatakeParam n k) (c₁ c₂ : kˣ) :
    glSatakeInvLPoly (glSatakeTwist c₁ (splitBaseChangeSatake s).1) *
      glSatakeInvLPoly (glSatakeTwist c₂ (splitBaseChangeSatake s).2) =
    glSatakeInvLPoly (glSatakeTwist c₁ s) *
      glSatakeInvLPoly (glSatakeTwist c₂ (glSatakeDual s)) := (rfl)

end SplitBaseChange

/-! ### Section 4: Local unramified base change at inert places -/

section InertBaseChange

/-- The dual lattice homomorphism $\lambda_{U_n} : \Lambda_n \to \Lambda_{U_n}$ sending
basis vector $e_i$ to $\delta_i$ if $i < \lfloor n/2 \rfloor$, $\delta_{n - 1 - i}^{-1}$ if
$n - 1 - i < \lfloor n/2 \rfloor$, and $1$ at the middle index when $n$ is odd. -/
def inertCoweightHom (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* Multiplicative (Fin (n / 2) → ℤ) where
  toFun ν := Multiplicative.ofAdd fun j : Fin (n / 2) ↦
    Multiplicative.toAdd ν ⟨j.1, by omega⟩ -
      Multiplicative.toAdd ν ⟨n - 1 - j.1, by omega⟩
  map_one' := by apply Multiplicative.toAdd.injective; ext j; simp
  map_mul' ν₁ ν₂ := by
    apply Multiplicative.toAdd.injective; ext j
    change (Multiplicative.toAdd ν₁ ⟨j.1, _⟩ + Multiplicative.toAdd ν₂ ⟨j.1, _⟩) -
        (Multiplicative.toAdd ν₁ ⟨n - 1 - j.1, _⟩ + Multiplicative.toAdd ν₂ ⟨n - 1 - j.1, _⟩) =
      (Multiplicative.toAdd ν₁ ⟨j.1, _⟩ - Multiplicative.toAdd ν₁ ⟨n - 1 - j.1, _⟩) +
        (Multiplicative.toAdd ν₂ ⟨j.1, _⟩ - Multiplicative.toAdd ν₂ ⟨n - 1 - j.1, _⟩)
    ring

@[simp, grind =]
theorem inertCoweightHom_toAdd_apply (n : ℕ) (ν : Multiplicative (Fin n → ℤ))
    (j : Fin (n / 2)) :
    Multiplicative.toAdd (inertCoweightHom n ν) j =
      Multiplicative.toAdd ν ⟨j.1, by omega⟩ - Multiplicative.toAdd ν ⟨n - 1 - j.1, by omega⟩ :=
  (rfl)

/-- Sum of all integer coordinates of a `GL_n` coweight `ν : Multiplicative (Fin n → ℤ)`. -/
def coweightDegree (n : ℕ) : Multiplicative (Fin n → ℤ) →* Multiplicative ℤ where
  toFun ν := Multiplicative.ofAdd (∑ i : Fin n, Multiplicative.toAdd ν i)
  map_one' := by simp
  map_mul' ν₁ ν₂ := by
    apply Multiplicative.toAdd.injective
    simp [Finset.sum_add_distrib]

@[simp, grind =]
theorem coweightDegree_toAdd (n : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    Multiplicative.toAdd (coweightDegree n ν) = ∑ i : Fin n, Multiplicative.toAdd ν i := (rfl)

theorem coweightDegree_perm_smul {n : ℕ} (w : Equiv.Perm (Fin n))
    (ν : Multiplicative (Fin n → ℤ)) :
    coweightDegree n (w • ν) = coweightDegree n ν := by
  apply Multiplicative.toAdd.injective
  simp only [coweightDegree_toAdd, HeckeCosetModule.perm_smul_multiplicative_apply]
  exact Equiv.sum_comp w⁻¹ (Multiplicative.toAdd ν)

private def signedPermToGLPermFun (n : ℕ) (w : SignedPerm (n / 2)) (i : Fin n) : Fin n :=
  if h1 : i.1 < n / 2 then
    let k : Fin (n / 2) := ⟨i.1, h1⟩
    let j : Fin (n / 2) := w.perm k
    if w.sign k = false then ⟨j.1, by omega⟩ else ⟨n - 1 - j.1, by omega⟩
  else if h2 : n - 1 - i.1 < n / 2 then
    let k : Fin (n / 2) := ⟨n - 1 - i.1, h2⟩
    let j : Fin (n / 2) := w.perm k
    if w.sign k = false then ⟨n - 1 - j.1, by omega⟩ else ⟨j.1, by omega⟩
  else
    i

private lemma signedPermToGLPermFun_lt {n : ℕ} (w : SignedPerm (n / 2)) (k : Fin (n / 2)) :
    signedPermToGLPermFun n w ⟨k.1, by omega⟩ =
      if w.sign k = false then ⟨(w.perm k).1, by omega⟩
      else ⟨n - 1 - (w.perm k).1, by omega⟩ := by
  unfold signedPermToGLPermFun
  simp only [k.2, ↓reduceDIte]

private lemma signedPermToGLPermFun_gt {n : ℕ} (w : SignedPerm (n / 2)) (k : Fin (n / 2)) :
    signedPermToGLPermFun n w ⟨n - 1 - k.1, by omega⟩ =
      if w.sign k = false then ⟨n - 1 - (w.perm k).1, by omega⟩
      else ⟨(w.perm k).1, by omega⟩ := by
  unfold signedPermToGLPermFun
  have h1 : ¬ (n - 1 - k.1 < n / 2) := by omega
  have h2 : n - 1 - (n - 1 - k.1) < n / 2 := by omega
  have hk : (⟨n - 1 - (n - 1 - k.1), h2⟩ : Fin (n / 2)) = k := by ext; dsimp only; omega
  simp only [h1, ↓reduceDIte, h2, hk]

private lemma signedPermToGLPermFun_one (n : ℕ) (i : Fin n) :
    signedPermToGLPermFun n 1 i = i := by
  unfold signedPermToGLPermFun
  by_cases h1 : i.1 < n / 2
  · simp [h1, SignedPerm.one_perm, SignedPerm.one_sign]
  · by_cases h2 : n - 1 - i.1 < n / 2
    · simp only [h1, h2, ↓reduceDIte, SignedPerm.one_perm, Equiv.Perm.one_apply,
        SignedPerm.one_sign, ↓reduceIte]
      ext; dsimp only; omega
    · simp [h1, h2]

private lemma signedPermToGLPermFun_mul (n : ℕ) (w₁ w₂ : SignedPerm (n / 2)) (i : Fin n) :
    signedPermToGLPermFun n w₁ (signedPermToGLPermFun n w₂ i) =
      signedPermToGLPermFun n (w₁ * w₂) i := by
  by_cases h1 : i.1 < n / 2
  · let k : Fin (n / 2) := ⟨i.1, h1⟩
    have hi : i = ⟨k.1, by omega⟩ := rfl
    rw [hi, signedPermToGLPermFun_lt, signedPermToGLPermFun_lt]
    have hmul_perm : (w₁ * w₂).perm k = w₁.perm (w₂.perm k) := rfl
    have hmul_sign : (w₁ * w₂).sign k = xor (w₁.sign (w₂.perm k)) (w₂.sign k) :=
      SignedPerm.mul_sign w₁ w₂ k
    simp only [hmul_perm, hmul_sign]
    cases hs2 : w₂.sign k <;> cases hs1 : w₁.sign (w₂.perm k)
    · simp [signedPermToGLPermFun_lt, hs1]
    · simp [signedPermToGLPermFun_lt, hs1]
    · simp [signedPermToGLPermFun_gt, hs1]
    · simp [signedPermToGLPermFun_gt, hs1]
  · by_cases h2 : n - 1 - i.1 < n / 2
    · let k : Fin (n / 2) := ⟨n - 1 - i.1, h2⟩
      have hi : i = ⟨n - 1 - k.1, by omega⟩ := by ext; simp only [k]; omega
      rw [hi, signedPermToGLPermFun_gt, signedPermToGLPermFun_gt]
      have hmul_perm : (w₁ * w₂).perm k = w₁.perm (w₂.perm k) := rfl
      have hmul_sign : (w₁ * w₂).sign k = xor (w₁.sign (w₂.perm k)) (w₂.sign k) :=
        SignedPerm.mul_sign w₁ w₂ k
      simp only [hmul_perm, hmul_sign]
      cases hs2 : w₂.sign k <;> cases hs1 : w₁.sign (w₂.perm k)
      · simp [signedPermToGLPermFun_gt, hs1]
      · simp [signedPermToGLPermFun_gt, hs1]
      · simp [signedPermToGLPermFun_lt, hs1]
      · simp [signedPermToGLPermFun_lt, hs1]
    · have hfix : ∀ w : SignedPerm (n / 2), signedPermToGLPermFun n w i = i := fun w ↦ by
        unfold signedPermToGLPermFun; simp [h1, h2]
      rw [hfix w₂, hfix w₁, hfix (w₁ * w₂)]

/-- Embedding of the relative Weyl group `SignedPerm (n / 2)` into `Equiv.Perm (Fin n)` by
permuting the `n / 2` conjugate pairs `(j, n - 1 - j)` and swapping a pair when its sign is
`true`, fixing the middle coordinate when `n` is odd. -/
def signedPermToGLPerm (n : ℕ) (w : SignedPerm (n / 2)) : Equiv.Perm (Fin n) where
  toFun := signedPermToGLPermFun n w
  invFun := signedPermToGLPermFun n w⁻¹
  left_inv i := by rw [signedPermToGLPermFun_mul, inv_mul_cancel, signedPermToGLPermFun_one]
  right_inv i := by rw [signedPermToGLPermFun_mul, mul_inv_cancel, signedPermToGLPermFun_one]

theorem signedPermToGLPerm_inv (n : ℕ) (w : SignedPerm (n / 2)) :
    signedPermToGLPerm n w⁻¹ = (signedPermToGLPerm n w)⁻¹ := by
  apply Equiv.ext
  intro i
  rfl

/-- Equivariance of `inertCoweightHom` under `signedPermToGLPerm`. -/
theorem inertCoweightHom_signedPermToGLPerm (n : ℕ) (w : SignedPerm (n / 2))
    (ν : Multiplicative (Fin n → ℤ)) :
    inertCoweightHom n (signedPermToGLPerm n w • ν) = w • inertCoweightHom n ν := by
  apply Multiplicative.toAdd.injective
  ext j
  rw [inertCoweightHom_toAdd_apply, signedPerm_smul_toAdd_apply, inertCoweightHom_toAdd_apply,
    HeckeCosetModule.perm_smul_multiplicative_apply,
    HeckeCosetModule.perm_smul_multiplicative_apply]
  have hinv1 : (signedPermToGLPerm n w)⁻¹ ⟨j.1, by omega⟩ =
      if w.sign (w.perm⁻¹ j) = false then ⟨(w.perm⁻¹ j).1, by omega⟩
      else ⟨n - 1 - (w.perm⁻¹ j).1, by omega⟩ := by
    change signedPermToGLPermFun n w⁻¹ ⟨j.1, by omega⟩ = _
    rw [signedPermToGLPermFun_lt]
    simp [SignedPerm.inv_perm, SignedPerm.inv_sign]
  have hinv2 : (signedPermToGLPerm n w)⁻¹ ⟨n - 1 - j.1, by omega⟩ =
      if w.sign (w.perm⁻¹ j) = false then ⟨n - 1 - (w.perm⁻¹ j).1, by omega⟩
      else ⟨(w.perm⁻¹ j).1, by omega⟩ := by
    change signedPermToGLPermFun n w⁻¹ ⟨n - 1 - j.1, by omega⟩ = _
    rw [signedPermToGLPermFun_gt]
    simp [SignedPerm.inv_perm, SignedPerm.inv_sign]
  rw [hinv1, hinv2]
  cases hs : w.sign (w.perm⁻¹ j)
  · simp
  · simp

/-- The character-level inert base change map sending a $U_n$ Satake character $\chi_U$ and
twist scalar $\eta \in S^\times$ to the $\mathrm{GL}_n(E_v)$ Satake character
$\nu \mapsto \eta^{\deg(\nu)} \cdot \chi_U(\lambda_{U_n}(\nu))$. -/
def inertBaseChangeChar {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* Sˣ) :
    Multiplicative (Fin n → ℤ) →* Sˣ where
  toFun ν := η ^ (Multiplicative.toAdd (coweightDegree n ν)) * χ (inertCoweightHom n ν)
  map_one' := by simp
  map_mul' ν₁ ν₂ := by
    simp only [map_mul, toAdd_mul, zpow_add]
    ac_rfl

@[simp, grind =]
theorem inertBaseChangeChar_apply {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* Sˣ) (ν : Multiplicative (Fin n → ℤ)) :
    inertBaseChangeChar n η χ ν =
      η ^ (Multiplicative.toAdd (coweightDegree n ν)) * χ (inertCoweightHom n ν) := by
  rfl

theorem inertBaseChangeChar_stdCoweight_lt {S : Type*} [CommMonoid S] {n : ℕ} (η : Sˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* Sˣ) (i : Fin n) (hi : i.1 < n / 2) :
    inertBaseChangeChar n η χ (stdCoweight n i) = η * χ (stdCoweight (n / 2) ⟨i.1, hi⟩) := by
  rw [inertBaseChangeChar_apply]
  have hdeg : Multiplicative.toAdd (coweightDegree n (stdCoweight n i)) = 1 := by
    rw [coweightDegree_toAdd]; simp [stdCoweight_toAdd_apply]
  have hhom : inertCoweightHom n (stdCoweight n i) = stdCoweight (n / 2) ⟨i.1, hi⟩ := by
    apply Multiplicative.toAdd.injective; ext j
    rw [inertCoweightHom_toAdd_apply, stdCoweight_toAdd_apply, stdCoweight_toAdd_apply,
      stdCoweight_toAdd_apply]
    have hne : (⟨n - 1 - j.1, by omega⟩ : Fin n) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [hne, ↓reduceIte, sub_zero]
    by_cases hji : j = ⟨i.1, hi⟩
    · subst hji; simp
    · have hne2 : (⟨j.1, by omega⟩ : Fin n) ≠ i := by
        intro h; apply hji; apply Fin.ext; exact congrArg (Fin.val (n := n)) h
      simp [hji, hne2]
  rw [hdeg, zpow_one, hhom]

theorem inertBaseChangeChar_stdCoweight_gt {S : Type*} [CommMonoid S] {n : ℕ} (η : Sˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* Sˣ) (i : Fin n) (hi : n - 1 - i.1 < n / 2) :
    inertBaseChangeChar n η χ (stdCoweight n i) =
      η * (χ (stdCoweight (n / 2) ⟨n - 1 - i.1, hi⟩))⁻¹ := by
  rw [inertBaseChangeChar_apply]
  have hdeg : Multiplicative.toAdd (coweightDegree n (stdCoweight n i)) = 1 := by
    rw [coweightDegree_toAdd]; simp [stdCoweight_toAdd_apply]
  have hhom : inertCoweightHom n (stdCoweight n i) =
      (stdCoweight (n / 2) ⟨n - 1 - i.1, hi⟩)⁻¹ := by
    apply Multiplicative.toAdd.injective; ext j
    rw [inertCoweightHom_toAdd_apply, toAdd_inv, Pi.neg_apply, stdCoweight_toAdd_apply,
      stdCoweight_toAdd_apply, stdCoweight_toAdd_apply]
    have hne : (⟨j.1, by omega⟩ : Fin n) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [hne, ↓reduceIte, zero_sub]
    by_cases hji : j = ⟨n - 1 - i.1, hi⟩
    · subst hji
      have hEq : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
      simp [hEq]
    · have hne2 : (⟨n - 1 - j.1, by omega⟩ : Fin n) ≠ i := by
        intro h; apply hji; apply Fin.ext
        have hv := congrArg Fin.val h
        have hjlt := j.2
        have hilt := i.2
        dsimp only at hv ⊢
        omega
      simp [hji, hne2]
  rw [hdeg, zpow_one, hhom, map_inv]

theorem inertBaseChangeChar_stdCoweight_mid {S : Type*} [CommMonoid S] {n : ℕ} (η : Sˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* Sˣ) (i : Fin n)
    (h1 : ¬ i.1 < n / 2) (h2 : ¬ n - 1 - i.1 < n / 2) :
    inertBaseChangeChar n η χ (stdCoweight n i) = η := by
  rw [inertBaseChangeChar_apply]
  have hdeg : Multiplicative.toAdd (coweightDegree n (stdCoweight n i)) = 1 := by
    rw [coweightDegree_toAdd]; simp [stdCoweight_toAdd_apply]
  have hhom : inertCoweightHom n (stdCoweight n i) = 1 := by
    apply Multiplicative.toAdd.injective; ext j
    rw [inertCoweightHom_toAdd_apply, toAdd_one, Pi.zero_apply, stdCoweight_toAdd_apply,
      stdCoweight_toAdd_apply]
    have hne1 : (⟨j.1, by omega⟩ : Fin n) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne2 : (⟨n - 1 - j.1, by omega⟩ : Fin n) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp [hne1, hne2]
  rw [hdeg, zpow_one, hhom, map_one, mul_one]

/-- **Inert local unramified base change** $\mathrm{BC}_v^{\mathrm{inert},\eta}$ on Satake
parameters from $U_n(F_v)$ to $\mathrm{GL}_n(E_v)$ ($\eta = 1$ for standard base change;
$\eta = -1$ for $\mu$-twisted base change). -/
noncomputable def inertBaseChangeSatake {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ) :
    UnitarySatakeParam n S → GLSatakeParam n S :=
  liftSatake
    (fun χ ↦ SatakeOrbit.mk (W := Equiv.Perm (Fin n))
      (inertBaseChangeChar n η χ))
    fun w χ ↦ by
      rw [SatakeOrbit.mk_eq_mk_iff]
      refine ⟨signedPermToGLPerm n w⁻¹, ?_⟩
      apply MonoidHom.ext; intro ν
      rw [HeckeCosetModule.wOrbitChar_apply, inertBaseChangeChar_apply,
        inertBaseChangeChar_apply, coweightDegree_perm_smul, HeckeCosetModule.wOrbitChar_apply]
      congr 2
      rw [signedPermToGLPerm_inv, inv_inv, inertCoweightHom_signedPermToGLPerm, ← mul_smul,
        inv_mul_cancel, one_smul]

@[simp, grind =]
theorem inertBaseChangeSatake_mk {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* Sˣ) :
    inertBaseChangeSatake n η (SatakeOrbit.mk (W := SignedPerm (n / 2)) χ) =
      SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (inertBaseChangeChar n η χ) :=
  liftSatake_mk _ _ χ

/-- Twisting the inert base change by `c` scales the twist parameter `η` to `c * η`. -/
theorem glSatakeTwist_inertBaseChangeSatake {S : Type*} [CommMonoid S] (n : ℕ) (c η : Sˣ)
    (s : UnitarySatakeParam n S) :
    glSatakeTwist c (inertBaseChangeSatake n η s) = inertBaseChangeSatake n (c * η) s := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  rw [inertBaseChangeSatake_mk, glSatakeTwist_mk, inertBaseChangeSatake_mk]
  congr 1; apply MonoidHom.ext; intro ν
  rw [charOfTuple_apply, inertBaseChangeChar_apply]
  have hmul : ∀ i : Fin n,
      (c * inertBaseChangeChar n η χ (stdCoweight n i)) ^ Multiplicative.toAdd ν i =
      c ^ Multiplicative.toAdd ν i *
        (inertBaseChangeChar n η χ (stdCoweight n i)) ^ Multiplicative.toAdd ν i := fun i ↦
    mul_zpow _ _ _
  simp_rw [hmul, Finset.prod_mul_distrib, ← char_apply_eq_prod]
  rw [inertBaseChangeChar_apply, ← mul_assoc, mul_zpow]
  congr 1
  rw [coweightDegree_toAdd]
  have hsum : ∀ (t : Finset (Fin n)),
      ∏ i ∈ t, c ^ Multiplicative.toAdd ν i = c ^ ∑ i ∈ t, Multiplicative.toAdd ν i := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
  rw [hsum]

/-- Dualizing the inert base change replaces `η` by `η⁻¹`. -/
theorem glSatakeDual_inertBaseChangeSatake {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ)
    (s : UnitarySatakeParam n S) :
    glSatakeDual (inertBaseChangeSatake n η s) = inertBaseChangeSatake n η⁻¹ s := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  rw [inertBaseChangeSatake_mk, glSatakeDual_mk, inertBaseChangeSatake_mk,
    SatakeOrbit.mk_eq_mk_iff]
  let wNeg : SignedPerm (n / 2) := ⟨1, fun _ ↦ true⟩
  refine ⟨signedPermToGLPerm n wNeg, ?_⟩
  apply MonoidHom.ext; intro ν
  rw [HeckeCosetModule.wOrbitChar_apply, MonoidHom.inv_apply, inertBaseChangeChar_apply,
    inertBaseChangeChar_apply, coweightDegree_perm_smul, mul_inv, inv_zpow]
  congr 1
  have hwNeg_inv : wNeg⁻¹ = wNeg := by
    rw [SignedPerm.inv_def]
    simp [wNeg]
  rw [← signedPermToGLPerm_inv, hwNeg_inv, inertCoweightHom_signedPermToGLPerm]
  have hneg : wNeg • inertCoweightHom n ν = (inertCoweightHom n ν)⁻¹ := by
    apply Multiplicative.toAdd.injective; ext j
    rw [signedPerm_smul_toAdd_apply]
    simp [wNeg]
  rw [hneg, map_inv, inv_inv]

/-- For $\eta^2 = 1$ (standard $\eta = 1$ and $\mu$-twisted $\eta = -1$), the inert base change
of every unramified $U_n(F_v)$ Satake parameter is self-dual. -/
theorem glSatakeDual_inertBaseChangeSatake_eq_self {S : Type*} [CommMonoid S] {n : ℕ} {η : Sˣ}
    (hη : η ^ 2 = 1) (s : UnitarySatakeParam n S) :
    glSatakeDual (inertBaseChangeSatake n η s) = inertBaseChangeSatake n η s := by
  rw [glSatakeDual_inertBaseChangeSatake]
  have hinv : η⁻¹ = η := inv_eq_of_mul_eq_one_left (by simpa [sq] using hη)
  rw [hinv]

/-- The ambient monoid-algebra homomorphism $R[\Lambda_n] \to R[\Lambda_{U_n}]$
sending $\nu \mapsto \eta^{\deg(\nu)} \cdot [\lambda_{U_n}(\nu)]$. -/
noncomputable def inertMonoidAlgTransfer {R : Type*} [CommSemiring R] (n : ℕ) (η : Rˣ) :
    MonoidAlgebra R (Multiplicative (Fin n → ℤ)) →ₐ[R]
      MonoidAlgebra R (Multiplicative (Fin (n / 2) → ℤ)) :=
  MonoidAlgebra.lift R (MonoidAlgebra R (Multiplicative (Fin (n / 2) → ℤ)))
    (Multiplicative (Fin n → ℤ))
    { toFun ν := MonoidAlgebra.single (inertCoweightHom n ν)
        (((η ^ Multiplicative.toAdd (coweightDegree n ν) : Rˣ) : R))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' ν₁ ν₂ := by
        rw [MonoidAlgebra.single_mul_single, map_mul, map_mul, toAdd_mul, zpow_add,
          Units.val_mul] }

/-- **Inert spherical Hecke base-change homomorphism**
$b_v^{\mathrm{inert},\eta} : R[\Lambda_n]^{S_n} \to_R R[\Lambda_{U_n}]^{W_{U_n}}$ dual to
`inertBaseChangeSatake`. -/
noncomputable def inertHeckeTransfer {R : Type*} [CommSemiring R] (n : ℕ) (η : Rˣ) :
    HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ)) →ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n / 2)) R
        (Multiplicative (Fin (n / 2) → ℤ)) :=
  AlgHom.codRestrict ((inertMonoidAlgTransfer n η).comp (Subalgebra.val _))
    (HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n / 2)) R
      (Multiplicative (Fin (n / 2) → ℤ)))
    fun p ↦ by
      rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr]
      intro w
      have hcomm :
          (MonoidAlgebra.domCongr R R
            (MulDistribMulAction.toMulEquiv (Multiplicative (Fin (n / 2) → ℤ)) w)).toAlgHom.comp
              (inertMonoidAlgTransfer n η) =
          (inertMonoidAlgTransfer n η).comp
            (MonoidAlgebra.domCongr R R
              (MulDistribMulAction.toMulEquiv (Multiplicative (Fin n → ℤ))
                (signedPermToGLPerm n w))).toAlgHom := by
        apply MonoidAlgebra.algHom_ext
        · intro ν
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, inertMonoidAlgTransfer,
            MonoidAlgebra.lift_single, one_smul, MonoidAlgebra.domCongr_single,
            MulDistribMulAction.toMulEquiv_apply, MonoidHom.coe_mk, OneHom.coe_mk,
            inertCoweightHom_signedPermToGLPerm, coweightDegree_perm_smul]
        · ext
      have hp := (HeckeCosetModule.mem_wInvariantSubalgebra_domCongr.mp p.2)
        (signedPermToGLPerm n w)
      have hval := AlgHom.congr_fun hcomm p.1
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hp] using hval

/-- **Exact inert Satake duality**: evaluating the base-changed $\mathrm{GL}_n(E_v)$ Satake
character on any spherical Hecke operator `p` equals evaluating the $U_n(F_v)$ Satake character
on `inertHeckeTransfer n η p`. -/
theorem satakeCharHom_inertBaseChangeSatake {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] (n : ℕ) (η : Rˣ) (s : UnitarySatakeParam n S)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R
      (Multiplicative (Fin n → ℤ))) :
    satakeCharHom R
        (inertBaseChangeSatake n (Units.map (algebraMap R S).toMonoidHom η) s) p =
      satakeCharHom R s (inertHeckeTransfer n η p) := by
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  rw [inertBaseChangeSatake_mk, satakeCharHom_mk,
    satakeCharHom_mk, HeckeCosetModule.wOrbitAlgHom_apply,
    HeckeCosetModule.wOrbitAlgHom_apply]
  have hcomp :
      (MonoidAlgebra.lift R S (Multiplicative (Fin (n / 2) → ℤ)) ((Units.coeHom S).comp χ)).comp
        (inertMonoidAlgTransfer n η) =
      MonoidAlgebra.lift R S (Multiplicative (Fin n → ℤ))
        ((Units.coeHom S).comp
          (inertBaseChangeChar n (Units.map (algebraMap R S).toMonoidHom η) χ)) := by
    apply MonoidAlgebra.algHom_ext
    · intro ν
      simp only [AlgHom.comp_apply, inertMonoidAlgTransfer, MonoidAlgebra.lift_single,
        MonoidHom.coe_mk, OneHom.coe_mk, one_smul]
      simp only [MonoidHom.comp_apply, Units.coeHom_apply,
        inertBaseChangeChar_apply, Units.val_mul, Algebra.smul_def]
      rw [← map_zpow (Units.map (algebraMap R S).toMonoidHom)]
      rfl
    · ext
  exact (AlgHom.congr_fun hcomp p.1).symm

/-- The unitary base-change inverse $L$-polynomial attached to a $U_n(F_v)$ Satake character
$\chi$ and twist scalar $c \in k^\times$. -/
noncomputable def unitaryBaseChangeInvLPolyOfChar {k : Type*} [CommRing k] (n : ℕ) (c : kˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* kˣ) : k[X] :=
  (∏ j : Fin (n / 2),
      (1 - C ((c * χ (stdCoweight (n / 2) j) : kˣ) : k) * X) *
      (1 - C ((c * (χ (stdCoweight (n / 2) j))⁻¹ : kˣ) : k) * X)) *
    (if Odd n then (1 - C (c : k) * X) else 1)

theorem unitaryBaseChangeInvLPolyOfChar_wOrbitChar {k : Type*} [CommRing k] (n : ℕ) (c : kˣ)
    (w : SignedPerm (n / 2)) (χ : Multiplicative (Fin (n / 2) → ℤ) →* kˣ) :
    unitaryBaseChangeInvLPolyOfChar n c (HeckeCosetModule.wOrbitChar w χ) =
      unitaryBaseChangeInvLPolyOfChar n c χ := by
  unfold unitaryBaseChangeInvLPolyOfChar
  congr 1
  have hterm : ∀ j : Fin (n / 2),
      (1 - C ((c * HeckeCosetModule.wOrbitChar w χ (stdCoweight (n / 2) j) : kˣ) : k) * X) *
        (1 - C ((c * (HeckeCosetModule.wOrbitChar w χ (stdCoweight (n / 2) j))⁻¹ : kˣ) : k) * X) =
      (1 - C ((c * χ (stdCoweight (n / 2) (w.perm⁻¹ j)) : kˣ) : k) * X) *
        (1 - C ((c * (χ (stdCoweight (n / 2) (w.perm⁻¹ j)))⁻¹ : kˣ) : k) * X) := by
    intro j
    have hw : w⁻¹ • stdCoweight (n / 2) j =
        stdCoweight (n / 2) (w.perm⁻¹ j) ^
          (if w.sign (w.perm⁻¹ j) then (-1 : ℤ) else 1) := by
      apply Multiplicative.toAdd.injective; ext i
      rw [signedPerm_smul_toAdd_apply, SignedPerm.inv_perm, SignedPerm.inv_sign, inv_inv,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, toAdd_zpow, Pi.smul_apply, smul_eq_mul,
        stdCoweight_toAdd_apply, stdCoweight_toAdd_apply]
      by_cases hi : i = w.perm⁻¹ j
      · subst hi; simp
      · have hne : w.perm i ≠ j := fun h ↦ hi (by rw [← h]; simp)
        have hi' : i ≠ w.perm.symm j := hi
        simp [hi', hne]
    rw [HeckeCosetModule.wOrbitChar_apply, hw, map_zpow]
    cases hs : w.sign (w.perm⁻¹ j)
    · simp
    · simp [mul_comm]
  simp_rw [hterm]
  exact Equiv.prod_comp w.perm⁻¹ fun j : Fin (n / 2) ↦
    (1 - C ((c * χ (stdCoweight (n / 2) j) : kˣ) : k) * X) *
      (1 - C ((c * (χ (stdCoweight (n / 2) j))⁻¹ : kˣ) : k) * X)

/-- The unitary base-change inverse $L$-polynomial descended to `UnitarySatakeParam n k`. -/
noncomputable def unitaryBaseChangeInvLPoly {k : Type*} [CommRing k] (n : ℕ) (c : kˣ) :
    UnitarySatakeParam n k → k[X] :=
  liftSatake (unitaryBaseChangeInvLPolyOfChar n c)
    (unitaryBaseChangeInvLPolyOfChar_wOrbitChar n c)

@[simp, grind =]
theorem unitaryBaseChangeInvLPoly_mk {k : Type*} [CommRing k] (n : ℕ) (c : kˣ)
    (χ : Multiplicative (Fin (n / 2) → ℤ) →* kˣ) :
    unitaryBaseChangeInvLPoly n c
        (SatakeOrbit.mk (W := SignedPerm (n / 2)) χ) =
      unitaryBaseChangeInvLPolyOfChar n c χ :=
  liftSatake_mk _ _ χ

/-- **Exact inert $L$-factor equality**: for any $U_n(F_v)$ Satake parameter $s$, twist $\eta$,
and unramified character scalar $c$,
$L^{-1}(X, \mathrm{BC}_v^{\mathrm{inert},\eta}(s) \otimes c) = L^{-1}(X, s, c \eta)$. -/
theorem inertBaseChange_invLPoly {k : Type*} [CommRing k] (n : ℕ) (η c : kˣ)
    (s : UnitarySatakeParam n k) :
    glSatakeInvLPoly (glSatakeTwist c (inertBaseChangeSatake n η s)) =
      unitaryBaseChangeInvLPoly n (c * η) s := by
  rw [glSatakeTwist_inertBaseChangeSatake]
  obtain ⟨χ, rfl⟩ := SatakeOrbit.surjective_mk s
  rw [inertBaseChangeSatake_mk, glSatakeInvLPoly_mk, satakeInvLPoly_def,
    unitaryBaseChangeInvLPoly_mk, unitaryBaseChangeInvLPolyOfChar]
  set d := c * η
  let f : Fin n → k[X] := fun i ↦
    1 - C ((inertBaseChangeChar n d χ (stdCoweight n i) : kˣ) : k) * X
  change ∏ i : Fin n, f i = _
  let S_lo : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
  let S_hi : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - 1 - i.1 < n / 2
  let S_mid : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ¬ (i.1 < n / 2) ∧ ¬ (n - 1 - i.1 < n / 2)
  have hdisj_lh : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hdisj_lhm : Disjoint (S_lo ∪ S_hi) S_mid := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S_lo, S_hi, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1 hi2
    tauto
  have huniv : S_lo ∪ S_hi ∪ S_mid = Finset.univ := by
    ext i
    simp only [S_lo, S_hi, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    tauto
  rw [← huniv, Finset.prod_union hdisj_lhm, Finset.prod_union hdisj_lh]
  have hlo : ∏ i ∈ S_lo, f i =
      ∏ j : Fin (n / 2), (1 - C ((d * χ (stdCoweight (n / 2) j) : kˣ) : k) * X) := by
    refine Finset.prod_bij (fun (i : Fin n) (hi : i ∈ S_lo) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := n / 2)) h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, by simp [S_lo, j.2], by ext; rfl⟩)
      fun i hi ↦ ?_
    have hi' : i.1 < n / 2 := (Finset.mem_filter.mp hi).2
    simp only [f, inertBaseChangeChar_stdCoweight_lt d χ i hi']
  have hhi : ∏ i ∈ S_hi, f i =
      ∏ j : Fin (n / 2), (1 - C ((d * (χ (stdCoweight (n / 2) j))⁻¹ : kˣ) : k) * X) := by
    refine Finset.prod_bij (fun (i : Fin n) (hi : i ∈ S_hi) ↦
      (⟨n - 1 - i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        ext; omega)
      (fun j _ ↦ ⟨⟨n - 1 - j.1, by omega⟩, by
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by ext; dsimp only; omega⟩)
      fun i hi ↦ ?_
    have hi' : n - 1 - i.1 < n / 2 := (Finset.mem_filter.mp hi).2
    simp only [f, inertBaseChangeChar_stdCoweight_gt d χ i hi']
  have hmid : ∏ i ∈ S_mid, f i = if Odd n then (1 - C (d : k) * X) else 1 := by
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]
      obtain ⟨m, rfl⟩ := hodd
      let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
      have hSm : S_mid = {mid} := by
        ext i
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, mid]
        omega
      rw [hSm, Finset.prod_singleton]
      have h1 : ¬ (mid.1 < (2 * m + 1) / 2) := by simp [mid]; omega
      have h2 : ¬ (2 * m + 1 - 1 - mid.1 < (2 * m + 1) / 2) := by simp [mid]; omega
      simp only [f, inertBaseChangeChar_stdCoweight_mid d χ mid h1 h2]
    · simp only [hodd, ↓reduceIte]
      have hSm : S_mid = ∅ := by
        ext i
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro ⟨h1, h2⟩
        obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
        omega
      rw [hSm, Finset.prod_empty]
  rw [hlo, hhi, hmid, ← Finset.prod_mul_distrib]

end InertBaseChange

end ConjugateSelfDualBaseChange
