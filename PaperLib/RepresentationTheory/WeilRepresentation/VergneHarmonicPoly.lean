module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pluriharmonic Fock Polynomials for Compact-Hermitian Unitary Dual Pairs

This module formalizes foundational Fock-space polynomial calculus motivated by the
Kashiwara--Vergne (1978) and Howe (1989) theory for $(\mathrm{U}(m), \mathrm{U}(r, s))$:
guarded arithmetic and unit inversions, bimodule matrix coordinates, bigraded Fock polynomials
and mixed Laplacians, left $\mathrm{GL}_m(\mathbb{C})$ contragredient equivariance and right
$\mathrm{U}(r) \times \mathrm{U}(s)$ stability, bi-degree $(1, 1)$ Fischer harmonic projection,
admissible weight pairs and the algebraic Type $A_{m - 1}$ Weyl dimension formula, pluriharmonic
determinantal minor products with diagonal-torus weight eigenvalues and linear independence,
sharpness counterexamples, and closed ground realizations.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.VergneHarmonicPoly

open Matrix
open Finset (mem_univ prod_congr prod_eq_one prod_eq_single prod_mul_distrib prod_ne_zero_iff
  sum_add_distrib sum_comm sum_congr sum_eq_single sum_eq_zero sum_eq_zero_iff_of_nonneg
  sum_sub_distrib mul_sum sum_mul smul_sum)
open MvPolynomial (C X aeval pderiv weightedHomogeneousSubmodule isWeightedHomogeneous_X
  isWeightedHomogeneous_one mem_weightedHomogeneousSubmodule constantCoeff algebraMap_eq pderiv_mul
  pderiv_X pderiv_X_of_ne pderiv_X_self pderiv_C pderiv_C_mul pderiv_one pderiv_comm aeval_X
  aeval_C exists_coeff_ne_zero coeff_pderiv C_mul C_1 monomial_zero')
open Nat (le_add_right le_add_left le_succ succ_le_of_lt lt_succ_iff not_succ_le_zero
  le_of_succ_le_succ eq_zero_of_not_pos exists_eq_add_of_le one_le_iff_ne_zero)

/-! ### Section 1: Guarded Arithmetic, Units Inversion, and Bimodule Matrix Coordinates -/
/-- Guarded natural subtraction `a - b` carrying an explicit order proof `h : b ≤ a`. -/
def subGuard (a b : ℕ) (h : b ≤ a) : ℕ :=
  match a, b, h with
  | a, 0, _ => a
  | 0, b + 1, h₀ => False.elim (not_succ_le_zero b h₀)
  | a + 1, b + 1, h₁ => subGuard a b (le_of_succ_le_succ h₁)
/-- Subtracting zero on the right via `subGuard` returns the left operand. -/
@[scoped simp] theorem subGuard_zero_right (a : ℕ) (h : 0 ≤ a) : subGuard a 0 h = a :=
  match a, h with | 0, _ => rfl | _ + 1, _ => rfl
/-- Exact additive cancellation `b + subGuard a b h = a` for `h : b ≤ a`. -/
theorem add_subGuard_cancel (a b : ℕ) (h : b ≤ a) : b + subGuard a b h = a := by
  induction b generalizing a with
  | zero => rw [zero_add, subGuard_zero_right]
  | succ b ih =>
    cases a with
    | zero => exact False.elim (not_succ_le_zero b h)
    | succ a =>
      change (b + 1) + subGuard a b (le_of_succ_le_succ h) = a + 1
      rw [Nat.succ_add, ih a (le_of_succ_le_succ h)]
/-- Proof irrelevance of `subGuard` with respect to `b ≤ a`. -/
theorem subGuard_irrel (a b : ℕ) (h₁ h₂ : b ≤ a) : subGuard a b h₁ = subGuard a b h₂ :=
    add_left_cancel ((add_subGuard_cancel a b h₁).trans (add_subGuard_cancel a b h₂).symm)
/-- Guarded subtraction of a natural number from itself vanishes. -/
@[scoped simp] theorem subGuard_self (a : ℕ) (h : a ≤ a) : subGuard a a h = 0 := add_left_cancel
    (by rw [add_subGuard_cancel, add_zero])
/-- Guarded subtraction cancels addition on the right: `(a + b) - b = a`. -/
theorem subGuard_add_cancel (a b : ℕ) (h : b ≤ a + b) : subGuard (a + b) b h = a := add_left_cancel
    (by rw [add_subGuard_cancel, add_comm])
/-- Guarded subtraction of `1` from `n + 1` recovers `n`. -/
@[scoped simp] theorem subGuard_succ_one (n : ℕ) (h : 1 ≤ n + 1) : subGuard (n + 1) 1 h = n :=
    subGuard_add_cancel n 1 h
/-- Determinant-guarded matrix inverse computed inside `(Matrix (Fin m) (Fin m) R)ˣ`. -/
noncomputable def matInvGuard {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R) (hA :
    IsUnit A.det) : Matrix (Fin m) (Fin m) R := (((isUnit_iff_isUnit_det A).mpr hA).unit⁻¹ :
    (Matrix (Fin m) (Fin m) R)ˣ)
/-- Right inverse law `A * matInvGuard A hA = 1`. -/
@[scoped simp] theorem mul_matInvGuard {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m)
    R) (hA : IsUnit A.det) : A * matInvGuard A hA = 1 := ((isUnit_iff_isUnit_det A).mpr
    hA).mul_val_inv
/-- Left inverse law `matInvGuard A hA * A = 1`. -/
@[scoped simp] theorem matInvGuard_mul {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m)
    R) (hA : IsUnit A.det) : matInvGuard A hA * A = 1 := ((isUnit_iff_isUnit_det A).mpr
    hA).val_inv_mul
/-- Uniqueness criterion identifying `matInvGuard A hA` from `A * B = 1`. -/
theorem matInvGuard_eq_of_mul_eq_one {m : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin m) (Fin m)
    R) (hA : IsUnit A.det) (hAB : A * B = 1) : matInvGuard A hA = B := by
  rw [← Matrix.mul_one (matInvGuard A hA), ← hAB, ← Matrix.mul_assoc, matInvGuard_mul,
    Matrix.one_mul]
/-- Conjugate transposition preserves unit determinants over `ℂ`. -/
theorem isUnit_det_conjTranspose {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det) :
    IsUnit (gᴴ).det := det_conjTranspose g ▸ hg.star
/-- Nonzero-guarded division `num * den⁻¹` in a field `K` via `Kˣ`. -/
noncomputable def fieldDivGuard {K : Type*} [Field K] (num den : K) (hden : den ≠ 0) : K := num *
    (((IsUnit.mk0 den hden).unit⁻¹ : Kˣ) : K)
/-- Right cancellation `(num / den) * den = num` for `fieldDivGuard`. -/
@[scoped simp] theorem fieldDivGuard_mul_cancel {K : Type*} [Field K] (num den : K) (hden : den ≠
    0) : fieldDivGuard num den hden * den = num := by rw [fieldDivGuard, mul_assoc, (IsUnit.mk0 den
    hden).val_inv_mul, mul_one]
/-- Doubling a guarded half over a characteristic-zero field recovers `x`. -/
theorem half_add_half_charZero {K : Type*} [Field K] [CharZero K] (x : K) : fieldDivGuard x 2
    two_ne_zero + fieldDivGuard x 2 two_ne_zero = x := by
  have hmul : fieldDivGuard x 2 two_ne_zero + fieldDivGuard x 2 two_ne_zero =
      fieldDivGuard x 2 two_ne_zero * 2 := by ring
  rw [hmul, fieldDivGuard_mul_cancel]
/-- Nonzero-guarded integer power `z ^ n` in a field `K` via `Kˣ`. -/
noncomputable def zpowGuard {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (n : ℤ) : K := (((IsUnit.mk0
    z hz).unit ^ n : Kˣ) : K)
/-- Zero exponent in `zpowGuard` evaluates to `1`. -/
@[scoped simp] theorem zpowGuard_zero {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    zpowGuard z hz 0 = 1 := by simp [zpowGuard]
/-- Natural-number exponents in `zpowGuard` agree with `z ^ k`. -/
@[scoped simp] theorem zpowGuard_natCast {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (k : ℕ) :
    zpowGuard z hz (k : ℤ) = z ^ k := by simp [zpowGuard, zpow_natCast]
/-- Addition of integer exponents in `zpowGuard` factors into multiplication. -/
theorem zpowGuard_add {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (a b : ℤ) :
    zpowGuard z hz (a + b) = zpowGuard z hz a * zpowGuard z hz b := by simp [zpowGuard, zpow_add]
/-- Injectivity of `n ↦ 2^n` via `zpowGuard` over any characteristic-zero field. -/
theorem zpowGuard_two_injective {K : Type*} [Field K] [CharZero K] {a b : ℤ} (hab : zpowGuard (2 :
    K) two_ne_zero a = zpowGuard (2 : K) two_ne_zero b) : a = b := by
  have helper : ∀ {x y : ℤ}, x < y → zpowGuard (2 : K) two_ne_zero x ≠ zpowGuard (2 : K)
    two_ne_zero y := by
    intro x y hxy heq
    obtain ⟨k, hk⟩ := Int.le.dest (Int.add_one_le_iff.mpr hxy)
    have hy : y = x + ((k + 1 : ℕ) : ℤ) := by omega
    rw [hy, zpowGuard_add, zpowGuard_natCast] at heq
    have hinv : zpowGuard (2 : K) two_ne_zero (-x) * zpowGuard (2 : K) two_ne_zero x = 1 := by rw
      [← zpowGuard_add, neg_add_cancel, zpowGuard_zero]
    have hone : (1 : K) = (2 : K) ^ (k + 1) := by
      have hmul := congr_arg (zpowGuard (2 : K) two_ne_zero (-x) * ·) heq
      rw [← mul_assoc, hinv, one_mul] at hmul
      exact hmul
    have hinj : (1 : ℕ) = 2 ^ (k + 1) :=
      Nat.cast_injective (by simpa using hone : ((1 : ℕ) : K) = _)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim (helper hlt hab)
  · rfl
  · exact False.elim (helper hgt hab.symm)
/-- Matrix coordinate pair $(Z, W) \in M_{m, r}(\mathbb{C}) \times M_{m, s}(\mathbb{C})$. -/
structure BimodulePair (m r s : ℕ) where
  /-- Positive-signature holomorphic $m \times r$ complex matrix block $Z$. -/
  holoMat : Matrix (Fin m) (Fin r) ℂ
  /-- Negative-signature contragredient $m \times s$ complex matrix block $W$. -/
  antiMat : Matrix (Fin m) (Fin s) ℂ
/-- Extensionality for `BimodulePair m r s`. -/
theorem bimodulePair_ext {m r s : ℕ} {B₁ B₂ : BimodulePair m r s}
    (hZ : B₁.holoMat = B₂.holoMat) (hW : B₁.antiMat = B₂.antiMat) : B₁ = B₂ :=
  match B₁, B₂, hZ, hW with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- First closed ground coordinate pair at signature $(m, r, s) = (2, 2, 2)$. -/
def groundPairTwo : BimodulePair 2 2 2 := ⟨Matrix.of fun i a => ((i.val + 1 : ℕ) : ℂ) + Complex.I *
    ((a.val + 2 : ℕ) : ℂ), Matrix.of fun i b => ((2 * i.val + 3 : ℕ) : ℂ) - Complex.I * ((b.val + 1
    : ℕ) : ℂ)⟩
/-- Second closed ground coordinate pair at signature $(m, r, s) = (3, 2, 2)$. -/
def groundPairThree : BimodulePair 3 2 2 := ⟨Matrix.of fun i a => ((i.val + 2 * a.val + 1 : ℕ) : ℂ)
    + Complex.I * ((i.val + 1 : ℕ) : ℂ), Matrix.of fun i b => ((3 * i.val + b.val + 2 : ℕ) : ℂ) -
    Complex.I * ((2 * b.val + 1 : ℕ) : ℂ)⟩
/-- Hermitian mixed Gram matrix $Z^{\mathrm{H}} W \in M_{r, s}(\mathbb{C})$. -/
def hermitianGram {m r s : ℕ} (B : BimodulePair m r s) : Matrix (Fin r) (Fin s) ℂ := (B.holoMat)ᴴ *
    B.antiMat
/-- Complex-bilinear contraction $Z^{\mathsf{T}} W \in M_{r, s}(\mathbb{C})$. -/
def bilinearPair {m r s : ℕ} (B : BimodulePair m r s) : Matrix (Fin r) (Fin s) ℂ := (B.holoMat)ᵀ *
    B.antiMat
/-- Left contragredient $\mathrm{GL}_m(\mathbb{C})$ action $(g Z, (g^{\mathrm{H}})^{-1} W)$. -/
noncomputable def glLeftPoint {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det) (B :
    BimodulePair m r s) : BimodulePair m r s := ⟨g * B.holoMat, matInvGuard (gᴴ)
    (isUnit_det_conjTranspose g hg) * B.antiMat⟩
/-- Right $\mathrm{U}(r) \times \mathrm{U}(s)$ action $(Z u, W v)$ on `BimodulePair m r s`. -/
def unitaryRightPoint {m r s : ℕ} (u : unitaryGroup (Fin r) ℂ) (v : unitaryGroup (Fin s) ℂ) (B :
    BimodulePair m r s) : BimodulePair m r s := ⟨B.holoMat * u.1, B.antiMat * v.1⟩
/-- Invariance of `hermitianGram` under `glLeftPoint`. -/
theorem hermitianGram_glLeftPoint {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det) (B
    : BimodulePair m r s) : hermitianGram (glLeftPoint g hg B) = hermitianGram B := by
  unfold hermitianGram glLeftPoint
  dsimp only
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gᴴ) (matInvGuard (gᴴ)
    (isUnit_det_conjTranspose g hg)) B.antiMat, mul_matInvGuard, Matrix.one_mul]
/-- On $u \in \mathrm{U}(m)$, `glLeftPoint` simplifies to $(u Z, u W)$. -/
theorem glLeftPoint_unitary_eq {m r s : ℕ} (u : unitaryGroup (Fin m) ℂ) (hu : IsUnit u.1.det) (B :
    BimodulePair m r s) : glLeftPoint u.1 hu B = { holoMat := u.1 * B.holoMat, antiMat := u.1 *
    B.antiMat } := by
  have hmul : (u.1)ᴴ * u.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using
    (mem_unitaryGroup_iff'.mp u.2)
  have hinv := matInvGuard_eq_of_mul_eq_one ((u.1)ᴴ) u.1 (isUnit_det_conjTranspose u.1 hu) hmul
  unfold glLeftPoint
  rw [hinv]
/-- Right $\mathrm{U}(r) \times \mathrm{U}(s)$ covariance of `hermitianGram`. -/
theorem hermitianGram_unitaryRightPoint {m r s : ℕ} (u : unitaryGroup (Fin r) ℂ) (v : unitaryGroup
    (Fin s) ℂ) (B : BimodulePair m r s) : hermitianGram (unitaryRightPoint u v B) = (u.1)ᴴ *
    hermitianGram B * v.1 := by simp only [hermitianGram, unitaryRightPoint, conjTranspose_mul,
    Matrix.mul_assoc]
/-- Commutativity of `glLeftPoint` and `unitaryRightPoint` on `BimodulePair m r s`. -/
theorem glLeftPoint_right_comm {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det) (u :
    unitaryGroup (Fin r) ℂ) (v : unitaryGroup (Fin s) ℂ) (B : BimodulePair m r s) : glLeftPoint g
    hg (unitaryRightPoint u v B) = unitaryRightPoint u v (glLeftPoint g hg B) := bimodulePair_ext
    (Matrix.mul_assoc g B.holoMat u.1).symm (Matrix.mul_assoc (matInvGuard (gᴴ)
    (isUnit_det_conjTranspose g hg)) B.antiMat v.1).symm
/-! ### Section 2: Bigraded Fock Polynomials, Mixed Laplacians, and Pluriharmonic Subspace -/
/-- Holomorphic coordinate generator $z_{i, a}$ in $\mathbb{C}[M_{m, r} \times M_{m, s}]$. -/
noncomputable def holoVar (m r s : ℕ) (i : Fin m) (a : Fin r) : MvPolynomial (Fin m × (Fin r ⊕ Fin
    s)) ℂ := X (i, Sum.inl a)
/-- Antiholomorphic coordinate generator $w_{i, b}$ in $\mathbb{C}[M_{m, r} \times M_{m, s}]$. -/
noncomputable def antiVar (m r s : ℕ) (i : Fin m) (b : Fin s) : MvPolynomial (Fin m × (Fin r ⊕ Fin
    s)) ℂ := X (i, Sum.inr b)
/-- Algebraic evaluation homomorphism on a coordinate pair $B$. -/
noncomputable def evalBimodule {m r s : ℕ} (B : BimodulePair m r s) : MvPolynomial (Fin m × (Fin r
    ⊕ Fin s)) ℂ →ₐ[ℂ] ℂ := aeval fun idx => Sum.elim (B.holoMat idx.1) (B.antiMat idx.1) idx.2
/-- Evaluating `holoVar m r s i a` at `B` extracts `B.holoMat i a`. -/
@[scoped simp] theorem evalBimodule_holoVar {m r s : ℕ} (B : BimodulePair m r s) (i : Fin m) (a :
    Fin r) : evalBimodule B (holoVar m r s i a) = B.holoMat i a := by simp [evalBimodule, holoVar]
/-- Evaluating `antiVar m r s i b` at `B` extracts `B.antiMat i b`. -/
@[scoped simp] theorem evalBimodule_antiVar {m r s : ℕ} (B : BimodulePair m r s) (i : Fin m) (b :
    Fin s) : evalBimodule B (antiVar m r s i b) = B.antiMat i b := by simp [evalBimodule, antiVar]
/-- Bi-degree weight sending $z_{i, a} \mapsto (1, 0)$ and $w_{i, b} \mapsto (0, 1)$. -/
def bidegWeight (m r s : ℕ) : (Fin m × (Fin r ⊕ Fin s)) → ℕ × ℕ :=
  fun idx => match idx.2 with | Sum.inl _ => (1, 0) | Sum.inr _ => (0, 1)
/-- Sum of a holomorphic variable weight and an antiholomorphic variable weight is `(1, 1)`. -/
theorem bidegWeight_inl_add_inr (m r s : ℕ) (i j : Fin m) (a : Fin r) (b : Fin s) : bidegWeight m r
    s (i, Sum.inl a) + bidegWeight m r s (j, Sum.inr b) = (1, 1) := rfl
/-- Bigraded homogeneous submodule $\mathcal{P}_{p, q}$ of bi-degree $(p, q)$. -/
noncomputable def bidegSubmodule (m r s p q : ℕ) : Submodule ℂ (MvPolynomial (Fin m × (Fin r ⊕ Fin
    s)) ℂ) := weightedHomogeneousSubmodule ℂ (bidegWeight m r s) (p, q)
/-- Every holomorphic variable $z_{i, a}$ has bi-degree $(1, 0)$. -/
theorem holoVar_mem_bideg (m r s : ℕ) (i : Fin m) (a : Fin r) : holoVar m r s i a ∈ bidegSubmodule
    m r s 1 0 := isWeightedHomogeneous_X ℂ (bidegWeight m r s) (i, Sum.inl a)
/-- Every antiholomorphic variable $w_{i, b}$ has bi-degree $(0, 1)$. -/
theorem antiVar_mem_bideg (m r s : ℕ) (i : Fin m) (b : Fin s) : antiVar m r s i b ∈ bidegSubmodule
    m r s 0 1 := isWeightedHomogeneous_X ℂ (bidegWeight m r s) (i, Sum.inr b)
/-- Products of bi-homogeneous polynomials add their bi-degrees. -/
theorem bidegSubmodule_mul {m r s p₁ q₁ p₂ q₂ : ℕ} {P Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ}
    (hP : P ∈ bidegSubmodule m r s p₁ q₁) (hQ : Q ∈ bidegSubmodule m r s p₂ q₂) : P * Q ∈
    bidegSubmodule m r s (p₁ + p₂) (q₁ + q₂) := hP.mul hQ
/-- Distinct bi-degree submodules intersect trivially. -/
theorem bidegSubmodule_inf_eq_bot {m r s p₁ q₁ p₂ q₂ : ℕ} (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    bidegSubmodule m r s p₁ q₁ ⊓ bidegSubmodule m r s p₂ q₂ = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [Submodule.mem_bot]
  by_contra hP0
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hP0
  exact hne ((hP.1 hd).symm.trans (hP.2 hd))
/-- Every polynomial of bi-degree $(0, 0)$ is a scalar constant `C (P.coeff 0)`. -/
theorem eq_C_of_mem_bideg_zero {m r s : ℕ} {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈
    bidegSubmodule m r s 0 0) : P = C (P.coeff 0) := by
  rw [bidegSubmodule, mem_weightedHomogeneousSubmodule] at hP
  rw [← monomial_zero']
  refine hP.eq_monomial_of_unique_weight fun d hd => ?_
  ext idx
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hnz
  have hmem : idx ∈ d.support := Finsupp.mem_support_iff.mpr hnz
  rw [Finsupp.weight_apply, Finsupp.sum] at hd
  cases hidx : idx.2 with
  | inl a =>
    have hfst := congr_arg Prod.fst hd
    rw [Prod.fst_sum] at hfst
    have h0 := (sum_eq_zero_iff_of_nonneg (fun u _ => Nat.zero_le _)).mp hfst idx hmem
    exact hnz (by simpa [bidegWeight, hidx] using h0)
  | inr b =>
    have hsnd := congr_arg Prod.snd hd
    rw [Prod.snd_sum] at hsnd
    have h0 := (sum_eq_zero_iff_of_nonneg (fun u _ => Nat.zero_le _)).mp hsnd idx hmem
    exact hnz (by simpa [bidegWeight, hidx] using h0)
/-- Mixed Laplacian $\Delta_{a, b} = \sum_i \partial_{z_{i, a}} \partial_{w_{i, b}}$. -/
noncomputable def mixedLaplacian (m r s : ℕ) (a : Fin r) (b : Fin s) : MvPolynomial (Fin m × (Fin r
    ⊕ Fin s)) ℂ →ₗ[ℂ] MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := ∑ i : Fin m, ((pderiv (i, Sum.inl
    a)).toLinearMap).comp (pderiv (i, Sum.inr b)).toLinearMap
/-- Pointwise sum expansion of `mixedLaplacian m r s a b P`. -/
@[scoped simp] theorem mixedLaplacian_apply (m r s : ℕ) (a : Fin r) (b : Fin s) (P : MvPolynomial
    (Fin m × (Fin r ⊕ Fin s)) ℂ) : mixedLaplacian m r s a b P = ∑ i : Fin m, pderiv (i, Sum.inl a)
    (pderiv (i, Sum.inr b) P) := by simp [mixedLaplacian]
/-- Mixed Laplacians annihilate scalar constants `C c`. -/
@[scoped simp] theorem mixedLaplacian_C (m r s : ℕ) (a : Fin r) (b : Fin s) (c : ℂ) :
    mixedLaplacian m r s a b (C c) = 0 := by simp [mixedLaplacian_apply]
/-- Mixed Laplacians annihilate `1`. -/
@[scoped simp] theorem mixedLaplacian_one (m r s : ℕ) (a : Fin r) (b : Fin s) :
    mixedLaplacian m r s a b 1 = 0 := by rw [← C_1, mixedLaplacian_C]
/-- Pairwise commutativity $[\Delta_{a, b}, \Delta_{a', b'}] = 0$ of all mixed Laplacians. -/
theorem mixedLaplacian_comm (m r s : ℕ) (a a' : Fin r) (b b' : Fin s) : (mixedLaplacian m r s a
    b).comp (mixedLaplacian m r s a' b') = (mixedLaplacian m r s a' b').comp (mixedLaplacian m r s
    a b) := by
  refine LinearMap.ext fun P => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mixedLaplacian_apply, mixedLaplacian_apply,
    mixedLaplacian_apply, mixedLaplacian_apply]
  have hL : (∑ i : Fin m, pderiv (i, Sum.inl a) (pderiv (i, Sum.inr b)
      (∑ j : Fin m, pderiv (j, Sum.inl a') (pderiv (j, Sum.inr b') P)))) =
      ∑ i : Fin m, ∑ j : Fin m, pderiv (i, Sum.inl a)
        (pderiv (i, Sum.inr b)
          (pderiv (j, Sum.inl a') (pderiv (j, Sum.inr b') P))) :=
    sum_congr rfl fun i _ => by rw [map_sum, map_sum]
  have hR : (∑ j : Fin m, pderiv (j, Sum.inl a') (pderiv (j, Sum.inr b')
      (∑ i : Fin m, pderiv (i, Sum.inl a) (pderiv (i, Sum.inr b) P)))) =
      ∑ j : Fin m, ∑ i : Fin m, pderiv (j, Sum.inl a')
        (pderiv (j, Sum.inr b')
          (pderiv (i, Sum.inl a) (pderiv (i, Sum.inr b) P))) :=
    sum_congr rfl fun j _ => by rw [map_sum, map_sum]
  rw [hL, hR, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [pderiv_comm (i, Sum.inr b) (j, Sum.inl a'), pderiv_comm (i, Sum.inr b) (j, Sum.inr b'),
    pderiv_comm (i, Sum.inl a) (j, Sum.inl a'), pderiv_comm (i, Sum.inl a) (j, Sum.inr b')]
/-- Guarded $(p - 1, q - 1)$ bi-degree drop of `mixedLaplacian` when $1 \le p$ and $1 \le q$. -/
theorem mixedLaplacian_bideg_drop {m r s p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (a : Fin r) (b : Fin s)
    {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ bidegSubmodule m r s p q) :
    mixedLaplacian m r s a b P ∈ bidegSubmodule m r s (subGuard p 1 hp) (subGuard q 1 hq) := by
  rw [mixedLaplacian_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [bidegSubmodule, mem_weightedHomogeneousSubmodule] at hP ⊢
  intro d hd
  rw [coeff_pderiv] at hd
  have h1 := left_ne_zero_of_mul hd
  rw [coeff_pderiv] at h1
  have hw := hP (left_ne_zero_of_mul h1)
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, one_smul] at hw
  have hw1 : (Finsupp.weight (bidegWeight m r s) d).1 + 1 = p := by
    simpa [bidegWeight] using congr_arg Prod.fst hw
  have hw2 : (Finsupp.weight (bidegWeight m r s) d).2 + 1 = q := by
    simpa [bidegWeight] using congr_arg Prod.snd hw
  ext
  · simpa [hw1] using (subGuard_add_cancel (Finsupp.weight (bidegWeight m r s) d).1 1
      (by omega)).symm
  · simpa [hw2] using (subGuard_add_cancel (Finsupp.weight (bidegWeight m r s) d).2 1
      (by omega)).symm
private theorem pderiv_eq_zero_of_bideg {m r s p q : ℕ} (v : Fin m × (Fin r ⊕ Fin s)) {P :
    MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ bidegSubmodule m r s p q) (hv : (q = 0 ∧
    (bidegWeight m r s v).2 = 1) ∨ (p = 0 ∧ (bidegWeight m r s v).1 = 1)) : pderiv v P = 0 := by
  rw [bidegSubmodule, mem_weightedHomogeneousSubmodule] at hP
  by_contra hne
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hne
  rw [coeff_pderiv] at hd
  have hw := hP (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  rcases hv with ⟨hq0, hv2⟩ | ⟨hp0, hv1⟩
  · have h2 := congr_arg Prod.snd hw
    simp [hq0, hv2] at h2
  · have h1 := congr_arg Prod.fst hw
    simp [hp0, hv1] at h1
/-- Pure holomorphic polynomials of bi-degree $(p, 0)$ are killed by every mixed Laplacian. -/
theorem mixedLaplacian_pure_holo_eq_zero {m r s p : ℕ} (a : Fin r) (b : Fin s) {P : MvPolynomial
    (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ bidegSubmodule m r s p 0) : mixedLaplacian m r s a b P =
    0 := by
  rw [mixedLaplacian_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [pderiv_eq_zero_of_bideg (i, Sum.inr b) hP (Or.inl ⟨rfl, rfl⟩), map_zero]
/-- Pure antiholomorphic polynomials of bi-degree $(0, q)$ are killed by every mixed Laplacian. -/
theorem mixedLaplacian_pure_anti_eq_zero {m r s q : ℕ} (a : Fin r) (b : Fin s) {P : MvPolynomial
    (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ bidegSubmodule m r s 0 q) : mixedLaplacian m r s a b P =
    0 := by
  rw [mixedLaplacian_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [pderiv_comm, pderiv_eq_zero_of_bideg (i, Sum.inl a) hP (Or.inr ⟨rfl, rfl⟩), map_zero]
private theorem mixedLaplacian_pair_var {m r s : ℕ} (i₁ i₂ : Fin m) (a a' : Fin r) (b b' : Fin s) :
    mixedLaplacian m r s a b (holoVar m r s i₁ a' * antiVar m r s i₂ b') = if i₁ = i₂ ∧ a' = a ∧ b'
    = b then 1 else 0 := by
  rw [mixedLaplacian_apply, sum_eq_single i₂
    (fun i _ hii₂ => by
      rw [holoVar, antiVar, pderiv_mul, pderiv_X_of_ne (fun h => Sum.inl_ne_inr (Prod.mk.inj h).2),
        pderiv_X_of_ne (fun h => hii₂ (Prod.mk.inj h).1.symm), zero_mul, mul_zero, add_zero,
        map_zero])
    (fun hi₂ => False.elim (hi₂ (mem_univ i₂))),
    holoVar, antiVar, pderiv_mul,
    pderiv_X_of_ne (fun h => Sum.inl_ne_inr (Prod.mk.inj h).2), zero_mul, zero_add]
  by_cases hb : b' = b
  · subst hb
    rw [pderiv_X_self, mul_one]
    by_cases hi : i₁ = i₂
    · subst hi
      exact if ha : a' = a then by simp [ha]
        else by simp [ha, pderiv_X_of_ne (fun h => ha (Sum.inl.inj (Prod.mk.inj h).2))]
    · simp [hi, pderiv_X_of_ne (fun h => hi (Prod.mk.inj h).1)]
  · simp [hb, pderiv_X_of_ne (fun h => hb (Sum.inr.inj (Prod.mk.inj h).2))]
/-- Non-scalarness of `mixedLaplacian` for $m \ge 1$. -/
theorem mixedLaplacian_nonscalar {m r s : ℕ} (hm : 1 ≤ m) (a : Fin r) (b : Fin s) (c : ℂ) : ∃ P :
    MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ, mixedLaplacian m r s a b P ≠ c • P := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨holoVar m r s ⟨0, hm⟩ a * antiVar m r s ⟨0, hm⟩ b, ?_⟩
    rw [zero_smul, mixedLaplacian_pair_var]
    simp
  · refine ⟨1, ?_⟩
    rw [mixedLaplacian_one]
    intro h0
    have hcoeff := congr_arg constantCoeff h0
    simp at hcoeff
    exact hc hcoeff.symm
/-- Pluriharmonic submodule $\mathcal{H}_{m; r, s} = \bigcap_{a, b} \ker \Delta_{a, b}$. -/
noncomputable def pluriharmonicSubmodule (m r s : ℕ) : Submodule ℂ (MvPolynomial (Fin m × (Fin r ⊕
    Fin s)) ℂ) := ⨅ a : Fin r, ⨅ b : Fin s, LinearMap.ker (mixedLaplacian m r s a b)
/-- Predicate asserting that $P \in \mathbb{C}[M_{m, r} \times M_{m, s}]$ is pluriharmonic. -/
def IsPluriharmonic (m r s : ℕ) (P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ) : Prop := P ∈
    pluriharmonicSubmodule m r s
/-- Membership characterization for `pluriharmonicSubmodule`. -/
theorem mem_pluriharmonicSubmodule_iff {m r s : ℕ} {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} :
    P ∈ pluriharmonicSubmodule m r s ↔ ∀ (a : Fin r) (b : Fin s), mixedLaplacian m r s a b P = 0 :=
    by simp [pluriharmonicSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
/-- Pure holomorphic polynomials of bi-degree $(p, 0)$ lie inside `pluriharmonicSubmodule`. -/
theorem bideg_holo_le_pluriharmonic (m r s p : ℕ) : bidegSubmodule m r s p 0 ≤
    pluriharmonicSubmodule m r s := fun _ hP => mem_pluriharmonicSubmodule_iff.mpr fun a b =>
    mixedLaplacian_pure_holo_eq_zero a b hP
/-- Pure antiholomorphic polynomials of bi-degree $(0, q)$ lie inside `pluriharmonicSubmodule`. -/
theorem bideg_anti_le_pluriharmonic (m r s q : ℕ) : bidegSubmodule m r s 0 q ≤
    pluriharmonicSubmodule m r s := fun _ hP => mem_pluriharmonicSubmodule_iff.mpr fun a b =>
    mixedLaplacian_pure_anti_eq_zero a b hP
/-- Every holomorphic coordinate generator $z_{i, a}$ belongs to `pluriharmonicSubmodule`. -/
theorem holoVar_mem_pluriharmonic (m r s : ℕ) (i : Fin m) (a : Fin r) : holoVar m r s i a ∈
    pluriharmonicSubmodule m r s := bideg_holo_le_pluriharmonic m r s 1 (holoVar_mem_bideg m r s i
    a)
/-- Every antiholomorphic coordinate generator $w_{i, b}$ belongs to `pluriharmonicSubmodule`. -/
theorem antiVar_mem_pluriharmonic (m r s : ℕ) (i : Fin m) (b : Fin s) : antiVar m r s i b ∈
    pluriharmonicSubmodule m r s := bideg_anti_le_pluriharmonic m r s 1 (antiVar_mem_bideg m r s i
    b)
/-! ### Section 3: Contragredient Equivariance, Group Stability, and Bi-degree (1, 1) Projection -/
private theorem pderiv_aeval_fintype {σ : Type*} [Fintype σ] (f : σ → MvPolynomial σ ℂ) (v : σ)
    (P : MvPolynomial σ ℂ) : pderiv v (aeval f P) = ∑ u : σ, aeval f (pderiv u P) *
    pderiv v (f u) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq, pderiv_C]
    exact (sum_eq_zero fun u _ => by rw [pderiv_C, map_zero, zero_mul]).symm
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul, sum_add_distrib]
  | mul_X P w hP =>
    let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval f
    rw [map_mul φ, aeval_X, pderiv_mul, hP, sum_mul]
    have hsplit : (∑ u : σ, φ (pderiv u (P * X w)) * pderiv v (f u)) =
        (∑ u : σ, φ (pderiv u P) * f w * pderiv v (f u)) +
        (∑ u : σ, φ P * φ (pderiv u (X w)) * pderiv v (f u)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [pderiv_mul, map_add φ, map_mul φ, map_mul φ, show φ (X w) = f w from aeval_X f w,
        add_mul]
    rw [hsplit]
    congr 1
    · exact sum_congr rfl fun u _ => by ring
    · rw [sum_eq_single w (fun u _ huw => by rw [pderiv_X_of_ne huw.symm, map_zero, mul_zero,
        zero_mul]) (fun hw => False.elim (hw (mem_univ w)))]
      simp
private theorem pderiv_linear_sum {σ ι : Type*} [Fintype ι] [DecidableEq σ] (c : ι → ℂ) (emb : ι →
    σ) (v : σ) : pderiv v (∑ x : ι, C (c x) * X (emb x)) = ∑ x : ι, if emb x = v then C (c x) else
    0 := by
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [pderiv_C_mul]
  exact if hxv : emb x = v then by simp [hxv] else by simp [hxv, pderiv_X_of_ne hxv]
private theorem pderiv_inr_block {m r s : ℕ} (f : Fin m × (Fin r ⊕ Fin s) → MvPolynomial (Fin m ×
    (Fin r ⊕ Fin s)) ℂ) (k : Fin m) (b : Fin s) (wc : Fin m → Fin s → ℂ) (hZ : ∀ (j : Fin m) (a' :
    Fin r), pderiv (k, Sum.inr b) (f (j, Sum.inl a')) = 0) (hW : ∀ (j : Fin m) (b' : Fin s), pderiv
    (k, Sum.inr b) (f (j, Sum.inr b')) = C (wc j b')) (Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s))
    ℂ) : pderiv (k, Sum.inr b) (aeval f Q) = ∑ j : Fin m, ∑ b' : Fin s, aeval f (pderiv (j, Sum.inr
    b') Q) * C (wc j b') := by
  rw [pderiv_aeval_fintype, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_zero fun a' _ => by rw [hZ, mul_zero], zero_add]
  exact sum_congr rfl fun b' _ => by rw [hW]
private theorem pderiv_inl_block {m r s : ℕ} (f : Fin m × (Fin r ⊕ Fin s) → MvPolynomial (Fin m ×
    (Fin r ⊕ Fin s)) ℂ) (k : Fin m) (a : Fin r) (zc : Fin m → Fin r → ℂ) (hZ : ∀ (j : Fin m) (a' :
    Fin r), pderiv (k, Sum.inl a) (f (j, Sum.inl a')) = C (zc j a')) (hW : ∀ (j : Fin m) (b' : Fin
    s), pderiv (k, Sum.inl a) (f (j, Sum.inr b')) = 0) (Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s))
    ℂ) : pderiv (k, Sum.inl a) (aeval f Q) = ∑ j : Fin m, ∑ a' : Fin r, aeval f (pderiv (j, Sum.inl
    a') Q) * C (zc j a') := by
  rw [pderiv_aeval_fintype, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have h0 : (∑ b' : Fin s, aeval f (pderiv (j, Sum.inr b') Q) * pderiv (k, Sum.inl a)
      (f (j, Sum.inr b'))) = 0 := sum_eq_zero fun b' _ => by rw [hW, mul_zero]
  rw [Fintype.sum_sum_type, h0, add_zero]
  exact sum_congr rfl fun a' _ => by rw [hZ]
/-- Left contragredient $\mathrm{GL}_m(\mathbb{C})$ action $(g Z, (g^{\mathsf{T}})^{-1} W)$. -/
noncomputable def glLeftPoly {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det) :
    MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ →ₐ[ℂ] MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ :=
  aeval fun idx => match idx.2 with
    | Sum.inl a => ∑ k : Fin m, C (g idx.1 k) * holoVar m r s k a
    | Sum.inr b => ∑ l : Fin m, C (matInvGuard g hg l idx.1) * antiVar m r s l b
/-- Action of `glLeftPoly g hg` on `holoVar`. -/
@[scoped simp] theorem glLeftPoly_holoVar {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit
    g.det) (i : Fin m) (a : Fin r) : glLeftPoly g hg (holoVar m r s i a) = ∑ k : Fin m, C (g i k) *
    holoVar m r s k a := by simp [glLeftPoly, holoVar]
/-- Action of `glLeftPoly g hg` on `antiVar`. -/
@[scoped simp] theorem glLeftPoly_antiVar {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit
    g.det) (i : Fin m) (b : Fin s) : glLeftPoly g hg (antiVar m r s i b) = ∑ l : Fin m, C
    (matInvGuard g hg l i) * antiVar m r s l b := by simp [glLeftPoly, antiVar]
/-- Exact $\mathrm{GL}_m(\mathbb{C})$ equivariance: mixed Laplacians commute with `glLeftPoly`. -/
theorem mixedLaplacian_glLeftPoly {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det) (a
    : Fin r) (b : Fin s) (P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ) : mixedLaplacian m r s a b
    (glLeftPoly g hg P) = glLeftPoly g hg (mixedLaplacian m r s a b P) := by
  have hp1 : ∀ (k : Fin m) (Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ), pderiv (k, Sum.inr b)
    (glLeftPoly g hg Q) = ∑ j' : Fin m, glLeftPoly g hg (pderiv (j', Sum.inr b) Q) * C (matInvGuard
    g hg k j') := fun k Q => by
    refine (pderiv_inr_block _ k b (fun j' b' => if b' = b then matInvGuard g hg k j' else 0) (fun
      j' a' => by
        dsimp only [holoVar]
        rw [pderiv_linear_sum]
        simp)
      (fun j' b' => by
        dsimp only [antiVar]
        rw [pderiv_linear_sum]
        exact if hb : b' = b then by simp [hb] else by simp [hb]) Q).trans
      (sum_congr rfl fun j' _ => ?_)
    rw [sum_eq_single b (fun b' _ hb' => by simp [hb']) (fun hb => False.elim (hb (mem_univ b)))]
    simp only [↓reduceIte]
    rfl
  have hp2 : ∀ (k : Fin m) (Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ), pderiv (k, Sum.inl a)
    (glLeftPoly g hg Q) = ∑ j : Fin m, glLeftPoly g hg (pderiv (j, Sum.inl a) Q) * C (g j k) := fun
    k Q => by
    refine (pderiv_inl_block _ k a (fun j a' => if a' = a then g j k else 0) (fun j a' => by
        dsimp only [holoVar]
        rw [pderiv_linear_sum]
        exact if ha : a' = a then by simp [ha] else by simp [ha])
      (fun j b' => by
        dsimp only [antiVar]
        rw [pderiv_linear_sum]
        simp) Q).trans (sum_congr rfl fun j _ => ?_)
    rw [sum_eq_single a (fun a' _ ha' => by simp [ha']) (fun ha => False.elim (ha (mem_univ a)))]
    simp only [↓reduceIte]
    rfl
  rw [mixedLaplacian_apply, mixedLaplacian_apply, map_sum]
  have hper_k : ∀ k : Fin m, pderiv (k, Sum.inl a) (pderiv (k, Sum.inr b) (glLeftPoly g hg P)) = ∑
    j : Fin m, ∑ j' : Fin m, glLeftPoly g hg (pderiv (j, Sum.inl a) (pderiv (j', Sum.inr b) P)) * C
    (g j k * matInvGuard g hg k j') := fun k => by
    rw [hp1 k P, map_sum, show (∑ j' : Fin m, pderiv (k, Sum.inl a)
        (glLeftPoly g hg (pderiv (j', Sum.inr b) P) *
          C (matInvGuard g hg k j'))) =
        ∑ j' : Fin m, ∑ j : Fin m, glLeftPoly g hg (pderiv (j, Sum.inl a)
          (pderiv (j', Sum.inr b) P)) *
          C (g j k * matInvGuard g hg k j') from
      sum_congr rfl fun j' _ => by
        rw [mul_comm, pderiv_C_mul, hp2 k _, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_mul]
        ring]
    exact sum_comm
  simp_rw [hper_k]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have hsum_j : (∑ j' : Fin m, ∑ k : Fin m, glLeftPoly g hg (pderiv (j, Sum.inl a) (pderiv (j',
    Sum.inr b) P)) * C (g j k * matInvGuard g hg k j')) = ∑ j' : Fin m, glLeftPoly g hg (pderiv (j,
    Sum.inl a) (pderiv (j', Sum.inr b) P)) * C ((1 : Matrix (Fin m) (Fin m) ℂ) j j') := sum_congr
    rfl fun j' _ => by rw [← mul_sum, ← map_sum, ← Matrix.mul_apply, mul_matInvGuard]
  rw [hsum_j, sum_eq_single j (fun j' _ hj' => by simp [Matrix.one_apply_ne hj'.symm]) (fun hj =>
    False.elim (hj (mem_univ j)))]
  simp
/-- Stability of `pluriharmonicSubmodule` under `glLeftPoly g hg`. -/
theorem glLeftPoly_mem_pluriharmonic {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (hg : IsUnit g.det)
    {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ pluriharmonicSubmodule m r s) :
    glLeftPoly g hg P ∈ pluriharmonicSubmodule m r s := by
  rw [mem_pluriharmonicSubmodule_iff] at hP ⊢
  intro a b
  rw [mixedLaplacian_glLeftPoly, hP a b, map_zero]
/-- Right $M_{r, r}(\mathbb{C}) \times M_{s, s}(\mathbb{C})$ polynomial action $(Z A, W B)$. -/
noncomputable def rightPolyAct {m r s : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin s) (Fin
    s) ℂ) : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ →ₐ[ℂ] MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ
    := aeval fun idx => match idx.2 with
    | Sum.inl a => ∑ c : Fin r, C (A c a) * holoVar m r s idx.1 c
    | Sum.inr b => ∑ d : Fin s, C (B d b) * antiVar m r s idx.1 d
/-- Right $\mathrm{U}(r) \times \mathrm{U}(s)$ polynomial algebra action. -/
noncomputable def unitaryRightPoly {m r s : ℕ} (u : unitaryGroup (Fin r) ℂ) (v : unitaryGroup (Fin
    s) ℂ) : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ →ₐ[ℂ] MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ
    := rightPolyAct u.1 v.1
/-- Transformation law of `mixedLaplacian` under `rightPolyAct`. -/
theorem mixedLaplacian_rightPolyAct {m r s : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin s)
    (Fin s) ℂ) (a : Fin r) (b : Fin s) (P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ) :
    mixedLaplacian m r s a b (rightPolyAct A B P) = ∑ a' : Fin r, ∑ b' : Fin s, C (A a a' * B b b')
    * rightPolyAct A B (mixedLaplacian m r s a' b' P) := by
  have hp1 : ∀ (i : Fin m) (Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ), pderiv (i, Sum.inr b)
    (rightPolyAct A B Q) = ∑ b' : Fin s, rightPolyAct A B (pderiv (i, Sum.inr b') Q) * C (B b b')
    := fun i Q => by
    refine (pderiv_inr_block _ i b (fun j b' => if j = i then B b b' else 0) (fun j a' => by
        dsimp only [holoVar]
        rw [pderiv_linear_sum]
        simp)
      (fun j b' => by
        dsimp only [antiVar]
        rw [pderiv_linear_sum]
        exact if hji : j = i then by simp [hji] else by simp [hji]) Q).trans ?_
    rw [sum_eq_single i (fun j _ hji => sum_eq_zero fun b' _ => by simp [hji]) (fun hi =>
      False.elim (hi (mem_univ i)))]
    refine sum_congr rfl fun b' _ => ?_
    simp only [↓reduceIte]
    rfl
  have hp2 : ∀ (i : Fin m) (Q : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ), pderiv (i, Sum.inl a)
    (rightPolyAct A B Q) = ∑ a' : Fin r, rightPolyAct A B (pderiv (i, Sum.inl a') Q) * C (A a a')
    := fun i Q => by
    refine (pderiv_inl_block _ i a (fun j a' => if j = i then A a a' else 0) (fun j a' => by
        dsimp only [holoVar]
        rw [pderiv_linear_sum]
        exact if hji : j = i then by simp [hji] else by simp [hji])
      (fun j b' => by
        dsimp only [antiVar]
        rw [pderiv_linear_sum]
        simp) Q).trans ?_
    rw [sum_eq_single i (fun j _ hji => sum_eq_zero fun a' _ => by simp [hji]) (fun hi =>
      False.elim (hi (mem_univ i)))]
    refine sum_congr rfl fun a' _ => ?_
    simp only [↓reduceIte]
    rfl
  rw [mixedLaplacian_apply]
  have hper_i : ∀ i : Fin m, pderiv (i, Sum.inl a) (pderiv (i, Sum.inr b) (rightPolyAct A B P)) = ∑
    a' : Fin r, ∑ b' : Fin s, C (A a a' * B b b') * rightPolyAct A B (pderiv (i, Sum.inl a')
    (pderiv (i, Sum.inr b') P)) := by
    intro i
    rw [hp1 i P, map_sum]
    rw [show (∑ b' : Fin s, pderiv (i, Sum.inl a)
        (rightPolyAct A B (pderiv (i, Sum.inr b') P) * C (B b b'))) =
        ∑ b' : Fin s, ∑ a' : Fin r, C (A a a' * B b b') *
          rightPolyAct A B (pderiv (i, Sum.inl a')
            (pderiv (i, Sum.inr b') P)) from
      sum_congr rfl fun b' _ => by
        rw [mul_comm, pderiv_C_mul, hp2 i _, mul_sum]
        refine sum_congr rfl fun a' _ => ?_
        rw [map_mul]
        ring]
    exact sum_comm
  simp_rw [hper_i]
  rw [sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => ?_
  rw [← mul_sum, ← map_sum, ← mixedLaplacian_apply]
/-- Stability of `pluriharmonicSubmodule` under `rightPolyAct A B`. -/
theorem rightPolyAct_mem_pluriharmonic {m r s : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin
    s) (Fin s) ℂ) {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ pluriharmonicSubmodule m
    r s) : rightPolyAct A B P ∈ pluriharmonicSubmodule m r s := by
  rw [mem_pluriharmonicSubmodule_iff] at hP ⊢
  intro a b
  rw [mixedLaplacian_rightPolyAct]
  exact sum_eq_zero fun a' _ => sum_eq_zero fun b' _ => by rw [hP a' b', map_zero, mul_zero]
/-- Stability of `pluriharmonicSubmodule` under `unitaryRightPoly`. -/
theorem unitaryRightPoly_pluriharmonic {m r s : ℕ} (u : unitaryGroup (Fin r) ℂ) (v : unitaryGroup
    (Fin s) ℂ) {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ} (hP : P ∈ pluriharmonicSubmodule m r
    s) : unitaryRightPoly u v P ∈ pluriharmonicSubmodule m r s := rightPolyAct_mem_pluriharmonic
    u.1 v.1 hP
/-- Bilinear trace quadratic $\tau_{a, b} = \sum_{k : \mathrm{Fin}\,m} z_{k, a} w_{k, b}$. -/
noncomputable def traceQuad (m r s : ℕ) (a : Fin r) (b : Fin s) : MvPolynomial (Fin m × (Fin r ⊕
    Fin s)) ℂ := ∑ k : Fin m, holoVar m r s k a * antiVar m r s k b
/-- Every bilinear trace quadratic `traceQuad m r s a b` has bi-degree `(1, 1)`. -/
theorem traceQuad_mem_bideg (m r s : ℕ) (a : Fin r) (b : Fin s) :
    traceQuad m r s a b ∈ bidegSubmodule m r s 1 1 := by
  refine Submodule.sum_mem _ fun k _ => ?_
  simpa using bidegSubmodule_mul (holoVar_mem_bideg m r s k a) (antiVar_mem_bideg m r s k b)
/-- Action of `mixedLaplacian m r s a₀ b₀` on `traceQuad m r s a b`. -/
theorem mixedLaplacian_traceQuad (m r s : ℕ) (a₀ a : Fin r) (b₀ b : Fin s) : mixedLaplacian m r s
    a₀ b₀ (traceQuad m r s a b) = if a = a₀ ∧ b = b₀ then C (m : ℂ) else 0 := by
  rw [traceQuad, map_sum]
  have hterm : ∀ k : Fin m, mixedLaplacian m r s a₀ b₀ (holoVar m r s k a * antiVar m r s k b) = if
    a = a₀ ∧ b = b₀ then 1 else 0 := by
    intro k
    rw [mixedLaplacian_pair_var]
    simp
  simp_rw [hterm]
  exact if h : a = a₀ ∧ b = b₀ then by simp [h] else by simp [h]
/-- Trace-free quadratic harmonic polynomial $z_{i, a} w_{i, b} - z_{j, a} w_{j, b}$. -/
noncomputable def tracelessQuad (m r s : ℕ) (i j : Fin m) (a : Fin r) (b : Fin s) : MvPolynomial
    (Fin m × (Fin r ⊕ Fin s)) ℂ := holoVar m r s i a * antiVar m r s i b - holoVar m r s j a *
    antiVar m r s j b
/-- Every trace-free quadratic generator `tracelessQuad m r s i j a b` is pluriharmonic. -/
theorem isPluriharmonic_tracelessQuad (m r s : ℕ) (i j : Fin m) (a : Fin r) (b : Fin s) :
    IsPluriharmonic m r s (tracelessQuad m r s i j a b) := by
  rw [IsPluriharmonic, mem_pluriharmonicSubmodule_iff]
  intro a₀ b₀
  rw [tracelessQuad, map_sub, mixedLaplacian_pair_var, mixedLaplacian_pair_var]
  exact if h : a = a₀ ∧ b = b₀ then by simp [h] else by simp [h]
/-- Bi-degree $(1, 1)$ Fischer--Fock harmonic projection for $m \ge 1$. -/
noncomputable def fischerProjOne (m r s : ℕ) (hm : 1 ≤ m) (P : MvPolynomial (Fin m × (Fin r ⊕ Fin
    s)) ℂ) : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := P - ∑ a : Fin r, ∑ b : Fin s, C
    (fieldDivGuard 1 (m : ℂ) (Nat.cast_ne_zero.mpr (one_le_iff_ne_zero.mp hm))) * traceQuad m r s a
    b * mixedLaplacian m r s a b P
/-- Pluriharmonic and trace-quadratic decomposition in bi-degree $(1, 1)$ for $m \ge 1$. -/
theorem fischerProjOne_decomp {m r s : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin m × (Fin r ⊕ Fin s))
    ℂ} (hP : P ∈ bidegSubmodule m r s 1 1) : IsPluriharmonic m r s (fischerProjOne m r s hm P) ∧ P
    = fischerProjOne m r s hm P + ∑ a : Fin r, ∑ b : Fin s, fieldDivGuard ((mixedLaplacian m r s a
    b P).coeff 0) (m : ℂ) (Nat.cast_ne_zero.mpr (one_le_iff_ne_zero.mp hm)) • traceQuad m r s a b
    := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (one_le_iff_ne_zero.mp hm)
  let c₀ : Fin r → Fin s → ℂ := fun a b => (mixedLaplacian m r s a b P).coeff 0
  have hc : ∀ (a : Fin r) (b : Fin s), mixedLaplacian m r s a b P = C (c₀ a b) := by
    intro a b
    have hdrop := mixedLaplacian_bideg_drop (le_refl 1) (le_refl 1) a b hP
    rw [subGuard_self 1 (le_refl 1)] at hdrop
    exact eq_C_of_mem_bideg_zero hdrop
  have hrew : fischerProjOne m r s hm P = P - ∑ a : Fin r, ∑ b : Fin s, fieldDivGuard (c₀ a b) (m :
    ℂ) hm0 • traceQuad m r s a b := by
    unfold fischerProjOne
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hc a b, Algebra.smul_def, algebraMap_eq, mul_comm _ (C _), ← mul_assoc, ← C_mul]
    congr 2
    unfold fieldDivGuard
    ring
  refine ⟨?_, ?_⟩
  · rw [IsPluriharmonic, mem_pluriharmonicSubmodule_iff, hrew]
    intro a₀ b₀
    rw [map_sub, map_sum]
    have hsum : (∑ a : Fin r, (mixedLaplacian m r s a₀ b₀) (∑ b : Fin s, fieldDivGuard (c₀ a b) (m
      : ℂ) hm0 • traceQuad m r s a b)) = mixedLaplacian m r s a₀ b₀ P := by
      rw [sum_eq_single a₀
        (fun a _ ha => by
          rw [map_sum]
          refine sum_eq_zero fun b _ => ?_
          rw [map_smul, mixedLaplacian_traceQuad]
          simp only [ha, false_and, ↓reduceIte, smul_zero])
        (fun ha₀ => False.elim (ha₀ (mem_univ a₀))),
        map_sum, sum_eq_single b₀
        (fun b _ hb => by
          rw [map_smul, mixedLaplacian_traceQuad]
          simp only [hb, and_false, ↓reduceIte, smul_zero])
        (fun hb₀ => False.elim (hb₀ (mem_univ b₀))),
        map_smul, mixedLaplacian_traceQuad]
      simp only [and_self, ↓reduceIte]
      rw [Algebra.smul_def, algebraMap_eq, ← C_mul, fieldDivGuard_mul_cancel, ← hc a₀ b₀]
    rw [hsum, sub_self]
  · rw [hrew, sub_add_cancel]
/-! ### Section 4: Dominant Weight Pairs, Weyl Dimension Formula, and Determinantal Minors -/
/-- Candidate partition sequences $(\lambda^+, \lambda^-)$ and support depths $(k, l)$. -/
structure WeightPair (m r s : ℕ) where
  /-- Positive partition parts $\lambda^+ : \mathrm{Fin}\,r \to \mathbb{N}$. -/
  posPart : Fin r → ℕ
  /-- Negative partition parts $\lambda^- : \mathrm{Fin}\,s \to \mathbb{N}$. -/
  negPart : Fin s → ℕ
  /-- Number $k$ of strictly positive entries in $\lambda^+$. -/
  posLen : ℕ
  /-- Number $l$ of strictly positive entries in $\lambda^-$. -/
  negLen : ℕ
/-- Closed ground weight pair at $(2, 2, 2)$ with $\lambda^+ = (3, 0)$, $\lambda^- = (2, 0)$. -/
def groundWeightTwo : WeightPair 2 2 2 := ⟨fun a => if a.val = 0 then 3 else 0, fun b => if b.val =
    0 then 2 else 0, 1, 1⟩
/-- Closed ground weight pair at $(3, 2, 2)$ with $\lambda^+ = (4, 1)$, $\lambda^- = (2, 0)$. -/
def groundWeightThree : WeightPair 3 2 2 := ⟨fun a => if a.val = 0 then 4 else 1, fun b => if b.val
    = 0 then 2 else 0, 2, 1⟩
/-- Kashiwara--Vergne Theorem 6.3 admissibility predicate with signature depth $k + l \le m$. -/
def IsAdmissibleWeight {m r s : ℕ} (W : WeightPair m r s) : Prop := Antitone W.posPart ∧ Antitone
    W.negPart ∧ W.posLen ≤ r ∧ W.negLen ≤ s ∧ W.posLen + W.negLen ≤ m ∧ (∀ a : Fin r, 0 < W.posPart
    a ↔ a.val < W.posLen) ∧ (∀ b : Fin s, 0 < W.negPart b ↔ b.val < W.negLen)
private theorem rev_val_sum {m : ℕ} (i : Fin m) : i.val + (Fin.rev i).val + 1 = m := by
  have h1 := Fin.val_rev i
  have h2 := i.isLt
  omega
/-- Padded $\mathrm{U}(m)$ highest weight $\mu(W) : \mathrm{Fin}\,m \to \mathbb{Z}$. -/
def fullWeight {m r s : ℕ} (W : WeightPair m r s) (i : Fin m) : ℤ := (if hi : i.val < W.posLen ∧
    i.val < r then (W.posPart ⟨i.val, hi.2⟩ : ℤ) else 0) - (if hr : (Fin.rev i).val < W.negLen ∧
    (Fin.rev i).val < s then (W.negPart ⟨(Fin.rev i).val, hr.2⟩ : ℤ) else 0)
private def oppWeight {m r s : ℕ} (W : WeightPair m r s) : WeightPair m s r := ⟨W.negPart,
    W.posPart, W.negLen, W.posLen⟩
private theorem isAdmissible_oppWeight {m r s : ℕ} {W : WeightPair m r s} (hW : IsAdmissibleWeight
    W) : IsAdmissibleWeight (oppWeight W) := ⟨hW.2.1, hW.1, hW.2.2.2.1, hW.2.2.1, add_comm W.negLen
    W.posLen ▸ hW.2.2.2.2.1, hW.2.2.2.2.2.2, hW.2.2.2.2.2.1⟩
private theorem posSlot_antitone {m r s : ℕ} {W : WeightPair m r s} (hW : IsAdmissibleWeight W) :
    Antitone (fun i : Fin m => if hi : i.val < W.posLen ∧ i.val < r then (W.posPart ⟨i.val, hi.2⟩ :
    ℤ) else 0) := by
  intro i j hij
  by_cases hj : j.val < W.posLen ∧ j.val < r
  · have hi : i.val < W.posLen ∧ i.val < r := ⟨lt_of_le_of_lt hij hj.1, lt_of_le_of_lt hij hj.2⟩
    simp only [hj, hi, and_self, ↓reduceDIte]
    exact Int.ofNat_le.mpr (hW.1 (show (⟨i.val, hi.2⟩ : Fin r) ≤ ⟨j.val, hj.2⟩ from hij))
  · simp only [hj, ↓reduceDIte]
    exact if hi : i.val < W.posLen ∧ i.val < r then by simp [hi] else by simp [hi]
/-- Every admissible weight pair produces an antitone $\mathrm{U}(m)$-dominant weight $\mu(W)$. -/
theorem fullWeight_antitone {m r s : ℕ} {W : WeightPair m r s} (hW : IsAdmissibleWeight W) :
    Antitone (fullWeight W) := fun i j hij =>
  sub_le_sub (posSlot_antitone hW hij)
    (posSlot_antitone (isAdmissible_oppWeight hW) (by
      change (Fin.rev j).val ≤ (Fin.rev i).val
      have hri := rev_val_sum i
      have hrj := rev_val_sum j
      have hij' : i.val ≤ j.val := hij
      omega))
private theorem pos_eq_of_fullWeight_eq {m r s : ℕ} {W₁ W₂ : WeightPair m r s} (h₁ :
    IsAdmissibleWeight W₁) (h₂ : IsAdmissibleWeight W₂) (hμ : fullWeight W₁ = fullWeight W₂) :
    W₁.posLen = W₂.posLen ∧ W₁.posPart = W₂.posPart := by
  have hpos_iff : ∀ {W : WeightPair m r s}, IsAdmissibleWeight W → ∀ i : Fin m, 0 < fullWeight W i
    ↔ i.val < W.posLen := fun {W} hW i => by
    have hri := rev_val_sum i
    have hdepth := hW.2.2.2.2.1
    unfold fullWeight
    by_cases hi : i.val < W.posLen
    · have hir : i.val < r := lt_of_lt_of_le hi hW.2.2.1
      have hnr : ¬ ((Fin.rev i).val < W.negLen ∧ (Fin.rev i).val < s) := by omega
      have hcond : i.val < W.posLen ∧ i.val < r := ⟨hi, hir⟩
      simp only [hcond, hnr, and_self, ↓reduceDIte, sub_zero]
      exact iff_of_true (Nat.cast_pos.mpr ((hW.2.2.2.2.2.1 ⟨i.val, hir⟩).mpr hi)) trivial
    · have hcond : ¬ (i.val < W.posLen ∧ i.val < r) := fun h => hi h.1
      simp only [hcond, ↓reduceDIte, zero_sub]
      refine iff_of_false ?_ hi
      split_ifs
      · exact not_lt_of_ge (neg_nonpos.mpr (Int.natCast_nonneg _))
      · exact lt_irrefl 0
  have hle : ∀ {A B : WeightPair m r s}, IsAdmissibleWeight A → IsAdmissibleWeight B → fullWeight A
    = fullWeight B → A.posLen ≤ B.posLen := fun {A B} hA hB hab => not_lt.mp fun hlt => by
      have hdA := hA.2.2.2.2.1
      let i : Fin m := ⟨B.posLen, by omega⟩
      have hp : 0 < fullWeight A i := (hpos_iff hA i).mpr hlt
      rw [hab] at hp
      exact lt_irrefl B.posLen ((hpos_iff hB i).mp hp)
  have hk : W₁.posLen = W₂.posLen := le_antisymm (hle h₁ h₂ hμ) (hle h₂ h₁ hμ.symm)
  refine ⟨hk, funext fun a => ?_⟩
  by_cases ha : a.val < W₁.posLen
  · have hd1 := h₁.2.2.2.2.1
    have hd2 := h₂.2.2.2.2.1
    have ha2 : a.val < W₂.posLen := hk ▸ ha
    let i : Fin m := ⟨a.val, by omega⟩
    have hi_val : i.val = a.val := rfl
    have hri := rev_val_sum i
    have hnr1 : ¬ ((Fin.rev i).val < W₁.negLen ∧ (Fin.rev i).val < s) := by omega
    have hnr2 : ¬ ((Fin.rev i).val < W₂.negLen ∧ (Fin.rev i).val < s) := by omega
    have hc1 : i.val < W₁.posLen ∧ i.val < r := ⟨ha, a.isLt⟩
    have hc2 : i.val < W₂.posLen ∧ i.val < r := ⟨ha2, a.isLt⟩
    have hev := congr_fun hμ i
    unfold fullWeight at hev
    simp only [hc1, hc2, hnr1, hnr2, and_self, ↓reduceDIte, sub_zero] at hev
    exact Int.ofNat.inj hev
  · have hz1 : W₁.posPart a = 0 := eq_zero_of_not_pos fun h => ha ((h₁.2.2.2.2.2.1 a).mp h)
    have hz2 : W₂.posPart a = 0 := eq_zero_of_not_pos fun h => (hk ▸ ha) ((h₂.2.2.2.2.2.1 a).mp h)
    exact hz1.trans hz2.symm
/-- Injectivity of `fullWeight` on admissible weight pairs. -/
theorem fullWeight_injective {m r s : ℕ} {W₁ W₂ : WeightPair m r s} (h₁ : IsAdmissibleWeight W₁)
    (h₂ : IsAdmissibleWeight W₂) (hμ : fullWeight W₁ = fullWeight W₂) : W₁ = W₂ := by
  obtain ⟨hk, hp⟩ := pos_eq_of_fullWeight_eq h₁ h₂ hμ
  have hopp_wt : ∀ (W : WeightPair m r s) (i : Fin m), fullWeight (oppWeight W) i = -fullWeight W
    (Fin.rev i) := fun W i => by
    unfold fullWeight oppWeight
    simp only [Fin.rev_rev]
    ring
  have hμ_opp : fullWeight (oppWeight W₁) = fullWeight (oppWeight W₂) :=
    funext fun i => by rw [hopp_wt, hopp_wt, hμ]
  obtain ⟨hl, hn⟩ := pos_eq_of_fullWeight_eq (isAdmissible_oppWeight h₁) (isAdmissible_oppWeight
    h₂) hμ_opp
  dsimp only [oppWeight] at hl hn
  match W₁, W₂, hk, hl, hp, hn with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Type $A_{m - 1}$ Weyl dimension numerator in a commutative ring `R`. -/
def weylNum (R : Type*) [CommRing R] {m : ℕ} (μ : Fin m → ℤ) : R := ∏ i : Fin m, ∏ j : Fin m, if i
    < j then (((μ i - μ j) + ((j.val : ℤ) - (i.val : ℤ)) : ℤ) : R) else 1
/-- Type $A_{m - 1}$ Weyl dimension denominator $\prod_{0 \le i < j < m} (j - i)$ in `R`. -/
def weylDenom (R : Type*) [CommRing R] (m : ℕ) : R := ∏ i : Fin m, ∏ j : Fin m, if i < j then
    (((j.val : ℤ) - (i.val : ℤ) : ℤ) : R) else 1
/-- At the zero weight `μ = 0`, `weylNum` equals `weylDenom`. -/
@[scoped simp] theorem weylNum_zero_eq_denom (R : Type*) [CommRing R] (m : ℕ) :
    weylNum R (0 : Fin m → ℤ) = weylDenom R m := by simp [weylNum, weylDenom]
/-- Nonvanishing of `weylDenom K m` over any characteristic-zero field `K`. -/
theorem weylDenom_ne_zero (K : Type*) [Field K] [CharZero K] (m : ℕ) : weylDenom K m ≠ 0 := by
  rw [weylDenom]
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs with hij
  · have hlt : i.val < j.val := hij
    exact Int.cast_ne_zero.mpr (by omega)
  · exact one_ne_zero
/-- Algebraic Type $A_{m - 1}$ Weyl dimension formula `weylNum / weylDenom` over `K`. -/
noncomputable def weylDim (K : Type*) [Field K] [CharZero K] {m : ℕ} (μ : Fin m → ℤ) : K :=
    fieldDivGuard (weylNum K μ) (weylDenom K m) (weylDenom_ne_zero K m)
/-- Clearing the Weyl denominator recovers `weylNum K μ`. -/
@[scoped simp] theorem weylDim_mul_denom (K : Type*) [Field K] [CharZero K] {m : ℕ} (μ : Fin m → ℤ)
    : weylDim K μ * weylDenom K m = weylNum K μ := fieldDivGuard_mul_cancel (weylNum K μ)
    (weylDenom K m) (weylDenom_ne_zero K m)
/-- The trivial representation `μ = 0` has guarded Weyl dimension `1` in characteristic zero. -/
@[scoped simp] theorem weylDim_zero_weight (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    weylDim K (0 : Fin m → ℤ) = 1 :=
  mul_right_cancel₀ (weylDenom_ne_zero K m) (by rw [weylDim_mul_denom, weylNum_zero_eq_denom,
    one_mul])
/-- Upper-left $d \times d$ holomorphic minor $\Delta^+_d(Z) = \det(z_{u, v})_{0 \le u, v < d}$. -/
noncomputable def upperMinorPoly (m r s d : ℕ) (hdm : d ≤ m) (hdr : d ≤ r) : MvPolynomial (Fin m ×
    (Fin r ⊕ Fin s)) ℂ := (Matrix.of fun u v : Fin d => holoVar m r s ⟨u.val, lt_of_lt_of_le u.isLt
    hdm⟩ ⟨v.val, lt_of_lt_of_le v.isLt hdr⟩).det
/-- Bottom-left $d \times d$ minor $\Delta^-_d(W) = \det(w_{\mathrm{rev}(u), v})$. -/
noncomputable def lowerMinorPoly (m r s d : ℕ) (hdm : d ≤ m) (hds : d ≤ s) : MvPolynomial (Fin m ×
    (Fin r ⊕ Fin s)) ℂ := (Matrix.of fun u v : Fin d => antiVar m r s (Fin.rev ⟨u.val,
    lt_of_lt_of_le u.isLt hdm⟩) ⟨v.val, lt_of_lt_of_le v.isLt hds⟩).det
private theorem prod_mem_weighted {σ ι : Type*} (w : σ → ℕ × ℕ) (wt : ℕ × ℕ) (S : Finset ι) (f : ι
    → MvPolynomial σ ℂ) (hf : ∀ x ∈ S, f x ∈ weightedHomogeneousSubmodule ℂ w wt) : (∏ x ∈ S, f x)
    ∈ weightedHomogeneousSubmodule ℂ w (S.card • wt) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, zero_smul]
    exact isWeightedHomogeneous_one ℂ w
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_smul, one_smul]
    simpa [add_comm] using (hf a (Finset.mem_insert_self a S)).mul
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
/-- Every $d \times d$ upper-left holomorphic minor has bi-degree $(d, 0)$. -/
theorem upperMinorPoly_mem_bideg (m r s d : ℕ) (hdm : d ≤ m) (hdr : d ≤ r) : upperMinorPoly m r s d
    hdm hdr ∈ bidegSubmodule m r s d 0 := by
  rw [upperMinorPoly, det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hp : (∏ u : Fin d, holoVar m r s ⟨(σ u).val, lt_of_lt_of_le (σ u).isLt hdm⟩ ⟨u.val,
    lt_of_lt_of_le u.isLt hdr⟩) ∈ bidegSubmodule m r s d 0 := by
    simpa [bidegSubmodule] using prod_mem_weighted (bidegWeight m r s) (1, 0) Finset.univ
      (fun u : Fin d => holoVar m r s ⟨(σ u).val, lt_of_lt_of_le (σ u).isLt hdm⟩
        ⟨u.val, lt_of_lt_of_le u.isLt hdr⟩) (fun u _ => holoVar_mem_bideg m r s _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs, Units.neg_smul] using Submodule.neg_mem _ hp
/-- Every $d \times d$ bottom-left antiholomorphic minor has bi-degree $(0, d)$. -/
theorem lowerMinorPoly_mem_bideg (m r s d : ℕ) (hdm : d ≤ m) (hds : d ≤ s) : lowerMinorPoly m r s d
    hdm hds ∈ bidegSubmodule m r s 0 d := by
  rw [lowerMinorPoly, det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hp : (∏ u : Fin d, antiVar m r s (Fin.rev ⟨(σ u).val, lt_of_lt_of_le (σ u).isLt hdm⟩)
    ⟨u.val, lt_of_lt_of_le u.isLt hds⟩) ∈ bidegSubmodule m r s 0 d := by
    simpa [bidegSubmodule] using prod_mem_weighted (bidegWeight m r s) (0, 1) Finset.univ
      (fun u : Fin d => antiVar m r s (Fin.rev ⟨(σ u).val, lt_of_lt_of_le (σ u).isLt hdm⟩)
        ⟨u.val, lt_of_lt_of_le u.isLt hds⟩) (fun u _ => antiVar_mem_bideg m r s _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs, Units.neg_smul] using Submodule.neg_mem _ hp
/-- Determinantal minor product $v_W$ associated to an admissible weight pair $W$. -/
noncomputable def highestWeightPoly {m r s : ℕ} (W : WeightPair m r s) (hW : IsAdmissibleWeight W)
    : MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := (∏ c : Fin W.posLen, upperMinorPoly m r s (c.val
    + 1) (le_trans c.isLt (le_trans (le_add_right W.posLen W.negLen) hW.2.2.2.2.1)) (le_trans
    c.isLt hW.2.2.1) ^ (if hc1 : c.val + 1 < W.posLen then subGuard (W.posPart ⟨c.val,
    lt_of_lt_of_le c.isLt hW.2.2.1⟩) (W.posPart ⟨c.val + 1, lt_of_lt_of_le hc1 hW.2.2.1⟩) (hW.1
    (show (⟨c.val, _⟩ : Fin r) ≤ ⟨c.val + 1, _⟩ from le_succ c.val)) else W.posPart ⟨c.val,
    lt_of_lt_of_le c.isLt hW.2.2.1⟩)) * (∏ d : Fin W.negLen, lowerMinorPoly m r s (d.val + 1)
    (le_trans d.isLt (le_trans (le_add_left W.negLen W.posLen) hW.2.2.2.2.1)) (le_trans d.isLt
    hW.2.2.2.1) ^ (if hd1 : d.val + 1 < W.negLen then subGuard (W.negPart ⟨d.val, lt_of_lt_of_le
    d.isLt hW.2.2.2.1⟩) (W.negPart ⟨d.val + 1, lt_of_lt_of_le hd1 hW.2.2.2.1⟩) (hW.2.1 (show
    (⟨d.val, _⟩ : Fin s) ≤ ⟨d.val + 1, _⟩ from le_succ d.val)) else W.negPart ⟨d.val,
    lt_of_lt_of_le d.isLt hW.2.2.2.1⟩))
private theorem algHom_det_eq_one {σ : Type*} {d : ℕ} (φ : MvPolynomial σ ℂ →ₐ[ℂ] ℂ) (M : Matrix
    (Fin d) (Fin d) (MvPolynomial σ ℂ)) (hM : ∀ u v : Fin d, φ (M u v) = if u = v then 1 else 0) :
    φ M.det = 1 := by
  let ψ : MvPolynomial σ ℂ →+* ℂ := φ.toRingHom
  change ψ M.det = 1
  rw [RingHom.map_det ψ M]
  have hm : ψ.mapMatrix M = 1 := Matrix.ext fun u v => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    exact hM u v
  rw [hm, det_one]
/-- Nonvanishing of every admissible Kashiwara--Vergne highest-weight polynomial `v_W`. -/
theorem highestWeightPoly_ne_zero {m r s : ℕ} (W : WeightPair m r s) (hW : IsAdmissibleWeight W) :
    highestWeightPoly W hW ≠ 0 := by
  let B₀ : BimodulePair m r s := ⟨Matrix.of fun i a => if i.val = a.val then 1 else 0, Matrix.of
    fun i b => if (Fin.rev i).val = b.val then 1 else 0⟩
  have hval_ite : ∀ {d : ℕ} (u v : Fin d),
      (if u.val = v.val then (1 : ℂ) else 0) = if u = v then 1 else 0 := fun u v =>
    if huv : u = v then by simp [huv]
    else by simp only [huv, show u.val ≠ v.val from fun h => huv (Fin.ext h), ↓reduceIte]
  have hup : ∀ (d : ℕ) (hdm : d ≤ m) (hdr : d ≤ r), evalBimodule B₀ (upperMinorPoly m r s d hdm
    hdr) = 1 := fun d hdm hdr => algHom_det_eq_one (evalBimodule B₀) _ fun u v => by
      rw [of_apply, evalBimodule_holoVar]
      exact hval_ite u v
  have hlow : ∀ (d : ℕ) (hdm : d ≤ m) (hds : d ≤ s), evalBimodule B₀ (lowerMinorPoly m r s d hdm
    hds) = 1 := fun d hdm hds => algHom_det_eq_one (evalBimodule B₀) _ fun u v => by
      rw [of_apply, evalBimodule_antiVar]
      change (if (Fin.rev (Fin.rev (⟨u.val, _⟩ : Fin m))).val = v.val then (1 : ℂ) else 0) = _
      rw [Fin.rev_rev]
      exact hval_ite u v
  intro h0
  have hev := congr_arg (evalBimodule B₀) h0
  rw [map_zero, highestWeightPoly, map_mul, map_prod, map_prod] at hev
  simp only [map_pow, hup, hlow, one_pow, Finset.prod_const_one, mul_one] at hev
  exact one_ne_zero hev
private theorem pderiv_pow_eq_zero {σ : Type*} (v : σ) (Q : MvPolynomial σ ℂ) (e : ℕ)
    (hQ : pderiv v Q = 0) : pderiv v (Q ^ e) = 0 := by
  induction e with
  | zero => rw [pow_zero, pderiv_one]
  | succ e ih => rw [pow_succ, pderiv_mul, ih, hQ, zero_mul, mul_zero, add_zero]
private theorem pderiv_prod_eq_zero {σ ι : Type*} (v : σ) (S : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ x ∈ S, pderiv v (f x) = 0) : pderiv v (∏ x ∈ S, f x) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, pderiv_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, hf a (Finset.mem_insert_self a S), ih (fun x hx => hf x
      (Finset.mem_insert_of_mem hx)), zero_mul, mul_zero, add_zero]
private theorem pderiv_det_eq_zero {σ : Type*} {d : ℕ} (v : σ) (M : Matrix (Fin d) (Fin d)
    (MvPolynomial σ ℂ)) (hM : ∀ u w : Fin d, pderiv v (M u w) = 0) : pderiv v M.det = 0 := by
  rw [det_apply, map_sum]
  refine sum_eq_zero fun π _ => ?_
  have hp : pderiv v (∏ u : Fin d, M (π u) u) = 0 := pderiv_prod_eq_zero v Finset.univ (fun u => M
    (π u) u) (fun u _ => hM (π u) u)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · simpa [hs] using hp
  · simpa [hs, Units.neg_smul] using hp
private def partExp {k r : ℕ} (hk : k ≤ r) (f : Fin r → ℕ) (hf : Antitone f) (c : Fin k) : ℕ := if
    hc1 : c.val + 1 < k then subGuard (f ⟨c.val, lt_of_lt_of_le c.isLt hk⟩) (f ⟨c.val + 1,
    lt_of_lt_of_le hc1 hk⟩) (hf (show (⟨c.val, _⟩ : Fin r) ≤ ⟨c.val + 1, _⟩ from le_succ c.val))
    else f ⟨c.val, lt_of_lt_of_le c.isLt hk⟩
/-- Pluriharmonicity of `highestWeightPoly W hW` under the signature depth bound $k + l \le m$. -/
theorem isPluriharmonic_highestWeightPoly {m r s : ℕ} (W : WeightPair m r s) (hW :
    IsAdmissibleWeight W) : IsPluriharmonic m r s (highestWeightPoly W hW) := by
  rw [IsPluriharmonic, mem_pluriharmonicSubmodule_iff]
  intro a b
  let fPos : Fin W.posLen → MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := fun c => upperMinorPoly m r
    s (c.val + 1) (le_trans c.isLt (le_trans (le_add_right W.posLen W.negLen) hW.2.2.2.2.1))
    (le_trans c.isLt hW.2.2.1) ^ partExp hW.2.2.1 W.posPart hW.1 c
  let fNeg : Fin W.negLen → MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := fun d => lowerMinorPoly m r
    s (d.val + 1) (le_trans d.isLt (le_trans (le_add_left W.negLen W.posLen) hW.2.2.2.2.1))
    (le_trans d.isLt hW.2.2.2.1) ^ partExp hW.2.2.2.1 W.negPart hW.2.1 d
  change mixedLaplacian m r s a b ((∏ c, fPos c) * (∏ d, fNeg d)) = 0
  rw [mixedLaplacian_apply]
  refine sum_eq_zero fun i _ => ?_
  have hPos_inr : pderiv (i, Sum.inr b) (∏ c, fPos c) = 0 := pderiv_prod_eq_zero (i, Sum.inr b)
    Finset.univ fPos fun c _ => pderiv_pow_eq_zero (i, Sum.inr b) _ _ (pderiv_det_eq_zero (i,
    Sum.inr b) _ fun u w => pderiv_X_of_ne fun h => Sum.inl_ne_inr (Prod.mk.inj h).2)
  rw [pderiv_mul, hPos_inr, zero_mul, zero_add]
  by_cases hi : i.val < W.posLen
  · have hrev_ge : W.negLen ≤ (Fin.rev i).val := by
      have hri := rev_val_sum i
      have hdepth := hW.2.2.2.2.1
      omega
    have hNeg_inr : pderiv (i, Sum.inr b) (∏ d, fNeg d) = 0 := pderiv_prod_eq_zero (i, Sum.inr b)
      Finset.univ fNeg fun d _ => pderiv_pow_eq_zero (i, Sum.inr b) _ _ (pderiv_det_eq_zero (i,
      Sum.inr b) _ fun u w => pderiv_X_of_ne fun h => by
            have hum : u.val < m := lt_of_lt_of_le u.isLt (le_trans d.isLt (le_trans (le_add_left
              W.negLen W.posLen) hW.2.2.2.2.1))
            have hrow : Fin.rev (⟨u.val, hum⟩ : Fin m) = i := (Prod.mk.inj h).1
            have heq : (⟨u.val, hum⟩ : Fin m) = Fin.rev i := by rw [← hrow, Fin.rev_rev]
            have hval : u.val = (Fin.rev i).val := congr_arg Fin.val heq
            have hu_lt := u.isLt
            have hd_lt := d.isLt
            omega)
    rw [hNeg_inr, mul_zero, map_zero]
  · have hPos_inl : pderiv (i, Sum.inl a) (∏ c, fPos c) = 0 := pderiv_prod_eq_zero (i, Sum.inl a)
      Finset.univ fPos fun c _ => pderiv_pow_eq_zero (i, Sum.inl a) _ _ (pderiv_det_eq_zero (i,
      Sum.inl a) _ fun u w => pderiv_X_of_ne fun h => by
            have hval : u.val = i.val := congr_arg Fin.val (Prod.mk.inj h).1
            have hu_lt := u.isLt
            have hc_lt := c.isLt
            omega)
    have hNeg_inl : pderiv (i, Sum.inl a) (∏ d, fNeg d) = 0 := pderiv_prod_eq_zero (i, Sum.inl a)
      Finset.univ fNeg fun d _ => pderiv_pow_eq_zero (i, Sum.inl a) _ _ (pderiv_det_eq_zero (i,
      Sum.inl a) _ fun u w => pderiv_X_of_ne fun h => Sum.inr_ne_inl (Prod.mk.inj h).2)
    rw [pderiv_mul, hPos_inl, zero_mul, zero_add, pderiv_comm (i, Sum.inl a) (i, Sum.inr b),
      hNeg_inl, map_zero, mul_zero]
private theorem isUnit_det_singleSlot (m : ℕ) (i₀ : Fin m) : IsUnit (diagonal (fun i : Fin m => if
    i = i₀ then (2 : ℂ) else 1)).det := by
  rw [det_diagonal]
  exact IsUnit.mk0 _ (prod_ne_zero_iff.mpr fun i _ =>
    if h : i = i₀ then by simp [h] else by simp [h])
private theorem prod_pow_eq_pow_sum {M ι : Type*} [CommMonoid M] (S : Finset ι) (x : M) (e : ι → ℕ)
    : (∏ i ∈ S, x ^ e i) = x ^ (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
private theorem sum_partExp {k r : ℕ} (hk : k ≤ r) (f : Fin r → ℕ) (hf : Antitone f) (x : ℕ) : (∑ c
    : Fin k, if x < c.val + 1 then partExp hk f hf c else 0) = if hx : x < k ∧ x < r then f ⟨x,
    hx.2⟩ else 0 := by
  have htel : ∀ (d i₀ : ℕ) (hi₀ : i₀ < k), i₀ + d + 1 = k → (∑ c : Fin k, if i₀ ≤ c.val then
    partExp hk f hf c else 0) = f ⟨i₀, lt_of_lt_of_le hi₀ hk⟩ := by
    intro d
    induction d with
    | zero =>
      intro i₀ hi₀ hd
      rw [sum_eq_single ⟨i₀, hi₀⟩
        (fun c _ hc => by
          have hne : c.val ≠ i₀ := fun h => hc (Fin.ext h)
          have hc_lt := c.isLt
          have hnot : ¬ (i₀ ≤ c.val) := by omega
          simp only [hnot, ↓reduceIte])
        (fun h => False.elim (h (mem_univ _)))]
      have hnot : ¬ (i₀ + 1 < k) := by omega
      simp only [le_refl, partExp, hnot, ↓reduceIte, ↓reduceDIte]
    | succ d ih =>
      intro i₀ hi₀ hd
      have hi1 : i₀ + 1 < k := by omega
      have hsplit : ∀ c : Fin k,
          (if i₀ ≤ c.val then partExp hk f hf c else 0) =
            (if c = ⟨i₀, hi₀⟩ then partExp hk f hf ⟨i₀, hi₀⟩ else 0) +
              (if i₀ + 1 ≤ c.val then partExp hk f hf c else 0) := fun c =>
        if hci : c = ⟨i₀, hi₀⟩ then by simp [hci]
        else by
          have hne : c.val ≠ i₀ := fun h => hci (Fin.ext h)
          have hiff : (i₀ ≤ c.val) ↔ (i₀ + 1 ≤ c.val) := by omega
          simp [hci, hiff]
      simp_rw [hsplit]
      rw [sum_add_distrib, sum_eq_single ⟨i₀, hi₀⟩ (fun c _ hc => by simp [hc]) (fun h =>
        False.elim (h (mem_univ _))), ih (i₀ + 1) hi1 (by omega)]
      simp only [↓reduceIte, partExp, hi1, ↓reduceDIte]
      rw [add_comm, add_subGuard_cancel]
  simp_rw [lt_succ_iff]
  by_cases hx : x < k
  · have hxr : x < r := lt_of_lt_of_le hx hk
    have hc : x < k ∧ x < r := ⟨hx, hxr⟩
    simp only [hc, and_self, ↓reduceDIte]
    obtain ⟨q, hq⟩ := exists_eq_add_of_le (succ_le_of_lt hx)
    exact htel q x hx (by omega)
  · have hc : ¬ (x < k ∧ x < r) := fun h => hx h.1
    simp only [hc, ↓reduceDIte]
    refine sum_eq_zero fun c _ => ?_
    have hc_lt := c.isLt
    have hnot : ¬ (x ≤ c.val) := by omega
    simp only [hnot, ↓reduceIte]
private theorem prod_perm_ite {d m : ℕ} (hdm : d ≤ m) (σ : Equiv.Perm (Fin m)) (i₀ : Fin m) (x : ℂ)
    : (∏ u : Fin d, if σ ⟨u.val, lt_of_lt_of_le u.isLt hdm⟩ = i₀ then x else 1) = if (σ.symm
    i₀).val < d then x else 1 := by
  by_cases hid : (σ.symm i₀).val < d
  · simp only [hid, ↓reduceIte]
    rw [prod_eq_single ⟨(σ.symm i₀).val, hid⟩ (fun u _ hu => by
        have hne : σ ⟨u.val, lt_of_lt_of_le u.isLt hdm⟩ ≠ i₀ := fun h =>
          hu (Fin.ext (congr_arg (@Fin.val m) ((σ.symm_apply_apply _).symm.trans
            (congr_arg σ.symm h))))
        simp only [hne, ↓reduceIte])
      (fun hi => False.elim (hi (mem_univ _)))]
    have hf : (⟨(σ.symm i₀).val, lt_of_lt_of_le hid hdm⟩ : Fin m) = σ.symm i₀ := Fin.ext rfl
    have heq : σ ⟨(σ.symm i₀).val, lt_of_lt_of_le hid hdm⟩ = i₀ := by rw [hf,
      Equiv.apply_symm_apply]
    simp only [heq, ↓reduceIte]
  · simp only [hid, ↓reduceIte]
    refine prod_eq_one fun u _ => ?_
    have hne : σ ⟨u.val, lt_of_lt_of_le u.isLt hdm⟩ ≠ i₀ := fun h => by
      have hf : (⟨u.val, lt_of_lt_of_le u.isLt hdm⟩ : Fin m) = σ.symm i₀ :=
        (σ.symm_apply_apply _).symm.trans (congr_arg σ.symm h)
      exact hid ((congr_arg Fin.val hf) ▸ u.isLt)
    simp only [hne, ↓reduceIte]
private theorem algHom_det_row_scale {σ : Type*} {d : ℕ} (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ
    ℂ) (M : Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ)) (sc : Fin d → ℂ) (hM : ∀ u v : Fin d, φ (M u
    v) = C (sc u) * M u v) : φ M.det = C (∏ u : Fin d, sc u) * M.det := by
  let ψ : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ := φ.toRingHom
  change ψ M.det = _
  rw [RingHom.map_det ψ M]
  have hmat : ψ.mapMatrix M = diagonal (fun u => C (sc u)) * M := Matrix.ext fun u v => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, sum_eq_single u (fun w _ hwu
        => by simp [diagonal_apply_ne _ hwu.symm]) (fun hu => False.elim (hu (mem_univ u)))]
      simp only [ψ, diagonal_apply_eq]
      exact hM u v
  rw [hmat, det_mul, det_diagonal, ← map_prod]
private theorem algHom_prod_pow_scale {σ ι : Type*} [Fintype ι] (φ : MvPolynomial σ ℂ →ₐ[ℂ]
    MvPolynomial σ ℂ) (f : ι → MvPolynomial σ ℂ) (p : ι → Prop) [DecidablePred p] (x : ℂ) (e : ι →
    ℕ) (hf : ∀ i : ι, φ (f i) = C (if p i then x else 1) * f i) : φ (∏ i : ι, f i ^ e i) = C (x ^
    (∑ i : ι, if p i then e i else 0)) * ∏ i : ι, f i ^ e i := by
  rw [map_prod, ← prod_pow_eq_pow_sum, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [map_pow, hf i, mul_pow, ← map_pow]
  congr 2
  exact if hpi : p i then by simp only [hpi, ↓reduceIte]
    else by simp only [hpi, ↓reduceIte, one_pow, pow_zero]
/-- Diagonal slot-scaling eigenvalue law $L_{D_{i_0}}(v_W) = 2^{\mu(W)_{i_0}} v_W$ at $i_0$. -/
theorem glLeftPoly_slot_highestWeight {m r s : ℕ} (W : WeightPair m r s) (hW : IsAdmissibleWeight
    W) (i₀ : Fin m) (hg : IsUnit (diagonal (fun i : Fin m => if i = i₀ then (2 : ℂ) else 1)).det) :
    glLeftPoly (diagonal (fun i : Fin m => if i = i₀ then (2 : ℂ) else 1)) hg (highestWeightPoly W
    hW) = zpowGuard (2 : ℂ) two_ne_zero (fullWeight W i₀) • highestWeightPoly W hW := by
  let g := diagonal (fun i : Fin m => if i = i₀ then (2 : ℂ) else 1)
  let gInv := diagonal (fun i : Fin m => if i = i₀ then (2 : ℂ)⁻¹ else 1)
  have hmul : g * gInv = 1 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, sum_eq_single i (fun k _ hki => by simp [g, diagonal_apply_ne _
      hki.symm]) (fun hi => False.elim (hi (mem_univ i)))]
    by_cases hij : i = j
    · subst hij
      simp only [g, gInv, diagonal_apply_eq, Matrix.one_apply_eq]
      exact if hi : i = i₀ then by simp [hi] else by simp [hi]
    · simp [g, gInv, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinv : matInvGuard g hg = gInv := matInvGuard_eq_of_mul_eq_one g gInv hg hmul
  have hup : ∀ (d : ℕ) (hdm : d ≤ m) (hdr : d ≤ r), glLeftPoly g hg (upperMinorPoly m r s d hdm
    hdr) = C (if i₀.val < d then (2 : ℂ) else 1) * upperMinorPoly m r s d hdm hdr := fun d hdm hdr
    => (algHom_det_row_scale (glLeftPoly g hg) _ (fun u => if (Equiv.refl (Fin m)) ⟨u.val,
    lt_of_lt_of_le u.isLt hdm⟩ = i₀ then (2 : ℂ) else 1) fun u v => by
        simp only [of_apply, glLeftPoly_holoVar, Equiv.refl_apply, g]
        rw [sum_eq_single ⟨u.val, lt_of_lt_of_le u.isLt hdm⟩ (fun k _ hk => by
          rw [diagonal_apply_ne _ hk.symm, map_zero, zero_mul])
          (fun hu => False.elim (hu (mem_univ _))), diagonal_apply_eq]
        exact if hu0 : (⟨u.val, lt_of_lt_of_le u.isLt hdm⟩ : Fin m) = i₀ then by simp [hu0]
          else by simp [hu0]).trans
      (congr_arg (· * upperMinorPoly m r s d hdm hdr)
        (congr_arg C (prod_perm_ite hdm (Equiv.refl (Fin m)) i₀ 2)))
  have hlow : ∀ (d : ℕ) (hdm : d ≤ m) (hds : d ≤ s), glLeftPoly g hg (lowerMinorPoly m r s d hdm
    hds) = C (if (Fin.rev i₀).val < d then (2 : ℂ)⁻¹ else 1) * lowerMinorPoly m r s d hdm hds :=
    fun d hdm hds => (algHom_det_row_scale (glLeftPoly g hg) _ (fun u => if Fin.revPerm ⟨u.val,
    lt_of_lt_of_le u.isLt hdm⟩ = i₀ then (2 : ℂ)⁻¹ else 1) fun u v => by
        simp only [of_apply, glLeftPoly_antiVar, hinv, Fin.revPerm_apply, gInv]
        rw [sum_eq_single (Fin.rev ⟨u.val, lt_of_lt_of_le u.isLt hdm⟩) (fun l _ hl => by
          rw [diagonal_apply_ne _ hl, map_zero, zero_mul])
          (fun hu => False.elim (hu (mem_univ _))), diagonal_apply_eq]).trans
      (congr_arg (· * lowerMinorPoly m r s d hdm hds)
        (congr_arg C (prod_perm_ite hdm Fin.revPerm i₀ (2 : ℂ)⁻¹)))
  let ePos := partExp hW.2.2.1 W.posPart hW.1
  let eNeg := partExp hW.2.2.2.1 W.negPart hW.2.1
  let mPos : Fin W.posLen → MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := fun c => upperMinorPoly m r
    s (c.val + 1) (le_trans c.isLt (le_trans (le_add_right W.posLen W.negLen) hW.2.2.2.2.1))
    (le_trans c.isLt hW.2.2.1)
  let mNeg : Fin W.negLen → MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := fun d => lowerMinorPoly m r
    s (d.val + 1) (le_trans d.isLt (le_trans (le_add_left W.negLen W.posLen) hW.2.2.2.2.1))
    (le_trans d.isLt hW.2.2.2.1)
  let Q_pos := ∏ c : Fin W.posLen, mPos c ^ ePos c
  let Q_neg := ∏ d : Fin W.negLen, mNeg d ^ eNeg d
  change glLeftPoly g hg (Q_pos * Q_neg) = zpowGuard (2 : ℂ) two_ne_zero (fullWeight W i₀) • (Q_pos
    * Q_neg)
  rw [map_mul, Algebra.smul_def, algebraMap_eq, algHom_prod_pow_scale (glLeftPoly g hg) mPos (fun c
    => i₀.val < c.val + 1) 2 ePos (fun c => hup (c.val + 1) _ _), algHom_prod_pow_scale (glLeftPoly
    g hg) mNeg (fun d => (Fin.rev i₀).val < d.val + 1) (2 : ℂ)⁻¹ eNeg (fun d => hlow (d.val + 1) _
    _), sum_partExp hW.2.2.1 W.posPart hW.1 i₀.val, sum_partExp hW.2.2.2.1 W.negPart hW.2.1
    (Fin.rev i₀).val]
  let P_exp := if hi : i₀.val < W.posLen ∧ i₀.val < r then W.posPart ⟨i₀.val, hi.2⟩ else 0
  let N_exp := if hr : (Fin.rev i₀).val < W.negLen ∧ (Fin.rev i₀).val < s then W.negPart ⟨(Fin.rev
    i₀).val, hr.2⟩ else 0
  have hzpow : (2 : ℂ) ^ P_exp * ((2 : ℂ)⁻¹) ^ N_exp = zpowGuard (2 : ℂ) two_ne_zero (fullWeight W
    i₀) := by
    have hcast : ∀ (p : Prop) [Decidable p] (t : p → ℕ),
        (if h : p then (t h : ℤ) else 0) = ((if h : p then t h else 0 : ℕ) : ℤ) :=
      fun p _ t => if hp : p then by simp [hp] else by simp [hp]
    have hfw : fullWeight W i₀ = (P_exp : ℤ) + (-(N_exp : ℤ)) := by
      unfold fullWeight
      rw [hcast, hcast, sub_eq_add_neg]
    rw [hfw, zpowGuard_add, zpowGuard_natCast]
    congr 1
    refine mul_right_cancel₀ (pow_ne_zero N_exp two_ne_zero) ?_
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, ← zpowGuard_natCast (2 : ℂ) two_ne_zero, ←
      zpowGuard_add, neg_add_cancel, zpowGuard_zero]
  rw [← hzpow, C_mul]
  ring
/-- Linear independence of `highestWeightPoly` over any finite set of admissible weight pairs. -/
theorem highestWeight_linearIndependent {m r s : ℕ} (S : Finset (WeightPair m r s)) (hS : ∀ W ∈ S,
    IsAdmissibleWeight W) : LinearIndependent ℂ (fun W : S => highestWeightPoly W.1 (hS W.1 W.2))
    := by
  classical
  rw [linearIndependent_iff']
  intro U c hlin x hx
  revert c x
  induction U using Finset.strongInduction with
  | H U ih =>
    intro c hlin x hx
    by_contra hcx
    by_cases hex : ∃ y ∈ U, y ≠ x ∧ c y ≠ 0
    · obtain ⟨y, hyU, hyx, _⟩ := hex
      have hne_wt : fullWeight y.1 ≠ fullWeight x.1 := fun h => hyx (Subtype.ext
        (fullWeight_injective (hS y.1 y.2) (hS x.1 x.2) h))
      have hex_i : ∃ i₀ : Fin m, fullWeight y.1 i₀ ≠ fullWeight x.1 i₀ := by
        by_contra hall
        exact hne_wt (funext fun i₀ => Decidable.byContradiction fun hne_i => hall ⟨i₀, hne_i⟩)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let g := diagonal (fun i : Fin m => if i = i₀ then (2 : ℂ) else 1)
      have hg : IsUnit g.det := isUnit_det_singleSlot m i₀
      let eig : WeightPair m r s → ℂ := fun W => zpowGuard (2 : ℂ) two_ne_zero (fullWeight W i₀)
      have hact : (glLeftPoly g hg).toLinearMap
          (∑ z ∈ U, c z • highestWeightPoly z.1 (hS z.1 z.2)) = 0 := by rw [hlin, map_zero]
      rw [map_sum] at hact
      have hact' : (∑ z ∈ U, (c z * eig z.1) • highestWeightPoly z.1 (hS z.1 z.2)) = 0 := by
        rw [← hact]
        refine sum_congr rfl fun z _ => ?_
        rw [AlgHom.toLinearMap_apply, map_smul, glLeftPoly_slot_highestWeight, smul_smul]
      have hsub : (∑ z ∈ U, (c z * (eig z.1 - eig y.1)) • highestWeightPoly z.1 (hS z.1 z.2)) = 0
        := by
        have hdiff : (∑ z ∈ U, ((c z * eig z.1) • highestWeightPoly z.1 (hS z.1 z.2) - eig y.1 • (c
          z • highestWeightPoly z.1 (hS z.1 z.2)))) = 0 := by rw [sum_sub_distrib, hact', ←
          smul_sum, hlin, smul_zero, sub_zero]
        rw [← hdiff]
        refine sum_congr rfl fun z _ => ?_
        rw [smul_smul, ← sub_smul]
        congr 1
        ring
      have herase : (∑ z ∈ U.erase y, (c z * (eig z.1 - eig y.1)) • highestWeightPoly z.1 (hS z.1
        z.2)) = 0 := by
        have hsplit := Finset.add_sum_erase U (fun z => (c z * (eig z.1 - eig y.1)) •
          highestWeightPoly z.1 (hS z.1 z.2)) hyU
        rw [sub_self, mul_zero, zero_smul, zero_add] at hsplit
        exact hsplit.trans hsub
      have hzero := ih (U.erase y) (Finset.erase_ssubset hyU) (fun z => c z * (eig z.1 - eig y.1))
        herase x (Finset.mem_erase.mpr ⟨hyx.symm, hx⟩)
      have heig_ne : eig x.1 - eig y.1 ≠ 0 := sub_ne_zero.mpr fun heq => hi₀
        (zpowGuard_two_injective heq.symm)
      exact hcx ((mul_eq_zero.mp hzero).resolve_right heig_ne)
    · have hsingle : (∑ z ∈ U, c z • highestWeightPoly z.1 (hS z.1 z.2)) = c x • highestWeightPoly
        x.1 (hS x.1 x.2) := by
        refine sum_eq_single x (fun z hz hzx => ?_) (fun hnx => False.elim (hnx hx))
        have hcz : c z = 0 := Decidable.byContradiction fun hnz => hex ⟨z, hz, hzx, hnz⟩
        rw [hcz, zero_smul]
      rw [hsingle] at hlin
      exact highestWeightPoly_ne_zero x.1 (hS x.1 x.2) ((smul_eq_zero.mp hlin).resolve_left hcx)
/-! ### Section 5: Hypothesis-Sharpness Counterexamples and Obstructions -/
/-- Sharpness 1a: For $m \ge 1$, $\Delta_{a, b}(\tau_{a, b}) = m$ (not pluriharmonic). -/
theorem traceQuad_not_pluriharmonic {m r s : ℕ} (hm : 1 ≤ m) (a : Fin r) (b : Fin s) :
    mixedLaplacian m r s a b (traceQuad m r s a b) = C (m : ℂ) ∧ ¬ IsPluriharmonic m r s (traceQuad
    m r s a b) := by
  have hm_eq : mixedLaplacian m r s a b (traceQuad m r s a b) = C (m : ℂ) := by
    simpa using mixedLaplacian_traceQuad m r s a a b b
  refine ⟨hm_eq, fun h => ?_⟩
  have h0 := mem_pluriharmonicSubmodule_iff.mp h a b
  rw [hm_eq] at h0
  have hc := congr_arg constantCoeff h0
  simp at hc
  omega
/-- Row-wise column-trace quadratic $\rho_i = \sum_{a : \mathrm{Fin}\,r} z_{i, a} w_{i, a}$. -/
noncomputable def rowColTrace (m r : ℕ) (i : Fin m) : MvPolynomial (Fin m × (Fin r ⊕ Fin r)) ℂ := ∑
    a : Fin r, holoVar m r r i a * antiVar m r r i a
/-- Every row-wise column-trace quadratic `rowColTrace m r i` has bi-degree `(1, 1)`. -/
theorem rowColTrace_mem_bideg (m r : ℕ) (i : Fin m) :
    rowColTrace m r i ∈ bidegSubmodule m r r 1 1 := by
  refine Submodule.sum_mem _ fun a _ => ?_
  simpa using bidegSubmodule_mul (holoVar_mem_bideg m r r i a) (antiVar_mem_bideg m r r i a)
/-- Sharpness 1b: For $r \ge 1$, $\sum_a \Delta_{a, a}(\rho_i) = r$ (not pluriharmonic). -/
theorem rowColTrace_not_pluriharmonic {m r : ℕ} (hr : 1 ≤ r) (i : Fin m) : (∑ a : Fin r,
    mixedLaplacian m r r a a (rowColTrace m r i)) = C (r : ℂ) ∧ ¬ IsPluriharmonic m r r
    (rowColTrace m r i) := by
  have hsum : (∑ a : Fin r, mixedLaplacian m r r a a (rowColTrace m r i)) = C (r : ℂ) := by
    have hper : ∀ a : Fin r, mixedLaplacian m r r a a (rowColTrace m r i) = 1 := fun a => by
      rw [rowColTrace, map_sum, sum_eq_single a
        (fun a' _ ha' => by
          rw [mixedLaplacian_pair_var]
          simp [ha'])
        (fun ha => False.elim (ha (mem_univ a))), mixedLaplacian_pair_var]
      simp
    simp_rw [hper]
    simp
  refine ⟨hsum, fun h => ?_⟩
  have hz : (∑ a : Fin r, mixedLaplacian m r r a a (rowColTrace m r i)) = 0 := sum_eq_zero fun a _
    => mem_pluriharmonicSubmodule_iff.mp h a a
  rw [hsum] at hz
  have hc := congr_arg constantCoeff hz
  simp at hc
  omega
/-- Sharpness 2a: Any $k \times k$ holomorphic minor with $k > m$ vanishes identically. -/
theorem minor_det_eq_zero_of_gt_rank {m r s k : ℕ} (hmk : m < k) (rowMap : Fin k → Fin m) (colMap :
    Fin k → Fin r) : (Matrix.of fun u v : Fin k => holoVar m r s (rowMap u) (colMap v)).det = 0 :=
    by
  obtain ⟨u₁, u₂, hu, hrow⟩ := Fintype.exists_ne_map_eq_of_card_lt rowMap (by simpa using hmk)
  refine det_zero_of_row_eq hu (funext fun v => ?_)
  simp [hrow]
/-- Sharpness 2b: At $(2, 2, 2)$ ($k + l = 3$), $\Delta^+_2(Z) \Delta^-_1(W)$ is non-harmonic. -/
theorem depth_overflow_not_pluriharmonic : upperMinorPoly 2 2 2 2 (le_refl 2) (le_refl 2) *
    lowerMinorPoly 2 2 2 1 (by decide) (by decide) ≠ 0 ∧ ¬ IsPluriharmonic 2 2 2 (upperMinorPoly 2
    2 2 2 (le_refl 2) (le_refl 2) * lowerMinorPoly 2 2 2 1 (by decide) (by decide)) := by
  have hup : upperMinorPoly 2 2 2 2 (le_refl 2) (le_refl 2) = holoVar 2 2 2 0 0 * holoVar 2 2 2 1 1
    - holoVar 2 2 2 0 1 * holoVar 2 2 2 1 0 := det_fin_two _
  have hlow : lowerMinorPoly 2 2 2 1 (by decide) (by decide) = antiVar 2 2 2 1 0 := det_fin_one _
  refine ⟨?_, ?_⟩
  · intro h0
    have hev := congr_arg (evalBimodule groundPairTwo) h0
    rw [hup, hlow, map_zero] at hev
    simp only [map_mul, map_sub, evalBimodule_holoVar, evalBimodule_antiVar, groundPairTwo,
      of_apply, Fin.val_zero, Fin.val_one] at hev
    have hre := congr_arg Complex.re hev
    norm_num at hre
  · intro hph
    have h0 := mem_pluriharmonicSubmodule_iff.mp hph 0 0
    rw [hup, hlow, mixedLaplacian_apply, Fin.sum_univ_two] at h0
    simp only [holoVar, antiVar, map_sub, pderiv_mul, pderiv_X, Pi.single_apply, Prod.mk.injEq,
      reduceCtorEq, and_false, and_true, ↓reduceIte, one_ne_zero, zero_ne_one] at h0
    have hev := congr_arg (evalBimodule groundPairTwo) h0
    simp only [map_add, map_zero, evalBimodule, groundPairTwo] at hev
    have hre := congr_arg Complex.re hev
    norm_num [aeval_X] at hre
/-- Non-contragredient covariant left polynomial substitution $(Z, W) \mapsto (g Z, g W)$. -/
noncomputable def covariantLeftPoly {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) : MvPolynomial (Fin
    m × (Fin r ⊕ Fin s)) ℂ →ₐ[ℂ] MvPolynomial (Fin m × (Fin r ⊕ Fin s)) ℂ := aeval fun idx =>
  match idx.2 with
  | Sum.inl a => ∑ k : Fin m, C (g idx.1 k) * holoVar m r s k a
  | Sum.inr b => ∑ l : Fin m, C (g idx.1 l) * antiVar m r s l b
/-- Action of `covariantLeftPoly g` on `holoVar`. -/
@[scoped simp] theorem covariantLeftPoly_holoVar {m r s : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (i :
    Fin m) (a : Fin r) : covariantLeftPoly g (holoVar m r s i a) = ∑ k : Fin m, C (g i k) * holoVar
    m r s k a := by simp [covariantLeftPoly, holoVar]
/-- Sharpness 3: Non-unitary scaling $g = \mathrm{diag}(2, 1)$ breaks pluriharmonicity. -/
theorem covariantLeftPoly_not_stable : ∃ g : Matrix (Fin 2) (Fin 2) ℂ, IsUnit g.det ∧ gᴴ * g ≠ 1 ∧
    IsPluriharmonic 2 2 2 (tracelessQuad 2 2 2 0 1 0 0) ∧ ¬ IsPluriharmonic 2 2 2
    (covariantLeftPoly g (tracelessQuad 2 2 2 0 1 0 0)) := by
  let g : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i => if i = 0 then 2 else 1
  refine ⟨g, isUnit_det_singleSlot 2 0, ?_, isPluriharmonic_tracelessQuad 2 2 2 0 1 0 0, ?_⟩
  · intro h1
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => Complex.re (M 0 0)) h1
    simp only [g, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, diagonal_apply,
      Matrix.one_apply_eq, one_ne_zero, ↓reduceIte] at h00
    norm_num at h00
  · intro hph
    have h0 := mem_pluriharmonicSubmodule_iff.mp hph 0 0
    have hexp : covariantLeftPoly g (tracelessQuad 2 2 2 0 1 0 0) = (4 : ℂ) • (holoVar 2 2 2 0 0 *
      antiVar 2 2 2 0 0) - holoVar 2 2 2 1 0 * antiVar 2 2 2 1 0 := by
      rw [tracelessQuad, map_sub, map_mul, map_mul, Algebra.smul_def, algebraMap_eq]
      simp only [covariantLeftPoly, holoVar, antiVar, aeval_X, Fin.sum_univ_two, g, diagonal_apply,
        one_ne_zero, zero_ne_one, ↓reduceIte, map_zero, map_one, zero_mul, one_mul, add_zero,
        zero_add]
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num,
        map_natCast, map_natCast]
      ring
    rw [hexp, map_sub, map_smul, mixedLaplacian_pair_var, mixedLaplacian_pair_var] at h0
    simp only [and_self, ↓reduceIte] at h0
    have hc := congr_arg constantCoeff h0
    simp at hc
    norm_num at hc
/-! ### Section 6: Closed Ground Realizations at Signatures (2, 2, 2) and (3, 2, 2) -/
private theorem antitone_fin2_of_le {f : Fin 2 → ℕ} (h : f 1 ≤ f 0) : Antitone f := fun i j hij =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => le_refl _
  | ⟨0, _⟩, ⟨1, _⟩ => h
  | ⟨1, _⟩, ⟨0, _⟩ => absurd (show 1 ≤ 0 from hij) (by decide)
  | ⟨1, _⟩, ⟨1, _⟩ => le_refl _
/-- Closed ground verification of matrix entries and bilinear contraction on `groundPairTwo`. -/
theorem groundPairTwo_entries : (groundPairTwo).holoMat 0 1 = 1 + 3 * Complex.I ∧
    (groundPairTwo).antiMat 1 0 = 5 - Complex.I ∧ bilinearPair groundPairTwo 0 0 = 17 + 13 *
    Complex.I := by
  refine ⟨Complex.ext (by simp [groundPairTwo]) (by norm_num [groundPairTwo]), Complex.ext
    (by norm_num [groundPairTwo]) (by simp [groundPairTwo]), Complex.ext ?_ ?_⟩
  · simp [bilinearPair, groundPairTwo, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [bilinearPair, groundPairTwo, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
/-- Closed ground verification of entries and Hermitian Gram pairing on `groundPairThree`. -/
theorem groundPairThree_entries : (groundPairThree).holoMat 2 1 = 5 + 3 * Complex.I ∧
    (groundPairThree).antiMat 2 1 = 9 - 3 * Complex.I ∧ hermitianGram groundPairThree 0 0 = 30 - 42
    * Complex.I := by
  refine ⟨Complex.ext (by norm_num [groundPairThree]) (by norm_num [groundPairThree]), Complex.ext
    (by norm_num [groundPairThree]) (by norm_num [groundPairThree]), Complex.ext ?_ ?_⟩
  · simp [hermitianGram, groundPairThree, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · simp [hermitianGram, groundPairThree, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
/-- Closed ground admissibility proof for `groundWeightTwo` at signature $(2, 2, 2)$. -/
theorem admissible_groundWeightTwo : IsAdmissibleWeight groundWeightTwo := ⟨antitone_fin2_of_le
    (by decide), antitone_fin2_of_le (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide)⟩
/-- Closed ground admissibility proof for `groundWeightThree` at signature $(3, 2, 2)$. -/
theorem admissible_groundWeightThree : IsAdmissibleWeight groundWeightThree := ⟨antitone_fin2_of_le
    (by decide), antitone_fin2_of_le (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide)⟩
/-- Closed ground summary of parts, depth sum, and Weyl dimension $6$ for `groundWeightTwo`. -/
theorem groundWeightTwo_summary : (groundWeightTwo).posPart 0 = 3 ∧ (groundWeightTwo).negPart 0 = 2
    ∧ (groundWeightTwo).posLen + (groundWeightTwo).negLen = 2 ∧ weylDim ℂ (fullWeight
    groundWeightTwo) = 6 := by
  refine ⟨by decide, by decide, by decide, mul_right_cancel₀ (weylDenom_ne_zero ℂ 2) ?_⟩
  rw [weylDim_mul_denom]
  simp only [weylNum, weylDenom, Fin.prod_univ_two, fullWeight, groundWeightTwo, Fin.val_zero,
    Fin.val_one]
  norm_num [Fin.rev]
/-- Closed ground summary of parts, depth sum, and Weyl dimension $64$ for `groundWeightThree`. -/
theorem groundWeightThree_summary : (groundWeightThree).posPart 1 = 1 ∧ (groundWeightThree).negPart
    0 = 2 ∧ (groundWeightThree).posLen + (groundWeightThree).negLen = 3 ∧ weylDim ℂ (fullWeight
    groundWeightThree) = 64 := by
  refine ⟨by decide, by decide, by decide, mul_right_cancel₀ (weylDenom_ne_zero ℂ 3) ?_⟩
  rw [weylDim_mul_denom]
  simp only [weylNum, weylDenom, Fin.prod_univ_three, fullWeight, groundWeightThree, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num [Fin.rev]
end RepresentationTheory.WeilRepresentation.VergneHarmonicPoly
