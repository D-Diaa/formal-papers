/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Similitude Group, Root Datum $C_2$, and Weyl Group $W(C_2) \cong D_8$

Foundational algebraic and $p$-adic group structure for $\mathrm{GSp}_4(\mathbb{Q}_p)$ and its
root datum of type $C_2$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Symplectic Similitude Group $\mathrm{GSp}_4(K)$ and Subgroups**:
   constructs `CartanGSp4 K` over any field $K$ with explicit group inversion, similitude
   homomorphism `cartanSimHom`, transpose anti-involution `cartanTranspose`, diagonal torus
   `cartanDiag`, unipotent radical `cartanUnipMat` / `cartanUnipotentSubgroup`, upper-triangular
   Borel `cartanBorelSubgroup`, and hyperspecial maximal compact subgroup
   $K_p = \mathrm{GSp}_4(\mathbb{Z}_p)$ (`cartanCompactSubgroup`).
2. **Root Datum of Type $C_2$ and Weyl Group $W(C_2) \cong D_8$**:
   defines the cocharacter lattice $X_*(T) \cong \mathbb{Z}^3$, character lattice
   $X^*(T) \cong \mathbb{Z}^3$, positive roots $\Phi^+$ and coroots $\Phi^{\vee,+}$,
   sum of positive roots $2\rho = (4, 2, -3)$, the $8$-element Weyl group `CartanWeyl` with
   explicit isomorphism `CartanWeyl ≃* DihedralGroup 4`, Coxeter length, sign homomorphism,
   Poincaré polynomial $W(t) = (1 + t)^2(1 + t^2)$, and matrix lifts inside $K_p$.
3. **Cartan Representatives and Dominant Cone $X_*(T)^+$**:
   defines $t_\lambda = \mathrm{diag}(p^a, p^b, p^{c-a}, p^{c-b}) \in \mathrm{GSp}_4(\mathbb{Q}_p)$,
   proves that Weyl matrix conjugation realizes the $W(C_2)$-action on cocharacters, characterizes
   dominance equivalently by contraction of $N(\mathbb{Z}_p)$, and proves existence and uniqueness
   of dominant $W(C_2)$-conjugates.

## Main definitions

* `cartanVec4`, `cartanMat4`, `cartanSympJ`, `CartanIsGSp4`, `CartanGSp4`, `cartanSimHom`,
  `cartanTranspose`, `cartanDiag`, `cartanUnipMat`, `cartanBorelSubgroup`,
  `cartanUnipotentSubgroup`, `cartanCompactSubgroup`.
* `CartanCochar`, `CartanChar`, `cartanPairing`, `CartanPosRoot`, `cartanTwoRho`,
  `CartanWeyl`, `cartanWeylEquivDihedral`, `cartanWeylLength`, `cartanWeylSign`,
  `cartanWeylAddEquiv`, `cartanWeylActChar`, `cartanWeylInvRootPos`, `cartanWeylMat`.
* `cartanPrimeUnit`, `cartanCocharMat`, `CartanIsDominant`, `CartanDomCochar`, `cartanDomRep`.

## Main results

* `cartanSympJ_identities`, `cartanTranspose_laws`, `cartanDiag_mul_and_transpose`,
  `cartanUnipMat_laws`, `cartanDiag_conj_unipMat`, `cartanBorel_factor`,
  `cartanUnipMat_mem_compact_iff`.
* `cartan_matrix_C2`, `cartanWeyl_card`, `cartanWeyl_poincare_poly`,
  `cartanPairing_weyl_invariant`, `cartanWeylLength_eq_invCount`, `cartanWeylMat_mem_compact`.
* `cartanCocharMat_hom`, `cartanCocharMat_mem_compact_iff`, `cartanWeylMat_conj_cochar`,
  `cartanIsDominant_iff`, `cartanIsDominant_iff_contractive`,
  `cartan_existsUnique_dominant_conjugate`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5--69, doi:10.1007/bf02684781.
* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Publications of the
  Ramanujan Institute **2** (1971); Springer reprint (2026), doi:10.1007/978-3-032-15671-6.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer-Verlag, Berlin, 2007, Ch. 1--2, doi:10.1007/978-3-540-73324-9.

## Tags

GSp(4), symplectic similitude, root datum C2, Weyl group, dihedral group, dominant cocharacters
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. $\mathrm{GSp}_4$, Maximal Compact Subgroup $K_p$, Torus $T$, and Borel $B = T N$ -/

section GSp4Group

/-- Constructor-reducible $4$-vector builder on `Fin 4`. -/
@[expose]
def cartanVec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

/-- Entry evaluation equations for `cartanVec4`. -/
theorem cartanVec4_eval {α : Type*} (a0 a1 a2 a3 : α) :
    cartanVec4 a0 a1 a2 a3 0 = a0 ∧ cartanVec4 a0 a1 a2 a3 1 = a1 ∧
      cartanVec4 a0 a1 a2 a3 2 = a2 ∧ cartanVec4 a0 a1 a2 a3 3 = a3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Constructor-reducible $4 \times 4$ matrix builder from four explicit rows. -/
@[expose]
def cartanMat4 {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) : Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j ↦ cartanVec4 (r0 j) (r1 j) (r2 j) (r3 j) i

/-- Entry evaluation equation for `cartanMat4`. -/
@[simp]
theorem cartanMat4_apply {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) (i j : Fin 4) :
    cartanMat4 r0 r1 r2 r3 i j = cartanVec4 (r0 j) (r1 j) (r2 j) (r3 j) i := rfl

/-- Standard skew-symmetric form $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$. -/
@[expose]
def cartanSympJ (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  cartanMat4 (cartanVec4 0 0 1 0) (cartanVec4 0 0 0 1)
    (cartanVec4 (-1) 0 0 0) (cartanVec4 0 (-1) 0 0)

/-- Explicit row formula for `cartanSympJ`. -/
theorem cartanSympJ_eq (R : Type*) [Ring R] :
    cartanSympJ R = cartanMat4 (cartanVec4 0 0 1 0) (cartanVec4 0 0 0 1)
      (cartanVec4 (-1) 0 0 0) (cartanVec4 0 (-1) 0 0) := rfl

/-- Symplectic similitude condition $g^T J g = \mu J$. -/
@[expose]
def CartanIsGSp4 {R : Type*} [Ring R] (g : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  gᵀ * cartanSympJ R * g = μ • cartanSympJ R

/-- Characterization of the symplectic similitude predicate `CartanIsGSp4`. -/
theorem cartanIsGSp4_iff {R : Type*} [Ring R] (g : Matrix (Fin 4) (Fin 4) R) (μ : R) :
    CartanIsGSp4 g μ ↔ gᵀ * cartanSympJ R * g = μ • cartanSympJ R := Iff.rfl

/-- Symplectic form identities: $J^T = -J$, $J^2 = -I_4$, $(-J) J = I_4$, $J (-J) = I_4$. -/
theorem cartanSympJ_identities (R : Type*) [CommRing R] :
    (cartanSympJ R)ᵀ = -cartanSympJ R ∧
      cartanSympJ R * cartanSympJ R = -(1 : Matrix (Fin 4) (Fin 4) R) ∧
      (-cartanSympJ R) * cartanSympJ R = 1 ∧
      cartanSympJ R * (-cartanSympJ R) = 1 := by
  have hT : (cartanSympJ R)ᵀ = -cartanSympJ R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cartanSympJ, cartanMat4, cartanVec4]
  have hsq : cartanSympJ R * cartanSympJ R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hT, hsq, ?_, ?_⟩
  · rw [Matrix.neg_mul, hsq, neg_neg]
  · rw [Matrix.mul_neg, hsq, neg_neg]

/-- The general symplectic group $\mathrm{GSp}_4(K)$ over a field $K$. -/
@[ext]
structure CartanGSp4 (K : Type*) [Field K] where
  /-- Underlying $4 \times 4$ matrix. -/
  mat : Matrix (Fin 4) (Fin 4) K
  /-- Nonzero similitude factor $\mu(g) \in K^\times$. -/
  sim : Kˣ
  /-- Similitude equation $g^T J g = \mu(g) J$. -/
  isGSp : CartanIsGSp4 mat (sim : K)

/-- Left inverse identity $\mu(g)^{-1}(-J g^T J) g = I_4$ for $g \in \mathrm{GSp}_4(K)$. -/
theorem cartanGSp4_left_inv_mat {K : Type*} [Field K] (g : CartanGSp4 K) :
    ((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K) * g.mat = 1 := by
  have hJ := cartanSympJ_identities K
  calc ((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K) * g.mat
      = ((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * (g.matᵀ * cartanSympJ K * g.mat)) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * ((g.sim : K) • cartanSympJ K)) := by
          rw [g.isGSp]
    _ = (((g.sim⁻¹ : Kˣ) : K) * (g.sim : K)) • ((-cartanSympJ K) * cartanSympJ K) := by
          rw [Matrix.mul_smul, smul_smul]
    _ = 1 := by
          have hinv : ((g.sim⁻¹ : Kˣ) : K) * (g.sim : K) = 1 := by
            rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ g.sim.ne_zero]
          rw [hinv, hJ.2.2.1, one_smul]

/-- Right inverse identity $g (\mu(g)^{-1}(-J g^T J)) = I_4$ for $g \in \mathrm{GSp}_4(K)$. -/
theorem cartanGSp4_right_inv_mat {K : Type*} [Field K] (g : CartanGSp4 K) :
    g.mat * (((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K)) = 1 :=
  mul_eq_one_comm.mp (cartanGSp4_left_inv_mat g)

/-- The transpose $g^T$ satisfies the symplectic similitude relation with the same similitude. -/
theorem cartanGSp4_transpose_isGSp {K : Type*} [Field K] (g : CartanGSp4 K) :
    CartanIsGSp4 g.matᵀ (g.sim : K) := by
  have hJ := cartanSympJ_identities K
  have hR := cartanGSp4_right_inv_mat g
  have h1 : g.mat * (-cartanSympJ K) * g.matᵀ * cartanSympJ K =
      (g.sim : K) • (1 : Matrix (Fin 4) (Fin 4) K) := by
    have hsm : (g.sim : K) • (g.mat *
        (((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K))) =
        (g.sim : K) • (1 : Matrix (Fin 4) (Fin 4) K) := by rw [hR]
    rw [Matrix.mul_smul, smul_smul] at hsm
    have hmul : (g.sim : K) * ((g.sim⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ g.sim.ne_zero]
    rw [hmul, one_smul] at hsm
    simpa only [Matrix.mul_assoc] using hsm
  unfold CartanIsGSp4
  rw [Matrix.transpose_transpose]
  calc g.mat * cartanSympJ K * g.matᵀ
      = -(g.mat * (-cartanSympJ K) * g.matᵀ) * (cartanSympJ K * (-cartanSympJ K)) := by
          rw [hJ.2.2.2, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    _ = -((g.mat * (-cartanSympJ K) * g.matᵀ * cartanSympJ K) * (-cartanSympJ K)) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(((g.sim : K) • (1 : Matrix (Fin 4) (Fin 4) K)) * (-cartanSympJ K)) := by rw [h1]
    _ = (g.sim : K) • cartanSympJ K := by
          rw [Matrix.smul_mul, Matrix.one_mul, smul_neg, neg_neg]

/-- The inverse matrix $\mu(g)^{-1}(-J g^T J)$ lies in $\mathrm{GSp}_4(K)$ with similitude
$\mu(g)^{-1}$. -/
theorem cartanGSp4_inv_isGSp {K : Type*} [Field K] (g : CartanGSp4 K) :
    CartanIsGSp4 (((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K))
      ((g.sim⁻¹ : Kˣ) : K) := by
  have hJ := cartanSympJ_identities K
  have hT := cartanGSp4_transpose_isGSp g
  unfold CartanIsGSp4 at hT ⊢
  rw [Matrix.transpose_transpose] at hT
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_neg, Matrix.transpose_transpose, hJ.1, neg_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hinner :
      (-cartanSympJ K) * (g.mat * cartanSympJ K) * cartanSympJ K *
        ((-cartanSympJ K) * g.matᵀ * cartanSympJ K) = (g.sim : K) • cartanSympJ K := by
    calc (-cartanSympJ K) * (g.mat * cartanSympJ K) * cartanSympJ K *
            ((-cartanSympJ K) * g.matᵀ * cartanSympJ K)
        = (-cartanSympJ K) * g.mat * (cartanSympJ K * cartanSympJ K) *
            ((-cartanSympJ K) * g.matᵀ * cartanSympJ K) := by
            simp only [Matrix.mul_assoc]
      _ = (-cartanSympJ K) * (g.mat * cartanSympJ K * g.matᵀ) * cartanSympJ K := by
            rw [hJ.2.1]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.mul_assoc]
      _ = (-cartanSympJ K) * ((g.sim : K) • cartanSympJ K) * cartanSympJ K := by rw [hT]
      _ = (g.sim : K) • (((-cartanSympJ K) * cartanSympJ K) * cartanSympJ K) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (g.sim : K) • cartanSympJ K := by rw [hJ.2.2.1, Matrix.one_mul]
  rw [hinner, smul_smul]
  congr 1
  rw [Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ g.sim.ne_zero, mul_one]

instance instGroupCartanGSp4 {K : Type*} [Field K] : Group (CartanGSp4 K) where
  one := ⟨1, 1, by simp [CartanIsGSp4]⟩
  mul g h := ⟨g.mat * h.mat, g.sim * h.sim, by
    unfold CartanIsGSp4
    calc (g.mat * h.mat)ᵀ * cartanSympJ K * (g.mat * h.mat)
        = h.matᵀ * (g.matᵀ * cartanSympJ K * g.mat) * h.mat := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = h.matᵀ * ((g.sim : K) • cartanSympJ K) * h.mat := by rw [g.isGSp]
      _ = (g.sim : K) • (h.matᵀ * cartanSympJ K * h.mat) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = ((g.sim * h.sim : Kˣ) : K) • cartanSympJ K := by
            rw [h.isGSp, smul_smul, Units.val_mul]⟩
  inv g := ⟨((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K),
    g.sim⁻¹, cartanGSp4_inv_isGSp g⟩
  mul_assoc a b c := by
    ext1
    · exact Matrix.mul_assoc a.mat b.mat c.mat
    · exact mul_assoc _ _ _
  one_mul a := by
    ext1
    · exact Matrix.one_mul a.mat
    · exact one_mul _
  mul_one a := by
    ext1
    · exact Matrix.mul_one a.mat
    · exact mul_one _
  inv_mul_cancel a := by
    ext1
    · exact cartanGSp4_left_inv_mat a
    · exact inv_mul_cancel a.sim

@[simp] theorem cartanGSp4_one_mat {K : Type*} [Field K] : (1 : CartanGSp4 K).mat = 1 := rfl

@[simp] theorem cartanGSp4_one_sim {K : Type*} [Field K] : (1 : CartanGSp4 K).sim = 1 := rfl

@[simp] theorem cartanGSp4_mul_mat {K : Type*} [Field K] (g h : CartanGSp4 K) :
    (g * h).mat = g.mat * h.mat := rfl

@[simp] theorem cartanGSp4_mul_sim {K : Type*} [Field K] (g h : CartanGSp4 K) :
    (g * h).sim = g.sim * h.sim := rfl

@[simp] theorem cartanGSp4_inv_sim {K : Type*} [Field K] (g : CartanGSp4 K) :
    (g⁻¹).sim = g.sim⁻¹ := rfl

/-- Explicit inverse matrix formula $g^{-1} = \mu(g)^{-1}(-J g^T J)$ in $\mathrm{GSp}_4(K)$. -/
theorem cartanGSp4_inv_mat {K : Type*} [Field K] (g : CartanGSp4 K) :
    (g⁻¹).mat = ((g.sim⁻¹ : Kˣ) : K) • ((-cartanSympJ K) * g.matᵀ * cartanSympJ K) := rfl

/-- Similitude homomorphism $\mu : \mathrm{GSp}_4(K) \to K^\times$. -/
def cartanSimHom (K : Type*) [Field K] : CartanGSp4 K →* Kˣ where
  toFun g := g.sim
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Transpose anti-involution $g \mapsto g^T$ on $\mathrm{GSp}_4(K)$. -/
def cartanTranspose {K : Type*} [Field K] (g : CartanGSp4 K) : CartanGSp4 K :=
  ⟨g.matᵀ, g.sim, cartanGSp4_transpose_isGSp g⟩

/-- Underlying matrix of `cartanTranspose g` is `g.matᵀ`. -/
@[simp]
theorem cartanTranspose_mat {K : Type*} [Field K] (g : CartanGSp4 K) :
    (cartanTranspose g).mat = g.matᵀ := by rfl

/-- Anti-involution identities for `cartanTranspose` on $\mathrm{GSp}_4(K)$. -/
theorem cartanTranspose_laws {K : Type*} [Field K] (g h : CartanGSp4 K) :
    cartanTranspose (1 : CartanGSp4 K) = 1 ∧
      cartanTranspose (g * h) = cartanTranspose h * cartanTranspose g ∧
      cartanTranspose (cartanTranspose g) = g ∧
      (cartanTranspose g).sim = g.sim ∧
      cartanTranspose g⁻¹ = (cartanTranspose g)⁻¹ := by
  have hone : cartanTranspose (1 : CartanGSp4 K) = 1 := by
    ext1
    · exact Matrix.transpose_one
    · rfl
  have hmul : ∀ a b : CartanGSp4 K,
      cartanTranspose (a * b) = cartanTranspose b * cartanTranspose a := by
    intro a b
    ext1
    · exact Matrix.transpose_mul a.mat b.mat
    · exact mul_comm a.sim b.sim
  refine ⟨hone, hmul g h, ?_, rfl, ?_⟩
  · ext1
    · exact Matrix.transpose_transpose g.mat
    · rfl
  · apply eq_inv_of_mul_eq_one_left
    have h1 : cartanTranspose (g * g⁻¹) = cartanTranspose (1 : CartanGSp4 K) := by
      rw [mul_inv_cancel]
    rw [hmul, hone] at h1
    exact h1

/-- Diagonal torus element $\mathrm{diag}(t_1, t_2, t_0 t_1^{-1}, t_0 t_2^{-1}) \in
\mathrm{GSp}_4(K)$ with similitude $t_0$. -/
def cartanDiag {K : Type*} [Field K] (t0 t1 t2 : Kˣ) : CartanGSp4 K where
  mat := Matrix.diagonal (cartanVec4 (t1 : K) (t2 : K) ((t0 * t1⁻¹ : Kˣ) : K)
    ((t0 * t2⁻¹ : Kˣ) : K))
  sim := t0
  isGSp := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply, Matrix.diagonal] <;>
      field_simp [t1.ne_zero, t2.ne_zero]

/-- Similitude factor of `cartanDiag`. -/
@[simp]
theorem cartanDiag_sim {K : Type*} [Field K] (t0 t1 t2 : Kˣ) :
    (cartanDiag t0 t1 t2).sim = t0 := by rfl

/-- Explicit matrix entries of `cartanDiag`. -/
theorem cartanDiag_mat_apply {K : Type*} [Field K] (t0 t1 t2 : Kˣ) (i j : Fin 4) :
    (cartanDiag t0 t1 t2).mat i j =
      if i = j then cartanVec4 (t1 : K) (t2 : K) ((t0 * t1⁻¹ : Kˣ) : K)
        ((t0 * t2⁻¹ : Kˣ) : K) i else 0 := by
  simp [cartanDiag, Matrix.diagonal]

/-- `cartanDiag` is fixed by `cartanTranspose` and respects multiplication. -/
theorem cartanDiag_mul_and_transpose {K : Type*} [Field K] (t0 t1 t2 s0 s1 s2 : Kˣ) :
    cartanDiag t0 t1 t2 * cartanDiag s0 s1 s2 = cartanDiag (t0 * s0) (t1 * s1) (t2 * s2) ∧
      cartanDiag (1 : Kˣ) 1 1 = 1 ∧
      cartanTranspose (cartanDiag t0 t1 t2) = cartanDiag t0 t1 t2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cartanDiag, cartanVec4, Matrix.mul_apply, Matrix.diagonal] <;> ring
    · rfl
  · ext1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [cartanDiag, cartanVec4, Matrix.diagonal]
    · rfl
  · ext1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [cartanTranspose, cartanDiag, Matrix.diagonal]
    · rfl

/-- Standard upper-triangular unipotent matrix
$u(x, s_1, s_2, s_3) = \begin{pmatrix} A(x) & A(x) S \\ 0 & A(x)^{-T} \end{pmatrix}$ in $N(K)$
with $A(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$ and symmetric
$S = \begin{pmatrix} s_1 & s_2 \\ s_2 & s_3 \end{pmatrix}$. -/
def cartanUnipMat {K : Type*} [Field K] (x s1 s2 s3 : K) : CartanGSp4 K where
  mat := cartanMat4
    (cartanVec4 1 x (s1 + x * s2) (s2 + x * s3))
    (cartanVec4 0 1 s2 s3)
    (cartanVec4 0 0 1 0)
    (cartanVec4 0 0 (-x) 1)
  sim := 1
  isGSp := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Explicit matrix of `cartanUnipMat`. -/
theorem cartanUnipMat_mat {K : Type*} [Field K] (x s1 s2 s3 : K) :
    (cartanUnipMat x s1 s2 s3).mat = cartanMat4
      (cartanVec4 1 x (s1 + x * s2) (s2 + x * s3))
      (cartanVec4 0 1 s2 s3)
      (cartanVec4 0 0 1 0)
      (cartanVec4 0 0 (-x) 1) := by rfl

/-- Similitude factor of `cartanUnipMat` equals $1$. -/
@[simp]
theorem cartanUnipMat_sim {K : Type*} [Field K] (x s1 s2 s3 : K) :
    (cartanUnipMat x s1 s2 s3).sim = 1 := by rfl

/-- Multiplication, identity, and inverse formulas for `cartanUnipMat`. -/
theorem cartanUnipMat_laws {K : Type*} [Field K] (x s1 s2 s3 x' s1' s2' s3' : K) :
    cartanUnipMat (0 : K) 0 0 0 = 1 ∧
      cartanUnipMat x s1 s2 s3 * cartanUnipMat x' s1' s2' s3' =
        cartanUnipMat (x + x') (s1 - 2 * x' * s2 + x' ^ 2 * s3 + s1')
          (s2 - x' * s3 + s2') (s3 + s3') ∧
      (cartanUnipMat x s1 s2 s3)⁻¹ =
        cartanUnipMat (-x) (-(s1 + 2 * x * s2 + x ^ 2 * s3)) (-(s2 + x * s3)) (-s3) := by
  have hone : cartanUnipMat (0 : K) 0 0 0 = 1 := by
    ext1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [cartanUnipMat, cartanMat4, cartanVec4]
    · rfl
  have hmul : ∀ a b c d a' b' c' d' : K,
      cartanUnipMat a b c d * cartanUnipMat a' b' c' d' =
        cartanUnipMat (a + a') (b - 2 * a' * c + a' ^ 2 * d + b')
          (c - a' * d + c') (d + d') := by
    intro a b c d a' b' c' d'
    ext1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cartanUnipMat, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    · simp [cartanUnipMat]
  refine ⟨hone, hmul x s1 s2 s3 x' s1' s2' s3', ?_⟩
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [hmul, ← hone]
  congr 1 <;> ring

/-- Conjugation of `cartanUnipMat` by `cartanDiag` scales each root coordinate independently by the
corresponding positive root. -/
theorem cartanDiag_conj_unipMat {K : Type*} [Field K] (t0 t1 t2 : Kˣ) (x s1 s2 s3 : K) :
    cartanDiag t0 t1 t2 * cartanUnipMat x s1 s2 s3 * (cartanDiag t0 t1 t2)⁻¹ =
      cartanUnipMat
        (((t1 * t2⁻¹ : Kˣ) : K) * x)
        (((t1 * t1 * t0⁻¹ : Kˣ) : K) * s1)
        (((t1 * t2 * t0⁻¹ : Kˣ) : K) * s2)
        (((t2 * t2 * t0⁻¹ : Kˣ) : K) * s3) := by
  have hinv : (cartanDiag t0 t1 t2)⁻¹ = cartanDiag t0⁻¹ t1⁻¹ t2⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [(cartanDiag_mul_and_transpose t0⁻¹ t1⁻¹ t2⁻¹ t0 t1 t2).1, inv_mul_cancel,
      inv_mul_cancel, inv_mul_cancel, (cartanDiag_mul_and_transpose 1 1 1 1 1 1).2.1]
  rw [hinv]
  ext1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanDiag, cartanUnipMat, cartanMat4, cartanVec4, Matrix.mul_apply,
        Matrix.diagonal] <;>
      field_simp [t0.ne_zero, t1.ne_zero, t2.ne_zero]
  · simp [cartanDiag, cartanUnipMat]

/-- Upper-triangular Borel subgroup $B(K) \le \mathrm{GSp}_4(K)$: matrices with
$g_{1,0} = g_{2,0} = g_{3,0} = g_{2,1} = g_{3,1} = g_{2,3} = 0$. -/
def cartanBorelSubgroup (K : Type*) [Field K] : Subgroup (CartanGSp4 K) where
  carrier := {g | g.mat 1 0 = 0 ∧ g.mat 2 0 = 0 ∧ g.mat 3 0 = 0 ∧
    g.mat 2 1 = 0 ∧ g.mat 3 1 = 0 ∧ g.mat 2 3 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨a10, a20, a30, a21, a31, a23⟩
    rcases hb with ⟨b10, b20, b30, b21, b31, b23⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, a10, a20, a30, a21, a31, a23,
        b10, b20, b30, b21, b31, b23]
  inv_mem' {a} ha := by
    rcases ha with ⟨a10, a20, a30, a21, a31, a23⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [cartanGSp4_inv_mat, cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply,
        Fin.sum_univ_four, a10, a20, a30, a21, a31, a23]

/-- Membership characterization for the standard Borel subgroup $B(K)$. -/
theorem cartanBorelSubgroup_mem_iff {K : Type*} [Field K] (g : CartanGSp4 K) :
    g ∈ cartanBorelSubgroup K ↔
      g.mat 1 0 = 0 ∧ g.mat 2 0 = 0 ∧ g.mat 3 0 = 0 ∧
        g.mat 2 1 = 0 ∧ g.mat 3 1 = 0 ∧ g.mat 2 3 = 0 := by rfl

/-- Unipotent radical $N(K) \le \mathrm{GSp}_4(K)$ of the standard Borel subgroup. -/
def cartanUnipotentSubgroup (K : Type*) [Field K] : Subgroup (CartanGSp4 K) where
  carrier := {g | ∃ x s1 s2 s3, g = cartanUnipMat x s1 s2 s3}
  one_mem' := ⟨0, 0, 0, 0, (cartanUnipMat_laws (0 : K) 0 0 0 0 0 0 0).1.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, s1, s2, s3, rfl⟩ ⟨x', s1', s2', s3', rfl⟩
    exact ⟨_, _, _, _, (cartanUnipMat_laws x s1 s2 s3 x' s1' s2' s3').2.1⟩
  inv_mem' := by
    rintro _ ⟨x, s1, s2, s3, rfl⟩
    exact ⟨_, _, _, _, (cartanUnipMat_laws x s1 s2 s3 0 0 0 0).2.2⟩

/-- Every Borel matrix $b \in B(K)$ has nonzero diagonal entries $b_{0,0}, b_{1,1}$ with
$b_{2,2} = \mu(b) b_{0,0}^{-1}$ and $b_{3,3} = \mu(b) b_{1,1}^{-1}$. -/
theorem cartanBorel_diag_ne_zero {K : Type*} [Field K] {b : CartanGSp4 K}
    (hb : b ∈ cartanBorelSubgroup K) :
    b.mat 0 0 ≠ 0 ∧ b.mat 1 1 ≠ 0 ∧ b.mat 2 2 = (b.sim : K) * (b.mat 0 0)⁻¹ ∧
      b.mat 3 3 = (b.sim : K) * (b.mat 1 1)⁻¹ := by
  rcases hb with ⟨h10, h20, h30, h21, h31, h23⟩
  have h02 : (b.matᵀ * cartanSympJ K * b.mat) 0 2 = (b.sim : K) := by
    rw [b.isGSp]; simp [cartanSympJ, cartanMat4, cartanVec4]
  have h13 : (b.matᵀ * cartanSympJ K * b.mat) 1 3 = (b.sim : K) := by
    rw [b.isGSp]; simp [cartanSympJ, cartanMat4, cartanVec4]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    cartanSympJ, cartanMat4, cartanVec4, Matrix.of_apply, Fin.isValue,
    h10, h20, h30, h21, h31, h23, zero_mul, mul_zero, add_zero, zero_add,
    mul_one] at h02 h13
  have h0ne : b.mat 0 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h02; exact b.sim.ne_zero h02.symm
  have h1ne : b.mat 1 1 ≠ 0 := by
    intro h1; rw [h1, zero_mul] at h13; exact b.sim.ne_zero h13.symm
  refine ⟨h0ne, h1ne, ?_, ?_⟩
  · field_simp [h0ne]; rw [mul_comm]; exact h02
  · field_simp [h1ne]; rw [mul_comm]; exact h13

/-- Every Borel element factors as $b = \mathrm{diag}(\mu(b), t_1, t_2) \cdot u(x, s_1, s_2, s_3)$.
-/
theorem cartanBorel_factor {K : Type*} [Field K] {b : CartanGSp4 K}
    (hb : b ∈ cartanBorelSubgroup K) :
    ∃ (t1 t2 : Kˣ) (x s1 s2 s3 : K),
      b = cartanDiag b.sim t1 t2 * cartanUnipMat x s1 s2 s3 := by
  have hd := cartanBorel_diag_ne_zero hb
  rcases hb with ⟨h10, h20, h30, h21, h31, h23⟩
  let t1 : Kˣ := Units.mk0 (b.mat 0 0) hd.1
  let t2 : Kˣ := Units.mk0 (b.mat 1 1) hd.2.1
  have hsym12 : (b.matᵀ * cartanSympJ K * b.mat) 1 2 = 0 := by
    rw [b.isGSp]; simp [cartanSympJ, cartanMat4, cartanVec4]
  have hsym23 : (b.matᵀ * cartanSympJ K * b.mat) 2 3 = 0 := by
    rw [b.isGSp]; simp [cartanSympJ, cartanMat4, cartanVec4]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    cartanSympJ, cartanMat4, cartanVec4, Matrix.of_apply, Fin.isValue,
    h21, h31, h23, zero_mul, mul_zero, add_zero, zero_add, mul_one, mul_neg] at hsym12 hsym23
  let x : K := (t1⁻¹ : Kˣ) * b.mat 0 1
  let s2 : K := (t2⁻¹ : Kˣ) * b.mat 1 2
  let s3 : K := (t2⁻¹ : Kˣ) * b.mat 1 3
  let s1 : K := (t1⁻¹ : Kˣ) * b.mat 0 2 - x * s2
  refine ⟨t1, t2, x, s1, s2, s3, ?_⟩
  have hb32 : b.mat 3 2 = -((b.sim : K) * (b.mat 1 1)⁻¹) * ((b.mat 0 0)⁻¹ * b.mat 0 1) := by
    rw [hd.2.2.1] at hsym12
    have h0ne := hd.1; have h1ne := hd.2.1
    apply mul_left_cancel₀ h1ne
    have hEq : b.mat 1 1 * b.mat 3 2 = -(b.mat 0 1 * ((b.sim : K) * (b.mat 0 0)⁻¹)) :=
      eq_neg_of_add_eq_zero_right hsym12
    rw [hEq]
    field_simp [h0ne, h1ne]
  have hb03 : b.mat 0 3 = b.mat 0 0 * ((b.mat 1 1)⁻¹ * b.mat 1 2 +
      (b.mat 0 0)⁻¹ * b.mat 0 1 * ((b.mat 1 1)⁻¹ * b.mat 1 3)) := by
    rw [hd.2.2.1, hd.2.2.2, hb32] at hsym23
    have h0ne := hd.1; have h1ne := hd.2.1; have hsne := b.sim.ne_zero
    apply mul_left_cancel₀ hsne
    have hmul : (b.sim : K) * (b.mat 0 0)⁻¹ * b.mat 0 3 =
        ((b.sim : K) * (b.mat 1 1)⁻¹) * ((b.mat 0 0)⁻¹ * b.mat 0 1) * b.mat 1 3 +
          b.mat 1 2 * ((b.sim : K) * (b.mat 1 1)⁻¹) := by
      have h0 : -((b.sim : K) * (b.mat 0 0)⁻¹) * b.mat 0 3 +
          (-(-((b.sim : K) * (b.mat 1 1)⁻¹) * ((b.mat 0 0)⁻¹ * b.mat 0 1)) * b.mat 1 3 +
            b.mat 1 2 * ((b.sim : K) * (b.mat 1 1)⁻¹)) = 0 := by
        rw [← add_assoc]; exact hsym23
      have h1 := eq_neg_of_add_eq_zero_left h0
      simp only [neg_mul, neg_neg] at h1
      exact neg_inj.mp h1
    have hmul' : (b.mat 0 0)⁻¹ * ((b.sim : K) * b.mat 0 3) =
        (b.mat 0 0)⁻¹ * ((b.sim : K) * (b.mat 0 0 * ((b.mat 1 1)⁻¹ * b.mat 1 2 +
          (b.mat 0 0)⁻¹ * b.mat 0 1 * ((b.mat 1 1)⁻¹ * b.mat 1 3)))) := by
      calc (b.mat 0 0)⁻¹ * ((b.sim : K) * b.mat 0 3)
          = (b.sim : K) * (b.mat 0 0)⁻¹ * b.mat 0 3 := by ring
        _ = ((b.sim : K) * (b.mat 1 1)⁻¹) * ((b.mat 0 0)⁻¹ * b.mat 0 1) * b.mat 1 3 +
              b.mat 1 2 * ((b.sim : K) * (b.mat 1 1)⁻¹) := hmul
        _ = (b.mat 0 0)⁻¹ * ((b.sim : K) * (b.mat 0 0 * ((b.mat 1 1)⁻¹ * b.mat 1 2 +
              (b.mat 0 0)⁻¹ * b.mat 0 1 * ((b.mat 1 1)⁻¹ * b.mat 1 3)))) := by
            field_simp [h0ne, h1ne]; ring
    exact mul_left_cancel₀ (inv_ne_zero h0ne) hmul'
  ext1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanDiag, cartanUnipMat, cartanMat4, cartanVec4, Matrix.mul_apply,
        Matrix.diagonal, t1, t2, x, s1, s2, s3,
        h10, h20, h30, h21, h31, h23, hd.2.2.1, hd.2.2.2, hb32, hb03] <;>
      field_simp [hd.1, hd.2.1]
  · simp [cartanDiag, cartanUnipMat]

/-- Four-term ultrametric triangle inequality in $\mathbb{Q}_p$. -/
theorem cartan_padic_sum_fin4_le {p : ℕ} [Fact p.Prime] (f : Fin 4 → ℚ_[p]) {B : ℝ}
    (hB : ∀ k, ‖f k‖ ≤ B) : ‖∑ k : Fin 4, f k‖ ≤ B := by
  rw [Fin.sum_univ_four]
  have h01 := (Padic.nonarchimedean (f 0) (f 1)).trans (max_le (hB 0) (hB 1))
  have h012 := (Padic.nonarchimedean _ (f 2)).trans (max_le h01 (hB 2))
  exact (Padic.nonarchimedean _ (f 3)).trans (max_le h012 (hB 3))

/-- Hyperspecial maximal compact subgroup $K_p = \mathrm{GSp}_4(\mathbb{Z}_p)$. -/
def cartanCompactSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (CartanGSp4 ℚ_[p]) where
  carrier := {g | ‖(g.sim : ℚ_[p])‖ = 1 ∧ ∀ i j, ‖g.mat i j‖ ≤ 1}
  one_mem' := by
    refine ⟨by simp, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], fun i j ↦ ?_⟩
    rw [cartanGSp4_mul_mat, Matrix.mul_apply]
    refine cartan_padic_sum_fin4_le _ fun k ↦ ?_
    rw [norm_mul]
    calc ‖a.mat i k‖ * ‖b.mat k j‖ ≤ 1 * 1 :=
          mul_le_mul (ha.2 i k) (hb.2 k j) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  inv_mem' {a} ha := by
    have hsim : ‖((a.sim⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv, ha.1, inv_one]
    refine ⟨hsim, fun i j ↦ ?_⟩
    rw [cartanGSp4_inv_mat]
    fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four,
        ha.1, ha.2]

/-- Membership characterization for the hyperspecial maximal compact subgroup $K_p$. -/
theorem cartanCompactSubgroup_mem_iff {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    g ∈ cartanCompactSubgroup p ↔
      ‖(g.sim : ℚ_[p])‖ = 1 ∧ ∀ i j, ‖g.mat i j‖ ≤ 1 := by rfl

/-- Transpose preserves the maximal compact subgroup $K_p = \mathrm{GSp}_4(\mathbb{Z}_p)$. -/
theorem cartanCompactSubgroup_transpose {p : ℕ} [Fact p.Prime] {g : CartanGSp4 ℚ_[p]}
    (hg : g ∈ cartanCompactSubgroup p) : cartanTranspose g ∈ cartanCompactSubgroup p :=
  ⟨hg.1, fun i j ↦ hg.2 j i⟩

/-- Membership of `cartanUnipMat` in $K_p$ is equivalent to integrality of all four root
coordinates. -/
theorem cartanUnipMat_mem_compact_iff {p : ℕ} [Fact p.Prime] (x s1 s2 s3 : ℚ_[p]) :
    cartanUnipMat x s1 s2 s3 ∈ cartanCompactSubgroup p ↔
      ‖x‖ ≤ 1 ∧ ‖s1‖ ≤ 1 ∧ ‖s2‖ ≤ 1 ∧ ‖s3‖ ≤ 1 := by
  constructor
  · intro h
    have hx : ‖x‖ ≤ 1 := h.2 0 1
    have hs2 : ‖s2‖ ≤ 1 := h.2 1 2
    have hs3 : ‖s3‖ ≤ 1 := h.2 1 3
    have h02 : ‖s1 + x * s2‖ ≤ 1 := h.2 0 2
    have hxs2 : ‖-(x * s2)‖ ≤ 1 := by
      rw [norm_neg, norm_mul]
      exact le_trans (mul_le_mul hx hs2 (norm_nonneg _) zero_le_one) (by norm_num)
    have hs1 : ‖s1‖ ≤ 1 := by
      have heq : s1 = (s1 + x * s2) + -(x * s2) := by ring
      rw [heq]
      exact (Padic.nonarchimedean _ _).trans (max_le h02 hxs2)
    exact ⟨hx, hs1, hs2, hs3⟩
  · rintro ⟨hx, hs1, hs2, hs3⟩
    refine ⟨by simp [cartanUnipMat], fun i j ↦ ?_⟩
    have h02 : ‖s1 + x * s2‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le hs1 ?_)
      rw [norm_mul]
      exact le_trans (mul_le_mul hx hs2 (norm_nonneg _) zero_le_one) (by norm_num)
    have h03 : ‖s2 + x * s3‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le hs2 ?_)
      rw [norm_mul]
      exact le_trans (mul_le_mul hx hs3 (norm_nonneg _) zero_le_one) (by norm_num)
    fin_cases i <;> fin_cases j <;>
      simp [cartanUnipMat, cartanMat4, cartanVec4, hx, hs2, hs3, h02, h03]

end GSp4Group

/-! ### 2. Root Datum of Type $C_2$ and Weyl Group $W(C_2) \cong D_8$ -/

section RootDatumWeyl

/-- Cocharacter lattice $X_*(T) \cong \mathbb{Z}^3$ of $\mathrm{GSp}_4$, where `(a, b, c)`
indexes $\mathrm{diag}(p^a, p^b, p^{c-a}, p^{c-b})$. -/
@[ext]
structure CartanCochar where
  /-- Exponent $a$ of entry $(0, 0)$. -/
  a : ℤ
  /-- Exponent $b$ of entry $(1, 1)$. -/
  b : ℤ
  /-- Similitude exponent $c$. -/
  c : ℤ
  deriving DecidableEq

instance instAddCommGroupCartanCochar : AddCommGroup CartanCochar where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  neg x := ⟨-x.a, -x.b, -x.c⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b, (n : ℤ) * x.c⟩
  zsmul n x := ⟨n * x.a, n * x.b, n * x.c⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero x := by ext <;> exact zero_mul _
  nsmul_succ n x := by
    ext <;> (change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring)
  zsmul_zero' x := by ext <;> exact zero_mul _
  zsmul_succ' n x := by
    ext <;> (change ((n.succ : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring)
  zsmul_neg' n x := by
    ext <;>
      (change Int.negSucc n * _ = -(((n.succ : ℕ) : ℤ) * _); rw [Int.negSucc_eq]; push_cast; ring)

@[simp] theorem cartanCochar_zero_a : (0 : CartanCochar).a = 0 := rfl

@[simp] theorem cartanCochar_zero_b : (0 : CartanCochar).b = 0 := rfl

@[simp] theorem cartanCochar_zero_c : (0 : CartanCochar).c = 0 := rfl

@[simp] theorem cartanCochar_add_a (x y : CartanCochar) : (x + y).a = x.a + y.a := rfl

@[simp] theorem cartanCochar_add_b (x y : CartanCochar) : (x + y).b = x.b + y.b := rfl

@[simp] theorem cartanCochar_add_c (x y : CartanCochar) : (x + y).c = x.c + y.c := rfl

@[simp] theorem cartanCochar_neg_a (x : CartanCochar) : (-x).a = -x.a := rfl

@[simp] theorem cartanCochar_neg_b (x : CartanCochar) : (-x).b = -x.b := rfl

@[simp] theorem cartanCochar_neg_c (x : CartanCochar) : (-x).c = -x.c := rfl

/-- Character lattice $X^*(T) \cong \mathbb{Z}^3$ of $\mathrm{GSp}_4$, where `(k1, k2, k0)`
denotes $k_1 e_1 + k_2 e_2 + k_0 e_0$. -/
@[ext]
structure CartanChar where
  /-- Coefficient of $e_1$. -/
  k1 : ℤ
  /-- Coefficient of $e_2$. -/
  k2 : ℤ
  /-- Coefficient of $e_0$ (similitude character). -/
  k0 : ℤ
  deriving DecidableEq

instance instAddCommGroupCartanChar : AddCommGroup CartanChar where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.k1 + y.k1, x.k2 + y.k2, x.k0 + y.k0⟩
  neg x := ⟨-x.k1, -x.k2, -x.k0⟩
  sub x y := ⟨x.k1 - y.k1, x.k2 - y.k2, x.k0 - y.k0⟩
  nsmul n x := ⟨(n : ℤ) * x.k1, (n : ℤ) * x.k2, (n : ℤ) * x.k0⟩
  zsmul n x := ⟨n * x.k1, n * x.k2, n * x.k0⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero x := by ext <;> exact zero_mul _
  nsmul_succ n x := by
    ext <;> (change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring)
  zsmul_zero' x := by ext <;> exact zero_mul _
  zsmul_succ' n x := by
    ext <;> (change ((n.succ : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring)
  zsmul_neg' n x := by
    ext <;>
      (change Int.negSucc n * _ = -(((n.succ : ℕ) : ℤ) * _); rw [Int.negSucc_eq]; push_cast; ring)

/-- Canonical pairing $\langle \chi, v \rangle = k_1 a + k_2 b + k_0 c$ between
$X^*(T)$ and $X_*(T)$. -/
@[expose]
def cartanPairing (χ : CartanChar) (v : CartanCochar) : ℤ :=
  χ.k1 * v.a + χ.k2 * v.b + χ.k0 * v.c

/-- The four positive roots of $\mathrm{GSp}_4$ (root system $C_2$). -/
inductive CartanPosRoot
  /-- Short simple root $\alpha_1 = e_1 - e_2$. -/
  | alpha1
  /-- Long simple root $\alpha_2 = 2 e_2 - e_0$. -/
  | alpha2
  /-- Short root $\alpha_1 + \alpha_2 = e_1 + e_2 - e_0$. -/
  | alpha12
  /-- Highest (long) root $2\alpha_1 + \alpha_2 = 2 e_1 - e_0$. -/
  | alpha212
  deriving DecidableEq

instance instFintypeCartanPosRoot : Fintype CartanPosRoot where
  elems := {.alpha1, .alpha2, .alpha12, .alpha212}
  complete x := by cases x <;> simp

/-- Character $\alpha \in X^*(T)$ associated to each positive root. -/
@[expose]
def CartanPosRoot.root : CartanPosRoot → CartanChar
  | .alpha1 => ⟨1, -1, 0⟩
  | .alpha2 => ⟨0, 2, -1⟩
  | .alpha12 => ⟨1, 1, -1⟩
  | .alpha212 => ⟨2, 0, -1⟩

/-- Positive coroot $\alpha^\vee \in X_*(T)$ associated to each positive root. -/
@[expose]
def CartanPosRoot.coroot : CartanPosRoot → CartanCochar
  | .alpha1 => ⟨1, -1, 0⟩
  | .alpha2 => ⟨0, 1, 0⟩
  | .alpha12 => ⟨1, 1, 0⟩
  | .alpha212 => ⟨1, 0, 0⟩

/-- Sum of positive roots $2\rho = \sum_{\alpha \in \Phi^+} \alpha = 4 e_1 + 2 e_2 - 3 e_0$. -/
@[expose]
def cartanTwoRho : CartanChar := ⟨4, 2, -3⟩

/-- Explicit coordinate formula for `cartanPairing`, `CartanPosRoot.root`, and `cartanTwoRho`. -/
theorem cartanRootDatum_eval (χ : CartanChar) (v : CartanCochar) :
    cartanPairing χ v = χ.k1 * v.a + χ.k2 * v.b + χ.k0 * v.c ∧
      CartanPosRoot.alpha1.root = ⟨1, -1, 0⟩ ∧ CartanPosRoot.alpha2.root = ⟨0, 2, -1⟩ ∧
      CartanPosRoot.alpha12.root = ⟨1, 1, -1⟩ ∧ CartanPosRoot.alpha212.root = ⟨2, 0, -1⟩ ∧
      cartanTwoRho = ⟨4, 2, -3⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Type-$C_2$ root-datum pairing identities: $\langle \alpha, \alpha^\vee \rangle = 2$,
Cartan matrix entries $\langle \alpha_1, \alpha_2^\vee \rangle = -1$ and
$\langle \alpha_2, \alpha_1^\vee \rangle = -2$, and $\sum_{\alpha \in \Phi^+} \alpha = 2\rho$. -/
theorem cartan_matrix_C2 :
    (∀ α : CartanPosRoot, cartanPairing α.root α.coroot = 2) ∧
      cartanPairing CartanPosRoot.alpha1.root CartanPosRoot.alpha2.coroot = -1 ∧
      cartanPairing CartanPosRoot.alpha2.root CartanPosRoot.alpha1.coroot = -2 ∧
      (∑ α : CartanPosRoot, α.root) = cartanTwoRho := by
  refine ⟨fun α ↦ by cases α <;> decide, by decide, by decide, ?_⟩
  have hsum : (∑ α : CartanPosRoot, α.root) =
      CartanPosRoot.alpha1.root + (CartanPosRoot.alpha2.root +
        (CartanPosRoot.alpha12.root + CartanPosRoot.alpha212.root)) := by
    change ∑ α ∈ ({CartanPosRoot.alpha1, .alpha2, .alpha12, .alpha212} : Finset CartanPosRoot),
      α.root = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum]
  ext <;> decide

/-- The $8$-element Weyl group $W(C_2) \cong D_8$ of $\mathrm{GSp}_4$. -/
inductive CartanWeyl
  /-- Identity element $1$. -/
  | e
  /-- Simple reflection $s_1$ (length $1$). -/
  | s1
  /-- Simple reflection $s_2$ (length $1$). -/
  | s2
  /-- Rotation $s_1 s_2$ (length $2$). -/
  | s12
  /-- Rotation $s_2 s_1$ (length $2$). -/
  | s21
  /-- Reflection $s_1 s_2 s_1$ (length $3$). -/
  | s121
  /-- Reflection $s_2 s_1 s_2$ (length $3$). -/
  | s212
  /-- Longest element $w_0 = (s_1 s_2)^2$ (length $4$). -/
  | w0
  deriving DecidableEq

instance instFintypeCartanWeyl : Fintype CartanWeyl where
  elems := {.e, .s1, .s2, .s12, .s21, .s121, .s212, .w0}
  complete x := by cases x <;> simp

/-- Cardinality $|W(C_2)| = 8$. -/
theorem cartanWeyl_card : Fintype.card CartanWeyl = 8 := by decide

/-- Explicit map `CartanWeyl → DihedralGroup 4` sending $s_1 \mapsto sr(0)$ and
$s_1 s_2 \mapsto r(1)$. -/
@[expose]
def cartanWeylToDihedral : CartanWeyl → DihedralGroup 4
  | .e => DihedralGroup.r 0 | .s12 => DihedralGroup.r 1
  | .w0 => DihedralGroup.r 2 | .s21 => DihedralGroup.r 3
  | .s1 => DihedralGroup.sr 0 | .s2 => DihedralGroup.sr 1
  | .s212 => DihedralGroup.sr 2 | .s121 => DihedralGroup.sr 3

/-- Inverse map `DihedralGroup 4 → CartanWeyl`. -/
@[expose]
def cartanDihedralToWeyl : DihedralGroup 4 → CartanWeyl
  | DihedralGroup.r ⟨0, _⟩ => .e | DihedralGroup.r ⟨1, _⟩ => .s12
  | DihedralGroup.r ⟨2, _⟩ => .w0 | DihedralGroup.r ⟨3, _⟩ => .s21
  | DihedralGroup.sr ⟨0, _⟩ => .s1 | DihedralGroup.sr ⟨1, _⟩ => .s2
  | DihedralGroup.sr ⟨2, _⟩ => .s212 | DihedralGroup.sr ⟨3, _⟩ => .s121

/-- Left inverse for `cartanWeylToDihedral`. -/
theorem cartanWeyl_dihedral_left_inv (w : CartanWeyl) :
    cartanDihedralToWeyl (cartanWeylToDihedral w) = w := by
  cases w <;> rfl

/-- Right inverse for `cartanWeylToDihedral`. -/
theorem cartanWeyl_dihedral_right_inv (d : DihedralGroup 4) :
    cartanWeylToDihedral (cartanDihedralToWeyl d) = d := by
  rcases d with i | i <;> fin_cases i <;> rfl

/-- Explicit multiplication table on $W(C_2) \cong D_8$. -/
@[expose]
def cartanWeylMul : CartanWeyl → CartanWeyl → CartanWeyl
  | .e, y => y
  | x, .e => x
  | .s1, .s1 => .e | .s1, .s2 => .s12 | .s1, .s12 => .s2 | .s1, .s21 => .s121
  | .s1, .s121 => .s21 | .s1, .s212 => .w0 | .s1, .w0 => .s212
  | .s2, .s1 => .s21 | .s2, .s2 => .e | .s2, .s12 => .s212 | .s2, .s21 => .s1
  | .s2, .s121 => .w0 | .s2, .s212 => .s12 | .s2, .w0 => .s121
  | .s12, .s1 => .s121 | .s12, .s2 => .s1 | .s12, .s12 => .w0 | .s12, .s21 => .e
  | .s12, .s121 => .s212 | .s12, .s212 => .s2 | .s12, .w0 => .s21
  | .s21, .s1 => .s2 | .s21, .s2 => .s212 | .s21, .s12 => .e | .s21, .s21 => .w0
  | .s21, .s121 => .s1 | .s21, .s212 => .s121 | .s21, .w0 => .s12
  | .s121, .s1 => .s12 | .s121, .s2 => .w0 | .s121, .s12 => .s1 | .s121, .s21 => .s212
  | .s121, .s121 => .e | .s121, .s212 => .s21 | .s121, .w0 => .s2
  | .s212, .s1 => .w0 | .s212, .s2 => .s21 | .s212, .s12 => .s121 | .s212, .s21 => .s2
  | .s212, .s121 => .s12 | .s212, .s212 => .e | .s212, .w0 => .s1
  | .w0, .s1 => .s212 | .w0, .s2 => .s121 | .w0, .s12 => .s21 | .w0, .s21 => .s12
  | .w0, .s121 => .s2 | .w0, .s212 => .s1 | .w0, .w0 => .e

/-- Explicit inversion on $W(C_2) \cong D_8$. -/
@[expose]
def cartanWeylInv : CartanWeyl → CartanWeyl
  | .s12 => .s21
  | .s21 => .s12
  | w => w

instance instGroupCartanWeyl : Group CartanWeyl where
  one := .e
  mul := cartanWeylMul
  inv := cartanWeylInv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  one_mul a := by cases a <;> decide
  mul_one a := by cases a <;> decide
  inv_mul_cancel a := by cases a <;> decide

/-- Explicit group isomorphism $W(C_2) \cong D_8$. -/
def cartanWeylEquivDihedral : CartanWeyl ≃* DihedralGroup 4 where
  toFun := cartanWeylToDihedral
  invFun := cartanDihedralToWeyl
  left_inv := cartanWeyl_dihedral_left_inv
  right_inv := cartanWeyl_dihedral_right_inv
  map_mul' x y := by cases x <;> cases y <;> decide

/-- Coxeter length function $\ell : W(C_2) \to \mathbb{N}$. -/
@[expose]
def cartanWeylLength : CartanWeyl → ℕ
  | .e => 0 | .s1 => 1 | .s2 => 1 | .s12 => 2
  | .s21 => 2 | .s121 => 3 | .s212 => 3 | .w0 => 4

/-- Explicit Coxeter lengths and inverses for all eight elements of $W(C_2)$. -/
theorem cartanWeyl_length_inv_eval :
    (cartanWeylLength .e = 0 ∧ cartanWeylLength .s1 = 1 ∧ cartanWeylLength .s2 = 1 ∧
      cartanWeylLength .s12 = 2 ∧ cartanWeylLength .s21 = 2 ∧ cartanWeylLength .s121 = 3 ∧
      cartanWeylLength .s212 = 3 ∧ cartanWeylLength .w0 = 4) ∧
    ((CartanWeyl.e)⁻¹ = .e ∧ (CartanWeyl.s1)⁻¹ = .s1 ∧ (CartanWeyl.s2)⁻¹ = .s2 ∧
      (CartanWeyl.s12)⁻¹ = .s21 ∧ (CartanWeyl.s21)⁻¹ = .s12 ∧ (CartanWeyl.s121)⁻¹ = .s121 ∧
      (CartanWeyl.s212)⁻¹ = .s212 ∧ (CartanWeyl.w0)⁻¹ = .w0) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Sign homomorphism $\mathrm{sgn}(w) = (-1)^{\ell(w)} : W(C_2) \to \mathbb{Z}^\times$. -/
def cartanWeylSign : CartanWeyl →* ℤˣ where
  toFun w := (-1 : ℤˣ) ^ cartanWeylLength w
  map_one' := by decide
  map_mul' x y := by cases x <;> cases y <;> decide

/-- Explicit expansion of a sum over `CartanWeyl`. -/
theorem cartanWeyl_sum_univ {M : Type*} [AddCommMonoid M] (f : CartanWeyl → M) :
    (∑ w : CartanWeyl, f w) =
      f .e + f .s1 + f .s2 + f .s12 + f .s21 + f .s121 + f .s212 + f .w0 := by
  change ∑ w ∈ ({CartanWeyl.e, .s1, .s2, .s12, .s21, .s121, .s212, .w0} : Finset CartanWeyl),
    f w = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- Poincaré polynomial identity $\sum_{w \in W(C_2)} t^{\ell(w)} = (1 + t)^2 (1 + t^2)$
over any commutative semiring. -/
theorem cartanWeyl_poincare_poly {R : Type*} [CommSemiring R] (t : R) :
    (∑ w : CartanWeyl, t ^ cartanWeylLength w) = (1 + t) ^ 2 * (1 + t ^ 2) := by
  rw [cartanWeyl_sum_univ]
  simp only [cartanWeylLength]
  ring

/-- Weyl group action on cocharacters $X_*(T)$: $s_1(a, b, c) = (b, a, c)$ and
$s_2(a, b, c) = (a, c - b, c)$. -/
@[expose]
def cartanWeylActCochar : CartanWeyl → CartanCochar → CartanCochar
  | .e, v => ⟨v.a, v.b, v.c⟩ | .s1, v => ⟨v.b, v.a, v.c⟩
  | .s2, v => ⟨v.a, v.c - v.b, v.c⟩ | .s12, v => ⟨v.c - v.b, v.a, v.c⟩
  | .s21, v => ⟨v.b, v.c - v.a, v.c⟩ | .s121, v => ⟨v.c - v.a, v.b, v.c⟩
  | .s212, v => ⟨v.c - v.b, v.c - v.a, v.c⟩ | .w0, v => ⟨v.c - v.a, v.c - v.b, v.c⟩

/-- Additive automorphism of $X_*(T)$ induced by $w \in W(C_2)$. -/
def cartanWeylAddEquiv (w : CartanWeyl) : CartanCochar ≃+ CartanCochar where
  toFun := cartanWeylActCochar w
  invFun := cartanWeylActCochar w⁻¹
  left_inv v := by cases w <;> ext <;> simp [Inv.inv, cartanWeylInv, cartanWeylActCochar]
  right_inv v := by cases w <;> ext <;> simp [Inv.inv, cartanWeylInv, cartanWeylActCochar]
  map_add' x y := by cases w <;> ext <;> simp [cartanWeylActCochar] <;> ring

instance instMulActionCartanWeylCochar : MulAction CartanWeyl CartanCochar where
  smul := cartanWeylActCochar
  one_smul _ := rfl
  mul_smul w v x := by
    cases w <;> cases v <;> ext <;>
      simp [HMul.hMul, Mul.mul, HSMul.hSMul, SMul.smul, cartanWeylMul, cartanWeylActCochar]

/-- Evaluation of `cartanWeylAddEquiv` agrees with the `MulAction` scalar multiplication. -/
theorem cartanWeylAddEquiv_apply (w : CartanWeyl) (v : CartanCochar) :
    cartanWeylAddEquiv w v = w • v := by rfl

/-- Explicit coordinate formulas for the $W(C_2)$-action on cocharacters $v \in X_*(T)$. -/
theorem cartanWeyl_smul_eval (v : CartanCochar) :
    CartanWeyl.e • v = v ∧ CartanWeyl.s1 • v = ⟨v.b, v.a, v.c⟩ ∧
      CartanWeyl.s2 • v = ⟨v.a, v.c - v.b, v.c⟩ ∧
      CartanWeyl.s12 • v = ⟨v.c - v.b, v.a, v.c⟩ ∧
      CartanWeyl.s21 • v = ⟨v.b, v.c - v.a, v.c⟩ ∧
      CartanWeyl.s121 • v = ⟨v.c - v.a, v.b, v.c⟩ ∧
      CartanWeyl.s212 • v = ⟨v.c - v.b, v.c - v.a, v.c⟩ ∧
      CartanWeyl.w0 • v = ⟨v.c - v.a, v.c - v.b, v.c⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Contragredient Weyl action on characters $X^*(T)$, satisfying
$\langle w \cdot \chi, w \cdot v \rangle = \langle \chi, v \rangle$. -/
@[expose]
def cartanWeylActChar : CartanWeyl → CartanChar → CartanChar
  | .e, χ => ⟨χ.k1, χ.k2, χ.k0⟩ | .s1, χ => ⟨χ.k2, χ.k1, χ.k0⟩
  | .s2, χ => ⟨χ.k1, -χ.k2, χ.k0 + χ.k2⟩ | .s12, χ => ⟨-χ.k2, χ.k1, χ.k0 + χ.k2⟩
  | .s21, χ => ⟨χ.k2, -χ.k1, χ.k0 + χ.k1⟩ | .s121, χ => ⟨-χ.k1, χ.k2, χ.k0 + χ.k1⟩
  | .s212, χ => ⟨-χ.k2, -χ.k1, χ.k0 + χ.k1 + χ.k2⟩
  | .w0, χ => ⟨-χ.k1, -χ.k2, χ.k0 + χ.k1 + χ.k2⟩

/-- Invariance of the canonical pairing under $W(C_2)$. -/
theorem cartanPairing_weyl_invariant (w : CartanWeyl) (χ : CartanChar) (v : CartanCochar) :
    cartanPairing (cartanWeylActChar w χ) (w • v) = cartanPairing χ v := by
  cases w <;> simp [cartanPairing, cartanWeylActChar, HSMul.hSMul, SMul.smul,
    cartanWeylActCochar] <;> ring

/-- Positivity predicate for $w^{-1} \alpha$ (checked on the strictly dominant probe $(3, 2, 1)$).
-/
@[expose]
def cartanWeylInvRootPos (w : CartanWeyl) (α : CartanPosRoot) : Bool :=
  0 < cartanPairing α.root (w • ⟨3, 2, 1⟩)

/-- The Coxeter length $\ell(w)$ equals the number of positive roots sent to negative roots by
$w^{-1}$. -/
theorem cartanWeylLength_eq_invCount (w : CartanWeyl) :
    cartanWeylLength w =
      (Finset.univ.filter (fun α : CartanPosRoot ↦ !cartanWeylInvRootPos w α)).card := by
  cases w <;> decide

/-- Explicit matrix lift of the simple reflection $s_1$ in $\mathrm{Sp}_4(K)$. -/
def cartanWeylS1Mat (K : Type*) [Field K] : CartanGSp4 K where
  mat := cartanMat4 (cartanVec4 0 1 0 0) (cartanVec4 1 0 0 0)
    (cartanVec4 0 0 0 1) (cartanVec4 0 0 1 0)
  sim := 1
  isGSp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit matrix lift of the simple reflection $s_2$ in $\mathrm{Sp}_4(K)$. -/
def cartanWeylS2Mat (K : Type*) [Field K] : CartanGSp4 K where
  mat := cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 0 0 0 1)
    (cartanVec4 0 0 1 0) (cartanVec4 0 (-1) 0 0)
  sim := 1
  isGSp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit matrix lift of every Weyl element $w \in W(C_2)$ into $\mathrm{Sp}_4(K)$. -/
def cartanWeylMat (K : Type*) [Field K] : CartanWeyl → CartanGSp4 K
  | .e => 1
  | .s1 => cartanWeylS1Mat K
  | .s2 => cartanWeylS2Mat K
  | .s12 => cartanWeylS1Mat K * cartanWeylS2Mat K
  | .s21 => cartanWeylS2Mat K * cartanWeylS1Mat K
  | .s121 => cartanWeylS1Mat K * cartanWeylS2Mat K * cartanWeylS1Mat K
  | .s212 => cartanWeylS2Mat K * cartanWeylS1Mat K * cartanWeylS2Mat K
  | .w0 =>
      cartanWeylS1Mat K * cartanWeylS2Mat K * cartanWeylS1Mat K * cartanWeylS2Mat K

/-- Evaluating `cartanWeylMat` at `s1` and `s2` recovers `cartanWeylS1Mat` and `cartanWeylS2Mat`. -/
theorem cartanWeylMat_generators (K : Type*) [Field K] :
    cartanWeylMat K .s1 = cartanWeylS1Mat K ∧ cartanWeylMat K .s2 = cartanWeylS2Mat K := by
  exact ⟨rfl, rfl⟩

/-- Explicit matrix of `cartanWeylS1Mat`. -/
theorem cartanWeylS1Mat_mat (K : Type*) [Field K] :
    (cartanWeylS1Mat K).mat = cartanMat4
      (cartanVec4 0 1 0 0) (cartanVec4 1 0 0 0)
      (cartanVec4 0 0 0 1) (cartanVec4 0 0 1 0) := by rfl

/-- Explicit matrix of `cartanWeylS2Mat`. -/
theorem cartanWeylS2Mat_mat (K : Type*) [Field K] :
    (cartanWeylS2Mat K).mat = cartanMat4
      (cartanVec4 1 0 0 0) (cartanVec4 0 0 0 1)
      (cartanVec4 0 0 1 0) (cartanVec4 0 (-1) 0 0) := by rfl

/-- Every Weyl matrix lift lies in the maximal compact subgroup $K_p =
\mathrm{GSp}_4(\mathbb{Z}_p)$. -/
theorem cartanWeylMat_mem_compact {p : ℕ} [Fact p.Prime] (w : CartanWeyl) :
    cartanWeylMat ℚ_[p] w ∈ cartanCompactSubgroup p := by
  have hs1 : cartanWeylS1Mat ℚ_[p] ∈ cartanCompactSubgroup p := by
    refine ⟨by simp [cartanWeylS1Mat], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [cartanWeylS1Mat, cartanMat4, cartanVec4]
  have hs2 : cartanWeylS2Mat ℚ_[p] ∈ cartanCompactSubgroup p := by
    refine ⟨by simp [cartanWeylS2Mat], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [cartanWeylS2Mat, cartanMat4, cartanVec4]
  cases w
  · exact (cartanCompactSubgroup p).one_mem
  · exact hs1
  · exact hs2
  · exact (cartanCompactSubgroup p).mul_mem hs1 hs2
  · exact (cartanCompactSubgroup p).mul_mem hs2 hs1
  · exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).mul_mem hs1 hs2) hs1
  · exact (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).mul_mem hs2 hs1) hs2
  · exact (cartanCompactSubgroup p).mul_mem
      ((cartanCompactSubgroup p).mul_mem
        ((cartanCompactSubgroup p).mul_mem hs1 hs2) hs1) hs2

/-- For every row index `i : Fin 4`, some Weyl matrix lift moves row `i` to row `0` up to sign. -/
theorem cartanWeylMat_row_to_zero {p : ℕ} [Fact p.Prime] (i : Fin 4) :
    ∃ w : CartanWeyl, ∀ (M : Matrix (Fin 4) (Fin 4) ℚ_[p]) j,
      ‖((cartanWeylMat ℚ_[p] w).mat * M) 0 j‖ = ‖M i j‖ := by
  fin_cases i
  · exact ⟨.e, fun M j ↦ by simp [cartanWeylMat]⟩
  · exact ⟨.s1, fun M j ↦ by
      simp [cartanWeylMat, cartanWeylS1Mat, cartanMat4, cartanVec4, Matrix.mul_apply,
        Fin.sum_univ_four]⟩
  · exact ⟨.s121, fun M j ↦ by
      simp [cartanWeylMat, cartanWeylS1Mat, cartanWeylS2Mat, cartanMat4, cartanVec4,
        Matrix.mul_apply, Fin.sum_univ_four]⟩
  · exact ⟨.s12, fun M j ↦ by
      simp [cartanWeylMat, cartanWeylS1Mat, cartanWeylS2Mat, cartanMat4, cartanVec4,
        Matrix.mul_apply, Fin.sum_univ_four]⟩

end RootDatumWeyl

/-! ### 3. Cartan Representatives $t_v$ and Dominant Cocharacters $X_*(T)^+$ -/

section DominantCocharacters

/-- Uniformizer unit $p \in \mathbb{Q}_p^\times$. -/
noncomputable def cartanPrimeUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Underlying $p$-adic value of `cartanPrimeUnit p`. -/
theorem cartanPrimeUnit_val (p : ℕ) [Fact p.Prime] :
    ((cartanPrimeUnit p : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) := by rfl

/-- $p$-adic norm of $(p : \mathbb{Q}_p)^k$ equals $(p : \mathbb{R})^{-k}$. -/
theorem cartan_norm_primeUnit_zpow (p : ℕ) [Fact p.Prime] (k : ℤ) :
    ‖((cartanPrimeUnit p ^ k : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-k) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, cartanPrimeUnit_val, Padic.norm_p, inv_zpow', zpow_neg]

/-- Cartan diagonal representative $t_v = \mathrm{diag}(p^a, p^b, p^{c-a}, p^{c-b}) \in
\mathrm{GSp}_4(\mathbb{Q}_p)$. -/
noncomputable def cartanCocharMat (p : ℕ) [Fact p.Prime] (v : CartanCochar) : CartanGSp4 ℚ_[p] :=
  cartanDiag (cartanPrimeUnit p ^ v.c) (cartanPrimeUnit p ^ v.a) (cartanPrimeUnit p ^ v.b)

/-- Expressing `cartanCocharMat` as a diagonal torus element. -/
theorem cartanCocharMat_eq_diag (p : ℕ) [Fact p.Prime] (v : CartanCochar) :
    cartanCocharMat p v =
      cartanDiag (cartanPrimeUnit p ^ v.c) (cartanPrimeUnit p ^ v.a) (cartanPrimeUnit p ^ v.b) := by
  rfl

/-- Similitude factor of `cartanCocharMat p v` equals $p^{v.c}$. -/
@[simp]
theorem cartanCocharMat_sim (p : ℕ) [Fact p.Prime] (v : CartanCochar) :
    (cartanCocharMat p v).sim = cartanPrimeUnit p ^ v.c := by rfl

/-- Explicit matrix entries of `cartanCocharMat p v`. -/
theorem cartanCocharMat_mat_apply (p : ℕ) [Fact p.Prime] (v : CartanCochar) (i j : Fin 4) :
    (cartanCocharMat p v).mat i j =
      if i = j then cartanVec4
        ((cartanPrimeUnit p ^ v.a : ℚ_[p]ˣ) : ℚ_[p])
        ((cartanPrimeUnit p ^ v.b : ℚ_[p]ˣ) : ℚ_[p])
        ((cartanPrimeUnit p ^ (v.c - v.a) : ℚ_[p]ˣ) : ℚ_[p])
        ((cartanPrimeUnit p ^ (v.c - v.b) : ℚ_[p]ˣ) : ℚ_[p]) i else 0 := by
  have hsub_a : (cartanPrimeUnit p ^ v.c * (cartanPrimeUnit p ^ v.a)⁻¹ : ℚ_[p]ˣ) =
      cartanPrimeUnit p ^ (v.c - v.a) := by rw [← zpow_sub]
  have hsub_b : (cartanPrimeUnit p ^ v.c * (cartanPrimeUnit p ^ v.b)⁻¹ : ℚ_[p]ˣ) =
      cartanPrimeUnit p ^ (v.c - v.b) := by rw [← zpow_sub]
  simp only [cartanCocharMat, cartanDiag_mat_apply, hsub_a, hsub_b]

/-- Homomorphism properties of $v \mapsto t_v$. -/
theorem cartanCocharMat_hom (p : ℕ) [Fact p.Prime] (v u : CartanCochar) :
    cartanCocharMat p 0 = 1 ∧
      cartanCocharMat p (v + u) = cartanCocharMat p v * cartanCocharMat p u ∧
      cartanCocharMat p (-v) = (cartanCocharMat p v)⁻¹ ∧
      cartanTranspose (cartanCocharMat p v) = cartanCocharMat p v := by
  have h0 : cartanCocharMat p 0 = 1 := by
    simp only [cartanCocharMat, show (0 : CartanCochar).a = 0 from rfl,
      show (0 : CartanCochar).b = 0 from rfl, show (0 : CartanCochar).c = 0 from rfl, zpow_zero]
    exact (cartanDiag_mul_and_transpose (1 : ℚ_[p]ˣ) 1 1 1 1 1).2.1
  have hadd : cartanCocharMat p (v + u) = cartanCocharMat p v * cartanCocharMat p u := by
    unfold cartanCocharMat
    rw [(cartanDiag_mul_and_transpose _ _ _ _ _ _).1]
    simp only [← zpow_add]
    rfl
  refine ⟨h0, hadd, ?_, (cartanDiag_mul_and_transpose _ _ _ 1 1 1).2.2⟩
  apply eq_inv_of_mul_eq_one_left
  have hadd' : cartanCocharMat p (-v) * cartanCocharMat p v = cartanCocharMat p (-v + v) := by
    unfold cartanCocharMat
    rw [(cartanDiag_mul_and_transpose _ _ _ _ _ _).1]
    simp only [← zpow_add]
    rfl
  rw [hadd', neg_add_cancel, h0]

/-- $t_v \in K_p \iff v = 0$. -/
theorem cartanCocharMat_mem_compact_iff (p : ℕ) [Fact p.Prime] (v : CartanCochar) :
    cartanCocharMat p v ∈ cartanCompactSubgroup p ↔ v = 0 := by
  constructor
  · intro h
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hsim : (p : ℝ) ^ (-v.c) = 1 := by
      have h1 := h.1
      simp only [cartanCocharMat, cartanDiag] at h1
      rwa [cartan_norm_primeUnit_zpow] at h1
    have hc : v.c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (1 : ℝ) < (p : ℝ) ^ (-v.c) := one_lt_zpow₀ hp1 (by omega)
        linarith
      · have : (p : ℝ) ^ (-v.c) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
        linarith
    have ha_le : ‖((cartanPrimeUnit p ^ v.a : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
      simpa [cartanCocharMat, cartanDiag_mat_apply, cartanVec4] using h.2 0 0
    have hca_le : ‖((cartanPrimeUnit p ^ (v.c - v.a) : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
      have hsub : cartanPrimeUnit p ^ v.c * (cartanPrimeUnit p ^ v.a)⁻¹ =
          cartanPrimeUnit p ^ (v.c - v.a) := by rw [← zpow_sub]
      simpa [cartanCocharMat, cartanDiag_mat_apply, cartanVec4, hsub] using h.2 2 2
    have hb_le : ‖((cartanPrimeUnit p ^ v.b : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
      simpa [cartanCocharMat, cartanDiag_mat_apply, cartanVec4] using h.2 1 1
    have hcb_le : ‖((cartanPrimeUnit p ^ (v.c - v.b) : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
      have hsub : cartanPrimeUnit p ^ v.c * (cartanPrimeUnit p ^ v.b)⁻¹ =
          cartanPrimeUnit p ^ (v.c - v.b) := by rw [← zpow_sub]
      simpa [cartanCocharMat, cartanDiag_mat_apply, cartanVec4, hsub] using h.2 3 3
    rw [cartan_norm_primeUnit_zpow] at ha_le hca_le hb_le hcb_le
    have ha0 : 0 ≤ v.a := by
      by_contra hlt; push Not at hlt
      have : (1 : ℝ) < (p : ℝ) ^ (-v.a) := one_lt_zpow₀ hp1 (by omega)
      linarith
    have ha1 : v.a ≤ 0 := by
      rw [hc, zero_sub, neg_neg] at hca_le
      by_contra hlt; push Not at hlt
      have : (1 : ℝ) < (p : ℝ) ^ v.a := one_lt_zpow₀ hp1 hlt
      linarith
    have hb0 : 0 ≤ v.b := by
      by_contra hlt; push Not at hlt
      have : (1 : ℝ) < (p : ℝ) ^ (-v.b) := one_lt_zpow₀ hp1 (by omega)
      linarith
    have hb1 : v.b ≤ 0 := by
      rw [hc, zero_sub, neg_neg] at hcb_le
      by_contra hlt; push Not at hlt
      have : (1 : ℝ) < (p : ℝ) ^ v.b := one_lt_zpow₀ hp1 hlt
      linarith
    ext <;> simp <;> omega
  · rintro rfl
    rw [(cartanCocharMat_hom p 0 0).1]
    exact (cartanCompactSubgroup p).one_mem

/-- Conjugation of `cartanCocharMat` by `cartanWeylMat w` agrees with the Weyl action `w • v`. -/
theorem cartanWeylMat_conj_cochar (p : ℕ) [Fact p.Prime] (w : CartanWeyl) (v : CartanCochar) :
    cartanWeylMat ℚ_[p] w * cartanCocharMat p v * (cartanWeylMat ℚ_[p] w)⁻¹ =
      cartanCocharMat p (w • v) := by
  have hs1 : ∀ u : CartanCochar,
      cartanWeylS1Mat ℚ_[p] * cartanCocharMat p u * (cartanWeylS1Mat ℚ_[p])⁻¹ =
        cartanCocharMat p (CartanWeyl.s1 • u) := by
    intro u
    have hinv : (cartanWeylS1Mat ℚ_[p])⁻¹ = cartanWeylS1Mat ℚ_[p] := by
      symm
      apply eq_inv_of_mul_eq_one_left
      ext1
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [cartanWeylS1Mat, cartanMat4, cartanVec4, Matrix.mul_apply, Fin.sum_univ_four]
      · simp [cartanWeylS1Mat]
    rw [hinv]
    ext1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cartanWeylS1Mat, cartanCocharMat, cartanDiag, cartanMat4, cartanVec4,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, HSMul.hSMul, SMul.smul,
          cartanWeylActCochar]
    · simp [cartanWeylS1Mat, cartanCocharMat, cartanDiag, HSMul.hSMul, SMul.smul,
        cartanWeylActCochar]
  have hs2 : ∀ u : CartanCochar,
      cartanWeylS2Mat ℚ_[p] * cartanCocharMat p u * (cartanWeylS2Mat ℚ_[p])⁻¹ =
        cartanCocharMat p (CartanWeyl.s2 • u) := by
    intro u
    have hinv : (cartanWeylS2Mat ℚ_[p])⁻¹ = cartanTranspose (cartanWeylS2Mat ℚ_[p]) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      ext1
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [cartanTranspose, cartanWeylS2Mat, cartanMat4, cartanVec4, Matrix.mul_apply,
            Fin.sum_univ_four]
      · simp [cartanTranspose, cartanWeylS2Mat]
    rw [hinv]
    have hcb2 : (cartanPrimeUnit p ^ (u.c - u.b) : ℚ_[p]ˣ) =
        cartanPrimeUnit p ^ u.c * (cartanPrimeUnit p ^ u.b)⁻¹ := by
      rw [← zpow_sub]
    ext1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cartanTranspose, cartanWeylS2Mat, cartanCocharMat, cartanDiag, cartanMat4,
          cartanVec4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, HSMul.hSMul,
          SMul.smul, cartanWeylActCochar, hcb2]
    · simp [cartanTranspose, cartanWeylS2Mat, cartanCocharMat, cartanDiag, HSMul.hSMul,
        SMul.smul, cartanWeylActCochar]
  cases w
  · simp [cartanWeylMat]; rfl
  · exact hs1 v
  · exact hs2 v
  · calc cartanWeylMat ℚ_[p] .s12 * cartanCocharMat p v * (cartanWeylMat ℚ_[p] .s12)⁻¹
        = cartanWeylS1Mat ℚ_[p] *
            (cartanWeylS2Mat ℚ_[p] * cartanCocharMat p v * (cartanWeylS2Mat ℚ_[p])⁻¹) *
            (cartanWeylS1Mat ℚ_[p])⁻¹ := by simp [cartanWeylMat, mul_assoc]
      _ = cartanCocharMat p (CartanWeyl.s1 • (CartanWeyl.s2 • v)) := by rw [hs2, hs1]
      _ = cartanCocharMat p (CartanWeyl.s12 • v) := by rw [← mul_smul]; rfl
  · calc cartanWeylMat ℚ_[p] .s21 * cartanCocharMat p v * (cartanWeylMat ℚ_[p] .s21)⁻¹
        = cartanWeylS2Mat ℚ_[p] *
            (cartanWeylS1Mat ℚ_[p] * cartanCocharMat p v * (cartanWeylS1Mat ℚ_[p])⁻¹) *
            (cartanWeylS2Mat ℚ_[p])⁻¹ := by simp [cartanWeylMat, mul_assoc]
      _ = cartanCocharMat p (CartanWeyl.s2 • (CartanWeyl.s1 • v)) := by rw [hs1, hs2]
      _ = cartanCocharMat p (CartanWeyl.s21 • v) := by rw [← mul_smul]; rfl
  · calc cartanWeylMat ℚ_[p] .s121 * cartanCocharMat p v * (cartanWeylMat ℚ_[p] .s121)⁻¹
        = cartanWeylS1Mat ℚ_[p] * (cartanWeylS2Mat ℚ_[p] *
            (cartanWeylS1Mat ℚ_[p] * cartanCocharMat p v * (cartanWeylS1Mat ℚ_[p])⁻¹) *
            (cartanWeylS2Mat ℚ_[p])⁻¹) * (cartanWeylS1Mat ℚ_[p])⁻¹ := by
              simp [cartanWeylMat, mul_assoc]
      _ = cartanCocharMat p (CartanWeyl.s1 • (CartanWeyl.s2 • (CartanWeyl.s1 • v))) := by
            rw [hs1, hs2, hs1]
      _ = cartanCocharMat p (CartanWeyl.s121 • v) := by rw [← mul_smul, ← mul_smul]; rfl
  · calc cartanWeylMat ℚ_[p] .s212 * cartanCocharMat p v * (cartanWeylMat ℚ_[p] .s212)⁻¹
        = cartanWeylS2Mat ℚ_[p] * (cartanWeylS1Mat ℚ_[p] *
            (cartanWeylS2Mat ℚ_[p] * cartanCocharMat p v * (cartanWeylS2Mat ℚ_[p])⁻¹) *
            (cartanWeylS1Mat ℚ_[p])⁻¹) * (cartanWeylS2Mat ℚ_[p])⁻¹ := by
              simp [cartanWeylMat, mul_assoc]
      _ = cartanCocharMat p (CartanWeyl.s2 • (CartanWeyl.s1 • (CartanWeyl.s2 • v))) := by
            rw [hs2, hs1, hs2]
      _ = cartanCocharMat p (CartanWeyl.s212 • v) := by rw [← mul_smul, ← mul_smul]; rfl
  · calc cartanWeylMat ℚ_[p] .w0 * cartanCocharMat p v * (cartanWeylMat ℚ_[p] .w0)⁻¹
        = cartanWeylS1Mat ℚ_[p] * (cartanWeylS2Mat ℚ_[p] * (cartanWeylS1Mat ℚ_[p] *
            (cartanWeylS2Mat ℚ_[p] * cartanCocharMat p v * (cartanWeylS2Mat ℚ_[p])⁻¹) *
            (cartanWeylS1Mat ℚ_[p])⁻¹) * (cartanWeylS2Mat ℚ_[p])⁻¹) *
            (cartanWeylS1Mat ℚ_[p])⁻¹ := by simp [cartanWeylMat, mul_assoc]
      _ = cartanCocharMat p (CartanWeyl.s1 • (CartanWeyl.s2 •
            (CartanWeyl.s1 • (CartanWeyl.s2 • v)))) := by rw [hs2, hs1, hs2, hs1]
      _ = cartanCocharMat p (CartanWeyl.w0 • v) := by
            rw [← mul_smul, ← mul_smul, ← mul_smul]; rfl

/-- Dominance predicate on $X_*(T)$: $\langle \alpha, v \rangle \ge 0$ for all
$\alpha \in \Phi^+$. -/
@[expose]
def CartanIsDominant (v : CartanCochar) : Prop :=
  ∀ α : CartanPosRoot, 0 ≤ cartanPairing α.root v

instance instDecidablePredCartanIsDominant : DecidablePred CartanIsDominant :=
  fun v ↦ inferInstanceAs (Decidable (∀ α : CartanPosRoot, 0 ≤ cartanPairing α.root v))

/-- Dominance is equivalent to the two simple-root inequalities $b \le a$ and $c \le 2b$
(equivalently $c - a \le c - b \le b \le a$). -/
theorem cartanIsDominant_iff (v : CartanCochar) :
    CartanIsDominant v ↔ v.b ≤ v.a ∧ v.c ≤ 2 * v.b := by
  constructor
  · intro h
    have h1 := h .alpha1
    have h2 := h .alpha2
    simp only [CartanPosRoot.root, cartanPairing] at h1 h2
    omega
  · rintro ⟨h1, h2⟩ α
    cases α <;> simp [CartanPosRoot.root, cartanPairing] <;> omega

/-- Conjugation of `cartanUnipMat` by `cartanCocharMat p v` scales the four root coordinates by
$p^{a-b}$, $p^{2a-c}$, $p^{a+b-c}$, and $p^{2b-c}$. -/
theorem cartanCocharMat_conj_unipMat (p : ℕ) [Fact p.Prime] (v : CartanCochar)
    (x s1 s2 s3 : ℚ_[p]) :
    cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * (cartanCocharMat p v)⁻¹ =
      cartanUnipMat
        (((cartanPrimeUnit p ^ (v.a - v.b) : ℚ_[p]ˣ) : ℚ_[p]) * x)
        (((cartanPrimeUnit p ^ (2 * v.a - v.c) : ℚ_[p]ˣ) : ℚ_[p]) * s1)
        (((cartanPrimeUnit p ^ (v.a + v.b - v.c) : ℚ_[p]ˣ) : ℚ_[p]) * s2)
        (((cartanPrimeUnit p ^ (2 * v.b - v.c) : ℚ_[p]ˣ) : ℚ_[p]) * s3) := by
  unfold cartanCocharMat
  rw [cartanDiag_conj_unipMat]
  have e1 : cartanPrimeUnit p ^ v.a * (cartanPrimeUnit p ^ v.b)⁻¹ =
      cartanPrimeUnit p ^ (v.a - v.b) := by rw [← zpow_sub]
  have e2 : cartanPrimeUnit p ^ v.a * cartanPrimeUnit p ^ v.a * (cartanPrimeUnit p ^ v.c)⁻¹ =
      cartanPrimeUnit p ^ (2 * v.a - v.c) := by rw [← zpow_add, ← zpow_sub, two_mul]
  have e3 : cartanPrimeUnit p ^ v.a * cartanPrimeUnit p ^ v.b * (cartanPrimeUnit p ^ v.c)⁻¹ =
      cartanPrimeUnit p ^ (v.a + v.b - v.c) := by rw [← zpow_add, ← zpow_sub]
  have e4 : cartanPrimeUnit p ^ v.b * cartanPrimeUnit p ^ v.b * (cartanPrimeUnit p ^ v.c)⁻¹ =
      cartanPrimeUnit p ^ (2 * v.b - v.c) := by rw [← zpow_add, ← zpow_sub, two_mul]
  rw [e1, e2, e3, e4]

/-- Dominance of $v$ is equivalent to contraction $t_v N(\mathbb{Z}_p) t_v^{-1}
\subseteq N(\mathbb{Z}_p)$. -/
theorem cartanIsDominant_iff_contractive (p : ℕ) [Fact p.Prime] (v : CartanCochar) :
    CartanIsDominant v ↔
      ∀ x s1 s2 s3 : ℚ_[p],
        cartanUnipMat x s1 s2 s3 ∈ cartanCompactSubgroup p →
          cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * (cartanCocharMat p v)⁻¹ ∈
            cartanCompactSubgroup p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro hdom x s1 s2 s3 hu
    rw [cartanUnipMat_mem_compact_iff] at hu
    rw [cartanCocharMat_conj_unipMat, cartanUnipMat_mem_compact_iff]
    rw [cartanIsDominant_iff] at hdom
    have hpow : ∀ e : ℤ, 0 ≤ e → ∀ z : ℚ_[p], ‖z‖ ≤ 1 →
        ‖((cartanPrimeUnit p ^ e : ℚ_[p]ˣ) : ℚ_[p]) * z‖ ≤ 1 := by
      intro e he z hz
      rw [norm_mul, cartan_norm_primeUnit_zpow]
      have hpe : (p : ℝ) ^ (-e) ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)
      exact le_trans (mul_le_mul hpe hz (norm_nonneg _) zero_le_one) (by norm_num)
    exact ⟨hpow _ (by omega) x hu.1, hpow _ (by omega) s1 hu.2.1,
      hpow _ (by omega) s2 hu.2.2.1, hpow _ (by omega) s3 hu.2.2.2⟩
  · intro h
    have h1 : cartanUnipMat (1 : ℚ_[p]) 0 0 1 ∈ cartanCompactSubgroup p := by
      rw [cartanUnipMat_mem_compact_iff]; simp
    have h2 := h 1 0 0 1 h1
    rw [cartanCocharMat_conj_unipMat, cartanUnipMat_mem_compact_iff] at h2
    have hle1 : (p : ℝ) ^ (-(v.a - v.b)) ≤ 1 := by
      have ha := h2.1
      rw [mul_one, cartan_norm_primeUnit_zpow] at ha
      exact ha
    have hle2 : (p : ℝ) ^ (-(2 * v.b - v.c)) ≤ 1 := by
      have hb := h2.2.2.2
      rw [mul_one, cartan_norm_primeUnit_zpow] at hb
      exact hb
    rw [cartanIsDominant_iff]
    constructor
    · by_contra hlt; push Not at hlt
      have : (1 : ℝ) < (p : ℝ) ^ (-(v.a - v.b)) := one_lt_zpow₀ hp1 (by omega)
      linarith
    · by_contra hlt; push Not at hlt
      have : (1 : ℝ) < (p : ℝ) ^ (-(2 * v.b - v.c)) := one_lt_zpow₀ hp1 (by omega)
      linarith

/-- Bundled dominant cocharacter $v \in X_*(T)^+$. -/
@[ext]
structure CartanDomCochar where
  /-- Underlying cocharacter. -/
  val : CartanCochar
  /-- Dominance proof. -/
  isDom : CartanIsDominant val
  deriving DecidableEq

/-- Canonical dominant representative of a cocharacter $v$ in its $W(C_2)$-orbit. -/
def cartanDomRep (v : CartanCochar) : CartanDomCochar :=
  let a' := max v.a (v.c - v.a)
  let b' := max v.b (v.c - v.b)
  ⟨⟨max a' b', min a' b', v.c⟩, by
    rw [cartanIsDominant_iff]
    refine ⟨min_le_max, ?_⟩
    simp only [a', b']
    omega⟩

/-- Existence and uniqueness of a dominant $W(C_2)$-conjugate for every cocharacter $v$. -/
theorem cartan_existsUnique_dominant_conjugate (v : CartanCochar) :
    ∃! u : CartanCochar, CartanIsDominant u ∧ ∃ w : CartanWeyl, w • v = u := by
  refine ⟨(cartanDomRep v).val, ⟨(cartanDomRep v).isDom, ?_⟩, ?_⟩
  · have hcases : ∀ a b c : ℤ,
        ∃ w : CartanWeyl, w • (⟨a, b, c⟩ : CartanCochar) =
          (⟨max (max a (c - a)) (max b (c - b)),
            min (max a (c - a)) (max b (c - b)), c⟩ : CartanCochar) := by
      intro a b c
      by_cases ha : c - a ≤ a <;> by_cases hb : c - b ≤ b
      · by_cases hab : b ≤ a
        · exact ⟨.e, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
        · exact ⟨.s1, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
      · by_cases hab : c - b ≤ a
        · exact ⟨.s2, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
        · exact ⟨.s12, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
      · by_cases hab : b ≤ c - a
        · exact ⟨.s121, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
        · exact ⟨.s21, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
      · by_cases hab : c - b ≤ c - a
        · exact ⟨.w0, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
        · exact ⟨.s212, by ext <;> simp [HSMul.hSMul, SMul.smul, cartanWeylActCochar] <;> omega⟩
    exact hcases v.a v.b v.c
  · rintro u ⟨hdom, w, rfl⟩
    rw [cartanIsDominant_iff] at hdom
    cases w <;> simp only [HSMul.hSMul, SMul.smul, cartanWeylActCochar, cartanDomRep] at hdom ⊢ <;>
      ext <;> dsimp only <;> omega

end DominantCocharacters

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
