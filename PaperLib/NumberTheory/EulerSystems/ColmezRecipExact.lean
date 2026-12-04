/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colmez's Temperate Reciprocity Law and Perrin-Riou's Regulators

Under standard Lean axioms, this module formalizes Perrin-Riou's big exponential $\Omega_{V, h}$
and dual big logarithm $\mathcal{L}_{V^*(1)}$ with Colmez's reciprocity law (Colmez 1998,
Theorem II.1.3, Perrin-Riou 1994, 1995) over characteristic-zero fields $K$ in finite rank $d$:
1. Rank-$d$ crystalline dual $\varphi$-modules `CrysDualMod K d`, `IsCrysDual`, `IsHodgeAdmissible`,
   `dualSwap`, `tateTwist`, and Euler operators `eulerOp` and `eulerShift` under `IsFrobRegular`.
2. Laurent-Iwasawa operators `nablaPoly`, `nablaOp`, `amiceEmbed`, `twistOp`, `invert`, `besselOp`,
   `dualBesselOp`, and `risingShiftOp` with Gamma-star factorial interpolation.
3. `bigExp`, `bigLog`, `dualBigLog`, `iwasawaPair`, `tateTrace`, `blochKatoExp`, `dualBlochKato`,
   rank-2 instances at $p = 3, 5, 7$, and sharpness counterexamples.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.ColmezRecipExact

open Matrix LaurentPolynomial

private theorem inv_eq_of_mul_eq_one {K : Type*} [CommRing K] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) K} (h : A * B = 1) : A⁻¹ = B := by
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩
  have hleft := congrArg (A⁻¹ * ·) h
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul, Matrix.mul_one] at hleft
  exact hleft.symm

/-! ### 1. Crystalline Dual $\varphi$-Modules, Filtration Weights, and Euler Operators -/

/-- A rank-$d$ crystalline dual $\varphi$-module over $K$, carrying residue prime `primeNat`,
Frobenius `frob` on $D_{\mathrm{cris}}(V)$, dual Frobenius `dualFrob` on
$D_{\mathrm{cris}}(V^*(1))$, pairing matrix `gram`, and Hodge-Tate weights `hodgeWeight`. -/
@[scoped ext]
structure CrysDualMod (K : Type*) (d : ℕ) where
  /-- Residue characteristic $p$ of the local base field. -/
  primeNat : ℕ
  /-- Matrix of the crystalline Frobenius $\varphi$ on $D_{\mathrm{cris}}(V)$. -/
  frob : Matrix (Fin d) (Fin d) K
  /-- Matrix of the dual crystalline Frobenius $\varphi^*$ on $D_{\mathrm{cris}}(V^*(1))$. -/
  dualFrob : Matrix (Fin d) (Fin d) K
  /-- Matrix of the crystalline Tate pairing $\langle \cdot, \cdot \rangle_{\mathrm{cris}}$. -/
  gram : Matrix (Fin d) (Fin d) K
  /-- Indexed Hodge-Tate filtration jump weights of $D_{\mathrm{dR}}(V)$. -/
  hodgeWeight : Fin d → ℤ

/-- Crystalline bilinear pairing $\langle x, y \rangle_{\mathrm{cris}} = x^T G y$. -/
def crysPair {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d) (x y : Fin d → K) : K :=
  dotProduct x (M.gram *ᵥ y)
/-- Vanishing of `crysPair` when the left vector is zero. -/
@[scoped simp] theorem crysPair_zero_left {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d)
    (y : Fin d → K) : crysPair M 0 y = 0 := by simp [crysPair]
/-- Vanishing of `crysPair` when the right vector is zero. -/
@[scoped simp] theorem crysPair_zero_right {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d)
    (x : Fin d → K) : crysPair M x 0 = 0 := by simp [crysPair]
/-- Bilinear additivity of `crysPair` in both arguments. -/
theorem crysPair_add_both {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d)
    (x₁ x₂ y₁ y₂ : Fin d → K) :
    crysPair M (x₁ + x₂) y₁ = crysPair M x₁ y₁ + crysPair M x₂ y₁ ∧
      crysPair M x₁ (y₁ + y₂) = crysPair M x₁ y₁ + crysPair M x₁ y₂ :=
  ⟨by simp [crysPair, add_dotProduct], by simp [crysPair, mulVec_add, dotProduct_add]⟩
/-- Left $K$-linearity of `crysPair`. -/
theorem crysPair_smul_left {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d)
    (c : K) (x y : Fin d → K) : crysPair M (c • x) y = c * crysPair M x y := by
  simp [crysPair, smul_dotProduct]
/-- Right $K$-linearity of `crysPair`. -/
theorem crysPair_smul_right {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d)
    (c : K) (x y : Fin d → K) : crysPair M x (c • y) = c * crysPair M x y := by
  simp [crysPair, mulVec_smul, dotProduct_smul]
/-- Left nondegeneracy of `crysPair` whenever `IsUnit M.gram.det`. -/
theorem eq_zero_of_forall_crysPair_left {K : Type*} [CommRing K] {d : ℕ}
    {M : CrysDualMod K d} (hG : IsUnit M.gram.det) {x : Fin d → K}
    (hx : ∀ y : Fin d → K, crysPair M x y = 0) : x = 0 := funext fun i => by
  have h1 := hx (M.gram⁻¹ *ᵥ Pi.single i 1)
  unfold crysPair at h1
  rwa [mulVec_mulVec, Matrix.mul_nonsing_inv M.gram hG, one_mulVec,
    dotProduct_single, mul_one] at h1
/-- Right nondegeneracy of `crysPair` whenever `IsUnit M.gram.det`. -/
theorem eq_zero_of_forall_crysPair_right {K : Type*} [CommRing K] {d : ℕ}
    {M : CrysDualMod K d} (hG : IsUnit M.gram.det) {y : Fin d → K}
    (hy : ∀ x : Fin d → K, crysPair M x y = 0) : y = 0 := by
  have hgy : M.gram *ᵥ y = 0 := funext fun i => by
    have hi := hy (Pi.single i 1)
    unfold crysPair at hi
    rwa [single_dotProduct, one_mul] at hi
  have hinv := congrArg (M.gram⁻¹ *ᵥ ·) hgy
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul M.gram hG, one_mulVec, mulVec_zero] at hinv
/-- Crystalline Tate-duality predicate: $p \ge 2$, invertible `M.gram` and `M.frob`, and
$p \cdot (\varphi^T G \varphi^*) = G$. -/
def IsCrysDual {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) : Prop :=
  2 ≤ M.primeNat ∧ IsUnit M.gram.det ∧ IsUnit M.frob.det ∧
    (M.primeNat : K) • (M.frob.transpose * M.gram * M.dualFrob) = M.gram
/-- Definitional characterization of `IsCrysDual M`. -/
theorem isCrysDual_iff {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) :
    IsCrysDual M ↔ 2 ≤ M.primeNat ∧ IsUnit M.gram.det ∧ IsUnit M.frob.det ∧
      (M.primeNat : K) • (M.frob.transpose * M.gram * M.dualFrob) = M.gram := Iff.rfl
/-- Hodge-Tate amplitude admissibility at bound $h \ge 1$: all weights lie in $[1 - h, h]$. -/
def IsHodgeAdmissible {K : Type*} {d : ℕ} (M : CrysDualMod K d) (h : ℕ) : Prop :=
  1 ≤ h ∧ ∀ i : Fin d, 1 - (h : ℤ) ≤ M.hodgeWeight i ∧ M.hodgeWeight i ≤ (h : ℤ)
/-- Nonzero cast of `M.primeNat` in a characteristic-zero field under `IsCrysDual M`. -/
theorem primeNat_cast_ne_zero {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) : (M.primeNat : K) ≠ 0 := by
  have hp2 : 2 ≤ M.primeNat := hM.1
  exact Nat.cast_ne_zero.mpr (by omega)
/-- Automatic invertibility of `M.dualFrob.det` from `IsCrysDual M`. -/
theorem isUnit_dualFrob_det {K : Type*} [Field K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) : IsUnit M.dualFrob.det := by
  have hdet := congrArg Matrix.det hM.2.2.2
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose] at hdet
  refine Ne.isUnit fun hz => hM.2.1.ne_zero ?_
  rw [hz, mul_zero, mul_zero] at hdet
  exact hdet.symm
/-- Crystalline Frobenius pairing equivariance
`crysPair M (M.frob *ᵥ x) (M.dualFrob *ᵥ y) = p⁻¹ * crysPair M x y`. -/
theorem crysPair_frob_equivariant {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (x y : Fin d → K) :
    crysPair M (M.frob *ᵥ x) (M.dualFrob *ᵥ y) = (M.primeNat : K)⁻¹ * crysPair M x y := by
  have hmat : M.frob.transpose * M.gram * M.dualFrob = (M.primeNat : K)⁻¹ • M.gram := by
    calc
      M.frob.transpose * M.gram * M.dualFrob
          = ((M.primeNat : K)⁻¹ * (M.primeNat : K)) •
              (M.frob.transpose * M.gram * M.dualFrob) := by
            rw [inv_mul_cancel₀ (primeNat_cast_ne_zero hM), one_smul]
      _ = (M.primeNat : K)⁻¹ • M.gram := by rw [mul_smul, hM.2.2.2]
  unfold crysPair
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    hmat, smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- Cartier-Tate dual swap exchanging $(V, \varphi, w)$ with $(V^*(1), \varphi^*, 1 - w)$. -/
def dualSwap {K : Type*} {d : ℕ} (M : CrysDualMod K d) : CrysDualMod K d where
  primeNat := M.primeNat
  frob := M.dualFrob
  dualFrob := M.frob
  gram := M.gram.transpose
  hodgeWeight := fun i => 1 - M.hodgeWeight i
/-- Involutivity `dualSwap (dualSwap M) = M`. -/
@[scoped simp] theorem dualSwap_involutive {K : Type*} {d : ℕ} (M : CrysDualMod K d) :
    dualSwap (dualSwap M) = M :=
  CrysDualMod.ext rfl rfl rfl (by simp [dualSwap]) (by simp [dualSwap])
/-- Symmetry `crysPair (dualSwap M) y x = crysPair M x y`. -/
theorem crysPair_dualSwap {K : Type*} [CommRing K] {d : ℕ} (M : CrysDualMod K d)
    (x y : Fin d → K) : crysPair (dualSwap M) y x = crysPair M x y := by
  unfold crysPair dualSwap
  dsimp only
  rw [dotProduct_comm, ← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
/-- Preservation of `IsCrysDual` under `dualSwap`. -/
theorem isCrysDual_dualSwap {K : Type*} [Field K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) : IsCrysDual (dualSwap M) := by
  refine ⟨hM.1, by simpa [dualSwap] using hM.2.1, isUnit_dualFrob_det hM, ?_⟩
  dsimp only [dualSwap]
  have htr := congrArg Matrix.transpose hM.2.2.2
  rwa [transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc] at htr
/-- Preservation of `IsHodgeAdmissible` under `dualSwap` on $[1 - h, h]$. -/
theorem isHodgeAdmissible_dualSwap {K : Type*} {d : ℕ}
    {M : CrysDualMod K d} {h : ℕ} (hH : IsHodgeAdmissible M h) :
    IsHodgeAdmissible (dualSwap M) h := by
  refine ⟨hH.1, fun i => ?_⟩
  have hi := hH.2 i
  dsimp only [dualSwap]
  exact ⟨by omega, by omega⟩
/-- Cyclotomic Tate twist $M(j)$ ($j \in \mathbb{Z}$), scaling $\varphi \mapsto p^{-j} \varphi$,
$\varphi^* \mapsto p^j \varphi^*$, and shifting Hodge-Tate weights by $+j$. -/
noncomputable def tateTwist {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (j : ℤ) : CrysDualMod K d where
  primeNat := M.primeNat
  frob := ((M.primeNat : K) ^ (-j)) • M.frob
  dualFrob := ((M.primeNat : K) ^ j) • M.dualFrob
  gram := M.gram
  hodgeWeight := fun i => M.hodgeWeight i + j
/-- Identity action `tateTwist M 0 = M`. -/
@[scoped simp] theorem tateTwist_zero {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) :
    tateTwist M 0 = M :=
  CrysDualMod.ext rfl (by simp [tateTwist]) (by simp [tateTwist]) rfl (by simp [tateTwist])
/-- Additivity `tateTwist (tateTwist M j) k = tateTwist M (j + k)` whenever $(p : K) \neq 0$. -/
theorem tateTwist_add {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d)
    (hp : (M.primeNat : K) ≠ 0) (j k : ℤ) :
    tateTwist (tateTwist M j) k = tateTwist M (j + k) := by
  refine CrysDualMod.ext rfl ?_ ?_ rfl (funext fun _ => ?_)
  · dsimp only [tateTwist]
    rw [smul_smul, ← zpow_add₀ hp, neg_add_rev, add_comm (-k) (-j)]
  · dsimp only [tateTwist]
    rw [smul_smul, ← zpow_add₀ hp, add_comm k j]
  · dsimp only [tateTwist]
    omega
/-- Anticommutation `dualSwap (tateTwist M j) = tateTwist (dualSwap M) (-j)`. -/
theorem dualSwap_tateTwist {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) (j : ℤ) :
    dualSwap (tateTwist M j) = tateTwist (dualSwap M) (-j) := by
  refine CrysDualMod.ext rfl (by simp [dualSwap, tateTwist]) (by simp [dualSwap, tateTwist]) rfl
    (funext fun _ => ?_)
  dsimp only [dualSwap, tateTwist]
  omega
/-- Preservation of `IsCrysDual` under arbitrary integer Tate twists `tateTwist M j`. -/
theorem isCrysDual_tateTwist {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (j : ℤ) : IsCrysDual (tateTwist M j) := by
  have hp : (M.primeNat : K) ≠ 0 := primeNat_cast_ne_zero hM
  have hpj : (M.primeNat : K) ^ (-j) ≠ 0 := zpow_ne_zero (-j) hp
  refine ⟨hM.1, hM.2.1, ?_, ?_⟩
  · dsimp only [tateTwist]
    rw [Matrix.det_smul, Fintype.card_fin]
    exact IsUnit.mul (Ne.isUnit (pow_ne_zero d hpj)) hM.2.2.1
  · dsimp only [tateTwist]
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      mul_assoc, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, mul_one]
    exact hM.2.2.2
/-- Amplitude shift law for `IsHodgeAdmissible` under nonnegative Tate twist $j \in \mathbb{N}$. -/
theorem isHodgeAdmissible_tateTwist {K : Type*} [Field K] {d : ℕ}
    {M : CrysDualMod K d} {h : ℕ} (hH : IsHodgeAdmissible M h) (j : ℕ) :
    IsHodgeAdmissible (tateTwist M (j : ℤ)) (h + j) := by
  have hh1 : 1 ≤ h := hH.1
  refine ⟨by omega, fun i => ?_⟩
  have hi := hH.2 i
  dsimp only [tateTwist]
  exact ⟨by omega, by omega⟩
/-- Matrix adjoint identity $\varphi^T G = p^{-1} G (\varphi^*)^{-1}$ under `IsCrysDual M`. -/
theorem frob_transpose_mul_gram {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) :
    M.frob.transpose * M.gram = (M.primeNat : K)⁻¹ • (M.gram * M.dualFrob⁻¹) := by
  have hd : IsUnit M.dualFrob.det := isUnit_dualFrob_det hM
  have h1 := congrArg (· * M.dualFrob⁻¹) hM.2.2.2
  rw [smul_mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv M.dualFrob hd,
    Matrix.mul_one] at h1
  have h2 := congrArg ((M.primeNat : K)⁻¹ • ·) h1
  rwa [smul_smul, inv_mul_cancel₀ (primeNat_cast_ne_zero hM), one_smul] at h2
/-- Dual matrix adjoint identity $(p^{-1} \varphi^{-1})^T G = G \varphi^*$ under `IsCrysDual M`. -/
theorem invFrob_transpose_mul_gram {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) :
    ((M.primeNat : K)⁻¹ • M.frob⁻¹).transpose * M.gram = M.gram * M.dualFrob := by
  have hfT : IsUnit M.frob.transpose.det := by simpa using hM.2.2.1
  have h1 := congrArg ((M.frob.transpose)⁻¹ * ·) hM.2.2.2
  rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul M.frob.transpose hfT, Matrix.one_mul] at h1
  have h2 := congrArg ((M.primeNat : K)⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ (primeNat_cast_ne_zero hM), one_smul, ← smul_mul_assoc,
    ← transpose_nonsing_inv, ← transpose_smul] at h2
  exact h2.symm
/-- Perrin-Riou's crystalline Frobenius slope-shifting Euler operator
$\mathcal{E}_M = (1 - p^{-1}\varphi^{-1})(1 - \varphi)^{-1} \in M_d(K)$. -/
noncomputable def eulerOp {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) :
    Matrix (Fin d) (Fin d) K :=
  (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) * (1 - M.frob)⁻¹
/-- Weighted crystalline Euler operator $\mathcal{E}_M(j) = \mathcal{E}_{M(j)}$ at twist $j$. -/
noncomputable def eulerShift {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) (j : ℤ) :
    Matrix (Fin d) (Fin d) K := eulerOp (tateTwist M j)
/-- Specialization `eulerShift M 0 = eulerOp M`. -/
@[scoped simp] theorem eulerShift_zero {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) :
    eulerShift M 0 = eulerOp M := by rw [eulerShift, tateTwist_zero]
/-- Twist-shift composition `eulerShift (tateTwist M j) k = eulerShift M (j + k)`. -/
theorem eulerShift_tateTwist {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d)
    (hp : (M.primeNat : K) ≠ 0) (j k : ℤ) :
    eulerShift (tateTwist M j) k = eulerShift M (j + k) := by
  rw [eulerShift, tateTwist_add M hp j k, ← eulerShift]
/-- Non-exceptional Frobenius regularity (`1 ∉ Spec(φ)` and `p⁻¹ ∉ Spec(φ⁻¹)`). -/
def IsFrobRegular {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) : Prop :=
  IsUnit (1 - M.frob).det ∧ IsUnit (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).det
/-- Definitional characterization of `IsFrobRegular M`. -/
theorem isFrobRegular_iff {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) :
    IsFrobRegular M ↔
      IsUnit (1 - M.frob).det ∧ IsUnit (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).det := Iff.rfl
/-- Twist-regularity predicate at cyclotomic weight $j \in \mathbb{Z}$. -/
def IsTwistRegular {K : Type*} [Field K] {d : ℕ} (M : CrysDualMod K d) (j : ℤ) : Prop :=
  IsFrobRegular (tateTwist M j)
/-- Commutation of $1 - p^{-1}\varphi^{-1}$ and $1 - \varphi$ whenever `IsUnit M.frob.det`. -/
theorem comm_euler_factors {K : Type*} [Field K] {d : ℕ} {M : CrysDualMod K d}
    (hf : IsUnit M.frob.det) :
    (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) * (1 - M.frob) =
      (1 - M.frob) * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) := by
  have hl : (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) * (1 - M.frob) =
      1 - M.frob - (M.primeNat : K)⁻¹ • M.frob⁻¹ +
        (M.primeNat : K)⁻¹ • (M.frob⁻¹ * M.frob) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc]
    abel
  have hr : (1 - M.frob) * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) =
      1 - M.frob - (M.primeNat : K)⁻¹ • M.frob⁻¹ +
        (M.primeNat : K)⁻¹ • (M.frob * M.frob⁻¹) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, mul_smul_comm]
    abel
  rw [hl, hr, Matrix.nonsing_inv_mul M.frob hf, Matrix.mul_nonsing_inv M.frob hf]
/-- Invertibility of `(eulerOp M).det` under `IsFrobRegular M`. -/
theorem isUnit_eulerOp_det {K : Type*} [Field K] {d : ℕ} {M : CrysDualMod K d}
    (hReg : IsFrobRegular M) : IsUnit (eulerOp M).det := by
  unfold eulerOp
  rw [Matrix.det_mul]
  exact IsUnit.mul hReg.2 (Matrix.isUnit_nonsing_inv_det (1 - M.frob) hReg.1)
/-- Determinant ratio `(eulerOp M).det = (1 - p⁻¹ φ⁻¹).det / (1 - φ).det`. -/
theorem det_eulerOp_eq_div {K : Type*} [Field K] {d : ℕ} {M : CrysDualMod K d}
    (h1 : IsUnit (1 - M.frob).det) :
    (eulerOp M).det = (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).det / (1 - M.frob).det := by
  rw [eq_div_iff h1.ne_zero, ← Matrix.det_mul]
  unfold eulerOp
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.mul_one]
/-- Explicit inverse formula `(eulerOp M)⁻¹ = (1 - φ) * (1 - p⁻¹ φ⁻¹)⁻¹` under `IsFrobRegular M`. -/
theorem eulerOp_inv_eq {K : Type*} [Field K] {d : ℕ} {M : CrysDualMod K d}
    (hReg : IsFrobRegular M) :
    (eulerOp M)⁻¹ = (1 - M.frob) * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹)⁻¹ := by
  apply inv_eq_of_mul_eq_one
  unfold eulerOp
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - M.frob)⁻¹,
    Matrix.nonsing_inv_mul (1 - M.frob) hReg.1, Matrix.one_mul, Matrix.mul_nonsing_inv _ hReg.2]
/-- Equivalence of non-exceptional Frobenius regularity under `dualSwap`. -/
theorem isFrobRegular_dualSwap_iff {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) :
    IsFrobRegular (dualSwap M) ↔ IsFrobRegular M := by
  have hsub1 : (1 - M.frob).transpose * M.gram =
      M.gram * (1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹) := by
    rw [transpose_sub, transpose_one, sub_mul, one_mul, frob_transpose_mul_gram hM,
      mul_sub, mul_one, mul_smul_comm]
  have hsub2 : (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).transpose * M.gram =
      M.gram * (1 - M.dualFrob) := by
    rw [transpose_sub, transpose_one, sub_mul, one_mul, invFrob_transpose_mul_gram hM,
      mul_sub, mul_one]
  have hdet1 := congrArg Matrix.det hsub1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul] at hdet1
  have hdet2 := congrArg Matrix.det hsub2
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul] at hdet2
  have hg0 : M.gram.det ≠ 0 := hM.2.1.ne_zero
  have heq1 : (1 - M.frob).det = (1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹).det :=
    mul_right_cancel₀ hg0 (hdet1.trans (mul_comm _ _))
  have heq2 : (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).det = (1 - M.dualFrob).det :=
    mul_right_cancel₀ hg0 (hdet2.trans (mul_comm _ _))
  unfold IsFrobRegular dualSwap
  dsimp only
  rw [← heq2, ← heq1, and_comm]
/-- Equivalence of twist-regularity at $+j$ on $M$ and $-j$ on $M^*(1)$. -/
theorem isTwistRegular_dualSwap_iff {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (j : ℤ) :
    IsTwistRegular (dualSwap M) (-j) ↔ IsTwistRegular M j := by
  unfold IsTwistRegular
  rw [← dualSwap_tateTwist M j]
  exact isFrobRegular_dualSwap_iff (isCrysDual_tateTwist hM j)
/-- **Fundamental Crystalline Euler Adjointness**: under `IsCrysDual M` and `IsFrobRegular M`,
$(\mathcal{E}_M)^T G \mathcal{E}_{M^*(1)} = G$. -/
theorem eulerOp_transpose_gram_mul_dual {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (hReg : IsFrobRegular M) :
    (eulerOp M).transpose * M.gram * eulerOp (dualSwap M) = M.gram := by
  have hRegDual : IsFrobRegular (dualSwap M) := (isFrobRegular_dualSwap_iff hM).mpr hReg
  have hcomm : eulerOp M = (1 - M.frob)⁻¹ * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) := by
    calc
      eulerOp M = ((1 - M.frob)⁻¹ * (1 - M.frob)) * eulerOp M := by
            rw [Matrix.nonsing_inv_mul (1 - M.frob) hReg.1, Matrix.one_mul]
      _ = (1 - M.frob)⁻¹ * ((1 - M.frob) * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹)) *
            (1 - M.frob)⁻¹ := by
            unfold eulerOp
            simp only [Matrix.mul_assoc]
      _ = (1 - M.frob)⁻¹ * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) *
            ((1 - M.frob) * (1 - M.frob)⁻¹) := by
            rw [← comm_euler_factors hM.2.2.1]
            simp only [Matrix.mul_assoc]
      _ = (1 - M.frob)⁻¹ * (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹) := by
            rw [Matrix.mul_nonsing_inv (1 - M.frob) hReg.1, Matrix.mul_one]
  have hA : (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).transpose * M.gram =
      M.gram * (1 - M.dualFrob) := by
    rw [transpose_sub, transpose_one, sub_mul, one_mul, invFrob_transpose_mul_gram hM,
      mul_sub, mul_one]
  have hB : (1 - M.frob).transpose * M.gram =
      M.gram * (1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹) := by
    rw [transpose_sub, transpose_one, sub_mul, one_mul, frob_transpose_mul_gram hM,
      mul_sub, mul_one, mul_smul_comm]
  have hBT : IsUnit (1 - M.frob).transpose.det := by
    rw [Matrix.det_transpose]
    exact hReg.1
  have hRD1 : IsUnit (1 - M.dualFrob).det := hRegDual.1
  have hRD2 : IsUnit (1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹).det := hRegDual.2
  have h1 := congrArg ((1 - M.frob).transpose⁻¹ * ·) hB
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBT, Matrix.one_mul] at h1
  have hBinv := congrArg (· * (1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹)⁻¹) h1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRD2, Matrix.mul_one,
    ← transpose_nonsing_inv] at hBinv
  calc
    (eulerOp M).transpose * M.gram * eulerOp (dualSwap M)
        = (1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).transpose *
            (((1 - M.frob)⁻¹).transpose * M.gram) *
            ((1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹) * (1 - M.dualFrob)⁻¹) := by
          rw [hcomm, transpose_mul]
          unfold eulerOp dualSwap
          simp only [Matrix.mul_assoc]
    _ = ((1 - (M.primeNat : K)⁻¹ • M.frob⁻¹).transpose * M.gram) *
          (((1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹)⁻¹ *
            (1 - (M.primeNat : K)⁻¹ • M.dualFrob⁻¹)) * (1 - M.dualFrob)⁻¹) := by
          rw [hBinv.symm]
          simp only [Matrix.mul_assoc]
    _ = M.gram * ((1 - M.dualFrob) * (1 - M.dualFrob)⁻¹) := by
          rw [hA, Matrix.nonsing_inv_mul _ hRD2, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = M.gram := by rw [Matrix.mul_nonsing_inv (1 - M.dualFrob) hRD1, Matrix.mul_one]
/-- Pairing form of crystalline Euler adjointness at cyclotomic twist $j \in \mathbb{Z}$. -/
theorem crysPair_eulerShift_adjoint {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) {j : ℤ} (hReg : IsTwistRegular M j)
    (x y : Fin d → K) :
    crysPair M (eulerShift M j *ᵥ x) y =
      crysPair M x ((eulerShift (dualSwap M) (-j))⁻¹ *ᵥ y) := by
  have hMj : IsCrysDual (tateTwist M j) := isCrysDual_tateTwist hM j
  have hDualReg : IsFrobRegular (dualSwap (tateTwist M j)) :=
    (isFrobRegular_dualSwap_iff hMj).mpr hReg
  have heuDual : IsUnit (eulerOp (dualSwap (tateTwist M j))).det := isUnit_eulerOp_det hDualReg
  have hinv := congrArg (· * (eulerOp (dualSwap (tateTwist M j)))⁻¹)
    (eulerOp_transpose_gram_mul_dual hMj hReg)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ heuDual, Matrix.mul_one,
    dualSwap_tateTwist, ← eulerShift] at hinv
  have hgram : (tateTwist M j).gram = M.gram := rfl
  rw [hgram] at hinv
  unfold crysPair eulerShift
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← eulerShift, hinv,
    ← mulVec_mulVec]

/-! ### 2. Tempered Laurent-Iwasawa Differential, Twist, and Involution Calculus -/

private theorem coeff_finsupp_single_mul {K : Type*} [CommRing K]
    (g : ℤ → K) (f : LaurentPolynomial K) (n : ℤ) :
    (f.coeff.sum fun m c => C (g m * c) * T m).coeff n = g n * f.coeff n := by
  simp_rw [← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
  by_cases hn : n ∈ f.coeff.support
  · rw [Finsupp.sum, Finset.sum_eq_single n]
    · exact Finsupp.single_eq_same
    · exact fun b _ hbn => Finsupp.single_eq_of_ne' hbn
    · exact fun habs => False.elim (habs hn)
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero, Finsupp.sum, Finset.sum_eq_zero]
    exact fun b hb => Finsupp.single_eq_of_ne' fun h => hn (h ▸ hb)

private theorem coeff_finset_sum_C_mul_T {K : Type*} [Semiring K]
    (s : Finset ℤ) (g : ℤ → K) (n : ℤ) :
    (∑ m ∈ s, C (g m) * T m).coeff n = if n ∈ s then g n else 0 := by
  simp_rw [← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hn : n ∈ s
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · exact Finsupp.single_eq_same
    · exact fun b _ hbn => Finsupp.single_eq_of_ne' hbn
    · exact fun habs => False.elim (habs hn)
  · rw [ite_eq_right hn, Finset.sum_eq_zero]
    exact fun b hb => Finsupp.single_eq_of_ne' fun h => hn (h ▸ hb)

private theorem C_mul_T_mul_C_mul_T {K : Type*} [CommRing K] (a b : K) (m n : ℤ) :
    (C a * T m) * (C b * T n) = C (a * b) * T (m + n) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
    AddMonoidAlgebra.single_mul_single]
/-- Polynomial Iwasawa differential operator $\nabla_{\mathrm{poly}}(P) = (1 + X) P'(X)$. -/
noncomputable def nablaPoly {K : Type*} [CommRing K] (P : Polynomial K) : Polynomial K :=
  (1 + Polynomial.X) * Polynomial.derivative P
/-- Leibniz product rule for `nablaPoly` on `Polynomial K`. -/
theorem nablaPoly_mul {K : Type*} [CommRing K] (P Q : Polynomial K) :
    nablaPoly (P * Q) = nablaPoly P * Q + P * nablaPoly Q := by
  unfold nablaPoly
  rw [Polynomial.derivative_mul]
  ring
/-- Eigenfunction identity $\nabla_{\mathrm{poly}}((1 + X)^n) = n (1 + X)^n$. -/
theorem nablaPoly_one_add_X_pow {K : Type*} [CommRing K] (n : ℕ) :
    nablaPoly ((1 + Polynomial.X : Polynomial K) ^ n) =
      (n : K) • ((1 + Polynomial.X : Polynomial K) ^ n) := by
  induction n with
  | zero => simp [nablaPoly]
  | succ m ih =>
    have h1 : nablaPoly (1 + Polynomial.X : Polynomial K) = 1 + Polynomial.X := by
      unfold nablaPoly
      rw [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_add, mul_one]
    rw [pow_succ, nablaPoly_mul, ih, h1, Algebra.smul_def, Algebra.smul_def, Nat.cast_succ,
      map_add, map_one]
    ring
/-- Amice-Mahler ring homomorphism $K[X] \to K[T, T^{-1}]$ sending $X \mapsto T - 1$. -/
noncomputable def amiceEmbed {K : Type*} [CommRing K] : Polynomial K →+* LaurentPolynomial K :=
  Polynomial.eval₂RingHom C (T 1 - 1)
/-- `amiceEmbed` sends $X \in K[X]$ to $T^1 - 1$. -/
@[scoped simp] theorem amiceEmbed_X {K : Type*} [CommRing K] :
    amiceEmbed (Polynomial.X : Polynomial K) = T 1 - 1 := by simp [amiceEmbed]
/-- Logarithmic Iwasawa derivation $\nabla$ on `LaurentPolynomial K` ($\nabla(T^m) = m T^m$). -/
noncomputable def nablaOp {K : Type*} [CommRing K]
    (f : LaurentPolynomial K) : LaurentPolynomial K :=
  f.coeff.sum fun m c => C ((m : K) * c) * T m
/-- Coefficient formula `(nablaOp f).coeff n = (n : K) * f.coeff n`. -/
@[scoped simp] theorem coeff_nablaOp {K : Type*} [CommRing K] (f : LaurentPolynomial K) (n : ℤ) :
    (nablaOp f).coeff n = (n : K) * f.coeff n :=
  coeff_finsupp_single_mul (fun m => (m : K)) f n
/-- Additivity of `nablaOp` on `LaurentPolynomial K`. -/
theorem nablaOp_add {K : Type*} [CommRing K] (f g : LaurentPolynomial K) :
    nablaOp (f + g) = nablaOp f + nablaOp g := by
  ext n
  simp [mul_add]
/-- Action of `nablaOp` on monomials $C(a) T^m$. -/
theorem nablaOp_C_mul_T {K : Type*} [CommRing K] (a : K) (m : ℤ) :
    nablaOp (C a * T m) = C ((m : K) * a) * T m := by
  ext n
  rw [coeff_nablaOp, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
  change (n : K) * Finsupp.single m a n = Finsupp.single m ((m : K) * a) n
  by_cases hmn : m = n
  · subst hmn
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne' hmn, Finsupp.single_eq_of_ne' hmn, mul_zero]
/-- Leibniz derivation law $\nabla(f g) = \nabla(f) g + f \nabla(g)$ on `LaurentPolynomial K`. -/
theorem nablaOp_mul {K : Type*} [CommRing K] (f g : LaurentPolynomial K) :
    nablaOp (f * g) = nablaOp f * g + f * nablaOp g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, nablaOp_add, hp, hq, nablaOp_add, add_mul, add_mul]
    abel
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, nablaOp_add, hp, hq, nablaOp_add, mul_add, mul_add]
      abel
    | C_mul_T n b =>
      rw [C_mul_T_mul_C_mul_T, nablaOp_C_mul_T, nablaOp_C_mul_T, nablaOp_C_mul_T,
        C_mul_T_mul_C_mul_T, C_mul_T_mul_C_mul_T, ← add_mul, ← map_add, Int.cast_add]
      congr 2
      ring
/-- Intertwining `amiceEmbed (nablaPoly P) = nablaOp (amiceEmbed P)`. -/
theorem amiceEmbed_nablaPoly {K : Type*} [CommRing K] (P : Polynomial K) :
    amiceEmbed (nablaPoly P) = nablaOp (amiceEmbed P) := by
  induction P using Polynomial.induction_on with
  | C a => simpa [nablaPoly, amiceEmbed] using (nablaOp_C_mul_T a 0).symm
  | add p q hp hq =>
    unfold nablaPoly at hp hq ⊢
    rw [Polynomial.derivative_add, mul_add, map_add, hp, hq, map_add, nablaOp_add]
  | monomial n a ih =>
    have h0 : nablaOp (C (1 : K) * T 0) = 0 := by
      rw [nablaOp_C_mul_T]
      simp
    have h1 : nablaOp (C (1 : K) * T 1) = T 1 := by
      rw [nablaOp_C_mul_T]
      simp
    have hsub : nablaOp (T 1 - 1 : LaurentPolynomial K) + nablaOp (C (1 : K) * T 0) =
        nablaOp (C (1 : K) * T 1) := by
      rw [← nablaOp_add]
      congr 1
      simp
    rw [h0, h1, add_zero] at hsub
    have hX : amiceEmbed (nablaPoly (Polynomial.X : Polynomial K)) =
        nablaOp (amiceEmbed (Polynomial.X : Polynomial K)) := by
      rw [amiceEmbed_X, hsub]
      simp [nablaPoly, amiceEmbed]
    rw [pow_succ, ← mul_assoc, nablaPoly_mul, map_add, map_mul, map_mul, ih, hX, ← nablaOp_mul,
      ← map_mul]
/-- Anticommutation $\iota(\nabla f) = -\nabla(\iota f)$ between `invert` and `nablaOp`. -/
@[scoped simp] theorem invert_nablaOp {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    invert (nablaOp f) = -nablaOp (invert f) := by
  ext n
  simp
/-- Cyclotomic twist operator $\mathrm{Tw}^j(f) = T^j \cdot f$ on `LaurentPolynomial K`. -/
noncomputable def twistOp {K : Type*} [CommRing K] (j : ℤ)
    (f : LaurentPolynomial K) : LaurentPolynomial K := T j * f
/-- Coefficient shift `(twistOp j f).coeff n = f.coeff (n - j)` for `twistOp`. -/
@[scoped simp]
theorem coeff_twistOp {K : Type*} [CommRing K] (j : ℤ) (f : LaurentPolynomial K) (n : ℤ) :
    (twistOp j f).coeff n = f.coeff (n - j) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    unfold twistOp at hp hq ⊢
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
  | C_mul_T m a =>
    unfold twistOp
    have h1 : T j * (C a * T m) = C a * T (j + m) := by
      simpa using C_mul_T_mul_C_mul_T (1 : K) a j m
    rw [h1, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    change Finsupp.single (j + m) a n = Finsupp.single m a (n - j)
    by_cases hjm : j + m = n
    · rw [← hjm, add_sub_cancel_left, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' hjm, Finsupp.single_eq_of_ne' (show m ≠ n - j by omega)]
/-- Group-action law `twistOp j (twistOp k f) = twistOp (j + k) f`. -/
theorem twistOp_add {K : Type*} [CommRing K] (j k : ℤ) (f : LaurentPolynomial K) :
    twistOp j (twistOp k f) = twistOp (j + k) f := by
  unfold twistOp
  rw [← mul_assoc, ← T_add]
/-- Twist-derivation commutation law $\nabla(\mathrm{Tw}^j f) = \mathrm{Tw}^j(\nabla f + j f)$. -/
theorem nablaOp_twistOp {K : Type*} [CommRing K] (j : ℤ) (f : LaurentPolynomial K) :
    nablaOp (twistOp j f) = twistOp j (nablaOp f + (j : K) • f) := by
  ext n
  simp only [coeff_nablaOp, coeff_twistOp, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring
/-- Coordinatewise logarithmic differential operator $\nabla$ on $D \otimes K[T, T^{-1}]$. -/
noncomputable def nablaVec {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K := fun i => nablaOp (x i)
/-- Coordinatewise cyclotomic twist $\mathrm{Tw}^j$ on $D \otimes K[T, T^{-1}]$. -/
noncomputable def twistVec {K : Type*} [CommRing K] {d : ℕ} (j : ℤ)
    (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K := fun i => twistOp j (x i)
/-- Coordinatewise Iwasawa involution $\iota$ on $D \otimes K[T, T^{-1}]$. -/
noncomputable def iotaVec {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K := fun i => invert (x i)
/-- Involutivity `iotaVec (iotaVec x) = x` and anticommutation with `nablaVec`. -/
theorem iotaVec_involutive_and_nablaVec {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) :
    iotaVec (iotaVec x) = x ∧ iotaVec (nablaVec x) = -nablaVec (iotaVec x) :=
  ⟨funext fun i => involutive_invert (x i), funext fun i => by simp [iotaVec, nablaVec]⟩
/-- Group-action composition `twistVec j (twistVec k x) = twistVec (j + k) x`. -/
theorem twistVec_add {K : Type*} [CommRing K] {d : ℕ} (j k : ℤ)
    (x : Fin d → LaurentPolynomial K) : twistVec j (twistVec k x) = twistVec (j + k) x :=
  funext fun i => twistOp_add j k (x i)

/-! ### 3. Perrin-Riou Bessel Polynomials and Gamma-Star Factorial Interpolation -/
/-- Perrin-Riou falling-factorial scalar $P_h(j) = \prod_{r=0}^{h-1} (j - r) \in K$. -/
def besselFactor (K : Type*) [CommRing K] (h : ℕ) (j : ℤ) : K :=
  ∏ r ∈ Finset.range h, ((j : K) - (r : K))
/-- Dual $\iota$-reflected Bessel scalar $P_h(-j) = \prod_{r=0}^{h-1} (-j - r) \in K$. -/
def dualFactor (K : Type*) [CommRing K] (h : ℕ) (j : ℤ) : K :=
  ∏ r ∈ Finset.range h, (-(j : K) - (r : K))
/-- Rising shift scalar $R_j(k) = \prod_{r=0}^{j-1} (k + r + 1) \in K$. -/
def risingFactor (K : Type*) [CommRing K] (j : ℕ) (k : ℤ) : K :=
  ∏ r ∈ Finset.range j, ((k : K) + (r : K) + 1)
/-- Base value `besselFactor K 0 j = 1`. -/
@[scoped simp]
theorem besselFactor_zero (K : Type*) [CommRing K] (j : ℤ) : besselFactor K 0 j = 1 := by
  simp [besselFactor]
/-- Step recurrence `besselFactor K (h + 1) j = besselFactor K h j * (j - h)`. -/
theorem besselFactor_succ (K : Type*) [CommRing K] (h : ℕ) (j : ℤ) :
    besselFactor K (h + 1) j = besselFactor K h j * ((j : K) - (h : K)) :=
  Finset.prod_range_succ _ h
/-- Vanishing of `besselFactor K h (r : ℤ)` for critical weights $0 \le r < h$. -/
theorem besselFactor_eq_zero_of_lt (K : Type*) [CommRing K] {r h : ℕ} (hr : r < h) :
    besselFactor K h (r : ℤ) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by rw [Int.cast_natCast, sub_self])
/-- Reflection identity `dualFactor K h j = besselFactor K h (-j)`. -/
@[scoped simp] theorem dualFactor_eq_besselFactor_neg (K : Type*) [CommRing K] (h : ℕ) (j : ℤ) :
    dualFactor K h j = besselFactor K h (-j) := by simp [dualFactor, besselFactor]
/-- Explicit $(-1)^h$ sign factorization of `dualFactor K h j`. -/
theorem dualFactor_eq_neg_one_pow_mul (K : Type*) [CommRing K] (h : ℕ) (j : ℤ) :
    dualFactor K h j = (-1 : K) ^ h * ∏ r ∈ Finset.range h, ((j : K) + (r : K)) := by
  induction h with
  | zero => simp [dualFactor]
  | succ m ih =>
    unfold dualFactor at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]
    ring
/-- Polynomial-free positive factorial identity $m! \cdot P_h(h + m) = (h + m)!$. -/
theorem factorial_mul_besselFactor_add (K : Type*) [CommRing K] (h m : ℕ) :
    (m.factorial : K) * besselFactor K h ((h + m : ℕ) : ℤ) = ((h + m).factorial : K) := by
  induction h generalizing m with
  | zero => simp
  | succ n ih =>
    rw [besselFactor_succ, ← mul_assoc]
    have hcast : (((n + 1 + m : ℕ) : ℤ) : K) - (n : K) = ((m + 1 : ℕ) : K) := by
      push_cast
      ring
    rw [hcast, show n + 1 + m = n + (m + 1) by omega]
    calc
      (m.factorial : K) * besselFactor K n ((n + (m + 1) : ℕ) : ℤ) * ((m + 1 : ℕ) : K)
          = (((m + 1) * m.factorial : ℕ) : K) *
              besselFactor K n ((n + (m + 1) : ℕ) : ℤ) := by
            push_cast
            ring
      _ = ((n + (m + 1)).factorial : K) := by
            rw [← Nat.factorial_succ]
            exact ih (m + 1)
/-- Guarded positive factorial interpolation formula $P_h(h + m) = \frac{(h + m)!}{m!}$. -/
theorem besselFactor_add_eq_div_factorial {K : Type*} [Field K] [CharZero K] (h m : ℕ) :
    besselFactor K h ((h + m : ℕ) : ℤ) = ((h + m).factorial : K) / (m.factorial : K) := by
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eq_div_iff hm0, mul_comm]
  exact factorial_mul_besselFactor_add K h m
/-- Negative-weight Gamma-star factorial identity $m! \cdot P_h(-(m + 1)) = (-1)^h (h + m)!$. -/
theorem factorial_mul_besselFactor_neg_succ (K : Type*) [CommRing K] (h m : ℕ) :
    (m.factorial : K) * besselFactor K h (-((m + 1 : ℕ) : ℤ)) =
      (-1 : K) ^ h * ((h + m).factorial : K) := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [besselFactor_succ, ← mul_assoc, ih, pow_succ, show n + 1 + m = (n + m) + 1 by omega,
      Nat.factorial_succ]
    push_cast
    ring
/-- Guarded negative-weight Gamma-star formula $P_h(-(m + 1)) = (-1)^h \frac{(h + m)!}{m!}$. -/
theorem besselFactor_neg_succ_eq_div {K : Type*} [Field K] [CharZero K] (h m : ℕ) :
    besselFactor K h (-((m + 1 : ℕ) : ℤ)) =
      (-1 : K) ^ h * (((h + m).factorial : K) / (m.factorial : K)) := by
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← mul_div_cancel_left₀ (besselFactor K h (-((m + 1 : ℕ) : ℤ))) hm0,
    factorial_mul_besselFactor_neg_succ, mul_div_assoc]
/-- Factor-splitting law $P_{h + j}(k + j) = R_j(k) \cdot P_h(k)$. -/
theorem besselFactor_add_shift_eq_rising_mul (K : Type*) [CommRing K] (h j : ℕ) (k : ℤ) :
    besselFactor K (h + j) (k + (j : ℤ)) = risingFactor K j k * besselFactor K h k := by
  induction j with
  | zero => simp [risingFactor]
  | succ m ih =>
    rw [show h + (m + 1) = (h + m) + 1 by omega,
      show k + ((m + 1 : ℕ) : ℤ) = (k + 1) + (m : ℤ) by omega]
    unfold besselFactor
    rw [Finset.prod_range_succ']
    have hinner : (∏ r ∈ Finset.range (h + m),
        ((((k + 1) + (m : ℤ) : ℤ) : K) - ((r + 1 : ℕ) : K))) =
      besselFactor K (h + m) (k + (m : ℤ)) := by
      unfold besselFactor
      refine Finset.prod_congr rfl fun r _ => ?_
      push_cast
      ring
    rw [hinner, ih]
    unfold risingFactor besselFactor
    rw [Finset.prod_range_succ]
    push_cast
    ring
/-- Recursive Perrin-Riou differential polynomial $P_h(\nabla)$ on `LaurentPolynomial K`. -/
noncomputable def besselOp {K : Type*} [CommRing K] :
    ℕ → LaurentPolynomial K → LaurentPolynomial K
  | 0, f => f
  | h + 1, f => nablaOp (besselOp h f) - (h : K) • besselOp h f
/-- Recursive dual differential polynomial $P_h(-\nabla)$ on `LaurentPolynomial K`. -/
noncomputable def dualBesselOp {K : Type*} [CommRing K] :
    ℕ → LaurentPolynomial K → LaurentPolynomial K
  | 0, f => f
  | h + 1, f => -nablaOp (dualBesselOp h f) - (h : K) • dualBesselOp h f
/-- Recursive rising differential polynomial $R_j(\nabla)$ on `LaurentPolynomial K`. -/
noncomputable def risingShiftOp {K : Type*} [CommRing K] :
    ℕ → LaurentPolynomial K → LaurentPolynomial K
  | 0, f => f
  | j + 1, f => nablaOp (risingShiftOp j f) + ((j : K) + 1) • risingShiftOp j f
/-- Eigenvalue formula `(besselOp h f).coeff n = besselFactor K h n * f.coeff n`. -/
@[scoped simp]
theorem coeff_besselOp {K : Type*} [CommRing K] (h : ℕ) (f : LaurentPolynomial K) (n : ℤ) :
    (besselOp h f).coeff n = besselFactor K h n * f.coeff n := by
  induction h with
  | zero => simp [besselOp]
  | succ m ih =>
    simp only [besselOp, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coeff_nablaOp, ih, besselFactor_succ]
    ring
/-- Eigenvalue formula `(dualBesselOp h f).coeff n = dualFactor K h n * f.coeff n`. -/
@[scoped simp]
theorem coeff_dualBesselOp {K : Type*} [CommRing K] (h : ℕ) (f : LaurentPolynomial K) (n : ℤ) :
    (dualBesselOp h f).coeff n = dualFactor K h n * f.coeff n := by
  induction h with
  | zero => simp [dualBesselOp, dualFactor]
  | succ m ih =>
    simp only [dualBesselOp, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
      AddMonoidAlgebra.coeff_smul, Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, coeff_nablaOp, ih]
    unfold dualFactor
    rw [Finset.prod_range_succ]
    ring
/-- Eigenvalue formula `(risingShiftOp j f).coeff n = risingFactor K j n * f.coeff n`. -/
@[scoped simp]
theorem coeff_risingShiftOp {K : Type*} [CommRing K] (j : ℕ) (f : LaurentPolynomial K) (n : ℤ) :
    (risingShiftOp j f).coeff n = risingFactor K j n * f.coeff n := by
  induction j with
  | zero => simp [risingShiftOp, risingFactor]
  | succ m ih =>
    simp only [risingShiftOp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      coeff_nablaOp, ih]
    unfold risingFactor
    rw [Finset.prod_range_succ]
    ring
/-- Intertwining `invert (besselOp h f) = dualBesselOp h (invert f)`. -/
theorem invert_besselOp {K : Type*} [CommRing K] (h : ℕ) (f : LaurentPolynomial K) :
    invert (besselOp h f) = dualBesselOp h (invert f) := by
  ext n
  simp
/-- Coordinatewise `besselOp h` on `Fin d → LaurentPolynomial K`. -/
noncomputable def besselVec {K : Type*} [CommRing K] {d : ℕ} (h : ℕ)
    (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K := fun i => besselOp h (x i)
/-- Coordinatewise `dualBesselOp h` on `Fin d → LaurentPolynomial K`. -/
noncomputable def dualBesselVec {K : Type*} [CommRing K] {d : ℕ} (h : ℕ)
    (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K :=
  fun i => dualBesselOp h (x i)
/-- Coordinatewise `risingShiftOp j` on `Fin d → LaurentPolynomial K`. -/
noncomputable def risingVec {K : Type*} [CommRing K] {d : ℕ} (j : ℕ)
    (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K :=
  fun i => risingShiftOp j (x i)

/-! ### 4. Big Exponential, Big Logarithm, and Colmez's Temperate Reciprocity Law -/
/-- Cyclotomic weight-$j$ specialization `specWeight x j : Fin d → K`. -/
def specWeight {K : Type*} [Semiring K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) (j : ℤ) : Fin d → K := fun i => (x i).coeff j
/-- Cyclotomic character specialization `specChar x ζ j : Fin d → K` at $\zeta \in K^\times$. -/
noncomputable def specChar {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) (ζ : Kˣ) (j : ℤ) : Fin d → K :=
  fun i => (twistOp (-j) (x i)).smeval ζ
/-- Weight specialization of `twistVec k x`. -/
@[scoped simp] theorem specWeight_twistVec {K : Type*} [CommRing K] {d : ℕ} (k : ℤ)
    (x : Fin d → LaurentPolynomial K) (j : ℤ) :
    specWeight (twistVec k x) j = specWeight x (j - k) :=
  funext fun i => by simp [specWeight, twistVec]
/-- Weight specialization of `iotaVec x`. -/
@[scoped simp] theorem specWeight_iotaVec {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) (j : ℤ) :
    specWeight (iotaVec x) j = specWeight x (-j) :=
  funext fun i => by simp [specWeight, iotaVec]
/-- Weight specialization of `nablaVec x`. -/
@[scoped simp] theorem specWeight_nablaVec {K : Type*} [CommRing K] {d : ℕ}
    (x : Fin d → LaurentPolynomial K) (j : ℤ) :
    specWeight (nablaVec x) j = (j : K) • specWeight x j :=
  funext fun i => by simp [specWeight, nablaVec]
/-- Weight specialization of `besselVec h x`. -/
@[scoped simp] theorem specWeight_besselVec {K : Type*} [CommRing K] {d : ℕ} (h : ℕ)
    (x : Fin d → LaurentPolynomial K) (j : ℤ) :
    specWeight (besselVec h x) j = besselFactor K h j • specWeight x j :=
  funext fun i => by simp [specWeight, besselVec]
/-- Weight specialization of `dualBesselVec h x`. -/
@[scoped simp] theorem specWeight_dualBesselVec {K : Type*} [CommRing K] {d : ℕ} (h : ℕ)
    (x : Fin d → LaurentPolynomial K) (j : ℤ) :
    specWeight (dualBesselVec h x) j = dualFactor K h j • specWeight x j :=
  funext fun i => by simp [specWeight, dualBesselVec]
/-- Weight specialization of `risingVec j x`. -/
@[scoped simp] theorem specWeight_risingVec {K : Type*} [CommRing K] {d : ℕ} (j : ℕ)
    (x : Fin d → LaurentPolynomial K) (k : ℤ) :
    specWeight (risingVec j x) k = risingFactor K j k • specWeight x k :=
  funext fun i => by simp [specWeight, risingVec]
/-- Character specialization equivariance $\mathrm{sp}_{\zeta, j}(\mathrm{Tw}^k x) =
\zeta^k \cdot \mathrm{sp}_{\zeta, j}(x)$. -/
theorem specChar_twistVec {K : Type*} [CommRing K] {d : ℕ} (k : ℤ)
    (x : Fin d → LaurentPolynomial K) (ζ : Kˣ) (j : ℤ) :
    specChar (twistVec k x) ζ j = ((ζ ^ k).val) • specChar x ζ j := by
  funext i
  unfold specChar twistVec
  rw [twistOp_add, Pi.smul_apply, smul_eq_mul,
    show twistOp (-j + k) (x i) = T k * twistOp (-j) (x i) by
      rw [← twistOp, twistOp_add, add_comm k (-j)]]
  induction twistOp (-j) (x i) using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, smeval_add, smeval_add, hp, hq, mul_add]
  | C_mul_T m a =>
    have h2 : T k * (C a * T m) = C a * T (k + m) := by
      simpa using C_mul_T_mul_C_mul_T (1 : K) a k m
    rw [h2, smeval_C_mul_T_n, smeval_C_mul_T_n, smul_eq_mul, smul_eq_mul, zpow_add, Units.val_mul]
    ring
/-- Periodicity of `specChar` along $p^n$-twists when $\zeta^{p^n} = 1$. -/
theorem specChar_twistVec_pow_prime {K : Type*} [CommRing K] {d : ℕ} (p n : ℕ)
    (x : Fin d → LaurentPolynomial K) {ζ : Kˣ} (hζ : ζ ^ (p ^ n) = 1) (j : ℤ) :
    specChar (twistVec ((p ^ n : ℕ) : ℤ) x) ζ j = specChar x ζ j := by
  rw [specChar_twistVec, zpow_natCast, hζ, Units.val_one, one_smul]
/-- Mode-wise crystalline Euler slope-shifting map $\mathcal{E}_M$. -/
noncomputable def eulerMap {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K :=
  fun i => ∑ j ∈ Finset.univ.biUnion (fun r : Fin d => (x r).coeff.support),
    C ((eulerShift M j *ᵥ specWeight x j) i) * T j
/-- Exact mode formula `specWeight (eulerMap M x) m = eulerShift M m *ᵥ specWeight x m`. -/
@[scoped simp] theorem specWeight_eulerMap {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (x : Fin d → LaurentPolynomial K) (m : ℤ) :
    specWeight (eulerMap M x) m = eulerShift M m *ᵥ specWeight x m := by
  funext i
  change (eulerMap M x i).coeff m = (eulerShift M m *ᵥ specWeight x m) i
  unfold eulerMap
  rw [coeff_finset_sum_C_mul_T]
  by_cases hm : m ∈ Finset.univ.biUnion fun r : Fin d => (x r).coeff.support
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    have hx0 : specWeight x m = 0 := funext fun r =>
      Finsupp.notMem_support_iff.mp fun h => hm (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
    rw [hx0, mulVec_zero, Pi.zero_apply]
/-- **Perrin-Riou's Big Exponential Map $\Omega_{M, h}$** at amplitude $h \in \mathbb{N}$. -/
noncomputable def bigExp {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (h : ℕ) (x : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K :=
  besselVec h (eulerMap M x)
/-- Mode specialization formula for Perrin-Riou's big exponential `bigExp M h x`. -/
@[scoped simp] theorem specWeight_bigExp {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (h : ℕ) (x : Fin d → LaurentPolynomial K) (m : ℤ) :
    specWeight (bigExp M h x) m = besselFactor K h m • (eulerShift M m *ᵥ specWeight x m) := by
  rw [bigExp, specWeight_besselVec, specWeight_eulerMap]
/-- Critical-strip vanishing of `bigExp M h x` at weights $0 \le r < h$. -/
theorem specWeight_bigExp_eq_zero_of_lt {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) {r h : ℕ} (hr : r < h) (x : Fin d → LaurentPolynomial K) :
    specWeight (bigExp M h x) (r : ℤ) = 0 := by
  rw [specWeight_bigExp, besselFactor_eq_zero_of_lt K hr, zero_smul]
/-- Perrin-Riou's $\nabla$-amplitude step law
$\Omega_{M, h + 1}(x) = \nabla(\Omega_{M, h}(x)) - h \cdot \Omega_{M, h}(x)$. -/
theorem bigExp_succ {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (h : ℕ) (x : Fin d → LaurentPolynomial K) :
    bigExp M (h + 1) x = nablaVec (bigExp M h x) - (h : K) • bigExp M h x := funext fun _ => rfl
/-- Commutation $\Omega_{M, h}(x) = \mathcal{E}_M(P_h(\nabla) x)$ of `eulerMap` and `besselVec`. -/
theorem bigExp_eq_eulerMap_besselVec {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (h : ℕ) (x : Fin d → LaurentPolynomial K) :
    bigExp M h x = eulerMap M (besselVec h x) := by
  funext i
  ext m
  change specWeight (bigExp M h x) m i = specWeight (eulerMap M (besselVec h x)) m i
  rw [specWeight_bigExp, specWeight_eulerMap, specWeight_besselVec, mulVec_smul]
/-- Pure-regulator Tate-twist compatibility
$\mathcal{E}_{M(j)}(\mathrm{Tw}^{-j} x) = \mathrm{Tw}^{-j}(\mathcal{E}_M x)$. -/
theorem eulerMap_tateTwist {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (hp : (M.primeNat : K) ≠ 0) (j : ℤ)
    (x : Fin d → LaurentPolynomial K) :
    eulerMap (tateTwist M j) (twistVec (-j) x) = twistVec (-j) (eulerMap M x) := by
  funext i
  ext m
  change specWeight (eulerMap (tateTwist M j) (twistVec (-j) x)) m i =
    specWeight (twistVec (-j) (eulerMap M x)) m i
  rw [specWeight_eulerMap, specWeight_twistVec, specWeight_twistVec, specWeight_eulerMap,
    eulerShift_tateTwist M hp j m, sub_neg_eq_add, add_comm m j]
/-- **Perrin-Riou's Twist-Shift Compatibility Law**: for every $h, j \in \mathbb{N}$,
$\mathrm{Tw}^{-j}(\Omega_{M, h + j}(x)) = R_j(\nabla)(\Omega_{M(j), h}(\mathrm{Tw}^{-j} x))$. -/
theorem twistVec_bigExp_add_eq {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (hp : (M.primeNat : K) ≠ 0) (h j : ℕ)
    (x : Fin d → LaurentPolynomial K) :
    twistVec (-(j : ℤ)) (bigExp M (h + j) x) =
      risingVec j (bigExp (tateTwist M (j : ℤ)) h (twistVec (-(j : ℤ)) x)) := by
  funext i
  ext k
  change specWeight (twistVec (-(j : ℤ)) (bigExp M (h + j) x)) k i =
    specWeight (risingVec j (bigExp (tateTwist M (j : ℤ)) h (twistVec (-(j : ℤ)) x))) k i
  rw [specWeight_twistVec, specWeight_bigExp, specWeight_risingVec, specWeight_bigExp,
    specWeight_twistVec, sub_neg_eq_add, eulerShift_tateTwist M hp (j : ℤ) k,
    add_comm (j : ℤ) k, besselFactor_add_shift_eq_rising_mul, smul_smul]
/-- **Perrin-Riou's Dual Big Logarithm $\mathcal{L}_{M^*(1)}$** across modes $k \in \mathbb{Z}$. -/
noncomputable def bigLog {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (z : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K :=
  fun i => ∑ k ∈ Finset.univ.biUnion (fun r : Fin d => (z r).coeff.support),
    C (((eulerShift (dualSwap M) k)⁻¹ *ᵥ specWeight z k) i) * T k
/-- Amplitude-$h$ dual big logarithm `dualBigLog M h z = dualBesselVec h (bigLog M z)`. -/
noncomputable def dualBigLog {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (h : ℕ) (z : Fin d → LaurentPolynomial K) : Fin d → LaurentPolynomial K :=
  dualBesselVec h (bigLog M z)
/-- Mode specialization formula for `bigLog M z`. -/
@[scoped simp] theorem specWeight_bigLog {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (z : Fin d → LaurentPolynomial K) (k : ℤ) :
    specWeight (bigLog M z) k = (eulerShift (dualSwap M) k)⁻¹ *ᵥ specWeight z k := by
  funext i
  change (bigLog M z i).coeff k = ((eulerShift (dualSwap M) k)⁻¹ *ᵥ specWeight z k) i
  unfold bigLog
  rw [coeff_finset_sum_C_mul_T]
  by_cases hk : k ∈ Finset.univ.biUnion fun r : Fin d => (z r).coeff.support
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    have hz0 : specWeight z k = 0 := funext fun r =>
      Finsupp.notMem_support_iff.mp fun h => hk (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
    rw [hz0, mulVec_zero, Pi.zero_apply]
/-- Mode specialization formula for `dualBigLog M h z`. -/
@[scoped simp] theorem specWeight_dualBigLog {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (h : ℕ) (z : Fin d → LaurentPolynomial K) (k : ℤ) :
    specWeight (dualBigLog M h z) k =
      dualFactor K h k • ((eulerShift (dualSwap M) k)⁻¹ *ᵥ specWeight z k) := by
  rw [dualBigLog, specWeight_dualBesselVec, specWeight_bigLog]
/-- **Perrin-Riou Regulator Inversion**: $\mathcal{L}_M(\Omega_{M, h}(x)) = P_h(\nabla) x$. -/
theorem bigLog_dualSwap_bigExp {K : Type*} [Field K] {d : ℕ}
    {M : CrysDualMod K d} (h : ℕ) {x : Fin d → LaurentPolynomial K}
    (hReg : ∀ m : ℤ, specWeight x m ≠ 0 → IsTwistRegular M m) :
    bigLog (dualSwap M) (bigExp M h x) = besselVec h x := by
  funext i
  ext m
  change specWeight (bigLog (dualSwap M) (bigExp M h x)) m i = specWeight (besselVec h x) m i
  rw [specWeight_bigLog, dualSwap_involutive, specWeight_bigExp, specWeight_besselVec]
  by_cases hxm : specWeight x m = 0
  · simp [hxm]
  · have heu : IsUnit (eulerShift M m).det := isUnit_eulerOp_det (hReg m hxm)
    rw [mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul (eulerShift M m) heu, one_mulVec]
/-- Colmez's $\mathcal{H}(\Gamma)$-valued local Tate Iwasawa pairing $[x, z]_{\mathrm{Iw}}$. -/
noncomputable def iwasawaPair {K : Type*} [CommRing K] {d : ℕ}
    (M : CrysDualMod K d) (x z : Fin d → LaurentPolynomial K) : LaurentPolynomial K :=
  ∑ m ∈ Finset.univ.biUnion (fun r : Fin d => (x r).coeff.support),
    C (crysPair M (specWeight x m) (specWeight z (-m))) * T m
/-- Scalar augmentation / Haar trace pairing
$\langle x, z \rangle_{\mathrm{Iw}} = \mathrm{ev}_1([x, z]_{\mathrm{Iw}}) \in K$. -/
noncomputable def tateTrace {K : Type*} [CommRing K] {d : ℕ}
    (M : CrysDualMod K d) (x z : Fin d → LaurentPolynomial K) : K :=
  (iwasawaPair M x z).smeval 1
/-- Mode coefficient formula for `iwasawaPair M x z` at weight $m \in \mathbb{Z}$. -/
@[scoped simp] theorem coeff_iwasawaPair {K : Type*} [CommRing K] {d : ℕ}
    (M : CrysDualMod K d) (x z : Fin d → LaurentPolynomial K) (m : ℤ) :
    (iwasawaPair M x z).coeff m = crysPair M (specWeight x m) (specWeight z (-m)) := by
  unfold iwasawaPair
  rw [coeff_finset_sum_C_mul_T]
  by_cases hm : m ∈ Finset.univ.biUnion fun r : Fin d => (x r).coeff.support
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    have hx0 : specWeight x m = 0 := funext fun r =>
      Finsupp.notMem_support_iff.mp fun h => hm (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
    rw [hx0, crysPair_zero_left]
/-- Skew-symmetry $[x, z]_{\mathrm{Iw}, M}^\iota = [z, x]_{\mathrm{Iw}, M^*(1)}$. -/
theorem invert_iwasawaPair_eq_dualSwap {K : Type*} [CommRing K] {d : ℕ}
    (M : CrysDualMod K d) (x z : Fin d → LaurentPolynomial K) :
    invert (iwasawaPair M x z) = iwasawaPair (dualSwap M) z x := by
  ext m
  rw [invert_apply, coeff_iwasawaPair, coeff_iwasawaPair, neg_neg, crysPair_dualSwap]
/-- Left $\nabla$-linearity and right $\iota$-skew-adjointness on `iwasawaPair`. -/
theorem iwasawaPair_nablaVec_left_and_right {K : Type*} [CommRing K] {d : ℕ}
    (M : CrysDualMod K d) (x z : Fin d → LaurentPolynomial K) :
    iwasawaPair M (nablaVec x) z = nablaOp (iwasawaPair M x z) ∧
      iwasawaPair M x (nablaVec z) = -nablaOp (iwasawaPair M x z) := by
  constructor
  · ext m
    rw [coeff_iwasawaPair, coeff_nablaOp, coeff_iwasawaPair, specWeight_nablaVec,
      crysPair_smul_left]
  · ext m
    rw [coeff_iwasawaPair, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply,
      coeff_nablaOp, coeff_iwasawaPair, specWeight_nablaVec, crysPair_smul_right, Int.cast_neg,
      neg_mul]
/-- Twist-invariance $[\mathrm{Tw}^k x, \mathrm{Tw}^{-k} z]_{\mathrm{Iw}} =
\mathrm{Tw}^k([x, z]_{\mathrm{Iw}})$. -/
theorem iwasawaPair_twistVec {K : Type*} [CommRing K] {d : ℕ}
    (M : CrysDualMod K d) (k : ℤ) (x z : Fin d → LaurentPolynomial K) :
    iwasawaPair M (twistVec k x) (twistVec (-k) z) = twistOp k (iwasawaPair M x z) := by
  ext m
  rw [coeff_iwasawaPair, coeff_twistOp, coeff_iwasawaPair, specWeight_twistVec,
    specWeight_twistVec, show -m - -k = -(m - k) by omega]
/-- Nondegeneracy of `iwasawaPair` whenever `IsUnit M.gram.det`. -/
theorem eq_zero_of_forall_iwasawaPair_eq_zero {K : Type*} [CommRing K] {d : ℕ}
    {M : CrysDualMod K d} (hG : IsUnit M.gram.det) {x : Fin d → LaurentPolynomial K}
    (hx : ∀ z : Fin d → LaurentPolynomial K, iwasawaPair M x z = 0) : x = 0 := by
  funext i
  ext m
  have hxm : specWeight x m = 0 := eq_zero_of_forall_crysPair_left hG fun y => by
    let z : Fin d → LaurentPolynomial K := fun r => C (y r) * T (-m)
    have hz := congrArg (fun p => p.coeff m) (hx z)
    rw [coeff_iwasawaPair, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hz
    have hspec : specWeight z (-m) = y := funext fun r => by
      dsimp only [z, specWeight]
      rw [← single_eq_C_mul_T]
      exact Finsupp.single_eq_same
    rwa [hspec] at hz
  exact congrFun hxm i
/-- **Colmez's Exact Temperate Reciprocity Law (Colmez 1998, Theorem II.1.3)**:
under `IsCrysDual M` and `IsTwistRegular M m` on active modes of $x$,
$[\Omega_{M, h}(x), z]_{\mathrm{Iw}} = [x, \mathcal{L}_{M^*(1), h}(z)]_{\mathrm{Iw}}$. -/
theorem colmez_reciprocity_iwasawaPair {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (h : ℕ)
    {x : Fin d → LaurentPolynomial K} (z : Fin d → LaurentPolynomial K)
    (hReg : ∀ m : ℤ, specWeight x m ≠ 0 → IsTwistRegular M m) :
    iwasawaPair M (bigExp M h x) z = iwasawaPair M x (dualBigLog M h z) := by
  ext m
  rw [coeff_iwasawaPair, coeff_iwasawaPair, specWeight_bigExp, specWeight_dualBigLog]
  by_cases hxm : specWeight x m = 0
  · rw [hxm, mulVec_zero, smul_zero, crysPair_zero_left, crysPair_zero_left]
  · rw [crysPair_smul_left, crysPair_smul_right, dualFactor_eq_besselFactor_neg, neg_neg,
      crysPair_eulerShift_adjoint hM (hReg m hxm)]
/-- Differential Bessel formulation of Colmez's reciprocity law:
$[\Omega_{M, h}(x), z]_{\mathrm{Iw}} = P_h(\nabla)([x, \mathcal{L}_{M^*(1)}(z)]_{\mathrm{Iw}})$. -/
theorem colmez_reciprocity_besselOp_bigLog {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (h : ℕ)
    {x : Fin d → LaurentPolynomial K} (z : Fin d → LaurentPolynomial K)
    (hReg : ∀ m : ℤ, specWeight x m ≠ 0 → IsTwistRegular M m) :
    iwasawaPair M (bigExp M h x) z = besselOp h (iwasawaPair M x (bigLog M z)) := by
  rw [colmez_reciprocity_iwasawaPair hM h z hReg]
  ext m
  rw [coeff_iwasawaPair, coeff_besselOp, coeff_iwasawaPair, specWeight_dualBigLog,
    specWeight_bigLog, crysPair_smul_right, dualFactor_eq_besselFactor_neg, neg_neg]
/-- Scalar trace corollary of Colmez's exact reciprocity law:
$\langle \Omega_{M, h}(x), z \rangle_{\mathrm{Iw}} =
\langle x, \mathcal{L}_{M^*(1), h}(z) \rangle_{\mathrm{Iw}}$ in $K$. -/
theorem colmez_reciprocity_tateTrace {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) (h : ℕ)
    {x : Fin d → LaurentPolynomial K} (z : Fin d → LaurentPolynomial K)
    (hReg : ∀ m : ℤ, specWeight x m ≠ 0 → IsTwistRegular M m) :
    tateTrace M (bigExp M h x) z = tateTrace M x (dualBigLog M h z) := by
  unfold tateTrace
  rw [colmez_reciprocity_iwasawaPair hM h z hReg]

/-! ### 5. Bloch-Kato Exponential and Dual Exponential Specialization -/
/-- Bloch-Kato crystalline exponential $\exp_{\mathrm{BK}}$ at negative twist $-(m + 1)$. -/
noncomputable def blochKatoExp {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (m : ℕ) (v : Fin d → K) : Fin d → K :=
  (m.factorial : K)⁻¹ • (eulerShift M (-((m + 1 : ℕ) : ℤ)) *ᵥ v)
/-- Bloch-Kato dual exponential $\exp^*_{\mathrm{BK}}$ at nonnegative weight $k \in \mathbb{N}$. -/
noncomputable def dualBlochKato {K : Type*} [Field K] {d : ℕ}
    (M : CrysDualMod K d) (k : ℕ) (w : Fin d → K) : Fin d → K :=
  (k.factorial : K)⁻¹ • ((eulerShift M (k : ℤ))⁻¹ *ᵥ w)

/-- **Bloch-Kato Exponential Interpolation Theorem** at negative twists $j = -(m + 1)$. -/
theorem specWeight_bigExp_eq_blochKatoExp {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (M : CrysDualMod K d) (h m : ℕ) (x : Fin d → LaurentPolynomial K) :
    specWeight (bigExp M h x) (-((m + 1 : ℕ) : ℤ)) =
      ((-1 : K) ^ h * ((h + m).factorial : K)) •
        blochKatoExp M m (specWeight x (-((m + 1 : ℕ) : ℤ))) := by
  rw [specWeight_bigExp, besselFactor_neg_succ_eq_div]
  unfold blochKatoExp
  rw [smul_smul, div_eq_mul_inv, mul_assoc]

/-- **Bloch-Kato Dual Exponential Interpolation Theorem** at positive twists $j = h + m$. -/
theorem dualBlochKato_specWeight_bigExp {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (h m : ℕ) (hReg : IsTwistRegular M ((h + m : ℕ) : ℤ))
    (x : Fin d → LaurentPolynomial K) :
    dualBlochKato M (h + m) (specWeight (bigExp M h x) ((h + m : ℕ) : ℤ)) =
      (m.factorial : K)⁻¹ • specWeight x ((h + m : ℕ) : ℤ) := by
  have hhm0 : ((h + m).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (h + m))
  have heu : IsUnit (eulerShift M ((h + m : ℕ) : ℤ)).det := isUnit_eulerOp_det hReg
  unfold dualBlochKato
  rw [specWeight_bigExp, besselFactor_add_eq_div_factorial, mulVec_smul, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ heu, one_mulVec, smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ hhm0]

/-- Local Tate duality between `blochKatoExp` on $M$ and `dualBlochKato` on $M^*(1)$. -/
theorem crysPair_blochKatoExp_dualBlochKato {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {M : CrysDualMod K d} (hM : IsCrysDual M) {m : ℕ}
    (hReg : IsTwistRegular M (-((m + 1 : ℕ) : ℤ))) (v w : Fin d → K) :
    crysPair M (blochKatoExp M m v) w =
      ((m + 1 : ℕ) : K) * crysPair M v (dualBlochKato (dualSwap M) (m + 1) w) := by
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  unfold blochKatoExp dualBlochKato
  rw [crysPair_smul_left, crysPair_smul_right, crysPair_eulerShift_adjoint hM hReg v w, neg_neg,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hm1, one_mul]

end PaperLib.NumberTheory.EulerSystems.ColmezRecipExact
