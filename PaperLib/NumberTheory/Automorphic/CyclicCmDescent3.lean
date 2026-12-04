module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Cyclic Prime-Degree Base Change and Soluble CM Descent in Rank Three

Algebraic, matrix-theoretic, and group-theoretic foundations for cyclic prime-degree base change
and soluble CM descent of regular algebraic conjugate-self-dual cuspidal representations of
$\mathrm{GL}_3$, following J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120, Princeton University
Press, Chapter 3, Theorem 4.2, together with L. Clozel, M. Harris, and R. Taylor (2008),
*Automorphy for some $\ell$-adic lifts of automorphic mod $\ell$ Galois representations*,
Publications Mathématiques de l'IHÉS 108, 1–181, Proposition 4.3.1, and J. Thorne (2012),
*On the automorphy of $l$-adic Galois representations with small residual image*, Journal of the
Institute of Mathematics of Jussieu 11, Section 7.

## Main declarations

- Weights: `IsRegWeight`, `dualWeight`, `weightGap1`, `weightGap2`, `weightSum`, `IsDualWeight`,
  `IsShiftDual`, `dualWeight_invol`, `weightGap1_dual`, `weightGap2_dual`, `weightSum_dual`,
  `reg_weight_gaps`, `reg_weight_inj`, `reg_dual_iff`, `dual_weight_char`, `dual_weight_zero`,
  `shift_dual_even`.
- Satake duality: `satakeDual`, `IsSatakeDual`, `det_satakeDual`, `satakeDual_invol`,
  `satakeDual_diag`, `charpoly_cubic_eval`, `charpoly_coeff1_inv`, `satake_norm_det`,
  `satake_dual_traces`, `satake_dual_conj`, `satake_perm_diag`.
- Base change and twists: `frobPow`, `twistMat`, `IsTwistFree`, `twistOrbit`, `permCycle3`,
  `monomialMat`, `frobPow_one`, `twistMat_one`, `frobPow_dual_comm`, `frobPow_diag_dual`,
  `trace_frobPow_two`, `trace_frobPow_three`, `twistMat_det_trace`, `twist_frobPow_inv`,
  `prime_ne_three_pin`, `prime_orbit_dichotomy`, `monomial_det_trace`, `monomial_self_twist`.
- Soluble CM descent: `IsPrimeStep`, `IsDisjointHom`, `prime_step_cyclic`, `disjoint_sup_iff`,
  `disjoint_mono`, `disjoint_of_coprime`, `disjoint_kills_twist`, `disjoint_along_tower`,
  `tower_kills_twist`, `tower_no_self_twist`, `soluble_cm_unique`, `soluble_disjoint_unique`.
- Ground realizations and sharpness: `wtStd`, `wtParallel`, `wtAsym`, `wtShift`, `wtDeg`,
  `satakeDiag`, `satakeComp`, `satakeMod5`, `satakeMod7`, `ground_wtStd_reg`,
  `ground_wtParallel_reg`, `ground_wtAsym_reg`, `ground_wtShift_dual`, `ground_wtStd_shift`,
  `ground_gaps_wtStd`, `ground_gaps_wtAsym`, `ground_dual_wtShift`, `ground_gaps_wtDeg`,
  `ground_sum_wtDeg`, `ground_diag_dual`, `ground_comp_dual`, `ground_mod_dual`,
  `ground_dual_diag_val`, `ground_dual_comp_val`, `ground_frob_rat`, `ground_frob_mod5`,
  `ground_frob_mod7`, `ground_free_mod5`, `ground_free_mod7`, `ground_orbit_mod5`,
  `ground_orbit_mod7`, `ground_cycle3_ord`, `ground_cycle3_eval`, `ground_monom_rat`,
  `ground_monom_mod7`, `ground_disj_step5`, `ground_disj_step3`, `sharp_cubic_monomial`,
  `sharp_non_disjoint`, `sharp_nondisj_twist`, `sharp_deg_weight`, `sharp_even_odd_det`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace NumberTheory.Automorphic.CyclicCmDescent3

/-! ### Section 1: Regular Algebraic Conjugate-Self-Dual Weight Triples -/

/-- Strict regular cohomological weight condition $a_0 > a_1 > a_2$ on `Fin 3 → ℤ`. -/
def IsRegWeight (a : Fin 3 → ℤ) : Prop := a 1 < a 0 ∧ a 2 < a 1

/-- Contragredient Weyl-longest reflection $(a_0, a_1, a_2) \mapsto (-a_2, -a_1, -a_0)$. -/
def dualWeight (a : Fin 3 → ℤ) : Fin 3 → ℤ := fun i ↦ -a (Fin.rev i)

/-- First simple-root regularity gap $a_0 - a_1$ of a rank-$3$ weight triple. -/
def weightGap1 (a : Fin 3 → ℤ) : ℤ := a 0 - a 1

/-- Second simple-root regularity gap $a_1 - a_2$ of a rank-$3$ weight triple. -/
def weightGap2 (a : Fin 3 → ℤ) : ℤ := a 1 - a 2

/-- Central weight sum $a_0 + a_1 + a_2$ governing algebraic central character parity. -/
def weightSum (a : Fin 3 → ℤ) : ℤ := a 0 + a 1 + a 2

/-- Pure conjugate-self-duality $a^\vee = a$ for a rank-$3$ cohomological weight triple. -/
def IsDualWeight (a : Fin 3 → ℤ) : Prop := dualWeight a = a

/-- Central-character-shifted conjugate-self-duality $a^\vee_i = a_i + c$ for $c \in \mathbb{Z}$. -/
def IsShiftDual (c : ℤ) (a : Fin 3 → ℤ) : Prop := ∀ i : Fin 3, dualWeight a i = a i + c

private theorem dualWeight_zero (a : Fin 3 → ℤ) : dualWeight a 0 = -a 2 := rfl

private theorem dualWeight_one (a : Fin 3 → ℤ) : dualWeight a 1 = -a 1 := rfl

private theorem dualWeight_two (a : Fin 3 → ℤ) : dualWeight a 2 = -a 0 := rfl

/-- Contragredient weight reflection `dualWeight` is an involution on `Fin 3 → ℤ`. -/
@[scoped simp]
theorem dualWeight_invol (a : Fin 3 → ℤ) : dualWeight (dualWeight a) = a := by
  funext i
  dsimp [dualWeight]
  rw [Fin.rev_rev, neg_neg]

/-- Contragredient reflection swaps the first root gap into the second root gap. -/
@[scoped simp]
theorem weightGap1_dual (a : Fin 3 → ℤ) : weightGap1 (dualWeight a) = weightGap2 a := by
  dsimp [weightGap1, weightGap2]
  rw [dualWeight_zero, dualWeight_one]
  ring

/-- Contragredient reflection swaps the second root gap into the first root gap. -/
@[scoped simp]
theorem weightGap2_dual (a : Fin 3 → ℤ) : weightGap2 (dualWeight a) = weightGap1 a := by
  dsimp [weightGap1, weightGap2]
  rw [dualWeight_one, dualWeight_two]
  ring

/-- Contragredient reflection negates the central weight sum $a_0 + a_1 + a_2$. -/
@[scoped simp]
theorem weightSum_dual (a : Fin 3 → ℤ) : weightSum (dualWeight a) = -weightSum a := by
  dsimp [weightSum]
  rw [dualWeight_zero, dualWeight_one, dualWeight_two]
  ring

/-- Strict regularity holds if and only if both simple-root gaps are strictly positive. -/
theorem reg_weight_gaps (a : Fin 3 → ℤ) :
    IsRegWeight a ↔ 0 < weightGap1 a ∧ 0 < weightGap2 a := by
  dsimp [IsRegWeight, weightGap1, weightGap2]
  omega

/-- Every regular rank-$3$ weight triple has outer spread at least $2$ and is injective. -/
theorem reg_weight_inj {a : Fin 3 → ℤ} (ha : IsRegWeight a) :
    a 2 + 2 ≤ a 0 ∧ Function.Injective a := by
  rcases ha with ⟨h01, h12⟩
  have hanti : StrictAnti a := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl 0)
      · exact h01
      · change a 2 < a 0
        omega
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl 1)
      · exact h12
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl 2)
  exact ⟨by omega, hanti.injective⟩

/-- Contragredient reflection preserves strict weight regularity on `Fin 3 → ℤ`. -/
theorem reg_dual_iff (a : Fin 3 → ℤ) : IsRegWeight (dualWeight a) ↔ IsRegWeight a := by
  rw [reg_weight_gaps, reg_weight_gaps, weightGap1_dual, weightGap2_dual, and_comm]

/-- A rank-$3$ weight triple is conjugate-self-dual iff $a_0 + a_2 = 0$ and $a_1 = 0$. -/
theorem dual_weight_char (a : Fin 3 → ℤ) : IsDualWeight a ↔ a 0 + a 2 = 0 ∧ a 1 = 0 := by
  constructor
  · intro h
    have h0 : dualWeight a 0 = a 0 := congr_fun h 0
    have h1 : dualWeight a 1 = a 1 := congr_fun h 1
    rw [dualWeight_zero] at h0
    rw [dualWeight_one] at h1
    omega
  · rintro ⟨h02, h1⟩
    funext i
    fin_cases i
    · change -a 2 = a 0
      omega
    · change -a 1 = a 1
      omega
    · change -a 0 = a 2
      omega

/-- Conjugate-self-dual weights have zero central sum and equal simple-root gaps. -/
theorem dual_weight_zero {a : Fin 3 → ℤ} (ha : IsDualWeight a) :
    weightSum a = 0 ∧ weightGap1 a = weightGap2 a := by
  rw [dual_weight_char] at ha
  rcases ha with ⟨h02, h1⟩
  dsimp [weightSum, weightGap1, weightGap2]
  omega

/-- Odd-rank parity constraint: any integer shift $c$ with $a^\vee_i = a_i + c$ is even. -/
theorem shift_dual_even {c : ℤ} {a : Fin 3 → ℤ} (hc : IsShiftDual c a) :
    c = -2 * a 1 ∧ Even c := by
  have h1 : dualWeight a 1 = a 1 + c := hc 1
  rw [dualWeight_one] at h1
  exact ⟨by omega, ⟨-a 1, by omega⟩⟩

/-! ### Section 2: Unramified $\mathrm{GL}_3$ Satake Matrices and Conjugate-Self-Duality -/

/-- Contragredient $\tau$-conjugate Satake operator $M \mapsto (M^{-1})^\top$ mapped by $\tau$. -/
noncomputable def satakeDual {K : Type*} [CommRing K] (τ : K →+* K)
    (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  (M⁻¹)ᵀ.map τ

/-- Unramified Satake $\tau$-conjugate-self-duality via nonsingularity and matching `charpoly`. -/
def IsSatakeDual {K : Type*} [CommRing K] (τ : K →+* K)
    (M : Matrix (Fin 3) (Fin 3) K) : Prop :=
  IsUnit M.det ∧ M.charpoly = (satakeDual τ M).charpoly

private theorem det_map_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) : (A.map φ).det = φ A.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [map_add, map_sub, map_mul]

private theorem charpoly_fin3_explicit {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = Polynomial.X ^ 3 - Polynomial.C M.trace * Polynomial.X ^ 2 +
      Polynomial.C M.adjugate.trace * Polynomial.X - Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three]
  rw [Matrix.trace, Fin.sum_univ_three, Matrix.adjugate_fin_three, Matrix.det_fin_three]
  simp [Matrix.diag_apply]
  ring

private theorem charpoly_coeff_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) : M.charpoly.coeff 0 = -M.det := by
  rw [charpoly_fin3_explicit]
  simp

private theorem charpoly_coeff_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) : M.charpoly.coeff 1 = M.adjugate.trace := by
  rw [charpoly_fin3_explicit]
  simp

private theorem charpoly_coeff_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) : M.charpoly.coeff 2 = -M.trace := by
  rw [charpoly_fin3_explicit]
  simp

/-- Determinant and invertibility of `satakeDual τ M` for nonsingular $M \in \mathrm{GL}_3(K)$. -/
theorem det_satakeDual {K : Type*} [Field K] (τ : K →+* K)
    {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det) :
    (satakeDual τ M).det = (τ M.det)⁻¹ ∧ IsUnit (satakeDual τ M).det := by
  have hτ0 : τ M.det ≠ 0 := (map_ne_zero τ).mpr hM.ne_zero
  have hd : (satakeDual τ M).det = (τ M.det)⁻¹ := by
    dsimp [satakeDual]
    rw [det_map_hom, Matrix.det_transpose, Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv', map_inv₀]
  exact ⟨hd, hd ▸ IsUnit.mk0 _ (inv_ne_zero hτ0)⟩

/-- When $\tau$ is an involution and $M \in \mathrm{GL}_3(K)$, `satakeDual τ` is an involution. -/
theorem satakeDual_invol {K : Type*} [CommRing K] {τ : K →+* K}
    (hτ : ∀ x : K, τ (τ x) = x) {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det) :
    satakeDual τ (satakeDual τ M) = M := by
  have hinv_unit : IsUnit (M⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hM.ringInverse
  have hmap_inv : ((M⁻¹)ᵀ.map τ)⁻¹ = ((M⁻¹)ᵀ)⁻¹.map τ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul]
    have hmul : ((M⁻¹)ᵀ)⁻¹ * (M⁻¹)ᵀ = 1 := by
      apply Matrix.nonsing_inv_mul
      rw [Matrix.det_transpose]
      exact hinv_unit
    rw [hmul]
    ext i j
    simp [Matrix.one_apply]
  have htr_inv : ((M⁻¹)ᵀ)⁻¹ = (M⁻¹⁻¹)ᵀ := (Matrix.transpose_nonsing_inv M⁻¹).symm
  have hMM : M⁻¹⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M hM
  dsimp [satakeDual]
  rw [hmap_inv, htr_inv, hMM]
  ext i j
  simp [hτ]

/-- On nonsingular diagonal Satake matrices over a field, `satakeDual τ` inverts $\tau(d_i)$. -/
theorem satakeDual_diag {K : Type*} [Field K] (τ : K →+* K)
    {d : Fin 3 → K} (hd : ∀ i : Fin 3, d i ≠ 0) :
    satakeDual τ (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (τ (d i))⁻¹) := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hd i)]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  dsimp [satakeDual]
  rw [hinv, Matrix.diagonal_transpose]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [map_inv₀]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Explicit monic cubic evaluation formula for the characteristic polynomial on $\mathrm{M}_3$. -/
theorem charpoly_cubic_eval {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (x : K) :
    M.charpoly.eval x = x ^ 3 - M.trace * x ^ 2 + M.charpoly.coeff 1 * x - M.det := by
  rw [charpoly_coeff_one]
  nth_rw 1 [charpoly_fin3_explicit]
  simp

/-- Rank-$3$ cofactor-to-inverse-trace identity: $c_1(M) = \det(M)\,\mathrm{tr}(M^{-1})$. -/
theorem charpoly_coeff1_inv {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det) :
    M.charpoly.coeff 1 = M.det * (M⁻¹).trace := by
  rw [charpoly_coeff_one, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hM.ne_zero, one_mul]

/-- Norm-$1$ central Satake determinant: `IsSatakeDual τ M` implies $\det(M)\,\tau(\det M)=1$. -/
theorem satake_norm_det {K : Type*} [Field K] {τ : K →+* K}
    {M : Matrix (Fin 3) (Fin 3) K} (h : IsSatakeDual τ M) :
    M.det * τ M.det = 1 := by
  rcases h with ⟨hM, hcp⟩
  have hc0 : M.charpoly.coeff 0 = (satakeDual τ M).charpoly.coeff 0 := by rw [hcp]
  rw [charpoly_coeff_zero, charpoly_coeff_zero, neg_inj, (det_satakeDual τ hM).1] at hc0
  have hτ0 : τ M.det ≠ 0 := (map_ne_zero τ).mpr hM.ne_zero
  nth_rw 1 [hc0]
  exact inv_mul_cancel₀ hτ0

/-- Trace symmetry for $\tau$-conjugate-self-dual $3 \times 3$ Satake matrices. -/
theorem satake_dual_traces {K : Type*} [CommRing K] {τ : K →+* K}
    {M : Matrix (Fin 3) (Fin 3) K} (h : IsSatakeDual τ M) :
    (satakeDual τ M).trace = M.trace ∧ τ (M⁻¹).trace = M.trace := by
  rcases h with ⟨_, hcp⟩
  have hc2 : M.charpoly.coeff 2 = (satakeDual τ M).charpoly.coeff 2 := by rw [hcp]
  rw [charpoly_coeff_two, charpoly_coeff_two, neg_inj] at hc2
  have htr_map : (satakeDual τ M).trace = τ (M⁻¹).trace := by
    dsimp [satakeDual, Matrix.trace]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [map_add]
  exact ⟨hc2.symm, htr_map ▸ hc2.symm⟩

/-- Conjugation invariance of `IsSatakeDual` under nonsingular $P \in \mathrm{GL}_3(K)$. -/
theorem satake_dual_conj {K : Type*} [CommRing K] (τ : K →+* K)
    {M P : Matrix (Fin 3) (Fin 3) K} (h : IsSatakeDual τ M) (hP : IsUnit P.det) :
    IsSatakeDual τ (P * M * P⁻¹) := by
  rcases h with ⟨hM, hcp⟩
  have hPinv : IsUnit (P⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hP.ringInverse
  have hconj_det : IsUnit (P * M * P⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hP.mul hM).mul hPinv
  refine ⟨hconj_det, ?_⟩
  have hcp_left : (P * M * P⁻¹).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm (P * M) P⁻¹, ← mul_assoc, Matrix.nonsing_inv_mul P hP, one_mul]
  let Q : Matrix (Fin 3) (Fin 3) K := (P⁻¹)ᵀ.map τ
  let Q' : Matrix (Fin 3) (Fin 3) K := Pᵀ.map τ
  have hQQ' : Q' * Q = 1 := by
    dsimp [Q, Q']
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP]
    ext i j
    simp [Matrix.one_apply]
  have hinv_conj : (P * M * P⁻¹)⁻¹ = P * M⁻¹ * P⁻¹ := by
    apply Matrix.inv_eq_left_inv
    have h1 : P * M⁻¹ * P⁻¹ * (P * M * P⁻¹) = P * (M⁻¹ * (P⁻¹ * P) * M) * P⁻¹ := by
      simp [mul_assoc]
    rw [h1, Matrix.nonsing_inv_mul P hP, mul_one, Matrix.nonsing_inv_mul M hM]
    rw [mul_one, Matrix.mul_nonsing_inv P hP]
  have hdual_conj : satakeDual τ (P * M * P⁻¹) = Q * satakeDual τ M * Q' := by
    dsimp [satakeDual, Q, Q']
    rw [hinv_conj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.map_mul, Matrix.map_mul]
    simp [mul_assoc]
  rw [hcp_left, hdual_conj, Matrix.charpoly_mul_comm (Q * satakeDual τ M) Q', ← mul_assoc]
  rw [hQQ', one_mul]
  exact hcp

/-- Weyl-orbit criterion for $\tau$-conjugate-self-duality of diagonal Satake matrices. -/
theorem satake_perm_diag {K : Type*} [Field K] (τ : K →+* K)
    {d : Fin 3 → K} (hd : ∀ i : Fin 3, d i ≠ 0) (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i : Fin 3, (τ (d i))⁻¹ = d (σ i)) :
    IsSatakeDual τ (Matrix.diagonal d) := by
  have hdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact ((IsUnit.mk0 _ (hd 0)).mul (IsUnit.mk0 _ (hd 1))).mul (IsUnit.mk0 _ (hd 2))
  refine ⟨hdet, ?_⟩
  rw [satakeDual_diag τ hd, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  calc
    ∏ i : Fin 3, (Polynomial.X - Polynomial.C (d i))
      = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (d (σ i))) :=
        (Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (d i))).symm
    _ = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (τ (d i))⁻¹) := by
        congr 1
        funext i
        rw [hσ i]

/-! ### Section 3: Arthur–Clozel Cyclic Prime-Degree Base Change and Twist Dichotomy -/

/-- Unramified degree-$p$ cyclic base-change Frobenius power $M \mapsto M^p$ at inert places. -/
def frobPow {K : Type*} [CommRing K] (p : ℕ)
    (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K := M ^ p

/-- Scalar character twist $M \mapsto \mathrm{diag}(\zeta, \zeta, \zeta) \cdot M$. -/
def twistMat {K : Type*} [CommRing K] (ζ : K)
    (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.diagonal (fun _ ↦ ζ) * M

/-- Twist-freeness of $\pi \in P$ under the action of a character group $C$. -/
def IsTwistFree (C : Type*) {P : Type*} [Group C] [MulAction C P] (π : P) : Prop :=
  ∀ c : C, c • π = π → c = 1

/-- Finite character-twist fiber $\{c \cdot \pi : c \in C\}$ of $\pi \in P$. -/
def twistOrbit (C : Type*) {P : Type*} [Fintype C] [SMul C P] [DecidableEq P]
    (π : P) : Finset P :=
  Finset.univ.image (fun c : C ↦ c • π)

/-- Standard $3$-cycle $(0\,1\,2)$ in $\mathfrak{S}_3$ (`0 ↦ 1 ↦ 2 ↦ 0`). -/
def permCycle3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Cyclic $3 \times 3$ monomial matrix with weights $c_i$ placed along `permCycle3`. -/
def monomialMat {K : Type*} [CommRing K] (c : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j ↦ if j = permCycle3 i then c i else 0

private theorem monomialMat_eq_of {K : Type*} [CommRing K] (c : Fin 3 → K) :
    monomialMat c = Matrix.of ![![0, c 0, 0], ![0, 0, c 1], ![c 2, 0, 0]] := by
  have hp0 : permCycle3 0 = 1 := by decide
  have hp1 : permCycle3 1 = 2 := by decide
  have hp2 : permCycle3 2 = 0 := by decide
  ext i j
  dsimp [monomialMat]
  fin_cases i
  · fin_cases j
    · simp [hp0]
    · simp [hp0]
    · simp [hp0]
  · fin_cases j
    · simp [hp1]
    · simp [hp1]
    · simp [hp1]
  · fin_cases j
    · simp [hp2]
    · simp [hp2]
    · simp [hp2]

/-- Degree-$1$ Frobenius power is the identity on $3 \times 3$ matrices. -/
@[scoped simp]
theorem frobPow_one {K : Type*} [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) :
    frobPow 1 M = M := pow_one M

/-- Twisting by the trivial character value $1 \in K$ leaves every $3 \times 3$ matrix fixed. -/
@[scoped simp]
theorem twistMat_one {K : Type*} [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) :
    twistMat 1 M = M := by
  ext i j
  simp [twistMat]

/-- Unramified $p$-fold Frobenius base change commutes with `satakeDual` on $\mathrm{GL}_3(K)$. -/
theorem frobPow_dual_comm {K : Type*} [CommRing K] (τ : K →+* K) (p : ℕ)
    {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det) :
    satakeDual τ (frobPow p M) = frobPow p (satakeDual τ M) := by
  induction p with
  | zero =>
    dsimp [frobPow, satakeDual]
    rw [pow_zero, pow_zero, inv_one, Matrix.transpose_one]
    ext i j
    simp [Matrix.one_apply]
  | succ n ih =>
    have hMn : IsUnit (M ^ n).det := by
      rw [Matrix.det_pow]
      exact hM.pow n
    dsimp [frobPow] at ih ⊢
    rw [pow_succ, pow_succ]
    have hcheck : (M⁻¹ * (M ^ n)⁻¹) * (M ^ n * M) = 1 := by
      calc
        M⁻¹ * (M ^ n)⁻¹ * (M ^ n * M) = M⁻¹ * ((M ^ n)⁻¹ * M ^ n) * M := by simp [mul_assoc]
        _ = M⁻¹ * 1 * M := by rw [Matrix.nonsing_inv_mul (M ^ n) hMn]
        _ = 1 := by rw [mul_one, Matrix.nonsing_inv_mul M hM]
    have hinv_eq : (M ^ n * M)⁻¹ = M⁻¹ * (M ^ n)⁻¹ := Matrix.inv_eq_left_inv hcheck
    dsimp [satakeDual] at ih ⊢
    rw [hinv_eq, Matrix.transpose_mul, Matrix.map_mul, ih]

/-- Unramified $p$-fold Frobenius base change preserves diagonal Satake conjugate-self-duality. -/
theorem frobPow_diag_dual {K : Type*} [Field K] (τ : K →+* K) (p : ℕ)
    {d : Fin 3 → K} (hd : ∀ i : Fin 3, d i ≠ 0) (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i : Fin 3, (τ (d i))⁻¹ = d (σ i)) :
    IsSatakeDual τ (frobPow p (Matrix.diagonal d)) := by
  have hpow : frobPow p (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ d i ^ p) :=
    Matrix.diagonal_pow d p
  rw [hpow]
  refine satake_perm_diag τ (fun i ↦ pow_ne_zero p (hd i)) σ fun i ↦ ?_
  rw [map_pow, ← inv_pow, hσ i]

/-- Quadratic base-change trace identity: $\mathrm{tr}(M^2) = \mathrm{tr}(M)^2 - 2 c_1(M)$. -/
theorem trace_frobPow_two {K : Type*} [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) :
    (frobPow 2 M).trace = M.trace ^ 2 - 2 * M.charpoly.coeff 1 := by
  rw [charpoly_coeff_one]
  dsimp [frobPow]
  rw [sq M, Matrix.trace, Fin.sum_univ_three]
  rw [Matrix.trace, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_three, Matrix.adjugate_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diag_apply]
  ring

/-- Cubic base-change Newton–Girard trace identity on $\mathrm{M}_3(K)$. -/
theorem trace_frobPow_three {K : Type*} [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) :
    (frobPow 3 M).trace = M.trace ^ 3 - 3 * M.trace * M.charpoly.coeff 1 + 3 * M.det := by
  rw [charpoly_coeff_one]
  dsimp [frobPow]
  have h3 : M ^ 3 = M * (M * M) := by rw [pow_succ, sq, mul_assoc]
  rw [h3, Matrix.trace, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_three]
  rw [Matrix.trace, Fin.sum_univ_three, Matrix.adjugate_fin_three, Matrix.det_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diag_apply]
  ring

/-- Determinant and trace scaling under central scalar twist `twistMat ζ M` in rank $3$. -/
theorem twistMat_det_trace {K : Type*} [CommRing K] (ζ : K)
    (M : Matrix (Fin 3) (Fin 3) K) :
    (twistMat ζ M).det = ζ ^ 3 * M.det ∧ (twistMat ζ M).trace = ζ * M.trace := by
  dsimp [twistMat]
  constructor
  · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    ring
  · rw [Matrix.trace, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [Matrix.diagonal_mul, Matrix.diag_apply]
    ring

/-- Unramified $p$-fold Frobenius base change is invariant under $p$-th roots of unity. -/
theorem twist_frobPow_inv {K : Type*} [CommRing K] {p : ℕ} {ζ : K}
    (hζ : ζ ^ p = 1) (M : Matrix (Fin 3) (Fin 3) K) :
    frobPow p (twistMat ζ M) = frobPow p M := by
  have hcomm : Commute (Matrix.diagonal (fun _ : Fin 3 ↦ ζ)) M := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  dsimp [frobPow, twistMat]
  rw [hcomm.mul_pow, Matrix.diagonal_pow]
  ext i j
  simp [hζ, Matrix.diagonal_mul]

/-- Arthur–Clozel rank-$3$ determinant-twist rigidity for primes $p \ne 3$. -/
theorem prime_ne_three_pin {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    {ζ : K} (hζ : ζ ^ p = 1) {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det)
    (hdet : (twistMat ζ M).det = M.det) :
    ζ = 1 := by
  rw [(twistMat_det_trace ζ M).1] at hdet
  have hcube : ζ ^ 3 = 1 := mul_right_cancel₀ hM.ne_zero (hdet.trans (one_mul M.det).symm)
  have hζ0 : ζ ≠ 0 := by
    intro hz
    rw [hz] at hcube
    norm_num at hcube
  let u : Kˣ := Units.mk0 ζ hζ0
  have hup : u ^ p = 1 := Units.ext (by simpa [u] using hζ)
  have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hcube)
  have hcop : Nat.Coprime p 3 := (hp.coprime_iff_not_dvd).mpr fun hdvd ↦ by
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    · exact Nat.not_prime_zero hp
    · exact Nat.not_prime_one hp
    · norm_num at hdvd
    · exact hne rfl
  have hd3 : orderOf u ∣ Nat.gcd p 3 :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hup) (orderOf_dvd_of_pow_eq_one hu3)
  rw [hcop.gcd_eq_one] at hd3
  exact congr_arg Units.val (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd3))

/-- Arthur–Clozel prime-order character-twist fiber dichotomy. -/
theorem prime_orbit_dichotomy (C : Type*) {P : Type*} [Group C] [Fintype C]
    [MulAction C P] [DecidableEq P] (hp : (Fintype.card C).Prime) (π : P) :
    (IsTwistFree C π ∧ (twistOrbit C π).card = Fintype.card C) ∨
      ((∀ c : C, c • π = π) ∧ (twistOrbit C π).card = 1) := by
  have hcardC : Nat.card C = Fintype.card C := Nat.card_eq_fintype_card
  have hp_nat : Fact (Nat.Prime (Nat.card C)) := ⟨hcardC.symm ▸ hp⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card (MulAction.stabilizer C π) with hbot | htop
  · left
    have hfree : IsTwistFree C π := fun c hc ↦ by
      have hmem : c ∈ MulAction.stabilizer C π := hc
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hmem
    have hinj : Function.Injective (fun c : C ↦ c • π) := by
      intro c₁ c₂ hcc
      dsimp at hcc
      have heq : (c₂⁻¹ * c₁) • π = π := by rw [mul_smul, hcc, inv_smul_smul]
      exact (inv_mul_eq_one.mp (hfree (c₂⁻¹ * c₁) heq)).symm
    refine ⟨hfree, ?_⟩
    dsimp [twistOrbit]
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  · right
    have hall : ∀ c : C, c • π = π := fun c ↦ by
      have hmem : c ∈ MulAction.stabilizer C π := htop ▸ Subgroup.mem_top c
      exact hmem
    have horb1 : twistOrbit C π = {π} := by
      ext x
      simp only [twistOrbit, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ hall c, fun hx ↦ ⟨1, hx ▸ one_smul C π⟩⟩
    exact ⟨hall, horb1 ▸ Finset.card_singleton π⟩

/-- Determinant and vanishing trace of the cyclic $3 \times 3$ monomial matrix `monomialMat c`. -/
theorem monomial_det_trace {K : Type*} [CommRing K] (c : Fin 3 → K) :
    (monomialMat c).det = c 0 * c 1 * c 2 ∧ (monomialMat c).trace = 0 := by
  rw [monomialMat_eq_of]
  constructor
  · rw [Matrix.det_fin_three]
    simp
  · rw [Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply]

/-- Endoscopic cubic monomial self-twist identity and $3$-fold diagonal splitting at $p = 3$. -/
theorem monomial_self_twist {K : Type*} [CommRing K] (c : Fin 3 → K) {ω : K}
    (hω : ω ^ 3 = 1) :
    Matrix.diagonal ![1, ω, ω ^ 2] * monomialMat c =
        twistMat (ω ^ 2) (monomialMat c) * Matrix.diagonal ![1, ω, ω ^ 2] ∧
      frobPow 3 (monomialMat c) = Matrix.diagonal (fun _ ↦ c 0 * c 1 * c 2) := by
  constructor
  · rw [monomialMat_eq_of]
    dsimp [twistMat]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      · suffices c 0 = ω ^ 2 * c 0 * ω by
          simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
        calc
          c 0 = 1 * c 0 := (one_mul (c 0)).symm
          _ = ω ^ 3 * c 0 := by rw [hω]
          _ = ω ^ 2 * c 0 * ω := by ring
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    · fin_cases j
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      · suffices ω * c 1 = ω ^ 2 * c 1 * ω ^ 2 by
          simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
        calc
          ω * c 1 = 1 * c 1 * ω := by ring
          _ = ω ^ 3 * c 1 * ω := by rw [hω]
          _ = ω ^ 2 * c 1 * ω ^ 2 := by ring
    · fin_cases j
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      · simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  · dsimp [frobPow]
    have h3 : monomialMat c ^ 3 = monomialMat c * (monomialMat c * monomialMat c) := by
      rw [pow_succ, sq, mul_assoc]
    rw [h3, monomialMat_eq_of]
    ext i j
    fin_cases i
    · fin_cases j
      · suffices c 0 * (c 1 * c 2) = c 0 * c 1 * c 2 by
          simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · suffices c 1 * (c 2 * c 0) = c 0 * c 1 * c 2 by
          simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · suffices c 2 * (c 0 * c 1) = c 0 * c 1 * c 2 by
          simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
        ring

/-! ### Section 4: Linear Disjointness, Twist Elimination, and Soluble CM Tower Descent -/

/-- Prime-index normal subgroup step $K \trianglelefteq N \le G$ inside a soluble CM tower. -/
def IsPrimeStep {G : Type*} [Group G] (K N : Subgroup G) : Prop :=
  K ≤ N ∧ (K.subgroupOf N).Normal ∧ (K.subgroupOf N).index.Prime

/-- Group-theoretic Galois linear disjointness of $N \le G$ from $\ker \rho$. -/
def IsDisjointHom {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) (ρ : G →* H) : Prop :=
  Function.Surjective (ρ.comp N.subtype)

private theorem char_pow_index_one {M A : Type*} [Group M] [Group A] (S : Subgroup M)
    [S.Normal] (χ : M →* A) (hker : ∀ s : S, χ s.1 = 1) (m : M) :
    χ m ^ S.index = 1 := by
  rw [← map_pow]
  exact hker ⟨m ^ S.index, Subgroup.pow_index_mem S m⟩

/-- Every prime-index normal subgroup step `IsPrimeStep K N` has cyclic quotient group. -/
theorem prime_step_cyclic {G : Type*} [Group G] {K N : Subgroup G}
    [(K.subgroupOf N).Normal] (h : IsPrimeStep K N) :
    IsCyclic (N ⧸ K.subgroupOf N) := by
  have hp : Fact (Nat.Prime (K.subgroupOf N).index) := ⟨h.2.2⟩
  exact isCyclic_of_prime_card (Subgroup.index_eq_card (K.subgroupOf N)).symm

/-- For surjective $\rho : G \to^* H$, `IsDisjointHom N ρ` holds iff $N \sqcup \ker \rho = \top$. -/
theorem disjoint_sup_iff {G H : Type*} [Group G] [Group H] (N : Subgroup G)
    {ρ : G →* H} (hρ : Function.Surjective ρ) :
    IsDisjointHom N ρ ↔ N ⊔ ρ.ker = ⊤ := by
  constructor
  · intro hdisj
    rw [eq_top_iff]
    intro g _
    obtain ⟨n, hn⟩ := hdisj (ρ g)
    have hk : n.1⁻¹ * g ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change (ρ.comp N.subtype n)⁻¹ * ρ g = 1
      rw [hn, inv_mul_cancel]
    simpa [mul_assoc] using Subgroup.mul_mem_sup n.2 hk
  · intro hsup y
    obtain ⟨g, rfl⟩ := hρ y
    let L : Subgroup G := (N.map ρ).comap ρ
    have hNL : N ≤ L := fun x hx ↦ Subgroup.mem_map_of_mem ρ hx
    have hkerL : ρ.ker ≤ L := fun x hx ↦ by
      change ρ x ∈ N.map ρ
      rw [MonoidHom.mem_ker.mp hx]
      exact (N.map ρ).one_mem
    have htopL : (⊤ : Subgroup G) ≤ L := hsup ▸ sup_le hNL hkerL
    obtain ⟨n, hnN, hng⟩ := Subgroup.mem_map.mp (htopL (Subgroup.mem_top g))
    exact ⟨⟨n, hnN⟩, hng⟩

/-- Enlarging a subgroup preserves linear disjointness `IsDisjointHom`. -/
theorem disjoint_mono {G H : Type*} [Group G] [Group H] {K N : Subgroup G}
    {ρ : G →* H} (hKN : K ≤ N) (hK : IsDisjointHom K ρ) :
    IsDisjointHom N ρ := fun y ↦ by
  obtain ⟨k, hk⟩ := hK y
  exact ⟨⟨k.1, hKN k.2⟩, hk⟩

/-- Coprime-degree linear disjointness when $\gcd([G : N], |H|) = 1$. -/
theorem disjoint_of_coprime {G H : Type*} [Group G] [Group H] [Fintype H]
    (N : Subgroup G) {ρ : G →* H} (hρ : Function.Surjective ρ)
    (hcop : Nat.Coprime N.index (Fintype.card H)) :
    IsDisjointHom N ρ := by
  let M : Subgroup H := N.map ρ
  have hdvd_N : (M.comap ρ).index ∣ N.index :=
    Subgroup.index_dvd_of_le fun n hn ↦ Subgroup.mem_map_of_mem ρ hn
  rw [Subgroup.index_comap_of_surjective M hρ] at hdvd_N
  have hdvd_H : M.index ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact Subgroup.index_dvd_card M
  have hdvd_gcd : M.index ∣ Nat.gcd N.index (Fintype.card H) := Nat.dvd_gcd hdvd_N hdvd_H
  rw [hcop.gcd_eq_one] at hdvd_gcd
  have hMtop : M = ⊤ := Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_one hdvd_gcd)
  intro y
  obtain ⟨n, hnN, hny⟩ := Subgroup.mem_map.mp (hMtop ▸ Subgroup.mem_top y)
  exact ⟨⟨n, hnN⟩, hny⟩

/-- Clozel–Harris–Taylor self-twist elimination via linear disjointness (Proposition 4.3.1). -/
theorem disjoint_kills_twist {G H R : Type*} [Group G] [Group H] [CommRing R]
    [IsDomain R] {K N : Subgroup G} (hKN : K ≤ N) {ρ : G →* H}
    (hdisj : IsDisjointHom K ρ) {tr : H → R} (htr : ∃ h₀ : H, tr h₀ ≠ 0)
    (χ : N →* Rˣ) (hker : ∀ k : K, χ ⟨k.1, hKN k.2⟩ = 1)
    (hinv : ∀ γ : N, (χ γ : R) * tr (ρ γ.1) = tr (ρ γ.1)) :
    χ = 1 := by
  obtain ⟨h₀, hh₀⟩ := htr
  ext γ
  obtain ⟨k, hk⟩ := hdisj ((ρ γ.1)⁻¹ * h₀)
  let kN : N := ⟨k.1, hKN k.2⟩
  have hρk : ρ k.1 = (ρ γ.1)⁻¹ * h₀ := hk
  have hprod_ρ : ρ (γ * kN).1 = h₀ := by
    change ρ (γ.1 * k.1) = h₀
    rw [map_mul, hρk, mul_inv_cancel_left]
  have hprod_χ : χ (γ * kN) = χ γ := by rw [map_mul, hker k, mul_one]
  have heq := hinv (γ * kN)
  rw [hprod_χ, hprod_ρ] at heq
  have hsub : ((χ γ : R) - 1) * tr h₀ = 0 := by
    calc
      ((χ γ : R) - 1) * tr h₀ = (χ γ : R) * tr h₀ - tr h₀ := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hsub with hχ1 | htr0
  · exact sub_eq_zero.mp hχ1
  · exact False.elim (hh₀ htr0)

private theorem chain_le_of_le {G : Type*} [Group G] {m : ℕ}
    (chain : Fin (m + 1) → Subgroup G)
    (hstep : ∀ i : Fin m, IsPrimeStep (chain i.succ) (chain i.castSucc)) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < m + 1),
      chain ⟨b, hb⟩ ≤ chain ⟨a, Nat.lt_of_le_of_lt hab hb⟩ := by
  intro a b hab
  induction hab with
  | refl =>
    intro _
    exact le_rfl
  | @step c _ ih =>
    intro hcs
    have hc : c < m := Nat.lt_of_succ_lt_succ hcs
    exact le_trans (hstep ⟨c, hc⟩).1 (ih (Nat.lt_trans hc (Nat.lt_succ_self m)))

/-- Linear disjointness at the top of a soluble tower propagates to every step `chain i`. -/
theorem disjoint_along_tower {G H : Type*} [Group G] [Group H] {m : ℕ}
    (chain : Fin (m + 1) → Subgroup G) (ρ : G →* H)
    (hstep : ∀ i : Fin m, IsPrimeStep (chain i.succ) (chain i.castSucc))
    (htop : IsDisjointHom (chain (Fin.last m)) ρ) (i : Fin (m + 1)) :
    IsDisjointHom (chain i) ρ :=
  disjoint_mono (chain_le_of_le chain hstep (Nat.le_of_lt_succ i.2) (Nat.lt_succ_self m)) htop

/-- Stepwise twist elimination across a linearly disjoint soluble CM tower. -/
theorem tower_kills_twist {G H R : Type*} [Group G] [Group H] [CommRing R]
    [IsDomain R] {m : ℕ} (chain : Fin (m + 1) → Subgroup G) {ρ : G →* H}
    (hstep : ∀ i : Fin m, IsPrimeStep (chain i.succ) (chain i.castSucc))
    (htop : IsDisjointHom (chain (Fin.last m)) ρ) {tr : H → R}
    (htr : ∃ h₀ : H, tr h₀ ≠ 0) (i : Fin m) (χ : chain i.castSucc →* Rˣ)
    (hker : ∀ k : chain i.succ, χ ⟨k.1, (hstep i).1 k.2⟩ = 1)
    (hinv : ∀ γ : chain i.castSucc, (χ γ : R) * tr (ρ γ.1) = tr (ρ γ.1)) :
    χ = 1 :=
  disjoint_kills_twist (hstep i).1
    (disjoint_along_tower chain ρ hstep htop i.succ) htr χ hker hinv

/-- Residue-reduction self-twist vanishing along a soluble CM tower on $\mathrm{GL}_3(R)$. -/
theorem tower_no_self_twist {G H R F : Type*} [Group G] [Group H] [CommRing R]
    [CommRing F] [IsDomain F] {m : ℕ} (chain : Fin (m + 1) → Subgroup G)
    (hstep : ∀ i : Fin m, IsPrimeStep (chain i.succ) (chain i.castSucc))
    {ρ : G →* H} (htop : IsDisjointHom (chain (Fin.last m)) ρ)
    (red : R →+* F) {tr : H → F} (htr : ∃ h₀ : H, tr h₀ ≠ 0)
    (r : G →* (Matrix (Fin 3) (Fin 3) R)ˣ)
    (hred : ∀ g : G, red ((r g : Matrix (Fin 3) (Fin 3) R).trace) = tr (ρ g))
    (i : Fin m) (χ : chain i.castSucc →* Rˣ)
    (hker : ∀ k : chain i.succ, χ ⟨k.1, (hstep i).1 k.2⟩ = 1)
    (hinj : ∀ u : Rˣ,
      u ^ ((chain i.succ).subgroupOf (chain i.castSucc)).index = 1 →
        red (u : R) = 1 → u = 1)
    (hself : ∀ γ : chain i.castSucc,
      (twistMat (χ γ : R) (r γ.1 : Matrix (Fin 3) (Fin 3) R)).trace =
        (r γ.1 : Matrix (Fin 3) (Fin 3) R).trace) :
    χ = 1 := by
  let χF : chain i.castSucc →* Fˣ := (Units.map red.toMonoidHom).comp χ
  have hkerF : ∀ k : chain i.succ, χF ⟨k.1, (hstep i).1 k.2⟩ = 1 := fun k ↦ by
    dsimp [χF]
    rw [hker k, map_one]
  have hinvF : ∀ γ : chain i.castSucc, (χF γ : F) * tr (ρ γ.1) = tr (ρ γ.1) := fun γ ↦ by
    have h1 := congr_arg red (hself γ)
    rw [(twistMat_det_trace (χ γ : R) (r γ.1 : Matrix (Fin 3) (Fin 3) R)).2, map_mul] at h1
    rw [hred γ.1] at h1
    exact h1
  have hχF1 : χF = 1 := tower_kills_twist chain hstep htop htr i χF hkerF hinvF
  have hnorm : ((chain i.succ).subgroupOf (chain i.castSucc)).Normal := (hstep i).2.1
  have hker_sub : ∀ s : (chain i.succ).subgroupOf (chain i.castSucc), χ s.1 = 1 :=
    fun s ↦ hker ⟨s.1.1, Subgroup.mem_subgroupOf.mp s.2⟩
  ext γ
  have hpow : χ γ ^ ((chain i.succ).subgroupOf (chain i.castSucc)).index = 1 :=
    @char_pow_index_one _ _ _ _ ((chain i.succ).subgroupOf (chain i.castSucc))
      hnorm χ hker_sub γ
  have hred1 : red (χ γ : R) = 1 := by
    have hv : χF γ = 1 := by
      rw [hχF1]
      rfl
    exact congr_arg Units.val hv
  exact congr_arg Units.val (hinj (χ γ) hpow hred1)

private theorem unit_mat_twist_one {K : Type*} [Field K]
    (u : (Matrix (Fin 3) (Fin 3) K)ˣ) {ζ : K}
    (h : (u : Matrix (Fin 3) (Fin 3) K) = twistMat ζ (u : Matrix (Fin 3) (Fin 3) K)) :
    ζ = 1 := by
  have hmul : (u : Matrix (Fin 3) (Fin 3) K) * (u⁻¹ : (Matrix (Fin 3) (Fin 3) K)ˣ) = 1 := by
    exact_mod_cast u.mul_inv
  have hmul2 :
      twistMat ζ (u : Matrix (Fin 3) (Fin 3) K) * (u⁻¹ : (Matrix (Fin 3) (Fin 3) K)ˣ) =
        Matrix.diagonal (fun _ : Fin 3 ↦ ζ) := by
    dsimp [twistMat]
    rw [mul_assoc, hmul, mul_one]
  have heq : (1 : Matrix (Fin 3) (Fin 3) K) = Matrix.diagonal (fun _ : Fin 3 ↦ ζ) := by
    rw [← hmul]
    nth_rw 1 [h]
    exact hmul2
  simpa using (congr_fun (congr_fun heq 0) 0).symm

/-- Multi-step soluble CM tower descent uniqueness on $\mathrm{GL}_3(K)$ away from degree $3$. -/
theorem soluble_cm_unique {G K : Type*} [Group G] [Field K] {m : ℕ}
    (chain : Fin (m + 1) → Subgroup G) (h0 : chain 0 = ⊤)
    (hstep : ∀ i : Fin m, IsPrimeStep (chain i.succ) (chain i.castSucc))
    (hne3 : ∀ i : Fin m, ((chain i.succ).subgroupOf (chain i.castSucc)).index ≠ 3)
    (r₁ r₂ : G →* (Matrix (Fin 3) (Fin 3) K)ˣ)
    (hdet : ∀ g : G,
      (r₁ g : Matrix (Fin 3) (Fin 3) K).det = (r₂ g : Matrix (Fin 3) (Fin 3) K).det)
    (htop : ∀ g ∈ chain (Fin.last m), r₁ g = r₂ g)
    (htwist : ∀ i : Fin m, (∀ g ∈ chain i.succ, r₁ g = r₂ g) →
      ∃ χ : chain i.castSucc →* Kˣ, ∀ γ : chain i.castSucc,
        (r₂ γ.1 : Matrix (Fin 3) (Fin 3) K) =
          twistMat (χ γ : K) (r₁ γ.1 : Matrix (Fin 3) (Fin 3) K)) :
    r₁ = r₂ := by
  have hind : ∀ d : ℕ, (hd : d ≤ m) →
      ∀ g ∈ chain ⟨m - d, Nat.lt_succ_of_le (Nat.sub_le m d)⟩, r₁ g = r₂ g := by
    intro d
    induction d with
    | zero => exact fun _ g hg ↦ htop g hg
    | succ k ih =>
      intro hk
      let idx : Fin m := ⟨m - (k + 1), Nat.sub_lt_self (Nat.succ_pos k) hk⟩
      have hsucc_eq : idx.succ = ⟨m - k, Nat.lt_succ_of_le (Nat.sub_le m k)⟩ := by
        ext
        dsimp [idx]
        omega
      have hcast_eq :
          idx.castSucc = ⟨m - (k + 1), Nat.lt_succ_of_le (Nat.sub_le m (k + 1))⟩ := rfl
      have hih_succ : ∀ g ∈ chain idx.succ, r₁ g = r₂ g :=
        hsucc_eq ▸ ih (Nat.le_of_lt (Nat.lt_of_succ_le hk))
      obtain ⟨χ, hχ⟩ := htwist idx hih_succ
      have hker : ∀ s : (chain idx.succ).subgroupOf (chain idx.castSucc), χ s.1 = 1 := fun s ↦ by
        have htw := hχ s.1
        rw [← hih_succ s.1.1 (Subgroup.mem_subgroupOf.mp s.2)] at htw
        exact Units.ext (unit_mat_twist_one (r₁ s.1.1) htw)
      have hnorm : ((chain idx.succ).subgroupOf (chain idx.castSucc)).Normal := (hstep idx).2.1
      rw [← hcast_eq]
      intro g hg
      let γ : chain idx.castSucc := ⟨g, hg⟩
      have hpow : (χ γ : K) ^ ((chain idx.succ).subgroupOf (chain idx.castSucc)).index = 1 := by
        have hu := @char_pow_index_one _ _ _ _
          ((chain idx.succ).subgroupOf (chain idx.castSucc)) hnorm χ hker γ
        rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
      have hdet_u : IsUnit (r₁ g : Matrix (Fin 3) (Fin 3) K).det :=
        (Matrix.isUnit_iff_isUnit_det (r₁ g : Matrix (Fin 3) (Fin 3) K)).mp (r₁ g).isUnit
      have hdet_tw :
          (twistMat (χ γ : K) (r₁ g : Matrix (Fin 3) (Fin 3) K)).det =
            (r₁ g : Matrix (Fin 3) (Fin 3) K).det := by rw [← hχ γ, hdet g]
      have hχ1 : (χ γ : K) = 1 :=
        prime_ne_three_pin (hstep idx).2.2 (hne3 idx) hpow hdet_u hdet_tw
      have htw := hχ γ
      rw [hχ1, twistMat_one] at htw
      exact (Units.ext htw).symm
  ext g : 1
  have hall := hind m le_rfl g
  have hzero : (⟨m - m, Nat.lt_succ_of_le (Nat.sub_le m m)⟩ : Fin (m + 1)) = 0 := by
    ext
    simp
  rw [hzero, h0] at hall
  exact hall (Subgroup.mem_top g)

/-- Unconditional soluble CM tower descent uniqueness across all primes under `IsDisjointHom`. -/
theorem soluble_disjoint_unique {G H K : Type*} [Group G] [Group H] [Field K] {m : ℕ}
    (chain : Fin (m + 1) → Subgroup G) (h0 : chain 0 = ⊤)
    (hstep : ∀ i : Fin m, IsPrimeStep (chain i.succ) (chain i.castSucc))
    {ρ : G →* H} (htop_disj : IsDisjointHom (chain (Fin.last m)) ρ)
    {tr : H → K} (htr : ∃ h₀ : H, tr h₀ ≠ 0)
    (r₁ r₂ : G →* (Matrix (Fin 3) (Fin 3) K)ˣ)
    (htr₁ : ∀ g : G, (r₁ g : Matrix (Fin 3) (Fin 3) K).trace = tr (ρ g))
    (htr₂ : ∀ g : G, (r₂ g : Matrix (Fin 3) (Fin 3) K).trace = tr (ρ g))
    (htop : ∀ g ∈ chain (Fin.last m), r₁ g = r₂ g)
    (htwist : ∀ i : Fin m, (∀ g ∈ chain i.succ, r₁ g = r₂ g) →
      ∃ χ : chain i.castSucc →* Kˣ, ∀ γ : chain i.castSucc,
        (r₂ γ.1 : Matrix (Fin 3) (Fin 3) K) =
          twistMat (χ γ : K) (r₁ γ.1 : Matrix (Fin 3) (Fin 3) K)) :
    r₁ = r₂ := by
  have hind : ∀ d : ℕ, (hd : d ≤ m) →
      ∀ g ∈ chain ⟨m - d, Nat.lt_succ_of_le (Nat.sub_le m d)⟩, r₁ g = r₂ g := by
    intro d
    induction d with
    | zero => exact fun _ g hg ↦ htop g hg
    | succ k ih =>
      intro hk
      let idx : Fin m := ⟨m - (k + 1), Nat.sub_lt_self (Nat.succ_pos k) hk⟩
      have hsucc_eq : idx.succ = ⟨m - k, Nat.lt_succ_of_le (Nat.sub_le m k)⟩ := by
        ext
        dsimp [idx]
        omega
      have hcast_eq :
          idx.castSucc = ⟨m - (k + 1), Nat.lt_succ_of_le (Nat.sub_le m (k + 1))⟩ := rfl
      have hih_succ : ∀ g ∈ chain idx.succ, r₁ g = r₂ g :=
        hsucc_eq ▸ ih (Nat.le_of_lt (Nat.lt_of_succ_le hk))
      obtain ⟨χ, hχ⟩ := htwist idx hih_succ
      have hker : ∀ s : chain idx.succ, χ ⟨s.1, (hstep idx).1 s.2⟩ = 1 := fun s ↦ by
        have htw := hχ ⟨s.1, (hstep idx).1 s.2⟩
        rw [← hih_succ s.1 s.2] at htw
        exact Units.ext (unit_mat_twist_one (r₁ s.1) htw)
      have hinv : ∀ γ : chain idx.castSucc, (χ γ : K) * tr (ρ γ.1) = tr (ρ γ.1) := fun γ ↦ by
        have htr_eq := congr_arg Matrix.trace (hχ γ)
        rw [(twistMat_det_trace (χ γ : K) (r₁ γ.1 : Matrix (Fin 3) (Fin 3) K)).2] at htr_eq
        rw [htr₁ γ.1, htr₂ γ.1] at htr_eq
        exact htr_eq.symm
      have hχ1 : χ = 1 := tower_kills_twist chain hstep htop_disj htr idx χ hker hinv
      rw [← hcast_eq]
      intro g hg
      let γ : chain idx.castSucc := ⟨g, hg⟩
      have htw := hχ γ
      have hval1 : (χ γ : K) = 1 := by
        rw [hχ1]
        rfl
      rw [hval1, twistMat_one] at htw
      exact (Units.ext htw).symm
  ext g : 1
  have hall := hind m le_rfl g
  have hzero : (⟨m - m, Nat.lt_succ_of_le (Nat.sub_le m m)⟩ : Fin (m + 1)) = 0 := by
    ext
    simp
  rw [hzero, h0] at hall
  exact hall (Subgroup.mem_top g)

/-! ### Section 5: Closed Ground Realizations and Hypothesis Sharpness -/

/-- Canonical symmetric regular conjugate-self-dual weight triple $(2, 0, -2)$. -/
def wtStd : Fin 3 → ℤ := ![2, 0, -2]

/-- Minimal regular conjugate-self-dual weight triple $(1, 0, -1)$. -/
def wtParallel : Fin 3 → ℤ := ![1, 0, -1]

/-- Asymmetric regular weight triple $(3, 1, -2)$ with simple-root gaps $(2, 3)$. -/
def wtAsym : Fin 3 → ℤ := ![3, 1, -2]

/-- Shifted conjugate-self-dual regular weight triple $(3, 1, -1)$ with shift $c = -2$. -/
def wtShift : Fin 3 → ℤ := ![3, 1, -1]

/-- Degenerate non-regular weight triple $(2, 2, -2)$ with colliding coordinates $a_0 = a_1$. -/
def wtDeg : Fin 3 → ℤ := ![2, 2, -2]

/-- Rational diagonal conjugate-self-dual Satake matrix $\mathrm{diag}(2, 1, 1/2)$. -/
noncomputable def satakeDiag : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![2, 1, (2 : ℚ)⁻¹]

/-- Non-diagonal rational companion Satake matrix with polynomial $X^3 - 2 X^2 + 2 X - 1$. -/
def satakeComp : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![0, 0, 1], ![1, 0, -2], ![0, 1, 2]]

/-- Diagonal conjugate-self-dual Satake matrix $\mathrm{diag}(2, 1, 3)$ over $\mathbb{F}_5$. -/
def satakeMod5 : Matrix (Fin 3) (Fin 3) (ZMod 5) := Matrix.diagonal ![2, 1, 3]

/-- Diagonal conjugate-self-dual Satake matrix $\mathrm{diag}(2, 1, 4)$ over $\mathbb{F}_7$. -/
def satakeMod7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.diagonal ![2, 1, 4]

/-- Closed verification that `wtStd` is both strictly regular and conjugate-self-dual. -/
theorem ground_wtStd_reg : IsRegWeight wtStd ∧ IsDualWeight wtStd := by
  constructor
  · unfold IsRegWeight
    decide
  · rw [dual_weight_char]
    decide

/-- Closed verification that `wtParallel` is both strictly regular and conjugate-self-dual. -/
theorem ground_wtParallel_reg : IsRegWeight wtParallel ∧ IsDualWeight wtParallel := by
  constructor
  · unfold IsRegWeight
    decide
  · rw [dual_weight_char]
    decide

/-- Closed verification that both `wtAsym` and `dualWeight wtAsym` are strictly regular. -/
theorem ground_wtAsym_reg : IsRegWeight wtAsym ∧ IsRegWeight (dualWeight wtAsym) := by
  constructor
  · unfold IsRegWeight
    decide
  · rw [reg_dual_iff]
    unfold IsRegWeight
    decide

/-- Closed verification that `wtShift` is regular and $(-2)$-shift conjugate-self-dual. -/
theorem ground_wtShift_dual : IsRegWeight wtShift ∧ IsShiftDual (-2) wtShift := by
  constructor
  · unfold IsRegWeight
    decide
  · intro i
    fin_cases i
    · decide
    · decide
    · decide

/-- Closed verification that both `wtStd` and `wtParallel` satisfy `IsShiftDual 0`. -/
theorem ground_wtStd_shift : IsShiftDual 0 wtStd ∧ IsShiftDual 0 wtParallel := by
  constructor
  · intro i
    fin_cases i
    · decide
    · decide
    · decide
  · intro i
    fin_cases i
    · decide
    · decide
    · decide

/-- Exact simple-root gaps and central weight sum of `wtStd = (2, 0, -2)`. -/
theorem ground_gaps_wtStd :
    weightGap1 wtStd = 2 ∧ weightGap2 wtStd = 2 ∧ weightSum wtStd = 0 := by decide

/-- Exact simple-root gaps and central weight sum of `wtAsym = (3, 1, -2)`. -/
theorem ground_gaps_wtAsym :
    weightGap1 wtAsym = 2 ∧ weightGap2 wtAsym = 3 ∧ weightSum wtAsym = 2 := by decide

/-- Contragredient top coordinate and central weight sum of `wtShift = (3, 1, -1)`. -/
theorem ground_dual_wtShift : dualWeight wtShift 0 = 1 ∧ weightSum wtShift = 3 := by decide

/-- Simple-root gaps of the degenerate weight triple `wtDeg = (2, 2, -2)`. -/
theorem ground_gaps_wtDeg : weightGap1 wtDeg = 0 ∧ weightGap2 wtDeg = 4 := by decide

/-- Central weight sum and contragredient top coordinate of `wtDeg = (2, 2, -2)`. -/
theorem ground_sum_wtDeg : weightSum wtDeg = 2 ∧ dualWeight wtDeg 0 = 2 := by decide

/-- Closed verification that `satakeDiag` over $\mathbb{Q}$ satisfies `IsSatakeDual`. -/
theorem ground_diag_dual : IsSatakeDual (RingHom.id ℚ) satakeDiag := by
  have hs0 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
  have hs1 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 := by decide
  have hs2 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have hd : ∀ i : Fin 3, (![2, 1, (2 : ℚ)⁻¹] : Fin 3 → ℚ) i ≠ 0 := by
    intro i
    fin_cases i
    · norm_num
    · norm_num
    · norm_num
  dsimp [satakeDiag]
  refine satake_perm_diag (RingHom.id ℚ) hd (Equiv.swap 0 2) fun i ↦ ?_
  fin_cases i
  · change ((2 : ℚ))⁻¹ = ![2, 1, (2 : ℚ)⁻¹] ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0)
    rw [hs0]
    rfl
  · change ((1 : ℚ))⁻¹ = ![2, 1, (2 : ℚ)⁻¹] ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1)
    rw [hs1]
    norm_num
  · change (((2 : ℚ)⁻¹))⁻¹ = ![2, 1, (2 : ℚ)⁻¹] ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2)
    rw [hs2]
    norm_num

/-- Closed verification that the companion matrix `satakeComp` satisfies `IsSatakeDual`. -/
theorem ground_comp_dual : IsSatakeDual (RingHom.id ℚ) satakeComp := by
  have hdet : satakeComp.det = 1 := by
    rw [Matrix.det_fin_three]
    dsimp [satakeComp]
    norm_num
  refine ⟨hdet ▸ isUnit_one, ?_⟩
  let invComp : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![2, 1, 0], ![-2, 0, 1], ![1, 0, 0]]
  have hinv_eq : satakeComp⁻¹ = invComp := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i
    · fin_cases j
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [invComp, satakeComp, Matrix.mul_apply, Fin.sum_univ_three]
  have hdual_eq :
      satakeDual (RingHom.id ℚ) satakeComp =
        Matrix.of ![![2, -2, 1], ![1, 0, 0], ![0, 1, 0]] := by
    dsimp [satakeDual]
    rw [hinv_eq]
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
      · rfl
  rw [hdual_eq, charpoly_fin3_explicit, charpoly_fin3_explicit, hdet, Matrix.det_fin_three,
    Matrix.trace, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_three,
    Matrix.trace, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_three,
    Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
  dsimp [satakeComp, Matrix.diag]
  norm_num

/-- Closed verification that `satakeMod5` and `satakeMod7` satisfy `IsSatakeDual`. -/
theorem ground_mod_dual :
    IsSatakeDual (RingHom.id (ZMod 5)) satakeMod5 ∧
      IsSatakeDual (RingHom.id (ZMod 7)) satakeMod7 := by
  constructor
  · have hd5 : satakeMod5.det = 1 := by decide
    have hinv5 : satakeDual (RingHom.id (ZMod 5)) satakeMod5 = Matrix.diagonal ![3, 1, 2] := by
      have hi : satakeMod5⁻¹ = Matrix.diagonal ![3, 1, 2] := Matrix.inv_eq_left_inv (by decide)
      dsimp [satakeDual]
      rw [hi, Matrix.diagonal_transpose]
      ext i j
      simp
    refine ⟨hd5 ▸ isUnit_one, ?_⟩
    rw [hinv5]
    dsimp [satakeMod5]
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal,
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hd7 : satakeMod7.det = 1 := by decide
    have hinv7 : satakeDual (RingHom.id (ZMod 7)) satakeMod7 = Matrix.diagonal ![4, 1, 2] := by
      have hi : satakeMod7⁻¹ = Matrix.diagonal ![4, 1, 2] := Matrix.inv_eq_left_inv (by decide)
      dsimp [satakeDual]
      rw [hi, Matrix.diagonal_transpose]
      ext i j
      simp
    refine ⟨hd7 ▸ isUnit_one, ?_⟩
    rw [hinv7]
    dsimp [satakeMod7]
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal,
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Explicit trace and determinant of `satakeDual (RingHom.id ℚ) satakeDiag`. -/
theorem ground_dual_diag_val :
    (satakeDual (RingHom.id ℚ) satakeDiag).trace = 7 / 2 ∧
      (satakeDual (RingHom.id ℚ) satakeDiag).det = 1 := by
  have hd := ground_diag_dual
  have htr : satakeDiag.trace = 7 / 2 := by
    dsimp [satakeDiag]
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply]
    norm_num
  have hdet : satakeDiag.det = 1 := by
    dsimp [satakeDiag]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  refine ⟨(satake_dual_traces hd).1.trans htr, ?_⟩
  rw [(det_satakeDual (RingHom.id ℚ) hd.1).1]
  simp [hdet]

/-- Explicit trace and determinant of `satakeDual (RingHom.id ℚ) satakeComp`. -/
theorem ground_dual_comp_val :
    (satakeDual (RingHom.id ℚ) satakeComp).trace = 2 ∧
      (satakeDual (RingHom.id ℚ) satakeComp).det = 1 := by
  have hc := ground_comp_dual
  have htr : satakeComp.trace = 2 := by
    dsimp [satakeComp]
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply]
  have hdet : satakeComp.det = 1 := by
    rw [Matrix.det_fin_three]
    dsimp [satakeComp]
    norm_num
  refine ⟨(satake_dual_traces hc).1.trans htr, ?_⟩
  rw [(det_satakeDual (RingHom.id ℚ) hc.1).1]
  simp [hdet]

/-- Quadratic Frobenius base-change traces of `satakeDiag` and `satakeComp` over $\mathbb{Q}$. -/
theorem ground_frob_rat :
    (frobPow 2 satakeDiag).trace = 21 / 4 ∧ (frobPow 2 satakeComp).trace = 0 := by
  constructor
  · dsimp [frobPow, satakeDiag]
    rw [Matrix.diagonal_pow, Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply]
    norm_num
  · rw [trace_frobPow_two, charpoly_coeff_one, Matrix.adjugate_fin_three]
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_three]
    dsimp [satakeComp, Matrix.diag]
    norm_num

/-- Quadratic Frobenius trace and twisted determinant of `satakeMod5` over $\mathbb{F}_5$. -/
theorem ground_frob_mod5 :
    (frobPow 2 satakeMod5).trace = 4 ∧ (twistMat (2 : ZMod 5) satakeMod5).det = 3 := by
  constructor
  · decide
  · rw [(twistMat_det_trace (2 : ZMod 5) satakeMod5).1]
    dsimp [satakeMod5]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    decide

/-- Cubic Frobenius trace and twisted determinant of `satakeMod7` over $\mathbb{F}_7$. -/
theorem ground_frob_mod7 :
    (frobPow 3 satakeMod7).trace = 3 ∧ (twistMat (3 : ZMod 7) satakeMod7).det = 6 := by
  constructor
  · decide
  · rw [(twistMat_det_trace (3 : ZMod 7) satakeMod7).1]
    dsimp [satakeMod7]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    decide

/-- Scalar unit action of $(\mathbb{Z}/5\mathbb{Z})^\times$ on `satakeMod5` is twist-free. -/
theorem ground_free_mod5 : IsTwistFree (ZMod 5)ˣ satakeMod5 := fun _ hu ↦ by
  simpa [satakeMod5, Units.smul_def] using congr_fun (congr_fun hu 1) 1

/-- Scalar unit action of $(\mathbb{Z}/7\mathbb{Z})^\times$ on `satakeMod7` is twist-free. -/
theorem ground_free_mod7 : IsTwistFree (ZMod 7)ˣ satakeMod7 := fun _ hu ↦ by
  simpa [satakeMod7, Units.smul_def] using congr_fun (congr_fun hu 1) 1

/-- Exact size $4$ of the unit scalar twist orbit of `satakeMod5` over $\mathbb{F}_5$. -/
theorem ground_orbit_mod5 : (twistOrbit (ZMod 5)ˣ satakeMod5).card = 4 := by decide

/-- Exact size $6$ of the unit scalar twist orbit of `satakeMod7` over $\mathbb{F}_7$. -/
theorem ground_orbit_mod7 : (twistOrbit (ZMod 7)ˣ satakeMod7).card = 6 := by decide

/-- Order-$3$ and even-parity verification for `permCycle3` in $\mathfrak{S}_3$. -/
theorem ground_cycle3_ord : permCycle3 ^ 3 = 1 ∧ Equiv.Perm.sign permCycle3 = 1 := by decide

/-- Explicit coordinate action of `permCycle3` (`0 ↦ 1 ↦ 2 ↦ 0`) on `Fin 3`. -/
theorem ground_cycle3_eval :
    permCycle3 0 = 1 ∧ permCycle3 1 = 2 ∧ permCycle3 2 = 0 := by decide

/-- Determinant and trace of the rational monomial matrix `monomialMat ![1, 2, 3]`. -/
theorem ground_monom_rat :
    (monomialMat (![1, 2, 3] : Fin 3 → ℚ)).det = 6 ∧
      (monomialMat (![1, 2, 3] : Fin 3 → ℚ)).trace = 0 := by
  have h := monomial_det_trace (![1, 2, 3] : Fin 3 → ℚ)
  refine ⟨?_, h.2⟩
  rw [h.1]
  norm_num

/-- Cubic Frobenius power of `monomialMat ![1, 1, 1]` over $\mathbb{F}_7$ equals $I_3$. -/
theorem ground_monom_mod7 :
    frobPow 3 (monomialMat (![1, 1, 1] : Fin 3 → ZMod 7)) = 1 := by decide

/-- Prime-index-$5$ step in $C_5 \times \mathfrak{S}_3$ linearly disjoint from $\mathfrak{S}_3$. -/
theorem ground_disj_step5 :
    IsPrimeStep
        (MonoidHom.fst (Multiplicative (ZMod 5)) (Equiv.Perm (Fin 3))).ker ⊤ ∧
      IsDisjointHom
        (MonoidHom.fst (Multiplicative (ZMod 5)) (Equiv.Perm (Fin 3))).ker
        (MonoidHom.snd (Multiplicative (ZMod 5)) (Equiv.Perm (Fin 3))) := by
  let fst5 := MonoidHom.fst (Multiplicative (ZMod 5)) (Equiv.Perm (Fin 3))
  have hsurj_fst : Function.Surjective fst5 := fun a ↦ ⟨(a, 1), rfl⟩
  have hidx_ker : fst5.ker.index = 5 := by
    have h1 : fst5.ker = (⊥ : Subgroup (Multiplicative (ZMod 5))).comap fst5 := rfl
    rw [h1, Subgroup.index_comap_of_surjective _ hsurj_fst]
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine ⟨⟨le_top, inferInstance, ?_⟩, fun σ ↦ ⟨⟨(1, σ), rfl⟩, rfl⟩⟩
  have heq : (fst5.ker.subgroupOf ⊤).index = fst5.ker.index :=
    Subgroup.index_comap_of_surjective fst5.ker fun x ↦ ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
  rw [heq, hidx_ker]
  decide

/-- Cubic step in $C_3 \times \mathfrak{S}_3$ stays linearly disjoint from $\mathfrak{S}_3$. -/
theorem ground_disj_step3 :
    IsPrimeStep
        (MonoidHom.fst (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))).ker ⊤ ∧
      IsDisjointHom
        (MonoidHom.fst (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))).ker
        (MonoidHom.snd (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))) := by
  let fst3 := MonoidHom.fst (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))
  have hsurj_fst : Function.Surjective fst3 := fun a ↦ ⟨(a, 1), rfl⟩
  have hidx_ker : fst3.ker.index = 3 := by
    have h1 : fst3.ker = (⊥ : Subgroup (Multiplicative (ZMod 3))).comap fst3 := rfl
    rw [h1, Subgroup.index_comap_of_surjective _ hsurj_fst]
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine ⟨⟨le_top, inferInstance, ?_⟩, fun σ ↦ ⟨⟨(1, σ), rfl⟩, rfl⟩⟩
  have heq : (fst3.ker.subgroupOf ⊤).index = fst3.ker.index :=
    Subgroup.index_comap_of_surjective fst3.ker fun x ↦ ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
  rw [heq, hidx_ker]
  decide

/-- Sharpness of residual irreducibility at $p = 3$ via cubic monomial self-twist mod $7$. -/
theorem sharp_cubic_monomial :
    (4 : ZMod 7) ≠ 1 ∧
      Matrix.diagonal (![1, 2, 4] : Fin 3 → ZMod 7) *
          monomialMat (![1, 1, 1] : Fin 3 → ZMod 7) *
          (Matrix.diagonal (![1, 2, 4] : Fin 3 → ZMod 7))⁻¹ =
        twistMat (4 : ZMod 7) (monomialMat (![1, 1, 1] : Fin 3 → ZMod 7)) ∧
      frobPow 3 (monomialMat (![1, 1, 1] : Fin 3 → ZMod 7)) = 1 := by
  refine ⟨by decide, ?_, ground_monom_mod7⟩
  have hω : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h4 : (2 : ZMod 7) ^ 2 = 4 := by decide
  have hinter := (monomial_self_twist (![1, 1, 1] : Fin 3 → ZMod 7) hω).1
  rw [h4] at hinter
  have hD_unit : IsUnit (Matrix.diagonal (![1, 2, 4] : Fin 3 → ZMod 7)).det := by
    have hd : (Matrix.diagonal (![1, 2, 4] : Fin 3 → ZMod 7)).det = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      decide
    exact hd ▸ isUnit_one
  rw [hinter, mul_assoc, Matrix.mul_nonsing_inv _ hD_unit, mul_one]

/-- Sharpness of linear disjointness on $A_3 = \ker(\mathrm{sign})$ in $\mathfrak{S}_3$. -/
theorem sharp_non_disjoint :
    IsPrimeStep Equiv.Perm.sign.ker (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧
      ¬ IsDisjointHom Equiv.Perm.sign.ker (MonoidHom.id (Equiv.Perm (Fin 3))) := by
  have hsurj_sign : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide⟩
  have hidx : (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker.index = 2 := by
    have h1 :
        (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker =
          (⊥ : Subgroup ℤˣ).comap Equiv.Perm.sign := rfl
    rw [h1, Subgroup.index_comap_of_surjective _ hsurj_sign, Subgroup.index_bot]
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨⟨le_top, inferInstance, ?_⟩, fun hdisj ↦ ?_⟩
  · have heq :
        ((Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker.subgroupOf ⊤).index =
          (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker.index :=
      Subgroup.index_comap_of_surjective _ fun x ↦ ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
    rw [heq, hidx]
    decide
  · obtain ⟨k, hk⟩ := hdisj (Equiv.swap 0 1)
    have hmem : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ Equiv.Perm.sign.ker :=
      (hk : k.1 = Equiv.swap 0 1) ▸ k.2
    rw [MonoidHom.mem_ker] at hmem
    have hne : Equiv.Perm.sign (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = -1 := by decide
    rw [hne] at hmem
    exact absurd hmem (by decide)

/-- Sharpness of `IsDisjointHom` in `disjoint_kills_twist` on $\mathfrak{S}_3$ over $A_3$. -/
theorem sharp_nondisj_twist :
    (∀ k ∈ Equiv.Perm.sign.ker,
        (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) k = 1) ∧
      (∀ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
            (if σ ∈ Equiv.Perm.sign.ker then (2 : ℤ) else 0) =
          if σ ∈ Equiv.Perm.sign.ker then (2 : ℤ) else 0) ∧
      (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ≠ 1 := by
  refine ⟨fun _ hk ↦ MonoidHom.mem_ker.mp hk, fun σ ↦ ?_, fun h1 ↦ ?_⟩
  · by_cases hσ : σ ∈ Equiv.Perm.sign.ker
    · have hs1 : Equiv.Perm.sign σ = 1 := MonoidHom.mem_ker.mp hσ
      simp [hσ, hs1]
    · simp [hσ]
  · have hsw : Equiv.Perm.sign (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1 := by
      rw [h1]
      rfl
    have hne : Equiv.Perm.sign (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = -1 := by decide
    rw [hne] at hsw
    exact absurd hsw (by decide)

/-- Sharpness of both root-gap inequalities in `IsRegWeight` on `wtDeg = (2, 2, -2)`. -/
theorem sharp_deg_weight :
    wtDeg 2 < wtDeg 0 ∧ 0 < weightGap2 wtDeg ∧ ¬ IsRegWeight wtDeg := by
  refine ⟨by decide, by decide, ?_⟩
  unfold IsRegWeight
  decide

/-- Even-rank versus odd-rank quadratic twist-determinant and shift-parity contrast. -/
theorem sharp_even_odd_det :
    (Matrix.diagonal (fun _ : Fin 2 ↦ (-1 : ℚ)) * (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = 1 ∧
      (twistMat (-1 : ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)).det = -1 ∧
      ¬ ∃ a : Fin 3 → ℤ, IsShiftDual (-1) a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  · rw [(twistMat_det_trace (-1 : ℚ) 1).1, Matrix.det_one]
    norm_num
  · rintro ⟨a, ha⟩
    obtain ⟨_, k, hk⟩ := shift_dual_even ha
    omega

end NumberTheory.Automorphic.CyclicCmDescent3
