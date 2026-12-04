/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

/-!
# Local Euler Factors, Reversed Eichler–Shimura Polynomials & Unramified Semisimple Rigidity

Canonical textbook local $L$-factor, reversed characteristic-polynomial, functional-equation,
inertial-invariant, and local unramified semisimple rigidity package for cohomological Galois
representations arising from unitary PEL Shimura varieties, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SeedEulerFactors.eulerPoly`: local Euler factor polynomial
  `det (1 - X • M)` of a square matrix `M` over any commutative ring `R`.
* `PaperLib.SeedEulerFactors.eichlerShimuraEulerPoly`: canonical reversed degree-`a`
  Eichler–Shimura local Euler polynomial
  `∑_{j = 0}^a (-1)^j q^{j(j-1)/2} t_j X^j`.
* `PaperLib.SeedEulerFactors.fixedSubmodule`,
  `PaperLib.SeedEulerFactors.inertialInvariants`,
  `PaperLib.SeedEulerFactors.localRamificationDrop`: subgroup-invariant subspace `V^H`,
  inertial-invariant subspace `V^{I_A}`, and local conductor ramification drop
  `dim V - dim V^{I_A}`.

## Main results

* **Section 1 (Reversed characteristic polynomials & Eichler–Shimura Euler factors)**:
  * `eulerPoly_eq_reflect_charpoly`, `eulerPoly_eq_reverse_charpoly`, `reflect_eulerPoly`,
    `natDegree_eulerPoly_le`, `coeff_eulerPoly_zero`, `eval_eulerPoly_zero`,
    `coeff_eulerPoly_one`, `coeff_eulerPoly_card`, `eulerPoly_map`, `eulerPoly_conj`,
    `eulerPoly_conjGLRep`, `eulerPoly_diagonal`, `eulerPoly_eval_inv_eq`,
    `isRoot_eulerPoly_inv_iff`, `eulerPoly_eq_prod_roots_of_isAlgClosed`.
  * `coeff_eichlerShimuraEulerPoly`, `coeff_eichlerShimuraEulerPoly_zero`,
    `eval_eichlerShimuraEulerPoly_zero`, `natDegree_eichlerShimuraEulerPoly_le`,
    `map_eichlerShimuraEulerPoly`, `reflect_eichlerShimuraHeckePoly_eq_eulerPoly`,
    `reverse_eichlerShimuraHeckePoly_eq_eulerPoly`, `reflect_eichlerShimuraEulerPoly`,
    `eval_eichlerShimuraEulerPoly_eq_heckePolyEval`, `eichlerShimuraEulerPoly_eq_prod_one_sub`,
    `eulerPoly_eq_eichlerShimuraEulerPoly_iff`,
    `eulerPoly_eq_map_eichlerShimuraEulerPoly_of_charpoly_eq`,
    `card_eq_and_eulerPoly_eq_of_localGlobalSeedCompat`.
* **Section 2 (Direct sums, character & cyclotomic Tate twists, and conjugate-self-dual
  functional equations)**:
  * `eulerPoly_fromBlocks_zero₂₁`, `eulerPoly_directSumRep`.
  * `eulerPoly_smul`, `eulerPoly_twistRep`, `eulerPoly_twistByChar`,
    `eichlerShimuraEulerPoly_comp_C_mul_X`, `eulerPoly_twistRep_eichlerShimura`,
    `eulerPoly_cyclotomicTwist_neg`, `eulerPoly_cyclotomicTwist_pos`,
    `eulerPoly_cyclotomicTwist_neg_eichlerShimura`.
  * `eulerPoly_dualRep`, `eulerPoly_conjRep_of_isConjugateSelfDual`,
    `eval_eulerPoly_conjRep_functionalEq`, `eichlerShimuraEulerPoly_dual_functionalEq`,
    `eulerPoly_conjRep_eichlerShimura_of_isConjugateSelfDual`,
    `eulerPoly_conjRep_map_eichlerShimura_of_isConjugateSelfDual`.
* **Section 3 (Inertial invariants, local conductors, Frobenius-lift independence, unramified
  semisimple rigidity & concrete non-vacuity witness)**:
  * `mem_fixedSubmodule_iff`, `mem_inertialInvariants_iff`, `fixedSubmodule_eq_top_iff`,
    `inertialInvariants_eq_top_iff_unramified`, `localRamificationDrop_eq_zero_iff_unramified`,
    `inertialInvariants_eq_top_of_isGoodAt`, `apply_eq_of_isFrob_of_unramified`,
    `eulerPoly_eq_of_isFrob_of_unramified`, `eulerPoly_eq_of_isFrob_of_isGoodAt`,
    `inertialInvariants_and_satake_inv_roots_of_localGlobalSeedCompat`,
    `inertialInvariants_and_eulerPoly_of_heckeTower_safe`.
  * `unramified_semisimple_iso_iff_eulerPoly_eq`,
    `unramified_semisimple_continuous_iso_iff_eulerPoly_eq`.
  (A private rank-`2` polarized unramified witness over `ℂ` at `q = 5` is verified internally.)

## Relation to the literature

Serre (1968), *Abelian $\ell$-Adic Representations and Elliptic Curves*; Deligne (1971),
*Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki 355; Tate (1979), *Number
theoretic background*, PSPM 33; Kottwitz (1992), *Points on some Shimura varieties over finite
fields*, JAMS 5; Wedhorn (2000), *Congruence relations on some Shimura varieties*, Crelle 524;
Harris–Taylor (2001), *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of Math.
Studies 151; Clozel–Harris–Taylor (2008), IHES 108; Bellaïche–Chenevier (2009), Astérisque 324;
Shin (2011), Ann. of Math. 173; Caraiani (2012), Duke Math. J. 161.
-/

open scoped Matrix Polynomial Topology

public section

noncomputable section

namespace PaperLib.SeedEulerFactors

open GaloisLatticeReduction

/-! ## Section 1: Local Euler Polynomials & Reversed Eichler–Shimura Polynomials -/

section EulerPolynomials

/-- The local Euler factor polynomial `det (1 - X • M)` of a square matrix `M` over a commutative
ring `R`. -/
@[expose]
def eulerPoly {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N] (M : Matrix N N R) :
    Polynomial R :=
  ((1 : Matrix N N (Polynomial R)) - (Polynomial.X : Polynomial R) • M.map Polynomial.C).det

/-- Involution property of `Polynomial.revAt n`. -/
private lemma revAt_revAt (n k : ℕ) : Polynomial.revAt n (Polynomial.revAt n k) = k := by
  by_cases hk : k ≤ n
  · rw [Polynomial.revAt_le hk, Polynomial.revAt_le (Nat.sub_le n k), Nat.sub_sub_self hk]
  · have hlt : n < k := lt_of_not_ge hk
    rw [Polynomial.revAt_eq_self_of_lt hlt, Polynomial.revAt_eq_self_of_lt hlt]

/-- Degree-`1` reflection of `X - C c` is `1 - C c * X`. -/
private lemma reflect_one_X_sub_C {R : Type*} [Ring R] (c : R) :
    Polynomial.reflect 1 (Polynomial.X - Polynomial.C c) =
      1 - Polynomial.C c * Polynomial.X := by
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_sub, Polynomial.coeff_sub]
  rcases k with _ | _ | k
  · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]
    simp [Polynomial.coeff_X]
  · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 2)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Unconditional additivity of `Polynomial.reflect n`. -/
private lemma reflect_add_uncond {R : Type*} [Semiring R] (n : ℕ) (p q : Polynomial R) :
    Polynomial.reflect n (p + q) = Polynomial.reflect n p + Polynomial.reflect n q := by
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_reflect, Polynomial.coeff_reflect]

/-- Unconditional preservation of `ℤˣ`-scalar multiples by `Polynomial.reflect n`. -/
private lemma reflect_units_zsmul {R : Type*} [Ring R] (n : ℕ) (u : ℤˣ) (p : Polynomial R) :
    Polynomial.reflect n (u • p) = u • Polynomial.reflect n p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · ext k
    rw [Polynomial.coeff_reflect, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul, neg_one_zsmul, Polynomial.coeff_neg, Polynomial.coeff_neg,
      Polynomial.coeff_reflect]

/-- Unconditional preservation of finite sums by `Polynomial.reflect n`. -/
private lemma reflect_finset_sum {R ι : Type*} [Semiring R] (n : ℕ) (s : Finset ι)
    (f : ι → Polynomial R) :
    Polynomial.reflect n (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add_uncond, ih]

/-- Reflection of a finite product of polynomials of degree `≤ 1`. -/
private lemma reflect_finset_prod_deg_le_one {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (hdeg : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    Polynomial.reflect s.card (∏ i ∈ s, f i) = ∏ i ∈ s, Polynomial.reflect 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdeg_s : ∀ i ∈ s, (f i).natDegree ≤ 1 := fun i hi ↦
      hdeg i (Finset.mem_insert_of_mem hi)
    have hprod_deg : (∏ i ∈ s, f i).natDegree ≤ s.card := by
      calc (∏ i ∈ s, f i).natDegree
          ≤ ∑ i ∈ s, (f i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi ↦ hdeg_s i hi
        _ = s.card := by simp
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      add_comm, Polynomial.reflect_mul (f a) (∏ i ∈ s, f i)
        (hdeg a (Finset.mem_insert_self a s)) hprod_deg, ih hdeg_s]

/-- Degree-`1` reflection of an entry of `Matrix.charmatrix M` yields the corresponding entry of
`1 - X • M.map C`. -/
private lemma reflect_one_charmatrix_entry {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) (i j : N) :
    Polynomial.reflect 1 (Matrix.charmatrix M i j) =
      ((1 : Matrix N N (Polynomial R)) -
        (Polynomial.X : Polynomial R) • M.map Polynomial.C) i j := by
  by_cases hij : i = j
  · subst hij
    have hcm : Matrix.charmatrix M i i = Polynomial.X - Polynomial.C (M i i) := by
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    have hrhs :
        ((1 : Matrix N N (Polynomial R)) -
            (Polynomial.X : Polynomial R) • M.map Polynomial.C) i i =
          1 - Polynomial.C (M i i) * Polynomial.X := by
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      ring
    rw [hcm, hrhs, reflect_one_X_sub_C]
  · have hcm : Matrix.charmatrix M i j = -Polynomial.C (M i j) := by
      simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    have hrhs :
        ((1 : Matrix N N (Polynomial R)) -
            (Polynomial.X : Polynomial R) • M.map Polynomial.C) i j =
          -(Polynomial.C (M i j) * Polynomial.X) := by
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      ring
    rw [hcm, hrhs]
    ext k
    rw [Polynomial.coeff_reflect, Polynomial.coeff_neg, Polynomial.coeff_neg]
    rcases k with _ | _ | k
    · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]
      simp
    · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]
      simp
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 2)]
      simp

/-- Every entry of `Matrix.charmatrix M` has natural degree at most `1`. -/
private lemma natDegree_charmatrix_entry_le_one {R N : Type*} [CommRing R] [Fintype N]
    [DecidableEq N] (M : Matrix N N R) (i j : N) :
    (Matrix.charmatrix M i j).natDegree ≤ 1 := by
  by_cases hij : i = j
  · subst hij
    have hcm : Matrix.charmatrix M i i = Polynomial.X - Polynomial.C (M i i) := by
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    rw [hcm]
    exact Polynomial.natDegree_X_sub_C_le (M i i)
  · have hcm : Matrix.charmatrix M i j = -Polynomial.C (M i j) := by
      simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    rw [hcm, Polynomial.natDegree_neg, Polynomial.natDegree_C]
    exact Nat.zero_le 1

/-- **Reversed Characteristic Polynomial Identity**: over any commutative ring `R`, the local Euler
polynomial `eulerPoly M = det (1 - X • M)` equals the degree-`card N` reflection of
`M.charpoly`. -/
theorem eulerPoly_eq_reflect_charpoly {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    eulerPoly M = Polynomial.reflect (Fintype.card N) M.charpoly := by
  rw [eulerPoly, Matrix.charpoly, Matrix.det_apply, Matrix.det_apply, reflect_finset_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [reflect_units_zsmul]
  congr 1
  have hcard : (Finset.univ : Finset N).card = Fintype.card N := Finset.card_univ
  rw [← hcard, reflect_finset_prod_deg_le_one Finset.univ
      (fun i ↦ Matrix.charmatrix M (σ i) i)
      (fun i _ ↦ natDegree_charmatrix_entry_le_one M (σ i) i)]
  exact Finset.prod_congr rfl fun i _ ↦ (reflect_one_charmatrix_entry M (σ i) i).symm

/-- Over any commutative ring `R`, `eulerPoly M` equals `M.charpoly.reverse`. -/
theorem eulerPoly_eq_reverse_charpoly {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    eulerPoly M = M.charpoly.reverse := by
  nontriviality R
  rw [eulerPoly_eq_reflect_charpoly, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim]

/-- Reflecting `eulerPoly M` in degree `Fintype.card N` recovers `M.charpoly` over any commutative
ring `R`. -/
theorem reflect_eulerPoly {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    Polynomial.reflect (Fintype.card N) (eulerPoly M) = M.charpoly := by
  rw [eulerPoly_eq_reflect_charpoly]
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_reflect, revAt_revAt]

/-- The natural degree of `eulerPoly M` is at most `Fintype.card N`. -/
lemma natDegree_eulerPoly_le {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    (eulerPoly M).natDegree ≤ Fintype.card N := by
  nontriviality R
  rw [eulerPoly_eq_reflect_charpoly]
  calc (Polynomial.reflect (Fintype.card N) M.charpoly).natDegree
      ≤ max (Fintype.card N) M.charpoly.natDegree := Polynomial.natDegree_reflect_le
    _ = Fintype.card N := by rw [Matrix.charpoly_natDegree_eq_dim, max_self]

/-- The constant term of `eulerPoly M` is `1`. -/
@[simp]
lemma coeff_eulerPoly_zero {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    (eulerPoly M).coeff 0 = 1 := by
  nontriviality R
  rw [eulerPoly_eq_reflect_charpoly, Polynomial.coeff_reflect, Polynomial.revAt_zero,
    ← Matrix.charpoly_natDegree_eq_dim M]
  exact M.charpoly_monic.leadingCoeff

/-- Evaluating `eulerPoly M` at `0` yields `1`. -/
@[simp]
lemma eval_eulerPoly_zero {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    (eulerPoly M).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_eulerPoly_zero]

/-- The linear coefficient of `eulerPoly M` is `-M.trace`. -/
lemma coeff_eulerPoly_one {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    (eulerPoly M).coeff 1 = -M.trace := by
  nontriviality R
  rcases isEmpty_or_nonempty N with hEmpty | hNonempty
  · have hdeg : (eulerPoly M).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_eulerPoly_le M).trans_eq Fintype.card_eq_zero)
    have htr : M.trace = 0 := by simp [Matrix.trace]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (eulerPoly M).natDegree < 1),
      htr, neg_zero]
  · have hpos : 1 ≤ Fintype.card N := Fintype.card_pos
    rw [eulerPoly_eq_reflect_charpoly, Polynomial.coeff_reflect, Polynomial.revAt_le hpos,
      Matrix.trace_eq_neg_charpoly_coeff, neg_neg]

/-- The degree-`card N` coefficient of `eulerPoly M` is `(-1)^(card N) * M.det`. -/
lemma coeff_eulerPoly_card {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (M : Matrix N N R) :
    (eulerPoly M).coeff (Fintype.card N) = (-1 : R) ^ Fintype.card N * M.det := by
  rw [eulerPoly_eq_reflect_charpoly, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl,
    Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff]
  have hsign : (-1 : R) ^ Fintype.card N * (-1 : R) ^ Fintype.card N = 1 := by
    rw [← mul_pow]; simp
  calc M.charpoly.coeff 0
      = ((-1 : R) ^ Fintype.card N * (-1 : R) ^ Fintype.card N) * M.charpoly.coeff 0 := by
          rw [hsign, one_mul]
    _ = (-1 : R) ^ Fintype.card N * ((-1 : R) ^ Fintype.card N * M.charpoly.coeff 0) := by
          ring

/-- Functoriality of `eulerPoly` under any ring homomorphism `φ : R →+* S`. -/
theorem eulerPoly_map {R S N : Type*} [CommRing R] [CommRing S] [Fintype N] [DecidableEq N]
    (φ : R →+* S) (M : Matrix N N R) :
    (eulerPoly M).map φ = eulerPoly (M.map φ) := by
  rw [eulerPoly, eulerPoly]
  change (Polynomial.mapRingHom φ)
      (((1 : Matrix N N (Polynomial R)) -
        (Polynomial.X : Polynomial R) • M.map Polynomial.C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Conjugation (similarity) invariance of `eulerPoly`. -/
theorem eulerPoly_conj {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (P : GL N R) (M : Matrix N N R) :
    eulerPoly ((P : Matrix N N R) * M * ((P⁻¹ : GL N R) : Matrix N N R)) = eulerPoly M := by
  rw [eulerPoly_eq_reflect_charpoly, eulerPoly_eq_reflect_charpoly, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Invariance of `eulerPoly` under `GaloisLatticeReduction.conjGLRep`. -/
theorem eulerPoly_conjGLRep {R G N : Type*} [CommRing R] [Group G] [Fintype N] [DecidableEq N]
    (P : GL N R) (ρ : G →* GL N R) (g : G) :
    eulerPoly (conjGLRep P ρ g : Matrix N N R) = eulerPoly (ρ g : Matrix N N R) := by
  rw [eulerPoly_eq_reflect_charpoly, eulerPoly_eq_reflect_charpoly, charpoly_conjGLRep]

/-- Local Euler polynomial of a diagonal matrix `Matrix.diagonal α`. -/
theorem eulerPoly_diagonal {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N] (α : N → R) :
    eulerPoly (Matrix.diagonal α) = ∏ i : N, (1 - Polynomial.C (α i) * Polynomial.X) := by
  rw [eulerPoly]
  have hmat :
      (1 : Matrix N N (Polynomial R)) -
          (Polynomial.X : Polynomial R) • (Matrix.diagonal α).map Polynomial.C =
        Matrix.diagonal fun i : N ↦ 1 - Polynomial.C (α i) * Polynomial.X := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      ring
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

/-- **Reciprocal evaluation identity**: over any field `K` and for `x ≠ 0`,
`x ^ card N * (eulerPoly M).eval x⁻¹ = M.charpoly.eval x`. -/
theorem eulerPoly_eval_inv_eq {K N : Type*} [Field K] [Fintype N] [DecidableEq N]
    (M : Matrix N N K) {x : K} (hx : x ≠ 0) :
    x ^ Fintype.card N * (eulerPoly M).eval x⁻¹ = M.charpoly.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerPoly_le M)),
    Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (le_of_eq (Matrix.charpoly_natDegree_eq_dim M))),
    Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ Fintype.card N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show Fintype.card N + 1 - 1 - k = Fintype.card N - k by omega,
    eulerPoly_eq_reflect_charpoly, Polynomial.coeff_reflect,
    Polynomial.revAt_le (Nat.sub_le (Fintype.card N) k), Nat.sub_sub_self hkle, inv_pow]
  have hpow : x ^ Fintype.card N * (x ^ (Fintype.card N - k))⁻¹ = x ^ k := by
    rw [← pow_sub₀ x hx (Nat.sub_le (Fintype.card N) k), Nat.sub_sub_self hkle]
  calc x ^ Fintype.card N * (M.charpoly.coeff k * (x ^ (Fintype.card N - k))⁻¹)
      = M.charpoly.coeff k * (x ^ Fintype.card N * (x ^ (Fintype.card N - k))⁻¹) := by ring
    _ = M.charpoly.coeff k * x ^ k := by rw [hpow]

/-- **Reciprocal root characterization**: over any field `K` and for `x ≠ 0`, `x⁻¹` is a root of
`eulerPoly M` if and only if `x` is a root (eigenvalue) of `M.charpoly`. -/
theorem isRoot_eulerPoly_inv_iff {K N : Type*} [Field K] [Fintype N] [DecidableEq N]
    (M : Matrix N N K) {x : K} (hx : x ≠ 0) :
    (eulerPoly M).IsRoot x⁻¹ ↔ M.charpoly.IsRoot x := by
  simp only [Polynomial.IsRoot.def]
  rw [← eulerPoly_eval_inv_eq M hx]
  exact ⟨fun h ↦ by rw [h, mul_zero],
    fun h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)⟩

/-- Over an algebraically closed field `K`, `eulerPoly M` factors over the roots of `M.charpoly`
(counted with multiplicity) as `∏_{α ∈ roots(charpoly M)} (1 - α X)`. -/
theorem eulerPoly_eq_prod_roots_of_isAlgClosed {K N : Type*} [Field K] [IsAlgClosed K]
    [Fintype N] [DecidableEq N] (M : Matrix N N K) :
    eulerPoly M =
      (M.charpoly.roots.map fun α : K ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
  have hfac : M.charpoly =
      (M.charpoly.roots.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod := by
    simpa [M.charpoly_monic.leadingCoeff] using
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := M.charpoly))).symm
  have hcard : M.charpoly.roots.card = Fintype.card N := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  have hdeg_multiset (s : Multiset K) :
      (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod.natDegree ≤ s.card := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      calc ((Polynomial.X - Polynomial.C a) *
              (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod).natDegree
          ≤ (Polynomial.X - Polynomial.C a).natDegree +
              (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + s.card := Nat.add_le_add (Polynomial.natDegree_X_sub_C_le a) ih
        _ = s.card + 1 := Nat.add_comm 1 s.card
  have href_multiset (s : Multiset K) :
      Polynomial.reflect s.card (s.map fun α : K ↦ Polynomial.X - Polynomial.C α).prod =
        (s.map fun α : K ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.prod_cons, add_comm,
        Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_sub_C_le a) (hdeg_multiset s),
        reflect_one_X_sub_C, ih]
  rw [eulerPoly_eq_reflect_charpoly, ← hcard]
  conv_lhs => arg 2; rw [hfac]
  exact href_multiset M.charpoly.roots

/-- **Canonical Reversed Eichler–Shimura Local Euler Polynomial**:
`L_{q,a,t}(X) = ∑_{j = 0}^a (-1)^j q^{j(j-1)/2} t_j X^j`. -/
@[expose]
def eichlerShimuraEulerPoly {R : Type*} [Ring R] (q a : ℕ) (t : ℕ → R) : Polynomial R :=
  ∑ j ∈ Finset.range (a + 1),
    Polynomial.C ((-1 : R) ^ j * (q : R) ^ j.choose 2 * t j) * Polynomial.X ^ j

/-- The `k`-th coefficient of `eichlerShimuraEulerPoly q a t` is `(-1)^k q^{k choose 2} t k` for
`k ≤ a` and `0` otherwise. -/
@[simp]
lemma coeff_eichlerShimuraEulerPoly {R : Type*} [Ring R] (q a : ℕ) (t : ℕ → R) (k : ℕ) :
    (eichlerShimuraEulerPoly q a t).coeff k =
      if k ≤ a then (-1 : R) ^ k * (q : R) ^ k.choose 2 * t k else 0 := by
  rw [eichlerShimuraEulerPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ a
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hne; exact ite_eq_right hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

/-- The constant term of `eichlerShimuraEulerPoly q a t` is `t 0`. -/
lemma coeff_eichlerShimuraEulerPoly_zero {R : Type*} [Ring R] (q a : ℕ) (t : ℕ → R) :
    (eichlerShimuraEulerPoly q a t).coeff 0 = t 0 := by
  simp

/-- Evaluating `eichlerShimuraEulerPoly q a t` at `0` yields `t 0`. -/
@[simp]
lemma eval_eichlerShimuraEulerPoly_zero {R : Type*} [CommRing R] (q a : ℕ) (t : ℕ → R) :
    (eichlerShimuraEulerPoly q a t).eval 0 = t 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_eichlerShimuraEulerPoly_zero]

/-- The natural degree of `eichlerShimuraEulerPoly q a t` is at most `a`. -/
lemma natDegree_eichlerShimuraEulerPoly_le {R : Type*} [Ring R] (q a : ℕ) (t : ℕ → R) :
    (eichlerShimuraEulerPoly q a t).natDegree ≤ a :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_eichlerShimuraEulerPoly, ite_eq_right (not_le.mpr hk)]

/-- Specialization of `eichlerShimuraEulerPoly` along any ring homomorphism `φ : R →+* S`. -/
lemma map_eichlerShimuraEulerPoly {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (q a : ℕ)
    (t : ℕ → R) :
    (eichlerShimuraEulerPoly q a t).map φ = eichlerShimuraEulerPoly q a (φ ∘ t) := by
  ext k
  rw [Polynomial.coeff_map, coeff_eichlerShimuraEulerPoly, coeff_eichlerShimuraEulerPoly]
  split_ifs <;> simp [Function.comp_apply]


end EulerPolynomials

/-! ## Section 2: Direct Sums, Twists, Tate Twists & Conjugate-Self-Dual Functional Equations -/

section FunctorialEulerFactors

/-- **Block-Triangular Multiplicativity of Local Euler Factors**:
`eulerPoly (Matrix.fromBlocks A B 0 D) = eulerPoly A * eulerPoly D`. -/
theorem eulerPoly_fromBlocks_zero₂₁ {R ι₁ ι₂ : Type*} [CommRing R] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (D : Matrix ι₂ ι₂ R) :
    eulerPoly (Matrix.fromBlocks A B 0 D) = eulerPoly A * eulerPoly D := by
  rw [eulerPoly, eulerPoly, eulerPoly]
  have hblk :
      (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) (Polynomial R)) -
          (Polynomial.X : Polynomial R) •
            (Matrix.fromBlocks A B (0 : Matrix ι₂ ι₁ R) D).map Polynomial.C =
        Matrix.fromBlocks
          ((1 : Matrix ι₁ ι₁ (Polynomial R)) -
            (Polynomial.X : Polynomial R) • A.map Polynomial.C)
          (-((Polynomial.X : Polynomial R) • B.map Polynomial.C))
          (0 : Matrix ι₂ ι₁ (Polynomial R))
          ((1 : Matrix ι₂ ι₂ (Polynomial R)) -
            (Polynomial.X : Polynomial R) • D.map Polynomial.C) := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]

/-- **Multiplicativity of Local Euler Factors under Direct Sums**:
`L(ρ₁ ⊕ ρ₂, g; X) = L(ρ₁, g; X) * L(ρ₂, g; X)`. -/
theorem eulerPoly_directSumRep {R G ι₁ ι₂ : Type*} [CommRing R] [Group G] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : G →* GL ι₁ R) (ρ₂ : G →* GL ι₂ R) (g : G) :
    eulerPoly (directSumRep ρ₁ ρ₂ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) =
      eulerPoly (ρ₁ g : Matrix ι₁ ι₁ R) * eulerPoly (ρ₂ g : Matrix ι₂ ι₂ R) := by
  rw [directSumRep_val, eulerPoly_fromBlocks_zero₂₁]

/-- **Scalar-Scaling Law for Local Euler Polynomials**: over any commutative ring `R`,
`eulerPoly (c • M) = (eulerPoly M).comp (C c * X)`. -/
theorem eulerPoly_smul {R N : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (c : R) (M : Matrix N N R) :
    eulerPoly (c • M) = (eulerPoly M).comp (Polynomial.C c * Polynomial.X) := by
  rw [eulerPoly, eulerPoly]
  change _ = (Polynomial.compRingHom (Polynomial.C c * Polynomial.X))
    (((1 : Matrix N N (Polynomial R)) -
      (Polynomial.X : Polynomial R) • M.map Polynomial.C).det)
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, RingHom.mapMatrix_apply]
    change 1 - Polynomial.X * Polynomial.C (c * M i i) =
      (1 - Polynomial.X * Polynomial.C (M i i)).comp (Polynomial.C c * Polynomial.X)
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.C_comp, map_mul]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, RingHom.mapMatrix_apply]
    change -(Polynomial.X * Polynomial.C (c * M i j)) =
      (-(Polynomial.X * Polynomial.C (M i j))).comp (Polynomial.C c * Polynomial.X)
    simp only [Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.C_comp, map_mul]
    ring

/-- **Character-Twist Scaling Law for `GaloisLatticeReduction.twistRep`**:
`L(ρ ⊗ χ, g; X) = L(ρ, g; χ(g) X)`. -/
theorem eulerPoly_twistRep {R G N : Type*} [CommRing R] [Group G] [Fintype N] [DecidableEq N]
    (χ : G →* Rˣ) (ρ : G →* GL N R) (g : G) :
    eulerPoly (GaloisLatticeReduction.twistRep χ ρ g : Matrix N N R) =
      (eulerPoly (ρ g : Matrix N N R)).comp (Polynomial.C (χ g : R) * Polynomial.X) := by
  rw [twistRep_val, eulerPoly_smul]


/-- Scaling the variable of `eichlerShimuraEulerPoly q a t` by `c` multiplies `t j` by `c ^ j`. -/
theorem eichlerShimuraEulerPoly_comp_C_mul_X {R : Type*} [CommRing R] (q a : ℕ) (t : ℕ → R)
    (c : R) :
    (eichlerShimuraEulerPoly q a t).comp (Polynomial.C c * Polynomial.X) =
      eichlerShimuraEulerPoly q a (fun j ↦ c ^ j * t j) := by
  ext k
  rw [Polynomial.comp_C_mul_X_coeff, coeff_eichlerShimuraEulerPoly, coeff_eichlerShimuraEulerPoly]
  split_ifs
  · ring
  · rw [zero_mul]

/-- Character-twist compatibility of `eulerPoly` with `eichlerShimuraEulerPoly`. -/
theorem eulerPoly_twistRep_eichlerShimura {R G N : Type*} [CommRing R] [Group G] [Fintype N]
    [DecidableEq N] (χ : G →* Rˣ) (ρ : G →* GL N R) (g : G) {q a : ℕ} {t : ℕ → R}
    (heul : eulerPoly (ρ g : Matrix N N R) = eichlerShimuraEulerPoly q a t) :
    eulerPoly (GaloisLatticeReduction.twistRep χ ρ g : Matrix N N R) =
      eichlerShimuraEulerPoly q a (fun j ↦ (χ g : R) ^ j * t j) := by
  rw [eulerPoly_twistRep, heul, eichlerShimuraEulerPoly_comp_C_mul_X]


/-- **Contragredient Dual Local Euler Polynomial**: over any commutative ring `R`,
`eulerPoly (dualRep ρ g) = C ((-1)^n * Ring.inverse (det (ρ g))) * (ρ g).charpoly`. -/
theorem eulerPoly_dualRep {R G N : Type*} [CommRing R] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N R) (g : G) :
    eulerPoly (dualRep ρ g : Matrix N N R) =
      Polynomial.C ((-1 : R) ^ Fintype.card N * Ring.inverse (ρ g : Matrix N N R).det) *
        (ρ g : Matrix N N R).charpoly := by
  have href_C (c : R) (p : Polynomial R) :
      Polynomial.reflect (Fintype.card N) (Polynomial.C c * p) =
        Polynomial.C c * Polynomial.reflect (Fintype.card N) p := by
    ext k
    rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_reflect]
  have hpowC : (-1 : Polynomial R) ^ Fintype.card N =
      Polynomial.C ((-1 : R) ^ Fintype.card N) := by
    rw [map_pow, map_neg, map_one]
  rw [eulerPoly_eq_reflect_charpoly, charpoly_dualRep, hpowC, ← map_mul, href_C,
    ← eulerPoly_eq_reverse_charpoly, reflect_eulerPoly]

/-- **Polarized Conjugate-Self-Dual Local Euler Polynomial Relation**: under
`IsConjugateSelfDual τ χ ρ J`,
`eulerPoly (ρ (τ g)) = C ((-1)^n * Ring.inverse (det (ρ g))) * (ρ g).charpoly.comp (C (χ g) * X)`.
-/
theorem eulerPoly_conjRep_of_isConjugateSelfDual {R G N : Type*} [CommRing R] [Group G]
    [Fintype N] [DecidableEq N] {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL N R} {J : GL N R}
    (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) :
    eulerPoly (ρ (τ g) : Matrix N N R) =
      Polynomial.C ((-1 : R) ^ Fintype.card N * Ring.inverse (ρ g : Matrix N N R).det) *
        ((ρ g : Matrix N N R).charpoly).comp (Polynomial.C (χ g : R) * Polynomial.X) := by
  have heq : eulerPoly (ρ (τ g) : Matrix N N R) =
      eulerPoly (GaloisLatticeReduction.twistRep χ (dualRep ρ) g : Matrix N N R) := by
    rw [eulerPoly_eq_reflect_charpoly, eulerPoly_eq_reflect_charpoly,
      charpoly_conjRep_of_isConjugateSelfDual hcsd g]
  rw [heq, eulerPoly_twistRep, eulerPoly_dualRep, Polynomial.mul_comp, Polynomial.C_comp]

/-- **Pointwise Local Functional Equation for Polarized Conjugate-Self-Dual Representations**:
over any field `K`, if `IsConjugateSelfDual τ χ ρ J` and `x ≠ 0`, then
`L(ρ(τ g), x) = (-1)^n det(ρ g)⁻¹ (χ(g) x)^n L(ρ(g), (χ(g) x)⁻¹)`. -/
theorem eval_eulerPoly_conjRep_functionalEq {K G N : Type*} [Field K] [Group G] [Fintype N]
    [DecidableEq N] {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL N K} {J : GL N K}
    (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) {x : K} (hx : x ≠ 0) :
    (eulerPoly (ρ (τ g) : Matrix N N K)).eval x =
      (-1 : K) ^ Fintype.card N * (ρ g : Matrix N N K).det⁻¹ * ((χ g : K) * x) ^ Fintype.card N *
        (eulerPoly (ρ g : Matrix N N K)).eval (((χ g : K) * x)⁻¹) := by
  have hχx : (χ g : K) * x ≠ 0 := mul_ne_zero (χ g).ne_zero hx
  rw [eulerPoly_conjRep_of_isConjugateSelfDual hcsd g, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Ring.inverse_eq_inv', ← eulerPoly_eval_inv_eq (ρ g : Matrix N N K) hχx]
  ring


end FunctorialEulerFactors

/-! ## Section 3: Inertial Invariants, Local Conductors & Unramified Semisimple Rigidity -/

section InertialInvariantsAndRigidity

/-- The subspace `V^H` of vectors in `N → K` fixed by a subgroup `H ≤ G` under `ρ : G →* GL N K`. -/
@[expose]
def fixedSubmodule {K G N : Type*} [Field K] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N K) (H : Subgroup G) : Submodule K (N → K) where
  carrier := {v : N → K | ∀ s ∈ H, (ρ s : Matrix N N K) *ᵥ v = v}
  add_mem' := fun hu hv s hs ↦ by rw [Matrix.mulVec_add, hu s hs, hv s hs]
  zero_mem' := fun s _ ↦ Matrix.mulVec_zero _
  smul_mem' := fun c _ hv s hs ↦ by rw [Matrix.mulVec_smul, hv s hs]

/-- Membership characterization for `fixedSubmodule ρ H`. -/
lemma mem_fixedSubmodule_iff {K G N : Type*} [Field K] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N K) (H : Subgroup G) (v : N → K) :
    v ∈ fixedSubmodule ρ H ↔ ∀ s ∈ H, (ρ s : Matrix N N K) *ᵥ v = v :=
  Iff.rfl

/-- `fixedSubmodule ρ H = ⊤` if and only if `ρ` is trivial on `H`. -/
theorem fixedSubmodule_eq_top_iff {K G N : Type*} [Field K] [Group G] [Fintype N] [DecidableEq N]
    (ρ : G →* GL N K) (H : Subgroup G) :
    fixedSubmodule ρ H = ⊤ ↔ ∀ s ∈ H, ρ s = 1 := by
  constructor
  · intro htop s hs
    refine Units.ext (Matrix.ext_iff_mulVec.mpr fun v ↦ ?_)
    have hv : v ∈ fixedSubmodule ρ H := htop.symm ▸ Submodule.mem_top
    rw [hv s hs, Units.val_one, Matrix.one_mulVec]
  · intro htriv
    refine Submodule.eq_top_iff'.mpr fun v s hs ↦ ?_
    rw [htriv s hs, Units.val_one, Matrix.one_mulVec]


end InertialInvariantsAndRigidity

end PaperLib.SeedEulerFactors
