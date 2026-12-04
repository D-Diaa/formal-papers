/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Geometry.Lie.Subgroup.UpperUnitriangular

import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Exponential Structure, Lie Algebra, and Uniform Lattices of Real Upper-Unitriangular Groups

For a finite linearly ordered index type `n`, let `U_n(ℝ) = TauCeti.upperUnitriangularGroup n ℝ`
denote the real Lie group of upper-unitriangular matrices in `GL_n(ℝ)`, and let
`𝔫⁺ = TauCeti.strictUpperTriangular ℝ n` denote the nilpotent Lie algebra of strictly
upper-triangular real matrices. This module establishes the global exponential geometry, Lie
algebra identification, nilpotency, and canonical integral uniform lattices of `U_n(ℝ)`:

1. **Polynomial exponential and logarithm**: Every `A ∈ 𝔫⁺` satisfies `A ^ |n| = 0`, so the matrix
   exponential `NormedSpace.exp A` truncates to a finite polynomial taking values in `U_n(ℝ)`.
   Conversely, for `g ∈ U_n(ℝ)` the nilpotent matrix `g - 1 ∈ 𝔫⁺` defines a finite polynomial
   logarithm `TauCeti.unipotentLog g ∈ 𝔫⁺` agreeing with `NormedSpace.log` and mutually inverse to
   the exponential map.
2. **Global homeomorphism, contractibility, and simple connectedness**: Both maps are polynomial
   in matrix entries and yield a global homeomorphism
   `TauCeti.strictUpperTriangularHomeomorph n : 𝔫⁺ ≃ₜ U_n(ℝ)`, implying that `U_n(ℝ)` is
   contractible, simply connected, path-connected, and connected.
3. **Lie algebra identification and nilpotency**: One-parameter subgroups of `GL_n(ℝ)` contained
   in `U_n(ℝ)` are generated precisely by `𝔫⁺`, yielding canonical Lie algebra isomorphisms
   `TauCeti.Lie.upperUnitriangularLieEquiv` and
   `TauCeti.Lie.upperUnitriangularGroupLieAlgebraLieEquiv` onto `𝔫⁺` and proving
   `LieRing.IsNilpotent` for the native Lie algebra of `U_n(ℝ)`.
4. **Integral uniform lattices**: The integral subgroup `U_n(ℤ) ≤ U_n(ℝ)`
   (`TauCeti.integralUpperUnitriangularSubgroup n`) is discrete and cocompact—hence a uniform
   lattice (`Subgroup.IsUniformLattice`)—for every finite linearly ordered index type `n`, via an
   explicit compact fundamental box `[0, 1]^{|n|(|n|-1)/2}` swept superdiagonal by superdiagonal
   using integer elementary transvections.

## Main declarations

* `TauCeti.pow_card_eq_zero_of_mem_strictUpperTriangular`,
  `TauCeti.exp_eq_sum_of_mem_strictUpperTriangular`,
  `TauCeti.isUpperUnitriangular_exp_of_mem_strictUpperTriangular`.
* `TauCeti.strictUpperTriangularExp`, `TauCeti.unipotentLog`, `TauCeti.coe_unipotentLog_eq_log`,
  `TauCeti.strictUpperTriangularExp_unipotentLog`, `TauCeti.unipotentLog_strictUpperTriangularExp`.
* `TauCeti.UpperUnitriangularGroup.inv_val_eq_geom_sum`,
  `TauCeti.UpperUnitriangularGroup.continuous_iff`, `TauCeti.strictUpperTriangularHomeomorph`,
  `TauCeti.instContractibleSpaceUpperUnitriangularGroup`,
  `TauCeti.instSimplyConnectedSpaceUpperUnitriangularGroup`.
* `TauCeti.forall_exp_smul_isUpperUnitriangular_iff`,
  `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_upperUnitriangular_iff`,
  `TauCeti.Lie.upperUnitriangularLieEquiv`,
  `TauCeti.Lie.upperUnitriangularGroupLieAlgebraLieEquiv`,
  `TauCeti.Lie.instIsNilpotentLeftInvariantDerivationUpperUnitriangular`,
  `TauCeti.Lie.instIsNilpotentGroupLieAlgebraUpperUnitriangular`.
* `TauCeti.integralUpperUnitriangularSubgroup`,
  `TauCeti.mem_integralUpperUnitriangularSubgroup_iff`,
  `TauCeti.integralUpperUnitriangularMulEquiv`,
  `TauCeti.instDiscreteTopologyIntegralUpperUnitriangularSubgroup`,
  `OrderIso.reindexUpperUnitriangularGroupContinuousMulEquiv`,
  `TauCeti.instIsCocompactIntegralUpperUnitriangularSubgroup`,
  `TauCeti.instIsUniformLatticeIntegralUpperUnitriangularSubgroup`.
-/

public noncomputable section

open Matrix Manifold NormedSpace Topology
open scoped ContDiff Manifold Nat Pointwise

/-! ### Private nilpotent power-series evaluation -/

section NilpotentPowerSeries

private lemma coeff_pow_eq_zero_of_lt {g : PowerSeries ℝ}
    (hg : PowerSeries.constantCoeff g = 0) :
    ∀ d e : ℕ, e < d → PowerSeries.coeff e (g ^ d) = 0
  | 0, _, he => absurd he (Nat.not_lt_zero _)
  | d + 1, e, he => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hg d p.1 (by omega), zero_mul]

private def nilpotentEvalAlgHom {A : Type*} [Ring A] [Algebra ℝ A] {x : A} {K : ℕ}
    (hK : 0 < K) (hx : x ^ K = 0) : PowerSeries ℝ →ₐ[ℝ] A where
  toFun f := ∑ m ∈ Finset.range K, (PowerSeries.coeff m f) • x ^ m
  map_one' := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [PowerSeries.coeff_one, hm]
    · intro h0
      exact absurd (Finset.mem_range.mpr hK) h0
  map_mul' f g := by
    simp_rw [PowerSeries.coeff_mul, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]
    have hsplit : ∀ m ∈ Finset.range K,
        ∑ p ∈ Finset.antidiagonal m, (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) • x ^ m =
          ∑ p ∈ Finset.antidiagonal m,
            ((PowerSeries.coeff p.1 f) • x ^ p.1) * ((PowerSeries.coeff p.2 g) • x ^ p.2) :=
      fun m _ ↦ Finset.sum_congr rfl fun p hp ↦ by
        rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_product']
    symm
    calc
      ∑ p ∈ Finset.range K ×ˢ Finset.range K,
          ((PowerSeries.coeff p.1 f) • x ^ p.1) * ((PowerSeries.coeff p.2 g) • x ^ p.2)
          = ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ p.1 + p.2 < K),
              ((PowerSeries.coeff p.1 f) • x ^ p.1) * ((PowerSeries.coeff p.2 g) • x ^ p.2) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp_prod hp ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and,
              not_lt] at hp
            have hle : K ≤ p.1 + p.2 := hp (by simpa using hp_prod)
            rw [smul_mul_smul_comm, ← pow_add, pow_eq_zero_of_le hle hx, smul_zero]
      _ = ∑ m ∈ Finset.range K, ∑ p ∈ Finset.antidiagonal m,
            ((PowerSeries.coeff p.1 f) • x ^ p.1) * ((PowerSeries.coeff p.2 g) • x ^ p.2) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p⟩) ?_
            (fun _ _ _ _ h ↦ congrArg Sigma.snd h) ?_ (fun _ _ ↦ rfl)
          · intro p hp
            simp only [Finset.mem_filter] at hp
            simp [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, hp.2]
          · rintro ⟨m, p⟩ hq
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
            exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩,
              by simp [hq.2]⟩
  map_zero' := by simp
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    rw [Finset.sum_eq_single 0]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro m _ hm; simp [PowerSeries.coeff_C, hm]
    · intro h0; exact absurd (Finset.mem_range.mpr hK) h0

private lemma nilpotentEvalAlgHom_X {A : Type*} [Ring A] [Algebra ℝ A] {x : A} {K : ℕ}
    (hK : 0 < K) (hx : x ^ K = 0) :
    nilpotentEvalAlgHom hK hx PowerSeries.X = x := by
  by_cases h1 : 1 < K
  · simp only [nilpotentEvalAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro m _ hm
      simp [PowerSeries.coeff_X, hm]
    · intro h1mem
      exact absurd (Finset.mem_range.mpr h1) h1mem
  · have hK1 : K = 1 := by omega
    subst hK1
    have hx0 : x = 0 := by simpa using hx
    simp [nilpotentEvalAlgHom, hx0]

private lemma nilpotentEvalAlgHom_subst {A : Type*} [Ring A] [Algebra ℝ A] {x : A} {K : ℕ}
    (hK : 0 < K) (hx : x ^ K = 0) (f g : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 0) :
    nilpotentEvalAlgHom hK hx (f.subst g) =
      ∑ d ∈ Finset.range K, (PowerSeries.coeff d f) • (nilpotentEvalAlgHom hK hx g) ^ d := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hpoly :
      nilpotentEvalAlgHom hK hx (f.subst g) =
        nilpotentEvalAlgHom hK hx (∑ d ∈ Finset.range K, (PowerSeries.coeff d f) • g ^ d) := by
    simp only [nilpotentEvalAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heK : e < K := Finset.mem_range.mp he
    congr 1
    rw [PowerSeries.coeff_subst' hsub f e, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range K)]
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt hg d e (by omega), mul_zero])
  rw [hpoly, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_smul, map_pow]

private lemma neg_one_pow_succ_eq_pred {j : ℕ} (hj : 1 ≤ j) :
    (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (j - 1) := by
  have h : j + 1 = (j - 1) + 2 := by omega
  rw [h, pow_add]
  norm_num

private lemma nilpotent_exp_log_eq {A : Type*} [Ring A] [Algebra ℝ A] {x : A} {K : ℕ}
    (hx : x ^ K = 0) :
    ∑ m ∈ Finset.range K, ((m ! : ℝ)⁻¹) •
        (∑ j ∈ Finset.Ico 1 K, ((-1 : ℝ) ^ (j - 1) / (j : ℝ)) • x ^ j) ^ m = 1 + x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h10 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have hev_log : nilpotentEvalAlgHom hK hx (PowerSeries.log ℝ) =
        ∑ j ∈ Finset.Ico 1 K, ((-1 : ℝ) ^ (j - 1) / (j : ℝ)) • x ^ j := by
      simp only [nilpotentEvalAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hK]
      simp only [PowerSeries.coeff_log, ↓reduceIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj0 : j ≠ 0 := by omega
      simp [hj0, neg_one_pow_succ_eq_pred hj1]
    have hsubst := nilpotentEvalAlgHom_subst hK hx (PowerSeries.exp ℝ) (PowerSeries.log ℝ)
      PowerSeries.constantCoeff_log
    rw [PowerSeries.subst_exp_log ℝ, map_add, map_one, nilpotentEvalAlgHom_X hK hx] at hsubst
    rw [← hev_log, hsubst]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [PowerSeries.coeff_exp]

private lemma nilpotent_log_exp_eq {A : Type*} [Ring A] [Algebra ℝ A] {x : A} {K : ℕ}
    (hx : x ^ K = 0) :
    ∑ j ∈ Finset.Ico 1 K, ((-1 : ℝ) ^ (j - 1) / (j : ℝ)) •
        ((∑ m ∈ Finset.range K, ((m ! : ℝ)⁻¹) • x ^ m) - 1) ^ j = x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h10 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have hev_exp : nilpotentEvalAlgHom hK hx (PowerSeries.exp ℝ - 1) =
        (∑ m ∈ Finset.range K, ((m ! : ℝ)⁻¹) • x ^ m) - 1 := by
      rw [map_sub, map_one]
      congr 1
      simp only [nilpotentEvalAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [PowerSeries.coeff_exp]
    have hconst : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by
      simp [PowerSeries.constantCoeff_exp]
    have hsubst := nilpotentEvalAlgHom_subst hK hx (PowerSeries.log ℝ) (PowerSeries.exp ℝ - 1)
      hconst
    rw [PowerSeries.subst_log_exp_sub_one ℝ, nilpotentEvalAlgHom_X hK hx] at hsubst
    rw [← hev_exp]
    refine Eq.trans ?_ hsubst.symm
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hK]
    simp only [PowerSeries.coeff_log, ↓reduceIte, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj0 : j ≠ 0 := by omega
    simp [hj0, neg_one_pow_succ_eq_pred hj1]

private lemma continuous_finset_sum_of_continuous {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end NilpotentPowerSeries

/-! ### Section 1: Unipotent Polynomial Exponential and Logarithm -/

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section StrictUpperTriangularAlgebra

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [LinearOrder n]

/-- Every strictly upper-triangular matrix over a commutative ring satisfies `A ^ |n| = 0`. -/
theorem pow_card_eq_zero_of_mem_strictUpperTriangular {A : Matrix n n R}
    (hA : A ∈ strictUpperTriangular R n) : A ^ Fintype.card n = 0 :=
  Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (mem_upperTriangular_iff_blockTriangular.mp (strictUpperTriangular_le_upperTriangular hA))
    (apply_diag_eq_zero_of_mem_strictUpperTriangular hA)

/-- Positive powers of a strictly upper-triangular matrix remain strictly upper-triangular. -/
theorem pow_mem_strictUpperTriangular {A : Matrix n n R}
    (hA : A ∈ strictUpperTriangular R n) {m : ℕ} (hm : 1 ≤ m) :
    A ^ m ∈ strictUpperTriangular R n := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hA
  | succ k _ ih =>
    rw [pow_succ]
    exact mul_mem_strictUpperTriangular ih hA

/-- Subtracting the identity from an upper-unitriangular matrix gives a strictly upper-triangular
matrix. -/
theorem sub_one_mem_strictUpperTriangular (g : upperUnitriangularGroup n R) :
    ((g : GL n R) : Matrix n n R) - 1 ∈ strictUpperTriangular R n := by
  rw [mem_strictUpperTriangular_iff]
  intro i j hij
  rcases hij.lt_or_eq with hlt | rfl
  · exact (UpperUnitriangularGroup.isUpperUnitriangular g).isUpperTriangular_sub_one hlt
  · exact (UpperUnitriangularGroup.isUpperUnitriangular g).sub_one_apply_diag j

/-- For `g ∈ U_n(R)`, the nilpotent part `g - 1` vanishes at the `|n|`-th power. -/
theorem sub_one_pow_card_eq_zero (g : upperUnitriangularGroup n R) :
    (((g : GL n R) : Matrix n n R) - 1) ^ Fintype.card n = 0 :=
  pow_card_eq_zero_of_mem_strictUpperTriangular (sub_one_mem_strictUpperTriangular g)

end StrictUpperTriangularAlgebra

section ExponentialAndLogarithm

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- On strictly upper-triangular real matrices, the matrix exponential truncates to a finite
polynomial of degree strictly less than `|n|`. -/
theorem exp_eq_sum_of_mem_strictUpperTriangular {A : Matrix n n ℝ}
    (hA : A ∈ strictUpperTriangular ℝ n) :
    NormedSpace.exp A = ∑ m ∈ Finset.range (Fintype.card n), ((m ! : ℝ)⁻¹) • A ^ m := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine tsum_eq_sum fun m hm ↦ ?_
  have hge : Fintype.card n ≤ m := Nat.le_of_not_lt (by simpa using hm)
  rw [pow_eq_zero_of_le hge (pow_card_eq_zero_of_mem_strictUpperTriangular hA), smul_zero]

/-- The matrix exponential of a strictly upper-triangular real matrix is upper-unitriangular. -/
theorem isUpperUnitriangular_exp_of_mem_strictUpperTriangular {A : Matrix n n ℝ}
    (hA : A ∈ strictUpperTriangular ℝ n) :
    (NormedSpace.exp A).IsUpperUnitriangular := by
  rw [exp_eq_sum_of_mem_strictUpperTriangular hA, Matrix.isUpperUnitriangular_def]
  have htri : A.IsUpperTriangular :=
    mem_upperTriangular_iff_blockTriangular.mp (strictUpperTriangular_le_upperTriangular hA)
  have hdiag : ∀ i, A i i = 0 := apply_diag_eq_zero_of_mem_strictUpperTriangular hA
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [(htri.pow m) hji, smul_zero]
  · simp only [Matrix.sum_apply, Matrix.smul_apply,
      Matrix.pow_apply_diag_of_isUpperTriangular htri, hdiag i]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [zero_pow hm]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)) h0

/-- The exponential map from strictly upper-triangular real matrices `𝔫⁺` into the real
upper-unitriangular group `U_n(ℝ)`. -/
def strictUpperTriangularExp (A : strictUpperTriangular ℝ n) : upperUnitriangularGroup n ℝ :=
  ⟨(isUpperUnitriangular_exp_of_mem_strictUpperTriangular A.2).toGL,
    UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩

/-- The underlying matrix of `strictUpperTriangularExp A` is `NormedSpace.exp A`. -/
@[simp]
theorem coe_strictUpperTriangularExp (A : strictUpperTriangular ℝ n) :
    ((strictUpperTriangularExp A : GL n ℝ) : Matrix n n ℝ) = NormedSpace.exp (A : Matrix n n ℝ) :=
  Matrix.IsUpperUnitriangular.coe_toGL _

/-- `strictUpperTriangularExp` maps `0` to the identity element `1`. -/
@[simp]
theorem strictUpperTriangularExp_zero :
    strictUpperTriangularExp (0 : strictUpperTriangular ℝ n) = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp

/-- The polynomial logarithm map from `U_n(ℝ)` to `𝔫⁺`, given by
`∑_{1 ≤ m < |n|} ((-1)^(m-1) / m) • (g - 1)^m`. -/
def unipotentLog (g : upperUnitriangularGroup n ℝ) : strictUpperTriangular ℝ n :=
  ⟨∑ m ∈ Finset.Ico 1 (Fintype.card n),
      ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) • (((g : GL n ℝ) : Matrix n n ℝ) - 1) ^ m,
    (strictUpperTriangular ℝ n).toSubmodule.sum_mem fun _ hm ↦
      (strictUpperTriangular ℝ n).smul_mem _
        (pow_mem_strictUpperTriangular (sub_one_mem_strictUpperTriangular g)
          (Finset.mem_Ico.mp hm).1)⟩

/-- Unfolding formula for the underlying matrix of `unipotentLog g`. -/
theorem coe_unipotentLog (g : upperUnitriangularGroup n ℝ) :
    (unipotentLog g : Matrix n n ℝ) =
      ∑ m ∈ Finset.Ico 1 (Fintype.card n),
        ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) • (((g : GL n ℝ) : Matrix n n ℝ) - 1) ^ m := by
  rfl

/-- `unipotentLog` agrees with Mathlib's `NormedSpace.log` on `U_n(ℝ)`. -/
theorem coe_unipotentLog_eq_log (g : upperUnitriangularGroup n ℝ) :
    (unipotentLog g : Matrix n n ℝ) = NormedSpace.log ((g : GL n ℝ) : Matrix n n ℝ) := by
  rw [coe_unipotentLog, NormedSpace.log_eq_tsum ℝ]
  dsimp only
  have htsum :
      (∑' m : ℕ, ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) • (((g : GL n ℝ) : Matrix n n ℝ) - 1) ^ m) =
        ∑ m ∈ Finset.Ico 1 (Fintype.card n),
          ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) • (((g : GL n ℝ) : Matrix n n ℝ) - 1) ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
    rcases hm with hm0 | hmge
    · have hm' : m = 0 := by omega
      subst hm'
      simp
    · rw [pow_eq_zero_of_le hmge (sub_one_pow_card_eq_zero g), smul_zero]
  rw [htsum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [neg_one_pow_succ_eq_pred (Finset.mem_Ico.mp hm).1]

/-- `unipotentLog` maps the identity element `1` to `0`. -/
@[simp]
theorem unipotentLog_one : unipotentLog (1 : upperUnitriangularGroup n ℝ) = 0 := by
  apply Subtype.ext
  rw [coe_unipotentLog]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ico.mp hm).1
    omega
  simp [zero_pow hm0]

/-- On `U_n(ℝ)`, the matrix exponential is a left inverse to `unipotentLog`. -/
@[simp]
theorem exp_unipotentLog (g : upperUnitriangularGroup n ℝ) :
    NormedSpace.exp (unipotentLog g : Matrix n n ℝ) = ((g : GL n ℝ) : Matrix n n ℝ) := by
  rw [exp_eq_sum_of_mem_strictUpperTriangular (unipotentLog g).2, coe_unipotentLog,
    nilpotent_exp_log_eq (sub_one_pow_card_eq_zero g), add_sub_cancel]

/-- `strictUpperTriangularExp` and `unipotentLog` are right inverses. -/
@[simp]
theorem strictUpperTriangularExp_unipotentLog (g : upperUnitriangularGroup n ℝ) :
    strictUpperTriangularExp (unipotentLog g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_strictUpperTriangularExp, exp_unipotentLog]

/-- `unipotentLog` and `strictUpperTriangularExp` are left inverses. -/
@[simp]
theorem unipotentLog_strictUpperTriangularExp (A : strictUpperTriangular ℝ n) :
    unipotentLog (strictUpperTriangularExp A) = A := by
  apply Subtype.ext
  rw [coe_unipotentLog, coe_strictUpperTriangularExp,
    exp_eq_sum_of_mem_strictUpperTriangular A.2,
    nilpotent_log_exp_eq (pow_card_eq_zero_of_mem_strictUpperTriangular A.2)]

end ExponentialAndLogarithm

/-! ### Section 2: Global Homeomorphism, Contractibility, and Simple Connectedness -/

namespace UpperUnitriangularGroup

/-- The inverse of an upper-unitriangular matrix equals the truncated geometric series in
`1 - g`. -/
theorem inv_val_eq_geom_sum {R : Type*} [Ring R] {n : Type*} [Fintype n] [LinearOrder n]
    (g : upperUnitriangularGroup n R) :
    (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) =
      ∑ m ∈ Finset.range (Fintype.card n), (1 - ((g : GL n R) : Matrix n n R)) ^ m := by
  let x : Matrix n n R := 1 - ((g : GL n R) : Matrix n n R)
  have hxtri : x.IsUpperTriangular :=
    Matrix.blockTriangular_one.sub (isUpperTriangular g)
  have hxdiag : ∀ i, x i i = 0 := fun i ↦ by simp [x]
  have hxpow : x ^ Fintype.card n = 0 :=
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hxtri hxdiag
  have hg_eq : ((g : GL n R) : Matrix n n R) = 1 - x := by simp [x]
  have hmul : ((g : GL n R) : Matrix n n R) *
      (∑ m ∈ Finset.range (Fintype.card n), x ^ m) = 1 := by
    rw [hg_eq, mul_neg_geom_sum, hxpow, sub_zero]
  calc
    (((g : GL n R)⁻¹ : GL n R) : Matrix n n R)
        = (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) *
            (((g : GL n R) : Matrix n n R) * ∑ m ∈ Finset.range (Fintype.card n), x ^ m) := by
          rw [hmul, mul_one]
    _ = ((((g : GL n R)⁻¹ : GL n R) : Matrix n n R) * ((g : GL n R) : Matrix n n R)) *
            ∑ m ∈ Finset.range (Fintype.card n), x ^ m := by
          rw [Matrix.mul_assoc]
    _ = ∑ m ∈ Finset.range (Fintype.card n), x ^ m := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- A map into `U_n(R)` over a topological ring is continuous if and only if its composition with
the matrix coercion into `Matrix n n R` is continuous. -/
theorem continuous_iff {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : Type*} [Fintype n] [LinearOrder n] {X : Type*} [TopologicalSpace X]
    {f : X → upperUnitriangularGroup n R} :
    Continuous f ↔ Continuous (fun x ↦ ((f x : GL n R) : Matrix n n R)) := by
  refine ⟨fun hf ↦ Units.continuous_val.comp (continuous_subtype_val.comp hf), fun hf ↦ ?_⟩
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  refine ⟨hf, ?_⟩
  have hfun : (fun x ↦ (((f x : GL n R)⁻¹ : GL n R) : Matrix n n R)) =
      fun x ↦ ∑ m ∈ Finset.range (Fintype.card n), (1 - ((f x : GL n R) : Matrix n n R)) ^ m :=
    funext fun x ↦ inv_val_eq_geom_sum (f x)
  rw [hfun]
  exact continuous_finset_sum_of_continuous _ _ fun m _ ↦ (continuous_const.sub hf).pow m

end UpperUnitriangularGroup

section HomeomorphismAndTopology

variable {n : Type*} [Fintype n] [LinearOrder n]

variable (n) in
/-- Global polynomial homeomorphism `exp : 𝔫⁺ ≃ₜ U_n(ℝ)` with inverse `unipotentLog`. -/
def strictUpperTriangularHomeomorph :
    strictUpperTriangular ℝ n ≃ₜ upperUnitriangularGroup n ℝ where
  toFun := strictUpperTriangularExp
  invFun := unipotentLog
  left_inv := unipotentLog_strictUpperTriangularExp
  right_inv := strictUpperTriangularExp_unipotentLog
  continuous_toFun := by
    rw [UpperUnitriangularGroup.continuous_iff]
    have hfun : (fun A : strictUpperTriangular ℝ n ↦
        ((strictUpperTriangularExp A : GL n ℝ) : Matrix n n ℝ)) =
        fun A : strictUpperTriangular ℝ n ↦
          ∑ m ∈ Finset.range (Fintype.card n), ((m ! : ℝ)⁻¹) • (A : Matrix n n ℝ) ^ m :=
      funext fun A ↦ by
        rw [coe_strictUpperTriangularExp, exp_eq_sum_of_mem_strictUpperTriangular A.2]
    rw [hfun]
    exact continuous_finset_sum_of_continuous _ _ fun m _ ↦
      (continuous_subtype_val.pow m).const_smul ((m ! : ℝ)⁻¹)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finset_sum_of_continuous (Finset.Ico 1 (Fintype.card n))
      (fun m (g : upperUnitriangularGroup n ℝ) ↦
        ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) • (((g : GL n ℝ) : Matrix n n ℝ) - 1) ^ m)
      fun m _ ↦ ?_
    exact (((Units.continuous_val.comp continuous_subtype_val).sub
      continuous_const).pow m).const_smul ((-1 : ℝ) ^ (m - 1) / (m : ℝ))

/-- `strictUpperTriangularHomeomorph` acts in the forward direction by
`strictUpperTriangularExp`. -/
@[simp]
theorem strictUpperTriangularHomeomorph_apply (A : strictUpperTriangular ℝ n) :
    strictUpperTriangularHomeomorph n A = strictUpperTriangularExp A := by
  rfl

/-- The inverse of `strictUpperTriangularHomeomorph` is `unipotentLog`. -/
@[simp]
theorem strictUpperTriangularHomeomorph_symm_apply (g : upperUnitriangularGroup n ℝ) :
    (strictUpperTriangularHomeomorph n).symm g = unipotentLog g := by
  rfl

private instance instContinuousAddStrictUpperTriangular :
    ContinuousAdd (strictUpperTriangular ℝ n) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact (continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)

private instance instContinuousSMulStrictUpperTriangular :
    ContinuousSMul ℝ (strictUpperTriangular ℝ n) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

/-- The real upper-unitriangular Lie group `U_n(ℝ)` is contractible. -/
instance instContractibleSpaceUpperUnitriangularGroup :
    ContractibleSpace (upperUnitriangularGroup n ℝ) :=
  (strictUpperTriangularHomeomorph n).symm.contractibleSpace

/-- The real upper-unitriangular Lie group `U_n(ℝ)` is simply connected. -/
instance instSimplyConnectedSpaceUpperUnitriangularGroup :
    SimplyConnectedSpace (upperUnitriangularGroup n ℝ) :=
  SimplyConnectedSpace.ofContractible (upperUnitriangularGroup n ℝ)

/-- The real upper-unitriangular Lie group `U_n(ℝ)` is path-connected. -/
theorem pathConnectedSpace_upperUnitriangularGroup :
    PathConnectedSpace (upperUnitriangularGroup n ℝ) :=
  inferInstance

/-- The real upper-unitriangular Lie group `U_n(ℝ)` is connected. -/
theorem connectedSpace_upperUnitriangularGroup :
    ConnectedSpace (upperUnitriangularGroup n ℝ) :=
  inferInstance

end HomeomorphismAndTopology

/-! ### Section 3: Canonical Lie Algebra Identification and Nilpotency -/

section OneParameterHelper

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma hasDerivAt_exp_smul_apply_zero {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix n n ℝ) (i j : n) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) (A i j) 0 := by
  have hderiv := hasDerivAt_exp_smul_const A (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv
  let evalCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomp := evalCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv
  exact hcomp

end OneParameterHelper

section OneParameterCharacterization

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- A real matrix `A` generates a one-parameter subgroup of upper-unitriangular matrices
`t ↦ exp (t • A)` if and only if `A` is strictly upper-triangular. -/
theorem forall_exp_smul_isUpperUnitriangular_iff (A : Matrix n n ℝ) :
    (∀ t : ℝ, (NormedSpace.exp (t • A)).IsUpperUnitriangular) ↔
      A ∈ strictUpperTriangular ℝ n := by
  constructor
  · intro h
    rw [mem_strictUpperTriangular_iff]
    intro i j hij
    have hEntry : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) (A i j) 0 :=
      hasDerivAt_exp_smul_apply_zero A i j
    have hConst : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) 0 0 := by
      rcases hij.lt_or_eq with hlt | rfl
      · have hzero : (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) = fun _ ↦ (0 : ℝ) :=
          funext fun t ↦ (h t).isUpperTriangular hlt
        rw [hzero]
        exact hasDerivAt_const 0 0
      · have hone : (fun t : ℝ ↦ NormedSpace.exp (t • A) j j) = fun _ ↦ (1 : ℝ) :=
          funext fun t ↦ (h t).apply_diag j
        rw [hone]
        exact hasDerivAt_const 0 1
    exact hEntry.unique hConst
  · intro hA t
    exact isUpperUnitriangular_exp_of_mem_strictUpperTriangular
      ((strictUpperTriangular ℝ n).smul_mem t hA)

end OneParameterCharacterization

namespace Lie

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n : Type*} [Fintype n] [LinearOrder n]

local notation "NM" => LieSubalgebra.toSubmodule (lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix n n ℝ)) (upperUnitriangularGroup n ℝ))

/-- In the canonical matrix coordinates of `Lie(GL_n(ℝ))`, a matrix belongs to the Lie subalgebra
of `U_n(ℝ)` if and only if it is strictly upper-triangular. -/
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_upperUnitriangular_iff
    (A : Matrix n n ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (upperUnitriangularGroup n ℝ) ↔
      A ∈ strictUpperTriangular ℝ n := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_upperUnitriangularGroup n ℝ),
    ← forall_exp_smul_isUpperUnitriangular_iff A]
  simp only [UpperUnitriangularGroup.mem_iff, TauCeti.expUnit_coe]
  exact Iff.rfl

variable (n) in
/-- Canonical Lie algebra isomorphism between `lieSubalgebraOfSubgroup (U_n(ℝ))` and the strictly
upper-triangular matrix Lie algebra `𝔫⁺`. -/
def lieSubalgebraOfUpperUnitriangularLieEquiv :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (upperUnitriangularGroup n ℝ) ≃ₗ⁅ℝ⁆
      strictUpperTriangular ℝ n where
  toFun X :=
    ⟨unitsLieAlgebraLieEquiv (R := Matrix n n ℝ) X.1, by
      rw [← unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_upperUnitriangular_iff,
        LieEquiv.symm_apply_apply]
      exact X.2⟩
  invFun A :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A.1,
      (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_upperUnitriangular_iff A.1).mpr A.2⟩
  left_inv X := Subtype.ext ((unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm_apply_apply X.1)
  right_inv A := Subtype.ext ((unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).apply_symm_apply A.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_lie' := by
    intro _ _
    exact Subtype.ext (LieEquiv.map_lie _ _ _)

/-- `lieSubalgebraOfUpperUnitriangularLieEquiv` acts on underlying derivations by
`unitsLieAlgebraLieEquiv`. -/
@[simp]
theorem coe_lieSubalgebraOfUpperUnitriangularLieEquiv_apply
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℝ)) (upperUnitriangularGroup n ℝ)) :
    (lieSubalgebraOfUpperUnitriangularLieEquiv n X : Matrix n n ℝ) =
      unitsLieAlgebraLieEquiv (R := Matrix n n ℝ) X.1 := by
  rfl

/-- The inverse of `lieSubalgebraOfUpperUnitriangularLieEquiv` acts on matrices by
`(unitsLieAlgebraLieEquiv).symm`. -/
@[simp]
theorem coe_lieSubalgebraOfUpperUnitriangularLieEquiv_symm_apply
    (A : strictUpperTriangular ℝ n) :
    ((lieSubalgebraOfUpperUnitriangularLieEquiv n).symm A :
        LeftInvariantDerivation 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)) =
      (unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A.1 := by
  rfl

variable (n) in
/-- Canonical Lie algebra isomorphism from the left-invariant derivations on `U_n(ℝ)` to the
strictly upper-triangular Lie algebra `𝔫⁺`. -/
def upperUnitriangularLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, NM) (upperUnitriangularGroup n ℝ) ≃ₗ⁅ℝ⁆
      strictUpperTriangular ℝ n :=
  ((upperUnitriangularEmbeddedLieSubgroupData (n := n)
    (𝕜 := ℝ)).lieEquivLieSubalgebraOfSubgroup).trans
      (lieSubalgebraOfUpperUnitriangularLieEquiv n)

/-- `upperUnitriangularLieEquiv` sends a derivation `X` on `U_n(ℝ)` to the matrix coordinate of
its pushforward along the inclusion `U_n(ℝ) ↪ GL_n(ℝ)`. -/
@[simp]
theorem coe_upperUnitriangularLieEquiv_apply
    (X : LeftInvariantDerivation 𝓘(ℝ, NM) (upperUnitriangularGroup n ℝ)) :
    (upperUnitriangularLieEquiv n X : Matrix n n ℝ) =
      unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)
        ((upperUnitriangularEmbeddedLieSubgroupData (n := n) (𝕜 := ℝ)).lieMapSubtypeVal X) := by
  simp only [upperUnitriangularLieEquiv, LieEquiv.trans_apply,
    coe_lieSubalgebraOfUpperUnitriangularLieEquiv_apply,
    EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply]

variable (n) in
/-- Canonical Lie algebra isomorphism from the tangent Lie algebra `GroupLieAlgebra` of `U_n(ℝ)` to
the strictly upper-triangular Lie algebra `𝔫⁺`. -/
def upperUnitriangularGroupLieAlgebraLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, NM) (upperUnitriangularGroup n ℝ) ≃ₗ⁅ℝ⁆
      strictUpperTriangular ℝ n :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, NM))
    (G := upperUnitriangularGroup n ℝ)
    BoundarylessManifold.isInteriorPoint).symm.trans
    (upperUnitriangularLieEquiv n)

/-- The Lie algebra of left-invariant derivations on `U_n(ℝ)` is nilpotent. -/
instance instIsNilpotentLeftInvariantDerivationUpperUnitriangular :
    LieRing.IsNilpotent (LeftInvariantDerivation 𝓘(ℝ, NM) (upperUnitriangularGroup n ℝ)) :=
  Function.Injective.lieModuleIsNilpotent (R := ℝ)
    (f := (upperUnitriangularLieEquiv n).toLieHom)
    (g := (upperUnitriangularLieEquiv n).toLinearEquiv.toLinearMap)
    (fun X Y ↦ ((upperUnitriangularLieEquiv n).map_lie X Y).symm)
    (upperUnitriangularLieEquiv n).injective

/-- The tangent Lie algebra `GroupLieAlgebra` of `U_n(ℝ)` is nilpotent. -/
instance instIsNilpotentGroupLieAlgebraUpperUnitriangular :
    LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ, NM) (upperUnitriangularGroup n ℝ)) :=
  Function.Injective.lieModuleIsNilpotent (R := ℝ)
    (f := (upperUnitriangularGroupLieAlgebraLieEquiv n).toLieHom)
    (g := (upperUnitriangularGroupLieAlgebraLieEquiv n).toLinearEquiv.toLinearMap)
    (fun X Y ↦ ((upperUnitriangularGroupLieAlgebraLieEquiv n).map_lie X Y).symm)
    (upperUnitriangularGroupLieAlgebraLieEquiv n).injective

end Lie

/-! ### Section 4: The Integral Subgroup `U_n(ℤ)` as a Uniform Lattice in `U_n(ℝ)` -/

section IntegralUniformLattice

/-- The integral upper-unitriangular subgroup `U_n(ℤ) ≤ U_n(ℝ)`, defined as the image of
`upperUnitriangularGroup n ℤ` under the canonical ring inclusion `ℤ → ℝ`. -/
def integralUpperUnitriangularSubgroup (n : Type*) [Fintype n] [LinearOrder n] :
    Subgroup (upperUnitriangularGroup n ℝ) :=
  (UpperUnitriangularGroup.map (m := n) (Int.castRingHom ℝ)).range

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- An element of `U_n(ℝ)` lies in `U_n(ℤ)` if and only if all its matrix entries are integers. -/
theorem mem_integralUpperUnitriangularSubgroup_iff (g : upperUnitriangularGroup n ℝ) :
    g ∈ integralUpperUnitriangularSubgroup n ↔
      ∀ i j : n, ∃ z : ℤ, ((g : GL n ℝ) : Matrix n n ℝ) i j = (z : ℝ) := by
  constructor
  · rintro ⟨h, rfl⟩ i j
    refine ⟨((h : GL n ℤ) : Matrix n n ℤ) i j, ?_⟩
    rw [UpperUnitriangularGroup.map_apply]
    simp [Int.castRingHom]
  · intro h
    choose M hM using h
    let M' : Matrix n n ℤ := Matrix.of M
    have hMunitri : M'.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hji ↦ Int.cast_injective (α := ℝ) ?_,
        fun i ↦ Int.cast_injective (α := ℝ) ?_⟩
      · change (M i j : ℝ) = (0 : ℤ)
        rw [← hM i j, Int.cast_zero]
        exact (UpperUnitriangularGroup.isUpperUnitriangular g).isUpperTriangular hji
      · change (M i i : ℝ) = (1 : ℤ)
        rw [← hM i i, Int.cast_one]
        exact UpperUnitriangularGroup.apply_diag g i
    refine ⟨⟨hMunitri.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hMunitri⟩, ?_⟩
    ext i j _
    rw [UpperUnitriangularGroup.map_apply]
    simpa [Int.castRingHom, M'] using (hM i j).symm

/-- An element of `U_n(ℝ)` lies in `U_n(ℤ)` if and only if all entries strictly above the diagonal
are integers. -/
theorem mem_integralUpperUnitriangularSubgroup_iff_strict (g : upperUnitriangularGroup n ℝ) :
    g ∈ integralUpperUnitriangularSubgroup n ↔
      ∀ i j : n, i < j → ∃ z : ℤ, ((g : GL n ℝ) : Matrix n n ℝ) i j = (z : ℝ) := by
  rw [mem_integralUpperUnitriangularSubgroup_iff]
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [(UpperUnitriangularGroup.isUpperUnitriangular g).isUpperTriangular hij]⟩

/-- The canonical inclusion `U_n(ℤ) → U_n(ℝ)` is injective. -/
theorem injective_map_intCast :
    Function.Injective (UpperUnitriangularGroup.map (m := n) (Int.castRingHom ℝ)) := by
  intro g h hgh
  ext i j _
  have hent := congrArg
    (fun x : upperUnitriangularGroup n ℝ ↦ ((x : GL n ℝ) : Matrix n n ℝ) i j) hgh
  rw [UpperUnitriangularGroup.map_apply, UpperUnitriangularGroup.map_apply] at hent
  exact Int.cast_injective hent

variable (n) in
/-- Group isomorphism identifying `upperUnitriangularGroup n ℤ` with
`integralUpperUnitriangularSubgroup n`. -/
def integralUpperUnitriangularMulEquiv :
    upperUnitriangularGroup n ℤ ≃* integralUpperUnitriangularSubgroup n :=
  MulEquiv.ofBijective
    ((UpperUnitriangularGroup.map (m := n) (Int.castRingHom ℝ)).rangeRestrict)
    ⟨fun _ _ h ↦ injective_map_intCast (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩

/-- `integralUpperUnitriangularMulEquiv` coerces into `U_n(ℝ)` as `UpperUnitriangularGroup.map`. -/
@[simp]
theorem coe_integralUpperUnitriangularMulEquiv_apply (g : upperUnitriangularGroup n ℤ) :
    (integralUpperUnitriangularMulEquiv n g : upperUnitriangularGroup n ℝ) =
      UpperUnitriangularGroup.map (Int.castRingHom ℝ) g := by
  rfl

/-- The integral upper-unitriangular subgroup `U_n(ℤ)` is discrete in `U_n(ℝ)`. -/
instance instDiscreteTopologyIntegralUpperUnitriangularSubgroup :
    DiscreteTopology (integralUpperUnitriangularSubgroup n) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  let U : Set (upperUnitriangularGroup n ℝ) :=
    ⋂ i : n, ⋂ j : n,
      (fun x : upperUnitriangularGroup n ℝ ↦ ((x : GL n ℝ) : Matrix n n ℝ) i j) ⁻¹'
        Metric.ball ((((g : upperUnitriangularGroup n ℝ) : GL n ℝ) : Matrix n n ℝ) i j) 1
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      Metric.isOpen_ball.preimage
        ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)
  have hpre : (Subtype.val : integralUpperUnitriangularSubgroup n → _) ⁻¹' U = {g} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_iInter, Metric.mem_ball, Real.dist_eq,
      Set.mem_singleton_iff, U]
    constructor
    · intro hlt
      apply Subtype.ext
      ext i j _
      obtain ⟨a, ha⟩ := (mem_integralUpperUnitriangularSubgroup_iff h.1).mp h.2 i j
      obtain ⟨b, hb⟩ := (mem_integralUpperUnitriangularSubgroup_iff g.1).mp g.2 i j
      have hdiff := hlt i j
      rw [ha, hb, ← Int.cast_sub] at hdiff
      have hzero : a - b = 0 := by
        have h1 : (|a - b| : ℝ) < 1 := by simpa using hdiff
        have h2 : |a - b| < (1 : ℤ) := by exact_mod_cast h1
        have hnn : 0 ≤ |a - b| := abs_nonneg (a - b)
        exact abs_eq_zero.mp (by omega)
      rw [ha, hb, sub_eq_zero.mp hzero]
    · rintro rfl i j
      simp
  rw [← hpre]
  exact hU.preimage continuous_subtype_val

/-- Elementary integer transvection `I + z · E_{i,j}` in `U_k(ℝ)` for `i < j`. -/
private def transvectionInt {k : ℕ} {i j : Fin k} (hij : i < j) (z : ℤ) :
    upperUnitriangularGroup (Fin k) ℝ :=
  have hunitri : (1 + Matrix.single i j (z : ℝ)).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
    · have hba' : b < a := hba
      simp only [Matrix.add_apply, Matrix.one_apply_ne hba'.ne', zero_add, Matrix.single_apply,
        ite_eq_right_iff, and_imp]
      rintro rfl rfl
      exact absurd hba' hij.not_gt
    · simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, add_eq_left,
        ite_eq_right_iff, and_imp]
      rintro rfl hji
      exact absurd hji.symm hij.ne
  ⟨hunitri.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hunitri⟩

private lemma coe_transvectionInt {k : ℕ} {i j : Fin k} (hij : i < j) (z : ℤ) :
    ((transvectionInt hij z : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) =
      1 + Matrix.single i j (z : ℝ) :=
  Matrix.IsUpperUnitriangular.coe_toGL _

private lemma transvectionInt_mem {k : ℕ} {i j : Fin k} (hij : i < j) (z : ℤ) :
    transvectionInt hij z ∈ integralUpperUnitriangularSubgroup (Fin k) := by
  rw [mem_integralUpperUnitriangularSubgroup_iff]
  intro a b
  rw [coe_transvectionInt]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> [exact ⟨1 + z, by push_cast; rfl⟩; exact ⟨1, by simp⟩;
    exact ⟨z, by simp⟩; exact ⟨0, by simp⟩]

private lemma mul_transvectionInt_apply {k : ℕ} (g : upperUnitriangularGroup (Fin k) ℝ)
    {i j : Fin k} (hij : i < j) (z : ℤ) (r s : Fin k) :
    (((g * transvectionInt hij z : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) r s =
      ((g : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) r s +
        if s = j then ((g : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) r i * (z : ℝ) else 0 := by
  have hmul : (((g * transvectionInt hij z : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
      Matrix (Fin k) (Fin k) ℝ) =
      ((g : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) * (1 + Matrix.single i j (z : ℝ)) := by
    simp [coe_transvectionInt]
  rw [hmul, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Matrix.single_apply, eq_comm]
  · intro l _ hli
    simp [Ne.symm hli]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private def unitBoxFin (k : ℕ) : Set (upperUnitriangularGroup (Fin k) ℝ) :=
  {x | ∀ i j : Fin k, i < j →
    ((x : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) i j ∈ Set.Icc (0 : ℝ) 1}

private lemma isCompact_unitBoxFin (k : ℕ) : IsCompact (unitBoxFin k) := by
  let f : ({p : Fin k × Fin k // p.1 < p.2} → ℝ) → upperUnitriangularGroup (Fin k) ℝ := fun a ↦
    have hunitri :
        (Matrix.of fun i j : Fin k ↦
          if h : i < j then a ⟨(i, j), h⟩ else if i = j then 1 else 0).IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      exact ⟨fun i j hji ↦ by
        have h : j < i := hji
        simp [not_lt.mpr h.le, h.ne'], fun _ ↦ by simp⟩
    ⟨hunitri.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hunitri⟩
  have hf_val (a : {p : Fin k × Fin k // p.1 < p.2} → ℝ) (i j : Fin k) :
      ((f a : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) i j =
        if h : i < j then a ⟨(i, j), h⟩ else if i = j then 1 else 0 := by
    simp [f]
  have hf_cont : Continuous f := by
    rw [UpperUnitriangularGroup.continuous_iff]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rw [show (fun a ↦ ((f a : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) i j) =
      fun a ↦ if h : i < j then a ⟨(i, j), h⟩ else if i = j then (1 : ℝ) else 0 from
      funext fun a ↦ hf_val a i j]
    by_cases hij : i < j
    · simpa [hij] using continuous_apply (⟨(i, j), hij⟩ : {p : Fin k × Fin k // p.1 < p.2})
    · simp [hij, continuous_const]
  have himg : f '' (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) = unitBoxFin k := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩ i j hij
      simpa [hf_val, hij] using ha ⟨(i, j), hij⟩ (Set.mem_univ _)
    · intro hx
      refine ⟨fun p ↦ ((x : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) p.1.1 p.1.2,
        fun p _ ↦ hx p.1.1 p.1.2 p.2, ?_⟩
      ext i j hij
      simp [hf_val, hij]
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hf_cont

private lemma reduce_superdiagonal_fin (k m : ℕ) (g₁ : upperUnitriangularGroup (Fin k) ℝ) :
    ∃ δ ∈ integralUpperUnitriangularSubgroup (Fin k),
      (∀ i j : Fin k, i < j → (j : ℕ) - (i : ℕ) < m →
        (((g₁ * δ : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
          Matrix (Fin k) (Fin k) ℝ) i j =
          ((g₁ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) i j) ∧
      (∀ i j : Fin k, i < j → (j : ℕ) - (i : ℕ) = m →
        (((g₁ * δ : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
          Matrix (Fin k) (Fin k) ℝ) i j ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  let T : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (p.2 : ℕ) - (p.1 : ℕ) = m
  suffices hfin : ∀ S : Finset (Fin k × Fin k), S ⊆ T →
      ∃ δ ∈ integralUpperUnitriangularSubgroup (Fin k),
        (∀ i j : Fin k, i < j → (j : ℕ) - (i : ℕ) < m →
          (((g₁ * δ : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
            Matrix (Fin k) (Fin k) ℝ) i j =
            ((g₁ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) i j) ∧
        (∀ p ∈ S,
          (((g₁ * δ : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
            Matrix (Fin k) (Fin k) ℝ) p.1 p.2 ∈ Set.Icc (0 : ℝ) 1) by
    obtain ⟨δ, hδ, hpres, hbox⟩ := hfin T Finset.Subset.rfl
    exact ⟨δ, hδ, hpres, fun i j hij heq ↦
      hbox (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, heq⟩)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ ↦ ⟨1, one_mem _, by simp, fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩
  | @insert p S' hpS' ihS =>
    intro hST
    have hpT := Finset.mem_filter.mp (hST (Finset.mem_insert_self p S'))
    have hp_lt : p.1 < p.2 := hpT.2.1
    have hp_diff : (p.2 : ℕ) - (p.1 : ℕ) = m := hpT.2.2
    obtain ⟨δ', hδ', hpres, hbox⟩ := ihS ((Finset.subset_insert p S').trans hST)
    set g₂ := g₁ * δ'
    let z : ℤ := -Int.floor (((g₂ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) p.1 p.2)
    let e := transvectionInt hp_lt z
    refine ⟨δ' * e, mul_mem hδ' (transvectionInt_mem hp_lt z), ?_, ?_⟩
    · intro i j hij hdiff
      rw [← mul_assoc]
      change (((g₂ * e : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) i j = _
      rw [mul_transvectionInt_apply g₂ hp_lt z i j]
      have hterm : (if j = p.2 then
          ((g₂ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) i p.1 * (z : ℝ) else 0) = 0 := by
        split_ifs with hjp
        · have hpi : p.1 < i :=
            Fin.lt_def.mpr (by have := congrArg Fin.val hjp; exact by omega)
          rw [(UpperUnitriangularGroup.isUpperUnitriangular g₂).isUpperTriangular hpi, zero_mul]
        · rfl
      rw [hterm, add_zero]
      exact hpres i j hij hdiff
    · intro q hq
      rw [← mul_assoc]
      change (((g₂ * e : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) q.1 q.2 ∈ Set.Icc (0 : ℝ) 1
      rcases Finset.mem_insert.mp hq with rfl | hqS'
      · rw [mul_transvectionInt_apply g₂ hp_lt z q.1 q.2]
        simp only [↓reduceIte, UpperUnitriangularGroup.apply_diag, one_mul, z, Int.cast_neg,
          ← sub_eq_add_neg]
        rw [← Int.fract]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · have hqT := Finset.mem_filter.mp (hST (Finset.mem_insert_of_mem hqS'))
        have hq2 : q.2 ≠ p.2 := fun h2 ↦ hpS' <| by
          have h1 : q.1 = p.1 := Fin.ext (by
            have := congrArg Fin.val h2; have := hqT.2.1; have := hqT.2.2; omega)
          exact (Prod.ext h1 h2) ▸ hqS'
        rw [mul_transvectionInt_apply g₂ hp_lt z q.1 q.2, ite_eq_right hq2, add_zero]
        exact hbox q hqS'

private lemma unitBoxFin_mul_integral_eq_univ (k : ℕ) :
    unitBoxFin k * (integralUpperUnitriangularSubgroup (Fin k) : Set _) = Set.univ := by
  have hstep : ∀ m : ℕ, ∀ g : upperUnitriangularGroup (Fin k) ℝ,
      ∃ γ ∈ integralUpperUnitriangularSubgroup (Fin k),
        ∀ i j : Fin k, i < j → (j : ℕ) - (i : ℕ) < m →
          (((g * γ : upperUnitriangularGroup (Fin k) ℝ) : GL (Fin k) ℝ) :
            Matrix (Fin k) (Fin k) ℝ) i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨1, one_mem _, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro g
      obtain ⟨γ₀, hγ₀, hg₀⟩ := ih g
      obtain ⟨δ, hδ, hpres, hbox⟩ := reduce_superdiagonal_fin k m (g * γ₀)
      refine ⟨γ₀ * δ, mul_mem hγ₀ hδ, fun i j hij hlt ↦ ?_⟩
      rw [← mul_assoc]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · rw [hpres i j hij hlt']; exact hg₀ i j hij hlt'
      · exact hbox i j hij heq
  rw [Set.eq_univ_iff_forall]
  intro g
  obtain ⟨γ, hγ, hgγ⟩ := hstep k g
  exact Set.mem_mul.mpr ⟨g * γ, fun i j hij ↦ hgγ i j hij (by omega),
    γ⁻¹, inv_mem hγ, by simp [mul_assoc]⟩

end IntegralUniformLattice

end TauCeti

namespace OrderIso

open TauCeti

/-- Order-preserving reindexing of upper-unitriangular groups over a topological ring as a
topological group isomorphism. -/
def reindexUpperUnitriangularGroupContinuousMulEquiv {m m' : Type*} [Fintype m] [Fintype m']
    [LinearOrder m] [LinearOrder m'] (e : m ≃o m') (R : Type*) [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    upperUnitriangularGroup m R ≃ₜ* upperUnitriangularGroup m' R where
  toMulEquiv := e.reindexUpperUnitriangularGroup R
  continuous_toFun := by
    rw [UpperUnitriangularGroup.continuous_iff]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun g : upperUnitriangularGroup m R ↦
      ((e.reindexUpperUnitriangularGroup R g : GL m' R) : Matrix m' m' R) i j
    simp_rw [coe_reindexUpperUnitriangularGroup, Matrix.submatrix_apply]
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem (e.symm i) (e.symm j)
  continuous_invFun := by
    rw [UpperUnitriangularGroup.continuous_iff]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun g : upperUnitriangularGroup m' R ↦
      (((e.reindexUpperUnitriangularGroup R).symm g : GL m R) : Matrix m m R) i j
    simp_rw [← reindexUpperUnitriangularGroup_symm, coe_reindexUpperUnitriangularGroup,
      Matrix.submatrix_apply]
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem (e i) (e j)

/-- The underlying `MulEquiv` of `reindexUpperUnitriangularGroupContinuousMulEquiv` is
`reindexUpperUnitriangularGroup`. -/
@[simp]
theorem coe_reindexUpperUnitriangularGroupContinuousMulEquiv {m m' : Type*} [Fintype m]
    [Fintype m'] [LinearOrder m] [LinearOrder m'] (e : m ≃o m') (R : Type*) [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    (e.reindexUpperUnitriangularGroupContinuousMulEquiv R :
      upperUnitriangularGroup m R ≃* upperUnitriangularGroup m' R) =
      e.reindexUpperUnitriangularGroup R := by
  rfl

end OrderIso

namespace TauCeti

section CocompactAndUniformLattice

variable {n : Type*} [Fintype n] [LinearOrder n]

private lemma map_integralUpperUnitriangularSubgroup_reindex {m m' : Type*} [Fintype m]
    [Fintype m'] [LinearOrder m] [LinearOrder m'] (e : m ≃o m') :
    (integralUpperUnitriangularSubgroup m).map
        (e.reindexUpperUnitriangularGroupContinuousMulEquiv ℝ).toMonoidHom =
      integralUpperUnitriangularSubgroup m' := by
  ext g
  simp only [Subgroup.mem_map, mem_integralUpperUnitriangularSubgroup_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩ i j
    change ∃ z : ℤ, ((e.reindexUpperUnitriangularGroup ℝ h : GL m' ℝ) : Matrix m' m' ℝ) i j = z
    rw [OrderIso.coe_reindexUpperUnitriangularGroup, Matrix.submatrix_apply]
    exact hh (e.symm i) (e.symm j)
  · intro hg
    refine ⟨(e.reindexUpperUnitriangularGroupContinuousMulEquiv ℝ).symm g, fun i j ↦ ?_,
      (e.reindexUpperUnitriangularGroupContinuousMulEquiv ℝ).apply_symm_apply g⟩
    change ∃ z : ℤ,
      (((e.reindexUpperUnitriangularGroup ℝ).symm g : GL m ℝ) : Matrix m m ℝ) i j = z
    rw [← OrderIso.reindexUpperUnitriangularGroup_symm,
      OrderIso.coe_reindexUpperUnitriangularGroup, Matrix.submatrix_apply]
    exact hg (e i) (e j)

/-- The integral upper-unitriangular subgroup `U_n(ℤ)` is cocompact in `U_n(ℝ)` for every finite
linearly ordered index type `n`. -/
instance instIsCocompactIntegralUpperUnitriangularSubgroup :
    (integralUpperUnitriangularSubgroup n).IsCocompact := by
  have hfin : (integralUpperUnitriangularSubgroup (Fin (Fintype.card n))).IsCocompact :=
    Subgroup.IsCocompact.of_isCompact_mul_eq_univ
      (isCompact_unitBoxFin (Fintype.card n))
      (unitBoxFin_mul_integral_eq_univ (Fintype.card n))
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  rw [← map_integralUpperUnitriangularSubgroup_reindex e]
  exact (Subgroup.isCocompact_map_continuousMulEquiv_iff
    (e.reindexUpperUnitriangularGroupContinuousMulEquiv ℝ) _).mpr hfin

/-- The integral upper-unitriangular subgroup `U_n(ℤ)` is a uniform lattice in `U_n(ℝ)` for every
finite linearly ordered index type `n`. -/
instance instIsUniformLatticeIntegralUpperUnitriangularSubgroup :
    (integralUpperUnitriangularSubgroup n).IsUniformLattice where
  toIsCocompact := inferInstance
  discreteTopology := inferInstance

/-- Non-vacuity witness: the Heisenberg uniform lattice `U_3(ℤ) ≤ U_3(ℝ)` contains a nontrivial
element and is a proper subgroup of `U_3(ℝ)`. -/
theorem exists_mem_and_not_mem_integralUpperUnitriangularSubgroup_fin3 :
    (∃ g : upperUnitriangularGroup (Fin 3) ℝ,
        g ≠ 1 ∧ g ∈ integralUpperUnitriangularSubgroup (Fin 3)) ∧
      (∃ h : upperUnitriangularGroup (Fin 3) ℝ,
        h ∉ integralUpperUnitriangularSubgroup (Fin 3)) := by
  refine ⟨⟨transvectionInt (show (0 : Fin 3) < 1 by decide) 1, ?_,
      transvectionInt_mem (show (0 : Fin 3) < 1 by decide) 1⟩, ?_⟩
  · intro h
    have hent := congrArg (fun x : upperUnitriangularGroup (Fin 3) ℝ ↦
      ((x : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
    rw [coe_transvectionInt] at hent
    norm_num [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at hent
  · have hunitri :
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
          Matrix.single 0 1 ((1 : ℝ) / 2)).IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases a <;> simp
    refine ⟨⟨hunitri.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hunitri⟩, ?_⟩
    rw [mem_integralUpperUnitriangularSubgroup_iff]
    rintro h
    obtain ⟨z, hz⟩ := h 0 1
    have hz' : ((1 : ℝ) / 2) = (z : ℝ) := by
      simpa [Matrix.IsUpperUnitriangular.coe_toGL, Matrix.single_apply] using hz
    have h2 : ((1 : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2z : (1 : ℤ) = 2 * z := Int.cast_injective h2
    omega

end CocompactAndUniformLattice

end TauCeti
