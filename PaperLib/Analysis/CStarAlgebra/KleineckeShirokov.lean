/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Derivation.SingerWermer
import TauCeti.Analysis.Normed.Algebra.Jacobson
import TauCeti.Analysis.Normed.Algebra.SeparatingIdeal.Derivation

/-!
# The Kleinecke--Shirokov Theorem, Jacobson Semisimplicity, and $C^*$-Algebra Commutativity

This module develops noncommutative iterated derivation identities, the Kleinecke--Shirokov
quasinilpotence theorem for bounded derivations and inner commutators (Kleinecke 1957, Shirokov
1956), Jacobson semisimplicity and automatic continuity on unital and nonunital $C^*$-algebras,
Lie-triple-system linearization without characteristic-$2$ or ternary-closure hypotheses, and the
positive-cone double-commutator commutativity criterion for unital $C^*$-algebras, together with
explicit finite-dimensional matrix and dual-number sharpness witnesses.

## Main declarations

* Noncommutative iterated derivations:
  `PaperLib.AddMonoidHom.iterate_map_mul_of_leibniz`,
  `PaperLib.AddMonoidHom.iterate_map_pow_eq_zero_of_lt`,
  `PaperLib.AddMonoidHom.iterate_map_pow_eq_factorial_smul`,
  `PaperLib.LinearMap.iterate_map_mul_of_derivation`,
  `PaperLib.LinearMap.iterate_map_pow_eq_zero_of_lt`,
  `PaperLib.LinearMap.iterate_map_pow_eq_factorial_smul`,
  `PaperLib.iterate_lie_mul`, `PaperLib.iterate_lie_pow_eq_zero_of_lt`,
  `PaperLib.iterate_lie_pow_eq_factorial_smul`.
* The Kleinecke--Shirokov theorem:
  `PaperLib.ContinuousLinearMap.factorial_mul_norm_pow_apply_le_of_derivation`,
  `PaperLib.ContinuousLinearMap.isQuasinilpotent_apply_of_derivation_apply_eq_zero`,
  `PaperLib.ContinuousLinearMap.gelfandRadius_apply_eq_zero_of_derivation_apply_eq_zero`,
  `PaperLib.ContinuousLinearMap.spectralRadius_apply_eq_zero_of_derivation_apply_eq_zero`,
  `PaperLib.ContinuousLinearMap.spectrum_apply_subset_singleton_zero_of_derivation_apply_eq_zero`,
  `PaperLib.ContinuousLinearMap.spectrum_apply_eq_singleton_zero_of_derivation_apply_eq_zero`,
  `PaperLib.isQuasinilpotent_lie_of_lie_lie_eq_zero`,
  `PaperLib.gelfandRadius_lie_eq_zero_of_lie_lie_eq_zero`,
  `PaperLib.spectralRadius_lie_eq_zero_of_lie_lie_eq_zero`,
  `PaperLib.spectrum_lie_subset_singleton_zero_of_lie_lie_eq_zero`,
  `PaperLib.spectrum_lie_eq_singleton_zero_of_lie_lie_eq_zero`.
* Jacobson semisimplicity and automatic continuity on $C^*$-algebras:
  `PaperLib.CStarAlgebra.jacobson_eq_bot`,
  `PaperLib.NonUnitalCStarAlgebra.nonUnitalJacobson_eq_bot`,
  `PaperLib.LinearMap.continuous_of_derivation_of_nonUnitalCStarAlgebra`,
  `PaperLib.LinearMap.isQuasinilpotent_apply_of_derivation_apply_eq_zero`,
  `PaperLib.LinearMap.eq_zero_of_derivation_of_nonUnitalCommCStarAlgebra`,
  `PaperLib.LinearMap.eq_zero_of_derivation_of_commCStarAlgebra`.
* Lie-triple linearization and positive-cone commutativity:
  `PaperLib.Ring.three_nsmul_lie_lie_eq`, `PaperLib.Submodule.lie_lie_eq_zero_of_sub_eq_zero`,
  `PaperLib.Submodule.lie_lie_eq_zero_of_sub_eq_zero_of_charZero`,
  `PaperLib.IsSelfAdjoint.commute_of_lie_lie_eq_zero`,
  `PaperLib.CStarAlgebra.mul_comm_of_forall_isStrictlyPositive_lie_lie_eq_zero`,
  `PaperLib.CStarAlgebra.mul_comm_iff_forall_isStrictlyPositive_lie_lie_eq_zero`.
* Concrete witnesses and sharpness:
  `PaperLib.Matrix.lie_lie_single_eq_zero_and_isQuasinilpotent_and_lie_ne_zero`,
  `PaperLib.Matrix.exists_isStrictlyPositive_lie_lie_ne_zero`,
  `PaperLib.TrivSqZeroExt.inr_one_mem_jacobson`, `PaperLib.TrivSqZeroExt.jacobson_ne_bot`.
-/

public section

open Filter Topology
open scoped ComplexStarModule

namespace PaperLib

/-! ### 1. Noncommutative iterated derivations -/

namespace AddMonoidHom

section NonUnital

variable {A : Type*} [NonUnitalNonAssocSemiring A]

private lemma iterate_map_zero_apply (D : A →+ A) (k : ℕ) : D^[k] (0 : A) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_apply_eq_zero_of_two_le (D : A →+ A) {x : A} (hx : D (D x) = 0) {j : ℕ}
    (hj : 2 ≤ j) : D^[j] x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 k, Function.iterate_add_apply]
  simp [Function.iterate_succ_apply', hx]

/-- **Noncommutative iterated Leibniz rule** for an additive endomorphism `D : A →+ A` satisfying
`D (x * y) = D x * y + x * D y`. Neither commutativity nor associativity nor an identity element
is required. -/
theorem iterate_map_mul_of_leibniz (D : A →+ A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) (m : ℕ) (x y : A) :
    D^[m] (x * y) = ∑ j ∈ Finset.range (m + 1), m.choose j • (D^[j] x * D^[m - j] y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, hD, nsmul_add, Finset.sum_add_distrib]
    have hR : ∑ j ∈ Finset.range (m + 2), (m + 1).choose j • (D^[j] x * D^[m + 1 - j] y) =
        D^[0] x * D^[m + 1] y +
        (∑ j ∈ Finset.range (m + 1), m.choose j • (D^[j + 1] x * D^[m - j] y) +
          ∑ j ∈ Finset.range (m + 1), m.choose (j + 1) • (D^[j + 1] x * D^[m - j] y)) := by
      rw [Finset.sum_range_succ' _ (m + 1), Nat.choose_zero_right, one_smul, Nat.sub_zero, add_comm]
      congr 1
      simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, add_smul, Finset.sum_add_distrib]
    rw [hR]
    have hshift : ∑ j ∈ Finset.range (m + 1), m.choose j • (D^[j] x * D (D^[m - j] y)) =
        D^[0] x * D^[m + 1] y +
        ∑ j ∈ Finset.range (m + 1), m.choose (j + 1) • (D^[j + 1] x * D^[m - j] y) := by
      rw [Finset.sum_range_succ' _ m, Nat.choose_zero_right, one_smul, Nat.sub_zero,
        Function.iterate_succ_apply', add_comm]
      congr 1
      rw [Finset.sum_range_succ _ m, Nat.choose_succ_self, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [← Function.iterate_succ_apply' (⇑D) (m - (j + 1)) y, Nat.succ_eq_add_one,
        show m - (j + 1) + 1 = m - j by omega]
    have hleft : ∑ j ∈ Finset.range (m + 1), m.choose j • (D (D^[j] x) * D^[m - j] y) =
        ∑ j ∈ Finset.range (m + 1), m.choose j • (D^[j + 1] x * D^[m - j] y) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Function.iterate_succ_apply']
    rw [hleft, hshift]
    abel

end NonUnital

section Unital

variable {A : Type*} [Ring A]

private lemma map_one_eq_zero_of_leibniz (D : A →+ A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) : D 1 = 0 := by
  have h1 : D 1 + 0 = D 1 + D 1 := by simpa using hD 1 1
  exact (add_left_cancel h1).symm

private lemma iterate_map_one_eq_zero_of_pos (D : A →+ A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) {m : ℕ} (hm : 0 < m) : D^[m] 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Function.iterate_succ_apply, map_one_eq_zero_of_leibniz D hD, iterate_map_zero_apply]

/-- **Vanishing above the degree**: if an additive derivation `D : A →+ A` of a unital associative
ring `A` satisfies `D (D x) = 0`, then `D^[m] (x ^ n) = 0` whenever `n < m`. -/
theorem iterate_map_pow_eq_zero_of_lt (D : A →+ A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    ∀ {n m : ℕ}, n < m → D^[m] (x ^ n) = 0
  | 0, m, hnm => by
    rw [pow_zero]
    exact iterate_map_one_eq_zero_of_pos D hD hnm
  | n + 1, m, hnm => by
    rw [pow_succ', iterate_map_mul_of_leibniz D hD m x (x ^ n)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_ge j 2 with hj2 | hj2
    · rw [iterate_map_pow_eq_zero_of_lt D hD hx (by omega), mul_zero, smul_zero]
    · rw [iterate_apply_eq_zero_of_two_le D hx hj2, zero_mul, smul_zero]

/-- **Diagonal factorial power identity**: if an additive derivation `D : A →+ A` of a unital
associative ring `A` satisfies `D (D x) = 0`, then `D^[n] (x ^ n) = n.factorial • (D x) ^ n` for
all `n : ℕ`. -/
theorem iterate_map_pow_eq_factorial_smul (D : A →+ A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) (n : ℕ) :
    D^[n] (x ^ n) = n.factorial • (D x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', iterate_map_mul_of_leibniz D hD (n + 1) x (x ^ n)]
    rw [Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Function.iterate_one, Nat.add_sub_cancel, ih,
        mul_smul_comm, smul_smul, ← pow_succ', ← Nat.factorial_succ]
    · intro j hj hne
      have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [Nat.sub_zero, iterate_map_pow_eq_zero_of_lt D hD hx (Nat.lt_succ_self n),
          mul_zero, smul_zero]
      · rw [iterate_apply_eq_zero_of_two_le D hx (by omega), zero_mul, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

end Unital

end AddMonoidHom

namespace LinearMap

section NonUnital

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- **Noncommutative iterated Leibniz rule** for a linear map `D : A →ₗ[R] A` satisfying
`D (x * y) = D x * y + x * D y`. -/
theorem iterate_map_mul_of_derivation (D : A →ₗ[R] A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) (m : ℕ) (x y : A) :
    D^[m] (x * y) = ∑ j ∈ Finset.range (m + 1), m.choose j • (D^[j] x * D^[m - j] y) :=
  AddMonoidHom.iterate_map_mul_of_leibniz D.toAddMonoidHom hD m x y

end NonUnital

section Unital

variable {R A : Type*} [Semiring R] [Ring A] [Module R A]

/-- **Vanishing above the degree** for a linear derivation `D : A →ₗ[R] A`: if `D (D x) = 0` and
`n < m`, then `D^[m] (x ^ n) = 0`. -/
theorem iterate_map_pow_eq_zero_of_lt (D : A →ₗ[R] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) {n m : ℕ}
    (hnm : n < m) : D^[m] (x ^ n) = 0 :=
  AddMonoidHom.iterate_map_pow_eq_zero_of_lt D.toAddMonoidHom hD hx hnm

/-- **Diagonal factorial power identity** for a linear derivation `D : A →ₗ[R] A`: if
`D (D x) = 0`, then `D^[n] (x ^ n) = n.factorial • (D x) ^ n` for all `n : ℕ`. -/
theorem iterate_map_pow_eq_factorial_smul (D : A →ₗ[R] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) (n : ℕ) :
    D^[n] (x ^ n) = n.factorial • (D x) ^ n :=
  AddMonoidHom.iterate_map_pow_eq_factorial_smul D.toAddMonoidHom hD hx n

end Unital

end LinearMap

section InnerCommutatorAlgebraic

variable {A : Type*} [Ring A]

private def adRightAddMonoidHom (y : A) : A →+ A where
  toFun z := ⁅z, y⁆
  map_zero' := by simp [Ring.lie_def]
  map_add' u v := by simp only [Ring.lie_def]; noncomm_ring

private lemma adRightAddMonoidHom_leibniz (y u v : A) :
    adRightAddMonoidHom y (u * v) =
      adRightAddMonoidHom y u * v + u * adRightAddMonoidHom y v := by
  change ⁅u * v, y⁆ = ⁅u, y⁆ * v + u * ⁅v, y⁆
  simp only [Ring.lie_def]
  noncomm_ring

/-- **Iterated Leibniz rule for the inner commutator** `z ↦ ⁅z, y⁆ = z * y - y * z` in any
associative ring `A`. -/
theorem iterate_lie_mul (y : A) (m : ℕ) (u v : A) :
    (fun z ↦ ⁅z, y⁆)^[m] (u * v) =
      ∑ j ∈ Finset.range (m + 1),
        m.choose j • ((fun z ↦ ⁅z, y⁆)^[j] u * (fun z ↦ ⁅z, y⁆)^[m - j] v) :=
  AddMonoidHom.iterate_map_mul_of_leibniz (adRightAddMonoidHom y)
    (adRightAddMonoidHom_leibniz y) m u v

/-- **Vanishing above the degree for iterated commutators**: if `⁅⁅x, y⁆, y⁆ = 0` in an associative
ring `A`, then `(fun z ↦ ⁅z, y⁆)^[m] (x ^ n) = 0` whenever `n < m`. -/
theorem iterate_lie_pow_eq_zero_of_lt {x y : A} (hxy : ⁅⁅x, y⁆, y⁆ = 0) {n m : ℕ} (hnm : n < m) :
    (fun z ↦ ⁅z, y⁆)^[m] (x ^ n) = 0 :=
  AddMonoidHom.iterate_map_pow_eq_zero_of_lt (adRightAddMonoidHom y)
    (adRightAddMonoidHom_leibniz y) hxy hnm

/-- **Factorial power identity for iterated commutators**: if `⁅⁅x, y⁆, y⁆ = 0` in an associative
ring `A`, then `(fun z ↦ ⁅z, y⁆)^[n] (x ^ n) = n.factorial • ⁅x, y⁆ ^ n` for every `n : ℕ`. -/
theorem iterate_lie_pow_eq_factorial_smul {x y : A} (hxy : ⁅⁅x, y⁆, y⁆ = 0) (n : ℕ) :
    (fun z ↦ ⁅z, y⁆)^[n] (x ^ n) = n.factorial • ⁅x, y⁆ ^ n :=
  AddMonoidHom.iterate_map_pow_eq_factorial_smul (adRightAddMonoidHom y)
    (adRightAddMonoidHom_leibniz y) hxy n

end InnerCommutatorAlgebraic

/-! ### 2. The Kleinecke--Shirokov theorem -/

private lemma isQuasinilpotent_of_factorial_mul_norm_pow_le {A : Type*} [SeminormedRing A] {a : A}
    {K : ℝ} (h : ∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) * ‖a ^ n‖ ≤ K ^ n) :
    IsQuasinilpotent a := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow, Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set C : ℝ := K / δ
  have hC_tendsto : Tendsto (fun n : ℕ ↦ C ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial C).tendsto_atTop_zero
  have hev := (hC_tendsto.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hn1⟩ := hN n hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hCn : C ^ n < n.factorial := (div_lt_one hfac_pos).mp hlt
  have hKn : K ^ n ≤ (n.factorial : ℝ) * δ ^ n := by
    have hdiv : K ^ n / δ ^ n ≤ n.factorial := by simpa only [C, div_pow] using hCn.le
    exact (div_le_iff₀ (pow_pos hδ n)).mp hdiv
  have hpow_le : ‖a ^ n‖ ≤ δ ^ n :=
    le_of_mul_le_mul_left ((h n hn1).trans hKn) hfac_pos
  have hrpow_le : ‖a ^ n‖ ^ (n : ℝ)⁻¹ ≤ δ := by
    calc ‖a ^ n‖ ^ (n : ℝ)⁻¹
        ≤ (δ ^ n) ^ (n : ℝ)⁻¹ := Real.rpow_le_rpow (norm_nonneg _) hpow_le (by positivity)
      _ = δ := by
        rw [← Real.rpow_natCast δ n, ← Real.rpow_mul hδ.le,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hrpow_le.trans_lt (half_lt_self hε)

namespace ContinuousLinearMap

section NormedSpace

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedSpace 𝕜 A]

private lemma norm_iterate_le (D : A →L[𝕜] A) (n : ℕ) (z : A) :
    ‖D^[n] z‖ ≤ ‖D‖ ^ n * ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (D.le_opNorm (D^[n] z)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg D))

/-- **Factorial norm estimate for bounded derivations**: if `D : A →L[𝕜] A` satisfies the Leibniz
rule on a normed ring `A` over `𝕜` (`ℝ` or `ℂ`) and `D (D x) = 0`, then
`(n.factorial : ℝ) * ‖(D x) ^ n‖ ≤ (‖D‖ * ‖x‖) ^ n` for every `n ≥ 1`. -/
theorem factorial_mul_norm_pow_apply_le_of_derivation (D : A →L[𝕜] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) {n : ℕ}
    (hn : 1 ≤ n) : (n.factorial : ℝ) * ‖(D x) ^ n‖ ≤ (‖D‖ * ‖x‖) ^ n := by
  have hid : D^[n] (x ^ n) = (n.factorial : 𝕜) • (D x) ^ n := by
    change D.toLinearMap^[n] (x ^ n) = (n.factorial : 𝕜) • (D x) ^ n
    rw [LinearMap.iterate_map_pow_eq_factorial_smul D.toLinearMap hD hx n, Nat.cast_smul_eq_nsmul]
    rfl
  have hnorm_lhs : (n.factorial : ℝ) * ‖(D x) ^ n‖ = ‖D^[n] (x ^ n)‖ := by
    rw [hid, norm_smul, RCLike.norm_natCast]
  rw [hnorm_lhs, mul_pow]
  exact (norm_iterate_le D n (x ^ n)).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity))

/-- **Kleinecke--Shirokov theorem for bounded derivations** (Kleinecke 1957, Shirokov 1956): if
`D : A →L[𝕜] A` is a bounded derivation on a normed ring `A` over `𝕜` (`ℝ` or `ℂ`) and `x : A`
satisfies `D (D x) = 0`, then `D x` is quasinilpotent. -/
theorem isQuasinilpotent_apply_of_derivation_apply_eq_zero (D : A →L[𝕜] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    IsQuasinilpotent (D x) :=
  isQuasinilpotent_of_factorial_mul_norm_pow_le fun _ hn ↦
    factorial_mul_norm_pow_apply_le_of_derivation D hD hx hn

/-- Gelfand-radius form of the Kleinecke--Shirokov theorem: `D (D x) = 0` implies
`gelfandRadius (D x) = 0` for any bounded derivation `D : A →L[𝕜] A`. -/
theorem gelfandRadius_apply_eq_zero_of_derivation_apply_eq_zero (D : A →L[𝕜] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    gelfandRadius (D x) = 0 :=
  isQuasinilpotent_apply_of_derivation_apply_eq_zero D hD hx

end NormedSpace

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Spectral-radius Kleinecke--Shirokov theorem**: in a complex Banach algebra `A`, if a bounded
derivation `D : A →L[ℂ] A` satisfies `D (D x) = 0`, then `spectralRadius ℂ (D x) = 0`. -/
theorem spectralRadius_apply_eq_zero_of_derivation_apply_eq_zero (D : A →L[ℂ] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    spectralRadius ℂ (D x) = 0 :=
  isQuasinilpotent_iff_spectralRadius_eq_zero.mp
    (isQuasinilpotent_apply_of_derivation_apply_eq_zero D hD hx)

/-- **Spectrum inclusion form of the Kleinecke--Shirokov theorem**: in a complex Banach algebra `A`,
if a bounded derivation `D : A →L[ℂ] A` satisfies `D (D x) = 0`, then
`spectrum ℂ (D x) ⊆ {0}`. -/
theorem spectrum_apply_subset_singleton_zero_of_derivation_apply_eq_zero (D : A →L[ℂ] A)
    (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    spectrum ℂ (D x) ⊆ {0} :=
  isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp
    (isQuasinilpotent_apply_of_derivation_apply_eq_zero D hD hx)

/-- In a nontrivial complex Banach algebra `A`, if a bounded derivation `D : A →L[ℂ] A` satisfies
`D (D x) = 0`, then `spectrum ℂ (D x) = {0}`. -/
theorem spectrum_apply_eq_singleton_zero_of_derivation_apply_eq_zero [Nontrivial A]
    (D : A →L[ℂ] A) (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    spectrum ℂ (D x) = {0} := by
  have hsub := spectrum_apply_subset_singleton_zero_of_derivation_apply_eq_zero D hD hx
  obtain ⟨z, hz⟩ := spectrum.nonempty (D x)
  exact Set.Subset.antisymm hsub
    (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hz) ▸ hz))

end BanachAlgebra

end ContinuousLinearMap

section InnerCommutatorAnalytic

private lemma norm_iterate_lie_le {A : Type*} [SeminormedRing A] (y : A) (n : ℕ) (z : A) :
    ‖(fun w ↦ ⁅w, y⁆)^[n] z‖ ≤ (2 * ‖y‖) ^ n * ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hstep : ‖⁅(fun w ↦ ⁅w, y⁆)^[n] z, y⁆‖ ≤ (2 * ‖y‖) * ‖(fun w ↦ ⁅w, y⁆)^[n] z‖ := by
      rw [Ring.lie_def]
      calc ‖(fun w ↦ ⁅w, y⁆)^[n] z * y - y * (fun w ↦ ⁅w, y⁆)^[n] z‖
          ≤ ‖(fun w ↦ ⁅w, y⁆)^[n] z * y‖ + ‖y * (fun w ↦ ⁅w, y⁆)^[n] z‖ := norm_sub_le _ _
        _ ≤ ‖(fun w ↦ ⁅w, y⁆)^[n] z‖ * ‖y‖ + ‖y‖ * ‖(fun w ↦ ⁅w, y⁆)^[n] z‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = (2 * ‖y‖) * ‖(fun w ↦ ⁅w, y⁆)^[n] z‖ := by ring
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

section RealNormed

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A]

/-- **Kleinecke--Shirokov theorem for inner commutators**: in any normed ring `A` carrying a real
normed vector space structure (including every real or complex normed algebra), if `x, y : A`
satisfy `⁅⁅x, y⁆, y⁆ = 0`, then the commutator `⁅x, y⁆ = x * y - y * x` is quasinilpotent. -/
theorem isQuasinilpotent_lie_of_lie_lie_eq_zero {x y : A} (hxy : ⁅⁅x, y⁆, y⁆ = 0) :
    IsQuasinilpotent ⁅x, y⁆ := by
  refine isQuasinilpotent_of_factorial_mul_norm_pow_le (K := 2 * ‖y‖ * ‖x‖) fun n hn ↦ ?_
  have hid : (fun z ↦ ⁅z, y⁆)^[n] (x ^ n) = (n.factorial : ℝ) • ⁅x, y⁆ ^ n := by
    rw [iterate_lie_pow_eq_factorial_smul hxy n, Nat.cast_smul_eq_nsmul]
  have hnorm_lhs : (n.factorial : ℝ) * ‖⁅x, y⁆ ^ n‖ = ‖(fun z ↦ ⁅z, y⁆)^[n] (x ^ n)‖ := by
    rw [hid, norm_smul, Real.norm_natCast]
  rw [hnorm_lhs, mul_pow]
  exact (norm_iterate_lie_le y n (x ^ n)).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity))

/-- Gelfand-radius form of the Kleinecke--Shirokov commutator theorem: `⁅⁅x, y⁆, y⁆ = 0` implies
`gelfandRadius ⁅x, y⁆ = 0`. -/
theorem gelfandRadius_lie_eq_zero_of_lie_lie_eq_zero {x y : A} (hxy : ⁅⁅x, y⁆, y⁆ = 0) :
    gelfandRadius ⁅x, y⁆ = 0 :=
  isQuasinilpotent_lie_of_lie_lie_eq_zero hxy

end RealNormed

section ComplexBanach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Spectral-radius Kleinecke--Shirokov commutator theorem**: in a complex Banach algebra `A`, if
`⁅⁅x, y⁆, y⁆ = 0`, then `spectralRadius ℂ ⁅x, y⁆ = 0`. -/
theorem spectralRadius_lie_eq_zero_of_lie_lie_eq_zero {x y : A} (hxy : ⁅⁅x, y⁆, y⁆ = 0) :
    spectralRadius ℂ ⁅x, y⁆ = 0 :=
  isQuasinilpotent_iff_spectralRadius_eq_zero.mp (isQuasinilpotent_lie_of_lie_lie_eq_zero hxy)

/-- **Spectrum inclusion form of the Kleinecke--Shirokov commutator theorem**: in a complex Banach
algebra `A`, if `⁅⁅x, y⁆, y⁆ = 0`, then `spectrum ℂ ⁅x, y⁆ ⊆ {0}`. -/
theorem spectrum_lie_subset_singleton_zero_of_lie_lie_eq_zero {x y : A} (hxy : ⁅⁅x, y⁆, y⁆ = 0) :
    spectrum ℂ ⁅x, y⁆ ⊆ {0} :=
  isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp
    (isQuasinilpotent_lie_of_lie_lie_eq_zero hxy)

/-- In a nontrivial complex Banach algebra `A`, if `⁅⁅x, y⁆, y⁆ = 0`, then
`spectrum ℂ ⁅x, y⁆ = {0}`. -/
theorem spectrum_lie_eq_singleton_zero_of_lie_lie_eq_zero [Nontrivial A] {x y : A}
    (hxy : ⁅⁅x, y⁆, y⁆ = 0) : spectrum ℂ ⁅x, y⁆ = {0} := by
  have hsub := spectrum_lie_subset_singleton_zero_of_lie_lie_eq_zero hxy
  obtain ⟨z, hz⟩ := spectrum.nonempty ⁅x, y⁆
  exact Set.Subset.antisymm hsub
    (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hz) ▸ hz))

end ComplexBanach

end InnerCommutatorAnalytic

/-! ### 3. Jacobson semisimplicity and automatic continuity on $C^*$-algebras -/

/-- **Every unital $C^*$-algebra is Jacobson semisimple**: `Ring.jacobson A = ⊥`. -/
@[simp]
theorem CStarAlgebra.jacobson_eq_bot (A : Type*) [CStarAlgebra A] :
    Ring.jacobson A = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have hspec :=
    (TauCeti.Ring.mem_jacobson_iff_forall_spectralRadius_mul_eq_zero (𝕜 := ℂ)).mp ha (star a)
  have hnorm : ‖a‖ = 0 := by
    simpa [hspec] using (CStarAlgebra.sqrt_toReal_spectralRadius_star_mul_self_eq_norm a).symm
  exact Ideal.mem_bot.mpr (norm_eq_zero.mp hnorm)

/-- **Every nonunital $C^*$-algebra is Jacobson semisimple**:
`TauCeti.nonUnitalJacobson ℂ A = ⊥`. -/
@[simp]
theorem NonUnitalCStarAlgebra.nonUnitalJacobson_eq_bot (A : Type*) [NonUnitalCStarAlgebra A] :
    TauCeti.nonUnitalJacobson ℂ A = ⊥ := by
  rw [← TauCeti.jacobson_unitization_eq_bot_iff (IsSemisimpleRing.jacobson_eq_bot ℂ),
    CStarAlgebra.jacobson_eq_bot]

namespace LinearMap

/-- **Sakai--Ringrose automatic continuity theorem for $C^*$-algebras**: every linear derivation of
a (not necessarily commutative or unital) $C^*$-algebra is automatically continuous. -/
theorem continuous_of_derivation_of_nonUnitalCStarAlgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (D : A →ₗ[ℂ] A) (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) : Continuous D :=
  D.continuous_of_derivation_of_nonUnitalJacobson_eq_bot
    (fun x y ↦ (hD x y).trans (add_comm _ _)) (NonUnitalCStarAlgebra.nonUnitalJacobson_eq_bot A)

/-- **Unbounded Kleinecke--Shirokov theorem on unital $C^*$-algebras**: for any linear derivation
`D : A →ₗ[ℂ] A` of a unital $C^*$-algebra `A` (with no continuity assumption) and `x : A` satisfying
`D (D x) = 0`, `D x` is quasinilpotent. -/
theorem isQuasinilpotent_apply_of_derivation_apply_eq_zero {A : Type*} [CStarAlgebra A]
    (D : A →ₗ[ℂ] A) (hD : ∀ u v : A, D (u * v) = D u * v + u * D v) {x : A} (hx : D (D x) = 0) :
    IsQuasinilpotent (D x) :=
  ContinuousLinearMap.isQuasinilpotent_apply_of_derivation_apply_eq_zero
    (_root_.ContinuousLinearMap.mk D (continuous_of_derivation_of_nonUnitalCStarAlgebra D hD))
    hD hx

/-- **Every derivation of a nonunital commutative $C^*$-algebra vanishes** (no continuity
assumed). -/
theorem eq_zero_of_derivation_of_nonUnitalCommCStarAlgebra {A : Type*}
    [NonUnitalCommCStarAlgebra A] (D : A →ₗ[ℂ] A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) : D = 0 :=
  D.eq_zero_of_derivation_of_nonUnitalJacobson_eq_bot
    (fun x y ↦ (hD x y).trans (add_comm _ _)) (NonUnitalCStarAlgebra.nonUnitalJacobson_eq_bot A)

/-- **Every derivation of a unital commutative $C^*$-algebra vanishes** (no continuity assumed). -/
theorem eq_zero_of_derivation_of_commCStarAlgebra {A : Type*} [CommCStarAlgebra A]
    (D : A →ₗ[ℂ] A) (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) : D = 0 :=
  D.eq_zero_of_derivation_of_jacobson_eq_bot
    (fun x y ↦ (hD x y).trans (add_comm _ _)) (CStarAlgebra.jacobson_eq_bot A)

end LinearMap

/-! ### 4. Lie-triple-system linearization and positive-cone commutativity of $C^*$-algebras -/

/-- **Universal Jacobi--polarization identity for double commutators**: in any associative ring `A`,
setting $F(u, v) = [[u, v], v] - [[v, u], u]$, one has
$3 [[x, y], z] = (F(x, y + z) - F(x, y) - F(x, z)) - (F(y, x + z) - F(y, x) - F(y, z))$
identically without any characteristic or division-by-$2$ assumption. -/
theorem Ring.three_nsmul_lie_lie_eq {A : Type*} [Ring A] (x y z : A) :
    3 • ⁅⁅x, y⁆, z⁆ =
      ((⁅⁅x, y + z⁆, y + z⁆ - ⁅⁅y + z, x⁆, x⁆) -
        (⁅⁅x, y⁆, y⁆ - ⁅⁅y, x⁆, x⁆) - (⁅⁅x, z⁆, z⁆ - ⁅⁅z, x⁆, x⁆)) -
      ((⁅⁅y, x + z⁆, x + z⁆ - ⁅⁅x + z, y⁆, y⁆) -
        (⁅⁅y, x⁆, x⁆ - ⁅⁅x, y⁆, y⁆) - (⁅⁅y, z⁆, z⁆ - ⁅⁅z, y⁆, y⁆)) := by
  simp only [Ring.lie_def]
  noncomm_ring

namespace Submodule

/-- **Lie-triple-system linearization**: over any field `𝔽` with `(3 : 𝔽) ≠ 0`, if an `𝔽`-submodule
`S` of a unital associative `𝔽`-algebra `A` satisfies `⁅⁅x, y⁆, y⁆ - ⁅⁅y, x⁆, x⁆ = 0` for all
`x, y ∈ S`, then `⁅⁅x, y⁆, z⁆ = 0` for all `x, y, z ∈ S`. Neither `(2 : 𝔽) ≠ 0` nor closure of `S`
under the ternary Lie bracket is required. -/
theorem lie_lie_eq_zero_of_sub_eq_zero {𝔽 A : Type*} [Field 𝔽] [Ring A] [Algebra 𝔽 A]
    {S : Submodule 𝔽 A} (h3 : (3 : 𝔽) ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, ⁅⁅x, y⁆, y⁆ - ⁅⁅y, x⁆, x⁆ = 0) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ⁅⁅x, y⁆, z⁆ = 0 := by
  intro x hx y hy z hz
  have hnsmul : 3 • ⁅⁅x, y⁆, z⁆ = 0 := by
    rw [Ring.three_nsmul_lie_lie_eq,
      h x hx (y + z) (S.add_mem hy hz), h x hx y hy, h x hx z hz,
      h y hy (x + z) (S.add_mem hx hz), h y hy x hx, h y hy z hz]
    simp
  have hsmul : (3 : 𝔽) • ⁅⁅x, y⁆, z⁆ = 0 := by
    simpa [← Nat.cast_smul_eq_nsmul 𝔽] using hnsmul
  exact (smul_eq_zero.mp hsmul).resolve_left h3

/-- Characteristic-zero specialization of `PaperLib.Submodule.lie_lie_eq_zero_of_sub_eq_zero`. -/
theorem lie_lie_eq_zero_of_sub_eq_zero_of_charZero {𝔽 A : Type*} [Field 𝔽] [CharZero 𝔽] [Ring A]
    [Algebra 𝔽 A] {S : Submodule 𝔽 A}
    (h : ∀ x ∈ S, ∀ y ∈ S, ⁅⁅x, y⁆, y⁆ - ⁅⁅y, x⁆, x⁆ = 0) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ⁅⁅x, y⁆, z⁆ = 0 :=
  lie_lie_eq_zero_of_sub_eq_zero (S := S) (NeZero.ne (3 : 𝔽)) h

end Submodule

/-- **Self-adjoint commutativity under vanishing double commutator**: in a unital $C^*$-algebra `A`,
if two self-adjoint elements `x, y : A` satisfy `⁅⁅x, y⁆, y⁆ = 0`, then `Commute x y`. -/
theorem IsSelfAdjoint.commute_of_lie_lie_eq_zero {A : Type*} [CStarAlgebra A] {x y : A}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hxy : ⁅⁅x, y⁆, y⁆ = 0) : Commute x y := by
  have hqn : IsQuasinilpotent (Complex.I • ⁅x, y⁆) :=
    (isQuasinilpotent_lie_of_lie_lie_eq_zero hxy).smul Complex.I
  have hspec : spectralRadius ℂ (Complex.I • ⁅x, y⁆) = 0 :=
    isQuasinilpotent_iff_spectralRadius_eq_zero.mp hqn
  have hsa : IsSelfAdjoint (Complex.I • ⁅x, y⁆) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I, Ring.lie_def, star_sub,
      star_mul, star_mul, hx.star_eq, hy.star_eq, neg_smul, ← smul_neg, neg_sub]
  have hnorm : ‖Complex.I • ⁅x, y⁆‖ = 0 := by
    simpa [hspec] using hsa.toReal_spectralRadius_complex_eq_norm.symm
  have hlie : ⁅x, y⁆ = 0 :=
    (smul_eq_zero.mp (norm_eq_zero.mp hnorm)).resolve_left Complex.I_ne_zero
  exact sub_eq_zero.mp hlie

namespace CStarAlgebra

section PositiveConeCommutativity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Positive-cone commutativity criterion for unital $C^*$-algebras**: if `⁅⁅x, y⁆, y⁆ = 0` holds
for all strictly positive elements `x, y : A`, then `A` is commutative (`∀ x y : A, x * y = y * x`).
-/
theorem mul_comm_of_forall_isStrictlyPositive_lie_lie_eq_zero
    (h : ∀ x y : A, IsStrictlyPositive x → IsStrictlyPositive y → ⁅⁅x, y⁆, y⁆ = 0) :
    ∀ x y : A, x * y = y * x := by
  have hsa_comm : ∀ a b : A, IsSelfAdjoint a → IsSelfAdjoint b → Commute a b := by
    intro a b ha hb
    let ca : A := algebraMap ℝ A ‖a‖ + 1
    let cb : A := algebraMap ℝ A ‖b‖ + 1
    have hpos_a : IsStrictlyPositive (a + ca) := by
      have h0 : 0 ≤ a + algebraMap ℝ A ‖a‖ :=
        neg_le_iff_add_nonneg.mp ha.neg_algebraMap_norm_le_self
      simpa only [ca, add_assoc] using IsStrictlyPositive.nonneg_add h0 isStrictlyPositive_one
    have hpos_b : IsStrictlyPositive (b + cb) := by
      have h0 : 0 ≤ b + algebraMap ℝ A ‖b‖ :=
        neg_le_iff_add_nonneg.mp hb.neg_algebraMap_norm_le_self
      simpa only [cb, add_assoc] using IsStrictlyPositive.nonneg_add h0 isStrictlyPositive_one
    have hca_comm : ∀ z : A, Commute ca z := fun z ↦
      (Algebra.commute_algebraMap_left ‖a‖ z).add_left (Commute.one_left z)
    have hcb_comm : ∀ z : A, Commute cb z := fun z ↦
      (Algebra.commute_algebraMap_left ‖b‖ z).add_left (Commute.one_left z)
    have hcomm_shift : Commute (a + ca) (b + cb) :=
      IsSelfAdjoint.commute_of_lie_lie_eq_zero hpos_a.isSelfAdjoint hpos_b.isSelfAdjoint
        (h (a + ca) (b + cb) hpos_a hpos_b)
    have hcomm_a : Commute a (b + cb) := by
      have h1 := hcomm_shift.sub_left (hca_comm (b + cb))
      rwa [add_sub_cancel_right] at h1
    have h2 := hcomm_a.sub_right (hcb_comm a).symm
    rwa [add_sub_cancel_right] at h2
  intro u v
  rw [← realPart_add_I_smul_imaginaryPart u, ← realPart_add_I_smul_imaginaryPart v]
  exact (((hsa_comm _ _ (ℜ u).prop (ℜ v).prop).add_right
    ((hsa_comm _ _ (ℜ u).prop (ℑ v).prop).smul_right Complex.I)).add_left
    (((hsa_comm _ _ (ℑ u).prop (ℜ v).prop).smul_left Complex.I).add_right
      (((hsa_comm _ _ (ℑ u).prop (ℑ v).prop).smul_left Complex.I).smul_right Complex.I))).eq

/-- A unital $C^*$-algebra `A` is commutative if and only if `⁅⁅x, y⁆, y⁆ = 0` holds for all
strictly positive elements `x, y : A`. -/
theorem mul_comm_iff_forall_isStrictlyPositive_lie_lie_eq_zero :
    (∀ x y : A, x * y = y * x) ↔
      ∀ x y : A, IsStrictlyPositive x → IsStrictlyPositive y → ⁅⁅x, y⁆, y⁆ = 0 :=
  ⟨fun hcomm x y _ _ ↦ by simp [Ring.lie_def, hcomm x y, hcomm 0 y],
    mul_comm_of_forall_isStrictlyPositive_lie_lie_eq_zero⟩

end PositiveConeCommutativity

end CStarAlgebra

/-! ### 5. Concrete witnesses and hypothesis sharpness -/

section ConcreteWitnesses

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **Sharpness of the Kleinecke--Shirokov theorem**: on `Matrix (Fin 3) (Fin 3) ℂ`, the elementary
matrices `x = E_{0,1}` and `y = E_{1,2}` satisfy `⁅⁅x, y⁆, y⁆ = 0` and `IsQuasinilpotent ⁅x, y⁆`,
yet `⁅x, y⁆ = E_{0,2} ≠ 0`, demonstrating that quasinilpotence in Kleinecke--Shirokov cannot be
strengthened to `⁅x, y⁆ = 0` without self-adjointness or positivity hypotheses. -/
theorem Matrix.lie_lie_single_eq_zero_and_isQuasinilpotent_and_lie_ne_zero :
    let x : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
    let y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 2 1
    ⁅⁅x, y⁆, y⁆ = 0 ∧ IsQuasinilpotent ⁅x, y⁆ ∧ ⁅x, y⁆ ≠ 0 := by
  set x : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
  set y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 2 1
  change ⁅⁅x, y⁆, y⁆ = 0 ∧ IsQuasinilpotent ⁅x, y⁆ ∧ ⁅x, y⁆ ≠ 0
  have hlie : ⁅x, y⁆ = Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, y, Ring.lie_def]
  have hlielie : ⁅⁅x, y⁆, y⁆ = 0 := by
    rw [hlie]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [y, Ring.lie_def]
  refine ⟨hlielie, isQuasinilpotent_lie_of_lie_lie_eq_zero hlielie, ?_⟩
  rw [hlie]
  intro hzero
  have h02 : (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ)) 0 2 = 0 := by rw [hzero]; rfl
  simp at h02

/-- **Noncommutative positive-cone witness on $M_2(\mathbb{C})$**: there exist strictly positive
matrices `x, y : Matrix (Fin 2) (Fin 2) ℂ` whose double commutator `⁅⁅x, y⁆, y⁆` is nonzero. -/
theorem Matrix.exists_isStrictlyPositive_lie_lie_ne_zero :
    ∃ x y : Matrix (Fin 2) (Fin 2) ℂ,
      IsStrictlyPositive x ∧ IsStrictlyPositive y ∧ ⁅⁅x, y⁆, y⁆ ≠ 0 := by
  let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1 + Matrix.single 0 1 1
  let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  refine ⟨1 + star b * b, 1 + star a * a,
    isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg b),
    isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg a), ?_⟩
  intro hzero
  have h01 : (⁅⁅1 + star b * b, 1 + star a * a⁆, 1 + star a * a⁆ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      0 := by rw [hzero]; rfl
  simp [b, a, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- In the commutative unital complex Banach algebra `TrivSqZeroExt ℂ ℂ` of dual numbers
$\mathbb{C}[\varepsilon]/(\varepsilon^2)$, the nilpotent generator `TrivSqZeroExt.inr 1` lies in the
Jacobson radical. -/
theorem TrivSqZeroExt.inr_one_mem_jacobson :
    TrivSqZeroExt.inr (1 : ℂ) ∈ Ring.jacobson (TrivSqZeroExt ℂ ℂ) := by
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨2, ?_⟩
  ext <;> simp [sq]

/-- **Sharpness of the $C^*$-identity in `PaperLib.CStarAlgebra.jacobson_eq_bot`**: the commutative
unital complex Banach algebra `TrivSqZeroExt ℂ ℂ` has nonzero Jacobson radical. -/
theorem TrivSqZeroExt.jacobson_ne_bot :
    Ring.jacobson (TrivSqZeroExt ℂ ℂ) ≠ ⊥ := by
  intro hbot
  have hmem := TrivSqZeroExt.inr_one_mem_jacobson
  rw [hbot, Ideal.mem_bot] at hmem
  have hsnd : (TrivSqZeroExt.inr (1 : ℂ) : TrivSqZeroExt ℂ ℂ).snd = 0 := by rw [hmem]; rfl
  simp at hsnd

end ConcreteWitnesses

end PaperLib
