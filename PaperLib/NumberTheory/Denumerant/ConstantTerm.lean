module

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import PaperLib.RingTheory.LaurentSeries.ParshinResidue
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum

/-!
# Constant Term Method for Denumerants and Partial Fractions

This module develops the foundational univariate constant term method over a field `K`:
geometric series expansions in `LaurentSeries K`, the generating-function constant-term formula
for Sylvester's denumerant `Nat.denumerant`, coprimality and partial fraction decompositions for
denominators `X^m * ∏ i, (1 - z_i X^{a_i})`, constant-term extraction from partial fractions,
and the exponential Todd constant-term identity for `(exp(h₃ s) - exp(h₄ s)) / ((1 - exp(h₁ s)) *
(1 - exp(h₂ s)))`.

## Main declarations

- `LaurentSeries.one_sub_smul_single_mul_mk`, `LaurentSeries.inv_one_sub_smul_single`,
  `LaurentSeries.inv_one_sub_smul_single_neg`: geometric series expansion of `(1 - z X^a)⁻¹` and
  negative-power identity for `(1 - z X^{-a})⁻¹` in `LaurentSeries`.
- `Nat.sum_weighted_denumerant_eq_constTerm`, `Nat.denumerant_eq_constTerm_laurentSeries`:
  constant-term formulas expressing weighted solution sums and `Nat.denumerant a n` as
  `LaurentSeries.constTerm (single (-n) 1 * ∏ i, (1 - z i • single (a i : ℤ) 1)⁻¹)`.
- `Polynomial.isCoprime_one_sub_C_mul_X_pow`, `Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow`:
  coprimality criteria for `1 - C z * X ^ a`.
- `RatFunc.partialFraction_one_sub_C_mul_X_pow`, `RatFunc.partialFraction_coeff_unique`,
  `LaurentSeries.constTerm_algebraMap_ratFunc_partialFraction`: partial fraction decomposition
  of `N(X) / (X^m ∏ i, (1 - z_i X^{a_i}))`, modular characterization of `A_i(X)`, and
  constant-term evaluation `P(0) + ∑ i, A_i(0)`.
- `LaurentSeries.constTerm_exp_diff_div_one_sub`: constant term evaluation of
  `(exp(h₃ s) - exp(h₄ s)) / ((1 - exp(h₁ s)) * (1 - exp(h₂ s)))`.
-/

public section

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

namespace LaurentSeries

section GeometricSeries

private noncomputable def geomPowSeries {R : Type*} [Semiring R] (a : ℕ) (z : R) : R⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ if a ∣ n then z ^ (n / a) else 0

private lemma coeff_geomPowSeries {R : Type*} [Semiring R] (a : ℕ) (z : R) (n : ℕ) :
    PowerSeries.coeff n (geomPowSeries a z) = if a ∣ n then z ^ (n / a) else 0 :=
  PowerSeries.coeff_mk n _

private lemma one_sub_C_mul_X_pow_mul_geomPowSeries {R : Type*} [Ring R] {a : ℕ} (ha : 0 < a)
    (z : R) :
    (1 - PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ a) * geomPowSeries a z = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mul]
  have hterm :
      PowerSeries.coeff n (PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ a * geomPowSeries a z) =
        if a ≤ n then z * PowerSeries.coeff (n - a) (geomPowSeries a z) else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    by_cases hle : a ≤ n
    · rw [ite_eq_left hle, Finset.sum_eq_single (a, n - a)]
      · simp
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ a := fun h ↦ hne (Prod.ext h (by omega))
        simp [PowerSeries.coeff_X_pow, hp1]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hle)) hnot
    · rw [ite_eq_right hle, Finset.sum_eq_zero, mul_zero]
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ a := by omega
      simp [PowerSeries.coeff_X_pow, hp1]
  rw [PowerSeries.coeff_mul] at hterm
  rw [hterm, coeff_geomPowSeries, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn0
  · have ha_not : ¬ a ≤ 0 := by omega
    simp [ha_not]
  · rw [ite_eq_right hn0]
    by_cases hna : n < a
    · have hndvd : ¬ a ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hna
      have hnot : ¬ a ≤ n := by omega
      rw [ite_eq_right hndvd, ite_eq_right hnot, sub_self]
    · push Not at hna
      rw [ite_eq_left hna, coeff_geomPowSeries]
      by_cases hdvd : a ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hn0
          · omega
        have hsub : a * k - a = a * (k - 1) := by
          calc
            a * k - a = a * ((k - 1) + 1) - a := by rw [Nat.sub_add_cancel hk1]
            _ = a * (k - 1) + a - a := by rw [mul_add, mul_one]
            _ = a * (k - 1) := Nat.add_sub_cancel _ _
        have hdvd' : a ∣ a * k - a := ⟨k - 1, hsub⟩
        rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left hdvd', hsub, Nat.mul_div_cancel_left _ ha,
          Nat.mul_div_cancel_left _ ha, show k = (k - 1) + 1 from (Nat.sub_add_cancel hk1).symm,
          pow_succ', Nat.add_sub_cancel, sub_self]
      · have hdvd' : ¬ a ∣ n - a := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hna dvd_rfl).mp h)
        rw [ite_eq_right hdvd, ite_eq_right hdvd', mul_zero, sub_self]

/-- Geometric series product `(1 - z X^a) * (∑_{j ≥ 0} z^j X^{ja}) = 1` in `LaurentSeries R`
for `0 < a`. -/
theorem one_sub_smul_single_mul_mk {R : Type*} [Ring R] {a : ℕ} (ha : 0 < a) (z : R) :
    ((1 : R⸨X⸩) - z • HahnSeries.single (a : ℤ) (1 : R)) *
      ((PowerSeries.mk fun n : ℕ ↦ if a ∣ n then z ^ (n / a) else 0 : R⟦X⟧) : R⸨X⸩) = 1 := by
  change ((1 : R⸨X⸩) - z • HahnSeries.single (a : ℤ) (1 : R)) * (geomPowSeries a z : R⸨X⸩) = 1
  have hcoe : ((1 : R⸨X⸩) - z • HahnSeries.single (a : ℤ) (1 : R)) =
      (((1 - PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ a : R⟦X⟧) : R⸨X⸩)) := by
    rw [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
      PowerSeries.coe_pow, PowerSeries.coe_X]
    congr 1
    ext k
    simp [HahnSeries.single_pow, HahnSeries.coeff_single, HahnSeries.C_apply]
  rw [hcoe, ← PowerSeries.coe_mul, one_sub_C_mul_X_pow_mul_geomPowSeries ha z,
    PowerSeries.coe_one]

/-- Inverse formula `(1 - z X^a)⁻¹ = ∑_{j ≥ 0} z^j X^{ja}` in `LaurentSeries K` over a field `K`
for `0 < a`. -/
theorem inv_one_sub_smul_single {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) (z : K) :
    ((1 : K⸨X⸩) - z • HahnSeries.single (a : ℤ) (1 : K))⁻¹ =
      ((PowerSeries.mk fun n : ℕ ↦ if a ∣ n then z ^ (n / a) else 0 : K⟦X⟧) : K⸨X⸩) :=
  inv_eq_of_mul_eq_one_right (one_sub_smul_single_mul_mk ha z)

/-- Negative-exponent identity `(1 - z X^{-a})⁻¹ = (-z⁻¹ X^a) * (1 - z⁻¹ X^a)⁻¹` in
`LaurentSeries K` for `0 < a` and `z ≠ 0`. -/
theorem inv_one_sub_smul_single_neg {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) :
    ((1 : K⸨X⸩) - z • HahnSeries.single (-(a : ℤ)) (1 : K))⁻¹ =
      (-z⁻¹ • HahnSeries.single (a : ℤ) (1 : K)) *
        ((1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K))⁻¹ := by
  have hne2 : ((1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K)) ≠ 0 := by
    intro h
    have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) h
    have ha0 : (0 : ℤ) ≠ (a : ℤ) := by omega
    simp [ha0] at hc
  have hmul : ((1 : K⸨X⸩) - z • HahnSeries.single (-(a : ℤ)) (1 : K)) *
      (-z⁻¹ • HahnSeries.single (a : ℤ) (1 : K)) =
      (1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K) := by
    ext k
    have h1 : (1 : K⸨X⸩) = HahnSeries.single (0 : ℤ) (1 : K) := rfl
    have hsm1 : z • HahnSeries.single (-(a : ℤ)) (1 : K) =
        HahnSeries.single (-(a : ℤ)) z := by
      ext m; simp [HahnSeries.coeff_single]
    have hsm2 : (-z⁻¹) • HahnSeries.single (a : ℤ) (1 : K) =
        HahnSeries.single (a : ℤ) (-z⁻¹) := by
      ext m; simp [HahnSeries.coeff_single]
    have hsm3 : z⁻¹ • HahnSeries.single (a : ℤ) (1 : K) =
        HahnSeries.single (a : ℤ) z⁻¹ := by
      ext m; simp [HahnSeries.coeff_single]
    rw [sub_mul, one_mul, hsm1, hsm2, hsm3, HahnSeries.single_mul_single, neg_add_cancel,
      mul_neg, mul_inv_cancel₀ hz]
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single, h1]
    split_ifs with hka hk0 <;> simp [sub_eq_add_neg, add_comm]
  apply inv_eq_of_mul_eq_one_right
  calc
    ((1 : K⸨X⸩) - z • HahnSeries.single (-(a : ℤ)) (1 : K)) *
        ((-z⁻¹ • HahnSeries.single (a : ℤ) (1 : K)) *
          ((1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K))⁻¹)
        = (((1 : K⸨X⸩) - z • HahnSeries.single (-(a : ℤ)) (1 : K)) *
            (-z⁻¹ • HahnSeries.single (a : ℤ) (1 : K))) *
            ((1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K))⁻¹ := by ring
    _ = ((1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K)) *
          ((1 : K⸨X⸩) - z⁻¹ • HahnSeries.single (a : ℤ) (1 : K))⁻¹ := by rw [hmul]
    _ = 1 := mul_inv_cancel₀ hne2

end GeometricSeries

end LaurentSeries

namespace Nat

section ConstantTermDenumerant

private noncomputable def weightedDenumerantSeries (K : Type*) [CommSemiring K] {ι : Type*}
    [Fintype ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i) (z : ι → K) : PowerSeries K :=
  PowerSeries.mk fun m : ℕ ↦ ∑ x ∈ (finite_coinRepSet ha m).toFinset, ∏ i, z i ^ x i

private lemma coeff_weightedDenumerantSeries (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (ha : ∀ i, 0 < a i) (z : ι → K) (m : ℕ) :
    PowerSeries.coeff m (weightedDenumerantSeries K a ha z) =
      ∑ x ∈ (finite_coinRepSet ha m).toFinset, ∏ i, z i ^ x i :=
  PowerSeries.coeff_mk m _

private lemma prod_geomPowSeries_fin {K : Type*} [CommRing K] :
    ∀ (k : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 0 < a i) (z : Fin k → K),
      (∏ i : Fin k, LaurentSeries.geomPowSeries (a i) (z i)) =
        weightedDenumerantSeries K a ha z
  | 0, a, ha, z => by
    ext m
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_weightedDenumerantSeries]
    rcases m with _ | m
    · have h0 : (finite_coinRepSet ha 0).toFinset = {0} := by
        ext x
        simp only [Set.Finite.mem_toFinset, mem_coinRepSet_iff, Finset.univ_eq_empty,
          Finset.sum_empty, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x 0
      simp [h0, PowerSeries.coeff_one]
    · have hm : (finite_coinRepSet ha (m + 1)).toFinset = ∅ := by
        ext x
        simp only [Set.Finite.mem_toFinset, mem_coinRepSet_iff, Finset.univ_eq_empty,
          Finset.sum_empty, Finset.notMem_empty, iff_false]
        omega
      simp [hm, PowerSeries.coeff_one]
  | k + 1, a, ha, z => by
    rw [Fin.prod_univ_succ, prod_geomPowSeries_fin k (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
      (fun i ↦ z i.succ)]
    ext m
    rw [PowerSeries.coeff_mul, coeff_weightedDenumerantSeries]
    simp_rw [LaurentSeries.coeff_geomPowSeries, coeff_weightedDenumerantSeries]
    let a₀ := a 0
    let a' : Fin k → ℕ := fun i ↦ a i.succ
    let z₀ := z 0
    let z' : Fin k → K := fun i ↦ z i.succ
    have ha₀ : 0 < a₀ := ha 0
    have ha' : ∀ i, 0 < a' i := fun i ↦ ha i.succ
    let emb (j : ℕ) : (Fin k → ℕ) ↪ (Fin (k + 1) → ℕ) :=
      ⟨@Fin.cons k (fun _ ↦ ℕ) j, fun ⦃y₁ y₂⦄ h ↦ by simpa using congrArg Fin.tail h⟩
    let S (j : ℕ) : Finset (Fin (k + 1) → ℕ) :=
      (finite_coinRepSet ha' ((m : ℤ) - (j : ℤ) * (a₀ : ℤ))).toFinset.map (emb j)
    have hpart : (finite_coinRepSet ha m).toFinset = (Finset.Iic (m / a₀)).biUnion S := by
      ext x
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_Iic, S, Finset.mem_map,
        mem_coinRepSet_iff]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rw [Fin.sum_univ_succ] at hx
        have hj_le : x 0 ≤ m / a₀ := (Nat.le_div_iff_mul_le ha₀).mpr (by
          have htail0 : (0 : ℤ) ≤ ∑ i : Fin k, (a' i : ℤ) * (x i.succ : ℤ) :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have : (a₀ : ℤ) * (x 0 : ℤ) ≤ (m : ℤ) := by linarith
          exact_mod_cast (by linarith : x 0 * a₀ ≤ m))
        refine ⟨x 0, hj_le, Fin.tail x, ?_, Fin.cons_self_tail x⟩
        change ∑ i : Fin k, (a i.succ : ℤ) * (x i.succ : ℤ) = (m : ℤ) - (x 0 : ℤ) * (a 0 : ℤ)
        linarith
      · rintro ⟨j, hj, y, hy, rfl⟩
        rw [Fin.sum_univ_succ]
        change (a₀ : ℤ) * (j : ℤ) + ∑ i : Fin k, (a' i : ℤ) * (y i : ℤ) = (m : ℤ)
        linarith
    have hdisj : (Finset.Iic (m / a₀) : Set ℕ).PairwiseDisjoint S := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [S, Finset.mem_map, Set.Finite.mem_toFinset] at hx₁ hx₂
      rcases hx₁ with ⟨y₁, _, rfl⟩
      rcases hx₂ with ⟨y₂, _, hxy⟩
      have h0 := congrFun hxy 0
      simp only [emb] at h0
      exact hne h0.symm
    rw [hpart, Finset.sum_biUnion hdisj]
    have hanti : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (if a₀ ∣ p.1 then z₀ ^ (p.1 / a₀) else 0) *
          ∑ x ∈ (finite_coinRepSet ha' p.2).toFinset, ∏ i, z' i ^ x i =
        ∑ j ∈ Finset.Iic (m / a₀),
          z₀ ^ j * ∑ x ∈ (finite_coinRepSet ha' ((m : ℤ) - (j : ℤ) * (a₀ : ℤ))).toFinset,
            ∏ i, z' i ^ x i := by
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.1 / a₀) ?_ ?_ ?_ ?_
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_Iic]
        exact Nat.div_le_div_right (by omega)
      · intro p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        have hd1 : a₀ ∣ p₁.1 := by
          by_contra h
          simp [h] at hne₁
        have hd2 : a₀ ∣ p₂.1 := by
          by_contra h
          simp [h] at hne₂
        have hp1_eq : p₁.1 = p₂.1 := by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        exact Prod.ext hp1_eq (by omega)
      · intro j hj hne
        rw [Finset.mem_Iic] at hj
        have hjmul : j * a₀ ≤ m := (Nat.le_div_iff_mul_le ha₀).mp hj
        refine ⟨(j * a₀, m - j * a₀),
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hjmul), ?_, ?_⟩
        · dsimp only
          rw [ite_eq_left (dvd_mul_left a₀ j), Nat.mul_div_cancel j ha₀,
            Nat.cast_sub hjmul, Nat.cast_mul]
          exact hne
        · exact Nat.mul_div_cancel j ha₀
      · intro p hp hne
        have hd : a₀ ∣ p.1 := by
          by_contra h
          simp [h] at hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : (p.2 : ℤ) = (m : ℤ) - ((p.1 / a₀ : ℕ) : ℤ) * (a₀ : ℤ) := by
          have hpnat : p.2 = m - (p.1 / a₀) * a₀ := by rw [Nat.div_mul_cancel hd]; omega
          rw [hpnat, Nat.cast_sub (by rw [Nat.div_mul_cancel hd]; omega), Nat.cast_mul]
        simp [hd, hp2]
    rw [hanti]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- Weighted constant-term identity: over any field `K`, for positive weights `a : ι → ℕ` and
parameters `z : ι → K`, the constant term of `λ^{-n} ∏ i, (1 - z_i λ^{a_i})^{-1}` equals the
weighted sum `∑ x, ∏ i, z_i^{x_i}` over non-negative solutions to `∑ i, a_i x_i = n`. -/
theorem sum_weighted_denumerant_eq_constTerm (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) (z : ι → K) (n : ℤ) :
    LaurentSeries.constTerm
        (HahnSeries.single (-n) (1 : K) *
          ∏ i, ((1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K))⁻¹) =
      ∑ x ∈ (finite_coinRepSet ha n).toFinset, ∏ i, z i ^ x i := by
  classical
  have hprod : (∏ i, ((1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K))⁻¹) =
      (weightedDenumerantSeries K a ha z : K⸨X⸩) := by
    simp_rw [LaurentSeries.inv_one_sub_smul_single (ha _)]
    rw [← map_prod (HahnSeries.ofPowerSeries ℤ K)]
    congr 1
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    change (∏ i, LaurentSeries.geomPowSeries (a i) (z i)) = _
    rw [← e.prod_comp (fun i ↦ LaurentSeries.geomPowSeries (a i) (z i))]
    change (∏ i, LaurentSeries.geomPowSeries ((a ∘ e) i) ((z ∘ e) i)) = _
    rw [prod_geomPowSeries_fin (Fintype.card ι) (a ∘ e) (fun i ↦ ha (e i)) (z ∘ e)]
    ext m
    rw [coeff_weightedDenumerantSeries, coeff_weightedDenumerantSeries]
    let E : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
    refine Finset.sum_bij (fun x _ ↦ E x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Set.Finite.mem_toFinset, mem_coinRepSet_iff] at hx ⊢
      exact (e.sum_comp (fun i ↦ (a i : ℤ) * (E x i : ℤ))).symm.trans
        ((Finset.sum_congr rfl fun j _ ↦ by simp [E]).trans hx)
    · intro x₁ _ x₂ _ h
      exact E.injective h
    · intro y hy
      refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      rw [Set.Finite.mem_toFinset, mem_coinRepSet_iff] at hy ⊢
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [E]).trans
        ((e.sum_comp (fun i ↦ (a i : ℤ) * (y i : ℤ))).trans hy)
    · intro x _
      exact (Finset.prod_congr rfl fun j _ ↦
        show (z ∘ e) j ^ x j = z (e j) ^ E x (e j) by simp [E]).trans
        (e.prod_comp (fun i ↦ z i ^ E x i))
  rw [hprod, LaurentSeries.constTerm_def, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg]
  by_cases hn : n < 0
  · have hemp : (finite_coinRepSet ha n).toFinset = ∅ := by
      ext x
      simp only [Set.Finite.mem_toFinset, mem_coinRepSet_iff, Finset.notMem_empty, iff_false]
      intro hsum
      have hnn : 0 ≤ ∑ i, (a i : ℤ) * (x i : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      omega
    rw [hemp, Finset.sum_empty, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    intro h
    rcases h with ⟨m, hm⟩
    simp only [Nat.castOrderEmbedding_apply] at hm
    omega
  · push Not at hn
    lift n to ℕ using hn
    rw [LaurentSeries.coeff_coe_powerSeries, coeff_weightedDenumerantSeries]

/-- Constant-term formula for Sylvester's denumerant: over any field `K`, for positive weights
`a : ι → ℕ` and `n : ℤ`, `(Nat.denumerant a n : K)` equals the constant term of
`λ^{-n} ∏ i, (1 - λ^{a_i})^{-1}` in `LaurentSeries K`. -/
theorem denumerant_eq_constTerm_laurentSeries (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℤ) :
    (denumerant a n : K) =
      LaurentSeries.constTerm
        (HahnSeries.single (-n) (1 : K) *
          ∏ i, ((1 : K⸨X⸩) - HahnSeries.single (a i : ℤ) (1 : K))⁻¹) := by
  have h := sum_weighted_denumerant_eq_constTerm K ha (fun _ : ι ↦ (1 : K)) n
  simp only [one_smul, one_pow, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  rw [h, denumerant_def, Set.ncard_eq_toFinset_card _ (finite_coinRepSet ha n)]

end ConstantTermDenumerant

end Nat

namespace Polynomial

section CoprimeBinomial

/-- Over a field `K`, the polynomials `1 - C z₁ * X ^ a₁` and `1 - C z₂ * X ^ a₂` are coprime
whenever `z₁ ^ a₂ ≠ z₂ ^ a₁`. -/
theorem isCoprime_one_sub_C_mul_X_pow {K : Type*} [Field K] {a₁ a₂ : ℕ} {z₁ z₂ : K}
    (hne : z₁ ^ a₂ ≠ z₂ ^ a₁) :
    IsCoprime (1 - Polynomial.C z₁ * Polynomial.X ^ a₁)
      (1 - Polynomial.C z₂ * Polynomial.X ^ a₂) := by
  let P₁ : K[X] := 1 - Polynomial.C z₁ * Polynomial.X ^ a₁
  let P₂ : K[X] := 1 - Polynomial.C z₂ * Polynomial.X ^ a₂
  let S₁ : K[X] := ∑ j ∈ Finset.range a₂, (Polynomial.C z₁ * Polynomial.X ^ a₁) ^ j
  let S₂ : K[X] := ∑ j ∈ Finset.range a₁, (Polynomial.C z₂ * Polynomial.X ^ a₂) ^ j
  have hmul₁ : P₁ * S₁ = 1 - Polynomial.C (z₁ ^ a₂) * Polynomial.X ^ (a₁ * a₂) := by
    have hgeom := mul_neg_geom_sum (Polynomial.C z₁ * Polynomial.X ^ a₁) a₂
    simp only [P₁, S₁]
    rw [hgeom, mul_pow, ← Polynomial.C_pow, ← pow_mul]
  have hmul₂ : P₂ * S₂ = 1 - Polynomial.C (z₂ ^ a₁) * Polynomial.X ^ (a₁ * a₂) := by
    have hgeom := mul_neg_geom_sum (Polynomial.C z₂ * Polynomial.X ^ a₂) a₁
    simp only [P₂, S₂]
    rw [hgeom, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm a₂ a₁]
  let d : K := z₁ ^ a₂ - z₂ ^ a₁
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨Polynomial.C (-z₂ ^ a₁ * d⁻¹) * S₁, Polynomial.C (z₁ ^ a₂ * d⁻¹) * S₂, ?_⟩
  calc
    Polynomial.C (-z₂ ^ a₁ * d⁻¹) * S₁ * P₁ + Polynomial.C (z₁ ^ a₂ * d⁻¹) * S₂ * P₂
        = Polynomial.C (-z₂ ^ a₁ * d⁻¹) * (P₁ * S₁) + Polynomial.C (z₁ ^ a₂ * d⁻¹) * (P₂ * S₂) := by
          ring
    _ = Polynomial.C (d * d⁻¹) := by
          rw [hmul₁, hmul₂]
          simp only [d, map_sub, map_mul, map_neg, map_pow]
          ring
    _ = 1 := by rw [mul_inv_cancel₀ hd, map_one]

/-- Over a field `K`, `X ^ m` is coprime to `1 - C z * X ^ a` whenever `0 < a`. -/
theorem isCoprime_X_pow_one_sub_C_mul_X_pow {K : Type*} [Field K] (m : ℕ) {a : ℕ} (ha : 0 < a)
    (z : K) : IsCoprime (Polynomial.X ^ m) (1 - Polynomial.C z * Polynomial.X ^ a) := by
  apply IsCoprime.pow_left
  refine ⟨Polynomial.C z * Polynomial.X ^ (a - 1), 1, ?_⟩
  calc
    Polynomial.C z * Polynomial.X ^ (a - 1) * Polynomial.X +
        1 * (1 - Polynomial.C z * Polynomial.X ^ a)
        = 1 + Polynomial.C z * (Polynomial.X ^ (a - 1) * Polynomial.X - Polynomial.X ^ a) := by ring
    _ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel ha, sub_self, mul_zero, add_zero]

end CoprimeBinomial

end Polynomial

namespace RatFunc

section PartialFraction

private lemma exists_partialFraction_finset {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (D : ι → K[X]) (hD_pos : ∀ i ∈ s, 0 < (D i).natDegree)
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (D i) (D j))) (N : K[X])
    (hN : N.natDegree < (∏ i ∈ s, D i).natDegree) :
    ∃ A : ι → K[X], (∀ i ∈ s, (A i).natDegree < (D i).natDegree) ∧
      algebraMap K[X] K⟮X⟯ N / ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i) =
        ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.natDegree_one] at hN
    omega
  | insert i₀ s hi₀ ih =>
    by_cases hs_empty : s = ∅
    · subst hs_empty
      refine ⟨fun _ ↦ N, fun i hi ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi
        subst hi
        rw [Finset.prod_insert hi₀, Finset.prod_empty, mul_one] at hN
        exact hN
      · rw [Finset.prod_insert hi₀, Finset.prod_empty, mul_one,
          Finset.sum_insert hi₀, Finset.sum_empty, add_zero]
    · have hs_nonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
      have hD_pos' : ∀ i ∈ s, 0 < (D i).natDegree :=
        fun i hi ↦ hD_pos i (Finset.mem_insert_of_mem hi)
      have hcop' : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (D i) (D j)) :=
        hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i₀ s))
      let Ps : K[X] := ∏ i ∈ s, D i
      have hPs_ne : Ps ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
        Polynomial.ne_zero_of_natDegree_gt (hD_pos' i hi)
      have hPs_pos : 0 < Ps.natDegree := by
        obtain ⟨j, hj⟩ := hs_nonempty
        exact lt_of_lt_of_le (hD_pos' j hj)
          (Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem D hj) hPs_ne)
      have hDi₀_pos : 0 < (D i₀).natDegree := hD_pos i₀ (Finset.mem_insert_self i₀ s)
      have hDi₀_ne : D i₀ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hDi₀_pos
      have hcop_i₀ : IsCoprime (D i₀) Ps := IsCoprime.prod_right fun j hj ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i₀ s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hi₀ (h ▸ hj))
      rcases hcop_i₀ with ⟨U, V, hUV⟩
      let Ai₀ : K[X] := (N * V) % D i₀
      let q : K[X] := (N * V) / D i₀
      have hAi₀_deg : Ai₀.natDegree < (D i₀).natDegree :=
        Polynomial.natDegree_mod_lt (N * V) hDi₀_pos.ne'
      have hdiv_mod : D i₀ * q + Ai₀ = N * V := EuclideanDomain.div_add_mod (N * V) (D i₀)
      let Ns : K[X] := N * U + q * Ps
      have hN_split : N = Ai₀ * Ps + Ns * D i₀ := by
        calc
          N = N * (U * D i₀ + V * Ps) := by rw [hUV, mul_one]
          _ = (N * U) * D i₀ + (N * V) * Ps := by ring
          _ = (N * U) * D i₀ + (D i₀ * q + Ai₀) * Ps := by rw [hdiv_mod]
          _ = Ai₀ * Ps + Ns * D i₀ := by dsimp [Ns]; ring
      have hprod_deg : (∏ i ∈ insert i₀ s, D i).natDegree = (D i₀).natDegree + Ps.natDegree := by
        rw [Finset.prod_insert hi₀, Polynomial.natDegree_mul hDi₀_ne hPs_ne]
      have hNs_deg : Ns.natDegree < Ps.natDegree := by
        by_cases hNs0 : Ns = 0
        · simpa [hNs0] using hPs_pos
        · have hsub : Ns * D i₀ = N - Ai₀ * Ps := eq_sub_of_add_eq' hN_split.symm
          have hmul_deg : (Ns * D i₀).natDegree = Ns.natDegree + (D i₀).natDegree :=
            Polynomial.natDegree_mul hNs0 hDi₀_ne
          have hAiPs_deg : (Ai₀ * Ps).natDegree < (D i₀).natDegree + Ps.natDegree :=
            (Polynomial.natDegree_mul_le (p := Ai₀) (q := Ps)).trans_lt
              (Nat.add_lt_add_right hAi₀_deg _)
          have hlt_rhs : (N - Ai₀ * Ps).natDegree < (D i₀).natDegree + Ps.natDegree :=
            (Polynomial.natDegree_sub_le N (Ai₀ * Ps)).trans_lt
              (max_lt (hprod_deg ▸ hN) hAiPs_deg)
          rw [← hsub, hmul_deg] at hlt_rhs
          omega
      obtain ⟨As, hAs_deg, hAs_eq⟩ := ih hD_pos' hcop' Ns hNs_deg
      refine ⟨fun i ↦ if i = i₀ then Ai₀ else As i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hAi₀_deg]
        · simp [ne_of_mem_of_not_mem his hi₀, hAs_deg i his]
      · have hPs_rf : (algebraMap K[X] K⟮X⟯) Ps ≠ 0 := RatFunc.algebraMap_ne_zero hPs_ne
        have hDi₀_rf : (algebraMap K[X] K⟮X⟯) (D i₀) ≠ 0 := RatFunc.algebraMap_ne_zero hDi₀_ne
        have hprod_rf : (∏ i ∈ insert i₀ s, algebraMap K[X] K⟮X⟯ (D i)) =
            algebraMap K[X] K⟮X⟯ (D i₀) * algebraMap K[X] K⟮X⟯ Ps := by
          rw [Finset.prod_insert hi₀, map_prod]
        have hAs_eq' : algebraMap K[X] K⟮X⟯ Ns / algebraMap K[X] K⟮X⟯ Ps =
            ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (As i) / algebraMap K[X] K⟮X⟯ (D i) := by
          rwa [← map_prod (algebraMap K[X] K⟮X⟯)] at hAs_eq
        rw [hprod_rf, hN_split, map_add, map_mul, map_mul, add_div,
          mul_div_mul_right _ _ hPs_rf, mul_comm (algebraMap K[X] K⟮X⟯ (D i₀)),
          mul_div_mul_right _ _ hDi₀_rf, hAs_eq', Finset.sum_insert hi₀]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [ne_of_mem_of_not_mem hj hi₀]

private lemma dvd_num_sub_mul_of_partialFraction {K : Type*} [Field K] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (D : ι → K[X]) (hD_ne : ∀ i ∈ s, D i ≠ 0) (m : ℕ)
    (N P p : K[X]) (A : ι → K[X])
    (heq : algebraMap K[X] K⟮X⟯ N /
        (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)) =
      algebraMap K[X] K⟮X⟯ P +
        algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
        ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i)) :
    ∀ i ∈ s, D i ∣ N - A i * (Polynomial.X ^ m * ∏ j ∈ s.erase i, D j) := by
  intro i his
  have hXm_ne : (Polynomial.X ^ m : K[X]) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hXm_rf : (algebraMap K[X] K⟮X⟯) (Polynomial.X ^ m) ≠ 0 := RatFunc.algebraMap_ne_zero hXm_ne
  have hprod_ne : (∏ j ∈ s, D j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hD_ne
  have hprod_rf : (∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) ≠ 0 := by
    rw [← map_prod]; exact RatFunc.algebraMap_ne_zero hprod_ne
  have hden_rf : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) *
      ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j) ≠ 0 := mul_ne_zero hXm_rf hprod_rf
  have hmul := congrArg
    (· * (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j))) heq
  rw [div_mul_cancel₀ _ hden_rf] at hmul
  have hterm : ∀ j ∈ s,
      (algebraMap K[X] K⟮X⟯ (A j) / algebraMap K[X] K⟮X⟯ (D j)) *
        (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ k ∈ s, algebraMap K[X] K⟮X⟯ (D k)) =
        algebraMap K[X] K⟮X⟯ (A j * (Polynomial.X ^ m * ∏ k ∈ s.erase j, D k)) := by
    intro j hjs
    have hDj_rf : algebraMap K[X] K⟮X⟯ (D j) ≠ 0 := RatFunc.algebraMap_ne_zero (hD_ne j hjs)
    rw [← Finset.mul_prod_erase s (fun k ↦ algebraMap K[X] K⟮X⟯ (D k)) hjs,
      mul_left_comm (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m)), ← mul_assoc,
      div_mul_cancel₀ _ hDj_rf, ← map_prod, ← map_mul, ← map_mul]
  have hsum_rf :
      (∑ j ∈ s, algebraMap K[X] K⟮X⟯ (A j) / algebraMap K[X] K⟮X⟯ (D j)) *
        (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ k ∈ s, algebraMap K[X] K⟮X⟯ (D k)) =
        algebraMap K[X] K⟮X⟯
          (∑ j ∈ s, A j * (Polynomial.X ^ m * ∏ k ∈ s.erase j, D k)) := by
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl hterm
  have hp_rf : (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m)) *
      (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) =
      algebraMap K[X] K⟮X⟯ (p * ∏ j ∈ s, D j) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hXm_rf, ← map_prod, ← map_mul]
  rw [add_mul, add_mul, hp_rf, hsum_rf] at hmul
  have hpoly : N = P * (Polynomial.X ^ m * ∏ j ∈ s, D j) + p * ∏ j ∈ s, D j +
      ∑ j ∈ s, A j * (Polynomial.X ^ m * ∏ k ∈ s.erase j, D k) := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_add, map_mul, map_prod] using hmul
  rw [← Finset.add_sum_erase s _ his] at hpoly
  have hsub_eq : N - A i * (Polynomial.X ^ m * ∏ j ∈ s.erase i, D j) =
      (P * Polynomial.X ^ m + p) * ∏ j ∈ s, D j +
        ∑ j ∈ s.erase i, A j * (Polynomial.X ^ m * ∏ k ∈ s.erase j, D k) := by
    rw [hpoly]; ring
  rw [hsub_eq]
  refine dvd_add (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem D his) _)
    (Finset.dvd_sum fun j hj ↦ ?_)
  have hi_mem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, his⟩
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem D hi_mem) _) _

/-- Partial fraction decomposition for `N(X) / (X^m * ∏ i ∈ s, (1 - z_i X^{a_i}))` over a field `K`.
Writing `P = N / (X^m * ∏ i ∈ s, (1 - z_i X^{a_i}))`, there exist `p` with `p.degree < m` and
`A_i` with `(A_i).natDegree < a_i` (`A_i = 0` when `z_i = 0`) realizing the partial fraction sum
and satisfying `(1 - z_i X^{a_i}) ∣ N - A_i * X^m * ∏_{j ≠ i} (1 - z_j X^{a_j})`. -/
theorem partialFraction_one_sub_C_mul_X_pow {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (z : ι → K)
    (hcop : Set.Pairwise (s : Set ι)
      (fun i j ↦ IsCoprime (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))
        (1 - Polynomial.C (z j) * Polynomial.X ^ (a j))))
    (m : ℕ) (N : K[X]) :
    let P : K[X] := N / (Polynomial.X ^ m * ∏ i ∈ s,
      (1 - Polynomial.C (z i) * Polynomial.X ^ (a i)))
    ∃ (p : K[X]) (A : ι → K[X]),
      p.degree < (m : WithBot ℕ) ∧ (∀ i ∈ s, (A i).natDegree < a i) ∧
        (∀ i ∈ s, z i = 0 → A i = 0) ∧
        (algebraMap K[X] K⟮X⟯ N /
            (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) *
              ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))) =
          algebraMap K[X] K⟮X⟯ P +
            algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
            ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) /
              algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))) ∧
        (∀ i ∈ s, (1 - Polynomial.C (z i) * Polynomial.X ^ (a i)) ∣
          N - A i * (Polynomial.X ^ m *
            ∏ j ∈ s.erase i, (1 - Polynomial.C (z j) * Polynomial.X ^ (a j)))) := by
  classical
  let s₁ := s.filter (fun i ↦ z i ≠ 0)
  let D : ι → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
  have hD_deg : ∀ i ∈ s₁, (D i).natDegree = a i := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have h1 : (1 : K[X]).natDegree < (Polynomial.C (z i) * Polynomial.X ^ (a i)).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow _ _ hi.2]
      exact ha i hi.1
    dsimp [D]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
      Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow _ _ hi.2]
  have hD_ne : ∀ i ∈ s, D i ≠ 0 := by
    intro i hi
    by_cases hzi : z i = 0
    · simp [D, hzi]
    · exact Polynomial.ne_zero_of_natDegree_gt
        (by rw [hD_deg i (Finset.mem_filter.mpr ⟨hi, hzi⟩)]; exact ha i hi)
  have hD_prod_eq : ∏ i ∈ s, D i = ∏ i ∈ s₁, D i := by
    refine (Finset.prod_subset (Finset.filter_subset _ s) fun i his hns ↦ ?_).symm
    have hzi : z i = 0 := by simpa [s₁, his] using hns
    simp [D, hzi]
  let Q : K[X] := Polynomial.X ^ m * ∏ i ∈ s₁, D i
  have hQ_eq_full : Q = Polynomial.X ^ m * ∏ i ∈ s, D i := by rw [hD_prod_eq]
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ hD_ne i (Finset.mem_filter.mp hi).1
  let P : K[X] := N / Q
  let R : K[X] := N % Q
  have hNR : Q * P + R = N := EuclideanDomain.div_add_mod N Q
  have hPQ_rf : algebraMap K[X] K⟮X⟯ N / algebraMap K[X] K⟮X⟯ Q =
      algebraMap K[X] K⟮X⟯ P + algebraMap K[X] K⟮X⟯ R / algebraMap K[X] K⟮X⟯ Q := by
    have hQrf : (algebraMap K[X] K⟮X⟯) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ_ne
    rw [← hNR, map_add, map_mul, add_div, mul_div_cancel_left₀ _ hQrf]
  have hden_eq : algebraMap K[X] K⟮X⟯ Q =
      algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i) := by
    rw [hQ_eq_full, map_mul, map_prod]
  change let _ := N / (Polynomial.X ^ m * ∏ i ∈ s, D i); _
  rw [← hQ_eq_full]
  dsimp only
  change ∃ (p : K[X]) (A : ι → K[X]), _
  by_cases hm0 : m = 0
  · have hm_eq : Polynomial.X ^ m = (1 : K[X]) := by subst hm0; simp
    have hQ_eq : Q = ∏ i ∈ s₁, D i := by simp [Q, hm_eq]
    by_cases hs1 : s₁ = ∅
    · have hprod1 : ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i) = 1 := by
        rw [← map_prod, hD_prod_eq, hs1, Finset.prod_empty, map_one]
      have hQ1 : Q = 1 := by rw [hQ_eq, hs1, Finset.prod_empty]
      have heq : algebraMap K[X] K⟮X⟯ N /
          (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)) =
          algebraMap K[X] K⟮X⟯ P +
            algebraMap K[X] K⟮X⟯ 0 / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
            ∑ i ∈ s, algebraMap K[X] K⟮X⟯ 0 / algebraMap K[X] K⟮X⟯ (D i) := by
        simp [P, hQ1, hm_eq, hprod1]
      exact ⟨0, fun _ ↦ 0, by simp [hm0], fun i hi ↦ by simp [ha i hi], fun _ _ _ ↦ rfl, heq,
        dvd_num_sub_mul_of_partialFraction s D hD_ne m N P 0 (fun _ ↦ 0) heq⟩
    · have hs1_ne : s₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs1
      have hQ_pos : 0 < Q.natDegree := by
        obtain ⟨j, hj⟩ := hs1_ne
        have hj_pos : 0 < (D j).natDegree := by
          rw [hD_deg j hj]; exact ha j (Finset.mem_filter.mp hj).1
        rw [hQ_eq]
        exact lt_of_lt_of_le hj_pos (Polynomial.natDegree_le_of_dvd
          (Finset.dvd_prod_of_mem D hj) (by rw [← hQ_eq]; exact hQ_ne))
      have hR_nat : R.natDegree < (∏ i ∈ s₁, D i).natDegree := by
        rw [← hQ_eq]
        exact Polynomial.natDegree_mod_lt N hQ_pos.ne'
      have hD_pos1 : ∀ i ∈ s₁, 0 < (D i).natDegree := fun i hi ↦ by
        rw [hD_deg i hi]; exact ha i (Finset.mem_filter.mp hi).1
      have hcop1 : Set.Pairwise (s₁ : Set ι) (fun i j ↦ IsCoprime (D i) (D j)) :=
        hcop.mono (Finset.coe_subset.mpr (Finset.filter_subset _ s))
      obtain ⟨A₁, hA₁_deg, hA₁_eq⟩ := exists_partialFraction_finset s₁ D hD_pos1 hcop1 R hR_nat
      let A : ι → K[X] := fun i ↦ if i ∈ s₁ then A₁ i else 0
      have hA_deg : ∀ i ∈ s, (A i).natDegree < a i := fun i hi ↦ by
        dsimp [A]
        split_ifs with his1
        · rw [← hD_deg i his1]; exact hA₁_deg i his1
        · simp [ha i hi]
      have hA_zero : ∀ i ∈ s, z i = 0 → A i = 0 := fun i _ hzi ↦ by
        have hns : i ∉ s₁ := fun h ↦ (Finset.mem_filter.mp h).2 hzi
        simp [A, hns]
      have heq : algebraMap K[X] K⟮X⟯ N /
          (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)) =
          algebraMap K[X] K⟮X⟯ P +
            algebraMap K[X] K⟮X⟯ 0 / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
            ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) := by
        rw [← hden_eq, hPQ_rf, hQ_eq, map_prod, hA₁_eq]
        simp only [map_zero, zero_div, add_zero]
        congr 1
        have hsub :
            ∑ i ∈ s₁, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) =
              ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) :=
          Finset.sum_subset (Finset.filter_subset (fun i ↦ z i ≠ 0) s) fun i _ hns ↦ by
            have hns1 : i ∉ s₁ := hns
            simp [A, hns1]
        rw [← hsub]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [A, hi]
      exact ⟨0, A, by simp [hm0], hA_deg, hA_zero, heq,
        dvd_num_sub_mul_of_partialFraction s D hD_ne m N P 0 A heq⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let sOption : Finset (Option ι) := insert none (s₁.image some)
    let Dopt : Option ι → K[X]
      | none => Polynomial.X ^ m
      | some i => D i
    have hDopt_pos : ∀ u ∈ sOption, 0 < (Dopt u).natDegree := by
      intro u hu
      rcases u with _ | i
      · simpa [Dopt] using hm_pos
      · simp only [Finset.mem_insert, Finset.mem_image, sOption, Option.some.injEq,
          reduceCtorEq, false_or] at hu
        rcases hu with ⟨i, hi, rfl⟩
        rw [show Dopt (some i) = D i from rfl, hD_deg i hi]
        exact ha i (Finset.mem_filter.mp hi).1
    have hcop_opt : Set.Pairwise (sOption : Set (Option ι))
        (fun u v ↦ IsCoprime (Dopt u) (Dopt v)) := by
      intro u hu v hv huv
      rcases u with _ | i <;> rcases v with _ | j
      · exact (huv rfl).elim
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, sOption, Option.some.injEq,
          reduceCtorEq, false_or] at hv
        rcases hv with ⟨j, hj, rfl⟩
        exact Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow m
          (ha j (Finset.mem_filter.mp hj).1) (z j)
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, sOption, Option.some.injEq,
          reduceCtorEq, false_or] at hu
        rcases hu with ⟨i, hi, rfl⟩
        exact (Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow m
          (ha i (Finset.mem_filter.mp hi).1) (z i)).symm
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, sOption, Option.some.injEq,
          reduceCtorEq, false_or] at hu hv
        rcases hu with ⟨i, hi, rfl⟩
        rcases hv with ⟨j, hj, rfl⟩
        exact hcop (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) (fun h ↦ huv (congrArg some h))
    have hnone_mem : (none : Option ι) ∉ s₁.image some := by simp
    have hDopt_prod : ∏ u ∈ sOption, Dopt u = Q := by
      rw [Finset.prod_insert hnone_mem,
        Finset.prod_image (fun a _ b _ h ↦ Option.some_injective _ h)]
    have hQ_pos : 0 < Q.natDegree := by
      rw [← hDopt_prod]
      exact lt_of_lt_of_le (hDopt_pos none (Finset.mem_insert_self none _))
        (Polynomial.natDegree_le_of_dvd
          (Finset.dvd_prod_of_mem Dopt (Finset.mem_insert_self none _))
          (by rw [hDopt_prod]; exact hQ_ne))
    have hR_nat : R.natDegree < (∏ u ∈ sOption, Dopt u).natDegree := by
      rw [hDopt_prod]
      exact Polynomial.natDegree_mod_lt N hQ_pos.ne'
    obtain ⟨Aopt, hAopt_deg, hAopt_eq⟩ :=
      exists_partialFraction_finset sOption Dopt hDopt_pos hcop_opt R hR_nat
    let p := Aopt none
    let A : ι → K[X] := fun i ↦ if i ∈ s₁ then Aopt (some i) else 0
    have hp_deg : p.degree < (m : WithBot ℕ) := by
      have hp_nat : p.natDegree < m := by
        simpa [Dopt] using hAopt_deg none (Finset.mem_insert_self none _)
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0]
        exact_mod_cast hp_nat
    have hA_deg : ∀ i ∈ s, (A i).natDegree < a i := fun i hi ↦ by
      dsimp [A]
      split_ifs with his1
      · rw [← hD_deg i his1]
        exact hAopt_deg (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ his1))
      · simp [ha i hi]
    have hA_zero : ∀ i ∈ s, z i = 0 → A i = 0 := fun i _ hzi ↦ by
      have hns : i ∉ s₁ := fun h ↦ (Finset.mem_filter.mp h).2 hzi
      simp [A, hns]
    have heq : algebraMap K[X] K⟮X⟯ N /
        (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)) =
        algebraMap K[X] K⟮X⟯ P +
          algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
          ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) := by
      rw [← hden_eq, hPQ_rf]
      have hprod_opt : (∏ u ∈ sOption, algebraMap K[X] K⟮X⟯ (Dopt u)) = algebraMap K[X] K⟮X⟯ Q := by
        rw [← map_prod, hDopt_prod]
      rw [← hprod_opt, hAopt_eq, Finset.sum_insert hnone_mem,
        Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h), ← add_assoc]
      congr 1
      have hsub :
          ∑ i ∈ s₁, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) =
            ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) / algebraMap K[X] K⟮X⟯ (D i) :=
        Finset.sum_subset (Finset.filter_subset (fun i ↦ z i ≠ 0) s) fun i _ hns ↦ by
          have hns1 : i ∉ s₁ := hns
          simp [A, hns1]
      rw [← hsub]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [A, hi, Dopt]
    exact ⟨p, A, hp_deg, hA_deg, hA_zero, heq,
      dvd_num_sub_mul_of_partialFraction s D hD_ne m N P p A heq⟩

/-- Uniqueness of partial fraction numerators modulo `1 - C z * X ^ a`: if `0 < a`, `z ≠ 0`,
`IsCoprime V (1 - C z * X ^ a)`, and `A, B` both have degree `< a` and satisfy
`(1 - C z * X ^ a) ∣ U - A * V` and `(1 - C z * X ^ a) ∣ U - B * V`, then `A = B`. -/
theorem partialFraction_coeff_unique {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) {U V A B : K[X]} (hcop : IsCoprime V (1 - Polynomial.C z * Polynomial.X ^ a))
    (hA_deg : A.natDegree < a) (hB_deg : B.natDegree < a)
    (hA : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U - A * V)
    (hB : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U - B * V) : A = B := by
  let D : K[X] := 1 - Polynomial.C z * Polynomial.X ^ a
  have h1 : (1 : K[X]).natDegree < (Polynomial.C z * Polynomial.X ^ a).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow a z hz]
    exact ha
  have hD_deg : D.natDegree = a := by
    dsimp [D]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
      Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow a z hz]
  have hdvd_mul : D ∣ (B - A) * V := by
    have hsub := dvd_sub hA hB
    rwa [show (U - A * V) - (U - B * V) = (B - A) * V by ring] at hsub
  have hdvd : D ∣ B - A := hcop.symm.dvd_of_dvd_mul_right hdvd_mul
  have hdeg : (B - A).natDegree < D.natDegree := by
    rw [hD_deg]
    exact (Polynomial.natDegree_sub_le B A).trans_lt (max_lt hB_deg hA_deg)
  have hzero : B - A = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  exact (sub_eq_zero.mp hzero).symm

end PartialFraction

end RatFunc

namespace LaurentSeries

section PartialFractionEval

private lemma algebraMap_ratFunc_poly {K : Type*} [Field K] (P : K[X]) :
    ((algebraMap K[X] K⟮X⟯ P : K⟮X⟯) : K⸨X⸩) = ((P : K⟦X⟧) : K⸨X⸩) := by
  rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe]

private lemma constTerm_algebraMap_poly {K : Type*} [Field K] (P : K[X]) :
    constTerm ((algebraMap K[X] K⟮X⟯ P : K⟮X⟯) : K⸨X⸩) = P.eval 0 := by
  rw [algebraMap_ratFunc_poly, constTerm_ofPowerSeries]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

private lemma constTerm_algebraMap_poly_div_X_pow {K : Type*} [Field K] (m : ℕ) {p : K[X]}
    (hp : p.degree < (m : WithBot ℕ)) :
    constTerm (((algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) : K⟮X⟯)) :
      K⸨X⸩) = 0 := by
  rw [map_div₀, algebraMap_ratFunc_poly, algebraMap_ratFunc_poly, Polynomial.coe_pow,
    PowerSeries.coe_pow, Polynomial.coe_X, PowerSeries.coe_X]
  change constTerm (((p : K⟦X⟧) : K⸨X⸩) / (HahnSeries.single (1 : ℤ) (1 : K)) ^ m) = 0
  rw [HahnSeries.single_pow, nsmul_one, one_pow, div_eq_mul_inv, HahnSeries.inv_single, inv_one,
    mul_comm, constTerm_def, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg,
    PowerSeries.coeff_coe]
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact absurd (by exact_mod_cast hp : p.natDegree < 0) (Nat.not_lt_zero _)
  · have hnot : ¬ (m : ℤ) < 0 := by omega
    rw [ite_eq_right hnot, Int.natAbs_natCast, Polynomial.coeff_coe]
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_nat : p.natDegree < m := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp
        exact_mod_cast hp
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hp_nat

private lemma constTerm_algebraMap_poly_div_one_sub {K : Type*} [Field K] {a : ℕ} (ha : 0 < a)
    (z : K) (A : K[X]) :
    constTerm (((algebraMap K[X] K⟮X⟯ A /
      algebraMap K[X] K⟮X⟯ (1 - Polynomial.C z * Polynomial.X ^ a) : K⟮X⟯)) : K⸨X⸩) =
      A.eval 0 := by
  rw [map_div₀, algebraMap_ratFunc_poly]
  have hden_ls : ((algebraMap K[X] K⟮X⟯ (1 - Polynomial.C z * Polynomial.X ^ a) : K⟮X⟯) : K⸨X⸩) =
      (1 : K⸨X⸩) - z • HahnSeries.single (a : ℤ) (1 : K) := by
    rw [algebraMap_ratFunc_poly, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_sub,
      PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow,
      PowerSeries.coe_X]
    congr 1
    ext k
    simp [HahnSeries.single_pow, HahnSeries.coeff_single, HahnSeries.C_apply]
  rw [hden_ls, div_eq_mul_inv, inv_one_sub_smul_single ha z, ← PowerSeries.coe_mul,
    constTerm_ofPowerSeries, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_mk]
  simp

/-- Constant term evaluation of a partial fraction decomposition: if
`E = P + p / X^m + ∑ i ∈ s, A_i / (1 - z_i X^{a_i})` with `p.degree < m` and `0 < a_i`, then
`constTerm (E : K⸨X⸩) = P.eval 0 + ∑ i ∈ s, (A i).eval 0`. -/
theorem constTerm_algebraMap_ratFunc_partialFraction {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (z : ι → K) (m : ℕ) (P p : K[X])
    (A : ι → K[X]) (hp : p.degree < (m : WithBot ℕ)) :
    constTerm (((algebraMap K[X] K⟮X⟯ P +
        algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) +
        ∑ i ∈ s, algebraMap K[X] K⟮X⟯ (A i) /
          algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (z i) * Polynomial.X ^ (a i)) : K⟮X⟯)) : K⸨X⸩) =
      P.eval 0 + ∑ i ∈ s, (A i).eval 0 := by
  change constTerm (algebraMap K⟮X⟯ K⸨X⸩ _) = _
  rw [map_add, map_add, map_sum, constTerm_add, constTerm_add]
  have h1 : constTerm ((algebraMap K[X] K⟮X⟯ P : K⟮X⟯) : K⸨X⸩) = P.eval 0 :=
    constTerm_algebraMap_poly P
  have h2 : constTerm (((algebraMap K[X] K⟮X⟯ p /
      algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) : K⟮X⟯)) : K⸨X⸩) = 0 :=
    constTerm_algebraMap_poly_div_X_pow m hp
  have h3 : constTerm (∑ i ∈ s, ((algebraMap K[X] K⟮X⟯ (A i) /
      algebraMap K[X] K⟮X⟯ (1 - Polynomial.C (z i) * Polynomial.X ^ (a i)) : K⟮X⟯) : K⸨X⸩)) =
      ∑ i ∈ s, (A i).eval 0 := by
    classical
    clear h1 h2
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his, constTerm_add,
        ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)),
        constTerm_algebraMap_poly_div_one_sub (ha i (Finset.mem_insert_self i s))]
  rw [h1, h2, h3, add_zero]

end PartialFractionEval

section ExponentialTodd

private noncomputable def shiftPowerSeries {R : Type*} [Ring R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ PowerSeries.coeff (n + 1) f

private lemma coeff_shiftPowerSeries {R : Type*} [Ring R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shiftPowerSeries f) = PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

private lemma exp_sub_exp_eq_X_mul {K : Type*} [Field K] [CharZero K] (a b : K) :
    PowerSeries.rescale a (PowerSeries.exp K) - PowerSeries.rescale b (PowerSeries.exp K) =
      PowerSeries.X * shiftPowerSeries
        (PowerSeries.rescale a (PowerSeries.exp K) -
          PowerSeries.rescale b (PowerSeries.exp K)) := by
  ext n
  rcases n with _ | n
  · simp only [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_rescale, pow_zero,
      one_mul, sub_self]
  · simp [PowerSeries.coeff_succ_X_mul, coeff_shiftPowerSeries]

private lemma one_sub_exp_eq_X_mul {K : Type*} [Field K] [CharZero K] (a : K) :
    1 - PowerSeries.rescale a (PowerSeries.exp K) =
      PowerSeries.X * shiftPowerSeries (1 - PowerSeries.rescale a (PowerSeries.exp K)) := by
  ext n
  rcases n with _ | n
  · rw [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, pow_zero, one_mul,
      show algebraMap ℚ K (1 / (Nat.factorial 0 : ℚ)) = 1 by simp, sub_self]
  · simp [PowerSeries.coeff_succ_X_mul, coeff_shiftPowerSeries]

private lemma constTerm_X_mul_div_X_mul_sq {K : Type*} [Field K] (numS G : K⟦X⟧)
    (hG : PowerSeries.constantCoeff G ≠ 0) :
    constTerm ((HahnSeries.single (1 : ℤ) (1 : K) * (numS : K⸨X⸩)) /
        ((HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K)) *
          (G : K⸨X⸩))) =
      PowerSeries.coeff 1 (numS * G⁻¹) := by
  have hG_ls_mul : (G : K⸨X⸩) * ((G⁻¹ : K⟦X⟧) : K⸨X⸩) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel G hG, PowerSeries.coe_one]
  have hG_inv_ls : ((G : K⸨X⸩))⁻¹ = ((G⁻¹ : K⟦X⟧) : K⸨X⸩) :=
    inv_eq_of_mul_eq_one_right hG_ls_mul
  have hratio :
      (HahnSeries.single (1 : ℤ) (1 : K) * (numS : K⸨X⸩)) /
          ((HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K)) *
            (G : K⸨X⸩)) =
        HahnSeries.single (-1 : ℤ) (1 : K) * (((numS * G⁻¹ : K⟦X⟧) : K⸨X⸩)) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv, HahnSeries.inv_single, inv_one, hG_inv_ls]
    have hmul : (HahnSeries.single (1 : ℤ) (1 : K) * (numS : K⸨X⸩)) *
        ((HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (-1 : ℤ) (1 : K)) *
          ((G⁻¹ : K⟦X⟧) : K⸨X⸩)) =
        (HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.single (-1 : ℤ) (1 : K)) *
          (HahnSeries.single (-1 : ℤ) (1 : K) * ((numS : K⸨X⸩) * ((G⁻¹ : K⟦X⟧) : K⸨X⸩))) := by
      ring
    rw [hmul, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    change (1 : K⸨X⸩) * _ = _
    rw [one_mul, ← PowerSeries.coe_mul]
  rw [hratio, constTerm_def, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeff_coe_powerSeries]

/-- Exponential Todd constant-term identity: over any field `K` of characteristic zero, if
`h₁ ≠ 0` and `h₂ ≠ 0`, then the constant term of
`(exp(h₃ s) - exp(h₄ s)) / ((1 - exp(h₁ s)) * (1 - exp(h₂ s)))` in `K⸨s⸩` equals
`(h₄ - h₃) * (h₁ + h₂ - h₃ - h₄) / (2 * h₁ * h₂)`. -/
theorem constTerm_exp_diff_div_one_sub {K : Type*} [Field K] [CharZero K] {h₁ h₂ : K}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (h₃ h₄ : K) :
    constTerm
        ((((PowerSeries.rescale h₃ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩) -
            ((PowerSeries.rescale h₄ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)) /
          (((1 : K⸨X⸩) - ((PowerSeries.rescale h₁ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)) *
            ((1 : K⸨X⸩) - ((PowerSeries.rescale h₂ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)))) =
      (h₄ - h₃) * (h₁ + h₂ - h₃ - h₄) / (2 * h₁ * h₂) := by
  let numS : K⟦X⟧ := shiftPowerSeries
    (PowerSeries.rescale h₃ (PowerSeries.exp K) - PowerSeries.rescale h₄ (PowerSeries.exp K))
  let g₁ : K⟦X⟧ := shiftPowerSeries (1 - PowerSeries.rescale h₁ (PowerSeries.exp K))
  let g₂ : K⟦X⟧ := shiftPowerSeries (1 - PowerSeries.rescale h₂ (PowerSeries.exp K))
  have hnum_coeff0 : PowerSeries.coeff 0 numS = h₃ - h₄ := by
    simp [numS, coeff_shiftPowerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hnum_coeff1 : PowerSeries.coeff 1 numS = (h₃ ^ 2 - h₄ ^ 2) / 2 := by
    simp only [numS, coeff_shiftPowerSeries, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, Nat.factorial]
    norm_num
    ring
  have hg₁_coeff0 : PowerSeries.coeff 0 g₁ = -h₁ := by
    simp [g₁, coeff_shiftPowerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hg₁_coeff1 : PowerSeries.coeff 1 g₁ = -h₁ ^ 2 / 2 := by
    simp only [g₁, coeff_shiftPowerSeries, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.factorial]
    norm_num
    ring
  have hg₂_coeff0 : PowerSeries.coeff 0 g₂ = -h₂ := by
    simp [g₂, coeff_shiftPowerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hg₂_coeff1 : PowerSeries.coeff 1 g₂ = -h₂ ^ 2 / 2 := by
    simp only [g₂, coeff_shiftPowerSeries, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.factorial]
    norm_num
    ring
  let G : K⟦X⟧ := g₁ * g₂
  have hG_coeff0 : PowerSeries.coeff 0 G = h₁ * h₂ := by
    dsimp only [G]
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [hg₁_coeff0, hg₂_coeff0]
  have hG_const : PowerSeries.constantCoeff G = h₁ * h₂ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG_coeff0]
  have hG_const_ne : PowerSeries.constantCoeff G ≠ 0 := by
    rw [hG_const]; exact mul_ne_zero hh₁ hh₂
  have hG_coeff1 : PowerSeries.coeff 1 G = h₁ * h₂ * (h₁ + h₂) / 2 := by
    dsimp only [G]
    rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg₁_coeff0, hg₁_coeff1, hg₂_coeff0,
      hg₂_coeff1]
    ring
  have hGinv_coeff0 : PowerSeries.coeff 0 G⁻¹ = (h₁ * h₂)⁻¹ := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, hG_const]
  have hGinv_coeff1 : PowerSeries.coeff 1 G⁻¹ = -(h₁ + h₂) / (2 * h₁ * h₂) := by
    rw [PowerSeries.coeff_inv, ite_eq_right (by omega : (1 : ℕ) ≠ 0), hG_const]
    have hanti1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [hanti1, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hG_coeff1, hGinv_coeff0]
    field_simp [hh₁, hh₂]
    ring
  have hnum_ls :
      (((PowerSeries.rescale h₃ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩) -
        ((PowerSeries.rescale h₄ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)) =
        HahnSeries.single (1 : ℤ) (1 : K) * (numS : K⸨X⸩) := by
    rw [← PowerSeries.coe_sub, exp_sub_exp_eq_X_mul, PowerSeries.coe_mul, PowerSeries.coe_X]
  have hden_ls :
      (((1 : K⸨X⸩) - ((PowerSeries.rescale h₁ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)) *
        ((1 : K⸨X⸩) - ((PowerSeries.rescale h₂ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩))) =
        (HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K)) *
          (G : K⸨X⸩) := by
    have h1 : ((1 : K⸨X⸩) - ((PowerSeries.rescale h₁ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)) =
        HahnSeries.single (1 : ℤ) (1 : K) * (g₁ : K⸨X⸩) := by
      rw [← PowerSeries.coe_one, ← PowerSeries.coe_sub, one_sub_exp_eq_X_mul,
        PowerSeries.coe_mul, PowerSeries.coe_X]
    have h2 : ((1 : K⸨X⸩) - ((PowerSeries.rescale h₂ (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)) =
        HahnSeries.single (1 : ℤ) (1 : K) * (g₂ : K⸨X⸩) := by
      rw [← PowerSeries.coe_one, ← PowerSeries.coe_sub, one_sub_exp_eq_X_mul,
        PowerSeries.coe_mul, PowerSeries.coe_X]
    rw [h1, h2]
    dsimp only [G]
    rw [PowerSeries.coe_mul]
    ring
  rw [hnum_ls, hden_ls, constTerm_X_mul_div_X_mul_sq numS G hG_const_ne,
    PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hnum_coeff0, hnum_coeff1, hGinv_coeff0,
    hGinv_coeff1]
  field_simp [hh₁, hh₂]
  ring

end ExponentialTodd

end LaurentSeries
