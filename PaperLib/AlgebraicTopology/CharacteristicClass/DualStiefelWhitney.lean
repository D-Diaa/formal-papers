module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Universal Dual Stiefel–Whitney Polynomials, Borel Ideals, and Oriented Reductions

Constructs the universal dual Stiefel–Whitney polynomials `dualSWPoly k r ∈ (ZMod 2)[w₁, …, wₖ]`
(`wᵢ = X (i - 1)` of weight `i`), proves power-series inversion
`(1 + w₁ t + ⋯ + wₖ tᵏ)⁻¹ = ∑ r, w̄ᵣ tʳ`, derives their multinomial expansion and weighted
homogeneity, and develops Borel ideals (`borelIdealOfCodim`, `borelIdeal`) and mod-`w₁` oriented
reductions (`orientedDualSWPoly`, `orientedDualSWPolyInt`), including `2ⁱ`-step Frobenius
recurrences, the shift identity `w₃^(2ⁱ - 1) * gᵣ^(2ⁱ) = g_{2ⁱ(r+3) - 3}`, Korbaš vanishing
`g_{2ᵗ - 3} = 0`, `w₄`-free identities, rank-4 coefficients, and low-degree witnesses.

## Main declarations

- `AlgebraicTopology.swWeight`, `AlgebraicTopology.dualSWPoly`,
  `AlgebraicTopology.totalSWPowerSeries`, `AlgebraicTopology.dualSWPowerSeries`,
  `AlgebraicTopology.totalSWPowerSeries_mul_dualSWPowerSeries`,
  `AlgebraicTopology.isWeightedHomogeneous_dualSWPoly`, `AlgebraicTopology.coeff_dualSWPoly`,
  `AlgebraicTopology.borelIdealOfCodim`, `AlgebraicTopology.borelIdeal`.
- `AlgebraicTopology.orientedSWWeight`, `AlgebraicTopology.killW1`, `AlgebraicTopology.killLast`,
  `AlgebraicTopology.orientedDualSWPoly`, `AlgebraicTopology.orientedDualSWPolyInt`,
  `AlgebraicTopology.orientedBorelIdealOfCodim`, `AlgebraicTopology.orientedBorelIdeal`,
  `AlgebraicTopology.orientedDualSWPolyInt_recurrence_pow_two`,
  `AlgebraicTopology.orientedDualSWPolyInt_three_frobenius_shift`,
  `AlgebraicTopology.orientedDualSWPoly_three_pow_two_sub_three`,
  `AlgebraicTopology.orientedDualSWPoly_three_eq_rename_two`.
- `PaperLib.MvPolynomial.subsetSumFactor`, `PaperLib.MvPolynomial.subsetSumFactor_def`,
  `PaperLib.MvPolynomial.subsetSumFactor_one`, `PaperLib.MvPolynomial.subsetSumFactor_ne_zero`,
  `PaperLib.MvPolynomial.isHomogeneous_subsetSumFactor`,
  `PaperLib.MvPolynomial.isSymmetric_subsetSumFactor`.
-/

@[expose] public section

namespace AlgebraicTopology

open MvPolynomial
open scoped Nat

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-! ### Private combinatorial and characteristic-2 helpers -/

private lemma finsupp_multinomial_eq_sum_sub_single {α : Type*} {d : α →₀ ℕ} (hd : d ≠ 0) :
    d.multinomial = ∑ j ∈ d.support, (d - Finsupp.single j 1).multinomial := by
  classical
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (d i))
  rw [Finsupp.multinomial_eq, Nat.multinomial_spec, Finset.mul_sum]
  obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hd
  have hsum_pos : 0 < ∑ i ∈ d.support, d i := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨j₀, hj₀, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)⟩
  have hterm : ∀ j ∈ d.support,
      (∏ i ∈ d.support, (d i)!) * (d - Finsupp.single j 1).multinomial =
        d j * ((∑ i ∈ d.support, d i) - 1)! := fun j hj ↦ by
    let e : α →₀ ℕ := d - Finsupp.single j 1
    have hdj : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hsub : e.support ⊆ d.support := fun i hi ↦ by
      rw [Finsupp.mem_support_iff] at hi ⊢; exact fun h0 ↦ hi (by simp [e, Finsupp.tsub_apply, h0])
    have he_ne : ∀ i ∈ d.support.erase j, e i = d i := fun i hi ↦ by
      simp [e, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    have hprod_eq : ∏ i ∈ d.support, (d i)! = d j * ∏ i ∈ d.support, (e i)! := by
      rw [← Finset.mul_prod_erase d.support (fun i ↦ (d i)!) hj,
        ← Finset.mul_prod_erase d.support (fun i ↦ (e i)!) hj, ← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi ↦ by rw [he_ne i hi])
      simp only [e, Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact (Nat.mul_factorial_pred (Finsupp.mem_support_iff.mp hj)).symm
    have hsum_eq : ∑ i ∈ d.support, e i = (∑ i ∈ d.support, d i) - 1 := by
      rw [← Finset.add_sum_erase d.support (fun i ↦ e i) hj,
        ← Finset.add_sum_erase d.support (fun i ↦ d i) hj,
        show ∑ i ∈ d.support.erase j, e i = ∑ i ∈ d.support.erase j, d i from
          Finset.sum_congr rfl fun i hi ↦ he_ne i hi]
      simp only [e, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [show d - Finsupp.single j 1 = e from rfl, Finsupp.multinomial_eq_of_support_subset hsub,
      hprod_eq, mul_assoc, Nat.multinomial_spec, hsum_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Nat.mul_factorial_pred hsum_pos.ne']

private lemma finsupp_multinomial_embDomain {α β : Type*} (f : α ↪ β) (d : α →₀ ℕ) :
    (d.embDomain f).multinomial = d.multinomial := by
  simp only [Finsupp.multinomial_eq, Nat.multinomial, Finsupp.support_embDomain,
    Finset.sum_map, Finset.prod_map, Finsupp.embDomain_apply_self]

private lemma sum_sum_eq_sum_diag_of_symm {k : ℕ} {A : Type*} [AddCommMonoid A]
    (hchar : ∀ a : A, a + a = 0) (F : Fin k → Fin k → A) (hsym : ∀ j l, F j l = F l j) :
    ∑ j : Fin k, ∑ l : Fin k, F j l = ∑ j : Fin k, F j j := by
  have hsplit : ∀ j : Fin k, ∑ l : Fin k, F j l =
      F j j + (∑ l ∈ Finset.univ.filter (j < ·), F j l) +
        (∑ l ∈ Finset.univ.filter (· < j), F j l) := fun j ↦ by
    have hpart : (Finset.univ : Finset (Fin k)) =
        insert j (Finset.univ.filter (j < ·) ∪ Finset.univ.filter (· < j)) := by
      ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy l j with h | rfl | h <;> tauto
    have hdisj : Disjoint (Finset.univ.filter (j < ·)) (Finset.univ.filter (· < j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert (by simp), Finset.sum_union hdisj, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (· < j), F j l) =
      (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (j < ·), F j l) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hsym]
  rw [add_assoc, hswap, hchar, add_zero]

private lemma not_X_dvd_of_coeff_ne_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {i : σ} {d : σ →₀ ℕ} (hd : d i = 0) (hp : p.coeff d ≠ 0) :
    ¬ X i ∣ p := by
  classical
  rintro ⟨q, rfl⟩
  exact hp (by rw [coeff_X_mul']; simp [Finsupp.mem_support_iff, hd])

private lemma span_ne_top_of_constantCoeff_eq_zero {k : ℕ} {S : Set (MvPolynomial (Fin k) (ZMod 2))}
    (hS : ∀ p ∈ S, constantCoeff p = 0) : Ideal.span S ≠ ⊤ := fun htop ↦ by
  have h0 : constantCoeff (1 : MvPolynomial (Fin k) (ZMod 2)) = 0 :=
    (Ideal.span_le.mpr (fun p hp ↦ hS p hp) : Ideal.span S ≤ RingHom.ker _) (htop ▸ trivial)
  rw [map_one] at h0; exact one_ne_zero h0

/-! ### Universal dual Stiefel–Whitney polynomials and power series -/

/-- Cohomological weights `1, 2, …, k` on `w₁, …, wₖ` (`X 0, …, X (k - 1)`). -/
def swWeight (k : ℕ) : Fin k → ℕ := fun i ↦ i.1 + 1

theorem swWeight_def (k : ℕ) : swWeight k = fun i : Fin k ↦ i.1 + 1 := rfl

@[simp, grind =] theorem swWeight_apply (k : ℕ) (i : Fin k) : swWeight k i = i.1 + 1 := rfl

theorem swWeight_pos (k : ℕ) (i : Fin k) : 0 < swWeight k i := Nat.succ_pos i.1

/-- Universal dual Stiefel–Whitney polynomials `w̄ᵣ ∈ (ZMod 2)[w₁, …, wₖ]`, defined recursively by
`w̄₀ = 1` and `w̄ᵣ = ∑_{j < k, j + 1 ≤ r} w_{j+1} * w̄_{r - (j + 1)}`. -/
noncomputable def dualSWPoly (k : ℕ) : ℕ → MvPolynomial (Fin k) (ZMod 2)
  | 0 => 1
  | r + 1 => ∑ j : Fin k, if j.1 ≤ r then X j * dualSWPoly k (r - j.1) else 0

@[simp, grind =] theorem dualSWPoly_zero (k : ℕ) : dualSWPoly k 0 = 1 := by rw [dualSWPoly]

/-- Successor recurrence for `dualSWPoly`. -/
theorem dualSWPoly_succ (k r : ℕ) :
    dualSWPoly k (r + 1) = ∑ j : Fin k, if j.1 ≤ r then X j * dualSWPoly k (r - j.1) else 0 := by
  rw [dualSWPoly]

/-- Positive-degree recurrence for `dualSWPoly`:
`w̄ᵣ = ∑_{j < k, j + 1 ≤ r} w_{j+1} * w̄_{r - (j + 1)}` for `r ≥ 1`. -/
theorem dualSWPoly_recurrence (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    dualSWPoly k r =
      ∑ j : Fin k, if j.1 + 1 ≤ r then X j * dualSWPoly k (r - (j.1 + 1)) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  rw [dualSWPoly_succ]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

/-- Unconditional recurrence for `dualSWPoly` once `k ≤ r` and `1 ≤ r`. -/
theorem dualSWPoly_recurrence_of_le (k : ℕ) {r : ℕ} (hr : k ≤ r) (hk : 1 ≤ r) :
    dualSWPoly k r = ∑ j : Fin k, X j * dualSWPoly k (r - (j.1 + 1)) := by
  rw [dualSWPoly_recurrence k hk]
  exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left (Nat.le_trans j.2 hr)

/-- Total Stiefel–Whitney power series `1 + w₁ t + ⋯ + wₖ tᵏ ∈ (ZMod 2)[w₁, …, wₖ]⟦t⟧`. -/
noncomputable def totalSWPowerSeries (k : ℕ) : PowerSeries (MvPolynomial (Fin k) (ZMod 2)) :=
  1 + ∑ j : Fin k, PowerSeries.C (X j) * PowerSeries.X ^ (j.1 + 1)

theorem totalSWPowerSeries_def (k : ℕ) :
    totalSWPowerSeries k = 1 + ∑ j : Fin k, PowerSeries.C (X j) * PowerSeries.X ^ (j.1 + 1) := rfl

/-- Generating power series `∑_{r ≥ 0} w̄ᵣ tʳ ∈ (ZMod 2)[w₁, …, wₖ]⟦t⟧`. -/
noncomputable def dualSWPowerSeries (k : ℕ) : PowerSeries (MvPolynomial (Fin k) (ZMod 2)) :=
  PowerSeries.mk (dualSWPoly k)

theorem dualSWPowerSeries_def (k : ℕ) : dualSWPowerSeries k = PowerSeries.mk (dualSWPoly k) := rfl

@[simp, grind =] theorem coeff_dualSWPowerSeries (k r : ℕ) :
    PowerSeries.coeff r (dualSWPowerSeries k) = dualSWPoly k r := PowerSeries.coeff_mk r _

/-- Power-series inversion: `(1 + w₁ t + ⋯ + wₖ tᵏ) * (∑_{r ≥ 0} w̄ᵣ tʳ) = 1`. -/
theorem totalSWPowerSeries_mul_dualSWPowerSeries (k : ℕ) :
    totalSWPowerSeries k * dualSWPowerSeries k = 1 := by
  ext n
  rw [totalSWPowerSeries_def, add_mul, one_mul, Finset.sum_mul, map_add, map_sum,
    coeff_dualSWPowerSeries, PowerSeries.coeff_one]
  have hterm : ∀ j : Fin k,
      PowerSeries.coeff n (PowerSeries.C (X j) * PowerSeries.X ^ (j.1 + 1) * dualSWPowerSeries k) =
        if j.1 + 1 ≤ n then X j * dualSWPoly k (n - (j.1 + 1)) else 0 := fun j ↦ by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_dualSWPowerSeries]
    split_ifs <;> simp
  simp_rw [hterm]; cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), ← dualSWPoly_recurrence k (Nat.succ_pos m)]
    exact CharTwo.add_self_eq_zero _

/-- Commuted power-series inversion: `(∑_{r ≥ 0} w̄ᵣ tʳ) * (1 + w₁ t + ⋯ + wₖ tᵏ) = 1`. -/
theorem dualSWPowerSeries_mul_totalSWPowerSeries (k : ℕ) :
    dualSWPowerSeries k * totalSWPowerSeries k = 1 :=
  mul_comm (dualSWPowerSeries k) _ ▸ totalSWPowerSeries_mul_dualSWPowerSeries k

/-- Each `dualSWPoly k r` is weighted homogeneous of degree `r` for `swWeight k`. -/
theorem isWeightedHomogeneous_dualSWPoly (k r : ℕ) :
    (dualSWPoly k r).IsWeightedHomogeneous (swWeight k) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => exact dualSWPoly_zero k ▸ isWeightedHomogeneous_one (ZMod 2) (swWeight k)
    | succ m =>
      rw [dualSWPoly_succ]
      refine IsWeightedHomogeneous.sum Finset.univ _ (m + 1) fun j _ ↦ ?_
      split_ifs with hj
      · rw [show m + 1 = j.1 + 1 + (m - j.1) by omega]
        exact (isWeightedHomogeneous_X (ZMod 2) (swWeight k) j).mul
          (ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1)))
      · exact isWeightedHomogeneous_zero (ZMod 2) (swWeight k) (m + 1)

/-- Explicit multinomial closed form for `dualSWPoly k r`: the coefficient of `d` is
`Nat.multinomial d.support d` mod `2` when `Finsupp.weight (swWeight k) d = r`, else `0`. -/
theorem coeff_dualSWPoly (k r : ℕ) (d : Fin k →₀ ℕ) :
    (dualSWPoly k r).coeff d =
      if Finsupp.weight (swWeight k) d = r then (Nat.multinomial d.support d : ZMod 2) else 0 := by
  induction r using Nat.strongRecOn generalizing d with
  | ind r ih =>
    cases r with
    | zero =>
      rw [dualSWPoly_zero, coeff_one]
      by_cases hd : d = 0
      · subst hd; simp
      · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
        have hpos : 0 < Finsupp.weight (swWeight k) d := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, hi,
            Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (swWeight_pos k i)⟩
        rw [ite_eq_right (Ne.symm hd), ite_eq_right hpos.ne']
    | succ m =>
      rw [dualSWPoly_succ, coeff_sum]
      have hterm : ∀ j : Fin k, (if j.1 ≤ m then X j * dualSWPoly k (m - j.1) else 0).coeff d =
          if j.1 ≤ m ∧ j ∈ d.support then
            (dualSWPoly k (m - j.1)).coeff (d - Finsupp.single j 1) else 0 := fun j ↦ by
        by_cases hj : j.1 ≤ m <;> simp [hj, coeff_X_mul']
      have hws : ∀ j ∈ d.support,
          Finsupp.weight (swWeight k) (d - Finsupp.single j 1) + (j.1 + 1) =
            Finsupp.weight (swWeight k) d := fun j hj ↦ by
        have hle : Finsupp.single j 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
        simpa [map_add, Finsupp.weight_apply, swWeight_apply] using
          congrArg (Finsupp.weight (swWeight k)) (tsub_add_cancel_of_le hle)
      simp_rw [hterm]
      split_ifs with hw
      · have hd_ne : d ≠ 0 := by rintro rfl; simp at hw
        have hcollapse : ∀ j : Fin k,
            (if j.1 ≤ m ∧ j ∈ d.support then
              (dualSWPoly k (m - j.1)).coeff (d - Finsupp.single j 1) else 0) =
              if j ∈ d.support then ((d - Finsupp.single j 1).multinomial : ZMod 2) else 0 := by
          intro j; by_cases hj : j ∈ d.support
          · have := hws j hj
            rw [ite_eq_left ⟨by omega, hj⟩, ite_eq_left hj,
              ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1)) _,
              ite_eq_left (by omega), Finsupp.multinomial_eq]
          · simp [hj]
        simp_rw [hcollapse, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← Nat.cast_sum, ← finsupp_multinomial_eq_sum_sub_single hd_ne, Finsupp.multinomial_eq]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hjm
        · have := hws j hjm.2
          rw [ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1)) _, ite_eq_right (by omega)]
        · rfl

/-- For `k ≥ 1`, the monomial `w₁ʳ` appears in `dualSWPoly k r` with coefficient `1`. -/
theorem coeff_dualSWPoly_single_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (dualSWPoly k r).coeff (Finsupp.single ⟨0, hk⟩ r) = 1 := by
  rw [coeff_dualSWPoly, ite_eq_left (by simp [Finsupp.weight_apply, swWeight_apply]),
    ← Finsupp.multinomial_eq,
    Finsupp.multinomial_eq_of_support_subset Finsupp.support_single_subset,
    Nat.multinomial_singleton, Nat.cast_one]

/-- For `k ≥ 1`, every universal dual Stiefel–Whitney polynomial `dualSWPoly k r` is nonzero. -/
theorem dualSWPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : dualSWPoly k r ≠ 0 := fun h ↦ by
  have h1 := coeff_dualSWPoly_single_zero hk r; rw [h] at h1; simp at h1

/-- For `k ≥ 2`, no generator `wᵢ` with `i ≥ 2` (`i.1 ≠ 0`) divides `dualSWPoly k r`. -/
theorem not_X_dvd_dualSWPoly {k : ℕ} (hk : 2 ≤ k) {i : Fin k} (hi : i.1 ≠ 0) (r : ℕ) :
    ¬ X i ∣ dualSWPoly k r :=
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  not_X_dvd_of_coeff_ne_zero (d := Finsupp.single ⟨0, hk1⟩ r)
    (Finsupp.single_eq_of_ne fun h ↦ hi (congrArg Fin.val h))
    (by rw [coeff_dualSWPoly_single_zero hk1 r]; exact one_ne_zero)

/-! ### Borel ideals of universal Grassmannian cohomology -/

/-- The Borel ideal `(w̄_{m+1}, …, w̄_{m+k})` of codimension `m` in `(ZMod 2)[w₁, …, wₖ]`. -/
noncomputable def borelIdealOfCodim (m k : ℕ) : Ideal (MvPolynomial (Fin k) (ZMod 2)) :=
  Ideal.span (Set.range fun j : Fin k ↦ dualSWPoly k (m + 1 + j.1))

theorem borelIdealOfCodim_def (m k : ℕ) :
    borelIdealOfCodim m k = Ideal.span (Set.range fun j : Fin k ↦ dualSWPoly k (m + 1 + j.1)) := rfl

/-- The Grassmannian Borel ideal `I_{n,k} = (w̄_{n-k+1}, …, w̄ₙ) ⊆ (ZMod 2)[w₁, …, wₖ]`. -/
noncomputable def borelIdeal (n k : ℕ) : Ideal (MvPolynomial (Fin k) (ZMod 2)) :=
  borelIdealOfCodim (n - k) k

theorem borelIdeal_def (n k : ℕ) : borelIdeal n k = borelIdealOfCodim (n - k) k := rfl

/-- Every `dualSWPoly k r` with `r > m` belongs to `borelIdealOfCodim m k`. -/
theorem dualSWPoly_mem_borelIdealOfCodim (m k : ℕ) {r : ℕ} (hr : m < r) :
    dualSWPoly k r ∈ borelIdealOfCodim m k := by
  revert hr
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    by_cases hle : r ≤ m + k
    · exact Ideal.subset_span ⟨⟨r - (m + 1), by omega⟩, by dsimp only; congr 1; omega⟩
    · rw [dualSWPoly_recurrence k (by omega)]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      have : j.1 < k := j.2
      split_ifs with hj
      · exact Ideal.mul_mem_left _ _ (ih (r - (j.1 + 1)) (by omega) (by omega))
      · exact Ideal.zero_mem _

/-- Every `dualSWPoly k r` with `r > n - k` belongs to `borelIdeal n k`. -/
theorem dualSWPoly_mem_borelIdeal {n k r : ℕ} (hr : n - k < r) :
    dualSWPoly k r ∈ borelIdeal n k := dualSWPoly_mem_borelIdealOfCodim (n - k) k hr

/-- `borelIdealOfCodim m k` is a weighted-homogeneous ideal for `swWeight k`. -/
theorem borelIdealOfCodim_isHomogeneous (m k : ℕ) :
    (borelIdealOfCodim m k).IsHomogeneous (weightedHomogeneousSubmodule (ZMod 2) (swWeight k)) := by
  rw [borelIdealOfCodim_def]; refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨j, rfl⟩; exact ⟨m + 1 + j.1, isWeightedHomogeneous_dualSWPoly k (m + 1 + j.1)⟩

/-- Membership in `borelIdealOfCodim m k` is equivalent to membership of every weighted
homogeneous component. -/
theorem mem_borelIdealOfCodim_iff_weightedHomogeneousComponent (m k : ℕ)
    (p : MvPolynomial (Fin k) (ZMod 2)) :
    p ∈ borelIdealOfCodim m k ↔
      ∀ d : ℕ, weightedHomogeneousComponent (swWeight k) d p ∈ borelIdealOfCodim m k :=
  mem_iff_weightedHomogeneousComponent_mem (ZMod 2) (swWeight k)
    (borelIdealOfCodim_isHomogeneous m k) p

/-- `borelIdealOfCodim m k` is a proper ideal: `1 ∉ borelIdealOfCodim m k`. -/
theorem borelIdealOfCodim_ne_top (m k : ℕ) : borelIdealOfCodim m k ≠ ⊤ :=
  span_ne_top_of_constantCoeff_eq_zero <| by
    rintro _ ⟨j, rfl⟩; rw [constantCoeff_eq, coeff_dualSWPoly]
    exact ite_eq_right (by rw [map_zero]; omega)

/-! ### Variable-killing homomorphisms and oriented dual Stiefel–Whitney polynomials -/

/-- Cohomological weights `2, 3, …, k + 1` on `w₂, …, wₖ₊₁` (`X 0, …, X (k - 1)`). -/
def orientedSWWeight (k : ℕ) : Fin k → ℕ := fun i ↦ i.1 + 2

theorem orientedSWWeight_def (k : ℕ) : orientedSWWeight k = fun i : Fin k ↦ i.1 + 2 := rfl

@[simp, grind =] theorem orientedSWWeight_apply (k : ℕ) (i : Fin k) :
    orientedSWWeight k i = i.1 + 2 := rfl

theorem orientedSWWeight_pos (k : ℕ) (i : Fin k) : 0 < orientedSWWeight k i := Nat.succ_pos _

/-- The `ZMod 2`-algebra homomorphism killing `w₁` (`X 0 ↦ 0`) and shifting `X (i.succ) ↦ X i`. -/
noncomputable def killW1 (k : ℕ) :
    MvPolynomial (Fin (k + 1)) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin k) (ZMod 2) :=
  aeval (Fin.cases 0 X)

theorem killW1_def (k : ℕ) :
    killW1 k = aeval (Fin.cases (0 : MvPolynomial (Fin k) (ZMod 2)) X) := rfl

@[simp, grind =] theorem killW1_X_zero (k : ℕ) : killW1 k (X 0) = 0 := by simp [killW1_def]

@[simp, grind =] theorem killW1_X_succ (k : ℕ) (i : Fin k) : killW1 k (X i.succ) = X i := by
  simp [killW1_def]

@[simp, grind =] theorem killW1_rename_succ (k : ℕ) (p : MvPolynomial (Fin k) (ZMod 2)) :
    killW1 k (rename Fin.succ p) = p :=
  AlgHom.congr_fun ((algHom_ext fun i ↦ by simp) :
    (killW1 k).comp (rename Fin.succ) = AlgHom.id _ _) p

/-- `killW1 k` is surjective. -/
theorem killW1_surjective (k : ℕ) : Function.Surjective (killW1 k) :=
  fun p ↦ ⟨rename Fin.succ p, killW1_rename_succ k p⟩

/-- Monomial coefficients under `killW1`:
`(killW1 k p).coeff d = p.coeff (d.embDomain (Fin.succEmb k))`. -/
theorem coeff_killW1 (k : ℕ) (p : MvPolynomial (Fin (k + 1)) (ZMod 2)) (d : Fin k →₀ ℕ) :
    (killW1 k p).coeff d = p.coeff (d.embDomain (Fin.succEmb k)) := by
  let g : Fin (k + 1) → MvPolynomial (Fin k) (ZMod 2) := Fin.cases 0 X
  have h0mem : (0 : Fin (k + 1)) ∉ Set.range (Fin.succEmb k) := by
    rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [killW1_def, aeval_monomial, coeff_monomial]
    by_cases h0 : e 0 = 0
    · let d' : Fin k →₀ ℕ :=
        Finsupp.onFinset Finset.univ (fun i ↦ e i.succ) (fun _ _ ↦ Finset.mem_univ _)
      have he : e = d'.embDomain (Fin.succEmb k) := by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · rw [h0, Finsupp.embDomain_of_notMem_range]; exact h0mem
        · exact (Finsupp.embDomain_apply_self (Fin.succEmb k) d' i).symm
      have hprod : e.prod (fun j n ↦ g j ^ n) = monomial d' 1 := by
        rw [he, Finsupp.prod_embDomain, monomial_eq, map_one, one_mul]
        exact Finsupp.prod_congr fun i _ ↦ by simp [g]
      change (algebraMap (ZMod 2) _ c * e.prod (fun j n ↦ g j ^ n)).coeff d = _
      rw [hprod, algebraMap_eq, C_mul_monomial, mul_one, coeff_monomial, he]
      simp [(Finsupp.embDomain_injective (Fin.succEmb k)).eq_iff]
    · have hprod : e.prod (fun j n ↦ g j ^ n) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h0) (by simp [g, zero_pow h0])
      have hne : e ≠ d.embDomain (Fin.succEmb k) := fun heq ↦
        h0 (by rw [heq, Finsupp.embDomain_of_notMem_range]; exact h0mem)
      change (algebraMap (ZMod 2) _ c * e.prod (fun j n ↦ g j ^ n)).coeff d = _
      rw [hprod, mul_zero, ite_eq_right hne]; simp
  | add _ _ hp hq => simp [map_add, hp, hq]

/-- `killW1 k` maps `swWeight (k + 1)`-weighted homogeneous polynomials to
`orientedSWWeight k`-weighted homogeneous polynomials of the same degree. -/
theorem killW1_isWeightedHomogeneous {k r : ℕ} {p : MvPolynomial (Fin (k + 1)) (ZMod 2)}
    (hp : p.IsWeightedHomogeneous (swWeight (k + 1)) r) :
    (killW1 k p).IsWeightedHomogeneous (orientedSWWeight k) r :=
  killW1_def k ▸ hp.aeval fun j ↦ Fin.cases
    (isWeightedHomogeneous_zero (ZMod 2) (orientedSWWeight k) _)
    (fun i ↦ isWeightedHomogeneous_X (ZMod 2) (orientedSWWeight k) i) j

/-- The `ZMod 2`-algebra homomorphism killing the last variable (`X (Fin.last k) ↦ 0`). -/
noncomputable def killLast (k : ℕ) :
    MvPolynomial (Fin (k + 1)) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin k) (ZMod 2) :=
  aeval (Fin.lastCases 0 X)

theorem killLast_def (k : ℕ) :
    killLast k = aeval (Fin.lastCases (0 : MvPolynomial (Fin k) (ZMod 2)) X) := rfl

@[simp, grind =] theorem killLast_X_last (k : ℕ) : killLast k (X (Fin.last k)) = 0 := by
  simp [killLast_def]

@[simp, grind =] theorem killLast_X_castSucc (k : ℕ) (i : Fin k) :
    killLast k (X i.castSucc) = X i := by simp [killLast_def]

@[simp, grind =] theorem killLast_rename_castSucc (k : ℕ) (p : MvPolynomial (Fin k) (ZMod 2)) :
    killLast k (rename Fin.castSucc p) = p :=
  AlgHom.congr_fun ((algHom_ext fun i ↦ by simp) :
    (killLast k).comp (rename Fin.castSucc) = AlgHom.id _ _) p

/-- `killLast k` commutes with `killW1`. -/
theorem killLast_comp_killW1 (k : ℕ) :
    (killLast k).comp (killW1 (k + 1)) = (killW1 k).comp (killLast (k + 1)) := by
  apply algHom_ext; intro j; simp only [AlgHom.comp_apply]
  refine Fin.cases ?_ (fun i ↦ Fin.lastCases ?_ (fun m ↦ ?_) i) j
  · rw [killW1_X_zero, map_zero, show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from
      Fin.ext rfl, killLast_X_castSucc, killW1_X_zero]
  · rw [killW1_X_succ, killLast_X_last, show (Fin.last k).succ = Fin.last (k + 1) from
      Fin.ext rfl, killLast_X_last, map_zero]
  · rw [killW1_X_succ, killLast_X_castSucc, show m.castSucc.succ = m.succ.castSucc from
      Fin.ext rfl, killLast_X_castSucc, killW1_X_succ]

/-- `killLast k` maps `dualSWPoly (k + 1) r` to `dualSWPoly k r`. -/
theorem killLast_dualSWPoly (k r : ℕ) : killLast k (dualSWPoly (k + 1) r) = dualSWPoly k r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ m =>
      rw [dualSWPoly_succ, dualSWPoly_succ, map_sum, Fin.sum_univ_castSucc,
        show killLast k (if (Fin.last k).1 ≤ m then
          X (Fin.last k) * dualSWPoly (k + 1) (m - (Fin.last k).1) else 0) = 0 by
          split_ifs <;> simp, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc]; split_ifs with hj
      · rw [map_mul, killLast_X_castSucc, ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1))]
      · exact map_zero (killLast k)

/-- Mod-`w₁` oriented dual Stiefel–Whitney polynomials `gᵣ ∈ (ZMod 2)[w₂, …, wₖ₊₁]`. -/
noncomputable def orientedDualSWPoly (k r : ℕ) : MvPolynomial (Fin k) (ZMod 2) :=
  killW1 k (dualSWPoly (k + 1) r)

theorem orientedDualSWPoly_def (k r : ℕ) :
    orientedDualSWPoly k r = killW1 k (dualSWPoly (k + 1) r) := rfl

@[simp, grind =] theorem orientedDualSWPoly_zero (k : ℕ) : orientedDualSWPoly k 0 = 1 := by
  simp [orientedDualSWPoly_def]

@[simp, grind =] theorem orientedDualSWPoly_one (k : ℕ) : orientedDualSWPoly k 1 = 0 := by
  rw [orientedDualSWPoly_def, dualSWPoly_succ, map_sum, Fin.sum_univ_succ]; simp

/-- Mod-`wₖ₊₁` compatibility: `killLast k` maps `orientedDualSWPoly (k + 1) r` to
`orientedDualSWPoly k r`. -/
theorem killLast_orientedDualSWPoly (k r : ℕ) :
    killLast k (orientedDualSWPoly (k + 1) r) = orientedDualSWPoly k r := by
  rw [orientedDualSWPoly_def, orientedDualSWPoly_def]
  simpa [AlgHom.comp_apply, killLast_dualSWPoly] using
    AlgHom.congr_fun (killLast_comp_killW1 k) (dualSWPoly (k + 2) r)

/-- Positive-degree recurrence for `orientedDualSWPoly`:
`gᵣ = ∑_{j < k, j + 2 ≤ r} w_{j+2} * g_{r - (j + 2)}` for `r ≥ 1`. -/
theorem orientedDualSWPoly_recurrence (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    orientedDualSWPoly k r =
      ∑ j : Fin k, if j.1 + 2 ≤ r then X j * orientedDualSWPoly k (r - (j.1 + 2)) else 0 := by
  rw [orientedDualSWPoly_def, dualSWPoly_recurrence (k + 1) hr, map_sum, Fin.sum_univ_succ,
    show killW1 k (if (0 : Fin (k + 1)).1 + 1 ≤ r then
      X 0 * dualSWPoly (k + 1) (r - ((0 : Fin (k + 1)).1 + 1)) else 0) = 0 by
      split_ifs <;> simp, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_succ]; split_ifs with hj
  · rw [map_mul, killW1_X_succ, orientedDualSWPoly_def]
  · exact map_zero (killW1 k)

/-- Each `orientedDualSWPoly k r` is weighted homogeneous of degree `r` for `orientedSWWeight k`. -/
theorem isWeightedHomogeneous_orientedDualSWPoly (k r : ℕ) :
    (orientedDualSWPoly k r).IsWeightedHomogeneous (orientedSWWeight k) r :=
  killW1_isWeightedHomogeneous (isWeightedHomogeneous_dualSWPoly (k + 1) r)

/-- Explicit multinomial closed form for `orientedDualSWPoly k r`. -/
theorem coeff_orientedDualSWPoly (k r : ℕ) (d : Fin k →₀ ℕ) :
    (orientedDualSWPoly k r).coeff d =
      if Finsupp.weight (orientedSWWeight k) d = r then
        (Nat.multinomial d.support d : ZMod 2)
      else 0 := by
  rw [orientedDualSWPoly_def, coeff_killW1, coeff_dualSWPoly]
  have hw : Finsupp.weight (swWeight (k + 1)) (d.embDomain (Fin.succEmb k)) =
      Finsupp.weight (orientedSWWeight k) d := by
    simp only [Finsupp.weight_apply, Finsupp.sum_embDomain, swWeight_apply, orientedSWWeight_apply]
    rfl
  rw [hw, ← Finsupp.multinomial_eq, finsupp_multinomial_embDomain, Finsupp.multinomial_eq]

/-! ### Integer-indexed oriented dual Stiefel–Whitney polynomials and Frobenius recurrences -/

/-- Integer-indexed extension of `orientedDualSWPoly`, returning `0` on negative indices. -/
noncomputable def orientedDualSWPolyInt (k : ℕ) (r : ℤ) : MvPolynomial (Fin k) (ZMod 2) :=
  if 0 ≤ r then orientedDualSWPoly k r.toNat else 0

theorem orientedDualSWPolyInt_def (k : ℕ) (r : ℤ) :
    orientedDualSWPolyInt k r = if 0 ≤ r then orientedDualSWPoly k r.toNat else 0 := rfl

@[simp, grind =] theorem orientedDualSWPolyInt_ofNat (k r : ℕ) :
    orientedDualSWPolyInt k (r : ℤ) = orientedDualSWPoly k r := by simp [orientedDualSWPolyInt_def]

@[simp, grind =] theorem orientedDualSWPolyInt_zero (k : ℕ) : orientedDualSWPolyInt k 0 = 1 := by
  simpa using orientedDualSWPolyInt_ofNat k 0

@[simp, grind =] theorem orientedDualSWPolyInt_one (k : ℕ) : orientedDualSWPolyInt k 1 = 0 := by
  simpa using orientedDualSWPolyInt_ofNat k 1

/-- `orientedDualSWPolyInt k r` vanishes for every negative integer `r`. -/
theorem orientedDualSWPolyInt_of_neg (k : ℕ) {r : ℤ} (hr : r < 0) :
    orientedDualSWPolyInt k r = 0 := by
  rw [orientedDualSWPolyInt_def, ite_eq_right (not_le.mpr hr)]

/-- `killLast k` commutes with `orientedDualSWPolyInt`. -/
theorem killLast_orientedDualSWPolyInt (k : ℕ) (r : ℤ) :
    killLast k (orientedDualSWPolyInt (k + 1) r) = orientedDualSWPolyInt k r := by
  rw [orientedDualSWPolyInt_def, orientedDualSWPolyInt_def]
  split_ifs
  · exact killLast_orientedDualSWPoly k r.toNat
  · exact map_zero (killLast k)

/-- Unconditional positive-degree recurrence for `orientedDualSWPolyInt`:
`gᵣ = ∑_{j : Fin k} w_{j+2} * g_{r - (j + 2)}` for all integers `r ≥ 1`. -/
theorem orientedDualSWPolyInt_recurrence (k : ℕ) {r : ℤ} (hr : 1 ≤ r) :
    orientedDualSWPolyInt k r =
      ∑ j : Fin k, X j * orientedDualSWPolyInt k (r - (j.1 + 2 : ℕ)) := by
  lift r to ℕ using (by omega)
  rw [orientedDualSWPolyInt_ofNat, orientedDualSWPoly_recurrence k (Int.ofNat_le.mp hr)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [show ((r : ℤ) - ((j.1 + 2 : ℕ) : ℤ)) = ((r - (j.1 + 2) : ℕ) : ℤ) by omega,
      orientedDualSWPolyInt_ofNat]
  · rw [orientedDualSWPolyInt_of_neg k (by omega), mul_zero]

/-- Generalized `2ⁱ`-step Frobenius recurrence for `orientedDualSWPolyInt`:
for all `i : ℕ` and integers `r ≥ 1 + (k + 1) * (2ⁱ - 1)`,
`gᵣ = ∑_{j : Fin k} w_{j+2}^(2ⁱ) * g_{r - (j + 2) * 2ⁱ}`. -/
theorem orientedDualSWPolyInt_recurrence_pow_two (k i : ℕ) {r : ℤ}
    (hr : 1 + ((k + 1 : ℕ) : ℤ) * ((2 ^ i : ℕ) - 1) ≤ r) :
    orientedDualSWPolyInt k r =
      ∑ j : Fin k,
        X j ^ (2 ^ i) * orientedDualSWPolyInt k (r - ((j.1 + 2 : ℕ) : ℤ) * (2 ^ i : ℕ)) := by
  induction i generalizing r with
  | zero => simpa using orientedDualSWPolyInt_recurrence k (by simpa using hr)
  | succ i ih =>
    have hpow2 : ((2 ^ (i + 1) : ℕ) : ℤ) = 2 * ((2 ^ i : ℕ) : ℤ) := by push_cast [pow_succ]; ring
    have hpos : (0 : ℤ) ≤ ((2 ^ i : ℕ) : ℤ) := Nat.cast_nonneg _
    have hk_pos : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [ih (by nlinarith)]
    have hstep : ∀ j : Fin k,
        X j ^ (2 ^ i) * orientedDualSWPolyInt k (r - ((j.1 + 2 : ℕ) : ℤ) * (2 ^ i : ℕ)) =
          ∑ l : Fin k, X j ^ (2 ^ i) * X l ^ (2 ^ i) * orientedDualSWPolyInt k
            (r - ((j.1 + 2 : ℕ) : ℤ) * (2 ^ i : ℕ) - ((l.1 + 2 : ℕ) : ℤ) * (2 ^ i : ℕ)) := by
      intro j
      have hj_le : ((j.1 + 2 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt j.2) 1
      rw [ih (by nlinarith), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hstep]
    rw [sum_sum_eq_sum_diag_of_symm CharTwo.add_self_eq_zero]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_add, ← mul_two, ← pow_succ]; congr 2; push_cast [pow_succ]; ring
    · intro j l; rw [mul_comm (X j ^ (2 ^ i))]; congr 2; ring

/-- Rank-4 (`k = 3`) recurrence: `gᵣ = w₂ g_{r-2} + w₃ g_{r-3} + w₄ g_{r-4}` for `r ≥ 1`. -/
theorem orientedDualSWPolyInt_three_recurrence {r : ℤ} (hr : 1 ≤ r) :
    orientedDualSWPolyInt 3 r =
      X 0 * orientedDualSWPolyInt 3 (r - 2) + X 1 * orientedDualSWPolyInt 3 (r - 3) +
        X 2 * orientedDualSWPolyInt 3 (r - 4) := by
  rw [orientedDualSWPolyInt_recurrence 3 hr, Fin.sum_univ_three]; norm_num

/-- Rank-4 (`k = 3`) generalized `2ⁱ`-step recurrence for `r ≥ 2^(i+2) - 3`. -/
theorem orientedDualSWPolyInt_three_recurrence_pow_two (i : ℕ) {r : ℤ}
    (hr : ((2 ^ (i + 2) : ℕ) : ℤ) - 3 ≤ r) :
    orientedDualSWPolyInt 3 r =
      X 0 ^ (2 ^ i) * orientedDualSWPolyInt 3 (r - 2 * (2 ^ i : ℕ)) +
        X 1 ^ (2 ^ i) * orientedDualSWPolyInt 3 (r - 3 * (2 ^ i : ℕ)) +
        X 2 ^ (2 ^ i) * orientedDualSWPolyInt 3 (r - 4 * (2 ^ i : ℕ)) := by
  have hr' : 1 + ((3 + 1 : ℕ) : ℤ) * ((2 ^ i : ℕ) - 1) ≤ r := by
    have : ((2 ^ (i + 2) : ℕ) : ℤ) = 4 * ((2 ^ i : ℕ) : ℤ) := by push_cast [pow_add]; ring
    rw [show ((3 + 1 : ℕ) : ℤ) = 4 by norm_num]; linarith
  rw [orientedDualSWPolyInt_recurrence_pow_two 3 i hr', Fin.sum_univ_three]; norm_num

/-- Rank-3 (`k = 2`) recurrence: `gᵣ = w₂ g_{r-2} + w₃ g_{r-3}` for `r ≥ 1`. -/
theorem orientedDualSWPolyInt_two_recurrence {r : ℤ} (hr : 1 ≤ r) :
    orientedDualSWPolyInt 2 r =
      X 0 * orientedDualSWPolyInt 2 (r - 2) + X 1 * orientedDualSWPolyInt 2 (r - 3) := by
  rw [orientedDualSWPolyInt_recurrence 2 hr, Fin.sum_univ_two]; norm_num

/-- Rank-3 (`k = 2`) generalized `2ⁱ`-step recurrence for `r ≥ 3 * 2ⁱ - 2`. -/
theorem orientedDualSWPolyInt_two_recurrence_pow_two (i : ℕ) {r : ℤ}
    (hr : 3 * ((2 ^ i : ℕ) : ℤ) - 2 ≤ r) :
    orientedDualSWPolyInt 2 r =
      X 0 ^ (2 ^ i) * orientedDualSWPolyInt 2 (r - 2 * (2 ^ i : ℕ)) +
        X 1 ^ (2 ^ i) * orientedDualSWPolyInt 2 (r - 3 * (2 ^ i : ℕ)) := by
  have hr' : 1 + ((2 + 1 : ℕ) : ℤ) * ((2 ^ i : ℕ) - 1) ≤ r := by
    rw [show ((2 + 1 : ℕ) : ℤ) = 3 by norm_num]; linarith
  rw [orientedDualSWPolyInt_recurrence_pow_two 2 i hr', Fin.sum_univ_two]; norm_num

/-! ### Frobenius shift identity, Korbaš vanishing, and `w₄`-free identities -/

private lemma orientedDualSWPolyInt_three_mul_sq {r : ℤ} (hr : -3 ≤ r) :
    X (1 : Fin 3) * (orientedDualSWPolyInt 3 r) ^ 2 = orientedDualSWPolyInt 3 (2 * r + 3) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = (n : ℤ) - 3 := ⟨(r + 3).toNat, by omega⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 =>
      rw [orientedDualSWPolyInt_of_neg 3 (by omega), orientedDualSWPolyInt_of_neg 3 (by omega)]
      simp
    | 2 =>
      rw [orientedDualSWPolyInt_of_neg 3 (by omega),
        show 2 * ((2 : ℕ) - 3 : ℤ) + 3 = 1 by norm_num, orientedDualSWPolyInt_one]; simp
    | 3 =>
      rw [show 2 * (((3 : ℕ) : ℤ) - 3) + 3 = 3 by norm_num,
        show ((3 : ℕ) : ℤ) - 3 = 0 by norm_num, orientedDualSWPolyInt_zero, one_pow, mul_one,
        orientedDualSWPolyInt_three_recurrence (by norm_num)]
      norm_num [orientedDualSWPolyInt_of_neg 3 (r := -1) (by norm_num)]
    | m + 4 =>
      rw [orientedDualSWPolyInt_three_recurrence (by omega),
        CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow, mul_pow, mul_add, mul_add,
        show ((m + 4 : ℕ) : ℤ) - 3 - 2 = ((m + 2 : ℕ) : ℤ) - 3 by omega,
        show ((m + 4 : ℕ) : ℤ) - 3 - 3 = ((m + 1 : ℕ) : ℤ) - 3 by omega,
        show ((m + 4 : ℕ) : ℤ) - 3 - 4 = ((m : ℕ) : ℤ) - 3 by omega]
      have hre : ∀ a b : MvPolynomial (Fin 3) (ZMod 2),
          X 1 * (a ^ 2 * b ^ 2) = a ^ 2 * (X 1 * b ^ 2) := fun _ _ ↦ by ring
      rw [hre, hre, hre, ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega),
        ih m (by omega) (by omega)]
      conv_rhs => rw [orientedDualSWPolyInt_three_recurrence_pow_two 1 (by norm_num; omega)]
      have h1 : 2 * (((m + 2 : ℕ) : ℤ) - 3) + 3 =
          2 * (((m + 4 : ℕ) : ℤ) - 3) + 3 - 2 * (2 ^ 1 : ℕ) := by push_cast; ring
      have h2 : 2 * (((m + 1 : ℕ) : ℤ) - 3) + 3 =
          2 * (((m + 4 : ℕ) : ℤ) - 3) + 3 - 3 * (2 ^ 1 : ℕ) := by push_cast; ring
      have h3 : 2 * (((m : ℕ) : ℤ) - 3) + 3 =
          2 * (((m + 4 : ℕ) : ℤ) - 3) + 3 - 4 * (2 ^ 1 : ℕ) := by push_cast; ring
      rw [h1, h2, h3]; norm_num

/-- Rank-4 Frobenius shift identity: for all `i : ℕ` and integers `r ≥ -3`,
`w₃^(2ⁱ - 1) * gᵣ^(2ⁱ) = g_{2ⁱ (r + 3) - 3}` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPolyInt_three_frobenius_shift (i : ℕ) {r : ℤ} (hr : -3 ≤ r) :
    X (1 : Fin 3) ^ (2 ^ i - 1) * (orientedDualSWPolyInt 3 r) ^ (2 ^ i) =
      orientedDualSWPolyInt 3 ((2 ^ i : ℕ) * (r + 3) - 3) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpow_ge : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hexp : 2 ^ (i + 1) - 1 = 1 + (2 ^ i - 1) * 2 := by rw [pow_succ]; omega
    have hge : -3 ≤ ((2 ^ i : ℕ) : ℤ) * (r + 3) - 3 := by
      have : (0 : ℤ) ≤ ((2 ^ i : ℕ) : ℤ) := Nat.cast_nonneg _; nlinarith
    rw [show X (1 : Fin 3) ^ (2 ^ (i + 1) - 1) * (orientedDualSWPolyInt 3 r) ^ (2 ^ (i + 1)) =
        X 1 * (X 1 ^ (2 ^ i - 1) * (orientedDualSWPolyInt 3 r) ^ (2 ^ i)) ^ 2 by
          rw [hexp, pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ]; ring,
      ih, orientedDualSWPolyInt_three_mul_sq hge]
    congr 1; push_cast [pow_succ]; ring

/-- Rank-3 Frobenius shift identity: for all `i : ℕ` and integers `r ≥ -3`,
`w₃^(2ⁱ - 1) * gᵣ^(2ⁱ) = g_{2ⁱ (r + 3) - 3}` in `(ZMod 2)[w₂, w₃]`. -/
theorem orientedDualSWPolyInt_two_frobenius_shift (i : ℕ) {r : ℤ} (hr : -3 ≤ r) :
    X (1 : Fin 2) ^ (2 ^ i - 1) * (orientedDualSWPolyInt 2 r) ^ (2 ^ i) =
      orientedDualSWPolyInt 2 ((2 ^ i : ℕ) * (r + 3) - 3) := by
  have h := congrArg (killLast 2) (orientedDualSWPolyInt_three_frobenius_shift i hr)
  have hX1 : killLast 2 (X (1 : Fin 3)) = X (1 : Fin 2) := killLast_X_castSucc 2 (1 : Fin 2)
  simpa [map_mul, map_pow, hX1, killLast_orientedDualSWPolyInt] using h

/-- Korbaš vanishing for rank `4`: `orientedDualSWPoly 3 (2ᵗ - 3) = 0` for all `t ≥ 2`. -/
theorem orientedDualSWPoly_three_pow_two_sub_three {t : ℕ} (ht : 2 ≤ t) :
    orientedDualSWPoly 3 (2 ^ t - 3) = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h := orientedDualSWPolyInt_three_frobenius_shift (s + 1) (r := -1) (by norm_num)
  have h3 : 3 ≤ 2 ^ (s + 2) :=
    Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 2 s))
  rw [show ((2 ^ (s + 1) : ℕ) : ℤ) * ((-1 : ℤ) + 3) - 3 = ((2 ^ (s + 2) - 3 : ℕ) : ℤ) by
        rw [Int.ofNat_sub h3]; push_cast [pow_succ]; ring,
    orientedDualSWPolyInt_ofNat, orientedDualSWPolyInt_of_neg 3 (r := -1) (by norm_num),
    zero_pow (by positivity), mul_zero] at h
  exact h.symm

/-- Korbaš vanishing for rank `3`: `orientedDualSWPoly 2 (2ᵗ - 3) = 0` for all `t ≥ 2`. -/
theorem orientedDualSWPoly_two_pow_two_sub_three {t : ℕ} (ht : 2 ≤ t) :
    orientedDualSWPoly 2 (2 ^ t - 3) = 0 := by
  rw [← killLast_orientedDualSWPoly 2, orientedDualSWPoly_three_pow_two_sub_three ht, map_zero]

private lemma orientedDualSWPolyInt_three_pow_two_sub_two_eq_rename (m : ℕ) :
    orientedDualSWPolyInt 3 ((2 ^ m : ℕ) - 2) =
      rename Fin.castSucc (orientedDualSWPolyInt 2 ((2 ^ m : ℕ) - 2)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      rw [orientedDualSWPolyInt_of_neg 3 (by norm_num),
        orientedDualSWPolyInt_of_neg 2 (by norm_num), map_zero]
    | 1 =>
      rw [show ((2 ^ 1 : ℕ) : ℤ) - 2 = 0 by norm_num, orientedDualSWPolyInt_zero,
        orientedDualSWPolyInt_zero, map_one]
    | k + 2 =>
      have h4 : ((2 ^ (k + 2) : ℕ) : ℤ) = 4 * ((2 ^ k : ℕ) : ℤ) := by push_cast [pow_add]; ring
      have hpos : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := Nat.cast_nonneg _
      rw [orientedDualSWPolyInt_three_recurrence_pow_two k (by omega),
        orientedDualSWPolyInt_two_recurrence_pow_two k (by linarith),
        show ((2 ^ (k + 2) : ℕ) : ℤ) - 2 - 2 * ((2 ^ k : ℕ) : ℤ) =
          ((2 ^ (k + 1) : ℕ) : ℤ) - 2 by push_cast [pow_add]; ring,
        show ((2 ^ (k + 2) : ℕ) : ℤ) - 2 - 3 * ((2 ^ k : ℕ) : ℤ) =
          ((2 ^ k : ℕ) : ℤ) - 2 by push_cast [pow_add]; ring,
        show ((2 ^ (k + 2) : ℕ) : ℤ) - 2 - 4 * ((2 ^ k : ℕ) : ℤ) = -2 by push_cast [pow_add]; ring,
        orientedDualSWPolyInt_of_neg 3 (r := -2) (by norm_num), mul_zero, add_zero,
        ih (k + 1) (by omega), ih k (by omega)]
      simp only [map_add, map_mul, map_pow, rename_X]; rfl

/-- For `t ≥ 1` and `0 ≤ i < t`, `g_{2ᵗ + 2ⁱ - 3}` equals the embedded rank-3 polynomial
`rename Fin.castSucc (g^{(3)}_{2ᵗ + 2ⁱ - 3})`. -/
theorem orientedDualSWPoly_three_eq_rename_two {t i : ℕ} (hi : i < t) :
    orientedDualSWPoly 3 (2 ^ t + 2 ^ i - 3) =
      rename Fin.castSucc (orientedDualSWPoly 2 (2 ^ t + 2 ^ i - 3)) := by
  have hge3 : 3 ≤ 2 ^ t + 2 ^ i := by
    have : 2 ≤ 2 ^ t :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (Nat.one_le_of_lt hi))
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega
  have hidx : ((2 ^ t + 2 ^ i - 3 : ℕ) : ℤ) =
      ((2 ^ i : ℕ) : ℤ) * ((((2 ^ (t - i) : ℕ) : ℤ) - 2) + 3) - 3 := by
    rw [Int.ofNat_sub hge3, Nat.cast_add, Nat.cast_ofNat]
    have hmul : ((2 ^ i : ℕ) : ℤ) * ((2 ^ (t - i) : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)] :
        2 ^ i * 2 ^ (t - i) = 2 ^ t)
    rw [← hmul]; ring
  have hge : (-3 : ℤ) ≤ ((2 ^ (t - i) : ℕ) : ℤ) - 2 := by
    have : (1 : ℤ) ≤ ((2 ^ (t - i) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  rw [← orientedDualSWPolyInt_ofNat 3, ← orientedDualSWPolyInt_ofNat 2, hidx,
    ← orientedDualSWPolyInt_three_frobenius_shift i hge,
    ← orientedDualSWPolyInt_two_frobenius_shift i hge,
    orientedDualSWPolyInt_three_pow_two_sub_two_eq_rename (t - i)]
  simp only [map_mul, map_pow, rename_X]; rfl

/-- For `t ≥ 2` and `0 ≤ i < t`, `orientedDualSWPoly 3 (2ᵗ - 3 + 2ⁱ)` equals the embedded
rank-3 polynomial `rename Fin.castSucc (orientedDualSWPoly 2 (2ᵗ - 3 + 2ⁱ))`. -/
theorem orientedDualSWPoly_three_sub_three_add_eq_rename_two {t i : ℕ} (ht : 2 ≤ t) (hi : i < t) :
    orientedDualSWPoly 3 (2 ^ t - 3 + 2 ^ i) =
      rename Fin.castSucc (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i)) := by
  rw [← Nat.sub_add_comm (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht))]
  exact orientedDualSWPoly_three_eq_rename_two hi

/-- For `t ≥ 1` and `0 ≤ i < t`, `w₄` (`2 : Fin 3`) does not appear in
`orientedDualSWPoly 3 (2ᵗ + 2ⁱ - 3)`. -/
theorem last_notMem_vars_orientedDualSWPoly_three {t i : ℕ} (hi : i < t) :
    (2 : Fin 3) ∉ vars (orientedDualSWPoly 3 (2 ^ t + 2 ^ i - 3)) := fun hmem ↦ by
  rw [orientedDualSWPoly_three_eq_rename_two hi] at hmem
  obtain ⟨j, _, hj⟩ := mem_vars_rename Fin.castSucc _ hmem; exact Fin.castSucc_ne_last j hj

/-- For `t ≥ 2` and `0 ≤ i < t`, `w₄` (`2 : Fin 3`) does not appear in
`orientedDualSWPoly 3 (2ᵗ - 3 + 2ⁱ)`. -/
theorem last_notMem_vars_orientedDualSWPoly_three_sub_three_add {t i : ℕ} (ht : 2 ≤ t)
    (hi : i < t) : (2 : Fin 3) ∉ vars (orientedDualSWPoly 3 (2 ^ t - 3 + 2 ^ i)) := by
  rw [← Nat.sub_add_comm (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht))]
  exact last_notMem_vars_orientedDualSWPoly_three hi

/-! ### Oriented Borel ideals -/

/-- The oriented Borel ideal `(g_{m+1}, …, g_{m+k+1})` in `(ZMod 2)[w₂, …, wₖ₊₁]`. -/
noncomputable def orientedBorelIdealOfCodim (m k : ℕ) : Ideal (MvPolynomial (Fin k) (ZMod 2)) :=
  Ideal.span (Set.range fun j : Fin (k + 1) ↦ orientedDualSWPoly k (m + 1 + j.1))

theorem orientedBorelIdealOfCodim_def (m k : ℕ) :
    orientedBorelIdealOfCodim m k =
      Ideal.span (Set.range fun j : Fin (k + 1) ↦ orientedDualSWPoly k (m + 1 + j.1)) := rfl

/-- The oriented Grassmannian Borel ideal `(g_{n-k}, …, gₙ)` for rank `k + 1`. -/
noncomputable def orientedBorelIdeal (n k : ℕ) : Ideal (MvPolynomial (Fin k) (ZMod 2)) :=
  orientedBorelIdealOfCodim (n - (k + 1)) k

theorem orientedBorelIdeal_def (n k : ℕ) :
    orientedBorelIdeal n k = orientedBorelIdealOfCodim (n - (k + 1)) k := rfl

/-- `orientedBorelIdealOfCodim m k` is `Ideal.map (killW1 k) (borelIdealOfCodim m (k + 1))`. -/
theorem orientedBorelIdealOfCodim_eq_map (m k : ℕ) :
    orientedBorelIdealOfCodim m k = Ideal.map (killW1 k) (borelIdealOfCodim m (k + 1)) := by
  rw [orientedBorelIdealOfCodim_def, borelIdealOfCodim_def, Ideal.map_span, ← Set.range_comp]; rfl

/-- Every `orientedDualSWPoly k r` with `r > m` belongs to `orientedBorelIdealOfCodim m k`. -/
theorem orientedDualSWPoly_mem_orientedBorelIdealOfCodim (m k : ℕ) {r : ℕ} (hr : m < r) :
    orientedDualSWPoly k r ∈ orientedBorelIdealOfCodim m k := by
  rw [orientedBorelIdealOfCodim_eq_map, orientedDualSWPoly_def]
  exact Ideal.mem_map_of_mem _ (dualSWPoly_mem_borelIdealOfCodim m (k + 1) hr)

/-- `orientedBorelIdealOfCodim m k` is a weighted-homogeneous ideal for `orientedSWWeight k`. -/
theorem orientedBorelIdealOfCodim_isHomogeneous (m k : ℕ) :
    (orientedBorelIdealOfCodim m k).IsHomogeneous
      (weightedHomogeneousSubmodule (ZMod 2) (orientedSWWeight k)) := by
  rw [orientedBorelIdealOfCodim_def]; refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨j, rfl⟩; exact ⟨m + 1 + j.1, isWeightedHomogeneous_orientedDualSWPoly k (m + 1 + j.1)⟩

/-- Membership in `orientedBorelIdealOfCodim m k` is equivalent to membership of every
`orientedSWWeight k`-weighted homogeneous component. -/
theorem mem_orientedBorelIdealOfCodim_iff_weightedHomogeneousComponent (m k : ℕ)
    (p : MvPolynomial (Fin k) (ZMod 2)) :
    p ∈ orientedBorelIdealOfCodim m k ↔
      ∀ d : ℕ, weightedHomogeneousComponent (orientedSWWeight k) d p ∈
        orientedBorelIdealOfCodim m k :=
  mem_iff_weightedHomogeneousComponent_mem (ZMod 2) (orientedSWWeight k)
    (orientedBorelIdealOfCodim_isHomogeneous m k) p

/-- For rank `4` (`k = 3`) and `n = 2ᵗ` (`t ≥ 2`), the oriented Borel ideal simplifies via Korbaš
vanishing `g_{2ᵗ - 3} = 0` to `(g_{2ᵗ - 2}, g_{2ᵗ - 1}, g_{2ᵗ})`. -/
theorem orientedBorelIdealOfCodim_three_pow_two_sub_four {t : ℕ} (ht : 2 ≤ t) :
    orientedBorelIdealOfCodim (2 ^ t - 4) 3 =
      Ideal.span {orientedDualSWPoly 3 (2 ^ t - 2), orientedDualSWPoly 3 (2 ^ t - 1),
        orientedDualSWPoly 3 (2 ^ t)} := by
  have h4 : 4 ≤ 2 ^ t := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht)
  rw [orientedBorelIdealOfCodim_def]
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    fin_cases j <;> dsimp only
    · rw [show 2 ^ t - 4 + 1 + 0 = 2 ^ t - 3 by omega,
        orientedDualSWPoly_three_pow_two_sub_three ht]; exact Ideal.zero_mem _
    · exact Ideal.subset_span (by rw [show 2 ^ t - 4 + 1 + 1 = 2 ^ t - 2 by omega]; simp)
    · exact Ideal.subset_span (by rw [show 2 ^ t - 4 + 1 + 2 = 2 ^ t - 1 by omega]; simp)
    · exact Ideal.subset_span (by rw [show 2 ^ t - 4 + 1 + 3 = 2 ^ t by omega]; simp)
  · rw [Ideal.span_le]; rintro p (rfl | rfl | rfl)
    · exact Ideal.subset_span ⟨⟨1, by decide⟩, by dsimp only; congr 1; omega⟩
    · exact Ideal.subset_span ⟨⟨2, by decide⟩, by dsimp only; congr 1; omega⟩
    · exact Ideal.subset_span ⟨⟨3, by decide⟩, by dsimp only; congr 1; omega⟩

/-- `orientedBorelIdealOfCodim m k` is a proper ideal: `1 ∉ orientedBorelIdealOfCodim m k`. -/
theorem orientedBorelIdealOfCodim_ne_top (m k : ℕ) : orientedBorelIdealOfCodim m k ≠ ⊤ :=
  span_ne_top_of_constantCoeff_eq_zero <| by
    rintro _ ⟨j, rfl⟩; rw [constantCoeff_eq, coeff_orientedDualSWPoly]
    exact ite_eq_right (by rw [map_zero]; omega)

/-! ### Key rank-4 monomial coefficients and non-divisibility witnesses -/

private lemma coeff_orientedDualSWPoly_single {k r n : ℕ} {i : Fin k} (h : n * (i.1 + 2) = r) :
    (orientedDualSWPoly k r).coeff (Finsupp.single i n) = 1 := by
  have hw : Finsupp.weight (orientedSWWeight k) (Finsupp.single i n) = r := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]; simpa using h
  rw [coeff_orientedDualSWPoly, ite_eq_left hw, ← Finsupp.multinomial_eq,
    Finsupp.multinomial_eq_of_support_subset Finsupp.support_single_subset,
    Nat.multinomial_singleton, Nat.cast_one]

/-- For `t ≥ 1`, `w₂^(2^(t-1) - 1)` appears in `orientedDualSWPoly 3 (2ᵗ - 2)` with coeff `1`. -/
theorem coeff_orientedDualSWPoly_three_pow_two_sub_two {t : ℕ} (ht : 1 ≤ t) :
    (orientedDualSWPoly 3 (2 ^ t - 2)).coeff
      (Finsupp.single (0 : Fin 3) (2 ^ (t - 1) - 1)) = 1 := by
  have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
  exact coeff_orientedDualSWPoly_single (by simp only [Fin.val_zero]; omega)

/-- For `t ≥ 1`, `w₄` (`X 2`) does not divide `orientedDualSWPoly 3 (2ᵗ - 2)`. -/
theorem not_X_last_dvd_orientedDualSWPoly_three_pow_two_sub_two {t : ℕ} (ht : 1 ≤ t) :
    ¬ X (2 : Fin 3) ∣ orientedDualSWPoly 3 (2 ^ t - 2) :=
  not_X_dvd_of_coeff_ne_zero (d := Finsupp.single (0 : Fin 3) (2 ^ (t - 1) - 1))
    (Finsupp.single_eq_of_ne (by decide))
    (by rw [coeff_orientedDualSWPoly_three_pow_two_sub_two ht]; exact one_ne_zero)

/-- For `t ≥ 2`, `w₂^(2^(t-1) - 2) * w₃` appears in `orientedDualSWPoly 3 (2ᵗ - 1)` with
coefficient `1`. -/
theorem coeff_orientedDualSWPoly_three_pow_two_sub_one {t : ℕ} (ht : 2 ≤ t) :
    (orientedDualSWPoly 3 (2 ^ t - 1)).coeff
      (Finsupp.single (0 : Fin 3) (2 ^ (t - 1) - 2) + Finsupp.single (1 : Fin 3) 1) = 1 := by
  rw [coeff_orientedDualSWPoly]
  have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) ht), pow_succ']
  have hge2 : 2 ≤ 2 ^ (t - 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  set d : Fin 3 →₀ ℕ :=
    Finsupp.single (0 : Fin 3) (2 ^ (t - 1) - 2) + Finsupp.single (1 : Fin 3) 1
  have hw : Finsupp.weight (orientedSWWeight 3) d = 2 ^ t - 1 := by
    rw [show d = _ from rfl, map_add, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [orientedSWWeight_apply, smul_eq_mul, Fin.val_zero, Fin.val_one]; omega
  have hsub : d.support ⊆ ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) := fun i hi ↦ by
    rw [Finsupp.mem_support_iff] at hi; fin_cases i <;> simp [d] at hi ⊢
  rw [ite_eq_left hw, ← Finsupp.multinomial_eq, Finsupp.multinomial_eq_of_support_subset hsub,
    Nat.binomial_eq_choose (by decide), show d 0 = 2 ^ (t - 1) - 2 by simp [d],
    show d 1 = 1 by simp [d], Nat.choose_succ_self_right]
  obtain ⟨m, hm⟩ : Even (2 ^ (t - 1)) :=
    ⟨2 ^ (t - 2), by rw [show t - 1 = (t - 2) + 1 by omega, pow_succ, mul_two]⟩
  rw [show 2 ^ (t - 1) - 2 + 1 = 2 * (m - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]; simp [CharTwo.two_eq_zero]

/-- For `t ≥ 2`, `w₄` (`X 2`) does not divide `orientedDualSWPoly 3 (2ᵗ - 1)`. -/
theorem not_X_last_dvd_orientedDualSWPoly_three_pow_two_sub_one {t : ℕ} (ht : 2 ≤ t) :
    ¬ X (2 : Fin 3) ∣ orientedDualSWPoly 3 (2 ^ t - 1) :=
  not_X_dvd_of_coeff_ne_zero
    (d := Finsupp.single (0 : Fin 3) (2 ^ (t - 1) - 2) + Finsupp.single (1 : Fin 3) 1)
    (by simp [Finsupp.single_eq_of_ne])
    (by rw [coeff_orientedDualSWPoly_three_pow_two_sub_one ht]; exact one_ne_zero)

private lemma pow_two_eq_four_mul {t : ℕ} (ht : 2 ≤ t) : 2 ^ t = 4 * 2 ^ (t - 2) := by
  conv_lhs => rw [← Nat.sub_add_cancel ht, pow_add]
  ring

private lemma orientedDualSWPoly_three_pow_two_weight_eq {t : ℕ} (ht : 2 ≤ t) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (orientedDualSWPoly 3 (2 ^ t)).support) :
    2 * d 0 + 3 * d 1 + 4 * d 2 = 4 * 2 ^ (t - 2) := by
  have hw := isWeightedHomogeneous_orientedDualSWPoly 3 (2 ^ t) (mem_support_iff.mp hd)
  rw [pow_two_eq_four_mul ht] at hw
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, orientedSWWeight_apply,
    mul_comm] using hw

/-- For `t ≥ 2`, `w₄^(2^(t-2))` appears in `orientedDualSWPoly 3 (2ᵗ)` with coefficient `1`. -/
theorem coeff_orientedDualSWPoly_three_pow_two {t : ℕ} (ht : 2 ≤ t) :
    (orientedDualSWPoly 3 (2 ^ t)).coeff (Finsupp.single (2 : Fin 3) (2 ^ (t - 2))) = 1 :=
  have := pow_two_eq_four_mul ht
  coeff_orientedDualSWPoly_single (by simp only [Fin.val_two]; omega)

/-- Every `d ∈ (orientedDualSWPoly 3 (2ᵗ)).support` (`t ≥ 2`) has `d 2 ≤ 2^(t-2)`. -/
theorem orientedDualSWPoly_three_pow_two_support_le {t : ℕ} (ht : 2 ≤ t) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (orientedDualSWPoly 3 (2 ^ t)).support) : d 2 ≤ 2 ^ (t - 2) := by
  have := orientedDualSWPoly_three_pow_two_weight_eq ht hd; omega

/-- For `d ∈ (orientedDualSWPoly 3 (2ᵗ)).support` (`t ≥ 2`), `d 2 = 2^(t-2)` iff
`d = Finsupp.single 2 (2^(t-2))`. -/
theorem orientedDualSWPoly_three_pow_two_support_eq_iff {t : ℕ} (ht : 2 ≤ t) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (orientedDualSWPoly 3 (2 ^ t)).support) :
    d 2 = 2 ^ (t - 2) ↔ d = Finsupp.single (2 : Fin 3) (2 ^ (t - 2)) := by
  refine ⟨fun hd2 ↦ ?_, fun h ↦ h ▸ by simp⟩
  have := orientedDualSWPoly_three_pow_two_weight_eq ht hd
  ext i; fin_cases i <;> simp <;> omega

/-! ### Concrete low-degree witnesses for rank `4` (`k = 3`) -/

private lemma orientedDualSWPoly_three_step {r : ℕ} (hr : 4 ≤ r) :
    orientedDualSWPoly 3 r = X 0 * orientedDualSWPoly 3 (r - 2) +
      X 1 * orientedDualSWPoly 3 (r - 3) + X 2 * orientedDualSWPoly 3 (r - 4) := by
  rw [← orientedDualSWPolyInt_ofNat, orientedDualSWPolyInt_three_recurrence (by omega),
    show ((r : ℤ) - 2) = ((r - 2 : ℕ) : ℤ) by omega,
    show ((r : ℤ) - 3) = ((r - 3 : ℕ) : ℤ) by omega,
    show ((r : ℤ) - 4) = ((r - 4 : ℕ) : ℤ) by omega]; simp only [orientedDualSWPolyInt_ofNat]

/-- `g₂ = w₂` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_two : orientedDualSWPoly 3 2 = X (0 : Fin 3) := by
  rw [← orientedDualSWPolyInt_ofNat, orientedDualSWPolyInt_three_recurrence (by norm_num)]
  norm_num [orientedDualSWPolyInt_of_neg 3 (r := -1) (by norm_num),
    orientedDualSWPolyInt_of_neg 3 (r := -2) (by norm_num)]

/-- `g₃ = w₃` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_three : orientedDualSWPoly 3 3 = X (1 : Fin 3) := by
  rw [← orientedDualSWPolyInt_ofNat, orientedDualSWPolyInt_three_recurrence (by norm_num)]
  norm_num [orientedDualSWPolyInt_of_neg 3 (r := -1) (by norm_num)]

/-- `g₄ = w₂² + w₄` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_four : orientedDualSWPoly 3 4 = X (0 : Fin 3) ^ 2 + X 2 := by
  rw [orientedDualSWPoly_three_step (by decide), orientedDualSWPoly_three_two,
    orientedDualSWPoly_one, orientedDualSWPoly_zero]; ring

/-- `g₅ = 0` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_five : orientedDualSWPoly 3 5 = 0 := by
  simpa using orientedDualSWPoly_three_pow_two_sub_three (t := 3) (by decide)

/-- `g₆ = w₂³ + w₃²` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_six : orientedDualSWPoly 3 6 = X (0 : Fin 3) ^ 3 + X 1 ^ 2 := by
  rw [orientedDualSWPoly_three_step (by decide), orientedDualSWPoly_three_four,
    orientedDualSWPoly_three_three, orientedDualSWPoly_three_two,
    show (X (0 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2)) * (X 0 ^ 2 + X 2) + X 1 * X 1 +
      X 2 * X 0 = X 0 ^ 3 + X 1 ^ 2 + (X 0 * X 2 + X 0 * X 2) by ring,
    CharTwo.add_self_eq_zero, add_zero]

/-- `g₇ = w₂² * w₃` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_seven : orientedDualSWPoly 3 7 = X (0 : Fin 3) ^ 2 * X 1 := by
  rw [orientedDualSWPoly_three_step (by decide), orientedDualSWPoly_three_five,
    orientedDualSWPoly_three_four, orientedDualSWPoly_three_three,
    show (X (0 : Fin 3) : MvPolynomial (Fin 3) (ZMod 2)) * 0 + X 1 * (X 0 ^ 2 + X 2) +
      X 2 * X 1 = X 0 ^ 2 * X 1 + (X 1 * X 2 + X 1 * X 2) by ring,
    CharTwo.add_self_eq_zero, add_zero]

/-- `g₈ = w₂⁴ + w₂ w₃² + w₂² w₄ + w₄²` in `(ZMod 2)[w₂, w₃, w₄]`. -/
theorem orientedDualSWPoly_three_eight :
    orientedDualSWPoly 3 8 = X (0 : Fin 3) ^ 4 + X 0 * X 1 ^ 2 + X 0 ^ 2 * X 2 + X 2 ^ 2 := by
  rw [orientedDualSWPoly_three_step (by decide), orientedDualSWPoly_three_six,
    orientedDualSWPoly_three_five, orientedDualSWPoly_three_four]; ring

end AlgebraicTopology

/-! ### Mod-2 subset-sum polynomial factors -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial (X IsHomogeneous rename_X)

/-- The subset-sum polynomial factor
$Q_{k, j} = \prod_{I \subseteq \mathrm{Fin}\,k,\, |I| = j} \sum_{i \in I} X_i$ in
`MvPolynomial (Fin k) (ZMod 2)`. -/
noncomputable def subsetSumFactor (k j : ℕ) : MvPolynomial (Fin k) (ZMod 2) :=
  ∏ I ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ i ∈ I, X i

/-- Definitional unfolding of `PaperLib.MvPolynomial.subsetSumFactor`. -/
theorem subsetSumFactor_def (k j : ℕ) :
    subsetSumFactor k j =
      ∏ I ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ i ∈ I, X i :=
  rfl

/-- For $j = 1$, `PaperLib.MvPolynomial.subsetSumFactor k 1` is the product of all $k$ variables.
-/
theorem subsetSumFactor_one (k : ℕ) :
    subsetSumFactor k 1 = ∏ i : Fin k, X i := by
  rw [subsetSumFactor_def, Finset.powersetCard_one, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Finset.sum_singleton X i

private lemma linearSum_ne_zero {k : ℕ} {I : Finset (Fin k)} (hI : I.Nonempty) :
    (∑ i ∈ I, (X i : MvPolynomial (Fin k) (ZMod 2))) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hI
  intro hzero
  have heval := congr_arg
    (_root_.MvPolynomial.eval fun i : Fin k ↦ if i = i₀ then (1 : ZMod 2) else 0) hzero
  simp only [map_sum, _root_.MvPolynomial.eval_X, Finset.sum_ite_eq', hi₀, ↓reduceIte, map_zero,
    one_ne_zero] at heval

/-- For every $j \ge 1$, the subset-sum factor `PaperLib.MvPolynomial.subsetSumFactor k j` is
nonzero in `MvPolynomial (Fin k) (ZMod 2)`. -/
theorem subsetSumFactor_ne_zero {k j : ℕ} (hj : 1 ≤ j) :
    subsetSumFactor k j ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [subsetSumFactor_def, Finset.prod_ne_zero_iff]
  intro I hI
  have hcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
  exact linearSum_ne_zero (Finset.card_pos.mp (by omega))

private lemma isHomogeneous_linearSum {k : ℕ} {I : Finset (Fin k)} (hI : I.Nonempty) :
    (∑ i ∈ I, (X i : MvPolynomial (Fin k) (ZMod 2))).IsHomogeneous 1 := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.sum_singleton]
    exact _root_.MvPolynomial.isHomogeneous_X (ZMod 2) a
  | cons a s has _ ih =>
    rw [Finset.sum_cons]
    exact (_root_.MvPolynomial.isHomogeneous_X (ZMod 2) a).add ih

/-- For every $j \ge 1$, `PaperLib.MvPolynomial.subsetSumFactor k j` is homogeneous of degree
`k.choose j`. -/
theorem isHomogeneous_subsetSumFactor {k j : ℕ} (hj : 1 ≤ j) :
    (subsetSumFactor k j).IsHomogeneous (k.choose j) := by
  rw [subsetSumFactor_def]
  have hprod := IsHomogeneous.prod ((Finset.univ : Finset (Fin k)).powersetCard j)
    (fun I ↦ ∑ i ∈ I, (X i : MvPolynomial (Fin k) (ZMod 2))) (fun _ ↦ 1) fun I hI ↦ by
      have hcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
      exact isHomogeneous_linearSum (Finset.card_pos.mp (by omega))
  simpa only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] using hprod

/-- Every subset-sum factor `PaperLib.MvPolynomial.subsetSumFactor k j` is a symmetric polynomial.
-/
theorem isSymmetric_subsetSumFactor (k j : ℕ) :
    (subsetSumFactor k j).IsSymmetric := by
  intro e
  rw [subsetSumFactor_def, map_prod]
  refine Finset.prod_nbij' (fun I ↦ I.map e.toEmbedding) (fun I ↦ I.map e.symm.toEmbedding)
    (fun I hI ↦ ?_) (fun I hI ↦ ?_) (fun I _ ↦ ?_) (fun I _ ↦ ?_) (fun I _ ↦ ?_)
  · rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hI.2⟩
  · rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hI.2⟩
  · ext x
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  · ext x
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  · rw [map_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact rename_X e i

end PaperLib.MvPolynomial
