/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.MotivicZeta.VolumePolynomial
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogMonoid.Barycentric

/-!
# Logarithmic Motivic Zeta Series, Denef–Loeser Rationality, and Star-Subdivision Invariance

This module develops the formal power-series generating formalism of logarithmic motivic
integration over any commutative ring `R` equipped with a unit Lefschetz motive `L : Rˣ` and a
finite index set `I` of simple normal crossings boundary components with divisor multiplicities
`N : I → ℕ` and logarithmic discrepancies `ν : I → ℕ`. All results are proved unconditionally
under standard Lean axioms:

- **Single-branch factors & geometric inversion**: construction of
  `PaperLib.PowerSeries.logBranchFactor` `F_i(T) = ∑_{k=1}^∞ ((L⁻¹)^{ν_i})^k T^{k N_i}` and the
  geometric inversion identity `(1 - (L⁻¹)^{ν_i} T^{N_i}) · F_i(T) = (L⁻¹)^{ν_i} T^{N_i}`.
- **Interior tropical cone expansion**: finite support `PaperLib.PowerSeries.interiorContactTuples`
  and `PaperLib.PowerSeries.interiorContactFinset` computing the `m`-th coefficient of
  `∏ i ∈ J, F_i(T)`.
- **Logarithmic motivic zeta series & Denef–Loeser rationality**: definition of
  `PaperLib.PowerSeries.logMotivicZeta` `Z_log(c, N, ν; T)`, its constant and degree-`m`
  coefficients, and the rationality identity `Δ_{N, ν}(T) · Z_log(c, N, ν; T) = P_log(c, N, ν; T)`.
- **Barycentric star-subdivision invariance**: projective and contact torus exponent recombination
  and exact invariance of `(L - 1)^{|I|} ∏ i, F_i(T)` under barycentric blowup via
  `barycentricInteriorEquiv`.

## Main definitions

- `PaperLib.PowerSeries.logBranchFactor`: single-branch logarithmic factor
  `F_i(T) = ∑_{k=1}^∞ ((L⁻¹)^{ν_i})^k T^{k N_i}` in `PowerSeries R`.
- `PaperLib.PowerSeries.interiorContactTuples`: set of interior contact tuples `k : I → ℕ`
  supported on `J : Finset I` with `∑ i ∈ J, k i * N i = m`.
- `PaperLib.PowerSeries.interiorContactFinset`: `Finset` realization of
  `PaperLib.PowerSeries.interiorContactTuples` inside `{0, ..., m}^I`.
- `PaperLib.PowerSeries.logMotivicZeta`: Denef–Loeser logarithmic motivic zeta series
  `Z_log(c, N, ν; T) = ∑_{J ⊆ I} c(J) (L - 1)^{|J|} ∏_{i ∈ J} F_i(T)`.

## Main results

- `PaperLib.PowerSeries.coeff_logBranchFactor`,
  `PaperLib.PowerSeries.constantCoeff_logBranchFactor`,
  `PaperLib.PowerSeries.coeff_logBranchFactor_mul_pos`,
  `PaperLib.PowerSeries.coeff_logBranchFactor_of_not_dvd`: coefficient API for
  `PaperLib.PowerSeries.logBranchFactor`.
- `PaperLib.PowerSeries.one_sub_mul_logBranchFactor`: single-branch geometric inversion in
  `PowerSeries R`.
- `PaperLib.PowerSeries.finite_interiorContactTuples`,
  `PaperLib.PowerSeries.coeff_prod_logBranchFactor`: finiteness of interior contact tuples and
  finite tropical cone expansion of `∏ i ∈ J, F_i(T)`.
- `PaperLib.PowerSeries.constantCoeff_logMotivicZeta`,
  `PaperLib.PowerSeries.coeff_logMotivicZeta`, `PaperLib.PowerSeries.coeff_logMotivicZeta_of_pos`,
  `PaperLib.PowerSeries.logMotivicZeta_zero_strata`,
  `PaperLib.PowerSeries.denefLoeserDenominator_mul_logMotivicZeta`: constant/positive-degree
  coefficient expansions and the Denef–Loeser rationality identity.
- `PaperLib.PowerSeries.pow_sub_one_projective_mul_contact`,
  `PaperLib.PowerSeries.prod_logBranchFactor_eq_sum_barycentric`,
  `PaperLib.PowerSeries.sum_barycentric_blowup_logBranchFactor`: torus weight recombination,
  barycentric tropical series partition, and logarithmic blowup invariance.

## References

* J. Denef and F. Loeser, *Germs of arcs on singular algebraic varieties and motivic integration*
  (1999), Inventiones Mathematicae 135(1), 201-232, Sections 2-3, doi:10.1007/s002220050284.
* [N. Bourbaki, *Algebra. II. Chapters 4-7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. IV,
  Section 4, ISBN 3-540-19375-8, MR1080964.

## Tags

motivic integration, logarithmic geometry, motivic zeta function, Denef-Loeser rationality,
star subdivision, power series
-/

public section

namespace PaperLib.PowerSeries

section SingleBranchFactor

variable {R : Type*} [CommRing R]

/-- The **single-branch logarithmic factor**
`F_i(T) = ∑_{k = 1}^∞ ((L⁻¹)^{ν_i})^k T^{k N_i}` in `PowerSeries R`, whose `m`-th
coefficient equals `((L⁻¹)^{ν_i})^{m / N_i}` when `0 < m ∧ N_i ∣ m` and `0` otherwise. -/
def logBranchFactor (L : Rˣ) (N_i ν_i : ℕ) : PowerSeries R :=
  PowerSeries.mk fun m ↦ if 0 < m ∧ N_i ∣ m then ((↑L⁻¹ : R) ^ ν_i) ^ (m / N_i) else 0

/-- The `m`-th coefficient of `logBranchFactor L N_i ν_i` equals `((L⁻¹)^{ν_i})^{m / N_i}` when
`0 < m ∧ N_i ∣ m` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_logBranchFactor (L : Rˣ) (N_i ν_i m : ℕ) :
    PowerSeries.coeff m (logBranchFactor L N_i ν_i) =
      if 0 < m ∧ N_i ∣ m then ((↑L⁻¹ : R) ^ ν_i) ^ (m / N_i) else 0 :=
  PowerSeries.coeff_mk m _

/-- Every single-branch logarithmic factor has vanishing constant term `F_i(0) = 0`. -/
@[simp, grind =]
theorem constantCoeff_logBranchFactor (L : Rˣ) (N_i ν_i : ℕ) :
    PowerSeries.constantCoeff (logBranchFactor L N_i ν_i) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logBranchFactor]
  simp

/-- At positive multiples `k * N_i` (`0 < N_i`, `0 < k`), the `(k * N_i)`-th coefficient of
`logBranchFactor L N_i ν_i` equals `((L⁻¹)^{ν_i})^k`. -/
@[grind =]
theorem coeff_logBranchFactor_mul_pos (L : Rˣ) {N_i : ℕ} (hN : 0 < N_i) (ν_i : ℕ) {k : ℕ}
    (hk : 0 < k) :
    PowerSeries.coeff (k * N_i) (logBranchFactor L N_i ν_i) = ((↑L⁻¹ : R) ^ ν_i) ^ k := by
  rw [coeff_logBranchFactor,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.mul_pos hk hN, dvd_mul_left N_i k⟩ h,
    Nat.mul_div_cancel _ hN]

/-- At degrees `m` not divisible by `N_i`, the `m`-th coefficient of `logBranchFactor L N_i ν_i`
vanishes. -/
theorem coeff_logBranchFactor_of_not_dvd (L : Rˣ) (N_i ν_i : ℕ) {m : ℕ} (h : ¬ N_i ∣ m) :
    PowerSeries.coeff m (logBranchFactor L N_i ν_i) = 0 := by
  simp [h]

/-- **Single-branch geometric inversion**: for `0 < N_i`,
`(1 - (L⁻¹)^{ν_i} X^{N_i}) · F_i(X) = (L⁻¹)^{ν_i} X^{N_i}` in `R⟦X⟧`. -/
theorem one_sub_mul_logBranchFactor (L : Rˣ) {N_i : ℕ} (hN : 0 < N_i) (ν_i : ℕ) :
    (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν_i) * PowerSeries.X ^ N_i) *
        logBranchFactor L N_i ν_i =
      PowerSeries.C ((↑L⁻¹ : R) ^ ν_i) * PowerSeries.X ^ N_i := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  rcases lt_trichotomy m N_i with hmN | rfl | hlt
  · have hnot : ¬ (0 < m ∧ N_i ∣ m) := fun ⟨hm0, hdvd⟩ ↦
      hmN.not_ge (Nat.le_of_dvd hm0 hdvd)
    simp [hmN.not_ge, hnot, hmN.ne]
  · simp [hN, Nat.div_self hN]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h, coeff_logBranchFactor, coeff_logBranchFactor,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne', mul_zero]
    by_cases hdvd : N_i ∣ m
    · obtain ⟨k, rfl⟩ := hdvd
      rcases k with _ | _ | k
      · exact absurd hlt (by simp)
      · exact absurd hlt (by simp)
      · have hsub : N_i * (k + 2) - N_i = N_i * (k + 1) := by
          rw [Nat.mul_succ, Nat.add_sub_cancel]
        rw [ite_eq_left_iff.mpr fun h ↦
            absurd ⟨Nat.mul_pos hN (Nat.succ_pos _), dvd_mul_right _ _⟩ h,
          hsub, ite_eq_left_iff.mpr fun h ↦
            absurd ⟨Nat.mul_pos hN (Nat.succ_pos _), dvd_mul_right _ _⟩ h,
          Nat.mul_div_cancel_left _ hN, Nat.mul_div_cancel_left _ hN, pow_succ', sub_self]
    · have hdvd' : ¬ N_i ∣ m - N_i := fun h ↦
        hdvd (by simpa [Nat.sub_add_cancel hlt.le] using dvd_add h dvd_rfl)
      simp [hdvd, hdvd']

end SingleBranchFactor

section InteriorContactSet

variable {I : Type*}

/-- The set of **interior contact tuples** `k : I → ℕ` supported on `J : Finset I` (`k i = 0`
for `i ∉ J` and `1 ≤ k i ≤ m` for `i ∈ J`) of weighted multiplicity
`∑ i ∈ J, k i * N i = m`. -/
def interiorContactTuples (J : Finset I) (N : I → ℕ) (m : ℕ) : Set (I → ℕ) :=
  {k | (∀ i ∉ J, k i = 0) ∧ (∀ i ∈ J, 1 ≤ k i ∧ k i ≤ m) ∧
    ∑ i ∈ J, k i * N i = m}

/-- Membership characterization for `PaperLib.PowerSeries.interiorContactTuples`. -/
@[grind =]
theorem mem_interiorContactTuples {J : Finset I} {N : I → ℕ} {m : ℕ} {k : I → ℕ} :
    k ∈ interiorContactTuples J N m ↔ (∀ i ∉ J, k i = 0) ∧ (∀ i ∈ J, 1 ≤ k i ∧ k i ≤ m) ∧
      ∑ i ∈ J, k i * N i = m := Iff.rfl

/-- When `∀ i ∈ J, 0 < N i`, any tuple `k : I → ℕ` vanishing outside `J` with `0 < k i`
on `J` and sum `∑ i ∈ J, k i * N i = m` automatically satisfies `1 ≤ k i ≤ m` on `J`. -/
theorem mem_interiorContactTuples_iff_pos {J : Finset I} {N : I → ℕ} (hN : ∀ i ∈ J, 0 < N i)
    {m : ℕ} {k : I → ℕ} :
    k ∈ interiorContactTuples J N m ↔
      (∀ i ∉ J, k i = 0) ∧ (∀ i ∈ J, 0 < k i) ∧ ∑ i ∈ J, k i * N i = m := by
  rw [mem_interiorContactTuples]
  refine ⟨fun ⟨hout, hin, hsum⟩ ↦ ⟨hout, fun i hi ↦ (hin i hi).1, hsum⟩,
    fun ⟨hout, hin, hsum⟩ ↦ ⟨hout, fun i hi ↦ ⟨hin i hi, ?_⟩, hsum⟩⟩
  calc k i ≤ k i * N i := Nat.le_mul_of_pos_right (k i) (hN i hi)
    _ ≤ ∑ j ∈ J, k j * N j :=
      Finset.single_le_sum (f := fun j ↦ k j * N j) (fun _ _ ↦ Nat.zero_le _) hi
    _ = m := hsum

/-- **Finiteness of interior contact tuples**: for every index type `I`, `J : Finset I`, and
`m : ℕ`, `interiorContactTuples J N m` is finite. -/
theorem finite_interiorContactTuples (J : Finset I) (N : I → ℕ) (m : ℕ) :
    (interiorContactTuples J N m).Finite := by
  classical
  refine (Set.finite_range fun f : J → Set.Icc 1 m ↦
    fun i ↦ if hi : i ∈ J then (f ⟨i, hi⟩ : ℕ) else 0).subset fun k hk ↦ ?_
  rcases mem_interiorContactTuples.mp hk with ⟨hout, hin, -⟩
  exact ⟨fun j ↦ ⟨k j.1, hin j.1 j.2⟩, funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi, hout]⟩

end InteriorContactSet

section ZetaAndRationality

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The `Finset` of **interior contact tuples** `k : I → ℕ` supported on `J : Finset I` of total
weighted multiplicity `m`, cut out inside `{0, …, m}^I`. -/
noncomputable def interiorContactFinset (J : Finset I) (N : I → ℕ) (m : ℕ) :
    Finset (I → ℕ) := by
  classical
  exact (Fintype.piFinset fun i ↦ if i ∈ J then Finset.Icc 1 m else {0}).filter
    (fun k ↦ ∑ i ∈ J, k i * N i = m)

/-- With `[DecidableEq I]` in scope, `PaperLib.PowerSeries.interiorContactFinset` expands directly
as a filtered `Fintype.piFinset`. -/
theorem interiorContactFinset_eq_filter [DecidableEq I] (J : Finset I) (N : I → ℕ) (m : ℕ) :
    interiorContactFinset J N m =
      (Fintype.piFinset fun i ↦ if i ∈ J then Finset.Icc 1 m else {0}).filter
        (fun k ↦ ∑ i ∈ J, k i * N i = m) := by
  dsimp only [interiorContactFinset]
  congr!

/-- Membership characterization for `PaperLib.PowerSeries.interiorContactFinset`. -/
@[grind =]
theorem mem_interiorContactFinset {J : Finset I} {N : I → ℕ} {m : ℕ} {k : I → ℕ} :
    k ∈ interiorContactFinset J N m ↔
      (∀ i ∉ J, k i = 0) ∧ (∀ i ∈ J, 1 ≤ k i ∧ k i ≤ m) ∧
        ∑ i ∈ J, k i * N i = m := by
  classical
  simp only [interiorContactFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hpi, hsum⟩ ↦ ⟨fun i hi ↦ by simpa [hi] using hpi i,
      fun i hi ↦ by simpa [hi] using hpi i, hsum⟩,
    fun ⟨hout, hin, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  by_cases hi : i ∈ J
  · simpa [hi] using hin i hi
  · simpa [hi] using hout i hi

/-- Coercing `PaperLib.PowerSeries.interiorContactFinset` to a `Set` recovers
`PaperLib.PowerSeries.interiorContactTuples`. -/
@[simp, grind =]
theorem coe_interiorContactFinset (J : Finset I) (N : I → ℕ) (m : ℕ) :
    (interiorContactFinset J N m : Set (I → ℕ)) = interiorContactTuples J N m := by
  ext k
  simp only [Finset.mem_coe, mem_interiorContactFinset, mem_interiorContactTuples]

/-- Positivity characterization of `interiorContactFinset` when `∀ i ∈ J, 0 < N i`: the upper
bound `k i ≤ m` is automatic from `∑ i ∈ J, k i * N i = m`. -/
theorem mem_interiorContactFinset_iff_pos {J : Finset I} {N : I → ℕ} (hN : ∀ i ∈ J, 0 < N i)
    {m : ℕ} {k : I → ℕ} :
    k ∈ interiorContactFinset J N m ↔
      (∀ i ∉ J, k i = 0) ∧ (∀ i ∈ J, 0 < k i) ∧ ∑ i ∈ J, k i * N i = m := by
  rw [← Finset.mem_coe, coe_interiorContactFinset, mem_interiorContactTuples_iff_pos hN]

private lemma coeff_mul_logBranchFactor_eq_sum {A : Type*}
    {m N₀ ν₀ : ℕ} (L : Rˣ) (f : PowerSeries R) (s : ℕ → Finset A) (w : A → R)
    (hf : ∀ a, PowerSeries.coeff a f = ∑ x ∈ s a, w x) :
    PowerSeries.coeff m (f * logBranchFactor L N₀ ν₀) =
      ∑ y ∈ ((Finset.antidiagonal m).sigma fun p ↦ s p.1).filter
        (fun y ↦ 0 < y.1.2 ∧ N₀ ∣ y.1.2),
        w y.2 * ((↑L⁻¹ : R) ^ ν₀) ^ (y.1.2 / N₀) := by
  rw [PowerSeries.coeff_mul]
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_sigma' (Finset.antidiagonal m) (fun p ↦ s p.1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [coeff_logBranchFactor]
  split_ifs with hy
  · rfl
  · exact mul_zero _

omit [Fintype I] in
private lemma sum_update_mul_eq [DecidableEq I] {J' : Finset I} {j0 : I} (hj0 : j0 ∉ J')
    (k : I → ℕ) (a : ℕ) (N : I → ℕ) :
    ∑ i ∈ J', Function.update k j0 a i * N i = ∑ i ∈ J', k i * N i :=
  Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj0)]

/-- **Finite tropical cone expansion**: for every subset `J ⊆ I` with `∀ i ∈ J, 0 < N i` and
every degree `m : ℕ`, the `m`-th coefficient of `∏ i ∈ J, F_i(T)` equals the sum of the
Jacobian weights `∏ i ∈ J, ((L⁻¹)^{ν_i})^{k_i}` over `k ∈ interiorContactFinset J N m`. -/
theorem coeff_prod_logBranchFactor (L : Rˣ) {J : Finset I} {N : I → ℕ}
    (hN : ∀ i ∈ J, 0 < N i) (ν : I → ℕ) (m : ℕ) :
    PowerSeries.coeff m (∏ i ∈ J, logBranchFactor L (N i) (ν i)) =
      ∑ k ∈ interiorContactFinset J N m, ∏ i ∈ J, ((↑L⁻¹ : R) ^ (ν i)) ^ (k i) := by
  classical
  induction J using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have heq : interiorContactFinset (∅ : Finset I) N 0 = {0} := by
        ext k
        rw [mem_interiorContactFinset, Finset.mem_singleton]
        simp [funext_iff]
      simp [heq]
    · have heq : interiorContactFinset (∅ : Finset I) N m = ∅ := by
        ext k
        rw [mem_interiorContactFinset]
        simp only [Finset.notMem_empty, Finset.sum_empty, iff_false, not_and]
        exact fun _ _ ↦ hm.ne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne', heq, Finset.sum_empty]
  | insert j0 J' hj0 ih =>
    have hNJ' : ∀ i ∈ J', 0 < N i := fun i hi ↦ hN i (Finset.mem_insert_of_mem hi)
    have hNj0 : 0 < N j0 := hN j0 (Finset.mem_insert_self j0 J')
    rw [Finset.prod_insert hj0, mul_comm,
      coeff_mul_logBranchFactor_eq_sum L _ (interiorContactFinset J' N)
        (fun k ↦ ∏ i ∈ J', ((↑L⁻¹ : R) ^ ν i) ^ k i) (fun a ↦ ih hNJ' a)]
    refine Finset.sum_nbij'
      (fun x ↦ Function.update x.2 j0 (x.1.2 / N j0))
      (fun k ↦ ⟨(m - k j0 * N j0, k j0 * N j0), Function.update k j0 0⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal,
        mem_interiorContactFinset_iff_pos hNJ'] at hx
      rcases hx with ⟨⟨hp_eq, hout, hpos, hsum⟩, hp2_pos, hp2_dvd⟩
      rw [mem_interiorContactFinset_iff_pos hN]
      have hdiv_pos : 0 < x.1.2 / N j0 :=
        Nat.div_pos (Nat.le_of_dvd hp2_pos hp2_dvd) hNj0
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · have hij0 : i ≠ j0 := fun h ↦ hi (h ▸ Finset.mem_insert_self j0 J')
        have hiJ' : i ∉ J' := fun h ↦ hi (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hij0, hout i hiJ']
      · rcases Finset.mem_insert.mp hi with rfl | hiJ'
        · simpa using hdiv_pos
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hiJ' hj0)]
          exact hpos i hiJ'
      · rw [Finset.sum_insert hj0, Function.update_self, Nat.div_mul_cancel hp2_dvd,
          sum_update_mul_eq hj0, hsum, add_comm, hp_eq]
    · intro k hk
      rw [mem_interiorContactFinset_iff_pos hN] at hk
      rcases hk with ⟨hout, hpos, hsum⟩
      have hkj0_pos : 0 < k j0 := hpos j0 (Finset.mem_insert_self j0 J')
      have hsum_ins := Finset.sum_insert hj0 (f := fun i ↦ k i * N i)
      have hle : k j0 * N j0 ≤ m := by omega
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal,
        mem_interiorContactFinset_iff_pos hNJ']
      refine ⟨⟨Nat.sub_add_cancel hle, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩,
        Nat.mul_pos hkj0_pos hNj0, dvd_mul_left (N j0) (k j0)⟩
      · by_cases hij0 : i = j0
        · subst hij0; simp
        · rw [Function.update_of_ne hij0]
          exact hout i (fun h ↦ (Finset.mem_insert.mp h).elim hij0 hi)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj0)]
        exact hpos i (Finset.mem_insert_of_mem hi)
      · rw [sum_update_mul_eq hj0]
        omega
    · rintro ⟨⟨a, b⟩, k'⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal,
        mem_interiorContactFinset_iff_pos hNJ'] at hx
      rcases hx with ⟨⟨hp_eq, hout, _, _⟩, _, hp2_dvd⟩
      have hb : Function.update k' j0 (b / N j0) j0 * N j0 = b := by
        rw [Function.update_self, Nat.div_mul_cancel hp2_dvd]
      have ha : m - b = a := by omega
      have hk' : Function.update (Function.update k' j0 (b / N j0)) j0 0 = k' := by
        ext i
        by_cases hij0 : i = j0
        · subst hij0
          simpa using (hout i hj0).symm
        · simp [hij0]
      simp only [hb, ha, hk']
    · intro k _
      ext i
      by_cases hij0 : i = j0
      · subst hij0
        simp [Nat.mul_div_cancel _ hNj0]
      · simp [hij0]
    · intro x _
      rw [Finset.prod_insert hj0, Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj0)]

/-- The **Denef–Loeser logarithmic motivic zeta series**
`Z_log(c, N, ν; T) = ∑_{J ⊆ I} c(J) (L - 1)^{|J|} ∏_{i ∈ J} F_i(T)` in `PowerSeries R`. -/
@[expose]
noncomputable def logMotivicZeta (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) :
    PowerSeries R :=
  ∑ J : Finset I,
    PowerSeries.C (c J * ((L : R) - 1) ^ J.card) * ∏ i ∈ J, logBranchFactor L (N i) (ν i)

/-- Coefficient formula for `PaperLib.PowerSeries.logMotivicZeta` at degree `m : ℕ`. -/
theorem coeff_logMotivicZeta (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) (m : ℕ) :
    PowerSeries.coeff m (logMotivicZeta L c N ν) =
      ∑ J : Finset I,
        c J * ((L : R) - 1) ^ J.card *
          PowerSeries.coeff m (∏ i ∈ J, logBranchFactor L (N i) (ν i)) := by
  simp_rw [logMotivicZeta, map_sum, PowerSeries.coeff_C_mul]

/-- When all multiplicities `N i` are strictly positive, the `m`-th coefficient of
`PaperLib.PowerSeries.logMotivicZeta` expands explicitly over the finite interior contact sets
`PaperLib.PowerSeries.interiorContactFinset J N m`. -/
theorem coeff_logMotivicZeta_of_pos (L : Rˣ) (c : Finset I → R) {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) (ν : I → ℕ) (m : ℕ) :
    PowerSeries.coeff m (logMotivicZeta L c N ν) =
      ∑ J : Finset I,
        c J * ((L : R) - 1) ^ J.card *
          ∑ k ∈ interiorContactFinset J N m, ∏ i ∈ J, ((↑L⁻¹ : R) ^ (ν i)) ^ (k i) := by
  rw [coeff_logMotivicZeta]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [coeff_prod_logBranchFactor L (fun i _ ↦ hN i) ν m]

/-- Evaluating `logMotivicZeta` at `T = 0` (the constant coefficient) isolates the open interior
stratum `c ∅`, since every nonempty boundary product vanishes at `T = 0`. -/
@[simp, grind =]
theorem constantCoeff_logMotivicZeta (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) :
    PowerSeries.constantCoeff (logMotivicZeta L c N ν) = c ∅ := by
  rw [logMotivicZeta, map_sum, Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    rw [map_mul, map_prod,
      Finset.prod_eq_zero hi₀ (constantCoeff_logBranchFactor L (N i₀) (ν i₀)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ ∅) h

/-- When all stratum classes vanish (`c = 0`), `logMotivicZeta` is identically `0`. -/
@[simp, grind =]
theorem logMotivicZeta_zero_strata (L : Rˣ) (N ν : I → ℕ) :
    logMotivicZeta L (0 : Finset I → R) N ν = 0 := by
  simp [logMotivicZeta]

/-- **Denef–Loeser Logarithmic Rationality Theorem**: when `∀ i : I, 0 < N i`, multiplying
`logMotivicZeta L c N ν` by the universal denominator polynomial `denefLoeserDenominator L N ν` in
`PowerSeries R` produces the explicit polynomial `denefLoeserNumerator L c N ν`. -/
theorem denefLoeserDenominator_mul_logMotivicZeta (L : Rˣ) (c : Finset I → R) {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) (ν : I → ℕ) :
    ((Polynomial.denefLoeserDenominator L N ν : Polynomial R) : PowerSeries R) *
        logMotivicZeta L c N ν =
      ((Polynomial.denefLoeserNumerator L c N ν : Polynomial R) : PowerSeries R) := by
  classical
  have hcoe_sum (s : Finset (Finset I)) (f : Finset I → Polynomial R) :
      ((∑ x ∈ s, f x : Polynomial R) : PowerSeries R) = ∑ x ∈ s, (f x : PowerSeries R) :=
    map_sum Polynomial.coeToPowerSeries.ringHom f s
  have hcoe_prod (s : Finset I) (f : I → Polynomial R) :
      ((∏ x ∈ s, f x : Polynomial R) : PowerSeries R) = ∏ x ∈ s, (f x : PowerSeries R) :=
    map_prod Polynomial.coeToPowerSeries.ringHom f s
  rw [Polynomial.denefLoeserDenominator_def, Polynomial.denefLoeserNumerator_eq_sum,
    logMotivicZeta, hcoe_prod, hcoe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hsplit : (∏ x : I, ((1 - Polynomial.C ((↑L⁻¹ : R) ^ ν x) * Polynomial.X ^ N x :
        Polynomial R) : PowerSeries R)) =
      (∏ x ∈ Finset.univ \ J,
        (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)) *
      (∏ x ∈ J, (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J)]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;>
      simp [Polynomial.coe_sub, Polynomial.coe_pow]
  have hinv : (∏ x ∈ J, (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)) *
      (∏ i ∈ J, logBranchFactor L (N i) (ν i)) =
      ∏ i ∈ J, (PowerSeries.C ((↑L⁻¹ : R) ^ ν i) * PowerSeries.X ^ N i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ one_sub_mul_logBranchFactor L (hN i) (ν i)
  rw [hsplit]
  simp only [Polynomial.coe_mul, Polynomial.coe_C, hcoe_prod, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_one]
  set pOut := ∏ x ∈ Finset.univ \ J,
    (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)
  calc (pOut * ∏ x ∈ J, (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)) *
        (PowerSeries.C (c J * ((L : R) - 1) ^ J.card) *
          ∏ i ∈ J, logBranchFactor L (N i) (ν i))
      = PowerSeries.C (c J * ((L : R) - 1) ^ J.card) *
          ((∏ x ∈ J, (1 - PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)) *
            ∏ i ∈ J, logBranchFactor L (N i) (ν i)) * pOut := by ring
    _ = PowerSeries.C (c J * ((L : R) - 1) ^ J.card) *
          (∏ x ∈ J, (PowerSeries.C ((↑L⁻¹ : R) ^ ν x) * PowerSeries.X ^ N x)) * pOut := by
        rw [hinv]

end ZetaAndRationality

section NonVacuityWitnesses

-- Non-vacuity witness over `ℚ` on `Fin 2`: with `L = 2 ∈ ℚˣ`, `N ≡ 1`, `ν ≡ 1`, and unit class
-- on `{0}`, `logMotivicZeta` has nonzero positive-degree coefficient at `m = 1`.
example :
    ∃ (L : ℚˣ) (c : Finset (Fin 2) → ℚ) (N ν : Fin 2 → ℕ) (m : ℕ),
      (∀ i : Fin 2, 0 < N i) ∧ 0 < m ∧
        PowerSeries.coeff m (logMotivicZeta L c N ν) ≠ 0 := by
  refine ⟨Units.mk0 2 (by norm_num), fun J ↦ if J = {0} then 1 else 0,
    fun _ ↦ 1, fun _ ↦ 1, 1, fun _ ↦ Nat.one_pos, Nat.one_pos, ?_⟩
  rw [coeff_logMotivicZeta, Finset.sum_eq_single {0}]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.card_singleton, Finset.prod_singleton,
      coeff_logBranchFactor_mul_pos _ Nat.one_pos 1 Nat.one_pos]
    norm_num
  · intro J _ hJ
    simp [hJ]
  · intro h
    exact absurd (Finset.mem_univ _) h

end NonVacuityWitnesses

section StarSubdivisionProjectiveWeight

variable {R I : Type*} [CommRing R] [Fintype I]

/-- **Projective and contact torus exponent recombination**: for any nonempty subset `S ⊆ I`,
the projective bundle stratum weight `(L - 1)^{|S| - 1}` and the contact torus weight
`(L - 1)^{1 + |I \ S|}` multiply to `(L - 1)^{|I|}` (guarded by `S.Nonempty` so `1 ≤ S.card`). -/
theorem pow_sub_one_projective_mul_contact [DecidableEq I] (L : R) {S : Finset I}
    (hS : S.Nonempty) :
    (L - 1) ^ (S.card - 1) * (L - 1) ^ (1 + (Finset.univ \ S).card) =
      (L - 1) ^ Fintype.card I := by
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  have hcard : (S.card - 1) + (1 + (Finset.univ \ S).card) = Fintype.card I := by
    calc (S.card - 1) + (1 + (Finset.univ \ S).card)
        = (Finset.univ \ S).card + S.card := by omega
      _ = Fintype.card I := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  rw [← pow_add, hcard]

end StarSubdivisionProjectiveWeight

section StarSubdivisionInvariance

variable {R I : Type*} [CommRing R] [Fintype I] [Nonempty I]

private noncomputable def barycentricToSigma (N : I → ℕ) (d : ℕ)
    (k : I → ℕ) :
    Σ _ : Finset I, Σ _ : ℕ × ℕ, (I → ℕ) :=
  if hk : ∀ i : I, 0 < k i then
    let b := barycentricInteriorEquiv ⟨k, hk⟩
    ⟨b.1.1, ⟨(d - b.2.1.1 * ∑ i : I, N i, b.2.1.1 * ∑ i : I, N i), b.2.2.1⟩⟩
  else ⟨∅, ⟨(0, 0), 0⟩⟩

private def sigmaToBarycentric (N : I → ℕ)
    (y : Σ _ : Finset I, Σ _ : ℕ × ℕ, (I → ℕ)) (i : I) : ℕ :=
  y.2.2 i + y.2.1.2 / ∑ j : I, N j

private lemma mem_barycentricToSigma [DecidableEq I] {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) {d : ℕ} {k : I → ℕ}
    (hk_mem : k ∈ interiorContactFinset (Finset.univ : Finset I) N d) :
    barycentricToSigma N d k ∈
      (Finset.univ.filter (fun S : Finset I ↦ S.Nonempty)).sigma
        (fun S ↦ ((Finset.antidiagonal d).sigma
          (fun p ↦ interiorContactFinset (Finset.univ \ S) N p.1)).filter
            (fun x ↦ 0 < x.1.2 ∧ (∑ i : I, N i) ∣ x.1.2)) := by
  have hNE : 0 < ∑ i : I, N i := Finset.sum_pos (fun i _ ↦ hN i) Finset.univ_nonempty
  rw [mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)] at hk_mem
  have hk_pos : ∀ i : I, 0 < k i := fun i ↦ hk_mem.2.1 i (Finset.mem_univ i)
  have hk_sum : ∑ i : I, k i * N i = d := hk_mem.2.2
  simp only [barycentricToSigma, dite_eq_left_of_eq_true (eq_true hk_pos)]
  set b := barycentricInteriorEquiv ⟨k, hk_pos⟩
  have hcoord (i : I) : k i = b.2.1.1 + b.2.2.1 i :=
    (barycentricInteriorEquiv_min_add_residual ⟨k, hk_pos⟩ i).symm
  have hsplit : ∑ i : I, k i * N i =
      b.2.1.1 * (∑ i : I, N i) + ∑ i ∈ Finset.univ \ b.1.1, b.2.2.1 i * N i := by
    calc ∑ i : I, k i * N i
        = ∑ i : I, (b.2.1.1 + b.2.2.1 i) * N i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = b.2.1.1 * (∑ i : I, N i) + ∑ i : I, b.2.2.1 i * N i := by
          simp_rw [Nat.add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = b.2.1.1 * (∑ i : I, N i) + ∑ i ∈ Finset.univ \ b.1.1, b.2.2.1 i * N i := by
          congr 1
          rw [← Finset.sum_sdiff (Finset.subset_univ b.1.1)]
          have hzero : ∑ i ∈ b.1.1, b.2.2.1 i * N i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [b.2.2.2.1 i hi, Nat.zero_mul]
          rw [hzero, add_zero]
  have hle : b.2.1.1 * (∑ i : I, N i) ≤ d := by omega
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_antidiagonal, mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)]
  refine ⟨b.1.2, ⟨⟨Nat.sub_add_cancel hle, fun i hi ↦ ?_, fun i hi ↦ ?_, by omega⟩,
    Nat.mul_pos b.2.1.2 hNE, dvd_mul_left _ _⟩⟩
  · have hiS : i ∈ b.1.1 := by
      by_contra hnot
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
    exact b.2.2.2.1 i hiS
  · exact b.2.2.2.2 i (Finset.mem_sdiff.mp hi).2

private lemma mem_interiorContactFinset_of_sigma [DecidableEq I] {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) {d : ℕ}
    {y : Σ _ : Finset I, Σ _ : ℕ × ℕ, (I → ℕ)}
    (hy : y ∈ (Finset.univ.filter (fun S : Finset I ↦ S.Nonempty)).sigma
      (fun S ↦ ((Finset.antidiagonal d).sigma
        (fun p ↦ interiorContactFinset (Finset.univ \ S) N p.1)).filter
          (fun x ↦ 0 < x.1.2 ∧ (∑ i : I, N i) ∣ x.1.2))) :
    sigmaToBarycentric N y ∈ interiorContactFinset (Finset.univ : Finset I) N d := by
  have hNE : 0 < ∑ i : I, N i := Finset.sum_pos (fun i _ ↦ hN i) Finset.univ_nonempty
  rcases y with ⟨S, ⟨b_rem, a⟩, k'⟩
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_antidiagonal, mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)] at hy
  rcases hy with ⟨_, ⟨hba, hk'_out, hk'_pos, hk'_sum⟩, ha_pos, ha_dvd⟩
  have hm_pos : 0 < a / ∑ j : I, N j := Nat.div_pos (Nat.le_of_dvd ha_pos ha_dvd) hNE
  rw [mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)]
  refine ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
    fun i _ ↦ Nat.add_pos_right (k' i) hm_pos, ?_⟩
  calc ∑ i : I, (k' i + a / ∑ j : I, N j) * N i
      = ∑ i : I, k' i * N i + (a / ∑ j : I, N j) * (∑ i : I, N i) := by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ i ∈ Finset.univ \ S, k' i * N i + ∑ i ∈ S, k' i * N i) + a := by
        rw [Nat.div_mul_cancel ha_dvd, Finset.sum_sdiff (Finset.subset_univ S)]
    _ = b_rem + a := by
        have hzero : ∑ i ∈ S, k' i * N i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hk'_out i (by simp [hi]), Nat.zero_mul]
        rw [hk'_sum, hzero, add_zero]
    _ = d := hba

private lemma barycentric_left_inv {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) {d : ℕ} {k : I → ℕ}
    (hk_mem : k ∈ interiorContactFinset (Finset.univ : Finset I) N d) :
    sigmaToBarycentric N (barycentricToSigma N d k) = k := by
  have hNE : 0 < ∑ i : I, N i := Finset.sum_pos (fun i _ ↦ hN i) Finset.univ_nonempty
  rw [mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)] at hk_mem
  have hk_pos : ∀ i : I, 0 < k i := fun i ↦ hk_mem.2.1 i (Finset.mem_univ i)
  ext i
  dsimp only [sigmaToBarycentric]
  rw [barycentricToSigma, dite_eq_left_of_eq_true (eq_true hk_pos)]
  dsimp only
  rw [Nat.mul_div_cancel _ hNE, add_comm]
  exact barycentricInteriorEquiv_min_add_residual ⟨k, hk_pos⟩ i

private lemma barycentric_right_inv [DecidableEq I] {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) {d : ℕ}
    {y : Σ _ : Finset I, Σ _ : ℕ × ℕ, (I → ℕ)}
    (hy : y ∈ (Finset.univ.filter (fun S : Finset I ↦ S.Nonempty)).sigma
      (fun S ↦ ((Finset.antidiagonal d).sigma
        (fun p ↦ interiorContactFinset (Finset.univ \ S) N p.1)).filter
          (fun x ↦ 0 < x.1.2 ∧ (∑ i : I, N i) ∣ x.1.2))) :
    barycentricToSigma N d (sigmaToBarycentric N y) = y := by
  have hNE : 0 < ∑ i : I, N i := Finset.sum_pos (fun i _ ↦ hN i) Finset.univ_nonempty
  rcases y with ⟨S, ⟨b_rem, a⟩, k'⟩
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_antidiagonal, mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)] at hy
  rcases hy with ⟨hS_ne, ⟨hba, hk'_out, hk'_pos, _⟩, ha_pos, ha_dvd⟩
  set m := a / ∑ j : I, N j
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd ha_pos ha_dvd) hNE
  have hk_pos : ∀ i : I, 0 < k' i + m := fun i ↦ Nat.add_pos_right (k' i) hm_pos
  have hsig : sigmaToBarycentric N ⟨S, ⟨(b_rem, a), k'⟩⟩ = fun i ↦ k' i + m := rfl
  rw [hsig, barycentricToSigma, dite_eq_left_of_eq_true (eq_true hk_pos)]
  let p_bar : Σ S : {S : Finset I // S.Nonempty},
      {m : ℕ // 0 < m} ×
        {k' : I → ℕ // (∀ i ∈ S.1, k' i = 0) ∧ (∀ i ∉ S.1, 0 < k' i)} :=
    ⟨⟨S, hS_ne⟩, ⟨m, hm_pos⟩, ⟨k', fun i hi ↦ hk'_out i (by simp [hi]),
      fun i hi ↦ hk'_pos i (by simp [hi])⟩⟩
  have hsymm : (⟨fun i ↦ k' i + m, hk_pos⟩ : {k : I → ℕ // ∀ i, 0 < k i}) =
      barycentricInteriorEquiv.symm p_bar := by
    ext i
    exact add_comm (k' i) m
  have happ : barycentricInteriorEquiv ⟨fun i ↦ k' i + m, hk_pos⟩ = p_bar := by
    rw [hsymm, barycentricInteriorEquiv.apply_symm_apply]
  rw [happ]
  have ha_eq : m * ∑ i : I, N i = a := Nat.div_mul_cancel ha_dvd
  have hb_eq : d - a = b_rem := by omega
  dsimp only [p_bar]
  rw [ha_eq, hb_eq]

private lemma barycentric_weight_eq [DecidableEq I] (L : Rˣ) {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) (ν : I → ℕ) {d : ℕ} {k : I → ℕ}
    (hk_mem : k ∈ interiorContactFinset (Finset.univ : Finset I) N d) :
    ∏ i : I, ((↑L⁻¹ : R) ^ ν i) ^ k i =
      (∏ i ∈ Finset.univ \ (barycentricToSigma N d k).1,
        ((↑L⁻¹ : R) ^ ν i) ^ (barycentricToSigma N d k).2.2 i) *
        ((↑L⁻¹ : R) ^ ∑ i : I, ν i) ^ ((barycentricToSigma N d k).2.1.2 / ∑ i : I, N i) := by
  have hNE : 0 < ∑ i : I, N i := Finset.sum_pos (fun i _ ↦ hN i) Finset.univ_nonempty
  rw [mem_interiorContactFinset_iff_pos (fun i _ ↦ hN i)] at hk_mem
  have hk_pos : ∀ i : I, 0 < k i := fun i ↦ hk_mem.2.1 i (Finset.mem_univ i)
  simp only [barycentricToSigma, dite_eq_left_of_eq_true (eq_true hk_pos)]
  set b := barycentricInteriorEquiv ⟨k, hk_pos⟩
  have hcoord (i : I) : k i = b.2.1.1 + b.2.2.1 i :=
    (barycentricInteriorEquiv_min_add_residual ⟨k, hk_pos⟩ i).symm
  rw [Nat.mul_div_cancel _ hNE, mul_comm]
  calc ∏ i : I, ((↑L⁻¹ : R) ^ ν i) ^ k i
      = ∏ i : I, ((↑L⁻¹ : R) ^ ν i) ^ (b.2.1.1 + b.2.2.1 i) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hcoord i]
    _ = (∏ i : I, ((↑L⁻¹ : R) ^ ν i) ^ b.2.1.1) *
          ∏ i : I, ((↑L⁻¹ : R) ^ ν i) ^ b.2.2.1 i := by
        simp_rw [pow_add, Finset.prod_mul_distrib]
    _ = ((↑L⁻¹ : R) ^ ∑ i : I, ν i) ^ b.2.1.1 *
        ∏ i ∈ Finset.univ \ b.1.1, ((↑L⁻¹ : R) ^ ν i) ^ b.2.2.1 i := by
        congr 1
        · rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
        · rw [← Finset.prod_sdiff (Finset.subset_univ b.1.1)]
          have hone : ∏ i ∈ b.1.1, ((↑L⁻¹ : R) ^ ν i) ^ b.2.2.1 i = 1 :=
            Finset.prod_eq_one fun i hi ↦ by rw [b.2.2.2.1 i hi, pow_zero]
          rw [hone, mul_one]

/-- **Barycentric tropical series partition**: over a nonempty finite index set `I` with
`∀ i : I, 0 < N i`, partitioning the open positive orthant via `barycentricInteriorEquiv`
decomposes the deepest-stratum product `∏ i : I, F_i(T)` into the sum over nonempty subsets
`S ⊆ I` of `F_E(T) ∏_{i ∈ I \ S} F_i(T)` (`N_E = ∑ i, N i`, `ν_E = ∑ i, ν i`). -/
theorem prod_logBranchFactor_eq_sum_barycentric [DecidableEq I] (L : Rˣ) {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) (ν : I → ℕ) :
    (∏ i : I, logBranchFactor L (N i) (ν i)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset I ↦ S.Nonempty),
        logBranchFactor L (∑ i : I, N i) (∑ i : I, ν i) *
          ∏ i ∈ Finset.univ \ S, logBranchFactor L (N i) (ν i) := by
  ext d
  rw [map_sum, coeff_prod_logBranchFactor L (fun i _ ↦ hN i) ν d]
  have hrhs (S : Finset I) :
      PowerSeries.coeff d
        (logBranchFactor L (∑ i : I, N i) (∑ i : I, ν i) *
          ∏ i ∈ Finset.univ \ S, logBranchFactor L (N i) (ν i)) =
      ∑ x ∈ ((Finset.antidiagonal d).sigma
        (fun p ↦ interiorContactFinset (Finset.univ \ S) N p.1)).filter
          (fun x ↦ 0 < x.1.2 ∧ (∑ i : I, N i) ∣ x.1.2),
        (∏ i ∈ Finset.univ \ S, ((↑L⁻¹ : R) ^ ν i) ^ x.2 i) *
          ((↑L⁻¹ : R) ^ (∑ i : I, ν i)) ^ (x.1.2 / ∑ i : I, N i) := by
    rw [mul_comm]
    exact coeff_mul_logBranchFactor_eq_sum L _ (interiorContactFinset (Finset.univ \ S) N)
      (fun k' ↦ ∏ i ∈ Finset.univ \ S, ((↑L⁻¹ : R) ^ ν i) ^ k' i)
      (fun a ↦ coeff_prod_logBranchFactor L (fun i _ ↦ hN i) ν a)
  rw [Finset.sum_congr rfl fun S _ ↦ hrhs S,
    Finset.sum_sigma' (Finset.univ.filter (fun S : Finset I ↦ S.Nonempty))]
  refine Finset.sum_nbij' (barycentricToSigma N d) (sigmaToBarycentric N) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hk ↦ mem_barycentricToSigma hN hk
  · exact fun _ hy ↦ mem_interiorContactFinset_of_sigma hN hy
  · exact fun _ hk ↦ barycentric_left_inv hN hk
  · exact fun _ hy ↦ barycentric_right_inv hN hy
  · exact fun _ hk ↦ barycentric_weight_eq L hN ν hk

/-- **Barycentric Star-Subdivision Zeta Invariance**: summing the blowup stratum contributions
`(L - 1)^{|S| - 1} (L - 1)^{1 + |I \ S|} F_E(T) ∏_{i ∈ I \ S} F_i(T)` over all nonempty subsets
`S ⊆ I` recovers `(L - 1)^{|I|} ∏_{i ∈ I} F_i(T)` identically in `PowerSeries R`. -/
theorem sum_barycentric_blowup_logBranchFactor [DecidableEq I] (L : Rˣ) {N : I → ℕ}
    (hN : ∀ i : I, 0 < N i) (ν : I → ℕ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset I ↦ S.Nonempty),
      PowerSeries.C (((L : R) - 1) ^ (S.card - 1) *
        ((L : R) - 1) ^ (1 + (Finset.univ \ S).card)) *
        (logBranchFactor L (∑ i : I, N i) (∑ i : I, ν i) *
          ∏ i ∈ Finset.univ \ S, logBranchFactor L (N i) (ν i))) =
      PowerSeries.C (((L : R) - 1) ^ Fintype.card I) *
        ∏ i : I, logBranchFactor L (N i) (ν i) := by
  rw [prod_logBranchFactor_eq_sum_barycentric L hN ν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [pow_sub_one_projective_mul_contact (L : R) (Finset.mem_filter.mp hS).2]

end StarSubdivisionInvariance

end PaperLib.PowerSeries
