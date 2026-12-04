/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FunctionField.PolyMoebius
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Polynomial Ensembles, Orthogonality Estimates, and Extreme-Value Conjecture

Analytic character-sum orthogonality over squarefree monic polynomials $\mathcal{H}_n$ in
$\mathbb{F}_q[X]$, strict positivity of $L(1, \chi_D)$, and Lumley's extreme-value conjecture:

1. **Ensemble orthogonality (square case)**: explicit generating-series bound
   `≤ √|ℋ_n| · ∏_{P ∣ f} (1 - |P|^{-1/2})^{-1}` around the main term
   `|ℋ_n| · ∏_{P ∣ f} (1 + |P|^{-1})^{-1}` for monic squares $f$.
2. **Ensemble orthogonality (non-square case)**: explicit Weil-RH bound
   `≤ √|ℋ_n| · 2^{\deg f}` for all monic non-squares $f$ when $|\mathbb{F}_q| \equiv 1 \pmod{4}$.
3. **Positivity at $s = 1$ and extreme-value conjecture**: proves $L(1, \chi_D) \in (0, \infty)$
   for nonconstant squarefree $D$ in odd characteristic, and states
   `Polynomial.LumleyExtremeValueConjecture`.
4. **Non-vacuity witnesses over $\mathbb{F}_5$**.

## References

* J. C. Andrade and J. P. Keating, *The mean value of $L(1/2, \chi)$ in the hyperelliptic
  ensemble*, J. Number Theory 132 (2012), 2793--2816.
* A. Lumley, *Complex moments and the distribution of values of $L(1, \chi_D)$ over function
  fields with applications to class numbers*, Mathematika 65 (2019), 236--271.
-/

public section

open Filter Asymptotics
open scoped BigOperators Topology

namespace Polynomial

private lemma two_le_card_real (Fq : Type*) [Field Fq] [Finite Fq] :
    (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by
  have hcard : 2 ≤ Nat.card Fq := Finite.one_lt_card; exact_mod_cast hcard

private lemma associated_monicNormalize {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic ∧ Associated f (C f.leadingCoeff⁻¹ * f) := by
  refine ⟨by rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf,
    associated_of_dvd_dvd ⟨C f.leadingCoeff⁻¹, by ring⟩ ⟨C f.leadingCoeff, ?_⟩⟩
  calc f = (C f.leadingCoeff⁻¹ * C f.leadingCoeff) * f := by
        rw [← C.map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf), C_1, one_mul]
    _ = (C f.leadingCoeff⁻¹ * f) * C f.leadingCoeff := by ring

/-! ### 4. Ensemble Orthogonality: Square Case -/

section OrthogonalitySquare

private lemma isCoprime_iff_forall_monicIrredDivisors_not_dvd {Fq : Type*} [Field Fq] [Finite Fq]
    {D h : Fq[X]} (hh : h ≠ 0) : IsCoprime D h ↔ ∀ P ∈ monicIrredDivisors h, ¬ P ∣ D := by
  refine ⟨fun hcop P hP hPD ↦ ?_, fun hfor ↦ ?_⟩
  · obtain ⟨_, hPi, hPh⟩ := (mem_monicIrredDivisors hh).mp hP
    exact hPi.not_isUnit (hcop.isUnit_of_dvd' hPD hPh)
  · by_contra hncop
    have hnrel : ¬ IsRelPrime D h := fun hr ↦ hncop (isRelPrime_iff_isCoprime.mp hr)
    rw [IsRelPrime] at hnrel; push Not at hnrel; obtain ⟨g, hgD, hgh, hgnu⟩ := hnrel
    obtain ⟨P₀, hPi₀, hPg⟩ :=
      WfDvdMonoid.exists_irreducible_factor hgnu (fun h0 ↦ hh (zero_dvd_iff.mp (h0 ▸ hgh)))
    obtain ⟨hPm, hPass⟩ := associated_monicNormalize hPi₀.ne_zero
    exact hfor _ ((mem_monicIrredDivisors hh).mpr
      ⟨hPm, hPass.irreducible hPi₀, hPass.symm.dvd.trans (hPg.trans hgh)⟩)
      (hPass.symm.dvd.trans (hPg.trans hgD))

private noncomputable def coprimeFilterCount (Fq : Type*) [Field Fq] [Finite Fq]
    (T : Finset Fq[X]) (n : ℕ) : ℕ := by
  classical exact ((squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ ∀ P ∈ T, ¬ P ∣ D)).card

private lemma coprimeFilterCount_empty (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) :
    coprimeFilterCount Fq ∅ n = (squarefreeMonicPolysOfNatDegree Fq n).card := by
  classical simp [coprimeFilterCount]

private lemma coprimeFilterCount_insert {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {T : Finset Fq[X]} {P : Fq[X]} (hT : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q) (hPm : P.Monic)
    (hPi : Irreducible P) (hPT : P ∉ T) (n : ℕ) :
    coprimeFilterCount Fq (insert P T) n +
      (if P.natDegree ≤ n then coprimeFilterCount Fq (insert P T) (n - P.natDegree) else 0) =
      coprimeFilterCount Fq T n := by
  classical
  let A := (squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ ∀ Q ∈ T, ¬ Q ∣ D)
  have hsplit : A.card = (A.filter (fun D ↦ ¬ P ∣ D)).card + (A.filter (fun D ↦ P ∣ D)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := A) (p := fun D ↦ ¬ P ∣ D)]
    congr 2; ext D; simp
  have hleft : A.filter (fun D ↦ ¬ P ∣ D) =
      (squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ ∀ Q ∈ insert P T, ¬ Q ∣ D) := by
    ext D; simp only [A, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
  have hright : (A.filter (fun D ↦ P ∣ D)).card =
      if P.natDegree ≤ n then coprimeFilterCount Fq (insert P T) (n - P.natDegree) else 0 := by
    split_ifs with hdeg
    · rw [coprimeFilterCount]; refine (Finset.card_bij (fun D' _ ↦ P * D') ?_ ?_ ?_).symm
      · intro D' hD'; rw [Finset.mem_filter, mem_squarefreeMonicPolysOfNatDegree] at hD'
        obtain ⟨⟨hD'm, hD'sf, hD'deg⟩, hfor⟩ := hD'
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_squarefreeMonicPolysOfNatDegree n).mpr ⟨hPm.mul hD'm, squarefree_mul_iff.mpr
            ⟨(hPi.coprime_iff_not_dvd.mpr (hfor P (Finset.mem_insert_self P T))).isRelPrime,
              hPi.squarefree, hD'sf⟩, by rw [hPm.natDegree_mul hD'm, hD'deg]; omega⟩,
            fun Q hQT hdvd ↦ ?_⟩, dvd_mul_right P D'⟩
        obtain ⟨hQm, hQi⟩ := hT Q hQT
        exact (hQi.prime.dvd_or_dvd hdvd).elim
          (fun hQP ↦ hPT (eq_of_monic_of_associated hQm hPm (hQi.associated_of_dvd hPi hQP) ▸ hQT))
          (hfor Q (Finset.mem_insert_of_mem hQT))
      · intro D₁ _ D₂ _ heq; exact mul_left_cancel₀ hPm.ne_zero heq
      · intro D hD
        rw [Finset.mem_filter, Finset.mem_filter, mem_squarefreeMonicPolysOfNatDegree] at hD
        obtain ⟨⟨⟨hDm, hDsf, hDdeg⟩, hfor⟩, ⟨D', rfl⟩⟩ := hD
        have hD'm : D'.Monic := by
          have h := hDm.leadingCoeff; rwa [leadingCoeff_mul, hPm.leadingCoeff, one_mul] at h
        refine ⟨D', Finset.mem_filter.mpr ⟨(mem_squarefreeMonicPolysOfNatDegree _).mpr
          ⟨hD'm, hDsf.of_mul_right, by have := hPm.natDegree_mul hD'm; omega⟩,
          fun Q hQ hdvd ↦ ?_⟩, rfl⟩
        rcases Finset.mem_insert.mp hQ with hQP | hQT
        · rw [hQP] at hdvd; obtain ⟨R, rfl⟩ := hdvd; exact hPi.not_isUnit (hDsf P ⟨R, by ring⟩)
        · exact hfor Q hQT (dvd_mul_of_dvd_right hdvd P)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro D hD
      rw [Finset.mem_filter, Finset.mem_filter, mem_squarefreeMonicPolysOfNatDegree] at hD
      exact hdeg (hD.1.1.2.2 ▸ natDegree_le_of_dvd hD.2 hD.1.1.1.ne_zero)
  rw [coprimeFilterCount, ← hleft, ← hright, ← hsplit]; rfl

private noncomputable def coprimeFilterSeries (Fq : Type*) [Field Fq] [Finite Fq]
    (T : Finset Fq[X]) : PowerSeries ℝ := PowerSeries.mk fun n ↦ (coprimeFilterCount Fq T n : ℝ)

private noncomputable def stridePowSeries (d : ℕ) (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if d ∣ k then c ^ (k / d) else 0

private lemma one_add_X_pow_mul_stridePow {d : ℕ} (hd : 1 ≤ d) :
    (1 + PowerSeries.X ^ d) * stridePowSeries d (-1) = 1 := by
  ext n; rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
  by_cases hn : d ≤ n
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hn
    rw [hr, PowerSeries.coeff_X_pow_mul, stridePowSeries,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ite_eq_right (by omega : r + d ≠ 0)]
    by_cases hdr : d ∣ r
    · have hdiv : (r + d) / d = r / d + 1 := by
        obtain ⟨m, rfl⟩ := hdr
        rw [show d * m + d = d * (m + 1) by ring, Nat.mul_div_right _ hd, Nat.mul_div_right _ hd]
      rw [ite_eq_left (Nat.dvd_add hdr dvd_rfl), ite_eq_left hdr, hdiv, pow_succ', neg_one_mul,
        neg_add_cancel]
    · rw [ite_eq_right (fun h ↦ hdr ((Nat.dvd_add_left dvd_rfl).mp h)), ite_eq_right hdr, add_zero]
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hn, add_zero,
      stridePowSeries, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ite_eq_right (fun h ↦ hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)), ite_eq_right hn0]

private lemma coprimeFilterSeries_insert {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {T : Finset Fq[X]} {P : Fq[X]} (hT : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q)
    (hPm : P.Monic) (hPi : Irreducible P) (hPT : P ∉ T) :
    (1 + PowerSeries.X ^ P.natDegree) * coprimeFilterSeries Fq (insert P T) =
      coprimeFilterSeries Fq T := by
  ext n; rw [add_mul, one_mul, map_add, coprimeFilterSeries, coprimeFilterSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hcnt := coprimeFilterCount_insert (Fq := Fq) hT hPm hPi hPT n
  by_cases hn : P.natDegree ≤ n
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hn
    rw [hr, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    have hcnt' := coprimeFilterCount_insert (Fq := Fq) hT hPm hPi hPT (r + P.natDegree)
    rw [ite_eq_left (by omega : P.natDegree ≤ r + P.natDegree), Nat.add_sub_cancel] at hcnt'
    exact_mod_cast hcnt'
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hn, add_zero]
    rw [ite_eq_right hn, add_zero] at hcnt
    exact_mod_cast hcnt

private lemma coprimeFilterSeries_eq_prod_mul_empty {Fq : Type*} [Field Fq] [Finite Fq]
    (T : Finset Fq[X]) (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    coprimeFilterSeries Fq T =
      (∏ P ∈ T, stridePowSeries P.natDegree (-1)) * coprimeFilterSeries Fq ∅ := by
  classical
  have hrec : ∀ S : Finset Fq[X], (∀ P ∈ S, P.Monic ∧ Irreducible P) →
      (∏ P ∈ S, (1 + PowerSeries.X ^ P.natDegree)) * coprimeFilterSeries Fq S =
        coprimeFilterSeries Fq ∅ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert P s hPs ih =>
      intro hS; obtain ⟨hPm, hPi⟩ := hS P (Finset.mem_insert_self P s)
      have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)
      rw [Finset.prod_insert hPs, mul_assoc, mul_left_comm (1 + PowerSeries.X ^ P.natDegree),
        coprimeFilterSeries_insert hs hPm hPi hPs, ih hs]
  have hinv : ∀ S : Finset Fq[X], (∀ P ∈ S, P.Monic ∧ Irreducible P) →
      (∏ P ∈ S, (1 + PowerSeries.X ^ P.natDegree)) * (∏ P ∈ S, stridePowSeries P.natDegree (-1)) =
        1 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert P s hPs ih =>
      intro hS; rw [Finset.prod_insert hPs, Finset.prod_insert hPs, mul_mul_mul_comm,
        one_add_X_pow_mul_stridePow (hS P (Finset.mem_insert_self P s)).2.natDegree_pos,
        ih (fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)), mul_one]
  calc coprimeFilterSeries Fq T
      = ((∏ P ∈ T, stridePowSeries P.natDegree (-1)) *
          (∏ P ∈ T, (1 + PowerSeries.X ^ P.natDegree))) * coprimeFilterSeries Fq T := by
        rw [mul_comm (∏ P ∈ T, stridePowSeries _ _), hinv T hT, one_mul]
    _ = (∏ P ∈ T, stridePowSeries P.natDegree (-1)) * coprimeFilterSeries Fq ∅ := by
        rw [mul_assoc, hrec T hT]

private lemma one_sub_C_mul_X_mul_coprimeFilterSeries_empty (Fq : Type*) [Field Fq] [Finite Fq] :
    (1 - PowerSeries.C (Nat.card Fq : ℝ) * PowerSeries.X) * coprimeFilterSeries Fq ∅ =
      1 - PowerSeries.C (Nat.card Fq : ℝ) * PowerSeries.X ^ 2 := by
  set q : ℝ := (Nat.card Fq : ℝ); have hq1 : 1 ≤ Nat.card Fq := Finite.card_pos
  ext n; rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | m
  · simp [coprimeFilterSeries, coprimeFilterCount_empty]
  · simp [coprimeFilterSeries, coprimeFilterCount_empty,
      card_squarefreeMonicPolysOfNatDegree_one, q]
  · rw [PowerSeries.coeff_succ_X_mul, coprimeFilterSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, coprimeFilterCount_empty, coprimeFilterCount_empty,
      card_squarefreeMonicPolysOfNatDegree_one,
      card_squarefreeMonicPolysOfNatDegree_of_two_le (by decide : 2 ≤ 2)]
    simp [q, hq1]; ring
  · rw [PowerSeries.coeff_succ_X_mul, coprimeFilterSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, coprimeFilterCount_empty, coprimeFilterCount_empty,
      card_squarefreeMonicPolysOfNatDegree_of_two_le (by omega : 2 ≤ m + 3),
      card_squarefreeMonicPolysOfNatDegree_of_two_le (by omega : 2 ≤ m + 2),
      show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
    push_cast [Nat.cast_sub hq1]; simp [show m + 2 = (m + 1) + 1 by omega, pow_succ', q]; ring

private lemma coprimeFilterCount_rec_formula {Fq : Type*} [Field Fq] [Finite Fq] (T : Finset Fq[X])
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) {n : ℕ} (hn : 2 ≤ n) :
    let G := ∏ P ∈ T, stridePowSeries P.natDegree (-1)
    let g := fun k ↦ PowerSeries.coeff k G
    let q : ℝ := (Nat.card Fq : ℝ)
    (coprimeFilterCount Fq T n : ℝ) - ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) *
        ∑ k ∈ Finset.range (n + 1), g k * (q⁻¹) ^ k = g (n - 1) + q⁻¹ * g n := by
  intro G g q; have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hpoly_id : (1 - PowerSeries.C q * PowerSeries.X) *
        (coprimeFilterSeries Fq T - (PowerSeries.X + PowerSeries.C q⁻¹) * G) =
      PowerSeries.C (1 - q⁻¹) * G := by
    have hCq : PowerSeries.C q * PowerSeries.C q⁻¹ = (1 : PowerSeries ℝ) := by
      rw [← map_mul, mul_inv_cancel₀ hq0, map_one]
    have hsplit : (1 - PowerSeries.C q * PowerSeries.X ^ 2 : PowerSeries ℝ) =
        (1 - PowerSeries.C q * PowerSeries.X) * (PowerSeries.X + PowerSeries.C q⁻¹) +
          PowerSeries.C (1 - q⁻¹) := by
        rw [map_sub, map_one]; linear_combination PowerSeries.X * hCq
    calc (1 - PowerSeries.C q * PowerSeries.X) *
            (coprimeFilterSeries Fq T - (PowerSeries.X + PowerSeries.C q⁻¹) * G)
        = G * ((1 - PowerSeries.C q * PowerSeries.X) * coprimeFilterSeries Fq ∅) -
            (1 - PowerSeries.C q * PowerSeries.X) * (PowerSeries.X + PowerSeries.C q⁻¹) * G := by
          rw [coprimeFilterSeries_eq_prod_mul_empty T hT]; dsimp [G]; ring
      _ = G * (1 - PowerSeries.C q * PowerSeries.X ^ 2) -
            (1 - PowerSeries.C q * PowerSeries.X) * (PowerSeries.X + PowerSeries.C q⁻¹) * G := by
          rw [one_sub_C_mul_X_mul_coprimeFilterSeries_empty]
      _ = PowerSeries.C (1 - q⁻¹) * G := by rw [hsplit]; ring
  let A : PowerSeries ℝ := coprimeFilterSeries Fq T - (PowerSeries.X + PowerSeries.C q⁻¹) * G
  have ha_rec : ∀ m : ℕ, PowerSeries.coeff m A =
      q ^ m * (1 - q⁻¹) * ∑ k ∈ Finset.range (m + 1), g k * (q⁻¹) ^ k := fun m ↦ by
    induction m with
    | zero =>
      have hc0 := congrArg (PowerSeries.coeff 0) hpoly_id
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul,
        mul_zero, sub_zero, PowerSeries.coeff_C_mul] at hc0; simpa [A, g] using hc0
    | succ k ih =>
      have hck := congrArg (PowerSeries.coeff (k + 1)) hpoly_id
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul] at hck
      change PowerSeries.coeff (k + 1) A - q * PowerSeries.coeff k A = (1 - q⁻¹) * g (k + 1) at hck
      have hqinv : q ^ (k + 1) * (q⁻¹) ^ (k + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
      rw [show PowerSeries.coeff (k + 1) A = q * PowerSeries.coeff k A + (1 - q⁻¹) * g (k + 1) by
        linarith, ih]; nth_rw 2 [Finset.sum_range_succ]; rw [mul_add, pow_succ']
      linear_combination -(1 - q⁻¹) * g (k + 1) * hqinv
  have han := ha_rec n
  have han_lhs : PowerSeries.coeff n A =
      (coprimeFilterCount Fq T n : ℝ) - (g (n - 1) + q⁻¹ * g n) := by
    dsimp [A]; rw [map_sub, coprimeFilterSeries, PowerSeries.coeff_mk, add_mul, map_add,
      PowerSeries.coeff_C_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [PowerSeries.coeff_succ_X_mul]; rfl
  have hcard_n : ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) = q ^ n * (1 - q⁻¹) := by
    rw [card_squarefreeMonicPolysOfNatDegree_of_two_le hn, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub Finite.card_pos, Nat.cast_one,
      show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    change q ^ (n - 1) * (q - 1) = q ^ (n - 1) * q * (1 - q⁻¹); field_simp [hq0]
  rw [han_lhs, ← hcard_n] at han; linarith

private lemma abs_coeff_prod_stridePow_le {Fq : Type*} [Field Fq] (T : Finset Fq[X]) :
    let G := ∏ P ∈ T, stridePowSeries P.natDegree (-1)
    let B := ∏ P ∈ T, stridePowSeries P.natDegree 1
    ∀ k : ℕ, 0 ≤ PowerSeries.coeff k B ∧ |PowerSeries.coeff k G| ≤ PowerSeries.coeff k B := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro G B k; simp only [G, B, Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | @insert P s hPs ih =>
    intro G B k
    rw [show G = stridePowSeries P.natDegree (-1) * ∏ Q ∈ s, stridePowSeries Q.natDegree (-1) from
      Finset.prod_insert hPs, show B = stridePowSeries P.natDegree 1 *
      ∏ Q ∈ s, stridePowSeries Q.natDegree 1 from Finset.prod_insert hPs,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hnn : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i (stridePowSeries P.natDegree 1) := fun i ↦ by
      rw [stridePowSeries, PowerSeries.coeff_mk]; split_ifs <;> simp
    have habs : ∀ i : ℕ, |PowerSeries.coeff i (stridePowSeries P.natDegree (-1))| ≤
        PowerSeries.coeff i (stridePowSeries P.natDegree 1) := fun i ↦ by
      rw [stridePowSeries, stridePowSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs <;> simp
    refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hnn x.1) (ih x.2).1,
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)⟩
    rw [abs_mul]; exact mul_le_mul (habs x.1) (ih x.2).2 (abs_nonneg _) (hnn x.1)

private lemma summable_tsum_prod_powerSeries {ι : Type*} (S : Finset ι)
    (U : ι → PowerSeries ℝ) (val : ι → ℝ) {r : ℝ}
    (hU_norm : ∀ x ∈ S, Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k (U x) * r ^ k‖))
    (hU_tsum : ∀ x ∈ S, ∑' k : ℕ, PowerSeries.coeff k (U x) * r ^ k = val x) :
    Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k (∏ x ∈ S, U x) * r ^ k‖) ∧
      ∑' k : ℕ, PowerSeries.coeff k (∏ x ∈ S, U x) * r ^ k = ∏ x ∈ S, val x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hfun : (fun k : ℕ ↦ PowerSeries.coeff k (1 : PowerSeries ℝ) * r ^ k) =
        fun k ↦ if k = 0 then (1 : ℝ) else 0 := by ext k; rcases k with _ | m <;> simp
    have hnorm : (fun k : ℕ ↦ ‖PowerSeries.coeff k (1 : PowerSeries ℝ) * r ^ k‖) =
        fun k ↦ if k = 0 then (1 : ℝ) else 0 := by ext k; rcases k with _ | m <;> simp
    rw [Finset.prod_empty, Finset.prod_empty]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_, by rw [hfun]; simp⟩
    have hk0 : k ≠ 0 := by simpa using hk
    change (fun k ↦ ‖PowerSeries.coeff k (1 : PowerSeries ℝ) * r ^ k‖) k = 0; rw [hnorm]; simp [hk0]
  | @insert a s has ih =>
    obtain ⟨hs_norm, hs_tsum⟩ := ih (fun x hx ↦ hU_norm x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hU_tsum x (Finset.mem_insert_of_mem hx))
    have ha_norm := hU_norm a (Finset.mem_insert_self a s)
    let f : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (U a) * r ^ k
    let g : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (∏ x ∈ s, U x) * r ^ k
    have hanti : (fun k ↦ PowerSeries.coeff k (∏ x ∈ insert a s, U x) * r ^ k) =
        fun k ↦ ∑ kl ∈ Finset.antidiagonal k, f kl.1 * g kl.2 := by
      ext k; rw [Finset.prod_insert has, PowerSeries.coeff_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun kl hkl ↦ by
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; dsimp [f, g]; ring
    rw [congrArg (fun φ k ↦ ‖φ k‖) hanti, hanti, Finset.prod_insert has,
      ← hU_tsum a (Finset.mem_insert_self a s), ← hs_tsum]
    exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hs_norm,
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hs_norm).symm⟩

private lemma summable_and_tsum_stridePow {d : ℕ} (hd : 1 ≤ d) {c r : ℝ}
    (hc : |c| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k (stridePowSeries d c) * r ^ k‖) ∧
      ∑' k : ℕ, PowerSeries.coeff k (stridePowSeries d c) * r ^ k = (1 - c * r ^ d)⁻¹ := by
  let g : ℕ → ℕ := fun m ↦ m * d
  have hg_inj : Function.Injective g := fun m₁ m₂ heq ↦ Nat.eq_of_mul_eq_mul_right hd heq
  have hcomp : (fun k ↦ PowerSeries.coeff k (stridePowSeries d c) * r ^ k) ∘ g =
      fun m ↦ (c * r ^ d) ^ m := by
    ext m; simp [g, stridePowSeries, PowerSeries.coeff_mk, dvd_mul_left, Nat.mul_div_cancel _ hd,
      mul_pow, pow_mul']
  have hsupp : ∀ k ∉ Set.range g, PowerSeries.coeff k (stridePowSeries d c) * r ^ k = 0 :=
    fun k hk ↦ by
      have hnd : ¬ d ∣ k := fun ⟨m, hm⟩ ↦ hk ⟨m, by dsimp [g]; rw [hm, mul_comm]⟩
      rw [stridePowSeries, PowerSeries.coeff_mk, ite_eq_right hnd, zero_mul]
  have hrd1 : r ^ d < 1 := (pow_le_one₀ hr0 hr1.le).lt_of_ne fun h ↦ by
    have := pow_le_of_le_one hr0 hr1.le (by omega : d ≠ 0); linarith
  have hcr1 : ‖c * r ^ d‖ < 1 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hr0 d)]
    exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 d)).trans_lt (by linarith)
  have hgeom := hasSum_geometric_of_norm_lt_one hcr1; rw [← hcomp] at hgeom
  have hhas := (hg_inj.hasSum_iff hsupp).mp hgeom
  have hcomp_norm : (fun k ↦ ‖PowerSeries.coeff k (stridePowSeries d c) * r ^ k‖) ∘ g =
      fun m ↦ ‖c * r ^ d‖ ^ m := by
    ext m; change ‖PowerSeries.coeff (g m) (stridePowSeries d c) * r ^ g m‖ = ‖c * r ^ d‖ ^ m
    rw [show PowerSeries.coeff (g m) (stridePowSeries d c) * r ^ g m = (c * r ^ d) ^ m from
      congrFun hcomp m, norm_pow]
  have hnorm_has := (hg_inj.hasSum_iff fun k hk ↦ by rw [hsupp k hk, norm_zero]).mp
    (hcomp_norm ▸ hasSum_geometric_of_lt_one (norm_nonneg _) hcr1)
  exact ⟨hnorm_has.summable, hhas.tsum_eq⟩

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
  induction n with | zero => simp | succ k ih => rw [pow_succ', pow_succ', Real.sqrt_mul hx, ih]

/-- **Explicit square-case coprime-filter orthogonality bound**: for `2 ≤ n` and nonzero `h`,
$$|\#\{D \in \mathcal{H}_n : (D, h) = 1\} - |\mathcal{H}_n| \prod_{P \mid h} (1 + |P|^{-1})^{-1}|
  \le \sqrt{|\mathcal{H}_n|} \prod_{P \mid h} (1 - |P|^{-1/2})^{-1}.$$ -/
theorem card_squarefreeMonicPolysOfNatDegree_filter_isCoprime_sub {Fq : Type*} [Field Fq]
    [Finite Fq] {n : ℕ} (hn : 2 ≤ n) {h : Fq[X]} (hh : h ≠ 0)
    [DecidablePred (fun D ↦ IsCoprime D h)] :
    |(((squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ IsCoprime D h)).card : ℝ) -
        ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) *
          ∏ P ∈ monicIrredDivisors h, (1 + (polyNorm P : ℝ)⁻¹)⁻¹| ≤
      Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) *
        ∏ P ∈ monicIrredDivisors h, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  classical
  let T := monicIrredDivisors h
  have hT : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP ↦
    let hm := (mem_monicIrredDivisors hh).mp hP; ⟨hm.1, hm.2.1⟩
  have hcard_eq : ((squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ IsCoprime D h)).card =
      coprimeFilterCount Fq T n := by
    rw [coprimeFilterCount]; congr 2; ext D
    simp only [isCoprime_iff_forall_monicIrredDivisors_not_dvd hh, T]
  set q : ℝ := (Nat.card Fq : ℝ); have hq2 : (2 : ℝ) ≤ q := two_le_card_real Fq
  have hq_pos : 0 < q := by linarith
  have hqinv0 : 0 ≤ q⁻¹ := by positivity
  have hqinv1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set r : ℝ := (Real.sqrt q)⁻¹; have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hr_sq : r ^ 2 = q⁻¹ := by dsimp [r]; rw [inv_pow, Real.sq_sqrt hq_pos.le]
  let G := ∏ P ∈ T, stridePowSeries P.natDegree (-1)
  let B := ∏ P ∈ T, stridePowSeries P.natDegree 1
  let g := fun k ↦ PowerSeries.coeff k G; let b := fun k ↦ PowerSeries.coeff k B
  obtain ⟨hg_norm, hg_tsum⟩ := summable_tsum_prod_powerSeries T
    (fun P ↦ stridePowSeries P.natDegree (-1)) (fun P ↦ (1 - (-1) * (q⁻¹) ^ P.natDegree)⁻¹)
    (fun P hP ↦
      (summable_and_tsum_stridePow (hT P hP).2.natDegree_pos (by norm_num) hqinv0 hqinv1).1)
    (fun P hP ↦
      (summable_and_tsum_stridePow (hT P hP).2.natDegree_pos (by norm_num) hqinv0 hqinv1).2)
  obtain ⟨hb_norm, hb_tsum⟩ := summable_tsum_prod_powerSeries T
    (fun P ↦ stridePowSeries P.natDegree 1) (fun P ↦ (1 - 1 * r ^ P.natDegree)⁻¹)
    (fun P hP ↦ (summable_and_tsum_stridePow (hT P hP).2.natDegree_pos (by norm_num) hr0 hr1).1)
    (fun P hP ↦ (summable_and_tsum_stridePow (hT P hP).2.natDegree_pos (by norm_num) hr0 hr1).2)
  have hb_sum : Summable (fun k : ℕ ↦ b k * r ^ k) := hb_norm.of_norm
  have hg_sum : Summable (fun k : ℕ ↦ g k * (q⁻¹) ^ k) := hg_norm.of_norm
  have hprod_eq1 : ∏ P ∈ T, (1 - (-1) * (q⁻¹) ^ P.natDegree)⁻¹ =
      ∏ P ∈ T, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ := Finset.prod_congr rfl fun P hP ↦ by
    rw [(hT P hP).1.polyNorm, Nat.cast_pow, inv_pow, neg_one_mul, sub_neg_eq_add]
  have hprod_eq2 : ∏ P ∈ T, (1 - 1 * r ^ P.natDegree)⁻¹ =
      ∏ P ∈ T, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := Finset.prod_congr rfl fun P hP ↦ by
    rw [one_mul, (hT P hP).1.polyNorm, Nat.cast_pow]; congr 2; dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_neg hq_pos.le,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have hsplit_tail : ∏ P ∈ T, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ -
      ∑ k ∈ Finset.range (n + 1), g k * (q⁻¹) ^ k =
      ∑' j : ℕ, g (j + (n + 1)) * (q⁻¹) ^ (j + (n + 1)) := by
    rw [← hprod_eq1, ← hg_tsum, ← hg_sum.sum_add_tsum_nat_add (n + 1)]; ring
  have hrec := coprimeFilterCount_rec_formula (Fq := Fq) T hT hn
  dsimp only at hrec; set Hn : ℝ := ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ)
  have hdiff_eq : (coprimeFilterCount Fq T n : ℝ) - Hn * ∏ P ∈ T, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ =
      (g (n - 1) + q⁻¹ * g n) - Hn * ∑' j : ℕ, g (j + (n + 1)) * (q⁻¹) ^ (j + (n + 1)) := by
    rw [← hsplit_tail]; linear_combination hrec
  have hHn_eq : Hn = q ^ (n - 1) * (q - 1) := by
    dsimp [Hn]; rw [card_squarefreeMonicPolysOfNatDegree_of_two_le hn, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub Finite.card_pos, Nat.cast_one]
  have hHn_nn : 0 ≤ Hn := by positivity
  have h1_coef : (Real.sqrt q) ^ (n - 1) ≤ Real.sqrt Hn := by
    rw [sqrt_pow_eq hq_pos.le]
    exact Real.sqrt_le_sqrt (hHn_eq ▸ le_mul_of_one_le_right (pow_nonneg hq_pos.le _) (by linarith))
  have h2_coef : q⁻¹ * (Real.sqrt q) ^ n ≤ Real.sqrt Hn := by
    rw [← Real.sqrt_sq (mul_nonneg hqinv0 (pow_nonneg (Real.sqrt_nonneg q) n))]
    refine Real.sqrt_le_sqrt ?_
    have hqn : q ^ n = q ^ 2 * q ^ (n - 2) := by rw [← pow_add, Nat.add_sub_cancel' hn]
    have hqn1 : q ^ (n - 1) = q ^ (n - 2) * q := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hq_pos.le, hqn, hHn_eq,
      hqn1, show (q ^ 2)⁻¹ * (q ^ 2 * q ^ (n - 2)) = q ^ (n - 2) by field_simp [hq_pos.ne']]
    calc q ^ (n - 2) = q ^ (n - 2) * 1 := (mul_one _).symm
      _ ≤ q ^ (n - 2) * (q * (q - 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hq_pos.le _)
      _ = q ^ (n - 2) * q * (q - 1) := by ring
  have h3_coef : Hn * r ^ (n + 1) ≤ Real.sqrt Hn := by
    rw [← Real.sqrt_sq (mul_nonneg hHn_nn (pow_nonneg hr0 (n + 1)))]; refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, hr_sq, inv_pow, sq]
    have hden : Hn * (q ^ (n + 1))⁻¹ ≤ 1 := by
      rw [hHn_eq, show q ^ (n + 1) = q ^ (n - 1) * q ^ 2 by rw [← pow_add]; congr 1; omega,
        ← div_eq_mul_inv, div_le_one (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_pos hq_pos _).le
    calc Hn * Hn * (q ^ (n + 1))⁻¹ = Hn * (Hn * (q ^ (n + 1))⁻¹) := by ring
      _ ≤ Hn * 1 := mul_le_mul_of_nonneg_left hden hHn_nn
      _ = Hn := mul_one Hn
  have hgb := abs_coeff_prod_stridePow_le T
  have hmul_r_eq : ∀ k : ℕ, r ^ k * (Real.sqrt q) ^ k = 1 := fun k ↦ by
    dsimp [r]; rw [← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne', one_pow]
  have hterm1 : |g (n - 1)| ≤ Real.sqrt Hn * (b (n - 1) * r ^ (n - 1)) := by
    rw [show |g (n - 1)| = (Real.sqrt q) ^ (n - 1) * (|g (n - 1)| * r ^ (n - 1)) by
      linear_combination |g (n - 1)| * (hmul_r_eq (n - 1)).symm]
    exact mul_le_mul h1_coef (mul_le_mul_of_nonneg_right (hgb (n - 1)).2 (pow_nonneg hr0 _))
      (by positivity) (Real.sqrt_nonneg Hn)
  have hterm2 : |q⁻¹ * g n| ≤ Real.sqrt Hn * (b n * r ^ n) := by
    rw [abs_mul, abs_of_nonneg hqinv0,
      show q⁻¹ * |g n| = (q⁻¹ * (Real.sqrt q) ^ n) * (|g n| * r ^ n) by
        linear_combination q⁻¹ * |g n| * (hmul_r_eq n).symm]
    exact mul_le_mul h2_coef (mul_le_mul_of_nonneg_right (hgb n).2 (pow_nonneg hr0 _))
      (by positivity) (Real.sqrt_nonneg Hn)
  have htail_sum : Summable (fun j : ℕ ↦ b (j + (n + 1)) * r ^ (j + (n + 1))) :=
    (summable_nat_add_iff (n + 1)).mpr hb_sum
  have hterm3 : |Hn * ∑' j : ℕ, g (j + (n + 1)) * (q⁻¹) ^ (j + (n + 1))| ≤
      Real.sqrt Hn * ∑' j : ℕ, b (j + (n + 1)) * r ^ (j + (n + 1)) := by
    rw [abs_mul, abs_of_nonneg hHn_nn]
    have hg_shift := (summable_nat_add_iff (n + 1)).mpr hg_norm
    have hle_j : ∀ j : ℕ, ‖g (j + (n + 1)) * (q⁻¹) ^ (j + (n + 1))‖ ≤
        r ^ (n + 1) * (b (j + (n + 1)) * r ^ (j + (n + 1))) := fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hqinv0 _),
        show (q⁻¹) ^ (j + (n + 1)) = r ^ (j + (n + 1)) * r ^ (j + (n + 1)) by
          rw [← mul_pow, ← sq, hr_sq]]
      have hr_le : r ^ (j + (n + 1)) ≤ r ^ (n + 1) := pow_le_pow_of_le_one hr0 hr1.le (by omega)
      calc |g (j + (n + 1))| * (r ^ (j + (n + 1)) * r ^ (j + (n + 1)))
          ≤ b (j + (n + 1)) * (r ^ (n + 1) * r ^ (j + (n + 1))) := mul_le_mul (hgb _).2
            (mul_le_mul_of_nonneg_right hr_le (pow_nonneg hr0 _)) (by positivity) (hgb _).1
        _ = r ^ (n + 1) * (b (j + (n + 1)) * r ^ (j + (n + 1))) := by ring
    have htsum := (norm_tsum_le_tsum_norm hg_shift).trans
      (hg_shift.tsum_le_tsum hle_j (htail_sum.mul_left _))
    rw [tsum_mul_left, Real.norm_eq_abs] at htsum
    exact (mul_le_mul_of_nonneg_left htsum hHn_nn).trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3_coef
        (tsum_nonneg fun j ↦ mul_nonneg (hgb _).1 (pow_nonneg hr0 _))
  have hsub_sum : b (n - 1) * r ^ (n - 1) + b n * r ^ n ≤
      ∑ k ∈ Finset.range (n + 1), b k * r ^ k := by
    have hsub : {n - 1, n} ⊆ Finset.range (n + 1) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢; omega
    rw [← Finset.sum_pair (f := fun k ↦ b k * r ^ k) (by omega : n - 1 ≠ n)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ ↦ mul_nonneg (hgb k).1 (pow_nonneg hr0 k)
  rw [hcard_eq, hdiff_eq]
  calc |(g (n - 1) + q⁻¹ * g n) - Hn * ∑' j : ℕ, g (j + (n + 1)) * (q⁻¹) ^ (j + (n + 1))|
      ≤ |g (n - 1)| + |q⁻¹ * g n| + |Hn * ∑' j : ℕ, g (j + (n + 1)) * (q⁻¹) ^ (j + (n + 1))| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Real.sqrt Hn * ((b (n - 1) * r ^ (n - 1) + b n * r ^ n) +
          ∑' j : ℕ, b (j + (n + 1)) * r ^ (j + (n + 1))) := by linarith
    _ ≤ Real.sqrt Hn * ((∑ k ∈ Finset.range (n + 1), b k * r ^ k) +
          ∑' j : ℕ, b (j + (n + 1)) * r ^ (j + (n + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsub_sum le_rfl) (Real.sqrt_nonneg Hn)
    _ = Real.sqrt Hn * ∏ P ∈ T, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        rw [hb_sum.sum_add_tsum_nat_add (n + 1), hb_tsum, hprod_eq2]

/-- Evaluation of `quadDirichletChar D` on a square polynomial `f` (`¬ 2 ∣ Nat.card Fq`, `D ≠ 0`):
it equals `1` if `IsCoprime D f` and `0` otherwise. -/
theorem quadDirichletChar_eval_of_isSquare {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {D f : Fq[X]} (hD : D ≠ 0) (hf : IsSquare f) :
    dirichletEval (quadDirichletChar D) f =
      let _ := Classical.propDecidable (IsCoprime D f); if IsCoprime D f then 1 else 0 := by
  classical
  obtain ⟨h, rfl⟩ := hf; rw [← sq, dirichletEval_pow, quadDirichletChar_eval hq hD h]
  have hd2 : 2 ∣ Nat.card Fq - 1 := by
    have := Finite.one_lt_card (α := Fq)
    have := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq); omega
  obtain ⟨hD₀m, hass⟩ := associated_monicNormalize hD
  have hcop_iff : IsCoprime D (h ^ 2) ↔ IsCoprime h (C D.leadingCoeff⁻¹ * D) := by
    rw [isCoprime_comm, IsCoprime.pow_left_iff (by norm_num : 0 < 2),
      ← isRelPrime_iff_isCoprime, ← isRelPrime_iff_isCoprime]
    simp only [IsRelPrime]; exact ⟨fun H _ hd1 hd2' ↦ H hd1 (hd2'.trans hass.symm.dvd),
      fun H _ hd1 hd2' ↦ H hd1 (hd2'.trans hass.dvd)⟩
  by_cases hcop : IsCoprime D (h ^ 2)
  · rw [ite_eq_left hcop, ite_eq_right ((powerResidueSym_ne_zero_iff hd2 hD₀m h).mpr
      (hcop_iff.mp hcop))]; split_ifs <;> norm_num
  · rw [ite_eq_right hcop, ite_eq_left ((powerResidueSym_eq_zero_iff hd2 hD₀m h).mpr
      (mt hcop_iff.mpr hcop))]; norm_num

/-- **Sharp explicit square-case orthogonality bound** (with constant `1`):
for `¬ 2 ∣ Nat.card Fq`, `2 ≤ n`, and monic square `f : Fq[X]`,
$$\left\|\sum_{D \in \mathcal{H}_n} \chi_D(f) -
  |\mathcal{H}_n| \prod_{P \mid f} (1 + |P|^{-1})^{-1}\right\|
  \le \sqrt{|\mathcal{H}_n|} \prod_{P \mid f} (1 - |P|^{-1/2})^{-1}.$$ -/
theorem sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_isSquare_le_sharp
    {Fq : Type*} [Field Fq] [Finite Fq] (hq : ¬ 2 ∣ Nat.card Fq) {n : ℕ} (hn : 2 ≤ n)
    {f : Fq[X]} (hf : f.Monic) (hsq : IsSquare f) :
    ‖(∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f) -
        ((squarefreeMonicPolysOfNatDegree Fq n).card : ℂ) *
          ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹‖ ≤
      Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) *
        ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  classical
  have hsum_eq :
      ∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f =
        (((squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ IsCoprime D f)).card : ℂ) := by
    rw [Finset.sum_congr rfl (fun D hD ↦ by
      simpa using quadDirichletChar_eval_of_isSquare hq
        ((mem_squarefreeMonicPolysOfNatDegree n).mp hD).1.ne_zero hsq), Finset.sum_boole]
  have hreal_lhs :
      (∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f) -
          ((squarefreeMonicPolysOfNatDegree Fq n).card : ℂ) *
            ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹ =
        (((((squarefreeMonicPolysOfNatDegree Fq n).filter (fun D ↦ IsCoprime D f)).card : ℝ) -
          ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) *
            ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) := by
    rw [hsum_eq]; push_cast; rfl
  rw [hreal_lhs, Complex.norm_real, Real.norm_eq_abs]
  exact card_squarefreeMonicPolysOfNatDegree_filter_isCoprime_sub hn hf.ne_zero

/-- **Explicit square-case ensemble orthogonality estimate**: for `¬ 2 ∣ Nat.card Fq`, `2 ≤ n`,
and monic square `f : Fq[X]`,
$$\left\|\sum_{D \in \mathcal{H}_n} \chi_D(f) -
  |\mathcal{H}_n| \prod_{P \mid f} (1 + |P|^{-1})^{-1}\right\|
  \le \sqrt{|\mathcal{H}_n|} \cdot 2 \prod_{P \mid f} (1 - |P|^{-1/2})^{-1}.$$ -/
theorem sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_isSquare_le
    {Fq : Type*} [Field Fq] [Finite Fq] (hq : ¬ 2 ∣ Nat.card Fq) {n : ℕ} (hn : 2 ≤ n)
    {f : Fq[X]} (hf : f.Monic) (hsq : IsSquare f) :
    ‖(∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f) -
        ((squarefreeMonicPolysOfNatDegree Fq n).card : ℂ) *
          ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹‖ ≤
      (Real.sqrt (squarefreeMonicPolysOfNatDegree Fq n).card) * (2 : ℝ) *
        ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have hprod_nn : 0 ≤ ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    Finset.prod_nonneg fun P hP ↦ inv_nonneg.mpr <| by
      have hP2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
        exact_mod_cast two_le_polyNorm_of_natDegree_pos
          ((mem_monicIrredDivisors hf.ne_zero).mp hP).2.1.natDegree_pos
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ polyNorm P)
        (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)]
  have hnn : 0 ≤ Real.sqrt (squarefreeMonicPolysOfNatDegree Fq n).card *
      ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) hprod_nn
  calc ‖_‖ ≤ _ :=
      sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_isSquare_le_sharp hq hn hf hsq
    _ ≤ 2 * (Real.sqrt (squarefreeMonicPolysOfNatDegree Fq n).card *
        ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) := by linarith
    _ = _ := by ring

/-- **Fixed-$f$ square-case orthogonality asymptotic**:
for `¬ 2 ∣ Nat.card Fq` and a monic square `f : Fq[X]`,
$$\sum_{D \in \mathcal{H}_n} \chi_D(f) -
  |\mathcal{H}_n| \prod_{P \mid f} \left(1 + |P|^{-1}\right)^{-1}
  = O\!\left(\sqrt{|\mathcal{H}_n|}\right)$$
as $n \to \infty$. -/
theorem isBigO_sum_quadDirichletChar_of_isSquare {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {f : Fq[X]} (hf : f.Monic) (hsq : IsSquare f) :
    (fun n : ℕ ↦
        (∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f) -
          ((squarefreeMonicPolysOfNatDegree Fq n).card : ℂ) *
            ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) =O[atTop]
      (fun n ↦ Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card)) := by
  let C : ℝ := 2 * ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  refine IsBigO.of_bound C ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖_‖ ≤ Real.sqrt (squarefreeMonicPolysOfNatDegree Fq n).card * (2 : ℝ) *
        ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_isSquare_le hq hn hf hsq
    _ = C * Real.sqrt (squarefreeMonicPolysOfNatDegree Fq n).card := by dsimp [C]; ring

end OrthogonalitySquare

/-! ### 5. Ensemble Orthogonality: Non-Square Case -/

section OrthogonalityNonSquare

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_eq_conv
    (hq : Nat.card Fq % 4 = 1) {f : Fq[X]} (hf : f.Monic) (n : ℕ) :
    ∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ C ∈ monicPolysOfNatDegree Fq k,
          monicPolyMoebius C * dirichletEval (quadDirichletChar f) C ^ 2) *
        dirichletLCoeff (quadDirichletChar f) (n - 2 * k) := by
  classical
  have hcomm : ∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f =
      ∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar f) D :=
    Finset.sum_congr rfl fun D hD ↦
      quadDirichletChar_eval_comm hq ((mem_squarefreeMonicPolysOfNatDegree n).mp hD).1 hf
  rw [hcomm, squarefreeMonicPolysOfNatDegree_def, Finset.sum_filter]
  have hsieve : (∑ D ∈ monicPolysOfNatDegree Fq n,
        if Squarefree D then dirichletEval (quadDirichletChar f) D else 0) =
      ∑ D ∈ monicPolysOfNatDegree Fq n, ∑ C ∈ (monicDivisors D).filter (fun C ↦ C ^ 2 ∣ D),
        monicPolyMoebius C * dirichletEval (quadDirichletChar f) D :=
    Finset.sum_congr rfl fun D hD ↦ by
      rw [← Finset.sum_mul, sum_monicDivisors_sq_dvd_monicPolyMoebius
        ((mem_monicPolysOfNatDegree n).mp hD).1]; split_ifs <;> simp
  rw [hsieve, Finset.sum_sigma']
  have hsplit : (∑ k ∈ Finset.range (n / 2 + 1), (∑ C ∈ monicPolysOfNatDegree Fq k,
          monicPolyMoebius C * dirichletEval (quadDirichletChar f) C ^ 2) *
        dirichletLCoeff (quadDirichletChar f) (n - 2 * k)) =
      ∑ p ∈ (Finset.range (n / 2 + 1)).sigma (fun k ↦
          monicPolysOfNatDegree Fq k ×ˢ monicPolysOfNatDegree Fq (n - 2 * k)),
        monicPolyMoebius p.2.1 * dirichletEval (quadDirichletChar f) (p.2.1 ^ 2 * p.2.2) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [dirichletLCoeff_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [dirichletEval_mul, dirichletEval_pow]; ring
  rw [hsplit]
  refine (Finset.sum_bij (fun p _ ↦ (⟨p.2.1 ^ 2 * p.2.2, p.2.1⟩ : Sigma fun _ : Fq[X] ↦ Fq[X]))
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨k, C, M⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_monicPolysOfNatDegree,
      Finset.mem_filter, mem_monicDivisors_iff] at hp ⊢
    obtain ⟨hk, ⟨hCm, hCdeg⟩, ⟨hMm, hMdeg⟩⟩ := hp
    have hDm : (C ^ 2 * M).Monic := (hCm.pow 2).mul hMm
    exact ⟨⟨hDm, by rw [(hCm.pow 2).natDegree_mul hMm, hCm.natDegree_pow, hCdeg, hMdeg]; omega⟩,
      ⟨⟨hDm.ne_zero, hCm, (dvd_pow_self C two_ne_zero).trans (dvd_mul_right _ _)⟩,
        dvd_mul_right _ _⟩⟩
  · rintro ⟨k₁, C₁, M₁⟩ hp₁ ⟨k₂, C₂, M₂⟩ hp₂ heq
    obtain ⟨hmul, rfl⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
    simp only [Finset.mem_sigma, Finset.mem_product, mem_monicPolysOfNatDegree] at hp₁ hp₂
    obtain rfl : k₁ = k₂ := hp₁.2.1.2.symm.trans hp₂.2.1.2
    obtain rfl : M₁ = M₂ := mul_left_cancel₀ (pow_ne_zero 2 hp₁.2.1.1.ne_zero) hmul; rfl
  · rintro ⟨D, C⟩ hDC
    simp only [Finset.mem_sigma, mem_monicPolysOfNatDegree, Finset.mem_filter,
      mem_monicDivisors_iff] at hDC
    obtain ⟨⟨hDm, hDdeg⟩, ⟨_, hCm, _⟩, ⟨M, hDM⟩⟩ := hDC
    have hMm : M.Monic := by
      have hlc := congrArg leadingCoeff hDM
      rw [hDm.leadingCoeff, leadingCoeff_mul, (hCm.pow 2).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hdeg_add : 2 * C.natDegree + M.natDegree = n := by
      rw [← hCm.natDegree_pow, ← (hCm.pow 2).natDegree_mul hMm, ← hDM, hDdeg]
    refine ⟨⟨C.natDegree, C, M⟩, ?_, by ext <;> simp [hDM]⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_monicPolysOfNatDegree]
    exact ⟨by omega, ⟨hCm, trivial⟩, ⟨hMm, by omega⟩⟩
  · rintro ⟨k, C, M⟩ _; rfl

private lemma dirichletEval_quadDirichletChar_mul_sq (hq : ¬ 2 ∣ Nat.card Fq)
    {h f₀ M : Fq[X]} (hh : h.Monic) (hf₀ : f₀.Monic) :
    dirichletEval (quadDirichletChar (h ^ 2 * f₀)) M =
      let _ := Classical.propDecidable (IsCoprime M h)
      if IsCoprime M h then dirichletEval (quadDirichletChar f₀) M else 0 := by
  classical
  have hd2 : 2 ∣ Nat.card Fq - 1 := by
    have := Finite.one_lt_card (α := Fq)
    have := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq); omega
  rw [quadDirichletChar_eval_of_monic hq ((hh.pow 2).mul hf₀) M,
    quadDirichletChar_eval_of_monic hq hf₀ M, powerResidueSym_mul_right 2 (hh.pow 2) hf₀ M,
    powerResidueSym_pow_right 2 hh M 2]
  by_cases hcop : IsCoprime M h
  · rw [ite_eq_left hcop, powerResidueSym_pow_eq_one hd2 hh hcop, one_mul]
  · rw [ite_eq_right hcop, (powerResidueSym_eq_zero_iff hd2 hh M).mpr hcop,
      zero_pow two_ne_zero, zero_mul, ite_eq_left rfl]

private lemma dirichletLSeries_quadDirichletChar_sq_mul (hq : ¬ 2 ∣ Nat.card Fq)
    {h f₀ : Fq[X]} (hh : h.Monic) (hf₀ : f₀.Monic) :
    dirichletLSeries (quadDirichletChar (h ^ 2 * f₀)) =
      (∏ P ∈ monicIrredDivisors h,
        (1 - PowerSeries.C (dirichletEval (quadDirichletChar f₀) P) *
          PowerSeries.X ^ P.natDegree)) *
        dirichletLSeries (quadDirichletChar f₀) := by
  classical
  let χ₀ := quadDirichletChar f₀
  let ser (S : Finset Fq[X]) : PowerSeries ℂ := PowerSeries.mk fun m ↦
    ∑ M ∈ (monicPolysOfNatDegree Fq m).filter (fun M ↦ ∀ P ∈ S, ¬ P ∣ M), dirichletEval χ₀ M
  have hser_empty : ser ∅ = dirichletLSeries χ₀ := by ext m; simp [ser, dirichletLCoeff_def]
  have hser_full :
      ser (monicIrredDivisors h) = dirichletLSeries (quadDirichletChar (h ^ 2 * f₀)) := by
    ext m; rw [coeff_dirichletLSeries, dirichletLCoeff_def]; simp only [ser, PowerSeries.coeff_mk]
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hcop_iff := isCoprime_iff_forall_monicIrredDivisors_not_dvd (D := M) hh.ne_zero
    rw [dirichletEval_quadDirichletChar_mul_sq hq hh hf₀]
    by_cases hcond : IsCoprime M h
    · rw [ite_eq_left (hcop_iff.mp hcond), ite_eq_left hcond]
    · rw [ite_eq_right (mt hcop_iff.mpr hcond), ite_eq_right hcond]
  have hser_step : ∀ (S : Finset Fq[X]) (P : Fq[X]),
      (∀ Q ∈ S, Q.Monic ∧ Irreducible Q) → P.Monic → Irreducible P → P ∉ S →
      ser (insert P S) =
        (1 - PowerSeries.C (dirichletEval χ₀ P) * PowerSeries.X ^ P.natDegree) * ser S := by
    intro S P hS hPm hPi hPS; ext m
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    simp only [ser, PowerSeries.coeff_mk]
    let A := (monicPolysOfNatDegree Fq m).filter (fun M ↦ ∀ Q ∈ S, ¬ Q ∣ M)
    have hsplit : ∑ M ∈ A, dirichletEval χ₀ M =
        (∑ M ∈ A.filter (fun M ↦ ¬ P ∣ M), dirichletEval χ₀ M) +
          ∑ M ∈ A.filter (fun M ↦ P ∣ M), dirichletEval χ₀ M := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun M ↦ ¬ P ∣ M) (fun M ↦ dirichletEval χ₀ M)]
      congr 2; ext M; simp
    have hleft : A.filter (fun M ↦ ¬ P ∣ M) =
        (monicPolysOfNatDegree Fq m).filter (fun M ↦ ∀ Q ∈ insert P S, ¬ Q ∣ M) := by
      ext M; simp only [A, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
    have hright : ∑ M ∈ A.filter (fun M ↦ P ∣ M), dirichletEval χ₀ M =
        dirichletEval χ₀ P * PowerSeries.coeff m (PowerSeries.X ^ P.natDegree * ser S) := by
      by_cases hm : P.natDegree ≤ m
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm
        rw [hr, PowerSeries.coeff_X_pow_mul]; simp only [ser, PowerSeries.coeff_mk]
        rw [Finset.mul_sum]
        refine (Finset.sum_bij (fun M' _ ↦ P * M') ?_ ?_ ?_
          (fun M' _ ↦ (dirichletEval_mul _ _ _).symm)).symm
        · intro M' hM'; rw [Finset.mem_filter, mem_monicPolysOfNatDegree] at hM'
          obtain ⟨⟨hM'm, hM'deg⟩, hfor⟩ := hM'
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_monicPolysOfNatDegree _).mpr
            ⟨hPm.mul hM'm, by rw [hPm.natDegree_mul hM'm, hM'deg]; omega⟩, fun Q hQS hdvd ↦ ?_⟩,
            dvd_mul_right P M'⟩
          obtain ⟨hQm, hQi⟩ := hS Q hQS
          exact (hQi.prime.dvd_or_dvd hdvd).elim
            (fun hQP ↦ hPS
              (eq_of_monic_of_associated hQm hPm (hQi.associated_of_dvd hPi hQP) ▸ hQS))
            (hfor Q hQS)
        · intro M₁ _ M₂ _ heq; exact mul_left_cancel₀ hPm.ne_zero heq
        · intro M hM; rw [Finset.mem_filter, Finset.mem_filter, mem_monicPolysOfNatDegree] at hM
          obtain ⟨⟨⟨hMm, hMdeg⟩, hfor⟩, ⟨M', rfl⟩⟩ := hM
          have hM'm : M'.Monic := by
            have h := hMm.leadingCoeff; rwa [leadingCoeff_mul, hPm.leadingCoeff, one_mul] at h
          refine ⟨M', Finset.mem_filter.mpr ⟨(mem_monicPolysOfNatDegree _).mpr
            ⟨hM'm, by have := hPm.natDegree_mul hM'm; omega⟩,
            fun Q hQ hdvd ↦ hfor Q hQ (dvd_mul_of_dvd_right hdvd P)⟩, rfl⟩
      · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hm, mul_zero]
        refine Finset.sum_eq_zero fun M hM ↦ ?_
        rw [Finset.mem_filter, Finset.mem_filter, mem_monicPolysOfNatDegree] at hM
        exact absurd (hM.1.1.2 ▸ natDegree_le_of_dvd hM.2 hM.1.1.1.ne_zero) hm
    rw [← hleft, hsplit, hright]; ring
  have hgen : ∀ S : Finset Fq[X], (∀ P ∈ S, P.Monic ∧ Irreducible P) →
      ser S = (∏ P ∈ S, (1 - PowerSeries.C (dirichletEval χ₀ P) * PowerSeries.X ^ P.natDegree)) *
        dirichletLSeries χ₀ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _; simp [hser_empty]
    | @insert P s hPs ih =>
      intro hS; obtain ⟨hPm, hPi⟩ := hS P (Finset.mem_insert_self P s)
      have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)
      rw [Finset.prod_insert hPs, mul_assoc, ← ih hs, hser_step s P hs hPm hPi hPs]
  rw [← hser_full]; exact hgen (monicIrredDivisors h) fun P hP ↦
    let hm := (mem_monicIrredDivisors hh.ne_zero).mp hP; ⟨hm.1, hm.2.1⟩

private noncomputable def weightedPolyNorm (P : Polynomial ℂ) (r : ℝ) : ℝ :=
  ∑ k ∈ P.support, ‖P.coeff k‖ * r ^ k

private lemma weightedPolyNorm_eq_sum_range (P : Polynomial ℂ) (r : ℝ) {N : ℕ}
    (hN : ∀ k : ℕ, N ≤ k → P.coeff k = 0) :
    weightedPolyNorm P r = ∑ k ∈ Finset.range N, ‖P.coeff k‖ * r ^ k := by
  rw [weightedPolyNorm]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
    by_contra hle; push Not at hle; exact (mem_support_iff.mp hk) (hN k hle))) fun k _ hk ↦ ?_
  rw [mem_support_iff, not_not] at hk; rw [hk, norm_zero, zero_mul]

private lemma weightedPolyNorm_nonneg (P : Polynomial ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ weightedPolyNorm P r :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

private lemma weightedPolyNorm_one (r : ℝ) : weightedPolyNorm (1 : Polynomial ℂ) r = 1 := by
  rw [weightedPolyNorm_eq_sum_range (1 : Polynomial ℂ) r (N := 1)
    (fun k hk ↦ by rw [coeff_one, ite_eq_right (by omega)])]; simp

private lemma weightedPolyNorm_mul_le (P Q : Polynomial ℂ) {r : ℝ} (hr : 0 ≤ r) :
    weightedPolyNorm (P * Q) r ≤ weightedPolyNorm P r * weightedPolyNorm Q r := by
  let N := P.natDegree + Q.natDegree + 1
  have hP : ∀ k, N ≤ k → P.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ : ∀ k, N ≤ k → Q.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hPQ : ∀ k, N ≤ k → (P * Q).coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le (p := P) (q := Q)).trans_lt (by omega))
  rw [weightedPolyNorm_eq_sum_range (P * Q) r hPQ, weightedPolyNorm_eq_sum_range P r hP,
    weightedPolyNorm_eq_sum_range Q r hQ]
  have hterm : ∀ k ∈ Finset.range N, ‖(P * Q).coeff k‖ * r ^ k ≤
      ∑ ij ∈ Finset.antidiagonal k, (‖P.coeff ij.1‖ * r ^ ij.1) * (‖Q.coeff ij.2‖ * r ^ ij.2) := by
    intro k _; rw [coeff_mul]
    calc ‖∑ ij ∈ Finset.antidiagonal k, P.coeff ij.1 * Q.coeff ij.2‖ * r ^ k
        ≤ (∑ ij ∈ Finset.antidiagonal k, ‖P.coeff ij.1 * Q.coeff ij.2‖) * r ^ k :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr k)
      _ = ∑ ij ∈ Finset.antidiagonal k, ‖P.coeff ij.1 * Q.coeff ij.2‖ * r ^ k :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ ij ∈ Finset.antidiagonal k,
            (‖P.coeff ij.1‖ * r ^ ij.1) * (‖Q.coeff ij.2‖ * r ^ ij.2) :=
          Finset.sum_le_sum fun ij hij ↦ by
            rw [norm_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]; ring_nf; rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  have himg : (∑ p ∈ (Finset.range N).sigma Finset.antidiagonal,
        (‖P.coeff p.2.1‖ * r ^ p.2.1) * (‖Q.coeff p.2.2‖ * r ^ p.2.2)) =
      ∑ ij ∈ ((Finset.range N).sigma Finset.antidiagonal).image (fun p : (_ : ℕ) × ℕ × ℕ ↦ p.2),
        (‖P.coeff ij.1‖ * r ^ ij.1) * (‖Q.coeff ij.2‖ * r ^ ij.2) := by
    refine (Finset.sum_image
      (f := fun ij : ℕ × ℕ ↦ (‖P.coeff ij.1‖ * r ^ ij.1) * (‖Q.coeff ij.2‖ * r ^ ij.2))
      (g := fun p : (_ : ℕ) × ℕ × ℕ ↦ p.2) fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).symm
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hp₁ hp₂
    rcases p₁ with ⟨k₁, i₁, j₁⟩; rcases p₂ with ⟨k₂, i₂, j₂⟩
    dsimp only at heq hp₁ hp₂; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    obtain rfl : k₁ = k₂ := hp₁.2.symm.trans hp₂.2; rfl
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ij hij ↦ ?_) fun _ _ _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
  obtain ⟨⟨k, i, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hij
  rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hmem
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private lemma weightedPolyNorm_one_sub_C_mul_X_pow (c : ℂ) {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : 0 ≤ r) : weightedPolyNorm (1 - C c * X ^ d) r ≤ 1 + ‖c‖ * r ^ d := by
  have hsupp : (1 - C c * X ^ d).support ⊆ {0, d} := fun k hk ↦ by
    rw [mem_support_iff] at hk; rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne; push Not at hne; exact hk (by simp [coeff_one, hne.1, coeff_X_pow, hne.2])
  rw [weightedPolyNorm]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg hr _)).trans ?_
  rw [Finset.sum_pair (by omega : 0 ≠ d), coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow,
    ite_eq_left rfl, ite_eq_right (by omega : 0 ≠ d), mul_zero, sub_zero, norm_one, pow_zero,
    mul_one, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : d ≠ 0),
    ite_eq_left rfl, zero_sub, mul_one, norm_neg]

private lemma card_monicIrredDivisors_le_natDegree {h : Fq[X]} (hh : h.Monic) :
    (monicIrredDivisors h).card ≤ h.natDegree := by
  classical
  have hdeg := natDegree_le_of_dvd
    (prod_dvd_of_subset_monicIrredDivisors hh.ne_zero (Finset.Subset.refl _)) hh.ne_zero
  rw [natDegree_prod_of_monic _ _ fun P hP ↦ ((mem_monicIrredDivisors hh.ne_zero).mp hP).1] at hdeg
  calc (monicIrredDivisors h).card = ∑ _P ∈ monicIrredDivisors h, 1 := by simp
    _ ≤ ∑ P ∈ monicIrredDivisors h, P.natDegree :=
        Finset.sum_le_sum fun P hP ↦ ((mem_monicIrredDivisors hh.ne_zero).mp hP).2.1.natDegree_pos
    _ ≤ h.natDegree := hdeg

private lemma weightedPolyNorm_multiset_prod_le_two_pow (S : Multiset (Polynomial ℂ)) {r : ℝ}
    (hr : 0 ≤ r) (hS : ∀ P ∈ S, weightedPolyNorm P r ≤ 2) :
    weightedPolyNorm S.prod r ≤ (2 : ℝ) ^ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [weightedPolyNorm_one]
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact (weightedPolyNorm_mul_le _ _ hr).trans (mul_le_mul (hS a (Multiset.mem_cons_self a t))
      (ih fun P hP ↦ hS P (Multiset.mem_cons_of_mem hP))
      (weightedPolyNorm_nonneg _ hr) (by norm_num))

/-- **Explicit non-square ensemble orthogonality estimate**: when `Nat.card Fq % 4 = 1`, for
every monic non-square `f : Fq[X]` and every `n : ℕ`,
$$\left\|\sum_{D \in \mathcal{H}_n} \chi_D(f)\right\| \le
  \sqrt{|\mathcal{H}_n|} \cdot 2^{\deg f}.$$ -/
theorem sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_not_isSquare_le
    (hq : Nat.card Fq % 4 = 1) {f : Fq[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f) (n : ℕ) :
    ‖∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f‖ ≤
      Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) * (2 : ℝ) ^ f.natDegree := by
  classical
  have hq_odd : ¬ 2 ∣ Nat.card Fq := fun hd ↦ by omega
  set q : ℝ := (Nat.card Fq : ℝ); have hq2 : (2 : ℝ) ≤ q := two_le_card_real Fq
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : (1 : ℝ) ≤ q := by linarith
  let h := sqPart f; let f₀ := sqFreePart f
  have hhm : h.Monic := sqPart_monic hf.ne_zero
  have hf₀m : f₀.Monic := sqFreePart_monic hf.ne_zero
  have hf₀_deg : 1 ≤ f₀.natDegree := one_le_natDegree_sqFreePart_of_not_isSquare hf hnsq
  have hdecomp : h ^ 2 * f₀ = f := monic_sq_mul_squarefree_part hf
  have hdeg_f : f.natDegree = 2 * h.natDegree + f₀.natDegree := by
    rw [← hdecomp, (hhm.pow 2).natDegree_mul hf₀m, hhm.natDegree_pow]
  have hf_deg1 : 1 ≤ f.natDegree := by omega
  let χ₀ := quadDirichletChar f₀
  have hχ₀ : χ₀ ≠ 1 :=
    quadDirichletChar_ne_one_of_squarefree hq_odd (squarefree_sqFreePart hf.ne_zero) hf₀_deg
  let E : Polynomial ℂ :=
    ∏ P ∈ monicIrredDivisors h, (1 - C (dirichletEval χ₀ P) * X ^ P.natDegree)
  let Q : Polynomial ℂ := E * dirichletCharLPoly χ₀
  have hQ_ser : dirichletLSeries (quadDirichletChar f) = (Q : PowerSeries ℂ) := by
    rw [← hdecomp, dirichletLSeries_quadDirichletChar_sq_mul hq_odd hhm hf₀m,
      ← coe_dirichletCharLPoly hf₀m.ne_zero hχ₀]
    have hE_coe : (∏ P ∈ monicIrredDivisors h,
        (1 - PowerSeries.C (dirichletEval χ₀ P) * PowerSeries.X ^ P.natDegree)) =
        (E : PowerSeries ℂ) := by
      dsimp [E]; induction monicIrredDivisors h using Finset.induction_on with
      | empty => simp
      | @insert P s hPs ih =>
        rw [Finset.prod_insert hPs, Finset.prod_insert hPs, coe_mul, ih]
        congr 1; simp [coe_sub, coe_mul, coe_C, coe_X, coe_pow]
    rw [hE_coe, coe_mul]
  have hcoeff_eq : ∀ m : ℕ, dirichletLCoeff (quadDirichletChar f) m = Q.coeff m := fun m ↦ by
    rw [← coeff_dirichletLSeries, hQ_ser, coeff_coe]
  set r : ℝ := (Real.sqrt q)⁻¹; have hr0 : 0 ≤ r := by positivity
  have hr_le1 : r ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_ge1)
  have hW_L : weightedPolyNorm (dirichletCharLPoly χ₀) r ≤ (2 : ℝ) ^ (f₀.natDegree - 1) := by
    rw [dirichletCharLPoly_eq_prod_roots hf₀_deg χ₀]
    refine (weightedPolyNorm_multiset_prod_le_two_pow _ hr0 fun U hU ↦ ?_).trans ?_
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hU
      have hα_le : ‖α‖ ≤ Real.sqrt q := by
        rcases norm_root_dirichletLRecipPoly_eq_one_or_sqrt hf₀_deg hχ₀ hα with h1 | hsq
        · rw [h1, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_ge1
        · exact hsq.le
      have hmul : ‖α‖ * r ≤ 1 := by
        calc ‖α‖ * r ≤ Real.sqrt q * r := mul_le_mul_of_nonneg_right hα_le hr0
          _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne'
      have hw1 := weightedPolyNorm_one_sub_C_mul_X_pow α (d := 1) le_rfl hr0
      rw [pow_one] at hw1; linarith
    · rw [Multiset.card_map, (monic_and_natDegree_dirichletLRecipPoly hf₀_deg χ₀).2.2]
      exact pow_le_pow_right₀ (by norm_num) (natDegree_dirichletCharLPoly_le hf₀_deg χ₀)
  have hW_E : weightedPolyNorm E r ≤ (2 : ℝ) ^ h.natDegree := by
    dsimp [E]; rw [Finset.prod_eq_multiset_prod]
    refine (weightedPolyNorm_multiset_prod_le_two_pow _ hr0 fun U hU ↦ ?_).trans ?_
    · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hU
      have hPdeg := ((mem_monicIrredDivisors hhm.ne_zero).mp hP).2.1.natDegree_pos
      have h1 := weightedPolyNorm_one_sub_C_mul_X_pow (dirichletEval χ₀ P) hPdeg hr0
      have hmul := mul_le_mul (norm_dirichletEval_le_one hf₀m.ne_zero χ₀ P)
        (pow_le_one₀ hr0 hr_le1 (n := P.natDegree)) (pow_nonneg hr0 _) zero_le_one
      linarith
    · rw [Multiset.card_map, ← Finset.card_def]
      exact pow_le_pow_right₀ (by norm_num) (card_monicIrredDivisors_le_natDegree hhm)
  have hW_Q : weightedPolyNorm Q r ≤ (2 : ℝ) ^ (f.natDegree - 1) := by
    calc weightedPolyNorm Q r ≤ weightedPolyNorm E r * weightedPolyNorm (dirichletCharLPoly χ₀) r :=
          weightedPolyNorm_mul_le E (dirichletCharLPoly χ₀) hr0
      _ ≤ (2 : ℝ) ^ h.natDegree * (2 : ℝ) ^ (f₀.natDegree - 1) :=
          mul_le_mul hW_E hW_L (weightedPolyNorm_nonneg _ hr0) (by positivity)
      _ ≤ (2 : ℝ) ^ (f.natDegree - 1) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_eq_conv hq hf n]
  have hC_bound : ∀ k : ℕ, ‖∑ C ∈ monicPolysOfNatDegree Fq k,
      monicPolyMoebius C * dirichletEval (quadDirichletChar f) C ^ 2‖ ≤ q ^ k := fun k ↦ by
    calc ‖∑ C ∈ monicPolysOfNatDegree Fq k, _‖
        ≤ ∑ C ∈ monicPolysOfNatDegree Fq k,
            ‖monicPolyMoebius C * dirichletEval (quadDirichletChar f) C ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _C ∈ monicPolysOfNatDegree Fq k, (1 : ℝ) := Finset.sum_le_sum fun C _ ↦ by
          rw [norm_mul, norm_pow]
          exact (mul_le_mul (norm_monicPolyMoebius_le_one C) (pow_le_one₀ (norm_nonneg _)
            (norm_dirichletEval_le_one hf.ne_zero (quadDirichletChar f) C) (n := 2))
            (by positivity) zero_le_one).trans_eq (one_mul 1)
      _ = q ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_monicPolysOfNatDegree, Nat.cast_pow]
  have hpow_split : ∀ k ∈ Finset.range (n / 2 + 1), q ^ k = (Real.sqrt q) ^ n * r ^ (n - 2 * k) :=
    fun k hk ↦ by
      have hk2 : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hmul_r : Real.sqrt q * r = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne'
      calc q ^ k = ((Real.sqrt q) ^ 2) ^ k := by rw [Real.sq_sqrt hq_pos.le]
        _ = (Real.sqrt q) ^ (2 * k) * (Real.sqrt q * r) ^ (n - 2 * k) := by
            rw [hmul_r, one_pow, mul_one, ← pow_mul, mul_comm 2 k]
        _ = (Real.sqrt q) ^ n * r ^ (n - 2 * k) := by
            rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk2]
  have hsum_Q : ∑ k ∈ Finset.range (n / 2 + 1), ‖Q.coeff (n - 2 * k)‖ * r ^ (n - 2 * k) ≤
      weightedPolyNorm Q r := by
    let N := max (Q.natDegree + 1) (n + 1)
    have hQN : Q.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    rw [weightedPolyNorm_eq_sum_range Q r (N := N)
      (fun k hk ↦ coeff_eq_zero_of_natDegree_lt (hQN.trans_le hk))]
    have himg : (∑ k ∈ Finset.range (n / 2 + 1), ‖Q.coeff (n - 2 * k)‖ * r ^ (n - 2 * k)) =
        ∑ m ∈ (Finset.range (n / 2 + 1)).image (fun k ↦ n - 2 * k), ‖Q.coeff m‖ * r ^ m := by
      refine (Finset.sum_image (f := fun m ↦ ‖Q.coeff m‖ * r ^ m)
        (g := fun k ↦ n - 2 * k) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).symm
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂; dsimp only at heq; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦
      mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
  have hsqrt_le :
      (Real.sqrt q) ^ n ≤ 2 * Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp
      · obtain rfl : n = 1 := by omega
        rw [pow_one, card_squarefreeMonicPolysOfNatDegree_one]; linarith [Real.sqrt_nonneg q]
    · rw [sqrt_pow_eq hq_pos.le,
        show 2 * Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) =
          Real.sqrt (4 * ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ)) by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      have hqn : q ^ n = q ^ (n - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [card_squarefreeMonicPolysOfNatDegree_of_two_le hn2, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub Finite.card_pos, Nat.cast_one, hqn]
      calc q ^ (n - 1) * q ≤ q ^ (n - 1) * (4 * (q - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq_pos.le _)
        _ = 4 * (q ^ (n - 1) * (q - 1)) := by ring
  calc ‖∑ k ∈ Finset.range (n / 2 + 1), _‖
      ≤ ∑ k ∈ Finset.range (n / 2 + 1), q ^ k * ‖Q.coeff (n - 2 * k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, hcoeff_eq]; exact mul_le_mul_of_nonneg_right (hC_bound k) (norm_nonneg _))
    _ = (Real.sqrt q) ^ n *
          ∑ k ∈ Finset.range (n / 2 + 1), ‖Q.coeff (n - 2 * k)‖ * r ^ (n - 2 * k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hpow_split k hk]; ring
    _ ≤ (Real.sqrt q) ^ n * weightedPolyNorm Q r :=
        mul_le_mul_of_nonneg_left hsum_Q (pow_nonneg (Real.sqrt_nonneg q) n)
    _ ≤ (2 * Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ)) *
          (2 : ℝ) ^ (f.natDegree - 1) :=
        mul_le_mul hsqrt_le hW_Q (weightedPolyNorm_nonneg _ hr0) (by positivity)
    _ = Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card : ℝ) * (2 : ℝ) ^ f.natDegree := by
        rw [mul_comm 2 (Real.sqrt _), mul_assoc, ← pow_succ', Nat.sub_add_cancel hf_deg1]

/-- **Fixed-$f$ non-square orthogonality asymptotic**:
when `Nat.card Fq % 4 = 1`, for every monic non-square `f : Fq[X]`,
$$\sum_{D \in \mathcal{H}_n} \chi_D(f) = O\!\left(\sqrt{|\mathcal{H}_n|} \cdot 2^{\deg f}\right)$$
as $n \to \infty$ (in particular $O_f(\sqrt{|\mathcal{H}_n|})$). -/
theorem isBigO_sum_quadDirichletChar_of_not_isSquare (hq : Nat.card Fq % 4 = 1) {f : Fq[X]}
    (hf : f.Monic) (hnsq : ¬ IsSquare f) :
    (fun n : ℕ ↦
        ∑ D ∈ squarefreeMonicPolysOfNatDegree Fq n, dirichletEval (quadDirichletChar D) f) =O[atTop]
      (fun n ↦ Real.sqrt ((squarefreeMonicPolysOfNatDegree Fq n).card)) := by
  refine IsBigO.of_bound ((2 : ℝ) ^ f.natDegree) ?_; filter_upwards with n
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_not_isSquare_le hq hf hnsq n

end OrthogonalityNonSquare

/-! ### 6. Positivity at $s = 1$ and Lumley's Extreme-Value Conjecture -/

section ExtremeValues

/-- For every `n : ℕ`, `squarefreeMonicPolysOfNatDegree Fq n` is nonempty. -/
theorem squarefreeMonicPolysOfNatDegree_nonempty (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) :
    (squarefreeMonicPolysOfNatDegree Fq n).Nonempty := by
  refine Finset.card_pos.mp ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [card_squarefreeMonicPolysOfNatDegree_zero]; norm_num
    · rw [show n = 1 by omega, card_squarefreeMonicPolysOfNatDegree_one]; exact Finite.card_pos
  · rw [card_squarefreeMonicPolysOfNatDegree_of_two_le hn]
    have hq2 := Finite.one_lt_card (α := Fq)
    exact Nat.mul_pos (pow_pos Finite.card_pos _) (by omega)

/-- **Realness and strict positivity of $L(1, \chi_D)$**: in odd characteristic, for every
nonconstant squarefree `D : Fq[X]`, `dirichletL (quadDirichletChar D) 1` is strictly positive. -/
theorem re_dirichletL_quadDirichletChar_at_one_pos {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hDs : Squarefree D) (hDdeg : 1 ≤ D.natDegree) :
    (dirichletL (quadDirichletChar D) 1).im = 0 ∧ 0 < (dirichletL (quadDirichletChar D) 1).re := by
  have hD0 : D ≠ 0 := hDs.ne_zero
  have hχ : quadDirichletChar D ≠ 1 := quadDirichletChar_ne_one_of_squarefree hq hDs hDdeg
  let pReal : Polynomial ℝ :=
    ∑ k ∈ Finset.range D.natDegree, monomial k (dirichletLCoeff (quadDirichletChar D) k).re
  have him_coeff : ∀ k : ℕ, (dirichletLCoeff (quadDirichletChar D) k).im = 0 := fun k ↦ by
    rw [dirichletLCoeff_def, Complex.im_sum]; refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [quadDirichletChar_eval hq hD0 g]; split_ifs <;> simp
  have heval_real : ∀ t : ℝ,
      (dirichletCharLPoly (quadDirichletChar D)).eval (t : ℂ) =
        ((pReal.eval t : ℝ) : ℂ) := fun t ↦ by
    rw [dirichletCharLPoly_def, ← coe_evalRingHom, map_sum, ← coe_evalRingHom, map_sum,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_evalRingHom, coe_evalRingHom, eval_monomial, eval_monomial, Complex.ofReal_mul,
      Complex.ofReal_pow]
    congr 1; apply Complex.ext <;> simp [him_coeff k]
  set q : ℝ := (Nat.card Fq : ℝ); have hq2 : (2 : ℝ) ≤ q := two_le_card_real Fq
  have hq_pos : 0 < q := by linarith
  have hL1 : dirichletL (quadDirichletChar D) 1 = ((pReal.eval q⁻¹ : ℝ) : ℂ) := by
    rw [dirichletL_eq_eval hD0 hχ 1]
    change (dirichletCharLPoly (quadDirichletChar D)).eval ((q : ℂ) ^ (-(1 : ℂ))) = _
    rw [Complex.cpow_neg_one, ← Complex.ofReal_inv, heval_real q⁻¹]
  refine ⟨by rw [hL1, Complex.ofReal_im], ?_⟩; rw [hL1, Complex.ofReal_re]
  have hp0 : pReal.eval 0 = 1 := by
    dsimp [pReal]; rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
    · rw [coe_evalRingHom, eval_monomial, pow_zero, mul_one, dirichletLCoeff_zero, Complex.one_re]
    · intro k _ hk; rw [coe_evalRingHom, eval_monomial, zero_pow hk, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr hDdeg) h0
  by_contra hle; push Not at hle
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ q⁻¹)
    pReal.continuous.continuousOn ⟨hle, by linarith⟩
  dsimp only at ht_zero
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1
    fun h0 ↦ by rw [← h0, hp0] at ht_zero; norm_num at ht_zero
  let s : ℝ := -Real.log t / Real.log q; have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogt : Real.log t ≤ -Real.log q := Real.log_inv q ▸ Real.log_le_log ht_pos ht_mem.2
  have hs_ge1 : 1 ≤ s := by dsimp [s]; rw [le_div_iff₀ hlogq, one_mul]; linarith
  have hcpow_s : (q : ℂ) ^ (-(s : ℂ)) = (t : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hq_pos.le, Real.rpow_def_of_pos hq_pos]
    congr 1; rw [show Real.log q * (-s) = Real.log t by dsimp [s]; field_simp [hlogq.ne'],
      Real.exp_log ht_pos]
  have hLs_zero : dirichletL (quadDirichletChar D) (s : ℂ) = 0 := by
    rw [dirichletL_eq_eval hD0 hχ (s : ℂ)]
    change (dirichletCharLPoly (quadDirichletChar D)).eval ((q : ℂ) ^ (-(s : ℂ))) = 0
    rw [hcpow_s, heval_real t, ht_zero, Complex.ofReal_zero]
  exact dirichletL_ne_zero_of_re_gt_half hDdeg hχ (s := (s : ℂ))
    (by rw [Complex.ofReal_re]; linarith) hLs_zero

/-- **Lumley's Extreme Value Conjecture for $L(1, \chi_D)$**:
for finite fields $\mathbb{F}_q$ with $q \equiv 1 \pmod{4}$, there exists $C > 0$ such that for
all sufficiently large degrees $n \ge 2$,
$$\left|\max_{D \in \mathcal{H}_n} L(1, \chi_D) -
    e^{\gamma} (\log_q n + \log_q \log_q n)\right| \le C$$
and
$$\left|\frac{\zeta_{\mathbb{F}_q[X]}(2) e^{-\gamma}}{\min_{D \in \mathcal{H}_n} L(1, \chi_D)} -
    (\log_q n + \log_q \log_q n)\right| \le C.$$ -/
def LumleyExtremeValueConjecture (Fq : Type*) [Field Fq] [Finite Fq] : Prop :=
  Nat.card Fq % 4 = 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ hne : (squarefreeMonicPolysOfNatDegree Fq n).Nonempty,
        let M := (squarefreeMonicPolysOfNatDegree Fq n).sup' hne
          fun D ↦ (dirichletL (quadDirichletChar D) 1).re
        let m := (squarefreeMonicPolysOfNatDegree Fq n).inf' hne
          fun D ↦ (dirichletL (quadDirichletChar D) 1).re
        let L_arg := Real.logb (Nat.card Fq) n +
          Real.logb (Nat.card Fq) (Real.logb (Nat.card Fq) n)
        |M - Real.exp Real.eulerMascheroniConstant * L_arg| ≤ C ∧
          |zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / m - L_arg| ≤ C

/-- Definitional unfolding of `LumleyExtremeValueConjecture`. -/
theorem lumleyExtremeValueConjecture_def (Fq : Type*) [Field Fq] [Finite Fq] :
    LumleyExtremeValueConjecture Fq ↔
      (Nat.card Fq % 4 = 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
          ∃ hne : (squarefreeMonicPolysOfNatDegree Fq n).Nonempty,
            let M := (squarefreeMonicPolysOfNatDegree Fq n).sup' hne
              fun D ↦ (dirichletL (quadDirichletChar D) 1).re
            let m := (squarefreeMonicPolysOfNatDegree Fq n).inf' hne
              fun D ↦ (dirichletL (quadDirichletChar D) 1).re
            let L_arg := Real.logb (Nat.card Fq) n +
              Real.logb (Nat.card Fq) (Real.logb (Nat.card Fq) n)
            |M - Real.exp Real.eulerMascheroniConstant * L_arg| ≤ C ∧
              |zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / m - L_arg| ≤ C) :=
  Iff.rfl

end ExtremeValues

/-! ### 7. Concrete Non-Vacuity Witnesses over $\mathbb{F}_5$ -/

section Witnesses

local instance instFactPrimeFiveEns : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5` (`5 % 4 = 1`), `quadDirichletChar` satisfies symmetric quadratic reciprocity
taking both `+1` (on `X` and `X + 1`) and `-1` (on `X` and `X + 2`). -/
theorem quadDirichletChar_zmod_five_witness :
    dirichletEval (quadDirichletChar (X : (ZMod 5)[X])) (X + 1) = 1 ∧
      dirichletEval (quadDirichletChar (X + 1 : (ZMod 5)[X])) X = 1 ∧
      dirichletEval (quadDirichletChar (X : (ZMod 5)[X])) (X + 2) = -1 ∧
      dirichletEval (quadDirichletChar (X + 2 : (ZMod 5)[X])) X = -1 := by
  have hq4 : Nat.card (ZMod 5) % 4 = 1 := by rw [Nat.card_zmod]
  have hq : ¬ 2 ∣ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  have hd2 : 2 ∣ Nat.card (ZMod 5) - 1 := by rw [Nat.card_zmod]; decide
  have hX1 : (X + 1 : (ZMod 5)[X]) = X - C (4 : ZMod 5) := by
    rw [show (4 : ZMod 5) = -1 by decide, map_neg, map_one, sub_neg_eq_add]
  have hX2 : (X + 2 : (ZMod 5)[X]) = X - C (3 : ZMod 5) := by
    rw [show (2 : (ZMod 5)[X]) = C (2 : ZMod 5) from rfl]; ext n; rcases n with _ | n
    · simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add, coeff_sub, zero_sub]; decide
    · simp
  have hm1 : (X + 1 : (ZMod 5)[X]).Monic := by simpa [C_1] using monic_X_add_C (1 : ZMod 5)
  have hm2 : (X + 2 : (ZMod 5)[X]).Monic := by
    simpa [show C (2 : ZMod 5) = 2 from rfl] using monic_X_add_C (2 : ZMod 5)
  have h1 : dirichletEval (quadDirichletChar (X + 1 : (ZMod 5)[X])) X = 1 := by
    rw [quadDirichletChar_eval_of_monic hq hm1 X, hX1, powerResidueSym_X_sub_C_right hd2,
      Nat.card_zmod, eval_X]
    have h4 : (4 : ZMod 5) ^ ((5 - 1) / 2) = 1 := by decide
    simp [h4]
  have h2 : dirichletEval (quadDirichletChar (X + 2 : (ZMod 5)[X])) X = -1 := by
    rw [quadDirichletChar_eval_of_monic hq hm2 X, hX2, powerResidueSym_X_sub_C_right hd2,
      Nat.card_zmod, eval_X]
    have h30 : (3 : ZMod 5) ^ ((5 - 1) / 2) ≠ 0 := by decide
    have h31 : (3 : ZMod 5) ^ ((5 - 1) / 2) ≠ 1 := by decide
    rw [ite_eq_right h30, ite_eq_right h31]
  exact ⟨(quadDirichletChar_eval_comm hq4 monic_X hm1).trans h1, h1,
    (quadDirichletChar_eval_comm hq4 monic_X hm2).trans h2, h2⟩

/-- Over `ZMod 5`, for `n = 2` and `f = X ^ 2` (a monic square),
`∑ D ∈ ℋ_2, χ_D(X^2) = 16`, and `|ℋ_2| = 20`. -/
theorem sum_squarefreeMonicPolysOfNatDegree_two_quadDirichletChar_X_sq_zmod_five :
    ∑ D ∈ squarefreeMonicPolysOfNatDegree (ZMod 5) 2,
        dirichletEval (quadDirichletChar D) (X ^ 2) = 16 ∧
      (squarefreeMonicPolysOfNatDegree (ZMod 5) 2).card = 20 := by
  classical
  have hq : ¬ 2 ∣ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  have hcard2 : (squarefreeMonicPolysOfNatDegree (ZMod 5) 2).card = 20 := by
    rw [card_squarefreeMonicPolysOfNatDegree_of_two_le (by decide : 2 ≤ 2), Nat.card_zmod]; decide
  have hsum : ∑ D ∈ squarefreeMonicPolysOfNatDegree (ZMod 5) 2,
      dirichletEval (quadDirichletChar D) (X ^ 2) =
      (((squarefreeMonicPolysOfNatDegree (ZMod 5) 2).filter
        (fun D ↦ IsCoprime D (X ^ 2))).card : ℂ) := by
    rw [Finset.sum_congr rfl (fun D hD ↦ by
      simpa using quadDirichletChar_eval_of_isSquare hq
        ((mem_squarefreeMonicPolysOfNatDegree 2).mp hD).1.ne_zero ⟨X, sq X⟩), Finset.sum_boole]
  have hT : monicIrredDivisors (X ^ 2 : (ZMod 5)[X]) = {X} := by
    ext P; rw [mem_monicIrredDivisors (pow_ne_zero 2 X_ne_zero), Finset.mem_singleton]
    exact ⟨fun ⟨hPm, hPi, hPX2⟩ ↦ eq_of_monic_of_associated hPm monic_X
      (hPi.associated_of_dvd irreducible_X (hPi.prime.dvd_of_dvd_pow hPX2)),
      by rintro rfl; exact ⟨monic_X, irreducible_X, dvd_pow_self X two_ne_zero⟩⟩
  have hcnt0 : coprimeFilterCount (ZMod 5) {X} 0 = 1 := by
    rw [coprimeFilterCount, squarefreeMonicPolysOfNatDegree_zero, Finset.filter_singleton,
      ite_eq_left (fun P hP hd ↦ by
        rw [Finset.mem_singleton.mp hP] at hd
        exact irreducible_X.not_isUnit (isUnit_of_dvd_one hd)),
      Finset.card_singleton]
  have hcnt1 : coprimeFilterCount (ZMod 5) {X} 1 = 4 := by
    have hrec := coprimeFilterCount_insert (Fq := ZMod 5) (T := ∅) (P := X)
      (by simp) monic_X irreducible_X (Finset.notMem_empty X) 1
    rw [show insert (X : (ZMod 5)[X]) ∅ = {X} from rfl, natDegree_X, ite_eq_left le_rfl,
      Nat.sub_self, hcnt0, coprimeFilterCount_empty, card_squarefreeMonicPolysOfNatDegree_one,
      Nat.card_zmod] at hrec; omega
  have hcnt2 : coprimeFilterCount (ZMod 5) {X} 2 = 16 := by
    have hrec := coprimeFilterCount_insert (Fq := ZMod 5) (T := ∅) (P := X)
      (by simp) monic_X irreducible_X (Finset.notMem_empty X) 2
    rw [show insert (X : (ZMod 5)[X]) ∅ = {X} from rfl, natDegree_X,
      ite_eq_left (by decide : 1 ≤ 2), show 2 - 1 = 1 by rfl, hcnt1, coprimeFilterCount_empty,
      hcard2] at hrec; omega
  have hfilt : ((squarefreeMonicPolysOfNatDegree (ZMod 5) 2).filter
      (fun D ↦ IsCoprime D (X ^ 2))).card = coprimeFilterCount (ZMod 5) {X} 2 := by
    rw [coprimeFilterCount]; congr 2; ext D
    simp only [isCoprime_iff_forall_monicIrredDivisors_not_dvd (pow_ne_zero 2 X_ne_zero), hT]
  rw [hsum, hfilt, hcnt2]; exact ⟨by norm_num, hcard2⟩

/-- Over `ZMod 5`, for `n = 2` and `f = X` (non-square), `∑ D ∈ ℋ_2, χ_D(X) = -4`. -/
theorem sum_squarefreeMonicPolysOfNatDegree_two_quadDirichletChar_X_zmod_five :
    ∑ D ∈ squarefreeMonicPolysOfNatDegree (ZMod 5) 2,
        dirichletEval (quadDirichletChar D) X = -4 := by
  have hq : Nat.card (ZMod 5) % 4 = 1 := by rw [Nat.card_zmod]
  have hq_odd : ¬ 2 ∣ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  rw [sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_eq_conv hq monic_X 2,
    show 2 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hχX : quadDirichletChar (X : (ZMod 5)[X]) ≠ 1 :=
    quadDirichletChar_ne_one_of_squarefree hq_odd irreducible_X.squarefree (by simp)
  have hcoeff2 : dirichletLCoeff (quadDirichletChar (X : (ZMod 5)[X])) 2 = 0 :=
    dirichletLCoeff_eq_zero_of_ne_one X_ne_zero hχX (by simp)
  have hsum1 : ∑ C ∈ monicPolysOfNatDegree (ZMod 5) 1,
      monicPolyMoebius C * dirichletEval (quadDirichletChar (X : (ZMod 5)[X])) C ^ 2 = -4 := by
    have hterm : ∀ C ∈ monicPolysOfNatDegree (ZMod 5) 1,
        monicPolyMoebius C * dirichletEval (quadDirichletChar (X : (ZMod 5)[X])) C ^ 2 =
          (-1 : ℂ) - if C = X then (-1 : ℂ) else 0 := fun C hC ↦ by
      obtain ⟨hCm, hCdeg⟩ := (mem_monicPolysOfNatDegree 1).mp hC
      have hCi : Irreducible C := irreducible_of_degree_eq_one
        (by rw [degree_eq_natDegree hCm.ne_zero, hCdeg, Nat.cast_one])
      rw [monicPolyMoebius_irreducible hCm hCi]
      by_cases hCX : C = X
      · subst hCX; simp [(dirichletEval_eq_zero_iff (quadDirichletChar (X : (ZMod 5)[X])) X).mpr
          (fun h ↦ irreducible_X.not_isUnit (h.isUnit_of_dvd' dvd_rfl dvd_rfl))]
      · rw [ite_eq_right hCX]
        have hcop : IsCoprime C (X : (ZMod 5)[X]) := hCi.coprime_iff_not_dvd.mpr fun hdvd ↦
          hCX (eq_of_monic_of_associated hCm monic_X (hCi.associated_of_dvd irreducible_X hdvd))
        have hd2 : 2 ∣ Nat.card (ZMod 5) - 1 := by rw [Nat.card_zmod]; decide
        rw [quadDirichletChar_eval_of_monic hq_odd monic_X C,
          ite_eq_right ((powerResidueSym_ne_zero_iff hd2 monic_X C).mpr hcop)]
        split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have hXmem : X ∈ monicPolysOfNatDegree (ZMod 5) 1 :=
      (mem_monicPolysOfNatDegree 1).mpr ⟨monic_X, natDegree_X⟩
    rw [ite_eq_left hXmem, Finset.sum_const, card_monicPolysOfNatDegree, Nat.card_zmod, pow_one,
      nsmul_eq_mul]; norm_num
  rw [hcoeff2, dirichletLCoeff_zero, hsum1]; ring

end Witnesses

end Polynomial
