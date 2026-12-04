/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.Norm.Reduction
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import TauCeti.RingTheory.PowerSeries.SubringCoeff

import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.NumberTheory.ModularForms.Norm.Trace

/-!
# Sturm Bound Modulo Prime Ideals for Finite-Index Subgroups

This module establishes the mod-`𝔭` Sturm bound for modular forms on finite-index subgroups
`Γ ≤ SL(2, ℤ)` whose `q`-expansions at all cusps have coefficients in a subring `R ≤ ℂ`.

## Main results

* `TauCeti.ModSturmBound.intLocalizedSubring`: the subring of `ℂ` consisting of elements
  made integral over `ℤ` by multiplying by a power of `M`.
* `TauCeti.ModSturmBound.exists_maximal_ideal_above_prime`: for a prime `p ∤ M`, there exists
  a maximal ideal `𝔭` of `intLocalizedSubring M` lying above `p ℤ`.
* `TauCeti.ModSturmBound.sturm_bound_levelOne_mod`: the mod-`𝔭` Sturm bound for `SL(2, ℤ)`.
* `TauCeti.ModSturmBound.sturm_bound_mod`: the mod-`𝔭` Sturm bound for any finite-index
  subgroup `Γ ≤ SL(2, ℤ)` with `1 ∈ (G Γ).strictPeriods`.
-/

public noncomputable section

open UpperHalfPlane ModularForm SlashInvariantForm Filter Topology
open TauCeti.ModularForm.NormReduction
open scoped ModularForm MatrixGroups

namespace TauCeti.ModSturmBound

/-! ### Localized algebraic integers in `ℂ` -/

/-- Elements of `ℂ` that become integral over `ℤ` after clearing a power of `M`. -/
def intLocalizedSubring (M : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∃ n : ℕ, IsIntegral ℤ ((M : ℂ) ^ n * z)}
  mul_mem' := by
    rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    refine ⟨na + nb, ?_⟩
    have h : (M : ℂ) ^ (na + nb) * (a * b) = ((M : ℂ) ^ na * a) * ((M : ℂ) ^ nb * b) := by
      rw [pow_add]; ring
    rw [h]
    exact ha.mul hb
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  add_mem' := by
    rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    refine ⟨na + nb, ?_⟩
    have h : (M : ℂ) ^ (na + nb) * (a + b) =
        (M : ℂ) ^ nb * ((M : ℂ) ^ na * a) + (M : ℂ) ^ na * ((M : ℂ) ^ nb * b) := by
      rw [pow_add]; ring
    rw [h]
    have hM : IsIntegral ℤ (M : ℂ) := isIntegral_natCast M
    exact ((hM.pow nb).mul ha).add ((hM.pow na).mul hb)
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  neg_mem' := by
    rintro a ⟨na, ha⟩
    refine ⟨na, ?_⟩
    rw [mul_neg]
    exact ha.neg

lemma mem_intLocalizedSubring_iff {M : ℕ} {z : ℂ} :
    z ∈ intLocalizedSubring M ↔ ∃ n : ℕ, IsIntegral ℤ ((M : ℂ) ^ n * z) :=
  Iff.rfl

lemma intLocalizedSubring_of_isIntegral {M : ℕ} {z : ℂ} (hz : IsIntegral ℤ z) :
    z ∈ intLocalizedSubring M :=
  ⟨0, by simpa using hz⟩

lemma intLocalizedSubring_inv_nat_mem {M : ℕ} (hM : M ≠ 0) :
    ((M : ℂ)⁻¹) ∈ intLocalizedSubring M := by
  refine ⟨1, ?_⟩
  rw [pow_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM)]
  exact isIntegral_one

lemma intLocalizedSubring_inv_dvd_mem {M d : ℕ} (hM : M ≠ 0) (hd : d ∣ M) :
    ((d : ℂ)⁻¹) ∈ intLocalizedSubring M := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hM)
  refine ⟨1, ?_⟩
  rw [pow_one, Nat.cast_mul, mul_assoc, mul_comm (k : ℂ), ← mul_assoc,
    mul_inv_cancel₀ hd0, one_mul]
  exact isIntegral_natCast k

/-- Every rational root of unity `exp(2πi r)` is integral over `ℤ`. -/
lemma isIntegral_exp_two_pi_mul_I_rat (r : ℚ) :
    IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) := by
  refine ⟨Polynomial.X ^ r.den - 1, Polynomial.monic_X_pow_sub_C 1 r.den_nz, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
  rw [← Complex.exp_nat_mul]
  have harg : (r.den : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ)) =
      (r.num : ℂ) * (2 * Real.pi * Complex.I) := by
    have hrat : (r : ℂ) * (r.den : ℂ) = (r.num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num r
    calc (r.den : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ))
        = ((r : ℂ) * (r.den : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      _ = (r.num : ℂ) * (2 * Real.pi * Complex.I) := by rw [hrat]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, sub_self]

/-- For a prime `p ∤ M`, there exists a maximal ideal `𝔭` of `intLocalizedSubring M` whose
contraction to `ℤ` is `p ℤ`. -/
lemma exists_maximal_ideal_above_prime {M p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) :
    ∃ 𝔭 : Ideal (intLocalizedSubring M), 𝔭.IsMaximal ∧
      ∀ k : ℤ, (k : intLocalizedSubring M) ∈ 𝔭 ↔ (p : ℤ) ∣ k := by
  set R := intLocalizedSubring M
  set I : Ideal R := Ideal.span {(p : R)}
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨x, hx⟩ := h1
    have hxc : (p : ℂ) * (x : ℂ) = 1 := by
      have := congrArg Subtype.val hx
      simpa using this.symm
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hx_val : (x : ℂ) = (p : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right hxc
    obtain ⟨n, hn⟩ := x.2
    rw [hx_val] at hn
    have hrat_eq : algebraMap ℚ ℂ ((M : ℚ) ^ n / (p : ℚ)) = (M : ℂ) ^ n * (p : ℂ)⁻¹ := by
      simp [div_eq_mul_inv]
    rw [← hrat_eq] at hn
    have hrat_int : IsIntegral ℤ ((M : ℚ) ^ n / (p : ℚ)) := by
      obtain ⟨P, hPmon, hPeval⟩ := hn
      refine ⟨P, hPmon, ?_⟩
      apply (algebraMap ℚ ℂ).injective
      rw [map_zero, ← hPeval]
      rw [← Polynomial.aeval_def, ← Polynomial.aeval_def]
      exact (Polynomial.aeval_algebraMap_apply ℂ ((M : ℚ) ^ n / (p : ℚ)) P).symm
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_int
    have hqp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hcq : (c : ℚ) * (p : ℚ) = (M : ℚ) ^ n := (eq_div_iff hqp).mp (by simpa using hc)
    have hcz : (c : ℤ) * (p : ℤ) = (M : ℤ) ^ n := by exact_mod_cast hcq
    have hdvd : (p : ℤ) ∣ (M : ℤ) ^ n := ⟨c, by linarith⟩
    have hdvdN : p ∣ M ^ n := Int.ofNat_dvd.mp (by simpa using hdvd)
    exact hpM (hp.dvd_of_dvd_pow hdvdN)
  obtain ⟨𝔭, h𝔭max, hI𝔭⟩ := Ideal.exists_le_maximal I hI_ne_top
  refine ⟨𝔭, h𝔭max, fun k ↦ ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩⟩
  · by_contra hndvd
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop : IsCoprime (p : ℤ) k := hpz.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (a : R) * (p : R) + (b : R) * (k : R) = 1 := by
      exact_mod_cast hab
    have hp𝔭 : (p : R) ∈ 𝔭 := hI𝔭 (Ideal.subset_span (Set.mem_singleton _))
    have h1mem : (1 : R) ∈ 𝔭 := by
      rw [← h1]
      exact 𝔭.add_mem (𝔭.mul_mem_left (a : R) hp𝔭) (𝔭.mul_mem_left (b : R) hk)
    exact h𝔭max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1mem isUnit_one)
  · have hk_eq : (k : R) = (p : R) * (m : R) := by exact_mod_cast hm
    rw [hk_eq]
    exact 𝔭.mul_mem_right (m : R) (hI𝔭 (Ideal.subset_span (Set.mem_singleton _)))

/-! ### Reduction of `q`-expansions modulo an ideal -/

/-- Coefficientwise reduction of a power series with coefficients in `R ≤ ℂ` modulo `𝔭 ◁ R`. -/
def reduceSeries (R : Subring ℂ) (𝔭 : Ideal R) (S : PowerSeries ℂ)
    (hS : ∀ n, S.coeff n ∈ R) : PowerSeries (R ⧸ 𝔭) :=
  PowerSeries.mk fun n ↦ Ideal.Quotient.mk 𝔭 ⟨S.coeff n, hS n⟩

@[simp]
lemma reduceSeries_coeff {R : Subring ℂ} {𝔭 : Ideal R} {S : PowerSeries ℂ}
    (hS : ∀ n, S.coeff n ∈ R) (n : ℕ) :
    (reduceSeries R 𝔭 S hS).coeff n = Ideal.Quotient.mk 𝔭 ⟨S.coeff n, hS n⟩ :=
  PowerSeries.coeff_mk n _

lemma reduceSeries_eq_zero_iff {R : Subring ℂ} {𝔭 : Ideal R} {S : PowerSeries ℂ}
    (hS : ∀ n, S.coeff n ∈ R) :
    reduceSeries R 𝔭 S hS = 0 ↔ ∀ n, (⟨S.coeff n, hS n⟩ : R) ∈ 𝔭 := by
  simp only [PowerSeries.ext_iff, reduceSeries_coeff, map_zero, Ideal.Quotient.eq_zero_iff_mem]

lemma reduceSeries_congr {R : Subring ℂ} {𝔭 : Ideal R} {S T : PowerSeries ℂ}
    (hST : S = T) (hS : ∀ n, S.coeff n ∈ R) (hT : ∀ n, T.coeff n ∈ R) :
    reduceSeries R 𝔭 S hS = reduceSeries R 𝔭 T hT := by
  subst hST; rfl

lemma reduceSeries_zero (R : Subring ℂ) (𝔭 : Ideal R) :
    reduceSeries R 𝔭 0 (fun _ ↦ by simp) = 0 := by
  ext n
  rw [reduceSeries_coeff]
  have h0 : (⟨(0 : PowerSeries ℂ).coeff n, by simp⟩ : R) = 0 := Subtype.ext (map_zero _)
  rw [h0, map_zero, map_zero]

lemma reduceSeries_one (R : Subring ℂ) (𝔭 : Ideal R) :
    reduceSeries R 𝔭 1 (fun n ↦ by
      rw [PowerSeries.coeff_one]; split_ifs; exacts [R.one_mem, R.zero_mem]) = 1 := by
  ext n
  rw [reduceSeries_coeff]
  by_cases hn : n = 0
  · subst hn
    have h1 : (⟨(1 : PowerSeries ℂ).coeff 0, by simp⟩ : R) = 1 :=
      Subtype.ext PowerSeries.coeff_zero_one
    rw [h1, map_one, PowerSeries.coeff_zero_one]
  · have h0 : (⟨(1 : PowerSeries ℂ).coeff n, by simp [PowerSeries.coeff_one, hn]⟩ : R) = 0 :=
      Subtype.ext (by simp [PowerSeries.coeff_one, hn])
    rw [h0, map_zero]
    simp [PowerSeries.coeff_one, hn]

lemma reduceSeries_add {R : Subring ℂ} {𝔭 : Ideal R} {S T : PowerSeries ℂ}
    (hS : ∀ n, S.coeff n ∈ R) (hT : ∀ n, T.coeff n ∈ R) :
    reduceSeries R 𝔭 (S + T) (fun n ↦ by rw [map_add]; exact R.add_mem (hS n) (hT n)) =
      reduceSeries R 𝔭 S hS + reduceSeries R 𝔭 T hT := by
  ext n
  rw [reduceSeries_coeff]
  symm
  rw [map_add, reduceSeries_coeff, reduceSeries_coeff, ← map_add]
  refine congrArg (Ideal.Quotient.mk 𝔭) (Subtype.ext ?_)
  exact (map_add (PowerSeries.coeff n) S T).symm

lemma reduceSeries_sub {R : Subring ℂ} {𝔭 : Ideal R} {S T : PowerSeries ℂ}
    (hS : ∀ n, S.coeff n ∈ R) (hT : ∀ n, T.coeff n ∈ R) :
    reduceSeries R 𝔭 (S - T) (fun n ↦ by rw [map_sub]; exact R.sub_mem (hS n) (hT n)) =
      reduceSeries R 𝔭 S hS - reduceSeries R 𝔭 T hT := by
  ext n
  rw [reduceSeries_coeff]
  symm
  rw [map_sub, reduceSeries_coeff, reduceSeries_coeff, ← map_sub]
  refine congrArg (Ideal.Quotient.mk 𝔭) (Subtype.ext ?_)
  exact (map_sub (PowerSeries.coeff n) S T).symm

lemma reduceSeries_smul {R : Subring ℂ} {𝔭 : Ideal R} {c : ℂ} (hc : c ∈ R) {S : PowerSeries ℂ}
    (hS : ∀ n, S.coeff n ∈ R) :
    reduceSeries R 𝔭 (c • S)
        (fun n ↦ by rw [PowerSeries.coeff_smul, smul_eq_mul]; exact R.mul_mem hc (hS n)) =
      Ideal.Quotient.mk 𝔭 ⟨c, hc⟩ • reduceSeries R 𝔭 S hS := by
  ext n
  rw [reduceSeries_coeff]
  symm
  rw [PowerSeries.coeff_smul, smul_eq_mul, reduceSeries_coeff, ← map_mul]
  refine congrArg (Ideal.Quotient.mk 𝔭) (Subtype.ext ?_)
  change c * S.coeff n = (c • S).coeff n
  rw [PowerSeries.coeff_smul, smul_eq_mul]

lemma reduceSeries_mul {R : Subring ℂ} {𝔭 : Ideal R} {S T : PowerSeries ℂ}
    (hS : ∀ n, S.coeff n ∈ R) (hT : ∀ n, T.coeff n ∈ R) :
    reduceSeries R 𝔭 (S * T)
        (fun n ↦ by
          rw [PowerSeries.coeff_mul]
          exact R.sum_mem fun p _ ↦ R.mul_mem (hS p.1) (hT p.2)) =
      reduceSeries R 𝔭 S hS * reduceSeries R 𝔭 T hT := by
  ext n
  rw [reduceSeries_coeff]
  symm
  rw [PowerSeries.coeff_mul]
  simp_rw [reduceSeries_coeff, ← map_mul]
  rw [← map_sum]
  refine congrArg (Ideal.Quotient.mk 𝔭) (Subtype.ext ?_)
  change ((∑ p ∈ Finset.antidiagonal n,
    (⟨S.coeff p.1, hS p.1⟩ : R) * ⟨T.coeff p.2, hT p.2⟩ : R) : ℂ) = (S * T).coeff n
  rw [PowerSeries.coeff_mul]
  exact map_sum R.subtype _ _

lemma reduceSeries_expand {R : Subring ℂ} {𝔭 : Ideal R} {m : ℕ} (hm : m ≠ 0)
    {S : PowerSeries ℂ} (hS : ∀ n, S.coeff n ∈ R) :
    reduceSeries R 𝔭 (PowerSeries.expand m hm S)
        ((PowerSeries.forall_coeff_expand_mem_iff hm).mpr hS) =
      PowerSeries.expand m hm (reduceSeries R 𝔭 S hS) := by
  ext n
  rw [reduceSeries_coeff]
  symm
  rw [PowerSeries.coeff_expand]
  split_ifs with h
  · rw [reduceSeries_coeff]
    congr 1
    exact Subtype.ext (by simp [PowerSeries.coeff_expand, h])
  · have h0 : (⟨(PowerSeries.expand m hm S).coeff n,
        (PowerSeries.forall_coeff_expand_mem_iff hm).mpr hS n⟩ : R) = 0 :=
      Subtype.ext (by simp [PowerSeries.coeff_expand, h])
    rw [h0, map_zero]

lemma coeff_finset_sum_mem {ι : Type*} {R : Subring ℂ} (s : Finset ι)
    (F : ι → PowerSeries ℂ) (hF : ∀ i ∈ s, ∀ n, (F i).coeff n ∈ R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n ∈ R := by
  rw [map_sum]
  exact R.sum_mem fun i hi ↦ hF i hi n

lemma coeff_finset_prod_mem {ι : Type*} {R : Subring ℂ} (s : Finset ι)
    (F : ι → PowerSeries ℂ) (hF : ∀ i ∈ s, ∀ n, (F i).coeff n ∈ R) (n : ℕ) :
    (∏ i ∈ s, F i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs; exacts [R.one_mem, R.zero_mem]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
    exact R.sum_mem fun p _ ↦
      R.mul_mem (hF a (Finset.mem_insert_self a t) p.1)
        (ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) p.2)

lemma reduceSeries_finset_sum {ι : Type*} {R : Subring ℂ} {𝔭 : Ideal R} (s : Finset ι)
    (F : ι → PowerSeries ℂ) (hF : ∀ i, ∀ n, (F i).coeff n ∈ R) :
    reduceSeries R 𝔭 (∑ i ∈ s, F i) (coeff_finset_sum_mem s F fun i _ ↦ hF i) =
      ∑ i ∈ s, reduceSeries R 𝔭 (F i) (hF i) := by
  ext n
  rw [reduceSeries_coeff]
  symm
  rw [map_sum]
  simp_rw [reduceSeries_coeff]
  rw [← map_sum]
  refine congrArg (Ideal.Quotient.mk 𝔭) (Subtype.ext ?_)
  change ((∑ i ∈ s, (⟨(F i).coeff n, hF i n⟩ : R) : R) : ℂ) = (∑ i ∈ s, F i).coeff n
  rw [map_sum]
  exact map_sum R.subtype _ _

lemma reduceSeries_finset_prod {ι : Type*} {R : Subring ℂ} {𝔭 : Ideal R} (s : Finset ι)
    (F : ι → PowerSeries ℂ) (hF : ∀ i, ∀ n, (F i).coeff n ∈ R) :
    reduceSeries R 𝔭 (∏ i ∈ s, F i) (coeff_finset_prod_mem s F fun i _ ↦ hF i) =
      ∏ i ∈ s, reduceSeries R 𝔭 (F i) (hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (reduceSeries_congr Finset.prod_empty _ (fun n ↦ by
      rw [PowerSeries.coeff_one]; split_ifs; exacts [R.one_mem, R.zero_mem])).trans ?_
    rw [Finset.prod_empty]
    exact reduceSeries_one R 𝔭
  | insert a t hat ih =>
    have hmul := reduceSeries_mul (𝔭 := 𝔭) (hF a) (coeff_finset_prod_mem t F fun i _ ↦ hF i)
    exact (reduceSeries_congr (Finset.prod_insert hat) _ _).trans
      (hmul.trans (by rw [Finset.prod_insert hat, ih]))

private lemma analyticAt_cuspFunction_finset_prod {ι : Type*} {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, F i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : cuspFunction h (1 : ℍ → ℂ) = fun _ ↦ 1 :=
      TauCeti.UpperHalfPlane.cuspFunction_one h
    rw [h1]
    exact analyticAt_const
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha := hF a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [UpperHalfPlane.cuspFunction_mul ha.continuousAt ht.continuousAt]
    exact ha.mul ht

private lemma qExpansion_finset_prod {ι : Type*} {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    qExpansion h (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, UpperHalfPlane.qExpansion_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha := hF a (Finset.mem_insert_self a t)
    have ht := analyticAt_cuspFunction_finset_prod t F
      (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [UpperHalfPlane.qExpansion_mul ha ht, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private lemma analyticAt_cuspFunction_finset_sum {ι : Type*} {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∑ i ∈ s, F i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : cuspFunction h (0 : ℍ → ℂ) = fun _ ↦ 0 :=
      TauCeti.UpperHalfPlane.cuspFunction_const h 0
    rw [h0]
    exact analyticAt_const
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have ha := hF a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [UpperHalfPlane.cuspFunction_add ha.continuousAt ht.continuousAt]
    exact ha.add ht

private lemma qExpansion_finset_sum {ι : Type*} {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    qExpansion h (∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, UpperHalfPlane.qExpansion_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha := hF a (Finset.mem_insert_self a t)
    have ht := analyticAt_cuspFunction_finset_sum t F
      (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [UpperHalfPlane.qExpansion_add ha ht, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-! ### Level-one Sturm bound modulo an ideal -/

private lemma exists_four_six_repr {K : ℕ} (hK : Even K) (hK4 : 4 ≤ K) :
    ∃ a b : ℕ, 4 * a + 6 * b = K := by
  obtain ⟨m, rfl⟩ := hK
  rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨a, 0, by omega⟩
  · exact ⟨a - 1, 1, by omega⟩

private lemma qExpansion_E₄_coeff_mem (R : Subring ℂ) (n : ℕ) :
    (qExpansion 1 ModularForm.E₄).coeff n ∈ R := by
  obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast n
  rw [hm]
  exact intCast_mem R m

private lemma qExpansion_E₆_coeff_mem (R : Subring ℂ) (n : ℕ) :
    (qExpansion 1 ModularForm.E₆).coeff n ∈ R := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]
  exact intCast_mem R _

private lemma exists_levelOne_unit_form {K : ℕ} (hK : Even K) (hK4 : 4 ≤ K) (R : Subring ℂ) :
    ∃ E : ModularForm 𝒮ℒ (K : ℤ),
      (qExpansion 1 E).coeff 0 = 1 ∧ ∀ n, (qExpansion 1 E).coeff n ∈ R := by
  obtain ⟨a, b, hab⟩ := exists_four_six_repr hK hK4
  have hwt : (a : ℤ) * 4 + (b : ℤ) * 6 = (K : ℤ) := by omega
  let E : ModularForm 𝒮ℒ (K : ℤ) :=
    ModularForm.mcast hwt ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b))
  have hqE : qExpansion 1 E =
      qExpansion 1 ModularForm.E₄ ^ a * qExpansion 1 ModularForm.E₆ ^ b := by
    rw [show (E : ℍ → ℂ) = ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b) : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  refine ⟨E, ?_, ?_⟩
  · rw [hqE, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩, one_pow, one_pow, one_mul]
  · intro n
    rw [hqE]
    have hpow : ∀ {S : PowerSeries ℂ} (k : ℕ),
        (∀ m, S.coeff m ∈ R) → ∀ m, (S ^ k).coeff m ∈ R := by
      intro S k hS
      induction k with
      | zero =>
        intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs; exacts [R.one_mem, R.zero_mem]
      | succ k ih =>
        intro m; rw [pow_succ, PowerSeries.coeff_mul]
        exact R.sum_mem fun p _ ↦ R.mul_mem (ih p.1) (hS p.2)
    rw [PowerSeries.coeff_mul]
    exact R.sum_mem fun p _ ↦
      R.mul_mem (hpow a (qExpansion_E₄_coeff_mem R) p.1) (hpow b (qExpansion_E₆_coeff_mem R) p.2)

/-- **Level-one Sturm bound modulo an ideal `𝔭 ◁ R`.** If `f : ModularForm 𝒮ℒ K` has
`q`-expansion coefficients in `R ≤ ℂ` and its first `⌊K / 12⌋ + 1` coefficients lie in `𝔭`, then
all coefficients of `f` lie in `𝔭`. -/
theorem sturm_bound_levelOne_mod {R : Subring ℂ} {𝔭 : Ideal R} {K : ℕ}
    (f : ModularForm 𝒮ℒ (K : ℤ))
    (hR : ∀ n, (qExpansion 1 f).coeff n ∈ R)
    (hvan : ∀ n ≤ K / 12, (⟨(qExpansion 1 f).coeff n, hR n⟩ : R) ∈ 𝔭) :
    reduceSeries R 𝔭 (qExpansion 1 f) hR = 0 := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rcases Nat.even_or_odd K with hKeven | hKodd
    · by_cases hK0 : K = 0
      · subst hK0
        obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
        have hq : qExpansion 1 f = c • (1 : PowerSeries ℂ) := by
          have hf_eq : (f : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
            ext τ; simp [hc]
          rw [hf_eq, UpperHalfPlane.qExpansion_smul
            (by rw [TauCeti.UpperHalfPlane.cuspFunction_one]; exact analyticAt_const),
            UpperHalfPlane.qExpansion_one]
        rw [reduceSeries_eq_zero_iff]
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · exact hvan 0 (Nat.zero_le _)
        · have hzero : (qExpansion 1 f).coeff n = 0 := by
            simp [hq, PowerSeries.coeff_one, hn]
          have : (⟨(qExpansion 1 f).coeff n, hR n⟩ : R) = 0 := Subtype.ext hzero
          rw [this]
          exact 𝔭.zero_mem
      · by_cases hK2 : K = 2
        · subst hK2
          have hf0 : f = 0 :=
            rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero f
          rw [reduceSeries_eq_zero_iff]
          intro n
          have hzero : (qExpansion 1 f).coeff n = 0 := by
            rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
          have : (⟨(qExpansion 1 f).coeff n, hR n⟩ : R) = 0 := Subtype.ext hzero
          rw [this]
          exact 𝔭.zero_mem
        · have hK4 : 4 ≤ K := by obtain ⟨m, rfl⟩ := hKeven; omega
          obtain ⟨E, hE0, hER⟩ := exists_levelOne_unit_form hKeven hK4 R
          set c₀ : ℂ := (qExpansion 1 f).coeff 0
          let g : ModularForm 𝒮ℒ (K : ℤ) := f - c₀ • E
          have hqg : qExpansion 1 g = qExpansion 1 f - c₀ • qExpansion 1 E := by
            rw [show (g : ℍ → ℂ) = (f : ℍ → ℂ) - c₀ • (E : ℍ → ℂ) from rfl,
              UpperHalfPlane.qExpansion_sub
                (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL)
                (by
                  rw [UpperHalfPlane.cuspFunction_smul
                    (ModularFormClass.analyticAt_cuspFunction_zero E one_pos
                      one_mem_strictPeriods_SL).continuousAt]
                  exact (ModularFormClass.analyticAt_cuspFunction_zero E one_pos
                    one_mem_strictPeriods_SL).const_smul),
              UpperHalfPlane.qExpansion_smul
                (ModularFormClass.analyticAt_cuspFunction_zero E one_pos one_mem_strictPeriods_SL)]
          have hgR : ∀ n, (qExpansion 1 g).coeff n ∈ R := by
            intro n
            rw [hqg, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
            exact R.sub_mem (hR n) (R.mul_mem (hR 0) (hER n))
          have hred_eq : reduceSeries R 𝔭 (qExpansion 1 g) hgR =
              reduceSeries R 𝔭 (qExpansion 1 f) hR := by
            have hc0_zero : Ideal.Quotient.mk 𝔭 ⟨c₀, hR 0⟩ = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (hvan 0 (Nat.zero_le _))
            have hsub := reduceSeries_sub (𝔭 := 𝔭) (T := c₀ • qExpansion 1 E) hR (fun n ↦ by
              rw [PowerSeries.coeff_smul, smul_eq_mul]; exact R.mul_mem (hR 0) (hER n))
            refine (reduceSeries_congr hqg hgR _).trans (hsub.trans ?_)
            rw [reduceSeries_smul (hR 0) hER, hc0_zero, zero_smul, sub_zero]
          have hg0 : (qExpansion 1 g).coeff 0 = 0 := by
            rw [hqg, map_sub, PowerSeries.coeff_smul, smul_eq_mul, hE0, mul_one, sub_self]
          by_cases hK12 : K < 12
          · have hcusp0 : ModularForm.toCuspForm g hg0 = 0 :=
              rank_zero_iff_forall_zero.mp
                (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hK12)) _
            have hg_zero : (g : ℍ → ℂ) = 0 := by
              have := congrArg DFunLike.coe hcusp0
              exact this
            rw [← hred_eq, reduceSeries_eq_zero_iff]
            intro n
            have hzero : (qExpansion 1 g).coeff n = 0 := by
              rw [hg_zero, UpperHalfPlane.qExpansion_zero, map_zero]
            have : (⟨(qExpansion 1 g).coeff n, hgR n⟩ : R) = 0 := Subtype.ext hzero
            rw [this]
            exact 𝔭.zero_mem
          · push Not at hK12
            let h : ModularForm 𝒮ℒ ((K - 12 : ℕ) : ℤ) :=
              ModularForm.mcast (by omega)
                (CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0))
            have hfac : qExpansion 1 g = qExpansion 1 ModularForm.discriminant * qExpansion 1 h :=
              ModularForm.qExpansion_eq_qExpansion_discriminant_mul g hg0
            have hΔR : ∀ n, (qExpansion 1 ModularForm.discriminant).coeff n ∈ R := fun n ↦ by
              simpa using TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem
                (N := 1) (R := R) n
            have hhR : ∀ n, (qExpansion 1 h).coeff n ∈ R := by
              intro n
              refine PowerSeries.coeff_mem_of_coeff_mul_mem (m := 1)
                (fun i hi ↦ by
                  obtain rfl : i = 0 := by omega
                  exact TauCeti.ModularForm.discriminant_qExpansion_coeff_zero)
                ModularForm.discriminant_qExpansion_coeff_one hΔR (fun m ↦ ?_) n
              rw [mul_comm, ← hfac]
              exact hgR m
            have hred_fac : reduceSeries R 𝔭 (qExpansion 1 g) hgR =
                reduceSeries R 𝔭 (qExpansion 1 ModularForm.discriminant) hΔR *
                  reduceSeries R 𝔭 (qExpansion 1 h) hhR :=
              (reduceSeries_congr hfac hgR _).trans (reduceSeries_mul hΔR hhR)
            have hh_van : ∀ n ≤ (K - 12) / 12, (⟨(qExpansion 1 h).coeff n, hhR n⟩ : R) ∈ 𝔭 := by
              intro n
              induction n using Nat.strong_induction_on with
              | _ n ihn =>
                intro hn
                rw [← Ideal.Quotient.eq_zero_iff_mem, ← reduceSeries_coeff hhR n]
                have hn1 : n + 1 ≤ K / 12 := by omega
                have hgn1 : (reduceSeries R 𝔭 (qExpansion 1 g) hgR).coeff (n + 1) = 0 := by
                  rw [hred_eq, reduceSeries_coeff, Ideal.Quotient.eq_zero_iff_mem]
                  exact hvan (n + 1) hn1
                rw [hred_fac, PowerSeries.coeff_mul] at hgn1
                have hmem : (1, n) ∈ Finset.antidiagonal (n + 1) :=
                  Finset.mem_antidiagonal.mpr (by omega)
                rw [← Finset.add_sum_erase _ _ hmem] at hgn1
                have hrest : ∑ p ∈ (Finset.antidiagonal (n + 1)).erase (1, n),
                    (reduceSeries R 𝔭 (qExpansion 1 ModularForm.discriminant) hΔR).coeff p.1 *
                      (reduceSeries R 𝔭 (qExpansion 1 h) hhR).coeff p.2 = 0 := by
                  refine Finset.sum_eq_zero fun p hp ↦ ?_
                  obtain ⟨hpne, hp⟩ := Finset.mem_erase.mp hp
                  have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
                  rcases lt_trichotomy p.1 1 with hlt | heq | hgt
                  · have hp1 : p.1 = 0 := by omega
                    rw [hp1, reduceSeries_coeff]
                    have : (⟨(qExpansion 1 ModularForm.discriminant).coeff 0, hΔR 0⟩ : R) = 0 :=
                      Subtype.ext TauCeti.ModularForm.discriminant_qExpansion_coeff_zero
                    rw [this, map_zero, zero_mul]
                  · exact absurd (Prod.ext heq (by omega)) hpne
                  · have hp2 : p.2 < n := by omega
                    have hz : (reduceSeries R 𝔭 (qExpansion 1 h) hhR).coeff p.2 = 0 := by
                      rw [reduceSeries_coeff, Ideal.Quotient.eq_zero_iff_mem]
                      exact ihn p.2 hp2 (by omega)
                    rw [hz, mul_zero]
                rw [hrest, add_zero, reduceSeries_coeff hΔR 1] at hgn1
                have hΔ1 : (⟨(qExpansion 1 ModularForm.discriminant).coeff 1, hΔR 1⟩ : R) = 1 :=
                  Subtype.ext ModularForm.discriminant_qExpansion_coeff_one
                rw [hΔ1, map_one, one_mul] at hgn1
                exact hgn1
            have hh_zero : reduceSeries R 𝔭 (qExpansion 1 h) hhR = 0 :=
              ih (K - 12) (by omega) h hhR hh_van
            rw [← hred_eq, hred_fac, hh_zero, mul_zero]
    · have hf0 : f = 0 := ModularForm.levelOne_odd_weight_eq_zero hKodd.natCast f
      rw [reduceSeries_eq_zero_iff]
      intro n
      have hzero : (qExpansion 1 f).coeff n = 0 := by
        rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
      have : (⟨(qExpansion 1 f).coeff n, hR n⟩ : R) = 0 := Subtype.ext hzero
      rw [this]
      exact 𝔭.zero_mem

/-! ### Elementary symmetric modular form and finite-index Sturm bound modulo `𝔭` -/

private def elemSymForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    [Fintype (Q Γ)] {k : ℕ}
    (f : ModularForm (G Γ) (k : ℤ)) (d : ℕ) : ModularForm 𝒮ℒ ((k * d : ℕ) : ℤ) where
  toFun :=
    ∑ A ∈ Finset.univ.powersetCard d,
      ∏ q ∈ A, SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q
  slash_action_eq' := fun g hg ↦ by
    rw [SlashAction.sum_slash]
    have hdet : |g.det.val| = 1 := Subgroup.HasDetPlusMinusOne.abs_det hg
    set e : Equiv.Perm (Q Γ) := MulAction.toPerm (⟨g, hg⟩ : 𝒮ℒ)⁻¹
    have hterm : ∀ A ∈ Finset.univ.powersetCard d,
        (∏ q ∈ A, SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q) ∣[((k * d : ℕ) : ℤ)]
          g = ∏ q ∈ A.map e.toEmbedding,
            SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q := by
      intro A hA
      have hcard : A.card = d := (Finset.mem_powersetCard.mp hA).2
      have hwt : ((k * d : ℕ) : ℤ) = (k : ℤ) * (A.card : ℕ) := by rw [hcard]; push_cast; rfl
      rw [hwt, ModularForm.prod_slash, hdet, one_zpow, one_smul]
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      exact SlashInvariantForm.quotientFunc_smul f hg q
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun A _ ↦ A.map e.toEmbedding)
      (fun A hA ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hA).2⟩)
      (fun A₁ _ A₂ _ h ↦ by
        ext q
        have hmem := Finset.ext_iff.mp h (e q)
        simpa using hmem)
      (fun B hB ↦ ⟨B.map e.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hB).2⟩,
        by ext q; simp⟩)
      (fun _ _ ↦ rfl)
  holo' := by
    refine .sum fun A _ ↦ .prod fun q _ ↦ ?_
    exact Quotient.inductionOn q fun ⟨r, _⟩ ↦ (ModularForm.translate f r⁻¹).holo'
  bdd_at_cusps' := fun h γ hr ↦ by
    subst hr
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, SlashAction.sum_slash, Finset.sum_fn]
    refine .fun_sum fun A hA ↦ ?_
    have hcard : A.card = d := (Finset.mem_powersetCard.mp hA).2
    have hwt : ((k * d : ℕ) : ℤ) = (k : ℤ) * (A.card : ℕ) := by rw [hcard]; push_cast; rfl
    rw [hwt, ModularForm.prod_slash]
    apply Asymptotics.IsBigO.const_smul_left
    rw [show (1 : ℍ → ℝ) = (fun _ ↦ ∏ _ ∈ A, (1 : ℝ)) by ext; simp, Finset.prod_fn]
    refine .finsetProd fun q _ ↦ ?_
    exact Quotient.inductionOn q fun ⟨r, hr⟩ ↦
      (ModularForm.translate f r⁻¹).bdd_at_cusps'
        (by simpa using h.of_isFiniteRelIndex_conj hr) γ rfl

private lemma card_Q_eq_index (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (Q Γ) = Γ.index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]

/-- **Sturm bound modulo a prime ideal `𝔭 ◁ R` for finite-index subgroups `Γ ≤ SL(2, ℤ)`.**
If `f : ModularForm (G Γ) k` has `1 ∈ (G Γ).strictPeriods`, every coset translate
`quotientFunc f q` is `N`-periodic with `q`-expansion coefficients in `R ≤ ℂ`, and the first
`⌊k · [SL(2, ℤ) : Γ] / 12⌋ + 1` coefficients of `qExpansion 1 f` lie in `𝔭`, then all
coefficients of `qExpansion 1 f` lie in `𝔭`. -/
theorem sturm_bound_mod {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k N : ℕ} (hN : 0 < N)
    {R : Subring ℂ} {𝔭 : Ideal R} (h𝔭 : 𝔭.IsPrime)
    (f : ModularForm (G Γ) (k : ℤ))
    (h1 : (1 : ℝ) ∈ (G Γ).strictPeriods)
    (hN_per : ∀ q : Q Γ,
      Function.Periodic (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q ∘ ofComplex)
        (N : ℝ))
    (hR : ∀ (q : Q Γ) (n : ℕ),
      (qExpansion (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q)).coeff n
        ∈ R)
    (hR1 : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ R)
    (hvan : ∀ n ≤ k * Γ.index / 12, (⟨(qExpansion 1 f).coeff n, hR1 n⟩ : R) ∈ 𝔭) :
    ∀ n : ℕ, (⟨(qExpansion 1 f).coeff n, hR1 n⟩ : R) ∈ 𝔭 := by
  classical
  let _ : 𝔭.IsPrime := h𝔭
  let _ : Fintype (Q Γ) := Fintype.ofFinite (Q Γ)
  by_contra hnot
  push Not at hnot
  obtain ⟨n₀, hn₀⟩ := hnot
  let P : Q Γ → PowerSeries (R ⧸ 𝔭) :=
    fun q ↦ reduceSeries R 𝔭
      (qExpansion (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q)) (hR q)
  set q₀ : Q Γ := ⟦(1 : 𝒮ℒ)⟧
  have hfq₀ : SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q₀ = (f : ℍ → ℂ) := by
    ext τ
    simp [q₀, SlashInvariantForm.quotientFunc_mk]
  have hf_exp : qExpansion (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q₀) =
      PowerSeries.expand N hN.ne' (qExpansion 1 f) := by
    rw [hfq₀]
    simpa using TauCeti.qExpansion_nat_mul (g := (f : ℍ → ℂ)) one_ne_zero hN
      (SlashInvariantFormClass.periodic_comp_ofComplex f h1)
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos h1)
  have hPq₀ : P q₀ = PowerSeries.expand N hN.ne' (reduceSeries R 𝔭 (qExpansion 1 f) hR1) := by
    exact (reduceSeries_congr hf_exp (hR q₀) _).trans (reduceSeries_expand hN.ne' hR1)
  have hPq₀_ne : P q₀ ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff (N * n₀)) h0
    rw [hPq₀, PowerSeries.coeff_expand_mul N hN.ne', reduceSeries_coeff, map_zero,
      Ideal.Quotient.eq_zero_iff_mem] at hc
    exact hn₀ hc
  set S : Finset (Q Γ) := Finset.univ.filter fun q ↦ P q ≠ 0
  have hq₀S : q₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPq₀_ne⟩
  set d : ℕ := S.card
  have hd_le : d ≤ Γ.index := by
    calc d ≤ Fintype.card (Q Γ) := Finset.card_le_univ S
      _ = Nat.card (Q Γ) := (Nat.card_eq_fintype_card).symm
      _ = Γ.index := card_Q_eq_index Γ
  let F := elemSymForm f d
  have hSL : Fact (IsCusp OnePoint.infty (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  have hq_an : ∀ q : Q Γ, AnalyticAt ℂ
      (cuspFunction (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q)) 0 := by
    intro q
    exact UpperHalfPlane.analyticAt_cuspFunction_zero (Nat.cast_pos.mpr hN) (hN_per q)
      (TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f q)
      (TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f q)
  have hqF_N : qExpansion (N : ℝ) (F : ℍ → ℂ) =
      ∑ A ∈ Finset.univ.powersetCard d, ∏ q ∈ A,
        qExpansion (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q) := by
    have hcoe : (F : ℍ → ℂ) =
        ∑ A ∈ Finset.univ.powersetCard d,
          ∏ q ∈ A, SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q := rfl
    rw [hcoe, qExpansion_finset_sum _ _ fun A _ ↦
      analyticAt_cuspFunction_finset_prod A _ fun q _ ↦ hq_an q]
    refine Finset.sum_congr rfl fun A _ ↦ qExpansion_finset_prod A _ fun q _ ↦ hq_an q
  have hF_exp : qExpansion (N : ℝ) (F : ℍ → ℂ) =
      PowerSeries.expand N hN.ne' (qExpansion 1 F) := by
    simpa using TauCeti.qExpansion_nat_mul (g := (F : ℍ → ℂ)) one_ne_zero hN
      (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL)
  have hRF_N : ∀ n, (qExpansion (N : ℝ) (F : ℍ → ℂ)).coeff n ∈ R := by
    intro n
    rw [hqF_N]
    exact coeff_finset_sum_mem _ _ (fun A _ ↦ coeff_finset_prod_mem A _ (fun q _ ↦ hR q)) n
  have hRF_1 : ∀ n, (qExpansion 1 F).coeff n ∈ R :=
    (PowerSeries.forall_coeff_expand_mem_iff hN.ne').mp (fun n ↦ hF_exp ▸ hRF_N n)
  have hred_F : PowerSeries.expand N hN.ne' (reduceSeries R 𝔭 (qExpansion 1 F) hRF_1) =
      ∏ q ∈ S, P q := by
    have h1eq : PowerSeries.expand N hN.ne' (reduceSeries R 𝔭 (qExpansion 1 F) hRF_1) =
        reduceSeries R 𝔭 (qExpansion (N : ℝ) (F : ℍ → ℂ)) hRF_N :=
      ((reduceSeries_expand hN.ne' hRF_1).symm.trans (reduceSeries_congr hF_exp.symm _ hRF_N))
    rw [h1eq]
    have hsum := reduceSeries_finset_sum (𝔭 := 𝔭) (Finset.univ.powersetCard d)
      (fun A ↦ ∏ q ∈ A,
        qExpansion (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q))
      (fun A ↦ coeff_finset_prod_mem A _ fun q _ ↦ hR q)
    refine (reduceSeries_congr hqF_N hRF_N _).trans (hsum.trans ?_)
    have hsum_single :
        ∑ A ∈ Finset.univ.powersetCard d,
          reduceSeries R 𝔭
            (∏ q ∈ A,
              qExpansion (N : ℝ) (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) f q))
            (coeff_finset_prod_mem A _ fun q _ ↦ hR q) =
          ∑ A ∈ Finset.univ.powersetCard d, ∏ q ∈ A, P q :=
      Finset.sum_congr rfl fun A _ ↦ reduceSeries_finset_prod A _ hR
    rw [hsum_single]
    have hS_mem : S ∈ Finset.univ.powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
    rw [Finset.sum_eq_single S]
    · intro A hA hAS
      have hnotSub : ¬ A ⊆ S := fun hsub ↦
        hAS (Finset.eq_of_subset_of_card_le hsub (Finset.mem_powersetCard.mp hA).2.ge)
      obtain ⟨q, hqA, hqS⟩ := Finset.not_subset.mp hnotSub
      have hPq0 : P q = 0 := by
        by_contra hne
        exact hqS (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
      exact Finset.prod_eq_zero hqA hPq0
    · intro habs; exact absurd hS_mem habs
  have hF_van : ∀ n ≤ k * d / 12, (⟨(qExpansion 1 F).coeff n, hRF_1 n⟩ : R) ∈ 𝔭 := by
    intro n hn
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← reduceSeries_coeff hRF_1 n]
    have hcoeff : (reduceSeries R 𝔭 (qExpansion 1 F) hRF_1).coeff n =
        (∏ q ∈ S, P q).coeff (N * n) := by
      rw [← hred_F, PowerSeries.coeff_expand_mul N hN.ne']
    rw [hcoeff, ← Finset.mul_prod_erase S P hq₀S, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = N * n := Finset.mem_antidiagonal.mp hp
    rw [hPq₀, PowerSeries.coeff_expand]
    split_ifs with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hm_le : m ≤ k * Γ.index / 12 := by
        have hmn : m ≤ n := by nlinarith
        have hkd : k * d / 12 ≤ k * Γ.index / 12 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left k hd_le)
        omega
      have hdiv : p.1 / N = m := by rw [hm, Nat.mul_div_cancel_left m hN]
      rw [hdiv, reduceSeries_coeff, Ideal.Quotient.eq_zero_iff_mem.mpr (hvan m hm_le), zero_mul]
    · rw [zero_mul]
  have hF_zero : reduceSeries R 𝔭 (qExpansion 1 F) hRF_1 = 0 :=
    sturm_bound_levelOne_mod F hRF_1 hF_van
  have hprod_zero : ∏ q ∈ S, P q = 0 := by
    rw [← hred_F, hF_zero, map_zero]
  have hprod_ne : ∏ q ∈ S, P q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ (Finset.mem_filter.mp hq).2
  exact hprod_ne hprod_zero

end TauCeti.ModSturmBound

end
