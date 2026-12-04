module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Local-Global Factorization of the Absolute Discriminant and Prime-to-`S` Part

For a number field `F`, the absolute discriminant `|disc(F/ℚ)|` equals the absolute norm of the
different ideal `differentIdeal ℤ (𝓞 F)`. Factoring the different ideal over the height-one primes
`v : HeightOneSpectrum (𝓞 F)` decomposes `|disc(F/ℚ)|` as a finite product of local factors
`N(v) ^ v(𝔡_{F/ℚ})`.

Given a finite set `S : Finset (HeightOneSpectrum (𝓞 F))` of finite places, removing the places
in `S` yields the prime-to-`S` part of `|disc(F/ℚ)|` and its square root, which equals `1` if and
only if every prime ideal of `𝓞 F` that ramifies over `ℤ` belongs to `S`.

## Main declarations

- `AdelicAnalysis.localDiscrFactor`: the local different norm factor
  `N(v) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))`.
- `AdelicAnalysis.localDiscrFactor_pos`,
  `AdelicAnalysis.localDiscrFactor_eq_one_iff`,
  `AdelicAnalysis.localDiscrFactor_eq_one_iff_ramificationIdx_eq_one`,
  `AdelicAnalysis.hasFiniteMulSupport_localDiscrFactor`.
- `AdelicAnalysis.finprod_localDiscrFactor_eq_natAbs_discr`,
  `AdelicAnalysis.sqrt_abs_discr_eq_finprod_sqrt_localDiscrFactor`.
- `AdelicAnalysis.primeToSDiscr`,
  `AdelicAnalysis.primeToSDiscr_pos`,
  `AdelicAnalysis.prod_S_mul_primeToSDiscr_eq_natAbs_discr`,
  `AdelicAnalysis.sqrt_abs_discr_mul_prod_inv_sqrt_eq_sqrt_primeToSDiscr`,
  `AdelicAnalysis.ennreal_sqrt_abs_discr_mul_prod_inv_sqrt_eq_sqrt_primeToSDiscr`,
  `AdelicAnalysis.primeToSDiscr_eq_one_iff`,
  `AdelicAnalysis.primeToSDiscr_eq_one_iff_ramified_subset`,
  `AdelicAnalysis.sqrt_primeToSDiscr_eq_one_iff`.
- Concrete witnesses: `AdelicAnalysis.primeToSDiscr_rat`,
  `AdelicAnalysis.primeToSDiscr_empty`,
  `AdelicAnalysis.exists_finset_primeToSDiscr_eq_one`,
  `AdelicAnalysis.primeToSDiscr_empty_ne_one_of_one_lt_natAbs_discr`,
  `AdelicAnalysis.primeToSDiscr_cyclotomicField_four_empty`.

## Source correspondence

- Local-global factorization of `|disc(F/ℚ)|`, prime-to-`S` discriminant factor, and the
  ramification criterion (Remark A.3.4.2).
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace AdelicAnalysis

section LocalFactor

variable {F : Type*} [Field F] [NumberField F]

/-- The local discriminant factor at a finite place `v` of a number field `F`, defined as the
absolute norm of `v` raised to the multiplicity of `v` in `differentIdeal ℤ (𝓞 F)`. -/
def localDiscrFactor (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (Ideal.absNorm v.asIdeal) ^ (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)))

/-- Definitional formula for `localDiscrFactor`. -/
theorem localDiscrFactor_def (v : HeightOneSpectrum (𝓞 F)) :
    localDiscrFactor v =
      (Ideal.absNorm v.asIdeal) ^ (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))) := by
  rw [localDiscrFactor]

/-- Every local discriminant factor is strictly positive. -/
theorem localDiscrFactor_pos (v : HeightOneSpectrum (𝓞 F)) : 0 < localDiscrFactor v :=
  Nat.pow_pos (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))

private lemma multiplicity_differentIdeal_eq_zero_iff (v : HeightOneSpectrum (𝓞 F)) :
    multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 ↔
      ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
  have h1 := TauCeti.pow_dvd_differentIdeal_iff_le_multiplicity (A := ℤ) (B := 𝓞 F)
    (P := v.asIdeal) v.isPrime.ne_top (n := 1)
  rw [pow_one] at h1
  rw [h1]
  omega

/-- The local discriminant factor at `v` equals `1` if and only if the multiplicity of `v` in the
different ideal is `0`. -/
theorem localDiscrFactor_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) :
    localDiscrFactor v = 1 ↔ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
  rw [localDiscrFactor, Nat.pow_eq_one]
  exact ⟨fun h ↦ h.resolve_left (HeightOneSpectrum.one_lt_absNorm v).ne', Or.inr⟩

/-- The local discriminant factor at `v` equals `1` if and only if `v` has ramification index `1`
over `ℤ`. -/
theorem localDiscrFactor_eq_one_iff_ramificationIdx_eq_one (v : HeightOneSpectrum (𝓞 F)) :
    localDiscrFactor v = 1 ↔ v.asIdeal.ramificationIdx ℤ = 1 := by
  have : Ring.HasFiniteQuotients ℤ := .of_module_finite ℤ ℤ
  rw [localDiscrFactor_eq_one_iff, multiplicity_differentIdeal_eq_zero_iff,
    not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff]

/-- Only finitely many finite places of a number field `F` have local discriminant factor
different from `1`. -/
theorem hasFiniteMulSupport_localDiscrFactor :
    Function.HasFiniteMulSupport (localDiscrFactor (F := F)) := by
  have hne : (differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) ≠ 0 := differentIdeal_ne_bot
  refine (Ideal.finite_factors hne).subset ?_
  intro v hv
  rw [Function.mem_mulSupport, ne_eq, localDiscrFactor_eq_one_iff,
    multiplicity_differentIdeal_eq_zero_iff, not_not] at hv
  exact hv

end LocalFactor

section GlobalFactorization

variable (F : Type*) [Field F] [NumberField F]

/-- The product of the local discriminant factors over all finite places of `F` equals
`|(NumberField.discr F)|`. -/
theorem finprod_localDiscrFactor_eq_natAbs_discr :
    ∏ᶠ v : HeightOneSpectrum (𝓞 F), localDiscrFactor v = (NumberField.discr F).natAbs := by
  have hne : (differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) ≠ ⊥ := differentIdeal_ne_bot
  have hsupp : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        v.asIdeal ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))) := by
    have h := Ideal.hasFiniteMulSupport (I := differentIdeal ℤ (𝓞 F)) hne
    simpa only [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hne] using h
  rw [← NumberField.absNorm_differentIdeal F (𝓞 F),
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hne,
    map_finprod Ideal.absNorm hsupp]
  refine finprod_congr fun v ↦ ?_
  rw [map_pow, localDiscrFactor]

private lemma cast_natAbs_discr :
    ((NumberField.discr F).natAbs : ℝ) = |(NumberField.discr F : ℝ)| := by
  rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]

private lemma finprod_cast_localDiscrFactor :
    ∏ᶠ v : HeightOneSpectrum (𝓞 F), (localDiscrFactor v : ℝ) =
      |(NumberField.discr F : ℝ)| := by
  rw [← Nat.cast_finprod', finprod_localDiscrFactor_eq_natAbs_discr F, cast_natAbs_discr F]

/-- The square root of `|disc(F/ℚ)|` factors over all finite places of `F` as the product of the
square roots of the local discriminant factors. -/
theorem sqrt_abs_discr_eq_finprod_sqrt_localDiscrFactor :
    Real.sqrt |(NumberField.discr F : ℝ)| =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), Real.sqrt (localDiscrFactor v : ℝ) := by
  classical
  have hsupp_nat : (Function.mulSupport (localDiscrFactor (F := F))).Finite :=
    hasFiniteMulSupport_localDiscrFactor
  let t : Finset (HeightOneSpectrum (𝓞 F)) := hsupp_nat.toFinset
  have hfin_nat :
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), localDiscrFactor v = ∏ v ∈ t, localDiscrFactor v :=
    finprod_eq_prod _ hsupp_nat
  have hfin_sqrt :
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), Real.sqrt (localDiscrFactor v : ℝ) =
        ∏ v ∈ t, Real.sqrt (localDiscrFactor v : ℝ) := by
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro h1
    exact hv (by simp [h1])
  have hfin_real :
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), (localDiscrFactor v : ℝ) =
        ∏ v ∈ t, (localDiscrFactor v : ℝ) := by
    rw [← Nat.cast_finprod', hfin_nat, Nat.cast_prod]
  rw [hfin_sqrt, ← finprod_cast_localDiscrFactor F, hfin_real,
    Real.sqrt_prod _ (fun v _ ↦ Nat.cast_nonneg _)]

end GlobalFactorization

section PrimeToS

variable (F : Type*) [Field F] [NumberField F]

/-- The prime-to-`S` part of `|disc(F/ℚ)|`, defined as the product of the local discriminant
factors over all finite places of `F` outside `S`. -/
def primeToSDiscr (S : Finset (HeightOneSpectrum (𝓞 F))) : ℕ :=
  ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, localDiscrFactor v.1

/-- Definitional formula for `primeToSDiscr`. -/
theorem primeToSDiscr_def (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeToSDiscr F S =
      ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, localDiscrFactor v.1 := by
  rw [primeToSDiscr]

variable {F}

private lemma hasFiniteMulSupport_primeToS (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.HasFiniteMulSupport
      (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ localDiscrFactor v.1) :=
  (hasFiniteMulSupport_localDiscrFactor (F := F)).preimage Subtype.val_injective.injOn

/-- The product of the local discriminant factors over `S` times the prime-to-`S` discriminant
equals `|disc(F/ℚ)|`. -/
theorem prod_S_mul_primeToSDiscr_eq_natAbs_discr
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (∏ v ∈ S, localDiscrFactor v) * primeToSDiscr F S = (NumberField.discr F).natAbs := by
  rw [← finprod_localDiscrFactor_eq_natAbs_discr F, primeToSDiscr,
    finprod_subtype_eq_finprod_cond, ← finprod_mem_coe_finset]
  have h := finprod_mem_mul_sdiff' (f := localDiscrFactor (F := F))
    (s := (S : Set (HeightOneSpectrum (𝓞 F)))) (t := Set.univ)
    (Set.subset_univ _) ((hasFiniteMulSupport_localDiscrFactor (F := F)).inter_of_right _)
  rw [finprod_mem_univ] at h
  convert h using 2
  refine finprod_congr fun v ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and]

/-- The prime-to-`S` part of `|disc(F/ℚ)|` is strictly positive. -/
theorem primeToSDiscr_pos (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 < primeToSDiscr F S := by
  have hprod := prod_S_mul_primeToSDiscr_eq_natAbs_discr S
  have hdiscr : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  exact Nat.pos_of_mul_pos_left (hprod.symm ▸ hdiscr)

/-- Multiplying `|disc(F/ℚ)|^{1/2}` by the inverse square roots of the local discriminant factors
at places in `S` yields the square root of the prime-to-`S` discriminant. -/
theorem sqrt_abs_discr_mul_prod_inv_sqrt_eq_sqrt_primeToSDiscr
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Real.sqrt |(NumberField.discr F : ℝ)| *
        ∏ v ∈ S, (Real.sqrt (localDiscrFactor v : ℝ))⁻¹ =
      Real.sqrt (primeToSDiscr F S : ℝ) := by
  have hprod_real :
      (∏ v ∈ S, (localDiscrFactor v : ℝ)) * (primeToSDiscr F S : ℝ) =
        |(NumberField.discr F : ℝ)| := by
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (prod_S_mul_primeToSDiscr_eq_natAbs_discr S)
    simpa [Nat.cast_mul, Nat.cast_prod, cast_natAbs_discr F] using h
  have hS_pos : 0 < ∏ v ∈ S, Real.sqrt (localDiscrFactor v : ℝ) :=
    Finset.prod_pos fun v _ ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (localDiscrFactor_pos v))
  rw [← hprod_real, Real.sqrt_mul (Finset.prod_nonneg fun v _ ↦ Nat.cast_nonneg _),
    Real.sqrt_prod _ (fun v _ ↦ Nat.cast_nonneg _), Finset.prod_inv_distrib,
    mul_right_comm, mul_inv_cancel₀ hS_pos.ne', one_mul]

/-- The `ENNReal` form of the prime-to-`S` square-root discriminant factorization. -/
theorem ennreal_sqrt_abs_discr_mul_prod_inv_sqrt_eq_sqrt_primeToSDiscr
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ENNReal.ofReal (Real.sqrt |(NumberField.discr F : ℝ)|) *
        ∏ v ∈ S, ENNReal.ofReal (Real.sqrt ((localDiscrFactor v : ℝ)⁻¹)) =
      ENNReal.ofReal (Real.sqrt (primeToSDiscr F S : ℝ)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  simpa only [Real.sqrt_inv] using sqrt_abs_discr_mul_prod_inv_sqrt_eq_sqrt_primeToSDiscr S

/-- The prime-to-`S` discriminant equals `1` if and only if every prime ideal dividing the different
ideal belongs to `S`. -/
theorem primeToSDiscr_eq_one_iff (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeToSDiscr F S = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S := by
  classical
  have hsupp : (Function.mulSupport
      (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ localDiscrFactor v.1)).Finite :=
    hasFiniteMulSupport_primeToS S
  have hfin : primeToSDiscr F S = ∏ v ∈ hsupp.toFinset, localDiscrFactor v.1 :=
    finprod_eq_prod _ hsupp
  rw [hfin, Finset.prod_eq_one_iff]
  constructor
  · intro h v hv
    by_contra hvS
    have hmem : (⟨v, hvS⟩ : {w : HeightOneSpectrum (𝓞 F) // w ∉ S}) ∈ hsupp.toFinset := by
      rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, ne_eq, localDiscrFactor_eq_one_iff,
        multiplicity_differentIdeal_eq_zero_iff, not_not]
      exact hv
    have h1 := h ⟨v, hvS⟩ hmem
    rw [localDiscrFactor_eq_one_iff, multiplicity_differentIdeal_eq_zero_iff] at h1
    exact h1 hv
  · intro h v _
    rw [localDiscrFactor_eq_one_iff, multiplicity_differentIdeal_eq_zero_iff]
    intro hdvd
    exact v.2 (h v.1 hdvd)

/-- The prime-to-`S` discriminant equals `1` if and only if every finite place of `F` that ramifies
over `ℤ` belongs to `S`. -/
theorem primeToSDiscr_eq_one_iff_ramified_subset (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeToSDiscr F S = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 F), 1 < v.asIdeal.ramificationIdx ℤ → v ∈ S := by
  rw [primeToSDiscr_eq_one_iff]
  refine forall_congr' fun v ↦ ?_
  have hpos : 0 < v.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ v.asIdeal
  have hr : v.asIdeal ∣ differentIdeal ℤ (𝓞 F) ↔ 1 < v.asIdeal.ramificationIdx ℤ := by
    rw [← not_iff_not, not_lt, ← multiplicity_differentIdeal_eq_zero_iff,
      ← localDiscrFactor_eq_one_iff, localDiscrFactor_eq_one_iff_ramificationIdx_eq_one]
    omega
  exact imp_congr_left hr

/-- The square root of the prime-to-`S` discriminant equals `1` if and only if every finite place of
`F` that ramifies over `ℤ` belongs to `S`. -/
theorem sqrt_primeToSDiscr_eq_one_iff (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Real.sqrt (primeToSDiscr F S : ℝ) = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 F), 1 < v.asIdeal.ramificationIdx ℤ → v ∈ S := by
  rw [← primeToSDiscr_eq_one_iff_ramified_subset]
  constructor
  · intro h
    have hsq : (primeToSDiscr F S : ℝ) = 1 := by
      have := congrArg (fun x : ℝ ↦ x ^ 2) h
      simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using this
    exact_mod_cast hsq
  · intro h
    rw [h, Nat.cast_one, Real.sqrt_one]

end PrimeToS

section Witnesses

/-- Over `ℚ`, the prime-to-`S` discriminant is `1` for every finite set `S` of finite places. -/
theorem primeToSDiscr_rat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    primeToSDiscr ℚ S = 1 := by
  have h := prod_S_mul_primeToSDiscr_eq_natAbs_discr (F := ℚ) S
  rw [NumberField.discr_rat] at h
  exact Nat.eq_one_of_mul_eq_one_left h

/-- Taking `S = ∅` recovers the full absolute discriminant `|disc(F/ℚ)|`. -/
theorem primeToSDiscr_empty (F : Type*) [Field F] [NumberField F] :
    primeToSDiscr F ∅ = (NumberField.discr F).natAbs := by
  have h := prod_S_mul_primeToSDiscr_eq_natAbs_discr (F := F) ∅
  simpa using h

/-- For every number field `F`, there exists a finite set `S` of finite places such that the
prime-to-`S` discriminant equals `1`. -/
theorem exists_finset_primeToSDiscr_eq_one (F : Type*) [Field F] [NumberField F] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), primeToSDiscr F S = 1 := by
  classical
  have hsupp : (Function.mulSupport (localDiscrFactor (F := F))).Finite :=
    hasFiniteMulSupport_localDiscrFactor
  refine ⟨hsupp.toFinset, ?_⟩
  rw [primeToSDiscr_eq_one_iff]
  intro v hv
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, ne_eq, localDiscrFactor_eq_one_iff,
    multiplicity_differentIdeal_eq_zero_iff, not_not]
  exact hv

/-- When `1 < |disc(F/ℚ)|`, the empty-set prime-to-`S` discriminant is different from `1`. -/
theorem primeToSDiscr_empty_ne_one_of_one_lt_natAbs_discr (F : Type*) [Field F] [NumberField F]
    (h : 1 < (NumberField.discr F).natAbs) :
    primeToSDiscr F ∅ ≠ 1 := by
  rw [primeToSDiscr_empty]
  exact h.ne'

/-- For the Gaussian rationals `CyclotomicField 4 ℚ`, the empty-set prime-to-`S` discriminant
equals `4` and in particular is not `1`. -/
theorem primeToSDiscr_cyclotomicField_four_empty :
    primeToSDiscr (CyclotomicField 4 ℚ) ∅ = 4 ∧
      primeToSDiscr (CyclotomicField 4 ℚ) ∅ ≠ 1 := by
  have hdiscr : NumberField.discr (CyclotomicField 4 ℚ) = -4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have h := IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 (CyclotomicField 4 ℚ)
    norm_num at h
    exact h
  rw [primeToSDiscr_empty, hdiscr]
  decide

end Witnesses

end AdelicAnalysis
