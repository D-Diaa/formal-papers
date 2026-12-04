module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PaperLib.NumberTheory.NumberField.RegularSpecialization
public import TauCeti.NumberTheory.NumberField.AutomorphismAction

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.NumberField.FrobeniusSpecializationDensity
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Coherent Serre Frobenius Specialization and Dèbes Proper-Quotient Bound

This module proves unconditionally that every integral monic regular Galois model `f : (ℤ[X])[X]`
for a group `G` over `ℚ` admits a coherent family `e` of Galois identifications simultaneously
satisfying Serre's Frobenius specialization property (`PaperLib.HasSerreFrobeniusSpecialization`)
and Dèbes's proper-quotient distinct-specialization bound with exact exponent `1 / 2`
(`PaperLib.HasDebesQuotientBound`).

## Main definitions

* `PaperLib.HasSerreFrobeniusSpecialization`: Serre's Frobenius specialization property for
  `G`-Galois specializations `t₀ : ℤ`.
* `PaperLib.HasDebesFieldBound`: Dèbes's `O(√T log T)` fiber bound for isomorphic specialized
  splitting fields over `[-T, T]`.
* `PaperLib.HasDebesQuotientBound`: Dèbes's `O(√T log T)` fiber bound across all proper normal
  quotient subfields over `[-T, T]`.

## Main results

* `PaperLib.large_sieve_sqrt_log_bound_avoid_bad_primes`: uniform Montgomery large-sieve
  `O(√T log T)` upper bound allowing up to `A * log T` excluded bad primes.
* `PaperLib.hasSerreFrobeniusSpecialization_def`, `PaperLib.hasDebesFieldBound_def`,
  `PaperLib.hasDebesQuotientBound_def`: definitional unfoldings of the specialization predicates.
* `PaperLib.hasDebesQuotientBound_of_subsingleton`: triviality of `HasDebesQuotientBound` for
  subsingleton groups.
* `PaperLib.HasDebesQuotientBound.hasDebesFieldBound`: specialization of `HasDebesQuotientBound`
  at `N = ⊥` yielding `HasDebesFieldBound`.
* `PaperLib.HasDebesQuotientBound.exists_pairwise_nonisomorphic_subset`: extraction of pairwise
  non-isomorphic quotient-subfield subsets of cardinality at least `|H| / (C * √T * log T)`.
* `PaperLib.exists_hasSerreFrobenius_and_hasDebesQuotient_of_isRegularGaloisModel`: unconditional
  proof of coherent Serre Frobenius specialization and Dèbes's proper-quotient bound.

## References

* P. Dèbes (2017), "On the Malle conjecture and the self-twisted cover", *Israel J. Math.*
  **218**, no. 1, 101–131, Theorem 1.3 (DOI: `10.1007/s11856-017-1461-7`).
* W. Duke (2003), "Extreme Values of Artin L-Functions and Class Numbers", *Compositio Math.*
  **136**, no. 1, 103–115, Proposition 3 (DOI: `10.1023/A:1022695505997`).
* J.-P. Serre (2008), *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics **1**,
  A K Peters/CRC Press (eBook 2011; DOI: `10.1201/b10588`), Ch. 3.
* H. L. Montgomery (1968), "A note on the large sieve", *J. London Math. Soc.* **43**, 93–98
  (DOI: `10.1112/jlms/s1-43.1.93`).
-/

public section

open Finset IsDedekindDomain NumberField Polynomial
open scoped BigOperators IntermediateField NumberField

namespace PaperLib

/-! ### 1. Number-Field Quotient Frobenius Equivalence -/

section NumberFieldFrobenius

private lemma isArithFrobAt_restrictNormal {E : Type*} [Field E] [NumberField E]
    (K : IntermediateField ℚ E) [Normal ℚ K]
    {Q : Ideal (𝓞 E)} {frob : E ≃ₐ[ℚ] E} (hfrob : IsArithFrobAt (𝓞 ℚ) frob Q) :
    IsArithFrobAt (𝓞 ℚ) (frob.restrictNormal K) (Q.under (𝓞 K)) := by
  intro x
  have hunder : (Q.under (𝓞 K)).under (𝓞 ℚ) = Q.under (𝓞 ℚ) := by
    ext r
    simp only [Ideal.mem_under, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) (𝓞 E)]
  rw [hunder, MulSemiringAction.toAlgHom_apply, Ideal.mem_under, map_sub, map_pow]
  have hsmul : algebraMap (𝓞 K) (𝓞 E) ((frob.restrictNormal K) • x) =
      frob • (algebraMap (𝓞 K) (𝓞 E) x) := by
    apply Subtype.ext
    change ((((frob.restrictNormal K) • x : 𝓞 K) : K) : E) =
      ((frob • (algebraMap (𝓞 K) (𝓞 E) x) : 𝓞 E) : E)
    have h1 : (((frob.restrictNormal K) • x : 𝓞 K) : K) = (frob.restrictNormal K) (x : K) := rfl
    have h2 : ((frob • (algebraMap (𝓞 K) (𝓞 E) x) : 𝓞 E) : E) =
        frob ((x : K) : E) := rfl
    rw [h1, h2]
    exact AlgEquiv.restrictNormal_commutes frob K (x : K)
  rw [hsmul]
  exact hfrob (algebraMap (𝓞 K) (𝓞 E) x)

private lemma mem_normalSubgroup_iff_of_fixedField_algEquiv {G : Type*} [Group G]
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [IsGalois ℚ E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₂]
    (e₁ : (E₁ ≃ₐ[ℚ] E₁) ≃* G) (e₂ : (E₂ ≃ₐ[ℚ] E₂) ≃* G)
    (N : Subgroup G) [N.Normal]
    (ψ : IntermediateField.fixedField (N.comap e₁.toMonoidHom) ≃ₐ[ℚ]
      IntermediateField.fixedField (N.comap e₂.toMonoidHom))
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)}
    (hunram₁ : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ E₁)
    (Q₁ : HeightOneSpectrum (𝓞 E₁)) (hQ₁ : Q₁.asIdeal.LiesOver 𝔭.asIdeal)
    (Q₂ : HeightOneSpectrum (𝓞 E₂)) (hQ₂ : Q₂.asIdeal.LiesOver 𝔭.asIdeal)
    {frob₁ : E₁ ≃ₐ[ℚ] E₁} (hfrob₁ : IsArithFrobAt (𝓞 ℚ) frob₁ Q₁.asIdeal)
    {frob₂ : E₂ ≃ₐ[ℚ] E₂} (hfrob₂ : IsArithFrobAt (𝓞 ℚ) frob₂ Q₂.asIdeal) :
    e₁ frob₁ ∈ N ↔ e₂ frob₂ ∈ N := by
  have _ := hQ₁
  have _ := hQ₂
  let H₁ : Subgroup (E₁ ≃ₐ[ℚ] E₁) := N.comap e₁.toMonoidHom
  let H₂ : Subgroup (E₂ ≃ₐ[ℚ] E₂) := N.comap e₂.toMonoidHom
  let K₁ := IntermediateField.fixedField H₁
  let K₂ := IntermediateField.fixedField H₂
  have _ : H₁.Normal := Subgroup.Normal.comap inferInstance e₁.toMonoidHom
  have _ : H₂.Normal := Subgroup.Normal.comap inferInstance e₂.toMonoidHom
  have _ : IsGalois ℚ K₁ := IsGalois.of_fixedField_normal_subgroup H₁
  have _ : IsGalois ℚ K₂ := IsGalois.of_fixedField_normal_subgroup H₂
  let _ : NumberField K₁ := NumberField.of_module_finite ℚ K₁
  let _ : NumberField K₂ := NumberField.of_module_finite ℚ K₂
  let r₁ : K₁ ≃ₐ[ℚ] K₁ := frob₁.restrictNormal K₁
  let r₂ : K₂ ≃ₐ[ℚ] K₂ := frob₂.restrictNormal K₂
  let q₁ : Ideal (𝓞 K₁) := Q₁.asIdeal.under (𝓞 K₁)
  let q₂ : Ideal (𝓞 K₂) := Q₂.asIdeal.under (𝓞 K₂)
  have _ : q₁.IsPrime := Ideal.IsPrime.under (𝓞 K₁) Q₁.asIdeal
  have _ : q₂.IsPrime := Ideal.IsPrime.under (𝓞 K₂) Q₂.asIdeal
  have _ : q₁.LiesOver 𝔭.asIdeal := by
    constructor
    have h1 : q₁.under (𝓞 ℚ) = Q₁.asIdeal.under (𝓞 ℚ) := by
      ext r; simp only [q₁, Ideal.mem_under, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K₁) (𝓞 E₁)]
    rw [h1]
    exact Ideal.LiesOver.over (p := 𝔭.asIdeal) (P := Q₁.asIdeal)
  have _ : q₂.LiesOver 𝔭.asIdeal := by
    constructor
    have h1 : q₂.under (𝓞 ℚ) = Q₂.asIdeal.under (𝓞 ℚ) := by
      ext r; simp only [q₂, Ideal.mem_under, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K₂) (𝓞 E₂)]
    rw [h1]
    exact Ideal.LiesOver.over (p := 𝔭.asIdeal) (P := Q₂.asIdeal)
  have hr₁ : IsArithFrobAt (𝓞 ℚ) r₁ q₁ := isArithFrobAt_restrictNormal K₁ hfrob₁
  have hr₂ : IsArithFrobAt (𝓞 ℚ) r₂ q₂ := isArithFrobAt_restrictNormal K₂ hfrob₂
  let r₂' : K₁ ≃ₐ[ℚ] K₁ := AlgEquiv.autCongr ψ.symm r₂
  let q₂' : Ideal (𝓞 K₁) := q₂.comap (NumberField.RingOfIntegers.mapAlgEquiv ψ.symm).symm
  have _ : q₂'.IsPrime := Ideal.IsPrime.comap _
  have _ : q₂'.LiesOver 𝔭.asIdeal := by
    constructor
    have h1 : q₂'.under (𝓞 ℚ) = q₂.under (𝓞 ℚ) := by
      ext x
      simp only [q₂', Ideal.mem_comap]
      have hcomm : (NumberField.RingOfIntegers.mapAlgEquiv ψ.symm).symm
          (algebraMap (𝓞 ℚ) (𝓞 K₁) x) = algebraMap (𝓞 ℚ) (𝓞 K₂) x := by
        apply Subtype.ext
        change (ψ (algebraMap ℚ K₁ x) : K₂) = algebraMap ℚ K₂ x
        exact ψ.commutes x
      rw [hcomm]
    rw [h1]
    exact Ideal.LiesOver.over (p := 𝔭.asIdeal) (P := q₂)
  have hr₂' : IsArithFrobAt (𝓞 ℚ) r₂' q₂' := AlgEquiv.isArithFrobAt_autCongr ψ.symm hr₂
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔭.asIdeal q₂' q₁ (K₁ ≃ₐ[ℚ] K₁)
  have hconj : IsArithFrobAt (𝓞 ℚ) (τ * r₂' * τ⁻¹) q₁ := hτ ▸ hr₂'.conj τ
  have hunram_K₁ : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K₁ := fun hmem ↦
    hunram₁ (NumberField.Chebotarev.ramifiedPrimes_subset_ramifiedPrimes (K := ℚ) (L := K₁)
      (M := E₁) hmem)
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) q₁ := by
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hunram_K₁
    exact hunram_K₁ q₁
  have hreq : τ * r₂' * τ⁻¹ = r₁ :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hconj hr₁
  have hr_iff : r₁ = 1 ↔ r₂ = 1 := by
    rw [← hreq]
    constructor
    · intro h1
      have h2 : r₂' = 1 := by
        have h3 : τ * r₂' = τ := by
          calc τ * r₂' = (τ * r₂' * τ⁻¹) * τ := by group
            _ = 1 * τ := by rw [h1]
            _ = τ := one_mul τ
        exact mul_left_cancel (h3.trans (mul_one τ).symm)
      exact (AlgEquiv.autCongr ψ.symm).injective (h2.trans (map_one _).symm)
    · intro h2
      have h3 : r₂' = 1 := by rw [show r₂' = AlgEquiv.autCongr ψ.symm r₂ from rfl, h2, map_one]
      rw [h3]; group
  have hmem₁ : e₁ frob₁ ∈ N ↔ r₁ = 1 := by
    change frob₁ ∈ H₁ ↔ r₁ = 1
    rw [← IntermediateField.fixingSubgroup_fixedField (H := H₁)]
    constructor
    · intro hf
      ext x
      have hx : frob₁ (x : E₁) = (x : E₁) := hf x
      exact (AlgEquiv.restrictNormal_commutes frob₁ K₁ x).trans hx
    · intro h1 x
      have h2 := congrArg Subtype.val (AlgEquiv.congr_fun h1 x)
      exact (AlgEquiv.restrictNormal_commutes frob₁ K₁ x).symm.trans h2
  have hmem₂ : e₂ frob₂ ∈ N ↔ r₂ = 1 := by
    change frob₂ ∈ H₂ ↔ r₂ = 1
    rw [← IntermediateField.fixingSubgroup_fixedField (H := H₂)]
    constructor
    · intro hf
      ext x
      have hx : frob₂ (x : E₂) = (x : E₂) := hf x
      exact (AlgEquiv.restrictNormal_commutes frob₂ K₂ x).trans hx
    · intro h1 x
      have h2 := congrArg Subtype.val (AlgEquiv.congr_fun h1 x)
      exact (AlgEquiv.restrictNormal_commutes frob₂ K₂ x).symm.trans h2
  rw [hmem₁, hmem₂, hr_iff]

end NumberFieldFrobenius

/-! ### 2. Large Sieve Allowing `O(log T)` Excluded Primes -/

section LargeSieveWithBadPrimes

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']
    ring
  have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

private lemma log_sq_le_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx8_pos : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hx8_pos
  rw [Real.log_rpow hx_pos] at h1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have hsq : (Real.log x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  calc (Real.log x) ^ 2
      ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 := hsq
    _ = 64 * (x ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := by ring
    _ = 64 * x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num

/-- **Uniform Montgomery large-sieve `O(√T log T)` bound with excluded bad primes**:
given `p₀ : ℕ`, `0 < c < 1`, and `A ≥ 0`, there exists `C > 0` such that for every `T ≥ 2`,
every finite set `B` of at most `A * log T` excluded primes, and every `S ⊆ [1, T]`
avoiding at least `c * p` residue classes modulo every prime `p ≥ p₀` outside `B`, we have
`S.card ≤ C * √T * log T`. -/
theorem large_sieve_sqrt_log_bound_avoid_bad_primes (p₀ : ℕ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 2 ≤ T →
      ∀ (B : Finset ℕ) (S : Finset ℕ),
        (B.card : ℝ) ≤ A * Real.log (T : ℝ) →
        (∀ t ∈ S, 1 ≤ t ∧ t ≤ T) →
        (∀ p : ℕ, p.Prime → p₀ ≤ p → p ∉ B →
          c * (p : ℝ) ≤ (({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard : ℝ)) →
        (S.card : ℝ) ≤ C * Real.sqrt T * Real.log T := by
  classical
  let p₁ : ℕ := max p₀ (max 4 (Nat.ceil (2 / c) + 1))
  have hp₁_p₀ : p₀ ≤ p₁ := le_max_left _ _
  have hp₁_4 : 4 ≤ p₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp₁_c : 2 / c ≤ (p₁ : ℝ) := by
    have h1 : Nat.ceil (2 / c) ≤ p₁ :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (Nat.le_ceil (2 / c)).trans (by exact_mod_cast h1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M_th : ℝ := 16 * ((p₁ : ℝ) + A) * 128 / Real.log 2 + 4
  have hM_pos : 0 < M_th := by positivity
  let T₀ : ℕ := max (max 16 (p₁ ^ 2)) (Nat.ceil (M_th ^ (4 : ℕ)) + 1)
  let C_small : ℝ := (T₀ : ℝ) / (Real.sqrt 2 * Real.log 2)
  let C_big : ℝ := ((1 + Real.pi) * 32) / (c * Real.log 2)
  let C : ℝ := max C_small C_big + 1
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ max C_small C_big := le_trans (by positivity) (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun T hT B S hB_card hS_range havoid ↦ ?_⟩
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hsqrtT_ge : Real.sqrt 2 ≤ Real.sqrt (T : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le hlog2_pos hlogT_ge
  by_cases hT_lt : T < T₀
  · have hS_sub : S ⊆ Finset.Icc 1 T := fun t ht ↦ Finset.mem_Icc.mpr (hS_range t ht)
    have hcard_le : (S.card : ℝ) ≤ (T₀ : ℝ) := by
      have h1 : S.card ≤ T := (Finset.card_le_card hS_sub).trans (by simp)
      exact_mod_cast h1.trans hT_lt.le
    have hden_le : Real.sqrt 2 * Real.log 2 ≤ Real.sqrt (T : ℝ) * Real.log (T : ℝ) :=
      mul_le_mul hsqrtT_ge hlogT_ge hlog2_pos.le (Real.sqrt_nonneg _)
    have hC_ge : C_small ≤ C := (le_max_left _ _).trans (by linarith)
    calc (S.card : ℝ)
        ≤ (T₀ : ℝ) := hcard_le
      _ = C_small * (Real.sqrt 2 * Real.log 2) := by
          dsimp [C_small]
          field_simp [hsqrt2_pos.ne', hlog2_pos.ne']
      _ ≤ C_small * (Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ C * (Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (Real.sqrt_nonneg _) hlogT_pos.le)
      _ = C * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by ring
  push Not at hT_lt
  let Q : ℕ := Nat.sqrt T
  have hQ_ge_p₁ : p₁ ≤ Q := Nat.le_sqrt.mpr (by
    have h1 : p₁ ^ 2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_lt
    simpa [sq] using h1)
  have hQ_ge_4 : 4 ≤ Q := hp₁_4.trans hQ_ge_p₁
  have hQ_ge_1 : 1 ≤ Q := by omega
  have hQ_sq_le : (Q : ℝ) ^ 2 ≤ (T : ℝ) := by
    have h1 : Q * Q ≤ T := Nat.sqrt_le T
    exact_mod_cast (by simpa [sq] using h1 : Q ^ 2 ≤ T)
  have hQ_ge_half_sqrt : Real.sqrt (T : ℝ) / 2 ≤ (Q : ℝ) := by
    have hlt : T < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt T
    have hltR : (T : ℝ) < ((Q : ℝ) + 1) ^ 2 := by
      exact_mod_cast (by simpa [sq] using hlt : T < (Q + 1) ^ 2)
    have hsqrt_le : Real.sqrt (T : ℝ) ≤ (Q : ℝ) + 1 := by
      have h1 := Real.sqrt_le_sqrt hltR.le
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_1
    linarith
  let A_int : Finset ℤ := S.image (fun t : ℕ ↦ (t : ℤ))
  have hcard_A : A_int.card = S.card :=
    Finset.card_image_of_injective S Nat.cast_injective
  let ω : ℕ → ℕ := fun p ↦ if p₁ ≤ p ∧ p ∉ B then Nat.floor (c * (p : ℝ)) else 0
  have hω_lt : ∀ p : ℕ, p.Prime → ω p < p := fun p hp ↦ by
    dsimp [ω]
    split_ifs with hge
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hlt : c * (p : ℝ) < (p : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt
    · exact hp.pos
  have hSifted : LargeSieve.IsSiftedUpTo 0 T Q ω A_int := by
    rw [LargeSieve.isSiftedUpTo_iff]
    refine ⟨?_, ?_⟩
    · intro n hn
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
      have htr := hS_range t ht
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro p _ hp
      refine ⟨hω_lt p hp, ?_⟩
      dsimp [ω]
      split_ifs with hcond
      · have h_av : c * (p : ℝ) ≤
            (({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard : ℝ) :=
          havoid p hp (hp₁_p₀.trans hcond.1) hcond.2
        have hsub : {a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a} ⊆
            {a : ZMod p | ∀ n ∈ A_int, (n : ZMod p) ≠ a} := by
          intro a ha n hn
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
          simpa using ha t ht
        have hfin : ({a : ZMod p | ∀ n ∈ A_int, (n : ZMod p) ≠ a}).Finite := by
          have : NeZero p := ⟨hp.ne_zero⟩
          exact Set.toFinite _
        have hle_ncard : ({a : ZMod p | ∀ t ∈ S, (t : ZMod p) ≠ a}).ncard ≤
            Nat.card {h : ZMod p // ∀ n ∈ A_int, (n : ZMod p) ≠ h} := by
          change _ ≤ ({a : ZMod p | ∀ n ∈ A_int, (n : ZMod p) ≠ a}).ncard
          exact Set.ncard_le_ncard hsub hfin
        exact (Nat.floor_le_of_le h_av).trans hle_ncard
      · exact Nat.zero_le _
  have hLS := LargeSieve.montgomery_arithmetic_large_sieve (by omega : 1 ≤ T) hQ_ge_1 hSifted
  let P_set : Finset ℕ := ((Finset.Icc p₁ Q).filter Nat.Prime) \ B
  have hP_sub : P_set ⊆ (Finset.Icc 1 Q).filter Squarefree := by
    intro p hp
    have hp1 := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp1
    have h1 := (Finset.mem_Icc.mp hpI).1
    have hQ := (Finset.mem_Icc.mp hpI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hQ⟩, hpP.squarefree⟩
  have hdenom_ge_sum :
      ∑ p ∈ P_set, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) ≤
        LargeSieve.largeSieveDenom Q ω := by
    rw [LargeSieve.largeSieveDenom_def]
    have hnn : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        0 ≤ ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := fun q _ ↦ by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hlt : (ω p : ℝ) < (p : ℝ) := by exact_mod_cast hω_lt p hpP
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun q hq _ ↦ hnn q hq
    refine le_trans ?_ hsum_le
    refine le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hpP : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    rw [hpP.primeFactors, Finset.prod_singleton]
  have hterm_ge : ∀ p ∈ P_set,
      c / 2 ≤ (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := fun p hp ↦ by
    obtain ⟨hp1, hpNotB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp1
    have hp_ge : p₁ ≤ p := (Finset.mem_Icc.mp hpI).1
    have hcp_ge2 : 2 ≤ c * (p : ℝ) := by
      have hp_R : (p₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      have h1 : (2 / c) ≤ (p : ℝ) := hp₁_c.trans hp_R
      have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at h2
    have hω_eq : ω p = Nat.floor (c * (p : ℝ)) := by
      simp only [ω, hp_ge, hpNotB, not_false_eq_true, and_self, ↓reduceIte]
    have hω_ge : (c / 2) * (p : ℝ) ≤ (ω p : ℝ) := by
      rw [hω_eq]
      have hlt : c * (p : ℝ) - 1 < (Nat.floor (c * (p : ℝ)) : ℝ) :=
        Nat.sub_one_lt_floor (c * (p : ℝ))
      linarith
    have hden_pos : 0 < (p : ℝ) - (ω p : ℝ) := by
      have hlt : (ω p : ℝ) < (p : ℝ) := by exact_mod_cast hω_lt p hpP
      linarith
    have hden_le : (p : ℝ) - (ω p : ℝ) ≤ (p : ℝ) := by
      have hnn : (0 : ℝ) ≤ (ω p : ℝ) := Nat.cast_nonneg _
      linarith
    rw [le_div_iff₀ hden_pos]
    calc (c / 2) * ((p : ℝ) - (ω p : ℝ))
        ≤ (c / 2) * (p : ℝ) := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ (ω p : ℝ) := hω_ge
  have hlogQ_pos : 0 < Real.log (Q : ℝ) :=
    Real.log_pos (by have h4 : (4 : ℝ) ≤ Q := Nat.ofNat_le_cast.mpr hQ_ge_4; linarith)
  have hpi_Q : (Real.log 2 / 4) * ((Q : ℝ) / Real.log (Q : ℝ)) ≤ (Nat.primeCounting Q : ℝ) := by
    have hcheb : (Q : ℝ) * Real.log 2 / Real.log (Q : ℝ) ≤ (Nat.primeCounting Q : ℝ) :=
      Chebyshev.pi_ge_of_four_le hQ_ge_4
    have hnn : 0 ≤ (Q : ℝ) * Real.log 2 / Real.log (Q : ℝ) := by positivity
    have h1 : (Real.log 2 / 4) * ((Q : ℝ) / Real.log (Q : ℝ)) =
        ((Q : ℝ) * Real.log 2 / Real.log (Q : ℝ)) / 4 := by ring
    linarith
  have hcount_eq : ((Finset.Icc 1 Q).filter Nat.Prime).card = Nat.primeCounting Q := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hnQ⟩, hnp⟩; exact ⟨by omega, hnp⟩
    · rintro ⟨hnQ, hnp⟩; exact ⟨⟨hnp.one_le, by omega⟩, hnp⟩
  have hcard_Pset : (Nat.primeCounting Q : ℝ) - (p₁ : ℝ) - (B.card : ℝ) ≤ (P_set.card : ℝ) := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆
        (Finset.range p₁) ∪ ((Finset.Icc p₁ Q).filter Nat.Prime) := by
      intro p hp
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      have hQ := (Finset.mem_Icc.mp hpI).2
      by_cases hlt : p < p₁
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hQ⟩, hpP⟩)
    have h1 : Nat.primeCounting Q ≤ p₁ + ((Finset.Icc p₁ Q).filter Nat.Prime).card := by
      rw [← hcount_eq]
      calc ((Finset.Icc 1 Q).filter Nat.Prime).card
          ≤ ((Finset.range p₁) ∪ ((Finset.Icc p₁ Q).filter Nat.Prime)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range p₁).card + ((Finset.Icc p₁ Q).filter Nat.Prime).card :=
            Finset.card_union_le _ _
        _ = p₁ + ((Finset.Icc p₁ Q).filter Nat.Prime).card := by rw [Finset.card_range]
    have h2 : ((Finset.Icc p₁ Q).filter Nat.Prime).card ≤ P_set.card + B.card := by
      have hsub2 : (Finset.Icc p₁ Q).filter Nat.Prime ⊆ P_set ∪ B := by
        intro p hp
        by_cases hB : p ∈ B
        · exact Finset.mem_union_right _ hB
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hB⟩)
      exact (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    have h3 : Nat.primeCounting Q ≤ p₁ + P_set.card + B.card := by omega
    have h3R : (Nat.primeCounting Q : ℝ) ≤ (p₁ : ℝ) + (P_set.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast h3
    linarith
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (T : ℝ) := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hQ_le_T : (Q : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sqrt_le_self T
    exact Real.log_le_log hQ_pos hQ_le_T
  have hT_ge_16 : (16 : ℝ) ≤ (T : ℝ) := by
    have h1 : 16 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT_lt
    exact_mod_cast h1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT_rpow_ge : M_th < (T : ℝ) ^ (1 / 4 : ℝ) := by
    have hM4 : M_th ^ (4 : ℕ) < (T : ℝ) := by
      have h1 : Nat.ceil (M_th ^ (4 : ℕ)) < T :=
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hT_lt)
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    calc M_th ^ (4 : ℕ) < (T : ℝ) := hM4
      _ = ((T : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
  have hlogT_sq : (Real.log (T : ℝ)) ^ 2 ≤ 128 * (T : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := log_sq_le_rpow_quarter (x := (T : ℝ)) (by linarith)
    linarith [show (0 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) by positivity]
  have hsub_le_half : (p₁ : ℝ) + (B.card : ℝ) ≤
      (Real.log 2 / 8) * ((Q : ℝ) / Real.log (Q : ℝ)) := by
    have hlogT_ge1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
      have h16e : Real.exp 1 ≤ 16 := by
        have := Real.exp_one_lt_d9
        linarith
      have h1 : 1 ≤ Real.log 16 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) h16e
      have h2 : Real.log 16 ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) hT_ge_16
      linarith
    have hPB_le : (p₁ : ℝ) + (B.card : ℝ) ≤ ((p₁ : ℝ) + A) * Real.log (T : ℝ) := by
      have hp1_le : (p₁ : ℝ) ≤ (p₁ : ℝ) * Real.log (T : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlogT_ge1
      linarith
    have hQ_ge_rpow : Real.sqrt (T : ℝ) / 2 ≤ (Q : ℝ) := hQ_ge_half_sqrt
    have hsqrt_eq : Real.sqrt (T : ℝ) = (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; norm_num
    have h1 : ((p₁ : ℝ) + A) * (Real.log (T : ℝ)) ^ 2 ≤
        (Real.log 2 / 16) * Real.sqrt (T : ℝ) := by
      have hcoeff : ((p₁ : ℝ) + A) * 128 ≤ (Real.log 2 / 16) * M_th := by
        dsimp [M_th]
        field_simp [hlog2_pos.ne']
        nlinarith [hlog2_pos]
      calc ((p₁ : ℝ) + A) * (Real.log (T : ℝ)) ^ 2
          ≤ ((p₁ : ℝ) + A) * (128 * (T : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogT_sq (by positivity)
        _ = (((p₁ : ℝ) + A) * 128) * (T : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ ((Real.log 2 / 16) * M_th) * (T : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ ≤ ((Real.log 2 / 16) * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hT_rpow_ge.le (by positivity)
        _ = (Real.log 2 / 16) * ((T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (Real.log 2 / 16) * Real.sqrt (T : ℝ) := by rw [← hsqrt_eq]
    have h2 : ((p₁ : ℝ) + A) * Real.log (T : ℝ) * Real.log (Q : ℝ) ≤
        (Real.log 2 / 8) * (Q : ℝ) := by
      calc ((p₁ : ℝ) + A) * Real.log (T : ℝ) * Real.log (Q : ℝ)
          ≤ ((p₁ : ℝ) + A) * Real.log (T : ℝ) * Real.log (T : ℝ) :=
            mul_le_mul_of_nonneg_left hlogQ_le (by positivity)
        _ = ((p₁ : ℝ) + A) * (Real.log (T : ℝ)) ^ 2 := by ring
        _ ≤ (Real.log 2 / 16) * Real.sqrt (T : ℝ) := h1
        _ = (Real.log 2 / 8) * (Real.sqrt (T : ℝ) / 2) := by ring
        _ ≤ (Real.log 2 / 8) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_left hQ_ge_rpow (by positivity)
    rw [mul_div_assoc', le_div_iff₀ hlogQ_pos]
    calc ((p₁ : ℝ) + (B.card : ℝ)) * Real.log (Q : ℝ)
        ≤ (((p₁ : ℝ) + A) * Real.log (T : ℝ)) * Real.log (Q : ℝ) :=
          mul_le_mul_of_nonneg_right hPB_le hlogQ_pos.le
      _ ≤ (Real.log 2 / 8) * (Q : ℝ) := h2
  have hPset_ge : (Real.log 2 / 8) * ((Q : ℝ) / Real.log (Q : ℝ)) ≤ (P_set.card : ℝ) := by
    linarith
  have hdenom_ge : (c * Real.log 2 / 16) * ((Q : ℝ) / Real.log (Q : ℝ)) ≤
      LargeSieve.largeSieveDenom Q ω := by
    have hsum_ge : (c / 2) * (P_set.card : ℝ) ≤
        ∑ p ∈ P_set, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := by
      calc (c / 2) * (P_set.card : ℝ)
          = ∑ _p ∈ P_set, (c / 2) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P_set, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := Finset.sum_le_sum hterm_ge
    calc (c * Real.log 2 / 16) * ((Q : ℝ) / Real.log (Q : ℝ))
        = (c / 2) * ((Real.log 2 / 8) * ((Q : ℝ) / Real.log (Q : ℝ))) := by ring
      _ ≤ (c / 2) * (P_set.card : ℝ) := mul_le_mul_of_nonneg_left hPset_ge (by positivity)
      _ ≤ ∑ p ∈ P_set, (ω p : ℝ) / ((p : ℝ) - (ω p : ℝ)) := hsum_ge
      _ ≤ LargeSieve.largeSieveDenom Q ω := hdenom_ge_sum
  have hdenom_pos : 0 < LargeSieve.largeSieveDenom Q ω := by
    have h1 : 0 < (c * Real.log 2 / 16) * ((Q : ℝ) / Real.log (Q : ℝ)) := by positivity
    linarith
  have hnum_le : (Q : ℝ) ^ 2 + Real.pi * (T : ℝ) ≤ (1 + Real.pi) * (T : ℝ) := by
    nlinarith
  have hdiv_le : ((Q : ℝ) ^ 2 + Real.pi * (T : ℝ)) / LargeSieve.largeSieveDenom Q ω ≤
      C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
    rw [div_le_iff₀ hdenom_pos]
    have hsqrt_T_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg T)
    have hprod_ge : (T : ℝ) ≤
        2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) * ((Q : ℝ) / Real.log (Q : ℝ)) := by
      have h1 : Real.sqrt (T : ℝ) * Real.log (Q : ℝ) ≤
          2 * (Q : ℝ) * Real.log (T : ℝ) := by
        have h2 : Real.sqrt (T : ℝ) ≤ 2 * (Q : ℝ) := by linarith
        exact mul_le_mul h2 hlogQ_le hlogQ_pos.le (by positivity)
      have h2 : (T : ℝ) * Real.log (Q : ℝ) ≤
          2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) * (Q : ℝ) := by
        calc (T : ℝ) * Real.log (Q : ℝ)
            = Real.sqrt (T : ℝ) * (Real.sqrt (T : ℝ) * Real.log (Q : ℝ)) := by
                rw [← mul_assoc, hsqrt_T_sq]
          _ ≤ Real.sqrt (T : ℝ) * (2 * (Q : ℝ) * Real.log (T : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) * (Q : ℝ) := by ring
      rw [mul_div_assoc', le_div_iff₀ hlogQ_pos]
      exact h2
    have hCbig_nn : 0 ≤ C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hlogT_pos.le
    calc (Q : ℝ) ^ 2 + Real.pi * (T : ℝ)
        ≤ (1 + Real.pi) * (T : ℝ) := hnum_le
      _ ≤ (1 + Real.pi) *
            (2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) *
              ((Q : ℝ) / Real.log (Q : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) *
            ((c * Real.log 2 / 16) * ((Q : ℝ) / Real.log (Q : ℝ))) := by
          dsimp [C_big]
          field_simp [hc0.ne', hlog2_pos.ne']
          ring
      _ ≤ C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) *
            LargeSieve.largeSieveDenom Q ω :=
          mul_le_mul_of_nonneg_left hdenom_ge hCbig_nn
  have hS_le : (S.card : ℝ) ≤ C_big * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
    rw [← hcard_A]
    exact hLS.trans hdiv_le
  have hC_ge : C_big ≤ C := (le_max_right _ _).trans (by linarith)
  exact hS_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)) hlogT_pos.le)

private lemma card_primeFactors_le_log_div_log_two {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : 2 ^ n.primeFactors.card ≤ n := by
    have h1 : ∏ _p ∈ n.primeFactors, 2 ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [Finset.prod_const] at h1
    exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  have hpowR : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rwa [Real.log_pow] at hlog

end LargeSieveWithBadPrimes

/-! ### 3. Serre Frobenius Specialization and Dèbes Bounds -/

section SpecializationPredicates

/-- **Serre's Frobenius specialization property**: relative to a family `e` of Galois
identifications for `f : (ℤ[X])[X]`, there exists a prime threshold `lam` such that for every
prime `p ≥ lam` and every conjugacy class `c : ConjClasses G`, some residue class `a : ZMod p`
forces every `G`-Galois specialization `t₀ : ℤ` with `t₀ ≡ a (mod p)` to be unramified at every
prime `Q` above `p` and have arithmetic Frobenius conjugacy class `c` under `e`. -/
@[expose] def HasSerreFrobeniusSpecialization (f : (ℤ[X])[X]) (G : Type*) [Group G]
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G) : Prop :=
  ∃ lam : ℕ, ∀ (p : ℕ), p.Prime → lam ≤ p → ∀ (c : ConjClasses G),
    ∃ a : ZMod p, ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), (t₀ : ZMod p) = a →
      let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
        finiteDimensional_specSplittingField f t₀
      let _ : NumberField (specSplittingField f t₀) :=
        NumberField.of_module_finite ℚ (specSplittingField f t₀)
      let _ : IsGalois ℚ (specSplittingField f t₀) := isGalois_specSplittingField ht.1
      ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)), Ideal.absNorm 𝔭.asIdeal = p →
        ∀ (Q : HeightOneSpectrum (𝓞 (specSplittingField f t₀)))
          [Q.asIdeal.LiesOver 𝔭.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal ∧
          ∀ (frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀),
            IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal → ConjClasses.mk (e t₀ ht frob) = c

/-- Definitional unfolding of `PaperLib.HasSerreFrobeniusSpecialization`. -/
theorem hasSerreFrobeniusSpecialization_def (f : (ℤ[X])[X]) (G : Type*) [Group G]
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G) :
    HasSerreFrobeniusSpecialization f G e ↔
      ∃ lam : ℕ, ∀ (p : ℕ), p.Prime → lam ≤ p → ∀ (c : ConjClasses G),
        ∃ a : ZMod p, ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), (t₀ : ZMod p) = a →
          let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
            finiteDimensional_specSplittingField f t₀
          let _ : NumberField (specSplittingField f t₀) :=
            NumberField.of_module_finite ℚ (specSplittingField f t₀)
          let _ : IsGalois ℚ (specSplittingField f t₀) := isGalois_specSplittingField ht.1
          ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)), Ideal.absNorm 𝔭.asIdeal = p →
            ∀ (Q : HeightOneSpectrum (𝓞 (specSplittingField f t₀)))
              [Q.asIdeal.LiesOver 𝔭.asIdeal],
              Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal ∧
              ∀ (frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀),
                IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal → ConjClasses.mk (e t₀ ht frob) = c :=
  Iff.rfl

/-- **Dèbes's distinct-field bound** (Dèbes 2017, Theorem 1.3, exact exponent `1 / 2`): there
exists `C > 0` such that for every `T ≥ 2` and every `t₁ ∈ [-T, T]` with a `G`-Galois
specialization, at most `C * √T * log T` integers `t ∈ [-T, T]` have a `G`-Galois specialization
with splitting field isomorphic to `specSplittingField f t₁` over `ℚ`. -/
@[expose] def HasDebesFieldBound (f : (ℤ[X])[X]) (G : Type*) [Group G] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 2 ≤ T →
    ∀ (t₁ : ℤ), |t₁| ≤ (T : ℤ) → HasGaloisSpecialization f G t₁ →
      let _ : DecidablePred (fun t : ℤ ↦
          HasGaloisSpecialization f G t ∧
            Nonempty (specSplittingField f t ≃ₐ[ℚ] specSplittingField f t₁)) :=
        Classical.decPred _
      (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
          HasGaloisSpecialization f G t ∧
            Nonempty (specSplittingField f t ≃ₐ[ℚ] specSplittingField f t₁))).card : ℝ) ≤
        C * Real.sqrt T * Real.log T

/-- Definitional unfolding of `PaperLib.HasDebesFieldBound`. -/
theorem hasDebesFieldBound_def (f : (ℤ[X])[X]) (G : Type*) [Group G] :
    HasDebesFieldBound f G ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 2 ≤ T →
        ∀ (t₁ : ℤ), |t₁| ≤ (T : ℤ) → HasGaloisSpecialization f G t₁ →
          let _ : DecidablePred (fun t : ℤ ↦
              HasGaloisSpecialization f G t ∧
                Nonempty (specSplittingField f t ≃ₐ[ℚ] specSplittingField f t₁)) :=
            Classical.decPred _
          (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
              HasGaloisSpecialization f G t ∧
                Nonempty (specSplittingField f t ≃ₐ[ℚ]
                  specSplittingField f t₁))).card : ℝ) ≤
            C * Real.sqrt T * Real.log T :=
  Iff.rfl

/-- **Dèbes's proper-quotient bound** (Dèbes 2017, Theorem 1.3, exact exponent `1 / 2`): there
exists `C > 0` such that for every proper normal subgroup `N ⊴ G` (`N ≠ ⊤`), every `T ≥ 2`, and
every `t₁ ∈ [-T, T]` with a `G`-Galois specialization, at most `C * √T * log T` integers
`t ∈ [-T, T]` have a `G`-Galois specialization whose `N`-fixed subfield is `ℚ`-isomorphic to
that of `t₁`. -/
@[expose] def HasDebesQuotientBound (f : (ℤ[X])[X]) (G : Type*) [Group G]
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : Subgroup G), N.Normal → N ≠ ⊤ →
    ∀ (T : ℕ), 2 ≤ T →
    ∀ (t₁ : ℤ) (ht₁ : HasGaloisSpecialization f G t₁), |t₁| ≤ (T : ℤ) →
      let _ : DecidablePred (fun t : ℤ ↦
          ∃ ht : HasGaloisSpecialization f G t,
            Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
              IntermediateField.fixedField (N.comap (e t₁ ht₁).toMonoidHom))) :=
        Classical.decPred _
      (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
          ∃ ht : HasGaloisSpecialization f G t,
            Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
              IntermediateField.fixedField
                (N.comap (e t₁ ht₁).toMonoidHom)))).card : ℝ) ≤
        C * Real.sqrt T * Real.log T

/-- Definitional unfolding of `PaperLib.HasDebesQuotientBound`. -/
theorem hasDebesQuotientBound_def (f : (ℤ[X])[X]) (G : Type*) [Group G]
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G) :
    HasDebesQuotientBound f G e ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (N : Subgroup G), N.Normal → N ≠ ⊤ →
        ∀ (T : ℕ), 2 ≤ T →
        ∀ (t₁ : ℤ) (ht₁ : HasGaloisSpecialization f G t₁), |t₁| ≤ (T : ℤ) →
          let _ : DecidablePred (fun t : ℤ ↦
              ∃ ht : HasGaloisSpecialization f G t,
                Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
                  IntermediateField.fixedField (N.comap (e t₁ ht₁).toMonoidHom))) :=
            Classical.decPred _
          (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
              ∃ ht : HasGaloisSpecialization f G t,
                Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
                  IntermediateField.fixedField
                    (N.comap (e t₁ ht₁).toMonoidHom)))).card : ℝ) ≤
            C * Real.sqrt T * Real.log T :=
  Iff.rfl

/-- Any cover of a subsingleton group trivially satisfies Dèbes's proper-quotient bound, because
a subsingleton group has no proper normal subgroups. -/
@[simp]
theorem hasDebesQuotientBound_of_subsingleton {f : (ℤ[X])[X]} {G : Type*} [Group G]
    [Subsingleton G]
    (e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G) :
    HasDebesQuotientBound f G e :=
  ⟨1, one_pos, fun N _ hN_ne ↦
    (hN_ne (eq_top_iff.mpr fun g _ ↦ by
      rw [Subsingleton.elim g 1]; exact N.one_mem)).elim⟩

/-- For a nontrivial group `G`, Dèbes's proper-quotient bound implies the full-field bound
`PaperLib.HasDebesFieldBound` by specializing at the trivial normal subgroup `N = ⊥`. -/
theorem HasDebesQuotientBound.hasDebesFieldBound.{u} {f : (ℤ[X])[X]} {G : Type u} [Group G]
    [Nontrivial G]
    {e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G}
    (h : HasDebesQuotientBound f G e) : HasDebesFieldBound f G := by
  classical
  obtain ⟨C, hC_pos, hC⟩ := h
  refine ⟨C, hC_pos, fun T hT t₁ ht₁_le ht₁_spec ↦ ?_⟩
  have hq := hC ⊥ Subgroup.normal_bot bot_ne_top T hT t₁ ht₁_spec ht₁_le
  have htop : ∀ {t : ℤ} (ht : HasGaloisSpecialization f G t),
      IntermediateField.fixedField
        ((⊥ : Subgroup G).comap (e t ht).toMonoidHom) = ⊤ := fun ht ↦ by
    rw [show (⊥ : Subgroup G).comap (e _ ht).toMonoidHom = ⊥ by ext σ; simp]
    exact IntermediateField.fixedField_bot
  have hsub :
      (Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
        HasGaloisSpecialization f G t ∧
          Nonempty (specSplittingField f t ≃ₐ[ℚ] specSplittingField f t₁)) ⊆
      (Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
        ∃ ht : HasGaloisSpecialization f G t,
          Nonempty (IntermediateField.fixedField ((⊥ : Subgroup G).comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
            IntermediateField.fixedField
              ((⊥ : Subgroup G).comap (e t₁ ht₁_spec).toMonoidHom))) := by
    intro t ht_mem
    obtain ⟨htI, ht_spec, ⟨φ⟩⟩ := Finset.mem_filter.mp ht_mem
    refine Finset.mem_filter.mpr ⟨htI, ht_spec, ⟨?_⟩⟩
    exact (IntermediateField.equivOfEq (htop ht_spec)).trans
      ((IntermediateField.topEquiv.trans φ).trans
        (IntermediateField.topEquiv.symm.trans
          (IntermediateField.equivOfEq (htop ht₁_spec).symm)))
  have hcard :
      (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
          HasGaloisSpecialization f G t ∧
            Nonempty (specSplittingField f t ≃ₐ[ℚ] specSplittingField f t₁))).card : ℝ) ≤
        (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
          ∃ ht : HasGaloisSpecialization f G t,
            Nonempty (IntermediateField.fixedField
              ((⊥ : Subgroup G).comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
                IntermediateField.fixedField
                  ((⊥ : Subgroup G).comap (e t₁ ht₁_spec).toMonoidHom)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine le_trans ?_ hq
  convert hcard

/-- From Dèbes's proper-quotient bound, for any proper normal subgroup `N ⊴ G`, `T ≥ 2`, and
`H ⊆ Finset.Icc (-(T : ℤ)) T` of `G`-Galois specialization parameters, there exists a subset
`H' ⊆ H` whose `N`-fixed subfields are pairwise non-isomorphic over `ℚ` and whose cardinality
satisfies `(H.card : ℝ) / (C * √T * log T) ≤ (H'.card : ℝ)`. -/
theorem HasDebesQuotientBound.exists_pairwise_nonisomorphic_subset.{u}
    {f : (ℤ[X])[X]} {G : Type u} [Group G]
    {e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G}
    (h : HasDebesQuotientBound f G e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : Subgroup G), N.Normal → N ≠ ⊤ →
      ∀ (T : ℕ), 2 ≤ T →
      ∀ (H : Finset ℤ), H ⊆ Finset.Icc (-(T : ℤ)) T →
        (∀ t ∈ H, HasGaloisSpecialization f G t) →
        ∃ H' : Finset ℤ, H' ⊆ H ∧
          (∀ t₁ ∈ H', ∀ t₂ ∈ H', t₁ ≠ t₂ →
            ∀ (h₁ : HasGaloisSpecialization f G t₁) (h₂ : HasGaloisSpecialization f G t₂),
              IsEmpty (IntermediateField.fixedField (N.comap (e t₁ h₁).toMonoidHom) ≃ₐ[ℚ]
                IntermediateField.fixedField (N.comap (e t₂ h₂).toMonoidHom))) ∧
          (H.card : ℝ) / (C * Real.sqrt T * Real.log T) ≤ (H'.card : ℝ) := by
  classical
  obtain ⟨C, hC_pos, hC⟩ := h
  refine ⟨C, hC_pos, fun N hN_norm hN_ne T hT H hH_sub hH_spec ↦ ?_⟩
  let rel (s₁ s₂ : ℤ) : Prop :=
    ∃ (h₁ : HasGaloisSpecialization f G s₁) (h₂ : HasGaloisSpecialization f G s₂),
      Nonempty (IntermediateField.fixedField (N.comap (e s₁ h₁).toMonoidHom) ≃ₐ[ℚ]
        IntermediateField.fixedField (N.comap (e s₂ h₂).toMonoidHom))
  let fiber (t₁ : ℤ) : Finset ℤ := H.filter (fun s ↦ rel s t₁)
  have hfiber_bound : ∀ t₁ ∈ H,
      ((fiber t₁).card : ℝ) ≤ C * Real.sqrt T * Real.log T := fun t₁ ht₁ ↦ by
    have ht₁_spec := hH_spec t₁ ht₁
    have ht₁_le : |t₁| ≤ (T : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (hH_sub ht₁))
    have hq := hC N hN_norm hN_ne T hT t₁ ht₁_spec ht₁_le
    have hsub : fiber t₁ ⊆ (Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
        ∃ ht : HasGaloisSpecialization f G t,
          Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
            IntermediateField.fixedField (N.comap (e t₁ ht₁_spec).toMonoidHom))) := by
      intro s hs
      obtain ⟨hsH, hs_spec, _, ⟨ψ⟩⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hH_sub hsH, hs_spec, ⟨ψ⟩⟩
    have hcard : ((fiber t₁).card : ℝ) ≤
        (((Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
          ∃ ht : HasGaloisSpecialization f G t,
            Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
              IntermediateField.fixedField (N.comap (e t₁ ht₁_spec).toMonoidHom)))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ hq
    convert hcard
  have hfiber_ne : ∀ x : {t // t ∈ H}, (fiber x.1).Nonempty := fun x ↦
    ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hH_spec x.1 x.2, hH_spec x.1 x.2, ⟨AlgEquiv.refl⟩⟩⟩
  let rep (x : {t // t ∈ H}) : ℤ := (fiber x.1).min' (hfiber_ne x)
  let H' : Finset ℤ := H.attach.image rep
  have hH'_sub : H' ⊆ H := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (hfiber_ne x))).1
  have hfiber_eq : ∀ {t₁ t₂ : ℤ}, rel t₁ t₂ → fiber t₁ = fiber t₂ := by
    rintro t₁ t₂ ⟨h₁, h₂, ⟨ψ⟩⟩
    ext s
    simp only [fiber, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨hs, _, ⟨φ⟩⟩
      exact ⟨hs, h₂, ⟨φ.trans ψ⟩⟩
    · rintro ⟨hs, _, ⟨φ⟩⟩
      exact ⟨hs, h₁, ⟨φ.trans ψ.symm⟩⟩
  have hH'_disj : ∀ t₁ ∈ H', ∀ t₂ ∈ H', t₁ ≠ t₂ →
      ∀ (h₁ : HasGaloisSpecialization f G t₁) (h₂ : HasGaloisSpecialization f G t₂),
        IsEmpty (IntermediateField.fixedField (N.comap (e t₁ h₁).toMonoidHom) ≃ₐ[ℚ]
          IntermediateField.fixedField (N.comap (e t₂ h₂).toMonoidHom)) := by
    intro t₁ ht₁ t₂ ht₂ hne h₁ h₂
    refine ⟨fun ψ ↦ hne ?_⟩
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp ht₂
    have hrel₁ : rel (rep x₁) x₁.1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hfiber_ne x₁))).2
    have hrel₂ : rel (rep x₂) x₂.1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hfiber_ne x₂))).2
    have hfeq : fiber x₁.1 = fiber x₂.1 := by
      rw [← hfiber_eq hrel₁, ← hfiber_eq hrel₂]
      exact hfiber_eq ⟨h₁, h₂, ⟨ψ⟩⟩
    dsimp only [rep]
    simp_rw [hfeq]
  have hH_sub_biUnion : H ⊆ H'.biUnion fiber := by
    intro t ht
    refine Finset.mem_biUnion.mpr ⟨rep ⟨t, ht⟩,
      Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hrel : rel (rep ⟨t, ht⟩) t :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hfiber_ne ⟨t, ht⟩))).2
    rw [hfiber_eq hrel]
    exact Finset.mem_filter.mpr ⟨ht, hH_spec t ht, hH_spec t ht, ⟨AlgEquiv.refl⟩⟩
  have hlogT_pos : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < T by omega))
  have hden_pos : 0 < C * Real.sqrt T * Real.log T := by positivity
  have hcard_H : (H.card : ℝ) ≤ (H'.card : ℝ) * (C * Real.sqrt T * Real.log T) := by
    have h1 : H.card ≤ ∑ t₁ ∈ H', (fiber t₁).card :=
      (Finset.card_le_card hH_sub_biUnion).trans Finset.card_biUnion_le
    have h1R : (H.card : ℝ) ≤ ∑ t₁ ∈ H', ((fiber t₁).card : ℝ) := by exact_mod_cast h1
    calc (H.card : ℝ)
        ≤ ∑ t₁ ∈ H', ((fiber t₁).card : ℝ) := h1R
      _ ≤ ∑ _t₁ ∈ H', (C * Real.sqrt T * Real.log T) :=
          Finset.sum_le_sum fun t₁ ht₁ ↦ hfiber_bound t₁ (hH'_sub ht₁)
      _ = (H'.card : ℝ) * (C * Real.sqrt T * Real.log T) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨H', hH'_sub, hH'_disj, ?_⟩
  rw [div_le_iff₀ hden_pos]
  exact hcard_H

end SpecializationPredicates

/-! ### 4. Trivial-Group Case (`Subsingleton G`) -/

section SubsingletonCase

private lemma exists_serre_and_debes_subsingleton.{u} {f : (ℤ[X])[X]} {G : Type u} [Group G]
    [Subsingleton G] (hf : IsRegularGaloisModel f G) :
    ∃ e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G,
      HasSerreFrobeniusSpecialization f G e ∧ HasDebesQuotientBound f G e := by
  rcases hf with ⟨hf_monic, hf_irr, _, ⟨eG⟩⟩
  let L₀ := (genericRatFunc f).SplittingField
  have _ : FiniteDimensional (RatFunc ℚ) L₀ :=
    Polynomial.IsSplittingField.finiteDimensional L₀ (genericRatFunc f)
  have _ : IsGalois (RatFunc ℚ) L₀ := IsGalois.of_separable_splitting_field hf_irr.separable
  have hcard1 : Nat.card (L₀ ≃ₐ[RatFunc ℚ] L₀) = 1 := by
    have _ : Subsingleton (L₀ ≃ₐ[RatFunc ℚ] L₀) := eG.toEquiv.subsingleton
    exact Nat.card_unique
  have hdim1 : Module.finrank (RatFunc ℚ) L₀ = 1 := by
    rw [← IsGalois.card_aut_eq_finrank (RatFunc ℚ) L₀, hcard1]
  have hf_deg1 : f.natDegree = 1 := by
    have hsplit : ((genericRatFunc f).map (algebraMap (RatFunc ℚ) L₀)).Splits :=
      Polynomial.IsSplittingField.splits L₀ (genericRatFunc f)
    have hdeg_pos : 0 < (genericRatFunc f).natDegree := hf_irr.natDegree_pos
    obtain ⟨r, hr⟩ := hsplit.exists_eval_eq_zero (by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hf_irr.ne_zero]
      exact_mod_cast hdeg_pos.ne')
    have hr_aeval : Polynomial.aeval r (genericRatFunc f) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hr
    have hmin : minpoly (RatFunc ℚ) r = genericRatFunc f :=
      (minpoly.eq_of_irreducible_of_monic hf_irr hr_aeval (monic_genericRatFunc hf_monic)).symm
    have hdeg_min : (genericRatFunc f).natDegree = (minpoly (RatFunc ℚ) r).natDegree :=
      congrArg Polynomial.natDegree hmin.symm
    have hle : (genericRatFunc f).natDegree ≤ Module.finrank (RatFunc ℚ) L₀ := by
      rw [hdeg_min, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r)]
      exact Submodule.finrank_le (RatFunc ℚ)⟮r⟯.toSubmodule
    rw [natDegree_genericRatFunc_of_monic hf_monic] at hle hdeg_pos
    omega
  have hbot : ∀ t₀ : ℤ, specSplittingField f t₀ = ⊥ := fun t₀ ↦ by
    have hdeg_t : (specRat f t₀).natDegree = 1 :=
      (natDegree_specRat_of_monic hf_monic t₀).trans hf_deg1
    have hlin : specRat f t₀ = X + C ((specRat f t₀).coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_degree_le_one
        (Polynomial.degree_le_of_natDegree_le hdeg_t.le)
      rw [show (specRat f t₀).coeff 1 = 1 by
        rw [← hdeg_t]; exact (monic_specRat hf_monic t₀).leadingCoeff, C_1, one_mul] at h1
      exact h1
    rw [eq_bot_iff, specSplittingField_def, IntermediateField.adjoin_le_iff]
    intro z hz
    have h0 : Polynomial.aeval z (specRat f t₀) = 0 :=
      (Polynomial.mem_rootSet_of_ne (monic_specRat hf_monic t₀).ne_zero).mp hz
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hz_eq : z = algebraMap ℚ (AlgebraicClosure ℚ) (-((specRat f t₀).coeff 0)) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h0
    rw [hz_eq]
    exact IntermediateField.algebraMap_mem _ _
  let e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G :=
    fun _ ht ↦ Classical.choice ht.2
  refine ⟨e, ?_, ?_⟩
  · refine ⟨2, fun p hp _ c ↦ ⟨0, fun t₀ ht _ ↦ ?_⟩⟩
    intro _ _ _ 𝔭 h𝔭norm Q hQlo
    have heqv : specSplittingField f t₀ ≃ₐ[ℚ] ℚ :=
      (IntermediateField.equivOfEq (hbot t₀)).trans
        (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ))
    have hdiscr : NumberField.discr (specSplittingField f t₀) = 1 := by
      rw [NumberField.discr_eq_discr_of_algEquiv (K := specSplittingField f t₀) heqv,
        NumberField.discr_rat]
    have hndvd : ¬ ((p : ℤ) ∣ NumberField.discr (specSplittingField f t₀)) := by
      rw [hdiscr]
      intro h1
      have := Int.le_of_dvd one_pos h1
      have := hp.two_le
      omega
    have hunram : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (specSplittingField f t₀) :=
      notMem_ramifiedPrimes_of_not_dvd_discr hp hndvd 𝔭 h𝔭norm
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hunram
    have _ := Q.isPrime
    refine ⟨hunram Q.asIdeal, fun frob _ ↦ ?_⟩
    obtain ⟨g, hgp⟩ := ConjClasses.mk_surjective c
    rw [← hgp, Subsingleton.elim (e t₀ ht frob) g]
  · exact hasDebesQuotientBound_of_subsingleton e

end SubsingletonCase

/-! ### 5. Nontrivial-Group Case and Main Specialization Theorem -/

section NontrivialCase

private lemma exists_serre_and_debes_nontrivial.{u} {f : (ℤ[X])[X]} {G : Type u} [Group G]
    [Nontrivial G] (hf : IsRegularGaloisModel f G) :
    ∃ e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G,
      HasSerreFrobeniusSpecialization f G e ∧ HasDebesQuotientBound f G e := by
  classical
  obtain ⟨e, lam, hdens⟩ := exists_canonical_galoisEquiv_and_modp_frobenius_density hf
  have hG_fin : Finite G := by
    obtain ⟨eG⟩ := hf.2.2.2
    have _ : FiniteDimensional (RatFunc ℚ) (genericRatFunc f).SplittingField :=
      Polynomial.IsSplittingField.finiteDimensional _ (genericRatFunc f)
    exact Finite.of_equiv _ eG.toEquiv
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hG_ge2 : 2 ≤ Nat.card G := by
    have hne1 : Nat.card G ≠ 1 := fun h1 ↦
      not_subsingleton G (Nat.card_eq_one_iff_unique.mp h1).1
    omega
  let lam' : ℕ := max lam 2
  refine ⟨e, ?_, ?_⟩
  · refine ⟨lam', fun p hp hlam' c ↦ ?_⟩
    have hlb := hdens p hp ((le_max_left _ _).trans hlam') c
    have hpos : (0 : ℝ) < (p : ℝ) / (2 * (Nat.card G : ℝ)) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hG0 : (0 : ℝ) < Nat.card G := by exact_mod_cast hG_pos
      positivity
    have hne : ({a : ZMod p |
        ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), (t₀ : ZMod p) = a →
          let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
            finiteDimensional_specSplittingField f t₀
          let _ : NumberField (specSplittingField f t₀) :=
            NumberField.of_module_finite ℚ (specSplittingField f t₀)
          let _ : IsGalois ℚ (specSplittingField f t₀) := isGalois_specSplittingField ht.1
          ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)), Ideal.absNorm 𝔭.asIdeal = p →
            𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (specSplittingField f t₀) ∧
            ∀ (Q : HeightOneSpectrum (𝓞 (specSplittingField f t₀)))
              [Q.asIdeal.LiesOver 𝔭.asIdeal]
              (frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀),
              IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal →
                ConjClasses.mk (e t₀ ht frob) = c}).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero fun h0 ↦ ?_
      rw [h0, Nat.cast_zero] at hlb
      linarith
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, fun t₀ ht hmod ↦ ?_⟩
    intro _ _ _ 𝔭 h𝔭norm Q hQlo
    obtain ⟨hunram, hfrob⟩ := ha t₀ ht hmod 𝔭 h𝔭norm
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hunram
    have _ := Q.isPrime
    exact ⟨hunram Q.asIdeal, fun frob hfrobQ ↦ hfrob Q frob hfrobQ⟩
  · obtain ⟨C_d, E_d, hCd_pos, _, hdiscr_le⟩ :=
      exists_natAbs_discr_specSplittingField_le_pow f hf.1
    let c_sieve : ℝ := 1 / (2 * (Nat.card G : ℝ))
    have hc0 : 0 < c_sieve := by
      have hG0 : (0 : ℝ) < Nat.card G := by exact_mod_cast hG_pos
      positivity
    have hc1 : c_sieve < 1 := by
      have hG2 : (2 : ℝ) ≤ Nat.card G := by exact_mod_cast hG_ge2
      dsimp only [c_sieve]
      rw [div_lt_one (by linarith)]
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    let A_bad : ℝ := (max 0 (Real.log C_d) / Real.log 2 + (E_d : ℝ)) / Real.log 2
    have hA_nn : 0 ≤ A_bad := by
      have h1 : 0 ≤ max 0 (Real.log C_d) := le_max_left _ _
      positivity
    obtain ⟨C_ls, hCls_pos, hLS⟩ :=
      large_sieve_sqrt_log_bound_avoid_bad_primes lam' hc0 hc1 hA_nn
    let C : ℝ := 2 * C_ls + 1 / (Real.sqrt 2 * Real.log 2)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun N hN_norm hN_ne T hT t₁ ht₁_spec ht₁_le ↦ ?_⟩
    have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    have hsqrtT_ge : Real.sqrt 2 ≤ Real.sqrt (T : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hT)
    have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le hlog2_pos hlogT_ge
    let fiber : Finset ℤ := (Finset.Icc (-(T : ℤ)) T).filter (fun t : ℤ ↦
      ∃ ht : HasGaloisSpecialization f G t,
        Nonempty (IntermediateField.fixedField (N.comap (e t ht).toMonoidHom) ≃ₐ[ℚ]
          IntermediateField.fixedField (N.comap (e t₁ ht₁_spec).toMonoidHom)))
    let S_pos : Finset ℕ := (fiber.filter (0 < ·)).image Int.toNat
    let S_neg : Finset ℕ := (fiber.filter (· < 0)).image Int.natAbs
    let E₁ := specSplittingField f t₁
    let _ : FiniteDimensional ℚ E₁ := finiteDimensional_specSplittingField f t₁
    let _ : NumberField E₁ := NumberField.of_module_finite ℚ E₁
    let _ : IsGalois ℚ E₁ := isGalois_specSplittingField ht₁_spec.1
    let B : Finset ℕ := (NumberField.discr E₁).natAbs.primeFactors
    have hdiscr_ne : (NumberField.discr E₁).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E₁)
    have hdiscr_pos : (0 : ℝ) < ((NumberField.discr E₁).natAbs : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hdiscr_ne
    have hB_card : (B.card : ℝ) ≤ A_bad * Real.log (T : ℝ) := by
      have hdiscr_ub := hdiscr_le t₁
      have hmax_pos : (0 : ℝ) < max (1 : ℝ) |(t₁ : ℝ)| :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmax_le_T : max (1 : ℝ) |(t₁ : ℝ)| ≤ (T : ℝ) := by
        refine max_le (by exact_mod_cast (show 1 ≤ T by omega)) ?_
        rw [← Int.cast_abs]
        exact_mod_cast ht₁_le
      have hlog_discr : Real.log ((NumberField.discr E₁).natAbs : ℝ) ≤
          (max 0 (Real.log C_d) / Real.log 2 + (E_d : ℝ)) * Real.log (T : ℝ) := by
        have h1 : Real.log ((NumberField.discr E₁).natAbs : ℝ) ≤
            Real.log (C_d * (max (1 : ℝ) |(t₁ : ℝ)|) ^ E_d) :=
          Real.log_le_log hdiscr_pos hdiscr_ub
        rw [Real.log_mul hCd_pos.ne' (pow_ne_zero E_d hmax_pos.ne'), Real.log_pow] at h1
        have h2 : Real.log C_d ≤ (max 0 (Real.log C_d) / Real.log 2) * Real.log (T : ℝ) := by
          calc Real.log C_d
              ≤ max 0 (Real.log C_d) := le_max_right _ _
            _ = (max 0 (Real.log C_d) / Real.log 2) * Real.log 2 := by
                field_simp [hlog2_pos.ne']
            _ ≤ (max 0 (Real.log C_d) / Real.log 2) * Real.log (T : ℝ) :=
                mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
        have h3 : (E_d : ℝ) * Real.log (max (1 : ℝ) |(t₁ : ℝ)|) ≤
            (E_d : ℝ) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hmax_pos hmax_le_T) (Nat.cast_nonneg _)
        linarith
      calc (B.card : ℝ)
          ≤ Real.log ((NumberField.discr E₁).natAbs : ℝ) / Real.log 2 :=
            card_primeFactors_le_log_div_log_two hdiscr_ne
        _ ≤ ((max 0 (Real.log C_d) / Real.log 2 + (E_d : ℝ)) * Real.log (T : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog_discr hlog2_pos.le
        _ = A_bad * Real.log (T : ℝ) := by dsimp only [A_bad]; ring
    have havoid_fiber : ∀ p : ℕ, p.Prime → lam' ≤ p → p ∉ B →
        ∃ G_p : Set (ZMod p),
          c_sieve * (p : ℝ) ≤ (G_p.ncard : ℝ) ∧
          (∀ a ∈ G_p, ∀ s ∈ fiber, (s : ZMod p) ≠ a) := by
      intro p hp hlam' hp_notB
      have hndvd : ¬ ((p : ℤ) ∣ NumberField.discr E₁) := fun hdvd ↦
        hp_notB (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hdvd, hdiscr_ne⟩)
      obtain ⟨𝔭, h𝔭norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      have hunram₁ : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ E₁ :=
        notMem_ramifiedPrimes_of_not_dvd_discr hp hndvd 𝔭 h𝔭norm
      obtain ⟨Q₁, hQ₁_under⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E₁) 𝔭
      have _ : Q₁.asIdeal.LiesOver 𝔭.asIdeal :=
        ⟨(congrArg HeightOneSpectrum.asIdeal hQ₁_under).symm⟩
      obtain ⟨frob₁, hfrob₁⟩ := NumberField.exists_isArithFrobAt ℚ Q₁.asIdeal Q₁.ne_bot
      have hex_out : ∃ g_out : G, g_out ∉ N := by
        by_contra hall
        push Not at hall
        exact hN_ne (eq_top_iff.mpr fun g _ ↦ hall g)
      obtain ⟨g_out, hg_out⟩ := hex_out
      let cg : ConjClasses G :=
        if e t₁ ht₁_spec frob₁ ∈ N then ConjClasses.mk g_out else ConjClasses.mk 1
      have hcg_opp : ∀ x : G, ConjClasses.mk x = cg →
          (x ∈ N ↔ e t₁ ht₁_spec frob₁ ∉ N) := by
        intro x hx
        by_cases h1 : e t₁ ht₁_spec frob₁ ∈ N
        · simp only [cg, h1, ↓reduceIte] at hx
          obtain ⟨y, hy⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hx.symm
          have hx_not : x ∉ N := fun hxN ↦ by
            have hmem : (y : G)⁻¹ * x * (y : G) ∈ N := by
              have hconj := hN_norm.conj_mem x hxN (y : G)⁻¹
              simpa [mul_assoc] using hconj
            have hg_eq : g_out = (y : G)⁻¹ * x * (y : G) := by
              have hyeq : (y : G) * g_out = x * (y : G) := hy.eq
              calc g_out = (y : G)⁻¹ * ((y : G) * g_out) := by group
                _ = (y : G)⁻¹ * (x * (y : G)) := by rw [hyeq]
                _ = (y : G)⁻¹ * x * (y : G) := by group
            exact hg_out (hg_eq ▸ hmem)
          simp [h1, hx_not]
        · simp only [cg, h1, ↓reduceIte] at hx
          obtain ⟨y, hy⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hx.symm
          have hx_eq : x = 1 := by simpa using hy.symm
          simp [h1, hx_eq, N.one_mem]
      let G_p : Set (ZMod p) := {a : ZMod p |
        ∀ (t₀ : ℤ) (ht : HasGaloisSpecialization f G t₀), (t₀ : ZMod p) = a →
          let _ : FiniteDimensional ℚ (specSplittingField f t₀) :=
            finiteDimensional_specSplittingField f t₀
          let _ : NumberField (specSplittingField f t₀) :=
            NumberField.of_module_finite ℚ (specSplittingField f t₀)
          let _ : IsGalois ℚ (specSplittingField f t₀) := isGalois_specSplittingField ht.1
          ∀ (𝔭' : HeightOneSpectrum (𝓞 ℚ)), Ideal.absNorm 𝔭'.asIdeal = p →
            𝔭' ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (specSplittingField f t₀) ∧
            ∀ (Q : HeightOneSpectrum (𝓞 (specSplittingField f t₀)))
              [Q.asIdeal.LiesOver 𝔭'.asIdeal]
              (frob : specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀),
              IsArithFrobAt (𝓞 ℚ) frob Q.asIdeal → ConjClasses.mk (e t₀ ht frob) = cg}
      refine ⟨G_p, ?_, ?_⟩
      · have hlb := hdens p hp ((le_max_left _ _).trans hlam') cg
        have hcs : c_sieve * (p : ℝ) = (p : ℝ) / (2 * (Nat.card G : ℝ)) := by
          dsimp only [c_sieve]; ring
        rw [hcs]
        exact hlb
      · intro a ha s hs hmod
        obtain ⟨_, hs_spec, ⟨ψ⟩⟩ := Finset.mem_filter.mp hs
        let E_s := specSplittingField f s
        let _ : FiniteDimensional ℚ E_s := finiteDimensional_specSplittingField f s
        let _ : NumberField E_s := NumberField.of_module_finite ℚ E_s
        let _ : IsGalois ℚ E_s := isGalois_specSplittingField hs_spec.1
        obtain ⟨Q_s, hQs_under⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E_s) 𝔭
        have _ : Q_s.asIdeal.LiesOver 𝔭.asIdeal :=
          ⟨(congrArg HeightOneSpectrum.asIdeal hQs_under).symm⟩
        obtain ⟨frob_s, hfrob_s⟩ := NumberField.exists_isArithFrobAt ℚ Q_s.asIdeal Q_s.ne_bot
        have hconj_s : ConjClasses.mk (e s hs_spec frob_s) = cg :=
          (ha s hs_spec hmod 𝔭 h𝔭norm).2 Q_s frob_s hfrob_s
        have hopp := hcg_opp (e s hs_spec frob_s) hconj_s
        have hsame := mem_normalSubgroup_iff_of_fixedField_algEquiv
          (e t₁ ht₁_spec) (e s hs_spec) N ψ.symm hunram₁ Q₁ inferInstance Q_s inferInstance
          hfrob₁ hfrob_s
        tauto
    have hSpos_le : (S_pos.card : ℝ) ≤ C_ls * Real.sqrt T * Real.log T := by
      refine hLS T hT B S_pos hB_card ?_ ?_
      · intro n hn
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hs_fib, hs_pos⟩ := Finset.mem_filter.mp hs
        have hs_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hs_fib).1
        omega
      · intro p hp hlam' hp_notB
        obtain ⟨G_p, hGp_card, hGp_avoid⟩ := havoid_fiber p hp hlam' hp_notB
        have hsub : G_p ⊆ {a : ZMod p | ∀ n ∈ S_pos, (n : ZMod p) ≠ a} := by
          intro a ha n hn heq
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
          obtain ⟨hs_fib, hs_pos⟩ := Finset.mem_filter.mp hs
          have hse : ((s.toNat : ℕ) : ZMod p) = (s : ZMod p) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hs_pos.le]
          exact hGp_avoid a ha s hs_fib (hse.symm.trans heq)
        have hfin : ({a : ZMod p | ∀ n ∈ S_pos, (n : ZMod p) ≠ a}).Finite := by
          have : NeZero p := ⟨hp.ne_zero⟩
          exact Set.toFinite _
        exact hGp_card.trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin)
    have hSneg_le : (S_neg.card : ℝ) ≤ C_ls * Real.sqrt T * Real.log T := by
      refine hLS T hT B S_neg hB_card ?_ ?_
      · intro n hn
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hs_fib, hs_neg⟩ := Finset.mem_filter.mp hs
        have hs_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hs_fib).1
        omega
      · intro p hp hlam' hp_notB
        obtain ⟨G_p, hGp_card, hGp_avoid⟩ := havoid_fiber p hp hlam' hp_notB
        have hsub : Neg.neg '' G_p ⊆ {b : ZMod p | ∀ n ∈ S_neg, (n : ZMod p) ≠ b} := by
          rintro b ⟨a, ha, rfl⟩ n hn heq
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
          obtain ⟨hs_fib, hs_neg⟩ := Finset.mem_filter.mp hs
          have hs_eq : (s : ZMod p) = -((s.natAbs : ℕ) : ZMod p) := by
            rw [← Int.cast_natCast, ← Int.cast_neg, Int.ofNat_natAbs_of_nonpos hs_neg.le,
              neg_neg]
          have hs_a : (s : ZMod p) = a := by rw [hs_eq, heq, neg_neg]
          exact hGp_avoid a ha s hs_fib hs_a
        have hfin : ({b : ZMod p | ∀ n ∈ S_neg, (n : ZMod p) ≠ b}).Finite := by
          have : NeZero p := ⟨hp.ne_zero⟩
          exact Set.toFinite _
        have hnc_eq : (Neg.neg '' G_p).ncard = G_p.ncard :=
          Set.ncard_image_of_injective G_p neg_injective
        exact hGp_card.trans (by
          rw [← hnc_eq]
          exact_mod_cast Set.ncard_le_ncard hsub hfin)
    have hpos_card : (fiber.filter (0 < ·)).card = S_pos.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : 0 < s₁ := (Finset.mem_filter.mp hs₁).2
      have h2 : 0 < s₂ := (Finset.mem_filter.mp hs₂).2
      omega
    have hneg_card : (fiber.filter (· < 0)).card = S_neg.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁ < 0 := (Finset.mem_filter.mp hs₁).2
      have h2 : s₂ < 0 := (Finset.mem_filter.mp hs₂).2
      omega
    have hsplit : fiber.card ≤ 1 + S_pos.card + S_neg.card := by
      have hsub : fiber ⊆ ({0} : Finset ℤ) ∪ (fiber.filter (0 < ·) ∪ fiber.filter (· < 0)) := by
        intro s hs
        rcases lt_trichotomy s 0 with hs_lt | rfl | hs_gt
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hs_lt⟩))
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hs_gt⟩))
      calc fiber.card
          ≤ (({0} : Finset ℤ) ∪ (fiber.filter (0 < ·) ∪ fiber.filter (· < 0))).card :=
            Finset.card_le_card hsub
        _ ≤ ({0} : Finset ℤ).card + (fiber.filter (0 < ·) ∪ fiber.filter (· < 0)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + ((fiber.filter (0 < ·)).card + (fiber.filter (· < 0)).card) := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ = 1 + S_pos.card + S_neg.card := by rw [hpos_card, hneg_card]; ring
    have hone_le : (1 : ℝ) ≤ (1 / (Real.sqrt 2 * Real.log 2)) * Real.sqrt T * Real.log T := by
      have hden_le : Real.sqrt 2 * Real.log 2 ≤ Real.sqrt (T : ℝ) * Real.log (T : ℝ) :=
        mul_le_mul hsqrtT_ge hlogT_ge hlog2_pos.le (Real.sqrt_nonneg _)
      calc (1 : ℝ)
          = (1 / (Real.sqrt 2 * Real.log 2)) * (Real.sqrt 2 * Real.log 2) := by
            field_simp [hsqrt2_pos.ne', hlog2_pos.ne']
        _ ≤ (1 / (Real.sqrt 2 * Real.log 2)) * (Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (1 / (Real.sqrt 2 * Real.log 2)) * Real.sqrt T * Real.log T := by ring
    have hsplitR : (fiber.card : ℝ) ≤ 1 + (S_pos.card : ℝ) + (S_neg.card : ℝ) := by
      exact_mod_cast hsplit
    have hfib_le : (fiber.card : ℝ) ≤ C * Real.sqrt T * Real.log T := by
      calc (fiber.card : ℝ)
          ≤ 1 + (S_pos.card : ℝ) + (S_neg.card : ℝ) := hsplitR
        _ ≤ (1 / (Real.sqrt 2 * Real.log 2)) * Real.sqrt T * Real.log T +
              C_ls * Real.sqrt T * Real.log T + C_ls * Real.sqrt T * Real.log T := by linarith
        _ = C * Real.sqrt T * Real.log T := by dsimp only [C]; ring
    convert hfib_le

end NontrivialCase

/-- **Unconditional Serre Frobenius specialization and Dèbes proper-quotient distinct-specialization
theorem (exact exponent `1 / 2`)**: every integral monic regular Galois model `f : (ℤ[X])[X]` for
`G` over `ℚ` admits a family of Galois identifications `e` simultaneously satisfying
`PaperLib.HasSerreFrobeniusSpecialization f G e` and `PaperLib.HasDebesQuotientBound f G e`. -/
theorem exists_hasSerreFrobenius_and_hasDebesQuotient_of_isRegularGaloisModel.{u}
    {f : (ℤ[X])[X]} {G : Type u} [Group G] (hf : IsRegularGaloisModel f G) :
    ∃ e : ∀ t₀ : ℤ, HasGaloisSpecialization f G t₀ →
      (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃* G,
      HasSerreFrobeniusSpecialization f G e ∧ HasDebesQuotientBound f G e := by
  rcases subsingleton_or_nontrivial G with _ | _
  · exact exists_serre_and_debes_subsingleton hf
  · exact exists_serre_and_debes_nontrivial hf

end PaperLib
