/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
import Mathlib.Algebra.Field.Shrink
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.QuadraticForm.Global.Transport

/-!
# Singular Prime and Local Square-Class Realization over Number Fields

Let `K` be a number field, `S` a finite set of height-one prime ideals of `𝓞 K`, and `α ∈ Kˣ`.
This module proves the Leep–Wadsworth `S ∪ {q}`-singular local-square and real-sign realization
theorem: there exist a height-one prime `q ∉ S` and a global unit `γ ∈ Kˣ` such that `γ` has the
same real sign as `α` at every real infinite place of `K`, satisfies the sharp dyadic congruence
`v(γ α⁻¹ - 1) ≤ exp(-(2 v(2) + 1))` (and hence lies in the same local square class as `α`) at
every `v ∈ S`, has exact valuation order `1` at `q` (making `γ` a uniformizer and local nonsquare
in `K_q`), and is a local unit at every height-one prime outside `S ∪ {q}`. All results are proved
unconditionally under standard Lean axioms.

1. **Local dyadic-depth square criterion**: proves on arbitrary number fields `K : Type*` that a
   global unit `u ∈ Kˣ` satisfying `v.valuation K (u - 1) ≤ exp(-(2 v(2) + 1))` at a finite place
   `v` has `v`-adic valuation `1` and maps to a square in `(v.adicCompletion K)ˣ`, identifying
   local square classes (`NumberField.isSquare_unitAtFinitePlace_of_valuation_sub_one_le`).
2. **Ray-class prime realization and universe transfer**: constructs on `Shrink.{0} K` the ray
   modulus with finite part `∏_{v ∈ S} v^{2 v(2) + 1}` and all real places, factors out the
   away-from-`S` prime-power part `I_away` of `(α)`, selects `q ∉ S` in the ray class of `I_away`
   via `TauCeti.ClassFieldTheory.infinite_rayClassPrimeSet`, and lifts the resulting `(q, γ)`
   along `Shrink.ringEquiv K` to number fields in arbitrary universes
   (`NumberField.exists_prime_and_unit_localSquare_sign_eq`).
3. **Local-square, square-class, uniformizer, and rational witnesses**: derives clean interfaces
   in terms of `IsSquare`, `TauCeti.squareClass`, `TauCeti.IsUniformizer`, and a concrete dyadic
   and odd-prime witness over `ℚ` at `S = {v_2, v_3}` and `α = -6`
   (`NumberField.exists_prime_and_unit_rat_neg_six`).

## Main results

* `NumberField.isSquare_unitAtFinitePlace_of_valuation_sub_one_le`: sharp dyadic-depth congruence
  at a finite place `v` implies unit valuation and local squareness in `(v.adicCompletion K)ˣ`.
* `NumberField.exists_prime_and_unit_localSquare_sign_eq`: main `S ∪ {q}`-singular local-square
  and real-sign realization theorem with sharp `2 v(2) + 1` congruence bounds, local squareness,
  `TauCeti.squareClass` equality, adic valuations, and `FractionalIdeal.count` multiplicities.
* `NumberField.exists_prime_and_unit_isSquare_unitAtFinitePlace_sign_eq`: streamlined interface
  expressing local agreement on `S` via `IsSquare (v.unitAtFinitePlace (γ * α⁻¹))`.
* `NumberField.exists_prime_and_unit_squareClass_eq_of_mem`: local square-class interface matching
  `TauCeti.squareClass` on `S` and all real places with prime-ideal multiplicities off `S`.
* `NumberField.exists_prime_and_unit_isUniformizer_and_squareClass_eq`: uniformizer and local
  nonsquare refinement at the realized prime `q ∉ S`.
* `NumberField.exists_prime_and_unit_rat_neg_six`: concrete realization witness over `ℚ` for
  `S = {v_2, v_3}` and `α = -6`.

## References

* D. B. Leep and A. R. Wadsworth, *The Transfer Ideal of Quadratic Forms and a Hasse Norm Theorem
  Mod Squares*, Trans. Amer. Math. Soc. **315** (1989), 415–432,
  `doi:10.1090/s0002-9947-1989-0986030-x`.
* T.-Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics,
  vol. 67, American Mathematical Society, 2004, `doi:10.1090/gsm/067`.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer, 1973,
  `doi:10.1007/978-3-662-41922-9`.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, `doi:10.1007/978-3-662-03983-0`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField WithZero

namespace NumberField

/-! ### 1. Local dyadic-depth square criterion and valuation-multiplicity helpers -/

section LocalHelpers

private lemma valued_algebraMap_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := by
  rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply]

private lemma valuation_eq_one_of_valuation_sub_one_le_exp_neg_nat {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {x : K} {n : ℕ} (hn : 0 < n)
    (h : v.valuation K (x - 1) ≤ WithZero.exp (-(n : ℤ))) :
    v.valuation K x = 1 := by
  have hlt : v.valuation K (x - 1) < 1 :=
    h.trans_lt (WithZero.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (Int.natCast_pos.mpr hn)))
  have h1 : v.valuation K (1 + (x - 1)) = 1 := Valuation.map_one_add_of_lt (v.valuation K) hlt
  rwa [add_sub_cancel] at h1

private lemma count_toPrincipalIdeal_of_valuation_eq_exp_neg {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) {n : ℤ}
    (hv : v.valuation K (u : K) = WithZero.exp (-n)) :
    FractionalIdeal.count K v (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) = n := by
  rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, hv, WithZero.log_exp, neg_neg]

private lemma valuation_eq_exp_neg_of_count_toPrincipalIdeal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) {n : ℤ}
    (hc : FractionalIdeal.count K v
      (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) = n) :
    v.valuation K (u : K) = WithZero.exp (-n) := by
  have hne : v.valuation K (u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
  have hlog : WithZero.log (v.valuation K (u : K)) = -n := by
    have h := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v u
    omega
  rw [← WithZero.exp_log hne, hlog]

private lemma squareClass_map_eq_of_isSquare_mul_inv {G F : Type*} [CommGroup G] [Field F]
    (φ : G →* Fˣ) {γ α : G} (hsq : IsSquare (φ (γ * α⁻¹))) :
    TauCeti.squareClass (φ γ) = TauCeti.squareClass (φ α) := by
  have hmul : φ γ = φ (γ * α⁻¹) * φ α := by
    rw [← map_mul]
    congr 1
    group
  rw [hmul, TauCeti.squareClass_mul, (TauCeti.squareClass_eq_zero_iff _).mpr hsq]
  exact zero_add (TauCeti.squareClass (φ α))

private lemma isSquare_unitAtRealPlace_of_mul_pos {K : Type*} [Field K]
    (w : {w : InfinitePlace K // w.IsReal}) {γ α : Kˣ}
    (hpos : 0 < embedding_of_isReal w.2 (γ : K) * embedding_of_isReal w.2 (α : K)) :
    IsSquare (TauCeti.unitAtRealPlace w (γ * α⁻¹)) := by
  let σ : K →+* ℝ := embedding_of_isReal w.2
  have hα0 : σ (α : K) ≠ 0 := (map_ne_zero σ).mpr α.ne_zero
  have hquot : 0 < (TauCeti.unitAtRealPlace w (γ * α⁻¹) : ℝ) := by
    rw [TauCeti.unitAtRealPlace_apply, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    have hsq_pos : 0 < (σ (α : K)) ^ 2 := sq_pos_of_ne_zero hα0
    have hid : σ (γ : K) * (σ (α : K))⁻¹ = (σ (γ : K) * σ (α : K)) / (σ (α : K)) ^ 2 := by
      field_simp [hα0]
    rw [hid]
    exact div_pos hpos hsq_pos
  have hrt0 : Real.sqrt (TauCeti.unitAtRealPlace w (γ * α⁻¹) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hquot).ne'
  refine ⟨Units.mk0 (Real.sqrt (TauCeti.unitAtRealPlace w (γ * α⁻¹) : ℝ)) hrt0, ?_⟩
  exact Units.ext (Real.mul_self_sqrt hquot.le).symm

private lemma squareClass_unitAtRealPlace_eq_of_mul_pos {K : Type*} [Field K]
    (w : {w : InfinitePlace K // w.IsReal}) {γ α : Kˣ}
    (hpos : 0 < embedding_of_isReal w.2 (γ : K) * embedding_of_isReal w.2 (α : K)) :
    TauCeti.squareClass (TauCeti.unitAtRealPlace w γ) =
      TauCeti.squareClass (TauCeti.unitAtRealPlace w α) :=
  squareClass_map_eq_of_isSquare_mul_inv (TauCeti.unitAtRealPlace w)
    (isSquare_unitAtRealPlace_of_mul_pos w hpos)

private lemma isUniformizer_unitAtFinitePlace_of_valuation_eq_exp_neg_one {K : Type*} [Field K]
    [NumberField K] (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ)
    (hq : q.valuation K (γ : K) = WithZero.exp (-1)) :
    let _ : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
    TauCeti.IsUniformizer (q.adicCompletion K) (q.unitAtFinitePlace γ) := by
  let _ : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  rw [q.isUniformizer_iff_valued_eq_exp_neg_one, q.valued_unitAtFinitePlace]
  exact hq

variable {K : Type*} [Field K] [NumberField K]

/-- If a global unit `u ∈ Kˣ` satisfies `v(u - 1) ≤ exp(-(2 v(2) + 1))` at a finite place `v` of a
number field `K`, then `u` has `v`-adic valuation `1` and maps to a square in the local unit group
`(v.adicCompletion K)ˣ`. -/
theorem isSquare_unitAtFinitePlace_of_valuation_sub_one_le (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ)
    (hu :
      let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      let _ : CharZero (v.adicCompletion K) :=
        charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
      v.valuation K ((u : K) - 1) ≤
        WithZero.exp (-((2 *
          TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero + 1 : ℕ) : ℤ))) :
    v.valuation K (u : K) = 1 ∧ IsSquare (v.unitAtFinitePlace u) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  set k : ℕ := 2 * TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero + 1
  have hu_bound : v.valuation K ((u : K) - 1) ≤ WithZero.exp (-(k : ℤ)) := hu
  have hu_val : v.valuation K (u : K) = 1 :=
    valuation_eq_one_of_valuation_sub_one_le_exp_neg_nat v (Nat.succ_pos _) hu_bound
  refine ⟨hu_val, ?_⟩
  have hmem : v.unitAtFinitePlace u ∈ TauCeti.unitFiltration (v.adicCompletion K) k := by
    rw [v.mem_unitFiltration_adicCompletion_iff, v.valued_unitAtFinitePlace]
    refine ⟨hu_val, ?_⟩
    rw [v.unitAtFinitePlace_apply, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
      valued_algebraMap_adicCompletion]
    exact hu_bound
  obtain ⟨z, hz⟩ := TauCeti.unitFiltration_le_range_powMonoidHom_two two_ne_zero hmem
  rw [powMonoidHom_apply] at hz
  exact ⟨z, by rw [← sq, hz]⟩

end LocalHelpers

/-! ### 2. Ray-class construction in `Type` and universe transfer -/

section RayClassProof

private noncomputable def dyadicSquareDepth {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  2 * TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero + 1

private lemma dyadicSquareDepth_pos {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 0 < dyadicSquareDepth v :=
  Nat.succ_pos _

private lemma count_prod_unitOfPrime_zpow {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq (HeightOneSpectrum R)]
    (F : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → ℤ) (w : HeightOneSpectrum R) :
    FractionalIdeal.count K w
      ((∏ v ∈ F, v.unitOfPrime K ^ f v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      if w ∈ F then f w else 0 := by
  induction F using Finset.induction_on with
  | empty =>
    simp [FractionalIdeal.count_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul,
      FractionalIdeal.count_mul K w (Units.ne_zero _) (Units.ne_zero _),
      Units.val_zpow_eq_zpow_val, coe_unitOfPrime, FractionalIdeal.count_zpow, ih]
    by_cases hwa : w = a
    · subst hwa
      simp [ha, FractionalIdeal.count_self]
    · rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hwa)]
      simp [hwa]

private theorem exists_prime_and_unit_localSquare_sign_eq_zero {K₀ : Type} [Field K₀]
    [NumberField K₀] (S : Finset (HeightOneSpectrum (𝓞 K₀))) (α : K₀ˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K₀)) (γ : K₀ˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K₀ // w.IsReal},
        0 < embedding_of_isReal w.2 (γ : K₀) * embedding_of_isReal w.2 (α : K₀)) ∧
      (∀ v ∈ S,
        v.valuation K₀ (((γ * α⁻¹ : K₀ˣ) : K₀) - 1) ≤
          WithZero.exp (-(dyadicSquareDepth v : ℤ))) ∧
      q.valuation K₀ (γ : K₀) = WithZero.exp (-1) ∧
      ∀ r : HeightOneSpectrum (𝓞 K₀), r ∉ S → r ≠ q → r.valuation K₀ (γ : K₀) = 1 := by
  classical
  -- Step 1: Build the ray-class modulus with finite part `∏_{v ∈ S} v^{2 v(2) + 1}` and all
  -- real places.
  let eExp : HeightOneSpectrum (𝓞 K₀) → ℕ := fun v ↦ if v ∈ S then dyadicSquareDepth v else 0
  let M : Ideal (𝓞 K₀) := ∏ v ∈ S, v.asIdeal ^ dyadicSquareDepth v
  have hM_ne_bot : M ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
      pow_ne_zero _ (by simpa only [Ideal.zero_eq_bot] using v.ne_bot)
  let 𝔪 : Modulus K₀ :=
    { finitePart := M
      finitePart_ne_bot := hM_ne_bot
      infinitePart := (Set.finite_univ (α := {w : InfinitePlace K₀ // w.IsReal})).toFinset }
  have hsupp_eExp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K₀) ↦
      v.asIdeal ^ eExp v) ⊆ (S : Set (HeightOneSpectrum (𝓞 K₀))) := by
    intro v hv
    by_contra hvS
    exact hv (by simp [eExp, Finset.mem_coe.not.mp hvS])
  have hfin_eExp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K₀) ↦
      v.asIdeal ^ eExp v :=
    S.finite_toSet.subset hsupp_eExp
  have hM_eq_finprod : M = ∏ᶠ v : HeightOneSpectrum (𝓞 K₀), v.asIdeal ^ eExp v := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_eExp]
    exact Finset.prod_congr rfl fun v hv ↦ by simp [eExp, hv]
  have hexp_𝔪 (v : HeightOneSpectrum (𝓞 K₀)) : 𝔪.exponent v = eExp v := by
    rw [Modulus.exponent_def]
    change (Associates.mk v.asIdeal).count (Associates.mk M).factors = eExp v
    rw [hM_eq_finprod]
    exact Ideal.count_finprod_asIdeal_pow hfin_eExp v
  have hsupp_𝔪 : 𝔪.support = S := by
    ext v
    rw [Modulus.mem_support_iff_exponent_ne_zero, hexp_𝔪]
    by_cases hv : v ∈ S <;> simp [eExp, hv, (dyadicSquareDepth_pos v).ne']
  -- Step 2: Factor out the away-from-`S` prime-power part `I_away` of `(α)`, prime to `𝔪`.
  let P_α : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ := toPrincipalIdeal (𝓞 K₀) K₀ α
  let hfin_α := FractionalIdeal.hasFiniteMulSupport_zpow_count
    (P_α : FractionalIdeal (𝓞 K₀)⁰ K₀) fun v ↦ v.unitOfPrime K₀
  let T : Finset (HeightOneSpectrum (𝓞 K₀)) := hfin_α.toFinset \ S
  let I_away : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ :=
    ∏ v ∈ T, v.unitOfPrime K₀ ^ FractionalIdeal.count K₀ v (P_α : FractionalIdeal (𝓞 K₀)⁰ K₀)
  have hcount_away_mem (v : HeightOneSpectrum (𝓞 K₀)) (hv : v ∈ S) :
      FractionalIdeal.count K₀ v (I_away : FractionalIdeal (𝓞 K₀)⁰ K₀) = 0 := by
    rw [count_prod_unitOfPrime_zpow]
    simp [T, hv]
  have hcount_away_notMem (v : HeightOneSpectrum (𝓞 K₀)) (hv : v ∉ S) :
      FractionalIdeal.count K₀ v (I_away : FractionalIdeal (𝓞 K₀)⁰ K₀) =
        FractionalIdeal.count K₀ v (P_α : FractionalIdeal (𝓞 K₀)⁰ K₀) := by
    rw [count_prod_unitOfPrime_zpow]
    by_cases hv_fin : v ∈ hfin_α.toFinset
    · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨hv_fin, hv⟩
      simp [hvT]
    · have hvT : v ∉ T := fun h ↦ hv_fin (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right fun h ↦ (hvT h).elim]
      have hzpow : v.unitOfPrime K₀ ^
          FractionalIdeal.count K₀ v (P_α : FractionalIdeal (𝓞 K₀)⁰ K₀) = 1 :=
        Function.notMem_mulSupport.mp fun h ↦ hv_fin (hfin_α.mem_toFinset.mpr h)
      have hcnt := congrArg (fun J : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ ↦
        FractionalIdeal.count K₀ v (J : FractionalIdeal (𝓞 K₀)⁰ K₀)) hzpow
      simpa [Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow, FractionalIdeal.count_self,
        FractionalIdeal.count_one] using hcnt.symm
  have hI_prime : I_away ∈ idealsPrimeTo 𝔪 := by
    rw [NumberFieldArithmetic.mem_idealsAway_iff, hsupp_𝔪]
    exact hcount_away_mem
  let I_away' : idealsPrimeTo 𝔪 := ⟨I_away, hI_prime⟩
  -- Step 3: Select `q ∉ S` in the ray class of `I_away` and set `γ = α * δ`.
  obtain ⟨q, hq_ray⟩ := (infinite_rayClassPrimeSet 𝔪 (rayClassMk 𝔪 I_away')).nonempty
  have hqS : q ∉ S := hsupp_𝔪 ▸ notMem_support_of_mem_rayClassPrimeSet hq_ray
  obtain ⟨hcop_q, hcl_q⟩ := mem_rayClassPrimeSet_iff.mp hq_ray
  let Q_int : integralIdealsPrimeTo 𝔪 :=
    ⟨q.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop_q⟩
  let Q_prime : idealsPrimeTo 𝔪 := NumberFieldArithmetic.integralIdealsAwayHom K₀ 𝔪.support Q_int
  have hQ_coe : (Q_prime : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ) = q.unitOfPrime K₀ := by
    ext
    rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_unitOfPrime]
  rw [idealClass_apply] at hcl_q
  have hquot_one : rayClassMk 𝔪 (Q_prime * I_away'⁻¹) = 1 := by
    rw [map_mul, map_inv, hcl_q, mul_inv_cancel]
  obtain ⟨δ, hδ_congr, hδ_prin⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp hquot_one)
  have hδ_eq : toPrincipalIdeal (𝓞 K₀) K₀ δ = q.unitOfPrime K₀ * I_away⁻¹ := by
    rw [hδ_prin, Subgroup.coe_mul, Subgroup.coe_inv, hQ_coe]
  let γ : K₀ˣ := α * δ
  have hγα : γ * α⁻¹ = δ := by simp [γ]
  have hcount_γ (p : HeightOneSpectrum (𝓞 K₀)) :
      FractionalIdeal.count K₀ p
        (toPrincipalIdeal (𝓞 K₀) K₀ γ : FractionalIdeal (𝓞 K₀)⁰ K₀) =
      FractionalIdeal.count K₀ p (P_α : FractionalIdeal (𝓞 K₀)⁰ K₀) +
        (FractionalIdeal.count K₀ p (q.unitOfPrime K₀ : FractionalIdeal (𝓞 K₀)⁰ K₀) -
          FractionalIdeal.count K₀ p (I_away : FractionalIdeal (𝓞 K₀)⁰ K₀)) := by
    have hprin_γ : toPrincipalIdeal (𝓞 K₀) K₀ γ = P_α * (q.unitOfPrime K₀ * I_away⁻¹) := by
      rw [show γ = α * δ from rfl, map_mul, hδ_eq]
    rw [hprin_γ, Units.val_mul,
      FractionalIdeal.count_mul K₀ p (Units.ne_zero _) (Units.ne_zero _),
      Units.val_mul,
      FractionalIdeal.count_mul K₀ p (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, sub_eq_add_neg]
  -- Step 4: Verify real signs, dyadic congruences on `S`, and prime multiplicities off `S`.
  refine ⟨q, γ, hqS, fun w ↦ ?_, fun v hv ↦ ?_, ?_, fun r hrS hrq ↦ ?_⟩
  · have hw_mem : w ∈ 𝔪.infinitePart := (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)
    have hδ_pos : 0 < embedding_of_isReal w.2 (δ : K₀) := hδ_congr.pos hw_mem
    let σ : K₀ →+* ℝ := embedding_of_isReal w.2
    have hα_ne : σ (α : K₀) ≠ 0 := (map_ne_zero σ).mpr α.ne_zero
    have hid : σ (γ : K₀) * σ (α : K₀) = (σ (α : K₀)) ^ 2 * σ (δ : K₀) := by
      simp only [γ, Units.val_mul, map_mul]
      ring
    rw [hid]
    exact mul_pos (sq_pos_of_ne_zero hα_ne) hδ_pos
  · have hv_dvd : v.asIdeal ∣ 𝔪.finitePart :=
      (Modulus.mem_support_iff 𝔪 v).mp (hsupp_𝔪.symm ▸ hv)
    have hexp_v : 𝔪.exponent v = dyadicSquareDepth v := by simp [hexp_𝔪, eExp, hv]
    rw [hγα, ← hexp_v]
    exact hδ_congr.valuation_sub_one_le hv_dvd
  · have hcnt_q : FractionalIdeal.count K₀ q
        (toPrincipalIdeal (𝓞 K₀) K₀ γ : FractionalIdeal (𝓞 K₀)⁰ K₀) = 1 := by
      rw [hcount_γ q, coe_unitOfPrime, FractionalIdeal.count_self, hcount_away_notMem q hqS]
      ring
    exact valuation_eq_exp_neg_of_count_toPrincipalIdeal q γ hcnt_q
  · have hcnt_r : FractionalIdeal.count K₀ r
        (toPrincipalIdeal (𝓞 K₀) K₀ γ : FractionalIdeal (𝓞 K₀)⁰ K₀) = 0 := by
      rw [hcount_γ r, coe_unitOfPrime, FractionalIdeal.count_maximal_coprime K₀ r hrq.symm,
        hcount_away_notMem r hrS]
      ring
    simpa using valuation_eq_exp_neg_of_count_toPrincipalIdeal r γ hcnt_r

private lemma valuation_equivOfRingEquiv_apply {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).valuation L (e x) =
      v.valuation K x := by
  have h := valuation_ringEquivOfRingEquiv (K := K) (K' := L)
    (RingOfIntegers.mapRingEquiv e)
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) x
  rwa [RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv] at h

private lemma embedding_of_isReal_realEquivOfRingEquiv_units_map {K L : Type*} [Field K]
    [Field L] (e : K ≃+* L) (w : {w : InfinitePlace K // w.IsReal}) (u : Kˣ) :
    embedding_of_isReal (InfinitePlace.realEquivOfRingEquiv e w).2
        ((Units.map (e : K →* L) u : Lˣ) : L) =
      embedding_of_isReal w.2 (u : K) := by
  have h := congrArg (fun x : ℝˣ ↦ (x : ℝ))
    (TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w u)
  simpa only [TauCeti.unitAtRealPlace_apply] using h

private lemma dyadicSquareDepth_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) :
    dyadicSquareDepth (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) =
      dyadicSquareDepth v := by
  let w := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let _ : CharZero (w.adicCompletion L) :=
    charZero_of_injective_algebraMap (algebraMap L (w.adicCompletion L)).injective
  have hv2 : Valued.v ((2 : ℕ) : v.adicCompletion K) = v.valuation K ((2 : ℕ) : K) := by
    rw [← map_natCast (algebraMap K (v.adicCompletion K)) 2]
    exact valued_algebraMap_adicCompletion v ((2 : ℕ) : K)
  have hw2 : Valued.v ((2 : ℕ) : w.adicCompletion L) = w.valuation L ((2 : ℕ) : L) := by
    rw [← map_natCast (algebraMap L (w.adicCompletion L)) 2]
    exact valued_algebraMap_adicCompletion w ((2 : ℕ) : L)
  have hval2 : w.valuation L ((2 : ℕ) : L) = v.valuation K ((2 : ℕ) : K) := by
    rw [← map_natCast e 2]
    exact valuation_equivOfRingEquiv_apply e v ((2 : ℕ) : K)
  have hexp : WithZero.exp (TauCeti.natCastValuation (w.adicCompletion L) 2 two_ne_zero : ℤ) =
      WithZero.exp (TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero : ℤ) := by
    rw [← TauCeti.normalizedValuationWithZero_natCast (w.adicCompletion L) 2 two_ne_zero,
      ← TauCeti.normalizedValuationWithZero_natCast (v.adicCompletion K) 2 two_ne_zero,
      w.normalizedValuationWithZero_adicCompletion, v.normalizedValuationWithZero_adicCompletion,
      hw2, hv2, hval2]
  have hnat : TauCeti.natCastValuation (w.adicCompletion L) 2 two_ne_zero =
      TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero :=
    Nat.cast_inj.mp (WithZero.exp_injective hexp)
  simp only [dyadicSquareDepth, w, hnat]

end RayClassProof

/-! ### 3. Main theorem and local square-class corollaries -/

section MainTheorems

variable {K : Type*} [Field K] [NumberField K]

/-- **Leep–Wadsworth `S ∪ {q}`-singular local-square and real-sign realization theorem.**
For any number field `K`, any finite set `S` of height-one prime ideals of `𝓞 K`, and any global
unit `α ∈ Kˣ`, there exist a height-one prime `q ∉ S` and a global unit `γ ∈ Kˣ` such that:
1. `γ` and `α` have the same strict sign under every real embedding of `K`;
2. at every `v ∈ S`, `v(γ α⁻¹ - 1) ≤ exp(-(2 v(2) + 1))`, so `γ α⁻¹` is a local square in
   `(v.adicCompletion K)ˣ` and `γ` and `α` represent the same local square class;
3. at `q`, `γ` has exact valuation `exp(-1)` (prime multiplicity `1`);
4. at every height-one prime `r ∉ S` with `r ≠ q`, `γ` has valuation `1` (multiplicity `0`). -/
theorem exists_prime_and_unit_localSquare_sign_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        0 < InfinitePlace.embedding_of_isReal w.2 (γ : K) *
          InfinitePlace.embedding_of_isReal w.2 (α : K)) ∧
      (∀ v ∈ S,
        (let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
         let _ : CharZero (v.adicCompletion K) :=
           charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
         v.valuation K (((γ * α⁻¹ : Kˣ) : K) - 1) ≤
           WithZero.exp (-((2 *
             TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero + 1 : ℕ) : ℤ))) ∧
        IsSquare (v.unitAtFinitePlace (γ * α⁻¹)) ∧
        TauCeti.squareClass (v.unitAtFinitePlace γ) =
          TauCeti.squareClass (v.unitAtFinitePlace α)) ∧
      (q.valuation K (γ : K) = WithZero.exp (-1) ∧
        FractionalIdeal.count K q
          (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 1) ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q →
        r.valuation K (γ : K) = 1 ∧
        FractionalIdeal.count K r
          (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  -- Step 1: Transfer `(S, α)` to `Shrink.{0} K` and apply the `Type`-level ray-class construction.
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let K₀ : Type := Shrink.{0} K
  let e : K₀ ≃+* K := Shrink.ringEquiv K
  have : NumberField K₀ := .of_ringEquiv K K₀ e.symm
  let ev : HeightOneSpectrum (𝓞 K₀) ≃ HeightOneSpectrum (𝓞 K) :=
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  let ew : {w : InfinitePlace K₀ // w.IsReal} ≃ {w : InfinitePlace K // w.IsReal} :=
    InfinitePlace.realEquivOfRingEquiv e
  let α₀ : K₀ˣ := Units.map (e.symm : K →* K₀) α
  have hα₀ : Units.map (e : K₀ →* K) α₀ = α := Units.ext (e.apply_symm_apply α)
  let S₀ : Finset (HeightOneSpectrum (𝓞 K₀)) := S.map ev.symm.toEmbedding
  obtain ⟨q₀, γ₀, hq₀S₀, hreal₀, hS₀, hq₀_val, hr₀_val⟩ :=
    exists_prime_and_unit_localSquare_sign_eq_zero S₀ α₀
  -- Step 2: Lift `(q₀, γ₀)` back along `e` and verify all local and global properties.
  let q : HeightOneSpectrum (𝓞 K) := ev q₀
  let γ : Kˣ := Units.map (e : K₀ →* K) γ₀
  have hqS : q ∉ S := fun hmem ↦ by
    have hmem₀ := Finset.mem_map_of_mem ev.symm.toEmbedding hmem
    simp only [q, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hmem₀
    exact hq₀S₀ hmem₀
  refine ⟨q, γ, hqS, fun w ↦ ?_, fun v hv ↦ ?_, ?_, fun r hrS hrq ↦ ?_⟩
  · obtain ⟨w₀, rfl⟩ := ew.surjective w
    rw [← hα₀, embedding_of_isReal_realEquivOfRingEquiv_units_map e w₀ γ₀,
      embedding_of_isReal_realEquivOfRingEquiv_units_map e w₀ α₀]
    exact hreal₀ w₀
  · obtain ⟨v₀, rfl⟩ := ev.surjective v
    have hv₀S₀ : v₀ ∈ S₀ := by simpa [S₀, ev] using hv
    have hquot_map : (((γ * α⁻¹ : Kˣ) : K) - 1) = e (((γ₀ * α₀⁻¹ : K₀ˣ) : K₀) - 1) := by
      rw [← hα₀, ← map_inv, ← map_mul]
      simp
    have hbound :
        (let _ : Finite (𝓞 K ⧸ (ev v₀).asIdeal) :=
           Ring.HasFiniteQuotients.finiteQuotient (ev v₀).ne_bot
         let _ : CharZero ((ev v₀).adicCompletion K) :=
           charZero_of_injective_algebraMap (algebraMap K ((ev v₀).adicCompletion K)).injective
         (ev v₀).valuation K (((γ * α⁻¹ : Kˣ) : K) - 1) ≤
           WithZero.exp (-((2 *
             TauCeti.natCastValuation ((ev v₀).adicCompletion K) 2 two_ne_zero + 1 : ℕ) : ℤ))) := by
      change (ev v₀).valuation K (((γ * α⁻¹ : Kˣ) : K) - 1) ≤
        WithZero.exp (-(dyadicSquareDepth (ev v₀) : ℤ))
      rw [hquot_map, valuation_equivOfRingEquiv_apply e v₀, dyadicSquareDepth_equivOfRingEquiv e v₀]
      exact hS₀ v₀ hv₀S₀
    have hsq : IsSquare ((ev v₀).unitAtFinitePlace (γ * α⁻¹)) :=
      (isSquare_unitAtFinitePlace_of_valuation_sub_one_le (ev v₀) (γ * α⁻¹) hbound).2
    exact ⟨hbound, hsq, squareClass_map_eq_of_isSquare_mul_inv (ev v₀).unitAtFinitePlace hsq⟩
  · have hval_q : q.valuation K (γ : K) = WithZero.exp (-1) := by
      change (ev q₀).valuation K (e (γ₀ : K₀)) = WithZero.exp (-1)
      rw [valuation_equivOfRingEquiv_apply e q₀]
      exact hq₀_val
    exact ⟨hval_q, count_toPrincipalIdeal_of_valuation_eq_exp_neg q γ hval_q⟩
  · obtain ⟨r₀, rfl⟩ := ev.surjective r
    have hr₀S₀ : r₀ ∉ S₀ := fun h ↦ hrS (by simpa [S₀, ev] using h)
    have hr₀q₀ : r₀ ≠ q₀ := fun h ↦ hrq (congrArg ev h)
    have hval_r : (ev r₀).valuation K (γ : K) = 1 := by
      change (ev r₀).valuation K (e (γ₀ : K₀)) = 1
      rw [valuation_equivOfRingEquiv_apply e r₀]
      exact hr₀_val r₀ hr₀S₀ hr₀q₀
    exact ⟨hval_r, count_toPrincipalIdeal_of_valuation_eq_exp_neg (ev r₀) γ (by simpa using hval_r)⟩

/-- Given a finite set `S` of finite places of a number field `K` and a global unit `α ∈ Kˣ`,
there exist a height-one prime `q ∉ S` and `γ ∈ Kˣ` sharing the real signs of `α` at all real
places, satisfying `IsSquare (v.unitAtFinitePlace (γ * α⁻¹))` for every `v ∈ S`, having valuation
`exp(-1)` at `q`, and having valuation `1` at every prime outside `S ∪ {q}`. -/
theorem exists_prime_and_unit_isSquare_unitAtFinitePlace_sign_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        0 < InfinitePlace.embedding_of_isReal w.2 (γ : K) *
          InfinitePlace.embedding_of_isReal w.2 (α : K)) ∧
      (∀ v ∈ S, IsSquare (v.unitAtFinitePlace (γ * α⁻¹))) ∧
      q.valuation K (γ : K) = WithZero.exp (-1) ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q → r.valuation K (γ : K) = 1 := by
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  exact ⟨q, γ, hqS, hreal, fun v hv ↦ (hS v hv).2.1, hq.1, fun r hrS hrq ↦ (hr r hrS hrq).1⟩

/-- Given a finite set `S` of finite places of a number field `K` and `α ∈ Kˣ`, there exist
`q ∉ S` and `γ ∈ Kˣ` agreeing with `α` in `TauCeti.SquareClassGroup` at every real place and every
finite place `v ∈ S`, with prime-ideal multiplicity `1` at `q` and `0` outside `S ∪ {q}`. -/
theorem exists_prime_and_unit_squareClass_eq_of_mem
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        TauCeti.squareClass (TauCeti.unitAtRealPlace w γ) =
          TauCeti.squareClass (TauCeti.unitAtRealPlace w α)) ∧
      (∀ v ∈ S,
        TauCeti.squareClass (v.unitAtFinitePlace γ) =
          TauCeti.squareClass (v.unitAtFinitePlace α)) ∧
      FractionalIdeal.count K q
        (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 1 ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q →
        FractionalIdeal.count K r
          (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  exact ⟨q, γ, hqS, fun w ↦ squareClass_unitAtRealPlace_eq_of_mul_pos w (hreal w),
    fun v hv ↦ (hS v hv).2.2, hq.2, fun r hrS hrq ↦ (hr r hrS hrq).2⟩

/-- At the realized prime `q ∉ S`, the localized unit `q.unitAtFinitePlace γ` is a local
uniformizer of `q.adicCompletion K` and therefore not a local square (`squareClass ≠ 0`). -/
theorem exists_prime_and_unit_isUniformizer_and_squareClass_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        TauCeti.squareClass (TauCeti.unitAtRealPlace w γ) =
          TauCeti.squareClass (TauCeti.unitAtRealPlace w α)) ∧
      (∀ v ∈ S,
        TauCeti.squareClass (v.unitAtFinitePlace γ) =
          TauCeti.squareClass (v.unitAtFinitePlace α)) ∧
      (let _ : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
       TauCeti.IsUniformizer (q.adicCompletion K) (q.unitAtFinitePlace γ)) ∧
      ¬ IsSquare (q.unitAtFinitePlace γ) ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q → r.valuation K (γ : K) = 1 := by
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  let _ : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have hunif := isUniformizer_unitAtFinitePlace_of_valuation_eq_exp_neg_one q γ hq.1
  exact ⟨q, γ, hqS, fun w ↦ squareClass_unitAtRealPlace_eq_of_mul_pos w (hreal w),
    fun v hv ↦ (hS v hv).2.2, hunif, TauCeti.not_isSquare_of_isUniformizer hunif,
    fun r hrS hrq ↦ (hr r hrS hrq).1⟩

end MainTheorems

/-! ### 4. Concrete witness over `ℚ` at `S = {v_2, v_3}` and `α = -6` -/

section RatWitness

private lemma dyadicSquareDepth_ratPrime_two :
    dyadicSquareDepth ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩) =
      3 := by
  set v₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let _ : Finite (𝓞 ℚ ⧸ v₂.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₂.ne_bot
  let _ : CharZero (v₂.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v₂.adicCompletion ℚ)).injective
  let eInt : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hgen : Rat.HeightOneSpectrum.natGenerator v₂ = 2 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      ⟨2, Nat.prime_two⟩)
  have hmap : v₂.asIdeal.map eInt = Ideal.span {(2 : ℤ)} := by
    rw [← Rat.HeightOneSpectrum.span_natGenerator v₂, hgen]
    rfl
  have hasIdeal : v₂.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    rw [← v₂.asIdeal.comap_map_of_bijective eInt eInt.bijective, hmap, ← Ideal.map_symm,
      Ideal.map_span, Set.image_singleton, map_ofNat]
  have hint2 : v₂.intValuation (2 : 𝓞 ℚ) = WithZero.exp (-1) := by
    have h20 : (2 : 𝓞 ℚ) ≠ 0 := two_ne_zero
    rw [v₂.intValuation_if_neg h20, ← hasIdeal, Associates.count_self v₂.associates_irreducible]
    rfl
  have hval2 : Valued.v ((2 : ℕ) : v₂.adicCompletion ℚ) = WithZero.exp (-1) := by
    rw [← map_natCast (@algebraMap ℚ (v₂.adicCompletion ℚ) _ _
        (instAlgebraAdicCompletion (𝓞 ℚ) ℚ v₂)) 2,
      valued_algebraMap_adicCompletion (K := ℚ) v₂ ((2 : ℕ) : ℚ),
      ← map_natCast (algebraMap (𝓞 ℚ) ℚ) 2,
      v₂.valuation_of_algebraMap (K := ℚ) ((2 : ℕ) : 𝓞 ℚ), Nat.cast_ofNat, hint2]
  have hexp : WithZero.exp (TauCeti.natCastValuation (v₂.adicCompletion ℚ) 2 two_ne_zero : ℤ) =
      WithZero.exp (1 : ℤ) := by
    rw [← TauCeti.normalizedValuationWithZero_natCast (v₂.adicCompletion ℚ) 2 two_ne_zero,
      v₂.normalizedValuationWithZero_adicCompletion, hval2, ← WithZero.exp_neg, neg_neg]
  have hnat : TauCeti.natCastValuation (v₂.adicCompletion ℚ) 2 two_ne_zero = 1 :=
    Nat.cast_inj.mp (WithZero.exp_injective hexp)
  simp only [dyadicSquareDepth, hnat]

private lemma dyadicSquareDepth_ratPrime_three :
    dyadicSquareDepth ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩) =
      1 := by
  set v₃ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
  let _ : Finite (𝓞 ℚ ⧸ v₃.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₃.ne_bot
  let _ : CharZero (v₃.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v₃.adicCompletion ℚ)).injective
  have hnat : TauCeti.natCastValuation (v₃.adicCompletion ℚ) 2 two_ne_zero = 0 := by
    rw [TauCeti.natCastValuation_eq_zero_iff, v₃.isUnit_natCast_integer_adicCompletion_iff]
    intro hmem
    have hgen : Rat.HeightOneSpectrum.natGenerator v₃ = 3 :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
        ⟨3, Nat.prime_three⟩)
    have hdvd : Rat.HeightOneSpectrum.natGenerator v₃ ∣ 2 := by
      rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
      have hm := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hmem
      simpa only [map_natCast] using hm
    rw [hgen] at hdvd
    omega
  simp only [dyadicSquareDepth, hnat]

/-- **Concrete witness over `ℚ` for `S = {v_2, v_3}` and `α = -6`.**
Applying `exists_prime_and_unit_localSquare_sign_eq` at the dyadic place `v_2`, the odd prime
place `v_3`, and `α = -6 ∈ ℚˣ` yields a prime place `q` of `ℚ` of rational prime `p ≥ 5` and a
strictly negative rational unit `γ < 0` satisfying `v_2(γ / (-6) - 1) ≤ exp(-3)`,
`v_3(γ / (-6) - 1) ≤ exp(-1)`, local squareness with `-6` in `ℚ_2ˣ` and `ℚ_3ˣ`, exact uniformizer
valuation `exp(-1)` (hence nonsquareness) at `q`, and unit valuation at all other primes. -/
theorem exists_prime_and_unit_rat_neg_six :
    let v₂ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
    let v₃ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
    let α : ℚˣ := Units.mk0 (-6 : ℚ) (by norm_num)
    ∃ (q : HeightOneSpectrum (𝓞 ℚ)) (γ : ℚˣ),
      5 ≤ (Rat.HeightOneSpectrum.primesEquiv q).1 ∧
      (γ : ℚ) < 0 ∧
      v₂.valuation ℚ (((γ * α⁻¹ : ℚˣ) : ℚ) - 1) ≤ WithZero.exp (-3) ∧
      IsSquare (v₂.unitAtFinitePlace (γ * α⁻¹)) ∧
      v₃.valuation ℚ (((γ * α⁻¹ : ℚˣ) : ℚ) - 1) ≤ WithZero.exp (-1) ∧
      IsSquare (v₃.unitAtFinitePlace (γ * α⁻¹)) ∧
      q.valuation ℚ (γ : ℚ) = WithZero.exp (-1) ∧
      ¬ IsSquare (q.unitAtFinitePlace γ) ∧
      ∀ r : HeightOneSpectrum (𝓞 ℚ), r ≠ v₂ → r ≠ v₃ → r ≠ q → r.valuation ℚ (γ : ℚ) = 1 := by
  classical
  intro v₂ v₃ α
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := {v₂, v₃}
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  have hv₂_mem : v₂ ∈ S := by simp [S]
  have hv₃_mem : v₃ ∈ S := by simp [S]
  have hq_ne (p : Nat.Primes) (hp : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p ∈ S) :
      (Rat.HeightOneSpectrum.primesEquiv q).1 ≠ p.1 := fun h ↦ hqS <| by
    have hq_eq : q = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).eq_symm_apply.mpr (Subtype.ext h)
    rwa [hq_eq]
  have hq2 : (Rat.HeightOneSpectrum.primesEquiv q).1 ≠ 2 := hq_ne ⟨2, Nat.prime_two⟩ hv₂_mem
  have hq3 : (Rat.HeightOneSpectrum.primesEquiv q).1 ≠ 3 := hq_ne ⟨3, Nat.prime_three⟩ hv₃_mem
  have hq5 : 5 ≤ (Rat.HeightOneSpectrum.primesEquiv q).1 := by
    have hp := (Rat.HeightOneSpectrum.primesEquiv q).2
    have hp2 : 2 ≤ (Rat.HeightOneSpectrum.primesEquiv q).1 := hp.two_le
    have hne4 : (Rat.HeightOneSpectrum.primesEquiv q).1 ≠ 4 := fun h4 ↦
      (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
    omega
  have hγ_neg : (γ : ℚ) < 0 := by
    let w₀ : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
    have hw := hreal w₀
    have hemb (x : ℚ) : embedding_of_isReal w₀.2 x = (x : ℝ) := map_ratCast _ x
    rw [hemb, hemb] at hw
    have hα_val : ((α : ℚ) : ℝ) = -6 := by simp [α]
    rw [hα_val] at hw
    have hγR : ((γ : ℚ) : ℝ) < 0 := by linarith
    exact_mod_cast hγR
  have hv₂_bound : v₂.valuation ℚ (((γ * α⁻¹ : ℚˣ) : ℚ) - 1) ≤ WithZero.exp (-3) := by
    have hb : v₂.valuation ℚ (((γ * α⁻¹ : ℚˣ) : ℚ) - 1) ≤
        WithZero.exp (-(dyadicSquareDepth v₂ : ℤ)) := (hS v₂ hv₂_mem).1
    rwa [show dyadicSquareDepth v₂ = 3 from dyadicSquareDepth_ratPrime_two] at hb
  have hv₃_bound : v₃.valuation ℚ (((γ * α⁻¹ : ℚˣ) : ℚ) - 1) ≤ WithZero.exp (-1) := by
    have hb : v₃.valuation ℚ (((γ * α⁻¹ : ℚˣ) : ℚ) - 1) ≤
        WithZero.exp (-(dyadicSquareDepth v₃ : ℤ)) := (hS v₃ hv₃_mem).1
    rwa [show dyadicSquareDepth v₃ = 1 from dyadicSquareDepth_ratPrime_three] at hb
  have hnot_sq_q : ¬ IsSquare (q.unitAtFinitePlace γ) := by
    let _ : Finite (𝓞 ℚ ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
    exact TauCeti.not_isSquare_of_isUniformizer
      (isUniformizer_unitAtFinitePlace_of_valuation_eq_exp_neg_one q γ hq.1)
  refine ⟨q, γ, hq5, hγ_neg, hv₂_bound, (hS v₂ hv₂_mem).2.1, hv₃_bound, (hS v₃ hv₃_mem).2.1,
    hq.1, hnot_sq_q, fun r hr2 hr3 hrq ↦ ?_⟩
  exact (hr r (by simp [S, hr2, hr3]) hrq).1

end RatWitness

end NumberField
