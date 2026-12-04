/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P3.GammaStirling

import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

/-!
# Dual-lattice Mellin unfolding for normalized unitary Hecke characters

For a normalized unitary Hecke character `χ₀` (`χ₀.shift = 0`, `heckeAvgImShift χ₀ = 0`) of a
number field `K`, a nonzero integral ideal `J`, and a unit fundamental domain `D`, this file
constructs a `WeakFEPair ℂ` (`exists_dualUnfolded_weakFEPair`) whose primal kernel is
`weightedMellinKernel p m v D (idealLattice K J) (finiteCondLatticeWeight χ₀ J)` and whose dual
kernel is explicitly unfolded on a scaled trace-dual integral ideal `J'`, yielding the left-edge
bound `‖P.Λ (s / 2)‖ ≤ K_c * ‖heckeGammaFactor p m (-v) (1 - s)‖` on any vertical line `s.re = a`
with `a < 0`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  Set Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units Topology
open scoped BigOperators ComplexConjugate Pointwise Real nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Trace-dual integral ideal scaling and harmonic/Gaussian transport -/

private theorem exists_integralIdeal_scale_dual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (d : ℕ) (J' : (Ideal (𝓞 K))⁰), 0 < d ∧
      ∀ ξ : mixedSpace K,
        ξ ∈ mixedDual K (idealLattice K I) ↔
          ∃ x : idealLattice K (FractionalIdeal.mk0 K J'),
            traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K)) = ξ := by
  set I_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)
  obtain ⟨den, hden_mem, hden_spec⟩ := (I_dual : FractionalIdeal (𝓞 K)⁰ K).isFractional
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden_mem
  set d : ℕ := Ideal.absNorm (Ideal.span ({den} : Set (𝓞 K)))
  have hd_pos : 0 < d := by
    refine Nat.pos_of_ne_zero
      ((Ideal.absNorm_eq_zero_iff (I := Ideal.span ({den} : Set (𝓞 K)))).not.mpr ?_)
    simpa [Ideal.span_singleton_eq_bot] using hden_ne
  have hd_mem : (d : 𝓞 K) ∈ Ideal.span ({den} : Set (𝓞 K)) :=
    Ideal.absNorm_mem (Ideal.span ({den} : Set (𝓞 K)))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hd_mem
  have hd_mul (y : K) (hy : y ∈ (I_dual : FractionalIdeal (𝓞 K)⁰ K)) :
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = (d : K) * y := by
    obtain ⟨b, hb⟩ := hden_spec y hy
    refine ⟨r * b, ?_⟩
    have hrK : (d : K) = algebraMap (𝓞 K) K den * algebraMap (𝓞 K) K r := by
      have := congrArg (algebraMap (𝓞 K) K) hr
      simpa using this
    rw [map_mul, hrK, hb, Algebra.smul_def]
    ring
  set J'_ideal : Ideal (𝓞 K) :=
    { carrier := {a : 𝓞 K | ∃ y ∈ (I_dual : FractionalIdeal (𝓞 K)⁰ K),
        algebraMap (𝓞 K) K a = (d : K) * y}
      add_mem' := by
        rintro a b ⟨ya, hya, ha⟩ ⟨yb, hyb, hb⟩
        exact ⟨ya + yb, (I_dual : FractionalIdeal (𝓞 K)⁰ K).1.add_mem hya hyb, by
          rw [map_add, ha, hb, mul_add]⟩
      zero_mem' := ⟨0, (I_dual : FractionalIdeal (𝓞 K)⁰ K).1.zero_mem, by simp⟩
      smul_mem' := by
        rintro c a ⟨y, hy, ha⟩
        refine ⟨c • y, (I_dual : FractionalIdeal (𝓞 K)⁰ K).1.smul_mem c hy, ?_⟩
        rw [smul_eq_mul, map_mul, ha, Algebra.smul_def]
        ring }
  have hJ'_ne : J'_ideal ≠ ⊥ := by
    have hI_ne : (I_dual : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := I_dual.ne_zero
    have hex : ∃ y : K, y ∈ (I_dual : FractionalIdeal (𝓞 K)⁰ K) ∧ y ≠ 0 := by
      by_contra h
      push Not at h
      apply hI_ne
      ext y
      simp only [FractionalIdeal.mem_zero_iff]
      exact ⟨h y, fun h0 ↦ h0.symm ▸ (I_dual : FractionalIdeal (𝓞 K)⁰ K).1.zero_mem⟩
    obtain ⟨y, hy, hy0⟩ := hex
    obtain ⟨a, ha⟩ := hd_mul y hy
    intro hbot
    have ha_mem : a ∈ J'_ideal := ⟨y, hy, ha⟩
    rw [hbot, Ideal.mem_bot] at ha_mem
    have h0 : (d : K) * y = 0 := by rw [← ha, ha_mem, map_zero]
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    exact hy0 ((mul_eq_zero.mp h0).resolve_left hdK)
  set J' : (Ideal (𝓞 K))⁰ := ⟨J'_ideal, mem_nonZeroDivisors_of_ne_zero hJ'_ne⟩
  refine ⟨d, J', hd_pos, fun ξ ↦ ?_⟩
  have hdual_eq : mixedDual K (idealLattice K I) =
      (idealLattice K I_dual).map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) :=
    mixedDual_idealLattice (I := I) (J := I_dual) rfl
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsmul_emb (z : K) :
      (d : ℝ)⁻¹ • mixedEmbedding K z = mixedEmbedding K ((d : K)⁻¹ * z) := by
    have h1 : (d : ℝ)⁻¹ • mixedEmbedding K z =
        mixedEmbedding K (algebraMap ℚ K ((d : ℚ)⁻¹) * z) := by
      have hr' : (d : ℝ)⁻¹ = ((d : ℚ)⁻¹ : ℝ) := by push_cast; rfl
      rw [hr']
      ext w <;> simp [map_mul, Algebra.smul_def]
    simpa [map_inv₀, map_natCast] using h1
  rw [hdual_eq]
  constructor
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_idealLattice K I_dual).mp hη
    obtain ⟨a, ha⟩ := hd_mul y hy
    have ha_mem : a ∈ (J' : Ideal (𝓞 K)) := ⟨y, hy, ha⟩
    have hx_mem : mixedEmbedding K (a : K) ∈ idealLattice K (FractionalIdeal.mk0 K J') := by
      rw [mem_idealLattice]
      exact ⟨(a : K), (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨a, ha_mem, rfl⟩, rfl⟩
    refine ⟨⟨mixedEmbedding K (a : K), hx_mem⟩, ?_⟩
    change traceToEuclidean K ((d : ℝ)⁻¹ • mixedEmbedding K (a : K)) =
      traceToEuclidean K (mixedEmbedding K y)
    congr 1
    rw [hsmul_emb]
    congr 1
    change (d : K)⁻¹ * algebraMap (𝓞 K) K a = y
    rw [ha, inv_mul_cancel_left₀ hdK]
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J')).mp x.2
    obtain ⟨a, ha_mem, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hz
    obtain ⟨y, hy, ha⟩ := ha_mem
    refine ⟨mixedEmbedding K y, (mem_idealLattice K I_dual).mpr ⟨y, hy, rfl⟩, ?_⟩
    change traceToEuclidean K (mixedEmbedding K y) =
      traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))
    congr 1
    rw [← hzx, hsmul_emb]
    congr 1
    change y = (d : K)⁻¹ * algebraMap (𝓞 K) K a
    rw [ha, inv_mul_cancel_left₀ hdK]

private theorem harmonicPoly_traceToEuclidean_smul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (d : ℕ) (x : mixedSpace K) :
    harmonicPoly p m (traceToEuclidean K ((d : ℝ)⁻¹ • x)) =
      (∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
        ((d : ℂ)⁻¹) ^ harmonicDeg p m * harmonicPoly p (-m) x := by
  have hreal : (∏ w : {w : InfinitePlace K // w.IsReal},
      if p w then ((traceToEuclidean K ((d : ℝ)⁻¹ • x)).1 w : ℂ) else 1) =
      ((d : ℂ)⁻¹) ^ (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) *
      (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isReal]
    cases p w <;> simp
  have hcomplex : (∏ w : {w : InfinitePlace K // w.IsComplex},
      if 0 ≤ m w then ((traceToEuclidean K ((d : ℝ)⁻¹ • x)).2 w) ^ (m w).natAbs
      else conj ((traceToEuclidean K ((d : ℝ)⁻¹ • x)).2 w) ^ (m w).natAbs) =
      (∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
      ((d : ℂ)⁻¹) ^ (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs else conj (x.2 w) ^ ((-m) w).natAbs) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isComplex]
    have hsm : (((d : ℝ)⁻¹ • x).2 w) = ((d : ℂ)⁻¹) * x.2 w := by
      change (d : ℝ)⁻¹ • x.2 w = _
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hsm, map_mul, Complex.conj_inv, Complex.conj_natCast]
    rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
    · have h1 : ¬ (0 ≤ m w) := not_le.mpr hlt
      have h2 : 0 ≤ (-m) w := by simp [Pi.neg_apply]; omega
      rw [ite_eq_right h1, ite_eq_left h2, Pi.neg_apply, Int.natAbs_neg, map_mul, map_mul,
        Complex.conj_ofNat, Complex.conj_inv, Complex.conj_natCast, Complex.conj_conj,
        mul_pow, mul_pow]
      ring
    · simp [heq, Pi.neg_apply]
    · have h1 : 0 ≤ m w := hgt.le
      have h2 : ¬ (0 ≤ (-m) w) := by simp [Pi.neg_apply]; omega
      rw [ite_eq_left h1, ite_eq_right h2, Pi.neg_apply, Int.natAbs_neg, mul_pow, mul_pow]
      ring
  rw [harmonicPoly_def, harmonicPoly_def, hreal, hcomplex, harmonicDeg_eq_sum_add_sum, pow_add]
  ring

private theorem archGaussian_traceToEuclidean_smul
    (d : ℕ) (y : realSpace K) (x : mixedSpace K) :
    archGaussian y (traceToEuclidean K ((d : ℝ)⁻¹ • x)) =
      archGaussian ((fun w : InfinitePlace K ↦ ((mult w : ℝ) / (d : ℝ)) ^ 2) * y) x := by
  rw [archGaussian_apply, archGaussian_apply]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [normAtPlace_traceToEuclidean, Pi.mul_apply]
  have hsm : normAtPlace w ((d : ℝ)⁻¹ • x) = (d : ℝ)⁻¹ * normAtPlace w x := by
    rcases isReal_or_isComplex w with hw | hw
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
      change ‖(d : ℝ)⁻¹ * x.1 ⟨w, hw⟩‖ = _
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
      change ‖(d : ℝ)⁻¹ • x.2 ⟨w, hw⟩‖ = _
      rw [_root_.norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  rw [hsm]
  ring

private theorem archChar_neg_eq_conj
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (x : mixedSpace K) :
    archChar p (-m) (-v) x = conj (archChar p m v x) := by
  rw [archChar_def, archChar_def, map_mul, map_prod]
  congr 1
  · rw [harmonicPoly_def, harmonicPoly_def, map_mul, map_prod, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      cases p w <;> simp
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
      · have h1 : ¬ (0 ≤ m w) := not_le.mpr hlt
        have h2 : 0 ≤ (-m) w := by simp [Pi.neg_apply]; omega
        rw [ite_eq_left h2, ite_eq_right h1, Pi.neg_apply, Int.natAbs_neg, map_pow,
          Complex.conj_conj]
      · simp [heq, Pi.neg_apply]
      · have h1 : 0 ≤ m w := hgt.le
        have h2 : ¬ (0 ≤ (-m) w) := by simp [Pi.neg_apply]; omega
        rw [ite_eq_right h2, ite_eq_left h1, Pi.neg_apply, Int.natAbs_neg, map_pow]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_neg, Pi.neg_apply, Complex.ofReal_neg]
    rcases eq_or_lt_of_le (normAtPlace_nonneg w x) with h0 | hpos
    · rw [← h0, Complex.ofReal_zero]
      by_cases hex : (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) = 0
      · have hex' : (-(harmonicPlaceDeg p m w : ℂ) +
            Complex.I * (mult w : ℂ) * -(v w : ℂ)) = 0 := by
          have := congrArg conj hex
          simpa [map_add, map_neg, map_mul, Complex.conj_I] using this
        rw [hex, hex', Complex.cpow_zero, map_one]
      · have hex' : (-(harmonicPlaceDeg p m w : ℂ) +
            Complex.I * (mult w : ℂ) * -(v w : ℂ)) ≠ 0 := fun h ↦ hex <| by
          have := congrArg conj h
          simpa [map_add, map_neg, map_mul, Complex.conj_I] using this
        rw [Complex.zero_cpow hex, Complex.zero_cpow hex', map_zero]
    · have harg : (normAtPlace w x : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
      have hconj := Complex.cpow_conj (normAtPlace w x : ℂ)
        (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) harg
      rw [Complex.conj_ofReal] at hconj
      rw [← hconj]
      congr 1
      simp [map_add, map_neg, map_mul, Complex.conj_I]

private theorem archChar_neg_mul_self
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    archChar p (-m) (-v) x * archChar p m v x = 1 := by
  rw [archChar_neg_eq_conj, Complex.conj_mul', norm_archChar p m v hx]
  norm_num

/-! ### 2. Unit compatibility of the dual coset weight -/

private theorem finiteCondLatticeWeight_unit_smul_eq
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    finiteCondLatticeWeight χ J
        ((u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) x) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K ((u : 𝓞 K) : K)) *
        finiteCondLatticeWeight χ J x := by
  have hx := idealLatticePreimage_spec J x
  set a : 𝓞 K := idealLatticePreimage J x
  have hux_emb : mixedEmbedding K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * a : 𝓞 K) =
      (((u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) x :
        idealLattice K (FractionalIdeal.mk0 K J)) : mixedSpace K) := by
    rw [Units.unitSMulIdealLatticeEquiv_apply, ← hx.2, mixedEmbedding.unitSMul_smul, ← map_mul]
    simp
  rw [finiteCondLatticeWeight_eq χ J _ hux_emb, finiteCondLatticeWeight_eq χ J x hx.2]
  have hu_cop (v : (𝓞 K)ˣ) : ∀ p ∈ (finiteConductorModulus χ).support, (v : 𝓞 K) ∉ p.asIdeal :=
    fun p _ hm ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm v.isUnit)
  have huK : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK
  have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := by
    rw [toPrincipalIdeal_eq_iff, Units.val_one]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
    rw [hprin_u]; exact Subgroup.one_mem _
  have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
  have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
    have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
        idealsPrimeTo (finiteConductorModulus χ)) = 1 := Subtype.ext hprin_u
    rw [heq, map_one, Units.val_one]
  have hu_prod : finiteCondWeightRing χ (u : 𝓞 K) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uK : K)) = 1 := by
    rw [finiteCondWeightRing_apply_of_ne_zero χ u.ne_zero (hu_cop u),
      ← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← Units.val_mul, ← hu_id, h1]
  have hu_inv_eq : finiteCondWeightRing χ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uK : K)) := by
    have hmul1 : finiteCondWeightRing χ (u : 𝓞 K) *
        finiteCondWeightRing χ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
      rw [← finiteCondWeightRing_mul_of_coprime χ (hu_cop u) (hu_cop u⁻¹)]
      have h1' : (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by exact_mod_cast Units.mul_inv u
      rw [h1', finiteCondWeightRing_apply_of_ne_zero χ one_ne_zero (hu_cop 1)]
      have hprod1 : (∏ v ∈ (finiteConductorModulus χ).support,
          χ.finiteComponent v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom
            (Units.mk0 ((1 : 𝓞 K) : K) (by simp)))) = 1 :=
        Finset.prod_eq_one fun v _ ↦ by
          have : Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom
              (Units.mk0 ((1 : 𝓞 K) : K) (by simp)) = 1 := by apply Units.ext; simp
          rw [this, map_one]
      rw [hprod1, inv_one, Units.val_one]
    have hne : finiteCondWeightRing χ (u : 𝓞 K) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hu_prod; exact zero_ne_one hu_prod
    apply mul_left_cancel₀ hne
    rw [hmul1, hu_prod]
  by_cases hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal
  · rw [finiteCondWeightRing_mul_of_coprime χ (hu_cop u⁻¹) hcop, hu_inv_eq]; rfl
  · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support,
        ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * a ∉ v.asIdeal := fun h ↦
      hcop fun v hv ha_mem ↦ h v hv (v.asIdeal.mul_mem_left _ ha_mem)
    rw [finiteCondWeightRing_apply_of_not_coprime χ hnot,
      finiteCondWeightRing_apply_of_not_coprime χ hcop, mul_zero]

private def dualCosetSum (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_dualCosetSum_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖dualCosetSum L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  unfold dualCosetSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp,
    show (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one]

private theorem dualCosetSum_traceToEuclidean_unit_compat
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰) (d : ℕ) (J' : (Ideal (𝓞 K))⁰)
    (hdual : ∀ x : idealLattice K (FractionalIdeal.mk0 K J'),
      traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K)) ∈
        mixedDual K (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))))
    [instF : Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J')) :
    dualCosetSum
        (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J))
        (finiteCondLatticeWeight χ J)
        (traceToEuclidean K ((d : ℝ)⁻¹ •
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x :
            idealLattice K (FractionalIdeal.mk0 K J')) : mixedSpace K))) *
      archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (u • (x : mixedSpace K)) =
      dualCosetSum
          (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
            mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
          (idealLattice K (FractionalIdeal.mk0 K J))
          (finiteCondLatticeWeight χ J)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (x : mixedSpace K) := by
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M := idealLattice K (FractionalIdeal.mk0 K J)
  let L := idealLattice K (FractionalIdeal.mk0 K (J * 𝔣0))
  let Q := M ⧸ L.comap M.subtype
  have hLM : L ≤ M := idealLattice_mul_le J 𝔣0
  have hinner_u (a : M) :
      mixedInner K (a : mixedSpace K)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (u • (x : mixedSpace K)))) =
        mixedInner K (u • (a : mixedSpace K))
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) := by
    obtain ⟨ka, _, hka⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp a.2
    obtain ⟨kx, _, hkx⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J')).mp x.2
    have hsmul_emb (z : K) :
        (d : ℝ)⁻¹ • mixedEmbedding K z = mixedEmbedding K ((d : K)⁻¹ * z) := by
      have hr : (d : ℝ)⁻¹ = ((d : ℚ)⁻¹ : ℝ) := by push_cast; rfl
      have h1 : ((d : ℚ)⁻¹ : ℝ) • mixedEmbedding K z =
          mixedEmbedding K (algebraMap ℚ K ((d : ℚ)⁻¹) * z) := by
        ext w <;> simp [map_mul, Algebra.smul_def]
      simpa [hr, map_inv₀, map_natCast] using h1
    rw [← hka, ← hkx, mixedEmbedding.unitSMul_smul, mixedEmbedding.unitSMul_smul,
      ← map_mul, ← map_mul, hsmul_emb, hsmul_emb,
      mixedInner_mixedEmbedding_traceToEuclidean, mixedInner_mixedEmbedding_traceToEuclidean]
    congr 2
    ring
  have hunit_sub (v : (𝓞 K)ˣ) (y₁ y₂ : M) :
      v.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (y₁ - y₂) =
        v.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y₁ -
        v.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y₂ := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Units.unitSMulIdealLatticeEquiv_apply,
      Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
      Submodule.coe_sub, mixedEmbedding.unitSMul_smul, mixedEmbedding.unitSMul_smul,
      mixedEmbedding.unitSMul_smul, mul_sub]
  have hL_unit (v : (𝓞 K)ˣ) (y : M) (hy : y ∈ L.comap M.subtype) :
      (v.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y) ∈ L.comap M.subtype := by
    rw [Submodule.mem_comap, Submodule.coe_subtype, Units.unitSMulIdealLatticeEquiv_apply]
    have h := (v.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K (J * 𝔣0)) ⟨y.1, hy⟩).2
    rwa [Units.unitSMulIdealLatticeEquiv_apply] at h
  have hinv_cancel_left (y : M) :
      u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
        (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y) = y := by
    apply Subtype.ext
    rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
      inv_smul_smul]
  have hinv_cancel_right (y : M) :
      u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
        (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y) = y := by
    apply Subtype.ext
    rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
      smul_inv_smul]
  let eQ : Q ≃ Q :=
    { toFun := Quotient.lift (fun y : M ↦ Submodule.Quotient.mk
          (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y)) fun y₁ y₂ h ↦ by
        rw [Submodule.Quotient.eq]
        have hdiff : y₁ - y₂ ∈ L.comap M.subtype :=
          (Submodule.Quotient.eq (L.comap M.subtype)).mp (Quotient.sound h)
        rw [← hunit_sub u y₁ y₂]
        exact hL_unit u (y₁ - y₂) hdiff
      invFun := Quotient.lift (fun y : M ↦ Submodule.Quotient.mk
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y)) fun y₁ y₂ h ↦ by
        rw [Submodule.Quotient.eq]
        have hdiff : y₁ - y₂ ∈ L.comap M.subtype :=
          (Submodule.Quotient.eq (L.comap M.subtype)).mp (Quotient.sound h)
        rw [← hunit_sub u⁻¹ y₁ y₂]
        exact hL_unit u⁻¹ (y₁ - y₂) hdiff
      left_inv := fun q ↦ Quotient.inductionOn' q fun y ↦ by
        change Submodule.Quotient.mk (u⁻¹.unitSMulIdealLatticeEquiv _
          (u.unitSMulIdealLatticeEquiv _ y)) = Submodule.Quotient.mk y
        rw [hinv_cancel_left]
      right_inv := fun q ↦ Quotient.inductionOn' q fun y ↦ by
        change Submodule.Quotient.mk (u.unitSMulIdealLatticeEquiv _
          (u⁻¹.unitSMulIdealLatticeEquiv _ y)) = Submodule.Quotient.mk y
        rw [hinv_cancel_right] }
  have hexp_per (y₁ y₂ : M) (hdiff : y₁ - y₂ ∈ L.comap M.subtype) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (y₁ : mixedSpace K)
            (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (y₂ : mixedSpace K)
            (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) : ℂ)) := by
    obtain ⟨n, hn⟩ := mem_mixedDual.mp (hdual x) (y₁ - y₂ : mixedSpace K) hdiff
    have h1 : mixedInner K ((y₁ : mixedSpace K) - (y₂ : mixedSpace K))
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) =
        mixedInner K (y₁ : mixedSpace K)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) -
        mixedInner K (y₂ : mixedSpace K)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) := by
      rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← mixedInnerBilin_apply,
        map_sub, LinearMap.sub_apply]
    have hlin : mixedInner K (y₁ : mixedSpace K)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) =
        mixedInner K (y₂ : mixedSpace K)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) + (n : ℝ) := by
      linarith
    rw [hlin, Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        by ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2pi, mul_one]
  have hcoset_shift :
      @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ J)
        (traceToEuclidean K ((d : ℝ)⁻¹ •
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x :
            idealLattice K (FractionalIdeal.mk0 K J')) : mixedSpace K))) =
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K ((u : 𝓞 K) : K)) *
        @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ J)
          (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) := by
    unfold dualCosetSum
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv eQ _ _ fun q ↦ ?_
    rw [Units.unitSMulIdealLatticeEquiv_apply, hinner_u q.out]
    set y₁ : M := u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q.out
    set y₂ : M := (eQ q).out
    have hq_eq : Submodule.Quotient.mk (p := L.comap M.subtype) y₁ =
        Submodule.Quotient.mk (p := L.comap M.subtype) y₂ := by
      rw [Submodule.Quotient.mk_out]
      have hmk : eQ (Submodule.Quotient.mk q.out) = Submodule.Quotient.mk y₁ := rfl
      rw [Submodule.Quotient.mk_out] at hmk
      exact hmk.symm
    have hdiff : y₁ - y₂ ∈ L.comap M.subtype :=
      (Submodule.Quotient.eq (L.comap M.subtype)).mp hq_eq
    have hy₁_val : (y₁ : mixedSpace K) = u • (q.out : mixedSpace K) :=
      Units.unitSMulIdealLatticeEquiv_apply u _ _
    rw [← hy₁_val, hexp_per y₁ y₂ hdiff]
    have hq_out_eq : finiteCondLatticeWeight χ J q.out =
        finiteCondLatticeWeight χ J
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y₂) := by
      have hdiff_inv : q.out - u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y₂ ∈
          L.comap M.subtype := by
        have h1 : q.out - u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y₂ =
            u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (y₁ - y₂) := by
          rw [hunit_sub u⁻¹ y₁ y₂, hinv_cancel_left]
        rw [h1]
        exact hL_unit u⁻¹ (y₁ - y₂) hdiff
      set z₀ := u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y₂
      have heq : q.out = z₀ + ⟨(q.out - z₀ : M).1, hLM hdiff_inv⟩ := Subtype.ext (by simp)
      conv_lhs => rw [heq]
      exact finiteCondLatticeWeight_add_mem χ J z₀ ⟨(q.out - z₀ : M).1, hdiff_inv⟩
    rw [hq_out_eq, finiteCondLatticeWeight_unit_smul_eq hχ havg J u y₂]
    ring
  rw [hcoset_shift, mixedEmbedding.unitSMul_smul, archChar_mul]
  have hu_norm : mixedEmbedding.norm (mixedEmbedding K ((u : 𝓞 K) : K)) ≠ 0 := by
    rw [mixedEmbedding.norm_unit]; exact one_ne_zero
  have hcancel : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K ((u : 𝓞 K) : K)) *
      archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K ((u : 𝓞 K) : K)) = 1 := by
    rw [mul_comm]
    exact archChar_neg_mul_self _ _ _ hu_norm
  linear_combination @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ J)
    (traceToEuclidean K ((d : ℝ)⁻¹ • (x : mixedSpace K))) *
    archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ) (x : mixedSpace K) *
    hcancel

/-! ### 3. Local Poisson transformation and dual-unfolded `WeakFEPair` -/

private theorem local_weightedLatticeTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [instF : Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ dualCosetSum L M c (ξ : mixedSpace K)) y⁻¹) := by
  let Q := M ⧸ L.comap M.subtype
  have hB : ∀ x : M, ‖c x‖ ≤ ∑ q : Q, ‖c q.out‖ := fun x ↦ by
    set q : Q := Submodule.Quotient.mk x
    have hdiff : x - q.out ∈ L.comap M.subtype := by
      rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
    have hx : x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ := Subtype.ext (by simp)
    have heq : c x = c q.out := by
      conv_lhs => rw [hx]; exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
    rw [heq]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)
  let e : Q × L ≃ M :=
    { toFun := fun z ↦ z.1.out + ⟨z.2.1, hLM z.2.2⟩
      invFun := fun x ↦
        (Submodule.Quotient.mk x,
          ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).1, by
            have hmem : x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out ∈
                L.comap M.subtype := by
              rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out _).symm
            exact hmem⟩)
      left_inv := fun ⟨q, ℓ⟩ ↦ by
        have hmk : Submodule.Quotient.mk (p := L.comap M.subtype)
            (q.out + ⟨ℓ.1, hLM ℓ.2⟩) = q := by
          have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.1, hLM ℓ.2⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ℓ.2
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
        exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) := by
    have hW : archWeight p m v y ≠ 0 := by
      rw [archWeight_def, Finset.prod_ne_zero_iff]
      intro w _
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
    exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
  have hsum_QL : Summable fun z : Q × L ↦
      c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
    (e.summable_iff).mpr hsum_M
  have htsum_split :
      (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
        ∑ q : Q, c q.out *
          ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL (fun q ↦ hsum_QL.comp_injective
      (fun _ _ h ↦ by simpa using h)), tsum_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  have hpois (q : Q) :
      (∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K))) =
        (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
          ∑' ξ : mixedDual K L,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L
      (archGaussianHarmonicSchwartz p m y hy) (q.out : mixedSpace K)
    simp only [archGaussianHarmonicSchwartz_apply] at h1
    rw [h1]
    have h2 : (fun ξ : mixedDual K L ↦
        mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ))) =
        fun ξ : mixedDual K L ↦
          ((-Complex.I) ^ harmonicDeg p m *
            (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
      funext ξ; rw [mixedFourier_archGaussianHarmonic p m y hy]; ring
    have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
      funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
    rw [hf_eq, h2, tsum_mul_left]; ring
  have hsum_dual (q : Q) :
      Summable fun ξ : mixedDual K L ↦
        c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    refine Summable.of_norm_bounded
      ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖) fun ξ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 by
        simp [Complex.mul_re],
      Real.exp_zero, one_mul]
  rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum_split]
  simp_rw [hpois]
  have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
      ∑' ξ : mixedDual K L, dualCosetSum L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
    refine tsum_congr fun ξ ↦ ?_
    rw [dualCosetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  set C₀ : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
      C₀ * ∑' ξ : mixedDual K L, dualCosetSum L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    rw [← hswap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull]
  have hW := archWeight_mul_inv_pow p m v hy
  set S_dual : ℂ := ∑' ξ : mixedDual K L,
    dualCosetSum L M c (ξ : mixedSpace K) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)
  change archWeight p m v y * (C₀ * S_dual) =
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * ((ZLattice.covolume L : ℂ)⁻¹ *
      (-Complex.I) ^ harmonicDeg p m * (archWeight p m (-v) y⁻¹ * S_dual))
  rw [← hW]
  dsimp only [C₀]
  ring

/-- **Dual-unfolded `WeakFEPair` for a class ideal `J`**: for a normalized unitary Hecke character
`χ₀` (`χ₀.shift = 0`, `heckeAvgImShift χ₀ = 0`), a nonzero integral ideal `J`, and a unit
fundamental domain `D`, there exists a `WeakFEPair ℂ` `P` of weight `k = 1 / 2` and root number
`ε = 1` whose primal kernel is `weightedMellinKernel p m v D M (finiteCondLatticeWeight χ₀ J)`
with constant term `weightedMellinConst`, and such that for every `a < 0` there is a constant
`K_c ≥ 0` with `‖P.Λ (s / 2)‖ ≤ K_c * ‖heckeGammaFactor p m (-v) (1 - s)‖` on `s.re = a`. -/
theorem exists_dualUnfolded_weakFEPair
    {χ₀ : HeckeCharacter K} (hχ₀ : χ₀.shift = 0) (havg₀ : heckeAvgImShift χ₀ = 0)
    (J : (Ideal (𝓞 K))⁰) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    [Finite (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ₀.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ₀.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)] :
    ∃ P : WeakFEPair ℂ,
      P.k = 1 / 2 ∧ P.ε = 1 ∧
      P.f = weightedMellinKernel (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀)
        D (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ₀ J) ∧
      P.f₀ = weightedMellinConst (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀)
        D (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ₀ J) ∧
      ∀ a : ℝ, a < 0 → ∃ K_c : ℝ, 0 ≤ K_c ∧ ∀ s : ℂ, s.re = a →
        ‖P.Λ (s / 2)‖ ≤
          K_c * ‖heckeGammaFactor (heckeRealParity χ₀) (heckeComplexFreq χ₀)
            (-heckeImagExp χ₀) (1 - s)‖ := by
  let instF : Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ₀.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ₀.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype) := Fintype.ofFinite _
  let p := heckeRealParity χ₀
  let m := heckeComplexFreq χ₀
  let v := heckeImagExp χ₀
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ₀.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ₀.finiteConductor_ne_bot⟩
  let M := idealLattice K (FractionalIdeal.mk0 K J)
  let L := idealLattice K (FractionalIdeal.mk0 K (J * 𝔣0))
  have hLM : L ≤ M := idealLattice_mul_le J 𝔣0
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ₀
  have hnegv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hv_sum, neg_zero]
  obtain ⟨d, J', hd_pos, hJ'_dual⟩ :=
    exists_integralIdeal_scale_dual (FractionalIdeal.mk0 K (J * 𝔣0))
  let M' := idealLattice K (FractionalIdeal.mk0 K J')
  let T_d : mixedSpace K ≃L[ℝ] mixedSpace K :=
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (d : ℝ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')))).trans
      (traceToEuclidean K)
  have hT_d_apply (x : mixedSpace K) : T_d x = traceToEuclidean K ((d : ℝ)⁻¹ • x) := rfl
  let e_lat : M' ≃ mixedDual K L :=
    { toFun := fun x ↦ ⟨T_d (x : mixedSpace K), (hJ'_dual _).mpr ⟨x, rfl⟩⟩
      invFun := fun ξ ↦ ((hJ'_dual ξ.1).mp ξ.2).choose
      left_inv := fun x ↦ Subtype.ext (T_d.injective ((hJ'_dual _).mp
        ((hJ'_dual (T_d x.1)).mpr ⟨x, rfl⟩)).choose_spec)
      right_inv := fun ξ ↦ Subtype.ext ((hJ'_dual ξ.1).mp ξ.2).choose_spec }
  let c' : M' → ℂ := fun x ↦
    @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ₀ J) (T_d (x : mixedSpace K))
  let B_c : ℝ := ∑ q : M ⧸ L.comap M.subtype, ‖finiteCondLatticeWeight χ₀ J q.out‖
  have hB_c0 : 0 ≤ B_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc'_bdd : ∀ x : M', ‖c' x‖ ≤ B_c := fun x ↦ @norm_dualCosetSum_le K _ _ L M instF _ _
  let α_vec : realSpace K := fun w ↦ ((mult w : ℝ) / (d : ℝ)) ^ 2
  have hα_pos : ∀ w, 0 < α_vec w := fun w ↦
    sq_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w))))
      (Nat.cast_pos.mpr hd_pos))
  let α_norm : ℝ := archNorm α_vec
  have hα_norm_pos : 0 < α_norm := archNorm_pos hα_pos
  let s_α : normOneSurface K := ⟨surfacePart α_vec, surfacePart_mem_normOneSurface hα_pos⟩
  let D' : Set (realSpace K) := (s_α.1 * ·) '' D⁻¹
  have hD' : IsUnitFundamentalDomain K D' := hD.inv.mul s_α.2
  let C_harm : ℂ := (∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
    ((d : ℂ)⁻¹) ^ harmonicDeg p m
  have hWα_ne : archWeight p (-m) (-v) α_vec ≠ 0 := by
    rw [archWeight_def, Finset.prod_ne_zero_iff]
    intro w _
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hα_pos w).ne'))
  let C_tot : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (C_harm * (archWeight p (-m) (-v) α_vec)⁻¹)
  have hW_eq (y : realSpace K) (hy : ∀ w, 0 < y w) :
      archWeight p m (-v) y = (archWeight p (-m) (-v) α_vec)⁻¹ *
        archWeight p (-m) (-v) (α_vec * y) := by
    have h1 : archWeight p m (-v) y = archWeight p (-m) (-v) y := by
      rw [archWeight_def, archWeight_def]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [harmonicPlaceDeg_neg]
    rw [h1, archWeight_mul p (-m) (-v) hα_pos hy, inv_mul_cancel_left₀ hWα_ne]
  have htheta_eq (y : realSpace K) (hy : ∀ w, 0 < y w) :
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ₀ J)
              (ξ : mixedSpace K)) y =
        C_tot * weightedLatticeTheta p (-m) (-v) M' c' (α_vec * y) := by
    rw [weightedLatticeTheta_def, weightedLatticeTheta_def, hW_eq y hy, ← e_lat.tsum_eq]
    have hts : (∑' x : M', @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ₀ J)
          ((e_lat x : mixedDual K L) : mixedSpace K) *
          archGaussianHarmonic p m y ((e_lat x : mixedDual K L) : mixedSpace K)) =
        C_harm * ∑' x : M', c' x * archGaussianHarmonic p (-m) (α_vec * y) (x : mixedSpace K) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      have he_val : ((e_lat x : mixedDual K L) : mixedSpace K) = T_d x.1 := rfl
      rw [he_val, archGaussianHarmonic_apply, archGaussianHarmonic_apply]
      have hc'_eq : @dualCosetSum K _ _ L M instF (finiteCondLatticeWeight χ₀ J) (T_d x.1) =
          c' x := rfl
      rw [hc'_eq, hT_d_apply, harmonicPoly_traceToEuclidean_smul p m d x.1,
        archGaussian_traceToEuclidean_smul d y x.1]
      dsimp only [C_harm, α_vec]
      ring
    rw [hts]
    dsimp only [C_tot]
    ring
  let P : WeakFEPair ℂ :=
    { f := weightedMellinKernel p m v D M (finiteCondLatticeWeight χ₀ J)
      g := fun u ↦ C_tot * weightedMellinKernel p (-m) (-v) D' M' c' (α_norm * u)
      f₀ := weightedMellinConst p m v D M (finiteCondLatticeWeight χ₀ J)
      g₀ := C_tot * weightedMellinConst p (-m) (-v) D' M' c'
      k := 1 / 2
      hk := by norm_num
      ε := 1
      hε := one_ne_zero
      hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ₀ J)).locallyIntegrableOn
          measurableSet_Ioi
      hg_int := by
        have hcont : ContinuousOn
            (fun u ↦ C_tot * weightedMellinKernel p (-m) (-v) D' M' c' (α_norm * u)) (Ioi 0) :=
          continuousOn_const.mul ((continuousOn_weightedMellinKernel p (-m) (-v)
            hD'.measurableSet hD'.isBounded M' hB_c0 hc'_bdd).comp
            (continuous_const.mul continuous_id).continuousOn
            (fun u (hu : 0 < u) ↦ mul_pos hα_norm_pos hu))
        exact hcont.locallyIntegrableOn measurableSet_Ioi
      hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv_sum hD.measurableSet
        hD.isBounded hD.subset M zero_le_one (norm_finiteCondLatticeWeight_le_one hχ₀ J) r
      hg_top := fun r ↦ by
        have hfun : (fun u ↦ C_tot * weightedMellinKernel p (-m) (-v) D' M' c' (α_norm * u) -
              C_tot * weightedMellinConst p (-m) (-v) D' M' c') =
            fun u ↦ C_tot * (weightedMellinKernel p (-m) (-v) D' M' c' (α_norm * u) -
              weightedMellinConst p (-m) (-v) D' M' c') :=
          funext fun u ↦ by ring
        rw [hfun]
        have hcomp := (isBigO_weightedMellinKernel_sub_const p (-m) (-v) hnegv_sum
          hD'.measurableSet hD'.isBounded hD'.subset M' hB_c0 hc'_bdd r).comp_tendsto
          (tendsto_id.const_mul_atTop hα_norm_pos)
        have hscale : (fun u : ℝ ↦ (α_norm * u) ^ r) =O[atTop] (fun u : ℝ ↦ u ^ r) := by
          refine Asymptotics.IsBigO.of_bound (α_norm ^ r) ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          rw [Real.mul_rpow hα_norm_pos.le hu.le, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (mul_pos (Real.rpow_pos_of_pos hα_norm_pos r) (Real.rpow_pos_of_pos hu r)),
            abs_of_pos (Real.rpow_pos_of_pos hu r)]
        exact (hcomp.trans hscale).const_mul_left C_tot
      h_feq := fun u hu ↦ by
        rw [one_mul, smul_eq_mul]
        have hpre1 : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
          ext x; simp
        have hpre2 : surfaceMul s_α ⁻¹' (Subtype.val ⁻¹' D') = Subtype.val ⁻¹' D⁻¹ := by
          ext x
          simp only [Set.mem_preimage, surfaceMul_apply, D']
          exact Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦
            mul_left_cancel₀ ((mem_normOneSurface.mp s_α.2).1 w).ne' (congrFun hab w)
        have hpt1 (x : normOneSurface K) :
            weightedLatticeTheta p m v M (finiteCondLatticeWeight χ₀ J)
                (surfaceScale (x : realSpace K) (1 / u)) =
              ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                (C_tot * weightedLatticeTheta p (-m) (-v) M' c'
                  (surfaceScale (surfaceMul s_α (surfaceInv K x) : realSpace K) (α_norm * u))) := by
          have hpos := surfaceScale_pos (mem_normOneSurface.mp x.2).1 (one_div_pos.mpr hu)
          rw [@local_weightedLatticeTheta_inv K _ _ p m v L M _ _ _ hLM instF _
              (finiteCondLatticeWeight_add_mem χ₀ J) _ hpos,
            archNorm_surfaceScale_of_mem_normOneSurface x.2 (one_div_pos.mpr hu).le,
            surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv,
            Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
            neg_neg, Complex.ofReal_cpow hu.le, ← surfaceInv_apply x,
            htheta_eq _ (surfaceScale_pos (mem_normOneSurface.mp (surfaceInv K x).2).1 hu)]
          congr 2
          · norm_num
          · congr 2
            ext w
            simp only [Pi.mul_apply, surfaceMul_apply, surfaceScale_apply, s_α,
              surfacePart_apply _ hα_norm_pos.le, Real.mul_rpow hα_norm_pos.le hu.le]
            have hne : α_norm ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
              (Real.rpow_pos_of_pos hα_norm_pos _).ne'
            dsimp only [α_norm] at hne ⊢
            field_simp [hne]
        rw [weightedMellinKernel_def, weightedMellinKernel_def,
          integral_congr_ae (Filter.Eventually.of_forall hpt1), integral_const_mul,
          integral_const_mul, ← hpre1,
          measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
            (fun y : normOneSurface K ↦ weightedLatticeTheta p (-m) (-v) M' c'
              (surfaceScale (surfaceMul s_α y : realSpace K) (α_norm * u))),
          ← hpre2,
          (measurePreserving_surfaceMul s_α).setIntegral_preimage_emb
            (surfaceMul s_α).measurableEmbedding
            (fun z : normOneSurface K ↦ weightedLatticeTheta p (-m) (-v) M' c'
              (surfaceScale z.1 (α_norm * u)))] }
  refine ⟨P, rfl, rfl, rfl, rfl, fun a ha ↦ ?_⟩
  have h1a : 1 < 1 - a := by linarith
  have hsum_norm : Summable fun x : idealSet K J' ↦
      (mixedEmbedding.norm x.1 : ℝ) ^ (-(1 - a)) := by
    have hhs := (hasSum_norm_cpow_idealSet J' (s := ((1 - a : ℝ) : ℂ))
      (by simpa using h1a)).summable.norm
    refine hhs.congr fun x ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (fundamentalCone.norm_pos_of_mem x.2.1)]
    simp
  set S_dual : ℝ := ∑' x : idealSet K J', (mixedEmbedding.norm x.1 : ℝ) ^ (-(1 - a))
  have hS_dual0 : 0 ≤ S_dual := tsum_nonneg fun x ↦
    Real.rpow_nonneg (fundamentalCone.norm_pos_of_mem x.2.1).le _
  refine ⟨‖C_tot‖ * α_norm ^ (-(1 - a) / 2) * (B_c * S_dual), by positivity, fun s hsre ↦ ?_⟩
  have h1s_re : 1 < (1 - s).re := by simp [hsre, h1a]
  have hfe : P.Λ (s / 2) = P.symm.Λ ((1 - s) / 2) := by
    have h := P.functional_equation ((1 - s) / 2)
    have hk : (P.k : ℂ) - (1 - s) / 2 = s / 2 := by
      change ((1 / 2 : ℝ) : ℂ) - (1 - s) / 2 = s / 2
      push_cast; ring
    have hε : P.ε = 1 := rfl
    rw [hk, hε, one_smul] at h
    exact h
  have hhalf_re : P.symm.k < ((1 - s) / 2).re := by
    change (1 / 2 : ℝ) < ((1 - s) / 2).re
    rw [Complex.div_ofNat_re]; linarith
  have hm_eq : P.symm.Λ ((1 - s) / 2) = mellin (fun u ↦ P.g u - P.g₀) ((1 - s) / 2) :=
    (P.symm.hasMellin hhalf_re).2.symm
  have hm_congr : mellin (fun u ↦ P.g u - P.g₀) ((1 - s) / 2) =
      C_tot * ((α_norm : ℂ) ^ (-((1 - s) / 2)) *
        mellin (fun u ↦ weightedMellinKernel p (-m) (-v) D' M' c' u -
          weightedMellinConst p (-m) (-v) D' M' c') ((1 - s) / 2)) := by
    set F' : ℝ → ℂ := fun t ↦
      weightedMellinKernel p (-m) (-v) D' M' c' t - weightedMellinConst p (-m) (-v) D' M' c'
    have hfun : (fun u ↦ P.g u - P.g₀) = fun u ↦ C_tot • F' (α_norm * u) :=
      funext fun u ↦ by change C_tot * _ - C_tot * _ = C_tot * _; ring
    rw [hfun, mellin_const_smul, mellin_comp_mul_left F' ((1 - s) / 2) hα_norm_pos,
      smul_eq_mul, smul_eq_mul]
  have hc'_unit : ∀ (u : (𝓞 K)ˣ) (x : M'),
      c' (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x) *
        archChar p (-m) (-v) (u • (x : mixedSpace K)) =
      c' x * archChar p (-m) (-v) (x : mixedSpace K) := fun u x ↦
    @dualCosetSum_traceToEuclidean_unit_compat K _ _ χ₀ hχ₀ havg₀ J d J'
      (fun y ↦ (hJ'_dual _).mpr ⟨y, rfl⟩) instF u x
  have hunfold := mellin_weightedMellinKernel_sub_const p (-m) (-v) hnegv_sum hD' J'
    hB_c0 hc'_bdd hc'_unit h1s_re
  set dualSeries : ℂ := ∑' x : idealSet K J', c' ⟨x.1, x.2.2⟩ * archChar p (-m) (-v) x.1 *
    ((mixedEmbedding.norm x.1 : ℝ) : ℂ) ^ (-(1 - s))
  have hnorm_tot : ‖P.Λ (s / 2)‖ =
      ‖C_tot‖ * (α_norm ^ (-(1 - a) / 2) *
        (‖heckeGammaFactor p m (-v) (1 - s)‖ * ‖dualSeries‖)) := by
    rw [hfe, hm_eq, hm_congr, hunfold, heckeGammaFactor_neg_freq]
    simp only [norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hα_norm_pos,
      show (-((1 - s) / 2)).re = -(1 - a) / 2 by simp [Complex.div_ofNat_re, hsre]; ring]
  have hts_le : ‖dualSeries‖ ≤ B_c * S_dual := by
    dsimp only [dualSeries]
    rw [← tsum_mul_left]
    refine tsum_of_norm_bounded (hsum_norm.mul_left B_c).hasSum fun x ↦ ?_
    have hx_pos : 0 < mixedEmbedding.norm x.1 := fundamentalCone.norm_pos_of_mem x.2.1
    rw [norm_mul, norm_mul, norm_archChar p (-m) (-v) hx_pos.ne', mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      show (-(1 - s)).re = -(1 - a) by simp [hsre]]
    exact mul_le_mul_of_nonneg_right (hc'_bdd _) (Real.rpow_nonneg hx_pos.le _)
  rw [hnorm_tot]
  calc ‖C_tot‖ * (α_norm ^ (-(1 - a) / 2) *
        (‖heckeGammaFactor p m (-v) (1 - s)‖ * ‖dualSeries‖))
      ≤ ‖C_tot‖ * (α_norm ^ (-(1 - a) / 2) *
        (‖heckeGammaFactor p m (-v) (1 - s)‖ * (B_c * S_dual))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hts_le (norm_nonneg _))
          (Real.rpow_nonneg hα_norm_pos.le _)) (norm_nonneg _)
    _ = ‖C_tot‖ * α_norm ^ (-(1 - a) / 2) * (B_c * S_dual) *
          ‖heckeGammaFactor p m (-v) (1 - s)‖ := by ring

end TauCeti.LFunctions
