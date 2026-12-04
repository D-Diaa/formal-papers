/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GlobalFiberMass

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Tame
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.IntegralUnits
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Genus-Weighted Hermitian Representation Fiber Formula

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) unramified at all dyadic primes of $F$, and let $(V, H)$ be a totally
positive-definite Hermitian space of dimension $n \ge 2$ over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `GlobalFiberMass`, following H. Braun
(*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*,
CBMS
**93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études
Sci.* **93** (2001), 149–196), this module completes the automorphism-weighted representation fiber
formula across the Hermitian genus under standard Lean axioms (`0` megatheorems):

1. **Genus-weighted Hermitian representation fiber identity (`finsum` and `Fintype` forms)**:
   `sum_genus_fiber_quadFForm_eq` and `sum_fintype_genus_fiber_quadFForm_eq`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Complex Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
  LocalWittTransporters SplitFiberLattices GenusFiberGlue SplitProjectionFibers GlobalFiberMass
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting SemilocalFiberLattices LocalWittTransporters SplitFiberLattices
  GenusFiberGlue SplitProjectionFibers GlobalFiberMass

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.HyperbolicFiberCounts

section GlobalNormGenusRealization

private theorem exists_int_smul_mem_of_isFullOELattice {F E U : Type*} [Field F]
    [Field E] [NumberField E] [Algebra F E]
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    [Module (𝓞 E) U] [IsScalarTower (𝓞 E) E U]
    {L : Submodule (𝓞 E) U} (hfull : IsFullOELattice (E := E) L) (u : U) :
    ∃ D : ℤ, D ≠ 0 ∧ (D : F) • u ∈ L := by
  have hint_mem : ∀ (m : ℤ) {w : U}, w ∈ L → (m : F) • w ∈ L := fun m {w} hw ↦ by
    have hsc : (m : F) • w = (m : 𝓞 E) • w := by
      rw [← algebraMap_smul E (m : 𝓞 E) w, map_intCast, ← IsScalarTower.algebraMap_smul E (m : F),
        map_intCast]
    rw [hsc]
    exact L.smul_mem _ hw
  have hu_sp : u ∈ Submodule.span E (L : Set U) := hfull.1 ▸ Submodule.mem_top
  induction hu_sp using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [Int.cast_one, one_smul]
                                          exact hx⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]
                                      exact L.zero_mem⟩
  | add x y _ _ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, h₁⟩ := ih₁
    obtain ⟨d₂, hd₂, h₂⟩ := ih₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [Int.cast_mul, smul_add, show ((d₁ : F) * (d₂ : F)) • x = (d₂ : F) • ((d₁ : F) • x) by
      rw [mul_comm, mul_smul], mul_smul]
    exact L.add_mem (hint_mem d₂ h₁) (hint_mem d₁ h₂)
  | smul a x _ ih =>
    obtain ⟨d₁, hd₁, h₁⟩ := ih
    obtain ⟨⟨r, s, d₂, hd₂, hsd₂⟩, hr_eq⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) a
    have hd₂_ne : d₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd₂
    refine ⟨d₂ * d₁, mul_ne_zero hd₂_ne hd₁, ?_⟩
    have hda : (d₂ : E) * a = algebraMap (𝓞 E) E r := by
      dsimp only at hr_eq
      rw [hr_eq.symm, ← hsd₂, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E, eq_intCast, mul_comm]
    have hsc : ((d₂ * d₁ : ℤ) : F) • (a • x) = r • ((d₁ : F) • x) := by
      rw [Int.cast_mul, mul_smul, ← IsScalarTower.algebraMap_smul E (d₂ : F), map_intCast,
        ← IsScalarTower.algebraMap_smul E (d₁ : F), map_intCast, smul_smul, smul_smul,
        show (d₂ : E) * (d₁ : E) * a = ((d₂ : E) * a) * (d₁ : E) by ring, hda, ← smul_smul,
        algebraMap_smul E r, ← map_intCast (algebraMap F E) d₁,
        IsScalarTower.algebraMap_smul E (d₁ : F)]
    rw [hsc]
    exact L.smul_mem r h₁

/-- **Global Genus Realization of a Norm-`t` Vector**: for any `v₀ : V` with
`H.quadFForm v₀ = algebraMap (𝓞 F) F t` (`t ≠ 0`, `t - 1 ∈ badModulusIdeal F E T`), there exists a
full `𝓞 E`-lattice `L₀` in `InSameCMHermitianGenus H L L₀` containing `v₀`. -/
theorem exists_inSameCMHermitianGenus_mem_of_quadFForm_eq
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (ht_mod : t - 1 ∈ badModulusIdeal F E T)
    {v₀ : V} (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t) :
    ∃ L₀ : Submodule (𝓞 E) V,
      IsFullOELattice (E := E) L₀ ∧ InSameCMHermitianGenus H L L₀ ∧ v₀ ∈ L₀ := by
  classical
  obtain ⟨D, hD_ne, hDv₀⟩ := exists_int_smul_mem_of_isFullOELattice (F := F) hfull v₀
  let D₀ : 𝓞 F := (D : 𝓞 F)
  have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ hD_ne <| Int.cast_injective (α := F) <| by
    rw [Int.cast_zero, ← map_intCast (algebraMap (𝓞 F) F) D]
    exact congrArg _ h0
  let S_D : Finset (HeightOneSpectrum (𝓞 F)) := tPrimesFinset F hD₀_ne ∪ badModulusFinset F E T
  have hex_g : ∀ 𝔭 : S_D, ∃ g : localAdicUnitary H 𝔭.1,
      (1 : 𝔭.1.adicCompletion F) ⊗ₜ[F] v₀ ∈
        (adicBaseLattice F 𝔭.1 L).map
          (g.1.toLinearMap.restrictScalars (𝔭.1.adicCompletionIntegers F)) := fun ⟨𝔭, _⟩ ↦ by
    by_cases hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E
    · exact exists_nonsplit_localAdicUnitary_vec hσ hndyad H hn2 hn hT hfull hqsd ht_ne ht_mod
        hv₀_quad (Or.inl hram)
    · rcases unramified_prime_inert_or_split F E 𝔭 hram with hinert | hsplit
      · exact exists_nonsplit_localAdicUnitary_vec hσ hndyad H hn2 hn hT hfull hqsd ht_ne ht_mod
          hv₀_quad (Or.inr hinert)
      · have hnotT : 𝔭 ∉ T := fun hmT ↦ by
          have hc1 := ((isInertPrime_def F E 𝔭).mp
            (((isOddInert_def F E T).mp hT 𝔭 hmT).2)).2
          have hc2 := ((isSplitPrime_def F E 𝔭).mp hsplit).2
          omega
        exact exists_split_localAdicUnitary_vec hσ H (by omega) hn hfull
          (((isQuasiUnimodular_def H T L).mp hqsd).2.1 𝔭 hnotT) ht_ne hv₀_quad hsplit
  choose g_fn hg_fn using hex_g
  let g_all : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V) :=
    fun 𝔭 ↦ if h : 𝔭 ∈ S_D then (g_fn ⟨𝔭, h⟩).1 else LinearEquiv.refl _ _
  obtain ⟨L₀, ⟨hL₀_full, hL₀_gen, hS_eq, hnotS_eq⟩, _⟩ :=
    exists_inSameCMHermitianGenus_with_local_isometries H L hfull S_D g_all
      (fun 𝔭 h𝔭 ↦ by
        dsimp only [g_all]
        rw [dite_eq_left_of_eq_true (eq_true h𝔭)]
        exact (mem_localAdicUnitary_iff.mp (g_fn ⟨𝔭, h𝔭⟩).2).1)
      (fun 𝔭 h𝔭 ↦ by
        dsimp only [g_all]
        rw [dite_eq_left_of_eq_true (eq_true h𝔭)]
        exact (mem_localAdicUnitary_iff.mp (g_fn ⟨𝔭, h𝔭⟩).2).2)
  refine ⟨L₀, hL₀_full, hL₀_gen,
    (mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E) L₀ v₀).mpr fun 𝔭 ↦ ?_⟩
  by_cases h𝔭 : 𝔭 ∈ S_D
  · rw [hS_eq 𝔭 h𝔭]
    dsimp only [g_all]
    rw [dite_eq_left_of_eq_true (eq_true h𝔭)]
    exact hg_fn ⟨𝔭, h𝔭⟩
  · rw [hnotS_eq 𝔭 h𝔭]
    have hD_not : D₀ ∉ 𝔭.asIdeal :=
      fun hm ↦ h𝔭 (Finset.mem_union_left _ (mem_tPrimesFinset.mpr hm))
    obtain ⟨uD, huD⟩ := (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) D₀).mpr hD_not
    have hmem_D : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((D : F) • v₀) ∈ adicBaseLattice F 𝔭 L :=
      Submodule.subset_span ⟨(D : F) • v₀, hDv₀, rfl⟩
    have hsc : (↑uD⁻¹ : 𝔭.adicCompletionIntegers F) •
        ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((D : F) • v₀)) = (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ := by
      have huD_K : ((uD : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) =
          algebraMap F (𝔭.adicCompletion F) (D : F) := by
        rw [huD, ← map_intCast (algebraMap (𝓞 F) F) D]
        exact (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
          (R := 𝓞 F) (K := F) (v := 𝔭) D₀).symm
      change ((↑uD⁻¹ : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) •
        ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((D : F) • v₀)) = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← huD_K,
        TensorProduct.smul_tmul', smul_eq_mul,
        show ((↑uD⁻¹ : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) *
          ((uD : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) = 1 from
          congrArg Subtype.val uD.inv_mul]
    rw [← hsc]
    exact (adicBaseLattice F 𝔭 L).smul_mem _ hmem_D

end GlobalNormGenusRealization

/-! ### 2. Dedekind Divisor-Sum Factorization and Local Polynomial Identities -/

section DivisorSumFactorization

/-- Euler-product factorization of the finite Dedekind divisor sum over `t ∈ I` (`t ≠ 0`) across
`tPrimesFinset F ht_ne`. -/
theorem divisor_finsum_eq_prod_tPrimesFinset {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {t : 𝓞 F} (ht_ne : t ≠ 0) (d : ℕ) :
    (Ideal.absNorm (Ideal.span {t}) : ℂ) ^ d *
        (∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ I.1},
          (cmIdealChar F E I.1 : ℂ) ^ (d + 1) *
            ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ d)⁻¹) =
      ∏ 𝔭 ∈ tPrimesFinset F ht_ne,
        ∑ j ∈ Finset.range (tPrimeExp F t 𝔭 + 1),
          (cmPrimeChar F E 𝔭 : ℂ) ^ ((d + 1) * j) *
            (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (d * (tPrimeExp F t 𝔭 - j)) := by
  classical
  let S := tPrimesFinset F ht_ne
  let Idx := ∀ 𝔭 : S, Fin (tPrimeExp F t 𝔭.1 + 1)
  let mkIdeal : Idx → Ideal (𝓞 F) := fun e ↦ ∏ 𝔭 : S, 𝔭.1.asIdeal ^ (e 𝔭 : ℕ)
  have hmk_ne : ∀ e : Idx, mkIdeal e ≠ ⊥ := fun e ↦
    Finset.prod_ne_zero_iff.mpr fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.ne_bot
  have hmk_mem : ∀ e : Idx, t ∈ mkIdeal e := fun e ↦ by
    have hspan_eq : Ideal.span {t} = ∏ 𝔭 : S, 𝔭.1.asIdeal ^ tPrimeExp F t 𝔭.1 := by
      rw [span_singleton_eq_prod_tPrimesFinset ht_ne, ← Finset.prod_coe_sort S]
    have hdvd : mkIdeal e ∣ Ideal.span {t} := hspan_eq ▸ Finset.prod_dvd_prod_of_dvd _ _
      fun 𝔭 _ ↦ pow_dvd_pow _ (Nat.lt_succ_iff.mp (e 𝔭).2)
    exact (Ideal.span_singleton_le_iff_mem (mkIdeal e)).mp (Ideal.dvd_iff_le.mp hdvd)
  have hmk_count : ∀ (e : Idx) (𝔭 : S),
      (Associates.mk 𝔭.1.asIdeal).count (Associates.mk (mkIdeal e)).factors = (e 𝔭 : ℕ) := by
    intro e 𝔭
    let extE : HeightOneSpectrum (𝓞 F) → ℕ := fun w ↦ if hw : w ∈ S then (e ⟨w, hw⟩ : ℕ) else 0
    have hsub_supp : Function.mulSupport (fun w : HeightOneSpectrum (𝓞 F) ↦ w.asIdeal ^ extE w) ⊆
        (S : Set (HeightOneSpectrum (𝓞 F))) := fun w hw ↦ by
      by_contra hnot
      have hnot' : w ∉ S := hnot
      rw [Function.mem_mulSupport,
        show extE w = 0 from dite_eq_right_of_eq_false (eq_false hnot'), pow_zero] at hw
      exact hw rfl
    have hsupp : Function.HasFiniteMulSupport
        (fun w : HeightOneSpectrum (𝓞 F) ↦ w.asIdeal ^ extE w) :=
      S.finite_toSet.subset hsub_supp
    have hprod_eq : (∏ᶠ w : HeightOneSpectrum (𝓞 F), w.asIdeal ^ extE w) = mkIdeal e := by
      rw [finprod_eq_prod_of_mulSupport_subset _ hsub_supp, ← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun q _ ↦ by simp [extE, q.2]
    rw [← hprod_eq, Ideal.count_finprod_asIdeal_pow hsupp 𝔭.1]
    simp [extE, 𝔭.2]
  let toDiv : Idx → {I : (Ideal (𝓞 F))⁰ // t ∈ I.1} := fun e ↦
    ⟨⟨mkIdeal e, mem_nonZeroDivisors_of_ne_zero (hmk_ne e)⟩, hmk_mem e⟩
  have htoDiv_bij : Function.Bijective toDiv := ⟨fun e₁ e₂ h ↦ funext fun 𝔭 ↦ Fin.ext <| by
      have hm : mkIdeal e₁ = mkIdeal e₂ := congrArg (fun x ↦ x.1.1) h
      rw [← hmk_count e₁ 𝔭, ← hmk_count e₂ 𝔭, hm], fun ⟨I, htI⟩ ↦ by
      have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
      let c : HeightOneSpectrum (𝓞 F) → ℕ :=
        fun w ↦ (Associates.mk w.asIdeal).count (Associates.mk I.1).factors
      have hc_le : ∀ w : HeightOneSpectrum (𝓞 F), c w ≤ tPrimeExp F t w := fun w ↦ by
        rw [tPrimeExp_def, HeightOneSpectrum.le_count_associates_iff_le_pow w
          (Ideal.span_singleton_eq_bot.not.mpr ht_ne)]
        exact (Ideal.span_singleton_le_iff_mem I.1 |>.mpr htI).trans
          ((HeightOneSpectrum.le_count_associates_iff_le_pow w hI_ne (c w)).mp le_rfl)
      refine ⟨fun 𝔭 ↦ ⟨c 𝔭.1, Nat.lt_succ_of_le (hc_le 𝔭.1)⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hfin_I : (∏ᶠ w : HeightOneSpectrum (𝓞 F), w.asIdeal ^ c w) = I.1 :=
        Ideal.finprod_heightOneSpectrum_factorization hI_ne
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)] at hfin_I
      · rw [← hfin_I, ← Finset.prod_coe_sort S]
      · intro w hw
        by_contra hnot
        have hc0 : c w = 0 := Nat.eq_zero_of_le_zero
          ((hc_le w).trans (tPrimeExp_eq_zero_of_notMem ht_ne hnot).le)
        rw [Function.mem_mulSupport, hc0, pow_zero] at hw
        exact hw rfl⟩
  let eqv : Idx ≃ {I : (Ideal (𝓞 F))⁰ // t ∈ I.1} := Equiv.ofBijective toDiv htoDiv_bij
  let : Fintype {I : (Ideal (𝓞 F))⁰ // t ∈ I.1} := Fintype.ofEquiv Idx eqv
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp eqv]
  have hnorm_t : (Ideal.absNorm (Ideal.span {t}) : ℂ) ^ d =
      ∏ 𝔭 : S, (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * tPrimeExp F t 𝔭.1) := by
    rw [span_singleton_eq_prod_tPrimesFinset ht_ne, map_prod, Nat.cast_prod, ← Finset.prod_pow,
      ← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [map_pow, Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hnorm_t, Finset.mul_sum]
  have hterm : ∀ e : Idx,
      (∏ 𝔭 : S, (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * tPrimeExp F t 𝔭.1)) *
          ((cmIdealChar F E (eqv e).1.1 : ℂ) ^ (d + 1) *
            ((Ideal.absNorm ((eqv e).1 : Ideal (𝓞 F)) : ℂ) ^ d)⁻¹) =
        ∏ 𝔭 : S, (cmPrimeChar F E 𝔭.1 : ℂ) ^ ((d + 1) * (e 𝔭 : ℕ)) *
          (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * (tPrimeExp F t 𝔭.1 - (e 𝔭 : ℕ))) := fun e ↦ by
    change (∏ 𝔭 : S, _) * ((cmIdealChar F E (mkIdeal e) : ℂ) ^ (d + 1) *
      ((Ideal.absNorm (mkIdeal e) : ℂ) ^ d)⁻¹) = _
    rw [show mkIdeal e = ∏ 𝔭 : S, 𝔭.1.asIdeal ^ (e 𝔭 : ℕ) from rfl,
      map_prod (cmIdealChar F E), Int.cast_prod, ← Finset.prod_pow,
      map_prod Ideal.absNorm, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
    have hq_ne : (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭.1).pos.ne'
    have hj_le : (e 𝔭 : ℕ) ≤ tPrimeExp F t 𝔭.1 := Nat.lt_succ_iff.mp (e 𝔭).2
    rw [map_pow, cmIdealChar_asIdeal, Int.cast_pow, ← pow_mul, mul_comm (e 𝔭 : ℕ) (d + 1),
      map_pow, Nat.cast_pow, ← pow_mul, mul_comm (e 𝔭 : ℕ) d,
      show (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * tPrimeExp F t 𝔭.1) =
        (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * (tPrimeExp F t 𝔭.1 - (e 𝔭 : ℕ))) *
          (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * (e 𝔭 : ℕ)) by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel hj_le]]
    field_simp [pow_ne_zero (d * (e 𝔭 : ℕ)) hq_ne]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (𝔭 : S) (j : Fin (tPrimeExp F t 𝔭.1 + 1)) ↦
    (cmPrimeChar F E 𝔭.1 : ℂ) ^ ((d + 1) * (j : ℕ)) *
      (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * (tPrimeExp F t 𝔭.1 - (j : ℕ)))).symm]
  exact (Finset.prod_congr rfl fun (𝔭 : S) _ ↦ Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (cmPrimeChar F E 𝔭.1 : ℂ) ^ ((d + 1) * j) *
      (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (d * (tPrimeExp F t 𝔭.1 - j)))
    (tPrimeExp F t 𝔭.1 + 1)).trans (Finset.prod_coe_sort S fun 𝔭 ↦
      ∑ j ∈ Finset.range (tPrimeExp F t 𝔭 + 1),
        (cmPrimeChar F E 𝔭 : ℂ) ^ ((d + 1) * j) *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (d * (tPrimeExp F t 𝔭 - j)))

/-- Split-prime local divisor polynomial identity (`χ(𝔭) = 1`). -/
theorem localDivisorPoly_split (q d k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (1 : ℂ) ^ ((d + 1) * j) * (q : ℂ) ^ (d * (k - j))) =
      (((∑ r ∈ Finset.range (k + 1), q ^ (r * d) : ℕ) : ℚ) : ℂ) := by
  have h1 : (∑ j ∈ Finset.range (k + 1), (1 : ℂ) ^ ((d + 1) * j) * (q : ℂ) ^ (d * (k - j))) =
      ∑ r ∈ Finset.range (k + 1), (q : ℂ) ^ (d * r) :=
    (Finset.sum_congr rfl fun j hj ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul, show k + 1 - 1 - j = k - j by omega]).trans
      (Finset.sum_range_reflect (fun r ↦ (q : ℂ) ^ (d * r)) (k + 1))
  rw [h1, Rat.cast_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_pow, mul_comm]

/-- Inert-prime local divisor polynomial identity at even valuation `2m` (`χ(𝔭) = -1`). -/
theorem localDivisorPoly_inert_even (q d m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ ((d + 1) * j) * (q : ℂ) ^ (d * (2 * m - j))) =
      1 + ∑ s ∈ Finset.range m, (q : ℂ) ^ ((2 * s + 1) * d) * ((q : ℂ) ^ d - (-1 : ℂ) ^ d) := by
  have hrefl : (∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℂ) ^ ((d + 1) * j) * (q : ℂ) ^ (d * (2 * m - j))) =
      ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ ((d + 1) * r) * (q : ℂ) ^ (d * r) := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_range_reflect
        (fun r ↦ (-1 : ℂ) ^ ((d + 1) * r) * (q : ℂ) ^ (d * r)) (2 * m + 1))
    have hjm : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show 2 * m + 1 - 1 - j = 2 * m - j by omega]
    congr 1
    obtain ⟨k₀, hk₀⟩ : Even ((d + 1) * (2 * m - j) + (d + 1) * j) := by
      rw [← mul_add, Nat.sub_add_cancel hjm]
      exact (even_two_mul m).mul_left (d + 1)
    have hprod : (-1 : ℂ) ^ ((d + 1) * (2 * m - j)) * (-1 : ℂ) ^ ((d + 1) * j) = 1 := by
      rw [← pow_add, hk₀, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsq : (-1 : ℂ) ^ ((d + 1) * (2 * m - j)) * (-1 : ℂ) ^ ((d + 1) * (2 * m - j)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (hprod.trans hsq.symm)
  rw [hrefl]
  clear hrefl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show (-1 : ℂ) ^ ((d + 1) * (2 * m + 1)) = -((-1 : ℂ) ^ d) by
        rw [show (d + 1) * (2 * m + 1) = 2 * ((d + 1) * m) + d + 1 by ring,
          pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg, mul_one],
      show (-1 : ℂ) ^ ((d + 1) * (2 * m + 1 + 1)) = 1 by
        rw [show (d + 1) * (2 * m + 1 + 1) = 2 * ((d + 1) * (m + 1)) by ring,
          pow_mul, neg_one_sq, one_pow],
      show (q : ℂ) ^ (d * (2 * m + 1 + 1)) = (q : ℂ) ^ ((2 * m + 1) * d) * (q : ℂ) ^ d by
        rw [← pow_add]
        congr 1
        ring,
      show d * (2 * m + 1) = (2 * m + 1) * d by ring]
    ring

/-- Inert-prime local divisor polynomial identity at odd valuation `2m + 1` (`χ(𝔭) = -1`), factoring
out the rank-`d` quasi-self-dual modification factor. -/
theorem localDivisorPoly_inert_odd {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 2), (-1 : ℂ) ^ ((d + 1) * j) * (q : ℂ) ^ (d * (2 * m + 1 - j))) =
      (((q : ℂ) ^ (d - 1) * (1 - (-1 : ℂ) ^ d * ((q : ℂ) ^ d)⁻¹) / (1 + (q : ℂ)⁻¹)) *
        ∑ s ∈ Finset.range (m + 1), ((q : ℂ) + 1) * (q : ℂ) ^ (2 * s * d)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1_ne : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  have hfac : ((q : ℂ) ^ (d - 1) * (1 - (-1 : ℂ) ^ d * ((q : ℂ) ^ d)⁻¹) / (1 + (q : ℂ)⁻¹)) *
      ((q : ℂ) + 1) = (q : ℂ) ^ d - (-1 : ℂ) ^ d := by
    have hd_pow : (q : ℂ) ^ d = (q : ℂ) ^ (d - 1) * (q : ℂ) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_add, pow_one]
    have hden_ne : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := fun h0 ↦ hq1_ne <| by
      have hmul := congrArg (· * (q : ℂ)) h0
      simp only [add_mul, one_mul, inv_mul_cancel₀ hq_ne, zero_mul] at hmul
      linear_combination hmul
    rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
    calc (q : ℂ) ^ (d - 1) * (1 - (-1 : ℂ) ^ d * ((q : ℂ) ^ d)⁻¹) * ((q : ℂ) + 1)
        = ((q : ℂ) ^ (d - 1) * (q : ℂ) * (1 - (-1 : ℂ) ^ d * ((q : ℂ) ^ d)⁻¹)) *
            (1 + (q : ℂ)⁻¹) := by field_simp [hq_ne, pow_ne_zero d hq_ne]
      _ = ((q : ℂ) ^ d - (-1 : ℂ) ^ d) * (1 + (q : ℂ)⁻¹) := by
            rw [← hd_pow, mul_sub, mul_one, mul_comm ((-1 : ℂ) ^ d), ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero d hq_ne), one_mul]
  rw [show (((q : ℂ) ^ (d - 1) * (1 - (-1 : ℂ) ^ d * ((q : ℂ) ^ d)⁻¹) / (1 + (q : ℂ)⁻¹)) *
        ∑ s ∈ Finset.range (m + 1), ((q : ℂ) + 1) * (q : ℂ) ^ (2 * s * d)) =
      ∑ s ∈ Finset.range (m + 1), ((q : ℂ) ^ d - (-1 : ℂ) ^ d) * (q : ℂ) ^ (2 * s * d) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← mul_assoc, hfac]]
  have hrefl : (∑ j ∈ Finset.range (2 * m + 2),
        (-1 : ℂ) ^ ((d + 1) * j) * (q : ℂ) ^ (d * (2 * m + 1 - j))) =
      ∑ r ∈ Finset.range (2 * m + 2),
        (-((-1 : ℂ) ^ d)) * (-1 : ℂ) ^ ((d + 1) * r) * (q : ℂ) ^ (d * r) := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_range_reflect
        (fun r ↦ (-((-1 : ℂ) ^ d)) * (-1 : ℂ) ^ ((d + 1) * r) * (q : ℂ) ^ (d * r)) (2 * m + 2))
    have hjm : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show 2 * m + 2 - 1 - j = 2 * m + 1 - j by omega]
    congr 1
    have hsum_exp : (d + 1) * j + (d + 1) * (2 * m + 1 - j) = 2 * ((d + 1) * m) + d + 1 := by
      rw [← mul_add, add_comm j, Nat.sub_add_cancel hjm]
      ring
    have hprod : (-1 : ℂ) ^ ((d + 1) * j) * (-1 : ℂ) ^ ((d + 1) * (2 * m + 1 - j)) =
        -((-1 : ℂ) ^ d) := by
      rw [← pow_add, hsum_exp, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
        mul_neg, mul_one]
    have hsq : (-((-1 : ℂ) ^ d) * (-1 : ℂ) ^ ((d + 1) * (2 * m + 1 - j))) *
        (-1 : ℂ) ^ ((d + 1) * (2 * m + 1 - j)) = -((-1 : ℂ) ^ d) := by
      rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (hprod.trans hsq.symm)
  rw [hrefl]
  clear hrefl
  have hd2 : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  induction m with
  | zero =>
    rw [Nat.mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.sum_range_one]
    simp only [zero_add, mul_zero, pow_zero, mul_one]
    rw [show (-1 : ℂ) ^ (d + 1) = -((-1 : ℂ) ^ d) by rw [pow_succ, mul_neg, mul_one]]
    linear_combination hd2 * (q : ℂ) ^ d
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1),
      show (-1 : ℂ) ^ ((d + 1) * (2 * m + 2)) = 1 by
        rw [show (d + 1) * (2 * m + 2) = 2 * ((d + 1) * (m + 1)) by ring,
          pow_mul, neg_one_sq, one_pow],
      show (-1 : ℂ) ^ ((d + 1) * (2 * m + 2 + 1)) = -((-1 : ℂ) ^ d) by
        rw [show (d + 1) * (2 * m + 2 + 1) = 2 * ((d + 1) * (m + 1)) + d + 1 by ring,
          pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg, mul_one],
      show (q : ℂ) ^ (d * (2 * m + 2 + 1)) = (q : ℂ) ^ (2 * (m + 1) * d) * (q : ℂ) ^ d by
        rw [← pow_add]
        congr 1
        ring,
      show (q : ℂ) ^ (d * (2 * m + 2)) = (q : ℂ) ^ (2 * (m + 1) * d) by congr 1
                                                                        ring]
    linear_combination hd2 * ((q : ℂ) ^ (2 * (m + 1) * d) * (q : ℂ) ^ d)

end DivisorSumFactorization


/-! ### 1. Finite Orbit-Stabilizer Double Counting -/

section GenusFiberFormula

private theorem card_div_group_eq_sum_inv_stabilizer
    {G X Q : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [Fintype Q]
    (π : X → Q) (horb : ∀ x y : X, π x = π y ↔ ∃ g : G, g • x = y)
    (rep : Q → X) (hrep : ∀ q : Q, π (rep q) = q) :
    (Fintype.card X : ℚ) / (Fintype.card G : ℚ) =
      ∑ q : Q, ((Nat.card {g : G // g • rep q = rep q} : ℕ) : ℚ)⁻¹ := by
  classical
  have hX_sum : Fintype.card X = ∑ q : Q, Fintype.card {x : X // π x = q} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm
  rw [hX_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.card_eq_fintype_card]
  let x₀ := rep q
  have hy_orb : ∀ y : {x : X // π x = q}, ∃ g : G, g • x₀ = y.1 := fun y ↦
    (horb x₀ y.1).mp ((hrep q).trans y.2.symm)
  choose g_fn hg_fn using hy_orb
  let orb : G → {x : X // π x = q} := fun g ↦
    ⟨g • x₀, ((horb x₀ (g • x₀)).mpr ⟨g, rfl⟩).symm.trans (hrep q)⟩
  have hfib_eqv : ∀ y : {x : X // π x = q},
      Fintype.card {g : G // orb g = y} = Fintype.card {h : G // h • x₀ = x₀} := fun y ↦
    Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨(g_fn y)⁻¹ * g, by
          have h1 : g • x₀ = y.1 := congrArg Subtype.val hg
          rw [mul_smul, h1, ← hg_fn y, inv_smul_smul]⟩
        invFun := fun ⟨h, hh⟩ ↦ ⟨g_fn y * h, Subtype.ext <| by
          change (g_fn y * h) • x₀ = y.1
          rw [mul_smul, hh, hg_fn y]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_left (g_fn y) g)
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (inv_mul_cancel_left (g_fn y) h) }
  have hG_prod : Fintype.card G =
      Fintype.card {x : X // π x = q} * Fintype.card {h : G // h • x₀ = x₀} := by
    calc Fintype.card G
        = ∑ y : {x : X // π x = q}, Fintype.card {g : G // orb g = y} := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr (Equiv.sigmaFiberEquiv orb).symm
      _ = ∑ _y : {x : X // π x = q}, Fintype.card {h : G // h • x₀ = x₀} :=
            Finset.sum_congr rfl fun y _ ↦ hfib_eqv y
      _ = Fintype.card {x : X // π x = q} * Fintype.card {h : G // h • x₀ = x₀} := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hAq_pos : 0 < Fintype.card {x : X // π x = q} :=
    @Fintype.card_pos _ _ ⟨⟨x₀, hrep q⟩⟩
  have hAq_ne : (Fintype.card {x : X // π x = q} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hAq_pos.ne'
  have hG_Q : (Fintype.card G : ℚ) =
      (Fintype.card {x : X // π x = q} : ℚ) *
        (Fintype.card {h : G // h • x₀ = x₀} : ℚ) := by exact_mod_cast hG_prod
  rw [hG_Q, ← one_div, div_mul_eq_div_div, div_self hAq_ne]

/-! ### 2. Genus Double Counting on `GenQuot` and Orthogonal Complement Mass -/

/-- Subtype of lattices in the Hermitian genus of `L` containing the vector `v₀`. -/
@[expose]
def GenSub {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V) : Type _ :=
  {M : Submodule (𝓞 E) V // InSameCMHermitianGenus H L M ∧ v₀ ∈ M}

/-- Coercion from `GenSub H L v₀` to `Submodule (𝓞 E) V`. -/
scoped instance instCoeOutGenSub {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V) :
    CoeOut (GenSub H L v₀) (Submodule (𝓞 E) V) :=
  ⟨Subtype.val⟩

/-- Pointed-isometry equivalence relation on `GenSub H L v₀` fixing `v₀`. -/
@[expose]
def genSubSetoid {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V) :
    Setoid (GenSub H L v₀) where
  r M₁ M₂ := ∃ Φ : V ≃ₗ[E] V,
    (∀ x y : V, H.form (Φ x) (Φ y) = H.form x y) ∧ Φ v₀ = v₀ ∧ ∀ x : V, Φ x ∈ M₂.1 ↔ x ∈ M₁.1
  iseqv :=
    ⟨fun _ ↦ ⟨LinearEquiv.refl E V, fun _ _ ↦ rfl, rfl, fun _ ↦ Iff.rfl⟩,
     fun ⟨Φ, hf, hv, hl⟩ ↦
       ⟨Φ.symm,
        fun x y ↦ by rw [← hf (Φ.symm x) (Φ.symm y), Φ.apply_symm_apply, Φ.apply_symm_apply],
        Φ.symm_apply_eq.mpr hv.symm,
        fun x ↦ by
          have h := hl (Φ.symm x)
          rw [Φ.apply_symm_apply] at h
          exact h.symm⟩,
     fun ⟨Φ₁, hf₁, hv₁, hl₁⟩ ⟨Φ₂, hf₂, hv₂, hl₂⟩ ↦
       ⟨Φ₁.trans Φ₂, fun x y ↦ (hf₂ (Φ₁ x) (Φ₁ y)).trans (hf₁ x y),
        (congrArg Φ₂ hv₁).trans hv₂, fun x ↦ (hl₂ (Φ₁ x)).trans (hl₁ x)⟩⟩

/-- Pointed-isometry relation `(genSubSetoid H L v₀).r M₁ M₂` unfolded. -/
@[scoped simp]
theorem genSubSetoid_rel {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V)
    (M₁ M₂ : GenSub H L v₀) :
    (genSubSetoid H L v₀).r M₁ M₂ ↔ ∃ Φ : V ≃ₗ[E] V,
      (∀ x y : V, H.form (Φ x) (Φ y) = H.form x y) ∧
        Φ v₀ = v₀ ∧ ∀ x : V, Φ x ∈ M₂.1 ↔ x ∈ M₁.1 :=
  Iff.rfl

/-- Quotient of `GenSub H L v₀` by `v₀`-fixing global Hermitian isometries. -/
@[expose]
def GenQuot {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V) : Type _ :=
  Quotient (genSubSetoid H L v₀)

/-- `Finite` instance on `GenQuot H L v₀` when `GenSub H L v₀` is finite. -/
scoped instance instFiniteGenQuot {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V)
    [Finite (GenSub H L v₀)] :
    Finite (GenQuot H L v₀) :=
  Quotient.finite _

private def stabCard {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (v₀ : V)
    (q : GenQuot H L v₀) : ℕ :=
  Nat.card {g : CMLatticeAut H (Quotient.out q).1 // g.1 v₀ = v₀}

private theorem finite_genQuot_and_sideA {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F}
    (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t) :
    Finite (GenQuot H L v₀) ∧
      (∑ᶠ c : CMHermitianGenusClass H L,
        (Nat.card {x : c.out.1 // H.quadFForm x.1 = algebraMap (𝓞 F) F t} : ℚ) /
          (cmGenusClassAutCard H L c : ℚ)) =
        ∑ᶠ q : GenQuot H L v₀, (stabCard H L v₀ q : ℚ)⁻¹ := by
  classical
  let tF : F := algebraMap (𝓞 F) F t
  let classV : GenQuot H L v₀ → CMHermitianGenusClass H L :=
    Quotient.lift (fun M : GenSub H L v₀ ↦ Quotient.mk (cmHermitianGenusSetoid H L) ⟨M.1, M.2.1⟩)
      (fun _ _ ⟨Φ, hf, _, hl⟩ ↦ Quotient.sound ⟨Φ, hf, hl⟩)
  have hX_fin : ∀ c : CMHermitianGenusClass H L,
      Finite {x : c.out.1 // H.quadFForm x.1 = tF} := fun c ↦ by
    have hc_full := isFullOELattice_of_inSameCMHermitianGenus hσ H hfull c.out.2
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun φ : E →+* ℂ ↦ (φ (algebraMap F E tF)).re
    let S_B : Set V := {v : V | v ∈ c.out.1 ∧ ∀ φ : E →+* ℂ, (φ (H.form v v)).re ≤ B}
    have : Finite S_B := (finite_bounded_cmLattice_vectors hσ H hpos c.out.1 hc_full B).to_subtype
    refine Finite.of_injective (fun x : {x : c.out.1 // H.quadFForm x.1 = tF} ↦
      (⟨x.1.1, x.1.2, fun φ ↦ by
        rw [← H.algebraMap_quadFForm hσ x.1.1, x.2]
        exact Finset.le_sup' (fun ψ : E →+* ℂ ↦ (ψ (algebraMap F E tF)).re)
          (Finset.mem_univ φ)⟩ : S_B)) fun a b h ↦ by
      have hv : a.1.1 = b.1.1 := congrArg (fun z : S_B ↦ z.1) h
      exact Subtype.ext (Subtype.ext hv)
  have hterm_c : ∀ c : CMHermitianGenusClass H L,
      Finite {q : GenQuot H L v₀ // classV q = c} ∧
        ∀ [Fintype {q : GenQuot H L v₀ // classV q = c}],
          (Nat.card {x : c.out.1 // H.quadFForm x.1 = tF} : ℚ) /
              (cmGenusClassAutCard H L c : ℚ) =
            ∑ q : {q : GenQuot H L v₀ // classV q = c}, (stabCard H L v₀ q.1 : ℚ)⁻¹ := fun c ↦ by
    let Xc := {x : c.out.1 // H.quadFForm x.1 = tF}
    let Gc := CMLatticeAut H c.out.1
    have hc_full := isFullOELattice_of_inSameCMHermitianGenus hσ H hfull c.out.2
    have : Finite Xc := hX_fin c
    have : Finite Gc := finite_cmLatticeAut_of_isTotallyPosDef hσ H hpos c.out.1 hc_full
    let : Fintype Xc := Fintype.ofFinite Xc
    let : Fintype Gc := Fintype.ofFinite Gc
    let : MulAction Gc Xc :=
      { smul := fun g x ↦ ⟨⟨g.1 x.1.1, (g.2.2 x.1.1).mpr x.1.2⟩, by
          apply (algebraMap F E).injective
          rw [H.algebraMap_quadFForm hσ, g.2.1, ← H.algebraMap_quadFForm hσ, x.2]⟩
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    have hex_Φ : ∀ x : Xc, ∃ Φ : V ≃ₗ[E] V,
        (∀ u w : V, H.form (Φ u) (Φ w) = H.form u w) ∧ Φ x.1.1 = v₀ := fun x ↦ by
      have hxx : H.form x.1.1 x.1.1 = H.form v₀ v₀ := by
        rw [← H.algebraMap_quadFForm hσ x.1.1, ← H.algebraMap_quadFForm hσ v₀, x.2, hv₀_quad]
      exact exists_unitary_apply_eq_of_form_self_eq hσ H hxx (hxx.symm ▸ hv₀)
    choose Φ_fn hΦ_form hΦ_x using hex_Φ
    let mkGen : Xc → GenSub H L v₀ := fun x ↦
      ⟨c.out.1.map ((Φ_fn x).toLinearMap.restrictScalars (𝓞 E)),
       c.out.2.trans (IsCMLatticeIsometric.inSameCMHermitianGenus
         ⟨Φ_fn x, hΦ_form x, fun u ↦ by
           rw [Submodule.mem_map]
           exact ⟨fun ⟨w, hw, heq⟩ ↦ (Φ_fn x).injective heq ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩⟩),
       ⟨x.1.1, x.1.2, hΦ_x x⟩⟩
    let πc : Xc → {q : GenQuot H L v₀ // classV q = c} := fun x ↦
      ⟨Quotient.mk (genSubSetoid H L v₀) (mkGen x), by
        change Quotient.mk (cmHermitianGenusSetoid H L) ⟨(mkGen x).1, _⟩ = c
        conv_rhs => rw [← Quotient.out_eq c]
        exact Quotient.sound ⟨(Φ_fn x).symm,
          fun u w ↦ by
            rw [← hΦ_form x ((Φ_fn x).symm u) ((Φ_fn x).symm w),
              (Φ_fn x).apply_symm_apply, (Φ_fn x).apply_symm_apply],
          fun u ↦ by
            rw [Submodule.mem_map]
            exact ⟨fun hu ↦ ⟨(Φ_fn x).symm u, hu, (Φ_fn x).apply_symm_apply u⟩,
              fun ⟨w, hw, heq⟩ ↦ by
                dsimp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe] at heq
                rwa [← heq, (Φ_fn x).symm_apply_apply]⟩⟩⟩
    have horb : ∀ x y : Xc, πc x = πc y ↔ ∃ g : Gc, g • x = y := fun x y ↦ by
      constructor
      · intro hπ
        obtain ⟨Ψ, hΨ_f, hΨ_v₀, hΨ_l⟩ := Quotient.exact (congrArg Subtype.val hπ)
        let g₀ : V ≃ₗ[E] V := (Φ_fn x).trans (Ψ.trans (Φ_fn y).symm)
        have hg₀_mem : g₀ ∈ Gc := ⟨fun u w ↦ by
            change H.form ((Φ_fn y).symm (Ψ (Φ_fn x u))) ((Φ_fn y).symm (Ψ (Φ_fn x w))) = _
            rw [← hΦ_form y ((Φ_fn y).symm _) ((Φ_fn y).symm _),
              (Φ_fn y).apply_symm_apply, (Φ_fn y).apply_symm_apply, hΨ_f, hΦ_form x],
          fun u ↦ by
            change (Φ_fn y).symm (Ψ (Φ_fn x u)) ∈ c.out.1 ↔ u ∈ c.out.1
            have h1 := hΨ_l (Φ_fn x u)
            simp only [mkGen, Submodule.mem_map, LinearMap.coe_restrictScalars,
              LinearEquiv.coe_coe] at h1
            exact ⟨fun hu ↦ by
                obtain ⟨w, hw, heq⟩ := h1.mp ⟨_, hu, (Φ_fn y).apply_symm_apply _⟩
                exact (Φ_fn x).injective heq ▸ hw,
              fun hu ↦ by
                obtain ⟨w, hw, heq⟩ := h1.mpr ⟨u, hu, rfl⟩
                have hw_eq : (Φ_fn y).symm (Ψ (Φ_fn x u)) = w :=
                  (Φ_fn y).injective (by rw [(Φ_fn y).apply_symm_apply]
                                         exact heq.symm)
                rwa [hw_eq]⟩⟩
        refine ⟨⟨g₀, hg₀_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
        change (Φ_fn y).symm (Ψ (Φ_fn x x.1.1)) = y.1.1
        rw [hΦ_x x, hΨ_v₀, (Φ_fn y).symm_apply_eq]
        exact (hΦ_x y).symm
      · rintro ⟨g, rfl⟩
        apply Subtype.ext
        apply Quotient.sound
        let Ψ : V ≃ₗ[E] V := (Φ_fn x).symm.trans (g.1.trans (Φ_fn (g • x)))
        refine ⟨Ψ, fun u w ↦ ?_, ?_, fun u ↦ ?_⟩
        · change H.form (Φ_fn (g • x) (g.1 ((Φ_fn x).symm u)))
            (Φ_fn (g • x) (g.1 ((Φ_fn x).symm w))) = H.form u w
          rw [hΦ_form (g • x), g.2.1, ← hΦ_form x ((Φ_fn x).symm u) ((Φ_fn x).symm w),
            (Φ_fn x).apply_symm_apply, (Φ_fn x).apply_symm_apply]
        · change Φ_fn (g • x) (g.1 ((Φ_fn x).symm v₀)) = v₀
          have hv : (Φ_fn x).symm v₀ = x.1.1 := (Φ_fn x).symm_apply_eq.mpr (hΦ_x x).symm
          rw [hv]
          exact hΦ_x (g • x)
        · simp only [Ψ, mkGen, LinearEquiv.trans_apply, Submodule.mem_map,
            LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
          exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨(Φ_fn x).symm u,
              (g.2.2 _).mp ((Φ_fn (g • x)).injective heq ▸ hw), (Φ_fn x).apply_symm_apply u⟩,
            fun ⟨w, hw, heq⟩ ↦ ⟨g.1 w, (g.2.2 w).mpr hw, by
              have hw_eq : (Φ_fn x).symm u = w :=
                (Φ_fn x).injective (by rw [(Φ_fn x).apply_symm_apply]
                                       exact heq.symm)
              rw [hw_eq]⟩⟩
    have hsurj : Function.Surjective πc := fun ⟨q, hq⟩ ↦ by
      have hqc : Quotient.mk (cmHermitianGenusSetoid H L) ⟨(Quotient.out q).1,
        (Quotient.out q).2.1⟩ =
          Quotient.mk (cmHermitianGenusSetoid H L) c.out := by
        have h1 : classV (Quotient.mk _ (Quotient.out q)) = c :=
          (congrArg classV (Quotient.out_eq q)).trans hq
        exact h1.trans (Quotient.out_eq c).symm
      obtain ⟨Θ, hΘ_f, hΘ_l⟩ := Quotient.exact hqc
      let x₀ : Xc := ⟨⟨Θ v₀, (hΘ_l v₀).mpr (Quotient.out q).2.2⟩, by
        apply (algebraMap F E).injective
        rw [H.algebraMap_quadFForm hσ, hΘ_f, ← H.algebraMap_quadFForm hσ, hv₀_quad]⟩
      refine ⟨x₀, Subtype.ext ?_⟩
      change Quotient.mk (genSubSetoid H L v₀) (mkGen x₀) = q
      rw [← Quotient.out_eq q]
      refine Quotient.sound ⟨(Φ_fn x₀).symm.trans Θ.symm, fun u w ↦ ?_, ?_, fun u ↦ ?_⟩
      · change H.form (Θ.symm ((Φ_fn x₀).symm u)) (Θ.symm ((Φ_fn x₀).symm w)) = H.form u w
        rw [← hΘ_f (Θ.symm _) (Θ.symm _), Θ.apply_symm_apply, Θ.apply_symm_apply,
          ← hΦ_form x₀ ((Φ_fn x₀).symm u) ((Φ_fn x₀).symm w),
          (Φ_fn x₀).apply_symm_apply, (Φ_fn x₀).apply_symm_apply]
      · change Θ.symm ((Φ_fn x₀).symm v₀) = v₀
        have hv : (Φ_fn x₀).symm v₀ = Θ v₀ := (Φ_fn x₀).symm_apply_eq.mpr (hΦ_x x₀).symm
        rw [hv, Θ.symm_apply_apply]
      · simp only [mkGen, LinearEquiv.trans_apply, Submodule.mem_map,
          LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
        exact ⟨fun hmem ↦ ⟨(Φ_fn x₀).symm u, by
            have h1 := (hΘ_l (Θ.symm ((Φ_fn x₀).symm u))).mpr hmem
            rwa [Θ.apply_symm_apply] at h1, (Φ_fn x₀).apply_symm_apply u⟩,
          fun ⟨w, hw, heq⟩ ↦ by
            have hw_eq : (Φ_fn x₀).symm u = w :=
              (Φ_fn x₀).injective (by rw [(Φ_fn x₀).apply_symm_apply]
                                      exact heq.symm)
            rw [hw_eq]
            have h := hΘ_l (Θ.symm w)
            rw [Θ.apply_symm_apply] at h
            exact h.mp hw⟩
    refine ⟨Finite.of_surjective πc hsurj, fun [Fintype {q : GenQuot H L v₀ // classV q = c}] ↦ ?_⟩
    choose rep hrep using hsurj
    have haut_c : cmGenusClassAutCard H L c = Fintype.card Gc := by
      conv_lhs => rw [← Quotient.out_eq c, cmGenusClassAutCard_mk]
      exact Nat.card_eq_fintype_card
    rw [Nat.card_eq_fintype_card, haut_c,
      card_div_group_eq_sum_inv_stabilizer πc horb rep hrep]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg Inv.inv (congrArg Nat.cast ?_)
    have hmk_eq : Quotient.mk (genSubSetoid H L v₀) (mkGen (rep q)) = q.1 :=
      congrArg Subtype.val (hrep q)
    obtain ⟨Ψ, hΨ_f, hΨ_v₀, hΨ_l⟩ :=
      Quotient.exact (hmk_eq.trans (Quotient.out_eq q.1).symm)
    let Ξ : V ≃ₗ[E] V := (Φ_fn (rep q)).trans Ψ
    have hΞ_f : ∀ u w : V, H.form (Ξ u) (Ξ w) = H.form u w := fun u w ↦
      (hΨ_f _ _).trans (hΦ_form (rep q) u w)
    have hΞ_x : Ξ (rep q).1.1 = v₀ := (congrArg Ψ (hΦ_x (rep q))).trans hΨ_v₀
    have hΞ_l : ∀ u : V, Ξ u ∈ (Quotient.out q.1).1 ↔ u ∈ c.out.1 := fun u ↦
      (hΨ_l (Φ_fn (rep q) u)).trans ⟨fun ⟨w, hw, heq⟩ ↦ (Φ_fn (rep q)).injective heq ▸ hw,
        fun hu ↦ ⟨u, hu, rfl⟩⟩
    let stabEqv : {g : Gc // g • rep q = rep q} ≃
        {g : CMLatticeAut H (Quotient.out q.1).1 // g.1 v₀ = v₀} :=
      { toFun := fun ⟨g, hg⟩ ↦
          ⟨⟨Ξ.symm.trans (g.1.trans Ξ),
            fun u w ↦ by
              change H.form (Ξ (g.1 (Ξ.symm u))) (Ξ (g.1 (Ξ.symm w))) = H.form u w
              rw [hΞ_f, g.2.1, ← hΞ_f (Ξ.symm u) (Ξ.symm w),
                Ξ.apply_symm_apply, Ξ.apply_symm_apply],
            fun u ↦ by
              change Ξ (g.1 (Ξ.symm u)) ∈ (Quotient.out q.1).1 ↔ u ∈ (Quotient.out q.1).1
              have h1 := hΞ_l (Ξ.symm u)
              rw [Ξ.apply_symm_apply] at h1
              exact (hΞ_l _).trans ((g.2.2 _).trans h1.symm)⟩, by
            change Ξ (g.1 (Ξ.symm v₀)) = v₀
            have hv : Ξ.symm v₀ = (rep q).1.1 := Ξ.symm_apply_eq.mpr hΞ_x.symm
            have hgx : g.1 (rep q).1.1 = (rep q).1.1 := congrArg (fun z : Xc ↦ z.1.1) hg
            rw [hv, hgx, hΞ_x]⟩
        invFun := fun ⟨h, hh⟩ ↦
          ⟨⟨Ξ.trans (h.1.trans Ξ.symm),
            fun u w ↦ by
              change H.form (Ξ.symm (h.1 (Ξ u))) (Ξ.symm (h.1 (Ξ w))) = H.form u w
              rw [← hΞ_f (Ξ.symm _) (Ξ.symm _), Ξ.apply_symm_apply, Ξ.apply_symm_apply,
                h.2.1, hΞ_f],
            fun u ↦ by
              change Ξ.symm (h.1 (Ξ u)) ∈ c.out.1 ↔ u ∈ c.out.1
              have h1 := hΞ_l (Ξ.symm (h.1 (Ξ u)))
              rw [Ξ.apply_symm_apply] at h1
              exact h1.symm.trans ((h.2.2 _).trans (hΞ_l u))⟩, Subtype.ext (Subtype.ext <| by
            change Ξ.symm (h.1 (Ξ (rep q).1.1)) = (rep q).1.1
            rw [hΞ_x, hh, Ξ.symm_apply_eq]
            exact hΞ_x.symm)⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext fun u ↦ by
          change Ξ.symm (Ξ (g.1 (Ξ.symm (Ξ u)))) = g.1 u
          simp))
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext fun u ↦ by
          change Ξ (Ξ.symm (h.1 (Ξ (Ξ.symm u)))) = h.1 u
          simp)) }
    rw [stabCard]
    exact Nat.card_congr stabEqv
  have : Finite (CMHermitianGenusClass H L) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos L hfull
  have : ∀ c, Finite {q : GenQuot H L v₀ // classV q = c} := fun c ↦ (hterm_c c).1
  have hfin_Q : Finite (GenQuot H L v₀) :=
    Finite.of_equiv (Σ c : CMHermitianGenusClass H L, {q : GenQuot H L v₀ // classV q = c})
      (Equiv.sigmaFiberEquiv classV)
  let : Fintype (CMHermitianGenusClass H L) := Fintype.ofFinite _
  let : Fintype (GenQuot H L v₀) := Fintype.ofFinite _
  let : ∀ c, Fintype {q : GenQuot H L v₀ // classV q = c} := fun _ ↦ Fintype.ofFinite _
  refine ⟨hfin_Q, ?_⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc (∑ c : CMHermitianGenusClass H L,
          (Nat.card {x : c.out.1 // H.quadFForm x.1 = tF} : ℚ) /
            (cmGenusClassAutCard H L c : ℚ))
      = ∑ c : CMHermitianGenusClass H L,
          ∑ q : {q : GenQuot H L v₀ // classV q = c}, (stabCard H L v₀ q.1 : ℚ)⁻¹ :=
          Finset.sum_congr rfl fun c _ ↦ (hterm_c c).2
    _ = ∑ p : (Σ c : CMHermitianGenusClass H L, {q : GenQuot H L v₀ // classV q = c}),
          (stabCard H L v₀ p.2.1 : ℚ)⁻¹ := (Fintype.sum_sigma' _).symm
    _ = ∑ q : GenQuot H L v₀, (stabCard H L v₀ q : ℚ)⁻¹ :=
          Equiv.sum_comp (Equiv.sigmaFiberEquiv classV) fun q ↦ (stabCard H L v₀ q : ℚ)⁻¹

private theorem sum_sideB_eq_sum_genQuot {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {L₀ : Submodule (𝓞 E) V} (hL₀_gen : InSameCMHermitianGenus H L L₀) (hv₀_L₀ : v₀ ∈ L₀)
    (hfin_Q : Finite (GenQuot H L v₀)) :
    let HW := orthComplementSpace H v₀ hv₀
    let N₀ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀
    (((∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭 : ℕ) : ℚ) *
      cmHermitianGenusMass HW N₀) =
      ∑ᶠ q : GenQuot H L v₀, (stabCard H L v₀ q : ℚ)⁻¹ := by
  classical
  intro HW N₀
  have hHW_pos := isTotallyPosDef_orthComplementSpace H v₀ hv₀ hpos
  have hN₀_full := (globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad
    L₀ hL₀_gen hv₀_L₀).1
  let prGen : GenSub H L v₀ → CMHermitianGenus HW N₀ := fun M ↦
    ⟨globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M.1 M.2.1 M.2.2,
     inSameCMHermitianGenus_globalOrthProj hσ hndyad H hn2 hn hT L hfull hqsd hv₀ ht_ne
       ht_mod hv₀_quad hL₀_gen hv₀_L₀ M.2.1 M.2.2⟩
  let classW : GenQuot H L v₀ → CMHermitianGenusClass HW N₀ :=
    Quotient.lift (fun M ↦ Quotient.mk (cmHermitianGenusSetoid HW N₀) (prGen M))
      (fun M₁ M₂ ⟨Φ, hf, hv, hl⟩ ↦ Quotient.sound
        ⟨restrictOrthIsometry H v₀ Φ hf hv,
         restrictOrthComplementIsometry_form H v₀ hv₀ Φ hf hv,
         (globalOrthProj_equivariant hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad
           M₁.2.1 M₁.2.2 M₂.2.1 M₂.2.2 Φ hf hv hl).2⟩)
  have : Finite (CMHermitianGenusClass HW N₀) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ HW hHW_pos N₀ hN₀_full
  have : Finite (GenQuot H L v₀) := hfin_Q
  let : Fintype (CMHermitianGenusClass HW N₀) := Fintype.ofFinite _
  let : Fintype (GenQuot H L v₀) := Fintype.ofFinite _
  let FCard : ℕ := ∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭
  have hterm_d : ∀ d : CMHermitianGenusClass HW N₀,
      (FCard : ℚ) * (cmGenusClassAutCard HW N₀ d : ℚ)⁻¹ =
        ∑ q : {q : GenQuot H L v₀ // classW q = d}, (stabCard H L v₀ q.1 : ℚ)⁻¹ := fun d ↦ by
    let Yd := GlobalOrthFiber hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad d.out.1
    let Gd := CMLatticeAut HW d.out.1
    have hYd_mem : ∀ M : Yd, ∃ (hgen : InSameCMHermitianGenus H L M.1) (hv₀_M : v₀ ∈ M.1),
        globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M.1 hgen hv₀_M = d.out.1 :=
      fun M ↦ (mem_globalOrthFiber_iff hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad d.out.1 M.1).mp
        M.2
    have hd_full := isFullOELattice_of_inSameCMHermitianGenus hσ HW hN₀_full d.out.2
    obtain ⟨hYd_fin, hYd_card⟩ := natCard_globalOrthProj_fiber_eq hσ H hn2 hn L hfull hqsd
      hv₀ ht_ne ht_mod hv₀_quad hL₀_gen hv₀_L₀ d.out.2
    have : Finite Yd := hYd_fin
    have : Finite Gd := finite_cmLatticeAut_of_isTotallyPosDef hσ HW hHW_pos d.out.1 hd_full
    let : Fintype Yd := Fintype.ofFinite Yd
    let : Fintype Gd := Fintype.ofFinite Gd
    let actMap : Gd → Submodule (𝓞 E) V → Submodule (𝓞 E) V := fun ψ M ↦
      M.map ((extendOrthIsometry H v₀ hv₀ ψ.1).toLinearMap.restrictScalars (𝓞 E))
    have hact_mem : ∀ (ψ : Gd) (M : Yd), actMap ψ M.1 ∈ Yd := fun ψ M ↦ by
      obtain ⟨hgen, hv₀_M, hpr⟩ := hYd_mem M
      let Φ := extendOrthIsometry H v₀ hv₀ ψ.1
      have hΦ_f := extendOrthComplementIsometry_form H v₀ hv₀ ψ.1 ψ.2.1
      have hΦ_v₀ := extendOrthIsometry_vec H v₀ hv₀ ψ.1
      have hΦ_l : ∀ x : V, Φ x ∈ actMap ψ M.1 ↔ x ∈ M.1 := fun x ↦ by
        rw [Submodule.mem_map]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ Φ.injective heq ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hgen' : InSameCMHermitianGenus H L (actMap ψ M.1) :=
        hgen.trans (IsCMLatticeIsometric.inSameCMHermitianGenus ⟨Φ, hΦ_f, hΦ_l⟩)
      have hv₀' : v₀ ∈ actMap ψ M.1 := Submodule.mem_map.mpr ⟨v₀, hv₀_M, hΦ_v₀⟩
      refine (mem_globalOrthFiber_iff hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad d.out.1 _).mpr
        ⟨hgen', hv₀', ?_⟩
      obtain ⟨heq_pr, _⟩ := globalOrthProj_equivariant hσ H L hfull hqsd hv₀ ht_ne ht_mod
        hv₀_quad hgen hv₀_M hgen' hv₀' Φ hΦ_f hΦ_v₀ hΦ_l
      rw [heq_pr, restrict_extendOrthComplementIsometry H v₀ hv₀ ψ.1 ψ.2.1, hpr]
      ext u
      rw [Submodule.mem_map]
      exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ (ψ.2.2 w).mpr hw,
        fun hu ↦ ⟨ψ.1.symm u, (ψ.2.2 _).mp (by rwa [ψ.1.apply_symm_apply]),
          ψ.1.apply_symm_apply u⟩⟩
    let : MulAction Gd Yd :=
      { smul := fun ψ M ↦ ⟨actMap ψ M.1, hact_mem ψ M⟩
        one_smul := fun M ↦ Subtype.ext <| by
          change actMap 1 M.1 = M.1
          have hid : extendOrthIsometry H v₀ hv₀ (1 : Gd).1 = LinearEquiv.refl E V :=
            (eq_extendOrthComplementIsometry_of_fixes H v₀ hv₀ (1 : Gd).1 (LinearEquiv.refl E V)
              rfl fun _ ↦ rfl).symm
          dsimp only [actMap]
          rw [hid]
          ext x
          simp
        mul_smul := fun ψ₁ ψ₂ M ↦ Subtype.ext <| by
          change actMap (ψ₁ * ψ₂) M.1 = actMap ψ₁ (actMap ψ₂ M.1)
          have hmul : extendOrthIsometry H v₀ hv₀ (ψ₁ * ψ₂).1 =
              (extendOrthIsometry H v₀ hv₀ ψ₂.1).trans
                (extendOrthIsometry H v₀ hv₀ ψ₁.1) :=
            (eq_extendOrthComplementIsometry_of_fixes H v₀ hv₀ (ψ₁ * ψ₂).1 _
              (by simp) fun u ↦ by simp).symm
          dsimp only [actMap]
          rw [hmul]
          ext x
          simp }
    let πd : Yd → {q : GenQuot H L v₀ // classW q = d} := fun M ↦
      ⟨Quotient.mk (genSubSetoid H L v₀) ⟨M.1, (hYd_mem M).choose, (hYd_mem M).choose_spec.choose⟩,
        by
          change Quotient.mk (cmHermitianGenusSetoid HW N₀)
            (prGen ⟨M.1, (hYd_mem M).choose, (hYd_mem M).choose_spec.choose⟩) = d
          conv_rhs => rw [← Quotient.out_eq d]
          exact Quotient.sound ⟨LinearEquiv.refl E _, fun _ _ ↦ rfl,
            fun u ↦ by
              dsimp only [prGen]
              rw [(hYd_mem M).choose_spec.choose_spec]
              rfl⟩⟩
    have horb : ∀ M₁ M₂ : Yd, πd M₁ = πd M₂ ↔ ∃ ψ : Gd, ψ • M₁ = M₂ := fun M₁ M₂ ↦ by
      constructor
      · intro hπ
        obtain ⟨Φ, hΦ_f, hΦ_v₀, hΦ_l⟩ := Quotient.exact (congrArg Subtype.val hπ)
        let ψ₀ := restrictOrthIsometry H v₀ Φ hΦ_f hΦ_v₀
        obtain ⟨_, hψ_lat⟩ := globalOrthProj_equivariant hσ H L hfull hqsd hv₀ ht_ne ht_mod
          hv₀_quad (hYd_mem M₁).choose (hYd_mem M₁).choose_spec.choose
          (hYd_mem M₂).choose (hYd_mem M₂).choose_spec.choose Φ hΦ_f hΦ_v₀ hΦ_l
        rw [(hYd_mem M₁).choose_spec.choose_spec, (hYd_mem M₂).choose_spec.choose_spec] at hψ_lat
        let ψ : Gd := ⟨ψ₀, restrictOrthComplementIsometry_form H v₀ hv₀ Φ hΦ_f hΦ_v₀, hψ_lat⟩
        refine ⟨ψ, Subtype.ext ?_⟩
        change M₁.1.map ((extendOrthIsometry H v₀ hv₀ ψ₀).toLinearMap.restrictScalars
          (𝓞 E)) = M₂.1
        rw [extend_restrictOrthComplementIsometry H v₀ hv₀ Φ hΦ_f hΦ_v₀]
        ext x
        rw [Submodule.mem_map]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ (hΦ_l w).mpr hw,
          fun hx ↦ ⟨Φ.symm x, (hΦ_l _).mp (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply x⟩⟩
      · rintro ⟨ψ, rfl⟩
        apply Subtype.ext
        apply Quotient.sound
        let Φ := extendOrthIsometry H v₀ hv₀ ψ.1
        exact ⟨Φ, extendOrthComplementIsometry_form H v₀ hv₀ ψ.1 ψ.2.1,
          extendOrthIsometry_vec H v₀ hv₀ ψ.1, fun x ↦ by
            change Φ x ∈ actMap ψ M₁.1 ↔ x ∈ M₁.1
            rw [Submodule.mem_map]
            exact ⟨fun ⟨w, hw, heq⟩ ↦ Φ.injective heq ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩⟩
    have hsurj : Function.Surjective πd := fun ⟨q, hq⟩ ↦ by
      have hqd : Quotient.mk (cmHermitianGenusSetoid HW N₀) (prGen (Quotient.out q)) =
          Quotient.mk (cmHermitianGenusSetoid HW N₀) d.out := by
        have h1 : classW (Quotient.mk _ (Quotient.out q)) = d :=
          (congrArg classW (Quotient.out_eq q)).trans hq
        exact h1.trans (Quotient.out_eq d).symm
      obtain ⟨ψ, hψ_f, hψ_l⟩ := Quotient.exact hqd
      let Φ := extendOrthIsometry H v₀ hv₀ ψ
      have hΦ_f := extendOrthComplementIsometry_form H v₀ hv₀ ψ hψ_f
      have hΦ_v₀ := extendOrthIsometry_vec H v₀ hv₀ ψ
      let M' := (Quotient.out q).1.map (Φ.toLinearMap.restrictScalars (𝓞 E))
      have hΦ_l : ∀ x : V, Φ x ∈ M' ↔ x ∈ (Quotient.out q).1 := fun x ↦ by
        rw [Submodule.mem_map]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ Φ.injective heq ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hgen' := (Quotient.out q).2.1.trans (IsCMLatticeIsometric.inSameCMHermitianGenus ⟨Φ,
        hΦ_f, hΦ_l⟩)
      have hv₀' : v₀ ∈ M' := Submodule.mem_map.mpr ⟨v₀, (Quotient.out q).2.2, hΦ_v₀⟩
      have hpr' : globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad M' hgen' hv₀' =
          d.out.1 := by
        obtain ⟨heq_pr, _⟩ := globalOrthProj_equivariant hσ H L hfull hqsd hv₀ ht_ne ht_mod
          hv₀_quad (Quotient.out q).2.1 (Quotient.out q).2.2 hgen' hv₀' Φ hΦ_f hΦ_v₀ hΦ_l
        rw [heq_pr, restrict_extendOrthComplementIsometry H v₀ hv₀ ψ hψ_f]
        ext u
        rw [Submodule.mem_map]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ (hψ_l w).mpr hw,
          fun hu ↦ ⟨ψ.symm u, (hψ_l _).mp (by rwa [ψ.apply_symm_apply]), ψ.apply_symm_apply u⟩⟩
      let M'_Yd : Yd := ⟨M', (mem_globalOrthFiber_iff hσ H L hfull hqsd hv₀ ht_ne ht_mod
        hv₀_quad d.out.1 M').mpr ⟨hgen', hv₀', hpr'⟩⟩
      refine ⟨M'_Yd, Subtype.ext ?_⟩
      change Quotient.mk (genSubSetoid H L v₀)
        ⟨M', (hYd_mem M'_Yd).choose, (hYd_mem M'_Yd).choose_spec.choose⟩ = q
      rw [← Quotient.out_eq q]
      exact Quotient.sound ⟨Φ.symm,
        fun u w ↦ by rw [← hΦ_f (Φ.symm u) (Φ.symm w), Φ.apply_symm_apply, Φ.apply_symm_apply],
        Φ.symm_apply_eq.mpr hΦ_v₀.symm,
        fun x ↦ by
          have h := hΦ_l (Φ.symm x)
          rw [Φ.apply_symm_apply] at h
          exact h.symm⟩
    choose rep hrep using hsurj
    have haut_d : cmGenusClassAutCard HW N₀ d = Fintype.card Gd := by
      conv_lhs => rw [← Quotient.out_eq d, cmGenusClassAutCard_mk]
      exact Nat.card_eq_fintype_card
    have hcard_Yd : Fintype.card Yd = FCard := Nat.card_eq_fintype_card.symm.trans hYd_card
    rw [← div_eq_mul_inv, ← hcard_Yd, haut_d,
      card_div_group_eq_sum_inv_stabilizer πd horb rep hrep]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg Inv.inv (congrArg Nat.cast ?_)
    let Mq := rep q
    have hmk_eq : Quotient.mk (genSubSetoid H L v₀)
        ⟨Mq.1, (hYd_mem Mq).choose, (hYd_mem Mq).choose_spec.choose⟩ = q.1 :=
      congrArg Subtype.val (hrep q)
    obtain ⟨Ψ, hΨ_f, hΨ_v₀, hΨ_l⟩ :=
      Quotient.exact (hmk_eq.trans (Quotient.out_eq q.1).symm)
    let stabEqv₁ : {ψ : Gd // ψ • Mq = Mq} ≃ {g : CMLatticeAut H Mq.1 // g.1 v₀ = v₀} :=
      { toFun := fun ⟨ψ, hψ⟩ ↦
          let Φ := extendOrthIsometry H v₀ hv₀ ψ.1
          ⟨⟨Φ, extendOrthComplementIsometry_form H v₀ hv₀ ψ.1 ψ.2.1, fun x ↦ by
              have hmap : actMap ψ Mq.1 = Mq.1 := congrArg Subtype.val hψ
              conv_lhs => rw [← hmap]
              rw [Submodule.mem_map]
              exact ⟨fun ⟨w, hw, heq⟩ ↦ Φ.injective heq ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩⟩,
           extendOrthIsometry_vec H v₀ hv₀ ψ.1⟩
        invFun := fun ⟨g, hg_v₀⟩ ↦
          let ψ₀ := restrictOrthIsometry H v₀ g.1 g.2.1 hg_v₀
          have hψ_d : ∀ u : orthComplement H v₀, ψ₀ u ∈ d.out.1 ↔ u ∈ d.out.1 := by
            have h := (globalOrthProj_equivariant hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad
              (hYd_mem Mq).choose (hYd_mem Mq).choose_spec.choose
              (hYd_mem Mq).choose (hYd_mem Mq).choose_spec.choose g.1 g.2.1 hg_v₀ g.2.2).2
            rwa [(hYd_mem Mq).choose_spec.choose_spec] at h
          ⟨⟨ψ₀, restrictOrthComplementIsometry_form H v₀ hv₀ g.1 g.2.1 hg_v₀, hψ_d⟩,
           Subtype.ext <| by
             change Mq.1.map ((extendOrthIsometry H v₀ hv₀ ψ₀).toLinearMap.restrictScalars
               (𝓞 E)) = Mq.1
             rw [extend_restrictOrthComplementIsometry H v₀ hv₀ g.1 g.2.1 hg_v₀]
             ext x
             rw [Submodule.mem_map]
             exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ (g.2.2 w).mpr hw,
               fun hx ↦ ⟨g.1.symm x, (g.2.2 _).mp (by rwa [g.1.apply_symm_apply]),
                 g.1.apply_symm_apply x⟩⟩⟩
        left_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (Subtype.ext <|
          restrict_extendOrthComplementIsometry H v₀ hv₀ ψ.1 ψ.2.1)
        right_inv := fun ⟨g, hg_v₀⟩ ↦ Subtype.ext (Subtype.ext <|
          extend_restrictOrthComplementIsometry H v₀ hv₀ g.1 g.2.1 hg_v₀) }
    let stabEqv₂ : {g : CMLatticeAut H Mq.1 // g.1 v₀ = v₀} ≃
        {g : CMLatticeAut H (Quotient.out q.1).1 // g.1 v₀ = v₀} :=
      { toFun := fun ⟨g, hg_v₀⟩ ↦
          ⟨⟨Ψ.symm.trans (g.1.trans Ψ),
            fun u w ↦ by
              change H.form (Ψ (g.1 (Ψ.symm u))) (Ψ (g.1 (Ψ.symm w))) = H.form u w
              rw [hΨ_f, g.2.1, ← hΨ_f (Ψ.symm u) (Ψ.symm w),
                Ψ.apply_symm_apply, Ψ.apply_symm_apply],
            fun u ↦ by
              change Ψ (g.1 (Ψ.symm u)) ∈ (Quotient.out q.1).1 ↔ u ∈ (Quotient.out q.1).1
              have h1 := hΨ_l (Ψ.symm u)
              rw [Ψ.apply_symm_apply] at h1
              exact (hΨ_l _).trans ((g.2.2 _).trans h1.symm)⟩, by
            change Ψ (g.1 (Ψ.symm v₀)) = v₀
            rw [Ψ.symm_apply_eq.mpr hΨ_v₀.symm, hg_v₀, hΨ_v₀]⟩
        invFun := fun ⟨h, hh_v₀⟩ ↦
          ⟨⟨Ψ.trans (h.1.trans Ψ.symm),
            fun u w ↦ by
              change H.form (Ψ.symm (h.1 (Ψ u))) (Ψ.symm (h.1 (Ψ w))) = H.form u w
              rw [← hΨ_f (Ψ.symm _) (Ψ.symm _), Ψ.apply_symm_apply, Ψ.apply_symm_apply,
                h.2.1, hΨ_f],
            fun u ↦ by
              change Ψ.symm (h.1 (Ψ u)) ∈ Mq.1 ↔ u ∈ Mq.1
              have h1 := hΨ_l (Ψ.symm (h.1 (Ψ u)))
              rw [Ψ.apply_symm_apply] at h1
              exact h1.symm.trans ((h.2.2 _).trans (hΨ_l u))⟩, by
            change Ψ.symm (h.1 (Ψ v₀)) = v₀
            rw [hΨ_v₀, hh_v₀, Ψ.symm_apply_eq]
            exact hΨ_v₀.symm⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext fun u ↦ by
          change Ψ.symm (Ψ (g.1 (Ψ.symm (Ψ u)))) = g.1 u
          simp))
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext fun u ↦ by
          change Ψ (Ψ.symm (h.1 (Ψ (Ψ.symm u)))) = h.1 u
          simp)) }
    rw [stabCard]
    exact Nat.card_congr (stabEqv₁.trans stabEqv₂)
  change (FCard : ℚ) * (∑ᶠ d : CMHermitianGenusClass HW N₀, (cmGenusClassAutCard HW N₀ d : ℚ)⁻¹) = _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  calc (∑ d : CMHermitianGenusClass HW N₀, (FCard : ℚ) * (cmGenusClassAutCard HW N₀ d : ℚ)⁻¹)
      = ∑ d : CMHermitianGenusClass HW N₀,
          ∑ q : {q : GenQuot H L v₀ // classW q = d}, (stabCard H L v₀ q.1 : ℚ)⁻¹ :=
          Finset.sum_congr rfl fun d _ ↦ hterm_d d
    _ = ∑ p : (Σ d : CMHermitianGenusClass HW N₀, {q : GenQuot H L v₀ // classW q = d}),
          (stabCard H L v₀ p.2.1 : ℚ)⁻¹ := (Fintype.sum_sigma' _).symm
    _ = ∑ q : GenQuot H L v₀, (stabCard H L v₀ q : ℚ)⁻¹ :=
          Equiv.sum_comp (Equiv.sigmaFiberEquiv classW) fun q ↦ (stabCard H L v₀ q : ℚ)⁻¹

/-! ### 3. Volume Invariance, Euler Product Matching, and Main Fiber Theorems -/

private theorem cmVolFactorProd_orthComplementSpace_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_mod : t - 1 ∈ badModulusIdeal F E T)
    (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t) :
    cmVolFactorProd F E hσ (orthComplementSpace H v₀ hv₀) (n - 1) 0 =
      cmVolFactorProd F E hσ H (n - 1) 0 := by
  rw [cmVolFactorProd_eq_prod_stepVolFactor hσ (orthComplementSpace H v₀ hv₀) (by omega)
      (by norm_num),
    cmVolFactorProd_eq_prod_stepVolFactor hσ H (by omega) (by norm_num)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hinv_eq : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E,
      cmSpaceLocalInv (orthComplementSpace H v₀ hv₀) hσ 𝔭 = cmSpaceLocalInv H hσ 𝔭 :=
    fun 𝔭 h𝔭 ↦ by
      have ht_p : t - 1 ∈ 𝔭.asIdeal :=
        badModulusIdeal_le_of_mem (mem_badModulusFinset.mpr (Or.inl (Or.inl h𝔭))) ht_mod
      exact cmSpaceLocalInv_orthComplementSpace_eq_of_local_square hσ H v₀ hv₀ hv₀_quad 𝔭
        (exists_local_square_of_one_sub_mem (hndyad 𝔭 h𝔭) ht_p)
  rw [stepVolFactor_def, stepVolFactor_def]
  split_ifs with hk1 hke
  · rfl
  · congr 1
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hinv_eq 𝔭 h𝔭]
  · congr 1
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hinv_eq 𝔭 h𝔭]

private theorem quasiSelfDual_mul_fiberProd_eq_divisor_finsum {F E : Type*} [Field F]
    [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {n : ℕ} (hn2 : 2 ≤ n) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : IsOddInert F E T) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (ht_mod : t - 1 ∈ badModulusIdeal F E T) :
    (quasiDualFactor F (orthInertSet F E T ht_ne) (n - 1) : ℂ) *
        (((∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭 : ℕ) : ℚ) : ℂ) =
      (quasiDualFactor F T (n - 1) : ℂ) *
        ((Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
          ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ I.1},
            (cmIdealChar F E I.1 : ℂ) ^ n *
              ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) := by
  classical
  let d := n - 1
  have hd1 : 1 ≤ d := by omega
  have hdn : d + 1 = n := by omega
  obtain ⟨hdisj, _, _⟩ := orthInertSet_props hT ht_ne ht_mod
  have horth_eq : orthInertSet F E T ht_ne = T ∪ oddInertPrimes F E ht_ne := by
    ext 𝔮
    rw [Finset.mem_union, mem_orthInertSet_iff, mem_oddInertPrimes_iff]
  have hodd_eq : oddInertPrimes F E ht_ne =
      (tPrimesFinset F ht_ne).filter
        (fun 𝔭 ↦ IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) := by
    ext 𝔭
    rw [Finset.mem_filter, mem_oddInertPrimes_iff]
  let qsdTerm : HeightOneSpectrum (𝓞 F) → ℚ := fun 𝔮 ↦
    (Ideal.absNorm 𝔮.asIdeal : ℚ) ^ (d - 1) *
      (1 - (-1 : ℚ) ^ d * ((Ideal.absNorm 𝔮.asIdeal : ℚ) ^ d)⁻¹) /
      (1 + (Ideal.absNorm 𝔮.asIdeal : ℚ)⁻¹)
  have hqsd_split : (quasiDualFactor F (orthInertSet F E T ht_ne) d : ℂ) =
      (quasiDualFactor F T d : ℂ) *
        ∏ 𝔭 ∈ tPrimesFinset F ht_ne,
          if IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭) then (qsdTerm 𝔭 : ℂ) else 1 := by
    rw [horth_eq, quasiDualFactor_def, quasiDualFactor_def]
    change (((∏ 𝔮 ∈ T ∪ oddInertPrimes F E ht_ne, qsdTerm 𝔮) : ℚ) : ℂ) = _
    rw [Finset.prod_union hdisj, Rat.cast_mul, Rat.cast_prod]
    congr 1
    rw [hodd_eq, Finset.prod_filter, Rat.cast_prod]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ by
      split_ifs
      all_goals simp
  rw [show n - 1 = d from rfl, hqsd_split, mul_assoc, Rat.cast_natCast, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  congr 1
  conv_rhs => rw [← hdn, divisor_finsum_eq_prod_tPrimesFinset ht_ne d]
  refine Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
  let q := Ideal.absNorm 𝔭.asIdeal
  have hq1 : 1 ≤ q := (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).le
  obtain ⟨_, _, his, _⟩ := tPrime_unramified_odd_notMem_T ht_ne ht_mod h𝔭
  by_cases hinert : IsInertPrime F E 𝔭
  · rw [cmPrimeChar_of_inert hinert, Int.cast_neg, Int.cast_one]
    rcases Nat.even_or_odd (tPrimeExp F t 𝔭) with hev | hod
    · have hno : ¬ (IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) :=
        fun ⟨_, ho⟩ ↦ (Nat.not_odd_iff_even.mpr hev) ho
      rw [ite_eq_right hno, one_mul, localTPrimeFiberCard_of_inert_even n t hinert hev,
        show n - 1 = d from rfl]
      obtain ⟨m, hm⟩ := hev
      have hm2 : tPrimeExp F t 𝔭 = 2 * m := by omega
      have hdiv : tPrimeExp F t 𝔭 / 2 = m := by omega
      rw [hdiv, hm2]
      have hnonneg : 0 ≤ (1 : ℤ) + ∑ s ∈ Finset.range m,
          (q : ℤ) ^ ((2 * s + 1) * d) * ((q : ℤ) ^ d - (-1 : ℤ) ^ d) := by
        have hq_ge2 : (2 : ℤ) ≤ q := by
          have := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
          exact_mod_cast (by omega : 2 ≤ _)
        have hqd_ge1 : (-1 : ℤ) ^ d ≤ (q : ℤ) ^ d := by
          have h1 : (-1 : ℤ) ^ d ≤ 1 := by
            rcases Nat.even_or_odd' d with ⟨k₀, hk₀ | hk₀⟩
            · simp [hk₀, pow_mul]
            · simp [hk₀, pow_add, pow_mul]
          have h2 : (1 : ℤ) ≤ (q : ℤ) ^ d := one_le_pow₀ (by linarith)
          linarith
        exact add_nonneg zero_le_one (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr hqd_ge1))
      have hcastZ : (((1 + ∑ s ∈ Finset.range m,
            (q : ℤ) ^ ((2 * s + 1) * d) * ((q : ℤ) ^ d - (-1 : ℤ) ^ d)).toNat : ℕ) : ℂ) =
          (((1 + ∑ s ∈ Finset.range m,
            (q : ℤ) ^ ((2 * s + 1) * d) * ((q : ℤ) ^ d - (-1 : ℤ) ^ d)) : ℤ) : ℂ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      rw [hcastZ]
      push_cast
      exact (localDivisorPoly_inert_even q d m).symm
    · rw [ite_eq_left ⟨hinert, hod⟩, localTPrimeFiberCard_of_inert_odd n t hinert hod,
        show n - 1 = d from rfl]
      obtain ⟨m, hm⟩ := hod
      have hdiv : tPrimeExp F t 𝔭 / 2 = m := by omega
      rw [hdiv, hm]
      have hqsd_cast : (qsdTerm 𝔭 : ℂ) =
          (q : ℂ) ^ (d - 1) * (1 - (-1 : ℂ) ^ d * ((q : ℂ) ^ d)⁻¹) / (1 + (q : ℂ)⁻¹) := by
        dsimp only [qsdTerm, q]
        push_cast
        rfl
      rw [hqsd_cast, Nat.cast_sum]
      have hsum_cast : (∑ s ∈ Finset.range (m + 1), (((q + 1) * q ^ (2 * s * d) : ℕ) : ℂ)) =
          ∑ s ∈ Finset.range (m + 1), ((q : ℂ) + 1) * (q : ℂ) ^ (2 * s * d) :=
        Finset.sum_congr rfl fun s _ ↦ by
          push_cast
          rfl
      rw [hsum_cast]
      exact (localDivisorPoly_inert_odd hq1 hd1 m).symm
  · have hsplit := his.resolve_left hinert
    have hno : ¬ (IsInertPrime F E 𝔭 ∧ Odd (tPrimeExp F t 𝔭)) := fun ⟨hi, _⟩ ↦ hinert hi
    rw [ite_eq_right hno, one_mul, cmPrimeChar_of_split hsplit, Int.cast_one,
      localTPrimeFiberCard_of_not_inert n t hinert, show n - 1 = d from rfl]
    exact (localDivisorPoly_split q d (tPrimeExp F t 𝔭)).symm

/-- **Genus-Weighted Hermitian Representation Fiber Identity (`finsum` Form)**: over any CM
quadratic extension `E / F` (`σ ≠ 1`) unramified at all dyadic primes of `F`, for any totally
positive-definite `CMHermitianSpace F E σ V` of dimension `n ≥ 2`, any odd inert prime set `T`, any
full `T`-quasi-self-dual `𝓞 E`-lattice `L ⊆ V`, and any totally positive `t : 𝓞 F` satisfying
`t - 1 ∈ badModulusIdeal F E T`, assuming the rank-`(n - 1)` genus mass formula `hIH` on the
orthogonal complements in `V`, the automorphism-weighted representation sum of `t` across
`CMHermitianGenusClass H L` equals the rank-`(n - 1)` volume factor times the finite Dedekind
divisor sum `N(t)^(n - 1) * ∑_{I | (t)} χ(I)^n * N(I)^(-(n - 1))`. -/
theorem sum_genus_fiber_quadFForm_eq
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    (hIH : ∀ (W : Submodule E V) (HW : CMHermitianSpace F E σ W),
      HW.IsTotallyPosDef → Module.finrank E W = n - 1 →
      ∀ (T' : Finset (HeightOneSpectrum (𝓞 F))), IsOddInert F E T' →
      ∀ (LW : Submodule (𝓞 E) W), IsFullOELattice (E := E) LW →
      IsQuasiUnimodular HW T' LW →
      (cmHermitianGenusMass HW LW : ℂ) =
        (quasiDualFactor F T' (n - 1) : ℂ) *
          (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
            cmVolFactorProd F E hσ HW (n - 1) 0))
    {t : 𝓞 F} (ht_mod : t - 1 ∈ badModulusIdeal F E T)
    (ht_pos : IsTotallyPositive (algebraMap (𝓞 F) F t)) :
    (((∑ᶠ c : CMHermitianGenusClass H L,
        (Nat.card {x : c.out.1 // H.quadFForm x.1 = algebraMap (𝓞 F) F t} : ℚ) /
          (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) =
      (quasiDualFactor F T (n - 1) : ℂ) *
        (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
          cmVolFactorProd F E hσ H (n - 1) 0) *
        ((Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
          ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ I.1},
            (cmIdealChar F E I.1 : ℂ) ^ n *
              ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) := by
  obtain ⟨ι₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := F)
  have htF_ne : algebraMap (𝓞 F) F t ≠ 0 := ht_pos.ne_zero_of_ringHom_real ι₀
  have ht_ne : t ≠ 0 := fun h0 ↦ htF_ne (by rw [h0, map_zero])
  obtain ⟨v₀, hv₀_quad, hv₀_form, _⟩ :=
    exists_quadFForm_eq_of_isTotallyPositive hσ H hpos (hn ▸ hn2) ht_pos
  have hv₀ : H.form v₀ v₀ ≠ 0 := hv₀_form ▸ (map_ne_zero (algebraMap F E)).mpr htF_ne
  obtain ⟨L₀, _, hL₀_gen, hv₀_L₀⟩ := exists_inSameCMHermitianGenus_mem_of_quadFForm_eq hσ hndyad H
    hn2 hn hT hfull hqsd ht_ne ht_mod hv₀_quad
  obtain ⟨hfin_Q, hA⟩ := finite_genQuot_and_sideA hσ H hpos L hfull hv₀ hv₀_quad
  have hB := sum_sideB_eq_sum_genQuot hσ hndyad H hpos hn2 hn hT L hfull hqsd hv₀ ht_ne ht_mod
    hv₀_quad hL₀_gen hv₀_L₀ hfin_Q
  let HW := orthComplementSpace H v₀ hv₀
  let N₀ := globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀
  have hAB : (∑ᶠ c : CMHermitianGenusClass H L,
        (Nat.card {x : c.out.1 // H.quadFForm x.1 = algebraMap (𝓞 F) F t} : ℚ) /
          (cmGenusClassAutCard H L c : ℚ)) =
      ((∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭 : ℕ) : ℚ) *
        cmHermitianGenusMass HW N₀ := hA.trans hB.symm
  have hdimW : Module.finrank E (orthComplement H v₀) = n - 1 := by
    have := finrank_orthComplement_add_one H hv₀
    omega
  have hmass := hIH (orthComplement H v₀) HW (isTotallyPosDef_orthComplementSpace H v₀ hv₀ hpos)
    hdimW (orthInertSet F E T ht_ne) (orthInertSet_props hT ht_ne ht_mod).2.1 N₀
    (globalOrthProj_adic_spec hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀).1
    (isQuasiSelfDual_globalOrthProj hσ H L hfull hqsd hv₀ ht_ne ht_mod hv₀_quad L₀ hL₀_gen hv₀_L₀)
  have hvol := cmVolFactorProd_orthComplementSpace_eq hσ hndyad H hn2 hv₀ ht_mod hv₀_quad
  have hdiv := quasiSelfDual_mul_fiberProd_eq_divisor_finsum (E := E) hn2 hT ht_ne ht_mod
  rw [hAB, Rat.cast_mul, hmass, hvol]
  calc (((∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭 : ℕ) : ℚ) : ℂ) *
          ((quasiDualFactor F (orthInertSet F E T ht_ne) (n - 1) : ℂ) *
            ((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card *
              cmVolFactorProd F E hσ H (n - 1) 0))
      = ((quasiDualFactor F (orthInertSet F E T ht_ne) (n - 1) : ℂ) *
          (((∏ 𝔭 ∈ tPrimesFinset F ht_ne, inertFiberCard F E n t 𝔭 : ℕ) : ℚ) : ℂ)) *
          ((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card *
            cmVolFactorProd F E hσ H (n - 1) 0) := by ring
    _ = _ := by
        rw [hdiv]
        ring

/-- **`Fintype` Variant of `sum_genus_fiber_quadFForm_eq`**. -/
theorem sum_fintype_genus_fiber_quadFForm_eq
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    [Fintype (CMHermitianGenusClass H L)]
    (hIH : ∀ (W : Submodule E V) (HW : CMHermitianSpace F E σ W),
      HW.IsTotallyPosDef → Module.finrank E W = n - 1 →
      ∀ (T' : Finset (HeightOneSpectrum (𝓞 F))), IsOddInert F E T' →
      ∀ (LW : Submodule (𝓞 E) W), IsFullOELattice (E := E) LW →
      IsQuasiUnimodular HW T' LW →
      (cmHermitianGenusMass HW LW : ℂ) =
        (quasiDualFactor F T' (n - 1) : ℂ) *
          (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
            cmVolFactorProd F E hσ HW (n - 1) 0))
    {t : 𝓞 F} (ht_mod : t - 1 ∈ badModulusIdeal F E T)
    (ht_pos : IsTotallyPositive (algebraMap (𝓞 F) F t)) :
    (((∑ c : CMHermitianGenusClass H L,
        (Nat.card {x : c.out.1 // H.quadFForm x.1 = algebraMap (𝓞 F) F t} : ℚ) /
          (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) =
      (quasiDualFactor F T (n - 1) : ℂ) *
        (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
          cmVolFactorProd F E hσ H (n - 1) 0) *
        ((Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
          ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ I.1},
            (cmIdealChar F E I.1 : ℂ) ^ n *
              ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) := by
  rw [← finsum_eq_sum_of_fintype]
  exact sum_genus_fiber_quadFForm_eq hσ hndyad H hpos hn2 hn hT L hfull hqsd hIH ht_mod ht_pos

end GenusFiberFormula

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.HyperbolicFiberCounts
