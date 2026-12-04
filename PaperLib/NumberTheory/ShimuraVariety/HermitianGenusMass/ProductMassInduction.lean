/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.CMField
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.CMGenusMass
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiSelfDual
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalHermitianDensity
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.HyperbolicFiberCounts
import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalCongruenceCounts
import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.ProductDiscAsymptotics
import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.RankOneMass
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
import TauCeti.RingTheory.DedekindDomain.PseudoBasis

/-!
# Product-Disc Double-Counting Formula and Quasi-Self-Dual Rank Induction

Let $E / F$ be a quadratic CM extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) whose ramified primes `ramifiedSupport F E` are non-dyadic, and let $(V, H)$ be a
totally positive-definite Hermitian space of rank $n \ge 1$ over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`). Combining `RankOneMass`, `LocalCongruenceCounts`,
`HyperbolicFiberCounts`, and `ProductDiscAsymptotics`, following H. Braun (*Ann. of Math.* (2)
**42**
(1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997, §17),
and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93** (2001),
149–196, and *Forum Math.* **13** (2001), 729–734, Theorem 3.3), this module proves under standard
Lean axioms (`0` megatheorems):

1. **Quasi-self-dual CM Hermitian genus mass induction**:
   for every odd unramified inert prime set $T$ and every full $T$-quasi-self-dual
   $\mathcal{O}_E$-lattice $L \subseteq V$ in rank $n \ge 1$,
   `Mass(L) = quasiDualFactor F T n * (2 / 2^|ramifiedSupport F E|) * cmVolFactorProd ... n 0`.
2. **Shimura–Gan–Hanke–Yu definite CM Hermitian genus mass formula**
   (`shimura_gan_hanke_yu_cm_hermitian_genus_mass`): specializes to $T = \emptyset$ and
   combines genus (`AdicHermitianGenus`) and automorphism finiteness (`GenusInvariance`).

## Main declarations

* `shimura_gan_hanke_yu_cm_hermitian_genus_mass`

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Bornology Complex Filter Finset IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
  QuasiDualGenus LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
  LocalWittTransporters SplitFiberLattices GenusFiberGlue SplitProjectionFibers GlobalFiberMass
  HyperbolicFiberCounts QuadraticEulerZeta ProductDiscAsymptotics RankOneGenus RankOneMass
open scoped ComplexOrder ENNReal Matrix NumberField Pointwise Real Topology nonZeroDivisors
  AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass
  QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection InertFiberCounts
  InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting
  SemilocalFiberLattices LocalWittTransporters SplitFiberLattices GenusFiberGlue
  SplitProjectionFibers GlobalFiberMass HyperbolicFiberCounts QuadraticEulerZeta
  ProductDiscAsymptotics RankOneGenus RankOneMass

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.ProductMassInduction
/-! ### 2. Side-B Product-Disc Divisor-Sum Asymptotic -/

section SideBProductDiscDivisorAsymptotic

/-- Set `P_m` of totally positive algebraic integers `t : 𝓞 F` congruent to `1` modulo
`badModulusIdeal F E T` with `w t ≤ m²` at every infinite place `w` of `F`. -/
@[expose]
def congruenceProductDisc (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) : Set (𝓞 F) :=
  {t : 𝓞 F | t - 1 ∈ badModulusIdeal F E T ∧ IsTotallyPositive (algebraMap (𝓞 F) F t) ∧
    ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2}

/-- Definitional unfolding of `congruenceProductDisc`. -/
theorem congruenceProductDisc_def (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) :
    congruenceProductDisc F E T m = {t : 𝓞 F | t - 1 ∈ badModulusIdeal F E T ∧
      IsTotallyPositive (algebraMap (𝓞 F) F t) ∧
      ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2} := by rfl

/-- Membership in `congruenceProductDisc F E T m`. -/
@[scoped simp] theorem mem_congruenceProductDisc {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {T : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {t : 𝓞 F} : t ∈ congruenceProductDisc F E T m ↔ t - 1 ∈ badModulusIdeal F E T ∧
      IsTotallyPositive (algebraMap (𝓞 F) F t) ∧
      ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2 := by rfl

/-- For every `m : ℕ`, `congruenceProductDisc F E T m` is finite. -/
theorem finite_congruenceProductDisc (F E : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) :
    (congruenceProductDisc F E T m).Finite := by
  rw [show congruenceProductDisc F E T m =
      posCosetProductDisc F (badModulusIdeal F E T) 1 m from
    Set.ext fun _ ↦ by simp [mem_congruenceProductDisc, mem_posCosetProductDisc]]
  exact finite_posCosetProductDisc F (badModulusIdeal F E T) 1 m

/-- **Side-B Product-Disc Divisor-Sum Asymptotic**: for an extension `E / F` of number fields with
`F`
totally real, `n ≥ 2`, and `T : Finset (HeightOneSpectrum (𝓞 F))`, the normalized
divisor-weighted sum over `congruenceProductDisc F E T m` converges as `m → ∞` to
`N(M₀)⁻¹ * |discr F|^(-1/2) * n^(-[F : ℚ])` times the `M₀`-deleted `L`-series at `n`. -/
theorem tendsto_sum_productDisc_divisor_div_pow
    (F E : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (hn2 : 2 ≤ n) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (∑ᶠ t : congruenceProductDisc F E T m,
          (Ideal.absNorm (Ideal.span {t.1}) : ℂ) ^ (n - 1) *
            ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t.1 ∈ (I : Ideal (𝓞 F))},
              (cmIdealChar F E I.1 : ℂ) ^ n *
                ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) /
          (((m : ℝ) ^ (2 * n * Module.finrank ℚ F) : ℝ) : ℂ))
      Filter.atTop
      (nhds
        (((Ideal.absNorm (badModulusIdeal F E T) : ℂ)⁻¹ *
          (((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2)) *
          (((n : ℂ) ^ Module.finrank ℚ F)⁻¹)) *
          (∑' I : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo I.1 (badModulusFinset F E T)},
            (cmIdealChar F E I.1 : ℂ) ^ n / (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ n))) := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hcard_infF : Fintype.card (InfinitePlace F) = d := by
    have h := sum_mult_eq (K := F)
    simp only [IsTotallyReal.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    exact h
  let S₀ : Finset (HeightOneSpectrum (𝓞 F)) := badModulusFinset F E T
  let M₀ : Ideal (𝓞 F) := badModulusIdeal F E T
  have hM₀_ne : M₀ ≠ ⊥ := badModulusIdeal_ne_bot F E T
  let GoodI := {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo I.1 S₀}
  let term_I : ℕ → GoodI → ℂ := fun m I ↦
    (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹ *
      (((∑ t ∈ (finite_congruenceProductDisc F E T m).toFinset with t ∈ (I.1.1 : Ideal (𝓞 F)),
        (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ (n - 1)) / (m : ℝ) ^ (2 * n * d) : ℝ) : ℂ)
  have hswap : ∀ m : ℕ,
      (∑ᶠ t : congruenceProductDisc F E T m,
        (Ideal.absNorm (Ideal.span {t.1}) : ℂ) ^ (n - 1) *
          ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t.1 ∈ (I : Ideal (𝓞 F))},
            (cmIdealChar F E I.1 : ℂ) ^ n *
              ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) /
        (((m : ℝ) ^ (2 * n * d) : ℝ) : ℂ) = ∑' I : GoodI, term_I m I := fun m ↦ by
    let Pm := finite_congruenceProductDisc F E T m
    have hB_fin := TauCeti.finite_setOf_absNorm_real_le F ((m : ℝ) ^ (2 * d))
    let G_fin : Finset GoodI := (hB_fin.preimage Subtype.val_injective.injOn).toFinset
    have hmem_G : ∀ (t : 𝓞 F), t ∈ congruenceProductDisc F E T m → ∀ (I : (Ideal (𝓞 F))⁰),
        t ∈ (I : Ideal (𝓞 F)) → ∃ hgood : Ideal.IsPrimeTo I.1 S₀, ⟨I, hgood⟩ ∈ G_fin :=
      fun t ht I htI ↦ by
        refine ⟨isPrimeTo_badModulusFinset_of_sub_one_mem ht.1 I htI,
          (Set.Finite.mem_toFinset _).mpr ?_⟩
        change (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ (m : ℝ) ^ (2 * d)
        have ht_ne : t ≠ 0 := fun h0 ↦
          not_isTotallyPositive_zero (by have := ht.2.1
                                         rwa [h0, map_zero] at this)
        obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr htI)
        have hle_nat : Ideal.absNorm (I : Ideal (𝓞 F)) ≤ Ideal.absNorm (Ideal.span {t}) :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (Ideal.span_singleton_eq_bot.not.mpr ht_ne)))
            ⟨Ideal.absNorm Q, by rw [← map_mul Ideal.absNorm, ← hQ]⟩
        have hnorm_t : (Ideal.absNorm (Ideal.span {t}) : ℝ) =
            ∏ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) := by
          rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast,
            Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap, ← Rat.cast_abs,
            ← InfinitePlace.prod_eq_abs_norm]
          exact Finset.prod_congr rfl fun w _ ↦ by rw [IsTotallyReal.mult_eq w, pow_one]
        exact (Nat.cast_le.mpr hle_nat).trans <| hnorm_t.trans_le <|
          (Finset.prod_le_prod₀ (fun _ _ ↦ AbsoluteValue.nonneg _ _) (fun w _ ↦ ht.2.2 w)).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ, hcard_infF, ← pow_mul])
    have hsupp : Function.support (term_I m) ⊆ (G_fin : Set GoodI) := fun I hne ↦ by
      by_contra hnot
      apply hne
      have hempty : Finset.filter (fun t ↦ t ∈ (I.1.1 : Ideal (𝓞 F))) Pm.toFinset = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t ht htI ↦
          hnot (hmem_G t (Pm.mem_toFinset.mp ht) I.1 htI).2
      dsimp only [term_I]
      change (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹ *
        (((∑ t ∈ Finset.filter (fun t ↦ t ∈ (I.1.1 : Ideal (𝓞 F))) Pm.toFinset,
          (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ (n - 1)) / (m : ℝ) ^ (2 * n * d) : ℝ) : ℂ) = 0
      rw [hempty, Finset.sum_empty, zero_div, Complex.ofReal_zero, mul_zero]
    rw [tsum_eq_sum fun I hI ↦ Classical.byContradiction fun hne ↦ hI (hsupp hne),
      finsum_set_eq_sum_toFinset Pm (fun t ↦
        (Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
          ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ (I : Ideal (𝓞 F))},
            (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹)]
    have hinner : ∀ t ∈ Pm.toFinset,
        (∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ (I : Ideal (𝓞 F))},
          (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) =
        ∑ I ∈ G_fin, if t ∈ (I.1.1 : Ideal (𝓞 F)) then
          (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹
        else 0 := fun t ht ↦ by
      have ht_mem := Pm.mem_toFinset.mp ht
      have hsub_fin : {I : (Ideal (𝓞 F))⁰ | t ∈ (I : Ideal (𝓞 F))}.Finite :=
        hB_fin.subset fun I htI ↦
          (hB_fin.preimage Subtype.val_injective.injOn).mem_toFinset.mp (hmem_G t ht_mem I htI).2
      have : Fintype {I : (Ideal (𝓞 F))⁰ // t ∈ (I : Ideal (𝓞 F))} := hsub_fin.fintype
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
      exact Finset.sum_bij (fun J _ ↦ ⟨J.1, (hmem_G t ht_mem J.1 J.2).1⟩)
        (fun J _ ↦ Finset.mem_filter.mpr ⟨(hmem_G t ht_mem J.1 J.2).2, J.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : GoodI ↦ x.1) h))
        (fun I hI ↦ ⟨⟨I.1, (Finset.mem_filter.mp hI).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [show (∑ t ∈ Pm.toFinset, (Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
        ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ (I : Ideal (𝓞 F))},
          (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) =
      ∑ t ∈ Pm.toFinset, (Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
        ∑ I ∈ G_fin, if t ∈ (I.1.1 : Ideal (𝓞 F)) then
          (cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹
        else 0 from Finset.sum_congr rfl fun t ht ↦ by rw [hinner t ht]]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    dsimp only [term_I]
    rw [Finset.sum_filter, Complex.ofReal_div, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow, Complex.ofReal_natCast, apply_ite Complex.ofReal,
      Complex.ofReal_zero]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by
      split_ifs
      all_goals ring
  choose t₀_of ht₀_memI ht₀_coset using
    fun (I : GoodI) ↦ exists_coset_badModulusIdeal_mul_of_isPrimeTo I.2
  have hfilter_eq_finsum : ∀ (I : GoodI) (m : ℕ),
      (∑ t ∈ (finite_congruenceProductDisc F E T m).toFinset with t ∈ (I.1.1 : Ideal (𝓞 F)),
        (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ (n - 1)) =
      ∑ᶠ t : posCosetProductDisc F (M₀ * I.1.1) (t₀_of I) m,
        (Ideal.absNorm (Ideal.span {t.1}) : ℝ) ^ (n - 1) := fun I m ↦ by
    let P_cos := finite_posCosetProductDisc F (M₀ * I.1.1) (t₀_of I) m
    rw [finsum_set_eq_sum_toFinset P_cos fun t ↦ (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ (n - 1)]
    congr 1
    ext t
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_congruenceProductDisc, mem_posCosetProductDisc]
    exact ⟨fun ⟨⟨ht1, htp, hle⟩, htI⟩ ↦ ⟨(ht₀_coset I t).mp ⟨ht1, htI⟩, htp, hle⟩,
      fun ⟨hsub, htp, hle⟩ ↦
          let ⟨ht1, htI⟩ := (ht₀_coset I t).mpr hsub
          ⟨⟨ht1, htp, hle⟩, htI⟩⟩
  have h2n : 2 * (n - 1 + 1) * d = 2 * n * d := by rw [show n - 1 + 1 = n by omega]
  have hlim_I : ∀ I : GoodI, Tendsto (fun m ↦ term_I m I) atTop
      (𝓝 (((Ideal.absNorm M₀ : ℂ)⁻¹ * (((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2)) *
        (((n : ℂ) ^ d)⁻¹)) *
          ((cmIdealChar F E I.1 : ℂ) ^ n / (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ n))) := by
    intro I
    have hreal_lim := tendsto_sum_posCosetProductDisc_div_pow F
      (mul_ne_zero hM₀_ne I.2.ne_bot) (t₀_of I) (q := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, map_mul Ideal.absNorm, Nat.cast_mul] at hreal_lim
    have hc_lim := ((Complex.continuous_ofReal.tendsto _).comp hreal_lim).const_mul
      ((cmIdealChar F E I.1 : ℂ) ^ n * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹)
    refine (hc_lim.congr fun m ↦ by
      dsimp only [term_I, Function.comp_apply]
      rw [hfilter_eq_finsum I m]).trans_eq ?_
    have hsqrt_inv : ((Real.sqrt ((NumberField.discr F).natAbs : ℝ) : ℂ))⁻¹ =
        ((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
        ← Complex.cpow_neg]
      congr 1
      push_cast
      ring
    have hnpow : (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ n =
        (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1) *
          (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) := by rw [← pow_succ, show n - 1 + 1 = n by omega]
    congr 1
    push_cast
    rw [div_eq_mul_inv _ (_ * _ * _), mul_inv, mul_inv, hsqrt_inv, hnpow,
      div_eq_mul_inv (_ ^ n) (_ * _), mul_inv]
    ring
  obtain ⟨C_dom, _, hdom_coset⟩ := exists_sum_posCosetProductDisc_div_pow_le F (n - 1)
  have hdom : ∀ (m : ℕ) (I : GoodI),
      ‖term_I m I‖ ≤ C_dom * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℝ) ^ n)⁻¹ := fun m I ↦ by
    have hquot_le := hdom_coset I.1 (mul_ne_zero hM₀_ne I.2.ne_bot) Ideal.mul_le_right
      (ht₀_memI I) m
    rw [h2n, ← hfilter_eq_finsum I m] at hquot_le
    have hchar_le : ‖(cmIdealChar F E I.1 : ℂ) ^ n‖ ≤ 1 := by
      rw [norm_pow, ← cmIdealWeight_apply]
      exact pow_le_one₀ (norm_nonneg _) (norm_cmIdealWeight_le_one F E I.1.1)
    have hnpow : ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℝ) ^ (n - 1))⁻¹ *
        (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℝ)⁻¹ =
        ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℝ) ^ n)⁻¹ := by
      rw [← mul_inv, ← pow_succ, show n - 1 + 1 = n by omega]
    dsimp only [term_I]
    rw [norm_mul, norm_mul, norm_inv, norm_pow (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ),
      Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hchar_le (by positivity)) hquot_le
      (by positivity) (by positivity)).trans_eq (by rw [one_mul, mul_left_comm, hnpow])
  have hu_sum : Summable (fun I : GoodI ↦
      C_dom * ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℝ) ^ n)⁻¹) := by
    have hn_re : 1 < (n : ℂ).re := by
      simp only [Complex.natCast_re]
      exact_mod_cast hn2
    exact ((((TauCeti.summable_idealTerm_one_iff (K := F)).mpr hn_re).norm.mul_left
      C_dom).comp_injective Subtype.val_injective).congr fun I ↦ by
        simp [Function.comp_apply, TauCeti.norm_idealTerm, Complex.natCast_re, Real.rpow_natCast]
  have htend_tsum := tendsto_tsum_of_dominated_convergence hu_sum hlim_I
    (Filter.Eventually.of_forall hdom)
  rw [tsum_mul_left] at htend_tsum
  exact Tendsto.congr (fun m ↦ (hswap m).symm) htend_tsum

end SideBProductDiscDivisorAsymptotic


/-! ### 1. Non-Triviality of Bad Modulus and Positivity / Ratio of Local Factors -/

section AlgebraicHelpers

private theorem dyadicPrimesFinset_nonempty (F : Type*) [Field F] [NumberField F] :
    (dyadicPrimesFinset F).Nonempty := by
  have h2_not_unit : ¬ IsUnit (2 : 𝓞 F) := fun ⟨u, hu⟩ ↦ by
    have h1 : algebraMap (𝓞 F) F (u : 𝓞 F) = 2 := by rw [hu, map_ofNat]
    have h2 : algebraMap (𝓞 F) F (u : 𝓞 F) * algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h1] at h2
    have hrat : algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) = algebraMap ℚ F (2⁻¹ : ℚ) := by
      rw [map_inv₀, map_ofNat]
      exact eq_inv_of_mul_eq_one_right h2
    have hintE : IsIntegral ℤ (algebraMap ℚ F (2⁻¹ : ℚ)) :=
      hrat ▸ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F).isIntegral_coe
    obtain ⟨p, hpm, hpe⟩ := hintE
    have hpeQ : Polynomial.eval₂ (algebraMap ℤ ℚ) (2⁻¹ : ℚ) p = 0 :=
      (algebraMap ℚ F).injective <| by
        rw [map_zero, Polynomial.hom_eval₂ p (algebraMap ℤ ℚ) (algebraMap ℚ F),
          show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _]
        exact hpe
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨p, hpm, hpeQ⟩
    have hz2 : (z : ℚ) * 2 = 1 := by
      change (z : ℚ) = 2⁻¹ at hz
      rw [hz]
      norm_num
    have hz_int : z * 2 = 1 := by exact_mod_cast hz2
    omega
  have hne_top : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ :=
    (Ideal.span_singleton_eq_top (x := (2 : 𝓞 F))).not.mpr h2_not_unit
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 F)}) hne_top
  have h2_mem : (2 : 𝓞 F) ∈ 𝔪 := hle (Ideal.subset_span (Set.mem_singleton _))
  have h𝔪_ne : 𝔪 ≠ ⊥ := fun hbot ↦ (two_ne_zero : (2 : 𝓞 F) ≠ 0) (by rwa [hbot] at h2_mem)
  exact ⟨⟨𝔪, h𝔪_max.isPrime, h𝔪_ne⟩, mem_dyadicPrimesFinset.mpr h2_mem⟩

private theorem badModulusIdeal_ne_top (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    badModulusIdeal F E T ≠ ⊤ := by
  obtain ⟨𝔭, h𝔭⟩ := dyadicPrimesFinset_nonempty F
  have hmem : 𝔭 ∈ badModulusFinset F E T :=
    mem_badModulusFinset.mpr (Or.inl (Or.inr (mem_dyadicPrimesFinset.mp h𝔭)))
  have hle := badModulusIdeal_le_of_mem (E := E) (T := T) hmem
  intro htop
  rw [htop, top_le_iff] at hle
  exact 𝔭.isPrime.ne_top hle

private theorem ne_zero_of_one_sub_mem_badModulusIdeal {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {T : Finset (HeightOneSpectrum (𝓞 F))}
    {t : 𝓞 F} (ht : t - 1 ∈ badModulusIdeal F E T) : t ≠ 0 := fun h0 ↦ by
  rw [h0, zero_sub] at ht
  have h1 : (1 : 𝓞 F) ∈ badModulusIdeal F E T := by
    simpa only [neg_neg] using (badModulusIdeal F E T).neg_mem ht
  exact badModulusIdeal_ne_top F E T ((Ideal.eq_top_iff_one _).mpr h1)

private theorem isFullOELattice_ideal_map_smul {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice L') :
    IsFullOELattice (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L') := by
  obtain ⟨hspan, hfin⟩ := hfull
  set L'₀ : Submodule (𝓞 E) V := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I • L'
  have hle : L'₀ ≤ L' := Submodule.smul_le.mpr fun r _ x hx ↦ L'.smul_mem r hx
  have _ : Module.Finite (𝓞 E) ↥L' := hfin
  have hfin₀ : Module.Finite (𝓞 E) ↥L'₀ := by
    let S : Submodule (𝓞 E) ↥L' := L'₀.comap L'.subtype
    have _ : IsNoetherian (𝓞 E) ↥L' := isNoetherian_of_isNoetherianRing_of_finite (𝓞 E) ↥L'
    have _ : Module.Finite (𝓞 E) ↥S := Module.IsNoetherian.finite (𝓞 E) ↥S
    have hmap : S.map L'.subtype = L'₀ := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
    rw [← hmap]
    exact Module.Finite.map S L'.subtype
  refine ⟨?_, hfin₀⟩
  rw [eq_top_iff]
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let aE : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) a
  have haE_mem : aE ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) I := Ideal.mem_map_of_mem _ haI
  have ha_field_ne : algebraMap (𝓞 E) E aE ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E]
    exact (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
      ((map_ne_zero_iff (algebraMap (𝓞 F) F)
        (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ha0)
  intro v _
  have hv_span : (algebraMap (𝓞 E) E aE)⁻¹ • v ∈ Submodule.span E (L' : Set V) := by
    rw [hspan]
    trivial
  have hv_eq : v = algebraMap (𝓞 E) E aE • ((algebraMap (𝓞 E) E aE)⁻¹ • v) := by
    rw [smul_smul, mul_inv_cancel₀ ha_field_ne, one_smul]
  rw [hv_eq]
  refine Submodule.span_induction (p := fun w _ ↦
      algebraMap (𝓞 E) E aE • w ∈ Submodule.span E (L'₀ : Set V))
    (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by
      rw [smul_add]
      exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [smul_comm]
                       exact Submodule.smul_mem _ c hx) hv_span
  rw [algebraMap_smul E aE x]
  exact Submodule.subset_span (Submodule.smul_mem_smul haE_mem hx)

private theorem intUnits_sq_one_pmi (u : ℤˣ) : ((u : ℤ) : ℚ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · norm_num
  · norm_num

private theorem abs_intUnits_eq_one_pmi (u : ℤˣ) : |((u : ℤ) : ℚ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · norm_num
  · norm_num

private theorem localCongruenceFactor_pos {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {n : ℕ} (hn2 : 2 ≤ n) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    0 < localCongruenceFactor hσ H T n 𝔭 := by
  have hq2 : (2 : ℚ) ≤ Ideal.absNorm 𝔭.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
    exact_mod_cast this
  by_cases hT : 𝔭 ∈ T
  · rw [localCongruenceFactor_of_mem hσ H n hT]
    have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1) := by
      calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℚ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1) := by gcongr
    have hinv : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1))⁻¹ ≤ (2 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) hpow
    have habs : |(-1 : ℚ) ^ (n - 1) * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1))⁻¹| ≤ 2⁻¹ := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
      exact hinv
    linarith [(abs_le.mp habs).2]
  · by_cases hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E
    · rw [localCongruenceFactor_of_ramified hσ H n hT hram]
      dsimp only
      set ε : ℚ := (((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ (n / 2) *
        (cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℤ) : ℚ)
      have hε_abs : |ε| = 1 := by
        dsimp only [ε]
        push_cast
        rw [abs_mul, abs_pow, abs_intUnits_eq_one_pmi, one_pow, one_mul, abs_intUnits_eq_one_pmi]
      split_ifs with hev
      · have hk1 : 1 ≤ n / 2 := by omega
        have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n / 2) := by
          calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℚ) ^ (n / 2) := pow_le_pow_right₀ (by norm_num) hk1
            _ ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n / 2) := by gcongr
        have habs : |ε * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n / 2))⁻¹| ≤ 2⁻¹ := by
          rw [abs_mul, hε_abs, one_mul, abs_of_pos (by positivity)]
          exact inv_anti₀ (by norm_num) hpow
        linarith [(abs_le.mp habs).2]
      · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
        obtain ⟨r, rfl⟩ := hodd
        have hr1 : 1 ≤ r := by omega
        have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
        rw [hdiv]
        have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ r := by
          calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℚ) ^ r := pow_le_pow_right₀ (by norm_num) hr1
            _ ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ r := by gcongr
        have habs : |ε * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ r)⁻¹| ≤ 2⁻¹ := by
          rw [abs_mul, hε_abs, one_mul, abs_of_pos (by positivity)]
          exact inv_anti₀ (by norm_num) hpow
        linarith [(abs_le.mp habs).1]
    · rw [localCongruenceFactor_of_unramified hσ H n hT hram]
      have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n := by gcongr
      have hq_pos : (0 : ℚ) < (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n := by linarith
      have hχ : |(cmPrimeChar F E 𝔭 : ℚ)| ≤ 1 := by exact_mod_cast abs_cmPrimeChar_le_one F E 𝔭
      have habs : |(cmPrimeChar F E 𝔭 : ℚ) ^ n * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n)⁻¹| ≤ 2⁻¹ := by
        rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hq_pos)]
        calc |(cmPrimeChar F E 𝔭 : ℚ)| ^ n * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n)⁻¹
            ≤ 1 ^ n * (2 : ℚ)⁻¹ :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hχ n)
                (inv_anti₀ (by norm_num) hpow) (inv_nonneg.mpr hq_pos.le) (by norm_num)
          _ = 2⁻¹ := by norm_num
      linarith [(abs_le.mp habs).2]

private theorem finite_prime_product_ratio_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : IsOddInert F E T) {n : ℕ} (hn2 : 2 ≤ n) :
    (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
      (∏ 𝔭 ∈ badModulusFinset F E T,
        (if Even n then 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))
         else 1 - (cmPrimeChar F E 𝔭 : ℂ) * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))) /
        (localCongruenceFactor hσ H T n 𝔭 : ℂ)) *
      (quasiDualFactor F T (n - 1) : ℂ) *
      cmVolFactorA F E n 0 =
    (quasiDualFactor F T n : ℂ) * stepVolFactor hσ H n 0 := by
  classical
  let fNum : HeightOneSpectrum (𝓞 F) → ℂ := fun 𝔭 ↦
    if Even n then 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))
    else 1 - (cmPrimeChar F E 𝔭 : ℂ) * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))
  let fRat : HeightOneSpectrum (𝓞 F) → ℂ := fun 𝔭 ↦
    fNum 𝔭 / (localCongruenceFactor hσ H T n 𝔭 : ℂ)
  have hdisj : Disjoint T (TauCeti.NumberField.ramifiedSupport F E) :=
    Finset.disjoint_left.mpr fun 𝔮 h𝔮 ↦
      ((isInertPrime_def F E 𝔮).mp
        (((isOddInert_def F E T).mp hT 𝔮 h𝔮).2)).1
  have hsub_T : T ⊆ badModulusFinset F E T := fun 𝔮 h𝔮 ↦ mem_badModulusFinset.mpr (Or.inr h𝔮)
  have hsub_ram : TauCeti.NumberField.ramifiedSupport F E ⊆ badModulusFinset F E T :=
    fun 𝔭 h𝔭 ↦ mem_badModulusFinset.mpr (Or.inl (Or.inl h𝔭))
  have hsub_union : T ∪ TauCeti.NumberField.ramifiedSupport F E ⊆ badModulusFinset F E T :=
    Finset.union_subset hsub_T hsub_ram
  have hrem_one : ∀ 𝔭 ∈ badModulusFinset F E T \ (T ∪ TauCeti.NumberField.ramifiedSupport F E),
      fRat 𝔭 = 1 := fun 𝔭 h𝔭 ↦ by
    obtain ⟨_, hnot_u⟩ := Finset.mem_sdiff.mp h𝔭
    have hnot_T : 𝔭 ∉ T := fun h ↦ hnot_u (Finset.mem_union_left _ h)
    have hnot_ram : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E :=
      fun h ↦ hnot_u (Finset.mem_union_right _ h)
    have hlcf_ne : (localCongruenceFactor hσ H T n 𝔭 : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (localCongruenceFactor_pos hσ H T hn2 𝔭).ne'
    dsimp only [fRat, fNum]
    rw [div_eq_one_iff_eq hlcf_ne, localCongruenceFactor_of_unramified hσ H n hnot_T hnot_ram]
    have hcpow : (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ)) =
        ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ n)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
    have hχ_pm : cmPrimeChar F E 𝔭 = -1 ∨ cmPrimeChar F E 𝔭 = 1 := by
      rcases unramified_prime_inert_or_split F E 𝔭 hnot_ram with hin | hsp
      · exact Or.inl (cmPrimeChar_of_inert hin)
      · exact Or.inr (cmPrimeChar_of_split hsp)
    push_cast
    rw [hcpow]
    split_ifs with hev
    · obtain ⟨k, rfl⟩ := hev
      have hsq : (cmPrimeChar F E 𝔭 : ℂ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]
        rcases hχ_pm with h1 | h1
        · simp [h1]
        · simp [h1]
      rw [hsq, one_mul]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      have hp : (cmPrimeChar F E 𝔭 : ℂ) ^ n = (cmPrimeChar F E 𝔭 : ℂ) := by
        rcases hχ_pm with h1 | h1
        · simp [h1, hodd.neg_one_pow]
        · simp [h1]
      rw [hp]
  have hsplit_S₀ : ∏ 𝔭 ∈ badModulusFinset F E T, fRat 𝔭 =
      (∏ 𝔮 ∈ T, fRat 𝔮) * ∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, fRat 𝔭 := by
    rw [← Finset.prod_sdiff hsub_union, Finset.prod_eq_one hrem_one, one_mul,
      Finset.prod_union hdisj]
  have hT_prod : (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
      (∏ 𝔮 ∈ T, fRat 𝔮) * (quasiDualFactor F T (n - 1) : ℂ) =
      (quasiDualFactor F T n : ℂ) := by
    rw [quasiDualFactor_def, quasiDualFactor_def]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun 𝔮 h𝔮 ↦ ?_
    have hinert : IsInertPrime F E 𝔮 :=
      ((isOddInert_def F E T).mp hT 𝔮 h𝔮).2
    have hχ : cmPrimeChar F E 𝔮 = -1 := cmPrimeChar_of_inert hinert
    have hlcf_ne : (localCongruenceFactor hσ H T n 𝔮 : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (localCongruenceFactor_pos hσ H T hn2 𝔮).ne'
    have hfNum_eq : fNum 𝔮 =
        1 - (-1 : ℂ) ^ n * ((Ideal.absNorm 𝔮.asIdeal : ℂ) ^ n)⁻¹ := by
      dsimp only [fNum]
      rw [hχ, Complex.cpow_neg, Complex.cpow_natCast]
      split_ifs with hev
      · rw [hev.neg_one_pow, one_mul]
      · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
        rw [hodd.neg_one_pow]
        push_cast
        rfl
    dsimp only [fRat]
    rw [hfNum_eq]
    rw [localCongruenceFactor_of_mem hσ H n h𝔮] at hlcf_ne ⊢
    push_cast at hlcf_ne ⊢
    set q : ℂ := (Ideal.absNorm 𝔮.asIdeal : ℂ)
    set A : ℂ := 1 - (-1 : ℂ) ^ n * (q ^ n)⁻¹
    set B : ℂ := 1 - (-1 : ℂ) ^ (n - 1) * (q ^ (n - 1))⁻¹
    have hpow_q : q * q ^ (n - 1 - 1) = q ^ (n - 1) := by
      rw [← pow_succ', show n - 1 - 1 + 1 = n - 1 by omega]
    calc q * (A / B) * (q ^ (n - 1 - 1) * B / (1 + q⁻¹))
        = (q * q ^ (n - 1 - 1)) * A * (B / B) / (1 + q⁻¹) := by ring
      _ = q ^ (n - 1) * A / (1 + q⁻¹) := by rw [hpow_q, div_self hlcf_ne, mul_one]
  have hram_prod : (∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, fRat 𝔭) *
      cmVolFactorA F E n 0 = stepVolFactor hσ H n 0 := by
    rw [stepVolFactor_def, ite_eq_right (by omega : ¬ n ≤ 1), mul_comm]
    split_ifs with hev
    · congr 1
      refine Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
      have hnot_T : 𝔭 ∉ T := Finset.disjoint_right.mp hdisj h𝔭
      have hlcf_ne : (localCongruenceFactor hσ H T n 𝔭 : ℂ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (localCongruenceFactor_pos hσ H T hn2 𝔭).ne'
      dsimp only [fRat, fNum]
      rw [ite_eq_left hev]
      rw [localCongruenceFactor_of_ramified hσ H n hnot_T h𝔭] at hlcf_ne ⊢
      dsimp only at hlcf_ne ⊢
      rw [ite_eq_left hev] at hlcf_ne ⊢
      push_cast at hlcf_ne ⊢
      obtain ⟨r, rfl⟩ := hev
      have hdiv : (r + r) / 2 = r := by omega
      rw [hdiv] at hlcf_ne ⊢
      have hu_sq : (((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ r *
          ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ)) ^ 2 = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]
        have h1 : ((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ 2 = 1 := by
          exact_mod_cast intUnits_sq_one_pmi _
        have h2 : ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ) ^ 2 = 1 := by
          exact_mod_cast intUnits_sq_one_pmi _
        rw [h1, h2, one_pow, mul_one]
      have hcpow1 : (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-((r + r : ℕ) : ℂ)) =
          (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ r)⁻¹) ^ 2 := by
        rw [Complex.cpow_neg, Complex.cpow_natCast, ← two_mul, mul_comm 2 r, pow_mul, inv_pow]
      have hcpow2 : (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(0 : ℂ) - ((r + r : ℕ) : ℂ) / 2) =
          ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ r)⁻¹ := by
        have hexp : -(0 : ℂ) - ((r + r : ℕ) : ℂ) / 2 = -(r : ℂ) := by
          push_cast
          ring
        rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]
      rw [hcpow1, hcpow2, div_eq_iff hlcf_ne]
      generalize (((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) : ℂ) ^ r *
        ((cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℂ)) = u at hu_sq ⊢
      linear_combination (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ r)⁻¹ ^ 2) * hu_sq
    · congr 1
      refine Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
      have hnot_T : 𝔭 ∉ T := Finset.disjoint_right.mp hdisj h𝔭
      dsimp only [fRat, fNum]
      rw [ite_eq_right hev, cmPrimeChar_of_ramified h𝔭, Int.cast_zero, zero_mul, sub_zero,
        localCongruenceFactor_of_ramified hσ H n hnot_T h𝔭]
      dsimp only
      rw [ite_eq_right hev, one_div]
      push_cast
      congr 1
      have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      obtain ⟨r, rfl⟩ := hodd
      have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
      have hdiv2 : (2 * r + 1) / 2 = r := by omega
      have hexp : -(0 : ℂ) + (1 - ((2 * r + 1 : ℕ) : ℂ)) / 2 = -(r : ℂ) := by
        push_cast
        ring
      rw [hdiv, hdiv2, hexp, Complex.cpow_neg, Complex.cpow_natCast]
  calc (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
        (∏ 𝔭 ∈ badModulusFinset F E T, fRat 𝔭) *
        (quasiDualFactor F T (n - 1) : ℂ) * cmVolFactorA F E n 0
      = ((∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
          (∏ 𝔮 ∈ T, fRat 𝔮) * (quasiDualFactor F T (n - 1) : ℂ)) *
        ((∏ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, fRat 𝔭) *
          cmVolFactorA F E n 0) := by
            rw [hsplit_S₀]
            ring
    _ = (quasiDualFactor F T n : ℂ) * stepVolFactor hσ H n 0 := by rw [hT_prod, hram_prod]

private theorem archimedean_discr_L_ratio_eq (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] {n : ℕ} (hn1 : 1 ≤ n) :
    (((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) *
      (((n : ℂ) ^ Module.finrank ℚ F)⁻¹) * cmUnitaryLFunc F E n n) /
    ((((2 * (Real.pi : ℂ)) ^ n / (Nat.factorial n : ℂ)) ^ Module.finrank ℚ F) *
      (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2))) =
    cmVolFactorA F E n 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  set dF : ℕ := Module.finrank ℚ F
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdE_inv : (((NumberField.discr E).natAbs : ℂ) ^ (-((m + 1 : ℕ) : ℂ) / 2))⁻¹ =
      ((NumberField.discr E).natAbs : ℂ) ^ (((m + 1 : ℕ) : ℂ) / 2) := by
    rw [← Complex.cpow_neg]
    congr 1
    ring
  have hGamma : Complex.Gamma ((0 : ℂ) + ((m + 1 : ℕ) : ℂ)) = (Nat.factorial m : ℂ) := by
    rw [zero_add, Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial m]
  have hfact_pow : ((Nat.factorial (m + 1) : ℂ) ^ dF) *
      ((((m + 1 : ℕ) : ℂ) ^ dF)⁻¹) = (Nat.factorial m : ℂ) ^ dF := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, mul_comm (((m + 1 : ℕ) : ℂ) ^ dF),
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm1_ne), mul_one]
  have hpi_pow : (2 : ℂ) ^ ((m + 1) * dF) *
      (Real.pi : ℂ) ^ (((0 : ℂ) + ((m + 1 : ℕ) : ℂ)) * (dF : ℂ)) =
      ((2 * (Real.pi : ℂ)) ^ (m + 1)) ^ dF := by
    have hexp : ((0 : ℂ) + ((m + 1 : ℕ) : ℂ)) * (dF : ℂ) = (((m + 1) * dF : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_natCast, ← mul_pow, pow_mul]
  have h2z : (2 : ℂ) * 0 + ((m + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by ring
  have hdef := cmVolFactorA_def F E (m + 1) 0
  rw [hGamma, hpi_pow, h2z] at hdef
  rw [hdef, div_eq_mul_inv (a := (((NumberField.discr F).natAbs : ℂ) ^ _ * _ * _)),
    mul_inv, hdE_inv, div_pow, inv_div]
  calc (((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) *
          ((((m + 1 : ℕ) : ℂ) ^ dF)⁻¹) * cmUnitaryLFunc F E (m + 1) ((m + 1 : ℕ) : ℂ)) *
        (((Nat.factorial (m + 1) : ℂ) ^ dF / ((2 * (Real.pi : ℂ)) ^ (m + 1)) ^ dF) *
          ((NumberField.discr E).natAbs : ℂ) ^ (((m + 1 : ℕ) : ℂ) / 2))
      = (((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) *
          ((NumberField.discr E).natAbs : ℂ) ^ (((m + 1 : ℕ) : ℂ) / 2) *
          (((Nat.factorial (m + 1) : ℂ) ^ dF) * ((((m + 1 : ℕ) : ℂ) ^ dF)⁻¹)) *
          cmUnitaryLFunc F E (m + 1) ((m + 1 : ℕ) : ℂ)) /
          (((2 * (Real.pi : ℂ)) ^ (m + 1)) ^ dF) := by ring
    _ = _ := by rw [hfact_pow]

private theorem tendsto_finset_sum_nhds {α ι : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end AlgebraicHelpers

/-! ### 2. Product-Disc Finiteness, Double-Counting, and Side-A / Side-B Limit Equality -/

section DoubleCountingAndLimits

private def productDiscVectorSubtype {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V]
    (H : CMHermitianSpace F E σ V) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (L' : Submodule (𝓞 E) V) (m : ℕ) : Type _ :=
  {x : L' // (∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧
      H.quadFForm x.1 = algebraMap (𝓞 F) F t) ∧
    ∀ w : InfinitePlace F, w (H.quadFForm x.1) ≤ (m : ℝ) ^ 2}

private theorem finite_shifted_productDisc_coset
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice L') (hint : L' ≤ cmHermitianDual H L')
    {L'₀ : Submodule (𝓞 E) V} (hsub : L'₀ ≤ L') (hfull₀ : IsFullOELattice L'₀)
    (x₀ : V) (m : ℕ) (hN_dual : 0 < Nat.card (↥(cmHermitianDual H L') ⧸
      L'.comap (cmHermitianDual H L').subtype))
    (hN_sub : 0 < Nat.card (↥L' ⧸ L'₀.comap L'.subtype)) :
    Finite {z : L'₀ // ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (m : ℝ) ^ 2} := by
  have htend := tendsto_card_productDisc_coset_div_pow hσ H hpos hn1 hn L' hfull hint L'₀ hsub
    hfull₀ x₀
  have hdE_pos : (0 : ℝ) < (NumberField.discr E).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
  have hlim_pos : 0 < (((Nat.card (↥L' ⧸ L'₀.comap L'.subtype) : ℝ) *
      Real.sqrt (Nat.card (↥(cmHermitianDual H L') ⧸
        L'.comap (cmHermitianDual H L').subtype) : ℝ))⁻¹ *
      ((2 * Real.pi) ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F *
      (((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2))) := by
    have : (0 : ℝ) < Nat.card (↥L' ⧸ L'₀.comap L'.subtype) := Nat.cast_pos.mpr hN_sub
    have : (0 : ℝ) < Nat.card (↥(cmHermitianDual H L') ⧸
        L'.comap (cmHermitianDual H L').subtype) := Nat.cast_pos.mpr hN_dual
    positivity
  have hev := (tendsto_order.mp htend).1 0 hlim_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let k : ℕ := max m K
  have hk_pos := hK k (le_max_right m K)
  have hcard_ne : Nat.card {z : L'₀ //
      ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (k : ℝ) ^ 2} ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero, zero_div] at hk_pos
    exact lt_irrefl 0 hk_pos
  have _ : Finite {z : L'₀ //
      ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (k : ℝ) ^ 2} :=
    Nat.finite_of_card_ne_zero hcard_ne
  have hmk : (m : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have hle : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left m K)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact Finite.of_injective
    (fun z : {z : L'₀ // ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (m : ℝ) ^ 2} ↦
      (⟨z.1, fun w ↦ (z.2 w).trans hmk⟩ :
        {z : L'₀ // ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (k : ℝ) ^ 2}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private theorem natCard_productDiscVectorSubtype_eq_finsum_cosets
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice L')
    (hqsd : IsQuasiUnimodular H T L') (m : ℕ) :
    let L'₀ : Submodule (𝓞 E) V :=
      Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L'
    Nat.card (productDiscVectorSubtype H T L' m) =
      ∑ᶠ q : {q : ↥L' ⧸ L'₀.comap L'.subtype // ∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧
          H.quadFForm q.out.1 = algebraMap (𝓞 F) F t},
        Nat.card {z : L'₀ //
          ∀ w : InfinitePlace F, w (H.quadFForm (q.1.out.1 + z.1)) ≤ (m : ℝ) ^ 2} := by
  classical
  dsimp only
  have hint : L' ≤ cmHermitianDual H L' := ((isQuasiUnimodular_def H T L').mp hqsd).1
  set L'₀ : Submodule (𝓞 E) V :=
    Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (badModulusIdeal F E T) • L'
  have hle : L'₀ ≤ L' := Submodule.smul_le.mpr fun r _ x hx ↦ L'.smul_mem r hx
  have hfull₀ : IsFullOELattice L'₀ :=
    isFullOELattice_ideal_map_smul (badModulusIdeal_ne_bot F E T) hfull
  let Q := ↥L' ⧸ L'₀.comap L'.subtype
  let GoodQ := {q : Q // ∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧
    H.quadFForm q.out.1 = algebraMap (𝓞 F) F t}
  have hN_sub : 0 < Nat.card Q := by
    rw [natCard_quotient_badModulusIdeal_smul_eq T hn hfull]
    have hM_pos : 0 < Ideal.absNorm (badModulusIdeal F E T) :=
      Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr (badModulusIdeal_ne_bot F E T))
    exact pow_pos hM_pos _
  have hN_dual :
      0 < Nat.card (↥(cmHermitianDual H L') ⧸ L'.comap (cmHermitianDual H L').subtype) := by
    rw [natCard_cmHermitianDual_quotient_of_isQuasiUnimodular H hfull hqsd]
    exact Finset.prod_pos fun 𝔮 _ ↦ pow_pos (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮).pos 2
  have _ : Finite Q := Nat.finite_of_card_ne_zero hN_sub.ne'
  let _ : Fintype GoodQ := Fintype.ofFinite GoodQ
  have _ : ∀ q : GoodQ, Finite {z : L'₀ //
      ∀ w : InfinitePlace F, w (H.quadFForm (q.1.out.1 + z.1)) ≤ (m : ℝ) ^ 2} :=
    fun q ↦ finite_shifted_productDisc_coset hσ H hpos hn1 hn hfull hint hle hfull₀
      q.1.out.1 m hN_dual hN_sub
  have hfwd : ∀ (q : GoodQ) (z : L'₀),
      ∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧
        H.quadFForm (q.1.out.1 + z.1) = algebraMap (𝓞 F) F t := fun q z ↦ by
    have hsub : (q.1.out.1 + z.1) - q.1.out.1 ∈ L'₀ := by
      simpa only [add_sub_cancel_left] using z.2
    exact (exists_one_sub_mem_badModulusIdeal_iff_of_sub_mem hσ H T hint
      (L'.add_mem q.1.out.2 (hle z.2)) q.1.out.2 hsub).mpr q.2
  have hbwd_good : ∀ (x : L'),
      (∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧ H.quadFForm x.1 = algebraMap (𝓞 F) F t) →
      let q0 : Q := Submodule.Quotient.mk x
      (x.1 - q0.out.1 ∈ L'₀) ∧
        ∃ t : 𝓞 F, t - 1 ∈ badModulusIdeal F E T ∧ H.quadFForm q0.out.1 = algebraMap (𝓞 F) F t :=
    fun x hx_mod ↦ by
      let q0 : Q := Submodule.Quotient.mk x
      have hsub : x.1 - q0.out.1 ∈ L'₀ :=
        (Submodule.quotientRel_def (L'₀.comap L'.subtype)).mp
          (Quotient.exact (Quotient.out_eq q0).symm)
      exact ⟨hsub, (exists_one_sub_mem_badModulusIdeal_iff_of_sub_mem hσ H T hint
        x.2 q0.out.2 hsub).mp hx_mod⟩
  let e : (Σ q : GoodQ, {z : L'₀ //
      ∀ w : InfinitePlace F, w (H.quadFForm (q.1.out.1 + z.1)) ≤ (m : ℝ) ^ 2}) ≃
      productDiscVectorSubtype H T L' m :=
    { toFun := fun ⟨q, z⟩ ↦
        ⟨⟨q.1.out.1 + z.1.1, L'.add_mem q.1.out.2 (hle z.1.2)⟩, ⟨hfwd q z.1, z.2⟩⟩
      invFun := fun ⟨x, hx_mod, hx_bd⟩ ↦
        let q0 : Q := Submodule.Quotient.mk x
        ⟨⟨q0, (hbwd_good x hx_mod).2⟩,
          ⟨⟨x.1 - q0.out.1, (hbwd_good x hx_mod).1⟩,
            by simpa only [add_sub_cancel] using hx_bd⟩⟩
      left_inv := fun ⟨q, z⟩ ↦ by
        have hmk : (Submodule.Quotient.mk
            (⟨q.1.out.1 + z.1.1, L'.add_mem q.1.out.2 (hle z.1.2)⟩ : ↥L') : Q) = q.1 := by
          have h1 : (⟨q.1.out.1 + z.1.1, L'.add_mem q.1.out.2 (hle z.1.2)⟩ : ↥L') =
              q.1.out + ⟨z.1.1, hle z.1.2⟩ := rfl
          have hz0 : (Submodule.Quotient.mk (⟨z.1.1, hle z.1.2⟩ : ↥L') : Q) = 0 :=
            (Submodule.Quotient.mk_eq_zero (L'₀.comap L'.subtype)).mpr z.1.2
          rw [h1, Submodule.Quotient.mk_add, hz0, add_zero]
          exact Quotient.out_eq q.1
        refine Sigma.ext (Subtype.ext hmk) ?_
        dsimp only
        refine (Subtype.heq_iff_coe_eq (fun u ↦ ?_)).mpr ?_
        · rw [hmk]
        · ext1
          dsimp only
          rw [hmk]
          abel
      right_inv := fun ⟨x, _, _⟩ ↦
        Subtype.ext (Subtype.ext (by dsimp only
                                     abel)) }
  rw [← Nat.card_congr e, Nat.card_sigma, finsum_eq_sum_of_fintype]

private theorem natCard_productDiscVectorSubtype_eq_finsum_fibers
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    {L' : Submodule (𝓞 E) V} (hfull : IsFullOELattice L')
    (hqsd : IsQuasiUnimodular H T L') (m : ℕ) :
    Nat.card (productDiscVectorSubtype H T L' m) =
      ∑ᶠ t : congruenceProductDisc F E T m,
        Nat.card {x : L' // H.quadFForm x.1 = algebraMap (𝓞 F) F t.1} := by
  classical
  let _ : Fintype (congruenceProductDisc F E T m) :=
    (finite_congruenceProductDisc F E T m).fintype
  have hint : L' ≤ cmHermitianDual H L' := ((isQuasiUnimodular_def H T L').mp hqsd).1
  have hN_dual :
      0 < Nat.card (↥(cmHermitianDual H L') ⧸ L'.comap (cmHermitianDual H L').subtype) := by
    rw [natCard_cmHermitianDual_quotient_of_isQuasiUnimodular H hfull hqsd]
    exact Finset.prod_pos fun 𝔮 _ ↦ pow_pos (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮).pos 2
  have _ : Subsingleton (↥L' ⧸ L'.comap L'.subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun z _ ↦ z.2)
  have hN_self : 0 < Nat.card (↥L' ⧸ L'.comap L'.subtype) := Nat.card_pos
  have _ : Finite {z : L' //
      ∀ w : InfinitePlace F, w (H.quadFForm ((0 : V) + z.1)) ≤ (m : ℝ) ^ 2} :=
    finite_shifted_productDisc_coset hσ H hpos hn1 hn hfull hint le_rfl hfull 0 m hN_dual hN_self
  have _ : ∀ t : congruenceProductDisc F E T m,
      Finite {x : L' // H.quadFForm x.1 = algebraMap (𝓞 F) F t.1} := fun t ↦
    Finite.of_injective
      (fun x : {x : L' // H.quadFForm x.1 = algebraMap (𝓞 F) F t.1} ↦
        (⟨x.1, fun w ↦ by
            rw [zero_add, x.2]
            exact (mem_congruenceProductDisc.mp t.2).2.2 w⟩ :
          {z : L' // ∀ w : InfinitePlace F, w (H.quadFForm ((0 : V) + z.1)) ≤ (m : ℝ) ^ 2}))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have ht_pos_of_eq : ∀ (x : L') (t : 𝓞 F),
      t - 1 ∈ badModulusIdeal F E T → H.quadFForm x.1 = algebraMap (𝓞 F) F t →
      IsTotallyPositive (algebraMap (𝓞 F) F t) := fun x t ht1 hxeq ↦ by
    have ht0 : t ≠ 0 := ne_zero_of_one_sub_mem_badModulusIdeal (E := E) ht1
    have hx0 : x.1 ≠ 0 := fun h0 ↦ ht0 <| hinj <| by
      rw [← hxeq, h0, map_zero, map_zero]
    rw [← hxeq]
    exact (H.isTotallyPosDef_iff_isTotallyPositive_quadFForm hσ).mp hpos x.1 hx0
  let e : (Σ t : congruenceProductDisc F E T m,
      {x : L' // H.quadFForm x.1 = algebraMap (𝓞 F) F t.1}) ≃
      productDiscVectorSubtype H T L' m :=
    { toFun := fun ⟨t, x⟩ ↦
        have ht := (mem_congruenceProductDisc.mp t.2)
        ⟨x.1, ⟨⟨t.1, ht.1, x.2⟩, fun w ↦ by
          rw [x.2]
          exact ht.2.2 w⟩⟩
      invFun := fun ⟨x, hx_ex, hx_bd⟩ ↦
        let t0 : 𝓞 F := hx_ex.choose
        have ht0 := hx_ex.choose_spec
        ⟨⟨t0, mem_congruenceProductDisc.mpr
          ⟨ht0.1, ht_pos_of_eq x t0 ht0.1 ht0.2, fun w ↦ by
            rw [← ht0.2]
            exact hx_bd w⟩⟩,
          ⟨x, ht0.2⟩⟩
      left_inv := fun ⟨t, x⟩ ↦ by
        have hex : ∃ s : 𝓞 F, s - 1 ∈ badModulusIdeal F E T ∧
            H.quadFForm x.1.1 = algebraMap (𝓞 F) F s :=
          ⟨t.1, (mem_congruenceProductDisc.mp t.2).1, x.2⟩
        have ht_eq : hex.choose = t.1 := hinj (hex.choose_spec.2.symm.trans x.2)
        refine Sigma.ext (Subtype.ext ht_eq) ?_
        dsimp only
        refine (Subtype.heq_iff_coe_eq (fun u ↦ ?_)).mpr rfl
        change H.quadFForm u.1 = algebraMap (𝓞 F) F hex.choose ↔
          H.quadFForm u.1 = algebraMap (𝓞 F) F t.1
        rw [ht_eq]
      right_inv := fun ⟨x, _, _⟩ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_sigma, finsum_eq_sum_of_fintype]

private theorem tendsto_productDisc_sideA
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice L) (hqsd : IsQuasiUnimodular H T L) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (((∑ᶠ c : CMHermitianGenusClass H L,
            (Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℚ) /
              (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) /
          (((m : ℝ) ^ (2 * n * Module.finrank ℚ F) : ℝ) : ℂ))
      Filter.atTop
      (nhds
        ((cmHermitianGenusMass H L : ℂ) *
          ((Ideal.absNorm (badModulusIdeal F E T) : ℂ)⁻¹ *
            (∏ 𝔭 ∈ badModulusFinset F E T, (localCongruenceFactor hσ H T n 𝔭 : ℂ)) *
            (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ))⁻¹ *
            (((2 * (Real.pi : ℂ)) ^ n / (Nat.factorial n : ℂ)) ^ Module.finrank ℚ F) *
            (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2))))) := by
  classical
  have _ : Finite (CMHermitianGenusClass H L) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos L hfull
  let _ : Fintype (CMHermitianGenusClass H L) := Fintype.ofFinite _
  set M₀ : Ideal (𝓞 F) := badModulusIdeal F E T
  have hM₀_ne : M₀ ≠ ⊥ := badModulusIdeal_ne_bot F E T
  have hM₀_pos : (0 : ℝ) < Ideal.absNorm M₀ :=
    Nat.cast_pos.mpr <| Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hM₀_ne)
  set C_lat_R : ℝ :=
    (Ideal.absNorm M₀ : ℝ)⁻¹ *
      ((∏ 𝔭 ∈ badModulusFinset F E T, localCongruenceFactor hσ H T n 𝔭 : ℚ) : ℝ) *
      (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℝ))⁻¹ *
      (((2 * Real.pi) ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F) *
      (((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2))
  have hper_class : ∀ c : CMHermitianGenusClass H L,
      Filter.Tendsto
        (fun m : ℕ ↦
          ((Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℕ) : ℝ) /
            ((m : ℝ) ^ (2 * n * Module.finrank ℚ F)))
        Filter.atTop (nhds C_lat_R) := fun c ↦ by
    let L' : Submodule (𝓞 E) V := c.out.1
    have hgen : InSameCMHermitianGenus H L L' := c.out.2
    have hfull' : IsFullOELattice L' :=
      isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hgen
    have hqsd' : IsQuasiUnimodular H T L' :=
      isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd hgen
    have hint' : L' ≤ cmHermitianDual H L' := ((isQuasiUnimodular_def H T L').mp hqsd').1
    let L'₀ : Submodule (𝓞 E) V := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) M₀ • L'
    have hsub₀ : L'₀ ≤ L' := Submodule.smul_le.mpr fun r _ x hx ↦ L'.smul_mem r hx
    have hfull₀ : IsFullOELattice L'₀ := isFullOELattice_ideal_map_smul hM₀_ne hfull'
    let Q := ↥L' ⧸ L'₀.comap L'.subtype
    let GoodQ := {q : Q // ∃ t : 𝓞 F, t - 1 ∈ M₀ ∧
      H.quadFForm q.out.1 = algebraMap (𝓞 F) F t}
    have _ : Finite Q := Nat.finite_of_card_ne_zero <| by
      rw [natCard_quotient_badModulusIdeal_smul_eq T hn hfull']
      exact pow_ne_zero _ (Nat.pos_of_ne_zero (by exact_mod_cast hM₀_pos.ne')).ne'
    let _ : Fintype GoodQ := Fintype.ofFinite GoodQ
    set N_dual : ℕ := Nat.card (↥(cmHermitianDual H L') ⧸ L'.comap (cmHermitianDual H L').subtype)
    set N_sub : ℕ := Nat.card Q
    have hN_sub : N_sub = (Ideal.absNorm M₀) ^ (2 * n) :=
      natCard_quotient_badModulusIdeal_smul_eq T hn hfull'
    have hN_dual : N_dual = ∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal) ^ 2 :=
      natCard_cmHermitianDual_quotient_of_isQuasiUnimodular H hfull' hqsd'
    have hsqrt_dual : Real.sqrt (N_dual : ℝ) = ∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℝ) := by
      rw [hN_dual, Nat.cast_prod]
      have hsq : (∏ 𝔮 ∈ T, ((Ideal.absNorm 𝔮.asIdeal) ^ 2 : ℕ) : ℝ) =
          (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℝ)) ^ 2 := by
        push_cast
        rw [Finset.prod_pow]
      rw [hsq, Real.sqrt_sq (Finset.prod_nonneg fun 𝔮 _ ↦ Nat.cast_nonneg _)]
    have hcard_good : ((Fintype.card GoodQ : ℕ) : ℝ) =
        (Ideal.absNorm M₀ : ℝ) ^ (2 * n - 1) *
          ((∏ 𝔭 ∈ badModulusFinset F E T, localCongruenceFactor hσ H T n 𝔭 : ℚ) : ℝ) := by
      have hq := natCard_unitNormCosets_badModulusIdeal_eq hσ hndyad H hn1 hn hT hfull' hqsd'
      rw [Nat.card_eq_fintype_card] at hq
      exact_mod_cast hq
    set C_coset : ℝ :=
      (((N_sub : ℝ) * Real.sqrt (N_dual : ℝ))⁻¹ *
        ((2 * Real.pi) ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F *
        (((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2)))
    have hsum_eq : ∀ m : ℕ,
        ((Nat.card (productDiscVectorSubtype H T L' m) : ℕ) : ℝ) /
          ((m : ℝ) ^ (2 * n * Module.finrank ℚ F)) =
        ∑ q : GoodQ,
          ((Nat.card {z : L'₀ //
              ∀ w : InfinitePlace F, w (H.quadFForm (q.1.out.1 + z.1)) ≤ (m : ℝ) ^ 2} : ℕ) : ℝ) /
            ((m : ℝ) ^ (2 * n * Module.finrank ℚ F)) := fun m ↦ by
      rw [natCard_productDiscVectorSubtype_eq_finsum_cosets hσ H hpos hn1 hn hfull' hqsd' m,
        finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_div]
    rw [funext hsum_eq]
    have htend := tendsto_finset_sum_nhds (Finset.univ : Finset GoodQ) fun q _ ↦
      tendsto_card_productDisc_coset_div_pow hσ H hpos hn1 hn L' hfull' hint' L'₀ hsub₀ hfull₀
        q.1.out.1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htend
    have hC_eq : (Fintype.card GoodQ : ℝ) * C_coset = C_lat_R := by
      dsimp only [C_coset, C_lat_R]
      rw [hcard_good, hN_sub, hsqrt_dual, Nat.cast_pow, mul_inv]
      have hM_pow : (Ideal.absNorm M₀ : ℝ) ^ (2 * n - 1) *
          ((Ideal.absNorm M₀ : ℝ) ^ (2 * n))⁻¹ = (Ideal.absNorm M₀ : ℝ)⁻¹ := by
        have hsplit : (Ideal.absNorm M₀ : ℝ) ^ (2 * n) =
            (Ideal.absNorm M₀ : ℝ) ^ (2 * n - 1) * (Ideal.absNorm M₀ : ℝ) := by
          rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
        rw [hsplit, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hM₀_pos.ne'), one_mul]
      linear_combination
        (((∏ 𝔭 ∈ badModulusFinset F E T, localCongruenceFactor hσ H T n 𝔭 : ℚ) : ℝ) *
          (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℝ))⁻¹ *
          (((2 * Real.pi) ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F) *
          (((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2))) * hM_pow
    rwa [hC_eq] at htend
  have htend_R : Filter.Tendsto
      (fun m : ℕ ↦
        (∑ c : CMHermitianGenusClass H L,
          ((cmGenusClassAutCard H L c : ℝ)⁻¹ *
            (((Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℕ) : ℝ) /
              ((m : ℝ) ^ (2 * n * Module.finrank ℚ F))))))
      Filter.atTop
      (nhds ((∑ c : CMHermitianGenusClass H L, (cmGenusClassAutCard H L c : ℝ)⁻¹) * C_lat_R)) := by
    rw [Finset.sum_mul]
    exact tendsto_finset_sum_nhds Finset.univ fun c _ ↦ (hper_class c).const_mul _
  have htend_C := (Complex.continuous_ofReal.continuousAt.tendsto).comp htend_R
  have hfun_eq : (fun m : ℕ ↦
      (((∑ᶠ c : CMHermitianGenusClass H L,
          (Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℚ) /
            (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) /
        (((m : ℝ) ^ (2 * n * Module.finrank ℚ F) : ℝ) : ℂ)) =
      (Complex.ofReal ∘ fun m : ℕ ↦
        ∑ c : CMHermitianGenusClass H L,
          ((cmGenusClassAutCard H L c : ℝ)⁻¹ *
            (((Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℕ) : ℝ) /
              ((m : ℝ) ^ (2 * n * Module.finrank ℚ F))))) := by
    ext m
    rw [Function.comp_apply, finsum_eq_sum_of_fintype]
    have hrat_real : (((∑ x : CMHermitianGenusClass H L,
        (Nat.card (productDiscVectorSubtype H T x.out.1 m) : ℚ) /
          (cmGenusClassAutCard H L x : ℚ)) : ℚ) : ℂ) =
        (((∑ x : CMHermitianGenusClass H L,
          (Nat.card (productDiscVectorSubtype H T x.out.1 m) : ℝ) /
            (cmGenusClassAutCard H L x : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hrat_real, ← Complex.ofReal_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hlim_eq : ((((∑ c : CMHermitianGenusClass H L, (cmGenusClassAutCard H L c : ℝ)⁻¹) *
      C_lat_R) : ℝ) : ℂ) =
      (cmHermitianGenusMass H L : ℂ) *
        ((Ideal.absNorm M₀ : ℂ)⁻¹ *
          (∏ 𝔭 ∈ badModulusFinset F E T, (localCongruenceFactor hσ H T n 𝔭 : ℂ)) *
          (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ))⁻¹ *
          (((2 * (Real.pi : ℂ)) ^ n / (Nat.factorial n : ℂ)) ^ Module.finrank ℚ F) *
          (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2))) := by
    dsimp only [C_lat_R]
    have hmass : (cmHermitianGenusMass H L : ℂ) =
        (((∑ c : CMHermitianGenusClass H L, (cmGenusClassAutCard H L c : ℝ)⁻¹) : ℝ) : ℂ) := by
      rw [cmHermitianGenusMass_eq_sum_of_fintype]
      push_cast
      rfl
    have hcpow : (((((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2)) : ℝ) : ℂ) =
        (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2)) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      rfl
    rw [hmass, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, hcpow]
    push_cast
    rfl
  rw [hfun_eq, ← hlim_eq]
  exact htend_C

private theorem cmHermitianGenusMass_quasiSelfDual_step
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice L) (hqsd : IsQuasiUnimodular H T L)
    (hFiber : ∀ {t : 𝓞 F}, t - 1 ∈ badModulusIdeal F E T →
      IsTotallyPositive (algebraMap (𝓞 F) F t) →
      (((∑ᶠ c : CMHermitianGenusClass H L,
          (Nat.card {x : c.out.1 // H.quadFForm x.1 = algebraMap (𝓞 F) F t} : ℚ) /
            (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) =
        (quasiDualFactor F T (n - 1) : ℂ) *
          (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
            cmVolFactorProd F E hσ H (n - 1) 0) *
          ((Ideal.absNorm (Ideal.span {t}) : ℂ) ^ (n - 1) *
            ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t ∈ (I : Ideal (𝓞 F))},
              (cmIdealChar F E I.1 : ℂ) ^ n *
                ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹)) :
    (cmHermitianGenusMass H L : ℂ) =
      (quasiDualFactor F T n : ℂ) *
        (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
          cmVolFactorProd F E hσ H n 0) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have _ : Finite (CMHermitianGenusClass H L) :=
    finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos L hfull
  let _ : Fintype (CMHermitianGenusClass H L) := Fintype.ofFinite _
  set M₀ : Ideal (𝓞 F) := badModulusIdeal F E T
  set MassPrev : ℂ :=
    (quasiDualFactor F T (n - 1) : ℂ) *
      (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
        cmVolFactorProd F E hσ H (n - 1) 0)
  have hdouble : ∀ m : ℕ,
      (((∑ᶠ c : CMHermitianGenusClass H L,
          (Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℚ) /
            (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) =
      MassPrev *
        (∑ᶠ t : congruenceProductDisc F E T m,
          (Ideal.absNorm (Ideal.span {t.1}) : ℂ) ^ (n - 1) *
            ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t.1 ∈ (I : Ideal (𝓞 F))},
              (cmIdealChar F E I.1 : ℂ) ^ n *
                ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) := fun m ↦ by
    let _ : Fintype (congruenceProductDisc F E T m) :=
      (finite_congruenceProductDisc F E T m).fintype
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hper_c : ∀ c : CMHermitianGenusClass H L,
        (Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℚ) /
          (cmGenusClassAutCard H L c : ℚ) =
        ∑ t : congruenceProductDisc F E T m,
          (Nat.card {x : c.out.1 // H.quadFForm x.1 = algebraMap (𝓞 F) F t.1} : ℚ) /
            (cmGenusClassAutCard H L c : ℚ) := fun c ↦ by
      have hfull' : IsFullOELattice c.out.1 :=
        isFullOELattice_of_inSameCMHermitianGenus hσ H hfull c.out.2
      have hqsd' : IsQuasiUnimodular H T c.out.1 :=
        isQuasiUnimodular_of_inSameCMHermitianGenus hσ H hfull hqsd c.out.2
      rw [natCard_productDiscVectorSubtype_eq_finsum_fibers hσ H hpos hn1 hn hfull' hqsd' m,
        finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_div]
    simp_rw [hper_c]
    rw [Finset.sum_comm, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_mem := mem_congruenceProductDisc.mp t.2
    have hfib := hFiber ht_mem.1 ht_mem.2.1
    rw [finsum_eq_sum_of_fintype] at hfib
    exact hfib
  have htendA := tendsto_productDisc_sideA hσ hndyad H hpos hn1 hn hT L hfull hqsd
  have htendB_raw := (tendsto_sum_productDisc_divisor_div_pow F E hn2 T).const_mul MassPrev
  have hfun_B : (fun m : ℕ ↦
      MassPrev *
        ((∑ᶠ t : congruenceProductDisc F E T m,
          (Ideal.absNorm (Ideal.span {t.1}) : ℂ) ^ (n - 1) *
            ∑ᶠ I : {I : (Ideal (𝓞 F))⁰ // t.1 ∈ (I : Ideal (𝓞 F))},
              (cmIdealChar F E I.1 : ℂ) ^ n *
                ((Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ (n - 1))⁻¹) /
          (((m : ℝ) ^ (2 * n * Module.finrank ℚ F) : ℝ) : ℂ))) =
      (fun m : ℕ ↦
        (((∑ᶠ c : CMHermitianGenusClass H L,
            (Nat.card (productDiscVectorSubtype H T c.out.1 m) : ℚ) /
              (cmGenusClassAutCard H L c : ℚ)) : ℚ) : ℂ) /
          (((m : ℝ) ^ (2 * n * Module.finrank ℚ F) : ℝ) : ℂ)) := by
    ext m
    rw [← mul_div_assoc, ← hdouble m]
  rw [hfun_B] at htendB_raw
  have hlim_eq := tendsto_nhds_unique htendA htendB_raw
  rw [tsum_cmIdealChar_pow_primeTo_badModulus_eq F E hn2 T] at hlim_eq
  have hM₀_ne_C : (Ideal.absNorm M₀ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr <| (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (badModulusIdeal_ne_bot F E T))).ne'
  have hlcf_prod_ne : (∏ 𝔭 ∈ badModulusFinset F E T, (localCongruenceFactor hσ H T n 𝔭 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun 𝔭 _ ↦
      Rat.cast_ne_zero.mpr (localCongruenceFactor_pos hσ H T hn2 𝔭).ne'
  have hT_prod_ne : (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun 𝔮 _ ↦
      Nat.cast_ne_zero.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮).pos.ne'
  have harch_ne : (((2 * (Real.pi : ℂ)) ^ n / (Nat.factorial n : ℂ)) ^ Module.finrank ℚ F) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero
      (pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  have hdE_ne : (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2)) ≠ 0 := by
    rw [ne_eq, Complex.cpow_eq_zero_iff, Nat.cast_eq_zero]
    exact fun ⟨h0, _⟩ ↦ (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)).ne' h0
  let fNum : HeightOneSpectrum (𝓞 F) → ℂ := fun 𝔭 ↦
    if Even n then 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))
    else 1 - (cmPrimeChar F E 𝔭 : ℂ) * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))
  set A_arch : ℂ :=
    (((2 * (Real.pi : ℂ)) ^ n / (Nat.factorial n : ℂ)) ^ Module.finrank ℚ F) *
      (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2))
  have hA_arch_ne : A_arch ≠ 0 := mul_ne_zero harch_ne hdE_ne
  set B_arch : ℂ :=
    ((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) *
      (((n : ℂ) ^ Module.finrank ℚ F)⁻¹) * cmUnitaryLFunc F E n n
  have harch_id : B_arch = cmVolFactorA F E n 0 * A_arch :=
    (div_eq_iff hA_arch_ne).mp (archimedean_discr_L_ratio_eq F E hn1)
  have hfin_id : ((∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
        (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) *
      (quasiDualFactor F T (n - 1) : ℂ) * cmVolFactorA F E n 0 =
      (quasiDualFactor F T n : ℂ) * stepVolFactor hσ H n 0 *
        (∏ 𝔭 ∈ badModulusFinset F E T, (localCongruenceFactor hσ H T n 𝔭 : ℂ)) := by
    have h0 := finite_prime_product_ratio_eq hσ H hT hn2
    change (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
        (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭 / (localCongruenceFactor hσ H T n 𝔭 : ℂ)) *
        (quasiDualFactor F T (n - 1) : ℂ) * cmVolFactorA F E n 0 =
      (quasiDualFactor F T n : ℂ) * stepVolFactor hσ H n 0 at h0
    rw [← h0, Finset.prod_div_distrib]
    field_simp [hlcf_prod_ne]
  have hrec : cmVolFactorProd F E hσ H (n - 1) 0 * stepVolFactor hσ H n 0 =
      cmVolFactorProd F E hσ H n 0 := by
    have hsucc := cmVolFactorProd_zero_succ hσ H (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at hsucc
    exact hsucc.symm
  set C_A : ℂ :=
    (Ideal.absNorm M₀ : ℂ)⁻¹ *
      (∏ 𝔭 ∈ badModulusFinset F E T, (localCongruenceFactor hσ H T n 𝔭 : ℂ)) *
      (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ))⁻¹ *
      (((2 * (Real.pi : ℂ)) ^ n / (Nat.factorial n : ℂ)) ^ Module.finrank ℚ F) *
      (((NumberField.discr E).natAbs : ℂ) ^ (-(n : ℂ) / 2))
  have hCA_ne : C_A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hM₀_ne_C) hlcf_prod_ne)
      (inv_ne_zero hT_prod_ne)) harch_ne) hdE_ne
  apply mul_right_cancel₀ hCA_ne
  have hlim_eq' : (cmHermitianGenusMass H L : ℂ) * C_A =
      MassPrev *
        ((Ideal.absNorm M₀ : ℂ)⁻¹ * ((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) *
          (((n : ℂ) ^ Module.finrank ℚ F)⁻¹) *
          (cmUnitaryLFunc F E n n * ∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) := hlim_eq
  rw [hlim_eq']
  have hRHS_rearr : MassPrev *
      ((Ideal.absNorm M₀ : ℂ)⁻¹ * ((NumberField.discr F).natAbs : ℂ) ^ (-(1 : ℂ) / 2) *
        (((n : ℂ) ^ Module.finrank ℚ F)⁻¹) *
        (cmUnitaryLFunc F E n n * ∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) =
      (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
        cmVolFactorProd F E hσ H (n - 1) 0) *
      ((Ideal.absNorm M₀ : ℂ)⁻¹ * (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ))⁻¹) *
      (((∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) * (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) *
        (quasiDualFactor F T (n - 1) : ℂ) * B_arch) := by
    dsimp only [MassPrev, B_arch]
    have hT_inv : (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ))⁻¹ *
        (∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) = 1 := inv_mul_cancel₀ hT_prod_ne
    linear_combination
      -(((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
        cmVolFactorProd F E hσ H (n - 1) 0 * (Ideal.absNorm M₀ : ℂ)⁻¹ *
        (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭) * (quasiDualFactor F T (n - 1) : ℂ) *
        B_arch) * hT_inv
  rw [hRHS_rearr, harch_id]
  have hmid : ((∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
        (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) *
      (quasiDualFactor F T (n - 1) : ℂ) * (cmVolFactorA F E n 0 * A_arch) =
      ((quasiDualFactor F T n : ℂ) * stepVolFactor hσ H n 0 *
        (∏ 𝔭 ∈ badModulusFinset F E T, (localCongruenceFactor hσ H T n 𝔭 : ℂ))) * A_arch := by
    calc ((∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
            (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) *
          (quasiDualFactor F T (n - 1) : ℂ) * (cmVolFactorA F E n 0 * A_arch)
        = ((((∏ 𝔮 ∈ T, (Ideal.absNorm 𝔮.asIdeal : ℂ)) *
            (∏ 𝔭 ∈ badModulusFinset F E T, fNum 𝔭)) *
            (quasiDualFactor F T (n - 1) : ℂ) * cmVolFactorA F E n 0)) * A_arch := by ring
      _ = _ := by rw [hfin_id]
  rw [hmid, ← hrec]
  dsimp only [C_A, A_arch]
  ring

end DoubleCountingAndLimits

/-! ### 3. Quasi-Self-Dual Rank Induction and Shimura–Gan–Hanke–Yu Formula -/

section MainMassFormula

/-- **Quasi-Self-Dual CM Hermitian Genus Mass Formula**: over any non-dyadic CM quadratic extension
`E / F` of a totally real number field `F` (`σ ≠ 1`), for every totally positive-definite
`CMHermitianSpace` `(V, H)` of rank `n ≥ 1`, every finite odd unramified inert prime set `T`, and
every full `T`-quasi-self-dual `𝓞 E`-lattice `L ⊆ V`, the genus mass equals
`quasiDualFactor F T n * (2 / 2^|ramifiedSupport F E|) * cmVolFactorProd F E hσ H n 0`. -/
private theorem cmHermitianGenusMass_quasiSelfDual_eq
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice L) (hqsd : IsQuasiUnimodular H T L) :
    (cmHermitianGenusMass H L : ℂ) =
      (quasiDualFactor F T n : ℂ) *
        (((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
          cmVolFactorProd F E hσ H n 0) := by
  induction n, hn1 using Nat.le_induction generalizing V T with
  | base =>
    rw [quasiDualFactor_one, Rat.cast_one, one_mul]
    exact cmHermitianGenusMass_rank_one_eq hσ H hpos hn L hfull
  | succ m hm ih =>
    have hm2 : 2 ≤ m + 1 := by omega
    refine cmHermitianGenusMass_quasiSelfDual_step hσ hndyad H hpos hm2 hn hT L hfull hqsd ?_
    intro t ht_mod ht_pos
    refine sum_genus_fiber_quadFForm_eq hσ hndyad H hpos hm2 hn hT L hfull hqsd ?_ ht_mod ht_pos
    intro W HW hHW_pos hW_rk T' hT' LW hLW_full hLW_qsd
    rw [Nat.add_sub_cancel] at hW_rk ⊢
    exact ih HW hHW_pos hW_rk hT' LW hLW_full hLW_qsd

/-- **Shimura–Gan–Hanke–Yu Definite CM Hermitian Genus Mass Formula**: specializes
`cmHermitianGenusMass_quasiSelfDual_eq` to `T = ∅` (`IsSelfDualOELattice H L`) and combines genus
class finiteness and unitary lattice automorphism finiteness. -/
theorem shimura_gan_hanke_yu_cm_hermitian_genus_mass
    {F E : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef) (hn : 1 ≤ Module.finrank E V)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) (hsd : IsSelfDualOELattice H L) :
    Finite (CMHermitianGenusClass H L) ∧
      (∀ L' : Submodule (𝓞 E) V, InSameCMHermitianGenus H L L' → Finite (CMLatticeAut H L')) ∧
      (cmHermitianGenusMass H L : ℂ) =
        ((2 : ℂ) / (2 : ℂ) ^ (TauCeti.NumberField.ramifiedSupport F E).card) *
          cmVolFactorProd F E hσ H (Module.finrank E V) 0 := by
  refine ⟨finite_cmHermitianGenusClass_of_isTotallyPosDef hσ H hpos L hfull,
    fun L' hL' ↦ finite_cmLatticeAut_of_inSameCMHermitianGenus hσ H hpos hfull hL', ?_⟩
  have hqsd : IsQuasiUnimodular H ∅ L := (isQuasiUnimodular_empty_iff H L).mpr hsd
  have hmass := cmHermitianGenusMass_quasiSelfDual_eq hσ hndyad H hpos hn rfl
    (isOddInert_empty F E) L hfull hqsd
  rwa [quasiDualFactor_empty, Rat.cast_one, one_mul] at hmass

end MainMassFormula

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.ProductMassInduction
