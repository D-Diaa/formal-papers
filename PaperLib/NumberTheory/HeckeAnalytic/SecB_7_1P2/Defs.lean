/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.DedekindZeta

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Canonical Unitary Hecke L-Functions, Twisted von Mangoldt Polynomials, and Analytic Primitives

This module provides the global meromorphic continuation and analytic foundations needed for
explicit Perron/contour-shift arguments with unitary Hecke characters over arbitrary number
fields:

1. **Global meromorphic continuation and canonical finite Hecke L-functions**:
   `exists_meromorphic_sub_one_mul_LSeries_normalized`,
   `exists_meromorphic_eqOn_LSeries_unitaryHeckeCharacter`, `unitaryHeckeL`, and its shift,
   trivial-character, analyticity, and boundary-nonvanishing API (`unitaryHeckeL_def`,
   `meromorphicNFOn_unitaryHeckeL`, `meromorphic_unitaryHeckeL`, `unitaryHeckeL_eq_LSeries`,
   `analyticOnNhd_unitaryHeckeL_of_one_lt_re`, `unitaryHeckeL_mul_normPow`, `unitaryHeckeL_one`,
   `unitaryHeckeL_normPow`, `unitaryHeckeL_normPow_neg`,
   `analyticOnNhd_unitaryHeckeL_of_not_normPow`, `unitaryHeckeL_ne_zero_of_one_le_re`),
   together with the corresponding Dedekind zeta continuation and nonvanishing corollaries
   (`exists_analyticOnNhd_sub_one_mul_dedekindZetaC`, `analyticAt_dedekindZetaC_of_re_pos`,
   `dedekindZetaC_ne_zero_of_one_le_re`,
   `exists_analyticOnNhd_logDeriv_dedekindZetaC_sub_inv_one_sub`).
2. **Twisted von Mangoldt function and finite Dirichlet polynomials**:
   `twistedVonMangoldt` (`twistedVonMangoldt_def`, `twistedVonMangoldt_one`,
   `norm_twistedVonMangoldt_le_vonMangoldt`, `LSeriesSummable_normCoeff_twistedVonMangoldt`,
   `LSeries_normCoeff_twistedVonMangoldt_eq_neg_logDeriv_unitaryHeckeL`) and
   `twistedVonMangoldtDirichletPoly` (`twistedVonMangoldtDirichletPoly_def`,
   `differentiable_twistedVonMangoldtDirichletPoly`,
   `analyticOnNhd_twistedVonMangoldtDirichletPoly`,
   `twistedVonMangoldtDirichletPoly_mul_normPow`,
   `twistedVonMangoldtDirichletPoly_eq_idealSummatory`,
   `twistedVonMangoldtDirichletPoly_zero`).
3. **Endpoint-avoiding cutoffs, removable-singularity polar kernels, and sub-polynomial decay**:
   `endpointAvoidingSet` (`endpointAvoidingSet_def`, `mem_endpointAvoidingSet`,
   `intCast_mem_endpointAvoidingSet`, `natCast_mem_endpointAvoidingSet`,
   `mem_endpointAvoidingSet_of_distInt_ge`, `neBot_atTop_inf_principal_endpointAvoidingSet`),
   `polarKernelExt` (`polarKernelExt_def`, `polarKernelExt_of_ne`, `polarKernelExt_self`,
   `differentiable_polarKernelExt`, `tendsto_polarKernelExt`), and the sub-polynomial decay
   limits `tendsto_pow_log_div_exp_div_log_atTop`, `tendsto_log_div_exp_div_log_atTop`, and
   `tendsto_pow_log_log_div_rpow_div_log_log_atTop`.

## Main declarations

- `TauCeti.LFunctions.exists_meromorphic_sub_one_mul_LSeries_normalized`,
  `TauCeti.LFunctions.exists_meromorphic_eqOn_LSeries_unitaryHeckeCharacter`,
  `TauCeti.LFunctions.unitaryHeckeL`: global meromorphic continuation and canonical Hecke
  L-function of a unitary Hecke character.
- `TauCeti.LFunctions.exists_analyticOnNhd_sub_one_mul_dedekindZetaC`,
  `TauCeti.LFunctions.exists_analyticOnNhd_logDeriv_dedekindZetaC_sub_inv_one_sub`: holomorphic
  regularizations of `(s - 1) ζ_K(s)` and `ζ_K'(s)/ζ_K(s) - 1/(1 - s)` on `Re s > 0`.
- `TauCeti.LFunctions.twistedVonMangoldt`, `TauCeti.LFunctions.twistedVonMangoldtDirichletPoly`:
  twisted ideal von Mangoldt coefficients and their truncated Dirichlet polynomials.
- `TauCeti.LFunctions.endpointAvoidingSet`, `TauCeti.LFunctions.polarKernelExt`:
  endpoint-avoiding real cutoffs and the entire extension of `(1 - x^(z₀ - s)) / (z₀ - s)`.
- `TauCeti.LFunctions.tendsto_pow_log_div_exp_div_log_atTop`,
  `TauCeti.LFunctions.tendsto_log_div_exp_div_log_atTop`,
  `TauCeti.LFunctions.tendsto_pow_log_log_div_rpow_div_log_log_atTop`: sub-polynomial decay
  limits.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set
  Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators NumberField nonZeroDivisors Pointwise

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

section

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Global meromorphic continuation and canonical finite Hecke L-function -/

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

private theorem exists_rep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.2
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1
  apply Units.ext
  exact (NumberFieldArithmetic.coe_integralIdealsAwayHom
    (finiteConductorModulus χ).support J).symm

private theorem LSeries_unitaryHeckeWeight_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)
        (s + Complex.I * t) := by
  rw [unitaryHeckeWeight_mul_normPow χ hχ t,
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * t) (by simp)
      (unitaryHeckeWeight χ hχ))]
  exact LSeries.LSeries_mul_natCast_cpow_neg _ (Complex.I * t) s

private theorem idealSet_weight_eq_unitaryHeckeWeight {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) a.1 =
      (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) := by
  set x0 : 𝓞 K := idealLatticePreimage J ⟨a.1, a.2.2⟩
  have hx0 := idealLatticePreimage_spec J ⟨a.1, a.2.2⟩
  have hI_eq : ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
    idealSetEquivPrincipal_apply_fst a hx0.2
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have hbot : ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) = ⊥ := by
      rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K J a).1.1.2 hbot
  rw [finiteCondLatticeWeight_eq χ J ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
  have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
      ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
    rw [Modulus.isCoprimeTo_iff]
    refine ⟨fun h v hv hmem ↦ h.2 v hv
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem)),
      fun h ↦ ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦
        h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))⟩⟩
  by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
  · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
    set xK : Kˣ := Units.mk0 (x0 : K) hx0K
    have hprin : toPrincipalIdeal (𝓞 K) K xK =
        FractionalIdeal.mk0 K ⟨Ideal.span {x0},
          mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
      apply Units.ext
      rw [coe_toPrincipalIdeal]
      simp [xK]
    have hxK_mem : toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
      rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
    rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
      finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
    change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (xK : K)) = _
    rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
      ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
    congr 2
    exact Subtype.ext hprin
  · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal :=
      fun h ↦ hcop (hcop_iff.mpr h)
    rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
      finiteCondWeightRing_apply_of_not_coprime χ hnot, zero_mul]

private theorem isPreconnected_re_pos : IsPreconnected {s : ℂ | 0 < s.re} := by
  refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ hsum ↦ ?_
  change 0 < (t₁ • z₁ + t₂ • z₂).re
  have hre : (t₁ • z₁ + t₂ • z₂).re = t₁ * z₁.re + t₂ * z₂.re := by simp [Complex.real_smul]
  rw [hre]
  have h1 : 0 < z₁.re := hz₁
  have h2 : 0 < z₂.re := hz₂
  rcases eq_or_lt_of_le ht₁ with rfl | ht1
  · have ht2 : t₂ = 1 := by linarith
    rw [ht2]; linarith
  · nlinarith [mul_pos ht1 h1, mul_nonneg ht₂ h2.le]

private def localCosetDualWeight (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_localCosetDualWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖localCosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by
    rw [norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 by
        simp [Complex.mul_re], Real.exp_zero, mul_one])

omit [NumberField K] in
private theorem localWeighted_bdd {L M : Submodule ℤ (mixedSpace K)}
    (hLM : L ≤ M) [Finite (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
  let _ : Fintype (M ⧸ L.comap M.subtype) := Fintype.ofFinite _
  refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
  have hdiff : x - q.out ∈ L.comap M.subtype := by
    rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
  have heq : c x = c q.out := by
    conv_lhs => rw [show x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ from Subtype.ext (by simp)]
    exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
  rw [heq]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)

private theorem localWeighted_coset_pois
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    {L : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L]
    {y : realSpace K} (hy : ∀ w, 0 < y w) (a : mixedSpace K) :
    (∑' ℓ : L, archGaussianHarmonic p m y (a + (ℓ : mixedSpace K))) =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∑' ξ : mixedDual K L,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
  have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L (archGaussianHarmonicSchwartz p m y hy) a
  simp only [archGaussianHarmonicSchwartz_apply] at h1
  have hf : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
    funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
  rw [h1, hf, show (fun ξ : mixedDual K L ↦
      mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K a (ξ : mixedSpace K) : ℂ))) =
      fun ξ : mixedDual K L ↦
        ((-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) from
      funext fun ξ ↦ by rw [mixedFourier_archGaussianHarmonic p m y hy]; ring,
    tsum_mul_left]
  ring

private theorem localWeightedLatticeTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) y⁻¹) := by
  let Q := M ⧸ L.comap M.subtype
  obtain ⟨B, -, hB⟩ := localWeighted_bdd hLM hc_per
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
      exact fun w _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
    exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
  have hsum_QL : Summable fun z : Q × L ↦
      c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
    (e.summable_iff).mpr hsum_M
  have htsum_split :
      (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
        ∑ q : Q, c q.out *
          ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL
      (fun q ↦ hsum_QL.comp_injective (fun _ _ h ↦ by simpa using h)), tsum_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  have hsum_dual (q : Q) :
      Summable fun ξ : mixedDual K L ↦
        c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) :=
    Summable.of_norm_bounded
      ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖) fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_exp,
          show (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 by
            simp [Complex.mul_re], Real.exp_zero, one_mul]
  rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum_split]
  simp_rw [localWeighted_coset_pois p m hy]
  have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
      ∑' ξ : mixedDual K L, localCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
    refine tsum_congr fun ξ ↦ ?_
    rw [localCosetDualWeight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  set C₀ : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
      C₀ * ∑' ξ : mixedDual K L, localCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    rw [← hswap, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull]
  have hW := archWeight_mul_inv_pow p m v hy
  set S_dual : ℂ := ∑' ξ : mixedDual K L,
    localCosetDualWeight L M c (ξ : mixedSpace K) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)
  change archWeight p m v y * (C₀ * S_dual) =
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * ((ZLattice.covolume L : ℂ)⁻¹ *
      (-Complex.I) ^ harmonicDeg p m * (archWeight p m (-v) y⁻¹ * S_dual))
  rw [← hW]; dsimp only [C₀]; ring

private def localWeightedFEPair
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    WeakFEPair ℂ :=
  have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := localWeighted_bdd hLM hc_per
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hDinv := hD.inv
  { f := weightedMellinKernel p m v D M c
    g := fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) u
    f₀ := weightedMellinConst p m v D M c
    g₀ := weightedDualMellinConst p m v D L M c
    k := 1 / 2
    hk := by norm_num
    ε := 1
    hε := one_ne_zero
    hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
      hc_bdd.choose_spec.1 hc_bdd.choose_spec.2).locallyIntegrableOn measurableSet_Ioi
    hg_int := (continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
      hDinv.measurableSet hDinv.isBounded (mixedDual K L)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun ξ ↦ norm_localCosetDualWeight_le L M c ξ.1))).locallyIntegrableOn measurableSet_Ioi
    hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
      hD.isBounded hD.subset M hc_bdd.choose_spec.1 hc_bdd.choose_spec.2 r
    hg_top := fun r ↦ by
      have hg₀_eq : weightedDualMellinConst p m v D L M c =
          (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) := by
        rw [weightedDualMellinConst_def, weightedMellinConst_def]
        by_cases hdeg : harmonicDeg p m = 0
        · have hinner0 (x : mixedSpace K) : mixedInner K x 0 = 0 := by
            rw [← mixedInnerBilin_apply, map_zero]
          simp only [hdeg, ↓reduceIte, pow_zero, mul_one, localCosetDualWeight,
            ZeroMemClass.coe_zero, hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          ring
        · simp [hdeg]
      have hfun : (fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedDualMellinConst p m v D L M c) =
          fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
            (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K))) :=
        funext fun u ↦ by rw [hg₀_eq, ← mul_sub]
      rw [hfun]
      exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hDinv.measurableSet
        hDinv.isBounded hDinv.subset (mixedDual K L)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun ξ ↦ norm_localCosetDualWeight_le L M c ξ.1) r).const_mul_left _
    h_feq := fun u hu ↦ by
      rw [one_mul, smul_eq_mul, ← one_div]
      have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by ext x; simp
      have hpt (x : normOneSurface K) :
          weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) (1 / u)) =
            ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
                weightedLatticeTheta p m (-v) (mixedDual K L)
                  (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K))
                  (surfaceScale (surfaceInv K x : realSpace K) u)) := by
        have hpos := surfaceScale_pos (mem_normOneSurface.mp x.2).1 (one_div_pos.mpr hu)
        rw [localWeightedLatticeTheta_inv p m v hLM hc_per hpos,
          archNorm_surfaceScale_of_mem_normOneSurface x.2 (one_div_pos.mpr hu).le,
          surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
          Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
          neg_neg, Complex.ofReal_cpow hu.le]
        norm_num
      rw [weightedMellinKernel_def, weightedMellinKernel_def,
        integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_const_mul, ← hpre,
        measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
          (fun x : normOneSurface K ↦ weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ localCosetDualWeight L M c (ξ : mixedSpace K)) (surfaceScale x.1 u))]
      ring }

/-- **Global meromorphic continuation for normalized unitary Hecke characters.** For any unitary
Hecke character `χ` (`χ.shift = 0`) with zero average imaginary shift (`heckeAvgImShift χ = 0`),
there exists a globally meromorphic function `G : ℂ → ℂ`, analytic on `{s : ℂ | 0 < s.re}`,
agreeing with `(s - 1) * L(χ, s)` on `{s : ℂ | 1 < s.re}`, and vanishing at `s = 1` whenever
`χ ≠ 1`. -/
theorem exists_meromorphic_sub_one_mul_LSeries_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ G : ℂ → ℂ, Meromorphic G ∧ AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        G s = (s - 1) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) ∧
      (χ ≠ 1 → G 1 = 0) := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hLM (c : ClassGroup (𝓞 K)) : L c ≤ M c := idealLattice_mul_le (J c) 𝔣0
  have hfinQ (c : ClassGroup (𝓞 K)) : Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
    localWeightedFEPair p m v hv_sum hD (hLM c) (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let Ψ (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
    s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀ + 2 * s * (fePair c).g₀
  let numE (s : ℂ) : ℂ :=
    ∑ c : ClassGroup (𝓞 K),
      classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * Ψ c s
  let invDen (s : ℂ) : ℂ :=
    (torsionOrder K : ℂ)⁻¹ *
      ∏ w : InfinitePlace K,
        (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹
  let G (s : ℂ) : ℂ := numE s * invDen s / s
  have hnumE : Differentiable ℂ numE := fun s ↦ by
    dsimp only [numE]
    refine DifferentiableAt.fun_sum fun c _ ↦ ?_
    have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
    have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ z) s :=
      differentiableAt_id.const_cpow (Or.inl hN0)
    have hΛ₀ : DifferentiableAt ℂ (fun z : ℂ ↦ (fePair c).Λ₀ (z / 2)) s :=
      ((fePair c).differentiable_Λ₀ (s / 2)).comp s (differentiableAt_id.div_const 2)
    have hΨ : DifferentiableAt ℂ (Ψ c) s :=
      (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hΛ₀).sub
        (((differentiableAt_id.sub_const 1).const_mul 2).mul_const _)).add
        ((differentiableAt_id.const_mul 2).mul_const _)
    exact (hcpow.const_mul _).mul hΨ
  have hinvDen : Differentiable ℂ invDen := by
    dsimp only [invDen]
    refine Differentiable.const_mul (Differentiable.fun_finsetProd fun w _ ↦ ?_) _
    exact Complex.differentiable_Gammaℝ_inv.comp
      (((differentiable_id.sub_const _).const_mul _).add_const _)
  have hG_mer : Meromorphic G := fun s ↦
    ((hnumE.mul hinvDen).analyticAt s).meromorphicAt.div analyticAt_id.meromorphicAt
  have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} := fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    exact ((hnumE.mul hinvDen).analyticAt s).div analyticAt_id hs0
  have hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    intro s hs
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have ht0 : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
    let den : ℂ := (torsionOrder K : ℂ) * heckeGammaFactor p m v s
    have hden0 : den ≠ 0 := mul_ne_zero ht0 (heckeGammaFactor_ne_zero_of_re_pos p m v hs0)
    have hinvDen_eq : invDen s = den⁻¹ := by
      dsimp only [invDen, den]
      rw [heckeGammaFactor_def, mul_inv, Finset.prod_inv_distrib]
    have hG_rewrite : G s = numE s / (s * den) := by
      dsimp only [G]; rw [hinvDen_eq]; field_simp [hs_ne0, hden0]
    rw [hG_rewrite, div_eq_iff (mul_ne_zero hs_ne0 hden0)]
    have hΨ_eq (c : ClassGroup (𝓞 K)) :
        Ψ c s = s * (s - 1) * mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) := by
      have hhalf : (fePair c).k < (s / 2).re := by
        change (1 / 2 : ℝ) < (s / 2).re
        rw [Complex.div_ofNat_re]; linarith
      have hm := ((fePair c).hasMellin hhalf).2
      rw [hm, WeakFEPair.Λ]
      have hε : (fePair c).ε = 1 := rfl
      have hk : (fePair c).k = 1 / 2 := rfl
      rw [hε, hk]
      simp only [smul_eq_mul]
      have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs_ne1 (by linear_combination -2 * h)
      change s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀ +
          2 * s * (fePair c).g₀ =
        s * (s - 1) * ((fePair c).Λ₀ (s / 2) - 1 / (s / 2) * (fePair c).f₀ -
          1 / ((1 / 2 : ℝ) - s / 2) * (fePair c).g₀)
      push_cast; field_simp [hs_ne0, h1s]; ring
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
          mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
        den * ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD (J c)
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ (J c))
        (finiteCondLatticeWeight_unit_compat hχ havg (J c)) hs
      have hfe_f : (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) =
          fun u : ℝ ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
            weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c)) := rfl
      rw [hfe_f, hm_eq]
      set F_I : {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
          ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
      have hFn : Summable fun I ↦ ‖F_I I‖ :=
        (((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
          _).congr fun I ↦ by
            simp only [Function.comp_apply, F_I, idealTerm_def,
              UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
              MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
              div_eq_mul_inv]
      have htsum_idealSet :
          (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            (torsionOrder K : ℂ) * ∑' I, F_I I := by
        have hcongr : (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            ∑' a : idealSet K (J c), F_I (idealSetEquivPrincipal K (J c) a).1 * 1 :=
          tsum_congr fun a ↦ by
            rw [idealSet_weight_eq_unitaryHeckeWeight hχ havg (J c) a,
              ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
        rw [hcongr, (idealSetEquivPrincipal K (J c)).tsum_eq (fun q ↦ F_I q.1 * (1 : ℂ)),
          ← tsum_mul_tsum_of_summable_norm hFn (Summable.of_finite : Summable fun _ : torsion K ↦
            ‖(1 : ℂ)‖), tsum_const, torsionOrder, nsmul_eq_mul, mul_one, mul_comm]
      have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
          ClassGroup.mk0 𝔟 = c ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J c : Ideal (𝓞 K))) := by
        have h1 : ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J c) = 1 := by
          rw [map_mul, hJ_cls c, mul_inv_eq_one]
        rw [h1, ClassGroup.mk0_eq_one_iff]; rfl
      let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
          {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
        (Equiv.subtypeEquivRight hclass_iff).trans <|
          ((Equiv.dvd (J c)).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
            fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
          (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J c ∣ I)
            fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
          Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
      have htsum_dvd : (∑' I, F_I I) =
          (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
        rw [← e_dvd.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun 𝔟 ↦ ?_
        have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
        simp only [F_I, he_val, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      rw [htsum_idealSet, htsum_dvd]
      have hcoeff_mul : classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) = 1 := by
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (hJ_cop c)]
        dsimp only [classCoeff]
        rw [← Units.val_mul, show (χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c),
            coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ *
            χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J c : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (hJ_cop c)).1⟩,
              coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩ = 1 from inv_mul_cancel _, Units.val_one]
      have hN_mul : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'),
          add_neg_cancel, Complex.cpow_zero]
      dsimp only [den]
      linear_combination
        (heckeGammaFactor p m v s * (torsionOrder K : ℂ) *
          ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) * hcoeff_mul +
        (heckeGammaFactor p m v s * (torsionOrder K : ℂ) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) * hN_mul
    have hnum_eq : numE s = s * (s - 1) * den *
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hΨ_eq c]
      linear_combination (s * (s - 1)) * hunfold c
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      rw [LSeries_normCoeff K hsum_all]
      let e_fib : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) ≃
          (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv ClassGroup.mk0
      rw [← e_fib.tsum_eq]
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      change (∑' q : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
          (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) q) = _
      rw [Summable.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun 𝔟 ↦ ?_
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
    rw [hnum_eq, hL_eq]; ring
  refine ⟨G, hG_mer, hG_an, hG_eq, fun hχ_ne ↦ ?_⟩
  obtain ⟨G₀, hG₀_an, hG₀_eq, hG₀_1⟩ :=
    exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ havg
  have hev : G =ᶠ[𝓝 (2 : ℂ)] G₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [hG_eq z hz, hG₀_eq z hz]
  rw [hG_an.eqOn_of_preconnected_of_eventuallyEq hG₀_an isPreconnected_re_pos (by norm_num) hev
    (by norm_num), hG₀_1 hχ_ne]

/-- **Global meromorphic continuation of any unitary Hecke L-series.** For every unitary Hecke
character `χ : HeckeCharacter K` (`χ.shift = 0`), there is a globally meromorphic function on `ℂ`,
analytic on `{s : ℂ | 1 < s.re}`, agreeing with the L-series of `unitaryHeckeWeight χ hχ` on
`{s : ℂ | 1 < s.re}`. -/
theorem exists_meromorphic_eqOn_LSeries_unitaryHeckeCharacter
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} ∧
      Set.EqOn g (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} := by
  set t₀ : ℝ := heckeAvgImShift χ
  set χ₀ : HeckeCharacter K := χ * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ))
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  have hχ₀_shift : χ₀.shift = 0 := shift_mul_normPow_I_mul hχ (-t₀)
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := by
    simpa only [χ₀, hcast] using heckeAvgImShift_mul_normPow_neg χ
  obtain ⟨G, hG_mer, hG_an, hG_eq, -⟩ :=
    exists_meromorphic_sub_one_mul_LSeries_normalized hχ₀_shift hχ₀_avg
  let g : ℂ → ℂ := fun s ↦ G (s + Complex.I * t₀) / (s + Complex.I * t₀ - 1)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro s
    have hshift : MeromorphicAt (fun z : ℂ ↦ G (z + Complex.I * t₀)) s :=
      (hG_mer (s + Complex.I * t₀)).comp_analyticAt (g := fun z : ℂ ↦ z + Complex.I * t₀)
        (analyticAt_id.add analyticAt_const)
    exact hshift.div ((analyticAt_id.add analyticAt_const).sub analyticAt_const).meromorphicAt
  · intro s hs
    have hs_pos : 0 < (s + Complex.I * t₀).re := by
      have : 1 < s.re := hs; simp; linarith
    have hs1 : s + Complex.I * t₀ - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have : 1 < s.re := hs
      simp at hre
      linarith
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ G (z + Complex.I * t₀)) s :=
      AnalyticAt.comp (g := G) (f := fun z : ℂ ↦ z + Complex.I * t₀)
        (hG_an (s + Complex.I * t₀) hs_pos) (analyticAt_id.add analyticAt_const)
    exact hnum.div ((analyticAt_id.add analyticAt_const).sub analyticAt_const) hs1
  · intro s hs
    have hs_gt : 1 < s.re := hs
    have hs' : 1 < (s + Complex.I * t₀).re := by simpa using hs_gt
    have hs1 : s + Complex.I * t₀ - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hχ_eq : χ = χ₀ * HeckeCharacter.normPow K (Complex.I * t₀) := by
      simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
        HeckeCharacter.normPow_zero, mul_one]
    have hw_eq : unitaryHeckeWeight χ hχ =
        unitaryHeckeWeight (χ₀ * HeckeCharacter.normPow K (Complex.I * t₀))
          (shift_mul_normPow_I_mul hχ₀_shift t₀) := by
      congr 1
    dsimp only [g]
    rw [hG_eq _ hs', mul_div_cancel_left₀ _ hs1, hw_eq,
      LSeries_unitaryHeckeWeight_mul_normPow χ₀ hχ₀_shift t₀ s]

/-- **The canonical finite Hecke L-function** of a unitary Hecke character `χ` (`χ.shift = 0`),
defined as the canonical whole-plane meromorphic normal-form continuation from `{s | 1 < s.re}`
of the L-series of `unitaryHeckeWeight χ hχ`. -/
def unitaryHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) : ℂ → ℂ :=
  meromorphicContinuation 1
    (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))

/-- Definitional equation for `unitaryHeckeL`. -/
theorem unitaryHeckeL_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeL χ hχ =
      meromorphicContinuation 1
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) := (rfl)

/-- `unitaryHeckeL χ hχ` is in meromorphic normal form on all of `ℂ`. -/
theorem meromorphicNFOn_unitaryHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    MeromorphicNFOn (unitaryHeckeL χ hχ) Set.univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- `unitaryHeckeL χ hχ` is globally meromorphic on `ℂ`. -/
theorem meromorphic_unitaryHeckeL (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    Meromorphic (unitaryHeckeL χ hχ) :=
  meromorphicOn_univ.mp (meromorphicNFOn_unitaryHeckeL χ hχ).meromorphicOn

/-- On `{s : ℂ | 1 < s.re}`, `unitaryHeckeL χ hχ` agrees with its Dirichlet L-series. -/
theorem unitaryHeckeL_eq_LSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeL χ hχ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  obtain ⟨g, hg_mer, hg_an, hg_eq⟩ := exists_meromorphic_eqOn_LSeries_unitaryHeckeCharacter hχ
  rw [unitaryHeckeL_def, meromorphicContinuation_apply hg_mer hg_an hg_eq (hg_an s hs), hg_eq hs]

/-- `unitaryHeckeL χ hχ` is complex-analytic on `{s : ℂ | 1 < s.re}`. -/
theorem analyticOnNhd_unitaryHeckeL_of_one_lt_re (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    AnalyticOnNhd ℂ (unitaryHeckeL χ hχ) {s : ℂ | 1 < s.re} :=
  analyticOnNhd_meromorphicContinuation (analyticOnNhd_LSeries_of_unitary (unitaryHeckeWeight χ hχ))

/-- Twisting a unitary Hecke character by an imaginary norm power `‖·‖^{it}` shifts
`unitaryHeckeL` by `+ i t` on all of `ℂ`. -/
theorem unitaryHeckeL_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    unitaryHeckeL (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t) s =
      unitaryHeckeL χ hχ (s + Complex.I * t) := by
  refine congrFun (g := fun z : ℂ ↦ unitaryHeckeL χ hχ (z + Complex.I * t)) ?_ s
  rw [unitaryHeckeL_def]
  refine meromorphicContinuation_eq ?_ ?_
  · intro z _
    exact ((meromorphicNFOn_unitaryHeckeL χ hχ) (Set.mem_univ _)).comp_analyticAt
      (g := fun w : ℂ ↦ w + Complex.I * t) (analyticAt_id.add analyticAt_const)
  · intro z hz
    have hz' : 1 < (z + Complex.I * t).re := by simpa using hz
    dsimp only
    rw [unitaryHeckeL_eq_LSeries χ hχ hz', LSeries_unitaryHeckeWeight_mul_normPow χ hχ t z]

/-- For the trivial Hecke character `1`, `unitaryHeckeL` equals the continued Dedekind zeta
function `dedekindZetaC K`. -/
@[simp]
theorem unitaryHeckeL_one :
    unitaryHeckeL (1 : HeckeCharacter K) HeckeCharacter.shift_one = dedekindZetaC K := by
  rw [unitaryHeckeL_def, dedekindZetaC_def, unitaryHeckeWeight_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one]
  exact meromorphicContinuation_congr fun s _ ↦ (dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- For a pure imaginary norm power `normPow K (I * t₀)`, `unitaryHeckeL` equals the shifted
Dedekind zeta function `s ↦ dedekindZetaC K (s + I * t₀)`. -/
theorem unitaryHeckeL_normPow (t₀ : ℝ) (s : ℂ) :
    unitaryHeckeL (HeckeCharacter.normPow K (Complex.I * (t₀ : ℂ)))
        (by rw [HeckeCharacter.shift_normPow]; simp) s =
      dedekindZetaC K (s + Complex.I * t₀) := by
  have h := unitaryHeckeL_mul_normPow (1 : HeckeCharacter K) HeckeCharacter.shift_one t₀ s
  simpa only [one_mul, unitaryHeckeL_one] using h

/-- For a negated pure imaginary norm power `normPow K (-(I * t₀))`, `unitaryHeckeL` equals the
shifted Dedekind zeta function `s ↦ dedekindZetaC K (s - I * t₀)`. -/
theorem unitaryHeckeL_normPow_neg (t₀ : ℝ) (s : ℂ) :
    unitaryHeckeL (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
        (by rw [HeckeCharacter.shift_normPow]; simp) s =
      dedekindZetaC K (s - Complex.I * t₀) := by
  have h := unitaryHeckeL_normPow (K := K) (-t₀) s
  have hsub : s + Complex.I * ((-t₀ : ℝ) : ℂ) = s - Complex.I * (t₀ : ℂ) := by push_cast; ring
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  rw [hsub] at h
  simpa only [hcast] using h

/-- If a unitary Hecke character `χ` is not a pure imaginary norm power, then `unitaryHeckeL χ hχ`
is analytic on the entire right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_unitaryHeckeL_of_not_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    AnalyticOnNhd ℂ (unitaryHeckeL χ hχ) {s : ℂ | 0 < s.re} := by
  set t₀ : ℝ := heckeAvgImShift χ
  set χ₀ : HeckeCharacter K := χ * HeckeCharacter.normPow K (Complex.I * (-t₀ : ℝ))
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  have hχ₀_shift : χ₀.shift = 0 := shift_mul_normPow_I_mul hχ (-t₀)
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := by
    simpa only [χ₀, hcast] using heckeAvgImShift_mul_normPow_neg χ
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1
    apply hnt t₀
    have hmul := congrArg (· * HeckeCharacter.normPow K (Complex.I * t₀)) h1
    simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
      HeckeCharacter.normPow_zero, mul_one, one_mul] at hmul
    exact hmul
  obtain ⟨G, hG_mer, hG_an, hG_eq, hG1⟩ :=
    exists_meromorphic_sub_one_mul_LSeries_normalized hχ₀_shift hχ₀_avg
  have hG1_0 : G 1 = 0 := hG1 hχ₀_ne
  let f₀ : ℂ → ℂ := dslope G 1
  have hf₀_an : AnalyticOnNhd ℂ f₀ {s : ℂ | 0 < s.re} := hG_an.dslope 1
  have hf₀_mer : Meromorphic f₀ := fun z ↦ by
    rcases eq_or_ne z 1 with rfl | hz
    · exact (hf₀_an 1 (by norm_num)).meromorphicAt
    · have hslope : MeromorphicAt (fun w : ℂ ↦ (w - 1)⁻¹ * (G w - G 1)) z :=
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
          ((hG_mer z).sub analyticAt_const.meromorphicAt)
      refine hslope.congr ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hw
      dsimp only [f₀]
      rw [dslope_of_ne G hw, slope_def_module, smul_eq_mul]
  let f : ℂ → ℂ := fun z ↦ f₀ (z + Complex.I * t₀)
  have hf_mer : Meromorphic f := fun z ↦
    (hf₀_mer (z + Complex.I * t₀)).comp_analyticAt (g := fun w : ℂ ↦ w + Complex.I * t₀)
      (analyticAt_id.add analyticAt_const)
  have hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} := fun z hz ↦
    AnalyticAt.comp (g := f₀) (f := fun w : ℂ ↦ w + Complex.I * t₀)
      (hf₀_an (z + Complex.I * t₀) (by simpa using hz)) (analyticAt_id.add analyticAt_const)
  have hf_eq : Set.EqOn f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := fun s hs ↦ by
    have hs' : 1 < (s + Complex.I * t₀).re := by simpa using hs
    have hs1 : s + Complex.I * t₀ ≠ 1 := fun h ↦ by simp [h] at hs'
    have hχ_eq : χ = χ₀ * HeckeCharacter.normPow K (Complex.I * t₀) := by
      simp only [χ₀, hcast, mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel,
        HeckeCharacter.normPow_zero, mul_one]
    have hw_eq : unitaryHeckeWeight χ hχ =
        unitaryHeckeWeight (χ₀ * HeckeCharacter.normPow K (Complex.I * t₀))
          (shift_mul_normPow_I_mul hχ₀_shift t₀) := by
      congr 1
    dsimp only [f, f₀]
    rw [dslope_of_ne G hs1, slope_def_module, smul_eq_mul, hG1_0, sub_zero, hG_eq _ hs',
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hs1), hw_eq,
      LSeries_unitaryHeckeWeight_mul_normPow χ₀ hχ₀_shift t₀ s]
  have heq_pos : Set.EqOn (unitaryHeckeL χ hχ) f {s : ℂ | 0 < s.re} := fun s hs ↦ by
    rw [unitaryHeckeL_def]
    exact meromorphicContinuation_apply hf_mer
      (hf_an.mono fun z (hz : 1 < z.re) ↦ zero_lt_one.trans hz) hf_eq (hf_an s hs)
  exact (analyticOnNhd_congr (isOpen_lt continuous_const Complex.continuous_re) heq_pos).mpr hf_an

/-- **Boundary nonvanishing of `unitaryHeckeL`.** If `χ` is a unitary Hecke character that is not
a pure imaginary norm power, then `unitaryHeckeL χ hχ s ≠ 0` for all `s` with `1 ≤ s.re`. -/
theorem unitaryHeckeL_ne_zero_of_one_le_re
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    {s : ℂ} (hs : 1 ≤ s.re) :
    unitaryHeckeL χ hχ s ≠ 0 :=
  unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt
    (analyticOnNhd_unitaryHeckeL_of_not_normPow hχ hnt)
    (fun _ hz ↦ unitaryHeckeL_eq_LSeries χ hχ hz) hs

/-- **Holomorphic regularization of `(s - 1) * dedekindZetaC K s` on `{s : ℂ | 0 < s.re}`.**
There exists a function `G` analytic on `{s : ℂ | 0 < s.re}` with
`G 1 = NumberField.dedekindZeta_residue K` and `(s - 1) * dedekindZetaC K s = G s` for every
`s ≠ 1` with `0 < s.re`. -/
theorem exists_analyticOnNhd_sub_one_mul_dedekindZetaC :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} ∧
      G 1 = (NumberField.dedekindZeta_residue K : ℂ) ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → (s - 1) * dedekindZetaC K s = G s := by
  obtain ⟨G, hG_mer, hG_an, hG_eq, -⟩ :=
    exists_meromorphic_sub_one_mul_LSeries_normalized (K := K)
      HeckeCharacter.shift_one heckeAvgImShift_one
  have hG_zeta : ∀ s : ℂ, 1 < s.re → G s = (s - 1) * dedekindZeta K s := fun s hs ↦ by
    have h := hG_eq s hs
    rw [unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_one] at h
    simpa only [dedekindZeta_eq_LSeries_normCoeff_one] using h
  have hG1 : G 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
    have hlim₁ : Tendsto (fun x : ℝ ↦ G (x : ℂ)) (𝓝[>] 1) (𝓝 (G 1)) := by
      have hcont : Tendsto G (𝓝 (1 : ℂ)) (𝓝 (G 1)) := (hG_an 1 (by norm_num)).continuousAt.tendsto
      have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
        simpa only [Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      exact hcont.comp hof
    have hlim₂ : Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * dedekindZeta K (x : ℂ)) (𝓝[>] 1)
        (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) :=
      NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    have heq : (fun x : ℝ ↦ G (x : ℂ)) =ᶠ[𝓝[>] 1]
        fun x : ℝ ↦ ((x : ℂ) - 1) * dedekindZeta K (x : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hG_zeta (x : ℂ) (by simpa using hx)
    exact tendsto_nhds_unique hlim₁ (hlim₂.congr' heq.symm)
  let g : ℂ → ℂ := fun z ↦ G z / (z - 1)
  have hg_mer : Meromorphic g := fun z ↦
    (hG_mer z).div (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hg_an : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re ∧ z ≠ 1} := fun z ⟨hz0, hz1⟩ ↦
    (hG_an z hz0).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz1)
  have hg_eq : Set.EqOn g (dedekindZeta K) {z : ℂ | 1 < z.re} := fun z hz ↦ by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
    dsimp only [g]
    rw [hG_zeta z hz, mul_div_cancel_left₀ _ hz1]
  refine ⟨G, hG_an, hG1, fun s hs hs1 ↦ ?_⟩
  have hζ_eq : dedekindZetaC K s = g s := by
    rw [dedekindZetaC_def]
    exact meromorphicContinuation_apply hg_mer
      (hg_an.mono fun z hz ↦ ⟨zero_lt_one.trans hz, fun h ↦ by simp [h] at hz⟩)
      hg_eq (hg_an s ⟨hs, hs1⟩)
  rw [hζ_eq]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)

/-- `dedekindZetaC K` is complex-analytic at every point `s ≠ 1` in the half-plane `0 < s.re`. -/
theorem analyticAt_dedekindZetaC_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (dedekindZetaC K) s := by
  obtain ⟨G, hG_an, -, hG_eq⟩ := exists_analyticOnNhd_sub_one_mul_dedekindZetaC (K := K)
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ G z / (z - 1)) s :=
    (hG_an s hs).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs1)
  refine hg_an.congr ?_
  filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z ⟨hz0, hz1⟩
  rw [← hG_eq z hz0 hz1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1)]

/-- **Boundary nonvanishing of `dedekindZetaC K`.** The continued Dedekind zeta function does not
vanish at any `s ≠ 1` with `1 ≤ s.re`. -/
theorem dedekindZetaC_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    dedekindZetaC K s ≠ 0 := by
  have heq_gt : Set.EqOn (dedekindZetaC K) (dedekindZeta K) {z : ℂ | 1 < z.re} := fun z hz ↦ by
    rw [← unitaryHeckeL_one, unitaryHeckeL_eq_LSeries _ _ hz, unitaryHeckeWeight_one,
      UnitaryIdealWeight.toIdealArithmeticFunction_one, ← dedekindZeta_eq_LSeries_normCoeff_one]
  rcases lt_or_eq_of_le hs with hlt | heq
  · rw [heq_gt hlt]
    exact dedekindZeta_ne_zero_of_one_lt_re hlt
  · exact ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hs1
      (analyticAt_dedekindZetaC_of_re_pos (by linarith) hs1).differentiableAt heq_gt

/-- **Holomorphic regularization of `logDeriv (dedekindZetaC K) s - 1 / (1 - s)`.** On the open
set `{s : ℂ | 0 < s.re ∧ (s = 1 ∨ dedekindZetaC K s ≠ 0)}`, the logarithmic derivative of
`dedekindZetaC K` with its simple pole at `s = 1` removed extends to an analytic function `H`. -/
theorem exists_analyticOnNhd_logDeriv_dedekindZetaC_sub_inv_one_sub :
    ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H {s : ℂ | 0 < s.re ∧ (s = 1 ∨ dedekindZetaC K s ≠ 0)} ∧
        IsOpen {s : ℂ | 0 < s.re ∧ (s = 1 ∨ dedekindZetaC K s ≠ 0)} ∧
        (∀ s : ℂ, 0 < s.re → s ≠ 1 → dedekindZetaC K s ≠ 0 →
          H s = logDeriv (dedekindZetaC K) s - 1 / (1 - s)) := by
  obtain ⟨G, hG_an, hG1, hG_eq⟩ := exists_analyticOnNhd_sub_one_mul_dedekindZetaC (K := K)
  set U : Set ℂ := {s : ℂ | 0 < s.re ∧ (s = 1 ∨ dedekindZetaC K s ≠ 0)}
  have hG_ne (s : ℂ) (hs : s ∈ U) : G s ≠ 0 := by
    rcases hs.2 with rfl | hne
    · rw [hG1]
      exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
    · intro h0
      have hs1 : s ≠ 1 := by
        intro h1
        rw [h1, hG1] at h0
        exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K) h0
      rw [← hG_eq s hs.1 hs1] at h0
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hne h0
  have hU_eq : U = {s : ℂ | 0 < s.re ∧ G s ≠ 0} := by
    ext s
    refine ⟨fun hs ↦ ⟨hs.1, hG_ne s hs⟩, fun ⟨hs0, hGs0⟩ ↦ ⟨hs0, ?_⟩⟩
    by_cases hs1 : s = 1
    · exact Or.inl hs1
    · refine Or.inr fun h0 ↦ hGs0 ?_
      rw [← hG_eq s hs0 hs1, h0, mul_zero]
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have h1 : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1
    have h2 : {z : ℂ | G z ≠ 0} ∈ 𝓝 s :=
      (hG_an s hs.1).continuousAt.eventually_ne (hG_ne s hs)
    filter_upwards [h1, h2] with z hz1 hz2
    exact hU_eq.symm ▸ ⟨hz1, hz2⟩
  refine ⟨logDeriv G, ?_, hU_open, ?_⟩
  · intro s hs
    have heq : logDeriv G = fun z ↦ deriv G z / G z := funext (logDeriv_apply G)
    rw [heq]
    exact (hG_an s hs.1).deriv.div (hG_an s hs.1) (hG_ne s hs)
  · intro s hs hs1 hζ
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    have hlog_eq : logDeriv G s = logDeriv ((fun z : ℂ ↦ z - 1) * dedekindZetaC K) s :=
      (logDeriv_congr_nhds <| Filter.eventually_of_mem (hopen.mem_nhds ⟨hs, hs1⟩)
        fun z ⟨hz0, hz1⟩ ↦ (hG_eq z hz0 hz1).symm).eq_of_nhds
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h1sub : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hmul := logDeriv_mul (f := fun z : ℂ ↦ z - 1) (g := dedekindZetaC K) s hsub1 hζ
      (differentiableAt_id.sub_const 1)
      (analyticAt_dedekindZetaC_of_re_pos hs hs1).differentiableAt
    rw [hlog_eq, hmul, logDeriv_apply (fun z : ℂ ↦ z - 1), deriv_sub_const, deriv_id'']
    field_simp [hsub1, h1sub]
    ring

/-! ### 2. Twisted von Mangoldt function and Dirichlet polynomials -/

/-- **The twisted ideal von Mangoldt function** `I ↦ χ(I) Λ_K(I)` attached to a unitary Hecke
character `χ` (`χ.shift = 0`). -/
def twistedVonMangoldt (χ : HeckeCharacter K) (hχ : χ.shift = 0) : IdealArithmeticFunction K :=
  (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform

/-- Definitional equation for `twistedVonMangoldt`. -/
theorem twistedVonMangoldt_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    twistedVonMangoldt χ hχ =
      (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction.vonMangoldtTransform := (rfl)

/-- For the trivial Hecke character `1`, `twistedVonMangoldt` equals the ideal von Mangoldt
function `IdealArithmeticFunction.vonMangoldt`. -/
@[simp]
theorem twistedVonMangoldt_one :
    twistedVonMangoldt (1 : HeckeCharacter K) HeckeCharacter.shift_one =
      IdealArithmeticFunction.vonMangoldt := by
  rw [twistedVonMangoldt_def, unitaryHeckeWeight_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one,
    IdealArithmeticFunction.vonMangoldtTransform_one]

/-- Pointwise norm domination `‖χ(I) Λ_K(I)‖ ≤ ‖Λ_K(I)‖` for every nonzero integral ideal `I`. -/
theorem norm_twistedVonMangoldt_le_vonMangoldt (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (I : (Ideal (𝓞 K))⁰) :
    ‖twistedVonMangoldt χ hχ I‖ ≤
      ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖ := by
  rw [twistedVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply, norm_mul]
  have hle : ‖(unitaryHeckeWeight χ hχ).toIdealArithmeticFunction I‖ ≤ 1 := by
    simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
      (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))
  exact mul_le_of_le_one_left (norm_nonneg _) hle

/-- The norm-regrouped Dirichlet series of `twistedVonMangoldt χ hχ` is absolutely convergent on
`{s : ℂ | 1 < s.re}`. -/
theorem LSeriesSummable_normCoeff_twistedVonMangoldt (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff K (twistedVonMangoldt χ hχ)) s := by
  have habs : idealAbscissaOfAbsConv K
      (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
        (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))) hs
  exact (regroupByNorm K
    (IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs).hasSum).LSeriesSummable

/-- On `{s : ℂ | 1 < s.re}`, the L-series of `normCoeff K (twistedVonMangoldt χ hχ)` equals
`-logDeriv (unitaryHeckeL χ hχ) s`. -/
theorem LSeries_normCoeff_twistedVonMangoldt_eq_neg_logDeriv_unitaryHeckeL
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (twistedVonMangoldt χ hχ)) s = -logDeriv (unitaryHeckeL χ hχ) s := by
  set w := unitaryHeckeWeight χ hχ
  have habs : idealAbscissaOfAbsConv K w.1.toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply] using
        w.norm_le_one (I : Ideal (𝓞 K))) hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform w.1 habs
  have hL : LSeries (normCoeff K (twistedVonMangoldt χ hχ)) s =
      ∑' I, idealTerm K w.1.toIdealArithmeticFunction.vonMangoldtTransform s I := by
    rw [twistedVonMangoldt_def, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact (regroupByNorm K hsum.hasSum).LSeries_eq
  have hlog_eq : logDeriv (unitaryHeckeL χ hχ) s =
      logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s := by
    refine (logDeriv_congr_nhds ?_).eq_of_nhds
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    rw [unitaryHeckeL_eq_LSeries χ hχ hz, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  rw [hL, hlog_eq, hlog, neg_neg]

/-- **Truncated Dirichlet polynomial** `∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I) ^ s` of the twisted ideal
von Mangoldt function. -/
def twistedVonMangoldtDirichletPoly (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) (s : ℂ) : ℂ :=
  ∑ I ∈ idealsLE K x,
    twistedVonMangoldt χ hχ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s

/-- Definitional equation for `twistedVonMangoldtDirichletPoly`. -/
theorem twistedVonMangoldtDirichletPoly_def (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) (s : ℂ) :
    twistedVonMangoldtDirichletPoly χ hχ x s =
      ∑ I ∈ idealsLE K x,
        twistedVonMangoldt χ hχ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s := (rfl)

/-- Every truncated twisted von Mangoldt Dirichlet polynomial is an entire function of `s`. -/
theorem differentiable_twistedVonMangoldtDirichletPoly (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) :
    Differentiable ℂ (twistedVonMangoldtDirichletPoly χ hχ x) := fun s ↦ by
  have hfun : twistedVonMangoldtDirichletPoly χ hχ x =
      fun z : ℂ ↦ ∑ I ∈ idealsLE K x,
        twistedVonMangoldt χ hχ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ z :=
    funext (twistedVonMangoldtDirichletPoly_def χ hχ x)
  rw [hfun]
  refine DifferentiableAt.fun_sum fun I _ ↦ ?_
  have hN0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos_nz I).ne'
  exact (differentiableAt_const _).div (differentiableAt_id.const_cpow (Or.inl hN0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hN0))

/-- Every truncated twisted von Mangoldt Dirichlet polynomial is complex-analytic on any set
`S : Set ℂ`. -/
theorem analyticOnNhd_twistedVonMangoldtDirichletPoly (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (x : ℝ) {S : Set ℂ} :
    AnalyticOnNhd ℂ (twistedVonMangoldtDirichletPoly χ hχ x) S :=
  fun s _ ↦ (differentiable_twistedVonMangoldtDirichletPoly χ hχ x).analyticAt s

/-- Twisting `χ` by an imaginary norm power `‖·‖^{it}` shifts `twistedVonMangoldtDirichletPoly`
in `s` by `+ i t`. -/
theorem twistedVonMangoldtDirichletPoly_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t x : ℝ) (s : ℂ) :
    twistedVonMangoldtDirichletPoly (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t) x s =
      twistedVonMangoldtDirichletPoly χ hχ x (s + Complex.I * t) := by
  rw [twistedVonMangoldtDirichletPoly_def, twistedVonMangoldtDirichletPoly_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hN0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos_nz I).ne'
  rw [twistedVonMangoldt_def, twistedVonMangoldt_def,
    IdealArithmeticFunction.vonMangoldtTransform_apply,
    IdealArithmeticFunction.vonMangoldtTransform_apply,
    unitaryHeckeWeight_mul_normPow χ hχ t,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    UnitaryIdealWeight.val_normTwist,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_normTwist,
    ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    Complex.cpow_add _ _ hN0]
  dsimp only
  rw [Complex.cpow_neg]
  have hpow0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  have hs0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  field_simp [hpow0, hs0]

/-- Expresses `twistedVonMangoldtDirichletPoly χ hχ x s` as an `idealSummatory` of `idealTerm`. -/
theorem twistedVonMangoldtDirichletPoly_eq_idealSummatory (χ : HeckeCharacter K)
    (hχ : χ.shift = 0) (x : ℝ) (s : ℂ) :
    twistedVonMangoldtDirichletPoly χ hχ x s =
      idealSummatory K (idealTerm K (twistedVonMangoldt χ hχ) s) x := by
  rw [twistedVonMangoldtDirichletPoly_def, idealSummatory_apply]
  exact Finset.sum_congr rfl fun I _ ↦ (idealTerm_def _ _ _ _).symm

/-- At `s = 0`, `twistedVonMangoldtDirichletPoly` reduces to the summatory function
`idealSummatory K (twistedVonMangoldt χ hχ) x`. -/
@[simp]
theorem twistedVonMangoldtDirichletPoly_zero (χ : HeckeCharacter K) (hχ : χ.shift = 0) (x : ℝ) :
    twistedVonMangoldtDirichletPoly χ hχ x 0 =
      idealSummatory K (twistedVonMangoldt χ hχ) x := by
  simp [twistedVonMangoldtDirichletPoly_def, idealSummatory_apply]

end

/-! ### 3. Endpoint-avoiding cutoffs, polar kernels, and sub-polynomial decay limits -/

section

/-- **Endpoint-avoiding cutoff set** for Perron summation: real numbers that are either exact
integers or lie at distance at least `b` from the nearest integer. -/
def endpointAvoidingSet (b : ℝ) : Set ℝ :=
  Set.range (Int.cast : ℤ → ℝ) ∪ {x : ℝ | b ≤ Real.distInt x}

/-- Definitional equation for `endpointAvoidingSet`. -/
theorem endpointAvoidingSet_def (b : ℝ) :
    endpointAvoidingSet b = Set.range (Int.cast : ℤ → ℝ) ∪ {x : ℝ | b ≤ Real.distInt x} := (rfl)

/-- Membership characterization for `endpointAvoidingSet`. -/
@[simp]
theorem mem_endpointAvoidingSet {b x : ℝ} :
    x ∈ endpointAvoidingSet b ↔ (∃ n : ℤ, (n : ℝ) = x) ∨ b ≤ Real.distInt x := Iff.rfl

/-- Every integer belongs to `endpointAvoidingSet b`. -/
theorem intCast_mem_endpointAvoidingSet (b : ℝ) (n : ℤ) :
    (n : ℝ) ∈ endpointAvoidingSet b :=
  Or.inl ⟨n, rfl⟩

/-- Every natural number belongs to `endpointAvoidingSet b`. -/
theorem natCast_mem_endpointAvoidingSet (b : ℝ) (n : ℕ) :
    (n : ℝ) ∈ endpointAvoidingSet b :=
  Or.inl ⟨(n : ℤ), by simp⟩

/-- Any real number at distance at least `b` from the nearest integer belongs to
`endpointAvoidingSet b`. -/
theorem mem_endpointAvoidingSet_of_distInt_ge {b x : ℝ} (hx : b ≤ Real.distInt x) :
    x ∈ endpointAvoidingSet b :=
  Or.inr hx

/-- For every `b : ℝ`, the filter `atTop ⊓ 𝓟 (endpointAvoidingSet b)` is nontrivial (`NeBot`). -/
theorem neBot_atTop_inf_principal_endpointAvoidingSet (b : ℝ) :
    (atTop ⊓ 𝓟 (endpointAvoidingSet b)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hS
  obtain ⟨n, hn⟩ := exists_nat_ge M
  exact ⟨(n : ℝ), hM (n : ℝ) hn, natCast_mem_endpointAvoidingSet b n⟩

/-- **Removable-singularity extension of the Perron polar kernel**
`s ↦ (1 - x ^ (z₀ - s)) / (z₀ - s)`, defined via `dslope` at `z₀`. -/
def polarKernelExt (x : ℝ) (z₀ : ℂ) : ℂ → ℂ :=
  dslope (fun z : ℂ ↦ (x : ℂ) ^ (z₀ - z)) z₀

/-- Definitional equation for `polarKernelExt`. -/
theorem polarKernelExt_def (x : ℝ) (z₀ : ℂ) :
    polarKernelExt x z₀ = dslope (fun z : ℂ ↦ (x : ℂ) ^ (z₀ - z)) z₀ := (rfl)

/-- Away from `z₀`, `polarKernelExt x z₀ s` equals `(1 - x ^ (z₀ - s)) / (z₀ - s)`. -/
theorem polarKernelExt_of_ne (x : ℝ) {z₀ s : ℂ} (hs : s ≠ z₀) :
    polarKernelExt x z₀ s = (1 - (x : ℂ) ^ (z₀ - s)) / (z₀ - s) := by
  rw [polarKernelExt_def, dslope_of_ne _ hs, slope_def_field, sub_self, Complex.cpow_zero]
  have h1 : s - z₀ ≠ 0 := sub_ne_zero.mpr hs
  have h2 : z₀ - s ≠ 0 := sub_ne_zero.mpr hs.symm
  field_simp [h1, h2]
  ring

/-- For `0 < x`, the removable-singularity value `polarKernelExt x z₀ z₀` equals `-log x`. -/
theorem polarKernelExt_self {x : ℝ} (hx : 0 < x) (z₀ : ℂ) :
    polarKernelExt x z₀ z₀ = -(Real.log x : ℂ) := by
  rw [polarKernelExt_def, dslope_same]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsub : HasDerivAt (fun z : ℂ ↦ z₀ - z) (-1) z₀ := by
    simpa using (hasDerivAt_id z₀).const_sub z₀
  have hcomp := hsub.const_cpow (Or.inl hx0)
  rw [hcomp.deriv, sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_log hx.le]
  ring

/-- For `0 < x`, `polarKernelExt x z₀` is entire on `ℂ`. -/
theorem differentiable_polarKernelExt {x : ℝ} (hx : 0 < x) (z₀ : ℂ) :
    Differentiable ℂ (polarKernelExt x z₀) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hf : Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z₀ - z)) := fun z ↦
    ((differentiableAt_const z₀).sub differentiableAt_id).const_cpow (Or.inl hx0)
  rw [polarKernelExt_def, ← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem,
    differentiableOn_univ]
  exact hf

/-- For `0 < x`, `(1 - x ^ (z₀ - s)) / (z₀ - s) → -log x` as `s → z₀` (`s ≠ z₀`). -/
theorem tendsto_polarKernelExt {x : ℝ} (hx : 0 < x) (z₀ : ℂ) :
    Tendsto (fun s : ℂ ↦ (1 - (x : ℂ) ^ (z₀ - s)) / (z₀ - s)) (𝓝[≠] z₀)
      (𝓝 (-(Real.log x : ℂ))) := by
  have hcont : Tendsto (polarKernelExt x z₀) (𝓝[≠] z₀) (𝓝 (-(Real.log x : ℂ))) := by
    rw [← polarKernelExt_self hx z₀]
    exact (differentiable_polarKernelExt hx z₀ z₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact polarKernelExt_of_ne x hs

/-- **Sub-polynomial decay limit `(B.7.1.15)` (general power):** for any `A > 0` and `k : ℕ`,
`(log y) ^ k / exp (A * y / log y) → 0` as `y → ∞`. -/
theorem tendsto_pow_log_div_exp_div_log_atTop {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Tendsto (fun y : ℝ ↦ (Real.log y) ^ k / Real.exp (A * y / Real.log y)) atTop (𝓝 0) := by
  have hA4 : 0 < A / 4 := by positivity
  have hlim : Tendsto
      (fun y : ℝ ↦ (4 / A) ^ k *
        (((A / 4) * Real.log y) ^ k * Real.exp (-((A / 4) * Real.log y))))
      atTop (𝓝 0) := by
    have hv : Tendsto (fun y : ℝ ↦ (A / 4) * Real.log y) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hA4 Real.tendsto_log_atTop
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hv
    simpa only [Function.comp_apply, mul_zero] using h0.const_mul ((4 / A) ^ k)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_nonneg (pow_nonneg (Real.log_nonneg hy.le) k) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
    have hu : 0 < Real.log y := Real.log_pos hy
    have hhalf : Real.log y / 2 ≤ Real.exp (Real.log y / 2) :=
      le_trans (by linarith) (Real.add_one_le_exp (Real.log y / 2))
    have hsq : (Real.log y) ^ 2 / 4 ≤ y := by
      have h1 : (Real.log y / 2) ^ 2 ≤ Real.exp (Real.log y / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      have h2 : Real.exp (Real.log y / 2) ^ 2 = y := by
        rw [← Real.exp_nat_mul]
        have : (2 : ℕ) * (Real.log y / 2) = Real.log y := by push_cast; ring
        rw [this, Real.exp_log (zero_lt_one.trans hy)]
      linarith [h1, h2]
    have hexp_le : (A / 4) * Real.log y ≤ A * y / Real.log y := by
      rw [le_div_iff₀ hu]
      nlinarith
    have hdiv_le : (Real.log y) ^ k / Real.exp (A * y / Real.log y) ≤
        (Real.log y) ^ k / Real.exp ((A / 4) * Real.log y) :=
      div_le_div_of_nonneg_left (pow_nonneg hu.le k) (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_le)
    refine hdiv_le.trans_eq ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_pow, mul_div_assoc', ← mul_assoc, ← mul_pow]
    have hcancel : (4 / A) * (A / 4) = 1 := by field_simp [hA.ne']
    rw [hcancel, one_pow, one_mul]

/-- **Sub-polynomial decay limit `(B.7.1.15)` (linear case):** for any `A > 0`,
`log y / exp (A * y / log y) → 0` as `y → ∞`. -/
theorem tendsto_log_div_exp_div_log_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (fun y : ℝ ↦ Real.log y / Real.exp (A * y / Real.log y)) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_log_div_exp_div_log_atTop hA 1

/-- **Sub-polynomial decay limit `(B.7.1.15)` (iterated-logarithm form):** for any `A > 0` and
`k : ℕ`, `(log (log x)) ^ k / x ^ (A / log (log x)) → 0` as `x → ∞`. -/
theorem tendsto_pow_log_log_div_rpow_div_log_log_atTop {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ k / x ^ (A / Real.log (Real.log x)))
      atTop (𝓝 0) := by
  have hcomp := (tendsto_pow_log_div_exp_div_log_atTop hA k).comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_div_left_comm, ← mul_div_assoc]

end

end TauCeti.LFunctions
