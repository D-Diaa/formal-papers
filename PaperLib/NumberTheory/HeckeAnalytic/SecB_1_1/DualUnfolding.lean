/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1_1.GammaAsymptotics

import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Trace-dual lattice identification and dual Mellin unfolding for Hecke L-functions

This helper file establishes the trace-dual unfolding of the Mellin functional-equation pairs
attached to normalized unitary Hecke characters (`mellin_dual_bound_for_class`), expressing the
dual Mellin transform on `Re s = -δ` (`δ > 0`) as `heckeGammaFactor p (-m) (-v) (1 + δ - i t)`
times a uniformly bounded Dirichlet series over the trace-dual ideal lattice.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate ComplexOrder NumberField Pointwise nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

private def localCosetDualWeight (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

private theorem norm_localCosetDualWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖localCosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  unfold localCosetDualWeight
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero, mul_one]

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
    have hx : x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ := Subtype.ext (by simp)
    conv_lhs => rw [hx]; exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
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
  rw [h1]
  have h2 : (fun ξ : mixedDual K L ↦
      mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K a (ξ : mixedSpace K) : ℂ))) =
      fun ξ : mixedDual K L ↦
        ((-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
            archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    funext ξ; rw [mixedFourier_archGaussianHarmonic p m y hy]; ring
  have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
    funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
  rw [hf_eq, h2, tsum_mul_left]; ring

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
    rw [← hswap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull]
  have hW := archWeight_mul_inv_pow p m v hy
  set S_dual : ℂ := ∑' ξ : mixedDual K L,
    localCosetDualWeight L M c (ξ : mixedSpace K) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)
  change archWeight p m v y * (C₀ * S_dual) =
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * ((ZLattice.covolume L : ℂ)⁻¹ *
      (-Complex.I) ^ harmonicDeg p m * (archWeight p m (-v) y⁻¹ * S_dual))
  rw [← hW]
  dsimp only [C₀]
  ring

/-- Exposed local copy of `weightedMellinFEPair` with accessible fields. -/
def heckeClassFEPair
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
      have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
        ext x; simp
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

@[simp]
theorem heckeClassFEPair_f
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (heckeClassFEPair p m v hv hD hLM hc_per).f = weightedMellinKernel p m v D M c := by
  rfl

@[simp]
theorem heckeClassFEPair_f₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (heckeClassFEPair p m v hv hD hLM hc_per).f₀ = weightedMellinConst p m v D M c := by
  rfl

@[simp]
theorem heckeClassFEPair_k
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (heckeClassFEPair p m v hv hD hLM hc_per).k = 1 / 2 := by
  rfl

@[simp]
theorem heckeClassFEPair_ε
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (heckeClassFEPair p m v hv hD hLM hc_per).ε = 1 := by
  rfl

/-! ### 3. Trace-dual lattice identification and dual Mellin unfolding -/

private theorem exists_nat_mul_dual_eq_coeIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (d : ℕ) (J' : (Ideal (𝓞 K))⁰), 0 < d ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) *
          FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.coeIdeal (J' : Ideal (𝓞 K)) := by
  set I_dual : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)
  have hI_dual_ne : I_dual ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero
  obtain ⟨a, aI, ha0, hI_eq⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I_dual
  have ha_span_ne : Ideal.span ({a} : Set (𝓞 K)) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using ha0
  set d : ℕ := Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K)))
  have hd_pos : 0 < d := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr ha_span_ne)
  have hd_mem : (d : 𝓞 K) ∈ Ideal.span ({a} : Set (𝓞 K)) := Ideal.absNorm_mem _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hd_mem
  have hdK : (d : K) = algebraMap (𝓞 K) K a * algebraMap (𝓞 K) K b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simpa [map_mul, map_natCast] using h
  have haK_ne : algebraMap (𝓞 K) K a ≠ 0 := by
    intro h0
    exact ha0 (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have hmul_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) * I_dual =
      FractionalIdeal.coeIdeal (Ideal.span ({b} : Set (𝓞 K)) * aI) := by
    rw [hI_eq, hdK, map_mul]
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b) *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)⁻¹ *
              FractionalIdeal.coeIdeal aI)
        = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)⁻¹) *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b) *
              FractionalIdeal.coeIdeal aI) := by ring
      _ = 1 * (FractionalIdeal.coeIdeal (Ideal.span ({b} : Set (𝓞 K))) *
            FractionalIdeal.coeIdeal aI) := by
          rw [← map_mul, mul_inv_cancel₀ haK_ne, map_one,
            FractionalIdeal.coeIdeal_span_singleton]
      _ = FractionalIdeal.coeIdeal (Ideal.span ({b} : Set (𝓞 K)) * aI) := by
          rw [one_mul, FractionalIdeal.coeIdeal_mul]
  have hJ'_ne : Ideal.span ({b} : Set (𝓞 K)) * aI ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hmul_eq
    have hdK_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hsp_ne : FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) ≠ 0 :=
      mt FractionalIdeal.spanSingleton_eq_zero_iff.mp hdK_ne
    exact mul_ne_zero hsp_ne hI_dual_ne hmul_eq
  refine ⟨d, ⟨Ideal.span ({b} : Set (𝓞 K)) * aI, mem_nonZeroDivisors_of_ne_zero hJ'_ne⟩,
    hd_pos, hmul_eq⟩

omit [NumberField K] in
private theorem mixedEmbedding_natCast_inv_mul (d : ℕ) (y : K) :
    mixedEmbedding K ((d : K)⁻¹ * y) = ((d : ℝ)⁻¹ : ℝ) • mixedEmbedding K y := by
  ext w
  · simp [mixedEmbedding_apply_isReal, map_mul, map_inv₀, map_natCast]
  · simp [mixedEmbedding_apply_isComplex, map_mul, map_inv₀, map_natCast, Complex.real_smul]

private def traceDualEquiv {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {d : ℕ} (hd : 0 < d)
    {J' : (Ideal (𝓞 K))⁰}
    (hJ' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) *
        FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.coeIdeal (J' : Ideal (𝓞 K))) :
    idealLattice K (FractionalIdeal.mk0 K J') ≃ mixedDual K (idealLattice K I) :=
  let I_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)
  have hdK_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdR_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hI_dual_eq : (I_dual : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K)⁻¹ *
        FractionalIdeal.coeIdeal (J' : Ideal (𝓞 K)) := by
    calc (I_dual : FractionalIdeal (𝓞 K)⁰ K)
        = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K)⁻¹ *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K)) *
            FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [← map_mul, inv_mul_cancel₀ hdK_ne, map_one, one_mul]; rfl
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K)⁻¹ *
            FractionalIdeal.coeIdeal (J' : Ideal (𝓞 K)) := by rw [mul_assoc, hJ']
  have hmem_to : ∀ x : idealLattice K (FractionalIdeal.mk0 K J'),
      traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • (x : mixedSpace K)) ∈
        mixedDual K (idealLattice K I) := by
    intro x
    rw [mixedDual_idealLattice (I := I) (J := I_dual) rfl]
    refine Submodule.mem_map.mpr ⟨((d : ℝ)⁻¹ : ℝ) • (x : mixedSpace K), ?_, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J')).mp x.2
    rw [mem_idealLattice]
    refine ⟨(d : K)⁻¹ * y, ?_, by rw [mixedEmbedding_natCast_inv_mul, hxy]⟩
    rw [SetLike.mem_coe, hI_dual_eq]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy
  have hmem_inv : ∀ ξ : mixedDual K (idealLattice K I),
      (d : ℝ) • (traceToEuclidean K).symm (ξ : mixedSpace K) ∈
        idealLattice K (FractionalIdeal.mk0 K J') := by
    intro ξ
    have hξ : (ξ : mixedSpace K) ∈
        (idealLattice K I_dual).map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) := by
      rw [← mixedDual_idealLattice (I := I) (J := I_dual) rfl]; exact ξ.2
    obtain ⟨z, hz, htz⟩ := Submodule.mem_map.mp hξ
    have hsymm : (traceToEuclidean K).symm (ξ : mixedSpace K) = z := by
      have : traceToEuclidean K z = (ξ : mixedSpace K) := htz
      rw [← this, ContinuousLinearEquiv.symm_apply_apply]
    rw [hsymm]
    obtain ⟨y, hy, hyz⟩ := (mem_idealLattice K I_dual).mp hz
    rw [mem_idealLattice]
    refine ⟨(d : K) * y, ?_, ?_⟩
    · change (d : K) * y ∈ FractionalIdeal.coeIdeal (J' : Ideal (𝓞 K))
      rw [← hJ']
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy
    · have h1 := mixedEmbedding_natCast_inv_mul d ((d : K) * y)
      rw [inv_mul_cancel_left₀ hdK_ne, hyz] at h1
      have h2 := congrArg ((d : ℝ) • ·) h1.symm
      simpa [smul_smul, mul_inv_cancel₀ hdR_ne] using h2
  { toFun := fun x ↦ ⟨traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • (x : mixedSpace K)), hmem_to x⟩
    invFun := fun ξ ↦ ⟨(d : ℝ) • (traceToEuclidean K).symm (ξ : mixedSpace K), hmem_inv ξ⟩
    left_inv := fun x ↦ Subtype.ext (by
      simp only [ContinuousLinearEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hdR_ne,
        one_smul])
    right_inv := fun ξ ↦ Subtype.ext (by
      simp only [smul_smul, inv_mul_cancel₀ hdR_ne, one_smul,
        ContinuousLinearEquiv.apply_symm_apply]) }

omit [NumberField K] in
private theorem harmonicPlaceDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  by_cases hw : w.IsReal
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [harmonicPlaceDeg_isComplex p (-m) ⟨w, hwc⟩, harmonicPlaceDeg_isComplex p m ⟨w, hwc⟩,
      Pi.neg_apply, Int.natAbs_neg]

private theorem harmonicDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    harmonicDeg p (-m) = harmonicDeg p m := by
  rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by simp [Pi.neg_apply, Int.natAbs_neg]

private theorem archWeight_neg_m
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (y : realSpace K) :
    archWeight p (-m) v y = archWeight p m v y := by
  rw [archWeight_def, archWeight_def]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [harmonicPlaceDeg_neg]

private theorem harmonicPoly_traceToEuclidean_smul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) {d : ℕ} (x : mixedSpace K) :
    harmonicPoly p m (traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • x)) =
      (∏ w : InfinitePlace K, ((mult w : ℂ) * (d : ℂ)⁻¹) ^ harmonicPlaceDeg p m w) *
        harmonicPoly p (-m) x := by
  rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod]
  have hreal :
      (∏ w : {w : InfinitePlace K // w.IsReal},
          if p w then ((traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • x)).1 w : ℂ) else 1) =
        (∏ w : {w : InfinitePlace K // w.IsReal},
          ((mult w.1 : ℂ) * (d : ℂ)⁻¹) ^ harmonicPlaceDeg p m w.1) *
        (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isReal, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      harmonicPlaceDeg_isReal, mult_isReal w]
    cases p w <;> simp
  have hcplx :
      (∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ m w then ((traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • x)).2 w) ^ (m w).natAbs
          else conj ((traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • x)).2 w) ^ (m w).natAbs) =
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          ((mult w.1 : ℂ) * (d : ℂ)⁻¹) ^ harmonicPlaceDeg p m w.1) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
          else conj (x.2 w) ^ ((-m) w).natAbs) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isComplex, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
      harmonicPlaceDeg_isComplex, mult_isComplex w, Pi.neg_apply, Int.natAbs_neg]
    have hcoord : (2 : ℂ) * conj ((((d : ℝ)⁻¹ : ℝ) : ℂ) * x.2 w) =
        ((2 : ℂ) * (d : ℂ)⁻¹) * conj (x.2 w) := by
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
    rw [hcoord, Nat.cast_ofNat]
    rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
    · have h1 : ¬ (0 ≤ m w) := not_le.mpr hlt
      have h2 : 0 ≤ -(m w) := neg_nonneg.mpr hlt.le
      rw [ite_eq_right h1, ite_eq_left h2, map_mul, map_mul, map_ofNat, map_inv₀, map_natCast,
        Complex.conj_conj, mul_pow]
    · rw [heq]; simp
    · have h1 : 0 ≤ m w := hgt.le
      have h2 : ¬ (0 ≤ -(m w)) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, mul_pow]
  rw [hreal, hcplx]; ring

private theorem archGaussian_traceToEuclidean_smul {d : ℕ} (hd : 0 < d)
    (y : realSpace K) (x : mixedSpace K) :
    archGaussian y (traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • x)) =
      archGaussian ((fun w : InfinitePlace K ↦ ((mult w : ℝ) * (d : ℝ)⁻¹) ^ 2) * y) x := by
  rw [archGaussian_apply, archGaussian_apply]
  congr 3
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [normAtPlace_traceToEuclidean, normAtPlace_smul,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd)), Pi.mul_apply]
  ring

private theorem archChar_mul_neg_eq_one
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    archChar p m v x * archChar p (-m) (-v) x = 1 := by
  have hpos (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have hhp : harmonicPoly p m x * harmonicPoly p (-m) x =
      ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) := by
    rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod]
    have hreal :
        (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
          (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) =
        ∏ w : {w : InfinitePlace K // w.IsReal},
          (normAtPlace w.1 x : ℂ) ^ (2 * harmonicPlaceDeg p m w.1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [harmonicPlaceDeg_isReal, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
      cases p w
      · simp
      · simp only [↓reduceIte, mul_one, ← sq, ← Complex.ofReal_pow, sq_abs]
    have hcplx :
        (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else conj (x.2 w) ^ (m w).natAbs) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs else conj (x.2 w) ^ ((-m) w).natAbs) =
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          (normAtPlace w.1 x : ℂ) ^ (2 * harmonicPlaceDeg p m w.1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [harmonicPlaceDeg_isComplex, normAtPlace_apply_of_isComplex w.2, Pi.neg_apply,
        Int.natAbs_neg]
      have hmul_conj : x.2 w * conj (x.2 w) = ((‖x.2 w‖ : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
      · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left (neg_nonneg.mpr hlt.le), ← mul_pow,
          mul_comm, hmul_conj, ← pow_mul]
      · rw [heq]; simp
      · rw [ite_eq_left hgt.le, ite_eq_right (by omega), ← mul_pow, hmul_conj, ← pow_mul]
    calc ((∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
            ∏ w : {w : InfinitePlace K // w.IsComplex},
              if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else conj (x.2 w) ^ (m w).natAbs) *
          ((∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
            ∏ w : {w : InfinitePlace K // w.IsComplex},
              if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
              else conj (x.2 w) ^ ((-m) w).natAbs)
        = ((∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
            ∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
          ((∏ w : {w : InfinitePlace K // w.IsComplex},
              if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else conj (x.2 w) ^ (m w).natAbs) *
            ∏ w : {w : InfinitePlace K // w.IsComplex},
              if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
              else conj (x.2 w) ^ ((-m) w).natAbs) := by ring
      _ = _ := by rw [hreal, hcplx]
  rw [archChar_def, archChar_def]
  calc (harmonicPoly p m x *
          ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^
            (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ))) *
        (harmonicPoly p (-m) x *
          ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^
            (-(harmonicPlaceDeg p (-m) w : ℂ) + Complex.I * (mult w : ℂ) * ((-v) w : ℂ)))
      = (harmonicPoly p m x * harmonicPoly p (-m) x) *
          ((∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^
              (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ))) *
            ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^
              (-(harmonicPlaceDeg p (-m) w : ℂ) + Complex.I * (mult w : ℂ) * ((-v) w : ℂ))) := by
        ring
    _ = ∏ w : InfinitePlace K,
          ((normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) *
            ((normAtPlace w x : ℂ) ^
              (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) *
            (normAtPlace w x : ℂ) ^
              (-(harmonicPlaceDeg p (-m) w : ℂ) + Complex.I * (mult w : ℂ) * ((-v) w : ℂ)))) := by
        rw [hhp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = 1 := by
        refine Finset.prod_eq_one fun w _ ↦ ?_
        have hw0 : (normAtPlace w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos w).ne'
        rw [harmonicPlaceDeg_neg, Pi.neg_apply, Complex.ofReal_neg,
          ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hw0, ← Complex.cpow_add _ _ hw0]
        have hexp : ((2 * harmonicPlaceDeg p m w : ℕ) : ℂ) +
            ((-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) +
              (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * -(v w : ℂ))) = 0 := by
          push_cast; ring
        rw [hexp, Complex.cpow_zero]

private theorem finiteCondLatticeWeight_unit_inv_smul
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    finiteCondLatticeWeight χ J (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K ((u : 𝓞 K) : K)) *
        finiteCondLatticeWeight χ J x := by
  have hx := idealLatticePreimage_spec J x
  set a : 𝓞 K := idealLatticePreimage J x with ha_def
  have hux_emb : mixedEmbedding K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * a : 𝓞 K) =
      ((u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x :
        idealLattice K (FractionalIdeal.mk0 K J)) : mixedSpace K) := by
    rw [Units.unitSMulIdealLatticeEquiv_apply, ← hx.2, mixedEmbedding.unitSMul_smul, ← map_mul]
    simp
  rw [finiteCondLatticeWeight_eq χ J _ hux_emb, finiteCondLatticeWeight_eq χ J x hx.2]
  have huinv_cop : ∀ v ∈ (finiteConductorModulus χ).support, ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∉ v.asIdeal :=
    fun v _ hm ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u⁻¹.isUnit)
  have huinvK : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u⁻¹.ne_zero
  set uinvK : Kˣ := Units.mk0 (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) huinvK
  have hprin_u : toPrincipalIdeal (𝓞 K) K uinvK = 1 := by
    apply Units.ext
    rw [Units.val_one, coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u⁻¹.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hu_mem : toPrincipalIdeal (𝓞 K) K uinvK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
    rw [hprin_u]; exact Subgroup.one_mem _
  have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uinvK hu_mem
  have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uinvK, hu_mem⟩ : ℂ) = 1 := by
    have heq : (⟨toPrincipalIdeal (𝓞 K) K uinvK, hu_mem⟩ :
        idealsPrimeTo (finiteConductorModulus χ)) = 1 := Subtype.ext hprin_u
    rw [heq, map_one, Units.val_one]
  have huinv_prod : finiteCondWeightRing χ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uinvK : K)) = 1 := by
    rw [finiteCondWeightRing_apply_of_ne_zero χ u⁻¹.ne_zero huinv_cop,
      ← prod_infiniteComponent_inv_eq_archChar hχ havg uinvK, ← Units.val_mul, ← hu_id, h1]
  have harch_inv : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K ((u : 𝓞 K) : K)) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uinvK : K)) = 1 := by
    rw [← archChar_mul, ← map_mul]
    have hmul : (((u : 𝓞 K) : K) * (uinvK : K)) = 1 := by
      change ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hmul, map_one]
    have h1_hp : harmonicPoly (heckeRealParity χ) (heckeComplexFreq χ) (1 : mixedSpace K) = 1 := by
      rw [harmonicPoly_def]
      have ha1 : (∏ w : {w : InfinitePlace K // w.IsReal},
          if heckeRealParity χ w then ((1 : mixedSpace K).1 w : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun w _ ↦ by cases heckeRealParity χ w <;> simp
      have hb1 : (∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ heckeComplexFreq χ w then ((1 : mixedSpace K).2 w) ^ (heckeComplexFreq χ w).natAbs
          else conj ((1 : mixedSpace K).2 w) ^ (heckeComplexFreq χ w).natAbs) = 1 :=
        Finset.prod_eq_one fun w _ ↦ by split_ifs <;> simp
      rw [ha1, hb1, mul_one]
    rw [archChar_def, h1_hp, one_mul]
    exact Finset.prod_eq_one fun w _ ↦ by simp
  have hchar_ne : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (mixedEmbedding K (uinvK : K)) ≠ 0 :=
    right_ne_zero_of_mul_eq_one harch_inv
  have hring_eq : finiteCondWeightRing χ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K ((u : 𝓞 K) : K)) :=
    mul_right_cancel₀ hchar_ne (huinv_prod.trans harch_inv.symm)
  by_cases hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal
  · rw [finiteCondWeightRing_mul_of_coprime χ huinv_cop hcop, hring_eq]
  · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support,
        ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * a ∉ v.asIdeal := by
      intro h
      exact hcop fun v hv ha_mem ↦ h v hv (v.asIdeal.mul_mem_left _ ha_mem)
    rw [finiteCondWeightRing_apply_of_not_coprime χ hnot,
      finiteCondWeightRing_apply_of_not_coprime χ hcop, mul_zero]

private theorem localCosetDualWeight_traceToEuclidean_unit_compat
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰)
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    {d : ℕ} (hd : 0 < d) {J' : (Ideal (𝓞 K))⁰}
    (hJ' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) *
        FractionalIdeal.dual ℤ ℚ
          (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
            mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩) :
            FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.coeIdeal (J' : Ideal (𝓞 K)))
    (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J')) :
    localCosetDualWeight
        (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
        (traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) •
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x :
            idealLattice K (FractionalIdeal.mk0 K J')) : mixedSpace K))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (u • (x : mixedSpace K)) =
      localCosetDualWeight
        (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
        (traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • (x : mixedSpace K))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (x : mixedSpace K) := by
  let p := heckeRealParity χ
  let m := heckeComplexFreq χ
  let v := heckeImagExp χ
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M := idealLattice K (FractionalIdeal.mk0 K J)
  let L := idealLattice K (FractionalIdeal.mk0 K (J * 𝔣0))
  let Q := M ⧸ L.comap M.subtype
  let T : mixedSpace K → mixedSpace K := fun z ↦ traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • z)
  have hTx_dual : T (x : mixedSpace K) ∈ mixedDual K L :=
    (traceDualEquiv hd hJ' x).2
  have hinner_u (q : M) :
      mixedInner K (q : mixedSpace K) (T (u • (x : mixedSpace K))) =
        mixedInner K (u • (q : mixedSpace K)) (T (x : mixedSpace K)) := by
    have hq := idealLatticePreimage_spec J q
    have hx := idealLatticePreimage_spec J' x
    set aq : 𝓞 K := idealLatticePreimage J q
    set bx : 𝓞 K := idealLatticePreimage J' x
    have hux : u • (x : mixedSpace K) = mixedEmbedding K (((u : 𝓞 K) : K) * (bx : K)) := by
      rw [← hx.2, mixedEmbedding.unitSMul_smul, ← map_mul]
    have huq : u • (q : mixedSpace K) = mixedEmbedding K (((u : 𝓞 K) : K) * (aq : K)) := by
      rw [← hq.2, mixedEmbedding.unitSMul_smul, ← map_mul]
    dsimp only [T]
    rw [hux, huq, ← hq.2, ← hx.2, ← mixedEmbedding_natCast_inv_mul,
      ← mixedEmbedding_natCast_inv_mul, mixedInner_mixedEmbedding_traceToEuclidean,
      mixedInner_mixedEmbedding_traceToEuclidean]
    congr 2; ring
  have hunit_L (w : (𝓞 K)ˣ) {z : M} (hz : z ∈ L.comap M.subtype) :
      w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z ∈ L.comap M.subtype := by
    rw [Submodule.mem_comap, Submodule.coe_subtype, Units.unitSMulIdealLatticeEquiv_apply]
    exact (w.unitSMul_mem_idealLattice_iff (FractionalIdeal.mk0 K (J * 𝔣0)) z.1).mpr hz
  have hlift (w : (𝓞 K)ˣ) : ∀ z₁ z₂ : M,
      Submodule.Quotient.mk (p := L.comap M.subtype) z₁ = Submodule.Quotient.mk z₂ →
      Submodule.Quotient.mk (p := L.comap M.subtype)
        (w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z₁) =
      Submodule.Quotient.mk (w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z₂) := by
    intro z₁ z₂ h
    rw [Submodule.Quotient.eq] at h ⊢
    have hdiff : w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z₁ -
        w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z₂ =
        w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (z₁ - z₂) := by
      apply Subtype.ext
      rw [Submodule.coe_sub, Units.unitSMulIdealLatticeEquiv_apply,
        Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
        Submodule.coe_sub, mixedEmbedding.unitSMul_smul, mixedEmbedding.unitSMul_smul,
        mixedEmbedding.unitSMul_smul, mul_sub]
    rw [hdiff]
    exact hunit_L w h
  let e_u : Q ≃ Q :=
    { toFun := Quotient.lift (fun z : M ↦
          Submodule.Quotient.mk (p := L.comap M.subtype)
            (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z))
        (fun z₁ z₂ h ↦ hlift u⁻¹ z₁ z₂ (Quotient.sound h))
      invFun := Quotient.lift (fun z : M ↦
          Submodule.Quotient.mk (p := L.comap M.subtype)
            (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z))
        (fun z₁ z₂ h ↦ hlift u z₁ z₂ (Quotient.sound h))
      left_inv := fun q ↦ Quotient.inductionOn' q fun z ↦ by
        change Submodule.Quotient.mk
          (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
            (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z)) =
          Submodule.Quotient.mk z
        congr 1
        apply Subtype.ext
        rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
          smul_inv_smul]
      right_inv := fun q ↦ Quotient.inductionOn' q fun z ↦ by
        change Submodule.Quotient.mk
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
            (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z)) =
          Submodule.Quotient.mk z
        congr 1
        apply Subtype.ext
        rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
          inv_smul_smul] }
  have hcoset_eq : localCosetDualWeight L M (finiteCondLatticeWeight χ J)
        (T ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x :
          idealLattice K (FractionalIdeal.mk0 K J')) : mixedSpace K)) =
      archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)) *
        localCosetDualWeight L M (finiteCondLatticeWeight χ J) (T (x : mixedSpace K)) := by
    rw [Units.unitSMulIdealLatticeEquiv_apply, localCosetDualWeight, localCosetDualWeight,
      Finset.mul_sum]
    refine Fintype.sum_equiv e_u.symm _ _ fun q ↦ ?_
    have heq_cls : Submodule.Quotient.mk (p := L.comap M.subtype) q.out =
        Submodule.Quotient.mk (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
          (e_u.symm q).out) := by
      have h1 : e_u (e_u.symm q) = q := e_u.apply_symm_apply q
      have h2 : Submodule.Quotient.mk (p := L.comap M.subtype) (e_u.symm q).out = e_u.symm q :=
        Quotient.out_eq _
      have h3 : Submodule.Quotient.mk (p := L.comap M.subtype) q.out = q := Quotient.out_eq _
      calc Submodule.Quotient.mk (p := L.comap M.subtype) q.out = q := h3
        _ = e_u (e_u.symm q) := h1.symm
        _ = e_u (Submodule.Quotient.mk (p := L.comap M.subtype) (e_u.symm q).out) := by rw [h2]
        _ = Submodule.Quotient.mk (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
              (e_u.symm q).out) := rfl
    have hdiff_L :
        q.out - u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (e_u.symm q).out ∈
          L.comap M.subtype := (Submodule.Quotient.eq _).mp heq_cls
    have hw_eq : finiteCondLatticeWeight χ J q.out =
        finiteCondLatticeWeight χ J
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (e_u.symm q).out) := by
      have hsum : q.out = u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (e_u.symm q).out +
          ⟨(q.out - u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (e_u.symm q).out : M).1,
            idealLattice_mul_le J 𝔣0 hdiff_L⟩ := Subtype.ext (by simp)
      conv_lhs => rw [hsum]
      exact finiteCondLatticeWeight_add_mem χ J _ ⟨_, hdiff_L⟩
    have hdiff_u : u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q.out - (e_u.symm q).out ∈
        L.comap M.subtype := by
      have h := hunit_L u hdiff_L
      have hval : u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
          (q.out - u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (e_u.symm q).out) =
          u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q.out - (e_u.symm q).out := by
        apply Subtype.ext
        rw [Submodule.coe_sub, Units.unitSMulIdealLatticeEquiv_apply, Submodule.coe_sub,
          Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
          mixedEmbedding.unitSMul_smul, mixedEmbedding.unitSMul_smul, mul_sub,
          ← mixedEmbedding.unitSMul_smul, ← mul_assoc, ← map_mul, ← map_mul,
          Units.mul_inv, map_one, map_one, one_mul]
      rwa [hval] at h
    have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (T (u • (x : mixedSpace K))) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K ((e_u.symm q).out : mixedSpace K) (T (x : mixedSpace K)) : ℂ)) := by
      rw [hinner_u q.out]
      have hdiff_u' : u • (q.out : mixedSpace K) - ((e_u.symm q).out : mixedSpace K) ∈ L := by
        have hm : ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q.out -
            (e_u.symm q).out : M) : mixedSpace K) ∈ L := hdiff_u
        simpa [Submodule.coe_sub, Units.unitSMulIdealLatticeEquiv_apply] using hm
      obtain ⟨n, hn⟩ := mem_mixedDual.mp hTx_dual _ hdiff_u'
      have hsplit : mixedInner K (u • (q.out : mixedSpace K)) (T (x : mixedSpace K)) =
          mixedInner K ((e_u.symm q).out : mixedSpace K) (T (x : mixedSpace K)) + (n : ℝ) := by
        have hlin : mixedInner K (u • (q.out : mixedSpace K) - ((e_u.symm q).out : mixedSpace K))
            (T (x : mixedSpace K)) =
            mixedInner K (u • (q.out : mixedSpace K)) (T (x : mixedSpace K)) -
              mixedInner K ((e_u.symm q).out : mixedSpace K) (T (x : mixedSpace K)) := by
          rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← mixedInnerBilin_apply, map_sub]
          rfl
        linarith
      rw [hsplit, Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I n
      rw [h2pi, mul_one]
    rw [hw_eq, finiteCondLatticeWeight_unit_inv_smul hχ havg J u (e_u.symm q).out, hexp_eq]
    ring
  have hu_norm : mixedEmbedding.norm (mixedEmbedding K ((u : 𝓞 K) : K)) ≠ 0 := by
    rw [mixedEmbedding.norm_unit]; exact one_ne_zero
  rw [hcoset_eq, mixedEmbedding.unitSMul_smul, archChar_mul]
  calc (archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)) *
          localCosetDualWeight L M (finiteCondLatticeWeight χ J) (T (x : mixedSpace K))) *
        (archChar p (-m) (-v) (mixedEmbedding K ((u : 𝓞 K) : K)) *
          archChar p (-m) (-v) (x : mixedSpace K))
      = (archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)) *
          archChar p (-m) (-v) (mixedEmbedding K ((u : 𝓞 K) : K))) *
        (localCosetDualWeight L M (finiteCondLatticeWeight χ J) (T (x : mixedSpace K)) *
          archChar p (-m) (-v) (x : mixedSpace K)) := by ring
    _ = localCosetDualWeight L M (finiteCondLatticeWeight χ J) (T (x : mixedSpace K)) *
          archChar p (-m) (-v) (x : mixedSpace K) := by
        rw [archChar_mul_neg_eq_one p m v hu_norm, one_mul]

/-- Dual Mellin unfolding bound on `Re s = -δ` for a single ideal class lattice. -/
theorem mellin_dual_bound_for_class
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰)
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ t : ℝ, ∃ Z : ℂ, ‖Z‖ ≤ C ∧
      (heckeClassFEPair (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (sum_mult_heckeImagExp_eq_zero χ) hD
        (idealLattice_mul_le J ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)
        (finiteCondLatticeWeight_add_mem χ J)).Λ
          (((((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) / 2) =
        heckeGammaFactor (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) * Z := by
  let p := heckeRealParity χ
  let m := heckeComplexFreq χ
  let v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 := sum_mult_heckeImagExp_eq_zero χ
  have hnegv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv_sum, neg_zero]
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M := idealLattice K (FractionalIdeal.mk0 K J)
  let L := idealLattice K (FractionalIdeal.mk0 K (J * 𝔣0))
  let w_lat := finiteCondLatticeWeight χ J
  let P := heckeClassFEPair p m v hv_sum hD (idealLattice_mul_le J 𝔣0)
    (finiteCondLatticeWeight_add_mem χ J)
  obtain ⟨d, J', hd_pos, hJ'⟩ :=
    exists_nat_mul_dual_eq_coeIdeal (FractionalIdeal.mk0 K (J * 𝔣0))
  let T : mixedSpace K → mixedSpace K := fun z ↦ traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • z)
  let e_T : idealLattice K (FractionalIdeal.mk0 K J') ≃ mixedDual K L :=
    traceDualEquiv hd_pos hJ'
  let c_dual : idealLattice K (FractionalIdeal.mk0 K J') → ℂ :=
    fun z ↦ localCosetDualWeight L M w_lat (T (z : mixedSpace K))
  set lam : realSpace K := fun w ↦ ((mult w : ℝ) * (d : ℝ)⁻¹) ^ 2
  have hlam_pos : ∀ w : InfinitePlace K, 0 < lam w := fun w ↦ by
    have hm : (0 : ℝ) < (mult w : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    positivity
  set s_lam : normOneSurface K := ⟨surfacePart lam, surfacePart_mem_normOneSurface hlam_pos⟩
  set N_lam : ℝ := archNorm lam
  have hN_lam : 0 < N_lam := archNorm_pos hlam_pos
  set D' : Set (realSpace K) := (s_lam.1 * ·) '' D⁻¹
  have hD' : IsUnitFundamentalDomain K D' := hD.inv.mul s_lam.2
  set C_harm : ℂ := ∏ w : InfinitePlace K, ((mult w : ℂ) * (d : ℂ)⁻¹) ^ harmonicPlaceDeg p m w
  have hWlam_ne : archWeight p m (-v) lam ≠ 0 := by
    rw [archWeight_def, Finset.prod_ne_zero_iff]
    intro w _
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hlam_pos w).ne'))
  set C_tot : ℂ := (archWeight p m (-v) lam)⁻¹ * C_harm
  set C_pref : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m * C_tot
  have hlam_scale (x : normOneSurface K) {u : ℝ} (hu : 0 < u) :
      lam * surfaceScale (x : realSpace K) u =
        surfaceScale (surfaceMul s_lam x : realSpace K) (N_lam * u) := by
    ext w
    simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, s_lam,
      surfacePart_apply _ hN_lam.le, Real.mul_rpow hN_lam.le hu.le]
    have hpow : N_lam ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hN_lam _).ne'
    dsimp only [N_lam] at hpow ⊢
    field_simp [hpow]
  have hpre : surfaceMul s_lam ⁻¹' (Subtype.val ⁻¹' D') = Subtype.val ⁻¹' D⁻¹ := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply, D']
    refine Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦ ?_
    exact mul_left_cancel₀ ((mem_normOneSurface.mp s_lam.2).1 w).ne' (congrFun hab w)
  have hkern_eq {u : ℝ} (hu : 0 < u) :
      P.g u = C_pref * weightedMellinKernel p (-m) (-v) D'
        (idealLattice K (FractionalIdeal.mk0 K J')) c_dual (N_lam * u) := by
    change (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ localCosetDualWeight L M w_lat (ξ : mixedSpace K)) u = _
    rw [weightedMellinKernel_def, weightedMellinKernel_def, ← integral_const_mul,
      ← (measurePreserving_surfaceMul s_lam).setIntegral_preimage_emb
        (surfaceMul s_lam).measurableEmbedding
        (fun y : normOneSurface K ↦
          weightedLatticeTheta p (-m) (-v) (idealLattice K (FractionalIdeal.mk0 K J')) c_dual
            (surfaceScale (y : realSpace K) (N_lam * u))),
      hpre, ← integral_const_mul]
    refine setIntegral_congr_fun (measurable_subtype_coe hD.inv.measurableSet) fun x _ ↦ ?_
    have hy_pos : ∀ w, 0 < surfaceScale (x : realSpace K) u w :=
      surfaceScale_pos (mem_normOneSurface.mp x.2).1 hu
    rw [weightedLatticeTheta_def, weightedLatticeTheta_def, ← e_T.tsum_eq]
    have htsum :
        (∑' z : idealLattice K (FractionalIdeal.mk0 K J'),
            localCosetDualWeight L M w_lat ((e_T z : mixedDual K L) : mixedSpace K) *
              archGaussianHarmonic p m (surfaceScale (x : realSpace K) u)
                ((e_T z : mixedDual K L) : mixedSpace K)) =
          C_harm * ∑' z : idealLattice K (FractionalIdeal.mk0 K J'),
            c_dual z * archGaussianHarmonic p (-m)
              (surfaceScale (surfaceMul s_lam x : realSpace K) (N_lam * u))
              (z : mixedSpace K) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun z ↦ ?_
      change localCosetDualWeight L M w_lat (T z.1) *
          archGaussianHarmonic p m (surfaceScale x.1 u) (T z.1) =
        C_harm * (c_dual z * archGaussianHarmonic p (-m)
          (surfaceScale (surfaceMul s_lam x).1 (N_lam * u)) z.1)
      rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply,
        harmonicPoly_traceToEuclidean_smul p m z.1,
        archGaussian_traceToEuclidean_smul hd_pos (surfaceScale x.1 u) z.1,
        hlam_scale x hu]
      dsimp only [c_dual, C_harm]
      ring
    have hW_eq : archWeight p m (-v) (surfaceScale (x : realSpace K) u) =
        (archWeight p m (-v) lam)⁻¹ *
          archWeight p (-m) (-v) (surfaceScale (surfaceMul s_lam x : realSpace K) (N_lam * u)) := by
      rw [← hlam_scale x hu, archWeight_neg_m, archWeight_mul p m (-v) hlam_pos hy_pos,
        inv_mul_cancel_left₀ hWlam_ne]
    rw [htsum, hW_eq]
    dsimp only [C_pref, C_tot]
    ring
  have hconst_eq :
      P.g₀ = C_pref * weightedMellinConst p (-m) (-v) D'
        (idealLattice K (FractionalIdeal.mk0 K J')) c_dual := by
    change weightedDualMellinConst p m v D L M w_lat = _
    rw [weightedDualMellinConst_def, weightedMellinConst_def, harmonicDeg_neg]
    by_cases hdeg : harmonicDeg p m = 0
    · rw [ite_eq_left hdeg, ite_eq_left hdeg]
      have hCharm1 : C_harm = 1 := Finset.prod_eq_one fun w _ ↦ by
        rw [harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w, pow_zero]
      have hlam_eq_sc : lam = surfaceScale s_lam.1 N_lam := by
        ext w
        simp only [surfaceScale_apply, s_lam, surfacePart_apply _ hN_lam.le]
        exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hN_lam _).ne').symm
      have hWlam_eq : archWeight p m (-v) lam = archWeight p m (-v) s_lam.1 := by
        rw [hlam_eq_sc]
        exact archWeight_surfaceScale_of_deg_zero hdeg hnegv_sum
          (mem_normOneSurface.mp s_lam.2).1 hN_lam
      have hc0 : c_dual 0 = ∑ q : M ⧸ L.comap M.subtype, w_lat q.out := by
        dsimp only [c_dual, T]
        have hT0 : traceToEuclidean K (((d : ℝ)⁻¹ : ℝ) • ((0 : idealLattice K
            (FractionalIdeal.mk0 K J')) : mixedSpace K)) = 0 := by simp
        rw [hT0, localCosetDualWeight]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hinner0 : mixedInner K (q.out : mixedSpace K) 0 = 0 := by
          rw [← mixedInnerBilin_apply, map_zero]
        rw [hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hint_D' :
          ∫ y in Subtype.val ⁻¹' D', archWeight p (-m) (-v) (y : realSpace K) ∂surfaceHaar K =
            archWeight p m (-v) s_lam.1 *
              ∫ x in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) (x : realSpace K) ∂surfaceHaar K := by
        rw [← (measurePreserving_surfaceMul s_lam).setIntegral_preimage_emb
            (surfaceMul s_lam).measurableEmbedding
            (fun y : normOneSurface K ↦ archWeight p (-m) (-v) (y : realSpace K)),
          hpre, ← integral_const_mul]
        refine setIntegral_congr_fun (measurable_subtype_coe hD.inv.measurableSet) fun x _ ↦ ?_
        rw [surfaceMul_apply, archWeight_neg_m,
          archWeight_mul p m (-v) (mem_normOneSurface.mp s_lam.2).1 (mem_normOneSurface.mp x.2).1]
      have hWs_ne : archWeight p m (-v) s_lam.1 ≠ 0 := hWlam_eq ▸ hWlam_ne
      rw [hint_D', hc0]
      dsimp only [C_pref, C_tot]
      rw [hdeg, pow_zero, mul_one, hCharm1, mul_one, hWlam_eq]
      field_simp [hWs_ne]
    · rw [ite_eq_right hdeg, ite_eq_right hdeg, mul_zero]
  set B_c : ℝ := ∑ q : M ⧸ L.comap M.subtype, ‖w_lat q.out‖
  have hB_c0 : 0 ≤ B_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc_bdd : ∀ z : idealLattice K (FractionalIdeal.mk0 K J'), ‖c_dual z‖ ≤ B_c :=
    fun z ↦ norm_localCosetDualWeight_le L M w_lat (T z.1)
  have hc_unit : ∀ (u : (𝓞 K)ˣ) (z : idealLattice K (FractionalIdeal.mk0 K J')),
      c_dual (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') z) *
        archChar p (-m) (-v) (u • (z : mixedSpace K)) =
      c_dual z * archChar p (-m) (-v) (z : mixedSpace K) :=
    fun u z ↦ localCosetDualWeight_traceToEuclidean_unit_compat hχ havg J hd_pos hJ' u z
  have hsum_J' : Summable fun a : idealSet K J' ↦ (mixedEmbedding.norm a.1 : ℝ) ^ (-(1 + δ)) := by
    have hhs := (hasSum_norm_cpow_idealSet J' (s := ((1 + δ : ℝ) : ℂ))
      (by simpa using hδ)).summable.norm
    refine hhs.congr fun a ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (fundamentalCone.norm_pos_of_mem a.2.1)]
    simp
  set S_c : ℝ := B_c * ∑' a : idealSet K J', (mixedEmbedding.norm a.1 : ℝ) ^ (-(1 + δ))
  have hS_c0 : 0 ≤ S_c := mul_nonneg hB_c0 (tsum_nonneg fun a ↦
    Real.rpow_nonneg (fundamentalCone.norm_pos_of_mem a.2.1).le _)
  set C_cls : ℝ := ‖C_pref‖ * N_lam ^ (-(1 + δ) / 2) * S_c
  have hC_cls0 : 0 ≤ C_cls := mul_nonneg (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg hN_lam.le _)) hS_c0
  refine ⟨C_cls, hC_cls0, fun t ↦ ?_⟩
  set s : ℂ := ((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set s' : ℂ := ((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I
  have hs'_eq : 1 - s = s' := by dsimp only [s, s']; push_cast; ring
  have hs'_re : 1 < s'.re := by
    have : s'.re = 1 + δ := by simp [s', Complex.sub_re]
    linarith
  have hfeq : P.Λ (s / 2) = P.symm.Λ (s' / 2) := by
    have hk_sub : (P.k : ℂ) - s' / 2 = s / 2 := by
      have hk : P.k = 1 / 2 := rfl
      rw [hk, ← hs'_eq]; push_cast; ring
    have h := P.functional_equation (s' / 2)
    have hε : P.ε = 1 := rfl
    rw [hk_sub, hε, one_smul] at h
    exact h
  have hmellin_symm : P.symm.Λ (s' / 2) = mellin (fun u ↦ P.g u - P.g₀) (s' / 2) := by
    have hre : P.symm.k < (s' / 2).re := by
      change (1 / 2 : ℝ) < (s' / 2).re
      rw [Complex.div_ofNat_re]; linarith
    exact (P.symm.hasMellin hre).2.symm
  have hmellin_eq : mellin (fun u ↦ P.g u - P.g₀) (s' / 2) =
      C_pref * (N_lam : ℂ) ^ (-(s' / 2)) *
        mellin (fun u ↦
          weightedMellinKernel p (-m) (-v) D' (idealLattice K (FractionalIdeal.mk0 K J')) c_dual u -
          weightedMellinConst p (-m) (-v) D' (idealLattice K (FractionalIdeal.mk0 K J')) c_dual)
          (s' / 2) := by
    have hcongr : mellin (fun u ↦ P.g u - P.g₀) (s' / 2) =
        mellin (fun u ↦ C_pref •
          (weightedMellinKernel p (-m) (-v) D' (idealLattice K (FractionalIdeal.mk0 K J')) c_dual
            (N_lam * u) -
          weightedMellinConst p (-m) (-v) D' (idealLattice K (FractionalIdeal.mk0 K J')) c_dual))
          (s' / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      dsimp only
      rw [hkern_eq hu, hconst_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sub]
    rw [hcongr, mellin_const_smul, mellin_comp_mul_left
      (fun u ↦
        weightedMellinKernel p (-m) (-v) D' (idealLattice K (FractionalIdeal.mk0 K J')) c_dual u -
        weightedMellinConst p (-m) (-v) D' (idealLattice K (FractionalIdeal.mk0 K J')) c_dual)
      (s' / 2) hN_lam]
    simp only [smul_eq_mul]; ring
  have hunfold := mellin_weightedMellinKernel_sub_const p (-m) (-v) hnegv_sum hD' J'
    hB_c0 hc_bdd hc_unit hs'_re
  set D_sum : ℂ := ∑' a : idealSet K J',
    c_dual ⟨a.1, a.2.2⟩ * archChar p (-m) (-v) a.1 * (mixedEmbedding.norm a.1 : ℂ) ^ (-s')
  refine ⟨C_pref * (N_lam : ℂ) ^ (-(s' / 2)) * D_sum, ?_, ?_⟩
  · have hD_norm : ‖D_sum‖ ≤ S_c := by
      rw [show S_c = ∑' a : idealSet K J', B_c * (mixedEmbedding.norm a.1 : ℝ) ^ (-(1 + δ)) by
        rw [tsum_mul_left]]
      refine tsum_of_norm_bounded (hsum_J'.mul_left B_c).hasSum fun a ↦ ?_
      have ha_pos : 0 < mixedEmbedding.norm a.1 := fundamentalCone.norm_pos_of_mem a.2.1
      rw [norm_mul, norm_mul, norm_archChar p (-m) (-v) ha_pos.ne', mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
      have hre : (-s').re = -(1 + δ) := by simp [s', Complex.sub_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hc_bdd _) (Real.rpow_nonneg ha_pos.le _)
    have hN_norm : ‖(N_lam : ℂ) ^ (-(s' / 2))‖ = N_lam ^ (-(1 + δ) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hN_lam]
      congr 1
      have : (-(s' / 2)).re = -(1 + δ) / 2 := by
        simp only [s', Complex.neg_re, Complex.div_ofNat_re, Complex.sub_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
        ring
      exact this
    rw [norm_mul, norm_mul, hN_norm]
    exact mul_le_mul_of_nonneg_left hD_norm
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hN_lam.le _))
  · rw [show (heckeClassFEPair p m v hv_sum hD
        (idealLattice_mul_le J 𝔣0) (finiteCondLatticeWeight_add_mem χ J)).Λ (s / 2) =
        P.Λ (s / 2) from rfl, hfeq, hmellin_symm, hmellin_eq, hunfold]
    ring


end TauCeti.LFunctions
