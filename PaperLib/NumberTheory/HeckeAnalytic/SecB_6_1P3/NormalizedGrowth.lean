/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P3.DualUnfolding
public import TauCeti.Analysis.Meromorphic.Continuation

import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Global continuation and Phragmén–Lindelöf vertical-strip growth for normalized Hecke characters

For a normalized unitary Hecke character `χ₀` (`χ₀.shift = 0`, `heckeAvgImShift χ₀ = 0`) of a
number field `K`, this file constructs an explicit global meromorphic representation
`L₀ : ℂ → ℂ` (`exists_global_continuation_and_growth_normalized`) that:
1. is meromorphic on `ℂ` and analytic on `ℂ \ {1}` (in particular analytic at `s = 0`),
2. agrees with `LSeries (normCoeff K (unitaryHeckeWeight χ₀ hχ₀).toIdealArithmeticFunction)` on
   `{s : ℂ | 1 < s.re}`, and
3. satisfies polynomial vertical-strip growth `‖L₀ s‖ ≤ A₀ * |s.im| ^ N` for `T₀ < |s.im|` on
   every vertical strip `a ≤ s.re ≤ b`.
-/

public noncomputable section

open Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  Set Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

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

/-- Internal assembly bundle of class-group representatives and dual-unfolded `WeakFEPair`s for a
normalized unitary Hecke character `χ₀`. -/
private structure NormalizedHeckeAssembly
    (χ₀ : HeckeCharacter K) (hχ₀ : χ₀.shift = 0) (havg₀ : heckeAvgImShift χ₀ = 0) where
  J : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰
  hJ_cop : ∀ c, (finiteConductorModulus χ₀).IsCoprimeTo (J c : Ideal (𝓞 K))
  hJ_cls : ∀ c, ClassGroup.mk0 (J c) = c⁻¹
  fePair : ClassGroup (𝓞 K) → WeakFEPair ℂ
  hfe_k : ∀ c, (fePair c).k = 1 / 2
  hfe_ε : ∀ c, (fePair c).ε = 1
  hfe_f : ∀ c, (fePair c).f =
    weightedMellinKernel (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀)
      (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K (J c)))
      (finiteCondLatticeWeight χ₀ (J c))
  hfe_f₀ : ∀ c, (fePair c).f₀ =
    weightedMellinConst (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀)
      (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K (J c)))
      (finiteCondLatticeWeight χ₀ (J c))
  hfe_left : ∀ c a, a < 0 → ∃ K_c : ℝ, 0 ≤ K_c ∧ ∀ s : ℂ, s.re = a →
    ‖(fePair c).Λ (s / 2)‖ ≤
      K_c * ‖heckeGammaFactor (heckeRealParity χ₀) (heckeComplexFreq χ₀)
        (-heckeImagExp χ₀) (1 - s)‖

private def mkNormalizedHeckeAssembly {χ₀ : HeckeCharacter K}
    (hχ₀ : χ₀.shift = 0) (havg₀ : heckeAvgImShift χ₀ = 0) :
    NormalizedHeckeAssembly χ₀ hχ₀ havg₀ := by
  have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
    isUnitFundamentalDomain_unitFundamentalDomain
  let J : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ := fun c ↦ (exists_rep_coprime χ₀ c⁻¹).choose
  have hJ_cop (c : ClassGroup (𝓞 K)) :
      (finiteConductorModulus χ₀).IsCoprimeTo (J c : Ideal (𝓞 K)) :=
    (exists_rep_coprime χ₀ c⁻¹).choose_spec.1
  have hJ_cls (c : ClassGroup (𝓞 K)) : ClassGroup.mk0 (J c) = c⁻¹ :=
    (exists_rep_coprime χ₀ c⁻¹).choose_spec.2
  have hfinQ (c : ClassGroup (𝓞 K)) :
      Finite (idealLattice K (FractionalIdeal.mk0 K (J c)) ⧸
        (idealLattice K (FractionalIdeal.mk0 K (J c * ⟨χ₀.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ₀.finiteConductor_ne_bot⟩))).comap
          (idealLattice K (FractionalIdeal.mk0 K (J c))).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ₀.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ₀.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ₀.finiteConductor)
      (latticeQuotientEquivQuotient χ₀ (J c) (hJ_cop c)).symm.toEquiv
  have hpair_ex (c : ClassGroup (𝓞 K)) :=
    @exists_dualUnfolded_weakFEPair K _ _ χ₀ hχ₀ havg₀ (J c) (unitFundamentalDomain K) hD (hfinQ c)
  exact
    { J := J
      hJ_cop := hJ_cop
      hJ_cls := hJ_cls
      fePair := fun c ↦ (hpair_ex c).choose
      hfe_k := fun c ↦ (hpair_ex c).choose_spec.1
      hfe_ε := fun c ↦ (hpair_ex c).choose_spec.2.1
      hfe_f := fun c ↦ (hpair_ex c).choose_spec.2.2.1
      hfe_f₀ := fun c ↦ (hpair_ex c).choose_spec.2.2.2.1
      hfe_left := fun c ↦ (hpair_ex c).choose_spec.2.2.2.2 }

namespace NormalizedHeckeAssembly

variable {χ₀ : HeckeCharacter K} {hχ₀ : χ₀.shift = 0} {havg₀ : heckeAvgImShift χ₀ = 0}

private def classCoeff (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (c : ClassGroup (𝓞 K)) : ℂ :=
  ((χ₀.idealCharacter
    ⟨FractionalIdeal.mk0 K (A.J c), coe_mk0_mem_idealsPrimeTo (A.hJ_cop c)⟩)⁻¹ : ℂˣ)

private def feSum (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (s : ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K),
    A.classCoeff c * ((Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ s) * (A.fePair c).Λ (s / 2)

private def H_fe (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (s : ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K),
    A.classCoeff c * ((Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ s) *
      (s * (s - 1) * (A.fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (A.fePair c).f₀ +
        2 * s * (A.fePair c).g₀)

private def H (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (s : ℂ) : ℂ :=
  A.H_fe s * ((torsionOrder K : ℂ)⁻¹ *
    invHeckeGamma (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀) s)

private def L₀_raw (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (s : ℂ) : ℂ :=
  A.feSum s * ((torsionOrder K : ℂ)⁻¹ *
    invHeckeGamma (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀) s)

private def H₁ (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) : ℂ → ℂ := dslope A.H 0

private def L₀ (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (s : ℂ) : ℂ := A.H₁ s / (s - 1)

private theorem differentiable_H_fe (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) :
    Differentiable ℂ A.H_fe := by
  intro s
  unfold H_fe
  refine DifferentiableAt.fun_sum fun c _ ↦ ?_
  have hN0 : (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos_nz (A.J c)).ne'
  have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hN0)
  have hΛ₀ : DifferentiableAt ℂ (fun z : ℂ ↦ (A.fePair c).Λ₀ (z / 2)) s :=
    ((A.fePair c).differentiable_Λ₀ (s / 2)).comp s (differentiableAt_id.div_const 2)
  have hpoly : DifferentiableAt ℂ (fun z : ℂ ↦
      z * (z - 1) * (A.fePair c).Λ₀ (z / 2) - 2 * (z - 1) * (A.fePair c).f₀ +
        2 * z * (A.fePair c).g₀) s :=
    (((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hΛ₀).sub
      (((differentiableAt_const 2).mul (differentiableAt_id.sub (differentiableAt_const 1))).mul
        (differentiableAt_const _))).add
      (((differentiableAt_const 2).mul differentiableAt_id).mul (differentiableAt_const _))
  exact ((differentiableAt_const _).mul hcpow).mul hpoly

private theorem differentiable_H (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) :
    Differentiable ℂ A.H :=
  A.differentiable_H_fe.mul ((differentiable_const _).mul (differentiable_invHeckeGamma _ _ _))

private theorem H_zero (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) : A.H 0 = 0 := by
  set p := heckeRealParity χ₀
  set m := heckeComplexFreq χ₀
  set v := heckeImagExp χ₀
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ₀
  have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
    isUnitFundamentalDomain_unitFundamentalDomain
  by_cases hdeg : harmonicDeg p m ≠ 0
  · have hf0_zero (c : ClassGroup (𝓞 K)) : (A.fePair c).f₀ = 0 := by
      rw [A.hfe_f₀ c, weightedMellinConst_def, ite_eq_right hdeg]
    have hHfe0 : A.H_fe 0 = 0 := by
      unfold H_fe
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hf0_zero c]
    unfold H; rw [hHfe0, zero_mul]
  · push Not at hdeg
    by_cases h𝔣 : χ₀.finiteConductor ≠ ⊤
    · have hf0_zero (c : ClassGroup (𝓞 K)) : (A.fePair c).f₀ = 0 := by
        rw [A.hfe_f₀ c, weightedMellinConst_def, ite_eq_left hdeg]
        have hc0 : finiteCondLatticeWeight χ₀ (A.J c) 0 = 0 := by
          rw [finiteCondLatticeWeight_eq χ₀ (A.J c) 0 (a := 0) (by simp)]
          have hnot : ¬ ∀ w ∈ (finiteConductorModulus χ₀).support, (0 : 𝓞 K) ∉ w.asIdeal := by
            intro hall
            obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ h𝔣
            have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦
              χ₀.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))
            let w : HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
            have hw : w ∈ (finiteConductorModulus χ₀).support :=
              (mem_support_finiteConductorModulus_iff χ₀ w).mpr (Ideal.dvd_iff_le.mpr hle)
            exact hall w hw w.asIdeal.zero_mem
          exact finiteCondWeightRing_apply_of_not_coprime χ₀ hnot
        rw [hc0, zero_mul]
      have hHfe0 : A.H_fe 0 = 0 := by
        unfold H_fe
        exact Finset.sum_eq_zero fun c _ ↦ by simp [hf0_zero c]
      unfold H; rw [hHfe0, zero_mul]
    · push Not at h𝔣
      by_cases hv0 : v ≠ 0
      · have hf0_zero (c : ClassGroup (𝓞 K)) : (A.fePair c).f₀ = 0 := by
          rw [A.hfe_f₀ c, weightedMellinConst_def, ite_eq_left hdeg]
          have hinv_u : ∀ (u : (𝓞 K)ˣ) (x : normOneSurface K),
              archWeight p m v (unitScale u x.1) = archWeight p m v x.1 := by
            intro u x
            have hx_pos : ∀ w, 0 < x.1 w := (mem_normOneSurface.mp x.2).1
            have huK_ne : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast Units.ne_zero u
            have hu_pos : ∀ w : InfinitePlace K, 0 < (w ((u : 𝓞 K) : K)) ^ 2 := fun w ↦
              sq_pos_of_pos (InfinitePlace.pos_iff.mpr huK_ne)
            have hsc : unitScale u x.1 =
                (fun w : InfinitePlace K ↦ (w ((u : 𝓞 K) : K)) ^ 2) * x.1 :=
              funext fun w ↦ by rw [unitScale_apply]; rfl
            rw [hsc, archWeight_mul p m v hu_pos hx_pos]
            suffices h1 :
                archWeight p m v (fun w : InfinitePlace K ↦ (w ((u : 𝓞 K) : K)) ^ 2) = 1 by
              rw [h1, one_mul]
            set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK_ne
            have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := by
              apply Units.ext
              rw [Units.val_one, coe_toPrincipalIdeal]
              change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1
              rw [← FractionalIdeal.coeIdeal_span_singleton,
                Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
            have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈
                idealsPrimeTo (finiteConductorModulus χ₀) := by
              rw [hprin_u]; exact Subgroup.one_mem _
            have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ₀ uK hu_mem
            have hsupp_empty : (finiteConductorModulus χ₀).support = ∅ := by
              ext w
              simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty,
                iff_false]
              exact fun hdvd ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
            have harch1 : archChar p m v (mixedEmbedding K (uK : K)) = 1 := by
              rw [← prod_infiniteComponent_inv_eq_archChar hχ₀ havg₀ uK]
              have h1 : (χ₀.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
                have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
                    idealsPrimeTo (finiteConductorModulus χ₀)) = 1 := Subtype.ext hprin_u
                rw [heq, map_one, Units.val_one]
              rw [hsupp_empty, Finset.prod_empty, inv_one, one_mul] at hu_id
              rw [← hu_id, h1]
            have hd0 (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
              harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
            have hhp1 : harmonicPoly p m (mixedEmbedding K (uK : K)) = 1 := by
              rw [harmonicPoly_def]
              have h1 : (∏ w : {w : InfinitePlace K // w.IsReal},
                  if p w then ((mixedEmbedding K (uK : K)).1 w : ℂ) else 1) = 1 :=
                Finset.prod_eq_one fun w _ ↦ by
                  have hpw : p w = false := by
                    have h := hd0 w.1; rw [harmonicPlaceDeg_isReal] at h
                    cases hp : p w <;> simp [hp] at h ⊢
                  simp [hpw]
              have h2 : (∏ w : {w : InfinitePlace K // w.IsComplex},
                  if 0 ≤ m w then ((mixedEmbedding K (uK : K)).2 w) ^ (m w).natAbs
                  else starRingEnd ℂ ((mixedEmbedding K (uK : K)).2 w) ^ (m w).natAbs) = 1 :=
                Finset.prod_eq_one fun w _ ↦ by
                  have hmw : (m w).natAbs = 0 := by
                    have h := hd0 w.1; rwa [harmonicPlaceDeg_isComplex] at h
                  simp [hmw]
              rw [h1, h2, mul_one]
            rw [archChar_def, hhp1, one_mul] at harch1
            have harch1_inv : (∏ w : InfinitePlace K,
                (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^
                  (Complex.I * (mult w : ℂ) * (v w : ℂ)))⁻¹ = 1 := by
              have hcongr : (∏ w : InfinitePlace K,
                  (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^
                    (Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 := by
                simpa [hd0] using harch1
              rw [hcongr, inv_one]
            rw [archWeight_def, ← harch1_inv, ← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun w _ ↦ ?_
            have hnw : normAtPlace w (mixedEmbedding K (uK : K)) = w ((u : 𝓞 K) : K) := by
              rw [normAtPlace_apply]; rfl
            have hw_pos : 0 < w ((u : 𝓞 K) : K) := InfinitePlace.pos_iff.mpr huK_ne
            rw [hnw, hd0 w, Nat.cast_zero, zero_div, zero_sub, ← Complex.cpow_neg,
              Complex.cpow_def_of_ne_zero
                (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hw_pos).ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw_pos.ne'),
              ← Complex.ofReal_log (sq_pos_of_pos hw_pos).le,
              ← Complex.ofReal_log hw_pos.le, Real.log_pow]
            congr 1; push_cast; ring
          rw [integral_archWeight_eq_zero_of_ne_zero hdeg hv_sum hv0 hinv_u hD, mul_zero]
        have hHfe0 : A.H_fe 0 = 0 := by
          unfold H_fe
          exact Finset.sum_eq_zero fun c _ ↦ by simp [hf0_zero c]
        unfold H; rw [hHfe0, zero_mul]
      · push Not at hv0
        obtain ⟨w₀, _⟩ := Finset.univ_nonempty (α := InfinitePlace K)
        have hinv0 : invHeckeGamma p m v 0 = 0 := by
          rw [invHeckeGamma_def]
          refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
          have hd0 := harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w₀
          have hv0' : v w₀ = 0 := congrFun hv0 w₀
          have hG0 : Gammaℝ (0 : ℂ) = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
          simp [hd0, hv0', hG0]
        unfold H; rw [hinv0, mul_zero, mul_zero]

private theorem differentiable_H₁ (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) :
    Differentiable ℂ A.H₁ := by
  unfold H₁
  rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
  exact A.differentiable_H.differentiableOn

private theorem H_eq_raw (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    A.H s = s * (s - 1) * A.L₀_raw s := by
  have hfe_rel (c : ClassGroup (𝓞 K)) :
      s * (s - 1) * (A.fePair c).Λ (s / 2) =
        s * (s - 1) * (A.fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (A.fePair c).f₀ +
          2 * s * (A.fePair c).g₀ := by
    rw [WeakFEPair.Λ, A.hfe_k c, A.hfe_ε c]
    simp only [smul_eq_mul]
    have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs1 (by linear_combination -2 * h)
    push_cast
    field_simp [hs0, h1s]
    ring
  have hsum_rel : A.H_fe s = s * (s - 1) * A.feSum s := by
    unfold H_fe feSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hfe_rel c]; ring
  unfold H L₀_raw
  rw [hsum_rel]; ring

private theorem L₀_eq_raw (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : A.L₀ s = A.L₀_raw s := by
  have hH₁_eq : A.H₁ s = A.H s / s := by
    unfold H₁
    rw [dslope_of_ne _ hs0, slope_def_field, A.H_zero, sub_zero, sub_zero]
  unfold L₀
  rw [hH₁_eq, A.H_eq_raw hs0 hs1]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs0, h1]

private theorem L₀_eq_div (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    A.L₀ s = A.H s / (s * (s - 1)) := by
  rw [A.L₀_eq_raw hs0 hs1, A.H_eq_raw hs0 hs1,
    mul_div_cancel_left₀ _ (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))]

private theorem analyticOnNhd_L₀ (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) :
    AnalyticOnNhd ℂ A.L₀ {s : ℂ | s ≠ 1} := fun s hs1 ↦
  (A.differentiable_H₁.analyticAt s).div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr hs1)

private theorem meromorphic_L₀ (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) : Meromorphic A.L₀ :=
  fun s ↦ (A.differentiable_H₁.analyticAt s).meromorphicAt.div
    (analyticAt_id.sub analyticAt_const).meromorphicAt

private theorem L₀_eqOn_LSeries (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) :
    EqOn A.L₀ (LSeries (normCoeff K (unitaryHeckeWeight χ₀ hχ₀).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := by
  set p := heckeRealParity χ₀
  set m := heckeComplexFreq χ₀
  set v := heckeImagExp χ₀
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ₀
  have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
    isUnitFundamentalDomain_unitFundamentalDomain
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := by rw [torsionOrder]; exact Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  intro s hs
  have hs1 : 1 < s.re := hs
  have hs0 : 0 < s.re := zero_lt_one.trans hs1
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
  rw [A.L₀_eq_raw hs_ne0 hs_ne1]
  have hGne : heckeGammaFactor p m v s ≠ 0 := heckeGammaFactor_ne_zero_of_re_pos p m v hs0
  have hunfold (c : ClassGroup (𝓞 K)) :
      A.classCoeff c * ((Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ s) * (A.fePair c).Λ (s / 2) =
      ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ₀ hχ₀).1 (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    have hhalf : (A.fePair c).k < (s / 2).re := by
      rw [A.hfe_k c, Complex.div_ofNat_re]; linarith
    have hm := ((A.fePair c).hasMellin hhalf).2
    rw [← hm, A.hfe_f c, A.hfe_f₀ c]
    have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD (A.J c)
      zero_le_one (norm_finiteCondLatticeWeight_le_one hχ₀ (A.J c))
      (finiteCondLatticeWeight_unit_compat hχ₀ havg₀ (A.J c)) hs1
    rw [hm_eq]
    have ha_val (a : idealSet K (A.J c)) :
        finiteCondLatticeWeight χ₀ (A.J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
          (unitaryHeckeWeight χ₀ hχ₀).1 ((idealSetEquivPrincipal K (A.J c) a).1 : Ideal (𝓞 K)) := by
      set x0 : 𝓞 K := idealLatticePreimage (A.J c) ⟨a.1, a.2.2⟩
      have hx0 := idealLatticePreimage_spec (A.J c) ⟨a.1, a.2.2⟩
      have hI_eq : ((idealSetEquivPrincipal K (A.J c) a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
        idealSetEquivPrincipal_apply_fst a hx0.2
      have hx0_ne : x0 ≠ 0 := by
        intro h0
        have hbot : ((idealSetEquivPrincipal K (A.J c) a).1 : Ideal (𝓞 K)) = ⊥ := by
          rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
        exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K (A.J c) a).1.1.2 hbot
      rw [finiteCondLatticeWeight_eq χ₀ (A.J c) ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
      have hcop_iff : (finiteConductorModulus χ₀).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
          ∀ w ∈ (finiteConductorModulus χ₀).support, x0 ∉ w.asIdeal := by
        rw [Modulus.isCoprimeTo_iff]
        constructor
        · intro h w hw hmem
          exact h.2 w hw
            (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hmem))
        · intro h
          refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun w hw hdvd ↦ ?_⟩
          exact h w hw ((Ideal.span_singleton_le_iff_mem w.asIdeal).mp (Ideal.le_of_dvd hdvd))
      by_cases hcop : (finiteConductorModulus χ₀).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
      · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
        set xK : Kˣ := Units.mk0 (x0 : K) hx0K
        have hprin : toPrincipalIdeal (𝓞 K) K xK =
            FractionalIdeal.mk0 K ⟨Ideal.span {x0},
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
          apply Units.ext; rw [coe_toPrincipalIdeal]; simp [xK]
        have hxK_mem :
            toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ₀) := by
          rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ₀ hcop,
          finiteCondWeightRing_apply_of_ne_zero χ₀ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
        change _ * archChar (heckeRealParity χ₀) (heckeComplexFreq χ₀) (heckeImagExp χ₀)
            (mixedEmbedding K (xK : K)) = _
        rw [← prod_infiniteComponent_inv_eq_archChar hχ₀ havg₀ xK, ← Units.val_mul,
          ← idealCharacter_apply_toPrincipalIdeal_general χ₀ xK hxK_mem]
        congr 2; exact Subtype.ext hprin
      · have hnot : ¬ ∀ w ∈ (finiteConductorModulus χ₀).support, x0 ∉ w.asIdeal :=
          fun h ↦ hcop (hcop_iff.mpr h)
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ₀ hcop,
          finiteCondWeightRing_apply_of_not_coprime χ₀ hnot, zero_mul]
    set F_I : {I : (Ideal (𝓞 K))⁰ // (A.J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
        ℂ := fun I ↦ (unitaryHeckeWeight χ₀ hχ₀).1 (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
    have hFn : Summable fun I ↦ ‖F_I I‖ := by
      have hbase :=
        ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ₀ hχ₀) hs1).norm).subtype
          (fun I : (Ideal (𝓞 K))⁰ ↦ (A.J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
      refine hbase.congr fun I ↦ ?_
      simp only [Function.comp_apply, F_I, idealTerm_def,
        UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
        div_eq_mul_inv]
    have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
    have htsum_idealSet :
        (∑' a : idealSet K (A.J c),
          finiteCondLatticeWeight χ₀ (A.J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
            ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
          (torsionOrder K : ℂ) * ∑' I, F_I I := by
      have hcongr : (∑' a : idealSet K (A.J c),
          finiteCondLatticeWeight χ₀ (A.J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
            ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
          ∑' a : idealSet K (A.J c), F_I (idealSetEquivPrincipal K (A.J c) a).1 * 1 := by
        refine tsum_congr fun a ↦ ?_
        rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
      rw [hcongr, (idealSetEquivPrincipal K (A.J c)).tsum_eq (fun q ↦ F_I q.1 * (1 : ℂ)),
        ← tsum_mul_tsum_of_summable_norm hFn h1_sum, tsum_const, torsionOrder,
        nsmul_eq_mul, mul_one, mul_comm]
    have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
        ClassGroup.mk0 𝔟 = c ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (A.J c : Ideal (𝓞 K))) := by
      have h1 : ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * A.J c) = 1 := by
        rw [map_mul, A.hJ_cls c, mul_inv_eq_one]
      rw [h1, ClassGroup.mk0_eq_one_iff]; rfl
    let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
        {I : (Ideal (𝓞 K))⁰ // (A.J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
      (Equiv.subtypeEquivRight hclass_iff).trans <|
        ((Equiv.dvd (A.J c)).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
          fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ A.J c ∣ I)
          fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
        Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
    have htsum_dvd : (∑' I, F_I I) =
        (unitaryHeckeWeight χ₀ hχ₀).1 (A.J c : Ideal (𝓞 K)) *
          ((Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ₀ hχ₀).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      rw [← e_dvd.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun 𝔟 ↦ ?_
      have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) =
          (A.J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
      simp only [F_I, he_val, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    rw [htsum_idealSet, htsum_dvd]
    have hcoeff_mul : A.classCoeff c * (unitaryHeckeWeight χ₀ hχ₀).1 (A.J c : Ideal (𝓞 K)) = 1 := by
      rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ₀ (A.hJ_cop c)]
      unfold classCoeff
      rw [← Units.val_mul]
      have hinv : (χ₀.idealCharacter ⟨FractionalIdeal.mk0 K (A.J c),
          coe_mk0_mem_idealsPrimeTo (A.hJ_cop c)⟩)⁻¹ *
          χ₀.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(A.J c : Ideal (𝓞 K)),
            mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (A.hJ_cop c)).1⟩,
            coe_mk0_mem_idealsPrimeTo (A.hJ_cop c)⟩ = 1 := inv_mul_cancel _
      rw [hinv, Units.val_one]
    have hN_mul : (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ s *
        (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
      have hN0 : (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (absNorm_pos_nz (A.J c)).ne'
      rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
    calc A.classCoeff c * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (heckeGammaFactor p m v s * ((torsionOrder K : ℂ) *
            ((unitaryHeckeWeight χ₀ hχ₀).1 (A.J c : Ideal (𝓞 K)) *
              (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ₀ hχ₀).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
        = (A.classCoeff c * (unitaryHeckeWeight χ₀ hχ₀).1 (A.J c : Ideal (𝓞 K))) *
          ((Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          ((torsionOrder K : ℂ) * heckeGammaFactor p m v s *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ₀ hχ₀).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by ring
      _ = (torsionOrder K : ℂ) * heckeGammaFactor p m v s *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ₀ hχ₀).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
          rw [hcoeff_mul, hN_mul, one_mul, one_mul]
  have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ₀ hχ₀).toIdealArithmeticFunction) s =
      ∑ c : ClassGroup (𝓞 K),
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ₀ hχ₀).1 (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ₀ hχ₀) hs1
    rw [LSeries_normCoeff K hsum_all]
    let e_fib : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) ≃
        (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv ClassGroup.mk0
    rw [← e_fib.tsum_eq]
    have hsum_sig := e_fib.summable_iff.mpr hsum_all
    change (∑' q : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
        (idealTerm K (unitaryHeckeWeight χ₀ hχ₀).toIdealArithmeticFunction s ∘ e_fib) q) = _
    rw [Summable.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
      tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun 𝔟 ↦ ?_
    simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
  have hfeSum_eq : A.feSum s = ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
      LSeries (normCoeff K (unitaryHeckeWeight χ₀ hχ₀).toIdealArithmeticFunction) s := by
    rw [hL_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ hunfold c
  unfold L₀_raw
  change A.feSum s * ((torsionOrder K : ℂ)⁻¹ * invHeckeGamma p m v s) = _
  rw [hfeSum_eq, invHeckeGamma_eq_inv]
  field_simp [ht0, hGne]

private theorem norm_L₀_le_on_right_line (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀)
    {b' : ℝ} (hb' : 1 < b') {s : ℂ} (hsre : s.re = b') :
    ‖A.L₀ s‖ ≤ (NumberField.dedekindZeta K (b' : ℂ)).re := by
  have hs1 : 1 < s.re := hsre.symm ▸ hb'
  rw [A.L₀_eqOn_LSeries hs1, LSeries_normCoeff K
    (summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ₀ hχ₀) hs1)]
  have hsum1 : Summable (idealTerm K (1 : IdealArithmeticFunction K) (b' : ℂ)) :=
    summable_idealTerm_one_iff.mpr (by simpa using hb')
  have hsum_re : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-b') := by
    refine hsum1.norm.congr fun I ↦ ?_
    rw [norm_idealTerm, Pi.one_apply, norm_one, one_div,
      Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg _)]
  have hζ_re : (NumberField.dedekindZeta K (b' : ℂ)).re =
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-b') := by
    rw [dedekindZeta_eq_LSeries_normCoeff_one, LSeries_normCoeff K hsum1]
    have hterm_eq (I : (Ideal (𝓞 K))⁰) :
        idealTerm K (1 : IdealArithmeticFunction K) (b' : ℂ) I =
          (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-b') : ℝ) : ℂ) := by
      rw [idealTerm_def, Pi.one_apply, one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [tsum_congr hterm_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hζ_re]
  refine tsum_of_norm_bounded hsum_re.hasSum fun I ↦ ?_
  rw [norm_idealTerm, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    hsre, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _)]
  calc ‖(unitaryHeckeWeight χ₀ hχ₀).1 (I : Ideal (𝓞 K))‖ *
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ b')⁻¹
      ≤ 1 * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ b')⁻¹ :=
        mul_le_mul_of_nonneg_right
          ((unitaryHeckeWeight χ₀ hχ₀).norm_le_one (I : Ideal (𝓞 K))) (by positivity)
    _ = ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ b')⁻¹ := one_mul _

private theorem exists_norm_L₀_le_on_left_line (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀)
    {a' : ℝ} (ha' : a' < 0) :
    ∃ (N : ℕ) (C T : ℝ), 0 ≤ C ∧ 1 < T ∧
      ∀ s : ℂ, s.re = a' → T ≤ |s.im| → ‖A.L₀ s‖ ≤ C * |s.im| ^ N := by
  set p := heckeRealParity χ₀
  set m := heckeComplexFreq χ₀
  set v := heckeImagExp χ₀
  obtain ⟨N, C_rat, T_rat, hC_rat, hT_rat, hrat⟩ :=
    exists_norm_heckeGammaFactor_ratio_le_on_line p m v a'
  choose K_c hK_c0 hK_c_bd using fun c : ClassGroup (𝓞 K) ↦ A.hfe_left c a' ha'
  set C_sum : ℝ := ∑ c : ClassGroup (𝓞 K),
    ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ a' * K_c c
  have hC_sum0 : 0 ≤ C_sum := Finset.sum_nonneg fun c _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hK_c0 c)
  refine ⟨N, C_sum * ‖(torsionOrder K : ℂ)⁻¹‖ * C_rat, T_rat, by positivity, hT_rat,
    fun s hsre hsim ↦ ?_⟩
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hsre; linarith
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hsre; linarith
  rw [A.L₀_eq_raw hs0 hs1]
  have hfe_bd : ‖A.feSum s‖ ≤ C_sum * ‖heckeGammaFactor p m (-v) (1 - s)‖ := by
    unfold feSum
    dsimp only [C_sum]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (absNorm_pos_nz (A.J c)), hsre]
    calc ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ a' *
            ‖(A.fePair c).Λ (s / 2)‖
        ≤ ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ a' *
            (K_c c * ‖heckeGammaFactor p m (-v) (1 - s)‖) :=
          mul_le_mul_of_nonneg_left (hK_c_bd c s hsre)
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ a' * K_c c *
            ‖heckeGammaFactor p m (-v) (1 - s)‖ := by ring
  unfold L₀_raw
  calc ‖A.feSum s * ((torsionOrder K : ℂ)⁻¹ * invHeckeGamma p m v s)‖
      = ‖A.feSum s‖ * ‖(torsionOrder K : ℂ)⁻¹‖ * ‖invHeckeGamma p m v s‖ := by
          rw [norm_mul, norm_mul, mul_assoc]
    _ ≤ (C_sum * ‖heckeGammaFactor p m (-v) (1 - s)‖) * ‖(torsionOrder K : ℂ)⁻¹‖ *
          ‖invHeckeGamma p m v s‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfe_bd (norm_nonneg _))
            (norm_nonneg _)
    _ = C_sum * ‖(torsionOrder K : ℂ)⁻¹‖ *
          ‖heckeGammaFactor p m (-v) (1 - s) * invHeckeGamma p m v s‖ := by rw [norm_mul]; ring
    _ ≤ C_sum * ‖(torsionOrder K : ℂ)⁻¹‖ * (C_rat * |s.im| ^ N) :=
          mul_le_mul_of_nonneg_left (hrat s hsre hsim) (mul_nonneg hC_sum0 (norm_nonneg _))
    _ = C_sum * ‖(torsionOrder K : ℂ)⁻¹‖ * C_rat * |s.im| ^ N := by ring

private theorem exists_H_isBigO_exp_on_strip (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀)
    (a' b' : ℝ) :
    ∃ B_H : ℝ, A.H =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo a' b')]
      (fun w : ℂ ↦ Real.exp (B_H * ‖w‖ ^ (1 : ℝ))) := by
  set p := heckeRealParity χ₀
  set m := heckeComplexFreq χ₀
  set v := heckeImagExp χ₀
  obtain ⟨C_G, B_G, T_G, hC_G, hB_G, _, hG_bd⟩ :=
    exists_norm_invHeckeGamma_le_exp_on_strip p m v (a := a') (b := b')
  choose M_c hM_c0 hM_c_bd using fun c : ClassGroup (𝓞 K) ↦
    exists_norm_weakFEPair_Λ₀_le_on_strip (A.fePair c) (a := a') (b := b')
  set C_poly : ℝ := ∑ c : ClassGroup (𝓞 K),
    ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ b' *
      (M_c c + 2 * ‖(A.fePair c).f₀‖ + 2 * ‖(A.fePair c).g₀‖)
  have hC_poly0 : 0 ≤ C_poly := Finset.sum_nonneg fun c _ ↦ by
    have h1 : 0 ≤ M_c c + 2 * ‖(A.fePair c).f₀‖ + 2 * ‖(A.fePair c).g₀‖ := by
      have := hM_c0 c; positivity
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h1
  refine ⟨B_G + 2, Asymptotics.IsBigO.of_bound
    (2 * (C_poly * ‖(torsionOrder K : ℂ)⁻¹‖ * C_G + 1)) ?_⟩
  rw [Filter.eventually_inf_principal]
  set R_big : ℝ := max (|a'| + |b'| + T_G + 4) 4
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R_big] with w hw hw_strip
  have hwa : a' ≤ w.re := hw_strip.1.le
  have hwb : w.re ≤ b' := hw_strip.2.le
  have hw_re_abs : |w.re| ≤ |a'| + |b'| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a', le_abs_self b', abs_nonneg a', abs_nonneg b']
  have hw_im_ge : T_G ≤ |w.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im w
    have h1 : |a'| + |b'| + T_G + 4 ≤ ‖w‖ := (le_max_left _ _).trans hw
    linarith
  have hw_norm4 : 4 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hw_sub1 : ‖w - 1‖ ≤ 2 * ‖w‖ := (norm_sub_le w 1).trans (by rw [norm_one]; linarith)
  have hH_fe_bd : ‖A.H_fe w‖ ≤ C_poly * (2 * ‖w‖ ^ 2) := by
    unfold H_fe
    dsimp only [C_poly]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    have hN_ge1 : (1 : ℝ) ≤ Ideal.absNorm (A.J c : Ideal (𝓞 K)) := by
      exact_mod_cast absNorm_pos_nz (A.J c)
    have hN_le : ‖(Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ w‖ ≤
        (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ b' := by
      rw [Complex.norm_natCast_cpow_of_pos (absNorm_pos_nz (A.J c))]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hwb
    have hpoly_le : ‖w * (w - 1) * (A.fePair c).Λ₀ (w / 2) - 2 * (w - 1) * (A.fePair c).f₀ +
        2 * w * (A.fePair c).g₀‖ ≤
        (M_c c + 2 * ‖(A.fePair c).f₀‖ + 2 * ‖(A.fePair c).g₀‖) * (2 * ‖w‖ ^ 2) := by
      have h1 : ‖w * (w - 1) * (A.fePair c).Λ₀ (w / 2)‖ ≤ M_c c * (2 * ‖w‖ ^ 2) := by
        rw [norm_mul, norm_mul]
        calc ‖w‖ * ‖w - 1‖ * ‖(A.fePair c).Λ₀ (w / 2)‖
            ≤ ‖w‖ * (2 * ‖w‖) * M_c c :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw_sub1 (norm_nonneg _))
                (hM_c_bd c w hwa hwb) (norm_nonneg _) (by positivity)
          _ = M_c c * (2 * ‖w‖ ^ 2) := by ring
      have h2 : ‖2 * (w - 1) * (A.fePair c).f₀‖ ≤ 2 * ‖(A.fePair c).f₀‖ * (2 * ‖w‖ ^ 2) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hsq : ‖w - 1‖ ≤ 2 * ‖w‖ ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
          (norm_nonneg (A.fePair c).f₀)
        linarith
      have h3 : ‖2 * w * (A.fePair c).g₀‖ ≤ 2 * ‖(A.fePair c).g₀‖ * (2 * ‖w‖ ^ 2) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hsq : ‖w‖ ≤ 2 * ‖w‖ ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
          (norm_nonneg (A.fePair c).g₀)
        linarith
      have htri : ‖w * (w - 1) * (A.fePair c).Λ₀ (w / 2) - 2 * (w - 1) * (A.fePair c).f₀ +
            2 * w * (A.fePair c).g₀‖ ≤
          ‖w * (w - 1) * (A.fePair c).Λ₀ (w / 2)‖ + ‖2 * (w - 1) * (A.fePair c).f₀‖ +
            ‖2 * w * (A.fePair c).g₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      linarith
    rw [norm_mul, norm_mul]
    calc ‖A.classCoeff c‖ * ‖(Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℂ) ^ w‖ *
          ‖w * (w - 1) * (A.fePair c).Λ₀ (w / 2) - 2 * (w - 1) * (A.fePair c).f₀ +
            2 * w * (A.fePair c).g₀‖
        ≤ ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ b' *
          ((M_c c + 2 * ‖(A.fePair c).f₀‖ + 2 * ‖(A.fePair c).g₀‖) * (2 * ‖w‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN_le (norm_nonneg _)) hpoly_le (norm_nonneg _)
            (by positivity)
      _ = ‖A.classCoeff c‖ * (Ideal.absNorm (A.J c : Ideal (𝓞 K)) : ℝ) ^ b' *
            (M_c c + 2 * ‖(A.fePair c).f₀‖ + 2 * ‖(A.fePair c).g₀‖) * (2 * ‖w‖ ^ 2) := by ring
  have hsq_exp : ‖w‖ ^ 2 ≤ Real.exp (2 * ‖w‖) := by
    have h1 : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
    have h2 := mul_le_mul h1 h1 (norm_nonneg w) (Real.exp_pos _).le
    rw [← sq, ← Real.exp_add, show ‖w‖ + ‖w‖ = 2 * ‖w‖ by ring] at h2
    exact h2
  have hG_w' : ‖invHeckeGamma p m v w‖ ≤ C_G * Real.exp (B_G * ‖w‖) :=
    (hG_bd w hwa hwb hw_im_ge).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) hB_G.le))
      hC_G.le)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one]
  unfold H
  rw [norm_mul, norm_mul]
  calc ‖A.H_fe w‖ * (‖(torsionOrder K : ℂ)⁻¹‖ * ‖invHeckeGamma p m v w‖)
      ≤ C_poly * (2 * ‖w‖ ^ 2) * (‖(torsionOrder K : ℂ)⁻¹‖ * (C_G * Real.exp (B_G * ‖w‖))) :=
        mul_le_mul hH_fe_bd (mul_le_mul_of_nonneg_left hG_w' (norm_nonneg _)) (by positivity)
          (mul_nonneg hC_poly0 (by positivity))
    _ = 2 * (C_poly * ‖(torsionOrder K : ℂ)⁻¹‖ * C_G) * (‖w‖ ^ 2 * Real.exp (B_G * ‖w‖)) := by ring
    _ ≤ 2 * (C_poly * ‖(torsionOrder K : ℂ)⁻¹‖ * C_G + 1) *
          (Real.exp (2 * ‖w‖) * Real.exp (B_G * ‖w‖)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsq_exp (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = 2 * (C_poly * ‖(torsionOrder K : ℂ)⁻¹‖ * C_G + 1) * Real.exp ((B_G + 2) * ‖w‖) := by
        rw [← Real.exp_add]; congr 2; ring

private theorem exists_strip_growth (A : NormalizedHeckeAssembly χ₀ hχ₀ havg₀) (a b : ℝ) :
    ∃ (N : ℕ) (A₀ T₀ : ℝ), 0 < A₀ ∧ 1 < T₀ ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T₀ < |s.im| → ‖A.L₀ s‖ ≤ A₀ * |s.im| ^ N := by
  set a' : ℝ := min a (-1)
  set b' : ℝ := max b 2
  have ha'_lt : a' < 0 := lt_of_le_of_lt (min_le_right a (-1)) (by norm_num)
  have hb'_gt : 1 < b' := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right b 2)
  have hab' : a' < b' := lt_trans ha'_lt (lt_trans zero_lt_one hb'_gt)
  obtain ⟨N, C_left, T_rat, hC_left0, hT_rat, hL₀_left⟩ := A.exists_norm_L₀_le_on_left_line ha'_lt
  set P_strip : ℂ → ℂ := fun s ↦ A.H s / (s - ((a' - 1 : ℝ) : ℂ)) ^ (N + 2)
  have hden_ne (s : ℂ) (hs : a' ≤ s.re) : s - ((a' - 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hden_ge_one (s : ℂ) (hs : a' ≤ s.re) : 1 ≤ ‖s - ((a' - 1 : ℝ) : ℂ)‖ := by
    have hre : 1 ≤ (s - ((a' - 1 : ℝ) : ℂ)).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hden_ge_im (s : ℂ) : |s.im| ≤ ‖s - ((a' - 1 : ℝ) : ℂ)‖ := by
    have him : (s - ((a' - 1 : ℝ) : ℂ)).im = s.im := by simp
    exact him ▸ Complex.abs_im_le_norm _
  have hP_diff_on : DifferentiableOn ℂ P_strip {s : ℂ | a' ≤ s.re} := fun s hs ↦
    ((A.differentiable_H s).div (((differentiableAt_id.sub (differentiableAt_const _)).pow (N + 2)))
      (pow_ne_zero _ (hden_ne s hs))).differentiableWithinAt
  have hP_diff : DiffContOnCl ℂ P_strip (Complex.re ⁻¹' Ioo a' b') := by
    have hcl : closure (Complex.re ⁻¹' Ioo a' b') ⊆ {s : ℂ | a' ≤ s.re} :=
      (isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.mpr
        fun s hs ↦ hs.1.le
    exact ⟨hP_diff_on.mono (fun s hs ↦ hs.1.le), hP_diff_on.continuousOn.mono hcl⟩
  have hP_exp : ∃ E B : ℝ, P_strip =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo a' b')]
      (fun w : ℂ ↦ Real.exp (B * ‖w‖ ^ E)) := by
    obtain ⟨B_H, hBH⟩ := A.exists_H_isBigO_exp_on_strip a' b'
    refine ⟨1, B_H, ?_⟩
    obtain ⟨C_H, hCH⟩ := hBH.bound
    refine Asymptotics.IsBigO.of_bound C_H ?_
    rw [Filter.eventually_inf_principal] at hCH ⊢
    filter_upwards [hCH] with w hw hw_strip
    have h1 : 1 ≤ ‖(w - ((a' - 1 : ℝ) : ℂ)) ^ (N + 2)‖ := by
      rw [norm_pow]; exact one_le_pow₀ (hden_ge_one w hw_strip.1.le)
    have hdiv : ‖P_strip w‖ ≤ ‖A.H w‖ := by
      dsimp only [P_strip]; rw [norm_div]; exact div_le_self (norm_nonneg _) h1
    exact hdiv.trans (hw hw_strip)
  have hP_edge_left : ∃ C₁ : ℝ, ∀ w : ℂ, w.re = a' → ‖P_strip w‖ ≤ C₁ := by
    have hcont : Continuous fun t : ℝ ↦ P_strip ((a' : ℂ) + (t : ℂ) * Complex.I) :=
      hP_diff_on.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by simp
    obtain ⟨M_cpt, hM_cpt⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-T_rat) T_rat) hcont.continuousOn
    set C_tail : ℝ := (|a'| + 2) ^ 2 * C_left
    refine ⟨max M_cpt C_tail, fun w hwre ↦ ?_⟩
    by_cases hbig : T_rat ≤ |w.im|
    · have hw_im_gt1 : 1 < |w.im| := lt_of_lt_of_le hT_rat hbig
      have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im, abs_zero] at hw_im_gt1; linarith
      have hw1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_im, abs_zero] at hw_im_gt1; linarith
      have hnum_le : ‖w * (w - 1)‖ ≤ (|a'| + 2) ^ 2 * |w.im| ^ 2 := by
        have htri : ‖w‖ ≤ (|a'| + 2) * |w.im| := by
          have h := Complex.norm_le_abs_re_add_abs_im w; rw [hwre] at h; nlinarith [abs_nonneg a']
        have htri1 : ‖w - 1‖ ≤ (|a'| + 2) * |w.im| := by
          have h1 := norm_sub_le w 1; have h2 := Complex.norm_le_abs_re_add_abs_im w
          rw [norm_one] at h1; rw [hwre] at h2; nlinarith [abs_nonneg a']
        rw [norm_mul]
        calc ‖w‖ * ‖w - 1‖ ≤ ((|a'| + 2) * |w.im|) * ((|a'| + 2) * |w.im|) :=
              mul_le_mul htri htri1 (norm_nonneg _) (by positivity)
          _ = (|a'| + 2) ^ 2 * |w.im| ^ 2 := by ring
      have hden_ge : |w.im| ^ (N + 2) ≤ ‖(w - ((a' - 1 : ℝ) : ℂ)) ^ (N + 2)‖ := by
        rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hden_ge_im w) _
      have hden_pos : 0 < |w.im| ^ (N + 2) := pow_pos (lt_trans zero_lt_one hw_im_gt1) _
      dsimp only [P_strip]
      rw [A.H_eq_raw hw0 hw1, ← A.L₀_eq_raw hw0 hw1, norm_div, norm_mul]
      refine le_trans ?_ (le_max_right M_cpt C_tail)
      calc ‖w * (w - 1)‖ * ‖A.L₀ w‖ / ‖(w - ((a' - 1 : ℝ) : ℂ)) ^ (N + 2)‖
          ≤ ((|a'| + 2) ^ 2 * |w.im| ^ 2 * (C_left * |w.im| ^ N)) / (|w.im| ^ (N + 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hnum_le (hL₀_left w hwre hbig) (norm_nonneg _) (by positivity))
              hden_pos hden_ge
        _ = C_tail := by
            dsimp only [C_tail]
            rw [show (|a'| + 2) ^ 2 * |w.im| ^ 2 * (C_left * |w.im| ^ N) =
                ((|a'| + 2) ^ 2 * C_left) * |w.im| ^ (N + 2) by rw [pow_add]; ring,
              mul_div_cancel_right₀ _ hden_pos.ne']
    · push Not at hbig
      have hmem : w.im ∈ Icc (-T_rat) T_rat := abs_le.mp hbig.le
      have hw_eq : w = (a' : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hwre]
      rw [hw_eq]
      exact (hM_cpt w.im hmem).trans (le_max_left M_cpt C_tail)
  have hP_edge_right : ∃ C₂ : ℝ, ∀ w : ℂ, w.re = b' → ‖P_strip w‖ ≤ C₂ := by
    have hcont : Continuous fun t : ℝ ↦ P_strip ((b' : ℂ) + (t : ℂ) * Complex.I) :=
      hP_diff_on.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun t ↦ by simp [hab'.le]
    obtain ⟨M_cpt, hM_cpt⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-2 : ℝ) 2) hcont.continuousOn
    set C_tail : ℝ := (|b'| + 2) ^ 2 * (NumberField.dedekindZeta K (b' : ℂ)).re
    refine ⟨max M_cpt C_tail, fun w hwre ↦ ?_⟩
    by_cases hbig : 2 ≤ |w.im|
    · have hw_im_gt1 : 1 < |w.im| := by linarith
      have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im, abs_zero] at hw_im_gt1; linarith
      have hw1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_im, abs_zero] at hw_im_gt1; linarith
      have hnum_le : ‖w * (w - 1)‖ ≤ (|b'| + 2) ^ 2 * |w.im| ^ 2 := by
        have htri : ‖w‖ ≤ (|b'| + 2) * |w.im| := by
          have h := Complex.norm_le_abs_re_add_abs_im w; rw [hwre] at h; nlinarith [abs_nonneg b']
        have htri1 : ‖w - 1‖ ≤ (|b'| + 2) * |w.im| := by
          have h1 := norm_sub_le w 1; have h2 := Complex.norm_le_abs_re_add_abs_im w
          rw [norm_one] at h1; rw [hwre] at h2; nlinarith [abs_nonneg b']
        rw [norm_mul]
        calc ‖w‖ * ‖w - 1‖ ≤ ((|b'| + 2) * |w.im|) * ((|b'| + 2) * |w.im|) :=
              mul_le_mul htri htri1 (norm_nonneg _) (by positivity)
          _ = (|b'| + 2) ^ 2 * |w.im| ^ 2 := by ring
      have hden_ge : |w.im| ^ 2 ≤ ‖(w - ((a' - 1 : ℝ) : ℂ)) ^ (N + 2)‖ := by
        rw [norm_pow]
        calc |w.im| ^ 2 ≤ |w.im| ^ (N + 2) := pow_le_pow_right₀ hw_im_gt1.le (by omega)
          _ ≤ ‖w - ((a' - 1 : ℝ) : ℂ)‖ ^ (N + 2) :=
              pow_le_pow_left₀ (abs_nonneg _) (hden_ge_im w) _
      have hden_pos : 0 < |w.im| ^ 2 := pow_pos (lt_trans zero_lt_one hw_im_gt1) 2
      have hζ_nonneg : 0 ≤ (NumberField.dedekindZeta K (b' : ℂ)).re :=
        (dedekindZeta_re_pos hb'_gt).le
      dsimp only [P_strip]
      rw [A.H_eq_raw hw0 hw1, ← A.L₀_eq_raw hw0 hw1, norm_div, norm_mul]
      refine le_trans ?_ (le_max_right M_cpt C_tail)
      calc ‖w * (w - 1)‖ * ‖A.L₀ w‖ / ‖(w - ((a' - 1 : ℝ) : ℂ)) ^ (N + 2)‖
          ≤ ((|b'| + 2) ^ 2 * |w.im| ^ 2 * (NumberField.dedekindZeta K (b' : ℂ)).re) /
              (|w.im| ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hnum_le (A.norm_L₀_le_on_right_line hb'_gt hwre) (norm_nonneg _)
                (by positivity))
              hden_pos hden_ge
        _ = C_tail := by
            dsimp only [C_tail]
            rw [show (|b'| + 2) ^ 2 * |w.im| ^ 2 * (NumberField.dedekindZeta K (b' : ℂ)).re =
                (|b'| + 2) ^ 2 * (NumberField.dedekindZeta K (b' : ℂ)).re * |w.im| ^ 2 by ring,
              mul_div_cancel_right₀ _ hden_pos.ne']
    · push Not at hbig
      have hmem : w.im ∈ Icc (-2 : ℝ) 2 := abs_le.mp hbig.le
      have hw_eq : w = (b' : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hwre]
      rw [hw_eq]
      exact (hM_cpt w.im hmem).trans (le_max_left M_cpt C_tail)
  obtain ⟨C₁, hC₁⟩ := hP_edge_left
  obtain ⟨C₂, hC₂⟩ := hP_edge_right
  set C_edge : ℝ := max (max C₁ C₂) 1
  have hC_edge_pos : 0 < C_edge := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hP_strip_bd : ∀ s : ℂ, s.re ∈ Icc a' b' → ‖P_strip s‖ ≤ C_edge := fun s hs ↦
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hab' hP_diff hP_exp
      (fun w hw ↦ (hC₁ w hw).trans ((le_max_left C₁ C₂).trans (le_max_left _ _)))
      (fun w hw ↦ (hC₂ w hw).trans ((le_max_right C₁ C₂).trans (le_max_left _ _))) hs
  set K_lin : ℝ := |a'| + |b'| + 2
  refine ⟨N, C_edge * K_lin ^ (N + 2), 2, mul_pos hC_edge_pos (pow_pos (by positivity) _),
    by norm_num, fun s hsa hsb hsim ↦ ?_⟩
  have hs_strip : s.re ∈ Icc a' b' :=
    ⟨le_trans (min_le_left a (-1)) hsa, le_trans hsb (le_max_left b 2)⟩
  have hs_im_pos : 0 < |s.im| := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_im, abs_zero] at hsim; linarith
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_im, abs_zero] at hsim; linarith
  have hHs : ‖A.H s‖ ≤ C_edge * ‖s - ((a' - 1 : ℝ) : ℂ)‖ ^ (N + 2) := by
    have h1 := hP_strip_bd s hs_strip
    dsimp only [P_strip] at h1
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hden_ne s hs_strip.1)) _)] at h1
    exact h1
  have hlin_bd : ‖s - ((a' - 1 : ℝ) : ℂ)‖ ≤ K_lin * |s.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im (s - ((a' - 1 : ℝ) : ℂ))
    have hre : |(s - ((a' - 1 : ℝ) : ℂ)).re| ≤ |a'| + |b'| + 1 := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      rw [abs_le]
      constructor <;> linarith [hs_strip.1, hs_strip.2, neg_abs_le a', le_abs_self b',
        abs_nonneg a', abs_nonneg b']
    have him : |(s - ((a' - 1 : ℝ) : ℂ)).im| = |s.im| := by simp
    rw [him] at htri
    dsimp only [K_lin]
    nlinarith [abs_nonneg a', abs_nonneg b']
  have hs_mul_ge : |s.im| ^ 2 ≤ ‖s * (s - 1)‖ := by
    rw [norm_mul, sq]
    have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have h2 : |s.im| ≤ ‖s - 1‖ := by
      have : (s - 1).im = s.im := by simp
      exact this ▸ Complex.abs_im_le_norm (s - 1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  rw [A.L₀_eq_div hs0 hs1, norm_div]
  have hpow_le : ‖s - ((a' - 1 : ℝ) : ℂ)‖ ^ (N + 2) ≤ K_lin ^ (N + 2) * |s.im| ^ (N + 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hlin_bd (N + 2)
  calc ‖A.H s‖ / ‖s * (s - 1)‖
      ≤ (C_edge * (K_lin ^ (N + 2) * |s.im| ^ (N + 2))) / (|s.im| ^ 2) :=
        div_le_div₀ (by positivity)
          (hHs.trans (mul_le_mul_of_nonneg_left hpow_le hC_edge_pos.le))
          (pow_pos hs_im_pos 2) hs_mul_ge
    _ = C_edge * K_lin ^ (N + 2) * |s.im| ^ N := by
        have hne : |s.im| ^ 2 ≠ 0 := pow_ne_zero 2 hs_im_pos.ne'
        rw [show C_edge * (K_lin ^ (N + 2) * |s.im| ^ (N + 2)) =
            (C_edge * K_lin ^ (N + 2) * |s.im| ^ N) * |s.im| ^ 2 by rw [pow_add]; ring,
          mul_div_cancel_right₀ _ hne]

end NormalizedHeckeAssembly

/-- For a normalized unitary Hecke character `χ₀` (`χ₀.shift = 0`, `heckeAvgImShift χ₀ = 0`),
there exists a global meromorphic representation `L₀ : ℂ → ℂ` analytic on `ℂ \ {1}`, agreeing
with the Dirichlet series on `Re s > 1`, and having polynomial vertical-strip growth. -/
theorem exists_global_continuation_and_growth_normalized
    {χ₀ : HeckeCharacter K} (hχ₀ : χ₀.shift = 0) (havg₀ : heckeAvgImShift χ₀ = 0) :
    ∃ L₀ : ℂ → ℂ,
      Meromorphic L₀ ∧
      AnalyticOnNhd ℂ L₀ {s : ℂ | s ≠ 1} ∧
      EqOn L₀ (LSeries (normCoeff K (unitaryHeckeWeight χ₀ hχ₀).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} ∧
      ∀ {a b : ℝ}, a ≤ b →
        ∃ (N : ℕ) (A₀ T₀ : ℝ), 0 < A₀ ∧ 1 < T₀ ∧
          ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T₀ < |s.im| → ‖L₀ s‖ ≤ A₀ * |s.im| ^ N := by
  let A := mkNormalizedHeckeAssembly hχ₀ havg₀
  exact ⟨A.L₀, A.meromorphic_L₀, A.analyticOnNhd_L₀, A.L₀_eqOn_LSeries,
    fun {a b} _ ↦ A.exists_strip_growth a b⟩

end TauCeti.LFunctions
