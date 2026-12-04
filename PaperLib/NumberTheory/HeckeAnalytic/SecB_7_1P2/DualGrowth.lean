/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.GammaDualBounds

import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient

/-!
# Polynomial Vertical Strip Growth for Normalized Unitary Hecke L-Functions

For every number field `K` and every normalized unitary Hecke character `χ : HeckeCharacter K`
(`χ.shift = 0`, `heckeAvgImShift χ = 0`), this module combines the reciprocal Gamma bounds and
dual-lattice Mellin estimates on `Re s = -1/2` from `GammaDualBounds` with the Phragmén–Lindelöf
principle in `-1/2 ≤ Re s ≤ 3/2` to establish polynomial vertical-strip growth of the analytic
continuation of `(s - 1) * L(χ, s)` (and of `L(χ, s)` when `χ ≠ 1`).

## Main declarations

* `TauCeti.LFunctions.exists_analyticOnNhd_sub_one_mul_LSeries_normalized_with_growth`:
  meromorphic and analytic continuation of `(s - 1) * L(χ, s)` with polynomial growth
  `O((|s.im| + 3) ^ ([K : ℚ] + 2))` on `1/4 ≤ Re s ≤ 3`.
* `TauCeti.LFunctions.exists_analyticOnNhd_LSeries_normalized_with_growth`: meromorphic and
  analytic continuation of `L(χ, s)` for `χ ≠ 1` with polynomial growth
  `O((|s.im| + 3) ^ ([K : ℚ] + 2))` on `1/4 ≤ Re s`.
-/

public noncomputable section

open Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set
  Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate NumberField Pointwise nonZeroDivisors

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

/-- Uniform bound on `‖P.Λ₀ s‖` in any vertical strip `a ≤ s.re ≤ b`. -/
private theorem exists_norm_Λ₀_le_of_re_mem_Icc (P : WeakFEPair ℂ) (a b : ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C := by
  have hstr := P.isStrongFEPair_toStrongFEPair
  have hconv_a : MellinConvergent P.f_modif (a : ℂ) := (hstr.hasMellin (a : ℂ)).1
  have hconv_b : MellinConvergent P.f_modif (b : ℂ) := (hstr.hasMellin (b : ℂ)).1
  have hint_a : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * ‖P.f_modif t‖) (Ioi 0) :=
    IntegrableOn.congr_fun hconv_a.norm (fun t ht ↦ by
      rw [_root_.norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]) measurableSet_Ioi
  have hint_b : IntegrableOn (fun t : ℝ ↦ t ^ (b - 1) * ‖P.f_modif t‖) (Ioi 0) :=
    IntegrableOn.congr_fun hconv_b.norm (fun t ht ↦ by
      rw [_root_.norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]) measurableSet_Ioi
  set Ia : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * ‖P.f_modif t‖
  set Ib : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (b - 1) * ‖P.f_modif t‖
  have hIa : 0 ≤ Ia := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
  have hIb : 0 ≤ Ib := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
  refine ⟨Ia + Ib + 1, by linarith, fun s hsa hsb ↦ ?_⟩
  rw [WeakFEPair.Λ₀, mellin]
  have hdom : IntegrableOn
      (fun t : ℝ ↦ t ^ (a - 1) * ‖P.f_modif t‖ + t ^ (b - 1) * ‖P.f_modif t‖) (Ioi 0) :=
    hint_a.add hint_b
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤
      t ^ (a - 1) * ‖P.f_modif t‖ + t ^ (b - 1) * ‖P.f_modif t‖ := by
    intro t ht
    rw [_root_.norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : t ^ (s.re - 1) * ‖P.f_modif t‖ ≤ t ^ (a - 1) * ‖P.f_modif t‖ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (norm_nonneg (P.f_modif t))
      have h2 : 0 ≤ t ^ (b - 1) * ‖P.f_modif t‖ :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
      linarith
    · have h1 : t ^ (s.re - 1) * ‖P.f_modif t‖ ≤ t ^ (b - 1) * ‖P.f_modif t‖ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)) (norm_nonneg (P.f_modif t))
      have h2 : 0 ≤ t ^ (a - 1) * ‖P.f_modif t‖ :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
      linarith
  have hle : ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ Ia + Ib :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (hstr.hasMellin s).1.norm hdom measurableSet_Ioi hpt).trans_eq
        (integral_add hint_a hint_b)
  linarith

/-- Uniform bound on `LSeries (normCoeff K w.toIdealArithmeticFunction)` on `Re s ≥ σ > 1`. -/
private theorem exists_norm_LSeries_le_of_re_ge (w : UnitaryIdealWeight K) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, σ ≤ s.re →
      ‖LSeries (normCoeff K w.toIdealArithmeticFunction) s‖ ≤ C := by
  have hsum1 := summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K)
    (s := (σ : ℂ)) (by simpa using hσ)
  set C₀ : ℝ := ∑' I : (Ideal (𝓞 K))⁰,
    ‖idealTerm K (1 : UnitaryIdealWeight K).toIdealArithmeticFunction (σ : ℂ) I‖
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun I ↦ norm_nonneg _
  refine ⟨C₀ + 1, by linarith, fun s hs ↦ ?_⟩
  have hsum_w := summable_idealTerm_of_unitary_of_one_lt_re w (lt_of_lt_of_le hσ hs)
  rw [LSeries_normCoeff K hsum_w]
  have hle : ‖∑' I : (Ideal (𝓞 K))⁰, idealTerm K w.toIdealArithmeticFunction s I‖ ≤ C₀ := by
    refine tsum_of_norm_bounded hsum1.norm.hasSum fun I ↦ ?_
    simp only [idealTerm_def, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, norm_div,
      Complex.norm_natCast_cpow_of_pos (absNorm_pos_nz I), Complex.ofReal_re]
    have h1 : ‖w.1 (I : Ideal (𝓞 K))‖ ≤ 1 := w.norm_le_one I.1
    have h1' : ‖(1 : UnitaryIdealWeight K).1 (I : Ideal (𝓞 K))‖ = 1 := by
      have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
      simp [UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply, hne]
    rw [h1']
    have hpow := Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (absNorm_pos_nz I)) hs
    exact div_le_div₀ zero_le_one h1
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (absNorm_pos_nz I)) _) hpow
  linarith

/-- **Analytic and meromorphic continuation with polynomial vertical strip growth for
`(s - 1) * L(χ, s)`**: for every normalized unitary Hecke character `χ` (`χ.shift = 0`,
`heckeAvgImShift χ = 0`), there is a meromorphic function `G : ℂ → ℂ`, analytic on
`{s | 0 < s.re}`, agreeing with `(s - 1) * L(χ, s)` on `{s | 1 < s.re}`, vanishing at `1` if
`χ ≠ 1`, and satisfying `‖G s‖ ≤ C * (|s.im| + 3) ^ ([K : ℚ] + 2)` on `1/4 ≤ Re s ≤ 3`. -/
theorem exists_analyticOnNhd_sub_one_mul_LSeries_normalized_with_growth
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ G : ℂ → ℂ, Meromorphic G ∧ AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        G s = (s - 1) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) ∧
      (χ ≠ 1 → G 1 = 0) ∧
      ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 →
        ‖G s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 2) := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 := sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hfinQ (c : ClassGroup (𝓞 K)) : Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
    secWeightedFEPair p m v hv_sum hD (idealLattice_mul_le (J c) 𝔣0)
      (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let sΦ (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
    s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀ + 2 * s * (fePair c).g₀
  let snum (s : ℂ) : ℂ :=
    ∑ c : ClassGroup (𝓞 K),
      classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * sΦ c s
  let E (s : ℂ) : ℂ := (torsionOrder K : ℂ)⁻¹ * snum s * invHeckeGammaFactor p m v s
  let G (s : ℂ) : ℂ := E s / s
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hsnum_diff : Differentiable ℂ snum := by
    have hprod : ∀ S : Finset (ClassGroup (𝓞 K)),
        Differentiable ℂ fun s : ℂ ↦ ∑ c ∈ S,
          classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * sΦ c s := by
      intro S
      induction S using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact differentiable_const 0
      | @insert c T hc ih =>
        have hsplit : (fun s : ℂ ↦ ∑ x ∈ insert c T,
            classCoeff x * ((Ideal.absNorm (J x : Ideal (𝓞 K)) : ℂ) ^ s) * sΦ x s) =
            fun s ↦ classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * sΦ c s +
              ∑ x ∈ T, classCoeff x * ((Ideal.absNorm (J x : Ideal (𝓞 K)) : ℂ) ^ s) * sΦ x s :=
          funext fun s ↦ Finset.sum_insert hc
        rw [hsplit]
        have hNpos : 0 < (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) :=
          Nat.cast_pos.mpr (absNorm_pos_nz (J c))
        have hcpow : Differentiable ℂ fun s : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s :=
          fun z ↦ differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hNpos.ne'))
        have hΛ₀ : Differentiable ℂ fun s : ℂ ↦ (fePair c).Λ₀ (s / 2) :=
          (fePair c).differentiable_Λ₀.comp (differentiable_id.div_const 2)
        have hsΦ : Differentiable ℂ (sΦ c) :=
          (((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul hΛ₀).sub
            (((differentiable_const 2).mul (differentiable_id.sub (differentiable_const 1))).mul
              (differentiable_const _))).add
            (((differentiable_const 2).mul differentiable_id).mul (differentiable_const _))
        exact (((differentiable_const _).mul hcpow).mul hsΦ).add ih
    exact hprod Finset.univ
  have hE_diff : Differentiable ℂ E :=
    ((differentiable_const _).mul hsnum_diff).mul (differentiable_invHeckeGammaFactor p m v)
  have hG_mero : Meromorphic G := fun z ↦
    (hE_diff.analyticAt z).meromorphicAt.div (analyticAt_id.meromorphicAt)
  have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    exact (hE_diff.analyticAt s).div analyticAt_id hs0
  have hsΦ_eq_Λ (c : ClassGroup (𝓞 K)) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      sΦ c s = s * (s - 1) * (fePair c).Λ (s / 2) := by
    let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
    rw [WeakFEPair.Λ]
    have hε : (fePair c).ε = 1 := by
      dsimp only [fePair]; exact secWeightedFEPair_ε ..
    have hk : (fePair c).k = 1 / 2 := by
      dsimp only [fePair]; exact secWeightedFEPair_k ..
    rw [hε, hk]
    simp only [smul_eq_mul]
    have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs1 (by linear_combination -2 * h)
    dsimp only [sΦ]
    push_cast
    field_simp [hs0, h1s]
    ring
  have hG_eq_L (s : ℂ) (hs : 1 < s.re) :
      G s = (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hgam0 : heckeGammaFactor p m v s ≠ 0 := heckeGammaFactor_ne_zero_of_re_pos p m v hs0
    have hΛ_eq (c : ClassGroup (𝓞 K)) :
        (fePair c).Λ (s / 2) =
          mellin (fun u ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
            weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c))) (s / 2) := by
      let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
      have hk : (fePair c).k = 1 / 2 := by dsimp only [fePair]; exact secWeightedFEPair_k ..
      have hhalf : (fePair c).k < (s / 2).re := by
        rw [hk, Complex.div_ofNat_re]; linarith
      have hm := ((fePair c).hasMellin hhalf).2.symm
      have hf : (fePair c).f =
          weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) := by
        dsimp only [fePair]; exact secWeightedFEPair_f ..
      have hf₀ : (fePair c).f₀ =
          weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c)) := by
        dsimp only [fePair]; exact secWeightedFEPair_f₀ ..
      rw [hf, hf₀] at hm
      exact hm
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * (fePair c).Λ (s / 2) =
          (torsionOrder K : ℂ) * heckeGammaFactor p m v s *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      rw [hΛ_eq c, mellin_weightedMellinKernel_sub_const p m v hv_sum hD (J c)
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ (J c))
        (finiteCondLatticeWeight_unit_compat hχ havg (J c)) hs]
      have ha_val (a : idealSet K (J c)) :
          finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
            (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) := by
        set x0 : 𝓞 K := idealLatticePreimage (J c) ⟨a.1, a.2.2⟩
        have hx0 := idealLatticePreimage_spec (J c) ⟨a.1, a.2.2⟩
        have hI_eq : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
          idealSetEquivPrincipal_apply_fst a hx0.2
        have hx0_ne : x0 ≠ 0 := by
          intro h0
          have hbot : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = ⊥ := by
            rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
          exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K (J c) a).1.1.2 hbot
        rw [finiteCondLatticeWeight_eq χ (J c) ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
        have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
            ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
          rw [Modulus.isCoprimeTo_iff]
          constructor
          · intro h v hv hmem
            exact h.2 v hv
              (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem))
          · intro h
            refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦ ?_⟩
            exact h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))
        by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
        · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
          set xK : Kˣ := Units.mk0 (x0 : K) hx0K
          have hprin : toPrincipalIdeal (𝓞 K) K xK =
              FractionalIdeal.mk0 K ⟨Ideal.span {x0},
                mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
            apply Units.ext; rw [coe_toPrincipalIdeal]; simp [xK]
          have hxK_mem :
              toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
            rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
          change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (mixedEmbedding K (xK : K)) = _
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
            ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
          congr 2; exact Subtype.ext hprin
        · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal :=
            fun h ↦ hcop (hcop_iff.mpr h)
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_not_coprime χ hnot, zero_mul]
      set F_I : {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
          ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
      have hFn : Summable fun I ↦ ‖F_I I‖ := by
        have hbase :=
          ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
            (fun I : (Ideal (𝓞 K))⁰ ↦ (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
        refine hbase.congr fun I ↦ ?_
        simp only [Function.comp_apply, F_I, idealTerm_def,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
          div_eq_mul_inv]
      have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
      have htsum_idealSet :
          (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            (torsionOrder K : ℂ) * ∑' I, F_I I := by
        have hcongr : (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            ∑' a : idealSet K (J c), F_I (idealSetEquivPrincipal K (J c) a).1 * 1 := by
          refine tsum_congr fun a ↦ ?_
          rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
        rw [hcongr, (idealSetEquivPrincipal K (J c)).tsum_eq (fun q ↦ F_I q.1 * (1 : ℂ)),
          ← tsum_mul_tsum_of_summable_norm hFn h1_sum, tsum_const, torsionOrder, nsmul_eq_mul,
          mul_one, mul_comm]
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
        rw [← Units.val_mul]
        have hinv : (χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c),
            coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ *
            χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J c : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (hJ_cop c)).1⟩,
              coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩ = 1 := inv_mul_cancel _
        rw [hinv, Units.val_one]
      have hN_mul : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
        rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
      calc classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (heckeGammaFactor p m v s * ((torsionOrder K : ℂ) *
              ((unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                  (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                    (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
          = (classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K))) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
              (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by ring
        _ = _ := by rw [hcoeff_mul, hN_mul, one_mul, one_mul]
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
    have hsnum_eq : snum s =
        s * (s - 1) * ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
      rw [hL_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hsΦ_eq_Λ c s hs_ne0 hs_ne1]
      have hu := hunfold c
      linear_combination s * (s - 1) * hu
    dsimp only [G, E]
    rw [hsnum_eq, invHeckeGammaFactor_def]
    field_simp [ht0, hgam0, hs_ne0]
  have hG1 : χ ≠ 1 → G 1 = 0 := by
    intro hne
    obtain ⟨G₀, hG₀_an, hG₀_eq, hG₀_1⟩ :=
      exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ havg
    have hconn : IsPreconnected {s : ℂ | 0 < s.re} :=
      (convex_halfSpace_re_gt 0).isPreconnected
    have hev : G =ᶠ[𝓝 (2 : ℂ)] G₀ := by
      have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      exact Filter.eventually_of_mem hopen fun z hz ↦ by rw [hG_eq_L z hz, hG₀_eq z hz]
    have h1_mem : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
    have h2_mem : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
    rw [hG_an.eqOn_of_preconnected_of_eventuallyEq hG₀_an hconn h2_mem hev h1_mem]
    exact hG₀_1 hne
  refine ⟨G, hG_mero, hG_an, hG_eq_L, hG1, ?_⟩
  -- Phragmén–Lindelöf on `-1/2 ≤ s.re ≤ 3/2` for `Q(s) = E(s) / (s + 3)^(n + 2)`.
  set d : ℕ := Module.finrank ℚ K + 2
  let Q (s : ℂ) : ℂ := E s / (s + 3) ^ d
  have hre_add3 {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re) : (5 / 2 : ℝ) ≤ (s + 3).re := by
    simp only [Complex.add_re, Complex.re_ofNat]; linarith
  have hs3_ne {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re) : s + 3 ≠ 0 := by
    intro h; have h1 := hre_add3 hs; rw [h] at h1; norm_num at h1
  have hs3_ge_im {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re) :
      (|s.im| + 3) / 3 ≤ ‖s + 3‖ := by
    have h1 : (5 / 2 : ℝ) ≤ ‖s + 3‖ := (hre_add3 hs).trans (Complex.re_le_norm _)
    have h2 : |s.im| ≤ ‖s + 3‖ := by
      have him : (s + 3).im = s.im := by simp
      rw [← him]; exact Complex.abs_im_le_norm (s + 3)
    linarith
  -- 1. `DiffContOnCl ℂ Q (re ⁻¹' Ioo (-1/2) (3/2))`
  have hQ_diff : DiffContOnCl ℂ Q (Complex.re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2 : ℝ)) := by
    have hdiff_open : DifferentiableOn ℂ Q {s : ℂ | -(1 : ℝ) < s.re} := fun s hs ↦
      ((hE_diff s).div ((differentiableAt_id.add (differentiableAt_const 3)).pow d)
        (pow_ne_zero d (fun h ↦ by
          have hre : (s + 3).re = s.re + 3 := by simp
          have hs' : -(1 : ℝ) < s.re := hs
          rw [h] at hre; simp at hre; linarith))).differentiableWithinAt
    have hsub : closure (Complex.re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2 : ℝ)) ⊆
        {s : ℂ | -(1 : ℝ) < s.re} := by
      intro s hs
      have hcl : s.re ∈ closure (Ioo (-(1 / 2 : ℝ)) (3 / 2 : ℝ)) :=
        (Complex.continuous_re.closure_preimage_subset _) hs
      rw [closure_Ioo (by norm_num : -(1 / 2 : ℝ) ≠ 3 / 2)] at hcl
      change -(1 : ℝ) < s.re; linarith [hcl.1]
    exact ⟨hdiff_open.mono (fun s hs ↦ hsub (subset_closure hs)),
      (hdiff_open.continuousOn).mono hsub⟩
  -- 2. Finite-order bound in the open strip
  have hQ_growth : ∃ A B : ℝ, Q =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2 : ℝ))]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨B_g, hBg_pos, hBg⟩ := isBigO_invHeckeGammaFactor_exp_sq p m v
    have hΛ₀_bd (c : ClassGroup (𝓞 K)) : ∃ M_c > (0 : ℝ), ∀ s : ℂ,
        -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → ‖(fePair c).Λ₀ (s / 2)‖ ≤ M_c := by
      obtain ⟨M_c, hMc_pos, hMc⟩ :=
        exists_norm_Λ₀_le_of_re_mem_Icc (fePair c) (-(1 / 4 : ℝ)) (3 / 4)
      refine ⟨M_c, hMc_pos, fun s hsa hsb ↦ hMc (s / 2) ?_ ?_⟩
      · rw [Complex.div_ofNat_re]; linarith
      · rw [Complex.div_ofNat_re]; linarith
    choose M_c hMc_pos hMc using hΛ₀_bd
    set C_num : ℝ := ∑ c : ClassGroup (𝓞 K),
      ‖classCoeff c‖ * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (3 / 2 : ℝ)) *
        (M_c c + 2 * ‖(fePair c).f₀‖ + 2 * ‖(fePair c).g₀‖ + 1)
    have hC_num : 0 ≤ C_num := Finset.sum_nonneg fun c _ ↦ by
      have := hMc_pos c
      positivity
    refine ⟨(2 : ℝ), B_g + 1, Asymptotics.IsBigO.of_bound
      (‖(torsionOrder K : ℂ)⁻¹‖ * C_num * 4 * Real.exp B_g + 1) ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with s hs
    have hsa : -(1 / 2 : ℝ) ≤ s.re := hs.1.le
    have hsb : s.re ≤ 3 / 2 := hs.2.le
    have hsnum_le : ‖snum s‖ ≤ C_num * (‖s‖ + 1) ^ 2 := by
      dsimp only [snum, C_num]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [norm_mul, norm_mul]
      have hNpos : (0 : ℝ) < (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (absNorm_pos_nz (J c))
      have hNge1 : (1 : ℝ) ≤ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) :=
        Nat.one_le_cast.mpr (absNorm_pos_nz (J c))
      have hNpow : ‖(Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s‖ ≤
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Complex.norm_natCast_cpow_of_pos (absNorm_pos_nz (J c))]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 hsb
      have hsΦ_le : ‖sΦ c s‖ ≤ (M_c c + 2 * ‖(fePair c).f₀‖ + 2 * ‖(fePair c).g₀‖ + 1) *
          (‖s‖ + 1) ^ 2 := by
        have h1 : ‖s * (s - 1) * (fePair c).Λ₀ (s / 2)‖ ≤ M_c c * (‖s‖ + 1) ^ 2 := by
          rw [norm_mul, norm_mul]
          have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le s 1).trans (by simp)
          have hss : ‖s‖ * ‖s - 1‖ ≤ (‖s‖ + 1) ^ 2 := by nlinarith [norm_nonneg s]
          calc ‖s‖ * ‖s - 1‖ * ‖(fePair c).Λ₀ (s / 2)‖
              ≤ (‖s‖ + 1) ^ 2 * M_c c :=
                mul_le_mul hss (hMc c s hsa hsb) (norm_nonneg _) (by positivity)
            _ = M_c c * (‖s‖ + 1) ^ 2 := by ring
        have h2 : ‖2 * (s - 1) * (fePair c).f₀‖ ≤ 2 * ‖(fePair c).f₀‖ * (‖s‖ + 1) ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_two]
          have hs1 : ‖s - 1‖ ≤ (‖s‖ + 1) ^ 2 := by
            have := (norm_sub_le s 1).trans (by simp : ‖s‖ + ‖(1 : ℂ)‖ ≤ ‖s‖ + 1)
            nlinarith [norm_nonneg s]
          nlinarith [norm_nonneg (fePair c).f₀]
        have h3 : ‖2 * s * (fePair c).g₀‖ ≤ 2 * ‖(fePair c).g₀‖ * (‖s‖ + 1) ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_two]
          have hs1 : ‖s‖ ≤ (‖s‖ + 1) ^ 2 := by nlinarith [norm_nonneg s]
          nlinarith [norm_nonneg (fePair c).g₀]
        have hsub_tri := norm_sub_le (s * (s - 1) * (fePair c).Λ₀ (s / 2))
          (2 * (s - 1) * (fePair c).f₀)
        dsimp only [sΦ]
        calc ‖s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀ +
              2 * s * (fePair c).g₀‖
            ≤ ‖s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀‖ +
              ‖2 * s * (fePair c).g₀‖ := norm_add_le _ _
          _ ≤ ‖s * (s - 1) * (fePair c).Λ₀ (s / 2)‖ + ‖2 * (s - 1) * (fePair c).f₀‖ +
              ‖2 * s * (fePair c).g₀‖ := by linarith
          _ ≤ _ := by linarith [sq_nonneg (‖s‖ + 1)]
      calc ‖classCoeff c‖ * ‖(Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s‖ * ‖sΦ c s‖
          ≤ ‖classCoeff c‖ * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (3 / 2 : ℝ)) *
              ((M_c c + 2 * ‖(fePair c).f₀‖ + 2 * ‖(fePair c).g₀‖ + 1) * (‖s‖ + 1) ^ 2) := by
            gcongr
        _ = _ := by ring
    have hden_ge1 : (1 : ℝ) ≤ ‖(s + 3) ^ d‖ := by
      rw [norm_pow]
      exact one_le_pow₀ (by linarith [hre_add3 hsa, Complex.re_le_norm (s + 3)])
    have hsq_exp : (‖s‖ + 1) ^ 2 ≤ 4 * Real.exp (‖s‖ ^ 2) := by
      have h1 : (‖s‖ + 1) ^ 2 ≤ 2 * (1 + ‖s‖ ^ 2) := by nlinarith [sq_nonneg (‖s‖ - 1)]
      have h2 : 1 + ‖s‖ ^ 2 ≤ Real.exp (‖s‖ ^ 2) := by linarith [Real.add_one_le_exp (‖s‖ ^ 2)]
      linarith [Real.exp_pos (‖s‖ ^ 2)]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show ‖s‖ ^ (2 : ℝ) = ‖s‖ ^ 2 by norm_cast]
    dsimp only [Q, E]
    rw [norm_div, norm_mul, norm_mul]
    calc ‖(torsionOrder K : ℂ)⁻¹‖ * ‖snum s‖ * ‖invHeckeGammaFactor p m v s‖ / ‖(s + 3) ^ d‖
        ≤ ‖(torsionOrder K : ℂ)⁻¹‖ * ‖snum s‖ * ‖invHeckeGammaFactor p m v s‖ :=
          div_le_self (by positivity) hden_ge1
      _ ≤ ‖(torsionOrder K : ℂ)⁻¹‖ * (C_num * (‖s‖ + 1) ^ 2) *
            Real.exp (B_g * (1 + ‖s‖ ^ 2)) := by
          gcongr; exact hBg s
      _ ≤ ‖(torsionOrder K : ℂ)⁻¹‖ * (C_num * (4 * Real.exp (‖s‖ ^ 2))) *
            Real.exp (B_g * (1 + ‖s‖ ^ 2)) := by
          gcongr
      _ = (‖(torsionOrder K : ℂ)⁻¹‖ * C_num * 4 * Real.exp B_g) *
            Real.exp ((B_g + 1) * ‖s‖ ^ 2) := by
          rw [show B_g * (1 + ‖s‖ ^ 2) = B_g + B_g * ‖s‖ ^ 2 by ring, Real.exp_add,
            show (B_g + 1) * ‖s‖ ^ 2 = B_g * ‖s‖ ^ 2 + ‖s‖ ^ 2 by ring, Real.exp_add]
          ring
      _ ≤ (‖(torsionOrder K : ℂ)⁻¹‖ * C_num * 4 * Real.exp B_g + 1) *
            Real.exp ((B_g + 1) * ‖s‖ ^ 2) := by
          nlinarith [Real.exp_pos ((B_g + 1) * ‖s‖ ^ 2)]
  -- 3. Left edge bound on `s.re = -1/2`
  have hQ_left : ∃ C₁ > (0 : ℝ), ∀ s : ℂ, s.re = -(1 / 2 : ℝ) → ‖Q s‖ ≤ C₁ := by
    obtain ⟨C_gam, hCgam_pos, hCgam⟩ :=
      norm_heckeGammaFactor_dual_mul_inv_le_of_re_eq_neg_half p m v
    have hdual_c (c : ClassGroup (𝓞 K)) : ∃ C_c > (0 : ℝ), ∀ s : ℂ, s.re = -(1 / 2 : ℝ) →
        ‖(fePair c).Λ (s / 2)‖ ≤ C_c * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
      let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
      exact norm_dual_mellin_le_of_re_eq_neg_half hχ havg hD (J c)
    choose C_c hCc_pos hCc using hdual_c
    set C_sum : ℝ := ∑ c : ClassGroup (𝓞 K),
      ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-(1 / 2 : ℝ)) * C_c c
    have hC_sum : 0 ≤ C_sum := Finset.sum_nonneg fun c _ ↦ by
      have := hCc_pos c
      positivity
    set C₁ : ℝ := ‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * C_gam * (3 : ℝ) ^ d + 1
    refine ⟨C₁, by positivity, fun s hs ↦ ?_⟩
    have hs_ne0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
    have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
    have hE_le : ‖E s‖ ≤ ‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * C_gam *
        (|s.im| + 3) ^ d := by
      have hs_le : ‖s‖ ≤ |s.im| + 3 := by
        have := Complex.norm_le_abs_re_add_abs_im s
        rw [hs] at this
        norm_num at this
        linarith
      have hs1_le : ‖s - 1‖ ≤ |s.im| + 3 := by
        have := Complex.norm_le_abs_re_add_abs_im (s - 1)
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hs]
          at this
        norm_num at this
        linarith
      have hss1 : ‖s * (s - 1)‖ ≤ (|s.im| + 3) ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul hs_le hs1_le (norm_nonneg _) (by positivity)
      have hsnum_le : ‖snum s‖ ≤
          C_sum * ‖s * (s - 1)‖ * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
        dsimp only [snum, C_sum]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [hsΦ_eq_Λ c s hs_ne0 hs_ne1, norm_mul, norm_mul, norm_mul,
          Complex.norm_natCast_cpow_of_pos (absNorm_pos_nz (J c)), hs]
        have h1 := hCc c s hs
        calc ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (‖s * (s - 1)‖ * ‖(fePair c).Λ (s / 2)‖)
            ≤ ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (‖s * (s - 1)‖ * (C_c c * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖)) := by
              gcongr
          _ = _ := by ring
      dsimp only [E]
      rw [norm_mul, norm_mul, invHeckeGammaFactor_def]
      calc ‖(torsionOrder K : ℂ)⁻¹‖ * ‖snum s‖ * ‖(heckeGammaFactor p m v s)⁻¹‖
          ≤ ‖(torsionOrder K : ℂ)⁻¹‖ *
              (C_sum * ‖s * (s - 1)‖ * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖) *
              ‖(heckeGammaFactor p m v s)⁻¹‖ := by
            gcongr
        _ = ‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * ‖s * (s - 1)‖ *
              ‖heckeGammaFactor p (-m) (-v) (1 - s) * (heckeGammaFactor p m v s)⁻¹‖ := by
            rw [norm_mul (heckeGammaFactor _ _ _ _)]; ring
        _ ≤ ‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * (|s.im| + 3) ^ 2 *
              (C_gam * (|s.im| + 3) ^ Module.finrank ℚ K) := by
            have h1 := hCgam s hs
            gcongr
        _ = ‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * C_gam * (|s.im| + 3) ^ d := by
            dsimp only [d]; rw [pow_add]; ring
    have hden_ge : ((|s.im| + 3) / 3) ^ d ≤ ‖(s + 3) ^ d‖ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (by positivity) (hs3_ge_im hs.ge) d
    dsimp only [Q]
    rw [norm_div]
    have hpos_den : 0 < ((|s.im| + 3) / 3) ^ d := by positivity
    calc ‖E s‖ / ‖(s + 3) ^ d‖
        ≤ (‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * C_gam * (|s.im| + 3) ^ d) /
            ((|s.im| + 3) / 3) ^ d :=
          div_le_div₀ (by positivity) hE_le hpos_den hden_ge
      _ = ‖(torsionOrder K : ℂ)⁻¹‖ * C_sum * C_gam * (3 : ℝ) ^ d := by
          rw [div_pow]
          have hne : (|s.im| + 3) ^ d ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ C₁ := by dsimp only [C₁]; linarith
  -- 4. Right edge bound on `s.re = 3/2`
  have hQ_right : ∃ C₂ > (0 : ℝ), ∀ s : ℂ, s.re = 3 / 2 → ‖Q s‖ ≤ C₂ := by
    obtain ⟨C_L, hCL_pos, hCL⟩ := exists_norm_LSeries_le_of_re_ge (unitaryHeckeWeight χ hχ)
      (σ := 3 / 2) (by norm_num)
    set C₂ : ℝ := C_L * (3 : ℝ) ^ d + 1
    refine ⟨C₂, by positivity, fun s hs ↦ ?_⟩
    have hs1 : 1 < s.re := by linarith
    have hs_ne0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
    have hE_eq : E s = s * (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
      have hG := hG_eq_L s hs1
      dsimp only [G] at hG
      rw [div_eq_iff hs_ne0] at hG
      rw [hG]; ring
    have hs_le : ‖s‖ ≤ |s.im| + 3 := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hs] at this; norm_num at this; linarith
    have hs1_le : ‖s - 1‖ ≤ |s.im| + 3 := by
      have := Complex.norm_le_abs_re_add_abs_im (s - 1)
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hs]
        at this
      norm_num at this; linarith
    have hE_le : ‖E s‖ ≤ C_L * (|s.im| + 3) ^ d := by
      rw [hE_eq, norm_mul, norm_mul]
      have hpow2 : (|s.im| + 3) ^ 2 ≤ (|s.im| + 3) ^ d := by
        have hge1 : (1 : ℝ) ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
        exact pow_le_pow_right₀ hge1 (by dsimp only [d]; omega)
      calc ‖s‖ * ‖s - 1‖ * ‖LSeries _ s‖
          ≤ (|s.im| + 3) * (|s.im| + 3) * C_L :=
            mul_le_mul (mul_le_mul hs_le hs1_le (norm_nonneg _) (by positivity))
              (hCL s hs.ge) (norm_nonneg _) (by positivity)
        _ = C_L * (|s.im| + 3) ^ 2 := by ring
        _ ≤ C_L * (|s.im| + 3) ^ d := mul_le_mul_of_nonneg_left hpow2 hCL_pos.le
    have hden_ge : ((|s.im| + 3) / 3) ^ d ≤ ‖(s + 3) ^ d‖ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (by positivity) (hs3_ge_im (by linarith)) d
    dsimp only [Q]
    rw [norm_div]
    have hpos_den : 0 < ((|s.im| + 3) / 3) ^ d := by positivity
    calc ‖E s‖ / ‖(s + 3) ^ d‖
        ≤ (C_L * (|s.im| + 3) ^ d) / ((|s.im| + 3) / 3) ^ d :=
          div_le_div₀ (by positivity) hE_le hpos_den hden_ge
      _ = C_L * (3 : ℝ) ^ d := by
          rw [div_pow]
          have hne : (|s.im| + 3) ^ d ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ C₂ := by dsimp only [C₂]; linarith
  -- 5. Apply Phragmén–Lindelöf on `[-1/2, 3/2]` and combine with `Re s ∈ [3/2, 3]`
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hQ_left
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hQ_right
  set C_strip : ℝ := max C₁ C₂
  have hC_strip_pos : 0 < C_strip := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have hQ_strip : ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → ‖Q s‖ ≤ C_strip := fun s hsa hsb ↦
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num : -(1 / 2 : ℝ) < 3 / 2)
      hQ_diff hQ_growth
      (fun w hw ↦ (hC₁ w hw).trans (le_max_left _ _))
      (fun w hw ↦ (hC₂ w hw).trans (le_max_right _ _))
      ⟨hsa, hsb⟩
  obtain ⟨C_L32, hCL32_pos, hCL32⟩ := exists_norm_LSeries_le_of_re_ge (unitaryHeckeWeight χ hχ)
    (σ := 3 / 2) (by norm_num)
  set C_final : ℝ := max (4 * C_strip * (2 : ℝ) ^ d) (C_L32 * 2) + 1
  refine ⟨C_final, by positivity, fun s hs14 hs3 ↦ ?_⟩
  rcases le_or_gt s.re (3 / 2 : ℝ) with hle | hgt
  · have hQ_s := hQ_strip s (by linarith) hle
    have hE_s : ‖E s‖ ≤ C_strip * ‖s + 3‖ ^ d := by
      dsimp only [Q] at hQ_s
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hs3_ne (by linarith))) d)]
        at hQ_s
      exact hQ_s
    have hs3_le : ‖s + 3‖ ≤ 2 * (|s.im| + 3) := by
      have h := Complex.norm_le_abs_re_add_abs_im (s + 3)
      have hre : |(s + 3).re| ≤ 6 := by
        simp only [Complex.add_re, Complex.re_ofNat]
        rw [abs_le]; constructor <;> linarith
      have him : |(s + 3).im| = |s.im| := by simp
      linarith [abs_nonneg s.im]
    have hs_ge : (1 / 4 : ℝ) ≤ ‖s‖ := hs14.trans (Complex.re_le_norm s)
    dsimp only [G]
    rw [norm_div]
    calc ‖E s‖ / ‖s‖
        ≤ (C_strip * ‖s + 3‖ ^ d) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hE_s (by norm_num) hs_ge
      _ = 4 * C_strip * ‖s + 3‖ ^ d := by ring
      _ ≤ 4 * C_strip * (2 * (|s.im| + 3)) ^ d := by
          gcongr
      _ = (4 * C_strip * (2 : ℝ) ^ d) * (|s.im| + 3) ^ d := by rw [mul_pow]; ring
      _ ≤ C_final * (|s.im| + 3) ^ d := by
          gcongr
          dsimp only [C_final]
          linarith [le_max_left (4 * C_strip * (2 : ℝ) ^ d) (C_L32 * 2)]
  · rw [hG_eq_L s (by linarith), norm_mul]
    have hs1_le : ‖s - 1‖ ≤ 2 * (|s.im| + 3) := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : |(s - 1).re| ≤ 3 := by
        simp only [Complex.sub_re, Complex.one_re]
        rw [abs_le]; constructor <;> linarith
      have him : |(s - 1).im| = |s.im| := by simp
      linarith [abs_nonneg s.im]
    have hpow1 : (|s.im| + 3) ≤ (|s.im| + 3) ^ d := by
      have hge1 : (1 : ℝ) ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
      simpa using pow_le_pow_right₀ hge1 (show 1 ≤ d by dsimp only [d]; omega)
    calc ‖s - 1‖ * ‖LSeries _ s‖
        ≤ (2 * (|s.im| + 3)) * C_L32 :=
          mul_le_mul hs1_le (hCL32 s hgt.le) (norm_nonneg _) (by positivity)
      _ = (C_L32 * 2) * (|s.im| + 3) := by ring
      _ ≤ (C_L32 * 2) * (|s.im| + 3) ^ d := mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ C_final * (|s.im| + 3) ^ d := by
          gcongr
          dsimp only [C_final]
          linarith [le_max_right (4 * C_strip * (2 : ℝ) ^ d) (C_L32 * 2)]

/-- **Analytic and meromorphic continuation with polynomial vertical strip growth for `L(χ, s)`
when `χ ≠ 1`**: for every nontrivial normalized unitary Hecke character `χ` (`χ.shift = 0`,
`heckeAvgImShift χ = 0`, `χ ≠ 1`), there is a meromorphic function `F : ℂ → ℂ`, analytic on
`{s | 0 < s.re}`, agreeing with `L(χ, s)` on `{s | 1 < s.re}`, and satisfying
`‖F s‖ ≤ C * (|s.im| + 3) ^ ([K : ℚ] + 2)` on the entire half-plane `1/4 ≤ Re s`. -/
theorem exists_analyticOnNhd_LSeries_normalized_with_growth
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) (hne : χ ≠ 1) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        F s = LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) ∧
      ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 4 ≤ s.re →
        ‖F s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 2) := by
  obtain ⟨G, hG_mero, hG_an, hG_eq, hG1, C_G, hCG_pos, hCG⟩ :=
    exists_analyticOnNhd_sub_one_mul_LSeries_normalized_with_growth hχ havg
  have hG1_0 : G 1 = 0 := hG1 hne
  let F : ℂ → ℂ := dslope G 1
  have hF_an : AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re} := hG_an.dslope 1
  have hF_mero : Meromorphic F := by
    intro z
    by_cases hz : z = 1
    · rw [hz]; exact (hF_an 1 (by norm_num)).meromorphicAt
    · have hev : F =ᶠ[𝓝[≠] z] fun w ↦ (w - 1)⁻¹ * (G w - G 1) := by
        have hopen : ({1}ᶜ : Set ℂ) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
        exact Filter.eventually_of_mem (nhdsWithin_le_nhds hopen) fun w hw ↦ by
          exact dslope_of_ne G hw
      exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
        ((hG_mero z).sub (analyticAt_const.meromorphicAt))).congr hev.symm
  have hF_eq : ∀ s : ℂ, 1 < s.re →
      F s = LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [show F s = (s - 1)⁻¹ * (G s - G 1) from dslope_of_ne G hs1, hG1_0, sub_zero,
      hG_eq s hs, inv_mul_cancel_left₀ (sub_ne_zero.mpr hs1)]
  have hcont_ball : ContinuousOn F (Metric.closedBall (1 : ℂ) (1 / 2)) := by
    refine fun z hz ↦ (hF_an z ?_).continuousAt.continuousWithinAt
    have h1 : ‖z - 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre : |(z - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm (z - 1)).trans h1
    simp only [Complex.sub_re, Complex.one_re, abs_le] at hre
    change 0 < z.re; linarith
  obtain ⟨M_ball, hM_ball⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    hcont_ball
  obtain ⟨C_L2, hCL2_pos, hCL2⟩ := exists_norm_LSeries_le_of_re_ge (unitaryHeckeWeight χ hχ)
    (σ := 2) (by norm_num)
  set d : ℕ := Module.finrank ℚ K + 2
  set C_F : ℝ := max (max (max M_ball 0) (2 * C_G)) C_L2 + 1
  refine ⟨F, hF_mero, hF_an, hF_eq, C_F, by positivity, fun s hs14 ↦ ?_⟩
  have hpow_ge1 : (1 : ℝ) ≤ (|s.im| + 3) ^ d :=
    one_le_pow₀ (by linarith [abs_nonneg s.im])
  rcases le_or_gt s.re 2 with hle2 | hgt2
  · by_cases hball : ‖s - 1‖ ≤ 1 / 2
    · have hmem : s ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      calc ‖F s‖ ≤ M_ball := hM_ball s hmem
        _ ≤ max M_ball 0 := le_max_left _ _
        _ ≤ C_F := by
            dsimp only [C_F]
            linarith [le_max_left (max M_ball 0) (2 * C_G),
              le_max_left (max (max M_ball 0) (2 * C_G)) C_L2]
        _ ≤ C_F * (|s.im| + 3) ^ d := le_mul_of_one_le_right (by positivity) hpow_ge1
    · push Not at hball
      have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hball; linarith
      rw [show F s = (s - 1)⁻¹ * (G s - G 1) from dslope_of_ne G hs1, hG1_0, sub_zero,
        norm_mul, norm_inv, ← div_eq_inv_mul]
      calc ‖G s‖ / ‖s - 1‖
          ≤ (C_G * (|s.im| + 3) ^ d) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) (hCG s hs14 (by linarith)) (by norm_num) hball.le
        _ = (2 * C_G) * (|s.im| + 3) ^ d := by ring
        _ ≤ C_F * (|s.im| + 3) ^ d := by
            gcongr
            dsimp only [C_F]
            linarith [le_max_right (max M_ball 0) (2 * C_G),
              le_max_left (max (max M_ball 0) (2 * C_G)) C_L2]
  · rw [hF_eq s (by linarith)]
    calc ‖LSeries _ s‖ ≤ C_L2 := hCL2 s hgt2.le
      _ ≤ C_F := by
          dsimp only [C_F]
          linarith [le_max_right (max (max M_ball 0) (2 * C_G)) C_L2]
      _ ≤ C_F * (|s.im| + 3) ^ d := le_mul_of_one_le_right (by positivity) hpow_ge1

end TauCeti.LFunctions
