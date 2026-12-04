/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.NonautonomousTonelli
import PaperLib.Analysis.Variational.NonautonomousEnergy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Nonautonomous Tonelli–Weierstrass `C²` Regularity and Euler–Lagrange Equations

Establishes Du Bois-Reymond bootstrap, full `C²` regularity, and classical Euler–Lagrange
equations for every absolutely continuous minimizer of `Variational.IsNonautonomousTonelliOn L a b`
(and `Variational.IsNonautonomousTonelliLagrangian L`), under standard Lean axioms.

## Main declarations

- `Variational.IsNonautonomousTonelliOn.contDiffOn_two_and_eulerLagrange_of_isMinimizer`
- `Variational.IsNonautonomousTonelliLagrangian.exists_c2_minimizer`
-/

public section

namespace Variational

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

section NonautonomousRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eq_zero_of_tendsto_inv_mul_nonneg_reg' {f : ℝ → ℝ} {δ L₀ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ ε, |ε| ≤ δ → 0 ≤ f ε)
    (htend : ∀ seq : ℕ → ℝ, (∀ n, |seq n| ≤ δ) → (∀ n, seq n ≠ 0) →
      Tendsto seq atTop (𝓝 0) → Tendsto (fun n ↦ (seq n)⁻¹ * f (seq n)) atTop (𝓝 L₀)) :
    L₀ = 0 := by
  let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_le : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_pos (ha_pos n)]; exact div_le_self hδ.le (by linarith)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero, div_eq_mul_inv, one_div, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hge : 0 ≤ L₀ := ge_of_tendsto (htend a ha_le (fun n ↦ (ha_pos n).ne') ha_lim)
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (ha_pos n).le) (hnonneg _ (ha_le n)))
  have hle : L₀ ≤ 0 := le_of_tendsto (htend (fun n ↦ -a n) (fun n ↦ by rw [abs_neg]; exact ha_le n)
      (fun n ↦ neg_ne_zero.mpr (ha_pos n).ne') (by simpa only [neg_zero] using ha_lim.neg))
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr (ha_pos n).le)) (hnonneg _ (by rw [abs_neg]; exact ha_le n)))
  exact le_antisymm hle hge

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_norm_bound_on_Icc_reg' {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (uIcc_of_le hab.le ▸ hγ.continuousOn)
  exact ⟨max B 0, le_max_right _ _, fun t ht ↦ (hB t ht).trans (le_max_left _ _)⟩

private lemma continuous_gradX' {L : ℝ × E × E → ℝ} (hcd : ContDiff ℝ 2 L) :
    Continuous (fun z : ℝ × E × E ↦ gradient (fun q ↦ L (z.1, q, z.2.2)) z.2.1) := by
  let in2 : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  have heq : (fun z : ℝ × E × E ↦ gradient (fun q ↦ L (z.1, q, z.2.2)) z.2.1) =
      fun z ↦ (toDual ℝ E).symm (((compL ℝ E (ℝ × E × E) ℝ).flip in2) (fderiv ℝ L z)) := by
    ext ⟨t, q, u⟩; change (toDual ℝ E).symm (fderiv ℝ (fun q' ↦ L (t, q', u)) q) = _
    have harg : HasFDerivAt (fun q' : E ↦ (t, q', u)) in2 q :=
      ((hasFDerivAt_const (𝕜 := ℝ) t q).prodMk
        ((hasFDerivAt_id q).prodMk (hasFDerivAt_const (𝕜 := ℝ) u q))).congr_fderiv
          (ContinuousLinearMap.ext fun δ ↦ by simp [in2])
    have hcomp := (hcd.differentiable (by norm_num) (t, q, u)).hasFDerivAt.comp q harg
    rw [show fderiv ℝ (fun q' : E ↦ L (t, q', u)) q =
        fderiv ℝ (L ∘ fun q' : E ↦ (t, q', u)) q from rfl, hcomp.fderiv]; rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
    (((compL ℝ E (ℝ × E × E) ℝ).flip in2).continuous.comp (hcd.continuous_fderiv (by norm_num)))

private lemma contDiff_gradV' {L : ℝ × E × E → ℝ} (hcd : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (fun z : ℝ × E × E ↦ gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2) := by
  let in3 : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  have heq : (fun z : ℝ × E × E ↦ gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2) =
      fun z ↦ (toDual ℝ E).symm (((compL ℝ E (ℝ × E × E) ℝ).flip in3) (fderiv ℝ L z)) := by
    ext ⟨t, q, u⟩; change (toDual ℝ E).symm (fderiv ℝ (fun u' ↦ L (t, q, u')) u) = _
    have harg : HasFDerivAt (fun u' : E ↦ (t, q, u')) in3 u :=
      ((hasFDerivAt_const (𝕜 := ℝ) t u).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q u).prodMk (hasFDerivAt_id u))).congr_fderiv
          (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
    have hcomp := (hcd.differentiable (by norm_num) (t, q, u)).hasFDerivAt.comp u harg
    rw [show fderiv ℝ (fun u' : E ↦ L (t, q, u')) u =
        fderiv ℝ (L ∘ fun u' : E ↦ (t, q, u')) u from rfl, hcomp.fderiv]; rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (((compL ℝ E (ℝ × E × E) ℝ).flip in3).contDiff.comp (hcd.fderiv_right (m := 1) (by norm_num)))

private lemma nonaut_first_variation_eq_zero {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} {γ : ℝ → E}
    (hγ : IsNonautonomousActionCurve L a b x y γ)
    (hmin : (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y)
    {Rx V : ℝ} (hRx : ∀ t ∈ Icc a b, ‖γ t‖ ≤ Rx)
    (hv_ae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖deriv γ s‖ ≤ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : tsupport ψ ⊆ Ioo a b) (e : E) :
    (∫ s in Ioc a b,
      (ψ s * ⟪gradient (fun q ↦ L (s, q, deriv γ s)) (γ s), e⟫_ℝ +
        deriv ψ s * ⟪gradient (fun v ↦ L (s, γ s, v)) (deriv γ s), e⟫_ℝ)) = 0 := by
  have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
  have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc a b)) :=
    (hγ.1.continuousOn.mono
      (by rw [uIcc_of_le hab.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hψ_c : Continuous ψ := hψ.continuous
  have hψ'_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ_out : ∀ s, s ∉ Ioo a b → ψ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp h)
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ_c.continuousOn (s := Icc a b))
  obtain ⟨Mψ', hMψ'⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hψ'_c.continuousOn (s := Icc a b))
  set M_tot : ℝ := max Mψ 0 + max Mψ' 0
  set Rx_var : ℝ := Rx + max Mψ 0 * ‖e‖; set Rv_var : ℝ := V + max Mψ' 0 * ‖e‖
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hL.exists_c2_bounds_on_closedBall Rx_var Rv_var
  have hψ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ψ t • e) a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (hψ_c.continuousOn.smul continuousOn_const) countable_empty
      (fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt.smul_const e)
      ((hψ'_c.smul continuous_const).intervalIntegrable a b)
  have hq_bound : ∀ {r s : ℝ}, |r| ≤ 1 → s ∈ Icc a b → ‖γ s + r • (ψ s • e)‖ ≤ Rx_var :=
    fun {r s} hr hs ↦ (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      exact (add_le_add (hRx s hs) (mul_le_mul hr (mul_le_mul_of_nonneg_right
        ((hMψ s hs).trans (le_max_left Mψ 0)) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)).trans_eq (by simp [Rx_var])
  have hv_bound : ∀ {r s : ℝ}, |r| ≤ 1 → s ∈ Icc a b → ‖deriv γ s‖ ≤ V →
      ‖deriv γ s + r • (deriv ψ s • e)‖ ≤ Rv_var := fun {r s} hr hs hvs ↦
    (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      exact (add_le_add hvs (mul_le_mul hr (mul_le_mul_of_nonneg_right
        ((hMψ' s hs).trans (le_max_left Mψ' 0)) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)).trans_eq (by simp [Rv_var])
  have hLε_asm : ∀ ε : ℝ, AEStronglyMeasurable
      (fun s ↦ L (s, γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)))
      (volume.restrict (Ioc a b)) := fun ε ↦ by
    have h1 : Continuous fun s : ℝ ↦ ε • (ψ s • e) := by fun_prop
    have h2 : Continuous fun s : ℝ ↦ ε • (deriv ψ s • e) := by fun_prop
    exact hL.contDiff.continuous.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        ((hγ_m.add h1.aestronglyMeasurable).prodMk (hv_asm.add h2.aestronglyMeasurable)))
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  have hbdd : BddBelow (nonautonomousActionValueSet L a b x y) := by
    refine ⟨(b - a) * m₀, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    rw [← show (∫ _ in a..b, m₀) = (b - a) * m₀ by simp]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hη.2.2.2
      fun s hs ↦ hm₀ s hs (η s) (deriv η s)
  have hvar_nonneg : ∀ ε : ℝ, |ε| ≤ 1 → 0 ≤ ∫ s in Ioc a b,
      (L (s, γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)) - L (s, γ s, deriv γ s)) := by
    intro ε hε; let γ_ε : ℝ → E := γ + fun t ↦ ε • (ψ t • e)
    have hderiv_ae : ∀ᵐ s ∂volume.restrict (Ioc a b),
        deriv γ_ε s = deriv γ s + ε • (deriv ψ s • e) := by
      have hae := hγ.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
      rw [uIcc_of_le hab.le] at hae
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
      exact ((hs (Ioc_subset_Icc_self hsIoc)).hasDerivAt.add
        (((hψ.differentiable (by norm_num) s).hasDerivAt.smul_const e).const_smul ε)).deriv
    have hLε_int : IntegrableOn
        (fun s ↦ L (s, γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e))) (Ioc a b) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top (hLε_asm ε) B₁ (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hs
        rw [Real.norm_eq_abs]
        exact (hB₁ s (Ioc_subset_Icc_self hs) _ _ (hq_bound hε (Ioc_subset_Icc_self hs))
          (hv_bound hε (Ioc_subset_Icc_self hs) hvs)).1)
    have hLγ_ae : (fun s ↦ L (s, γ_ε s, deriv γ_ε s)) =ᵐ[volume.restrict (Ioc a b)]
        fun s ↦ L (s, γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)) := by
      filter_upwards [hderiv_ae] with s hs; simp [γ_ε, hs]
    have hact : (∫ s in a..b, L (s, γ s, deriv γ s)) ≤
        ∫ s in a..b, L (s, γ_ε s, deriv γ_ε s) :=
      hmin.symm ▸ csInf_le hbdd ⟨γ_ε,
        ⟨hγ.1.add (hψ_ac.const_smul ε), by simp [γ_ε, hψ_out a (by simp), hγ.2.1],
          by simp [γ_ε, hψ_out b (by simp), hγ.2.2.1],
          ⟨hLε_int.congr_fun_ae hLγ_ae.symm, by simp [Ioc_eq_empty_of_le hab.le]⟩⟩, rfl⟩
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le] at hact
    rw [integral_sub hLε_int hγ.2.2.2.1, ← integral_congr_ae hLγ_ae]; exact sub_nonneg.mpr hact
  refine eq_zero_of_tendsto_inv_mul_nonneg_reg' (δ := 1) zero_lt_one hvar_nonneg
    fun seq hseq_le hseq_ne hseq_lim ↦ ?_
  simp_rw [← integral_const_mul]; set K := B₁ * (M_tot * ‖e‖)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun n ↦
    aestronglyMeasurable_const.mul ((hLε_asm (seq n)).sub
      (hL.contDiff.continuous.comp_aestronglyMeasurable
        (continuous_id.aestronglyMeasurable.prodMk (hγ_m.prodMk hv_asm)))))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
  · filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hs
    have hsIcc := Ioc_subset_Icc_self hs
    let h : ℝ → ℝ := fun r ↦ L (s, γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
    have hhd : ∀ r : ℝ, HasDerivAt h (fderiv ℝ L
        (s, γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
        ((0 : ℝ), ψ s • e, deriv ψ s • e)) r := fun r ↦
      (hL.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r (by
        simpa only [one_smul] using
          ((hasDerivAt_const r s).prodMk
            ((((hasDerivAt_id' r).smul_const (ψ s • e)).const_add (γ s)).prodMk
              (((hasDerivAt_id' r).smul_const (deriv ψ s • e)).const_add (deriv γ s)))))
    have hmvt : ‖h (seq n) - h 0‖ ≤ K * ‖seq n - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-1 : ℝ) 1)
        (fun r _ ↦ (hhd r).hasDerivWithinAt) (fun r hr ↦ by
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            (hB₁ s hsIcc _ _ (hq_bound (abs_le.mpr hr) hsIcc)
              (hv_bound (abs_le.mpr hr) hsIcc hvs)).2.1 ?_ (norm_nonneg _) hB₁_nn)
          rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_smul, norm_smul]
          exact max_le (by positivity) (max_le
            (mul_le_mul_of_nonneg_right (((hMψ s hsIcc).trans (le_max_left _ _)).trans
              (le_add_of_nonneg_right (le_max_right _ _))) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (((hMψ' s hsIcc).trans (le_max_left _ _)).trans
              (le_add_of_nonneg_left (le_max_right _ _))) (norm_nonneg _))))
        (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ (abs_le.mp (hseq_le n))
    rw [show (seq n)⁻¹ * (h (seq n) - L (s, γ s, deriv γ s)) =
        (seq n)⁻¹ * (h (seq n) - h 0) by simp [h],
      norm_mul, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr (hseq_ne n))]
    simpa only [sub_zero, Real.norm_eq_abs] using hmvt
  · filter_upwards with s
    let h : ℝ → ℝ := fun r ↦ L (s, γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
    have hd0 : HasDerivAt h (ψ s * ⟪gradient (fun q ↦ L (s, q, deriv γ s)) (γ s), e⟫_ℝ +
        deriv ψ s * ⟪gradient (fun v ↦ L (s, γ s, v)) (deriv γ s), e⟫_ℝ) 0 := by
      have hL_d := (hL.contDiff.differentiable (by norm_num) (s, γ s, deriv γ s))
      have harg0 : HasDerivAt (fun r : ℝ ↦ (s, γ s + r • (ψ s • e), deriv γ s +
        r • (deriv ψ s • e))) ((0 : ℝ), ψ s • e, deriv ψ s • e) 0 := by
        simpa only [one_smul] using
          ((hasDerivAt_const (0 : ℝ) s).prodMk
            ((((hasDerivAt_id' (0 : ℝ)).smul_const (ψ s • e)).const_add (γ s)).prodMk
              (((hasDerivAt_id' (0 : ℝ)).smul_const (deriv ψ s • e)).const_add (deriv γ s))))
      have harg0' : HasDerivAt (fun r : ℝ ↦ (s, γ s + r • (ψ s • e), deriv γ s +
        r • (deriv ψ s • e))) ((0 : ℝ), ψ s • e, deriv ψ s • e) 0 := harg0
      have hL_d0 : HasFDerivAt L (fderiv ℝ L (s, γ s, deriv γ s))
          ((fun r : ℝ ↦ (s, γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))) 0) := by
        simpa only [zero_smul, add_zero] using hL_d.hasFDerivAt
      have h0 : HasDerivAt h (fderiv ℝ L (s, γ s, deriv γ s) ((0 : ℝ), ψ s • e, deriv ψ s • e))
          0 := hL_d0.comp_hasDerivAt (0 : ℝ) harg0'
      refine h0.congr_deriv ?_
      have hslice_v : fderiv ℝ L (s, γ s, deriv γ s) ((0 : ℝ), ψ s • e, deriv ψ s • e) =
          fderiv ℝ L (s, γ s, deriv γ s) ((0 : ℝ), ψ s • e, (0 : E)) +
          fderiv ℝ L (s, γ s, deriv γ s) ((0 : ℝ), (0 : E), deriv ψ s • e) := by
        rw [← map_add]; congr 1; ext <;> simp
      have hfx : fderiv ℝ L (s, γ s, deriv γ s) ((0 : ℝ), ψ s • e, (0 : E)) =
          ψ s * ⟪gradient (fun q ↦ L (s, q, deriv γ s)) (γ s), e⟫_ℝ := by
        let in2 : E →L[ℝ] ℝ × E × E :=
          (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
        have harg : HasFDerivAt (fun q ↦ (s, q, deriv γ s)) in2 (γ s) :=
          ((hasFDerivAt_const (𝕜 := ℝ) s (γ s)).prodMk
            ((hasFDerivAt_id (γ s)).prodMk
              (hasFDerivAt_const (𝕜 := ℝ) (deriv γ s) (γ s)))).congr_fderiv
              (ContinuousLinearMap.ext fun δ ↦ by simp [in2])
        have hsub : fderiv ℝ (fun q ↦ L (s, q, deriv γ s)) (γ s) =
            (fderiv ℝ L (s, γ s, deriv γ s)).comp in2 :=
          (hL_d.hasFDerivAt.comp (γ s) harg).fderiv
        have heqv : ((0 : ℝ), ψ s • e, (0 : E)) = in2 (ψ s • e) := by simp [in2]
        rw [heqv, ← ContinuousLinearMap.comp_apply, ← hsub, inner_gradient_left, map_smul,
          smul_eq_mul]
      have hfv : fderiv ℝ L (s, γ s, deriv γ s) ((0 : ℝ), (0 : E), deriv ψ s • e) =
          deriv ψ s * ⟪gradient (fun v ↦ L (s, γ s, v)) (deriv γ s), e⟫_ℝ := by
        let in3 : E →L[ℝ] ℝ × E × E :=
          (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
        have harg : HasFDerivAt (fun v ↦ (s, γ s, v)) in3 (deriv γ s) :=
          ((hasFDerivAt_const (𝕜 := ℝ) s _).prodMk
            ((hasFDerivAt_const (𝕜 := ℝ) (γ s) _).prodMk (hasFDerivAt_id _))).congr_fderiv
              (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
        have hsub : fderiv ℝ (fun v ↦ L (s, γ s, v)) (deriv γ s) =
            (fderiv ℝ L (s, γ s, deriv γ s)).comp in3 :=
          (hL_d.hasFDerivAt.comp (deriv γ s) harg).fderiv
        have heqv : ((0 : ℝ), (0 : E), deriv ψ s • e) = in3 (deriv ψ s • e) := by simp [in3]
        rw [heqv, ← ContinuousLinearMap.comp_apply, ← hsub, inner_gradient_left, map_smul,
          smul_eq_mul]
      rw [hslice_v, hfx, hfv]
    exact ((hasDerivAt_iff_tendsto_slope.mp hd0).comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
      Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (hseq_ne n)⟩)).congr fun n ↦ by
        simp [h, Function.comp_apply, slope_def_field, div_eq_inv_mul]

private lemma exists_const_nonaut_gradV_eq_add_integral {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} {γ : ℝ → E}
    (hγ : IsNonautonomousActionCurve L a b x y γ)
    (hmin : (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y)
    {Rx V : ℝ} (hRx : ∀ t ∈ Icc a b, ‖γ t‖ ≤ Rx)
    (hv_ae : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖deriv γ s‖ ≤ V) :
    IntervalIntegrable (fun s ↦ gradient (fun q ↦ L (s, q, deriv γ s)) (γ s)) volume a b ∧
      ∃ p₀ : E, ∀ᵐ t ∂volume.restrict (Ioo a b),
        gradient (fun v ↦ L (t, γ t, v)) (deriv γ t) = p₀ +
          ∫ s in a..t, gradient (fun q ↦ L (s, q, deriv γ s)) (γ s) := by
  have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
  have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc a b)) :=
    (hγ.1.continuousOn.mono
      (by rw [uIcc_of_le hab.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hv_ae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖deriv γ s‖ ≤ V := by
    rwa [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  obtain ⟨B₀, _, hB₀⟩ := hL.exists_c2_bounds_on_closedBall Rx V
  let in2 : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  let in3 : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  let Gx : ℝ × E × E → E := fun z ↦ gradient (fun q ↦ L (z.1, q, z.2.2)) z.2.1
  let Gv : ℝ × E × E → E := fun z ↦ gradient (fun v ↦ L (z.1, z.2.1, v)) z.2.2
  have hGx_c : Continuous Gx := continuous_gradX' hL.contDiff
  have hGv_c : Continuous Gv := (contDiff_gradV' hL.contDiff).continuous
  have hin2 : ‖in2‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun δ ↦ by simp [in2, Prod.norm_def]
  have hin3 : ‖in3‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun δ ↦ by simp [in3, Prod.norm_def]
  have hGx_int : IntegrableOn (fun s ↦ Gx (s, γ s, deriv γ s)) (Ioc a b) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hGx_c.comp_aestronglyMeasurable
        (continuous_id.aestronglyMeasurable.prodMk (hγ_m.prodMk hv_asm))) B₀
      (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
        have hfd : Gx (s, γ s, deriv γ s) =
            (toDual ℝ E).symm (((compL ℝ E (ℝ × E × E) ℝ).flip in2)
              (fderiv ℝ L (s, γ s, deriv γ s))) := by
          change (toDual ℝ E).symm (fderiv ℝ (fun q' ↦ L (s, q', deriv γ s)) (γ s)) = _
          have harg : HasFDerivAt (fun q' : E ↦ (s, q', deriv γ s)) in2 (γ s) :=
            ((hasFDerivAt_const (𝕜 := ℝ) s (γ s)).prodMk
              ((hasFDerivAt_id (γ s)).prodMk (hasFDerivAt_const (𝕜 :=
                ℝ) (deriv γ s) (γ s)))).congr_fderiv
                (ContinuousLinearMap.ext fun δ ↦ by simp [in2])
          have hcomp := (hL.contDiff.differentiable (by norm_num) (s, γ s,
            deriv γ s)).hasFDerivAt.comp (γ s) harg
          rw [show fderiv ℝ (fun q' : E ↦ L (s, q', deriv γ s)) (γ s) =
              fderiv ℝ (L ∘ fun q' : E ↦ (s, q', deriv γ s)) (γ s) from rfl, hcomp.fderiv]; rfl
        rw [hfd, LinearIsometryEquiv.norm_map]
        exact ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hin2 (norm_nonneg _))).trans
          (by rw [mul_one]; exact (hB₀ s (Ioc_subset_Icc_self hsIoc) _ _
            (hRx s (Ioc_subset_Icc_self hsIoc)) hs).2.1))
  have hGv_int : IntegrableOn (fun s ↦ Gv (s, γ s, deriv γ s)) (Ioc a b) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hGv_c.comp_aestronglyMeasurable
        (continuous_id.aestronglyMeasurable.prodMk (hγ_m.prodMk hv_asm))) B₀
      (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
        have hfd : Gv (s, γ s, deriv γ s) =
            (toDual ℝ E).symm (((compL ℝ E (ℝ × E × E) ℝ).flip in3)
              (fderiv ℝ L (s, γ s, deriv γ s))) := by
          change (toDual ℝ E).symm (fderiv ℝ (fun v' ↦ L (s, γ s, v')) (deriv γ s)) = _
          have harg : HasFDerivAt (fun v' : E ↦ (s, γ s, v')) in3 (deriv γ s) :=
            ((hasFDerivAt_const (𝕜 := ℝ) s _).prodMk
              ((hasFDerivAt_const (𝕜 := ℝ) (γ s) _).prodMk (hasFDerivAt_id _))).congr_fderiv
                (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
          have hcomp := (hL.contDiff.differentiable (by norm_num) (s, γ s,
            deriv γ s)).hasFDerivAt.comp (deriv γ s) harg
          rw [show fderiv ℝ (fun v' : E ↦ L (s, γ s, v')) (deriv γ s) =
              fderiv ℝ (L ∘ fun v' : E ↦ (s, γ s, v')) (deriv γ s) from rfl, hcomp.fderiv]; rfl
        rw [hfd, LinearIsometryEquiv.norm_map]
        exact ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hin3 (norm_nonneg _))).trans
          (by rw [mul_one]; exact (hB₀ s (Ioc_subset_Icc_self hsIoc) _ _
            (hRx s (Ioc_subset_Icc_self hsIoc)) hs).2.1))
  have hGx_ii : IntervalIntegrable (fun s ↦ Gx (s, γ s, deriv γ s)) volume a b :=
    ⟨hGx_int, by simp [Ioc_eq_empty_of_le hab.le]⟩
  set F : ℝ → E := fun t ↦ ∫ s in a..t, Gx (s, γ s, deriv γ s)
  have hF_ac : AbsolutelyContinuousOnInterval F a b :=
    hGx_ii.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
  have hF_cont : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hF_ac.continuousOn
  have hF_int : IntegrableOn F (Ioc a b) volume :=
    hF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_loc : LocallyIntegrableOn (fun s ↦ Gv (s, γ s, deriv γ s) - F s) (Ioo a b) :=
    ((hGv_int.sub hF_int).mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  obtain ⟨p₀, hp₀⟩ :=
    hF_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψ_supp ↦ by
    have hψ_out : ∀ s, s ∉ Ioo a b → ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp h)
    have hψ'_out : ∀ s, s ∉ Ioo a b → deriv ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp (tsupport_deriv_subset h))
    have hψ_c : Continuous ψ := hψ.continuous
    have hψ'_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hpair_int : Integrable (fun t ↦ deriv ψ t • (Gv (t, γ t, deriv γ t) - F t)) volume := by
      have h1 := (((hGv_int.sub hF_int).congr_set_ae
        MeasureTheory.Ioc_ae_eq_Icc.symm).continuousOn_smul
        hψ'_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
      refine ((integrable_indicator_iff measurableSet_Ioc).mpr h1).congr
        (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc a b
      · simp [ht]
      · simp [ht, hψ'_out t fun h ↦ ht (Ioo_subset_Ioc_self h)]
    refine ext_inner_right ℝ fun e ↦ ?_; rw [inner_zero_left]
    have hweak_zero := nonaut_first_variation_eq_zero hL hab hγ hmin hRx hv_ae_Ioc hψ hψ_supp e
    have hFe_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪F t, e⟫_ℝ) a b :=
      ((InnerProductSpace.toDual ℝ E e).lipschitzWith.comp_absolutelyContinuousOnInterval
        hF_ac).congr (fun t _ ↦ by simp [real_inner_comm])
    have hGxe_int : IntegrableOn (fun s ↦ ⟪Gx (s, γ s, deriv γ s), e⟫_ℝ) (Ioc a b) volume :=
      ((InnerProductSpace.toDual ℝ E e).integrable_comp hGx_int).congr
        (Eventually.of_forall fun s ↦ by simp [real_inner_comm])
    have hFe_deriv : ∀ᵐ t, t ∈ uIoc a b →
        HasDerivAt (fun s ↦ ⟪F s, e⟫_ℝ) ⟪Gx (t, γ t, deriv γ t), e⟫_ℝ t := by
      have hloc : LocallyIntegrable (Set.indicator (Ioc a b)
          fun s ↦ ⟪Gx (s, γ s, deriv γ s), e⟫_ℝ) volume :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr hGxe_int).locallyIntegrable
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc,
        show ∀ᵐ t ∂volume, t ≠ b by simp [ae_iff]] with t ht hne hmem
      rw [uIoc_of_le hab.le] at hmem; have ht_Ioo : t ∈ Ioo a b := ⟨hmem.1, hmem.2.lt_of_ne hne⟩
      have hhd := ht a; rw [Set.indicator_of_mem hmem] at hhd
      refine hhd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hcomm := (InnerProductSpace.toDual ℝ E e).intervalIntegral_comp_comm
        (hGx_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hs)))
      rw [intervalIntegral.integral_of_le hs.1.le, setIntegral_congr_fun measurableSet_Ioc
          (fun r hr ↦ Set.indicator_of_mem (Ioc_subset_Ioc_right hs.2.le hr) _),
        ← intervalIntegral.integral_of_le hs.1.le]
      simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm e] using hcomm.symm
    have hψ_real_ac : AbsolutelyContinuousOnInterval ψ a b :=
      hψ_c.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt)
        (hψ'_c.intervalIntegrable a b)
    have hibp := hψ_real_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hFe_ac
      (Eventually.of_forall fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt) hFe_deriv
    rw [hψ_out b (by simp), hψ_out a (by simp), zero_mul, zero_mul, sub_zero, zero_sub,
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le] at hibp
    have hterm1 : IntegrableOn (fun s ↦ ψ s * ⟪Gx (s, γ s, deriv γ s), e⟫_ℝ) (Ioc a b) volume :=
      ((hGxe_int.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm).continuousOn_mul
        hψ_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hGve_int : IntegrableOn (fun s ↦ ⟪Gv (s, γ s, deriv γ s), e⟫_ℝ) (Ioc a b) volume :=
      ((InnerProductSpace.toDual ℝ E e).integrable_comp hGv_int).congr
        (Eventually.of_forall fun s ↦ by simp [real_inner_comm])
    have hterm2 : IntegrableOn (fun s ↦ deriv ψ s * ⟪Gv (s, γ s, deriv γ s), e⟫_ℝ)
        (Ioc a b) volume :=
      ((hGve_int.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm).continuousOn_mul
        hψ'_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hFe_int : IntegrableOn (fun s ↦ deriv ψ s * ⟪F s, e⟫_ℝ) (Ioc a b) volume :=
      (hψ'_c.continuousOn.mul (hF_cont.inner continuousOn_const)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hIoc_zero : (∫ s in Ioc a b,
        deriv ψ s * ⟪Gv (s, γ s, deriv γ s) - F s, e⟫_ℝ) = 0 := by
      rw [integral_add hterm1 hterm2] at hweak_zero
      rw [show (fun s ↦ deriv ψ s * ⟪Gv (s, γ s, deriv γ s) - F s, e⟫_ℝ) =
          fun s ↦ deriv ψ s * ⟪Gv (s, γ s, deriv γ s), e⟫_ℝ - deriv ψ s * ⟪F s, e⟫_ℝ
        from funext fun s ↦ by rw [inner_sub_left, mul_sub], integral_sub hterm2 hFe_int]
      linarith
    have hcomm := (InnerProductSpace.toDual ℝ E e).integral_comp_comm hpair_int
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ E e)
      (∫ t, deriv ψ t • (Gv (t, γ t, deriv γ t) - F t)) = 0
    rw [← hcomm, show (fun t ↦ (InnerProductSpace.toDual ℝ E e)
        (deriv ψ t • (Gv (t, γ t, deriv γ t) - F t))) =
        fun t ↦ deriv ψ t * ⟪Gv (t, γ t, deriv γ t) - F t, e⟫_ℝ from
      funext fun t ↦ by simp [real_inner_comm],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [hψ'_out t fun h ↦ ht (Ioo_subset_Ioc_self h)], hIoc_zero]
  refine ⟨hGx_ii, p₀, ?_⟩; filter_upwards [hp₀] with t ht; exact eq_add_of_sub_eq ht

private lemma forall_Icc_le_of_continuousOn_of_ae_Ioo_le' {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ C) :
    ∀ s ∈ Icc a b, f s ≤ C := by
  intro s hs; by_contra hlt; push Not at hlt
  obtain ⟨U, hU_open, hsU, hU_sub⟩ := mem_nhdsWithin.mp ((hf s hs).eventually (Ioi_mem_nhds hlt))
  have hV_open : IsOpen (U ∩ Ioo a b) := hU_open.inter isOpen_Ioo
  have hV_ne : (U ∩ Ioo a b).Nonempty :=
    mem_closure_iff.mp (by rw [closure_Ioo hab.ne]; exact hs) U hU_open hsU
  have hfalse : ∀ᵐ r ∂volume.restrict (U ∩ Ioo a b), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hae,
      (ae_restrict_iff' hV_open.measurableSet).mpr (Eventually.of_forall fun r hr ↦
        hU_sub ⟨hr.1, Ioo_subset_Icc_self hr.2⟩)] with r h1 h2; linarith
  exact (hV_open.measure_pos volume hV_ne).ne' (by
    rw [← Measure.restrict_apply_univ]; simpa [ae_iff] using hfalse)

private lemma hasDerivWithinAt_of_eq_add_integral' {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f g : ℝ → F} {c : F} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (heq : ∀ t ∈ Icc a b, f t = c + ∫ s in a..t, g s) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  let g' : ℝ → F := g ∘ clamp
  have hclamp_id : ∀ s ∈ Icc a b, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hg'_cont : Continuous g' :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  intro t ht
  have hhd : HasDerivWithinAt (fun r ↦ c + ∫ s in a..r, g' s) (g' t) (Icc a b) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable a t)
      (hg'_cont.stronglyMeasurableAtFilter _ _) hg'_cont.continuousAt).const_add c).hasDerivWithinAt
  have hcongr : ∀ r ∈ Icc a b, c + ∫ s in a..r, g' s = f r := fun r hr ↦ by
    rw [heq r hr]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs; simp [g', hclamp_id s ⟨hs.1, hs.2.trans hr.2⟩]
  rw [show g' t = g t by simp [g', hclamp_id t ht]] at hhd
  exact hhd.congr (fun r hr ↦ (hcongr r hr).symm) (hcongr t ht).symm

private lemma nonaut_velocity_contDiffWithinAt_of_grad_eq
    {L : ℝ × E × E → ℝ} {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b)
    {x p v : ℝ → E}
    (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hp : ContDiffOn ℝ 1 p (Icc a b))
    (hv_cont : ContinuousOn v (Icc a b))
    (hgrad : ∀ t ∈ Icc a b, gradient (fun u ↦ L (t, x t, u)) (v t) = p t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    ContDiffWithinAt ℝ 1 v (Icc a b) t₀ := by
  let G : ℝ × E × E → E := fun z ↦ gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2
  let Φ : ℝ × E × E → ℝ × E × E := fun z ↦ (z.1, z.2.1, G z)
  have hG_cd : ContDiff ℝ 1 G := contDiff_gradV' hL.contDiff
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hG_cd)
  let v₀ : E := v t₀
  have hG_diff := hG_cd.differentiable one_ne_zero (t₀, x t₀, v₀)
  let A : (ℝ × E) →L[ℝ] E := fderiv ℝ (fun tx : ℝ × E ↦ G (tx.1, tx.2, v₀)) (t₀, x t₀)
  let B : E ≃L[ℝ] E :=
    Dynamics.fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber ht₀ (x t₀)) v₀
  let assoc : ((ℝ × E) × E) ≃L[ℝ] ℝ × E × E := ContinuousLinearEquiv.prodAssoc ℝ ℝ E E
  let e : (ℝ × E × E) ≃L[ℝ] (ℝ × E × E) :=
    assoc.symm.trans (((ContinuousLinearEquiv.refl ℝ (ℝ × E)).skewProd B A).trans assoc)
  have hΦ_fd : HasFDerivAt Φ (e : (ℝ × E × E) →L[ℝ] (ℝ × E × E)) (t₀, x t₀, v₀) := by
    let G' : (ℝ × E) × E → E := G ∘ assoc
    have hG'_eq : ∀ w : (ℝ × E) × E, G' w = G (w.1.1, w.1.2, w.2) := fun _ ↦ rfl
    have hG'_diff : DifferentiableAt ℝ G' ((t₀, x t₀), v₀) :=
      hG_diff.comp ((t₀, x t₀), v₀) (assoc : ((ℝ × E) × E) →L[ℝ] ℝ × E × E).differentiableAt
    have hfd_G : ∀ δ : ℝ × E × E,
        fderiv ℝ G (t₀, x t₀, v₀) δ = A (δ.1, δ.2.1) + B δ.2.2 := fun δ ↦ by
      have hsl := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
        hG'_diff ((δ.1, δ.2.1), δ.2.2)
      have hcomp := (hG_diff.hasFDerivAt.comp ((t₀, x t₀), v₀)
        (assoc : ((ℝ × E) × E) →L[ℝ] ℝ × E × E).hasFDerivAt).fderiv
      change fderiv ℝ G' ((t₀, x t₀), v₀) =
        (fderiv ℝ G (t₀, x t₀, v₀)).comp (assoc : ((ℝ × E) × E) →L[ℝ] ℝ × E × E) at hcomp
      have hev := congrArg (fun f : ((ℝ × E) × E) →L[ℝ] E ↦ f ((δ.1, δ.2.1), δ.2.2)) hcomp
      rw [ContinuousLinearMap.comp_apply] at hev
      change fderiv ℝ G' ((t₀, x t₀), v₀) ((δ.1, δ.2.1), δ.2.2) =
        fderiv ℝ G (t₀, x t₀, v₀) δ at hev
      rw [← hev, hsl]; rfl
    refine (hasFDerivAt_fst.prodMk
      ((hasFDerivAt_fst.comp (t₀, x t₀, v₀) hasFDerivAt_snd).prodMk
        hG_diff.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    ext
    · rfl
    · rfl
    · dsimp only [e, assoc, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodAssoc_symm_apply,
        ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.coe_id', ContinuousLinearEquiv.prodAssoc_apply, id_eq]
      rw [hfd_G δ, add_comm]; rfl
  have hΦ_at_cd : ContDiffAt ℝ 1 Φ (t₀, x t₀, v₀) := hΦ_cd.contDiffAt
  have hΦ_strict := hΦ_at_cd.hasStrictFDerivAt hΦ_fd one_ne_zero
  let Φ_inv := hΦ_at_cd.localInverse hΦ_fd one_ne_zero
  have hΦ_inv_cd : ContDiffAt ℝ 1 Φ_inv (Φ (t₀, x t₀, v₀)) :=
    hΦ_at_cd.to_localInverse hΦ_fd one_ne_zero
  have hΦ_eq_inv : Φ_inv = hΦ_strict.localInverse Φ e (t₀, x t₀, v₀) := rfl
  have hΦ_at : Φ (t₀, x t₀, v₀) = (t₀, x t₀, p t₀) := by
    simp [Φ, G, v₀, hgrad t₀ ht₀]
  have hcurve_cont : ContinuousWithinAt (fun t ↦ (t, x t, v t)) (Icc a b) t₀ :=
    continuousWithinAt_id.prodMk ((hx.continuousOn.continuousWithinAt ht₀).prodMk
      (hv_cont.continuousWithinAt ht₀))
  have hleft_inv := hcurve_cont.tendsto.eventually hΦ_strict.eventually_left_inverse
  have hcomp_eq : (fun t ↦ (Φ_inv (t, x t, p t)).2.2) =ᶠ[𝓝[Icc a b] t₀] v := by
    filter_upwards [hleft_inv, self_mem_nhdsWithin] with t ht_inv ht_mem
    have hΦt : Φ (t, x t, v t) = (t, x t, p t) := by simp [Φ, G, hgrad t ht_mem]
    rw [← hΦt, hΦ_eq_inv, ht_inv]
  have hrhs_cd : ContDiffWithinAt ℝ 1 (fun t ↦ (Φ_inv (t, x t, p t)).2.2) (Icc a b) t₀ := by
    have htxp : ContDiffWithinAt ℝ 1 (fun t ↦ (t, x t, p t)) (Icc a b) t₀ :=
      contDiff_id.contDiffWithinAt.prodMk
        ((hx.contDiffWithinAt ht₀).prodMk (hp.contDiffWithinAt ht₀))
    have hg : ContDiffAt ℝ 1 (fun z : ℝ × E × E ↦ (Φ_inv z).2.2) (t₀, x t₀, p t₀) :=
      (contDiff_snd.comp (contDiff_snd (E := ℝ) (F := E × E))).contDiffAt.comp _
        (hΦ_at ▸ hΦ_inv_cd)
    have heq_comp : (fun t ↦ (Φ_inv (t, x t, p t)).2.2) =
        (fun z : ℝ × E × E ↦ (Φ_inv z).2.2) ∘ fun t ↦ (t, x t, p t) := rfl
    rw [heq_comp]
    exact hg.comp_contDiffWithinAt t₀ htxp
  exact hrhs_cd.congr_of_eventuallyEq hcomp_eq.symm (by
    rw [← hΦ_at, hΦ_eq_inv]
    exact congrArg (fun w : ℝ × E × E ↦ w.2.2)
      (hΦ_strict.localInverse_apply_image).symm)

private lemma nonaut_c2_and_eulerLagrange_of_isMinimizer {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} {γ : ℝ → E}
    (hγ : IsNonautonomousActionCurve L a b x y γ)
    (hmin : (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y) :
    ContDiffOn ℝ 2 γ (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ gradient (fun v ↦ L (s, γ s, v)) (derivWithin γ (Icc a b) s))
          (gradient (fun q ↦ L (t, q, derivWithin γ (Icc a b) t)) (γ t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun s ↦ gradient (fun v ↦ L (s, γ s, v)) (deriv γ s))
          (gradient (fun q ↦ L (t, q, deriv γ t)) (γ t)) t) ∧
      (∃ E_val : ℝ, ∀ t ∈ Icc a b,
        ⟪gradient (fun v ↦ L (t, γ t, v)) (derivWithin γ (Icc a b) t),
            derivWithin γ (Icc a b) t⟫_ℝ -
          L (t, γ t, derivWithin γ (Icc a b) t) +
          (∫ s in a..t, deriv (fun τ ↦ L (τ, γ s, derivWithin γ (Icc a b) s)) s) = E_val) := by
  obtain ⟨Rx, _, hRx⟩ := exists_norm_bound_on_Icc_reg' hab hγ.1
  obtain ⟨hdt_ii, c, hc_ae⟩ := hL.exists_ae_energy_eq_add_integral hab hγ hmin
  let J : ℝ → ℝ := fun s ↦ ∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, deriv γ r)) r
  have hJ_cont : ContinuousOn J (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      (hdt_ii.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)).continuousOn
  obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont
  have hM_J : ∀ t ∈ Icc a b, |J t| ≤ max MJ 0 := fun t ht ↦ (hMJ t ht).trans (le_max_left _ _)
  obtain ⟨B₁, _, hB₁⟩ := hL.exists_c2_bounds_on_closedBall Rx 1
  have hH_lb : ∀ t ∈ Icc a b, ∀ q p : E, ‖q‖ ≤ Rx →
      ‖p‖ - B₁ ≤ nonautonomousHamiltonian L t q p := fun t ht q p hq ↦ by
    by_cases hp : p = 0
    · subst hp
      have h1 := Dynamics.inner_le_add_fenchelDual
        (hL.isLocallyUniformlyConvex_fiber ht q) (hL.isSuperlinear_fiber ht q) (0 : E) 0
      change ⟪(0 : E), (0 : E)⟫_ℝ ≤ L (t, q, 0) + nonautonomousHamiltonian L t q 0 at h1
      rw [inner_zero_left] at h1; rw [norm_zero]
      linarith [(le_abs_self _).trans (hB₁ t ht q 0 hq (by simp)).1]
    · set u : E := (‖p‖⁻¹) • p
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
      have h1 := Dynamics.inner_le_add_fenchelDual
        (hL.isLocallyUniformlyConvex_fiber ht q) (hL.isSuperlinear_fiber ht q) u p
      change ⟪u, p⟫_ℝ ≤ L (t, q, u) + nonautonomousHamiltonian L t q p at h1
      have hin : ⟪u, p⟫_ℝ = ‖p‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul]
      rw [hin] at h1
      linarith [(le_abs_self _).trans (hB₁ t ht q u hq hu).1]
  set P_max : ℝ := |c| + max MJ 0 + B₁
  have hp_ae : ∀ᵐ s ∂volume.restrict (Ioo a b),
      ‖gradient (fun v ↦ L (s, γ s, v)) (deriv γ s)‖ ≤ P_max := by
    filter_upwards [hc_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hsIcc := Ioo_subset_Icc_self hsIoo
    have hH_eq : nonautonomousHamiltonian L s (γ s)
        (gradient (fun v ↦ L (s, γ s, v)) (deriv γ s)) =
        ⟪gradient (fun v ↦ L (s, γ s, v)) (deriv γ s), deriv γ s⟫_ℝ -
          L (s, γ s, deriv γ s) := by
      rw [nonautonomousHamiltonian_apply,
        Dynamics.fenchelDual_eq_of_gradient_eq
          (hL.isLocallyUniformlyConvex_fiber hsIcc (γ s)) rfl,
        real_inner_comm]
    have hlb := hH_lb s hsIcc (γ s) (gradient (fun v ↦ L (s, γ s, v)) (deriv γ s)) (hRx s hsIcc)
    have hJs := hM_J s hsIcc
    linarith [le_abs_self c, neg_abs_le (J s)]
  obtain ⟨B₀, _, hB₀⟩ := hL.exists_c2_bounds_on_closedBall Rx 0
  obtain ⟨C₁, hC₁⟩ := hL.exists_linear_lower_bound (P_max + 1)
  set V_max : ℝ := max (C₁ + B₀ + 1) 1
  have hv_ae : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖deriv γ s‖ ≤ V_max := by
    filter_upwards [hp_ae, ae_restrict_mem measurableSet_Ioo] with s hps hsIoo
    have hsIcc := Ioo_subset_Icc_self hsIoo
    set u := deriv γ s; set p := gradient (fun v ↦ L (s, γ s, v)) u
    have h1 : ⟪u, p⟫_ℝ - L (s, γ s, u) = nonautonomousHamiltonian L s (γ s) p :=
      (Dynamics.fenchelDual_eq_of_gradient_eq
        (hL.isLocallyUniformlyConvex_fiber hsIcc (γ s)) rfl).symm
    have h2 : -L (s, γ s, 0) ≤ nonautonomousHamiltonian L s (γ s) p := by
      have hle := Dynamics.inner_le_add_fenchelDual
        (hL.isLocallyUniformlyConvex_fiber hsIcc (γ s)) (hL.isSuperlinear_fiber hsIcc (γ s)) 0 p
      change ⟪(0 : E), p⟫_ℝ ≤ L (s, γ s, 0) + nonautonomousHamiltonian L s (γ s) p at hle
      rw [inner_zero_left] at hle; linarith
    have hin : ⟪u, p⟫_ℝ ≤ P_max * ‖u‖ :=
      (real_inner_le_norm u p).trans
        ((mul_le_mul_of_nonneg_left hps (norm_nonneg u)).trans_eq (mul_comm ‖u‖ P_max))
    have hlow := hC₁ s hsIcc (γ s) u
    have hL0 := (abs_le.mp (hB₀ s hsIcc (γ s) 0 (hRx s hsIcc) (by simp)).1).2
    have hu_le : ‖u‖ ≤ C₁ + B₀ := by linarith
    exact hu_le.trans ((by linarith : C₁ + B₀ ≤ C₁ + B₀ + 1).trans (le_max_left _ _))
  obtain ⟨hGx_ii, p₀, hp₀_ae⟩ :=
    exists_const_nonaut_gradV_eq_add_integral hL hab hγ hmin hRx hv_ae
  let Gx : ℝ × E × E → E := fun z ↦ gradient (fun q ↦ L (z.1, q, z.2.2)) z.2.1
  have hGx_c : Continuous Gx := continuous_gradX' hL.contDiff
  let p : ℝ → E := fun t ↦ p₀ + ∫ s in a..t, Gx (s, γ s, deriv γ s)
  let v : ℝ → E := fun t ↦ nonautonomousLegendreMomentum L t (γ t) (p t)
  have hγ_cont : ContinuousOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hγ.1.continuousOn
  have hp_cont : ContinuousOn p (Icc a b) :=
    continuousOn_const.add (by simpa only [uIcc_of_le hab.le] using
      (hGx_ii.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)).continuousOn)
  have hv_cont : ContinuousOn v (Icc a b) :=
    (continuousOn_nonautonomousLegendreMomentum hL).comp
      (continuousOn_id.prodMk (hγ_cont.prodMk hp_cont))
      fun t ht ↦ ⟨ht, trivial⟩
  have hv_eq_Ioc : ∀ᵐ s ∂volume.restrict (Ioc a b), deriv γ s = v s := by
    rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    filter_upwards [hp₀_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    dsimp only [v, p]; rw [← hs, nonautonomousLegendreMomentum_apply]
    exact (Dynamics.legendreInv_gradient
      (hL.isLocallyUniformlyConvex_fiber (Ioo_subset_Icc_self hsIoo) (γ s)) (deriv γ s)).symm
  have hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t :=
    hasDerivWithinAt_of_eq_add_integral' hab hv_cont fun t ht ↦ by
      have hsub := (hγ.1.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
        ).integral_deriv_eq_sub_of_finiteDimensional
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv_eq_Ioc),
        ← intervalIntegral.integral_of_le ht.1, hγ.2.1] at hsub
      exact eq_add_of_sub_eq' hsub.symm
  have hγ_dw : ∀ t ∈ Icc a b, derivWithin γ (Icc a b) t = v t := fun t ht ↦
    (hγ_deriv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hγ_cd1 : ContDiffOn ℝ 1 γ (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun t ht ↦ (hγ_deriv t ht).differentiableWithinAt, hv_cont.congr hγ_dw⟩
  have hGx_v_cont : ContinuousOn (fun s ↦ Gx (s, γ s, v s)) (Icc a b) :=
    hGx_c.comp_continuousOn (continuousOn_id.prodMk (hγ_cont.prodMk hv_cont))
  have hp_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt p (Gx (t, γ t, v t)) (Icc a b) t :=
    hasDerivWithinAt_of_eq_add_integral' hab hGx_v_cont fun t ht ↦ by
      dsimp only [p]; congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv_eq_Ioc]
          with s hs; rw [hs])
  have hp_cd1 : ContDiffOn ℝ 1 p (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun t ht ↦ (hp_deriv t ht).differentiableWithinAt,
      hGx_v_cont.congr fun t ht ↦ (hp_deriv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩
  have hgrad_vp : ∀ t ∈ Icc a b, gradient (fun u ↦ L (t, γ t, u)) (v t) = p t := fun t ht ↦ by
    dsimp only [v]
    exact Dynamics.gradient_legendreInv (hL.isLocallyUniformlyConvex_fiber ht (γ t))
      (hL.isSuperlinear_fiber ht (γ t)) (p t)
  have hv_cd1 : ContDiffOn ℝ 1 v (Icc a b) := fun t ht ↦
    (nonaut_velocity_contDiffWithinAt_of_grad_eq hL hγ_cd1 hp_cd1 hv_cont hgrad_vp ht).mono
      subset_rfl
  have hγ_cd2 : ContDiffOn ℝ 2 γ (Icc a b) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun t ht ↦ (hγ_deriv t ht).differentiableWithinAt, by simp, hv_cd1.congr hγ_dw⟩
  have hEL_Icc : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ gradient (fun u ↦ L (s, γ s, u)) (derivWithin γ (Icc a b) s))
        (gradient (fun q ↦ L (t, q, derivWithin γ (Icc a b) t)) (γ t)) (Icc a b) t :=
    fun t ht ↦ by
      rw [hγ_dw t ht]
      exact (hp_deriv t ht).congr
        (fun s hs ↦ by rw [hγ_dw s hs]; exact hgrad_vp s hs)
        (by rw [hγ_dw t ht]; exact hgrad_vp t ht)
  have hEL_Ioo : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ gradient (fun u ↦ L (s, γ s, u)) (deriv γ s))
        (gradient (fun q ↦ L (t, q, deriv γ t)) (γ t)) t := fun t ht ↦ by
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hhd := (hEL_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
    rw [derivWithin_of_mem_nhds hnhds] at hhd
    refine hhd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  have hE_cons : ∃ E_val : ℝ, ∀ t ∈ Icc a b,
      ⟪gradient (fun v ↦ L (t, γ t, v)) (derivWithin γ (Icc a b) t),
          derivWithin γ (Icc a b) t⟫_ℝ -
        L (t, γ t, derivWithin γ (Icc a b) t) +
        (∫ s in a..t, deriv (fun τ ↦ L (τ, γ s, derivWithin γ (Icc a b) s)) s) = E_val := by
    refine ⟨c, fun t ht ↦ ?_⟩
    let E_lhs : ℝ → ℝ := fun t' ↦
      ⟪gradient (fun u ↦ L (t', γ t', u)) (v t'), v t'⟫_ℝ - L (t', γ t', v t') +
        ∫ s in a..t', deriv (fun τ ↦ L (τ, γ s, v s)) s
    have hdt_v_eq : ∀ s ∈ Icc a b,
        deriv (fun τ ↦ L (τ, γ s, v s)) s = fderiv ℝ L (s, γ s, v s) (1, (0 : E), (0 : E)) :=
      fun s _ ↦
        ((hL.contDiff.differentiable (by norm_num) (s, γ s, v s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk ((hasDerivAt_const s (γ s)).prodMk
            (hasDerivAt_const s (v s))))).deriv
    have hJ_v_cont : ContinuousOn (fun t' ↦ ∫ s in a..t', deriv (fun τ ↦ L (τ, γ s, v s)) s)
        (Icc a b) := by
      let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
      let g' : ℝ → ℝ := fun s ↦ deriv (fun τ ↦ L (τ, γ (clamp s), v (clamp s))) (clamp s)
      have hg'_c : Continuous g' := by
        have hclamp_c : Continuous clamp :=
          continuous_const.max (continuous_const.min continuous_id)
        have hclamp_mem : ∀ s, clamp s ∈ Icc a b := fun s ↦
          ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
        exact ((hL.contDiff.continuous_fderiv (by norm_num)).comp
          (hclamp_c.prodMk ((hγ_cont.comp_continuous hclamp_c hclamp_mem).prodMk
            (hv_cont.comp_continuous hclamp_c hclamp_mem))) |>.clm_apply
          continuous_const).congr fun s ↦ (hdt_v_eq (clamp s) (hclamp_mem s)).symm
      have hprim : ContinuousOn (fun t' ↦ ∫ s in a..t', g' s) (Icc a b) :=
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₁ b₁ ↦ hg'_c.intervalIntegrable a₁ b₁) a).continuousOn
      refine hprim.congr fun t' ht' ↦ ?_
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht'.1] at hs
      have hsIcc : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht'.2⟩
      have hcs : clamp s = s := by simp [clamp, min_eq_right hsIcc.2, max_eq_right hsIcc.1]
      dsimp only [g']; rw [hcs]
    have hE_lhs_cont : ContinuousOn E_lhs (Icc a b) :=
      (((hp_cont.inner hv_cont).sub (hL.contDiff.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hγ_cont.prodMk hv_cont)))).add hJ_v_cont).congr
        fun t' ht' ↦ by
          dsimp only [E_lhs, Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq]
          rw [← hgrad_vp t' ht']
    have hE_lhs_ae : ∀ᵐ s ∂volume.restrict (Ioo a b), E_lhs s = c := by
      filter_upwards [hc_ae, ae_restrict_mem measurableSet_Ioo] with s hcs hsIoo
      have hJ_s : (∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, v r)) r) =
          ∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, deriv γ r)) r := by
        rw [intervalIntegral.integral_of_le hsIoo.1.le, intervalIntegral.integral_of_le hsIoo.1.le]
        exact integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Ioc_right hsIoo.2.le) hv_eq_Ioc] with r hr; rw [hr])
      have hvs : deriv γ s = v s :=
        ((hγ_deriv s (Ioo_subset_Icc_self hsIoo)).hasDerivAt
          (Icc_mem_nhds hsIoo.1 hsIoo.2)).deriv
      dsimp only [E_lhs]; rw [← hvs, hJ_s]; exact hcs
    have hle := forall_Icc_le_of_continuousOn_of_ae_Ioo_le' (C := c) hab hE_lhs_cont
      (by filter_upwards [hE_lhs_ae] with s hs; exact hs.le) t ht
    have hge := forall_Icc_le_of_continuousOn_of_ae_Ioo_le' (C := -c) hab hE_lhs_cont.neg
      (by filter_upwards [hE_lhs_ae] with s hs; change -E_lhs s ≤ -c; linarith) t ht
    have heq_J : (∫ s in a..t, deriv (fun τ ↦ L (τ, γ s, derivWithin γ (Icc a b) s)) s) =
        ∫ s in a..t, deriv (fun τ ↦ L (τ, γ s, v s)) s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [hγ_dw s ⟨hs.1, hs.2.trans ht.2⟩]
    dsimp only [E_lhs, Pi.neg_apply, Function.comp_apply] at hle hge
    rw [hγ_dw t ht, heq_J]; linarith
  exact ⟨hγ_cd2, hEL_Icc, hEL_Ioo, hE_cons⟩

/-- **Nonautonomous Tonelli–Weierstrass `C²` regularity and Euler–Lagrange equations**:
every absolutely continuous minimizer `γ` of `IsNonautonomousTonelliOn L a b` on `[a, b]` (`a < b`)
is `C²` on `Icc a b` and satisfies the classical Euler–Lagrange equation
`d/ds (∇_v L(s, γ s, γ' s)) = ∇_x L(s, γ s, γ' s)` across `Icc a b` (and with two-sided
derivatives on `Ioo a b`), together with the nonautonomous energy growth identity. -/
theorem IsNonautonomousTonelliOn.contDiffOn_two_and_eulerLagrange_of_isMinimizer
    {L : ℝ × E × E → ℝ} {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b) (hab : a < b)
    {x y : E} {γ : ℝ → E} (hγ : IsNonautonomousActionCurve L a b x y γ)
    (hmin : (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y) :
    ContDiffOn ℝ 2 γ (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ gradient (fun v ↦ L (s, γ s, v)) (derivWithin γ (Icc a b) s))
          (gradient (fun q ↦ L (t, q, derivWithin γ (Icc a b) t)) (γ t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun s ↦ gradient (fun v ↦ L (s, γ s, v)) (deriv γ s))
          (gradient (fun q ↦ L (t, q, deriv γ t)) (γ t)) t) ∧
      (∃ E_val : ℝ, ∀ t ∈ Icc a b,
        ⟪gradient (fun v ↦ L (t, γ t, v)) (derivWithin γ (Icc a b) t),
            derivWithin γ (Icc a b) t⟫_ℝ -
          L (t, γ t, derivWithin γ (Icc a b) t) +
          (∫ s in a..t, deriv (fun τ ↦ L (τ, γ s, derivWithin γ (Icc a b) s)) s) = E_val) :=
  nonaut_c2_and_eulerLagrange_of_isMinimizer hL hab hγ hmin

/-- **Existence of `C²` Euler–Lagrange minimizers for global nonautonomous Tonelli Lagrangians**:
for any `L` satisfying `IsNonautonomousTonelliLagrangian L`, `a < b`, and `x, y : E`, there exists
a `C²` curve `γ` on `Icc a b` connecting `x` to `y` attaining `nonautonomousMinimalAction L a b x y`
and satisfying the classical Euler–Lagrange equation. -/
theorem IsNonautonomousTonelliLagrangian.exists_c2_minimizer
    {L : ℝ × E × E → ℝ} (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b)
    (x y : E) :
    ∃ γ : ℝ → E, IsNonautonomousActionCurve L a b x y γ ∧
      (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y ∧
      ContDiffOn ℝ 2 γ (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ gradient (fun v ↦ L (s, γ s, v)) (derivWithin γ (Icc a b) s))
          (gradient (fun q ↦ L (t, q, derivWithin γ (Icc a b) t)) (γ t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun s ↦ gradient (fun v ↦ L (s, γ s, v)) (deriv γ s))
          (gradient (fun q ↦ L (t, q, deriv γ t)) (γ t)) t) := by
  obtain ⟨γ, hγ, hmin⟩ := (hL.isNonautonomousTonelliOn a b).exists_minimizer hab x y
  obtain ⟨hcd2, hEL_Icc, hEL_Ioo, _⟩ :=
    (hL.isNonautonomousTonelliOn a b).contDiffOn_two_and_eulerLagrange_of_isMinimizer hab hγ hmin
  exact ⟨γ, hγ, hmin, hcd2, hEL_Icc, hEL_Ioo⟩

end NonautonomousRegularity

end Variational
