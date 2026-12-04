module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback

import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiLp
import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyTransformLp
import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowFactorize
import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowStraightening
import PaperLib.Analysis.CoronaCauchyBeltrami.TwbQuasisymmetry
import PaperLib.Analysis.CoronaCauchyBeltrami.TwbSobolev
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic

/-!
# Whitney-Ball $L^1$ Beltrami Wirtinger Derivative Estimate

This module proves the uniform Whitney-ball $L^1$ Wirtinger derivative bound
`Complex.exists_whitneyBall_integral_mul_planarWirtingerDeriv_le` for compactly supported
`k`-Beltrami solutions `ρ : ℂ ≃ₜ ℂ` satisfying a uniform Lipschitz bound from the real axis,
providing the key local derivative estimate used in the pure-proof under standard Lean axioms of
Semmes's
Beltrami–Cauchy jump representation theorem.

## Proof architecture

1. **Global $L^2$ and $L^1$ Beurling derivative estimates**
   (`Complex.integral_norm_mul_planarWirtingerDeriv_le_of_isCompactBeltramiSolution`):
   using the `L^p` Cauchy–Beurling representation (`exists_memLp_representation`)
   and the `L^p`-to-`L^2` Beurling coincidence (`beurlingLp_ae_eq_beurlingL2`), we deduce
   `∂_z w - 1 = B₂(∂_{\bar z} w)` a.e. in `L²(ℂ)`. Since `‖B₂‖ ≤ 1` and `∂_{\bar z} w = ν * ∂_z w`,
   we obtain `(1 - k) ‖∂_z w - 1‖₂ ≤ ‖ν‖₂` and, via Cauchy–Schwarz and `‖ν‖ ≤ k < 1`,
   `∫ ‖ν‖ * ‖∂_z w‖ ≤ (1 - k)⁻¹ * ∫ ‖ν‖`.
2. **Local conformal factorization on open sets**
   (`Complex.differentiableOn_comp_symm_of_ae_eqOn`):
   when two compact Beltrami solutions `ρ` and `w` share the same dilatation a.e. on an open set
   `U`, `StoilowFactorize.stoilow_base_case` applied to smooth approximations of `w` shows that
   `ρ ∘ w.symm` is complex-differentiable on `w '' U`, yielding the a.e. chain rule
   `∂_z ρ = (ρ ∘ w.symm)' ∘ w * ∂_z w` on `U`.
3. **Translated displacement bound and image ball lower bound**
   (`Complex.norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall_center`,
   `Complex.exists_ball_subset_image_of_tsupport_subset_closedBall`):
   translating a compact Beltrami solution `w` supported in `closedBall z_c (2 * r)` to the origin
   gives `‖w z - z‖ ≤ 6 * r` everywhere, hence `circleMin w z₁ (16 * r) ≥ 4 * r`. Iterating the
   midpoint quasisymmetry doubling inequality
   `circleMin w z₁ (2 * s) ≤ H * (H + 1) * circleMin w z₁ s`
   (from `circleMax_le_exp_mul_circleMin`) four times gives `circleMin w z₁ r ≥ c₀(k) * r` and
   hence `ball (w z₁) (c₀(k) * r) ⊆ w '' ball z₁ r ⊆ w '' ball z_c (2 * r)` for `z₁ ∈ ball z_c r`.
4. **Whitney-ball $L^1$ estimate**
   (`Complex.exists_whitneyBall_integral_mul_planarWirtingerDeriv_le`):
   applying Cauchy's derivative estimate to `ρ ∘ w.symm - ρ (z_c.re)` on `ball (w z₁) (c₀ * r / 2)`
   bounds `‖(ρ ∘ w.symm)' (w z₁)‖ ≤ 12 * c₂ / c₀` on `ball z_c r`; combining with Steps 1–2 yields
   the Whitney-ball $L^1$ bound with `C_W = (12 * c₂ / c₀) * (1 - k)⁻¹`.

## Main declarations

- `Complex.integral_norm_mul_planarWirtingerDeriv_le_of_isCompactBeltramiSolution`
- `Complex.differentiableOn_comp_symm_of_ae_eqOn`
- `Complex.norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall_center`
- `Complex.exists_ball_subset_image_of_tsupport_subset_closedBall`
- `Complex.exists_whitneyBall_integral_mul_planarWirtingerDeriv_le`
-/

public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Section 1: Global $L^2$ and $L^1$ Beurling derivative estimates -/

section GlobalBeurlingL1

/-- If `w` is a compactly supported `k`-Beltrami solution for `ν`, then `ν` is integrable and
square-integrable on `ℂ`, with `∫ ‖ν z‖ ^ 2 ≤ k * ∫ ‖ν z‖`. -/
private lemma memLp_two_and_integrable_of_isCompactBeltramiCoeff {k : ℝ} {ν : ℂ → ℂ}
    (hν : IsCompactBeltramiCoeff k ν) :
    MemLp ν 2 volume ∧ Integrable (fun z : ℂ ↦ ‖ν z‖) volume ∧
      ∫ z : ℂ, ‖ν z‖ ^ 2 ∂volume ≤ k * ∫ z : ℂ, ‖ν z‖ ∂volume := by
  have hk0 : 0 ≤ k := hν.isBeltramiCoeff.nonneg
  obtain ⟨R₀, hR₀⟩ := hν.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set B : Set ℂ := closedBall (0 : ℂ) R₀
  have hν_out : ∀ z ∉ B, ν z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hR₀ h)
  have hν_mem2 : MemLp ν 2 volume := by
    have hbd : MemLp (B.indicator fun _ : ℂ ↦ k) 2 volume :=
      memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet k
        (Or.inr measure_closedBall_lt_top.ne)
    refine hbd.mono' hν.aestronglyMeasurable ?_
    filter_upwards [hν.ae_norm_le] with z hz
    by_cases hzm : z ∈ B
    · simpa [hzm] using hz
    · simp [hzm, hν_out z hzm]
  have hν_int : Integrable (fun z : ℂ ↦ ‖ν z‖) volume := by
    have hbd : Integrable (B.indicator fun _ : ℂ ↦ k) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        isClosed_closedBall.measurableSet
    refine hbd.mono' hν.aestronglyMeasurable.norm ?_
    filter_upwards [hν.ae_norm_le] with z hz
    by_cases hzm : z ∈ B
    · simpa [hzm, Real.norm_of_nonneg (norm_nonneg _)] using hz
    · simp [hzm, hν_out z hzm]
  have hsq_int : Integrable (fun z : ℂ ↦ ‖ν z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hν.aestronglyMeasurable).mp hν_mem2
  have hsq_le : ∫ z : ℂ, ‖ν z‖ ^ 2 ∂volume ≤ k * ∫ z : ℂ, ‖ν z‖ ∂volume := by
    rw [← integral_const_mul]
    refine integral_mono_ae hsq_int (hν_int.const_mul k) ?_
    filter_upwards [hν.ae_norm_le] with z hz
    nlinarith [norm_nonneg (ν z)]
  exact ⟨hν_mem2, hν_int, hsq_le⟩

/-- **Global $L^1$ Beurling derivative bound**: for any compactly supported `k`-Beltrami solution
`w : ℂ ≃ₜ ℂ` with dilatation `ν`, `z ↦ ‖ν z‖ * ‖∂_z w z‖` is Lebesgue integrable on `ℂ` and
satisfies `∫ z, ‖ν z‖ * ‖∂_z w z‖ ≤ (1 - k)⁻¹ * ∫ z, ‖ν z‖`. -/
theorem integral_norm_mul_planarWirtingerDeriv_le_of_isCompactBeltramiSolution
    {k : ℝ} {ν : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} (hw : IsCompactBeltramiSolution k ν w) :
    Integrable (fun z : ℂ ↦ ‖ν z‖ * ‖planarWirtingerDeriv w z‖) volume ∧
      ∫ z : ℂ, ‖ν z‖ * ‖planarWirtingerDeriv w z‖ ∂volume ≤
        (1 - k)⁻¹ * ∫ z : ℂ, ‖ν z‖ ∂volume := by
  have hk0 : 0 ≤ k := hw.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
  have hk1 : k < 1 := hw.isCompactBeltramiCoeff.isBeltramiCoeff.lt_one
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  obtain ⟨hν_mem2, hν_int, hν_sq_le⟩ :=
    memLp_two_and_integrable_of_isCompactBeltramiCoeff hw.isCompactBeltramiCoeff
  -- Extract the `L^p` (`2 < p < 4`) Cauchy–Beurling representation of `w`.
  obtain ⟨p, hfact, hp1, hp_top, hp_gt2, _, _, hbar_Lp, _, _, _, hpart_fix⟩ :=
    hw.exists_memLp_representation
  obtain ⟨R₀, hR₀⟩ :=
    hw.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set B : Set ℂ := closedBall (0 : ℂ) R₀
  have hbar_out : ∀ z ∉ B, planarWirtingerDerivBar w z = 0 := fun z hz ↦ by
    have hz' : z ∉ tsupport ν := fun h ↦ hz (hR₀ h)
    exact planarWirtingerDerivBar_of_differentiableAt
      (hw.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport ν).isOpen_compl.mem_nhds hz'))
  -- Since `∂̄ w ∈ L^p(ℂ)` (`p > 2`) vanishes outside the compact ball `B`, `∂̄ w ∈ L²(ℂ)`.
  have hbar_L2 : MemLp (planarWirtingerDerivBar w) 2 volume := by
    have hfin : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hbar_B : MemLp (planarWirtingerDerivBar w) 2 (volume.restrict B) :=
      (hbar_Lp.restrict B).mono_exponent hp_gt2.le
    rw [← memLp_indicator_iff_restrict isClosed_closedBall.measurableSet.nullMeasurableSet]
      at hbar_B
    refine hbar_B.ae_eq (Eventually.of_forall fun z ↦ ?_)
    by_cases hzm : z ∈ B
    · exact indicator_of_mem hzm _
    · rw [indicator_of_notMem hzm, hbar_out z hzm]
  -- By `L^p`–`L²` Beurling coincidence, `u := ∂_z w - 1 = B₂(∂̄ w)` a.e. in `L²(ℂ)`.
  set u : ℂ → ℂ := fun z ↦ planarWirtingerDeriv w z - 1
  have hu_ae : u =ᵐ[volume]
      TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar w)) := by
    have hBeq := beurlingLp_ae_eq_beurlingL2 hp1 hp_top hbar_L2 hbar_Lp
    filter_upwards [hpart_fix, hBeq] with z h1 h2
    simp only [u, h1, add_sub_cancel_left]
    exact h2
  have hu_L2 : MemLp u 2 volume :=
    (Lp.memLp (TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar w)))).ae_eq hu_ae.symm
  -- Norm contraction in `L²`: `‖u‖₂ ≤ ‖∂̄ w‖₂ ≤ k * ‖u‖₂ + ‖ν‖₂`, so `‖u‖₂ ≤ (1 - k)⁻¹ * ‖ν‖₂`.
  have hu_le_bar : ‖hu_L2.toLp u‖ ≤ ‖hbar_L2.toLp (planarWirtingerDerivBar w)‖ := by
    have heq : hu_L2.toLp u =
        TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar w)) := by
      apply Lp.ext
      exact hu_L2.coeFn_toLp.trans hu_ae
    rw [heq]
    exact ((TauCeti.beurlingL2 ℂ).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) TauCeti.norm_beurlingL2_le)
  have hbar_le : ‖hbar_L2.toLp (planarWirtingerDerivBar w)‖ ≤
      k * ‖hu_L2.toLp u‖ + ‖hν_mem2.toLp ν‖ := by
    have hpt : ∀ᵐ z : ℂ ∂volume, ‖planarWirtingerDerivBar w z‖ ≤ k * ‖u z‖ + ‖ν z‖ := by
      filter_upwards [hw.ae_planarWirtingerDerivBar_eq,
        hw.isCompactBeltramiCoeff.ae_norm_le] with z hbel hzk
      have hdecomp : planarWirtingerDeriv w z = u z + 1 := by simp [u]
      rw [hbel, hdecomp, norm_mul]
      calc ‖ν z‖ * ‖u z + 1‖ ≤ ‖ν z‖ * (‖u z‖ + 1) := by
            gcongr; simpa using norm_add_le (u z) 1
        _ = ‖ν z‖ * ‖u z‖ + ‖ν z‖ := by ring
        _ ≤ k * ‖u z‖ + ‖ν z‖ := by gcongr
    have heLp : eLpNorm (planarWirtingerDerivBar w) 2 volume ≤
        ENNReal.ofReal k * eLpNorm u 2 volume + eLpNorm ν 2 volume := by
      have h1 : eLpNorm (planarWirtingerDerivBar w) 2 volume ≤
          eLpNorm ((fun z ↦ k * ‖u z‖) + (fun z ↦ ‖ν z‖)) 2 volume := by
        refine eLpNorm_mono_ae_real hbar_L2.aestronglyMeasurable ?_
        filter_upwards [hpt] with z hz
        simpa [Pi.add_apply] using hz
      have h2 := eLpNorm_add_le (μ := volume) (p := 2)
        (f := fun z ↦ k * ‖u z‖) (g := fun z ↦ ‖ν z‖) one_le_two
      have h3 : eLpNorm (fun z ↦ k * ‖u z‖) 2 volume =
          ENNReal.ofReal k * eLpNorm u 2 volume := by
        calc eLpNorm (fun z ↦ k * ‖u z‖) 2 volume
            = ‖k‖ₑ * eLpNorm (fun z ↦ ‖u z‖) 2 volume :=
              eLpNorm_const_smul k (fun z ↦ ‖u z‖) 2 volume
          _ = ENNReal.ofReal k * eLpNorm u 2 volume := by
              rw [Real.eNorm_eq_ofReal hk0, eLpNorm_norm _ hu_L2.aestronglyMeasurable]
      have h4 : eLpNorm (fun z ↦ ‖ν z‖) 2 volume = eLpNorm ν 2 volume :=
        eLpNorm_norm _ hν_mem2.aestronglyMeasurable
      exact (h1.trans h2).trans_eq (by rw [h3, h4])
    rw [Lp.norm_def, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae hbar_L2.coeFn_toLp,
      eLpNorm_congr_ae hu_L2.coeFn_toLp,
      eLpNorm_congr_ae hν_mem2.coeFn_toLp]
    have hfin : ENNReal.ofReal k * eLpNorm u 2 volume + eLpNorm ν 2 volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_L2.eLpNorm_ne_top, hν_mem2.eLpNorm_ne_top⟩
    have hto := ENNReal.toReal_mono hfin heLp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_L2.eLpNorm_ne_top)
      hν_mem2.eLpNorm_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0] at hto
    exact hto
  have hu_norm_le : ‖hu_L2.toLp u‖ ≤ (1 - k)⁻¹ * ‖hν_mem2.toLp ν‖ := by
    rw [le_inv_mul_iff₀ h1k]
    linarith
  -- Cauchy–Schwarz for `∫ ‖ν‖ * ‖u‖`:
  have hprod_int : Integrable (fun z : ℂ ↦ ‖ν z‖ * ‖u z‖) volume :=
    hν_mem2.norm.integrable_mul hu_L2.norm
  have hcs_real : ∫ z : ℂ, ‖ν z‖ * ‖u z‖ ∂volume ≤ ‖hν_mem2.toLp ν‖ * ‖hu_L2.toLp u‖ := by
    have hcs_eLp := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume) (p := 2) (q := 2) (r := 1)
      (fun a b : ℝ ↦ a * b) 1 continuous_mul
      hν_mem2.norm.aestronglyMeasurable hu_L2.norm.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp [nnNorm_mul])
    simp only [ENNReal.coe_one, one_mul] at hcs_eLp
    rw [eLpNorm_norm _ hν_mem2.aestronglyMeasurable,
      eLpNorm_norm _ hu_L2.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hprod_int.aestronglyMeasurable] at hcs_eLp
    have hlhs_eq : ∫⁻ z : ℂ, ‖‖ν z‖ * ‖u z‖‖ₑ ∂volume =
        ENNReal.ofReal (∫ z : ℂ, ‖ν z‖ * ‖u z‖ ∂volume) := by
      have hcongr : ∫⁻ z : ℂ, ‖‖ν z‖ * ‖u z‖‖ₑ ∂volume =
          ∫⁻ z : ℂ, ENNReal.ofReal (‖ν z‖ * ‖u z‖) ∂volume :=
        lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (by positivity)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun _ ↦ by positivity)]
    rw [hlhs_eq] at hcs_eLp
    have hfin : eLpNorm ν 2 volume * eLpNorm u 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top hν_mem2.eLpNorm_ne_top hu_L2.eLpNorm_ne_top
    have hto := ENNReal.toReal_mono hfin hcs_eLp
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ENNReal.toReal_mul] at hto
    simpa only [Lp.norm_def, eLpNorm_congr_ae hν_mem2.coeFn_toLp,
      eLpNorm_congr_ae hu_L2.coeFn_toLp] using hto
  have hν_sq_eq : ‖hν_mem2.toLp ν‖ ^ 2 = ∫ z : ℂ, ‖ν z‖ ^ 2 ∂volume := by
    rw [Lp.norm_def, eLpNorm_congr_ae hν_mem2.coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hν_mem2.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlint : ∫⁻ z : ℂ, ‖ν z‖ₑ ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal (∫ z : ℂ, ‖ν z‖ ^ 2 ∂volume) := by
      have hsq_int : Integrable (fun z : ℂ ↦ ‖ν z‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hν_mem2.aestronglyMeasurable).mp hν_mem2
      have hcongr : ∫⁻ z : ℂ, ‖ν z‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ z : ℂ, ENNReal.ofReal (‖ν z‖ ^ 2) ∂volume :=
        lintegral_congr fun z ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  -- Deduce integrability and the final $L^1$ bound for `‖ν‖ * ‖∂_z w‖`.
  have hmeas_lhs : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖ν z‖ * ‖planarWirtingerDeriv w z‖) volume :=
    hw.isCompactBeltramiCoeff.aestronglyMeasurable.norm.mul
      (measurable_planarWirtingerDeriv w).aestronglyMeasurable.norm
  have hpt_le : ∀ z : ℂ, ‖ν z‖ * ‖planarWirtingerDeriv w z‖ ≤ ‖ν z‖ * ‖u z‖ + ‖ν z‖ := fun z ↦ by
    have hdecomp : planarWirtingerDeriv w z = u z + 1 := by simp [u]
    rw [hdecomp]
    calc ‖ν z‖ * ‖u z + 1‖ ≤ ‖ν z‖ * (‖u z‖ + 1) := by
          gcongr; simpa using norm_add_le (u z) 1
      _ = ‖ν z‖ * ‖u z‖ + ‖ν z‖ := by ring
  have hint_lhs : Integrable (fun z : ℂ ↦ ‖ν z‖ * ‖planarWirtingerDeriv w z‖) volume := by
    refine (hprod_int.add hν_int).mono' hmeas_lhs (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt_le z
  refine ⟨hint_lhs, ?_⟩
  have hstep1 : ∫ z : ℂ, ‖ν z‖ * ‖planarWirtingerDeriv w z‖ ∂volume ≤
      (∫ z : ℂ, ‖ν z‖ * ‖u z‖ ∂volume) + ∫ z : ℂ, ‖ν z‖ ∂volume := by
    rw [← integral_add hprod_int hν_int]
    exact integral_mono hint_lhs (hprod_int.add hν_int) hpt_le
  have hstep2 : ∫ z : ℂ, ‖ν z‖ * ‖u z‖ ∂volume ≤
      (1 - k)⁻¹ * (k * ∫ z : ℂ, ‖ν z‖ ∂volume) := by
    calc ∫ z : ℂ, ‖ν z‖ * ‖u z‖ ∂volume
        ≤ ‖hν_mem2.toLp ν‖ * ‖hu_L2.toLp u‖ := hcs_real
      _ ≤ ‖hν_mem2.toLp ν‖ * ((1 - k)⁻¹ * ‖hν_mem2.toLp ν‖) :=
          mul_le_mul_of_nonneg_left hu_norm_le (norm_nonneg _)
      _ = (1 - k)⁻¹ * ‖hν_mem2.toLp ν‖ ^ 2 := by ring
      _ = (1 - k)⁻¹ * ∫ z : ℂ, ‖ν z‖ ^ 2 ∂volume := by rw [hν_sq_eq]
      _ ≤ (1 - k)⁻¹ * (k * ∫ z : ℂ, ‖ν z‖ ∂volume) :=
          mul_le_mul_of_nonneg_left hν_sq_le (inv_nonneg.mpr h1k.le)
  calc ∫ z : ℂ, ‖ν z‖ * ‖planarWirtingerDeriv w z‖ ∂volume
      ≤ (∫ z : ℂ, ‖ν z‖ * ‖u z‖ ∂volume) + ∫ z : ℂ, ‖ν z‖ ∂volume := hstep1
    _ ≤ (1 - k)⁻¹ * (k * ∫ z : ℂ, ‖ν z‖ ∂volume) + ∫ z : ℂ, ‖ν z‖ ∂volume := by linarith
    _ = (1 - k)⁻¹ * ∫ z : ℂ, ‖ν z‖ ∂volume := by
        have h1k_ne : 1 - k ≠ 0 := h1k.ne'
        field_simp [h1k_ne]
        ring

end GlobalBeurlingL1

/-! ### Section 2: Local conformal factorization on open sets -/

section LocalFactorization

/-- If two compactly supported `k`-Beltrami solutions `ρ` and `w` have equal Beltrami coefficients
almost everywhere on an open set `U ⊆ ℂ`, then the factorization map `ρ ∘ w.symm` is holomorphic
on the open image `w '' U`. -/
theorem differentiableOn_comp_symm_of_ae_eqOn {k : ℝ} {μ ν : ℂ → ℂ} {ρ w : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hw : IsCompactBeltramiSolution k ν w)
    {U : Set ℂ} (hU : IsOpen U) (hμν : ∀ᵐ z : ℂ ∂volume.restrict U, μ z = ν z) :
    DifferentiableOn ℂ (fun y : ℂ ↦ ρ (w.symm y)) (w '' U) := by
  let Uo : Opens ℂ := ⟨U, hU⟩
  obtain ⟨p, _, _, hp_top, _, hp_gt2, _, _, _, ws, _, _, hws_prop, hws_unif, hws_symm_unif,
    _, _, hbar_tend, hpart_tend⟩ := hw.exists_smooth_approx
  have hρ_weak : TauCeti.HasWeakFDerivOn volume Uo (ρ : ℂ → ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) :=
    hρ.isQuasiconformalHomeomorphOn.hasWeakFDerivOn.mono (le_top : Uo ≤ ⊤)
  have hDρ_l2 : TauCeti.MemLpLoc 2 (Uo : Set ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) := by
    refine TauCeti.memLpLoc_iff.mpr fun C _ hC_cpt ↦ ?_
    exact (memLp_two_iff_integrable_sq_norm
      (measurable_fderiv ℝ (ρ : ℂ → ℂ)).aestronglyMeasurable.restrict).mpr
      (hρ.isQuasiconformalHomeomorphOn.locallyIntegrableOn.integrableOn_compact_subset
        (subset_univ _) hC_cpt)
  have hρ_belt : ∀ᵐ z : ℂ ∂volume.restrict (Uo : Set ℂ),
      wirtingerBarCLM (fderiv ℝ (ρ : ℂ → ℂ) z) =
        ν z * wirtingerCLM (fderiv ℝ (ρ : ℂ → ℂ) z) := by
    filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq, hμν] with z hbel heq
    rw [wirtingerBarCLM_fderiv, wirtingerCLM_fderiv, hbel, heq]
  have hw_belt : ∀ᵐ z : ℂ ∂volume.restrict (Uo : Set ℂ),
      planarWirtingerDerivBar w z = ν z * planarWirtingerDeriv w z :=
    ae_restrict_of_ae hw.ae_planarWirtingerDerivBar_eq
  exact stoilow_base_case (fun n ↦ (hws_prop n).1) (fun n ↦ (hws_prop n).2.1)
    (fun n ↦ (hws_prop n).2.2.1) hws_unif hws_symm_unif hp_gt2.le hp_top
    (measurable_planarWirtingerDeriv w).aestronglyMeasurable
    (measurable_planarWirtingerDerivBar w).aestronglyMeasurable
    hpart_tend hbar_tend ρ.continuous.continuousOn hρ_weak hDρ_l2 hρ_belt hw_belt

/-- Almost-everywhere Wirtinger factorization on an open set `U` where `μ = ν` a.e.:
`∂_z ρ(z) = (ρ ∘ w.symm)'(w z) * ∂_z w(z)` for almost every `z ∈ U`. -/
private lemma ae_planarWirtingerDeriv_eq_deriv_comp_symm_mul {k : ℝ} {μ ν : ℂ → ℂ}
    {ρ w : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) (hw : IsCompactBeltramiSolution k ν w)
    {U : Set ℂ} (hU : IsOpen U) (hμν : ∀ᵐ z : ℂ ∂volume.restrict U, μ z = ν z) :
    ∀ᵐ z : ℂ ∂volume.restrict U,
      planarWirtingerDeriv ρ z =
        deriv (fun y : ℂ ↦ ρ (w.symm y)) (w z) * planarWirtingerDeriv w z := by
  have hh_diff : DifferentiableOn ℂ (fun y : ℂ ↦ ρ (w.symm y)) (w '' U) :=
    differentiableOn_comp_symm_of_ae_eqOn hρ hw hU hμν
  have hw_open : IsOpen (w '' U) := w.isOpenMap U hU
  have hw_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (w : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hw.isQuasiconformalHomeomorphOn.ae_differentiableAt
  have hcomp_eq : (fun y : ℂ ↦ ρ (w.symm y)) ∘ (w : ℂ → ℂ) = (ρ : ℂ → ℂ) :=
    funext fun z ↦ by simp
  filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hw_diff] with z hzU hdz
  have hhd : DifferentiableAt ℂ (fun y : ℂ ↦ ρ (w.symm y)) (w z) :=
    hh_diff.differentiableAt (hw_open.mem_nhds ⟨z, hzU, rfl⟩)
  have hch := planarWirtingerDeriv_comp_of_differentiableAt_left hhd hdz
  rwa [hcomp_eq] at hch

end LocalFactorization

/-! ### Section 3: Translated displacement bound and image ball lower bound -/

section ImageBallLowerBound

/-- Conjugation of a planar homeomorphism `w : ℂ ≃ₜ ℂ` by translation `z ↦ z + c`:
`z ↦ w (z + c) - c`. -/
private noncomputable def shiftHomeomorph (w : ℂ ≃ₜ ℂ) (c : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := w (z + c) - c
  invFun y := w.symm (y + c) - c
  left_inv z := by simp
  right_inv y := by simp
  continuous_toFun := (w.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
  continuous_invFun :=
    (w.symm.continuous.comp (continuous_id.add continuous_const)).sub continuous_const

/-- Translation invariance of `IsCompactBeltramiSolution`: if `w` solves the compact Beltrami
equation for `ν`, then `z ↦ w (z + c) - c` solves it for `z ↦ ν (z + c)`. -/
private lemma isCompactBeltramiSolution_shiftHomeomorph {k : ℝ} {ν : ℂ → ℂ} {w : ℂ ≃ₜ ℂ}
    (hw : IsCompactBeltramiSolution k ν w) (c : ℂ) :
    IsCompactBeltramiSolution k (fun z : ℂ ↦ ν (z + c)) (shiftHomeomorph w c) := by
  set ws : ℂ ≃ₜ ℂ := shiftHomeomorph w c
  set νs : ℂ → ℂ := fun z ↦ ν (z + c)
  have hmp : MeasurePreserving (fun z : ℂ ↦ z + c) volume volume :=
    measurePreserving_add_right volume c
  have hws_fderiv : ∀ z : ℂ, fderiv ℝ (ws : ℂ → ℂ) z = fderiv ℝ (w : ℂ → ℂ) (z + c) := fun z ↦ by
    change fderiv ℝ (fun x : ℂ ↦ w (x + c) - c) z = _
    rw [fderiv_sub_const, fderiv_comp_add_right]
  have hws_part : ∀ z : ℂ, planarWirtingerDeriv ws z = planarWirtingerDeriv w (z + c) := fun z ↦ by
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hws_fderiv]
  have hws_bar : ∀ z : ℂ,
      planarWirtingerDerivBar ws z = planarWirtingerDerivBar w (z + c) := fun z ↦ by
    rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hws_fderiv]
  have hws_jac : ∀ z : ℂ, complexJacobian ws z = complexJacobian w (z + c) := fun z ↦ by
    rw [complexJacobian_apply, complexJacobian_apply, hws_part, hws_bar]
  have hνs_coeff : IsCompactBeltramiCoeff k νs :=
    ⟨hw.isCompactBeltramiCoeff.isBeltramiCoeff,
      hw.isCompactBeltramiCoeff.aestronglyMeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving,
      hw.isCompactBeltramiCoeff.hasCompactSupport.comp_homeomorph (Homeomorph.addRight c),
      hmp.quasiMeasurePreserving.ae hw.isCompactBeltramiCoeff.ae_norm_le⟩
  have hws_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k) ws Set.univ Set.univ := by
    let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
      (Homeomorph.Set.univ ℂ).trans (ws.trans (Homeomorph.Set.univ ℂ).symm)
    refine ⟨hw.isQuasiconformalHomeomorphOn.one_le, ⟨e, fun z ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · change IsACLOn Set.univ (fun z : ℂ ↦ w (z + c) - c)
      have hacl := isACLOn_comp_add_right hw.isQuasiconformalHomeomorphOn.isACLOn c
      simpa only [preimage_univ] using hacl.sub_const c
    · have hloc : LocallyIntegrable (fun z : ℂ ↦ ‖fderiv ℝ (w : ℂ → ℂ) z‖ ^ 2) volume :=
        locallyIntegrableOn_univ.mp hw.isQuasiconformalHomeomorphOn.locallyIntegrableOn
      have hloc_s : LocallyIntegrable (fun z : ℂ ↦ ‖fderiv ℝ (ws : ℂ → ℂ) z‖ ^ 2) volume := by
        refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
        have hK_img : IsCompact ((fun z : ℂ ↦ z + c) '' K) :=
          hK.image (continuous_id.add continuous_const)
        have hint : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (w : ℂ → ℂ) z‖ ^ 2)
            ((fun z : ℂ ↦ z + c) '' K) volume :=
          hloc.integrableOn_isCompact hK_img
        have hpre := (hmp.integrableOn_comp_preimage
          (Homeomorph.addRight c).measurableEmbedding).mpr hint
        rw [Set.preimage_image_eq K (add_left_injective c)] at hpre
        refine hpre.congr_fun (fun z _ ↦ ?_) hK.measurableSet
        simp only [Function.comp_apply, hws_fderiv]
      exact hloc_s.locallyIntegrableOn _
    · rw [Measure.restrict_univ]
      have hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (w : ℂ → ℂ) z := by
        simpa only [Measure.restrict_univ] using hw.isQuasiconformalHomeomorphOn.ae_differentiableAt
      filter_upwards [hmp.quasiMeasurePreserving.ae hdiff] with z hz
      exact (hz.comp z (differentiableAt_id.add (differentiableAt_const c))).sub
        (differentiableAt_const c)
    · rw [Measure.restrict_univ]
      have hjac : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian w z := by
        simpa only [Measure.restrict_univ] using
          hw.isQuasiconformalHomeomorphOn.ae_complexJacobian_pos
      filter_upwards [hmp.quasiMeasurePreserving.ae hjac] with z hz
      rwa [hws_jac]
    · rw [Measure.restrict_univ]
      have hecc : ∀ᵐ z : ℂ ∂volume,
          ‖planarWirtingerDerivBar w z‖ ≤
            beltramiEccentricity (maximalDilatation k) * ‖planarWirtingerDeriv w z‖ := by
        simpa only [Measure.restrict_univ] using
          hw.isQuasiconformalHomeomorphOn.ae_norm_planarWirtingerDerivBar_le
      filter_upwards [hmp.quasiMeasurePreserving.ae hecc] with z hz
      rwa [hws_bar, hws_part]
  have hws_bel : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar ws z = νs z * planarWirtingerDeriv ws z := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hw.ae_planarWirtingerDerivBar_eq] with z hz
    simpa only [hws_bar, hws_part, νs] using hz
  have hws_hol : DifferentiableOn ℂ ws (tsupport νs)ᶜ := by
    have htsupp : tsupport νs = (fun z : ℂ ↦ z + c) ⁻¹' tsupport ν :=
      tsupport_comp_eq_preimage ν (Homeomorph.addRight c)
    intro z hz
    have hzc : z + c ∈ (tsupport ν)ᶜ := by simpa [htsupp] using hz
    have hdw : DifferentiableAt ℂ (w : ℂ → ℂ) (z + c) :=
      hw.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport ν).isOpen_compl.mem_nhds hzc)
    exact ((hdw.comp z (differentiableAt_id.add (differentiableAt_const c))).sub
      (differentiableAt_const c)).differentiableWithinAt
  have hws_lim : Tendsto (fun z : ℂ ↦ ws z - z) (cocompact ℂ) (𝓝 0) := by
    have heq : (fun z : ℂ ↦ ws z - z) = fun z ↦ w (z + c) - (z + c) := funext fun z ↦ by
      change (w (z + c) - c) - z = w (z + c) - (z + c); ring
    rw [heq]
    exact hw.tendsto_sub_cocompact.comp (Homeomorph.addRight c).isClosedEmbedding.tendsto_cocompact
  exact ⟨hνs_coeff, hws_qc, hws_bel, hws_hol, hws_lim⟩

/-- Translated sharp global displacement bound: if `IsCompactBeltramiSolution k ν w` and
`tsupport ν ⊆ closedBall z_c R` with `R > 0`, then `‖w z - z‖ ≤ 3 * R` for all `z ∈ ℂ`. -/
theorem norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall_center
    {k : ℝ} {ν : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} (hw : IsCompactBeltramiSolution k ν w)
    {z_c : ℂ} {R : ℝ} (hR : 0 < R) (hsupp : tsupport ν ⊆ Metric.closedBall z_c R) (z : ℂ) :
    ‖w z - z‖ ≤ 3 * R := by
  have hws := isCompactBeltramiSolution_shiftHomeomorph hw z_c
  have hsupp_s : tsupport (fun x : ℂ ↦ ν (x + z_c)) ⊆ Metric.closedBall (0 : ℂ) R := by
    change tsupport (ν ∘ ⇑(Homeomorph.addRight z_c)) ⊆ Metric.closedBall (0 : ℂ) R
    rw [tsupport_comp_eq_preimage ν (Homeomorph.addRight z_c)]
    intro x hx
    have hmem := hsupp hx
    simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right] using hmem
  have hbd :=
    PaperLib.Complex.norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall
      hws hR hsupp_s (z - z_c)
  have heq : shiftHomeomorph w z_c (z - z_c) - (z - z_c) = w z - z := by
    change (w ((z - z_c) + z_c) - z_c) - (z - z_c) = w z - z
    rw [sub_add_cancel]; ring
  rwa [heq] at hbd

/-- Doubling bound for `circleMin` of a global `K`-quasiconformal homeomorphism via midpoint
quasisymmetry: with `H = exp (quasisymConst * K)`,
`circleMin w z₁ (2 * s) ≤ H * (H + 1) * circleMin w z₁ s` for every `z₁ ∈ ℂ` and `s > 0`. -/
private lemma circleMin_two_mul_le_of_isQuasiconformal {K : ℝ} {w : ℂ ≃ₜ ℂ}
    (hw : IsQuasiconformalHomeomorphOn K w Set.univ Set.univ) (z₁ : ℂ) {s : ℝ} (hs : 0 < s) :
    circleMin w z₁ (2 * s) ≤
      Real.exp (quasisymConst * K) * (Real.exp (quasisymConst * K) + 1) * circleMin w z₁ s := by
  set H : ℝ := Real.exp (quasisymConst * K)
  have hH_pos : 0 < H := Real.exp_pos _
  obtain ⟨z₂, hz₂_sph, hzeq⟩ := exists_mem_sphere_eq_circleMin w z₁ (by positivity : 0 ≤ 2 * s)
  rw [← hzeq]
  have hz₂_norm : ‖z₂ - z₁‖ = 2 * s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz₂_sph
  set m : ℂ := (z₁ + z₂) / 2
  have hm_sub_z₁ : m - z₁ = (z₂ - z₁) / 2 := by dsimp only [m]; ring
  have hz₂_sub_m : z₂ - m = (z₂ - z₁) / 2 := by dsimp only [m]; ring
  have hm_norm : ‖m - z₁‖ = s := by
    rw [hm_sub_z₁, norm_div, hz₂_norm, Complex.norm_ofNat]
    ring
  have hm_sph_z₁ : m ∈ Metric.sphere z₁ s := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hm_norm
  have hz₁_sph_m : z₁ ∈ Metric.sphere m s := by
    rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev]
    exact hm_norm
  have hz₂_sph_m : z₂ ∈ Metric.sphere m s := by
    rw [Metric.mem_sphere, dist_eq_norm, hz₂_sub_m, norm_div, hz₂_norm, Complex.norm_ofNat]
    ring
  have h1 : ‖w z₂ - w m‖ ≤ H * ‖w z₁ - w m‖ := by
    calc ‖w z₂ - w m‖ ≤ circleMax w m s := le_circleMax_of_mem_sphere w m hz₂_sph_m
      _ ≤ H * circleMin w m s := circleMax_le_exp_mul_circleMin hw m hs
      _ ≤ H * ‖w z₁ - w m‖ :=
          mul_le_mul_of_nonneg_left (circleMin_le_of_mem_sphere w m hz₁_sph_m) hH_pos.le
  have h2 : ‖w z₂ - w z₁‖ ≤ (H + 1) * ‖w m - w z₁‖ := by
    have htri : ‖w z₂ - w z₁‖ ≤ ‖w z₂ - w m‖ + ‖w m - w z₁‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w z₂ - w m) (w m - w z₁)
    rw [norm_sub_rev (w z₁) (w m)] at h1
    linarith
  have h3 : ‖w m - w z₁‖ ≤ H * circleMin w z₁ s :=
    (le_circleMax_of_mem_sphere w z₁ hm_sph_z₁).trans (circleMax_le_exp_mul_circleMin hw z₁ hs)
  calc ‖w z₂ - w z₁‖ ≤ (H + 1) * ‖w m - w z₁‖ := h2
    _ ≤ (H + 1) * (H * circleMin w z₁ s) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = H * (H + 1) * circleMin w z₁ s := by ring

/-- **Quantitative image ball lower bound**: for every `k : ℝ`, there exists `c₀ > 0`
depending only on `k` such that whenever `IsCompactBeltramiSolution k ν w` with
`tsupport ν ⊆ closedBall z_c (2 * r)` (`r > 0`) and `z₁ ∈ ball z_c r`, the image `w '' ball z₁ r`
contains the Euclidean ball `ball (w z₁) (c₀ * r)`. -/
theorem exists_ball_subset_image_of_tsupport_subset_closedBall (k : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (ν : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) (z_c : ℂ) (r : ℝ), 0 < r →
        IsCompactBeltramiSolution k ν w →
        tsupport ν ⊆ Metric.closedBall z_c (2 * r) →
        ∀ z₁ ∈ Metric.ball z_c r,
          Metric.ball (w z₁) (c₀ * r) ⊆ w '' Metric.ball z₁ r := by
  set H : ℝ := Real.exp (quasisymConst * maximalDilatation k)
  set D : ℝ := H * (H + 1)
  have hH_pos : 0 < H := Real.exp_pos _
  have hD_pos : 0 < D := by positivity
  set c₀ : ℝ := 4 / D ^ 4
  refine ⟨c₀, by positivity, fun ν w z_c r hr hw hsupp z₁ _ ↦ ?_⟩
  -- Step 1: Global displacement `‖w z - z‖ ≤ 6 * r` gives `circleMin w z₁ (16 * r) ≥ 4 * r`.
  have hdisp : ∀ z : ℂ, ‖w z - z‖ ≤ 6 * r := fun z ↦ by
    have h := norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall_center hw
      (by positivity : 0 < 2 * r) hsupp z
    linarith
  have hm16_ge : 4 * r ≤ circleMin w z₁ (16 * r) := by
    obtain ⟨z, hz_sph, hzeq⟩ := exists_mem_sphere_eq_circleMin w z₁ (by positivity : 0 ≤ 16 * r)
    rw [← hzeq]
    have hzn : ‖z - z₁‖ = 16 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph
    have htri : ‖z - z₁‖ ≤ ‖w z - w z₁‖ + ‖w z - z‖ + ‖w z₁ - z₁‖ := by
      have hdecomp : z - z₁ = (w z - w z₁) - (w z - z) + (w z₁ - z₁) := by ring
      calc ‖z - z₁‖ = ‖(w z - w z₁) - (w z - z) + (w z₁ - z₁)‖ := by rw [hdecomp]
        _ ≤ ‖(w z - w z₁) - (w z - z)‖ + ‖w z₁ - z₁‖ := norm_add_le _ _
        _ ≤ ‖w z - w z₁‖ + ‖w z - z‖ + ‖w z₁ - z₁‖ := by gcongr; exact norm_sub_le _ _
    linarith [hdisp z, hdisp z₁]
  -- Step 2: Iterate the midpoint doubling inequality four times (`r → 2r → 4r → 8r → 16r`).
  have hdbl : ∀ {s : ℝ}, 0 < s → circleMin w z₁ (2 * s) ≤ D * circleMin w z₁ s := fun hs ↦
    circleMin_two_mul_le_of_isQuasiconformal hw.isQuasiconformalHomeomorphOn z₁ hs
  have hm16_le : circleMin w z₁ (16 * r) ≤ D ^ 4 * circleMin w z₁ r := by
    have h1 : circleMin w z₁ (2 * r) ≤ D * circleMin w z₁ r := hdbl hr
    have h2 : circleMin w z₁ (4 * r) ≤ D * circleMin w z₁ (2 * r) := by
      simpa [show (2 : ℝ) * (2 * r) = 4 * r by ring] using hdbl (by positivity : 0 < 2 * r)
    have h3 : circleMin w z₁ (8 * r) ≤ D * circleMin w z₁ (4 * r) := by
      simpa [show (2 : ℝ) * (4 * r) = 8 * r by ring] using hdbl (by positivity : 0 < 4 * r)
    have h4 : circleMin w z₁ (16 * r) ≤ D * circleMin w z₁ (8 * r) := by
      simpa [show (2 : ℝ) * (8 * r) = 16 * r by ring] using hdbl (by positivity : 0 < 8 * r)
    calc circleMin w z₁ (16 * r)
        ≤ D * circleMin w z₁ (8 * r) := h4
      _ ≤ D * (D * circleMin w z₁ (4 * r)) := mul_le_mul_of_nonneg_left h3 hD_pos.le
      _ ≤ D * (D * (D * circleMin w z₁ (2 * r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hD_pos.le) hD_pos.le
      _ ≤ D * (D * (D * (D * circleMin w z₁ r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hD_pos.le) hD_pos.le) hD_pos.le
      _ = D ^ 4 * circleMin w z₁ r := by ring
  have hm1_ge : c₀ * r ≤ circleMin w z₁ r := by
    dsimp only [c₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hD_pos 4)]
    nlinarith [hm16_ge, hm16_le]
  -- Step 3: Conclude `ball (w z₁) (c₀ * r) ⊆ w '' ball z₁ r` via the topological minimum principle.
  intro y hy
  have hy_lt : ‖y - w z₁‖ < circleMin w z₁ r :=
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hm1_ge
  refine ⟨w.symm y, ?_, w.apply_symm_apply y⟩
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra hge
  push Not at hge
  have hmin := circleMin_le_of_le_norm w z₁ hr hge
  rw [w.apply_symm_apply] at hmin
  linarith

end ImageBallLowerBound

/-! ### Section 4: Whitney-ball $L^1$ Beltrami Wirtinger derivative estimate -/

section WhitneyBallEstimate

/-- **Whitney-ball $L^1$ Beltrami Wirtinger derivative estimate**: for every ellipticity bound
`0 ≤ k < 1` and real-axis Lipschitz constant `c₂ > 0`, there exists `C_W > 0` depending only on
`k` and `c₂` such that for every compactly supported `k`-Beltrami solution `ρ : ℂ ≃ₜ ℂ` satisfying
`‖ρ z - ρ t‖ ≤ c₂ * ‖z - t‖` for all `t : ℝ`, `z : ℂ`, and every center `z_c ∈ ℂ` with
`z_c.im ≠ 0`, `z ↦ ‖μ z‖ * ‖∂_z ρ z‖` is integrable on `ball z_c (|z_c.im| / 4)` and
`∫ z in ball z_c (|z_c.im| / 4), ‖μ z‖ * ‖∂_z ρ z‖ ≤`
`C_W * ∫ z in ball z_c (|z_c.im| / 2), ‖μ z‖`. -/
theorem exists_whitneyBall_integral_mul_planarWirtingerDeriv_le
    {k c₂ : ℝ} (hk : IsBeltramiCoeff k) (hc₂ : 0 < c₂) :
    ∃ C_W : ℝ, 0 < C_W ∧
      ∀ (μ : ℂ → ℂ) (ρ : ℂ ≃ₜ ℂ),
        IsCompactBeltramiSolution k μ ρ →
        (∀ (t : ℝ) (z : ℂ), ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖) →
        ∀ z_c : ℂ, z_c.im ≠ 0 →
          IntegrableOn (fun z : ℂ ↦ ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖)
            (Metric.ball z_c (|z_c.im| / 4)) volume ∧
          ∫ z in Metric.ball z_c (|z_c.im| / 4),
              ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ≤
            C_W * ∫ z in Metric.ball z_c (|z_c.im| / 2), ‖μ z‖ := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk.lt_one
  obtain ⟨c₀, hc₀_pos, hball_sub⟩ := exists_ball_subset_image_of_tsupport_subset_closedBall k
  set M : ℝ := 12 * c₂ / c₀
  have hM_pos : 0 < M := by positivity
  set C_W : ℝ := M * (1 - k)⁻¹
  refine ⟨C_W, by positivity, fun μ ρ hρ hρ_lip z_c hz_im ↦ ?_⟩
  set r : ℝ := |z_c.im| / 4
  have hr : 0 < r := by
    have him_pos : 0 < |z_c.im| := abs_pos.mpr hz_im
    positivity
  have h2r : 2 * r = |z_c.im| / 2 := by dsimp only [r]; ring
  set B : Set ℂ := Metric.ball z_c r
  set B' : Set ℂ := Metric.ball z_c (2 * r)
  have hB_sub_B' : B ⊆ B' := Metric.ball_subset_ball (by linarith)
  -- Localize the dilatation to `B'` and solve the localized Beltrami equation.
  set ν : ℂ → ℂ := B'.indicator μ
  have hν_supp : tsupport ν ⊆ Metric.closedBall z_c (2 * r) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hnot
    exact hz (Set.indicator_of_notMem (fun hmem ↦ hnot (Metric.ball_subset_closedBall hmem)) _)
  have hν_coeff : IsCompactBeltramiCoeff k ν :=
    ⟨hk, hρ.isCompactBeltramiCoeff.aestronglyMeasurable.indicator measurableSet_ball,
      (isCompact_closedBall z_c (2 * r)).of_isClosed_subset (isClosed_tsupport _) hν_supp,
      by
        filter_upwards [hρ.isCompactBeltramiCoeff.ae_norm_le] with z hz
        by_cases hzm : z ∈ B'
        · simpa [ν, Set.indicator_of_mem hzm] using hz
        · simp [ν, Set.indicator_of_notMem hzm, hk.nonneg]⟩
  obtain ⟨w, hw⟩ := exists_isCompactBeltramiSolution hν_coeff
  -- Step 1: Global $L^1$ Beurling bound for `w` localized to `B'`.
  obtain ⟨hw_int_all, hw_le_all⟩ :=
    integral_norm_mul_planarWirtingerDeriv_le_of_isCompactBeltramiSolution hw
  have hν_norm_ind : (fun z : ℂ ↦ ‖ν z‖) = B'.indicator (fun z : ℂ ↦ ‖μ z‖) := funext fun z ↦ by
    by_cases hzm : z ∈ B' <;> simp [ν, hzm]
  have hν_prod_ind : (fun z : ℂ ↦ ‖ν z‖ * ‖planarWirtingerDeriv w z‖) =
      B'.indicator (fun z : ℂ ↦ ‖μ z‖ * ‖planarWirtingerDeriv w z‖) := funext fun z ↦ by
    by_cases hzm : z ∈ B' <;> simp [ν, hzm]
  have hw_int_B' :
      IntegrableOn (fun z : ℂ ↦ ‖μ z‖ * ‖planarWirtingerDeriv w z‖) B' volume := by
    rw [← integrable_indicator_iff measurableSet_ball, ← hν_prod_ind]
    exact hw_int_all
  have hw_le_B' : ∫ z in B', ‖μ z‖ * ‖planarWirtingerDeriv w z‖ ∂volume ≤
      (1 - k)⁻¹ * ∫ z in B', ‖μ z‖ ∂volume := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← hν_prod_ind, ← hν_norm_ind]
    exact hw_le_all
  -- Step 2: Local conformal factorization `ρ = h ∘ w` on `B'` and Cauchy derivative bound on `B`.
  have hμν_B' : ∀ᵐ z : ℂ ∂volume.restrict B', μ z = ν z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simp [ν, Set.indicator_of_mem hz]
  have hh_diff : DifferentiableOn ℂ (fun y : ℂ ↦ ρ (w.symm y)) (w '' B') :=
    differentiableOn_comp_symm_of_ae_eqOn hρ hw isOpen_ball hμν_B'
  have hae_chain : ∀ᵐ z : ℂ ∂volume.restrict B',
      planarWirtingerDeriv ρ z =
        deriv (fun y : ℂ ↦ ρ (w.symm y)) (w z) * planarWirtingerDeriv w z :=
    ae_planarWirtingerDeriv_eq_deriv_comp_symm_mul hρ hw isOpen_ball hμν_B'
  have hderiv_bound : ∀ z₁ ∈ B, ‖deriv (fun y : ℂ ↦ ρ (w.symm y)) (w z₁)‖ ≤ M := by
    intro z₁ hz₁
    set s : ℝ := c₀ * r / 2
    have hs : 0 < s := by positivity
    have hcl_sub : Metric.closedBall (w z₁) s ⊆ w '' B' := by
      have hsub1 : Metric.closedBall (w z₁) s ⊆ Metric.ball (w z₁) (c₀ * r) :=
        Metric.closedBall_subset_ball (by dsimp only [s]; linarith [mul_pos hc₀_pos hr])
      have hsub2 : Metric.ball (w z₁) (c₀ * r) ⊆ w '' Metric.ball z₁ r :=
        hball_sub ν w z_c r hr hw hν_supp z₁ hz₁
      have hsub3 : Metric.ball z₁ r ⊆ B' := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz hz₁ ⊢
        have htri : ‖z - z_c‖ ≤ ‖z - z₁‖ + ‖z₁ - z_c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - z₁) (z₁ - z_c)
        linarith
      exact hsub1.trans (hsub2.trans (Set.image_mono hsub3))
    let htilde : ℂ → ℂ := fun y ↦ ρ (w.symm y) - ρ (z_c.re : ℂ)
    have hhtilde_diff : DiffContOnCl ℂ htilde (Metric.ball (w z₁) s) := by
      have hd : DifferentiableOn ℂ htilde (Metric.closedBall (w z₁) s) :=
        (hh_diff.sub (differentiableOn_const _)).mono hcl_sub
      exact ⟨hd.mono Metric.ball_subset_closedBall,
        hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hsph_le : ∀ y ∈ Metric.sphere (w z₁) s, ‖htilde y‖ ≤ 6 * c₂ * r := by
      intro y hy
      have hy_img : y ∈ w '' B' := hcl_sub (Metric.sphere_subset_closedBall hy)
      rcases hy_img with ⟨z, hzB', rfl⟩
      simp only [htilde, w.symm_apply_apply]
      have hlip := hρ_lip z_c.re z
      have hzc_dist : ‖z_c - (z_c.re : ℂ)‖ = 4 * r := by
        have heq : z_c - (z_c.re : ℂ) = (z_c.im : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        dsimp only [r]; ring
      have hz_dist : ‖z - (z_c.re : ℂ)‖ ≤ 6 * r := by
        have h1 : ‖z - z_c‖ < 2 * r := by simpa [B', Metric.mem_ball, dist_eq_norm] using hzB'
        have htri : ‖z - (z_c.re : ℂ)‖ ≤ ‖z - z_c‖ + ‖z_c - (z_c.re : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - z_c) (z_c - (z_c.re : ℂ))
        linarith
      calc ‖ρ z - ρ (z_c.re : ℂ)‖ ≤ c₂ * ‖z - (z_c.re : ℂ)‖ := hlip
        _ ≤ c₂ * (6 * r) := mul_le_mul_of_nonneg_left hz_dist hc₂.le
        _ = 6 * c₂ * r := by ring
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hhtilde_diff hsph_le
    have hderiv_eq : deriv htilde (w z₁) = deriv (fun y : ℂ ↦ ρ (w.symm y)) (w z₁) :=
      deriv_sub_const (ρ (z_c.re : ℂ))
    rw [hderiv_eq] at hcauchy
    refine hcauchy.trans_eq ?_
    dsimp only [s, M]
    field_simp [hc₀_pos.ne', hr.ne']
    ring
  -- Step 3: Pointwise a.e. domination on `B` and integration.
  have hae_B : ∀ᵐ z : ℂ ∂volume.restrict B,
      ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ≤ M * (‖μ z‖ * ‖planarWirtingerDeriv w z‖) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hB_sub_B' hae_chain] with z hzB hch
    rw [hch, norm_mul]
    have hd := hderiv_bound z hzB
    calc ‖μ z‖ * (‖deriv (fun y : ℂ ↦ ρ (w.symm y)) (w z)‖ * ‖planarWirtingerDeriv w z‖)
        ≤ ‖μ z‖ * (M * ‖planarWirtingerDeriv w z‖) := by gcongr
      _ = M * (‖μ z‖ * ‖planarWirtingerDeriv w z‖) := by ring
  have hw_int_B : IntegrableOn (fun z : ℂ ↦ ‖μ z‖ * ‖planarWirtingerDeriv w z‖) B volume :=
    hw_int_B'.mono_set hB_sub_B'
  have hρ_meas_B : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖) (volume.restrict B) :=
    (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.mul
      (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable.norm).restrict
  have hρ_int_B : IntegrableOn (fun z : ℂ ↦ ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖) B volume := by
    refine (hw_int_B.const_mul M).mono' hρ_meas_B ?_
    filter_upwards [hae_B] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hz
  refine ⟨hρ_int_B, ?_⟩
  rw [← h2r]
  calc ∫ z in B, ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ∂volume
      ≤ ∫ z in B, M * (‖μ z‖ * ‖planarWirtingerDeriv w z‖) ∂volume :=
        setIntegral_mono_ae_restrict hρ_int_B (hw_int_B.const_mul M) hae_B
    _ = M * ∫ z in B, ‖μ z‖ * ‖planarWirtingerDeriv w z‖ ∂volume := integral_const_mul _ _
    _ ≤ M * ∫ z in B', ‖μ z‖ * ‖planarWirtingerDeriv w z‖ ∂volume := by
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        exact setIntegral_mono_set hw_int_B'
          (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hB_sub_B')
    _ ≤ M * ((1 - k)⁻¹ * ∫ z in B', ‖μ z‖ ∂volume) :=
        mul_le_mul_of_nonneg_left hw_le_B' hM_pos.le
    _ = C_W * ∫ z in B', ‖μ z‖ ∂volume := by dsimp only [C_W]; ring

end WhitneyBallEstimate

end Complex
