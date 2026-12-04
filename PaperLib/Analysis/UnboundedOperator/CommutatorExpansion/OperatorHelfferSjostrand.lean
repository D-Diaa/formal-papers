/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.RescaledCalculus
public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.Resolvent
public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.WeightedAlmostAnalytic

import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.WeightedHelfferSjostrand
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Operator-Valued Weighted Helffer–Sjöstrand Representation

This module proves off-real strong measurability and norm bounds for powers of the rescaled
resolvent, establishes the operator-valued weighted Helffer–Sjöstrand iterated-resolvent
representation for compactly supported and non-compactly supported symbols in
`LinearPMap.rescaledSpectralOp`, and establishes strong-operator convergence under spatial
cutoff approximations.

## Main declarations

* `LinearPMap.continuousOn_rescaledResolvent_offReal`,
  `LinearPMap.aestronglyMeasurable_rescaledResolvent_pow`,
  `LinearPMap.norm_rescaledResolvent_pow_le`: off-real norm continuity, Bochner strong
  measurability on `ℝ × ℝ`, and operator-norm bounds `‖R_{a,s}(x + iy)^m‖ ≤ |y|^{-m}`.
* `LinearPMap.helfferSjostrand_rescaledSpectralOp_of_hasCompactSupport`,
  `LinearPMap.tendsto_rescaledSpectralOp_hsCutoff_apply`,
  `LinearPMap.helfferSjostrand_rescaledSpectralOp`: operator-valued iterated-resolvent
  Helffer–Sjöstrand identities for compactly supported and Japanese-bracket `L^1` weighted
  symbols, plus strong-operator convergence along spatial cutoff approximants.
* `HelfferSjostrand.hasCompactSupport_bdd_and_integrable_japScalar`: automatic uniform
  boundedness and weighted Japanese-bracket derivative integrability for `C^{n+2}_c` real symbols.

## Source correspondence

* W. Hunziker and I. M. Sigal (2000), *Time-dependent scattering theory of $n$-body quantum
  systems*, Rev. Math. Phys. 12(8), 1033–1084, Appendix B.
* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal BigOperators

namespace LinearPMap

section OperatorHelfferSjostrand

open HelfferSjostrand
  (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma prod_snd_eq_zero_null :
    ((volume : Measure ℝ).prod volume) {q : ℝ × ℝ | q.2 = 0} = 0 := by
  rw [show {q : ℝ × ℝ | q.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) from by ext q; simp,
    Measure.prod_prod, measure_singleton, mul_zero]

private lemma ae_snd_ne_zero :
    ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), q.2 ≠ 0 :=
  ae_iff.mpr (by simpa [ne_eq, not_not] using prod_snd_eq_zero_null)

private lemma aestronglyMeasurable_of_continuousOn_offReal {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] {g : ℝ × ℝ → F}
    (hg : ContinuousOn g {q : ℝ × ℝ | q.2 ≠ 0}) :
    AEStronglyMeasurable g ((volume : Measure ℝ).prod volume) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ≠ 0} :=
    (isOpen_ne_fun continuous_snd continuous_const).measurableSet
  have hrest : ((volume : Measure ℝ).prod volume).restrict {q : ℝ × ℝ | q.2 ≠ 0} =
      (volume : Measure ℝ).prod volume :=
    Measure.restrict_eq_self_of_ae_mem ae_snd_ne_zero
  exact hrest ▸ hg.aestronglyMeasurable hS

private def rescaledBorelSymbolHS {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) (a s : ℝ) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (f ((r - a) / s) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (hf_meas.comp ((measurable_id.sub measurable_const).div_const s)))
    (let ⟨M, hM, hfM⟩ := hf_bdd
     ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM _⟩)

private lemma rescaledBorelSymbolHS_apply {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) (a s r : ℝ) :
    rescaledBorelSymbolHS hf_meas hf_bdd a s r = (f ((r - a) / s) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

private lemma iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    let df : ℝ → ℝ := deriv f
    have hderiv : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ (df t : ℂ) := by
      ext t
      by_cases hf' : DifferentiableAt ℝ f t
      · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf'.hasDerivAt).deriv
      · have hnot : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (f u : ℂ)) t := by
          intro hC
          have hre : DifferentiableAt ℝ (fun u : ℝ ↦ Complex.re (f u : ℂ)) t :=
            Complex.reCLM.differentiableAt.comp t hC
          exact hf' (by simpa using hre)
        dsimp only [df]
        rw [deriv_zero_of_not_differentiableAt hf', deriv_zero_of_not_differentiableAt hnot,
          Complex.ofReal_zero]
    rw [hderiv, ih df x]

/-- Off-real operator-norm continuity of `(x, y) ↦ rescaledResolvent X hX a s (x + I * y)` on
`{q : ℝ × ℝ | q.2 ≠ 0}`. -/
theorem continuousOn_rescaledResolvent_offReal (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (a s : ℝ) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
      {q : ℝ × ℝ | q.2 ≠ 0} := by
  by_cases hs : 0 < s
  · have hup : ContinuousOn
        (fun q : ℝ × ℝ ↦ rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
        {q : ℝ × ℝ | 0 < q.2} := by
      refine (continuousOn_rescaledResolvent_upper X hX a s hs).congr fun q _ ↦ ?_
      dsimp only; rw [mul_comm Complex.I (q.2 : ℂ)]
    have hlow : ContinuousOn
        (fun q : ℝ × ℝ ↦ rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
        {q : ℝ × ℝ | q.2 < 0} := by
      let flip : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
      have hflip : Continuous flip := continuous_fst.prodMk continuous_snd.neg
      have hcomp : ContinuousOn
          (fun q : ℝ × ℝ ↦
            (rescaledResolvent X hX a s
              (((flip q).1 : ℂ) + ((flip q).2 : ℂ) * Complex.I)).adjoint)
          {q : ℝ × ℝ | q.2 < 0} :=
        ContinuousLinearMap.adjoint.continuous.comp_continuousOn
          ((continuousOn_rescaledResolvent_upper X hX a s hs).comp hflip.continuousOn
            fun q (hq : q.2 < 0) ↦ neg_pos.mpr hq)
      refine hcomp.congr fun q _ ↦ ?_
      dsimp only [flip]
      have hconj : starRingEnd ℂ ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) =
          (q.1 : ℂ) + ((-q.2 : ℝ) : ℂ) * Complex.I := by
        simp [Complex.ofReal_neg, mul_comm]
      rw [← hconj, ← adjoint_rescaledResolvent, ContinuousLinearMap.adjoint_adjoint]
    intro q (hq : q.2 ≠ 0)
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · exact (hlow.continuousAt
        ((isOpen_lt continuous_snd continuous_const).mem_nhds hlt)).continuousWithinAt
    · exact (hup.continuousAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hgt)).continuousWithinAt
  · have h0 : (fun q : ℝ × ℝ ↦ rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) =
        fun _ ↦ 0 := by
      ext q v
      have hnot : ¬ (0 < s ∧ ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)).im ≠ 0) := fun h ↦ hs h.1
      rw [rescaledResolvent_def, dite_eq_right_of_eq_false (eq_false hnot)]
    rw [h0]
    exact continuous_const.continuousOn

/-- Off-real powers of `rescaledResolvent` are strongly measurable on `ℝ × ℝ`. -/
theorem aestronglyMeasurable_rescaledResolvent_pow (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (a s : ℝ) (m : ℕ) :
    AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ m)
      ((volume : Measure ℝ).prod volume) :=
  aestronglyMeasurable_of_continuousOn_offReal
    ((continuous_pow m).comp_continuousOn (continuousOn_rescaledResolvent_offReal X hX a s))

/-- Operator-norm bound `‖rescaledResolvent X hX a s (x + I * y) ^ m‖ ≤ |y|⁻¹ ^ m` for `s > 0`
and `y ≠ 0`. -/
theorem norm_rescaledResolvent_pow_le {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {a s : ℝ} (hs : 0 < s) (q : ℝ × ℝ) (hq : q.2 ≠ 0) (m : ℕ) :
    ‖rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ m‖ ≤ |q.2|⁻¹ ^ m := by
  have hz : ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)).im ≠ 0 := by simpa using hq
  have h1 : ‖rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))‖ ≤ |q.2|⁻¹ := by
    simpa using norm_rescaledResolvent_le hX (a := a) hs hz
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul h1 ih (norm_nonneg _) (inv_nonneg.mpr (abs_nonneg _)))

private lemma integrable_dbarWeighted_smul_rescaledResolvent_pow {m k : ℕ}
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {g : ℝ → ℂ} (hg : ContDiff ℝ (m + 1) g)
    (hg_int : Integrable
      (fun q : ℝ × ℝ ↦
        ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2‖ * |q.2|⁻¹ ^ (k + 1))
      ((volume : Measure ℝ).prod volume))
    (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun q : ℝ × ℝ ↦ HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)))
      ((volume : Measure ℝ).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ HelfferSjostrand.dbarWeightedAlmostAnalyticExt m g q.1 q.2 •
        (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)))
      ((volume : Measure ℝ).prod volume) :=
    aestronglyMeasurable_of_continuousOn_offReal
      ((HelfferSjostrand.continuous_dbarWeightedAlmostAnalyticExt hg).continuousOn.smul
        ((continuous_pow (k + 1)).comp_continuousOn
          (continuousOn_rescaledResolvent_offReal X hX a s)))
  refine hg_int.mono' hmeas ?_
  filter_upwards [ae_snd_ne_zero] with q hq
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_rescaledResolvent_pow_le hX hs q hq (k + 1))
    (norm_nonneg _)

/-- Operator-valued weighted Helffer–Sjöstrand iterated-resolvent representation for compactly
supported `C^{m+1}` real symbols (`k + 1 ≤ m`, valid for all `k ≥ 0` including `k = 0`). -/
theorem helfferSjostrand_rescaledSpectralOp_of_hasCompactSupport {m k : ℕ} (hkm : k + 1 ≤ m)
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1) f)
    (hsupp : HasCompactSupport f) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    -(1 / (Real.pi : ℂ)) •
        ∫ q : ℝ × ℝ,
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt m (fun t : ℝ ↦ (f t : ℂ)) q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))
            ∂(volume.prod volume) =
      ((Nat.factorial k : ℂ)⁻¹) • rescaledSpectralOp X hX (iteratedDeriv k f) a s := by
  set fC : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hfC : ContDiff ℝ (m + 1) fC := Complex.ofRealCLM.contDiff.comp hf
  have hsuppC : HasCompactSupport fC := hsupp.comp_left Complex.ofReal_zero
  have hk_le : (k : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) + 1 := by
    exact_mod_cast (by omega : k ≤ m + 1)
  have hfk_cont : Continuous (iteratedDeriv k f) := hf.continuous_iteratedDeriv k hk_le
  have hfk_supp : HasCompactSupport (iteratedDeriv k f) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦
      by_contra fun hx_not ↦ hx <| by
        rw [((notMem_tsupport_iff_eventuallyEq.mp hx_not).iteratedDeriv k).eq_of_nhds]; simp
  obtain ⟨Mk, hMk_obs⟩ := hfk_cont.norm.bddAbove_range_of_hasCompactSupport hfk_supp.norm
  have hfk_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv k f x| ≤ M :=
    ⟨max Mk 0, le_max_right _ _, fun x ↦
      (by simpa [Real.norm_eq_abs] using hMk_obs (Set.mem_range_self x) :
        |iteratedDeriv k f x| ≤ Mk).trans (le_max_left _ _)⟩
  have hint_norm :=
    HelfferSjostrand.integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
      hkm hfC hsuppC
  have hint_op := integrable_dbarWeighted_smul_rescaledResolvent_pow hX hfC hint_norm a hs
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun u ↦ ?_
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let ν : Measure ℝ := (X.spectralPVM hX).diag u
  let L : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E u)
  have hLHS1 :
      ⟪u, (-(1 / (Real.pi : ℂ)) •
        ∫ q : ℝ × ℝ,
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt m fC q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)) ∂μ) u⟫_ℂ =
      -(1 / (Real.pi : ℂ)) * ∫ q : ℝ × ℝ,
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt m fC q.1 q.2 *
          ⟪u, (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)) u⟫_ℂ
          ∂μ := by
    rw [_root_.smul_apply, inner_smul_right]; congr 1
    exact (L.integral_comp_comm hint_op).symm.trans
      (integral_congr_ae (Eventually.of_forall fun q ↦ by simp [L]))
  let F : (ℝ × ℝ) → ℝ → ℂ := fun q lam ↦
    HelfferSjostrand.dbarWeightedAlmostAnalyticExt m fC q.1 q.2 *
      (((q.1 : ℂ) + Complex.I * (q.2 : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1))
  have hLHS2 :
      (∫ q : ℝ × ℝ,
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt m fC q.1 q.2 *
          ⟪u, (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1)) u⟫_ℂ
          ∂μ) =
      ∫ q : ℝ × ℝ, ∫ lam : ℝ, F q lam ∂ν ∂μ := by
    refine integral_congr_ae (ae_snd_ne_zero.mono fun q hq ↦ ?_)
    dsimp only
    have hz : ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)).im ≠ 0 := by simpa using hq
    rw [rescaledResolvent_eq_integral (a := a) hX hs hz, ← _root_.map_pow,
      ← (X.spectralPVM hX).integral_diag_eq_inner_integral, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun lam ↦ by
      simp [F, TauCeti.BoundedBorelFunction.coe_pow,
        HelfferSjostrand.rescaledResolventSymbol_apply])
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) := by
      have hc1 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt m fC p.1.1 p.1.2) :=
        (HelfferSjostrand.continuous_dbarWeightedAlmostAnalyticExt
          hfC).measurable.comp measurable_fst
      have hc2 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
          (((p.1.1 : ℂ) + Complex.I * (p.1.2 : ℂ) -
            (((p.2 - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1))) :=
        ((((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)))).sub
          (Complex.continuous_ofReal.comp
            (((continuous_snd.sub continuous_const).div_const s)))).measurable.inv.pow_const
          (k + 1))
      exact (hc1.mul hc2).aestronglyMeasurable
    have hae_prod : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂(μ.prod ν), p.1.2 ≠ 0 := by
      have hnull : (μ.prod ν) {p : (ℝ × ℝ) × ℝ | p.1.2 = 0} = 0 := by
        rw [show {p : (ℝ × ℝ) × ℝ | p.1.2 = 0} = {q : ℝ × ℝ | q.2 = 0} ×ˢ Set.univ from by
            ext p; simp,
          Measure.prod_prod, show μ {q : ℝ × ℝ | q.2 = 0} = 0 from prod_snd_eq_zero_null, zero_mul]
      exact ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)
    refine (hint_norm.mul_prod (integrable_const (1 : ℝ))).mono' hF_meas ?_
    filter_upwards [hae_prod] with p hp
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_pow, mul_one]
    have hden : |p.1.2| ≤
        ‖(p.1.1 : ℂ) + Complex.I * (p.1.2 : ℂ) - (((p.2 - a) / s : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm
        ((p.1.1 : ℂ) + Complex.I * (p.1.2 : ℂ) - (((p.2 - a) / s : ℝ) : ℂ))
    have hinv : ‖((p.1.1 : ℂ) + Complex.I * (p.1.2 : ℂ) - (((p.2 - a) / s : ℝ) : ℂ))⁻¹‖ ≤
        |p.1.2|⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hp) hden
    gcongr
  rw [hLHS1, hLHS2, MeasureTheory.integral_integral_swap hF_int, ← integral_const_mul]
  have hRHS :
      ⟪u, (((Nat.factorial k : ℂ)⁻¹) • rescaledSpectralOp X hX (iteratedDeriv k f) a s) u⟫_ℂ =
      ∫ lam : ℝ, ((Nat.factorial k : ℂ)⁻¹) *
        ((iteratedDeriv k f ((lam - a) / s) : ℝ) : ℂ) ∂ν := by
    rw [_root_.smul_apply, inner_smul_right,
      inner_rescaledSpectralOp_self hX hfk_cont.measurable hfk_bdd hs u, ← integral_const_mul]
  rw [hRHS]
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  simpa only [F, fC, iteratedDeriv_ofReal] using
    HelfferSjostrand.weighted_helfferSjostrand_pow hkm hfC hsuppC ((lam - a) / s)

private lemma norm_iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x‖ = |iteratedDeriv k f x| := by
  rw [iteratedDeriv_ofReal k f x, Complex.norm_real, Real.norm_eq_abs]

private lemma hfC_int_of_real {m : ℕ} {f : ℝ → ℝ} {e : ℕ → ℤ}
    (hf_int : ∀ k ∈ Finset.range m,
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ (e k) * |iteratedDeriv k f x|)) :
    ∀ k ∈ Finset.range m,
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ (e k) *
        ‖iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x‖) :=
  fun k hk ↦ by simpa only [norm_iteratedDeriv_ofReal] using hf_int k hk

private lemma exists_bound_iteratedDeriv_le_of_hyp {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ HelfferSjostrand.japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|))
    {j : ℕ} (hjn : j ≤ n + 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤ B := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simpa only [iteratedDeriv_zero] using hf_bdd
  · obtain ⟨B, hB0, hB⟩ := HelfferSjostrand.exists_bound_iteratedDeriv_of_integrable_japScalar
      (Complex.ofRealCLM.contDiff.comp hf) (hfC_int_of_real hf_int) hj_pos hjn
    refine ⟨B, hB0, fun x ↦ ?_⟩
    rw [← norm_iteratedDeriv_ofReal]
    exact hB x

private lemma hasCompactSupport_hsCutoff_mul (f : ℝ → ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (fun x : ℝ ↦ f x * (HelfferSjostrand.hsCutoff (x / R) : ℂ)) := by
  obtain ⟨M, hM⟩ := HelfferSjostrand.hasCompactSupport_hsCutoff.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max M 0 * |R|)) (b := max M 0 * |R|)) fun x hx ↦ ?_
  have hφ0 : HelfferSjostrand.hsCutoff (x / R) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hxM : |x / R| ≤ M := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
      hM (subset_tsupport HelfferSjostrand.hsCutoff hφ0)
  have hRpos : 0 < |R| := abs_pos.mpr hR
  rw [abs_div] at hxM
  exact abs_le.mp (calc |x| = |x| / |R| * |R| := by field_simp [hRpos.ne']
    _ ≤ M * |R| := mul_le_mul_of_nonneg_right hxM hRpos.le
    _ ≤ max M 0 * |R| := mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le)

private lemma hsCutoff_approx_cd_and_supp {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (N : ℕ) :
    ContDiff ℝ m (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) ∧
      HasCompactSupport (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hcd : ContDiff ℝ m (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))) :=
    hf.mul ((HelfferSjostrand.hsCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_id.div_const ((N : ℝ) + 1)))
  have hsuppC := hasCompactSupport_hsCutoff_mul (fun t : ℝ ↦ (f t : ℂ)) hpos.ne'
  refine ⟨hcd, HasCompactSupport.of_support_subset_isCompact hsuppC fun x hx ↦ subset_tsupport _ ?_⟩
  intro h0; apply hx
  simpa using congrArg Complex.re h0

/-- Strong-operator convergence `(f (·) * χ(· / (N + 1)))^{(k)}((X - a) / s) u →`
`f^{(k)}((X - a) / s) u` for `C^k` real symbols with uniformly bounded derivatives up to `k`. -/
theorem tendsto_rescaledSpectralOp_hsCutoff_apply {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hf_bdd_all : ∀ j ≤ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤ B)
    (a : ℝ) {s : ℝ} (hs : 0 < s) (u : E) :
    Tendsto
      (fun N : ℕ ↦ rescaledSpectralOp X hX
        (iteratedDeriv k (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))))
        a s u)
      atTop (𝓝 (rescaledSpectralOp X hX (iteratedDeriv k f) a s u)) := by
  obtain ⟨C, hC0, hC⟩ :=
    HelfferSjostrand.exists_uniform_bound_iteratedDeriv_hsCutoff_mul_real hf hf_bdd_all
  have hfk_meas : Measurable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k le_rfl).measurable
  have hfk_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv k f x| ≤ B := hf_bdd_all k le_rfl
  let gN : ℕ → ℝ → ℝ := fun N ↦
    iteratedDeriv k (fun t : ℝ ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1)))
  have hN_ge : ∀ N : ℕ, (1 : ℝ) ≤ (N : ℝ) + 1 := fun N ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hgN_meas : ∀ N : ℕ, Measurable (gN N) := fun N ↦
    ((hsCutoff_approx_cd_and_supp hf N).1.continuous_iteratedDeriv k le_rfl).measurable
  have hgN_bdd : ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |gN N x| ≤ M := fun N ↦
    ⟨C, hC0, fun x ↦ hC (hN_ge N) x⟩
  have hconv := (X.spectralPVM hX).tendsto_integral_apply_filter_of_dominated_convergence
    (F := fun N : ℕ ↦ rescaledBorelSymbolHS (hgN_meas N) (hgN_bdd N) a s)
    (f := rescaledBorelSymbolHS hfk_meas hfk_bdd a s)
    (M := C)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun r ↦ by
      rw [rescaledBorelSymbolHS_apply, Complex.norm_real, Real.norm_eq_abs]
      exact hC (hN_ge N) _)
    (Eventually.of_forall fun r ↦ by
      simp_rw [rescaledBorelSymbolHS_apply]
      exact (Complex.continuous_ofReal.tendsto _).comp
        ((HelfferSjostrand.tendsto_iteratedDeriv_hsCutoff_mul_real k f ((r - a) / s)).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)))
    u
  rw [rescaledSpectralOp_eq_integral hX hfk_meas hfk_bdd hs]
  exact hconv.congr fun N ↦ congrArg (· u)
    (rescaledSpectralOp_eq_integral hX (hgN_meas N) (hgN_bdd N) hs).symm

/-- Operator-valued weighted Helffer–Sjöstrand iterated-resolvent representation for `1 ≤ k ≤ n`
and non-compactly supported `C^{n+2}` symbols with Japanese-bracket derivative integrability. -/
theorem helfferSjostrand_rescaledSpectralOp {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f)
    (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M)
    (hf_int : ∀ j ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((j : ℤ) - 2) * |iteratedDeriv j f x|))
    (a : ℝ) {s : ℝ} (hs : 0 < s) :
    -(1 / (Real.pi : ℂ)) •
        ∫ q : ℝ × ℝ,
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) (fun t : ℝ ↦ (f t : ℂ)) q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))
            ∂(volume.prod volume) =
      ((Nat.factorial k : ℂ)⁻¹) • rescaledSpectralOp X hX (iteratedDeriv k f) a s := by
  set fC : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hfC : ContDiff ℝ (n + 2) fC := Complex.ofRealCLM.contDiff.comp hf
  have hkm : k + 1 ≤ n + 1 := Nat.add_le_add_right hkn 1
  have hfC_int_k : ∀ j ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦
        HelfferSjostrand.japScalar x ^ ((j : ℤ) - (k : ℤ) - 1) * ‖iteratedDeriv j fC x‖) := by
    intro j hj
    have hj_le : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    refine (hfC_int_of_real hf_int j hj).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((HelfferSjostrand.continuous_japScalar.zpow₀ _
        fun x ↦ Or.inl (HelfferSjostrand.japScalar_ne_zero x)).mul
        (hfC.continuous_iteratedDeriv j hj_le).norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (HelfferSjostrand.japScalar_pos x).le _)
        (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (HelfferSjostrand.japScalar_zpow_mono (by omega) x) (norm_nonneg _)
  have hint_f :=
    HelfferSjostrand.integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow hkm hfC hfC_int_k
  have hint_op_f := integrable_dbarWeighted_smul_rescaledResolvent_pow hX hfC hint_f a hs
  let fN : ℕ → ℝ → ℝ := fun N t ↦ f t * HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1))
  let fNC : ℕ → ℝ → ℂ := fun N t ↦ (fN N t : ℂ)
  let LHS : (ℝ → ℂ) → E →L[ℂ] E := fun g ↦
    -(1 / (Real.pi : ℂ)) •
      ∫ q : ℝ × ℝ,
        HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) g q.1 q.2 •
          (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))
          ∂(volume.prod volume)
  have hLHS_tend : Tendsto (fun N : ℕ ↦ LHS (fNC N)) atTop (𝓝 (LHS fC)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend_int :=
      (HelfferSjostrand.tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub_general
        hkm hfC hfC_int_k HelfferSjostrand.hsCutoff_contDiff
        HelfferSjostrand.hasCompactSupport_hsCutoff
        (fun _ hx ↦ HelfferSjostrand.hsCutoff_eq_one_of_abs_le_one (abs_le.mpr hx))
        HelfferSjostrand.hsCutoff_nonneg HelfferSjostrand.hsCutoff_le_one).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hupper : Tendsto
        (fun N : ℕ ↦ (Real.pi)⁻¹ *
          ∫ q : ℝ × ℝ,
            ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1)
                (fun x : ℝ ↦
                  fC x * (HelfferSjostrand.hsCutoff (x / ((N : ℝ) + 1)) : ℂ) - fC x)
                q.1 q.2‖ * |q.2|⁻¹ ^ (k + 1) ∂(volume.prod volume))
        atTop (𝓝 0) := by
      simpa using htend_int.const_mul (Real.pi)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hfN_cs := hsCutoff_approx_cd_and_supp hf N
    have hfNC_cd : ContDiff ℝ (n + 2) (fNC N) := Complex.ofRealCLM.contDiff.comp hfN_cs.1
    have hfNC_supp : HasCompactSupport (fNC N) := hfN_cs.2.comp_left Complex.ofReal_zero
    have hint_N := integrable_dbarWeighted_smul_rescaledResolvent_pow hX hfNC_cd
      (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
        hkm hfNC_cd hfNC_supp) a hs
    let diffSym : ℝ → ℂ :=
      fun t ↦ fC t * (HelfferSjostrand.hsCutoff (t / ((N : ℝ) + 1)) : ℂ) - fC t
    have hdiff_eq : diffSym = fun t ↦ fNC N t - fC t := by ext t; simp [diffSym, fNC, fN, fC]
    have hdiff_cd : ContDiff ℝ (n + 2) diffSym := hdiff_eq ▸ hfNC_cd.sub hfC
    have hint_diff_norm : Integrable
        (fun q : ℝ × ℝ ↦
          ‖HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) diffSym q.1 q.2‖ *
            |q.2|⁻¹ ^ (k + 1))
        ((volume : Measure ℝ).prod volume) := by
      have hint_NC :=
        integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
          hkm hfNC_cd hfNC_supp
      refine (hint_NC.add hint_f).mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · exact ((HelfferSjostrand.continuous_dbarWeightedAlmostAnalyticExt
            hdiff_cd).norm.measurable.mul
          (continuous_snd.abs.measurable.inv.pow_const (k + 1))).aestronglyMeasurable
      · have hsub_dbar : HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) diffSym q.1 q.2 =
            HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) (fNC N) q.1 q.2 -
              HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) fC q.1 q.2 := by
          rw [← HelfferSjostrand.dbarWeightedAlmostAnalyticExt_sub hfNC_cd hfC, ← hdiff_eq]
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity)), hsub_dbar]
        dsimp only [Pi.add_apply]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
    have hint_diff_op :=
      integrable_dbarWeighted_smul_rescaledResolvent_pow hX hdiff_cd hint_diff_norm a hs
    have hdiff_lhs : LHS (fNC N) - LHS fC =
        -(1 / (Real.pi : ℂ)) • ∫ q : ℝ × ℝ,
          HelfferSjostrand.dbarWeightedAlmostAnalyticExt (n + 1) diffSym q.1 q.2 •
            (rescaledResolvent X hX a s ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ (k + 1))
            ∂(volume.prod volume) := by
      dsimp only [LHS]
      rw [← smul_sub, ← integral_sub hint_N hint_op_f]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_); dsimp only
      rw [← sub_smul, ← HelfferSjostrand.dbarWeightedAlmostAnalyticExt_sub hfNC_cd hfC,
        ← hdiff_eq]
    rw [hdiff_lhs, norm_smul,
      show ‖-(1 / (Real.pi : ℂ))‖ = (Real.pi)⁻¹ by
        rw [norm_neg, norm_div, norm_one, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, one_div]]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
      (inv_nonneg.mpr Real.pi_pos.le)
    refine integral_mono_ae hint_diff_op.norm hint_diff_norm ?_
    filter_upwards [ae_snd_ne_zero] with q hq
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_rescaledResolvent_pow_le hX hs q hq (k + 1))
      (norm_nonneg _)
  ext u
  have h1 : Tendsto (fun N : ℕ ↦ LHS (fNC N) u) atTop (𝓝 (LHS fC u)) :=
    ((ContinuousLinearMap.apply ℂ E u).continuous.tendsto _).comp hLHS_tend
  have hk_cd : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by
    exact_mod_cast (by omega : k ≤ n + 2)
  have h2 : Tendsto
      (fun N : ℕ ↦
        (((Nat.factorial k : ℂ)⁻¹) • rescaledSpectralOp X hX (iteratedDeriv k (fN N)) a s) u)
      atTop
      (𝓝 ((((Nat.factorial k : ℂ)⁻¹) • rescaledSpectralOp X hX (iteratedDeriv k f) a s) u)) := by
    simp_rw [_root_.smul_apply]
    exact (tendsto_rescaledSpectralOp_hsCutoff_apply hX (hf.of_le hk_cd)
      (fun j hj ↦ exists_bound_iteratedDeriv_le_of_hyp hf hf_bdd hf_int (by omega))
      a hs u).const_smul _
  have heqN : ∀ N : ℕ, LHS (fNC N) u =
      (((Nat.factorial k : ℂ)⁻¹) • rescaledSpectralOp X hX (iteratedDeriv k (fN N)) a s) u :=
    fun N ↦ congrArg (· u) (helfferSjostrand_rescaledSpectralOp_of_hasCompactSupport
      hkm hX (hsCutoff_approx_cd_and_supp hf N).1 (hsCutoff_approx_cd_and_supp hf N).2 a hs)
  simp_rw [heqN] at h1
  exact tendsto_nhds_unique h1 h2

end OperatorHelfferSjostrand

end LinearPMap

namespace HelfferSjostrand

/-- Compactly supported `C^{n+2}` real symbols automatically satisfy both uniform boundedness and
Japanese-bracket derivative integrability of all orders `0 ≤ k ≤ n + 2`. -/
theorem hasCompactSupport_bdd_and_integrable_japScalar {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 2) f) (hsupp : HasCompactSupport f) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M) ∧
      ∀ k ∈ Finset.range (n + 3),
        Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * |iteratedDeriv k f x|) := by
  obtain ⟨M₀, hM₀⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
  refine ⟨⟨max M₀ 0, le_max_right _ _, fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ (Set.mem_range_self x) : |f x| ≤ M₀).trans
      (le_max_left _ _)⟩, fun k hk ↦ ?_⟩
  have hk_le : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by
    exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hc := (continuous_japScalar.zpow₀ ((k : ℤ) - 2)
    fun x ↦ Or.inl (japScalar_ne_zero x)).mul (hf.continuous_iteratedDeriv k hk_le).abs
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_)
  by_contra hx_not; apply hx
  have h0 : iteratedDeriv k f x = 0 := by
    rw [((notMem_tsupport_iff_eventuallyEq.mp hx_not).iteratedDeriv k).eq_of_nhds]; simp
  simp [h0]

end HelfferSjostrand
