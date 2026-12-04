module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DomainMollifier

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Twisted Morrey–Kohn–Hörmander A Priori Inequality and Localized Friedrichs Estimate

This module proves the Ohsawa–Takegoshi / Błocki twisted Morrey–Kohn–Hörmander a priori
inequality (`PaperLib.SeveralComplexVariables.twisted_apriori_l2_one`) and its localized
open-domain Friedrichs mollifier commutator extension
(`PaperLib.SeveralComplexVariables.cutoff_friedrichs_twisted_l2_estimate_on`).

Applying the unweighted degree-`(0, 1)` Morrey–Kohn–Hörmander identity
(`Complex.morrey_kohn_hormander_identity_one`) to the modified weight $\widetilde{\Phi} = \Phi -
\log \tau$ cancels $\tau^{-1} |\langle \partial \tau, f \rangle|^2$ identically between the
Levi form of $-\log \tau$ and the twisted formal adjoint $\vartheta_{\widetilde{\Phi}} f =
\vartheta_\Phi f - \tau^{-1} \langle \partial \tau, f \rangle$, leaving a clean Young-inequality
estimate with coupling $A > 0$.

## Main results

* `PaperLib.SeveralComplexVariables.twisted_apriori_l2_one`: twisted Morrey–Kohn–Hörmander
  a priori inequality for compactly supported `C²` `(0, 1)`-forms.
* `PaperLib.SeveralComplexVariables.cutoff_friedrichs_twisted_l2_estimate_on`: localized
  Friedrichs mollifier twisted `L²` commutator estimate on an open domain `D`.

## References

* Z. Błocki, *Suita conjecture and the Ohsawa–Takegoshi extension theorem*, Invent. Math. **193**
  (2013), 149–158.
* B.-Y. Chen, *A simple proof of the Ohsawa–Takegoshi extension theorem*, arXiv:1105.2430 (2011).
-/

public section

noncomputable section

open Complex ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory
  Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

namespace PaperLib.SeveralComplexVariables

/-! ### 1. Twisted Morrey–Kohn–Hörmander A Priori Inequality -/

section TwistedApriori

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma norm_wirtingerDeriv_ofReal_sq {τ : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hτ : DifferentiableAt ℝ τ z) (v : ι → ℂ) :
    ‖TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z v‖ ^ 2 =
      (fderiv ℝ τ z v ^ 2 + fderiv ℝ τ z (I • v) ^ 2) / 4 := by
  have hfd : HasFDerivAt (fun y ↦ (τ y : ℂ)) (ofRealCLM.comp (fderiv ℝ τ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hτ.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, hfd.fderiv]
  set a : ℝ := fderiv ℝ τ z v
  set b : ℝ := fderiv ℝ τ z (I • v)
  have hval : (2 : ℂ)⁻¹ • ((ofRealCLM.comp (fderiv ℝ τ z)) v -
      I • (ofRealCLM.comp (fderiv ℝ τ z)) (I • v)) = ⟨a / 2, -(b / 2)⟩ := by
    apply Complex.ext <;> simp [a, b] <;> ring
  rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp only
  ring

private lemma wirtingerDeriv_apply_eq_sum {g : (ι → ℂ) → ℂ} {z : ι → ℂ} (v : ι → ℂ) :
    TauCeti.wirtingerDeriv g z v =
      ∑ j : ι, TauCeti.wirtingerDeriv g z (Pi.single j 1) * v j := by
  have hv : v = ∑ j : ι, v j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma re_leviForm_sub_log {Φ τ : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hτ : ContDiffAt ℝ 2 τ z) (hτ_pos : 0 < τ z) (v : ι → ℂ) :
    τ z * (TauCeti.leviForm (fun y ↦ Φ y - Real.log (τ y)) z v v).re =
      τ z * (TauCeti.leviForm Φ z v v).re - (TauCeti.leviForm τ z v v).re +
        (τ z)⁻¹ * ‖∑ j : ι, TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) *
          v j‖ ^ 2 := by
  have hlog_c2 : ContDiffAt ℝ 2 Real.log (τ z) :=
    (Real.contDiffAt_log.mpr hτ_pos.ne').of_le le_top
  have hlogτ_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.log (τ y)) z := hlog_c2.comp z hτ
  have hsub_levi :
      TauCeti.leviForm (fun y ↦ Φ y - Real.log (τ y)) z =
        TauCeti.leviForm Φ z - TauCeti.leviForm (fun y ↦ Real.log (τ y)) z := by
    have heq : (fun y ↦ Φ y - Real.log (τ y)) = Φ + -(fun y ↦ Real.log (τ y)) := by
      ext y; simp [sub_eq_add_neg]
    rw [heq, TauCeti.leviForm_add hΦ (g := -fun y ↦ Real.log (τ y)) hlogτ_c2.neg,
      TauCeti.leviForm_neg, sub_eq_add_neg]
  have hd1 : deriv Real.log (τ z) = (τ z)⁻¹ := Real.deriv_log (τ z)
  have hd2 : iteratedDeriv 2 Real.log (τ z) = -((τ z) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv Real.log =ᶠ[𝓝 (τ z)] fun t : ℝ ↦ t⁻¹ :=
      Filter.mem_of_superset (isOpen_ne.mem_nhds hτ_pos.ne') fun t _ ↦ Real.deriv_log t
    rw [hev.deriv_eq, deriv_inv]
  have hlog_levi :
      (TauCeti.leviForm (fun y ↦ Real.log (τ y)) z v v).re =
        (τ z)⁻¹ * (TauCeti.leviForm τ z v v).re -
          ((τ z) ^ 2)⁻¹ * ‖TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z v‖ ^ 2 := by
    change (TauCeti.leviForm (Real.log ∘ τ) z v v).re = _
    rw [TauCeti.re_leviForm_apply,
      TauCeti.fderiv_fderiv_scalar_comp_apply hlog_c2 hτ,
      TauCeti.fderiv_fderiv_scalar_comp_apply hlog_c2 hτ,
      hd1, hd2, norm_wirtingerDeriv_ofReal_sq (hτ.differentiableAt (by norm_num)) v,
      TauCeti.re_leviForm_apply]
    simp only [smul_eq_mul]
    ring
  rw [hsub_levi, LinearMap.sub_apply, LinearMap.sub_apply, Complex.sub_re, hlog_levi,
    ← wirtingerDeriv_apply_eq_sum]
  field_simp [hτ_pos.ne']
  ring

private lemma weightedDelBarAdjOne_sub_log {Φ τ : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hΦ : DifferentiableAt ℝ Φ z) (hτ : DifferentiableAt ℝ τ z) (hτ_pos : 0 < τ z)
    (f : ι → (ι → ℂ) → ℂ) :
    Complex.weightedDelBarAdjOne (fun y ↦ Φ y - Real.log (τ y)) f z =
      Complex.weightedDelBarAdjOne Φ f z -
        ((τ z : ℂ)⁻¹) *
          ∑ j : ι, TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) * f j z := by
  have hd_sub (j : ι) :
      TauCeti.wirtingerDeriv (fun y ↦ ((Φ y - Real.log (τ y) : ℝ) : ℂ)) z (Pi.single j 1) =
        TauCeti.wirtingerDeriv (fun y ↦ (Φ y : ℂ)) z (Pi.single j 1) -
          ((τ z : ℂ)⁻¹) * TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) := by
    have hlog_fd : HasFDerivAt (Real.log ∘ τ) ((τ z)⁻¹ • fderiv ℝ τ z) z :=
      (Real.hasDerivAt_log hτ_pos.ne').comp_hasFDerivAt z hτ.hasFDerivAt
    have hsub_fd : HasFDerivAt (fun y ↦ ((Φ y - Real.log (τ y) : ℝ) : ℂ))
        (ofRealCLM.comp (fderiv ℝ Φ z - (τ z)⁻¹ • fderiv ℝ τ z)) z :=
      ofRealCLM.hasFDerivAt.comp z (hΦ.hasFDerivAt.sub hlog_fd)
    have hΦ_fd : HasFDerivAt (fun y ↦ (Φ y : ℂ)) (ofRealCLM.comp (fderiv ℝ Φ z)) z :=
      ofRealCLM.hasFDerivAt.comp z hΦ.hasFDerivAt
    have hτ_fd : HasFDerivAt (fun y ↦ (τ y : ℂ)) (ofRealCLM.comp (fderiv ℝ τ z)) z :=
      ofRealCLM.hasFDerivAt.comp z hτ.hasFDerivAt
    rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
      hsub_fd.fderiv, hΦ_fd.fderiv, hτ_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ofRealCLM_apply,
      smul_eq_mul, ofReal_sub, ofReal_mul, ofReal_inv]
    ring
  rw [Complex.weightedDelBarAdjOne_def, Complex.weightedDelBarAdjOne_def]
  simp only [Complex.twistedWirtingerDeriv_def, hd_sub, sub_mul, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma twisted_young_cancel {τ A : ℝ} (hτ : 0 < τ) (hA : 0 < A) (W S : ℂ) :
    τ * ‖W - (τ : ℂ)⁻¹ * S‖ ^ 2 - τ⁻¹ * ‖S‖ ^ 2 ≤ (τ + A) * ‖W‖ ^ 2 + A⁻¹ * ‖S‖ ^ 2 := by
  have h1 : ‖W - (τ : ℂ)⁻¹ * S‖ ^ 2 =
      ‖W‖ ^ 2 - 2 * τ⁻¹ * (conj W * S).re + (τ ^ 2)⁻¹ * ‖S‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp only [Complex.normSq_apply, mul_re, mul_im, inv_re, inv_im, ofReal_re, ofReal_im,
      conj_re, conj_im]
    field_simp [hτ.ne']
    ring
  have h2 : 0 ≤ A⁻¹ * ‖(A : ℂ) * W + S‖ ^ 2 := by positivity
  have h3 : ‖(A : ℂ) * W + S‖ ^ 2 = A ^ 2 * ‖W‖ ^ 2 + 2 * A * (conj W * S).re + ‖S‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    simp only [Complex.normSq_apply, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  rw [h3] at h2
  rw [h1]
  have halg1 : τ * (‖W‖ ^ 2 - 2 * τ⁻¹ * (conj W * S).re + (τ ^ 2)⁻¹ * ‖S‖ ^ 2) - τ⁻¹ * ‖S‖ ^ 2 =
      τ * ‖W‖ ^ 2 - 2 * (conj W * S).re := by
    field_simp [hτ.ne']; ring
  have halg2 : A⁻¹ * (A ^ 2 * ‖W‖ ^ 2 + 2 * A * (conj W * S).re + ‖S‖ ^ 2) =
      A * ‖W‖ ^ 2 + 2 * (conj W * S).re + A⁻¹ * ‖S‖ ^ 2 := by
    field_simp [hA.ne']
  rw [halg1]
  rw [halg2] at h2
  linarith

private lemma integrable_of_continuousOn_zero_outside {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {g : E → ℝ}
    (hg_cont : ContinuousOn g U) (hg0 : ∀ z, z ∉ K → g z = 0) : Integrable g μ := by
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hg_cont.continuousAt (hU.mem_nhds hz)
    · have hnot : z ∉ K := fun hm ↦ hz (hKU hm)
      have hev : g =ᶠ[𝓝 z] 0 :=
        Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hnot) fun y hy ↦ hg0 y hy
      exact continuousAt_const.congr hev.symm
  exact hgc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hg0)

/-- **Twisted Morrey–Kohn–Hörmander a priori inequality in degree `(0, 1)`.**
For open `U ⊆ ι → ℂ`, `C²` weight `Φ` and positive `C²` twist `τ` on `U`, positive continuous
`A` on `U`, and continuous coordinate curvature lower bounds `c : ι → (ι → ℂ) → ℝ` satisfying
`∑ j, c j z * ‖v j‖² + (A z)⁻¹ * ‖∑ j, (∂_j τ)(z) * v j‖² ≤ τ z * Re L_Φ(z)(v,v) - Re L_τ(z)(v,v)`,
every compactly supported `C²` `(0, 1)`-form `f` with supports in `U` satisfies the twisted
Bochner–Kodaira energy estimate. -/
theorem twisted_apriori_l2_one [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U)
    {Φ τ A : (ι → ℂ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U) (hτ : ContDiffOn ℝ 2 τ U)
    (hτ_pos : ∀ z ∈ U, 0 < τ z) (hA : ContinuousOn A U) (hA_pos : ∀ z ∈ U, 0 < A z)
    {c : ι → (ι → ℂ) → ℝ} (hc : ∀ j, ContinuousOn (c j) U)
    (hlevi : ∀ z ∈ U, ∀ v : ι → ℂ,
      ∑ j : ι, c j z * ‖v j‖ ^ 2 +
          (A z)⁻¹ * ‖∑ j : ι, TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) *
            v j‖ ^ 2 ≤
        τ z * (TauCeti.leviForm Φ z v v).re - (TauCeti.leviForm τ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) (hfs : ∀ j, tsupport (f j) ⊆ U) :
    ∫ z, (∑ j : ι, c j z * ‖f j z‖ ^ 2) * Real.exp (-Φ z) ∂μ ≤
      (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
          ∫ z, ‖TauCeti.conjWirtingerDeriv (f k) z (Pi.single j 1) -
              TauCeti.conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 *
            (τ z * Real.exp (-Φ z)) ∂μ +
        ∫ z, ‖Complex.weightedDelBarAdjOne Φ f z‖ ^ 2 * ((τ z + A z) * Real.exp (-Φ z)) ∂μ := by
  let Φt : (ι → ℂ) → ℝ := fun z ↦ Φ z - Real.log (τ z)
  have hΦt_c2 : ContDiffOn ℝ 2 Φt U := hΦ.sub (hτ.log fun z hz ↦ (hτ_pos z hz).ne')
  have hmkh := Complex.morrey_kohn_hormander_identity_one (μ := μ) hU hΦt_c2 hf hfc hfs
  let K : Set (ι → ℂ) := ⋃ j : ι, tsupport (f j)
  have hK_cpt : IsCompact K := isCompact_iUnion hfc
  have hK_sub : K ⊆ U := iUnion_subset hfs
  have hf_zero_outside {z : ι → ℂ} (hz : z ∉ K) (j : ι) : f j z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (mem_iUnion.2 ⟨j, hm⟩)
  have hexp_eq {z : ι → ℂ} (hz : z ∈ U) : Real.exp (-Φt z) = τ z * Real.exp (-Φ z) := by
    rw [show -Φt z = Real.log (τ z) + (-Φ z) by dsimp [Φt]; ring, Real.exp_add,
      Real.exp_log (hτ_pos z hz)]
  have hW_zero {φ' : (ι → ℂ) → ℝ} {z : ι → ℂ} (hz : z ∉ K) :
      Complex.weightedDelBarAdjOne φ' f z = 0 := by
    rw [Complex.weightedDelBarAdjOne_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (mem_iUnion.2 ⟨j, hm⟩)
    rw [Complex.twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds,
      TauCeti.wirtingerDeriv_apply]
    simp
  have hcurl_eq (j k : ι) :
      ∫ z, ‖TauCeti.conjWirtingerDeriv (f k) z (Pi.single j 1) -
            TauCeti.conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 * Real.exp (-Φt z) ∂μ =
        ∫ z, ‖TauCeti.conjWirtingerDeriv (f k) z (Pi.single j 1) -
            TauCeti.conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 *
          (τ z * Real.exp (-Φ z)) ∂μ := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K
    · rw [hexp_eq (hK_sub hz)]
    · have hk0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (mem_iUnion.2 ⟨k, hm⟩)
      have hj0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (mem_iUnion.2 ⟨j, hm⟩)
      simp [hk0.conjWirtingerDeriv_eq, hj0.conjWirtingerDeriv_eq]
  have hcont_wderiv {u : (ι → ℂ) → ℂ} (hu : ContDiffOn ℝ 2 u U) (v : ι → ℂ) :
      ContinuousOn (fun z ↦ TauCeti.wirtingerDeriv u z v) U := by
    have hfd : ContinuousOn (fderiv ℝ u) U :=
      (hu.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z v) U := hfd.clm_apply continuousOn_const
    have h2 : ContinuousOn (fun z ↦ fderiv ℝ u z (I • v)) U := hfd.clm_apply continuousOn_const
    exact ((h1.sub (h2.const_smul I)).const_smul (2 : ℂ)⁻¹).congr fun _ _ ↦ by
      simp [TauCeti.wirtingerDeriv_apply]
  have hW_cont {φ' : (ι → ℂ) → ℝ} (hφ' : ContDiffOn ℝ 2 φ' U) :
      ContinuousOn (Complex.weightedDelBarAdjOne φ' f) U := by
    have hterm (j : ι) : ContinuousOn (fun z ↦ Complex.twistedWirtingerDeriv φ' j (f j) z) U :=
      ((hcont_wderiv (hf j).contDiffOn (Pi.single j 1)).sub
        ((hcont_wderiv (ofRealCLM.contDiff.comp_contDiffOn hφ') (Pi.single j 1)).mul
          (hf j).continuous.continuousOn)).congr fun _ _ ↦ by
        simp [Complex.twistedWirtingerDeriv_def, Function.comp_def, ofRealCLM_apply]
    exact (continuousOn_finsetSum Finset.univ fun j _ ↦ hterm j).neg.congr fun _ _ ↦ by
      simp [Complex.weightedDelBarAdjOne_def]
  have hexpΦ_cont : ContinuousOn (fun z ↦ Real.exp (-Φ z)) U :=
    Real.continuous_exp.comp_continuousOn hΦ.continuousOn.neg
  have hexpΦt_cont : ContinuousOn (fun z ↦ Real.exp (-Φt z)) U :=
    Real.continuous_exp.comp_continuousOn hΦt_c2.continuousOn.neg
  have hlevi_cont : ContinuousOn
      (fun z ↦ (TauCeti.leviForm Φt z (fun j ↦ f j z) (fun j ↦ f j z)).re) U := by
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ Φt)) U := by
      have h1 : ContDiffOn ℝ 1 (fderiv ℝ Φt) U :=
        hΦt_c2.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact (h1.fderiv_of_isOpen hU (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hv_cont : Continuous (fun z : ι → ℂ ↦ fun j ↦ f j z) :=
      continuous_pi fun j ↦ (hf j).continuous
    have hA1 : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ Φt) z (fun j ↦ f j z) (fun j ↦ f j z)) U :=
      (h2.clm_apply hv_cont.continuousOn).clm_apply hv_cont.continuousOn
    have hA2 : ContinuousOn
        (fun z ↦ fderiv ℝ (fderiv ℝ Φt) z (I • fun j ↦ f j z) (I • fun j ↦ f j z)) U :=
      (h2.clm_apply (hv_cont.const_smul I).continuousOn).clm_apply
        (hv_cont.const_smul I).continuousOn
    exact ((hA1.add hA2).div_const 4).congr fun z _ ↦ by
      dsimp only [Pi.add_apply]; exact TauCeti.re_leviForm_apply _ _ _ _
  have hint_c : Integrable (fun z ↦ (∑ j : ι, c j z * ‖f j z‖ ^ 2) * Real.exp (-Φ z)) μ :=
    integrable_of_continuousOn_zero_outside hU hK_cpt hK_sub
      ((continuousOn_finsetSum Finset.univ fun j _ ↦
        (hc j).mul ((hf j).continuous.norm.pow 2).continuousOn).mul hexpΦ_cont)
      fun z hz ↦ by simp [hf_zero_outside hz]
  have hint_WΦ : Integrable (fun z ↦ ‖Complex.weightedDelBarAdjOne Φ f z‖ ^ 2 *
      ((τ z + A z) * Real.exp (-Φ z))) μ :=
    integrable_of_continuousOn_zero_outside hU hK_cpt hK_sub
      ((((hW_cont hΦ).norm.pow 2).mul ((hτ.continuousOn.add hA).mul hexpΦ_cont)))
      fun z hz ↦ by simp [hW_zero hz]
  have hint_WΦt : Integrable (fun z ↦ ‖Complex.weightedDelBarAdjOne Φt f z‖ ^ 2 *
      Real.exp (-Φt z)) μ :=
    integrable_of_continuousOn_zero_outside hU hK_cpt hK_sub
      (((hW_cont hΦt_c2).norm.pow 2).mul hexpΦt_cont)
      fun z hz ↦ by simp [hW_zero hz]
  have hint_levi : Integrable (fun z ↦
      (TauCeti.leviForm Φt z (fun j ↦ f j z) (fun j ↦ f j z)).re * Real.exp (-Φt z)) μ :=
    integrable_of_continuousOn_zero_outside hU hK_cpt hK_sub
      (hlevi_cont.mul hexpΦt_cont)
      fun z hz ↦ by
        have hv0 : (fun j : ι ↦ f j z) = 0 := funext (hf_zero_outside hz)
        simp [hv0]
  have hpt_le : ∀ z : ι → ℂ,
      (∑ j : ι, c j z * ‖f j z‖ ^ 2) * Real.exp (-Φ z) -
          ‖Complex.weightedDelBarAdjOne Φ f z‖ ^ 2 * ((τ z + A z) * Real.exp (-Φ z)) ≤
        (TauCeti.leviForm Φt z (fun j ↦ f j z) (fun j ↦ f j z)).re * Real.exp (-Φt z) -
          ‖Complex.weightedDelBarAdjOne Φt f z‖ ^ 2 * Real.exp (-Φt z) := fun z ↦ by
    by_cases hz : z ∈ K
    · have hzU : z ∈ U := hK_sub hz
      have hτz : 0 < τ z := hτ_pos z hzU
      have hAz : 0 < A z := hA_pos z hzU
      have hΦ_z : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hU.mem_nhds hzU)
      have hτ_z : ContDiffAt ℝ 2 τ z := hτ.contDiffAt (hU.mem_nhds hzU)
      set v : ι → ℂ := fun j ↦ f j z
      set S : ℂ := ∑ j : ι, TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) * v j
      set W : ℂ := Complex.weightedDelBarAdjOne Φ f z
      have hL := re_leviForm_sub_log hΦ_z hτ_z hτz v
      have hW_eq := weightedDelBarAdjOne_sub_log (hΦ_z.differentiableAt (by norm_num))
        (hτ_z.differentiableAt (by norm_num)) hτz f
      have hY := twisted_young_cancel hτz hAz W S
      have hcurv := hlevi z hzU v
      rw [hexp_eq hzU]
      have hcore :
          ∑ j : ι, c j z * ‖v j‖ ^ 2 - ‖W‖ ^ 2 * (τ z + A z) ≤
            (TauCeti.leviForm Φt z v v).re * τ z -
              ‖Complex.weightedDelBarAdjOne Φt f z‖ ^ 2 * τ z := by
        rw [show (TauCeti.leviForm Φt z v v).re * τ z =
            τ z * (TauCeti.leviForm Φt z v v).re by ring, hL,
          show ‖Complex.weightedDelBarAdjOne Φt f z‖ ^ 2 * τ z =
            τ z * ‖W - (τ z : ℂ)⁻¹ * S‖ ^ 2 by rw [hW_eq]; ring]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcore (Real.exp_nonneg (-Φ z))
      linarith
    · have hv0 : (fun j : ι ↦ f j z) = 0 := funext (hf_zero_outside hz)
      rw [hv0]
      simp [hf_zero_outside hz, hW_zero hz]
  have hint_le := integral_mono (hint_c.sub hint_WΦ) (hint_levi.sub hint_WΦt) hpt_le
  simp only [Pi.sub_apply] at hint_le
  rw [integral_sub hint_c hint_WΦ, integral_sub hint_levi hint_WΦt] at hint_le
  have hgrad_nn : 0 ≤ ∑ j : ι, ∑ k : ι,
      ∫ z, ‖TauCeti.conjWirtingerDeriv (f j) z (Pi.single k 1)‖ ^ 2 * Real.exp (-Φt z) ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  simp_rw [hcurl_eq] at hmkh
  linarith

end TwistedApriori

/-! ### 2. Open-Domain Cutoff Friedrichs Twisted Mollifier Estimate -/

section TwistedDomainMollifier

variable {ι : Type*}

private lemma continuous_dbar_of_c1 [Fintype ι] {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ TauCeti.conjWirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [TauCeti.conjWirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).add
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma continuous_wderiv_of_c1 [Fintype ι] {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ TauCeti.wirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [TauCeti.wirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).sub
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma hasCompactSupport_dbar [Fintype ι] {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ TauCeti.conjWirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change TauCeti.conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq,
      TauCeti.conjWirtingerDeriv_apply]
    simp

private lemma tsupport_dbar_subset [Fintype ι] {g : (ι → ℂ) → ℂ} (v : ι → ℂ) :
    tsupport (fun z ↦ TauCeti.conjWirtingerDeriv g z v) ⊆ tsupport g :=
  closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change TauCeti.conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq,
      TauCeti.conjWirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

private lemma hasCompactSupport_wderiv [Fintype ι] {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ TauCeti.wirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change TauCeti.wirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]
    simp

private lemma tendsto_integral_norm_sq_mul_weight' [MeasurableSpace (ι → ℂ)]
    [OpensMeasurableSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}
    {w : (ι → ℂ) → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {B : Set (ι → ℂ)} (hB : IsCompact B)
    {qm : ℕ → (ι → ℂ) → ℂ} {q₀ : (ι → ℂ) → ℂ} (hq₀ : MemLp q₀ 2 μ) (hqm : ∀ m, MemLp (qm m) 2 μ)
    (hsupp₀ : ∀ z, z ∉ B → q₀ z = 0) (hsuppm : ∀ m z, z ∉ B → qm m z = 0)
    (hlim : Tendsto (fun m ↦ eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ z, ‖qm m z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (Real.continuous_sqrt.comp hw).continuousOn
  let sw : (ι → ℂ) → ℝ := fun z ↦ √(w z)
  have hmul {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 μ) (hg0 : ∀ z, z ∉ B → g z = 0) :
      MemLp (fun z ↦ sw z • g z) 2 μ :=
    MemLp.of_le_mul (c := M) hg
      ((Real.continuous_sqrt.comp hw).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        by_cases hz : z ∈ B
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
        · simp [hg0 z hz])
  have hM0 : Tendsto (fun m ↦ ‖M‖ₑ * eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr eNorm_ne_top)
  have hlim_m :
      Tendsto (fun m ↦ eLpNorm ((fun z ↦ sw z • qm m z) - fun z ↦ sw z • q₀ z) 2 μ)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM0 (fun _ ↦ zero_le) fun m ↦ by
      rw [← eLpNorm_const_smul (c := M) (f := qm m - q₀)]
      refine eLpNorm_mono_ae ((hmul (hqm m) (hsuppm m)).sub (hmul hq₀ hsupp₀)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · simp only [Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self _)) (norm_nonneg _)
      · simp [hsuppm m z hz, hsupp₀ z hz]
  have hsq (g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ‖sw z • g z‖ ^ 2 = ‖g z‖ ^ 2 * w z := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 z),
      mul_comm]
  simpa only [hsq] using tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmul hq₀ hsupp₀)
    (fun m ↦ hmul (hqm m) (hsuppm m)) hlim_m

private lemma memLp_mul_of_memLp_restrict_of_zero_outside [MeasurableSpace (ι → ℂ)]
    [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} {D K : Set (ι → ℂ)} (hD : IsOpen D)
    {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D) (hK : IsCompact K) (hKD : K ⊆ D)
    {p a : (ι → ℂ) → ℂ}
    (hp : MemLp p 2 (Complex.expWeightMeasure (μ.restrict D) (D.indicator φ)))
    (ha : Continuous a) (ha0 : ∀ z, z ∉ K → a z = 0) :
    MemLp (fun z ↦ a z * p z) 2 μ ∧ tsupport (fun z ↦ a z * p z) ⊆ K := by
  obtain ⟨hp_meas, hp_l2⟩ := (Complex.memLp_two_expWeightMeasure_restrict_iff hD hφ).1 hp
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hK.bddAbove_image (hφ.mono hKD)
  have hap_eq : (fun z ↦ a z * p z) = D.indicator (fun z ↦ a z * p z) := by
    ext z
    by_cases hz : z ∈ D
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz, ha0 z fun hzK ↦ hz (hKD hzK)]
  have hap_meas : AEStronglyMeasurable (fun z ↦ a z * p z) μ := by
    rw [hap_eq]
    exact (aestronglyMeasurable_indicator_iff hD.measurableSet).2
      ((ha.aestronglyMeasurable.restrict).mul hp_meas)
  have hts : tsupport (fun z ↦ a z * p z) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [ha0 z hz0])) hK.isClosed
  refine ⟨(memLp_two_iff_integrable_sq_norm hap_meas).2 ?_, hts⟩
  have hdom : Integrable (D.indicator fun z ↦ Ma ^ 2 * Real.exp Mφ *
      (‖p z‖ ^ 2 * Real.exp (-φ z))) μ :=
    (integrable_indicator_iff hD.measurableSet).2 (hp_l2.const_mul (Ma ^ 2 * Real.exp Mφ))
  refine hdom.mono' (hap_meas.norm.pow 2) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · have hzD : z ∈ D := hKD hz
    rw [indicator_of_mem hzD, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hexp1 : 1 ≤ Real.exp Mφ * Real.exp (-φ z) :=
      Real.exp_add Mφ (-φ z) ▸ Real.one_le_exp (by linarith [hMφ ⟨z, hz, rfl⟩])
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMa z hz) 2)
      (sq_nonneg ‖p z‖), le_mul_of_one_le_right (by positivity : 0 ≤ Ma ^ 2 * ‖p z‖ ^ 2) hexp1]
  · simp only [ha0 z hz, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    by_cases hzD : z ∈ D
    · rw [indicator_of_mem hzD]; positivity
    · rw [indicator_of_notMem hzD]

variable [Fintype ι]

private lemma fderiv_ofReal_sub_apply' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ) (x y w : ι → ℂ) :
    fderiv ℝ (fun t ↦ (κ (x - t) : ℂ)) y w = -(fderiv ℝ κ (x - y) w : ℂ) := by
  have hd : HasFDerivAt (fun t ↦ κ (x - t)) (-fderiv ℝ κ (x - y)) y :=
    ((hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by ext; simp)
  exact (DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp y hd).fderiv w).trans (by simp)

variable [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}

private lemma integrable_fderiv_sub_smul' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (x w : ι → ℂ) :
    Integrable (fun y ↦ fderiv ℝ κ (x - y) w • F y) μ :=
  hF.integrable_smul_left_of_hasCompactSupport
    (((hκ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id))
    (HasCompactSupport.of_support_subset_isCompact
      ((hκc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)) fun _ hy ↦ by_contra fun hy0 ↦
        hy (by simp [show fderiv ℝ κ (x - _) = 0 from
          (notMem_tsupport_iff_eventuallyEq.1 hy0).self_of_nhds]))

variable [μ.IsAddHaarMeasure]

private def mollR (μ : Measure (ι → ℂ)) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  (ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).normed μ ⋆[lsmul ℝ ℝ, μ] F

private def mollKernR (μ : Measure (ι → ℂ)) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (x y : ι → ℂ) : ℂ :=
  ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).normed μ (x - y) : ℂ)

private lemma contDiff_mollR {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) : ContDiff ℝ ∞ (mollR μ hδ m F) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := (⊤ : ℕ∞))) hF

private lemma tsupport_mollR_subset {δ : ℝ} (hδ : 0 < δ) {K : Set (ι → ℂ)} {q : (ι → ℂ) → ℂ}
    (hq : tsupport q ⊆ K) (m : ℕ) : tsupport (mollR μ hδ m q) ⊆ cthickening δ K := fun _ hz ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1
    ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).tsupport_normed_convolution_subset
      (μ := μ) (g := q) hz)
  rw [mem_closedBall_zero_iff, ContDiffBump.rOut_shrinking] at ha
  refine mem_cthickening_of_dist_le _ b _ _ (hq hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ha.trans (div_le_self hδ.le (by simp))

private lemma tendsto_eLpNorm_mollR_sub {δ : ℝ} (hδ : 0 < δ) {q : (ι → ℂ) → ℂ} (hq : MemLp q 2 μ) :
    Tendsto (fun m ↦ eLpNorm (mollR μ hδ m q - q) 2 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_normed_convolution_sub (mu := μ) (p := 2) (by norm_num)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ι → ℂ)) hδ) hq

private lemma contDiff_hasCompactSupport_mollKernR {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (x : ι → ℂ) :
    ContDiff ℝ ∞ (mollKernR μ hδ m x) ∧ HasCompactSupport (mollKernR μ hδ m x) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m
  ⟨ofRealCLM.contDiff.comp
      ((ρ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)),
    (ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left ofReal_zero⟩

private lemma mollR_eq_integral {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (F : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    mollR μ hδ m F x = ∫ y, F y * mollKernR μ hδ m x y ∂μ := by
  rw [mollR, ← convolution_flip, convolution_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [mollKernR, flip_apply, lsmul_apply, real_smul]; ring)

private lemma fderiv_combo_mollR {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ}
    (hF : LocallyIntegrable F μ) (s : ℂ) (m : ℕ) (x v : ι → ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (mollR μ hδ m F) x v + s • fderiv ℝ (mollR μ hδ m F) x (I • v)) =
      -∫ y, F y * ((2 : ℂ)⁻¹ • (fderiv ℝ (mollKernR μ hδ m x) y v +
        s • fderiv ℝ (mollKernR μ hδ m x) y (I • v))) ∂μ := by
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m
  let κ := ρ.normed μ
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ : ContDiff ℝ ∞ κ := ρ.contDiff_normed (n := (⊤ : ℕ∞))
  have hfd (w : ι → ℂ) : fderiv ℝ (mollR μ hδ m F) x w = ∫ y, fderiv ℝ κ (x - y) w • F y ∂μ := by
    rw [mollR, ← convolution_flip,
      (hκc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hF (hκ.of_le (by simp)) x).fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ).flip hF (hκc.fderiv ℝ)
        (hκ.continuous_fderiv (by simp)) x w]
    rfl
  have hi := integrable_fderiv_sub_smul' (μ := μ) hκ hκc hF x
  rw [hfd v, hfd (I • v), ← integral_smul s,
    ← integral_add (hi v) (show Integrable (fun y ↦ s • (fderiv ℝ κ (x - y) (I • v) • F y)) μ
      from (hi (I • v)).smul s), ← integral_smul (2 : ℂ)⁻¹, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [show mollKernR μ hδ m x = fun t ↦ (κ (x - t) : ℂ) from rfl]
  simp only [fderiv_ofReal_sub_apply' hκ x y, real_smul, smul_eq_mul]
  ring

private lemma tendsto_integral_norm_sq_mul_mollR {δ : ℝ} (hδ : 0 < δ) {w : (ι → ℂ) → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {K : Set (ι → ℂ)} (hK : IsCompact K)
    {q : (ι → ℂ) → ℂ} (hq_l2 : MemLp q 2 μ) (hq_supp : tsupport q ⊆ K) :
    Tendsto (fun m ↦ ∫ z, ‖mollR μ hδ m q z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q z‖ ^ 2 * w z ∂μ)) := by
  have hB1_cpt : IsCompact (cthickening δ K) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hconv_B (m : ℕ) (z : ι → ℂ) (hz : z ∉ cthickening δ K) : mollR μ hδ m q z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollR_subset hδ hq_supp m hm)
  exact tendsto_integral_norm_sq_mul_weight' hw hw0 hB1_cpt hq_l2
    (fun m ↦ (contDiff_mollR hδ (hq_l2.locallyIntegrable (by norm_num)) m).continuous
      |>.memLp_of_hasCompactSupport (HasCompactSupport.intro hB1_cpt (hconv_B m)))
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (self_subset_cthickening K (hq_supp hm)))
    hconv_B (tendsto_eLpNorm_mollR_sub hδ hq_l2)

omit [Fintype ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] in
private lemma continuous_indicator_mul_cutoff {D : Set (ι → ℂ)} (hD : IsOpen D)
    {ζ : (ι → ℂ) → ℝ} (hζ_cont : Continuous ζ) (hζ_sub : tsupport ζ ⊆ D)
    {u : (ι → ℂ) → ℝ} (hu : ContinuousOn u D) :
    Continuous (D.indicator fun z ↦ ζ z * u z) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z ∈ D
  · have hev : (D.indicator fun t ↦ ζ t * u t) =ᶠ[𝓝 z] fun y ↦ ζ y * u y :=
      Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
    exact (hζ_cont.continuousAt.mul (hu.continuousAt (hD.mem_nhds hz))).congr hev.symm
  · have hnot : z ∉ tsupport ζ := fun hm ↦ hz (hζ_sub hm)
    have hev : (D.indicator fun t ↦ ζ t * u t) =ᶠ[𝓝 z] 0 :=
      Filter.mem_of_superset (notMem_tsupport_iff_eventuallyEq.1 hnot) fun y hy ↦ by
        change D.indicator (fun t ↦ ζ t * u t) y = 0
        by_cases hyD : y ∈ D
        · have hy0 : ζ y = 0 := hy
          rw [indicator_of_mem hyD, hy0, zero_mul]
        · exact indicator_of_notMem hyD _
    exact continuousAt_const.congr hev.symm

variable [DecidableEq ι]

private def dbarC (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv u z (Pi.single j 1)

private def wderivC (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) : ℂ :=
  TauCeti.wirtingerDeriv u z (Pi.single j 1)

private lemma dbarC_mollR_eq {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    dbarC (mollR μ hδ m F) j x = -∫ y, F y * dbarC (mollKernR μ hδ m x) j y ∂μ := by
  simpa only [dbarC, TauCeti.conjWirtingerDeriv_apply] using
    fderiv_combo_mollR hδ hF I m x (Pi.single j 1)

private lemma wderivC_mollR_eq {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    wderivC (mollR μ hδ m F) j x = -∫ y, F y * wderivC (mollKernR μ hδ m x) j y ∂μ := by
  simpa only [wderivC, TauCeti.wirtingerDeriv_apply, sub_eq_add_neg, neg_smul] using
    fderiv_combo_mollR hδ hF (-I) m x (Pi.single j 1)

/-- **Open-domain cutoff Friedrichs mollifier twisted `L²` inequality**: localized Friedrichs
mollification version of `twisted_apriori_l2_one` for distributionally `∂̄`-closed weighted `L²`
`(0, 1)`-forms `g` multiplied by a compactly supported smooth cutoff `χ` in `D`. -/
theorem cutoff_friedrichs_twisted_l2_estimate_on {D : Set (ι → ℂ)} (hD : IsOpen D)
    {Φ τ A : (ι → ℂ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ D) (hτ : ContDiffOn ℝ 2 τ D)
    (hτ_pos : ∀ z ∈ D, 0 < τ z) (hA : ContinuousOn A D) (hA_pos : ∀ z ∈ D, 0 < A z)
    {c : ι → (ι → ℂ) → ℝ} (hc : ∀ j, ContinuousOn (c j) D) (hc_nn : ∀ j, ∀ z ∈ D, 0 ≤ c j z)
    (hlevi : ∀ z ∈ D, ∀ v : ι → ℂ,
      ∑ j : ι, c j z * ‖v j‖ ^ 2 +
          (A z)⁻¹ * ‖∑ j : ι, TauCeti.wirtingerDeriv (fun y ↦ (τ y : ℂ)) z (Pi.single j 1) *
            v j‖ ^ 2 ≤
        τ z * (TauCeti.leviForm Φ z v v).re - (TauCeti.leviForm τ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_mem : ∀ j, MemLp (g j) 2 (Complex.expWeightMeasure (μ.restrict D) (D.indicator Φ)))
    (hg_closed : Complex.IsWeakDelBarClosedOn μ D g)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ D)
    (hχθ_mem : MemLp (fun z ↦ (χ z : ℂ) * θ z) 2 μ)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
      ∑ j : ι, ∫ z in D, conj (TauCeti.conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-Φ z) ∂μ =
        ∫ z in D, conj (w z) * θ z * Real.exp (-Φ z) ∂μ) :
    IntegrableOn (fun z ↦ (∑ j : ι, c j z * ‖χ z • g j z‖ ^ 2) * Real.exp (-Φ z)) D μ ∧
      ∫ z in D, (∑ j : ι, c j z * ‖χ z • g j z‖ ^ 2) * Real.exp (-Φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z in D, ‖TauCeti.conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                TauCeti.conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              (τ z * Real.exp (-Φ z)) ∂μ +
          ∫ z in D, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, TauCeti.wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            ((τ z + A z) * Real.exp (-Φ z)) ∂μ := by
  let K0 : Set (ι → ℂ) := tsupport χ
  have hK0_cpt : IsCompact K0 := hχ_cpt
  obtain ⟨r, hr, hrD⟩ := hK0_cpt.exists_cthickening_subset_open hD hχ_sub
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let K1 : Set (ι → ℂ) := cthickening δ K0
  have hK1_cpt : IsCompact K1 :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK0_cpt.isBounded.cthickening
  have hK1_sub : K1 ⊆ D := (cthickening_mono (by dsimp [δ]; linarith : δ ≤ r) K0).trans hrD
  have hK0_sub_K1 : K0 ⊆ K1 := self_subset_cthickening K0
  obtain ⟨ζ, hζ_sm, hζ_range, hζ_one, _, hζ_sub⟩ := hK1_cpt.exists_contDiff_cutoff hD hK1_sub
  have hζ_01 (z : ι → ℂ) : 0 ≤ ζ z ∧ ζ z ≤ 1 := hζ_range (mem_range_self z)
  let Φg : (ι → ℂ) → ℝ := fun z ↦ ζ z * Φ z
  have hΦg_sm : ContDiff ℝ 2 Φg :=
    hΦ.contDiff_smul_of_tsupport_subset hD (hζ_sm.of_le (by simp)).contDiffOn hζ_sub
  have hΦg_ev {z : ι → ℂ} (hz : z ∈ K1) : Φg =ᶠ[𝓝 z] Φ :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds (hζ_one hz)) fun y hy ↦ by
      have hy1 : ζ y = 1 := interior_subset hy
      simp [Φg, hy1]
  have hΦg_eq {z : ι → ℂ} (hz : z ∈ K1) : Φg z = Φ z := (hΦg_ev hz).self_of_nhds
  let cg (j : ι) : (ι → ℂ) → ℝ := D.indicator fun z ↦ ζ z * c j z
  have hcg_cont (j : ι) : Continuous (cg j) :=
    continuous_indicator_mul_cutoff hD hζ_sm.continuous hζ_sub (hc j)
  have hcg_nn (j : ι) (z : ι → ℂ) : 0 ≤ cg j z := by
    dsimp only [cg]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact mul_nonneg (hζ_01 z).1 (hc_nn j z hz)
    · rw [indicator_of_notMem hz]
  have hcg_eq (j : ι) {z : ι → ℂ} (hz : z ∈ K1) : cg j z = c j z := by
    have h1 : ζ z = 1 := interior_subset (hζ_one hz)
    simp [cg, indicator_of_mem (hK1_sub hz), h1]
  let τg : (ι → ℂ) → ℝ := D.indicator fun z ↦ ζ z * τ z
  have hτg_cont : Continuous τg :=
    continuous_indicator_mul_cutoff hD hζ_sm.continuous hζ_sub hτ.continuousOn
  have hτg_nn (z : ι → ℂ) : 0 ≤ τg z := by
    dsimp only [τg]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact mul_nonneg (hζ_01 z).1 (hτ_pos z hz).le
    · rw [indicator_of_notMem hz]
  have hτg_eq {z : ι → ℂ} (hz : z ∈ K1) : τg z = τ z := by
    have h1 : ζ z = 1 := interior_subset (hζ_one hz)
    simp [τg, indicator_of_mem (hK1_sub hz), h1]
  let Ag : (ι → ℂ) → ℝ := D.indicator fun z ↦ ζ z * A z
  have hAg_cont : Continuous Ag :=
    continuous_indicator_mul_cutoff hD hζ_sm.continuous hζ_sub hA
  have hAg_nn (z : ι → ℂ) : 0 ≤ Ag z := by
    dsimp only [Ag]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact mul_nonneg (hζ_01 z).1 (hA_pos z hz).le
    · rw [indicator_of_notMem hz]
  have hAg_eq {z : ι → ℂ} (hz : z ∈ K1) : Ag z = A z := by
    have h1 : ζ z = 1 := interior_subset (hζ_one hz)
    simp [Ag, indicator_of_mem (hK1_sub hz), h1]
  have hexp_cont : Continuous fun z ↦ Real.exp (-Φg z) :=
    Real.continuous_exp.comp hΦg_sm.continuous.neg
  let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_zero {z : ι → ℂ} (hz : z ∉ K0) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hsub {p a : (ι → ℂ) → ℂ}
      (hp : MemLp p 2 (Complex.expWeightMeasure (μ.restrict D) (D.indicator Φ)))
      (ha : Continuous a) (ha0 : ∀ z, z ∉ K0 → a z = 0) :=
    memLp_mul_of_memLp_restrict_of_zero_outside hD hΦ.continuousOn hK0_cpt hχ_sub hp ha ha0
  let h (j : ι) (z : ι → ℂ) : ℂ := χC z * g j z
  have hh_prop (j : ι) := hsub (hg_mem j) hχC_sm.continuous fun _ ↦ hχC_zero
  have hh_loc (j : ι) : LocallyIntegrable (h j) μ := (hh_prop j).1.locallyIntegrable (by norm_num)
  have hdχ_zero (j : ι) {z : ι → ℂ} (hz : z ∉ K0) : dbarC χC j z = 0 ∧ wderivC χC j z = 0 := by
    have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
      hz (tsupport_comp_subset ofReal_zero χ hm)
    exact ⟨by rw [dbarC, hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]; simp,
      by rw [wderivC, hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]; simp⟩
  have hsub_sum {F : ι → (ι → ℂ) → ℂ} (hF : ∀ j, MemLp (F j) 2 μ ∧ tsupport (F j) ⊆ K0) :
      MemLp (fun z ↦ ∑ j : ι, F j z) 2 μ ∧ tsupport (fun z ↦ ∑ j : ι, F j z) ⊆ K0 :=
    ⟨memLp_finsetSum Finset.univ fun j _ ↦ (hF j).1,
      closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz (Finset.sum_eq_zero fun j _ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 ((hF j).2 hm))) hK0_cpt.isClosed⟩
  have hsub_diff {p q : (ι → ℂ) → ℂ} (hp : MemLp p 2 μ ∧ tsupport p ⊆ K0)
      (hq : MemLp q 2 μ ∧ tsupport q ⊆ K0) :
      MemLp (fun z ↦ p z - q z) 2 μ ∧ tsupport (fun z ↦ p z - q z) ⊆ K0 :=
    ⟨hp.1.sub hq.1, (tsupport_sub p q).trans (union_subset hp.2 hq.2)⟩
  let curlTerm (j k : ι) (z : ι → ℂ) : ℂ := dbarC χC j z * g k z - dbarC χC k z * g j z
  let divTerm (z : ι → ℂ) : ℂ := χC z * θ z - ∑ j : ι, wderivC χC j z * g j z
  have hcurl_prop (j k : ι) : MemLp (curlTerm j k) 2 μ ∧ tsupport (curlTerm j k) ⊆ K0 :=
    hsub_diff
      (hsub (hg_mem k) (continuous_dbar_of_c1 (hχC_sm.of_le (by simp)) _)
        fun _ hz ↦ (hdχ_zero j hz).1)
      (hsub (hg_mem j) (continuous_dbar_of_c1 (hχC_sm.of_le (by simp)) _)
        fun _ hz ↦ (hdχ_zero k hz).1)
  have hχθ_ts : tsupport (fun z ↦ χC z * θ z) ⊆ K0 :=
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [hχC_zero hz0])) hK0_cpt.isClosed
  have hdivTerm_prop : MemLp divTerm 2 μ ∧ tsupport divTerm ⊆ K0 :=
    hsub_diff ⟨hχθ_mem, hχθ_ts⟩
      (hsub_sum fun j ↦
        hsub (hg_mem j) (continuous_wderiv_of_c1 (hχC_sm.of_le (by simp)) _)
          fun _ hz ↦ (hdχ_zero j hz).2)
  let dΦg (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (Φg y : ℂ)) j z
  have hdΦg_cont (j : ι) : Continuous (dΦg j) :=
    continuous_wderiv_of_c1 (ofRealCLM.contDiff.comp (hΦg_sm.of_le (by norm_num))) _
  let rawDiv (z : ι → ℂ) : ℂ := divTerm z - ∑ j : ι, dΦg j z * h j z
  have hrawDiv_prop : MemLp rawDiv 2 μ ∧ tsupport rawDiv ⊆ K0 :=
    hsub_diff hdivTerm_prop (hsub_sum fun j ↦ by
      simpa only [show (fun z ↦ (dΦg j * χC) z * g j z) = fun z ↦ dΦg j z * h j z by
        ext; dsimp [h]; ring] using hsub (hg_mem j) ((hdΦg_cont j).mul hχC_sm.continuous)
          fun _ hz ↦ by simp [hχC_zero hz])
  have hhm_sm (m : ℕ) (j : ι) : ContDiff ℝ ∞ (mollR μ hδ m (h j)) := contDiff_mollR hδ (hh_loc j) m
  have hhm_ts (m : ℕ) (j : ι) : tsupport (mollR μ hδ m (h j)) ⊆ K1 :=
    tsupport_mollR_subset hδ (hh_prop j).2 m
  have hcurl_moll (m : ℕ) (j k : ι) (x : ι → ℂ) :
      dbarC (mollR μ hδ m (h k)) j x - dbarC (mollR μ hδ m (h j)) k x =
        mollR μ hδ m (curlTerm j k) x := by
    let η := mollKernR μ hδ m x
    obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernR (μ := μ) hδ m x
    have htest := hg_closed.integral_mul_conjWirtingerDeriv_comm (ψ := fun t ↦ χC t * η t)
      (hχC_sm.mul hη_sm) hη_cpt.mul_left
      ((tsupport_mul_subset_left.trans (tsupport_comp_subset ofReal_zero χ)).trans hχ_sub) j k
    have hleib (i : ι) (y : ι → ℂ) :
        TauCeti.conjWirtingerDeriv (fun t ↦ χC t * η t) y (Pi.single i 1) =
          χC y * dbarC η i y + dbarC χC i y * η y := by
      have hm_eq := DFunLike.congr_fun
        (TauCeti.conjWirtingerDeriv_fun_mul (hχC_sm.differentiable (by simp) y)
          (hη_sm.differentiable (by simp) y)) (Pi.single i 1)
      rw [hm_eq]
      simp only [dbarC, add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hleib, mul_add] at htest
    have hi1 (a b : ι) : Integrable (fun y ↦ h a y * dbarC η b y) μ :=
      (hh_loc a).integrable_smul_right_of_hasCompactSupport
        (continuous_dbar_of_c1 (hη_sm.of_le (by simp)) _) (hasCompactSupport_dbar hη_cpt _)
    have hi2 (a b : ι) : Integrable (fun y ↦ (dbarC χC b y * g a y) * η y) μ := by
      have hloc_db : LocallyIntegrable (fun y ↦ dbarC χC b y * g a y) μ :=
        (hsub (hg_mem a) (continuous_dbar_of_c1 (hχC_sm.of_le (by simp)) _)
          fun _ hz ↦ (hdχ_zero b hz).1).1.locallyIntegrable (by norm_num)
      exact hloc_db.integrable_smul_right_of_hasCompactSupport hη_sm.continuous hη_cpt
    have hsplit (a b : ι) :
        ∫ y, g a y * (χC y * dbarC η b y) + g a y * (dbarC χC b y * η y) ∂μ =
          ∫ y, h a y * dbarC η b y ∂μ + ∫ y, (dbarC χC b y * g a y) * η y ∂μ :=
      (integral_congr_ae (.of_forall fun _ ↦ by dsimp [h]; ring)).trans
        (integral_add (hi1 a b) (hi2 a b))
    rw [hsplit k j, hsplit j k] at htest
    rw [dbarC_mollR_eq hδ (hh_loc k) m j x, dbarC_mollR_eq hδ (hh_loc j) m k x,
      mollR_eq_integral hδ,
      show (fun y ↦ curlTerm j k y * mollKernR μ hδ m x y) =
          fun y ↦ (dbarC χC j y * g k y) * η y - (dbarC χC k y * g j y) * η y by
        ext y; simp [curlTerm, η, sub_mul], integral_sub (hi2 k j) (hi2 j k)]
    dsimp only [η] at htest ⊢
    linear_combination -htest
  have hadj_moll (m : ℕ) (x : ι → ℂ) :
      Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) x =
        mollR μ hδ m rawDiv x + ∑ j : ι, dΦg j x * mollR μ hδ m (h j) x := by
    let η := mollKernR μ hδ m x
    obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernR (μ := μ) hδ m x
    let u_re : (ι → ℂ) → ℝ := fun y ↦
      Real.exp (Φg y) * (χ y * (ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).normed μ (x - y))
    let w_test : (ι → ℂ) → ℂ := fun y ↦ (u_re y : ℂ)
    have hw_eq : w_test = fun t ↦ (Real.exp (Φg t) : ℂ) * (χC * η) t := by
      ext; simp [w_test, u_re, χC, η, mollKernR]
    have hw_sm : ContDiff ℝ 2 w_test :=
      hw_eq ▸ ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hΦg_sm)).mul
        ((hχC_sm.mul hη_sm).of_le (by simp)))
    have hw_cpt : HasCompactSupport w_test := hw_eq ▸ (hη_cpt.mul_left.mul_left)
    have hw_sub : tsupport w_test ⊆ K0 := by
      rw [hw_eq]
      exact (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans
        (tsupport_comp_subset ofReal_zero χ)
    have htest := hg_div w_test hw_sm hw_cpt (hw_sub.trans hχ_sub)
    have htest_L : ∑ j : ι, ∫ y in D, conj (TauCeti.conjWirtingerDeriv w_test y (Pi.single j 1)) *
          g j y * Real.exp (-Φ y) ∂μ =
        ∑ j : ι, ∫ y, conj (TauCeti.conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y *
          Real.exp (-Φg y) ∂μ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_]
        · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            have hnot : y ∉
                tsupport (fun t ↦ TauCeti.conjWirtingerDeriv w_test t (Pi.single j 1)) :=
              fun hm ↦ hy (hχ_sub (hw_sub (tsupport_dbar_subset _ hm)))
            simp [image_eq_zero_of_notMem_tsupport hnot]
        · by_cases hy : y ∈ K0
          · rw [hΦg_eq (hK0_sub_K1 hy)]
          · have hnot : y ∉
                tsupport (fun t ↦ TauCeti.conjWirtingerDeriv w_test t (Pi.single j 1)) :=
              fun hm ↦ hy (hw_sub (tsupport_dbar_subset _ hm))
            simp [image_eq_zero_of_notMem_tsupport hnot]
    have htest_R : ∫ y in D, conj (w_test y) * θ y * Real.exp (-Φ y) ∂μ =
        ∫ y, conj (w_test y) * θ y * Real.exp (-Φg y) ∂μ := by
      rw [setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_]
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have h0 : w_test y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hχ_sub (hw_sub hm))
          simp [h0]
      · by_cases hy : y ∈ K0
        · rw [hΦg_eq (hK0_sub_K1 hy)]
        · have h0 : w_test y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hw_sub hm)
          simp [h0]
    rw [htest_L, htest_R] at htest
    have hd_w_pt (j : ι) (y : ι → ℂ) :
        conj (TauCeti.conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y * Real.exp (-Φg y) =
          (dΦg j y * h j y + wderivC χC j y * g j y) * η y + h j y * wderivC η j y := by
      have hconj : conj (TauCeti.conjWirtingerDeriv w_test y (Pi.single j 1)) =
          TauCeti.wirtingerDeriv w_test y (Pi.single j 1) := by
        simpa only [conj_conj] using
          congrArg conj (TauCeti.conjWirtingerDeriv_ofReal_comp_apply u_re y (Pi.single j 1))
      have htw := Complex.exp_mul_wirtingerDeriv_exp_neg_mul (φ := -Φg) (w := χC * η)
        (hΦg_sm.differentiable (by norm_num) y).neg
        ((hχC_sm.differentiable (by simp) y).mul (hη_sm.differentiable (by simp) y)) j
      simp only [Pi.neg_apply, neg_neg] at htw
      have hleib := TauCeti.wirtingerDeriv_smul_apply
        (hχC_sm.differentiable (by simp) y) (hη_sm.differentiable (by simp) y) (Pi.single j 1)
      simp only [smul_eq_mul] at hleib
      have hd_negΦ : TauCeti.wirtingerDeriv (fun t ↦ ((-Φg t : ℝ) : ℂ)) y (Pi.single j 1) =
          -dΦg j y := by
        dsimp only [dΦg, wderivC]
        rw [show (fun t ↦ ((-Φg t : ℝ) : ℂ)) = -(fun t ↦ (Φg t : ℂ)) by ext; simp,
          TauCeti.wirtingerDeriv_apply, fderiv_neg, TauCeti.wirtingerDeriv_apply]
        simp only [neg_apply, smul_eq_mul]
        ring
      rw [hconj, hw_eq, show TauCeti.wirtingerDeriv
            (fun t ↦ (Real.exp (Φg t) : ℂ) * (χC * η) t) y (Pi.single j 1) * g j y *
            (Real.exp (-Φg y) : ℂ) =
          ((Real.exp (-Φg y) : ℂ) * TauCeti.wirtingerDeriv
            (fun t ↦ (Real.exp (Φg t) : ℂ) * (χC * η) t) y (Pi.single j 1)) * g j y by ring,
        htw, Complex.twistedWirtingerDeriv_def, show χC * η = fun t ↦ χC t * η t from rfl, hleib]
      dsimp only [Pi.neg_apply, wderivC, h]
      rw [hd_negΦ]
      ring
    have hw_rhs (y : ι → ℂ) : conj (w_test y) * θ y * Real.exp (-Φg y) = (χC y * θ y) * η y := by
      rw [show conj (w_test y) = (Real.exp (Φg y) : ℂ) * (χC y * η y) by
        dsimp only [w_test]; rw [conj_ofReal]; simp [u_re, χC, η, mollKernR]]
      have hexp : (Real.exp (Φg y) : ℂ) * (Real.exp (-Φg y) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      linear_combination (χC y * η y * θ y) * hexp
    have hi_12 (j : ι) :
        Integrable (fun y ↦ (dΦg j y * h j y + wderivC χC j y * g j y) * η y) μ := by
      have hloc_wd : LocallyIntegrable (fun y ↦ wderivC χC j y * g j y) μ :=
        (hsub (hg_mem j) (continuous_wderiv_of_c1 (hχC_sm.of_le (by simp)) _)
          fun _ hz ↦ (hdχ_zero j hz).2).1.locallyIntegrable (by norm_num)
      exact (((hh_loc j).integrable_smul_left_of_hasCompactSupport
          ((hdΦg_cont j).mul hη_sm.continuous) hη_cpt.mul_left).add
        (hloc_wd.integrable_smul_right_of_hasCompactSupport hη_sm.continuous hη_cpt)).congr
        (.of_forall fun _ ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring)
    have hi_3 (j : ι) : Integrable (fun y ↦ h j y * wderivC η j y) μ :=
      (hh_loc j).integrable_smul_right_of_hasCompactSupport
        (continuous_wderiv_of_c1 (hη_sm.of_le (by simp)) _) (hasCompactSupport_wderiv hη_cpt _)
    have hi_θ : Integrable (fun y ↦ (χC y * θ y) * η y) μ :=
      (hχθ_mem.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hη_sm.continuous hη_cpt
    simp_rw [hd_w_pt, hw_rhs, integral_add (hi_12 _) (hi_3 _), sum_add_distrib,
      ← integral_finsetSum Finset.univ fun j _ ↦ hi_12 j] at htest
    have hconv_raw :
        mollR μ hδ m rawDiv x =
          ∫ y, (χC y * θ y) * η y ∂μ -
            ∫ y, ∑ j : ι, (dΦg j y * h j y + wderivC χC j y * g j y) * η y ∂μ := by
      rw [mollR_eq_integral hδ,
        ← integral_sub hi_θ (integrable_finsetSum Finset.univ fun j _ ↦ hi_12 j)]
      exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [rawDiv, divTerm, η, sub_mul, sum_mul, add_mul, sum_add_distrib]; ring)
    rw [Complex.weightedDelBarAdjOne_def, ← sum_neg_distrib, Finset.sum_congr rfl fun j _ ↦ show
        -Complex.twistedWirtingerDeriv Φg j (mollR μ hδ m (h j)) x =
          ∫ y, h j y * wderivC η j y ∂μ + dΦg j x * mollR μ hδ m (h j) x by
        rw [Complex.twistedWirtingerDeriv_def, ← wderivC, wderivC_mollR_eq hδ (hh_loc j) m j x]
        dsimp only [dΦg, wderivC, η]; ring,
      sum_add_distrib, hconv_raw]
    linear_combination htest
  have hlim_adj :
      Tendsto (fun m ↦ ∫ z, ‖Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
        ((τg z + Ag z) * Real.exp (-Φg z)) ∂μ) atTop
        (𝓝 (∫ z, ‖divTerm z‖ ^ 2 * ((τg z + Ag z) * Real.exp (-Φg z)) ∂μ)) := by
    choose Md hMd using fun j ↦ hK1_cpt.exists_bound_of_continuousOn (hdΦg_cont j).continuousOn
    have hAm_supp (m : ℕ) (z : ι → ℂ) (hz : z ∉ K1) :
        Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) z = 0 := by
      rw [Complex.weightedDelBarAdjOne_def, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
      rw [Complex.twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds,
        TauCeti.wirtingerDeriv_apply]
      simp
    have hAm_mem (m : ℕ) :
        MemLp (Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j))) 2 μ :=
      (Continuous.neg (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_wderiv_of_c1 ((hhm_sm m j).of_le (by simp)) _).sub
          ((hdΦg_cont j).mul (hhm_sm m j).continuous))).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hK1_cpt (hAm_supp m))
    have hconv_K1 {q : (ι → ℂ) → ℂ} (hq_ts : tsupport q ⊆ K0) (m : ℕ) {z : ι → ℂ} (hz : z ∉ K1) :
        mollR μ hδ m q z - q z = 0 := by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollR_subset hδ hq_ts m hm),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_K1 (hq_ts hm))]
    let err (m : ℕ) : ℝ≥0∞ := eLpNorm (mollR μ hδ m rawDiv - rawDiv) 2 μ +
      ∑ j : ι, ‖(Md j : ℝ)‖ₑ * eLpNorm (mollR μ hδ m (h j) - h j) 2 μ
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      simpa only [err, add_zero, sum_const_zero, mul_zero] using
        (tendsto_eLpNorm_mollR_sub hδ hrawDiv_prop.1).add
          (tendsto_finsetSum Finset.univ fun j _ ↦
            ENNReal.Tendsto.const_mul (tendsto_eLpNorm_mollR_sub hδ (hh_prop j).1)
              (Or.inr eNorm_ne_top))
    have hAm_le (m : ℕ) :
        eLpNorm (Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) - divTerm) 2 μ ≤
          err m := by
      let r0 := mollR μ hδ m rawDiv - rawDiv
      let r1 (j : ι) := mollR μ hδ m (h j) - h j
      let dom : (ι → ℂ) → ℝ := (fun z ↦ ‖r0 z‖) + ∑ j ∈ Finset.univ, fun z ↦ ‖Md j‖ * ‖r1 j z‖
      refine (eLpNorm_mono_ae (g := dom) ((hAm_mem m).sub hdivTerm_prop.1).aestronglyMeasurable
        (.of_forall fun z ↦ (?_ : _ ≤ dom z).trans (le_abs_self (dom z)))).trans ?_
      · have hpt_diff :
            Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) z - divTerm z =
              r0 z + ∑ j : ι, dΦg j z * r1 j z := by
          rw [hadj_moll m z, show divTerm z = rawDiv z + ∑ j : ι, dΦg j z * h j z by
            simp [rawDiv]]
          simp only [r0, r1, Pi.sub_apply, mul_sub, sum_sub_distrib]
          ring
        simp only [dom, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hpt_diff]
        by_cases hz : z ∈ K1
        · exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le.trans
              (mul_le_mul_of_nonneg_right ((hMd j z hz).trans (le_abs_self _)) (norm_nonneg _)))) _)
        · have hr0 : r0 z = 0 := hconv_K1 hrawDiv_prop.2 m hz
          have hr1 (j : ι) : r1 j z = 0 := hconv_K1 (hh_prop j).2 m hz
          simp [hr0, hr1]
      · refine (eLpNorm_add_le (by norm_num)).trans ?_
        rw [eLpNorm_norm r0 (((contDiff_mollR hδ (hrawDiv_prop.1.locallyIntegrable (by norm_num))
          m).continuous.aestronglyMeasurable).sub hrawDiv_prop.1.aestronglyMeasurable)]
        refine add_le_add_right ((eLpNorm_sum_le (by norm_num)).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) _
        rw [show (fun z ↦ ‖Md j‖ * ‖r1 j z‖) = ‖Md j‖ • fun z ↦ ‖r1 j z‖ from rfl,
          eLpNorm_const_smul,
          eLpNorm_norm (r1 j) ((hhm_sm m j).continuous.aestronglyMeasurable.sub
            (hh_prop j).1.aestronglyMeasurable), eNorm_norm]
    exact tendsto_integral_norm_sq_mul_weight' ((hτg_cont.add hAg_cont).mul hexp_cont)
      (fun z ↦ mul_nonneg (add_nonneg (hτg_nn z) (hAg_nn z)) (Real.exp_nonneg _)) hK1_cpt
      hdivTerm_prop.1 hAm_mem
      (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_K1 (hdivTerm_prop.2 hm)))
      hAm_supp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim
        (fun _ ↦ zero_le) hAm_le)
  have hapriori (m : ℕ) :
      ∑ j : ι, ∫ z, ‖mollR μ hδ m (h j) z‖ ^ 2 * (cg j z * Real.exp (-Φg z)) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z, ‖mollR μ hδ m (curlTerm j k) z‖ ^ 2 * (τg z * Real.exp (-Φg z)) ∂μ +
          ∫ z, ‖Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
            ((τg z + Ag z) * Real.exp (-Φg z)) ∂μ := by
    have hm_ineq := twisted_apriori_l2_one (μ := μ) hD hΦ hτ hτ_pos hA hA_pos hc hlevi
      (fun j ↦ (hhm_sm m j).of_le (by simp))
      (fun j ↦ HasCompactSupport.of_support_subset_isCompact hK1_cpt
        ((subset_tsupport _).trans (hhm_ts m j)))
      (fun j ↦ (hhm_ts m j).trans hK1_sub)
    have hLHS_eq :
        ∑ j : ι, ∫ z, ‖mollR μ hδ m (h j) z‖ ^ 2 * (cg j z * Real.exp (-Φg z)) ∂μ =
          ∫ z, (∑ j : ι, c j z * ‖mollR μ hδ m (h j) z‖ ^ 2) * Real.exp (-Φ z) ∂μ := by
      rw [← integral_finsetSum Finset.univ
        (f := fun j z ↦ ‖mollR μ hδ m (h j) z‖ ^ 2 * (cg j z * Real.exp (-Φg z))) fun j _ ↦
          (((hhm_sm m j).continuous.norm.pow 2).mul
            ((hcg_cont j).mul hexp_cont)).integrable_of_hasCompactSupport
            (.of_support_subset_isCompact hK1_cpt fun _ hz ↦ by_contra fun hz0 ↦
              hz (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 (hhm_ts m j hm)]))]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ K1
      · rw [hΦg_eq hz, sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hcg_eq j hz]; ring
      · have h0 (j : ι) : mollR μ hδ m (h j) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hhm_ts m j hm)
        simp [h0]
    have hRHS1_eq (j k : ι) :
        ∫ z, ‖TauCeti.conjWirtingerDeriv (mollR μ hδ m (h k)) z (Pi.single j 1) -
            TauCeti.conjWirtingerDeriv (mollR μ hδ m (h j)) z (Pi.single k 1)‖ ^ 2 *
            (τ z * Real.exp (-Φ z)) ∂μ =
          ∫ z, ‖mollR μ hδ m (curlTerm j k) z‖ ^ 2 * (τg z * Real.exp (-Φg z)) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        change ‖dbarC (mollR μ hδ m (h k)) j z - dbarC (mollR μ hδ m (h j)) k z‖ ^ 2 *
          (τ z * Real.exp (-Φ z)) =
          ‖mollR μ hδ m (curlTerm j k) z‖ ^ 2 * (τg z * Real.exp (-Φg z))
        rw [hcurl_moll m j k z]
        by_cases hz : z ∈ K1
        · rw [hτg_eq hz, hΦg_eq hz]
        · have h0 : mollR μ hδ m (curlTerm j k) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hz (tsupport_mollR_subset hδ (hcurl_prop j k).2 m hm)
          simp [h0])
    have hRHS2_eq :
        ∫ z, ‖Complex.weightedDelBarAdjOne Φ (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
            ((τ z + A z) * Real.exp (-Φ z)) ∂μ =
          ∫ z, ‖Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
            ((τg z + Ag z) * Real.exp (-Φg z)) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        by_cases hz : z ∈ K1
        · have hadj_eq : Complex.weightedDelBarAdjOne Φ (fun j ↦ mollR μ hδ m (h j)) z =
              Complex.weightedDelBarAdjOne Φg (fun j ↦ mollR μ hδ m (h j)) z := by
            rw [Complex.weightedDelBarAdjOne_def, Complex.weightedDelBarAdjOne_def]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.twistedWirtingerDeriv_def, Complex.twistedWirtingerDeriv_def]
            have hof : (fun y ↦ (Φg y : ℂ)) =ᶠ[𝓝 z] (fun y ↦ (Φ y : ℂ)) :=
              (hΦg_ev hz).mono fun y hy ↦ by simp [hy]
            rw [hof.wirtingerDeriv_eq]
          rw [hadj_eq, hτg_eq hz, hAg_eq hz, hΦg_eq hz]
        · have h0 (φ' : (ι → ℂ) → ℝ) :
              Complex.weightedDelBarAdjOne φ' (fun j ↦ mollR μ hδ m (h j)) z = 0 := by
            rw [Complex.weightedDelBarAdjOne_def, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
            rw [Complex.twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds,
              TauCeti.wirtingerDeriv_apply]
            simp
          simp [h0 Φ, h0 Φg])
    rw [hLHS_eq]
    simpa only [hRHS1_eq, hRHS2_eq] using hm_ineq
  have hineq_lim := le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_integral_norm_sq_mul_mollR hδ ((hcg_cont j).mul hexp_cont)
        (fun z ↦ mul_nonneg (hcg_nn j z) (Real.exp_nonneg _)) hK0_cpt (hh_prop j).1 (hh_prop j).2)
    (((tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_norm_sq_mul_mollR hδ (hτg_cont.mul hexp_cont)
        (fun z ↦ mul_nonneg (hτg_nn z) (Real.exp_nonneg _)) hK0_cpt
        (hcurl_prop j k).1 (hcurl_prop j k).2).const_mul (2 : ℝ)⁻¹).add hlim_adj)
    (.of_forall hapriori)
  have hint_j (j : ι) :
      Integrable (fun z ↦ ‖h j z‖ ^ 2 * (cg j z * Real.exp (-Φg z))) μ := by
    obtain ⟨Mc, hMc⟩ :=
      hK0_cpt.exists_bound_of_continuousOn ((hcg_cont j).mul hexp_cont).continuousOn
    exact (((hh_prop j).1.integrable_norm_pow two_ne_zero).const_mul Mc).mono'
      (((hh_prop j).1.aestronglyMeasurable.norm.pow 2).mul
        ((hcg_cont j).mul hexp_cont).aestronglyMeasurable) (.of_forall fun z ↦ by
        by_cases hz : z ∈ K0
        · rw [norm_mul, norm_pow, norm_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMc z hz) (sq_nonneg _)
        · simp [h, hχC_zero hz])
  have hLHS_global :
      ∫ z in D, (∑ j : ι, c j z * ‖χ z • g j z‖ ^ 2) * Real.exp (-Φ z) ∂μ =
        ∑ j : ι, ∫ z, ‖h j z‖ ^ 2 * (cg j z * Real.exp (-Φg z)) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
      setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ K0 := fun hm ↦ hz (hχ_sub hm)
        exact Finset.sum_eq_zero fun j _ ↦ by simp [h, hχC_zero hnot]
    · by_cases hz : z ∈ K0
      · rw [hΦg_eq (hK0_sub_K1 hz), sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hh_eq : h j z = χ z • g j z := by simp [h, χC, real_smul]
        rw [hh_eq, hcg_eq j (hK0_sub_K1 hz)]; ring
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [h, χC, hχ0]
  have hLHS_int :
      IntegrableOn (fun z ↦ (∑ j : ι, c j z * ‖χ z • g j z‖ ^ 2) * Real.exp (-Φ z)) D μ := by
    refine (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).integrableOn.congr_fun ?_
      hD.measurableSet
    intro z _
    dsimp only
    by_cases hz : z ∈ K0
    · rw [hΦg_eq (hK0_sub_K1 hz), sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hh_eq : h j z = χ z • g j z := by simp [h, χC, real_smul]
      rw [hh_eq, hcg_eq j (hK0_sub_K1 hz)]; ring
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h, χC, hχ0]
  have hcurl_global (j k : ι) :
      ∫ z, ‖curlTerm j k z‖ ^ 2 * (τg z * Real.exp (-Φg z)) ∂μ =
        ∫ z in D, ‖curlTerm j k z‖ ^ 2 * (τ z * Real.exp (-Φ z)) ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦ by
      have h0 : curlTerm j k z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hχ_sub ((hcurl_prop j k).2 hm))
      simp [h0]]
    refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
    by_cases hz : z ∈ K0
    · rw [hτg_eq (hK0_sub_K1 hz), hΦg_eq (hK0_sub_K1 hz)]
    · have h0 : curlTerm j k z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz ((hcurl_prop j k).2 hm)
      simp [h0]
  have hdiv_global :
      ∫ z, ‖divTerm z‖ ^ 2 * ((τg z + Ag z) * Real.exp (-Φg z)) ∂μ =
        ∫ z in D, ‖divTerm z‖ ^ 2 * ((τ z + A z) * Real.exp (-Φ z)) ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦ by
      have h0 : divTerm z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hχ_sub (hdivTerm_prop.2 hm))
      simp [h0]]
    refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
    by_cases hz : z ∈ K0
    · rw [hτg_eq (hK0_sub_K1 hz), hAg_eq (hK0_sub_K1 hz), hΦg_eq (hK0_sub_K1 hz)]
    · have h0 : divTerm z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hdivTerm_prop.2 hm)
      simp [h0]
  refine ⟨hLHS_int, ?_⟩
  rw [hLHS_global]
  simp only [Pi.mul_apply] at hineq_lim
  simp_rw [hcurl_global, hdiv_global] at hineq_lim
  simpa only [curlTerm, divTerm, h, χC, dbarC, wderivC, Pi.mul_apply] using hineq_lim

end TwistedDomainMollifier

end PaperLib.SeveralComplexVariables
