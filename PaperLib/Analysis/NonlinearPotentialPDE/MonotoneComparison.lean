/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.ApproxStability
public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.DiffuseQuasiEverywhere
public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.VariationalApprox
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffUpperEstimate

import PaperLib.Analysis.NonlinearPotentialPDE.BGOCapacityDecomp
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPotential.Witnesses
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedStability
import PaperLib.Analysis.PDE.RenormalizedPotential.Basic

/-!
# Phuc–Verbitsky Monotone Comparison and Renormalized Iteration

Proofs (zero `sorry`, zero `axiom`) of the Phuc–Verbitsky (2008) monotone comparison and existence
theorem for renormalized $p$-Laplace equations ($1 < p \le N$) on bounded open domains
$\Omega \subseteq \mathbb{R}^N$ under the corrected order $\mu|_\Omega \le \nu|_\Omega$, together
with `monotoneEnvelopeOn` stability, an almost-everywhere barrier nonlinear monotone-iteration
solver, and unconditional base-case and sharpness witnesses.

## Main declarations

* `TauCeti.PDE.ae_eq_essLiminfOn_of_isPCapDiffuseOn`,
  `TauCeti.PDE.isRenormalizedPLaplaceSol_essLiminfOn_of_sol`,
  `TauCeti.PDE.isEssLowerSemicontinuousOn_indicator_essLiminfOn` (re-exported from
  `DiffuseQuasiEverywhere`): quasi-everywhere identification of a nonnegative renormalized solution
  with its essential lower-semicontinuous representative `Ω.indicator (essLiminfOn Ω v)`.
* `TauCeti.PDE.truncation_weak_plaplace_decomp`, `TauCeti.PDE.exists_w1p0_monotone_approx_seq`
  (re-exported from `TruncationMeasure` and `VariationalApprox`): smooth-ramp truncation PDE
  reconstruction and $W_0^{1,p}(\Omega)$ monotone approximating sequence.
* `TauCeti.PDE.phucVerbitsky_monotoneComparison_proved`: Phuc–Verbitsky monotone comparison theorem
  for finite nonnegative measures $\mu|_\Omega \le \nu|_\Omega$.
* `TauCeti.PDE.isRenormalizedPLaplaceSol_monotoneEnvelopeOn_proved`: $L^1$-stability of
  `monotoneEnvelopeOn` via `boccardoGallouetOrsina_capacityDecomp_proved` and
  `dalMasoMurat_renormalizedStability_proof`.
* `TauCeti.PDE.kilpelainenMalyWolffConstPure`, `TauCeti.PDE.kilpelainenMalyWolffConstPure_def`,
  `TauCeti.PDE.kilpelainenMalyWolffConstPure_pos`,
  `TauCeti.PDE.kilpelainenMalyWolffConstPure_spec`,
  `TauCeti.PDE.exists_ae_barrier_nonlinear_sol`,
  `TauCeti.PDE.exists_pointwise_barrier_nonlinear_sol`: nonlinear monotone-iteration solvers under
  almost-everywhere and pointwise Wolff barrier conditions.
* `TauCeti.PDE.ae_eq_essLiminfOn_base_zero`,
  `TauCeti.PDE.ae_eq_essLiminfOn_base_singleton_indicator_R3`,
  `TauCeti.PDE.ae_eq_essLiminfOn_sharp_nonDiffuse`,
  `TauCeti.PDE.phucVerbitsky_comparison_nontrivial_pos_unitBall`,
  `TauCeti.PDE.not_monotoneComparison_reversed_ball_proved`,
  `TauCeti.PDE.exists_ae_barrier_nonlinear_sol_unitBall_witness`,
  `TauCeti.PDE.exists_pointwise_barrier_nonlinear_sol_unitBall_witness`: unconditional base-case,
  non-vacuity, and hypothesis-sharpness witnesses.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.NonlinearPotentialPDE (phucVerbitsky_comparison_sharp_reversed_order)
open PaperLib.Analysis.PDE.RenormalizedPotential
  (abs_setIntegral_fderiv_g_le_of_isSignedCapacityDecomp isCapacityDecomp_addDensity_left
    kilpelainenMaly_sharp_pointwise_without_essLiminf)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. standard Lean axioms Phuc–Verbitsky Monotone Comparison Theorem -/

section MonotoneComparisonMain

private lemma essLiminfOn_mono_ae {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → EReal}
    (hle : u₁ ≤ᵐ[volume.restrict Ω] u₂) (x : EuclideanSpace ℝ (Fin N)) :
    essLiminfOn Ω u₁ x ≤ essLiminfOn Ω u₂ x := by
  rw [essLiminfOn_def, essLiminfOn_def]
  exact sSup_le_sSup fun _ ⟨r, hr, ha⟩ ↦ ⟨r, hr, by
    filter_upwards [ha, ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hle] with
      _ hy hy12
    exact hy.trans hy12⟩

variable {N : ℕ} [NeZero N] {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ ν : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}

/-- **Phuc–Verbitsky monotone comparison and existence theorem (pure-proof in Lean with standard
axioms).** For
$N \ge 1$, $1 < p \le N$, bounded open $\Omega \subseteq \mathbb{R}^N$, and finite nonnegative
Borel measures satisfying $\mu|_\Omega \le \nu|_\Omega$, every renormalized $p$-Laplace solution $u$
for $\mu$ is dominated pointwise on $\Omega$ (via `essLiminfOn Ω u`) by an essentially lower
semicontinuous renormalized $p$-Laplace solution $v$ for $\nu$. (Corrects the printed sign-reversal
erratum $\mu \ge \nu$ in Phuc–Verbitsky 2008.)

Reference: N. C. Phuc & I. E. Verbitsky, *Quasilinear and Hessian equations of Lane–Emden type*,
Ann. of Math. (2) 168 (2008), 859–914. -/
theorem phucVerbitsky_monotoneComparison_proved (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) (hν : ν Ω < ⊤)
    (hle : μ.restrict Ω ≤ ν.restrict Ω) (hu : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω ν v ∧ IsEssLowerSemicontinuousOn Ω v ∧
      ∀ x ∈ Ω, essLiminfOn Ω u x ≤ v x := by
  have hp1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.one_le_ofReal.mpr hp1.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1_le⟩
  obtain ⟨ν₀, μs, δs, fLim, gLim, vSeq, wSeq, μ₀Seq, fSeq, gSeq, sSeq, hdecomp, hv_mem, hv_nn,
      hw_le_v, hw_tend, hμ₀_fin, hμ₀_le, hμ₀_diff, hμ₀_rep, hs_nn, hs_int, hv_wdg, _, hf_l1,
      hg_conv, hs_narrow⟩ :=
    exists_w1p0_monotone_approx_seq hp1 hpN hΩ hΩb hν hle hu
  obtain ⟨φ, vTil, hφ_mono, hvTil_sol, hvTil_tend⟩ :=
    renormalizedStability_of_w1p0_approx hp1 hpN hΩ hΩb hdecomp vSeq hv_mem hv_nn μ₀Seq fSeq gSeq
      sSeq hμ₀_fin hμ₀_diff hμ₀_rep hμ₀_le hs_nn hs_int hv_wdg hf_l1 hg_conv hs_narrow
  have huvTil : u ≤ᵐ[volume.restrict Ω] vTil := by
    filter_upwards [hw_tend, ae_all_iff.mpr hw_le_v, hvTil_tend] with x hwu hwv htv
    exact le_of_tendsto_of_tendsto (hwu.comp hφ_mono.tendsto_atTop) htv
      (Eventually.of_forall fun n ↦ hwv (φ n))
  let v : EuclideanSpace ℝ (Fin N) → EReal := Ω.indicator (essLiminfOn Ω vTil)
  have hv_sol : IsRenormalizedPLaplaceSol p Ω ν v :=
    isRenormalizedPLaplaceSol_essLiminfOn_of_sol hp1 hpN hΩ hΩb hvTil_sol
  have hv_lsc : IsEssLowerSemicontinuousOn Ω v :=
    isEssLowerSemicontinuousOn_indicator_essLiminfOn hp1 hpN hΩ hΩb hvTil_sol
  have hu_ae : u =ᵐ[volume.restrict Ω] essLiminfOn Ω u :=
    ((kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose_spec.2
      Ω hΩ hΩb μ hμ u hu).1
  have hvTil_ae : vTil =ᵐ[volume.restrict Ω] essLiminfOn Ω vTil :=
    ((kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose_spec.2
      Ω hΩ hΩb ν hν vTil hvTil_sol).1
  have hue_le_v : essLiminfOn Ω u ≤ᵐ[volume.restrict Ω] v := by
    filter_upwards [hu_ae, huvTil, hvTil_ae, ae_restrict_mem hΩ.measurableSet] with
      x hue huv hve hxΩ
    dsimp only [v]
    rw [indicator_of_mem hxΩ, ← hve]
    exact hue.symm.trans_le huv
  refine ⟨v, hv_sol, hv_lsc, fun x hx ↦ ?_⟩
  calc essLiminfOn Ω u x
      = essLiminfOn Ω (essLiminfOn Ω u) x := essLiminfOn_congr_ae hu_ae x
    _ ≤ essLiminfOn Ω v x := essLiminfOn_mono_ae hue_le_v x
    _ = v x := (isEssLowerSemicontinuousOn_iff.mp hv_lsc x hx).symm

end MonotoneComparisonMain

/-! ### 2. standard Lean axioms Monotone Envelope Stability and A.E.-Barrier Nonlinear Solver
-/

section MonotoneEnvelopeAndBarrier

section Helpers

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ : Measure (EuclideanSpace ℝ (Fin N))}

private lemma isFiniteMeasure_withDensity_restrict_pure (hΩm : MeasurableSet Ω)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_int : IntegrableOn h Ω volume)
    (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h) :
    IsFiniteMeasure ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω) := ⟨by
  rw [Measure.restrict_apply_univ, withDensity_apply _ hΩm]
  exact (ofReal_integral_eq_lintegral_ofReal hh_int hh_nn).symm.trans_lt ENNReal.ofReal_lt_top⟩

private lemma measure_add_withDensity_restrict_lt_top_pure (hΩm : MeasurableSet Ω)
    (hμ : μ Ω < ⊤) {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_int : IntegrableOn h Ω volume)
    (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω + μ) Ω < ⊤ := by
  have hfin := isFiniteMeasure_withDensity_restrict_pure hΩm hh_int hh_nn
  rw [add_apply, Measure.restrict_apply hΩm, inter_self]
  exact ENNReal.add_lt_top.mpr ⟨by
    simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top, hμ⟩

private lemma ae_comp_toReal_nonneg_pure (hΩm : MeasurableSet Ω) {Φ : ℝ → ℝ}
    (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t) {v : EuclideanSpace ℝ (Fin N) → EReal}
    (hv0 : ∀ x ∈ Ω, (0 : EReal) ≤ v x) :
    0 ≤ᵐ[volume.restrict Ω] fun x ↦ Φ (v x).toReal :=
  (ae_restrict_iff' hΩm).mpr
    (Eventually.of_forall fun x hx ↦ hΦ_nn _ (EReal.toReal_nonneg (hv0 x hx)))

private lemma ae_comp_toReal_le_of_ae_le_barrier (hΩm : MeasurableSet Ω) {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    {v : EuclideanSpace ℝ (Fin N) → EReal} (hv0 : ∀ x ∈ Ω, (0 : EReal) ≤ v x)
    (hvB : ∀ᵐ x ∂(volume.restrict Ω), v x ≤ (B x : EReal)) :
    ∀ᵐ x ∂(volume.restrict Ω), Φ (v x).toReal ≤ G x := by
  filter_upwards [hB_fin, hΦB_le, hvB, ae_restrict_mem hΩm] with x hBx hΦBx hvBx hxΩ
  rw [← EReal.toReal_coe_ennreal] at hΦBx
  exact (hΦ_mono (EReal.toReal_nonneg (hv0 x hxΩ))
    (EReal.toReal_nonneg (EReal.coe_ennreal_nonneg (x := B x)))
    (toReal_le_toReal_of_nonneg (hv0 x hxΩ) hvBx
      (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx))).trans hΦBx

private lemma integrableOn_comp_toReal_of_ae_le_barrier (hΩm : MeasurableSet Ω) {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t) (hΦ_mono : MonotoneOn Φ (Ici 0))
    {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤) (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    {v : EuclideanSpace ℝ (Fin N) → EReal} (hv_m : Measurable v)
    (hv0 : ∀ x ∈ Ω, (0 : EReal) ≤ v x)
    (hvB : ∀ᵐ x ∂(volume.restrict Ω), v x ≤ (B x : EReal)) :
    IntegrableOn (fun x ↦ Φ (v x).toReal) Ω volume := by
  refine hG_int.mono' (hΦ_cont.comp_aestronglyMeasurable hv_m.ereal_toReal.aestronglyMeasurable) ?_
  filter_upwards [ae_comp_toReal_le_of_ae_le_barrier hΩm hΦ_mono hB_fin hΦB_le hv0 hvB,
    ae_comp_toReal_nonneg_pure hΩm hΦ_nn hv0] with x hle hnn
  rwa [Real.norm_eq_abs, abs_of_nonneg hnn]

private lemma measurable_of_sol {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsRenormalizedPLaplaceSol p Ω μ u) : Measurable u := by
  rcases isRenormalizedPLaplaceSol_iff.mp hu with ⟨_, _, _, _, _, hm, _⟩
  exact hm

end Helpers

variable {N : ℕ} [NeZero N] {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ : Measure (EuclideanSpace ℝ (Fin N))}

/-- **standard Lean axioms $L^1$-stability of `monotoneEnvelopeOn`** via
`boccardoGallouetOrsina_capacityDecomp_proved` and `dalMasoMurat_renormalizedStability_proof`. -/
theorem isRenormalizedPLaplaceSol_monotoneEnvelopeOn_proved (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hhSeq_int : ∀ n, IntegrableOn (hSeq n) Ω volume)
    (hhSeq_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] hSeq n)
    (hh_int : IntegrableOn h Ω volume) (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h)
    (hl1 : Tendsto (fun n ↦ ∫ x in Ω, |hSeq n x - h x| ∂volume) atTop (𝓝 0))
    (huSeq : ∀ n, IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (hSeq n x)).restrict Ω + μ) (uSeq n))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) :
    IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω + μ)
      (monotoneEnvelopeOn Ω uSeq) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨μ₀, μs, f, g, hdμ⟩ := boccardoGallouetOrsina_capacityDecomp_proved hp1 hΩ hΩb hμ
  have hf_int : IntegrableOn f Ω volume :=
    (hasDivergenceRepOn_iff.mp (isCapacityDecomp_iff.mp hdμ).2.2.2.2.1).1
  have hdLim := isCapacityDecomp_addDensity_left hp1.le hΩm hΩb hdμ hh_int hh_nn
  have hdSeq : ∀ n, IsCapacityDecomp p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (hSeq n x)).restrict Ω + μ)
      (μ₀ + (volume.withDensity fun x ↦ ENNReal.ofReal (hSeq n x)).restrict Ω) μs
      (f + hSeq n) g := fun n ↦
    isCapacityDecomp_addDensity_left hp1.le hΩm hΩb hdμ (hhSeq_int n) (hhSeq_nn n)
  have hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, (f + hSeq n) x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, (f + h) x * ψ x ∂volume)) := by
    rintro ψ hψ_m ⟨M, hM⟩
    have hmul : ∀ {k : EuclideanSpace ℝ (Fin N) → ℝ}, IntegrableOn k Ω volume →
        IntegrableOn (fun x ↦ k x * ψ x) Ω volume := fun hk ↦
      (hk.norm.const_mul (max M 0)).mono'
        (hk.aestronglyMeasurable.mul hψ_m.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (abs_nonneg _))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM1 : 0 < max M 0 + 1 := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hl1) (ε / (max M 0 + 1)) (div_pos hε hM1)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : (∫ x in Ω, (f + hSeq n) x * ψ x ∂volume) -
        (∫ x in Ω, (f + h) x * ψ x ∂volume) =
        ∫ x in Ω, (hSeq n x - h x) * ψ x ∂volume := by
      rw [← integral_sub (hmul (hf_int.add (hhSeq_int n))) (hmul (hf_int.add hh_int))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    rw [hdiff]
    have hbd : |∫ x in Ω, (hSeq n x - h x) * ψ x ∂volume| ≤
        (max M 0 + 1) * ∫ x in Ω, |hSeq n x - h x| ∂volume := by
      calc |∫ x in Ω, (hSeq n x - h x) * ψ x ∂volume|
          ≤ ∫ x in Ω, |(hSeq n x - h x) * ψ x| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ x in Ω, (max M 0 + 1) * |hSeq n x - h x| ∂volume :=
            integral_mono (hmul ((hhSeq_int n).sub hh_int)).abs
              (((hhSeq_int n).sub hh_int).abs.const_mul _) fun x ↦ by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right
                ((hM x).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)))
                (abs_nonneg _)
        _ = (max M 0 + 1) * ∫ x in Ω, |hSeq n x - h x| ∂volume := integral_const_mul _ _
    have hKn := hK n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hKn
    exact hbd.trans_lt ((mul_lt_mul_of_pos_left hKn hM1).trans_eq (mul_div_cancel₀ ε hM1.ne'))
  have hg_conv : Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ g x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun _ ↦ by
      rw [show (fun x ↦ g x - g x) = 0 from funext fun _ ↦ sub_self _, eLpNorm_zero]
  have hg_bdd : ∃ C : ℝ, ∀ (_ : ℕ), ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume| ≤ C :=
    ⟨(μ₀.restrict Ω).real univ + ((0 : Measure _).restrict Ω).real univ + ∫ x in Ω, |f x| ∂volume,
      fun _ _ hφ_cd hφ_supp hφ_tsub hφ_le ↦
        abs_setIntegral_fderiv_g_le_of_isSignedCapacityDecomp (hdμ.toSigned hp_pos)
          hφ_cd hφ_supp hφ_tsub hφ_le⟩
  obtain ⟨φ, u, hφ_mono, hu_sol, _, hqe⟩ := dalMasoMurat_renormalizedStability_proof hp1 hpN hΩ hΩb
    (fun n ↦ (hdSeq n).toSigned hp_pos) (hdLim.toSigned hp_pos)
    (fun n ↦ isSignedRenormalizedPLaplaceSol_of_decomp hp_pos hΩm (hdSeq n) (huSeq n))
    hf_weak hg_conv hg_bdd (tendstoNarrowOn_const Ω atTop μs) (tendstoNarrowOn_const Ω atTop 0)
  refine isRenormalizedPLaplaceSol_congr_qe hp1.le hΩm hΩb
    (measurable_monotoneEnvelopeOn hΩm fun n ↦ measurable_of_sol (huSeq n))
    (fun _ hx ↦ monotoneEnvelopeOn_of_notMem hx) (fun ν hν_fin hν_diff ↦ ?_)
    (isRenormalizedPLaplaceSol_iff.mpr ⟨_, _, _, _, hdLim, hu_sol⟩)
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦
      (hqe ((m : ℝ) + 1) (by positivity)).2.2 ν hν_fin hν_diff,
    ae_restrict_mem hΩm] with x hx_all hxΩ
  refine forall_symmTruncEReal_nat_eq_iff.mp fun m ↦ tendsto_nhds_unique (hx_all m) ?_
  exact ((continuous_symmTruncEReal (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).tendsto _).comp
    ((tendsto_monotoneEnvelopeOn_of_monotone hmono hxΩ).comp hφ_mono.tendsto_atTop)

/-- Under standard Lean axioms, dimensional Wolff constant $K_1(N, p) > 0$ from
`kilpelainenMaly_phucVerbitsky_wolffEstimate_proved`. -/
@[expose] def kilpelainenMalyWolffConstPure (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) : ℝ :=
  (kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose

/-- Definitional unfolding of `kilpelainenMalyWolffConstPure`. -/
theorem kilpelainenMalyWolffConstPure_def (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    kilpelainenMalyWolffConstPure (N := N) hp1 hpN =
      (kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose := rfl

/-- Strict positivity of `kilpelainenMalyWolffConstPure`. -/
theorem kilpelainenMalyWolffConstPure_pos (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kilpelainenMalyWolffConstPure (N := N) hp1 hpN :=
  (kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose_spec.1

/-- Bilateral Kilpeläinen–Malý–Phuc–Verbitsky Wolff potential estimate expressed with the (Lean with
standard axioms) constant `kilpelainenMalyWolffConstPure`. -/
theorem kilpelainenMalyWolffConstPure_spec (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {v : EuclideanSpace ℝ (Fin N) → EReal} (hv : IsRenormalizedPLaplaceSol p Ω μ v) :
    v =ᵐ[volume.restrict Ω] essLiminfOn Ω v ∧ ∀ x ∈ Ω,
      ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ essLiminfOn Ω v x ∧
      essLiminfOn Ω v x ≤
        ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN) *
          TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
            (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  (kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose_spec.2
    Ω hΩ hΩb μ hμ v hv

private lemma exists_monotone_ae_barrier_seq (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ᵐ x ∂(volume.restrict Ω),
      ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN) *
        TauCeti.truncatedWolffPotential
          (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
          1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ B x) :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω μ (uSeq 0) ∧
      (∀ m, IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (uSeq m x).toReal)).restrict Ω + μ)
        (uSeq (m + 1))) ∧
      (∀ m, (∀ x ∈ Ω, (0 : EReal) ≤ uSeq m x) ∧ IsEssLowerSemicontinuousOn Ω (uSeq m)) ∧
      (∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) ∧
      ∀ m, ∀ᵐ x ∂(volume.restrict Ω), uSeq m x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  let densM (g : EuclideanSpace ℝ (Fin N) → ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω + μ
  have hle_d : ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ᵐ x ∂(volume.restrict Ω), g₁ x ≤ g₂ x) → (densM g₁).restrict Ω ≤ (densM g₂).restrict Ω :=
    fun h12 ↦ by
      dsimp only [densM]
      rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_restrict hΩm,
        Measure.restrict_restrict hΩm, inter_self, restrict_withDensity hΩm,
        restrict_withDensity hΩm]
      exact add_le_add_left (withDensity_mono (h12.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)) _
  have hbound_ae_of_le : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))}
      {v : EuclideanSpace ℝ (Fin N) → EReal}, η Ω < ⊤ → η.restrict Ω ≤ (densM G).restrict Ω →
      IsRenormalizedPLaplaceSol p Ω η v → ∀ᵐ x ∂(volume.restrict Ω), v x ≤ (B x : EReal) :=
    fun {η v} hη hη_le hv_sol ↦ by
      rcases kilpelainenMalyWolffConstPure_spec hp1 hpN hΩ hΩb hη hv_sol with ⟨hae, hpt⟩
      filter_upwards [hae, hB_step, ae_restrict_mem hΩm] with x heq hBx hxΩ
      exact heq.trans_le ((hpt x hxΩ).2.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        ((mul_le_mul_of_nonneg_left
          (TauCeti.truncatedWolffPotential_mono hη_le 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x)
          zero_le).trans hBx)))
  obtain ⟨u₀, hu₀_sol, hu₀_lsc, hu₀_ge⟩ :=
    phucVerbitsky_monotoneComparison_proved hp1 hpN hΩ hΩb (μ := 0) (by simp) hμ
      (fun _ ↦ by simp) (isRenormalizedPLaplaceSol_zero (zero_lt_one.trans hp1) Ω)
  have hu₀_nn : ∀ x ∈ Ω, (0 : EReal) ≤ u₀ x := fun x hx ↦
    (isEssLowerSemicontinuousOn_iff.mp (isEssLowerSemicontinuousOn_zero hΩ) x hx).trans_le
      (hu₀_ge x hx)
  have hu₀_B : ∀ᵐ x ∂(volume.restrict Ω), u₀ x ≤ (B x : EReal) :=
    hbound_ae_of_le hμ (fun _ ↦ by simp [densM]) hu₀_sol
  have hu₀_z : IsRenormalizedPLaplaceSol p Ω (densM 0) u₀ :=
    (isRenormalizedPLaplaceSol_congr_restrict (by
      dsimp only [densM]
      simp only [Pi.zero_apply, ENNReal.ofReal_zero,
        show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ≥0∞)) = 0 from rfl,
        withDensity_zero, Measure.restrict_zero, zero_add])).mpr hu₀_sol
  let State := {st : (EuclideanSpace ℝ (Fin N) → ℝ) × (EuclideanSpace ℝ (Fin N) → EReal) //
    (∀ x ∈ Ω, 0 ≤ st.1 x) ∧ IntegrableOn st.1 Ω volume ∧
    IsRenormalizedPLaplaceSol p Ω (densM st.1) st.2 ∧ (∀ x ∈ Ω, (0 : EReal) ≤ st.2 x) ∧
    IsEssLowerSemicontinuousOn Ω st.2 ∧
    (∀ᵐ x ∂(volume.restrict Ω), st.1 x ≤ Φ (st.2 x).toReal) ∧
    ∀ᵐ x ∂(volume.restrict Ω), st.2 x ≤ (B x : EReal)}
  let s₀ : State := ⟨(0, u₀), fun _ _ ↦ le_rfl, integrableOn_zero, hu₀_z, hu₀_nn, hu₀_lsc,
    ae_comp_toReal_nonneg_pure hΩm hΦ_nn hu₀_nn, hu₀_B⟩
  have hstep : ∀ st : State, ∃ nx : State,
      nx.1.1 = (fun x ↦ Φ (st.1.2 x).toReal) ∧ ∀ x ∈ Ω, st.1.2 x ≤ nx.1.2 x := by
    rintro ⟨⟨gP, vP⟩, hg_nn, hg_int, hv_sol, hv_nn, hv_lsc, hg_le, hv_B⟩
    have hv_m : Measurable vP := measurable_of_sol hv_sol
    have hΦ_int := integrableOn_comp_toReal_of_ae_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin
      hG_int hΦB_le hv_m hv_nn hv_B
    have hΦ_nn_ae := ae_comp_toReal_nonneg_pure hΩm hΦ_nn hv_nn
    have hΦ_le_G := ae_comp_toReal_le_of_ae_le_barrier hΩm hΦ_mono hB_fin hΦB_le hv_nn hv_B
    have hfinP := measure_add_withDensity_restrict_lt_top_pure hΩm hμ hg_int
      ((ae_restrict_iff' hΩm).mpr (Eventually.of_forall hg_nn))
    have hfinN := measure_add_withDensity_restrict_lt_top_pure hΩm hμ hΦ_int hΦ_nn_ae
    obtain ⟨vN, hvN_sol, hvN_lsc, hvN_ge_lsc⟩ :=
      phucVerbitsky_monotoneComparison_proved hp1 hpN hΩ hΩb hfinP hfinN (hle_d hg_le) hv_sol
    have hvN_ge : ∀ x ∈ Ω, vP x ≤ vN x := fun x hx ↦
      (isEssLowerSemicontinuousOn_iff.mp hv_lsc x hx).trans_le (hvN_ge_lsc x hx)
    have hvN_nn : ∀ x ∈ Ω, (0 : EReal) ≤ vN x := fun x hx ↦ (hv_nn x hx).trans (hvN_ge x hx)
    have hvN_B := hbound_ae_of_le hfinN (hle_d hΦ_le_G) hvN_sol
    have hmono_ae : ∀ᵐ x ∂(volume.restrict Ω), Φ (vP x).toReal ≤ Φ (vN x).toReal := by
      filter_upwards [hB_fin, hvN_B, ae_restrict_mem hΩm] with x hBx hvNB hxΩ
      exact hΦ_mono (EReal.toReal_nonneg (hv_nn x hxΩ)) (EReal.toReal_nonneg (hvN_nn x hxΩ))
        (toReal_le_toReal_of_nonneg (hv_nn x hxΩ) (hvN_ge x hxΩ)
          (hvNB.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)))
    exact ⟨⟨(fun x ↦ Φ (vP x).toReal, vN), fun x hx ↦ hΦ_nn _ (EReal.toReal_nonneg (hv_nn x hx)),
      hΦ_int, hvN_sol, hvN_nn, hvN_lsc, hmono_ae, hvN_B⟩, rfl, hvN_ge⟩
  choose next hnext_eq hnext_le using hstep
  let seq : ℕ → State := Nat.rec s₀ fun _ st ↦ next st
  refine ⟨fun m ↦ (seq m).1.2, hu₀_sol, fun m ↦ ?_,
    fun m ↦ ⟨(seq m).2.2.2.2.1, (seq m).2.2.2.2.2.1⟩, fun m n hmn x hx ↦ ?_,
    fun m ↦ (seq m).2.2.2.2.2.2.2⟩
  · simpa only [seq, hnext_eq (seq m)] using (next (seq m)).2.2.2.1
  · induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hnext_le (seq k) x hx)

private lemma monotoneEnvelope_of_barrier_seq (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hu₀ : IsRenormalizedPLaplaceSol p Ω μ (uSeq 0))
    (hu_succ : ∀ m, IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (uSeq m x).toReal)).restrict Ω + μ)
      (uSeq (m + 1)))
    (hu_reg : ∀ m, (∀ x ∈ Ω, (0 : EReal) ≤ uSeq m x) ∧ IsEssLowerSemicontinuousOn Ω (uSeq m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (hu_B : ∀ m, ∀ᵐ x ∂(volume.restrict Ω), uSeq m x ≤ (B x : EReal)) :
    let u := monotoneEnvelopeOn Ω fun m ↦ uSeq (m + 1)
    IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω + μ) u ∧
      (∀ x ∈ Ω, u x = ⨆ m, uSeq m x) ∧ (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧
      (∀ x ∈ Ω, ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ u x) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  let uSh : ℕ → EuclideanSpace ℝ (Fin N) → EReal := fun m ↦ uSeq (m + 1)
  have hmono_sh : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSh m x ≤ uSh n x := fun _ _ hmn x hx ↦
    hmono (Nat.add_le_add_right hmn 1) x hx
  let u : EuclideanSpace ℝ (Fin N) → EReal := monotoneEnvelopeOn Ω uSh
  have hu_eq_all : ∀ x ∈ Ω, u x = ⨆ m, uSeq m x := fun x hx ↦ by
    simp only [u, monotoneEnvelopeOn_of_mem hx]
    refine le_antisymm (iSup_le fun m ↦ le_iSup (fun n ↦ uSeq n x) (m + 1)) (iSup_le ?_)
    rintro (_ | m)
    · exact (hmono (Nat.zero_le 1) x hx).trans (le_iSup (fun n ↦ uSh n x) 0)
    · exact le_iSup (fun n ↦ uSh n x) m
  have hu_le_B : ∀ᵐ x ∂(volume.restrict Ω), u x ≤ (B x : EReal) := by
    filter_upwards [ae_all_iff.mpr hu_B, ae_restrict_mem hΩm] with x hxm hxΩ
    rw [hu_eq_all x hxΩ]; exact iSup_le hxm
  have hu_nn : ∀ x ∈ Ω, (0 : EReal) ≤ u x := fun x hx ↦
    hu_eq_all x hx ▸ ((hu_reg 0).1 x hx).trans (le_iSup (fun m ↦ uSeq m x) 0)
  have huSeq_m : ∀ m, Measurable (uSeq m) := fun m ↦ by
    cases m with
    | zero => exact measurable_of_sol hu₀
    | succ k => exact measurable_of_sol (hu_succ k)
  let hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ Φ (uSeq m x).toReal
  let hLim : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Φ (u x).toReal
  have hhSeq_int : ∀ m, IntegrableOn (hSeq m) Ω volume := fun m ↦
    integrableOn_comp_toReal_of_ae_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le
      (huSeq_m m) (hu_reg m).1 (hu_B m)
  have hhSeq_nn : ∀ m, 0 ≤ᵐ[volume.restrict Ω] hSeq m := fun m ↦
    ae_comp_toReal_nonneg_pure hΩm hΦ_nn (hu_reg m).1
  have hhSeq_le : ∀ m, ∀ᵐ x ∂(volume.restrict Ω), hSeq m x ≤ G x := fun m ↦
    ae_comp_toReal_le_of_ae_le_barrier hΩm hΦ_mono hB_fin hΦB_le (hu_reg m).1 (hu_B m)
  have hhLim_int := integrableOn_comp_toReal_of_ae_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin
    hG_int hΦB_le (measurable_monotoneEnvelopeOn hΩm fun m ↦ huSeq_m (m + 1)) hu_nn hu_le_B
  have hhLim_nn := ae_comp_toReal_nonneg_pure hΩm hΦ_nn hu_nn
  have hhLim_le := ae_comp_toReal_le_of_ae_le_barrier hΩm hΦ_mono hB_fin hΦB_le hu_nn hu_le_B
  have hl1 : Tendsto (fun m ↦ ∫ x in Ω, |hSeq m x - hLim x| ∂volume) atTop (𝓝 0) := by
    have hae_tend : ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun m ↦ |hSeq m x - hLim x|) atTop (𝓝 0) := by
      filter_upwards [hB_fin, hu_le_B, ae_restrict_mem hΩm] with x hBx huBx hxΩ
      have hu_lt : u x < ⊤ := huBx.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)
      have ht_real := (EReal.tendsto_toReal hu_lt.ne (ne_bot_of_gt
        (lt_of_lt_of_le EReal.bot_lt_zero (hu_nn x hxΩ)))).comp
        (hu_eq_all x hxΩ ▸ tendsto_atTop_iSup fun _ _ hab ↦ hmono hab x hxΩ)
      simpa [hSeq, hLim, sub_self] using (((hΦ_cont.tendsto _).comp ht_real).sub_const (hLim x)).abs
    have hdom : ∀ m, ∀ᵐ x ∂(volume.restrict Ω), ‖|hSeq m x - hLim x|‖ ≤ 2 * G x := fun m ↦ by
      filter_upwards [hhSeq_nn m, hhSeq_le m, hhLim_nn, hhLim_le] with x h1 h2 h3 h4
      dsimp only [Pi.zero_apply, hLim] at h1 h3 ⊢
      rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ 2 * G x)
      (fun m ↦ ((hhSeq_int m).sub hhLim_int).abs.aestronglyMeasurable) (hG_int.const_mul 2)
      hdom hae_tend
  refine ⟨isRenormalizedPLaplaceSol_monotoneEnvelopeOn_proved hp1 hpN hΩ hΩb hμ
    hhSeq_int hhSeq_nn hhLim_int hhLim_nn hl1 hu_succ hmono_sh, hu_eq_all, hu_nn, fun x hx ↦ ?_,
    hu_le_B⟩
  have hpt₀ := (kilpelainenMalyWolffConstPure_spec hp1 hpN hΩ hΩb hμ hu₀).2 x hx
  have h0_eq : essLiminfOn Ω (uSeq 0) x = uSeq 0 x :=
    (isEssLowerSemicontinuousOn_iff.mp (hu_reg 0).2 x hx).symm
  rw [show monotoneEnvelopeOn Ω (fun m ↦ uSeq (m + 1)) x = ⨆ m, uSeq m x from hu_eq_all x hx]
  exact (hpt₀.1.trans_eq h0_eq).trans (le_iSup (fun m ↦ uSeq m x) 0)

/-- **Under standard Lean axioms, almost-everywhere barrier nonlinear monotone-iteration solver.**
Given $1 < p \le N$,
a bounded open domain $\Omega \subseteq \mathbb{R}^N$, a finite measure $\mu$, a continuous
nonnegative nondecreasing nonlinearity $\Phi$ on $[0, \infty)$, and
$B : \mathbb{R}^N \to [0, \infty]$, $G \in L^1(\Omega)$ satisfying $B < \infty$, $\Phi(B) \le G$,
and $K_1(N, p) \mathcal{W}_{1,p}^{2\,\mathrm{diam}(\Omega)}[(G\,dx|_\Omega + \mu)|_\Omega] \le B$
almost everywhere on $\Omega$, there exists a nonnegative renormalized solution $u$ of
$-\Delta_p u = \Phi(u_{\mathbb{R}})\,dx|_\Omega + \mu$ satisfying the pointwise lower Wolff bound
everywhere on $\Omega$ and $u \le B$ almost everywhere on $\Omega$. -/
theorem exists_ae_barrier_nonlinear_sol (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ᵐ x ∂(volume.restrict Ω),
      ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN) *
        TauCeti.truncatedWolffPotential
          (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
          1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ B x) :
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω + μ) u ∧
      (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧
      (∀ x ∈ Ω, ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ u x) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x ≤ (B x : EReal) := by
  obtain ⟨uSeq, hu₀, hu_succ, hu_reg, hmono, hu_B⟩ := exists_monotone_ae_barrier_seq hp1 hpN hΩ hΩb
    hμ hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le hB_step
  obtain ⟨hsol, _, hu_nn, hu_lb, hu_le_B⟩ := monotoneEnvelope_of_barrier_seq hp1 hpN hΩ hΩb hμ
    hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le hu₀ hu_succ hu_reg hmono hu_B
  exact ⟨_, hsol, hu_nn, hu_lb, hu_le_B⟩

/-- **Under standard Lean axioms, pointwise-barrier nonlinear monotone-iteration solver.** Given
$1 < p \le N$,
a bounded open domain $\Omega \subseteq \mathbb{R}^N$, a finite measure $\mu$, a continuous
nonnegative nondecreasing nonlinearity $\Phi$ on $[0, \infty)$, $B : \mathbb{R}^N \to [0, \infty]$,
and $G \in L^1(\Omega)$ satisfying $B < \infty$ a.e., $\Phi(B_{\mathbb{R}}) \le G$ a.e.\ on
$\Omega$, and $K_1(N, p)\,\mathcal{W}_{1,p,N}^{(G\,dx+\mu)|_\Omega,\,2\,\mathrm{diam}(\Omega)}
\le B$ pointwise on $\Omega$, there exists a nonnegative renormalized solution $u$ of
$-\Delta_p u = \Phi(u_{\mathbb{R}})\,dx|_\Omega + \mu$ satisfying $0 \le u \le B$ pointwise on
$\Omega$ together with the pointwise lower Wolff bound on $\Omega$. -/
theorem exists_pointwise_barrier_nonlinear_sol (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ x ∈ Ω,
      ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN) *
        TauCeti.truncatedWolffPotential
          (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
          1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ B x) :
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω + μ) u ∧
      (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧
      (∀ x ∈ Ω, ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ u x) ∧
      ∀ x ∈ Ω, u x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨uSeq, hu₀, hu_succ, hu_reg, hmono, hu_B⟩ := exists_monotone_ae_barrier_seq hp1 hpN hΩ hΩb
    hμ hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le ((ae_restrict_iff' hΩm).mpr (.of_forall hB_step))
  obtain ⟨hsol, hu_sup, hu_nn, hu_lb, _⟩ := monotoneEnvelope_of_barrier_seq hp1 hpN hΩ hΩb hμ
    hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le hu₀ hu_succ hu_reg hmono hu_B
  refine ⟨_, hsol, hu_nn, hu_lb, fun x hxΩ ↦ ?_⟩
  rw [show monotoneEnvelopeOn Ω (fun m ↦ uSeq (m + 1)) x = ⨆ m, uSeq m x from hu_sup x hxΩ]
  refine iSup_le fun m ↦ ?_
  have hpt_le : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))} {v : EuclideanSpace ℝ (Fin N) → EReal},
      η Ω < ⊤ →
      η.restrict Ω ≤
        ((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω →
      IsRenormalizedPLaplaceSol p Ω η v → IsEssLowerSemicontinuousOn Ω v →
      v x ≤ (B x : EReal) := fun {η v} hη hη_le hv_sol hv_lsc ↦ by
    have hpt := (kilpelainenMalyWolffConstPure_spec hp1 hpN hΩ hΩb hη hv_sol).2 x hxΩ
    exact (isEssLowerSemicontinuousOn_iff.mp hv_lsc x hxΩ).trans_le (hpt.2.trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((mul_le_mul_of_nonneg_left
        (TauCeti.truncatedWolffPotential_mono hη_le 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x)
        zero_le).trans (hB_step x hxΩ))))
  cases m with
  | zero => exact hpt_le hμ (fun _ ↦ by simp [Measure.restrict_add]) hu₀ (hu_reg 0).2
  | succ k =>
    have hle_G := ae_comp_toReal_le_of_ae_le_barrier hΩm hΦ_mono hB_fin hΦB_le
      (hu_reg k).1 (hu_B k)
    have hnn_k := ae_comp_toReal_nonneg_pure hΩm hΦ_nn (hu_reg k).1
    have hk_m : Measurable (uSeq k) := match k with
      | 0 => measurable_of_sol hu₀
      | j + 1 => measurable_of_sol (hu_succ j)
    have hk_int := integrableOn_comp_toReal_of_ae_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin
      hG_int hΦB_le hk_m (hu_reg k).1 (hu_B k)
    have hfin := measure_add_withDensity_restrict_lt_top_pure hΩm hμ hk_int hnn_k
    have hη_le : ((volume.withDensity fun y ↦ ENNReal.ofReal (Φ (uSeq k y).toReal)).restrict Ω +
        μ).restrict Ω ≤
        ((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω := by
      rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_restrict hΩm,
        Measure.restrict_restrict hΩm, inter_self, restrict_withDensity hΩm,
        restrict_withDensity hΩm]
      exact add_le_add_left (withDensity_mono (hle_G.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal hy)) _
    exact hpt_le hfin hη_le (hu_succ k) (hu_reg (k + 1)).2

end MonotoneEnvelopeAndBarrier

/-! ### 3. Unconditional standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

section StandardAxiomsWitnesses

private lemma infDist_zero_unitBall_div_three_pos {N : ℕ} [NeZero N] :
    0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ / 3 := by
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ.Nonempty :=
    ⟨EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, by simp⟩
  have hpos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ :=
    ((isClosed_compl_iff.mpr Metric.isOpen_ball).notMem_iff_infDist_pos hne).mp
      (notMem_compl_iff.mpr (Metric.mem_ball_self one_pos))
  positivity

private lemma truncatedWolffPotential_volume_ball_zero_pos {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    0 < TauCeti.truncatedWolffPotential (volume.restrict B₁) 1 p (N : ℝ)
      (Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) B₁ᶜ / 3) 0 := by
  intro B₁
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hdist_pos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) B₁ᶜ / 3 :=
    infDist_zero_unitBall_div_three_pos
  let R₀ : ℝ := Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) B₁ᶜ / 3
  let r₀ : ℝ := min (R₀ / 2) 1
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hdist_pos) one_pos
  let c₀ : ℝ≥0∞ :=
    ((volume.restrict B₁) (Metric.ball 0 (R₀ / 2)) *
      ENNReal.ofReal (R₀ ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) * (ENNReal.ofReal R₀)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have hvol_pos : 0 < (volume.restrict B₁) (Metric.ball 0 (R₀ / 2)) := by
      rw [Measure.restrict_apply measurableSet_ball]
      exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) hr₀_pos).trans_le
        (measure_mono (subset_inter (Metric.ball_subset_ball (min_le_left _ _))
          (Metric.ball_subset_ball (min_le_right _ _))))
    exact ENNReal.mul_pos (ENNReal.rpow_pos (ENNReal.mul_pos hvol_pos.ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdist_pos _)).ne')
      (ENNReal.mul_ne_top ((Measure.restrict_apply_le _ _).trans_lt
        measure_ball_lt_top).ne ENNReal.ofReal_ne_top)).ne'
      (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
  have hvol_Ioc_pos : 0 < volume (Ioc (R₀ / 2) R₀) := by
    rw [Real.volume_Ioc]
    have hR₀ : 0 < R₀ := hdist_pos
    exact ENNReal.ofReal_pos.mpr (by linarith [half_lt_self hR₀])
  have hc_le : ∀ t ∈ Ioc (R₀ / 2) R₀,
      c₀ ≤ TauCeti.wolffIntegrand (volume.restrict B₁) 1 p (N : ℝ) 0 t := fun t ht ↦ by
    have ht0 : 0 < t := (half_pos hdist_pos).trans ht.1
    rw [TauCeti.wolffIntegrand_def, one_mul, div_eq_mul_inv]
    refine mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul'
      (measure_mono (Metric.ball_subset_ball ht.1.le)) (ENNReal.ofReal_le_ofReal ?_))
      (one_div_nonneg.mpr hp1_pos.le)) (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ht.2))
    exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (sub_nonpos.mpr hpN)
  have hc_int_pos : 0 < ∫⁻ _ in Ioc (R₀ / 2) R₀, c₀ ∂volume := by
    rw [setLIntegral_const]
    exact ENNReal.mul_pos hc₀_pos.ne' hvol_Ioc_pos.ne'
  rw [TauCeti.truncatedWolffPotential_def]
  exact hc_int_pos.trans_le ((setLIntegral_mono' measurableSet_Ioc hc_le).trans
    (lintegral_mono_set (Ioc_subset_Ioc_left (half_pos hdist_pos).le)))

private lemma wolffPotential_two_mul_volume_ball_le {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
    let C_W : ℝ := (2 * v₁) ^ (1 / (p - 1)) * ((p - 1) / p) *
      (2 * Metric.diam B₁) ^ (p / (p - 1))
    ∀ x : EuclideanSpace ℝ (Fin N),
      TauCeti.truncatedWolffPotential
        ((volume.withDensity fun _ ↦ (1 : ℝ≥0∞)).restrict B₁ + volume) 1 p (N : ℝ)
        (2 * Metric.diam B₁) x ≤ ENNReal.ofReal C_W := by
  intro B₁ v₁ C_W x
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hv₁_nn : 0 ≤ v₁ := ENNReal.toReal_nonneg
  have hdiam_pos : 0 < 2 * Metric.diam B₁ := by
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1
    have hmem : (1 / 2 : ℝ) • e₀ ∈ B₁ := by
      simp [B₁, Metric.mem_ball, dist_zero_right, norm_smul, e₀]
      norm_num
    have h0mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ B₁ := Metric.mem_ball_self one_pos
    have hle : dist ((1 / 2 : ℝ) • e₀) 0 ≤ Metric.diam B₁ :=
      Metric.dist_le_diam_of_mem Metric.isBounded_ball hmem h0mem
    have hdist : dist ((1 / 2 : ℝ) • e₀) 0 = 1 / 2 := by
      simp [dist_zero_right, norm_smul, e₀]
    linarith
  have hmeas_le : (volume.withDensity fun _ ↦ (1 : ℝ≥0∞)).restrict B₁ + volume ≤
      (2 : ℝ≥0∞) • volume := Measure.le_iff.mpr fun A _ ↦ by
    rw [add_apply,
      show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one, smul_apply, smul_eq_mul, two_mul]
    exact add_le_add (Measure.restrict_apply_le B₁ A) le_rfl
  have hball : ∀ r ∈ Ioc (0 : ℝ) (2 * Metric.diam B₁),
      (((volume.withDensity fun _ ↦ (1 : ℝ≥0∞)).restrict B₁ + volume :
        Measure (EuclideanSpace ℝ (Fin N))) (Metric.ball x r)) ≤
        ENNReal.ofReal (2 * v₁ * r ^ (N : ℝ)) := fun r ⟨hr0, _⟩ ↦ by
    refine (Measure.le_iff.mp hmeas_le (Metric.ball x r) measurableSet_ball).trans_eq ?_
    rw [smul_apply, smul_eq_mul, volume_ball_eq_ofReal_pow x hr0,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N)))
        (r := 1)).ne, Real.rpow_natCast]
    calc (2 : ℝ≥0∞) * (ENNReal.ofReal (r ^ N) * ENNReal.ofReal v₁)
        = ENNReal.ofReal 2 * ENNReal.ofReal (v₁ * r ^ N) := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [show (2 : ℝ≥0∞) * (ENNReal.ofReal (r ^ N) * ENNReal.ofReal v₁) =
            ENNReal.ofReal 2 * (ENNReal.ofReal (r ^ N) * ENNReal.ofReal v₁) from
            congrArg (· * _) h2, mul_comm (ENNReal.ofReal (r ^ N)),
            ← ENNReal.ofReal_mul hv₁_nn]
      _ = ENNReal.ofReal (2 * v₁ * r ^ N) := by
          rw [← ENNReal.ofReal_mul zero_le_two, mul_assoc]
  have hσ : (N : ℝ) - 1 * p < (N : ℝ) := by linarith [zero_lt_one.trans hp1]
  have hmain := TauCeti.truncatedWolffPotential_le_of_measure_ball_le hp1 hdiam_pos hσ
    (mul_nonneg zero_le_two hv₁_nn) hball
  refine hmain.trans_eq ?_
  congr 1; simp only [C_W, one_mul, sub_sub_cancel]

/-- Base case (under standard Lean axioms) 1 for `ae_eq_essLiminfOn_of_isPCapDiffuseOn`: the trivial
zero solution on
$B_1(0) \subseteq \mathbb{R}^N$. -/
theorem ae_eq_essLiminfOn_base_zero {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (σ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure (σ.restrict (Metric.ball 0 1))]
    (hσ : IsPCapDiffuseOn p (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) σ) :
    (0 : EuclideanSpace ℝ (Fin N) → EReal) =ᵐ[σ.restrict (Metric.ball 0 1)]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator
        (essLiminfOn (Metric.ball 0 1) 0) :=
  ae_eq_essLiminfOn_of_isPCapDiffuseOn hp1 hpN Metric.isOpen_ball Metric.isBounded_ball
    (isRenormalizedPLaplaceSol_zero (zero_lt_one.trans hp1) (Metric.ball 0 1)) σ hσ

/-- Base case (under standard Lean axioms) 2 for `ae_eq_essLiminfOn_of_isPCapDiffuseOn`: on $B_1(0)
\subseteq
\mathbb{R}^3$ ($p = 2$, $\nu = 0$), the singleton indicator $v = \mathbf{1}_{\{0\}}$ is a genuine
renormalized solution with $\mathrm{cap}_2(\{0\}) = 0$, hence vanishes $\sigma$-a.e. for every
finite $2$-capacity diffuse measure $\sigma$. -/
theorem ae_eq_essLiminfOn_base_singleton_indicator_R3
    (σ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure (σ.restrict (Metric.ball 0 1))]
    (hσ : IsPCapDiffuseOn 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) σ) :
    (indicator ({0} : Set (EuclideanSpace ℝ (Fin 3))) fun _ ↦ (1 : EReal)) =ᵐ[
        σ.restrict (Metric.ball 0 1)]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
        (essLiminfOn (Metric.ball 0 1)
          (indicator ({0} : Set (EuclideanSpace ℝ (Fin 3))) fun _ ↦ (1 : EReal))) :=
  ae_eq_essLiminfOn_of_isPCapDiffuseOn one_lt_two (by norm_num) Metric.isOpen_ball
    Metric.isBounded_ball kilpelainenMaly_sharp_pointwise_without_essLiminf.1 σ hσ

/-- Sharpness (under standard Lean axioms) counterexample for
  `ae_eq_essLiminfOn_of_isPCapDiffuseOn`:
dropping
`IsPCapDiffuseOn p Ω σ` fails for $\sigma = \delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ ($p = 2$,
$\nu = 0$), since $v = \mathbf{1}_{\{0\}}$ is a renormalized solution while
$\mathbf{1}_{B_1} v_*^{B_1} = 0$. -/
theorem ae_eq_essLiminfOn_sharp_nonDiffuse :
    let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let v : EuclideanSpace ℝ (Fin 3) → EReal := indicator ({0} : Set _) fun _ ↦ (1 : EReal)
    IsRenormalizedPLaplaceSol 2 B₁ 0 v ∧
    ¬ (v =ᵐ[(Measure.dirac 0).restrict B₁] B₁.indicator (essLiminfOn B₁ v)) := by
  intro B₁ v
  have hv_sol : IsRenormalizedPLaplaceSol 2 B₁ 0 v :=
    kilpelainenMaly_sharp_pointwise_without_essLiminf.1
  refine ⟨hv_sol, fun hae ↦ ?_⟩
  have hzero : ∀ x ∈ B₁, essLiminfOn B₁ v x = 0 := fun x hx ↦ by
    have hae_vol : v =ᵐ[volume.restrict B₁] (0 : EuclideanSpace ℝ (Fin 3) → EReal) := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball]
      refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton 0)
      by_contra hne; exact hy.1 (by dsimp only [v]; rw [indicator_of_notMem hne]; rfl)
    rw [essLiminfOn_congr_ae hae_vol x,
      ← isEssLowerSemicontinuousOn_iff.mp (isEssLowerSemicontinuousOn_zero Metric.isOpen_ball) x hx]
    rfl
  have hdirac_rest : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))).restrict B₁ = Measure.dirac 0 :=
    Measure.restrict_eq_self_of_ae_mem (by simp [B₁])
  rw [hdirac_rest] at hae
  have h0 : v 0 = B₁.indicator (essLiminfOn B₁ v) 0 := by
    by_contra hne
    have hle : (1 : ℝ≥0∞) ≤ Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))
        {x | v x ≠ B₁.indicator (essLiminfOn B₁ v) x} := by
      calc (1 : ℝ≥0∞) = Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)) {0} := by simp
        _ ≤ Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))
            {x | v x ≠ B₁.indicator (essLiminfOn B₁ v) x} :=
          measure_mono (singleton_subset_iff.mpr hne)
    rw [ae_iff.mp hae] at hle
    exact not_le_of_gt zero_lt_one hle
  rw [indicator_of_mem (Metric.mem_ball_self one_pos),
    hzero 0 (Metric.mem_ball_self one_pos)] at h0
  simp [v] at h0

/-- Active non-vacuity witness for `phucVerbitsky_monotoneComparison_proved`: on
$B_1(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p \le N$), comparing $\mu = 0$ against
$\nu = \mathrm{volume}$ yields an essentially lower semicontinuous renormalized solution $v$ for
$\mathrm{volume}$ with $0 \le v$ on $B_1(0)$ and strictly positive value $(0 : \mathrm{EReal}) <
v(0)$. -/
theorem phucVerbitsky_comparison_nontrivial_pos_unitBall {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p B₁ volume v ∧ IsEssLowerSemicontinuousOn B₁ v ∧
      (∀ x ∈ B₁, essLiminfOn B₁ 0 x ≤ v x) ∧ (0 : EReal) < v 0 := by
  intro B₁
  have hvol_lt : volume B₁ < ⊤ := Metric.isBounded_ball.measure_lt_top
  obtain ⟨v, hv_sol, hv_lsc, hv_ge⟩ := phucVerbitsky_monotoneComparison_proved hp1 hpN
    Metric.isOpen_ball Metric.isBounded_ball (μ := 0) (by simp) hvol_lt
    (fun _ ↦ by simp) (isRenormalizedPLaplaceSol_zero (zero_lt_one.trans hp1) B₁)
  have hW_pos := truncatedWolffPotential_volume_ball_zero_pos hp1 hpN
  have hKM := ((kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose_spec.2
    B₁ Metric.isOpen_ball Metric.isBounded_ball volume hvol_lt v hv_sol).2 0
    (Metric.mem_ball_self one_pos)
  have hK1 : 0 < kilpelainenMalyWolffConstPure (N := N) hp1 hpN :=
    kilpelainenMalyWolffConstPure_pos hp1 hpN
  have hmul_pos : (0 : EReal) <
      ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (volume.restrict B₁) 1 p (N : ℝ)
          (Metric.infDist 0 B₁ᶜ / 3) 0 : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_pos.mpr (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK1)).ne'
      hW_pos.ne')
  have hv0_eq : essLiminfOn B₁ v 0 = v 0 :=
    (isEssLowerSemicontinuousOn_iff.mp hv_lsc 0 (Metric.mem_ball_self one_pos)).symm
  exact ⟨v, hv_sol, hv_lsc, hv_ge, hmul_pos.trans_le (hKM.1.trans_eq hv0_eq)⟩

/-- Pure-refutation under standard Lean axioms of the Phuc–Verbitsky (2008) reversed-order
comparison erratum on
$B_1(0) \subseteq \mathbb{R}^N$ ($1 < p \le N$, $\mu = \delta_0$, $\nu = 0$):
$\nu|_{B_1} \le \mu|_{B_1}$ holds, yet the renormalized solution for $\delta_0$ is not dominated by
any essentially lower semicontinuous renormalized solution for $\nu = 0$. -/
theorem not_monotoneComparison_reversed_ball_proved {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    (0 : Measure (EuclideanSpace ℝ (Fin N))).restrict B₁ ≤ (Measure.dirac 0).restrict B₁ ∧
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p B₁ (Measure.dirac 0) u ∧
      ¬ ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
          IsRenormalizedPLaplaceSol p B₁ 0 v ∧ IsEssLowerSemicontinuousOn B₁ v ∧
          ∀ x ∈ B₁, essLiminfOn B₁ u x ≤ v x := by
  intro B₁
  have hμ : (Measure.dirac (0 : EuclideanSpace ℝ (Fin N))) B₁ < ⊤ := measure_lt_top _ _
  obtain ⟨u, hu_sol, _, _⟩ := phucVerbitsky_monotoneComparison_proved hp1 hpN
    Metric.isOpen_ball Metric.isBounded_ball (μ := 0) (by simp) hμ
    (fun _ ↦ by simp) (isRenormalizedPLaplaceSol_zero (zero_lt_one.trans hp1) B₁)
  have hdist_pos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) B₁ᶜ / 3 :=
    infDist_zero_unitBall_div_three_pos
  have hdirac_rest : (Measure.dirac (0 : EuclideanSpace ℝ (Fin N))).restrict B₁ = Measure.dirac 0 :=
    Measure.restrict_eq_self_of_ae_mem (by simp [B₁])
  have hW_top : TauCeti.truncatedWolffPotential
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin N))).restrict B₁) 1 p (N : ℝ)
      (Metric.infDist 0 B₁ᶜ / 3) 0 = (⊤ : ℝ≥0∞) := by
    rw [hdirac_rest]
    exact TauCeti.truncatedWolffPotential_dirac_self 0 (α := 1) (s := (N : ℝ)) hp1
      (by linarith) hdist_pos
  have hu_pos : (0 : EReal) < essLiminfOn B₁ u 0 := by
    have hKM := ((kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN).choose_spec.2
      B₁ Metric.isOpen_ball Metric.isBounded_ball (Measure.dirac 0) hμ u hu_sol).2 0
      (Metric.mem_ball_self one_pos)
    have hK1 : 0 < kilpelainenMalyWolffConstPure (N := N) hp1 hpN :=
      kilpelainenMalyWolffConstPure_pos hp1 hpN
    have hmul_top :
        ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
          TauCeti.truncatedWolffPotential
            ((Measure.dirac (0 : EuclideanSpace ℝ (Fin N))).restrict B₁) 1 p (N : ℝ)
            (Metric.infDist 0 B₁ᶜ / 3) 0 = ⊤ := by
      rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK1)).ne']
    have hlb : ((ENNReal.ofReal (kilpelainenMalyWolffConstPure (N := N) hp1 hpN)⁻¹ *
          TauCeti.truncatedWolffPotential
            ((Measure.dirac (0 : EuclideanSpace ℝ (Fin N))).restrict B₁) 1 p (N : ℝ)
            (Metric.infDist 0 B₁ᶜ / 3) 0 : ℝ≥0∞) : EReal) ≤ essLiminfOn B₁ u 0 :=
      hKM.1
    rw [hmul_top] at hlb
    exact EReal.zero_lt_top.trans_le hlb
  exact ⟨fun _ ↦ by simp, u, hu_sol, phucVerbitsky_comparison_sharp_reversed_order hp1
    Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self one_pos) hu_pos⟩

private lemma unitBall_wolff_barrier_step {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) (x : EuclideanSpace ℝ (Fin N)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let K₁ : ℝ := kilpelainenMalyWolffConstPure (N := N) hp1 hpN
    let v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
    let C_W : ℝ := (2 * v₁) ^ (1 / (p - 1)) * ((p - 1) / p) *
      (2 * Metric.diam B₁) ^ (p / (p - 1))
    ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential
      (((volume.withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ)).restrict B₁ + volume).restrict B₁)
      1 p (N : ℝ) (2 * Metric.diam B₁) x ≤ ENNReal.ofReal (K₁ * C_W + 1) := by
  intro B₁ K₁ v₁ C_W
  have hK₁ : 0 < K₁ := kilpelainenMalyWolffConstPure_pos hp1 hpN
  have hdom :
      ((volume.withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ)).restrict B₁ + volume).restrict B₁ ≤
        (volume.withDensity fun _ ↦ (1 : ℝ≥0∞)).restrict B₁ + volume :=
    Measure.restrict_le_self.trans_eq (by simp)
  have h1 := TauCeti.truncatedWolffPotential_mono hdom 1 hp1 (N : ℝ) (2 * Metric.diam B₁) x
  have h2 := h1.trans (wolffPotential_two_mul_volume_ball_le hp1 x)
  refine (mul_le_mul_of_nonneg_left h2 zero_le).trans ?_
  rw [← ENNReal.ofReal_mul hK₁.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Active non-vacuity witness for `exists_ae_barrier_nonlinear_sol`: on $B_1(0) \subseteq
\mathbb{R}^N$ ($N \ge 1$, $1 < p \le N$) with $\mu = \mathrm{volume}$ and bounded nonlinearity
$\Phi(t) = \min(\max(t, 0), 1)$, there exists a nonnegative renormalized solution $u$ of
$-\Delta_p u = \Phi(u_{\mathbb{R}})\,dx|_{B_1} + \mathrm{volume}$ with strictly positive value
$(0 : \mathrm{EReal}) < u(0)$ and uniform $L^\infty$ barrier bound. -/
theorem exists_ae_barrier_nonlinear_sol_unitBall_witness {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let Φ : ℝ → ℝ := fun t ↦ min (max t 0) 1
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p B₁
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict B₁ + volume) u ∧
      (∀ x ∈ B₁, (0 : EReal) ≤ u x) ∧ (0 : EReal) < u 0 := by
  intro B₁ Φ
  have hΦ_cont : Continuous Φ := (continuous_id.max continuous_const).min continuous_const
  have hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht ↦ le_min (le_max_of_le_left ht) zero_le_one
  have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a _ b _ hab ↦
    min_le_min (max_le_max_right 0 hab) le_rfl
  let K₁ : ℝ := kilpelainenMalyWolffConstPure (N := N) hp1 hpN
  have hK₁ : 0 < K₁ := kilpelainenMalyWolffConstPure_pos hp1 hpN
  obtain ⟨u, hu_sol, hu_nn, hu_lb, _⟩ := exists_ae_barrier_nonlinear_sol hp1 hpN
    Metric.isOpen_ball Metric.isBounded_ball Metric.isBounded_ball.measure_lt_top
    hΦ_cont hΦ_nn hΦ_mono (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
    (Eventually.of_forall fun _ ↦ min_le_right _ _)
    (Eventually.of_forall fun x ↦ unitBall_wolff_barrier_step hp1 hpN x)
  have hW_pos := truncatedWolffPotential_volume_ball_zero_pos hp1 hpN
  have hmul_pos : (0 : EReal) <
      ((ENNReal.ofReal K₁⁻¹ * TauCeti.truncatedWolffPotential (volume.restrict B₁) 1 p (N : ℝ)
        (Metric.infDist 0 B₁ᶜ / 3) 0 : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_pos.mpr (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK₁)).ne'
      hW_pos.ne')
  exact ⟨u, hu_sol, hu_nn, hmul_pos.trans_le (hu_lb 0 (Metric.mem_ball_self one_pos))⟩

/-- Active non-vacuity witness for `exists_pointwise_barrier_nonlinear_sol`: on $B_1(0) \subseteq
\mathbb{R}^N$ ($N \ge 1$, $1 < p \le N$) with $\mu = \mathrm{volume}$, bounded nonlinearity
$\Phi(t) = \min(\max(t, 0), 1)$, and constant Wolff barrier $B$, there exists a nonnegative
renormalized solution $u$ of $-\Delta_p u = \Phi(u_{\mathbb{R}})\,dx|_{B_1} + \mathrm{volume}$
satisfying $0 \le u(x) \le B$ pointwise for all $x \in B_1(0)$ and $(0 : \mathrm{EReal}) < u(0)$. -/
theorem exists_pointwise_barrier_nonlinear_sol_unitBall_witness {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let Φ : ℝ → ℝ := fun t ↦ min (max t 0) 1
    let K₁ : ℝ := kilpelainenMalyWolffConstPure (N := N) hp1 hpN
    let v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
    let C_W : ℝ := (2 * v₁) ^ (1 / (p - 1)) * ((p - 1) / p) *
      (2 * Metric.diam B₁) ^ (p / (p - 1))
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p B₁
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict B₁ + volume) u ∧
      (∀ x ∈ B₁, (0 : EReal) ≤ u x ∧ u x ≤ (ENNReal.ofReal (K₁ * C_W + 1) : EReal)) ∧
      (0 : EReal) < u 0 := by
  intro B₁ Φ K₁ v₁ C_W
  have hΦ_cont : Continuous Φ := (continuous_id.max continuous_const).min continuous_const
  have hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht ↦ le_min (le_max_of_le_left ht) zero_le_one
  have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a _ b _ hab ↦
    min_le_min (max_le_max_right 0 hab) le_rfl
  have hK₁ : 0 < K₁ := kilpelainenMalyWolffConstPure_pos hp1 hpN
  obtain ⟨u, hu_sol, hu_nn, hu_lb, hu_ub⟩ := exists_pointwise_barrier_nonlinear_sol hp1 hpN
    Metric.isOpen_ball Metric.isBounded_ball Metric.isBounded_ball.measure_lt_top
    hΦ_cont hΦ_nn hΦ_mono (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
    (Eventually.of_forall fun _ ↦ min_le_right _ _)
    (fun x _ ↦ unitBall_wolff_barrier_step hp1 hpN x)
  have hW_pos := truncatedWolffPotential_volume_ball_zero_pos hp1 hpN
  have hmul_pos : (0 : EReal) <
      ((ENNReal.ofReal K₁⁻¹ * TauCeti.truncatedWolffPotential (volume.restrict B₁) 1 p (N : ℝ)
        (Metric.infDist 0 B₁ᶜ / 3) 0 : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_pos.mpr (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK₁)).ne'
      hW_pos.ne')
  exact ⟨u, hu_sol, fun x hx ↦ ⟨hu_nn x hx, hu_ub x hx⟩,
    hmul_pos.trans_le (hu_lb 0 (Metric.mem_ball_self one_pos))⟩

end StandardAxiomsWitnesses

end TauCeti.PDE
