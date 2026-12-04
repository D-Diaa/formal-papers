/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.SmirnovDomains.LavrentievSmirnov
import PaperLib.Analysis.Complex.SmirnovDomains.SmirnovCauchy
import PaperLib.Analysis.Complex.SmirnovDomains.VanishingMoments

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Calculus.MetricVariation

/-!
# Smirnov Domain Boundary Theory, Cauchy Integrals, and Maximum Principle

This module develops the boundary-value theory of the Smirnov class $E^1(\Omega)$ and Smirnov
domains in $\mathbb{C}$ on top of `PaperLib.Analysis.Complex.SmirnovDomains.Class`:

1. **Level-curve length bound and $H^\infty(\Omega) \subseteq E^1(\Omega)$ (standard Lean axioms)**:
   via the maximum modulus principle on inscribed chord variations, every conformal level curve
   $\Gamma_r : t \mapsto \varphi(r e^{it})$ ($0 < r < 1$) has arc length bounded by
   `PaperLib.SmirnovDomains.pathLength γ a b`, yielding the unconditional inclusion
   `PaperLib.SmirnovDomains.memSmirnovClass_of_memHInfty`.
2. **Main Smirnov boundary-value theorems and corollaries (standard Lean axioms)**:
   Lavrentiev's outer-derivative theorem for chord-arc domains
   (`PaperLib.SmirnovDomains.isSmirnovDomain_of_isLavrentievCurve`), Smirnov–Privalov boundary
   traces and Cauchy
   integral formulas on $E^1(\Omega)$
   (`PaperLib.SmirnovDomains.ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass`), and the
   Golubev–Privalov–Smirnov vanishing-moments criterion for $H^\infty(\Omega)$ on Smirnov domains
   (`PaperLib.SmirnovDomains.memHInfty_of_vanishing_moments`), together with power closure, the
   Smirnov maximum
   principle, and isometric $H^\infty$/$L^\infty$ norm equality.
3. **Base case and hypothesis-sharpness counterexamples (standard Lean axioms)**: functions
   holomorphic on an open neighborhood of $\overline{\Omega}$ unconditionally satisfy $H^\infty$
   membership, boundary traces, and vanishing moments
   (`PaperLib.SmirnovDomains.memHInfty_and_moments_eq_zero_of_differentiableOn_nhd`), whereas the
   reciprocal atomic
   singular inner function `PaperLib.SmirnovDomains.singularInnerReciprocal` and a boundary-modified
   pole witness
   certify the sharpness of vanishing moments, Smirnov-class membership, and nontangential
   boundary traces (`PaperLib.SmirnovDomains.singularInnerReciprocal_sharpness`,
   `PaperLib.SmirnovDomains.exists_not_memHInfty_without_boundaryTrace`).

## Main declarations

* `PaperLib.SmirnovDomains.integral_norm_deriv_conformalLevelCurve_le_pathLength`,
  `PaperLib.SmirnovDomains.memSmirnovClass_of_memHInfty`: level-curve length bound and inclusion
  $H^\infty(\Omega) \subseteq E^1(\Omega)$ under standard Lean axioms on positively oriented
  rectifiable Jordan domains.
* `PaperLib.SmirnovDomains.isSmirnovDomain_of_isLavrentievCurve`,
  `PaperLib.SmirnovDomains.ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.memHInfty_of_vanishing_moments`: Lavrentiev Smirnov domain theorem,
  $E^1(\Omega)$
  nontangential boundary values and Cauchy formulas, and vanishing-moment membership in
  $H^\infty(\Omega)$.
* `PaperLib.SmirnovDomains.ae_exists_hasNontangentialLimitAt_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.integrable_arcLengthMeasure_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.contourIntegrable_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.cauchyIntegral_eq_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.cauchyIntegral_eq_zero_of_notMem_closure_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.contourIntegral_pow_mul_eq_zero_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.contourIntegral_mul_pow_eq_zero_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.memSmirnovClass_of_vanishing_moments`,
  `PaperLib.SmirnovDomains.pow_memSmirnovClass_of_memLp_top`,
  `PaperLib.SmirnovDomains.norm_le_eLpNorm_top_of_memSmirnovClass`,
  `PaperLib.SmirnovDomains.memHInfty_of_memSmirnovClass_memLp_top`,
  `PaperLib.SmirnovDomains.hInftyNorm_eq_eLpNorm_top`,
  `PaperLib.SmirnovDomains.exists_memHInfty_of_vanishing_moments`: Smirnov boundary projections,
  power closure,
  Smirnov maximum principle, and isometric boundary-trace characterization.
* `PaperLib.SmirnovDomains.memHInfty_and_moments_eq_zero_of_differentiableOn_nhd`,
  `PaperLib.SmirnovDomains.singularInnerReciprocal`,
  `PaperLib.SmirnovDomains.singularInnerReciprocal_sharpness`,
  `PaperLib.SmirnovDomains.exists_not_memHInfty_without_boundaryTrace`: neighborhood-holomorphic
  base case and
  unit-disc sharpness counterexamples under standard Lean axioms.

## References

* M. A. Lavrentiev, "Boundary problems in the theory of univalent functions" (Russian),
  *Mat. Sb. (N.S.)* **1(43)** (1936), 815–846.
* V. I. Smirnov, "Sur les formules de Cauchy et de Green et quelques problèmes qui s'y
  rattachent", *Izv. Akad. Nauk SSSR* **1932** (1932), 337–372.
* I. I. Privalov, *Randeigenschaften analytischer Funktionen*, 2nd ed., Berlin (1956).
* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 10.
* D. S. Jerison and C. E. Kenig, "Hardy spaces, $A_\infty$, and singular integrals on
  chord-arc domains", *Math. Scand.* **50** (1982), no. 2, 221–247.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 7.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Level-Curve Length Bound and $H^\infty(\Omega) \subseteq E^1(\Omega)$ -/

section LevelCurveLengthAndHInfty

private lemma unitCircleCurve_add (s t : ℝ) :
    unitCircleCurve s * unitCircleCurve t = unitCircleCurve (s + t) := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply, unitCircleCurve_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma unitCircleCurve_add_two_pi (t : ℝ) :
    unitCircleCurve (t + 2 * Real.pi) = unitCircleCurve t := by
  rw [← unitCircleCurve_add, unitCircleCurve_two_pi, mul_one]

private lemma eVariationOn_conformalBoundary_eq {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (2 * Real.pi)) :
    eVariationOn (fun θ ↦ φ (unitCircleCurve θ)) (Icc θ₀ (θ₀ + 2 * Real.pi)) =
      eVariationOn γ (Icc a b) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  obtain ⟨hγ, -, -, -, -, -, -, τ, hτ_cont, hτ_mono, hτa, hτb, hτ_eq⟩ :=
    (isConformalJordanParametrization_iff Ω γ a b φ).mp hφ
  have hvar0 : eVariationOn ψ (Icc 0 (2 * Real.pi)) = eVariationOn γ (Icc a b) := by
    have himg : τ '' Icc a b = Icc 0 (2 * Real.pi) := by
      rw [hτ_cont.image_Icc_of_monotoneOn hγ.le hτ_mono.monotoneOn, hτa, hτb]
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn ψ τ hτ_mono.monotoneOn]
    exact eVariationOn.eq_of_eqOn fun t ht ↦ hτ_eq t ht
  have h2 : 2 * Real.pi ≤ θ₀ + 2 * Real.pi := by linarith [hθ₀.1]
  let σ : ℝ → ℝ := fun s ↦ s + 2 * Real.pi
  have hσ_mono : MonotoneOn σ (Icc 0 θ₀) := fun _ _ _ _ hst ↦ by dsimp only [σ]; linarith
  have hσ_cont : ContinuousOn σ (Icc 0 θ₀) :=
    (continuous_id.add continuous_const : Continuous σ).continuousOn
  have hσ_img : σ '' Icc 0 θ₀ = Icc (2 * Real.pi) (θ₀ + 2 * Real.pi) := by
    rw [hσ_cont.image_Icc_of_monotoneOn hθ₀.1 hσ_mono]
    simp [σ]
  have hshift : eVariationOn ψ (Icc (2 * Real.pi) (θ₀ + 2 * Real.pi)) =
      eVariationOn ψ (Icc 0 θ₀) := by
    rw [← hσ_img, ← eVariationOn.comp_eq_of_monotoneOn ψ σ hσ_mono]
    exact eVariationOn.eq_of_eqOn fun s _ ↦ by
      dsimp only [ψ, σ, Function.comp_apply]
      rw [unitCircleCurve_add_two_pi]
  change eVariationOn ψ (Icc θ₀ (θ₀ + 2 * Real.pi)) = eVariationOn γ (Icc a b)
  rw [← Icc_union_Icc_eq_Icc hθ₀.2 h2, eVariationOn.union ψ (isGreatest_Icc hθ₀.2) (isLeast_Icc h2),
    hshift, add_comm, ← eVariationOn.union ψ (isGreatest_Icc hθ₀.1) (isLeast_Icc hθ₀.2),
    Icc_union_Icc_eq_Icc hθ₀.1 hθ₀.2, hvar0]

private lemma eVariationOn_conformalLevelCurve_le {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    eVariationOn (conformalLevelCurve φ r) (Icc 0 (2 * Real.pi)) ≤ eVariationOn γ (Icc a b) := by
  classical
  have hγ := hφ.isRectifiableJordanCurve
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨n, u, hu_mono, hu_mem⟩
  let d : ℕ → ℂ := fun i ↦
    conformalLevelCurve φ r (u (i + 1)) - conformalLevelCurve φ r (u i)
  let c : ℕ → ℂ := fun i ↦ if d i = 0 then 1 else (‖d i‖ : ℂ) / d i
  have hc_norm : ∀ i, ‖c i‖ = 1 := fun i ↦ by
    dsimp only [c]
    split_ifs with h0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ i, c i * d i = (‖d i‖ : ℂ) := fun i ↦ by
    dsimp only [c]
    split_ifs with h0
    · simp [h0]
    · exact div_mul_cancel₀ _ h0
  let H : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range n,
      c i * (φ (z * unitCircleCurve (u (i + 1))) - φ (z * unitCircleCurve (u i)))
  have hrot_diff : ∀ t : ℝ, DifferentiableOn ℂ (fun z ↦ φ (z * unitCircleCurve t))
      (ball (0 : ℂ) 1) := fun t ↦
    (unitDisc_eq_ball ▸ hφ.differentiableOn).comp (differentiableOn_id.mul_const _) fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, norm_unitCircleCurve, mul_one]
      exact hz
  have hrot_cont : ∀ t : ℝ, ContinuousOn (fun z ↦ φ (z * unitCircleCurve t))
      (closure (ball (0 : ℂ) 1)) := fun t ↦ by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hφ.continuousOn_closedBall.comp (continuous_id.mul continuous_const).continuousOn
      fun z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_mul, norm_unitCircleCurve, mul_one]
        exact hz
  have hd_H : DiffContOnCl ℂ H (ball (0 : ℂ) 1) :=
    ⟨(DifferentiableOn.sum (u := Finset.range n) fun i _ ↦
        ((hrot_diff (u (i + 1))).sub (hrot_diff (u i))).const_mul (c i)).congr
        fun z _ ↦ by simp [H],
     fun z hz ↦ tendsto_finsetSum (Finset.range n) fun i _ ↦
        continuousWithinAt_const.mul ((hrot_cont (u (i + 1)) z hz).sub (hrot_cont (u i) z hz))⟩
  have hfront : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖H ζ‖ ≤ pathLength γ a b := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero, ← image_unitCircleCurve_Icc] at hζ
    rcases hζ with ⟨θ₀, hθ₀, rfl⟩
    let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
    let v : ℕ → ℝ := fun i ↦ θ₀ + u i
    have hv_mono : Monotone v := fun _ _ hij ↦ by dsimp only [v]; linarith [hu_mono hij]
    have hv_mem : ∀ i, v i ∈ Icc θ₀ (θ₀ + 2 * Real.pi) := fun i ↦
      ⟨by linarith [(hu_mem i).1], by linarith [(hu_mem i).2]⟩
    have hsum_le : ‖H (unitCircleCurve θ₀)‖ ≤
        ∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖ := by
      calc ‖H (unitCircleCurve θ₀)‖
          ≤ ∑ i ∈ Finset.range n,
              ‖c i * (φ (unitCircleCurve θ₀ * unitCircleCurve (u (i + 1))) -
                φ (unitCircleCurve θ₀ * unitCircleCurve (u i)))‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, hc_norm i, one_mul, unitCircleCurve_add, unitCircleCurve_add]
    have hed : ENNReal.ofReal (∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖) ≤
        eVariationOn γ (Icc a b) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      simp_rw [← dist_eq_norm, ← edist_dist]
      exact (eVariationOn.sum_le hv_mono hv_mem).trans_eq (eVariationOn_conformalBoundary_eq hφ hθ₀)
    have hreal : ∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖ ≤ pathLength γ a b := by
      rw [pathLength_def]
      simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
        ENNReal.toReal_mono hγ.boundedVariationOn hed
    exact hsum_le.trans hreal
  have hr_cl : (r : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  have hHr_le : ‖H (r : ℂ)‖ ≤ pathLength γ a b :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_H hfront hr_cl
  have hHr_eq : H (r : ℂ) = ((∑ i ∈ Finset.range n, ‖d i‖ : ℝ) : ℂ) := by
    have hterm : ∀ t : ℝ, φ ((r : ℂ) * unitCircleCurve t) = conformalLevelCurve φ r t := fun t ↦ by
      rw [conformalLevelCurve_apply, scaledCircleCurve_apply, unitCircleCurve_apply]
    simp_rw [H, hterm]
    calc ∑ i ∈ Finset.range n, c i * d i
        = ∑ i ∈ Finset.range n, (‖d i‖ : ℂ) := Finset.sum_congr rfl fun i _ ↦ hc_mul i
      _ = ((∑ i ∈ Finset.range n, ‖d i‖ : ℝ) : ℂ) := by push_cast; rfl
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, ‖d i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [hHr_eq, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg] at hHr_le
  calc ∑ i ∈ Finset.range n,
        edist (conformalLevelCurve φ r (u (i + 1))) (conformalLevelCurve φ r (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, ‖d i‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (pathLength γ a b) := ENNReal.ofReal_le_ofReal hHr_le
    _ = eVariationOn γ (Icc a b) := by
        rw [pathLength_def, ENNReal.ofReal_toReal hγ.boundedVariationOn]

private lemma contDiff_conformalLevelCurve {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ unitDisc)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContDiff ℝ 1 (conformalLevelCurve φ r) := by
  have h_eq : conformalLevelCurve φ r = φ ∘ scaledCircleCurve r :=
    funext fun t ↦ conformalLevelCurve_apply φ r t
  have hsc_c1 : ContDiff ℝ 1 (scaledCircleCurve r) := by
    have hsc : scaledCircleCurve r = fun t : ℝ ↦ (r : ℂ) * Complex.exp (t * Complex.I) :=
      funext (scaledCircleCurve_apply r)
    rw [hsc]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hφ_c1 : ContDiffOn ℝ 1 φ unitDisc :=
    (hφ.contDiffOn isOpen_unitDisc).restrict_scalars ℝ
  rw [h_eq]
  exact contDiff_iff_contDiffAt.mpr fun t ↦
    (hφ_c1.contDiffAt (isOpen_unitDisc.mem_nhds
      (scaledCircleCurve_mem_unitDisc hr0 hr1 t))).comp t hsc_c1.contDiffAt

/-- For any Carathéodory–Riemann conformal Jordan parametrization $\varphi : \overline{\mathbb{D}}
\to \overline{\Omega}$ of a rectifiable Jordan curve $\gamma$ on $[a, b]$ and every radius
$r \in (0, 1)$, the arc-length integral of the conformal level curve $t \mapsto \varphi(r e^{it})$
over $[0, 2\pi]$ is bounded by `PaperLib.SmirnovDomains.pathLength γ a b` (Duren 1970, Ch. 3). -/
theorem integral_norm_deriv_conformalLevelCurve_le_pathLength
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (conformalLevelCurve φ r) t‖ ≤ pathLength γ a b := by
  let η_r : ℝ → ℂ := conformalLevelCurve φ r
  have hη_c1 : ContDiff ℝ 1 η_r := contDiff_conformalLevelCurve hφ.differentiableOn hr.1.le hr.2
  have hcont_norm : Continuous (fun t ↦ ‖deriv η_r t‖) := (hη_c1.continuous_deriv le_rfl).norm
  have hint_Icc : IntegrableOn (fun t ↦ ‖deriv η_r t‖) (Icc 0 (2 * Real.pi)) volume :=
    hcont_norm.integrableOn_Icc
  have hevar_eq : eVariationOn η_r (Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖) := by
    rw [TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin hη_c1.contDiffOn,
      ← restrict_Ioo_eq_restrict_Icc]
    have hcongr : ∫⁻ t in Ioo 0 (2 * Real.pi), ‖derivWithin η_r (Icc 0 (2 * Real.pi)) t‖ₑ =
        ∫⁻ t in Ioo 0 (2 * Real.pi), ENNReal.ofReal ‖deriv η_r t‖ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), ofReal_norm]
    rw [hcongr, restrict_Ioo_eq_restrict_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hint_Icc
        (Eventually.of_forall fun _ ↦ norm_nonneg _),
      intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Icc_eq_integral_Ioc]
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖ :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
  have hle_evar := eVariationOn_conformalLevelCurve_le hφ hr
  rw [hevar_eq] at hle_evar
  rw [pathLength_def]
  simpa only [ENNReal.toReal_ofReal hint_nonneg] using
    ENNReal.toReal_mono hφ.isRectifiableJordanCurve.boundedVariationOn hle_evar

/-- Unconditional inclusion under standard Lean axioms $H^\infty(\Omega) \subseteq E^1(\Omega)$:
on any positively oriented rectifiable Jordan domain $\Omega$, every bounded holomorphic function
belongs to the Smirnov class `PaperLib.SmirnovDomains.MemSmirnovClass` (Duren 1970, Ch. 10). -/
theorem memSmirnovClass_of_memHInfty {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemHInfty Ω f) :
    MemSmirnovClass Ω γ a b f := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := (isPositivelyOrientedJordanDomain_iff Ω γ a b).mp hΩ
  rw [memSmirnovClass_iff]
  refine ⟨hf.differentiableOn, φ, hφ, pathLength γ a b * hInftyNorm Ω f, fun r hr ↦ ?_⟩
  let η_r : ℝ → ℂ := conformalLevelCurve φ r
  have hη_c1 : ContDiff ℝ 1 η_r := contDiff_conformalLevelCurve hφ.differentiableOn hr.1.le hr.2
  have hmem_Ω : ∀ t : ℝ, η_r t ∈ Ω := fun t ↦ by
    rw [← hφ.image_eq]
    exact ⟨scaledCircleCurve r t, scaledCircleCurve_mem_unitDisc hr.1.le hr.2 t,
      (conformalLevelCurve_apply φ r t).symm⟩
  have hcont_d : Continuous (fun t ↦ ‖deriv η_r t‖) := (hη_c1.continuous_deriv le_rfl).norm
  have hcont_f : Continuous (fun t ↦ ‖f (η_r t)‖) :=
    (hf.differentiableOn.continuousOn.comp_continuous hη_c1.continuous hmem_Ω).norm
  have hint1 : IntervalIntegrable (fun t ↦ ‖deriv η_r t‖ * ‖f (η_r t)‖) volume 0 (2 * Real.pi) :=
    (hcont_d.mul hcont_f).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ ‖deriv η_r t‖ * hInftyNorm Ω f) volume 0 (2 * Real.pi) :=
    (hcont_d.mul continuous_const).intervalIntegrable _ _
  calc ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖ * ‖f (η_r t)‖
      ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖ * hInftyNorm Ω f :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun t _ ↦
          mul_le_mul_of_nonneg_left (norm_le_hInftyNorm hf (hmem_Ω t)) (norm_nonneg _)
    _ = (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖) * hInftyNorm Ω f :=
        intervalIntegral.integral_mul_const _ _
    _ ≤ pathLength γ a b * hInftyNorm Ω f :=
        mul_le_mul_of_nonneg_right (integral_norm_deriv_conformalLevelCurve_le_pathLength hφ hr)
          (hInftyNorm_nonneg Ω f)

end LevelCurveLengthAndHInfty

/-! ### 2. Smirnov Domain Boundary Theorems and Corollaries -/

section MegatheoremsAndCorollaries

/-- **Lavrentiev's Smirnov Domain Theorem** (Lavrentiev 1936; Jerison–Kenig 1982; Pommerenke 1992,
Ch. 7): every positively oriented Jordan domain $\Omega$ bounded by a Lavrentiev (chord-arc) curve
$\gamma$ on $[a, b]$ is a Smirnov domain (`PaperLib.SmirnovDomains.IsSmirnovDomain`). -/
theorem isSmirnovDomain_of_isLavrentievCurve {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hγ : IsLavrentievCurve γ a b) :
    IsSmirnovDomain Ω γ a b := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := (isPositivelyOrientedJordanDomain_iff Ω γ a b).mp hΩ
  rw [isSmirnovDomain_iff]
  exact ⟨hΩ, φ, hφ, PaperLib.SmirnovDomains.isOuterFunction_deriv_of_isLavrentievCurve hφ hγ⟩

/-- **Smirnov–Privalov Boundary Trace and Cauchy Integral Theorem** (Smirnov 1928, 1932; Privalov
1950; Duren 1970, Ch. 10): on any positively oriented rectifiable Jordan domain $\Omega$ bounded by
$\gamma$ on $[a, b]$, every $f \in E^1(\Omega)$ admits nontangential boundary limits at arc-length
almost every boundary point, and when identified with its boundary trace satisfies arc-length
integrability, Cauchy's integral formula on $\Omega$, exterior Cauchy vanishing off
$\overline{\Omega}$, and vanishing polynomial moments. -/
theorem ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (_hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f) :
    (∀ᵐ ζ ∂(arcLengthMeasure γ a b), ∃ L : ℂ, HasNontangentialLimitAt Ω f ζ L) ∧
    (HasBoundaryTrace Ω γ a b f →
      Integrable f (arcLengthMeasure γ a b) ∧
      (∀ w ∈ Ω, f w = (2 * Real.pi * Complex.I)⁻¹ *
        contourIntegral γ a b (fun z ↦ f z / (z - w))) ∧
      (∀ w ∉ closure Ω, contourIntegral γ a b (fun z ↦ f z / (z - w)) = 0) ∧
      (∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0)) := by
  rw [memSmirnovClass_iff] at hf
  obtain ⟨hf_diff, φ, hφ, hbd⟩ := hf
  exact PaperLib.SmirnovDomains.memSmirnovClass_boundary_and_cauchy_of_param hφ hf_diff hbd

/-- Every $f \in E^1(\Omega)$ on a positively oriented rectifiable Jordan domain admits
nontangential boundary limits at arc-length almost every boundary point. -/
theorem ae_exists_hasNontangentialLimitAt_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f) :
    ∀ᵐ ζ ∂(arcLengthMeasure γ a b), ∃ L : ℂ, HasNontangentialLimitAt Ω f ζ L :=
  (ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass hΩ hf).1

/-- The nontangential boundary trace of any $f \in E^1(\Omega)$ on a positively oriented
rectifiable Jordan domain is integrable with respect to `PaperLib.SmirnovDomains.arcLengthMeasure`.
-/
theorem integrable_arcLengthMeasure_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) :
    Integrable f (arcLengthMeasure γ a b) :=
  ((ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass hΩ hf).2 hnt).1

/-- The nontangential boundary trace of any $f \in E^1(\Omega)$ on a positively oriented
rectifiable Jordan domain is contour integrable along $\gamma$
(`PaperLib.SmirnovDomains.ContourIntegrable`). -/
theorem contourIntegrable_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) :
    ContourIntegrable γ a b f :=
  have hγ := hΩ.isRectifiableJordanCurve
  contourIntegrable_of_integrable_arcLengthMeasure hγ.le hγ.continuousOn hγ.boundedVariationOn
    (integrable_arcLengthMeasure_of_memSmirnovClass hΩ hf hnt)

/-- Interior Cauchy integral representation for $f \in E^1(\Omega)$ in terms of its nontangential
boundary trace along $\gamma$. -/
theorem cauchyIntegral_eq_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) {w : ℂ} (hw : w ∈ Ω) :
    f w = (2 * Real.pi * Complex.I)⁻¹ * contourIntegral γ a b (fun z ↦ f z / (z - w)) :=
  ((ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass hΩ hf).2 hnt).2.1 w hw

/-- Exterior Cauchy integral vanishing off $\overline{\Omega}$ for $f \in E^1(\Omega)$ along
$\gamma$. -/
theorem cauchyIntegral_eq_zero_of_notMem_closure_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) {w : ℂ} (hw : w ∉ closure Ω) :
    contourIntegral γ a b (fun z ↦ f z / (z - w)) = 0 :=
  ((ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass hΩ hf).2 hnt).2.2.1 w hw

/-- Polynomial contour moments $\int_\gamma z^n f(z)\,dz$ vanish for every $f \in E^1(\Omega)$ with
nontangential boundary trace on $\gamma$. -/
theorem contourIntegral_pow_mul_eq_zero_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) (n : ℕ) :
    contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0 :=
  ((ae_hasNontangentialLimitAt_and_cauchy_of_memSmirnovClass hΩ hf).2 hnt).2.2.2 n

/-- Commuted polynomial contour moments $\int_\gamma f(z) z^n\,dz = 0$ for $f \in E^1(\Omega)$. -/
theorem contourIntegral_mul_pow_eq_zero_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) (n : ℕ) :
    contourIntegral γ a b (fun z ↦ f z * z ^ n) = 0 := by
  rw [show (fun z ↦ f z * z ^ n) = fun z ↦ z ^ n * f z by ext z; ring]
  exact contourIntegral_pow_mul_eq_zero_of_memSmirnovClass hΩ hf hnt n

/-- On a Smirnov domain, every holomorphic function with $L^\infty(\Gamma, ds)$ nontangential
boundary trace and vanishing polynomial moments belongs to $E^1(\Omega)$. -/
theorem memSmirnovClass_of_vanishing_moments
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf_diff : DifferentiableOn ℂ f Ω)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hmom : ∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0) :
    MemSmirnovClass Ω γ a b f :=
  memSmirnovClass_of_memHInfty hΩ.isPositivelyOrientedJordanDomain
    (memHInfty_of_vanishing_moments hΩ hf_diff hnt hLp hmom).1

/-- Power closure of $E^1(\Omega) \cap L^\infty(\Gamma, ds)$ on a Smirnov domain: if
$f \in E^1(\Omega)$ has nontangential boundary trace in $L^\infty(\Gamma, ds)$, then
$f^n \in E^1(\Omega)$ for every $n \in \mathbb{N}$. -/
theorem pow_memSmirnovClass_of_memLp_top
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b)) (n : ℕ) :
    MemSmirnovClass Ω γ a b (fun z ↦ f z ^ n) := by
  have hinf : MemHInfty Ω f :=
    (memHInfty_of_vanishing_moments hΩ hf.differentiableOn hnt hLp
      (contourIntegral_pow_mul_eq_zero_of_memSmirnovClass
        hΩ.isPositivelyOrientedJordanDomain hf hnt)).1
  exact memSmirnovClass_of_memHInfty hΩ.isPositivelyOrientedJordanDomain (hinf.pow n)

private lemma le_of_pow_le_mul_pow {x y : ℝ} (C : ℝ) (hy : 0 ≤ y)
    (h : ∀ k : ℕ, 1 ≤ k → x ^ k ≤ C * y ^ k) : x ≤ y := by
  by_contra! hlt
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have h1 := h 1 le_rfl
    simp only [pow_one, mul_zero] at h1
    linarith
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div hy_pos).mpr hlt)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero] at hk
      exact lt_irrefl _ ((le_max_right C 1).trans_lt hk)
    · have hk_le : (x / y) ^ k ≤ max C 1 :=
        (div_pow x y k ▸ (div_le_iff₀ (pow_pos hy_pos k)).mpr (h k hk_pos)).trans (le_max_left C 1)
      exact lt_irrefl _ (hk_le.trans_lt hk)

/-- **Smirnov Maximum Principle**: on a Smirnov domain $\Omega$, every $f \in E^1(\Omega)$ with
nontangential boundary trace in $L^\infty(\Gamma, ds)$ satisfies
$\|f(w)\| \le \|f\|_{L^\infty(\Gamma, ds)}$ for all $w \in \Omega$. -/
theorem norm_le_eLpNorm_top_of_memSmirnovClass
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    {w : ℂ} (hw : w ∈ Ω) :
    ‖f w‖ ≤ (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal := by
  set μ := arcLengthMeasure γ a b
  set M : ℝ := (eLpNorm f ⊤ μ).toReal
  have hγ := hΩ.isPositivelyOrientedJordanDomain.isRectifiableJordanCurve
  have hd_pos : 0 < infDist w (γ '' Icc a b) :=
    (hγ.isCompact_image.isClosed.notMem_iff_infDist_pos
      ⟨γ a, a, left_mem_Icc.mpr hγ.le, rfl⟩).mp
      (mem_boundedComponent_iff.mp (hΩ.isPositivelyOrientedJordanDomain.eq_boundedComponent ▸ hw)).1
  have hae_top : ∀ᵐ z ∂μ, ‖f z‖ ≤ M := by
    filter_upwards [ae_le_essSup (f := fun z ↦ ‖f z‖ₑ) (μ := μ)] with z hz
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hLp.aestronglyMeasurable] at hz
    simpa [M] using ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne hz
  refine le_of_pow_le_mul_pow
    ((2 * Real.pi)⁻¹ * pathLength γ a b / infDist w (γ '' Icc a b)) ENNReal.toReal_nonneg
    fun k _ ↦ ?_
  have hnorm_eq : ‖f w‖ ^ k =
      (2 * Real.pi)⁻¹ * ‖contourIntegral γ a b (fun z ↦ f z ^ k / (z - w))‖ := by
    simpa [norm_mul, norm_inv, norm_pow, abs_of_pos Real.pi_pos] using
      congrArg norm (cauchyIntegral_eq_of_memSmirnovClass
        hΩ.isPositivelyOrientedJordanDomain (pow_memSmirnovClass_of_memLp_top hΩ hf hnt hLp k)
        (hnt.pow k) hw)
  have hquot_meas : AEStronglyMeasurable (fun z ↦ f z ^ k / (z - w)) μ :=
    ((hLp.aestronglyMeasurable.pow k).mul
      (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv (f z ^ k) (z - w)).symm)
  have hquot_ae : ∀ᵐ z ∂μ, ‖f z ^ k / (z - w)‖ ≤ M ^ k / infDist w (γ '' Icc a b) := by
    filter_upwards [hae_top, ae_mem_image_arcLengthMeasure hγ.isRectifiablePath] with z hz hzm
    simp only [norm_div, norm_pow]
    exact div_le_div₀ (pow_nonneg ENNReal.toReal_nonneg k) (pow_le_pow_left₀ (norm_nonneg _) hz k)
      hd_pos (by rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hzm)
  have hquot_el : eLpNorm (fun z ↦ f z ^ k / (z - w)) ⊤ μ ≤
      ENNReal.ofReal (M ^ k / infDist w (γ '' Icc a b)) := by
    rw [eLpNorm_exponent_top hquot_meas]
    exact eLpNormEssSup_le_of_ae_bound hquot_ae
  have hreal_le : (eLpNorm (fun z ↦ f z ^ k / (z - w)) ⊤ μ).toReal ≤
      M ^ k / infDist w (γ '' Icc a b) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hquot_el).trans
      (ENNReal.toReal_ofReal (div_nonneg (pow_nonneg ENNReal.toReal_nonneg k) hd_pos.le)).le
  rw [hnorm_eq]
  calc
    (2 * Real.pi)⁻¹ * ‖contourIntegral γ a b (fun z ↦ f z ^ k / (z - w))‖
        ≤ (2 * Real.pi)⁻¹ * ((M ^ k / infDist w (γ '' Icc a b)) * pathLength γ a b) :=
      mul_le_mul_of_nonneg_left
        ((norm_contourIntegral_le_essSup hγ.isRectifiablePath
          (hquot_el.trans_lt ENNReal.ofReal_lt_top).ne).trans
          (mul_le_mul_of_nonneg_right hreal_le (pathLength_nonneg γ a b))) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * pathLength γ a b / infDist w (γ '' Icc a b)) * M ^ k := by ring

/-- Inclusion $E^1(\Omega) \cap L^\infty(\Gamma, ds) \subseteq H^\infty(\Omega)$ and supremum norm
bound $\|f\|_{H^\infty(\Omega)} \le \|f\|_{L^\infty(\Gamma, ds)}$ on a Smirnov domain. -/
theorem memHInfty_of_memSmirnovClass_memLp_top
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b)) :
    MemHInfty Ω f ∧ hInftyNorm Ω f ≤ (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal :=
  have hpt := fun _ hw ↦ norm_le_eLpNorm_top_of_memSmirnovClass hΩ hf hnt hLp hw
  ⟨memHInfty_of_norm_le _ hf.differentiableOn hpt, hInftyNorm_le ENNReal.toReal_nonneg hpt⟩

/-- Isometric boundary-trace identity $\|f\|_{H^\infty(\Omega)} = \|f\|_{L^\infty(\Gamma, ds)}$ for
$f \in E^1(\Omega) \cap L^\infty(\Gamma, ds)$ on a Smirnov domain. -/
theorem hInftyNorm_eq_eLpNorm_top
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf : MemSmirnovClass Ω γ a b f)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b)) :
    hInftyNorm Ω f = (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal := by
  obtain ⟨hf_inf, hle⟩ := memHInfty_of_memSmirnovClass_memLp_top hΩ hf hnt hLp
  exact le_antisymm hle (eLpNorm_top_le_hInftyNorm hΩ.isPositivelyOrientedJordanDomain hf_inf
    hnt hLp.aestronglyMeasurable)

/-- Complete boundary-value characterization on a Smirnov domain (Duren 1970, Ch. 10): a
holomorphic function with arc-length a.e. nontangential boundary trace in $L^\infty(\Gamma, ds)$
and vanishing polynomial moments belongs to $E^1(\Omega) \cap H^\infty(\Omega)$ with isometric
norm and Cauchy integral representation. -/
theorem exists_memHInfty_of_vanishing_moments
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hΩ : IsSmirnovDomain Ω γ a b) (hf_diff : DifferentiableOn ℂ f Ω)
    (hnt : HasBoundaryTrace Ω γ a b f) (hLp : MemLp f ⊤ (arcLengthMeasure γ a b))
    (hmom : ∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0) :
    ∃ g : ℂ → ℂ, MemSmirnovClass Ω γ a b g ∧ HasBoundaryTrace Ω γ a b g ∧ MemHInfty Ω g ∧
      g =ᵐ[arcLengthMeasure γ a b] f ∧
      (∀ z ∈ Ω, ‖g z‖ ≤ (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal) ∧
      hInftyNorm Ω g = (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal ∧
      (∀ w ∈ Ω, g w = (2 * Real.pi * Complex.I)⁻¹ *
        contourIntegral γ a b (fun z ↦ (z - w)⁻¹ * f z)) := by
  have hsmir : MemSmirnovClass Ω γ a b f :=
    memSmirnovClass_of_vanishing_moments hΩ hf_diff hnt hLp hmom
  obtain ⟨hinf, -⟩ := memHInfty_of_memSmirnovClass_memLp_top hΩ hsmir hnt hLp
  refine ⟨f, hsmir, hnt, hinf, EventuallyEq.rfl,
    fun _ hw ↦ norm_le_eLpNorm_top_of_memSmirnovClass hΩ hsmir hnt hLp hw,
    hInftyNorm_eq_eLpNorm_top hΩ hsmir hnt hLp, fun w hw ↦ ?_⟩
  rw [cauchyIntegral_eq_of_memSmirnovClass hΩ.isPositivelyOrientedJordanDomain hsmir hnt hw]
  congr 2
  ext z
  rw [div_eq_inv_mul]

end MegatheoremsAndCorollaries

/-! ### 3. Base Case and Hypothesis-Sharpness Counterexamples -/

section BaseCaseAndSharpness

/-- Neighborhood-holomorphic base case (under standard Lean axioms): if $\gamma$ is a rectifiable
Jordan curve enclosing $\Omega$ and $f$ is holomorphic on an open neighborhood $U$ of
$\overline{\Omega}$, then $f \in H^\infty(\Omega)$, $f$ has nontangential boundary trace on
$\gamma$, and all polynomial contour moments $\int_\gamma z^n f(z)\,dz$ vanish unconditionally. -/
theorem memHInfty_and_moments_eq_zero_of_differentiableOn_nhd
    {Ω U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hγ : IsRectifiableJordanCurve γ a b) (hΩ : Ω = boundedComponent (γ '' Icc a b))
    (hU : IsOpen U) (hcl : closure Ω ⊆ U) (hf : DifferentiableOn ℂ f U) :
    MemHInfty Ω f ∧ HasBoundaryTrace Ω γ a b f ∧
      (∀ n : ℕ, contourIntegral γ a b (fun z ↦ z ^ n * f z) = 0) := by
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ ▸ isBounded_boundedComponent hγ.isCompact_image
  obtain ⟨M, hM⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    (hf.continuousOn.mono hcl)
  have hf_inf : MemHInfty Ω f :=
    memHInfty_of_norm_le M (hf.mono (subset_closure.trans hcl)) fun z hz ↦
      hM z (subset_closure hz)
  have htrace_sub : γ '' Icc a b ⊆ U := by
    rw [← hγ.isJordanCurveParam.frontier_boundedComponent, ← hΩ]
    exact frontier_subset_closure.trans hcl
  have hnt : HasBoundaryTrace Ω γ a b f := by
    rw [hasBoundaryTrace_iff]
    filter_upwards [ae_mem_image_arcLengthMeasure hγ.isRectifiablePath] with ζ hζ
    rw [hasNontangentialLimitAt_iff]
    intro _ _
    exact (hf.continuousOn.continuousAt (hU.mem_nhds (htrace_sub hζ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hfill_sub : TauCeti.filledHull (γ '' Icc a b) ⊆ U := by
    rw [← hγ.isJordanCurveParam.closure_boundedComponent, ← hΩ]
    exact hcl
  refine ⟨hf_inf, hnt, fun n ↦ ?_⟩
  exact contourIntegral_eq_zero_of_isRectifiableJordanCurve_differentiableOn hγ hU hfill_sub
    ((differentiableOn_id.pow n).mul hf)

/-- Reciprocal $z \mapsto \exp((1 + z) / (1 - z))$ of the atomic singular inner function at $1$ on
the open unit disc $\mathbb{D}$. -/
@[expose] noncomputable def singularInnerReciprocal (z : ℂ) : ℂ :=
  Complex.exp ((1 + z) / (1 - z))

/-- Function-level unfolding of `PaperLib.SmirnovDomains.singularInnerReciprocal`. -/
theorem singularInnerReciprocal_def :
    singularInnerReciprocal = fun z : ℂ ↦ Complex.exp ((1 + z) / (1 - z)) := rfl

@[simp, grind =]
theorem singularInnerReciprocal_apply (z : ℂ) :
    singularInnerReciprocal z = Complex.exp ((1 + z) / (1 - z)) := rfl

private lemma differentiableAt_singularInnerReciprocal {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ singularInnerReciprocal z := by
  rw [singularInnerReciprocal_def]
  exact (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) (sub_ne_zero.mpr hz.symm)).cexp

private lemma norm_singularInnerReciprocal_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖singularInnerReciprocal ζ‖ = 1 := by
  have hre : ((1 + ζ) / (1 - ζ)).re = 0 := by
    have hnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    rw [Complex.div_re]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      zero_add, Complex.sub_im, zero_sub]
    have hnum : (1 + ζ.re) * (1 - ζ.re) + ζ.im * -ζ.im = 1 - Complex.normSq ζ := by
      rw [Complex.normSq_apply]
      ring
    rw [← add_div, hnum, hnsq, sub_self, zero_div]
  rw [singularInnerReciprocal_apply, Complex.norm_exp, hre, Real.exp_zero]

/-- **Sharpness of vanishing moments and Smirnov-class membership**: on the unit disc
$\mathbb{D}$ (which is a Smirnov domain), `PaperLib.SmirnovDomains.singularInnerReciprocal` is
holomorphic on
$\mathbb{D}$, satisfies `PaperLib.SmirnovDomains.HasBoundaryTrace` along
`PaperLib.SmirnovDomains.unitCircleCurve`, and has unit
$L^\infty$ boundary trace, yet does not belong to $H^\infty(\mathbb{D})$ (nor, therefore, to
$E^1(\mathbb{D})$). -/
theorem singularInnerReciprocal_sharpness :
    IsSmirnovDomain unitDisc unitCircleCurve 0 (2 * Real.pi) ∧
    DifferentiableOn ℂ singularInnerReciprocal unitDisc ∧
    HasBoundaryTrace unitDisc unitCircleCurve 0 (2 * Real.pi) singularInnerReciprocal ∧
    MemLp singularInnerReciprocal ⊤ (arcLengthMeasure unitCircleCurve 0 (2 * Real.pi)) ∧
    ¬ MemHInfty unitDisc singularInnerReciprocal := by
  set μ := arcLengthMeasure unitCircleCurve 0 (2 * Real.pi)
  have hdiff : DifferentiableOn ℂ singularInnerReciprocal unitDisc := fun z hz ↦ by
    have hne : z ≠ 1 := fun h1 ↦ (mem_unitDisc_iff.mp hz).ne (by rw [h1, norm_one])
    exact (differentiableAt_singularInnerReciprocal hne).differentiableWithinAt
  have hnull_one : μ {(1 : ℂ)} = 0 := by
    rw [show μ = curveArcLengthMeasure (unitCircleCurve '' Icc 0 (2 * Real.pi)) from
      arcLengthMeasure_eq_curveArcLengthMeasure isRectifiableJordanCurve_unitCircleCurve]
    refine le_antisymm ((curveArcLengthMeasure_def _ ▸ Measure.restrict_le_self _).trans ?_) bot_le
    exact ((Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton (1 : ℂ)).le
  have hae_ne_one : ∀ᵐ ζ ∂μ, ζ ≠ 1 := by
    rw [ae_iff]
    simpa using hnull_one
  have hnt : HasBoundaryTrace unitDisc unitCircleCurve 0 (2 * Real.pi) singularInnerReciprocal := by
    rw [hasBoundaryTrace_iff]
    filter_upwards [hae_ne_one] with ζ hζ
    rw [hasNontangentialLimitAt_iff]
    intro _ _
    exact (differentiableAt_singularInnerReciprocal hζ).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hmeas : Measurable singularInnerReciprocal := by
    rw [singularInnerReciprocal_def]
    exact Complex.continuous_exp.measurable.comp
      (((continuous_const.add continuous_id).measurable).div
        ((continuous_const.sub continuous_id).measurable))
  have hae_norm : ∀ᵐ ζ ∂μ, ‖singularInnerReciprocal ζ‖ ≤ 1 := by
    filter_upwards [ae_mem_image_arcLengthMeasure isRectifiablePath_unitCircleCurve] with ζ hζ
    rw [image_unitCircleCurve_Icc, mem_sphere_zero_iff_norm] at hζ
    exact (norm_singularInnerReciprocal_of_norm_eq_one hζ).le
  have hLp : MemLp singularInnerReciprocal ⊤ μ :=
    memLp_top_of_bound hmeas.aestronglyMeasurable 1 hae_norm
  have hnot_inf : ¬ MemHInfty unitDisc singularInnerReciprocal := by
    rw [memHInfty_iff]
    rintro ⟨-, M, hM⟩
    set δ : ℝ := (max M 1 + 1)⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_one : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith [le_max_right M 1])
    set r : ℝ := 1 - δ
    have hr_nonneg : 0 ≤ r := by linarith
    have hr_mem : (r : ℂ) ∈ unitDisc := by
      rw [mem_unitDisc_iff, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
      linarith
    have hle : ‖singularInnerReciprocal (r : ℂ)‖ ≤ M := hM ⟨(r : ℂ), hr_mem, rfl⟩
    have hquot : (1 + (r : ℂ)) / (1 - (r : ℂ)) = (((1 + r) / δ : ℝ) : ℂ) := by
      have hsub : 1 - (r : ℂ) = (δ : ℂ) := by dsimp [r]; push_cast; ring
      rw [hsub]
      push_cast
      rfl
    rw [singularInnerReciprocal_apply, hquot, Complex.norm_exp, Complex.ofReal_re] at hle
    have hge1 : max M 1 + 1 ≤ (1 + r) / δ := by
      have h1 : δ⁻¹ ≤ (1 + r) / δ := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      simpa [δ] using h1
    have hge2 : (1 + r) / δ + 1 ≤ Real.exp ((1 + r) / δ) := Real.add_one_le_exp _
    linarith [le_max_left M 1]
  exact ⟨isSmirnovDomain_unitCircleCurve, hdiff, hnt, hLp, hnot_inf⟩

/-- **Sharpness of `HasBoundaryTrace` in `memHInfty_of_vanishing_moments`**: there exists a
function $f : \mathbb{C} \to \mathbb{C}$ on the Smirnov domain $\mathbb{D}$ that is holomorphic on
$\mathbb{D}$, vanishes everywhere on $\partial\mathbb{D}$ (hence belongs to $L^\infty$ of arc
length and has vanishing polynomial contour moments), yet does not belong to $H^\infty(\mathbb{D})$
because its interior values are decoupled from its boundary values. -/
theorem exists_not_memHInfty_without_boundaryTrace :
    ∃ f : ℂ → ℂ,
      IsSmirnovDomain unitDisc unitCircleCurve 0 (2 * Real.pi) ∧
      DifferentiableOn ℂ f unitDisc ∧
      MemLp f ⊤ (arcLengthMeasure unitCircleCurve 0 (2 * Real.pi)) ∧
      (∀ n : ℕ, contourIntegral unitCircleCurve 0 (2 * Real.pi) (fun z ↦ z ^ n * f z) = 0) ∧
      ¬ MemHInfty unitDisc f := by
  let f : ℂ → ℂ := unitDisc.indicator fun z ↦ (1 - z)⁻¹
  have heq_in : EqOn f (fun z ↦ (1 - z)⁻¹) unitDisc := fun z hz ↦ indicator_of_mem hz _
  have hzero_sphere : ∀ z ∈ sphere (0 : ℂ) 1, f z = 0 := fun z hz ↦ by
    refine indicator_of_notMem (fun hmem ↦ ?_) _
    exact (mem_unitDisc_iff.mp hmem).ne (mem_sphere_zero_iff_norm.mp hz)
  have hdiff_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) unitDisc := fun z hz ↦
    ((differentiableWithinAt_const (1 : ℂ)).sub differentiableWithinAt_id).inv
      (sub_ne_zero.mpr fun h1 ↦ (mem_unitDisc_iff.mp hz).ne
        (by have h1' : (1 : ℂ) = z := h1; rw [← h1', norm_one]))
  have hdiff : DifferentiableOn ℂ f unitDisc := hdiff_inv.congr heq_in
  have hf_meas : Measurable f :=
    ((continuous_const.sub continuous_id).measurable.inv).indicator isOpen_unitDisc.measurableSet
  have hae_zero : ∀ᵐ z ∂(arcLengthMeasure unitCircleCurve 0 (2 * Real.pi)), ‖f z‖ ≤ 0 := by
    filter_upwards [ae_mem_image_arcLengthMeasure isRectifiablePath_unitCircleCurve] with z hz
    rw [image_unitCircleCurve_Icc] at hz
    simp [hzero_sphere z hz]
  have hLp : MemLp f ⊤ (arcLengthMeasure unitCircleCurve 0 (2 * Real.pi)) :=
    memLp_top_of_bound hf_meas.aestronglyMeasurable 0 hae_zero
  have hmom : ∀ n : ℕ,
      contourIntegral unitCircleCurve 0 (2 * Real.pi) (fun z ↦ z ^ n * f z) = 0 := fun n ↦ by
    have hcongr : EqOn (fun z ↦ z ^ n * f z) (fun _ ↦ (0 : ℂ))
        (unitCircleCurve '' Icc 0 (2 * Real.pi)) := fun z hz ↦ by
      rw [image_unitCircleCurve_Icc] at hz
      simp [hzero_sphere z hz]
    rw [contourIntegral_congr Real.two_pi_pos.le isRectifiablePath_unitCircleCurve.continuousOn
      isRectifiablePath_unitCircleCurve.boundedVariationOn hcongr, contourIntegral_fun_zero]
  have hnot_inf : ¬ MemHInfty unitDisc f := by
    intro hf_inf
    refine not_memHInfty_inv_one_sub_unitDisc ?_
    rw [memHInfty_iff] at hf_inf ⊢
    refine ⟨hdiff_inv, ?_⟩
    rw [show ((fun z ↦ ‖(1 - z)⁻¹‖) '' unitDisc) = ((fun z ↦ ‖f z‖) '' unitDisc) from
      image_congr fun z hz ↦ by rw [heq_in hz]]
    exact hf_inf.2
  exact ⟨f, isSmirnovDomain_unitCircleCurve, hdiff, hLp, hmom, hnot_inf⟩

end BaseCaseAndSharpness

end PaperLib.SmirnovDomains

end
