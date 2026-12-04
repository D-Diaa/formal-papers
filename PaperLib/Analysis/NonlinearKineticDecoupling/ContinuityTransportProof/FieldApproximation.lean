module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.SmoothFlow

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Smooth Compactly Supported Velocity Approximations for Sobolev Fields

Constructs smooth compactly supported velocity approximations
$B_k \in C_c^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R}^d)$ for Sobolev velocity fields
$(b, Db)$ with spatial linear growth and bounded spatial divergence
$\mathrm{div}_x b \in L^1((0, T); L^\infty(\mathbb{R}^d))$:

1. Extending $b$ by zero outside $(0, T)$ and convolving in spacetime $(t, x)$ with a smooth
   product mollifier $\chi_\varepsilon(t)\eta_\varepsilon(x)$ yields smooth fields $b_\varepsilon$
   whose spatial divergence equals the spacetime convolution of $\mathrm{div}_x b$, preserving
   the $L^1_t L^\infty_x$ divergence norm by Tonelli's theorem.
2. Multiplying $b_{\varepsilon_k}$ by a smooth temporal cutoff $\theta(t)$ equal to $1$ on
   $(0, T)$ and a logarithmic spatial cutoff $\eta_{R_k}(x) = \psi(\log(2 + \|x\|^2)/R_k)$ with
   $R_k \to \infty$ large enough absorbs the cutoff commutator
   $\nabla\eta_{R_k} \cdot b_{\varepsilon_k}$ using the spatial linear-growth decomposition
   $b / (1 + \|x\|) = b_1 + b_2$, yielding $B_k \to b$ in $L^1((0, T) \times K)$ on every compact
   $K \subseteq \mathbb{R}^d$ and
   $\int_0^T D_k(t)\, dt \le \int_0^T \|\mathrm{div}_x b(t)\|_{L^\infty}\, dt + 1$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.exists_smooth_approx_fields`: smooth compactly
  supported approximating velocity fields $B_k$ converging in
  $L^1_{\mathrm{loc}}((0, T) \times \mathbb{R}^d)$ with uniformly controlled $L^1_t L^\infty_x$
  spatial divergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace RealInnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

section LogCutoffHelpers

private def approxLogBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def approxLogCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R)

private lemma approxLogCutoff_nonneg {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ approxLogCutoff R x := approxLogBump.nonneg

private lemma approxLogCutoff_le_one {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxLogCutoff R x ≤ 1 := approxLogBump.le_one

private lemma approxLogCutoff_eq_one_of_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (h : Real.log (2 + ‖x‖ ^ 2) / R ≤ 1) :
    approxLogCutoff R x = 1 :=
  approxLogBump.one_of_mem_closedBall (by
    have hlog_nn : 0 ≤ Real.log (2 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
    change dist (Real.log (2 + ‖x‖ ^ 2) / R) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hR.le)]
    exact h)

private lemma contDiff_approxLogCutoff {d : ℕ} (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (approxLogCutoff (d := d) R) := by
  unfold approxLogCutoff
  exact (approxLogBump.contDiff (n := (⊤ : ℕ∞))).comp
    (((contDiff_const.add (contDiff_norm_sq ℝ)).log
      fun x ↦ (by positivity : (0 : ℝ) < 2 + ‖x‖ ^ 2).ne').div_const R)

private lemma hasCompactSupport_approxLogCutoff {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (approxLogCutoff (d := d) R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (Real.exp (2 * R))))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hsq : Real.exp (2 * R) < ‖x‖ ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.exp (2 * R))]) hgt
    rwa [Real.sq_sqrt (Real.exp_pos _).le] at h1
  have hlog : 2 * R < Real.log (2 + ‖x‖ ^ 2) := by
    rw [← Real.log_exp (2 * R)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hdist : approxLogBump.rOut ≤ dist (Real.log (2 + ‖x‖ ^ 2) / R) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])) hR.le)]
    change 2 ≤ Real.log (2 + ‖x‖ ^ 2) / R
    rw [le_div_iff₀ hR]; linarith
  exact hx (approxLogBump.zero_of_le_dist hdist)

private lemma hasFDerivAt_approxLogCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (approxLogCutoff (d := d) R)
      ((deriv approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R) *
        (2 / (R * (2 + ‖x‖ ^ 2)))) • innerSL ℝ x) x := by
  have hpos : 0 < 2 + ‖x‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 2 using 1
    ext v; simp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log s / R) ((2 + ‖x‖ ^ 2)⁻¹ / R) (2 + ‖x‖ ^ 2) :=
    (Real.hasDerivAt_log hpos.ne').div_const R
  have h3 : HasDerivAt approxLogBump (deriv approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R))
      (Real.log (2 + ‖x‖ ^ 2) / R) :=
    ((approxLogBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (approxLogCutoff (d := d) R)
      ((deriv approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R) * ((2 + ‖x‖ ^ 2)⁻¹ / R)) •
        ((2 : ℝ) • innerSL ℝ x)) x := by
    change HasFDerivAt ((⇑approxLogBump ∘ fun s ↦ Real.log s / R) ∘
      fun y : EuclideanSpace ℝ (Fin d) ↦ 2 + ‖y‖ ^ 2) _ x
    exact (h3.comp (2 + ‖x‖ ^ 2) h2).comp_hasFDerivAt x h1
  convert hcomp using 1
  rw [smul_smul]
  congr 1
  by_cases hR0 : R = 0
  · simp [hR0]
  · field_simp

private lemma exists_approxLogCutoff_grad_const {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖) * ‖fderiv ℝ (approxLogCutoff (d := d) R) x‖ ≤ C / R := by
  have hderiv_cont : Continuous (deriv approxLogBump) :=
    (approxLogBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hderiv_cs : HasCompactSupport (deriv approxLogBump) := approxLogBump.hasCompactSupport.deriv
  obtain ⟨Cφ, hCφ⟩ := hderiv_cs.exists_bound_of_continuous hderiv_cont
  refine ⟨3 * max Cφ 0, by positivity, fun {R} hR x ↦ ?_⟩
  rw [(hasFDerivAt_approxLogCutoff R x).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    innerSL_apply_norm]
  have h2pos : 0 < 2 / (R * (2 + ‖x‖ ^ 2)) := by positivity
  rw [abs_of_pos h2pos]
  have hquad : 2 * (1 + ‖x‖) * ‖x‖ ≤ 3 * (2 + ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hfrac : (1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖ ≤ 3 / R := by
    have hrew : (1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖ =
        (2 * (1 + ‖x‖) * ‖x‖) / (R * (2 + ‖x‖ ^ 2)) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) hR]
    nlinarith
  have hd : |deriv approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R)| ≤ max Cφ 0 :=
    (hCφ _).trans (le_max_left _ _)
  calc (1 + ‖x‖) * (|deriv approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R)| *
          (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖)
      = |deriv approxLogBump (Real.log (2 + ‖x‖ ^ 2) / R)| *
          ((1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖) := by ring
    _ ≤ max Cφ 0 * (3 / R) := mul_le_mul hd hfrac (by positivity) (le_max_right _ _)
    _ = 3 * max Cφ 0 / R := by ring

end LogCutoffHelpers

section FieldMollification

/-- Local spacetime integrability of a measurable velocity field $b$ on $(0, T) \times K$ for any
compact $K \subseteq \mathbb{R}^d$ from the linear-growth decomposition
$\lVert b(t, x) \rVert / (1 + \lVert x \rVert) = b_1(t, x) + b_2(t, x)$ with
$b_1 \in L^1((0, T) \times \mathbb{R}^d)$ and $b_2 \in L^1((0, T); L^\infty(\mathbb{R}^d))$. -/
lemma integrableOn_b_of_linearGrowth {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁_int : IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb₂_meas : Measurable (Function.uncurry b₂))
    (hb₂_lt : ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤)
    (hsplit : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set C : ℝ := 1 + max R 0
  have hC_nn : 0 ≤ C := by positivity
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  refine ⟨hb_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle_ae : ∀ᵐ q ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)),
      ‖b q.1 q.2‖ₑ ≤ ENNReal.ofReal C * (‖b₁ q.1 q.2‖ₑ + ‖b₂ q.1 q.2‖ₑ) := by
    have hsplit_K : ∀ᵐ q ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2 := by
      rw [← volume_prod_restrict_Ioo_compact]
      exact ae_mono (Measure.restrict_mono (Set.prod_mono Subset.rfl (Set.subset_univ K)) le_rfl)
        hsplit
    have hmem_K : ∀ᵐ q ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)),
        q.2 ∈ K := by
      rw [← volume_prod_restrict_Ioo_compact]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hK.measurableSet)] with q hq
      exact hq.2
    filter_upwards [hsplit_K, hmem_K] with q hq hqK
    have hqR : ‖q.2‖ ≤ max R 0 := by
      have hm := hR hqK
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left R 0)
    have h1q : 0 < 1 + ‖q.2‖ := by positivity
    have hnorm : ‖b q.1 q.2‖ ≤ C * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖) := by
      have heq : ‖b q.1 q.2‖ = (1 + ‖q.2‖) * (b₁ q.1 q.2 + b₂ q.1 q.2) := by
        rw [← hq]; field_simp
      calc ‖b q.1 q.2‖ = (1 + ‖q.2‖) * (b₁ q.1 q.2 + b₂ q.1 q.2) := heq
        _ ≤ (1 + ‖q.2‖) * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖) := by
            refine mul_le_mul_of_nonneg_left ?_ h1q.le
            calc b₁ q.1 q.2 + b₂ q.1 q.2 ≤ |b₁ q.1 q.2| + |b₂ q.1 q.2| :=
                  add_le_add (le_abs_self _) (le_abs_self _)
              _ = ‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖ := by simp [Real.norm_eq_abs]
        _ ≤ C * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C]; linarith
    calc ‖b q.1 q.2‖ₑ = ENNReal.ofReal ‖b q.1 q.2‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (C * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖)) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal C * (‖b₁ q.1 q.2‖ₑ + ‖b₂ q.1 q.2‖ₑ) := by
          rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
            ofReal_norm, ofReal_norm]
  have h1_lt : ∫⁻ q, ‖b₁ q.1 q.2‖ₑ ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) <
      ⊤ := by
    rw [← volume_prod_restrict_Ioo_compact]
    exact (hb₁_int.mono_set (Set.prod_mono Subset.rfl (Set.subset_univ K))).2
  have h2_lt : ∫⁻ q, ‖b₂ q.1 q.2‖ₑ ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) <
      ⊤ := by
    change ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin d), ‖Function.uncurry b₂ q‖ₑ
      ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) < ⊤
    rw [lintegral_prod _ hb₂_meas.eNorm.aemeasurable]
    have hslice : ∀ t : ℝ, ∫⁻ x in K, ‖b₂ t x‖ₑ ≤ eLpNorm (b₂ t) ⊤ volume * volume K := fun t ↦ by
      have hm : AEStronglyMeasurable (b₂ t) volume :=
        (hb₂_meas.comp measurable_prodMk_left).aestronglyMeasurable
      calc ∫⁻ x in K, ‖b₂ t x‖ₑ
          ≤ ∫⁻ _ in K, eLpNorm (b₂ t) ⊤ volume := by
            refine lintegral_mono_ae (ae_mono Measure.restrict_le_self ?_)
            rw [eLpNorm_exponent_top hm]
            exact eNorm_ae_le_eLpNormEssSup (b₂ t) volume
        _ = eLpNorm (b₂ t) ⊤ volume * volume K := setLIntegral_const K _
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖b₂ t x‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume * volume K :=
          lintegral_mono hslice
      _ = (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume) * volume K :=
          lintegral_mul_const _ (measurable_eLpNorm_of_measurable ⊤ hb₂_meas)
      _ < ⊤ := ENNReal.mul_lt_top hb₂_lt hK.measure_lt_top
  calc ∫⁻ q, ‖Function.uncurry b q‖ₑ ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K))
      ≤ ∫⁻ q, ENNReal.ofReal C * (‖b₁ q.1 q.2‖ₑ + ‖b₂ q.1 q.2‖ₑ)
          ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := lintegral_mono_ae hle_ae
    _ = ENNReal.ofReal C *
          (∫⁻ q, ‖b₁ q.1 q.2‖ₑ ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) +
            ∫⁻ q, ‖b₂ q.1 q.2‖ₑ ∂((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_add_left'
          (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖b₁ q.1 q.2‖ₑ) ?_
          (fun q ↦ ‖b₂ q.1 q.2‖ₑ)
        have h1m : AEStronglyMeasurable (Function.uncurry b₁)
            (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
          hb₁_int.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (Set.prod_mono Subset.rfl (Set.subset_univ K)) le_rfl)
        rw [volume_prod_restrict_Ioo_compact] at h1m
        exact h1m.eNorm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1_lt, h2_lt⟩)

/-- Product mollifier kernel `ρ_ε(t, x) = χ_ε(t) * η_ε(x)` on `ℝ × ℝ^d`. -/
private def prodMollifier {d : ℕ} (ε : ℝ) (hε : 0 < ε) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mollifierBump (E := ℝ) ε hε).normed volume q.1 *
    (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume q.2

private lemma prodMollifier_nonneg {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ prodMollifier ε hε q :=
  mul_nonneg (ContDiffBump.nonneg_normed _ _) (ContDiffBump.nonneg_normed _ _)

private lemma prodMollifier_contDiff {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (prodMollifier (d := d) ε hε) :=
  ((mollifierBump (E := ℝ) ε hε).contDiff_normed.comp contDiff_fst).mul
    ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).contDiff_normed.comp contDiff_snd)

private lemma prodMollifier_tsupport_subset {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    tsupport (prodMollifier (d := d) ε hε) ⊆
      closedBall (0 : ℝ) ε ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
  refine closure_minimal (fun q hq ↦ ?_)
    ((isClosed_closedBall (x := (0 : ℝ)) (ε := ε)).prod
      (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := ε)))
  rw [Function.mem_support] at hq
  have h1 : q.1 ∈ tsupport ((mollifierBump (E := ℝ) ε hε).normed volume) :=
    subset_tsupport _ (left_ne_zero_of_mul hq)
  have h2 : q.2 ∈ tsupport ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) :=
    subset_tsupport _ (right_ne_zero_of_mul hq)
  rw [(mollifierBump (E := ℝ) ε hε).tsupport_normed_eq, mollifierBump_rOut] at h1
  rw [(mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).tsupport_normed_eq,
    mollifierBump_rOut] at h2
  exact ⟨h1, h2⟩

private lemma prodMollifier_hasCompactSupport {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (prodMollifier (d := d) ε hε) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : ℝ) ε).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε))
    ((subset_tsupport _).trans (prodMollifier_tsupport_subset ε hε))

private lemma prodMollifier_integral {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ∫ q : ℝ × EuclideanSpace ℝ (Fin d), prodMollifier ε hε q ∂(volume.prod volume) = 1 := by
  change ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
      (mollifierBump (E := ℝ) ε hε).normed volume q.1 *
        (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume q.2
      ∂volume.prod volume = 1
  rw [integral_prod_mul]
  rw [(mollifierBump (E := ℝ) ε hε).integral_normed,
    (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).integral_normed, one_mul]

private lemma locallyIntegrable_extZero {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_int : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry f) (Set.Ioo 0 T ×ˢ K) volume) :
    LocallyIntegrable
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ if q.1 ∈ Set.Ioo 0 T then f q.1 q.2 else 0)
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  have hKx : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hind : IntegrableOn
      ((Set.Ioo 0 T ×ˢ Set.univ).indicator (Function.uncurry f))
      (Set.univ ×ˢ (Prod.snd '' K)) volume := by
    have h1 : Integrable ((Set.Ioo 0 T ×ˢ (Prod.snd '' K)).indicator (Function.uncurry f))
        volume :=
      (integrable_indicator_iff (measurableSet_Ioo.prod hKx.measurableSet)).2
        (hf_int (Prod.snd '' K) hKx)
    refine (integrable_indicator_iff (MeasurableSet.univ.prod hKx.measurableSet)).1 ?_
    refine h1.congr (ae_of_all _ fun q ↦ ?_)
    by_cases h1q : q.1 ∈ Set.Ioo 0 T <;> by_cases h2q : q.2 ∈ Prod.snd '' K <;>
      simp [Set.indicator, h1q, h2q]
  have hsub : K ⊆ Set.univ ×ˢ (Prod.snd '' K) := fun q hq ↦ ⟨trivial, ⟨q, hq, rfl⟩⟩
  refine (hind.mono_set hsub).congr (ae_of_all _ fun q ↦ ?_)
  by_cases h1q : q.1 ∈ Set.Ioo 0 T <;> simp [Set.indicator, h1q, Function.uncurry]

private instance prod_volume_isNegInvariant {d : ℕ} :
    ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))).IsNegInvariant :=
  ⟨by
    change Measure.map (Prod.map Neg.neg Neg.neg) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      Measure.map_neg_eq_self volume, Measure.map_neg_eq_self volume]⟩

private lemma tendsto_prodMollifier_setIntegral_sub {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_int : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Tendsto (fun k : ℕ ↦
        ∫ q in Set.Ioo 0 T ×ˢ K,
          ‖((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
              if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0) ⋆[
              (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume.prod volume]
            prodMollifier (mollifierScale k) (mollifierScale_pos k)) q - b q.1 q.2‖)
      atTop (𝓝 0) := by
  let μst : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hμst_eq : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = μst :=
    Measure.volume_eq_prod _ _
  set bExt : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0
  have hbExt_loc : LocallyIntegrable bExt μst := locallyIntegrable_extZero hb_int
  set Kst : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ K
  have hKst : IsCompact Kst := isCompact_Icc.prod hK
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc (-1) (T + 1) ×ˢ Metric.cthickening 1 K
  have hS : IsCompact S := isCompact_Icc.prod hK.cthickening
  set F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := S.indicator bExt
  have hF_int : Integrable F μst :=
    (hbExt_loc.integrableOn_isCompact hS).integrable_indicator hS.measurableSet
  have hF_mem : MemLp F 1 μst := memLp_one_iff_integrable.2 hF_int
  have htrans_cont : Continuous
      (fun h : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Measure.translateLp μst 1 (-h) (hF_mem.toLp F)) :=
    (Measure.continuous_translateLp ENNReal.one_ne_top (hF_mem.toLp F)).comp continuous_neg
  have htrans_at0 : Tendsto
      (fun h : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ p, ‖F (p - h) - F p‖ ∂μst)
      (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto
        (fun h : ℝ × EuclideanSpace ℝ (Fin d) ↦
          Measure.translateLp μst 1 (-h) (hF_mem.toLp F) - hF_mem.toLp F)
        (𝓝 0) (𝓝 0) := by
      have hsub := (htrans_cont.tendsto 0).sub (tendsto_const_nhds (x := hF_mem.toLp F))
      simpa [neg_zero, Measure.translateLp_zero, sub_self] using hsub
    have h0' : Tendsto
        (fun h : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖Measure.translateLp μst 1 (-h) (hF_mem.toLp F) - hF_mem.toLp F‖)
        (𝓝 0) (𝓝 0) := by
      simpa [norm_zero] using h0.norm
    refine h0'.congr fun h ↦ ?_
    rw [← toReal_eNorm, Measure.enorm_translateLp_sub]
    have hae : (fun p ↦ (hF_mem.toLp F : ℝ × EuclideanSpace ℝ (Fin d) → _) (p + (-h)) -
        (hF_mem.toLp F : ℝ × EuclideanSpace ℝ (Fin d) → _) p) =ᵐ[μst]
        fun p ↦ F (p - h) - F p := by
      have hshift := (measurePreserving_add_right μst (-h)).quasiMeasurePreserving.ae_eq_comp
        hF_mem.coeFn_toLp
      filter_upwards [hshift, hF_mem.coeFn_toLp] with p hp1 hp2
      simp only [Function.comp_apply, sub_eq_add_neg] at hp1 ⊢
      rw [hp1, hp2]
    rw [eLpNorm_congr_ae hae]
    have hsub_int : Integrable (fun p ↦ F (p - h) - F p) μst :=
      (hF_int.comp_sub_right h).sub hF_int
    rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
  refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.1 htrans_at0 (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_mollifierScale.eventually (gt_mem_nhds (lt_min hr_pos one_pos)))
  refine ⟨N, fun k hk ↦ ?_⟩
  set ε : ℝ := mollifierScale k
  have hε_pos : 0 < ε := mollifierScale_pos k
  have hε_le_r : ε < min r 1 := hN k hk
  have hε_r : ε < r := hε_le_r.trans_le (min_le_left _ _)
  have hε_one : ε < 1 := hε_le_r.trans_le (min_le_right _ _)
  set ρ := prodMollifier (d := d) ε hε_pos
  have hdiff_eq : ∀ q ∈ Set.Ioo 0 T ×ˢ K,
      (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q - b q.1 q.2 =
        ∫ h, ρ h • (F (q - h) - F q) ∂μst := by
    intro q hq
    have hqS : q ∈ S :=
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, Metric.self_subset_cthickening K hq.2⟩
    have hFq : F q = b q.1 q.2 := by
      dsimp only [F, bExt]
      rw [Set.indicator_of_mem hqS, ite_eq_left_iff.2 fun hnot ↦ (hnot hq.1).elim]
    have hconv_eq : (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q =
        ∫ h, ρ h • F (q - h) ∂μst := by
      rw [convolution_def]
      have hchg : ∫ h, ρ h • bExt (q - h) ∂μst = ∫ p, ρ (q - p) • bExt p ∂μst := by
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self (fun p ↦ ρ (q - p) • bExt p) μst q
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
      rw [← hchg]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      by_cases hh : h ∈ closedBall (0 : ℝ) ε ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε
      · have hqmh : q - h ∈ S := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h1 : |h.1| ≤ ε := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh.1
            have h1_le := (abs_le.1 h1).2
            rw [Prod.fst_sub]; linarith [hq.1.1, hε_one]
          · have h1 : |h.1| ≤ ε := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh.1
            have h1_ge := (abs_le.1 h1).1
            rw [Prod.fst_sub]; linarith [hq.1.2, hε_one]
          · have h2 : ‖h.2‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.2
            refine Metric.mem_cthickening_of_dist_le _ q.2 _ _ hq.2 ?_
            rw [Prod.snd_sub, dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact h2.trans hε_one.le
        simp [F, Set.indicator_of_mem hqmh]
      · have hρ0 : ρ h = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hh (prodMollifier_tsupport_subset ε hε_pos hm)
        simp [hρ0]
    have hρ_int : Integrable ρ μst :=
      (prodMollifier_contDiff ε hε_pos).continuous.integrable_of_hasCompactSupport
        (prodMollifier_hasCompactSupport ε hε_pos)
    have h1_int : Integrable (fun h ↦ ρ h • F (q - h)) μst := by
      have hconv := (prodMollifier_hasCompactSupport ε hε_pos).convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ).flip hF_int.locallyIntegrable
        (prodMollifier_contDiff ε hε_pos).continuous q
      have hcomp := hconv.integrable.comp_sub_left q
      simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
        sub_sub_cancel] using hcomp
    have h2_int : Integrable (fun h ↦ ρ h • F q) μst := hρ_int.smul_const (F q)
    rw [hconv_eq, ← hFq]
    have hsmul1 : F q = ∫ h, ρ h • F q ∂μst := by
      rw [integral_smul_const, prodMollifier_integral ε hε_pos, one_smul]
    conv_lhs => rw [hsmul1]
    rw [← integral_sub h1_int h2_int]
    refine integral_congr_ae (ae_of_all _ fun h ↦ (smul_sub _ _ _).symm)
  have hnorm_le : ∫ q in Set.Ioo 0 T ×ˢ K,
      ‖(bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q - b q.1 q.2‖ ≤ δ / 2 := by
    have hcont_conv : Continuous (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) :=
      (prodMollifier_hasCompactSupport ε hε_pos).continuous_convolution_right _
        hbExt_loc (prodMollifier_contDiff ε hε_pos).continuous
    have hρ_int : Integrable ρ μst :=
      (prodMollifier_contDiff ε hε_pos).continuous.integrable_of_hasCompactSupport
        (prodMollifier_hasCompactSupport ε hε_pos)
    have hprod_nn : Integrable
        (fun ph : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
          ρ ph.2 * ‖F (ph.1 - ph.2) - F ph.1‖)
        (μst.prod μst) := by
      have hsm : AEStronglyMeasurable
          (fun ph : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
            ρ ph.2 * ‖F (ph.1 - ph.2) - F ph.1‖) (μst.prod μst) := by
        have h1 : AEStronglyMeasurable
            (fun ph : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
              F (ph.1 - ph.2)) (μst.prod μst) :=
          (hF_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_of_right_invariant (μ := μst) (ν := μst)))
        have h2 : AEStronglyMeasurable
            (fun ph : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
              F ph.1) (μst.prod μst) :=
          hF_int.aestronglyMeasurable.comp_fst
        exact ((prodMollifier_contDiff ε hε_pos).continuous.comp
          continuous_snd).aestronglyMeasurable.mul (h1.sub h2).norm
      refine ⟨hsm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hsm.eNorm]
      have hinner : ∀ h : ℝ × EuclideanSpace ℝ (Fin d),
          ∫⁻ p, ‖ρ h * ‖F (p - h) - F p‖‖ₑ ∂μst ≤
            ‖ρ h‖ₑ * (2 * ∫⁻ p, ‖F p‖ₑ ∂μst) := fun h ↦ by
        calc ∫⁻ p, ‖ρ h * ‖F (p - h) - F p‖‖ₑ ∂μst
            = ‖ρ h‖ₑ * ∫⁻ p, ‖F (p - h) - F p‖ₑ ∂μst := by
              rw [← lintegral_const_mul' _ _ eNorm_ne_top]
              refine lintegral_congr fun p ↦ by rw [eNorm_mul, eNorm_norm]
          _ ≤ ‖ρ h‖ₑ * ∫⁻ p, (‖F (p - h)‖ₑ + ‖F p‖ₑ) ∂μst := by
              gcongr with p; exact eNorm_sub_le
          _ = ‖ρ h‖ₑ * (∫⁻ p, ‖F (p - h)‖ₑ ∂μst + ∫⁻ p, ‖F p‖ₑ ∂μst) := by
              rw [lintegral_add_left'
                ((hF_int.comp_sub_right h).aestronglyMeasurable.eNorm)]
          _ = ‖ρ h‖ₑ * (2 * ∫⁻ p, ‖F p‖ₑ ∂μst) := by
              rw [lintegral_sub_right_eq_self (fun p ↦ ‖F p‖ₑ) h, two_mul]
      calc ∫⁻ h, ∫⁻ p, ‖ρ h * ‖F (p - h) - F p‖‖ₑ ∂μst ∂μst
          ≤ ∫⁻ h, ‖ρ h‖ₑ * (2 * ∫⁻ p, ‖F p‖ₑ ∂μst) ∂μst := lintegral_mono hinner
        _ = (∫⁻ h, ‖ρ h‖ₑ ∂μst) * (2 * ∫⁻ p, ‖F p‖ₑ ∂μst) :=
            lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by norm_num) hF_int.2.ne)
        _ < ⊤ := ENNReal.mul_lt_top hρ_int.2 (ENNReal.mul_lt_top (by norm_num) hF_int.2)
    have hq_int : Integrable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ h, ρ h * ‖F (q - h) - F q‖ ∂μst) μst :=
      hprod_nn.integral_prod_left
    have hpt : ∀ q ∈ Set.Ioo 0 T ×ˢ K,
        ‖(bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q - b q.1 q.2‖ ≤
          ∫ h, ρ h * ‖F (q - h) - F q‖ ∂μst := fun q hq ↦ by
      rw [hdiff_eq q hq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (prodMollifier_nonneg ε hε_pos h)]
    have hstep1 : ∫ q in Set.Ioo 0 T ×ˢ K,
        ‖(bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q - b q.1 q.2‖ ≤
        ∫ q, ∫ h, ρ h * ‖F (q - h) - F q‖ ∂μst ∂μst := by
      have hb_int_μst : IntegrableOn (fun q ↦ b q.1 q.2) (Set.Ioo 0 T ×ˢ K) μst := by
        rw [← hμst_eq]; exact hb_int K hK
      have hconv_int_μst : IntegrableOn
          (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ)
          (Set.Ioo 0 T ×ˢ K) μst := by
        rw [← hμst_eq]
        exact (hcont_conv.continuousOn.integrableOn_compact hKst).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl)
      have h1 : IntegrableOn
          (fun q ↦ ‖(bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q - b q.1 q.2‖)
          (Set.Ioo 0 T ×ˢ K) μst :=
        (hconv_int_μst.sub hb_int_μst).norm
      rw [hμst_eq]
      calc ∫ q in Set.Ioo 0 T ×ˢ K,
            ‖(bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) q - b q.1 q.2‖ ∂μst
          ≤ ∫ q in Set.Ioo 0 T ×ˢ K, ∫ h, ρ h * ‖F (q - h) - F q‖ ∂μst ∂μst :=
            setIntegral_mono_on h1 hq_int.integrableOn
              (measurableSet_Ioo.prod hK.measurableSet) hpt
        _ ≤ ∫ q, ∫ h, ρ h * ‖F (q - h) - F q‖ ∂μst ∂μst :=
            setIntegral_le_integral hq_int (ae_of_all _ fun q ↦
              integral_nonneg fun h ↦
                mul_nonneg (prodMollifier_nonneg ε hε_pos h) (norm_nonneg _))
    have hstep2 : ∫ q, ∫ h, ρ h * ‖F (q - h) - F q‖ ∂μst ∂μst =
        ∫ h, ρ h * ∫ q, ‖F (q - h) - F q‖ ∂μst ∂μst := by
      rw [integral_integral_swap hprod_nn]
      refine integral_congr_ae (ae_of_all _ fun h ↦ integral_const_mul (ρ h)
        (fun x ↦ ‖F (x - h) - F x‖))
    have hstep3 : ∫ h, ρ h * ∫ q, ‖F (q - h) - F q‖ ∂μst ∂μst ≤ δ / 2 := by
      have hdom : ∀ h, ρ h * ∫ q, ‖F (q - h) - F q‖ ∂μst ≤ ρ h * (δ / 2) := fun h ↦ by
        by_cases hh : h ∈ closedBall (0 : ℝ) ε ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε
        · have hdist : dist h 0 < r := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨(by simpa [Metric.mem_closedBall] using hh.1 : dist h.1 0 ≤ ε).trans_lt hε_r,
              (by simpa [Metric.mem_closedBall] using hh.2 : dist h.2 0 ≤ ε).trans_lt hε_r⟩
          have hle : ∫ q, ‖F (q - h) - F q‖ ∂μst ≤ δ / 2 := by
            have hlt := hr hdist
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
            exact hlt.le
          exact mul_le_mul_of_nonneg_left hle (prodMollifier_nonneg ε hε_pos h)
        · have hρ0 : ρ h = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hh (prodMollifier_tsupport_subset ε hε_pos hm)
          simp [hρ0]
      calc ∫ h, ρ h * ∫ q, ‖F (q - h) - F q‖ ∂μst ∂μst
          ≤ ∫ h, ρ h * (δ / 2) ∂μst :=
            integral_mono
              ((hprod_nn.integral_prod_right).congr (ae_of_all _ fun h ↦
                integral_const_mul (ρ h) (fun x ↦ ‖F (x - h) - F x‖)))
              (hρ_int.mul_const (δ / 2)) hdom
        _ = (∫ h, ρ h ∂μst) * (δ / 2) := integral_mul_const _ _
        _ = δ / 2 := by rw [prodMollifier_integral ε hε_pos, one_mul]
    exact hstep1.trans (hstep2.le.trans hstep3)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  linarith [hnorm_le]

private lemma fderiv_prodMollifier_snd_apply {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (prodMollifier ε hε) q ((0 : ℝ), v) =
      (mollifierBump (E := ℝ) ε hε).normed volume q.1 *
        fderiv ℝ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) q.2 v := by
  have h1 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (q.1, x))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp :=
    ((prodMollifier_contDiff ε hε).differentiable (by simp) q).hasFDerivAt.comp q.2 h1
  have hslice : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ prodMollifier ε hε (q.1, x))
      ((mollifierBump (E := ℝ) ε hε).normed volume q.1 •
        fderiv ℝ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) q.2)
      q.2 := by
    dsimp only [prodMollifier]
    exact ((((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).contDiff_normed
      (n := (⊤ : ℕ∞))).differentiable (by simp) q.2).hasFDerivAt).const_mul _
  have heq := DFunLike.congr_fun (hcomp.unique hslice) v
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    smul_apply, smul_eq_mul] using heq

private lemma spatial_div_prodMollifier_conv {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_int : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hweak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d,
        fderiv ℝ
          (fun z : EuclideanSpace ℝ (Fin d) ↦
            ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
                if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0) ⋆[
                (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume.prod volume]
              prodMollifier ε hε) (t, z))
          x (EuclideanSpace.single i 1) i) =
      ∫ s in Set.Ioo 0 T,
        (mollifierBump (E := ℝ) ε hε).normed volume (t - s) *
          ∫ y : EuclideanSpace ℝ (Fin d),
            (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume (x - y) *
              ∑ i : Fin d, Db s y (EuclideanSpace.single i 1) i := by
  let μst : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set bExt : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0
  have hbExt_loc : LocallyIntegrable bExt μst := locallyIntegrable_extZero hb_int
  set ρ := prodMollifier (d := d) ε hε
  set χ := (mollifierBump (E := ℝ) ε hε).normed volume
  set η := (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume
  have hb_loc_Ioo : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rw [locallyIntegrableOn_iff (isOpen_Ioo.prod isOpen_univ).isLocallyClosed]
    intro K hKsub hK
    exact (hb_int (Prod.snd '' K) (hK.image continuous_snd)).mono_set
      fun q hq ↦ ⟨(hKsub hq).1, ⟨q, hq, rfl⟩⟩
  have hae_weak := ae_hasWeakFDerivOn_of_sobolev hb_loc_Ioo hDb_loc hweak
  have hae_b_slice := ae_locallyIntegrable_slice hb_loc_Ioo
  have hae_Db_slice := ae_locallyIntegrable_slice hDb_loc
  have hfderiv_i : ∀ i : Fin d,
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) (t, z))
        x (EuclideanSpace.single i 1) i =
      ∫ s in Set.Ioo 0 T, χ (t - s) *
        ∫ y, fderiv ℝ η (x - y) (EuclideanSpace.single i 1) * b s y i := by
    intro i
    set ei := EuclideanSpace.single i (1 : ℝ)
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (t, z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hconv_fd := (prodMollifier_hasCompactSupport ε hε).hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip hbExt_loc
      ((prodMollifier_contDiff ε hε).of_le (by simp)) (t, x)
    have hslice_fd := hconv_fd.comp x h1
    have happ := DFunLike.congr_fun hslice_fd.fderiv ei
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      convolution_precompR_apply _ hbExt_loc ((prodMollifier_hasCompactSupport ε hε).fderiv ℝ)
        ((prodMollifier_contDiff ε hε).continuous_fderiv (by simp)) (t, x) ((0 : ℝ), ei)] at happ
    change (fderiv ℝ ((bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst] ρ) ∘ Prod.mk t) x ei) i = _
    rw [happ, convolution_def]
    have hInt : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p) μst := by
      have hc := ((prodMollifier_hasCompactSupport ε hε).fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ei)).map_zero
      have hcont : Continuous (fun q ↦ fderiv ℝ ρ q ((0 : ℝ), ei)) :=
        ((prodMollifier_contDiff ε hε).continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hbExt_loc hcont
        (t, x)).integrable
    have hcoord : ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        (fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p) i ∂μst =
        (∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p ∂μst) i :=
      ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hInt
    have hInt_i : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p) i) μst :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hInt
    change (∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        (fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p) ∂μst) i = _
    rw [← hcoord, integral_prod _ hInt_i]
    have hcompl : ∀ s ∉ Set.Ioo 0 T,
        ∫ y, (fderiv ℝ ρ ((t, x) - (s, y)) ((0 : ℝ), ei) • bExt (s, y)) i = 0 := fun s hs ↦ by
      have hz : ∀ y : EuclideanSpace ℝ (Fin d),
          (fderiv ℝ ρ ((t, x) - (s, y)) ((0 : ℝ), ei) • bExt (s, y)) i = 0 := fun y ↦ by
        have hb0 : bExt (s, y) = 0 := ite_eq_right_iff.2 fun h ↦ (hs h).elim
        rw [hb0, smul_zero]; rfl
      simp_rw [hz, integral_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        (fderiv ℝ ρ ((t, x) - (s, y)) ((0 : ℝ), ei) • bExt (s, y)) i =
          χ (t - s) * (fderiv ℝ η (x - y) ei * b s y i) := fun y ↦ by
      have hsub_eq : (t, x) - (s, y) = (t - s, x - y) := rfl
      rw [hsub_eq, fderiv_prodMollifier_snd_apply ε hε (t - s, x - y) ei]
      simp only [bExt, ite_eq_left_iff.2 fun hnot ↦ (hnot hs).elim, PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [hpt]
    exact integral_const_mul _ _
  have hae_slice : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      (∑ i : Fin d, ∫ y, fderiv ℝ η (x - y) (EuclideanSpace.single i 1) * b s y i) =
        ∫ y, η (x - y) * ∑ i : Fin d, Db s y (EuclideanSpace.single i 1) i := by
    filter_upwards [hae_weak, hae_b_slice, hae_Db_slice] with s hs_weak hs_b hs_Db
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
      (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).contDiff_normed
    have hη_cs : HasCompactSupport η :=
      (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).hasCompactSupport_normed
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ η (x - y)) :=
      hη_cd.comp (contDiff_const.sub contDiff_id)
    have hcpt : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin d) ↦ η (x - y)) :=
      hη_cs.comp_homeomorph (Homeomorph.subLeft x)
    have h_each : ∀ i : Fin d,
        ∫ y, fderiv ℝ η (x - y) (EuclideanSpace.single i 1) * b s y i =
          ∫ y, η (x - y) * Db s y (EuclideanSpace.single i 1) i := fun i ↦ by
      set ei := EuclideanSpace.single i (1 : ℝ)
      have hline : ∀ y : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (fun z ↦ η (x - z)) y ei = -fderiv ℝ η (x - y) ei := fun y ↦ by
        have hd := ((hη_cd.differentiable (by simp) (x - y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_sub x)).hasLineDerivAt ei
        simpa [Function.comp_def] using hd.lineDeriv
      have hw := (hs_weak.hasWeakLineDerivOn ei).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨_, hsmooth, hcpt, fun _ _ ↦ trivial⟩
      change ∫ y, lineDeriv ℝ (fun z ↦ η (x - z)) y ei • b s y =
        -∫ y, η (x - y) • Db s y ei at hw
      simp only [hline, neg_smul, integral_neg, neg_inj] at hw
      have hInt1 : Integrable (fun y ↦ fderiv ℝ η (x - y) ei • b s y) volume := by
        have hc := (hη_cs.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ ei).map_zero
        have hcont : Continuous (fun z ↦ fderiv ℝ η z ei) :=
          (hη_cd.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hs_b hcont
          x).integrable
      have hInt2 : Integrable (fun y ↦ η (x - y) • Db s y ei) volume := by
        have h := (hη_cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hs_Db
          hη_cd.continuous x).integrable
        exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ei).integrable_comp h
      have hc1 : ∫ y, (fderiv ℝ η (x - y) ei • b s y) i =
          (∫ y, fderiv ℝ η (x - y) ei • b s y) i :=
        ContinuousLinearMap.integral_comp_comm
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hInt1
      have hc2 : ∫ y, (η (x - y) • Db s y ei) i =
          (∫ y, η (x - y) • Db s y ei) i :=
        ContinuousLinearMap.integral_comp_comm
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hInt2
      exact hc1.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hw).trans hc2.symm)
    rw [Finset.sum_congr rfl fun i _ ↦ h_each i]
    have h_int_i : ∀ i : Fin d, Integrable (fun y ↦ η (x - y) * Db s y
        (EuclideanSpace.single i 1) i) volume := fun i ↦ by
      have hInt2 : Integrable (fun y ↦ η (x - y) • Db s y) volume :=
        (hη_cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hs_Db
          hη_cd.continuous x).integrable
      have h1 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).integrable_comp hInt2
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp h1
    rw [← integral_finsetSum Finset.univ fun i _ ↦ h_int_i i]
    refine integral_congr_ae (ae_of_all _ fun y ↦ (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_congr rfl fun i _ ↦ hfderiv_i i]
  have hs_int : ∀ i : Fin d, IntegrableOn
      (fun s ↦ χ (t - s) * ∫ y, fderiv ℝ η (x - y) (EuclideanSpace.single i 1) * b s y i)
      (Set.Ioo 0 T) volume := fun i ↦ by
    set ei := EuclideanSpace.single i (1 : ℝ)
    have hInt : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p) i) μst := by
      have hc := ((prodMollifier_hasCompactSupport ε hε).fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ei)).map_zero
      have hcont : Continuous (fun q ↦ fderiv ℝ ρ q ((0 : ℝ), ei)) :=
        ((prodMollifier_contDiff ε hε).continuous_fderiv (by simp)).clm_apply continuous_const
      have h1 : Integrable (fun p ↦ fderiv ℝ ρ ((t, x) - p) ((0 : ℝ), ei) • bExt p) μst :=
        (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hbExt_loc hcont
          (t, x)).integrable
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp h1
    have hleft := hInt.integral_prod_left.integrableOn (s := Set.Ioo 0 T)
    refine hleft.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        (fderiv ℝ ρ ((t, x) - (s, y)) ((0 : ℝ), ei) • bExt (s, y)) i =
          χ (t - s) * (fderiv ℝ η (x - y) ei * b s y i) := fun y ↦ by
      have hsub_eq : (t, x) - (s, y) = (t - s, x - y) := rfl
      rw [hsub_eq, fderiv_prodMollifier_snd_apply ε hε (t - s, x - y) ei]
      simp only [bExt, ite_eq_left_iff.2 fun hnot ↦ (hnot hs).elim, PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [hpt]
    exact integral_const_mul _ _
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hs_int i]
  refine integral_congr_ae (hae_slice.mono fun s hs ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, hs]

private lemma spatial_div_prodMollifier_bound {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_int : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume)
    (hDb_meas : Measurable (Function.uncurry Db))
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hweak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lt : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D_ε : ℝ → ℝ,
      (∀ t, 0 ≤ D_ε t) ∧
      IntegrableOn D_ε (Set.Ioo 0 T) volume ∧
      (∫ t in Set.Ioo 0 T, D_ε t ≤
        ∫ s in Set.Ioo 0 T,
          (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤
            volume).toReal) ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        |∑ i : Fin d,
          fderiv ℝ
            (fun z : EuclideanSpace ℝ (Fin d) ↦
              ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
                  if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0) ⋆[
                  (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume.prod volume]
                prodMollifier ε hε) (t, z))
            x (EuclideanSpace.single i 1) i| ≤ D_ε t := by
  set divB : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s y ↦ ∑ i : Fin d, Db s y (EuclideanSpace.single i 1) i
  have hdiv_meas : Measurable (Function.uncurry divB) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace.single i 1)).continuous.measurable.comp hDb_meas)
  set dNorm : ℝ → ℝ := fun s ↦ (eLpNorm (divB s) ⊤ volume).toReal
  have hdNorm_meas : Measurable dNorm :=
    (measurable_eLpNorm_of_measurable ⊤ hdiv_meas).ennreal_toReal
  have hdNorm_int : IntegrableOn dNorm (Set.Ioo 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top
      (measurable_eLpNorm_of_measurable ⊤ hdiv_meas).aemeasurable.restrict hdiv_lt.ne
  set χ := (mollifierBump (E := ℝ) ε hε).normed volume
  set η := (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume
  have hχ_cont : Continuous χ := (mollifierBump (E := ℝ) ε hε).continuous_normed
  have hχ_int : Integrable χ volume :=
    hχ_cont.integrable_of_hasCompactSupport (mollifierBump (E := ℝ) ε hε).hasCompactSupport_normed
  set D_ε : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioo 0 T, χ (t - s) * dNorm s
  have hD_nn : ∀ t, 0 ≤ D_ε t := fun t ↦
    integral_nonneg fun s ↦ mul_nonneg (ContDiffBump.nonneg_normed _ _) ENNReal.toReal_nonneg
  have hprod_int : Integrable (fun ts : ℝ × ℝ ↦ χ (ts.1 - ts.2) * dNorm ts.2)
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo 0 T))) := by
    have hsm : AEStronglyMeasurable (fun ts : ℝ × ℝ ↦ χ (ts.1 - ts.2) * dNorm ts.2)
        ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo 0 T))) :=
      ((hχ_cont.measurable.comp (measurable_fst.sub measurable_snd)).mul
        (hdNorm_meas.comp measurable_snd)).aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hsm.eNorm]
    have hinner : ∀ s : ℝ, ∫⁻ t : ℝ, ‖χ (t - s) * dNorm s‖ₑ = ‖dNorm s‖ₑ := fun s ↦ by
      have h1 : ∀ t : ℝ, ‖χ (t - s) * dNorm s‖ₑ = ‖χ (t - s)‖ₑ * ‖dNorm s‖ₑ := fun t ↦
        eNorm_mul _ _
      simp_rw [h1]
      have hm_shift : Measurable (fun t : ℝ ↦ ‖χ (t - s)‖ₑ) :=
        (hχ_cont.measurable.comp (measurable_id.sub measurable_const)).eNorm
      rw [lintegral_mul_const _ hm_shift,
        lintegral_sub_right_eq_self (fun t ↦ ‖χ t‖ₑ) s]
      have hχ1 : ∫⁻ t : ℝ, ‖χ t‖ₑ = 1 := by
        have h := integral_norm_eq_lintegral_eNorm hχ_int.aestronglyMeasurable
        have hnorm : ∫ t, ‖χ t‖ = 1 := by
          have heq : (fun t ↦ ‖χ t‖) = χ := funext fun t ↦
            Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)
          rw [heq, (mollifierBump (E := ℝ) ε hε).integral_normed]
        rw [hnorm] at h
        have htop : ∫⁻ t : ℝ, ‖χ t‖ₑ ≠ ⊤ := hχ_int.2.ne
        rw [← ENNReal.ofReal_toReal htop, ← h, ENNReal.ofReal_one]
      rw [hχ1, one_mul]
    simp_rw [hinner]
    exact hdNorm_int.2
  have hD_int_all : Integrable D_ε volume := hprod_int.integral_prod_left
  have hD_int : IntegrableOn D_ε (Set.Ioo 0 T) volume := hD_int_all.integrableOn
  have hD_le : ∫ t in Set.Ioo 0 T, D_ε t ≤ ∫ s in Set.Ioo 0 T, dNorm s := by
    calc ∫ t in Set.Ioo 0 T, D_ε t
        ≤ ∫ t, D_ε t := setIntegral_le_integral hD_int_all (ae_of_all _ hD_nn)
      _ = ∫ s in Set.Ioo 0 T, ∫ t : ℝ, χ (t - s) * dNorm s := integral_integral_swap hprod_int
      _ = ∫ s in Set.Ioo 0 T, dNorm s := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [integral_mul_const, integral_sub_right_eq_self χ s,
            (mollifierBump (E := ℝ) ε hε).integral_normed, one_mul]
  have hae_fin : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), eLpNorm (divB s) ⊤ volume < ⊤ :=
    ae_lt_top (measurable_eLpNorm_of_measurable ⊤ hdiv_meas) hdiv_lt.ne
  refine ⟨D_ε, hD_nn, hD_int, hD_le, fun t x ↦ ?_⟩
  rw [spatial_div_prodMollifier_conv hb_int hDb_loc hweak ε hε t x, ← Real.norm_eq_abs]
  have hη_cont : Continuous η :=
    (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).continuous_normed
  have hη_cs : HasCompactSupport η :=
    (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).hasCompactSupport_normed
  have hη_shift_int : Integrable (fun y ↦ η (x - y)) volume :=
    (hη_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hη_cs.comp_homeomorph (Homeomorph.subLeft x))
  have hae_bound : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ‖χ (t - s) * ∫ y, η (x - y) * divB s y‖ ≤ χ (t - s) * dNorm s := by
    filter_upwards [hae_fin] with s hs_fin
    have hs_meas : AEStronglyMeasurable (divB s) volume :=
      (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hae_y : ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖divB s y‖ ≤ dNorm s := by
      filter_upwards [ae_le_eLpNormEssSup (f := divB s) (μ := volume)] with y hy
      rw [← eLpNorm_exponent_top hs_meas] at hy
      have hle := ENNReal.toReal_mono hs_fin.ne hy
      rwa [toReal_eNorm] at hle
    rw [norm_mul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (ContDiffBump.nonneg_normed _ _)
    have hprod_y : Integrable (fun y ↦ η (x - y) * divB s y) volume :=
      (MemLp.integrable_mul (memLp_top_of_bound hs_meas (dNorm s) hae_y)
        (memLp_one_iff_integrable.2 hη_shift_int)).congr
        (ae_of_all _ fun y ↦ mul_comm _ _)
    calc ‖∫ y, η (x - y) * divB s y‖
        ≤ ∫ y, ‖η (x - y) * divB s y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, η (x - y) * dNorm s := by
          refine integral_mono_ae hprod_y.norm (hη_shift_int.mul_const (dNorm s)) ?_
          filter_upwards [hae_y] with y hy
          rw [norm_mul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
          exact mul_le_mul_of_nonneg_left hy (ContDiffBump.nonneg_normed _ _)
      _ = (∫ y, η (x - y)) * dNorm s := integral_mul_const _ _
      _ = dNorm s := by
          rw [integral_sub_left_eq_self η volume x,
            (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).integral_normed, one_mul]
  obtain ⟨Cχ, hCχ⟩ := (mollifierBump (E := ℝ) ε
    hε).hasCompactSupport_normed.exists_bound_of_continuous hχ_cont
  have hrhs_int : IntegrableOn (fun s ↦ χ (t - s) * dNorm s) (Set.Ioo 0 T) volume :=
    Integrable.mono (hdNorm_int.const_mul Cχ)
      (((hχ_cont.measurable.comp (measurable_const.sub measurable_id)).mul
        hdNorm_meas).aestronglyMeasurable.restrict)
      (ae_of_all _ fun s ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right ((hCχ _).trans (le_abs_self _)) (norm_nonneg _))
  have hlhs_meas : AEStronglyMeasurable
      (fun s ↦ χ (t - s) * ∫ y, η (x - y) * divB s y) (volume.restrict (Set.Ioo 0 T)) := by
    have h1 : Measurable
        (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦ η (x - sy.2) * divB sy.1 sy.2) :=
      (hη_cont.measurable.comp (measurable_const.sub measurable_snd)).mul hdiv_meas
    exact ((hχ_cont.measurable.comp (measurable_const.sub measurable_id)).mul
      h1.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  have hlhs_int : IntegrableOn (fun s ↦ χ (t - s) * ∫ y, η (x - y) * divB s y)
      (Set.Ioo 0 T) volume :=
    Integrable.mono hrhs_int hlhs_meas (hae_bound.mono fun s hs ↦
      hs.trans (le_abs_self (χ (t - s) * dNorm s)))
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hlhs_int.norm hrhs_int hae_bound)

private lemma linear_growth_prodMollifier_bound {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁_meas : Measurable (Function.uncurry b₁))
    (hb₁_int : IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb₂_meas : Measurable (Function.uncurry b₂))
    (hb₂_lt : ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤)
    (hsplit : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ M_ε : ℝ,
      0 ≤ M_ε ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        ‖((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0) ⋆[
            (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume.prod volume]
          prodMollifier ε hε) (t, x)‖ ≤ (1 + ‖x‖) * M_ε := by
  let μst : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set bExt : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0
  have hb_int : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume :=
    fun _ hK ↦ integrableOn_b_of_linearGrowth hb_meas hb₁_int hb₂_meas hb₂_lt hsplit hK
  have hbExt_loc : LocallyIntegrable bExt μst := locallyIntegrable_extZero hb_int
  set χ := (mollifierBump (E := ℝ) ε hε).normed volume
  set η := (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume
  have hχ_cont : Continuous χ := (mollifierBump (E := ℝ) ε hε).continuous_normed
  have hη_cont : Continuous η :=
    (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).continuous_normed
  have hη_cs : HasCompactSupport η :=
    (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).hasCompactSupport_normed
  obtain ⟨Cχ, hCχ⟩ := (mollifierBump (E := ℝ) ε
    hε).hasCompactSupport_normed.exists_bound_of_continuous hχ_cont
  obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cont
  set Cχ' : ℝ := max Cχ 0
  set Cη' : ℝ := max Cη 0
  have hχ_le : ∀ r : ℝ, χ r ≤ Cχ' := fun r ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCχ r)).trans (le_max_left _ _)
  have hη_le : ∀ z : EuclideanSpace ℝ (Fin d), η z ≤ Cη' := fun z ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCη z)).trans (le_max_left _ _)
  set g₁ : ℝ → ℝ := fun s ↦ ∫ y : EuclideanSpace ℝ (Fin d), ‖b₁ s y‖
  set g₂ : ℝ → ℝ := fun s ↦ (eLpNorm (b₂ s) ⊤ volume).toReal
  have hb₁_prod : Integrable (Function.uncurry b₁)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [← volume_prod_restrict_Ioo_univ]; exact hb₁_int
  have hg₁_int : IntegrableOn g₁ (Set.Ioo 0 T) volume := hb₁_prod.norm.integral_prod_left
  have hg₁_nn : ∀ s, 0 ≤ g₁ s := fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hg₂_int : IntegrableOn g₂ (Set.Ioo 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top
      (measurable_eLpNorm_of_measurable ⊤ hb₂_meas).aemeasurable.restrict hb₂_lt.ne
  have hg₂_nn : ∀ s, 0 ≤ g₂ s := fun _ ↦ ENNReal.toReal_nonneg
  set M : ℝ := 2 * Cχ' * (Cη' * (∫ s in Set.Ioo 0 T, g₁ s) + ∫ s in Set.Ioo 0 T, g₂ s)
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ ∫ s in Set.Ioo 0 T, g₁ s := integral_nonneg hg₁_nn
    have h2 : 0 ≤ ∫ s in Set.Ioo 0 T, g₂ s := integral_nonneg hg₂_nn
    positivity
  have hsplit_prod : ∀ᵐ q ∂((volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      ‖b q.1 q.2‖ ≤ (1 + ‖q.2‖) * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖) := by
    rw [← volume_prod_restrict_Ioo_univ]
    filter_upwards [hsplit] with q hq
    have h1q : 0 < 1 + ‖q.2‖ := by positivity
    have heq : ‖b q.1 q.2‖ = (1 + ‖q.2‖) * (b₁ q.1 q.2 + b₂ q.1 q.2) := by
      rw [← hq]; field_simp
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ h1q.le
    calc b₁ q.1 q.2 + b₂ q.1 q.2 ≤ |b₁ q.1 q.2| + |b₂ q.1 q.2| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ = ‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖ := by simp [Real.norm_eq_abs]
  have hmset_split : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) |
      ‖b q.1 q.2‖ ≤ (1 + ‖q.2‖) * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖)} :=
    measurableSet_le hb_meas.norm
      ((measurable_const.add measurable_snd.norm).mul (hb₁_meas.norm.add hb₂_meas.norm))
  have hae_split_s := (Measure.ae_prod_iff_ae_ae hmset_split).1 hsplit_prod
  have hae_b₁_s : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), Integrable (b₁ s) volume :=
    hb₁_prod.prod_right_ae
  have hae_b₂_fin : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), eLpNorm (b₂ s) ⊤ volume < ⊤ :=
    ae_lt_top (measurable_eLpNorm_of_measurable ⊤ hb₂_meas) hb₂_lt.ne
  refine ⟨M, hM_nn, fun t x ↦ ?_⟩
  set ρ := prodMollifier (d := d) ε hε
  have hInt : Integrable (fun p ↦ ρ ((t, x) - p) • bExt p) μst :=
    ((prodMollifier_hasCompactSupport ε hε).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip hbExt_loc
      (prodMollifier_contDiff ε hε).continuous (t, x)).integrable
  have hη_shift_int : Integrable (fun y ↦ η (x - y)) volume :=
    (hη_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hη_cs.comp_homeomorph (Homeomorph.subLeft x))
  have hae_slice : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ∫ y, ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖ ≤
        2 * (1 + ‖x‖) * Cχ' * (Cη' * g₁ s + g₂ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_split_s, hae_b₁_s, hae_b₂_fin] with
      s hs_mem hs_split hs_b₁ hs_b₂
    have hb₂_s_meas : AEStronglyMeasurable (b₂ s) volume :=
      (hb₂_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hae_b₂_y : ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖b₂ s y‖ ≤ g₂ s := by
      filter_upwards [ae_le_eLpNormEssSup (f := b₂ s) (μ := volume)] with y hy
      rw [← eLpNorm_exponent_top hb₂_s_meas] at hy
      have hle := ENNReal.toReal_mono hs_b₂.ne hy
      rwa [toReal_eNorm] at hle
    have hpt_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
        ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖ ≤
          2 * (1 + ‖x‖) * Cχ' * (Cη' * ‖b₁ s y‖ + η (x - y) * g₂ s) := by
      filter_upwards [hs_split, hae_b₂_y] with y hy_split hy_b₂
      have hρ_eq : prodMollifier ε hε ((t, x) - (s, y)) = χ (t - s) * η (x - y) := rfl
      rw [norm_smul, Real.norm_of_nonneg (prodMollifier_nonneg ε hε _), hρ_eq]
      have hb_eq : bExt (s, y) = b s y :=
        ite_eq_left_iff.2 fun hnot ↦ (hnot hs_mem).elim
      rw [hb_eq]
      by_cases hball : x - y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε
      · have hxy : ‖x - y‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
        have hy_le : 1 + ‖y‖ ≤ 2 * (1 + ‖x‖) := by
          have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
              _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
          linarith [norm_nonneg x]
        have hχ0 : 0 ≤ χ (t - s) := ContDiffBump.nonneg_normed _ _
        have hη0 : 0 ≤ η (x - y) := ContDiffBump.nonneg_normed _ _
        calc χ (t - s) * η (x - y) * ‖b s y‖
            ≤ χ (t - s) * η (x - y) * ((1 + ‖y‖) * (‖b₁ s y‖ + ‖b₂ s y‖)) :=
              mul_le_mul_of_nonneg_left hy_split (mul_nonneg hχ0 hη0)
          _ ≤ Cχ' * η (x - y) * (2 * (1 + ‖x‖) * (‖b₁ s y‖ + g₂ s)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (hχ_le _) hη0)
                (mul_le_mul hy_le (add_le_add le_rfl hy_b₂) (by positivity) (by positivity))
                (by positivity) (mul_nonneg (le_max_right _ _) hη0)
          _ = 2 * (1 + ‖x‖) * Cχ' * (η (x - y) * ‖b₁ s y‖ + η (x - y) * g₂ s) := by ring
          _ ≤ 2 * (1 + ‖x‖) * Cχ' * (Cη' * ‖b₁ s y‖ + η (x - y) * g₂ s) := by
              refine mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right (hη_le _) (norm_nonneg _)) le_rfl)
                (by positivity)
      · have hη0 : η (x - y) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hm ↦ hball ?_
          rwa [(mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).tsupport_normed_eq,
            mollifierBump_rOut] at hm
        rw [hη0, mul_zero, zero_mul]
        have : 0 ≤ Cη' * ‖b₁ s y‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
        positivity
    have hrhs_y_int : Integrable
        (fun y ↦ 2 * (1 + ‖x‖) * Cχ' * (Cη' * ‖b₁ s y‖ + η (x - y) * g₂ s)) volume :=
      ((hs_b₁.norm.const_mul Cη').add (hη_shift_int.mul_const (g₂ s))).const_mul _
    have hlhs_y_meas : AEStronglyMeasurable
        (fun y ↦ ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖) volume := by
      have h1 : Measurable (fun y ↦ ρ ((t, x) - (s, y))) :=
        (prodMollifier_contDiff ε hε).continuous.measurable.comp
          (measurable_const.sub (measurable_const.prodMk measurable_id))
      have h2 : Measurable (fun y ↦ bExt (s, y)) := by
        have h : (fun y ↦ bExt (s, y)) = b s :=
          funext fun y ↦ ite_eq_left_iff.2 fun hnot ↦ (hnot hs_mem).elim
        rw [h]; exact hb_meas.comp measurable_prodMk_left
      exact (h1.smul h2).norm.aestronglyMeasurable
    have hlhs_y_int : Integrable (fun y ↦ ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖) volume :=
      hrhs_y_int.mono hlhs_y_meas (hpt_ae.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hy.trans (le_abs_self _))
    calc ∫ y, ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖
        ≤ ∫ y, 2 * (1 + ‖x‖) * Cχ' * (Cη' * ‖b₁ s y‖ + η (x - y) * g₂ s) :=
          integral_mono_ae hlhs_y_int hrhs_y_int hpt_ae
      _ = 2 * (1 + ‖x‖) * Cχ' *
            (Cη' * (∫ y, ‖b₁ s y‖) + (∫ y, η (x - y)) * g₂ s) := by
          rw [integral_const_mul, integral_add (hs_b₁.norm.const_mul Cη')
            (hη_shift_int.mul_const (g₂ s)), integral_const_mul, integral_mul_const]
      _ = 2 * (1 + ‖x‖) * Cχ' * (Cη' * g₁ s + g₂ s) := by
          rw [integral_sub_left_eq_self η volume x,
            (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).integral_normed, one_mul]
  rw [convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  calc ‖∫ p, ρ ((t, x) - p) • bExt p ∂μst‖
      ≤ ∫ p, ‖ρ ((t, x) - p) • bExt p‖ ∂μst := norm_integral_le_integral_norm _
    _ = ∫ s : ℝ, ∫ y, ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖ := integral_prod _ hInt.norm
    _ = ∫ s in Set.Ioo 0 T, ∫ y, ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_).symm
        have hz : ∀ y, ‖ρ ((t, x) - (s, y)) • bExt (s, y)‖ = 0 := fun y ↦ by
          have hb0 : bExt (s, y) = 0 := ite_eq_right_iff.2 fun h ↦ (hs h).elim
          rw [hb0, smul_zero, norm_zero]
        simp_rw [hz, integral_zero]
    _ ≤ ∫ s in Set.Ioo 0 T, 2 * (1 + ‖x‖) * Cχ' * (Cη' * g₁ s + g₂ s) :=
        integral_mono_ae hInt.norm.integral_prod_left.integrableOn
          (((hg₁_int.const_mul Cη').add hg₂_int).const_mul _) hae_slice
    _ = (1 + ‖x‖) * M := by
        have hpull : ∫ s in Set.Ioo 0 T, 2 * (1 + ‖x‖) * Cχ' * (Cη' * g₁ s + g₂ s) =
            2 * (1 + ‖x‖) * Cχ' * ∫ s in Set.Ioo 0 T, (Cη' * g₁ s + g₂ s) :=
          integral_const_mul (2 * (1 + ‖x‖) * Cχ') (fun s ↦ Cη' * g₁ s + g₂ s)
        have hadd : ∫ s in Set.Ioo 0 T, (Cη' * g₁ s + g₂ s) =
            (∫ s in Set.Ioo 0 T, Cη' * g₁ s) + ∫ s in Set.Ioo 0 T, g₂ s :=
          integral_add (hg₁_int.const_mul Cη') hg₂_int
        have hpull2 : ∫ s in Set.Ioo 0 T, Cη' * g₁ s = Cη' * ∫ s in Set.Ioo 0 T, g₁ s :=
          integral_const_mul Cη' g₁
        rw [hpull, hadd, hpull2]
        dsimp only [M]; ring

private lemma spatial_div_smul_eq {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : Differentiable ℝ η)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : Differentiable ℝ F)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, fderiv ℝ (fun z ↦ η z • F z) x (EuclideanSpace.single i 1) i) =
      η x * (∑ i : Fin d, fderiv ℝ F x (EuclideanSpace.single i 1) i) +
        fderiv ℝ η x (F x) := by
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun z ↦ η z • F z) x (EuclideanSpace.single i 1) i =
        η x * fderiv ℝ F x (EuclideanSpace.single i 1) i +
          fderiv ℝ η x (EuclideanSpace.single i 1) * F x i := fun i ↦ by
    have hd : HasFDerivAt (fun z ↦ η z • F z)
        (η x • fderiv ℝ F x + (fderiv ℝ η x).smulRight (F x)) x :=
      (hη x).hasFDerivAt.smul (hF x).hasFDerivAt
    have happ := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (DFunLike.congr_fun hd.fderiv (EuclideanSpace.single i 1))
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using happ
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hdecomp : F x = ∑ i : Fin d, F x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Smooth compactly supported velocity approximations $B_k \in C_c^\infty(\mathbb{R} \times
\mathbb{R}^d; \mathbb{R}^d)$ for a Sobolev velocity field $(b, Db)$ with spatial linear growth
and $\mathrm{div}_x b \in L^1((0, T); L^\infty(\mathbb{R}^d))$, converging to $b$ in
$L^1((0, T) \times K)$ on every compact $K \subseteq \mathbb{R}^d$ with uniform spatial divergence
bound $\int_0^T D_k(t)\, dt \le D + 1$. -/
theorem exists_smooth_approx_fields {d : ℕ} {T : ℝ} (hT : 0 < T)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hweak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb₁_meas : Measurable (Function.uncurry b₁))
    (hb₁_int : IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb₂_meas : Measurable (Function.uncurry b₂))
    (hb₂_lt : ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤)
    (hsplit : ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lt : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤) :
    ∃ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (D_seq : ℕ → ℝ → ℝ),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (B k))) ∧
      (∀ k, HasCompactSupport (Function.uncurry (B k))) ∧
      (∀ k, IntegrableOn (D_seq k) (Set.Ioo 0 T) volume) ∧
      (∀ k, ∀ t ∈ Set.Ioo 0 T, 0 ≤ D_seq k t) ∧
      (∀ k, ∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        |∑ i : Fin d, fderiv ℝ (B k t) x (EuclideanSpace.single i 1) i| ≤ D_seq k t) ∧
      (∀ k, ∫ t in Set.Ioo 0 T, D_seq k t ≤
        (∫ s in Set.Ioo 0 T,
          (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤
            volume).toReal) + 1) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        Tendsto (fun k ↦ ∫ q in Set.Ioo 0 T ×ˢ K, ‖B k q.1 q.2 - b q.1 q.2‖) atTop (𝓝 0) := by
  let μst : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  set bExt : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if p.1 ∈ Set.Ioo 0 T then b p.1 p.2 else 0
  have hb_int : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume :=
    fun _ hK ↦ integrableOn_b_of_linearGrowth hb_meas hb₁_int hb₂_meas hb₂_lt hsplit hK
  have hbExt_loc : LocallyIntegrable bExt μst := locallyIntegrable_extZero hb_int
  let θ_bump : ContDiffBump (T / 2) := ⟨T, 2 * T, hT, by linarith⟩
  let θ : ℝ → ℝ := θ_bump
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ := θ_bump.contDiff
  have hθ_cs : HasCompactSupport θ := θ_bump.hasCompactSupport
  have hθ_one : ∀ t ∈ Set.Ioo 0 T, θ t = 1 := fun t ht ↦
    θ_bump.one_of_mem_closedBall (by
      change dist t (T / 2) ≤ T
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨C_cut, hC_cut_nn, hC_cut⟩ := exists_approxLogCutoff_grad_const (d := d)
  have hdiv_step : ∀ k : ℕ, ∃ D_ε : ℝ → ℝ,
      (∀ t, 0 ≤ D_ε t) ∧ IntegrableOn D_ε (Set.Ioo 0 T) volume ∧
      (∫ t in Set.Ioo 0 T, D_ε t ≤
        ∫ s in Set.Ioo 0 T,
          (eLpNorm (fun x ↦ ∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) ⊤
            volume).toReal) ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        |∑ i : Fin d, fderiv ℝ (fun z ↦
          (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst]
            prodMollifier (mollifierScale k) (mollifierScale_pos k)) (t, z))
          x (EuclideanSpace.single i 1) i| ≤ D_ε t :=
    fun k ↦ spatial_div_prodMollifier_bound hb_int hDb_meas hDb_loc hweak hdiv_lt
      (mollifierScale k) (mollifierScale_pos k)
  choose D_moll hD_moll_nn hD_moll_int hD_moll_le hD_moll_pt using hdiv_step
  have hlin_step : ∀ k : ℕ, ∃ M_ε : ℝ, 0 ≤ M_ε ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        ‖(bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst]
          prodMollifier (mollifierScale k) (mollifierScale_pos k)) (t, x)‖ ≤ (1 + ‖x‖) * M_ε :=
    fun k ↦ linear_growth_prodMollifier_bound hb_meas hb₁_meas hb₁_int hb₂_meas hb₂_lt hsplit
      (mollifierScale k) (mollifierScale_pos k) (mollifierScale_le_one k)
  choose M_moll hM_moll_nn hM_moll_pt using hlin_step
  let R : ℕ → ℝ := fun k ↦ max ((k : ℝ) + 1) ((C_cut + 1) * (M_moll k + 1) * (T + 1))
  have hR_pos : ∀ k, 0 < R k := fun k ↦ lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k t x ↦
    (θ t * approxLogCutoff (R k) x) •
      (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst]
        prodMollifier (mollifierScale k) (mollifierScale_pos k)) (t, x)
  let D_seq : ℕ → ℝ → ℝ := fun k t ↦ D_moll k t + (C_cut / R k) * M_moll k
  refine ⟨B, D_seq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hconv_cd : ContDiff ℝ (⊤ : ℕ∞)
        (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst]
          prodMollifier (mollifierScale k) (mollifierScale_pos k)) :=
      (prodMollifier_hasCompactSupport (mollifierScale k)
        (mollifierScale_pos k)).contDiff_convolution_right _ hbExt_loc
        (prodMollifier_contDiff (mollifierScale k) (mollifierScale_pos k))
    exact ((hθ_cd.comp contDiff_fst).mul
      ((contDiff_approxLogCutoff (R k)).comp contDiff_snd)).smul hconv_cd
  · intro k
    have hcs_cut : HasCompactSupport
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ θ q.1 * approxLogCutoff (R k) q.2) :=
      HasCompactSupport.of_support_subset_isCompact
        (hθ_cs.isCompact.prod (hasCompactSupport_approxLogCutoff (hR_pos k)).isCompact)
        fun q hq ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hq),
          subset_tsupport _ (right_ne_zero_of_mul hq)⟩
    exact hcs_cut.smul_right
  · intro k
    exact (hD_moll_int k).add
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  · intro k t _
    have h1 := hD_moll_nn k t
    have h2 : 0 ≤ (C_cut / R k) * M_moll k :=
      mul_nonneg (div_nonneg hC_cut_nn (hR_pos k).le) (hM_moll_nn k)
    linarith
  · intro k t ht x
    set Fk : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
      (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst]
        prodMollifier (mollifierScale k) (mollifierScale_pos k)) (t, z)
    have hconv_cd : ContDiff ℝ (⊤ : ℕ∞)
        (bExt ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μst]
          prodMollifier (mollifierScale k) (mollifierScale_pos k)) :=
      (prodMollifier_hasCompactSupport (mollifierScale k)
        (mollifierScale_pos k)).contDiff_convolution_right _ hbExt_loc
        (prodMollifier_contDiff (mollifierScale k) (mollifierScale_pos k))
    have hFk_diff : Differentiable ℝ Fk :=
      (hconv_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hB_eq : B k t = fun z ↦ approxLogCutoff (R k) z • Fk z := by
      ext z i
      simp only [B, hθ_one t ht, one_mul, Fk]
    rw [hB_eq, spatial_div_smul_eq ((contDiff_approxLogCutoff (R k)).differentiable (by simp))
      hFk_diff x]
    have hterm1 : |approxLogCutoff (R k) x *
        ∑ i : Fin d, fderiv ℝ Fk x (EuclideanSpace.single i 1) i| ≤ D_moll k t := by
      rw [abs_mul, abs_of_nonneg (approxLogCutoff_nonneg (R k) x)]
      calc approxLogCutoff (R k) x *
              |∑ i : Fin d, fderiv ℝ Fk x (EuclideanSpace.single i 1) i|
          ≤ 1 * D_moll k t :=
            mul_le_mul (approxLogCutoff_le_one (R k) x) (hD_moll_pt k t x) (abs_nonneg _)
              zero_le_one
        _ = D_moll k t := one_mul _
    have hterm2 : |fderiv ℝ (approxLogCutoff (R k)) x (Fk x)| ≤ (C_cut / R k) * M_moll k := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (approxLogCutoff (R k)) x (Fk x)‖
          ≤ ‖fderiv ℝ (approxLogCutoff (R k)) x‖ * ‖Fk x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (approxLogCutoff (R k)) x‖ * ((1 + ‖x‖) * M_moll k) :=
            mul_le_mul_of_nonneg_left (hM_moll_pt k t x) (norm_nonneg _)
        _ = ((1 + ‖x‖) * ‖fderiv ℝ (approxLogCutoff (R k)) x‖) * M_moll k := by ring
        _ ≤ (C_cut / R k) * M_moll k :=
            mul_le_mul_of_nonneg_right (hC_cut (hR_pos k) x) (hM_moll_nn k)
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  · intro k
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (C_cut / R k) * M_moll k)
        (Set.Ioo 0 T) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    rw [show D_seq k = fun t ↦ D_moll k t + (C_cut / R k) * M_moll k from rfl,
      integral_add (hD_moll_int k) hconst_int, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
    have herr_le : T * ((C_cut / R k) * M_moll k) ≤ 1 := by
      have hR_ge : (C_cut + 1) * (M_moll k + 1) * (T + 1) ≤ R k := le_max_right _ _
      have hrew : T * ((C_cut / R k) * M_moll k) = (C_cut * M_moll k * T) / R k := by ring
      rw [hrew, div_le_one (hR_pos k)]
      refine (?_ : C_cut * M_moll k * T ≤ (C_cut + 1) * (M_moll k + 1) * (T + 1)).trans hR_ge
      have hc0 : 0 ≤ C_cut + 1 := by linarith
      have hm0 : 0 ≤ M_moll k := hM_moll_nn k
      have hm01 : 0 ≤ (C_cut + 1) * (M_moll k + 1) := mul_nonneg hc0 (by linarith)
      exact mul_le_mul
        (mul_le_mul (by linarith) (by linarith) hm0 hc0)
        (by linarith) hT.le hm01
    linarith [hD_moll_le k]
  · intro K hK
    obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set L_bound : ℝ := Real.log (2 + (max RK 0) ^ 2)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge L_bound
    refine (tendsto_prodMollifier_setIntegral_sub hb_int hK).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    refine setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun q hq ↦ ?_
    have hqR : ‖q.2‖ ≤ max RK 0 := by
      have hm := hRK hq.2
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)
    have hlog_le : Real.log (2 + ‖q.2‖ ^ 2) / R k ≤ 1 := by
      rw [div_le_one (hR_pos k)]
      have hsq : ‖q.2‖ ^ 2 ≤ (max RK 0) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg q.2, le_max_right RK 0]) hqR
      have hl1 : Real.log (2 + ‖q.2‖ ^ 2) ≤ L_bound :=
        Real.log_le_log (by positivity) (by linarith)
      have hl2 : (N₀ : ℝ) ≤ R k :=
        (by exact_mod_cast hk : (N₀ : ℝ) ≤ k).trans ((by linarith : (k : ℝ) ≤ (k : ℝ) + 1).trans
          (le_max_left _ _))
      exact hl1.trans (hN₀.trans hl2)
    have hcut1 : approxLogCutoff (R k) q.2 = 1 :=
      approxLogCutoff_eq_one_of_le (hR_pos k) hlog_le
    dsimp only [B]
    rw [hθ_one q.1 hq.1, hcut1, one_mul, one_smul]

end FieldMollification

end MeasureTheory.ContinuityTransportProof
