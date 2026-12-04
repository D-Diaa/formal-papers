module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exterior-Cone Boundary Survival Regularity Proof

Pure-proof under standard Lean axioms of exterior-cone boundary survival vanishing for isotropic
$\alpha$-stable
($0 < \alpha < 2$) and Brownian ($\alpha = 2$) exit-time processes
(`ProbabilityTheory.IsIsotropicStableExitProcess`), via elementary semigroup iteration of the
killed heat kernel $p_D$:

1. **Exterior-cone ball geometry**: at every scale $\rho \in (0, \varepsilon]$, the punctured
   exterior cone $C_{\mathrm{punc}}(Q, \xi, \varepsilon) \subseteq D^c$ contains an open ball of
   radius $\frac{1 - \cos\varepsilon}{4}\rho$ within distance $2\rho$ of every point in
   $\overline{B}(Q, \rho)$.
2. **Uniform scaling lower and tail bounds for $p$**: obtained directly from the Gaussian formula
   when $\alpha = 2$, and from the Laplace transform of the $(\alpha / 2)$-stable subordinator
   combined with Bochner-subordination Fubini exchange when $\alpha \in (0, 2)$.
3. **Single-step survival contraction**: integrating the lower bound over the exterior-cone ball
   yields a scale-independent constant $c_0 \in (0, 1/2]$ with
   $\mathrm{survivalProb}\,(p_D\,D)\,D\,(\rho^\alpha)\,z \le 1 - c_0$ for all
   $z \in \overline{B}(Q, \rho)$.
4. **Geometric-scale Chapman–Kolmogorov iteration**: iterating $t_{k+1} = (M^\alpha + 1)\,t_k$
   from $t_0 = \|y - Q\|^\alpha$ drives the survival probability below any target $\eta > 0$ once
   $\|y - Q\|$ is sufficiently small.

## Main declarations

* `ProbabilityTheory.tendsto_survivalProb_of_exteriorCone`: pure-proof under standard Lean axioms
  that for every
  `ProbabilityTheory.IsIsotropicStableExitProcess` on $\mathbb{R}^d$, every open set $D$ with
  `ProbabilityTheory.HasExteriorConeCondition`, every $Q \in \partial D$, and every $t > 0$,
  $\lim_{y \to Q,\, y \in D} \mathbb{P}_y(\tau_D > t) = 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Exterior-Cone Ball Geometry -/

section ConeBallGeometry

private lemma one_sub_cos_pos_of_Ioc {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2) :
    0 < 1 - Real.cos ε := by
  have hcos_lt : Real.cos ε < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hε0.le, hεπ.trans (by linarith [Real.pi_pos])⟩ hε0
  rw [Real.cos_zero] at hcos_lt
  linarith

private lemma cos_nonneg_of_Ioc {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2) :
    0 ≤ Real.cos ε :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hεπ⟩

private lemma ball_subset_puncturedConeSet {d : ℕ} {Q ξ : EuclideanSpace ℝ (Fin d)}
    {ε ρ : ℝ} (hξ : ‖ξ‖ = 1) (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2)
    (hρ0 : 0 < ρ) (hρε : ρ ≤ ε) :
    Metric.ball (Q + (ρ / 2) • ξ) ((ρ / 4) * (1 - Real.cos ε)) ⊆ puncturedConeSet Q ξ ε := by
  intro w hw
  have hcos_nn : 0 ≤ Real.cos ε := cos_nonneg_of_Ioc hε0 hεπ
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  let v : EuclideanSpace ℝ (Fin d) := w - (Q + (ρ / 2) • ξ)
  have hv_lt : ‖v‖ < (ρ / 4) * (1 - Real.cos ε) := by
    simpa only [Metric.mem_ball, dist_eq_norm, v] using hw
  have hv_le_quarter : ‖v‖ < ρ / 4 := by nlinarith
  have hwQ_eq : w - Q = (ρ / 2) • ξ + v := by simp only [v]; abel
  have hsmul_norm : ‖(ρ / 2) • ξ‖ = ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hρ0).le, hξ, mul_one]
  have hwQ_upper : ‖w - Q‖ ≤ ρ / 2 + ‖v‖ := by
    rw [hwQ_eq]
    exact (norm_add_le _ _).trans_eq (by rw [hsmul_norm])
  have hwQ_lower : ρ / 2 - ‖v‖ ≤ ‖w - Q‖ := by
    have h1 := norm_sub_norm_le ((ρ / 2) • ξ) (-v)
    rw [sub_neg_eq_add, ← hwQ_eq, hsmul_norm, norm_neg] at h1
    linarith
  have hinner_ge : ρ / 2 - ‖v‖ ≤ ⟪w - Q, ξ⟫ := by
    rw [hwQ_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hξ, one_pow,
      mul_one, RCLike.conj_to_real]
    have hcs : |⟪v, ξ⟫| ≤ ‖v‖ := by
      simpa only [hξ, mul_one] using abs_real_inner_le_norm v ξ
    linarith [(abs_le.mp hcs).1]
  rw [mem_puncturedConeSet_iff]
  refine ⟨?_, by linarith, by linarith⟩
  have hmul : Real.cos ε * ‖w - Q‖ ≤ Real.cos ε * (ρ / 2 + ‖v‖) :=
    mul_le_mul_of_nonneg_left hwQ_upper hcos_nn
  have hgap : (1 + Real.cos ε) * ‖v‖ ≤ (1 - Real.cos ε) * (ρ / 2) := by
    nlinarith [norm_nonneg v]
  linarith

private lemma norm_sub_le_two_mul_of_mem_coneBall {d : ℕ} {Q ξ z w : EuclideanSpace ℝ (Fin d)}
    {ε ρ : ℝ} (hξ : ‖ξ‖ = 1) (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2)
    (hρ0 : 0 < ρ) (hz : ‖z - Q‖ ≤ ρ)
    (hw : w ∈ Metric.ball (Q + (ρ / 2) • ξ) ((ρ / 4) * (1 - Real.cos ε))) :
    ‖z - w‖ ≤ 2 * ρ := by
  have hcos_nn : 0 ≤ Real.cos ε := cos_nonneg_of_Ioc hε0 hεπ
  have hv_lt : ‖w - (Q + (ρ / 2) • ξ)‖ < (ρ / 4) * (1 - Real.cos ε) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hsmul_norm : ‖(ρ / 2) • ξ‖ = ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hρ0).le, hξ, mul_one]
  have hwQ : ‖w - Q‖ ≤ ρ := by
    rw [show w - Q = (ρ / 2) • ξ + (w - (Q + (ρ / 2) • ξ)) by abel]
    have htri := norm_add_le ((ρ / 2) • ξ) (w - (Q + (ρ / 2) • ξ))
    rw [hsmul_norm] at htri
    nlinarith
  calc ‖z - w‖ = ‖(z - Q) - (w - Q)‖ := by congr 1; abel
    _ ≤ ‖z - Q‖ + ‖w - Q‖ := norm_sub_le _ _
    _ ≤ 2 * ρ := by linarith

end ConeBallGeometry

/-! ### 2. Gaussian Heat-Kernel Scaling and Exponential Tail Bounds -/

section GaussianBounds

private lemma integrable_gaussianWholeSpaceKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussianWholeSpaceKernel t x y) volume :=
  Integrable.of_integral_ne_zero
    (by rw [integral_gaussianWholeSpaceKernel_eq_one ht x]; exact one_ne_zero)

private lemma gaussianWholeSpaceKernel_formula {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t x y =
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := by
  rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  have h1 : 4 * Real.pi * (t / 2) = 2 * Real.pi * t := by ring
  have h2 : 4 * (t / 2) = 2 * t := by ring
  rw [h1, h2]

private lemma gaussianWholeSpaceKernel_lower_of_norm_sq_le {d : ℕ} {t K : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x - y‖ ^ 2 ≤ K * t) :
    (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-K / 2) ≤
      gaussianWholeSpaceKernel t x y := by
  rw [gaussianWholeSpaceKernel_formula ht]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h2t : 0 < 2 * t := by positivity
  rw [div_le_div_iff₀ two_pos h2t]
  nlinarith

private lemma gaussianWholeSpaceKernel_doubling {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel t x y =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) *
        gaussianWholeSpaceKernel (2 * t) x y := by
  rw [gaussianWholeSpaceKernel_formula ht, gaussianWholeSpaceKernel_formula (mul_pos two_pos ht)]
  have hpi : (2 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [show 2 * Real.pi * (2 * t) = 2 * (2 * Real.pi * t) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  rw [hpi]
  have hpow : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * (2 * t))) = Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))
      = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
          (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x - y‖ ^ 2 / (4 * t)) *
            Real.exp (-‖x - y‖ ^ 2 / (2 * (2 * t)))) := by rw [hpow, one_mul, hexp]
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) *
          ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (2 * (2 * t)))) := by ring

private lemma setIntegral_gaussianWholeSpaceKernel_tail_le {d : ℕ} {t R : ℝ}
    (ht : 0 < t) (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | R ≤ ‖y - x‖}, gaussianWholeSpaceKernel t x y ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-R ^ 2 / (4 * t)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | R ≤ ‖y - x‖}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-R ^ 2 / (4 * t))
  have hC_nn : 0 ≤ C := by positivity
  have hint1 : IntegrableOn (fun y ↦ gaussianWholeSpaceKernel t x y) S volume :=
    (integrable_gaussianWholeSpaceKernel ht x).integrableOn
  have hint2 : IntegrableOn (fun y ↦ C * gaussianWholeSpaceKernel (2 * t) x y) S volume :=
    ((integrable_gaussianWholeSpaceKernel (mul_pos two_pos ht) x).const_mul C).integrableOn
  calc ∫ y in S, gaussianWholeSpaceKernel t x y
      ≤ ∫ y in S, C * gaussianWholeSpaceKernel (2 * t) x y := by
        refine setIntegral_mono_on hint1 hint2 hS_meas fun y hy ↦ ?_
        rw [gaussianWholeSpaceKernel_doubling ht x y]
        refine mul_le_mul_of_nonneg_right ?_ (gaussianWholeSpaceKernel_nonneg (2 * t) x y)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hnorm : R ≤ ‖x - y‖ := by simpa only [S, mem_ofPred_eq, norm_sub_rev] using hy
        have hsq : R ^ 2 ≤ ‖x - y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - y)]) hnorm
        exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    _ = C * ∫ y in S, gaussianWholeSpaceKernel (2 * t) x y := integral_const_mul C _
    _ ≤ C * ∫ y, gaussianWholeSpaceKernel (2 * t) x y :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (integrable_gaussianWholeSpaceKernel (mul_pos two_pos ht) x)
            (Eventually.of_forall fun y ↦ gaussianWholeSpaceKernel_nonneg (2 * t) x y)) hC_nn
    _ = C := by rw [integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos ht) x, mul_one]

end GaussianBounds

/-! ### 3. Subordinator Mass Bounds and Bochner-Subordination Fubini Swap -/

section SubordinatorBounds

private lemma rpow_cancel_time {α t c : ℝ} (hα : 0 < α) (ht : 0 < t) (hc : 0 < c) :
    t * ((c * t ^ (2 / α))⁻¹) ^ (α / 2) = c ^ (-(α / 2)) := by
  rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hc.le) (inv_nonneg.mpr (Real.rpow_nonneg ht.le _)),
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
    Real.inv_rpow (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show (2 / α) * (α / 2) = 1 by field_simp, Real.rpow_one]
  field_simp

private lemma integrableOn_exp_mul_subDensity {η : ℝ → ℝ} (hmeas : Measurable η)
    (hnn : ∀ s, 0 ≤ η s) (hint : IntegrableOn η (Ioi 0) volume) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun s ↦ Real.exp (-(u * s)) * η s) (Ioi 0) volume := by
  have hm : Measurable (fun s ↦ Real.exp (-(u * s)) * η s) :=
    (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).neg)).mul hmeas
  refine hint.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnn s))]
  exact mul_le_of_le_one_left (hnn s)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hs.le)))

private lemma subDensity_upper_tail_le {α t B : ℝ} {η : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 < t) (hB : 0 < B)
    (hmeas : Measurable η) (hnn : ∀ s, 0 ≤ η s) (hint : IntegrableOn η (Ioi 0) volume)
    (hone : ∫ s in Ioi 0, η s = 1)
    (hlap : ∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * η s) =
      Real.exp (-(t * u ^ (α / 2)))) :
    ∫ s in Ioi (B * t ^ (2 / α)), η s ≤ 2 * B ^ (-(α / 2)) := by
  let S : ℝ := t ^ (2 / α)
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  let u : ℝ := (B * S)⁻¹
  have hu : 0 < u := inv_pos.mpr (mul_pos hB hS)
  have htu : t * u ^ (α / 2) = B ^ (-(α / 2)) := rpow_cancel_time hα ht hB
  have hint_exp := integrableOn_exp_mul_subDensity hmeas hnn hint hu.le
  have hint_diff : IntegrableOn (fun s ↦ (1 - Real.exp (-(u * s))) * η s) (Ioi 0) volume := by
    have hfun : (fun s ↦ (1 - Real.exp (-(u * s))) * η s) =
        fun s ↦ η s - Real.exp (-(u * s)) * η s := by ext s; ring
    rw [hfun]
    exact hint.sub hint_exp
  have hdiff_eq : (∫ s in Ioi 0, (1 - Real.exp (-(u * s))) * η s) =
      1 - Real.exp (-(B ^ (-(α / 2)))) := by
    have hfun : (fun s ↦ (1 - Real.exp (-(u * s))) * η s) =
        fun s ↦ η s - Real.exp (-(u * s)) * η s := by ext s; ring
    rw [hfun, integral_sub hint hint_exp, hone, hlap u hu.le, htu]
  have hone_sub_exp : 1 - Real.exp (-(B ^ (-(α / 2)))) ≤ B ^ (-(α / 2)) := by
    linarith [Real.add_one_le_exp (-(B ^ (-(α / 2))))]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [one_div]
    exact inv_anti₀ two_pos h2
  have hsub : Ioi (B * S) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (mul_pos hB hS).le
  have hhalf : (1 / 2 : ℝ) * ∫ s in Ioi (B * S), η s ≤
      ∫ s in Ioi (B * S), (1 - Real.exp (-(u * s))) * η s := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint.mono_set hsub).const_mul (1 / 2))
      (hint_diff.mono_set hsub) measurableSet_Ioi fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hnn s)
    have hus : 1 ≤ u * s := by
      have hgt : B * S < s := hs
      rw [show u * s = s / (B * S) by simp only [u, inv_mul_eq_div]]
      exact (one_le_div (mul_pos hB hS)).mpr hgt.le
    have hexp_le : Real.exp (-(u * s)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hmono : ∫ s in Ioi (B * S), (1 - Real.exp (-(u * s))) * η s ≤
      ∫ s in Ioi 0, (1 - Real.exp (-(u * s))) * η s := by
    refine setIntegral_mono_set hint_diff ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hu.le hs.le)))) (hnn s)
  linarith

private lemma subDensity_lower_tail_le {α t : ℝ} {η : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hmeas : Measurable η) (hnn : ∀ s, 0 ≤ η s) (hint : IntegrableOn η (Ioi 0) volume)
    (hlap : ∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * η s) =
      Real.exp (-(t * u ^ (α / 2)))) :
    ∫ s in Ioc 0 ((4 : ℝ) ^ (-(2 / α)) * t ^ (2 / α)), η s ≤ 1 / 4 := by
  let a : ℝ := (4 : ℝ) ^ (-(2 / α))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  let S : ℝ := t ^ (2 / α)
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  let u : ℝ := (a * S)⁻¹
  have hu : 0 < u := inv_pos.mpr (mul_pos ha hS)
  have htu : t * u ^ (α / 2) = 4 := by
    rw [rpow_cancel_time hα ht ha]
    simp only [a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show -(2 / α) * -(α / 2) = 1 by field_simp, Real.rpow_one]
  have hint_exp := integrableOn_exp_mul_subDensity hmeas hnn hint hu.le
  have hsub : Ioc 0 (a * S) ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have h1 : Real.exp (-1) * ∫ s in Ioc 0 (a * S), η s ≤
      ∫ s in Ioc 0 (a * S), Real.exp (-(u * s)) * η s := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint.mono_set hsub).const_mul (Real.exp (-1)))
      (hint_exp.mono_set hsub) measurableSet_Ioc fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnn s)
    have hus : u * s ≤ 1 := by
      rw [show u * s = s / (a * S) by simp only [u, inv_mul_eq_div]]
      exact (div_le_one (mul_pos ha hS)).mpr hs.2
    linarith
  have h2 : ∫ s in Ioc 0 (a * S), Real.exp (-(u * s)) * η s ≤ Real.exp (-4) := by
    rw [← htu, ← hlap u hu.le]
    refine setIntegral_mono_set hint_exp ?_ hsub.eventuallySubset
    exact ae_of_all _ fun s ↦ mul_nonneg (Real.exp_pos _).le (hnn s)
  have h3 : ∫ s in Ioc 0 (a * S), η s ≤ Real.exp (-3) := by
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos 1).le
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
    norm_num at hmul
    exact hmul
  have hexp3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (3 : ℝ)])
  exact h3.trans hexp3

private lemma subDensity_mid_mass_ge {α t : ℝ} {η : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hmeas : Measurable η) (hnn : ∀ s, 0 ≤ η s) (hint : IntegrableOn η (Ioi 0) volume)
    (hone : ∫ s in Ioi 0, η s = 1)
    (hlap : ∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * η s) =
      Real.exp (-(t * u ^ (α / 2)))) :
    1 / 2 ≤ ∫ s in Ioc ((4 : ℝ) ^ (-(2 / α)) * t ^ (2 / α))
      ((8 : ℝ) ^ (2 / α) * t ^ (2 / α)), η s := by
  let a : ℝ := (4 : ℝ) ^ (-(2 / α))
  let b : ℝ := (8 : ℝ) ^ (2 / α)
  let S : ℝ := t ^ (2 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  have ha_le1 : a ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hb_ge1 : 1 ≤ b := Real.one_le_rpow (by norm_num) (by positivity)
  have hab : a * S ≤ b * S := mul_le_mul_of_nonneg_right (ha_le1.trans hb_ge1) hS.le
  have hsplit1 : (∫ s in Ioi 0, η s) =
      (∫ s in Ioc 0 (a * S), η s) + ∫ s in Ioi (a * S), η s := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (mul_pos ha hS).le)),
      Ioc_union_Ioi_eq_Ioi (mul_pos ha hS).le]
  have hsplit2 : (∫ s in Ioi (a * S), η s) =
      (∫ s in Ioc (a * S) (b * S), η s) + ∫ s in Ioi (b * S), η s := by
    have hsub1 : Ioc (a * S) (b * S) ⊆ Ioi (0 : ℝ) :=
      Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (mul_pos ha hS).le)
    have hsub2 : Ioi (b * S) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (mul_pos hb hS).le
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set hsub1) (hint.mono_set hsub2), Ioc_union_Ioi_eq_Ioi hab]
  have hlow : ∫ s in Ioc 0 (a * S), η s ≤ 1 / 4 :=
    subDensity_lower_tail_le hα ht hmeas hnn hint hlap
  have hhigh : ∫ s in Ioi (b * S), η s ≤ 1 / 4 := by
    have h := subDensity_upper_tail_le hα ht hb hmeas hnn hint hone hlap
    have hval : 2 * b ^ (-(α / 2)) = 1 / 4 := by
      simp only [b, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      rw [show (2 / α) * -(α / 2) = -1 by field_simp, Real.rpow_neg_one]
      norm_num
    linarith
  linarith

private lemma setIntegral_subordinate_eq {d : ℕ} (hd : 1 ≤ d) {η : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) (hη_meas : Measurable η) (hη_nn : ∀ s, 0 ≤ η s)
    (hη_int : IntegrableOn η (Ioi 0) volume) (x : EuclideanSpace ℝ (Fin d))
    (hsub : ∀ y, f y = ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * η s) :
    (∫ y in U, f y) =
      ∫ s in Ioi 0, η s * (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y) := by
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have hprod_meas : Measurable
      (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (2 * sy.1) x sy.2 * η sy.1) :=
    (hgauss.measurable.comp
      (Measurable.prodMk (measurable_const.mul measurable_fst)
        (Measurable.prodMk measurable_const measurable_snd))).mul
      (hη_meas.comp measurable_fst)
  have hprod_int : Integrable
      (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (2 * sy.1) x sy.2 * η sy.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict U)) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact ((integrable_gaussianWholeSpaceKernel (mul_pos two_pos hs) x).mul_const (η s)).restrict
    · refine hη_int.mono' hprod_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_eq : (fun y ↦ ‖gaussianWholeSpaceKernel (2 * s) x y * η s‖) =
          fun y ↦ η s * gaussianWholeSpaceKernel (2 * s) x y := by
        ext y
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s)),
          mul_comm]
      rw [hnorm_eq, integral_const_mul]
      calc η s * ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y
          ≤ η s * ∫ y, gaussianWholeSpaceKernel (2 * s) x y :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (integrable_gaussianWholeSpaceKernel (mul_pos two_pos hs) x)
                (Eventually.of_forall fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)) (hη_nn s)
        _ = η s := by rw [integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs) x, mul_one]
  calc ∫ y in U, f y
      = ∫ y in U, ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * η s :=
        setIntegral_congr_fun hU fun y _ ↦ hsub y
    _ = ∫ s in Ioi 0, ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y * η s :=
        (integral_integral_swap hprod_int).symm
    _ = ∫ s in Ioi 0, η s * (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          have hfn : (fun y ↦ gaussianWholeSpaceKernel (2 * s) x y * η s) =
              fun y ↦ η s * gaussianWholeSpaceKernel (2 * s) x y := by ext y; ring
          rw [hfn, integral_const_mul]

private lemma integrableOn_subDensity_mul_setIntegral_gaussian {d : ℕ} (hd : 1 ≤ d) {η : ℝ → ℝ}
    (hη_meas : Measurable η) (hη_nn : ∀ s, 0 ≤ η s) (hη_int : IntegrableOn η (Ioi 0) volume)
    (U : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s ↦ η s * ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y)
      (Ioi 0) volume := by
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have hprod_meas : Measurable (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel (2 * sy.1) x sy.2) :=
    hgauss.measurable.comp
      (Measurable.prodMk (measurable_const.mul measurable_fst)
        (Measurable.prodMk measurable_const measurable_snd))
  have hint_meas : Measurable (fun s ↦ ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y) :=
    hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine hη_int.mono' (hη_meas.mul hint_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hnn_int : 0 ≤ ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y :=
    integral_nonneg fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _
  rw [Real.norm_of_nonneg (mul_nonneg (hη_nn s) hnn_int)]
  refine mul_le_of_le_one_right (hη_nn s) ?_
  calc ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y
      ≤ ∫ y, gaussianWholeSpaceKernel (2 * s) x y :=
        setIntegral_le_integral (integrable_gaussianWholeSpaceKernel (mul_pos two_pos hs) x)
          (Eventually.of_forall fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)
    _ = 1 := integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs) x

end SubordinatorBounds

/-! ### 4. Unified Lower and Tail Bounds for $p$ -/

section UnifiedKernelBounds

private lemma exists_ball_integral_lower {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    ∃ c_ker > 0, ∀ {ρ R : ℝ} {z c : EuclideanSpace ℝ (Fin d)},
      0 < ρ → 0 < R → (∀ w ∈ Metric.ball c R, ‖z - w‖ ≤ 2 * ρ) →
      c_ker * (ρ ^ d)⁻¹ * volume.real (Metric.ball c R) ≤
        ∫ w in Metric.ball c R, p (ρ ^ α) z w := by
  have hα0 : 0 < α := hsys.alpha_pos
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  rcases hsys.bochner_or_brownian with ⟨rfl, rfl, _⟩ | ⟨_, _, _, hsub_all⟩
  · refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2), by positivity,
      fun {ρ R z c} hρ hR hdist ↦ ?_⟩
    have hρ2 : 0 < ρ ^ (2 : ℝ) := Real.rpow_pos_of_pos hρ 2
    have hρ2_eq : ρ ^ (2 : ℝ) = ρ ^ 2 := Real.rpow_two ρ
    have hpow_eq : (2 * Real.pi * ρ ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * (ρ ^ d)⁻¹ := by
      rw [Real.mul_rpow (by positivity) hρ2.le, ← Real.rpow_mul hρ.le]
      have hmul : (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
      rw [hmul, Real.rpow_neg hρ.le, Real.rpow_natCast]
    have hconst : ∫ _ in Metric.ball c R,
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2) * (ρ ^ d)⁻¹) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2) * (ρ ^ d)⁻¹ *
          volume.real (Metric.ball c R) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (hp.integrableOn_set hρ2 z (Metric.ball c R)) Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
    have hsq : ‖z - w‖ ^ 2 ≤ 4 * ρ ^ (2 : ℝ) := by
      rw [hρ2_eq]
      nlinarith [hdist w hw, norm_nonneg (z - w)]
    have hlow := gaussianWholeSpaceKernel_lower_of_norm_sq_le (d := d) hρ2 hsq
    rw [hpow_eq] at hlow
    have h4 : (-4 : ℝ) / 2 = -2 := by norm_num
    rw [h4] at hlow
    linarith
  · let a : ℝ := (4 : ℝ) ^ (-(2 / α))
    let b : ℝ := (8 : ℝ) ^ (2 / α)
    have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨(1 / 2) * (4 * Real.pi * b) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / a)), by positivity,
      fun {ρ R z c} hρ hR hdist ↦ ?_⟩
    let t : ℝ := ρ ^ α
    have ht : 0 < t := Real.rpow_pos_of_pos hρ α
    have hS_eq : t ^ (2 / α) = ρ ^ 2 := by
      simp only [t, ← Real.rpow_mul hρ.le, show α * (2 / α) = 2 by field_simp, Real.rpow_two]
    obtain ⟨hη_meas, hη_nn, hη_int, hη_one, hη_lap, hsub⟩ := hsub_all t ht
    rw [setIntegral_subordinate_eq hsys.one_le_dim Metric.isOpen_ball.measurableSet
      hη_meas hη_nn hη_int z (hsub z)]
    have hint_outer := integrableOn_subDensity_mul_setIntegral_gaussian hsys.one_le_dim
      hη_meas hη_nn hη_int (Metric.ball c R) z
    let I : Set ℝ := Ioc (a * t ^ (2 / α)) (b * t ^ (2 / α))
    have hI_sub : I ⊆ Ioi (0 : ℝ) :=
      Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (mul_pos ha (Real.rpow_pos_of_pos ht _)).le)
    let L : ℝ := (4 * Real.pi * b) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / a)) *
      (ρ ^ d)⁻¹ * volume.real (Metric.ball c R)
    have hball_lb : ∀ s ∈ I, L ≤ ∫ w in Metric.ball c R, gaussianWholeSpaceKernel (2 * s) z w := by
      intro s hs
      have hs_pos : 0 < s := hI_sub hs
      have hs_lo : a * ρ ^ 2 < s := hS_eq ▸ hs.1
      have hs_hi : s ≤ b * ρ ^ 2 := hS_eq ▸ hs.2
      have hconst : ∫ _ in Metric.ball c R,
          ((4 * Real.pi * b) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / a)) * (ρ ^ d)⁻¹) = L := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (integrable_gaussianWholeSpaceKernel (mul_pos two_pos hs_pos) z).integrableOn
        Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
      have hsq : ‖z - w‖ ^ 2 ≤ (2 / a) * (2 * s) := by
        have hzw : ‖z - w‖ ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith [hdist w hw, norm_nonneg (z - w)]
        have h4 : 4 * ρ ^ 2 ≤ (2 / a) * (2 * s) := by
          have : 4 * (a * ρ ^ 2) ≤ 4 * s := by linarith
          rw [show (2 / a) * (2 * s) = 4 * s / a by ring]
          exact (le_div_iff₀ ha).mpr (by linarith)
        exact hzw.trans h4
      have hlow :=
        gaussianWholeSpaceKernel_lower_of_norm_sq_le (d := d) (mul_pos two_pos hs_pos) hsq
      have h2s : 2 * Real.pi * (2 * s) ≤ 4 * Real.pi * b * ρ ^ 2 := by nlinarith [Real.pi_pos]
      have hpow_le : (4 * Real.pi * b * ρ ^ 2) ^ (-(d : ℝ) / 2) ≤
          (2 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2s
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) two_pos.le)
      have hpow_eq : (4 * Real.pi * b * ρ ^ 2) ^ (-(d : ℝ) / 2) =
          (4 * Real.pi * b) ^ (-(d : ℝ) / 2) * (ρ ^ d)⁻¹ := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg ρ), ← Real.rpow_two,
          ← Real.rpow_mul hρ.le, show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
          Real.rpow_neg hρ.le, Real.rpow_natCast]
      have hexp_eq : -(2 / a) / 2 = -(1 / a) := by ring
      rw [hexp_eq] at hlow
      have hstep : (4 * Real.pi * b) ^ (-(d : ℝ) / 2) * (ρ ^ d)⁻¹ * Real.exp (-(1 / a)) ≤
          gaussianWholeSpaceKernel (2 * s) z w :=
        (mul_le_mul_of_nonneg_right (hpow_eq ▸ hpow_le) (Real.exp_pos _).le).trans hlow
      linarith
    have hmid : 1 / 2 ≤ ∫ s in I, subDensity t s :=
      subDensity_mid_mass_ge hα0 ht hη_meas hη_nn hη_int hη_one hη_lap
    calc (1 / 2) * (4 * Real.pi * b) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / a)) *
            (ρ ^ d)⁻¹ * volume.real (Metric.ball c R)
        = (1 / 2) * L := by simp only [L]; ring
      _ ≤ (∫ s in I, subDensity t s) * L :=
          mul_le_mul_of_nonneg_right hmid (by simp only [L]; positivity)
      _ = ∫ s in I, subDensity t s * L := (integral_mul_const L _).symm
      _ ≤ ∫ s in I, subDensity t s *
            (∫ w in Metric.ball c R, gaussianWholeSpaceKernel (2 * s) z w) :=
          setIntegral_mono_on ((hη_int.mono_set hI_sub).mul_const L) (hint_outer.mono_set hI_sub)
            measurableSet_Ioc fun s hs ↦ mul_le_mul_of_nonneg_left (hball_lb s hs) (hη_nn s)
      _ ≤ ∫ s in Ioi 0, subDensity t s *
            (∫ w in Metric.ball c R, gaussianWholeSpaceKernel (2 * s) z w) :=
          setIntegral_mono_set hint_outer
            (ae_of_all _ fun s ↦ mul_nonneg (hη_nn s)
              (integral_nonneg fun w ↦ gaussianWholeSpaceKernel_nonneg _ _ _))
            hI_sub.eventuallySubset

private lemma setIntegral_tail_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t M : ℝ} (ht : 0 < t) (hM : 1 ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y | M * t ^ (1 / α) ≤ ‖y - x‖}, p t x y ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-M / 8) + 2 * M ^ (-(α / 2)) := by
  have hα0 : 0 < α := hsys.alpha_pos
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let R : ℝ := M * t ^ (1 / α)
  have hR_nn : 0 ≤ R := by positivity
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | R ≤ ‖y - x‖}
  have hU_meas : MeasurableSet U :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet
  rcases hsys.bochner_or_brownian with ⟨rfl, rfl, _⟩ | ⟨_, _, _, hsub_all⟩
  · have hgauss := setIntegral_gaussianWholeSpaceKernel_tail_le (d := d) ht hR_nn x
    have hR2 : R ^ 2 = M ^ 2 * t := by
      simp only [R, mul_pow]
      congr 1
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
      norm_num
    have hexp_le : Real.exp (-R ^ 2 / (4 * t)) ≤ Real.exp (-M / 8) := by
      refine Real.exp_le_exp.mpr ?_
      rw [hR2, show -(M ^ 2 * t) / (4 * t) = -(M ^ 2 / 4) by field_simp]
      nlinarith
    have h1 : (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-R ^ 2 / (4 * t)) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-M / 8) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h2 : (0 : ℝ) ≤ 2 * M ^ (-(2 / 2 : ℝ)) := by positivity
    linarith
  · obtain ⟨hη_meas, hη_nn, hη_int, hη_one, hη_lap, hsub⟩ := hsub_all t ht
    rw [setIntegral_subordinate_eq hsys.one_le_dim hU_meas hη_meas hη_nn hη_int x (hsub x)]
    have hint_outer := integrableOn_subDensity_mul_setIntegral_gaussian hsys.one_le_dim
      hη_meas hη_nn hη_int U x
    let S : ℝ := t ^ (2 / α)
    have hS : 0 < S := Real.rpow_pos_of_pos ht _
    have hR2 : R ^ 2 = M ^ 2 * S := by
      simp only [R, S, mul_pow, ← Real.rpow_two, ← Real.rpow_mul ht.le]
      congr 2; ring
    have hsplit : (∫ s in Ioi 0, subDensity t s *
          (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y)) =
        (∫ s in Ioc 0 (M * S), subDensity t s *
          (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y)) +
        ∫ s in Ioi (M * S), subDensity t s *
          (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_outer.mono_set Ioc_subset_Ioi_self)
        (hint_outer.mono_set (Ioi_subset_Ioi (mul_pos hM0 hS).le)),
        Ioc_union_Ioi_eq_Ioi (mul_pos hM0 hS).le]
    rw [hsplit]
    let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-M / 8)
    have hC_nn : 0 ≤ C := by positivity
    have hpart1 : ∫ s in Ioc 0 (M * S), subDensity t s *
        (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y) ≤ C := by
      calc ∫ s in Ioc 0 (M * S), subDensity t s *
              (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y)
          ≤ ∫ s in Ioc 0 (M * S), subDensity t s * C := by
            refine setIntegral_mono_on (hint_outer.mono_set Ioc_subset_Ioi_self)
              ((hη_int.mono_set Ioc_subset_Ioi_self).mul_const C) measurableSet_Ioc fun s hs ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hη_nn s)
            have hgt := setIntegral_gaussianWholeSpaceKernel_tail_le (d := d)
              (mul_pos two_pos hs.1) hR_nn x
            refine hgt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
            rw [hR2]
            have h8s : 0 < 4 * (2 * s) := by linarith [hs.1]
            rw [div_le_div_iff₀ h8s (by norm_num : (0 : ℝ) < 8)]
            nlinarith [hs.2]
        _ = (∫ s in Ioc 0 (M * S), subDensity t s) * C := integral_mul_const C _
        _ ≤ (∫ s in Ioi 0, subDensity t s) * C :=
            mul_le_mul_of_nonneg_right
              (setIntegral_mono_set hη_int (ae_of_all _ hη_nn) Ioc_subset_Ioi_self.eventuallySubset)
              hC_nn
        _ = C := by rw [hη_one, one_mul]
    have hpart2 : ∫ s in Ioi (M * S), subDensity t s *
        (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y) ≤ 2 * M ^ (-(α / 2)) := by
      have hsub_ms : Ioi (M * S) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (mul_pos hM0 hS).le
      calc ∫ s in Ioi (M * S), subDensity t s *
              (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y)
          ≤ ∫ s in Ioi (M * S), subDensity t s := by
            refine setIntegral_mono_on (hint_outer.mono_set hsub_ms)
              (hη_int.mono_set hsub_ms) measurableSet_Ioi fun s hs ↦ ?_
            refine mul_le_of_le_one_right (hη_nn s) ?_
            have hs_pos : 0 < s := hsub_ms hs
            calc ∫ y in U, gaussianWholeSpaceKernel (2 * s) x y
                ≤ ∫ y, gaussianWholeSpaceKernel (2 * s) x y :=
                  setIntegral_le_integral
                    (integrable_gaussianWholeSpaceKernel (mul_pos two_pos hs_pos) x)
                    (Eventually.of_forall fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)
              _ = 1 := integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs_pos) x
        _ ≤ 2 * M ^ (-(α / 2)) :=
            subDensity_upper_tail_le hα0 ht hM0 hη_meas hη_nn hη_int hη_one hη_lap
    linarith

private lemma exists_tail_radius {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y in {y | (M / 2) * t ^ (1 / α) ≤ ‖y - x‖}, p t x y ≤ δ := by
  have hα0 : 0 < α := hsys.alpha_pos
  let C_d : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2)
  have hCd : 0 < C_d := by positivity
  let M' : ℝ := max 1 (max (16 * C_d / δ) ((4 / δ) ^ (2 / α)))
  have hM'1 : 1 ≤ M' := le_max_left _ _
  have hM'0 : 0 < M' := zero_lt_one.trans_le hM'1
  refine ⟨2 * M', by linarith, fun {t} ht x ↦ ?_⟩
  rw [show 2 * M' / 2 = M' by ring]
  refine (setIntegral_tail_le hsys ht hM'1 x).trans ?_
  have hterm1 : C_d * Real.exp (-M' / 8) ≤ δ / 2 := by
    have hexp : M' / 8 ≤ Real.exp (M' / 8) := by linarith [Real.add_one_le_exp (M' / 8)]
    have hinv : Real.exp (-M' / 8) ≤ 8 / M' := by
      rw [show -M' / 8 = -(M' / 8) by ring, Real.exp_neg, show 8 / M' = (M' / 8)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hexp
    have hM'_ge : 16 * C_d / δ ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
    have h8_le : C_d * (8 / M') ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hM'0 two_pos]
      have hmul := (div_le_iff₀ hδ).mp hM'_ge
      linarith
    exact (mul_le_mul_of_nonneg_left hinv hCd.le).trans h8_le
  have hterm2 : 2 * M' ^ (-(α / 2)) ≤ δ / 2 := by
    have hM'_ge : (4 / δ) ^ (2 / α) ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
    have hrpow : 4 / δ ≤ M' ^ (α / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hM'_ge (half_pos hα0).le
      rwa [← Real.rpow_mul (by positivity), show (2 / α) * (α / 2) = 1 by field_simp,
        Real.rpow_one] at h1
    rw [Real.rpow_neg hM'0.le, show 2 * (M' ^ (α / 2))⁻¹ = 2 / M' ^ (α / 2) by ring,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hM'0 _) two_pos]
    have hmul := (div_le_iff₀ hδ).mp hrpow
    linarith
  linarith

end UnifiedKernelBounds

/-! ### 5. Single-Step Exit Bound and Semigroup Iteration -/

section SemigroupIteration

private lemma exists_singleStep_survivalProb_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hD_open : IsOpen D) (hcone : HasExteriorConeCondition D ε)
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
      ∀ {ρ : ℝ} {z : EuclideanSpace ℝ (Fin d)},
        0 < ρ → ρ ≤ ε → ‖z - Q‖ ≤ ρ →
        survivalProb (pD D) D (ρ ^ α) z volume ≤ 1 - c₀ := by
  rcases hcone with ⟨hε0, hεπ, hconeQ⟩
  obtain ⟨ξ, hξ, hcone_sub⟩ := hconeQ Q hQ
  obtain ⟨c_ker, hc_ker_pos, hker_lb⟩ := exists_ball_integral_lower hsys
  have h1c : 0 < 1 - Real.cos ε := one_sub_cos_pos_of_Ioc hε0 hεπ
  have hV : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_unitBall_pos d
  let c₁ : ℝ := c_ker * ((1 - Real.cos ε) / 4) ^ d *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨min (1 / 2) c₁, lt_min (by norm_num) hc₁_pos, min_le_left _ _,
    fun {ρ z} hρ hρε hz ↦ ?_⟩
  have ht : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  let c : EuclideanSpace ℝ (Fin d) := Q + (ρ / 2) • ξ
  let R : ℝ := (ρ / 4) * (1 - Real.cos ε)
  have hR : 0 < R := by positivity
  have hB_sub_Dc : Metric.ball c R ⊆ Dᶜ :=
    (ball_subset_puncturedConeSet hξ hε0 hεπ hρ hρε).trans hcone_sub
  have hD_sub_Bc : D ⊆ (Metric.ball c R)ᶜ := subset_compl_comm.mp hB_sub_Dc
  have hball_lb : c₁ ≤ ∫ w in Metric.ball c R, p (ρ ^ α) z w := by
    have hlow := hker_lb hρ hR fun w hw ↦
      norm_sub_le_two_mul_of_mem_coneBall hξ hε0 hεπ hρ hz hw
    rw [volume_real_ball_eq d c hR] at hlow
    have hRpow : R ^ d = ρ ^ d * ((1 - Real.cos ε) / 4) ^ d := by
      rw [← mul_pow]; congr 1; simp only [R]; ring
    rw [hRpow] at hlow
    have hcancel : c_ker * (ρ ^ d)⁻¹ * (ρ ^ d * ((1 - Real.cos ε) / 4) ^ d *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) = c₁ := by
      have hρd : ρ ^ d ≠ 0 := (pow_pos hρ d).ne'
      simp only [c₁]
      field_simp
    linarith
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hsplit : (∫ w in Metric.ball c R, p (ρ ^ α) z w) +
      (∫ w in (Metric.ball c R)ᶜ, p (ρ ^ α) z w) = 1 := by
    rw [integral_add_compl Metric.isOpen_ball.measurableSet (hp.integrable ht z)]
    simpa only [survivalProb_apply, setIntegral_univ] using hsys.killedFamily.conservative ht z
  have hsurv_le : survivalProb (pD D) D (ρ ^ α) z volume ≤
      ∫ w in (Metric.ball c R)ᶜ, p (ρ ^ α) z w := by
    rw [survivalProb_apply]
    calc ∫ w in D, pD D (ρ ^ α) z w
        ≤ ∫ w in D, p (ρ ^ α) z w :=
          setIntegral_mono_on (hpD.integrableOn ht z) (hp.integrableOn_set ht z D)
            hD_open.measurableSet fun w _ ↦ hsys.killedFamily.le_ambient hD_open ht z w
      _ ≤ ∫ w in (Metric.ball c R)ᶜ, p (ρ ^ α) z w :=
          setIntegral_mono_set (hp.integrableOn_set ht z _)
            (ae_of_all _ fun w ↦ hp.nonneg ht z w) hD_sub_Bc.eventuallySubset
  have hc₀_le : min (1 / 2) c₁ ≤ c₁ := min_le_right _ _
  linarith

private lemma survivalProb_add_eq_integral {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsSymmetricSubMarkovDensity D q volume) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    survivalProb q D (s₁ + s₂) y volume =
      ∫ z in D, q s₁ y z * survivalProb q D s₂ z volume := by
  have hmeas_surv : Measurable (fun z ↦ survivalProb q D s₂ z volume) := by
    have hprod : Measurable (fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        q s₂ zw.1 zw.2) :=
      hq.measurable.comp (measurable_const.prodMk measurable_id)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hint_rhs : IntegrableOn (fun z ↦ q s₁ y z * survivalProb q D s₂ z volume) D volume := by
    have hmeas_l : Measurable (fun z ↦ q s₁ y z) :=
      hq.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (hq.integrableOn hs₁ y).mono' (hmeas_l.mul hmeas_surv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hq.measurableSet] with z _
    rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg hs₁ y z) (hq.survivalProb_nonneg hs₂ z))]
    exact mul_le_of_le_one_right (hq.nonneg hs₁ y z) (hq.survivalProb_le_one hs₂ z)
  have hmeas_prod : Measurable (fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (q s₁ y zw.1 * q s₂ zw.1 zw.2)) :=
    ENNReal.measurable_ofReal.comp <|
      (hq.measurable.comp ((measurable_const (a := s₁)).prodMk
        ((measurable_const (a := y)).prodMk measurable_fst))).mul
      (hq.measurable.comp ((measurable_const (a := s₂)).prodMk
        (measurable_fst.prodMk measurable_snd)))
  have hofReal : ENNReal.ofReal (survivalProb q D (s₁ + s₂) y volume) =
      ENNReal.ofReal (∫ z in D, q s₁ y z * survivalProb q D s₂ z volume) := by
    calc ENNReal.ofReal (survivalProb q D (s₁ + s₂) y volume)
        = ∫⁻ w in D, ENNReal.ofReal (q (s₁ + s₂) y w) := by
            rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal
              (hq.integrableOn (add_pos hs₁ hs₂) y)
              (ae_of_all _ fun w ↦ hq.nonneg (add_pos hs₁ hs₂) y w)]
      _ = ∫⁻ w in D, ∫⁻ z in D, ENNReal.ofReal (q s₁ y z * q s₂ z w) := by
            refine lintegral_congr fun w ↦ ?_
            rw [hq.chapmanKolmogorov hs₁ hs₂ y w,
              ofReal_integral_eq_lintegral_ofReal (hq.integrableOn_mul hs₁ hs₂ y w)
                (ae_of_all _ fun z ↦ mul_nonneg (hq.nonneg hs₁ y z) (hq.nonneg hs₂ z w))]
      _ = ∫⁻ z in D, ∫⁻ w in D, ENNReal.ofReal (q s₁ y z * q s₂ z w) :=
            (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
      _ = ∫⁻ z in D, ENNReal.ofReal (q s₁ y z) * ∫⁻ w in D, ENNReal.ofReal (q s₂ z w) := by
            refine lintegral_congr fun z ↦ ?_
            simp_rw [ENNReal.ofReal_mul (hq.nonneg hs₁ y z)]
            exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (hq.measurable.comp ((measurable_const (a := s₂)).prodMk
                ((measurable_const (a := z)).prodMk measurable_id))))
      _ = ∫⁻ z in D, ENNReal.ofReal (q s₁ y z * survivalProb q D s₂ z volume) := by
            refine lintegral_congr fun z ↦ ?_
            rw [ENNReal.ofReal_mul (hq.nonneg hs₁ y z), survivalProb_apply,
              ofReal_integral_eq_lintegral_ofReal (hq.integrableOn hs₂ z)
                (ae_of_all _ fun w ↦ hq.nonneg hs₂ z w)]
      _ = ENNReal.ofReal (∫ z in D, q s₁ y z * survivalProb q D s₂ z volume) :=
            (ofReal_integral_eq_lintegral_ofReal hint_rhs
              (ae_of_all _ fun z ↦ mul_nonneg (hq.nonneg hs₁ y z)
                (hq.survivalProb_nonneg hs₂ z))).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (hq.survivalProb_nonneg (add_pos hs₁ hs₂) y)
    (integral_nonneg fun z ↦ mul_nonneg (hq.nonneg hs₁ y z)
      (hq.survivalProb_nonneg hs₂ z))).mp hofReal

private lemma survivalProb_step_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Q y : EuclideanSpace ℝ (Fin d)} {c₀ M η ε tk : ℝ}
    (hc₀_le : c₀ ≤ 1 / 2) (hM : 2 ≤ M) (htk : 0 < tk)
    (hstep_cone : ∀ {ρ : ℝ} {z : EuclideanSpace ℝ (Fin d)},
      0 < ρ → ρ ≤ ε → ‖z - Q‖ ≤ ρ → survivalProb (pD D) D (ρ ^ α) z volume ≤ 1 - c₀)
    (htail : ∫ z in {z | (M / 2) * tk ^ (1 / α) ≤ ‖z - y‖}, p tk y z ≤ c₀ * η / 4)
    (hy_le : ‖y - Q‖ ≤ tk ^ (1 / α)) (hRk_le : M * tk ^ (1 / α) ≤ ε) :
    survivalProb (pD D) D ((M ^ α + 1) * tk) y volume ≤
      (1 - c₀) * survivalProb (pD D) D tk y volume + c₀ * η / 4 := by
  have hα0 : 0 < α := hsys.alpha_pos
  have hM0 : 0 < M := by linarith
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let Rk : ℝ := M * tk ^ (1 / α)
  have hRk_pos : 0 < Rk := mul_pos hM0 (Real.rpow_pos_of_pos htk _)
  have hRk_pow : Rk ^ α = M ^ α * tk := by
    simp only [Rk]
    rw [Real.mul_rpow hM0.le (Real.rpow_nonneg htk.le _), ← Real.rpow_mul htk.le,
      show (1 / α) * α = 1 by field_simp, Real.rpow_one]
  let Δt : ℝ := M ^ α * tk
  have hΔt : 0 < Δt := mul_pos (Real.rpow_pos_of_pos hM0 α) htk
  have hsum_t : (M ^ α + 1) * tk = tk + Δt := by simp only [Δt]; ring
  rw [hsum_t, survivalProb_add_eq_integral hpD htk hΔt y]
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall Q Rk
  have hA_meas : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hmeas_surv : Measurable (fun z ↦ survivalProb (pD D) D Δt z volume) := by
    have hprod : Measurable (fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D Δt zw.1 zw.2) :=
      hpD.measurable.comp (measurable_const.prodMk measurable_id)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hint_prod : IntegrableOn (fun z ↦ pD D tk y z * survivalProb (pD D) D Δt z volume)
      D volume := by
    have hmeas_l : Measurable (fun z ↦ pD D tk y z) :=
      hpD.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (hpD.integrableOn htk y).mono' (hmeas_l.mul hmeas_surv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z _
    rw [Real.norm_of_nonneg (mul_nonneg (hpD.nonneg htk y z) (hpD.survivalProb_nonneg hΔt z))]
    exact mul_le_of_le_one_right (hpD.nonneg htk y z) (hpD.survivalProb_le_one hΔt z)
  have hsplit : (∫ z in D, pD D tk y z * survivalProb (pD D) D Δt z volume) =
      (∫ z in D ∩ A, pD D tk y z * survivalProb (pD D) D Δt z volume) +
      ∫ z in D ∩ Aᶜ, pD D tk y z * survivalProb (pD D) D Δt z volume := by
    rw [← setIntegral_union
      (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
      (hD_open.measurableSet.inter hA_meas.compl)
      (hint_prod.mono_set inter_subset_left) (hint_prod.mono_set inter_subset_left),
      ← inter_union_distrib_left, union_compl_self, inter_univ]
  rw [hsplit]
  have hpart1 : ∫ z in D ∩ A, pD D tk y z * survivalProb (pD D) D Δt z volume ≤
      (1 - c₀) * survivalProb (pD D) D tk y volume := by
    calc ∫ z in D ∩ A, pD D tk y z * survivalProb (pD D) D Δt z volume
        ≤ ∫ z in D ∩ A, pD D tk y z * (1 - c₀) := by
          refine setIntegral_mono_on (hint_prod.mono_set inter_subset_left)
            ((hpD.integrableOn_set htk y (D ∩ A)).mul_const (1 - c₀))
            (hD_open.measurableSet.inter hA_meas) fun z hz ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hpD.nonneg htk y z)
          have hzQ : ‖z - Q‖ ≤ Rk := by
            simpa only [A, Metric.mem_closedBall, dist_eq_norm] using hz.2
          have hcone_b := hstep_cone hRk_pos hRk_le hzQ
          rwa [hRk_pow] at hcone_b
      _ = (∫ z in D ∩ A, pD D tk y z) * (1 - c₀) := integral_mul_const (1 - c₀) _
      _ ≤ (∫ z in D, pD D tk y z) * (1 - c₀) :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set (hpD.integrableOn htk y)
              (ae_of_all _ fun z ↦ hpD.nonneg htk y z) inter_subset_left.eventuallySubset)
            (by linarith)
      _ = (1 - c₀) * survivalProb (pD D) D tk y volume := by rw [survivalProb_apply, mul_comm]
  have hsub_tail : D ∩ Aᶜ ⊆ {z | (M / 2) * tk ^ (1 / α) ≤ ‖z - y‖} := by
    intro z hz
    have hzQ : Rk < ‖z - Q‖ := by
      simpa only [A, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] using hz.2
    have htri : ‖z - Q‖ ≤ ‖z - y‖ + ‖y - Q‖ := by
      rw [show z - Q = (z - y) + (y - Q) by abel]
      exact norm_add_le _ _
    have hy_half : ‖y - Q‖ ≤ Rk / 2 := by
      have : tk ^ (1 / α) ≤ (M / 2) * tk ^ (1 / α) :=
        le_mul_of_one_le_left (Real.rpow_nonneg htk.le _) (by linarith)
      have hhalf : Rk / 2 = (M / 2) * tk ^ (1 / α) := by simp only [Rk]; ring
      linarith
    have hhalf : Rk / 2 = (M / 2) * tk ^ (1 / α) := by simp only [Rk]; ring
    simp only [mem_ofPred_eq]
    linarith
  have hpart2 : ∫ z in D ∩ Aᶜ, pD D tk y z * survivalProb (pD D) D Δt z volume ≤ c₀ * η / 4 := by
    calc ∫ z in D ∩ Aᶜ, pD D tk y z * survivalProb (pD D) D Δt z volume
        ≤ ∫ z in D ∩ Aᶜ, p tk y z := by
          refine setIntegral_mono_on (hint_prod.mono_set inter_subset_left)
            (hp.integrableOn_set htk y (D ∩ Aᶜ))
            (hD_open.measurableSet.inter hA_meas.compl) fun z _ ↦ ?_
          exact (mul_le_of_le_one_right (hpD.nonneg htk y z) (hpD.survivalProb_le_one hΔt z)).trans
            (hsys.killedFamily.le_ambient hD_open htk y z)
      _ ≤ ∫ z in {z | (M / 2) * tk ^ (1 / α) ≤ ‖z - y‖}, p tk y z :=
          setIntegral_mono_set (hp.integrableOn_set htk y _)
            (ae_of_all _ fun z ↦ hp.nonneg htk y z) hsub_tail.eventuallySubset
      _ ≤ c₀ * η / 4 := htail
  linarith

/-- Pure-proof under standard Lean axioms of exterior-cone boundary survival vanishing: for every
isotropic
$\alpha$-stable ($0 < \alpha < 2$) or Brownian ($\alpha = 2$) exit-time process on $\mathbb{R}^d$,
every open set $D \subseteq \mathbb{R}^d$ satisfying `ProbabilityTheory.HasExteriorConeCondition`,
every boundary point $Q \in \partial D$, and every time $t > 0$,
$\lim_{y \to Q,\, y \in D} \mathbb{P}_y(\tau_D > t) = 0$. -/
theorem tendsto_survivalProb_of_exteriorCone
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ}
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hD_open : IsOpen D) (hcone : HasExteriorConeCondition D ε)
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
      (nhdsWithin Q D) (nhds 0) := by
  have hα0 : 0 < α := hsys.alpha_pos
  have hε0 : 0 < ε := hcone.1
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨c₀, hc₀_pos, hc₀_le, hstep_cone⟩ :=
    exists_singleStep_survivalProb_le hsys hD_open hcone hQ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨M, hM, htail⟩ := exists_tail_radius hsys (by positivity : 0 < c₀ * η / 4)
  have hM0 : 0 < M := by linarith
  let L : ℝ := M ^ α + 1
  have hL_gt1 : 1 < L := by
    have : 0 < M ^ α := Real.rpow_pos_of_pos hM0 α
    linarith
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hpow_tendsto : Tendsto (fun n : ℕ ↦ (1 - c₀) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_tendsto (η / 2) (half_pos hη)
  have hN_lt : (1 - c₀) ^ N < η / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) N)] at h
    exact h
  let δ₁ : ℝ := ε / (M * L ^ ((N : ℝ) / α))
  let δ₂ : ℝ := (t / L ^ N) ^ (1 / α)
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := Real.rpow_pos_of_pos (div_pos ht (pow_pos hL_pos N)) _
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hyD hy_dist ↦ ?_⟩
  rw [hsys.prob_exitTime_gt_eq_survivalProb hD_open ht y, Real.dist_eq, sub_zero,
    abs_of_nonneg (hpD.survivalProb_nonneg ht y)]
  have hy_ne_Q : y ≠ Q := fun heq ↦ hQ.2 (hD_open.interior_eq.symm ▸ (heq ▸ hyD))
  let r : ℝ := ‖y - Q‖
  have hr_pos : 0 < r := norm_sub_pos_iff.mpr hy_ne_Q
  have hr_lt_δ₁ : r < δ₁ := (by simpa only [dist_eq_norm] using hy_dist : r < min δ₁ δ₂).trans_le
    (min_le_left _ _)
  have hr_lt_δ₂ : r < δ₂ := (by simpa only [dist_eq_norm] using hy_dist : r < min δ₁ δ₂).trans_le
    (min_le_right _ _)
  let tk : ℕ → ℝ := fun k ↦ L ^ k * r ^ α
  have htk_pos : ∀ k, 0 < tk k := fun k ↦ mul_pos (pow_pos hL_pos k) (Real.rpow_pos_of_pos hr_pos α)
  have htk_rpow : ∀ k, (tk k) ^ (1 / α) = L ^ ((k : ℝ) / α) * r := fun k ↦ by
    simp only [tk]
    rw [Real.mul_rpow (pow_nonneg hL_pos.le k) (Real.rpow_nonneg hr_pos.le α),
      ← Real.rpow_natCast L k, ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hr_pos.le,
      show α * (1 / α) = 1 by field_simp, Real.rpow_one, mul_one_div]
  have hind : ∀ k ≤ N, survivalProb (pD D) D (tk k) y volume ≤ (1 - c₀) ^ k + η / 4 := by
    intro k
    induction k with
    | zero =>
        intro _
        have hle1 := hpD.survivalProb_le_one (htk_pos 0) y
        rw [pow_zero]
        linarith
    | succ k ih =>
        intro hkN
        have hk_lt : k < N := hkN
        have hrec : tk (k + 1) = (M ^ α + 1) * tk k := by
          simp only [tk, L, pow_succ]
          ring
        have hy_le : ‖y - Q‖ ≤ (tk k) ^ (1 / α) := by
          rw [htk_rpow k]
          have hL_ge1 : 1 ≤ L ^ ((k : ℝ) / α) :=
            Real.one_le_rpow hL_gt1.le (div_nonneg (Nat.cast_nonneg k) hα0.le)
          simpa only [r] using le_mul_of_one_le_left hr_pos.le hL_ge1
        have hRk_le : M * (tk k) ^ (1 / α) ≤ ε := by
          rw [htk_rpow k]
          have hL_mono : L ^ ((k : ℝ) / α) ≤ L ^ ((N : ℝ) / α) :=
            Real.rpow_le_rpow_of_exponent_le hL_gt1.le
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) hα0.le)
          have h1 : M * (L ^ ((k : ℝ) / α) * r) ≤ M * L ^ ((N : ℝ) / α) * r := by
            nlinarith [mul_le_mul_of_nonneg_left hL_mono hM0.le]
          have h2 : M * L ^ ((N : ℝ) / α) * r < ε := by
            have hmul := (lt_div_iff₀ (by positivity : 0 < M * L ^ ((N : ℝ) / α))).mp hr_lt_δ₁
            linarith
          linarith
        have hstep := survivalProb_step_le hsys hD_open hc₀_le hM (htk_pos k) hstep_cone
          (htail (htk_pos k) y) hy_le hRk_le
        rw [← hrec] at hstep
        have hih := ih hk_lt.le
        have h1c₀ : 0 ≤ 1 - c₀ := by linarith
        have hcomb : (1 - c₀) * survivalProb (pD D) D (tk k) y volume + c₀ * η / 4 ≤
            (1 - c₀) * ((1 - c₀) ^ k + η / 4) + c₀ * η / 4 := by
          nlinarith
        calc survivalProb (pD D) D (tk (k + 1)) y volume
            ≤ (1 - c₀) * ((1 - c₀) ^ k + η / 4) + c₀ * η / 4 := hstep.trans hcomb
          _ = (1 - c₀) ^ (k + 1) + η / 4 := by rw [pow_succ']; ring
  have htN_le : tk N ≤ t := by
    have hr_pow : r ^ α ≤ t / L ^ N := by
      have h1 := Real.rpow_le_rpow hr_pos.le hr_lt_δ₂.le hα0.le
      rwa [show δ₂ ^ α = t / L ^ N by
        simp only [δ₂, ← Real.rpow_mul (div_pos ht (pow_pos hL_pos N)).le,
          show (1 / α) * α = 1 by field_simp, Real.rpow_one]] at h1
    have hmul := (le_div_iff₀ (pow_pos hL_pos N)).mp hr_pow
    simpa only [tk, mul_comm] using hmul
  have hanti := hpD.survivalProb_antitone_time (htk_pos N) htN_le y
  have hN_bound := hind N le_rfl
  linarith

end SemigroupIteration

end ProbabilityTheory
