/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.DispersiveMoment
public import PaperLib.Analysis.KineticTransport.VlasovPoisson

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lagrangian Propagation and Differentiation of Translated Vlasov–Poisson Moments

Derivation (under standard Lean axioms) of forward-in-time integrability, continuity, spatial
$L^{(d+k)/d}$
dispersive density bounds, and exact time differentiation of translated moments
$M_k(t) = \iint \|x - (t + \alpha)v\|^k f(t, x, v)\,dv\,dx$ for classical Vlasov–Poisson solutions
`IsClassicalVlasovPoissonOn d f I` from initial moment finiteness alone — without any auxiliary
velocity-moment, current-integrability, or velocity-derivative domination hypotheses:

1. **Co-moving Galilean characteristic deviation**: along the forward characteristic launched from
   $p = (x_0, v_0)$ at $t = 0$, $Y(p, s) = X_0(p, s) - (s + \alpha)V_0(p, s)$ satisfies
   $\partial_s Y(p, s) = -(s + \alpha)E(s, X_0(p, s))$, hence $\|Y(p, s) - (x_0 - \alpha v_0)\|$
   is uniformly bounded on every compact convex time set $K \subseteq I$ containing $0$.
2. **Propagation, continuity, and dispersive density bounds**
   (`\label{thm:kt-illner-rein-virial}`(i)): pulling back along the measure-preserving flow
   $\Phi_{0, s}$ expresses $M_k(s) = \iint \|Y(p, s)\|^k f_0(p)\,dp$, proving integrability and
   continuity for $0 \le k \le n$ and spatial $L^{(d+k)/d}(\mathbb{R}^d)$ bounds via a Fubini
   co-null Borel set.
3. **Exact time differentiation of translated moments** (`\label{thm:kt-illner-rein-virial}`(ii)):
   for $2 \le k \le n$ and $M_n(0) < \infty$, dominated differentiation of $\|Y(p, s)\|^k f_0(p)$
   yields $\frac{d}{dt}\big|_I M_k(t) = -k(t + \alpha)\iint \|x - (t + \alpha)v\|^{k - 2}
   \langle x - (t + \alpha)v, E(t, x)\rangle f(t, x, v)\,dv\,dx$.

## Main declarations

* `PaperLib.Analysis.KineticTransport.hasDerivWithinAt_of_approx_hasDerivWithinAt`
* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.lagrangianY`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.hasDerivWithinAt_lagrangianY`,
  `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.exists_norm_lagrangianY_sub_le`
* `PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn` moment propagation:
  `integrable_translatedMoment_of_init`, `continuousOn_translatedMoment_of_init`,
  `eLpNorm_vlasovMacroscopicDensity_le_of_init_moment`,
  `hasDerivWithinAt_translatedMoment_of_init`

## References

* P.-L. Lions and B. Perthame, *Propagation of moments and regularity for the 3-dimensional
  Vlasov-Poisson system*, Invent. Math. (1991), DOI `10.1007/bf01232273`.
* K. Pfaffelmoser, *Global classical solutions of the Vlasov-Poisson system in three dimensions
  for general initial data*, J. Differential Equations (1992), DOI `10.1016/0022-0396(92)90033-j`.
* F. Castella, *Propagation of space moments in the Vlasov–Poisson Equation and further results*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire (1999), DOI `10.1016/s0294-1449(99)80026-2`.
* R. Illner and G. Rein, *Time decay of the solutions of the Vlasov-Poisson system in the plasma
  physical case*, Math. Methods Appl. Sci. (1996),
  DOI `10.1002/(sici)1099-1476(19961125)19:17<1409::aid-mma836>3.0.co;2-2`.
* R. T. Glassey, *The Cauchy Problem in Kinetic Theory*, SIAM, Philadelphia, PA, 1996,
  DOI `10.1137/1.9781611971477`.
-/

public section

noncomputable section

open Filter Function KineticTransport MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Analysis.KineticTransport

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

private lemma rpow_le_const_mul_one_add_rpow {k n C a b : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b + C) :
    a ^ k ≤ (2 * max 1 C) ^ k * (1 + b ^ n) := by
  set M := max 1 C
  have hM1 : 1 ≤ M := le_max_left 1 C
  have hCM : C ≤ M := le_max_right 1 C
  have haM : a ≤ b + M := by linarith
  have h2M_pos : 0 < 2 * M := by linarith
  have hbn_nn : 0 ≤ b ^ n := Real.rpow_nonneg hb n
  by_cases hb1 : b ≤ 1
  · have ha_le : a ≤ 2 * M := by linarith
    calc a ^ k ≤ (2 * M) ^ k := Real.rpow_le_rpow ha ha_le hk
      _ ≤ (2 * M) ^ k * (1 + b ^ n) :=
        le_mul_of_one_le_right (Real.rpow_nonneg h2M_pos.le k) (by linarith)
  · have hb1' : 1 ≤ b := (not_le.mp hb1).le
    have ha_le : a ≤ (2 * M) * b := by nlinarith
    calc a ^ k ≤ ((2 * M) * b) ^ k := Real.rpow_le_rpow ha ha_le hk
      _ = (2 * M) ^ k * b ^ k := Real.mul_rpow h2M_pos.le hb
      _ ≤ (2 * M) ^ k * b ^ n :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1' hkn)
          (Real.rpow_nonneg h2M_pos.le k)
      _ ≤ (2 * M) ^ k * (1 + b ^ n) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h2M_pos.le k)

private lemma norm_rpow_sub_two_mul_norm {d : ℕ} {k : ℝ} (hk : 2 ≤ k) (y : Ed(d)) :
    ‖y‖ ^ (k - 2) * ‖y‖ = ‖y‖ ^ (k - 1) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow (by linarith : k - 1 ≠ 0)]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [← Real.rpow_add_one hpos.ne', show k - 2 + 1 = k - 1 by ring]

/-- One-dimensional derivative approximation principle on a convex set $K \in \mathcal{N}_I(t)$:
if smooth approximants $g_\varepsilon$ ($\varepsilon \in (0, 1]$) approximate $g$ to
$O(\varepsilon^2)$ and their continuous derivatives $g'_\varepsilon$ approximate $g'$ to
$O(\varepsilon)$ uniformly on $K$, then $g$ has derivative $g'(t)$ within $I$ at $t$. -/
theorem hasDerivWithinAt_of_approx_hasDerivWithinAt {I K : Set ℝ} {t : ℝ}
    (htK : t ∈ K) (hK_conv : Convex ℝ K) (hK_nhds : K ∈ 𝓝[I] t) {g g' : ℝ → ℝ}
    {g_approx g_approx' : ℝ → ℝ → ℝ} {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hdiff : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ K, HasDerivWithinAt (g_approx ε) (g_approx' ε r) K r)
    (hcont' : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (g_approx' ε) K)
    (herr₀ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ K, |g_approx ε r - g r| ≤ C₀ * ε ^ 2)
    (herr₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r ∈ K, |g_approx' ε r - g' r| ≤ C₁ * ε) :
    HasDerivWithinAt g (g' t) I t := by
  have hg'_cont : ContinuousWithinAt g' K t := by
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    set ε₀ : ℝ := min 1 (δ / (4 * (C₁ + 1)))
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨hε₀_pos, min_le_left _ _⟩
    have hC₁ε₀ : C₁ * ε₀ ≤ δ / 4 := by
      calc C₁ * ε₀ ≤ (C₁ + 1) * (δ / (4 * (C₁ + 1))) :=
            mul_le_mul (by linarith) (min_le_right _ _) hε₀_pos.le (by linarith)
        _ = δ / 4 := by field_simp [show (C₁ + 1 : ℝ) ≠ 0 by linarith]
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont' ε₀ hε₀_mem t htK) (δ / 3) (by positivity)
    refine ⟨η, hη_pos, fun r hrK hrd ↦ ?_⟩
    have hc : dist (g_approx' ε₀ r) (g_approx' ε₀ t) < δ / 3 := hη hrK hrd
    rw [Real.dist_eq] at hc ⊢
    have h1 := herr₁ ε₀ hε₀_mem r hrK
    have h2 := herr₁ ε₀ hε₀_mem t htK
    have htri1 := abs_add_le (-(g_approx' ε₀ r - g' r))
      ((g_approx' ε₀ r - g' r - (g_approx' ε₀ t - g' t)) + 0 |> fun _ ↦
        (g_approx' ε₀ r - g_approx' ε₀ t) + (g_approx' ε₀ t - g' t))
    have htri2 := abs_add_le (g_approx' ε₀ r - g_approx' ε₀ t) (g_approx' ε₀ t - g' t)
    rw [abs_neg, show -(g_approx' ε₀ r - g' r) + ((g_approx' ε₀ r - g_approx' ε₀ t) +
      (g_approx' ε₀ t - g' t)) = g' r - g' t by ring] at htri1
    linarith
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.mp hg'_cont (δ / 3) (by positivity)
  set η : ℝ := min 1 (min (η₁ / 2) (δ / (6 * (C₀ + C₁ + 1))))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (half_pos hη₁_pos) (div_pos hδ (by linarith)))
  have hU : (K ∩ ball t η) ∩ (I \ {t}) ∈ 𝓝[I \ {t}] t := Filter.inter_mem
    (nhdsWithin_mono t sdiff_subset (Filter.inter_mem hK_nhds
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hη_pos)))) self_mem_nhdsWithin
  filter_upwards [hU] with s hs
  have hsK : s ∈ K := hs.1.1
  have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs.2.2
  set ε : ℝ := |s - t|
  have hε_pos : 0 < ε := abs_pos.mpr hst_ne
  have hε_lt_η : ε < η := by simpa [Real.dist_eq, ε] using mem_ball.mp hs.1.2
  have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε_lt_η.le.trans (min_le_left _ _)⟩
  let K_s : Set ℝ := K ∩ closedBall t ε
  have hKs_conv : Convex ℝ K_s := hK_conv.inter (convex_closedBall t ε)
  have htKs : t ∈ K_s := ⟨htK, mem_closedBall_self hε_pos.le⟩
  have hsKs : s ∈ K_s := ⟨hsK, by simp [Real.dist_eq, ε]⟩
  have hsup_g' : ∀ r ∈ K_s, |g' r - g' t| ≤ δ / 3 := fun r hr ↦ by
    have hr_lt : dist r t < η₁ :=
      ((mem_closedBall.mp hr.2).trans_lt (hε_lt_η.trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))).trans (half_lt_self hη₁_pos)
    exact (Real.dist_eq _ _ ▸ hη₁ hr.1 hr_lt).le
  have hmvt := hKs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ g_approx ε r - r * g' t) (f' := fun r ↦ g_approx' ε r - g' t)
    (C := C₁ * ε + δ / 3)
    (fun r hr ↦ by
      have hd1 : HasDerivWithinAt (g_approx ε) (g_approx' ε r) K_s r :=
        (hdiff ε hε_mem r hr.1).mono inter_subset_left
      have hd2 := ((hasDerivWithinAt_id r K_s).mul_const (g' t)).congr_deriv (one_mul _)
      exact hd1.sub hd2)
    (fun r hr ↦ by
      rw [Real.norm_eq_abs]
      calc |g_approx' ε r - g' t|
          = |(g_approx' ε r - g' r) + (g' r - g' t)| := by ring_nf
        _ ≤ |g_approx' ε r - g' r| + |g' r - g' t| := abs_add_le _ _
        _ ≤ C₁ * ε + δ / 3 := add_le_add (herr₁ ε hε_mem r hr.1) (hsup_g' r hr))
    htKs hsKs
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show (g_approx ε s - s * g' t) - (g_approx ε t - t * g' t) =
      (g_approx ε s - g_approx ε t) - (s - t) * g' t by ring] at hmvt
  have hslope_approx : |slope (g_approx ε) t s - g' t| ≤ C₁ * ε + δ / 3 := by
    rw [slope_def_field, div_sub' hst_ne, abs_div]
    exact (div_le_iff₀ hε_pos).mpr hmvt
  have hslope_diff : |slope g t s - slope (g_approx ε) t s| ≤ 2 * C₀ * ε := by
    rw [slope_def_field, slope_def_field, ← sub_div, abs_div,
      show (g s - g t) - (g_approx ε s - g_approx ε t) =
        -(g_approx ε s - g s) + (g_approx ε t - g t) by ring]
    refine (div_le_iff₀ hε_pos).mpr ?_
    calc |-(g_approx ε s - g s) + (g_approx ε t - g t)|
        ≤ |-(g_approx ε s - g s)| + |g_approx ε t - g t| := abs_add_le _ _
      _ ≤ C₀ * ε ^ 2 + C₀ * ε ^ 2 := by
          rw [abs_neg]; exact add_le_add (herr₀ ε hε_mem s hsK) (herr₀ ε hε_mem t htK)
      _ = (2 * C₀ * ε) * ε := by ring
  have hsmall : (2 * C₀ + C₁) * ε < 2 * δ / 3 := by
    have hε_lt : ε < δ / (6 * (C₀ + C₁ + 1)) :=
      hε_lt_η.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc (2 * C₀ + C₁) * ε ≤ 2 * (C₀ + C₁ + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ < 2 * (C₀ + C₁ + 1) * (δ / (6 * (C₀ + C₁ + 1))) :=
          mul_lt_mul_of_pos_left hε_lt (by linarith)
      _ = δ / 3 := by field_simp [show (C₀ + C₁ + 1 : ℝ) ≠ 0 by linarith]; ring
      _ < 2 * δ / 3 := by linarith
  rw [Real.dist_eq]
  have htri : |slope g t s - g' t| ≤
      |slope g t s - slope (g_approx ε) t s| + |slope (g_approx ε) t s - g' t| := by
    calc |slope g t s - g' t|
        = |(slope g t s - slope (g_approx ε) t s) + (slope (g_approx ε) t s - g' t)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

namespace IsClassicalVlasovPoissonOn

variable {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} {I : Set ℝ}

/-- Co-moving Galilean deviation $Y(p, s) = X_0(p, s) - (s + \alpha)V_0(p, s)$ along the forward
characteristic launched from $p = (x_0, v_0)$ at $t = 0$. -/
@[expose]
def lagrangianY (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ) (p : Ed(d) × Ed(d)) (s : ℝ) :
    Ed(d) :=
  h.charX 0 p.1 p.2 s - (s + α) • h.charV 0 p.1 p.2 s

lemma lagrangianY_def (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ) (p : Ed(d) × Ed(d))
    (s : ℝ) : h.lagrangianY α p s = h.charX 0 p.1 p.2 s - (s + α) • h.charV 0 p.1 p.2 s := rfl

@[simp] lemma lagrangianY_zero (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ)
    (p : Ed(d) × Ed(d)) : h.lagrangianY α p 0 = p.1 - α • p.2 := by
  simp [lagrangianY, h.charX_self h.zero_mem, h.charV_self h.zero_mem]

lemma lagrangianY_charFlowEquiv_symm (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ) {s : ℝ}
    (hs : s ∈ I) (q : Ed(d) × Ed(d)) :
    h.lagrangianY α (h.charFlowEquiv hs h.zero_mem q) s = q.1 - (s + α) • q.2 := by
  simp only [lagrangianY, charFlowEquiv_apply, h.charX_comp hs h.zero_mem hs,
    h.charV_comp hs h.zero_mem hs, h.charX_self hs, h.charV_self hs]

lemma measurable_lagrangianY (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ) {s : ℝ} (hs : s ∈ I) :
    Measurable (fun p : Ed(d) × Ed(d) ↦ h.lagrangianY α p s) := by
  have hm := (h.charFlowEquiv h.zero_mem hs).measurable
  have hX : Measurable (fun p : Ed(d) × Ed(d) ↦ h.charX 0 p.1 p.2 s) := by
    simpa only [Function.comp_def, charFlowEquiv_apply] using measurable_fst.comp hm
  have hV : Measurable (fun p : Ed(d) × Ed(d) ↦ h.charV 0 p.1 p.2 s) := by
    simpa only [Function.comp_def, charFlowEquiv_apply] using measurable_snd.comp hm
  exact hX.sub (hV.const_smul (s + α))

/-- Time derivative $\frac{d}{ds}\big|_I Y(p, s) = -(s + \alpha) E(s, X_0(p, s))$ along $I$. -/
theorem hasDerivWithinAt_lagrangianY (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ) {s : ℝ}
    (hs : s ∈ I) (p : Ed(d) × Ed(d)) :
    HasDerivWithinAt (h.lagrangianY α p)
      (-(s + α) • vlasovSelfField d f s (h.charX 0 p.1 p.2 s)) I s := by
  obtain ⟨_, _, hdX, hdV⟩ :=
    isVlasovCharacteristicOn_iff.mp (h.isVlasovCharacteristicOn_char h.zero_mem p.1 p.2)
  have hsmul := ((hasDerivWithinAt_id s I).add_const α).smul (hdV s hs)
  refine ((hdX s hs).sub hsmul).congr_deriv ?_
  dsimp only [id_eq]; module

/-- Uniform compact-time bounds on $\|(s + \alpha) E(s, x)\|$ and $\|Y(p, s) - (x_0 - \alpha v_0)\|$
over any compact convex $K \subseteq I$ containing $0$. -/
theorem exists_norm_lagrangianY_sub_le (h : IsClassicalVlasovPoissonOn d f I) (α : ℝ) {K : Set ℝ}
    (hKI : K ⊆ I) (h0K : 0 ∈ K) (hK : IsCompact K) (hK_conv : Convex ℝ K) :
    ∃ B_K C_K : ℝ, 0 ≤ B_K ∧ 0 ≤ C_K ∧
      (∀ s ∈ K, ∀ x : Ed(d), ‖-(s + α) • vlasovSelfField d f s x‖ ≤ B_K) ∧
      (∀ s ∈ K, ∀ p : Ed(d) × Ed(d), ‖h.lagrangianY α p s - (p.1 - α • p.2)‖ ≤ C_K) := by
  obtain ⟨B_E, hBE_nn, hB_E⟩ := h.exists_norm_vlasovSelfField_le_on_compact hKI hK
  obtain ⟨S_a, hSa⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_id.add (continuousOn_const (c := α)))
  obtain ⟨S_0, hS0⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  set S₁ := max S_a 0; set S₂ := max S_0 0
  have hS₁_nn : 0 ≤ S₁ := le_max_right _ _; have hS₂_nn : 0 ≤ S₂ := le_max_right _ _
  have hderiv_bdd : ∀ s ∈ K, ∀ x : Ed(d), ‖-(s + α) • vlasovSelfField d f s x‖ ≤ S₁ * B_E := by
    intro s hs x
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have hsa0 : |s + α| ≤ S_a := by simpa [Real.norm_eq_abs] using hSa s hs
    exact mul_le_mul (hsa0.trans (le_max_left _ _)) (hB_E s hs x) (norm_nonneg _) hS₁_nn
  refine ⟨S₁ * B_E, (S₁ * B_E) * S₂, mul_nonneg hS₁_nn hBE_nn,
    mul_nonneg (mul_nonneg hS₁_nn hBE_nn) hS₂_nn, hderiv_bdd, fun s hs p ↦ ?_⟩
  have hlip := hK_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (h.hasDerivWithinAt_lagrangianY α (hKI hr) p).mono hKI)
    (fun r hr ↦ hderiv_bdd r hr (h.charX 0 p.1 p.2 r)) h0K hs
  rw [h.lagrangianY_zero] at hlip
  have hs0 : |s| ≤ S_0 := by simpa [Real.norm_eq_abs] using hS0 s hs
  have hs_le : ‖s - 0‖ ≤ S₂ := by
    rw [sub_zero, Real.norm_eq_abs]
    exact hs0.trans (le_max_left S_0 0)
  exact hlip.trans (mul_le_mul_of_nonneg_left hs_le (mul_nonneg hS₁_nn hBE_nn))

private lemma integrable_one_add_moment_init (h : IsClassicalVlasovPoissonOn d f I) {α n : ℝ}
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ n * f 0 p.1 p.2) volume) :
    Integrable (fun p : Ed(d) × Ed(d) ↦ (1 + ‖p.1 - α • p.2‖ ^ n) * f 0 p.1 p.2) volume :=
  (h.integrable_init.add hM0).congr
    (ae_of_all _ fun p ↦ by dsimp only [Pi.add_apply, uncurry]; ring)

/-- **Forward-in-time propagation of translated moments** (`\label{thm:kt-illner-rein-virial}`(i)):
if $(x, v) \mapsto \|x - \alpha v\|^n f(0, x, v)$ is integrable ($0 \le k \le n$), then for every
$t \in I$, $(x, v) \mapsto \|x - (t + \alpha)v\|^k f(t, x, v)$ is integrable and
$M_k(t) = \iint \|Y(p, t)\|^k f(0, p)\,dp$. -/
theorem integrable_translatedMoment_of_init (h : IsClassicalVlasovPoissonOn d f I) {α k n : ℝ}
    (hk : 0 ≤ k) (hkn : k ≤ n)
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ n * f 0 p.1 p.2) volume)
    {t : ℝ} (ht : t ∈ I) :
    Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - (t + α) • p.2‖ ^ k * f t p.1 p.2) volume ∧
      translatedMoment d (t + α) k (f t) =
        ∫ p : Ed(d) × Ed(d), ‖h.lagrangianY α p t‖ ^ k * f 0 p.1 p.2 := by
  obtain ⟨K, hKI, h0K, htK, hK_comp, hK_conv⟩ := exists_compact_convex_superset_zero h.zero_mem
    h.convex (singleton_subset_iff.mpr ht) isCompact_singleton
  obtain ⟨_, C_K, _, hCK_nn, _, hY_sub⟩ :=
    h.exists_norm_lagrangianY_sub_le α hKI h0K hK_comp hK_conv
  have hdom_int := (h.integrable_one_add_moment_init hM0).const_mul ((2 * max 1 C_K) ^ k)
  let G : Ed(d) × Ed(d) → ℝ := fun p ↦ ‖h.lagrangianY α p t‖ ^ k * f 0 p.1 p.2
  have hlag_int : Integrable G volume := by
    have hm : AEStronglyMeasurable G volume :=
      (((continuous_norm.measurable.comp (h.measurable_lagrangianY α ht)).pow_const k).mul
        (h.continuous_slice h.zero_mem).measurable).aestronglyMeasurable
    refine hdom_int.mono' hm (ae_of_all _ fun p ↦ ?_)
    have hf0_nn := h.init_nonneg p.1 p.2
    dsimp only [G]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) hf0_nn), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (rpow_le_const_mul_one_add_rpow hk hkn hCK_nn
      (norm_nonneg _) (norm_nonneg _) ?_) hf0_nn
    calc ‖h.lagrangianY α p t‖
        = ‖(p.1 - α • p.2) + (h.lagrangianY α p t - (p.1 - α • p.2))‖ := by abel_nf
      _ ≤ ‖p.1 - α • p.2‖ + ‖h.lagrangianY α p t - (p.1 - α • p.2)‖ := norm_add_le _ _
      _ ≤ ‖p.1 - α • p.2‖ + C_K := by linarith [hY_sub t (htK (mem_singleton t)) p]
  have hcomp_eq : (fun q : Ed(d) × Ed(d) ↦ ‖q.1 - (t + α) • q.2‖ ^ k * f t q.1 q.2) =
      fun q ↦ G (h.charFlowEquiv ht h.zero_mem q) := by
    ext q; dsimp only [G]
    rw [h.lagrangianY_charFlowEquiv_symm α ht q, charFlowEquiv_apply,
      ← h.eq_at_charFlow h.zero_mem ht q.1 q.2]
  have ht_int :
      Integrable (fun q : Ed(d) × Ed(d) ↦ ‖q.1 - (t + α) • q.2‖ ^ k * f t q.1 q.2) volume := by
    rw [hcomp_eq]
    exact (h.measurePreserving_charFlowEquiv ht h.zero_mem).integrable_comp_of_integrable hlag_int
  refine ⟨ht_int, ?_⟩
  rw [translatedMoment_eq_integral_prod (t + α) k ht_int, hcomp_eq]
  exact (h.measurePreserving_charFlowEquiv ht h.zero_mem).integral_comp
    (h.charFlowEquiv ht h.zero_mem).measurableEmbedding G

/-- **Time continuity of translated moments** (`\label{thm:kt-illner-rein-virial}`(i)):
$t \mapsto M_k(t)$ is continuous on $I$ whenever $0 \le k \le n$ and $M_n(0) < \infty$. -/
theorem continuousOn_translatedMoment_of_init (h : IsClassicalVlasovPoissonOn d f I) {α k n : ℝ}
    (hk : 0 ≤ k) (hkn : k ≤ n)
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ n * f 0 p.1 p.2) volume) :
    ContinuousOn (fun t ↦ translatedMoment d (t + α) k (f t)) I := by
  intro t ht
  obtain ⟨K₀, hK₀I, htK₀, hK₀_comp, _, hK₀_nhds⟩ := exists_compact_convex_nhdsWithin h.convex ht
  obtain ⟨K, hKI, h0K, hK₀K, hK_comp, hK_conv⟩ :=
    exists_compact_convex_superset_zero h.zero_mem h.convex hK₀I hK₀_comp
  have htK : t ∈ K := hK₀K htK₀
  have hK_nhds : K ∈ 𝓝[I] t := mem_of_superset hK₀_nhds hK₀K
  obtain ⟨_, C_K, _, hCK_nn, _, hY_sub⟩ :=
    h.exists_norm_lagrangianY_sub_le α hKI h0K hK_comp hK_conv
  let bound : Ed(d) × Ed(d) → ℝ :=
    fun p ↦ (2 * max 1 C_K) ^ k * ((1 + ‖p.1 - α • p.2‖ ^ n) * f 0 p.1 p.2)
  have hbound_int : Integrable bound volume :=
    (h.integrable_one_add_moment_init hM0).const_mul ((2 * max 1 C_K) ^ k)
  have hcongr : ∀ᶠ s in 𝓝[I] t, translatedMoment d (s + α) k (f s) =
      ∫ p : Ed(d) × Ed(d), ‖h.lagrangianY α p s‖ ^ k * f 0 p.1 p.2 := by
    filter_upwards [hK_nhds] with s hs
    exact (h.integrable_translatedMoment_of_init hk hkn hM0 (hKI hs)).2
  rw [ContinuousWithinAt, (h.integrable_translatedMoment_of_init hk hkn hM0 ht).2,
    tendsto_congr' hcongr]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int
    (ae_of_all _ fun p ↦ ?_)
  · filter_upwards [hK_nhds] with s hs
    exact (((continuous_norm.measurable.comp (h.measurable_lagrangianY α (hKI hs))).pow_const k).mul
      (h.continuous_slice h.zero_mem).measurable).aestronglyMeasurable
  · filter_upwards [hK_nhds] with s hs; refine ae_of_all _ fun p ↦ ?_
    have hf0_nn := h.init_nonneg p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) hf0_nn)]
    dsimp only [bound]; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (rpow_le_const_mul_one_add_rpow hk hkn hCK_nn
      (norm_nonneg _) (norm_nonneg _) ?_) hf0_nn
    calc ‖h.lagrangianY α p s‖
        = ‖(p.1 - α • p.2) + (h.lagrangianY α p s - (p.1 - α • p.2))‖ := by abel_nf
      _ ≤ ‖p.1 - α • p.2‖ + ‖h.lagrangianY α p s - (p.1 - α • p.2)‖ := norm_add_le _ _
      _ ≤ ‖p.1 - α • p.2‖ + C_K := by linarith [hY_sub s hs p]
  · rcases hk.eq_or_lt with rfl | hk_pos
    · simp [tendsto_const_nhds]
    · have hY_cont : ContinuousWithinAt (fun s ↦ ‖h.lagrangianY α p s‖ ^ k) I t :=
        ((Real.continuous_rpow_const hk_pos.le).continuousAt.comp_continuousWithinAt
          (continuous_norm.continuousAt.comp_continuousWithinAt
            (h.hasDerivWithinAt_lagrangianY α ht p).continuousWithinAt))
      exact hY_cont.tendsto.mul_const _

/-- **Spatial $L^{(d+k)/d}(\mathbb{R}^d)$ dispersive density bound from initial moment finiteness**
(`\label{thm:kt-illner-rein-virial}`(i)): proved via a Fubini co-null Borel set without assuming
everywhere velocity-slice moment integrability. -/
theorem eLpNorm_vlasovMacroscopicDensity_le_of_init_moment (h : IsClassicalVlasovPoissonOn d f I)
    (hd : 1 ≤ d) {α k n M_inf t : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n) (hM_pos : 0 < M_inf)
    (hM_inf : ∀ x v, |f 0 x v| ≤ M_inf)
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ n * f 0 p.1 p.2) volume)
    (ht : t ∈ I) (htα : 0 < t + α) :
    eLpNorm (vlasovMacroscopicDensity d f t) (ENNReal.ofReal (((d : ℝ) + k) / d)) volume ≤
      ENNReal.ofReal (dispersiveDensityConst d * M_inf ^ (k / ((d : ℝ) + k)) *
        (t + α) ^ (-(k * (d : ℝ) / ((d : ℝ) + k))) *
        translatedMoment d (t + α) k (f t) ^ ((d : ℝ) / ((d : ℝ) + k))) := by
  have hp_int := (h.integrable_translatedMoment_of_init hk hkn hM0 ht).1
  have hp_prod : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - (t + α) • p.2‖ ^ k * f t p.1 p.2)
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hae_v : ∀ᵐ x : Ed(d) ∂volume,
      Integrable (fun v ↦ ‖x - (t + α) • v‖ ^ k * f t x v) volume :=
    (integrable_prod_iff hp_prod.aestronglyMeasurable).mp hp_prod |>.1
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_v)
  set O : Set Ed(d) := Nᶜ
  have hO_meas : MeasurableSet O := hN_meas.compl
  have hO_ae : O ∈ ae volume := mem_ae_iff.mpr (by simpa [O] using hN_zero)
  have hrest : (volume : Measure Ed(d)).restrict O = volume :=
    Measure.restrict_eq_self_of_ae_mem hO_ae
  have hm_int : Integrable (translatedDensityMoment d (t + α) k (f t)) volume := by
    rw [funext (translatedDensityMoment_def d (t + α) k (f t))]
    exact hp_prod.integral_prod_left
  have hbound := eLpNorm_density_le_of_translatedMoment hd hO_meas htα hk hM_pos
    (fun x _ ↦ (h.integrable_vel ht x).aestronglyMeasurable)
    (fun x _ v ↦ h.nonneg ht x v)
    (fun x _ v ↦ (le_abs_self _).trans (h.abs_le_initial_sup hM_inf ht x v))
    (fun x hx ↦ not_not.mp fun hnot ↦ hx (hN_sub hnot))
    (h.contDiff_density ht).continuous.aestronglyMeasurable.restrict
    hm_int.integrableOn
  simpa only [hrest, vlasovMacroscopicDensity_def, translatedMoment_def] using hbound

/-- **Lagrangian time differentiation of translated moments**
(`\label{thm:kt-illner-rein-virial}`(ii)): for $2 \le k \le n$ and $M_n(0) < \infty$,
$\frac{d}{dt}\big|_I M_k(t) = -k(t + \alpha)\iint \|x - (t + \alpha)v\|^{k - 2}
\langle x - (t + \alpha)v, E(t, x)\rangle f(t, x, v)\,dv\,dx$. -/
theorem hasDerivWithinAt_translatedMoment_of_init (h : IsClassicalVlasovPoissonOn d f I)
    {α k n t : ℝ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hM0 : Integrable (fun p : Ed(d) × Ed(d) ↦ ‖p.1 - α • p.2‖ ^ n * f 0 p.1 p.2) volume)
    (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ translatedMoment d (s + α) k (f s))
      (-k * (t + α) * ∫ p : Ed(d) × Ed(d), ‖p.1 - (t + α) • p.2‖ ^ (k - 2) *
        ⟪p.1 - (t + α) • p.2, vlasovSelfField d f t p.1⟫ * f t p.1 p.2) I t := by
  obtain ⟨K₀, hK₀I, htK₀, hK₀_comp, _, hK₀_nhds⟩ := exists_compact_convex_nhdsWithin h.convex ht
  obtain ⟨K, hKI, h0K, hK₀K, hK_comp, hK_conv⟩ :=
    exists_compact_convex_superset_zero h.zero_mem h.convex hK₀I hK₀_comp
  have htK : t ∈ K := hK₀K htK₀
  have hK_nhds : K ∈ 𝓝[I] t := mem_of_superset hK₀_nhds hK₀K
  obtain ⟨B_K, C_K, hBK_nn, hCK_nn, hE_bdd, hY_sub⟩ :=
    h.exists_norm_lagrangianY_sub_le α hKI h0K hK_comp hK_conv
  let F : ℝ → Ed(d) × Ed(d) → ℝ := fun s p ↦ ‖h.lagrangianY α p s‖ ^ k * f 0 p.1 p.2
  let F' : ℝ → Ed(d) × Ed(d) → ℝ := fun s p ↦
    (-k * (s + α) * ‖h.lagrangianY α p s‖ ^ (k - 2) *
      ⟪h.lagrangianY α p s, vlasovSelfField d f s (h.charX 0 p.1 p.2 s)⟫) * f 0 p.1 p.2
  let bound : Ed(d) × Ed(d) → ℝ := fun p ↦
    k * B_K * (2 * max 1 C_K) ^ (k - 1) * ((1 + ‖p.1 - α • p.2‖ ^ n) * f 0 p.1 p.2)
  have hbound_int : Integrable bound volume :=
    (h.integrable_one_add_moment_init hM0).const_mul _
  have hF_diff : ∀ s ∈ K, ∀ p, HasDerivWithinAt (fun r ↦ F r p) (F' s p) K s := by
    intro s hs p
    have hdY := (h.hasDerivWithinAt_lagrangianY α (hKI hs) p).mono hKI
    have hpow := HasFDerivAt.comp_hasDerivWithinAt s
      (hasFDerivAt_norm_rpow (h.lagrangianY α p s) (by linarith : 1 < k)) hdY
    refine (hpow.mul_const (f 0 p.1 p.2)).congr_deriv ?_
    dsimp only [F']
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_right]
    ring
  have hF'_bdd : ∀ s ∈ K, ∀ p, ‖F' s p‖ ≤ bound p := by
    intro s hs p
    set y := h.lagrangianY α p s
    have hf0_nn := h.init_nonneg p.1 p.2
    have hk_nn : 0 ≤ k := by linarith
    have hvec : ‖-(s + α) • vlasovSelfField d f s (h.charX 0 p.1 p.2 s)‖ ≤ B_K :=
      hE_bdd s hs _
    have hinner : |(-k * (s + α) * ‖y‖ ^ (k - 2) *
        ⟪y, vlasovSelfField d f s (h.charX 0 p.1 p.2 s)⟫)| ≤ k * B_K * ‖y‖ ^ (k - 1) := by
      have hid : -k * (s + α) * ‖y‖ ^ (k - 2) *
          ⟪y, vlasovSelfField d f s (h.charX 0 p.1 p.2 s)⟫ =
          k * ‖y‖ ^ (k - 2) * ⟪y, -(s + α) • vlasovSelfField d f s (h.charX 0 p.1 p.2 s)⟫ := by
        rw [inner_smul_right]; ring
      rw [hid, abs_mul, abs_mul, abs_of_nonneg hk_nn,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      calc k * ‖y‖ ^ (k - 2) * |⟪y, -(s + α) • vlasovSelfField d f s (h.charX 0 p.1 p.2 s)⟫|
          ≤ k * ‖y‖ ^ (k - 2) * (‖y‖ * B_K) :=
            mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hvec (norm_nonneg y))) (by positivity)
        _ = k * B_K * (‖y‖ ^ (k - 2) * ‖y‖) := by ring
        _ = k * B_K * ‖y‖ ^ (k - 1) := by rw [norm_rpow_sub_two_mul_norm hk y]
    have hy_pow : ‖y‖ ^ (k - 1) ≤ (2 * max 1 C_K) ^ (k - 1) * (1 + ‖p.1 - α • p.2‖ ^ n) :=
      rpow_le_const_mul_one_add_rpow (by linarith) (by linarith) hCK_nn (norm_nonneg y)
        (norm_nonneg _) (by
          calc ‖y‖ = ‖(p.1 - α • p.2) + (y - (p.1 - α • p.2))‖ := by abel_nf
            _ ≤ ‖p.1 - α • p.2‖ + ‖y - (p.1 - α • p.2)‖ := norm_add_le _ _
            _ ≤ ‖p.1 - α • p.2‖ + C_K := by linarith [hY_sub s hs p])
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0_nn]
    calc |(-k * (s + α) * ‖y‖ ^ (k - 2) * ⟪y, vlasovSelfField d f s (h.charX 0 p.1 p.2 s)⟫)| *
          f 0 p.1 p.2
        ≤ (k * B_K * ‖y‖ ^ (k - 1)) * f 0 p.1 p.2 :=
          mul_le_mul_of_nonneg_right hinner hf0_nn
      _ ≤ (k * B_K * ((2 * max 1 C_K) ^ (k - 1) * (1 + ‖p.1 - α • p.2‖ ^ n))) * f 0 p.1 p.2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_pow (by positivity)) hf0_nn
      _ = k * B_K * (2 * max 1 C_K) ^ (k - 1) * ((1 + ‖p.1 - α • p.2‖ ^ n) * f 0 p.1 p.2) := by
          ring
  have hF_meas : ∀ s ∈ K, AEStronglyMeasurable (F s) volume := fun s hs ↦
    (((continuous_norm.measurable.comp (h.measurable_lagrangianY α (hKI hs))).pow_const k).mul
      (h.continuous_slice h.zero_mem).measurable).aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    refine ((h.integrable_one_add_moment_init hM0).const_mul ((2 * max 1 C_K) ^ k)).mono'
      (hF_meas t htK) (ae_of_all _ fun p ↦ ?_)
    have hf0_nn := h.init_nonneg p.1 p.2
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) k) hf0_nn), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_le_const_mul_one_add_rpow (by linarith) hkn hCK_nn
      (norm_nonneg _) (norm_nonneg _) (by
        calc ‖h.lagrangianY α p t‖
            = ‖(p.1 - α • p.2) + (h.lagrangianY α p t - (p.1 - α • p.2))‖ := by abel_nf
          _ ≤ ‖p.1 - α • p.2‖ + ‖h.lagrangianY α p t - (p.1 - α • p.2)‖ := norm_add_le _ _
          _ ≤ ‖p.1 - α • p.2‖ + C_K := by linarith [hY_sub t htK p])) hf0_nn
  have hderiv_raw := hasDerivWithinAt_integral_of_dominated_nhdsWithin htK hK_conv hK_nhds
    hF_meas hF_int hF'_bdd hbound_int hF_diff
  have hcongr_M : EqOn (fun s ↦ translatedMoment d (s + α) k (f s)) (fun s ↦ ∫ p, F s p) K :=
    fun s hs ↦ (h.integrable_translatedMoment_of_init (by linarith) hkn hM0 (hKI hs)).2
  refine (hderiv_raw.congr_of_eventuallyEq (Eventually.mono hK_nhds hcongr_M)
    (hcongr_M htK)).congr_deriv ?_
  have hpush : (fun q : Ed(d) × Ed(d) ↦ (-k * (t + α)) * (‖q.1 - (t + α) • q.2‖ ^ (k - 2) *
        ⟪q.1 - (t + α) • q.2, vlasovSelfField d f t q.1⟫ * f t q.1 q.2)) =
      fun q ↦ F' t (h.charFlowEquiv ht h.zero_mem q) := by
    ext q; dsimp only [F']
    have hX : h.charX 0 (h.charFlowEquiv ht h.zero_mem q).1
        (h.charFlowEquiv ht h.zero_mem q).2 t = q.1 := by
      simp only [charFlowEquiv_apply, h.charX_comp ht h.zero_mem ht, h.charX_self ht]
    rw [h.lagrangianY_charFlowEquiv_symm α ht q, hX, charFlowEquiv_apply,
      ← h.eq_at_charFlow h.zero_mem ht q.1 q.2]; ring
  rw [← integral_const_mul, hpush]
  exact ((h.measurePreserving_charFlowEquiv ht h.zero_mem).integral_comp
    (h.charFlowEquiv ht h.zero_mem).measurableEmbedding (F' t)).symm

end IsClassicalVlasovPoissonOn

end PaperLib.Analysis.KineticTransport
