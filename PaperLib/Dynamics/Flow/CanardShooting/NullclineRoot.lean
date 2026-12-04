module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Dynamics.Flow.CanardShooting.NullclineJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Canard Nullcline Root and Slow-Fast Shooting Jet Expansion

This module establishes the full slow-fast canard shooting jet expansion at parabolic blow-up scale
$\lambda = r^2 L$, $\varepsilon = r^2$ for planar slow-fast systems in Krupa--Szmolyan normal form
$$
\dot{x} = -y h_1(x, y, \lambda, \varepsilon) + x^2 h_2(x, y, \lambda, \varepsilon)
  + \varepsilon h_3(x, y, \lambda, \varepsilon),
$$
$$
\dot{y} = \varepsilon \bigl(x h_4(x, y, \lambda, \varepsilon)
  - \lambda h_5(x, y, \lambda, \varepsilon) + y h_6(x, y, \lambda, \varepsilon)\bigr),
$$
with $h_i \in C^3(\Omega)$, $h_1(0) = h_2(0) = h_4(0) = h_5(0) = 1$, and $h_3(0) = 0$. Combining
the local $C^3$ nullcline root and $C^2$ surrogate jet from
`PaperLib.Dynamics.Flow.CanardShooting.NullclineJet` with segment mean-value divided-difference
estimates along $y = \varphi(x, (r^2 L, r^2)) - r^2(1/2 + v)$, we prove uniform continuity,
parameter-Lipschitz, weighted fiber-Lipschitz, quadratic-jet, and exact quotient identities, along
with canonical polynomial witnesses and hypothesis-sharpness counterexamples.

## Main declarations

* `Dynamics.exists_canardNullclineRoot_and_jet`: existence of the $C^3$ fast-nullcline root
  $\varphi$ with $|\varphi(x, (\lambda, \varepsilon))| \le C_0 (x^2 + |\varepsilon|)$ and the
  rescaled shooting defect $\Phi(x, v, L, r)$ satisfying parameter-Lipschitz, fiber-Lipschitz,
  and quadratic-jet bounds.
* `Dynamics.canardNullclineRoot_canonical_unique_and_jet`: exact polynomial evaluation on the
  canonical Krupa--Szmolyan normal form ($h_1 = h_2 = h_4 = h_5 = 1$, $h_3 = h_6 = 0$), forcing
  $\varphi(x, (\lambda, \varepsilon)) = x^2$ and $\Phi(x, 0, L, r) = 2 L r^2$.
* `Dynamics.not_exists_canardNullclineRoot_of_h1_zero`: sharpness of the transverse fold
  condition $h_1(0) = 1$, showing no local nullcline root exists near $0$ when $h_1 \equiv 0$,
  $h_2 \equiv 1$, $h_3 \equiv 0$.
* `Dynamics.not_canardJet_formula_of_h3_one`: sharpness of $h_3(0) = 0$ for the $r^2$-jet
  coefficient $(a_1 + 2 L + a_5) r^2$, showing $h_3 \equiv 1$ flips $+a_5 r^2$ to $-a_5 r^2$.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology

/-! ### Private norm, quotient, and divided-difference segment helpers -/

section Helpers

private lemma mem_closedBall_prod3 {δ x lam ε : ℝ}
    (hx : x ∈ Icc (-δ) δ) (hl : lam ∈ Icc (-δ) δ) (he : ε ∈ Icc (-δ) δ) :
    (x, (lam, ε)) ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr hx) (max_le (abs_le.mpr hl) (abs_le.mpr he))

private lemma mem_ball_prod3_of_lt {δ δ₀ x lam ε : ℝ} (hδ : δ < δ₀)
    (hx : x ∈ Icc (-δ) δ) (hl : lam ∈ Icc (-δ) δ) (he : ε ∈ Icc (-δ) δ) :
    (x, (lam, ε)) ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀ :=
  Metric.closedBall_subset_ball hδ (mem_closedBall_prod3 hx hl he)

private lemma norm_prod4_le_sum (x y lam ε : ℝ) :
    ‖((x, y), (lam, ε))‖ ≤ |x| + |y| + |lam| + |ε| := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le
    (max_le (by linarith [abs_nonneg y, abs_nonneg lam, abs_nonneg ε])
      (by linarith [abs_nonneg x, abs_nonneg lam, abs_nonneg ε]))
    (max_le (by linarith [abs_nonneg x, abs_nonneg y, abs_nonneg ε])
      (by linarith [abs_nonneg x, abs_nonneg y, abs_nonneg lam]))

private lemma norm_prod4_dy (x y₁ y₂ lam ε : ℝ) :
    ‖((x, y₁), (lam, ε)) - ((x, y₂), (lam, ε))‖ = |y₁ - y₂| := by
  simp [Prod.norm_def, Real.norm_eq_abs]

private lemma diffAt_of_cdOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} {n : WithTop ℕ∞} {x : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt hn

private lemma contDiffOn_fderiv_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (m : WithTop ℕ∞)
    {n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fderiv ℝ f) U :=
  fun x hx ↦ (((hf x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right hmn).contDiffWithinAt

private lemma contDiffOn_fderiv_apply_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}
    (m : WithTop ℕ∞) {n : WithTop ℕ∞} (v : E) (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun x ↦ fderiv ℝ f x v) U :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn
    (contDiffOn_fderiv_of_isOpen m hU hf hmn)

private lemma exists_lip_and_sup_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {n : WithTop ℕ∞} {r : ℝ} (hr : 0 < r)
    (hn : n ≠ 0) (hf : ContDiffOn ℝ n f (Metric.closedBall 0 r)) :
    ∃ L ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
      (∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
        ‖f x - f y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall (0 : E) r, ‖f x‖ ≤ B) := by
  obtain ⟨K, hK⟩ :=
    hf.exists_lipschitzOnWith hn (convex_closedBall 0 r) (isCompact_closedBall 0 r)
  have hlip : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    simpa [dist_eq_norm] using hK.dist_le_mul x hx y hy
  refine ⟨(K : ℝ), K.coe_nonneg, ‖f 0‖ + (K : ℝ) * r, by positivity, hlip, fun x hx ↦ ?_⟩
  have h0 : (0 : E) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  have hl := hlip x hx 0 h0
  rw [sub_zero] at hl
  have hnx : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have htri := norm_sub_norm_le (f x) (f 0)
  have hKr : (K : ℝ) * ‖x‖ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hnx K.coe_nonneg
  linarith

private lemma abs_quot_sub_quot_le {Q₁ Q₂ D₁ D₂ c₁ c₂ u₂ dQ bQ dD : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD₁ : c₁ ≤ D₁) (hD₂ : c₂ ≤ D₂) (hD₂_u : D₂ ≤ u₂)
    (hdQ : |Q₁ - Q₂| ≤ dQ) (hQ₂ : |Q₂| ≤ bQ) (hdD : |D₁ - D₂| ≤ dD)
    (hdQ_nn : 0 ≤ dQ) (hbQ_nn : 0 ≤ bQ) :
    |Q₁ / D₁ - Q₂ / D₂| ≤ (dQ * u₂ + bQ * dD) / (c₁ * c₂) := by
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le hc₁ hD₁
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le hc₂ hD₂
  have hDD_ge : c₁ * c₂ ≤ D₁ * D₂ := mul_le_mul hD₁ hD₂ hc₂.le hD₁_pos.le
  have hcc_pos : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  have hDD_pos : 0 < D₁ * D₂ := lt_of_lt_of_le hcc_pos hDD_ge
  have hrew : Q₁ / D₁ - Q₂ / D₂ = ((Q₁ - Q₂) * D₂ + Q₂ * (D₂ - D₁)) / (D₁ * D₂) := by
    field_simp [ne_of_gt hD₁_pos, ne_of_gt hD₂_pos]
    ring
  have hnum : |(Q₁ - Q₂) * D₂ + Q₂ * (D₂ - D₁)| ≤ dQ * u₂ + bQ * dD := by
    have htri := abs_add_le ((Q₁ - Q₂) * D₂) (Q₂ * (D₂ - D₁))
    rw [abs_mul, abs_mul, abs_of_pos hD₂_pos, abs_sub_comm D₂ D₁] at htri
    have ht1 : |Q₁ - Q₂| * D₂ ≤ dQ * u₂ := mul_le_mul hdQ hD₂_u hD₂_pos.le hdQ_nn
    have ht2 : |Q₂| * |D₁ - D₂| ≤ bQ * dD := mul_le_mul hQ₂ hdD (abs_nonneg _) hbQ_nn
    linarith
  rw [hrew, abs_div, abs_of_pos hDD_pos]
  exact (div_le_div_of_nonneg_right hnum hDD_pos.le).trans
    (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hnum) hcc_pos hDD_ge)


private noncomputable def nullclineField
    (h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  -p.1.2 * h₁ p + p.1.1 ^ 2 * h₂ p + p.2.2 * h₃ p

private noncomputable def slowNumerator
    (h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.1.1 * h₄ p - p.2.1 * h₅ p + p.1.2 * h₆ p

private noncomputable def nullclineGy
    (h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  -fderiv ℝ (nullclineField h₁ h₂ h₃) p ((0, 1), (0, 0))

private noncomputable def shootingPhi
    (h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (φ : ℝ × (ℝ × ℝ) → ℝ)
    (x v L r : ℝ) : ℝ :=
  let lam := r ^ 2 * L
  let ε := r ^ 2
  let y := φ (x, (lam, ε)) - ε * (1 / 2 + v)
  deriv (fun s ↦ φ (s, (lam, ε))) x -
    (ε * slowNumerator h₄ h₅ h₆ ((x, y), (lam, ε))) /
      nullclineField h₁ h₂ h₃ ((x, y), (lam, ε)) - 4 * x * v

private lemma contDiffOn_nullclineField
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω) :
    ContDiffOn ℝ 3 (nullclineField h₁ h₂ h₃) Ω := by
  have hpx : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) Ω :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hpy : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) Ω :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hpe : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) Ω :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  exact ((hpy.neg.mul hh₁).add ((hpx.pow 2).mul hh₂)).add (hpe.mul hh₃)

private lemma contDiffOn_slowNumerator
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hh₄ : ContDiffOn ℝ 3 h₄ Ω) (hh₅ : ContDiffOn ℝ 3 h₅ Ω) (hh₆ : ContDiffOn ℝ 3 h₆ Ω) :
    ContDiffOn ℝ 3 (slowNumerator h₄ h₅ h₆) Ω := by
  have hpx : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) Ω :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hpy : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) Ω :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hpl : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) Ω :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  exact ((hpx.mul hh₄).sub (hpl.mul hh₅)).add (hpy.mul hh₆)

private lemma hasDerivAt_G_seg
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {φ : ℝ × (ℝ × ℝ) → ℝ} {ρΩ δ δ₀ x lam ε s : ℝ}
    (hΩ : IsOpen Ω) (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hδ : δ < δ₀)
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - t * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hx : x ∈ Icc (-δ) δ) (hl : lam ∈ Icc (-δ) δ) (he : ε ∈ Icc (-δ) δ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * t), (lam, ε)))
      (ε * nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε))) s := by
  have hq_b := mem_ball_prod3_of_lt hδ hx hl he
  have hcb := hφ_in (x, (lam, ε)) hq_b s hs
  rw [show s * (x, (lam, ε)).2.2 = ε * s from mul_comm (s) (ε)] at hcb
  have hdG := diffAt_of_cdOn hΩ (contDiffOn_nullclineField hh₁ hh₂ hh₃) (by norm_num) (hρΩ_sub hcb)
  have hm : HasDerivAt (fun t : ℝ ↦ ε * t) ε s := by simpa using (hasDerivAt_id s).const_mul ε
  have hy_d : HasDerivAt (fun t : ℝ ↦ φ (x, (lam, ε)) - ε * t) (-ε) s := by
    simpa using ((hasDerivAt_const s (φ (x, (lam, ε)))).fun_sub hm)
  have hpath := ((hasDerivAt_const s x).prodMk hy_d).prodMk (hasDerivAt_const s (lam, ε))
  have hc := hdG.hasFDerivAt.comp_hasDerivAt s hpath
  have hsp : (((0 : ℝ), -ε), (0 : ℝ × ℝ)) =
      (-ε) • (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by simp [Prod.ext_iff]
  refine hc.congr_deriv ?_
  rw [hsp, map_smul, smul_eq_mul]
  simp [nullclineGy]

private lemma div_G_seg_approx
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))} {h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {φ : ℝ × (ℝ × ℝ) → ℝ} {ρΩ δ δ₀ x lam ε : ℝ} (w c B : ℝ)
    (hΩ : IsOpen Ω) (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hδ : δ < δ₀)
    (hφ_G0 : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, nullclineField h₁ h₂ h₃ ((q.1, φ q), q.2) = 0)
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - t * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hx : x ∈ Icc (-δ) δ) (hl : lam ∈ Icc (-δ) δ) (he : ε ∈ Icc (-δ) δ)
    (hε_pos : 0 < ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hB : ∀ s ∈ Icc (0 : ℝ) w,
      |nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) - c| ≤ B) :
    |nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε - w * c| ≤ w * B := by
  let γ : ℝ → ℝ :=
    fun s ↦ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) - s * (ε * c)
  have hγ_d : ∀ s ∈ Icc (0 : ℝ) w, HasDerivWithinAt γ
      (ε * (nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) - c)) (Icc 0 w) s := by
    intro s hs
    have hd1 := hasDerivAt_G_seg hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ hφ_in hx hl he ⟨hs.1, hs.2.trans hw1⟩
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * (ε * c)) (ε * c) s := by
      simpa using (hasDerivAt_id s).mul_const (ε * c)
    exact ((hd1.fun_sub hd2).congr_deriv (by ring)).hasDerivWithinAt
  have hγ_b : ∀ s ∈ Ico (0 : ℝ) w,
      ‖ε * (nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) - c)‖ ≤ ε * B := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    exact mul_le_mul_of_nonneg_left (hB s ⟨hs.1, le_of_lt hs.2⟩) hε_pos.le
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hγ_d hγ_b w ⟨hw0, le_rfl⟩
  have hγ0 : γ 0 = 0 := by
    simp [γ, hφ_G0 (x, (lam, ε)) (mem_ball_prod3_of_lt hδ hx hl he)]
  rw [hγ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  have hrew : nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε - w * c =
      γ w / ε := by
    dsimp only [γ]
    field_simp [ne_of_gt hε_pos]
  rw [hrew, abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
  nlinarith

private noncomputable def surrogateH0R (h₁ h₂ h₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (φ : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * nullclineGy h₁ h₂ h₃ ((q.1, φ q), q.2)

private noncomputable def surrogateQhalfR (h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (φ : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  slowNumerator h₄ h₅ h₆ ((q.1, φ q - q.2.2 / 2), q.2)

private noncomputable def surrogateDefectR (h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (φ : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ φ q (1, (0, 0)) - surrogateQhalfR h₄ h₅ h₆ φ q / surrogateH0R h₁ h₂ h₃ φ q

private lemma shootingPhi_param_lip
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {φ : ℝ × (ℝ × ℝ) → ℝ}
    {ρΩ δ₀ δ L_φ L_φx L_Qraw L_Gy B_Q M C_M r : ℝ}
    (hΩ : IsOpen Ω) (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀) (hr_pos : 0 < r)
    (hLφ_nn : 0 ≤ L_φ) (hLQraw_nn : 0 ≤ L_Qraw) (hLGy_nn : 0 ≤ L_Gy) (hBQ_nn : 0 ≤ B_Q)
    (hCM_ge : L_φx + (256 / 9 : ℝ) *
      (L_Qraw * (L_φ + 1) * (15 / 16 : ℝ) + B_Q * (2 * δ) * (L_Gy * (L_φ + 1))) ≤ C_M)
    (hr2_cc : r ^ 2 ∈ Icc (-δ) δ)
    (hlam_cc : ∀ L ∈ Icc (-M) M, r ^ 2 * L ∈ Icc (-δ) δ)
    (hφ_G0 : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, nullclineField h₁ h₂ h₃ ((q.1, φ q), q.2) = 0)
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hseg_cb : ∀ {x lam ε s : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      s ∈ Icc (0 : ℝ) 1 →
      ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hφ_x_eq : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
      deriv (fun s ↦ φ (s, q.2)) q.1 = fderiv ℝ φ q (1, (0, 0)))
    (hLip_φ : ∀ p ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ,
      ∀ q ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ, ‖φ p - φ q‖ ≤ L_φ * ‖p - q‖)
    (hLip_φx : ∀ p ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ,
      ∀ q ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ,
      ‖fderiv ℝ φ p (1, (0, 0)) - fderiv ℝ φ q (1, (0, 0))‖ ≤ L_φx * ‖p - q‖)
    (hLip_Qraw : ∀ p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ∀ q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ‖slowNumerator h₄ h₅ h₆ p - slowNumerator h₄ h₅ h₆ q‖ ≤ L_Qraw * ‖p - q‖)
    (hLip_Gy : ∀ p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ∀ q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ‖nullclineGy h₁ h₂ h₃ p - nullclineGy h₁ h₂ h₃ q‖ ≤ L_Gy * ‖p - q‖)
    (hD_bounds : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → w ∈ Icc (1 / 4 : ℝ) (3 / 4) →
      (3 / 4 : ℝ) * w ≤ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ∧
      nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ≤ (5 / 4 : ℝ) * w)
    (hBQ_bound : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → |lam| ≤ M * ε → w ∈ Icc (0 : ℝ) 1 →
      |slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε))| ≤ B_Q * (|x| + ε)) :
    ∀ x ∈ Icc (-δ) δ, ∀ v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      ∀ L₁ ∈ Icc (-M) M, ∀ L₂ ∈ Icc (-M) M,
        |shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x v L₁ r -
          shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x v L₂ r| ≤ C_M * r ^ 2 * |L₁ - L₂| := by
  intro x hx v hv L₁ hL₁ L₂ hL₂
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  set lam₁ : ℝ := r ^ 2 * L₁ with hlam₁_def
  set lam₂ : ℝ := r ^ 2 * L₂ with hlam₂_def
  set w : ℝ := 1 / 2 + v with hw_def
  let φ_x : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ φ q (1, (0, 0))
  have hl₁ := hlam_cc L₁ hL₁
  have hl₂ := hlam_cc L₂ hL₂
  have hw : w ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hv.1, hw_def], by linarith [hv.2, hw_def]⟩
  have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1, hw_def], by linarith [hv.2, hw_def]⟩
  have hq₁_cb := mem_closedBall_prod3 hx hl₁ hr2_cc
  have hq₂_cb := mem_closedBall_prod3 hx hl₂ hr2_cc
  have hq₁_b := mem_ball_prod3_of_lt hδ_lt hx hl₁ hr2_cc
  have hq₂_b := mem_ball_prod3_of_lt hδ_lt hx hl₂ hr2_cc
  have hnq : ‖(x, (lam₁, r ^ 2)) - (x, (lam₂, r ^ 2))‖ = |lam₁ - lam₂| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hφ_d : |φ (x, (lam₁, r ^ 2)) - φ (x, (lam₂, r ^ 2))| ≤ L_φ * |lam₁ - lam₂| := by
    simpa [Real.norm_eq_abs, hnq] using hLip_φ _ hq₁_cb _ hq₂_cb
  have hφx_d : |φ_x (x, (lam₁, r ^ 2)) - φ_x (x, (lam₂, r ^ 2))| ≤ L_φx * |lam₁ - lam₂| := by
    simpa [Real.norm_eq_abs, hnq] using hLip_φx _ hq₁_cb _ hq₂_cb
  have hnp_s : ∀ s : ℝ, ‖((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * s), (lam₁, r ^ 2)) -
      ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * s), (lam₂, r ^ 2))‖ ≤ (L_φ + 1) * |lam₁ - lam₂| := by
    intro s
    have hy_s : (φ (x, (lam₁, r ^ 2)) - r ^ 2 * s) - (φ (x, (lam₂, r ^ 2)) - r ^ 2 * s) =
        φ (x, (lam₁, r ^ 2)) - φ (x, (lam₂, r ^ 2)) := by ring
    have hn : ‖((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * s), (lam₁, r ^ 2)) -
        ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * s), (lam₂, r ^ 2))‖ =
        max |φ (x, (lam₁, r ^ 2)) - φ (x, (lam₂, r ^ 2))| |lam₁ - lam₂| := by
      simp [Prod.norm_def, Real.norm_eq_abs, hy_s]
    rw [hn]
    exact max_le
      (hφ_d.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith))
  set Q₁ := slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * w), (lam₁, r ^ 2))
  set Q₂ := slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * w), (lam₂, r ^ 2))
  set D₁ := nullclineField h₁ h₂ h₃ ((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * w), (lam₁, r ^ 2)) / r ^ 2
  set D₂ := nullclineField h₁ h₂ h₃ ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * w), (lam₂, r ^ 2)) / r ^ 2
  have hp₁_cb := hseg_cb hx hl₁ hr2_cc hw01
  have hp₂_cb := hseg_cb hx hl₂ hr2_cc hw01
  have hQ_d : |Q₁ - Q₂| ≤ L_Qraw * (L_φ + 1) * |lam₁ - lam₂| := by
    have hl := hLip_Qraw _ hp₁_cb _ hp₂_cb
    rw [Real.norm_eq_abs] at hl
    linarith [hl.trans (mul_le_mul_of_nonneg_left (hnp_s w) hLQraw_nn)]
  have hD_d : |D₁ - D₂| ≤ L_Gy * (L_φ + 1) * |lam₁ - lam₂| := by
    let γ : ℝ → ℝ :=
      fun s ↦ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * s), (lam₁, r ^ 2)) -
        nullclineField h₁ h₂ h₃ ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * s), (lam₂, r ^ 2))
    have hγ_d : ∀ s ∈ Icc (0 : ℝ) w, HasDerivWithinAt γ
        (r ^ 2 * (nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * s), (lam₁, r ^ 2)) -
          nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * s), (lam₂, r ^ 2))))
        (Icc 0 w) s :=
      fun s hs ↦
        (((hasDerivAt_G_seg (s := s) hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hφ_in hx hl₁ hr2_cc
            ⟨hs.1, hs.2.trans hw01.2⟩).fun_sub
          (hasDerivAt_G_seg (s := s) hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hφ_in hx hl₂ hr2_cc
            ⟨hs.1, hs.2.trans hw01.2⟩)).congr_deriv (by ring)).hasDerivWithinAt
    have hγ_b : ∀ s ∈ Ico (0 : ℝ) w,
        ‖r ^ 2 * (nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * s), (lam₁, r ^ 2)) -
          nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * s), (lam₂, r ^ 2)))‖ ≤
          r ^ 2 * (L_Gy * (L_φ + 1) * |lam₁ - lam₂|) := by
      intro s hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, (le_of_lt hs.2).trans hw01.2⟩
      have hl := hLip_Gy _ (hseg_cb hx hl₁ hr2_cc hs01) _ (hseg_cb hx hl₂ hr2_cc hs01)
      rw [Real.norm_eq_abs] at hl
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr2_pos]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hl.trans (mul_le_mul_of_nonneg_left (hnp_s s) hLGy_nn)]) hr2_pos.le
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hγ_d hγ_b w ⟨hw01.1, le_rfl⟩
    have hγ0 : γ 0 = 0 := by
      have hg₁ := hφ_G0 (x, (lam₁, r ^ 2)) hq₁_b
      have hg₂ := hφ_G0 (x, (lam₂, r ^ 2)) hq₂_b
      dsimp only at hg₁ hg₂
      dsimp only [γ]
      rw [mul_zero, sub_zero, sub_zero, hg₁, hg₂, sub_self]
    rw [hγ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    rw [show D₁ - D₂ = γ w / r ^ 2 by ring, abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos]
    have hB_nn : 0 ≤ L_Gy * (L_φ + 1) * |lam₁ - lam₂| := by positivity
    calc
      |γ w| ≤ r ^ 2 * (L_Gy * (L_φ + 1) * |lam₁ - lam₂|) * w := hmvt
      _ ≤ r ^ 2 * (L_Gy * (L_φ + 1) * |lam₁ - lam₂|) * 1 :=
        mul_le_mul_of_nonneg_left hw01.2 (mul_nonneg hr2_pos.le hB_nn)
      _ = L_Gy * (L_φ + 1) * |lam₁ - lam₂| * r ^ 2 := by ring
  have hD₁_ge : (3 / 16 : ℝ) ≤ D₁ := by
    linarith [hw.1, (hD_bounds (w := w) hx hl₁ hr2_cc hr2_pos hw).1]
  have hD₂_b := hD_bounds (w := w) hx hl₂ hr2_cc hr2_pos hw
  have hD₂_ge : (3 / 16 : ℝ) ≤ D₂ := by linarith [hw.1, hD₂_b.1]
  have hQ₂_le : |Q₂| ≤ B_Q * (2 * δ) := by
    have hlam₂_M : |lam₂| ≤ M * r ^ 2 := by
      rw [hlam₂_def, abs_mul, abs_of_pos hr2_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hL₂) hr2_pos.le
    have hb := hBQ_bound (w := w) hx hl₂ hr2_cc hr2_pos hlam₂_M hw01
    have hxe : |x| + r ^ 2 ≤ 2 * δ := by linarith [abs_le.mpr hx, hr2_cc.2]
    exact hb.trans (mul_le_mul_of_nonneg_left hxe hBQ_nn)
  have hqd := abs_quot_sub_quot_le (by norm_num) (by norm_num) hD₁_ge hD₂_ge
    (by linarith [hw.2, hD₂_b.2] : D₂ ≤ 15 / 16) hQ_d hQ₂_le hD_d
    (by positivity) (by positivity)
  have hF₁_ne₁ : nullclineField h₁ h₂ h₃
      ((x, φ (x, (lam₁, r ^ 2)) - r ^ 2 * w), (lam₁, r ^ 2)) ≠ 0 := by
    have h := hD₁_ge
    rw [le_div_iff₀ hr2_pos] at h
    exact ne_of_gt (lt_of_lt_of_le (by positivity) h)
  have hF₁_ne₂ : nullclineField h₁ h₂ h₃
      ((x, φ (x, (lam₂, r ^ 2)) - r ^ 2 * w), (lam₂, r ^ 2)) ≠ 0 := by
    have h := hD₂_ge
    rw [le_div_iff₀ hr2_pos] at h
    exact ne_of_gt (lt_of_lt_of_le (by positivity) h)
  have hΦ_eq : shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x v L₁ r -
      shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x v L₂ r =
      (φ_x (x, (lam₁, r ^ 2)) - φ_x (x, (lam₂, r ^ 2))) - (Q₁ / D₁ - Q₂ / D₂) := by
    dsimp only [shootingPhi]
    rw [← hlam₁_def, ← hlam₂_def, ← hw_def,
      hφ_x_eq (x, (lam₁, r ^ 2)) hq₁_b, hφ_x_eq (x, (lam₂, r ^ 2)) hq₂_b]
    change (φ_x (x, (lam₁, r ^ 2)) - r ^ 2 * Q₁ / _ - 4 * x * v) -
      (φ_x (x, (lam₂, r ^ 2)) - r ^ 2 * Q₂ / _ - 4 * x * v) = _
    dsimp only [D₁, D₂]
    field_simp [ne_of_gt hr_pos, hF₁_ne₁, hF₁_ne₂]
    ring
  have hlam_sub : |lam₁ - lam₂| = r ^ 2 * |L₁ - L₂| := by
    rw [hlam₁_def, hlam₂_def, ← mul_sub, abs_mul, abs_of_pos hr2_pos]
  rw [hΦ_eq]
  rw [hlam_sub] at hφx_d hqd
  have hsum := (abs_sub _ _).trans (add_le_add hφx_d hqd)
  calc
    |(φ_x (x, (lam₁, r ^ 2)) - φ_x (x, (lam₂, r ^ 2))) - (Q₁ / D₁ - Q₂ / D₂)| ≤
        L_φx * (r ^ 2 * |L₁ - L₂|) +
          (L_Qraw * (L_φ + 1) * (r ^ 2 * |L₁ - L₂|) * (15 / 16) +
            B_Q * (2 * δ) * (L_Gy * (L_φ + 1) * (r ^ 2 * |L₁ - L₂|))) /
            (3 / 16 * (3 / 16)) := hsum
    _ = (L_φx + (256 / 9 : ℝ) *
          (L_Qraw * (L_φ + 1) * (15 / 16 : ℝ) + B_Q * (2 * δ) * (L_Gy * (L_φ + 1)))) *
          r ^ 2 * |L₁ - L₂| := by ring
    _ ≤ C_M * r ^ 2 * |L₁ - L₂| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM_ge hr2_pos.le) (abs_nonneg _)

private lemma shootingPhi_zero_jet
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {φ : ℝ × (ℝ × ℝ) → ℝ}
    {ρΩ δ₀ δ C_j1 C_j2 B_Q L_Gy M r a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hΩ : IsOpen Ω) (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hδ_lt : δ < δ₀) (hr_pos : 0 < r) (hM : 1 ≤ M)
    (hCj1_nn : 0 ≤ C_j1) (hCj2_nn : 0 ≤ C_j2) (hBQ_nn : 0 ≤ B_Q) (hLGy_nn : 0 ≤ L_Gy)
    (hr2_cc : r ^ 2 ∈ Icc (-δ) δ)
    (hlam_cc : ∀ L ∈ Icc (-M) M, r ^ 2 * L ∈ Icc (-δ) δ)
    (hφ_G0 : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, nullclineField h₁ h₂ h₃ ((q.1, φ q), q.2) = 0)
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hseg_cb : ∀ {x lam ε s : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      s ∈ Icc (0 : ℝ) 1 →
      ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hH₀_ge : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, 3 / 8 ≤ surrogateH0R h₁ h₂ h₃ φ q)
    (hφ_x_eq : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
      deriv (fun s ↦ φ (s, q.2)) q.1 = fderiv ℝ φ q (1, (0, 0)))
    (hLip_Gy : ∀ p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ∀ q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ‖nullclineGy h₁ h₂ h₃ p - nullclineGy h₁ h₂ h₃ q‖ ≤ L_Gy * ‖p - q‖)
    (hD_bounds : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → w ∈ Icc (1 / 4 : ℝ) (3 / 4) →
      (3 / 4 : ℝ) * w ≤ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ∧
      nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ≤ (5 / 4 : ℝ) * w)
    (hBQ_bound : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → |lam| ≤ M * ε → w ∈ Icc (0 : ℝ) 1 →
      |slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε))| ≤ B_Q * (|x| + ε))
    (hJet1_ft : ∀ x ∈ Icc (-δ) δ,
      |surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) -
        (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2| ≤ C_j1 * |x| ^ 3)
    (hPiece2 : ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      |surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, ε)) -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) - (2 * lam + (a₁ + a₅) * ε)| ≤
        C_j2 * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2)) :
    ∀ x ∈ Icc (-δ) δ, ∀ L ∈ Icc (-M) M,
      |shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
        ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 + (a₁ + 2 * L + a₅) * r ^ 2)| ≤
        (C_j1 + C_j2 * (M + 1 + M ^ 2 + 1) + (64 / 9 : ℝ) * B_Q * L_Gy) *
          (|x| ^ 3 + r ^ 2 * |x| + r ^ 4) := by
  intro x hx L hL
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  set lam : ℝ := r ^ 2 * L with hlam_def
  have hl := hlam_cc L hL
  have hq_b := mem_ball_prod3_of_lt hδ_lt hx hl hr2_cc
  set D₀ := nullclineField h₁ h₂ h₃
    ((x, φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2)), (lam, r ^ 2)) / r ^ 2 with hD₀_def
  have hD₀_ge : (3 / 8 : ℝ) ≤ D₀ := by
    linarith [(hD_bounds (w := 1 / 2) hx hl hr2_cc hr2_pos ⟨by norm_num, by norm_num⟩).1]
  have hH₀_ge_q := hH₀_ge (x, (lam, r ^ 2)) hq_b
  have hD₀_H₀ : |D₀ - surrogateH0R h₁ h₂ h₃ φ (x, (lam, r ^ 2))| ≤ L_Gy * r ^ 2 := by
    have hb := div_G_seg_approx (1 / 2)
      (nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, r ^ 2))), (lam, r ^ 2)))
      (L_Gy * r ^ 2) hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hφ_G0 hφ_in hx hl hr2_cc hr2_pos
      (by norm_num) (by norm_num) fun s hs ↦ by
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
        have hps := hseg_cb hx hl hr2_cc hs01
        have hp0 := hseg_cb hx hl hr2_cc (s := 0) ⟨le_rfl, zero_le_one⟩
        rw [mul_zero, sub_zero] at hp0
        have hlip := hLip_Gy _ hps _ hp0
        have hn : ‖((x, φ (x, (lam, r ^ 2)) - r ^ 2 * s), (lam, r ^ 2)) -
            ((x, φ (x, (lam, r ^ 2))), (lam, r ^ 2))‖ = r ^ 2 * s := by
          rw [norm_prod4_dy, sub_sub_cancel_left, abs_neg, abs_mul,
            abs_of_pos hr2_pos, abs_of_nonneg hs.1]
        rw [Real.norm_eq_abs, hn] at hlip
        exact hlip.trans (by
          rw [← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg hLGy_nn hr2_pos.le) hs01.2)
    rw [← hD₀_def] at hb
    change |D₀ - surrogateH0R h₁ h₂ h₃ φ (x, (lam, r ^ 2))| ≤ (1 / 2 : ℝ) * (L_Gy * r ^ 2) at hb
    exact hb.trans (by linarith [mul_nonneg hLGy_nn hr2_pos.le])
  have hlam_M : |lam| ≤ M * r ^ 2 := by
    rw [hlam_def, abs_mul, abs_of_pos hr2_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hL) hr2_pos.le
  have hQ_le : |surrogateQhalfR h₄ h₅ h₆ φ (x, (lam, r ^ 2))| ≤ B_Q * (|x| + r ^ 2) := by
    have hb := hBQ_bound (w := 1 / 2) hx hl hr2_cc hr2_pos hlam_M ⟨by norm_num, by norm_num⟩
    dsimp only [surrogateQhalfR]
    rwa [show φ (x, (lam, r ^ 2)) - r ^ 2 / 2 = φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2) by ring]
  have hqd := abs_quot_sub_quot_le (by norm_num) (by norm_num) hD₀_ge hH₀_ge_q le_rfl
    (by rw [sub_self, abs_zero] :
      |surrogateQhalfR h₄ h₅ h₆ φ (x, (lam, r ^ 2)) -
        surrogateQhalfR h₄ h₅ h₆ φ (x, (lam, r ^ 2))| ≤ 0)
    hQ_le hD₀_H₀ le_rfl (by positivity)
  have hF₁_ne : nullclineField h₁ h₂ h₃
      ((x, φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2)), (lam, r ^ 2)) ≠ 0 := by
    have h := hD₀_ge
    rw [hD₀_def, le_div_iff₀ hr2_pos] at h
    exact ne_of_gt (lt_of_lt_of_le (by positivity) h)
  have hΦ_ft : |shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
      surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2))| ≤
      (64 / 9 : ℝ) * B_Q * L_Gy * (r ^ 2 * |x| + r ^ 4) := by
    have hQh_eq :
        slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2)), (lam, r ^ 2)) =
        surrogateQhalfR h₄ h₅ h₆ φ (x, (lam, r ^ 2)) := by
      dsimp only [surrogateQhalfR]
      rw [show φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2) = φ (x, (lam, r ^ 2)) - r ^ 2 / 2 by ring]
    have hdeq : shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2)) =
        -(surrogateQhalfR h₄ h₅ h₆ φ (x, (lam, r ^ 2)) / D₀ -
          surrogateQhalfR h₄ h₅ h₆ φ (x, (lam, r ^ 2)) /
            surrogateH0R h₁ h₂ h₃ φ (x, (lam, r ^ 2))) := by
      dsimp only [shootingPhi, surrogateDefectR]
      rw [← hlam_def, add_zero, hφ_x_eq (x, (lam, r ^ 2)) hq_b, hQh_eq, mul_zero, sub_zero, hD₀_def]
      field_simp [ne_of_gt hr_pos, hF₁_ne,
        (by linarith : surrogateH0R h₁ h₂ h₃ φ (x, (lam, r ^ 2)) ≠ 0)]
      ring
    rw [hdeq, abs_neg]
    exact hqd.trans_eq (by ring)
  have hj1 := hJet1_ft x hx
  have hj2 := hPiece2 x hx lam hl (r ^ 2) hr2_cc
  have hlin_lam : 2 * lam + (a₁ + a₅) * r ^ 2 = (a₁ + 2 * L + a₅) * r ^ 2 := by
    rw [hlam_def]
    ring
  rw [hlin_lam] at hj2
  have hlam_sq : lam ^ 2 ≤ M ^ 2 * r ^ 4 := by
    rw [← sq_abs]
    have hm := mul_le_mul hlam_M hlam_M (abs_nonneg _) (by positivity : 0 ≤ M * r ^ 2)
    linarith [show (M * r ^ 2) * (M * r ^ 2) = M ^ 2 * r ^ 4 by ring, sq_abs lam]
  have hrem2 : (|lam| + |r ^ 2|) * |x| + lam ^ 2 + (r ^ 2) ^ 2 ≤
      (M + 1 + M ^ 2 + 1) * (r ^ 2 * |x| + r ^ 4) := by
    rw [abs_of_pos hr2_pos]
    have h1 : (|lam| + r ^ 2) * |x| ≤ (M + 1) * (r ^ 2 * |x|) := by
      have hl1 : |lam| + r ^ 2 ≤ (M + 1) * r ^ 2 := by linarith [hlam_M]
      exact (mul_le_mul_of_nonneg_right hl1 (abs_nonneg x)).trans_eq (by ring)
    have h2 : lam ^ 2 + (r ^ 2) ^ 2 ≤ (M ^ 2 + 1) * r ^ 4 := by linarith [hlam_sq]
    have h3 : (M + 1) * (r ^ 2 * |x|) + (M ^ 2 + 1) * r ^ 4 ≤
        (M + 1 + M ^ 2 + 1) * (r ^ 2 * |x| + r ^ 4) := by
      have hx_nn : 0 ≤ r ^ 2 * |x| := by positivity
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      have hM2_nn : 0 ≤ M ^ 2 + 1 := by positivity
      have hM1_nn : 0 ≤ M + 1 := by positivity
      linarith [mul_nonneg hM2_nn hx_nn, mul_nonneg hM1_nn hr4_nn]
    linarith
  have hj2' := hj2.trans (mul_le_mul_of_nonneg_left hrem2 hCj2_nn)
  rw [show shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
      ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 + (a₁ + 2 * L + a₅) * r ^ 2) =
      (shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2))) +
      (surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2)) -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) - (a₁ + 2 * L + a₅) * r ^ 2) +
      (surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) -
        (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2) by ring]
  have htri1 := abs_add_le
    ((shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2))) +
      (surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2)) -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) - (a₁ + 2 * L + a₅) * r ^ 2))
    (surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) -
      (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2)
  have htri2 := abs_add_le
    (shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r -
      surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2)))
    (surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, r ^ 2)) -
      surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) - (a₁ + 2 * L + a₅) * r ^ 2)
  have hx3_nn : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  have hrx_nn : 0 ≤ r ^ 2 * |x| + r ^ 4 := by positivity
  have hBQL_nn : 0 ≤ (64 / 9 : ℝ) * B_Q * L_Gy := by positivity
  have hCj2M_nn : 0 ≤ C_j2 * (M + 1 + M ^ 2 + 1) := by positivity
  linarith [mul_nonneg hCj1_nn hrx_nn, mul_nonneg (add_nonneg hCj2M_nn hBQL_nn) hx3_nn]

private lemma shootingPhi_fiber_lip_ord
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {φ : ℝ × (ℝ × ℝ) → ℝ}
    {ρΩ δ₀ δ M_Qy B_Q L_Gy L_Qraw C_φx L_φx C_5 M C_M r : ℝ}
    (hΩ : IsOpen Ω) (hρΩ_sub : Metric.closedBall 0 ρΩ ⊆ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hQraw_cd : ContDiffOn ℝ 3 (slowNumerator h₄ h₅ h₆) Ω)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀) (hr_pos : 0 < r) (hr_lt1 : r < 1) (hM : 1 ≤ M)
    (hMQy_nn : 0 ≤ M_Qy) (hBQ_nn : 0 ≤ B_Q) (hLGy_nn : 0 ≤ L_Gy)
    (hLQraw_nn : 0 ≤ L_Qraw) (hCφx_nn : 0 ≤ C_φx) (hLφx_nn : 0 ≤ L_φx)
    (hCM_ge : (16 / 3 : ℝ) * M_Qy + (1024 / 9 : ℝ) * B_Q * L_Gy * (δ + 1) +
      (1024 / 9 : ℝ) * (L_Qraw + 2 * B_Q) + 2 * (C_φx + L_φx * M + C_5) ≤ C_M)
    (hr2_cc : r ^ 2 ∈ Icc (-δ) δ)
    (hlam_cc : ∀ L ∈ Icc (-M) M, r ^ 2 * L ∈ Icc (-δ) δ)
    (hφ_G0 : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, nullclineField h₁ h₂ h₃ ((q.1, φ q), q.2) = 0)
    (hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hseg_cb : ∀ {x lam ε s : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      s ∈ Icc (0 : ℝ) 1 →
      ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ)
    (hGy_seg : ∀ {x lam ε s : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      s ∈ Icc (0 : ℝ) 1 →
      3 / 4 ≤ nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ∧
      nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ≤ 5 / 4)
    (hφ_x_eq : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
      deriv (fun s ↦ φ (s, q.2)) q.1 = fderiv ℝ φ q (1, (0, 0)))
    (hLip_φx : ∀ p ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ,
      ∀ q ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ,
      ‖fderiv ℝ φ p (1, (0, 0)) - fderiv ℝ φ q (1, (0, 0))‖ ≤ L_φx * ‖p - q‖)
    (hLip_Qraw : ∀ p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ∀ q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ‖slowNumerator h₄ h₅ h₆ p - slowNumerator h₄ h₅ h₆ q‖ ≤ L_Qraw * ‖p - q‖)
    (hLip_Gy : ∀ p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ∀ q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ‖nullclineGy h₁ h₂ h₃ p - nullclineGy h₁ h₂ h₃ q‖ ≤ L_Gy * ‖p - q‖)
    (hSup_Qy : ∀ p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ,
      ‖fderiv ℝ (slowNumerator h₄ h₅ h₆) p ((0, 1), (0, 0))‖ ≤ M_Qy)
    (hD_bounds : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → w ∈ Icc (1 / 4 : ℝ) (3 / 4) →
      (3 / 4 : ℝ) * w ≤ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ∧
      nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ≤ (5 / 4 : ℝ) * w)
    (hBQ_bound : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → |lam| ≤ M * ε → w ∈ Icc (0 : ℝ) 1 →
      |slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε))| ≤ B_Q * (|x| + ε))
    (hJet_φx : ∀ x ∈ Icc (-δ) δ, |fderiv ℝ φ (x, (0, 0)) (1, (0, 0)) - 2 * x| ≤ C_φx * x ^ 2)
    (hC5_raw : ∀ x ∈ Icc (-δ) δ, ∀ L ∈ Icc (-M) M,
      |shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r| ≤ C_5 * (x ^ 2 + r ^ 2)) :
    ∀ x ∈ Icc (-δ) δ, ∀ L ∈ Icc (-M) M,
      ∀ u₁ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ u₂ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), u₁ ≤ u₂ →
        |shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x u₂ L r -
          shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x u₁ L r| ≤
          C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |u₁| |u₂|) * (u₂ - u₁) := by
  intro x hx L hL u₁ hu₁ u₂ hu₂ hu12
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  set lam : ℝ := r ^ 2 * L with hlam_def
  let φ_x : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ φ q (1, (0, 0))
  have hl := hlam_cc L hL
  have hq_b := mem_ball_prod3_of_lt hδ_lt hx hl hr2_cc
  have hlam_M : |lam| ≤ M * r ^ 2 := by
    rw [hlam_def, abs_mul, abs_of_pos hr2_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hL) hr2_pos.le
  let p_v : ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun v ↦ ((x, φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2 + v)), (lam, r ^ 2))
  let Q_v : ℝ → ℝ := fun v ↦ slowNumerator h₄ h₅ h₆ (p_v v)
  let D_v : ℝ → ℝ := fun v ↦ nullclineField h₁ h₂ h₃ (p_v v) / r ^ 2
  let Q_y : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p ↦ fderiv ℝ (slowNumerator h₄ h₅ h₆) p ((0, 1), (0, 0))
  let g_v : ℝ → ℝ := fun v ↦ -Q_v v / D_v v - 4 * x * v
  let g_d : ℝ → ℝ :=
    fun v ↦ (r ^ 2 * Q_y (p_v v)) / D_v v +
      (Q_v v * nullclineGy h₁ h₂ h₃ (p_v v)) / (D_v v) ^ 2 - 4 * x
  have hDv_b : ∀ v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      (3 / 4 : ℝ) * (1 / 2 + v) ≤ D_v v ∧ D_v v ≤ (5 / 4 : ℝ) * (1 / 2 + v) :=
    fun v hv ↦
      hD_bounds (w := 1 / 2 + v) hx hl hr2_cc hr2_pos ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hDv_d : ∀ v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      HasDerivAt D_v (nullclineGy h₁ h₂ h₃ (p_v v)) v := by
    intro v hv
    have hd_t := hasDerivAt_G_seg (s := 1 / 2 + v) hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hφ_in hx hl hr2_cc
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hd_w : HasDerivAt (fun s : ℝ ↦ 1 / 2 + s) 1 v := by
      simpa using (hasDerivAt_const v (1 / 2 : ℝ)).fun_add (hasDerivAt_id v)
    exact (((hd_t.scomp v hd_w).congr_deriv
      (show _ = r ^ 2 * nullclineGy h₁ h₂ h₃ (p_v v) from
        one_smul ℝ _)).div_const (r ^ 2)).congr_deriv
      (by field_simp [ne_of_gt hr2_pos])
  have hQv_d : ∀ v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt Q_v (-(r ^ 2) * Q_y (p_v v)) v := by
    intro v hv
    have hc := hseg_cb hx hl hr2_cc (s := 1 / 2 + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hdQ := diffAt_of_cdOn hΩ hQraw_cd (by norm_num) (hρΩ_sub hc)
    have h1 := ((hasDerivAt_const v (1 / 2 : ℝ)).fun_add (hasDerivAt_id v)).congr_deriv
      (show _ = (1 : ℝ) by ring)
    have hy_d := ((hasDerivAt_const v (φ (x, (lam, r ^ 2)))).fun_sub
      (h1.const_mul (r ^ 2))).congr_deriv (show _ = -(r ^ 2) by ring)
    have hc_d := hdQ.hasFDerivAt.comp_hasDerivAt (f := p_v) v
      (((hasDerivAt_const v x).prodMk hy_d).prodMk
        ((hasDerivAt_const v lam).prodMk (hasDerivAt_const v (r ^ 2))))
    have hsp : (((0 : ℝ), -(r ^ 2)), ((0 : ℝ), (0 : ℝ))) =
        (-(r ^ 2)) • (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by simp
    refine hc_d.congr_deriv ?_
    rw [hsp, map_smul, smul_eq_mul]
  have hgv_d : ∀ v ∈ Icc u₁ u₂, HasDerivWithinAt g_v (g_d v) (Icc u₁ u₂) v := by
    intro v hv
    have hv4 : v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨le_trans hu₁.1 hv.1, le_trans hv.2 hu₂.2⟩
    have hDv_pos : 0 < D_v v := by linarith [(hDv_b v hv4).1, hv4.1]
    have hd_q := ((hQv_d v hv4).fun_neg).fun_div (hDv_d v hv4) (ne_of_gt hDv_pos)
    have hd_l : HasDerivAt (fun s : ℝ ↦ 4 * x * s) (4 * x) v := by
      simpa using (hasDerivAt_id v).const_mul (4 * x)
    refine ((hd_q.fun_sub hd_l).congr_deriv ?_).hasDerivWithinAt
    dsimp only [g_d]
    field_simp [ne_of_gt hDv_pos]
    ring
  have hgd_b : ∀ v ∈ Ico u₁ u₂,
      ‖g_d v‖ ≤ C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |u₁| |u₂|) := by
    intro v hv
    have hv4 : v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨le_trans hu₁.1 hv.1, le_trans (le_of_lt hv.2) hu₂.2⟩
    set w : ℝ := 1 / 2 + v with hw_def
    have hw : w ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
      ⟨by linarith [hv4.1, hw_def], by linarith [hv4.2, hw_def]⟩
    have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv4.1, hw_def], by linarith [hv4.2, hw_def]⟩
    have hpv_cb := hseg_cb hx hl hr2_cc hw01
    have hp0_cb := hseg_cb hx hl hr2_cc (s := 1 / 2 + 0) ⟨by norm_num, by norm_num⟩
    have hDv_ge : (3 / 16 : ℝ) ≤ D_v v := by linarith [hw.1, hw_def, (hDv_b v hv4).1]
    have hDv_le : D_v v ≤ 15 / 16 := by linarith [hw.2, hw_def, (hDv_b v hv4).2]
    have hD0_ge : (3 / 8 : ℝ) ≤ D_v 0 := by linarith [(hDv_b 0 ⟨by norm_num, by norm_num⟩).1]
    have hD0_le : D_v 0 ≤ 5 / 8 := by linarith [(hDv_b 0 ⟨by norm_num, by norm_num⟩).2]
    let T₁ := (r ^ 2 * Q_y (p_v v)) / D_v v
    have hT₁ : |T₁| ≤ (16 / 3 : ℝ) * M_Qy * r ^ 2 := by
      have hDv_pos : 0 < D_v v := by linarith
      dsimp only [T₁]
      rw [abs_div, abs_mul, abs_of_pos hr2_pos, abs_of_pos hDv_pos, div_le_iff₀ hDv_pos]
      have hb : |Q_y (p_v v)| ≤ M_Qy := by simpa [Real.norm_eq_abs] using hSup_Qy _ hpv_cb
      have hm1 : r ^ 2 * |Q_y (p_v v)| ≤ r ^ 2 * M_Qy :=
        mul_le_mul_of_nonneg_left hb hr2_pos.le
      have hm2 : (16 / 3 : ℝ) * M_Qy * r ^ 2 * (3 / 16) ≤ (16 / 3 : ℝ) * M_Qy * r ^ 2 * D_v v :=
        mul_le_mul_of_nonneg_left hDv_ge (by positivity)
      linarith
    let T₂ := Q_v v * (w * nullclineGy h₁ h₂ h₃ (p_v v) - D_v v) / (w * (D_v v) ^ 2)
    have hDw_Gy : |w * nullclineGy h₁ h₂ h₃ (p_v v) - D_v v| ≤ L_Gy * r ^ 2 := by
      have hb := div_G_seg_approx w (nullclineGy h₁ h₂ h₃ (p_v v)) (L_Gy * r ^ 2)
        hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hφ_G0 hφ_in hx hl hr2_cc hr2_pos
        hw01.1 hw01.2 fun s hs ↦ by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hw01.2⟩
          have hps := hseg_cb hx hl hr2_cc hs01
          have hlip := hLip_Gy _ hps _ hpv_cb
          have hws : 0 ≤ w - s := by linarith [hs.2]
          have hy_s : (φ (x, (lam, r ^ 2)) - r ^ 2 * s) -
              (φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2 + v)) = r ^ 2 * (w - s) := by
            rw [hw_def]
            ring
          have hn : ‖((x, φ (x, (lam, r ^ 2)) - r ^ 2 * s), (lam, r ^ 2)) - p_v v‖ =
              r ^ 2 * (w - s) := by
            dsimp only [p_v]
            rw [norm_prod4_dy, hy_s, abs_mul, abs_of_pos hr2_pos, abs_of_nonneg hws]
          rw [Real.norm_eq_abs, hn] at hlip
          have hws1 : w - s ≤ 1 := by linarith [hs.1, hw01.2]
          exact hlip.trans (by
            rw [← mul_assoc]
            exact mul_le_of_le_one_right (mul_nonneg hLGy_nn hr2_pos.le) hws1)
      rw [abs_sub_comm]
      exact hb.trans (mul_le_of_le_one_left (mul_nonneg hLGy_nn hr2_pos.le) hw01.2)
    have hT₂ : |T₂| ≤ (1024 / 9 : ℝ) * B_Q * L_Gy * (δ + 1) * (x ^ 2 + r ^ 2) := by
      have hQ_le : |Q_v v| ≤ B_Q * (δ + 1) := by
        have hb := hBQ_bound (w := w) hx hl hr2_cc hr2_pos hlam_M hw01
        have hxe : |x| + r ^ 2 ≤ δ + 1 := by
          have hr2_le1 : r ^ 2 ≤ 1 := by
            rw [sq]
            exact (mul_le_mul hr_lt1.le hr_lt1.le hr_pos.le zero_le_one).trans_eq (one_mul 1)
          linarith [abs_le.mpr hx]
        exact hb.trans (mul_le_mul_of_nonneg_left hxe hBQ_nn)
      have hwD2_ge : (9 / 1024 : ℝ) ≤ w * (D_v v) ^ 2 := by
        have hD2 : (9 / 256 : ℝ) ≤ (D_v v) ^ 2 := by
          rw [sq]
          exact (by norm_num : (9 / 256 : ℝ) = (3 / 16) * (3 / 16)).trans_le
            (mul_le_mul hDv_ge hDv_ge (by norm_num) (by linarith))
        exact (by norm_num : (9 / 1024 : ℝ) = (1 / 4) * (9 / 256)).trans_le
          (mul_le_mul hw.1 hD2 (by norm_num) (by linarith [hw.1]))
      have hwD2_pos : 0 < w * (D_v v) ^ 2 := by linarith
      dsimp only [T₂]
      rw [abs_div, abs_mul, abs_of_pos hwD2_pos, div_le_iff₀ hwD2_pos]
      have hnum := mul_le_mul hQ_le hDw_Gy (abs_nonneg _) (by positivity)
      have hx2r2 : r ^ 2 ≤ x ^ 2 + r ^ 2 := by linarith [sq_nonneg x]
      have hnum2 : B_Q * (δ + 1) * (L_Gy * r ^ 2) ≤
          ((1024 / 9 : ℝ) * B_Q * L_Gy * (δ + 1) * (x ^ 2 + r ^ 2)) * (9 / 1024) := by
        have hm := mul_le_mul_of_nonneg_left hx2r2 (by positivity : 0 ≤ B_Q * L_Gy * (δ + 1))
        linarith
      exact hnum.trans (hnum2.trans (mul_le_mul_of_nonneg_left hwD2_ge (by positivity)))
    let R_v : ℝ → ℝ := fun s ↦ (1 / 2 + s) * D_v s
    let T₃ := Q_v v / R_v v - Q_v 0 / R_v 0
    have hDv_lip0 : |D_v v - D_v 0| ≤ (5 / 4 : ℝ) * |v| := by
      have hb_on : ∀ a b : ℝ, a ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) →
          b ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) → a ≤ b → |D_v b - D_v a| ≤ (5 / 4 : ℝ) * (b - a) := by
        intro a b ha hb_in hab
        have hd_ab : ∀ s ∈ Icc a b, HasDerivWithinAt D_v (nullclineGy h₁ h₂ h₃ (p_v s))
            (Icc a b) s :=
          fun s hs ↦ (hDv_d s ⟨le_trans ha.1 hs.1, le_trans hs.2 hb_in.2⟩).hasDerivWithinAt
        have hb_ab : ∀ s ∈ Ico a b, ‖nullclineGy h₁ h₂ h₃ (p_v s)‖ ≤ 5 / 4 := by
          intro s hs
          have hgy := hGy_seg hx hl hr2_cc (s := 1 / 2 + s)
            ⟨by linarith [ha.1, hs.1], by linarith [hs.2, hb_in.2]⟩
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hgy.1], hgy.2⟩
        simpa [Real.norm_eq_abs] using
          norm_image_sub_le_of_norm_deriv_le_segment' hd_ab hb_ab b ⟨hab, le_rfl⟩
      rcases le_total 0 v with h0v | hv0
      · rw [abs_of_nonneg h0v]
        simpa using hb_on 0 v ⟨by norm_num, by norm_num⟩ hv4 h0v
      · rw [abs_sub_comm, abs_of_nonpos hv0]
        simpa using hb_on v 0 hv4 ⟨by norm_num, by norm_num⟩ hv0
    have hT₃ : |T₃| ≤ (1024 / 9 : ℝ) * (L_Qraw + 2 * B_Q) * (|x| + r ^ 2) * |v| := by
      have hQv_d0 : |Q_v v - Q_v 0| ≤ L_Qraw * r ^ 2 * |v| := by
        have hl_Q := hLip_Qraw _ hpv_cb _ hp0_cb
        have hy_s : (φ (x, (lam, r ^ 2)) - r ^ 2 * w) -
            (φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2 + 0)) = -(r ^ 2 * v) := by
          rw [hw_def]
          ring
        have hn_pv : ‖((x, φ (x, (lam, r ^ 2)) - r ^ 2 * w), (lam, r ^ 2)) -
            ((x, φ (x, (lam, r ^ 2)) - r ^ 2 * (1 / 2 + 0)), (lam, r ^ 2))‖ = r ^ 2 * |v| := by
          rw [norm_prod4_dy, hy_s, abs_neg, abs_mul, abs_of_pos hr2_pos]
        rw [Real.norm_eq_abs, hn_pv] at hl_Q
        have hQv_eq : Q_v v =
            slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam, r ^ 2)) - r ^ 2 * w), (lam, r ^ 2)) := rfl
        rw [← hQv_eq] at hl_Q
        exact hl_Q.trans_eq (by ring)
      have hRv_d : |R_v v - R_v 0| ≤ 2 * |v| := by
        have htri := abs_add_le (v * D_v v) ((1 / 2 : ℝ) * (D_v v - D_v 0))
        rw [show R_v v - R_v 0 = v * D_v v + (1 / 2 : ℝ) * (D_v v - D_v 0) by ring]
        have hDv_pos : 0 < D_v v := by linarith
        rw [abs_mul, abs_mul, abs_of_pos hDv_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
        have hm1 : |v| * D_v v ≤ |v| * (15 / 16) :=
          mul_le_mul_of_nonneg_left hDv_le (abs_nonneg v)
        linarith [abs_nonneg v]
      have hQ0_le : |Q_v 0| ≤ B_Q * (|x| + r ^ 2) := by
        simpa [Q_v, p_v] using
          hBQ_bound (w := 1 / 2) hx hl hr2_cc hr2_pos hlam_M ⟨by norm_num, by norm_num⟩
      have hv14 : (1 / 4 : ℝ) ≤ 1 / 2 + v := by linarith [hv4.1]
      have h364 : (3 / 64 : ℝ) ≤ (1 / 2 + v) * D_v v := by
        have hm := mul_le_mul hv14 hDv_ge (by norm_num) (by linarith [hv14])
        linarith
      have hqd := abs_quot_sub_quot_le (by norm_num) (by norm_num) h364
        (show (3 / 16 : ℝ) ≤ (1 / 2 + 0) * D_v 0 by linarith [hD0_ge])
        (show (1 / 2 + 0) * D_v 0 ≤ 5 / 16 by linarith [hD0_le])
        hQv_d0 hQ0_le hRv_d (by positivity) (by positivity)
      have hqd' : |T₃| ≤ (1024 / 9 : ℝ) *
          (L_Qraw * (r ^ 2 * (5 / 16)) + 2 * B_Q * (|x| + r ^ 2)) * |v| :=
        hqd.trans_eq (by ring)
      have hxr : r ^ 2 * (5 / 16) ≤ |x| + r ^ 2 := by linarith [abs_nonneg x, hr2_pos]
      have hlq := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxr hLQraw_nn) (abs_nonneg v)
      linarith
    let T₄ := Q_v 0 / R_v 0 - 4 * x
    have hT₄ : |T₄| ≤ 2 * (C_φx + L_φx * M + C_5) * (x ^ 2 + r ^ 2) := by
      have hF₁_0_ne : nullclineField h₁ h₂ h₃ (p_v 0) ≠ 0 := by
        have h := hD0_ge
        dsimp only [D_v] at h
        rw [le_div_iff₀ hr2_pos] at h
        exact ne_of_gt (lt_of_lt_of_le (by positivity) h)
      have hT₄_id : T₄ = 2 * ((φ_x (x, (lam, r ^ 2)) - φ_x (x, (0, 0))) +
          (φ_x (x, (0, 0)) - 2 * x) - shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x 0 L r) := by
        dsimp only [T₄, R_v, Q_v, D_v, p_v, shootingPhi]
        rw [← hlam_def, hφ_x_eq (x, (lam, r ^ 2)) hq_b]
        field_simp [ne_of_gt hr_pos, hF₁_0_ne]
        ring
      have hl_x := hLip_φx _ (mem_closedBall_prod3 hx hl hr2_cc) _
        (mem_closedBall_prod3 hx h0_cc h0_cc)
      have hn_q : ‖(x, (lam, r ^ 2)) - (x, ((0 : ℝ), (0 : ℝ)))‖ ≤ M * r ^ 2 := by
        rw [show ‖(x, (lam, r ^ 2)) - (x, ((0 : ℝ), (0 : ℝ)))‖ = max |lam| |r ^ 2| by
          simp [Prod.norm_def, Real.norm_eq_abs]]
        exact max_le hlam_M
          ((abs_of_pos hr2_pos).le.trans (le_mul_of_one_le_left hr2_pos.le hM))
      rw [Real.norm_eq_abs] at hl_x
      have hφx_s := hl_x.trans (mul_le_mul_of_nonneg_left hn_q hLφx_nn)
      rw [hT₄_id, abs_le]
      obtain ⟨l1, u1⟩ := abs_le.mp hφx_s
      obtain ⟨l2, u2⟩ := abs_le.mp (hJet_φx x hx)
      obtain ⟨l3, u3⟩ := abs_le.mp (hC5_raw x hx L hL)
      have hLM_nn : 0 ≤ L_φx * M := by positivity
      exact ⟨by linarith [mul_nonneg hLM_nn (sq_nonneg x), mul_nonneg hCφx_nn hr2_pos.le],
        by linarith [mul_nonneg hLM_nn (sq_nonneg x), mul_nonneg hCφx_nn hr2_pos.le]⟩
    have hgd_id : g_d v = T₁ + T₂ + T₃ + T₄ := by
      have hw_ne : w ≠ 0 := by linarith [hw.1]
      have hDv_ne : D_v v ≠ 0 := by linarith
      have hD0_ne : D_v 0 ≠ 0 := by linarith
      dsimp only [g_d, T₁, T₂, T₃, T₄, R_v]
      rw [show (1 / 2 : ℝ) + v = w from hw_def.symm, add_zero]
      field_simp [hw_ne, hDv_ne, hD0_ne]
      ring
    have hv_max : |v| ≤ max |u₁| |u₂| := abs_le.mpr
      ⟨le_trans (by linarith [neg_abs_le u₁, le_max_left |u₁| |u₂|]) hv.1,
        le_trans (le_of_lt hv.2) ((le_abs_self u₂).trans (le_max_right _ _))⟩
    have hT₃_m := hT₃.trans (mul_le_mul_of_nonneg_left hv_max (by positivity))
    rw [Real.norm_eq_abs, hgd_id]
    have htri1 := abs_add_le (T₁ + T₂ + T₃) T₄
    have htri2 := abs_add_le (T₁ + T₂) T₃
    have htri3 := abs_add_le T₁ T₂
    have hterm_nn : 0 ≤ x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |u₁| |u₂| := by positivity
    have hCM_mul := mul_le_mul_of_nonneg_right hCM_ge hterm_nn
    have hm_nn : 0 ≤ (|x| + r ^ 2) * max |u₁| |u₂| := by positivity
    have hC1_nn : 0 ≤ (16 / 3 : ℝ) * M_Qy := by positivity
    have hC24_nn : 0 ≤ (1024 / 9 : ℝ) * B_Q * L_Gy * (δ + 1) +
        2 * (C_φx + L_φx * M + C_5) := by
      have h0 := hT₄
      have hxr_pos : 0 < x ^ 2 + r ^ 2 := by positivity
      have h24_nn : 0 ≤ 2 * (C_φx + L_φx * M + C_5) :=
        nonneg_of_mul_nonneg_left ((abs_nonneg T₄).trans h0) hxr_pos
      linarith [show 0 ≤ (1024 / 9 : ℝ) * B_Q * L_Gy * (δ + 1) by positivity]
    have hC3_nn : 0 ≤ (1024 / 9 : ℝ) * (L_Qraw + 2 * B_Q) := by positivity
    linarith [mul_nonneg hC1_nn (sq_nonneg x), mul_nonneg hC1_nn hm_nn,
      mul_nonneg hC24_nn hm_nn, mul_nonneg hC3_nn (add_nonneg (sq_nonneg x) hr2_pos.le)]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hgv_d hgd_b u₂ ⟨hu12, le_rfl⟩
  have hF₁_u1 : nullclineField h₁ h₂ h₃ (p_v u₁) ≠ 0 := by
    have h := (hDv_b u₁ hu₁).1
    dsimp only [D_v] at h
    rw [le_div_iff₀ hr2_pos] at h
    have hp : 0 < (3 / 4 : ℝ) * (1 / 2 + u₁) * r ^ 2 :=
      mul_pos (mul_pos (by norm_num) (by linarith [hu₁.1])) hr2_pos
    exact ne_of_gt (lt_of_lt_of_le hp h)
  have hF₁_u2 : nullclineField h₁ h₂ h₃ (p_v u₂) ≠ 0 := by
    have h := (hDv_b u₂ hu₂).1
    dsimp only [D_v] at h
    rw [le_div_iff₀ hr2_pos] at h
    have hp : 0 < (3 / 4 : ℝ) * (1 / 2 + u₂) * r ^ 2 :=
      mul_pos (mul_pos (by norm_num) (by linarith [hu₂.1])) hr2_pos
    exact ne_of_gt (lt_of_lt_of_le hp h)
  have hΦ_gv : shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x u₂ L r -
      shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ x u₁ L r = g_v u₂ - g_v u₁ := by
    dsimp only [shootingPhi, g_v, Q_v, D_v, p_v]
    rw [← hlam_def]
    field_simp [ne_of_gt hr_pos, hF₁_u1, hF₁_u2]
    ring
  rwa [Real.norm_eq_abs, ← hΦ_gv] at hmvt

end Helpers

/-! ### Primary Canard Nullcline Root and Shooting Jet Theorem -/

/-- **Canard Fast-Nullcline Root and Slow-Fast Shooting Jet Expansion**: for any $C^3$ planar
slow-fast family in Krupa--Szmolyan normal form with $h_1(0) = h_2(0) = h_4(0) = h_5(0) = 1$ and
$h_3(0) = 0$, there exist $\delta > 0$, $C_0 > 0$, a $C^3$ nullcline root $\varphi(x, (\lambda,
\varepsilon))$ with $|\varphi(x, (\lambda, \varepsilon))| \le C_0 (x^2 + |\varepsilon|)$, and a
shooting defect $\Phi(x, v, L, r)$ satisfying continuity, parameter-Lipschitz, weighted
fiber-Lipschitz, and quadratic-jet bounds along $y = \varphi(x, (r^2 L, r^2)) - r^2(1/2 + v)$. -/
theorem exists_canardNullclineRoot_and_jet
    {Ω : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    {h₁ h₂ h₃ h₄ h₅ h₆ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΩ : IsOpen Ω) (h0 : ((0, 0), (0, 0)) ∈ Ω)
    (hh₁ : ContDiffOn ℝ 3 h₁ Ω) (hh₂ : ContDiffOn ℝ 3 h₂ Ω) (hh₃ : ContDiffOn ℝ 3 h₃ Ω)
    (hh₄ : ContDiffOn ℝ 3 h₄ Ω) (hh₅ : ContDiffOn ℝ 3 h₅ Ω) (hh₆ : ContDiffOn ℝ 3 h₆ Ω)
    (hh₁0 : h₁ ((0, 0), (0, 0)) = 1) (hh₂0 : h₂ ((0, 0), (0, 0)) = 1)
    (hh₃0 : h₃ ((0, 0), (0, 0)) = 0)
    (hh₄0 : h₄ ((0, 0), (0, 0)) = 1) (hh₅0 : h₅ ((0, 0), (0, 0)) = 1) :
    let a₁ : ℝ := deriv (fun x ↦ h₃ ((x, 0), (0, 0))) 0
    let a₂ : ℝ := deriv (fun x ↦ h₁ ((x, 0), (0, 0))) 0
    let a₃ : ℝ := deriv (fun x ↦ h₂ ((x, 0), (0, 0))) 0
    let a₄ : ℝ := deriv (fun x ↦ h₄ ((x, 0), (0, 0))) 0
    let a₅ : ℝ := h₆ ((0, 0), (0, 0))
    ∃ δ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∃ φ : ℝ × (ℝ × ℝ) → ℝ,
      ∃ Φ : ℝ → ℝ → ℝ → ℝ → ℝ,
        φ (0, (0, 0)) = 0 ∧
        ContDiffOn ℝ 3 φ (Set.Ioo (-δ) δ ×ˢ (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) δ)) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ lam ∈ Set.Icc (-δ) δ, ∀ ε ∈ Set.Icc (-δ) δ,
          |φ (x, (lam, ε))| ≤ C₀ * (x ^ 2 + |ε|) ∧
          -φ (x, (lam, ε)) * h₁ ((x, φ (x, (lam, ε))), (lam, ε)) +
            x ^ 2 * h₂ ((x, φ (x, (lam, ε))), (lam, ε)) +
            ε * h₃ ((x, φ (x, (lam, ε))), (lam, ε)) = 0) ∧
        (∀ M ≥ (1 : ℝ), ∃ r₁ ∈ Set.Ioo 0 δ, ∃ C_M > (0 : ℝ),
          ∀ r ∈ Set.Ioo 0 r₁,
            r ^ 2 ∈ Set.Icc (-δ) δ ∧
            (∀ L ∈ Set.Icc (-M) M, r ^ 2 * L ∈ Set.Icc (-δ) δ) ∧
            (∀ L ∈ Set.Icc (-M) M,
              ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
                (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4))) ∧
            (∀ x ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
              ∀ L₁ ∈ Set.Icc (-M) M, ∀ L₂ ∈ Set.Icc (-M) M,
                |Φ x v L₁ r - Φ x v L₂ r| ≤ C_M * r ^ 2 * |L₁ - L₂|) ∧
            (∀ x ∈ Set.Icc (-δ) δ, ∀ L ∈ Set.Icc (-M) M,
              |Φ x 0 L r| ≤ C_M * (x ^ 2 + r ^ 2)) ∧
            (∀ x ∈ Set.Icc (-δ) δ, ∀ v₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
              ∀ v₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Set.Icc (-M) M,
                |Φ x v₁ L r - Φ x v₂ L r| ≤
                  C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v₁| |v₂|) * |v₁ - v₂|) ∧
            (∀ x ∈ Set.Icc (-δ) δ, ∀ L ∈ Set.Icc (-M) M,
              |Φ x 0 L r - ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 +
                (a₁ + 2 * L + a₅) * r ^ 2)| ≤ C_M * (|x| ^ 3 + r ^ 2 * |x| + r ^ 4)) ∧
            (∀ x ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
              ∀ L ∈ Set.Icc (-M) M,
                let lam := r ^ 2 * L
                let ε := r ^ 2
                let y := φ (x, (lam, ε)) - ε * (1 / 2 + v)
                let F₁ := -y * h₁ ((x, y), (lam, ε)) + x ^ 2 * h₂ ((x, y), (lam, ε)) +
                  ε * h₃ ((x, y), (lam, ε))
                let F₂ := ε * (x * h₄ ((x, y), (lam, ε)) - lam * h₅ ((x, y), (lam, ε)) +
                  y * h₆ ((x, y), (lam, ε)))
                ((x, y), (lam, ε)) ∈ Ω ∧
                (1 / 8 : ℝ) * ε ≤ F₁ ∧
                deriv (fun s ↦ φ (s, (lam, ε))) x - ε * ((4 * x * v + Φ x v L r) / r ^ 2) =
                  F₂ / F₁)) := by
  intro a₁ a₂ a₃ a₄ a₅
  obtain ⟨ρΩ, hρΩ_pos, δ₀, hδ₀_pos, C₀, hC₀_pos, C_j1, hCj1_nn, C_φx, hCφx_nn, C_j2, hCj2_nn,
    φ, hρΩ_sub, hφ0, hφ_cd, hφ_bound, hφ_props, hH₀_ge_raw, hJet_φx, hJet_ft_raw⟩ :=
    exists_canardNullclineLocalRoot_and_surrogateJet hΩ h0 hh₁ hh₂ hh₃ hh₄ hh₅ hh₆
      hh₁0 hh₂0 hh₃0 hh₄0 hh₅0
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀_pos
  have hG_cd := contDiffOn_nullclineField hh₁ hh₂ hh₃
  have hQraw_cd := contDiffOn_slowNumerator hh₄ hh₅ hh₆
  have hGy_cd : ContDiffOn ℝ 2 (nullclineGy h₁ h₂ h₃) Ω :=
    (contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hG_cd (by norm_num)).neg
  have hQy_cd := contDiffOn_fderiv_apply_of_isOpen 2 ((0, 1), (0, 0)) hΩ hQraw_cd (by norm_num)
  obtain ⟨L_Gy, hLGy_nn, _, _, hLip_Gy, _⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hGy_cd.mono hρΩ_sub)
  obtain ⟨L_Qraw, hLQraw_nn, _, _, hLip_Qraw, _⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hQraw_cd.mono hρΩ_sub)
  obtain ⟨_, _, M_Qy, hMQy_nn, _, hSup_Qy⟩ :=
    exists_lip_and_sup_on_closedBall hρΩ_pos (by norm_num) (hQy_cd.mono hρΩ_sub)
  have h0_cb4 : (0 : (ℝ × ℝ) × (ℝ × ℝ)) ∈ Metric.closedBall 0 ρΩ :=
    Metric.mem_closedBall_self hρΩ_pos.le
  have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hφ_in : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ((q.1, φ q - s * q.2.2), q.2) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ :=
    fun q hq s hs ↦ ((hφ_props q hq).2 s hs).1
  have hseg_cb : ∀ {x lam ε s : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      s ∈ Icc (0 : ℝ) 1 →
      ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) ρΩ := by
    intro x lam ε s hx hl he hs
    have h := ((hφ_props (x, (lam, ε)) (mem_ball_prod3_of_lt hδ_lt hx hl he)).2 s hs).1
    dsimp only at h
    rwa [mul_comm s ε] at h
  have hGy_seg : ∀ {x lam ε s : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      s ∈ Icc (0 : ℝ) 1 →
      3 / 4 ≤ nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ∧
      nullclineGy h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * s), (lam, ε)) ≤ 5 / 4 := by
    intro x lam ε s hx hl he hs
    have h := ((hφ_props (x, (lam, ε)) (mem_ball_prod3_of_lt hδ_lt hx hl he)).2 s hs).2
    dsimp only at h
    rw [mul_comm s ε] at h
    exact h
  have hφ_G0 : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
      nullclineField h₁ h₂ h₃ ((q.1, φ q), q.2) = 0 :=
    fun q hq ↦ (hφ_props q hq).1
  have hH₀_ge : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀, 3 / 8 ≤ surrogateH0R h₁ h₂ h₃ φ q :=
    hH₀_ge_raw
  have hφ_x_cd : ContDiffOn ℝ 2 (fun q ↦ fderiv ℝ φ q (1, (0, 0))) (Metric.ball 0 δ₀) :=
    contDiffOn_fderiv_apply_of_isOpen 2 (1, (0, 0)) Metric.isOpen_ball hφ_cd (by norm_num)
  have hφ_x_eq : ∀ q ∈ Metric.ball (0 : ℝ × (ℝ × ℝ)) δ₀,
      deriv (fun s ↦ φ (s, q.2)) q.1 = fderiv ℝ φ q (1, (0, 0)) :=
    fun q hq ↦
      ((diffAt_of_cdOn Metric.isOpen_ball hφ_cd (by norm_num) hq).hasFDerivAt.comp_hasDerivAt
        q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  let Φ := shootingPhi h₁ h₂ h₃ h₄ h₅ h₆ φ
  have hsub_cb : Metric.closedBall (0 : ℝ × (ℝ × ℝ)) δ ⊆ Metric.ball 0 δ₀ :=
    Metric.closedBall_subset_ball hδ_lt
  obtain ⟨L_φ, hLφ_nn, _, _, hLip_φ, _⟩ :=
    exists_lip_and_sup_on_closedBall hδ_pos (by norm_num) (hφ_cd.mono hsub_cb)
  obtain ⟨L_φx, hLφx_nn, _, _, hLip_φx, _⟩ :=
    exists_lip_and_sup_on_closedBall hδ_pos (by norm_num) (hφ_x_cd.mono hsub_cb)
  have hD_bounds : ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
      0 < ε → w ∈ Icc (1 / 4 : ℝ) (3 / 4) →
      (3 / 4 : ℝ) * w ≤ nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ∧
      nullclineField h₁ h₂ h₃ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε)) / ε ≤ (5 / 4 : ℝ) * w := by
    intro x lam ε w hx hl he hε_pos hw
    have hb := div_G_seg_approx w 1 (1 / 4) hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hφ_G0 hφ_in hx hl he
      hε_pos (by linarith [hw.1]) (by linarith [hw.2]) fun s hs ↦ by
        have hgy := hGy_seg hx hl he ⟨hs.1, hs.2.trans (by linarith [hw.2])⟩
        exact abs_le.mpr ⟨by linarith [hgy.1], by linarith [hgy.2]⟩
    obtain ⟨l1, u1⟩ := abs_le.mp hb
    exact ⟨by linarith, by linarith⟩
  have hJet1_ft : ∀ x ∈ Icc (-δ) δ,
      |surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) -
        (3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2| ≤ C_j1 * |x| ^ 3 :=
    fun x hx ↦ (hJet_ft_raw x hx 0 h0_cc 0 h0_cc).1
  have hPiece2 : ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      |surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (lam, ε)) -
        surrogateDefectR h₁ h₂ h₃ h₄ h₅ h₆ φ (x, (0, 0)) - (2 * lam + (a₁ + a₅) * ε)| ≤
        C_j2 * ((|lam| + |ε|) * |x| + lam ^ 2 + ε ^ 2) :=
    fun x hx lam hl ε he ↦ (hJet_ft_raw x hx lam hl ε he).2
  refine ⟨δ, hδ_pos, C₀, hC₀_pos, φ, Φ, hφ0, ?_, hφ_bound, ?_⟩
  · exact hφ_cd.mono fun ⟨x, ⟨lam, ε⟩⟩ ⟨hx, ⟨hl, he⟩⟩ ↦
      mem_ball_prod3_of_lt hδ_lt ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        ⟨le_of_lt hl.1, le_of_lt hl.2⟩ ⟨le_of_lt he.1, le_of_lt he.2⟩
  · intro M hM
    let r₁ : ℝ := min (δ / 2) (min 1 (δ / (2 * M)))
    have hr₁_pos : 0 < r₁ :=
      lt_min (half_pos hδ_pos) (lt_min zero_lt_one (div_pos hδ_pos (by positivity)))
    have hr₁_lt : r₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    obtain ⟨B_Q, hBQ_nn, hBQ_bound⟩ : ∃ B_Q ≥ (0 : ℝ),
        ∀ {x lam ε w : ℝ}, x ∈ Icc (-δ) δ → lam ∈ Icc (-δ) δ → ε ∈ Icc (-δ) δ →
          0 < ε → |lam| ≤ M * ε → w ∈ Icc (0 : ℝ) 1 →
          |slowNumerator h₄ h₅ h₆ ((x, φ (x, (lam, ε)) - ε * w), (lam, ε))| ≤
            B_Q * (|x| + ε) := by
      refine ⟨L_Qraw * (1 + C₀ * δ + (M + C₀ + 1)), by positivity,
        fun {x lam ε w} hx hl he hε_pos hlam_M hw ↦ ?_⟩
      have hp_cb := hseg_cb hx hl he hw
      have hlip := hLip_Qraw _ hp_cb 0 h0_cb4
      have hQ00 : slowNumerator h₄ h₅ h₆ 0 = 0 := by simp [slowNumerator]
      rw [hQ00, sub_zero, sub_zero, Real.norm_eq_abs] at hlip
      have hφ_le := (hφ_bound x hx lam hl ε he).1
      rw [abs_of_pos hε_pos] at hφ_le
      have hx2 : x ^ 2 ≤ δ * |x| := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr hx) (abs_nonneg x)
      have htri := abs_sub (φ (x, (lam, ε))) (ε * w)
      rw [abs_mul, abs_of_pos hε_pos, abs_of_nonneg hw.1] at htri
      have hew : ε * w ≤ ε := mul_le_of_le_one_right hε_pos.le hw.2
      have hn := norm_prod4_le_sum x (φ (x, (lam, ε)) - ε * w) lam ε
      rw [abs_of_pos hε_pos] at hn
      have hφ_le' : |φ (x, (lam, ε))| ≤ C₀ * δ * |x| + C₀ * ε := by
        have hm := mul_le_mul_of_nonneg_left (add_le_add_right hx2 ε) hC₀_pos.le
        linarith
      have hn_le : ‖((x, φ (x, (lam, ε)) - ε * w), (lam, ε))‖ ≤
          (1 + C₀ * δ + (M + C₀ + 1)) * (|x| + ε) := by
        linarith [mul_nonneg (show 0 ≤ M + C₀ + 1 by positivity) (abs_nonneg x),
          mul_nonneg (mul_nonneg hC₀_pos.le hδ_pos.le) hε_pos.le]
      linarith [hlip.trans (mul_le_mul_of_nonneg_left hn_le hLQraw_nn)]
    let C_4 := L_φx + (256 / 9 : ℝ) *
      (L_Qraw * (L_φ + 1) * (15 / 16 : ℝ) + B_Q * (2 * δ) * (L_Gy * (L_φ + 1)))
    let C_7 := C_j1 + C_j2 * (M + 1 + M ^ 2 + 1) + (64 / 9 : ℝ) * B_Q * L_Gy
    have hC7_nn : 0 ≤ C_7 := by positivity
    let C_5 := |3 * a₃ - a₂ - 2 * a₄ - 2 * a₅| + (|a₁| + 2 * M + |a₅|) + C_7 * (δ + 1 + δ)
    let C_6 := (16 / 3 : ℝ) * M_Qy + (1024 / 9 : ℝ) * B_Q * L_Gy * (δ + 1) +
      (1024 / 9 : ℝ) * (L_Qraw + 2 * B_Q) + 2 * (C_φx + L_φx * M + C_5)
    let C_M : ℝ := max 1 (max C_4 (max C_5 (max C_6 C_7)))
    refine ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, C_M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := hr.1
    have hr_lt1 : r < 1 := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr_lt_dM : r < δ / (2 * M) := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hr2_lt_r : r ^ 2 < r := by
      simpa [sq] using mul_lt_of_lt_one_right hr_pos hr_lt1
    have hr2_le_δ : r ^ 2 ≤ δ := by
      have hd2 : δ / (2 * M) ≤ δ / 2 :=
        div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith)
      linarith
    have hr2_cc : r ^ 2 ∈ Icc (-δ) δ := ⟨by linarith, hr2_le_δ⟩
    have hlam_cc : ∀ L ∈ Icc (-M) M, r ^ 2 * L ∈ Icc (-δ) δ := by
      intro L hL
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hr2_pos]
      have hLM : |L| ≤ M := abs_le.mpr hL
      have h2 : r * (2 * M) < δ := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hr_lt_dM
      have h3 : r ^ 2 * |L| ≤ r ^ 2 * M := mul_le_mul_of_nonneg_left hLM hr2_pos.le
      have h4 : r ^ 2 * M ≤ r * M := mul_le_mul_of_nonneg_right hr2_lt_r.le (by positivity)
      linarith [mul_nonneg hr_pos.le (show 0 ≤ M by positivity)]
    have hC8 : ∀ x ∈ Icc (-δ) δ, ∀ v ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Icc (-M) M,
        let lam := r ^ 2 * L
        let ε := r ^ 2
        let y := φ (x, (lam, ε)) - ε * (1 / 2 + v)
        let F₁ := -y * h₁ ((x, y), (lam, ε)) + x ^ 2 * h₂ ((x, y), (lam, ε)) +
          ε * h₃ ((x, y), (lam, ε))
        let F₂ := ε * (x * h₄ ((x, y), (lam, ε)) - lam * h₅ ((x, y), (lam, ε)) +
          y * h₆ ((x, y), (lam, ε)))
        ((x, y), (lam, ε)) ∈ Ω ∧ (1 / 8 : ℝ) * ε ≤ F₁ ∧
        deriv (fun s ↦ φ (s, (lam, ε))) x - ε * ((4 * x * v + Φ x v L r) / r ^ 2) = F₂ / F₁ := by
      intro x hx v hv L hL lam ε y F₁ F₂
      have hl := hlam_cc L hL
      have hw : 1 / 2 + v ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hcb := hseg_cb hx hl hr2_cc (s := 1 / 2 + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hDb := (hD_bounds hx hl hr2_cc hr2_pos hw).1
      rw [le_div_iff₀ hr2_pos] at hDb
      have hF1_ge : (1 / 8 : ℝ) * ε ≤ F₁ := by
        have h1 : (1 / 8 : ℝ) * ε ≤ (3 / 4 : ℝ) * (1 / 2 + v) * r ^ 2 := by
          dsimp only [ε]
          rw [mul_comm (1 / 8 : ℝ) (r ^ 2), mul_comm ((3 / 4 : ℝ) * (1 / 2 + v)) (r ^ 2)]
          exact mul_le_mul_of_nonneg_left (by linarith [hw.1]) hr2_pos.le
        exact h1.trans hDb
      refine ⟨hρΩ_sub hcb, hF1_ge, ?_⟩
      dsimp only [Φ, shootingPhi, ε, lam, y, F₁, F₂, nullclineField, slowNumerator]
      field_simp [ne_of_gt hr_pos]
      ring
    have hC3 : ∀ L ∈ Icc (-M) M, ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
        (Icc (-δ) δ ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
      intro L hL
      let lam := r ^ 2 * L
      let ε := r ^ 2
      let dom := Icc (-δ) δ ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4)
      have hl := hlam_cc L hL
      have hc_φx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, (lam, ε))) p.1) dom :=
        (hφ_x_cd.continuousOn.comp (continuousOn_fst.prodMk continuousOn_const)
          fun ⟨x, _⟩ ⟨hx, _⟩ ↦ mem_ball_prod3_of_lt hδ_lt hx hl hr2_cc).congr
          fun ⟨x, _⟩ ⟨hx, _⟩ ↦ hφ_x_eq (x, (lam, ε)) (mem_ball_prod3_of_lt hδ_lt hx hl hr2_cc)
      let emb_y : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
        fun p ↦ ((p.1, φ (p.1, (lam, ε)) - ε * (1 / 2 + p.2)), (lam, ε))
      have hc_φ : ContinuousOn (fun p : ℝ × ℝ ↦ φ (p.1, (lam, ε))) dom :=
        hφ_cd.continuousOn.comp (continuousOn_fst.prodMk continuousOn_const)
          fun ⟨x, _⟩ ⟨hx, _⟩ ↦ mem_ball_prod3_of_lt hδ_lt hx hl hr2_cc
      have hc_emb : ContinuousOn emb_y dom :=
        (continuousOn_fst.prodMk
          (hc_φ.sub (continuousOn_const.mul (continuousOn_const.add continuousOn_snd)))).prodMk
          continuousOn_const
      have hm_emb : MapsTo emb_y dom Ω := fun ⟨x, v⟩ ⟨hx, hv⟩ ↦ (hC8 x hx v hv L hL).1
      have hF1_ne : ∀ p ∈ dom, nullclineField h₁ h₂ h₃ (emb_y p) ≠ 0 :=
        fun ⟨x, v⟩ ⟨hx, hv⟩ ↦ by
          have hge : (1 / 8 : ℝ) * r ^ 2 ≤ nullclineField h₁ h₂ h₃ (emb_y (x, v)) :=
            (hC8 x hx v hv L hL).2.1
          linarith
      exact (hc_φx.sub ((continuousOn_const.mul (hQraw_cd.continuousOn.comp hc_emb hm_emb)).div
        (hG_cd.continuousOn.comp hc_emb hm_emb) hF1_ne)).sub
        ((continuousOn_const.mul continuousOn_fst).mul continuousOn_snd)
    have hC4 := shootingPhi_param_lip (C_M := C_M) hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_pos hδ_lt hr_pos
      hLφ_nn hLQraw_nn hLGy_nn hBQ_nn
      ((le_max_left _ _).trans (le_max_right _ _))
      hr2_cc hlam_cc hφ_G0 hφ_in hseg_cb hφ_x_eq hLip_φ hLip_φx hLip_Qraw hLip_Gy
      hD_bounds hBQ_bound
    have hC7_raw := shootingPhi_zero_jet hΩ hρΩ_sub hh₁ hh₂ hh₃ hδ_lt hr_pos hM
      hCj1_nn hCj2_nn hBQ_nn hLGy_nn hr2_cc hlam_cc hφ_G0 hφ_in hseg_cb hH₀_ge hφ_x_eq
      hLip_Gy hD_bounds hBQ_bound hJet1_ft hPiece2
    have hC7 : ∀ x ∈ Icc (-δ) δ, ∀ L ∈ Icc (-M) M,
        |Φ x 0 L r - ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 + (a₁ + 2 * L + a₅) * r ^ 2)| ≤
          C_M * (|x| ^ 3 + r ^ 2 * |x| + r ^ 4) := fun x hx L hL ↦
      (hC7_raw x hx L hL).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity))
    have hC5_raw : ∀ x ∈ Icc (-δ) δ, ∀ L ∈ Icc (-M) M,
        |Φ x 0 L r| ≤ C_5 * (x ^ 2 + r ^ 2) := by
      intro x hx L hL
      have hj := hC7_raw x hx L hL
      have hx3 : |x| ^ 3 ≤ δ * x ^ 2 := by
        rw [show |x| ^ 3 = |x| * x ^ 2 by rw [← sq_abs, ← pow_succ']]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr hx) (sq_nonneg x)
      have hr2x : r ^ 2 * |x| ≤ x ^ 2 + r ^ 2 := by
        have h1 : r ^ 2 * |x| ≤ r * |x| := mul_le_mul_of_nonneg_right hr2_lt_r.le (abs_nonneg x)
        have h2 : 2 * (r * |x|) ≤ x ^ 2 + r ^ 2 := by
          linarith [sq_nonneg (|x| - r), sq_abs x]
        linarith [mul_nonneg hr_pos.le (abs_nonneg x)]
      have hr4 : r ^ 4 ≤ δ * r ^ 2 := by
        rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hr2_le_δ hr2_pos.le
      have hj' : |Φ x 0 L r -
          ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 + (a₁ + 2 * L + a₅) * r ^ 2)| ≤
          C_7 * ((δ + 1) * x ^ 2 + (1 + δ) * r ^ 2) :=
        hj.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx3 hr2x) hr4)
          hC7_nn).trans_eq (by ring))
      have ht1 := abs_add_le
        ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2) ((a₁ + 2 * L + a₅) * r ^ 2)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos hr2_pos] at ht1
      have ht2 := abs_add_le (a₁ + 2 * L) a₅
      have ht3 := abs_add_le a₁ (2 * L)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht3
      have hL_le : |L| ≤ M := abs_le.mpr hL
      have ha_le : |a₁ + 2 * L + a₅| * r ^ 2 ≤ (|a₁| + 2 * M + |a₅|) * r ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hr2_pos.le
      have htri_main := abs_add_le
        (Φ x 0 L r - ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 + (a₁ + 2 * L + a₅) * r ^ 2))
        ((3 * a₃ - a₂ - 2 * a₄ - 2 * a₅) * x ^ 2 + (a₁ + 2 * L + a₅) * r ^ 2)
      rw [sub_add_cancel] at htri_main
      have hC7d_nn : 0 ≤ C_7 * δ := mul_nonneg hC7_nn hδ_pos.le
      have h1_nn : 0 ≤ |3 * a₃ - a₂ - 2 * a₄ - 2 * a₅| := abs_nonneg _
      have h2_nn : 0 ≤ |a₁| + 2 * M + |a₅| := by positivity
      dsimp only [C_5]
      linarith [mul_nonneg h1_nn hr2_pos.le, mul_nonneg h2_nn (sq_nonneg x),
        mul_nonneg hC7d_nn hr2_pos.le, mul_nonneg hC7d_nn (sq_nonneg x)]
    have hC5 : ∀ x ∈ Icc (-δ) δ, ∀ L ∈ Icc (-M) M, |Φ x 0 L r| ≤ C_M * (x ^ 2 + r ^ 2) :=
      fun x hx L hL ↦ (hC5_raw x hx L hL).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
    have hC6_ord := shootingPhi_fiber_lip_ord (C_M := C_M) hΩ hρΩ_sub hh₁ hh₂ hh₃ hQraw_cd
      hδ_pos hδ_lt hr_pos hr_lt1 hM hMQy_nn hBQ_nn hLGy_nn hLQraw_nn hCφx_nn hLφx_nn
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
      hr2_cc hlam_cc hφ_G0 hφ_in hseg_cb hGy_seg hφ_x_eq hLip_φx hLip_Qraw hLip_Gy hSup_Qy
      hD_bounds hBQ_bound hJet_φx hC5_raw
    have hC6 : ∀ x ∈ Icc (-δ) δ, ∀ v₁ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
        ∀ v₂ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Icc (-M) M,
          |Φ x v₁ L r - Φ x v₂ L r| ≤
            C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v₁| |v₂|) * |v₁ - v₂| := by
      intro x hx v₁ hv₁ v₂ hv₂ L hL
      rcases le_total v₁ v₂ with hle | hge
      · rw [abs_sub_comm (Φ x v₁ L r), abs_sub_comm v₁ v₂, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hC6_ord x hx L hL v₁ hv₁ v₂ hv₂ hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_comm |v₁| |v₂|]
        exact hC6_ord x hx L hL v₂ hv₂ v₁ hv₁ hge
    exact ⟨hr2_cc, hlam_cc, hC3, hC4, hC5, hC6, hC7, hC8⟩

/-! ### Canonical Polynomial Witnesses and Hypothesis-Sharpness Counterexamples -/

/-- **Exact Polynomial Evaluation on the Canonical Krupa--Szmolyan Normal Form**: when
$h_1 = h_2 = h_4 = h_5 = 1$ and $h_3 = h_6 = 0$ on $\mathbb{R}^4$, there exist $\delta > 0$,
$\varphi$, and $\Phi$ satisfying `Dynamics.exists_canardNullclineRoot_and_jet` with exact formulas
$\varphi(x, (\lambda, \varepsilon)) = x^2$, $\Phi(x, v, L, r) = (r^2 L - 4 x v^2) / (1/2 + v)$, and
$\Phi(x, 0, L, r) = 2 L r^2$. -/
theorem canardNullclineRoot_canonical_unique_and_jet :
    ∃ δ > (0 : ℝ), ∃ φ : ℝ × (ℝ × ℝ) → ℝ, ∃ Φ : ℝ → ℝ → ℝ → ℝ → ℝ,
      ContDiffOn ℝ 3 φ (Set.Ioo (-δ) δ ×ˢ (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) δ)) ∧
      (∀ x ∈ Set.Ioo (-δ) δ, ∀ lam ∈ Set.Icc (-δ) δ, ∀ ε ∈ Set.Icc (-δ) δ,
        φ (x, (lam, ε)) = x ^ 2) ∧
      (∀ M ≥ (1 : ℝ), ∃ r₁ ∈ Set.Ioo 0 δ, ∀ r ∈ Set.Ioo 0 r₁,
        ∀ x ∈ Set.Ioo (-δ) δ, ∀ v ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Set.Icc (-M) M,
          Φ x v L r = (r ^ 2 * L - 4 * x * v ^ 2) / (1 / 2 + v) ∧
          Φ x 0 L r = 2 * L * r ^ 2) := by
  obtain ⟨δ, hδ, _, _, φ, Φ, _, hφ_cd, hφ_eq, hM_all⟩ :=
    exists_canardNullclineRoot_and_jet (Ω := Set.univ)
      (h₁ := fun _ ↦ 1) (h₂ := fun _ ↦ 1) (h₃ := fun _ ↦ 0)
      (h₄ := fun _ ↦ 1) (h₅ := fun _ ↦ 1) (h₆ := fun _ ↦ 0)
      isOpen_univ trivial contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const rfl rfl rfl rfl rfl
  have hφ_sq : ∀ x ∈ Icc (-δ) δ, ∀ lam ∈ Icc (-δ) δ, ∀ ε ∈ Icc (-δ) δ,
      φ (x, (lam, ε)) = x ^ 2 := fun x hx lam hl ε he ↦ by linarith [(hφ_eq x hx lam hl ε he).2]
  refine ⟨δ, hδ, φ, Φ, hφ_cd,
    fun x hx lam hl ε he ↦ hφ_sq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩ lam hl ε he, fun M hM ↦ ?_⟩
  obtain ⟨r₁, hr₁, _, _, hr_all⟩ := hM_all M hM
  refine ⟨r₁, hr₁, fun r hr x hx v hv L hL ↦ ?_⟩
  have hx_cc : x ∈ Icc (-δ) δ := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  obtain ⟨hr2_cc, hlam_cc, _, _, _, _, _, hC8⟩ := hr_all r hr
  have hl_cc := hlam_cc L hL
  have hderiv_φ : deriv (fun s ↦ φ (s, (r ^ 2 * L, r ^ 2))) x = 2 * x := by
    have hev : (fun s ↦ φ (s, (r ^ 2 * L, r ^ 2))) =ᶠ[𝓝 x] (fun s ↦ s ^ 2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦
        hφ_sq s ⟨le_of_lt hs.1, le_of_lt hs.2⟩ _ hl_cc _ hr2_cc
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using (hasDerivAt_id x).fun_pow 2
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hr_ne : r ≠ 0 := ne_of_gt hr.1
  have hΦ_w : ∀ w ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      Φ x w L r = (r ^ 2 * L - 4 * x * w ^ 2) / (1 / 2 + w) := by
    intro w hw
    have hw_ne : 1 / 2 + w ≠ 0 := ne_of_gt (by linarith [hw.1])
    have hid : deriv (fun s ↦ φ (s, (r ^ 2 * L, r ^ 2))) x -
        r ^ 2 * ((4 * x * w + Φ x w L r) / r ^ 2) =
        (r ^ 2 * (x * 1 - r ^ 2 * L * 1 + (φ (x, (r ^ 2 * L, r ^ 2)) - r ^ 2 * (1 / 2 + w)) * 0)) /
        (-(φ (x, (r ^ 2 * L, r ^ 2)) - r ^ 2 * (1 / 2 + w)) * 1 + x ^ 2 * 1 + r ^ 2 * 0) :=
      (hC8 x hx_cc w hw L hL).2.2
    rw [hderiv_φ, hφ_sq x hx_cc _ hl_cc _ hr2_cc] at hid
    have hlhs : 2 * x - r ^ 2 * ((4 * x * w + Φ x w L r) / r ^ 2) =
        2 * x - 4 * x * w - Φ x w L r := by
      field_simp [hr_ne]
      ring
    have hden : -(x ^ 2 - r ^ 2 * (1 / 2 + w)) * 1 + x ^ 2 * 1 + r ^ 2 * 0 =
        r ^ 2 * (1 / 2 + w) := by ring
    have hnum : r ^ 2 * (x * 1 - r ^ 2 * L * 1 + (x ^ 2 - r ^ 2 * (1 / 2 + w)) * 0) =
        r ^ 2 * (x - r ^ 2 * L) := by ring
    rw [hlhs, hden, hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hr_ne)] at hid
    have h1 : Φ x w L r = 2 * x - 4 * x * w - (x - r ^ 2 * L) / (1 / 2 + w) := by linarith
    rw [h1, eq_div_iff hw_ne, sub_mul, div_mul_cancel₀ _ hw_ne]
    ring
  exact ⟨hΦ_w v hv, (hΦ_w 0 ⟨by norm_num, by norm_num⟩).trans (by ring)⟩

/-- **Sharpness of the Transverse Fold Hypothesis ($h_1(0) = 1$)**: when $h_1 \equiv 0$,
$h_2 \equiv 1$, and $h_3 \equiv 0$, no $\delta > 0$ and $\varphi$ solve the fast-nullcline equation
$-\varphi h_1 + x^2 h_2 + \varepsilon h_3 = 0$ on $[-\delta, \delta]^3$. -/
theorem not_exists_canardNullclineRoot_of_h1_zero :
    ¬ ∃ δ > (0 : ℝ), ∃ φ : ℝ × (ℝ × ℝ) → ℝ,
      ∀ x ∈ Set.Icc (-δ) δ, ∀ lam ∈ Set.Icc (-δ) δ, ∀ ε ∈ Set.Icc (-δ) δ,
        -φ (x, (lam, ε)) * (0 : ℝ) + x ^ 2 * (1 : ℝ) + ε * (0 : ℝ) = 0 := by
  rintro ⟨δ, hδ, φ, hφ⟩
  have heq := hφ (δ / 2) ⟨by linarith, by linarith⟩ 0 ⟨by linarith, by linarith⟩
    0 ⟨by linarith, by linarith⟩
  nlinarith [sq_pos_of_pos (half_pos hδ)]

/-- **Sharpness of the Folded-Equilibrium Hypothesis ($h_3(0) = 0$)**: when $h_1 = h_2 = h_4 = h_5
= h_6 = 1$ and $h_3 \equiv 1$ ($a_1 = a_2 = a_3 = a_4 = 0$, $a_5 = 1$), the unique fast-nullcline
root is $\varphi(x, (\lambda, \varepsilon)) = x^2 + \varepsilon$, and along
$y = \varphi(x, (r^2 L, r^2)) - r^2 / 2$ at $x = 0, L = 0$ the exact shooting defect equals
$-r^2 = -a_5 r^2$, violating the $+a_5 r^2 + O(r^4)$ jet formula. -/
theorem not_canardJet_formula_of_h3_one :
    let φ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ q.1 ^ 2 + q.2.2
    let Φ_h3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun x v L r ↦
      let lam := r ^ 2 * L
      let ε := r ^ 2
      let y := φ (x, (lam, ε)) - ε * (1 / 2 + v)
      deriv (fun s ↦ φ (s, (lam, ε))) x - (ε * (x - lam + y)) / (-y + x ^ 2 + ε) - 4 * x * v
    (∀ x lam ε : ℝ, -φ (x, (lam, ε)) + x ^ 2 + ε = 0) ∧
    (∀ r ≠ (0 : ℝ), Φ_h3 0 0 0 r = -r ^ 2) ∧
    ¬ (∃ r₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioo 0 r₁,
        |Φ_h3 0 0 0 r - (1 : ℝ) * r ^ 2| ≤ C * r ^ 4) := by
  intro φ Φ_h3
  have hΦ_eval : ∀ r ≠ (0 : ℝ), Φ_h3 0 0 0 r = -r ^ 2 := by
    intro r hr
    have hd : deriv (fun s : ℝ ↦ s ^ 2 + r ^ 2) 0 = 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + r ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 + 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).fun_pow 2).fun_add (hasDerivAt_const 0 (r ^ 2))
      exact h1.deriv.trans (by norm_num)
    dsimp only [Φ_h3, φ]
    rw [hd]
    field_simp [hr]
    ring
  refine ⟨fun x lam ε ↦ by ring, hΦ_eval, ?_⟩
  rintro ⟨r₁, hr₁, C, hC, hbound⟩
  let r : ℝ := min 1 (min (r₁ / 2) (1 / C))
  have hr_pos : 0 < r := lt_min zero_lt_one (lt_min (half_pos hr₁) (div_pos zero_lt_one hC))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_lt : r < r₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
  have hr_invC : r ≤ 1 / C := (min_le_right _ _).trans (min_le_right _ _)
  have hr_C : C * r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hr_invC
  have hb := hbound r ⟨hr_pos, hr_lt⟩
  rw [hΦ_eval r (ne_of_gt hr_pos), show -r ^ 2 - (1 : ℝ) * r ^ 2 = -(2 * r ^ 2) by ring,
    abs_neg, abs_of_pos (by positivity)] at hb
  have hCr2 : C * r ^ 2 ≤ 1 := by nlinarith [hr_pos, hr_le1]
  have hCr4 : C * r ^ 4 ≤ r ^ 2 := by
    rw [show C * r ^ 4 = (C * r ^ 2) * r ^ 2 by ring]
    exact mul_le_of_le_one_left (sq_pos_of_pos hr_pos).le hCr2
  linarith [sq_pos_of_pos hr_pos]

end Dynamics
