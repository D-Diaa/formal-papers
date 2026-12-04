module

public import PaperLib.Analysis.Variational.Constrained.Defs

import PaperLib.Analysis.Variational.Constrained.Deformation
import PaperLib.Analysis.Variational.Constrained.LocalDeformation
import PaperLib.Analysis.Variational.Constrained.SecondOrderDeformation
import PaperLib.Analysis.Variational.Constrained.Transport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Second-Order Minimax Principle on $S_\mu$

Quantitative second-order minimax theorem (following Fang--Ghoussoub 1994 and
Borthwick--Chang--Jeanjean--Soave 2024) on the Hilbert constraint manifold
$S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

For a $C^2$ functional $\phi : E \to \mathbb{R}$ whose first and second Fr\'echet derivatives are
$\alpha$-H\"older continuous on bounded balls ($\alpha \in (0, 1]$), a homotopy-stable family
$\mathcal{F}$ of dimension $n$ on $S_\mu$ with boundary $B$ satisfying
$\sup_B \phi < c \coloneqq \inf_{A \in \mathcal{F}} \sup_A \phi$, and any exponent
$\alpha_1 \in (0, \alpha / (2(\alpha + 2))]$, for every sufficiently small $\varepsilon > 0$ any
member $A \in \mathcal{F}$ with $\sup_A \phi \le c + \varepsilon$ and
$\{u \in A \mid c - \varepsilon \le \phi(u)\} \subseteq B(0, R - 1)$ contains a near-critical
point $u \in A \cap S_\mu$ with $c - \varepsilon \le \phi(u) \le c + \varepsilon$,
$\|\phi'|_{S_\mu}(u)\| \le 3\varepsilon^{\alpha_1}$, and approximate Morse index
$\tilde{m}_{\varepsilon^{\alpha_1}}(u) \le n$.

## Main declarations

- `ConstrainedVariational.exists_nearCritical_approxMorseIndex_le`.
-/

public section

open Filter Function Metric Set Topology
open scoped InnerProductSpace Topology

namespace ConstrainedVariational

/-! ### Quantitative gradient regularity and parameter scaling helpers -/

section MinimaxHelpers

private lemma isHolderGradHessOn_min_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {R α : ℝ} (hR : 1 < R) (hHol : IsHolderGradHessBounded φ α) :
    ∃ M' > 0, ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M' * ‖u₁ - u₂‖ ^ (min α (1 / 2)) ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤
        M' * ‖u₁ - u₂‖ ^ (min α (1 / 2)) := by
  obtain ⟨M, hM, hbound⟩ := hHol R (by linarith)
  set α' : ℝ := min α (1 / 2)
  refine ⟨M * (2 * R) ^ (α - α'), mul_pos hM (Real.rpow_pos_of_pos (by linarith) _),
    fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  by_cases heq : u₁ = u₂
  · subst heq
    have hnn : 0 ≤ M * (2 * R) ^ (α - α') * ‖(0 : E)‖ ^ α' := by positivity
    exact ⟨by simpa using hnn, by simpa using hnn⟩
  · have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hlt1 : ‖u₁‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu₁
    have hlt2 : ‖u₂‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu₂
    have hrpow_le : ‖u₁ - u₂‖ ^ (α - α') ≤ (2 * R) ^ (α - α') :=
      Real.rpow_le_rpow hpos.le ((norm_sub_le u₁ u₂).trans (by linarith))
        (sub_nonneg.mpr (min_le_left _ _))
    have hmain : M * ‖u₁ - u₂‖ ^ α ≤ M * (2 * R) ^ (α - α') * ‖u₁ - u₂‖ ^ α' := by
      rw [show ‖u₁ - u₂‖ ^ α = ‖u₁ - u₂‖ ^ (α - α') * ‖u₁ - u₂‖ ^ α' by
        rw [← Real.rpow_add hpos, sub_add_cancel], mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hpos.le _)) hM.le
    exact ⟨(hbound u₁ hu₁ u₂ hu₂).1.trans hmain, (hbound u₁ hu₁ u₂ hu₂).2.trans hmain⟩

private lemma norm_tangentialProj_sub_le_on_ball
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) (hι_norm : ‖ι‖ ≤ 1) {R μ : ℝ} (hR : 1 < R) (hμ : 0 < μ)
    {a b : E} (ha : a ∈ Metric.ball 0 R ∩ constraintManifold ι μ)
    (hb : b ∈ Metric.ball 0 R ∩ constraintManifold ι μ) (w : E) :
    ‖tangentialProj ι a w - tangentialProj ι b w‖ ≤
      (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * ‖w‖ * ‖a - b‖ := by
  let G := riemannianOperator ι
  have hR_pos : 0 < R := by linarith
  have hmG_pos : 0 < μ / R := div_pos hμ hR_pos
  have ha_lt : ‖a‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ha.1
  have hb_lt : ‖b‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hb.1
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (ne_zero_of_mem_constraintManifold hμ ha.2)
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (ne_zero_of_mem_constraintManifold hμ hb.2)
  have hGa_ub : ‖G a‖ ≤ R := (norm_riemannianOperator_apply_le hι_norm a).trans ha_lt.le
  have hGb_ub : ‖G b‖ ≤ R := (norm_riemannianOperator_apply_le hι_norm b).trans hb_lt.le
  have hGa_lb : μ / R ≤ ‖G a‖ := (div_le_div_of_nonneg_left hμ.le ha_pos ha_lt.le).trans
    (div_le_norm_riemannianOperator hμ ha.2)
  have hGb_lb : μ / R ≤ ‖G b‖ := (div_le_div_of_nonneg_left hμ.le hb_pos hb_lt.le).trans
    (div_le_norm_riemannianOperator hμ hb.2)
  have hGa_pos : 0 < ‖G a‖ := lt_of_lt_of_le hmG_pos hGa_lb
  have hGb_pos : 0 < ‖G b‖ := lt_of_lt_of_le hmG_pos hGb_lb
  have hG_diff : ‖G a - G b‖ ≤ ‖a - b‖ := by
    rw [← map_sub]
    have h1 := norm_riemannianOperator_le_one hι_norm
    exact (G.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _))
  let qa : ℝ := ⟪w, G a⟫_ℝ / ‖G a‖ ^ 2
  let qb : ℝ := ⟪w, G b⟫_ℝ / ‖G b‖ ^ 2
  have hsplit : tangentialProj ι a w - tangentialProj ι b w =
      (qb - qa) • G b + qa • (G b - G a) := by
    simp only [tangentialProj_apply, G, qa, qb]; rw [sub_smul, smul_sub]; abel
  have hq_diff : |qb - qa| ≤ (3 * R ^ 2 / (μ / R) ^ 4) * ‖w‖ * ‖a - b‖ := by
    have hnum_eq : qb - qa =
        (⟪w, G b - G a⟫_ℝ * ‖G a‖ ^ 2 + ⟪w, G a⟫_ℝ * (‖G a‖ ^ 2 - ‖G b‖ ^ 2)) /
          (‖G b‖ ^ 2 * ‖G a‖ ^ 2) := by
      dsimp only [qa, qb]; rw [inner_sub_right]; field_simp [hGa_pos.ne', hGb_pos.ne']; ring
    have h1 : |⟪w, G b - G a⟫_ℝ * ‖G a‖ ^ 2| ≤ ‖w‖ * ‖a - b‖ * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖G a‖)]
      have h_in : |⟪w, G b - G a⟫_ℝ| ≤ ‖w‖ * ‖a - b‖ :=
        (abs_real_inner_le_norm w (G b - G a)).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hG_diff) (norm_nonneg _))
      exact mul_le_mul h_in (pow_le_pow_left₀ (norm_nonneg _) hGa_ub 2)
        (sq_nonneg _) (by positivity)
    have h2 : |⟪w, G a⟫_ℝ * (‖G a‖ ^ 2 - ‖G b‖ ^ 2)| ≤ 2 * R ^ 2 * ‖w‖ * ‖a - b‖ := by
      rw [abs_mul]
      have h_in := (abs_real_inner_le_norm w (G a)).trans
        (mul_le_mul_of_nonneg_left hGa_ub (norm_nonneg _))
      have h_sq : |‖G a‖ ^ 2 - ‖G b‖ ^ 2| ≤ 2 * R * ‖a - b‖ := by
        rw [show ‖G a‖ ^ 2 - ‖G b‖ ^ 2 = (‖G a‖ + ‖G b‖) * (‖G a‖ - ‖G b‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le (G a) (G b)).trans hG_diff)
          (abs_nonneg _) (by positivity)
      exact (mul_le_mul h_in h_sq (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hden : (μ / R) ^ 4 ≤ ‖G b‖ ^ 2 * ‖G a‖ ^ 2 := by
      rw [show (μ / R) ^ 4 = (μ / R) ^ 2 * (μ / R) ^ 2 by ring]
      exact mul_le_mul (pow_le_pow_left₀ hmG_pos.le hGb_lb 2)
        (pow_le_pow_left₀ hmG_pos.le hGa_lb 2) (sq_nonneg _) (sq_nonneg _)
    rw [hnum_eq, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hGb_pos) (sq_pos_of_pos hGa_pos))]
    calc |⟪w, G b - G a⟫_ℝ * ‖G a‖ ^ 2 + ⟪w, G a⟫_ℝ * (‖G a‖ ^ 2 - ‖G b‖ ^ 2)| /
          (‖G b‖ ^ 2 * ‖G a‖ ^ 2)
        ≤ (|⟪w, G b - G a⟫_ℝ * ‖G a‖ ^ 2| + |⟪w, G a⟫_ℝ * (‖G a‖ ^ 2 - ‖G b‖ ^ 2)|) /
            (‖G b‖ ^ 2 * ‖G a‖ ^ 2) := div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ (3 * R ^ 2 * ‖w‖ * ‖a - b‖) / (μ / R) ^ 4 :=
          div_le_div₀ (by positivity) (by linarith) (pow_pos hmG_pos 4) hden
      _ = (3 * R ^ 2 / (μ / R) ^ 4) * ‖w‖ * ‖a - b‖ := by ring
  have hqa_ub : |qa| ≤ ‖w‖ * R / (μ / R) ^ 2 := by
    dsimp only [qa]; rw [abs_div, abs_of_pos (sq_pos_of_pos hGa_pos)]
    exact div_le_div₀ (by positivity)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hGa_ub (norm_nonneg _)))
      (sq_pos_of_pos hmG_pos) (pow_le_pow_left₀ hmG_pos.le hGa_lb 2)
  rw [hsplit]
  calc ‖(qb - qa) • G b + qa • (G b - G a)‖
      ≤ |qb - qa| * ‖G b‖ + |qa| * ‖G b - G a‖ := (norm_add_le _ _).trans_eq (by
          simp only [norm_smul, Real.norm_eq_abs])
    _ ≤ ((3 * R ^ 2 / (μ / R) ^ 4) * ‖w‖ * ‖a - b‖) * R + (‖w‖ * R / (μ / R) ^ 2) * ‖a - b‖ :=
        add_le_add (mul_le_mul hq_diff hGb_ub (norm_nonneg _) (by positivity))
          (mul_le_mul hqa_ub (by rw [norm_sub_rev]; exact hG_diff) (norm_nonneg _) (by positivity))
    _ = (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * ‖w‖ * ‖a - b‖ := by ring

private lemma abs_constrainedFDerivNorm_sub_le_on_ball
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) (hι_norm : ‖ι‖ ≤ 1) {R μ α' M' K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα' : α' ∈ Set.Ioc 0 (1 / 2))
    {φ : E → ℝ}
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M' * ‖u₁ - u₂‖ ^ α')
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ, ‖fderiv ℝ φ u‖ ≤ K)
    {u v : E} (hu : u ∈ Metric.ball 0 R ∩ constraintManifold ι μ)
    (hv : v ∈ Metric.ball 0 R ∩ constraintManifold ι μ) (hdist : ‖u - v‖ ≤ 1) :
    |constrainedFDerivNorm ι φ u - constrainedFDerivNorm ι φ v| ≤
      (M' + (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * K) * ‖u - v‖ ^ α' := by
  rw [← norm_constrainedGrad_eq_constrainedFDerivNorm hμ φ hu.2,
    ← norm_constrainedGrad_eq_constrainedFDerivNorm hμ φ hv.2]
  let gE : E → E := fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ z)
  have hgE_diff : ‖gE u - gE v‖ ≤ M' * ‖u - v‖ ^ α' := by
    rw [show gE u - gE v = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ u - fderiv ℝ φ v) from
      (map_sub _ _ _).symm, LinearIsometryEquiv.norm_map]
    exact hHol u hu.1 v hv.1
  have hgE_v : ‖gE v‖ ≤ K := by rw [LinearIsometryEquiv.norm_map]; exact hK v hv
  have hL_nn : 0 ≤ 3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2 := by
    positivity [show 0 < R by linarith]
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK v hv)
  have hgrad_diff : ‖constrainedGrad ι φ u - constrainedGrad ι φ v‖ ≤
      M' * ‖u - v‖ ^ α' + (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * K * ‖u - v‖ := by
    rw [show constrainedGrad ι φ u - constrainedGrad ι φ v =
        tangentialProj ι u (gE u - gE v) +
          (tangentialProj ι u (gE v) - tangentialProj ι v (gE v))
      by simp only [constrainedGrad_def, gE, map_sub]; abel]
    have h2 : ‖tangentialProj ι u (gE v) - tangentialProj ι v (gE v)‖ ≤
        (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * K * ‖u - v‖ := by
      refine (norm_tangentialProj_sub_le_on_ball ι hι_norm hR hμ hu hv (gE v)).trans ?_
      gcongr
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_tangentialProj_apply_le ι u _).trans hgE_diff) h2)
  have hrpow_le : ‖u - v‖ ≤ ‖u - v‖ ^ α' := by
    by_cases huv : u = v
    · subst huv; simpa using Real.rpow_nonneg (norm_nonneg (0 : E)) α'
    · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
        (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) hdist (hα'.2.trans (by norm_num)))
  calc |‖constrainedGrad ι φ u‖ - ‖constrainedGrad ι φ v‖|
      ≤ M' * ‖u - v‖ ^ α' + (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * K * ‖u - v‖ :=
        (abs_norm_sub_norm_le _ _).trans hgrad_diff
    _ ≤ M' * ‖u - v‖ ^ α' +
          (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * K * ‖u - v‖ ^ α' :=
        add_le_add_right (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hL_nn hK_nn)) _
    _ = (M' + (3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2) * K) * ‖u - v‖ ^ α' := by ring

private lemma continuousOn_constrainedFDerivNorm
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContinuousOn (constrainedFDerivNorm ι φ) (constraintManifold ι μ) := by
  have hG : ContinuousOn (fun u ↦ constrainedGrad ι φ u) (constraintManifold ι μ) :=
    ((continuousOn_tangentialProj ι).mono fun u hu ↦
      riemannianOperator_ne_zero_of_mem hμ hu).clm_apply
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hφ.continuous_fderiv (by norm_num))).continuousOn
  exact hG.norm.congr fun u hu ↦ (norm_constrainedGrad_eq_constrainedFDerivNorm hμ φ hu).symm

private lemma exists_eps0_params {α' α₁ γ β₀ L_grad N c_gap : ℝ}
    (hα' : α' ∈ Set.Ioc 0 (1 / 2)) (hα₁_pos : 0 < α₁)
    (hα₁_lt : α₁ < α' / (α' + 2)) (hγ : 0 < γ) (hβ₀ : β₀ ∈ Set.Ioo 0 1)
    (hL : 0 < L_grad) (hN : 2 ≤ N) (hgap : 0 < c_gap) :
    ∃ ε₀ > 0, ∃ c_δ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      let δ := c_δ * ε ^ (α₁ / α')
      ε < 1 ∧ ε ^ α₁ ∈ Set.Ioo 0 β₀ ∧ δ ∈ Set.Ioc 0 (γ * (ε ^ α₁) ^ (1 / α')) ∧
      2 * δ < 1 ∧ L_grad * (2 * δ) ^ α' ≤ ε ^ α₁ ∧ 16 * ε / δ ≤ ε ^ α₁ ∧
      2 * ε < ε ^ α₁ * δ ^ 2 / (864 * N ^ 2) ∧ 2 * ε < c_gap := by
  let c_δ : ℝ := min ((1 / 2) * (1 / L_grad) ^ (1 / α')) (min γ (1 / 4))
  have hcδ_pos : 0 < c_δ :=
    lt_min (mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos one_pos hL) _))
      (lt_min hγ (by norm_num))
  have hprod_lt : α₁ + 2 * (α₁ / α') < 1 := by
    have h1 : α₁ * (α' + 2) < α' := (lt_div_iff₀ (by linarith [hα'.1])).mp hα₁_lt
    have h2 : α₁ + 2 * (α₁ / α') = (α₁ * (α' + 2)) / α' := by field_simp [hα'.1.ne']
    rw [h2, div_lt_one hα'.1]; exact h1
  let p₂ : ℝ := 1 - (α₁ + 2 * (α₁ / α'))
  let p₁ : ℝ := 1 - (α₁ + α₁ / α')
  have hp₂_pos : 0 < p₂ := sub_pos.mpr hprod_lt
  have hp₁_pos : 0 < p₁ := by
    have : 0 < α₁ / α' := div_pos hα₁_pos hα'.1
    dsimp only [p₁, p₂] at *; linarith
  let ε₀ : ℝ := min 1 (min (β₀ ^ (1 / α₁)) (min ((c_δ / 16) ^ (1 / p₁))
    (min ((c_δ ^ 2 / (1728 * N ^ 2)) ^ (1 / p₂)) (c_gap / 2))))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hβ₀.1 _)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (half_pos hgap))))
  refine ⟨ε₀, hε₀_pos, c_δ, hcδ_pos, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  have hε_lt1 : ε < 1 := hε_lt.trans_le (min_le_left _ _)
  have hε_pow_lt_β₀ : ε ^ α₁ < β₀ := by
    have h1 := Real.rpow_lt_rpow hε_pos.le
      (hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hα₁_pos
    rwa [← Real.rpow_mul hβ₀.1.le, one_div_mul_cancel hα₁_pos.ne', Real.rpow_one] at h1
  let δ : ℝ := c_δ * ε ^ (α₁ / α')
  have hδ_pos : 0 < δ := mul_pos hcδ_pos (Real.rpow_pos_of_pos hε_pos _)
  have hδ_le_gamma : δ ≤ γ * (ε ^ α₁) ^ (1 / α') := by
    rw [← Real.rpow_mul hε_pos.le, mul_one_div]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (Real.rpow_nonneg hε_pos.le _)
  have h2δ_lt1 : 2 * δ < 1 := by
    have hc4 : c_δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hr1 := Real.rpow_le_one hε_pos.le hε_lt1.le (div_nonneg hα₁_pos.le hα'.1.le)
    nlinarith [Real.rpow_nonneg hε_pos.le (α₁ / α')]
  have hL_bound : L_grad * (2 * δ) ^ α' ≤ ε ^ α₁ := by
    have hc : 2 * c_δ ≤ (1 / L_grad) ^ (1 / α') := by
      linarith [min_le_left ((1 / 2) * (1 / L_grad) ^ (1 / α')) (min γ (1 / 4))]
    have h2δ_le : 2 * δ ≤ (1 / L_grad) ^ (1 / α') * ε ^ (α₁ / α') := by
      simpa [δ, mul_assoc] using mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hε_pos.le _)
    calc L_grad * (2 * δ) ^ α'
        ≤ L_grad * ((1 / L_grad) ^ (1 / α') * ε ^ (α₁ / α')) ^ α' :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2δ_le hα'.1.le) hL.le
      _ = L_grad * (((1 / L_grad) ^ (1 / α')) ^ α' * (ε ^ (α₁ / α')) ^ α') := by
          rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg zero_le_one hL.le) _)
            (Real.rpow_nonneg hε_pos.le _)]
      _ = L_grad * ((1 / L_grad) * ε ^ α₁) := by
          rw [← Real.rpow_mul (div_nonneg zero_le_one hL.le), one_div_mul_cancel hα'.1.ne',
            Real.rpow_one, ← Real.rpow_mul hε_pos.le, div_mul_cancel₀ _ hα'.1.ne']
      _ = ε ^ α₁ := by field_simp [hL.ne']
  have h16 : 16 * ε / δ ≤ ε ^ α₁ := by
    have hp1_lt : ε ^ p₁ < c_δ / 16 := (Real.rpow_lt_rpow hε_pos.le
      (hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      hp₁_pos).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp₁_pos.ne', Real.rpow_one])
    have hsplit : ε = ε ^ p₁ * (ε ^ α₁ * ε ^ (α₁ / α')) := by
      conv_lhs => rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos]; congr 1; dsimp only [p₁]; ring
    rw [div_le_iff₀ hδ_pos]
    calc 16 * ε = (16 * ε ^ p₁) * (ε ^ α₁ * ε ^ (α₁ / α')) := by
          (conv_lhs => rw [hsplit]); ring
      _ ≤ c_δ * (ε ^ α₁ * ε ^ (α₁ / α')) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε ^ α₁ * δ := by dsimp only [δ]; ring
  have h2eps_drop : 2 * ε < ε ^ α₁ * δ ^ 2 / (864 * N ^ 2) := by
    have hp2_lt : ε ^ p₂ < c_δ ^ 2 / (1728 * N ^ 2) := (Real.rpow_lt_rpow hε_pos.le
      (hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))) hp₂_pos).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp₂_pos.ne', Real.rpow_one])
    have h2p2_lt : 2 * ε ^ p₂ < c_δ ^ 2 / (864 * N ^ 2) := by
      have : 2 * (c_δ ^ 2 / (1728 * N ^ 2)) = c_δ ^ 2 / (864 * N ^ 2) := by ring
      linarith
    have hsplit : ε = ε ^ p₂ * (ε ^ α₁ * (ε ^ (α₁ / α')) ^ 2) := by
      conv_lhs => rw [← Real.rpow_one ε]
      rw [← Real.rpow_natCast (ε ^ (α₁ / α')) 2, ← Real.rpow_mul hε_pos.le,
        ← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos]; congr 1; dsimp only [p₂]; ring
    calc 2 * ε = (2 * ε ^ p₂) * (ε ^ α₁ * (ε ^ (α₁ / α')) ^ 2) := by
          (conv_lhs => rw [hsplit]); ring
      _ < (c_δ ^ 2 / (864 * N ^ 2)) * (ε ^ α₁ * (ε ^ (α₁ / α')) ^ 2) :=
          mul_lt_mul_of_pos_right h2p2_lt (by positivity)
      _ = ε ^ α₁ * δ ^ 2 / (864 * N ^ 2) := by dsimp only [δ]; ring
  have h2eps_gap : 2 * ε < c_gap := by
    linarith [hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))]
  exact ⟨hε_lt1, ⟨Real.rpow_pos_of_pos hε_pos _, hε_pow_lt_β₀⟩, ⟨hδ_pos, hδ_le_gamma⟩,
    h2δ_lt1, hL_bound, h16, h2eps_drop, h2eps_gap⟩

private lemma exists_boundary_energy_gap
    {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : E →L[ℝ] H} {μ : ℝ} {n : ℕ} {c : ℝ} {φ : E → ℝ} {B : Set E} {F : Set (Set E)}
    (hφ : Continuous φ) (hF : HomotopyStableFamily ι μ n B F)
    (hB_lt : ∀ b ∈ B, φ b < c) :
    ∃ c_gap > 0, ∀ b ∈ B, φ b ≤ c - c_gap := by
  by_cases hB_empty : B = ∅
  · exact ⟨1, zero_lt_one, fun b hb ↦ by simp [hB_empty] at hb⟩
  · obtain ⟨_, D₀, η₀, hD_comp, hD₀_closed, hsub, hη₀_cont, rfl, _⟩ := hF
    have : CompactSpace D₀ := isCompact_iff_compactSpace.mp
      (hD_comp.of_isClosed_subset hD₀_closed hsub)
    obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := (isCompact_range hη₀_cont).exists_isMaxOn
      (Set.nonempty_iff_ne_empty.mpr hB_empty) hφ.continuousOn
    exact ⟨c - φ b₀, sub_pos.mpr (hB_lt b₀ hb₀_mem), fun b hb ↦ by
      have hmax : φ b ≤ φ b₀ := hb₀_max hb; linarith⟩

end MinimaxHelpers

/-! ### Quantitative second-order minimax theorem on $S_\mu$ -/

section SecondOrderMinimaxTheorem

/-- Quantitative second-order minimax principle on the constraint manifold $S_\mu$: given real
Hilbert spaces $E, H$, an injective continuous linear map $\iota : E \to_L H$ with
$\|\iota\| \le 1$, parameters $n \in \mathbb{N}$, $R > 1$, $\mu > 0$, $\alpha \in (0, 1]$,
$\alpha_1 \in (0, \alpha / (2(\alpha + 2))]$, $c \in \mathbb{R}$, a $C^2$ functional
$\phi : E \to \mathbb{R}$ whose first and second Fr\'echet derivatives are $\alpha$-H\"older
continuous on every bounded ball (`IsHolderGradHessBounded φ α`), and an $n$-dimensional
homotopy-stable family $\mathcal{F}$ on $S_\mu$ with boundary $B$ whose members are nonempty and
satisfy $\inf_{A \in \mathcal{F}} \sup_A \phi = c$ (with $\{\sup_A \phi \mid A \in \mathcal{F}\}$
bounded below) and $\phi(b) < c$ for all $b \in B$, there exists $\varepsilon_0 > 0$ such that
for every $\varepsilon \in (0, \varepsilon_0)$ and every $A \in \mathcal{F}$ with
$\phi(u) \le c + \varepsilon$ on $A$ and $\{u \in A \mid c - \varepsilon \le \phi(u)\} \subseteq
B(0, R - 1)$, there exists $u \in A \cap S_\mu$ satisfying $c - \varepsilon \le \phi(u) \le
c + \varepsilon$, $\|\phi'|_{S_\mu}(u)\| \le 3 \varepsilon^{\alpha_1}$, and
$\tilde{m}_{\varepsilon^{\alpha_1}}(u) \le n$. -/
theorem exists_nearCritical_approxMorseIndex_le
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {n : ℕ} {R μ α α₁ c : ℝ} {φ : E → ℝ} {B : Set E} {F : Set (Set E)}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1)
    (hα₁ : α₁ ∈ Set.Ioc 0 (α / (2 * (α + 2))))
    (hφ : ContDiff ℝ 2 φ) (hHol : IsHolderGradHessBounded φ α)
    (hF : HomotopyStableFamily ι μ n B F)
    (hA_ne : ∀ A ∈ F, A.Nonempty)
    (hBdd : BddBelow ((fun A ↦ sSup (φ '' A)) '' F))
    (hc : c = sInf ((fun A ↦ sSup (φ '' A)) '' F))
    (hB_lt : ∀ b ∈ B, φ b < c) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A ∈ F,
      (∀ u ∈ A, φ u ≤ c + ε) →
      ({u ∈ A | c - ε ≤ φ u} ⊆ Metric.ball 0 (R - 1)) →
      ∃ u ∈ A ∩ constraintManifold ι μ,
        c - ε ≤ φ u ∧ φ u ≤ c + ε ∧
        constrainedFDerivNorm ι φ u ≤ 3 * ε ^ α₁ ∧
        approxMorseIndex ι φ u (ε ^ α₁) ≤ n := by
  classical
  set α' : ℝ := min α (1 / 2)
  have hα' : α' ∈ Set.Ioc 0 (1 / 2) := ⟨lt_min hα.1 (by norm_num), min_le_right _ _⟩
  have hα₁_lt : α₁ < α' / (α' + 2) := by
    dsimp only [α']
    by_cases hle : α ≤ 1 / 2
    · rw [min_eq_left hle]
      have hpos : 0 < α / (2 * (α + 2)) := div_pos hα.1 (by linarith [hα.1])
      have hhalf : α / (2 * (α + 2)) = (α / (α + 2)) / 2 := by field_simp
      linarith [hα₁.2]
    · push Not at hle; rw [min_eq_right hle.le]
      have h1 : α / (2 * (α + 2)) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by linarith [hα.1]) (by norm_num)]; linarith [hα.2]
      exact hα₁.2.trans_lt (h1.trans_lt (by norm_num))
  obtain ⟨M', hM', hHol'⟩ := isHolderGradHessOn_min_half hR hHol
  obtain ⟨K, hK_ge, hK⟩ := exists_bound_covariantHessian_fderiv_of_isHolderGradHessBounded
    ι (R := R) hμ (by linarith) hα.1.le hHol
  obtain ⟨γ, hγ, β₀, hβ₀, hdelta3_lb⟩ :=
    exists_gamma_mul_rpow_le_delta3 φ n hR hμ hα' hM' hK_ge
  obtain ⟨c_gap, hc_gap_pos, hc_gap_le⟩ := exists_boundary_energy_gap hφ.continuous hF hB_lt
  let L_proj : ℝ := 3 * R ^ 3 / (μ / R) ^ 4 + R / (μ / R) ^ 2
  let L_grad : ℝ := M' + L_proj * K
  have hL_grad_pos : 0 < L_grad := by
    have : 0 ≤ L_proj * K :=
      mul_nonneg (by positivity [show 0 < R by linarith]) (zero_le_one.trans hK_ge)
    linarith
  have hN_ge : (2 : ℝ) ≤ (latticeCoverMultiplicity n : ℝ) := by
    exact_mod_cast two_le_latticeCoverMultiplicity n
  obtain ⟨ε₀, hε₀_pos, c_δ, _, heps_prop⟩ := exists_eps0_params hα' hα₁.1 hα₁_lt hγ hβ₀
    hL_grad_pos hN_ge hc_gap_pos
  refine ⟨ε₀, hε₀_pos, fun ε hε A hA_mem hA_max hA_ball ↦ ?_⟩
  have hP := heps_prop ε hε
  set β : ℝ := ε ^ α₁
  set δ : ℝ := c_δ * ε ^ (α₁ / α')
  have hβ_mem : β ∈ Set.Ioo 0 1 := ⟨hP.2.1.1, hP.2.1.2.trans hβ₀.2⟩
  have hδ_mem : δ ∈ Set.Ioc 0 (delta3 φ n R μ α' β M' K) :=
    ⟨hP.2.2.1.1, hP.2.2.1.2.trans (hdelta3_lb β hP.2.1)⟩
  by_contra hnone; push Not at hnone
  obtain ⟨D, D₀, η₀, hD_comp, hD₀_closed, hsub, hη₀_cont, hB_eq, hF_eq⟩ := hF
  rw [hF_eq] at hA_mem
  have hD_closed : IsClosed D := hD_comp.isClosed
  obtain ⟨_, f, hf_cont, hf_mem, hf_bdry, rfl⟩ := hA_mem
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
  have hcfn_cont : Continuous (fun x : D ↦ constrainedFDerivNorm ι φ (f x)) :=
    (continuousOn_constrainedFDerivNorm ι hμ hφ).comp_continuous hf_cont hf_mem
  let T₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    Subtype.val '' {x : D | c - ε ≤ φ (f x) ∧ 3 * β < constrainedFDerivNorm ι φ (f x)}
  let T₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    Subtype.val '' {x : D | c - ε ≤ φ (f x) ∧ constrainedFDerivNorm ι φ (f x) ≤ 3 * β}
  let S_ge : Set D := {x : D | c - ε ≤ φ (f x) ∧ 3 * β ≤ constrainedFDerivNorm ι φ (f x)}
  have hT₂_comp : IsCompact T₂ :=
    ((isClosed_le continuous_const (hφ.continuous.comp hf_cont)).inter
      (isClosed_le hcfn_cont continuous_const)).isCompact.image continuous_subtype_val
  have hclT₁_ge : closure T₁ ⊆ Subtype.val '' S_ge := closure_minimal
    (by rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨x, ⟨hx1, hx2.le⟩, rfl⟩)
    (hD_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_le continuous_const (hφ.continuous.comp hf_cont)).inter
        (isClosed_le continuous_const hcfn_cont)))
  have hdisj_T₂_D₀ : Disjoint T₂ D₀ := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx_ge, _⟩, rfl⟩ hxD₀
    have hfb : f ⟨x.1, hsub hxD₀⟩ ∈ B := by
      rw [hf_bdry ⟨x.1, hxD₀⟩, ← hB_eq]; exact ⟨⟨x.1, hxD₀⟩, rfl⟩
    have hlt : φ (f ⟨x.1, hsub hxD₀⟩) < c - 2 * ε :=
      (hc_gap_le _ hfb).trans_lt (by linarith [hP.2.2.2.2.2.2.2])
    have hx_ge' : c - ε ≤ φ (f ⟨x.1, hsub hxD₀⟩) := by convert hx_ge using 2
    linarith [hε.1]
  have hν_ex : ∃ ν > 0, ∀ x : D₀, x.1 ∉ openNbhd T₂ ν := by
    by_cases hT₂_empty : T₂ = ∅
    · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hT₂_empty] at hx⟩
    · obtain ⟨ν, hν_pos, hν_disj⟩ := exists_radius_closure_openNbhd_disjoint
        (Set.nonempty_iff_ne_empty.mpr hT₂_empty) hT₂_comp hD₀_closed hdisj_T₂_D₀
      exact ⟨ν, hν_pos, fun x hx ↦ hν_disj x.1 (subset_closure hx) x.2⟩
  obtain ⟨ν, hν_pos, hν_disj⟩ := hν_ex
  have hT₂_ball : ∀ x : D, x.1 ∈ T₂ → f x ∈ Metric.ball 0 (R - 1) := by
    rintro x ⟨y, ⟨hy_ge, _⟩, hyx⟩
    have heq : x = y := Subtype.ext hyx.symm; subst heq; exact hA_ball ⟨⟨x, rfl⟩, hy_ge⟩
  have hT₂_W : ∀ y : D, y.1 ∈ T₂ → ∃ W : Submodule ℝ E, W ≤ tangentSubspace ι (f y) ∧
      ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ W ∧
      ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ (f y) w w < -β * ‖w‖ ^ 2 := by
    rintro y ⟨x, ⟨hx_ge, hx_le⟩, hxy⟩
    have heq : y = x := Subtype.ext hxy.symm; subst heq
    have hnot : ¬ approxMorseIndex ι φ (f y) β ≤ (n : ℕ∞) := fun hm ↦
      (hnone (f y) ⟨⟨y, rfl⟩, hf_mem y⟩ hx_ge (hA_max (f y) ⟨y, rfl⟩) hx_le).not_ge hm
    rw [approxMorseIndex_le_iff] at hnot; push Not at hnot
    obtain ⟨W, _, hW_le, hW_neg, hW_rank⟩ := hnot
    have hrank_nat : n + 1 ≤ Module.finrank ℝ W := by
      have : ¬ Module.finrank ℝ W ≤ n := fun hle ↦ hW_rank.not_ge (by exact_mod_cast hle)
      omega
    exact ⟨W, hW_le, by rw [← Module.finrank_eq_rank ℝ W]; exact_mod_cast hrank_nat, hW_neg⟩
  obtain ⟨g, hg_cont, hg_mem, hg_fix, hg_decr, hg_drop, hg_disp⟩ :=
    exists_global_secondOrderDeformation ι hι_inj hι_norm hR hμ
      ⟨hα'.1, hα'.2.trans (by norm_num)⟩ hβ_mem hM' hK_ge hφ hHol' hK hD_closed
      (Subtype.coe_image_subset D _) hT₂_comp hf_cont hf_mem hT₂_ball hT₂_W hδ_mem hν_pos
  have hg_bdry : ∀ x : D₀, g ⟨x.1, hsub x.2⟩ = η₀ x := fun x ↦ by
    rw [hg_fix ⟨x.1, hsub x.2⟩ (hν_disj x), hf_bdry x]
  let K₃_D : Set D := {x : D | x.1 ∈ closure T₁ ∧ c - ε ≤ φ (g x)}
  let K₃ : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' K₃_D
  have hK₃_comp : IsCompact K₃ := ((isClosed_closure.preimage continuous_subtype_val).inter
    (isClosed_le continuous_const (hφ.continuous.comp hg_cont))).isCompact.image
    continuous_subtype_val
  have hK₃_val : ∀ x : D, x.1 ∈ K₃ → φ (g x) ≤ c + ε := by
    rintro x ⟨y, _, hyx⟩
    have heq : x = y := Subtype.ext hyx.symm; subst heq
    exact (hg_decr x).trans (hA_max (f x) ⟨x, rfl⟩)
  have hK₃_grad : ∀ x : D, x.1 ∈ K₃ →
      ∀ u ∈ Metric.ball (g x) (2 * (δ / 2)) ∩ constraintManifold ι μ,
        c - 2 * ε ≤ φ u → φ u ≤ c + 2 * ε →
        8 * ε / (δ / 2) ≤ constrainedFDerivNorm ι φ u := by
    rintro x ⟨y, hy, hyx⟩ u ⟨hu_ball, hu_mem⟩ _ _
    have heq : x = y := Subtype.ext hyx.symm; subst heq
    obtain ⟨z, ⟨hz_ge, hz_cfn⟩, hzx⟩ := hclT₁_ge hy.1
    have heq2 : x = z := Subtype.ext hzx.symm; subst heq2
    have hfx_ball_R1 : f x ∈ Metric.ball (0 : E) (R - 1) := hA_ball ⟨⟨x, rfl⟩, hz_ge⟩
    have hu_g : ‖u - g x‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm, show 2 * (δ / 2) = δ by ring] using hu_ball
    have hu_f_lt : ‖u - f x‖ < 2 * δ :=
      ((norm_add_le (u - g x) (g x - f x)).trans_eq' (by rw [sub_add_sub_cancel])).trans_lt
        (by linarith [hg_disp x, hP.2.2.1.1])
    have hu_R : u ∈ Metric.ball (0 : E) R := by
      have hfx_norm : ‖f x‖ < R - 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hfx_ball_R1
      rw [Metric.mem_ball, dist_zero_right]
      linarith [(norm_add_le (u - f x) (f x)).trans_eq' (by rw [sub_add_cancel]),
        hu_f_lt.trans hP.2.2.2.1]
    have hdiff := abs_constrainedFDerivNorm_sub_le_on_ball ι hι_norm hR hμ hα'
      (fun u₁ hu₁ u₂ hu₂ ↦ (hHol' u₁ hu₁ u₂ hu₂).1) (fun z hz ↦ (hK z hz).2)
      ⟨hu_R, hu_mem⟩ ⟨Metric.ball_subset_ball (by linarith) hfx_ball_R1, hf_mem x⟩
      (hu_f_lt.trans hP.2.2.2.1).le
    have hdiff_le_β : |constrainedFDerivNorm ι φ u - constrainedFDerivNorm ι φ (f x)| ≤ β :=
      hdiff.trans <| (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hu_f_lt.le hα'.1.le) hL_grad_pos.le).trans hP.2.2.2.2.1
    have h16_le : 16 * ε / δ ≤ β := hP.2.2.2.2.2.1
    rw [show 8 * ε / (δ / 2) = 16 * ε / δ by ring]
    linarith [(abs_le.mp hdiff_le_β).1, hz_cfn, h16_le, hβ_mem.1]
  obtain ⟨f_hat, hfh_cont, hfh_mem, hfh_fix, _, _, _, hfh_decr, hfh_drop⟩ :=
    exists_parametric_deformation ι hμ (hφ.of_le (by norm_num)) hD_closed
      (Subtype.coe_image_subset D K₃_D) hK₃_comp hg_cont hg_mem hε.1 (half_pos hP.2.2.1.1)
      hK₃_val hK₃_grad
  have hfh_bdry : ∀ x : D₀, f_hat ⟨x.1, hsub x.2⟩ = η₀ x := fun x ↦ by
    have hmemB : η₀ x ∈ B := hB_eq ▸ ⟨x, rfl⟩
    have hφ_le : φ (g ⟨x.1, hsub x.2⟩) ≤ c - 2 * ε := by
      rw [hg_bdry x]; linarith [hc_gap_le _ hmemB, hP.2.2.2.2.2.2.2]
    rw [hfh_fix ⟨x.1, hsub x.2⟩ hφ_le, hg_bdry x]
  have hf_hat_F : Set.range f_hat ∈ F := by
    rw [hF_eq]
    exact Set.mem_ofPred.mpr
      ⟨Set.range_subset_iff.mpr hfh_mem, f_hat, hfh_cont, hfh_mem, hfh_bdry, rfl⟩
  have hfh_le_sub : ∀ x : D, φ (f_hat x) ≤ c - ε := fun x ↦ by
    by_cases hlow : φ (f x) < c - ε
    · exact ((hfh_decr x).trans (hg_decr x)).trans hlow.le
    · push Not at hlow
      by_cases hgrad : 3 * β < constrainedFDerivNorm ι φ (f x)
      · by_cases hglow : c - ε ≤ φ (g x)
        · exact hfh_drop x ⟨x, ⟨subset_closure ⟨x, ⟨hlow, hgrad⟩, rfl⟩, hglow⟩, rfl⟩
        · push Not at hglow; exact (hfh_decr x).trans hglow.le
      · push Not at hgrad
        have hdrop := hg_drop x ⟨x, ⟨hlow, hgrad⟩, rfl⟩
        have hfx_le : φ (f x) ≤ c + ε := hA_max (f x) ⟨x, rfl⟩
        have h2eps : 2 * ε < β * δ ^ 2 / (864 * (latticeCoverMultiplicity n : ℝ) ^ 2) :=
          hP.2.2.2.2.2.2.1
        exact (hfh_decr x).trans (by linarith)
  have hsup_le : sSup (φ '' Set.range f_hat) ≤ c - ε :=
    csSup_le ((hA_ne (Set.range f_hat) hf_hat_F).image φ)
      (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact hfh_le_sub x)
  have hc_le : c ≤ sSup (φ '' Set.range f_hat) :=
    hc ▸ csInf_le hBdd ⟨Set.range f_hat, hf_hat_F, rfl⟩
  linarith [hε.1]

end SecondOrderMinimaxTheorem

end ConstrainedVariational
