module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.DaviesGauge
import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpHeatDeriv
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.TailMassDecay
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.TensorPoincare
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.WeightedPoincare
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Nash $G$-Bound and Scale-Invariant Near-Diagonal Heat-Kernel Lower Bound

Pure-proof under standard Lean axioms of the scale-invariant near-diagonal heat-kernel lower bound
$$p(t, x, y) \ge c\,R^{-d} \qquad \text{for } t \in [a\,\Phi_{\beta,\alpha}(R),
  b\,\Phi_{\beta,\alpha}(R)],\ \|x - y\| \le R,$$
valid uniformly across all tempering regimes $\beta \in [0, \infty]$ and all radii $R > 0$.

The proof implements the nonlocal Fabes–Stroock / Nash $G$-bound argument:
1. Scale-adapted on-diagonal upper bound $R^d p(t, x, y) \le C_M$ for
   $t \ge a\,\Phi_{\beta,\alpha}(R)$ and inverse scale monotonicity for $\Phi_{\beta,\alpha}$.
2. Pointwise logarithmic nonlocal energy lower bounds matching the weight-perturbation error
   bound `expWeight_error_integral_le` and the weighted nonlocal Poincaré inequality
   `weighted_nonlocal_poincare`.
3. Left-Dini Riccati differential inequality (`dini_riccati_lower`) for the weighted logarithmic
   entropy $H_\varepsilon(s) = \int \varphi_{x_0, R}(z) \log((R^d p(s, y, z) + \varepsilon) /
   M_\varepsilon)\,dz$, yielding a uniform lower bound independent of $R$ and $\varepsilon$.
4. Elementary Jensen inequality + Chapman–Kolmogorov half-step yielding the scale-invariant
   near-diagonal lower bound `exists_nearDiagonal_lower_window`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section ScaleInvAndOnDiag

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Exact right-inverse $\Phi_{\beta, \alpha}^{-1}(s)$ of the global space-time scale
`stableLikeScale β α` on $(0, \infty)$. -/
noncomputable def aronsonScaleInv (β : ℝ≥0∞) (α s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then s ^ α⁻¹ else if β = 0 then s ^ α⁻¹ else s ^ (2⁻¹ : ℝ)

lemma aronsonScaleInv_pos (β : ℝ≥0∞) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < aronsonScaleInv β α s := by
  unfold aronsonScaleInv
  split_ifs with h0 h1 hβ
  · linarith
  · exact Real.rpow_pos_of_pos hs _
  · exact Real.rpow_pos_of_pos hs _
  · exact Real.rpow_pos_of_pos hs _

lemma aronsonScale_scaleInv (β : ℝ≥0∞) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    stableLikeScale β α (aronsonScaleInv β α s) = s := by
  unfold aronsonScaleInv
  split_ifs with hs0 hs1 hβ
  · linarith
  · have hpos : 0 < s ^ α⁻¹ := Real.rpow_pos_of_pos hs _
    have hle1 : s ^ α⁻¹ ≤ 1 := Real.rpow_le_one hs.le hs1 (inv_nonneg.mpr hα.le)
    rw [stableLikeScale_of_mem_Ioc β α ⟨hpos, hle1⟩, ← Real.rpow_mul hs.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one]
  · have hs1' : 1 < s := not_le.mp hs1
    have hgt1 : 1 < s ^ α⁻¹ := Real.one_lt_rpow hs1' (inv_pos.mpr hα)
    rw [stableLikeScale_of_one_lt β α hgt1, hβ,
      stableLikeAsymptoticScale_zero_of_pos α (zero_lt_one.trans hgt1),
      ← Real.rpow_mul hs.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  · have hs1' : 1 < s := not_le.mp hs1
    have hgt1 : 1 < s ^ (2⁻¹ : ℝ) := Real.one_lt_rpow hs1' (by norm_num)
    rw [stableLikeScale_of_one_lt β α hgt1,
      stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α (zero_lt_one.trans hgt1),
      ← Real.rpow_mul hs.le, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, Real.rpow_one]

/-- Universal inverse-doubling bound for $\Phi_{\beta, \alpha}$: for $0 < \alpha < 2$ and
$M \ge 1$, $\Phi_{\beta, \alpha}(R') \le M\,\Phi_{\beta, \alpha}(R)$ implies
$R' \le M^{1/\alpha} R$. -/
lemma le_rpow_inv_mul_of_stableLikeScale_le (β : ℝ≥0∞) {α M R R' : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hM : 1 ≤ M) (hR : 0 < R) (hR' : 0 < R')
    (hscale : stableLikeScale β α R' ≤ M * stableLikeScale β α R) :
    R' ≤ M ^ α⁻¹ * R := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hM_rpow : 1 ≤ M ^ α⁻¹ := Real.one_le_rpow hM (inv_nonneg.mpr hα0.le)
  have hR'_rpow : R' ^ α ≤ stableLikeScale β α R' := by
    by_cases h1 : R' ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR', h1⟩]
    · have hgt : 1 < R' := not_le.mp h1
      rw [stableLikeScale_of_one_lt β α hgt]
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hR']
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR']
        exact Real.rpow_le_rpow_of_exponent_le hgt.le hα2.le
  by_cases hR1 : R ≤ 1
  · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩] at hscale
    have hpow : R' ^ α ≤ (M ^ α⁻¹ * R) ^ α := by
      rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hR.le, ← Real.rpow_mul hM_pos.le,
        inv_mul_cancel₀ hα0.ne', Real.rpow_one]
      exact hR'_rpow.trans hscale
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hR'.le _) hpow (inv_nonneg.mpr hα0.le)
    rw [← Real.rpow_mul hR'.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα0.ne', Real.rpow_one] at hinv
    exact hinv
  · have hRgt : 1 < R := not_le.mp hR1
    by_cases hR'1 : R' ≤ 1
    · calc R' ≤ 1 := hR'1
        _ ≤ R := hRgt.le
        _ ≤ M ^ α⁻¹ * R := le_mul_of_one_le_left hR.le hM_rpow
    · have hR'gt : 1 < R' := not_le.mp hR'1
      rw [stableLikeScale_of_one_lt β α hR'gt, stableLikeScale_of_one_lt β α hRgt] at hscale
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hR',
          stableLikeAsymptoticScale_zero_of_pos α hR] at hscale
        have hpow : R' ^ α ≤ (M ^ α⁻¹ * R) ^ α := by
          rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hR.le, ← Real.rpow_mul hM_pos.le,
            inv_mul_cancel₀ hα0.ne', Real.rpow_one]
          exact hscale
        have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hR'.le _) hpow (inv_nonneg.mpr hα0.le)
        rw [← Real.rpow_mul hR'.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα0.ne', Real.rpow_one] at hinv
        exact hinv
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR',
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR] at hscale
        have hpow : R' ^ (2 : ℝ) ≤ (M ^ (2⁻¹ : ℝ) * R) ^ (2 : ℝ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hR.le, ← Real.rpow_mul hM_pos.le,
            show (2⁻¹ : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
          exact hscale
        have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hR'.le _) hpow
          (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        rw [← Real.rpow_mul hR'.le, ← Real.rpow_mul (by positivity),
          show (2 : ℝ) * 2⁻¹ = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hinv
        have hM_exp : M ^ (2⁻¹ : ℝ) ≤ M ^ α⁻¹ :=
          Real.rpow_le_rpow_of_exponent_le hM
            ((inv_le_inv₀ (by norm_num) hα0).mpr hα2.le)
        exact hinv.trans (mul_le_mul_of_nonneg_right hM_exp hR.le)

/-- Scale-adapted on-diagonal heat-kernel upper bound: for every $a > 0$, there exists $C_M \ge 1$
such that $R^d\,p(t, x, y) \le C_M$ whenever $R > 0$ and $t \ge a\,\Phi_{\beta,\alpha}(R)$. -/
theorem heatKernel_le_onDiag_scale (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {a : ℝ} (ha : 0 < a) :
    ∃ C_M ≥ 1, ∀ {R : ℝ}, 0 < R → ∀ t ≥ a * stableLikeScale β α R,
      ∀ x y : EuclideanSpace ℝ (Fin d), R ^ d * p t x y ≤ C_M := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  by_cases hβ : β = 0
  · subst hβ
    obtain ⟨C, hC, hbd⟩ := heatKernel_le_onDiag_zero hsys
    let C_M : ℝ := max (C * a ^ (-(d : ℝ) / α)) 1
    refine ⟨C_M, le_max_right _ _, fun {R} hR t ht x y ↦ ?_⟩
    have hΦ : stableLikeScale 0 α R = R ^ α := by
      rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR]
    rw [hΦ] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hR α)) ht
    have ht_rpow : t ^ (-(d : ℝ) / α) ≤ (a * R ^ α) ^ (-(d : ℝ) / α) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos ha (Real.rpow_pos_of_pos hR α)) ht
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_nn) hα0.le)
    have hmul : R ^ d * (a * R ^ α) ^ (-(d : ℝ) / α) = a ^ (-(d : ℝ) / α) := by
      rw [Real.mul_rpow ha.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        show α * (-(d : ℝ) / α) = -(d : ℝ) by field_simp [hα0.ne'],
        ← Real.rpow_natCast R d, mul_left_comm, ← Real.rpow_add hR, add_neg_cancel,
        Real.rpow_zero, mul_one]
    calc R ^ d * p t x y
        ≤ R ^ d * (C * t ^ (-(d : ℝ) / α)) :=
          mul_le_mul_of_nonneg_left (hbd ht0 x y) (pow_nonneg hR.le d)
      _ ≤ R ^ d * (C * (a * R ^ α) ^ (-(d : ℝ) / α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_rpow hC.le) (pow_nonneg hR.le d)
      _ = C * (R ^ d * (a * R ^ α) ^ (-(d : ℝ) / α)) := by ring
      _ = C * a ^ (-(d : ℝ) / α) := by rw [hmul]
      _ ≤ C_M := le_max_left _ _
  · obtain ⟨C, hC, hbd⟩ := heatKernel_le_onDiag_twoRegime hsys
    let A_max : ℝ := max (a ^ (-(d : ℝ) / α)) (a ^ (-(d : ℝ) / 2))
    let C_M : ℝ := max (C * A_max) 1
    refine ⟨C_M, le_max_right _ _, fun {R} hR t ht x y ↦ ?_⟩
    have hΦ_pos : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
    have ht0 : 0 < t := lt_of_lt_of_le (mul_pos ha hΦ_pos) ht
    have hpow_le : ∀ {s : ℝ}, 0 < s → R ^ d * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) ≤
        A_max := by
      intro _ _
      by_cases hR1 : R ≤ 1
      · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩] at ht
        have haR : 0 < a * R ^ α := mul_pos ha (Real.rpow_pos_of_pos hR α)
        have h1 : R ^ d * t ^ (-(d : ℝ) / α) ≤ a ^ (-(d : ℝ) / α) := by
          have ht1 := Real.rpow_le_rpow_of_nonpos haR ht
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_nn) hα0.le)
          calc R ^ d * t ^ (-(d : ℝ) / α)
              ≤ R ^ d * (a * R ^ α) ^ (-(d : ℝ) / α) :=
                mul_le_mul_of_nonneg_left ht1 (pow_nonneg hR.le d)
            _ = a ^ (-(d : ℝ) / α) := by
                rw [Real.mul_rpow ha.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
                  show α * (-(d : ℝ) / α) = -(d : ℝ) by field_simp [hα0.ne'],
                  ← Real.rpow_natCast R d, mul_left_comm, ← Real.rpow_add hR, add_neg_cancel,
                  Real.rpow_zero, mul_one]
        have h2 : R ^ d * t ^ (-(d : ℝ) / 2) ≤ a ^ (-(d : ℝ) / 2) := by
          have ht2 := Real.rpow_le_rpow_of_nonpos haR ht
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_nn) (by norm_num : (0 : ℝ) ≤ 2))
          have hR_exp : R ^ ((d : ℝ) * (1 - α / 2)) ≤ 1 :=
            Real.rpow_le_one hR.le hR1 (mul_nonneg hd_nn (by linarith))
          calc R ^ d * t ^ (-(d : ℝ) / 2)
              ≤ R ^ d * (a * R ^ α) ^ (-(d : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left ht2 (pow_nonneg hR.le d)
            _ = a ^ (-(d : ℝ) / 2) * R ^ ((d : ℝ) * (1 - α / 2)) := by
                rw [Real.mul_rpow ha.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
                  ← Real.rpow_natCast R d, mul_left_comm, ← Real.rpow_add hR]
                congr 2; ring
            _ ≤ a ^ (-(d : ℝ) / 2) * 1 :=
                mul_le_mul_of_nonneg_left hR_exp (Real.rpow_nonneg ha.le _)
            _ = a ^ (-(d : ℝ) / 2) := mul_one _
        rw [mul_max_of_nonneg _ _ (pow_nonneg hR.le d)]
        exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
      · have hRgt : 1 < R := not_le.mp hR1
        rw [stableLikeScale_of_one_lt β α hRgt,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR] at ht
        have haR : 0 < a * R ^ (2 : ℝ) := mul_pos ha (Real.rpow_pos_of_pos hR 2)
        have h1 : R ^ d * t ^ (-(d : ℝ) / 2) ≤ a ^ (-(d : ℝ) / 2) := by
          have ht1 := Real.rpow_le_rpow_of_nonpos haR ht
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_nn) (by norm_num : (0 : ℝ) ≤ 2))
          calc R ^ d * t ^ (-(d : ℝ) / 2)
              ≤ R ^ d * (a * R ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left ht1 (pow_nonneg hR.le d)
            _ = a ^ (-(d : ℝ) / 2) := by
                rw [Real.mul_rpow ha.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
                  show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
                  ← Real.rpow_natCast R d, mul_left_comm, ← Real.rpow_add hR, add_neg_cancel,
                  Real.rpow_zero, mul_one]
        have h2 : R ^ d * t ^ (-(d : ℝ) / α) ≤ a ^ (-(d : ℝ) / α) := by
          have ht2 := Real.rpow_le_rpow_of_nonpos haR ht
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_nn) hα0.le)
          have hexp_np : (d : ℝ) * (1 - 2 / α) ≤ 0 := by
            have h12 : 1 ≤ 2 / α := (one_le_div hα0).mpr hα2.le
            exact mul_nonpos_of_nonneg_of_nonpos hd_nn (by linarith)
          have hR_exp : R ^ ((d : ℝ) * (1 - 2 / α)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hRgt.le hexp_np
          calc R ^ d * t ^ (-(d : ℝ) / α)
              ≤ R ^ d * (a * R ^ (2 : ℝ)) ^ (-(d : ℝ) / α) :=
                mul_le_mul_of_nonneg_left ht2 (pow_nonneg hR.le d)
            _ = a ^ (-(d : ℝ) / α) * R ^ ((d : ℝ) * (1 - 2 / α)) := by
                rw [Real.mul_rpow ha.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
                  ← Real.rpow_natCast R d, mul_left_comm, ← Real.rpow_add hR]
                congr 2; field_simp [hα0.ne']; ring
            _ ≤ a ^ (-(d : ℝ) / α) * 1 :=
                mul_le_mul_of_nonneg_left hR_exp (Real.rpow_nonneg ha.le _)
            _ = a ^ (-(d : ℝ) / α) := mul_one _
        rw [mul_max_of_nonneg _ _ (pow_nonneg hR.le d)]
        exact max_le (h2.trans (le_max_left _ _)) (h1.trans (le_max_right _ _))
    calc R ^ d * p t x y
        ≤ R ^ d * (C * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hbd ht0 x y) (pow_nonneg hR.le d)
      _ = C * (R ^ d * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2))) := by ring
      _ ≤ C * A_max := mul_le_mul_of_nonneg_left (hpow_le ht0) hC.le
      _ ≤ C_M := le_max_left _ _

end ScaleInvAndOnDiag

section ElementaryNashInequalities

private lemma two_add_sq_le_exp_add_exp_neg (u : ℝ) :
    2 + u ^ 2 ≤ Real.exp u + Real.exp (-u) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have h := hnonneg (-u) (neg_nonneg.mpr hu)
      simpa only [neg_sq, neg_neg, add_comm (Real.exp (-u))] using h
  intro x hx
  let g : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2
  let g' : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (((h1.add h2).sub_const 2).sub h3).congr_deriv (by dsimp only [g']; ring)
  have hg'_mono : MonotoneOn g' (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [(hg'_deriv t).deriv]
        have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
        have hexp1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
          rw [sq, ← Real.exp_add, add_halves]
        have hexp2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hprod : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith)
  have hg'_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g' t := fun t ht ↦ by
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]; exact hg'_mono le_rfl ht ht
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hg_deriv t).deriv]; exact hg'_nn t (interior_subset ht))
  have hg0 : g 0 = 0 := by simp [g]; norm_num
  have hgx : 0 ≤ g x := hg0 ▸ hg_mono le_rfl hx hx
  dsimp only [g] at hgx
  linarith

private lemma nash_pointwise_lower_global {a b p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    -(p + q) ≤ -(a - b) * (p / a - q / b) := by
  have hid : -(a - b) * (p / a - q / b) = p * (b / a) + q * (a / b) - (p + q) := by
    field_simp [ha.ne', hb.ne']; ring
  rw [hid]
  have h1 : 0 ≤ p * (b / a) := mul_nonneg hp (div_nonneg hb.le ha.le)
  have h2 : 0 ≤ q * (a / b) := mul_nonneg hq (div_nonneg ha.le hb.le)
  linarith

private lemma nash_pointwise_lower_small {a b p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    (1 / 2 : ℝ) * Real.sqrt (p * q) * (Real.log a - Real.log b) ^ 2 -
      ((1 / 4 : ℝ) * Real.sqrt (p * q) * (Real.log p - Real.log q) ^ 2 +
        (Real.sqrt p - Real.sqrt q) ^ 2) ≤ -(a - b) * (p / a - q / b) := by
  let x : ℝ := Real.log a - Real.log b
  let y : ℝ := Real.log p - Real.log q
  let u : ℝ := x - y / 2
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hspq : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q := Real.sqrt_mul hp.le q
  have hexp_u : Real.exp u = (a / b) * (Real.sqrt q / Real.sqrt p) := by
    have hlog_ab : Real.log (a / b) = x := Real.log_div ha.ne' hb.ne'
    have hlog_qp : Real.log (Real.sqrt q / Real.sqrt p) = -(y / 2) := by
      rw [Real.log_div hsq.ne' hsp.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le]
      dsimp only [y]; ring
    rw [show u = Real.log (a / b) + Real.log (Real.sqrt q / Real.sqrt p) by
        rw [hlog_ab, hlog_qp]; dsimp only [u]; ring,
      Real.exp_add, Real.exp_log (div_pos ha hb), Real.exp_log (div_pos hsq hsp)]
  have hexp_neg_u : Real.exp (-u) = (b / a) * (Real.sqrt p / Real.sqrt q) := by
    rw [Real.exp_neg, hexp_u]
    field_simp [ha.ne', hb.ne', hsp.ne', hsq.ne']
  have hmain_id : -(a - b) * (p / a - q / b) =
      Real.sqrt (p * q) * (Real.exp u + Real.exp (-u) - 2) - (Real.sqrt p - Real.sqrt q) ^ 2 := by
    rw [hspq, hexp_u, hexp_neg_u]
    have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
    have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    conv_lhs => rw [← hsp2, ← hsq2]
    field_simp [ha.ne', hb.ne', hsp.ne', hsq.ne']
    ring
  have hcosh : u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
    linarith [two_add_sq_le_exp_add_exp_neg u]
  have hquad : (1 / 2 : ℝ) * x ^ 2 - (1 / 4 : ℝ) * y ^ 2 ≤ u ^ 2 := by
    dsimp only [u]; nlinarith [sq_nonneg (x - y)]
  rw [hmain_id]
  have h1 := mul_le_mul_of_nonneg_left (hquad.trans hcosh) (Real.sqrt_nonneg (p * q))
  linarith

private lemma abs_log_sub_log_le_div_min {a b ε : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) :
    |Real.log a - Real.log b| ≤ ε⁻¹ * |a - b| := by
  have ha0 : 0 < a := lt_of_lt_of_le hε ha
  have hb0 : 0 < b := lt_of_lt_of_le hε hb
  suffices hmono : ∀ {u v : ℝ}, ε ≤ u → u ≤ v → Real.log v - Real.log u ≤ ε⁻¹ * (v - u) by
    rcases le_total a b with hab | hba
    · have hlog : 0 ≤ Real.log b - Real.log a :=
        sub_nonneg.mpr (Real.log_le_log ha0 hab)
      rw [abs_sub_comm, abs_of_nonneg hlog, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hmono ha hab
    · have hlog : 0 ≤ Real.log a - Real.log b :=
        sub_nonneg.mpr (Real.log_le_log hb0 hba)
      rw [abs_of_nonneg hlog, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hmono hb hba
  intro u v hu huv
  have hu0 : 0 < u := lt_of_lt_of_le hε hu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  rw [Real.log_div hv0.ne' hu0.ne'] at h1
  have h2 : v / u - 1 = u⁻¹ * (v - u) := by field_simp [hu0.ne']
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hu0 hε).mpr hu) (sub_nonneg.mpr huv))

private lemma exp_integral_expWeight_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : Integrable (fun z ↦ expWeight x₀ R z * h z) volume)
    (h2 : Integrable (fun z ↦ expWeight x₀ R z * Real.exp (h z)) volume) :
    Real.exp (∫ z, expWeight x₀ R z * h z) ≤ ∫ z, expWeight x₀ R z * Real.exp (h z) := by
  let φ := expWeight x₀ R
  let c : ℝ := ∫ z, φ z * h z
  have hφ_int : Integrable φ volume := integrable_expWeight x₀ hR
  have hφ_one : ∫ z, φ z = 1 := integral_expWeight_eq_one x₀ hR
  have hlhs_int : Integrable (fun z ↦ φ z * (1 + (h z - c))) volume := by
    have heq : (fun z ↦ φ z * (1 + (h z - c))) =
        fun z ↦ ((1 - c) * φ z) + φ z * h z := by ext z; ring
    rw [heq]
    exact (hφ_int.const_mul (1 - c)).add h1
  have hrhs_int : Integrable (fun z ↦ φ z * Real.exp (h z - c)) volume := by
    have heq : (fun z ↦ φ z * Real.exp (h z - c)) =
        fun z ↦ Real.exp (-c) * (φ z * Real.exp (h z)) := by
      ext z; rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [heq]
    exact h2.const_mul (Real.exp (-c))
  have hpt : ∀ z, φ z * (1 + (h z - c)) ≤ φ z * Real.exp (h z - c) := fun z ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (expWeight_nonneg x₀ hR z)
    linarith [Real.add_one_le_exp (h z - c)]
  have hint := integral_mono hlhs_int hrhs_int hpt
  have hlhs_eval : ∫ z, φ z * (1 + (h z - c)) = 1 := by
    have heq : (fun z ↦ φ z * (1 + (h z - c))) =
        fun z ↦ ((1 - c) * φ z) + φ z * h z := by ext z; ring
    rw [heq, integral_add (hφ_int.const_mul (1 - c)) h1, integral_const_mul, hφ_one]
    dsimp only [c]; ring
  have hrhs_eval : ∫ z, φ z * Real.exp (h z - c) =
      Real.exp (-c) * ∫ z, φ z * Real.exp (h z) := by
    have heq : (fun z ↦ φ z * Real.exp (h z - c)) =
        fun z ↦ Real.exp (-c) * (φ z * Real.exp (h z)) := by
      ext z; rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [heq, integral_const_mul]
  rw [hlhs_eval, hrhs_eval] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (Real.exp_pos c).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

end ElementaryNashInequalities

section NashRegularityAndVariance

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma mem_dirichletDomain_expWeight_div
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (x₀ y : EuclideanSpace ℝ (Fin d)) {R s ε : ℝ} (hR : 0 < R) (hs : 0 < s) (hε : 0 < ε) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ expWeight x₀ R z / (R ^ d * p s y z + ε)
    MemLp g 2 volume ∧ g ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  intro g
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hp_nn : ∀ z, 0 ≤ p s y z := fun z ↦ hp.nonneg hs y z
  obtain ⟨_, hp_dom⟩ := hsys.mem_dirichletDomain_kernel_slice hs y
  have hp_m : Measurable (p s y) := hp_dom.1
  have hφ_m : Measurable (expWeight x₀ R) := measurable_expWeight x₀ R
  have hφ_L2 : MemLp (expWeight x₀ R) 2 volume := memLp_two_expWeight x₀ hR
  have hφ_dom : expWeight x₀ R ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    expWeight_mem_dirichletDomain hsys.admissible x₀ hR
  have hu_ge : ∀ z, ε ≤ R ^ d * p s y z + ε := fun z ↦ by
    have : 0 ≤ R ^ d * p s y z := mul_nonneg (pow_nonneg hR.le d) (hp_nn z)
    linarith
  have hu_pos : ∀ z, 0 < R ^ d * p s y z + ε := fun z ↦ lt_of_lt_of_le hε (hu_ge z)
  have hg_m : Measurable g :=
    hφ_m.div ((measurable_const.mul hp_m).add measurable_const)
  have hg_L2 : MemLp g 2 volume := by
    refine (hφ_L2.const_mul ε⁻¹).mono' hg_m.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hgnn : 0 ≤ g z := div_nonneg (expWeight_nonneg x₀ hR z) (hu_pos z).le
    rw [Real.norm_of_nonneg hgnn]
    dsimp only [g]
    rw [div_eq_inv_mul]
    calc (R ^ d * p s y z + ε)⁻¹ * expWeight x₀ R z
        ≤ ε⁻¹ * expWeight x₀ R z :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hu_pos z) hε).mpr (hu_ge z))
            (expWeight_nonneg x₀ hR z)
      _ = (ε⁻¹ * expWeight x₀ R z) := rfl
  refine ⟨hg_L2, hg_m, ?_⟩
  let Mφ : ℝ := ((2 * R)⁻¹) ^ d
  let C₁ : ℝ := 2 * ε⁻¹ ^ 2
  let C₂ : ℝ := 2 * (Mφ * ε⁻¹ ^ 2 * R ^ d) ^ 2
  have hdom_int : IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        C₁ * ((expWeight x₀ R q.1 - expWeight x₀ R q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) +
        C₂ * ((p s y q.1 - p s y q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2))
      (Set.univ ×ˢ Set.univ) (volume.prod volume) :=
    (hφ_dom.2.const_mul C₁).add (hp_dom.2.const_mul C₂)
  have hg_pair_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    (((hg_m.comp measurable_fst).sub (hg_m.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff)
  refine hdom_int.mono' hg_pair_m.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hJ_nn : 0 ≤ stableLikeJumpKernel β α ψ κ q.1 q.2 :=
    stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn)]
  let a : ℝ := R ^ d * p s y q.1 + ε
  let b : ℝ := R ^ d * p s y q.2 + ε
  have ha : 0 < a := hu_pos q.1
  have hb : 0 < b := hu_pos q.2
  have hdiff : g q.1 - g q.2 =
      (expWeight x₀ R q.1 - expWeight x₀ R q.2) / a +
        expWeight x₀ R q.2 * (R ^ d * (p s y q.2 - p s y q.1)) / (a * b) := by
    have ha0 : R ^ d * p s y q.1 + ε ≠ 0 := (hu_pos q.1).ne'
    have hb0 : R ^ d * p s y q.2 + ε ≠ 0 := (hu_pos q.2).ne'
    dsimp only [g, a, b]; field_simp [ha0, hb0]; ring
  have hterm1 : |(expWeight x₀ R q.1 - expWeight x₀ R q.2) / a| ≤
      ε⁻¹ * |expWeight x₀ R q.1 - expWeight x₀ R q.2| := by
    rw [abs_div, abs_of_pos ha, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ ha hε).mpr (hu_ge q.1)) (abs_nonneg _)
  have hterm2 : |expWeight x₀ R q.2 * (R ^ d * (p s y q.2 - p s y q.1)) / (a * b)| ≤
      (Mφ * ε⁻¹ ^ 2 * R ^ d) * |p s y q.1 - p s y q.2| := by
    rw [abs_div, abs_of_pos (mul_pos ha hb), abs_mul, abs_mul,
      abs_of_nonneg (expWeight_nonneg x₀ hR q.2), abs_of_nonneg (pow_nonneg hR.le d),
      abs_sub_comm (p s y q.2), div_eq_mul_inv]
    have hab_inv : (a * b)⁻¹ ≤ ε⁻¹ ^ 2 := by
      rw [sq, ← mul_inv]
      exact (inv_le_inv₀ (mul_pos ha hb) (mul_pos hε hε)).mpr
        (mul_le_mul (hu_ge q.1) (hu_ge q.2) hε.le ha.le)
    calc expWeight x₀ R q.2 * (R ^ d * |p s y q.1 - p s y q.2|) * (a * b)⁻¹
        ≤ Mφ * (R ^ d * |p s y q.1 - p s y q.2|) * ε⁻¹ ^ 2 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right (expWeight_le x₀ hR q.2) (by positivity))
            hab_inv (by positivity) (by positivity)
      _ = (Mφ * ε⁻¹ ^ 2 * R ^ d) * |p s y q.1 - p s y q.2| := by ring
  have hsq : (g q.1 - g q.2) ^ 2 ≤
      C₁ * (expWeight x₀ R q.1 - expWeight x₀ R q.2) ^ 2 + C₂ * (p s y q.1 - p s y q.2) ^ 2 := by
    have habs : |g q.1 - g q.2| ≤
        ε⁻¹ * |expWeight x₀ R q.1 - expWeight x₀ R q.2| +
        (Mφ * ε⁻¹ ^ 2 * R ^ d) * |p s y q.1 - p s y q.2| := by
      rw [hdiff]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hsq1 : (g q.1 - g q.2) ^ 2 ≤
        (ε⁻¹ * |expWeight x₀ R q.1 - expWeight x₀ R q.2| +
          (Mφ * ε⁻¹ ^ 2 * R ^ d) * |p s y q.1 - p s y q.2|) ^ 2 := by
      rw [← sq_abs (g q.1 - g q.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
      nlinarith [sq_nonneg (u - v)]
    refine hsq1.trans ((hsq2 _ _).trans_eq ?_)
    dsimp only [C₁, C₂]; rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  calc (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ≤ (C₁ * (expWeight x₀ R q.1 - expWeight x₀ R q.2) ^ 2 +
          C₂ * (p s y q.1 - p s y q.2) ^ 2) * stableLikeJumpKernel β α ψ κ q.1 q.2 :=
        mul_le_mul_of_nonneg_right hsq hJ_nn
    _ = C₁ * ((expWeight x₀ R q.1 - expWeight x₀ R q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) +
        C₂ * ((p s y q.1 - p s y q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring

private lemma integrable_trunc_weighted_log_energy
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (x₀ y : EuclideanSpace ℝ (Fin d)) {R s ε Mε : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hε : 0 < ε) (hMε : 0 < Mε) :
    let φ := expWeight x₀ R
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.log ((R ^ d * p s y z + ε) / Mε)
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if ‖q.1 - q.2‖ ≤ R then
        Real.sqrt (φ q.1 * φ q.2) * (f q.1 - f q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2
      else 0) (volume.prod volume) := by
  intro φ f
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨_, hp_dom⟩ := hsys.mem_dirichletDomain_kernel_slice hs y
  have hp_m : Measurable (p s y) := hp_dom.1
  have hφ_m : Measurable φ := measurable_expWeight x₀ R
  have hf_m : Measurable f :=
    Real.measurable_log.comp (((measurable_const.mul hp_m).add measurable_const).div_const Mε)
  have hset_m : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖q.1 - q.2‖ ≤ R} :=
    isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const |>.measurableSet
  have hint_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if ‖q.1 - q.2‖ ≤ R then
        Real.sqrt (φ q.1 * φ q.2) * (f q.1 - f q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2
      else 0) :=
    Measurable.ite hset_m
      (((((hφ_m.comp measurable_fst).mul (hφ_m.comp measurable_snd)).sqrt).mul
        (((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)).pow_const 2)).mul
        (measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
          hsys.admissible.hasEllipticHolderJumpCoeff))
      measurable_const
  let Mφ : ℝ := ((2 * R)⁻¹) ^ d
  have hp_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (p s y q.1 - p s y q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
    simpa only [IntegrableOn, univ_prod_univ, Measure.restrict_univ] using hp_dom.2
  refine (hp_int.const_mul (Mφ * (ε⁻¹ * R ^ d) ^ 2)).mono' hint_m.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  have hJ_nn : 0 ≤ stableLikeJumpKernel β α ψ κ q.1 q.2 :=
    stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff q.1 q.2
  split_ifs with hq
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hJ_nn)]
    have hsqrt_le : Real.sqrt (φ q.1 * φ q.2) ≤ Mφ := by
      have h1 : φ q.1 * φ q.2 ≤ Mφ ^ 2 := by
        rw [sq]; exact mul_le_mul (expWeight_le x₀ hR q.1) (expWeight_le x₀ hR q.2)
          (expWeight_nonneg x₀ hR q.2) (by positivity)
      calc Real.sqrt (φ q.1 * φ q.2) ≤ Real.sqrt (Mφ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Mφ := Real.sqrt_sq (by positivity)
    have ha_ge : ε ≤ R ^ d * p s y q.1 + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs y q.1); linarith
    have hb_ge : ε ≤ R ^ d * p s y q.2 + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs y q.2); linarith
    have hf_sub : f q.1 - f q.2 =
        Real.log (R ^ d * p s y q.1 + ε) - Real.log (R ^ d * p s y q.2 + ε) := by
      dsimp only [f]
      rw [Real.log_div (lt_of_lt_of_le hε ha_ge).ne' hMε.ne',
        Real.log_div (lt_of_lt_of_le hε hb_ge).ne' hMε.ne']
      ring
    have habs : |f q.1 - f q.2| ≤ (ε⁻¹ * R ^ d) * |p s y q.1 - p s y q.2| := by
      rw [hf_sub]
      calc |Real.log (R ^ d * p s y q.1 + ε) - Real.log (R ^ d * p s y q.2 + ε)|
          ≤ ε⁻¹ * |(R ^ d * p s y q.1 + ε) - (R ^ d * p s y q.2 + ε)| :=
            abs_log_sub_log_le_div_min hε ha_ge hb_ge
        _ = ε⁻¹ * (R ^ d * |p s y q.1 - p s y q.2|) := by
            rw [show (R ^ d * p s y q.1 + ε) - (R ^ d * p s y q.2 + ε) =
                R ^ d * (p s y q.1 - p s y q.2) by ring, abs_mul,
              abs_of_nonneg (pow_nonneg hR.le d)]
        _ = (ε⁻¹ * R ^ d) * |p s y q.1 - p s y q.2| := by ring
    have hsq_le : (f q.1 - f q.2) ^ 2 ≤ (ε⁻¹ * R ^ d) ^ 2 * (p s y q.1 - p s y q.2) ^ 2 := by
      rw [← sq_abs (f q.1 - f q.2), ← sq_abs (p s y q.1 - p s y q.2), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc Real.sqrt (φ q.1 * φ q.2) * (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ≤ Mφ * ((ε⁻¹ * R ^ d) ^ 2 * (p s y q.1 - p s y q.2) ^ 2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsqrt_le hsq_le (sq_nonneg _) (by positivity)) hJ_nn
      _ = Mφ * (ε⁻¹ * R ^ d) ^ 2 *
            ((p s y q.1 - p s y q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hJ_nn)

private lemma continuousOn_nashH (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (x₀ y : EuclideanSpace ℝ (Fin d)) {R a b ε C_M : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hε : 0 < ε) (hCM : 0 < C_M)
    (hbd : ∀ r ∈ Icc a b, ∀ z, R ^ d * p r y z ≤ C_M) :
    let Mε : ℝ := C_M + ε
    ContinuousOn (fun r : ℝ ↦
      ∫ z, expWeight x₀ R z * Real.log ((R ^ d * p r y z + ε) / Mε)) (Icc a b) := by
  intro Mε
  have hMε : 0 < Mε := by positivity
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hcont_p : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) := by
    simpa only [hsys.killedFamily.pD_univ] using hsys.killedFamily.continuousOn isOpen_univ
  refine continuousOn_of_dominated
    (bound := fun z ↦ expWeight x₀ R z * |Real.log (ε / Mε)|) ?_ ?_
    ((integrable_expWeight x₀ hR).mul_const _) ?_
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hp_m : Measurable (p r y) := (hsys.mem_dirichletDomain_kernel_slice hr0 y).2.1
    exact ((measurable_expWeight x₀ R).mul
      (Real.measurable_log.comp
        (((measurable_const.mul hp_m).add measurable_const).div_const Mε))).aestronglyMeasurable
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    refine ae_of_all _ fun z ↦ ?_
    have hnn : 0 ≤ R ^ d * p r y z := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hr0 y z)
    have hlo : ε / Mε ≤ (R ^ d * p r y z + ε) / Mε :=
      div_le_div_of_nonneg_right (by linarith) hMε.le
    have hhi : (R ^ d * p r y z + ε) / Mε ≤ 1 := by
      rw [div_le_one hMε]; dsimp only [Mε]; linarith [hbd r hr z]
    have hlog_le0 : Real.log ((R ^ d * p r y z + ε) / Mε) ≤ 0 :=
      Real.log_nonpos (div_nonneg (by linarith) hMε.le) hhi
    have hlog_ge : Real.log (ε / Mε) ≤ Real.log ((R ^ d * p r y z + ε) / Mε) :=
      Real.log_le_log (div_pos hε hMε) hlo
    have habs : |Real.log ((R ^ d * p r y z + ε) / Mε)| ≤ |Real.log (ε / Mε)| := by
      rw [abs_of_nonpos hlog_le0, abs_of_nonpos (hlog_ge.trans hlog_le0)]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight_nonneg x₀ hR z)]
    exact mul_le_mul_of_nonneg_left habs (expWeight_nonneg x₀ hR z)
  · refine ae_of_all _ fun z ↦ ?_
    have hp_r : ContinuousOn (fun r : ℝ ↦ p r y z) (Icc a b) :=
      hcont_p.comp (continuous_id.prodMk (continuous_const (y := (y, z)))).continuousOn
        fun (r : ℝ) (hr : r ∈ Icc a b) ↦ ⟨lt_of_lt_of_le ha hr.1, ⟨trivial, trivial⟩⟩
    have hu_r : ContinuousOn (fun r : ℝ ↦ (R ^ d * p r y z + ε) / Mε) (Icc a b) :=
      ((continuousOn_const.mul hp_r).add continuousOn_const).div_const Mε
    refine continuousOn_const.mul (ContinuousOn.log hu_r fun r hr ↦ ?_)
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hnn : 0 ≤ R ^ d * p r y z := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hr0 y z)
    exact (div_pos (by linarith) hMε).ne'

private lemma nash_goodSet_variance_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (x₀ y : EuclideanSpace ℝ (Fin d)) {R s ε C_M : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hxy : ‖y - x₀‖ ≤ R)
    (htail : transitionProb p s y (Metric.ball y R)ᶜ volume ≤ 1 / 2)
    (hCM : 1 ≤ C_M) (hbd : ∀ z, R ^ d * p s y z ≤ C_M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let φ := expWeight x₀ R
    let Mε : ℝ := C_M + ε
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.log ((R ^ d * p s y z + ε) / Mε)
    let μ : ℝ := ∫ z, φ z * f z
    let ω₂ : ℝ := (2 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let θ : ℝ := Real.exp (-3 * Real.sqrt d) / ((2 : ℝ) ^ d * 4 * C_M)
    let K₁ : ℝ := max (Real.log (4 * ω₂ * (C_M + 1))) 0
    (θ / 2) * μ ^ 2 - K₁ ^ 2 ≤ ∫ z, φ z * (f z - μ) ^ 2 := by
  intro φ Mε f μ ω₂ θ K₁
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hMε : 0 < Mε := by dsimp only [Mε]; linarith
  have hCM_pos : 0 < C_M := zero_lt_one.trans_le hCM
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_unitBall_pos d
  have hω₂_pos : 0 < ω₂ := by dsimp only [ω₂]; positivity
  have hp_m : Measurable (p s y) := (hsys.mem_dirichletDomain_kernel_slice hs y).2.1
  have hp_int : Integrable (p s y) volume := by
    simpa only [IntegrableOn, Measure.restrict_univ] using hp.integrableOn hs y
  let B₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (2 * R)
  have hB₂_m : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  have hB₂_fin : volume B₂ ≠ ⊤ := measure_ball_lt_top.ne
  have hB₂_vol : volume.real B₂ = R ^ d * ω₂ := by
    dsimp only [B₂, ω₂]
    rw [volume_real_ball_eq d x₀ (by linarith), mul_pow]; ring
  have hBy_sub : Metric.ball y R ⊆ B₂ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
      _ < R + R := add_lt_add_of_lt_of_le hz hxy
      _ = 2 * R := by ring
  have hball_mass : (1 / 2 : ℝ) ≤ transitionProb p s y (Metric.ball y R) volume := by
    have hcons : ∫ z, p s y z = 1 := by
      simpa only [survivalProb_apply, setIntegral_univ] using hsys.killedFamily.conservative hs y
    have hsplit := integral_add_compl (Metric.isOpen_ball (x := y) (ε := R)).measurableSet hp_int
    rw [hcons] at hsplit
    rw [transitionProb_apply] at htail ⊢
    linarith
  have hmass_B₂ : (1 / 2 : ℝ) * R ^ d ≤ ∫ z in B₂, R ^ d * p s y z := by
    rw [integral_const_mul]
    have hmono : transitionProb p s y (Metric.ball y R) volume ≤ ∫ z in B₂, p s y z :=
      setIntegral_mono_set hp_int.integrableOn (ae_of_all _ fun z ↦ hp.nonneg hs y z)
        (Eventually.of_forall hBy_sub)
    calc (1 / 2 : ℝ) * R ^ d = R ^ d * (1 / 2 : ℝ) := by ring
      _ ≤ R ^ d * transitionProb p s y (Metric.ball y R) volume :=
          mul_le_mul_of_nonneg_left hball_mass (pow_nonneg hR.le d)
      _ ≤ R ^ d * ∫ z in B₂, p s y z :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg hR.le d)
  let c_cut : ℝ := (4 * ω₂)⁻¹
  have hc_cut_pos : 0 < c_cut := inv_pos.mpr (by positivity)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ B₂ | c_cut ≤ R ^ d * p s y z}
  have hS_sub : S ⊆ B₂ := fun _ hz ↦ hz.1
  have hS_m : MeasurableSet S :=
    hB₂_m.inter (measurableSet_le measurable_const (measurable_const.mul hp_m))
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top hB₂_fin (measure_mono hS_sub)
  have hdiff_fin : volume (B₂ \ S) ≠ ⊤ := ne_top_of_le_ne_top hB₂_fin (measure_mono sdiff_subset)
  have hB₂_eq : B₂ = S ∪ (B₂ \ S) := (union_sdiff_cancel hS_sub).symm
  have hsplit_B₂ : ∫ z in B₂, R ^ d * p s y z =
      (∫ z in S, R ^ d * p s y z) + ∫ z in B₂ \ S, R ^ d * p s y z := by
    conv_lhs => rw [hB₂_eq]
    exact setIntegral_union disjoint_sdiff_self_right (hB₂_m.diff hS_m)
      (hp_int.const_mul (R ^ d)).integrableOn (hp_int.const_mul (R ^ d)).integrableOn
  have hS_upper : ∫ z in S, R ^ d * p s y z ≤ C_M * volume.real S := by
    calc ∫ z in S, R ^ d * p s y z
        ≤ ∫ _ in S, C_M :=
          setIntegral_mono_on (hp_int.const_mul (R ^ d)).integrableOn
            (integrableOn_const hS_fin) hS_m fun z _ ↦ hbd z
      _ = C_M * volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hcomp_upper : ∫ z in B₂ \ S, R ^ d * p s y z ≤ (1 / 4 : ℝ) * R ^ d := by
    have hvol_le : volume.real (B₂ \ S) ≤ volume.real B₂ :=
      measureReal_mono sdiff_subset hB₂_fin
    calc ∫ z in B₂ \ S, R ^ d * p s y z
        ≤ ∫ _ in B₂ \ S, c_cut :=
          setIntegral_mono_on (hp_int.const_mul (R ^ d)).integrableOn
            (integrableOn_const hdiff_fin) (hB₂_m.diff hS_m) fun z hz ↦ by
              have hnot : ¬ (c_cut ≤ R ^ d * p s y z) := fun hle ↦ hz.2 ⟨hz.1, hle⟩
              linarith
      _ = c_cut * volume.real (B₂ \ S) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ c_cut * volume.real B₂ := mul_le_mul_of_nonneg_left hvol_le hc_cut_pos.le
      _ = (1 / 4 : ℝ) * R ^ d := by rw [hB₂_vol]; dsimp only [c_cut]; field_simp [hω₂_pos.ne']
  have hS_vol : R ^ d / (4 * C_M) ≤ volume.real S := by
    have h1 : (1 / 4 : ℝ) * R ^ d ≤ C_M * volume.real S := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 4 * C_M)]
    linarith
  have hφ_on_B₂ : ∀ z ∈ B₂, ((2 * R)⁻¹) ^ d * Real.exp (-3 * Real.sqrt d) ≤ φ z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : ((2 * R)⁻¹) ^ d * Real.exp (-Real.sqrt d) ≤ φ x₀ :=
      expWeight_ge_on_ball x₀ hR (by simp [hR.le])
    have h2 := expWeight_le_mul_exp x₀ hR x₀ z
    rw [norm_sub_rev] at h2
    have h3 : Real.exp (Real.sqrt d * ‖z - x₀‖ / R) ≤ Real.exp (2 * Real.sqrt d) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ hR]
      calc Real.sqrt d * ‖z - x₀‖ ≤ Real.sqrt d * (2 * R) :=
            mul_le_mul_of_nonneg_left hz.le (Real.sqrt_nonneg d)
        _ = 2 * Real.sqrt d * R := by ring
    have h4 : ((2 * R)⁻¹) ^ d * Real.exp (-Real.sqrt d) ≤ Real.exp (2 * Real.sqrt d) * φ z :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (expWeight_nonneg x₀ hR z)))
    calc ((2 * R)⁻¹) ^ d * Real.exp (-3 * Real.sqrt d)
        = (((2 * R)⁻¹) ^ d * Real.exp (-Real.sqrt d)) * Real.exp (-2 * Real.sqrt d) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (Real.exp (2 * Real.sqrt d) * φ z) * Real.exp (-2 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ = φ z := by
          rw [mul_right_comm, ← Real.exp_add, show 2 * Real.sqrt d + (-2 * Real.sqrt d) = 0 by ring,
            Real.exp_zero, one_mul]
  have hφ_S_lb : θ ≤ ∫ z in S, φ z := by
    have hconst_int : IntegrableOn (fun _ ↦ ((2 * R)⁻¹) ^ d * Real.exp (-3 * Real.sqrt d))
        S volume := integrableOn_const hS_fin
    have h1 := setIntegral_mono_on hconst_int (integrable_expWeight x₀ hR).integrableOn hS_m
      fun z hz ↦ hφ_on_B₂ z (hS_sub hz)
    rw [setIntegral_const, smul_eq_mul] at h1
    refine le_trans ?_ h1
    have hmul := mul_le_mul_of_nonneg_right hS_vol
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * R)) d)
        (Real.exp_nonneg (-3 * Real.sqrt d)))
    refine le_trans ?_ hmul
    dsimp only [θ]
    have hRd_ne : R ^ d ≠ 0 := (pow_pos hR d).ne'
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
    field_simp [hRd_ne, h2d_ne, hCM_pos.ne']
    exact le_rfl
  have hφ_S_le_one : ∫ z in S, φ z ≤ 1 := by
    calc ∫ z in S, φ z ≤ ∫ z, φ z :=
          setIntegral_le_integral (integrable_expWeight x₀ hR)
            (ae_of_all _ fun z ↦ expWeight_nonneg x₀ hR z)
      _ = 1 := integral_expWeight_eq_one x₀ hR
  have hf_bd : ∀ z, |f z| ≤ |Real.log (ε / Mε)| := fun z ↦ by
    have hnn : 0 ≤ R ^ d * p s y z := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs y z)
    have hlo : ε / Mε ≤ (R ^ d * p s y z + ε) / Mε :=
      div_le_div_of_nonneg_right (by linarith) hMε.le
    have hhi : (R ^ d * p s y z + ε) / Mε ≤ 1 := by
      rw [div_le_one hMε]; dsimp only [Mε]; linarith [hbd z]
    have hlog0 : f z ≤ 0 := Real.log_nonpos (div_nonneg (by linarith) hMε.le) hhi
    have hlog_ge : Real.log (ε / Mε) ≤ f z := Real.log_le_log (div_pos hε0 hMε) hlo
    rw [abs_of_nonpos hlog0, abs_of_nonpos (hlog_ge.trans hlog0)]; linarith
  have hf_m : Measurable f :=
    Real.measurable_log.comp (((measurable_const.mul hp_m).add measurable_const).div_const Mε)
  have hvar_int : Integrable (fun z ↦ φ z * (f z - μ) ^ 2) volume := by
    let Mf : ℝ := |Real.log (ε / Mε)| + |μ|
    refine ((integrable_expWeight x₀ hR).mul_const (Mf ^ 2)).mono'
      (((measurable_expWeight x₀ R).mul
        ((hf_m.sub measurable_const).pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight_nonneg x₀ hR z) (sq_nonneg _))]
    have habs : |f z - μ| ≤ Mf :=
      (abs_sub (f z) μ).trans (add_le_add (hf_bd z) le_rfl)
    have hsq : (f z - μ) ^ 2 ≤ Mf ^ 2 := by
      rw [← sq_abs (f z - μ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_left hsq (expWeight_nonneg x₀ hR z)
  have hf_on_S : ∀ z ∈ S, (f z) ^ 2 ≤ K₁ ^ 2 := fun z hz ↦ by
    have hhi : (R ^ d * p s y z + ε) / Mε ≤ 1 := by
      rw [div_le_one hMε]; dsimp only [Mε]; linarith [hbd z]
    have hlo : (4 * ω₂ * (C_M + 1))⁻¹ ≤ (R ^ d * p s y z + ε) / Mε := by
      have hnum : c_cut ≤ R ^ d * p s y z + ε := by linarith [hz.2]
      have hden : Mε ≤ C_M + 1 := by dsimp only [Mε]; linarith
      calc (4 * ω₂ * (C_M + 1))⁻¹ = c_cut / (C_M + 1) := by
            dsimp only [c_cut]; field_simp [hω₂_pos.ne']
        _ ≤ c_cut / Mε := div_le_div_of_nonneg_left hc_cut_pos.le hMε hden
        _ ≤ (R ^ d * p s y z + ε) / Mε := div_le_div_of_nonneg_right hnum hMε.le
    have hlog0 : f z ≤ 0 := Real.log_nonpos (lt_of_lt_of_le (by positivity) hlo).le hhi
    have hlog_ge : -K₁ ≤ f z := by
      have h1 : Real.log (4 * ω₂ * (C_M + 1))⁻¹ ≤ f z :=
        Real.log_le_log (inv_pos.mpr (by positivity)) hlo
      rw [Real.log_inv] at h1
      have h2 : Real.log (4 * ω₂ * (C_M + 1)) ≤ K₁ := le_max_left _ _
      linarith
    have habs : |f z| ≤ K₁ := by rw [abs_of_nonpos hlog0]; linarith
    rw [← sq_abs (f z)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hS_var : ((1 / 2 : ℝ) * μ ^ 2 - K₁ ^ 2) * ∫ z in S, φ z ≤
      ∫ z in S, φ z * (f z - μ) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((integrable_expWeight x₀ hR).const_mul _).integrableOn hvar_int.integrableOn hS_m
      fun z hz ↦ ?_
    have hquad : (1 / 2 : ℝ) * μ ^ 2 - K₁ ^ 2 ≤ (f z - μ) ^ 2 := by
      have h1 := hf_on_S z hz
      nlinarith [sq_nonneg (2 * f z - μ)]
    calc ((1 / 2 : ℝ) * μ ^ 2 - K₁ ^ 2) * φ z
        = φ z * ((1 / 2 : ℝ) * μ ^ 2 - K₁ ^ 2) := by ring
      _ ≤ φ z * (f z - μ) ^ 2 :=
          mul_le_mul_of_nonneg_left hquad (expWeight_nonneg x₀ hR z)
  have hvar_ge_S : ∫ z in S, φ z * (f z - μ) ^ 2 ≤ ∫ z, φ z * (f z - μ) ^ 2 :=
    setIntegral_le_integral hvar_int
      (ae_of_all _ fun z ↦ mul_nonneg (expWeight_nonneg x₀ hR z) (sq_nonneg _))
  have hlin : (θ / 2) * μ ^ 2 - K₁ ^ 2 ≤ ((1 / 2 : ℝ) * μ ^ 2 - K₁ ^ 2) * ∫ z in S, φ z := by
    have h1 : (1 / 2 : ℝ) * μ ^ 2 * θ ≤ (1 / 2 : ℝ) * μ ^ 2 * ∫ z in S, φ z :=
      mul_le_mul_of_nonneg_left hφ_S_lb (by positivity)
    have h2 : K₁ ^ 2 * ∫ z in S, φ z ≤ K₁ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hφ_S_le_one (sq_nonneg _)
    linarith
  exact hlin.trans (hS_var.trans hvar_ge_S)

end NashRegularityAndVariance

section NashGBoundAndNearDiagonal

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Uniform scale-invariant Nash $G$-lower bound: given $a_0 > 0$ and the tail-mass constant
$\kappa_1 > 0$ at threshold $1/2$, there exists $K_2 \ge 0$ (independent of $R$, $x_0$, $y$,
$t$, and $\varepsilon$) such that for all $R > 0$, all
$t \in [(a_0 / 2)\,\Phi_{\beta,\alpha}(R), \kappa_1\,\Phi_{\beta,\alpha}(R)]$, all
$\|y - x_0\| \le R$, and all $\varepsilon \in (0, 1]$,
$$-K_2 \le \int_{\mathbb{R}^d} \varphi_{x_0, R}(z)\,\log(R^d p(t, y, z) + \varepsilon)\,dz.$$ -/
private lemma nash_G_lower_bound (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {a₀ κ₁ : ℝ} (ha₀ : 0 < a₀) (_hκ₁ : 0 < κ₁)
    (htail : ∀ {R : ℝ}, 0 < R → ∀ s ∈ Ioc 0 (κ₁ * stableLikeScale β α R),
      ∀ y : EuclideanSpace ℝ (Fin d),
        transitionProb p s y (Metric.ball y R)ᶜ volume ≤ 1 / 2) :
    ∃ K₂ ≥ 0, ∀ {R t : ℝ}, 0 < R →
      (a₀ / 2) * stableLikeScale β α R ≤ t → t ≤ κ₁ * stableLikeScale β α R →
      ∀ x₀ y : EuclideanSpace ℝ (Fin d), ‖y - x₀‖ ≤ R →
      ∀ ε ∈ Ioc (0 : ℝ) 1,
        -K₂ ≤ ∫ z, expWeight x₀ R z * Real.log (R ^ d * p t y z + ε) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨C_M, hCM, honDiag⟩ := heatKernel_le_onDiag_scale hsys (show 0 < a₀ / 4 by positivity)
  obtain ⟨C_P, hCP, hPoinc⟩ := weighted_nonlocal_poincare (β := β) (α := α) (ψ := ψ) (κ := κ)
    hsys.admissible
  obtain ⟨C_err, hCerr, hErr⟩ := expWeight_error_integral_le (β := β) (α := α) (ψ := ψ) (κ := κ)
    hsys.admissible
  have hCM_pos : 0 < C_M := zero_lt_one.trans_le hCM
  let ω₂ : ℝ := (2 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let θ : ℝ := Real.exp (-3 * Real.sqrt d) / ((2 : ℝ) ^ d * 4 * C_M)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  let K₁ : ℝ := max (Real.log (4 * ω₂ * (C_M + 1))) 0
  let A₀ : ℝ := θ / (8 * C_P)
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  let B₀ : ℝ := K₁ ^ 2 / (4 * C_P) + C_err / 2
  have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  let K₂ : ℝ := Real.sqrt (B₀ / A₀) + (A₀ * (a₀ / 4))⁻¹
  refine ⟨K₂, by dsimp only [K₂]; positivity, fun {R t} hR ht_lo ht_hi x₀ y hxy ε hε ↦ ?_⟩
  have hΦ_pos : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (by positivity) hΦ_pos) ht_lo
  have hhalf_pos : 0 < t / 2 := half_pos ht_pos
  have hhalf_lt : t / 2 < t := half_lt_self ht_pos
  let φ := expWeight x₀ R
  let Mε : ℝ := C_M + ε
  have hMε_ge1 : 1 ≤ Mε := by dsimp only [Mε]; linarith [hε.1]
  have hMε_pos : 0 < Mε := zero_lt_one.trans_le hMε_ge1
  have hbd_Icc : ∀ r ∈ Icc (t / 2) t, ∀ z, R ^ d * p r y z ≤ C_M := fun r hr z ↦
    honDiag hR r (by linarith [hr.1]) y z
  let H : ℝ → ℝ := fun r ↦ ∫ z, φ z * Real.log ((R ^ d * p r y z + ε) / Mε)
  have hH_cont : ContinuousOn H (Icc (t / 2) t) :=
    continuousOn_nashH hsys x₀ y hR hhalf_pos hε.1 hCM_pos hbd_Icc
  let A : ℝ := A₀ / stableLikeScale β α R
  let B : ℝ := B₀ / stableLikeScale β α R
  have hA_pos : 0 < A := div_pos hA₀_pos hΦ_pos
  have hB_nn : 0 ≤ B := div_nonneg hB₀_nn hΦ_pos.le
  have hdini : ∀ s ∈ Ioc (t / 2) t, H s < 0 → ∀ δ > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), A * (H s) ^ 2 - B - δ < (H s - H (s - h)) / h := by
    intro s hs _ δ hδ
    have hs0 : 0 < s := hhalf_pos.trans hs.1
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ R ^ d * p s y z + ε
    have hu_pos : ∀ z, 0 < u z := fun z ↦ by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs0 y z); dsimp only [u]; linarith [hε.1]
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.log (u z / Mε)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ z / u z
    obtain ⟨hg_L2, hg_dom⟩ := mem_dirichletDomain_expWeight_div hsys x₀ y hR hs0 hε.1
    obtain ⟨_, hp_dom⟩ := hsys.mem_dirichletDomain_kernel_slice hs0 y
    have hf_m : Measurable f :=
      Real.measurable_log.comp (((measurable_const.mul hp_dom.1).add measurable_const).div_const Mε)
    have hf_bd : ∀ z, |f z| ≤ |Real.log (ε / Mε)| := fun z ↦ by
      have hnn : 0 ≤ R ^ d * p s y z := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs0 y z)
      have hlo : ε / Mε ≤ u z / Mε :=
        div_le_div_of_nonneg_right (by dsimp only [u]; linarith) hMε_pos.le
      have hhi : u z / Mε ≤ 1 := by
        rw [div_le_one hMε_pos]; dsimp only [u, Mε]; linarith [hbd_Icc s ⟨hs.1.le, hs.2⟩ z]
      have hlog0 : f z ≤ 0 := Real.log_nonpos (div_nonneg (hu_pos z).le hMε_pos.le) hhi
      have hlog_ge : Real.log (ε / Mε) ≤ f z := Real.log_le_log (div_pos hε.1 hMε_pos) hlo
      rw [abs_of_nonpos hlog0, abs_of_nonpos (hlog_ge.trans hlog0)]; linarith
    have hDf_int := integrable_trunc_weighted_log_energy hsys x₀ y hR hs0 hε.1 hMε_pos
    obtain ⟨hEφ_int, hEφ_bd⟩ := hErr x₀ hR
    let F : ℝ → ℝ := fun r ↦ ∫ z, g z * p r y z
    let D_F : ℝ := -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g (p s y)
    have hF_deriv : HasDerivAt F D_F s :=
      hsys.hasDerivAt_integral_mul_kernel_slice hg_L2 hg_dom y hs0
    have hD_lower : A * (H s) ^ 2 - B ≤ R ^ d * D_F := by
      have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ g (p s y) =
          ∫ q, (g q.1 - g q.2) * (p s y q.1 - p s y q.2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
        have h1 := nonlocalEuclideanDirichletForm_eq_integral_prod
          hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff
          hg_dom hp_dom
        simpa only [univ_prod_univ, Measure.restrict_univ] using h1
      have hgp_int : Integrable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (g q.1 - g q.2) * (p s y q.1 - p s y q.2) *
              stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
        have h1 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
          hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff
          hg_dom hp_dom
        simpa only [IntegrableOn, univ_prod_univ, Measure.restrict_univ] using h1
      let D_f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
        if ‖q.1 - q.2‖ ≤ R then
          Real.sqrt (φ q.1 * φ q.2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2
        else 0
      let E_φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
        (if ‖q.1 - q.2‖ ≤ R then
          (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) *
              (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
            (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2
        else φ q.1 + φ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
      have hRd_DF : R ^ d * D_F =
          ∫ q, (1 / 2 : ℝ) * (-(u q.1 - u q.2) * (φ q.1 / u q.1 - φ q.2 / u q.2)) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
        dsimp only [D_F]
        rw [hE_eq, ← mul_assoc, ← integral_const_mul]
        congr 1; ext q; dsimp only [g, u]; ring
      have hpt_le : ∀ q, (1 / 4 : ℝ) * D_f q - (1 / 2 : ℝ) * E_φ q ≤
          (1 / 2 : ℝ) * (-(u q.1 - u q.2) * (φ q.1 / u q.1 - φ q.2 / u q.2)) *
            stableLikeJumpKernel β α ψ κ q.1 q.2 := fun q ↦ by
        have hJ_nn := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
          hsys.admissible.hasEllipticHolderJumpCoeff q.1 q.2
        dsimp only [D_f, E_φ]
        split_ifs with hq
        · have hf_diff : f q.1 - f q.2 = Real.log (u q.1) - Real.log (u q.2) := by
            dsimp only [f]
            rw [Real.log_div (hu_pos q.1).ne' hMε_pos.ne',
              Real.log_div (hu_pos q.2).ne' hMε_pos.ne']
            ring
          rw [hf_diff]
          have hpw := nash_pointwise_lower_small (hu_pos q.1) (hu_pos q.2)
            (expWeight_pos x₀ hR q.1) (expWeight_pos x₀ hR q.2)
          have hm := mul_le_mul_of_nonneg_right hpw hJ_nn
          linarith
        · have hpw := nash_pointwise_lower_global (hu_pos q.1) (hu_pos q.2)
            (expWeight_nonneg x₀ hR q.1) (expWeight_nonneg x₀ hR q.2)
          have hm := mul_le_mul_of_nonneg_right hpw hJ_nn
          linarith
      have hRHS_int : Integrable (fun q ↦
          (1 / 2 : ℝ) * (-(u q.1 - u q.2) * (φ q.1 / u q.1 - φ q.2 / u q.2)) *
            stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
        have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 / 2 : ℝ) * (-(u q.1 - u q.2) * (φ q.1 / u q.1 - φ q.2 / u q.2)) *
              stableLikeJumpKernel β α ψ κ q.1 q.2) =
            fun q ↦ (R ^ d * -(1 / 2 : ℝ)) * ((g q.1 - g q.2) * (p s y q.1 - p s y q.2) *
              stableLikeJumpKernel β α ψ κ q.1 q.2) := by
          ext q; dsimp only [g, u]; ring
        rw [heq]
        exact hgp_int.const_mul _
      have hint_ineq : (1 / 4 : ℝ) * ∫ q, D_f q ∂(volume.prod volume) -
          (1 / 2 : ℝ) * ∫ q, E_φ q ∂(volume.prod volume) ≤ R ^ d * D_F := by
        rw [hRd_DF, ← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hDf_int.const_mul (1 / 4 : ℝ)) (hEφ_int.const_mul (1 / 2 : ℝ))]
        exact integral_mono ((hDf_int.const_mul _).sub (hEφ_int.const_mul _)) hRHS_int hpt_le
      have hpoinc_s : ∫ z, φ z * (f z - H s) ^ 2 ≤
          C_P * stableLikeScale β α R * ∫ q, D_f q ∂(volume.prod volume) :=
        hPoinc x₀ hR hf_m hf_bd hDf_int
      have hvar_s : (θ / 2) * (H s) ^ 2 - K₁ ^ 2 ≤ ∫ z, φ z * (f z - H s) ^ 2 :=
        nash_goodSet_variance_lower hsys x₀ y hR hs0 hxy
          (htail hR s ⟨hs0, hs.2.trans ht_hi⟩ y) hCM (hbd_Icc s ⟨hs.1.le, hs.2⟩) hε.1 hε.2
      have hDf_lb : ((θ / 2) * (H s) ^ 2 - K₁ ^ 2) / (4 * C_P * stableLikeScale β α R) ≤
          (1 / 4 : ℝ) * ∫ q, D_f q ∂(volume.prod volume) := by
        rw [div_le_iff₀ (by positivity : 0 < 4 * C_P * stableLikeScale β α R)]
        have h1 : (θ / 2) * (H s) ^ 2 - K₁ ^ 2 ≤
            C_P * stableLikeScale β α R * ∫ q, D_f q ∂(volume.prod volume) :=
          hvar_s.trans hpoinc_s
        linarith
      have hE_ub : (1 / 2 : ℝ) * ∫ q, E_φ q ∂(volume.prod volume) ≤
          (C_err / 2) / stableLikeScale β α R := by
        have h1 := mul_le_mul_of_nonneg_left hEφ_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith [show (1 / 2 : ℝ) * (C_err / stableLikeScale β α R) =
          (C_err / 2) / stableLikeScale β α R by ring]
      calc A * (H s) ^ 2 - B
          = ((θ / 2) * (H s) ^ 2 - K₁ ^ 2) / (4 * C_P * stableLikeScale β α R) -
              (C_err / 2) / stableLikeScale β α R := by
            dsimp only [A, B, A₀, B₀]
            field_simp [hCP.ne', hΦ_pos.ne']
            ring
        _ ≤ (1 / 4 : ℝ) * ∫ q, D_f q ∂(volume.prod volume) -
              (1 / 2 : ℝ) * ∫ q, E_φ q ∂(volume.prod volume) :=
            sub_le_sub hDf_lb hE_ub
        _ ≤ R ^ d * D_F := hint_ineq
    have hF_slope : Tendsto (fun h : ℝ ↦ R ^ d * ((F s - F (s - h)) / h))
        (nhdsWithin 0 (Ioi 0)) (nhds (R ^ d * D_F)) := by
      have hneg : Tendsto (fun h : ℝ ↦ -h) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Iio 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact neg_lt_zero.mpr hh
      have hbase : Tendsto (fun h : ℝ ↦ (F s - F (s - h)) / h)
          (nhdsWithin 0 (Ioi 0)) (nhds D_F) := by
        refine (hF_deriv.tendsto_slope_zero_left.comp hneg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp only [Function.comp_def, smul_eq_mul, sub_eq_add_neg]
        field_simp [hh.ne']; ring
      exact hbase.const_mul (R ^ d)
    have hev_lim : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        R ^ d * D_F - δ < R ^ d * ((F s - F (s - h)) / h) :=
      hF_slope.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hs.1)), hev_lim] with
      h (hh : 0 < h) (hlt : h < s - t / 2) hlim
    have hsh_mem : s - h ∈ Icc (t / 2) t := ⟨by linarith, by linarith [hs.2]⟩
    have hsh0 : 0 < s - h := lt_of_lt_of_le hhalf_pos hsh_mem.1
    have hH_int_s : Integrable (fun z ↦ φ z * Real.log ((R ^ d * p s y z + ε) / Mε)) volume :=
      ((integrable_expWeight x₀ hR).mul_const |Real.log (ε / Mε)|).mono'
        ((measurable_expWeight x₀ R).mul hf_m).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight_nonneg x₀ hR z)]
          exact mul_le_mul_of_nonneg_left (hf_bd z) (expWeight_nonneg x₀ hR z))
    have hH_int_sh : Integrable
        (fun z ↦ φ z * Real.log ((R ^ d * p (s - h) y z + ε) / Mε)) volume := by
      have hp_sh_m : Measurable (p (s - h) y) := (hsys.mem_dirichletDomain_kernel_slice hsh0 y).2.1
      have hlog_sh_m : Measurable
          (fun z ↦ φ z * Real.log ((R ^ d * p (s - h) y z + ε) / Mε)) :=
        (measurable_expWeight x₀ R).mul (Real.measurable_log.comp
          (((measurable_const.mul hp_sh_m).add measurable_const).div_const Mε))
      refine ((integrable_expWeight x₀ hR).mul_const |Real.log (ε / Mε)|).mono'
        hlog_sh_m.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hnn : 0 ≤ R ^ d * p (s - h) y z :=
        mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hsh0 y z)
      have hlo : ε / Mε ≤ (R ^ d * p (s - h) y z + ε) / Mε :=
        div_le_div_of_nonneg_right (by linarith) hMε_pos.le
      have hhi : (R ^ d * p (s - h) y z + ε) / Mε ≤ 1 := by
        rw [div_le_one hMε_pos]; dsimp only [Mε]; linarith [hbd_Icc (s - h) hsh_mem z]
      have hlog0 : Real.log ((R ^ d * p (s - h) y z + ε) / Mε) ≤ 0 :=
        Real.log_nonpos (div_nonneg (by linarith [hε.1]) hMε_pos.le) hhi
      have hlog_ge : Real.log (ε / Mε) ≤ Real.log ((R ^ d * p (s - h) y z + ε) / Mε) :=
        Real.log_le_log (div_pos hε.1 hMε_pos) hlo
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight_nonneg x₀ hR z)]
      refine mul_le_mul_of_nonneg_left ?_ (expWeight_nonneg x₀ hR z)
      rw [abs_of_nonpos hlog0, abs_of_nonpos (hlog_ge.trans hlog0)]; linarith
    have hF_int_s : Integrable (fun z ↦ g z * p s y z) volume :=
      hg_L2.integrable_mul (hsys.mem_dirichletDomain_kernel_slice hs0 y).1
    have hF_int_sh : Integrable (fun z ↦ g z * p (s - h) y z) volume :=
      hg_L2.integrable_mul (hsys.mem_dirichletDomain_kernel_slice hsh0 y).1
    have hdiff_ge : R ^ d * (F s - F (s - h)) ≤ H s - H (s - h) := by
      dsimp only [F, H]
      rw [← integral_sub hF_int_s hF_int_sh, ← integral_const_mul,
        ← integral_sub hH_int_s hH_int_sh]
      refine integral_mono ((hF_int_s.sub hF_int_sh).const_mul (R ^ d))
        (hH_int_s.sub hH_int_sh) fun z ↦ ?_
      have hu_sh_pos : 0 < R ^ d * p (s - h) y z + ε := by
        have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hsh0 y z); linarith [hε.1]
      have hlog_conc : (u z - (R ^ d * p (s - h) y z + ε)) / u z ≤
          Real.log (u z) - Real.log (R ^ d * p (s - h) y z + ε) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_sh_pos (hu_pos z))
        rw [Real.log_div hu_sh_pos.ne' (hu_pos z).ne'] at h1
        have h2 : (R ^ d * p (s - h) y z + ε) / u z - 1 =
            -((u z - (R ^ d * p (s - h) y z + ε)) / u z) := by
          field_simp [(hu_pos z).ne']; ring
        linarith
      have hlog_eq : Real.log (u z / Mε) - Real.log ((R ^ d * p (s - h) y z + ε) / Mε) =
          Real.log (u z) - Real.log (R ^ d * p (s - h) y z + ε) := by
        rw [Real.log_div (hu_pos z).ne' hMε_pos.ne',
          Real.log_div hu_sh_pos.ne' hMε_pos.ne']
        ring
      have hlhs_eq : R ^ d * (g z * p s y z - g z * p (s - h) y z) =
          φ z * ((u z - (R ^ d * p (s - h) y z + ε)) / u z) := by
        dsimp only [g, u]; field_simp [(hu_pos z).ne']; ring
      have hrhs_eq : φ z * Real.log (u z / Mε) -
          φ z * Real.log ((R ^ d * p (s - h) y z + ε) / Mε) =
          φ z * (Real.log (u z) - Real.log (R ^ d * p (s - h) y z + ε)) := by
        rw [← mul_sub, hlog_eq]
      rw [hlhs_eq, hrhs_eq]
      exact mul_le_mul_of_nonneg_left hlog_conc (expWeight_nonneg x₀ hR z)
    have hquot : R ^ d * ((F s - F (s - h)) / h) ≤ (H s - H (s - h)) / h := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdiff_ge (le_of_lt hh)
    linarith
  have hricc := dini_riccati_lower hhalf_lt hA_pos hB_nn hH_cont hdini
  have hBA : B / A = B₀ / A₀ := by
    dsimp only [A, B]; field_simp [hA₀_pos.ne', hΦ_pos.ne']
  have hAt : A₀ * (a₀ / 4) ≤ A * (t - t / 2) := by
    have htsub : t - t / 2 = t / 2 := by ring
    rw [htsub]
    calc A₀ * (a₀ / 4) = (A₀ / stableLikeScale β α R) * ((a₀ / 4) * stableLikeScale β α R) := by
          field_simp [hΦ_pos.ne']
      _ ≤ A * (t / 2) := mul_le_mul_of_nonneg_left (by linarith) hA_pos.le
  have hinv_le : (A * (t - t / 2))⁻¹ ≤ (A₀ * (a₀ / 4))⁻¹ :=
    (inv_le_inv₀ (mul_pos hA_pos (sub_pos.mpr hhalf_lt)) (by positivity)).mpr hAt
  have hHt_ge : -K₂ ≤ H t := by
    dsimp only [K₂]; rw [hBA] at hricc; linarith
  have hlog_split : H t = (∫ z, φ z * Real.log (R ^ d * p t y z + ε)) - Real.log Mε := by
    have hpt_m : Measurable (p t y) := (hsys.mem_dirichletDomain_kernel_slice ht_pos y).2.1
    have hlog_int : Integrable (fun z ↦ φ z * Real.log (R ^ d * p t y z + ε)) volume := by
      let Mlog : ℝ := max |Real.log ε| |Real.log Mε|
      refine ((integrable_expWeight x₀ hR).mul_const Mlog).mono'
        (((measurable_expWeight x₀ R).mul
          (Real.measurable_log.comp
            ((measurable_const.mul hpt_m).add measurable_const))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      have hnn : 0 ≤ R ^ d * p t y z := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg ht_pos y z)
      have hlo : Real.log ε ≤ Real.log (R ^ d * p t y z + ε) :=
        Real.log_le_log hε.1 (by linarith)
      have hhi : Real.log (R ^ d * p t y z + ε) ≤ Real.log Mε :=
        Real.log_le_log (by linarith [hε.1])
          (by dsimp only [Mε]; linarith [hbd_Icc t ⟨hhalf_lt.le, le_rfl⟩ z])
      have habs : |Real.log (R ^ d * p t y z + ε)| ≤ Mlog := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log Mε|]
        · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight_nonneg x₀ hR z)]
      exact mul_le_mul_of_nonneg_left habs (expWeight_nonneg x₀ hR z)
    have hrew : (fun z ↦ φ z * Real.log ((R ^ d * p t y z + ε) / Mε)) =
        fun z ↦ φ z * Real.log (R ^ d * p t y z + ε) - φ z * Real.log Mε := by
      ext z
      have hu0 : 0 < R ^ d * p t y z + ε := by
        have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg ht_pos y z); linarith [hε.1]
      rw [Real.log_div hu0.ne' hMε_pos.ne', mul_sub]
    dsimp only [H]
    rw [hrew, integral_sub hlog_int ((integrable_expWeight x₀ hR).mul_const _),
      integral_mul_const, integral_expWeight_eq_one x₀ hR, one_mul]
  have hlog_Mε_nn : 0 ≤ Real.log Mε := Real.log_nonneg hMε_ge1
  linarith

private lemma nearDiagonal_lower_base (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {a₀ κ₁ : ℝ} (ha₀ : 0 < a₀) (hκ₁ : 0 < κ₁)
    (htail : ∀ {R : ℝ}, 0 < R → ∀ s ∈ Ioc 0 (κ₁ * stableLikeScale β α R),
      ∀ y : EuclideanSpace ℝ (Fin d),
        transitionProb p s y (Metric.ball y R)ᶜ volume ≤ 1 / 2) :
    ∃ c₀ > 0, ∀ {R t : ℝ}, 0 < R →
      a₀ * stableLikeScale β α R ≤ t → t ≤ 2 * κ₁ * stableLikeScale β α R →
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ ≤ R →
        c₀ * R ^ (-(d : ℝ)) ≤ p t x y := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨K₂, _, hG⟩ := nash_G_lower_bound hsys ha₀ hκ₁ htail
  obtain ⟨C_M, hCM, honDiag⟩ := heatKernel_le_onDiag_scale hsys (show 0 < a₀ / 2 by positivity)
  let c₀ : ℝ := (2 : ℝ) ^ d * (Real.exp (-2 * K₂) / 2)
  refine ⟨c₀, by dsimp only [c₀]; positivity, fun {R t} hR ht_lo ht_hi x y hxy ↦ ?_⟩
  have hΦ_pos : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  let s : ℝ := t / 2
  have hs_lo : (a₀ / 2) * stableLikeScale β α R ≤ s := by dsimp only [s]; linarith
  have hs_hi : s ≤ κ₁ * stableLikeScale β α R := by dsimp only [s]; linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos (by positivity) hΦ_pos) hs_lo
  let ε : ℝ := min 1 (Real.exp (-2 * K₂) / 6)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε_le1⟩
  let φ := expWeight x R
  have hGx : -K₂ ≤ ∫ z, φ z * Real.log (R ^ d * p s x z + ε) :=
    hG hR hs_lo hs_hi x x (by simp [hR.le]) ε hε_mem
  have hGy : -K₂ ≤ ∫ z, φ z * Real.log (R ^ d * p s y z + ε) :=
    hG hR hs_lo hs_hi x y (by rwa [norm_sub_rev]) ε hε_mem
  have hpx_bd : ∀ z, R ^ d * p s x z ≤ C_M := fun z ↦ honDiag hR s hs_lo x z
  have hpy_bd : ∀ z, R ^ d * p s y z ≤ C_M := fun z ↦ honDiag hR s hs_lo y z
  have hpx_m : Measurable (p s x) := (hsys.mem_dirichletDomain_kernel_slice hs_pos x).2.1
  have hpy_m : Measurable (p s y) := (hsys.mem_dirichletDomain_kernel_slice hs_pos y).2.1
  have hMε_pos : 0 < C_M + ε := by linarith
  have hint_log : ∀ (w : EuclideanSpace ℝ (Fin d)), Measurable (p s w) →
      (∀ z, R ^ d * p s w z ≤ C_M) →
      Integrable (fun z ↦ φ z * Real.log (R ^ d * p s w z + ε)) volume := fun w hwm hwb ↦ by
    let Mlog : ℝ := max |Real.log ε| |Real.log (C_M + ε)|
    refine ((integrable_expWeight x hR).mul_const Mlog).mono'
      (((measurable_expWeight x R).mul
        (Real.measurable_log.comp
          ((measurable_const.mul hwm).add measurable_const))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ R ^ d * p s w z := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos w z)
    have hlo : Real.log ε ≤ Real.log (R ^ d * p s w z + ε) := Real.log_le_log hε_pos (by linarith)
    have hhi : Real.log (R ^ d * p s w z + ε) ≤ Real.log (C_M + ε) :=
      Real.log_le_log (by linarith) (by linarith [hwb z])
    have habs : |Real.log (R ^ d * p s w z + ε)| ≤ Mlog := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log (C_M + ε)|],
        hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight_nonneg x hR z)]
    exact mul_le_mul_of_nonneg_left habs (expWeight_nonneg x hR z)
  have hlogx_int := hint_log x hpx_m hpx_bd
  have hlogy_int := hint_log y hpy_m hpy_bd
  let h : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ Real.log ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε))
  have hh_eq : ∀ z, h z = Real.log (R ^ d * p s x z + ε) + Real.log (R ^ d * p s y z + ε) := by
    intro z
    have h1 : 0 < R ^ d * p s x z + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos x z); linarith
    have h2 : 0 < R ^ d * p s y z + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos y z); linarith
    exact Real.log_mul h1.ne' h2.ne'
  have hh_int : Integrable (fun z ↦ φ z * h z) volume := by
    have heq : (fun z ↦ φ z * h z) =
        fun z ↦ φ z * Real.log (R ^ d * p s x z + ε) + φ z * Real.log (R ^ d * p s y z + ε) := by
      ext z; rw [hh_eq z, mul_add]
    rw [heq]; exact hlogx_int.add hlogy_int
  have hexph_eq : ∀ z, Real.exp (h z) = (R ^ d * p s x z + ε) * (R ^ d * p s y z + ε) := by
    intro z
    have h1 : 0 < R ^ d * p s x z + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos x z); linarith
    have h2 : 0 < R ^ d * p s y z + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos y z); linarith
    exact Real.exp_log (mul_pos h1 h2)
  have hexph_int : Integrable (fun z ↦ φ z * Real.exp (h z)) volume := by
    have hh_m : Measurable h := Real.measurable_log.comp
      (((measurable_const.mul hpx_m).add measurable_const).mul
        ((measurable_const.mul hpy_m).add measurable_const))
    refine ((integrable_expWeight x hR).mul_const ((C_M + ε) ^ 2)).mono'
      ((measurable_expWeight x R).mul (Real.measurable_exp.comp hh_m)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [hexph_eq z]
    have h1_nn : 0 ≤ R ^ d * p s x z + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos x z); linarith
    have h2_nn : 0 ≤ R ^ d * p s y z + ε := by
      have := mul_nonneg (pow_nonneg hR.le d) (hp.nonneg hs_pos y z); linarith
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight_nonneg x hR z) (mul_nonneg h1_nn h2_nn)), sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith [hpx_bd z]) (by linarith [hpy_bd z]) h2_nn hMε_pos.le)
      (expWeight_nonneg x hR z)
  have hsum_ge : -2 * K₂ ≤ ∫ z, φ z * h z := by
    have heq : (fun z ↦ φ z * h z) =
        fun z ↦ φ z * Real.log (R ^ d * p s x z + ε) + φ z * Real.log (R ^ d * p s y z + ε) := by
      ext z; rw [hh_eq z, mul_add]
    rw [heq, integral_add hlogx_int hlogy_int]; linarith
  have hjensen : Real.exp (-2 * K₂) ≤
      ∫ z, φ z * ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε)) := by
    calc Real.exp (-2 * K₂) ≤ Real.exp (∫ z, φ z * h z) := Real.exp_le_exp.mpr hsum_ge
      _ ≤ ∫ z, φ z * Real.exp (h z) := exp_integral_expWeight_le x hR hh_int hexph_int
      _ = ∫ z, φ z * ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε)) := by
          congr 1; ext z; rw [hexph_eq z]
  have hpx_int : Integrable (p s x) volume := by
    simpa only [IntegrableOn, Measure.restrict_univ] using hp.integrableOn hs_pos x
  have hpy_int : Integrable (p s y) volume := by
    simpa only [IntegrableOn, Measure.restrict_univ] using hp.integrableOn hs_pos y
  have hpxy_int : Integrable (fun z ↦ p s x z * p s y z) volume :=
    (hsys.mem_dirichletDomain_kernel_slice hs_pos x).1.integrable_mul
      (hsys.mem_dirichletDomain_kernel_slice hs_pos y).1
  have hck : ∫ z, p s x z * p s y z = p t x y := by
    have h1 := hp.chapmanKolmogorov hs_pos hs_pos x y
    rw [show s + s = t by dsimp only [s]; ring, setIntegral_univ] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [hp.symm hs_pos y z]
  have hcons_x : ∫ z, p s x z = 1 := by
    simpa only [survivalProb_apply, setIntegral_univ] using hsys.killedFamily.conservative hs_pos x
  have hcons_y : ∫ z, p s y z = 1 := by
    simpa only [survivalProb_apply, setIntegral_univ] using hsys.killedFamily.conservative hs_pos y
  let Mφ : ℝ := ((2 * R)⁻¹) ^ d
  have hdom_int : Integrable (fun z ↦
      Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z)) +
        Mφ * (ε * R ^ d * p s x z) +
        Mφ * (ε * R ^ d * p s y z) +
        φ z * ε ^ 2) volume :=
    ((((hpxy_int.const_mul ((R ^ d) ^ 2)).const_mul Mφ).add
      ((hpx_int.const_mul (ε * R ^ d)).const_mul Mφ)).add
      ((hpy_int.const_mul (ε * R ^ d)).const_mul Mφ)).add
      ((integrable_expWeight x hR).mul_const (ε ^ 2))
  have hRHS_ub : ∫ z, φ z * ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε)) ≤
      ((2 : ℝ) ^ d)⁻¹ * R ^ d * p t x y + 3 * ε := by
    have hmono : ∫ z, φ z * ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε)) ≤
        ∫ z, (Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z)) +
          Mφ * (ε * R ^ d * p s x z) +
          Mφ * (ε * R ^ d * p s y z) +
          φ z * ε ^ 2) := by
      refine integral_mono
        (hexph_int.congr (ae_of_all _ fun z ↦ by dsimp only; rw [hexph_eq z])) hdom_int
        fun z ↦ ?_
      have h1 : φ z * ((R ^ d) ^ 2 * (p s x z * p s y z)) ≤
          Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z)) :=
        mul_le_mul_of_nonneg_right (expWeight_le x hR z)
          (mul_nonneg (sq_nonneg _) (mul_nonneg (hp.nonneg hs_pos x z) (hp.nonneg hs_pos y z)))
      have h2 : φ z * (ε * R ^ d * p s x z) ≤ Mφ * (ε * R ^ d * p s x z) :=
        mul_le_mul_of_nonneg_right (expWeight_le x hR z)
          (mul_nonneg (mul_nonneg hε_pos.le (pow_nonneg hR.le d)) (hp.nonneg hs_pos x z))
      have h3 : φ z * (ε * R ^ d * p s y z) ≤ Mφ * (ε * R ^ d * p s y z) :=
        mul_le_mul_of_nonneg_right (expWeight_le x hR z)
          (mul_nonneg (mul_nonneg hε_pos.le (pow_nonneg hR.le d)) (hp.nonneg hs_pos y z))
      have hexp : φ z * ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε)) =
          φ z * ((R ^ d) ^ 2 * (p s x z * p s y z)) +
            φ z * (ε * R ^ d * p s x z) +
            φ z * (ε * R ^ d * p s y z) +
            φ z * ε ^ 2 := by ring
      linarith
    have heval : ∫ z, (Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z)) +
        Mφ * (ε * R ^ d * p s x z) +
        Mφ * (ε * R ^ d * p s y z) +
        φ z * ε ^ 2) =
        Mφ * (R ^ d) ^ 2 * p t x y + Mφ * ε * R ^ d + Mφ * ε * R ^ d + ε ^ 2 := by
      have ha1 : Integrable (fun z ↦ Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z))) volume :=
        (hpxy_int.const_mul ((R ^ d) ^ 2)).const_mul Mφ
      have ha2 : Integrable (fun z ↦ Mφ * (ε * R ^ d * p s x z)) volume :=
        (hpx_int.const_mul (ε * R ^ d)).const_mul Mφ
      have ha3 : Integrable (fun z ↦ Mφ * (ε * R ^ d * p s y z)) volume :=
        (hpy_int.const_mul (ε * R ^ d)).const_mul Mφ
      have ha4 : Integrable (fun z ↦ φ z * ε ^ 2) volume :=
        (integrable_expWeight x hR).mul_const (ε ^ 2)
      have ha12 : Integrable (fun z ↦ Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z)) +
          Mφ * (ε * R ^ d * p s x z)) volume := ha1.add ha2
      have ha123 : Integrable (fun z ↦ Mφ * ((R ^ d) ^ 2 * (p s x z * p s y z)) +
          Mφ * (ε * R ^ d * p s x z) + Mφ * (ε * R ^ d * p s y z)) volume := ha12.add ha3
      rw [integral_add ha123 ha4, integral_add ha12 ha3, integral_add ha1 ha2,
        integral_const_mul, integral_const_mul, hck,
        integral_const_mul, integral_const_mul, hcons_x,
        integral_const_mul, integral_const_mul, hcons_y,
        integral_mul_const, integral_expWeight_eq_one x hR]
      ring
    have hMφ_Rd : Mφ * R ^ d = ((2 : ℝ) ^ d)⁻¹ := by
      dsimp only [Mφ]
      rw [mul_inv, mul_pow, inv_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_pos hR d).ne',
        mul_one]
    have hMφ_Rd2 : Mφ * (R ^ d) ^ 2 = ((2 : ℝ) ^ d)⁻¹ * R ^ d := by
      rw [sq, ← mul_assoc, hMφ_Rd]
    have h2inv : ((2 : ℝ) ^ d)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hterm_ε : Mφ * ε * R ^ d ≤ ε := by
      calc Mφ * ε * R ^ d = (Mφ * R ^ d) * ε := by ring
        _ = ((2 : ℝ) ^ d)⁻¹ * ε := by rw [hMφ_Rd]
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h2inv hε_pos.le
        _ = ε := one_mul ε
    calc ∫ z, φ z * ((R ^ d * p s x z + ε) * (R ^ d * p s y z + ε))
        ≤ Mφ * (R ^ d) ^ 2 * p t x y + Mφ * ε * R ^ d + Mφ * ε * R ^ d + ε ^ 2 :=
          heval ▸ hmono
      _ ≤ ((2 : ℝ) ^ d)⁻¹ * R ^ d * p t x y + 3 * ε := by rw [hMφ_Rd2]; linarith
  have h3ε : 3 * ε ≤ Real.exp (-2 * K₂) / 2 := by
    have : ε ≤ Real.exp (-2 * K₂) / 6 := min_le_right _ _
    linarith
  have hmain : Real.exp (-2 * K₂) / 2 ≤ ((2 : ℝ) ^ d)⁻¹ * R ^ d * p t x y := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmain
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d) (Real.rpow_nonneg hR.le (-(d : ℝ))))
  have hRd_mul : R ^ (-(d : ℝ)) * R ^ d = 1 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hrhs_eq :
      (2 : ℝ) ^ d * R ^ (-(d : ℝ)) * (((2 : ℝ) ^ d)⁻¹ * R ^ d * p t x y) = p t x y := by
    calc (2 : ℝ) ^ d * R ^ (-(d : ℝ)) * (((2 : ℝ) ^ d)⁻¹ * R ^ d * p t x y)
        = ((2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹) * (R ^ (-(d : ℝ)) * R ^ d) * p t x y := by ring
      _ = 1 * 1 * p t x y := by rw [mul_inv_cancel₀ h2d_ne, hRd_mul]
      _ = p t x y := by ring
  dsimp only [c₀]
  linarith [hrhs_eq, hmul]

/-- **Scale-Invariant Near-Diagonal Heat-Kernel Lower Bound**: for every time-window ratio
$a > 0$ and $b \in \mathbb{R}$, there exists $c > 0$ such that for all radii $R > 0$, all times
$t \in [a\,\Phi_{\beta,\alpha}(R), b\,\Phi_{\beta,\alpha}(R)]$, and all $x, y \in \mathbb{R}^d$
with $\|x - y\| \le R$,
$$c\,R^{-d} \le p(t, x, y).$$ -/
theorem exists_nearDiagonal_lower_window (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {a b : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ {R : ℝ}, 0 < R →
      ∀ t ∈ Icc (a * stableLikeScale β α R) (b * stableLikeScale β α R),
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ ≤ R →
        c * R ^ (-(d : ℝ)) ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  obtain ⟨κ₁, hκ₁, htail⟩ := exists_tail_mass_le hsys (1 / 2 : ℝ) (by norm_num)
  let a₀ : ℝ := min a κ₁
  have ha₀ : 0 < a₀ := lt_min ha hκ₁
  obtain ⟨c₀, hc₀, hbase⟩ := nearDiagonal_lower_base hsys ha₀ hκ₁ htail
  let M : ℝ := max (b / (2 * κ₁)) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let c : ℝ := c₀ * M ^ (-(d : ℝ) / α)
  refine ⟨c, by dsimp only [c]; positivity, fun {R} hR t ht x y hxy ↦ ?_⟩
  have hΦ_pos : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  by_cases htsmall : t ≤ 2 * κ₁ * stableLikeScale β α R
  · have hlo : a₀ * stableLikeScale β α R ≤ t :=
      (mul_le_mul_of_nonneg_right (min_le_left a κ₁) hΦ_pos.le).trans ht.1
    have hM_le1 : M ^ (-(d : ℝ) / α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hM_ge1
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα0.le)
    calc c * R ^ (-(d : ℝ))
        = c₀ * M ^ (-(d : ℝ) / α) * R ^ (-(d : ℝ)) := rfl
      _ ≤ c₀ * 1 * R ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le1 hc₀.le)
            (Real.rpow_nonneg hR.le _)
      _ = c₀ * R ^ (-(d : ℝ)) := by ring
      _ ≤ p t x y := hbase hR hlo htsmall x y hxy
  · have ht_gt : 2 * κ₁ * stableLikeScale β α R < t := not_le.mp htsmall
    have ht0 : 0 < t := lt_of_lt_of_le (mul_pos (by positivity) hΦ_pos) ht_gt.le
    let R' : ℝ := aronsonScaleInv β α (t / (2 * κ₁))
    have hR'_pos : 0 < R' := aronsonScaleInv_pos β α (div_pos ht0 (by positivity))
    have hΦR' : stableLikeScale β α R' = t / (2 * κ₁) :=
      aronsonScale_scaleInv β hα0 (div_pos ht0 (by positivity))
    have hR_le_R' : R ≤ R' := by
      by_contra hlt
      push Not at hlt
      have hmono := stableLikeScale_mono β hα0 hlt.le
      rw [hΦR', div_le_iff₀ (by positivity : 0 < 2 * κ₁)] at hmono
      linarith
    have hΦ_le : stableLikeScale β α R' ≤ M * stableLikeScale β α R := by
      rw [hΦR']
      calc t / (2 * κ₁) ≤ (b * stableLikeScale β α R) / (2 * κ₁) :=
            div_le_div_of_nonneg_right ht.2 (by positivity)
        _ = (b / (2 * κ₁)) * stableLikeScale β α R := by ring
        _ ≤ M * stableLikeScale β α R :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ_pos.le
    have hR'_le : R' ≤ M ^ α⁻¹ * R :=
      le_rpow_inv_mul_of_stableLikeScale_le β hα0 hα2 hM_ge1 hR hR'_pos hΦ_le
    have hR'_rpow : M ^ (-(d : ℝ) / α) * R ^ (-(d : ℝ)) ≤ R' ^ (-(d : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hR'_pos hR'_le (neg_nonpos.mpr (Nat.cast_nonneg d))
      refine le_trans ?_ h1
      rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hR.le, ← Real.rpow_mul hM_pos.le,
        show α⁻¹ * -(d : ℝ) = -(d : ℝ) / α by ring]
    have ht_lo' : a₀ * stableLikeScale β α R' ≤ t := by
      rw [hΦR']
      have ha₀_le : a₀ ≤ 2 * κ₁ := (min_le_right a κ₁).trans (by linarith)
      calc a₀ * (t / (2 * κ₁)) ≤ (2 * κ₁) * (t / (2 * κ₁)) :=
            mul_le_mul_of_nonneg_right ha₀_le (div_nonneg ht0.le (by positivity))
        _ = t := mul_div_cancel₀ t (by positivity)
    have ht_hi' : t ≤ 2 * κ₁ * stableLikeScale β α R' := by
      rw [hΦR', mul_div_cancel₀ t (by positivity)]
    calc c * R ^ (-(d : ℝ))
        = c₀ * (M ^ (-(d : ℝ) / α) * R ^ (-(d : ℝ))) := by dsimp only [c]; ring
      _ ≤ c₀ * R' ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left hR'_rpow hc₀.le
      _ ≤ p t x y := hbase hR'_pos ht_lo' ht_hi' x y (hxy.trans hR_le_R')

end NashGBoundAndNearDiagonal

end ProbabilityTheory
