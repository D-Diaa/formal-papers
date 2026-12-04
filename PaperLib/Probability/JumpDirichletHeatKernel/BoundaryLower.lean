module

public import PaperLib.Probability.JumpDirichletHeatKernel.BoundaryUpper
public import PaperLib.Probability.JumpDirichletHeatKernel.LowerSurvival
public import PaperLib.Probability.JumpDirichletHeatKernel.TangentGraph
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceLower

/-!
# Small-Time Boundary Dirichlet Heat-Kernel Lower Bounds on $C^{1,\eta}$ Open Sets

This module establishes the interior-mass localization, scale-invariant interior lower bound,
two-step interior bridge, short-range/sub-exponential small-time boundary lower bound (Kim–Kim
Clause 1b), and cross-component single-jump lower bound (Kim–Kim Clause 3) on uniform $C^{1,\eta}$
open sets $D \subseteq \mathbb{R}^d$ ($d \ge 1$, $\alpha / 2 < \eta \le 1$).

## Main declarations

* `dirichletBoundaryFactor_anti_time`, `stableLikeSmallTimeProfile_le_diag`: elementary time
  antitonicity of the boundary factor and diagonal upper bound for the small-time profile.
* `exists_c1Holder_interior_mass_lower`: uniform interior-mass lower bound on
  $\{u \in D \cap B(x, K s^{1/\alpha}) : \delta_D(u) \ge \varepsilon s^{1/\alpha}\}$.
* `exists_open_interior_lower_scaled`: scale-invariant interior killed heat-kernel lower bound
  for $r \in (0, 1]$ and $t \in (0, c_{\mathrm{ratio}} r^\alpha]$.
* `exists_c1Holder_twoStep_lower`: unified two-step Chapman–Kolmogorov boundary-decay lower bound.
* `exists_c1Holder_smallTime_lower`: small-time boundary lower bound for $\beta \le 1$ or
  $\|x - y\| \le 4 / 5$ (Kim–Kim Clause 1b).
* `exists_c1Holder_crossComponent_lower`: far-field single-jump lower bound for $1 < \beta < \infty$
  and $\|x - y\| \ge 4 / 5$ (Kim–Kim Clause 3).
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section ProfileAndBoundaryHelpers

/-- Time antitonicity of the boundary factor: for $0 < s \le t$,
$\mathrm{bf}(t, x) \le \mathrm{bf}(s, x)$. -/
theorem dirichletBoundaryFactor_anti_time {d : ℕ} {α : ℝ} (hα : 0 < α)
    (D : Set (EuclideanSpace ℝ (Fin d))) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletBoundaryFactor α D t x ≤ dirichletBoundaryFactor α D s x := by
  have ht : 0 < t := hs.trans_le hst
  rw [dirichletBoundaryFactor_of_pos α D ht x, dirichletBoundaryFactor_of_pos α D hs x]
  have hpow : s ^ α⁻¹ ≤ t ^ α⁻¹ := Real.rpow_le_rpow hs.le hst (inv_nonneg.mpr hα.le)
  have hdiv : boundaryDist D x / t ^ α⁻¹ ≤ boundaryDist D x / s ^ α⁻¹ :=
    div_le_div_of_nonneg_left (boundaryDist_nonneg D x) (Real.rpow_pos_of_pos hs _) hpow
  exact Real.rpow_le_rpow
    (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg ht.le _)))
    (min_le_min le_rfl hdiv) (by positivity)

/-- Uniform diagonal upper bound for `stableLikeSmallTimeProfile`: for $0 < s \le T$ and $r \ge 0$,
$\Psi^1_{a, b, T}(s, r) \le \max(1, T^{1 + d/\alpha}, T^{d/\alpha})\,s^{-d/\alpha}$. -/
theorem stableLikeSmallTimeProfile_le_diag (β : ℝ≥0∞) (d : ℕ) {α a b T s r : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hs : 0 < s) (hsT : s ≤ T) (hr : 0 ≤ r) :
    stableLikeSmallTimeProfile β d α a b T s r ≤
      max 1 (max (T ^ (1 + (d : ℝ) / α)) (T ^ ((d : ℝ) / α))) * s ^ (-(d : ℝ) / α) := by
  have hT : 0 < T := hs.trans_le hsT
  set M : ℝ := max 1 (max (T ^ (1 + (d : ℝ) / α)) (T ^ ((d : ℝ) / α)))
  have h1M : 1 ≤ M := le_max_left _ _
  have hs_pow_nn : 0 ≤ s ^ (-(d : ℝ) / α) := Real.rpow_nonneg hs.le _
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [stableLikeSmallTimeProfile_zero_right hs hT]
    exact le_mul_of_one_le_left hs_pow_nn h1M
  · by_cases hβ1 : β ≤ 1
    · rw [stableLikeSmallTimeProfile_of_le_one hβ1 hs hT hr_pos]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left hs_pow_nn h1M)
    · push Not at hβ1
      by_cases hr1 : r < 1
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 hs hT hr_pos hr1]
        exact (min_le_left _ _).trans (le_mul_of_one_le_left hs_pow_nn h1M)
      · push Not at hr1
        by_cases hβtop : β ≠ ⊤
        · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop hs hT hr1]
          have hmin_nn : 0 ≤ min
              (r * (truncatedPosLog (T * r / s)) ^ ((β.toReal - 1) / β.toReal))
              (r ^ β.toReal) :=
            le_min (mul_nonneg hr_pos.le (Real.rpow_nonneg (truncatedPosLog_nonneg _) _))
              (Real.rpow_nonneg hr_pos.le _)
          have hexp_le1 : Real.exp (-a * min
              (r * (truncatedPosLog (T * r / s)) ^ ((β.toReal - 1) / β.toReal))
              (r ^ β.toReal)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          have hs_eq : s = s ^ (1 + (d : ℝ) / α) * s ^ (-(d : ℝ) / α) := by
            rw [← Real.rpow_add hs, show (1 + (d : ℝ) / α) + -(d : ℝ) / α = 1 by ring,
              Real.rpow_one]
          have hs_le : s ^ (1 + (d : ℝ) / α) ≤ M :=
            (Real.rpow_le_rpow hs.le hsT (by positivity)).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          calc s * Real.exp (-a * min
                (r * (truncatedPosLog (T * r / s)) ^ ((β.toReal - 1) / β.toReal))
                (r ^ β.toReal))
              ≤ s * 1 := mul_le_mul_of_nonneg_left hexp_le1 hs.le
            _ = s ^ (1 + (d : ℝ) / α) * s ^ (-(d : ℝ) / α) := by rw [mul_one, ← hs_eq]
            _ ≤ M * s ^ (-(d : ℝ) / α) := mul_le_mul_of_nonneg_right hs_le hs_pow_nn
        · push Not at hβtop; subst hβtop
          rw [stableLikeSmallTimeProfile_of_top hs hT hr1]
          have hbase_le1 : s / (T * r) ≤ 1 :=
            (div_le_one (mul_pos hT hr_pos)).mpr (hsT.trans (le_mul_of_one_le_right hT.le hr1))
          have hrp_le1 : (s / (T * r)) ^ (a * r) ≤ 1 :=
            Real.rpow_le_one (div_nonneg hs.le (mul_nonneg hT.le hr_pos.le)) hbase_le1
              (mul_nonneg ha hr_pos.le)
          have hone_eq : (1 : ℝ) = s ^ ((d : ℝ) / α) * s ^ (-(d : ℝ) / α) := by
            rw [← Real.rpow_add hs, show (d : ℝ) / α + -(d : ℝ) / α = 0 by ring, Real.rpow_zero]
          have hs_le : s ^ ((d : ℝ) / α) ≤ M :=
            (Real.rpow_le_rpow hs.le hsT (div_nonneg (Nat.cast_nonneg d) hα.le)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
          calc (s / (T * r)) ^ (a * r) ≤ 1 := hrp_le1
            _ = s ^ ((d : ℝ) / α) * s ^ (-(d : ℝ) / α) := hone_eq
            _ ≤ M * s ^ (-(d : ℝ) / α) := mul_le_mul_of_nonneg_right hs_le hs_pow_nn

/-- Translation invariance of the exterior radial power integral
$\int_{B(x, r)^c} \|u - x\|^{-d - \alpha}\,du = \int_{B(0, r)^c} \|h\|^{-d - \alpha}\,dh$. -/
private lemma integrableOn_and_integral_compl_ball_shift {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) :
    ∃ C ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u - x‖ ^ (-(d : ℝ) - α))
        (Metric.ball x r)ᶜ volume ∧
      ∫ u in (Metric.ball x r)ᶜ, ‖u - x‖ ^ (-(d : ℝ) - α) ≤ C * r ^ (-α) := by
  obtain ⟨C, hC_nn, htail⟩ := integral_compl_ball_norm_rpow_le hd (γ := 0) hα
  refine ⟨C, hC_nn, fun x {r} hr ↦ ?_⟩
  obtain ⟨hint0, hbd0⟩ := htail hr
  have hexp1 : (0 : ℝ) - (d : ℝ) - α = -(d : ℝ) - α := by ring
  have hexp2 : (0 : ℝ) - α = -α := by ring
  rw [hexp1] at hint0 hbd0
  rw [hexp2] at hbd0
  have hmeas0 : MeasurableSet ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ) :=
    Metric.isOpen_ball.isClosed_compl.measurableSet
  have hmeasx : MeasurableSet ((Metric.ball x r)ᶜ) :=
    Metric.isOpen_ball.isClosed_compl.measurableSet
  have hcomp_eq : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (Metric.ball x r)ᶜ.indicator (fun u ↦ ‖u - x‖ ^ (-(d : ℝ) - α)) (h + x)) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ.indicator
        (fun h ↦ ‖h‖ ^ (-(d : ℝ) - α)) := by
    ext h
    by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ
    · have hhx : h + x ∈ (Metric.ball x r)ᶜ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hh
      simp [Set.indicator_of_mem hh, Set.indicator_of_mem hhx]
    · have hhx : h + x ∉ (Metric.ball x r)ᶜ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hh
      simp [Set.indicator_of_notMem hh, Set.indicator_of_notMem hhx]
  have hint_ind0 : Integrable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ.indicator
        (fun h ↦ ‖h‖ ^ (-(d : ℝ) - α))) volume :=
    (integrable_indicator_iff hmeas0).mpr hint0
  have hint_x : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u - x‖ ^ (-(d : ℝ) - α))
      (Metric.ball x r)ᶜ volume := by
    rw [← integrable_indicator_iff hmeasx]
    have hcomp := hint_ind0.comp_sub_right x
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ.indicator
          (fun h ↦ ‖h‖ ^ (-(d : ℝ) - α)) (u - x)) =
        (Metric.ball x r)ᶜ.indicator (fun u ↦ ‖u - x‖ ^ (-(d : ℝ) - α)) := by
      ext u
      have := congr_fun hcomp_eq (u - x)
      simpa using this.symm
    rwa [heq] at hcomp
  have hint_eq : ∫ u in (Metric.ball x r)ᶜ, ‖u - x‖ ^ (-(d : ℝ) - α) =
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ‖h‖ ^ (-(d : ℝ) - α) := by
    rw [← integral_indicator hmeasx, ← integral_indicator hmeas0,
      ← integral_add_right_eq_self
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          (Metric.ball x r)ᶜ.indicator (fun z ↦ ‖z - x‖ ^ (-(d : ℝ) - α)) u) x,
      hcomp_eq]
  exact ⟨hint_x, hint_eq ▸ hbd0⟩

/-- Scaling identity $s \cdot (K \cdot s^{\alpha^{-1}})^{-\alpha} = K^{-\alpha}$ for
$K > 0$, $s > 0$, $\alpha > 0$. -/
private lemma mul_scale_rpow_neg_alpha {α K s : ℝ} (hα : 0 < α) (hK : 0 < K) (hs : 0 < s) :
    s * (K * s ^ α⁻¹) ^ (-α) = K ^ (-α) := by
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le,
    show α⁻¹ * -α = (-1 : ℝ) by field_simp, Real.rpow_neg_one]
  field_simp [hs.ne']

/-- Scaling identity $(K \cdot s^{\alpha^{-1}})^d \cdot s^{-d / \alpha} = K^d$ for
$K > 0$, $s > 0$, $\alpha > 0$. -/
private lemma pow_scale_mul_rpow_neg_dim {d : ℕ} {α K s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    (K * s ^ α⁻¹) ^ d * s ^ (-(d : ℝ) / α) = K ^ d := by
  rw [mul_pow, mul_assoc, ← Real.rpow_natCast (s ^ α⁻¹) d, ← Real.rpow_mul hs.le,
    ← Real.rpow_add hs, show α⁻¹ * (d : ℝ) + -(d : ℝ) / α = 0 by field_simp; ring,
    Real.rpow_zero, mul_one]

/-- Helper: $\min(a, c \cdot b) \ge c \cdot \min(a, b)$ whenever $a \ge 0$, $b \ge 0$,
$0 \le c \le 1$. -/
private lemma mul_min_le_min_mul_right {a b c : ℝ} (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * min a b ≤ min a (c * b) := by
  rw [mul_min_of_nonneg _ _ hc0]
  exact min_le_min (mul_le_of_le_one_left ha hc1) le_rfl

end ProfileAndBoundaryHelpers

section InteriorMassLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Small-Time Interior-Mass Localization Lower Bound**: on every uniform $C^{1,\eta}$ open set
$D \subseteq \mathbb{R}^d$ ($d \ge 1$, $\alpha / 2 < \eta \le 1$) with nonempty complement, a
uniform positive fraction of the boundary survival mass $c_{\mathrm{mass}}\,\mathrm{bf}(s, x)$
is supported on points $u \in D \cap B(x, K s^{1/\alpha})$ with
$\delta_D(u) \ge \varepsilon s^{1/\alpha}$. -/
theorem exists_c1Holder_interior_mass_lower (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) :
    ∃ K ≥ (1 : ℝ), ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ c_mass > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ s ∈ Ioc 0 T, ∀ x ∈ D,
          c_mass * dirichletBoundaryFactor α D s x ≤
            ∫ u in {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧
              ε * s ^ α⁻¹ ≤ boundaryDist D u}, pD D s x u := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨c_lo, hc_lo_pos, hsurv⟩ :=
    exists_c1Holder_survivalProb_lower hd hsys hη_lo hη_hi hr₀ hΛ₀ hT
  obtain ⟨_, _, hone_all⟩ := exists_c1Holder_oneSided_upper hd hsys
  obtain ⟨_, _, c₁, hc₁, hone⟩ := hone_all hη_lo hη_hi hr₀ hΛ₀ hT
  obtain ⟨γ_up, _, hup_all⟩ := exists_c1Holder_smallTime_upper hd hsys
  obtain ⟨C₂_up, hC₂_up1, c_up, hc_up1, hup⟩ := hup_all hη_lo hη_hi hr₀ hΛ₀ hT
  obtain ⟨C_tail, hC_tail_nn, htail⟩ := integrableOn_and_integral_compl_ball_shift hd hα
  set M_diag : ℝ := max 1 (max (T ^ (1 + (d : ℝ) / α)) (T ^ ((d : ℝ) / α)))
  have hM_diag_ge1 : 1 ≤ M_diag := le_max_left _ _
  have hM_diag_pos : 0 < M_diag := zero_lt_one.trans_le hM_diag_ge1
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  -- Choose `K ≥ 1` so the outer tail `c₁ * C_tail * K ^ (-α) ≤ c_lo / 4`.
  set K : ℝ := max 1 ((4 * c₁ * (C_tail + 1) / c_lo) ^ α⁻¹)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hK_tail : c₁ * C_tail * K ^ (-α) ≤ c_lo / 4 := by
    have hbase_pos : 0 < 4 * c₁ * (C_tail + 1) / c_lo := by
      have : 0 < c₁ := zero_lt_one.trans_le hc₁
      positivity
    have hK_pow : 4 * c₁ * (C_tail + 1) / c_lo ≤ K ^ α := by
      calc 4 * c₁ * (C_tail + 1) / c_lo
          = ((4 * c₁ * (C_tail + 1) / c_lo) ^ α⁻¹) ^ α := by
            rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
        _ ≤ K ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) (le_max_right _ _) hα.le
    have hK_neg : K ^ (-α) ≤ c_lo / (4 * c₁ * (C_tail + 1)) := by
      rw [Real.rpow_neg hK_pos.le]
      calc (K ^ α)⁻¹ ≤ (4 * c₁ * (C_tail + 1) / c_lo)⁻¹ :=
            (inv_le_inv₀ (Real.rpow_pos_of_pos hK_pos _) hbase_pos).mpr hK_pow
        _ = c_lo / (4 * c₁ * (C_tail + 1)) := inv_div _ _
    have h1 : c₁ * C_tail * K ^ (-α) ≤ c₁ * (C_tail + 1) * (c_lo / (4 * c₁ * (C_tail + 1))) := by
      have hc1_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
      calc c₁ * C_tail * K ^ (-α)
          ≤ c₁ * (C_tail + 1) * K ^ (-α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc1_pos.le)
              (Real.rpow_nonneg hK_pos.le _)
        _ ≤ c₁ * (C_tail + 1) * (c_lo / (4 * c₁ * (C_tail + 1))) :=
            mul_le_mul_of_nonneg_left hK_neg (by positivity)
    have h2 : c₁ * (C_tail + 1) * (c_lo / (4 * c₁ * (C_tail + 1))) = c_lo / 4 := by
      have hc1_ne : c₁ ≠ 0 := (zero_lt_one.trans_le hc₁).ne'
      have hCt_ne : C_tail + 1 ≠ 0 := by linarith
      field_simp [hc1_ne, hCt_ne]
    linarith
  -- Choose `ε ∈ (0, 1]` so the boundary collar mass `C_col * ε ^ (α / 2) ≤ c_lo / 4`.
  set C_col : ℝ := c_up * M_diag * ω_d * K ^ d
  have hC_col_pos : 0 < C_col := by have : 0 < c_up := zero_lt_one.trans_le hc_up1; positivity
  set ε : ℝ := min 1 ((c_lo / (4 * C_col)) ^ (2 / α))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_col : C_col * ε ^ (α / 2) ≤ c_lo / 4 := by
    have hbase_pos : 0 < c_lo / (4 * C_col) := by positivity
    have hpow : ε ^ (α / 2) ≤ c_lo / (4 * C_col) := by
      calc ε ^ (α / 2) ≤ ((c_lo / (4 * C_col)) ^ (2 / α)) ^ (α / 2) :=
            Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by positivity)
        _ = (c_lo / (4 * C_col)) ^ ((2 / α) * (α / 2)) := by
            rw [← Real.rpow_mul hbase_pos.le]
        _ = c_lo / (4 * C_col) := by
            rw [show (2 / α) * (α / 2) = 1 by field_simp, Real.rpow_one]
    calc C_col * ε ^ (α / 2) ≤ C_col * (c_lo / (4 * C_col)) :=
          mul_le_mul_of_nonneg_left hpow hC_col_pos.le
      _ = c_lo / 4 := by field_simp [hC_col_pos.ne']
  refine ⟨K, hK_ge1, ε, ⟨hε_pos, hε_le1⟩, c_lo / 2, half_pos hc_lo_pos,
    fun {D} hD hDc s hs x hxD ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs_le : s ≤ T := hs.2
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  have hbf_nn : 0 ≤ dirichletBoundaryFactor α D s x := dirichletBoundaryFactor_nonneg α D s x
  set r_s : ℝ := K * s ^ α⁻¹
  have hrs_pos : 0 < r_s := mul_pos hK_pos (Real.rpow_pos_of_pos hs_pos _)
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r_s
  set S_out : Set (EuclideanSpace ℝ (Fin d)) := D \ B
  set S_col : Set (EuclideanSpace ℝ (Fin d)) :=
    {u ∈ D | u ∈ B ∧ boundaryDist D u < ε * s ^ α⁻¹}
  set S_good : Set (EuclideanSpace ℝ (Fin d)) :=
    {u ∈ D | u ∈ B ∧ ε * s ^ α⁻¹ ≤ boundaryDist D u}
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hD_meas : MeasurableSet D := hD.isOpen.measurableSet
  have hS_out_meas : MeasurableSet S_out := hD_meas.diff hB_meas
  have hS_col_meas : MeasurableSet S_col := by
    rw [show S_col = D ∩ B ∩ {u | boundaryDist D u < ε * s ^ α⁻¹} from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (hD_meas.inter hB_meas).inter
      (measurableSet_lt (continuous_boundaryDist D).measurable measurable_const)
  have hS_good_meas : MeasurableSet S_good := by
    rw [show S_good = D ∩ B ∩ {u | ε * s ^ α⁻¹ ≤ boundaryDist D u} from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (hD_meas.inter hB_meas).inter
      (measurableSet_le measurable_const (continuous_boundaryDist D).measurable)
  have hint_D : IntegrableOn (pD D s x) D volume := hpD.integrableOn hs_pos x
  have hsplit1 : ∫ u in D, pD D s x u =
      (∫ u in D ∩ B, pD D s x u) + ∫ u in S_out, pD D s x u := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      hS_out_meas (hint_D.mono_set inter_subset_left) (hint_D.mono_set sdiff_subset),
      inter_union_sdiff]
  have hgood_col_disj : Disjoint S_good S_col :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.2 h2.2.2
  have hgood_col_union : S_good ∪ S_col = D ∩ B := by
    ext u
    simp only [S_good, S_col, mem_union, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : ε * s ^ α⁻¹ ≤ boundaryDist D u
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, lt_of_not_ge hle⟩
  have hsplit2 : ∫ u in D ∩ B, pD D s x u =
      (∫ u in S_good, pD D s x u) + ∫ u in S_col, pD D s x u := by
    rw [← hgood_col_union, setIntegral_union hgood_col_disj hS_col_meas
      (hint_D.mono_set fun _ h ↦ h.1) (hint_D.mono_set fun _ h ↦ h.1)]
  -- Bound 1: outer tail `∫ u in S_out, pD D s x u ≤ (c_lo / 4) * bf(s, x)`.
  have hI_out : ∫ u in S_out, pD D s x u ≤ (c_lo / 4) * dirichletBoundaryFactor α D s x := by
    obtain ⟨hint_tail, htail_bd⟩ := htail x hrs_pos
    set M_out : ℝ := c₁ * dirichletBoundaryFactor α D s x * s
    have hM_out_nn : 0 ≤ M_out := mul_nonneg (mul_nonneg (zero_le_one.trans hc₁) hbf_nn) hs_pos.le
    have hpt_out : ∀ u ∈ S_out, pD D s x u ≤ M_out * ‖u - x‖ ^ (-(d : ℝ) - α) := by
      intro u hu
      have hne : x ≠ u := by
        intro h; subst h; exact hu.2 (Metric.mem_ball_self hrs_pos)
      have hB_bound := (hone hD hDc s hs x hxD u hu.1).2
      simp only [hne, ↓reduceIte] at hB_bound
      calc pD D s x u
          ≤ c₁ * dirichletBoundaryFactor α D s x * (s * ‖x - u‖ ^ (-(d : ℝ) - α)) :=
            hB_bound.trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
              (mul_nonneg (zero_le_one.trans hc₁) hbf_nn))
        _ = M_out * ‖u - x‖ ^ (-(d : ℝ) - α) := by
            rw [norm_sub_rev x u]; dsimp only [M_out]; ring
    have hsub_compl : S_out ⊆ Bᶜ := fun _ hu ↦ hu.2
    have h1 : ∫ u in S_out, pD D s x u ≤
        ∫ u in S_out, M_out * ‖u - x‖ ^ (-(d : ℝ) - α) :=
      setIntegral_mono_on (hint_D.mono_set sdiff_subset)
        ((hint_tail.mono_set hsub_compl).const_mul M_out) hS_out_meas hpt_out
    have h2 : ∫ u in S_out, M_out * ‖u - x‖ ^ (-(d : ℝ) - α) ≤
        ∫ u in Bᶜ, M_out * ‖u - x‖ ^ (-(d : ℝ) - α) :=
      setIntegral_mono_set (hint_tail.const_mul M_out)
        (ae_of_all _ fun u ↦ mul_nonneg hM_out_nn (Real.rpow_nonneg (norm_nonneg _) _))
        hsub_compl.eventuallySubset
    have h2_eq : ∫ u in Bᶜ, M_out * ‖u - x‖ ^ (-(d : ℝ) - α) =
        M_out * ∫ u in Bᶜ, ‖u - x‖ ^ (-(d : ℝ) - α) := integral_const_mul _ _
    calc ∫ u in S_out, pD D s x u
        ≤ M_out * ∫ u in Bᶜ, ‖u - x‖ ^ (-(d : ℝ) - α) := h1.trans (h2.trans_eq h2_eq)
      _ ≤ M_out * (C_tail * r_s ^ (-α)) := mul_le_mul_of_nonneg_left htail_bd hM_out_nn
      _ = c₁ * C_tail * (s * r_s ^ (-α)) * dirichletBoundaryFactor α D s x := by
          dsimp only [M_out]; ring
      _ = c₁ * C_tail * K ^ (-α) * dirichletBoundaryFactor α D s x := by
          rw [show s * r_s ^ (-α) = K ^ (-α) from mul_scale_rpow_neg_alpha hα hK_pos hs_pos]
      _ ≤ (c_lo / 4) * dirichletBoundaryFactor α D s x :=
          mul_le_mul_of_nonneg_right hK_tail hbf_nn
  -- Bound 2: boundary collar `∫ u in S_col, pD D s x u ≤ (c_lo / 4) * bf(s, x)`.
  have hI_col : ∫ u in S_col, pD D s x u ≤ (c_lo / 4) * dirichletBoundaryFactor α D s x := by
    set M_col : ℝ := c_up * M_diag * dirichletBoundaryFactor α D s x *
      ε ^ (α / 2) * s ^ (-(d : ℝ) / α)
    have hM_col_nn : 0 ≤ M_col := by
      have : 0 ≤ c_up := zero_le_one.trans hc_up1; positivity
    have hpt_col : ∀ u ∈ S_col, pD D s x u ≤ M_col := by
      intro u hu
      have hbf_u : dirichletBoundaryFactor α D s u ≤ ε ^ (α / 2) := by
        rw [dirichletBoundaryFactor_of_pos α D hs_pos u]
        have hdiv : boundaryDist D u / s ^ α⁻¹ ≤ ε :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hs_pos _)).mpr hu.2.2.le
        exact Real.rpow_le_rpow
          (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D u) (Real.rpow_nonneg hs_pos.le _)))
          ((min_le_right _ _).trans hdiv) (by positivity)
      have hprof_le : stableLikeSmallTimeProfile β d α C₂_up⁻¹ γ_up⁻¹ T s (‖x - u‖ / 6) ≤
          M_diag * s ^ (-(d : ℝ) / α) :=
        stableLikeSmallTimeProfile_le_diag β d hα
          (inv_nonneg.mpr (zero_le_one.trans hC₂_up1)) hs_pos hs_le
          (div_nonneg (norm_nonneg _) (by norm_num))
      have hup_u := hup hD hDc s hs x hxD u hu.1
      have h1 : c_up * dirichletBoundaryFactor α D s x * dirichletBoundaryFactor α D s u ≤
          c_up * dirichletBoundaryFactor α D s x * ε ^ (α / 2) :=
        mul_le_mul_of_nonneg_left hbf_u (mul_nonneg (zero_le_one.trans hc_up1) hbf_nn)
      calc pD D s x u
          ≤ c_up * dirichletBoundaryFactor α D s x * dirichletBoundaryFactor α D s u *
              stableLikeSmallTimeProfile β d α C₂_up⁻¹ γ_up⁻¹ T s (‖x - u‖ / 6) := hup_u
        _ ≤ (c_up * dirichletBoundaryFactor α D s x * ε ^ (α / 2)) *
              (M_diag * s ^ (-(d : ℝ) / α)) :=
            mul_le_mul h1 hprof_le (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
              (by have : 0 ≤ c_up := zero_le_one.trans hc_up1; positivity)
        _ = M_col := by dsimp only [M_col]; ring
    have hsub_B : S_col ⊆ B := fun _ hu ↦ hu.2.1
    have h1 : ∫ u in S_col, pD D s x u ≤ ∫ _u in S_col, M_col :=
      setIntegral_mono_on (hint_D.mono_set fun _ h ↦ h.1)
        ((integrableOn_const measure_ball_lt_top.ne).mono_set hsub_B) hS_col_meas hpt_col
    have h2 : ∫ _u in S_col, M_col ≤ ∫ _u in B, M_col :=
      setIntegral_mono_set (integrableOn_const measure_ball_lt_top.ne)
        (ae_of_all _ fun _ ↦ hM_col_nn) hsub_B.eventuallySubset
    have h2_eq : ∫ _u in B, M_col = r_s ^ d * ω_d * M_col := by
      rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d x hrs_pos]
    calc ∫ u in S_col, pD D s x u
        ≤ r_s ^ d * ω_d * M_col := h1.trans (h2.trans_eq h2_eq)
      _ = c_up * M_diag * ω_d * (r_s ^ d * s ^ (-(d : ℝ) / α)) *
            ε ^ (α / 2) * dirichletBoundaryFactor α D s x := by
          dsimp only [M_col]; ring
      _ = C_col * ε ^ (α / 2) * dirichletBoundaryFactor α D s x := by
          rw [show r_s ^ d * s ^ (-(d : ℝ) / α) = K ^ d from pow_scale_mul_rpow_neg_dim hα hs_pos]
      _ ≤ (c_lo / 4) * dirichletBoundaryFactor α D s x :=
          mul_le_mul_of_nonneg_right hε_col hbf_nn
  have hsurv_x : c_lo * dirichletBoundaryFactor α D s x ≤ ∫ u in D, pD D s x u := by
    simpa only [survivalProb_apply] using hsurv hD hDc s hs x hxD
  linarith [hsurv_x, hsplit1, hsplit2, hI_out, hI_col]

end InteriorMassLower

section ScaledInteriorLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Scale-Invariant Interior Killed Heat-Kernel Lower Bound**: for every ratio $c_{\mathrm{ratio}}
> 0$, there exists $c > 0$ depending only on the jump kernel and $c_{\mathrm{ratio}}$ such that for
every open set $D \subseteq \mathbb{R}^d$, every $r \in (0, 1]$, every
$t \in (0, c_{\mathrm{ratio}} r^\alpha]$, all $u, v \in D$ with $B(u, r) \subseteq D$ and
$B(v, r) \subseteq D$, and every $R_{\mathrm{bd}} > 0$ with $\|u - v\| \le R_{\mathrm{bd}}$,
$$c \min\bigl(t^{-d/\alpha},\,t\,j_{\beta, d, \alpha, \psi}(R_{\mathrm{bd}} + r / 2)\bigr) \le
p_D(t, u, v).$$ -/
theorem exists_open_interior_lower_scaled (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (c_ratio : ℝ) :
    ∃ c > (0 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ {t : ℝ}, t ∈ Ioc 0 (c_ratio * r ^ α) →
      ∀ {u v : EuclideanSpace ℝ (Fin d)},
        Metric.ball u r ⊆ D → Metric.ball v r ⊆ D →
        ∀ {R_bd : ℝ}, 0 < R_bd → ‖u - v‖ ≤ R_bd →
          c * min (t ^ (-(d : ℝ) / α))
            (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)) ≤ pD D t u v := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨c_time, hc_time_pos, c_lo, hc_lo_pos, hint⟩ := exists_open_interior_lower hsys
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  -- Fix step count `N ≥ 1` so `c_ratio / (N + 1) ≤ c_time * (1 / 2) ^ α`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c_ratio / (c_time * (1 / 2 : ℝ) ^ α))
  set N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hratio_le : c_ratio / ((N : ℝ) + 1) ≤ c_time * (1 / 2 : ℝ) ^ α := by
    rw [div_le_iff₀ hN1_pos]
    have hlt : c_ratio / (c_time * (1 / 2 : ℝ) ^ α) < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) < (N : ℝ) + 1 := by dsimp only [N]; push_cast; linarith
      exact hN₀.trans this
    have hmul := (div_lt_iff₀ (mul_pos hc_time_pos (Real.rpow_pos_of_pos (by norm_num) α))).mp hlt
    linarith
  set κ_step : ℝ := c_lo * min ((c_time * (1 / 2 : ℝ) ^ α) ^ (-(d : ℝ) / α))
    (c_time / ((N : ℝ) + 1))
  have hκ_step_pos : 0 < κ_step :=
    mul_pos hc_lo_pos
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (div_pos hc_time_pos hN1_pos))
  set V_unit : ℝ := (1 / 2 : ℝ) ^ d * ω_d
  have hV_unit_pos : 0 < V_unit := mul_pos (pow_pos (by norm_num) d) hω_pos
  set κ_N : ℝ := κ_step ^ N * V_unit ^ (N - 1)
  have hκ_N_pos : 0 < κ_N := mul_pos (pow_pos hκ_step_pos N) (pow_pos hV_unit_pos (N - 1))
  set c_mid : ℝ := V_unit * κ_N * (c_lo / ((N : ℝ) + 1))
  have hc_mid_pos : 0 < c_mid := by positivity
  set c_final : ℝ := min c_lo c_mid
  refine ⟨c_final, lt_min hc_lo_pos hc_mid_pos,
    fun {D} hD {r} hr hr1 {t} ht {u v} huD hvD {R_bd} hR_bd huv ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have hmin_nn : 0 ≤ min (t ^ (-(d : ℝ) / α))
      (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)) :=
    le_min (Real.rpow_nonneg ht_pos.le _)
      (mul_nonneg ht_pos.le (stableLikeRadialProfile_nonneg d α hψ _))
  by_cases ht_sm : t ≤ c_time * r ^ α
  · have h1 := hint hD hr hr1 ⟨ht_pos, ht_sm⟩ huD hvD
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hmin_nn).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc_lo_pos.le) h1
    split_ifs with h_eq
    · exact min_le_left _ _
    · have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
      have hj_le : stableLikeRadialProfile β d α ψ (R_bd + r / 2) ≤
          stableLikeRadialProfile β d α ψ ‖u - v‖ :=
        stableLikeRadialProfile_antitoneOn d hα.le hψ (mem_Ioi.mpr hnorm_pos)
          (mem_Ioi.mpr (by positivity)) (by linarith)
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hj_le ht_pos.le)
  · push Not at ht_sm
    -- `c_time * r^α < t ≤ c_ratio * r^α`. Split into `N` steps inside `B(u, r)` plus 1 jump to `v`.
    set τ : ℝ := t / ((N : ℝ) + 1)
    have hτ_pos : 0 < τ := div_pos ht_pos hN1_pos
    have hτ_le_t : τ ≤ t := div_le_self ht_pos.le hN1_ge1
    have hτ_hi : τ ≤ c_time * (r / 2) ^ α := by
      have h1 : τ ≤ (c_ratio / ((N : ℝ) + 1)) * r ^ α := by
        dsimp only [τ]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ht.2 hN1_pos.le
      calc τ ≤ (c_ratio / ((N : ℝ) + 1)) * r ^ α := h1
        _ ≤ (c_time * (1 / 2 : ℝ) ^ α) * r ^ α :=
            mul_le_mul_of_nonneg_right hratio_le (Real.rpow_nonneg hr.le _)
        _ = c_time * (r / 2) ^ α := by
            rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le,
              one_div_mul_eq_div]
    have hτ_lo : (c_time / ((N : ℝ) + 1)) * r ^ α ≤ τ := by
      dsimp only [τ]; rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ht_sm.le hN1_pos.le
    have hstep_bd : ∀ z ∈ Metric.ball u (r / 2), ∀ w ∈ Metric.ball u (r / 2),
        κ_step * r ^ (-(d : ℝ)) ≤ pD (Metric.ball u r) τ z w := by
      intro z hz w hw
      have hz_sub : Metric.ball z (r / 2) ⊆ Metric.ball u r := fun q hq ↦ by
        rw [Metric.mem_ball] at hq hz ⊢; exact (dist_triangle q z u).trans_lt (by linarith)
      have hw_sub : Metric.ball w (r / 2) ⊆ Metric.ball u r := fun q hq ↦ by
        rw [Metric.mem_ball] at hq hw ⊢; exact (dist_triangle q w u).trans_lt (by linarith)
      have h1 := hint Metric.isOpen_ball (half_pos hr) (by linarith) ⟨hτ_pos, hτ_hi⟩ hz_sub hw_sub
      have hpow_hi : (c_time * (1 / 2 : ℝ) ^ α) ^ (-(d : ℝ) / α) * r ^ (-(d : ℝ)) ≤
          τ ^ (-(d : ℝ) / α) := by
        have hbase_eq : c_time * (r / 2) ^ α = (c_time * (1 / 2 : ℝ) ^ α) * r ^ α := by
          rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le, one_div_mul_eq_div]
        have hr_pow : (r ^ α) ^ (-(d : ℝ) / α) = r ^ (-(d : ℝ)) := by
          rw [← Real.rpow_mul hr.le, show α * (-(d : ℝ) / α) = -(d : ℝ) by field_simp]
        calc (c_time * (1 / 2 : ℝ) ^ α) ^ (-(d : ℝ) / α) * r ^ (-(d : ℝ))
            = (c_time * (1 / 2 : ℝ) ^ α) ^ (-(d : ℝ) / α) * (r ^ α) ^ (-(d : ℝ) / α) := by
                rw [hr_pow]
          _ = (c_time * (r / 2) ^ α) ^ (-(d : ℝ) / α) := by
                rw [← Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _), ← hbase_eq]
          _ ≤ τ ^ (-(d : ℝ) / α) := Real.rpow_le_rpow_of_nonpos hτ_pos hτ_hi
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα.le)
      refine le_trans ?_ h1
      dsimp only [κ_step]
      rw [mul_assoc, min_mul_of_nonneg _ _ (Real.rpow_nonneg hr.le _)]
      refine mul_le_mul_of_nonneg_left ?_ hc_lo_pos.le
      split_ifs with hzw
      · exact (min_le_left _ _).trans hpow_hi
      · have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
        have hzw_le : ‖z - w‖ ≤ r := by
          rw [Metric.mem_ball, dist_eq_norm] at hz hw
          have htri := norm_sub_le_norm_sub_add_norm_sub z u w
          rw [norm_sub_rev u w] at htri; linarith
        have hrad : stableLikeRadialProfile β d α ψ ‖z - w‖ = ‖z - w‖ ^ (-(d : ℝ) - α) :=
          stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hψ ⟨hzw_pos, hzw_le.trans hr1⟩
        rw [hrad]
        have hj_lo : r ^ (-(d : ℝ) - α) ≤ ‖z - w‖ ^ (-(d : ℝ) - α) :=
          Real.rpow_le_rpow_of_nonpos hzw_pos hzw_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hmul_lo : (c_time / ((N : ℝ) + 1)) * r ^ (-(d : ℝ)) ≤
            τ * ‖z - w‖ ^ (-(d : ℝ) - α) := by
          calc (c_time / ((N : ℝ) + 1)) * r ^ (-(d : ℝ))
              = (c_time / ((N : ℝ) + 1)) * (r ^ α * r ^ (-(d : ℝ) - α)) := by
                  rw [← Real.rpow_add hr, show α + (-(d : ℝ) - α) = -(d : ℝ) by ring]
            _ = ((c_time / ((N : ℝ) + 1)) * r ^ α) * r ^ (-(d : ℝ) - α) := by ring
            _ ≤ τ * ‖z - w‖ ^ (-(d : ℝ) - α) :=
                mul_le_mul hτ_lo hj_lo (Real.rpow_nonneg hr.le _) hτ_pos.le
        exact min_le_min hpow_hi hmul_lo
    -- Induct `m` steps inside `B(u, r / 2)` keeping exact `r ^ (-d)` scaling.
    have hr_cancel : r ^ (-(d : ℝ)) * r ^ d = 1 := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have hiter : ∀ (m : ℕ), 1 ≤ m →
        ∀ z ∈ Metric.ball u (r / 2), ∀ w ∈ Metric.ball u (r / 2),
          (κ_step ^ m * V_unit ^ (m - 1)) * r ^ (-(d : ℝ)) ≤
            pD (Metric.ball u r) ((m : ℝ) * τ) z w := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
          intro z hz w hw
          rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
          · simpa using hstep_bd z hz w hw
          · have hnτ_pos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hn_pos) hτ_pos
            have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (D := Metric.ball u r)
              Metric.isOpen_ball
            have hck : pD (Metric.ball u r) (((n + 1 : ℕ) : ℝ) * τ) z w =
                ∫ q in Metric.ball u r,
                  pD (Metric.ball u r) ((n : ℝ) * τ) z q * pD (Metric.ball u r) τ q w := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              exact hpB.chapmanKolmogorov hnτ_pos hτ_pos z w
            rw [hck]
            have hsub : Metric.ball u (r / 2) ⊆ Metric.ball u r :=
              Metric.ball_subset_ball (by linarith)
            have hlo1 : ∫ _q in Metric.ball u (r / 2),
                  ((κ_step ^ n * V_unit ^ (n - 1)) * r ^ (-(d : ℝ))) *
                    (κ_step * r ^ (-(d : ℝ))) ≤
                ∫ q in Metric.ball u (r / 2),
                  pD (Metric.ball u r) ((n : ℝ) * τ) z q * pD (Metric.ball u r) τ q w :=
              setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                ((hpB.integrableOn_mul hnτ_pos hτ_pos z w).mono_set hsub)
                Metric.isOpen_ball.measurableSet fun q hq ↦
                  mul_le_mul (ih hn_pos z hz q hq) (hstep_bd q hq w hw)
                    (mul_nonneg hκ_step_pos.le (Real.rpow_nonneg hr.le _))
                    (hpB.nonneg hnτ_pos z q)
            have hlo2 : ∫ q in Metric.ball u (r / 2),
                  pD (Metric.ball u r) ((n : ℝ) * τ) z q * pD (Metric.ball u r) τ q w ≤
                ∫ q in Metric.ball u r,
                  pD (Metric.ball u r) ((n : ℝ) * τ) z q * pD (Metric.ball u r) τ q w :=
              setIntegral_mono_set (hpB.integrableOn_mul hnτ_pos hτ_pos z w)
                (ae_of_all _ fun q ↦ mul_nonneg (hpB.nonneg hnτ_pos z q) (hpB.nonneg hτ_pos q w))
                hsub.eventuallySubset
            rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d u (half_pos hr)] at hlo1
            refine le_trans ?_ (hlo1.trans hlo2)
            have hpowV : V_unit ^ (n + 1 - 1) = V_unit * V_unit ^ (n - 1) := by
              rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hn_pos, pow_succ', Nat.add_sub_cancel]
            have hvol_eq : (r / 2) ^ d * ω_d = V_unit * r ^ d := by
              rw [div_pow, show (r ^ d / 2 ^ d) * ω_d = ((1 / 2 : ℝ) ^ d * ω_d) * r ^ d by
                rw [one_div, inv_pow]; ring]
            rw [hvol_eq]
            exact le_of_eq <| by
              rw [pow_succ κ_step n, hpowV]
              calc κ_step ^ n * κ_step * (V_unit * V_unit ^ (n - 1)) * r ^ (-(d : ℝ))
                  = κ_step ^ n * κ_step * (V_unit * V_unit ^ (n - 1)) *
                      (r ^ (-(d : ℝ)) * (r ^ (-(d : ℝ)) * r ^ d)) := by rw [hr_cancel, mul_one]
                _ = V_unit * r ^ d *
                      (κ_step ^ n * V_unit ^ (n - 1) * r ^ (-(d : ℝ)) *
                        (κ_step * r ^ (-(d : ℝ)))) := by ring
    -- Final jump from `q ∈ B(u, r / 2)` to `v` at time `τ`.
    have hjump_bd : ∀ q ∈ Metric.ball u (r / 2),
        (c_lo / ((N : ℝ) + 1)) * min (t ^ (-(d : ℝ) / α))
          (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)) ≤ pD D τ q v := by
      intro q hq
      have hq_sub : Metric.ball q (r / 2) ⊆ D := fun z hz ↦ huD <| by
        rw [Metric.mem_ball] at hz hq ⊢
        exact (dist_triangle z q u).trans_lt (by linarith)
      have hv_sub : Metric.ball v (r / 2) ⊆ D :=
        (Metric.ball_subset_ball (by linarith)).trans hvD
      have h1 := hint hD (half_pos hr) (by linarith) ⟨hτ_pos, hτ_hi⟩ hq_sub hv_sub
      have hpow_τ : t ^ (-(d : ℝ) / α) ≤ τ ^ (-(d : ℝ) / α) :=
        Real.rpow_le_rpow_of_nonpos hτ_pos hτ_le_t
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα.le)
      have hinv_le1 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1_ge1
      refine le_trans ?_ h1
      rw [div_eq_mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc_lo_pos.le
      split_ifs with hqv
      · exact ((mul_le_of_le_one_left hmin_nn hinv_le1).trans (min_le_left _ _)).trans hpow_τ
      · have hqv_pos : 0 < ‖q - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqv)
        have hqv_le : ‖q - v‖ ≤ R_bd + r / 2 := by
          rw [Metric.mem_ball, dist_eq_norm] at hq
          have htri := norm_sub_le_norm_sub_add_norm_sub q u v
          linarith
        have hj_le : stableLikeRadialProfile β d α ψ (R_bd + r / 2) ≤
            stableLikeRadialProfile β d α ψ ‖q - v‖ :=
          stableLikeRadialProfile_antitoneOn d hα.le hψ (mem_Ioi.mpr hqv_pos)
            (mem_Ioi.mpr (by positivity)) hqv_le
        have hmul_τ : ((N : ℝ) + 1)⁻¹ * (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)) ≤
            τ * stableLikeRadialProfile β d α ψ ‖q - v‖ := by
          calc ((N : ℝ) + 1)⁻¹ * (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2))
              = τ * stableLikeRadialProfile β d α ψ (R_bd + r / 2) := by
                  dsimp only [τ]; rw [div_eq_mul_inv]; ring
            _ ≤ τ * stableLikeRadialProfile β d α ψ ‖q - v‖ :=
                mul_le_mul_of_nonneg_left hj_le hτ_pos.le
        exact (mul_min_le_min_mul_right (Real.rpow_nonneg ht_pos.le _)
          (inv_nonneg.mpr hN1_pos.le) hinv_le1).trans (min_le_min hpow_τ hmul_τ)
    -- Combine `N` interior steps with the final jump via Chapman–Kolmogorov on `D`.
    have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
    have hNτ_pos : 0 < (N : ℝ) * τ := mul_pos hN_pos hτ_pos
    have ht_split : (N : ℝ) * τ + τ = t := by
      dsimp only [τ]; field_simp [hN1_pos.ne']
    have hck : pD D t u v = ∫ q in D, pD D ((N : ℝ) * τ) u q * pD D τ q v := by
      rw [← ht_split]; exact hpD.chapmanKolmogorov hNτ_pos hτ_pos u v
    rw [hck]
    have hsub_D : Metric.ball u (r / 2) ⊆ D :=
      (Metric.ball_subset_ball (by linarith)).trans huD
    have hlo1 : ∫ _q in Metric.ball u (r / 2),
          (κ_N * r ^ (-(d : ℝ))) *
            ((c_lo / ((N : ℝ) + 1)) * min (t ^ (-(d : ℝ) / α))
              (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2))) ≤
        ∫ q in Metric.ball u (r / 2), pD D ((N : ℝ) * τ) u q * pD D τ q v :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        ((hpD.integrableOn_mul hNτ_pos hτ_pos u v).mono_set hsub_D)
        Metric.isOpen_ball.measurableSet fun q hq ↦
          mul_le_mul
            ((hiter N (Nat.succ_pos N₀) u (Metric.mem_ball_self (half_pos hr)) q hq).trans
              (hsys.killedFamily.le_of_subset Metric.isOpen_ball hD huD hNτ_pos u q))
            (hjump_bd q hq)
            (mul_nonneg (div_nonneg hc_lo_pos.le hN1_pos.le) hmin_nn)
            (hpD.nonneg hNτ_pos u q)
    have hlo2 : ∫ q in Metric.ball u (r / 2), pD D ((N : ℝ) * τ) u q * pD D τ q v ≤
        ∫ q in D, pD D ((N : ℝ) * τ) u q * pD D τ q v :=
      setIntegral_mono_set (hpD.integrableOn_mul hNτ_pos hτ_pos u v)
        (ae_of_all _ fun q ↦ mul_nonneg (hpD.nonneg hNτ_pos u q) (hpD.nonneg hτ_pos q v))
        hsub_D.eventuallySubset
    rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d u (half_pos hr)] at hlo1
    have hvol_eq : (r / 2) ^ d * ω_d = V_unit * r ^ d := by
      rw [div_pow, show (r ^ d / 2 ^ d) * ω_d = ((1 / 2 : ℝ) ^ d * ω_d) * r ^ d by
        rw [one_div, inv_pow]; ring]
    rw [hvol_eq] at hlo1
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin_nn).trans ?_
    refine le_trans ?_ (hlo1.trans hlo2)
    exact le_of_eq <| by
      dsimp only [c_mid]
      calc V_unit * κ_N * (c_lo / ((N : ℝ) + 1)) * min (t ^ (-(d : ℝ) / α))
            (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2))
          = V_unit * κ_N * (r ^ (-(d : ℝ)) * r ^ d) * (c_lo / ((N : ℝ) + 1)) *
              min (t ^ (-(d : ℝ) / α))
                (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)) := by
              rw [hr_cancel, mul_one]
        _ = V_unit * r ^ d * (κ_N * r ^ (-(d : ℝ)) * ((c_lo / ((N : ℝ) + 1)) *
              min (t ^ (-(d : ℝ) / α))
                (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)))) := by ring

end ScaledInteriorLower

section TwoStepBridgeAndBoundaryLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Unified Two-Step Interior Bridge Lower Bound**: for every uniform $C^{1,\eta}$ parameter
tuple $(\eta, r_0, \Lambda_0, T)$ and every spatial collar cap $\delta_{\max} > 0$, there exist
constants $C_K > 0$, $s_{\max} \in (0, T]$, and $c_{\mathrm{br}} > 0$ such that for every
$C^{1,\eta}$ open set $D$ with $D^c \neq \emptyset$, every $t \in (0, T]$, and all $x, y \in D$,
setting $s = \min(t / 3, s_{\max})$ gives $C_K s^{1/\alpha} \le \delta_{\max}$ and
$$c_{\mathrm{br}}\,\mathrm{bf}(t, x)\,\mathrm{bf}(t, y)\,\min\bigl(t^{-d/\alpha},\,
t\,j_{\beta, d, \alpha, \psi}(\|x - y\| + C_K s^{1/\alpha})\bigr) \le p_D(t, x, y).$$ -/
theorem exists_c1Holder_twoStep_lower (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ T δ_max : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) (hδ : 0 < δ_max) :
    ∃ C_K > (0 : ℝ), ∃ s_max ∈ Ioc (0 : ℝ) T, ∃ c_br > (0 : ℝ),
      C_K * s_max ^ α⁻¹ ≤ δ_max ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          c_br * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            min (t ^ (-(d : ℝ) / α))
              (t * stableLikeRadialProfile β d α ψ
                (‖x - y‖ + C_K * (min (t / 3) s_max) ^ α⁻¹)) ≤ pD D t x y := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨K, hK1, ε, hε_mem, c_mass, hc_mass_pos, hmass⟩ :=
    exists_c1Holder_interior_mass_lower hd hsys hη_lo hη_hi hr₀ hΛ₀ hT
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hε_pos : 0 < ε := hε_mem.1
  set C_K : ℝ := 2 * K + ε / 2
  have hCK_pos : 0 < C_K := by positivity
  set s_max : ℝ := min T (min ((δ_max / C_K) ^ α) ((1 / ε) ^ α))
  have hs_max_pos : 0 < s_max := lt_min hT (lt_min (by positivity) (by positivity))
  have hs_max_leT : s_max ≤ T := min_le_left _ _
  have hCK_smax : C_K * s_max ^ α⁻¹ ≤ δ_max := by
    have h1 : s_max ^ α⁻¹ ≤ δ_max / C_K := by
      calc s_max ^ α⁻¹ ≤ ((δ_max / C_K) ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow hs_max_pos.le ((min_le_right _ _).trans (min_le_left _ _))
              (inv_nonneg.mpr hα.le)
        _ = δ_max / C_K := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne', Real.rpow_one]
    calc C_K * s_max ^ α⁻¹ ≤ C_K * (δ_max / C_K) := mul_le_mul_of_nonneg_left h1 hCK_pos.le
      _ = δ_max := mul_div_cancel₀ δ_max hCK_pos.ne'
  have hε_smax : ε * s_max ^ α⁻¹ ≤ 1 := by
    have h1 : s_max ^ α⁻¹ ≤ 1 / ε := by
      calc s_max ^ α⁻¹ ≤ ((1 / ε) ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow hs_max_pos.le ((min_le_right _ _).trans (min_le_right _ _))
              (inv_nonneg.mpr hα.le)
        _ = 1 / ε := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne', Real.rpow_one]
    calc ε * s_max ^ α⁻¹ ≤ ε * (1 / ε) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = 1 := by field_simp [hε_pos.ne']
  set r_max : ℝ := ε * s_max ^ α⁻¹
  have hr_max_pos : 0 < r_max := mul_pos hε_pos (Real.rpow_pos_of_pos hs_max_pos _)
  set c_ratio : ℝ := max (ε ^ (-α)) (T / r_max ^ α)
  obtain ⟨c_mid, hc_mid_pos, hmid⟩ := exists_open_interior_lower_scaled hsys c_ratio
  set c_br : ℝ := (c_mid / 3) * c_mass ^ 2
  refine ⟨C_K, hCK_pos, s_max, ⟨hs_max_pos, hs_max_leT⟩, c_br, by positivity, hCK_smax,
    fun {D} hD hDc t ht x hxD y hyD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  set s : ℝ := min (t / 3) s_max
  have hs_pos : 0 < s := lt_min (by positivity) hs_max_pos
  have hs_le_t3 : s ≤ t / 3 := min_le_left _ _
  have hs_le_smax : s ≤ s_max := min_le_right _ _
  have hs_le_t : s ≤ t := hs_le_t3.trans (by linarith)
  have hs_mem : s ∈ Ioc 0 T := ⟨hs_pos, hs_le_smax.trans hs_max_leT⟩
  set t_mid : ℝ := t - 2 * s
  have ht_mid_ge : t / 3 ≤ t_mid := by dsimp only [t_mid]; linarith
  have ht_mid_pos : 0 < t_mid := (by positivity : (0 : ℝ) < t / 3).trans_le ht_mid_ge
  have ht_mid_le_t : t_mid ≤ t := by dsimp only [t_mid]; linarith
  set r : ℝ := ε * s ^ α⁻¹
  have hr_pos : 0 < r := mul_pos hε_pos (Real.rpow_pos_of_pos hs_pos _)
  have hr_le1 : r ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le hs_le_smax (inv_nonneg.mpr hα.le)) hε_pos.le).trans hε_smax
  have hr_pow : r ^ α = ε ^ α * s := by
    dsimp only [r]
    rw [Real.mul_rpow hε_pos.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have ht_mid_ratio : t_mid ≤ c_ratio * r ^ α := by
    by_cases hcase : t / 3 ≤ s_max
    · have hs_eq : s = t / 3 := min_eq_left hcase
      have htm_eq : t_mid = s := by dsimp only [t_mid]; linarith
      have hfac : ε ^ (-α) * r ^ α = s := by
        rw [hr_pow, ← mul_assoc, ← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [htm_eq, ← hfac]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr_pos.le _)
    · push Not at hcase
      have hs_eq : s = s_max := min_eq_right hcase.le
      have hr_eq : r = r_max := by dsimp only [r, r_max]; rw [hs_eq]
      rw [hr_eq]
      calc t_mid ≤ T := ht_mid_le_t.trans ht_le
        _ = (T / r_max ^ α) * r_max ^ α :=
            (div_mul_cancel₀ T (Real.rpow_pos_of_pos hr_max_pos _).ne').symm
        _ ≤ c_ratio * r_max ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_max_pos.le _)
  set A_x : Set (EuclideanSpace ℝ (Fin d)) :=
    {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧ r ≤ boundaryDist D u}
  set A_y : Set (EuclideanSpace ℝ (Fin d)) :=
    {v ∈ D | v ∈ Metric.ball y (K * s ^ α⁻¹) ∧ r ≤ boundaryDist D v}
  have hAx_sub : A_x ⊆ D := fun _ hu ↦ hu.1
  have hAy_sub : A_y ⊆ D := fun _ hv ↦ hv.1
  have hAx_meas : MeasurableSet A_x := by
    rw [show A_x = D ∩ Metric.ball x (K * s ^ α⁻¹) ∩ {u | r ≤ boundaryDist D u} from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (hD.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet).inter
      (measurableSet_le measurable_const (continuous_boundaryDist D).measurable)
  have hAy_meas : MeasurableSet A_y := by
    rw [show A_y = D ∩ Metric.ball y (K * s ^ α⁻¹) ∩ {v | r ≤ boundaryDist D v} from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (hD.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet).inter
      (measurableSet_le measurable_const (continuous_boundaryDist D).measurable)
  set R_bd : ℝ := ‖x - y‖ + 2 * K * s ^ α⁻¹
  have hR_bd_pos : 0 < R_bd := by
    have : 0 < 2 * K * s ^ α⁻¹ := by positivity
    linarith [norm_nonneg (x - y)]
  have hR_plus : R_bd + r / 2 = ‖x - y‖ + C_K * s ^ α⁻¹ := by
    dsimp only [R_bd, r, C_K]; ring
  set M_mid : ℝ := (c_mid / 3) * min (t ^ (-(d : ℝ) / α))
    (t * stableLikeRadialProfile β d α ψ (‖x - y‖ + C_K * s ^ α⁻¹))
  have hM_mid_nn : 0 ≤ M_mid :=
    mul_nonneg (div_nonneg hc_mid_pos.le (by norm_num))
      (le_min (Real.rpow_nonneg ht_pos.le _)
        (mul_nonneg ht_pos.le (stableLikeRadialProfile_nonneg d α hψ _)))
  have hmid_uv : ∀ u ∈ A_x, ∀ v ∈ A_y, M_mid ≤ pD D t_mid u v := by
    intro u hu v hv
    have hu_ball : Metric.ball u r ⊆ D := ball_subset_of_le_boundaryDist hu.2.2
    have hv_ball : Metric.ball v r ⊆ D := ball_subset_of_le_boundaryDist hv.2.2
    have huv_le : ‖u - v‖ ≤ R_bd := by
      have hux : ‖u - x‖ < K * s ^ α⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.2.1
      have hvy : ‖v - y‖ < K * s ^ α⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using hv.2.1
      have h1 := norm_sub_le_norm_sub_add_norm_sub u x v
      have h2 := norm_sub_le_norm_sub_add_norm_sub x y v
      rw [norm_sub_rev y v] at h2
      dsimp only [R_bd]; linarith
    have hsc := hmid hD.isOpen hr_pos hr_le1 ⟨ht_mid_pos, ht_mid_ratio⟩ hu_ball hv_ball
      hR_bd_pos huv_le
    rw [hR_plus] at hsc
    have hpow_le : t ^ (-(d : ℝ) / α) ≤ t_mid ^ (-(d : ℝ) / α) :=
      Real.rpow_le_rpow_of_nonpos ht_mid_pos ht_mid_le_t
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα.le)
    have hmul_le : (1 / 3 : ℝ) * (t * stableLikeRadialProfile β d α ψ (‖x - y‖ + C_K * s ^ α⁻¹)) ≤
        t_mid * stableLikeRadialProfile β d α ψ (‖x - y‖ + C_K * s ^ α⁻¹) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (stableLikeRadialProfile_nonneg d α hψ _)
    refine le_trans ?_ hsc
    dsimp only [M_mid]
    rw [div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc_mid_pos.le
    rw [show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num]
    exact (mul_min_le_min_mul_right (Real.rpow_nonneg ht_pos.le _)
      (by norm_num) (by norm_num)).trans (min_le_min hpow_le hmul_le)
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  -- Inner Chapman–Kolmogorov step for `u ∈ A_x`.
  have hinner : ∀ u ∈ A_x,
      M_mid * c_mass * dirichletBoundaryFactor α D t y ≤ pD D (t_mid + s) u y := by
    intro u hu
    rw [hpD.chapmanKolmogorov ht_mid_pos hs_pos u y]
    have hint_vy : IntegrableOn (fun v ↦ pD D s v y) A_y volume :=
      ((hpD.integrableOn hs_pos y).mono_set hAy_sub).congr_fun
        (fun v _ ↦ hpD.symm hs_pos y v) hAy_meas
    have h1 : ∫ v in A_y, M_mid * pD D s v y ≤ ∫ v in A_y, pD D t_mid u v * pD D s v y :=
      setIntegral_mono_on (hint_vy.const_mul M_mid)
        ((hpD.integrableOn_mul ht_mid_pos hs_pos u y).mono_set hAy_sub) hAy_meas
        fun v hv ↦ mul_le_mul_of_nonneg_right (hmid_uv u hu v hv) (hpD.nonneg hs_pos v y)
    have h2 : ∫ v in A_y, pD D t_mid u v * pD D s v y ≤
        ∫ v in D, pD D t_mid u v * pD D s v y :=
      setIntegral_mono_set (hpD.integrableOn_mul ht_mid_pos hs_pos u y)
        (ae_of_all _ fun v ↦ mul_nonneg (hpD.nonneg ht_mid_pos u v) (hpD.nonneg hs_pos v y))
        hAy_sub.eventuallySubset
    have hsym : ∫ v in A_y, pD D s v y = ∫ v in A_y, pD D s y v :=
      setIntegral_congr_fun hAy_meas fun v _ ↦ hpD.symm hs_pos v y
    have hmy : c_mass * dirichletBoundaryFactor α D t y ≤ ∫ v in A_y, pD D s y v :=
      (mul_le_mul_of_nonneg_left (dirichletBoundaryFactor_anti_time hα D hs_pos hs_le_t y)
        hc_mass_pos.le).trans (hmass hD hDc s hs_mem y hyD)
    rw [integral_const_mul, hsym] at h1
    calc M_mid * c_mass * dirichletBoundaryFactor α D t y
        = M_mid * (c_mass * dirichletBoundaryFactor α D t y) := by ring
      _ ≤ M_mid * ∫ v in A_y, pD D s y v := mul_le_mul_of_nonneg_left hmy hM_mid_nn
      _ ≤ ∫ v in D, pD D t_mid u v * pD D s v y := h1.trans h2
  -- Outer Chapman–Kolmogorov step: `pD D t x y = ∫ u in D, pD D s x u * pD D (t_mid + s) u y`.
  have ht_eq : s + (t_mid + s) = t := by dsimp only [t_mid]; ring
  have htms_pos : 0 < t_mid + s := add_pos ht_mid_pos hs_pos
  have hck_t : pD D t x y = ∫ u in D, pD D s x u * pD D (t_mid + s) u y := by
    rw [← ht_eq]; exact hpD.chapmanKolmogorov hs_pos htms_pos x y
  rw [hck_t]
  set K_in : ℝ := M_mid * c_mass * dirichletBoundaryFactor α D t y
  have hK_in_nn : 0 ≤ K_in :=
    mul_nonneg (mul_nonneg hM_mid_nn hc_mass_pos.le) (dirichletBoundaryFactor_nonneg α D t y)
  have houter1 : ∫ u in A_x, K_in * pD D s x u ≤
      ∫ u in A_x, pD D s x u * pD D (t_mid + s) u y :=
    setIntegral_mono_on (((hpD.integrableOn hs_pos x).mono_set hAx_sub).const_mul K_in)
      ((hpD.integrableOn_mul hs_pos htms_pos x y).mono_set hAx_sub) hAx_meas
      fun u hu ↦ by
        rw [mul_comm K_in]
        exact mul_le_mul_of_nonneg_left (hinner u hu) (hpD.nonneg hs_pos x u)
  have houter2 : ∫ u in A_x, pD D s x u * pD D (t_mid + s) u y ≤
      ∫ u in D, pD D s x u * pD D (t_mid + s) u y :=
    setIntegral_mono_set (hpD.integrableOn_mul hs_pos htms_pos x y)
      (ae_of_all _ fun u ↦ mul_nonneg (hpD.nonneg hs_pos x u) (hpD.nonneg htms_pos u y))
      hAx_sub.eventuallySubset
  have hmx : c_mass * dirichletBoundaryFactor α D t x ≤ ∫ u in A_x, pD D s x u :=
    (mul_le_mul_of_nonneg_left (dirichletBoundaryFactor_anti_time hα D hs_pos hs_le_t x)
      hc_mass_pos.le).trans (hmass hD hDc s hs_mem x hxD)
  rw [integral_const_mul] at houter1
  calc c_br * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
        min (t ^ (-(d : ℝ) / α))
          (t * stableLikeRadialProfile β d α ψ (‖x - y‖ + C_K * s ^ α⁻¹))
      = K_in * (c_mass * dirichletBoundaryFactor α D t x) := by
          dsimp only [c_br, K_in, M_mid]; ring
    _ ≤ K_in * ∫ u in A_x, pD D s x u := mul_le_mul_of_nonneg_left hmx hK_in_nn
    _ ≤ ∫ u in D, pD D s x u * pD D (t_mid + s) u y := houter1.trans houter2

/-- **Small-Time Boundary Lower Bound (Kim–Kim Clause 1b)**: there exists a global tempering rate
$\gamma \ge 1$ such that for every $C^{1,\eta}$ parameter tuple $(\eta, r_0, \Lambda_0, T)$
($\alpha / 2 < \eta \le 1$), there exists $c \ge 1$ with
$$c^{-1}\,\mathrm{bf}(t, x)\,\mathrm{bf}(t, y)\,\Psi^1_{1, \gamma, T}(t, \|x - y\|) \le
p_D(t, x, y)$$
for every $C^{1,\eta}$ open set $D$ with $D^c \neq \emptyset$, every $t \in (0, T]$, and all
$x, y \in D$ satisfying $\beta \le 1$ or $\|x - y\| \le 4 / 5$. -/
theorem exists_c1Holder_smallTime_lower (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ (1 : ℝ), ∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
      ∃ c ≥ (1 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D, (β ≤ 1 ∨ ‖x - y‖ ≤ 4 / 5) →
          c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α 1 γ T t ‖x - y‖ ≤ pD D t x y := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  set γ : ℝ := max 1 (2 * γ₂)
  have hγ1 : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ1
  refine ⟨γ, hγ1, fun {η r₀ Λ₀ T} hη_lo hη_hi hr₀ hΛ₀ hT ↦ ?_⟩
  obtain ⟨C_K, hCK_pos, s_max, hs_max_mem, c_br, hc_br_pos, hCK_smax, hbridge⟩ :=
    exists_c1Holder_twoStep_lower hd hsys hη_lo hη_hi hr₀ hΛ₀ hT (δ_max := 1 / 10) (by norm_num)
  set c_nd : ℝ := min 1 ((2 * C_K) ^ (-(d : ℝ) - α))
  have hc_nd_pos : 0 < c_nd := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  set c_od : ℝ := (2 : ℝ) ^ (-(d : ℝ) - α) * min 1 L₂⁻¹
  have hc_od_pos : 0 < c_od :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_min zero_lt_one (inv_pos.mpr hψ.L₂_pos))
  have hc_od_le1 : c_od ≤ 1 := by
    have h2_le1 : (2 : ℝ) ^ (-(d : ℝ) - α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) d])
    exact (mul_le_mul_of_nonneg_right h2_le1
      (le_min zero_le_one (inv_nonneg.mpr hψ.L₂_pos.le))).trans (by simp)
  set c_tot : ℝ := c_br * min c_nd c_od
  have hc_tot_pos : 0 < c_tot := mul_pos hc_br_pos (lt_min hc_nd_pos hc_od_pos)
  set c : ℝ := max 1 c_tot⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcinv_le : c⁻¹ ≤ c_tot := by
    calc c⁻¹ ≤ (c_tot⁻¹)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hc1) (inv_pos.mpr hc_tot_pos)).mpr
          (le_max_right _ _)
      _ = c_tot := inv_inv c_tot
  refine ⟨c, hc1, fun {D} hD hDc t ht x hxD y hyD hcond ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  set s : ℝ := min (t / 3) s_max
  have hs_pos : 0 < s := lt_min (by positivity) hs_max_mem.1
  have hs_le_t : s ≤ t := (min_le_left _ _).trans (by linarith)
  have hs_le_smax : s ≤ s_max := min_le_right _ _
  set δ_s : ℝ := C_K * s ^ α⁻¹
  have hδ_pos : 0 < δ_s := mul_pos hCK_pos (Real.rpow_pos_of_pos hs_pos _)
  have hδ_le_cap : δ_s ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le hs_le_smax (inv_nonneg.mpr hα.le)) hCK_pos.le).trans hCK_smax
  have hδ_le_t : δ_s ≤ C_K * t ^ α⁻¹ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le hs_le_t (inv_nonneg.mpr hα.le))
      hCK_pos.le
  set R : ℝ := ‖x - y‖
  set R' : ℝ := R + δ_s
  have hR'_pos : 0 < R' := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ_pos
  have hbr := hbridge hD hDc t ht x hxD y hyD
  have hprof_le_min : min c_nd c_od * stableLikeSmallTimeProfile β d α 1 γ T t R ≤
      min (t ^ (-(d : ℝ) / α)) (t * stableLikeRadialProfile β d α ψ R') := by
    by_cases hnear : R ≤ δ_s
    · -- Near-diagonal regime `R ≤ δ_s`: `R' ≤ 2 * δ_s ≤ 1 / 5 ≤ 1`.
      have hR'_le1 : R' ≤ 1 := by dsimp only [R']; linarith
      have hR'_le_t : R' ≤ 2 * C_K * t ^ α⁻¹ := by dsimp only [R']; linarith
      have hj_eq : stableLikeRadialProfile β d α ψ R' = R' ^ (-(d : ℝ) - α) :=
        stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hψ.hasTemperingProfile ⟨hR'_pos, hR'_le1⟩
      have hscale : t * (2 * C_K * t ^ α⁻¹) ^ (-(d : ℝ) - α) =
          (2 * C_K) ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_mul ht_pos.le,
          show α⁻¹ * (-(d : ℝ) - α) = -(d : ℝ) / α - 1 by field_simp,
          Real.rpow_sub ht_pos, Real.rpow_one]
        field_simp [ht_pos.ne']
      have ht_j_lo : (2 * C_K) ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) ≤
          t * stableLikeRadialProfile β d α ψ R' := by
        rw [hj_eq, ← hscale]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hR'_pos hR'_le_t (by linarith [Nat.cast_nonneg (α := ℝ) d]))
          ht_pos.le
      have hmin_lo : c_nd * t ^ (-(d : ℝ) / α) ≤
          min (t ^ (-(d : ℝ) / α)) (t * stableLikeRadialProfile β d α ψ R') := by
        refine le_min ?_ ?_
        · exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (min_le_left _ _)
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg ht_pos.le _)).trans ht_j_lo
      have hprof_le_diag : stableLikeSmallTimeProfile β d α 1 γ T t R ≤ t ^ (-(d : ℝ) / α) := by
        rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hR0 | hR_pos
        · rw [show R = 0 from hR0.symm, stableLikeSmallTimeProfile_zero_right ht_pos hT]
        · rcases hcond with hβ1 | hR45
          · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht_pos hT hR_pos]; exact min_le_left _ _
          · by_cases hβ1 : β ≤ 1
            · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht_pos hT hR_pos]; exact min_le_left _ _
            · push Not at hβ1
              rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hR_pos
                (by dsimp only [R] at hR45 ⊢; linarith)]
              exact min_le_left _ _
      calc min c_nd c_od * stableLikeSmallTimeProfile β d α 1 γ T t R
          ≤ c_nd * t ^ (-(d : ℝ) / α) :=
            mul_le_mul (min_le_left _ _) hprof_le_diag
              (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _) hc_nd_pos.le
        _ ≤ min (t ^ (-(d : ℝ) / α)) (t * stableLikeRadialProfile β d α ψ R') := hmin_lo
    · -- Off-diagonal regime `δ_s < R`: `R' < 2 * R`.
      push Not at hnear
      have hR_pos : 0 < R := hδ_pos.trans hnear
      have hR'_lt_2R : R' < 2 * R := by dsimp only [R']; linarith
      have hrpow_lo : (2 : ℝ) ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) ≤ R' ^ (-(d : ℝ) - α) := by
        rw [← Real.mul_rpow two_pos.le hR_pos.le]
        exact Real.rpow_le_rpow_of_nonpos hR'_pos hR'_lt_2R.le
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      by_cases hβ1 : β ≤ 1
      · have hβtop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
        have hβr_le1 : β.toReal ≤ 1 := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hβ1
        have hβr_nn : 0 ≤ β.toReal := ENNReal.toReal_nonneg
        have hψ_lo : min 1 L₂⁻¹ * Real.exp (-γ * R ^ β.toReal) ≤ (ψ R')⁻¹ := by
          by_cases hR'1 : R' ≤ 1
          · rw [hψ.eq_one_of_mem_Ioc ⟨hR'_pos, hR'1⟩, inv_one]
            have hexp_le1 : Real.exp (-γ * R ^ β.toReal) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have : 0 ≤ R ^ β.toReal := Real.rpow_nonneg hR_pos.le _
                nlinarith)
            exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
              (by simpa using hexp_le1)
          · push Not at hR'1
            have h2pow : (2 : ℝ) ^ β.toReal ≤ 2 := by
              calc (2 : ℝ) ^ β.toReal ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two hβr_le1
                _ = 2 := Real.rpow_one 2
            have hR'β : R' ^ β.toReal ≤ 2 * R ^ β.toReal := by
              calc R' ^ β.toReal ≤ (2 * R) ^ β.toReal :=
                    Real.rpow_le_rpow hR'_pos.le hR'_lt_2R.le hβr_nn
                _ = (2 : ℝ) ^ β.toReal * R ^ β.toReal := Real.mul_rpow two_pos.le hR_pos.le
                _ ≤ 2 * R ^ β.toReal :=
                    mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hR_pos.le _)
            have hψ_hi : ψ R' ≤ L₂ * Real.exp (γ * R ^ β.toReal) := by
              refine (hψ.bounds_of_ne_top hβtop hR'1).2.trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hψ.L₂_pos.le)
              have hγ₂_le : 2 * γ₂ ≤ γ := le_max_right _ _
              calc γ₂ * R' ^ β.toReal ≤ γ₂ * (2 * R ^ β.toReal) :=
                    mul_le_mul_of_nonneg_left hR'β hψ.γ₂_pos.le
                _ = (2 * γ₂) * R ^ β.toReal := by ring
                _ ≤ γ * R ^ β.toReal :=
                    mul_le_mul_of_nonneg_right hγ₂_le (Real.rpow_nonneg hR_pos.le _)
            have hinv : L₂⁻¹ * Real.exp (-γ * R ^ β.toReal) ≤ (ψ R')⁻¹ := by
              rw [show -γ * R ^ β.toReal = -(γ * R ^ β.toReal) by ring, Real.exp_neg,
                ← mul_inv_rev]
              exact (inv_le_inv₀ (mul_pos (Real.exp_pos _) hψ.L₂_pos)
                (hψ.pos_of_pos hR'_pos)).mpr (by rwa [mul_comm])
            exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans hinv
        have hj_lo : c_od * (R ^ (-(d : ℝ) - α) * Real.exp (-γ * R ^ β.toReal)) ≤
            stableLikeRadialProfile β d α ψ R' := by
          rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hR'_pos]
          calc c_od * (R ^ (-(d : ℝ) - α) * Real.exp (-γ * R ^ β.toReal))
              = ((2 : ℝ) ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α)) *
                  (min 1 L₂⁻¹ * Real.exp (-γ * R ^ β.toReal)) := by dsimp only [c_od]; ring
            _ ≤ R' ^ (-(d : ℝ) - α) * (ψ R')⁻¹ :=
                mul_le_mul hrpow_lo hψ_lo
                  (mul_nonneg (le_min zero_le_one (inv_nonneg.mpr hψ.L₂_pos.le))
                    (Real.exp_pos _).le) (Real.rpow_nonneg hR'_pos.le _)
        rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht_pos hT hR_pos]
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (le_min (Real.rpow_nonneg ht_pos.le _) (by positivity))).trans ?_
        refine (mul_min_le_min_mul_right (Real.rpow_nonneg ht_pos.le _)
          hc_od_pos.le hc_od_le1).trans (min_le_min le_rfl ?_)
        calc c_od * (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ * R ^ β.toReal))
            = t * (c_od * (R ^ (-(d : ℝ) - α) * Real.exp (-γ * R ^ β.toReal))) := by ring
          _ ≤ t * stableLikeRadialProfile β d α ψ R' :=
              mul_le_mul_of_nonneg_left hj_lo ht_pos.le
      · -- `1 < β`, so `R ≤ 4 / 5` and `R' ≤ 4 / 5 + 1 / 10 = 9 / 10 ≤ 1`.
        have hR45 : R ≤ 4 / 5 := hcond.resolve_left hβ1
        push Not at hβ1
        have hR'_le1 : R' ≤ 1 := by dsimp only [R']; linarith
        have hj_eq : stableLikeRadialProfile β d α ψ R' = R' ^ (-(d : ℝ) - α) :=
          stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hψ.hasTemperingProfile ⟨hR'_pos, hR'_le1⟩
        have hj_lo : c_od * R ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ R' := by
          rw [hj_eq]
          calc c_od * R ^ (-(d : ℝ) - α)
              ≤ (2 : ℝ) ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (Real.rpow_nonneg two_pos.le _) (min_le_left _ _))
                  (Real.rpow_nonneg hR_pos.le _)
            _ ≤ R' ^ (-(d : ℝ) - α) := hrpow_lo
        rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hR_pos (by linarith)]
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (le_min (Real.rpow_nonneg ht_pos.le _) (by positivity))).trans ?_
        refine (mul_min_le_min_mul_right (Real.rpow_nonneg ht_pos.le _)
          hc_od_pos.le hc_od_le1).trans (min_le_min le_rfl ?_)
        calc c_od * (t * R ^ (-(d : ℝ) - α)) = t * (c_od * R ^ (-(d : ℝ) - α)) := by ring
          _ ≤ t * stableLikeRadialProfile β d α ψ R' :=
              mul_le_mul_of_nonneg_left hj_lo ht_pos.le
  have hbf_nn : 0 ≤ dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y :=
    mul_nonneg (dirichletBoundaryFactor_nonneg α D t x) (dirichletBoundaryFactor_nonneg α D t y)
  have hprof_nn : 0 ≤ stableLikeSmallTimeProfile β d α 1 γ T t R :=
    stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _
  calc c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
        stableLikeSmallTimeProfile β d α 1 γ T t R
      = c⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          stableLikeSmallTimeProfile β d α 1 γ T t R) := by ring
    _ ≤ c_tot * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          stableLikeSmallTimeProfile β d α 1 γ T t R) :=
        mul_le_mul_of_nonneg_right hcinv_le (mul_nonneg hbf_nn hprof_nn)
    _ = c_br * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          (min c_nd c_od * stableLikeSmallTimeProfile β d α 1 γ T t R) := by
        dsimp only [c_tot]; ring
    _ ≤ c_br * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          min (t ^ (-(d : ℝ) / α)) (t * stableLikeRadialProfile β d α ψ R') :=
        mul_le_mul_of_nonneg_left hprof_le_min
          (by have := mul_nonneg hc_br_pos.le hbf_nn; linarith)
    _ ≤ pD D t x y := hbr

/-- **Cross-Component Far-Field Single-Jump Lower Bound (Kim–Kim Clause 3)**: for
$1 < \beta < \infty$, there exists a global tempering rate $\gamma \ge 1$ such that for every
$C^{1,\eta}$ parameter tuple $(\eta, r_0, \Lambda_0, T)$ ($\alpha / 2 < \eta \le 1$), there exists
$c \ge 1$ with
$$c^{-1}\,\mathrm{bf}(t, x)\,\mathrm{bf}(t, y)\,t\,\|x - y\|^{-d - \alpha}\,
\exp\bigl(-\gamma\bigl(\tfrac{5}{4}\|x - y\|\bigr)^\beta\bigr) \le p_D(t, x, y)$$
for every $C^{1,\eta}$ open set $D$ with $D^c \neq \emptyset$, every $t \in (0, T]$, and all
$x, y \in D$ with $\|x - y\| \ge 4 / 5$. -/
theorem exists_c1Holder_crossComponent_lower (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ (1 : ℝ), 1 < β → β ≠ ⊤ →
      ∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
      ∃ c ≥ (1 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D, (4 / 5 : ℝ) ≤ ‖x - y‖ →
          c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
            ‖x - y‖ ^ (-(d : ℝ) - α) *
            Real.exp (-γ * ((5 / 4 : ℝ) * ‖x - y‖) ^ β.toReal) ≤ pD D t x y := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  set γ : ℝ := max 1 γ₂
  have hγ1 : 1 ≤ γ := le_max_left _ _
  have hγ₂_le : γ₂ ≤ γ := le_max_right _ _
  refine ⟨γ, hγ1, fun _ hβtop {η r₀ Λ₀ T} hη_lo hη_hi hr₀ hΛ₀ hT ↦ ?_⟩
  obtain ⟨C_K, hCK_pos, s_max, hs_max_mem, c_br, hc_br_pos, hCK_smax, hbridge⟩ :=
    exists_c1Holder_twoStep_lower hd hsys hη_lo hη_hi hr₀ hΛ₀ hT (δ_max := 1 / 10) (by norm_num)
  set c_j : ℝ := (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * min 1 L₂⁻¹
  have hc_j_pos : 0 < c_j :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_min zero_lt_one (inv_pos.mpr hψ.L₂_pos))
  set c_d : ℝ := (T ^ (1 + (d : ℝ) / α) * (4 / 5 : ℝ) ^ (-(d : ℝ) - α))⁻¹
  have hc_d_pos : 0 < c_d :=
    inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hT _) (Real.rpow_pos_of_pos (by norm_num) _))
  set c_tot : ℝ := c_br * min c_d c_j
  have hc_tot_pos : 0 < c_tot := mul_pos hc_br_pos (lt_min hc_d_pos hc_j_pos)
  set c : ℝ := max 1 c_tot⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcinv_le : c⁻¹ ≤ c_tot := by
    calc c⁻¹ ≤ (c_tot⁻¹)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hc1) (inv_pos.mpr hc_tot_pos)).mpr
          (le_max_right _ _)
      _ = c_tot := inv_inv c_tot
  refine ⟨c, hc1, fun {D} hD hDc t ht x hxD y hyD hfar ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  set s : ℝ := min (t / 3) s_max
  have hs_pos : 0 < s := lt_min (by positivity) hs_max_mem.1
  have hs_le_smax : s ≤ s_max := min_le_right _ _
  set δ_s : ℝ := C_K * s ^ α⁻¹
  have hδ_pos : 0 < δ_s := mul_pos hCK_pos (Real.rpow_pos_of_pos hs_pos _)
  have hδ_le_cap : δ_s ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le hs_le_smax (inv_nonneg.mpr hα.le)) hCK_pos.le).trans hCK_smax
  set R : ℝ := ‖x - y‖
  have hR_pos : 0 < R := by linarith
  set R' : ℝ := R + δ_s
  have hR'_pos : 0 < R' := by linarith
  have hR'_le : R' ≤ (5 / 4 : ℝ) * R := by dsimp only [R']; linarith
  set Q : ℝ := t * R ^ (-(d : ℝ) - α) * Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal)
  have hQ_nn : 0 ≤ Q := mul_nonneg (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _))
    (Real.exp_pos _).le
  -- Lower bound `t ^ (-d/α) ≥ c_d * Q`.
  have hdiag_lo : c_d * Q ≤ t ^ (-(d : ℝ) / α) := by
    have hexp_le1 : Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ ((5 / 4 : ℝ) * R) ^ β.toReal := Real.rpow_nonneg (by positivity) _
        have : 0 < γ := zero_lt_one.trans_le hγ1
        nlinarith)
    have hR_pow_le : R ^ (-(d : ℝ) - α) ≤ (4 / 5 : ℝ) ^ (-(d : ℝ) - α) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hfar (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have ht_eq : t = t ^ (1 + (d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
      rw [← Real.rpow_add ht_pos, show 1 + (d : ℝ) / α + -(d : ℝ) / α = 1 by ring, Real.rpow_one]
    have hQ_le : Q ≤ (T ^ (1 + (d : ℝ) / α) * (4 / 5 : ℝ) ^ (-(d : ℝ) - α)) *
        t ^ (-(d : ℝ) / α) := by
      calc Q ≤ t * (4 / 5 : ℝ) ^ (-(d : ℝ) - α) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_pow_le ht_pos.le) hexp_le1
              (Real.exp_pos _).le (mul_nonneg ht_pos.le (Real.rpow_nonneg (by norm_num) _))
        _ = t ^ (1 + (d : ℝ) / α) * (4 / 5 : ℝ) ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) := by
            rw [mul_one]; conv_lhs => rw [ht_eq]
            ring
        _ ≤ (T ^ (1 + (d : ℝ) / α) * (4 / 5 : ℝ) ^ (-(d : ℝ) - α)) * t ^ (-(d : ℝ) / α) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht_pos.le ht_le (by positivity))
                (Real.rpow_nonneg (by norm_num) _))
              (Real.rpow_nonneg ht_pos.le _)
    have hden_pos : 0 < T ^ (1 + (d : ℝ) / α) * (4 / 5 : ℝ) ^ (-(d : ℝ) - α) :=
      mul_pos (Real.rpow_pos_of_pos hT _) (Real.rpow_pos_of_pos (by norm_num) _)
    calc c_d * Q ≤ c_d * ((T ^ (1 + (d : ℝ) / α) * (4 / 5 : ℝ) ^ (-(d : ℝ) - α)) *
            t ^ (-(d : ℝ) / α)) := mul_le_mul_of_nonneg_left hQ_le hc_d_pos.le
      _ = t ^ (-(d : ℝ) / α) := by
          dsimp only [c_d]; rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
  -- Lower bound `t * j(R') ≥ c_j * Q`.
  have hj_lo : c_j * Q ≤ t * stableLikeRadialProfile β d α ψ R' := by
    have hrpow_lo : (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) ≤ R' ^ (-(d : ℝ) - α) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4) hR_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hR'_pos hR'_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hψ_lo : min 1 L₂⁻¹ * Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal) ≤ (ψ R')⁻¹ := by
      by_cases hR'1 : R' ≤ 1
      · rw [hψ.eq_one_of_mem_Ioc ⟨hR'_pos, hR'1⟩, inv_one]
        have hexp_le1 : Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ ((5 / 4 : ℝ) * R) ^ β.toReal := Real.rpow_nonneg (by positivity) _
            have : 0 < γ := zero_lt_one.trans_le hγ1
            nlinarith)
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
          (by simpa using hexp_le1)
      · push Not at hR'1
        have hψ_hi : ψ R' ≤ L₂ * Real.exp (γ * ((5 / 4 : ℝ) * R) ^ β.toReal) := by
          refine (hψ.bounds_of_ne_top hβtop hR'1).2.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hψ.L₂_pos.le)
          exact mul_le_mul hγ₂_le
            (Real.rpow_le_rpow hR'_pos.le hR'_le ENNReal.toReal_nonneg)
            (Real.rpow_nonneg hR'_pos.le _) (zero_le_one.trans hγ1)
        have hinv : L₂⁻¹ * Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal) ≤ (ψ R')⁻¹ := by
          rw [show -γ * ((5 / 4 : ℝ) * R) ^ β.toReal = -(γ * ((5 / 4 : ℝ) * R) ^ β.toReal) by ring,
            Real.exp_neg, ← mul_inv_rev]
          exact (inv_le_inv₀ (mul_pos (Real.exp_pos _) hψ.L₂_pos) (hψ.pos_of_pos hR'_pos)).mpr
            (by rwa [mul_comm])
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans hinv
    rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hR'_pos]
    calc c_j * Q
        = t * (((5 / 4 : ℝ) ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α)) *
            (min 1 L₂⁻¹ * Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal))) := by
            dsimp only [c_j, Q]; ring
      _ ≤ t * (R' ^ (-(d : ℝ) - α) * (ψ R')⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrpow_lo hψ_lo
              (mul_nonneg (le_min zero_le_one (inv_nonneg.mpr hψ.L₂_pos.le)) (Real.exp_pos _).le)
              (Real.rpow_nonneg hR'_pos.le _)) ht_pos.le
  have hmin_lo : min c_d c_j * Q ≤
      min (t ^ (-(d : ℝ) / α)) (t * stableLikeRadialProfile β d α ψ R') :=
    le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hQ_nn).trans hdiag_lo)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_nn).trans hj_lo)
  have hbf_nn : 0 ≤ dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y :=
    mul_nonneg (dirichletBoundaryFactor_nonneg α D t x) (dirichletBoundaryFactor_nonneg α D t y)
  calc c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
        R ^ (-(d : ℝ) - α) * Real.exp (-γ * ((5 / 4 : ℝ) * R) ^ β.toReal)
      = c⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * Q) := by
          dsimp only [Q]; ring
    _ ≤ c_tot * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * Q) :=
        mul_le_mul_of_nonneg_right hcinv_le (mul_nonneg hbf_nn hQ_nn)
    _ = c_br * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          (min c_d c_j * Q) := by dsimp only [c_tot]; ring
    _ ≤ c_br * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          min (t ^ (-(d : ℝ) / α)) (t * stableLikeRadialProfile β d α ψ R') :=
        mul_le_mul_of_nonneg_left hmin_lo
          (by have := mul_nonneg hc_br_pos.le hbf_nn; linarith)
    _ ≤ pD D t x y := hbridge hD hDc t ht x hxD y hyD

end TwoStepBridgeAndBoundaryLower

end ProbabilityTheory
