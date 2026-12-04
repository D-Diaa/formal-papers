module

public import PaperLib.Probability.JumpDirichletHeatKernel.BoundarySurvival
public import PaperLib.Probability.JumpDirichletHeatKernel.ParabolicBarrier
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceUpper

/-!
# Small-Time Boundary Heat-Kernel Upper Bounds on $C^{1,\eta}$ Open Sets

Pure-proof under standard Lean axioms of the two-sided small-time boundary Dirichlet heat-kernel
upper bound (Clause 1a
of `ProbabilityTheory.SatisfiesKimKimBoundaryBounds`) on uniform $C^{1,\eta}$ open sets
$D \subseteq \mathbb{R}^d$ ($\alpha / 2 < \eta \le 1$, $D^c \neq \emptyset$) across all tempering
regimes $\beta \in [0, \infty]$.

## Main declarations

* `dirichletBoundaryFactor_half_le`: doubling bound $\mathrm{bf}(t / 2, x) \le \sqrt{2}\,
  \mathrm{bf}(t, x)$.
* `stableLikeSmallTimeProfile_le_of_time_le`: time-ratio bound
  $\Psi^1_{a, b, T}(r, s) \le (t / r)^{d / \alpha} \Psi^1_{a, b, T}(t, s)$ for $0 < r \le t \le T$.
* `exists_c1Holder_oneSided_upper`: simultaneous one-sided boundary-decay upper bound in both the
  full four-regime profile $\Psi^1_{C_2^{-1}, \gamma^{-1}, T}(t, \|x - y\| / 3)$ and the
  universal polynomial profile $\min(t^{-d/\alpha}, t \|x - y\|^{-d-\alpha})$.
* `exists_c1Holder_smallTime_upper`: full two-sided small-time upper bound with boundary factors
  at both $x$ and $y$ and rescaled distance $\|x - y\| / 6$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section ProfileHelpers

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ}

/-- Halving time increases `dirichletBoundaryFactor` by at most a factor $2^{1/2}$. -/
theorem dirichletBoundaryFactor_half_le {α : ℝ} (hα : 0 < α)
    (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletBoundaryFactor α D (t / 2) x ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x := by
  have ht2 : 0 < t / 2 := half_pos ht
  rw [dirichletBoundaryFactor_of_pos α D ht2 x, dirichletBoundaryFactor_of_pos α D ht x]
  have h2α_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ α⁻¹ :=
    Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hα.le)
  have h2α_pos : 0 < (2 : ℝ) ^ α⁻¹ := zero_lt_one.trans_le h2α_ge1
  have hdiv : boundaryDist D x / (t / 2) ^ α⁻¹ =
      (2 : ℝ) ^ α⁻¹ * (boundaryDist D x / t ^ α⁻¹) := by
    rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hmin : min 1 (boundaryDist D x / (t / 2) ^ α⁻¹) ≤
      (2 : ℝ) ^ α⁻¹ * min 1 (boundaryDist D x / t ^ α⁻¹) := by
    rw [hdiv, mul_min_of_nonneg _ _ h2α_pos.le, mul_one]
    exact min_le_min h2α_ge1 le_rfl
  have hnn : 0 ≤ min 1 (boundaryDist D x / (t / 2) ^ α⁻¹) :=
    le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg ht2.le _))
  calc (min 1 (boundaryDist D x / (t / 2) ^ α⁻¹)) ^ (α / 2)
      ≤ ((2 : ℝ) ^ α⁻¹ * min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
        Real.rpow_le_rpow hnn hmin (by positivity)
    _ = ((2 : ℝ) ^ α⁻¹) ^ (α / 2) * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
        Real.mul_rpow h2α_pos.le
          (le_min zero_le_one (div_nonneg (boundaryDist_nonneg D x) (Real.rpow_nonneg ht.le _)))
    _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : α⁻¹ * (α / 2) = 1 / 2 := by field_simp
        rw [hexp]

/-- Monotonicity of `stableLikeSmallTimeProfile` in time when $\beta > 1$ and $s \ge 1$. -/
private lemma stableLikeSmallTimeProfile_le_of_time_le_of_one_le (β : ℝ≥0∞) (d : ℕ)
    {α a b T r t s : ℝ} (ha : 0 ≤ a) (hβ1 : 1 < β) (hr : 0 < r) (hrt : r ≤ t) (htT : t ≤ T)
    (hs1 : 1 ≤ s) :
    stableLikeSmallTimeProfile β d α a b T r s ≤
      stableLikeSmallTimeProfile β d α a b T t s := by
  have ht : 0 < t := hr.trans_le hrt
  have hT : 0 < T := ht.trans_le htT
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  by_cases hβtop : β ≠ ⊤
  · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop hr hT hs1,
      stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht hT hs1]
    have hp_gt1 : 1 < β.toReal :=
      ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
    have hp0 : 0 ≤ (β.toReal - 1) / β.toReal := div_nonneg (by linarith) (by linarith)
    have hlog_le : truncatedPosLog (T * s / t) ≤ truncatedPosLog (T * s / r) :=
      monotone_truncatedPosLog (div_le_div_of_nonneg_left (mul_nonneg hT.le hs_pos.le) hr hrt)
    have hmin_le : min (s * (truncatedPosLog (T * s / t)) ^ ((β.toReal - 1) / β.toReal))
          (s ^ β.toReal) ≤
        min (s * (truncatedPosLog (T * s / r)) ^ ((β.toReal - 1) / β.toReal)) (s ^ β.toReal) :=
      min_le_min (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (truncatedPosLog_nonneg _) hlog_le hp0) hs_pos.le) le_rfl
    have hexp : Real.exp (-a * min (s * (truncatedPosLog (T * s / r)) ^
          ((β.toReal - 1) / β.toReal)) (s ^ β.toReal)) ≤
        Real.exp (-a * min (s * (truncatedPosLog (T * s / t)) ^
          ((β.toReal - 1) / β.toReal)) (s ^ β.toReal)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hmin_le ha
      linarith
    exact mul_le_mul hrt hexp (Real.exp_pos _).le ht.le
  · push Not at hβtop; subst hβtop
    rw [stableLikeSmallTimeProfile_of_top hr hT hs1, stableLikeSmallTimeProfile_of_top ht hT hs1]
    exact Real.rpow_le_rpow (div_nonneg hr.le (mul_nonneg hT.le hs_pos.le))
      (div_le_div_of_nonneg_right hrt (mul_nonneg hT.le hs_pos.le)) (mul_nonneg ha hs_pos.le)

/-- Time-ratio comparison for `stableLikeSmallTimeProfile`: for $0 < r \le t \le T$ and all
$s \ge 0$, $\Psi^1_{a, b, T}(r, s) \le (t / r)^{d / \alpha} \Psi^1_{a, b, T}(t, s)$. -/
theorem stableLikeSmallTimeProfile_le_of_time_le (β : ℝ≥0∞) (d : ℕ)
    {α a b T r t s : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hr : 0 < r) (hrt : r ≤ t) (htT : t ≤ T) (hs : 0 ≤ s) :
    stableLikeSmallTimeProfile β d α a b T r s ≤
      (t / r) ^ ((d : ℝ) / α) * stableLikeSmallTimeProfile β d α a b T t s := by
  have ht : 0 < t := hr.trans_le hrt
  have hT : 0 < T := ht.trans_le htT
  have htr_ge1 : 1 ≤ t / r := (one_le_div hr).mpr hrt
  have hfac_ge1 : 1 ≤ (t / r) ^ ((d : ℝ) / α) :=
    Real.one_le_rpow htr_ge1 (div_nonneg (Nat.cast_nonneg d) hα.le)
  have hfac_pos : 0 < (t / r) ^ ((d : ℝ) / α) := zero_lt_one.trans_le hfac_ge1
  have hrpow_eq : r ^ (-(d : ℝ) / α) = (t / r) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
    rw [Real.div_rpow ht.le hr.le, neg_div, Real.rpow_neg hr.le, Real.rpow_neg ht.le]
    field_simp
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [stableLikeSmallTimeProfile_zero_right hr hT, stableLikeSmallTimeProfile_zero_right ht hT,
      hrpow_eq]
  · by_cases hβ1 : β ≤ 1
    · rw [stableLikeSmallTimeProfile_of_le_one hβ1 hr hT hs_pos,
        stableLikeSmallTimeProfile_of_le_one hβ1 ht hT hs_pos,
        mul_min_of_nonneg _ _ hfac_pos.le, ← hrpow_eq]
      refine min_le_min le_rfl ?_
      have h1 : r * s ^ (-(d : ℝ) - α) * Real.exp (-b * s ^ β.toReal) ≤
          t * s ^ (-(d : ℝ) - α) * Real.exp (-b * s ^ β.toReal) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le
      exact h1.trans (le_mul_of_one_le_left
        (mul_nonneg (mul_nonneg ht.le (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le) hfac_ge1)
    · push Not at hβ1
      by_cases hs1 : s < 1
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 hr hT hs_pos hs1,
          stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht hT hs_pos hs1,
          mul_min_of_nonneg _ _ hfac_pos.le, ← hrpow_eq]
        refine min_le_min le_rfl ?_
        have h1 : r * s ^ (-(d : ℝ) - α) ≤ t * s ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hs_pos.le _)
        exact h1.trans (le_mul_of_one_le_left
          (mul_nonneg ht.le (Real.rpow_nonneg hs_pos.le _)) hfac_ge1)
      · push Not at hs1
        exact (stableLikeSmallTimeProfile_le_of_time_le_of_one_le β d (α := α) ha hβ1 hr hrt htT
          hs1).trans (le_mul_of_one_le_left
          (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _) hfac_ge1)

/-- Auxiliary identity $t \cdot (c \cdot t^{\alpha^{-1}})^{-d - \alpha} = c^{-d - \alpha}
t^{-d / \alpha}$. -/
private lemma mul_rpow_neg_dim_sub_alpha_scale {d : ℕ} {α c t : ℝ} (hα : 0 < α)
    (hc : 0 < c) (ht : 0 < t) :
    t * (c * t ^ α⁻¹) ^ (-(d : ℝ) - α) = c ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) := by
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  have hexp : α⁻¹ * (-(d : ℝ) - α) = -(d : ℝ) / α - 1 := by field_simp
  rw [hexp, Real.rpow_sub ht, Real.rpow_one]
  field_simp [ht.ne']

/-- Auxiliary identity $(a / b)^{-c} = b^c a^{-c}$ for $a \ge 0$, $b > 0$. -/
private lemma div_rpow_neg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a / b) ^ (-c) = b ^ c * a ^ (-c) := by
  have hden : b ^ (-c) = (b ^ c)⁻¹ := Real.rpow_neg hb.le c
  rw [Real.div_rpow ha hb.le, hden, div_inv_eq_mul, mul_comm]

end ProfileHelpers

section JumpKernelTailBounds

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Jump-kernel polynomial tail bound $J(z_1, z_2) \le L_3 r^{-d - \alpha}$ whenever
$r \le \|z_1 - z_2\|$. -/
private lemma stableLikeJumpKernel_le_poly {L₃ L₄ ρ : ℝ}
    (hα : 0 < α) (hψ : HasTemperingProfile β ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    {r : ℝ} (hr : 0 < r) {z₁ z₂ : EuclideanSpace ℝ (Fin d)} (hdist : r ≤ ‖z₁ - z₂‖) :
    stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ L₃ * r ^ (-(d : ℝ) - α) := by
  have hs_pos : 0 < ‖z₁ - z₂‖ := hr.trans_le hdist
  rw [stableLikeJumpKernel_apply]
  have h1 : stableLikeRadialProfile β d α ψ ‖z₁ - z₂‖ ≤ ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) :=
    stableLikeRadialProfile_le_rpow d α hψ hs_pos
  have h2 : ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) ≤ r ^ (-(d : ℝ) - α) :=
    Real.rpow_le_rpow_of_nonpos hr hdist (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact mul_le_mul (hκ.le_upper z₁ z₂) (h1.trans h2)
    (stableLikeRadialProfile_nonneg d α hψ _) hκ.L₃_pos.le

/-- Jump-kernel stretched-exponential tail bound in the sub-exponential regime $\beta \le 1$. -/
private lemma stableLikeJumpKernel_le_subexp {L₁ L₂ γ₁ γ₂ L₃ L₄ ρ γ : ℝ}
    (hα : 0 < α) (hβ1 : β ≤ 1) (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    (hγ1 : 1 ≤ γ) (hγ_le : γ⁻¹ ≤ γ₁) {r : ℝ} (hr : 0 < r)
    {z₁ z₂ : EuclideanSpace ℝ (Fin d)} (hdist : r ≤ ‖z₁ - z₂‖) :
    stableLikeJumpKernel β α ψ κ z₁ z₂ ≤
      L₃ * max (Real.exp 1) L₁⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * r ^ β.toReal) := by
  have hβtop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hs_pos : 0 < ‖z₁ - z₂‖ := hr.trans_le hdist
  rw [stableLikeJumpKernel_apply, stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hs_pos]
  have hrpow : ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) ≤ r ^ (-(d : ℝ) - α) :=
    Real.rpow_le_rpow_of_nonpos hr hdist (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hψ_inv : (ψ ‖z₁ - z₂‖)⁻¹ ≤ max (Real.exp 1) L₁⁻¹ * Real.exp (-γ⁻¹ * r ^ β.toReal) := by
    by_cases hs1 : ‖z₁ - z₂‖ ≤ 1
    · rw [hψ.eq_one_of_mem_Ioc ⟨hs_pos, hs1⟩, inv_one]
      have hr1 : r ≤ 1 := hdist.trans hs1
      have hrp_le1 : r ^ β.toReal ≤ 1 :=
        Real.rpow_le_one hr.le hr1 (ENNReal.toReal_nonneg (a := β))
      have hγinv_le1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-γ⁻¹ * r ^ β.toReal) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : γ⁻¹ * r ^ β.toReal ≤ 1 := by
          calc γ⁻¹ * r ^ β.toReal ≤ 1 * 1 :=
                mul_le_mul hγinv_le1 hrp_le1 (Real.rpow_nonneg hr.le _) zero_le_one
            _ = 1 := one_mul 1
        linarith
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ max (Real.exp 1) L₁⁻¹ * Real.exp (-γ⁻¹ * r ^ β.toReal) :=
            mul_le_mul (le_max_left _ _) hexp_ge (Real.exp_pos _).le
              (le_trans (Real.exp_pos _).le (le_max_left _ _))
    · push Not at hs1
      have hlo := (hψ.bounds_of_ne_top hβtop hs1).1
      have hpos : 0 < L₁ * Real.exp (γ₁ * ‖z₁ - z₂‖ ^ β.toReal) := by
        have := hψ.L₁_pos; positivity
      have hinv1 : (ψ ‖z₁ - z₂‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-γ₁ * ‖z₁ - z₂‖ ^ β.toReal) := by
        calc (ψ ‖z₁ - z₂‖)⁻¹
            ≤ (L₁ * Real.exp (γ₁ * ‖z₁ - z₂‖ ^ β.toReal))⁻¹ :=
              (inv_le_inv₀ (hψ.pos_of_pos hs_pos) hpos).mpr hlo
          _ = L₁⁻¹ * (Real.exp (γ₁ * ‖z₁ - z₂‖ ^ β.toReal))⁻¹ := mul_inv _ _
          _ = L₁⁻¹ * Real.exp (-γ₁ * ‖z₁ - z₂‖ ^ β.toReal) := by
              rw [← Real.exp_neg, neg_mul]
      have hexp_le : Real.exp (-γ₁ * ‖z₁ - z₂‖ ^ β.toReal) ≤
          Real.exp (-γ⁻¹ * r ^ β.toReal) := by
        refine Real.exp_le_exp.mpr ?_
        have hrp := Real.rpow_le_rpow hr.le hdist (ENNReal.toReal_nonneg (a := β))
        have hmul := mul_le_mul hγ_le hrp (Real.rpow_nonneg hr.le _) hψ.γ₁_pos.le
        linarith
      exact hinv1.trans (mul_le_mul (le_max_right _ _) hexp_le (Real.exp_pos _).le
        (le_trans (Real.exp_pos _).le (le_max_left _ _)))
  have hrad_nn : 0 ≤ ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hs_pos.le _) (inv_nonneg.mpr (hψ.pos_of_pos hs_pos).le)
  have hmul : ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹ ≤
      r ^ (-(d : ℝ) - α) * (max (Real.exp 1) L₁⁻¹ * Real.exp (-γ⁻¹ * r ^ β.toReal)) :=
    mul_le_mul hrpow hψ_inv (inv_nonneg.mpr (hψ.pos_of_pos hs_pos).le) (Real.rpow_nonneg hr.le _)
  calc κ z₁ z₂ * (‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹)
      ≤ L₃ * (r ^ (-(d : ℝ) - α) *
          (max (Real.exp 1) L₁⁻¹ * Real.exp (-γ⁻¹ * r ^ β.toReal))) :=
        mul_le_mul (hκ.le_upper z₁ z₂) hmul hrad_nn hκ.L₃_pos.le
    _ = L₃ * max (Real.exp 1) L₁⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * r ^ β.toReal) := by
        ring

/-- Jump-kernel stretched-exponential tail bound for $1 < \beta < \infty$ and distance
$\|z_1 - z_2\| \ge \frac{3}{2} r$ with $r \ge 1$. -/
private lemma stableLikeJumpKernel_le_superexp {L₁ L₂ γ₁ γ₂ L₃ L₄ ρ C₂ : ℝ}
    (hα : 0 < α) (hβtop : β ≠ ⊤) (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    (hC₂_le : C₂⁻¹ ≤ γ₁) {r : ℝ} (hr1 : 1 ≤ r)
    {z₁ z₂ : EuclideanSpace ℝ (Fin d)} (hdist : (3 / 2 : ℝ) * r ≤ ‖z₁ - z₂‖) :
    stableLikeJumpKernel β α ψ κ z₁ z₂ ≤
      L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hs_gt1 : 1 < ‖z₁ - z₂‖ := by linarith
  have hs_pos : 0 < ‖z₁ - z₂‖ := zero_lt_one.trans hs_gt1
  have hr_le_s : r ≤ ‖z₁ - z₂‖ := by linarith
  rw [stableLikeJumpKernel_apply, stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hs_pos]
  have hrpow_le1 : ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs_gt1.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hlo := (hψ.bounds_of_ne_top hβtop hs_gt1).1
  have hpos : 0 < L₁ * Real.exp (γ₁ * ‖z₁ - z₂‖ ^ β.toReal) := by
    have := hψ.L₁_pos; positivity
  have hψ_inv : (ψ ‖z₁ - z₂‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal) := by
    calc (ψ ‖z₁ - z₂‖)⁻¹
        ≤ (L₁ * Real.exp (γ₁ * ‖z₁ - z₂‖ ^ β.toReal))⁻¹ :=
          (inv_le_inv₀ (hψ.pos_of_pos hs_pos) hpos).mpr hlo
      _ = L₁⁻¹ * Real.exp (-γ₁ * ‖z₁ - z₂‖ ^ β.toReal) := by
          rw [mul_inv, ← Real.exp_neg, neg_mul]
      _ ≤ L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hψ.L₁_pos.le)
          have hrp := Real.rpow_le_rpow hr_pos.le hr_le_s (ENNReal.toReal_nonneg (a := β))
          have hmul := mul_le_mul hC₂_le hrp (Real.rpow_nonneg hr_pos.le _) hψ.γ₁_pos.le
          linarith
  have hrad_le : ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹ ≤
      L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal) := by
    calc ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹
        ≤ 1 * (L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal)) :=
          mul_le_mul hrpow_le1 hψ_inv (inv_nonneg.mpr (hψ.pos_of_pos hs_pos).le) zero_le_one
      _ = L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal) := one_mul _
  have hrad_nn : 0 ≤ ‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hs_pos.le _) (inv_nonneg.mpr (hψ.pos_of_pos hs_pos).le)
  calc κ z₁ z₂ * (‖z₁ - z₂‖ ^ (-(d : ℝ) - α) * (ψ ‖z₁ - z₂‖)⁻¹)
      ≤ L₃ * (L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal)) :=
        mul_le_mul (hκ.le_upper z₁ z₂) hrad_le hrad_nn hκ.L₃_pos.le
    _ = L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r ^ β.toReal) := by ring

end JumpKernelTailBounds

section OneSidedUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Far-field barrier comparison step (Case 3 of the one-sided upper bound): when
$\delta_D(x) < h / 2$ and $12 K_{\mathrm{rad}} h < \|x - y\|$, parabolic barrier comparison on the
collar $W \subseteq B(x, K_{\mathrm{rad}} h)$ yields both the polynomial bound and the full
four-regime profile bound at distance $\|x - y\| / 3$. -/
private lemma oneSided_far_barrier_step
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {L₁ L₂ γ₁ γ₂ L₃ L₄ ρ : ℝ}
    (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    {T γ C₂ c_ws C_poly K_rad C_bar c_t m_h : ℝ}
    (hT : 0 < T) (hγ1 : 1 ≤ γ) (hγ_le : γ⁻¹ ≤ γ₁)
    (hC₂1 : 1 ≤ C₂) (hC₂_le : C₂⁻¹ ≤ γ₁) (hc_ws : 1 ≤ c_ws) (hC_poly : 1 ≤ C_poly)
    (hK_rad : 1 ≤ K_rad) (hC_bar : 1 ≤ C_bar) (hc_t : 0 < c_t) (hm_h : 0 < m_h)
    (hws : ∀ r ∈ Ioc 0 T, ∀ u v : EuclideanSpace ℝ (Fin d),
      p r u v ≤ c_ws * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T r ‖u - v‖)
    (hpoly : ∀ r ∈ Ioc 0 T, ∀ u v : EuclideanSpace ℝ (Fin d),
      u ≠ v → p r u v ≤ C_poly * min (r ^ (-(d : ℝ) / α)) (r * ‖u - v‖ ^ (-(d : ℝ) - α)))
    {D W : Set (EuclideanSpace ℝ (Fin d))} (hD : HasLocalInwardTranslation D) (hDc : Dᶜ.Nonempty)
    (hW : HasLocalInwardTranslation W) (hW_sub : W ⊆ D) (hW_bdd : Bornology.IsBounded W)
    {t h : ℝ} (ht : t ∈ Ioc 0 T) (hh_pos : 0 < h)
    (hh_lo : m_h * t ^ α⁻¹ ≤ h) (hh_hi : h ≤ (c_t * t) ^ α⁻¹)
    {x y : EuclideanSpace ℝ (Fin d)} (hxW : x ∈ W) (hyD : y ∈ D)
    (hδx_lt : boundaryDist D x < h / 2)
    (hW_ball : W ⊆ Metric.ball x (K_rad * h))
    (hR_gt : 12 * K_rad * h < ‖x - y‖)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_cont : ContinuousOn w W) (hw_nn : ∀ z, 0 ≤ w z) (hw_DW : ∀ z ∈ D \ W, 1 ≤ w z)
    (hw_x : w x ≤ C_bar * (boundaryDist D x / h) ^ (α / 2))
    (hw_super : ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ → (∀ z, 0 ≤ φ z) →
      c_t * h ^ (-α) * ∫ z in W, φ z ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ) :
    let K_w := C_bar * max 1 (m_h ^ (-(α / 2)))
    let K_m := max 1 ((4 * K_rad * m_h) ^ (-(d : ℝ) - α))
    let C_B := K_w * max (C_poly * (3 : ℝ) ^ ((d : ℝ) + α)) (L₃ * (2 : ℝ) ^ ((d : ℝ) + α)) * K_m
    let C_A := max C_B
      (K_w * max c_ws (L₃ * max (Real.exp 1) L₁⁻¹) * K_m)
    pD D t x y ≤ C_A * dirichletBoundaryFactor α D t x *
        stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) ∧
      pD D t x y ≤ C_B * dirichletBoundaryFactor α D t x *
        min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have hK_rad_pos : 0 < K_rad := zero_lt_one.trans_le hK_rad
  set R : ℝ := ‖x - y‖
  have hR_pos : 0 < R := (by positivity : 0 < 12 * K_rad * h).trans hR_gt
  set r₁ : ℝ := R / 12
  set r₂ : ℝ := 7 * R / 12
  set r₃ : ℝ := R / 3
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr₂_sub : r₂ - r₁ = R / 2 := by dsimp only [r₁, r₂]; ring
  have hr₃_pos : 0 < r₃ := by positivity
  have hW_ball₁ : W ⊆ Metric.ball x r₁ :=
    hW_ball.trans (Metric.ball_subset_ball (by dsimp only [r₁]; linarith))
  have hδy_pos : 0 < boundaryDist D y := boundaryDist_pos_of_isOpen hD.isOpen hDc hyD
  set r_y : ℝ := min (boundaryDist D y / 2) (R / 12)
  have hry_pos : 0 < r_y := lt_min (half_pos hδy_pos) (by positivity)
  have hBy_sub : Metric.ball y r_y ⊆ D :=
    ball_subset_of_le_boundaryDist ((min_le_left _ _).trans (half_le_self hδy_pos.le))
  have hdisj : Disjoint (Metric.ball x r₂) (Metric.ball y r_y) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hd1 : dist x z < r₂ := by simpa [Metric.mem_ball, dist_comm] using hz₁
    have hd2 : dist z y < r_y := by simpa [Metric.mem_ball] using hz₂
    have hry_le : r_y ≤ R / 12 := min_le_right _ _
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_eq_norm] at htri
    dsimp only [r₂, R] at hd1 hry_le htri
    linarith
  have hdist_ge : ∀ z ∈ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y r_y, r₃ < ‖z - ξ‖ := by
    intro z hz ξ hξ
    have hd1 : dist x z < r₂ := by simpa [Metric.mem_ball, dist_comm] using hz
    have hd2 : dist ξ y < r_y := Metric.mem_ball.mp hξ
    have hry_le : r_y ≤ R / 12 := min_le_right _ _
    have htri : dist x y ≤ dist x z + dist z ξ + dist ξ y := by
      linarith [dist_triangle x ξ y, dist_triangle x z ξ]
    rw [dist_eq_norm] at hd1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
    dsimp only [r₂, r₃, R] at hd1 hry_le htri ⊢
    linarith
  -- Barrier decay bound `c_bar ≥ t⁻¹` and `w x ≤ K_w * bf(t, x)`.
  set c_bar : ℝ := c_t * h ^ (-α)
  have hc_bar_pos : 0 < c_bar := mul_pos hc_t (Real.rpow_pos_of_pos hh_pos _)
  have hinv_cbar_le : c_bar⁻¹ ≤ t := by
    have h1 : h ^ α ≤ c_t * t := by
      calc h ^ α ≤ ((c_t * t) ^ α⁻¹) ^ α := Real.rpow_le_rpow hh_pos.le hh_hi hα.le
        _ = c_t * t := Real.rpow_inv_rpow (mul_pos hc_t ht_pos).le hα.ne'
    have h2 : t⁻¹ ≤ c_bar := by
      dsimp only [c_bar]
      rw [Real.rpow_neg hh_pos.le, inv_le_iff_one_le_mul₀' ht_pos,
        ← div_eq_mul_inv, mul_div_assoc', one_le_div (Real.rpow_pos_of_pos hh_pos α)]
      linarith
    calc c_bar⁻¹ ≤ (t⁻¹)⁻¹ := (inv_le_inv₀ hc_bar_pos (inv_pos.mpr ht_pos)).mpr h2
      _ = t := inv_inv t
  set K_w : ℝ := C_bar * max 1 (m_h ^ (-(α / 2)))
  have hKw_ge1 : 1 ≤ K_w :=
    one_le_mul_of_one_le_of_one_le hC_bar (le_max_left _ _)
  have hKw_pos : 0 < K_w := zero_lt_one.trans_le hKw_ge1
  have hwx_bf : w x ≤ K_w * dirichletBoundaryFactor α D t x := by
    rw [dirichletBoundaryFactor_of_pos α D ht_pos x]
    have hδx_nn : 0 ≤ boundaryDist D x := boundaryDist_nonneg D x
    have htα_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht_pos _
    by_cases hbig : t ^ α⁻¹ ≤ boundaryDist D x
    · have hmin1 : min 1 (boundaryDist D x / t ^ α⁻¹) = 1 :=
        min_eq_left ((one_le_div htα_pos).mpr hbig)
      rw [hmin1, Real.one_rpow, mul_one]
      have hrat1 : boundaryDist D x / h ≤ 1 := (div_le_one hh_pos).mpr (by linarith)
      have hrp1 : (boundaryDist D x / h) ^ (α / 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hδx_nn hh_pos.le) hrat1 (by positivity)
      calc w x ≤ C_bar * (boundaryDist D x / h) ^ (α / 2) := hw_x
        _ ≤ C_bar * 1 := mul_le_mul_of_nonneg_left hrp1 (zero_le_one.trans hC_bar)
        _ = C_bar := mul_one C_bar
        _ ≤ C_bar * max 1 (m_h ^ (-(α / 2))) :=
            le_mul_of_one_le_right (zero_le_one.trans hC_bar) (le_max_left _ _)
    · push Not at hbig
      have hmin_eq : min 1 (boundaryDist D x / t ^ α⁻¹) = boundaryDist D x / t ^ α⁻¹ :=
        min_eq_right ((div_le_one htα_pos).mpr hbig.le)
      rw [hmin_eq]
      have hrat : boundaryDist D x / h ≤ m_h⁻¹ * (boundaryDist D x / t ^ α⁻¹) := by
        calc boundaryDist D x / h
            ≤ boundaryDist D x / (m_h * t ^ α⁻¹) :=
              div_le_div_of_nonneg_left hδx_nn (mul_pos hm_h htα_pos) hh_lo
          _ = m_h⁻¹ * (boundaryDist D x / t ^ α⁻¹) := by ring
      have hrp : (boundaryDist D x / h) ^ (α / 2) ≤
          m_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) := by
        calc (boundaryDist D x / h) ^ (α / 2)
            ≤ (m_h⁻¹ * (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
              Real.rpow_le_rpow (div_nonneg hδx_nn hh_pos.le) hrat (by positivity)
          _ = (m_h⁻¹) ^ (α / 2) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) :=
              Real.mul_rpow (inv_nonneg.mpr hm_h.le) (div_nonneg hδx_nn htα_pos.le)
          _ = m_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) := by
              rw [Real.inv_rpow hm_h.le, Real.rpow_neg hm_h.le]
      calc w x ≤ C_bar * (boundaryDist D x / h) ^ (α / 2) := hw_x
        _ ≤ C_bar * (m_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left hrp (zero_le_one.trans hC_bar)
        _ = C_bar * m_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) := by ring
        _ ≤ K_w * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hC_bar))
              (Real.rpow_nonneg (div_nonneg hδx_nn htα_pos.le) _)
  -- Scale comparison `r₃ > 4 * K_rad * m_h * t ^ α⁻¹` gives `t * r₃^(-d-α) ≤ K_m * t^(-d/α)`.
  set K_m : ℝ := max 1 ((4 * K_rad * m_h) ^ (-(d : ℝ) - α))
  have hKm_ge1 : 1 ≤ K_m := le_max_left _ _
  have hKm_pos : 0 < K_m := zero_lt_one.trans_le hKm_ge1
  have hr₃_lo : 4 * K_rad * m_h * t ^ α⁻¹ < r₃ := by
    have h1 : 12 * K_rad * (m_h * t ^ α⁻¹) ≤ 12 * K_rad * h :=
      mul_le_mul_of_nonneg_left hh_lo (by positivity)
    dsimp only [r₃]
    linarith
  have htr₃_le_diag : t * r₃ ^ (-(d : ℝ) - α) ≤ K_m * t ^ (-(d : ℝ) / α) := by
    have hc_pos : 0 < 4 * K_rad * m_h := by positivity
    calc t * r₃ ^ (-(d : ℝ) - α)
        ≤ t * (4 * K_rad * m_h * t ^ α⁻¹) ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos (Real.rpow_pos_of_pos ht_pos _))
              hr₃_lo.le (by linarith [Nat.cast_nonneg (α := ℝ) d])) ht_pos.le
      _ = (4 * K_rad * m_h) ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) :=
          mul_rpow_neg_dim_sub_alpha_scale hα hc_pos ht_pos
      _ ≤ K_m * t ^ (-(d : ℝ) / α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)
  have htR_le_diag : t * R ^ (-(d : ℝ) - α) ≤ K_m * t ^ (-(d : ℝ) / α) := by
    have hR_ge : r₃ ≤ R := by dsimp only [r₃]; linarith
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr₃_pos hR_ge (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      ht_pos.le).trans htr₃_le_diag
  have htR_le_min : t * R ^ (-(d : ℝ) - α) ≤
      K_m * min (t ^ (-(d : ℝ) / α)) (t * R ^ (-(d : ℝ) - α)) := by
    rw [mul_min_of_nonneg _ _ hKm_pos.le]
    exact le_min htR_le_diag (le_mul_of_one_le_left
      (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _)) hKm_ge1)
  -- Bound B (polynomial bound):
  set M_B : ℝ := max (C_poly * (3 : ℝ) ^ ((d : ℝ) + α)) (L₃ * (2 : ℝ) ^ ((d : ℝ) + α))
  set C_B : ℝ := K_w * M_B * K_m
  have hMB_pos : 0 < M_B := by
    have : 0 < C_poly * (3 : ℝ) ^ ((d : ℝ) + α) := by positivity
    exact this.trans_le (le_max_left _ _)
  have hB : pD D t x y ≤ C_B * dirichletBoundaryFactor α D t x *
      min (t ^ (-(d : ℝ) / α)) (t * R ^ (-(d : ℝ) - α)) := by
    set M₁ : ℝ := C_poly * (3 : ℝ) ^ ((d : ℝ) + α) * (t * R ^ (-(d : ℝ) - α))
    set J_sup : ℝ := L₃ * (2 : ℝ) ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α)
    have hM₁_nn : 0 ≤ M₁ := by positivity
    have hJ_nn : 0 ≤ J_sup := by have := hκ.L₃_pos; positivity
    have hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y r_y,
        pD D r z ξ ≤ M₁ := by
      intro r hr z hz ξ hξ
      have hd_gt : r₃ < ‖z - ξ‖ := hdist_ge z hz.2 ξ hξ
      have hne : z ≠ ξ := fun h ↦ by
        rw [h, sub_self, norm_zero] at hd_gt; linarith
      have hrp : ‖z - ξ‖ ^ (-(d : ℝ) - α) ≤ (3 : ℝ) ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α) := by
        calc ‖z - ξ‖ ^ (-(d : ℝ) - α)
            ≤ (R / 3) ^ (-(d : ℝ) - α) :=
              Real.rpow_le_rpow_of_nonpos hr₃_pos hd_gt.le
                (by linarith [Nat.cast_nonneg (α := ℝ) d])
          _ = (3 : ℝ) ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α) := by
              rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring]
              exact div_rpow_neg hR_pos.le (by norm_num)
      calc pD D r z ξ ≤ p r z ξ := hsys.killedFamily.le_ambient hD.isOpen hr.1 z ξ
        _ ≤ C_poly * min (r ^ (-(d : ℝ) / α)) (r * ‖z - ξ‖ ^ (-(d : ℝ) - α)) :=
            hpoly r ⟨hr.1, hr.2.trans ht_le⟩ z ξ hne
        _ ≤ C_poly * (r * ‖z - ξ‖ ^ (-(d : ℝ) - α)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hC_poly)
        _ ≤ C_poly * (t * ((3 : ℝ) ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hr.2 hrp (Real.rpow_nonneg (hr₃_pos.trans hd_gt).le _) ht_pos.le)
              (zero_le_one.trans hC_poly)
        _ = M₁ := by dsimp only [M₁]; ring
    have hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup := by
      intro z₁ z₂ hdist
      rw [hr₂_sub] at hdist
      have h1 := stableLikeJumpKernel_le_poly hα hψ.hasTemperingProfile hκ (half_pos hR_pos) hdist
      have h2 : (R / 2) ^ (-(d : ℝ) - α) = (2 : ℝ) ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α) := by
        rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring]
        exact div_rpow_neg hR_pos.le (by norm_num)
      calc stableLikeJumpKernel β α ψ κ z₁ z₂
          ≤ L₃ * (R / 2) ^ (-(d : ℝ) - α) := h1
        _ = J_sup := by rw [h2]; dsimp only [J_sup]; ring
    have hbar := killed_kernel_le_of_barrier hsys hD hW hW_sub hW_bdd hxW hyD
      hr₁_pos hr₁₂ hry_pos hW_ball₁ hBy_sub hdisj ht_pos hw_dom hw_cont hw_nn hw_DW
      hc_bar_pos hw_super hM₁_nn hJ_nn hker_bd hJ_bd
    have hmax_le : max M₁ (J_sup / c_bar) ≤ M_B * (t * R ^ (-(d : ℝ) - α)) := by
      refine max_le ?_ ?_
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _))
      · calc J_sup / c_bar = J_sup * c_bar⁻¹ := div_eq_mul_inv _ _
          _ ≤ J_sup * t := mul_le_mul_of_nonneg_left hinv_cbar_le hJ_nn
          _ = L₃ * (2 : ℝ) ^ ((d : ℝ) + α) * (t * R ^ (-(d : ℝ) - α)) := by
              dsimp only [J_sup]; ring
          _ ≤ M_B * (t * R ^ (-(d : ℝ) - α)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _))
    calc pD D t x y ≤ max M₁ (J_sup / c_bar) * w x := hbar
      _ ≤ (M_B * (t * R ^ (-(d : ℝ) - α))) * (K_w * dirichletBoundaryFactor α D t x) :=
          mul_le_mul hmax_le hwx_bf (hw_nn x)
            (mul_nonneg hMB_pos.le (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _)))
      _ = K_w * M_B * dirichletBoundaryFactor α D t x * (t * R ^ (-(d : ℝ) - α)) := by ring
      _ ≤ K_w * M_B * dirichletBoundaryFactor α D t x *
            (K_m * min (t ^ (-(d : ℝ) / α)) (t * R ^ (-(d : ℝ) - α))) :=
          mul_le_mul_of_nonneg_left htR_le_min
            (mul_nonneg (mul_nonneg hKw_pos.le hMB_pos.le) (dirichletBoundaryFactor_nonneg _ _ _ _))
      _ = C_B * dirichletBoundaryFactor α D t x *
            min (t ^ (-(d : ℝ) / α)) (t * R ^ (-(d : ℝ) - α)) := by
          dsimp only [C_B]; ring
  -- Bound A (full four-regime profile at `r₃ = R / 3`):
  set M_A : ℝ := max c_ws (L₃ * max (Real.exp 1) L₁⁻¹)
  set C_A : ℝ := max C_B (K_w * M_A * K_m)
  have hMA_pos : 0 < M_A := (zero_lt_one.trans_le hc_ws).trans_le (le_max_left _ _)
  have hA : pD D t x y ≤ C_A * dirichletBoundaryFactor α D t x *
      stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t r₃ := by
    by_cases hβ1 : β ≤ 1
    · -- Sub-exponential regime `β ≤ 1`:
      set Q : ℝ := t * r₃ ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * r₃ ^ β.toReal)
      have hQ_nn : 0 ≤ Q := by positivity
      have hQ_le_prof : Q ≤ K_m * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t r₃ := by
        rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht_pos hT hr₃_pos,
          mul_min_of_nonneg _ _ hKm_pos.le]
        refine le_min ?_ (le_mul_of_one_le_left hQ_nn hKm_ge1)
        have hexp_le1 : Real.exp (-γ⁻¹ * r₃ ^ β.toReal) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h1 : 0 ≤ γ⁻¹ * r₃ ^ β.toReal :=
            mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hγ1)) (Real.rpow_nonneg hr₃_pos.le _)
          linarith
        calc Q ≤ t * r₃ ^ (-(d : ℝ) - α) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1
                (mul_nonneg ht_pos.le (Real.rpow_nonneg hr₃_pos.le _))
          _ = t * r₃ ^ (-(d : ℝ) - α) := mul_one _
          _ ≤ K_m * t ^ (-(d : ℝ) / α) := htr₃_le_diag
      set M₁ : ℝ := c_ws * Q
      set J_sup : ℝ := L₃ * max (Real.exp 1) L₁⁻¹ * r₃ ^ (-(d : ℝ) - α) *
        Real.exp (-γ⁻¹ * r₃ ^ β.toReal)
      have hM₁_nn : 0 ≤ M₁ := mul_nonneg (zero_le_one.trans hc_ws) hQ_nn
      have hJ_nn : 0 ≤ J_sup := by
        have : 0 ≤ max (Real.exp 1) L₁⁻¹ := (Real.exp_pos _).le.trans (le_max_left _ _)
        have := hκ.L₃_pos; positivity
      have hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y r_y,
          pD D r z ξ ≤ M₁ := by
        intro r hr z hz ξ hξ
        have hd_gt : r₃ < ‖z - ξ‖ := hdist_ge z hz.2 ξ hξ
        have hs_pos : 0 < ‖z - ξ‖ := hr₃_pos.trans hd_gt
        have hrp : ‖z - ξ‖ ^ (-(d : ℝ) - α) ≤ r₃ ^ (-(d : ℝ) - α) :=
          Real.rpow_le_rpow_of_nonpos hr₃_pos hd_gt.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hexp : Real.exp (-γ⁻¹ * ‖z - ξ‖ ^ β.toReal) ≤ Real.exp (-γ⁻¹ * r₃ ^ β.toReal) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := Real.rpow_le_rpow hr₃_pos.le hd_gt.le (ENNReal.toReal_nonneg (a := β))
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (zero_le_one.trans hγ1))
          linarith
        calc pD D r z ξ ≤ p r z ξ := hsys.killedFamily.le_ambient hD.isOpen hr.1 z ξ
          _ ≤ c_ws * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T r ‖z - ξ‖ :=
              hws r ⟨hr.1, hr.2.trans ht_le⟩ z ξ
          _ = c_ws * min (r ^ (-(d : ℝ) / α))
                (r * ‖z - ξ‖ ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * ‖z - ξ‖ ^ β.toReal)) := by
              rw [stableLikeSmallTimeProfile_of_le_one hβ1 hr.1 hT hs_pos]
          _ ≤ c_ws * (r * ‖z - ξ‖ ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * ‖z - ξ‖ ^ β.toReal)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hc_ws)
          _ ≤ c_ws * Q := mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hr.2 hrp (Real.rpow_nonneg hs_pos.le _) ht_pos.le)
                hexp (Real.exp_pos _).le (mul_nonneg ht_pos.le (Real.rpow_nonneg hr₃_pos.le _)))
              (zero_le_one.trans hc_ws)
      have hJ_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
          r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup := by
        intro z₁ z₂ hdist
        rw [hr₂_sub] at hdist
        exact stableLikeJumpKernel_le_subexp hα hβ1 hψ hκ hγ1 hγ_le hr₃_pos
          (by dsimp only [r₃]; linarith)
      have hbar := killed_kernel_le_of_barrier hsys hD hW hW_sub hW_bdd hxW hyD
        hr₁_pos hr₁₂ hry_pos hW_ball₁ hBy_sub hdisj ht_pos hw_dom hw_cont hw_nn hw_DW
        hc_bar_pos hw_super hM₁_nn hJ_nn hker_bd hJ_bd
      have hmax_le : max M₁ (J_sup / c_bar) ≤ M_A * Q := by
        refine max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ_nn) ?_
        calc J_sup / c_bar = J_sup * c_bar⁻¹ := div_eq_mul_inv _ _
          _ ≤ J_sup * t := mul_le_mul_of_nonneg_left hinv_cbar_le hJ_nn
          _ = L₃ * max (Real.exp 1) L₁⁻¹ * Q := by dsimp only [J_sup, Q]; ring
          _ ≤ M_A * Q := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_nn
      calc pD D t x y ≤ max M₁ (J_sup / c_bar) * w x := hbar
        _ ≤ (M_A * Q) * (K_w * dirichletBoundaryFactor α D t x) :=
            mul_le_mul hmax_le hwx_bf (hw_nn x) (mul_nonneg hMA_pos.le hQ_nn)
        _ = K_w * M_A * dirichletBoundaryFactor α D t x * Q := by ring
        _ ≤ K_w * M_A * dirichletBoundaryFactor α D t x *
              (K_m * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t r₃) :=
            mul_le_mul_of_nonneg_left hQ_le_prof
              (mul_nonneg (mul_nonneg hKw_pos.le hMA_pos.le)
                (dirichletBoundaryFactor_nonneg _ _ _ _))
        _ = K_w * M_A * K_m * dirichletBoundaryFactor α D t x *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t r₃ := by ring
        _ ≤ C_A * dirichletBoundaryFactor α D t x *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t r₃ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (dirichletBoundaryFactor_nonneg _ _ _ _))
              (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
    · push Not at hβ1
      by_cases hr₃_lt1 : r₃ < 1
      · -- Super-exponential / truncated short-range `r₃ < 1`: directly from Bound B!
        rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hr₃_pos hr₃_lt1]
        have hmin_le : min (t ^ (-(d : ℝ) / α)) (t * R ^ (-(d : ℝ) - α)) ≤
            min (t ^ (-(d : ℝ) / α)) (t * r₃ ^ (-(d : ℝ) - α)) :=
          min_le_min le_rfl (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr₃_pos (by dsimp only [r₃]; linarith)
              (by linarith [Nat.cast_nonneg (α := ℝ) d])) ht_pos.le)
        calc pD D t x y
            ≤ C_B * dirichletBoundaryFactor α D t x *
                min (t ^ (-(d : ℝ) / α)) (t * R ^ (-(d : ℝ) - α)) := hB
          _ ≤ C_A * dirichletBoundaryFactor α D t x *
                min (t ^ (-(d : ℝ) / α)) (t * r₃ ^ (-(d : ℝ) - α)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (dirichletBoundaryFactor_nonneg _ _ _ _))
                hmin_le
                (le_min (Real.rpow_nonneg ht_pos.le _)
                  (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _)))
                (mul_nonneg (le_trans (by positivity : (0 : ℝ) ≤ C_B) (le_max_left _ _))
                  (dirichletBoundaryFactor_nonneg _ _ _ _))
      · -- Super-exponential / truncated far-field `1 ≤ r₃`:
        push Not at hr₃_lt1
        set P : ℝ := stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t r₃
        have hP_nn : 0 ≤ P := stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _
        set M₁ : ℝ := c_ws * P
        have hM₁_nn : 0 ≤ M₁ := mul_nonneg (zero_le_one.trans hc_ws) hP_nn
        have hker_bd : ∀ r ∈ Ioc 0 t, ∀ z ∈ (D \ W) ∩ Metric.ball x r₂, ∀ ξ ∈ Metric.ball y r_y,
            pD D r z ξ ≤ M₁ := by
          intro r hr z hz ξ hξ
          have hd_gt : r₃ < ‖z - ξ‖ := hdist_ge z hz.2 ξ hξ
          have hs_pos : 0 < ‖z - ξ‖ := hr₃_pos.trans hd_gt
          have hk_ge1 : 1 ≤ ‖z - ξ‖ / r₃ := (one_le_div hr₃_pos).mpr hd_gt.le
          have hk_le_s : ‖z - ξ‖ / r₃ ≤ ‖z - ξ‖ := div_le_self hs_pos.le hr₃_lt1
          have hscale := stableLikeSmallTimeProfile_le_div_of_one_le β d hα
            (inv_nonneg.mpr (zero_le_one.trans hC₂1)) (inv_nonneg.mpr (zero_le_one.trans hγ1))
            hr.1 (hr.2.trans ht_le) hs_pos hk_ge1 (Or.inr (Or.inr hk_le_s))
          rw [show ‖z - ξ‖ / (‖z - ξ‖ / r₃) = r₃ by field_simp [hs_pos.ne', hr₃_pos.ne']] at hscale
          have htime := stableLikeSmallTimeProfile_le_of_time_le_of_one_le β d
            (α := α) (a := C₂⁻¹) (b := γ⁻¹) (inv_nonneg.mpr (zero_le_one.trans hC₂1))
            hβ1 hr.1 hr.2 ht_le hr₃_lt1
          calc pD D r z ξ ≤ p r z ξ := hsys.killedFamily.le_ambient hD.isOpen hr.1 z ξ
            _ ≤ c_ws * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T r ‖z - ξ‖ :=
                hws r ⟨hr.1, hr.2.trans ht_le⟩ z ξ
            _ ≤ c_ws * P :=
                mul_le_mul_of_nonneg_left (hscale.trans htime) (zero_le_one.trans hc_ws)
        have hJ_exists : ∃ J_sup ≥ (0 : ℝ), J_sup / c_bar ≤ M_A * P ∧
            ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
              r₂ - r₁ ≤ ‖z₁ - z₂‖ → stableLikeJumpKernel β α ψ κ z₁ z₂ ≤ J_sup := by
          by_cases hβtop : β ≠ ⊤
          · refine ⟨L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r₃ ^ β.toReal),
              by have := hκ.L₃_pos; have := hψ.L₁_pos; positivity, ?_, fun z₁ z₂ hdist ↦ ?_⟩
            · have hJ_nn : 0 ≤ L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r₃ ^ β.toReal) := by
                have := hκ.L₃_pos; have := hψ.L₁_pos; positivity
              have hexp_le : Real.exp (-C₂⁻¹ * r₃ ^ β.toReal) ≤
                  Real.exp (-C₂⁻¹ * min
                    (r₃ * (truncatedPosLog (T * r₃ / t)) ^ ((β.toReal - 1) / β.toReal))
                    (r₃ ^ β.toReal)) := by
                refine Real.exp_le_exp.mpr ?_
                have h1 := mul_le_mul_of_nonneg_left (min_le_right
                  (r₃ * (truncatedPosLog (T * r₃ / t)) ^ ((β.toReal - 1) / β.toReal))
                  (r₃ ^ β.toReal)) (inv_nonneg.mpr (zero_le_one.trans hC₂1))
                linarith
              have hL_le : L₃ * L₁⁻¹ ≤ M_A :=
                (mul_le_mul_of_nonneg_left (le_max_right (Real.exp 1) L₁⁻¹) hκ.L₃_pos.le).trans
                  (le_max_right _ _)
              calc L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r₃ ^ β.toReal) / c_bar
                  = L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r₃ ^ β.toReal) * c_bar⁻¹ := div_eq_mul_inv _ _
                _ ≤ L₃ * L₁⁻¹ * Real.exp (-C₂⁻¹ * r₃ ^ β.toReal) * t :=
                    mul_le_mul_of_nonneg_left hinv_cbar_le hJ_nn
                _ = L₃ * L₁⁻¹ * (t * Real.exp (-C₂⁻¹ * r₃ ^ β.toReal)) := by ring
                _ ≤ M_A * P := by
                    dsimp only [P]
                    rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht_pos hT hr₃_lt1]
                    exact mul_le_mul hL_le
                      (mul_le_mul_of_nonneg_left hexp_le ht_pos.le)
                      (mul_nonneg ht_pos.le (Real.exp_pos _).le) hMA_pos.le
            · rw [hr₂_sub] at hdist
              exact stableLikeJumpKernel_le_superexp hα hβtop hψ hκ hC₂_le hr₃_lt1
                (by dsimp only [r₃]; linarith)
          · push Not at hβtop; subst hβtop
            refine ⟨0, le_rfl, ?_, fun z₁ z₂ hdist ↦ ?_⟩
            · rw [zero_div]; exact mul_nonneg hMA_pos.le hP_nn
            · rw [hr₂_sub] at hdist
              have hs_gt1 : 1 < ‖z₁ - z₂‖ := by dsimp only [r₃] at hr₃_lt1; linarith
              rw [stableLikeJumpKernel_apply,
                stableLikeRadialProfile_top_of_one_lt d α ψ hs_gt1, mul_zero]
        obtain ⟨J_sup, hJ_nn, hJc_le, hJ_bd⟩ := hJ_exists
        have hbar := killed_kernel_le_of_barrier hsys hD hW hW_sub hW_bdd hxW hyD
          hr₁_pos hr₁₂ hry_pos hW_ball₁ hBy_sub hdisj ht_pos hw_dom hw_cont hw_nn hw_DW
          hc_bar_pos hw_super hM₁_nn hJ_nn hker_bd hJ_bd
        have hmax_le : max M₁ (J_sup / c_bar) ≤ M_A * P :=
          max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hP_nn) hJc_le
        calc pD D t x y ≤ max M₁ (J_sup / c_bar) * w x := hbar
          _ ≤ (M_A * P) * (K_w * dirichletBoundaryFactor α D t x) :=
              mul_le_mul hmax_le hwx_bf (hw_nn x) (mul_nonneg hMA_pos.le hP_nn)
          _ = K_w * M_A * dirichletBoundaryFactor α D t x * P := by ring
          _ ≤ K_w * M_A * K_m * dirichletBoundaryFactor α D t x * P := by
              have h1 : K_w * M_A ≤ K_w * M_A * K_m :=
                le_mul_of_one_le_right (mul_nonneg hKw_pos.le hMA_pos.le) hKm_ge1
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (dirichletBoundaryFactor_nonneg _ _ _ _)) hP_nn
          _ ≤ C_A * dirichletBoundaryFactor α D t x * P :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _)
                  (dirichletBoundaryFactor_nonneg _ _ _ _)) hP_nn
  exact ⟨hA, hB⟩

/-- **Simultaneous One-Sided Small-Time Boundary Heat-Kernel Upper Bound**: there exists a global
rate $\gamma \ge 1$ such that for every $C^{1,\eta}$ parameter tuple $(\eta, r_0, \Lambda_0, T)$,
there exist $C_2 \ge 1$ and $c_1 \ge 1$ bounding $p_D(t, x, y)$ by both
$c_1 \mathrm{bf}(t, x) \Psi^1_{C_2^{-1}, \gamma^{-1}, T}(t, \|x - y\| / 3)$ and the universal
polynomial profile $c_1 \mathrm{bf}(t, x) \min(t^{-d/\alpha}, t \|x - y\|^{-d-\alpha})$. -/
theorem exists_c1Holder_oneSided_upper (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ 1, ∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
      ∃ C₂ ≥ 1, ∃ c₁ ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          pD D t x y ≤ c₁ * dirichletBoundaryFactor α D t x *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) ∧
            pD D t x y ≤ c₁ * dirichletBoundaryFactor α D t x *
              (if x = y then t ^ (-(d : ℝ) / α)
                else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
  have hadm := hsys.admissible
  have hα : 0 < α := hadm.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨γ_ws, hγ_ws1, hws_all⟩ := exists_wholeSpace_smallTime_upper hsys
  set γ : ℝ := max γ_ws (max γ₁⁻¹ 1)
  have hγ1 : 1 ≤ γ := (le_max_right γ₁⁻¹ 1).trans (le_max_right _ _)
  have hγ_ws_le : γ_ws ≤ γ := le_max_left _ _
  have hγ_inv_ws : γ⁻¹ ≤ γ_ws⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hγ1) (zero_lt_one.trans_le hγ_ws1)).mpr hγ_ws_le
  have hγ_inv_le : γ⁻¹ ≤ γ₁ := by
    have h1 : γ₁⁻¹ ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
    calc γ⁻¹ ≤ (γ₁⁻¹)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hγ1) (inv_pos.mpr hψ.γ₁_pos)).mpr h1
      _ = γ₁ := inv_inv γ₁
  refine ⟨γ, hγ1, fun {η r₀ Λ₀ T} hη_lo hη_hi hr₀ hΛ₀ hT ↦ ?_⟩
  obtain ⟨C₂_ws, hC₂_ws1, c_ws, hc_ws1, hws_T⟩ := hws_all hT
  obtain ⟨C_poly, hC_poly1, hpoly_T⟩ := exists_wholeSpace_poly_upper hsys hT
  obtain ⟨C_surv, hC_surv1, hsurv_T⟩ :=
    exists_c1Holder_survivalProb_upper hd hsys hη_lo hη_hi hr₀ hΛ₀ hT
  obtain ⟨h₀, hh₀_pos, K_rad, hK_rad1, C_bar, hC_bar1, c_t, hc_t_pos, hbar_all⟩ :=
    exists_c1Holder_upper_barrier_for_comparison hd hadm hη_lo hη_hi hr₀ hΛ₀
  set C₂ : ℝ := max C₂_ws (max γ₁⁻¹ 1)
  have hC₂1 : 1 ≤ C₂ := (le_max_right γ₁⁻¹ 1).trans (le_max_right _ _)
  have hC₂_inv_ws : C₂⁻¹ ≤ C₂_ws⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hC₂1) (zero_lt_one.trans_le hC₂_ws1)).mpr (le_max_left _ _)
  have hC₂_inv_le : C₂⁻¹ ≤ γ₁ := by
    have h1 : γ₁⁻¹ ≤ C₂ := (le_max_left _ _).trans (le_max_right _ _)
    calc C₂⁻¹ ≤ (γ₁⁻¹)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hC₂1) (inv_pos.mpr hψ.γ₁_pos)).mpr h1
      _ = γ₁ := inv_inv γ₁
  have hws_k : ∀ {k : ℝ}, 1 ≤ k → ∀ r ∈ Ioc 0 T, ∀ u v : EuclideanSpace ℝ (Fin d),
      p r u v ≤ c_ws * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T r (‖u - v‖ / k) := by
    intro k hk r hr u v
    exact (hws_T hk r hr u v).trans (mul_le_mul_of_nonneg_left
      (stableLikeSmallTimeProfile_anti_param β d α hC₂_inv_ws hγ_inv_ws hr.1 hr.2 (‖u - v‖ / k))
      (zero_le_one.trans hc_ws1))
  -- Collar scale `h = min h₁ ((c_t * t) ^ α⁻¹)` with `12 * K_rad * h₁ ≤ 2`.
  set h₁ : ℝ := min h₀ (1 / (6 * K_rad))
  have hh₁_pos : 0 < h₁ :=
    lt_min hh₀_pos (by have : 0 < K_rad := zero_lt_one.trans_le hK_rad1; positivity)
  have hh₁_le_h₀ : h₁ ≤ h₀ := min_le_left _ _
  have h12K_h₁ : 12 * K_rad * h₁ ≤ 2 := by
    have hKpos : 0 < K_rad := zero_lt_one.trans_le hK_rad1
    calc 12 * K_rad * h₁ ≤ 12 * K_rad * (1 / (6 * K_rad)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 2 := by field_simp; ring
  set m_h : ℝ := min (h₁ / T ^ α⁻¹) (c_t ^ α⁻¹)
  have hm_h_pos : 0 < m_h := lt_min (by positivity) (by positivity)
  set M_R : ℝ := max 1 (12 * K_rad * c_t ^ α⁻¹)
  have hMR_ge1 : 1 ≤ M_R := le_max_left _ _
  have hMR_pos : 0 < M_R := zero_lt_one.trans_le hMR_ge1
  -- Case 1, Case 2, Case 3 constants:
  set c_bf : ℝ := (min 1 (m_h / 2)) ^ (-(α / 2))
  have hc_bf_pos : 0 < c_bf := Real.rpow_pos_of_pos (lt_min zero_lt_one (half_pos hm_h_pos)) _
  set C_case1 : ℝ := max c_ws C_poly * c_bf
  set C_case2 : ℝ := C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) *
    M_R ^ ((d : ℝ) + α) * Real.exp 1
  set K_w : ℝ := C_bar * max 1 (m_h ^ (-(α / 2)))
  set K_m : ℝ := max 1 ((4 * K_rad * m_h) ^ (-(d : ℝ) - α))
  set C_B3 : ℝ := K_w * max (C_poly * (3 : ℝ) ^ ((d : ℝ) + α)) (L₃ * (2 : ℝ) ^ ((d : ℝ) + α)) * K_m
  set C_A3 : ℝ := max C_B3 (K_w * max c_ws (L₃ * max (Real.exp 1) L₁⁻¹) * K_m)
  set c₁ : ℝ := max 1 (max C_case1 (max C_case2 C_A3))
  have hc₁_ge1 : 1 ≤ c₁ := le_max_left _ _
  refine ⟨C₂, hC₂1, c₁, hc₁_ge1, fun {D} hD hDc t ht x hxD y hyD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have htα_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht_pos _
  set h : ℝ := min h₁ ((c_t * t) ^ α⁻¹)
  have hh_pos : 0 < h := lt_min hh₁_pos (Real.rpow_pos_of_pos (mul_pos hc_t_pos ht_pos) _)
  have hh_le_h₁ : h ≤ h₁ := min_le_left _ _
  have hh_hi : h ≤ (c_t * t) ^ α⁻¹ := min_le_right _ _
  have hh_lo : m_h * t ^ α⁻¹ ≤ h := by
    refine le_min ?_ ?_
    · have h1 : m_h ≤ h₁ / T ^ α⁻¹ := min_le_left _ _
      have htT : t ^ α⁻¹ ≤ T ^ α⁻¹ := Real.rpow_le_rpow ht_pos.le ht_le (inv_nonneg.mpr hα.le)
      calc m_h * t ^ α⁻¹ ≤ (h₁ / T ^ α⁻¹) * T ^ α⁻¹ :=
            mul_le_mul h1 htT htα_pos.le (by positivity)
        _ = h₁ := div_mul_cancel₀ h₁ (Real.rpow_pos_of_pos hT _).ne'
    · rw [Real.mul_rpow hc_t_pos.le ht_pos.le]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) htα_pos.le
  -- Case 1: `h / 2 ≤ boundaryDist D x`
  by_cases hfar_bdry : h / 2 ≤ boundaryDist D x
  · have hbf_lo : c_bf⁻¹ ≤ dirichletBoundaryFactor α D t x := by
      rw [dirichletBoundaryFactor_of_pos α D ht_pos x]
      have hmin_le : min 1 (m_h / 2) ≤ min 1 (boundaryDist D x / t ^ α⁻¹) := by
        refine min_le_min le_rfl ?_
        rw [le_div_iff₀ htα_pos]
        linarith
      dsimp only [c_bf]
      rw [← Real.rpow_neg (lt_min zero_lt_one (half_pos hm_h_pos)).le, neg_neg]
      exact Real.rpow_le_rpow (lt_min zero_lt_one (half_pos hm_h_pos)).le hmin_le (by positivity)
    have h1_le : 1 ≤ c_bf * dirichletBoundaryFactor α D t x := by
      calc (1 : ℝ) = c_bf * c_bf⁻¹ := (mul_inv_cancel₀ hc_bf_pos.ne').symm
        _ ≤ c_bf * dirichletBoundaryFactor α D t x :=
            mul_le_mul_of_nonneg_left hbf_lo hc_bf_pos.le
    have hC1_le : C_case1 ≤ c₁ := (le_max_left _ _).trans (le_max_right _ _)
    have hws_le : c_ws * c_bf ≤ c₁ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hc_bf_pos.le).trans hC1_le
    have hpoly_le : C_poly * c_bf ≤ c₁ :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hc_bf_pos.le).trans hC1_le
    constructor
    · calc pD D t x y ≤ p t x y := hsys.killedFamily.le_ambient hD.isOpen ht_pos x y
        _ ≤ c_ws * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) :=
            hws_k (by norm_num : (1 : ℝ) ≤ 3) t ht x y
        _ ≤ c_ws * (c_bf * dirichletBoundaryFactor α D t x) *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) := by
            have := mul_le_mul_of_nonneg_left h1_le (zero_le_one.trans hc_ws1)
            rw [mul_one] at this
            exact mul_le_mul_of_nonneg_right this
              (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
        _ = (c_ws * c_bf) * dirichletBoundaryFactor α D t x *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) := by ring
        _ ≤ c₁ * dirichletBoundaryFactor α D t x *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hws_le (dirichletBoundaryFactor_nonneg _ _ _ _))
              (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
    · have hpol : p t x y ≤ C_poly *
          (if x = y then t ^ (-(d : ℝ) / α)
            else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
        split_ifs with hxy
        · exact (hpoly_T t ht x y).1
        · exact (hpoly_T t ht x y).2 hxy
      have hpol_nn : 0 ≤ if x = y then t ^ (-(d : ℝ) / α)
          else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
        split_ifs
        · exact Real.rpow_nonneg ht_pos.le _
        · exact le_min (Real.rpow_nonneg ht_pos.le _)
            (mul_nonneg ht_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      calc pD D t x y ≤ p t x y := hsys.killedFamily.le_ambient hD.isOpen ht_pos x y
        _ ≤ C_poly * (if x = y then t ^ (-(d : ℝ) / α)
              else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := hpol
        _ ≤ C_poly * (c_bf * dirichletBoundaryFactor α D t x) *
              (if x = y then t ^ (-(d : ℝ) / α)
                else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
            have := mul_le_mul_of_nonneg_left h1_le (zero_le_one.trans hC_poly1)
            rw [mul_one] at this
            exact mul_le_mul_of_nonneg_right this hpol_nn
        _ = (C_poly * c_bf) * dirichletBoundaryFactor α D t x *
              (if x = y then t ^ (-(d : ℝ) / α)
                else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by ring
        _ ≤ c₁ * dirichletBoundaryFactor α D t x *
              (if x = y then t ^ (-(d : ℝ) / α)
                else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpoly_le (dirichletBoundaryFactor_nonneg _ _ _ _)) hpol_nn
  · push Not at hfar_bdry
    -- Case 2: `‖x - y‖ ≤ 12 * K_rad * h` (near-diagonal: Chapman-Kolmogorov at `t/2 + t/2`).
    by_cases hnear : ‖x - y‖ ≤ 12 * K_rad * h
    · have ht2_pos : 0 < t / 2 := half_pos ht_pos
      have ht2_mem : t / 2 ∈ Ioc 0 T := ⟨ht2_pos, (half_le_self ht_pos.le).trans ht_le⟩
      have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
      have hdiag : pD D t x y ≤
          C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) *
            dirichletBoundaryFactor α D t x * t ^ (-(d : ℝ) / α) := by
        have hck := hpD.chapmanKolmogorov ht2_pos ht2_pos x y
        rw [add_halves] at hck
        have h2pow : (t / 2) ^ (-(d : ℝ) / α) = (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
          rw [neg_div]; exact div_rpow_neg ht_pos.le two_pos
        have hpt : ∀ z ∈ D, pD D (t / 2) x z * pD D (t / 2) z y ≤
            (C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) * pD D (t / 2) x z := by
          intro z _
          have hle : pD D (t / 2) z y ≤ C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
            calc pD D (t / 2) z y ≤ p (t / 2) z y :=
                  hsys.killedFamily.le_ambient hD.isOpen ht2_pos z y
              _ ≤ C_poly * (t / 2) ^ (-(d : ℝ) / α) := (hpoly_T (t / 2) ht2_mem z y).1
              _ = C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by rw [h2pow]; ring
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hle (hpD.nonneg ht2_pos x z)
        have hint_lhs : IntegrableOn (fun z ↦ pD D (t / 2) x z * pD D (t / 2) z y) D volume :=
          hpD.integrableOn_mul ht2_pos ht2_pos x y
        have hint_rhs : IntegrableOn
            (fun z ↦ (C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) * pD D (t / 2) x z)
            D volume := (hpD.integrableOn ht2_pos x).const_mul _
        have hmono : pD D t x y ≤ (C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) *
            survivalProb (pD D) D (t / 2) x volume := by
          rw [hck, survivalProb_apply, ← integral_const_mul]
          exact setIntegral_mono_on hint_lhs hint_rhs hD.isOpen.measurableSet hpt
        have hsurv : survivalProb (pD D) D (t / 2) x volume ≤
            C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x := by
          calc survivalProb (pD D) D (t / 2) x volume
              ≤ C_surv * dirichletBoundaryFactor α D (t / 2) x :=
                hsurv_T hD hDc (t / 2) ht2_mem x hxD
            _ ≤ C_surv * ((2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x) :=
                mul_le_mul_of_nonneg_left (dirichletBoundaryFactor_half_le hα D ht_pos x)
                  (zero_le_one.trans hC_surv1)
            _ = C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x := by ring
        calc pD D t x y
            ≤ (C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) *
                (C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x) :=
              hmono.trans (mul_le_mul_of_nonneg_left hsurv
                (by have := zero_le_one.trans hC_poly1; positivity))
          _ = C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) *
                dirichletBoundaryFactor α D t x * t ^ (-(d : ℝ) / α) := by ring
      have hR_le_scale : ‖x - y‖ ≤ M_R * t ^ α⁻¹ := by
        have h1 : 12 * K_rad * h ≤ 12 * K_rad * (c_t * t) ^ α⁻¹ :=
          mul_le_mul_of_nonneg_left hh_hi (by have := zero_le_one.trans hK_rad1; positivity)
        rw [Real.mul_rpow hc_t_pos.le ht_pos.le, ← mul_assoc] at h1
        exact hnear.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) htα_pos.le))
      have hMR_pow_ge1 : 1 ≤ M_R ^ ((d : ℝ) + α) :=
        Real.one_le_rpow hMR_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hexp1_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hC2_le : C_case2 ≤ c₁ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hdiag_le_prof : t ^ (-(d : ℝ) / α) ≤
          M_R ^ ((d : ℝ) + α) * Real.exp 1 *
            stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) := by
        by_cases hxy : x = y
        · subst hxy
          rw [sub_self, norm_zero, zero_div, stableLikeSmallTimeProfile_zero_right ht_pos hT]
          exact le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _)
            (one_le_mul_of_one_le_of_one_le hMR_pow_ge1 hexp1_ge1)
        · have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hr₃_pos : 0 < ‖x - y‖ / 3 := by positivity
          have hr₃_lt1 : ‖x - y‖ / 3 < 1 := by
            have : 12 * K_rad * h ≤ 2 :=
              (mul_le_mul_of_nonneg_left hh_le_h₁
                (by have := zero_le_one.trans hK_rad1; positivity)).trans h12K_h₁
            linarith
          have hr₃_le_scale : ‖x - y‖ / 3 ≤ M_R * t ^ α⁻¹ :=
            (div_le_self hR_pos.le (by norm_num)).trans hR_le_scale
          have hpow_lo : M_R ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) ≤
              t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α) := by
            rw [← mul_rpow_neg_dim_sub_alpha_scale hα hMR_pos ht_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr₃_pos hr₃_le_scale
                (by linarith [Nat.cast_nonneg (α := ℝ) d])) ht_pos.le
          have hdiag_tr : t ^ (-(d : ℝ) / α) ≤
              M_R ^ ((d : ℝ) + α) * (t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α)) := by
            calc t ^ (-(d : ℝ) / α)
                = M_R ^ ((d : ℝ) + α) * (M_R ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α)) := by
                  rw [← mul_assoc, ← Real.rpow_add hMR_pos]
                  have : (d : ℝ) + α + (-(d : ℝ) - α) = 0 := by ring
                  rw [this, Real.rpow_zero, one_mul]
              _ ≤ M_R ^ ((d : ℝ) + α) * (t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α)) :=
                  mul_le_mul_of_nonneg_left hpow_lo (Real.rpow_nonneg hMR_pos.le _)
          by_cases hβ1 : β ≤ 1
          · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht_pos hT hr₃_pos,
              mul_min_of_nonneg _ _ (by positivity)]
            refine le_min
              (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _)
                (one_le_mul_of_one_le_of_one_le hMR_pow_ge1 hexp1_ge1)) ?_
            have hrp1 : (‖x - y‖ / 3) ^ β.toReal ≤ 1 :=
              Real.rpow_le_one hr₃_pos.le hr₃_lt1.le (ENNReal.toReal_nonneg (a := β))
            have hexp_ge : Real.exp (-1) ≤ Real.exp (-γ⁻¹ * (‖x - y‖ / 3) ^ β.toReal) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : γ⁻¹ * (‖x - y‖ / 3) ^ β.toReal ≤ 1 := by
                calc γ⁻¹ * (‖x - y‖ / 3) ^ β.toReal ≤ 1 * 1 :=
                      mul_le_mul (inv_le_one_of_one_le₀ hγ1) hrp1
                        (Real.rpow_nonneg hr₃_pos.le _) zero_le_one
                  _ = 1 := one_mul 1
              linarith
            calc t ^ (-(d : ℝ) / α)
                = Real.exp 1 * Real.exp (-1) * t ^ (-(d : ℝ) / α) := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
              _ ≤ Real.exp 1 * Real.exp (-γ⁻¹ * (‖x - y‖ / 3) ^ β.toReal) *
                    (M_R ^ ((d : ℝ) + α) * (t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le) hdiag_tr
                    (Real.rpow_nonneg ht_pos.le _) (by positivity)
              _ = M_R ^ ((d : ℝ) + α) * Real.exp 1 *
                    (t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α) *
                      Real.exp (-γ⁻¹ * (‖x - y‖ / 3) ^ β.toReal)) := by ring
          · push Not at hβ1
            rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hr₃_pos hr₃_lt1,
              mul_min_of_nonneg _ _ (by positivity)]
            refine le_min
              (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _)
                (one_le_mul_of_one_le_of_one_le hMR_pow_ge1 hexp1_ge1)) ?_
            calc t ^ (-(d : ℝ) / α)
                ≤ M_R ^ ((d : ℝ) + α) * (t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α)) := hdiag_tr
              _ ≤ M_R ^ ((d : ℝ) + α) * Real.exp 1 * (t * (‖x - y‖ / 3) ^ (-(d : ℝ) - α)) :=
                  mul_le_mul_of_nonneg_right
                    (le_mul_of_one_le_right (Real.rpow_nonneg hMR_pos.le _) hexp1_ge1)
                    (mul_nonneg ht_pos.le (Real.rpow_nonneg hr₃_pos.le _))
      have hdiag_le_poly : t ^ (-(d : ℝ) / α) ≤ M_R ^ ((d : ℝ) + α) * Real.exp 1 *
          (if x = y then t ^ (-(d : ℝ) / α)
            else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
        split_ifs with hxy
        · exact le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _)
            (one_le_mul_of_one_le_of_one_le hMR_pow_ge1 hexp1_ge1)
        · have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hpow_lo : M_R ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α) ≤
              t * ‖x - y‖ ^ (-(d : ℝ) - α) := by
            rw [← mul_rpow_neg_dim_sub_alpha_scale hα hMR_pos ht_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hR_pos hR_le_scale
                (by linarith [Nat.cast_nonneg (α := ℝ) d])) ht_pos.le
          rw [mul_min_of_nonneg _ _ (by positivity)]
          refine le_min (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _)
            (one_le_mul_of_one_le_of_one_le hMR_pow_ge1 hexp1_ge1)) ?_
          calc t ^ (-(d : ℝ) / α)
              = M_R ^ ((d : ℝ) + α) * (M_R ^ (-(d : ℝ) - α) * t ^ (-(d : ℝ) / α)) := by
                rw [← mul_assoc, ← Real.rpow_add hMR_pos]
                have : (d : ℝ) + α + (-(d : ℝ) - α) = 0 := by ring
                rw [this, Real.rpow_zero, one_mul]
            _ ≤ M_R ^ ((d : ℝ) + α) * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
                mul_le_mul_of_nonneg_left hpow_lo (Real.rpow_nonneg hMR_pos.le _)
            _ ≤ M_R ^ ((d : ℝ) + α) * Real.exp 1 * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
                mul_le_mul_of_nonneg_right
                  (le_mul_of_one_le_right (Real.rpow_nonneg hMR_pos.le _) hexp1_ge1)
                  (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _))
      have hpre_nn : 0 ≤ C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) *
          dirichletBoundaryFactor α D t x :=
        mul_nonneg
          (by have := zero_le_one.trans hC_poly1; have := zero_le_one.trans hC_surv1; positivity)
          (dirichletBoundaryFactor_nonneg _ _ _ _)
      constructor
      · calc pD D t x y
            ≤ C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) *
                dirichletBoundaryFactor α D t x *
                (M_R ^ ((d : ℝ) + α) * Real.exp 1 *
                  stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3)) :=
              hdiag.trans (mul_le_mul_of_nonneg_left hdiag_le_prof hpre_nn)
          _ = C_case2 * dirichletBoundaryFactor α D t x *
                stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) := by
              dsimp only [C_case2]; ring
          _ ≤ c₁ * dirichletBoundaryFactor α D t x *
                stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC2_le (dirichletBoundaryFactor_nonneg _ _ _ _))
                (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
      · have hpol_nn : 0 ≤ if x = y then t ^ (-(d : ℝ) / α)
            else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
          split_ifs
          · exact Real.rpow_nonneg ht_pos.le _
          · exact le_min (Real.rpow_nonneg ht_pos.le _)
              (mul_nonneg ht_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
        calc pD D t x y
            ≤ C_poly * (2 : ℝ) ^ ((d : ℝ) / α) * C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) *
                dirichletBoundaryFactor α D t x *
                (M_R ^ ((d : ℝ) + α) * Real.exp 1 *
                  (if x = y then t ^ (-(d : ℝ) / α)
                    else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)))) :=
              hdiag.trans (mul_le_mul_of_nonneg_left hdiag_le_poly hpre_nn)
          _ = C_case2 * dirichletBoundaryFactor α D t x *
                (if x = y then t ^ (-(d : ℝ) / α)
                  else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
              dsimp only [C_case2]; ring
          _ ≤ c₁ * dirichletBoundaryFactor α D t x *
                (if x = y then t ^ (-(d : ℝ) / α)
                  else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC2_le (dirichletBoundaryFactor_nonneg _ _ _ _)) hpol_nn
    · -- Case 3: `boundaryDist D x < h / 2` and `12 * K_rad * h < ‖x - y‖`.
      push Not at hnear
      obtain ⟨W, w, hW_inward, hW_sub, hW_bdd, hxW, hW_ball, hw_dom, hw_cont, hw_nn, hw_DW,
        hw_x, hw_super⟩ :=
        hbar_all hD hDc ⟨hh_pos, hh_le_h₁.trans hh₁_le_h₀⟩ hxD hfar_bdry
      have hws1 : ∀ r ∈ Ioc 0 T, ∀ u v : EuclideanSpace ℝ (Fin d),
          p r u v ≤ c_ws * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T r ‖u - v‖ := by
        intro r hr u v
        simpa only [div_one] using hws_k le_rfl r hr u v
      obtain ⟨hA3, hB3⟩ := oneSided_far_barrier_step hsys hψ hκ hT hγ1 hγ_inv_le hC₂1 hC₂_inv_le
        hc_ws1 hC_poly1 hK_rad1 hC_bar1 hc_t_pos hm_h_pos hws1
        (fun r hr u v huv ↦ (hpoly_T r hr u v).2 huv) hD.hasLocalInwardTranslation hDc
        hW_inward hW_sub hW_bdd ht hh_pos hh_lo hh_hi hxW hyD hfar_bdry hW_ball hnear
        hw_dom hw_cont hw_nn hw_DW hw_x hw_super
      have hCA3_le : C_A3 ≤ c₁ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hCB3_le : C_B3 ≤ c₁ := (le_max_left _ _).trans hCA3_le
      have hne : x ≠ y := fun hxy ↦ by
        rw [hxy, sub_self, norm_zero] at hnear
        have : 0 < 12 * K_rad * h := by have := zero_lt_one.trans_le hK_rad1; positivity
        linarith
      constructor
      · exact hA3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCA3_le (dirichletBoundaryFactor_nonneg _ _ _ _))
          (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _))
      · simp only [hne, ↓reduceIte]
        exact hB3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCB3_le (dirichletBoundaryFactor_nonneg _ _ _ _))
          (le_min (Real.rpow_nonneg ht_pos.le _)
            (mul_nonneg ht_pos.le (Real.rpow_nonneg (norm_nonneg _) _))))

end OneSidedUpper

section TwoSidedUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Half-time one-sided kernel bound for points separated by at least `R / 2`. -/
private lemma halfTime_separated_bound {D : Set (EuclideanSpace ℝ (Fin d))}
    {C₂ γ T c₁ t R : ℝ} (hα : 0 < α) (hC₂1 : 1 ≤ C₂) (hγ1 : 1 ≤ γ) (hc₁ : 1 ≤ c₁)
    (ht : t ∈ Ioc 0 T) (hR_pos : 0 < R)
    {u z : EuclideanSpace ℝ (Fin d)} (hsep : R / 2 ≤ ‖u - z‖)
    (hA : pD D (t / 2) u z ≤ c₁ * dirichletBoundaryFactor α D (t / 2) u *
      stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T (t / 2) (‖u - z‖ / 3))
    (hB : pD D (t / 2) u z ≤ c₁ * dirichletBoundaryFactor α D (t / 2) u *
      (if u = z then (t / 2) ^ (-(d : ℝ) / α)
        else min ((t / 2) ^ (-(d : ℝ) / α)) ((t / 2) * ‖u - z‖ ^ (-(d : ℝ) - α)))) :
    pD D (t / 2) u z ≤
      c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
        dirichletBoundaryFactor α D t u *
        stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (R / 6) := by
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have hT : 0 < T := ht_pos.trans_le ht_le
  have ht2_pos : 0 < t / 2 := half_pos ht_pos
  have hbf := dirichletBoundaryFactor_half_le hα D ht_pos u
  have hdist_pos : 0 < ‖u - z‖ := (half_pos hR_pos).trans_le hsep
  have hR6_pos : 0 < R / 6 := by positivity
  by_cases hcase : β ≤ 1 ∨ 1 ≤ R / 6
  · have hdiv_pos : 0 < ‖u - z‖ / 3 := by positivity
    set k : ℝ := (‖u - z‖ / 3) / (R / 6)
    have hk_ge1 : 1 ≤ k := (one_le_div hR6_pos).mpr (by linarith)
    have hmid : β ≤ 1 ∨ ‖u - z‖ / 3 < 1 ∨ k ≤ ‖u - z‖ / 3 := by
      rcases hcase with hβ1 | hR6_1
      · exact Or.inl hβ1
      · exact Or.inr (Or.inr (div_le_self hdiv_pos.le hR6_1))
    have hscale := stableLikeSmallTimeProfile_le_div_of_one_le β d hα
      (inv_nonneg.mpr (zero_le_one.trans hC₂1)) (inv_nonneg.mpr (zero_le_one.trans hγ1))
      ht2_pos ((half_le_self ht_pos.le).trans ht_le) hdiv_pos hk_ge1 hmid
    dsimp only [k] at hscale
    rw [show ‖u - z‖ / 3 / (‖u - z‖ / 3 / (R / 6)) = R / 6 by
      field_simp [hdiv_pos.ne', hR6_pos.ne']] at hscale
    have htime := stableLikeSmallTimeProfile_le_of_time_le β d hα
      (a := C₂⁻¹) (b := γ⁻¹) (inv_nonneg.mpr (zero_le_one.trans hC₂1))
      ht2_pos (half_le_self ht_pos.le) ht_le hR6_pos.le
    rw [show t / (t / 2) = 2 by field_simp [ht_pos.ne']] at htime
    calc pD D (t / 2) u z
        ≤ c₁ * ((2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t u) *
            ((2 : ℝ) ^ ((d : ℝ) / α) *
              stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (R / 6)) :=
          hA.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbf (zero_le_one.trans hc₁))
            (hscale.trans htime) (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _)
            (mul_nonneg (zero_le_one.trans hc₁)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (dirichletBoundaryFactor_nonneg _ _ _ _))))
      _ = c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
            dirichletBoundaryFactor α D t u *
            stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (R / 6) := by ring
  · push Not at hcase
    have hβ1 : 1 < β := hcase.1
    have hR6_lt1 : R / 6 < 1 := hcase.2
    have hne : u ≠ z := fun h ↦ by rw [h, sub_self, norm_zero] at hdist_pos; linarith
    simp only [hne, ↓reduceIte] at hB
    rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hR6_pos hR6_lt1]
    have h2pow : (t / 2) ^ (-(d : ℝ) / α) = (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
      rw [neg_div]; exact div_rpow_neg ht_pos.le two_pos
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / α) :=
      Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg d) hα.le)
    have hmin_le : min ((t / 2) ^ (-(d : ℝ) / α)) ((t / 2) * ‖u - z‖ ^ (-(d : ℝ) - α)) ≤
        (2 : ℝ) ^ ((d : ℝ) / α) * min (t ^ (-(d : ℝ) / α)) (t * (R / 6) ^ (-(d : ℝ) - α)) := by
      rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg (by norm_num) _), ← h2pow]
      refine min_le_min le_rfl ?_
      have hrp : ‖u - z‖ ^ (-(d : ℝ) - α) ≤ (R / 6) ^ (-(d : ℝ) - α) :=
        Real.rpow_le_rpow_of_nonpos hR6_pos (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have h1 : (t / 2) * ‖u - z‖ ^ (-(d : ℝ) - α) ≤ t * (R / 6) ^ (-(d : ℝ) - α) :=
        mul_le_mul (half_le_self ht_pos.le) hrp (Real.rpow_nonneg hdist_pos.le _) ht_pos.le
      exact h1.trans (le_mul_of_one_le_left
        (mul_nonneg ht_pos.le (Real.rpow_nonneg hR6_pos.le _)) h2ge1)
    calc pD D (t / 2) u z
        ≤ c₁ * ((2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t u) *
            ((2 : ℝ) ^ ((d : ℝ) / α) *
              min (t ^ (-(d : ℝ) / α)) (t * (R / 6) ^ (-(d : ℝ) - α))) :=
          hB.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbf (zero_le_one.trans hc₁))
            hmin_le
            (le_min (Real.rpow_nonneg ht2_pos.le _)
              (mul_nonneg ht2_pos.le (Real.rpow_nonneg hdist_pos.le _)))
            (mul_nonneg (zero_le_one.trans hc₁)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (dirichletBoundaryFactor_nonneg _ _ _ _))))
      _ = c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
            dirichletBoundaryFactor α D t u *
            min (t ^ (-(d : ℝ) / α)) (t * (R / 6) ^ (-(d : ℝ) - α)) := by ring

/-- **Two-Sided Small-Time Boundary Dirichlet Heat-Kernel Upper Bound** (Clause 1a of
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds`): for every Euclidean symmetric pure-jump
Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD`, there exists a global comparison
rate $\gamma \ge 1$ such that for every $C^{1,\eta}$ parameter tuple $(\eta, r_0, \Lambda_0, T)$
($\alpha / 2 < \eta \le 1$), there exist $C_2 \ge 1$ and $c \ge 1$ with
$$p_D(t, x, y) \le c\,\mathrm{bf}(t, x)\,\mathrm{bf}(t, y)\,
\Psi^1_{C_2^{-1}, \gamma^{-1}, T}(t, \|x - y\| / 6)$$
uniformly over all $C^{1,\eta}$ open sets $D \subseteq \mathbb{R}^d$ with $D^c \neq \emptyset$,
$t \in (0, T]$, and $x, y \in D$. -/
theorem exists_c1Holder_smallTime_upper (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ 1, ∀ {η r₀ Λ₀ T : ℝ}, α / 2 < η → η ≤ 1 → 0 < r₀ → 0 < Λ₀ → 0 < T →
      ∃ C₂ ≥ 1, ∃ c ≥ 1, ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          pD D t x y ≤ c * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / 6) := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨γ, hγ1, hone_all⟩ := exists_c1Holder_oneSided_upper hd hsys
  refine ⟨γ, hγ1, fun {η r₀ Λ₀ T} hη_lo hη_hi hr₀ hΛ₀ hT ↦ ?_⟩
  obtain ⟨C₂, hC₂1, c₁, hc₁, hone⟩ := hone_all hη_lo hη_hi hr₀ hΛ₀ hT
  obtain ⟨C_surv, hC_surv1, hsurv⟩ :=
    exists_c1Holder_survivalProb_upper hd hsys hη_lo hη_hi hr₀ hΛ₀ hT
  set c : ℝ := 4 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α)
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / α) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg d) hα.le)
  have hc_ge1 : 1 ≤ c := by
    have h1 : 1 ≤ c₁ * C_surv := one_le_mul_of_one_le_of_one_le hc₁ hC_surv1
    have h2 : 1 ≤ c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) :=
      one_le_mul_of_one_le_of_one_le h1 h2pow_ge1
    dsimp only [c]; linarith
  have hsqrt_sq : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨C₂, hC₂1, c, hc_ge1, fun {D} hD hDc t ht x hxD y hyD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have ht2_pos : 0 < t / 2 := half_pos ht_pos
  have ht2_mem : t / 2 ∈ Ioc 0 T := ⟨ht2_pos, (half_le_self ht_pos.le).trans ht_le⟩
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  have hck := hpD.chapmanKolmogorov ht2_pos ht2_pos x y
  rw [add_halves] at hck
  have hsurv_bd : ∀ u ∈ D, survivalProb (pD D) D (t / 2) u volume ≤
      C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t u := by
    intro u hu
    calc survivalProb (pD D) D (t / 2) u volume
        ≤ C_surv * dirichletBoundaryFactor α D (t / 2) u :=
          hsurv hD hDc (t / 2) ht2_mem u hu
      _ ≤ C_surv * ((2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t u) :=
          mul_le_mul_of_nonneg_left (dirichletBoundaryFactor_half_le hα D ht_pos u)
            (zero_le_one.trans hC_surv1)
      _ = C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t u := by ring
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero, zero_div, stableLikeSmallTimeProfile_zero_right ht_pos hT]
    have h2pow : (t / 2) ^ (-(d : ℝ) / α) = (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
      rw [neg_div]; exact div_rpow_neg ht_pos.le two_pos
    set M_diag : ℝ := c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
      dirichletBoundaryFactor α D t x * t ^ (-(d : ℝ) / α)
    have hM_nn : 0 ≤ M_diag :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hc₁)
        (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
        (dirichletBoundaryFactor_nonneg _ _ _ _)) (Real.rpow_nonneg ht_pos.le _)
    have hpt : ∀ z ∈ D, pD D (t / 2) x z * pD D (t / 2) z x ≤ M_diag * pD D (t / 2) x z := by
      intro z hz
      have hB := (hone hD hDc (t / 2) ht2_mem x hxD z hz).2
      have hle_diag : pD D (t / 2) x z ≤ M_diag := by
        have hif : (if x = z then (t / 2) ^ (-(d : ℝ) / α)
            else min ((t / 2) ^ (-(d : ℝ) / α)) ((t / 2) * ‖x - z‖ ^ (-(d : ℝ) - α))) ≤
            (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
          rw [← h2pow]
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        have hif_nn : 0 ≤ if x = z then (t / 2) ^ (-(d : ℝ) / α)
            else min ((t / 2) ^ (-(d : ℝ) / α)) ((t / 2) * ‖x - z‖ ^ (-(d : ℝ) - α)) := by
          split_ifs
          · exact Real.rpow_nonneg ht2_pos.le _
          · exact le_min (Real.rpow_nonneg ht2_pos.le _)
              (mul_nonneg ht2_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
        calc pD D (t / 2) x z
            ≤ c₁ * ((2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x) *
                ((2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) :=
              hB.trans (mul_le_mul
                (mul_le_mul_of_nonneg_left (dirichletBoundaryFactor_half_le hα D ht_pos x)
                  (zero_le_one.trans hc₁))
                hif hif_nn
                (mul_nonneg (zero_le_one.trans hc₁)
                  (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                    (dirichletBoundaryFactor_nonneg _ _ _ _))))
          _ = M_diag := by dsimp only [M_diag]; ring
      rw [hpD.symm ht2_pos z x, mul_comm]
      exact mul_le_mul_of_nonneg_right hle_diag (hpD.nonneg ht2_pos x z)
    have hmono : pD D t x x ≤ M_diag * survivalProb (pD D) D (t / 2) x volume := by
      rw [hck, survivalProb_apply, ← integral_const_mul]
      exact setIntegral_mono_on (hpD.integrableOn_mul ht2_pos ht2_pos x x)
        ((hpD.integrableOn ht2_pos x).const_mul M_diag) hD.isOpen.measurableSet hpt
    calc pD D t x x
        ≤ M_diag * (C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x) :=
          hmono.trans (mul_le_mul_of_nonneg_left (hsurv_bd x hxD) hM_nn)
      _ = (2 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α)) * dirichletBoundaryFactor α D t x *
            dirichletBoundaryFactor α D t x * t ^ (-(d : ℝ) / α) := by
          dsimp only [M_diag]
          calc c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
                  dirichletBoundaryFactor α D t x * t ^ (-(d : ℝ) / α) *
                  (C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x)
              = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * c₁ * C_surv *
                  (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
                  dirichletBoundaryFactor α D t x * t ^ (-(d : ℝ) / α) := by ring
            _ = _ := by rw [hsqrt_sq]
      _ ≤ c * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t x *
            t ^ (-(d : ℝ) / α) := by
          have hle : 2 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) ≤ c := by
            dsimp only [c]
            have : 0 ≤ c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) := by
              have := zero_le_one.trans hc₁; have := zero_le_one.trans hC_surv1; positivity
            linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle (dirichletBoundaryFactor_nonneg _ _ _ _))
              (dirichletBoundaryFactor_nonneg _ _ _ _))
            (Real.rpow_nonneg ht_pos.le _)
  · -- Off-diagonal `x ≠ y`: split `D` into `D ∩ B(y, R/2)` and `D \ B(y, R/2)`.
    set R : ℝ := ‖x - y‖
    have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y (R / 2)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hint_D : IntegrableOn (fun z ↦ pD D (t / 2) x z * pD D (t / 2) z y) D volume :=
      hpD.integrableOn_mul ht2_pos ht2_pos x y
    have hdisj_DB : Disjoint (D ∩ B) (D \ B) :=
      disjoint_sdiff_self_right.mono_left inter_subset_right
    have hsplit : pD D t x y =
        (∫ z in D ∩ B, pD D (t / 2) x z * pD D (t / 2) z y) +
          ∫ z in D \ B, pD D (t / 2) x z * pD D (t / 2) z y := by
      rw [hck, ← setIntegral_union hdisj_DB (hD.isOpen.measurableSet.diff hB_meas)
        (hint_D.mono_set inter_subset_left) (hint_D.mono_set sdiff_subset),
        inter_union_sdiff]
    set P : ℝ := stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (R / 6)
    have hP_nn : 0 ≤ P := stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _
    set M_x : ℝ := c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
      dirichletBoundaryFactor α D t x * P
    set M_y : ℝ := c₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / α) *
      dirichletBoundaryFactor α D t y * P
    have hMx_nn : 0 ≤ M_x :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hc₁)
        (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
        (dirichletBoundaryFactor_nonneg _ _ _ _)) hP_nn
    have hMy_nn : 0 ≤ M_y :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hc₁)
        (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
        (dirichletBoundaryFactor_nonneg _ _ _ _)) hP_nn
    -- Part 1: integral over `D ∩ B`, where `‖x - z‖ ≥ R / 2`.
    have hI1 : ∫ z in D ∩ B, pD D (t / 2) x z * pD D (t / 2) z y ≤
        M_x * survivalProb (pD D) D (t / 2) y volume := by
      have h1 : ∫ z in D ∩ B, pD D (t / 2) x z * pD D (t / 2) z y ≤
          ∫ z in D ∩ B, M_x * pD D (t / 2) y z := by
        refine setIntegral_mono_on (hint_D.mono_set inter_subset_left)
          (((hpD.integrableOn ht2_pos y).mono_set inter_subset_left).const_mul M_x)
          (hD.isOpen.measurableSet.inter hB_meas) fun z hz ↦ ?_
        have hzy : ‖z - y‖ < R / 2 := by
          simpa only [B, Metric.mem_ball, dist_eq_norm] using hz.2
        have hsep : R / 2 ≤ ‖x - z‖ := by
          have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
          dsimp only [R] at hzy ⊢; linarith
        have hbd := halfTime_separated_bound hα hC₂1 hγ1 hc₁ ht hR_pos hsep
          (hone hD hDc (t / 2) ht2_mem x hxD z hz.1).1
          (hone hD hDc (t / 2) ht2_mem x hxD z hz.1).2
        rw [hpD.symm ht2_pos z y]
        exact mul_le_mul_of_nonneg_right hbd (hpD.nonneg ht2_pos y z)
      calc ∫ z in D ∩ B, pD D (t / 2) x z * pD D (t / 2) z y
          ≤ M_x * ∫ z in D ∩ B, pD D (t / 2) y z := by rwa [integral_const_mul] at h1
        _ ≤ M_x * survivalProb (pD D) D (t / 2) y volume := by
            rw [survivalProb_apply]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (hpD.integrableOn ht2_pos y)
                (Eventually.of_forall fun z ↦ hpD.nonneg ht2_pos y z)
                (Eventually.of_forall inter_subset_left)) hMx_nn
    -- Part 2: integral over `D \ B`, where `‖y - z‖ ≥ R / 2`.
    have hI2 : ∫ z in D \ B, pD D (t / 2) x z * pD D (t / 2) z y ≤
        M_y * survivalProb (pD D) D (t / 2) x volume := by
      have h2 : ∫ z in D \ B, pD D (t / 2) x z * pD D (t / 2) z y ≤
          ∫ z in D \ B, M_y * pD D (t / 2) x z := by
        refine setIntegral_mono_on (hint_D.mono_set sdiff_subset)
          (((hpD.integrableOn ht2_pos x).mono_set sdiff_subset).const_mul M_y)
          (hD.isOpen.measurableSet.diff hB_meas) fun z hz ↦ ?_
        have hsep : R / 2 ≤ ‖y - z‖ := by
          have hnot : ¬ dist z y < R / 2 := by simpa only [B, Metric.mem_ball] using hz.2
          rw [dist_comm, dist_eq_norm] at hnot
          exact not_lt.mp hnot
        have hbd := halfTime_separated_bound hα hC₂1 hγ1 hc₁ ht hR_pos hsep
          (hone hD hDc (t / 2) ht2_mem y hyD z hz.1).1
          (hone hD hDc (t / 2) ht2_mem y hyD z hz.1).2
        rw [hpD.symm ht2_pos z y, mul_comm]
        exact mul_le_mul_of_nonneg_right hbd (hpD.nonneg ht2_pos x z)
      calc ∫ z in D \ B, pD D (t / 2) x z * pD D (t / 2) z y
          ≤ M_y * ∫ z in D \ B, pD D (t / 2) x z := by rwa [integral_const_mul] at h2
        _ ≤ M_y * survivalProb (pD D) D (t / 2) x volume := by
            rw [survivalProb_apply]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (hpD.integrableOn ht2_pos x)
                (Eventually.of_forall fun z ↦ hpD.nonneg ht2_pos x z)
                (Eventually.of_forall sdiff_subset)) hMy_nn
    have hI1_bd : M_x * survivalProb (pD D) D (t / 2) y volume ≤
        2 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
          dirichletBoundaryFactor α D t y * P := by
      calc M_x * survivalProb (pD D) D (t / 2) y volume
          ≤ M_x * (C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t y) :=
            mul_le_mul_of_nonneg_left (hsurv_bd y hyD) hMx_nn
        _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * c₁ * C_surv *
              (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
              dirichletBoundaryFactor α D t y * P := by dsimp only [M_x]; ring
        _ = _ := by rw [hsqrt_sq]
    have hI2_bd : M_y * survivalProb (pD D) D (t / 2) x volume ≤
        2 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
          dirichletBoundaryFactor α D t y * P := by
      calc M_y * survivalProb (pD D) D (t / 2) x volume
          ≤ M_y * (C_surv * (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D t x) :=
            mul_le_mul_of_nonneg_left (hsurv_bd x hxD) hMy_nn
        _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * c₁ * C_surv *
              (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
              dirichletBoundaryFactor α D t y * P := by dsimp only [M_y]; ring
        _ = _ := by rw [hsqrt_sq]
    rw [hsplit]
    calc (∫ z in D ∩ B, pD D (t / 2) x z * pD D (t / 2) z y) +
          ∫ z in D \ B, pD D (t / 2) x z * pD D (t / 2) z y
        ≤ 2 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
            dirichletBoundaryFactor α D t y * P +
          2 * c₁ * C_surv * (2 : ℝ) ^ ((d : ℝ) / α) * dirichletBoundaryFactor α D t x *
            dirichletBoundaryFactor α D t y * P :=
          add_le_add (hI1.trans hI1_bd) (hI2.trans hI2_bd)
      _ = c * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * P := by
          dsimp only [c]; ring

end TwoSidedUpper

end ProbabilityTheory
