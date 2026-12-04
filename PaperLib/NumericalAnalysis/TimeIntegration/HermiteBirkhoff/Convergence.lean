module

public import PaperLib.NumericalAnalysis.TimeIntegration.HermiteBirkhoff.Scheme
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# HBPC Local Accuracy, Lipschitz Stability, and Global Convergence

Error propagation and order-amplification theory for two-derivative Hermite–Birkhoff
predictor–corrector (HBPC) methods in real Banach spaces:

1. **Predictor and limiting accuracy**: `norm_hbpcPredictor_sub_exact_le` ($O(|\Delta t|^5)$) and
   `norm_limitingHBRK_sub_exact_le` ($O(|\Delta t|^{q+1})$ for quadrature order $q \ge 1$).
2. **Corrector order amplification**: `norm_hbpcCorrectorStep_sub_limiting_le` ($O(|\Delta t|)$ gain
   per sweep) and `norm_resolvedStep_local_error_le`
   (local error $O(|\Delta t|^{\min(4 + k, q) + 1})$).
3. **Discrete Lipschitz stability and global convergence**: `norm_resolvedPredictor_sub_le`,
   `norm_resolvedCorrectorStep_sub_le`, `norm_resolvedCorrectorIter_sub_le`,
   `norm_resolvedStep_sub_le` ($1 + \Lambda|\Delta t|$),
   `norm_hbpc_global_error_flowOfLipschitz_le`, and
   `exists_hbpc_global_error_flowOfLipschitz_le` ($O(\Delta t^{\min(4 + k, q)})$), together with
   canonical two-stage Hermite tableau and concrete ODE examples.

## Main declarations

* `HermiteBirkhoff.norm_hbpcPredictor_sub_exact_le`,
  `HermiteBirkhoff.norm_limitingHBRK_sub_exact_le`,
  `HermiteBirkhoff.norm_hbpcCorrectorStep_sub_limiting_le`,
  `HermiteBirkhoff.norm_resolvedStep_local_error_le`.
* `HermiteBirkhoff.norm_resolvedPredictor_sub_le`,
  `HermiteBirkhoff.norm_resolvedCorrectorStep_sub_le`,
  `HermiteBirkhoff.norm_resolvedCorrectorIter_sub_le`,
  `HermiteBirkhoff.norm_resolvedStep_sub_le`,
  `HermiteBirkhoff.norm_hbpc_global_error_flowOfLipschitz_le`,
  `HermiteBirkhoff.exists_hbpc_global_error_flowOfLipschitz_le`.
* `HermiteBirkhoff.hermiteTwoStageTableau`,
  `HermiteBirkhoff.witness_hermiteTwoStageTableau_order_four`,
  `HermiteBirkhoff.witness_not_hermiteTwoStageTableau_order_five`,
  `HermiteBirkhoff.witness_hermiteTwoStage_resolvedStep_exp`.
-/

public section

noncomputable section

open scoped BigOperators

namespace HermiteBirkhoff

/-! ### HBPC Local Order `min(4 + k, q) + 1`, Lipschitz Stability, and Global Convergence -/

section LocalError

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E]

private theorem norm_hbpc_local_error_le {dt : ℝ} {q k : ℕ}
    {wSeq : ℕ → Fin s → E} {wStar yStage : Fin s → E} {C₀ C_star β : ℝ}
    (hdt1 : |dt| ≤ 1) (hC₀ : 0 ≤ C₀) (hC_star : 0 ≤ C_star) (hβ : 0 ≤ β)
    (hpred : ‖wSeq 0 - yStage‖ ≤ C₀ * |dt| ^ 5)
    (hlim : ‖wStar - yStage‖ ≤ C_star * |dt| ^ (q + 1))
    (hiter : ∀ m < k, ‖wSeq (m + 1) - wStar‖ ≤ (β * |dt|) * ‖wSeq m - wStar‖) :
    ‖wSeq k - yStage‖ ≤ (C_star + β ^ k * (C₀ + C_star)) * |dt| ^ (min (4 + k) q + 1) := by
  have hdt0 : 0 ≤ |dt| := abs_nonneg dt
  have hgeom : ∀ m ≤ k, ‖wSeq m - wStar‖ ≤ (β * |dt|) ^ m * ‖wSeq 0 - wStar‖ := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      have hk_r : r < k := hm
      calc ‖wSeq (r + 1) - wStar‖ ≤ (β * |dt|) * ‖wSeq r - wStar‖ := hiter r hk_r
        _ ≤ (β * |dt|) * ((β * |dt|) ^ r * ‖wSeq 0 - wStar‖) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hm)) (mul_nonneg hβ hdt0)
        _ = (β * |dt|) ^ (r + 1) * ‖wSeq 0 - wStar‖ := by rw [pow_succ']; ring
  have h0_star : ‖wSeq 0 - wStar‖ ≤ (C₀ + C_star) * |dt| ^ (min 5 (q + 1)) := by
    have htri : ‖wSeq 0 - wStar‖ ≤ ‖wSeq 0 - yStage‖ + ‖wStar - yStage‖ := by
      have heq : wSeq 0 - wStar = (wSeq 0 - yStage) - (wStar - yStage) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have h1 : ‖wSeq 0 - yStage‖ ≤ C₀ * |dt| ^ (min 5 (q + 1)) :=
      hpred.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hdt0 hdt1 (min_le_left 5 (q + 1))) hC₀)
    have h2 : ‖wStar - yStage‖ ≤ C_star * |dt| ^ (min 5 (q + 1)) :=
      hlim.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hdt0 hdt1 (min_le_right 5 (q + 1))) hC_star)
    linarith
  have hk_star : ‖wSeq k - wStar‖ ≤ β ^ k * (C₀ + C_star) * |dt| ^ (min (4 + k) q + 1) := by
    have hexp : min (4 + k) q + 1 ≤ k + min 5 (q + 1) := by omega
    calc ‖wSeq k - wStar‖ ≤ (β * |dt|) ^ k * ‖wSeq 0 - wStar‖ := hgeom k le_rfl
      _ ≤ (β * |dt|) ^ k * ((C₀ + C_star) * |dt| ^ (min 5 (q + 1))) :=
          mul_le_mul_of_nonneg_left h0_star (pow_nonneg (mul_nonneg hβ hdt0) k)
      _ = β ^ k * (C₀ + C_star) * |dt| ^ (k + min 5 (q + 1)) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ β ^ k * (C₀ + C_star) * |dt| ^ (min (4 + k) q + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hdt0 hdt1 hexp)
            (mul_nonneg (pow_nonneg hβ k) (add_nonneg hC₀ hC_star))
  have hstar_y : ‖wStar - yStage‖ ≤ C_star * |dt| ^ (min (4 + k) q + 1) :=
    hlim.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hdt0 hdt1 (by omega)) hC_star)
  have htri : ‖wSeq k - yStage‖ ≤ ‖wSeq k - wStar‖ + ‖wStar - yStage‖ := by
    have heq : wSeq k - yStage = (wSeq k - wStar) + (wStar - yStage) := by abel
    rw [heq]
    exact norm_add_le _ _
  linarith

end LocalError

section Convergence

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_predStep_diff_le {α₁ α₂ dt L₁ L₂ : ℝ} {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖) (x y : E) :
    ‖(x + (α₁ * dt) • R₁ x + (α₂ * dt ^ 2 / 2) • R₂ x) -
        (y + (α₁ * dt) • R₁ y + (α₂ * dt ^ 2 / 2) • R₂ y)‖ ≤
      (1 + (|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂)) * ‖x - y‖ := by
  have hsub : (x + (α₁ * dt) • R₁ x + (α₂ * dt ^ 2 / 2) • R₂ x) -
      (y + (α₁ * dt) • R₁ y + (α₂ * dt ^ 2 / 2) • R₂ y) =
      (x - y) + ((α₁ * dt) • (R₁ x - R₁ y) + (α₂ * dt ^ 2 / 2) • (R₂ x - R₂ y)) := by module
  rw [hsub]
  have ha1 : ‖(α₁ * dt) • (R₁ x - R₁ y)‖ ≤ |α₁ * dt| * L₁ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip₁ x y) (abs_nonneg _)
  have ha2 : ‖(α₂ * dt ^ 2 / 2) • (R₂ x - R₂ y)‖ ≤ |α₂ * dt ^ 2 / 2| * L₂ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip₂ x y) (abs_nonneg _)
  refine ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ha1 ha2)))).trans_eq ?_
  ring

private lemma norm_weights_smul_sub_le (w : Fin s → ℝ) (c : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {F : E → E} (hLip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) (u v : Fin s → E) :
    ‖c • ∑ j : Fin s, w j • (F (u j) - F (v j))‖ ≤
      (∑ j : Fin s, |w j|) * |c| * L * ‖u - v‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  have hs : ‖∑ j : Fin s, w j • (F (u j) - F (v j))‖ ≤
      ∑ j : Fin s, |w j| * (L * ‖u - v‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((hLip _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) j) hL))
      (abs_nonneg _)
  rw [← Finset.sum_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq (by ring)

private lemma norm_corrRhs_sub_le {T : TwoDerivTableau s} {dt L₁ L₂ : ℝ} {R₁ R₂ : E → E}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖) (wu wv : Fin s → E) (l : Fin s) :
    ‖-(dt • (R₁ (wu l) - R₁ (wv l))) + (dt ^ 2 / 2) • (R₂ (wu l) - R₂ (wv l)) +
        (dt • ∑ j : Fin s, T.weights1 l j • (R₁ (wu j) - R₁ (wv j)) +
          dt ^ 2 • ∑ j : Fin s, T.weights2 l j • (R₂ (wu j) - R₂ (wv j)))‖ ≤
      (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) * |dt| * ‖wu - wv‖ := by
  have ha1 : ‖-(dt • (R₁ (wu l) - R₁ (wv l)))‖ ≤ |dt| * L₁ * ‖wu - wv‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hLip₁ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (wu - wv) l) hL₁))
      (abs_nonneg _)
  have ha2 : ‖(dt ^ 2 / 2) • (R₂ (wu l) - R₂ (wv l))‖ ≤ (|dt| ^ 2 / 2) * L₂ * ‖wu - wv‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hLip₂ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (wu - wv) l) hL₂))
      (by positivity)
  have hq1 : ‖dt • ∑ j : Fin s, T.weights1 l j • (R₁ (wu j) - R₁ (wv j))‖ ≤
      |dt| * T.rowSumNorm1 * L₁ * ‖wu - wv‖ := by
    have hs := norm_weights_smul_sub_le (T.weights1 l) dt hL₁ hLip₁ wu wv
    rw [← TwoDerivTableau.rowWeightNorm1_def] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hr := mul_le_mul_of_nonneg_right (T.rowWeightNorm1_le_rowSumNorm1 l)
      (mul_nonneg (abs_nonneg dt) hL₁)
    linarith
  have hq2 : ‖dt ^ 2 • ∑ j : Fin s, T.weights2 l j • (R₂ (wu j) - R₂ (wv j))‖ ≤
      |dt| ^ 2 * T.rowSumNorm2 * L₂ * ‖wu - wv‖ := by
    have hs := norm_weights_smul_sub_le (T.weights2 l) (dt ^ 2) hL₂ hLip₂ wu wv
    rw [← TwoDerivTableau.rowWeightNorm2_def, abs_pow] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hr := mul_le_mul_of_nonneg_right (T.rowWeightNorm2_le_rowSumNorm2 l)
      (mul_nonneg (pow_nonneg (abs_nonneg dt) 2) hL₂)
    linarith
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha1 ha2))
    ((norm_add_le _ _).trans (add_le_add hq1 hq2)))
  exact htri.trans_eq (by rw [pow_two]; ring)

private lemma pred_substep_factor_le (T : TwoDerivTableau s) {dt₀ dt L₁ L₂ : ℝ}
    (hdt : |dt| ≤ dt₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (l : Fin s) :
    let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
    let Δc := T.nodes l - T.nodes lPrev
    |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ ≤
      (T.maxNodeNorm * L₁ + (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * |dt| := by
  intro lPrev Δc
  have hΔc : |Δc| ≤ 2 * T.maxNodeNorm :=
    (abs_sub _ _).trans ((add_le_add (T.abs_node_le_maxNodeNorm l)
      (T.abs_node_le_maxNodeNorm lPrev)).trans_eq (by ring))
  have ha1 : |(Δc / 2) * dt| ≤ T.maxNodeNorm * |dt| := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg dt)
  have hsq : Δc ^ 2 ≤ (2 * T.maxNodeNorm) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hΔc 2
  have ha2 : |(Δc ^ 2 / 6) * dt ^ 2 / 2| ≤ (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * |dt| := by
    rw [abs_div, abs_two, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_pow, sq_abs, abs_pow, pow_two |dt|]
    have hmul : Δc ^ 2 / 6 * (|dt| * |dt|) / 2 ≤
        (2 * T.maxNodeNorm) ^ 2 / 6 * (|dt| * dt₀) / 2 := by gcongr
    refine hmul.trans_eq ?_
    ring
  exact (add_le_add (mul_le_mul_of_nonneg_right ha1 hL₁)
    (mul_le_mul_of_nonneg_right ha2 hL₂)).trans_eq (by ring)

/-- **Fourth-order accuracy (`O(|dt|^5)`) of the HBPC predictor stages**: under substep contraction
`0 ≤ κ ≤ κMax < 1` and `‖y^(5)‖ ≤ M₅`, every predictor stage satisfies
`‖wPred l - y(t₀ + c_l dt)‖ ≤ C * |dt|^5`. -/
theorem norm_hbpcPredictor_sub_exact_le [NeZero s] {T : TwoDerivTableau s}
    (hT0 : T.IsZeroInitialNode) {dt L₁ L₂ κMax M₅ : ℝ} {R₁ R₂ : E → E}
    {y y₃ y₄ y₅ : ℝ → E} {t₀ : ℝ} {wPred : Fin s → E}
    (hM₅ : 0 ≤ M₅) (hκMax0 : 0 ≤ κMax) (hκMax1 : κMax < 1)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ ≤ κMax)
    (h_int : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let tA := t₀ + dt * T.nodes lPrev
      let dtL := (T.nodes l - T.nodes lPrev) * dt
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt y (R₁ (y t)) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt (fun τ ↦ R₁ (y τ)) (R₂ (y t)) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt (fun τ ↦ R₂ (y τ)) (y₃ t) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt y₃ (y₄ t) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt y₄ (y₅ t) t) ∧
      ContinuousOn y₅ (Set.uIcc tA (tA + dtL)) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), ‖y₅ t‖ ≤ M₅))
    (hpred : IsHbpcPredictor T dt R₁ R₂ (y t₀) wPred) :
    let ρ := (1 + κMax) / (1 - κMax)
    let C_step := M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 - κMax)
    ∀ l : Fin s, ‖wPred l - y (t₀ + dt * T.nodes l)‖ ≤ (s : ℝ) * ρ ^ s * C_step * |dt| ^ 5 := by
  intro ρ C_step l
  have h1m : 0 < 1 - κMax := sub_pos.mpr hκMax1
  have hρ_ge : 1 ≤ ρ := by rw [one_le_div h1m]; linarith
  have hρ_nonneg : 0 ≤ ρ := (zero_le_one).trans hρ_ge
  have hC_step_nonneg : 0 ≤ C_step := by
    have hnd : 0 ≤ (2 * T.maxNodeNorm) ^ 5 / 720 := by positivity [T.maxNodeNorm_nonneg]
    exact div_nonneg (mul_nonneg hM₅ hnd) h1m.le
  have hind : ∀ m : ℕ, ∀ j : Fin s, j.val = m →
      ‖wPred j - y (t₀ + dt * T.nodes j)‖ ≤ (m : ℝ) * ρ ^ m * C_step * |dt| ^ 5 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Fin.ext hj
      subst hj0
      rw [hpred.1, TwoDerivTableau.isZeroInitialNode_iff.mp hT0, mul_zero, add_zero,
        sub_self, norm_zero]
      simp
    | succ k ih =>
      intro j hj
      have hj_pos : 0 < j.val := by omega
      let jPrev : Fin s := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have he_prev := ih jPrev (by simp [jPrev, hj])
      let Δc := T.nodes j - T.nodes jPrev
      let α₁ := Δc / 2
      let α₂ := Δc ^ 2 / 6
      let tA := t₀ + dt * T.nodes jPrev
      let dtL := Δc * dt
      have htB : tA + dtL = t₀ + dt * T.nodes j := by simp only [tA, dtL, Δc]; ring
      obtain ⟨hy, hy₁, hy₂, hy₃, hy₄, hcont₅, hbound₅⟩ := h_int j hj_pos
      have hdefect_norm := norm_hermiteTwoPointDefect_le hy hy₁ hy₂ hy₃ hy₄ hcont₅ hbound₅
      have hΔc_bound : |Δc| ≤ 2 * T.maxNodeNorm :=
        (abs_sub _ _).trans ((add_le_add (T.abs_node_le_maxNodeNorm j)
          (T.abs_node_le_maxNodeNorm jPrev)).trans_eq (by ring))
      have hdefect_bd : ‖hermiteTwoPointDefect dtL (y tA) (y (tA + dtL))
            (R₁ (y tA)) (R₁ (y (tA + dtL))) (R₂ (y tA)) (R₂ (y (tA + dtL)))‖ ≤
          M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) * |dt| ^ 5 := by
        refine hdefect_norm.trans ?_
        change M₅ * |Δc * dt| ^ 5 / 720 ≤ _
        rw [abs_mul, mul_pow]
        have hpow5 : |Δc| ^ 5 ≤ (2 * T.maxNodeNorm) ^ 5 :=
          pow_le_pow_left₀ (abs_nonneg _) hΔc_bound 5
        calc M₅ * (|Δc| ^ 5 * |dt| ^ 5) / 720
            ≤ M₅ * ((2 * T.maxNodeNorm) ^ 5 * |dt| ^ 5) / 720 := by gcongr
          _ = M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) * |dt| ^ 5 := by ring
      let b₁ := wPred jPrev + (α₁ * dt) • R₁ (wPred jPrev) +
        (α₂ * dt ^ 2 / 2) • R₂ (wPred jPrev)
      let b₂ := y tA + (α₁ * dt) • R₁ (y tA) + (α₂ * dt ^ 2 / 2) • R₂ (y tA)
      have hres1 : stageResidual α₁ α₂ dt R₁ R₂ b₁ (wPred j) = 0 :=
        (isHbpcPredictor_iff_forall_stageResidual.mp hpred).2 j hj_pos
      have hres2 : stageResidual α₁ α₂ dt R₁ R₂ b₂ (y (t₀ + dt * T.nodes j)) =
          hermiteTwoPointDefect dtL (y tA) (y (tA + dtL))
            (R₁ (y tA)) (R₁ (y (tA + dtL))) (R₂ (y tA)) (R₂ (y (tA + dtL))) := by
        rw [stageResidual_def, hermiteTwoPointDefect_def, hermiteTwoPointMap_def, ← htB]
        have ha1 : α₁ * dt = dtL / 2 := by simp only [α₁, dtL]; ring
        have ha2 : α₂ * dt ^ 2 / 2 = dtL ^ 2 / 12 := by simp only [α₂, dtL]; ring
        simp only [b₂, ha1, ha2]; module
      have hpert := one_sub_mul_norm_sub_le_of_stageResidual (α₁ := α₁) (α₂ := α₂) (dt := dt)
        hLip₁ hLip₂ b₁ b₂ (wPred j) (y (t₀ + dt * T.nodes j))
      rw [hres1, hres2, add_zero] at hpert
      let κ := |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂
      have hκ_le : κ ≤ κMax := hκ j hj_pos
      have hb_diff : ‖b₁ - b₂‖ ≤ (1 + κ) * ‖wPred jPrev - y tA‖ :=
        norm_predStep_diff_le hLip₁ hLip₂ (wPred jPrev) (y tA)
      have hrhs_bd : ‖b₁ - (b₂ + hermiteTwoPointDefect dtL (y tA) (y (tA + dtL))
            (R₁ (y tA)) (R₁ (y (tA + dtL))) (R₂ (y tA)) (R₂ (y (tA + dtL))))‖ ≤
          (1 + κMax) * ‖wPred jPrev - y tA‖ + M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) * |dt| ^ 5 := by
        have hsplit : b₁ - (b₂ + hermiteTwoPointDefect dtL (y tA) (y (tA + dtL))
              (R₁ (y tA)) (R₁ (y (tA + dtL))) (R₂ (y tA)) (R₂ (y (tA + dtL)))) =
            (b₁ - b₂) - hermiteTwoPointDefect dtL (y tA) (y (tA + dtL))
              (R₁ (y tA)) (R₁ (y (tA + dtL))) (R₂ (y tA)) (R₂ (y (tA + dtL))) := by abel
        rw [hsplit]
        exact (norm_sub_le _ _).trans (add_le_add (hb_diff.trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hdefect_bd)
      have hdiv : (1 - κMax) * ‖wPred j - y (t₀ + dt * T.nodes j)‖ ≤
          (1 + κMax) * ‖wPred jPrev - y tA‖ + M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) * |dt| ^ 5 :=
        (mul_le_mul_of_nonneg_right (by linarith : 1 - κMax ≤ 1 - κ) (norm_nonneg _)).trans
          (hpert.trans hrhs_bd)
      have hdiv2 : ‖wPred j - y (t₀ + dt * T.nodes j)‖ ≤ ρ * ‖wPred jPrev - y tA‖ +
          C_step * |dt| ^ 5 := by
        have hle := div_le_div_of_nonneg_right hdiv h1m.le
        rw [mul_div_cancel_left₀ _ h1m.ne'] at hle
        exact hle.trans_eq (by simp only [ρ, C_step]; ring)
      change ‖wPred jPrev - y tA‖ ≤ (k : ℝ) * ρ ^ k * C_step * |dt| ^ 5 at he_prev
      calc ‖wPred j - y (t₀ + dt * T.nodes j)‖
          ≤ ρ * ((k : ℝ) * ρ ^ k * C_step * |dt| ^ 5) + C_step * |dt| ^ 5 :=
            hdiv2.trans (add_le_add (mul_le_mul_of_nonneg_left he_prev hρ_nonneg) le_rfl)
        _ ≤ ρ * ((k : ℝ) * ρ ^ k * C_step * |dt| ^ 5) + ρ ^ (k + 1) * (C_step * |dt| ^ 5) := by
            have h1pow : 1 ≤ ρ ^ (k + 1) := one_le_pow₀ hρ_ge
            nlinarith [mul_nonneg hC_step_nonneg (pow_nonneg (abs_nonneg dt) 5)]
        _ = ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1) * C_step * |dt| ^ 5 := by
            rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
  have hmain := hind l.val l rfl
  have hmul : (l.val : ℝ) * ρ ^ l.val ≤ (s : ℝ) * ρ ^ s :=
    mul_le_mul (by exact_mod_cast l.isLt.le) (pow_le_pow_right₀ hρ_ge l.isLt.le)
      (by positivity) (by positivity)
  have hnonneg : 0 ≤ C_step * |dt| ^ 5 := mul_nonneg hC_step_nonneg (by positivity)
  exact hmain.trans (by nlinarith)

/-- **Order-`q` accuracy (`O(|dt|^(q + 1))`) of the limiting HBRK stage solution**:
if `T.HasQuadratureOrder q` (`q ≥ 1`) and
`α_q := T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt^2 * L₂ < 1`,
then `‖wStar l - y(t₀ + c_l dt)‖ ≤ C_quad / (1 - α_q) * |dt| ^ (q + 1)`. -/
theorem norm_limitingHBRK_sub_exact_le [CompleteSpace E] {q : ℕ} {T : TwoDerivTableau s}
    (hq : 1 ≤ q) (hord : T.HasQuadratureOrder q)
    {dt L₁ L₂ M a b t₀ : ℝ} {R₁ R₂ : E → E} {y : ℝ → E} {wStar : Fin s → E}
    (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b) (hj : ∀ j : Fin s, t₀ + dt * T.nodes j ∈ Set.Icc a b)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1)
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (R₁ (y t)) t)
    (hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun τ ↦ R₁ (y τ)) (R₂ (y t)) t)
    (hg_cd : ContDiffOn ℝ q (fun τ ↦ R₁ (y τ)) (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin q (fun τ ↦ R₁ (y τ)) (Set.Icc a b) t‖ ≤ M)
    (hlim : IsLimitingHBRK T dt R₁ R₂ (y t₀) wStar) :
    let C_quad := M * (T.maxNodeNorm ^ (q + 1) / (q.factorial : ℝ) +
      T.rowSumNorm1 * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
      T.rowSumNorm2 * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ))
    let α_q := T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂
    ∀ l : Fin s, ‖wStar l - y (t₀ + dt * T.nodes l)‖ ≤ C_quad / (1 - α_q) * |dt| ^ (q + 1) := by
  intro C_quad α_q l
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ht₀)
  have h1α : 0 < 1 - α_q := sub_pos.mpr hα
  have hloc_row : ∀ m : Fin s, ‖y (t₀ + dt * T.nodes m) -
        (y t₀ + quadEval T dt (fun j ↦ R₁ (y (t₀ + dt * T.nodes j)))
          (fun j ↦ R₂ (y (t₀ + dt * T.nodes j))) m)‖ ≤ C_quad * |dt| ^ (q + 1) := by
    intro m
    refine (norm_quadEval_sub_exact_le hq (hord m) hab ht₀ (hj m) hj hy hg_deriv hg_cd hM).trans ?_
    have hn : |T.nodes m| ^ (q + 1) ≤ T.maxNodeNorm ^ (q + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) (T.abs_node_le_maxNodeNorm m) (q + 1)
    have hr1 := T.rowWeightNorm1_le_rowSumNorm1 m
    have hr2 := T.rowWeightNorm2_le_rowSumNorm2 m
    have hpowq : 0 ≤ T.maxNodeNorm ^ q := pow_nonneg T.maxNodeNorm_nonneg q
    have hpowqm : 0 ≤ T.maxNodeNorm ^ (q - 1) := pow_nonneg T.maxNodeNorm_nonneg (q - 1)
    have hcoef : |T.nodes m| ^ (q + 1) / (q.factorial : ℝ) +
        T.rowWeightNorm1 m * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
        T.rowWeightNorm2 m * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ) ≤
        T.maxNodeNorm ^ (q + 1) / (q.factorial : ℝ) +
        T.rowSumNorm1 * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
        T.rowSumNorm2 * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ) := by gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hM0)
      (pow_nonneg (abs_nonneg dt) (q + 1))
  let yStage : Fin s → E := fun j ↦ y (t₀ + dt * T.nodes j)
  let E_max := ‖wStar - yStage‖
  have hrow_diff : ∀ m : Fin s, ‖wStar m - yStage m‖ ≤ α_q * E_max + C_quad * |dt| ^ (q + 1) := by
    intro m
    let rExact := yStage m -
      (y t₀ + quadEval T dt (fun j ↦ R₁ (yStage j)) (fun j ↦ R₂ (yStage j)) m)
    have hsplit : wStar m - yStage m =
        (quadEval T dt (fun j ↦ R₁ (wStar j)) (fun j ↦ R₂ (wStar j)) m -
         quadEval T dt (fun j ↦ R₁ (yStage j)) (fun j ↦ R₂ (yStage j)) m) - rExact := by
      rw [hlim m]
      dsimp only [rExact]
      abel
    have hq_diff : ‖quadEval T dt (fun j ↦ R₁ (wStar j)) (fun j ↦ R₂ (wStar j)) m -
          quadEval T dt (fun j ↦ R₁ (yStage j)) (fun j ↦ R₂ (yStage j)) m‖ ≤ α_q * E_max := by
      have hq_sub : quadEval T dt (fun j ↦ R₁ (wStar j)) (fun j ↦ R₂ (wStar j)) m -
            quadEval T dt (fun j ↦ R₁ (yStage j)) (fun j ↦ R₂ (yStage j)) m =
          dt • ∑ j : Fin s, T.weights1 m j • (R₁ (wStar j) - R₁ (yStage j)) +
            dt ^ 2 • ∑ j : Fin s, T.weights2 m j • (R₂ (wStar j) - R₂ (yStage j)) := by
        simp only [quadEval_def, smul_sub, Finset.sum_sub_distrib]; abel
      rw [hq_sub]
      have h1 := norm_weights_smul_sub_le (T.weights1 m) dt hL₁ hLip₁ wStar yStage
      have h2 := norm_weights_smul_sub_le (T.weights2 m) (dt ^ 2) hL₂ hLip₂ wStar yStage
      rw [← TwoDerivTableau.rowWeightNorm1_def] at h1
      rw [← TwoDerivTableau.rowWeightNorm2_def, abs_pow, sq_abs] at h2
      have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
      have h12 : T.rowWeightNorm1 m * |dt| * L₁ + T.rowWeightNorm2 m * dt ^ 2 * L₂ ≤ α_q := by
        dsimp only [α_q]
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (T.rowWeightNorm1_le_rowSumNorm1 m) (abs_nonneg _)) hL₁)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (T.rowWeightNorm2_le_rowSumNorm2 m) (sq_nonneg _)) hL₂)
      exact (hsum.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hq_diff (hloc_row m))
  have hE_le : E_max ≤ α_q * E_max + C_quad * |dt| ^ (q + 1) := by
    rw [pi_norm_le_iff_of_nonneg]
    · exact hrow_diff
    · have hα0 : 0 ≤ α_q := by
        dsimp only [α_q]
        positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
      have hCq0 : 0 ≤ C_quad := by
        dsimp only [C_quad]
        positivity [T.maxNodeNorm_nonneg, T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
      positivity
  have hmul : (1 - α_q) * E_max ≤ C_quad * |dt| ^ (q + 1) := by linarith
  have hE_final : E_max ≤ C_quad / (1 - α_q) * |dt| ^ (q + 1) := by
    calc E_max = ((1 - α_q) * E_max) / (1 - α_q) := by rw [mul_div_cancel_left₀ _ h1α.ne']
      _ ≤ (C_quad * |dt| ^ (q + 1)) / (1 - α_q) := div_le_div_of_nonneg_right hmul h1α.le
      _ = C_quad / (1 - α_q) * |dt| ^ (q + 1) := by ring
  exact (norm_le_pi_norm (wStar - yStage) l).trans hE_final

/-- **One-step HBPC corrector contraction**: each correction sweep gains one factor of `|dt|`,
`‖wNext - wStar‖ ≤ β * |dt| * ‖wCurr - wStar‖`. -/
theorem norm_hbpcCorrectorStep_sub_limiting_le [NeZero s] {T : TwoDerivTableau s}
    (hT : T.IsExplicitFirstStage) {dt L₁ L₂ : ℝ} {R₁ R₂ : E → E} {w₀ : E}
    {wCurr wNext wStar : Fin s → E} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : |dt| * L₁ + |dt ^ 2 / 2| * L₂ < 1)
    (hcorr : IsHbpcCorrectorStep T dt R₁ R₂ w₀ wCurr wNext)
    (hlim : IsLimitingHBRK T dt R₁ R₂ w₀ wStar) :
    let α_imp := |dt| * L₁ + |dt ^ 2 / 2| * L₂
    let β := (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) / (1 - α_imp)
    ‖wNext - wStar‖ ≤ (β * |dt|) * ‖wCurr - wStar‖ := by
  intro α_imp β
  have h1α : 0 < 1 - α_imp := sub_pos.mpr hα
  have hβ0 : 0 ≤ β := by dsimp only [β]; positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hβ0 (abs_nonneg dt)) (norm_nonneg _))]
  intro l
  rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
  · have hl : l = 0 := Fin.ext hl0
    subst hl
    have hw0 : wStar 0 = w₀ := by simpa [quadEval_zero_row hT] using hlim 0
    rw [Pi.sub_apply, hcorr.1, hw0, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hβ0 (abs_nonneg dt)) (norm_nonneg _)
  · let b₁ := w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
      quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l
    let b₂ := w₀ - dt • R₁ (wStar l) + (dt ^ 2 / 2) • R₂ (wStar l) +
      quadEval T dt (fun j ↦ R₁ (wStar j)) (fun j ↦ R₂ (wStar j)) l
    have hr1 : stageResidual 1 1 dt R₁ R₂ b₁ (wNext l) = 0 :=
      (isHbpcCorrectorStep_iff_forall_stageResidual.mp hcorr).2 l hlpos
    have hr2 : stageResidual 1 1 dt R₁ R₂ b₂ (wStar l) = 0 :=
      (isHbpcCorrectorStep_iff_forall_stageResidual.mp
        ((isHbpcCorrectorStep_self_iff_isLimitingHBRK hT).mpr hlim)).2 l hlpos
    have hpert := one_sub_mul_norm_sub_le_of_stageResidual (α₁ := 1) (α₂ := 1) (dt := dt)
      hLip₁ hLip₂ b₁ b₂ (wNext l) (wStar l)
    rw [hr1, hr2, add_zero, add_zero] at hpert
    have hsplit : b₁ - b₂ =
        -(dt • (R₁ (wCurr l) - R₁ (wStar l))) + (dt ^ 2 / 2) • (R₂ (wCurr l) - R₂ (wStar l)) +
          (dt • ∑ j : Fin s, T.weights1 l j • (R₁ (wCurr j) - R₁ (wStar j)) +
            dt ^ 2 • ∑ j : Fin s, T.weights2 l j • (R₂ (wCurr j) - R₂ (wStar j))) := by
      simp only [b₁, b₂, quadEval_def, smul_sub, Finset.sum_sub_distrib]; module
    have hb_diff : ‖b₁ - b₂‖ ≤
        (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) * |dt| *
          ‖wCurr - wStar‖ := by
      rw [hsplit]
      exact norm_corrRhs_sub_le hL₁ hL₂ hLip₁ hLip₂ wCurr wStar l
    have hpert' : (1 - α_imp) * ‖wNext l - wStar l‖ ≤ ‖b₁ - b₂‖ := by simpa [α_imp] using hpert
    have hdiv := div_le_div_of_nonneg_right (hpert'.trans hb_diff) h1α.le
    rw [mul_div_cancel_left₀ _ h1α.ne'] at hdiv
    exact hdiv.trans_eq (by dsimp only [β]; ring)

/-- Discrete initial-value Lipschitz stability of `resolvedPredictor` with explicit growth factor
`((1 + κMax) / (1 - κMax)) ^ s` when substep contractions satisfy `0 ≤ κ ≤ κMax < 1`. -/
theorem norm_resolvedPredictor_sub_le [CompleteSpace E] [NeZero s] {T : TwoDerivTableau s}
    {dt L₁ L₂ κMax : ℝ} {R₁ R₂ : E → E} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hκMax0 : 0 ≤ κMax) (hκMax1 : κMax < 1)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ ≤ κMax)
    (u v : E) :
    ‖resolvedPredictor T dt R₁ R₂ u - resolvedPredictor T dt R₁ R₂ v‖ ≤
      ((1 + κMax) / (1 - κMax)) ^ s * ‖u - v‖ := by
  let ρ : ℝ := (1 + κMax) / (1 - κMax)
  have h1m : 0 < 1 - κMax := sub_pos.mpr hκMax1
  have hρ_ge : 1 ≤ ρ := by rw [one_le_div h1m]; linarith
  have hκ_strict : ∀ l : Fin s, ∀ hl : 0 < l.val,
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ < 1 :=
    fun l hl ↦ (hκ l hl).trans_lt hκMax1
  have hp_u := isHbpcPredictor_resolvedPredictor hL₁ hL₂ hLip₁ hLip₂ hκ_strict u
  have hp_v := isHbpcPredictor_resolvedPredictor hL₁ hL₂ hLip₁ hLip₂ hκ_strict v
  have hind : ∀ m : ℕ, ∀ l : Fin s, l.val = m →
      ‖resolvedPredictor T dt R₁ R₂ u l - resolvedPredictor T dt R₁ R₂ v l‖ ≤
        ρ ^ m * ‖u - v‖ := by
    intro m
    induction m with
    | zero =>
      intro l hl
      have hl0 : l = 0 := Fin.ext hl
      subst hl0
      simp [resolvedPredictor_zero]
    | succ k ih =>
      intro l hl
      have hlpos : 0 < l.val := by omega
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      have hih := ih lPrev (by simp [lPrev, hl])
      let Δc := T.nodes l - T.nodes lPrev
      let α₁ := Δc / 2
      let α₂ := Δc ^ 2 / 6
      let wu := resolvedPredictor T dt R₁ R₂ u
      let wv := resolvedPredictor T dt R₁ R₂ v
      let bu := wu lPrev + (α₁ * dt) • R₁ (wu lPrev) + (α₂ * dt ^ 2 / 2) • R₂ (wu lPrev)
      let bv := wv lPrev + (α₁ * dt) • R₁ (wv lPrev) + (α₂ * dt ^ 2 / 2) • R₂ (wv lPrev)
      have hres_u : stageResidual α₁ α₂ dt R₁ R₂ bu (wu l) = 0 :=
        (isHbpcPredictor_iff_forall_stageResidual.mp hp_u).2 l hlpos
      have hres_v : stageResidual α₁ α₂ dt R₁ R₂ bv (wv l) = 0 :=
        (isHbpcPredictor_iff_forall_stageResidual.mp hp_v).2 l hlpos
      have hpert := one_sub_mul_norm_sub_le_of_stageResidual (α₁ := α₁) (α₂ := α₂) (dt := dt)
        hLip₁ hLip₂ bu bv (wu l) (wv l)
      rw [hres_u, hres_v, add_zero, add_zero] at hpert
      let κ := |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂
      have hb_diff : ‖bu - bv‖ ≤ (1 + κ) * ‖wu lPrev - wv lPrev‖ :=
        norm_predStep_diff_le hLip₁ hLip₂ (wu lPrev) (wv lPrev)
      have hκ_le : κ ≤ κMax := hκ l hlpos
      have hmul : (1 - κMax) * ‖wu l - wv l‖ ≤ (1 + κMax) * ‖wu lPrev - wv lPrev‖ :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
          (hpert.trans (hb_diff.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))
      have hdiv := div_le_div_of_nonneg_right hmul h1m.le
      rw [mul_div_cancel_left₀ _ h1m.ne'] at hdiv
      calc ‖wu l - wv l‖ ≤ ρ * ‖wu lPrev - wv lPrev‖ := hdiv.trans_eq (by simp only [ρ]; ring)
        _ ≤ ρ * (ρ ^ k * ‖u - v‖) := mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ρ ^ (k + 1) * ‖u - v‖ := by rw [pow_succ']; ring
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg (by positivity) s) (norm_nonneg _))]
  intro l
  calc ‖resolvedPredictor T dt R₁ R₂ u l - resolvedPredictor T dt R₁ R₂ v l‖
      ≤ ρ ^ l.val * ‖u - v‖ := hind l.val l rfl
    _ ≤ ρ ^ s * ‖u - v‖ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_ge l.isLt.le)
        (norm_nonneg _)

/-- Discrete single-sweep initial-value and iterate sensitivity bound for
`resolvedCorrectorStep`. -/
theorem norm_resolvedCorrectorStep_sub_le [CompleteSpace E] [NeZero s] {T : TwoDerivTableau s}
    {dt L₁ L₂ : ℝ} {R₁ R₂ : E → E} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : |dt| * L₁ + |dt ^ 2 / 2| * L₂ < 1)
    {u v : E} {wu wv : Fin s → E} :
    let α_imp := |dt| * L₁ + |dt ^ 2 / 2| * L₂
    let β := (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) / (1 - α_imp)
    ‖resolvedCorrectorStep T dt R₁ R₂ u wu - resolvedCorrectorStep T dt R₁ R₂ v wv‖ ≤
      (1 / (1 - α_imp)) * ‖u - v‖ + (β * |dt|) * ‖wu - wv‖ := by
  intro α_imp β
  have h1α : 0 < 1 - α_imp := sub_pos.mpr hα
  have hβ0 : 0 ≤ β := by dsimp only [β]; positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (div_nonneg zero_le_one h1α.le)
    (norm_nonneg _)) (mul_nonneg (mul_nonneg hβ0 (abs_nonneg dt)) (norm_nonneg _)))]
  intro l
  have hcu := isHbpcCorrectorStep_resolvedCorrectorStep (T := T) hL₁ hL₂ hLip₁ hLip₂ hα u wu
  have hcv := isHbpcCorrectorStep_resolvedCorrectorStep (T := T) hL₁ hL₂ hLip₁ hLip₂ hα v wv
  rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
  · have hl : l = 0 := Fin.ext hl0
    subst hl
    rw [Pi.sub_apply, hcu.1, hcv.1]
    have h1le : 1 ≤ 1 / (1 - α_imp) := by
      rw [one_le_div h1α]
      have hα0 : 0 ≤ α_imp := by dsimp only [α_imp]; positivity
      linarith
    have hmul : ‖u - v‖ ≤ (1 / (1 - α_imp)) * ‖u - v‖ :=
      le_mul_of_one_le_left (norm_nonneg _) h1le
    linarith [mul_nonneg (mul_nonneg hβ0 (abs_nonneg dt)) (norm_nonneg (wu - wv))]
  · let b₁ := u - dt • R₁ (wu l) + (dt ^ 2 / 2) • R₂ (wu l) +
      quadEval T dt (fun j ↦ R₁ (wu j)) (fun j ↦ R₂ (wu j)) l
    let b₂ := v - dt • R₁ (wv l) + (dt ^ 2 / 2) • R₂ (wv l) +
      quadEval T dt (fun j ↦ R₁ (wv j)) (fun j ↦ R₂ (wv j)) l
    have hr1 : stageResidual 1 1 dt R₁ R₂ b₁
        (resolvedCorrectorStep T dt R₁ R₂ u wu l) = 0 :=
      (isHbpcCorrectorStep_iff_forall_stageResidual.mp hcu).2 l hlpos
    have hr2 : stageResidual 1 1 dt R₁ R₂ b₂
        (resolvedCorrectorStep T dt R₁ R₂ v wv l) = 0 :=
      (isHbpcCorrectorStep_iff_forall_stageResidual.mp hcv).2 l hlpos
    have hpert := one_sub_mul_norm_sub_le_of_stageResidual (α₁ := 1) (α₂ := 1) (dt := dt)
      hLip₁ hLip₂ b₁ b₂
      (resolvedCorrectorStep T dt R₁ R₂ u wu l) (resolvedCorrectorStep T dt R₁ R₂ v wv l)
    rw [hr1, hr2, add_zero, add_zero] at hpert
    have hsplit : b₁ - b₂ = (u - v) +
        (-(dt • (R₁ (wu l) - R₁ (wv l))) + (dt ^ 2 / 2) • (R₂ (wu l) - R₂ (wv l)) +
          (dt • ∑ j : Fin s, T.weights1 l j • (R₁ (wu j) - R₁ (wv j)) +
            dt ^ 2 • ∑ j : Fin s, T.weights2 l j • (R₂ (wu j) - R₂ (wv j)))) := by
      simp only [b₁, b₂, quadEval_def, smul_sub, Finset.sum_sub_distrib]; module
    have hb_diff : ‖b₁ - b₂‖ ≤ ‖u - v‖ +
        (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) * |dt| *
          ‖wu - wv‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (norm_corrRhs_sub_le hL₁ hL₂ hLip₁ hLip₂ wu wv l))
    have hpert' : (1 - α_imp) *
        ‖resolvedCorrectorStep T dt R₁ R₂ u wu l - resolvedCorrectorStep T dt R₁ R₂ v wv l‖ ≤
        ‖b₁ - b₂‖ := by simpa [α_imp] using hpert
    have hdiv := div_le_div_of_nonneg_right (hpert'.trans hb_diff) h1α.le
    rw [mul_div_cancel_left₀ _ h1α.ne'] at hdiv
    exact hdiv.trans_eq (by dsimp only [β]; ring)

/-- Uniform discrete `(1 + Λ * |dt|)` stability for `resolvedCorrectorIter` across step sizes
`|dt| ≤ dt₀` whenever predictor substep and corrector contractions stay uniformly below `1 / 2`. -/
theorem norm_resolvedCorrectorIter_sub_le [CompleteSpace E] [NeZero s] {T : TwoDerivTableau s}
    {L₁ L₂ dt₀ : ℝ} {R₁ R₂ : E → E} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hdt₀ : 0 ≤ dt₀)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hpred_half : (T.maxNodeNorm * L₁ + (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * L₁ + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (k : ℕ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ {dt : ℝ}, |dt| ≤ dt₀ → ∀ u v : E,
      ‖resolvedCorrectorIter T dt R₁ R₂ k u - resolvedCorrectorIter T dt R₁ R₂ k v‖ ≤
        (1 + Λ * |dt|) * ‖u - v‖ := by
  let cPred : ℝ := T.maxNodeNorm * L₁ + (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂
  have hcPred0 : 0 ≤ cPred := add_nonneg (mul_nonneg T.maxNodeNorm_nonneg hL₁) (by positivity)
  have hpoly : ∀ m : ℕ, ∀ M : ℝ, 0 ≤ M →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M → (1 + x) ^ m ≤ 1 + B * x := by
    intro m M hM0
    induction m with
    | zero => exact ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
    | succ r ih =>
      obtain ⟨B, hB0, hBr⟩ := ih
      refine ⟨B * (1 + M) + 1, by positivity, fun x hx0 hxM ↦ ?_⟩
      calc (1 + x) ^ (r + 1) = (1 + x) ^ r * (1 + x) := pow_succ (1 + x) r
        _ ≤ (1 + B * x) * (1 + x) := mul_le_mul_of_nonneg_right (hBr x hx0 hxM) (by linarith)
        _ = 1 + (B + 1) * x + B * x * x := by ring
        _ ≤ 1 + (B + 1) * x + B * x * M := by nlinarith [mul_nonneg hB0 hx0]
        _ = 1 + (B * (1 + M) + 1) * x := by ring
  obtain ⟨B₀, hB₀, hB₀_ineq⟩ := hpoly s 2 (by norm_num)
  induction k with
  | zero =>
    refine ⟨4 * B₀ * cPred, by positivity, fun {dt} hdt u v ↦ ?_⟩
    let κP := cPred * |dt|
    have hκ_max : ∀ l : Fin s, 0 < l.val →
        let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
        let Δc := T.nodes l - T.nodes lPrev
        |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ ≤ κP := fun l _ ↦
      pred_substep_factor_le T hdt hL₁ hL₂ l
    have hκP0 : 0 ≤ κP := mul_nonneg hcPred0 (abs_nonneg dt)
    have hκP_half : κP ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hdt hcPred0).trans hpred_half
    have hpred_norm := norm_resolvedPredictor_sub_le (T := T) hL₁ hL₂ hκP0
      (hκP_half.trans_lt (by norm_num)) hLip₁ hLip₂ hκ_max u v
    have hρ_le : (1 + κP) / (1 - κP) ≤ 1 + 4 * κP := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpow_pred : ((1 + κP) / (1 - κP)) ^ s ≤ (1 + 4 * κP) ^ s :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hρ_le s
    have hB_dt := hB₀_ineq (4 * κP) (by linarith) (by linarith)
    rw [resolvedCorrectorIter_zero, resolvedCorrectorIter_zero]
    refine hpred_norm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact hpow_pred.trans (hB_dt.trans_eq (by dsimp only [κP]; ring))
  | succ r ih =>
    obtain ⟨Λr, hΛr0, hΛr⟩ := ih
    let cImp : ℝ := 2 * (L₁ + dt₀ / 2 * L₂)
    let β_bd : ℝ := 2 * (L₁ * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2))
    refine ⟨cImp + β_bd * (1 + Λr * dt₀), by positivity [T.rowSumNorm1_nonneg,
      T.rowSumNorm2_nonneg], fun {dt} hdt u v ↦ ?_⟩
    let α_imp := |dt| * L₁ + |dt ^ 2 / 2| * L₂
    have hdt2 : |dt ^ 2 / 2| = |dt| * |dt| / 2 := by rw [abs_div, abs_pow, abs_two, pow_two]
    have hα_bd : α_imp ≤ (L₁ + dt₀ / 2 * L₂) * |dt| := by
      dsimp only [α_imp]
      rw [hdt2]
      have hmul : |dt| * |dt| / 2 * L₂ ≤ dt₀ / 2 * L₂ * |dt| := by
        have h1 : |dt| * |dt| ≤ dt₀ * |dt| := mul_le_mul_of_nonneg_right hdt (abs_nonneg dt)
        calc |dt| * |dt| / 2 * L₂ ≤ dt₀ * |dt| / 2 * L₂ := by gcongr
          _ = dt₀ / 2 * L₂ * |dt| := by ring
      linarith
    have hα_half : α_imp ≤ 1 / 2 := by
      have hdt2_le : |dt ^ 2 / 2| ≤ dt₀ ^ 2 / 2 := by rw [hdt2, pow_two]; gcongr
      calc α_imp ≤ dt₀ * L₁ + dt₀ ^ 2 / 2 * L₂ :=
            add_le_add (mul_le_mul_of_nonneg_right hdt hL₁) (mul_le_mul_of_nonneg_right hdt2_le hL₂)
        _ ≤ 1 / 2 := hcorr_half
    have hα_lt : α_imp < 1 := hα_half.trans_lt (by norm_num)
    have hα0 : 0 ≤ α_imp := by dsimp only [α_imp]; positivity
    have hstep := norm_resolvedCorrectorStep_sub_le (T := T) hL₁ hL₂ hLip₁ hLip₂ hα_lt
      (u := u) (v := v) (wu := resolvedCorrectorIter T dt R₁ R₂ r u)
      (wv := resolvedCorrectorIter T dt R₁ R₂ r v)
    have hinv_lin : 1 / (1 - α_imp) ≤ 1 + cImp * |dt| := by
      have hinv_le : 1 / (1 - α_imp) ≤ 1 + 2 * α_imp := by rw [div_le_iff₀ (by linarith)]; nlinarith
      exact hinv_le.trans (by dsimp only [cImp]; linarith)
    have hβ_le : (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) / (1 - α_imp) ≤
        β_bd := by
      have hnum : L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2) ≤
          L₁ * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2) := by
        gcongr; linarith [T.rowSumNorm2_nonneg]
      have hnum0 : 0 ≤ L₁ * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2) := by
        positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
      rw [div_le_iff₀ (by linarith)]
      calc L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)
          ≤ L₁ * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2) := hnum
        _ = 2 * (L₁ * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2)) * (1 / 2) := by
            ring
        _ ≤ β_bd * (1 - α_imp) := by dsimp only [β_bd]; gcongr; linarith
    have hstep2 : ‖resolvedCorrectorIter T dt R₁ R₂ (r + 1) u -
          resolvedCorrectorIter T dt R₁ R₂ (r + 1) v‖ ≤
        (1 + cImp * |dt| + β_bd * |dt| * (1 + Λr * |dt|)) * ‖u - v‖ := by
      rw [resolvedCorrectorIter_succ, resolvedCorrectorIter_succ]
      refine hstep.trans ?_
      have h1 : (1 / (1 - α_imp)) * ‖u - v‖ ≤ (1 + cImp * |dt|) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right hinv_lin (norm_nonneg _)
      have h2 : ((L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) / (1 - α_imp) *
            |dt|) * ‖resolvedCorrectorIter T dt R₁ R₂ r u - resolvedCorrectorIter T dt R₁ R₂ r v‖ ≤
          (β_bd * |dt|) * ((1 + Λr * |dt|) * ‖u - v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hβ_le (abs_nonneg dt)) (hΛr hdt u v) (norm_nonneg _)
          (mul_nonneg (by positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]) (abs_nonneg dt))
      linarith
    refine hstep2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hβ0 : 0 ≤ β_bd := by positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
    calc 1 + cImp * |dt| + β_bd * |dt| * (1 + Λr * |dt|)
        = 1 + cImp * |dt| + (β_bd * (1 + Λr * |dt|)) * |dt| := by ring
      _ ≤ 1 + cImp * |dt| + (β_bd * (1 + Λr * dt₀)) * |dt| := by gcongr
      _ = 1 + (cImp + β_bd * (1 + Λr * dt₀)) * |dt| := by ring

/-- Uniform discrete `(1 + |dt| * Λ)` Lipschitz stability of `resolvedStep` across step sizes
`|dt| ≤ dt₀` whenever predictor substep and corrector contractions stay uniformly below `1 / 2`. -/
theorem norm_resolvedStep_sub_le [CompleteSpace E] [NeZero s] {T : TwoDerivTableau s}
    {L₁ L₂ dt₀ : ℝ} {R₁ R₂ : E → E} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hdt₀ : 0 ≤ dt₀)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hpred_half : (T.maxNodeNorm * L₁ + (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * L₁ + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (k : ℕ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ {dt : ℝ}, |dt| ≤ dt₀ → ∀ u v : E,
      ‖resolvedStep T R₁ R₂ k dt u - resolvedStep T R₁ R₂ k dt v‖ ≤
        (1 + |dt| * Λ) * ‖u - v‖ := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := norm_resolvedCorrectorIter_sub_le hL₁ hL₂ hdt₀ hLip₁ hLip₂
    hpred_half hcorr_half k
  refine ⟨Λ, hΛ0, fun {dt} hdt u v ↦ ?_⟩
  rw [resolvedStep_def, resolvedStep_def]
  exact ((norm_le_pi_norm _ _).trans (hΛ hdt u v)).trans_eq (by ring)

/-- **Constructive `O(|dt|^(min(4 + k, q) + 1))` local truncation error of `resolvedStep`**:
combining `resolvedPredictor`, `resolvedLimitingHBRK`, and `k` sweeps of `resolvedCorrectorStep`
directly yields local order `min(4 + k, q) + 1` at the terminal unit node `c_{s-1} = 1`. -/
theorem norm_resolvedStep_local_error_le [CompleteSpace E] [NeZero s] {q k : ℕ}
    {T : TwoDerivTableau s} (hT0 : T.IsZeroInitialNode) (hT_exp : T.IsExplicitFirstStage)
    (hTf : T.IsTerminalUnitNode) (hq : 1 ≤ q) (hord : T.HasQuadratureOrder q)
    {dt L₁ L₂ κMax M₅ M_q a b t₀ : ℝ} {R₁ R₂ : E → E} {y y₃ y₄ y₅ : ℝ → E}
    (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b) (hj : ∀ j : Fin s, t₀ + dt * T.nodes j ∈ Set.Icc a b)
    (hdt1 : |dt| ≤ 1) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM₅ : 0 ≤ M₅)
    (hκMax0 : 0 ≤ κMax) (hκMax1 : κMax < 1)
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ_pred : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ ≤ κMax)
    (hα_q : T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1)
    (hα_imp : |dt| * L₁ + |dt ^ 2 / 2| * L₂ < 1)
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (R₁ (y t)) t)
    (hy₁ : ∀ t ∈ Set.Icc a b, HasDerivAt (fun τ ↦ R₁ (y τ)) (R₂ (y t)) t)
    (hy₂ : ∀ t ∈ Set.Icc a b, HasDerivAt (fun τ ↦ R₂ (y τ)) (y₃ t) t)
    (hy₃ : ∀ t ∈ Set.Icc a b, HasDerivAt y₃ (y₄ t) t)
    (hy₄ : ∀ t ∈ Set.Icc a b, HasDerivAt y₄ (y₅ t) t)
    (hcont₅ : ContinuousOn y₅ (Set.Icc a b))
    (hM₅_bd : ∀ t ∈ Set.Icc a b, ‖y₅ t‖ ≤ M₅)
    (hg_cd : ContDiffOn ℝ q (fun τ ↦ R₁ (y τ)) (Set.Icc a b))
    (hM_q_bd : ∀ t ∈ Set.Icc a b,
      ‖iteratedDerivWithin q (fun τ ↦ R₁ (y τ)) (Set.Icc a b) t‖ ≤ M_q) :
    let ρ := (1 + κMax) / (1 - κMax)
    let C₀ := (s : ℝ) * ρ ^ s * (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 - κMax))
    let C_quad := M_q * (T.maxNodeNorm ^ (q + 1) / (q.factorial : ℝ) +
      T.rowSumNorm1 * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
      T.rowSumNorm2 * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ))
    let α_q := T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂
    let C_star := C_quad / (1 - α_q)
    let α_imp := |dt| * L₁ + |dt ^ 2 / 2| * L₂
    let β := (L₁ * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) / (1 - α_imp)
    ‖resolvedStep T R₁ R₂ k dt (y t₀) - y (t₀ + dt)‖ ≤
      (C_star + β ^ k * (C₀ + C_star)) * |dt| ^ (min (4 + k) q + 1) := by
  intro ρ C₀ C_quad α_q C_star α_imp β
  let wSeq : ℕ → Fin s → E := fun m ↦ resolvedCorrectorIter T dt R₁ R₂ m (y t₀)
  let wStar : Fin s → E := resolvedLimitingHBRK T dt R₁ R₂ (y t₀)
  let yStage : Fin s → E := fun j ↦ y (t₀ + dt * T.nodes j)
  have h1κ : 0 < 1 - κMax := sub_pos.mpr hκMax1
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) h1κ.le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity [T.maxNodeNorm_nonneg]
  have hM_q0 : 0 ≤ M_q := (norm_nonneg _).trans (hM_q_bd t₀ ht₀)
  have h1α_q : 0 < 1 - α_q := sub_pos.mpr hα_q
  have hC_star : 0 ≤ C_star := by
    dsimp only [C_star, C_quad]
    positivity [T.maxNodeNorm_nonneg, T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
  have h1α_imp : 0 < 1 - α_imp := sub_pos.mpr hα_imp
  have hβ : 0 ≤ β := by
    dsimp only [β]
    positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
  have hκ_strict : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ < 1 :=
    fun l hl ↦ (hκ_pred l hl).trans_lt hκMax1
  have hpred_sol := isHbpcPredictor_resolvedPredictor hL₁ hL₂ hLip₁ hLip₂ hκ_strict (y t₀)
  have hlim_sol := isLimitingHBRK_resolvedLimitingHBRK (T := T) hL₁ hL₂ hLip₁ hLip₂ hα_q (y t₀)
  have h_int : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let tA := t₀ + dt * T.nodes lPrev
      let dtL := (T.nodes l - T.nodes lPrev) * dt
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt y (R₁ (y t)) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt (fun τ ↦ R₁ (y τ)) (R₂ (y t)) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt (fun τ ↦ R₂ (y τ)) (y₃ t) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt y₃ (y₄ t) t) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), HasDerivAt y₄ (y₅ t) t) ∧
      ContinuousOn y₅ (Set.uIcc tA (tA + dtL)) ∧
      (∀ t ∈ Set.uIcc tA (tA + dtL), ‖y₅ t‖ ≤ M₅) := by
    intro l _
    let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
    have ht_eq : (t₀ + dt * T.nodes lPrev) + (T.nodes l - T.nodes lPrev) * dt =
        t₀ + dt * T.nodes l := by ring
    have hsub : Set.uIcc (t₀ + dt * T.nodes lPrev)
        ((t₀ + dt * T.nodes lPrev) + (T.nodes l - T.nodes lPrev) * dt) ⊆ Set.Icc a b := by
      rw [ht_eq]; exact Set.uIcc_subset_Icc (hj lPrev) (hj l)
    exact ⟨fun t ht ↦ hy t (hsub ht), fun t ht ↦ hy₁ t (hsub ht), fun t ht ↦ hy₂ t (hsub ht),
      fun t ht ↦ hy₃ t (hsub ht), fun t ht ↦ hy₄ t (hsub ht), hcont₅.mono hsub,
      fun t ht ↦ hM₅_bd t (hsub ht)⟩
  have hpred : ‖wSeq 0 - yStage‖ ≤ C₀ * |dt| ^ 5 := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₀ (pow_nonneg (abs_nonneg dt) 5))]
    intro l
    simpa [wSeq, yStage, ρ, C₀] using norm_hbpcPredictor_sub_exact_le hT0 hM₅ hκMax0
      hκMax1 hLip₁ hLip₂ hκ_pred h_int hpred_sol l
  have hlim : ‖wStar - yStage‖ ≤ C_star * |dt| ^ (q + 1) := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_star (pow_nonneg (abs_nonneg dt) (q + 1)))]
    intro l
    simpa [wStar, yStage, C_star, C_quad, α_q] using norm_limitingHBRK_sub_exact_le hq hord hab
      ht₀ hj hL₁ hL₂ hLip₁ hLip₂ hα_q hy hy₁ hg_cd hM_q_bd hlim_sol l
  have hiter : ∀ m < k, ‖wSeq (m + 1) - wStar‖ ≤ (β * |dt|) * ‖wSeq m - wStar‖ := fun m _ ↦ by
    have hcorr_step := isHbpcCorrectorStep_resolvedCorrectorStep (T := T) hL₁ hL₂ hLip₁ hLip₂
      hα_imp (y t₀) (wSeq m)
    simpa [wSeq, α_imp, β] using norm_hbpcCorrectorStep_sub_limiting_le hT_exp hL₁ hL₂ hLip₁
      hLip₂ hα_imp hcorr_step hlim_sol
  have hloc := norm_hbpc_local_error_le hdt1 hC₀ hC_star hβ hpred hlim hiter
  let lLast : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩
  have hTf' : T.nodes lLast = 1 := TwoDerivTableau.isTerminalUnitNode_iff.mp hTf
  have hlast : resolvedStep T R₁ R₂ k dt (y t₀) - y (t₀ + dt) = (wSeq k - yStage) lLast := by
    rw [resolvedStep_def, Pi.sub_apply]
    have htn : t₀ + dt * T.nodes lLast = t₀ + dt := by rw [hTf', mul_one]
    dsimp only [wSeq, yStage]
    change resolvedCorrectorIter T dt R₁ R₂ k (y t₀) lLast - y (t₀ + dt) =
      resolvedCorrectorIter T dt R₁ R₂ k (y t₀) lLast - y (t₀ + dt * T.nodes lLast)
    rw [htn]
  rw [hlast]
  exact (norm_le_pi_norm (wSeq k - yStage) lLast).trans hloc

private lemma one_le_maxNodeNorm [NeZero s] {T : TwoDerivTableau s} (hTf : T.IsTerminalUnitNode) :
    1 ≤ T.maxNodeNorm := by
  let lLast : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩
  calc (1 : ℝ) = |T.nodes lLast| := by rw [TwoDerivTableau.isTerminalUnitNode_iff.mp hTf, abs_one]
    _ ≤ T.maxNodeNorm := T.abs_node_le_maxNodeNorm lLast

private lemma flowOfLipschitz_deriv_chain [CompleteSpace E] {R₁ R₂ : E → E} {K₁ : NNReal}
    {r : ℕ} (hLip₁ : LipschitzWith K₁ R₁) (hR₁_cd : ContDiff ℝ r R₁) (hr : 5 ≤ r)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x) (x₀ : E) :
    let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz R₁ hLip₁ t x₀
    ContDiff ℝ r y ∧ ContDiff ℝ r (fun τ ↦ R₁ (y τ)) ∧
      (∀ t : ℝ, HasDerivAt y (R₁ (y t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun τ ↦ R₁ (y τ)) (R₂ (y t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun τ ↦ R₂ (y τ)) (iteratedDeriv 3 y t) t) ∧
      (∀ t : ℝ, HasDerivAt (iteratedDeriv 3 y) (iteratedDeriv 4 y t) t) ∧
      (∀ t : ℝ, HasDerivAt (iteratedDeriv 4 y) (iteratedDeriv 5 y t) t) ∧
      Continuous (iteratedDeriv 5 y) := by
  intro y
  have hcd_r : ContDiff ℝ ((r - 1 : ℕ) + 1) R₁ := by
    rwa [show ((r - 1 : ℕ) : WithTop ℕ∞) + 1 = (r : ℕ) by
      exact_mod_cast (by omega : r - 1 + 1 = r)]
  have hflow_cd : ContDiff ℝ ((r - 1 : ℕ) + 1)
      (Function.uncurry (TauCeti.flowOfLipschitz R₁ hLip₁)) :=
    TauCeti.contDiff_flowOfLipschitz (r - 1) R₁ hLip₁ hcd_r
  have hy_cd : ContDiff ℝ r y := by
    have hcomp : ContDiff ℝ ((r - 1 : ℕ) + 1) y :=
      hflow_cd.comp (contDiff_id.prodMk (contDiff_const (c := x₀)))
    rwa [show ((r - 1 : ℕ) : WithTop ℕ∞) + 1 = (r : ℕ) by
      exact_mod_cast (by omega : r - 1 + 1 = r)] at hcomp
  have hg_cd : ContDiff ℝ r (fun τ ↦ R₁ (y τ)) := hR₁_cd.comp hy_cd
  have hy_d : ∀ t : ℝ, HasDerivAt y (R₁ (y t)) t := TauCeti.hasDerivAt_flowOfLipschitz hLip₁ x₀
  have hR₁_diff : Differentiable ℝ R₁ :=
    hR₁_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0))
  have hg_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ R₁ (y τ)) (R₂ (y t)) t := fun t ↦ by
    have hf := (hR₁_diff (y t)).hasFDerivAt.comp_hasDerivAt t (hy_d t)
    change HasDerivAt (fun τ ↦ R₁ (y τ)) ((fderiv ℝ R₁ (y t)) (R₁ (y t))) t at hf
    rwa [hR₂_eq (y t)] at hf
  have hid1 : (fun τ ↦ R₁ (y τ)) = iteratedDeriv 1 y := by
    ext t; rw [iteratedDeriv_one]; exact (hy_d t).deriv.symm
  have hid2 : (fun τ ↦ R₂ (y τ)) = iteratedDeriv 2 y := by
    ext t; rw [iteratedDeriv_succ, ← hid1]; exact (hg_d t).deriv.symm
  have hd_step : ∀ m : ℕ, m < 5 →
      ∀ t : ℝ, HasDerivAt (iteratedDeriv m y) (iteratedDeriv (m + 1) y t) t := fun m hm t ↦ by
    rw [iteratedDeriv_succ]
    have hm_r : (m : WithTop ℕ∞) < (r : ℕ) := by exact_mod_cast (lt_of_lt_of_le hm hr)
    exact (hy_cd.differentiable_iteratedDeriv m hm_r).differentiableAt.hasDerivAt
  refine ⟨hy_cd, hg_cd, hy_d, hg_d, ?_, hd_step 3 (by omega), hd_step 4 (by omega),
    hy_cd.continuous_iteratedDeriv 5 (by exact_mod_cast hr)⟩
  intro t
  rw [hid2]
  exact hd_step 2 (by omega) t

private lemma hbpc_local_error_on_flow_le [CompleteSpace E] [NeZero s]
    {T : TwoDerivTableau s} (hT0 : T.IsZeroInitialNode) (hT_exp : T.IsExplicitFirstStage)
    (hTf : T.IsTerminalUnitNode) {q k : ℕ} (hq : 1 ≤ q) (hord : T.HasQuadratureOrder q)
    {R₁ R₂ : E → E} {K₁ : NNReal} (hLip₁ : LipschitzWith K₁ R₁)
    (hR₁_cd : ContDiff ℝ (max 5 q) R₁) {L₂ dt₀ T_hor M₅ M_q : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : (T.maxNodeNorm * (K₁ : ℝ) +
      (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1)
    (x₀ : E)
    (hM₅ : ∀ t ∈ Set.Icc (-(dt₀ * T.maxNodeNorm)) (max T_hor 0 + dt₀ * T.maxNodeNorm),
      ‖iteratedDeriv 5 (fun τ ↦ TauCeti.flowOfLipschitz R₁ hLip₁ τ x₀) t‖ ≤ M₅)
    (hM_q : ∀ t ∈ Set.Icc (-(dt₀ * T.maxNodeNorm)) (max T_hor 0 + dt₀ * T.maxNodeNorm),
      ‖iteratedDeriv q (fun τ ↦ R₁ (TauCeti.flowOfLipschitz R₁ hLip₁ τ x₀)) t‖ ≤ M_q)
    {dt : ℝ} {n m : ℕ} (hdt : dt ∈ Set.Ioc 0 dt₀) (hnT : (n : ℝ) * dt ≤ T_hor) (hm : m < n) :
    let C₀ := (s : ℝ) * (3 : ℝ) ^ s * (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 / 2))
    let C_quad := M_q * (T.maxNodeNorm ^ (q + 1) / (q.factorial : ℝ) +
      T.rowSumNorm1 * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
      T.rowSumNorm2 * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ))
    let C_star := C_quad / (1 - (T.rowSumNorm1 * dt₀ * (K₁ : ℝ) +
      T.rowSumNorm2 * dt₀ ^ 2 * L₂))
    let β_max := 2 * ((K₁ : ℝ) * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2))
    ‖localTruncationDefect (resolvedStep T R₁ R₂ k) (TauCeti.flowOfLipschitz R₁ hLip₁) dt
        (TauCeti.flowOfLipschitz R₁ hLip₁ (m * dt) x₀)‖ ≤
      (C_star + β_max ^ k * (C₀ + C_star)) * dt ^ (min (4 + k) q + 1) := by
  intro C₀ C_quad C_star β_max
  let a : ℝ := -(dt₀ * T.maxNodeNorm)
  let b : ℝ := max T_hor 0 + dt₀ * T.maxNodeNorm
  have hmaxNode_ge : 1 ≤ T.maxNodeNorm := one_le_maxNodeNorm hTf
  have hab : a < b := by
    have hpos : 0 < dt₀ * T.maxNodeNorm := mul_pos hdt₀ (by positivity)
    dsimp only [a, b]; linarith [le_max_right T_hor 0]
  have hpos0 : 0 ≤ dt₀ * T.maxNodeNorm := mul_nonneg hdt₀.le T.maxNodeNorm_nonneg
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨by linarith, by positivity [T.maxNodeNorm_nonneg]⟩
  have hM₅0 : 0 ≤ M₅ := (norm_nonneg _).trans (hM₅ 0 h0_mem)
  have hC_quad0 : 0 ≤ C_quad := by
    dsimp only [C_quad]; positivity [T.maxNodeNorm_nonneg, T.rowSumNorm1_nonneg,
      T.rowSumNorm2_nonneg, (norm_nonneg _).trans (hM_q 0 h0_mem)]
  have h1α_max : 0 < 1 - (T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂) :=
    sub_pos.mpr hlim_lt
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz R₁ hLip₁ t x₀
  obtain ⟨_, hg_cd, hy_d, hg_d, hy₂_d, hy₃_d, hy₄_d, hcont₅⟩ :=
    flowOfLipschitz_deriv_chain hLip₁ hR₁_cd (le_max_left 5 q) hR₂_eq x₀
  let t₀ : ℝ := m * dt
  have ht₀_ge : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg m) hdt.1.le
  have ht₀_le : t₀ ≤ max T_hor 0 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le)
    hdt.1.le).trans (hnT.trans (le_max_left T_hor 0))
  have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hj : ∀ j : Fin s, t₀ + dt * T.nodes j ∈ Set.Icc a b := fun j ↦ by
    have hnd : |dt * T.nodes j| ≤ dt₀ * T.maxNodeNorm := by
      rw [abs_mul, abs_of_pos hdt.1]
      exact mul_le_mul hdt.2 (T.abs_node_le_maxNodeNorm j) (abs_nonneg _) hdt₀.le
    obtain ⟨_, _⟩ := abs_le.mp hnd
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hdt1 : |dt| ≤ 1 := (abs_of_pos hdt.1).symm ▸ hdt.2.trans hdt₀_one
  have hdt_sq : dt ^ 2 ≤ dt₀ ^ 2 := pow_le_pow_left₀ hdt.1.le hdt.2 2
  have hκ_pred : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * (K₁ : ℝ) + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ ≤ 1 / 2 := fun l _ ↦ by
    have hdt_abs : |dt| ≤ dt₀ := (abs_of_pos hdt.1).symm ▸ hdt.2
    refine (pred_substep_factor_le T hdt_abs K₁.coe_nonneg hL₂ l).trans ?_
    have hc : 0 ≤ T.maxNodeNorm * (K₁ : ℝ) + (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂ := by
      positivity [T.maxNodeNorm_nonneg]
    exact (mul_le_mul_of_nonneg_left hdt_abs hc).trans hpred_half
  have hα_q_le : T.rowSumNorm1 * |dt| * (K₁ : ℝ) + T.rowSumNorm2 * dt ^ 2 * L₂ ≤
      T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂ := by
    rw [abs_of_pos hdt.1]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt.2 T.rowSumNorm1_nonneg)
        K₁.coe_nonneg)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_sq T.rowSumNorm2_nonneg) hL₂)
  have hα_imp_le : |dt| * (K₁ : ℝ) + |dt ^ 2 / 2| * L₂ ≤ 1 / 2 := by
    rw [abs_of_pos hdt.1, abs_div, abs_two, abs_pow, abs_of_pos hdt.1]
    exact (add_le_add (mul_le_mul_of_nonneg_right hdt.2 K₁.coe_nonneg)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdt_sq zero_le_two) hL₂)).trans
      hcorr_half
  have hM_q_within : ∀ t ∈ Set.Icc a b,
      ‖iteratedDerivWithin q (fun τ ↦ R₁ (y τ)) (Set.Icc a b) t‖ ≤ M_q := fun t ht ↦ by
    have hcd_q : ContDiffAt ℝ q (fun τ ↦ R₁ (y τ)) t :=
      (hg_cd.of_le (by exact_mod_cast le_max_right 5 q)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd_q ht]
    exact hM_q t ht
  have hLip₁_real : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ (K₁ : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hLip₁.dist_le_mul u v
  have hloc_step := norm_resolvedStep_local_error_le (k := k) hT0 hT_exp hTf hq hord hab ht₀_mem hj
    hdt1 K₁.coe_nonneg hL₂ hM₅0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hLip₁_real hLip₂ hκ_pred (hα_q_le.trans_lt hlim_lt) (hα_imp_le.trans_lt (by norm_num))
    (fun t _ ↦ hy_d t) (fun t _ ↦ hg_d t) (fun t _ ↦ hy₂_d t) (fun t _ ↦ hy₃_d t)
    (fun t _ ↦ hy₄_d t) hcont₅.continuousOn (fun t ht ↦ hM₅ t ht)
    (hg_cd.of_le (by exact_mod_cast le_max_right 5 q)).contDiffOn hM_q_within
  have hdef_eq : localTruncationDefect (resolvedStep T R₁ R₂ k)
      (TauCeti.flowOfLipschitz R₁ hLip₁) dt (y (m * dt)) =
      resolvedStep T R₁ R₂ k dt (y t₀) - y (t₀ + dt) := by
    rw [localTruncationDefect_apply]
    dsimp only [y, t₀]
    rw [show t₀ + dt = dt + m * dt by dsimp only [t₀]; ring, Flow.map_add]
  rw [hdef_eq]
  refine hloc_step.trans ?_
  have hC0_eq : (s : ℝ) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ s *
      (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 - 1 / 2)) = C₀ := by dsimp only [C₀]; norm_num
  have hC_star_le : C_quad / (1 - (T.rowSumNorm1 * |dt| * (K₁ : ℝ) +
      T.rowSumNorm2 * dt ^ 2 * L₂)) ≤ C_star :=
    div_le_div_of_nonneg_left hC_quad0 h1α_max (by linarith)
  have hβ_le : ((K₁ : ℝ) * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) /
      (1 - (|dt| * (K₁ : ℝ) + |dt ^ 2 / 2| * L₂)) ≤ β_max := by
    have hnum : (K₁ : ℝ) * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2) ≤
        (K₁ : ℝ) * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2) := by
      rw [abs_of_pos hdt.1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdt.2 hL₂) (by positivity [T.rowSumNorm2_nonneg]))
    have hnum0 : 0 ≤ (K₁ : ℝ) * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2) := by
      positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
    rw [div_le_iff₀ (by linarith)]
    dsimp only [β_max]; nlinarith
  have hpow_le : (((K₁ : ℝ) * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) /
        (1 - (|dt| * (K₁ : ℝ) + |dt ^ 2 / 2| * L₂))) ^ k *
        ((s : ℝ) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ s *
          (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 - 1 / 2)) +
         C_quad / (1 - (T.rowSumNorm1 * |dt| * (K₁ : ℝ) + T.rowSumNorm2 * dt ^ 2 * L₂))) ≤
      β_max ^ k * (C₀ + C_star) := by
    have hβ_lhs0 : 0 ≤ ((K₁ : ℝ) * (1 + T.rowSumNorm1) + |dt| * L₂ * (1 / 2 + T.rowSumNorm2)) /
        (1 - (|dt| * (K₁ : ℝ) + |dt ^ 2 / 2| * L₂)) := by
      have hden : 0 < 1 - (|dt| * (K₁ : ℝ) + |dt ^ 2 / 2| * L₂) := by linarith
      positivity [T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
    have hβ_max0 : 0 ≤ β_max := hβ_lhs0.trans hβ_le
    have hC0_nonneg : 0 ≤ C₀ := by dsimp only [C₀]; positivity [T.maxNodeNorm_nonneg]
    have hC_lhs0 : 0 ≤ (s : ℝ) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ s *
          (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 - 1 / 2)) +
        C_quad / (1 - (T.rowSumNorm1 * |dt| * (K₁ : ℝ) + T.rowSumNorm2 * dt ^ 2 * L₂)) := by
      rw [hC0_eq]
      exact add_nonneg hC0_nonneg (div_nonneg hC_quad0 (by linarith))
    exact mul_le_mul (pow_le_pow_left₀ hβ_lhs0 hβ_le k)
      (add_le_add hC0_eq.le hC_star_le) hC_lhs0 (pow_nonneg hβ_max0 k)
  rw [abs_of_pos hdt.1] at hC_star_le hpow_le ⊢
  exact mul_le_mul_of_nonneg_right (add_le_add hC_star_le hpow_le) (pow_nonneg hdt.1.le _)

/-- **Constructive global `O(dt ^ min(4 + k, q))` convergence along `TauCeti.flowOfLipschitz`**:
under uniform contraction step bounds on `(0, dt₀]` (`dt₀ ≤ 1`) and `C^{max(5, q)}` regularity with
derivative bounds `M₅, M_q` on the enlarged orbit domain, `resolvedStep` converges globally with
order `min(4 + k, q)` along `TauCeti.flowOfLipschitz R₁ hLip₁`. -/
theorem norm_hbpc_global_error_flowOfLipschitz_le [CompleteSpace E] [NeZero s]
    {T : TwoDerivTableau s} (hT0 : T.IsZeroInitialNode) (hT_exp : T.IsExplicitFirstStage)
    (hTf : T.IsTerminalUnitNode) {q k : ℕ} (hq : 1 ≤ q) (hord : T.HasQuadratureOrder q)
    {R₁ R₂ : E → E} {K₁ : NNReal} (hLip₁ : LipschitzWith K₁ R₁)
    (hR₁_cd : ContDiff ℝ (max 5 q) R₁) {L₂ dt₀ T_hor M₅ M_q : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : (T.maxNodeNorm * (K₁ : ℝ) +
      (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1)
    (x₀ : E)
    (hM₅ : ∀ t ∈ Set.Icc (-(dt₀ * T.maxNodeNorm)) (max T_hor 0 + dt₀ * T.maxNodeNorm),
      ‖iteratedDeriv 5 (fun τ ↦ TauCeti.flowOfLipschitz R₁ hLip₁ τ x₀) t‖ ≤ M₅)
    (hM_q : ∀ t ∈ Set.Icc (-(dt₀ * T.maxNodeNorm)) (max T_hor 0 + dt₀ * T.maxNodeNorm),
      ‖iteratedDeriv q (fun τ ↦ R₁ (TauCeti.flowOfLipschitz R₁ hLip₁ τ x₀)) t‖ ≤ M_q) :
    let C₀ := (s : ℝ) * (3 : ℝ) ^ s * (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 / 2))
    let C_quad := M_q * (T.maxNodeNorm ^ (q + 1) / (q.factorial : ℝ) +
      T.rowSumNorm1 * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
      T.rowSumNorm2 * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ))
    let C_star := C_quad / (1 - (T.rowSumNorm1 * dt₀ * (K₁ : ℝ) +
      T.rowSumNorm2 * dt₀ ^ 2 * L₂))
    let β_max := 2 * ((K₁ : ℝ) * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2))
    let C_loc := C_star + β_max ^ k * (C₀ + C_star)
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (y₀ : E) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 dt₀ → (n : ℝ) * dt ≤ T_hor →
      ‖(resolvedStep T R₁ R₂ k dt)^[n] y₀ - TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ +
          C_loc * dt ^ (min (4 + k) q) * gronwallEnvelope Λ (n * dt) := by
  intro C₀ C_quad C_star β_max C_loc
  have hLip₁_real : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ (K₁ : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hLip₁.dist_le_mul u v
  obtain ⟨Λ, hΛ0, hΛ_stab⟩ := norm_resolvedStep_sub_le (T := T) K₁.coe_nonneg hL₂ hdt₀.le
    hLip₁_real hLip₂ hpred_half hcorr_half k
  refine ⟨Λ, hΛ0, fun y₀ {dt} {n} hdt hnT ↦ ?_⟩
  let a : ℝ := -(dt₀ * T.maxNodeNorm)
  let b : ℝ := max T_hor 0 + dt₀ * T.maxNodeNorm
  have hmaxNode_ge : 1 ≤ T.maxNodeNorm := one_le_maxNodeNorm hTf
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨by
    have hpos : 0 ≤ dt₀ * T.maxNodeNorm := mul_nonneg hdt₀.le T.maxNodeNorm_nonneg
    linarith, by positivity [T.maxNodeNorm_nonneg]⟩
  have hM₅0 : 0 ≤ M₅ := (norm_nonneg _).trans (hM₅ 0 h0_mem)
  have hM_q0 : 0 ≤ M_q := (norm_nonneg _).trans (hM_q 0 h0_mem)
  have h1α_max : 0 < 1 - (T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂) :=
    sub_pos.mpr hlim_lt
  have hC_loc0 : 0 ≤ C_loc := by
    dsimp only [C_loc, C_star, C_quad, C₀, β_max]
    positivity [T.maxNodeNorm_nonneg, T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz R₁ hLip₁ t x₀
  have hy0 : y 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz R₁ hLip₁) x₀
  change ‖(resolvedStep T R₁ R₂ k dt)^[n] y₀ - y (n * dt)‖ ≤
    Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ +
      C_loc * dt ^ (min (4 + k) q) * gronwallEnvelope Λ (n * dt)
  rw [← hy0]
  refine norm_iterate_sub_le_gronwallEnvelope (Φ := resolvedStep T R₁ R₂ k)
    (φ := (TauCeti.flowOfLipschitz R₁ hLip₁ : ℝ → E → E)) (y := y)
    (p := min (4 + k) q) (n := n) y₀ hdt.1.le hΛ0 hC_loc0 (fun u v ↦ ?_) (fun m _ ↦ ?_)
    (fun m hm ↦ ?_)
  · have hdt_abs : |dt| ≤ dt₀ := (abs_of_pos hdt.1).symm ▸ hdt.2
    simpa [abs_of_pos hdt.1] using hΛ_stab hdt_abs u v
  · dsimp only [y]
    rw [show ((m : ℝ) + 1) * dt = dt + m * dt by ring, Flow.map_add]
  · exact hbpc_local_error_on_flow_le hT0 hT_exp hTf hq hord hLip₁ hR₁_cd hL₂ hLip₂ hR₂_eq
      hdt₀ hdt₀_one hpred_half hcorr_half hlim_lt x₀ hM₅ hM_q hdt hnT hm

/-- **Uniform `O(dt ^ min(4 + k, q))` global convergence along `TauCeti.flowOfLipschitz`**:
deriving compactness bounds automatically for any `C^{max(5, q)}` vector field on `[0, T_hor]`,
yielding uniform stability and error constants `(Λ, C)` across all `dt ∈ (0, dt₀]`. -/
theorem exists_hbpc_global_error_flowOfLipschitz_le [CompleteSpace E] [NeZero s]
    {T : TwoDerivTableau s} (hT0 : T.IsZeroInitialNode) (hT_exp : T.IsExplicitFirstStage)
    (hTf : T.IsTerminalUnitNode) {q k : ℕ} (hq : 1 ≤ q) (hord : T.HasQuadratureOrder q)
    {R₁ R₂ : E → E} {K₁ : NNReal} (hLip₁ : LipschitzWith K₁ R₁)
    (hR₁_cd : ContDiff ℝ (max 5 q) R₁) {L₂ dt₀ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : (T.maxNodeNorm * (K₁ : ℝ) +
      (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1)
    (T_hor : ℝ) (x₀ : E) :
    ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∀ (y₀ : E) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 dt₀ → (n : ℝ) * dt ≤ T_hor →
      ‖(resolvedStep T R₁ R₂ k dt)^[n] y₀ - TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ + C * dt ^ (min (4 + k) q) := by
  let a : ℝ := -(dt₀ * T.maxNodeNorm)
  let b : ℝ := max T_hor 0 + dt₀ * T.maxNodeNorm
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz R₁ hLip₁ t x₀
  obtain ⟨_, hg_cd, _, _, _, _, _, hcont₅⟩ :=
    flowOfLipschitz_deriv_chain hLip₁ hR₁_cd (le_max_left 5 q) hR₂_eq x₀
  obtain ⟨M₅_raw, hM₅_raw⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hcont₅.continuousOn
  obtain ⟨M_q_raw, hM_q_raw⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hg_cd.continuous_iteratedDeriv q (by exact_mod_cast le_max_right 5 q)).continuousOn
  let M₅ : ℝ := max M₅_raw 0
  let M_q : ℝ := max M_q_raw 0
  obtain ⟨Λ, hΛ0, hglob⟩ := norm_hbpc_global_error_flowOfLipschitz_le hT0 hT_exp hTf hq hord
    hLip₁ hR₁_cd hL₂ hLip₂ hR₂_eq hdt₀ hdt₀_one hpred_half hcorr_half hlim_lt x₀
    (fun t ht ↦ (hM₅_raw t ht).trans (le_max_left _ _))
    (fun t ht ↦ (hM_q_raw t ht).trans (le_max_left _ _))
  let C₀ := (s : ℝ) * (3 : ℝ) ^ s * (M₅ * ((2 * T.maxNodeNorm) ^ 5 / 720) / (1 / 2))
  let C_quad := M_q * (T.maxNodeNorm ^ (q + 1) / (q.factorial : ℝ) +
    T.rowSumNorm1 * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
    T.rowSumNorm2 * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ))
  let C_star := C_quad / (1 - (T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂))
  let β_max := 2 * ((K₁ : ℝ) * (1 + T.rowSumNorm1) + dt₀ * L₂ * (1 / 2 + T.rowSumNorm2))
  let C_loc := C_star + β_max ^ k * (C₀ + C_star)
  have hM₅0 : 0 ≤ M₅ := le_max_right _ _
  have hM_q0 : 0 ≤ M_q := le_max_right _ _
  have h1α_max : 0 < 1 - (T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂) :=
    sub_pos.mpr hlim_lt
  have hC_loc0 : 0 ≤ C_loc := by
    dsimp only [C_loc, C_star, C_quad, C₀, β_max]
    positivity [T.maxNodeNorm_nonneg, T.rowSumNorm1_nonneg, T.rowSumNorm2_nonneg]
  refine ⟨Λ, C_loc * gronwallEnvelope Λ (max T_hor 0), hΛ0,
    mul_nonneg hC_loc0 (gronwallEnvelope_nonneg hΛ0 (le_max_right _ _)),
    fun y₀ {dt} {n} hdt hnT ↦ ?_⟩
  have hconv := hglob y₀ hdt hnT
  have hndt_le : (n : ℝ) * dt ≤ max T_hor 0 := hnT.trans (le_max_left _ _)
  have henv_le : gronwallEnvelope Λ (n * dt) ≤ gronwallEnvelope Λ (max T_hor 0) := by
    rcases hΛ0.eq_or_lt with rfl | hΛ_pos
    · simpa using hndt_le
    · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      refine div_le_div_of_nonneg_right ?_ hΛ0
      exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hndt_le hΛ0)) 1
  calc ‖(resolvedStep T R₁ R₂ k dt)^[n] y₀ - TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖
      ≤ Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ +
          C_loc * dt ^ (min (4 + k) q) * gronwallEnvelope Λ (n * dt) := hconv
    _ ≤ Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ +
          (C_loc * gronwallEnvelope Λ (max T_hor 0)) * dt ^ (min (4 + k) q) := by
        have hmul : C_loc * dt ^ (min (4 + k) q) * gronwallEnvelope Λ (n * dt) ≤
            C_loc * gronwallEnvelope Λ (max T_hor 0) * dt ^ (min (4 + k) q) := by
          rw [mul_assoc, mul_comm (dt ^ (min (4 + k) q)), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv_le hC_loc0)
            (pow_nonneg hdt.1.le _)
        linarith

end Convergence

/-! ### Nontrivial Tableau and ODE Witnesses -/

section Witnesses

/-- Two-stage fourth-order Hermite–Birkhoff tableau `(c = ![0, 1])` using the two-point
Hermite–Taylor quadrature weights on stage `1`. -/
def hermiteTwoStageTableau : TwoDerivTableau 2 where
  nodes := ![(0 : ℝ), 1]
  weights1 := Matrix.of ![![(0 : ℝ), 0], ![1 / 2, 1 / 2]]
  weights2 := Matrix.of ![![(0 : ℝ), 0], ![1 / 12, -(1 / 12)]]

/-- Positive and FSAL structural witness: `hermiteTwoStageTableau` has zero initial node, explicit
first stage, terminal unit node, and exact quadrature order `4`. -/
theorem witness_hermiteTwoStageTableau_order_four :
    hermiteTwoStageTableau.IsZeroInitialNode ∧
      hermiteTwoStageTableau.IsExplicitFirstStage ∧
      hermiteTwoStageTableau.IsTerminalUnitNode ∧
      hermiteTwoStageTableau.HasQuadratureOrder 4 := by
  refine ⟨rfl, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl, fun l k hk ↦ ?_⟩
  · fin_cases j <;> simp [hermiteTwoStageTableau]
  · fin_cases j <;> simp [hermiteTwoStageTableau]
  · fin_cases l <;> interval_cases k <;>
      simp [hermiteTwoStageTableau, Fin.sum_univ_two] <;> norm_num

/-- Sharpness witness: `hermiteTwoStageTableau` fails two-derivative quadrature order `5` at
stage `1` (`1/2 - 4/12 = 1/6 ≠ 1/5`). -/
theorem witness_not_hermiteTwoStageTableau_order_five :
    ¬ hermiteTwoStageTableau.HasQuadratureOrder 5 := fun h ↦ by
  have h4 := h 1 4 (by omega)
  simp [hermiteTwoStageTableau, Fin.sum_univ_two] at h4
  norm_num at h4

/-- Concrete scalar ODE witness: on `y' = y`, `y'' = y` (`R₁ = R₂ = id`), one step of
`hermiteTwoStageTableau` at `dt = 1 / 2` satisfies the order-5 predictor / fourth-order Padé
rational advance `(1 + 1/4 + 1/48) / (1 - 1/4 + 1/48) * w₀ = (61 / 37) * w₀` for every
initial state `w₀ : ℝ` and correction count `k = 0`. -/
theorem witness_hermiteTwoStage_resolvedStep_exp (w₀ : ℝ) :
    resolvedStep hermiteTwoStageTableau (id : ℝ → ℝ) (id : ℝ → ℝ) 0 (1 / 2) w₀ =
      (61 / 37 : ℝ) * w₀ := by
  have hLip : ∀ u v : ℝ, ‖(id : ℝ → ℝ) u - id v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u v ↦ by simp
  have hκ : ∀ l : Fin 2, ∀ hl : 0 < l.val,
      let lPrev : Fin 2 := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := hermiteTwoStageTableau.nodes l - hermiteTwoStageTableau.nodes lPrev
      |(Δc / 2) * (1 / 2 : ℝ)| * 1 + |(Δc ^ 2 / 6) * (1 / 2 : ℝ) ^ 2 / 2| * 1 < 1 := by
    intro l hl
    fin_cases l
    · exact absurd hl (Nat.lt_irrefl 0)
    · norm_num [hermiteTwoStageTableau]
  have hp := isHbpcPredictor_resolvedPredictor (T := hermiteTwoStageTableau) (dt := 1 / 2)
    zero_le_one zero_le_one hLip hLip hκ w₀
  rw [resolvedStep_def, resolvedCorrectorIter_zero]
  set w : Fin 2 → ℝ := resolvedPredictor hermiteTwoStageTableau (1 / 2) (id : ℝ → ℝ) id w₀
  have h0 : w 0 = w₀ := hp.1
  have h1 : w 1 = hermiteTwoPointMap
      ((hermiteTwoStageTableau.nodes 1 - hermiteTwoStageTableau.nodes 0) * (1 / 2))
      (w 0) (w 0) (w 0) (w 1) (w 1) := hp.2 1 Nat.zero_lt_one
  have hc : hermiteTwoStageTableau.nodes 1 - hermiteTwoStageTableau.nodes 0 = 1 := by
    simp [hermiteTwoStageTableau]
  rw [hermiteTwoPointMap_def, hc, h0] at h1
  change w 1 = (61 / 37 : ℝ) * w₀
  norm_num at h1
  linarith

end Witnesses

end HermiteBirkhoff
