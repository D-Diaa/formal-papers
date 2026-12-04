module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real Riccati Barriers and Concave Euclidean Tent Cutoffs

This module provides the (under standard Lean axioms) analytic ingredients for the Fabes–Stroock /
Nash $G$-functional
near-diagonal heat-kernel lower bound and ball exit scale bound:

1. Elementary real inequalities: $\sinh u \ge u$, a pointwise logarithmic Dirichlet comparison
   inequality, a right-Dini Riccati barrier theorem, and vanishing second differences of convex
   semigroup overlap curves.
2. The concave Euclidean tent cutoff `ProbabilityTheory.tentCutoff`, its exact $L^2$ mass scaling,
   and its global Dirichlet energy bound $\mathcal{E}_{\mathbb{R}^d}(\varphi, \varphi) \le
   C_E r^d / \Phi_{\beta, \alpha}(r)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary Real Analysis and Riccati Barrier Lemmas -/

section RealHelpers

/-- Elementary hyperbolic sine lower bound $u \le \sinh u$ for all $u \ge 0$. -/
theorem sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  let f : ℝ → ℝ := fun x ↦ (Real.exp x - Real.exp (-x)) / 2 - x
  have hderiv : ∀ x : ℝ, HasDerivAt f ((Real.exp x + Real.exp (-x)) / 2 - 1) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      have hc := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2)
        ((Real.exp x + Real.exp (-x)) / 2) x := by
      have hd := ((Real.hasDerivAt_exp x).sub h1).div_const 2
      rwa [sub_neg_eq_add] at hd
    exact h2.sub (hasDerivAt_id x)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by
        rw [(hderiv x).deriv]
        linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)])
  have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  rw [hf0] at hle
  rw [Real.sinh_eq]
  dsimp only [f] at hle
  linarith

/-- Elementary concave logarithm lower bound with quadratic remainder: for $A, B \ge \eta > 0$,
$(A - B)/B - (A - B)^2/\eta^2 \le \log A - \log B$. -/
theorem log_sub_log_ge_sub_div_sub_sq {A B η : ℝ} (hη : 0 < η) (hA : η ≤ A) (hB : η ≤ B) :
    (A - B) / B - (A - B) ^ 2 / η ^ 2 ≤ Real.log A - Real.log B := by
  have hA0 : 0 < A := hη.trans_le hA
  have hB0 : 0 < B := hη.trans_le hB
  have hlog : Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos (div_pos hB0 hA0)
  rw [Real.log_div hB0.ne' hA0.ne'] at hlog
  have hstep1 : (A - B) / A ≤ Real.log A - Real.log B := by
    have h1 : (A - B) / A = 1 - B / A := by field_simp [hA0.ne']
    linarith
  have hstep2 : (A - B) / B - (A - B) ^ 2 / (A * B) = (A - B) / A := by
    field_simp [hA0.ne', hB0.ne']; ring
  have hrem : (A - B) ^ 2 / (A * B) ≤ (A - B) ^ 2 / η ^ 2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hη 2) ?_
    rw [sq]; exact mul_le_mul hA hB hη.le hA0.le
  linarith

/-- Pointwise logarithmic Dirichlet comparison inequality for $a, b \ge 0$ and $A, B > 0$:
$\frac{1}{2}\min(a, b)^2 (\log A - \log B)^2 \le -(a^2/A - b^2/B)(A - B) + 2(a - b)^2$. -/
theorem pointwise_log_dirichlet_ineq {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 < A) (hB : 0 < B) :
    (1 / 2 : ℝ) * min a b ^ 2 * (Real.log A - Real.log B) ^ 2 ≤
      -(a ^ 2 / A - b ^ 2 / B) * (A - B) + 2 * (a - b) ^ 2 := by
  have hord : ∀ {a₁ b₁ A₁ B₁ : ℝ}, 0 ≤ a₁ → 0 ≤ b₁ → 0 < A₁ → 0 < B₁ → B₁ ≤ A₁ →
      (1 / 2 : ℝ) * min a₁ b₁ ^ 2 * (Real.log A₁ - Real.log B₁) ^ 2 ≤
        -(a₁ ^ 2 / A₁ - b₁ ^ 2 / B₁) * (A₁ - B₁) + 2 * (a₁ - b₁) ^ 2 := by
    intro a₁ b₁ A₁ B₁ ha₁ hb₁ hA₁ hB₁ hBA
    have hAB_pos : 0 < A₁ + B₁ := add_pos hA₁ hB₁
    have hid : -(a₁ ^ 2 / A₁ - b₁ ^ 2 / B₁) * (A₁ - B₁) + 2 * (a₁ - b₁) ^ 2 =
        ((A₁ + B₁) / A₁) * (a₁ - 2 * A₁ * b₁ / (A₁ + B₁)) ^ 2 +
          b₁ ^ 2 * (A₁ - B₁) ^ 2 / (B₁ * (A₁ + B₁)) := by
      field_simp [hA₁.ne', hB₁.ne', hAB_pos.ne']; ring
    have hterm1 : 0 ≤ ((A₁ + B₁) / A₁) * (a₁ - 2 * A₁ * b₁ / (A₁ + B₁)) ^ 2 :=
      mul_nonneg (div_nonneg hAB_pos.le hA₁.le) (sq_nonneg _)
    have hmin_sq : min a₁ b₁ ^ 2 ≤ b₁ ^ 2 :=
      pow_le_pow_left₀ (le_min ha₁ hb₁) (min_le_right a₁ b₁) 2
    have hlog_bd : (1 / 2 : ℝ) * (Real.log A₁ - Real.log B₁) ^ 2 ≤
        (A₁ - B₁) ^ 2 / (B₁ * (A₁ + B₁)) := by
      let u : ℝ := Real.log (A₁ / B₁) / 2
      have hratio_ge : 1 ≤ A₁ / B₁ := (one_le_div hB₁).mpr hBA
      have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hratio_ge) (by norm_num)
      have h2u : 2 * u = Real.log (A₁ / B₁) := by dsimp only [u]; ring
      have hexp2u : Real.exp (2 * u) = A₁ / B₁ := by
        rw [h2u, Real.exp_log (div_pos hA₁ hB₁)]
      have hA_eq : A₁ = B₁ * Real.exp (2 * u) := by
        rw [hexp2u, mul_div_cancel₀ _ hB₁.ne']
      have hlog_eq : Real.log A₁ - Real.log B₁ = 2 * u := by
        rw [← Real.log_div hA₁.ne' hB₁.ne', h2u]
      have hsinh_bd : 2 * u * Real.exp u ≤ Real.exp (2 * u) - 1 := by
        have hs := sinh_ge_self hu
        rw [Real.sinh_eq] at hs
        have h1 : 2 * u ≤ Real.exp u - Real.exp (-u) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
        have h3 : (Real.exp u - Real.exp (-u)) * Real.exp u = Real.exp (2 * u) - 1 := by
          rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, two_mul]
        linarith
      have hsq_bd : 4 * u ^ 2 * Real.exp (2 * u) ≤ (Real.exp (2 * u) - 1) ^ 2 := by
        have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.exp_pos u).le) hsinh_bd 2
        have h2 : (2 * u * Real.exp u) ^ 2 = 4 * u ^ 2 * Real.exp (2 * u) := by
          rw [mul_pow, mul_pow, sq (Real.exp u), ← Real.exp_add, two_mul]; ring
        linarith
      have h1le : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
      have hden_pos : 0 < Real.exp (2 * u) + 1 := by linarith
      have hfrac : 2 * u ^ 2 ≤ (Real.exp (2 * u) - 1) ^ 2 / (Real.exp (2 * u) + 1) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith [sq_nonneg u]
      have hrhs_eq : (A₁ - B₁) ^ 2 / (B₁ * (A₁ + B₁)) =
          (Real.exp (2 * u) - 1) ^ 2 / (Real.exp (2 * u) + 1) := by
        rw [hA_eq]; field_simp [hB₁.ne', hden_pos.ne']
      rw [hlog_eq, hrhs_eq]
      linarith
    calc (1 / 2 : ℝ) * min a₁ b₁ ^ 2 * (Real.log A₁ - Real.log B₁) ^ 2
        = min a₁ b₁ ^ 2 * ((1 / 2 : ℝ) * (Real.log A₁ - Real.log B₁) ^ 2) := by ring
      _ ≤ b₁ ^ 2 * ((A₁ - B₁) ^ 2 / (B₁ * (A₁ + B₁))) :=
          mul_le_mul hmin_sq hlog_bd (by positivity) (sq_nonneg b₁)
      _ = b₁ ^ 2 * (A₁ - B₁) ^ 2 / (B₁ * (A₁ + B₁)) := by ring
      _ ≤ -(a₁ ^ 2 / A₁ - b₁ ^ 2 / B₁) * (A₁ - B₁) + 2 * (a₁ - b₁) ^ 2 := by linarith
  rcases le_total B A with hBA | hAB
  · exact hord ha hb hA hB hBA
  · have h := hord hb ha hB hA hAB
    rw [min_comm] at h
    have h1 : (Real.log B - Real.log A) ^ 2 = (Real.log A - Real.log B) ^ 2 := by ring
    have h2 : -(b ^ 2 / B - a ^ 2 / A) * (B - A) + 2 * (b - a) ^ 2 =
        -(a ^ 2 / A - b ^ 2 / B) * (A - B) + 2 * (a - b) ^ 2 := by ring
    rwa [h1, h2] at h

/-- Elementary right-Dini Riccati barrier theorem on $[t_0, t_1]$: if $G$ is continuous on
$[t_0, t_1]$ and whenever $G(s) < L_0 - M_0$ ($s \in (t_0, t_1)$) its right difference quotients
eventually exceed $b' (L_0 - G(s))^2$ for every $b' \in (0, a)$, then
$G(t_1) \ge L_0 - \max(M_0, 2 / (a (t_1 - t_0)))$. -/
theorem riccati_barrier_lower {G : ℝ → ℝ} {t₀ t₁ a L₀ M₀ : ℝ}
    (ht : t₀ < t₁) (ha : 0 < a) (hM₀ : 0 ≤ M₀)
    (hG_cont : ContinuousOn G (Icc t₀ t₁))
    (hdini : ∀ s ∈ Ioo t₀ t₁, G s < L₀ - M₀ → ∀ b' ∈ Ioo 0 a,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), b' * (L₀ - G s) ^ 2 < (G (s + h) - G s) / h) :
    L₀ - max M₀ (2 / (a * (t₁ - t₀))) ≤ G t₁ := by
  by_contra hlt
  push Not at hlt
  let M : ℝ := max M₀ (2 / (a * (t₁ - t₀)))
  have hM_ge1 : M₀ ≤ M := le_max_left _ _
  have hM_ge2 : 2 / (a * (t₁ - t₀)) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge2
  let Δ : ℝ := L₀ - G t₁
  have hΔ_gt : M < Δ := by dsimp only [Δ, M]; linarith
  let Δ' : ℝ := (Δ + M) / 2
  have hΔ'_gt : M < Δ' := by dsimp only [Δ']; linarith
  have hΔ'_lt : Δ' < Δ := by dsimp only [Δ']; linarith
  have hΔ'_pos : 0 < Δ' := hM_pos.trans hΔ'_gt
  let b : ℝ := (2 / 3 : ℝ) * a
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let s_star : ℝ := t₁ - (b * Δ')⁻¹
  have hs_lt : s_star < t₁ := by
    dsimp only [s_star]; linarith [inv_pos.mpr (mul_pos hb_pos hΔ'_pos)]
  have hs_gt : t₀ < s_star := by
    have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht
    have hprod : 1 < b * Δ' * (t₁ - t₀) := by
      have h1 : 2 / (a * (t₁ - t₀)) < Δ' := hM_ge2.trans_lt hΔ'_gt
      have h2 : 2 < a * (t₁ - t₀) * Δ' := by
        have h3 := mul_lt_mul_of_pos_left h1 (mul_pos ha hdt)
        rwa [mul_div_cancel₀ _ (mul_pos ha hdt).ne'] at h3
      dsimp only [b]; linarith
    have hinv_lt : (b * Δ')⁻¹ < t₁ - t₀ := by
      rw [inv_lt_comm₀ (mul_pos hb_pos hΔ'_pos) hdt, inv_lt_iff_one_lt_mul₀' hdt]
      linarith
    dsimp only [s_star]; linarith
  let B : ℝ → ℝ := fun s ↦ L₀ - (b * (s - s_star))⁻¹
  have hB_t1 : B t₁ = L₀ - Δ' := by
    dsimp only [B, s_star]
    rw [sub_sub_cancel]; field_simp [hb_pos.ne', hΔ'_pos.ne']
  have hG_lt_B1 : G t₁ < B t₁ := by rw [hB_t1]; dsimp only [Δ] at hΔ'_lt; linarith
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hG_cont
  let m_G : ℝ := G x_min
  let C_hi : ℝ := max 1 (L₀ - m_G + 1)
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ₁ : ℝ := min ((t₁ - s_star) / 2) (b * C_hi)⁻¹
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (inv_pos.mpr (mul_pos hb_pos hC_hi_pos))
  let s₁ : ℝ := s_star + δ₁
  have hs₁_gt : s_star < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < t₁ := by
    have hle : δ₁ ≤ (t₁ - s_star) / 2 := min_le_left _ _
    dsimp only [s₁]; linarith
  have hB_s1_lt : B s₁ < G s₁ := by
    have hle : δ₁ ≤ (b * C_hi)⁻¹ := min_le_right _ _
    have hmul : b * (s₁ - s_star) ≤ C_hi⁻¹ := by
      have h1 : s₁ - s_star = δ₁ := by dsimp only [s₁]; ring
      rw [h1]
      calc b * δ₁ ≤ b * (b * C_hi)⁻¹ := mul_le_mul_of_nonneg_left hle hb_pos.le
        _ = C_hi⁻¹ := by field_simp [hb_pos.ne', hC_hi_pos.ne']
    have hinv : C_hi ≤ (b * (s₁ - s_star))⁻¹ := by
      rw [← inv_inv C_hi]
      exact inv_anti₀ (mul_pos hb_pos (sub_pos.mpr hs₁_gt)) hmul
    have hGs1 : m_G ≤ G s₁ := hx_min ⟨(hs_gt.trans hs₁_gt).le, hs₁_lt.le⟩
    have hCge : L₀ - m_G + 1 ≤ C_hi := le_max_right _ _
    dsimp only [B]; linarith
  have hB_cont : ContinuousOn B (Icc s₁ t₁) := by
    refine continuousOn_const.sub (ContinuousOn.inv₀ ?_ fun s hs ↦ ?_)
    · exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    · exact (mul_pos hb_pos (by linarith [hs.1])).ne'
  have hG_cont1 : ContinuousOn G (Icc s₁ t₁) :=
    hG_cont.mono (Icc_subset_Icc (hs_gt.trans hs₁_gt).le le_rfl)
  let S : Set ℝ := {s ∈ Icc s₁ t₁ | B s ≤ G s}
  have hS_ne : S.Nonempty := ⟨s₁, ⟨le_rfl, hs₁_lt.le⟩, hB_s1_lt.le⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have heq : S = Icc s₁ t₁ ∩ (fun s ↦ G s - B s) ⁻¹' Ici 0 := by
      ext s; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
    rw [heq]
    exact (hG_cont1.sub hB_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t_star : ℝ := sSup S
  have ht_mem : t_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht_lt1 : t_star < t₁ := lt_of_le_of_ne ht_mem.1.2 fun heq ↦ by
    have h1 := ht_mem.2; rw [heq] at h1; linarith
  have ht_gt0 : t₀ < t_star := (hs_gt.trans hs₁_gt).trans_le ht_mem.1.1
  have ht_gt_s : s_star < t_star := hs₁_gt.trans_le ht_mem.1.1
  have hG_lt_B_right : ∀ s ∈ Ioc t_star t₁, G s < B s := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hmem : s ∈ S := ⟨⟨ht_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
    linarith [le_csSup hS_bdd hmem, hs.1]
  have hG_eq_B : G t_star = B t_star := by
    refine le_antisymm ?_ ht_mem.2
    have hseq : Tendsto (fun n : ℕ ↦ t_star + (t₁ - t_star) / (n + 2 : ℝ)) atTop
        (nhdsWithin t_star (Icc s₁ t₁)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ⟨?_, ?_⟩⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (t₁ - t_star) / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using tendsto_const_nhds.add h0
      · have : (0 : ℝ) < (t₁ - t_star) / (n + 2 : ℝ) := by positivity
        linarith [ht_mem.1.1]
      · have h1 : (t₁ - t_star) / (n + 2 : ℝ) ≤ t₁ - t_star :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    exact le_of_tendsto_of_tendsto ((hG_cont1 t_star ht_mem.1).tendsto.comp hseq)
      ((hB_cont t_star ht_mem.1).tendsto.comp hseq) (Eventually.of_forall fun n ↦ by
        refine (hG_lt_B_right _ ⟨?_, ?_⟩).le
        · have : (0 : ℝ) < (t₁ - t_star) / (n + 2 : ℝ) := by positivity
          linarith
        · have h1 : (t₁ - t_star) / (n + 2 : ℝ) ≤ t₁ - t_star :=
            div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith)
  have hG_lt_M0 : G t_star < L₀ - M₀ := by
    have hB_lt : B t_star < B t₁ := by
      dsimp only [B]
      have h1 : b * (t_star - s_star) < b * (t₁ - s_star) :=
        mul_lt_mul_of_pos_left (by linarith) hb_pos
      have h2 := inv_strictAnti₀ (mul_pos hb_pos (sub_pos.mpr ht_gt_s)) h1
      linarith
    rw [hG_eq_B]; linarith [hB_t1, hM_ge1.trans_lt hΔ'_gt]
  have hev := hdini t_star ⟨ht_gt0, ht_lt1⟩ hG_lt_M0 ((3 / 4 : ℝ) * a)
    ⟨by positivity, by linarith⟩
  have hwin : ∀ᶠ h in nhdsWithin 0 (Ioi 0), h ∈ Ioo 0 (t₁ - t_star) :=
    Ioo_mem_nhdsGT (sub_pos.mpr ht_lt1)
  obtain ⟨h, hh_dini, hh_mem⟩ := (hev.and hwin).exists
  have hGt_lt : G (t_star + h) < B (t_star + h) :=
    hG_lt_B_right (t_star + h) ⟨by linarith [hh_mem.1], by linarith [hh_mem.2]⟩
  have hquot_lt : (G (t_star + h) - G t_star) / h < (B (t_star + h) - B t_star) / h :=
    div_lt_div_of_pos_right (by linarith) hh_mem.1
  have hB_diff : (B (t_star + h) - B t_star) / h =
      (b * (t_star - s_star) * (t_star + h - s_star))⁻¹ := by
    have hd1 : 0 < t_star - s_star := sub_pos.mpr ht_gt_s
    have hd2 : 0 < t_star + h - s_star := by linarith [hh_mem.1]
    dsimp only [B]
    field_simp [hb_pos.ne', hd1.ne', hd2.ne', hh_mem.1.ne']; ring
  have hB_le : (B (t_star + h) - B t_star) / h ≤ b * (L₀ - G t_star) ^ 2 := by
    rw [hB_diff, hG_eq_B]
    have hd1 : 0 < t_star - s_star := sub_pos.mpr ht_gt_s
    have h1 : b * (L₀ - B t_star) ^ 2 = (b * (t_star - s_star) * (t_star - s_star))⁻¹ := by
      dsimp only [B]; field_simp [hb_pos.ne', hd1.ne']; ring
    rw [h1]
    refine inv_anti₀ (mul_pos (mul_pos hb_pos hd1) hd1) ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hh_mem.1]) (mul_pos hb_pos hd1).le
  have hpos_sq : 0 < (L₀ - G t_star) ^ 2 := by
    have : 0 < L₀ - G t_star := by linarith
    positivity
  have h34_gt : b * (L₀ - G t_star) ^ 2 < (3 / 4 : ℝ) * a * (L₀ - G t_star) ^ 2 := by
    dsimp only [b]; nlinarith
  linarith

/-- For any convex function $q$ on $[0, \infty)$ and any $s > 0$, the rescaled forward second
difference $h^{-1}(q(s + 2h) - 2q(s + h) + q(s))$ vanishes as $h \downarrow 0$. -/
theorem convex_secant_diff_tendsto_zero {q : ℝ → ℝ} (hq : ConvexOn ℝ (Ici 0) q)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (q (s + 2 * h) - 2 * q (s + h) + q s))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let m : ℝ → ℝ := fun δ ↦ (q (s + δ) - q s) / δ
  have hm_mono : MonotoneOn m (Ioi 0) := by
    intro δ₁ (hδ₁ : 0 < δ₁) δ₂ (hδ₂ : 0 < δ₂) hle
    have hsec := hq.secant_mono (hs.le : s ∈ Ici 0) (by change 0 ≤ s + δ₁; linarith)
      (by change 0 ≤ s + δ₂; linarith) (by linarith) (by linarith) (by linarith)
    simpa only [m, add_sub_cancel_left] using hsec
  have hm_lb : ∀ δ > 0, (q s - q 0) / s ≤ m δ := fun δ hδ ↦ by
    have hsec := hq.slope_mono_adjacent (le_rfl : (0 : ℝ) ∈ Ici 0)
      (by change 0 ≤ s + δ; linarith) hs (by linarith)
    simpa only [m, sub_zero, add_sub_cancel_left] using hsec
  have hS_ne : (m '' Ioi 0).Nonempty := ⟨m 1, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddBelow (m '' Ioi 0) :=
    ⟨(q s - q 0) / s, by rintro _ ⟨δ, hδ, rfl⟩; exact hm_lb δ hδ⟩
  let L : ℝ := sInf (m '' Ioi 0)
  have hm_lim : Tendsto m (nhdsWithin 0 (Ioi 0)) (nhds L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨δ₀, hδ₀, rfl⟩, hδ₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : L < L + ε)
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    have hge : L ≤ m δ := csInf_le hS_bdd ⟨δ, hδ.1, rfl⟩
    have hle : m δ ≤ m δ₀ := hm_mono hδ.1 hδ₀ hδ.2.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h2_tend : Tendsto (fun h : ℝ ↦ 2 * h) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun h : ℝ ↦ 2 * h) (nhds 0) (nhds (2 * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      change (0 : ℝ) < 2 * h; positivity
  have hm2_lim : Tendsto (fun h : ℝ ↦ m (2 * h)) (nhdsWithin 0 (Ioi 0)) (nhds L) :=
    hm_lim.comp h2_tend
  have hdiff_lim : Tendsto (fun h : ℝ ↦ 2 * m (2 * h) - 2 * m h)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [sub_self] using (hm2_lim.const_mul 2).sub (hm_lim.const_mul 2)
  refine hdiff_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp only [m]
  field_simp [hh.ne']; ring

end RealHelpers

/-! ### 2. Concave Euclidean Tent Cutoff and Global Dirichlet Energy Bound -/

section TentCutoff

variable {d : ℕ}

/-- Concave piecewise-linear radial tent cutoff $\varphi_{y_0, r}(z) := \max(0, 1 - 2\|z - y_0\|/r)$
supported in $\overline{B}(y_0, r/2) \subseteq B(y_0, r)$. -/
noncomputable def tentCutoff (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (1 - 2 * ‖z - y₀‖ / r)

/-- Definitional unfolding of `tentCutoff`. -/
lemma tentCutoff_def (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    tentCutoff y₀ r z = max 0 (1 - 2 * ‖z - y₀‖ / r) := rfl

/-- Evaluation of `tentCutoff` at the center $y_0$. -/
@[simp] lemma tentCutoff_self (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    tentCutoff y₀ r y₀ = 1 := by
  simp [tentCutoff_def]

/-- Nonnegativity of `tentCutoff`. -/
lemma tentCutoff_nonneg (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentCutoff y₀ r z := le_max_left _ _

/-- Upper bound $\varphi_{y_0, r}(z) \le 1$ for $r > 0$. -/
lemma tentCutoff_le_one (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin d)) : tentCutoff y₀ r z ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ 2 * ‖z - y₀‖ / r := by positivity
  linarith

/-- Vanishing of `tentCutoff` outside the open half-ball $B(y_0, r/2)$. -/
@[simp] lemma tentCutoff_eq_zero_of_ge (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : r / 2 ≤ ‖z - y₀‖) : tentCutoff y₀ r z = 0 := by
  refine max_eq_left ?_
  have h1 : 1 ≤ 2 * ‖z - y₀‖ / r := by rw [le_div_iff₀ hr]; linarith
  linarith

/-- Lower bound $\varphi_{y_0, r}(z) \ge 1/4$ on $B(y_0, 3r/8)$. -/
lemma tentCutoff_ge_quarter (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball y₀ (3 * r / 8)) :
    (1 / 4 : ℝ) ≤ tentCutoff y₀ r z := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  refine le_trans ?_ (le_max_right 0 _)
  have h1 : 2 * ‖z - y₀‖ / r ≤ 3 / 4 := by rw [div_le_iff₀ hr]; linarith
  linarith

/-- Global $(2/r)$-Lipschitz continuity of `tentCutoff y₀ r` for $r > 0$. -/
theorem lipschitzWith_tentCutoff (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (2 / r)) (tentCutoff y₀ r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  have h1 : |max (0 : ℝ) (1 - 2 * ‖x - y₀‖ / r) - max 0 (1 - 2 * ‖y - y₀‖ / r)| ≤
      |(1 - 2 * ‖x - y₀‖ / r) - (1 - 2 * ‖y - y₀‖ / r)| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
  have h2 : (1 - 2 * ‖x - y₀‖ / r) - (1 - 2 * ‖y - y₀‖ / r) =
      (2 / r) * (‖y - y₀‖ - ‖x - y₀‖) := by ring
  rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / r)] at h1
  have h3 : |‖y - y₀‖ - ‖x - y₀‖| ≤ ‖x - y‖ := by
    have h4 := abs_norm_sub_norm_le (y - y₀) (x - y₀)
    have h5 : (y - y₀) - (x - y₀) = -(x - y) := by abel
    rwa [h5, norm_neg] at h4
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- Topological support inclusion $\mathrm{tsupport}(\varphi_{y_0, r}) \subseteq
\overline{B}(y_0, r/2)$. -/
theorem tsupport_tentCutoff_subset (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    tsupport (tentCutoff y₀ r) ⊆ Metric.closedBall y₀ (r / 2) := by
  refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
  by_contra hnot
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  exact hz (tentCutoff_eq_zero_of_ge y₀ hr hnot.le)

/-- Compact support of `tentCutoff y₀ r` for $r > 0$. -/
theorem hasCompactSupport_tentCutoff (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (tentCutoff y₀ r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (r / 2))
    (subset_closure.trans (tsupport_tentCutoff_subset y₀ hr))

/-- Concavity along line segments: $\min(\varphi(x), \varphi(y)) \le \varphi(x + t(y - x))$
for all $t \in [0, 1]$ and $r > 0$. -/
theorem tentCutoff_segment_ge_min (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (x y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (tentCutoff y₀ r x) (tentCutoff y₀ r y) ≤ tentCutoff y₀ r (x + t • (y - x)) := by
  have hseg : x + t • (y - x) - y₀ = (1 - t) • (x - y₀) + t • (y - y₀) := by
    rw [smul_sub, smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  have hnorm : ‖x + t • (y - x) - y₀‖ ≤ (1 - t) * ‖x - y₀‖ + t * ‖y - y₀‖ := by
    rw [hseg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
  have hlin : (1 - t) * (1 - 2 * ‖x - y₀‖ / r) + t * (1 - 2 * ‖y - y₀‖ / r) ≤
      1 - 2 * ‖x + t • (y - x) - y₀‖ / r := by
    have h1 : 2 * ‖x + t • (y - x) - y₀‖ / r ≤
        (1 - t) * (2 * ‖x - y₀‖ / r) + t * (2 * ‖y - y₀‖ / r) := by
      have h2 := mul_le_mul_of_nonneg_left hnorm (by positivity : (0 : ℝ) ≤ 2 / r)
      have h3 : (2 / r) * ((1 - t) * ‖x - y₀‖ + t * ‖y - y₀‖) =
          (1 - t) * (2 * ‖x - y₀‖ / r) + t * (2 * ‖y - y₀‖ / r) := by ring
      have h4 : (2 / r) * ‖x + t • (y - x) - y₀‖ = 2 * ‖x + t • (y - x) - y₀‖ / r := by ring
      linarith
    linarith
  have hmin_eq : min (tentCutoff y₀ r x) (tentCutoff y₀ r y) =
      max 0 (min (1 - 2 * ‖x - y₀‖ / r) (1 - 2 * ‖y - y₀‖ / r)) := by
    dsimp only [tentCutoff]; exact (max_min_distrib_left 0 _ _).symm
  rw [hmin_eq]
  refine max_le_max_left 0 (le_trans ?_ hlin)
  have h1 : min (1 - 2 * ‖x - y₀‖ / r) (1 - 2 * ‖y - y₀‖ / r) =
      (1 - t) * min (1 - 2 * ‖x - y₀‖ / r) (1 - 2 * ‖y - y₀‖ / r) +
        t * min (1 - 2 * ‖x - y₀‖ / r) (1 - 2 * ‖y - y₀‖ / r) := by ring
  rw [h1]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)

/-- Unit-scale squared $L^2$ mass $C_\varphi(d) := \int \varphi_{0, 1}(x)^2\,\mathrm{d}x$
of `tentCutoff`. -/
noncomputable def tentCutoffMass (d : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), tentCutoff 0 1 x ^ 2

/-- Definitional unfolding of `tentCutoffMass`. -/
lemma tentCutoffMass_def (d : ℕ) :
    tentCutoffMass d = ∫ x : EuclideanSpace ℝ (Fin d), tentCutoff 0 1 x ^ 2 := rfl

/-- Strict positivity of `tentCutoffMass d`. -/
theorem tentCutoffMass_pos (d : ℕ) : 0 < tentCutoffMass d := by
  let B0 : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (3 / 8)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ tentCutoff 0 1 x ^ 2) volume :=
    ((lipschitzWith_tentCutoff (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).continuous.pow 2)
      |>.integrable_of_hasCompactSupport
      ((hasCompactSupport_tentCutoff (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).comp_left
        (zero_pow two_ne_zero))
  have hball_le : ∫ x in B0, ((1 / 16 : ℝ)) ≤ ∫ x in B0, tentCutoff 0 1 x ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      hint.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    have hq := tentCutoff_ge_quarter (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
      (by simpa only [B0, mul_one] using hx)
    nlinarith
  have hset_le : ∫ x in B0, tentCutoff 0 1 x ^ 2 ≤ tentCutoffMass d :=
    setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  rw [setIntegral_const, smul_eq_mul] at hball_le
  have hmeas_pos : 0 < volume.real B0 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hprod : 0 < volume.real B0 * (1 / 16 : ℝ) := by positivity
  linarith

/-- Exact scaling of the squared $L^2$ mass of `tentCutoff` on $B(y_0, r)$:
$\int_{B(y_0, r)} \varphi_{y_0, r}(x)^2\,\mathrm{d}x = C_\varphi(d)\,r^d$. -/
theorem integral_tentCutoff_sq_ball (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∫ x in Metric.ball y₀ r, tentCutoff y₀ r x ^ 2 = tentCutoffMass d * r ^ d := by
  have hzero : ∀ x ∉ Metric.ball y₀ r, tentCutoff y₀ r x ^ 2 = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    rw [tentCutoff_eq_zero_of_ge y₀ hr (by linarith), zero_pow two_ne_zero]
  have hball_eq : ∫ x in Metric.ball y₀ r, tentCutoff y₀ r x ^ 2 =
      ∫ x, tentCutoff y₀ r x ^ 2 := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball y₀ r
    · exact Set.indicator_of_mem hx _
    · dsimp only; rw [Set.indicator_of_notMem hx, hzero x hx]
  rw [hball_eq]
  have hshift : ∫ x, tentCutoff y₀ r x ^ 2 =
      ∫ u : EuclideanSpace ℝ (Fin d), tentCutoff (0 : EuclideanSpace ℝ (Fin d)) r u ^ 2 := by
    rw [← integral_add_left_eq_self (fun x ↦ tentCutoff y₀ r x ^ 2) y₀]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [tentCutoff_def, add_sub_cancel_left, sub_zero]
  rw [hshift]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ tentCutoff (0 : EuclideanSpace ℝ (Fin d)) r z ^ 2) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
  have hscale_pt : (fun u : EuclideanSpace ℝ (Fin d) ↦
      tentCutoff (0 : EuclideanSpace ℝ (Fin d)) r (r • u) ^ 2) =
      fun u ↦ tentCutoff (0 : EuclideanSpace ℝ (Fin d)) 1 u ^ 2 := by
    ext u
    simp only [tentCutoff_def, sub_zero, norm_smul, Real.norm_of_nonneg hr.le, div_one]
    have : 2 * (r * ‖u‖) / r = 2 * ‖u‖ := by field_simp [hr.ne']
    rw [this]
  rw [hscale_pt] at hsc
  have hrd_ne : r ^ d ≠ 0 := (pow_pos hr d).ne'
  dsimp only [tentCutoffMass]
  rw [hsc]
  field_simp [hrd_ne]

/-- Auxiliary non-negative integral comparison: any Bochner integral of a nonnegative function is
bounded above by the real value of its `ENNReal.ofReal` Lebesgue integral. -/
private lemma integral_le_toReal_lintegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  by_cases hi : Integrable f μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf),
      ENNReal.toReal_ofReal (integral_nonneg hf)]
  · rw [integral_undef hi]
    exact ENNReal.toReal_nonneg

/-- Auxiliary Tonelli additivity for three measurable nonnegative kernels, kept abstract to prevent
kernel unfolding of concrete jump integrands during elaboration. -/
private lemma lintegral_lintegral_add3 {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {f₁ f₂ f₃ : E → E → ℝ≥0∞}
    (hf₁ : Measurable (Function.uncurry f₁)) (hf₂ : Measurable (Function.uncurry f₂)) :
    ∫⁻ x, ∫⁻ y, (f₁ x y + f₂ x y + f₃ x y) ∂μ ∂μ =
      (∫⁻ x, ∫⁻ y, f₁ x y ∂μ ∂μ) + (∫⁻ x, ∫⁻ y, f₂ x y ∂μ ∂μ) +
        (∫⁻ x, ∫⁻ y, f₃ x y ∂μ ∂μ) := by
  have hinner : ∀ x, ∫⁻ y, (f₁ x y + f₂ x y + f₃ x y) ∂μ =
      (∫⁻ y, f₁ x y ∂μ) + (∫⁻ y, f₂ x y ∂μ) + (∫⁻ y, f₃ x y ∂μ) := fun x ↦ by
    have hm1 : Measurable (fun y ↦ f₁ x y) := hf₁.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun y ↦ f₂ x y) := hf₂.comp (measurable_const.prodMk measurable_id)
    have hm12 : Measurable (fun y ↦ f₁ x y + f₂ x y) := hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1]
  simp_rw [hinner]
  have ho1 : Measurable (fun x ↦ ∫⁻ y, f₁ x y ∂μ) := hf₁.lintegral_prod_right'
  have ho2 : Measurable (fun x ↦ ∫⁻ y, f₂ x y ∂μ) := hf₂.lintegral_prod_right'
  have ho12 : Measurable (fun x ↦ (∫⁻ y, f₁ x y ∂μ) + ∫⁻ y, f₂ x y ∂μ) := ho1.add ho2
  rw [lintegral_add_left ho12, lintegral_add_left ho1]

/-- Global Dirichlet energy bound for `tentCutoff`: there exists $C_E > 0$ depending only on the
admissible jump kernel such that $\mathcal{E}_{\mathbb{R}^d}(\varphi_{y_0, r}, \varphi_{y_0, r})
\le C_E r^d / \Phi_{\beta, \alpha}(r)$ for all $r > 0$ and $y_0 \in \mathbb{R}^d$. -/
theorem exists_tentCutoff_dirichletForm_le {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_E > 0, ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (tentCutoff y₀ r) (tentCutoff y₀ r) ≤
        C_E * r ^ d / stableLikeScale β α r := by
  obtain ⟨C_J, hC_J, htail⟩ := exists_jumpKernel_tail_le hadm
  obtain ⟨C_M, hC_M, hsq⟩ := exists_jumpKernel_sq_moment_le hadm
  let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hωd : 0 < ωd := measureReal_unitBall_pos d
  let C_E : ℝ := 4 * C_M * ωd * (3 / 2 : ℝ) ^ d + 2 * C_J * ωd * (1 / 2 : ℝ) ^ d
  have hC_E : 0 < C_E := by positivity
  refine ⟨C_E, hC_E, fun r hr y₀ ↦ ?_⟩
  let φ := tentCutoff y₀ r
  let J := stableLikeJumpKernel β α ψ κ
  let H : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall y₀ (r / 2)
  let B3 : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall y₀ (3 * r / 2)
  have hΦ : 0 < stableLikeScale β α r := stableLikeScale_pos β α hr
  have hJ_nn : ∀ x y, 0 ≤ J x y :=
    stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, J x y = J y x :=
    stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm
  have hJ_meas : Measurable (Function.uncurry J) :=
    measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff
  have hlip := lipschitzWith_tentCutoff y₀ hr
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
  let G₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦
    if ‖y - x‖ ≤ r ∧ ‖x - y₀‖ ≤ 3 * r / 2 then (4 / r ^ 2) * ‖y - x‖ ^ 2 * J x y else 0
  let G₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦
    if r < ‖y - x‖ ∧ ‖x - y₀‖ ≤ r / 2 then J x y else 0
  let G₃ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦ G₂ y x
  have hpt : ∀ x y, (φ x - φ y) * (φ x - φ y) * J x y ≤ G₁ x y + G₂ x y + G₃ x y := fun x y ↦ by
    have hG₁_nn : 0 ≤ G₁ x y := by
      dsimp only [G₁]
      split_ifs
      · exact mul_nonneg (by positivity) (hJ_nn x y)
      · exact le_rfl
    have hG₂_nn : 0 ≤ G₂ x y := by
      dsimp only [G₂]
      split_ifs
      · exact hJ_nn x y
      · exact le_rfl
    have hG₃_nn : 0 ≤ G₃ x y := by
      dsimp only [G₃, G₂]
      split_ifs
      · exact hJ_nn y x
      · exact le_rfl
    by_cases hxy : ‖y - x‖ ≤ r
    · by_cases hx3 : ‖x - y₀‖ ≤ 3 * r / 2
      · have hdiff : |φ x - φ y| ≤ (2 / r) * ‖y - x‖ := by
          have h1 := hlip.dist_le_mul x y
          rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm,
            norm_sub_rev] at h1
          exact h1
        have hsq_diff : (φ x - φ y) * (φ x - φ y) ≤ (4 / r ^ 2) * ‖y - x‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          rw [sq_abs] at h1
          have h2 : ((2 / r) * ‖y - x‖) ^ 2 = (4 / r ^ 2) * ‖y - x‖ ^ 2 := by ring
          nlinarith
        have hle1 : (φ x - φ y) * (φ x - φ y) * J x y ≤ G₁ x y := by
          have hc : ‖y - x‖ ≤ r ∧ ‖x - y₀‖ ≤ 3 * r / 2 := ⟨hxy, hx3⟩
          dsimp only [G₁]; simp only [hc, and_self, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right hsq_diff (hJ_nn x y)
        linarith
      · push Not at hx3
        have hx0 : φ x = 0 := tentCutoff_eq_zero_of_ge y₀ hr (by linarith)
        have hy_gt : r / 2 ≤ ‖y - y₀‖ := by
          have htri : ‖x - y₀‖ ≤ ‖y - x‖ + ‖y - y₀‖ := by
            have : x - y₀ = -(y - x) + (y - y₀) := by abel
            rw [this]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
          linarith
        have hy0 : φ y = 0 := tentCutoff_eq_zero_of_ge y₀ hr hy_gt
        rw [hx0, hy0, sub_self, zero_mul, zero_mul]
        linarith
    · push Not at hxy
      have hsq1 : (φ x - φ y) * (φ x - φ y) ≤ 1 := by
        have h1 : |φ x - φ y| ≤ 1 := abs_le.mpr
          ⟨by linarith [tentCutoff_nonneg y₀ r x, tentCutoff_le_one y₀ hr y],
           by linarith [tentCutoff_nonneg y₀ r y, tentCutoff_le_one y₀ hr x]⟩
        nlinarith [sq_abs (φ x - φ y), pow_le_pow_left₀ (abs_nonneg _) h1 2]
      by_cases hxH : ‖x - y₀‖ ≤ r / 2
      · have hle2 : (φ x - φ y) * (φ x - φ y) * J x y ≤ G₂ x y := by
          dsimp only [G₂]; simp only [hxy, hxH, and_self, ↓reduceIte]
          exact mul_le_of_le_one_left (hJ_nn x y) hsq1
        linarith
      · by_cases hyH : ‖y - y₀‖ ≤ r / 2
        · have hle3 : (φ x - φ y) * (φ x - φ y) * J x y ≤ G₃ x y := by
            have hxy' : r < ‖x - y‖ := by rwa [norm_sub_rev]
            dsimp only [G₃, G₂]; simp only [hxy', hyH, and_self, ↓reduceIte, hJ_symm y x]
            exact mul_le_of_le_one_left (hJ_nn x y) hsq1
          linarith
        · push Not at hxH hyH
          have hx0 : φ x = 0 := tentCutoff_eq_zero_of_ge y₀ hr hxH.le
          have hy0 : φ y = 0 := tentCutoff_eq_zero_of_ge y₀ hr hyH.le
          rw [hx0, hy0, sub_self, zero_mul, zero_mul]
          linarith
  have hB3_vol : volume.real B3 = ωd * (3 / 2 : ℝ) ^ d * r ^ d := by
    dsimp only [B3, ωd]
    have hball_eq : volume (Metric.closedBall y₀ (3 * r / 2)) =
        volume (Metric.ball y₀ (3 * r / 2)) :=
      Measure.addHaar_closedBall_eq_addHaar_ball volume y₀ (3 * r / 2)
    have hr3 : 0 < 3 * r / 2 := by positivity
    rw [Measure.real, hball_eq, ← Measure.real, measureReal_ball_euclidean hr3 y₀,
      show (3 * r / 2 : ℝ) = (3 / 2 : ℝ) * r by ring, mul_pow]
    ring
  have hH_vol : volume.real H = ωd * (1 / 2 : ℝ) ^ d * r ^ d := by
    dsimp only [H, ωd]
    have hball_eq : volume (Metric.closedBall y₀ (r / 2)) = volume (Metric.ball y₀ (r / 2)) :=
      Measure.addHaar_closedBall_eq_addHaar_ball volume y₀ (r / 2)
    have hr2 : 0 < r / 2 := by positivity
    rw [Measure.real, hball_eq, ← Measure.real, measureReal_ball_euclidean hr2 y₀,
      show (r / 2 : ℝ) = (1 / 2 : ℝ) * r by ring, mul_pow]
    ring
  have hI1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₁ x y) ≤
      ENNReal.ofReal (4 * C_M * ωd * (3 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) := by
    have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (G₁ x y) ≤
        B3.indicator (fun _ ↦ ENNReal.ofReal (4 * C_M / stableLikeScale β α r)) x := fun x ↦ by
      by_cases hx : x ∈ B3
      · rw [Set.indicator_of_mem hx]
        have hx' : ‖x - y₀‖ ≤ 3 * r / 2 := by
          simpa only [B3, Metric.mem_closedBall, dist_eq_norm] using hx
        have hG1_eq : (fun y ↦ ENNReal.ofReal (G₁ x y)) =
            (Metric.closedBall x r).indicator
              (fun y ↦ ENNReal.ofReal ((4 / r ^ 2) * (‖y - x‖ ^ 2 * J x y))) := by
          ext y; dsimp only [G₁]
          by_cases hy : y ∈ Metric.closedBall x r
          · rw [Set.indicator_of_mem hy]
            have hy' : ‖y - x‖ ≤ r := by
              simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
            simp only [hy', hx', and_self, ↓reduceIte]; congr 1; ring
          · rw [Set.indicator_of_notMem hy]
            have hy' : ¬ ‖y - x‖ ≤ r := by
              simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
            simp only [hy', false_and, ↓reduceIte, ENNReal.ofReal_zero]
        rw [hG1_eq, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        have hsqx := hsq r hr x
        rw [← ofReal_integral_eq_lintegral_ofReal (hsqx.1.const_mul (4 / r ^ 2))
          (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hJ_nn x y)))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        calc (4 / r ^ 2) * ∫ y in Metric.closedBall x r, ‖y - x‖ ^ 2 * J x y
            ≤ (4 / r ^ 2) * (C_M * r ^ 2 / stableLikeScale β α r) :=
              mul_le_mul_of_nonneg_left hsqx.2 (by positivity)
          _ = 4 * C_M / stableLikeScale β α r := by field_simp [hr.ne']
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬ ‖x - y₀‖ ≤ 3 * r / 2 := by
          simpa only [B3, Metric.mem_closedBall, dist_eq_norm] using hx
        have h0 : ∀ y, ENNReal.ofReal (G₁ x y) = 0 := fun y ↦ by
          dsimp only [G₁]; simp only [hx', and_false, ↓reduceIte, ENNReal.ofReal_zero]
        simp_rw [h0, lintegral_zero]; exact le_rfl
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₁ x y)
        ≤ ∫⁻ x, B3.indicator (fun _ ↦ ENNReal.ofReal (4 * C_M / stableLikeScale β α r)) x :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (4 * C_M / stableLikeScale β α r) * volume B3 := by
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      _ = ENNReal.ofReal (4 * C_M * ωd * (3 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) := by
          rw [← ENNReal.ofReal_toReal Metric.isBounded_closedBall.measure_lt_top.ne,
            ← ENNReal.ofReal_mul (by positivity)]
          change ENNReal.ofReal (4 * C_M / stableLikeScale β α r * volume.real B3) = _
          rw [hB3_vol]; congr 1; ring
  have hI2 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₂ x y) ≤
      ENNReal.ofReal (C_J * ωd * (1 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) := by
    have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (G₂ x y) ≤
        H.indicator (fun _ ↦ ENNReal.ofReal (C_J / stableLikeScale β α r)) x := fun x ↦ by
      by_cases hx : x ∈ H
      · rw [Set.indicator_of_mem hx]
        have hx' : ‖x - y₀‖ ≤ r / 2 := by
          simpa only [H, Metric.mem_closedBall, dist_eq_norm] using hx
        have hG2_eq : (fun y ↦ ENNReal.ofReal (G₂ x y)) =
            (Metric.closedBall x r)ᶜ.indicator (fun y ↦ ENNReal.ofReal (J x y)) := by
          ext y; dsimp only [G₂]
          by_cases hy : y ∈ (Metric.closedBall x r)ᶜ
          · rw [Set.indicator_of_mem hy]
            have hy' : r < ‖y - x‖ := by
              simpa only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] using hy
            simp only [hy', hx', and_self, ↓reduceIte]
          · rw [Set.indicator_of_notMem hy]
            have hy' : ¬ r < ‖y - x‖ := by
              simpa only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le,
                not_lt] using hy
            simp only [hy', false_and, ↓reduceIte, ENNReal.ofReal_zero]
        rw [hG2_eq, lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
        have htx := htail r hr x
        rw [← ofReal_integral_eq_lintegral_ofReal htx.1 (ae_of_all _ fun y ↦ hJ_nn x y)]
        exact ENNReal.ofReal_le_ofReal htx.2
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬ ‖x - y₀‖ ≤ r / 2 := by
          simpa only [H, Metric.mem_closedBall, dist_eq_norm] using hx
        have h0 : ∀ y, ENNReal.ofReal (G₂ x y) = 0 := fun y ↦ by
          dsimp only [G₂]; simp only [hx', and_false, ↓reduceIte, ENNReal.ofReal_zero]
        simp_rw [h0, lintegral_zero]; exact le_rfl
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₂ x y)
        ≤ ∫⁻ x, H.indicator (fun _ ↦ ENNReal.ofReal (C_J / stableLikeScale β α r)) x :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (C_J / stableLikeScale β α r) * volume H := by
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      _ = ENNReal.ofReal (C_J * ωd * (1 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) := by
          rw [← ENNReal.ofReal_toReal Metric.isBounded_closedBall.measure_lt_top.ne,
            ← ENNReal.ofReal_mul (by positivity)]
          change ENNReal.ofReal (C_J / stableLikeScale β α r * volume.real H) = _
          rw [hH_vol]; congr 1; ring
  have hG2_meas : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (G₂ x y)) := by
    have hset : MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r < ‖p.2 - p.1‖ ∧ ‖p.1 - y₀‖ ≤ r / 2} :=
      (measurableSet_lt measurable_const (continuous_snd.sub continuous_fst).norm.measurable).inter
        (measurableSet_le (continuous_fst.sub continuous_const).norm.measurable measurable_const)
    exact ENNReal.measurable_ofReal.comp (Measurable.ite hset hJ_meas measurable_const)
  have hI3 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₃ x y) ≤
      ENNReal.ofReal (C_J * ωd * (1 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) := by
    have hG3_meas : AEMeasurable (Function.uncurry fun x y ↦ ENNReal.ofReal (G₃ x y))
        (volume.prod volume) := (hG2_meas.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hG3_meas]
    exact hI2
  have hsum_bd : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((φ x - φ y) * (φ x - φ y) * J x y) ≤
      ENNReal.ofReal (C_E * r ^ d / stableLikeScale β α r) := by
    have hG1_m : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (G₁ x y)) := by
      have hset : MeasurableSet
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            ‖p.2 - p.1‖ ≤ r ∧ ‖p.1 - y₀‖ ≤ 3 * r / 2} :=
        (measurableSet_le (continuous_snd.sub continuous_fst).norm.measurable
          measurable_const).inter
          (measurableSet_le (continuous_fst.sub continuous_const).norm.measurable measurable_const)
      have hbody : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (4 / r ^ 2) * ‖p.2 - p.1‖ ^ 2 * J p.1 p.2) :=
        (measurable_const.mul
          ((continuous_snd.sub continuous_fst).norm.measurable.pow_const 2)).mul hJ_meas
      exact ENNReal.measurable_ofReal.comp (Measurable.ite hset hbody measurable_const)
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((φ x - φ y) * (φ x - φ y) * J x y)
        ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (G₁ x y) + ENNReal.ofReal (G₂ x y) +
            ENNReal.ofReal (G₃ x y)) := by
          refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
          exact (ENNReal.ofReal_le_ofReal (hpt x y)).trans
            (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
      _ = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₁ x y)) +
            (∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₂ x y)) +
            (∫⁻ x, ∫⁻ y, ENNReal.ofReal (G₃ x y)) :=
          lintegral_lintegral_add3 (f₁ := fun x y ↦ ENNReal.ofReal (G₁ x y))
            (f₂ := fun x y ↦ ENNReal.ofReal (G₂ x y))
            (f₃ := fun x y ↦ ENNReal.ofReal (G₃ x y)) hG1_m hG2_meas
      _ ≤ ENNReal.ofReal (4 * C_M * ωd * (3 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) +
            ENNReal.ofReal (C_J * ωd * (1 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) +
            ENNReal.ofReal (C_J * ωd * (1 / 2 : ℝ) ^ d * r ^ d / stableLikeScale β α r) :=
          add_le_add (add_le_add hI1 hI2) hI3
      _ = ENNReal.ofReal (C_E * r ^ d / stableLikeScale β α r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_E]; ring
  rw [nonlocalEuclideanDirichletForm_def, setIntegral_univ]
  have houter_nn : ∀ x, 0 ≤ ∫ y, (φ x - φ y) * (φ x - φ y) * J x y := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (mul_self_nonneg _) (hJ_nn x y)
  have h1 : ∫ x, ∫ y in Set.univ, (φ x - φ y) * (φ x - φ y) * J x y =
      ∫ x, ∫ y, (φ x - φ y) * (φ x - φ y) * J x y := by simp_rw [setIntegral_univ]
  rw [h1]
  calc ∫ x, ∫ y, (φ x - φ y) * (φ x - φ y) * J x y
      ≤ (∫⁻ x, ENNReal.ofReal (∫ y, (φ x - φ y) * (φ x - φ y) * J x y)).toReal :=
        integral_le_toReal_lintegral houter_nn
    _ ≤ (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((φ x - φ y) * (φ x - φ y) * J x y)).toReal := by
        refine ENNReal.toReal_mono (hsum_bd.trans_lt ENNReal.ofReal_lt_top).ne
          (lintegral_mono fun x ↦ ?_)
        by_cases hi : Integrable (fun y ↦ (φ x - φ y) * (φ x - φ y) * J x y) volume
        · rw [ofReal_integral_eq_lintegral_ofReal hi
            (ae_of_all _ fun y ↦ mul_nonneg (mul_self_nonneg _) (hJ_nn x y))]
        · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
    _ ≤ (ENNReal.ofReal (C_E * r ^ d / stableLikeScale β α r)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_bd
    _ = C_E * r ^ d / stableLikeScale β α r := ENNReal.toReal_ofReal (by positivity)

end TentCutoff

end ProbabilityTheory
