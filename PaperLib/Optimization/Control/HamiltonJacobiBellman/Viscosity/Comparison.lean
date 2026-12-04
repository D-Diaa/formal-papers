module

public import PaperLib.Optimization.Control.HamiltonJacobiBellman.Viscosity.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Kružkov–Crandall–Lions HJB Comparison, Verification, and 2D Benchmark

Comparison principle, global uniqueness, classical feedback verification, and concrete
non-degenerate two-dimensional benchmark witnesses for the terminal-value Hamilton–Jacobi–Bellman
equation on `EuclideanSpace ℝ (Fin d) × [t₀, T]`:

1. Kružkov–Crandall–Lions variable-doubling comparison principle on unbounded Euclidean space
   (`OptimalControl.terminalHJB_comparison`) and global uniqueness of `OptimalControl.bolzaValue`
   among bounded viscosity solutions (`OptimalControl.eq_bolzaValue_of_isTerminalHJBSol`).
2. Classical verification theorem and optimal feedback synthesis along Carathéodory trajectories
   (`OptimalControl.bolzaCostFun_eq_of_feedback_argmax`).
3. Non-degenerate two-dimensional (`d = 2`) benchmark verifying `IsBolzaRegularOn`
   (`OptimalControl.isBolzaRegularOn_hjbWitness2D`), computing the exact non-constant closed-form
   value function (`OptimalControl.bolzaValue_hjbWitness2D_eq`,
   `OptimalControl.bolzaValue_hjbWitness2D_nonconstant`), and exhibiting smooth functions matching
   the terminal datum that fail the supersolution or subsolution inequalities
   (`OptimalControl.not_isTerminalHJBSupersol_hjbWitness2D_sub`,
   `OptimalControl.not_isTerminalHJBSubsol_hjbWitness2D_add`).

## Main declarations

* `OptimalControl.terminalHJB_comparison`, `OptimalControl.eq_bolzaValue_of_isTerminalHJBSol`,
  `OptimalControl.bolzaCostFun_eq_of_feedback_argmax`.
* `OptimalControl.WitnessState2D`, `OptimalControl.hjbWitness2DF`, `OptimalControl.hjbWitness2DG`,
  `OptimalControl.hjbWitness2DL`, `OptimalControl.hjbWitness2DW`, `OptimalControl.hjbWitness2DA`,
  `OptimalControl.isBolzaRegularOn_hjbWitness2D`, `OptimalControl.bolzaValue_hjbWitness2D_eq`,
  `OptimalControl.bolzaValue_hjbWitness2D_nonconstant`,
  `OptimalControl.not_isTerminalHJBSupersol_hjbWitness2D_sub`,
  `OptimalControl.not_isTerminalHJBSubsol_hjbWitness2D_add`.
-/

@[expose] public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped Gradient NNReal Topology

namespace OptimalControl

private lemma abs_csSup_image_sub_le {U : Type*} {A : Set U} (hA : A.Nonempty)
    {φ₁ φ₂ : U → ℝ} (hb₁ : BddAbove (φ₁ '' A)) (hb₂ : BddAbove (φ₂ '' A)) {C : ℝ}
    (hle : ∀ a ∈ A, |φ₁ a - φ₂ a| ≤ C) :
    |sSup (φ₁ '' A) - sSup (φ₂ '' A)| ≤ C := by
  have hC : 0 ≤ C := let ⟨a, ha⟩ := hA; (abs_nonneg _).trans (hle a ha)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h : sSup (φ₂ '' A) ≤ sSup (φ₁ '' A) + C := by
      refine csSup_le (hA.image φ₂) ?_
      rintro _ ⟨a, ha, rfl⟩
      linarith [le_csSup hb₁ ⟨a, ha, rfl⟩, (abs_le.mp (hle a ha)).1]
    linarith
  · have h : sSup (φ₁ '' A) ≤ sSup (φ₂ '' A) + C := by
      refine csSup_le (hA.image φ₁) ?_
      rintro _ ⟨a, ha, rfl⟩
      linarith [le_csSup hb₂ ⟨a, ha, rfl⟩, (abs_le.mp (hle a ha)).2]
    linarith

/-! ### Section 4: Theorem 2 — Kružkov–Crandall–Lions comparison and global uniqueness -/

section ComparisonAndUniqueness

variable {d : ℕ} {U : Type*} [TopologicalSpace U]

private lemma bellmanHamiltonian_uc_time_on_box
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (R P t_nu γ : ℝ) (hγ : 0 < γ) :
    ∃ μ > 0, ∀ y p : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ R → ‖p‖ ≤ P →
      ∀ s ∈ Icc t_nu T, ∀ τ ∈ Icc t_nu T, |s - τ| < μ →
        |bellmanHamiltonian f L A y p τ - bellmanHamiltonian f L A y p s| < γ := by
  let K_R : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (max R 0)
  have hK_R : IsCompact K_R := isCompact_closedBall 0 (max R 0)
  obtain ⟨μ_L, hμ_L, hL_osc⟩ := compact_prod_time_uniform_osc hK_R hA_comp (t₁ := t_nu) (t₂ := T)
    (Φ := fun y a s ↦ -L y a s) hreg.continuous_L.neg (by positivity : 0 < γ / 4)
  have hP_pos : 0 < max P 0 + 1 := by positivity
  let f_vec : EuclideanSpace ℝ (Fin d) → U → ℝ → Fin d → ℝ := fun y a s i ↦ f y a s i
  have hf_norm_osc : ∃ μ_f > 0, ∀ y ∈ K_R, ∀ a ∈ A, ∀ s ∈ Icc t_nu T, ∀ τ ∈ Icc t_nu T,
      |s - τ| < μ_f → ‖f y a τ - f y a s‖ ≤ γ / (4 * (max P 0 + 1)) := by
    have h_coord : ∀ i : Fin d, ∃ μ_i > 0, ∀ y ∈ K_R, ∀ a ∈ A,
        ∀ s ∈ Icc t_nu T, ∀ τ ∈ Icc t_nu T, |s - τ| < μ_i →
          |f y a τ i - f y a s i| < γ / (4 * (max P 0 + 1) * (d + 1)) := fun i ↦ by
      have hcont_i : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U × ℝ ↦ f q.1 q.2.1 q.2.2 i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hreg.continuous_f
      obtain ⟨μ_i, hμ_i, hosc⟩ := compact_prod_time_uniform_osc hK_R hA_comp (t₁ := t_nu) (t₂ := T)
        (Φ := fun y a s ↦ f y a s i) hcont_i
        (by positivity : 0 < γ / (4 * (max P 0 + 1) * (d + 1)))
      exact ⟨μ_i, hμ_i, fun y hy a ha s hs τ hτ hdist ↦
        hosc y hy a ha τ hτ s hs (by rwa [abs_sub_comm])⟩
    choose μ_fun hμ_pos hμ_spec using h_coord
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨1, zero_lt_one, fun y _ a _ s _ τ _ _ ↦ ?_⟩
      have hz : f y a τ - f y a s = 0 := by ext i; exact Fin.elim0 i
      rw [hz, norm_zero]; positivity
    · let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty μ_fun
      have hμ_min : 0 < μ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ_pos i
      refine ⟨μ_min, hμ_min, fun y hy a ha s hs τ hτ hdist ↦ ?_⟩
      have h_each : ∀ i : Fin d, |f y a τ i - f y a s i| ≤ γ / (4 * (max P 0 + 1) * (d + 1)) :=
        fun i ↦ (hμ_spec i y hy a ha s hs τ hτ
          (hdist.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))).le
      have hnorm_sq : ‖f y a τ - f y a s‖ ^ 2 ≤ (γ / (4 * (max P 0 + 1))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖(f y a τ - f y a s) i‖ ^ 2
          _ = ∑ i : Fin d, |f y a τ i - f y a s i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin d, (γ / (4 * (max P 0 + 1) * (d + 1))) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                sq_le_sq' (by linarith [abs_nonneg (f y a τ i - f y a s i),
                  show 0 ≤ γ / (4 * (max P 0 + 1) * (d + 1)) by positivity]) (h_each i)
          _ = (d : ℝ) * (γ / (4 * (max P 0 + 1) * (d + 1))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (d + 1 : ℝ) ^ 2 * (γ / (4 * (max P 0 + 1) * (d + 1))) ^ 2 := by
              have hle : (d : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = (γ / (4 * (max P 0 + 1))) ^ 2 := by
              have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hd1]
      exact Real.le_sqrt_of_sq_le hnorm_sq |>.trans_eq
        (Real.sqrt_sq (by positivity))
  obtain ⟨μ_f, hμ_f, hf_osc⟩ := hf_norm_osc
  refine ⟨min μ_L μ_f, lt_min hμ_L hμ_f, fun y p hyR hpP s hs τ hτ hdist ↦ ?_⟩
  have hyK : y ∈ K_R := by rw [mem_closedBall, dist_zero_right]; exact hyR.trans (le_max_left R 0)
  have hsub : |bellmanHamiltonian f L A y p τ - bellmanHamiltonian f L A y p s| ≤
      γ / 4 + γ / 4 := by
    refine abs_csSup_image_sub_le hA
      (bddAbove_bellmanHamiltonian_image_of_isCompact
        hA_comp hreg.continuous_f hreg.continuous_L y p τ)
      (bddAbove_bellmanHamiltonian_image_of_isCompact
        hA_comp hreg.continuous_f hreg.continuous_L y p s)
      fun a ha ↦ ?_
    have hd_L : |(-L y a τ) - (-L y a s)| < γ / 4 :=
      hL_osc y hyK a ha τ hτ s hs (by rw [abs_sub_comm]; exact hdist.trans_le (min_le_left _ _))
    have hd_f : ‖f y a τ - f y a s‖ ≤ γ / (4 * (max P 0 + 1)) :=
      hf_osc y hyK a ha s hs τ hτ (hdist.trans_le (min_le_right _ _))
    have h_inner : |inner ℝ p (f y a τ) - inner ℝ p (f y a s)| ≤ γ / 4 := by
      rw [← inner_sub_right]
      calc |inner ℝ p (f y a τ - f y a s)|
        _ ≤ ‖p‖ * ‖f y a τ - f y a s‖ := abs_real_inner_le_norm _ _
        _ ≤ (max P 0 + 1) * (γ / (4 * (max P 0 + 1))) :=
            mul_le_mul (hpP.trans (le_add_of_le_of_nonneg (le_max_left P 0) zero_le_one))
              hd_f (norm_nonneg _) (by positivity)
        _ = γ / 4 := by field_simp [hP_pos.ne']
    have hdiff : (-L y a τ - inner ℝ p (f y a τ)) - (-L y a s - inner ℝ p (f y a s)) =
        ((-L y a τ) - (-L y a s)) - (inner ℝ p (f y a τ) - inner ℝ p (f y a s)) := by ring
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add hd_L.le h_inner)
  exact lt_of_le_of_lt hsub (by linarith)

private lemma neg_quad_sub_hasGradientAt {d : ℕ} (x_hat y_hat : EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (_hδ : δ ≠ 0) :
    HasGradientAt (fun y ↦ -(‖x_hat - y‖ ^ 2 / (2 * δ)) - ε * ‖y‖ ^ 2)
      ((1 / δ) • (x_hat - y_hat) - (2 * ε) • y_hat) y_hat := by
  have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(‖y - x_hat‖ ^ 2 / (2 * δ)))
      ((1 / δ) • (x_hat - y_hat)) y_hat := by
    have hg0 := ((TauCeti.hasGradientAt_norm_sq_sub x_hat y_hat).hasFDerivAt.const_mul
      (1 / (2 * δ))).neg.hasGradientAt
    have h_eq : (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (-((1 / (2 * δ)) • toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • (y_hat - x_hat)))) =
        (1 / δ) • (x_hat - y_hat) := by
      rw [map_neg, ← map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
        show x_hat - y_hat = -(y_hat - x_hat) by abel, smul_neg, ← neg_smul, neg_smul]
      congr 1; field_simp
    exact (h_eq ▸ hg0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)
  have h1' : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(‖x_hat - y‖ ^ 2 / (2 * δ)))
      ((1 / δ) • (x_hat - y_hat)) y_hat :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp only [norm_sub_rev])
  have h2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(ε * ‖y‖ ^ 2))
      (-((2 * ε) • y_hat)) y_hat := by
    have hg0 :=
      (TauCeti.hasGradientAt_mul_norm_sq_add (2 * ε) 0 y_hat).hasFDerivAt.neg.hasGradientAt
    have h_grad_eq : (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (-(toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 * ε) • y_hat))) = -((2 * ε) • y_hat) := by
      rw [map_neg, LinearIsometryEquiv.symm_apply_apply]
    exact (h_grad_eq ▸ hg0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)
  have hsum : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      -(‖x_hat - y‖ ^ 2 / (2 * δ)) + -(ε * ‖y‖ ^ 2))
      ((1 / δ) • (x_hat - y_hat) + -((2 * ε) • y_hat)) y_hat := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact h1'.hasFDerivAt.add h2.hasFDerivAt
  have hsum_eq : (1 / δ) • (x_hat - y_hat) + -((2 * ε) • y_hat) =
      (1 / δ) • (x_hat - y_hat) - (2 * ε) • y_hat := (sub_eq_add_neg _ _).symm
  exact (hsum_eq ▸ hsum).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (sub_eq_add_neg _ _).symm)

private lemma pos_quad_add_hasGradientAt {d : ℕ} (y_hat x_hat : EuclideanSpace ℝ (Fin d))
    (δ ε : ℝ) (hδ : δ ≠ 0) :
    HasGradientAt (fun x ↦ ‖x - y_hat‖ ^ 2 / (2 * δ) + ε * ‖x‖ ^ 2)
      ((1 / δ) • (x_hat - y_hat) + (2 * ε) • x_hat) x_hat := by
  have h1 : HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - y_hat‖ ^ 2 / (2 * δ))
      ((1 / δ) • (x_hat - y_hat)) x_hat := by
    have hg0 := ((TauCeti.hasGradientAt_norm_sq_sub y_hat x_hat).hasFDerivAt.const_mul
      (1 / (2 * δ))).hasGradientAt
    have h1' : (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((1 / (2 * δ)) • toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • (x_hat - y_hat))) =
        (1 / δ) • (x_hat - y_hat) := by
      rw [← map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
      congr 1; field_simp [hδ]
    exact (h1' ▸ hg0).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; ring)
  have h2 : HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ε * ‖x‖ ^ 2)
      ((2 * ε) • x_hat) x_hat :=
    (TauCeti.hasGradientAt_mul_norm_sq_add (2 * ε) 0 x_hat).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring)
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact h1.hasFDerivAt.add h2.hasFDerivAt

private lemma sq_lt_of_le_four_mul_and_le_div
    {a B r m : ℝ} (hB : 0 < B) (hr : 0 < r) (hm : 0 < m)
    (ha : a ^ 2 ≤ 4 * B * r) (hr_le : r ≤ m ^ 2 / (8 * B + 1)) (ha_nn : 0 ≤ a) :
    a < m := by
  let _ := ha_nn
  have h_den : 0 < 8 * B + 1 := by linarith
  have hmul : r * (8 * B + 1) ≤ m ^ 2 := (le_div_iff₀ h_den).mp hr_le
  have h_eq : 4 * B * r + 4 * B * r + r = r * (8 * B + 1) := by ring
  have h4B : 0 ≤ 4 * B * r := mul_nonneg (mul_nonneg (by norm_num) hB.le) hr.le
  have h1 : 4 * B * r < m ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hm.le (ha.trans_lt h1)

private lemma penalization_bounds
    {d : ℕ} {x_hat y_hat : EuclideanSpace ℝ (Fin d)}
    {s_hat τ_hat t₀ T B ε ν R_core δ μ γ : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hν : 0 < ν) (hγ : 0 < γ) (hδ : 0 < δ) (hμ : 0 < μ)
    (hR_core : R_core = Real.sqrt (4 * B / ε))
    (hs_gt : t₀ < s_hat) (hτ_gt : t₀ < τ_hat) (hs_le_T : s_hat ≤ T)
    (h_pos_terms :
      ‖x_hat - y_hat‖ ^ 2 / (2 * δ) + (s_hat - τ_hat) ^ 2 / (2 * μ) +
        ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) + ν / (s_hat - t₀) + ν / (τ_hat - t₀) +
        γ * (T - s_hat) ≤ 2 * B) :
    ‖x_hat‖ < R_core + 1 ∧ ‖y_hat‖ < R_core + 1 ∧
      t₀ + ν / (8 * B) < s_hat ∧ t₀ + ν / (8 * B) < τ_hat ∧
      ‖x_hat - y_hat‖ ^ 2 ≤ 4 * B * δ ∧ (s_hat - τ_hat) ^ 2 ≤ 4 * B * μ ∧
      ε * (‖x_hat‖ + ‖y_hat‖) ≤ Real.sqrt (8 * B * ε) := by
  have h_nn_1 : 0 ≤ ‖x_hat - y_hat‖ ^ 2 / (2 * δ) := by positivity
  have h_nn_2 : 0 ≤ (s_hat - τ_hat) ^ 2 / (2 * μ) := by positivity
  have h_nn_3 : 0 ≤ ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) := by positivity
  have h_nn_4 : 0 ≤ ν / (s_hat - t₀) := div_nonneg hν.le (sub_pos.mpr hs_gt).le
  have h_nn_5 : 0 ≤ ν / (τ_hat - t₀) := div_nonneg hν.le (sub_pos.mpr hτ_gt).le
  have h_nn_6 : 0 ≤ γ * (T - s_hat) := mul_nonneg hγ.le (sub_nonneg.mpr hs_le_T)
  have hx_strict_R : ‖x_hat‖ < R_core + 1 := by
    have h_ε_y_nn : 0 ≤ ε * ‖y_hat‖ ^ 2 := by positivity
    have h1 : ε * ‖x_hat‖ ^ 2 ≤ 2 * B := by linarith
    have h2 : ‖x_hat‖ ^ 2 ≤ 4 * B / ε := by rw [le_div_iff₀ hε]; linarith
    rw [hR_core]
    exact (Real.le_sqrt_of_sq_le h2).trans_lt (by linarith)
  have hy_strict_R : ‖y_hat‖ < R_core + 1 := by
    have h_ε_x_nn : 0 ≤ ε * ‖x_hat‖ ^ 2 := by positivity
    have h1 : ε * ‖y_hat‖ ^ 2 ≤ 2 * B := by linarith
    have h2 : ‖y_hat‖ ^ 2 ≤ 4 * B / ε := by rw [le_div_iff₀ hε]; linarith
    rw [hR_core]
    exact (Real.le_sqrt_of_sq_le h2).trans_lt (by linarith)
  have ht_box_lt : t₀ + ν / (8 * B) < t₀ + ν / (4 * B) := by
    have h1 : ν / (8 * B) < ν / (4 * B) := div_lt_div_of_pos_left hν (by positivity) (by linarith)
    linarith
  have hs_gt_t_box : t₀ + ν / (8 * B) < s_hat := by
    have h1 : ν / (s_hat - t₀) ≤ 2 * B := by linarith
    have h2 : ν ≤ 2 * B * (s_hat - t₀) := (div_le_iff₀ (sub_pos.mpr hs_gt)).mp h1
    have h3 : ν / (4 * B) ≤ s_hat - t₀ := by rw [div_le_iff₀ (by positivity)]; linarith
    exact lt_of_lt_of_le ht_box_lt (by linarith)
  have hτ_gt_t_box : t₀ + ν / (8 * B) < τ_hat := by
    have h1 : ν / (τ_hat - t₀) ≤ 2 * B := by linarith
    have h2 : ν ≤ 2 * B * (τ_hat - t₀) := (div_le_iff₀ (sub_pos.mpr hτ_gt)).mp h1
    have h3 : ν / (4 * B) ≤ τ_hat - t₀ := by rw [div_le_iff₀ (by positivity)]; linarith
    exact lt_of_lt_of_le ht_box_lt (by linarith)
  have h_x_sub_y_sq_le : ‖x_hat - y_hat‖ ^ 2 ≤ 4 * B * δ := by
    have h1 : ‖x_hat - y_hat‖ ^ 2 / (2 * δ) ≤ 2 * B := by linarith
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have h_s_sub_τ_sq_le : (s_hat - τ_hat) ^ 2 ≤ 4 * B * μ := by
    have h1 : (s_hat - τ_hat) ^ 2 / (2 * μ) ≤ 2 * B := by linarith
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have h_norm_sum_le : ε * (‖x_hat‖ + ‖y_hat‖) ≤ Real.sqrt (8 * B * ε) := by
    have h1 : ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) ≤ 2 * B := by linarith
    have h2 : (‖x_hat‖ + ‖y_hat‖) ^ 2 ≤ 2 * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) := by
      have h_sq_diff : 0 ≤ (‖x_hat‖ - ‖y_hat‖) ^ 2 := sq_nonneg _
      linarith [show (‖x_hat‖ - ‖y_hat‖) ^ 2 = ‖x_hat‖ ^ 2 - 2 * ‖x_hat‖ * ‖y_hat‖ + ‖y_hat‖ ^ 2
        by ring, show (‖x_hat‖ + ‖y_hat‖) ^ 2 = ‖x_hat‖ ^ 2 + 2 * ‖x_hat‖ * ‖y_hat‖ + ‖y_hat‖ ^ 2
        by ring]
    have h3 : ε * (‖x_hat‖ + ‖y_hat‖) ^ 2 ≤ 4 * B := by
      calc ε * (‖x_hat‖ + ‖y_hat‖) ^ 2
        _ ≤ ε * (2 * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2)) := mul_le_mul_of_nonneg_left h2 hε.le
        _ = 2 * (ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2)) := by ring
        _ ≤ 2 * (2 * B) := by linarith
        _ = 4 * B := by ring
    have hsq : (ε * (‖x_hat‖ + ‖y_hat‖)) ^ 2 ≤ 8 * B * ε := by
      calc (ε * (‖x_hat‖ + ‖y_hat‖)) ^ 2
        _ = ε * (ε * (‖x_hat‖ + ‖y_hat‖) ^ 2) := by ring
        _ ≤ ε * (4 * B) := mul_le_mul_of_nonneg_left h3 hε.le
        _ = 4 * B * ε := by ring
        _ ≤ 8 * B * ε := by
            have h0 : 0 ≤ 4 * B * ε := by positivity
            linarith
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨hx_strict_R, hy_strict_R, hs_gt_t_box, hτ_gt_t_box, h_x_sub_y_sq_le,
    h_s_sub_τ_sq_le, h_norm_sum_le⟩

private lemma terminalHJB_comparison_contradiction
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu₁ : IsTerminalHJBSubsol f L g A lam t₀ T u₁)
    (hu₂ : IsTerminalHJBSupersol f L g A lam t₀ T u₂)
    {B c₀ γ ε ν R t_box δ μ P μ₀ η_1 η_2 η_g2 η_min : ℝ}
    {K_cyl : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hK_def : K_cyl = closedBall 0 R ×ˢ Icc t_box T)
    (hc₀ : 0 < c₀) (hγ : 0 < γ) (hε : 0 < ε) (hν : 0 < ν)
    (ht_box_gt : t₀ < t_box) (hδ : 0 < δ) (hμ : 0 < μ)
    (hP_def : P = 2 * R / δ + 2 * ε * R + 1)
    (h_eps_M : 2 * M_f * Real.sqrt (8 * B * ε) ≤ γ / 5)
    (hη_1_spec : ∀ x ∈ K_cyl, ∀ y ∈ K_cyl, dist x y < η_1 → |u₁ x.1 x.2 - u₁ y.1 y.2| < c₀ / 8)
    (hη_2_spec : ∀ x ∈ K_cyl, ∀ y ∈ K_cyl, dist x y < η_2 → |u₂ x.1 x.2 - u₂ y.1 y.2| < c₀ / 8)
    (hη_g2_spec : ∀ x ∈ K_cyl, ∀ y ∈ K_cyl, dist x y < η_g2 →
      |(u₂ x.1 x.2 + ε * ‖x.1‖ ^ 2 + ν / (x.2 - t₀)) -
        (u₂ y.1 y.2 + ε * ‖y.1‖ ^ 2 + ν / (y.2 - t₀))| < γ / (10 * (L_f + 1)))
    (hη_min_1 : η_min ≤ η_1) (hη_min_2 : η_min ≤ η_2) (hη_min_g2 : η_min ≤ η_g2)
    (hμ₀_spec : ∀ y p : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ R → ‖p‖ ≤ P →
      ∀ s ∈ Icc t_box T, ∀ τ ∈ Icc t_box T, |s - τ| < μ₀ →
        |bellmanHamiltonian f L A y p τ - bellmanHamiltonian f L A y p s| < γ / 5)
    {x_hat y_hat : EuclideanSpace ℝ (Fin d)} {s_hat τ_hat : ℝ}
    (hx_mem : (x_hat, s_hat) ∈ K_cyl) (hy_mem : (y_hat, τ_hat) ∈ K_cyl)
    (ht_nu_le_T : t_box ≤ T)
    (hΨ_ge : c₀ / 2 ≤
      (u₁ x_hat s_hat - ε * ‖x_hat‖ ^ 2 - ν / (s_hat - t₀) - γ * (T - s_hat)) -
        (u₂ y_hat τ_hat + ε * ‖y_hat‖ ^ 2 + ν / (τ_hat - t₀)) -
        ‖x_hat - y_hat‖ ^ 2 / (2 * δ) - (s_hat - τ_hat) ^ 2 / (2 * μ))
    (hmax_pair : ∀ x ∈ K_cyl, ∀ y ∈ K_cyl,
      (u₁ x.1 x.2 - ε * ‖x.1‖ ^ 2 - ν / (x.2 - t₀) - γ * (T - x.2)) -
        (u₂ y.1 y.2 + ε * ‖y.1‖ ^ 2 + ν / (y.2 - t₀)) -
        ‖x.1 - y.1‖ ^ 2 / (2 * δ) - (x.2 - y.2) ^ 2 / (2 * μ) ≤
      (u₁ x_hat s_hat - ε * ‖x_hat‖ ^ 2 - ν / (s_hat - t₀) - γ * (T - s_hat)) -
        (u₂ y_hat τ_hat + ε * ‖y_hat‖ ^ 2 + ν / (τ_hat - t₀)) -
        ‖x_hat - y_hat‖ ^ 2 / (2 * δ) - (s_hat - τ_hat) ^ 2 / (2 * μ))
    (hx_strict_R : ‖x_hat‖ < R) (hy_strict_R : ‖y_hat‖ < R)
    (hs_gt_t_box : t_box < s_hat) (hτ_gt_t_box : t_box < τ_hat)
    (h_norm_sum_le : ε * (‖x_hat‖ + ‖y_hat‖) ≤ Real.sqrt (8 * B * ε))
    (h_xy_lt_η : ‖x_hat - y_hat‖ < η_min) (h_sτ_lt_η : |s_hat - τ_hat| < η_min)
    (h_sτ_lt_μ0 : |s_hat - τ_hat| < μ₀)
    (h_lg_small : L_g * ‖x_hat - y_hat‖ < c₀ / 8)
    (h_LL_bnd : L_L * ‖x_hat - y_hat‖ ≤ γ / 5) :
    False := by
  let _ := hc₀
  subst hK_def
  let g₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ u₁ p.1 p.2 - ε * ‖p.1‖ ^ 2 - ν / (p.2 - t₀) - γ * (T - p.2)
  let g₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun q ↦ u₂ q.1 q.2 + ε * ‖q.1‖ ^ 2 + ν / (q.2 - t₀)
  let Ψ : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun z ↦ g₁ z.1 - g₂ z.2 - ‖z.1.1 - z.2.1‖ ^ 2 / (2 * δ) - (z.1.2 - z.2.2) ^ 2 / (2 * μ)
  have hx_norm_le_R : ‖x_hat‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx_mem.1
  have hy_norm_le_R : ‖y_hat‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy_mem.1
  have hs_icc : s_hat ∈ Icc t₀ T := ⟨ht_box_gt.le.trans hx_mem.2.1, hx_mem.2.2⟩
  have h_pos_nn : 0 ≤ ‖x_hat - y_hat‖ ^ 2 / (2 * δ) + (s_hat - τ_hat) ^ 2 / (2 * μ) +
      ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) + ν / (s_hat - t₀) + ν / (τ_hat - t₀) +
      γ * (T - s_hat) := by
    have h1 : 0 ≤ ‖x_hat - y_hat‖ ^ 2 / (2 * δ) := by positivity
    have h2 : 0 ≤ (s_hat - τ_hat) ^ 2 / (2 * μ) := by positivity
    have h3 : 0 ≤ ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) := by positivity
    have h4 : 0 ≤ ν / (s_hat - t₀) :=
      div_nonneg hν.le (sub_pos.mpr (ht_box_gt.trans_le hx_mem.2.1)).le
    have h5 : 0 ≤ ν / (τ_hat - t₀) :=
      div_nonneg hν.le (sub_pos.mpr (ht_box_gt.trans_le hy_mem.2.1)).le
    have h6 : 0 ≤ γ * (T - s_hat) := mul_nonneg hγ.le (sub_nonneg.mpr hx_mem.2.2)
    linarith
  have hu_ge_c02 : c₀ / 2 ≤ u₁ x_hat s_hat - u₂ y_hat τ_hat := by
    have h_eq : Ψ ((x_hat, s_hat), (y_hat, τ_hat)) = (u₁ x_hat s_hat - u₂ y_hat τ_hat) -
        (‖x_hat - y_hat‖ ^ 2 / (2 * δ) + (s_hat - τ_hat) ^ 2 / (2 * μ) +
          ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) + ν / (s_hat - t₀) + ν / (τ_hat - t₀) +
          γ * (T - s_hat)) := by
      dsimp only [Ψ, g₁, g₂]; ring
    linarith [hΨ_ge, h_eq, h_pos_nn]
  have hs_lt_T : s_hat < T := by
    refine lt_of_le_of_ne hx_mem.2.2 fun hsT ↦ ?_
    have hyT_mem : (y_hat, T) ∈ closedBall 0 R ×ˢ Icc t_box T :=
      ⟨hy_mem.1, ⟨ht_nu_le_T, le_rfl⟩⟩
    have hd2 : dist (y_hat, T) (y_hat, τ_hat) < η_2 := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), ← hsT]
      exact h_sτ_lt_η.trans_le hη_min_2
    have hu2_small : |u₂ y_hat T - u₂ y_hat τ_hat| < c₀ / 8 := hη_2_spec _ hyT_mem _ hy_mem hd2
    have h1 := hu₁.2.1 x_hat
    have h2 := hu₂.2.1 y_hat
    have h3 := (abs_le.mp (hreg.abs_g_sub_le x_hat y_hat)).2
    have h4 := (abs_le.mp hu2_small.le).2
    have hc : u₁ x_hat s_hat - u₂ y_hat τ_hat < c₀ / 4 := by rw [hsT]; linarith
    linarith
  have hτ_lt_T : τ_hat < T := by
    refine lt_of_le_of_ne hy_mem.2.2 fun hτT ↦ ?_
    have hxT_mem : (x_hat, T) ∈ closedBall 0 R ×ˢ Icc t_box T :=
      ⟨hx_mem.1, ⟨ht_nu_le_T, le_rfl⟩⟩
    have hd1 : dist (x_hat, s_hat) (x_hat, T) < η_1 := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), ← hτT]
      exact h_sτ_lt_η.trans_le hη_min_1
    have hu1_small : |u₁ x_hat s_hat - u₁ x_hat T| < c₀ / 8 := hη_1_spec _ hx_mem _ hxT_mem hd1
    have h1 := hu₁.2.1 x_hat
    have h2 := hu₂.2.1 y_hat
    have h3 := (abs_le.mp (hreg.abs_g_sub_le x_hat y_hat)).2
    have h4 := (abs_le.mp hu1_small.le).2
    have hc : u₁ x_hat s_hat - u₂ y_hat τ_hat < c₀ / 4 := by rw [hτT]; linarith
    linarith
  have hs_ioo : s_hat ∈ Ioo t₀ T := ⟨ht_box_gt.trans hs_gt_t_box, hs_lt_T⟩
  have hτ_ioo : τ_hat ∈ Ioo t₀ T := ⟨ht_box_gt.trans hτ_gt_t_box, hτ_lt_T⟩
  have hK_nhds : ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      ‖z‖ < R → r ∈ Ioo t_box T → closedBall 0 R ×ˢ Icc t_box T ∈ 𝓝 (z, r) := by
    intro z r hz hr
    have hopen : IsOpen (ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Ioo t_box T) :=
      isOpen_ball.prod isOpen_Ioo
    refine mem_nhds_iff.mpr ⟨ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Ioo t_box T,
      fun q hq ↦ ⟨ball_subset_closedBall hq.1, Ioo_subset_Icc_self hq.2⟩, hopen,
      ⟨by simpa only [mem_ball, dist_zero_right] using hz, hr⟩⟩
  have hK_x := hK_nhds x_hat s_hat hx_strict_R ⟨hs_gt_t_box, hs_lt_T⟩
  have hK_y := hK_nhds y_hat τ_hat hy_strict_R ⟨hτ_gt_t_box, hτ_lt_T⟩
  let φ₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ g₂ (y_hat, τ_hat) + ‖p.1 - y_hat‖ ^ 2 / (2 * δ) + (p.2 - τ_hat) ^ 2 / (2 * μ) +
      ε * ‖p.1‖ ^ 2 + ν / (p.2 - t₀) + γ * (T - p.2)
  let φ₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun q ↦ g₁ (x_hat, s_hat) - ‖x_hat - q.1‖ ^ 2 / (2 * δ) - (s_hat - q.2) ^ 2 / (2 * μ) -
      ε * ‖q.1‖ ^ 2 - ν / (q.2 - t₀)
  set p_0 : EuclideanSpace ℝ (Fin d) := (1 / δ) • (x_hat - y_hat)
  set p_1 : EuclideanSpace ℝ (Fin d) := p_0 + (2 * ε) • x_hat
  set p_2 : EuclideanSpace ℝ (Fin d) := p_0 - (2 * ε) • y_hat
  have hderiv1 : HasDerivAt
      (fun s ↦ (s - τ_hat) ^ 2 / (2 * μ) + ν / (s - t₀) + γ * (T - s))
      ((s_hat - τ_hat) / μ - ν / (s_hat - t₀) ^ 2 - γ) s_hat := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s - τ_hat) ^ 2 / (2 * μ)) ((s_hat - τ_hat) / μ) s_hat := by
      have h0 : HasDerivAt (fun s : ℝ ↦ s - τ_hat) 1 s_hat := (hasDerivAt_id' s_hat).sub_const τ_hat
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - τ_hat) ^ 2) (2 * (s_hat - τ_hat)) s_hat := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (s_hat - τ_hat)).comp s_hat h0
      refine (h1.div_const (2 * μ)).congr_deriv ?_
      field_simp [hμ.ne']
    have hd2 : HasDerivAt (fun s : ℝ ↦ ν / (s - t₀)) (-ν / (s_hat - t₀) ^ 2) s_hat := by
      have h := (((hasDerivAt_id' s_hat).sub_const t₀).inv
        (sub_ne_zero.mpr (hs_ioo.1).ne')).const_mul ν
      refine h.congr_deriv ?_; ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ γ * (T - s)) (-γ) s_hat := by
      have h := ((hasDerivAt_id' s_hat).const_sub T).const_mul γ
      refine h.congr_deriv ?_; ring
    exact ((hd1.add hd2).add hd3).congr_deriv (by ring)
  have h_sep1 := separable_test_derivs
    ((pos_quad_add_hasGradientAt y_hat x_hat δ ε hδ.ne').const_add (g₂ (y_hat, τ_hat))) hderiv1
  have hφ₁_diff : DifferentiableAt ℝ φ₁ (x_hat, s_hat) :=
    h_sep1.1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by dsimp only [φ₁]; ring)
  have hφ₁_grad : gradient (fun x ↦ φ₁ (x, s_hat)) x_hat = p_1 := by
    have heq : (fun x ↦ φ₁ (x, s_hat)) =
        fun x ↦ (g₂ (y_hat, τ_hat) + (‖x - y_hat‖ ^ 2 / (2 * δ) + ε * ‖x‖ ^ 2)) +
          ((s_hat - τ_hat) ^ 2 / (2 * μ) + ν / (s_hat - t₀) + γ * (T - s_hat)) :=
      funext fun x ↦ by dsimp only [φ₁]; ring
    rw [heq]; exact h_sep1.2.1
  have hφ₁_deriv : deriv (fun s ↦ φ₁ (x_hat, s)) s_hat =
      (s_hat - τ_hat) / μ - ν / (s_hat - t₀) ^ 2 - γ := by
    have heq : (fun s ↦ φ₁ (x_hat, s)) =
        fun s ↦ (g₂ (y_hat, τ_hat) + (‖x_hat - y_hat‖ ^ 2 / (2 * δ) + ε * ‖x_hat‖ ^ 2)) +
          ((s - τ_hat) ^ 2 / (2 * μ) + ν / (s - t₀) + γ * (T - s)) := funext fun s ↦ by
      dsimp only [φ₁]; ring
    rw [heq]; exact h_sep1.2.2
  have h_lmax : IsLocalMax (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u₁ p.1 p.2 - φ₁ p)
      (x_hat, s_hat) := by
    refine Eventually.mono hK_x fun p hp ↦ ?_
    have hle := hmax_pair p hp (y_hat, τ_hat) hy_mem
    have h1 : u₁ p.1 p.2 - φ₁ p = Ψ (p, (y_hat, τ_hat)) := by dsimp only [Ψ, φ₁, g₁, g₂]; ring
    have h2 : u₁ x_hat s_hat - φ₁ (x_hat, s_hat) = Ψ ((x_hat, s_hat), (y_hat, τ_hat)) := by
      dsimp only [Ψ, φ₁, g₁, g₂]; ring
    linarith
  have h_sub_ineq := hu₁.2.2 x_hat s_hat hs_ioo φ₁ hφ₁_diff h_lmax
  rw [hφ₁_deriv, hφ₁_grad] at h_sub_ineq
  have hderiv2 : HasDerivAt
      (fun τ ↦ -(s_hat - τ) ^ 2 / (2 * μ) - ν / (τ - t₀))
      ((s_hat - τ_hat) / μ + ν / (τ_hat - t₀) ^ 2) τ_hat := by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ -(s_hat - τ) ^ 2 / (2 * μ))
        ((s_hat - τ_hat) / μ) τ_hat := by
      have h0 : HasDerivAt (fun τ : ℝ ↦ s_hat - τ) (-1) τ_hat :=
        (hasDerivAt_id' τ_hat).const_sub s_hat
      have h1 : HasDerivAt (fun τ : ℝ ↦ (s_hat - τ) ^ 2) (-(2 * (s_hat - τ_hat))) τ_hat := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (s_hat - τ_hat)).comp τ_hat h0
      refine (h1.neg.div_const (2 * μ)).congr_deriv ?_
      field_simp [hμ.ne']
    have hd2 : HasDerivAt (fun τ : ℝ ↦ ν / (τ - t₀)) (-ν / (τ_hat - t₀) ^ 2) τ_hat := by
      have h := (((hasDerivAt_id' τ_hat).sub_const t₀).inv
        (sub_ne_zero.mpr (hτ_ioo.1).ne')).const_mul ν
      refine h.congr_deriv ?_; ring
    exact (hd1.sub hd2).congr_deriv (by ring)
  have h_sep2 := separable_test_derivs
    ((neg_quad_sub_hasGradientAt x_hat y_hat δ ε hδ.ne').const_add (g₁ (x_hat, s_hat))) hderiv2
  have hφ₂_diff : DifferentiableAt ℝ φ₂ (y_hat, τ_hat) :=
    h_sep2.1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by dsimp only [φ₂]; ring)
  have hφ₂_grad : gradient (fun y ↦ φ₂ (y, τ_hat)) y_hat = p_2 := by
    have heq : (fun y ↦ φ₂ (y, τ_hat)) =
        fun y ↦ (g₁ (x_hat, s_hat) + (-(‖x_hat - y‖ ^ 2 / (2 * δ)) - ε * ‖y‖ ^ 2)) +
          (-(s_hat - τ_hat) ^ 2 / (2 * μ) - ν / (τ_hat - t₀)) := funext fun y ↦ by
      dsimp only [φ₂]; ring
    rw [heq]; exact h_sep2.2.1
  have hφ₂_deriv : deriv (fun τ ↦ φ₂ (y_hat, τ)) τ_hat =
      (s_hat - τ_hat) / μ + ν / (τ_hat - t₀) ^ 2 := by
    have heq : (fun τ ↦ φ₂ (y_hat, τ)) =
        fun τ ↦ (g₁ (x_hat, s_hat) + (-(‖x_hat - y_hat‖ ^ 2 / (2 * δ)) - ε * ‖y_hat‖ ^ 2)) +
          (-(s_hat - τ) ^ 2 / (2 * μ) - ν / (τ - t₀)) := funext fun τ ↦ by
      dsimp only [φ₂]; ring
    rw [heq]; exact h_sep2.2.2
  have h_lmin : IsLocalMin (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ u₂ q.1 q.2 - φ₂ q)
      (y_hat, τ_hat) := by
    refine Eventually.mono hK_y fun q hq ↦ ?_
    have hle := hmax_pair (x_hat, s_hat) hx_mem q hq
    have h1 : u₂ q.1 q.2 - φ₂ q = -Ψ ((x_hat, s_hat), q) := by dsimp only [Ψ, φ₂, g₁, g₂]; ring
    have h2 : u₂ y_hat τ_hat - φ₂ (y_hat, τ_hat) = -Ψ ((x_hat, s_hat), (y_hat, τ_hat)) := by
      dsimp only [Ψ, φ₂, g₁, g₂]; ring
    linarith
  have h_sup_ineq := hu₂.2.2 y_hat τ_hat hτ_ioo φ₂ hφ₂_diff h_lmin
  rw [hφ₂_deriv, hφ₂_grad] at h_sup_ineq
  have hu_pos : 0 ≤ lam * (u₁ x_hat s_hat - u₂ y_hat τ_hat) :=
    mul_nonneg hlam (by linarith)
  have hν_s_pos : 0 < ν / (s_hat - t₀) ^ 2 := div_pos hν (sq_pos_of_pos (sub_pos.mpr hs_ioo.1))
  have hν_τ_pos : 0 < ν / (τ_hat - t₀) ^ 2 := div_pos hν (sq_pos_of_pos (sub_pos.mpr hτ_ioo.1))
  have hγ_le_H : γ ≤ bellmanHamiltonian f L A y_hat p_2 τ_hat -
      bellmanHamiltonian f L A x_hat p_1 s_hat := by linarith
  have hp2_norm : ‖p_2‖ ≤ P := by
    calc ‖p_2‖ = ‖(1 / δ) • (x_hat - y_hat) - (2 * ε) • y_hat‖ := rfl
      _ ≤ ‖(1 / δ) • (x_hat - y_hat)‖ + ‖(2 * ε) • y_hat‖ := norm_sub_le _ _
      _ = (1 / δ) * ‖x_hat - y_hat‖ + (2 * ε) * ‖y_hat‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / δ) * (‖x_hat‖ + ‖y_hat‖) + (2 * ε) * R := by
          gcongr; exact norm_sub_le x_hat y_hat
      _ ≤ (1 / δ) * (R + R) + 2 * ε * R := by gcongr
      _ ≤ P := by
          rw [hP_def]
          have h_eq : (1 / δ) * (R + R) + 2 * ε * R = 2 * R / δ + 2 * ε * R := by ring
          linarith
  have hH_time : |bellmanHamiltonian f L A y_hat p_2 τ_hat -
      bellmanHamiltonian f L A y_hat p_2 s_hat| < γ / 5 :=
    hμ₀_spec y_hat p_2 hy_norm_le_R hp2_norm s_hat ⟨hs_gt_t_box.le, hx_mem.2.2⟩
      τ_hat ⟨hτ_gt_t_box.le, hy_mem.2.2⟩ h_sτ_lt_μ0
  have hH_grad : |bellmanHamiltonian f L A y_hat p_2 s_hat -
      bellmanHamiltonian f L A y_hat p_0 s_hat| ≤ M_f * (2 * ε * ‖y_hat‖) := by
    have hp_diff : ‖p_2 - p_0‖ = 2 * ε * ‖y_hat‖ := by
      have h1 : p_2 - p_0 = -((2 * ε) • y_hat) := by dsimp only [p_2]; abel
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← hp_diff]
    exact abs_bellmanHamiltonian_sub_le_grad hreg hA hs_icc y_hat p_2 p_0
  have hH_state : |bellmanHamiltonian f L A y_hat p_0 s_hat -
      bellmanHamiltonian f L A x_hat p_0 s_hat| ≤ (L_L + L_f * ‖p_0‖) * ‖x_hat - y_hat‖ := by
    rw [norm_sub_rev x_hat y_hat]
    exact abs_bellmanHamiltonian_sub_le_state hreg hA hs_icc y_hat x_hat p_0
  have hH_grad1 : |bellmanHamiltonian f L A x_hat p_0 s_hat -
      bellmanHamiltonian f L A x_hat p_1 s_hat| ≤ M_f * (2 * ε * ‖x_hat‖) := by
    have hp_diff : ‖p_0 - p_1‖ = 2 * ε * ‖x_hat‖ := by
      have h1 : p_0 - p_1 = -((2 * ε) • x_hat) := by dsimp only [p_1]; abel
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← hp_diff]
    exact abs_bellmanHamiltonian_sub_le_grad hreg hA hs_icc x_hat p_0 p_1
  have h_eps_bnd : M_f * (2 * ε * ‖y_hat‖) + M_f * (2 * ε * ‖x_hat‖) ≤ γ / 5 := by
    have hsum : M_f * (2 * ε * ‖y_hat‖) + M_f * (2 * ε * ‖x_hat‖) =
        2 * M_f * (ε * (‖x_hat‖ + ‖y_hat‖)) := by ring
    rw [hsum]
    exact (mul_le_mul_of_nonneg_left h_norm_sum_le (by have := hreg.nonneg_M_f; positivity)).trans
      h_eps_M
  have h_Lf_bnd : L_f * ‖p_0‖ * ‖x_hat - y_hat‖ < γ / 5 := by
    have hp0_norm : ‖p_0‖ = (1 / δ) * ‖x_hat - y_hat‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h_cmp := hmax_pair (x_hat, s_hat) hx_mem (x_hat, s_hat) hx_mem
    have h_penal : ‖x_hat - y_hat‖ ^ 2 / (2 * δ) ≤ g₂ (x_hat, s_hat) - g₂ (y_hat, τ_hat) := by
      have h_sq_nn : 0 ≤ (s_hat - τ_hat) ^ 2 / (2 * μ) := by positivity
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at h_cmp
      dsimp only [g₂]; linarith
    have h_g2_diff : g₂ (x_hat, s_hat) - g₂ (y_hat, τ_hat) < γ / (10 * (L_f + 1)) := by
      have hd_g2 : dist (x_hat, s_hat) (y_hat, τ_hat) < η_g2 := by
        rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
        exact (max_lt h_xy_lt_η h_sτ_lt_η).trans_le hη_min_g2
      have h1 := hη_g2_spec (x_hat, s_hat) hx_mem (y_hat, τ_hat) hy_mem hd_g2
      exact (abs_lt.mp h1).2
    have h_ratio_lt : ‖x_hat - y_hat‖ ^ 2 / δ < γ / (5 * (L_f + 1)) := by
      have h1 : ‖x_hat - y_hat‖ ^ 2 / δ ≤ 2 * (g₂ (x_hat, s_hat) - g₂ (y_hat, τ_hat)) := by
        have heq : ‖x_hat - y_hat‖ ^ 2 / δ = 2 * (‖x_hat - y_hat‖ ^ 2 / (2 * δ)) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left h_penal (by norm_num)
      have h2 : 2 * (g₂ (x_hat, s_hat) - g₂ (y_hat, τ_hat)) <
          2 * (γ / (10 * (L_f + 1))) := mul_lt_mul_of_pos_left h_g2_diff (by norm_num)
      have h3 : 2 * (γ / (10 * (L_f + 1))) = γ / (5 * (L_f + 1)) := by
        have hne : L_f + 1 ≠ 0 := by have := hreg.nonneg_L_f; positivity
        field_simp [hne]; ring
      exact (h1.trans_lt h2).trans_eq h3
    rw [hp0_norm, show L_f * ((1 / δ) * ‖x_hat - y_hat‖) * ‖x_hat - y_hat‖ =
        L_f * (‖x_hat - y_hat‖ ^ 2 / δ) by ring]
    calc L_f * (‖x_hat - y_hat‖ ^ 2 / δ)
      _ ≤ (L_f + 1) * (‖x_hat - y_hat‖ ^ 2 / δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) hδ.le)
      _ < (L_f + 1) * (γ / (5 * (L_f + 1))) :=
          mul_lt_mul_of_pos_left h_ratio_lt (by have := hreg.nonneg_L_f; positivity)
      _ = γ / 5 := by
          have hne : L_f + 1 ≠ 0 := by have := hreg.nonneg_L_f; positivity
          field_simp [hne]
  have hH_total :
      bellmanHamiltonian f L A y_hat p_2 τ_hat - bellmanHamiltonian f L A x_hat p_1 s_hat <
        4 * (γ / 5) := by
    have h1 := (abs_lt.mp hH_time).2
    have h2 := (abs_le.mp hH_grad).2
    have h3 : bellmanHamiltonian f L A y_hat p_0 s_hat -
        bellmanHamiltonian f L A x_hat p_0 s_hat ≤
        L_L * ‖x_hat - y_hat‖ + L_f * ‖p_0‖ * ‖x_hat - y_hat‖ := by
      have h3' := (abs_le.mp hH_state).2
      have hdist : (L_L + L_f * ‖p_0‖) * ‖x_hat - y_hat‖ =
          L_L * ‖x_hat - y_hat‖ + L_f * ‖p_0‖ * ‖x_hat - y_hat‖ := by ring
      rwa [hdist] at h3'
    have h4 := (abs_le.mp hH_grad1).2
    linarith [h1, h2, h3, h4, h_eps_bnd, h_LL_bnd, h_Lf_bnd]
  linarith [hγ_le_H, hH_total, hγ]

private lemma exists_doubling_max
    {E : Type*} [NormedAddCommGroup E]
    {K_cyl : Set (E × ℝ)} (hK : IsCompact K_cyl)
    {g₁ g₂ : E × ℝ → ℝ} {δ μ c₀ : ℝ}
    (hg₁_cont : ContinuousOn g₁ K_cyl) (hg₂_cont : ContinuousOn g₂ K_cyl)
    {x₀ : E} {s₀ : ℝ} (hx₀_mem : (x₀, s₀) ∈ K_cyl)
    (hΨ_x0 : c₀ / 2 ≤
      g₁ (x₀, s₀) - g₂ (x₀, s₀) - ‖x₀ - x₀‖ ^ 2 / (2 * δ) - (s₀ - s₀) ^ 2 / (2 * μ)) :
    ∃ x_hat : E, ∃ s_hat : ℝ, ∃ y_hat : E, ∃ τ_hat : ℝ,
      (x_hat, s_hat) ∈ K_cyl ∧ (y_hat, τ_hat) ∈ K_cyl ∧
      c₀ / 2 ≤
        g₁ (x_hat, s_hat) - g₂ (y_hat, τ_hat) -
          ‖x_hat - y_hat‖ ^ 2 / (2 * δ) - (s_hat - τ_hat) ^ 2 / (2 * μ) ∧
      ∀ x ∈ K_cyl, ∀ y ∈ K_cyl,
        g₁ x - g₂ y - ‖x.1 - y.1‖ ^ 2 / (2 * δ) - (x.2 - y.2) ^ 2 / (2 * μ) ≤
        g₁ (x_hat, s_hat) - g₂ (y_hat, τ_hat) -
          ‖x_hat - y_hat‖ ^ 2 / (2 * δ) - (s_hat - τ_hat) ^ 2 / (2 * μ) := by
  have hK_cyl_ne : (K_cyl ×ˢ K_cyl).Nonempty := ⟨((x₀, s₀), (x₀, s₀)), ⟨hx₀_mem, hx₀_mem⟩⟩
  have hf1 : ContinuousOn (fun z : (E × ℝ) × (E × ℝ) ↦ g₁ z.1) (K_cyl ×ˢ K_cyl) :=
    hg₁_cont.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hf2 : ContinuousOn (fun z : (E × ℝ) × (E × ℝ) ↦ g₂ z.2) (K_cyl ×ˢ K_cyl) :=
    hg₂_cont.comp continuous_snd.continuousOn (fun _ hz ↦ hz.2)
  have hpen : Continuous (fun z : (E × ℝ) × (E × ℝ) ↦
      ‖z.1.1 - z.2.1‖ ^ 2 / (2 * δ) + (z.1.2 - z.2.2) ^ 2 / (2 * μ)) := by fun_prop
  have hΨ_cont : ContinuousOn (fun z : (E × ℝ) × (E × ℝ) ↦
      (g₁ z.1 - g₂ z.2) - (‖z.1.1 - z.2.1‖ ^ 2 / (2 * δ) + (z.1.2 - z.2.2) ^ 2 / (2 * μ)))
      (K_cyl ×ˢ K_cyl) := (hf1.sub hf2).sub hpen.continuousOn
  obtain ⟨⟨⟨x_hat, s_hat⟩, ⟨y_hat, τ_hat⟩⟩, hmem_max, hmax_isMax⟩ :=
    (hK.prod hK).exists_isMaxOn hK_cyl_ne hΨ_cont
  rw [isMaxOn_iff] at hmax_isMax
  refine ⟨x_hat, s_hat, y_hat, τ_hat, hmem_max.1, hmem_max.2, ?_, fun x hx y hy ↦ ?_⟩
  · have h := hmax_isMax ((x₀, s₀), (x₀, s₀)) ⟨hx₀_mem, hx₀_mem⟩
    dsimp only at h
    linarith [hΨ_x0, h]
  · have h := hmax_isMax (x, y) ⟨hx, hy⟩
    dsimp only at h
    linarith [h]

private lemma g1_continuousOn
    {E : Type*} [NormedAddCommGroup E]
    {u₁ : E → ℝ → ℝ} {t₀ T R t_box ε ν γ : ℝ}
    (ht_box_gt : t₀ < t_box)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (univ ×ˢ Icc t₀ T)) :
    ContinuousOn (fun p : E × ℝ ↦
      u₁ p.1 p.2 - ε * ‖p.1‖ ^ 2 - ν / (p.2 - t₀) - γ * (T - p.2))
      (closedBall 0 R ×ˢ Icc t_box T) := by
  let K_cyl : Set (E × ℝ) := closedBall 0 R ×ˢ Icc t_box T
  have hsub_K : K_cyl ⊆ univ ×ˢ Icc t₀ T :=
    fun p hp ↦ ⟨trivial, ⟨ht_box_gt.le.trans hp.2.1, hp.2.2⟩⟩
  have h1 : ContinuousOn (fun p : E × ℝ ↦ u₁ p.1 p.2) K_cyl := hu₁_cont.mono hsub_K
  have h2 : ContinuousOn (fun p : E × ℝ ↦ ε * ‖p.1‖ ^ 2 + γ * (T - p.2)) K_cyl := by fun_prop
  have h3 : ContinuousOn (fun p : E × ℝ ↦ ν / (p.2 - t₀)) K_cyl :=
    continuousOn_const.div (continuous_snd.continuousOn.sub continuousOn_const)
      fun p hp ↦ sub_ne_zero.mpr (ht_box_gt.trans_le hp.2.1).ne'
  exact ((h1.sub h2).sub h3).congr fun p _ ↦ by simp only [Pi.sub_apply]; ring

private lemma g2_continuousOn
    {E : Type*} [NormedAddCommGroup E]
    {u₂ : E → ℝ → ℝ} {t₀ T R t_box ε ν : ℝ}
    (ht_box_gt : t₀ < t_box)
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (univ ×ˢ Icc t₀ T)) :
    ContinuousOn (fun q : E × ℝ ↦ u₂ q.1 q.2 + ε * ‖q.1‖ ^ 2 + ν / (q.2 - t₀))
      (closedBall 0 R ×ˢ Icc t_box T) := by
  let K_cyl : Set (E × ℝ) := closedBall 0 R ×ˢ Icc t_box T
  have hsub_K : K_cyl ⊆ univ ×ˢ Icc t₀ T :=
    fun q hq ↦ ⟨trivial, ⟨ht_box_gt.le.trans hq.2.1, hq.2.2⟩⟩
  have h1 : ContinuousOn (fun q : E × ℝ ↦ u₂ q.1 q.2) K_cyl := hu₂_cont.mono hsub_K
  have h2 : ContinuousOn (fun q : E × ℝ ↦ ε * ‖q.1‖ ^ 2) K_cyl := by fun_prop
  have h3 : ContinuousOn (fun q : E × ℝ ↦ ν / (q.2 - t₀)) K_cyl :=
    continuousOn_const.div (continuous_snd.continuousOn.sub continuousOn_const)
      fun q hq ↦ sub_ne_zero.mpr (ht_box_gt.trans_le hq.2.1).ne'
  exact (h1.add h2).add h3

private lemma terminalHJB_comparison_interior
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (hlam : 0 ≤ lam)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu₁ : IsTerminalHJBSubsol f L g A lam t₀ T u₁)
    (hu₂ : IsTerminalHJBSupersol f L g A lam t₀ T u₂)
    {B : ℝ} (hB_pos : 0 < B)
    (hB : ∀ x, ∀ s ∈ Icc t₀ T, |u₁ x s| ≤ B ∧ |u₂ x s| ≤ B)
    (x₀ : EuclideanSpace ℝ (Fin d)) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo t₀ T) :
    u₁ x₀ s₀ ≤ u₂ x₀ s₀ := by
  by_contra hgt; push Not at hgt
  let c₀ : ℝ := u₁ x₀ s₀ - u₂ x₀ s₀
  have hc₀ : 0 < c₀ := sub_pos.mpr hgt
  let γ : ℝ := c₀ / (8 * (T - s₀))
  have hγ : 0 < γ := div_pos hc₀ (mul_pos (by norm_num) (sub_pos.mpr hs₀.2))
  let ε : ℝ := min (c₀ / (16 * (‖x₀‖ ^ 2 + 1)))
    ((γ / (5 * (2 * M_f + 1))) ^ 2 / (8 * B))
  have hε : 0 < ε := by
    have hMf := hreg.nonneg_M_f
    exact lt_min (by positivity) (by positivity)
  let ν : ℝ := (c₀ / 8) * (s₀ - t₀)
  have hν : 0 < ν := mul_pos (div_pos hc₀ (by norm_num)) (sub_pos.mpr hs₀.1)
  have h_eps_M : 2 * M_f * Real.sqrt (8 * B * ε) ≤ γ / 5 := by
    have h1 : ε ≤ (γ / (5 * (2 * M_f + 1))) ^ 2 / (8 * B) := min_le_right _ _
    have h2' : ε * (8 * B) ≤ (γ / (5 * (2 * M_f + 1))) ^ 2 :=
      (le_div_iff₀ (mul_pos (by norm_num) hB_pos)).mp h1
    have h2 : 8 * B * ε ≤ (γ / (5 * (2 * M_f + 1))) ^ 2 := by
      rwa [mul_comm ε (8 * B)] at h2'
    have h2M_pos : 0 < 5 * (2 * M_f + 1) := by have := hreg.nonneg_M_f; linarith
    have hsq : Real.sqrt (8 * B * ε) ≤ γ / (5 * (2 * M_f + 1)) :=
      (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (div_pos hγ h2M_pos).le)
    have h2M1_pos : 0 < 2 * M_f + 1 := by have := hreg.nonneg_M_f; linarith
    have h3 : 2 * M_f * Real.sqrt (8 * B * ε) ≤ (2 * M_f + 1) * (γ / (5 * (2 * M_f + 1))) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hsq (Real.sqrt_nonneg _) h2M1_pos.le
    have h4 : (2 * M_f + 1) * (γ / (5 * (2 * M_f + 1))) = γ / 5 := by field_simp [h2M1_pos.ne']
    exact h3.trans_eq h4
  let R_core : ℝ := Real.sqrt (4 * B / ε)
  let R : ℝ := R_core + 1
  let t_nu : ℝ := t₀ + ν / (4 * B)
  have ht_nu_le_s0 : t_nu ≤ s₀ := by
    have hcB : c₀ ≤ 2 * B := by
      have := hB x₀ s₀ (Ioo_subset_Icc_self hs₀)
      linarith [(abs_le.mp this.1).2, (abs_le.mp this.2).1]
    have hfrac : c₀ / (32 * B) ≤ 1 :=
      (div_le_one (mul_pos (by norm_num) hB_pos)).mpr (by linarith)
    have h1 : ν / (4 * B) ≤ s₀ - t₀ := by
      have heq : ν / (4 * B) = (c₀ / (32 * B)) * (s₀ - t₀) := by dsimp only [ν]; ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hs₀.1.le)).trans_eq (one_mul _)
    dsimp only [t_nu]; linarith
  have ht_nu_le_T : t_nu ≤ T := ht_nu_le_s0.trans hs₀.2.le
  let t_box : ℝ := t₀ + ν / (8 * B)
  have ht_box_gt : t₀ < t_box := lt_add_of_pos_right t₀ (div_pos hν (mul_pos (by norm_num) hB_pos))
  have ht_box_lt : t_box < t_nu := by
    have h1 : ν / (8 * B) < ν / (4 * B) :=
      div_lt_div_of_pos_left hν (mul_pos (by norm_num) hB_pos) (by linarith)
    dsimp only [t_box, t_nu]; linarith
  let K_cyl : Set (EuclideanSpace ℝ (Fin d) × ℝ) := closedBall 0 R ×ˢ Icc t_box T
  have hK_cyl_comp : IsCompact K_cyl := (isCompact_closedBall 0 R).prod isCompact_Icc
  let g₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ u₁ p.1 p.2 - ε * ‖p.1‖ ^ 2 - ν / (p.2 - t₀) - γ * (T - p.2)
  let g₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun q ↦ u₂ q.1 q.2 + ε * ‖q.1‖ ^ 2 + ν / (q.2 - t₀)
  have hsub_K : K_cyl ⊆ univ ×ˢ Icc t₀ T :=
    fun p hp ↦ ⟨trivial, ⟨ht_box_gt.le.trans hp.2.1, hp.2.2⟩⟩
  have hg₁_cont : ContinuousOn g₁ K_cyl := g1_continuousOn ht_box_gt hu₁.1
  have hg₂_cont : ContinuousOn g₂ K_cyl := g2_continuousOn ht_box_gt hu₂.1
  have h_eps_x0 : 2 * ε * ‖x₀‖ ^ 2 ≤ c₀ / 8 := by
    have h1 : ε ≤ c₀ / (16 * (‖x₀‖ ^ 2 + 1)) := min_le_left _ _
    have hden : 0 < 16 * (‖x₀‖ ^ 2 + 1) := mul_pos (by norm_num) (by positivity)
    have h2 : ε * (16 * (‖x₀‖ ^ 2 + 1)) ≤ c₀ := (le_div_iff₀ hden).mp h1
    have h3 : 2 * ε * ‖x₀‖ ^ 2 * 8 ≤ ε * (16 * (‖x₀‖ ^ 2 + 1)) := by
      have heq : ε * (16 * (‖x₀‖ ^ 2 + 1)) = 2 * ε * ‖x₀‖ ^ 2 * 8 + 16 * ε := by ring
      linarith [hε]
    linarith
  have hx₀_mem_cyl : (x₀, s₀) ∈ K_cyl := by
    refine ⟨?_, ⟨ht_box_lt.le.trans ht_nu_le_s0, hs₀.2.le⟩⟩
    rw [mem_closedBall, dist_zero_right]
    have hx₀_sq : ‖x₀‖ ^ 2 ≤ 4 * B / ε := by
      have hcB : c₀ ≤ 2 * B := by
        have := hB x₀ s₀ (Ioo_subset_Icc_self hs₀)
        linarith [(abs_le.mp this.1).2, (abs_le.mp this.2).1]
      rw [le_div_iff₀ hε]; linarith
    exact (Real.le_sqrt_of_sq_le hx₀_sq).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨η_1, hη_1, hη_1_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hK_cyl_comp.uniformContinuousOn_of_continuous (hu₁.1.mono hsub_K))
      (c₀ / 8) (div_pos hc₀ (by norm_num))
  obtain ⟨η_2, hη_2, hη_2_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hK_cyl_comp.uniformContinuousOn_of_continuous (hu₂.1.mono hsub_K))
      (c₀ / 8) (div_pos hc₀ (by norm_num))
  obtain ⟨η_g2, hη_g2, hη_g2_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_cyl_comp.uniformContinuousOn_of_continuous hg₂_cont)
      (γ / (10 * (L_f + 1)))
      (div_pos hγ (mul_pos (by norm_num) (by have := hreg.nonneg_L_f; linarith)))
  let η_min : ℝ := min η_1 (min η_2 (min η_g2 (c₀ / (8 * (L_g + 1)))))
  have hη_min : 0 < η_min :=
    lt_min hη_1 (lt_min hη_2 (lt_min hη_g2
      (div_pos hc₀ (mul_pos (by norm_num) (by have := hreg.nonneg_L_g; linarith)))))
  let δ : ℝ := min (η_min ^ 2 / (8 * B + 1)) ((γ / (5 * (L_L + 1))) ^ 2 / (8 * B + 1))
  have hδ : 0 < δ := by
    have h8B : 0 < 8 * B + 1 := by linarith
    have hLL : 0 < 5 * (L_L + 1) := mul_pos (by norm_num) (by have := hreg.nonneg_L_L; linarith)
    exact lt_min (div_pos (sq_pos_of_pos hη_min) h8B)
      (div_pos (sq_pos_of_pos (div_pos hγ hLL)) h8B)
  let P : ℝ := 2 * R / δ + 2 * ε * R + 1
  obtain ⟨μ₀, hμ₀, hμ₀_spec⟩ :=
    bellmanHamiltonian_uc_time_on_box hreg hA_comp hA R P t_box (γ / 5) (div_pos hγ (by norm_num))
  let μ : ℝ := min (min (μ₀ ^ 2 / (8 * B + 1)) (η_min ^ 2 / (8 * B + 1))) δ
  have hμ : 0 < μ := by
    have h8B : 0 < 8 * B + 1 := by linarith
    exact lt_min (lt_min (div_pos (sq_pos_of_pos hμ₀) h8B) (div_pos (sq_pos_of_pos hη_min) h8B)) hδ
  have hΨ_x0 : c₀ / 2 ≤
      g₁ (x₀, s₀) - g₂ (x₀, s₀) - ‖x₀ - x₀‖ ^ 2 / (2 * δ) - (s₀ - s₀) ^ 2 / (2 * μ) := by
    have heq : g₁ (x₀, s₀) - g₂ (x₀, s₀) - ‖x₀ - x₀‖ ^ 2 / (2 * δ) - (s₀ - s₀) ^ 2 / (2 * μ) =
        c₀ - 2 * ε * ‖x₀‖ ^ 2 - 2 * ν / (s₀ - t₀) - γ * (T - s₀) := by
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero]
      dsimp only [g₁, g₂, c₀]; ring
    have hnu_eq : 2 * ν / (s₀ - t₀) = c₀ / 4 := by
      dsimp only [ν]; have hne : s₀ - t₀ ≠ 0 := (sub_pos.mpr hs₀.1).ne'; field_simp [hne]; ring
    have hgam_eq : γ * (T - s₀) = c₀ / 8 := by
      dsimp only [γ]; have hne : T - s₀ ≠ 0 := (sub_pos.mpr hs₀.2).ne'; field_simp [hne]
    rw [heq, hnu_eq, hgam_eq]; linarith
  obtain ⟨x_hat, s_hat, y_hat, τ_hat, hx_mem, hy_mem, hΨ_max, hmax_pair⟩ :=
    exists_doubling_max hK_cyl_comp hg₁_cont hg₂_cont hx₀_mem_cyl hΨ_x0
  have hdiff_u_le_2B : u₁ x_hat s_hat - u₂ y_hat τ_hat ≤ 2 * B := by
    have h1 := hB x_hat s_hat ⟨ht_box_gt.le.trans hx_mem.2.1, hx_mem.2.2⟩
    have h2 := hB y_hat τ_hat ⟨ht_box_gt.le.trans hy_mem.2.1, hy_mem.2.2⟩
    linarith [(abs_le.mp h1.1).2, (abs_le.mp h2.2).1]
  have h_pos_terms :
      ‖x_hat - y_hat‖ ^ 2 / (2 * δ) + (s_hat - τ_hat) ^ 2 / (2 * μ) +
        ε * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) + ν / (s_hat - t₀) + ν / (τ_hat - t₀) +
        γ * (T - s_hat) ≤ 2 * B := by
    dsimp only [g₁, g₂] at hΨ_max
    linarith [hΨ_max, hdiff_u_le_2B, hc₀]
  obtain ⟨hx_strict_R, hy_strict_R, hs_gt_t_box, hτ_gt_t_box, h_x_sub_y_sq_le,
      h_s_sub_τ_sq_le, h_norm_sum_le⟩ :=
    penalization_bounds hB_pos hε hν hγ hδ hμ rfl
      (ht_box_gt.trans_le hx_mem.2.1) (ht_box_gt.trans_le hy_mem.2.1) hx_mem.2.2 h_pos_terms
  have h_xy_lt_η : ‖x_hat - y_hat‖ < η_min :=
    sq_lt_of_le_four_mul_and_le_div hB_pos hδ hη_min h_x_sub_y_sq_le (min_le_left _ _)
      (norm_nonneg _)
  have h_sτ_lt_η : |s_hat - τ_hat| < η_min :=
    sq_lt_of_le_four_mul_and_le_div hB_pos hμ hη_min
      (by rwa [sq_abs]) ((min_le_left _ _).trans (min_le_right _ _)) (abs_nonneg _)
  have h_sτ_lt_μ0 : |s_hat - τ_hat| < μ₀ :=
    sq_lt_of_le_four_mul_and_le_div hB_pos hμ hμ₀
      (by rwa [sq_abs]) ((min_le_left _ _).trans (min_le_left _ _)) (abs_nonneg _)
  have h_lg_small : L_g * ‖x_hat - y_hat‖ < c₀ / 8 := by
    have h_lt : ‖x_hat - y_hat‖ < c₀ / (8 * (L_g + 1)) :=
      h_xy_lt_η.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hLg_pos : 0 < L_g + 1 := by have := hreg.nonneg_L_g; linarith
    have h1 : L_g * ‖x_hat - y_hat‖ ≤ (L_g + 1) * ‖x_hat - y_hat‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    have h2 : (L_g + 1) * ‖x_hat - y_hat‖ < (L_g + 1) * (c₀ / (8 * (L_g + 1))) :=
      mul_lt_mul_of_pos_left h_lt hLg_pos
    have h3 : (L_g + 1) * (c₀ / (8 * (L_g + 1))) = c₀ / 8 := by field_simp [hLg_pos.ne']
    exact (h1.trans_lt h2).trans_eq h3
  have h_LL_bnd : L_L * ‖x_hat - y_hat‖ ≤ γ / 5 := by
    have hLg1_pos : 0 < L_L + 1 := by have := hreg.nonneg_L_L; linarith
    have hLL_pos : 0 < 5 * (L_L + 1) := mul_pos (by norm_num) hLg1_pos
    have h_norm_lt : ‖x_hat - y_hat‖ < γ / (5 * (L_L + 1)) :=
      sq_lt_of_le_four_mul_and_le_div hB_pos hδ (div_pos hγ hLL_pos) h_x_sub_y_sq_le
        (min_le_right _ _) (norm_nonneg _)
    have h1 : L_L * ‖x_hat - y_hat‖ ≤ (L_L + 1) * (γ / (5 * (L_L + 1))) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) h_norm_lt.le (norm_nonneg _) hLg1_pos.le
    have h2 : (L_L + 1) * (γ / (5 * (L_L + 1))) ≤ γ / 5 := by
      have heq : (L_L + 1) * (γ / (5 * (L_L + 1))) = γ / 5 := by field_simp [hLg1_pos.ne']
      exact heq.le
    exact h1.trans h2
  exact terminalHJB_comparison_contradiction hreg hA hlam hu₁ hu₂ rfl hc₀ hγ hε hν
    ht_box_gt hδ hμ rfl h_eps_M
    (fun x hx y hy hxy ↦ by
      simpa only [Real.dist_eq, Function.uncurry] using hη_1_spec x hx y hy hxy)
    (fun x hx y hy hxy ↦ by
      simpa only [Real.dist_eq, Function.uncurry] using hη_2_spec x hx y hy hxy)
    (fun x hx y hy hxy ↦ by simpa only [Real.dist_eq, g₂] using hη_g2_spec x hx y hy hxy)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hμ₀_spec hx_mem hy_mem (ht_box_lt.le.trans ht_nu_le_T) hΨ_max
    hmax_pair hx_strict_R hy_strict_R hs_gt_t_box hτ_gt_t_box
    h_norm_sum_le h_xy_lt_η h_sτ_lt_η h_sτ_lt_μ0 h_lg_small h_LL_bnd

/-- **Theorem 2a (Kružkov–Crandall–Lions comparison principle):** if `u₁` is a bounded viscosity
subsolution and `u₂` is a bounded viscosity supersolution of the terminal-value HJB equation on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`, then `u₁ x s ≤ u₂ x s` for all `x` and all `s ∈ [t₀, T]`. -/
theorem terminalHJB_comparison
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu₁ : IsTerminalHJBSubsol f L g A lam t₀ T u₁)
    (hu₂ : IsTerminalHJBSupersol f L g A lam t₀ T u₂)
    (hbdd : ∃ B : ℝ, ∀ x, ∀ s ∈ Icc t₀ T, |u₁ x s| ≤ B ∧ |u₂ x s| ≤ B) :
    ∀ x, ∀ s ∈ Icc t₀ T, u₁ x s ≤ u₂ x s := by
  have hT_le : ∀ x, u₁ x T ≤ u₂ x T := fun x ↦ (hu₁.2.1 x).trans (hu₂.2.1 x)
  rcases ht₀.eq_or_lt with rfl | ht₀_lt
  · intro x s hs
    have hst : s = t₀ := le_antisymm hs.2 hs.1
    subst hst; exact hT_le x
  obtain ⟨B₀, hB₀⟩ := hbdd
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hB : ∀ x, ∀ s ∈ Icc t₀ T, |u₁ x s| ≤ B ∧ |u₂ x s| ≤ B := fun x s hs ↦
    ⟨(hB₀ x s hs).1.trans (le_max_left B₀ 1), (hB₀ x s hs).2.trans (le_max_left B₀ 1)⟩
  have h_int : ∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ s₀ ∈ Ioo t₀ T, u₁ x₀ s₀ ≤ u₂ x₀ s₀ :=
    fun x₀ _ hs₀ ↦ terminalHJB_comparison_interior hreg hA_comp hA hlam hu₁ hu₂ hB_pos hB x₀ hs₀
  intro x s hs
  rcases hs.1.eq_or_lt with rfl | h_gt
  · have hcont : ContinuousOn (fun r ↦ u₁ x r - u₂ x r) (Icc t₀ T) :=
      (hu₁.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨trivial, hr⟩)).sub
        (hu₂.1.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun r hr ↦ ⟨trivial, hr⟩))
    have htend : Tendsto (fun r ↦ u₁ x r - u₂ x r) (𝓝[Ioo t₀ T] t₀) (𝓝 (u₁ x t₀ - u₂ x t₀)) :=
      (hcont t₀ (left_mem_Icc.mpr ht₀_lt.le)).mono_left
        (nhdsWithin_mono t₀ Ioo_subset_Icc_self)
    have hne : (𝓝[Ioo t₀ T] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₀_lt.ne]
      exact left_mem_Icc.mpr ht₀_lt.le
    have hle0 : u₁ x t₀ - u₂ x t₀ ≤ 0 :=
      le_of_tendsto htend
        (eventually_nhdsWithin_of_forall fun r hr ↦ sub_nonpos.mpr (h_int x r hr))
    linarith
  · rcases hs.2.eq_or_lt with rfl | h_lt
    · exact hT_le x
    · exact h_int x s ⟨h_gt, h_lt⟩

/-- **Theorem 2b (Global uniqueness of the Bolza value function):** under `IsBolzaRegularOn`,
compact nonempty `A`, `0 ≤ lam`, and `t₀ ≤ T`, any bounded terminal-value HJB viscosity solution
on `EuclideanSpace ℝ (Fin d) × [t₀, T]` agrees everywhere on `EuclideanSpace ℝ (Fin d) × [t₀, T]`
with `bolzaValue f L g A lam T`. -/
theorem eq_bolzaValue_of_isTerminalHJBSol
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}
    [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : IsTerminalHJBSol f L g A lam t₀ T u)
    (hbdd : ∃ B : ℝ, ∀ x, ∀ s ∈ Icc t₀ T, |u x s| ≤ B) :
    ∀ x, ∀ s ∈ Icc t₀ T, u x s = bolzaValue f L g A lam T x s := by
  obtain ⟨B, hB⟩ := hbdd
  let B' := max B (M_L * (T - t₀) + M_g)
  have hv_sol := isTerminalHJBSol_bolzaValue hreg hA_comp hA hlam ht₀
  have hv_bdd : ∀ x, ∀ s ∈ Icc t₀ T, |bolzaValue f L g A lam T x s| ≤ B' := fun x s hs ↦
    (abs_bolzaValue_le_horizon hreg hA hlam hs x).trans (le_max_right _ _)
  have h_le1 := terminalHJB_comparison hreg hA_comp hA hlam ht₀ hu.1 hv_sol.2
    ⟨B', fun x s hs ↦ ⟨(hB x s hs).trans (le_max_left _ _), hv_bdd x s hs⟩⟩
  have h_le2 := terminalHJB_comparison hreg hA_comp hA hlam ht₀ hv_sol.1 hu.2
    ⟨B', fun x s hs ↦ ⟨hv_bdd x s hs, (hB x s hs).trans (le_max_left _ _)⟩⟩
  exact fun x s hs ↦ le_antisymm (h_le1 x s hs) (h_le2 x s hs)

end ComparisonAndUniqueness

/-! ### Section 5: Theorem 3 — Verification theorem and feedback synthesis -/

section VerificationAndSynthesis

variable {d : ℕ} {U : Type*}
  [TopologicalSpace U] [MeasurableSpace U]

/-- **Theorem 3 (Verification theorem and optimal feedback synthesis):**
If `v` is bounded and Fréchet-differentiable on `EuclideanSpace ℝ (Fin d) × [t₀, T]`, solves
the classical HJB equation pointwise on `univ ×ˢ Ioo t₀ T` with `v(·, T) = g`, and an admissible
control `α ∈ admissibleControls A t T` achieves `bellmanHamiltonian` a.e. along its trajectory
`y = bolzaTrajectory f α x t T`, then `bolzaCostFun f L g lam T x t α = v x t = bolzaValue`. -/
theorem bolzaCostFun_eq_of_feedback_argmax
    [BorelSpace U] [SecondCountableTopology U]
    {f : EuclideanSpace ℝ (Fin d) → U → ℝ → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → U → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam t : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA_comp : IsCompact A) (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T)
    (hbdd : ∃ B : ℝ, ∀ z, ∀ s ∈ Icc t₀ T, |v z s| ≤ B)
    (hdiff : ∀ z, ∀ s ∈ Icc t₀ T, DifferentiableAt ℝ (Function.uncurry v) (z, s))
    (hT : ∀ z, v z T = g z)
    (hpde : ∀ z, ∀ s ∈ Ioo t₀ T,
      -deriv (fun r ↦ v z r) s + lam * v z s +
        bellmanHamiltonian f L A z (gradient (fun w ↦ v w s) z) s = 0)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T)
    (hopt : ∀ᵐ s ∂volume.restrict (Icc t T),
      -L (bolzaTrajectory f α x t T s) (α s) s -
        inner ℝ (gradient (fun w ↦ v w s) (bolzaTrajectory f α x t T s))
          (f (bolzaTrajectory f α x t T s) (α s) s) =
        bellmanHamiltonian f L A (bolzaTrajectory f α x t T s)
          (gradient (fun w ↦ v w s) (bolzaTrajectory f α x t T s)) s) :
    bolzaCostFun f L g lam T x t α = v x t ∧
      v x t = bolzaValue f L g A lam T x t := by
  have hv_sol : IsTerminalHJBSol f L g A lam t₀ T v :=
    isTerminalHJBSol_of_classical hdiff hT hpde
  have hv_eq_val : ∀ z, ∀ s ∈ Icc t₀ T, v z s = bolzaValue f L g A lam T z s :=
    eq_bolzaValue_of_isTerminalHJBSol hreg hA_comp hA hlam ht₀ hv_sol hbdd
  refine ⟨?_, hv_eq_val x t ht⟩
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · simp [bolzaCostFun_apply, hT x]
  let y := bolzaTrajectory f α x t T
  let ψ : ℝ → ℝ := fun s ↦ v (y s) s * Real.exp (-lam * (s - t))
  have hy_ac : AbsolutelyContinuousOnInterval y t T :=
    absolutelyContinuousOnInterval_bolzaTrajectory hreg ht hα x
  have hcurve_ac : AbsolutelyContinuousOnInterval (fun s ↦ (y s, s)) t T :=
    hy_ac.prodMk (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun s ↦ v (y s) s) t T := by
    have hK_lip := (lipschitzOnWith_uncurry_bolzaValue hreg hA hlam ht₀).mono
      (show (fun s ↦ (y s, s)) '' uIcc t T ⊆ univ ×ˢ Icc t₀ T by
        rintro _ ⟨s, hs, rfl⟩
        rw [uIcc_of_le ht.2] at hs
        exact ⟨trivial, ⟨ht.1.trans hs.1, hs.2⟩⟩)
    have hcongr : EqOn (fun s ↦ v (y s) s)
        (fun s ↦ bolzaValue f L g A lam T (y s) s) (uIcc t T) := by
      intro s hs
      rw [uIcc_of_le ht.2] at hs
      exact hv_eq_val (y s) s ⟨ht.1.trans hs.1, hs.2⟩
    exact (hK_lip.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hcurve_ac).congr
      (fun s hs ↦ (hcongr hs).symm)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-lam * (s - t))) t T :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (LipschitzWith.const t).lipschitzOnWith.absolutelyContinuousOnInterval).const_smul
      (-lam)).comp_of_contDiffAt (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t T := hcomp_ac.mul hexp_ac
  have hne_t : ∀ᵐ s ∂volume.restrict (Icc t T), s ≠ t :=
    ae_iff.mpr (by simp [measure_singleton])
  have hne_T : ∀ᵐ s ∂volume.restrict (Icc t T), s ≠ T :=
    ae_iff.mpr (by simp [measure_singleton])
  have hae_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt ψ (-L (y s) (α s) s * Real.exp (-lam * (s - t))) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_hasDerivAt_bolzaTrajectory hreg ht hα x, hopt, hne_t, hne_T]
      with s hs hy_hd h_argmax hst hsT
    have hs_ioo : s ∈ Ioo t₀ T := ⟨ht.1.trans_lt (hs.1.lt_of_ne' hst), hs.2.lt_of_ne hsT⟩
    have hv_diff := hdiff (y s) s ⟨ht.1.trans hs.1, hs.2⟩
    have ⟨_, _, hdecomp⟩ := fderiv_prod_decomp hv_diff
    have hv_curve_hd : HasDerivAt (fun r ↦ v (y r) r)
        (inner ℝ (gradient (fun w ↦ v w s) (y s)) (f (y s) (α s) s) +
          deriv (fun r ↦ v (y s) r) s) s := by
      have h1 : HasDerivAt (fun r ↦ (y r, r)) (f (y s) (α s) s, 1) s :=
        hy_hd.prodMk (hasDerivAt_id s)
      have h2 := hv_diff.hasFDerivAt.comp_hasDerivAt (f := fun r ↦ (y r, r)) s h1
      refine h2.congr_deriv ?_
      exact hdecomp (f (y s) (α s) s, 1) |>.trans (by simp)
    have hexp_hd : HasDerivAt (fun r ↦ Real.exp (-lam * (r - t)))
        (-lam * Real.exp (-lam * (s - t))) s := by
      have h_lin : HasDerivAt (fun r : ℝ ↦ -lam * (r - t)) (-lam) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t).const_mul (-lam)
      simpa only [mul_comm (-lam)] using h_lin.exp
    have hmul_hd := hv_curve_hd.mul hexp_hd
    have hpde_s := hpde (y s) s hs_ioo
    refine hmul_hd.congr_deriv ?_
    calc (inner ℝ (gradient (fun w ↦ v w s) (y s)) (f (y s) (α s) s) +
            deriv (fun r ↦ v (y s) r) s) * Real.exp (-lam * (s - t)) +
          v (y s) s * (-lam * Real.exp (-lam * (s - t)))
      _ = (deriv (fun r ↦ v (y s) r) s - lam * v (y s) s +
            inner ℝ (gradient (fun w ↦ v w s) (y s)) (f (y s) (α s) s)) *
            Real.exp (-lam * (s - t)) := by ring
      _ = (-L (y s) (α s) s) * Real.exp (-lam * (s - t)) := by
          congr 1; linarith
      _ = -L (y s) (α s) s * Real.exp (-lam * (s - t)) := by ring
  have hcongr_deriv : ∀ᵐ s, s ∈ uIoc t T →
      deriv ψ s = -L (y s) (α s) s * Real.exp (-lam * (s - t)) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.2]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_deriv]
      with s hs
    exact hs.deriv
  have hint_sub : ψ T - ψ t =
      ∫ s in t..T, -L (y s) (α s) s * Real.exp (-lam * (s - t)) := by
    rw [← AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hψ_ac]
    exact intervalIntegral.integral_congr_ae (by
      filter_upwards [hcongr_deriv] with s hs hsm; exact hs hsm)
  have hneg : (∫ s in t..T, -L (y s) (α s) s * Real.exp (-lam * (s - t))) =
      -(∫ s in t..T, L (y s) (α s) s * Real.exp (-lam * (s - t))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [bolzaCostFun_apply]
  have hψT : ψ T = g (y T) * Real.exp (-lam * (T - t)) := by
    dsimp only [ψ]; rw [hT (y T)]
  have hψt : ψ t = v x t := by
    dsimp only [ψ, y]; rw [bolzaTrajectory_init, sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith

end VerificationAndSynthesis

/-! ### Section 6: Concrete non-degenerate 2D witness and non-solution witnesses -/

section ConcreteWitness2D

/-- Two-dimensional Euclidean state space `ℝ²` used for concrete HJB benchmark witnesses. -/
abbrev WitnessState2D := EuclideanSpace ℝ (Fin 2)

/-- Drift for the 2D benchmark: `f(x, a, s) = a`. -/
def hjbWitness2DF (_ : WitnessState2D) (a : WitnessState2D) (_ : ℝ) : WitnessState2D := a

@[simp, grind =]
theorem hjbWitness2DF_apply (x a : WitnessState2D) (s : ℝ) : hjbWitness2DF x a s = a := rfl

/-- Terminal cost for the 2D benchmark: `g(x) = sin (x 0) + cos (x 1)`. -/
noncomputable def hjbWitness2DG (x : WitnessState2D) : ℝ :=
  Real.sin (x 0) + Real.cos (x 1)

@[simp, grind =]
theorem hjbWitness2DG_apply (x : WitnessState2D) :
    hjbWitness2DG x = Real.sin (x 0) + Real.cos (x 1) := rfl

/-- Running cost for the 2D benchmark. -/
noncomputable def hjbWitness2DL (x a : WitnessState2D) (s : ℝ) : ℝ :=
  Real.sin (x 0) + Real.cos (x 1) + (2 - s) +
    (1 / 2 : ℝ) * (Real.cos (x 0) ^ 2 + Real.sin (x 1) ^ 2) + (1 / 2 : ℝ) * ‖a‖ ^ 2

@[simp, grind =]
theorem hjbWitness2DL_apply (x a : WitnessState2D) (s : ℝ) :
    hjbWitness2DL x a s = Real.sin (x 0) + Real.cos (x 1) + (2 - s) +
      (1 / 2 : ℝ) * (Real.cos (x 0) ^ 2 + Real.sin (x 1) ^ 2) + (1 / 2 : ℝ) * ‖a‖ ^ 2 := rfl

/-- Closed-form candidate value function for the 2D benchmark:
`w(x, s) = sin (x 0) + cos (x 1) + (1 - s)`. -/
noncomputable def hjbWitness2DW (x : WitnessState2D) (s : ℝ) : ℝ :=
  Real.sin (x 0) + Real.cos (x 1) + (1 - s)

@[simp, grind =]
theorem hjbWitness2DW_apply (x : WitnessState2D) (s : ℝ) :
    hjbWitness2DW x s = Real.sin (x 0) + Real.cos (x 1) + (1 - s) := rfl

/-- Compact nonempty control ball `A = closedBall 0 2 ⊆ WitnessState2D`. -/
noncomputable def hjbWitness2DA : Set WitnessState2D := closedBall 0 2

@[simp, grind =]
theorem mem_hjbWitness2DA_iff (a : WitnessState2D) :
    a ∈ hjbWitness2DA ↔ ‖a‖ ≤ 2 := by
  simp [hjbWitness2DA, mem_closedBall, dist_zero_right]

private lemma abs_coord_le_norm2 (z : WitnessState2D) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma abs_sq_cos_sub_sq_cos_le (u v : ℝ) :
    |(1 / 2 : ℝ) * (Real.cos u ^ 2 - Real.cos v ^ 2)| ≤ |u - v| := by
  have hfactor : (1 / 2 : ℝ) * (Real.cos u ^ 2 - Real.cos v ^ 2) =
      (1 / 2 : ℝ) * (Real.cos u + Real.cos v) * (Real.cos u - Real.cos v) := by ring
  rw [hfactor, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hsum : |Real.cos u + Real.cos v| ≤ 2 := by
    calc |Real.cos u + Real.cos v| ≤ |Real.cos u| + |Real.cos v| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one u) (Real.abs_cos_le_one v)
      _ = 2 := by norm_num
  have hdiff := Real.abs_cos_sub_cos_le u v
  calc (1 / 2 : ℝ) * |Real.cos u + Real.cos v| * |Real.cos u - Real.cos v|
    _ ≤ (1 / 2 : ℝ) * 2 * |u - v| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hdiff (abs_nonneg _)
          (by positivity)
    _ = |u - v| := by ring

private lemma abs_sq_sin_sub_sq_sin_le (u v : ℝ) :
    |(1 / 2 : ℝ) * (Real.sin u ^ 2 - Real.sin v ^ 2)| ≤ |u - v| := by
  have hfactor : (1 / 2 : ℝ) * (Real.sin u ^ 2 - Real.sin v ^ 2) =
      (1 / 2 : ℝ) * (Real.sin u + Real.sin v) * (Real.sin u - Real.sin v) := by ring
  rw [hfactor, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hsum : |Real.sin u + Real.sin v| ≤ 2 := by
    calc |Real.sin u + Real.sin v| ≤ |Real.sin u| + |Real.sin v| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one u) (Real.abs_sin_le_one v)
      _ = 2 := by norm_num
  have hdiff := Real.abs_sin_sub_sin_le u v
  calc (1 / 2 : ℝ) * |Real.sin u + Real.sin v| * |Real.sin u - Real.sin v|
    _ ≤ (1 / 2 : ℝ) * 2 * |u - v| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hdiff (abs_nonneg _)
          (by positivity)
    _ = |u - v| := by ring

/-- Verification of `IsBolzaRegularOn` for the non-degenerate 2D benchmark with
`(M_f, M_L, M_g, L_f, L_L, L_g) = (2, 7, 2, 0, 4, 2)` on `[0, 1]`. -/
theorem isBolzaRegularOn_hjbWitness2D :
    IsBolzaRegularOn hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 0 1 2 7 2 0 4 2 := by
  have hc0 : Continuous (fun p : WitnessState2D × WitnessState2D × ℝ ↦ p.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
  have hc1 : Continuous (fun p : WitnessState2D × WitnessState2D × ℝ ↦ p.1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
  refine ⟨continuous_fst.comp continuous_snd, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((Real.continuous_sin.comp hc0).add (Real.continuous_cos.comp hc1)).add
      (continuous_const.sub (continuous_snd.comp continuous_snd))).add
      (continuous_const.mul (((Real.continuous_cos.comp hc0).pow 2).add
        ((Real.continuous_sin.comp hc1).pow 2)))).add
      (continuous_const.mul ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2))
  · exact (Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
      (Real.continuous_cos.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  · intro _ a ha _ _
    simpa only [hjbWitness2DF, hjbWitness2DA, mem_closedBall, dist_zero_right] using ha
  · intro x a ha s hs
    have ha2 : ‖a‖ ≤ 2 := by simpa only [hjbWitness2DA, mem_closedBall, dist_zero_right] using ha
    have h1 : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one (x 0)
    have h2 : |Real.cos (x 1)| ≤ 1 := Real.abs_cos_le_one (x 1)
    have h3 : |2 - s| ≤ 2 := by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    have h4 : |(1 / 2 : ℝ) * (Real.cos (x 0) ^ 2 + Real.sin (x 1) ^ 2)| ≤ 1 := by
      have hsq : Real.cos (x 0) ^ 2 + Real.sin (x 1) ^ 2 ≤ 2 := by
        nlinarith [Real.cos_sq_le_one (x 0), Real.sin_sq_le_one (x 1)]
      rw [abs_of_nonneg (by positivity)]; linarith
    have h5 : |(1 / 2 : ℝ) * ‖a‖ ^ 2| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg a]
    dsimp only [hjbWitness2DL]
    have h12 : |Real.sin (x 0) + Real.cos (x 1)| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have h123 : |Real.sin (x 0) + Real.cos (x 1) + (2 - s)| ≤ 4 :=
      (abs_add_le _ _).trans (by linarith)
    have h1234 : |Real.sin (x 0) + Real.cos (x 1) + (2 - s) +
        (1 / 2 : ℝ) * (Real.cos (x 0) ^ 2 + Real.sin (x 1) ^ 2)| ≤ 5 :=
      (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  · intro x
    have h1 := Real.abs_sin_le_one (x 0)
    have h2 := Real.abs_cos_le_one (x 1)
    exact (abs_add_le _ _).trans (by linarith)
  · intro _ _ _ _ _ _; simp [hjbWitness2DF]
  · intro x y a _ s _
    have hdiff : hjbWitness2DL x a s - hjbWitness2DL y a s =
        (Real.sin (x 0) - Real.sin (y 0)) + (Real.cos (x 1) - Real.cos (y 1)) +
          (1 / 2 : ℝ) * (Real.cos (x 0) ^ 2 - Real.cos (y 0) ^ 2) +
          (1 / 2 : ℝ) * (Real.sin (x 1) ^ 2 - Real.sin (y 1) ^ 2) := by
      dsimp only [hjbWitness2DL]; ring
    rw [hdiff]
    have h1 := (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans
      (by simpa only [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 0)
    have h2 := (Real.abs_cos_sub_cos_le (x 1) (y 1)).trans
      (by simpa only [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 1)
    have h3 := (abs_sq_cos_sub_sq_cos_le (x 0) (y 0)).trans
      (by simpa only [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 0)
    have h4 := (abs_sq_sin_sub_sq_sin_le (x 1) (y 1)).trans
      (by simpa only [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 1)
    have h12 : |(Real.sin (x 0) - Real.sin (y 0)) + (Real.cos (x 1) - Real.cos (y 1))| ≤
        2 * ‖x - y‖ := (abs_add_le _ _).trans (by linarith)
    have h123 : |(Real.sin (x 0) - Real.sin (y 0)) + (Real.cos (x 1) - Real.cos (y 1)) +
        (1 / 2 : ℝ) * (Real.cos (x 0) ^ 2 - Real.cos (y 0) ^ 2)| ≤ 3 * ‖x - y‖ :=
      (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  · intro x y
    have hdiff : hjbWitness2DG x - hjbWitness2DG y =
        (Real.sin (x 0) - Real.sin (y 0)) + (Real.cos (x 1) - Real.cos (y 1)) := by
      dsimp only [hjbWitness2DG]; ring
    rw [hdiff]
    have h1 := (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans
      (by simpa only [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 0)
    have h2 := (Real.abs_cos_sub_cos_le (x 1) (y 1)).trans
      (by simpa only [PiLp.sub_apply] using abs_coord_le_norm2 (x - y) 1)
    exact (abs_add_le _ _).trans (by linarith)

private lemma hjbWitness2DW_derivs (z : WitnessState2D) (s : ℝ) :
    DifferentiableAt ℝ (Function.uncurry hjbWitness2DW) (z, s) ∧
      deriv (fun r ↦ hjbWitness2DW z r) s = -1 ∧
      gradient (fun w ↦ hjbWitness2DW w s) z =
        Real.cos (z 0) • EuclideanSpace.single 0 (1 : ℝ) +
          (-Real.sin (z 1)) • EuclideanSpace.single 1 (1 : ℝ) := by
  have hz0 : HasFDerivAt (fun w : WitnessState2D ↦ Real.sin (w 0))
      ((Real.cos (z 0)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)) z := by
    have hpr : HasFDerivAt (fun w : WitnessState2D ↦ w 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) z :=
      PiLp.hasFDerivAt_apply 2 z 0
    exact (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt z hpr
  have hz1 : HasFDerivAt (fun w : WitnessState2D ↦ Real.cos (w 1))
      ((-Real.sin (z 1)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)) z := by
    have hpr : HasFDerivAt (fun w : WitnessState2D ↦ w 1)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) z :=
      PiLp.hasFDerivAt_apply 2 z 1
    exact (Real.hasDerivAt_cos (z 1)).comp_hasFDerivAt z hpr
  have hp_eval : ∀ v : WitnessState2D,
      (Real.cos (z 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        (-Real.sin (z 1)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) v =
        inner ℝ (Real.cos (z 0) • EuclideanSpace.single 0 (1 : ℝ) +
          (-Real.sin (z 1)) • EuclideanSpace.single 1 (1 : ℝ)) v := fun v ↦ by
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, inner_add_left,
      inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
    ring
  have hW_x : HasGradientAt (fun w ↦ hjbWitness2DW w s)
      (Real.cos (z 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (-Real.sin (z 1)) • EuclideanSpace.single 1 (1 : ℝ)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hz0.add hz1).add_const (1 - s)).congr_fderiv ?_
    ext v
    simpa only [toDual_apply_apply] using hp_eval v
  have hd_S : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
    (hasDerivAt_id' s).const_sub (1 : ℝ)
  have hW_s : HasDerivAt (fun r ↦ hjbWitness2DW z r) (-1) s :=
    (hd_S.const_add (Real.sin (z 0) + Real.cos (z 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ rfl)
  have hX_grad : HasGradientAt (fun w : WitnessState2D ↦ Real.sin (w 0) + Real.cos (w 1))
      (Real.cos (z 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (-Real.sin (z 1)) • EuclideanSpace.single 1 (1 : ℝ)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hz0.add hz1).congr_fderiv ?_
    ext v
    simpa only [toDual_apply_apply] using hp_eval v
  have hsep := separable_test_derivs hX_grad hd_S
  exact ⟨hsep.1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl), hW_s.deriv, hW_x.gradient⟩

/-- Exact closed-form evaluation of `bolzaValue` on the 2D benchmark. -/
theorem bolzaValue_hjbWitness2D_eq (x : WitnessState2D) {s : ℝ} (hs : s ∈ Icc 0 1) :
    bolzaValue hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 1 x s =
      hjbWitness2DW x s := by
  have hA_comp : IsCompact hjbWitness2DA := isCompact_closedBall 0 2
  have hA_ne : hjbWitness2DA.Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
  have hbdd : ∃ B : ℝ, ∀ z, ∀ r ∈ Icc 0 1, |hjbWitness2DW z r| ≤ B := ⟨3, fun z r hr ↦ by
    have h1 := Real.abs_sin_le_one (z 0)
    have h2 := Real.abs_cos_le_one (z 1)
    have h3 : |1 - r| ≤ 1 := by rw [abs_of_nonneg (by linarith [hr.2])]; linarith [hr.1]
    dsimp only [hjbWitness2DW]
    have h12 : |Real.sin (z 0) + Real.cos (z 1)| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)⟩
  have hv_sol : IsTerminalHJBSol hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 0 1
      hjbWitness2DW := by
    refine isTerminalHJBSol_of_classical (fun z r _ ↦ (hjbWitness2DW_derivs z r).1)
      (fun z ↦ by simp [hjbWitness2DW, hjbWitness2DG]) fun z r hr ↦ ?_
    have ⟨_, hds, hgrad⟩ := hjbWitness2DW_derivs z r
    rw [hds, hgrad]
    set p : WitnessState2D := Real.cos (z 0) • EuclideanSpace.single 0 (1 : ℝ) +
      (-Real.sin (z 1)) • EuclideanSpace.single 1 (1 : ℝ)
    have hp_sq : ‖p‖ ^ 2 = Real.cos (z 0) ^ 2 + Real.sin (z 1) ^ 2 := by
      have hp0 : p 0 = Real.cos (z 0) := by
        simp [p, EuclideanSpace.single]
      have hp1 : p 1 = -Real.sin (z 1) := by
        simp [p, EuclideanSpace.single]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hp0, hp1, neg_sq]
    have hp_norm_le : ‖-p‖ ≤ 2 := by
      rw [norm_neg]
      have hsq : ‖p‖ ^ 2 ≤ 4 := by
        rw [hp_sq]; nlinarith [Real.cos_sq_le_one (z 0), Real.sin_sq_le_one (z 1)]
      nlinarith [norm_nonneg p]
    have hH_eq : bellmanHamiltonian hjbWitness2DF hjbWitness2DL hjbWitness2DA z p r =
        -(Real.sin (z 0) + Real.cos (z 1) + (2 - r)) := by
      refine le_antisymm ?_ ?_
      · refine (bellmanHamiltonian_le_iff isBolzaRegularOn_hjbWitness2D hA_ne
          (Ioo_subset_Icc_self hr) z p).mpr fun a _ ↦ ?_
        dsimp only [hjbWitness2DF, hjbWitness2DL]
        have hcs : -inner ℝ p a ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
          have h1 : |inner ℝ p a| ≤ ‖p‖ * ‖a‖ := abs_real_inner_le_norm p a
          nlinarith [neg_le_abs (inner ℝ p a), sq_nonneg (‖p‖ - ‖a‖)]
        nlinarith [hp_sq]
      · refine le_trans ?_ (le_bellmanHamiltonian isBolzaRegularOn_hjbWitness2D
          (Ioo_subset_Icc_self hr) (a := -p)
          (by simpa only [hjbWitness2DA, mem_closedBall, dist_zero_right] using hp_norm_le) z p)
        dsimp only [hjbWitness2DF, hjbWitness2DL]
        rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
        linarith [hp_sq]
    rw [hH_eq]
    dsimp only [hjbWitness2DW]; ring
  exact (eq_bolzaValue_of_isTerminalHJBSol isBolzaRegularOn_hjbWitness2D hA_comp hA_ne zero_le_one
    zero_le_one hv_sol hbdd x s hs).symm

/-- Non-constancy of the 2D benchmark value function across both space and time. -/
theorem bolzaValue_hjbWitness2D_nonconstant :
    bolzaValue hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 1 0 0 ≠
      bolzaValue hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 1 0 1 ∧
    bolzaValue hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 1 0 0 ≠
      bolzaValue hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 1
        (EuclideanSpace.single 1 Real.pi) 0 := by
  rw [bolzaValue_hjbWitness2D_eq 0 ⟨le_rfl, zero_le_one⟩,
    bolzaValue_hjbWitness2D_eq 0 ⟨zero_le_one, le_rfl⟩,
    bolzaValue_hjbWitness2D_eq (EuclideanSpace.single 1 Real.pi) ⟨le_rfl, zero_le_one⟩]
  simp only [hjbWitness2DW, PiLp.zero_apply, Real.sin_zero, Real.cos_zero, sub_zero, sub_self,
    add_zero, ne_eq]
  have hp0 : (EuclideanSpace.single 1 Real.pi : WitnessState2D) 0 = 0 := by
    simp [EuclideanSpace.single]
  have hp1 : (EuclideanSpace.single 1 Real.pi : WitnessState2D) 1 = Real.pi := by
    simp [EuclideanSpace.single]
  rw [hp0, hp1, Real.sin_zero, Real.cos_pi]
  constructor <;> norm_num

/-- Negative viscosity witness 1: `u_-(x, s) = sin (x 0) + cos (x 1)` matches `g` at `T = 1` yet
is NOT a viscosity supersolution. -/
theorem not_isTerminalHJBSupersol_hjbWitness2D_sub :
    ¬ IsTerminalHJBSupersol hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 0 1
        (fun x _ ↦ hjbWitness2DG x) := by
  intro hsup
  let u_ : WitnessState2D → ℝ → ℝ := fun x _ ↦ hjbWitness2DG x
  have hd : DifferentiableAt ℝ (Function.uncurry u_) ((0 : WitnessState2D), (1 / 2 : ℝ)) := by
    have h := (hjbWitness2DW_derivs 0 (1 / 2)).1
    have hlin : DifferentiableAt ℝ (fun q : WitnessState2D × ℝ ↦ q.2 - 1)
        ((0 : WitnessState2D), (1 / 2 : ℝ)) :=
      differentiableAt_snd.sub (differentiableAt_const 1)
    have hsum := h.add hlin
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp only [Pi.add_apply, Function.uncurry, u_, hjbWitness2DW, hjbWitness2DG]; ring)
  have hge := ge_of_isTerminalHJBSupersol_differentiableAt hsup
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) hd
  have hder : deriv (fun r ↦ u_ 0 r) (1 / 2) = 0 := by
    dsimp only [u_]; exact deriv_const (1 / 2) (hjbWitness2DG 0)
  have hgrad : gradient (fun x ↦ u_ x (1 / 2)) 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    have h := (hjbWitness2DW_derivs 0 (1 / 2)).2.2
    have hcongr : (fun w : WitnessState2D ↦ hjbWitness2DW w (1 / 2)) =
        fun w : WitnessState2D ↦ u_ w (1 / 2) + (1 / 2 : ℝ) := by
      ext w; dsimp only [hjbWitness2DW, u_, hjbWitness2DG]; ring
    rw [hcongr] at h
    have hgr : gradient (fun w : WitnessState2D ↦ u_ w (1 / 2) + (1 / 2 : ℝ)) 0 =
        gradient (fun w : WitnessState2D ↦ u_ w (1 / 2)) 0 := by
      simp only [gradient]; congr 1; exact fderiv_add_const (1 / 2 : ℝ)
    rw [hgr] at h
    simpa only [PiLp.zero_apply, Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero,
      one_smul] using h
  rw [hder, hgrad] at hge
  have hA_ne : hjbWitness2DA.Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
  have hH_le : bellmanHamiltonian hjbWitness2DF hjbWitness2DL hjbWitness2DA 0
      (EuclideanSpace.single 0 (1 : ℝ)) (1 / 2) ≤ -(5 / 2) := by
    refine (bellmanHamiltonian_le_iff isBolzaRegularOn_hjbWitness2D hA_ne
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) 0 _).mpr fun a _ ↦ ?_
    dsimp only [hjbWitness2DF, hjbWitness2DL]
    simp only [PiLp.zero_apply, Real.sin_zero, Real.cos_zero, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul]
    have ha0 : ‖a 0‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      have := abs_coord_le_norm2 a 0
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (a 0), norm_nonneg a]
    rw [Real.norm_eq_abs, sq_abs] at ha0
    nlinarith [sq_nonneg (a 0 + 1)]
  have hu0 : u_ 0 (1 / 2) = 1 := by simp [u_, hjbWitness2DG]
  linarith

/-- Negative viscosity witness 2: `u_+(x, s) = sin (x 0) + cos (x 1) + 2 * (1 - s)` matches
`g` at `T = 1` yet is NOT a viscosity subsolution. -/
theorem not_isTerminalHJBSubsol_hjbWitness2D_add :
    ¬ IsTerminalHJBSubsol hjbWitness2DF hjbWitness2DL hjbWitness2DG hjbWitness2DA 1 0 1
        (fun x s ↦ hjbWitness2DG x + 2 * (1 - s)) := by
  intro hsub
  let u_plus : WitnessState2D → ℝ → ℝ := fun x s ↦ hjbWitness2DG x + 2 * (1 - s)
  have hd : DifferentiableAt ℝ (Function.uncurry u_plus) ((0 : WitnessState2D), (1 / 2 : ℝ)) := by
    have h := (hjbWitness2DW_derivs 0 (1 / 2)).1
    have hlin : DifferentiableAt ℝ (fun q : WitnessState2D × ℝ ↦ 1 - q.2)
        ((0 : WitnessState2D), (1 / 2 : ℝ)) :=
      (differentiableAt_const 1).sub differentiableAt_snd
    have hsum := h.add hlin
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp only [Pi.add_apply, Function.uncurry, u_plus, hjbWitness2DW, hjbWitness2DG]; ring)
  have hle := le_of_isTerminalHJBSubsol_differentiableAt hsub
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) hd
  have hder : deriv (fun r ↦ u_plus 0 r) (1 / 2) = -2 := by
    have h1 : HasDerivAt (fun r ↦ hjbWitness2DG 0 + 2 * (1 - r)) (-2) (1 / 2) := by
      have h2 := ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2))).const_mul 2
      exact (h2.const_add (hjbWitness2DG 0)).congr_deriv (by ring)
    exact h1.deriv
  have hgrad : gradient (fun x ↦ u_plus x (1 / 2)) 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    have h := (hjbWitness2DW_derivs 0 (1 / 2)).2.2
    have hcongr : (fun w : WitnessState2D ↦ hjbWitness2DW w (1 / 2)) =
        fun w : WitnessState2D ↦ u_plus w (1 / 2) - (1 / 2 : ℝ) := by
      ext w; dsimp only [hjbWitness2DW, u_plus, hjbWitness2DG]; ring
    rw [hcongr] at h
    have hgr : gradient (fun w : WitnessState2D ↦ u_plus w (1 / 2) - (1 / 2 : ℝ)) 0 =
        gradient (fun w : WitnessState2D ↦ u_plus w (1 / 2)) 0 := by
      simp only [gradient]; congr 1; exact fderiv_sub_const (1 / 2 : ℝ)
    rw [hgr] at h
    simpa only [PiLp.zero_apply, Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero,
      one_smul] using h
  rw [hder, hgrad] at hle
  have hH_ge : -(5 / 2 : ℝ) ≤ bellmanHamiltonian hjbWitness2DF hjbWitness2DL hjbWitness2DA 0
      (EuclideanSpace.single 0 (1 : ℝ)) (1 / 2) := by
    have ha_mem : -EuclideanSpace.single 0 (1 : ℝ) ∈ hjbWitness2DA := by
      rw [hjbWitness2DA, mem_closedBall, dist_zero_right, norm_neg, PiLp.norm_single]
      norm_num
    refine le_trans ?_ (le_bellmanHamiltonian isBolzaRegularOn_hjbWitness2D
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) ha_mem 0 _)
    dsimp only [hjbWitness2DF, hjbWitness2DL]
    simp only [PiLp.zero_apply, Real.sin_zero, Real.cos_zero, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_neg, PiLp.norm_single]
    norm_num
  have hu0 : u_plus 0 (1 / 2) = 2 := by simp [u_plus, hjbWitness2DG]; norm_num
  dsimp only [u_plus] at hle hu0
  linarith [hle, hH_ge, hu0, hder, hgrad]

end ConcreteWitness2D

end OptimalControl
