module

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticDifferentialEquation.DossSussmann.Flow

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Doss–Sussmann Picard Well-Posedness, Path-Space Continuity, and Wong–Zakai Limit

Formalizes global Picard–Bielecki well-posedness of the Doss–Sussmann reduced integral equation,
compact-horizon joint continuity of the solution map $(x_0, w) \mapsto \mathcal{X}(x_0, w)$, the
pathwise Wong–Zakai Stratonovich/Itô limit theorem for smooth driver approximations, and strong
filtration adaptedness of Doss–Sussmann trajectories.

## Main declarations

* `ProbabilityTheory.HasDossSussmannLipschitz`,
  `ProbabilityTheory.hasDossSussmannLipschitz_constDispersionFlow`,
  `ProbabilityTheory.hasDossSussmannLipschitz_linDispersionFlow_linear`,
  `ProbabilityTheory.not_hasDossSussmannLipschitz_constDispersionFlow_sq`.
* `ProbabilityTheory.dossSussmannPicard`, `ProbabilityTheory.dossSussmannReducedSolution`,
  `ProbabilityTheory.dossSussmannSolution`,
  `ProbabilityTheory.solvesDossSussmannReduced_dossSussmannReducedSolution`,
  `ProbabilityTheory.eq_dossSussmannReducedSolution_of_solvesDossSussmannReduced`,
  `ProbabilityTheory.existsUnique_solvesDossSussmannReduced`,
  `ProbabilityTheory.continuous_dossSussmannSolution`.
* `ProbabilityTheory.tendstoUniformlyOn_dossSussmannReducedSolution`,
  `ProbabilityTheory.tendstoUniformlyOn_dossSussmannSolution`,
  `ProbabilityTheory.solvesControlledIntegralODE_iff_eq_dossSussmannSolution`,
  `ProbabilityTheory.existsUnique_solvesControlledIntegralODE`,
  `ProbabilityTheory.tendstoUniformlyOn_wongZakai`,
  `ProbabilityTheory.tendstoUniformlyOn_wongZakai_ito`.
* `ProbabilityTheory.stronglyAdapted_dossSussmannReducedSolution`,
  `ProbabilityTheory.stronglyAdapted_dossSussmannSolution`,
  `ProbabilityTheory.continuous_dossSussmannSolution_samplePath`.
-/

public section

namespace ProbabilityTheory
open MeasureTheory Filter Set Real Function
open scoped NNReal ENNReal Topology ContDiff

section WellPosednessAndWongZakai

/-- Bandwise Doss–Sussmann Lipschitz condition on $(\Phi, J, b_{\mathrm{Strat}})$. -/
@[expose]
def HasDossSussmannLipschitz (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ (∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ∀ y₁ y₂ : ℝ,
      |Φ z₁ y₁ - Φ z₂ y₂| ≤ M * (1 + |y₁|) * |z₁ - z₂| + M * |y₁ - y₂|) ∧
    ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ∀ y₁ y₂ : ℝ,
      |bStrat (Φ z₁ y₁) / J z₁ y₁ - bStrat (Φ z₂ y₂) / J z₂ y₂| ≤
        L * (1 + |y₁|) * |z₁ - z₂| + L * |y₁ - y₂|

/-- Definitional characterization of `HasDossSussmannLipschitz`. -/
lemma hasDossSussmannLipschitz_iff {Φ J : ℝ → ℝ → ℝ} {bStrat : ℝ → ℝ} :
    HasDossSussmannLipschitz Φ J bStrat ↔ ∀ R : ℝ, 0 ≤ R → ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      (∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ∀ y₁ y₂ : ℝ,
        |Φ z₁ y₁ - Φ z₂ y₂| ≤ M * (1 + |y₁|) * |z₁ - z₂| + M * |y₁ - y₂|) ∧
      ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ∀ y₁ y₂ : ℝ,
        |bStrat (Φ z₁ y₁) / J z₁ y₁ - bStrat (Φ z₂ y₂) / J z₂ y₂| ≤
          L * (1 + |y₁|) * |z₁ - z₂| + L * |y₁ - y₂| := Iff.rfl

/-- `constDispersionFlow` $\sigma_0$ satisfies `HasDossSussmannLipschitz` for $K$-Lipschitz $b$. -/
theorem hasDossSussmannLipschitz_constDispersionFlow (σ₀ : ℝ) {bStrat : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x₁ x₂, |bStrat x₁ - bStrat x₂| ≤ K * |x₁ - x₂|) :
    HasDossSussmannLipschitz (constDispersionFlow σ₀) constDispersionVar bStrat := by
  intro _ _; let M : ℝ := max 1 |σ₀|
  have hf : ∀ z₁ z₂ y₁ y₂ : ℝ, |constDispersionFlow σ₀ z₁ y₁ - constDispersionFlow σ₀ z₂ y₂| ≤
      M * (1 + |y₁|) * |z₁ - z₂| + M * |y₁ - y₂| := fun z₁ z₂ y₁ y₂ ↦ by
    have ha : |constDispersionFlow σ₀ z₁ y₁ - constDispersionFlow σ₀ z₂ y₂| ≤
        |y₁ - y₂| + |σ₀| * |z₁ - z₂| := by
      rw [show constDispersionFlow σ₀ z₁ y₁ - constDispersionFlow σ₀ z₂ y₂ =
        (y₁ - y₂) + σ₀ * (z₁ - z₂) by simp [constDispersionFlow_apply]; ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul])
    have hM_nn : 0 ≤ M := by positivity
    linarith [le_mul_of_one_le_left (abs_nonneg (y₁ - y₂)) (le_max_left 1 |σ₀|),
      mul_le_mul_of_nonneg_right (by nlinarith [le_max_right 1 |σ₀|, abs_nonneg y₁] :
        |σ₀| ≤ M * (1 + |y₁|)) (abs_nonneg (z₁ - z₂))]
  refine ⟨K * M, M, by positivity, by positivity, fun z₁ _ z₂ _ ↦ hf z₁ z₂,
    fun z₁ _ z₂ _ y₁ y₂ ↦ ?_⟩; simp only [constDispersionVar_apply, div_one]
  exact (hb _ _).trans <| (mul_le_mul_of_nonneg_left (hf z₁ z₂ y₁ y₂) hK).trans_eq (by ring)

/-- `linDispersionFlow` $\sigma_0$ satisfies `HasDossSussmannLipschitz` for linear drift $c x$. -/
theorem hasDossSussmannLipschitz_linDispersionFlow_linear (σ₀ c : ℝ) :
    HasDossSussmannLipschitz (linDispersionFlow σ₀) (linDispersionVar σ₀) (fun x ↦ c * x) := by
  intro R _; let M : ℝ := Real.exp (|σ₀| * R) * max 1 |σ₀|
  refine ⟨|c|, M, abs_nonneg c, by positivity, fun z₁ hz₁ z₂ hz₂ y₁ y₂ ↦ ?_,
    fun z₁ _ z₂ _ y₁ y₂ ↦ ?_⟩
  · have h_exp : ∀ z ∈ Icc (-R) R, Real.exp (σ₀ * z) ≤ Real.exp (|σ₀| * R) := fun z hz ↦
      Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg σ₀)
    have hexp_diff : |Real.exp (σ₀ * z₁) - Real.exp (σ₀ * z₂)| ≤
        Real.exp (|σ₀| * R) * |σ₀| * |z₁ - z₂| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (by simpa using ((hasDerivAt_id u).const_mul σ₀).exp :
          HasDerivAt (fun r ↦ Real.exp (σ₀ * r)) (Real.exp (σ₀ * u) * σ₀) u).hasDerivWithinAt)
        (fun u hu ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                       exact mul_le_mul_of_nonneg_right (h_exp u (uIcc_subset_Icc hz₂ hz₁ hu))
                         (abs_nonneg σ₀)) (convex_uIcc z₂ z₁) left_mem_uIcc right_mem_uIcc
    have htri : |linDispersionFlow σ₀ z₁ y₁ - linDispersionFlow σ₀ z₂ y₂| ≤
        |y₁| * (Real.exp (|σ₀| * R) * |σ₀| * |z₁ - z₂|) + |y₁ - y₂| * Real.exp (|σ₀| * R) := by
      rw [show linDispersionFlow σ₀ z₁ y₁ - linDispersionFlow σ₀ z₂ y₂ =
        y₁ * (Real.exp (σ₀ * z₁) - Real.exp (σ₀ * z₂)) + (y₁ - y₂) * Real.exp (σ₀ * z₂) by
          simp [linDispersionFlow_apply]; ring]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hexp_diff (abs_nonneg y₁)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (h_exp z₂ hz₂) (abs_nonneg _)
    have hm1 : |y₁ - y₂| * Real.exp (|σ₀| * R) ≤ M * |y₁ - y₂| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.exp_nonneg _) (le_max_left 1 |σ₀|)) (abs_nonneg _)
    have hm2 : |y₁| * (Real.exp (|σ₀| * R) * |σ₀| * |z₁ - z₂|) ≤ M * (1 + |y₁|) * |z₁ - z₂| :=
      (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by
        have h1 : Real.exp (|σ₀| * R) * |σ₀| ≤ M :=
          mul_le_mul_of_nonneg_left (le_max_right 1 |σ₀|) (Real.exp_nonneg _)
        nlinarith [show 0 ≤ M by positivity, abs_nonneg y₁]) (abs_nonneg _)); linarith
  · have hsimp : ∀ z y, c * linDispersionFlow σ₀ z y / linDispersionVar σ₀ z y = c * y := fun z y ↦
      by rw [linDispersionFlow_apply, linDispersionVar_apply, ← mul_assoc]
         exact mul_div_cancel_right₀ (c * y) (Real.exp_pos _).ne'
    rw [hsimp, hsimp, ← mul_sub, abs_mul]
    linarith [show 0 ≤ |c| * (1 + |y₁|) * |z₁ - z₂| by positivity]

/-- Negative witness for `HasDossSussmannLipschitz`: $b_{\mathrm{Strat}}(x) = x^2$. -/
theorem not_hasDossSussmannLipschitz_constDispersionFlow_sq :
    ¬ HasDossSussmannLipschitz (constDispersionFlow 0) constDispersionVar (fun x ↦ x ^ 2) := by
  intro h; obtain ⟨L, _, hL, _, _, hG⟩ := h 0 le_rfl; have hpos : 0 < L + 1 := by linarith
  have htest := hG 0 (by simp) 0 (by simp) (L + 1) 0
  simp only [constDispersionFlow_apply, mul_zero, add_zero, constDispersionVar_apply, div_one,
    zero_pow two_ne_zero, sub_zero, abs_zero] at htest
  rw [abs_of_pos (sq_pos_of_pos hpos), abs_of_pos hpos] at htest; nlinarith

section PicardAndPathSpace
variable {Φ J : ℝ → ℝ → ℝ} {bStrat : ℝ → ℝ}

private lemma continuous_reduced_map (hL : HasDossSussmannLipschitz Φ J bStrat) :
    Continuous (fun p : ℝ × ℝ ↦ bStrat (Φ p.1 p.2) / J p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨z₀, y₀⟩; let R : ℝ := |z₀| + 1
  obtain ⟨L, _, _, _, _, hG⟩ := hL R (by positivity)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by simpa using (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    L * (1 + |y₀|) * |z₀ - p.1| + L * |y₀ - p.2|).continuousAt.tendsto (x := (z₀, y₀)))
  filter_upwards [Metric.ball_mem_nhds (z₀, y₀) zero_lt_one] with ⟨z, y⟩ hdist
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hdist
  have hz_mem : z ∈ Icc (-R) R := abs_le.mp <| by
    have htri : |z| ≤ |z - z₀| + |z₀| := by simpa using abs_add_le (z - z₀) z₀
    dsimp [R]; linarith [hdist.1]
  simp only [Real.norm_eq_abs, abs_abs]; rw [abs_sub_comm]
  exact hG z₀ (abs_le.mp (by dsimp [R]; linarith)) z hz_mem y₀ y

private lemma continuous_reducedField_along (hL : HasDossSussmannLipschitz Φ J bStrat)
    {w Z : ℝ≥0 → ℝ} (hw : Continuous w) (hZ : Continuous Z) : Continuous (fun s : ℝ ↦
      dossSussmannReducedField Φ J bStrat w s.toNNReal (Z s.toNNReal)) :=
  (continuous_reduced_map hL).comp (((hw.comp continuous_real_toNNReal).sub continuous_const).prodMk
    (hZ.comp continuous_real_toNNReal))

/-- Picard iteration sequence for the Doss–Sussmann reduced integral equation. -/
@[expose]
noncomputable def dossSussmannPicard (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ) (w : ℝ≥0 → ℝ) :
    ℕ → ℝ≥0 → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t ↦ x₀ + ∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField Φ J bStrat w s.toNNReal
      (dossSussmannPicard Φ J bStrat x₀ w n s.toNNReal)

/-- Recursive function-level definition of `dossSussmannPicard`. -/
lemma dossSussmannPicard_def (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ) (w : ℝ≥0 → ℝ) :
    dossSussmannPicard Φ J bStrat x₀ w = Nat.rec (fun _ ↦ x₀) (fun _ Yn t ↦ x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField Φ J bStrat w s.toNNReal (Yn s.toNNReal)) :=
  by ext n t; induction n generalizing t with
     | zero => rfl | succ n ih => simp [dossSussmannPicard, funext ih]

/-- Zeroth Picard iterate equals the constant initial state $x_0$. -/
@[simp, grind =] lemma dossSussmannPicard_zero (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : dossSussmannPicard Φ J bStrat x₀ w 0 t = x₀ := rfl

/-- One-step Picard integral recursion at iterate $n + 1$. -/
@[simp, grind =] lemma dossSussmannPicard_succ (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ)
    (w : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) : dossSussmannPicard Φ J bStrat x₀ w (n + 1) t = x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField Φ J bStrat w s.toNNReal
        (dossSussmannPicard Φ J bStrat x₀ w n s.toNNReal) := rfl

/-- Every Picard iterate takes the initial value $x_0$ at $t = 0$. -/
@[simp, grind =] lemma dossSussmannPicard_apply_zero (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ)
    (w : ℝ≥0 → ℝ) (n : ℕ) : dossSussmannPicard Φ J bStrat x₀ w n 0 = x₀ := by cases n <;> simp

/-- Canonical reduced solution $\mathcal{Y}(x_0, w)$, pointwise limit of `dossSussmannPicard`. -/
@[expose]
noncomputable def dossSussmannReducedSolution (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop (fun n ↦ dossSussmannPicard Φ J bStrat x₀ w n t)

/-- Function-level definition of `dossSussmannReducedSolution`. -/
lemma dossSussmannReducedSolution_def (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ) (w : ℝ≥0 → ℝ) :
    dossSussmannReducedSolution Φ J bStrat x₀ w =
      fun t ↦ limUnder atTop (fun n ↦ dossSussmannPicard Φ J bStrat x₀ w n t) := rfl

/-- Pointwise evaluation formula for `dossSussmannReducedSolution`. -/
@[grind =] lemma dossSussmannReducedSolution_apply (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ)
    (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) : dossSussmannReducedSolution Φ J bStrat x₀ w t =
      limUnder atTop (fun n ↦ dossSussmannPicard Φ J bStrat x₀ w n t) := rfl

/-- Initial value $\mathcal{Y}(x_0, w)_0 = x_0$ of `dossSussmannReducedSolution`. -/
@[simp, grind =] lemma dossSussmannReducedSolution_apply_zero (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ)
    (x₀ : ℝ) (w : ℝ≥0 → ℝ) : dossSussmannReducedSolution Φ J bStrat x₀ w 0 = x₀ := by
  simpa [dossSussmannReducedSolution_apply] using
    (tendsto_const_nhds (x := x₀) (f := atTop (α := ℕ))).limUnder_eq

/-- Canonical Doss–Sussmann solution $\mathcal{X}(x_0, w)_t = \Phi(w_t - w_0, \mathcal{Y}_t)$. -/
@[expose]
noncomputable def dossSussmannSolution (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ) (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) : ℝ := dossSussmannReconstruct Φ w (dossSussmannReducedSolution Φ J bStrat x₀ w) t

/-- Function-level definition of `dossSussmannSolution`. -/
lemma dossSussmannSolution_def (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ) (w : ℝ≥0 → ℝ) :
    dossSussmannSolution Φ J bStrat x₀ w =
      dossSussmannReconstruct Φ w (dossSussmannReducedSolution Φ J bStrat x₀ w) := rfl

/-- Pointwise evaluation formula for `dossSussmannSolution`. -/
@[simp, grind =] lemma dossSussmannSolution_apply (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : dossSussmannSolution Φ J bStrat x₀ w t =
      Φ (w t - w 0) (dossSussmannReducedSolution Φ J bStrat x₀ w t) := rfl

private lemma continuous_dossSussmannPicard (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) : ∀ n : ℕ, Continuous (dossSussmannPicard Φ J bStrat x₀ w n)
  | 0 => continuous_const
  | n + 1 =>
    let hint := continuous_reducedField_along hL hw (continuous_dossSussmannPicard hL x₀ hw n)
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a c ↦ hint.intervalIntegrable a c) 0).comp NNReal.continuous_coe)

private lemma exists_driver_band_bound {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ≥0) T, w s - w 0 ∈ Icc (-R) R := by
  obtain ⟨s₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity))
    (continuous_abs.comp (hw.sub continuous_const)).continuousOn
  exact ⟨|w s₀ - w 0|, abs_nonneg _, fun s hs ↦ abs_le.mp (hmax hs)⟩

private noncomputable def supDiffOn (f g : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  sSup ((fun s ↦ |f s - g s|) '' Icc 0 T)

private lemma abs_sub_le_supDiffOn {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {T s : ℝ≥0} (hs : s ∈ Icc (0 : ℝ≥0) T) : |f s - g s| ≤ supDiffOn f g T :=
  le_csSup (isCompact_Icc.image (continuous_abs.comp (hf.sub hg))).bddAbove (mem_image_of_mem _ hs)

private lemma supDiffOn_nonneg {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) (T : ℝ≥0) :
    0 ≤ supDiffOn f g T :=
  (abs_nonneg (f 0 - g 0)).trans (abs_sub_le_supDiffOn hf hg ⟨by positivity, by positivity⟩)

private lemma tendsto_supDiffOn_zero {F : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hF : ∀ n, Continuous (F n))
    (hg : Continuous g) (T : ℝ≥0) (hunif : TendstoUniformlyOn F g atTop (Icc (0 : ℝ≥0) T)) :
    Tendsto (fun n ↦ supDiffOn g (F n) T) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supDiffOn_nonneg hg (hF n) T)]
    exact (csSup_le ((nonempty_Icc.mpr (by positivity : (0 : ℝ≥0) ≤ T)).image _)
      (forall_mem_image.mpr fun s hs ↦ (Real.dist_eq (g s) (F n s) ▸ hn s hs).le)).trans_lt
      (half_lt_self hε)

private lemma tendstoUniformlyOn_of_le_zero {α : Type*} {F : ℕ → α → ℝ} {g : α → ℝ} {S : Set α}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ t ∈ S, |g t - F n t| ≤ e n) : TendstoUniformlyOn F g atTop S :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    filter_upwards [hle, he.eventually (gt_mem_nhds hε)] with n hn hne t ht
    exact Real.dist_eq (g t) (F n t) ▸ (hn t ht).trans_lt hne

private lemma reduced_solution_diff_bound {R L B Δ : ℝ} (hL_nn : 0 ≤ L)
    (hG : ∀ z₁ ∈ Icc (-R) R, ∀ z₂ ∈ Icc (-R) R, ∀ y₁ y₂ : ℝ,
      |bStrat (Φ z₁ y₁) / J z₁ y₁ - bStrat (Φ z₂ y₂) / J z₂ y₂| ≤
        L * (1 + |y₁|) * |z₁ - z₂| + L * |y₁ - y₂|)
    (hL_all : HasDossSussmannLipschitz Φ J bStrat) {x₁ x₂ : ℝ} {w₁ w₂ Y₁ Y₂ : ℝ≥0 → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hY₁ : SolvesDossSussmannReduced Φ J bStrat x₁ w₁ Y₁)
    (hY₂ : SolvesDossSussmannReduced Φ J bStrat x₂ w₂ Y₂) {T : ℝ≥0}
    (hw₁R : ∀ s ∈ Icc (0 : ℝ≥0) T, w₁ s - w₁ 0 ∈ Icc (-R) R)
    (hw₂R : ∀ s ∈ Icc (0 : ℝ≥0) T, w₂ s - w₂ 0 ∈ Icc (-R) R)
    (hB : ∀ s ∈ Icc (0 : ℝ≥0) T, |Y₁ s| ≤ B) (hB_nn : 0 ≤ B)
    (hΔ : ∀ s ∈ Icc (0 : ℝ≥0) T, |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)| ≤ Δ) (hΔ_nn : 0 ≤ Δ)
    {t : ℝ≥0} (ht : t ∈ Icc (0 : ℝ≥0) T) :
    |Y₁ t - Y₂ t| ≤ Real.exp (L * (t : ℝ)) * (|x₁ - x₂| + (T : ℝ) * L * (1 + B) * Δ) := by
  let u : ℝ → ℝ := fun r ↦ |Y₁ r.toNNReal - Y₂ r.toNNReal|
  let F₁ : ℝ → ℝ := fun s ↦ dossSussmannReducedField Φ J bStrat w₁ s.toNNReal (Y₁ s.toNNReal)
  let F₂ : ℝ → ℝ := fun s ↦ dossSussmannReducedField Φ J bStrat w₂ s.toNNReal (Y₂ s.toNNReal)
  have hu : Continuous u := continuous_abs.comp ((hY₁.continuous.comp continuous_real_toNNReal).sub
    (hY₂.continuous.comp continuous_real_toNNReal)); have hle : ∀ r ∈ Icc (0 : ℝ) T,
      u r ≤ (|x₁ - x₂| + (T : ℝ) * L * (1 + B) * Δ) + L * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr; let r₀ : ℝ≥0 := r.toNNReal; have hr₀_coe := Real.coe_toNNReal r hr.1
    have hf1 : Continuous F₁ := continuous_reducedField_along hL_all hw₁ hY₁.continuous
    have hf2 : Continuous F₂ := continuous_reducedField_along hL_all hw₂ hY₂.continuous
    have hdiff : Y₁ r₀ - Y₂ r₀ = (x₁ - x₂) + ∫ s in (0 : ℝ)..r, (F₁ s - F₂ s) := by
      have h1 : Y₁ r₀ = x₁ + ∫ s in (0 : ℝ)..r, F₁ s := hr₀_coe ▸ hY₁.eq_at r₀
      have h2 : Y₂ r₀ = x₂ + ∫ s in (0 : ℝ)..r, F₂ s := hr₀_coe ▸ hY₂.eq_at r₀
      rw [show Y₁ r₀ - Y₂ r₀ = (x₁ - x₂) + ((∫ s in (0 : ℝ)..r, F₁ s) - ∫ s in (0 : ℝ)..r, F₂ s)
          by linarith,
        ← intervalIntegral.integral_sub (hf1.intervalIntegrable 0 r) (hf2.intervalIntegrable 0 r)]
    have habs : |∫ s in (0 : ℝ)..r, (F₁ s - F₂ s)| ≤
        ∫ s in (0 : ℝ)..r, (L * (1 + B) * Δ + L * u s) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hr.1).trans
        (intervalIntegral.integral_mono_on hr.1
          ((continuous_abs.comp (hf1.sub hf2)).intervalIntegrable 0 r)
          ((continuous_const.add (hu.const_mul L)).intervalIntegrable 0 r) fun s hs ↦ ?_)
      have hsm : s.toNNReal ∈ Icc (0 : ℝ≥0) T :=
        ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hr.2)⟩
      have hlip := hG (w₁ s.toNNReal - w₁ 0) (hw₁R s.toNNReal hsm)
        (w₂ s.toNNReal - w₂ 0) (hw₂R s.toNNReal hsm) (Y₁ s.toNNReal) (Y₂ s.toNNReal)
      have hp : L * (1 + |Y₁ s.toNNReal|) *
          |(w₁ s.toNNReal - w₁ 0) - (w₂ s.toNNReal - w₂ 0)| ≤ L * (1 + B) * Δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hB s.toNNReal hsm]) hL_nn)
          (hΔ s.toNNReal hsm) (abs_nonneg _) (by positivity)
      dsimp only [F₁, F₂]; rw [dossSussmannReducedField_apply, dossSussmannReducedField_apply]
      linarith
    have hsp : ∫ s in (0 : ℝ)..r, (L * (1 + B) * Δ + L * u s) =
        r * (L * (1 + B) * Δ) + L * ∫ s in (0 : ℝ)..r, u s := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
        ((hu.const_mul L).intervalIntegrable 0 r), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    have htri := hdiff ▸ abs_add_le (x₁ - x₂) (∫ s in (0 : ℝ)..r, (F₁ s - F₂ s))
    change |Y₁ r₀ - Y₂ r₀| ≤ (|x₁ - x₂| + (T : ℝ) * L * (1 + B) * Δ) + L * ∫ s in (0 : ℝ)..r, u s
    nlinarith [hr.2, show 0 ≤ L * (1 + B) * Δ by positivity]
  simpa [u, mul_comm] using TauCeti.le_mul_exp_of_le_add_mul_integral hu.continuousOn hL_nn hle
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩

private lemma tendstoUniformlyOn_dossSussmannPicard (hL : HasDossSussmannLipschitz Φ J bStrat)
    (x₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    TendstoUniformlyOn (dossSussmannPicard Φ J bStrat x₀ w)
      (dossSussmannReducedSolution Φ J bStrat x₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  obtain ⟨R, hR, hwR⟩ := exists_driver_band_bound hw T; obtain ⟨L, _, hL_nn, _, _, hG⟩ := hL R hR
  let P := dossSussmannPicard Φ J bStrat x₀ w; let B₀ : ℝ := supDiffOn (P 1) (P 0) T
  have hPc := continuous_dossSussmannPicard hL x₀ hw
  have hB₀ : 0 ≤ B₀ := supDiffOn_nonneg (hPc 1) (hPc 0) T
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      |P (n + 1) t - P n t| ≤ B₀ * ((L * (t : ℝ)) ^ n / n.factorial) := by
    intro n; induction n with
    | zero =>
      intro t ht; simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
        abs_sub_le_supDiffOn (hPc 1) (hPc 0) ht
    | succ n ih =>
      intro t ht; have hf0 := continuous_reducedField_along hL hw (hPc n)
      have hf1 := continuous_reducedField_along hL hw (hPc (n + 1))
      change |(x₀ + ∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField Φ J bStrat w s.toNNReal
          (P (n + 1) s.toNNReal)) - (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          dossSussmannReducedField Φ J bStrat w s.toNNReal (P n s.toNNReal))| ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (hf1.intervalIntegrable (μ := volume) 0 t) (hf0.intervalIntegrable (μ := volume) 0 t)]
      refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans
        ((intervalIntegral.integral_mono_on t.coe_nonneg
          ((continuous_abs.comp (hf1.sub hf0)).intervalIntegrable 0 t)
          ((by fun_prop : Continuous fun s : ℝ ↦
            (B₀ * L ^ (n + 1) / n.factorial) * s ^ n).intervalIntegrable 0 t)
          fun s hs ↦ ?_).trans_eq ?_)
      · have hs_coe := Real.coe_toNNReal s hs.1; have hsm : s.toNNReal ∈ Icc (0 : ℝ≥0) T :=
          ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))⟩
        have hlip := hG (w s.toNNReal - w 0) (hwR s.toNNReal hsm)
          (w s.toNNReal - w 0) (hwR s.toNNReal hsm) (P (n + 1) s.toNNReal) (P n s.toNNReal)
        simp only [sub_self, abs_zero, mul_zero, zero_add] at hlip
        have hih := ih s.toNNReal hsm; rw [hs_coe] at hih
        exact hlip.trans ((mul_le_mul_of_nonneg_left hih hL_nn).trans_eq
          (by rw [mul_pow, pow_succ]; ring))
      · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity,
          (Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero n)]
  let d : ℕ → ℝ := fun n ↦ B₀ * ((L * (T : ℝ)) ^ n / n.factorial)
  have hd_sum : Summable d := (Real.summable_pow_div_factorial (L * (T : ℝ))).mul_left B₀
  have hdist : ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ n : ℕ, dist (P n t) (P (n + 1) t) ≤ d n := fun t ht n ↦ by
    rw [Real.dist_eq, abs_sub_comm]; exact (hstep n t ht).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hL_nn) n) (Nat.cast_nonneg _)) hB₀)
  refine tendstoUniformlyOn_of_le_zero (e := fun n ↦ ∑' k, d (k + n)) (tendsto_sum_nat_add d)
    (Eventually.of_forall fun n t ht ↦ ?_); rw [abs_sub_comm, ← Real.dist_eq]
  have hpt : Tendsto (fun k ↦ P k t) atTop (𝓝 (dossSussmannReducedSolution Φ J bStrat x₀ w t)) :=
    (cauchySeq_of_dist_le_of_summable d (hdist t ht) hd_sum).tendsto_limUnder
  simpa [add_comm] using dist_le_tsum_of_dist_le_of_tendsto d (hdist t ht) hd_sum hpt n

/-- Global existence for `SolvesDossSussmannReduced` under `HasDossSussmannLipschitz` along $w$. -/
theorem solvesDossSussmannReduced_dossSussmannReducedSolution
    (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesDossSussmannReduced Φ J bStrat x₀ w (dossSussmannReducedSolution Φ J bStrat x₀ w) := by
  let Y := dossSussmannReducedSolution Φ J bStrat x₀ w
  have hPc := continuous_dossSussmannPicard hL x₀ hw
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦
    ((tendstoUniformlyOn_dossSussmannPicard hL x₀ hw (t + 1)).continuousOn
      (Frequently.of_forall fun n ↦ (hPc n).continuousOn)).continuousAt
      (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨by positivity, le_of_lt hs⟩)
  refine ⟨hYc, fun t ↦ ?_⟩; obtain ⟨R, hR, hwR⟩ := exists_driver_band_bound hw t
  obtain ⟨L, _, hL_nn, _, _, hG⟩ := hL R hR; let P := dossSussmannPicard Φ J bStrat x₀ w
  have hunif := tendstoUniformlyOn_dossSussmannPicard hL x₀ hw t
  have he0 : Tendsto (fun n ↦ L * supDiffOn Y (P n) t * |(t : ℝ) - 0|) atTop (𝓝 0) := by
    simpa using ((tendsto_supDiffOn_zero hPc hYc t hunif).const_mul L).mul_const |(t : ℝ) - 0|
  have hint : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField Φ J bStrat w
      s.toNNReal (P n s.toNNReal)) atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
        dossSussmannReducedField Φ J bStrat w s.toNNReal (Y s.toNNReal))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) he0
    rw [← intervalIntegral.integral_sub ((continuous_reducedField_along hL hw
      (hPc n)).intervalIntegrable (μ := volume) 0 t)
      ((continuous_reducedField_along hL hw hYc).intervalIntegrable (μ := volume) 0 t)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le t.coe_nonneg] at hs
    have hsm : s.toNNReal ∈ Icc (0 : ℝ≥0) t := ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hlip := hG (w s.toNNReal - w 0) (hwR s.toNNReal hsm)
      (w s.toNNReal - w 0) (hwR s.toNNReal hsm) (P n s.toNNReal) (Y s.toNNReal)
    simp only [sub_self, abs_zero, mul_zero, zero_add] at hlip; rw [Real.norm_eq_abs]
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
    rw [abs_sub_comm]; exact abs_sub_le_supDiffOn hYc (hPc n) hsm
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr
    (hunif.tendsto_at ⟨by positivity, le_rfl⟩)) (tendsto_const_nhds.add hint)

/-- Pathwise uniqueness for `SolvesDossSussmannReduced` under `HasDossSussmannLipschitz`. -/
theorem eq_dossSussmannReducedSolution_of_solvesDossSussmannReduced
    (hL : HasDossSussmannLipschitz Φ J bStrat) {x₀ : ℝ} {w Y : ℝ≥0 → ℝ} (hw : Continuous w)
    (hY : SolvesDossSussmannReduced Φ J bStrat x₀ w Y) :
    Y = dossSussmannReducedSolution Φ J bStrat x₀ w := by
  ext t; obtain ⟨R, hR, hwR⟩ := exists_driver_band_bound hw t
  obtain ⟨L, _, hL_nn, _, _, hG⟩ := hL R hR
  have hle := reduced_solution_diff_bound hL_nn hG hL hw hw hY
    (solvesDossSussmannReduced_dossSussmannReducedSolution hL x₀ hw) hwR hwR (B := supDiffOn Y 0 t)
    (fun s hs ↦ by simpa using abs_sub_le_supDiffOn hY.continuous (g := 0) continuous_const hs)
    (supDiffOn_nonneg hY.continuous (g := 0) continuous_const t)
    (Δ := 0) (fun _ _ ↦ by simp) le_rfl ⟨by positivity, le_rfl⟩
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Global existence and uniqueness for `SolvesDossSussmannReduced` along any continuous $w$. -/
theorem existsUnique_solvesDossSussmannReduced (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → ℝ, SolvesDossSussmannReduced Φ J bStrat x₀ w Y :=
  ⟨dossSussmannReducedSolution Φ J bStrat x₀ w,
    solvesDossSussmannReduced_dossSussmannReducedSolution hL x₀ hw,
    fun _ hY ↦ eq_dossSussmannReducedSolution_of_solvesDossSussmannReduced hL hw hY⟩

/-- Continuity of the reconstructed trajectory $\mathcal{X}(x_0, w)$ on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_dossSussmannSolution {σ : ℝ → ℝ} (hflow : IsGlobalDispersionFlow σ Φ J)
    (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (dossSussmannSolution Φ J bStrat x₀ w) :=
  hflow.continuous_comp₂ (hw.sub continuous_const)
    (solvesDossSussmannReduced_dossSussmannReducedSolution hL x₀ hw).continuous

private lemma driver_inc_le_two_supDiffOn {w₁ w₂ : ℝ≥0 → ℝ} (hw₁ : Continuous w₁)
    (hw₂ : Continuous w₂) {T s : ℝ≥0} (hs : s ∈ Icc (0 : ℝ≥0) T) :
    |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)| ≤ 2 * supDiffOn w₁ w₂ T := by
  rw [show (w₁ s - w₁ 0) - (w₂ s - w₂ 0) = (w₁ s - w₂ s) + -(w₁ 0 - w₂ 0) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_neg]
  linarith [abs_sub_le_supDiffOn hw₁ hw₂ (T := T) ⟨by positivity, by positivity⟩,
    abs_sub_le_supDiffOn hw₁ hw₂ hs]

private lemma driver_seq_band_mem {w₁ w₂ : ℝ≥0 → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    {T : ℝ≥0} {R₀ : ℝ} (hw₁R : ∀ s ∈ Icc (0 : ℝ≥0) T, w₁ s - w₁ 0 ∈ Icc (-R₀) R₀)
    (hsup : supDiffOn w₁ w₂ T < 1) {s : ℝ≥0} (hs : s ∈ Icc (0 : ℝ≥0) T) :
    w₂ s - w₂ 0 ∈ Icc (-(R₀ + 2)) (R₀ + 2) := abs_le.mp <| by
  have h2 := driver_inc_le_two_supDiffOn hw₁ hw₂ hs; rw [abs_sub_comm] at h2
  have htri : |w₂ s - w₂ 0| ≤ |(w₂ s - w₂ 0) - (w₁ s - w₁ 0)| + |w₁ s - w₁ 0| := by
    simpa using abs_add_le ((w₂ s - w₂ 0) - (w₁ s - w₁ 0)) (w₁ s - w₁ 0)
  linarith [abs_le.mpr (hw₁R s hs)]

/-- Compact-horizon joint continuity of $(x_0, w) \mapsto \mathcal{Y}(x_0, w)$ on $[0, T]$. -/
theorem tendstoUniformlyOn_dossSussmannReducedSolution (hL : HasDossSussmannLipschitz Φ J bStrat)
    {x₀Seq : ℕ → ℝ} {x₀ : ℝ} (hx₀ : Tendsto x₀Seq atTop (𝓝 x₀)) {wSeq : ℕ → ℝ≥0 → ℝ} {w : ℝ≥0 → ℝ}
    (hwSeq : ∀ n, Continuous (wSeq n)) (hw : Continuous w) (T : ℝ≥0)
    (hunif_w : TendstoUniformlyOn wSeq w atTop (Icc (0 : ℝ≥0) T)) :
    TendstoUniformlyOn (fun n t ↦ dossSussmannReducedSolution Φ J bStrat (x₀Seq n) (wSeq n) t)
      (dossSussmannReducedSolution Φ J bStrat x₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  let Y := dossSussmannReducedSolution Φ J bStrat x₀ w
  have hY := solvesDossSussmannReduced_dossSussmannReducedSolution hL x₀ hw
  have hYn := fun n ↦ solvesDossSussmannReduced_dossSussmannReducedSolution hL (x₀Seq n) (hwSeq n)
  obtain ⟨R₀, hR₀, hwR₀⟩ := exists_driver_band_bound hw T
  obtain ⟨L, _, hL_nn, _, _, hG⟩ := hL (R₀ + 2) (by linarith); let BY : ℝ := supDiffOn Y 0 T
  have hBY : 0 ≤ BY := supDiffOn_nonneg hY.continuous (g := 0) continuous_const T
  have hew := tendsto_supDiffOn_zero hwSeq hw T hunif_w
  have hx0 : Tendsto (fun n ↦ |x₀ - x₀Seq n|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.mp hx₀
  refine tendstoUniformlyOn_of_le_zero (by
    simpa using (hx0.add ((hew.const_mul 2).const_mul ((T : ℝ) * L * (1 + BY)))).const_mul
      (Real.exp (L * (T : ℝ)))) ?_
  filter_upwards [hew.eventually (gt_mem_nhds zero_lt_one)] with n hnw t ht
  have hwR : ∀ s ∈ Icc (0 : ℝ≥0) T, w s - w 0 ∈ Icc (-(R₀ + 2)) (R₀ + 2) :=
    fun s hs ↦ ⟨by linarith [(hwR₀ s hs).1], by linarith [(hwR₀ s hs).2]⟩
  have h2ew := mul_nonneg zero_le_two (supDiffOn_nonneg hw (hwSeq n) T)
  exact (reduced_solution_diff_bound hL_nn hG hL hw (hwSeq n) hY (hYn n) hwR
    (fun s hs ↦ driver_seq_band_mem hw (hwSeq n) hwR₀ hnw hs)
    (fun s hs ↦ by simpa using abs_sub_le_supDiffOn hY.continuous (g := 0) continuous_const hs)
    hBY (fun s hs ↦ driver_inc_le_two_supDiffOn hw (hwSeq n) hs) h2ew ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hL_nn))
      (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) h2ew)))

/-- Compact-horizon joint continuity of $(x_0, w) \mapsto \mathcal{X}(x_0, w)$ on $[0, T]$. -/
theorem tendstoUniformlyOn_dossSussmannSolution (hL : HasDossSussmannLipschitz Φ J bStrat)
    {x₀Seq : ℕ → ℝ} {x₀ : ℝ} (hx₀ : Tendsto x₀Seq atTop (𝓝 x₀)) {wSeq : ℕ → ℝ≥0 → ℝ} {w : ℝ≥0 → ℝ}
    (hwSeq : ∀ n, Continuous (wSeq n)) (hw : Continuous w) (T : ℝ≥0)
    (hunif_w : TendstoUniformlyOn wSeq w atTop (Icc (0 : ℝ≥0) T)) :
    TendstoUniformlyOn (fun n t ↦ dossSussmannSolution Φ J bStrat (x₀Seq n) (wSeq n) t)
      (dossSussmannSolution Φ J bStrat x₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  have hunif_Y := tendstoUniformlyOn_dossSussmannReducedSolution hL hx₀ hwSeq hw T hunif_w
  let Y := dossSussmannReducedSolution Φ J bStrat x₀ w
  let Yn : ℕ → ℝ≥0 → ℝ := fun n ↦ dossSussmannReducedSolution Φ J bStrat (x₀Seq n) (wSeq n)
  have hY := solvesDossSussmannReduced_dossSussmannReducedSolution hL x₀ hw
  have hYn := fun n ↦ solvesDossSussmannReduced_dossSussmannReducedSolution hL (x₀Seq n) (hwSeq n)
  obtain ⟨R₀, hR₀, hwR₀⟩ := exists_driver_band_bound hw T
  obtain ⟨_, M, _, hM_nn, hΦ_lip, _⟩ := hL (R₀ + 2) (by linarith); let BY : ℝ := supDiffOn Y 0 T
  have hBY : 0 ≤ BY := supDiffOn_nonneg hY.continuous (g := 0) continuous_const T
  have hew := tendsto_supDiffOn_zero hwSeq hw T hunif_w
  have heY := tendsto_supDiffOn_zero (fun n ↦ (hYn n).continuous) hY.continuous T hunif_Y
  refine tendstoUniformlyOn_of_le_zero
    (by simpa using ((hew.const_mul 2).const_mul (M * (1 + BY))).add (heY.const_mul M)) ?_
  filter_upwards [hew.eventually (gt_mem_nhds zero_lt_one)] with n hnw t ht
  have hYt : |Y t| ≤ BY := by
    simpa using abs_sub_le_supDiffOn hY.continuous (g := 0) continuous_const ht
  rw [dossSussmannSolution_apply, dossSussmannSolution_apply]
  exact (hΦ_lip (w t - w 0) ⟨by linarith [(hwR₀ t ht).1], by linarith [(hwR₀ t ht).2]⟩
    (wSeq n t - wSeq n 0) (driver_seq_band_mem hw (hwSeq n) hwR₀ hnw ht) (Y t) (Yn n t)).trans
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hM_nn)
      (driver_inc_le_two_supDiffOn hw (hwSeq n) ht) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (abs_sub_le_supDiffOn hY.continuous (hYn n).continuous ht) hM_nn))

end PicardAndPathSpace

section WongZakaiAndAdapted
variable {σ bStrat : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}

/-- For $C^1$ drivers, `SolvesControlledIntegralODE` iff equal to `dossSussmannSolution`. -/
theorem solvesControlledIntegralODE_iff_eq_dossSussmannSolution
    (hflow : IsGlobalDispersionFlow σ Φ J) (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hb : Continuous bStrat)
    (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (X : ℝ≥0 → ℝ) : SolvesControlledIntegralODE bStrat σ x₀ w X ↔
      X = dossSussmannSolution Φ J bStrat x₀ (fun s : ℝ≥0 ↦ w s) := by
  let wNN : ℝ≥0 → ℝ := fun s ↦ w s
  have hwNN : Continuous wNN := hw.continuous.comp NNReal.continuous_coe; refine ⟨fun hX ↦ ?_, ?_⟩
  · let Y : ℝ≥0 → ℝ := fun t ↦ Φ (-(w t - w 0)) (X t)
    have hrec : dossSussmannReconstruct Φ wNN Y = X :=
      funext fun t ↦ hflow.apply_neg_self (w (t : ℝ) - w 0) (X t)
    rw [← hrec, eq_dossSussmannReducedSolution_of_solvesDossSussmannReduced hL hwNN
      ((solvesDossSussmannReduced_iff_solvesControlledIntegralODE hflow hΦ hb hw x₀ Y).mpr
        (hrec.symm ▸ hX)), dossSussmannSolution_def]
  · rintro rfl; exact (solvesDossSussmannReduced_iff_solvesControlledIntegralODE hflow hΦ hb hw x₀
      _).mp (solvesDossSussmannReduced_dossSussmannReducedSolution hL x₀ hwNN)

/-- Existence and uniqueness for `SolvesControlledIntegralODE` along any $C^1$ driver $w$. -/
theorem existsUnique_solvesControlledIntegralODE (hflow : IsGlobalDispersionFlow σ Φ J)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hb : Continuous bStrat)
    (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    ∃! X : ℝ≥0 → ℝ, SolvesControlledIntegralODE bStrat σ x₀ w X :=
  ⟨dossSussmannSolution Φ J bStrat x₀ (fun s : ℝ≥0 ↦ w s),
    (solvesControlledIntegralODE_iff_eq_dossSussmannSolution hflow hΦ hb hL x₀ hw _).mpr rfl,
    fun X hX ↦ (solvesControlledIntegralODE_iff_eq_dossSussmannSolution
      hflow hΦ hb hL x₀ hw X).mp hX⟩

/-- **Wong–Zakai theorem**: $C^1$-driven controlled ODE solutions converge uniformly on $[0, T]$
to `dossSussmannSolution` as $w^{(n)} \to w$ uniformly on $[0, T]$. -/
theorem tendstoUniformlyOn_wongZakai (hflow : IsGlobalDispersionFlow σ Φ J)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hb : Continuous bStrat)
    (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ) {wSeq : ℕ → ℝ → ℝ}
    (hwSeq : ∀ n, ContDiff ℝ 1 (wSeq n)) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0)
    (hunif_w : TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ wSeq n t) w atTop (Icc (0 : ℝ≥0) T))
    {XSeq : ℕ → ℝ≥0 → ℝ} (hXSeq : ∀ n, SolvesControlledIntegralODE bStrat σ x₀ (wSeq n) (XSeq n)) :
    TendstoUniformlyOn XSeq (dossSussmannSolution Φ J bStrat x₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  rw [funext fun n ↦ (solvesControlledIntegralODE_iff_eq_dossSussmannSolution hflow hΦ hb hL x₀
    (hwSeq n) (XSeq n)).mp (hXSeq n)]; exact tendstoUniformlyOn_dossSussmannSolution hL
    (tendsto_const_nhds (x := x₀) (f := atTop (α := ℕ)))
    (fun n ↦ (hwSeq n).continuous.comp NNReal.continuous_coe) hw T hunif_w

/-- Itô–Stratonovich Wong–Zakai corollary with Itô drift `stratonovichToItoDrift`. -/
theorem tendstoUniformlyOn_wongZakai_ito (hflow : IsGlobalDispersionFlow σ Φ J)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hb : Continuous bStrat)
    (hL : HasDossSussmannLipschitz Φ J bStrat) (x₀ : ℝ) {wSeq : ℕ → ℝ → ℝ}
    (hwSeq : ∀ n, ContDiff ℝ 1 (wSeq n)) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0)
    (hunif_w : TendstoUniformlyOn (fun n (t : ℝ≥0) ↦ wSeq n t) w atTop (Icc (0 : ℝ≥0) T))
    {XSeq : ℕ → ℝ≥0 → ℝ} (hXSeq : ∀ n, SolvesControlledIntegralODE bStrat σ x₀ (wSeq n) (XSeq n)) :
    TendstoUniformlyOn XSeq (dossSussmannSolution Φ J
      (itoToStratonovichDrift (stratonovichToItoDrift bStrat σ) σ) x₀ w) atTop (Icc 0 T) := by
  rw [itoToStratonovichDrift_stratonovichToItoDrift]
  exact tendstoUniformlyOn_wongZakai hflow hΦ hb hL x₀ hwSeq hw T hunif_w hXSeq

private lemma stronglyAdapted_dossSussmannPicard {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (hL : HasDossSussmannLipschitz Φ J bStrat) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ 0] ξ) {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω₀, Continuous (fun t ↦ W t ω₀)) : ∀ n : ℕ, StronglyAdapted ℱ
      (fun t ω₀ ↦ dossSussmannPicard Φ J bStrat (ξ ω₀) (fun s ↦ W s ω₀) n t)
  | 0 => fun t ↦ hξ.mono (ℱ.mono (by positivity))
  | n + 1 => by
    have ih := stronglyAdapted_dossSussmannPicard hL hξ hW_adap hW_cont n
    have hG := continuous_reduced_map hL
    have hprog : IsStronglyProgressive ℱ (fun s ω₀ ↦ dossSussmannReducedField Φ J bStrat
        (fun r ↦ W r ω₀) s (dossSussmannPicard Φ J bStrat (ξ ω₀) (fun r ↦ W r ω₀) n s)) :=
      (show StronglyAdapted ℱ _ from fun s ↦ hG.comp_stronglyMeasurable
        (((hW_adap s).sub ((hW_adap 0).mono (ℱ.mono (by positivity)))).prodMk
          (ih s))).isStronglyProgressive_of_isRightContinuous fun ω₀ ↦
        (hG.comp (((hW_cont ω₀).sub continuous_const).prodMk
          (continuous_dossSussmannPicard hL (ξ ω₀) (hW_cont ω₀) n))).isRightContinuous
    exact fun t ↦ (hξ.mono (ℱ.mono (by positivity))).add (hprog.stronglyAdapted_timeIntegral t)

/-- Strong $(\mathcal{F}_t)$-adaptedness of the reduced Doss–Sussmann solution process. -/
theorem stronglyAdapted_dossSussmannReducedSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (hL : HasDossSussmannLipschitz Φ J bStrat) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ 0] ξ) {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω₀, Continuous (fun t ↦ W t ω₀)) : StronglyAdapted ℱ
      (fun t ω₀ ↦ dossSussmannReducedSolution Φ J bStrat (ξ ω₀) (fun s ↦ W s ω₀) t) := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t; exact stronglyMeasurable_of_tendsto atTop
    (fun n ↦ stronglyAdapted_dossSussmannPicard hL hξ hW_adap hW_cont n t) (tendsto_pi_nhds.mpr
      fun ω₀ ↦ (tendstoUniformlyOn_dossSussmannPicard hL (ξ ω₀) (hW_cont ω₀) t).tendsto_at
        ⟨by positivity, le_rfl⟩)

/-- Strong $(\mathcal{F}_t)$-adaptedness of the reconstructed Doss–Sussmann solution process. -/
theorem stronglyAdapted_dossSussmannSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (hflow : IsGlobalDispersionFlow σ Φ J)
    (hL : HasDossSussmannLipschitz Φ J bStrat) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω₀, Continuous (fun t ↦ W t ω₀)) :
    StronglyAdapted ℱ (fun t ω₀ ↦ dossSussmannSolution Φ J bStrat (ξ ω₀) (fun s ↦ W s ω₀) t) :=
  fun t ↦ hflow.continuous_flow.comp_stronglyMeasurable (((hW_adap t).sub
    ((hW_adap 0).mono (ℱ.mono (by positivity)))).prodMk
    (stronglyAdapted_dossSussmannReducedSolution hL hξ hW_adap hW_cont t))

/-- Sample-path continuity of the reconstructed Doss–Sussmann solution process. -/
theorem continuous_dossSussmannSolution_samplePath {Ω : Type*}
    (hflow : IsGlobalDispersionFlow σ Φ J) (hL : HasDossSussmannLipschitz Φ J bStrat) (ξ : Ω → ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_cont : ∀ ω₀, Continuous (fun t ↦ W t ω₀)) (ω₀ : Ω) :
    Continuous (fun t ↦ dossSussmannSolution Φ J bStrat (ξ ω₀) (fun s ↦ W s ω₀) t) :=
  continuous_dossSussmannSolution hflow hL (ξ ω₀) (hW_cont ω₀)

end WongZakaiAndAdapted

end WellPosednessAndWongZakai

end ProbabilityTheory

end
