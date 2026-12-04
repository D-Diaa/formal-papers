module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleMoments
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleAvg
public import PaperLib.Probability.RandomMatrixUniversality.EdgeWignerTransfer

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deterministic Scale Bounds for the Macro-Stage Local Semicircle Bootstrap

Under standard Lean axioms, deterministic estimates powering the fixed-constant (`40000`-stage)
local semicircle
bootstrap in `LocalSemicircleBootstrap.lean`:

1. **Stability denominator bounds**: `im_le_norm_stabilityDenom`,
   `norm_stabilityDenom_le_norm_add_two`, `norm_le_four_mul_max_one_stabilityDenom`,
   `norm_stabDen_mono_im`.
2. **Diagonal imaginary-part envelope**: `diagImEnv`, `diagImEnv_mono_ratio`,
   `diagImEnv_le_three_halves_stabilityDenom`.
3. **Moment-scale comparisons**: `inv_le_avgMomScale`, `inv_sqrt_le_entryMomScale`,
   `avgMomScale_macro_div_le`, `avgMomScale_sharp_div_le`.
4. **Geometric-mesh root selection with direct initialization**:
   `norm_normTrace_sub_semicircle_of_geomMesh_init`.
5. **Bootstrap good set and deterministic macro-stage closure**: `bootstrapGoodSet`,
   `measurableSet_bootstrapGoodSet`, `bootstrapGoodSet_eta_drop`,
   `mem_bootstrapGoodSet_of_max_ten_four`, `bootstrap_stage_det`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory PaperLib.Probability Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Part 1: Asymptotic Power Helper and Stability Denominator Bounds -/
section StabilityBounds

/-- Elementary asymptotic dominance: for any `C : ℝ` and `a < b`, `C * N ^ a ≤ N ^ b` for all
sufficiently large `N : ℕ`. -/
theorem exists_nat_mul_rpow_le (C a b : ℝ) (hab : a < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (ht.eventually_ge_atTop (max C 1)).exists_forall_of_atTop
  refine ⟨max 1 N₁, le_max_left _ _, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_left 1 N₁).trans hN))
  have hba : C ≤ (N : ℝ) ^ (b - a) :=
    (le_max_left C 1).trans (hN₁ N ((le_max_right 1 N₁).trans hN))
  calc C * (N : ℝ) ^ a ≤ (N : ℝ) ^ (b - a) * (N : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hba (Real.rpow_nonneg hNpos.le a)
    _ = (N : ℝ) ^ b := by rw [← Real.rpow_add hNpos, sub_add_cancel]

/-- Lower bound `z.im ≤ ‖semicircleStabilityDenom 0 1 z‖` for `0 < z.im`. -/
theorem im_le_norm_stabilityDenom {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have him_m : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hβ_im : (semicircleStabilityDenom 0 1 z).im =
      2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
    rw [semicircleStabilityDenom_def]; simp [Complex.add_im, Complex.mul_im]
  exact (by linarith : z.im ≤ (semicircleStabilityDenom 0 1 z).im).trans
    ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- Upper bound `‖semicircleStabilityDenom 0 1 z‖ ≤ ‖z‖ + 2` for `0 < z.im`. -/
theorem norm_stabilityDenom_le_norm_add_two {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStabilityDenom 0 1 z‖ ≤ ‖z‖ + 2 := by
  rw [show semicircleStabilityDenom 0 1 z = 2 * resolventTransform (semicircleReal 0 1) z + z by
    rw [semicircleStabilityDenom_def]; simp]
  have hm1 := norm_resolventTransform_semicircleReal_le_one hz
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]; linarith

/-- Upper bound `‖z‖ ≤ 4 * max 1 ‖semicircleStabilityDenom 0 1 z‖` for `0 < z.im`. -/
theorem norm_le_four_mul_max_one_stabilityDenom {z : ℂ} (hz : 0 < z.im) :
    ‖z‖ ≤ 4 * max 1 ‖semicircleStabilityDenom 0 1 z‖ := by
  by_cases h4 : ‖z‖ ≤ 4
  · linarith [le_max_left (1 : ℝ) ‖semicircleStabilityDenom 0 1 z‖]
  · push Not at h4
    have h1 : ‖z‖ / 2 ≤ ‖z - 2‖ := by
      have h := norm_add_le (z - 2) (2 : ℂ); rw [sub_add_cancel, Complex.norm_ofNat] at h; linarith
    have h2 : ‖z‖ / 2 ≤ ‖z + 2‖ := by
      have h := norm_add_le (z + 2) (-2 : ℂ)
      rw [add_neg_cancel_right, norm_neg, Complex.norm_ofNat] at h; linarith
    have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
      rw [← norm_pow, semicircleStabilityDenom_sq (a := 0) (v := 1) hz, ← norm_mul]; congr 1; simp
      ring
    have hlin : ‖z‖ / 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by
        rw [hsq, sq]; exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
    linarith [le_max_right (1 : ℝ) ‖semicircleStabilityDenom 0 1 z‖]

/-- Monotonicity of `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖` on `(0, ∞)`. -/
theorem norm_stabDen_mono_im {E η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η₁ : ℂ))‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η₂ : ℂ))‖ := by
  let z₁ : ℂ := (E : ℂ) + Complex.I * (η₁ : ℂ)
  let z₂ : ℂ := (E : ℂ) + Complex.I * (η₂ : ℂ)
  have hz₁ : 0 < z₁.im := by simpa [z₁] using hη₁
  have hz₂ : 0 < z₂.im := by simpa [z₂] using hη₁.trans_le hle
  have hshift (a : ℝ) : ‖z₁ - (a : ℂ)‖ ≤ ‖z₂ - (a : ℂ)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [z₁, z₂, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]; nlinarith
  have hsq₁ : ‖semicircleStabilityDenom 0 1 z₁‖ ^ 2 = ‖z₁ - 2‖ * ‖z₁ + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq (a := 0) (v := 1) hz₁, ← norm_mul]; congr 1; simp
    ring
  have hsq₂ : ‖semicircleStabilityDenom 0 1 z₂‖ ^ 2 = ‖z₂ - 2‖ * ‖z₂ + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq (a := 0) (v := 1) hz₂, ← norm_mul]; congr 1; simp
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsq₁, hsq₂]
  exact mul_le_mul (by simpa using hshift 2) (by simpa [sub_neg_eq_add] using hshift (-2))
    (norm_nonneg _) (norm_nonneg _)

/-- Domain envelope bounds on `η`, `‖E + i η‖`, and `max 1 ‖β(E + i η)‖` when
`1 ≤ N`, `1 ≤ E ≤ 310 * N^(1/200)`, and `0 < η ≤ max 10 (4 * E)`. -/
theorem domain_norm_and_denom_le {N : ℕ} (hN : 1 ≤ N) {E η : ℝ}
    (hE1 : 1 ≤ E) (hE_ub : E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ))
    (hη_pos : 0 < η) (hη_ub : η ≤ max 10 (4 * E)) :
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    η ≤ 1240 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
      ‖z‖ ≤ 1550 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
      max 1 ‖semicircleStabilityDenom 0 1 z‖ ≤ 1552 * (N : ℝ) ^ (1 / 200 : ℝ) := by
  intro z
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hη_le : η ≤ 1240 * (N : ℝ) ^ (1 / 200 : ℝ) :=
    hη_ub.trans (max_le (by linarith) (by linarith))
  have hz_le : ‖z‖ ≤ 1550 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    have htri := norm_add_le (E : ℂ) (Complex.I * (η : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hη_pos.le] at htri
    exact htri.trans (by linarith)
  have hβ_le : ‖semicircleStabilityDenom 0 1 z‖ ≤ 1552 * (N : ℝ) ^ (1 / 200 : ℝ) :=
    (norm_stabilityDenom_le_norm_add_two (by simpa [z] using hη_pos)).trans (by linarith)
  exact ⟨hη_le, hz_le, max_le (by linarith) hβ_le⟩

end StabilityBounds

/-! ### Part 2: Diagonal Imaginary-Part Envelope `diagImEnv` -/
section DiagImEnvelope

/-- Diagonal imaginary-part envelope `I_env(N, E, η)` carried across all macro bootstrap stages. -/
def diagImEnv (N : ℕ) (E η : ℝ) : ℝ :=
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  let B : ℝ := max 1 ‖semicircleStabilityDenom 0 1 z‖
  2 * (resolventTransform (semicircleReal 0 1) z).im +
    (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * η) +
    (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N

/-- Definitional expansion of `ProbabilityTheory.diagImEnv`. -/
theorem diagImEnv_def (N : ℕ) (E η : ℝ) :
    diagImEnv N E η =
      let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
      let B : ℝ := max 1 ‖semicircleStabilityDenom 0 1 z‖
      2 * (resolventTransform (semicircleReal 0 1) z).im +
        (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * η) +
        (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N := by rfl

/-- Nonnegativity of `diagImEnv N E η` for `0 < η`. -/
theorem diagImEnv_nonneg {N : ℕ} {E η : ℝ} (hη : 0 < η) : 0 ≤ diagImEnv N E η := by
  rw [diagImEnv_def]; dsimp only
  have hm : 0 ≤ (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) (by simp [hη])).le
  have hB : 0 ≤ max 1 ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ :=
    le_trans zero_le_one (le_max_left _ _)
  positivity

/-- Ratio monotonicity of `diagImEnv`: if `1 ≤ N`, `0 < η' ≤ η_hi ≤ r * η'` (`1 ≤ r`), then
`diagImEnv N E η_hi ≤ r ^ 2 * diagImEnv N E η'`. -/
theorem diagImEnv_mono_ratio {N : ℕ} (hN : 1 ≤ N) {E η' η_hi r : ℝ}
    (hη' : 0 < η') (hle : η' ≤ η_hi) (hr : 1 ≤ r) (hratio : η_hi ≤ r * η') :
    diagImEnv N E η_hi ≤ r ^ 2 * diagImEnv N E η' := by
  have hη_hi : 0 < η_hi := hη'.trans_le hle
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [diagImEnv_def, diagImEnv_def]; dsimp only
  set z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
  set z_hi : ℂ := (E : ℂ) + Complex.I * (η_hi : ℂ)
  set B' : ℝ := max 1 ‖semicircleStabilityDenom 0 1 z'‖
  set B_hi : ℝ := max 1 ‖semicircleStabilityDenom 0 1 z_hi‖
  have hB'_nn : 0 ≤ B' := le_trans zero_le_one (le_max_left _ _)
  have hB_hi_le : B_hi ≤ r * B' :=
    max_le ((by linarith : (1 : ℝ) ≤ r * 1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)))
      ((norm_semicircleStabilityDenom_le_mul_of_im_le hη' hη_hi hr hratio).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)))
  have hr_le_sq : r ≤ r ^ 2 := by nlinarith
  have hm_pos : 0 ≤ (resolventTransform (semicircleReal 0 1) z').im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) (by simp [z', hη'])).le
  have ht1 : 2 * (resolventTransform (semicircleReal 0 1) z_hi).im ≤
      r ^ 2 * (2 * (resolventTransform (semicircleReal 0 1) z').im) := by
    have him := im_semicircle_mono_ratio (E := E) hη' hle
    have hdiv : η_hi / η' ≤ r := (div_le_iff₀ hη').mpr hratio
    nlinarith [mul_le_mul_of_nonneg_right hdiv hm_pos]
  have ht2 : (N : ℝ) ^ (1 / 1600 : ℝ) * B_hi ^ 2 / ((N : ℝ) * η_hi) ≤
      r ^ 2 * ((N : ℝ) ^ (1 / 1600 : ℝ) * B' ^ 2 / ((N : ℝ) * η')) := by
    have hBsq : B_hi ^ 2 ≤ r ^ 2 * B' ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hB_hi_le 2
    calc (N : ℝ) ^ (1 / 1600 : ℝ) * B_hi ^ 2 / ((N : ℝ) * η_hi)
        ≤ (N : ℝ) ^ (1 / 1600 : ℝ) * (r ^ 2 * B' ^ 2) / ((N : ℝ) * η') :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = _ := by ring
  have ht3 : (N : ℝ) ^ (1 / 1600 : ℝ) * B_hi / Real.sqrt N ≤
      r ^ 2 * ((N : ℝ) ^ (1 / 1600 : ℝ) * B' / Real.sqrt N) := by
    calc (N : ℝ) ^ (1 / 1600 : ℝ) * B_hi / Real.sqrt N
        ≤ (N : ℝ) ^ (1 / 1600 : ℝ) * (r * B') / Real.sqrt N := by gcongr
      _ ≤ (N : ℝ) ^ (1 / 1600 : ℝ) * (r ^ 2 * B') / Real.sqrt N := by gcongr
      _ = _ := by ring
  linarith

/-- On the bootstrap domain, `diagImEnv N E η ≤ (3 / 2) * ‖β(E + i η)‖` for all sufficiently
large `N`. -/
theorem diagImEnv_le_three_halves_stabilityDenom :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ E η : ℝ,
      1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
      (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η → η ≤ max 10 (4 * E) →
      (N : ℝ) ^ (3 / 1600 : ℝ) ≤
        (N : ℝ) * η * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ →
      diagImEnv N E η ≤
        (3 / 2 : ℝ) * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ := by
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_mul_rpow_le 4 (1 / 1600) (3 / 1600) (by norm_num)
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_mul_rpow_le 6208 (9 / 1600) (1 / 3 - 1 / 1600) (by norm_num)
  obtain ⟨N₃, _, hN₃⟩ :=
    exists_nat_mul_rpow_le 4 (1 / 1600 - 1 / 2) (-(1 : ℝ) / 3 - 1 / 3200) (by norm_num)
  obtain ⟨N₄, _, hN₄⟩ := exists_nat_mul_rpow_le 4 (1 / 1600) (1 / 2) (by norm_num)
  let N₀ : ℕ := max (max 1 N₁) (max N₂ (max N₃ N₄))
  refine ⟨N₀, by omega, fun N hN E η hE1 hE_ub hη_lb hη_ub hNηβ ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  set β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
  set B : ℝ := max 1 β
  have hz : 0 < z.im := by simp [z, hη_pos]
  have hβ_pos : 0 < β := norm_semicircleStabilityDenom_pos hz
  have hNη_lb : (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) ≤ (N : ℝ) * η := by
    calc (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left hη_lb hNpos.le
  have ⟨_, _, hB_ub⟩ := domain_norm_and_denom_le h1 hE1 hE_ub hη_pos hη_ub
  have hβ_ub : β ≤ 1552 * (N : ℝ) ^ (1 / 200 : ℝ) := (le_max_right 1 β).trans hB_ub
  have h1_le : 2 * (resolventTransform (semicircleReal 0 1) z).im ≤ β := by
    linarith [im_resolventTransform_semicircleReal_le_half_stabilityDenom (a := 0) hz]
  have ht2 : (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * η) ≤ (1 / 4 : ℝ) * β := by
    rw [div_le_iff₀ (mul_pos hNpos hη_pos)]
    by_cases hβ1 : β ≤ 1
    · rw [show B = 1 from max_eq_left hβ1, one_pow, mul_one]; have h4 := hN₁ N (by omega); linarith
    · push Not at hβ1; rw [show B = β from max_eq_right hβ1.le]
      have h4 := hN₂ N (by omega)
      have hprod : 4 * (N : ℝ) ^ (1 / 1600 : ℝ) * β ≤ (N : ℝ) * η := by
        calc 4 * (N : ℝ) ^ (1 / 1600 : ℝ) * β
            ≤ 4 * (N : ℝ) ^ (1 / 1600 : ℝ) * (1552 * (N : ℝ) ^ (1 / 200 : ℝ)) := by gcongr
          _ = 6208 * (N : ℝ) ^ (9 / 1600 : ℝ) := by
              rw [show (9 : ℝ) / 1600 = 1 / 1600 + 1 / 200 by norm_num, Real.rpow_add hNpos]; ring
          _ ≤ (N : ℝ) * η := h4.trans hNη_lb
      nlinarith
  have ht3 : (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤ (1 / 4 : ℝ) * β := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]
    by_cases hβ1 : β ≤ 1
    · rw [show B = 1 from max_eq_left hβ1, mul_one]
      have hβ_lb : (N : ℝ) ^ (-(1 : ℝ) / 3 - 1 / 3200) ≤ β := by
        calc (N : ℝ) ^ (-(1 : ℝ) / 3 - 1 / 3200)
            = Real.sqrt ((N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
          _ ≤ β := (Real.sqrt_le_sqrt hη_lb).trans
              (norm_stabilityDenom_ge_sqrt_im_of_one_le hE1 hη_pos)
      have h4 := hN₃ N (by omega)
      have hstep : 4 * (N : ℝ) ^ (1 / 1600 : ℝ) ≤ β * Real.sqrt N := by
        calc 4 * (N : ℝ) ^ (1 / 1600 : ℝ)
            = 4 * (N : ℝ) ^ (1 / 1600 - 1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
          _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - 1 / 3200) * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
          _ ≤ β * Real.sqrt N := by rw [← Real.sqrt_eq_rpow]; gcongr
      linarith
    · push Not at hβ1; rw [show B = β from max_eq_right hβ1.le]
      have h4 := hN₄ N (by omega); rw [← Real.sqrt_eq_rpow] at h4; nlinarith
  rw [diagImEnv_def]; dsimp only; linarith

end DiagImEnvelope

/-! ### Part 3: Lower and Upper Bounds on `avgMomScale` and `entryMomScale` -/
section MomScaleComparisons

/-- Lower bound `N⁻¹ ≤ avgMomScale N η M0 B0 I0 Cz` when `1 ≤ N`, `0 < η`, `1 ≤ M0`, `1 ≤ Cz`. -/
theorem inv_le_avgMomScale {N : ℕ} (hN : 1 ≤ N) {η M0 B0 I0 Cz : ℝ}
    (hη : 0 < η) (hM0 : 1 ≤ M0) (hCz : 1 ≤ Cz) :
    (N : ℝ)⁻¹ ≤ avgMomScale N η M0 B0 I0 Cz := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [avgMomScale_def]; dsimp only
  have ht1 : 0 ≤ Real.sqrt (B0 * I0) / ((N : ℝ) * η) := by positivity
  have ht3 : 0 ≤ (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) := by positivity
  have ht4 : 0 ≤ Real.sqrt (((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)) *
      ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) := Real.sqrt_nonneg _
  have ht5 : 0 ≤ M0 / Real.sqrt N * Real.sqrt ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)) := by
    positivity
  have ht6 : 0 ≤ Real.sqrt (M0 / Real.sqrt N) *
      (Real.sqrt ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)) *
        Real.sqrt (Real.sqrt ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)))) := by positivity
  have hM2 : (1 : ℝ) ≤ M0 ^ 2 := one_le_pow₀ hM0
  have h2 : (N : ℝ)⁻¹ ≤ Cz * M0 ^ 2 / (N : ℝ) := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) hNpos.le
  calc (N : ℝ)⁻¹ ≤ 1 * (Cz * M0 ^ 2 / (N : ℝ)) := by linarith
    _ ≤ M0 ^ 2 * (Cz * M0 ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hM2 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0)

/-- Lower bound `(√N)⁻¹ ≤ entryMomScale N η M0 I0 Cz` when `1 ≤ N`, `1 ≤ M0`, `1 ≤ Cz`. -/
theorem inv_sqrt_le_entryMomScale {N : ℕ} (hN : 1 ≤ N) {η M0 I0 Cz : ℝ}
    (hM0 : 1 ≤ M0) (hCz : 1 ≤ Cz) :
    (Real.sqrt N)⁻¹ ≤ entryMomScale N η M0 I0 Cz := by
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [entryMomScale_def]
  have h1 : (1 : ℝ) ≤ (Cz + M0) * M0 ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hM0]
  have h2 : (Real.sqrt N)⁻¹ ≤ Real.sqrt (I0 / ((N : ℝ) * η)) + M0 / Real.sqrt N := by
    have : (Real.sqrt N)⁻¹ ≤ M0 / Real.sqrt N := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hM0 hsNpos.le
    linarith [Real.sqrt_nonneg (I0 / ((N : ℝ) * η))]
  calc (Real.sqrt N)⁻¹ = 1 * (Real.sqrt N)⁻¹ := (one_mul _).symm
    _ ≤ (Cz + M0) * M0 ^ 2 * (Real.sqrt (I0 / ((N : ℝ) * η)) + M0 / Real.sqrt N) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma sqrt_mul_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, mul_assoc, ← Real.sqrt_mul hx] at hsq
  linarith

/-- Macro-stage upper bound on `avgMomScale / β` at upward-step parameters `M0 = 6 r`,
`B0 = 4 r² β`, `I0 ≤ 2 r³ β`, `Cz = 10 r B`. -/
theorem avgMomScale_macro_div_le {N : ℕ} (hN : 1 ≤ N) {η r β B I0 : ℝ}
    (hη : 0 < η) (hr : 1 ≤ r) (hβ : 0 < β) (hηβ : η ≤ β) (hB1 : 1 ≤ B)
    (hI0_ub : I0 ≤ 2 * r ^ 3 * β) (h6r : 6 * r ≤ r ^ 2 * ((N : ℝ) * η * β)) :
    avgMomScale N η (6 * r) (4 * r ^ 2 * β) I0 (10 * r * B) / β ≤
      14000 * r ^ 5 * (B / ((N : ℝ) * η) + (Real.sqrt N * Real.sqrt ((N : ℝ) * η * β))⁻¹) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (N : ℝ) * η := mul_pos hNpos hη
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set S₁ : ℝ := B / ((N : ℝ) * η)
  set S₂ : ℝ := (Real.sqrt N * Real.sqrt ((N : ℝ) * η * β))⁻¹
  have hS₁ : 0 ≤ S₁ := by positivity
  have hS₂ : 0 ≤ S₂ := by positivity
  set a : ℝ := (4 * r ^ 2 * β + 6 * r / ((N : ℝ) * η)) / ((N : ℝ) * η)
  set b : ℝ := 6 * r / Real.sqrt N
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have ha_le : a ≤ 5 * r ^ 2 * β / ((N : ℝ) * η) := by
    have h6div : 6 * r / ((N : ℝ) * η) ≤ r ^ 2 * β :=
      (div_le_iff₀ hDpos).mpr (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hDpos.le
  have ha_div_β : a / β ≤ 5 * r ^ 2 * S₁ := by
    calc a / β ≤ (5 * r ^ 2 * β / ((N : ℝ) * η)) / β := div_le_div_of_nonneg_right ha_le hβ.le
      _ = 5 * r ^ 2 * (1 / ((N : ℝ) * η)) := by field_simp [hDpos.ne', hβ.ne']
      _ ≤ 5 * r ^ 2 * S₁ := by gcongr; exact div_le_div_of_nonneg_right hB1 hDpos.le
  have hr23 : r ^ 2 ≤ r ^ 3 := by nlinarith [sq_nonneg r]
  have hT₁ : Real.sqrt (4 * r ^ 2 * β * I0) / ((N : ℝ) * η) / β ≤ 3 * r ^ 3 * S₁ := by
    have hsq : Real.sqrt (4 * r ^ 2 * β * I0) ≤ 3 * r ^ 3 * β := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hr56 : r ^ 5 ≤ r ^ 6 := by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 5]
      calc 4 * r ^ 2 * β * I0 ≤ 4 * r ^ 2 * β * (2 * r ^ 3 * β) := by gcongr
        _ ≤ (3 * r ^ 3 * β) ^ 2 := by nlinarith [sq_nonneg β, pow_nonneg (by linarith : 0 ≤ r) 5]
    calc Real.sqrt (4 * r ^ 2 * β * I0) / ((N : ℝ) * η) / β
        ≤ (3 * r ^ 3 * β) / ((N : ℝ) * η) / β := by gcongr
      _ = 3 * r ^ 3 * (1 / ((N : ℝ) * η)) := by field_simp [hDpos.ne', hβ.ne']
      _ ≤ 3 * r ^ 3 * S₁ := by gcongr; exact div_le_div_of_nonneg_right hB1 hDpos.le
  have hT₂ : 10 * r * B * (6 * r) ^ 2 / (N : ℝ) / β ≤ 360 * r ^ 3 * S₁ := by
    have hinv : (N : ℝ) * η ≤ (N : ℝ) * β := mul_le_mul_of_nonneg_left hηβ hNpos.le
    calc 10 * r * B * (6 * r) ^ 2 / (N : ℝ) / β
        = 360 * r ^ 3 * (B / ((N : ℝ) * β)) := by field_simp [hNpos.ne', hβ.ne']; ring
      _ ≤ 360 * r ^ 3 * S₁ := by gcongr; exact div_le_div_of_nonneg_left (by positivity) hDpos hinv
  have hT₃ : (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) / β ≤ 2 * r ^ 2 * S₂ := by
    have hsq : Real.sqrt (I0 / ((N : ℝ) * η)) ≤ 2 * r ^ 2 * β / Real.sqrt ((N : ℝ) * η * β) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
      have hr34 : r ^ 3 ≤ r ^ 4 := by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 3]
      calc I0 / ((N : ℝ) * η) * ((N : ℝ) * η * β) = I0 * β := by field_simp [hDpos.ne']
        _ ≤ (2 * r ^ 3 * β) * β := by gcongr
        _ ≤ (2 * r ^ 2 * β) ^ 2 := by nlinarith [sq_nonneg β, pow_nonneg (by linarith : 0 ≤ r) 3]
    calc (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) / β
        ≤ (Real.sqrt N)⁻¹ * (2 * r ^ 2 * β / Real.sqrt ((N : ℝ) * η * β)) / β := by gcongr
      _ = 2 * r ^ 2 * S₂ := by
          dsimp only [S₂]; rw [mul_inv]
          field_simp [hsNpos.ne', hβ.ne', (Real.sqrt_pos.mpr (mul_pos hDpos hβ)).ne']
  have hT₄ : Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) / β ≤
      (5 / 2 : ℝ) * r ^ 2 * S₁ + r ^ 2 * S₂ := by
    have heq : Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) / β =
        Real.sqrt ((a / β) * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) / β)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [heq]
    linarith [sqrt_mul_le_half_add (div_nonneg ha_nn hβ.le)
      (by positivity : 0 ≤ (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) / β)]
  have hT₅ : b * Real.sqrt a / β ≤ 14 * r ^ 2 * S₂ := by
    have hsq : Real.sqrt a ≤ (7 / 3 : ℝ) * r * β / Real.sqrt ((N : ℝ) * η * β) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
      calc a * ((N : ℝ) * η * β) ≤ (5 * r ^ 2 * β / ((N : ℝ) * η)) * ((N : ℝ) * η * β) := by
            gcongr
        _ = 5 * r ^ 2 * β ^ 2 := by field_simp [hDpos.ne']
        _ ≤ ((7 / 3 : ℝ) * r * β) ^ 2 := by nlinarith [sq_nonneg (r * β)]
    calc b * Real.sqrt a / β
        ≤ (6 * r / Real.sqrt N) * ((7 / 3 : ℝ) * r * β / Real.sqrt ((N : ℝ) * η * β)) / β := by
          gcongr
      _ = 14 * r ^ 2 * S₂ := by
          dsimp only [S₂]; rw [mul_inv]
          field_simp [hsNpos.ne', hβ.ne', (Real.sqrt_pos.mpr (mul_pos hDpos hβ)).ne']; ring
  have hT₆ : Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)) / β ≤
      (5 / 2 : ℝ) * r ^ 2 * S₁ + 7 * r ^ 2 * S₂ := by
    have heq : Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)) / β =
        Real.sqrt ((b * Real.sqrt a / β) * (a / β)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hb_nn, Real.sq_sqrt ha_nn,
        Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt (by positivity)]; ring
    rw [heq]
    have h1 := sqrt_mul_le_half_add (by positivity : 0 ≤ b * Real.sqrt a / β)
      (div_nonneg ha_nn hβ.le)
    linarith
  rw [avgMomScale_def]; dsimp only
  change (6 * r) ^ 2 * _ / β ≤ _
  rw [mul_div_assoc]
  have hsum : (Real.sqrt (4 * r ^ 2 * β * I0) / ((N : ℝ) * η) +
      10 * r * B * (6 * r) ^ 2 / (N : ℝ) +
      (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) +
      Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) +
      b * Real.sqrt a +
      Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a))) / β ≤
      368 * r ^ 3 * S₁ + 24 * r ^ 3 * S₂ := by
    simp only [add_div]
    have hS1_r : r ^ 2 * S₁ ≤ r ^ 3 * S₁ := mul_le_mul_of_nonneg_right hr23 hS₁
    have hS2_r : r ^ 2 * S₂ ≤ r ^ 3 * S₂ := mul_le_mul_of_nonneg_right hr23 hS₂
    linarith
  calc (6 * r) ^ 2 * _ ≤ (6 * r) ^ 2 * (368 * r ^ 3 * S₁ + 24 * r ^ 3 * S₂) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = 13248 * r ^ 5 * S₁ + 864 * r ^ 5 * S₂ := by ring
    _ ≤ 14000 * r ^ 5 * (S₁ + S₂) := by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 5]

/-- Sharp polish upper bound on `avgMomScale / β` at `M0 = 7`, `B0 = 2 β`, `I0 ≤ 2 γ β`,
`η ≤ γ β`, `7 / (N η) ≤ β` (`0 < γ ≤ 1`). -/
theorem avgMomScale_sharp_div_le {N : ℕ} (hN : 1 ≤ N) {η β γ I0 Cz : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hI0_ub : I0 ≤ 2 * γ * β) (hη_ub : η ≤ γ * β) (h7 : 7 / ((N : ℝ) * η) ≤ β) (hCz : 0 ≤ Cz) :
    avgMomScale N η 7 (2 * β) I0 Cz / β ≤
      (1500 * Real.sqrt (Real.sqrt γ) + 2500 * (Cz * η / β)) / ((N : ℝ) * η) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (N : ℝ) * η := mul_pos hNpos hη
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set D : ℝ := (N : ℝ) * η; set g1 : ℝ := Real.sqrt γ; set g2 : ℝ := Real.sqrt g1
  have hg1_pos : 0 < g1 := Real.sqrt_pos.mpr hγ0
  have hg1_le1 : g1 ≤ 1 := by simpa [g1] using Real.sqrt_le_sqrt hγ1
  have hγ_le_g1 : γ ≤ g1 := (Real.sqrt_sq hγ0.le).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
  have hg1_le_g2 : g1 ≤ g2 :=
    (Real.sqrt_sq hg1_pos.le).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
  set a : ℝ := (2 * β + 7 / D) / D; set b : ℝ := 7 / Real.sqrt N
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have ha_le : a ≤ 3 * β / D := div_le_div_of_nonneg_right (by linarith) hDpos.le
  have ha_div_β : a / β ≤ 3 / D :=
    (div_le_div_of_nonneg_right ha_le hβ.le).trans_eq (by field_simp [hDpos.ne', hβ.ne'])
  have hT₁ : Real.sqrt (2 * β * I0) / D / β ≤ 2 * g2 / D := by
    have hsq : Real.sqrt (2 * β * I0) ≤ 2 * g1 * β := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hγ0.le]
      calc 2 * β * I0 ≤ 2 * β * (2 * γ * β) := by gcongr
        _ = 2 ^ 2 * γ * β ^ 2 := by ring
    calc Real.sqrt (2 * β * I0) / D / β ≤ (2 * g1 * β) / D / β := by gcongr
      _ = 2 * g1 / D := by field_simp [hDpos.ne', hβ.ne']
      _ ≤ 2 * g2 / D := by gcongr
  have hT₂ : Cz * (7 : ℝ) ^ 2 / (N : ℝ) / β = 49 * (Cz * η / β) / D := by
    dsimp only [D]; field_simp [hNpos.ne', hη.ne', hβ.ne']; ring
  have hT₃ : (Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) / β ≤ 2 * γ / D := by
    have hsq : (Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) ≤ 2 * γ * β / D := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, inv_mul_eq_div, div_div]
      calc I0 / (D * (N : ℝ))
          = I0 * η / D ^ 2 := by dsimp only [D]; field_simp [hNpos.ne', hη.ne']
        _ ≤ (2 * γ * β) * (γ * β) / D ^ 2 := by gcongr
        _ ≤ (2 * γ * β) ^ 2 / D ^ 2 := by
            gcongr; nlinarith [sq_nonneg (γ * β)]
    calc (Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) / β
        ≤ (2 * γ * β / D) / β := div_le_div_of_nonneg_right hsq hβ.le
      _ = 2 * γ / D := by field_simp [hDpos.ne', hβ.ne']
  have hT₄ : Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D))) / β ≤ 3 * g2 / D := by
    have heq : Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D))) / β =
        Real.sqrt ((a / β) * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) / β)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [heq]
    have h1 : Real.sqrt ((a / β) * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) / β)) ≤ 3 * g1 / D := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, mul_pow, Real.sq_sqrt hγ0.le]
      calc (a / β) * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) / β)
          ≤ (3 / D) * (2 * γ / D) := mul_le_mul ha_div_β hT₃ (by positivity) (by positivity)
        _ = 6 * γ / D ^ 2 := by ring
        _ ≤ 3 ^ 2 * γ / D ^ 2 := by gcongr; norm_num
    exact h1.trans (by gcongr)
  have hT₅ : b * Real.sqrt a / β ≤ 13 * g1 / D := by
    have hsq : b * Real.sqrt a ≤ 13 * g1 * β / D := by
      have hb_eq : b = Real.sqrt (49 / (N : ℝ)) := by
        rw [Real.sqrt_div (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hb_eq, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hγ0.le]
      calc (49 / (N : ℝ)) * a
          ≤ (49 / (N : ℝ)) * (3 * β / D) := by gcongr
        _ = 147 * β * η / D ^ 2 := by dsimp only [D]; field_simp [hNpos.ne', hη.ne']; ring
        _ ≤ 147 * β * (γ * β) / D ^ 2 := by gcongr
        _ ≤ 13 ^ 2 * γ * β ^ 2 / D ^ 2 :=
            div_le_div_of_nonneg_right
              (by nlinarith [mul_nonneg hγ0.le (sq_nonneg β)]) (sq_nonneg D)
    calc b * Real.sqrt a / β ≤ (13 * g1 * β / D) / β := div_le_div_of_nonneg_right hsq hβ.le
      _ = 13 * g1 / D := by field_simp [hDpos.ne', hβ.ne']
  have hT₆ : Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)) / β ≤ 7 * g2 / D := by
    have heq : Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)) / β =
        Real.sqrt ((b * Real.sqrt a / β) * (a / β)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hb_nn, Real.sq_sqrt ha_nn,
        Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt (by positivity)]; ring
    rw [heq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hg1_pos.le]
    calc (b * Real.sqrt a / β) * (a / β)
        ≤ (13 * g1 / D) * (3 / D) := mul_le_mul hT₅ ha_div_β (by positivity) (by positivity)
      _ = 39 * g1 / D ^ 2 := by ring
      _ ≤ 7 ^ 2 * g1 / D ^ 2 := by gcongr; norm_num
  have hsum : (Real.sqrt (2 * β * I0) / D + Cz * (7 : ℝ) ^ 2 / (N : ℝ) +
      (Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) +
      Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D))) +
      b * Real.sqrt a +
      Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a))) / β ≤
      27 * g2 / D + 49 * (Cz * η / β) / D := by
    simp only [add_div]
    have hT₃' : (Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) / β ≤ 2 * g2 / D :=
      hT₃.trans (by gcongr; exact hγ_le_g1.trans hg1_le_g2)
    have hT₅' : b * Real.sqrt a / β ≤ 13 * g2 / D := hT₅.trans (by gcongr)
    have hring : 2 * g2 / D + 49 * (Cz * η / β) / D + 2 * g2 / D + 3 * g2 / D +
        13 * g2 / D + 7 * g2 / D = 27 * g2 / D + 49 * (Cz * η / β) / D := by ring
    rw [hT₂]; linarith [hT₁, hT₃', hT₄, hT₅', hT₆, hring]
  rw [avgMomScale_def]; dsimp only
  change (7 : ℝ) ^ 2 * (Real.sqrt (2 * β * I0) / D + Cz * (7 : ℝ) ^ 2 / (N : ℝ) +
      (Real.sqrt N)⁻¹ * Real.sqrt (I0 / D) +
      Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / D))) +
      b * Real.sqrt a +
      Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a))) / β ≤ _
  rw [mul_div_assoc]
  calc (7 : ℝ) ^ 2 * _ ≤ (7 : ℝ) ^ 2 * (27 * g2 / D + 49 * (Cz * η / β) / D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1323 * g2 + 2401 * (Cz * η / β)) / D := by ring
    _ ≤ (1500 * g2 + 2500 * (Cz * η / β)) / D :=
        div_le_div_of_nonneg_right
          (by nlinarith [Real.sqrt_nonneg g1, div_nonneg (mul_nonneg hCz hη.le) hβ.le]) hDpos.le

end MomScaleComparisons

/-! ### Part 4: Geometric-Mesh Root Selection with Direct Initialization -/
section GeomMeshInit

/-- Variant of `norm_normTrace_sub_semicircle_of_geomMesh` initialized directly from the upper
bound `‖m_A(E + i η₀) - m_sc(E + i η₀)‖ ≤ ‖β(E + i η₀)‖ / 2` at `η₀` (used at each macro stage). -/
theorem norm_normTrace_sub_semicircle_of_geomMesh_init {N M : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E η₀ η : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ η₀) (hM_end : geomEtaMesh η₀ (100 / 101) M ≤ η)
    (hR : ∀ j ≤ M,
      let z_j : ℂ := (E : ℂ) + Complex.I * ((max η (geomEtaMesh η₀ (100 / 101) j) : ℝ) : ℂ)
      ‖semicircleResidual 0 1 z_j (((N : ℂ)⁻¹) * (A - z_j • 1)⁻¹.trace)‖ ≤
        ‖semicircleStabilityDenom 0 1 z_j‖ ^ 2 / 32)
    (hinit :
      let z₀ : ℂ := (E : ℂ) + Complex.I * (η₀ : ℂ)
      ‖((N : ℂ)⁻¹) * (A - z₀ • 1)⁻¹.trace - resolventTransform (semicircleReal 0 1) z₀‖ ≤
        ‖semicircleStabilityDenom 0 1 z₀‖ / 2) :
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    ‖((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - resolventTransform (semicircleReal 0 1) z‖ ≤
      2 * ‖semicircleResidual 0 1 z (((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)‖ /
        ‖semicircleStabilityDenom 0 1 z‖ ∧
    ‖((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - resolventTransform (semicircleReal 0 1) z‖ ≤
      ‖semicircleStabilityDenom 0 1 z‖ / 16 := by
  dsimp only
  let ηg : ℕ → ℝ := fun j ↦ max η (geomEtaMesh η₀ (100 / 101) j)
  let zg : ℕ → ℂ := fun j ↦ (E : ℂ) + Complex.I * (ηg j : ℂ)
  let mA : ℂ → ℂ := fun w ↦ ((N : ℂ)⁻¹) * (A - w • 1)⁻¹.trace
  let msc : ℂ → ℂ := resolventTransform (semicircleReal 0 1)
  let β : ℂ → ℂ := semicircleStabilityDenom 0 1
  have hηg_pos : ∀ j, 0 < ηg j := fun j ↦ lt_of_lt_of_le hη (le_max_left _ _)
  have hzg_im : ∀ j, (zg j).im = ηg j := fun j ↦ by simp [zg]
  have hboot : ∀ j ≤ M, ‖mA (zg j) - msc (zg j)‖ ≤ ‖β (zg j)‖ / 2 →
      ‖mA (zg j) - msc (zg j)‖ ≤
          2 * ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ / ‖β (zg j)‖ ∧
        ‖mA (zg j) - msc (zg j)‖ ≤ ‖β (zg j)‖ / 16 := fun j hj hhalf ↦ by
    have hz_pos : 0 < (zg j).im := by rw [hzg_im]; exact hηg_pos j
    have hβ_pos : 0 < ‖β (zg j)‖ := norm_semicircleStabilityDenom_pos hz_pos
    have htwo : ‖mA (zg j) - msc (zg j)‖ ≤
        2 * ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ / ‖β (zg j)‖ :=
      norm_sub_resolventTransform_semicircleReal_le_two_mul_div hz_pos (by simpa using hhalf)
    refine ⟨htwo, htwo.trans ?_⟩
    rw [div_le_iff₀ hβ_pos]
    have hRj : ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ ≤ ‖β (zg j)‖ ^ 2 / 32 := hR j hj
    nlinarith
  have hind : ∀ j ≤ M,
      ‖mA (zg j) - msc (zg j)‖ ≤
          2 * ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ / ‖β (zg j)‖ ∧
        ‖mA (zg j) - msc (zg j)‖ ≤ ‖β (zg j)‖ / 16 := by
    intro j
    induction j with
    | zero =>
      intro h0
      have hη0_eq : ηg 0 = η₀ := by simp [ηg, geomEtaMesh_def, max_eq_right hη₀]
      have hz0_eq : zg 0 = (E : ℂ) + Complex.I * (η₀ : ℂ) := by simp [zg, hη0_eq]
      exact hboot 0 h0 (by simpa only [hz0_eq] using hinit)
    | succ j ih =>
      intro hjs
      obtain ⟨_, hprev⟩ := ih (Nat.le_of_succ_le hjs)
      have hle : ηg (j + 1) ≤ ηg j := by
        refine max_le_max_left η ?_
        simp only [geomEtaMesh_def, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 101) j, hη.trans_le hη₀]
      have hratio : ηg j ≤ (101 / 100 : ℝ) * ηg (j + 1) := by
        refine max_le (by linarith [le_max_left η (geomEtaMesh η₀ (100 / 101) (j + 1))]) ?_
        have hstep : geomEtaMesh η₀ (100 / 101) j =
            (101 / 100 : ℝ) * geomEtaMesh η₀ (100 / 101) (j + 1) := by
          simp only [geomEtaMesh_def, pow_succ]; ring
        rw [hstep]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      have hfrac : (ηg j - ηg (j + 1)) / ηg (j + 1) ≤ 1 / 100 := by
        rw [div_le_iff₀ (hηg_pos (j + 1))]; linarith
      have hβ_rat : ‖β (zg j)‖ ≤ (101 / 100 : ℝ) * ‖β (zg (j + 1))‖ :=
        norm_semicircleStabilityDenom_le_mul_of_im_le (a := 0) (v := 1) (hηg_pos (j + 1))
          (hηg_pos j) (by norm_num) hratio
      have hm_im : (msc (zg j)).im ≤ ‖β (zg j)‖ / 2 :=
        im_resolventTransform_semicircleReal_le_half_stabilityDenom (a := 0)
          (by rw [hzg_im]; exact hηg_pos j)
      have hmA_im : (mA (zg j)).im ≤ (9 / 16 : ℝ) * ‖β (zg j)‖ := by
        have hsub : (mA (zg j)).im - (msc (zg j)).im ≤ ‖mA (zg j) - msc (zg j)‖ := by
          have := (le_abs_self (mA (zg j) - msc (zg j)).im).trans (Complex.abs_im_le_norm _)
          rwa [sub_im] at this
        linarith
      have hstep_mA : ‖mA (zg (j + 1)) - mA (zg j)‖ ≤
          (1 / 100 : ℝ) * ((9 / 16 : ℝ) * ‖β (zg j)‖) :=
        (norm_normTrace_resolvent_sub_mono_im hA (E := E) (hηg_pos (j + 1)) hle).trans
          (mul_le_mul hfrac hmA_im
            (im_normTrace_resolvent_nonneg hA (by rw [hzg_im]; exact hηg_pos j)) (by norm_num))
      have hstep_msc : ‖msc (zg (j + 1)) - msc (zg j)‖ ≤ (1 / 100 : ℝ) * (‖β (zg j)‖ / 2) :=
        (norm_resolventTransform_semicircleReal_sub_mono_im (a := 0) (v := 1) (E := E)
          (hηg_pos (j + 1)) hle).trans
          (mul_le_mul hfrac hm_im
            (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _)
              (by rw [hzg_im]; exact hηg_pos j)).le (by norm_num))
      have htri : ‖mA (zg (j + 1)) - msc (zg (j + 1))‖ ≤
          ‖mA (zg (j + 1)) - mA (zg j)‖ + ‖mA (zg j) - msc (zg j)‖ +
            ‖msc (zg (j + 1)) - msc (zg j)‖ := by
        have hid : mA (zg (j + 1)) - msc (zg (j + 1)) =
            (mA (zg (j + 1)) - mA (zg j)) + (mA (zg j) - msc (zg j)) -
              (msc (zg (j + 1)) - msc (zg j)) := by ring
        rw [hid]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      exact hboot (j + 1) hjs (by linarith [norm_nonneg (β (zg j)), norm_nonneg (β (zg (j + 1)))])
  have hηM : ηg M = η := max_eq_left hM_end
  have hzM : zg M = (E : ℂ) + Complex.I * (η : ℂ) := by simp [zg, hηM]
  simpa only [hzM, mA, msc, β] using hind M le_rfl

end GeomMeshInit

/-! ### Part 5: Bootstrap Good Set, Upward-Step Bounds, Base Case, and Stage Closure -/
section BootstrapStageClosure

/-- Deterministic good-matrix set at `(N, E, η)` carried inductively across macro stages. -/
def bootstrapGoodSet (N : ℕ) (E η : ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  {Y | ‖normTrace (hermPart Y) z - resolventTransform (semicircleReal 0 1) z‖ ≤
        min (1 / 5) (‖semicircleStabilityDenom 0 1 z‖ / 16) ∧
      (∀ u v, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ 3) ∧
      (∀ u, ((hermPart Y - z • 1)⁻¹ u u).im ≤ diagImEnv N E η)}

/-- Definitional expansion of `ProbabilityTheory.bootstrapGoodSet`. -/
theorem bootstrapGoodSet_def (N : ℕ) (E η : ℝ) :
    bootstrapGoodSet N E η =
      let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
      {Y | ‖normTrace (hermPart Y) z - resolventTransform (semicircleReal 0 1) z‖ ≤
            min (1 / 5) (‖semicircleStabilityDenom 0 1 z‖ / 16) ∧
          (∀ u v, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ 3) ∧
          (∀ u, ((hermPart Y - z • 1)⁻¹ u u).im ≤ diagImEnv N E η)} := by rfl

/-- Measurability (in fact closedness) of `bootstrapGoodSet N E η` when `0 < η`. -/
theorem measurableSet_bootstrapGoodSet {N : ℕ} {E η : ℝ} (hη : 0 < η) :
    MeasurableSet (bootstrapGoodSet N E η) := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz_ne : z.im ≠ 0 := by simp [z, hη.ne']
  have hG_uv (u v : Fin N) :
      Measurable (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ (hermPart Y - z • 1)⁻¹ u v) :=
    (((continuous_apply v).comp (continuous_apply u)).comp
      (continuous_resolvent_hermPart hz_ne)).measurable
  have hm : Measurable (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ normTrace (hermPart Y) z) := by
    have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ normTrace (hermPart Y) z) =
        fun Y ↦ ((N : ℂ)⁻¹) * ∑ u : Fin N, (hermPart Y - z • 1)⁻¹ u u := funext fun Y ↦ by
      simp [normTrace_def, Matrix.trace]
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun u _ ↦ hG_uv u u)
  have h1 : MeasurableSet {Y : Matrix (Fin N) (Fin N) ℂ |
      ‖normTrace (hermPart Y) z - resolventTransform (semicircleReal 0 1) z‖ ≤
        min (1 / 5) (‖semicircleStabilityDenom 0 1 z‖ / 16)} :=
    measurableSet_le ((hm.sub measurable_const).norm) measurable_const
  have h2 : MeasurableSet {Y : Matrix (Fin N) (Fin N) ℂ |
      ∀ u v : Fin N, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ 3} := by
    have heq : {Y : Matrix (Fin N) (Fin N) ℂ |
        ∀ u v : Fin N, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ 3} =
        ⋂ u : Fin N, ⋂ v : Fin N, {Y | ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ 3} := by ext Y; simp
    rw [heq]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      measurableSet_le (hG_uv u v).norm measurable_const
  have h3 : MeasurableSet {Y : Matrix (Fin N) (Fin N) ℂ |
      ∀ u : Fin N, ((hermPart Y - z • 1)⁻¹ u u).im ≤ diagImEnv N E η} := by
    have heq : {Y : Matrix (Fin N) (Fin N) ℂ |
        ∀ u : Fin N, ((hermPart Y - z • 1)⁻¹ u u).im ≤ diagImEnv N E η} =
        ⋂ u : Fin N, {Y | ((hermPart Y - z • 1)⁻¹ u u).im ≤ diagImEnv N E η} := by ext Y; simp
    rw [heq]
    exact MeasurableSet.iInter fun u ↦
      measurableSet_le (Complex.measurable_im.comp (hG_uv u u)) measurable_const
  exact h1.inter (h2.inter h3)

/-- Preimage measurability of `bootstrapGoodSet N E η` under any measurable matrix map `M`. -/
theorem measurableSet_preimage_bootstrapGoodSet {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} (hM : Measurable M) {E η : ℝ} (hη : 0 < η) :
    MeasurableSet {ω | M ω ∈ bootstrapGoodSet N E η} :=
  (measurableSet_bootstrapGoodSet hη).preimage hM

/-- Deterministic upward-step bounds: if Hermitian `A` belongs to `bootstrapGoodSet N E η_hi`
and `0 < η' ≤ η_hi ≤ r * η'` (`1 ≤ r`), then at `z' = E + i η'`:
1. `∀ u v, ‖G(z') u v‖ ≤ 6 * r`,
2. `∀ u, (G(z') u u).im ≤ r ^ 3 * diagImEnv N E η'`,
3. `‖2 * normTrace A z' + z'‖ ≤ 4 * r ^ 2 * ‖β(z')‖`,
4. `‖z'‖ + 6 * r ≤ 10 * r * max 1 ‖β(z')‖`. -/
theorem bootstrapGoodSet_eta_drop {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E η' η_hi r : ℝ}
    (hη' : 0 < η') (hle : η' ≤ η_hi) (hr : 1 ≤ r) (hratio : η_hi ≤ r * η')
    (hgood : A ∈ bootstrapGoodSet N E η_hi) :
    let z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
    let β' : ℝ := ‖semicircleStabilityDenom 0 1 z'‖
    (∀ u v, ‖(A - z' • 1)⁻¹ u v‖ ≤ 6 * r) ∧
      (∀ u, ((A - z' • 1)⁻¹ u u).im ≤ r ^ 3 * diagImEnv N E η') ∧
      ‖2 * normTrace A z' + z'‖ ≤ 4 * r ^ 2 * β' ∧
      ‖z'‖ + 6 * r ≤ 10 * r * max 1 β' := by
  intro z' β'
  have hη_hi : 0 < η_hi := hη'.trans_le hle
  set z_hi : ℂ := (E : ℂ) + Complex.I * (η_hi : ℂ)
  set β_hi : ℝ := ‖semicircleStabilityDenom 0 1 z_hi‖
  have hz' : 0 < z'.im := by simp [z', hη']
  have hz_hi : 0 < z_hi.im := by simp [z_hi, hη_hi]
  rw [bootstrapGoodSet_def] at hgood
  obtain ⟨hm_hi, hG_hi, hI_hi⟩ := hgood
  rw [hermPart_eq_self hA] at hm_hi hG_hi hI_hi
  have hdiv_r : η_hi / η' ≤ r := (div_le_iff₀ hη').mpr hratio
  have hI3 (u : Fin N) : ((A - z_hi • 1)⁻¹ u u).im ≤ 3 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hG_hi u u)
  have hdrop3 := norm_resolvent_entry_and_im_of_upper_eta hA hη' hle hG_hi hI3
  have hdropI := norm_resolvent_entry_and_im_of_upper_eta hA hη' hle hG_hi hI_hi
  have hG_bd (u v : Fin N) : ‖(A - z' • 1)⁻¹ u v‖ ≤ 6 * r :=
    (hdrop3.2 u v).trans (by nlinarith)
  have hI_bd (u : Fin N) : ((A - z' • 1)⁻¹ u u).im ≤ r ^ 3 * diagImEnv N E η' := by
    have hmono := diagImEnv_mono_ratio hN (E := E) hη' hle hr hratio
    have hnn := diagImEnv_nonneg (N := N) (E := E) hη_hi
    calc ((A - z' • 1)⁻¹ u u).im ≤ (η_hi / η') * diagImEnv N E η_hi := hdropI.1 u
      _ ≤ r * diagImEnv N E η_hi := mul_le_mul_of_nonneg_right hdiv_r hnn
      _ ≤ r * (r ^ 2 * diagImEnv N E η') := mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = r ^ 3 * diagImEnv N E η' := by ring
  have hβ_bd : ‖2 * normTrace A z' + z'‖ ≤ 4 * r ^ 2 * β' := by
    have hβ_rat : β_hi ≤ r * β' :=
      norm_semicircleStabilityDenom_le_mul_of_im_le (a := 0) (v := 1) hη' hη_hi hr hratio
    have hfrac : (η_hi - η') / η' ≤ r :=
      (div_le_iff₀ hη').mpr (by linarith)
    have hm_β : ‖normTrace A z_hi - resolventTransform (semicircleReal 0 1) z_hi‖ ≤ β_hi / 16 :=
      hm_hi.trans (min_le_right _ _)
    have hmsc_im : (resolventTransform (semicircleReal 0 1) z_hi).im ≤ β_hi / 2 :=
      im_resolventTransform_semicircleReal_le_half_stabilityDenom (a := 0) hz_hi
    have hmA_im : (normTrace A z_hi).im ≤ (9 / 16 : ℝ) * β_hi := by
      have hsub : (normTrace A z_hi).im - (resolventTransform (semicircleReal 0 1) z_hi).im ≤
          ‖normTrace A z_hi - resolventTransform (semicircleReal 0 1) z_hi‖ := by
        have := (le_abs_self (normTrace A z_hi -
          resolventTransform (semicircleReal 0 1) z_hi).im).trans (Complex.abs_im_le_norm _)
        rwa [sub_im] at this
      linarith
    have hstep_mA : ‖normTrace A z' - normTrace A z_hi‖ ≤ r * ((9 / 16 : ℝ) * β_hi) := by
      have h1 := norm_normTrace_resolvent_sub_mono_im hA (E := E) hη' hle
      have hnn : 0 ≤ (normTrace A z_hi).im := by
        simpa [normTrace_def] using im_normTrace_resolvent_nonneg hA hz_hi
      simpa [normTrace_def, z', z_hi] using
        h1.trans (mul_le_mul hfrac (by simpa [normTrace_def] using hmA_im)
          (by simpa [normTrace_def] using hnn) (by linarith))
    have hstep_msc : ‖resolventTransform (semicircleReal 0 1) z' -
        resolventTransform (semicircleReal 0 1) z_hi‖ ≤ r * (β_hi / 2) :=
      (norm_resolventTransform_semicircleReal_sub_mono_im (a := 0) (v := 1) (E := E)
        hη' hle).trans
        (mul_le_mul hfrac hmsc_im
          (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_hi).le (by linarith))
    have hdiff : ‖normTrace A z' - resolventTransform (semicircleReal 0 1) z'‖ ≤
        (9 / 8 : ℝ) * r ^ 2 * β' := by
      have htri : ‖normTrace A z' - resolventTransform (semicircleReal 0 1) z'‖ ≤
          ‖normTrace A z' - normTrace A z_hi‖ +
            ‖normTrace A z_hi - resolventTransform (semicircleReal 0 1) z_hi‖ +
            ‖resolventTransform (semicircleReal 0 1) z' -
              resolventTransform (semicircleReal 0 1) z_hi‖ := by
        have h1 : normTrace A z' - resolventTransform (semicircleReal 0 1) z' =
            (normTrace A z' - normTrace A z_hi) +
              (normTrace A z_hi - resolventTransform (semicircleReal 0 1) z_hi) -
              (resolventTransform (semicircleReal 0 1) z' -
                resolventTransform (semicircleReal 0 1) z_hi) := by ring
        rw [h1]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hr_sq : r ≤ r ^ 2 := by nlinarith
      have hβ'_nn : 0 ≤ β' := norm_nonneg _
      nlinarith [hr_sq, hβ'_nn, hβ_rat, htri, hstep_mA, hm_β, hstep_msc]
    have hid : 2 * normTrace A z' + z' = semicircleStabilityDenom 0 1 z' +
        2 * (normTrace A z' - resolventTransform (semicircleReal 0 1) z') := by
      rw [semicircleStabilityDenom_def]; simp; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    have h1r2 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
    nlinarith [norm_nonneg (semicircleStabilityDenom 0 1 z')]
  have hCz_bd : ‖z'‖ + 6 * r ≤ 10 * r * max 1 β' := by
    have hz4 := norm_le_four_mul_max_one_stabilityDenom hz'
    have hB1 : 1 ≤ max 1 β' := le_max_left _ _
    nlinarith
  exact ⟨hG_bd, hI_bd, hβ_bd, hCz_bd⟩

/-- Base case of the macro-stage bootstrap: every Hermitian matrix belongs to
`bootstrapGoodSet N E (max 10 (4 * E))` for `1 ≤ E`. -/
theorem mem_bootstrapGoodSet_of_max_ten_four {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E : ℝ} (hE1 : 1 ≤ E) :
    A ∈ bootstrapGoodSet N E (max 10 (4 * E)) := by
  set η₀ : ℝ := max 10 (4 * E)
  set z₀ : ℂ := (E : ℂ) + Complex.I * (η₀ : ℂ)
  have h10 : 10 ≤ η₀ := le_max_left _ _
  have hη₀ : 0 < η₀ := by linarith
  have hz10 : 10 ≤ z₀.im := by simpa [z₀] using h10
  have hz0 : 0 < z₀.im := by linarith
  obtain ⟨hm, hG, _⟩ := resolvent_bounds_of_ten_le_im hA hz10
  rw [bootstrapGoodSet_def]; dsimp only
  change ‖normTrace (hermPart A) z₀ - resolventTransform (semicircleReal 0 1) z₀‖ ≤
      min (1 / 5) (‖semicircleStabilityDenom 0 1 z₀‖ / 16) ∧
    (∀ u v, ‖(hermPart A - z₀ • 1)⁻¹ u v‖ ≤ 3) ∧
    (∀ u, ((hermPart A - z₀ • 1)⁻¹ u u).im ≤ diagImEnv N E η₀)
  rw [hermPart_eq_self hA]
  refine ⟨le_min hm ?_, fun u v ↦ (hG u v).trans (by norm_num), fun u ↦ ?_⟩
  · have hβ10 : 10 ≤ ‖semicircleStabilityDenom 0 1 z₀‖ :=
      hz10.trans (im_le_norm_stabilityDenom hz0)
    linarith
  · have h4E : 4 * |E| ≤ η₀ := by rw [abs_of_nonneg (by linarith)]; exact le_max_right _ _
    have hsc := im_semicircle_ge_half_inv_of_four_mul_abs_le h10 h4E
    have hu : ((A - z₀ • 1)⁻¹ u u).im ≤ η₀⁻¹ := by
      have h1 := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (norm_resolvent_apply_le_inv_im hA hz0 u u)
      simpa [z₀] using h1
    rw [diagImEnv_def]; dsimp only
    have hB : 0 ≤ max 1 ‖semicircleStabilityDenom 0 1 z₀‖ := le_trans zero_le_one (le_max_left _ _)
    have ht2 : 0 ≤ (N : ℝ) ^ (1 / 1600 : ℝ) *
        (max 1 ‖semicircleStabilityDenom 0 1 z₀‖) ^ 2 / ((N : ℝ) * η₀) := by positivity
    have ht3 : 0 ≤ (N : ℝ) ^ (1 / 1600 : ℝ) *
        max 1 ‖semicircleStabilityDenom 0 1 z₀‖ / Real.sqrt N := by positivity
    linarith

private lemma bootstrap_stage_mesh_R :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {A : Matrix (Fin N) (Fin N) ℂ} {E η' : ℝ},
        1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
        (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η' → η' ≤ max 10 (4 * E) →
        (N : ℝ) ^ (3 / 1600 : ℝ) ≤
          (N : ℝ) * η' * ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η' : ℂ))‖ →
        let z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
        let r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
        let β' : ℝ := ‖semicircleStabilityDenom 0 1 z'‖
        ‖avgResidual A z'‖ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) *
          avgMomScale N η' (6 * r) (4 * r ^ 2 * β')
            (r ^ 3 * diagImEnv N E η') (10 * r * max 1 β') →
        ‖avgResidual A z'‖ / β' ≤ 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
            (max 1 β' / ((N : ℝ) * η') + (Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹) ∧
          ‖semicircleResidual 0 1 z' (((N : ℂ)⁻¹) * (A - z' • 1)⁻¹.trace)‖ ≤ β' ^ 2 / 32 := by
  obtain ⟨N_env, hN_env1, hN_env⟩ := diagImEnv_le_three_halves_stabilityDenom
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_mul_rpow_le 6 0 (3 / 1600 + 1 / 40000) (by norm_num)
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_mul_rpow_le 896000 (9 / 40000) (3 / 1600) (by norm_num)
  obtain ⟨N₃, _, hN₃⟩ :=
    exists_nat_mul_rpow_le 896000 (9 / 40000) (1 / 6 + 1 / 1600) (by norm_num)
  let N₀ : ℕ := max N_env (max N₁ (max N₂ N₃))
  refine ⟨N₀, by omega, fun N hN A E η' hE1 hE_ub hη_lb hη_ub hNηβ havg ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  set r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_rpow hN1 (by norm_num)
  have hη_pos : 0 < η' := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  set z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
  set β' : ℝ := ‖semicircleStabilityDenom 0 1 z'‖
  set B' : ℝ := max 1 β'
  have hz' : 0 < z'.im := by simp [z', hη_pos]
  have hβ_pos : 0 < β' := norm_semicircleStabilityDenom_pos hz'
  have hNη_lb : (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) ≤ (N : ℝ) * η' := by
    calc (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * η' := mul_le_mul_of_nonneg_left hη_lb hNpos.le
  have hI' : diagImEnv N E η' ≤ (3 / 2 : ℝ) * β' :=
    hN_env N (by omega) E η' hE1 hE_ub hη_lb hη_ub hNηβ
  have hβ_lb : (N : ℝ) ^ (-(1 : ℝ) / 3 - 1 / 3200) ≤ β' := by
    calc (N : ℝ) ^ (-(1 : ℝ) / 3 - 1 / 3200)
        = Real.sqrt ((N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
      _ ≤ Real.sqrt η' := Real.sqrt_le_sqrt hη_lb
      _ ≤ β' := norm_stabilityDenom_ge_sqrt_im_of_one_le hE1 hη_pos
  have hr5_eq : (N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 5 = (N : ℝ) ^ (9 / 40000 : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 40000 : ℝ)) 5, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos]
    congr 1; norm_num
  have hdiv_le : ‖avgResidual A z'‖ / β' ≤ 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
      (B' / ((N : ℝ) * η') + (Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹) := by
    have h6r : 6 * r ≤ r ^ 2 * ((N : ℝ) * η' * β') := by
      have h6 := hN₁ N (by omega)
      rw [Real.rpow_zero, mul_one] at h6
      have hr_mul : r * (N : ℝ) ^ (3 / 1600 : ℝ) = (N : ℝ) ^ (3 / 1600 + 1 / 40000 : ℝ) := by
        dsimp only [r]; rw [← Real.rpow_add hNpos]; congr 1; ring
      calc 6 * r ≤ (N : ℝ) ^ (3 / 1600 + 1 / 40000 : ℝ) * r := by gcongr
        _ = r ^ 2 * (N : ℝ) ^ (3 / 1600 : ℝ) := by rw [← hr_mul]; ring
        _ ≤ r ^ 2 * ((N : ℝ) * η' * β') := by gcongr
    have hI0_ub : r ^ 3 * diagImEnv N E η' ≤ 2 * r ^ 3 * β' :=
      (mul_le_mul_of_nonneg_left hI' (pow_nonneg (by linarith : 0 ≤ r) 3)).trans
        (by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 3, hβ_pos])
    have hsc := avgMomScale_macro_div_le h1 hη_pos hr1 hβ_pos
      (by simpa [z'] using im_le_norm_stabilityDenom hz') (le_max_left 1 β') hI0_ub h6r
    calc ‖avgResidual A z'‖ / β'
        ≤ (N : ℝ) ^ (1 / 10000 : ℝ) *
            (avgMomScale N η' (6 * r) (4 * r ^ 2 * β') (r ^ 3 * diagImEnv N E η')
              (10 * r * B') / β') := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right havg hβ_pos.le
      _ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) * (14000 * r ^ 5 *
            (B' / ((N : ℝ) * η') + (Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹)) := by gcongr
      _ = 14000 * ((N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 5) *
            (B' / ((N : ℝ) * η') + (Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹) := by ring
      _ = _ := by rw [hr5_eq]
  refine ⟨hdiv_le, ?_⟩
  rw [show (((N : ℂ)⁻¹) * (A - z' • 1)⁻¹.trace) = normTrace A z' by rw [normTrace_def],
    ← avgResidual_eq_semicircleResidual]
  have hA_term : 32 * 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B' / ((N : ℝ) * η' * β')) ≤ 1 / 2 := by
    have h2 := hN₂ N (by omega)
    have hden_ge : (N : ℝ) ^ (3 / 1600 : ℝ) ≤ (N : ℝ) * η' * β' / B' := by
      by_cases hβ1 : β' ≤ 1
      · rw [show B' = 1 from max_eq_left hβ1, div_one]; exact hNηβ
      · push Not at hβ1
        rw [show B' = β' from max_eq_right hβ1.le, mul_div_cancel_right₀ _ hβ_pos.ne']
        exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 : ℝ) / 1600 ≤
          1 / 3 - 1 / 1600)).trans hNη_lb
    have hrat : B' / ((N : ℝ) * η' * β') ≤ ((N : ℝ) ^ (3 / 1600 : ℝ))⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]; simpa [inv_div] using hden_ge
    calc 32 * 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B' / ((N : ℝ) * η' * β'))
        ≤ 448000 * (N : ℝ) ^ (9 / 40000 : ℝ) * ((N : ℝ) ^ (3 / 1600 : ℝ))⁻¹ := by
          nlinarith [mul_le_mul_of_nonneg_left hrat
            (by positivity : 0 ≤ 448000 * (N : ℝ) ^ (9 / 40000 : ℝ))]
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]; linarith
  have hB_term : 32 * 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
      ((Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹ / β') ≤ 1 / 2 := by
    have h3 := hN₃ N (by omega)
    have hden_ge : (N : ℝ) ^ (1 / 6 + 1 / 1600 : ℝ) ≤
        Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β') * β' := by
      have hs1 : (N : ℝ) ^ (3 / 3200 : ℝ) ≤ Real.sqrt ((N : ℝ) * η' * β') := by
        calc (N : ℝ) ^ (3 / 3200 : ℝ) = Real.sqrt ((N : ℝ) ^ (3 / 1600 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
          _ ≤ Real.sqrt ((N : ℝ) * η' * β') := Real.sqrt_le_sqrt hNηβ
      calc (N : ℝ) ^ (1 / 6 + 1 / 1600 : ℝ)
          = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 3200 : ℝ) *
              (N : ℝ) ^ (-(1 : ℝ) / 3 - 1 / 3200) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β') * β' := by
            rw [Real.sqrt_eq_rpow (N : ℝ)]; gcongr
    have hrat : (Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹ / β' ≤
        ((N : ℝ) ^ (1 / 6 + 1 / 1600 : ℝ))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv]; exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hden_ge
    calc 32 * 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
            ((Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹ / β')
        ≤ 448000 * (N : ℝ) ^ (9 / 40000 : ℝ) * ((N : ℝ) ^ (1 / 6 + 1 / 1600 : ℝ))⁻¹ := by
          nlinarith [mul_le_mul_of_nonneg_left hrat
            (by positivity : 0 ≤ 448000 * (N : ℝ) ^ (9 / 40000 : ℝ))]
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]; linarith
  have htot : 32 * (‖avgResidual A z'‖ / β' / β') ≤ 1 := by
    have h1 : ‖avgResidual A z'‖ / β' / β' ≤ 14000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
        (B' / ((N : ℝ) * η' * β') + (Real.sqrt N * Real.sqrt ((N : ℝ) * η' * β'))⁻¹ / β') :=
      (div_le_div_of_nonneg_right hdiv_le hβ_pos.le).trans_eq
        (by rw [mul_div_assoc, add_div, div_div])
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 32)]
  have hmul := mul_le_mul_of_nonneg_right htot (sq_nonneg β')
  have hcancel : 32 * (‖avgResidual A z'‖ / β' / β') * β' ^ 2 = 32 * ‖avgResidual A z'‖ := by
    field_simp [hβ_pos.ne']
  rw [hcancel, one_mul] at hmul; linarith

private lemma bootstrap_stage_avg_close :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {A : Matrix (Fin N) (Fin N) ℂ}, A.IsHermitian →
      ∀ {E η_lo η_hi : ℝ},
        1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
        (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η_lo →
        η_lo ≤ η_hi → η_hi ≤ max 10 (4 * E) →
        η_hi ≤ (N : ℝ) ^ (1 / 40000 : ℝ) * η_lo →
        (N : ℝ) ^ (3 / 1600 : ℝ) ≤
          (N : ℝ) * η_lo *
            ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η_lo : ℂ))‖ →
        A ∈ bootstrapGoodSet N E η_hi →
        (∀ j ≤ 100 * N,
          let η_j : ℝ := max η_lo (geomEtaMesh η_hi (100 / 101) j)
          let z_j : ℂ := (E : ℂ) + Complex.I * (η_j : ℂ)
          let r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
          let β_j : ℝ := ‖semicircleStabilityDenom 0 1 z_j‖
          ‖avgResidual A z_j‖ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) *
            avgMomScale N η_j (6 * r) (4 * r ^ 2 * β_j)
              (r ^ 3 * diagImEnv N E η_j) (10 * r * max 1 β_j)) →
        let z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
        let B_lo : ℝ := max 1 ‖semicircleStabilityDenom 0 1 z_lo‖
        ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤
            min (1 / 5) (‖semicircleStabilityDenom 0 1 z_lo‖ / 16) ∧
          2 * ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤
            (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo ^ 2 / ((N : ℝ) * η_lo)) +
            (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo / Real.sqrt N) := by
  obtain ⟨N_m, hNm1, hNm⟩ := bootstrap_stage_mesh_R
  obtain ⟨N₄, _, hN₄⟩ := exists_nat_mul_rpow_le (28000 * 1552 * 10)
    (9 / 40000 + 1 / 200) (1 / 3 - 1 / 1600) (by norm_num)
  obtain ⟨N₅, _, hN₅⟩ :=
    exists_nat_mul_rpow_le (28000 * 10) (9 / 40000) (1 / 2 + 3 / 3200) (by norm_num)
  obtain ⟨N₆, _, hN₆⟩ := exists_nat_mul_rpow_le 112000 (9 / 40000) (1 / 1600) (by norm_num)
  let N₀ : ℕ := max N_m (max N₄ (max N₅ N₆))
  refine ⟨N₀, by omega, fun N hN A hA E η_lo η_hi hE1 hE_ub hη_lb hlo_hi hhi_ub hhi_rat
      hNηβ_lo hgood havg ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hη_lo_pos : 0 < η_lo := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  have hNη_lb : (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) ≤ (N : ℝ) * η_lo := by
    calc (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * η_lo := mul_le_mul_of_nonneg_left hη_lb hNpos.le
  have hM_end : geomEtaMesh η_hi (100 / 101) (100 * N) ≤ η_lo := by
    refine geomEtaMesh_le_of_div_le (by norm_num) (by norm_num) hη_lo_pos ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hrN : (N : ℝ) ^ (1 / 40000 : ℝ) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 40000 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hdiv : η_hi / η_lo ≤ (N : ℝ) := ((div_le_iff₀ hη_lo_pos).mpr hhi_rat).trans hrN
    have hconst : (100 / 101 : ℝ) / (1 - 100 / 101) = 100 := by norm_num
    rw [hconst]
    linarith
  have hR_mesh (j : ℕ) (hj : j ≤ 100 * N) :
      let z_j : ℂ :=
        (E : ℂ) + Complex.I * ((max η_lo (geomEtaMesh η_hi (100 / 101) j) : ℝ) : ℂ)
      ‖semicircleResidual 0 1 z_j (((N : ℂ)⁻¹) * (A - z_j • 1)⁻¹.trace)‖ ≤
        ‖semicircleStabilityDenom 0 1 z_j‖ ^ 2 / 32 := by
    intro z_j
    let η_j : ℝ := max η_lo (geomEtaMesh η_hi (100 / 101) j)
    have hlo_j : η_lo ≤ η_j := le_max_left _ _
    have hhi_j : η_j ≤ η_hi := max_le hlo_hi (by
      rw [geomEtaMesh_def]
      exact mul_le_of_le_one_right (hη_lo_pos.trans_le hlo_hi).le
        (pow_le_one₀ (by norm_num) (by norm_num)))
    have hNηβ_j : (N : ℝ) ^ (3 / 1600 : ℝ) ≤
        (N : ℝ) * η_j * ‖semicircleStabilityDenom 0 1 z_j‖ :=
      hNηβ_lo.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlo_j hNpos.le)
        (norm_stabDen_mono_im hη_lo_pos hlo_j) (norm_nonneg _) (by positivity))
    exact (hNm N (by omega) hE1 hE_ub (hη_lb.trans hlo_j) (hhi_j.trans hhi_ub) hNηβ_j
      (havg j hj)).2
  have hinit :
      let z₀ : ℂ := (E : ℂ) + Complex.I * (η_hi : ℂ)
      ‖((N : ℂ)⁻¹) * (A - z₀ • 1)⁻¹.trace - resolventTransform (semicircleReal 0 1) z₀‖ ≤
        ‖semicircleStabilityDenom 0 1 z₀‖ / 2 := by
    rw [bootstrapGoodSet_def] at hgood
    obtain ⟨hm_hi, _, _⟩ := hgood
    rw [hermPart_eq_self hA, normTrace_def] at hm_hi
    have h16 := hm_hi.trans (min_le_right _ _)
    linarith [norm_nonneg (semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η_hi : ℂ)))]
  obtain ⟨hm_two, hm_16⟩ :=
    norm_normTrace_sub_semicircle_of_geomMesh_init hA hη_lo_pos hlo_hi hM_end hR_mesh hinit
  set z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
  set β_lo : ℝ := ‖semicircleStabilityDenom 0 1 z_lo‖
  set B_lo : ℝ := max 1 β_lo
  obtain ⟨_, _, hB_lo_ub⟩ :=
    domain_norm_and_denom_le h1 hE1 hE_ub hη_lo_pos (hlo_hi.trans hhi_ub)
  have hm_div_lo : ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤
      28000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
        (B_lo / ((N : ℝ) * η_lo) + (Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹) := by
    have hlo_M : max η_lo (geomEtaMesh η_hi (100 / 101) (100 * N)) = η_lo := max_eq_left hM_end
    have havg_M := havg (100 * N) le_rfl; dsimp only at havg_M; rw [hlo_M] at havg_M
    have havg_lo := (hNm N (by omega) hE1 hE_ub hη_lb (hlo_hi.trans hhi_ub) hNηβ_lo havg_M).1
    have htw : ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤
        2 * (‖avgResidual A z_lo‖ / β_lo) := by
      rw [normTrace_def]
      simpa only [← normTrace_def, ← avgResidual_eq_semicircleResidual, mul_div_assoc] using hm_two
    linarith [mul_le_mul_of_nonneg_left havg_lo (by norm_num : (0 : ℝ) ≤ 2)]
  have hm_fifth :
      ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤ 1 / 5 := by
    have hp1 : 28000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B_lo / ((N : ℝ) * η_lo)) ≤ 1 / 10 := by
      have h4 := hN₄ N (by omega)
      calc 28000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B_lo / ((N : ℝ) * η_lo))
          ≤ 28000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
              (1552 * (N : ℝ) ^ (1 / 200 : ℝ) / (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)) := by gcongr
        _ = (28000 * 1552 * 10 * (N : ℝ) ^ (9 / 40000 + 1 / 200 : ℝ)) /
              (10 * (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)) := by rw [Real.rpow_add hNpos]; ring
        _ ≤ (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) / (10 * (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)) := by gcongr
        _ = 1 / 10 := by field_simp [(Real.rpow_pos_of_pos hNpos _).ne']
    have hp2 : 28000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
        (Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹ ≤ 1 / 10 := by
      have h5 := hN₅ N (by omega)
      have hden_ge : (N : ℝ) ^ (1 / 2 + 3 / 3200 : ℝ) ≤
          Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo) := by
        calc (N : ℝ) ^ (1 / 2 + 3 / 3200 : ℝ)
            = (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((N : ℝ) ^ (3 / 1600 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
              congr 1; norm_num
          _ ≤ Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo) := by
              rw [Real.sqrt_eq_rpow (N : ℝ)]; gcongr
      calc 28000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
              (Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹
          ≤ 28000 * (N : ℝ) ^ (9 / 40000 : ℝ) * ((N : ℝ) ^ (1 / 2 + 3 / 3200 : ℝ))⁻¹ := by gcongr
        _ = (28000 * 10 * (N : ℝ) ^ (9 / 40000 : ℝ)) /
              (10 * (N : ℝ) ^ (1 / 2 + 3 / 3200 : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (1 / 2 + 3 / 3200 : ℝ) / (10 * (N : ℝ) ^ (1 / 2 + 3 / 3200 : ℝ)) := by gcongr
        _ = 1 / 10 := by field_simp [(Real.rpow_pos_of_pos hNpos _).ne']
    linarith
  have h2m_le : 2 * ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤
      (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo ^ 2 / ((N : ℝ) * η_lo)) +
      (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo / Real.sqrt N) := by
    have hB1 : 1 ≤ B_lo := le_max_left _ _
    have hB_sq : B_lo ≤ B_lo ^ 2 := by nlinarith
    have h6 := hN₆ N (by omega)
    have hcoeff : 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 1600 : ℝ) := by
      linarith
    have hs_ge1 : 1 ≤ Real.sqrt ((N : ℝ) * η_lo * β_lo) :=
      Real.one_le_sqrt.mpr ((Real.one_le_rpow hN1 (by norm_num)).trans hNηβ_lo)
    have hinv_le : (Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹ ≤ B_lo / Real.sqrt N := by
      rw [mul_inv]
      calc (Real.sqrt N)⁻¹ * (Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹
          ≤ (Real.sqrt N)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hs_ge1
        _ = 1 / Real.sqrt N := by ring
        _ ≤ B_lo / Real.sqrt N := by gcongr
    have hp1 : 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B_lo / ((N : ℝ) * η_lo)) ≤
        (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo ^ 2 / ((N : ℝ) * η_lo)) := by
      calc 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B_lo / ((N : ℝ) * η_lo))
          ≤ 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B_lo ^ 2 / ((N : ℝ) * η_lo)) := by gcongr
        _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 1600 : ℝ)) * (B_lo ^ 2 / ((N : ℝ) * η_lo)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = _ := by ring
    have hp2 : 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
        (Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹ ≤
        (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo / Real.sqrt N) := by
      calc 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) *
              (Real.sqrt N * Real.sqrt ((N : ℝ) * η_lo * β_lo))⁻¹
          ≤ 56000 * (N : ℝ) ^ (9 / 40000 : ℝ) * (B_lo / Real.sqrt N) := by gcongr
        _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 1600 : ℝ)) * (B_lo / Real.sqrt N) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_left hm_div_lo (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨le_min hm_fifth (by simpa [normTrace_def] using hm_16), h2m_le⟩

private lemma bootstrap_stage_entry_close :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {A : Matrix (Fin N) (Fin N) ℂ} {E η_lo : ℝ},
        1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
        (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η_lo → η_lo ≤ max 10 (4 * E) →
        (N : ℝ) ^ (3 / 1600 : ℝ) ≤
          (N : ℝ) * η_lo *
            ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η_lo : ℂ))‖ →
        (∀ a b : Fin N,
          let z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
          let r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
          let β_lo : ℝ := ‖semicircleStabilityDenom 0 1 z_lo‖
          ‖entryResidual A z_lo a b‖ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) *
            entryMomScale N η_lo (6 * r) (r ^ 3 * diagImEnv N E η_lo)
              (10 * r * max 1 β_lo)) →
        let z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
        let B_lo : ℝ := max 1 ‖semicircleStabilityDenom 0 1 z_lo‖
        (∀ a b : Fin N, ‖entryResidual A z_lo a b‖ ≤ 1 / 2) ∧
          (∀ a : Fin N, 2 * ‖entryResidual A z_lo a a‖ ≤
            (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo ^ 2 / ((N : ℝ) * η_lo)) +
            (1 / 4 : ℝ) * diagImEnv N E η_lo +
            (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo / Real.sqrt N)) := by
  obtain ⟨N_env, hN_env1, hN_env⟩ := diagImEnv_le_three_halves_stabilityDenom
  obtain ⟨N₆, _, hN₆⟩ := exists_nat_mul_rpow_le 112000 (9 / 40000) (1 / 1600) (by norm_num)
  obtain ⟨N₇, _, hN₇⟩ := exists_nat_mul_rpow_le (16 * 576 ^ 2) (18 / 40000) (1 / 1600) (by norm_num)
  obtain ⟨N₈, _, hN₈⟩ := exists_nat_mul_rpow_le (2304 * 1552 ^ 2)
    (9 / 40000 + 3 / 400) (1 / 6 - 1 / 3200) (by norm_num)
  obtain ⟨N₉, _, hN₉⟩ := exists_nat_mul_rpow_le (13824 * 1552)
    (9 / 40000 + 1 / 200) (1 / 2) (by norm_num)
  let N₀ : ℕ := max (max N_env N₆) (max N₇ (max N₈ N₉))
  refine ⟨N₀, by omega, fun N hN A E η_lo hE1 hE_ub hη_lb hη_ub hNηβ_lo hent ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  set r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_rpow hN1 (by norm_num)
  have hη_lo_pos : 0 < η_lo := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  set z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
  set β_lo : ℝ := ‖semicircleStabilityDenom 0 1 z_lo‖
  set B_lo : ℝ := max 1 β_lo
  have hB1 : 1 ≤ B_lo := le_max_left _ _
  have hr5_eq : (N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 5 = (N : ℝ) ^ (9 / 40000 : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 40000 : ℝ)) 5, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos]
    congr 1; norm_num
  have hNη_lb : (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ) ≤ (N : ℝ) * η_lo := by
    calc (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ = (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * η_lo := mul_le_mul_of_nonneg_left hη_lb hNpos.le
  obtain ⟨_, _, hB_lo_ub⟩ := domain_norm_and_denom_le h1 hE1 hE_ub hη_lo_pos hη_ub
  have hI_lo : diagImEnv N E η_lo ≤ (3 / 2 : ℝ) * β_lo :=
    hN_env N (by omega) E η_lo hE1 hE_ub hη_lb hη_ub hNηβ_lo
  have hent_split (a b : Fin N) :
      ‖entryResidual A z_lo a b‖ ≤
        576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo *
          Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) +
        3456 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo / Real.sqrt N := by
    have he := hent a b; dsimp only at he; rw [entryMomScale_def] at he
    have h10_6 : 10 * r * B_lo + 6 * r ≤ 16 * r * B_lo := by nlinarith
    have hr32_le : Real.sqrt (r ^ 3) ≤ r ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : r ^ 3 ≤ r ^ 4 := by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 3]
      linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
    have hsq_split : Real.sqrt (r ^ 3 * diagImEnv N E η_lo / ((N : ℝ) * η_lo)) ≤
        r ^ 2 * Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) := by
      rw [mul_div_assoc, Real.sqrt_mul (pow_nonneg (by linarith : 0 ≤ r) 3)]
      exact mul_le_mul_of_nonneg_right hr32_le (Real.sqrt_nonneg _)
    have hr45 : r ^ 4 ≤ r ^ 5 := by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 4]
    calc ‖entryResidual A z_lo a b‖
        ≤ (N : ℝ) ^ (1 / 10000 : ℝ) * ((16 * r * B_lo) * (6 * r) ^ 2 *
            (r ^ 2 * Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) +
              6 * r / Real.sqrt N)) :=
          he.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right h10_6 (sq_nonneg _))
              (add_le_add hsq_split le_rfl) (by positivity) (by positivity)) (by positivity))
      _ = 576 * ((N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 5) * B_lo *
            Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) +
          3456 * ((N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 4) * B_lo / Real.sqrt N := by ring
      _ ≤ 576 * ((N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 5) * B_lo *
            Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) +
          3456 * ((N : ℝ) ^ (1 / 10000 : ℝ) * r ^ 5) * B_lo / Real.sqrt N := by gcongr
      _ = _ := by rw [hr5_eq]
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · have h1 := hent_split a b
    have hp1 : 576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo *
        Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) ≤ 1 / 4 := by
      have hI_ub : diagImEnv N E η_lo ≤ 2328 * (N : ℝ) ^ (1 / 200 : ℝ) :=
        hI_lo.trans (by linarith [(le_max_right 1 β_lo).trans hB_lo_ub])
      have hsq_ub : Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo)) ≤
          Real.sqrt (2328 * (N : ℝ) ^ (1 / 200 : ℝ) / (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div₀ (by positivity) hI_ub
          (Real.rpow_pos_of_pos hNpos _) hNη_lb)
      have hsq2 :
          Real.sqrt (2328 * (N : ℝ) ^ (1 / 200 : ℝ) / (N : ℝ) ^ (1 / 3 - 1 / 1600 : ℝ)) ≤
            1552 * (N : ℝ) ^ (1 / 400 : ℝ) / (N : ℝ) ^ (1 / 6 - 1 / 3200 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 400 : ℝ)) 2,
          ← Real.rpow_mul hNpos.le,
          ← Real.rpow_natCast ((N : ℝ) ^ (1 / 6 - 1 / 3200 : ℝ)) 2,
          ← Real.rpow_mul hNpos.le]
        norm_num
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _))
          (Real.rpow_nonneg hNpos.le _)
      have h8 := hN₈ N (by omega)
      calc 576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo *
              Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo))
          ≤ 576 * (N : ℝ) ^ (9 / 40000 : ℝ) * (1552 * (N : ℝ) ^ (1 / 200 : ℝ)) *
              (1552 * (N : ℝ) ^ (1 / 400 : ℝ) / (N : ℝ) ^ (1 / 6 - 1 / 3200 : ℝ)) := by
            gcongr; exact hsq_ub.trans hsq2
        _ = (2304 * 1552 ^ 2 * (N : ℝ) ^ (9 / 40000 + 3 / 400 : ℝ)) /
              (4 * (N : ℝ) ^ (1 / 6 - 1 / 3200 : ℝ)) := by
            rw [show (9 : ℝ) / 40000 + 3 / 400 = (9 / 40000 + 1 / 200) + 1 / 400 by norm_num,
              Real.rpow_add hNpos, Real.rpow_add hNpos]; ring
        _ ≤ (N : ℝ) ^ (1 / 6 - 1 / 3200 : ℝ) / (4 * (N : ℝ) ^ (1 / 6 - 1 / 3200 : ℝ)) := by gcongr
        _ = 1 / 4 := by field_simp [(Real.rpow_pos_of_pos hNpos _).ne']
    have hp2 : 3456 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo / Real.sqrt N ≤ 1 / 4 := by
      have h9 := hN₉ N (by omega)
      calc 3456 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo / Real.sqrt N
          ≤ 3456 * (N : ℝ) ^ (9 / 40000 : ℝ) * (1552 * (N : ℝ) ^ (1 / 200 : ℝ)) /
              (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; gcongr
        _ = (13824 * 1552 * (N : ℝ) ^ (9 / 40000 + 1 / 200 : ℝ)) /
              (4 * (N : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.rpow_add hNpos]; ring
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (4 * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = 1 / 4 := by field_simp [(Real.rpow_pos_of_pos hNpos _).ne']
    linarith
  · have hsp := hent_split a a
    have h6 := hN₆ N (by omega)
    have h7 := hN₇ N (by omega)
    have ham : 2 * (576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo *
        Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo))) ≤
        (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo ^ 2 / ((N : ℝ) * η_lo)) +
        (1 / 4 : ℝ) * diagImEnv N E η_lo := by
      set u : ℝ := 576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo / Real.sqrt ((N : ℝ) * η_lo)
      set v : ℝ := Real.sqrt (diagImEnv N E η_lo)
      have hsq : 0 ≤ (2 * u - (1 / 2 : ℝ) * v) ^ 2 := sq_nonneg _
      have huv : 2 * u * v ≤ 4 * u ^ 2 + (1 / 4 : ℝ) * v ^ 2 := by nlinarith
      have hlhs : 2 * (576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo *
          Real.sqrt (diagImEnv N E η_lo / ((N : ℝ) * η_lo))) = 2 * u * v := by
        dsimp only [u, v]; rw [Real.sqrt_div (diagImEnv_nonneg hη_lo_pos)]; ring
      have hvsq : v ^ 2 = diagImEnv N E η_lo := Real.sq_sqrt (diagImEnv_nonneg hη_lo_pos)
      have husq : 4 * u ^ 2 ≤
          (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo ^ 2 / ((N : ℝ) * η_lo)) := by
        dsimp only [u]
        rw [div_pow, Real.sq_sqrt (mul_pos hNpos hη_lo_pos).le]
        have hr18 : ((N : ℝ) ^ (9 / 40000 : ℝ)) ^ 2 = (N : ℝ) ^ (18 / 40000 : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (9 / 40000 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
          congr 1; norm_num
        calc 4 * ((576 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo) ^ 2 / ((N : ℝ) * η_lo))
            = (4 * 576 ^ 2 * (N : ℝ) ^ (18 / 40000 : ℝ)) *
                (B_lo ^ 2 / ((N : ℝ) * η_lo)) := by rw [← hr18]; ring
          _ ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 1600 : ℝ)) * (B_lo ^ 2 / ((N : ℝ) * η_lo)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      linarith
    have h2t : 2 * (3456 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo / Real.sqrt N) ≤
        (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 1600 : ℝ) * B_lo / Real.sqrt N) := by
      calc 2 * (3456 * (N : ℝ) ^ (9 / 40000 : ℝ) * B_lo / Real.sqrt N)
          = (6912 * (N : ℝ) ^ (9 / 40000 : ℝ)) * (B_lo / Real.sqrt N) := by ring
        _ ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 1600 : ℝ)) * (B_lo / Real.sqrt N) :=
            mul_le_mul_of_nonneg_right
              (by linarith [Real.rpow_nonneg hNpos.le (9 / 40000 : ℝ)]) (by positivity)
        _ = _ := by ring
    linarith

/-- **Deterministic macro-stage closure**: there exists a universal threshold `N₀ ≥ 1` such that
for every `N ≥ N₀`, every `(E, η_lo)` in the bootstrap domain, every `η_hi` with
`η_lo ≤ η_hi ≤ min (max 10 (4 * E)) (N^(1/40000) * η_lo)`, and every Hermitian matrix `A` in
`bootstrapGoodSet N E η_hi`, if the averaged residual obeys the macro-stage `N^(1/10000)` bound
at all `100 * N + 1` geometric mesh points from `η_hi` down to `η_lo` and the entrywise residual
obeys the macro-stage `N^(1/10000)` bound at `z_lo = E + i η_lo`, then
`A ∈ bootstrapGoodSet N E η_lo`. -/
theorem bootstrap_stage_det :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {A : Matrix (Fin N) (Fin N) ℂ}, A.IsHermitian →
      ∀ {E η_lo η_hi : ℝ},
        1 ≤ E → E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) →
        (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η_lo →
        η_lo ≤ η_hi → η_hi ≤ max 10 (4 * E) →
        η_hi ≤ (N : ℝ) ^ (1 / 40000 : ℝ) * η_lo →
        (N : ℝ) ^ (3 / 1600 : ℝ) ≤
          (N : ℝ) * η_lo *
            ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η_lo : ℂ))‖ →
        A ∈ bootstrapGoodSet N E η_hi →
        (∀ j ≤ 100 * N,
          let η_j : ℝ := max η_lo (geomEtaMesh η_hi (100 / 101) j)
          let z_j : ℂ := (E : ℂ) + Complex.I * (η_j : ℂ)
          let r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
          let β_j : ℝ := ‖semicircleStabilityDenom 0 1 z_j‖
          ‖avgResidual A z_j‖ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) *
            avgMomScale N η_j (6 * r) (4 * r ^ 2 * β_j)
              (r ^ 3 * diagImEnv N E η_j) (10 * r * max 1 β_j)) →
        (∀ a b : Fin N,
          let z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
          let r : ℝ := (N : ℝ) ^ (1 / 40000 : ℝ)
          let β_lo : ℝ := ‖semicircleStabilityDenom 0 1 z_lo‖
          ‖entryResidual A z_lo a b‖ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) *
            entryMomScale N η_lo (6 * r) (r ^ 3 * diagImEnv N E η_lo)
              (10 * r * max 1 β_lo)) →
        A ∈ bootstrapGoodSet N E η_lo := by
  obtain ⟨N_a, hNa1, havg_c⟩ := bootstrap_stage_avg_close
  obtain ⟨N_e, _, hent_c⟩ := bootstrap_stage_entry_close
  refine ⟨max N_a N_e, by omega,
    fun N hN A hA E η_lo η_hi hE1 hE_ub hη_lb hlo_hi hhi_ub hhi_rat hNηβ_lo hgood havg hent ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hη_lo_pos : 0 < η_lo := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lb
  set z_lo : ℂ := (E : ℂ) + Complex.I * (η_lo : ℂ)
  have hz_lo : 0 < z_lo.im := by simp [z_lo, hη_lo_pos]
  obtain ⟨hm_min, h2m⟩ := havg_c N (by omega) hA hE1 hE_ub hη_lb hlo_hi hhi_ub hhi_rat
    hNηβ_lo hgood havg
  obtain ⟨hent_half, h2ent⟩ :=
    hent_c N (by omega) hE1 hE_ub hη_lb (hlo_hi.trans hhi_ub) hNηβ_lo hent
  have hm_half : ‖normTrace A z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤ 1 / 2 :=
    (hm_min.trans (min_le_left _ _)).trans (by norm_num)
  rw [bootstrapGoodSet_def]; dsimp only
  change ‖normTrace (hermPart A) z_lo - resolventTransform (semicircleReal 0 1) z_lo‖ ≤
      min (1 / 5) (‖semicircleStabilityDenom 0 1 z_lo‖ / 16) ∧
    (∀ u v, ‖(hermPart A - z_lo • 1)⁻¹ u v‖ ≤ 3) ∧
    (∀ u, ((hermPart A - z_lo • 1)⁻¹ u u).im ≤ diagImEnv N E η_lo)
  rw [hermPart_eq_self hA]
  refine ⟨hm_min, fun a b ↦ norm_resolvent_apply_le_three_of_entryResidual hz_lo hm_half
    (hent_half a b), fun a ↦ ?_⟩
  have him_a := im_resolvent_diag_le_of_entryResidual hz_lo hm_half a
  have hdiag_eq : diagImEnv N E η_lo = 2 * (resolventTransform (semicircleReal 0 1) z_lo).im +
      (N : ℝ) ^ (1 / 1600 : ℝ) * (max 1 ‖semicircleStabilityDenom 0 1 z_lo‖) ^ 2 / ((N : ℝ) * η_lo)
      + (N : ℝ) ^ (1 / 1600 : ℝ) * max 1 ‖semicircleStabilityDenom 0 1 z_lo‖ / Real.sqrt N := by
    rw [diagImEnv_def]
  linarith [h2ent a,
    (im_resolventTransform_pos (μ := semicircleReal 0 1) (IsProbabilityMeasure.ne_zero _) hz_lo).le]

end BootstrapStageClosure

end ProbabilityTheory
end
