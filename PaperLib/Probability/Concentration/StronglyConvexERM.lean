module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.UniformStability
public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Strongly Convex ERM Stability, SAA Transfer, and Sharpness Witnesses

This module establishes baseline-shift and unbiasedness helpers for risk and uniform stability,
quadratic growth for minimizers of strongly convex objectives, parameter and uniform stability of
strongly convex regularized empirical risk minimization (ERM) in real Hilbert spaces, the
sample-average-approximation (SAA) excess-risk transfer theorem (via
`ProbabilityTheory.feldman_vondrak_uniform_stability_half`), and concrete positive and negative
sharpness witnesses.

## Main declarations

* `ProbabilityTheory.IsUniformlyStable.sub_baseline`,
  `ProbabilityTheory.populationRisk_sub_baseline`,
  `ProbabilityTheory.empiricalRisk_sub_baseline`,
  `ProbabilityTheory.integral_empiricalRisk_pi`.
* `ProbabilityTheory.strongConvexOn_mul_half_norm_sub_sq_le_of_isMinOn`,
  `ProbabilityTheory.stronglyConvexERM_norm_sub_le`,
  `ProbabilityTheory.stronglyConvexERM_isUniformlyStable`,
  `ProbabilityTheory.saa_excessRisk_le_of_stronglyConvexERM`.
* `ProbabilityTheory.exists_nontrivial_stronglyConvexERM_witness`,
  `ProbabilityTheory.exists_not_isUniformlyStable_unregularized_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Baseline-Shift & Unbiasedness Helpers for Risk and Uniform Stability -/

section RiskHelpers

/-- Shifting a loss function by an algorithm-independent baseline `h : Z → ℝ` preserves uniform
stability with the exact same constant `γ`. -/
theorem IsUniformlyStable.sub_baseline {ι H Z : Type*} {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} (hA : IsUniformlyStable ℓ A γ) (h : Z → ℝ) :
    IsUniformlyStable (fun w z ↦ ℓ w z - h z) A γ := by
  rw [isUniformlyStable_iff] at hA ⊢
  intro i s s' hss' z
  simpa only [sub_sub_sub_cancel_right] using hA i s s' hss' z

/-- Linearity of `populationRisk` under subtracting an integrable baseline `h : Z → ℝ`. -/
theorem populationRisk_sub_baseline {H Z : Type*} [MeasurableSpace Z] {ℓ : H → Z → ℝ}
    {P : Measure Z} {w : H} {h : Z → ℝ} (hℓ : Integrable (ℓ w) P) (hh : Integrable h P) :
    populationRisk P (fun w' z ↦ ℓ w' z - h z) w = populationRisk P ℓ w - ∫ z, h z ∂P := by
  simp only [populationRisk_apply]
  exact integral_sub hℓ hh

/-- Subtracting a sample-independent baseline `h : Z → ℝ` from the loss subtracts its empirical
average from `empiricalRisk`. -/
theorem empiricalRisk_sub_baseline {ι H Z : Type*} [Fintype ι] (ℓ : H → Z → ℝ)
    (w : H) (S : ι → Z) (h : Z → ℝ) :
    empiricalRisk (fun w' z ↦ ℓ w' z - h z) w S =
      empiricalRisk ℓ w S - ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, h (S i) := by
  simp only [empiricalRisk_apply, Finset.sum_sub_distrib, mul_sub]

/-- Unbiasedness of `empiricalRisk` under i.i.d. product sampling `Measure.pi (fun _ : ι ↦ P)`
when `[Nonempty ι]` and `ℓ w` is `P`-integrable. -/
theorem integral_empiricalRisk_pi {ι H Z : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Z]
    {P : Measure Z} [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {w : H}
    (hw : Integrable (ℓ w) P) :
    ∫ S, empiricalRisk ℓ w S ∂(Measure.pi fun _ : ι ↦ P) = populationRisk P ℓ w := by
  simp_rw [empiricalRisk_eq_empiricalExpectation, populationRisk_apply]
  exact integral_empiricalExpectation_pi hw

end RiskHelpers

/-! ### 2. Strongly Convex ERM Stability and SAA Excess-Risk Transfer -/

section StronglyConvexERM

/-- **Quadratic growth for minimizers of strongly convex functions**: if `F : E → ℝ` is
`μ`-strongly convex on a convex set `K` and `w ∈ K` minimizes `F` over `K`, then for every
`x ∈ K`, `(μ / 2) * ‖w - x‖ ^ 2 ≤ F x - F w`. -/
theorem strongConvexOn_mul_half_norm_sub_sq_le_of_isMinOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {μ : ℝ} {F : E → ℝ}
    (hF : StrongConvexOn K μ F) {w x : E} (hw : w ∈ K) (hx : x ∈ K)
    (hmin : ∀ y ∈ K, F w ≤ F y) :
    (μ / 2) * ‖w - x‖ ^ 2 ≤ F x - F w := by
  have ht_le : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * (μ / 2 * ‖w - x‖ ^ 2) ≤ F x - F w := by
    intro t ht0 ht1
    have hmem : (1 - t) • w + t • x ∈ K :=
      hF.1 hw hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hmin_t : F w ≤ F ((1 - t) • w + t • x) := hmin _ hmem
    have hconv := hF.2 hw hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hmul : 0 ≤ t * ((F x - F w) - (1 - t) * (μ / 2 * ‖w - x‖ ^ 2)) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
  by_contra! hlt
  have hFw_le : 0 ≤ F x - F w := sub_nonneg.mpr (hmin x hx)
  have hpos : 0 < μ / 2 * ‖w - x‖ ^ 2 := hFw_le.trans_lt hlt
  let ε : ℝ := μ / 2 * ‖w - x‖ ^ 2 - (F x - F w)
  have hε : 0 < ε := sub_pos.mpr hlt
  let t : ℝ := (1 / 2 : ℝ) * min 1 (ε / (μ / 2 * ‖w - x‖ ^ 2))
  have ht0 : 0 < t := mul_pos (by positivity) (lt_min one_pos (div_pos hε hpos))
  have ht1 : t < 1 := (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans_lt
    (by norm_num)
  have ht_mul : t * (μ / 2 * ‖w - x‖ ^ 2) ≤ ε / 2 := by
    have hmin_r : t ≤ (1 / 2 : ℝ) * (ε / (μ / 2 * ‖w - x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hmin_r hpos.le
    refine h1.trans_eq ?_
    calc (1 / 2 : ℝ) * (ε / (μ / 2 * ‖w - x‖ ^ 2)) * (μ / 2 * ‖w - x‖ ^ 2)
        = (1 / 2 : ℝ) * (ε / (μ / 2 * ‖w - x‖ ^ 2) * (μ / 2 * ‖w - x‖ ^ 2)) := by ring
      _ = (1 / 2 : ℝ) * ε := by rw [div_mul_cancel₀ _ hpos.ne']
      _ = ε / 2 := by ring
  have hbound := ht_le t ht0 ht1
  dsimp only [ε] at ht_mul
  linarith

private lemma strongConvexOn_half_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) (μ : ℝ) :
    StrongConvexOn Set.univ μ (fun x ↦ (μ / 2) * ‖x - x₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b _ha _hb hab ↦ ?_⟩
  have hrew : ∀ z : E, (μ / 2) * ‖z - x₀‖ ^ 2 - μ / 2 * ‖z‖ ^ 2 =
      -μ * inner ℝ z x₀ + (μ / 2) * ‖x₀‖ ^ 2 := fun z ↦ by
    rw [norm_sub_sq_real]; ring
  simp only [smul_eq_mul, hrew, inner_add_left, real_inner_smul_left]
  refine le_of_eq ?_
  calc -μ * (a * inner ℝ x x₀ + b * inner ℝ y x₀) + μ / 2 * ‖x₀‖ ^ 2
      = a * (-μ * inner ℝ x x₀ + μ / 2 * ‖x₀‖ ^ 2) +
          b * (-μ * inner ℝ y x₀ + μ / 2 * ‖x₀‖ ^ 2) -
          (a + b - 1) * (μ / 2 * ‖x₀‖ ^ 2) := by ring
    _ = a * (-μ * inner ℝ x x₀ + μ / 2 * ‖x₀‖ ^ 2) +
          b * (-μ * inner ℝ y x₀ + μ / 2 * ‖x₀‖ ^ 2) := by rw [hab]; ring

private lemma convexOn_empRisk_of_convexOn {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {K : Set E} (hK : Convex ℝ K) {f : E → Z → ℝ}
    (hconv : ∀ z : Z, ConvexOn ℝ K (fun x ↦ f x z)) (S : Fin n → Z) :
    ConvexOn ℝ K (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i)) := by
  have hsum : ConvexOn ℝ K (fun x ↦ ∑ i : Fin n, f x (S i)) := by
    refine ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hconv (S i)).2 hx hy ha hb hab
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma strongConvexOn_add_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {μ : ℝ} {g₁ g₂ : E → ℝ} (h1 : ConvexOn ℝ K g₁)
    (h2 : StrongConvexOn Set.univ μ g₂) :
    StrongConvexOn K μ (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨h1.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have c1 := h1.2 hx hy ha hb hab
  have c2 := h2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at c1 c2 ⊢
  linarith

/-- **Parameter stability of strongly convex regularized ERM**: on a real inner product space `E`,
if `K` is convex, `0 < μ`, `0 ≤ L₀`, `1 ≤ n`, `f · z` is convex on `Set.univ` and `L₀`-Lipschitz
for every `z`, and `A S ∈ K` minimizes `x ↦ (n : ℝ)⁻¹ * ∑ i, f x (S i) + (μ / 2) * ‖x - x₀‖ ^ 2`
on `K`, then `‖A (Function.update S i z') - A S‖ ≤ 2 * L₀ / (μ * n)`. -/
theorem stronglyConvexERM_norm_sub_le
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x₀ : E} {μ L₀ : ℝ} (hμ : 0 < μ) (hL₀ : 0 ≤ L₀)
    {n : ℕ} (hn : 1 ≤ n) {f : E → Z → ℝ} (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun x ↦ f x z))
    (hlip : ∀ (z : Z) (x y : E), |f x z - f y z| ≤ L₀ * ‖x - y‖)
    {A : (Fin n → Z) → E} (hA_mem : ∀ S, A S ∈ K)
    (hA_min : ∀ S, ∀ x ∈ K,
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (A S) (S i) + (μ / 2) * ‖A S - x₀‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i) + (μ / 2) * ‖x - x₀‖ ^ 2)
    (S : Fin n → Z) (i : Fin n) (z' : Z) :
    ‖A (Function.update S i z') - A S‖ ≤ 2 * L₀ / (μ * n) := by
  let S' : Fin n → Z := Function.update S i z'
  let obj : (Fin n → Z) → E → ℝ := fun T x ↦
    (n : ℝ)⁻¹ * ∑ j : Fin n, f x (T j) + (μ / 2) * ‖x - x₀‖ ^ 2
  have hsc : ∀ T : Fin n → Z, StrongConvexOn K μ (obj T) := fun T ↦
    strongConvexOn_add_convexOn (convexOn_empRisk_of_convexOn hK
      (fun z ↦ (hconv z).subset (Set.subset_univ K) hK) T)
      (strongConvexOn_half_mul_norm_sub_sq x₀ μ)
  let w : E := A S
  let w' : E := A S'
  have hg1 : (μ / 2) * ‖w - w'‖ ^ 2 ≤ obj S w' - obj S w :=
    strongConvexOn_mul_half_norm_sub_sq_le_of_isMinOn (hsc S)
      (hA_mem S) (hA_mem S') (hA_min S)
  have hg2 : (μ / 2) * ‖w' - w‖ ^ 2 ≤ obj S' w - obj S' w' :=
    strongConvexOn_mul_half_norm_sub_sq_le_of_isMinOn (hsc S')
      (hA_mem S') (hA_mem S) (hA_min S')
  rw [norm_sub_rev w w'] at hg1
  have hcancel : (obj S w' - obj S w) + (obj S' w - obj S' w') =
      (n : ℝ)⁻¹ * ((f w' (S i) - f w (S i)) + (f w z' - f w' z')) := by
    dsimp only [obj]
    have hdiff : ∀ x : E,
        ((n : ℝ)⁻¹ * ∑ j : Fin n, f x (S j) + (μ / 2) * ‖x - x₀‖ ^ 2) -
          ((n : ℝ)⁻¹ * ∑ j : Fin n, f x (S' j) + (μ / 2) * ‖x - x₀‖ ^ 2) =
          (n : ℝ)⁻¹ * (f x (S i) - f x z') := fun x ↦ by
      rw [show ((n : ℝ)⁻¹ * ∑ j, f x (S j) + (μ / 2) * ‖x - x₀‖ ^ 2) -
          ((n : ℝ)⁻¹ * ∑ j, f x (S' j) + (μ / 2) * ‖x - x₀‖ ^ 2) =
          (n : ℝ)⁻¹ * ∑ j, (f x (S j) - f x (S' j)) by
        rw [Finset.sum_sub_distrib]; ring]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [S']
      · intro j _ hji; simp [S', Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have heq : (obj S w' - obj S w) + (obj S' w - obj S' w') =
        (obj S w' - obj S' w') - (obj S w - obj S' w) := by ring
    rw [heq, hdiff w', hdiff w]
    ring
  have hquad : μ * ‖w' - w‖ ^ 2 ≤ 2 * L₀ / n * ‖w' - w‖ := by
    have h1 := add_le_add hg1 hg2
    rw [hcancel] at h1
    have hlip1 : f w' (S i) - f w (S i) ≤ L₀ * ‖w' - w‖ :=
      (le_abs_self _).trans (hlip (S i) w' w)
    have hlip2 : f w z' - f w' z' ≤ L₀ * ‖w' - w‖ := by
      rw [← norm_sub_rev w w']; exact (le_abs_self _).trans (hlip z' w w')
    have h2 : (n : ℝ)⁻¹ * ((f w' (S i) - f w (S i)) + (f w z' - f w' z')) ≤
        2 * L₀ / n * ‖w' - w‖ := by
      calc (n : ℝ)⁻¹ * ((f w' (S i) - f w (S i)) + (f w z' - f w' z'))
          ≤ (n : ℝ)⁻¹ * (L₀ * ‖w' - w‖ + L₀ * ‖w' - w‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hlip1 hlip2) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 2 * L₀ / n * ‖w' - w‖ := by ring
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (w' - w)) with hw0 | hw_pos
  · rw [← hw0]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : μ * ‖w' - w‖ ≤ 2 * L₀ / n := by
      have hsq : μ * ‖w' - w‖ * ‖w' - w‖ ≤ (2 * L₀ / n) * ‖w' - w‖ := by
        simpa [sq, mul_assoc] using hquad
      exact le_of_mul_le_mul_right hsq hw_pos
    exact (le_div_iff₀' (mul_pos hμ hn_pos)).mpr (by
      calc (μ * n) * ‖w' - w‖ = n * (μ * ‖w' - w‖) := by ring
        _ ≤ n * (2 * L₀ / n) := mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = 2 * L₀ := by field_simp [hn_pos.ne'])

/-- **Uniform stability of strongly convex regularized ERM**: under the hypotheses of
`stronglyConvexERM_norm_sub_le`, `IsUniformlyStable f A (2 * L₀ ^ 2 / (μ * n))`. -/
theorem stronglyConvexERM_isUniformlyStable
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x₀ : E} {μ L₀ : ℝ} (hμ : 0 < μ) (hL₀ : 0 ≤ L₀)
    {n : ℕ} (hn : 1 ≤ n) {f : E → Z → ℝ} (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun x ↦ f x z))
    (hlip : ∀ (z : Z) (x y : E), |f x z - f y z| ≤ L₀ * ‖x - y‖)
    {A : (Fin n → Z) → E} (hA_mem : ∀ S, A S ∈ K)
    (hA_min : ∀ S, ∀ x ∈ K,
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (A S) (S i) + (μ / 2) * ‖A S - x₀‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i) + (μ / 2) * ‖x - x₀‖ ^ 2) :
    IsUniformlyStable f A (2 * L₀ ^ 2 / (μ * n)) := by
  rw [isUniformlyStable_iff_update]
  intro i S z' z
  have hnorm := stronglyConvexERM_norm_sub_le hK hμ hL₀ hn hconv hlip hA_mem hA_min S i z'
  calc |f (A S) z - f (A (Function.update S i z')) z|
      ≤ L₀ * ‖A S - A (Function.update S i z')‖ := hlip z _ _
    _ = L₀ * ‖A (Function.update S i z') - A S‖ := by rw [norm_sub_rev]
    _ ≤ L₀ * (2 * L₀ / (μ * n)) := mul_le_mul_of_nonneg_left hnorm hL₀
    _ = 2 * L₀ ^ 2 / (μ * n) := by ring

private lemma half_lt_log_two_sc : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have hexp4 : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma eight_mul_fvConst_add_four_le : 8 * fvConst + 4 ≤ 250000 := by
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith
  have he3 : Real.exp 1 * Real.exp 1 ^ 2 < 2.72 * 2.72 ^ 2 := by nlinarith
  rw [fvConst_def, bkzConst_def, hexp2]
  nlinarith

/-- **High-probability SAA excess-risk transfer for strongly convex regularized ERM**:
combining uniform stability (`stronglyConvexERM_isUniformlyStable`) and the Feldman–Vondrák
generalization bound (`feldman_vondrak_uniform_stability_half`) on the shifted nonnegative loss
`f x z - f x₀ z + L₀ * R` (bounded in `[0, 2 * L₀ * R]` on `Metric.closedBall x₀ R`), with
`μ = L₀ * log n / (R * √n)`, for `2 ≤ n`, `0 < R`, `0 < L₀`, `0 < δ ≤ 1`,
`Integrable (fun z ↦ f x₀ z) P`, and any `xStar ∈ Metric.closedBall x₀ R`, with
`Measure.pi`-probability at least `1 - δ`,
`populationRisk P f (A S) - populationRisk P f xStar ≤`
`250000 * (L₀ * R / √n) * Real.log (n / δ)`. -/
theorem saa_excessRisk_le_of_stronglyConvexERM
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {x₀ xStar : E} {R L₀ δ : ℝ} (hR : 0 < R) (hL₀ : 0 < L₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n)
    {f : E → Z → ℝ} (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun x ↦ f x z))
    (hlip : ∀ (z : Z) (x y : E), |f x z - f y z| ≤ L₀ * ‖x - y‖)
    {A : (Fin n → Z) → E} (hA_mem : ∀ S, A S ∈ Metric.closedBall x₀ R)
    (hA_min : ∀ S, ∀ x ∈ Metric.closedBall x₀ R,
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (A S) (S i) +
          (L₀ * Real.log n / (R * Real.sqrt n) / 2) * ‖A S - x₀‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i) +
          (L₀ * Real.log n / (R * Real.sqrt n) / 2) * ‖x - x₀‖ ^ 2)
    (hxStar : xStar ∈ Metric.closedBall x₀ R)
    (hmeas_A : Measurable (fun p : (Fin n → Z) × Z ↦ f (A p.1) p.2))
    (hmeas_x₀ : Measurable (fun z : Z ↦ f x₀ z))
    (hmeas_xStar : Measurable (fun z : Z ↦ f xStar z))
    (hint_x₀ : Integrable (fun z : Z ↦ f x₀ z) P) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S | populationRisk P f (A S) - populationRisk P f xStar ≤
        250000 * (L₀ * R / Real.sqrt n) * Real.log (n / δ)} := by
  let Pn : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ P
  let μ : ℝ := L₀ * Real.log n / (R * Real.sqrt n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hμ_pos : 0 < μ := by positivity
  have hstab_f : IsUniformlyStable f A (2 * L₀ ^ 2 / (μ * n)) :=
    stronglyConvexERM_isUniformlyStable (convex_closedBall x₀ R) hμ_pos hL₀.le (by omega)
      hconv hlip hA_mem hA_min
  let ℓs : E → Z → ℝ := fun x z ↦ f x z - f x₀ z
  let γ : ℝ := 2 * L₀ * R / (Real.sqrt n * Real.log n)
  have hstab_s : IsUniformlyStable ℓs A γ := by
    have h1 := IsUniformlyStable.sub_baseline hstab_f (f x₀)
    have hγ_eq : 2 * L₀ ^ 2 / (μ * n) = γ := by
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      have hsr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc 2 * L₀ ^ 2 / (μ * n)
          = 2 * L₀ ^ 2 / ((L₀ * Real.log n / (R * Real.sqrt n)) * n) := rfl
        _ = 2 * L₀ * R * Real.sqrt n / (Real.log n * n) := by
            field_simp [hR.ne', hL₀.ne', hlogn_pos.ne', hn_pos.ne', hsr]
        _ = 2 * L₀ * R * Real.sqrt n / (Real.log n * (Real.sqrt n * Real.sqrt n)) := by rw [hsq]
        _ = γ := by dsimp only [γ]; field_simp [hsr, hlogn_pos.ne']
    exact hγ_eq ▸ h1
  let M : ℝ := L₀ * R
  have hM_pos : 0 < M := mul_pos hL₀ hR
  have hbdd_A : ∀ S z, |ℓs (A S) z| ≤ M := fun S z ↦ by
    have hm := mem_closedBall_iff_norm.mp (hA_mem S)
    exact (hlip z (A S) x₀).trans (mul_le_mul_of_nonneg_left hm hL₀.le)
  have hbdd_xStar : ∀ z, |ℓs xStar z| ≤ M := fun z ↦ by
    have hm := mem_closedBall_iff_norm.mp hxStar
    exact (hlip z xStar x₀).trans (mul_le_mul_of_nonneg_left hm hL₀.le)
  have hmeas_sA : Measurable (fun p : (Fin n → Z) × Z ↦ ℓs (A p.1) p.2) :=
    hmeas_A.sub (hmeas_x₀.comp measurable_snd)
  have hpop_meas : Measurable (fun S : Fin n → Z ↦ populationRisk P ℓs (A S)) := by
    simpa only [populationRisk_def] using
      hmeas_sA.stronglyMeasurable.integral_prod_right.measurable
  have hemp_meas : Measurable (fun S : Fin n → Z ↦ empiricalRisk ℓs (A S) S) := by
    simp only [empiricalRisk_apply, Fintype.card_fin]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      hmeas_sA.comp (measurable_id.prodMk (measurable_pi_apply i)))
  let A_shift : (Fin n → Z) → Z → ℝ := fun S z ↦ ℓs (A S) z + M
  have hshift_meas : Measurable (Function.uncurry A_shift) :=
    hmeas_sA.add measurable_const
  have hshift_bdd : ∀ S z, 0 ≤ A_shift S z ∧ A_shift S z ≤ 2 * M := fun S z ↦ by
    have h := abs_le.mp (hbdd_A S z)
    dsimp only [A_shift]; constructor <;> linarith
  have hshift_stab : ∀ S j y z, |A_shift S z - A_shift (Function.update S j y) z| ≤ γ := by
    intro S j y z
    dsimp only [A_shift]
    rw [add_sub_add_right_eq_sub]
    exact hstab_s.abs_sub_update_le j S y z
  have hshift_diff : ∀ S : Fin n → Z,
      (∫ z, A_shift S z ∂P - (n : ℝ)⁻¹ * ∑ j : Fin n, A_shift S (S j)) =
        populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S := fun S ↦ by
    have hmeas_S : Measurable (fun z ↦ ℓs (A S) z) :=
      hmeas_sA.comp (measurable_const.prodMk measurable_id)
    have hint_S : Integrable (fun z ↦ ℓs (A S) z) P :=
      (integrable_const M).mono' hmeas_S.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hbdd_A S z)
    have hint_eq : ∫ z, A_shift S z ∂P = populationRisk P ℓs (A S) + M := by
      dsimp only [A_shift]
      rw [integral_add hint_S (integrable_const M), integral_const, probReal_univ, one_smul,
        populationRisk_apply]
    have hemp_eq : (n : ℝ)⁻¹ * ∑ j : Fin n, A_shift S (S j) = empiricalRisk ℓs (A S) S + M := by
      dsimp only [A_shift]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
        empiricalRisk_apply, Fintype.card_fin]
    rw [hint_eq, hemp_eq]; ring
  let b1 : ℝ := fvConst * (γ * Real.log n * Real.log (n / (δ / 2)) +
    (2 * M) * Real.sqrt (Real.log (1 / (δ / 2)) / n))
  have htail1_le : Pn.real {S | b1 ≤ |populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S|} ≤
      δ / 2 := by
    have hfv := feldman_vondrak_uniform_stability_half (by omega : 1 ≤ n) P hshift_meas
      (by positivity : 0 < 2 * M) (by positivity : 0 ≤ γ) hshift_bdd hshift_stab
      (β := δ / 2) ⟨by positivity, by linarith⟩
    simpa only [hshift_diff] using hfv
  have htail1 :
      Pn.real {S | b1 < |populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S|} ≤ δ / 2 := by
    have hsub : {S : Fin n → Z | b1 < |populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S|} ⊆
        {S : Fin n → Z | b1 ≤ |populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S|} :=
      fun _ (h : _ < _) ↦ h.le
    exact (measureReal_mono hsub).trans htail1_le
  let gStar : (Fin n → Z) → ℝ := fun S ↦ empiricalRisk ℓs xStar S
  have hgStar_meas : Measurable gStar := by
    simp only [gStar, empiricalRisk_apply, Fintype.card_fin]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hmeas_xStar.sub hmeas_x₀).comp (measurable_pi_apply i))
  have hgStar_bd : HasBoundedDifferences gStar (fun _ : Fin n ↦ 2 * M / n) := by
    rw [hasBoundedDifferences_iff_update]
    intro i S z'
    have hdiff : gStar (Function.update S i z') - gStar S =
        (n : ℝ)⁻¹ * (ℓs xStar z' - ℓs xStar (S i)) := by
      simp only [gStar, empiricalRisk_apply, Fintype.card_fin, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |ℓs xStar z' - ℓs xStar (S i)|
        ≤ (n : ℝ)⁻¹ * (|ℓs xStar z'| + |ℓs xStar (S i)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * (M + M) := by gcongr; exacts [hbdd_xStar z', hbdd_xStar (S i)]
      _ = 2 * M / n := by ring
  have hgStar_int_eq : ∫ S, gStar S ∂Pn = populationRisk P ℓs xStar := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hint : Integrable (ℓs xStar) P :=
      (integrable_const M).mono' (hmeas_xStar.sub hmeas_x₀).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hbdd_xStar z)
    exact integral_empiricalRisk_pi hint
  let b3 : ℝ := M * Real.sqrt (2 * Real.log (4 / δ) / n)
  have hb3_nn : 0 ≤ b3 := by positivity
  have htail3_le : Pn.real {S | b3 ≤ |gStar S - populationRisk P ℓs xStar|} ≤ δ / 2 := by
    rw [← hgStar_int_eq]
    have hmcd := hgStar_bd.measureReal_abs_sub_integral_ge_le (fun _ ↦ P) hgStar_meas hb3_nn
    refine hmcd.trans_eq ?_
    have hsum_sq : ∑ _i : Fin n, (2 * M / (n : ℝ)) ^ 2 = 4 * M ^ 2 / n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have h4δ : 0 < 4 / δ := by positivity
    have hlog4_nn : 0 ≤ Real.log (4 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    rw [hsum_sq, show b3 ^ 2 = M ^ 2 * (2 * Real.log (4 / δ) / n) by
      dsimp only [b3]; rw [mul_pow, Real.sq_sqrt (by positivity)],
      show -2 * (M ^ 2 * (2 * Real.log (4 / δ) / n)) / (4 * M ^ 2 / n) =
        -Real.log (4 / δ) by field_simp [hM_pos.ne', hn_pos.ne']; ring,
      Real.exp_neg, Real.exp_log h4δ, inv_div]
    ring
  have htail3 : Pn.real {S | b3 < |gStar S - populationRisk P ℓs xStar|} ≤ δ / 2 := by
    have hsub : {S : Fin n → Z | b3 < |gStar S - populationRisk P ℓs xStar|} ⊆
        {S : Fin n → Z | b3 ≤ |gStar S - populationRisk P ℓs xStar|} := fun _ (h : _ < _) ↦ h.le
    exact (measureReal_mono hsub).trans htail3_le
  have hlog_nδ_ge : (1 / 2 : ℝ) < Real.log (n / δ) := by
    have h2 : (2 : ℝ) ≤ n / δ := by
      calc (2 : ℝ) ≤ n := by exact_mod_cast hn
        _ = n / 1 := (div_one _).symm
        _ ≤ n / δ := div_le_div_of_nonneg_left hn_pos.le hδ0 hδ1
    exact half_lt_log_two_sc.trans_le (Real.log_le_log (by norm_num) h2)
  have hlog2_le : Real.log (n / (δ / 2)) ≤ 2 * Real.log (n / δ) := by
    have hle : n / (δ / 2) ≤ (n / δ) ^ 2 := by
      have h2 : (2 : ℝ) ≤ n / δ := by
        calc (2 : ℝ) ≤ n := by exact_mod_cast hn
          _ = n / 1 := (div_one _).symm
          _ ≤ n / δ := div_le_div_of_nonneg_left hn_pos.le hδ0 hδ1
      calc n / (δ / 2) = 2 * (n / δ) := by ring
        _ ≤ (n / δ) * (n / δ) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (n / δ) ^ 2 := (sq _).symm
    have hlog := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog4_le : Real.log (4 / δ) ≤ 2 * Real.log (n / δ) := by
    have hle : 4 / δ ≤ (n / δ) ^ 2 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc 4 / δ = 4 * δ / δ ^ 2 := by field_simp [hδ0.ne']
        _ ≤ 4 * 1 / δ ^ 2 := by gcongr
        _ = 4 / δ ^ 2 := by ring
        _ ≤ n ^ 2 / δ ^ 2 := by gcongr
        _ = (n / δ) ^ 2 := (div_pow _ _ 2).symm
    have hlog := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hb1_le : b1 ≤ (8 * fvConst) * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by
    have hterm1 : γ * Real.log n * Real.log (n / (δ / 2)) ≤
        4 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by
      have heq : γ * Real.log n = 2 * (L₀ * R / Real.sqrt n) := by
        dsimp only [γ]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hlogn_pos.ne']
      rw [heq]
      calc 2 * (L₀ * R / Real.sqrt n) * Real.log (n / (δ / 2))
          ≤ 2 * (L₀ * R / Real.sqrt n) * (2 * Real.log (n / δ)) := by gcongr
        _ = 4 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by ring
    have hterm2 : (2 * M) * Real.sqrt (Real.log (1 / (δ / 2)) / n) ≤
        4 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by
      have hlog1_le : Real.log (1 / (δ / 2)) ≤ 2 * Real.log (n / δ) := by
        have h1n : 1 / (δ / 2) ≤ n / (δ / 2) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
        exact (Real.log_le_log (by positivity) h1n).trans hlog2_le
      have hsq : Real.sqrt (Real.log (1 / (δ / 2)) / n) ≤
          2 * Real.log (n / δ) / Real.sqrt n := by
        rw [Real.sqrt_div (Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith))]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, hlog1_le.trans ?_⟩
        nlinarith [hlog_nδ_ge]
      calc (2 * M) * Real.sqrt (Real.log (1 / (δ / 2)) / n)
          ≤ (2 * (L₀ * R)) * (2 * Real.log (n / δ) / Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by ring
    have hfv_pos := fvConst_pos
    dsimp only [b1]
    nlinarith
  have hb2_le : (μ / 2) * R ^ 2 ≤ (1 / 2 : ℝ) * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by
    have heq : (μ / 2) * R ^ 2 = (1 / 2 : ℝ) * (L₀ * R / Real.sqrt n) * Real.log n := by
      dsimp only [μ]; field_simp [hR.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    have hlog_le : Real.log n ≤ Real.log (n / δ) :=
      Real.log_le_log hn_pos (le_div_self hn_pos.le hδ0 hδ1)
    rw [heq]; gcongr
  have hb3_le : b3 ≤ 3 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by
    have hsq : Real.sqrt (2 * Real.log (4 / δ) / n) ≤ 3 * Real.log (n / δ) / Real.sqrt n := by
      rw [Real.sqrt_div (by
        have : (1 : ℝ) ≤ 4 / δ := by rw [one_le_div hδ0]; linarith
        exact mul_nonneg zero_le_two (Real.log_nonneg this))]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have : 2 * Real.log (4 / δ) ≤ 4 * Real.log (n / δ) := by linarith [hlog4_le]
      nlinarith [hlog_nδ_ge]
    calc b3 = (L₀ * R) * Real.sqrt (2 * Real.log (4 / δ) / n) := rfl
      _ ≤ (L₀ * R) * (3 * Real.log (n / δ) / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hsq hM_pos.le
      _ = 3 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by ring
  let E1 : Set (Fin n → Z) :=
    {S | b1 < |populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S|}
  let E3 : Set (Fin n → Z) := {S | b3 < |gStar S - populationRisk P ℓs xStar|}
  have hmE1 : MeasurableSet E1 :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hpop_meas.sub hemp_meas))
  have hmE3 : MeasurableSet E3 :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hgStar_meas.sub measurable_const))
  have hbad : Pn.real (E1 ∪ E3) ≤ δ :=
    (measureReal_union_le E1 E3).trans (by linarith [htail1, htail3])
  have hgood_prob : 1 - δ ≤ Pn.real (E1 ∪ E3)ᶜ := by
    rw [probReal_compl_eq_one_sub₀ (hmE1.union hmE3).nullMeasurableSet]
    linarith
  have hgood_sub : (E1 ∪ E3)ᶜ ⊆ {S : Fin n → Z |
      populationRisk P f (A S) - populationRisk P f xStar ≤
        250000 * (L₀ * R / Real.sqrt n) * Real.log (n / δ)} := by
    intro S hS
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hS
    have h1 : |populationRisk P ℓs (A S) - empiricalRisk ℓs (A S) S| ≤ b1 := not_lt.mp hS.1
    have h3 : |gStar S - populationRisk P ℓs xStar| ≤ b3 := not_lt.mp hS.2
    have h2 : empiricalRisk ℓs (A S) S - gStar S ≤ (μ / 2) * R ^ 2 := by
      have hmin := hA_min S xStar hxStar
      have _hnormA : ‖A S - x₀‖ ^ 2 ≥ 0 := sq_nonneg _
      have hnormX : ‖xStar - x₀‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hxStar) 2
      have hdiff_emp : empiricalRisk ℓs (A S) S - gStar S =
          (n : ℝ)⁻¹ * ∑ i : Fin n, f (A S) (S i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f xStar (S i) := by
        simp only [gStar, empiricalRisk_apply, Fintype.card_fin, ℓs, Finset.sum_sub_distrib,
          mul_sub]
        ring
      rw [hdiff_emp]
      have _hμ2 : 0 ≤ μ / 2 := by linarith
      nlinarith
    have hs_excess : populationRisk P ℓs (A S) - populationRisk P ℓs xStar ≤
        250000 * (L₀ * R / Real.sqrt n) * Real.log (n / δ) := by
      have h1' := (le_abs_self _).trans h1
      have h3' := (le_abs_self _).trans h3
      have _hsum := add_le_add (add_le_add h1' h2) h3'
      have _hpos_rhs : 0 ≤ (L₀ * R / Real.sqrt n) * Real.log (n / δ) :=
        mul_nonneg (div_nonneg hM_pos.le (Real.sqrt_nonneg _)) (by linarith)
      have hconst := eight_mul_fvConst_add_four_le
      nlinarith [hb1_le, hb2_le, hb3_le]
    rw [Set.mem_ofPred_eq]
    have hint_A : Integrable (f (A S)) P := by
      have hmeas_AS : Measurable (f (A S)) := hmeas_A.comp (measurable_const.prodMk measurable_id)
      refine (hint_x₀.norm.add (integrable_const M)).mono' hmeas_AS.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      have htri := abs_add_le (f x₀ z) (f (A S) z - f x₀ z)
      rw [add_sub_cancel] at htri
      linarith [hbdd_A S z]
    have hint_star : Integrable (f xStar) P := by
      refine (hint_x₀.norm.add (integrable_const M)).mono' hmeas_xStar.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      have htri := abs_add_le (f x₀ z) (f xStar z - f x₀ z)
      rw [add_sub_cancel] at htri
      linarith [hbdd_xStar z]
    have heq_risk : populationRisk P f (A S) - populationRisk P f xStar =
        populationRisk P ℓs (A S) - populationRisk P ℓs xStar := by
      rw [populationRisk_sub_baseline hint_A hint_x₀,
        populationRisk_sub_baseline hint_star hint_x₀]
      ring
    rwa [heq_risk]
  exact hgood_prob.trans (measureReal_mono hgood_sub)

end StronglyConvexERM

/-! ### 3. Concrete Non-Vacuity & Hypothesis Sharpness Witnesses -/

section Witnesses

/-- **Nontrivial strongly convex ERM and SAA witness** on `E = ℝ`, `K = Metric.closedBall 0 1`,
and `Z = Bool` with fair Bernoulli law `fairBoolMeasure`: the regularized linear-sign ERM rule
`A S = max (-1) (min 1 (-((2 : ℝ)⁻¹ * ∑ i : Fin 2, rademacherBool (S i)) / μ))` is
non-constant (`A ![true, true] ≠ A ![false, false]`), `4`-uniformly stable, and satisfies all
hypotheses of `saa_excessRisk_le_of_stronglyConvexERM` (`n = 2`, `R = 1`, `L₀ = 1`, `δ = 1 / 2`). -/
theorem exists_nontrivial_stronglyConvexERM_witness :
    ∃ (A : (Fin 2 → Bool) → ℝ) (f : ℝ → Bool → ℝ),
      A ![true, true] ≠ A ![false, false] ∧
      IsUniformlyStable f A 4 ∧
      (∀ (xStar : ℝ), xStar ∈ Metric.closedBall (0 : ℝ) 1 →
        1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 2 ↦ fairBoolMeasure).real
          {S | populationRisk fairBoolMeasure f (A S) -
              populationRisk fairBoolMeasure f xStar ≤
            250000 * (1 * 1 / Real.sqrt 2) * Real.log (2 / (1 / 2 : ℝ))}) := by
  let f : ℝ → Bool → ℝ := fun w z ↦ w * rademacherBool z
  let μ : ℝ := 1 * Real.log 2 / (1 * Real.sqrt 2)
  let A : (Fin 2 → Bool) → ℝ := fun S ↦
    max (-1 : ℝ) (min (1 : ℝ) (-(((2 : ℝ)⁻¹ * ∑ i : Fin 2, rademacherBool (S i)) / μ)))
  have _hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < μ := by positivity
  have hK : Convex ℝ (Metric.closedBall (0 : ℝ) 1) := convex_closedBall 0 1
  have hconv : ∀ z : Bool, ConvexOn ℝ Set.univ (fun x : ℝ ↦ f x z) := fun z ↦ by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [f, smul_eq_mul]; exact le_of_eq (by ring)
  have hlip : ∀ (z : Bool) (x y : ℝ), |f x z - f y z| ≤ 1 * ‖x - y‖ := fun z x y ↦ by
    have hsign : |rademacherBool z| = 1 := by
      cases z <;> simp [rademacherBool_false, rademacherBool_true]
    rw [show f x z - f y z = (x - y) * rademacherBool z by dsimp [f]; ring,
      abs_mul, hsign, mul_one, one_mul, Real.norm_eq_abs]
  have hA_mem : ∀ S, A S ∈ Metric.closedBall (0 : ℝ) 1 := fun S ↦ by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hA_min : ∀ S, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, f (A S) (S i) + (μ / 2) * ‖A S - 0‖ ^ 2 ≤
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, f x (S i) + (μ / 2) * ‖x - 0‖ ^ 2 := by
    intro S x hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx
    let s : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2, rademacherBool (S i)
    let t : ℝ := -s / μ
    have hquad : ∀ u : ℝ, (2 : ℝ)⁻¹ * ∑ i : Fin 2, f u (S i) + (μ / 2) * ‖u - 0‖ ^ 2 =
        (μ / 2) * (u - t) ^ 2 - (μ / 2) * t ^ 2 := fun u ↦ by
      have hsum : (2 : ℝ)⁻¹ * ∑ i : Fin 2, f u (S i) = s * u := by
        dsimp only [f, s]
        rw [← Finset.mul_sum]
        ring
      rw [hsum, sub_zero, Real.norm_eq_abs, sq_abs]
      dsimp only [t]; field_simp [hμ.ne']; ring
    rw [hquad (A S), hquad x]
    have hsq_le : (A S - t) ^ 2 ≤ (x - t) ^ 2 := by
      have hA_eq : A S = max (-1 : ℝ) (min (1 : ℝ) t) := by
        dsimp only [A, t, s]; rw [neg_div]
      rw [hA_eq]
      rcases le_total t (-1) with ht1 | ht1
      · have hmin1 : min (1 : ℝ) t = t := min_eq_right (by linarith)
        have hmax1 : max (-1 : ℝ) t = -1 := max_eq_left ht1
        rw [hmin1, hmax1]
        nlinarith [hx.1]
      · rcases le_total 1 t with ht2 | ht2
        · have hmin1 : min (1 : ℝ) t = 1 := min_eq_left ht2
          have hmax1 : max (-1 : ℝ) (1 : ℝ) = 1 := by norm_num
          rw [hmin1, hmax1]
          nlinarith [hx.2]
        · have hmin1 : min (1 : ℝ) t = t := min_eq_right ht2
          have hmax1 : max (-1 : ℝ) t = t := max_eq_right ht1
          rw [hmin1, hmax1, sub_self, zero_pow two_ne_zero]
          exact sq_nonneg _
    have _hμ2 : 0 ≤ μ / 2 := by linarith
    nlinarith
  have hstab := stronglyConvexERM_isUniformlyStable hK hμ (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 1 ≤ 2) hconv hlip hA_mem hA_min
  have hγ_le : 2 * (1 : ℝ) ^ 2 / (μ * 2) ≤ 4 := by
    have hlog_ge : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_sc
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hμ_ge : 1 / 4 ≤ μ := by
      dsimp only [μ]
      rw [one_mul, one_mul, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hne : A ![true, true] ≠ A ![false, false] := by
    have hpos : 0 < 1 / μ := one_div_pos.mpr hμ
    have h1 : A ![true, true] = max (-1 : ℝ) (-(1 / μ)) := by
      dsimp only [A]
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        rademacherBool_true]
      rw [show -((2 : ℝ)⁻¹ * (1 + 1) / μ) = -(1 / μ) by ring, min_eq_right (by linarith)]
    have h2 : A ![false, false] = min (1 : ℝ) (1 / μ) := by
      dsimp only [A]
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        rademacherBool_false]
      rw [show -((2 : ℝ)⁻¹ * (-1 + -1) / μ) = 1 / μ by ring,
        max_eq_right (le_min (by norm_num : (-1 : ℝ) ≤ 1) (by linarith : (-1 : ℝ) ≤ 1 / μ))]
    have hA1 : A ![true, true] < 0 := by rw [h1]; exact max_lt (by norm_num) (by linarith)
    have hA2 : 0 < A ![false, false] := by rw [h2]; exact lt_min one_pos hpos
    linarith
  have hmeas_A : Measurable (fun p : (Fin 2 → Bool) × Bool ↦ f (A p.1) p.2) :=
    Measurable.of_discrete
  refine ⟨A, f, hne, hstab.mono hγ_le, fun xStar hxStar ↦ ?_⟩
  have hsaa := saa_excessRisk_le_of_stronglyConvexERM (P := fairBoolMeasure)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : 2 ≤ 2) hconv hlip hA_mem hA_min hxStar
    hmeas_A Measurable.of_discrete Measurable.of_discrete Integrable.of_finite
  simpa only [Nat.cast_ofNat] using hsaa

/-- **Failure of uniform stability without strong convexity (`μ = 0`)**: on `E = ℝ`,
`K = Metric.closedBall 0 1`, `Z = Bool`, `n = 1`, the convex `1`-Lipschitz loss
`f w z = w * rademacherBool z` admits a minimizer `A S = if S 0 then -1 else 1` on `K`
that fails `IsUniformlyStable f A γ` for every `γ < 2`. -/
theorem exists_not_isUniformlyStable_unregularized_witness :
    ∃ (A : (Fin 1 → Bool) → ℝ) (f : ℝ → Bool → ℝ),
      (∀ z : Bool, ConvexOn ℝ Set.univ (fun x ↦ f x z)) ∧
      (∀ z x y, |f x z - f y z| ≤ 1 * ‖x - y‖) ∧
      (∀ S, A S ∈ Metric.closedBall (0 : ℝ) 1) ∧
      (∀ S, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, f (A S) (S i) ≤
          (1 : ℝ)⁻¹ * ∑ i : Fin 1, f x (S i)) ∧
      (∀ γ < (2 : ℝ), ¬ IsUniformlyStable f A γ) := by
  let f : ℝ → Bool → ℝ := fun w z ↦ w * rademacherBool z
  let A : (Fin 1 → Bool) → ℝ := fun S ↦ if S 0 then -1 else 1
  refine ⟨A, f, fun z ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by
      simp only [f, smul_eq_mul]; ring)⟩,
    fun z x y ↦ ?_, fun S ↦ ?_, fun S x hx ↦ ?_, fun γ hγ hstab ↦ ?_⟩
  · have hs : |rademacherBool z| = 1 := by
      cases z <;> simp [rademacherBool_false, rademacherBool_true]
    rw [show f x z - f y z = (x - y) * rademacherBool z by dsimp [f]; ring,
      abs_mul, hs, mul_one, one_mul, Real.norm_eq_abs]
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    cases h0 : S 0 <;> simp [A, h0]
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx
    simp only [inv_one, one_mul, Fin.sum_univ_one, Fin.isValue, f, A]
    cases h0 : S 0 <;> simp [rademacherBool_false, rademacherBool_true] <;> linarith [hx.1, hx.2]
  · have hstep := hstab.abs_sub_update_le 0 (fun _ ↦ true) false true
    have hupd : Function.update (fun _ : Fin 1 ↦ true) 0 false = fun _ ↦ false := by
      ext i; fin_cases i; simp
    rw [hupd] at hstep
    simp [A, f, rademacherBool_true] at hstep
    norm_num at hstep
    linarith

end Witnesses

end ProbabilityTheory
