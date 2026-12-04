/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Martingale.VonBahrEsseen

/-!
# Hilbert-Space Von Bahr–Esseen $L^p$ Inequality ($1 < p \le 2$)

Extends the von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$, constant $2^{2 - p}$) under standard
Lean axioms to real inner product and Hilbert spaces (martingale differences, weighted noise,
independent sums, and non-vacuity/sharpness witnesses).

## Main results

* `InnerProductSpace.norm_add_rpow_le_of_one_lt_le_two`: elementary inner-product
  von Bahr–Esseen inequality for $1 < p \le 2$.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_hilbert`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_hilbert`:
  conditional and unconditional $L^p$ bounds for Hilbert-space martingale-difference sums.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_weightedNoiseSum_rpow_le`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_hilbert`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_deterministic_weightedNoiseSum_rpow_le`:
  conditional, adapted-weight, and deterministic-weight bounds for `weightedNoiseSum`.
* `ProbabilityTheory.iIndepFun.integral_norm_sum_rpow_le_hilbert`: finite-sum specialization for
  mutually independent centered random vectors in a separable Hilbert space.
* `InnerProductSpace.exists_euclideanSpace_norm_add_rpow_fails_of_two_lt`,
  `MeasureTheory.exists_nontrivial_hilbert_vonBahrEsseen_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_hilbert_vonBahrEsseen_fails_bool`,
  `MeasureTheory.exists_orthogonal_collinear_hilbert_vonBahrEsseen_bool`,
  `ProbabilityTheory.exists_iIndepFun_hilbert_vonBahrEsseen_witness_and_counterexample`:
  non-vacuity and sharpness witnesses on `Bool` and `Fin 2 → Bool` into
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Bengt von Bahr and Carl-Gustav Esseen, "Inequalities for the $r$th absolute moment of a sum of
  random variables, $1 \le r \le 2$", *Annals of Mathematical Statistics* **36** (1965), no. 1,
  299–303, DOI: `10.1214/aoms/1177700291`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

private lemma sq_rpow_half {a p : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha, mul_div_cancel₀ _ two_ne_zero]

namespace InnerProductSpace

private lemma rpow_le_one_add_mul_sub_one {s α : ℝ} (hs : 0 ≤ s) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : s ^ α ≤ 1 + α * (s - 1) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα; · simp
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hs α) zero_le_one
    ((Real.holderConjugate_iff (q := (1 - α)⁻¹)).mpr ⟨(one_lt_inv₀ hα₀).mpr hα, by simp⟩)
  rw [mul_one, ← Real.rpow_mul hs, mul_inv_cancel₀ hα₀.ne', Real.rpow_one, Real.one_rpow,
    div_inv_eq_mul, div_inv_eq_mul] at hy; linarith

private lemma unit_inner_rpow_le {p c r : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hr : 0 ≤ r)
    (hc : |c| ≤ r) :
    (1 + 2 * c + r ^ 2) ^ (p / 2) ≤ 1 + p * c + (2 : ℝ) ^ (2 - p) * r ^ p := by
  have hs_nn : 0 ≤ 1 + 2 * c + r ^ 2 := by nlinarith [sq_nonneg (1 - r), (abs_le.mp hc).1]
  rcases le_or_gt r 2 with hr₂ | hr₂
  · have hc1 := rpow_le_one_add_mul_sub_one hs_nn (by linarith : (0 : ℝ) < p / 2) (by linarith)
    rw [show 1 + p / 2 * (1 + 2 * c + r ^ 2 - 1) = 1 + p * c + p / 2 * r ^ 2 by ring] at hc1
    have h2 : p / 2 * r ^ 2 ≤ (2 : ℝ) ^ (2 - p) * r ^ p := by
      rw [show r ^ 2 = r ^ (2 - p) * r ^ p by rw [← Real.rpow_add' hr (by linarith)]; simp]
      exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hr₂ (by linarith)) (by positivity))
    linarith
  · have hr1 : 0 < r - 1 := sub_pos.mpr (by linarith); have ha := sq_pos_of_pos hr1
    have hm := mul_le_mul_of_nonneg_left (rpow_le_one_add_mul_sub_one (div_nonneg hs_nn ha.le)
      (by linarith : (0 : ℝ) < p / 2) (by linarith)) (Real.rpow_pos_of_pos ha (p / 2)).le
    rw [← Real.mul_rpow ha.le (div_nonneg hs_nn ha.le), mul_div_cancel₀ _ ha.ne', div_sub_one
      ha.ne', show 1 + 2 * c + r ^ 2 - (r - 1) ^ 2 = 2 * (c + r) by ring, mul_add, mul_one,
      sq_rpow_half hr1.le, show (r - 1) ^ p * (p / 2 * (2 * (c + r) / (r - 1) ^ 2)) = p *
        (r - 1) ^ (p - 2) * (c + r) by rw [Real.rpow_sub hr1, Real.rpow_two]; field_simp] at hm
    have hsc := Real.abs_add_rpow_le_of_one_lt_le_two 1 (-r) hp₁ hp₂
    simp only [show |1 + (-r)| = r - 1 by rw [abs_of_neg (by linarith)]; ring, abs_neg,
      abs_of_pos (by linarith : 0 < r), abs_one, Real.one_rpow, Real.sign_one, mul_one] at hsc
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ r - 1) (by linarith :
      p - 2 ≤ 0), mul_nonneg (by linarith : 0 ≤ p) (by linarith [(abs_le.mp hc).1] : 0 ≤ c + r)]

/-- Elementary inner-product von Bahr–Esseen inequality for exponents `1 < p ≤ 2`:
`‖x + y‖ ^ p ≤ ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ + 2 ^ (2 - p) * ‖y‖ ^ p`. -/
theorem norm_add_rpow_le_of_one_lt_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    ‖x + y‖ ^ p ≤
      ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [Real.zero_rpow (by linarith : p ≠ 0)] using le_mul_of_one_le_left
      (Real.rpow_nonneg (norm_nonneg y) p) (Real.one_le_rpow one_le_two (by linarith))
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hxp_pos : 0 < ‖x‖ ^ p := by positivity
  let r := ‖y‖ / ‖x‖; let c := ⟪x, y⟫_ℝ / ‖x‖ ^ 2
  have hc_le : |c| ≤ r := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
    exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm x y) (sq_nonneg _)).trans_eq
      (by dsimp only [r]; field_simp [hx_pos.ne'])
  have hm := mul_le_mul_of_nonneg_left (unit_inner_rpow_le hp₁ hp₂ (by positivity) hc_le)
    hxp_pos.le
  rwa [mul_add, mul_add, mul_one, show ‖x‖ ^ p * (1 + 2 * c + r ^ 2) ^ (p / 2) = ‖x + y‖ ^ p by
      rw [← sq_rpow_half hx_pos.le, ← Real.mul_rpow (sq_nonneg _)
          (by nlinarith [sq_nonneg (1 - r), (abs_le.mp hc_le).1]),
        show ‖x‖ ^ 2 * (1 + 2 * c + r ^ 2) = ‖x + y‖ ^ 2 by
          rw [norm_add_sq_real]; dsimp [c, r]; field_simp, sq_rpow_half (norm_nonneg _)],
    show ‖x‖ ^ p * (p * c) = p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ by
      rw [Real.rpow_sub hx_pos, Real.rpow_two]; dsimp [c]; field_simp,
    show ‖x‖ ^ p * ((2 : ℝ) ^ (2 - p) * r ^ p) = (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p by
      dsimp [r]; rw [Real.div_rpow (norm_nonneg y) hx_pos.le]; field_simp [hxp_pos.ne']] at hm

end InnerProductSpace

namespace MeasureTheory

section Helpers
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

private def rpowGrad [InnerProductSpace ℝ E] (p : ℝ) (x : E) : E := (p * ‖x‖ ^ (p - 2)) • x

private lemma norm_rpowGrad [InnerProductSpace ℝ E] {p : ℝ} (hp₁ : 1 < p) (x : E) :
    ‖rpowGrad p x‖ = p * ‖x‖ ^ (p - 1) := by
  rw [rpowGrad, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  rw [mul_assoc, ← Real.rpow_add_one (norm_pos_iff.mpr hx).ne', show p - 2 + 1 = p - 1 by ring]

private lemma cont_rpowGrad [InnerProductSpace ℝ E] {p : ℝ} (hp₁ : 1 < p) :
    Continuous (rpowGrad (E := E) p) := continuous_iff_continuousAt.mpr fun x ↦ by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, show rpowGrad (E := E) p 0 = 0 by simp [rpowGrad],
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_rpowGrad hp₁]
    have ht : ContinuousAt (fun x : E ↦ p * ‖x‖ ^ (p - 1)) 0 :=
      continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inr (by linarith)))
    simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using ht.tendsto
  · exact (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hx)))).smul continuousAt_id

private lemma int_add_rpow {f g : Ω → E} {p : ℝ} (hp₁ : 1 < p)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ p) μ)
    (hsm : AEStronglyMeasurable (fun ω ↦ f ω + g ω) μ) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ p) μ :=
  ((hf.add hg).const_mul ((2 : ℝ) ^ (p - 1))).mono'
    ((continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable hsm)
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by linarith)).trans <| by
        simpa using NNReal.coe_le_coe.mpr
          (NNReal.rpow_add_le_mul_rpow_add_rpow ‖f ω‖₊ ‖g ω‖₊ hp₁.le))

private lemma int_rpow_le [IsFiniteMeasure μ] {f : Ω → E} {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hf_sm : AEStronglyMeasurable f μ) (hf_p : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ q) μ :=
  ((integrable_const (1 : ℝ)).add hf_p).mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hq
    ).comp_aestronglyMeasurable hf_sm) (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt ‖f ω‖ 1 with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg _) h hq) (by positivity)
    · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le h.le hqp))

private lemma int_inner_rpowGrad [InnerProductSpace ℝ E] {S Y : Ω → E} {p : ℝ} (hp₁ : 1 < p)
    (hS_sm : AEStronglyMeasurable S μ) (hY_sm : AEStronglyMeasurable Y μ)
    (hS_p : Integrable (fun ω ↦ ‖S ω‖ ^ p) μ) (hY_p : Integrable (fun ω ↦ ‖Y ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ⟪rpowGrad p (S ω), Y ω⟫_ℝ) μ := by
  refine ((hS_p.const_mul (p - 1)).add hY_p).mono' ((continuous_inner (𝕜 := ℝ)
    ).comp_aestronglyMeasurable₂ ((cont_rpowGrad hp₁).comp_aestronglyMeasurable hS_sm) hY_sm)
    (.of_forall fun ω ↦ ?_)
  have hm := mul_le_mul_of_nonneg_left (Real.young_inequality_of_nonneg (Real.rpow_nonneg
    (norm_nonneg (S ω)) (p - 1)) (norm_nonneg (Y ω)) (Real.HolderConjugate.conjExponent
      hp₁).symm) (by linarith : 0 ≤ p)
  simp only [Real.conjExponent, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _
    (by linarith : p - 1 ≠ 0), mul_add, ← mul_assoc, ← norm_rpowGrad hp₁] at hm
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans (hm.trans_eq ?_)
  dsimp only [Pi.add_apply]
  field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]

private lemma sm_martingaleSum [NormedSpace ℝ E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hX : IsMartingaleDifference X ℱ μ) (T : ℕ) : StronglyMeasurable[ℱ T] (martingaleSum X T) :=
  (show martingaleSum X T = ∑ k ∈ range T, X k by ext; simp [martingaleSum_def]) ▸
    stronglyMeasurable_sum _ fun k hk ↦ (hX.stronglyMeasurable_succ k).mono
      (ℱ.mono (Nat.succ_le_of_lt (mem_range.mp hk)))

private lemma int_norm_martingaleSum [NormedSpace ℝ E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖martingaleSum X T ω‖ ^ p) μ := by
  induction T with
  | zero => simp [martingaleSum_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih => exact (.congr (int_add_rpow hp₁ (ih fun j h ↦ hint j (Nat.lt_succ_of_lt h))
      (hint k k.lt_succ_self) (((sm_martingaleSum hX k).mono (ℱ.le k)).add
        ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1)))).aestronglyMeasurable)
      (.of_forall fun _ ↦ by dsimp only; rw [martingaleSum_succ]))

private lemma ce_martingaleSum_succ_le [InnerProductSpace ℝ E] [CompleteSpace E] {X : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (k : ℕ)
    (hint : ∀ j < k + 1, Integrable (fun ω ↦ ‖X j ω‖ ^ p) μ) :
    μ[fun ω ↦ ‖martingaleSum X (k + 1) ω‖ ^ p | ℱ k] ≤ᵐ[μ]
      μ[fun ω ↦ ‖martingaleSum X k ω‖ ^ p | ℱ k] +
        (2 : ℝ) ^ (2 - p) • μ[fun ω ↦ ‖X k ω‖ ^ p | ℱ k] := by
  have hS_sm := sm_martingaleSum hX k
  have hXk_int := hint k k.lt_succ_self
  have hS_int := int_norm_martingaleSum hX hp₁ fun j h ↦ hint j (Nat.lt_succ_of_lt h)
  have hcross := int_inner_rpowGrad hp₁ (hS_sm.mono (ℱ.le k)).aestronglyMeasurable
    ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable hS_int hXk_int
  have hce0 : μ[fun ω ↦ ⟪rpowGrad p (martingaleSum X k ω), X k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) ((cont_rpowGrad
      hp₁).comp_stronglyMeasurable hS_sm) hcross (hX.integrable k), hX.condExp_ae_eq_zero k]
      with ω hp hz
    exact show μ[fun ω' ↦ ((innerSL ℝ) _) (X k ω') | ℱ k] ω = 0 from by rw [hp, hz]; simp
  filter_upwards [condExp_mono (m := ℱ k) (int_norm_martingaleSum hX hp₁ hint)
      ((hS_int.add hcross).add (hXk_int.smul ((2 : ℝ) ^ (2 - p)))) (ae_of_all _ fun _ ↦ by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, martingaleSum_succ, rpowGrad,
          real_inner_smul_left] using InnerProductSpace.norm_add_rpow_le_of_one_lt_le_two _ _
            hp₁ hp₂), condExp_add (hS_int.add hcross) (hXk_int.smul ((2 : ℝ) ^ (2 - p))) (ℱ k),
    condExp_add hS_int hcross (ℱ k),
    condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - p)) (fun ω ↦ ‖X k ω‖ ^ p) (ℱ k), hce0]
    with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at *
  linarith

private lemma msum_ite_eq [NormedSpace ℝ E] (w : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (T : ℕ) :
    martingaleSum (fun k ω ↦ (if k < T then w k ω else 0) • X k ω) T = weightedNoiseSum w X T :=
  funext fun ω ↦ by
    simp only [martingaleSum_def, weightedNoiseSum_def]
    exact sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]

private lemma md_ite_smul [InnerProductSpace ℝ E] [CompleteSpace E] {X : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ) {w : ℕ → Ω → ℝ}
    (hw : StronglyAdapted ℱ w) (T : ℕ) (hint1 : ∀ k < T, Integrable (fun ω ↦ w k ω • X k ω) μ) :
    IsMartingaleDifference (fun k ω ↦ (if k < T then w k ω else 0) • X k ω) ℱ μ :=
  hX.smul_adapted (fun k ↦ by split_ifs <;> first | exact hw k | exact stronglyMeasurable_const)
    (fun k ↦ by split_ifs with hk <;> first | exact hint1 k hk | simp)

end Helpers

/-- Conditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for Hilbert-space
martingale-difference sequences given $m_0 \le \mathcal{F}_0$. -/
theorem IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖martingaleSum X T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖X k ω'‖ ^ p | m₀] ω := by
  induction T with
  | zero => simp [martingaleSum_zero, Real.zero_rpow (by linarith : p ≠ 0)]; rfl
  | succ k ih =>
    let fX : Ω → ℝ := fun ω ↦ ‖X k ω‖ ^ p; let fS : Ω → ℝ := fun ω ↦ ‖martingaleSum X k ω‖ ^ p
    have hce (f : Ω → ℝ) := condExp_condExp_of_le (E := ℝ) (μ := μ) (f := f)
      (hm₀.trans (ℱ.mono k.zero_le)) (ℱ.le k)
    filter_upwards [ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj), condExp_mono integrable_condExp
        (integrable_condExp.add (integrable_condExp.smul ((2 : ℝ) ^ (2 - p))))
        (ce_martingaleSum_succ_le hX hp₁ hp₂ k hint) (m := m₀),
      hce _, hce fS, hce fX, condExp_add (integrable_condExp (m := ℱ k) (μ := μ) (f := fS))
        ((integrable_condExp (m := ℱ k) (μ := μ) (f := fX)).smul ((2 : ℝ) ^ (2 - p))) m₀,
      condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - p)) (μ[fX | ℱ k]) m₀] with ω hih h1 h2 h3 h4 h5 h6
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hih h1 h2 h3 h4 h5 h6 ⊢
    rw [h2, h5, h3, h6, h4] at h1; rw [sum_range_succ, mul_add]; linarith

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for Hilbert-space
martingale-difference sequences. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ := by
  induction T with
  | zero => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have hl := integral_mono_ae integrable_condExp (integrable_condExp.add
      (integrable_condExp.smul _)) (ce_martingaleSum_succ_le hX hp₁ hp₂ k hint)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, integral_condExp (ℱ.le k)] at hl
    rw [integral_add integrable_condExp (integrable_condExp.const_mul _), integral_const_mul,
      integral_condExp (ℱ.le k), integral_condExp (ℱ.le k)] at hl
    rw [sum_range_succ, mul_add]; linarith [ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)]

/-- Conditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for `weightedNoiseSum w X T`
with strongly adapted weights `w`. -/
theorem IsMartingaleDifference.condExp_norm_weightedNoiseSum_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • X k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖weightedNoiseSum w X T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) *
        ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖w k ω' • X k ω'‖ ^ p | m₀] ω := by
  have hint1 : ∀ k < T, Integrable (fun ω ↦ w k ω • X k ω) μ := fun k hk ↦ by
    have hsm := (((hw k).mono (ℱ.le k)).smul ((hX.stronglyMeasurable_succ k).mono
      (ℱ.le (k + 1)))).aestronglyMeasurable (μ := μ)
    exact (int_rpow_le zero_le_one hp₁.le hsm (hint k hk)).mono' hsm (.of_forall fun _ ↦ by simp)
  have hb := (md_ite_smul hX hw T hint1).condExp_norm_martingaleSum_rpow_le_hilbert hp₁ hp₂
    (fun k hk ↦ (hint k hk).congr (.of_forall fun _ ↦ by simp [hk])) hm₀
  have hc : ∀ k ∈ range T, μ[fun ω ↦ ‖(if k < T then w k ω else 0) • X k ω‖ ^ p | m₀] =ᵐ[μ]
      μ[fun ω ↦ ‖w k ω • X k ω‖ ^ p | m₀] := fun k hk ↦
    condExp_congr_ae (.of_forall fun _ ↦ by simp [mem_range.mp hk])
  rw [msum_ite_eq] at hb; filter_upwards [hb, (ae_ball_iff (countable_toSet _)).mpr hc]
    with ω hω hceq; exact hω.trans_eq (congrArg _ (sum_congr rfl hceq))

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for `weightedNoiseSum w X T`
with strongly adapted weights `w`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • X k ω‖ ^ p) μ)
    (hint1 : ∀ k < T, Integrable (fun ω ↦ w k ω • X k ω) μ) :
    ∫ ω, ‖weightedNoiseSum w X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖w k ω • X k ω‖ ^ p ∂μ := by
  have hb := (md_ite_smul hX hw T hint1).integral_norm_martingaleSum_rpow_le_hilbert hp₁ hp₂
    fun k hk ↦ (hint k hk).congr (.of_forall fun _ ↦ by simp [hk])
  rw [msum_ite_eq] at hb; exact hb.trans_eq (congrArg _ (sum_congr rfl fun k hk ↦
    integral_congr_ae (.of_forall fun _ ↦ by simp [mem_range.mp hk])))

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for `weightedNoiseSum` with
deterministic weights `w : ℕ → ℝ`. -/
theorem IsMartingaleDifference.integral_norm_deterministic_weightedNoiseSum_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (w : ℕ → ℝ) (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum (fun k _ ↦ w k) X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖X k ω‖ ^ p ∂μ := by
  have hnq (k ω) : ‖w k • X k ω‖ ^ p = |w k| ^ p * ‖X k ω‖ ^ p := by
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hb := (hX.smul_deterministic w).integral_norm_martingaleSum_rpow_le_hilbert hp₁ hp₂
    fun k hk ↦ by
      simp_rw [hnq]; exact (hint k hk).const_mul _
  simpa only [show martingaleSum (fun k ω' ↦ w k • X k ω') T = weightedNoiseSum (fun k _ ↦ w k)
    X T from funext fun _ ↦ by simp only [weightedNoiseSum_def, martingaleSum_def],
    hnq, integral_const_mul] using hb

end MeasureTheory

namespace ProbabilityTheory

/-- Von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for finite sums of mutually independent
centered random vectors in a separable Hilbert space. -/
theorem iIndepFun.integral_norm_sum_rpow_le_hilbert {Ω E ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (h_indep : iIndepFun X μ) {s : Finset ι} {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ ‖X i ω‖ ^ p) μ)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂μ ≤ (2 : ℝ) ^ (2 - p) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂μ := by
  let Y : s → Ω → E := fun i ω ↦ X i.1 ω
  have hY_ind : iIndepFun Y μ := h_indep.precomp Subtype.val_injective
  have : IsProbabilityMeasure μ := hY_ind.isProbabilityMeasure; have hp₀ : p ≠ 0 := by linarith
  have hY_meas : ∀ i : s, AEMeasurable (Y i) μ := fun i ↦ h_meas i.1 i.2
  have hsum_bound : ∀ t : Finset s, Integrable (fun ω ↦ ‖∑ i ∈ t, Y i ω‖ ^ p) μ ∧
      ∫ ω, ‖∑ i ∈ t, Y i ω‖ ^ p ∂μ ≤ (2 : ℝ) ^ (2 - p) * ∑ i ∈ t, ∫ ω, ‖Y i ω‖ ^ p ∂μ := by
    intro t; induction t using Finset.cons_induction with
    | empty => simp [Real.zero_rpow hp₀]
    | cons j t hj iht =>
      let S : Ω → E := fun ω ↦ ∑ i ∈ t, Y i ω
      have hS_eq : S = ∑ i ∈ t, Y i := funext fun _ ↦ by simp [S]
      have hY_sm := (hY_meas j).aestronglyMeasurable; have hint_j := h_int j.1 j.2
      have hS_sm := (hS_eq ▸ aemeasurable_sum t fun i _ ↦ hY_meas i).aestronglyMeasurable
      have hSj_int := int_add_rpow hp₁ iht.1 hint_j (hS_sm.add hY_sm)
      have hcross := int_inner_rpowGrad hp₁ hS_sm hY_sm iht.1 hint_j
      have ha : Integrable (fun ω ↦ ‖S ω‖ ^ p + ⟪rpowGrad p (S ω), Y j ω⟫_ℝ) μ := iht.1.add hcross
      have hcross_zero : ∫ ω, ⟪rpowGrad p (S ω), Y j ω⟫_ℝ ∂μ = 0 := by
        have hb := ((hS_eq ▸ hY_ind.indepFun_finsetSum_of_notMem₀ hY_meas hj).comp
          (cont_rpowGrad hp₁).measurable measurable_id).integral_bilin
          (((int_rpow_le (by linarith : 0 ≤ p - 1) (by linarith) hS_sm iht.1).const_mul p).mono'
            ((cont_rpowGrad hp₁).comp_aestronglyMeasurable hS_sm)
            (.of_forall fun ω ↦ by simp [norm_rpowGrad hp₁]))
          ((int_rpow_le zero_le_one hp₁.le hY_sm hint_j).mono' hY_sm (.of_forall fun _ ↦ by simp))
          (innerSL ℝ)
        exact hb.trans (by rw [show ∫ x, (id ∘ Y j) x ∂μ = 0 from h_mean j.1 j.2, map_zero])
      have hm := integral_mono hSj_int (ha.add (hint_j.const_mul _)) fun ω ↦ by
        simpa [Pi.add_apply, rpowGrad, real_inner_smul_left] using
          InnerProductSpace.norm_add_rpow_le_of_one_lt_le_two (S ω) (Y j ω) hp₁ hp₂
      dsimp only [Pi.add_apply] at hm; rw [integral_add ha (hint_j.const_mul _),
        integral_add iht.1 hcross, hcross_zero, add_zero, integral_const_mul] at hm
      have hsum_eq : (fun ω ↦ ‖∑ i ∈ cons j t hj, Y i ω‖ ^ p) = fun ω ↦ ‖S ω + Y j ω‖ ^ p :=
        funext fun ω ↦ by rw [sum_cons, add_comm]
      exact ⟨hsum_eq ▸ hSj_int, by rw [hsum_eq, sum_cons, mul_add]; linarith [iht.2]⟩
  simpa only [Y, show (fun ω ↦ ‖∑ i : s, X i.1 ω‖ ^ p) = fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ p from
    funext fun ω ↦ by rw [sum_coe_sort s (fun i ↦ X i ω)], sum_coe_sort s fun i ↦
      ∫ ω, ‖X i ω‖ ^ p ∂μ] using (hsum_bound univ).2

end ProbabilityTheory

/-! ### Nontrivial non-vacuity and sharpness witnesses -/

private def eVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

private lemma norm_eVec (i : Fin 2) : ‖eVec i‖ = 1 := by simp [eVec]

private lemma inner_eVec : ⟪eVec 0, eVec 1⟫_ℝ = 0 := by simp [eVec, PiLp.inner_apply]

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private def coinMeas : Measure Bool := (2⁻¹ : ℝ≥0∞) • .dirac true + (2⁻¹ : ℝ≥0∞) • .dirac false

private lemma coinProb : IsProbabilityMeasure coinMeas :=
  ⟨by simp [coinMeas, Measure.dirac_apply', ENNReal.inv_two_add_inv_two]⟩

private def coinFil : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ⟨fun k ↦ match k with
    | 0 => ⊥
    | _ + 1 => ⊤,
    fun i j _ ↦ by cases i <;> [exact bot_le; cases j <;> [omega; rfl]], fun _ _ _ ↦ trivial⟩

private def twoFil : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) :=
  ⟨fun k ↦ match k with
    | 0 => ⊥
    | 1 => .comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
    | _ + 2 => inferInstance,
    fun i j h ↦ match i, j, h with
    | 0, _, _ => bot_le
    | 1, 1, _ => le_rfl
    | 1, _ + 2, _ => Measurable.of_discrete.comap_le
    | _ + 2, _ + 2, _ => le_rfl
    | _ + 1, 0, h | _ + 2, 1, h => absurd h (by omega),
    fun k ↦ match k with
    | 0 => bot_le
    | 1 => Measurable.of_discrete.comap_le
    | _ + 2 => le_rfl⟩

private def prodMeas : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ coinMeas)

private lemma prodProb : IsProbabilityMeasure prodMeas :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ coinProb

private lemma intProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin 2 → Bool) → E) : ∫ ω, f ω ∂prodMeas = (1 / 4 : ℝ) •
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  let : IsProbabilityMeasure coinMeas := coinProb
  let : IsProbabilityMeasure prodMeas := prodProb
  have hm (ω : Fin 2 → Bool) : prodMeas.real {ω} = 1 / 4 := by
    simp only [Measure.real_def, prodMeas, Measure.pi_singleton, Fin.prod_univ_two]
    cases ω 0 <;> cases ω 1 <;> norm_num [coinMeas, Measure.dirac_apply', ENNReal.toReal_inv]
  have hu : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by decide
  rw [integral_fintype .of_finite, hu]
  simp [hm, ← smul_sum, add_assoc]

private lemma ceFstZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E) : prodMeas[fun ω : Fin 2 → Bool ↦ sgn (ω 1) • v | twoFil 1] =ᵐ[prodMeas] 0 := by
  let : IsProbabilityMeasure prodMeas := prodProb
  refine (ae_eq_condExp_of_forall_setIntegral_eq (twoFil.le 1) .of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s ⟨A, _, hA⟩ _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp only [Pi.zero_apply, integral_zero]
  symm
  rw [← hA, ← integral_indicator (twoFil.le 1 _ ⟨A, trivial, rfl⟩), intProd]
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;> simp [Set.indicator, ht, hf, sgn]

private def twoProc (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => sgn (ω 0) • v₀
  | 1, ω => sgn (ω 1) • v₁
  | _ + 2, _ => 0

private lemma twoMD (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) :
    IsMartingaleDifference (twoProc v₀ v₁) twoFil prodMeas := by
  let : IsProbabilityMeasure prodMeas := prodProb
  refine isMartingaleDifference_iff.mpr ⟨(fun k ↦ match k with
    | 0 => ((Measurable.of_discrete (α := Bool) (β := ℝ) (f := sgn)).comp
        (comap_measurable (fun ω : Fin 2 → Bool ↦ ω 0))).stronglyMeasurable.smul_const v₀
    | k + 1 => (.of_discrete : StronglyMeasurable (twoProc v₀ v₁ (k + 1)))),
    fun _ ↦ .of_finite, (fun k ↦ match k with
      | 0 => by
        rw [show twoFil 0 = ⊥ from rfl, condExp_bot]
        exact ae_of_all _ fun _ ↦ by rw [intProd]; simp [twoProc, sgn]
      | 1 => ceFstZero v₁
      | m + 2 => by rw [show twoProc v₀ v₁ (m + 2) = 0 by ext; rfl, condExp_zero])⟩

private lemma orthInt (p : ℝ) : ∫ ω, ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 1‖ ^ p ∂prodMeas =
    (2 : ℝ) ^ (p / 2) := by
  let : IsProbabilityMeasure prodMeas := prodProb
  have hsq (ω : Fin 2 → Bool) : ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 1‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_eVec, norm_eVec, real_inner_smul_left,
      real_inner_smul_right, inner_eVec]
    cases ω 0 <;> cases ω 1 <;> norm_num [sgn]
  simp_rw [← sq_rpow_half (norm_nonneg _), hsq]
  simp [probReal_univ]

private lemma collInt {p : ℝ} (hp : 0 < p) : ∫ ω, ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 0‖ ^ p
    ∂prodMeas = (2 : ℝ) ^ (p - 1) := by
  let : IsProbabilityMeasure prodMeas := prodProb
  simp_rw [show ∀ ω : Fin 2 → Bool, ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 0‖ ^ p =
    |sgn (ω 0) + sgn (ω 1)| ^ p from fun ω ↦ by
    rw [← add_smul, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs], intProd, smul_eq_mul]
  norm_num [sgn, hp.ne']
  rw [show (1 / 4 : ℝ) * ((2 : ℝ) ^ p + (2 : ℝ) ^ p) = (2 : ℝ) ^ p *
    (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg_one]; ring, ← Real.rpow_add two_pos]
  ring_nf

private lemma ocSummary {S_orth S_coll T_orth T_coll : ℝ → ℝ}
    (hSo : ∀ p, S_orth p = (2 : ℝ) ^ (p / 2)) (hSc : ∀ p, 0 < p → S_coll p = (2 : ℝ) ^ (p - 1))
    (hTo : ∀ p, T_orth p = 2) (hTc : ∀ p, T_coll p = 2)
    (hlo : ∀ p, 1 < p → p ≤ 2 → S_orth p ≤ (2 : ℝ) ^ (2 - p) * T_orth p)
    (hlc : ∀ p, 1 < p → p ≤ 2 → S_coll p ≤ (2 : ℝ) ^ (2 - p) * T_coll p) :
    (∀ p : ℝ, 1 < p → p ≤ 2 → S_orth p = (2 : ℝ) ^ (p / 2) ∧ S_coll p = (2 : ℝ) ^ (p - 1) ∧
      S_orth p ≤ (2 : ℝ) ^ (2 - p) * T_orth p ∧ S_coll p ≤ (2 : ℝ) ^ (2 - p) * T_coll p) ∧
    (S_orth 2 = (2 : ℝ) ^ ((2 : ℝ) - 2) * T_orth 2) ∧
    (S_coll 2 = (2 : ℝ) ^ ((2 : ℝ) - 2) * T_coll 2) ∧ ∀ p : ℝ, 2 < p →
      (2 : ℝ) ^ (2 - p) * T_orth p < S_orth p ∧ (2 : ℝ) ^ (2 - p) * T_coll p < S_coll p := by
  have hlt {a p : ℝ} (ha : 2 - p + 1 < a) : (2 : ℝ) ^ (2 - p) * 2 < (2 : ℝ) ^ a := by
    rw [← Real.rpow_add_one two_pos.ne']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha
  exact ⟨fun p h₁ h₂ ↦ ⟨hSo p, hSc p (by linarith), hlo p h₁ h₂, hlc p h₁ h₂⟩,
    by rw [hSo 2, hTo 2]; norm_num, by rw [hSc 2 zero_lt_two, hTc 2]; norm_num,
    fun p hp ↦ ⟨by rw [hSo, hTo]; exact hlt (by linarith),
      by rw [hSc _ (by linarith), hTc]; exact hlt (by linarith)⟩⟩

private lemma sumStep (f : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hf : ∀ i, ‖f i‖ = 1) (p : ℝ) :
    ∑ i : Fin 2, ∫ ω : Fin 2 → Bool, ‖sgn (ω i) • f i‖ ^ p ∂prodMeas = 2 := by
  let : IsProbabilityMeasure prodMeas := prodProb
  simp [show ∀ i (ω : Fin 2 → Bool), ‖sgn (ω i) • f i‖ ^ p = 1 from fun i ω ↦ by
    cases ω i <;> simp [sgn, hf i], probReal_univ]

namespace InnerProductSpace

/-- Sharpness witness for `p ≤ 2` in `InnerProductSpace.norm_add_rpow_le_of_one_lt_le_two` in
`EuclideanSpace ℝ (Fin 2)` for every `p > 2`. -/
theorem exists_euclideanSpace_norm_add_rpow_fails_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p < ‖x + y‖ ^ p := by
  obtain ⟨a, b, hab⟩ := Real.exists_scalar_vonBahrEsseen_fails_of_two_lt hp
  refine ⟨a • eVec 0, b • eVec 0, ?_⟩
  have hs : p * (|a| ^ (p - 2) * (a * b)) = p * Real.sign a * |a| ^ (p - 1) * b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one (abs_pos.mpr ha).ne']
    rcases lt_or_gt_of_ne ha with h | h <;>
      [rw [Real.sign_of_neg h, abs_of_neg h]; rw [Real.sign_of_pos h, abs_of_pos h]] <;> ring
  rw [← add_smul]
  simp only [norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, one_pow]
  linarith

end InnerProductSpace

namespace MeasureTheory

/-- Non-vacuity witness on `Bool` into `EuclideanSpace ℝ (Fin 2)` attaining equality at
`p = 2`. -/
theorem exists_nontrivial_hilbert_vonBahrEsseen_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsMartingaleDifference X ℱ μ ∧ X ≠ 0 ∧
      (∀ T ≥ 1, ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ = 1 ∧
        ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ) ∧
      ∀ T ≥ 1,
        ∫ ω, ‖martingaleSum X T ω‖ ^ (2 : ℝ) ∂μ =
          (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ (2 : ℝ) ∂μ := by
  let : IsProbabilityMeasure coinMeas := coinProb
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k b ↦ match k with
    | 0 => sgn b • eVec 0
    | _ + 1 => 0
  have hmd : IsMartingaleDifference X coinFil coinMeas := isMartingaleDifference_iff.mpr
    ⟨fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable, fun _ ↦ .of_finite,
      (fun k ↦ match k with
        | 0 => by
          rw [show coinFil 0 = ⊥ from rfl, condExp_bot]
          exact ae_of_all _ fun _ ↦ by
            rw [integral_fintype .of_finite]
            simp [X, Measure.real_def, coinMeas, Measure.dirac_apply', ENNReal.toReal_inv, sgn]
        | m + 1 => by rw [show X (m + 1) = 0 by ext; rfl, condExp_zero])⟩
  have hn0 (b : Bool) : ‖sgn b • eVec 0‖ = 1 := by cases b <;> simp [sgn, norm_eVec]
  have hs : ∀ T ≥ 1, ∀ p : ℝ, ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂coinMeas = 1 := fun T hT p ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    simp_rw [martingaleSum_def, sum_range_succ']
    simp [X, hn0, probReal_univ, -Bool.univ_eq]
  exact ⟨coinMeas, coinFil, X, inferInstance, coinProb, hmd,
    (fun h0 ↦ by simpa [X, sgn, norm_eVec] using congrArg (fun f ↦ ‖f 0 true‖) h0),
    (fun T hT p hp₁ hp₂ ↦ ⟨hs T hT p, hmd.integral_norm_martingaleSum_rpow_le_hilbert hp₁ hp₂
      fun _ _ ↦ .of_finite⟩), fun T hT ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    rw [hs _ hT 2, sum_range_succ']
    simp [X, hn0, probReal_univ, -Bool.univ_eq]⟩

/-- Sharpness witness on `Bool` into `EuclideanSpace ℝ (Fin 2)` for `IsMartingaleDifference`. -/
theorem exists_not_isMartingaleDifference_hilbert_vonBahrEsseen_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ X ∧
      (∀ (k : ℕ) (p : ℝ), Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) ∧
      ¬ IsMartingaleDifference X ℱ μ ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∃ T : ℕ, (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure coinMeas := coinProb
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ eVec 0
  have hnot : ¬ IsMartingaleDifference X coinFil coinMeas := fun hmd ↦ by
    have h0 := hmd.condExp_ae_eq_zero 0; rw [condExp_const (coinFil.le 0) (eVec 0)] at h0
    simpa only [integral_const, probReal_univ, one_smul, Pi.zero_apply, norm_eVec, norm_zero,
      one_ne_zero] using congrArg norm (integral_congr_ae h0)
  refine ⟨coinMeas, coinFil, X, inferInstance, coinProb, fun _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ .of_finite, hnot, fun p hp₁ _ ↦ ?_⟩
  obtain ⟨T, hT1, hT⟩ := (((tendsto_rpow_atTop (by linarith : 0 < p - 1)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop ((2 : ℝ) ^ (2 - p))) |>.and
    (Filter.eventually_ge_atTop (1 : ℕ))).exists
  have hm := mul_lt_mul_of_pos_right (by simpa using hT1) (Nat.cast_pos.mpr hT)
  rw [← Real.rpow_add_one (Nat.cast_ne_zero.mpr (by omega)), sub_add_cancel] at hm
  exact ⟨T, by simpa only [X, martingaleSum_def, sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul ℝ T (eVec 0), norm_smul, Real.norm_natCast, norm_eVec, Real.one_rpow,
    integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, nsmul_eq_mul] using hm⟩

/-- Non-vacuity and sharpness witness with orthogonal and collinear martingale-difference
steps. -/
theorem exists_orthogonal_collinear_hilbert_vonBahrEsseen_bool :
    ∃ (μ : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (X_orth X_coll : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      IsMartingaleDifference X_orth ℱ μ ∧ IsMartingaleDifference X_coll ℱ μ ∧
      (∀ ω, ⟪X_orth 0 ω, X_orth 1 ω⟫_ℝ = 0) ∧
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ p ∂μ = (2 : ℝ) ^ (p / 2) ∧
        ∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ p ∂μ = (2 : ℝ) ^ (p - 1) ∧
        ∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_orth k ω‖ ^ p ∂μ ∧
        ∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_coll k ω‖ ^ p ∂μ) ∧
      (∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_orth k ω‖ ^ (2 : ℝ) ∂μ) ∧
      (∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_coll k ω‖ ^ (2 : ℝ) ∂μ) ∧
      ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_orth k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ p ∂μ ∧
        (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_coll k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure prodMeas := prodProb
  let X_orth := twoProc (eVec 0) (eVec 1); let X_coll := twoProc (eVec 0) (eVec 0)
  have hmo := twoMD (eVec 0) (eVec 1); have hmc := twoMD (eVec 0) (eVec 0)
  exact ⟨prodMeas, twoFil, X_orth, X_coll, prodProb, hmo, hmc,
    (fun _ ↦ by simp [X_orth, twoProc, real_inner_smul_left, real_inner_smul_right, inner_eVec]),
    ocSummary (fun p ↦ by simpa [martingaleSum_succ, X_orth, twoProc] using orthInt p)
      (fun p hp ↦ by simpa [martingaleSum_succ, X_coll, twoProc] using collInt hp)
      (fun p ↦ by simpa [sum_range_succ, X_orth, twoProc, Fin.sum_univ_two]
                    using sumStep eVec norm_eVec p)
      (fun p ↦ by simpa [sum_range_succ, X_coll, twoProc, Fin.sum_univ_two]
                    using sumStep (fun _ ↦ eVec 0) (fun _ ↦ norm_eVec 0) p)
      (fun _ h₁ h₂ ↦
        hmo.integral_norm_martingaleSum_rpow_le_hilbert h₁ h₂ fun _ _ ↦ .of_finite)
      (fun _ h₁ h₂ ↦
        hmc.integral_norm_martingaleSum_rpow_le_hilbert h₁ h₂ fun _ _ ↦ .of_finite)⟩

end MeasureTheory

namespace ProbabilityTheory

/-- Non-vacuity and sharpness witness on `Fin 2 → Bool` for
`iIndepFun.integral_norm_sum_rpow_le_hilbert`. -/
theorem exists_iIndepFun_hilbert_vonBahrEsseen_witness_and_counterexample :
    ∃ (μ : Measure (Fin 2 → Bool))
      (X_orth X_coll : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ iIndepFun X_orth μ ∧ iIndepFun X_coll μ ∧
      (∀ i, Measurable (X_orth i)) ∧ (∀ i, Measurable (X_coll i)) ∧
      (∀ i, ∫ ω, X_orth i ω ∂μ = 0) ∧ (∀ i, ∫ ω, X_coll i ω ∂μ = 0) ∧
      (∀ ω, ⟪X_orth 0 ω, X_orth 1 ω⟫_ℝ = 0) ∧
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ p ∂μ = (2 : ℝ) ^ (p / 2) ∧
        ∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ p ∂μ = (2 : ℝ) ^ (p - 1) ∧
        ∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_orth i ω‖ ^ p ∂μ ∧
        ∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_coll i ω‖ ^ p ∂μ) ∧
      (∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ i : Fin 2, ∫ ω, ‖X_orth i ω‖ ^ (2 : ℝ) ∂μ) ∧
      (∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ i : Fin 2, ∫ ω, ‖X_coll i ω‖ ^ (2 : ℝ) ∂μ) ∧
      ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_orth i ω‖ ^ p ∂μ <
          ∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ p ∂μ ∧
        (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_coll i ω‖ ^ p ∂μ <
          ∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure coinMeas := coinProb; let : IsProbabilityMeasure prodMeas := prodProb
  let X_orth : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ sgn (ω i) • eVec i
  let X_coll : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ sgn (ω i) • eVec 0
  have hco := iIndepFun_pi (μ := fun _ : Fin 2 ↦ coinMeas) fun _ ↦ aemeasurable_id
  have hmean (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ∫ ω, sgn (ω i) • v ∂prodMeas = 0 := by
    rw [intProd]; fin_cases i <;> simp [sgn]
  have hind_o := hco.comp (fun i b ↦ sgn b • eVec i) fun _ ↦ .of_discrete
  have hind_c := hco.comp (fun _ b ↦ sgn b • eVec 0) fun _ ↦ .of_discrete
  have hm (f : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) i (_ : i ∈ Finset.univ) :
      AEMeasurable (f i) prodMeas := Measurable.of_discrete.aemeasurable
  exact ⟨prodMeas, X_orth, X_coll, prodProb, hind_o, hind_c, (fun _ ↦ .of_discrete),
    (fun _ ↦ .of_discrete), (fun i ↦ hmean (eVec i) i), (fun i ↦ hmean (eVec 0) i),
    (fun _ ↦ by simp [X_orth, real_inner_smul_left, real_inner_smul_right, inner_eVec]),
    ocSummary (fun p ↦ by simpa [X_orth, Fin.sum_univ_two] using orthInt p)
      (fun p hp ↦ by simpa [X_coll, Fin.sum_univ_two] using collInt hp)
      (sumStep eVec norm_eVec) (sumStep (fun _ ↦ eVec 0) (fun _ ↦ norm_eVec 0))
      (fun _ h₁ h₂ ↦ hind_o.integral_norm_sum_rpow_le_hilbert h₁ h₂ (hm _)
        (fun _ _ ↦ .of_finite) fun i _ ↦ hmean _ i)
      (fun _ h₁ h₂ ↦ hind_c.integral_norm_sum_rpow_le_hilbert h₁ h₂ (hm _)
        (fun _ _ ↦ .of_finite) fun i _ ↦ hmean _ i)⟩

end ProbabilityTheory
