module

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Azuma
import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.Martingale.QueueDrift
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Truncated and Masked Supermartingale Azuma–Hoeffding Inequalities

One-sided Azuma–Hoeffding maximal and terminal tail bounds for discrete-time supermartingales and
adapted processes with interval-bounded increments, predictable bad events, and adapted (post-step)
bad events via clamped increments, together with a sharpness counterexample on `Bool`.

## Main declarations

* `MeasureTheory.measureReal_exists_le_sub_ge_le_exp_of_mem_Icc_of_condExp_le` and
  `Supermartingale.measureReal_exists_le_sub_ge_le_exp[_of_mem_Icc]`.
* `MeasureTheory.measureReal_exists_le_sub_ge_le_exp_of_predictable_bad[_Icc]`,
  `MeasureTheory.measureReal_sub_ge_le_exp_of_predictable_bad`, and `Supermartingale.*` variants.
* `MeasureTheory.measureReal_exists_le_sub_ge_le_exp_of_bad_clamped` and `Supermartingale.*`
  clamped / lower-bound variants (`measureReal_exists_le_*`, `measureReal_sub_ge_*`).
* `MeasureTheory.exists_nontrivial_adapted_bad_martingale_violating_naive_azuma`.
-/

public section

open Filter Finset Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Interval-bounded maximal supermartingale Azuma–Hoeffding -/

section IntervalMaximalAzuma
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

private lemma supermartingale_condExp_sub_nonpos {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ P) (i : ℕ) : P[fun ω ↦ X (i + 1) ω - X i ω | ℱ i] ≤ᵐ[P] 0 := by
  have hneg := hX.neg.condExp_sub_nonneg (Nat.le_succ i)
  rw [show (-X) i.succ - (-X) i = -(fun ω ↦ X (i + 1) ω - X i ω) from funext fun ω ↦ by
    simp only [Pi.sub_apply, Pi.neg_apply, Nat.succ_eq_add_one]; ring] at hneg
  filter_upwards [hneg, condExp_neg (fun ω ↦ X (i + 1) ω - X i ω) (ℱ i)] with ω h1 h2
  simp only [Pi.zero_apply, Pi.neg_apply] at h1 h2 ⊢; linarith

private noncomputable def driftExpProcess {Ω : Type*} (M : ℕ → Ω → ℝ) (μ c : ℕ → ℝ) (N : ℕ)
    (r : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (r * (M (min k N) ω - M 0 ω) - r * ∑ j ∈ Finset.range (min k N), μ j -
    (r ^ 2 / 2) * ∑ j ∈ Finset.range (min k N), c j ^ 2)

/-- **Maximal Azuma–Hoeffding inequality for interval-bounded processes with drift**. -/
theorem measureReal_exists_le_sub_ge_le_exp_of_mem_Icc_of_condExp_le
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (N : ℕ) {a b c μ : ℕ → ℝ}
    (hμ : ∀ k < N, 0 ≤ μ k) (hwidth : ∀ k < N, b k - a k ≤ 2 * c k)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Y (k + 1) ω - Y k ω ∈ Set.Icc (a k) (b k))
    (hdrift : ∀ k < N, P[fun ω ↦ Y (k + 1) ω - Y k ω | ℱ k] ≤ᵐ[P] fun _ ↦ μ k)
    {lam : ℝ} (hlam : ∑ k ∈ Finset.range N, μ k ≤ lam) :
    P.real {ω | ∃ k ≤ N, lam ≤ Y k ω - Y 0 ω} ≤ Real.exp (-(lam - ∑ k ∈ Finset.range N, μ k) ^ 2 /
      (2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
  set S : ℝ := ∑ k ∈ Finset.range N, μ k; set V : ℝ := ∑ k ∈ Finset.range N, c k ^ 2
  set δ : ℝ := lam - S
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hlam
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · rw [← hV0, mul_zero, div_zero, Real.exp_zero]; exact measureReal_le_one
  rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
  · rw [← hδ0, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
  let r : ℝ := δ / V; have hr : 0 ≤ r := div_nonneg hδ_pos.le hV_pos.le
  have hE_adp : StronglyAdapted ℱ (driftExpProcess Y μ c N r) := fun k ↦
    Real.continuous_exp.comp_stronglyMeasurable ((((((hY (min k N)).mono (ℱ.mono
      (min_le_left k N))).sub ((hY 0).mono (ℱ.mono (Nat.zero_le k)))).const_mul r).sub
      stronglyMeasurable_const).sub stronglyMeasurable_const)
  have hall_ae : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range N, |Y (j + 1) ω - Y j ω| ≤ max |a j| |b j| :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
      (hbound j (Finset.mem_range.mp hj)).mono fun _ hω ↦ abs_le.mpr
        ⟨by linarith [hω.1, neg_abs_le (a j), le_max_left |a j| |b j|],
         by linarith [hω.2, le_abs_self (b j), le_max_right |a j| |b j|]⟩
  have hint : ∀ k, Integrable (driftExpProcess Y μ c N r k) P := fun k ↦
    Integrable.of_bound ((hE_adp k).mono (ℱ.le k)).aestronglyMeasurable
      (Real.exp (r * ∑ j ∈ Finset.range N, max |a j| |b j|)) (hall_ae.mono fun ω hω ↦ by
        dsimp only [driftExpProcess]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have hdiff : |Y (min k N) ω - Y 0 ω| ≤ ∑ j ∈ Finset.range N, max |a j| |b j| := by
          rw [show Y (min k N) ω - Y 0 ω = ∑ j ∈ Finset.range (min k N), (Y (j + 1) ω - Y j ω)
            by simpa using (Finset.sum_range_sub (fun j ↦ Y j ω) (min k N)).symm]
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦ hω j
            (Finset.range_mono (min_le_right k N) hj)).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (min_le_right k N)) fun _ _ _ ↦ le_max_of_le_left (abs_nonneg _)))
        have h1 : 0 ≤ r * ∑ j ∈ Finset.range (min k N), μ j := mul_nonneg hr
          (Finset.sum_nonneg fun j hj ↦ hμ j ((Finset.mem_range.mp hj).trans_le (min_le_right _ _)))
        have h2 : 0 ≤ (r ^ 2 / 2) * ∑ j ∈ Finset.range (min k N), c j ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff) hr])
  have hE : Supermartingale (driftExpProcess Y μ c N r) ℱ P := by
    refine supermartingale_nat hE_adp hint fun k ↦ ?_
    by_cases hkN : k < N
    · obtain ⟨_, hω₀⟩ := (hbound k hkN).exists; have hab : a k ≤ b k := hω₀.1.trans hω₀.2
      let D : Ω → ℝ := fun ω ↦ Y (k + 1) ω - Y k ω; let W : Ω → ℝ := fun ω ↦
        driftExpProcess Y μ c N r k ω * Real.exp (-r * μ k - (r ^ 2 / 2) * c k ^ 2)
      let G : Ω → ℝ := fun ω ↦ Real.exp (r * D ω)
      have hfact : driftExpProcess Y μ c N r (k + 1) = W * G := funext fun ω ↦ by
        simp only [driftExpProcess, Nat.min_eq_left (Nat.succ_le_of_lt hkN),
          Nat.min_eq_left hkN.le, W, G, D, Pi.mul_apply, Finset.sum_range_succ]
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hD_sm : StronglyMeasurable[ℱ (k + 1)] D :=
        (hY (k + 1)).sub ((hY k).mono (ℱ.mono (Nat.le_succ k)))
      have hG_int : Integrable G P := Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          ((hD_sm.mono (ℱ.le (k + 1))).const_mul r)).aestronglyMeasurable
        (Real.exp (r * max |a k| |b k|)) ((hbound k hkN).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left
            (hω.2.trans ((le_abs_self _).trans (le_max_right |a k| |b k|))) hr)
      filter_upwards [hfact ▸ condExp_mul_of_stronglyMeasurable_left ((hE_adp k).mul_const _)
        (hfact ▸ hint (k + 1)) hG_int, ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc (ℱ.le k) hab
        (Integrable.of_mem_Icc (a k) (b k) (hD_sm.mono (ℱ.le (k + 1))).measurable.aemeasurable
          (hbound k hkN)) (hbound k hkN) r, hdrift k hkN] with ω hp hce hdr
      rw [hp, Pi.mul_apply]
      have : r ^ 2 * (b k - a k) ^ 2 / 8 ≤ (r ^ 2 / 2) * c k ^ 2 := by
        have := pow_le_pow_left₀ (sub_nonneg.mpr hab) (hwidth k hkN) 2; nlinarith [sq_nonneg r]
      have hG_le : P[G | ℱ k] ω ≤ Real.exp (r * μ k + (r ^ 2 / 2) * c k ^ 2) :=
        hce.trans (Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_left (show P[D | ℱ k] ω ≤ μ k from hdr) hr]))
      refine (mul_le_mul_of_nonneg_left hG_le (mul_nonneg (Real.exp_pos _).le
        (Real.exp_pos _).le)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      rw [show -r * μ k - r ^ 2 / 2 * c k ^ 2 + (r * μ k + r ^ 2 / 2 * c k ^ 2) = 0 by ring,
        Real.exp_zero, mul_one]; rfl
    · have hle : N ≤ k := not_lt.mp hkN; rw [show driftExpProcess Y μ c N r (k + 1) =
        driftExpProcess Y μ c N r k from funext fun ω ↦ by simp only [driftExpProcess,
        Nat.min_eq_right (hle.trans (Nat.le_succ k)), Nat.min_eq_right hle],
        condExp_of_stronglyMeasurable (ℱ.le k) (hE_adp k) (hint k)]
  let l : ℝ := Real.exp (r * δ - (r ^ 2 / 2) * V); have hville := hE.measureReal_partialSups_ge_le
    (fun _ ↦ ae_of_all _ fun _ ↦ (Real.exp_pos _).le) N (l := l) (Real.exp_pos _)
  rw [show ∫ ω, driftExpProcess Y μ c N r 0 ω ∂P = 1 by simp [driftExpProcess]] at hville
  refine (measureReal_mono (fun ω ⟨k, hkN, hYk⟩ ↦ le_trans
    (show l ≤ driftExpProcess Y μ c N r k ω from by
      dsimp only [l, driftExpProcess]; refine Real.exp_le_exp.mpr ?_; rw [min_eq_left hkN]
      have h1 := mul_le_mul_of_nonneg_left hYk hr
      have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hkN) fun j hj _ ↦ hμ j (Finset.mem_range.mp hj)) hr
      have h3 : (r ^ 2 / 2) * ∑ j ∈ Finset.range k, c j ^ 2 ≤ (r ^ 2 / 2) * V :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hkN) fun _ _ _ ↦ sq_nonneg _) (by positivity)
      dsimp only [δ]; linarith)
    (by simpa only [Pi.partialSups_apply] using
      le_partialSups_of_le (fun j ↦ driftExpProcess Y μ c N r j ω) hkN) :
    {ω | ∃ k ≤ N, lam ≤ Y k ω - Y 0 ω} ⊆
      {ω | l ≤ partialSups (driftExpProcess Y μ c N r) N ω})).trans (hville.trans_eq ?_)
  dsimp only [l, r]; rw [one_div, ← Real.exp_neg]; congr 1; field_simp [hV_pos.ne']; ring

/-- **Maximal Azuma–Hoeffding inequality for interval-bounded supermartingales**. -/
theorem Supermartingale.measureReal_exists_le_sub_ge_le_exp_of_mem_Icc [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P) (N : ℕ)
    {a b c : ℕ → ℝ} (hwidth : ∀ k < N, b k - a k ≤ 2 * c k)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, X (k + 1) ω - X k ω ∈ Set.Icc (a k) (b k))
    {lam : ℝ} (hlam : 0 ≤ lam) : P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
  simpa using measureReal_exists_le_sub_ge_le_exp_of_mem_Icc_of_condExp_le
    hX.stronglyAdapted N (fun _ _ ↦ le_rfl) hwidth hbound
    (fun k _ ↦ supermartingale_condExp_sub_nonpos hX k) (by simpa using hlam)

/-- **Maximal Azuma–Hoeffding inequality for symmetric bounded-increment supermartingales**. -/
theorem Supermartingale.measureReal_exists_le_sub_ge_le_exp
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P)
    (N : ℕ) {c : ℕ → ℝ} (hbound : ∀ k < N, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ c k)
    {lam : ℝ} (hlam : 0 ≤ lam) : P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) :=
  hX.measureReal_exists_le_sub_ge_le_exp_of_mem_Icc N (fun k _ ↦ by ring_nf; rfl)
    (fun k hk ↦ (hbound k hk).mono fun _ hω ↦ abs_le.mp hω) hlam

end IntervalMaximalAzuma

/-! ### 2. Supermartingale Azuma–Hoeffding with predictable bad events -/

section PredictableBadEvent
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

private def goodPrefix (B : ℕ → Set Ω) (i : ℕ) : Set Ω := ⋂ j ∈ Finset.range (i + 1), (B j)ᶜ

private noncomputable def maskedSuperProcess (X : ℕ → Ω → ℝ) (B : ℕ → Set Ω) (N : ℕ) : ℕ → Ω → ℝ
  | k, ω => ∑ i ∈ Finset.range k, if i < N then (goodPrefix B i).indicator (fun ω' ↦
      X (i + 1) ω' - X i ω') ω else 0

private lemma maskedSuperProcess_eq_sub_of_notMem_iUnion {X : ℕ → Ω → ℝ} {B : ℕ → Set Ω}
    {N k : ℕ} (hk : k ≤ N) {ω : Ω} (hω : ω ∉ ⋃ i < N, B i) :
    maskedSuperProcess X B N k ω - maskedSuperProcess X B N 0 ω = X k ω - X 0 ω := by
  rw [show maskedSuperProcess X B N 0 ω = 0 by simp [maskedSuperProcess], sub_zero]
  induction k with | zero => simp [maskedSuperProcess] | succ n ih =>
    have hnN : n < N := hk
    have hgood : ω ∈ goodPrefix B n := Set.mem_iInter₂.mpr fun j hj hBj ↦ hω (Set.mem_iUnion₂.mpr
      ⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnN, hBj⟩)
    rw [maskedSuperProcess, Finset.sum_range_succ, ← maskedSuperProcess, ih hnN.le]
    simp only [hnN, ↓reduceIte, Set.indicator_of_mem hgood]; ring

private lemma supermartingale_maskedSuperProcess_Icc [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    {B : ℕ → Set Ω} (N : ℕ) (hB : ∀ i < N, MeasurableSet[ℱ i] (B i))
    {a b : ℕ → ℝ} (h0 : ∀ i < N, 0 ∈ Set.Icc (a i) (b i))
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → X (i + 1) ω - X i ω ∈ Set.Icc (a i) (b i))
    (hdrift : ∀ i < N, P[(B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω) | ℱ i] ≤ᵐ[P] 0) :
    Supermartingale (maskedSuperProcess X B N) ℱ P ∧ ∀ i < N, ∀ᵐ ω ∂P,
      maskedSuperProcess X B N (i + 1) ω - maskedSuperProcess X B N i ω ∈ Set.Icc (a i) (b i) := by
  have hsub_eq : ∀ i ω, maskedSuperProcess X B N (i + 1) ω - maskedSuperProcess X B N i ω =
      if i < N then (goodPrefix B i).indicator (fun ω' ↦ X (i + 1) ω' - X i ω') ω else 0 :=
    fun i ω ↦ by simp [maskedSuperProcess, Finset.sum_range_succ]
  have hmG : ∀ i, i < N → MeasurableSet[ℱ i] (goodPrefix B i) := fun i hi ↦
    Finset.measurableSet_biInter _ fun j hj ↦
      ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
        (hB j (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi)).compl
  have hM_adp : StronglyAdapted ℱ (maskedSuperProcess X B N) := fun k ↦ by
    rw [show maskedSuperProcess X B N k = ∑ i ∈ Finset.range k, (if i < N then
        (goodPrefix B i).indicator (fun ω' ↦ X (i + 1) ω' - X i ω') else 0) from funext fun ω ↦ by
      simpa [maskedSuperProcess] using Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    by_cases hiN : i < N
    · simp only [hiN, ↓reduceIte]
      have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact (((hX (i + 1)).mono (ℱ.mono hik)).sub ((hX i).mono (ℱ.mono
        (Nat.le_of_succ_le hik)))).indicator (ℱ.mono (Nat.le_of_succ_le hik) _ (hmG i hiN))
    · simp only [hiN, ↓reduceIte]; exact stronglyMeasurable_zero
  have hM_bdd : ∀ i < N, ∀ᵐ ω ∂P,
      maskedSuperProcess X B N (i + 1) ω - maskedSuperProcess X B N i ω ∈ Set.Icc (a i) (b i) :=
    fun i hi ↦ (hbound i hi).mono fun ω hω ↦ by
      rw [hsub_eq]; simp only [hi, ↓reduceIte]; by_cases hωG : ω ∈ goodPrefix B i
      · rw [Set.indicator_of_mem hωG]
        exact hω (Set.mem_iInter₂.mp hωG i (Finset.mem_range.mpr (Nat.lt_succ_self i)))
      · rw [Set.indicator_of_notMem hωG]; exact h0 i hi
  have hM_int : ∀ k, Integrable (maskedSuperProcess X B N k) P := fun k ↦ by
    rw [show maskedSuperProcess X B N k = ∑ i ∈ Finset.range k,
        (fun ω ↦ maskedSuperProcess X B N (i + 1) ω - maskedSuperProcess X B N i ω) from funext
      fun ω ↦ by simpa [maskedSuperProcess] using
        (Finset.sum_range_sub (fun j ↦ maskedSuperProcess X B N j ω) k).symm]
    refine integrable_finsetSum' _ fun i _ ↦ ?_; by_cases hi : i < N
    · exact Integrable.of_mem_Icc (a i) (b i) ((((hM_adp (i + 1)).sub ((hM_adp i).mono
        (ℱ.mono (Nat.le_succ i)))).mono (ℱ.le (i + 1))).measurable.aemeasurable) (hM_bdd i hi)
    · rw [show (fun ω ↦ maskedSuperProcess X B N (i + 1) ω - maskedSuperProcess X B N i ω) = 0
        from funext fun ω ↦ by rw [hsub_eq]; simp [hi]]; exact integrable_zero _ _ _
  refine ⟨supermartingale_nat hM_adp hM_int fun i ↦ ?_, hM_bdd⟩
  by_cases hi : i < N
  · have hD_eq : (fun ω ↦ maskedSuperProcess X B N (i + 1) ω - maskedSuperProcess X B N i ω) =
        (goodPrefix B i).indicator ((B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω)) := by
      ext ω; rw [hsub_eq]; simp only [hi, ↓reduceIte]
      by_cases hωG : ω ∈ goodPrefix B i
      · rw [Set.indicator_of_mem hωG, Set.indicator_of_mem hωG, Set.indicator_of_mem
          (Set.mem_iInter₂.mp hωG i (Finset.mem_range.mpr (Nat.lt_succ_self i)))]
      · simp [hωG]
    have hBc_int : Integrable ((B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω)) P :=
      Integrable.of_bound ((((hX (i + 1)).sub ((hX i).mono (ℱ.mono (Nat.le_succ i)))).indicator
          (ℱ.mono (Nat.le_succ i) _ (hB i hi).compl)).mono (ℱ.le (i + 1))).aestronglyMeasurable
        (max |a i| |b i|) ((hbound i hi).mono fun ω hω ↦ by
          by_cases hωB : ω ∈ (B i)ᶜ
          · rw [Set.indicator_of_mem hωB, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(hω hωB).1, neg_abs_le (a i), le_max_left |a i| |b i|],
              by linarith [(hω hωB).2, le_abs_self (b i), le_max_right |a i| |b i|]⟩
          · simp [hωB, le_max_of_le_left (abs_nonneg _)])
    filter_upwards [hD_eq ▸ condExp_indicator hBc_int (hmG i hi), hdrift i hi,
      condExp_sub (hM_int (i + 1)) (hM_int i) (ℱ i), (condExp_of_stronglyMeasurable (ℱ.le i)
        (hM_adp i) (hM_int i)).eventuallyEq] with ω hp hd hcs hself
    change P[fun ω' ↦ maskedSuperProcess X B N (i + 1) ω' -
      maskedSuperProcess X B N i ω' | ℱ i] ω = _ at hp
    simp only [Pi.sub_apply] at hcs hself
    linarith [hcs.symm.trans_le (hp ▸ Set.indicator_apply_nonpos fun _ ↦ hd)]
  · rw [show maskedSuperProcess X B N (i + 1) = maskedSuperProcess X B N i from funext fun ω ↦ by
      have h0' := hsub_eq i ω; simp [hi] at h0'; linarith,
      condExp_of_stronglyMeasurable (ℱ.le i) (hM_adp i) (hM_int i)]

private lemma supermartingale_compl_condExp_nonpos
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P)
    {B : ℕ → Set Ω} {N : ℕ} (hB : ∀ i < N, MeasurableSet[ℱ i] (B i)) :
    ∀ i < N, P[(B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω) | ℱ i] ≤ᵐ[P] 0 := fun i hi ↦ by
  filter_upwards [condExp_indicator (show Integrable (fun ω ↦ X (i + 1) ω - X i ω) P from
      (hX.integrable (i + 1)).sub (hX.integrable i)) (hB i hi).compl,
    supermartingale_condExp_sub_nonpos hX i] with ω h1 h2
  change P[(B i)ᶜ.indicator (fun ω' ↦ X (i + 1) ω' - X i ω') | ℱ i] ω ≤ 0
  rw [h1]; exact Set.indicator_apply_nonpos fun _ ↦ h2

/-- **Running-maximum Azuma–Hoeffding with predictable bad events (interval form)**. -/
theorem measureReal_exists_le_sub_ge_le_exp_of_predictable_bad_Icc [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (N : ℕ) {B : ℕ → Set Ω} (hB : ∀ i < N, MeasurableSet[ℱ i] (B i))
    {a b c : ℕ → ℝ} (h0 : ∀ i < N, 0 ∈ Set.Icc (a i) (b i)) (hwidth : ∀ i < N, b i - a i ≤ 2 * c i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → X (i + 1) ω - X i ω ∈ Set.Icc (a i) (b i))
    (hdrift : ∀ i < N, P[(B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω) | ℱ i] ≤ᵐ[P] 0)
    {lam : ℝ} (hlam : 0 ≤ lam) : P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) := by
  obtain ⟨hM, hM_bdd⟩ := supermartingale_maskedSuperProcess_Icc hX N hB h0 hbound hdrift
  refine ((measureReal_mono (fun ω ⟨k, hkN, hXk⟩ ↦ (Classical.em (ω ∈ ⋃ i < N, B i)).elim
    Or.inr (fun hbad ↦ Or.inl ⟨k, hkN,
      by rwa [maskedSuperProcess_eq_sub_of_notMem_iUnion hkN hbad]⟩) :
      {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ⊆ {ω | ∃ k ≤ N, lam ≤ maskedSuperProcess X B N k ω -
        maskedSuperProcess X B N 0 ω} ∪ (⋃ i < N, B i))).trans
    (measureReal_union_le _ _)).trans (add_le_add
      (hM.measureReal_exists_le_sub_ge_le_exp_of_mem_Icc N hwidth hM_bdd hlam) le_rfl)

/-- **Running-maximum supermartingale Azuma–Hoeffding inequality with predictable bad events**. -/
theorem measureReal_exists_le_sub_ge_le_exp_of_predictable_bad [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (N : ℕ) {B : ℕ → Set Ω}
    (hB : ∀ i < N, MeasurableSet[ℱ i] (B i)) {c : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i)
    (hdrift : ∀ i < N, P[(B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω) | ℱ i] ≤ᵐ[P] 0)
    {lam : ℝ} (hlam : 0 ≤ lam) : P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) :=
  measureReal_exists_le_sub_ge_le_exp_of_predictable_bad_Icc hX N hB
    (fun i hi ↦ ⟨by linarith [hc i hi], hc i hi⟩) (fun _ _ ↦ by ring_nf; rfl)
    (fun i hi ↦ (hbound i hi).mono fun _ hω hBc ↦ abs_le.mp (hω hBc)) hdrift hlam

/-- **Terminal Azuma–Hoeffding with predictable bad events**. -/
theorem measureReal_sub_ge_le_exp_of_predictable_bad [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (N : ℕ) {B : ℕ → Set Ω}
    (hB : ∀ i < N, MeasurableSet[ℱ i] (B i)) {c : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i)
    (hdrift : ∀ i < N, P[(B i)ᶜ.indicator (fun ω ↦ X (i + 1) ω - X i ω) | ℱ i] ≤ᵐ[P] 0)
    {lam : ℝ} (hlam : 0 ≤ lam) : P.real {ω | lam ≤ X N ω - X 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ ⟨N, le_rfl, hω⟩)).trans
    (measureReal_exists_le_sub_ge_le_exp_of_predictable_bad hX N hB hc hbound hdrift hlam)

/-- **Running-maximum predictable bad-event Azuma** for a `Supermartingale X ℱ P`. -/
theorem Supermartingale.measureReal_exists_le_sub_ge_le_exp_of_predictable_bad
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P)
    (N : ℕ) {B : ℕ → Set Ω}
    (hB : ∀ i < N, MeasurableSet[ℱ i] (B i)) {c : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤ Real.exp (-lam ^ 2 /
      (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) :=
  _root_.MeasureTheory.measureReal_exists_le_sub_ge_le_exp_of_predictable_bad
    hX.stronglyAdapted N hB hc hbound (supermartingale_compl_condExp_nonpos hX hB) hlam

/-- **Terminal predictable bad-event Azuma** for a `Supermartingale X ℱ P`. -/
theorem Supermartingale.measureReal_sub_ge_le_exp_of_predictable_bad [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P) (N : ℕ) {B : ℕ → Set Ω}
    (hB : ∀ i < N, MeasurableSet[ℱ i] (B i)) {c : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | lam ≤ X N ω - X 0 ω} ≤ Real.exp (-lam ^ 2 /
      (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) :=
  _root_.MeasureTheory.measureReal_sub_ge_le_exp_of_predictable_bad
    hX.stronglyAdapted N hB hc hbound (supermartingale_compl_condExp_nonpos hX hB) hlam

end PredictableBadEvent

/-! ### 3. Adapted (post-step) bad-event Azuma–Hoeffding via clamped increments -/

section AdaptedBadEventClamped
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

private def clampedProcess (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (N : ℕ) : ℕ → Ω → ℝ
  | k, ω => ∑ i ∈ Finset.range k, if i < N then max (-c i) (min (c i) (X (i + 1) ω - X i ω)) else 0

private lemma clamp_mem_Icc {c x : ℝ} (hc : 0 ≤ c) : max (-c) (min c x) ∈ Set.Icc (-c) c :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_sub_le_max_neg {c x : ℝ} (hc : 0 ≤ c) :
    max (-c) (min c x) - x ≤ max (-x) 0 := by
  rcases le_total x (-c) with h | h
  · rw [min_eq_right (h.trans (by linarith)), max_eq_left h]; linarith [le_max_left (-x) 0]
  · rcases le_total x c with h' | h'
    · rw [min_eq_right h', max_eq_right h, sub_self]; exact le_max_right _ _
    · rw [min_eq_left h', max_eq_right (by linarith)]
      exact (sub_nonpos.mpr h').trans (le_max_right _ _)

private lemma clamp_eq_of_abs_le {c x : ℝ} (hx : |x| ≤ c) : max (-c) (min c x) = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩; rw [min_eq_right hhi, max_eq_right hlo]

/-- **Clamped Azuma–Hoeffding with adapted bad events (running-maximum form)**. -/
theorem measureReal_exists_le_sub_ge_le_exp_of_bad_clamped [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (N : ℕ) {B : ℕ → Set Ω} (hB : ∀ i < N, MeasurableSet (B i))
    {c ε : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i) (hε : ∀ i < N, 0 ≤ ε i)
    (hD_int : ∀ i < N, Integrable (fun ω ↦ X (i + 1) ω - X i ω) P)
    (hD_drift : ∀ i < N, P[fun ω ↦ X (i + 1) ω - X i ω | ℱ i] ≤ᵐ[P] 0)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i) (hdown : ∀ i < N,
      P[(B i).indicator (fun ω ↦ max (-(X (i + 1) ω - X i ω)) 0) | ℱ i] ≤ᵐ[P] fun _ ↦ ε i)
    {lam : ℝ} (hlam : ∑ i ∈ Finset.range N, ε i ≤ lam) : P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-(lam - ∑ i ∈ Finset.range N, ε i) ^ 2 / (2 * ∑ i ∈ Finset.range N, c i ^ 2)) +
        P.real (⋃ i < N, B i) := by
  let Y := clampedProcess X c N
  have hY_sub : ∀ i ω, Y (i + 1) ω - Y i ω =
      if i < N then max (-c i) (min (c i) (X (i + 1) ω - X i ω)) else 0 := fun i ω ↦ by
    simp [Y, clampedProcess, Finset.sum_range_succ]
  have hY_adp : StronglyAdapted ℱ Y := fun k ↦ by
    rw [show Y k = ∑ i ∈ Finset.range k, (if i < N then fun ω ↦ max (-c i) (min (c i)
        (X (i + 1) ω - X i ω)) else 0) from funext fun ω ↦ by
      simpa [Y, clampedProcess] using Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    by_cases hiN : i < N
    · simp only [hiN, ↓reduceIte]; let _ : MeasurableSpace Ω := ℱ k
      have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf
        (((hX (i + 1)).mono (ℱ.mono hik)).sub ((hX i).mono (ℱ.mono (Nat.le_of_succ_le hik)))))
    · simp only [hiN, ↓reduceIte]; exact stronglyMeasurable_zero
  have hY_drift : ∀ i < N, P[fun ω ↦ Y (i + 1) ω - Y i ω | ℱ i] ≤ᵐ[P] fun _ ↦ ε i := fun i hi ↦ by
    let D : Ω → ℝ := fun ω ↦ X (i + 1) ω - X i ω
    let Dt : Ω → ℝ := fun ω ↦ max (-c i) (min (c i) (D ω))
    let J : Ω → ℝ := (B i).indicator (fun ω ↦ max (-D ω) 0)
    have hDt_sm : StronglyMeasurable[ℱ (i + 1)] Dt := by
      let _ : MeasurableSpace Ω := ℱ (i + 1)
      exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf
        ((hX (i + 1)).sub ((hX i).mono (ℱ.mono (Nat.le_succ i)))))
    have hDt_int : Integrable Dt P := Integrable.of_bound
      (hDt_sm.mono (ℱ.le (i + 1))).aestronglyMeasurable (c i)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_le]; exact clamp_mem_Icc (hc i hi))
    have hpt : Dt ≤ᵐ[P] D + J := (hbound i hi).mono fun ω hω ↦ by
      rw [Pi.add_apply]; by_cases hωB : ω ∈ B i
      · simp only [J, Set.indicator_of_mem hωB]
        linarith [clamp_sub_le_max_neg (x := D ω) (hc i hi)]
      · dsimp only [Dt, J]
        rw [Set.indicator_of_notMem hωB, add_zero, clamp_eq_of_abs_le (hω hωB)]
    rw [show (fun ω ↦ Y (i + 1) ω - Y i ω) = Dt from funext fun ω ↦ by
      rw [hY_sub]; simp only [hi, ↓reduceIte]; rfl]
    have hJ_int : Integrable J P := ((hD_int i hi).neg.sup (integrable_const 0)).indicator (hB i hi)
    filter_upwards [condExp_mono (m := ℱ i) hDt_int ((hD_int i hi).add hJ_int) hpt,
      condExp_add (hD_int i hi) hJ_int (ℱ i), hD_drift i hi, hdown i hi] with ω hm ha hd hj
    change P[D | ℱ i] ω ≤ 0 at hd; change P[J | ℱ i] ω ≤ ε i at hj
    change P[D + J | ℱ i] ω = P[D | ℱ i] ω + P[J | ℱ i] ω at ha; linarith
  have hY_azuma := measureReal_exists_le_sub_ge_le_exp_of_mem_Icc_of_condExp_le
    hY_adp N (a := fun i ↦ -c i) (b := c) (c := c) hε (fun _ _ ↦ by ring_nf; rfl)
    (fun i hi ↦ ae_of_all _ fun ω ↦ by
      rw [hY_sub]; simp only [hi, ↓reduceIte]; exact clamp_mem_Icc (hc i hi)) hY_drift hlam
  have hY_eq : ∀ {k} (hk : k ≤ N) {ω : Ω},
      (∀ i < N, |X (i + 1) ω - X i ω| ≤ c i) → Y k ω - Y 0 ω = X k ω - X 0 ω := by
    intro k hk ω hω; rw [show Y 0 ω = 0 by simp [Y, clampedProcess], sub_zero]
    induction k with | zero => simp [Y, clampedProcess] | succ n ih =>
      have hnN : n < N := hk
      rw [show Y (n + 1) ω = Y n ω + (Y (n + 1) ω - Y n ω) by ring, hY_sub, ih hnN.le]
      simp only [hnN, ↓reduceIte, clamp_eq_of_abs_le (hω n hnN)]; ring
  refine ((ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (((ae_ball_iff
    (Finset.countable_toSet _)).mpr fun i hi ↦ hbound i (Finset.mem_range.mp hi)).mono
      fun ω hω ⟨k, hkN, hXk⟩ ↦ (Classical.em (ω ∈ ⋃ i < N, B i)).elim Or.inr (fun hbad ↦
        Or.inl ⟨k, hkN, by rwa [hY_eq hkN fun i hi ↦ hω i (Finset.mem_range.mpr hi)
          fun hBi ↦ hbad (Set.mem_iUnion₂.mpr ⟨i, hi, hBi⟩)]⟩) :
    ({ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} : Set Ω) ≤ᵐ[P]
      ({ω | ∃ k ≤ N, lam ≤ Y k ω - Y 0 ω} ∪ (⋃ i < N, B i))))).trans
    (measureReal_union_le _ _)).trans (add_le_add hY_azuma le_rfl)

/-- **Clamped supermartingale Azuma–Hoeffding inequality (running-maximum form)**. -/
theorem Supermartingale.measureReal_exists_le_sub_ge_le_exp_of_bad_clamped [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P) (N : ℕ)
    {B : ℕ → Set Ω} (hB : ∀ i < N, MeasurableSet (B i)) {c ε : ℕ → ℝ}
    (hc : ∀ i < N, 0 ≤ c i) (hε : ∀ i < N, 0 ≤ ε i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i)
    (hdown : ∀ i < N,
      P[(B i).indicator (fun ω ↦ max (-(X (i + 1) ω - X i ω)) 0) | ℱ i] ≤ᵐ[P] fun _ ↦ ε i)
    {lam : ℝ} (hlam : ∑ i ∈ Finset.range N, ε i ≤ lam) :
    P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-(lam - ∑ i ∈ Finset.range N, ε i) ^ 2 / (2 * ∑ i ∈ Finset.range N, c i ^ 2)) +
        P.real (⋃ i < N, B i) :=
  _root_.MeasureTheory.measureReal_exists_le_sub_ge_le_exp_of_bad_clamped hX.stronglyAdapted N hB
    hc hε (fun i _ ↦ (hX.integrable (i + 1)).sub (hX.integrable i))
    (fun i _ ↦ supermartingale_condExp_sub_nonpos hX i) hbound hdown hlam

/-- **Clamped supermartingale Azuma–Hoeffding inequality (terminal form)**. -/
theorem Supermartingale.measureReal_sub_ge_le_exp_of_bad_clamped [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P) (N : ℕ) {B : ℕ → Set Ω}
    (hB : ∀ i < N, MeasurableSet (B i)) {c ε : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i)
    (hε : ∀ i < N, 0 ≤ ε i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i)
    (hdown : ∀ i < N,
      P[(B i).indicator (fun ω ↦ max (-(X (i + 1) ω - X i ω)) 0) | ℱ i] ≤ᵐ[P] fun _ ↦ ε i)
    {lam : ℝ} (hlam : ∑ i ∈ Finset.range N, ε i ≤ lam) : P.real {ω | lam ≤ X N ω - X 0 ω} ≤
      Real.exp (-(lam - ∑ i ∈ Finset.range N, ε i) ^ 2 / (2 * ∑ i ∈ Finset.range N, c i ^ 2)) +
        P.real (⋃ i < N, B i) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ ⟨N, le_rfl, hω⟩)).trans
    (hX.measureReal_exists_le_sub_ge_le_exp_of_bad_clamped N hB hc hε hbound hdown hlam)

private lemma condExp_downward_le_of_lower_bound [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P) {B : ℕ → Set Ω} {N : ℕ}
    (hB : ∀ i < N, MeasurableSet (B i)) {M δ : ℕ → ℝ} (hM : ∀ i < N, 0 ≤ M i)
    (hlower : ∀ i < N, ∀ᵐ ω ∂P, ω ∈ B i → -M i ≤ X (i + 1) ω - X i ω)
    (hprob : ∀ i < N, P[(B i).indicator (fun _ ↦ (1 : ℝ)) | ℱ i] ≤ᵐ[P] fun _ ↦ δ i) :
    ∀ i < N, P[(B i).indicator (fun ω ↦ max (-(X (i + 1) ω - X i ω)) 0) | ℱ i] ≤ᵐ[P]
      fun _ ↦ M i * δ i := fun i hi ↦ by
  let J : Ω → ℝ := (B i).indicator (fun ω ↦ max (-(X (i + 1) ω - X i ω)) 0)
  have hpt : J ≤ᵐ[P] M i • (B i).indicator (fun _ ↦ (1 : ℝ)) := (hlower i hi).mono fun ω hω ↦ by
    by_cases hωB : ω ∈ B i
    · simp only [J, Set.indicator_of_mem hωB, Pi.smul_apply, smul_eq_mul, mul_one]
      exact max_le (by linarith [hω hωB]) (hM i hi)
    · simp [J, hωB]
  filter_upwards [condExp_mono (m := ℱ i) (((hX.integrable (i + 1)).sub (hX.integrable i)).neg.sup
      (integrable_const 0) |>.indicator (hB i hi))
      (((integrable_const (1 : ℝ)).indicator (hB i hi)).smul (M i)) hpt,
    condExp_smul (m := ℱ i) (μ := P) (M i) ((B i).indicator (fun _ ↦ (1 : ℝ))),
    hprob i hi] with ω hm hs hp
  rw [hs, Pi.smul_apply, smul_eq_mul] at hm; exact hm.trans (mul_le_mul_of_nonneg_left hp (hM i hi))

/-- **Running-maximum clamped Azuma under conditional bad-event probability and jump bound**. -/
theorem Supermartingale.measureReal_exists_le_sub_ge_le_exp_of_bad_lower_bound
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P)
    (N : ℕ) {B : ℕ → Set Ω} (hB : ∀ i < N, MeasurableSet (B i)) {c M δ : ℕ → ℝ}
    (hc : ∀ i < N, 0 ≤ c i) (hM : ∀ i < N, 0 ≤ M i) (hδ : ∀ i < N, 0 ≤ δ i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i)
    (hlower : ∀ i < N, ∀ᵐ ω ∂P, ω ∈ B i → -M i ≤ X (i + 1) ω - X i ω)
    (hprob : ∀ i < N, P[(B i).indicator (fun _ ↦ (1 : ℝ)) | ℱ i] ≤ᵐ[P] fun _ ↦ δ i)
    {lam : ℝ} (hlam : ∑ i ∈ Finset.range N, M i * δ i ≤ lam) :
    P.real {ω | ∃ k ≤ N, lam ≤ X k ω - X 0 ω} ≤
      Real.exp (-(lam - ∑ i ∈ Finset.range N, M i * δ i) ^ 2 /
          (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) :=
  hX.measureReal_exists_le_sub_ge_le_exp_of_bad_clamped N hB hc
    (fun i hi ↦ mul_nonneg (hM i hi) (hδ i hi)) hbound
    (condExp_downward_le_of_lower_bound hX hB hM hlower hprob) hlam

/-- **Terminal clamped Azuma under conditional bad-event probability and jump bound**. -/
theorem Supermartingale.measureReal_sub_ge_le_exp_of_bad_lower_bound [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ P) (N : ℕ) {B : ℕ → Set Ω}
    (hB : ∀ i < N, MeasurableSet (B i)) {c M δ : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i)
    (hM : ∀ i < N, 0 ≤ M i) (hδ : ∀ i < N, 0 ≤ δ i)
    (hbound : ∀ i < N, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i)
    (hlower : ∀ i < N, ∀ᵐ ω ∂P, ω ∈ B i → -M i ≤ X (i + 1) ω - X i ω)
    (hprob : ∀ i < N, P[(B i).indicator (fun _ ↦ (1 : ℝ)) | ℱ i] ≤ᵐ[P] fun _ ↦ δ i)
    {lam : ℝ} (hlam : ∑ i ∈ Finset.range N, M i * δ i ≤ lam) : P.real {ω | lam ≤ X N ω - X 0 ω} ≤
      Real.exp (-(lam - ∑ i ∈ Finset.range N, M i * δ i) ^ 2 /
          (2 * ∑ i ∈ Finset.range N, c i ^ 2)) + P.real (⋃ i < N, B i) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ ⟨N, le_rfl, hω⟩)).trans
    (hX.measureReal_exists_le_sub_ge_le_exp_of_bad_lower_bound N hB hc hM hδ hbound hlower hprob
      hlam)

end AdaptedBadEventClamped

/-! ### 4. Sharpness counterexample for non-predictable bad events -/

section Counterexample

private def botTopFiltration {α : Type*} [m : MeasurableSpace α] : Filtration ℕ m where
  seq n := if n = 0 then ⊥ else m
  mono' i j hij := by by_cases hi : i = 0 <;> [subst hi; skip] <;>
    [by_cases hj : j = 0 <;> simp [hj]; simp [hi, show j ≠ 0 by omega]]
  le' n := by by_cases hn : n = 0 <;> simp [hn]

private lemma martingale_twoStep_botTop {α : Type*} [m : MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {P : Measure α} [IsProbabilityMeasure P] {X1 : α → ℝ}
    (h0 : ∫ ω, X1 ω ∂P = 0) :
    Martingale (fun n ω ↦ if n = 0 then (0 : ℝ) else X1 ω) botTopFiltration P := by
  let X : ℕ → α → ℝ := fun n ω ↦ if n = 0 then 0 else X1 ω
  have hadp : StronglyAdapted botTopFiltration X := fun n ↦ by cases n with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable[m] (X (k + 1)); exact (measurable_of_finite _).stronglyMeasurable
  refine martingale_iff.mpr ⟨supermartingale_of_condExp_sub_nonneg_nat hadp (fun _ ↦ .of_finite)
    fun k ↦ by cases k with
      | zero => change (0 : α → ℝ) ≤ᵐ[P] P[X 0 - X 1 | ⊥]; rw [show P[X 0 - X 1 | ⊥] = fun _ ↦
          ∫ ω, (X 0 - X 1) ω ∂P by simp [condExp_bot], show ∫ ω, (X 0 - X 1) ω ∂P = 0 by
          simp [X, integral_neg, h0]]; exact EventuallyLE.rfl
      | succ k => change (0 : α → ℝ) ≤ᵐ[P] P[X (k + 1) - X (k + 1 + 1) | m]; rw [show X (k + 1) -
          X (k + 1 + 1) = 0 from funext fun _ ↦ by simp [X], condExp_zero],
    submartingale_of_condExp_sub_nonneg_nat hadp (fun _ ↦ .of_finite) fun k ↦ by cases k with
      | zero => change (0 : α → ℝ) ≤ᵐ[P] P[X 1 - X 0 | ⊥]; rw [show P[X 1 - X 0 | ⊥] = fun _ ↦
          ∫ ω, (X 1 - X 0) ω ∂P by simp [condExp_bot], show ∫ ω, (X 1 - X 0) ω ∂P = 0 by
          simpa [X] using h0]; exact EventuallyLE.rfl
      | succ k =>
        change (0 : α → ℝ) ≤ᵐ[P] P[X (k + 1 + 1) - X (k + 1) | m]
        rw [show X (k + 1 + 1) - X (k + 1) = 0 from funext fun _ ↦ by simp [X], condExp_zero]⟩

private lemma exp_neg_half_lt_two_thirds : Real.exp (-(1 : ℝ) ^ 2 / (2 * 1)) < 2 / 3 := by
  have he : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [show -(1 : ℝ) ^ 2 / (2 * 1) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)

/-- **Two-atom counterexample on `Bool`** violating the unshifted `Real.exp (-1/2) + P.real B`
bound for an adapted (non-predictable) bad event. -/
theorem exists_nontrivial_adapted_bad_martingale_violating_naive_azuma :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (B : ℕ → Set Bool) (c : ℕ → ℝ),
      IsProbabilityMeasure P ∧ Martingale X ℱ P ∧ X 1 true ≠ X 1 false ∧
      (∀ i < 1, MeasurableSet[ℱ (i + 1)] (B i)) ∧ ¬ MeasurableSet[ℱ 0] (B 0) ∧
      (∀ i < 1, ∀ᵐ ω ∂P, ω ∉ B i → |X (i + 1) ω - X i ω| ≤ c i) ∧
      P.real (⋃ i < 1, B i) = 1 / 100 ∧ Real.exp (-(1 : ℝ) ^ 2 /
          (2 * ∑ i ∈ Finset.range 1, c i ^ 2)) + P.real (⋃ i < 1, B i) <
        P.real {ω | (1 : ℝ) ≤ X 1 ω - X 0 ω} := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨99 / 100, by constructor <;> norm_num⟩
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let X1 : Bool → ℝ := fun b ↦ if b then 1 else -99; let X := fun n b ↦ if n = 0 then 0 else X1 b
  let B : ℕ → Set Bool := fun i ↦ if i = 0 then {false} else ∅; let c : ℕ → ℝ := fun _ ↦ 1
  have hB_real : P.real (⋃ i < 1, B i) = 1 / 100 := by
    rw [show (⋃ i < 1, B i) = {false} by ext b; simp [B]]; dsimp only [P]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]; norm_num
  refine ⟨P, botTopFiltration, X, B, c, inferInstance, martingale_twoStep_botTop (P := P)
    (by dsimp only [P]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [X1]),
    by norm_num [X, X1], fun i _ ↦ (Set.toFinite (B i)).measurableSet, fun hm ↦ by
      change MeasurableSet[⊥] (B 0) at hm
      rcases MeasurableSpace.measurableSet_bot_iff.mp hm with h | h
      · exact (h ▸ (by simp [B] : (false : Bool) ∈ B 0) : (false : Bool) ∈ (∅ : Set Bool))
      · exact absurd (h ▸ trivial : (true : Bool) ∈ B 0) (by simp [B]),
    fun i hi ↦ Nat.lt_one_iff.mp hi ▸ ae_of_all _ fun b hb ↦ by
      cases b
      · exact absurd (by simp [B] : (false : Bool) ∈ B 0) hb
      · norm_num [X, X1, c],
    hB_real, ?_⟩
  rw [hB_real, show P.real {ω | (1 : ℝ) ≤ X 1 ω - X 0 ω} = 99 / 100 by
      rw [show {ω : Bool | (1 : ℝ) ≤ X 1 ω - X 0 ω} = {true} by
        ext b; cases b <;> simp [X, X1]; norm_num]; dsimp only [P]
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton _) (by simp) (by simp)],
    show ∑ i ∈ Finset.range 1, c i ^ 2 = 1 by simp [c]]
  linarith [exp_neg_half_lt_two_thirds]

end Counterexample

end MeasureTheory
