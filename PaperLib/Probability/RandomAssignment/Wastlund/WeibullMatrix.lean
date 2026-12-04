module

public import PaperLib.Probability.RandomAssignment.Wastlund.PartialMatching
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Row-Factored Weibull Matrix Measure and Alternating-Path Reachability

This module sets up the row-factored i.i.d. unit-scale Weibull matrix probability measure
`weibullMatrixMeasure d n` on `Fin n → Fin n → ℝ`, exact rescaled-entry survival probabilities,
transpose invariance, single-row / two-row / single-entry / row-column peeling identities, and the
`O(1 / n)` simple alternating-path reachability bound (`prob_canReach_le`,
`prob_canReach_omitEdge_le`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### Row-factored Weibull matrix measure and peeling identities -/

/-- The i.i.d. unit-scale Weibull row law on `Fin n → ℝ`. -/
noncomputable abbrev weibullRowMeasure (d : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.weibullMeasure d 1)

/-- The row-factored i.i.d. unit-scale Weibull matrix law on `Fin n → Fin n → ℝ`. -/
noncomputable abbrev weibullMatrixMeasure (d : ℝ) (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ weibullRowMeasure d n)

/-- Rescaled edge-weight matrix `W_n(i, j) = n ^ (1 / d) * X(i, j)`. -/
noncomputable def rescaledW (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (n : ℝ) ^ (1 / d) * X i j

lemma isProbabilityMeasure_weibullRowMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IsProbabilityMeasure (weibullRowMeasure d n) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  infer_instance

lemma isProbabilityMeasure_weibullMatrixMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IsProbabilityMeasure (weibullMatrixMeasure d n) := by
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  infer_instance

lemma continuous_rescaledW (d : ℝ) (n : ℕ) :
    Continuous (rescaledW d n) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_const.mul ?_
  exact (continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp (continuous_apply i)

lemma measurable_rescaledW (d : ℝ) (n : ℕ) :
    Measurable (rescaledW d n) :=
  (continuous_rescaledW d n).measurable

@[simp] lemma rescaledW_apply (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) (i j : Fin n) :
    rescaledW d n X i j = (n : ℝ) ^ (1 / d) * X i j := by
  unfold rescaledW; rfl

lemma rescaledW_transpose (d : ℝ) (n : ℕ) (X : Fin n → Fin n → ℝ) :
    (fun i j ↦ rescaledW d n X j i) = rescaledW d n (fun i j ↦ X j i) := by
  unfold rescaledW; rfl

lemma weibullMeasure_singleton_zero (d lam x : ℝ) :
    TauCeti.Probability.weibullMeasure d lam {x} = 0 := by
  rw [TauCeti.Probability.weibullMeasure_def]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

lemma ae_pos_weibullMatrixMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ∀ᵐ X ∂weibullMatrixMeasure d n, ∀ i j : Fin n, 0 < X i j := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  have hrow : ∀ᵐ r ∂weibullRowMeasure d n, 0 < r j :=
    (measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.weibullMeasure d 1) j).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_weibullMeasure d 1)
  exact (measurePreserving_eval (fun _ : Fin n ↦ weibullRowMeasure d n) i).quasiMeasurePreserving.ae
    hrow

lemma ae_nonneg_rescaledW {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ∀ᵐ X ∂weibullMatrixMeasure d n, ∀ i j : Fin n, 0 ≤ rescaledW d n X i j := by
  filter_upwards [ae_pos_weibullMatrixMeasure hd n] with X hX i j
  exact mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _) (hX i j).le

/-- Exact real survival probability of a rescaled `Weibull(d, 1)` variable. -/
lemma weibullMeasure_real_rescaled_ge {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (TauCeti.Probability.weibullMeasure d 1).real {w : ℝ | x ≤ (n : ℝ) ^ (1 / d) * w} =
      exp (- (max x 0) ^ d / (n : ℝ)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_pos : 0 < (n : ℝ) ^ (1 / d) := rpow_pos_of_pos hn_pos _
  rcases le_or_gt x 0 with hx | hx
  · rw [max_eq_right hx, zero_rpow hd.ne', neg_zero, zero_div, exp_zero]
    have hae : ({w : ℝ | x ≤ (n : ℝ) ^ (1 / d) * w} : Set ℝ) =ᵐ[
        TauCeti.Probability.weibullMeasure d 1] Set.univ := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure d 1] with w hw
      exact ⟨fun _ ↦ trivial, fun _ ↦ hx.trans (mul_nonneg hscale_pos.le hw.le)⟩
    rw [measureReal_congr hae, probReal_univ]
  · set u : ℝ := x / (n : ℝ) ^ (1 / d)
    have hu_pos : 0 < u := div_pos hx hscale_pos
    have hset : {w : ℝ | x ≤ (n : ℝ) ^ (1 / d) * w} = Ici u := by
      ext w
      simp only [Set.mem_ofPred_eq, mem_Ici, u, div_le_iff₀ hscale_pos, mul_comm w]
    have hdiff : Ici u =ᵐ[TauCeti.Probability.weibullMeasure d 1] Ioi u := by
      have hsub : Ici u \ Ioi u = {u} := by
        ext w; simp only [Set.mem_sdiff, mem_Ici, mem_Ioi, mem_singleton_iff, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      exact ae_eq_set.mpr ⟨by rw [hsub, weibullMeasure_singleton_zero],
        by rw [Set.sdiff_eq_empty.mpr Ioi_subset_Ici_self, measure_empty]⟩
    rw [hset, measureReal_congr hdiff,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure hd zero_lt_one hu_pos,
      div_one, max_eq_left hx.le]
    congr 1
    rw [div_rpow hx.le hscale_pos.le, ← rpow_mul hn_pos.le, one_div_mul_cancel hd.ne', rpow_one]
    ring

/-- Upper bound `P(n^(1/d) * W ≤ x) ≤ (max x 0) ^ d / n`. -/
lemma weibullMeasure_real_rescaled_le_bound {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (TauCeti.Probability.weibullMeasure d 1).real {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ x} ≤
      (max x 0) ^ d / (n : ℝ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_pos : 0 < (n : ℝ) ^ (1 / d) := rpow_pos_of_pos hn_pos _
  have hcompl : {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ x} =
      ({w : ℝ | x < (n : ℝ) ^ (1 / d) * w})ᶜ := by
    ext w; simp [not_lt]
  have hae : ({w : ℝ | x < (n : ℝ) ^ (1 / d) * w} : Set ℝ) =ᵐ[
      TauCeti.Probability.weibullMeasure d 1] {w : ℝ | x ≤ (n : ℝ) ^ (1 / d) * w} := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : {w : ℝ | x < (n : ℝ) ^ (1 / d) * w} ⊆ {w : ℝ | x ≤ (n : ℝ) ^ (1 / d) * w} :=
        fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    · have hsub : {w : ℝ | x ≤ (n : ℝ) ^ (1 / d) * w} \ {w : ℝ | x < (n : ℝ) ^ (1 / d) * w} ⊆
          {x / (n : ℝ) ^ (1 / d)} := by
        intro w ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq, not_lt] at h1 h2
        rw [mem_singleton_iff, eq_div_iff hscale_pos.ne', mul_comm]
        exact le_antisymm h2 h1
      exact measure_mono_null hsub (weibullMeasure_singleton_zero d 1 _)
  have hmeas : MeasurableSet {w : ℝ | x < (n : ℝ) ^ (1 / d) * w} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  rw [hcompl, measureReal_compl hmeas, probReal_univ, measureReal_congr hae,
    weibullMeasure_real_rescaled_ge hd hn x, neg_div]
  have hexp := add_one_le_exp (- ((max x 0) ^ d / (n : ℝ)))
  linarith

/-- Exact row-product survival probability for a rescaled Weibull row. -/
lemma weibullRowMeasure_real_rescaled_forall_ge {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n)
    (B : Finset (Fin n)) (y : Fin n → ℝ) :
    (weibullRowMeasure d n).real {r : Fin n → ℝ | ∀ j ∈ B, y j ≤ (n : ℝ) ^ (1 / d) * r j} =
      exp (- (1 / (n : ℝ)) * ∑ j ∈ B, (max (y j) 0) ^ d) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let s : Fin n → Set ℝ := fun j ↦ if j ∈ B then {w : ℝ | y j ≤ (n : ℝ) ^ (1 / d) * w} else univ
  have hset : {r : Fin n → ℝ | ∀ j ∈ B, y j ≤ (n : ℝ) ^ (1 / d) * r j} = Set.univ.pi s := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, s]
    constructor
    · intro h j
      by_cases hj : j ∈ B
      · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq]; exact h j hj
      · simp [hj]
    · intro h j hj
      have hj' := h j
      simp only [hj, ↓reduceIte, Set.mem_ofPred_eq] at hj'
      exact hj'
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod : ∏ j : Fin n, (TauCeti.Probability.weibullMeasure d 1 (s j)).toReal =
      ∏ j ∈ B, exp (- (max (y j) 0) ^ d / (n : ℝ)) := by
    rw [← Finset.prod_subset (Finset.subset_univ B)]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [s, hj, ↓reduceIte, ← measureReal_def]
      exact weibullMeasure_real_rescaled_ge hd hn (y j)
    · intro j _ hj
      simp [s, hj]
  rw [hprod, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uncurrying a matrix identifies `weibullMatrixMeasure d n` with the flat product measure on
`Fin n × Fin n → ℝ`. -/
lemma measurePreserving_uncurry_weibullMatrixMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    MeasurePreserving (fun (X : Fin n → Fin n → ℝ) (p : Fin n × Fin n) ↦ X p.1 p.2)
      (weibullMatrixMeasure d n)
      (Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  have hmeas : Measurable (fun (X : Fin n → Fin n → ℝ) (p : Fin n × Fin n) ↦ X p.1 p.2) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (X : Fin n → Fin n → ℝ) (p : Fin n × Fin n) ↦ X p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin n ↦ Set.univ.pi (fun j : Fin n ↦ s (i, j))) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Fin n × Fin n ↦
    TauCeti.Probability.weibullMeasure d 1 (s p))).symm

/-- Matrix transposition preserves `weibullMatrixMeasure d n`. -/
lemma measurePreserving_transpose_weibullMatrixMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    MeasurePreserving (fun (X : Fin n → Fin n → ℝ) i j ↦ X j i)
      (weibullMatrixMeasure d n) (weibullMatrixMeasure d n) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  have hmp := measurePreserving_uncurry_weibullMatrixMeasure hd n
  set u : (Fin n → Fin n → ℝ) ≃ᵐ (Fin n × Fin n → ℝ) :=
    { toFun := fun X p ↦ X p.1 p.2
      invFun := fun Y i j ↦ Y (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := hmp.measurable
      measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        measurable_pi_apply (i, j) }
  have hswap : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n ↦ ℝ)
      (Equiv.prodComm (Fin n) (Fin n)))
      (Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1))
      (Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1)) :=
    measurePreserving_piCongrLeft
      (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1)
      (Equiv.prodComm (Fin n) (Fin n))
  have hmp_symm : MeasurePreserving u.symm
      (Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1))
      (weibullMatrixMeasure d n) :=
    MeasurePreserving.symm u hmp
  exact (hmp_symm.comp hswap).comp hmp

/-- Replacing row `v` of `X ~ weibullMatrixMeasure d n` by an independent row
`r ~ weibullRowMeasure d n` preserves `weibullMatrixMeasure d n`. -/
lemma measurePreserving_update_row {d : ℝ} (hd : 0 < d) (n : ℕ) (v : Fin n) :
    MeasurePreserving
      (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦ Function.update p.1 v p.2)
      ((weibullMatrixMeasure d n).prod (weibullRowMeasure d n))
      (weibullMatrixMeasure d n) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hmeas :
      Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦ Function.update p.1 v p.2) := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i = v
    · subst hi; simpa only [Function.update_self] using measurable_snd
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set (Fin n → ℝ) := fun i ↦ if i = v then univ else s i
  have hpre : (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦ Function.update p.1 v p.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi t) ×ˢ (s v) := by
    ext ⟨X, r⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, t]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, by simpa only [Function.update_self] using h v⟩
      by_cases hi : i = v
      · simp [hi]
      · simpa only [hi, ↓reduceIte, Function.update_of_ne hi] using h i
    · rintro ⟨hX, hr⟩ i
      by_cases hi : i = v
      · subst hi; simpa only [Function.update_self] using hr
      · simpa only [Function.update_of_ne hi] using (by simpa [hi] using hX i)
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hsplit : ∏ i : Fin n, weibullRowMeasure d n (t i) =
      ∏ i ∈ Finset.univ.erase v, weibullRowMeasure d n (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ weibullRowMeasure d n (t i))
      (Finset.mem_univ v)]
    simp only [t, ↓reduceIte, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [hsplit, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ weibullRowMeasure d n (s i)) (Finset.mem_univ v)

/-- One-row peeling formula for real probabilities under `weibullMatrixMeasure d n`. -/
lemma measureReal_weibullMatrixMeasure_peel_row {d : ℝ} (hd : 0 < d) (n : ℕ) (v : Fin n)
    {E : Set (Fin n → Fin n → ℝ)} (hE : MeasurableSet E) :
    (weibullMatrixMeasure d n).real E =
      ∫ X, (weibullRowMeasure d n).real {r | Function.update X v r ∈ E}
        ∂weibullMatrixMeasure d n := by
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hmp := measurePreserving_update_row hd n v
  have hE' : MeasurableSet
      ((fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦ Function.update p.1 v p.2) ⁻¹' E) :=
    hmp.measurable hE
  rw [measureReal_def, ← hmp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE', ← integral_toReal]
  · refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    rfl
  · exact (measurable_measure_prodMk_left hE').aemeasurable
  · exact ae_of_all _ fun X ↦ measure_lt_top _ _

/-- Replacing two distinct rows `v₁ ≠ v₂` by independent Weibull rows preserves
`weibullMatrixMeasure d n`. -/
lemma measurePreserving_update_two_rows {d : ℝ} (hd : 0 < d) (n : ℕ) {v₁ v₂ : Fin n} :
    MeasurePreserving
      (fun p : (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        Function.update (Function.update p.1 v₁ p.2.1) v₂ p.2.2)
      ((weibullMatrixMeasure d n).prod ((weibullRowMeasure d n).prod (weibullRowMeasure d n)))
      (weibullMatrixMeasure d n) := by
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have h1 := measurePreserving_update_row hd n v₁
  have h2 := measurePreserving_update_row hd n v₂
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Fin n → Fin n → ℝ) (β := Fin n → ℝ) (γ := Fin n → ℝ)).symm
      ((weibullMatrixMeasure d n).prod ((weibullRowMeasure d n).prod (weibullRowMeasure d n)))
      (((weibullMatrixMeasure d n).prod (weibullRowMeasure d n)).prod (weibullRowMeasure d n)) :=
    (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm
  have hstep : MeasurePreserving
      (fun q : ((Fin n → Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦
        (Function.update q.1.1 v₁ q.1.2, q.2))
      (((weibullMatrixMeasure d n).prod (weibullRowMeasure d n)).prod (weibullRowMeasure d n))
      ((weibullMatrixMeasure d n).prod (weibullRowMeasure d n)) :=
    h1.prod (MeasurePreserving.id _)
  exact (h2.comp hstep).comp hassoc

/-- Two-row peeling formula for real probabilities under `weibullMatrixMeasure d n`. -/
lemma measureReal_weibullMatrixMeasure_peel_two_rows {d : ℝ} (hd : 0 < d) (n : ℕ)
    (v₁ v₂ : Fin n) {E : Set (Fin n → Fin n → ℝ)} (hE : MeasurableSet E) :
    (weibullMatrixMeasure d n).real E =
      ∫ X, ((weibullRowMeasure d n).prod (weibullRowMeasure d n)).real
          {q | Function.update (Function.update X v₁ q.1) v₂ q.2 ∈ E}
        ∂weibullMatrixMeasure d n := by
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hmp := measurePreserving_update_two_rows hd n (v₁ := v₁) (v₂ := v₂)
  have hE' : MeasurableSet
      ((fun p : (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        Function.update (Function.update p.1 v₁ p.2.1) v₂ p.2.2) ⁻¹' E) :=
    hmp.measurable hE
  rw [measureReal_def, ← hmp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE', ← integral_toReal]
  · refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    rfl
  · exact (measurable_measure_prodMk_left hE').aemeasurable
  · exact ae_of_all _ fun X ↦ measure_lt_top _ _

/-- Replace a single entry `(i, j)` of `X` with `w`. -/
def updateEntry {n : ℕ} (X : Fin n → Fin n → ℝ) (i j : Fin n) (w : ℝ) : Fin n → Fin n → ℝ :=
  Function.update X i (Function.update (X i) j w)

@[simp] lemma updateEntry_apply {n : ℕ} (X : Fin n → Fin n → ℝ) (i j : Fin n) (w : ℝ)
    (a b : Fin n) :
    updateEntry X i j w a b = Function.update X i (Function.update (X i) j w) a b := by
  unfold updateEntry; rfl

/-- Replacing entry `(i, j)` by an independent Weibull draw preserves `weibullMatrixMeasure d n`. -/
lemma measurePreserving_updateEntry {d : ℝ} (hd : 0 < d) (n : ℕ) (i j : Fin n) :
    MeasurePreserving
      (fun p : (Fin n → Fin n → ℝ) × ℝ ↦ updateEntry p.1 i j p.2)
      ((weibullMatrixMeasure d n).prod (TauCeti.Probability.weibullMeasure d 1))
      (weibullMatrixMeasure d n) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hmeas : Measurable (fun p : (Fin n → Fin n → ℝ) × ℝ ↦ updateEntry p.1 i j p.2) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb
        simpa only [updateEntry_apply, Function.update_self] using measurable_snd
      · simp only [updateEntry_apply, Function.update_self, Function.update_of_ne hb]
        exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
    · simp only [updateEntry_apply, Function.update_of_ne ha]
      exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
  refine ⟨hmeas, ?_⟩
  -- Verify via the flat product measure on `Fin n × Fin n → ℝ`.
  have hmp_u := measurePreserving_uncurry_weibullMatrixMeasure hd n
  set u : (Fin n → Fin n → ℝ) ≃ᵐ (Fin n × Fin n → ℝ) :=
    { toFun := fun X p ↦ X p.1 p.2
      invFun := fun Y a b ↦ Y (a, b)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := hmp_u.measurable
      measurable_invFun := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        measurable_pi_apply (a, b) }
  have hflat : (((weibullMatrixMeasure d n).prod (TauCeti.Probability.weibullMeasure d 1)).map
      (fun p ↦ updateEntry p.1 i j p.2)).map u =
      Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1) := by
    rw [Measure.map_map u.measurable hmeas]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (u.measurable.comp hmeas) (MeasurableSet.univ_pi hs)]
    let t : Fin n × Fin n → Set ℝ := fun q ↦ if q = (i, j) then univ else s q
    have hpre : (u ∘ fun p : (Fin n → Fin n → ℝ) × ℝ ↦ updateEntry p.1 i j p.2) ⁻¹'
        Set.univ.pi s = (u ⁻¹' Set.univ.pi t) ×ˢ (s (i, j)) := by
      ext ⟨X, w⟩
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, u, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, t, Prod.forall]
      constructor
      · intro h
        refine ⟨fun a b ↦ ?_, by simpa only [updateEntry_apply, Function.update_self] using h i j⟩
        by_cases hab : (a, b) = (i, j)
        · simp [hab]
        · rw [ite_eq_right (fun h0 ↦ hab h0)]
          have hne : a ≠ i ∨ b ≠ j := by
            by_contra hboth; push Not at hboth; exact hab (Prod.ext hboth.1 hboth.2)
          rcases hne with ha | hb
          · simpa only [updateEntry_apply, Function.update_of_ne ha] using h a b
          · by_cases ha : a = i
            · subst ha
              simpa only [updateEntry_apply, Function.update_self, Function.update_of_ne hb] using
                h a b
            · simpa only [updateEntry_apply, Function.update_of_ne ha] using h a b
      · rintro ⟨hX, hw⟩ a b
        by_cases ha : a = i
        · subst ha
          by_cases hb : b = j
          · subst hb; simpa only [updateEntry_apply, Function.update_self] using hw
          · have hne : (a, b) ≠ (a, j) := fun h ↦ hb (congrArg Prod.snd h)
            simpa only [updateEntry_apply, Function.update_self, Function.update_of_ne hb, hne,
              ↓reduceIte] using hX a b
        · have hne : (a, b) ≠ (i, j) := fun h ↦ ha (congrArg Prod.fst h)
          simpa only [updateEntry_apply, Function.update_of_ne ha, hne, ↓reduceIte] using hX a b
    have ht_meas : ∀ q, MeasurableSet (t q) := fun q ↦ by
      by_cases hq : q = (i, j) <;> simp [t, hq, hs]
    rw [hpre, Measure.prod_prod]
    have hpre_u : weibullMatrixMeasure d n (u ⁻¹' Set.univ.pi t) =
        Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1)
          (Set.univ.pi t) :=
      hmp_u.measure_preimage (MeasurableSet.univ_pi ht_meas).nullMeasurableSet
    rw [hpre_u, Measure.pi_pi]
    have hsplit : ∏ q : Fin n × Fin n, TauCeti.Probability.weibullMeasure d 1 (t q) =
        ∏ q ∈ Finset.univ.erase (i, j), TauCeti.Probability.weibullMeasure d 1 (s q) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun q ↦ TauCeti.Probability.weibullMeasure d 1 (t q)) (Finset.mem_univ (i, j))]
      simp only [t, ↓reduceIte, measure_univ, one_mul]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      simp [(Finset.mem_erase.mp hq).1]
    rw [hsplit, mul_comm]
    exact Finset.mul_prod_erase Finset.univ
      (fun q ↦ TauCeti.Probability.weibullMeasure d 1 (s q)) (Finset.mem_univ (i, j))
  have hinv := congrArg (Measure.map u.symm) hflat
  rw [Measure.map_map u.symm.measurable u.measurable, u.symm_comp_self, Measure.map_id] at hinv
  rw [hinv, (MeasurePreserving.symm u hmp_u).map_eq]

/-- Replace row `i` (except `(i, j)`) by `r` and column `j` (except `(i, j)`) by `c`. -/
def updateRowCol {n : ℕ} (X : Fin n → Fin n → ℝ) (i j : Fin n) (r c : Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun a b ↦ if a = i ∧ b ≠ j then r b else if a ≠ i ∧ b = j then c a else X a b

@[simp] lemma updateRowCol_apply {n : ℕ} (X : Fin n → Fin n → ℝ) (i j : Fin n) (r c : Fin n → ℝ)
    (a b : Fin n) :
    updateRowCol X i j r c a b =
      if a = i ∧ b ≠ j then r b else if a ≠ i ∧ b = j then c a else X a b := by
  unfold updateRowCol; rfl

/-- Simultaneously replacing row `i` (off `(i, j)`) and column `j` (off `(i, j)`) by independent
Weibull rows preserves `weibullMatrixMeasure d n`. -/
lemma measurePreserving_updateRowCol {d : ℝ} (hd : 0 < d) (n : ℕ) (i j : Fin n) :
    MeasurePreserving
      (fun p : (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        updateRowCol p.1 i j p.2.1 p.2.2)
      ((weibullMatrixMeasure d n).prod ((weibullRowMeasure d n).prod (weibullRowMeasure d n)))
      (weibullMatrixMeasure d n) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hmeas : Measurable
      (fun p : (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        updateRowCol p.1 i j p.2.1 p.2.2) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b j with rfl | hbj
    · simp only [updateRowCol_apply, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]
      exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
    · simp only [updateRowCol_apply, true_and, ne_eq, hbj, not_false_eq_true, ↓reduceIte]
      exact (measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)
    · simp only [updateRowCol_apply, hai, false_and, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      exact (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
    · simp only [updateRowCol_apply, hai, hbj, false_and, and_false, ↓reduceIte]
      exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
  refine ⟨hmeas, ?_⟩
  have hmp_u := measurePreserving_uncurry_weibullMatrixMeasure hd n
  set u : (Fin n → Fin n → ℝ) ≃ᵐ (Fin n × Fin n → ℝ) :=
    { toFun := fun X p ↦ X p.1 p.2
      invFun := fun Y a b ↦ Y (a, b)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := hmp_u.measurable
      measurable_invFun := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        measurable_pi_apply (a, b) }
  have hflat : (((weibullMatrixMeasure d n).prod
      ((weibullRowMeasure d n).prod (weibullRowMeasure d n))).map
      (fun p ↦ updateRowCol p.1 i j p.2.1 p.2.2)).map u =
      Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1) := by
    rw [Measure.map_map u.measurable hmeas]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (u.measurable.comp hmeas) (MeasurableSet.univ_pi hs)]
    let tX : Fin n × Fin n → Set ℝ := fun q ↦
      if (q.1 = i ∧ q.2 ≠ j) ∨ (q.1 ≠ i ∧ q.2 = j) then univ else s q
    let tr : Fin n → Set ℝ := fun b ↦ if b ≠ j then s (i, b) else univ
    let tc : Fin n → Set ℝ := fun a ↦ if a ≠ i then s (a, j) else univ
    have hpre : (u ∘ fun p : (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        updateRowCol p.1 i j p.2.1 p.2.2) ⁻¹' Set.univ.pi s =
        (u ⁻¹' Set.univ.pi tX) ×ˢ ((Set.univ.pi tr) ×ˢ (Set.univ.pi tc)) := by
      ext ⟨X, r, c⟩
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, u, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, tX, tr, tc, Prod.forall,
        updateRowCol_apply]
      constructor
      · intro h
        refine ⟨fun a b ↦ ?_, fun b ↦ ?_, fun a ↦ ?_⟩
        · rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b j with rfl | hbj
          · simpa only [ne_eq, not_true_eq_false, and_false, false_and, or_self, ↓reduceIte]
              using h a b
          · simp [hbj]
          · simp [hai]
          · simpa only [hai, hbj, false_and, and_false, or_self, ↓reduceIte] using h a b
        · rcases eq_or_ne b j with rfl | hbj
          · simp
          · simpa only [ne_eq, hbj, not_false_eq_true, true_and, ↓reduceIte] using h i b
        · rcases eq_or_ne a i with rfl | hai
          · simp
          · simpa only [ne_eq, hai, not_false_eq_true, false_and, and_true, ↓reduceIte] using h a j
      · rintro ⟨hX, hr, hc⟩ a b
        rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b j with rfl | hbj
        · simpa only [ne_eq, not_true_eq_false, and_false, false_and, or_self, ↓reduceIte]
            using hX a b
        · simpa only [ne_eq, hbj, not_false_eq_true, true_and, ↓reduceIte] using hr b
        · simpa only [ne_eq, hai, not_false_eq_true, false_and, and_true, ↓reduceIte] using hc a
        · simpa only [hai, hbj, false_and, and_false, or_self, ↓reduceIte] using hX a b
    have htX_meas : ∀ q, MeasurableSet (tX q) := fun q ↦ by
      by_cases h : (q.1 = i ∧ q.2 ≠ j) ∨ (q.1 ≠ i ∧ q.2 = j) <;> simp [tX, h, hs]
    rw [hpre, Measure.prod_prod, Measure.prod_prod]
    have hpre_u : weibullMatrixMeasure d n (u ⁻¹' Set.univ.pi tX) =
        Measure.pi (fun _ : Fin n × Fin n ↦ TauCeti.Probability.weibullMeasure d 1)
          (Set.univ.pi tX) :=
      hmp_u.measure_preimage (MeasurableSet.univ_pi htX_meas).nullMeasurableSet
    rw [hpre_u, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    -- Combine the three disjoint products over `Fin n × Fin n`.
    let μ := TauCeti.Probability.weibullMeasure d 1
    let S_r : Finset (Fin n × Fin n) := (Finset.univ.erase j).image (fun b ↦ (i, b))
    let S_c : Finset (Fin n × Fin n) := (Finset.univ.erase i).image (fun a ↦ (a, j))
    let S_rest : Finset (Fin n × Fin n) := (Finset.univ \ S_r) \ S_c
    have hdisj_rc : Disjoint S_r S_c := by
      rw [Finset.disjoint_left]
      intro q hqr hqc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqr
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hqc
      exact (Finset.mem_erase.mp ha).1 (congrArg Prod.fst heq)
    have hprod_r : ∏ b : Fin n, μ (tr b) = ∏ q ∈ S_r, μ (s q) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ μ (tr b)) (Finset.mem_univ j)]
      simp only [tr, ne_eq, not_true_eq_false, ↓reduceIte, measure_univ, one_mul, S_r]
      rw [Finset.prod_image (fun b₁ _ b₂ _ h ↦ congrArg Prod.snd h)]
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      simp [(Finset.mem_erase.mp hb).1]
    have hprod_c : ∏ a : Fin n, μ (tc a) = ∏ q ∈ S_c, μ (s q) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ μ (tc a)) (Finset.mem_univ i)]
      simp only [tc, ne_eq, not_true_eq_false, ↓reduceIte, measure_univ, one_mul, S_c]
      rw [Finset.prod_image (fun a₁ _ a₂ _ h ↦ congrArg Prod.fst h)]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      simp [(Finset.mem_erase.mp ha).1]
    have hprod_X : ∏ q : Fin n × Fin n, μ (tX q) = ∏ q ∈ S_rest, μ (s q) := by
      rw [← Finset.prod_subset (Finset.subset_univ S_rest)]
      · refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hnot_r : q ∉ S_r := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).2
        have hnot_c : q ∉ S_c := (Finset.mem_sdiff.mp hq).2
        have hcond : ¬ ((q.1 = i ∧ q.2 ≠ j) ∨ (q.1 ≠ i ∧ q.2 = j)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hnot_r (Finset.mem_image.mpr
              ⟨q.2, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, Prod.ext h1.symm rfl⟩)
          · exact hnot_c (Finset.mem_image.mpr
              ⟨q.1, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, Prod.ext rfl h2.symm⟩)
        simp [tX, hcond]
      · intro q _ hq
        have hcond : (q.1 = i ∧ q.2 ≠ j) ∨ (q.1 ≠ i ∧ q.2 = j) := by
          by_contra hnot
          push Not at hnot
          apply hq
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro hmem
            obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hmem
            have hq2 : q.2 = j := hnot.1 (congrArg Prod.fst heq).symm
            exact (Finset.mem_erase.mp hb).1 ((congrArg Prod.snd heq).trans hq2)
          · intro hmem
            obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
            have hq1 : q.1 = i := by
              by_contra hne
              exact hnot.2 hne (congrArg Prod.snd heq).symm
            exact (Finset.mem_erase.mp ha).1 ((congrArg Prod.fst heq).trans hq1)
        simp [tX, hcond, μ]
    change (∏ q : Fin n × Fin n, μ (tX q)) * ((∏ b : Fin n, μ (tr b)) * (∏ a : Fin n, μ (tc a))) =
      ∏ q : Fin n × Fin n, μ (s q)
    rw [hprod_X, hprod_r, hprod_c, ← Finset.prod_union hdisj_rc, ← Finset.prod_union]
    · congr 1
      ext q
      simp only [S_rest, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      tauto
    · rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_union.mp hq2 with hqr | hqc
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq1).1).2 hqr
      · exact (Finset.mem_sdiff.mp hq1).2 hqc
  have hinv := congrArg (Measure.map u.symm) hflat
  rw [Measure.map_map u.symm.measurable u.measurable, u.symm_comp_self, Measure.map_id] at hinv
  rw [hinv, (MeasurePreserving.symm u hmp_u).map_eq]

/-- Row-column peeling formula for real probabilities under `weibullMatrixMeasure d n`. -/
lemma measureReal_weibullMatrixMeasure_peel_rowCol {d : ℝ} (hd : 0 < d) (n : ℕ) (i j : Fin n)
    {E : Set (Fin n → Fin n → ℝ)} (hE : MeasurableSet E) :
    (weibullMatrixMeasure d n).real E =
      ∫ X, ((weibullRowMeasure d n).prod (weibullRowMeasure d n)).real
          {q | updateRowCol X i j q.1 q.2 ∈ E}
        ∂weibullMatrixMeasure d n := by
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hmp := measurePreserving_updateRowCol hd n i j
  have hE' : MeasurableSet
      ((fun p : (Fin n → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        updateRowCol p.1 i j p.2.1 p.2.2) ⁻¹' E) :=
    hmp.measurable hE
  rw [measureReal_def, ← hmp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE', ← integral_toReal]
  · refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    rfl
  · exact (measurable_measure_prodMk_left hE').aemeasurable
  · exact ae_of_all _ fun X ↦ measure_lt_top _ _

/-! ### Simple alternating-path reachability probability bound -/

/-- Recursive constant `reachConst d lam k` for the `O(1 / n)` reachability bound. -/
noncomputable def reachConst (d lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (2 * lam) ^ d * (1 + reachConst d lam k)

lemma reachConst_nonneg {d lam : ℝ} (hlam : 0 ≤ lam) : ∀ k : ℕ, 0 ≤ reachConst d lam k
  | 0 => le_rfl
  | k + 1 =>
      mul_nonneg (rpow_nonneg (by linarith) d) (by linarith [reachConst_nonneg (d := d) hlam k])

/-- **Simple-path reachability bound**: for every depth `k`, subsets `A, B ⊆ Fin n`, and vertices
`v, t` (with `t ≠ v` when `sameSide = true`), the probability that `t` is reachable from `v`
within `k` edges of rescaled weight `≤ 2 * lam` is at most `reachConst d lam k / n`. -/
theorem prob_canReach_le {d lam : ℝ} (hd : 0 < d) (hlam : 0 ≤ lam) {n : ℕ} (hn : 0 < n)
    (k : ℕ) :
    ∀ (sameSide : Bool) (A B : Finset (Fin n)) (v t : Fin n),
      (sameSide = true → t ≠ v) →
      (weibullMatrixMeasure d n).real
        {X | CanReach sameSide lam k A B (rescaledW d n X) v t} ≤
        reachConst d lam k / (n : ℝ) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd zero_lt_one
  let _ := isProbabilityMeasure_weibullRowMeasure hd n
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_nn : 0 ≤ (2 * lam) ^ d := rpow_nonneg (by linarith) d
  induction k with
  | zero =>
    intro sameSide A B v t hne
    have hempty : {X : Fin n → Fin n → ℝ | CanReach sameSide lam 0 A B (rescaledW d n X) v t} =
        ∅ := by
      ext X
      cases sameSide with
      | true => simp [canReach_zero, hne rfl]
      | false => simp [canReach_zero]
    rw [hempty, measureReal_empty, reachConst, zero_div]
  | succ k ih =>
    intro sameSide A B v t hne
    set E : Fin n → Set (Fin n → Fin n → ℝ) := fun j ↦
      {X | rescaledW d n X v j ≤ 2 * lam ∧
        CanReach (!sameSide) lam k B (A.erase v) (fun b a ↦ rescaledW d n X a b) j t}
    have hsub : {X | CanReach sameSide lam (k + 1) A B (rescaledW d n X) v t} =
        ⋃ j ∈ B, E j := by
      ext X
      simp only [Set.mem_ofPred_eq, canReach_succ, Set.mem_iUnion, exists_prop, E]
      constructor
      · rintro (⟨h1, h2⟩ | h2)
        · exact absurd h2 (hne h1)
        · exact h2
      · exact Or.inr
    have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦ by
      have hm1 : MeasurableSet {X : Fin n → Fin n → ℝ | rescaledW d n X v j ≤ 2 * lam} :=
        measurableSet_le ((measurable_pi_apply j).comp
          ((measurable_pi_apply v).comp (measurable_rescaledW d n))) measurable_const
      have htrans : Measurable (fun (X : Fin n → Fin n → ℝ) b a ↦ rescaledW d n X a b) :=
        Measurable.of_eval fun b ↦ Measurable.of_eval fun a ↦
          (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_rescaledW d n))
      exact hm1.inter (htrans (measurableSet_canReach lam k (!sameSide) B (A.erase v) j t))
    -- Bound each term `P(E j)` by peeling row `v`.
    have hEj_eq : ∀ j : Fin n,
        (weibullMatrixMeasure d n).real (E j) =
          (TauCeti.Probability.weibullMeasure d 1).real
            {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ 2 * lam} *
          (weibullMatrixMeasure d n).real
            {X | CanReach (!sameSide) lam k B (A.erase v) (rescaledW d n X) j t} := fun j ↦ by
      rw [measureReal_weibullMatrixMeasure_peel_row hd n v (hE_meas j)]
      set Q : Set (Fin n → Fin n → ℝ) :=
        {X | CanReach (!sameSide) lam k B (A.erase v) (fun b a ↦ rescaledW d n X a b) j t}
      have hQ_meas : MeasurableSet Q := by
        have htrans : Measurable (fun (X : Fin n → Fin n → ℝ) b a ↦ rescaledW d n X a b) :=
          Measurable.of_eval fun b ↦ Measurable.of_eval fun a ↦
            (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_rescaledW d n))
        exact htrans (measurableSet_canReach lam k (!sameSide) B (A.erase v) j t)
      have hinner : ∀ X, (weibullRowMeasure d n).real {r | Function.update X v r ∈ E j} =
          Q.indicator (fun _ ↦ (TauCeti.Probability.weibullMeasure d 1).real
            {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ 2 * lam}) X := fun X ↦ by
        have hcongr : ∀ r, CanReach (!sameSide) lam k B (A.erase v)
            (fun b a ↦ rescaledW d n (Function.update X v r) a b) j t ↔ X ∈ Q := fun r ↦
          canReach_congr_weights lam k (!sameSide) B (A.erase v) j t fun b _ a ha ↦ by
            simp only [rescaledW_apply, Function.update_of_ne (Finset.mem_erase.mp ha).1]
        by_cases hX : X ∈ Q
        · rw [indicator_of_mem hX]
          have hset : {r : Fin n → ℝ | Function.update X v r ∈ E j} =
              Function.eval j ⁻¹' {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ 2 * lam} := by
            ext r
            simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, hcongr r, hX, and_true]
            simp only [rescaledW_apply, Function.update_self, Function.eval]
          have hmeas_w : MeasurableSet {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ 2 * lam} :=
            measurableSet_le (measurable_const.mul measurable_id) measurable_const
          have hmp_ev := measurePreserving_eval
            (fun _ : Fin n ↦ TauCeti.Probability.weibullMeasure d 1) j
          rw [hset, measureReal_def, hmp_ev.measure_preimage hmeas_w.nullMeasurableSet,
            ← measureReal_def]
        · rw [indicator_of_notMem hX]
          have hset : {r : Fin n → ℝ | Function.update X v r ∈ E j} = ∅ := by
            ext r
            simp only [E, Set.mem_ofPred_eq, hcongr r, hX, and_false, Set.mem_empty_iff_false]
          rw [hset, measureReal_empty]
      simp_rw [hinner]
      rw [integral_indicator_const _ hQ_meas, smul_eq_mul, mul_comm]
      congr 1
      have hmp_t := measurePreserving_transpose_weibullMatrixMeasure hd n
      have hmeas_cr : MeasurableSet
          {X : Fin n → Fin n → ℝ |
            CanReach (!sameSide) lam k B (A.erase v) (rescaledW d n X) j t} :=
        (measurable_rescaledW d n) (measurableSet_canReach lam k (!sameSide) B (A.erase v) j t)
      have hQ_eq : Q = (fun (X : Fin n → Fin n → ℝ) i j ↦ X j i) ⁻¹'
          {X | CanReach (!sameSide) lam k B (A.erase v) (rescaledW d n X) j t} := rfl
      rw [hQ_eq, measureReal_def, hmp_t.measure_preimage hmeas_cr.nullMeasurableSet,
        ← measureReal_def]
    have hstep_le : (TauCeti.Probability.weibullMeasure d 1).real
        {w : ℝ | (n : ℝ) ^ (1 / d) * w ≤ 2 * lam} ≤ (2 * lam) ^ d / (n : ℝ) := by
      simpa only [max_eq_left (by linarith : (0 : ℝ) ≤ 2 * lam)] using
        weibullMeasure_real_rescaled_le_bound hd hn (2 * lam)
    have hunion : (weibullMatrixMeasure d n).real (⋃ j ∈ B, E j) ≤
        ∑ j ∈ B, (weibullMatrixMeasure d n).real (E j) :=
      measureReal_biUnion_finset_le B E
    rw [hsub]
    refine hunion.trans ?_
    have hsum_bound : ∑ j ∈ B, (weibullMatrixMeasure d n).real (E j) ≤
        ((2 * lam) ^ d / (n : ℝ)) * (1 + reachConst d lam k) := by
      cases sameSide with
      | true =>
        have hterm : ∀ j ∈ B, (weibullMatrixMeasure d n).real (E j) ≤
            ((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ)) := fun j _ ↦ by
          rw [hEj_eq j]
          exact mul_le_mul hstep_le (ih false B (A.erase v) j t (by simp))
            measureReal_nonneg (div_nonneg hc_nn hn_pos.le)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (B.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
        have hR : 0 ≤ reachConst d lam k := reachConst_nonneg hlam k
        have h1 : (B.card : ℝ) * (((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ))) ≤
            (n : ℝ) * (((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        have h2 : (n : ℝ) * (((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ))) =
            ((2 * lam) ^ d / (n : ℝ)) * reachConst d lam k := by field_simp
        have h3 : ((2 * lam) ^ d / (n : ℝ)) * reachConst d lam k ≤
            ((2 * lam) ^ d / (n : ℝ)) * (1 + reachConst d lam k) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc_nn hn_pos.le)
        exact h1.trans (h2.le.trans h3)
      | false =>
        have hterm_ne : ∀ j ∈ B.erase t, (weibullMatrixMeasure d n).real (E j) ≤
            ((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ)) := fun j hj ↦ by
          rw [hEj_eq j]
          exact mul_le_mul hstep_le
            (ih true B (A.erase v) j t (fun _ ↦ (Finset.mem_erase.mp hj).1.symm))
            measureReal_nonneg (div_nonneg hc_nn hn_pos.le)
        have hcard : ((B.erase t).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (B.erase t)).trans_eq (Fintype.card_fin n)
        have hR : 0 ≤ reachConst d lam k := reachConst_nonneg hlam k
        have hrest : ∑ j ∈ B.erase t, (weibullMatrixMeasure d n).real (E j) ≤
            ((2 * lam) ^ d / (n : ℝ)) * reachConst d lam k := by
          refine (Finset.sum_le_sum hterm_ne).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          calc
            ((B.erase t).card : ℝ) * (((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ)))
              ≤ (n : ℝ) * (((2 * lam) ^ d / (n : ℝ)) * (reachConst d lam k / (n : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = ((2 * lam) ^ d / (n : ℝ)) * reachConst d lam k := by field_simp
        by_cases ht : t ∈ B
        · rw [← Finset.add_sum_erase B _ ht]
          have hEt : (weibullMatrixMeasure d n).real (E t) ≤ (2 * lam) ^ d / (n : ℝ) := by
            rw [hEj_eq t]
            exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans hstep_le
          linarith
        · rw [Finset.erase_eq_of_notMem ht] at hrest
          have hnonneg : 0 ≤ (2 * lam) ^ d / (n : ℝ) := div_nonneg hc_nn hn_pos.le
          linarith
    exact hsum_bound.trans_eq (by rw [reachConst]; ring)

/-- Reachability bound after omitting edge `(i, j)` by setting its weight to `2 * lam + 1`:
the direct edge `(i, j)` cannot be used, so the event implies reachability in `W`. -/
lemma prob_canReach_omitEdge_le {d lam : ℝ} (hd : 0 < d) (hlam : 0 ≤ lam) {n : ℕ} (hn : 0 < n)
    (k : ℕ) (i j : Fin n) :
    (weibullMatrixMeasure d n).real
      {X | CanReach false lam (k + 1) Finset.univ Finset.univ
        (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i j} ≤
      reachConst d lam (k + 1) / (n : ℝ) := by
  let _ := isProbabilityMeasure_weibullMatrixMeasure hd n
  have hsub : {X : Fin n → Fin n → ℝ | CanReach false lam (k + 1) Finset.univ Finset.univ
      (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i j} ⊆
      {X : Fin n → Fin n → ℝ | CanReach false lam (k + 1) Finset.univ Finset.univ
        (rescaledW d n X) i j} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, canReach_succ, Bool.false_eq_true, false_and, false_or,
      Bool.not_false] at hX ⊢
    obtain ⟨j', _, hle, hreach⟩ := hX
    have hj' : j' ≠ j := by
      rintro rfl
      simp only [omitEdge_apply, and_self, ↓reduceIte] at hle
      linarith
    refine ⟨j', Finset.mem_univ _, ?_, ?_⟩
    · simpa only [omitEdge_apply, hj', and_false, ↓reduceIte] using hle
    · exact (canReach_congr_weights lam k true Finset.univ (Finset.univ.erase i)
        (W₁ := fun b a ↦ omitEdge (rescaledW d n X) i j (2 * lam + 1) a b)
        (W₂ := fun b a ↦ rescaledW d n X a b) j' j fun b _ a ha ↦ by
          simp only [omitEdge_apply]
          exact ite_eq_right fun h ↦ (Finset.mem_erase.mp ha).1 h.1).mp hreach
  exact (measureReal_mono hsub).trans
    (prob_canReach_le hd hlam hn (k + 1) false Finset.univ Finset.univ i j (by simp))


end

end ProbabilityTheory
