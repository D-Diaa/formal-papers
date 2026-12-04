module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Two-Sided Mean Absolute Deviation Bounds for Independent Bernoulli Sums

This module establishes Bobkov–Ledoux finite-sample two-sided mean absolute deviation (MAD) bounds
for sums of independent $\mathrm{Bernoulli}(p)$ random variables under standard Lean axioms:

1. Characterization of real-valued $\mathrm{Bernoulli}(p)$ random variables on a probability space
   in terms of the singleton probabilities at $1$ and $0$
   (`ProbabilityTheory.hasLaw_bernoulliMeasure_iff_measureReal_eq`).
2. Full-range upper and lower bounds for
   $\mathbb{E}\bigl[\bigl|\sum_{i=1}^n X_i - n p\bigr|\bigr]$ across all $n \ge 1$ and
   $p \in [0, 1]$:
   $$\frac{1}{8} \min\bigl(2 n p (1 - p), \sqrt{n p (1 - p)}\bigr) \le
   \mathbb{E}\Bigl[\Bigl|\sum_{i=1}^n X_i - n p\Bigr|\Bigr] \le
   \min\bigl(2 n p (1 - p), \sqrt{n p (1 - p)}\bigr).$$
3. Interior refinement with sharp constant $1/3$ for $n \ge 2$ and $1/n \le p \le 1 - 1/n$, together
   with `measureReal` formulations for indicator random variables.

## Main declarations

- `ProbabilityTheory.hasLaw_bernoulliMeasure_iff_measureReal_eq`: equivalence between
  `HasLaw X (bernoulliMeasure 1 0 ⟨p, hp0, hp1⟩) P` and
  `P.real {ω | X ω = 1} = p ∧ P.real {ω | X ω = 0} = 1 - p`.
- `ProbabilityTheory.bernoulli_sum_abs_sub_mean_le`: Bobkov–Ledoux Bernoulli MAD upper bound
  (with `measureReal` counterpart `ProbabilityTheory.bernoulli_sum_abs_sub_mean_le_of_measureReal`).
- `ProbabilityTheory.le_bernoulli_sum_abs_sub_mean`: Bobkov–Ledoux Bernoulli MAD full-range lower
  bound with constant $1/8$ (with `measureReal` counterpart
  `ProbabilityTheory.le_bernoulli_sum_abs_sub_mean_of_measureReal`).
- `ProbabilityTheory.le_bernoulli_sum_abs_sub_mean_interior`: interior Bernoulli MAD lower bound
  with constant $1/3$ for $n \ge 2$ and $1/n \le p \le 1 - 1/n$ (with `measureReal` counterpart
  `ProbabilityTheory.le_bernoulli_sum_abs_sub_mean_interior_of_measureReal`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma bernoulliMeasure_one_zero_apply_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩ {0} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem ⟨p, hp0, hp1⟩ (measurableSet_singleton 0)
    (by norm_num) rfl, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private lemma bernoulliMeasure_one_zero_compl_pair {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩ ({(0 : ℝ), 1}ᶜ) = 0 :=
  bernoulliMeasure_apply_of_notMem_of_notMem ⟨p, hp0, hp1⟩
    (by measurability : MeasurableSet ({(0 : ℝ), 1}ᶜ)) (by simp) (by simp)

private lemma measure_singleton_eq_of_compl_pair_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hcompl : P ({ω | Y ω = 1} ∪ {ω | Y ω = 0})ᶜ = 0)
    {s : Set ℝ} {c : ℝ} (hc : c ∈ s)
    (hother : ∀ y ∈ ({(0 : ℝ), 1} : Set ℝ), y ≠ c → y ∉ s) :
    P (Y ⁻¹' s) = P {ω | Y ω = c} := by
  have hsub1 : {ω | Y ω = c} ⊆ Y ⁻¹' s := fun ω (hω : Y ω = c) ↦ by
    change Y ω ∈ s
    rw [hω]
    exact hc
  have hsub2 : Y ⁻¹' s ⊆ {ω | Y ω = c} ∪ ({ω | Y ω = 1} ∪ {ω | Y ω = 0})ᶜ := by
    intro ω hω
    by_cases hωc : Y ω = c
    · exact Or.inl hωc
    · right
      rintro (h1 | h0)
      · exact hother 1 (by simp) (fun h ↦ hωc (h1.trans h)) (by rw [← h1]; exact hω)
      · exact hother 0 (by simp) (fun h ↦ hωc (h0.trans h)) (by rw [← h0]; exact hω)
  exact le_antisymm
    ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hcompl, add_zero])))
    (measure_mono hsub1)

/-- Characterization of real-valued $\mathrm{Bernoulli}(p)$ random variables on a probability space
in terms of the probabilities of hitting $1$ and $0$. -/
theorem hasLaw_bernoulliMeasure_iff_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P ↔
      P.real {ω | X ω = 1} = p ∧ P.real {ω | X ω = 0} = 1 - p := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  constructor
  · intro hlaw
    rw [hlaw.measureReal_eq (measurableSet_singleton 1),
      hlaw.measureReal_eq (measurableSet_singleton 0)]
    exact ⟨bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl
        (by norm_num),
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0)
        (by norm_num) rfl⟩
  · rintro ⟨h1, h0⟩
    let Y : Ω → ℝ := hX.mk X
    have hYm : Measurable Y := hX.measurable_mk
    have hae : X =ᵐ[P] Y := hX.ae_eq_mk
    have h1Y : P.real {ω | Y ω = 1} = p := by
      have hcongr : P {ω | X ω = 1} = P {ω | Y ω = 1} :=
        measure_congr (hae.mono fun ω hω ↦ by simp [hω])
      rwa [measureReal_def, hcongr, ← measureReal_def] at h1
    have h0Y : P.real {ω | Y ω = 0} = 1 - p := by
      have hcongr : P {ω | X ω = 0} = P {ω | Y ω = 0} :=
        measure_congr (hae.mono fun ω hω ↦ by simp [hω])
      rwa [measureReal_def, hcongr, ← measureReal_def] at h0
    have hm1 : MeasurableSet {ω | Y ω = 1} := hYm (measurableSet_singleton 1)
    have hm0 : MeasurableSet {ω | Y ω = 0} := hYm (measurableSet_singleton 0)
    have hdisj : Disjoint {ω | Y ω = 1} {ω | Y ω = 0} :=
      Set.disjoint_left.mpr fun ω hω1 hω0 ↦ one_ne_zero (hω1.symm.trans hω0)
    have hunion_real : P.real ({ω | Y ω = 1} ∪ {ω | Y ω = 0}) = 1 := by
      rw [measureReal_union hdisj hm0, h1Y, h0Y]
      ring
    have hcompl_eq : P ({ω | Y ω = 1} ∪ {ω | Y ω = 0})ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top P _), measureReal_compl (hm1.union hm0),
        measureReal_def (s := Set.univ), measure_univ, ENNReal.toReal_one, hunion_real, sub_self]
    refine ⟨hX, ?_⟩
    rw [Measure.map_congr hae]
    refine eq_bernoulliMeasure (p := q) ?_ ?_ ?_ ?_
    · intro s hs hs1 hs0
      have hsub : {ω | Y ω = 1} ∪ {ω | Y ω = 0} ⊆ Y ⁻¹' s := by
        rintro ω (hω | hω)
        · change Y ω ∈ s; rw [(hω : Y ω = 1)]; exact hs1
        · change Y ω ∈ s; rw [(hω : Y ω = 0)]; exact hs0
      have hunion_eq : P ({ω | Y ω = 1} ∪ {ω | Y ω = 0}) = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hunion_real,
          ENNReal.ofReal_one]
      rw [Measure.map_apply hYm hs]
      exact le_antisymm prob_le_one (hunion_eq ▸ measure_mono hsub)
    · intro s hs hs1 hs0
      have hmeas_eq := measure_singleton_eq_of_compl_pair_zero hcompl_eq hs1 fun y hy hne ↦ by
        rcases hy with rfl | rfl
        · exact hs0
        · exact absurd rfl hne
      rw [Measure.map_apply hYm hs, hmeas_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← measureReal_def, h1Y, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
    · intro s hs hs1 hs0
      have hmeas_eq := measure_singleton_eq_of_compl_pair_zero hcompl_eq hs0 fun y hy hne ↦ by
        rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact hs1
      rw [Measure.map_apply hYm hs, hmeas_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← measureReal_def, h0Y, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq]
    · intro s hs hs1 hs0
      have hsub : Y ⁻¹' s ⊆ ({ω | Y ω = 1} ∪ {ω | Y ω = 0})ᶜ := by
        rintro ω hω (h | h)
        · exact hs1 (by rw [← (h : Y ω = 1)]; exact hω)
        · exact hs0 (by rw [← (h : Y ω = 0)]; exact hω)
      rw [Measure.map_apply hYm hs]
      exact measure_mono_null hsub hcompl_eq

private lemma ae_mem_zero_one_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1 := by
  have hs : MeasurableSet ({(0 : ℝ), 1}ᶜ : Set ℝ) := by measurability
  have hnull : P {ω | ¬ (X ω = 0 ∨ X ω = 1)} = 0 := by
    have hset : {ω | ¬ (X ω = 0 ∨ X ω = 1)} = X ⁻¹' ({(0 : ℝ), 1}ᶜ : Set ℝ) := by
      ext ω
      simp [not_or]
    rw [hset, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hs, hX.map_eq,
      bernoulliMeasure_one_zero_compl_pair hp0 hp1]
  exact ae_iff.mpr hnull

private lemma ae_abs_sub_le_one_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∀ᵐ ω ∂P, |X ω - p| ≤ 1 := by
  filter_upwards [ae_mem_zero_one_of_hasLaw_bernoulli hp0 hp1 hX] with ω hω
  rw [abs_sub_le_iff]
  rcases hω with hω | hω <;> rw [hω] <;> constructor <;> linarith

private lemma memLp_sub_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ X ω - p) q P := by
  refine MemLp.of_bound (hX.aemeasurable.sub_const p).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_sub_le_one_of_hasLaw_bernoulli hp0 hp1 hX] with ω hω
  rwa [Real.norm_eq_abs]

private lemma memLp_sum_sub_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P)
    (s : Finset (Fin n)) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ ∑ i ∈ s, (X i ω - p)) q P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (memLp_sub_of_hasLaw_bernoulli hp0 hp1 (hX a) q).add ih

private lemma integral_sub_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∫ ω, (X ω - p) ∂P = 0 := by
  have hi : Integrable X P :=
    hX.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩ id)
  rw [integral_sub hi (integrable_const p),
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX]
  simp

private lemma integral_abs_sub_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∫ ω, |X ω - p| ∂P = 2 * p * (1 - p) := by
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ |x - p|)
      (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) := by fun_prop
  change ∫ ω, ((fun x : ℝ ↦ |x - p|) ∘ X) ω ∂P = 2 * p * (1 - p)
  rw [hX.integral_comp hf, integral_bernoulliMeasure]
  simp only [smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hp1),
    zero_sub, abs_neg, abs_of_nonneg hp0]
  ring

private lemma integral_sq_sub_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∫ ω, (X ω - p) ^ 2 ∂P = p * (1 - p) := by
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ (x - p) ^ 2)
      (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) := by fun_prop
  change ∫ ω, ((fun x : ℝ ↦ (x - p) ^ 2) ∘ X) ω ∂P = p * (1 - p)
  rw [hX.integral_comp hf, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

private lemma integral_pow_four_sub_bernoulli_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∫ ω, (X ω - p) ^ 4 ∂P ≤ p * (1 - p) := by
  have h4 : Integrable (fun ω ↦ (X ω - p) ^ 4) P := by
    refine (memLp_const (1 : ℝ) (μ := P) (p := 1)).integrable le_rfl |>.mono'
      ((hX.aemeasurable.sub_const p).pow_const 4).aestronglyMeasurable ?_
    filter_upwards [ae_abs_sub_le_one_of_hasLaw_bernoulli hp0 hp1 hX] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    simpa using pow_le_one₀ (abs_nonneg _) hω
  have h2 : Integrable (fun ω ↦ (X ω - p) ^ 2) P :=
    (memLp_sub_of_hasLaw_bernoulli hp0 hp1 hX 2).integrable_sq
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have h1p2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
  calc
    ∫ ω, (X ω - p) ^ 4 ∂P ≤ ∫ ω, (X ω - p) ^ 2 ∂P := by
      refine integral_mono_ae h4 h2 ?_
      filter_upwards [ae_mem_zero_one_of_hasLaw_bernoulli hp0 hp1 hX] with ω hω
      rcases hω with hω | hω <;> rw [hω] <;> nlinarith [sq_nonneg p, sq_nonneg (1 - p)]
    _ = p * (1 - p) := integral_sq_sub_bernoulli hp0 hp1 hX

private lemma integral_sq_sum_sub_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P)
    (s : Finset (Fin n)) :
    ∫ ω, (∑ i ∈ s, (X i ω - p)) ^ 2 ∂P = (s.card : ℝ) * (p * (1 - p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hindY : iIndepFun (fun i ω ↦ X i ω - p) P :=
      hindep.comp (fun _ x ↦ x - p) (fun _ ↦ measurable_id.sub_const p)
    have hae : ∀ i, AEMeasurable (fun ω ↦ X i ω - p) P :=
      fun i ↦ (hX i).aemeasurable.sub_const p
    have hind_sum : IndepFun (fun ω ↦ X a ω - p) (fun ω ↦ ∑ i ∈ s, (X i ω - p)) P := by
      convert (hindY.indepFun_finsetSum_of_notMem₀ hae ha).symm
      exact (Finset.sum_apply _ s (fun j ω ↦ X j ω - p)).symm
    have ha2 : MemLp (fun ω ↦ X a ω - p) 2 P :=
      memLp_sub_of_hasLaw_bernoulli hp0 hp1 (hX a) 2
    have hs2 : MemLp (fun ω ↦ ∑ i ∈ s, (X i ω - p)) 2 P :=
      memLp_sum_sub_of_hasLaw_bernoulli hp0 hp1 hX s 2
    have hmul : ∫ ω, (X a ω - p) * (∑ i ∈ s, (X i ω - p)) ∂P =
        (∫ ω, (X a ω - p) ∂P) * (∫ ω, (∑ i ∈ s, (X i ω - p)) ∂P) := by
      simpa using hind_sum.integral_mul_eq_mul_integral
        ha2.aestronglyMeasurable hs2.aestronglyMeasurable
    have hcongr : (fun ω ↦ (∑ i ∈ insert a s, (X i ω - p)) ^ 2) =
        (fun ω ↦ ((X a ω - p) ^ 2 + 2 * ((X a ω - p) * (∑ i ∈ s, (X i ω - p)))) +
          (∑ i ∈ s, (X i ω - p)) ^ 2) := by
      ext ω
      rw [Finset.sum_insert ha]
      ring
    rw [hcongr, integral_add _ hs2.integrable_sq, integral_add ha2.integrable_sq _,
      integral_const_mul, hmul, integral_sub_bernoulli hp0 hp1 (hX a), zero_mul, mul_zero,
      add_zero, integral_sq_sub_bernoulli hp0 hp1 (hX a), ih, Finset.card_insert_of_notMem ha]
    · push_cast
      ring
    · exact (ha2.integrable_mul hs2).const_mul 2
    · exact ha2.integrable_sq.add ((ha2.integrable_mul hs2).const_mul 2)

private lemma integrable_pow_mul_pow_of_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) {Cf Cg : ℝ}
    (hfb : ∀ᵐ ω ∂P, |f ω| ≤ Cf) (hgb : ∀ᵐ ω ∂P, |g ω| ≤ Cg) (k l : ℕ) :
    Integrable (fun ω ↦ f ω ^ k * g ω ^ l) P := by
  have hm : AEMeasurable (fun ω ↦ f ω ^ k * g ω ^ l) P :=
    (hf.pow_const k).mul (hg.pow_const l)
  refine (MemLp.of_bound hm.aestronglyMeasurable (Cf ^ k * Cg ^ l) ?_).integrable one_le_two
  filter_upwards [hfb, hgb] with ω hωf hωg
  have h1 : |f ω| ^ k ≤ Cf ^ k := pow_le_pow_left₀ (abs_nonneg _) hωf k
  have h2 : |g ω| ^ l ≤ Cg ^ l := pow_le_pow_left₀ (abs_nonneg _) hωg l
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  exact mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) l) ((pow_nonneg (abs_nonneg _) k).trans h1)

private lemma integral_pow_four_sum_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P)
    (s : Finset (Fin n)) :
    ∫ ω, (∑ i ∈ s, (X i ω - p)) ^ 4 ∂P ≤
      (s.card : ℝ) * (p * (1 - p)) + 3 * ((s.card : ℝ) * (p * (1 - p))) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    set Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - p
    set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
    have hindY : iIndepFun Y P :=
      hindep.comp (fun _ x ↦ x - p) (fun _ ↦ measurable_id.sub_const p)
    have hae : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hX i).aemeasurable.sub_const p
    have haeS : AEMeasurable S P := Finset.aemeasurable_fun_sum s fun i _ ↦ hae i
    have hind_sum : IndepFun (Y a) S P := by
      convert (hindY.indepFun_finsetSum_of_notMem₀ hae ha).symm
      ext ω
      simp [S]
    have hYb : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ 1 :=
      fun i ↦ ae_abs_sub_le_one_of_hasLaw_bernoulli hp0 hp1 (hX i)
    have hSb : ∀ᵐ ω ∂P, |S ω| ≤ (s.card : ℝ) := by
      filter_upwards [(Filter.eventually_all_finset s).mpr fun i _ ↦ hYb i] with ω hω
      calc
        |S ω| ≤ ∑ i ∈ s, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hω
        _ = (s.card : ℝ) := by simp
    have hi40 := integrable_pow_mul_pow_of_ae_bound (hae a) haeS (hYb a) hSb 4 0
    have hi31 := integrable_pow_mul_pow_of_ae_bound (hae a) haeS (hYb a) hSb 3 1
    have hi22 := integrable_pow_mul_pow_of_ae_bound (hae a) haeS (hYb a) hSb 2 2
    have hi13 := integrable_pow_mul_pow_of_ae_bound (hae a) haeS (hYb a) hSb 1 3
    have hi04 := integrable_pow_mul_pow_of_ae_bound (hae a) haeS (hYb a) hSb 0 4
    have hmean_a : ∫ ω, Y a ω ∂P = 0 := integral_sub_bernoulli hp0 hp1 (hX a)
    have hmean_S : ∫ ω, S ω ∂P = 0 := by
      dsimp only [S]
      rw [integral_finsetSum s fun i _ ↦
        (memLp_sub_of_hasLaw_bernoulli hp0 hp1 (hX i) 1).integrable le_rfl]
      exact Finset.sum_eq_zero fun i _ ↦ integral_sub_bernoulli hp0 hp1 (hX i)
    have h31 : ∫ ω, Y a ω ^ 3 * S ω ∂P = 0 := by
      have hind3 : IndepFun (fun ω ↦ Y a ω ^ 3) S P :=
        hind_sum.comp (measurable_id.pow_const 3) measurable_id
      have hm : ∫ ω, Y a ω ^ 3 * S ω ∂P = (∫ ω, Y a ω ^ 3 ∂P) * (∫ ω, S ω ∂P) := by
        simpa using hind3.integral_mul_eq_mul_integral
          ((hae a).pow_const 3).aestronglyMeasurable haeS.aestronglyMeasurable
      rw [hm, hmean_S, mul_zero]
    have h13 : ∫ ω, Y a ω * S ω ^ 3 ∂P = 0 := by
      have hind3 : IndepFun (Y a) (fun ω ↦ S ω ^ 3) P :=
        hind_sum.comp measurable_id (measurable_id.pow_const 3)
      have hm : ∫ ω, Y a ω * S ω ^ 3 ∂P = (∫ ω, Y a ω ∂P) * (∫ ω, S ω ^ 3 ∂P) := by
        simpa using hind3.integral_mul_eq_mul_integral
          (hae a).aestronglyMeasurable (haeS.pow_const 3).aestronglyMeasurable
      rw [hm, hmean_a, zero_mul]
    have h22 : ∫ ω, Y a ω ^ 2 * S ω ^ 2 ∂P =
        (p * (1 - p)) * ((s.card : ℝ) * (p * (1 - p))) := by
      have hind2 : IndepFun (fun ω ↦ Y a ω ^ 2) (fun ω ↦ S ω ^ 2) P :=
        hind_sum.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have hm : ∫ ω, Y a ω ^ 2 * S ω ^ 2 ∂P =
          (∫ ω, Y a ω ^ 2 ∂P) * (∫ ω, S ω ^ 2 ∂P) := by
        simpa using hind2.integral_mul_eq_mul_integral
          ((hae a).pow_const 2).aestronglyMeasurable (haeS.pow_const 2).aestronglyMeasurable
      rw [hm, integral_sq_sub_bernoulli hp0 hp1 (hX a),
        integral_sq_sum_sub_bernoulli hp0 hp1 hindep hX s]
    have hexp : (fun ω ↦ (∑ i ∈ insert a s, Y i ω) ^ 4) =
        fun ω ↦ ((((Y a ω ^ 4 * S ω ^ 0) + 4 * (Y a ω ^ 3 * S ω ^ 1)) +
          6 * (Y a ω ^ 2 * S ω ^ 2)) + 4 * (Y a ω ^ 1 * S ω ^ 3)) +
          (Y a ω ^ 0 * S ω ^ 4) := by
      ext ω
      rw [Finset.sum_insert ha]
      ring
    have hint1 : Integrable (fun ω ↦ (Y a ω ^ 4 * S ω ^ 0) + 4 * (Y a ω ^ 3 * S ω ^ 1)) P :=
      hi40.add (hi31.const_mul 4)
    have hint2 : Integrable (fun ω ↦ ((Y a ω ^ 4 * S ω ^ 0) + 4 * (Y a ω ^ 3 * S ω ^ 1)) +
        6 * (Y a ω ^ 2 * S ω ^ 2)) P :=
      hint1.add (hi22.const_mul 6)
    have hint3 : Integrable (fun ω ↦ (((Y a ω ^ 4 * S ω ^ 0) + 4 * (Y a ω ^ 3 * S ω ^ 1)) +
        6 * (Y a ω ^ 2 * S ω ^ 2)) + 4 * (Y a ω ^ 1 * S ω ^ 3)) P :=
      hint2.add (hi13.const_mul 4)
    have hsplit : ∫ ω, (∑ i ∈ insert a s, Y i ω) ^ 4 ∂P =
        ∫ ω, Y a ω ^ 4 ∂P + 6 * ∫ ω, Y a ω ^ 2 * S ω ^ 2 ∂P + ∫ ω, S ω ^ 4 ∂P := by
      rw [hexp, integral_add hint3 hi04, integral_add hint2 (hi13.const_mul 4),
        integral_add hint1 (hi22.const_mul 6), integral_add hi40 (hi31.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [pow_zero, mul_one, one_mul, pow_one, h31, h13]
      ring
    have hYa4 := integral_pow_four_sub_bernoulli_le hp0 hp1 (hX a)
    rw [hsplit, h22, Finset.card_insert_of_notMem ha]
    push_cast
    set v : ℝ := p * (1 - p)
    nlinarith [sq_nonneg v]

private lemma sq_integral_mul_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := hg.integrable_sq
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P
  set B : ℝ := ∫ ω, f ω * g ω ∂P
  set C : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hC_nonneg : 0 ≤ C := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  rcases hC_nonneg.eq_or_lt with hC0 | hC_pos
  · have hg_ae : (fun ω ↦ g ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (g ω)) hg2).mp hC0.symm
    have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[P] 0 := by
      filter_upwards [hg_ae] with ω hω
      have hg0 : g ω = 0 := sq_eq_zero_iff.mp hω
      simp [hg0]
    have hB0 : B = 0 := integral_eq_zero_of_ae hfg_ae
    rw [hB0, ← hC0]
    simp
  · have hquad : 0 ≤ ∫ ω, (C * f ω - B * g ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : (fun ω ↦ (C * f ω - B * g ω) ^ 2) =
        fun ω ↦ (C ^ 2 * f ω ^ 2 - (2 * C * B) * (f ω * g ω)) + B ^ 2 * g ω ^ 2 := by
      ext ω
      ring
    have h12 : Integrable (fun ω ↦ C ^ 2 * f ω ^ 2 - (2 * C * B) * (f ω * g ω)) P :=
      (hf2.const_mul (C ^ 2)).sub (hfg.const_mul (2 * C * B))
    rw [hexp, integral_add h12 (hg2.const_mul (B ^ 2)),
      integral_sub (hf2.const_mul (C ^ 2)) (hfg.const_mul (2 * C * B)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hquad
    have hfac : (C ^ 2 * A - (2 * C * B) * B) + B ^ 2 * C = C * (A * C - B ^ 2) := by ring
    rw [hfac] at hquad
    have hdiff : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hquad hC_pos
    linarith

private lemma double_cauchy_schwarz_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ2 : MemLp Z 2 P) (hZ4 : Integrable (fun ω ↦ Z ω ^ 4) P) :
    (∫ ω, Z ω ^ 2 ∂P) ^ 4 ≤
      (∫ ω, |Z ω| ∂P) ^ 2 * (∫ ω, Z ω ^ 2 ∂P) * (∫ ω, Z ω ^ 4 ∂P) := by
  have hm : AEMeasurable Z P := hZ2.aestronglyMeasurable.aemeasurable
  have hm_abs : AEMeasurable (fun ω ↦ |Z ω|) P := continuous_abs.measurable.comp_aemeasurable hm
  have hm_sqrt : AEMeasurable (fun ω ↦ Real.sqrt |Z ω|) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hm_abs
  have hZ1 : Integrable Z P := hZ2.integrable one_le_two
  have hf1 : MemLp (fun ω ↦ Real.sqrt |Z ω|) 2 P := by
    refine (memLp_two_iff_integrable_sq hm_sqrt.aestronglyMeasurable).mpr ?_
    simpa [Real.sq_sqrt (abs_nonneg _)] using hZ1.abs
  have hg1 : MemLp (fun ω ↦ |Z ω| * Real.sqrt |Z ω|) 2 P := by
    refine (memLp_two_iff_integrable_sq (hm_abs.mul hm_sqrt).aestronglyMeasurable).mpr ?_
    refine ((integrable_const (1 : ℝ)).add hZ4).mono'
      ((hm_abs.mul hm_sqrt).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hsq : (|Z ω| * Real.sqrt |Z ω|) ^ 2 = |Z ω| ^ 3 := by
      calc
        (|Z ω| * Real.sqrt |Z ω|) ^ 2 = |Z ω| ^ 2 * (Real.sqrt |Z ω|) ^ 2 := by ring
        _ = |Z ω| ^ 2 * |Z ω| := by rw [Real.sq_sqrt (abs_nonneg _)]
        _ = |Z ω| ^ 3 := by ring
    change ‖(|Z ω| * Real.sqrt |Z ω|) ^ 2‖ ≤ 1 + Z ω ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsq]
    have h4 : |Z ω| ^ 4 = Z ω ^ 4 := by
      rw [show |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 by ring, sq_abs]
      ring
    nlinarith [sq_nonneg (|Z ω| ^ 2 - |Z ω|), sq_nonneg (|Z ω| - 1), abs_nonneg (Z ω)]
  have hcs1 := sq_integral_mul_le_integral_sq hf1 hg1
  have hprod1 : (fun ω ↦ Real.sqrt |Z ω| * (|Z ω| * Real.sqrt |Z ω|)) = fun ω ↦ Z ω ^ 2 := by
    ext ω
    calc
      Real.sqrt |Z ω| * (|Z ω| * Real.sqrt |Z ω|) =
          |Z ω| * (Real.sqrt |Z ω|) ^ 2 := by ring
      _ = |Z ω| * |Z ω| := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = Z ω ^ 2 := by rw [← sq, sq_abs]
  have hsq1 : (fun ω ↦ (Real.sqrt |Z ω|) ^ 2) = fun ω ↦ |Z ω| := by
    ext ω
    exact Real.sq_sqrt (abs_nonneg _)
  have hsq2 : (fun ω ↦ (|Z ω| * Real.sqrt |Z ω|) ^ 2) = fun ω ↦ |Z ω| ^ 3 := by
    ext ω
    calc
      (|Z ω| * Real.sqrt |Z ω|) ^ 2 = |Z ω| ^ 2 * (Real.sqrt |Z ω|) ^ 2 := by ring
      _ = |Z ω| ^ 2 * |Z ω| := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = |Z ω| ^ 3 := by ring
  rw [hprod1, hsq1, hsq2] at hcs1
  have hf2 : MemLp (fun ω ↦ |Z ω|) 2 P := hZ2.abs
  have hg2 : MemLp (fun ω ↦ Z ω ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).mpr ?_
    simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using hZ4
  have hcs2 := sq_integral_mul_le_integral_sq hf2 hg2
  have hprod2 : (fun ω ↦ |Z ω| * Z ω ^ 2) = fun ω ↦ |Z ω| ^ 3 := by
    ext ω
    rw [← sq_abs (Z ω)]
    ring
  have hsq3 : (fun ω ↦ (Z ω ^ 2) ^ 2) = fun ω ↦ Z ω ^ 4 := by
    ext ω
    ring
  simp only [sq_abs] at hcs2
  rw [hprod2, hsq3] at hcs2
  set m1 : ℝ := ∫ ω, |Z ω| ∂P
  set m2 : ℝ := ∫ ω, Z ω ^ 2 ∂P
  set m3 : ℝ := ∫ ω, |Z ω| ^ 3 ∂P
  set m4 : ℝ := ∫ ω, Z ω ^ 4 ∂P
  have hm2_nonneg : 0 ≤ m2 := integral_nonneg fun ω ↦ sq_nonneg (Z ω)
  have hm1_nonneg : 0 ≤ m1 := integral_nonneg fun ω ↦ abs_nonneg (Z ω)
  calc
    m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
    _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (sq_nonneg m2) hcs1 2
    _ = m1 ^ 2 * m3 ^ 2 := by ring
    _ ≤ m1 ^ 2 * (m2 * m4) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg m1)
    _ = m1 ^ 2 * m2 * m4 := by ring

/-- **Bobkov–Ledoux Bernoulli MAD upper bound**: for independent $\mathrm{Bernoulli}(p)$ random
variables $X_1, \dots, X_n$ with $p \in [0, 1]$,
$\mathbb{E}\bigl[\bigl|\sum_{i=1}^n X_i - n p\bigr|\bigr] \le \min\bigl(2 n p (1 - p),
\sqrt{n p (1 - p)}\bigr)$. -/
theorem bernoulli_sum_abs_sub_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P ≤
      min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p))) := by
  have hsum_eq : ∀ ω, ∑ i : Fin n, X i ω - (n : ℝ) * p = ∑ i : Fin n, (X i ω - p) := fun ω ↦ by
    simp [Finset.sum_sub_distrib]
  simp_rw [hsum_eq]
  refine le_min ?_ ?_
  · have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun ω ↦ |X i ω - p|) P :=
      fun i _ ↦ (memLp_sub_of_hasLaw_bernoulli hp0 hp1 (hX i) 1).abs.integrable le_rfl
    have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω - p|) P :=
      integrable_finsetSum Finset.univ hint
    have hint_abs : Integrable (fun ω ↦ |∑ i : Fin n, (X i ω - p)|) P :=
      (memLp_sum_sub_of_hasLaw_bernoulli hp0 hp1 hX Finset.univ 1).abs.integrable le_rfl
    calc
      ∫ ω, |∑ i : Fin n, (X i ω - p)| ∂P
        ≤ ∫ ω, ∑ i : Fin n, |X i ω - p| ∂P :=
          integral_mono hint_abs hint_sum fun ω ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∫ ω, |X i ω - p| ∂P := integral_finsetSum Finset.univ hint
      _ = ∑ _i : Fin n, 2 * p * (1 - p) :=
          Finset.sum_congr rfl fun i _ ↦ integral_abs_sub_bernoulli hp0 hp1 (hX i)
      _ = 2 * (n : ℝ) * p * (1 - p) := by
          simp
          ring
  · have hZ2 : MemLp (fun ω ↦ ∑ i : Fin n, (X i ω - p)) 2 P :=
      memLp_sum_sub_of_hasLaw_bernoulli hp0 hp1 hX Finset.univ 2
    have hcs := sq_integral_mul_le_integral_sq (memLp_const (1 : ℝ)) hZ2.abs
    have hsq1 : (∫ ω, |∑ i : Fin n, (X i ω - p)| ∂P) ^ 2 ≤
        ∫ ω, (∑ i : Fin n, (X i ω - p)) ^ 2 ∂P := by
      simpa using hcs
    have hsq : (∫ ω, |∑ i : Fin n, (X i ω - p)| ∂P) ^ 2 ≤ (n : ℝ) * p * (1 - p) := by
      refine hsq1.trans_eq ?_
      rw [integral_sq_sum_sub_bernoulli hp0 hp1 hindep hX Finset.univ]
      simp [mul_assoc]
    exact Real.le_sqrt_of_sq_le hsq

private lemma le_bernoulli_sum_abs_sub_mean_of_large_var {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P)
    (hvar : 1 / 4 < (n : ℝ) * p * (1 - p)) :
    (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * p * (1 - p)) ≤
      ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P := by
  have hsum_eq : ∀ ω, ∑ i : Fin n, X i ω - (n : ℝ) * p = ∑ i : Fin n, (X i ω - p) := fun ω ↦ by
    simp [Finset.sum_sub_distrib]
  simp_rw [hsum_eq]
  set Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, (X i ω - p)
  have hZ2 : MemLp Z 2 P := memLp_sum_sub_of_hasLaw_bernoulli hp0 hp1 hX Finset.univ 2
  have hZ4 : Integrable (fun ω ↦ Z ω ^ 4) P := by
    refine (MemLp.of_bound (hZ2.aemeasurable.pow_const 4).aestronglyMeasurable
      ((n : ℝ) ^ 4) ?_).integrable one_le_two
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr
      fun i _ ↦ ae_abs_sub_le_one_of_hasLaw_bernoulli hp0 hp1 (hX i)] with ω hω
    have hZb : |Z ω| ≤ n := by
      calc
        |Z ω| ≤ ∑ i : Fin n, |X i ω - p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum hω
        _ = n := by simp
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hZb 4
  have hm := double_cauchy_schwarz_moment_bound hZ2 hZ4
  have hm2 : ∫ ω, Z ω ^ 2 ∂P = (n : ℝ) * p * (1 - p) := by
    simpa [Z, mul_assoc] using integral_sq_sum_sub_bernoulli hp0 hp1 hindep hX Finset.univ
  have hm4 : ∫ ω, Z ω ^ 4 ∂P ≤
      (n : ℝ) * p * (1 - p) + 3 * ((n : ℝ) * p * (1 - p)) ^ 2 := by
    simpa [Z, mul_assoc] using integral_pow_four_sum_sub_le hp0 hp1 hindep hX Finset.univ
  set s2 : ℝ := (n : ℝ) * p * (1 - p)
  set m1 : ℝ := ∫ ω, |Z ω| ∂P
  have hs2_pos : 0 < s2 := by linarith
  have hm4_7 : ∫ ω, Z ω ^ 4 ∂P ≤ 7 * s2 ^ 2 := by
    have h1 : s2 ≤ 4 * s2 ^ 2 := by nlinarith
    linarith
  have hpow4 : s2 ^ 4 ≤ m1 ^ 2 * s2 * (7 * s2 ^ 2) := by
    rw [hm2] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hm4_7 (mul_nonneg (sq_nonneg m1) hs2_pos.le))
  have hs2_le : s2 ≤ 9 * m1 ^ 2 := by
    have hs2_le7 : s2 ≤ 7 * m1 ^ 2 := by
      have hpos3 : 0 < s2 ^ 3 := pow_pos hs2_pos 3
      have hdiff : 0 ≤ (7 * m1 ^ 2 - s2) * s2 ^ 3 := by nlinarith
      linarith [nonneg_of_mul_nonneg_left hdiff hpos3]
    linarith [sq_nonneg m1]
  have hm1_nonneg : 0 ≤ m1 := integral_nonneg fun ω ↦ abs_nonneg (Z ω)
  have hsqrt : Real.sqrt s2 ≤ 3 * m1 := by
    calc
      Real.sqrt s2 ≤ Real.sqrt ((3 * m1) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [show (3 * m1) ^ 2 = 9 * m1 ^ 2 by ring])
      _ = 3 * m1 := Real.sqrt_sq (by positivity)
  linarith

private lemma le_bernoulli_sum_abs_sub_mean_of_small_var_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_half : p ≤ 1 / 2)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    (1 / 8 : ℝ) * min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p))) ≤
      ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P := by
  by_cases hvar : 1 / 4 < (n : ℝ) * p * (1 - p)
  · have hlarge := le_bernoulli_sum_abs_sub_mean_of_large_var hp0 hp1 hindep hX hvar
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((n : ℝ) * p * (1 - p)) := Real.sqrt_nonneg _
    calc
      (1 / 8 : ℝ) * min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p)))
        ≤ (1 / 8 : ℝ) * Real.sqrt ((n : ℝ) * p * (1 - p)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * p * (1 - p)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hsqrt_nonneg
      _ ≤ ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P := hlarge
  · push Not at hvar
    have hnp_le : (n : ℝ) * p ≤ 1 / 2 := by
      have h1p : 1 / 2 ≤ 1 - p := by linarith
      have hnp_nonneg : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0
      nlinarith
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - p) ^ n := by
      have hbern : 1 + (n : ℝ) * (-p) ≤ (1 + (-p)) ^ n :=
        one_add_mul_le_pow (by linarith : -2 ≤ -p) n
      have heq : (1 + (-p)) ^ n = (1 - p) ^ n := by ring_nf
      linarith
    let Y : Fin n → Ω → ℝ := fun i ↦ (hX i).aemeasurable.mk (X i)
    have hYm : ∀ i, Measurable (Y i) := fun i ↦ (hX i).aemeasurable.measurable_mk
    have hae : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).aemeasurable.ae_eq_mk
    let A : Set Ω := ⋂ i : Fin n, Y i ⁻¹' {0}
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iInter fun i ↦ hYm i (measurableSet_singleton 0)
    have hindY : iIndepFun Y P := hindep.congr hae
    have hPA_eq : P A = ∏ i : Fin n, P (Y i ⁻¹' {0}) :=
      hindY.meas_iInter fun i ↦ ⟨{0}, measurableSet_singleton 0, rfl⟩
    have hPi_eq : ∀ i : Fin n, P (Y i ⁻¹' {0}) = ENNReal.ofReal (1 - p) := fun i ↦ by
      have hcongr : P (Y i ⁻¹' {0}) = P {ω | X i ω = 0} :=
        measure_congr ((hae i).symm.mono fun ω hω ↦ by simp [hω])
      rw [hcongr]
      exact ((hX i).measure_eq (measurableSet_singleton 0)).trans
        (bernoulliMeasure_one_zero_apply_zero hp0 hp1)
    have hPA_real : P.real A = (1 - p) ^ n := by
      rw [measureReal_def, hPA_eq]
      simp_rw [hPi_eq]
      rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by linarith)]
      exact ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)
    have hint_abs : Integrable (fun ω ↦ |∑ i : Fin n, X i ω - (n : ℝ) * p|) P := by
      have hcongr : (fun ω ↦ |∑ i : Fin n, X i ω - (n : ℝ) * p|) =
          fun ω ↦ |∑ i : Fin n, (X i ω - p)| := by
        ext ω
        simp [Finset.sum_sub_distrib]
      rw [hcongr]
      exact (memLp_sum_sub_of_hasLaw_bernoulli hp0 hp1 hX Finset.univ 1).abs.integrable le_rfl
    have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = Y i ω := ae_all_iff.mpr hae
    have hae_ind : A.indicator (fun ω ↦ |∑ i : Fin n, X i ω - (n : ℝ) * p|) =ᵐ[P]
        A.indicator (fun _ ↦ (n : ℝ) * p) := by
      filter_upwards [hae_all] with ω hωXY
      by_cases hωA : ω ∈ A
      · have hX0 : ∀ i : Fin n, X i ω = 0 := fun i ↦ by
          rw [hωXY i]
          exact (Set.mem_iInter.mp hωA i : Y i ω = 0)
        simp [hωA, hX0, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0)]
      · simp [hωA]
    have hset_int : ∫ ω in A, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P =
        P.real A * ((n : ℝ) * p) := by
      rw [← integral_indicator hA_meas, integral_congr_ae hae_ind, integral_indicator hA_meas,
        setIntegral_const, smul_eq_mul]
    have hle_int : ∫ ω in A, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P ≤
        ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P :=
      setIntegral_le_integral hint_abs (ae_of_all _ fun ω ↦ abs_nonneg _)
    have hmin_le : min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p))) ≤
        2 * (n : ℝ) * p := by
      calc
        min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p)))
          ≤ 2 * (n : ℝ) * p * (1 - p) := min_le_left _ _
        _ ≤ 2 * (n : ℝ) * p * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (n : ℝ) * p := mul_one _
    have hlow : (1 / 2 : ℝ) * ((n : ℝ) * p) ≤ P.real A * ((n : ℝ) * p) := by
      rw [hPA_real]
      exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    have h18_le : (1 / 8 : ℝ) * (2 * (n : ℝ) * p) ≤ (1 / 2 : ℝ) * ((n : ℝ) * p) := by
      have hnp_nonneg : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0
      linarith
    linarith

/-- **Bobkov–Ledoux Bernoulli MAD full-range lower bound**: for all $n \ge 1$ and $p \in [0, 1]$,
$\frac{1}{8} \min\bigl(2 n p (1 - p), \sqrt{n p (1 - p)}\bigr) \le
\mathbb{E}\bigl[\bigl|\sum_{i=1}^n X_i - n p\bigr|\bigr]$. -/
theorem le_bernoulli_sum_abs_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (_hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P) :
    (1 / 8 : ℝ) * min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p))) ≤
      ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P := by
  rcases le_or_gt p (1 / 2) with hp_half | hp_half
  · exact le_bernoulli_sum_abs_sub_mean_of_small_var_half hp0 hp1 hp_half hindep hX
  · let Z : Fin n → Ω → ℝ := fun i ω ↦ 1 - X i ω
    have hindZ : iIndepFun Z P :=
      hindep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
    let q' : unitInterval := ⟨1 - p, ⟨by linarith, by linarith⟩⟩
    have hZ : ∀ i, HasLaw (Z i) (bernoulliMeasure (1 : ℝ) 0 q') P := fun i ↦ by
      have hZm : AEMeasurable (Z i) P :=
        (measurable_const.sub measurable_id).comp_aemeasurable (hX i).aemeasurable
      refine (hasLaw_bernoulliMeasure_iff_measureReal_eq hZm q'.2.1 q'.2.2).mpr ⟨?_, ?_⟩
      · have hset : {ω | Z i ω = 1} = {ω | X i ω = 0} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Z]
          constructor <;> intro h <;> linarith
        rw [hset]
        exact ((hX i).measureReal_eq (measurableSet_singleton 0)).trans
          (bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p, hp0, hp1⟩
            (measurableSet_singleton 0) (by norm_num) rfl)
      · have hset : {ω | Z i ω = 0} = {ω | X i ω = 1} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Z]
          constructor <;> intro h <;> linarith
        rw [hset]
        exact ((hX i).measureReal_eq (measurableSet_singleton 1)).trans
          ((bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, hp0, hp1⟩
            (measurableSet_singleton 1) rfl (by norm_num)).trans (by ring))
    have hlowZ := le_bernoulli_sum_abs_sub_mean_of_small_var_half
      q'.2.1 q'.2.2 (by linarith : 1 - p ≤ 1 / 2) hindZ hZ
    have heq_int : ∫ ω, |∑ i : Fin n, Z i ω - (n : ℝ) * (1 - p)| ∂P =
        ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hsub : ∑ i : Fin n, Z i ω - (n : ℝ) * (1 - p) =
          -(∑ i : Fin n, X i ω - (n : ℝ) * p) := by
        simp [Z, Finset.sum_sub_distrib]
        ring
      dsimp only
      rw [hsub, abs_neg]
    have heq_rhs : (n : ℝ) * (1 - p) * (1 - (1 - p)) = (n : ℝ) * p * (1 - p) := by ring
    have heq_rhs2 : 2 * (n : ℝ) * (1 - p) * (1 - (1 - p)) = 2 * (n : ℝ) * p * (1 - p) := by ring
    rw [heq_int, heq_rhs, heq_rhs2] at hlowZ
    exact hlowZ

/-- **Bobkov–Ledoux Bernoulli MAD interior lower bound**: for $n \ge 2$ and
$1/n \le p \le 1 - 1/n$, $\frac{1}{3} \sqrt{n p (1 - p)} \le
\mathbb{E}\bigl[\bigl|\sum_{i=1}^n X_i - n p\bigr|\bigr]$. -/
theorem le_bernoulli_sum_abs_sub_mean_interior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_low : 1 / (n : ℝ) ≤ p) (hp_high : p ≤ 1 - 1 / (n : ℝ))
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i)
      (bernoulliMeasure (1 : ℝ) 0
        ⟨p, le_trans (by positivity) hp_low,
          le_trans hp_high (sub_le_self 1 (by positivity))⟩) P) :
    (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * p * (1 - p)) ≤
      ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P := by
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_low
  have hp1 : p ≤ 1 := le_trans hp_high (sub_le_self 1 (by positivity))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod : 0 ≤ (p - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ) - p) :=
    mul_nonneg (sub_nonneg.mpr hp_low) (sub_nonneg.mpr hp_high)
  have hp1p : (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ≤ p * (1 - p) := by nlinarith
  have hvar : 1 / 4 < (n : ℝ) * p * (1 - p) := by
    have h1 : 1 - 1 / (n : ℝ) ≤ (n : ℝ) * (p * (1 - p)) := by
      calc
        1 - 1 / (n : ℝ) = (n : ℝ) * ((1 / (n : ℝ)) * (1 - 1 / (n : ℝ))) := by
          field_simp
        _ ≤ (n : ℝ) * (p * (1 - p)) := mul_le_mul_of_nonneg_left hp1p hn_pos.le
    have h2 : 1 / 2 ≤ 1 - 1 / (n : ℝ) := by
      have hinv : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      linarith
    linarith
  exact le_bernoulli_sum_abs_sub_mean_of_large_var hp0 hp1 hindep hX hvar

/-- `measureReal` formulation of `bernoulli_sum_abs_sub_mean_le`. -/
theorem bernoulli_sum_abs_sub_mean_le_of_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    (hX : ∀ i, P.real {ω | X i ω = 1} = p ∧ P.real {ω | X i ω = 0} = 1 - p) :
    ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P ≤
      min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p))) :=
  bernoulli_sum_abs_sub_mean_le hp0 hp1 hindep fun i ↦
    (hasLaw_bernoulliMeasure_iff_measureReal_eq (hXm i) hp0 hp1).mpr (hX i)

/-- `measureReal` formulation of `le_bernoulli_sum_abs_sub_mean`. -/
theorem le_bernoulli_sum_abs_sub_mean_of_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : Fin n → Ω → ℝ}
    (hXm : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    (hX : ∀ i, P.real {ω | X i ω = 1} = p ∧ P.real {ω | X i ω = 0} = 1 - p) :
    (1 / 8 : ℝ) * min (2 * (n : ℝ) * p * (1 - p)) (Real.sqrt ((n : ℝ) * p * (1 - p))) ≤
      ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P :=
  le_bernoulli_sum_abs_sub_mean hn hp0 hp1 hindep fun i ↦
    (hasLaw_bernoulliMeasure_iff_measureReal_eq (hXm i) hp0 hp1).mpr (hX i)

/-- `measureReal` formulation of `le_bernoulli_sum_abs_sub_mean_interior`. -/
theorem le_bernoulli_sum_abs_sub_mean_interior_of_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_low : 1 / (n : ℝ) ≤ p) (hp_high : p ≤ 1 - 1 / (n : ℝ))
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    (hX : ∀ i, P.real {ω | X i ω = 1} = p ∧ P.real {ω | X i ω = 0} = 1 - p) :
    (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * p * (1 - p)) ≤
      ∫ ω, |∑ i : Fin n, X i ω - (n : ℝ) * p| ∂P :=
  le_bernoulli_sum_abs_sub_mean_interior hn hp_low hp_high hindep fun i ↦
    (hasLaw_bernoulliMeasure_iff_measureReal_eq (hXm i)
      (le_trans (by positivity) hp_low)
      (le_trans hp_high (sub_le_self 1 (by positivity)))).mpr (hX i)

end ProbabilityTheory
