module

public import PaperLib.Statistics.HighDimensional.PhaseSyncMinimax

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bernoulli Mask Layering, Inductive Prefix Bounds, and Exponential-Logarithmic Tail Bounds

Reusable probability and tail-bound tools for multi-stage (mask-layering) Bernoulli matrix
completion:

1. **Layering probability parameter bounds**: positivity, upper bound `< 1`, complement power
   identity `(1 - q) ^ L = 1 - p`, and lower bound `p / L ≤ q` for
   `q := 1 - (1 - p) ^ ((1 : ℝ) / L)`.
2. **Union of independent Bernoulli masks**: the entrywise logical OR of `L` independent
   `bernoulliMaskMeasure n₁ n₂ q` draws has law `bernoulliMaskMeasure n₁ n₂ p`.
3. **Inductive prefix failure bound on product measures**: `PaperLib.Optimization.maskFold`,
   `PaperLib.Optimization.GoodPrefix`, preservation of `Good` on good prefixes, and the inductive
   Markov union bound `PaperLib.Optimization.pi_measureReal_bad_inductive_le`.
4. **Exponential-logarithmic tail inequalities**: conversion between `exp (-k * log x)` and integer
   powers, and monotone `zpow` upper bounds for `exp (-c * log x)`, `x * exp (-c * log x)`, and
   `x ^ 2 * exp (-c * log x)`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.maskFold`, `PaperLib.Optimization.GoodPrefix`.

## Main results

- `PaperLib.Optimization.bernoulliLayerProb_pos`,
  `PaperLib.Optimization.bernoulliLayerProb_lt_one`,
  `PaperLib.Optimization.one_sub_bernoulliLayerProb_pow`,
  `PaperLib.Optimization.div_le_bernoulliLayerProb`.
- `PaperLib.Optimization.bernoulliMaskMeasure_union_eq`.
- `PaperLib.Optimization.good_maskFold_of_goodPrefix`,
  `PaperLib.Optimization.pi_measureReal_bad_inductive_le`.
- `PaperLib.Optimization.exp_neg_mul_log_eq_zpow`,
  `PaperLib.Optimization.mul_exp_neg_mul_log_eq_zpow`,
  `PaperLib.Optimization.exp_neg_mul_log_le_zpow`,
  `PaperLib.Optimization.mul_exp_neg_mul_log_le_zpow`,
  `PaperLib.Optimization.sq_mul_exp_neg_mul_log_le_zpow`.

## References

* David Gross, *Recovering low-rank matrices from few coefficients in any basis*,
  IEEE Trans. Inform. Theory 57 (2011), no. 3, 1548–1566, doi:10.1109/TIT.2011.2104999.
* Yudong Chen, *Incoherence-optimal matrix completion*, IEEE Trans. Inform. Theory 61 (2015),
  no. 5, 2909–2923, doi:10.1109/TIT.2015.2415195.
-/

public section

noncomputable section

open MeasureTheory Optimization ProbabilityTheory Set

namespace PaperLib.Optimization

/-! ### 1. Layering Probability Parameter Bounds -/

section LayerParameter

/-- For `1 ≤ L` and `p ∈ (0, 1)`, the per-layer probability `1 - (1 - p) ^ (1 / L)` is strictly
positive. -/
theorem bernoulliLayerProb_pos {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < 1 - (1 - p) ^ ((1 : ℝ) / L) := by
  have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp₁.le
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp₀
  have hL_pos : 0 < (1 : ℝ) / L := div_pos zero_lt_one (Nat.cast_pos.mpr hL)
  exact sub_pos.mpr (Real.rpow_lt_one h1p_nonneg h1p_lt hL_pos)

/-- For `1 ≤ L` and `p ∈ (0, 1)`, the per-layer probability `1 - (1 - p) ^ (1 / L)` is strictly
less than `1`. -/
theorem bernoulliLayerProb_lt_one {L : ℕ} (_hL : 1 ≤ L) {p : ℝ} (_hp₀ : 0 < p) (hp₁ : p < 1) :
    1 - (1 - p) ^ ((1 : ℝ) / L) < 1 := by
  have hpos : 0 < (1 - p) ^ ((1 : ℝ) / L) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hp₁) _
  linarith

/-- Complement power identity `(1 - (1 - (1 - p) ^ (1 / L))) ^ L = 1 - p`. -/
theorem one_sub_bernoulliLayerProb_pow {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (_hp₀ : 0 < p) (hp₁ : p < 1) :
    (1 - (1 - (1 - p) ^ ((1 : ℝ) / L))) ^ L = 1 - p := by
  have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp₁.le
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h1p_nonneg,
    one_div_mul_cancel hL_ne, Real.rpow_one]

/-- Bernoulli-inequality lower bound `p / L ≤ 1 - (1 - p) ^ (1 / L)` for `1 ≤ L` and
`p ∈ (0, 1)`. -/
theorem div_le_bernoulliLayerProb {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    p / (L : ℝ) ≤ 1 - (1 - p) ^ ((1 : ℝ) / L) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpL_le : p / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (hp₁.le.trans hL_ge)
  have hbern := one_add_mul_le_pow (a := -(p / (L : ℝ))) (by linarith) L
  have h1p_le : 1 - p ≤ (1 - p / (L : ℝ)) ^ L := by
    have heq : 1 + (L : ℝ) * -(p / (L : ℝ)) = 1 - p := by
      rw [mul_neg, mul_div_cancel₀ _ hL_pos.ne', sub_eq_add_neg]
    rw [heq] at hbern
    simpa [sub_eq_add_neg] using hbern
  have hrpow := Real.rpow_le_rpow (sub_nonneg.mpr hp₁.le) h1p_le (by positivity : 0 ≤ (1 : ℝ) / L)
  have hbase : 0 ≤ 1 - p / (L : ℝ) := sub_nonneg.mpr hpL_le
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, mul_one_div_cancel hL_ne, Real.rpow_one] at hrpow
  linarith

end LayerParameter

/-! ### 2. Entrywise Union of Independent Bernoulli Masks -/

section BernoulliUnion

private lemma bernoulli_any_true_map_eq {L : ℕ} (hL : 1 ≤ L) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    let q : ℝ := 1 - (1 - p) ^ ((1 : ℝ) / L)
    let qI : unitInterval :=
      ⟨q, ⟨(bernoulliLayerProb_pos hL hp₀ hp₁).le,
        (bernoulliLayerProb_lt_one hL hp₀ hp₁).le⟩⟩
    let pI : unitInterval := ⟨p, ⟨hp₀.le, hp₁.le⟩⟩
    (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.bernoulliMeasure true false qI).map
      (fun v : Fin L → Bool ↦ decide (∃ ℓ : Fin L, v ℓ = true)) =
      ProbabilityTheory.bernoulliMeasure true false pI := by
  intro q qI pI
  let f : (Fin L → Bool) → Bool := fun v ↦ decide (∃ ℓ : Fin L, v ℓ = true)
  let μL : Measure (Fin L → Bool) :=
    Measure.pi fun _ : Fin L ↦ ProbabilityTheory.bernoulliMeasure true false qI
  have hfalse : μL.map f {false} = ProbabilityTheory.bernoulliMeasure true false pI {false} := by
    have hpre : f ⁻¹' ({false} : Set Bool) = ({fun _ : Fin L ↦ false} : Set (Fin L → Bool)) := by
      ext v
      simp [f, funext_iff]
    rw [Measure.map_apply (measurable_of_finite f) (MeasurableSet.singleton false), hpre,
      Measure.pi_singleton]
    have hq_single : ProbabilityTheory.bernoulliMeasure true false qI {false} =
        ENNReal.ofReal (1 - q) := by
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem qI
        (MeasurableSet.singleton false) (by simp) (by simp)]
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
    simp only [hq_single, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr (bernoulliLayerProb_lt_one hL hp₀ hp₁).le),
      one_sub_bernoulliLayerProb_pow hL hp₀ hp₁]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem pI
      (MeasurableSet.singleton false) (by simp) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  refine Measure.ext_of_singleton fun b ↦ ?_
  cases b
  · exact hfalse
  · have : IsProbabilityMeasure (μL.map f) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite f).aemeasurable).mpr inferInstance
    have hcompl : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [hcompl, measure_compl (MeasurableSet.singleton false) (measure_ne_top _ _),
      measure_compl (MeasurableSet.singleton false) (measure_ne_top _ _),
      measure_univ, measure_univ, hfalse]

/-- The entrywise union (logical OR) of `L` independent `bernoulliMaskMeasure n₁ n₂ q` draws
with `q = 1 - (1 - p) ^ (1 / L)` has law `bernoulliMaskMeasure n₁ n₂ p`. -/
theorem bernoulliMaskMeasure_union_eq (n₁ n₂ L : ℕ) (hL : 1 ≤ L) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    let q : ℝ := 1 - (1 - p) ^ ((1 : ℝ) / L)
    have hq₀ : 0 ≤ q := (bernoulliLayerProb_pos hL hp₀ hp₁).le
    have hq₁ : q ≤ 1 := (bernoulliLayerProb_lt_one hL hp₀ hp₁).le
    (Measure.pi fun _ : Fin L ↦
        bernoulliMaskMeasure n₁ n₂ q hq₀ hq₁).map
      (fun masks ij ↦ decide (∃ ℓ : Fin L, masks ℓ ij = true)) =
      bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁.le := by
  intro q hq₀ hq₁
  let qI : unitInterval := ⟨q, ⟨hq₀, hq₁⟩⟩
  let pI : unitInterval := ⟨p, ⟨hp₀.le, hp₁.le⟩⟩
  let e := Equiv.piComm (fun (_ : Fin L) (_ : Fin n₁ × Fin n₂) ↦ Bool)
  let μ₁ : Measure (Fin L → Fin n₁ × Fin n₂ → Bool) :=
    Measure.pi fun _ : Fin L ↦ bernoulliMaskMeasure n₁ n₂ q hq₀ hq₁
  let μ₂ : Measure (Fin n₁ × Fin n₂ → Fin L → Bool) :=
    Measure.pi fun _ : Fin n₁ × Fin n₂ ↦
      Measure.pi fun _ : Fin L ↦ ProbabilityTheory.bernoulliMeasure true false qI
  have he_map : μ₁.map e = μ₂ := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply (measurable_of_finite e) (MeasurableSet.singleton x)]
    have hpre : e ⁻¹' ({x} : Set (Fin n₁ × Fin n₂ → Fin L → Bool)) = {e.symm x} := by
      ext y; simp [Equiv.eq_symm_apply]
    rw [hpre, Measure.pi_singleton, Measure.pi_singleton]
    simp only [bernoulliMaskMeasure_def, Measure.pi_singleton]
    rw [Finset.prod_comm]
    rfl
  have hcomp : (fun masks ij ↦ decide (∃ ℓ : Fin L, masks ℓ ij = true)) =
      (fun (v : Fin n₁ × Fin n₂ → Fin L → Bool) ij ↦ decide (∃ ℓ : Fin L, v ij ℓ = true)) ∘ e :=
    rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite e), he_map]
  have hpi : μ₂.map (fun v ij ↦ decide (∃ ℓ : Fin L, v ij ℓ = true)) =
      Measure.pi fun _ : Fin n₁ × Fin n₂ ↦
        (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.bernoulliMeasure true false qI).map
          (fun v : Fin L → Bool ↦ decide (∃ ℓ : Fin L, v ℓ = true)) :=
    Measure.pi_map_pi (f := fun (_ : Fin n₁ × Fin n₂) (v : Fin L → Bool) ↦
      decide (∃ ℓ : Fin L, v ℓ = true))
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  rw [hpi, bernoulliMaskMeasure_def]
  congr 1
  funext _
  exact bernoulli_any_true_map_eq hL hp₀ hp₁

end BernoulliUnion

/-! ### 3. Inductive Prefix Tail Bound on Finite Product Measures -/

section InductivePrefix

/-- Sequential left fold of `k` elements `Fin k → β` from initial state `init : α`. -/
@[expose]
def maskFold {α β : Type*} (step : α → β → α) (init : α) : ∀ k : ℕ, (Fin k → β) → α
  | 0, _ => init
  | k + 1, xs => step (maskFold step init k (fun i ↦ xs i.castSucc)) (xs (Fin.last k))

/-- Base case evaluation of `PaperLib.Optimization.maskFold` at length zero. -/
@[simp]
theorem maskFold_zero {α β : Type*} (step : α → β → α) (init : α) (xs : Fin 0 → β) :
    maskFold step init 0 xs = init := rfl

/-- Inductive evaluation of `PaperLib.Optimization.maskFold` at successor length `k + 1`. -/
@[simp]
theorem maskFold_succ {α β : Type*} (step : α → β → α) (init : α) (k : ℕ)
    (xs : Fin (k + 1) → β) :
    maskFold step init (k + 1) xs =
      step (maskFold step init k (fun i ↦ xs i.castSucc)) (xs (Fin.last k)) := rfl

/-- Predicate stating that `init` satisfies `Good` and every step `0, ..., k - 1` along
`xs : Fin k → β` satisfies `StepOK` at the intermediate state produced by `maskFold`. -/
@[expose]
def GoodPrefix {α β : Type*} (step : α → β → α) (Good : α → Prop)
    (StepOK : α → β → Prop) (init : α) : ∀ k : ℕ, (Fin k → β) → Prop
  | 0, _ => Good init
  | k + 1, xs =>
    GoodPrefix step Good StepOK init k (fun i ↦ xs i.castSucc) ∧
      StepOK (maskFold step init k (fun i ↦ xs i.castSucc)) (xs (Fin.last k))

/-- Base case characterization of `PaperLib.Optimization.GoodPrefix` at length zero. -/
@[simp]
theorem goodPrefix_zero {α β : Type*} (step : α → β → α) (Good : α → Prop)
    (StepOK : α → β → Prop) (init : α) (xs : Fin 0 → β) :
    GoodPrefix step Good StepOK init 0 xs ↔ Good init := Iff.rfl

/-- Inductive characterization of `PaperLib.Optimization.GoodPrefix` at successor length `k + 1`. -/
@[simp]
theorem goodPrefix_succ {α β : Type*} (step : α → β → α) (Good : α → Prop)
    (StepOK : α → β → Prop) (init : α) (k : ℕ) (xs : Fin (k + 1) → β) :
    GoodPrefix step Good StepOK init (k + 1) xs ↔
      GoodPrefix step Good StepOK init k (fun i ↦ xs i.castSucc) ∧
        StepOK (maskFold step init k (fun i ↦ xs i.castSucc)) (xs (Fin.last k)) :=
  Iff.rfl

/-- If `Good` holds initially and is preserved by `step` under `StepOK`, then any prefix
satisfying `GoodPrefix` produces a state satisfying `Good`. -/
theorem good_maskFold_of_goodPrefix {α β : Type*} {step : α → β → α}
    {Good : α → Prop} {StepOK : α → β → Prop} {init : α}
    (hinit : Good init) (hstep : ∀ a b, Good a → StepOK a b → Good (step a b))
    {k : ℕ} {xs : Fin k → β} (h : GoodPrefix step Good StepOK init k xs) :
    Good (maskFold step init k xs) := by
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
    rw [goodPrefix_succ] at h
    rw [maskFold_succ]
    exact hstep _ _ (ih h.1) h.2

/-- Inductive Markov union bound on a `k`-fold product measure: if `Good init`, `StepOK`
preserves `Good`, and from every `Good` state the single-step failure probability is at most `δ`,
then the failure probability of `GoodPrefix` over `k` independent steps is at most `k * δ`. -/
theorem pi_measureReal_bad_inductive_le {α β : Type*} [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] {μ : Measure β}
    [IsProbabilityMeasure μ]
    (step : α → β → α) (Good : α → Prop) (StepOK : α → β → Prop) (init : α)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hprob : ∀ a, Good a → μ.real {b | ¬ StepOK a b} ≤ δ)
    (hinit : Good init) (hstep : ∀ a b, Good a → StepOK a b → Good (step a b))
    (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ μ).real
      {xs : Fin k → β | ¬ GoodPrefix step Good StepOK init k xs} ≤ (k : ℝ) * δ := by
  induction k with
  | zero =>
    simp [hinit]
  | succ k ih =>
    let ν : Measure (Fin k → β) := Measure.pi fun _ : Fin k ↦ μ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ β) (Fin.last k)
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) (Fin.last k)
    let A : Set (β × (Fin k → β)) :=
      Set.univ ×ˢ {ys : Fin k → β | ¬ GoodPrefix step Good StepOK init k ys}
    let B : Set (β × (Fin k → β)) :=
      {p : β × (Fin k → β) |
        Good (maskFold step init k p.2) ∧ ¬ StepOK (maskFold step init k p.2) p.1}
    have hsub : {xs : Fin (k + 1) → β | ¬ GoodPrefix step Good StepOK init (k + 1) xs} ⊆
        e ⁻¹' (A ∪ B) := by
      intro xs hxs
      rw [mem_ofPred_eq, goodPrefix_succ, not_and_or] at hxs
      have he_eq : e xs = (xs (Fin.last k), fun i : Fin k ↦ xs i.castSucc) := by
        ext <;> simp [e, MeasurableEquiv.piFinSuccAbove]; rfl
      rw [mem_preimage, he_eq]
      rcases hxs with hbad | hstep_bad
      · exact Or.inl ⟨mem_univ _, hbad⟩
      · by_cases hpref : GoodPrefix step Good StepOK init k (fun i ↦ xs i.castSucc)
        · exact Or.inr ⟨good_maskFold_of_goodPrefix hinit hstep hpref, hstep_bad⟩
        · exact Or.inl ⟨mem_univ _, hpref⟩
    have hA_meas : MeasurableSet A := A.toFinite.measurableSet
    have hB_meas : MeasurableSet B := B.toFinite.measurableSet
    have hAB_meas : MeasurableSet (A ∪ B) := hA_meas.union hB_meas
    have hpre_eq : (Measure.pi fun _ : Fin (k + 1) ↦ μ).real (e ⁻¹' (A ∪ B)) =
        (μ.prod ν).real (A ∪ B) := by
      simp only [measureReal_def]
      rw [hmp.measure_preimage hAB_meas.nullMeasurableSet]
    have hA_eval : (μ.prod ν).real A =
        ν.real {ys : Fin k → β | ¬ GoodPrefix step Good StepOK init k ys} := by
      simp only [A, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
    have hB_eval : (μ.prod ν).real B ≤ δ := by
      have hB_le : (μ.prod ν) B ≤ ENNReal.ofReal δ := by
        rw [Measure.prod_apply_symm hB_meas]
        calc
          ∫⁻ ys : Fin k → β, μ ((fun b ↦ (b, ys)) ⁻¹' B) ∂ν
            ≤ ∫⁻ _ : Fin k → β, ENNReal.ofReal δ ∂ν := by
              refine lintegral_mono fun ys ↦ ?_
              by_cases hgood : Good (maskFold step init k ys)
              · have hslice : (fun b ↦ (b, ys)) ⁻¹' B =
                    {b | ¬ StepOK (maskFold step init k ys) b} := by
                  ext b; simp [B, hgood]
                rw [hslice]
                have hb := hprob (maskFold step init k ys) hgood
                rw [measureReal_def] at hb
                calc
                  μ {b | ¬ StepOK (maskFold step init k ys) b}
                    = ENNReal.ofReal (μ {b | ¬ StepOK (maskFold step init k ys) b}).toReal :=
                      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
                  _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hb
              · have hslice : (fun b ↦ (b, ys)) ⁻¹' B = ∅ := by
                  ext b; simp [B, hgood]
                simp [hslice]
          _ = ENNReal.ofReal δ := by simp [measure_univ]
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le).trans_eq (ENNReal.toReal_ofReal hδ)
    calc
      (Measure.pi fun _ : Fin (k + 1) ↦ μ).real
          {xs : Fin (k + 1) → β | ¬ GoodPrefix step Good StepOK init (k + 1) xs}
        ≤ (Measure.pi fun _ : Fin (k + 1) ↦ μ).real (e ⁻¹' (A ∪ B)) :=
          measureReal_mono hsub
      _ = (μ.prod ν).real (A ∪ B) := hpre_eq
      _ ≤ (μ.prod ν).real A + (μ.prod ν).real B := measureReal_union_le A B
      _ ≤ (k : ℝ) * δ + δ := add_le_add (hA_eval ▸ ih) hB_eval
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Concrete non-degenerate `Fin 2` witness exercising `PaperLib.Optimization.maskFold`,
`PaperLib.Optimization.GoodPrefix`, `PaperLib.Optimization.good_maskFold_of_goodPrefix`, and
`PaperLib.Optimization.pi_measureReal_bad_inductive_le`. -/
private theorem maskFold_fin2_witness :
    let step : ℕ → Bool → ℕ := fun a b ↦ if b then a + 1 else a
    let Good : ℕ → Prop := fun a ↦ a ≤ 1
    let StepOK : ℕ → Bool → Prop := fun a b ↦ b = false ∨ a = 0
    let μ : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
    GoodPrefix step Good StepOK 0 2 ![true, false] ∧
      maskFold step 0 2 ![true, false] = 1 ∧
      ¬ GoodPrefix step Good StepOK 0 2 ![true, true] ∧
      (Measure.pi fun _ : Fin 2 ↦ μ).real
        {xs : Fin 2 → Bool | ¬ GoodPrefix step Good StepOK 0 2 xs} ≤ (2 : ℝ) * (1 / 4 : ℝ) := by
  intro step Good StepOK μ
  have hinit : Good 0 := by decide
  have hstep : ∀ a b, Good a → StepOK a b → Good (step a b) := by
    intro a b ha hok
    cases b
    · simpa [step] using ha
    · rcases hok with hfalse | rfl
      · cases hfalse
      · simp [step, Good]
  have hprob : ∀ a, Good a → μ.real {b | ¬ StepOK a b} ≤ (1 / 4 : ℝ) := by
    intro a _
    have hsub : {b : Bool | ¬ StepOK a b} ⊆ ({true} : Set Bool) := by
      intro b hb
      cases b
      · simp [StepOK] at hb
      · simp
    calc
      μ.real {b | ¬ StepOK a b} ≤ μ.real ({true} : Set Bool) := measureReal_mono hsub
      _ = (1 / 4 : ℝ) := by
        rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
          (MeasurableSet.singleton true) (by simp) (by simp)]
  have hgood : GoodPrefix step Good StepOK 0 2 ![true, false] := by
    simp [GoodPrefix, maskFold, Good, StepOK, step]
  have hfold : maskFold step 0 2 ![true, false] = 1 := by
    simp [maskFold, step]
  have hbad : ¬ GoodPrefix step Good StepOK 0 2 ![true, true] := by
    simp [GoodPrefix, maskFold, StepOK, step]
  exact ⟨hgood, hfold, hbad,
    pi_measureReal_bad_inductive_le step Good StepOK 0 (by norm_num) hprob hinit hstep 2⟩

end InductivePrefix

/-! ### 4. Exponential-Logarithmic Tail Bounds -/

section ExponentialTail

/-- Exact conversion `exp (-k * log x) = x ^ (-k : ℤ)` for `0 < x` and `k : ℕ`. -/
theorem exp_neg_mul_log_eq_zpow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-(k : ℝ) * Real.log x) = x ^ (-(k : ℤ)) := by
  rw [show -(k : ℝ) * Real.log x = Real.log x * (-(k : ℝ)) from mul_comm _ _,
    ← Real.rpow_def_of_pos hx, show (-(k : ℝ)) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; rfl,
    Real.rpow_intCast]

/-- Exact conversion `x * exp (-k * log x) = x ^ (1 - k : ℤ)` for `0 < x` and `k : ℕ`. -/
theorem mul_exp_neg_mul_log_eq_zpow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x * Real.exp (-(k : ℝ) * Real.log x) = x ^ (1 - (k : ℤ)) := by
  rw [exp_neg_mul_log_eq_zpow hx k]
  calc
    x * x ^ (-(k : ℤ)) = x ^ (1 : ℤ) * x ^ (-(k : ℤ)) := by rw [zpow_one]
    _ = x ^ ((1 : ℤ) + -(k : ℤ)) := (zpow_add₀ hx.ne' 1 (-(k : ℤ))).symm
    _ = x ^ (1 - (k : ℤ)) := by rw [sub_eq_add_neg]

/-- Monotone bound `exp (-c * log x) ≤ x ^ m` for `1 ≤ x` and `-c ≤ m`. -/
theorem exp_neg_mul_log_le_zpow {x : ℝ} (hx : 1 ≤ x) {c : ℝ} {m : ℤ} (hm : -c ≤ (m : ℝ)) :
    Real.exp (-c * Real.log x) ≤ x ^ m := by
  have hx_pos : 0 < x := by linarith
  rw [mul_comm, ← Real.rpow_def_of_pos hx_pos, ← Real.rpow_intCast x m]
  exact Real.rpow_le_rpow_of_exponent_le hx hm

/-- Monotone bound `x * exp (-c * log x) ≤ x ^ m` for `1 ≤ x` and `1 - c ≤ m`. -/
theorem mul_exp_neg_mul_log_le_zpow {x : ℝ} (hx : 1 ≤ x) {c : ℝ} {m : ℤ}
    (hm : 1 - c ≤ (m : ℝ)) :
    x * Real.exp (-c * Real.log x) ≤ x ^ m := by
  have hx_pos : 0 < x := by linarith
  have hx_eq : x * Real.exp (-c * Real.log x) = x ^ (1 - c) := by
    calc
      x * Real.exp (-c * Real.log x) = x ^ (1 : ℝ) * x ^ (-c) := by
        rw [Real.rpow_one, mul_comm (-c), ← Real.rpow_def_of_pos hx_pos]
      _ = x ^ (1 + (-c)) := (Real.rpow_add hx_pos 1 (-c)).symm
      _ = x ^ (1 - c) := by ring_nf
  rw [hx_eq, ← Real.rpow_intCast x m]
  exact Real.rpow_le_rpow_of_exponent_le hx hm

/-- Monotone bound `x ^ 2 * exp (-c * log x) ≤ x ^ m` for `1 ≤ x` and `2 - c ≤ m`. -/
theorem sq_mul_exp_neg_mul_log_le_zpow {x : ℝ} (hx : 1 ≤ x) {c : ℝ} {m : ℤ}
    (hm : 2 - c ≤ (m : ℝ)) :
    x ^ 2 * Real.exp (-c * Real.log x) ≤ x ^ m := by
  have hx_pos : 0 < x := by linarith
  have hx_eq : x ^ 2 * Real.exp (-c * Real.log x) = x ^ (2 - c) := by
    calc
      x ^ 2 * Real.exp (-c * Real.log x) = x ^ (2 : ℝ) * x ^ (-c) := by
        rw [← Real.rpow_natCast x 2, mul_comm (-c), ← Real.rpow_def_of_pos hx_pos]
        norm_num
      _ = x ^ ((2 : ℝ) + (-c)) := (Real.rpow_add hx_pos 2 (-c)).symm
      _ = x ^ (2 - c) := by ring_nf
  rw [hx_eq, ← Real.rpow_intCast x m]
  exact Real.rpow_le_rpow_of_exponent_le hx hm

end ExponentialTail

end PaperLib.Optimization
