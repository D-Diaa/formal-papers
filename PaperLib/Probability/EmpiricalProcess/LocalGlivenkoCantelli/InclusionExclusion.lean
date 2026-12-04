module

public import PaperLib.Probability.Independence.BorelCantelli

/-!
# Inclusion–Exclusion Recursion and Independent Countable Unions

Recursive inclusion–exclusion functional `PaperLib.ProbabilityTheory.indepUnionAlpha` for
independent events, its closed-form complement-product identity, coordinatewise monotonicity and
$[0, 1]$ range containment, exact finite-prefix and countable-union infinite-product limits for
mutually independent measurable events on a probability space, and the divergent-series full-measure
corollary bridging directly to `PaperLib.Probability.Independence.BorelCantelli`.

## Main declarations

- `PaperLib.ProbabilityTheory.indepUnionAlpha`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_zero`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_succ`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_succ_eq_add_one_sub_mul`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_eq_one_sub_prod`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_mono`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_mem_Icc`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_nonneg`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_le_one`: inclusion–exclusion functional and algebraic
  API.
- `PaperLib.ProbabilityTheory.iIndepSet.measureReal_biUnion_range_succ_eq_indepUnionAlpha`,
  `PaperLib.ProbabilityTheory.iIndepSet.tendsto_indepUnionAlpha_measureReal_iUnion`,
  `PaperLib.ProbabilityTheory.iIndepSet.tendsto_one_sub_prod_measureReal_iUnion`,
  `PaperLib.ProbabilityTheory.iIndepSet.tendsto_prod_one_sub_measureReal_compl_iUnion`:
  finite-prefix identity and countable-union infinite-product limits for mutually independent
  events.
- `PaperLib.ProbabilityTheory.iIndepSet.tendsto_prod_one_sub_zero_of_not_summable`:
  divergent-series zero-limit characterization via
  `iIndepSet.measureReal_iUnion_eq_one_of_not_summable` and
  `iIndepSet.measure_iUnion_eq_one_of_not_summable`.
- `PaperLib.ProbabilityTheory.indepUnionAlpha_const`,
  `PaperLib.ProbabilityTheory.indepUnionAlpha_const_half`: closed-form evaluation on constant
  inputs.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Recursive Inclusion–Exclusion Functional `indepUnionAlpha` -/

section InclusionExclusionAlpha

/-- Recursive inclusion–exclusion functional $\alpha_N(x_0, \dots, x_N)$ computing the probability
of a finite union of $N + 1$ independent events with individual probabilities $x_0, \dots, x_N$. -/
def indepUnionAlpha : (N : ℕ) → (Fin (N + 1) → ℝ) → ℝ
  | 0, x => x 0
  | N + 1, x =>
      indepUnionAlpha N (fun i ↦ x i.castSucc) +
        x (Fin.last (N + 1)) * (1 - indepUnionAlpha N (fun i ↦ x i.castSucc))

@[simp, grind =] theorem indepUnionAlpha_zero (x : Fin 1 → ℝ) : indepUnionAlpha 0 x = x 0 := by rfl

@[simp, grind =] theorem indepUnionAlpha_succ (N : ℕ) (x : Fin (N + 2) → ℝ) :
    indepUnionAlpha (N + 1) x =
      indepUnionAlpha N (fun i ↦ x i.castSucc) +
        x (Fin.last (N + 1)) * (1 - indepUnionAlpha N (fun i ↦ x i.castSucc)) := by rfl

/-- Rearranged recursion
$\alpha_{N+1}(x) = x_{N+1} + (1 - x_{N+1}) \alpha_N(x_0, \dots, x_N)$. -/
theorem indepUnionAlpha_succ_eq_add_one_sub_mul (N : ℕ) (x : Fin (N + 2) → ℝ) :
    indepUnionAlpha (N + 1) x =
      x (Fin.last (N + 1)) +
        (1 - x (Fin.last (N + 1))) * indepUnionAlpha N (fun i ↦ x i.castSucc) := by
  rw [indepUnionAlpha_succ]; ring

/-- Closed-form complement-product identity $\alpha_N(x) = 1 - \prod_{i=0}^{N} (1 - x_i)$. -/
theorem indepUnionAlpha_eq_one_sub_prod (N : ℕ) (x : Fin (N + 1) → ℝ) :
    indepUnionAlpha N x = 1 - ∏ i : Fin (N + 1), (1 - x i) := by
  induction N with
  | zero => simp [indepUnionAlpha]
  | succ N ih =>
    rw [indepUnionAlpha_succ, ih]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    ring

/-- Coordinatewise monotonicity of `indepUnionAlpha` whenever $x_i \le y_i \le 1$. -/
theorem indepUnionAlpha_mono {N : ℕ} {x y : Fin (N + 1) → ℝ}
    (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1) :
    indepUnionAlpha N x ≤ indepUnionAlpha N y := by
  rw [indepUnionAlpha_eq_one_sub_prod, indepUnionAlpha_eq_one_sub_prod]
  have hprod : ∏ i : Fin (N + 1), (1 - y i) ≤ ∏ i : Fin (N + 1), (1 - x i) :=
    Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hy i))
      (fun i _ ↦ sub_le_sub_left (hxy i) 1)
  linarith

/-- Range containment: `indepUnionAlpha N x ∈ [0, 1]` whenever `∀ i, x i ∈ [0, 1]`. -/
theorem indepUnionAlpha_mem_Icc {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    indepUnionAlpha N x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [indepUnionAlpha_eq_one_sub_prod]
  have h0 : 0 ≤ ∏ i : Fin (N + 1), (1 - x i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx1 i)
  have h1 : ∏ i : Fin (N + 1), (1 - x i) ≤ 1 :=
    (Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hx1 i))
      (fun i _ ↦ show 1 - x i ≤ 1 by linarith [hx0 i])).trans_eq (by simp)
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `indepUnionAlpha N x` when every coordinate lies in $[0, 1]$. -/
theorem indepUnionAlpha_nonneg {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) : 0 ≤ indepUnionAlpha N x :=
  (indepUnionAlpha_mem_Icc hx0 hx1).1

/-- Upper bound `indepUnionAlpha N x ≤ 1` when every coordinate satisfies $x_i \le 1$. -/
theorem indepUnionAlpha_le_one {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx1 : ∀ i, x i ≤ 1) : indepUnionAlpha N x ≤ 1 := by
  rw [indepUnionAlpha_eq_one_sub_prod]
  have h0 : 0 ≤ ∏ i : Fin (N + 1), (1 - x i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx1 i)
  linarith

/-- Evaluation of `indepUnionAlpha` on a constant vector:
`indepUnionAlpha N (fun _ ↦ c) = 1 - (1 - c) ^ (N + 1)`. -/
theorem indepUnionAlpha_const (N : ℕ) (c : ℝ) :
    indepUnionAlpha N (fun _ : Fin (N + 1) ↦ c) = 1 - (1 - c) ^ (N + 1) := by
  rw [indepUnionAlpha_eq_one_sub_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Evaluation of `indepUnionAlpha` on the constant vector `1 / 2`:
`indepUnionAlpha N (fun _ ↦ 1 / 2) = 1 - (1 / 2) ^ (N + 1)`. -/
theorem indepUnionAlpha_const_half (N : ℕ) :
    indepUnionAlpha N (fun _ : Fin (N + 1) ↦ (1 / 2 : ℝ)) = 1 - (1 / 2 : ℝ) ^ (N + 1) := by
  rw [indepUnionAlpha_const]
  norm_num

end InclusionExclusionAlpha

/-! ### 2. Finite and Countable Independent Union Limits -/

section IndependentUnionLimits

private lemma tendsto_measureReal_biUnion_range {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ℕ → Set Ω) :
    Tendsto (fun N : ℕ ↦ μ.real (⋃ i ∈ Finset.range N, A i)) atTop
      (𝓝 (μ.real (⋃ i : ℕ, A i))) := by
  let B : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, A i
  have hmono : Monotone B := fun m n hmn ↦
    biUnion_subset_biUnion_left fun i hi ↦
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hmn)
  have hunion : (⋃ N : ℕ, B N) = ⋃ i : ℕ, A i := by
    ext ω
    simp only [B, mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, i, _, hω⟩ ↦ ⟨i, hω⟩,
      fun ⟨i, hω⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hω⟩⟩
  have hmeas : Tendsto (fun N : ℕ ↦ μ (B N)) atTop (𝓝 (μ (⋃ i : ℕ, A i))) := by
    simpa only [hunion, Function.comp_def] using MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have hcont : ContinuousAt ENNReal.toReal (μ (⋃ i : ℕ, A i)) :=
    ENNReal.continuousAt_toReal (measure_ne_top μ _)
  simpa only [Function.comp_def, measureReal_def] using hcont.tendsto.comp hmeas

/-- Finite-prefix identity bridging `indepUnionAlpha` and
`PaperLib.Probability.Independence.BorelCantelli` for mutually independent measurable events. -/
theorem iIndepSet.measureReal_biUnion_range_succ_eq_indepUnionAlpha {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (N : ℕ) (hA : ∀ i ≤ N, MeasurableSet (A i)) :
    μ.real (⋃ i ∈ Finset.range (N + 1), A i) =
      indepUnionAlpha N (fun i : Fin (N + 1) ↦ μ.real (A i)) := by
  rw [h_indep.measureReal_biUnion_range_eq_one_sub_prod (N + 1)
    (fun i hi ↦ hA i (Nat.lt_succ_iff.mp hi)), indepUnionAlpha_eq_one_sub_prod,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ 1 - μ.real (A i)) (N + 1)]

/-- Countable-union limit in terms of `indepUnionAlpha`: for mutually independent measurable
events $(A_i)_{i \in \mathbb{N}}$, the finite inclusion–exclusion values
`indepUnionAlpha N (fun i ↦ μ.real (A i))` converge to `μ.real (⋃ i, A i)`. -/
theorem iIndepSet.tendsto_indepUnionAlpha_measureReal_iUnion {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ℕ, MeasurableSet (A i)) :
    Tendsto (fun N : ℕ ↦ indepUnionAlpha N (fun i : Fin (N + 1) ↦ μ.real (A i))) atTop
      (𝓝 (μ.real (⋃ i : ℕ, A i))) := by
  have hlim : Tendsto (fun N : ℕ ↦ μ.real (⋃ i ∈ Finset.range (N + 1), A i)) atTop
      (𝓝 (μ.real (⋃ i : ℕ, A i))) :=
    (tendsto_measureReal_biUnion_range A).comp (tendsto_add_atTop_nat 1)
  exact hlim.congr fun N ↦
    iIndepSet.measureReal_biUnion_range_succ_eq_indepUnionAlpha h_indep N fun i _ ↦ hA i

/-- Countable-union infinite-product limit: for mutually independent measurable events
$(A_i)_{i \in \mathbb{N}}$, `1 - ∏ i ∈ Finset.range N, (1 - μ.real (A i))` converges to
`μ.real (⋃ i, A i)`. -/
theorem iIndepSet.tendsto_one_sub_prod_measureReal_iUnion {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ℕ, MeasurableSet (A i)) :
    Tendsto (fun N : ℕ ↦ 1 - ∏ i ∈ Finset.range N, (1 - μ.real (A i))) atTop
      (𝓝 (μ.real (⋃ i : ℕ, A i))) :=
  (tendsto_measureReal_biUnion_range A).congr fun N ↦
    h_indep.measureReal_biUnion_range_eq_one_sub_prod N fun i _ ↦ hA i

/-- Complementary infinite-product limit: for mutually independent measurable events
$(A_i)_{i \in \mathbb{N}}$, `∏ i ∈ Finset.range N, (1 - μ.real (A i))` converges to
`1 - μ.real (⋃ i, A i)`. -/
theorem iIndepSet.tendsto_prod_one_sub_measureReal_compl_iUnion {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ℕ, MeasurableSet (A i)) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N, (1 - μ.real (A i))) atTop
      (𝓝 (1 - μ.real (⋃ i : ℕ, A i))) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub
    (iIndepSet.tendsto_one_sub_prod_measureReal_iUnion h_indep hA)
  simpa only [sub_sub_cancel] using h

/-- Under a divergent probability sum `¬ Summable (fun i ↦ μ.real (A i))`, the complementary
partial products `∏ i ∈ Finset.range N, (1 - μ.real (A i))` converge to `0`. -/
theorem iIndepSet.tendsto_prod_one_sub_zero_of_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ℕ, MeasurableSet (A i))
    (h_div : ¬ Summable (fun i : ℕ ↦ μ.real (A i))) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N, (1 - μ.real (A i))) atTop (𝓝 0) := by
  simpa [h_indep.measureReal_iUnion_eq_one_of_not_summable hA h_div] using
    iIndepSet.tendsto_prod_one_sub_measureReal_compl_iUnion h_indep hA

end IndependentUnionLimits

end PaperLib.ProbabilityTheory
