module

public import PaperLib.Probability.StochasticCalculus.DupireCalculus.Concatenation
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import Mathlib.Order.Interval.Set.ProjIcc

import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.PrefixSum

/-!
# Stopped Partitions and Föllmer Pathwise Quadratic Variation

Föllmer pathwise quadratic variation along a vanishing-mesh partition family `τ` of `[0, T]`
stopped at intermediate horizons `s ∈ [0, t]`:
1. **Stopped partitions (`stoppedPartition`)**: horizon truncation `i ↦ min (τ i) t`, monotonicity,
   mesh preservation, and nested-stopping composition.
2. **Föllmer quadratic variation (`HasFollmerQuadVar`)**: continuous quadratic-variation function
   `V` on `[0, t]`, vanishing at `0`, prefix-sum convergence, and monotonicity on `[0, t]`.
3. **Canonical Stieltjes extension and BV/transformation calculus**:
   `stieltjesOfContinuousMonotoneOn`, `HasFollmerQuadVar.stieltjesFunction`, two-way equivalence
   with `HasPathwiseQuadVarAlong`, vanishing quadratic variation for continuous BV paths, BV
   stability, `pathShiftRestrict`, and `pathTimeReverse`.

## Main declarations

* `ProbabilityTheory.stoppedPartition`, `ProbabilityTheory.HasFollmerQuadVar`,
  `ProbabilityTheory.stieltjesOfContinuousMonotoneOn`,
  `ProbabilityTheory.HasFollmerQuadVar.stieltjesFunction`.
* `ProbabilityTheory.HasFollmerQuadVar.eval_zero`,
  `ProbabilityTheory.HasFollmerQuadVar.tendsto_prefix_sum`,
  `ProbabilityTheory.HasFollmerQuadVar.monotoneOn`.
* `ProbabilityTheory.HasFollmerQuadVar.hasPathwiseQuadVarAlong_of_eqOn`,
  `ProbabilityTheory.HasFollmerQuadVar.hasPathwiseQuadVarAlong`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.hasFollmerQuadVar`.
* `ProbabilityTheory.hasFollmerQuadVar_of_boundedVariationOn`,
  `ProbabilityTheory.HasFollmerQuadVar.add_of_boundedVariationOn`,
  `ProbabilityTheory.HasFollmerQuadVar.pathShiftRestrict`,
  `ProbabilityTheory.HasFollmerQuadVar.pathTimeReverse`.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Stopped Partitions -/

section StoppedPartitions

/-- Truncating a partition `τ : Fin (M + 1) → ℝ` at horizon `t`: `i ↦ min (τ i) t`. -/
def stoppedPartition (t : ℝ) {M : ℕ} (τ : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i ↦ min (τ i) t

theorem stoppedPartition_def (t : ℝ) {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    stoppedPartition t τ = fun i ↦ min (τ i) t := by rfl

@[simp, grind =]
theorem stoppedPartition_apply (t : ℝ) {M : ℕ} (τ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    stoppedPartition t τ i = min (τ i) t := by rfl

theorem stoppedPartition_zero {t : ℝ} {M : ℕ} {τ : Fin (M + 1) → ℝ} (h0 : τ 0 ≤ t) :
    stoppedPartition t τ 0 = τ 0 := min_eq_left h0

theorem stoppedPartition_last {t : ℝ} {M : ℕ} {τ : Fin (M + 1) → ℝ} (ht : t ≤ τ (Fin.last M)) :
    stoppedPartition t τ (Fin.last M) = t := min_eq_right ht

theorem Monotone.stoppedPartition {t : ℝ} {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Monotone τ) :
    Monotone (ProbabilityTheory.stoppedPartition t τ) := fun _ _ h ↦ min_le_min_right t (hτ h)

theorem stoppedPartition_succ_sub_castSucc_le {t : ℝ} {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Monotone τ) (i : Fin M) :
    stoppedPartition t τ i.succ - stoppedPartition t τ i.castSucc ≤ τ i.succ - τ i.castSucc := by
  have := hτ (Fin.castSucc_le_succ i)
  simp only [stoppedPartition_apply, min_def]; split_ifs <;> linarith

theorem stoppedPartition_mesh_le {t δ : ℝ} {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Monotone τ)
    (hmesh : ∀ i : Fin M, τ i.succ - τ i.castSucc ≤ δ) (i : Fin M) :
    stoppedPartition t τ i.succ - stoppedPartition t τ i.castSucc ≤ δ :=
  (stoppedPartition_succ_sub_castSucc_le hτ i).trans (hmesh i)

@[simp]
theorem stoppedPartition_stoppedPartition (s t : ℝ) {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    stoppedPartition s (stoppedPartition t τ) = stoppedPartition (min s t) τ := by
  ext i; simp only [stoppedPartition_apply, min_assoc, min_comm t s]

theorem stoppedPartition_eq_self {t : ℝ} {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (ht : ∀ i, τ i ≤ t) : stoppedPartition t τ = τ := by ext i; exact min_eq_left (ht i)

end StoppedPartitions

/-! ### 2. Föllmer Quadratic Variation -/

section FollmerQuadVar

/-- Föllmer pathwise quadratic variation of `x` on `[0, t]` (`0 ≤ t ≤ T`) with continuous
quadratic-variation function `V` along a vanishing-mesh partition family `τ` of `[0, T]`. -/
def HasFollmerQuadVar (x V : ℝ → ℝ) (T t : ℝ) {κ : Type*} (l : Filter κ) {M : κ → ℕ}
    (τ : ∀ k, Fin (M k + 1) → ℝ) : Prop :=
  0 ≤ t ∧ t ≤ T ∧ ContinuousOn x (Icc 0 t) ∧ ContinuousOn V (Icc 0 t) ∧
    (∀ k, Monotone (τ k) ∧ τ k 0 = 0 ∧ τ k (Fin.last (M k)) = T) ∧
    (∃ δ : κ → ℝ, (∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k) ∧
      Tendsto δ l (𝓝 0)) ∧
    ∀ s ∈ Icc 0 t, Tendsto (fun k ↦ ∑ i : Fin (M k),
      (x (stoppedPartition s (τ k) i.succ) - x (stoppedPartition s (τ k) i.castSucc)) ^ 2)
      l (𝓝 (V s))

theorem hasFollmerQuadVar_iff (x V : ℝ → ℝ) (T t : ℝ) {κ : Type*} (l : Filter κ) {M : κ → ℕ}
    (τ : ∀ k, Fin (M k + 1) → ℝ) :
    HasFollmerQuadVar x V T t l τ ↔
      0 ≤ t ∧ t ≤ T ∧ ContinuousOn x (Icc 0 t) ∧ ContinuousOn V (Icc 0 t) ∧
        (∀ k, Monotone (τ k) ∧ τ k 0 = 0 ∧ τ k (Fin.last (M k)) = T) ∧
        (∃ δ : κ → ℝ, (∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k) ∧
          Tendsto δ l (𝓝 0)) ∧
        ∀ s ∈ Icc 0 t, Tendsto (fun k ↦ ∑ i : Fin (M k),
          (x (stoppedPartition s (τ k) i.succ) -
            x (stoppedPartition s (τ k) i.castSucc)) ^ 2) l (𝓝 (V s)) := by rfl

section FollmerProjections

variable {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*} {l : Filter κ} {M : κ → ℕ}
  {τ : ∀ k, Fin (M k + 1) → ℝ}

theorem HasFollmerQuadVar.nonneg (h : HasFollmerQuadVar x V T t l τ) : 0 ≤ t := h.1

theorem HasFollmerQuadVar.le_horizon (h : HasFollmerQuadVar x V T t l τ) : t ≤ T := h.2.1

theorem HasFollmerQuadVar.continuousOn_path (h : HasFollmerQuadVar x V T t l τ) :
    ContinuousOn x (Icc 0 t) := h.2.2.1

theorem HasFollmerQuadVar.continuousOn_quadVar (h : HasFollmerQuadVar x V T t l τ) :
    ContinuousOn V (Icc 0 t) := h.2.2.2.1

theorem HasFollmerQuadVar.monotone_partition (h : HasFollmerQuadVar x V T t l τ) (k : κ) :
    Monotone (τ k) := (h.2.2.2.2.1 k).1

theorem HasFollmerQuadVar.partition_zero (h : HasFollmerQuadVar x V T t l τ) (k : κ) :
    τ k 0 = 0 := (h.2.2.2.2.1 k).2.1

theorem HasFollmerQuadVar.partition_last (h : HasFollmerQuadVar x V T t l τ) (k : κ) :
    τ k (Fin.last (M k)) = T := (h.2.2.2.2.1 k).2.2

theorem HasFollmerQuadVar.exists_mesh_tendsto_zero (h : HasFollmerQuadVar x V T t l τ) :
    ∃ δ : κ → ℝ, (∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k) ∧
      Tendsto δ l (𝓝 0) := h.2.2.2.2.2.1

theorem HasFollmerQuadVar.tendsto_stoppedSum (h : HasFollmerQuadVar x V T t l τ) {s : ℝ}
    (hs : s ∈ Icc 0 t) : Tendsto (fun k ↦ ∑ i : Fin (M k), (x (stoppedPartition s (τ k) i.succ) -
      x (stoppedPartition s (τ k) i.castSucc)) ^ 2) l (𝓝 (V s)) := h.2.2.2.2.2.2 s hs

/-- Restriction of Föllmer quadratic variation to any subinterval `[0, s] ⊆ [0, t]`. -/
theorem HasFollmerQuadVar.mono {s : ℝ} (hs : s ∈ Icc 0 t)
    (h : HasFollmerQuadVar x V T t l τ) : HasFollmerQuadVar x V T s l τ :=
  ⟨hs.1, hs.2.trans h.le_horizon, h.continuousOn_path.mono (Icc_subset_Icc_right hs.2),
    h.continuousOn_quadVar.mono (Icc_subset_Icc_right hs.2), h.2.2.2.2.1,
    h.2.2.2.2.2.1, fun _ hr ↦ h.tendsto_stoppedSum ⟨hr.1, hr.2.trans hs.2⟩⟩

/-- At time `0`, a Föllmer quadratic-variation function vanishes (`V 0 = 0`). -/
theorem HasFollmerQuadVar.eval_zero [l.NeBot] (h : HasFollmerQuadVar x V T t l τ) :
    V 0 = 0 := by
  have h0 (k : κ) : ∑ i : Fin (M k), (x (stoppedPartition 0 (τ k) i.succ) -
      x (stoppedPartition 0 (τ k) i.castSucc)) ^ 2 = 0 := sum_eq_zero fun i _ ↦ by
    have hm (j : Fin (M k + 1)) := h.partition_zero k ▸ h.monotone_partition k (Fin.zero_le j)
    simp [stoppedPartition_apply, min_eq_right (hm i.succ), min_eq_right (hm i.castSucc)]
  exact tendsto_nhds_unique
    ((h.tendsto_stoppedSum (left_mem_Icc.mpr h.nonneg)).congr fun k ↦ h0 k) tendsto_const_nhds

end FollmerProjections

private lemma stoppedQuadSum_eq_prefix_add_straddle {x : ℝ → ℝ} {M : ℕ}
    {τ : Fin (M + 1) → ℝ} (hτ : Monotone τ) (s : ℝ) :
    (∑ i : Fin M,
        (x (stoppedPartition s τ i.succ) - x (stoppedPartition s τ i.castSucc)) ^ 2) =
      (∑ i : Fin M, if τ i.succ ≤ s then (x (τ i.succ) - x (τ i.castSucc)) ^ 2 else 0) +
      (∑ i : Fin M, if τ i.castSucc ≤ s ∧ s < τ i.succ then
        (x s - x (τ i.castSucc)) ^ 2 else 0) := by
  rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
  have := hτ (Fin.castSucc_le_succ i); simp only [stoppedPartition_apply, min_def]
  split_ifs <;> first | ring1 | grind

private lemma sq_sub_le_of_uc {x : ℝ → ℝ} {t ε η : ℝ} (hε : 0 ≤ ε)
    (huc : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, dist a b ≤ η → dist (x a) (x b) ≤ Real.sqrt ε)
    {a b : ℝ} (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) (hab : |a - b| ≤ η) :
    (x a - x b) ^ 2 ≤ ε :=
  (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.dist_eq] using huc a ha b hb (by rwa [Real.dist_eq])) 2).trans_eq
    (Real.sq_sqrt hε))

private lemma tendsto_straddle_sum_zero {κ : Type*} {l : Filter κ} {M : κ → ℕ}
    {σ : ∀ k, Fin (M k + 1) → ℝ} (hσ_mono : ∀ k, Monotone (σ k))
    {δ : κ → ℝ} (hδ : Tendsto δ l (𝓝 0)) (s : ℝ) {g : ∀ k, Fin (M k) → ℝ}
    (hg : ∀ ε > 0, ∃ η > 0, ∀ k, δ k < η → ∀ i : Fin (M k),
      σ k i.castSucc ≤ s → s < σ k i.succ → |g k i| ≤ ε) :
    Tendsto (fun k ↦ ∑ i : Fin (M k),
      if σ k i.castSucc ≤ s ∧ s < σ k i.succ then g k i else 0) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hbound⟩ := hg (ε / 2) (half_pos hε)
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hsum := sum_straddle_le (hσ_mono k)
    (w := fun i ↦ if σ k i.castSucc ≤ s ∧ s < σ k i.succ then |g k i| else 0)
    (half_pos hε).le (fun i ↦ by
      split_ifs with h
      exacts [⟨abs_nonneg _, hbound k hk i h.1 h.2⟩, ⟨le_rfl, (half_pos hε).le⟩]) s
  have hrew : (∑ i : Fin (M k), if σ k i.castSucc ≤ s ∧ s < σ k i.succ then
      if σ k i.castSucc ≤ s ∧ s < σ k i.succ then |g k i| else 0 else 0) =
      ∑ i : Fin (M k), if σ k i.castSucc ≤ s ∧ s < σ k i.succ then |g k i| else 0 :=
    sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  have habs : |∑ i : Fin (M k), if σ k i.castSucc ≤ s ∧ s < σ k i.succ then g k i else 0| ≤
      ∑ i : Fin (M k), if σ k i.castSucc ≤ s ∧ s < σ k i.succ then |g k i| else 0 :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)
  rw [Real.dist_eq, sub_zero]; linarith [hrew ▸ hsum]

private lemma tendsto_straddleQuadSum_zero {x : ℝ → ℝ} {t : ℝ}
    (hx_cont : ContinuousOn x (Icc 0 t)) {κ : Type*} {l : Filter κ} {M : κ → ℕ}
    {τ : ∀ k, Fin (M k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = 0)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Tendsto (fun k ↦ ∑ i : Fin (M k), if τ k i.castSucc ≤ s ∧ s < τ k i.succ then
      (x s - x (τ k i.castSucc)) ^ 2 else 0) l (𝓝 0) := by
  refine tendsto_straddle_sum_zero hτ_mono hδ s fun ε hε ↦ ?_
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨η, hη, fun k hk i h1 h2 ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_sub_le_of_uc hε.le huc hs ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le _), h1.trans hs.2⟩
    (by rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        exact (sub_le_sub_right h2.le _).trans ((hmesh k i).trans hk.le))

/-- Prefix-sum convergence from `HasFollmerQuadVar`. -/
theorem HasFollmerQuadVar.tendsto_prefix_sum {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*} {l : Filter κ}
    {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Tendsto (fun k ↦ ∑ i : Fin (M k),
      if τ k i.succ ≤ s then (x (τ k i.succ) - x (τ k i.castSucc)) ^ 2 else 0) l (𝓝 (V s)) := by
  obtain ⟨δ, hmesh, hδ⟩ := h.exists_mesh_tendsto_zero
  simpa using ((h.tendsto_stoppedSum hs).sub (tendsto_straddleQuadSum_zero h.continuousOn_path
    h.monotone_partition h.partition_zero hmesh hδ hs)).congr fun k ↦ by
      rw [stoppedQuadSum_eq_prefix_add_straddle (h.monotone_partition k) s, add_sub_cancel_right]

/-- Monotonicity of a Föllmer quadratic-variation function on `[0, t]`. -/
theorem HasFollmerQuadVar.monotoneOn {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*} {l : Filter κ}
    [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) : MonotoneOn V (Icc 0 t) := fun _ hs₁ _ hs₂ h₁₂ ↦
  le_of_tendsto_of_tendsto' (h.tendsto_prefix_sum hs₁) (h.tendsto_prefix_sum hs₂) fun _ ↦
    sum_le_sum fun _ _ ↦ by
      split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans h₁₂) h2, sq_nonneg _, le_rfl]

end FollmerQuadVar

/-! ### 3. Canonical Stieltjes Extension, `HasPathwiseQuadVarAlong`, and Path Operations -/

section FollmerStieltjesAndOperations

/-- Canonical `StieltjesFunction ℝ` extending a continuous monotone function `V` on `[0, t]`
constantly outside `[0, t]`. -/
def stieltjesOfContinuousMonotoneOn {t : ℝ} (ht : 0 ≤ t) (V : ℝ → ℝ)
    (hVc : ContinuousOn V (Icc 0 t)) (hVm : MonotoneOn V (Icc 0 t)) :
    StieltjesFunction ℝ where
  toFun r := V (projIcc 0 t ht r)
  mono' _ _ hxy := hVm (projIcc 0 t ht _).2 (projIcc 0 t ht _).2 (monotone_projIcc (h := ht) hxy)
  right_continuous' _ := ((continuousOn_iff_continuous_domRestrict.mp hVc).comp
    (continuous_projIcc (a := (0 : ℝ)) (b := t) (h := ht))).continuousAt.continuousWithinAt

theorem stieltjesOfContinuousMonotoneOn_def {t : ℝ} (ht : 0 ≤ t) (V : ℝ → ℝ)
    (hVc : ContinuousOn V (Icc 0 t)) (hVm : MonotoneOn V (Icc 0 t)) :
    (stieltjesOfContinuousMonotoneOn ht V hVc hVm : ℝ → ℝ) =
      fun r ↦ V (projIcc 0 t ht r) := by rfl

@[simp, grind =]
theorem stieltjesOfContinuousMonotoneOn_apply {t : ℝ} (ht : 0 ≤ t) (V : ℝ → ℝ)
    (hVc : ContinuousOn V (Icc 0 t)) (hVm : MonotoneOn V (Icc 0 t)) (r : ℝ) :
    stieltjesOfContinuousMonotoneOn ht V hVc hVm r = V (projIcc 0 t ht r) := by rfl

theorem stieltjesOfContinuousMonotoneOn_eqOn {t : ℝ} (ht : 0 ≤ t) (V : ℝ → ℝ)
    (hVc : ContinuousOn V (Icc 0 t)) (hVm : MonotoneOn V (Icc 0 t)) :
    EqOn (stieltjesOfContinuousMonotoneOn ht V hVc hVm) V (Icc 0 t) :=
  fun _ hr ↦ by rw [stieltjesOfContinuousMonotoneOn_apply, projIcc_of_mem ht hr]

/-- Canonical Stieltjes function associated with `HasFollmerQuadVar x V T t l τ`, agreeing with
`V` on `[0, t]`. -/
def HasFollmerQuadVar.stieltjesFunction {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*} {l : Filter κ}
    [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) : StieltjesFunction ℝ :=
  stieltjesOfContinuousMonotoneOn h.nonneg V h.continuousOn_quadVar h.monotoneOn

theorem HasFollmerQuadVar.stieltjesFunction_def {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) : h.stieltjesFunction =
      stieltjesOfContinuousMonotoneOn h.nonneg V h.continuousOn_quadVar h.monotoneOn := by rfl

@[simp, grind =]
theorem HasFollmerQuadVar.stieltjesFunction_apply {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) (r : ℝ) :
    h.stieltjesFunction r = V (projIcc 0 t h.nonneg r) := by rfl

theorem HasFollmerQuadVar.stieltjesFunction_eqOn {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) : EqOn h.stieltjesFunction V (Icc 0 t) :=
  stieltjesOfContinuousMonotoneOn_eqOn h.nonneg V h.continuousOn_quadVar h.monotoneOn

/-- Forward conversion from `HasFollmerQuadVar` to `HasPathwiseQuadVarAlong` for any
`StieltjesFunction ℝ` agreeing with `V` on `[0, t]`. -/
theorem HasFollmerQuadVar.hasPathwiseQuadVarAlong_of_eqOn {x V : ℝ → ℝ} {T t : ℝ}
    {κ : Type*} {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) (Vst : StieltjesFunction ℝ)
    (hVst : EqOn V Vst (Icc 0 t)) :
    HasPathwiseQuadVarAlong x Vst 0 t l (fun k ↦ stoppedPartition t (τ k)) := by
  obtain ⟨δ, hmesh, hδ⟩ := h.exists_mesh_tendsto_zero
  refine hasPathwiseQuadVarAlong_of_tendsto_prefix_sum h.nonneg h.continuousOn_path
    (h.continuousOn_quadVar.congr fun s hs ↦ (hVst hs).symm)
    (fun k ↦ Monotone.stoppedPartition (h.monotone_partition k))
    (fun k ↦ by rw [stoppedPartition_zero (h.partition_zero k ▸ h.nonneg), h.partition_zero k])
    (fun k ↦ stoppedPartition_last (h.partition_last k ▸ h.le_horizon))
    (fun k i ↦ stoppedPartition_mesh_le (h.monotone_partition k) (hmesh k) i) hδ fun s hs ↦ ?_
  rw [← hVst hs, ← hVst (left_mem_Icc.mpr h.nonneg), h.eval_zero, sub_zero]
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · exact (h.tendsto_stoppedSum hs).congr fun k ↦ sum_congr rfl fun i _ ↦
      (ite_eq_left_iff.mpr fun hc ↦ absurd (min_le_right _ _) hc).symm
  · refine (h.tendsto_prefix_sum hs).congr fun k ↦ sum_congr rfl fun i _ ↦ ?_
    by_cases hi : τ k i.succ ≤ s
    · simp only [hi, ↓reduceIte, stoppedPartition_apply, min_eq_left (hi.trans hs.2),
        min_eq_left (((h.monotone_partition k) (Fin.castSucc_le_succ i)).trans (hi.trans hs.2))]
    · have hi1 : ¬ stoppedPartition t (τ k) i.succ ≤ s := by
        rw [stoppedPartition_apply, min_le_iff]; push Not; exact ⟨lt_of_not_ge hi, hst⟩
      simp only [hi, hi1, ↓reduceIte]

/-- Forward conversion from `HasFollmerQuadVar` to `HasPathwiseQuadVarAlong` on
`h.stieltjesFunction`. -/
theorem HasFollmerQuadVar.hasPathwiseQuadVarAlong {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} [l.NeBot] {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) :
    HasPathwiseQuadVarAlong x h.stieltjesFunction 0 t l (fun k ↦ stoppedPartition t (τ k)) :=
  h.hasPathwiseQuadVarAlong_of_eqOn h.stieltjesFunction fun _ hs ↦
    (h.stieltjesFunction_eqOn hs).symm

/-- Converse conversion from `HasPathwiseQuadVarAlong` on `[0, t]` to `HasFollmerQuadVar`. -/
theorem HasPathwiseQuadVarAlong.hasFollmerQuadVar {x : ℝ → ℝ} {V : StieltjesFunction ℝ}
    {t : ℝ} (ht : 0 ≤ t) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hX : HasPathwiseQuadVarAlong x V 0 t l τ) :
    HasFollmerQuadVar x (fun s ↦ V s - V 0) t t l τ := by
  obtain ⟨hx_cont, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, _⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  refine ⟨ht, le_rfl, hx_cont, hV_cont.sub continuousOn_const,
    fun k ↦ ⟨hτ_mono k, hτ_zero k, hτ_last k⟩, ⟨δ, hmesh, hδ⟩, fun s hs ↦ ?_⟩
  simpa using ((hX.tendsto_prefix_sum hs).add (tendsto_straddleQuadSum_zero hx_cont
    hτ_mono hτ_zero hmesh hδ hs)).congr fun k ↦
      (stoppedQuadSum_eq_prefix_add_straddle (hτ_mono k) s).symm

/-- Every continuous function of bounded variation on `[0, t]` has zero Föllmer quadratic
variation along every vanishing-mesh partition family of `[0, T]`. -/
theorem hasFollmerQuadVar_of_boundedVariationOn {x : ℝ → ℝ} {T t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hx_cont : ContinuousOn x (Icc 0 t))
    (hx_bv : BoundedVariationOn x (Icc 0 t)) {κ : Type*} {l : Filter κ} {M : κ → ℕ}
    {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hτ : ∀ k, Monotone (τ k) ∧ τ k 0 = 0 ∧ τ k (Fin.last (M k)) = T)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (M k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) : HasFollmerQuadVar x 0 T t l τ :=
  ⟨ht, htT, hx_cont, continuousOn_const, hτ, ⟨δ, hmesh, hδ⟩, fun s hs ↦ by
    simpa only [covariationSum_self, Pi.zero_apply] using
      tendsto_covariationSum_self_of_boundedVariationOn (hx_cont.mono (Icc_subset_Icc_right hs.2))
        (hx_bv.mono (Icc_subset_Icc_right hs.2)) (fun k ↦ Monotone.stoppedPartition (hτ k).1)
        (fun k ↦ by rw [stoppedPartition_zero ((hτ k).2.1 ▸ hs.1), (hτ k).2.1])
        (fun k ↦ stoppedPartition_last ((hτ k).2.2 ▸ (hs.2.trans htT)))
        (fun k i ↦ stoppedPartition_mesh_le (hτ k).1 (hmesh k) i) hδ⟩

/-- Stability of Föllmer quadratic variation under adding a continuous bounded-variation
perturbation on `[0, t]`. -/
theorem HasFollmerQuadVar.add_of_boundedVariationOn {x a V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (hx : HasFollmerQuadVar x V T t l τ) (ha_cont : ContinuousOn a (Icc 0 t))
    (ha_bv : BoundedVariationOn a (Icc 0 t)) : HasFollmerQuadVar (x + a) V T t l τ := by
  obtain ⟨δ, hmesh, hδ⟩ := hx.exists_mesh_tendsto_zero
  refine ⟨hx.nonneg, hx.le_horizon, hx.continuousOn_path.add ha_cont, hx.continuousOn_quadVar,
    hx.2.2.2.2.1, ⟨δ, hmesh, hδ⟩, fun s hs ↦ ?_⟩
  have hz (k) : stoppedPartition s (τ k) 0 = 0 := by
    rw [stoppedPartition_zero (hx.partition_zero k ▸ hs.1), hx.partition_zero k]
  have hl (k) : stoppedPartition s (τ k) (Fin.last (M k)) = s :=
    stoppedPartition_last (hx.partition_last k ▸ (hs.2.trans hx.le_horizon))
  have haa := tendsto_covariationSum_self_of_boundedVariationOn
    (ha_cont.mono (Icc_subset_Icc_right hs.2)) (ha_bv.mono (Icc_subset_Icc_right hs.2))
    (fun k ↦ Monotone.stoppedPartition (hx.monotone_partition k)) hz hl
    (fun k i ↦ stoppedPartition_mesh_le (hx.monotone_partition k) (hmesh k) i) hδ
  have hxx := hx.tendsto_stoppedSum hs
  have hxa := tendsto_covariationSum_of_boundedVariationOn_right
    (ha_cont.mono (Icc_subset_Icc_right hs.2)) (ha_bv.mono (Icc_subset_Icc_right hs.2))
    (fun k ↦ Monotone.stoppedPartition (hx.monotone_partition k)) hz hl
    (fun k i ↦ stoppedPartition_mesh_le (hx.monotone_partition k) (hmesh k) i) hδ
    ⟨V s + 1, by filter_upwards [hxx.eventually (Iio_mem_nhds (lt_add_one (V s)))] with k hk
                 rw [covariationSum_self]; exact hk.le⟩
  have hcomb := (hxx.add (hxa.const_mul 2)).add haa
  rw [add_zero, mul_zero, add_zero] at hcomb
  refine hcomb.congr fun k ↦ ?_
  rw [covariationSum_self, covariationSum_def, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

private lemma shift_quadSum_term_eq {x : ℝ → ℝ} {a b s u : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) :
    (if b ≤ s + u then (x b - x a) ^ 2 else 0) - (if b ≤ s then (x b - x a) ^ 2 else 0) +
        (if a ≤ s ∧ s < b then (x (min b (s + u)) - x s) ^ 2 -
          (if b ≤ s + u then (x b - x a) ^ 2 else 0) else 0) +
        (if a ≤ s + u ∧ s + u < b then if s < a then (x (s + u) - x a) ^ 2 else 0 else 0) =
      (x (max (min b (s + u)) s) - x (max (min a (s + u)) s)) ^ 2 := by
  rcases le_or_gt b s with h | h <;> rcases le_or_gt b (s + u) with h1 | h1 <;>
    rcases le_or_gt a s with h2 | h2 <;> rcases le_or_gt a (s + u) with h3 | h3 <;>
    try (exfalso; linarith)
  all_goals simp only [min_def, max_def]; split_ifs <;> first | ring1 | grind

/-- Shifting a trajectory `x` at `s ∈ [0, t]` shifts its Föllmer quadratic variation `V` to
`u ↦ V (s + u) - V s` on `[0, t - s]`. -/
theorem HasFollmerQuadVar.pathShiftRestrict {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasFollmerQuadVar (ProbabilityTheory.pathShiftRestrict s x)
      (fun u ↦ V (s + u) - V s) (T - s) (t - s) l (fun k i ↦ max (τ k i - s) 0) := by
  obtain ⟨δ, hmesh, hδ⟩ := h.exists_mesh_tendsto_zero
  refine ⟨sub_nonneg.mpr hs.2, sub_le_sub_right h.le_horizon s,
    ProbabilityTheory.ContinuousOn.pathShiftRestrict
      (h.continuousOn_path.mono (Icc_subset_Icc hs.1 (by linarith))),
    ((ProbabilityTheory.ContinuousOn.pathShiftRestrict (h.continuousOn_quadVar.mono
      (Icc_subset_Icc hs.1 (by linarith)))).sub continuousOn_const).congr fun u _ ↦ by
        rw [Pi.sub_apply, pathShiftRestrict_apply],
    fun k ↦ ⟨fun _ _ hij ↦ max_le_max_right 0 (sub_le_sub_right (h.monotone_partition k hij) s),
      by dsimp only; rw [h.partition_zero k, zero_sub, max_eq_right (neg_nonpos.mpr hs.1)],
      by dsimp only; rw [h.partition_last k,
          max_eq_left (sub_nonneg.mpr (hs.2.trans h.le_horizon))]⟩,
    ⟨δ, fun k i ↦ le_trans (by
      rcases le_total (τ k i.succ - s) 0 with h1 | h1 <;>
        rcases le_total (τ k i.castSucc - s) 0 with h2 | h2 <;> simp [h1, h2] <;>
        linarith [h.monotone_partition k (Fin.castSucc_le_succ i)]) (hmesh k i), hδ⟩,
    fun u hu ↦ ?_⟩
  have hsu_mem : s + u ∈ Icc 0 t := ⟨add_nonneg hs.1 hu.1, add_le_of_le_sub_left hu.2⟩
  have hstr_s : Tendsto (fun k ↦ ∑ i : Fin (M k),
      if τ k i.castSucc ≤ s ∧ s < τ k i.succ then (x (min (τ k i.succ) (s + u)) - x s) ^ 2 -
        (if τ k i.succ ≤ s + u then (x (τ k i.succ) - x (τ k i.castSucc)) ^ 2 else 0)
      else 0) l (𝓝 0) := by
    refine tendsto_straddle_sum_zero h.monotone_partition hδ s fun ε hε ↦ ?_
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous h.continuousOn_path)
      (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
    refine ⟨η, hη, fun k hk i h1 h2 ↦ ?_⟩
    have h0i : 0 ≤ τ k i.castSucc := h.partition_zero k ▸ h.monotone_partition k (Fin.zero_le _)
    split_ifs with hsu
    · have hsucc : τ k i.succ ∈ Icc 0 t :=
        ⟨h0i.trans (h.monotone_partition k (Fin.castSucc_le_succ i)), hsu.trans hsu_mem.2⟩
      have ha1 := sq_sub_le_of_uc (half_pos hε).le huc hsucc hs (by
        rw [abs_of_nonneg (sub_nonneg.mpr h2.le)]; exact (sub_le_sub_left h1 _).trans
          ((hmesh k i).trans hk.le))
      have ha2 := sq_sub_le_of_uc (half_pos hε).le huc hsucc ⟨h0i, h1.trans hs.2⟩ (by
        rw [abs_of_nonneg (sub_nonneg.mpr (h.monotone_partition k (Fin.castSucc_le_succ i)))]
        exact (hmesh k i).trans hk.le)
      rw [min_eq_left hsu, abs_le]; constructor <;> linarith [sq_nonneg (x (τ k i.succ) - x s),
        sq_sub_le_of_uc (half_pos hε).le huc hsucc hs (by
          rw [abs_of_nonneg (sub_nonneg.mpr h2.le)]; exact (sub_le_sub_left h1 _).trans
            ((hmesh k i).trans hk.le)),
        sq_nonneg (x (τ k i.succ) - x (τ k i.castSucc))]
    · rw [min_eq_right (le_of_not_ge hsu), sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (sq_sub_le_of_uc (half_pos hε).le huc hsu_mem hs (by
        rw [add_sub_cancel_left, abs_of_nonneg hu.1]
        exact (by linarith [lt_of_not_ge hsu, h1] : u ≤ τ k i.succ - τ k i.castSucc).trans
          ((hmesh k i).trans hk.le))).trans (by linarith)
  have hstr_u : Tendsto (fun k ↦ ∑ i : Fin (M k),
      if τ k i.castSucc ≤ s + u ∧ s + u < τ k i.succ then
        if s < τ k i.castSucc then (x (s + u) - x (τ k i.castSucc)) ^ 2 else 0 else 0) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ sum_le_sum fun _ _ ↦ by split_ifs <;> simp [sq_nonneg])
      (tendsto_straddleQuadSum_zero h.continuousOn_path h.monotone_partition
        h.partition_zero hmesh hδ hsu_mem)
  have htot := (((h.tendsto_prefix_sum hsu_mem).sub (h.tendsto_prefix_sum hs)).add hstr_s).add
    hstr_u
  rw [add_zero, add_zero] at htot
  refine htot.congr fun k ↦ ?_
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hmin (a : ℝ) : s + min (max (a - s) 0) u = max (min a (s + u)) s := by
    simp only [min_def, max_def]; split_ifs <;> linarith [hu.1]
  simp only [pathShiftRestrict_apply, stoppedPartition_apply, hmin]
  exact shift_quadSum_term_eq (h.monotone_partition k (Fin.castSucc_le_succ i)) hu.1

private lemma rev_quadSum_term_eq {x : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b) :
    (x b - x a) ^ 2 - (x (min b r) - x (min a r)) ^ 2 +
        (if a ≤ r ∧ r < b then (x (max b r) - x (max a r)) ^ 2 -
          ((x b - x a) ^ 2 - (x (min b r) - x (min a r)) ^ 2) else 0) =
      (x (max b r) - x (max a r)) ^ 2 := by
  simp only [min_def, max_def]
  rcases le_or_gt b r with h1 | h1 <;> rcases le_or_gt a r with h2 | h2 <;>
    split_ifs <;> first | ring1 | grind

/-- Reversing time at horizon `t` transforms Föllmer quadratic variation `V` into
`u ↦ V t - V (t - u)` on `[0, t]`. -/
theorem HasFollmerQuadVar.pathTimeReverse {x V : ℝ → ℝ} {T t : ℝ} {κ : Type*}
    {l : Filter κ} {M : κ → ℕ} {τ : ∀ k, Fin (M k + 1) → ℝ}
    (h : HasFollmerQuadVar x V T t l τ) :
    HasFollmerQuadVar (ProbabilityTheory.pathTimeReverse t x)
      (fun u ↦ V t - V (t - u)) t t l
      (fun k i ↦ t - stoppedPartition t (τ k) (Fin.rev i)) := by
  obtain ⟨δ, hmesh, hδ⟩ := h.exists_mesh_tendsto_zero
  have hrev_c {n : ℕ} (i : Fin n) : Fin.rev i.castSucc = (Fin.rev i).succ := by
    ext; simp [Fin.val_rev]; omega
  have hrev_s {n : ℕ} (i : Fin n) : Fin.rev i.succ = (Fin.rev i).castSucc := by
    ext; simp [Fin.val_rev]
  let σ k := stoppedPartition t (τ k)
  refine ⟨h.nonneg, le_rfl, ProbabilityTheory.ContinuousOn.pathTimeReverse h.continuousOn_path,
    continuousOn_const.sub ((ProbabilityTheory.ContinuousOn.pathTimeReverse
      h.continuousOn_quadVar).congr fun u _ ↦ (pathTimeReverse_apply t V u).symm),
    fun k ↦ ⟨fun _ _ hij ↦ sub_le_sub_left
      (Monotone.stoppedPartition (h.monotone_partition k) (Fin.rev_le_rev.mpr hij)) t,
      by dsimp only; rw [Fin.rev_zero,
        stoppedPartition_last (h.partition_last k ▸ h.le_horizon), sub_self],
      by dsimp only; rw [Fin.rev_last,
        stoppedPartition_zero (h.partition_zero k ▸ h.nonneg), h.partition_zero k, sub_zero]⟩,
    ⟨δ, fun k i ↦ by
      have hm := stoppedPartition_mesh_le (t := t) (h.monotone_partition k) (hmesh k) (Fin.rev i)
      dsimp only [σ]; rw [hrev_c, hrev_s]; linarith, hδ⟩, fun u hu ↦ ?_⟩
  have htu_mem : t - u ∈ Icc 0 t := ⟨sub_nonneg.mpr hu.2, sub_le_self t hu.1⟩
  have herr : Tendsto (fun k ↦ ∑ j : Fin (M k),
      if σ k j.castSucc ≤ t - u ∧ t - u < σ k j.succ then
        (x (max (σ k j.succ) (t - u)) - x (max (σ k j.castSucc) (t - u))) ^ 2 -
          ((x (σ k j.succ) - x (σ k j.castSucc)) ^ 2 -
            (x (stoppedPartition (t - u) (τ k) j.succ) -
              x (stoppedPartition (t - u) (τ k) j.castSucc)) ^ 2) else 0) l (𝓝 0) := by
    refine tendsto_straddle_sum_zero
      (fun k ↦ Monotone.stoppedPartition (h.monotone_partition k)) hδ (t - u) fun ε hε ↦ ?_
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous h.continuousOn_path)
      (Real.sqrt (ε / 3)) (Real.sqrt_pos.mpr (by positivity))
    refine ⟨η, hη, fun k hk j h1 h2 ↦ ?_⟩
    have hσ_mem (m : Fin (M k + 1)) : σ k m ∈ Icc 0 t :=
      ⟨le_min (h.partition_zero k ▸ h.monotone_partition k (Fin.zero_le m)) h.nonneg,
        min_le_right _ _⟩
    have hm := (stoppedPartition_mesh_le (t := t) (h.monotone_partition k) (hmesh k) j).trans hk.le
    have hq1 := sq_sub_le_of_uc (by positivity) huc (hσ_mem j.succ) htu_mem
      (by rw [abs_of_nonneg (sub_nonneg.mpr h2.le)]; exact (sub_le_sub_left h1 _).trans hm)
    have hq2 := sq_sub_le_of_uc (by positivity) huc (hσ_mem j.succ) (hσ_mem j.castSucc)
      (by rw [abs_of_nonneg (sub_nonneg.mpr
        (Monotone.stoppedPartition (h.monotone_partition k) (Fin.castSucc_le_succ j)))]; exact hm)
    have hq3 := sq_sub_le_of_uc (by positivity) huc htu_mem (hσ_mem j.castSucc)
      (by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; exact (sub_le_sub_right h2.le _).trans hm)
    have hst1 : stoppedPartition (t - u) (τ k) j.succ = t - u := by
      rw [stoppedPartition_apply, min_eq_right (lt_min_iff.mp h2).1.le]
    have hst2 : stoppedPartition (t - u) (τ k) j.castSucc = σ k j.castSucc := by
      change min (τ k j.castSucc) (t - u) = σ k j.castSucc
      rw [← min_eq_right htu_mem.2, ← min_assoc]; exact min_eq_left h1
    rw [max_eq_left h2.le, max_eq_right h1, hst1, hst2, abs_le]
    constructor <;> linarith [sq_nonneg (x (σ k j.succ) - x (t - u)),
      sq_nonneg (x (σ k j.succ) - x (σ k j.castSucc)),
      sq_nonneg (x (t - u) - x (σ k j.castSucc))]
  have hlim := ((h.tendsto_stoppedSum (right_mem_Icc.mpr h.nonneg)).sub
    (h.tendsto_stoppedSum htu_mem)).add herr
  rw [add_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  have hrew : (∑ i : Fin (M k), (ProbabilityTheory.pathTimeReverse t x (stoppedPartition u
      (fun j ↦ t - σ k (Fin.rev j)) i.succ) - ProbabilityTheory.pathTimeReverse t x
        (stoppedPartition u (fun j ↦ t - σ k (Fin.rev j)) i.castSucc)) ^ 2) =
      ∑ j : Fin (M k), (x (max (σ k j.succ) (t - u)) - x (max (σ k j.castSucc) (t - u))) ^ 2 := by
    refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun i _ ↦ ?_
    have hmax (a : ℝ) : t - min (t - a) u = max a (t - u) := by
      simp only [min_def, max_def]; split_ifs <;> linarith
    simp only [pathTimeReverse_apply, stoppedPartition_apply, Fin.revPerm_apply, hrev_c, hrev_s,
      hmax]; exact sub_sq_comm _ _
  have hst (m : Fin (M k + 1)) : stoppedPartition (t - u) (τ k) m = min (σ k m) (t - u) := by
    simp only [σ, stoppedPartition_apply, min_assoc, min_eq_right htu_mem.2]
  rw [hrew, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [hst j.succ, hst j.castSucc]
  exact rev_quadSum_term_eq
    (Monotone.stoppedPartition (h.monotone_partition k) (Fin.castSucc_le_succ j))

end FollmerStieltjesAndOperations

end ProbabilityTheory

end
