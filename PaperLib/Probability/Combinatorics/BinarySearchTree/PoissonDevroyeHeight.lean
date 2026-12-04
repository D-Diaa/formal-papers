module

public import PaperLib.Probability.Combinatorics.BinarySearchTree.DevroyeHeight
public import PaperLib.Probability.Permuton.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poissonized Devroye Height Theorems for Binary Search Trees

Measurability and permutation law equivalence for atomless i.i.d. tuple binary search tree edge
height, Devroye's height theorem and `L^p` bounds on `m^n` and `m^ℕ`, canonical Poissonized sample
edge height `poissonSampleEdgeHeight` on `ℕ × (ℕ → ℝ)`, Poisson fiber-law identities, Poissonized
convergence in probability and `L^p`, and distributional `IdentDistrib` transfer theorems.

## Main declarations

- `ProbabilityTheory.measurable_edgeHeight_ofTuple`,
  `ProbabilityTheory.map_edgeHeight_ofTuple_pi_eq_uniformMeasure`,
  `ProbabilityTheory.identDistrib_edgeHeight_ofTuple_bstOfPerm`.
- `ProbabilityTheory.tendsto_pi_edgeHeight_ofTuple`,
  `ProbabilityTheory.exists_integral_rpow_edgeHeight_div_log_pi_le`,
  `ProbabilityTheory.tendsto_Lp_pi_edgeHeight_ofTuple`.
- `ProbabilityTheory.poissonSampleEdgeHeight`,
  `ProbabilityTheory.measurable_poissonSampleEdgeHeight`,
  `ProbabilityTheory.tendsto_poissonProd_edgeHeight_ofTuple`,
  `ProbabilityTheory.exists_integral_rpow_edgeHeight_div_log_poissonProd_le`,
  `ProbabilityTheory.tendsto_Lp_poissonProd_edgeHeight_ofTuple`.
- `ProbabilityTheory.tendsto_div_log_of_identDistrib_poissonSampleEdgeHeight`,
  `ProbabilityTheory.tendsto_Lp_div_log_of_identDistrib_poissonSampleEdgeHeight`,
  `ProbabilityTheory.exists_integral_rpow_div_log_le_of_identDistrib_poissonSampleEdgeHeight`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section TupleAndInfiniteProduct

/-- Borel measurability of `y ↦ (BinaryTree.ofTuple y).edgeHeight` on `Fin n → ℝ`. -/
theorem measurable_edgeHeight_ofTuple (n : ℕ) :
    Measurable fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).edgeHeight := by
  intro s _
  classical
  let p : (Fin n → ℝ) → (Fin n → Fin n → Bool) := fun y i j ↦ decide (y i < y j)
  have hp : ∀ M : Fin n → Fin n → Bool, MeasurableSet (p ⁻¹' {M}) := fun M ↦ by
    have heq : p ⁻¹' {M} = ⋂ (i : Fin n) (j : Fin n), {y | decide (y i < y j) = M i j} := by
      ext y; simp [p, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    cases M i j <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    exacts [(measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).compl,
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)]
  have hcongr : ∀ y₁ y₂ : Fin n → ℝ, p y₁ = p y₂ →
      (BinaryTree.ofTuple y₁).edgeHeight = (BinaryTree.ofTuple y₂).edgeHeight := fun y₁ y₂ h ↦ by
    have hsh := BinaryTree.map_unit_ofTuple_eq_of_lt_iff (y₁ := y₁) (y₂ := y₂) fun i j ↦
      decide_eq_decide.mp (congrFun (congrFun h i) j)
    simpa using congrArg BinaryTree.edgeHeight hsh
  have hpre : (fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).edgeHeight) ⁻¹' s =
      ⋃ (M : Fin n → Fin n → Bool)
        (_ : ∃ y₀, p y₀ = M ∧ (BinaryTree.ofTuple y₀).edgeHeight ∈ s), p ⁻¹' {M} := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨p y, ⟨y, rfl, hy⟩, rfl⟩,
      fun ⟨_, ⟨y₀, hy₀, hs₀⟩, hy⟩ ↦ hcongr y y₀ (hy.trans hy₀.symm) ▸ hs₀⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hp _

/-- Pushforward equality between `(ofTuple y).edgeHeight` under `m^n` and `(bstOfPerm σ).edgeHeight`
under `uniformMeasure`. -/
theorem map_edgeHeight_ofTuple_pi_eq_uniformMeasure (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ m).map (fun y ↦ (BinaryTree.ofTuple y).edgeHeight) =
      (Equiv.Perm.uniformMeasure (Fin n)).map (fun σ ↦ (bstOfPerm σ).edgeHeight) := by
  have hshape := map_shape_ofTuple_pi_eq_uniformMeasure m n
  have hm_eh : Measurable (BinaryTree.edgeHeight : BinaryTree Unit → ℕ) := fun _ _ ↦ trivial
  have h1 : (fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).edgeHeight) =
      BinaryTree.edgeHeight ∘ fun y ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ()) := by
    ext y; simp
  have h2 : (fun σ : Equiv.Perm (Fin n) ↦ (bstOfPerm σ).edgeHeight) =
      BinaryTree.edgeHeight ∘ fun σ ↦ (bstOfPerm σ).map (fun _ ↦ ()) := by
    ext σ; simp
  have hm_sh_y : Measurable fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ()) := by
    intro s _
    classical
    let p : (Fin n → ℝ) → (Fin n → Fin n → Bool) := fun y i j ↦ decide (y i < y j)
    have hp : ∀ M : Fin n → Fin n → Bool, MeasurableSet (p ⁻¹' {M}) := fun M ↦ by
      have heq : p ⁻¹' {M} = ⋂ (i : Fin n) (j : Fin n), {y | decide (y i < y j) = M i j} := by
        ext y; simp [p, funext_iff]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      cases M i j <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq]
      exacts [(measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).compl,
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)]
    have hpre : (fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ())) ⁻¹' s =
        ⋃ (M : Fin n → Fin n → Bool)
          (_ : ∃ y₀, p y₀ = M ∧ (BinaryTree.ofTuple y₀).map (fun _ ↦ ()) ∈ s), p ⁻¹' {M} := by
      ext y; simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
      refine ⟨fun hy ↦ ⟨p y, ⟨y, rfl, hy⟩, rfl⟩, fun ⟨_, ⟨y₀, hy₀, hs₀⟩, hy⟩ ↦ ?_⟩
      have heq := hy.trans hy₀.symm
      have hsh := BinaryTree.map_unit_ofTuple_eq_of_lt_iff (y₁ := y) (y₂ := y₀) fun i j ↦
        decide_eq_decide.mp (congrFun (congrFun heq i) j)
      exact hsh ▸ hs₀
    rw [hpre]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hp _
  rw [h1, h2, ← Measure.map_map hm_eh hm_sh_y,
    ← Measure.map_map hm_eh (measurable_of_countable _), hshape]

/-- Identical distribution between `(ofTuple y).edgeHeight` under `m^n` and
`(bstOfPerm σ).edgeHeight` under `uniformMeasure`. -/
theorem identDistrib_edgeHeight_ofTuple_bstOfPerm (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (n : ℕ) :
    IdentDistrib (fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).edgeHeight)
      (fun σ : Equiv.Perm (Fin n) ↦ (bstOfPerm σ).edgeHeight)
      (Measure.pi fun _ : Fin n ↦ m) (Equiv.Perm.uniformMeasure (Fin n)) :=
  ⟨(measurable_edgeHeight_ofTuple n).aemeasurable,
    (measurable_of_countable _).aemeasurable,
    map_edgeHeight_ofTuple_pi_eq_uniformMeasure m n⟩

/-- Lower Devroye convergence in probability under `m^n`. -/
theorem tendsto_pi_edgeHeight_ofTuple_lt (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ m).real
      {y | ((BinaryTree.ofTuple y).edgeHeight : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε})
      atTop (𝓝 0) := by
  refine (tendsto_uniformMeasure_edgeHeight_bstOfPerm_lt hε).congr fun n ↦ ?_
  have hid := identDistrib_edgeHeight_ofTuple_bstOfPerm m n
  let S : Set ℕ := {h : ℕ | (h : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε}
  simpa [S, Measure.real] using
    congrArg ENNReal.toReal (hid.measure_mem_eq (s := S) .of_discrete).symm

/-- Upper Devroye convergence in probability under `m^n`. -/
theorem tendsto_pi_edgeHeight_ofTuple_gt (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ m).real
      {y | devroyeConstant + ε < ((BinaryTree.ofTuple y).edgeHeight : ℝ) / Real.log (n : ℝ)})
      atTop (𝓝 0) := by
  refine (tendsto_uniformMeasure_real_edgeHeight_bstOfPerm_gt hε).congr fun n ↦ ?_
  have hid := identDistrib_edgeHeight_ofTuple_bstOfPerm m n
  let S : Set ℕ := {h : ℕ | devroyeConstant + ε < (h : ℝ) / Real.log (n : ℝ)}
  simpa [S, Measure.real] using
    congrArg ENNReal.toReal (hid.measure_mem_eq (s := S) .of_discrete).symm

/-- Two-sided Devroye convergence in probability under `m^n`. -/
theorem tendsto_pi_edgeHeight_ofTuple (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ m).real
      {y | ε < |((BinaryTree.ofTuple y).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant|})
      atTop (𝓝 0) := by
  refine (tendsto_uniformMeasure_edgeHeight_bstOfPerm hε).congr fun n ↦ ?_
  have hid := identDistrib_edgeHeight_ofTuple_bstOfPerm m n
  let S : Set ℕ := {h : ℕ | ε < |(h : ℝ) / Real.log (n : ℝ) - devroyeConstant|}
  simpa [S, Measure.real] using
    congrArg ENNReal.toReal (hid.measure_mem_eq (s := S) .of_discrete).symm

/-- Uniform `L^p` moment bound (`p > 0`, `n ≥ 2`) under `m^n`. -/
theorem exists_integral_rpow_edgeHeight_div_log_pi_le (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∫ y, (((BinaryTree.ofTuple y).edgeHeight : ℝ) / Real.log (n : ℝ)) ^ p
        ∂(Measure.pi fun _ : Fin n ↦ m) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_integral_rpow_edgeHeight_div_log_bstOfPerm_le hp
  refine ⟨C, hC_pos, fun n hn2 ↦ ?_⟩
  have hid := (identDistrib_edgeHeight_ofTuple_bstOfPerm m n).comp
    (measurable_of_countable fun h : ℕ ↦ ((h : ℝ) / Real.log (n : ℝ)) ^ p)
  exact hid.integral_eq.symm ▸ hC n hn2

/-- `L^p` convergence (`p ≥ 1`) under `m^n`. -/
theorem tendsto_Lp_pi_edgeHeight_ofTuple (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦
      ∫ y, |((BinaryTree.ofTuple y).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant| ^ p
        ∂(Measure.pi fun _ : Fin n ↦ m))
      atTop (𝓝 0) := by
  refine (tendsto_Lp_edgeHeight_bstOfPerm hp).congr fun n ↦ ?_
  have hid := (identDistrib_edgeHeight_ofTuple_bstOfPerm m n).comp
    (measurable_of_countable fun h : ℕ ↦ |(h : ℝ) / Real.log (n : ℝ) - devroyeConstant| ^ p)
  exact hid.integral_eq.symm

/-- Measure-preserving prefix projection `(ℕ → ℝ) → (Fin n → ℝ)` under `m^ℕ`. -/
theorem measurePreserving_restrict_fin_infinitePi (m : Measure ℝ) [IsProbabilityMeasure m]
    (n : ℕ) :
    MeasurePreserving (fun (y : ℕ → ℝ) (i : Fin n) ↦ y i.1)
      (Measure.infinitePi fun _ : ℕ ↦ m) (Measure.pi fun _ : Fin n ↦ m) := by
  let π_n : (ℕ → ℝ) → (Fin n → ℝ) := fun y i ↦ y i.1
  have hm : Measurable π_n := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hm, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  let F : Finset ℕ := Finset.range n
  let t' : ℕ → Set ℝ := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else Set.univ
  have hpre : π_n ⁻¹' Set.univ.pi t = Set.pi (F : Set ℕ) t' := by
    ext y
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, F, Finset.mem_range, t', π_n]
    refine ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩], fun h ⟨k, hk⟩ ↦ by simpa [hk] using h k hk⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk
    simp only [t', hk', ↓reduceDIte]
    exact ht _]
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t', i.2]

/-- Two-sided Devroye convergence in probability for finite prefixes under `m^ℕ`. -/
theorem tendsto_infinitePi_edgeHeight_ofTuple (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ m).real
      {y | ε < |((BinaryTree.ofTuple fun i : Fin n ↦ y i.1).edgeHeight : ℝ) /
        Real.log (n : ℝ) - devroyeConstant|})
      atTop (𝓝 0) := by
  refine (tendsto_pi_edgeHeight_ofTuple m hε).congr fun n ↦ ?_
  have hmp := measurePreserving_restrict_fin_infinitePi m n
  let S : Set (Fin n → ℝ) :=
    {z | ε < |((BinaryTree.ofTuple z).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant|}
  have hS : MeasurableSet S :=
    ((measurable_of_countable fun h : ℕ ↦
      |(h : ℝ) / Real.log (n : ℝ) - devroyeConstant|).comp (measurable_edgeHeight_ofTuple n))
      measurableSet_Ioi
  rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hS]
  rfl

/-- `L^p` Devroye convergence (`p ≥ 1`) for finite prefixes under `m^ℕ`. -/
theorem tendsto_Lp_infinitePi_edgeHeight_ofTuple (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦
      ∫ y, |((BinaryTree.ofTuple fun i : Fin n ↦ y i.1).edgeHeight : ℝ) /
        Real.log (n : ℝ) - devroyeConstant| ^ p
        ∂(Measure.infinitePi fun _ : ℕ ↦ m))
      atTop (𝓝 0) := by
  refine (tendsto_Lp_pi_edgeHeight_ofTuple m hp).congr fun n ↦ ?_
  have hmp := measurePreserving_restrict_fin_infinitePi m n
  let g : (Fin n → ℝ) → ℝ := fun z ↦
    |((BinaryTree.ofTuple z).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant| ^ p
  have hg : Measurable g :=
    (measurable_of_countable fun h : ℕ ↦
      |(h : ℝ) / Real.log (n : ℝ) - devroyeConstant| ^ p).comp (measurable_edgeHeight_ofTuple n)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

end TupleAndInfiniteProduct

section PoissonizedDevroye

private lemma probReal_le_one_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top μ _)).trans_eq probReal_univ

/-- Canonical Poissonized BST sample edge height `H_Po(k, y) = h(T(y_0, ..., y_{k-1}))`. -/
noncomputable def poissonSampleEdgeHeight (q : ℕ × (ℕ → ℝ)) : ℕ :=
  (BinaryTree.ofTuple fun i : Fin q.1 ↦ q.2 i.1).edgeHeight

theorem poissonSampleEdgeHeight_def :
    poissonSampleEdgeHeight =
      fun q : ℕ × (ℕ → ℝ) ↦ (BinaryTree.ofTuple fun i : Fin q.1 ↦ q.2 i.1).edgeHeight := rfl

@[simp]
theorem poissonSampleEdgeHeight_apply (q : ℕ × (ℕ → ℝ)) :
    poissonSampleEdgeHeight q = (BinaryTree.ofTuple fun i : Fin q.1 ↦ q.2 i.1).edgeHeight := rfl

/-- `poissonSampleEdgeHeight (k, y) ≤ k` for every sample `(k, y)`. -/
theorem poissonSampleEdgeHeight_le (q : ℕ × (ℕ → ℝ)) :
    poissonSampleEdgeHeight q ≤ q.1 := by
  rcases q with ⟨k, y⟩
  dsimp [poissonSampleEdgeHeight]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hne : BinaryTree.ofTuple (fun i : Fin k ↦ y i.1) ≠ .nil :=
      BinaryTree.ofTuple_eq_nil_iff.not.mpr hk.ne'
    exact (BinaryTree.edgeHeight_lt_numNodes hne).le.trans
      ((BinaryTree.numNodes_ofSeq_le _).trans_eq List.length_ofFn)

/-- Joint Borel measurability of `poissonSampleEdgeHeight` on `ℕ × (ℕ → ℝ)`. -/
theorem measurable_poissonSampleEdgeHeight : Measurable poissonSampleEdgeHeight := by
  intro s _
  have hpre : poissonSampleEdgeHeight ⁻¹' s =
      ⋃ k : ℕ, {k} ×ˢ
        {y : ℕ → ℝ | (BinaryTree.ofTuple fun i : Fin k ↦ y i.1).edgeHeight ∈ s} := by
    ext ⟨k, y⟩
    simp [poissonSampleEdgeHeight]
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ (MeasurableSet.singleton k).prod ?_
  exact ((measurable_edgeHeight_ofTuple k).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)) .of_discrete

private lemma fiber_map_poissonSampleEdgeHeight (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ m).map (fun y ↦ poissonSampleEdgeHeight (k, y)) =
      (Equiv.Perm.uniformMeasure (Fin k)).map (fun σ ↦ (bstOfPerm σ).edgeHeight) := by
  have hmp := measurePreserving_restrict_fin_infinitePi m k
  have hcomp : (fun y : ℕ → ℝ ↦ poissonSampleEdgeHeight (k, y)) =
      (fun z : Fin k → ℝ ↦ (BinaryTree.ofTuple z).edgeHeight) ∘
        fun (y : ℕ → ℝ) (i : Fin k) ↦ y i.1 := rfl
  rw [hcomp, ← Measure.map_map (measurable_edgeHeight_ofTuple k) hmp.measurable, hmp.map_eq,
    map_edgeHeight_ofTuple_pi_eq_uniformMeasure m k]

/-- Tonelli fiber-law identity for `lintegral` of `poissonSampleEdgeHeight`. -/
theorem lintegral_poissonSampleEdgeHeight (r : ℝ≥0) (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (f : ℕ → ℝ≥0∞) :
    ∫⁻ q, f (poissonSampleEdgeHeight q)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) =
      ∫⁻ k, (∫⁻ σ, f ((bstOfPerm σ).edgeHeight) ∂(Equiv.Perm.uniformMeasure (Fin k)))
        ∂(poissonMeasure r) := by
  have hm_f : Measurable (f ∘ poissonSampleEdgeHeight) :=
    (measurable_of_countable f).comp measurable_poissonSampleEdgeHeight
  change ∫⁻ q, (f ∘ poissonSampleEdgeHeight) q ∂_ = _
  rw [lintegral_prod _ hm_f.aemeasurable]
  refine lintegral_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hmap := fiber_map_poissonSampleEdgeHeight m k
  have hm_y : Measurable fun y : ℕ → ℝ ↦ poissonSampleEdgeHeight (k, y) :=
    measurable_poissonSampleEdgeHeight.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map (measurable_of_countable f) hm_y, hmap,
    lintegral_map (measurable_of_countable f) (measurable_of_countable _)]

/-- Real-measure fiber-law identity for `poissonSampleEdgeHeight ∈ S`. -/
theorem measureReal_poissonSampleEdgeHeight (r : ℝ≥0) (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (S : Set ℕ) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)).real
        {q | poissonSampleEdgeHeight q ∈ S} =
      ∫ k, (Equiv.Perm.uniformMeasure (Fin k)).real {σ | (bstOfPerm σ).edgeHeight ∈ S}
        ∂(poissonMeasure r) := by
  have hlin := lintegral_poissonSampleEdgeHeight r m (S.indicator 1)
  have hlhs : ∫⁻ q, S.indicator (1 : ℕ → ℝ≥0∞) (poissonSampleEdgeHeight q)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) =
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m))
        {q | poissonSampleEdgeHeight q ∈ S} := by
    change ∫⁻ q, (poissonSampleEdgeHeight ⁻¹' S).indicator (1 : ℕ × (ℕ → ℝ) → ℝ≥0∞) q ∂_ = _
    rw [lintegral_indicator_one (measurable_poissonSampleEdgeHeight .of_discrete)]
    rfl
  rw [hlhs] at hlin
  rw [measureReal_def, hlin]
  have hint : Integrable
      (fun k : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin k)).real {σ | (bstOfPerm σ).edgeHeight ∈ S})
      (poissonMeasure r) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact probReal_le_one_aux _ _)
  have hcongr : (∫⁻ k, ENNReal.ofReal
      ((Equiv.Perm.uniformMeasure (Fin k)).real {σ | (bstOfPerm σ).edgeHeight ∈ S})
      ∂poissonMeasure r) =
      ∫⁻ k, (∫⁻ σ, S.indicator 1 ((bstOfPerm σ).edgeHeight)
        ∂Equiv.Perm.uniformMeasure (Fin k)) ∂poissonMeasure r := by
    refine lintegral_congr fun k ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change _ = ∫⁻ σ, ((fun σ ↦ (bstOfPerm σ).edgeHeight) ⁻¹' S).indicator 1 σ ∂_
    rw [lintegral_indicator_one .of_discrete]
    rfl
  rw [← hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Fubini integrability criterion for `f ∘ poissonSampleEdgeHeight`. -/
theorem integrable_poissonSampleEdgeHeight_iff (r : ℝ≥0) (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (f : ℕ → ℝ) :
    Integrable (fun q ↦ f (poissonSampleEdgeHeight q))
        ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) ↔
      Integrable
        (fun k : ℕ ↦ ∫ σ, |f ((bstOfPerm σ).edgeHeight)| ∂(Equiv.Perm.uniformMeasure (Fin k)))
        (poissonMeasure r) := by
  have hm1 : AEStronglyMeasurable (fun q ↦ f (poissonSampleEdgeHeight q))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) :=
    ((measurable_of_countable f).comp measurable_poissonSampleEdgeHeight).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun k : ℕ ↦ ∫ σ, |f ((bstOfPerm σ).edgeHeight)| ∂(Equiv.Perm.uniformMeasure (Fin k)))
      (poissonMeasure r) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [Integrable, Integrable, and_iff_right hm1, and_iff_right hm2, hasFiniteIntegral_def,
    hasFiniteIntegral_def]
  have hlin := lintegral_poissonSampleEdgeHeight r m (fun h ↦ ‖f h‖ₑ)
  rw [hlin]
  refine Iff.of_eq (congrArg (· < ∞) (lintegral_congr fun k ↦ ?_))
  have hint_k : Integrable (fun σ : Equiv.Perm (Fin k) ↦ |f ((bstOfPerm σ).edgeHeight)|)
      (Equiv.Perm.uniformMeasure (Fin k)) := Equiv.Perm.integrable_uniformMeasure _
  have hnn : 0 ≤ ∫ σ, |f ((bstOfPerm σ).edgeHeight)| ∂Equiv.Perm.uniformMeasure (Fin k) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
    ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun σ ↦ Real.eNorm_eq_ofReal_abs _

/-- Fubini integration formula for `f ∘ poissonSampleEdgeHeight`. -/
theorem integral_poissonSampleEdgeHeight (r : ℝ≥0) (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {f : ℕ → ℝ}
    (hf : Integrable (fun q ↦ f (poissonSampleEdgeHeight q))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m))) :
    ∫ q, f (poissonSampleEdgeHeight q)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) =
      ∫ k, (∫ σ, f ((bstOfPerm σ).edgeHeight) ∂(Equiv.Perm.uniformMeasure (Fin k)))
        ∂(poissonMeasure r) := by
  rw [integral_prod _ hf]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hmap := fiber_map_poissonSampleEdgeHeight m k
  have hm_y : Measurable fun y : ℕ → ℝ ↦ poissonSampleEdgeHeight (k, y) :=
    measurable_poissonSampleEdgeHeight.comp (measurable_const.prodMk measurable_id)
  rw [← integral_map hm_y.aemeasurable (measurable_of_countable f).aestronglyMeasurable, hmap,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]

/-- Unconditional Fubini integration formula for nonnegative `f : ℕ → ℝ`. -/
theorem integral_poissonSampleEdgeHeight_of_nonneg (r : ℝ≥0) (m : Measure ℝ)
    [IsProbabilityMeasure m] [NullSingletonClass m] {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∫ q, f (poissonSampleEdgeHeight q)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) =
      ∫ k, (∫ σ, f ((bstOfPerm σ).edgeHeight) ∂(Equiv.Perm.uniformMeasure (Fin k)))
        ∂(poissonMeasure r) := by
  by_cases hint : Integrable (fun q ↦ f (poissonSampleEdgeHeight q))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m))
  · exact integral_poissonSampleEdgeHeight r m hint
  · have hint2 : ¬ Integrable
        (fun k : ℕ ↦ ∫ σ, f ((bstOfPerm σ).edgeHeight) ∂(Equiv.Perm.uniformMeasure (Fin k)))
        (poissonMeasure r) := by
      intro h2
      refine hint ((integrable_poissonSampleEdgeHeight_iff r m f).mpr ?_)
      refine h2.congr (Eventually.of_forall fun k ↦ ?_)
      exact integral_congr_ae (Eventually.of_forall fun σ ↦ (abs_of_nonneg (hf _)).symm)
    rw [integral_undef hint, integral_undef hint2]

/-- Poissonized Devroye convergence in probability along any filter `l` with `r i → ∞`. -/
theorem tendsto_poissonProd_edgeHeight_ofTuple {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0}
    (hr : Tendsto (fun i ↦ (r i : ℝ)) l atTop) (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ ((poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)).real
      {q | ε < |(poissonSampleEdgeHeight q : ℝ) / Real.log (r i : ℝ) - devroyeConstant|})
      l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hdev := tendsto_uniformMeasure_edgeHeight_bstOfPerm (ε := ε / 4) (by positivity)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hdev.eventually (gt_mem_nhds (half_pos hδ))))
  have hlog_atTop : Tendsto (fun i ↦ Real.log (r i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp hr
  have hlog_ge_ev : ∀ᶠ i in l, devroyeConstant * Real.log 2 / (ε / 2) < Real.log (r i : ℝ) :=
    hlog_atTop.eventually_gt_atTop _
  filter_upwards [hr.eventually_ge_atTop 4, hr.eventually_ge_atTop (2 * (K₁ : ℝ)),
    hr.eventually_gt_atTop (8 / δ), hlog_ge_ev] with i hr4 hr2K hr8 hlog_bd
  let R : ℝ := (r i : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by dsimp [R]; linarith)
  have hlog_err : devroyeConstant * Real.log 2 / Real.log R < ε / 2 := by
    rw [div_lt_iff₀ hlogR_pos]
    have := (div_lt_iff₀ (half_pos hε)).mp hlog_bd
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change ((poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)).real
    {q | poissonSampleEdgeHeight q ∈ {h : ℕ | ε < |(h : ℝ) / Real.log R - devroyeConstant|}} < δ
  rw [measureReal_poissonSampleEdgeHeight (r i) m
    {h : ℕ | ε < |(h : ℝ) / Real.log R - devroyeConstant|}]
  let g (k : ℕ) : ℝ :=
    (Equiv.Perm.uniformMeasure (Fin k)).real
      {σ | ε < |((bstOfPerm σ).edgeHeight : ℝ) / Real.log R - devroyeConstant|}
  let tailSet : Set ℕ := {k : ℕ | R / 2 ≤ |(k : ℝ) - R|}
  have hg_bound : ∀ k : ℕ, g k ≤ δ / 2 + tailSet.indicator 1 k := by
    intro k
    by_cases hk : k ∈ tailSet
    · rw [indicator_of_mem hk, Pi.one_apply]
      have hg1 : g k ≤ 1 := probReal_le_one_aux _ _
      linarith
    · rw [indicator_of_notMem hk, add_zero]
      have hk_conc : |(k : ℝ) - R| < R / 2 := not_le.mp hk
      have hk_lo : R / 2 < (k : ℝ) := by linarith [(abs_lt.mp hk_conc).1]
      have hk_hi : (k : ℝ) < 3 * R / 2 := by linarith [(abs_lt.mp hk_conc).2]
      have hk_ge_K₁ : K₁ ≤ k := by
        have : (K₁ : ℝ) < (k : ℝ) := by dsimp [R] at hk_lo; linarith
        exact Nat.le_of_lt (Nat.cast_lt.mp this)
      have hk2 : 2 ≤ k := (hK₁ k hk_ge_K₁).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlog_diff : |Real.log (k : ℝ) - Real.log R| ≤ Real.log 2 := by
        rw [← Real.log_div hk_pos.ne' hR_pos.ne', abs_le]
        have hlo : (2 : ℝ)⁻¹ < (k : ℝ) / R := by rw [lt_div_iff₀ hR_pos]; linarith
        have hhi : (k : ℝ) / R < 2 := by rw [div_lt_iff₀ hR_pos]; linarith
        refine ⟨?_, (Real.log_le_log (div_pos hk_pos hR_pos) hhi.le)⟩
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) hlo.le
      have hrat_sub1 : |Real.log (k : ℝ) / Real.log R - 1| ≤ Real.log 2 / Real.log R := by
        have : Real.log (k : ℝ) / Real.log R - 1 =
            (Real.log (k : ℝ) - Real.log R) / Real.log R := by
          field_simp [hlogR_pos.ne']
        rw [this, abs_div, abs_of_pos hlogR_pos]
        exact div_le_div_of_nonneg_right hlog_diff hlogR_pos.le
      have hrat_le2 : Real.log (k : ℝ) / Real.log R ≤ 2 := by
        have hlogR_ge2 : Real.log 2 ≤ Real.log R :=
          Real.log_le_log zero_lt_two (by dsimp [R]; linarith)
        have h1 : Real.log 2 / Real.log R ≤ 1 := (div_le_one hlogR_pos).mpr hlogR_ge2
        linarith [(abs_le.mp hrat_sub1).2]
      have hsub_ev :
          {σ : Equiv.Perm (Fin k) |
            ε < |((bstOfPerm σ).edgeHeight : ℝ) / Real.log R - devroyeConstant|} ⊆
          {σ | ε / 4 < |((bstOfPerm σ).edgeHeight : ℝ) / Real.log (k : ℝ) - devroyeConstant|} := by
        intro σ hσ
        simp only [mem_ofPred] at hσ ⊢
        let H := ((bstOfPerm σ).edgeHeight : ℝ)
        have hid_alg : H / Real.log R - devroyeConstant =
            (H / Real.log (k : ℝ) - devroyeConstant) * (Real.log (k : ℝ) / Real.log R) +
              devroyeConstant * (Real.log (k : ℝ) / Real.log R - 1) := by
          field_simp [hlogR_pos.ne', hlogk_pos.ne']; ring
        have htri : |H / Real.log R - devroyeConstant| ≤
            |H / Real.log (k : ℝ) - devroyeConstant| * 2 + ε / 2 := by
          rw [hid_alg]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (div_pos hlogk_pos hlogR_pos)]
            exact mul_le_mul_of_nonneg_left hrat_le2 (abs_nonneg _)
          · rw [abs_mul, abs_of_pos devroyeConstant_pos]
            have := mul_le_mul_of_nonneg_left hrat_sub1 devroyeConstant_pos.le
            linarith [show devroyeConstant * (Real.log 2 / Real.log R) =
              devroyeConstant * Real.log 2 / Real.log R by ring]
        linarith
      exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans (hK₁ k hk_ge_K₁).2.le
  have hint_g : Integrable g (poissonMeasure (r i)) :=
    Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact probReal_le_one_aux _ _)
  have hint_ind : Integrable (tailSet.indicator (1 : ℕ → ℝ)) (poissonMeasure (r i)) :=
    (integrable_indicator_iff .of_discrete).mpr (integrableOn_const (hs := measure_ne_top _ _))
  have hint_rhs : Integrable (fun k : ℕ ↦ δ / 2 + tailSet.indicator 1 k) (poissonMeasure (r i)) :=
    (integrable_const (δ / 2)).add hint_ind
  have hle_int : ∫ k, g k ∂(poissonMeasure (r i)) ≤
      δ / 2 + (poissonMeasure (r i)).real tailSet :=
    (integral_mono hint_g hint_rhs hg_bound).trans_eq (by
      rw [integral_add (integrable_const (δ / 2)) hint_ind,
        integral_const, probReal_univ, one_smul, integral_indicator_one .of_discrete])
  -- Chebyshev bound on Poisson(r i)
  have hcheb : (poissonMeasure (r i)).real tailSet ≤ 4 / R := by
    have hmean := TauCeti.Probability.integral_natCast_poissonMeasure (r i)
    have hvar := TauCeti.Probability.variance_natCast_poissonMeasure (r i)
    have hmem2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure (r i)) := by
      have hm := TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r i) 2
      exact (memLp_map_measure_iff hm.aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mp hm
    have hmarkov : (R / 2) ^ 2 * (poissonMeasure (r i)).real tailSet ≤
        ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure (r i)) := by
      rw [ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable, hmean]
      have hpt_sq : ∀ k : ℕ,
          (R / 2) ^ 2 * tailSet.indicator (1 : ℕ → ℝ) k ≤ ((k : ℝ) - R) ^ 2 := by
        intro k
        by_cases hk : k ∈ tailSet
        · rw [indicator_of_mem hk, Pi.one_apply, mul_one, ← sq_abs ((k : ℝ) - R)]
          exact pow_le_pow_left₀ (by positivity) hk 2
        · rw [indicator_of_notMem hk, mul_zero]; exact sq_nonneg _
      have hint_sq : Integrable (fun k : ℕ ↦ ((k : ℝ) - R) ^ 2) (poissonMeasure (r i)) :=
        (hmem2.sub (memLp_const R)).integrable_sq
      calc (R / 2) ^ 2 * (poissonMeasure (r i)).real tailSet
          = ∫ k, (R / 2) ^ 2 * tailSet.indicator (1 : ℕ → ℝ) k ∂(poissonMeasure (r i)) := by
            rw [integral_const_mul, integral_indicator_one .of_discrete]
        _ ≤ ∫ k, ((k : ℝ) - R) ^ 2 ∂(poissonMeasure (r i)) :=
            integral_mono (((integrable_const _).indicator .of_discrete).const_mul _)
              hint_sq hpt_sq
    rw [hvar] at hmarkov
    rw [le_div_iff₀ hR_pos]
    have : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
    nlinarith
  have h4R : 4 / R < δ / 2 := by
    rw [div_lt_iff₀ hR_pos]
    have := (div_lt_iff₀ hδ).mp hr8
    linarith
  change ∫ k, g k ∂(poissonMeasure (r i)) < δ
  linarith

/-- Uniform `L^p` moment bound (`p > 0`, `r ≥ 2`) under `Poisson(r) ⊗ m^ℕ`. -/
theorem exists_integral_rpow_edgeHeight_div_log_poissonProd_le (m : Measure ℝ)
    [IsProbabilityMeasure m] [NullSingletonClass m] {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ r : ℝ≥0, 2 ≤ (r : ℝ) →
      ∫ q, ((poissonSampleEdgeHeight q : ℝ) / Real.log (r : ℝ)) ^ p
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ m)) ≤ C := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_integral_rpow_edgeHeight_div_log_bstOfPerm_le hp
  let n₀ : ℕ := ⌈p⌉₊
  have hpn₀ : p ≤ (n₀ : ℝ) := Nat.le_ceil p
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₂ : ℝ := (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ / (Real.log 2) ^ p
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let C : ℝ := (2 : ℝ) ^ p * C₁ + C₂
  refine ⟨C, add_pos_of_pos_of_nonneg (by positivity) hC₂_nn, fun r hr2 ↦ ?_⟩
  have hr_pos : 0 < (r : ℝ) := by linarith
  have hlogr_ge : Real.log 2 ≤ Real.log (r : ℝ) := Real.log_le_log zero_lt_two hr2
  have hlogr_pos : 0 < Real.log (r : ℝ) := lt_of_lt_of_le hlog2 hlogr_ge
  rw [integral_poissonSampleEdgeHeight_of_nonneg r m
    (f := fun h : ℕ ↦ ((h : ℝ) / Real.log (r : ℝ)) ^ p) (fun _ ↦ by positivity)]
  let g (k : ℕ) : ℝ :=
    ∫ σ, (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (r : ℝ)) ^ p
      ∂(Equiv.Perm.uniformMeasure (Fin k))
  have hg_le : ∀ k : ℕ,
      g k ≤ (2 : ℝ) ^ p * C₁ + C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) *
        (Real.exp (1 / 2 : ℝ)) ^ k := by
    intro k
    by_cases hk2r : (k : ℝ) ≤ 2 * (r : ℝ)
    · have h1 : g k ≤ (2 : ℝ) ^ p * C₁ := by
        rcases k with _ | _ | k'
        · have hg0 : g 0 = 0 := by simp [g, bstOfPerm_def, Real.zero_rpow hp.ne']
          rw [hg0]; positivity
        · have h0 : ∀ σ : Equiv.Perm (Fin 1), (bstOfPerm σ).edgeHeight = 0 := fun σ ↦
            Nat.lt_one_iff.mp (edgeHeight_bstOfPerm_lt le_rfl σ)
          have hg1 : g 1 = 0 := by simp [g, h0, Real.zero_rpow hp.ne']
          rw [hg1]; positivity
        · let km := k' + 2
          have hkm2 : 2 ≤ km := by omega
          have hlogk_pos : 0 < Real.log (km : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < km))
          have hlogk_le : Real.log (km : ℝ) ≤ 2 * Real.log (r : ℝ) := by
            have := Real.log_le_log (by positivity : (0 : ℝ) < km) hk2r
            rw [Real.log_mul two_ne_zero hr_pos.ne'] at this
            linarith
          have hrew : g km = (Real.log (km : ℝ) / Real.log (r : ℝ)) ^ p *
              ∫ σ, (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (km : ℝ)) ^ p
                ∂(Equiv.Perm.uniformMeasure (Fin km)) := by
            dsimp [g]
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
            dsimp only
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            field_simp [hlogk_pos.ne', hlogr_pos.ne']
          rw [hrew]
          have hrat : (Real.log (km : ℝ) / Real.log (r : ℝ)) ^ p ≤ (2 : ℝ) ^ p :=
            Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hlogr_pos).mpr hlogk_le) hp.le
          exact mul_le_mul hrat (hC₁ km hkm2)
            (integral_nonneg fun _ ↦ by positivity) (by positivity)
      have hterm2_nn : 0 ≤ C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) *
          (Real.exp (1 / 2 : ℝ)) ^ k := by positivity
      linarith
    · push Not at hk2r
      have hk_gt4 : (4 : ℝ) < (k : ℝ) := by linarith
      have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
      have hgk_triv : g k ≤ (k : ℝ) ^ n₀ / (Real.log 2) ^ p := by
        dsimp [g]
        have hpt : ∀ σ : Equiv.Perm (Fin k),
            (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (r : ℝ)) ^ p ≤
              (k : ℝ) ^ n₀ / (Real.log 2) ^ p := fun σ ↦ by
          have hlt : ((bstOfPerm σ).edgeHeight : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (edgeHeight_bstOfPerm_lt hk1 σ).le
          rw [Real.div_rpow (by positivity) hlogr_pos.le]
          have hnum : ((bstOfPerm σ).edgeHeight : ℝ) ^ p ≤ (k : ℝ) ^ n₀ := by
            calc ((bstOfPerm σ).edgeHeight : ℝ) ^ p
                ≤ (k : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hlt hp.le
              _ ≤ (k : ℝ) ^ (n₀ : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hpn₀
              _ = (k : ℝ) ^ n₀ := Real.rpow_natCast _ _
          exact div_le_div₀ (by positivity) hnum (by positivity)
            (Real.rpow_le_rpow hlog2.le hlogr_ge hp.le)
        refine (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _) hpt).trans ?_
        rw [integral_const, probReal_univ, one_smul]
      -- Power-series bound (k / 8)^n₀ / n₀! ≤ exp(k / 8)
      have hexp_ser : ((k : ℝ) / 8) ^ n₀ / (n₀.factorial : ℝ) ≤ Real.exp ((k : ℝ) / 8) :=
        Real.pow_div_factorial_le_exp ((k : ℝ) / 8) (by positivity) n₀
      have hkn₀ : (k : ℝ) ^ n₀ ≤
          (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) *
            (Real.exp (1 / 2 : ℝ)) ^ k := by
        have h1 : (k : ℝ) ^ n₀ ≤ (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ * Real.exp ((k : ℝ) / 8) := by
          have hpos : 0 < (n₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hm := (div_le_iff₀ hpos).mp hexp_ser
          rw [div_pow] at hm
          have hm2 := (div_le_iff₀ (by positivity : 0 < (8 : ℝ) ^ n₀)).mp hm
          linarith [show Real.exp ((k : ℝ) / 8) * (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ =
            (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ * Real.exp ((k : ℝ) / 8) by ring]
        have hexp_le : Real.exp ((k : ℝ) / 8) ≤
            Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) * (Real.exp (1 / 2 : ℝ)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          linarith
        calc (k : ℝ) ^ n₀
            ≤ (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ * Real.exp ((k : ℝ) / 8) := h1
          _ ≤ (n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ *
                (Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) * (Real.exp (1 / 2 : ℝ)) ^ k) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = _ := by ring
      have hgk2 : g k ≤ C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) * (Real.exp (1 / 2 : ℝ)) ^ k := by
        refine hgk_triv.trans ?_
        calc (k : ℝ) ^ n₀ / (Real.log 2) ^ p
            ≤ ((n₀.factorial : ℝ) * (8 : ℝ) ^ n₀ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) *
                (Real.exp (1 / 2 : ℝ)) ^ k) / (Real.log 2) ^ p :=
              div_le_div_of_nonneg_right hkn₀ (by positivity)
          _ = C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) * (Real.exp (1 / 2 : ℝ)) ^ k := by
              dsimp [C₂]; ring
      linarith [show (0 : ℝ) < (2 : ℝ) ^ p * C₁ by positivity]
  have hint_exp : Integrable (fun k : ℕ ↦ (Real.exp (1 / 2 : ℝ)) ^ k) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp (1 / 2 : ℝ))).summable.congr
      fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hint_g : Integrable g (poissonMeasure r) := by
    let dom (k : ℕ) : ℝ :=
      (2 : ℝ) ^ p * C₁ + C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) * (Real.exp (1 / 2 : ℝ)) ^ k
    have hdom : Integrable dom (poissonMeasure r) :=
      (integrable_const ((2 : ℝ) ^ p * C₁)).add
        (hint_exp.const_mul (C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ))))
    refine Integrable.mono' hdom
      (measurable_of_countable g).aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
    have hg_nn : 0 ≤ g k := integral_nonneg fun _ ↦ by positivity
    rw [Real.norm_of_nonneg hg_nn]
    exact hg_le k
  let dom (k : ℕ) : ℝ :=
    (2 : ℝ) ^ p * C₁ + C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)) * (Real.exp (1 / 2 : ℝ)) ^ k
  have hdom : Integrable dom (poissonMeasure r) :=
    (integrable_const ((2 : ℝ) ^ p * C₁)).add
      (hint_exp.const_mul (C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ))))
  refine (integral_mono hint_g hdom hg_le).trans ?_
  dsimp only [dom]
  rw [integral_add (integrable_const ((2 : ℝ) ^ p * C₁))
      (hint_exp.const_mul (C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ)))),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_poissonMeasure' hint_exp]
  simp only [smul_eq_mul]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp (1 / 2 : ℝ))).tsum_eq,
    mul_assoc, ← Real.exp_add]
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_le1 : Real.exp (-(3 / 4 : ℝ) * (r : ℝ) + (Real.exp (1 / 2 : ℝ) - 1) * (r : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc (2 : ℝ) ^ p * C₁ + C₂ * Real.exp (-(3 / 4 : ℝ) * (r : ℝ) +
        (Real.exp (1 / 2 : ℝ) - 1) * (r : ℝ))
      ≤ (2 : ℝ) ^ p * C₁ + C₂ * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le1 hC₂_nn)
    _ = C := by dsimp [C]; ring

/-- Poissonized Devroye `L^p` convergence (`p ≥ 1`) along any filter `l` with `r i → ∞`. -/
theorem tendsto_Lp_poissonProd_edgeHeight_ofTuple {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0}
    (hr : Tendsto (fun i ↦ (r i : ℝ)) l atTop) (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun i ↦
      ∫ q, |(poissonSampleEdgeHeight q : ℝ) / Real.log (r i : ℝ) - devroyeConstant| ^ p
        ∂((poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)))
      l (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_integral_rpow_edgeHeight_div_log_poissonProd_le m (p := 2 * p) (by positivity)
  let M : ℝ := (2 : ℝ) ^ (2 * p) * (C + devroyeConstant ^ (2 * p))
  have hM_pos : 0 < M := mul_pos (by positivity)
    (add_pos hC_pos (Real.rpow_pos_of_pos devroyeConstant_pos (2 * p)))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := min 1 (δ / 3)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  let η : ℝ := δ / (3 * M)
  have hη_pos : 0 < η := by positivity
  have hprob := tendsto_poissonProd_edgeHeight_ofTuple hr m hε_pos
  have hgt := gt_mem_nhds (mul_pos (by positivity : 0 < δ / 3) (by positivity : 0 < 2 * η))
  filter_upwards [hr.eventually_ge_atTop 2, hprob.eventually hgt]
    with i hr2 hpi
  let μ_i := (poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)
  have hlogr_pos : 0 < Real.log (r i : ℝ) := Real.log_pos (by linarith)
  let X (q : ℕ × (ℕ → ℝ)) : ℝ := (poissonSampleEdgeHeight q : ℝ) / Real.log (r i : ℝ)
  let Y (q : ℕ × (ℕ → ℝ)) : ℝ := |X q - devroyeConstant|
  have hX_nn (q : ℕ × (ℕ → ℝ)) : 0 ≤ X q := by dsimp [X]; positivity
  -- Integrability of X^s and Y^s via domination by k^s / (log r)^s
  have hint_X (s : ℝ) (hs : 0 ≤ s) : Integrable (fun q ↦ X q ^ s) μ_i := by
    have hdom_k : Integrable (fun q : ℕ × (ℕ → ℝ) ↦ ((q.1 : ℝ) / Real.log (r i : ℝ)) ^ s) μ_i := by
      have h1 : Integrable (fun k : ℕ ↦ ((k : ℝ) / Real.log (r i : ℝ)) ^ s)
          (poissonMeasure (r i)) := by
        have := (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r i) hs).div_const
          ((Real.log (r i : ℝ)) ^ s)
        exact this.congr (Eventually.of_forall fun k ↦
          (Real.div_rpow (Nat.cast_nonneg k) hlogr_pos.le s).symm)
      exact h1.comp_fst _
    refine hdom_k.mono'
      (((measurable_of_countable fun h : ℕ ↦ ((h : ℝ) / Real.log (r i : ℝ)) ^ s).comp
        measurable_poissonSampleEdgeHeight).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (hX_nn q)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (poissonSampleEdgeHeight_le q)) hlogr_pos.le) hs
  have hY_le_bound (s : ℝ) (hs : 0 < s) (q : ℕ × (ℕ → ℝ)) :
      Y q ^ s ≤ (2 : ℝ) ^ s * (X q ^ s + devroyeConstant ^ s) := by
    have h1 : Y q ≤ 2 * max (X q) devroyeConstant := by
      have htri : Y q ≤ X q + devroyeConstant :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hX_nn q), abs_of_pos devroyeConstant_pos])
      linarith [le_max_left (X q) devroyeConstant, le_max_right (X q) devroyeConstant]
    have hmax_nn : 0 ≤ max (X q) devroyeConstant := le_trans (hX_nn q) (le_max_left _ _)
    calc Y q ^ s
        ≤ (2 * max (X q) devroyeConstant) ^ s := Real.rpow_le_rpow (abs_nonneg _) h1 hs.le
      _ = (2 : ℝ) ^ s * (max (X q) devroyeConstant) ^ s := Real.mul_rpow zero_le_two hmax_nn
      _ ≤ (2 : ℝ) ^ s * (X q ^ s + devroyeConstant ^ s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases (X q) devroyeConstant with ⟨hmx, _⟩ | ⟨hmx, _⟩
          · rw [hmx]; linarith [Real.rpow_nonneg devroyeConstant_pos.le s]
          · rw [hmx]; linarith [Real.rpow_nonneg (hX_nn q) s]
  have hint_Y (s : ℝ) (hs : 0 < s) : Integrable (fun q ↦ Y q ^ s) μ_i := by
    refine (((hint_X s hs.le).add (integrable_const (devroyeConstant ^ s))).const_mul
      ((2 : ℝ) ^ s)).mono'
      (((measurable_of_countable fun h : ℕ ↦
        |(h : ℝ) / Real.log (r i : ℝ) - devroyeConstant| ^ s).comp
        measurable_poissonSampleEdgeHeight).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hY_le_bound s hs q
  have hint_Y2p_le : ∫ q, Y q ^ (2 * p) ∂μ_i ≤ M := by
    refine (integral_mono (hint_Y (2 * p) (by positivity))
      (((hint_X (2 * p) (by positivity)).add (integrable_const _)).const_mul _)
      (hY_le_bound (2 * p) (by positivity))).trans ?_
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hint_X (2 * p) (by positivity)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hC (r i) hr2) le_rfl) (by positivity)
  have hY_ev : MeasurableSet {q : ℕ × (ℕ → ℝ) | ε < Y q} :=
    ((measurable_of_countable fun h : ℕ ↦ |(h : ℝ) / Real.log (r i : ℝ) - devroyeConstant|).comp
      measurable_poissonSampleEdgeHeight) measurableSet_Ioi
  have hpt (q : ℕ × (ℕ → ℝ)) :
      Y q ^ p ≤ ε ^ p + (2 * η)⁻¹ * {q' | ε < Y q'}.indicator 1 q + (η / 2) * Y q ^ (2 * p) := by
    by_cases hgt : ε < Y q
    · rw [indicator_of_mem hgt, Pi.one_apply, mul_one]
      have hsq : 0 ≤ (η * Y q ^ p - 1) ^ 2 := sq_nonneg _
      have h2p : (Y q ^ p) ^ 2 = Y q ^ (2 * p) := by
        rw [← Real.rpow_natCast (Y q ^ p) 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      have hquad : Y q ^ p ≤ (2 * η)⁻¹ + (η / 2) * Y q ^ (2 * p) := by
        have hmul : 2 * η * Y q ^ p ≤ 1 + η ^ 2 * Y q ^ (2 * p) := by nlinarith [hsq, h2p]
        have := (le_div_iff₀ (by positivity : 0 < 2 * η)).mpr
          (by linarith : Y q ^ p * (2 * η) ≤ 1 + η ^ 2 * Y q ^ (2 * p))
        refine this.trans_eq ?_
        field_simp [hη_pos.ne']
      linarith [Real.rpow_nonneg hε_pos.le p]
    · push Not at hgt
      rw [indicator_of_notMem (not_lt.mpr hgt), mul_zero, add_zero]
      have hY_nn : 0 ≤ Y q := abs_nonneg _
      have h1 : Y q ^ p ≤ ε ^ p := Real.rpow_le_rpow hY_nn hgt (by positivity)
      linarith [mul_nonneg (by positivity : 0 ≤ η / 2) (Real.rpow_nonneg hY_nn (2 * p))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
  have hint_ind : Integrable ({q' | ε < Y q'}.indicator (1 : ℕ × (ℕ → ℝ) → ℝ)) μ_i :=
    (integrable_indicator_iff hY_ev).mpr (integrableOn_const (hs := measure_ne_top _ _))
  have hint_rhs1 : Integrable (fun q ↦ ε ^ p + (2 * η)⁻¹ * {q' | ε < Y q'}.indicator 1 q) μ_i :=
    (integrable_const (ε ^ p)).add (hint_ind.const_mul (2 * η)⁻¹)
  have hint_le : ∫ q, Y q ^ p ∂μ_i ≤
      ε ^ p + (2 * η)⁻¹ * μ_i.real {q' | ε < Y q'} + (η / 2) * ∫ q, Y q ^ (2 * p) ∂μ_i := by
    refine (integral_mono (hint_Y p (by positivity))
      (hint_rhs1.add ((hint_Y (2 * p) (by positivity)).const_mul (η / 2))) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hint_rhs1 ((hint_Y (2 * p) (by positivity)).const_mul (η / 2)),
      integral_add (integrable_const (ε ^ p)) (hint_ind.const_mul (2 * η)⁻¹),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_one hY_ev,
      integral_const_mul]
  have hεp_le : ε ^ p ≤ δ / 3 :=
    ((Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hp).trans_eq (Real.rpow_one ε)).trans
      (min_le_right _ _)
  have hterm2 : (2 * η)⁻¹ * μ_i.real {q' | ε < Y q'} < δ / 3 := by
    have := mul_lt_mul_of_pos_left hpi (inv_pos.mpr (by positivity : 0 < 2 * η))
    field_simp [hη_pos.ne'] at this ⊢
    linarith
  have hterm3 : (η / 2) * ∫ q, Y q ^ (2 * p) ∂μ_i ≤ δ / 6 := by
    calc (η / 2) * ∫ q, Y q ^ (2 * p) ∂μ_i
        ≤ (η / 2) * M := mul_le_mul_of_nonneg_left hint_Y2p_le (by positivity)
      _ = δ / 6 := by dsimp [η]; field_simp [hM_pos.ne']; ring
  linarith

/-- Distributional transfer for convergence in probability of `H i / log (r i)` to `c*`. -/
theorem tendsto_div_log_of_identDistrib_poissonSampleEdgeHeight {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {H : (i : ι) → Ω i → ℕ} {r : ι → ℝ≥0} {m : Measure ℝ} [IsProbabilityMeasure m]
    [NullSingletonClass m] {l : Filter ι} (hr : Tendsto (fun i ↦ (r i : ℝ)) l atTop)
    (hid : ∀ i, IdentDistrib (H i) poissonSampleEdgeHeight (P i)
      ((poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real
      {ω | ε < |(H i ω : ℝ) / Real.log (r i : ℝ) - devroyeConstant|})
      l (𝓝 0) := by
  refine (tendsto_poissonProd_edgeHeight_ofTuple hr m hε).congr fun i ↦ ?_
  let S : Set ℕ := {h : ℕ | ε < |(h : ℝ) / Real.log (r i : ℝ) - devroyeConstant|}
  simpa [S, Measure.real] using
    congrArg ENNReal.toReal ((hid i).measure_mem_eq (s := S) .of_discrete).symm

/-- Distributional transfer for `L^p` convergence (`p ≥ 1`) of `|H i / log (r i) - c*|^p`. -/
theorem tendsto_Lp_div_log_of_identDistrib_poissonSampleEdgeHeight {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {H : (i : ι) → Ω i → ℕ} {r : ι → ℝ≥0} {m : Measure ℝ} [IsProbabilityMeasure m]
    [NullSingletonClass m] {l : Filter ι} (hr : Tendsto (fun i ↦ (r i : ℝ)) l atTop)
    (hid : ∀ i, IdentDistrib (H i) poissonSampleEdgeHeight (P i)
      ((poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)))
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun i ↦
      ∫ ω, |(H i ω : ℝ) / Real.log (r i : ℝ) - devroyeConstant| ^ p ∂(P i))
      l (𝓝 0) := by
  refine (tendsto_Lp_poissonProd_edgeHeight_ofTuple hr m hp).congr fun i ↦ ?_
  have hc := (hid i).comp
    (measurable_of_countable fun h : ℕ ↦ |(h : ℝ) / Real.log (r i : ℝ) - devroyeConstant| ^ p)
  exact hc.integral_eq.symm

/-- Distributional transfer for uniform `L^p` moment bounds (`p > 0`, `r i ≥ 2`). -/
theorem exists_integral_rpow_div_log_le_of_identDistrib_poissonSampleEdgeHeight {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {H : (i : ι) → Ω i → ℕ} {r : ι → ℝ≥0} {m : Measure ℝ} [IsProbabilityMeasure m]
    [NullSingletonClass m]
    (hid : ∀ i, IdentDistrib (H i) poissonSampleEdgeHeight (P i)
      ((poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ ↦ m)))
    {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ i : ι, 2 ≤ (r i : ℝ) →
      ∫ ω, ((H i ω : ℝ) / Real.log (r i : ℝ)) ^ p ∂(P i) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_integral_rpow_edgeHeight_div_log_poissonProd_le m hp
  refine ⟨C, hC_pos, fun i hr2 ↦ ?_⟩
  have hc := (hid i).comp
    (measurable_of_countable fun h : ℕ ↦ ((h : ℝ) / Real.log (r i : ℝ)) ^ p)
  exact hc.integral_eq.symm ▸ hC (r i) hr2

/-! ### Permuton Optimal Binary Search Tree Height Conjecture -/

/-- For a Borel measure `μ` on `ℝ × ℝ`, the optimal binary search tree height lower-bound property
asserts that for every `ε > 0`, the edge height of the binary search tree obtained by inserting `n`
independent `μ`-samples in increasing order of first coordinates satisfies
`ℙ(h(T(x_1, …, x_n)) / log n < c* - ε) → 0` as `n → ∞`. -/
def PermutonOptimalBstHeightConjectureFor (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {x : Fin n → ℝ × ℝ |
        ((BinaryTree.ofTuple fun i ↦ (x (Tuple.sort (fun j ↦ (x j).1) i)).2).edgeHeight : ℝ) /
          Real.log (n : ℝ) < devroyeConstant - ε})
      atTop (𝓝 0)

/-- Definitional unfolding of `PermutonOptimalBstHeightConjectureFor`. -/
theorem permutonOptimalBstHeightConjectureFor_def (μ : Measure (ℝ × ℝ)) :
    PermutonOptimalBstHeightConjectureFor μ =
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → ℝ × ℝ |
            ((BinaryTree.ofTuple fun i ↦ (x (Tuple.sort (fun j ↦ (x j).1) i)).2).edgeHeight : ℝ) /
              Real.log (n : ℝ) < devroyeConstant - ε})
          atTop (𝓝 0) :=
  rfl

/-- Characterization of `PermutonOptimalBstHeightConjectureFor`. -/
@[simp, grind =]
theorem permutonOptimalBstHeightConjectureFor_iff {μ : Measure (ℝ × ℝ)} :
    PermutonOptimalBstHeightConjectureFor μ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → ℝ × ℝ |
            ((BinaryTree.ofTuple fun i ↦ (x (Tuple.sort (fun j ↦ (x j).1) i)).2).edgeHeight : ℝ) /
              Real.log (n : ℝ) < devroyeConstant - ε})
          atTop (𝓝 0) :=
  Iff.rfl

/-- Conjecture that the uniform permuton achieves the minimal asymptotic binary search tree height
`c* log n` among all permutons: for every permuton `μ` and every `ε > 0`,
`ℙ(h(T(x_1, …, x_n)) / log n < c* - ε) → 0` as `n → ∞`. -/
def PermutonOptimalBstHeightConjecture : Prop :=
  ∀ μ : Measure (ℝ × ℝ), IsPermuton μ → PermutonOptimalBstHeightConjectureFor μ

/-- Definitional unfolding of `PermutonOptimalBstHeightConjecture`. -/
theorem permutonOptimalBstHeightConjecture_def :
    PermutonOptimalBstHeightConjecture =
      ∀ μ : Measure (ℝ × ℝ), IsPermuton μ → PermutonOptimalBstHeightConjectureFor μ :=
  rfl

/-- Characterization of `PermutonOptimalBstHeightConjecture`. -/
@[simp, grind =]
theorem permutonOptimalBstHeightConjecture_iff :
    PermutonOptimalBstHeightConjecture ↔
      ∀ μ : Measure (ℝ × ℝ), IsPermuton μ → PermutonOptimalBstHeightConjectureFor μ :=
  Iff.rfl

private lemma measurableSet_tupleSort_eq_aux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet ((fun x : Fin n → ℝ × ℝ ↦ Tuple.sort (fun j ↦ (x j).1)) ⁻¹' {σ}) := by
  classical
  have hpart : (fun x : Fin n → ℝ × ℝ ↦ Tuple.sort (fun j ↦ (x j).1)) ⁻¹' {σ} =
      ⋃ (M : Fin n → Fin n → Bool)
        (_ : ∃ x₀ : Fin n → ℝ × ℝ,
          (∀ i j, decide ((x₀ i).1 ≤ (x₀ j).1) = M i j) ∧
            Tuple.sort (fun j ↦ (x₀ j).1) = σ),
        ⋂ (i : Fin n) (j : Fin n), {x | decide ((x i).1 ≤ (x j).1) = M i j} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter, mem_ofPred]
    constructor
    · intro hx
      exact ⟨fun i j ↦ decide ((x i).1 ≤ (x j).1), ⟨x, fun _ _ ↦ rfl, hx⟩, fun _ _ ↦ rfl⟩
    · rintro ⟨M, ⟨x₀, hM₀, hx₀⟩, hMx⟩
      have hle (i j : Fin n) : (x₀ i).1 ≤ (x₀ j).1 ↔ (x i).1 ≤ (x j).1 := by
        simpa only [decide_eq_decide] using (hM₀ i j).trans (hMx i j).symm
      let τ := Tuple.sort (fun j ↦ (x₀ j).1)
      have hτ := Tuple.eq_sort_iff.mp (rfl : τ = Tuple.sort (fun j ↦ (x₀ j).1))
      have heq : τ = Tuple.sort (fun j ↦ (x j).1) :=
        Tuple.eq_sort_iff.mpr ⟨fun i j hij ↦ (hle _ _).mp (hτ.1 hij),
          (Tuple.isStable_iff _ _).mpr fun i j h1 ↦ (Tuple.isStable_iff _ _).mp hτ.2
            (le_antisymm ((hle i j).mpr h1.le) ((hle j i).mpr h1.ge))⟩
      exact heq.symm.trans hx₀
  rw [hpart]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hm := measurableSet_le
    (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × ℝ) i))
    (measurable_fst.comp (measurable_pi_apply j))
  cases M i j <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  exacts [hm.compl, hm]

/-- Every product measure `μ₁.prod μ₂` with probability marginal `μ₁` and atomless probability
marginal `μ₂` satisfies `PermutonOptimalBstHeightConjectureFor`. -/
theorem permutonOptimalBstHeightConjectureFor_prod (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂] :
    PermutonOptimalBstHeightConjectureFor (μ₁.prod μ₂) := by
  intro ε hε
  refine (tendsto_pi_edgeHeight_ofTuple_lt μ₂ hε).congr fun n ↦ ?_
  let sY : (Fin n → ℝ × ℝ) → (Fin n → ℝ) :=
    fun x i ↦ (x (Tuple.sort (fun j ↦ (x j).1) i)).2
  have hsY_meas : Measurable sY := by
    refine measurable_pi_iff.mpr fun i s hs ↦ ?_
    have heq : (fun x : Fin n → ℝ × ℝ ↦ sY x i) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin n),
          ((fun x ↦ Tuple.sort (fun j ↦ (x j).1)) ⁻¹' {σ}) ∩ {x | (x (σ i)).2 ∈ s} := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_ofPred, sY]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨σ, hσ, hx⟩ ↦ hσ.symm ▸ hx⟩
    rw [heq]
    exact MeasurableSet.iUnion fun σ ↦ (measurableSet_tupleSort_eq_aux σ).inter
      ((measurable_snd.comp (measurable_pi_apply (σ i))) hs)
  have hmap : (Measure.pi fun _ : Fin n ↦ μ₁.prod μ₂).map sY = Measure.pi fun _ : Fin n ↦ μ₂ := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    let g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p i ↦ p.2 (Tuple.sort p.1 i)
    have hg : Measurable g :=
      (show g = sY ∘ e.symm by ext p i; rfl) ▸ hsY_meas.comp e.symm.measurable
    rw [show sY = g ∘ e by ext x i; rfl, ← Measure.map_map hg e.measurable,
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ ↦ μ₁) (fun _ ↦ μ₂)).map_eq]
    ext B hB
    rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB)]
    have hslice (u : Fin n → ℝ) :
        (Measure.pi fun _ : Fin n ↦ μ₂) (Prod.mk u ⁻¹' (g ⁻¹' B)) =
          (Measure.pi fun _ : Fin n ↦ μ₂) B := by
      have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ₂) (Tuple.sort u).symm
      have hpre : Prod.mk u ⁻¹' (g ⁻¹' B) =
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Tuple.sort u).symm) ⁻¹' B := by
        ext v; refine Iff.of_eq (congrArg (· ∈ B) ?_); ext i
        change v (Tuple.sort u i) =
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Tuple.sort u).symm v) i
        conv_rhs => rw [← (Tuple.sort u).symm_apply_apply i]
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rw [hpre, hmp.measure_preimage hB.nullMeasurableSet]
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  let E : Set (Fin n → ℝ) :=
    {y | ((BinaryTree.ofTuple y).edgeHeight : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε}
  have hE_meas : MeasurableSet E :=
    measurable_edgeHeight_ofTuple n
      (MeasurableSet.of_discrete (s := {h : ℕ | (h : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε}))
  rw [← hmap, map_measureReal_apply hsY_meas hE_meas]
  rfl

/-- The uniform product permuton `unitUniformMeasure.prod unitUniformMeasure` satisfies
`PermutonOptimalBstHeightConjectureFor`. -/
theorem permutonOptimalBstHeightConjectureFor_indep :
    PermutonOptimalBstHeightConjectureFor (unitUniformMeasure.prod unitUniformMeasure) :=
  permutonOptimalBstHeightConjectureFor_prod unitUniformMeasure unitUniformMeasure

end PoissonizedDevroye

end ProbabilityTheory
