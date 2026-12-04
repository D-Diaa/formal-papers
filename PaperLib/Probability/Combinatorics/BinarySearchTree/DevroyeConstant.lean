module

public import PaperLib.Probability.Combinatorics.BinarySearchTree.Defs
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Devroye's Constant and Height Moment Bounds for Uniform Binary Search Trees

Devroye's constant `c*` (`c* log(2e / c*) = 1`, `c* ≥ 2`), distributional equivalence between
atomless i.i.d. tuple binary search trees and uniform random permutation binary search trees,
subtree-size fractional moment bounds, Chernoff-Markov upper tail inequalities, upper convergence
in probability, and uniform `L^p` moment bounds for normalized tree height.

## Main declarations

- `BinaryTree.map_unit_ofTuple_eq_of_lt_iff`, `BinaryTree.edgeHeight_lt_numNodes`,
  `BinaryTree.le_edgeHeight_iff_exists_wordDom`.
- `ProbabilityTheory.devroyeFunction`, `ProbabilityTheory.devroyeConstant`,
  `ProbabilityTheory.existsUnique_devroyeConstant`, `ProbabilityTheory.devroyeConstant_pos`,
  `ProbabilityTheory.devroyeConstant_mul_log_eq_one`.
- `ProbabilityTheory.bstOfPerm`, `ProbabilityTheory.map_shape_ofTuple_pi_eq_uniformMeasure`,
  `ProbabilityTheory.integral_rpow_subtreeCount_bstOfPerm_le`,
  `ProbabilityTheory.uniformMeasure_real_le_edgeHeight_bstOfPerm_le`,
  `ProbabilityTheory.tendsto_uniformMeasure_real_edgeHeight_bstOfPerm_gt`,
  `ProbabilityTheory.exists_integral_rpow_edgeHeight_div_log_bstOfPerm_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BinaryTree

/-- Two finite tuples with identical strict-order comparisons produce binary search trees with the
same unlabeled shape. -/
theorem map_unit_ofTuple_eq_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {y₁ : Fin n → α} {y₂ : Fin n → β} (h : ∀ i j : Fin n, y₁ i < y₁ j ↔ y₂ i < y₂ j) :
    (ofTuple y₁).map (fun _ ↦ ()) = (ofTuple y₂).map (fun _ ↦ ()) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ofTuple_zero]; rfl
  · let f : α → β := fun a ↦ if ha : ∃ i : Fin n, y₁ i = a then y₂ ha.choose else y₂ ⟨0, hn⟩
    have hf (i : Fin n) : f (y₁ i) = y₂ i := by
      dsimp [f]
      have hex : ∃ j : Fin n, y₁ j = y₁ i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      rcases lt_trichotomy (y₂ hex.choose) (y₂ i) with hlt | heq | hgt
      · exact absurd ((h _ _).mpr hlt) (by rw [hex.choose_spec]; exact lt_irrefl _)
      · exact heq
      · exact absurd ((h _ _).mpr hgt) (by rw [hex.choose_spec]; exact lt_irrefl _)
    have hcomp : y₂ = f ∘ y₁ := funext fun i ↦ (hf i).symm
    rw [hcomp, map_unit_ofTuple_comp_of_lt_iff fun i j ↦ by rw [hf, hf, ← h]]

/-- Every nonempty binary tree has `edgeHeight` strictly less than `numNodes`. -/
theorem edgeHeight_lt_numNodes {α : Type*} {t : BinaryTree α} (ht : t ≠ .nil) :
    t.edgeHeight < t.numNodes := by
  have hle := t.height_le_numNodes
  have heq := height_eq_edgeHeight_add_one ht
  omega

/-- For `1 ≤ k`, `k ≤ t.edgeHeight` iff `t.wordDom` contains a word of length `k`. -/
theorem le_edgeHeight_iff_exists_wordDom {α : Type*} {t : BinaryTree α} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ t.edgeHeight ↔ ∃ w ∈ t.wordDom, w.length = k := by
  rw [edgeHeight_eq_sup_length_wordDom]
  constructor
  · intro hle
    have hne : t.wordDom.Nonempty := by
      cases t with
      | nil => simp at hle; omega
      | node a l r => exact ⟨[], by simp⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := t.wordDom.exists_mem_eq_sup hne List.length
    have hku : k ≤ u.length := by omega
    exact ⟨u.take k, wordDom_prefix_closed (List.take_prefix k u) hu_mem,
      by rw [List.length_take, min_eq_left hku]⟩
  · rintro ⟨w, hw_mem, rfl⟩
    exact Finset.le_sup (f := List.length) hw_mem

end BinaryTree

namespace ProbabilityTheory

section DevroyeConstant

/-- Devroye's binary search tree height function `g(c) = c * log(2e / c)`. -/
noncomputable def devroyeFunction (c : ℝ) : ℝ :=
  c * Real.log (2 * Real.exp 1 / c)

theorem devroyeFunction_def (c : ℝ) :
    devroyeFunction c = c * Real.log (2 * Real.exp 1 / c) := rfl

/-- `devroyeFunction 2 = 2`. -/
theorem devroyeFunction_two : devroyeFunction 2 = 2 := by
  rw [devroyeFunction_def, mul_div_cancel_left₀ _ (by norm_num), Real.log_exp, mul_one]

/-- `devroyeFunction (2 * e) = 0`. -/
theorem devroyeFunction_two_mul_exp_one : devroyeFunction (2 * Real.exp 1) = 0 := by
  have hne : (2 * Real.exp 1 : ℝ) ≠ 0 := by positivity
  rw [devroyeFunction_def, div_self hne, Real.log_one, mul_zero]

/-- `devroyeFunction` is continuous on `[2, ∞)`. -/
theorem continuousOn_devroyeFunction : ContinuousOn devroyeFunction (Set.Ici 2) := by
  refine continuousOn_id.mul (Real.continuousOn_log.comp
    (continuousOn_const.div continuousOn_id fun c hc ↦ ?_) fun c hc ↦ ?_)
  · linarith [mem_Ici.mp hc]
  · have hc0 : 0 < c := by linarith [mem_Ici.mp hc]
    exact (div_pos (by positivity) hc0).ne'

private lemma hasDerivAt_devroyeFunction {c : ℝ} (hc : 0 < c) :
    HasDerivAt devroyeFunction (Real.log 2 - Real.log c) c := by
  have heq : ∀ᶠ x in 𝓝 c, devroyeFunction x = x * (Real.log 2 + 1 - Real.log x) := by
    filter_upwards [lt_mem_nhds hc] with x hx
    rw [devroyeFunction_def, Real.log_div (by positivity) hx.ne',
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log 2 + 1 - Real.log x) (0 - c⁻¹) c :=
    (hasDerivAt_const c (Real.log 2 + 1)).sub (Real.hasDerivAt_log hc.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ x * (Real.log 2 + 1 - Real.log x))
      (1 * (Real.log 2 + 1 - Real.log c) + c * (0 - c⁻¹)) c :=
    (hasDerivAt_id' c).mul hd1
  refine (hd2.congr_deriv ?_).congr_of_eventuallyEq heq
  field_simp [hc.ne']
  ring

/-- `devroyeFunction` is strictly decreasing on `[2, ∞)`. -/
theorem strictAntiOn_devroyeFunction : StrictAntiOn devroyeFunction (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2) continuousOn_devroyeFunction fun c hc ↦ ?_
  rw [interior_Ici] at hc
  have hc0 : 0 < c := by linarith [mem_Ioi.mp hc]
  rw [(hasDerivAt_devroyeFunction hc0).deriv]
  exact sub_neg.mpr (Real.log_lt_log (by norm_num) hc)

/-- Existence and uniqueness of Devroye's constant `c* ≥ 2` with `devroyeFunction c* = 1`. -/
theorem existsUnique_devroyeConstant : ∃! c : ℝ, 2 ≤ c ∧ devroyeFunction c = 1 := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have h2le : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (devroyeFunction (2 * Real.exp 1)) (devroyeFunction 2) := by
    rw [devroyeFunction_two_mul_exp_one, devroyeFunction_two]
    exact ⟨zero_le_one, by norm_num⟩
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Icc' h2le
    (continuousOn_devroyeFunction.mono Icc_subset_Ici_self) hmem
  refine ⟨c₀, ⟨hc₀_mem.1, hc₀_eq⟩, fun c ⟨hc2, hc_eq⟩ ↦ ?_⟩
  exact strictAntiOn_devroyeFunction.injOn hc2 hc₀_mem.1 (hc_eq.trans hc₀_eq.symm)

/-- Devroye's BST height constant `c*`, the unique `c ≥ 2` satisfying `c log(2e / c) = 1`. -/
noncomputable def devroyeConstant : ℝ :=
  existsUnique_devroyeConstant.choose

/-- `2 ≤ devroyeConstant`. -/
theorem two_le_devroyeConstant : 2 ≤ devroyeConstant :=
  existsUnique_devroyeConstant.choose_spec.1.1

/-- `devroyeFunction devroyeConstant = 1`. -/
theorem devroyeFunction_devroyeConstant : devroyeFunction devroyeConstant = 1 :=
  existsUnique_devroyeConstant.choose_spec.1.2

/-- Defining equation `devroyeConstant * log(2e / devroyeConstant) = 1`. -/
theorem devroyeConstant_mul_log_eq_one :
    devroyeConstant * Real.log (2 * Real.exp 1 / devroyeConstant) = 1 :=
  devroyeFunction_devroyeConstant

/-- `2 < devroyeConstant`. -/
theorem two_lt_devroyeConstant : 2 < devroyeConstant := by
  refine lt_of_le_of_ne two_le_devroyeConstant fun h ↦ ?_
  have h1 := devroyeFunction_devroyeConstant
  rw [← h, devroyeFunction_two] at h1
  norm_num at h1

/-- `0 < devroyeConstant`. -/
theorem devroyeConstant_pos : 0 < devroyeConstant :=
  lt_trans zero_lt_two two_lt_devroyeConstant

/-- `devroyeConstant < 2 * e`. -/
theorem devroyeConstant_lt_two_mul_exp_one : devroyeConstant < 2 * Real.exp 1 := by
  by_contra hge
  push Not at hge
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hge2 : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith
  have hle : devroyeFunction devroyeConstant ≤ devroyeFunction (2 * Real.exp 1) :=
    strictAntiOn_devroyeFunction.antitoneOn hge2 two_le_devroyeConstant hge
  rw [devroyeFunction_devroyeConstant, devroyeFunction_two_mul_exp_one] at hle
  linarith

/-- `devroyeConstant < 6`. -/
theorem devroyeConstant_lt_six : devroyeConstant < 6 :=
  devroyeConstant_lt_two_mul_exp_one.trans (by linarith [Real.exp_one_lt_d9])

/-- Uniqueness characterization of `devroyeConstant` on `[2, ∞)`. -/
theorem eq_devroyeConstant_iff {c : ℝ} (hc : 2 ≤ c) :
    c = devroyeConstant ↔ devroyeFunction c = 1 :=
  ⟨fun h ↦ h ▸ devroyeFunction_devroyeConstant,
    fun h ↦ existsUnique_devroyeConstant.choose_spec.2 c ⟨hc, h⟩⟩

/-- On `[2, ∞)`, `c * log(2e / c) < 1 ↔ devroyeConstant < c`. -/
theorem mul_log_lt_one_iff_devroyeConstant_lt {c : ℝ} (hc : 2 ≤ c) :
    c * Real.log (2 * Real.exp 1 / c) < 1 ↔ devroyeConstant < c := by
  rw [← devroyeFunction_def, ← devroyeFunction_devroyeConstant]
  exact ⟨fun hlt ↦ by
      by_contra hle
      exact not_le_of_gt hlt
        (strictAntiOn_devroyeFunction.antitoneOn hc two_le_devroyeConstant (not_lt.mp hle)),
    fun hgt ↦ strictAntiOn_devroyeFunction two_le_devroyeConstant hc hgt⟩

/-- On `[2, ∞)`, `1 < c * log(2e / c) ↔ c < devroyeConstant`. -/
theorem one_lt_mul_log_iff_lt_devroyeConstant {c : ℝ} (hc : 2 ≤ c) :
    1 < c * Real.log (2 * Real.exp 1 / c) ↔ c < devroyeConstant := by
  rw [← devroyeFunction_def, ← devroyeFunction_devroyeConstant]
  exact ⟨fun hlt ↦ by
      by_contra hge
      exact not_le_of_gt hlt
        (strictAntiOn_devroyeFunction.antitoneOn two_le_devroyeConstant hc (not_lt.mp hge)),
    fun hlt ↦ strictAntiOn_devroyeFunction hc two_le_devroyeConstant hlt⟩

/-- Supercritical branching base `1 < 2 * exp(1 - 1 / c) / c` for `2 ≤ c < devroyeConstant`. -/
theorem two_mul_exp_one_sub_inv_div_gt_one {c : ℝ} (hc2 : 2 ≤ c) (hcc : c < devroyeConstant) :
    1 < 2 * Real.exp (1 - 1 / c) / c := by
  have hc0 : 0 < c := by linarith
  have hgt1 : 1 < c * Real.log (2 * Real.exp 1 / c) :=
    (one_lt_mul_log_iff_lt_devroyeConstant hc2).mpr hcc
  have hinv_lt : 1 / c < Real.log (2 * Real.exp 1 / c) := by
    rw [div_lt_iff₀ hc0, mul_comm]
    exact hgt1
  have hexp_lt : Real.exp (1 / c) < 2 * Real.exp 1 / c :=
    (Real.exp_lt_exp.mpr hinv_lt).trans_eq (Real.exp_log (div_pos (by positivity) hc0))
  have hexp_pos : 0 < Real.exp (1 / c) := Real.exp_pos _
  have hrew : 2 * Real.exp (1 - 1 / c) / c = (2 * Real.exp 1 / c) / Real.exp (1 / c) := by
    rw [Real.exp_sub]
    ring
  rw [hrew, one_lt_div hexp_pos]
  exact hexp_lt

end DevroyeConstant

section UniformPermutationBst

private lemma lintegral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ha : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have ht : Measurable fun x ↦ ∑ i ∈ t, f i x := by
      simpa using Finset.measurable_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [lintegral_add_left ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum_aux μ t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add ha ht, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]


/-- Discrete measurable space on `Equiv.Perm (Fin n)`, scoped to `ProbabilityTheory`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Singleton measurability on `Equiv.Perm (Fin n)`, scoped to `ProbabilityTheory`. -/
scoped instance instMeasurableSingletonClassPermFin (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on `BinaryTree Unit`, scoped to `ProbabilityTheory`. -/
scoped instance instMeasurableSpaceBinaryTreeUnit : MeasurableSpace (BinaryTree Unit) := ⊤

/-- Sequential binary search tree `T(σ)` built from a permutation `σ : Equiv.Perm (Fin n)`. -/
def bstOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : BinaryTree (Fin n) :=
  BinaryTree.ofTuple (⇑σ)

theorem bstOfPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    bstOfPerm σ = BinaryTree.ofTuple (⇑σ) := rfl

/-- `bstOfPerm σ` always has `n` internal nodes. -/
@[simp]
theorem numNodes_bstOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (bstOfPerm σ).numNodes = n :=
  BinaryTree.numNodes_ofTuple_of_injective σ.injective

/-- For `1 ≤ n`, `(bstOfPerm σ).edgeHeight < n`. -/
theorem edgeHeight_bstOfPerm_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (bstOfPerm σ).edgeHeight < n := by
  have hne : bstOfPerm σ ≠ .nil := by
    intro h
    rw [bstOfPerm_def, BinaryTree.ofTuple_eq_nil_iff] at h
    omega
  simpa using BinaryTree.edgeHeight_lt_numNodes hne

private lemma measurable_shape_ofTuple {n : ℕ} :
    Measurable fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ()) := by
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
      (BinaryTree.ofTuple y₁).map (fun _ ↦ ()) = (BinaryTree.ofTuple y₂).map (fun _ ↦ ()) :=
    fun y₁ y₂ h ↦ BinaryTree.map_unit_ofTuple_eq_of_lt_iff fun i j ↦ by
      have hij : decide (y₁ i < y₁ j) = decide (y₂ i < y₂ j) := congrFun (congrFun h i) j
      exact decide_eq_decide.mp hij
  have hpre : (fun y : Fin n → ℝ ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ())) ⁻¹' s =
      ⋃ (M : Fin n → Fin n → Bool)
        (_ : ∃ y₀, p y₀ = M ∧ (BinaryTree.ofTuple y₀).map (fun _ ↦ ()) ∈ s), p ⁻¹' {M} := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨p y, ⟨y, rfl, hy⟩, rfl⟩,
      fun ⟨_, ⟨y₀, hy₀, hs₀⟩, hy⟩ ↦ hcongr y y₀ (hy.trans hy₀.symm) ▸ hs₀⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hp _

private lemma ae_injective_pi (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m]
    (n : ℕ) : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ m), Function.Injective y := by
  let P := Measure.pi fun _ : Fin n ↦ m
  have hdiag : (m.prod m) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hslice : ∀ a : ℝ, m (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun a ↦ by
      rw [show Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} by ext b; simp [eq_comm],
        measure_singleton]
    simp_rw [hslice]
    simp
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ y ∂P, y i ≠ y j := fun i j hij ↦ by
    have h1 := ((ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ m)
      (fun _ ↦ measurable_id.aemeasurable)).indepFun hij).map_prod_eq_prod_map_map
      (f := fun y : Fin n → ℝ ↦ y i) (g := fun y : Fin n → ℝ ↦ y j)
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    change P.map (fun y ↦ (y i, y j)) = (P.map fun y ↦ y i).prod (P.map fun y ↦ y j) at h1
    rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq] at h1
    rw [ae_iff]; simp only [ne_eq, Classical.not_not]
    change P ((fun y : Fin n → ℝ ↦ (y i, y j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      (measurableSet_eq_fun measurable_fst measurable_snd), h1, hdiag]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    if hij : i = j then Eventually.of_forall fun _ h ↦ absurd hij h
    else (hpair i j hij).mono fun _ hy _ ↦ hy] with y hy i j heq
  by_contra hij
  exact hy i j hij heq

/-- Under `m^n` for an atomless Borel probability measure `m` on `ℝ`, the unlabeled shape of
`ofTuple y` has the same law as the unlabeled shape of `bstOfPerm σ` under `uniformMeasure`. -/
theorem map_shape_ofTuple_pi_eq_uniformMeasure (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ m).map (fun y ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ())) =
      (Equiv.Perm.uniformMeasure (Fin n)).map
        (fun σ ↦ (bstOfPerm σ).map (fun _ ↦ ())) := by
  let F : (Fin n → ℝ) → BinaryTree Unit := fun y ↦ (BinaryTree.ofTuple y).map (fun _ ↦ ())
  let G : Equiv.Perm (Fin n) → BinaryTree Unit := fun σ ↦ (bstOfPerm σ).map (fun _ ↦ ())
  have hF : Measurable F := measurable_shape_ofTuple
  have hG : Measurable G := measurable_of_countable G
  ext S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hG hS]
  let P := Measure.pi fun _ : Fin n ↦ m
  have hperm : ∀ τ : Equiv.Perm (Fin n),
      P (F ⁻¹' S) = ∫⁻ y, S.indicator 1 (F (y ∘ τ)) ∂P := fun τ ↦ by
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ m) τ.symm
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm) ⁻¹' (F ⁻¹' S) =
        (fun y ↦ F (y ∘ τ)) ⁻¹' S := by
      ext y
      simp only [mem_preimage]
      refine Iff.of_eq (congrArg (· ∈ S) (congrArg F ?_))
      ext i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hm_comp : Measurable fun y : Fin n → ℝ ↦ F (y ∘ τ) :=
      hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i))
    rw [← hmp.measure_preimage (hF hS).nullMeasurableSet, hpre,
      ← lintegral_indicator_one (hm_comp hS)]
    rfl
  have hsum : (n.factorial : ℝ≥0∞) * P (F ⁻¹' S) =
      ∫⁻ y, (∑ τ : Equiv.Perm (Fin n), S.indicator (1 : BinaryTree Unit → ℝ≥0∞) (F (y ∘ τ)))
        ∂P := by
    have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) = n.factorial := by
      simp [Fintype.card_perm]
    have hsum_const : ∑ _τ : Equiv.Perm (Fin n), P (F ⁻¹' S) =
        (n.factorial : ℝ≥0∞) * P (F ⁻¹' S) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [← hsum_const, Finset.sum_congr rfl fun τ _ ↦ hperm τ]
    exact (lintegral_finset_sum_aux P Finset.univ fun τ _ ↦
      (measurable_const.indicator hS).comp
        (hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i)))).symm
  have hae : ∀ᵐ y ∂P,
      (∑ τ : Equiv.Perm (Fin n), S.indicator (1 : BinaryTree Unit → ℝ≥0∞) (F (y ∘ τ))) =
        ∑ σ : Equiv.Perm (Fin n), S.indicator 1 (G σ) := by
    filter_upwards [ae_injective_pi m n] with y hy
    let ρ : Equiv.Perm (Fin n) := Tuple.sort y
    have hmono : StrictMono (y ∘ ρ) :=
      (Tuple.monotone_sort y).strictMono_of_injective (hy.comp ρ.injective)
    rw [← Equiv.sum_comp (Equiv.mulLeft ρ)]
    refine Fintype.sum_congr _ _ fun σ ↦ congrArg (S.indicator 1) ?_
    have hcomp : (y ∘ ⇑(ρ * σ)) = (y ∘ ⇑ρ) ∘ ⇑σ := rfl
    dsimp [F, G, bstOfPerm]
    change BinaryTree.map (fun _ ↦ ()) (BinaryTree.ofTuple (y ∘ ⇑(ρ * σ))) =
      BinaryTree.map (fun _ ↦ ()) (BinaryTree.ofTuple ⇑σ)
    rw [hcomp]
    exact BinaryTree.map_unit_ofTuple_comp_of_lt_iff fun i j ↦ hmono.lt_iff_lt
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one] at hsum
  have hfac_ne0 : (n.factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_top : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hlhs : P (F ⁻¹' S) =
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), S.indicator 1 (G σ) := by
    rw [← hsum, ← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul]
  have hrhs : (Equiv.Perm.uniformMeasure (Fin n)) (G ⁻¹' S) =
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), S.indicator 1 (G σ) := by
    rw [← lintegral_indicator_one (hG hS), lintegral_fintype]
    simp only [Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : G σ ∈ S <;> simp [hσ, mul_comm]
  exact hlhs.trans hrhs.symm

private def liftLowerPerm {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin r.1)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x.1 < r.1 then ⟨(π ⟨x.1, hx⟩).1, lt_trans (π ⟨x.1, hx⟩).2 r.2⟩ else x
  invFun x := if hx : x.1 < r.1 then ⟨(π⁻¹ ⟨x.1, hx⟩).1, lt_trans (π⁻¹ ⟨x.1, hx⟩).2 r.2⟩ else x
  left_inv x := by
    by_cases hx : x.1 < r.1 <;> simp [hx]
  right_inv x := by
    by_cases hx : x.1 < r.1 <;> simp [hx]

private lemma sum_rpow_range_le {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ θ ≤ (n : ℝ) ^ (θ + 1) / (θ + 1) := by
  have hθ1 : 0 < θ + 1 := by positivity
  rw [le_div_iff₀ hθ1]
  induction n with
  | zero => simp [Real.zero_rpow hθ1.ne']
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hstep : (k : ℝ) ^ θ * (θ + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (θ + 1) - (k : ℝ) ^ (θ + 1) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (θ + 1)) (Set.Icc (k : ℝ) (k + 1)) :=
        (Real.continuous_rpow_const hθ1.le).continuousOn
      have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) (k + 1),
          HasDerivAt (fun t : ℝ ↦ t ^ (θ + 1)) ((θ + 1) * x ^ θ) x := fun x hx ↦ by
        have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg k) hx.1
        simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := θ + 1) (Or.inl hx0.ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (θ + 1))
        (fun x ↦ (θ + 1) * x ^ θ) (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont hderiv
      rw [add_sub_cancel_left, div_one] at hslope
      have hpow_le : (k : ℝ) ^ θ ≤ c ^ θ :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) hc.1.le hθ.le
      have hmul := mul_le_mul_of_nonneg_left hpow_le hθ1.le
      rw [mul_comm (θ + 1) ((k : ℝ) ^ θ), hslope] at hmul
      exact_mod_cast hmul
    linarith

private def treeMirror {α : Type*} : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node a l r => .node a (treeMirror r) (treeMirror l)

private lemma subtreeCount_treeMirror {α : Type*} (t : BinaryTree α) (w : List Bool) :
    (treeMirror t).subtreeCount w = t.subtreeCount (w.map (!·)) := by
  induction w generalizing t with
  | nil =>
    induction t with
    | nil => rfl
    | node a l r ihl ihr =>
      simp only [List.map_nil, BinaryTree.subtreeCount_nil_word, treeMirror, BinaryTree.numNodes]
      have h1 : (treeMirror r).numNodes = r.numNodes := by simpa using ihr
      have h2 : (treeMirror l).numNodes = l.numNodes := by simpa using ihl
      omega
  | cons b w ih =>
    cases t with
    | nil => simp [treeMirror]
    | node a l r => cases b <;> simp [treeMirror, ih]

private lemma ofSeq_map_strictAnti {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictAnti f) (xs : List α) :
    BinaryTree.ofSeq (xs.map f) = treeMirror ((BinaryTree.ofSeq xs).map f) := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => rfl
    | cons a zs =>
      have hlen_zs : zs.length + 1 = n := by simpa using hlen
      have hfL : (zs.map f).filter (· < f a) = (zs.filter (a < ·)).map f := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun z _ ↦ decide_eq_decide.mpr hf.lt_iff_gt
      have hfR : (zs.map f).filter (f a < ·) = (zs.filter (· < a)).map f := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun z _ ↦ decide_eq_decide.mpr hf.lt_iff_gt
      have ihL := ih (zs.filter (· < a)).length
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega)) _ rfl
      have ihR := ih (zs.filter (a < ·)).length
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega)) _ rfl
      rw [List.map_cons, BinaryTree.ofSeq_cons, BinaryTree.ofSeq_cons, BinaryTree.map,
        treeMirror, hfL, hfR, ihL, ihR]

/-- Fractional moment bound `∫ N_{T(σ)}(w)^θ dℙ ≤ n^θ / (θ + 1)^|w|` for `θ > 0`. -/
theorem integral_rpow_subtreeCount_bstOfPerm_le (n : ℕ)
    (w : List Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∫ σ, ((bstOfPerm σ).subtreeCount w : ℝ) ^ θ ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
      (n : ℝ) ^ θ / (θ + 1) ^ w.length := by
  induction hlen : w.length generalizing n w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw
    simp [integral_const]
  | succ ℓ ih =>
    rcases w with _ | ⟨b, u⟩
    · simp at hlen
    have hu_len : u.length = ℓ := by simpa using hlen
    rcases n with _ | m
    · simp [bstOfPerm_def, BinaryTree.ofTuple_zero, Real.zero_rpow hθ.ne']
    have hfalse : ∀ v : List Bool, v.length = ℓ →
        ∫ σ : Equiv.Perm (Fin (m + 1)),
          ((bstOfPerm σ).subtreeCount (false :: v) : ℝ) ^ θ
            ∂(Equiv.Perm.uniformMeasure (Fin (m + 1))) ≤
          ((m + 1 : ℕ) : ℝ) ^ θ / (θ + 1) ^ (ℓ + 1) := by
      intro v hv_len
      rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
      let fib (r : Fin (m + 1)) : Finset (Equiv.Perm (Fin (m + 1))) :=
        Finset.univ.filter fun σ ↦ σ 0 = r
      have hpart : ∑ σ : Equiv.Perm (Fin (m + 1)),
            ((bstOfPerm σ).subtreeCount (false :: v) : ℝ) ^ θ =
          ∑ r : Fin (m + 1), ∑ σ ∈ fib r,
            ((bstOfPerm σ).subtreeCount (false :: v) : ℝ) ^ θ := by
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      rw [hpart]
      have hfib_le : ∀ r : Fin (m + 1),
          ∑ σ ∈ fib r, ((bstOfPerm σ).subtreeCount (false :: v) : ℝ) ^ θ ≤
            (m.factorial : ℝ) * ((r.1 : ℝ) ^ θ / (θ + 1) ^ ℓ) := by
        intro r
        let emb : Fin r.1 ↪o Fin (m + 1) :=
          ⟨⟨fun j ↦ ⟨j.1, lt_trans j.2 r.2⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩, Iff.rfl⟩
        have hact : ∀ (π : Equiv.Perm (Fin r.1)) (σ : Equiv.Perm (Fin (m + 1))),
            σ ∈ fib r → liftLowerPerm r π * σ ∈ fib r := by
          intro π σ hσ
          have h0 : σ 0 = r := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change liftLowerPerm r π (σ 0) = r
          rw [h0]
          simp [liftLowerPerm]
        have hbij_fib (π : Equiv.Perm (Fin r.1)) :
            ∑ σ ∈ fib r, ((bstOfPerm σ).subtreeCount (false :: v) : ℝ) ^ θ =
              ∑ σ ∈ fib r,
                ((bstOfPerm (liftLowerPerm r π * σ)).subtreeCount (false :: v) : ℝ) ^ θ := by
          have h_app : ∀ (ρ : Equiv.Perm (Fin r.1)) (x : Fin (m + 1)),
              liftLowerPerm r ρ x =
                if hx : x.1 < r.1 then ⟨(ρ ⟨x.1, hx⟩).1, lt_trans (ρ ⟨x.1, hx⟩).2 r.2⟩ else x :=
            fun _ _ ↦ rfl
          have hinv1 : liftLowerPerm r (π⁻¹) * liftLowerPerm r π = 1 := by
            ext x
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
            rw [h_app π x]
            by_cases hx : x.1 < r.1
            · simp only [hx, ↓reduceDIte]
              rw [h_app π⁻¹]
              simp
            · simp only [hx, ↓reduceDIte]
              rw [h_app π⁻¹]
              simp [hx]
          have hinv2 : liftLowerPerm r π * liftLowerPerm r (π⁻¹) = 1 := by
            ext x
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
            rw [h_app π⁻¹ x]
            by_cases hx : x.1 < r.1
            · simp only [hx, ↓reduceDIte]
              rw [h_app π]
              simp
            · simp only [hx, ↓reduceDIte]
              rw [h_app π]
              simp [hx]
          refine Finset.sum_bij (fun σ _ ↦ liftLowerPerm r (π⁻¹) * σ)
            (fun σ hσ ↦ hact π⁻¹ σ hσ) (fun _ _ _ _ h ↦ mul_left_cancel h)
            (fun σ hσ ↦ ⟨liftLowerPerm r π * σ, hact π σ hσ,
              by rw [← mul_assoc, hinv1, one_mul]⟩)
            (fun σ _ ↦ by rw [← mul_assoc, hinv2, one_mul])
        have havg_pt : ∀ σ ∈ fib r,
            ∑ π : Equiv.Perm (Fin r.1),
              ((bstOfPerm (liftLowerPerm r π * σ)).subtreeCount (false :: v) : ℝ) ^ θ ≤
              (r.1.factorial : ℝ) * ((r.1 : ℝ) ^ θ / (θ + 1) ^ ℓ) := by
          intro σ hσ
          have h0 : σ 0 = r := (Finset.mem_filter.mp hσ).2
          let tail : List (Fin (m + 1)) := List.ofFn fun i : Fin m ↦ σ i.succ
          let flt : List (Fin (m + 1)) := tail.filter (· < r)
          have hflt_nd : flt.Nodup := by
            refine (List.nodup_ofFn.mpr (σ.injective.comp (Fin.succ_injective m))).filter _
          have hflt_mem : ∀ x : Fin (m + 1), x ∈ flt ↔ x.1 < r.1 := by
            intro x
            simp only [flt, tail, List.mem_filter, List.mem_ofFn, decide_eq_true_eq, Fin.lt_def]
            refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ?_⟩
            have hne0 : σ⁻¹ x ≠ 0 := fun h ↦ by
              have : x = r := by rw [← h0, ← h]; simp
              rw [this] at hx
              exact lt_irrefl _ hx
            exact ⟨⟨(σ⁻¹ x).pred hne0, by simp⟩, hx⟩
          let fltR : List (Fin r.1) :=
            flt.pmap (fun x hx ↦ (⟨x.1, hx⟩ : Fin r.1)) fun x hx ↦ (hflt_mem x).mp hx
          have hfltR_map : fltR.map emb = flt := by
            dsimp [fltR]
            rw [List.map_pmap]
            exact List.pmap_eq_self.mpr fun x _ ↦ Fin.ext rfl
          have hfltR_nd : fltR.Nodup := by
            rw [← hfltR_map] at hflt_nd
            exact hflt_nd.of_map _
          have hfltR_len : fltR.length = r.1 := by
            have hsub : fltR.toFinset = Finset.univ := by
              ext j
              simp only [List.mem_toFinset, Finset.mem_univ, iff_true, fltR, List.mem_pmap]
              exact ⟨emb j, (hflt_mem (emb j)).mpr j.2, Fin.ext rfl⟩
            have hcard := congrArg Finset.card hsub
            rwa [List.toFinset_card_of_nodup hfltR_nd, Finset.card_univ, Fintype.card_fin] at hcard
          let τ₀ : Equiv.Perm (Fin r.1) := Equiv.ofBijective
            (fun i : Fin r.1 ↦ fltR[i.1]'(by omega))
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
              have hinj := List.nodup_iff_injective_getElem.mp hfltR_nd
              exact Fin.ext (Fin.mk.inj (@hinj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)), by simp⟩)
          have hflt_eq : flt = (List.ofFn τ₀).map emb := by
            rw [← hfltR_map]
            congr 1
            exact List.ext_getElem (by simp [hfltR_len]) fun i hi1 hi2 ↦ by simp [τ₀]
          have htree_π (π : Equiv.Perm (Fin r.1)) :
              (bstOfPerm (liftLowerPerm r π * σ)).subtreeCount (false :: v) =
                (bstOfPerm (π * τ₀)).subtreeCount v := by
            rw [bstOfPerm_def, BinaryTree.ofTuple_def, List.ofFn_succ, BinaryTree.ofSeq_cons,
              BinaryTree.subtreeCount_node_false]
            have hroot : (liftLowerPerm r π * σ) 0 = r := by
              change liftLowerPerm r π (σ 0) = r
              rw [h0]; simp [liftLowerPerm]
            have htail_eq :
                (List.ofFn fun i : Fin m ↦ (liftLowerPerm r π * σ) i.succ).filter
                  (· < (liftLowerPerm r π * σ) 0) = (List.ofFn (π * τ₀)).map emb := by
              rw [hroot]
              have hofFn : (List.ofFn fun i : Fin m ↦ (liftLowerPerm r π * σ) i.succ) =
                  tail.map (liftLowerPerm r π) := by
                dsimp [tail]; rw [List.map_ofFn]; rfl
              rw [hofFn, List.filter_map]
              have hflt_comm :
                  tail.filter ((· < r) ∘ liftLowerPerm r π) = flt := by
                refine List.filter_congr fun x _ ↦ decide_eq_decide.mpr ?_
                dsimp [liftLowerPerm]
                split_ifs with hx
                · simp [Fin.lt_def, (π ⟨x.1, hx⟩).2, hx]
                · simp [Fin.lt_def, hx]
              rw [hflt_comm, hflt_eq, List.map_map, List.map_ofFn, List.map_ofFn]
              congr 1
              funext i
              change liftLowerPerm r π (emb (τ₀ i)) = emb (π (τ₀ i))
              have hlt : (emb (τ₀ i)).1 < r.1 := (τ₀ i).2
              change (if hx : (emb (τ₀ i)).1 < r.1 then
                (⟨(π ⟨(emb (τ₀ i)).1, hx⟩).1, _⟩ : Fin (m + 1)) else emb (τ₀ i)) =
                emb (π (τ₀ i))
              simp only [hlt, ↓reduceDIte]
              rfl
            rw [htail_eq,
              BinaryTree.ofSeq_map_of_strictMonoOn (emb.strictMono.strictMonoOn _),
              BinaryTree.subtreeCount_map, bstOfPerm_def, BinaryTree.ofTuple_def]
          simp_rw [htree_π]
          have hsum_eq : (∑ π : Equiv.Perm (Fin r.1),
                ((bstOfPerm (π * τ₀)).subtreeCount v : ℝ) ^ θ) =
              ∑ ρ : Equiv.Perm (Fin r.1), ((bstOfPerm ρ).subtreeCount v : ℝ) ^ θ :=
            Fintype.sum_equiv (Equiv.mulRight τ₀) _ _ fun _ ↦ rfl
          rw [hsum_eq]
          have hint := ih r.1 v hv_len
          rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul] at hint
          have hpos : 0 < (r.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          exact (inv_mul_le_iff₀ hpos).mp hint
        have hfib_card : (fib r).card = m.factorial := by
          have hinj : _root_.Set.InjOn (fun _ : Fin (m + 1) ↦ r)
              (({0} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by simp
          have hc := Equiv.Perm.card_filter_eqOn_finset (α := Fin (m + 1))
            ({0} : Finset (Fin (m + 1))) (fun _ ↦ r) hinj
          simpa [fib] using hc
        have hsum_eq : (r.1.factorial : ℝ) *
              ∑ σ ∈ fib r, ((bstOfPerm σ).subtreeCount (false :: v) : ℝ) ^ θ =
            ∑ σ ∈ fib r, ∑ π : Equiv.Perm (Fin r.1),
              ((bstOfPerm (liftLowerPerm r π * σ)).subtreeCount (false :: v) : ℝ) ^ θ := by
          rw [Finset.sum_comm]
          have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r.1))).card = r.1.factorial := by
            simp [Fintype.card_perm]
          rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun π _ ↦ hbij_fib π
        have hsum_le :
            ∑ σ ∈ fib r, ∑ π : Equiv.Perm (Fin r.1),
              ((bstOfPerm (liftLowerPerm r π * σ)).subtreeCount (false :: v) : ℝ) ^ θ ≤
              (m.factorial : ℝ) * ((r.1.factorial : ℝ) * ((r.1 : ℝ) ^ θ / (θ + 1) ^ ℓ)) := by
          refine (Finset.sum_le_sum havg_pt).trans ?_
          rw [Finset.sum_const, hfib_card, nsmul_eq_mul]
        have hr_pos : 0 < (r.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        linarith [mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
          (hsum_eq.trans_le hsum_le |>.trans_eq (mul_left_comm _ _ _)) hr_pos) zero_le_one]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hfib_le r)
        (by positivity)).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) ^ θ)]
      have hfac : (((m + 1).factorial : ℝ)⁻¹) * (m.factorial : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one]
      rw [← mul_assoc, hfac]
      have hrng := sum_rpow_range_le hθ (m + 1)
      calc (((m + 1 : ℕ) : ℝ)⁻¹) * ((∑ x ∈ Finset.range (m + 1), (x : ℝ) ^ θ) / (θ + 1) ^ ℓ)
          ≤ (((m + 1 : ℕ) : ℝ)⁻¹) * ((((m + 1 : ℕ) : ℝ) ^ (θ + 1) / (θ + 1)) / (θ + 1) ^ ℓ) := by
            gcongr
        _ = ((m + 1 : ℕ) : ℝ) ^ θ / (θ + 1) ^ (ℓ + 1) := by
            have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
            rw [Real.rpow_add hm1, Real.rpow_one, pow_succ]
            field_simp [hm1.ne']
    cases b
    · exact hfalse u hu_len
    · have hrev : ∫ σ : Equiv.Perm (Fin (m + 1)),
          ((bstOfPerm σ).subtreeCount (true :: u) : ℝ) ^ θ
            ∂(Equiv.Perm.uniformMeasure (Fin (m + 1))) =
        ∫ σ : Equiv.Perm (Fin (m + 1)),
          ((bstOfPerm σ).subtreeCount (false :: u.map (!·)) : ℝ) ^ θ
            ∂(Equiv.Perm.uniformMeasure (Fin (m + 1))) := by
        rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.integral_uniformMeasure]
        congr 1
        rw [← Equiv.sum_comp (Equiv.mulLeft Fin.revPerm)]
        refine Fintype.sum_congr _ _ fun σ ↦ ?_
        congr 2
        have hanti : StrictAnti (Fin.rev : Fin (m + 1) → Fin (m + 1)) := fun _ _ h ↦
          Fin.rev_lt_rev.mpr h
        let ρσ : Equiv.Perm (Fin (m + 1)) := Fin.revPerm * σ
        have hof : BinaryTree.ofTuple (⇑ρσ) =
            treeMirror ((BinaryTree.ofTuple (⇑σ)).map Fin.rev) := by
          rw [BinaryTree.ofTuple_def, BinaryTree.ofTuple_def]
          have hmap : List.ofFn (⇑ρσ) = (List.ofFn (⇑σ)).map Fin.rev := by
            rw [List.map_ofFn]; rfl
          rw [hmap, ofSeq_map_strictAnti hanti]
        have hcnt := subtreeCount_treeMirror ((BinaryTree.ofTuple (⇑σ)).map Fin.rev) (true :: u)
        rw [BinaryTree.subtreeCount_map] at hcnt
        change (bstOfPerm ρσ).subtreeCount (true :: u) =
          (bstOfPerm σ).subtreeCount (false :: List.map (fun x ↦ !x) u)
        rw [bstOfPerm_def, bstOfPerm_def, hof]
        exact hcnt
      rw [hrev]
      exact hfalse (u.map (!·)) (by simp [hu_len])

/-- Chernoff-Markov upper tail inequality `ℙ(k ≤ h(T(σ))) ≤ n^θ (2 / (θ + 1))^k` for `k ≥ 1`
and `θ > 0`. -/
theorem uniformMeasure_real_le_edgeHeight_bstOfPerm_le (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ | k ≤ (bstOfPerm σ).edgeHeight} ≤
      (n : ℝ) ^ θ * (2 / (θ + 1)) ^ k := by
  let W : Finset (List Bool) :=
    (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩
  have hW_card : W.card = 2 ^ k := by
    simp [W]
  have hW_mem : ∀ w : List Bool, w ∈ W ↔ w.length = k := by
    intro w
    simp only [W, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ List.length_ofFn, fun hlen ↦ ?_⟩
    exact ⟨fun i : Fin k ↦ w[i.1]'(by omega),
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp⟩
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      ({σ' : Equiv.Perm (Fin n) | k ≤ (bstOfPerm σ').edgeHeight}.indicator
        (1 : Equiv.Perm (Fin n) → ℝ) σ) ≤
        ∑ w ∈ W, ((bstOfPerm σ).subtreeCount w : ℝ) ^ θ := by
    intro σ
    by_cases hσ : k ≤ (bstOfPerm σ).edgeHeight
    · rw [indicator_of_mem hσ, Pi.one_apply]
      obtain ⟨w₀, hw₀_dom, hw₀_len⟩ := (BinaryTree.le_edgeHeight_iff_exists_wordDom hk).mp hσ
      have hw₀_W : w₀ ∈ W := (hW_mem w₀).mpr hw₀_len
      have hw₀_pos : 1 ≤ (bstOfPerm σ).subtreeCount w₀ :=
        BinaryTree.pos_subtreeCount_iff.mpr hw₀_dom
      have h1 : (1 : ℝ) ≤ ((bstOfPerm σ).subtreeCount w₀ : ℝ) ^ θ :=
        Real.one_le_rpow (by exact_mod_cast hw₀_pos) hθ.le
      exact h1.trans (Finset.single_le_sum
        (f := fun w : List Bool ↦ ((bstOfPerm σ).subtreeCount w : ℝ) ^ θ)
        (fun w _ ↦ by positivity) hw₀_W)
    · rw [indicator_of_notMem hσ]
      positivity
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have hprob : μ.real {σ | k ≤ (bstOfPerm σ).edgeHeight} =
      ∫ σ, {σ' | k ≤ (bstOfPerm σ').edgeHeight}.indicator
        (1 : Equiv.Perm (Fin n) → ℝ) σ ∂μ := by
    exact (integral_indicator_one (.of_discrete)).symm
  rw [hprob]
  refine (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hpt).trans ?_
  rw [integral_finset_sum_aux μ W fun w _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  have hsum_le : ∑ w ∈ W, ∫ σ, ((bstOfPerm σ).subtreeCount w : ℝ) ^ θ ∂μ ≤
      ∑ _w ∈ W, (n : ℝ) ^ θ / (θ + 1) ^ k := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hlen : w.length = k := (hW_mem w).mp hw
    simpa only [hlen] using integral_rpow_subtreeCount_bstOfPerm_le n w hθ
  refine hsum_le.trans ?_
  rw [Finset.sum_const, hW_card, nsmul_eq_mul, div_pow]
  push_cast
  ring_nf
  rfl

/-- Upper convergence in probability `ℙ(h(T(σ)) / log n > c* + ε) → 0` as `n → ∞`. -/
theorem tendsto_uniformMeasure_real_edgeHeight_bstOfPerm_gt
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real
      {σ | devroyeConstant + ε < ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)})
      atTop (𝓝 0) := by
  let c := devroyeConstant + ε
  have hc_gt : devroyeConstant < c := by dsimp [c]; linarith
  have hc2 : 2 < c := two_lt_devroyeConstant.trans hc_gt
  have hlt1 : c * Real.log (2 * Real.exp 1 / c) < 1 :=
    (mul_log_lt_one_iff_devroyeConstant_lt hc2.le).mpr hc_gt
  let δ := 1 - c * Real.log (2 * Real.exp 1 / c)
  have hδ : 0 < δ := sub_pos.mpr hlt1
  have hlim_exp : Tendsto (fun n : ℕ ↦ Real.exp (-δ * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h1 := Tendsto.const_mul_atTop hδ
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    exact h2.congr fun n ↦ by dsimp; ring_nf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let k : ℕ := ⌈c * Real.log (n : ℝ)⌉₊
  have hk_ge : c * Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hsub : {σ : Equiv.Perm (Fin n) | c < ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)} ⊆
      {σ | k ≤ (bstOfPerm σ).edgeHeight} := by
    intro σ hσ
    change c < ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) at hσ
    rw [lt_div_iff₀ hlog_pos] at hσ
    exact Nat.ceil_le.mpr hσ.le
  have htail := uniformMeasure_real_le_edgeHeight_bstOfPerm_le n hk1 (θ := c - 1) (by linarith)
  have hθ1 : c - 1 + 1 = c := by ring
  rw [hθ1] at htail
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans ?_)
  have h2c_pos : 0 < 2 / c := by positivity
  have h2c_le1 : 2 / c ≤ 1 := (div_le_one (by positivity)).mpr hc2.le
  have hpow_le : (2 / c) ^ k ≤ (2 / c) ^ (c * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h2c_pos h2c_le1 hk_ge
  refine (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos h2c_pos, ← Real.exp_add]
  refine le_of_eq (congrArg Real.exp ?_)
  have hlog2e : Real.log (2 * Real.exp 1 / c) = Real.log (2 / c) + 1 := by
    have : 2 * Real.exp 1 / c = (2 / c) * Real.exp 1 := by ring
    rw [this, Real.log_mul h2c_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  dsimp [δ]
  rw [hlog2e]
  ring

/-- Uniform `L^p` moment bound (`p > 0`, `n ≥ 2`) for `(h(T(σ)) / log n)^p` under
`uniformMeasure`. -/
theorem exists_integral_rpow_edgeHeight_div_log_bstOfPerm_le
    {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∫ σ, (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)) ^ p
        ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤ C := by
  let m : ℕ := ⌈p⌉₊
  have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  let a : ℝ := 4 * Real.exp 1
  have ha_gt4 : 4 < a := by
    have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    dsimp [a]; linarith
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by norm_num)
  let S : ℝ := ∑' k : ℕ, (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := a ^ p + S / (Real.log 2) ^ p
  refine ⟨C, by positivity, fun n hn2 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_ge
  let K : ℕ := ⌈a * Real.log (n : ℝ)⌉₊
  have hK_ge : a * Real.log (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)) ^ p ≤
        a ^ p + ∑ k ∈ Finset.Ico K n,
          ((k : ℝ) ^ m / (Real.log 2) ^ p) *
            {σ' : Equiv.Perm (Fin n) | k ≤ (bstOfPerm σ').edgeHeight}.indicator
              (1 : Equiv.Perm (Fin n) → ℝ) σ := by
    intro σ
    by_cases hlt : (bstOfPerm σ).edgeHeight < K
    · have hlt_r : ((bstOfPerm σ).edgeHeight : ℝ) < a * Real.log (n : ℝ) := by
        by_contra hge
        exact not_le_of_gt hlt (Nat.ceil_le.mpr (not_lt.mp hge))
      have hdiv : ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) ≤ a :=
        (div_le_iff₀ hlog_pos).mpr hlt_r.le
      have hrpow : (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)) ^ p ≤ a ^ p :=
        Real.rpow_le_rpow (by positivity) hdiv hp.le
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico K n,
          ((k : ℝ) ^ m / (Real.log 2) ^ p) *
            {σ' : Equiv.Perm (Fin n) | k ≤ (bstOfPerm σ').edgeHeight}.indicator
              (1 : Equiv.Perm (Fin n) → ℝ) σ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      linarith
    · push Not at hlt
      let k₀ := (bstOfPerm σ).edgeHeight
      have hk₀_lt : k₀ < n := edgeHeight_bstOfPerm_lt (by omega) σ
      have hk₀_mem : k₀ ∈ Finset.Ico K n := Finset.mem_Ico.mpr ⟨hlt, hk₀_lt⟩
      have hk₀_1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (hK1.trans hlt)
      have hterm : (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)) ^ p ≤
          ((k₀ : ℝ) ^ m / (Real.log 2) ^ p) *
            {σ' : Equiv.Perm (Fin n) | k₀ ≤ (bstOfPerm σ').edgeHeight}.indicator
              (1 : Equiv.Perm (Fin n) → ℝ) σ := by
        rw [indicator_of_mem (le_rfl : k₀ ≤ (bstOfPerm σ).edgeHeight), Pi.one_apply, mul_one,
          Real.div_rpow (Nat.cast_nonneg k₀) hlog_pos.le]
        have h1 : (k₀ : ℝ) ^ p ≤ (k₀ : ℝ) ^ m := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hk₀_1 hpm
        have h2 : (Real.log 2) ^ p ≤ (Real.log (n : ℝ)) ^ p :=
          Real.rpow_le_rpow hlog2.le hlog_ge hp.le
        exact div_le_div₀ (by positivity) h1 (by positivity) h2
      have hle_sum : (((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)) ^ p ≤
          ∑ k ∈ Finset.Ico K n, ((k : ℝ) ^ m / (Real.log 2) ^ p) *
            {σ' : Equiv.Perm (Fin n) | k ≤ (bstOfPerm σ').edgeHeight}.indicator
              (1 : Equiv.Perm (Fin n) → ℝ) σ :=
        hterm.trans (Finset.single_le_sum
          (f := fun k : ℕ ↦ ((k : ℝ) ^ m / (Real.log 2) ^ p) *
            {σ' : Equiv.Perm (Fin n) | k ≤ (bstOfPerm σ').edgeHeight}.indicator
              (1 : Equiv.Perm (Fin n) → ℝ) σ)
          (fun k _ ↦ mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          hk₀_mem)
      have ha_pos : 0 ≤ a ^ p := by positivity
      linarith
  refine (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hpt).trans ?_
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _), integral_const, probReal_univ, one_smul,
    integral_finset_sum_aux μ _ fun k _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  refine add_le_add le_rfl ?_
  have htail_bound : ∀ k ∈ Finset.Ico K n,
      ∫ σ, ((k : ℝ) ^ m / (Real.log 2) ^ p) *
          {σ' : Equiv.Perm (Fin n) | k ≤ (bstOfPerm σ').edgeHeight}.indicator
            (1 : Equiv.Perm (Fin n) → ℝ) σ ∂μ ≤
        ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) / (Real.log 2) ^ p := by
    intro k hk
    have hk_ge_K : K ≤ k := (Finset.mem_Ico.mp hk).1
    have hk1 : 1 ≤ k := hK1.trans hk_ge_K
    rw [integral_const_mul, integral_indicator_one (.of_discrete)]
    have hch := uniformMeasure_real_le_edgeHeight_bstOfPerm_le n hk1 (θ := a - 1) (by linarith)
    have ha1 : a - 1 + 1 = a := by ring
    rw [ha1] at hch
    have h2a : 2 / a = (1 / 2 : ℝ) * (Real.exp 1)⁻¹ := by
      dsimp [a]; field_simp [(Real.exp_pos 1).ne']; ring
    have hrew_ch : (n : ℝ) ^ (a - 1) * (2 / a) ^ k =
        Real.exp (Real.log (n : ℝ) * (a - 1) + -(k : ℝ)) * (1 / 2 : ℝ) ^ k := by
      rw [h2a, mul_pow, inv_pow, ← Real.exp_nat_mul, mul_one,
        Real.rpow_def_of_pos hn_pos, ← Real.exp_neg, Real.exp_add]
      ring
    rw [hrew_ch] at hch
    have hexp_le1 : Real.exp (Real.log (n : ℝ) * (a - 1) + -(k : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hk_r : a * Real.log (n : ℝ) ≤ (k : ℝ) := hK_ge.trans (by exact_mod_cast hk_ge_K)
      linarith
    have hprob_le : μ.real {σ | k ≤ (bstOfPerm σ).edgeHeight} ≤ (1 / 2 : ℝ) ^ k :=
      hch.trans (mul_le_of_le_one_left (by positivity) hexp_le1)
    calc ((k : ℝ) ^ m / (Real.log 2) ^ p) * μ.real {σ | k ≤ (bstOfPerm σ).edgeHeight}
        ≤ ((k : ℝ) ^ m / (Real.log 2) ^ p) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hprob_le (by positivity)
      _ = ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) / (Real.log 2) ^ p := by ring
  refine (Finset.sum_le_sum htail_bound).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (hsum.sum_le_tsum (Finset.Ico K n) fun k _ ↦ by positivity) (by positivity)

end UniformPermutationBst

end ProbabilityTheory
