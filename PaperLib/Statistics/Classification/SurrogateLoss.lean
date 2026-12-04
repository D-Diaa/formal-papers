module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import PaperLib.Analysis.Convex.AtomicGauge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Multiclass Classification Surrogate Losses

Reusable theory of multiclass classification surrogate losses under the largest-argmax decision
rule `pred x = max (argmax_i x_i)` on `Fin k → ℝ`.

## Main definitions

* `Statistics.Classification.vecMax`, `argmaxFinset`, `argmaxSet`, `pred`, `marginGap`:
  coordinate maximum, argmax set, largest-argmax prediction map, and top-two margin gap.
* `Statistics.Classification.discontinuousSurrogate`, `softmaxSurrogate`: indicator and softmax
  multiclass surrogates.
* `Statistics.Classification.surrogateRisk`, `surrogateRiskSupEReal`, `surrogateRiskSup`,
  `suboptimalSurrogateRiskSupEReal`, `imageSet`: conditional surrogate reward, optimal and
  suboptimal extended-real suprema, and support-function link to `Convex.erealSupportFun`.
* `Statistics.Classification.IsSingleStageCalibrated`, `HasLinearOptimalRisk`,
  `HasAsymptoticIndicatorLimit`, `HasQuadraticTailDecay`, `IsSymmetricSurrogate`,
  `IsLipschitzSurrogate`: calibration and structural regularity predicates.
-/

public section

namespace Statistics.Classification

open scoped BigOperators InnerProductSpace

/-! ### Coordinate maximum -/

/-- The maximum coordinate of a nonempty finite real vector `x : Fin k → ℝ`. -/
def vecMax {k : ℕ} [NeZero k] (x : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Definitional expansion of `vecMax`. -/
theorem vecMax_def {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    vecMax x = Finset.univ.sup' Finset.univ_nonempty x := by rfl

/-- Every coordinate of `x` is at most `vecMax x`. -/
theorem le_vecMax {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) : x i ≤ vecMax x :=
  Finset.le_sup' x (Finset.mem_univ i)

/-- `vecMax x ≤ c` if and only if every coordinate of `x` is at most `c`. -/
@[simp] theorem vecMax_le_iff {k : ℕ} [NeZero k] {x : Fin k → ℝ} {c : ℝ} :
    vecMax x ≤ c ↔ ∀ i : Fin k, x i ≤ c := by
  simp [vecMax_def, Finset.sup'_le_iff]

/-- Some coordinate attains `vecMax x`. -/
theorem exists_eq_vecMax {k : ℕ} [NeZero k] (x : Fin k → ℝ) : ∃ i : Fin k, x i = vecMax x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

/-- The maximum coordinate of a constant vector equals the constant. -/
@[simp] theorem vecMax_const {k : ℕ} [NeZero k] (c : ℝ) : vecMax (fun _ : Fin k ↦ c) = c := by
  apply le_antisymm (vecMax_le_iff.mpr fun _ ↦ le_rfl)
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin k))
  exact le_vecMax (fun _ : Fin k ↦ c) i

/-- Nonnegative scalar multiplication scales `vecMax` linearly. -/
theorem vecMax_smul_nonneg {k : ℕ} [NeZero k] {c : ℝ} (hc : 0 ≤ c) (x : Fin k → ℝ) :
    vecMax (c • x) = c * vecMax x := by
  apply le_antisymm (vecMax_le_iff.mpr fun i ↦ mul_le_mul_of_nonneg_left (le_vecMax x i) hc)
  obtain ⟨i, hi⟩ := exists_eq_vecMax x
  calc c * vecMax x = (c • x) i := by simp [hi]
    _ ≤ vecMax (c • x) := le_vecMax (c • x) i

/-- Positive scalar multiplication scales `vecMax` linearly. -/
theorem vecMax_smul_pos {k : ℕ} [NeZero k] {c : ℝ} (hc : 0 < c) (x : Fin k → ℝ) :
    vecMax (c • x) = c * vecMax x :=
  vecMax_smul_nonneg hc.le x

/-- Adding a constant to every coordinate shifts `vecMax` by that constant. -/
theorem vecMax_add_const {k : ℕ} [NeZero k] (x : Fin k → ℝ) (c : ℝ) :
    vecMax (fun i ↦ x i + c) = vecMax x + c := by
  apply le_antisymm (vecMax_le_iff.mpr fun i ↦ add_le_add (le_vecMax x i) le_rfl)
  obtain ⟨i, hi⟩ := exists_eq_vecMax x
  calc vecMax x + c = x i + c := by rw [hi]
    _ ≤ vecMax (fun j ↦ x j + c) := le_vecMax (fun j ↦ x j + c) i

/-- A coordinatewise nonnegative vector has nonnegative maximum coordinate. -/
theorem vecMax_nonneg_of_nonneg {k : ℕ} [NeZero k] {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ vecMax x := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin k))
  exact (hx i).trans (le_vecMax x i)

private theorem continuous_finset_sup' {k : ℕ} (s : Finset (Fin k)) (hs : s.Nonempty) :
    Continuous (fun x : Fin k → ℝ ↦ s.sup' hs x) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x : Fin k → ℝ ↦ (Finset.cons a t ha).sup' hs x) =
          fun x ↦ max (x a) (t.sup' ht x) := funext fun x ↦ Finset.sup'_cons ht x
      rw [heq]; exact (continuous_apply a).max (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      have heq : (fun x : Fin k → ℝ ↦ (Finset.cons a ∅ ha).sup' hs x) = fun x ↦ x a :=
        funext fun x ↦ by simp
      rw [heq]; exact continuous_apply a

/-- `vecMax` is continuous on `Fin k → ℝ`. -/
theorem continuous_vecMax {k : ℕ} [NeZero k] : Continuous (vecMax (k := k)) :=
  continuous_finset_sup' Finset.univ Finset.univ_nonempty

/-- `vecMax` is Borel measurable on `Fin k → ℝ`. -/
theorem measurable_vecMax {k : ℕ} [NeZero k] : Measurable (vecMax (k := k)) :=
  continuous_vecMax.measurable

/-! ### Argmax sets and largest-argmax prediction -/

/-- The finite set of coordinates attaining `vecMax x`. -/
noncomputable def argmaxFinset {k : ℕ} [NeZero k] (x : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter (fun i ↦ x i = vecMax x)

/-- Definitional expansion of `argmaxFinset`. -/
theorem argmaxFinset_def {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    argmaxFinset x = Finset.univ.filter (fun i ↦ x i = vecMax x) := by rfl

/-- The set of coordinates attaining `vecMax x`. -/
def argmaxSet {k : ℕ} [NeZero k] (x : Fin k → ℝ) : Set (Fin k) :=
  {i : Fin k | x i = vecMax x}

/-- Definitional expansion of `argmaxSet`. -/
theorem argmaxSet_def {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    argmaxSet x = {i : Fin k | x i = vecMax x} := by rfl

/-- Membership characterization for `argmaxFinset`. -/
@[simp, grind =] theorem mem_argmaxFinset {k : ℕ} [NeZero k] {x : Fin k → ℝ} {i : Fin k} :
    i ∈ argmaxFinset x ↔ x i = vecMax x := by simp [argmaxFinset_def]

/-- Membership characterization for `argmaxSet`. -/
@[simp, grind =] theorem mem_argmaxSet {k : ℕ} [NeZero k] {x : Fin k → ℝ} {i : Fin k} :
    i ∈ argmaxSet x ↔ x i = vecMax x := by rfl

/-- Coercion of `argmaxFinset x` to `Set (Fin k)` equals `argmaxSet x`. -/
@[simp] theorem coe_argmaxFinset {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    (argmaxFinset x : Set (Fin k)) = argmaxSet x := by ext i; simp

/-- `argmaxFinset x` is always nonempty. -/
theorem argmaxFinset_nonempty {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    (argmaxFinset x).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_vecMax x
  exact ⟨i, mem_argmaxFinset.mpr hi⟩

/-- `argmaxSet x` is always nonempty. -/
theorem argmaxSet_nonempty {k : ℕ} [NeZero k] (x : Fin k → ℝ) : (argmaxSet x).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_vecMax x
  exact ⟨i, hi⟩

/-- The largest-argmax prediction map: returns the largest index attaining `vecMax x`. -/
noncomputable def pred {k : ℕ} [NeZero k] (x : Fin k → ℝ) : Fin k :=
  (argmaxFinset x).max' (argmaxFinset_nonempty x)

/-- Definitional expansion of `pred`. -/
theorem pred_def {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    pred x = (argmaxFinset x).max' (argmaxFinset_nonempty x) := by rfl

/-- `pred x` belongs to `argmaxFinset x`. -/
theorem pred_mem_argmaxFinset {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    pred x ∈ argmaxFinset x :=
  Finset.max'_mem (argmaxFinset x) (argmaxFinset_nonempty x)

/-- `pred x` belongs to `argmaxSet x`. -/
theorem pred_mem_argmaxSet {k : ℕ} [NeZero k] (x : Fin k → ℝ) : pred x ∈ argmaxSet x :=
  mem_argmaxFinset.mp (pred_mem_argmaxFinset x)

/-- Evaluating `x` at `pred x` gives `vecMax x`. -/
theorem apply_pred_eq_vecMax {k : ℕ} [NeZero k] (x : Fin k → ℝ) : x (pred x) = vecMax x :=
  pred_mem_argmaxSet x

/-- Any coordinate attaining `vecMax x` is at most `pred x`. -/
theorem le_pred_of_eq_vecMax {k : ℕ} [NeZero k] {x : Fin k → ℝ} {i : Fin k}
    (hi : x i = vecMax x) : i ≤ pred x :=
  Finset.le_max' (argmaxFinset x) i (mem_argmaxFinset.mpr hi)

/-- Characterization of `pred x = j`: `j` attains `vecMax x` and dominates all maximizers. -/
theorem pred_eq_iff {k : ℕ} [NeZero k] {x : Fin k → ℝ} {j : Fin k} :
    pred x = j ↔ x j = vecMax x ∧ ∀ i : Fin k, x i = vecMax x → i ≤ j := by
  constructor
  · rintro rfl; exact ⟨apply_pred_eq_vecMax x, fun _ hi ↦ le_pred_of_eq_vecMax hi⟩
  · rintro ⟨hj, hmax⟩
    exact le_antisymm (hmax (pred x) (apply_pred_eq_vecMax x)) (le_pred_of_eq_vecMax hj)

/-- If `j` is the unique strict maximizer of `x`, then `pred x = j`. -/
theorem pred_eq_of_strict_max {k : ℕ} [NeZero k] {x : Fin k → ℝ} {j : Fin k}
    (hj : ∀ i ≠ j, x i < x j) : pred x = j := by
  have hmax : x j = vecMax x := le_antisymm (le_vecMax x j) <|
    vecMax_le_iff.mpr fun i ↦ if h : i = j then h ▸ le_rfl else (hj i h).le
  rw [pred_eq_iff]
  refine ⟨hmax, fun i hi ↦ ?_⟩
  by_contra hlt
  have hne : i ≠ j := fun heq ↦ hlt heq.le
  linarith [hj i hne, hi, hmax]

/-- Positive scalar multiplication preserves `pred`. -/
theorem pred_smul_pos {k : ℕ} [NeZero k] {c : ℝ} (hc : 0 < c) (x : Fin k → ℝ) :
    pred (c • x) = pred x := by
  rw [pred_eq_iff]
  refine ⟨by simp [vecMax_smul_pos hc, apply_pred_eq_vecMax x], fun i hi ↦ ?_⟩
  have hi' : c * x i = c * vecMax x := by simpa [vecMax_smul_pos hc] using hi
  exact le_pred_of_eq_vecMax (mul_left_cancel₀ hc.ne' hi')

/-- Adding a constant to every coordinate preserves `pred`. -/
theorem pred_add_const {k : ℕ} [NeZero k] (x : Fin k → ℝ) (c : ℝ) :
    pred (fun i ↦ x i + c) = pred x := by
  rw [pred_eq_iff]
  refine ⟨by simp [vecMax_add_const, apply_pred_eq_vecMax x], fun i hi ↦ ?_⟩
  rw [vecMax_add_const] at hi
  exact le_pred_of_eq_vecMax (add_right_cancel hi)

/-- `pred` is Borel measurable on `Fin k → ℝ`. -/
theorem measurable_pred {k : ℕ} [NeZero k] : Measurable (pred (k := k)) := by
  refine measurable_to_countable' fun j ↦ ?_
  have hpre : pred ⁻¹' {j} =
      {x : Fin k → ℝ | x j = vecMax x} ∩
        ⋂ i : {i : Fin k // j < i}, {x : Fin k → ℝ | x i.1 < vecMax x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Subtype.forall, pred_eq_iff]
    constructor
    · rintro ⟨hj, hle⟩
      exact ⟨hj, fun i hji ↦ lt_of_le_of_ne (le_vecMax x i) fun heq ↦
        not_le_of_gt hji (hle i heq)⟩
    · rintro ⟨hj, hlt⟩
      refine ⟨hj, fun i hi ↦ ?_⟩
      by_contra hnotle
      exact ne_of_lt (hlt i (lt_of_not_ge hnotle)) hi
  rw [hpre]
  exact (measurableSet_eq_fun (measurable_pi_apply j) measurable_vecMax).inter <|
    MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply i.1) measurable_vecMax

/-! ### Margin gap -/

/-- The gap between `vecMax x` and the largest coordinate outside `pred x` (or `0` if `k = 1`). -/
noncomputable def marginGap {k : ℕ} [NeZero k] (x : Fin k → ℝ) : ℝ :=
  if h : (Finset.univ.erase (pred x)).Nonempty then
    vecMax x - (Finset.univ.erase (pred x)).sup' h x
  else 0

/-- Definitional expansion of `marginGap`. -/
theorem marginGap_def {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    marginGap x =
      if h : (Finset.univ.erase (pred x)).Nonempty then
        vecMax x - (Finset.univ.erase (pred x)).sup' h x
      else 0 := by rfl

/-- When `2 ≤ k`, erasing `pred x` from `Finset.univ` leaves a nonempty finset. -/
theorem erase_pred_nonempty {k : ℕ} [NeZero k] (hk : 2 ≤ k) (x : Fin k → ℝ) :
    (Finset.univ.erase (pred x)).Nonempty := by
  have hcard : 0 < (Finset.univ.erase (pred x)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  exact Finset.card_pos.mp hcard

/-- Explicit formula for `marginGap x` whenever `Finset.univ.erase (pred x)` is nonempty. -/
theorem marginGap_eq_sub_sup' {k : ℕ} [NeZero k] (x : Fin k → ℝ)
    (h : (Finset.univ.erase (pred x)).Nonempty) :
    marginGap x = vecMax x - (Finset.univ.erase (pred x)).sup' h x := by
  rw [marginGap_def]; split_ifs; rfl

/-- `marginGap x` is always nonnegative. -/
theorem marginGap_nonneg {k : ℕ} [NeZero k] (x : Fin k → ℝ) : 0 ≤ marginGap x := by
  rw [marginGap_def]
  split_ifs with h
  · exact sub_nonneg.mpr (Finset.sup'_le _ _ fun i _ ↦ le_vecMax x i)
  · exact le_rfl

/-- For `2 ≤ k`, `marginGap x > 0` if and only if `pred x` is the unique strict maximizer. -/
theorem marginGap_pos_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k) (x : Fin k → ℝ) :
    0 < marginGap x ↔ ∀ i ≠ pred x, x i < x (pred x) := by
  have hne := erase_pred_nonempty hk x
  rw [marginGap_eq_sub_sup' x hne, sub_pos, apply_pred_eq_vecMax x, Finset.sup'_lt_iff]
  simp

/-- Positive scalar multiplication scales `marginGap` linearly. -/
theorem marginGap_smul_pos {k : ℕ} [NeZero k] {c : ℝ} (hc : 0 < c) (x : Fin k → ℝ) :
    marginGap (c • x) = c * marginGap x := by
  rw [marginGap_def, marginGap_def, pred_smul_pos hc]
  split_ifs with h
  · rw [vecMax_smul_pos hc]
    have hsup : (Finset.univ.erase (pred x)).sup' h (c • x) =
        c * (Finset.univ.erase (pred x)).sup' h x := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i hi ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' x hi) hc.le
      · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' h x
        calc c * (Finset.univ.erase (pred x)).sup' h x = (c • x) i := by simp [heq]
          _ ≤ (Finset.univ.erase (pred x)).sup' h (c • x) := Finset.le_sup' (c • x) hi
    rw [hsup, mul_sub]
  · ring

/-- `marginGap` is Borel measurable on `Fin k → ℝ`. -/
theorem measurable_marginGap {k : ℕ} [NeZero k] : Measurable (marginGap (k := k)) := by
  let g : Fin k → (Fin k → ℝ) → ℝ := fun j x ↦
    if h : (Finset.univ.erase j).Nonempty then
      vecMax x - (Finset.univ.erase j).sup' h x
    else 0
  have heq : marginGap (k := k) =
      fun x ↦ ∑ j : Fin k, Set.indicator (pred ⁻¹' {j}) (g j) x := by
    ext x
    rw [Finset.sum_eq_single (pred x)]
    · simp [g, marginGap_def]
    · intro j _ hj; simp [Set.indicator_of_notMem, hj.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hg : Measurable (g j) := by
    by_cases h : (Finset.univ.erase j).Nonempty
    · have hgj : g j = fun x ↦ vecMax x - (Finset.univ.erase j).sup' h x :=
        funext fun x ↦ by simp only [g]; split_ifs; rfl
      rw [hgj]
      exact measurable_vecMax.sub (continuous_finset_sup' (Finset.univ.erase j) h).measurable
    · have hgj : g j = fun _ ↦ (0 : ℝ) :=
        funext fun x ↦ by simp only [g]; split_ifs; rfl
      rw [hgj]; exact measurable_const
  exact hg.indicator (measurable_pred (measurableSet_singleton j))

/-! ### Discontinuous indicator surrogate -/

/-- The discontinuous indicator surrogate mapping `x` to the basis vector at `pred x`. -/
noncomputable def discontinuousSurrogate {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  if i = pred x then 1 else 0

/-- Definitional expansion of `discontinuousSurrogate`. -/
theorem discontinuousSurrogate_def {k : ℕ} [NeZero k] :
    discontinuousSurrogate (k := k) = fun x i ↦ if i = pred x then 1 else 0 := by rfl

/-- Evaluation of `discontinuousSurrogate` at `x` and `i`. -/
@[simp, grind =] theorem discontinuousSurrogate_apply {k : ℕ} [NeZero k]
    (x : Fin k → ℝ) (i : Fin k) :
    discontinuousSurrogate x i = if i = pred x then 1 else 0 := by rfl

/-- `discontinuousSurrogate` takes nonnegative values. -/
theorem discontinuousSurrogate_nonneg {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    0 ≤ discontinuousSurrogate x i := by
  rw [discontinuousSurrogate_apply]; split_ifs <;> norm_num

/-- `discontinuousSurrogate` is bounded above by `1`. -/
theorem discontinuousSurrogate_le_one {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    discontinuousSurrogate x i ≤ 1 := by
  rw [discontinuousSurrogate_apply]; split_ifs <;> norm_num

/-- `discontinuousSurrogate x` equals `1` at `pred x`. -/
theorem discontinuousSurrogate_pred {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    discontinuousSurrogate x (pred x) = 1 := by simp

/-- The coordinates of `discontinuousSurrogate x` sum to `1`. -/
theorem sum_discontinuousSurrogate {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    ∑ i : Fin k, discontinuousSurrogate x i = 1 := by simp

/-! ### Conditional surrogate risk and optimal risk functionals -/

/-- The conditional surrogate reward `∑ i, p i * φ x i`. -/
def surrogateRisk {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (x p : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, p i * φ x i

/-- Definitional expansion of `surrogateRisk`. -/
theorem surrogateRisk_def {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (x p : Fin k → ℝ) :
    surrogateRisk φ x p = ∑ i : Fin k, p i * φ x i := by rfl

/-- For `discontinuousSurrogate`, the conditional surrogate risk equals `p (pred x)`. -/
theorem surrogateRisk_discontinuous {k : ℕ} [NeZero k] (x p : Fin k → ℝ) :
    surrogateRisk discontinuousSurrogate x p = p (pred x) := by
  simp [surrogateRisk_def]

/-- `surrogateRisk` is homogeneous in the probability/weight vector `p`. -/
theorem surrogateRisk_smul_right {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ)
    (x : Fin k → ℝ) (c : ℝ) (p : Fin k → ℝ) :
    surrogateRisk φ x (c • p) = c * surrogateRisk φ x p := by
  simp [surrogateRisk_def, Finset.mul_sum, mul_assoc]

/-- `surrogateRisk` is additive in the probability/weight vector `p`. -/
theorem surrogateRisk_add_right {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ)
    (x p q : Fin k → ℝ) :
    surrogateRisk φ x (p + q) = surrogateRisk φ x p + surrogateRisk φ x q := by
  simp [surrogateRisk_def, add_mul, Finset.sum_add_distrib]

/-- `surrogateRisk` is nonnegative whenever both `p` and `φ x` are coordinatewise nonnegative. -/
theorem surrogateRisk_nonneg {k : ℕ} {φ : (Fin k → ℝ) → Fin k → ℝ} {x p : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hφ : ∀ i, 0 ≤ φ x i) : 0 ≤ surrogateRisk φ x p :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hφ i)

/-- The extended-real supremum conditional surrogate reward over all score vectors `x`. -/
noncomputable def surrogateRiskSupEReal {k : ℕ}
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) : EReal :=
  ⨆ x : Fin k → ℝ, (surrogateRisk φ x p : EReal)

/-- Definitional expansion of `surrogateRiskSupEReal`. -/
theorem surrogateRiskSupEReal_def {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) :
    surrogateRiskSupEReal φ p = ⨆ x : Fin k → ℝ, (surrogateRisk φ x p : EReal) := by rfl

/-- The real-valued supremum conditional surrogate reward over all score vectors `x`. -/
noncomputable def surrogateRiskSup {k : ℕ}
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) : ℝ :=
  ⨆ x : Fin k → ℝ, surrogateRisk φ x p

/-- Definitional expansion of `surrogateRiskSup`. -/
theorem surrogateRiskSup_def {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) :
    surrogateRiskSup φ p = ⨆ x : Fin k → ℝ, surrogateRisk φ x p := by rfl

/-- Every score vector `x` gives a lower bound on `surrogateRiskSupEReal φ p`. -/
theorem le_surrogateRiskSupEReal {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (x p : Fin k → ℝ) :
    (surrogateRisk φ x p : EReal) ≤ surrogateRiskSupEReal φ p :=
  le_iSup (fun x ↦ (surrogateRisk φ x p : EReal)) x

/-- `surrogateRiskSupEReal φ p ≤ t` iff every score vector `x` satisfies
`surrogateRisk φ x p ≤ t`. -/
theorem surrogateRiskSupEReal_le_iff {k : ℕ} {φ : (Fin k → ℝ) → Fin k → ℝ}
    {p : Fin k → ℝ} {t : EReal} :
    surrogateRiskSupEReal φ p ≤ t ↔ ∀ x : Fin k → ℝ, (surrogateRisk φ x p : EReal) ≤ t :=
  iSup_le_iff

/-- When the surrogate risk is bounded above, `surrogateRiskSupEReal` coerces from
`surrogateRiskSup`. -/
theorem surrogateRiskSupEReal_eq_coe {k : ℕ} {φ : (Fin k → ℝ) → Fin k → ℝ} {p : Fin k → ℝ}
    (hbdd : BddAbove (Set.range (fun x ↦ surrogateRisk φ x p))) :
    surrogateRiskSupEReal φ p = (surrogateRiskSup φ p : EReal) := by
  have hle : surrogateRiskSupEReal φ p ≤ (surrogateRiskSup φ p : EReal) :=
    surrogateRiskSupEReal_le_iff.mpr fun x ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd x)
  apply le_antisymm hle
  have hbot : surrogateRiskSupEReal φ p ≠ ⊥ := fun heq ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (heq ▸ le_surrogateRiskSupEReal φ 0 p))
  have htop : surrogateRiskSupEReal φ p ≠ ⊤ := fun heq ↦
    EReal.coe_ne_top _ (top_le_iff.mp (heq ▸ hle))
  have hcoe : ((surrogateRiskSupEReal φ p).toReal : EReal) = surrogateRiskSupEReal φ p :=
    EReal.coe_toReal htop hbot
  rw [← hcoe, EReal.coe_le_coe_iff]
  refine ciSup_le fun x ↦ EReal.coe_le_coe_iff.mp ?_
  rw [hcoe]
  exact le_surrogateRiskSupEReal φ x p

/-- When the surrogate risk is bounded above, `(surrogateRiskSupEReal φ p).toReal` equals
`surrogateRiskSup φ p`. -/
theorem toReal_surrogateRiskSupEReal_eq {k : ℕ} {φ : (Fin k → ℝ) → Fin k → ℝ} {p : Fin k → ℝ}
    (hbdd : BddAbove (Set.range (fun x ↦ surrogateRisk φ x p))) :
    (surrogateRiskSupEReal φ p).toReal = surrogateRiskSup φ p := by
  rw [surrogateRiskSupEReal_eq_coe hbdd, EReal.toReal_coe]

/-- The extended-real optimal risk of `discontinuousSurrogate` equals `vecMax p`. -/
theorem surrogateRiskSupEReal_discontinuous {k : ℕ} [NeZero k] (p : Fin k → ℝ) :
    surrogateRiskSupEReal discontinuousSurrogate p = (vecMax p : EReal) := by
  apply le_antisymm
  · exact surrogateRiskSupEReal_le_iff.mpr fun x ↦ by
      rw [surrogateRisk_discontinuous]; exact EReal.coe_le_coe_iff.mpr (le_vecMax p (pred x))
  · obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax p
    let x₀ : Fin k → ℝ := fun j ↦ if j = i₀ then 1 else 0
    have hpred : pred x₀ = i₀ := pred_eq_of_strict_max fun j hj ↦ by simp [x₀, hj]
    calc (vecMax p : EReal) = (surrogateRisk discontinuousSurrogate x₀ p : EReal) := by
          rw [surrogateRisk_discontinuous, hpred, hi₀]
      _ ≤ surrogateRiskSupEReal discontinuousSurrogate p :=
          le_surrogateRiskSupEReal discontinuousSurrogate x₀ p

/-- The real-valued optimal risk of `discontinuousSurrogate` equals `vecMax p`. -/
theorem surrogateRiskSup_discontinuous {k : ℕ} [NeZero k] (p : Fin k → ℝ) :
    surrogateRiskSup discontinuousSurrogate p = vecMax p := by
  have hbdd : BddAbove (Set.range (fun x ↦ surrogateRisk discontinuousSurrogate x p)) := by
    refine ⟨vecMax p, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [surrogateRisk_discontinuous]
    exact le_vecMax p (pred x)
  rw [← toReal_surrogateRiskSupEReal_eq hbdd, surrogateRiskSupEReal_discontinuous,
    EReal.toReal_coe]

/-! ### Suboptimal surrogate risk supremum -/

/-- The extended-real supremum conditional surrogate reward over suboptimal score vectors
(`p (pred x) < vecMax p`). -/
noncomputable def suboptimalSurrogateRiskSupEReal {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) : EReal :=
  sSup ((fun x ↦ (surrogateRisk φ x p : EReal)) '' {x : Fin k → ℝ | p (pred x) < vecMax p})

/-- Definitional expansion of `suboptimalSurrogateRiskSupEReal`. -/
theorem suboptimalSurrogateRiskSupEReal_def {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) :
    suboptimalSurrogateRiskSupEReal φ p =
      sSup ((fun x ↦ (surrogateRisk φ x p : EReal)) ''
        {x : Fin k → ℝ | p (pred x) < vecMax p}) := by rfl

/-- Any suboptimal score vector gives a lower bound on `suboptimalSurrogateRiskSupEReal φ p`. -/
theorem le_suboptimalSurrogateRiskSupEReal {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) {x p : Fin k → ℝ} (hx : p (pred x) < vecMax p) :
    (surrogateRisk φ x p : EReal) ≤ suboptimalSurrogateRiskSupEReal φ p :=
  le_sSup ⟨x, hx, rfl⟩

/-- `suboptimalSurrogateRiskSupEReal φ p ≤ t` iff every suboptimal score vector satisfies
`surrogateRisk φ x p ≤ t`. -/
theorem suboptimalSurrogateRiskSupEReal_le_iff {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} {p : Fin k → ℝ} {t : EReal} :
    suboptimalSurrogateRiskSupEReal φ p ≤ t ↔
      ∀ x : Fin k → ℝ, p (pred x) < vecMax p → (surrogateRisk φ x p : EReal) ≤ t := by
  rw [suboptimalSurrogateRiskSupEReal_def, sSup_le_iff]
  constructor
  · intro h x hx; exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩; exact h x hx

/-- The suboptimal supremum never exceeds the unrestricted optimal surrogate risk. -/
theorem suboptimalSurrogateRiskSupEReal_le_surrogateRiskSupEReal {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) :
    suboptimalSurrogateRiskSupEReal φ p ≤ surrogateRiskSupEReal φ p :=
  suboptimalSurrogateRiskSupEReal_le_iff.mpr fun x _ ↦ le_surrogateRiskSupEReal φ x p

/-- For a constant weight vector `p`, no score vector is suboptimal, so the suboptimal supremum
equals `⊥`. -/
theorem suboptimalSurrogateRiskSupEReal_eq_bot_of_const {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (c : ℝ) :
    suboptimalSurrogateRiskSupEReal φ (fun _ ↦ c) = ⊥ := by
  rw [suboptimalSurrogateRiskSupEReal_def]
  have hempty : {x : Fin k → ℝ | (fun _ : Fin k ↦ c) (pred x) < vecMax (fun _ : Fin k ↦ c)} =
      ∅ := by ext x; simp
  rw [hempty, Set.image_empty, sSup_empty]

/-! ### Image set and support function representation -/

/-- The image set `V_φ = Set.range φ` of a surrogate map in `Fin k → ℝ`. -/
def imageSet {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.range φ

/-- Definitional expansion of `imageSet`. -/
theorem imageSet_def {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) :
    imageSet φ = Set.range φ := by rfl

/-- Membership characterization for `imageSet`. -/
@[simp, grind =] theorem mem_imageSet_iff {k : ℕ} {φ : (Fin k → ℝ) → Fin k → ℝ}
    {v : Fin k → ℝ} : v ∈ imageSet φ ↔ ∃ x : Fin k → ℝ, φ x = v := by rfl

/-- The extended-real optimal surrogate risk equals the extended-real support function of the
Euclidean embedding of `imageSet φ`. -/
theorem surrogateRiskSupEReal_eq_erealSupportFun {k : ℕ}
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ) :
    surrogateRiskSupEReal φ p =
      Convex.erealSupportFun (WithLp.toLp 2 '' imageSet φ) (WithLp.toLp 2 p) := by
  have hinner : ∀ x : Fin k → ℝ,
      ⟪WithLp.toLp 2 (φ x), WithLp.toLp 2 p⟫_ℝ = surrogateRisk φ x p := fun x ↦ by
    rw [PiLp.inner_apply, surrogateRisk_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  apply le_antisymm
  · exact surrogateRiskSupEReal_le_iff.mpr fun x ↦ by
      rw [← hinner x]
      have hmem : WithLp.toLp 2 (φ x) ∈ WithLp.toLp 2 '' imageSet φ :=
        ⟨φ x, mem_imageSet_iff.mpr ⟨x, rfl⟩, rfl⟩
      exact Convex.le_erealSupportFun hmem (WithLp.toLp 2 p)
  · rw [Convex.erealSupportFun_le_iff]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hinner x]
    exact le_surrogateRiskSupEReal φ x p

/-! ### Calibration and structural predicates -/

/-- Single-stage classification calibration: for every nonnegative class-probability vector `p`,
the supremum surrogate reward over suboptimal score vectors is strictly less than the optimal
surrogate reward. -/
def IsSingleStageCalibrated {k : ℕ} [NeZero k] (φ : (Fin k → ℝ) → Fin k → ℝ) : Prop :=
  ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) →
    suboptimalSurrogateRiskSupEReal φ p < surrogateRiskSupEReal φ p

/-- Definitional expansion of `IsSingleStageCalibrated`. -/
theorem isSingleStageCalibrated_def {k : ℕ} [NeZero k] (φ : (Fin k → ℝ) → Fin k → ℝ) :
    IsSingleStageCalibrated φ ↔
      ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) →
        suboptimalSurrogateRiskSupEReal φ p < surrogateRiskSupEReal φ p := Iff.rfl

/-- Simp characterization of `IsSingleStageCalibrated`. -/
@[simp, grind =] theorem isSingleStageCalibrated_iff {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} :
    IsSingleStageCalibrated φ ↔
      ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) →
        suboptimalSurrogateRiskSupEReal φ p < surrogateRiskSupEReal φ p := Iff.rfl

/-- Linear optimal risk with constant `C > 0`: for every nonnegative `p`, the optimal surrogate
reward equals `C * vecMax p`. -/
def HasLinearOptimalRisk {k : ℕ} [NeZero k] (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) →
    surrogateRiskSupEReal φ p = ((C * vecMax p : ℝ) : EReal)

/-- Definitional expansion of `HasLinearOptimalRisk`. -/
theorem hasLinearOptimalRisk_def {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) :
    HasLinearOptimalRisk φ C ↔
      0 < C ∧ ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) →
        surrogateRiskSupEReal φ p = ((C * vecMax p : ℝ) : EReal) := Iff.rfl

/-- Simp characterization of `HasLinearOptimalRisk`. -/
@[simp, grind =] theorem hasLinearOptimalRisk_iff {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} {C : ℝ} :
    HasLinearOptimalRisk φ C ↔
      0 < C ∧ ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) →
        surrogateRiskSupEReal φ p = ((C * vecMax p : ℝ) : EReal) := Iff.rfl

/-- Asymptotic indicator limit with scale `C`: along rays `b • x` for any `x` with unique
maximizer `i₀`, `φ (b • x)` converges coordinatewise to `C • e_{i₀}` as `b → ∞`. -/
def HasAsymptoticIndicatorLimit {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ (x : Fin k → ℝ) (i₀ : Fin k), argmaxSet x = {i₀} →
    ∀ j : Fin k, Filter.Tendsto (fun b : ℝ ↦ φ (b • x) j) Filter.atTop
      (nhds (if j = i₀ then C else 0))

/-- Definitional expansion of `HasAsymptoticIndicatorLimit`. -/
theorem hasAsymptoticIndicatorLimit_def {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) :
    HasAsymptoticIndicatorLimit φ C ↔
      ∀ (x : Fin k → ℝ) (i₀ : Fin k), argmaxSet x = {i₀} →
        ∀ j : Fin k, Filter.Tendsto (fun b : ℝ ↦ φ (b • x) j) Filter.atTop
          (nhds (if j = i₀ then C else 0)) := Iff.rfl

/-- Simp characterization of `HasAsymptoticIndicatorLimit`. -/
@[simp, grind =] theorem hasAsymptoticIndicatorLimit_iff {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} {C : ℝ} :
    HasAsymptoticIndicatorLimit φ C ↔
      ∀ (x : Fin k → ℝ) (i₀ : Fin k), argmaxSet x = {i₀} →
        ∀ j : Fin k, Filter.Tendsto (fun b : ℝ ↦ φ (b • x) j) Filter.atTop
          (nhds (if j = i₀ then C else 0)) := Iff.rfl

/-- Sequential characterization of `HasAsymptoticIndicatorLimit` along all nonnegative divergent
sequences `b : ℕ → ℝ`. -/
theorem hasAsymptoticIndicatorLimit_iff_seq {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} {C : ℝ} :
    HasAsymptoticIndicatorLimit φ C ↔
      ∀ (x : Fin k → ℝ) (i₀ : Fin k), argmaxSet x = {i₀} →
        ∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → Filter.Tendsto b Filter.atTop Filter.atTop →
          ∀ j : Fin k, Filter.Tendsto (fun n ↦ φ (b n • x) j) Filter.atTop
            (nhds (if j = i₀ then C else 0)) := by
  constructor
  · exact fun h x i₀ hx b _ hb_top j ↦ (h x i₀ hx j).comp hb_top
  · intro h x i₀ hx j
    rw [Metric.tendsto_atTop]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose b hb_ge hb_dist using fun n : ℕ ↦ hbad (n : ℝ)
    have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := fun n ↦ (Nat.cast_nonneg n).trans (hb_ge n)
    have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hb_ge tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h x i₀ hx b hb_nonneg hb_top j)) ε hε
    exact not_lt_of_ge (hb_dist N) (hN N le_rfl)

/-- Quadratic tail decay with constant `C ≥ 0`: any strictly non-maximal coordinate `j` satisfies
`φ x j ≤ C / (vecMax x - x j)^2`. -/
def HasQuadraticTailDecay {k : ℕ} [NeZero k] (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (x : Fin k → ℝ) (j : Fin k), x j < vecMax x →
    φ x j ≤ C / (vecMax x - x j) ^ 2

/-- Definitional expansion of `HasQuadraticTailDecay`. -/
theorem hasQuadraticTailDecay_def {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) :
    HasQuadraticTailDecay φ C ↔
      0 ≤ C ∧ ∀ (x : Fin k → ℝ) (j : Fin k), x j < vecMax x →
        φ x j ≤ C / (vecMax x - x j) ^ 2 := Iff.rfl

/-- Simp characterization of `HasQuadraticTailDecay`. -/
@[simp, grind =] theorem hasQuadraticTailDecay_iff {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} {C : ℝ} :
    HasQuadraticTailDecay φ C ↔
      0 ≤ C ∧ ∀ (x : Fin k → ℝ) (j : Fin k), x j < vecMax x →
        φ x j ≤ C / (vecMax x - x j) ^ 2 := Iff.rfl

/-- Constant-sum symmetry: the coordinates of `φ x` always sum to `C`. -/
def IsSymmetricSurrogate {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ x : Fin k → ℝ, ∑ i : Fin k, φ x i = C

/-- Definitional expansion of `IsSymmetricSurrogate`. -/
theorem isSymmetricSurrogate_def {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (C : ℝ) :
    IsSymmetricSurrogate φ C ↔ ∀ x : Fin k → ℝ, ∑ i : Fin k, φ x i = C := Iff.rfl

/-- Simp characterization of `IsSymmetricSurrogate`. -/
@[simp, grind =] theorem isSymmetricSurrogate_iff {k : ℕ}
    {φ : (Fin k → ℝ) → Fin k → ℝ} {C : ℝ} :
    IsSymmetricSurrogate φ C ↔ ∀ x : Fin k → ℝ, ∑ i : Fin k, φ x i = C := Iff.rfl

/-- Coordinatewise `L`-Lipschitz continuity of a surrogate with respect to the Euclidean norm. -/
def IsLipschitzSurrogate {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (i : Fin k) (x y : Fin k → ℝ),
    |φ x i - φ y i| ≤ L * ‖WithLp.toLp 2 (x - y)‖

/-- Definitional expansion of `IsLipschitzSurrogate`. -/
theorem isLipschitzSurrogate_def {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ) (L : ℝ) :
    IsLipschitzSurrogate φ L ↔
      0 ≤ L ∧ ∀ (i : Fin k) (x y : Fin k → ℝ),
        |φ x i - φ y i| ≤ L * ‖WithLp.toLp 2 (x - y)‖ := Iff.rfl

/-- Simp characterization of `IsLipschitzSurrogate`. -/
@[simp, grind =] theorem isLipschitzSurrogate_iff {k : ℕ}
    {φ : (Fin k → ℝ) → Fin k → ℝ} {L : ℝ} :
    IsLipschitzSurrogate φ L ↔
      0 ≤ L ∧ ∀ (i : Fin k) (x y : Fin k → ℝ),
        |φ x i - φ y i| ≤ L * ‖WithLp.toLp 2 (x - y)‖ := Iff.rfl

/-- If `φ` has linear optimal risk with constant `C`, then `C` equals the optimal surrogate risk
at the all-ones vector. -/
theorem HasLinearOptimalRisk.const_eq_surrogateRiskSup {k : ℕ} [NeZero k]
    {φ : (Fin k → ℝ) → Fin k → ℝ} {C : ℝ} (h : HasLinearOptimalRisk φ C) :
    C = surrogateRiskSup φ (fun _ ↦ 1) := by
  have h1 : surrogateRiskSupEReal φ (fun _ ↦ 1) = (C : EReal) := by
    simpa [vecMax_const] using h.2 (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have hbdd : BddAbove (Set.range (fun x ↦ surrogateRisk φ x (fun _ ↦ 1))) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.mp (h1 ▸ le_surrogateRiskSupEReal φ x (fun _ ↦ 1))
  rw [← toReal_surrogateRiskSupEReal_eq hbdd, h1, EReal.toReal_coe]

/-! ### Canonical properties of the discontinuous surrogate -/

private theorem suboptimalSurrogateRiskSupEReal_eq_bot_of_empty_lt {k : ℕ} [NeZero k]
    (φ : (Fin k → ℝ) → Fin k → ℝ) (p : Fin k → ℝ)
    (hS : ¬ (Finset.univ.filter (fun i : Fin k ↦ p i < vecMax p)).Nonempty) :
    suboptimalSurrogateRiskSupEReal φ p = ⊥ := by
  rw [suboptimalSurrogateRiskSupEReal_def]
  have hempty : {x : Fin k → ℝ | p (pred x) < vecMax p} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    by_contra hlt
    exact hS ⟨pred x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩⟩
  rw [hempty, Set.image_empty, sSup_empty]

/-- `discontinuousSurrogate` is single-stage calibrated. -/
theorem isSingleStageCalibrated_discontinuousSurrogate {k : ℕ} [NeZero k] :
    IsSingleStageCalibrated (discontinuousSurrogate (k := k)) := by
  intro p _
  rw [surrogateRiskSupEReal_discontinuous]
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ p i < vecMax p)
  by_cases hS : S.Nonempty
  · let m : ℝ := S.sup' hS p
    have hm_lt : m < vecMax p := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hle : suboptimalSurrogateRiskSupEReal discontinuousSurrogate p ≤ (m : EReal) :=
      suboptimalSurrogateRiskSupEReal_le_iff.mpr fun x hx ↦ by
        rw [surrogateRisk_discontinuous]
        exact EReal.coe_le_coe_iff.mpr
          (Finset.le_sup' p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
    exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hm_lt)
  · rw [suboptimalSurrogateRiskSupEReal_eq_bot_of_empty_lt _ p hS]
    exact EReal.bot_lt_coe (vecMax p)

/-- `discontinuousSurrogate` has linear optimal risk with constant `1`. -/
theorem hasLinearOptimalRisk_discontinuousSurrogate {k : ℕ} [NeZero k] :
    HasLinearOptimalRisk (discontinuousSurrogate (k := k)) 1 :=
  ⟨zero_lt_one, fun p _ ↦ by rw [surrogateRiskSupEReal_discontinuous, one_mul]⟩

/-- `discontinuousSurrogate` has asymptotic indicator limit with constant `1`. -/
theorem hasAsymptoticIndicatorLimit_discontinuousSurrogate {k : ℕ} [NeZero k] :
    HasAsymptoticIndicatorLimit (discontinuousSurrogate (k := k)) 1 := by
  intro x i₀ hx j
  have hpred : pred x = i₀ := by
    have hmem : pred x ∈ argmaxSet x := pred_mem_argmaxSet x
    rw [hx, Set.mem_singleton_iff] at hmem; exact hmem
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with b hb
  rw [discontinuousSurrogate_apply, pred_smul_pos hb, hpred]

/-- `discontinuousSurrogate` has quadratic tail decay with constant `0`. -/
theorem hasQuadraticTailDecay_discontinuousSurrogate {k : ℕ} [NeZero k] :
    HasQuadraticTailDecay (discontinuousSurrogate (k := k)) 0 := by
  refine ⟨le_rfl, fun x j hj ↦ ?_⟩
  have hne : j ≠ pred x := by
    rintro rfl
    rw [apply_pred_eq_vecMax x] at hj
    exact lt_irrefl _ hj
  simp [hne]

/-- `discontinuousSurrogate` is symmetric with sum `1`. -/
theorem isSymmetricSurrogate_discontinuousSurrogate {k : ℕ} [NeZero k] :
    IsSymmetricSurrogate (discontinuousSurrogate (k := k)) 1 :=
  fun x ↦ sum_discontinuousSurrogate x

/-! ### Softmax surrogate and non-degenerate witnesses -/

/-- The softmax (exponential-ratio) surrogate on `Fin k → ℝ`. -/
noncomputable def softmaxSurrogate {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.exp (x i) / ∑ j : Fin k, Real.exp (x j)

/-- Definitional expansion of `softmaxSurrogate`. -/
theorem softmaxSurrogate_def {k : ℕ} :
    softmaxSurrogate (k := k) = fun x i ↦ Real.exp (x i) / ∑ j : Fin k, Real.exp (x j) := by rfl

/-- Evaluation of `softmaxSurrogate` at `x` and `i`. -/
@[simp, grind =] theorem softmaxSurrogate_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    softmaxSurrogate x i = Real.exp (x i) / ∑ j : Fin k, Real.exp (x j) := by rfl

private theorem sum_exp_pos {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    0 < ∑ j : Fin k, Real.exp (x j) :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (x j)) Finset.univ_nonempty

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun b ↦ ∑ i ∈ s, f i b) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    have hi := hf i (Finset.mem_insert_self i t)
    have ht := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hit] using hi.add ht

/-- `softmaxSurrogate` takes strictly positive values. -/
theorem softmaxSurrogate_pos {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    0 < softmaxSurrogate x i :=
  div_pos (Real.exp_pos (x i)) (sum_exp_pos x)

/-- `softmaxSurrogate` takes nonnegative values. -/
theorem softmaxSurrogate_nonneg {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    0 ≤ softmaxSurrogate x i :=
  (softmaxSurrogate_pos x i).le

/-- `softmaxSurrogate` is bounded above by `1`. -/
theorem softmaxSurrogate_le_one {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    softmaxSurrogate x i ≤ 1 := by
  rw [softmaxSurrogate_apply, div_le_one (sum_exp_pos x)]
  exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (x j)).le) (Finset.mem_univ i)

/-- `softmaxSurrogate` is symmetric with sum `1`. -/
theorem isSymmetricSurrogate_softmaxSurrogate {k : ℕ} [NeZero k] :
    IsSymmetricSurrogate (softmaxSurrogate (k := k)) 1 := fun x ↦ by
  simp only [softmaxSurrogate_apply, ← Finset.sum_div]
  exact div_self (sum_exp_pos x).ne'

/-- `softmaxSurrogate` has quadratic tail decay with constant `2`. -/
theorem hasQuadraticTailDecay_softmaxSurrogate {k : ℕ} [NeZero k] :
    HasQuadraticTailDecay (softmaxSurrogate (k := k)) 2 := by
  refine ⟨by norm_num, fun x j hj ↦ ?_⟩
  set d : ℝ := vecMax x - x j
  have hd : 0 < d := sub_pos.mpr hj
  have hsum_ge : Real.exp (vecMax x) ≤ ∑ l : Fin k, Real.exp (x l) := by
    rw [← apply_pred_eq_vecMax x]
    exact Finset.single_le_sum (fun l _ ↦ (Real.exp_pos (x l)).le) (Finset.mem_univ _)
  have h1 : softmaxSurrogate x j ≤ Real.exp (x j) / Real.exp (vecMax x) := by
    rw [softmaxSurrogate_apply]
    exact div_le_div_of_nonneg_left (Real.exp_pos (x j)).le (Real.exp_pos (vecMax x)) hsum_ge
  have h2 : Real.exp (x j) / Real.exp (vecMax x) = 1 / Real.exp d := by
    rw [← Real.exp_sub, one_div, ← Real.exp_neg]; congr 1; simp [d]
  have h3 : d ^ 2 / 2 ≤ Real.exp d := by
    have hpow := Real.sum_le_exp_of_nonneg hd.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hpow
    linarith
  have h4 : 1 / Real.exp d ≤ 2 / d ^ 2 := by
    rw [div_le_div_iff₀ (Real.exp_pos d) (sq_pos_of_pos hd)]; linarith
  exact h1.trans (h2.le.trans h4)

/-- `softmaxSurrogate` has asymptotic indicator limit with constant `1`. -/
theorem hasAsymptoticIndicatorLimit_softmaxSurrogate {k : ℕ} [NeZero k] :
    HasAsymptoticIndicatorLimit (softmaxSurrogate (k := k)) 1 := by
  intro x i₀ hx j
  have hlt : ∀ l : Fin k, l ≠ i₀ → x l < x i₀ := fun l hl ↦ by
    have hi₀ : x i₀ = vecMax x := by rw [← mem_argmaxSet, hx]; exact Set.mem_singleton i₀
    refine lt_of_le_of_ne (hi₀ ▸ le_vecMax x l) fun heq ↦ hl ?_
    have hmem : l ∈ argmaxSet x := by rw [mem_argmaxSet, heq, hi₀]
    rw [hx, Set.mem_singleton_iff] at hmem; exact hmem
  have hterm : ∀ l : Fin k,
      Filter.Tendsto (fun b : ℝ ↦ Real.exp (b * (x l - x i₀))) Filter.atTop
        (nhds (if l = i₀ then (1 : ℝ) else 0)) := fun l ↦ by
    by_cases hl : l = i₀
    · subst hl; simp
    · simp only [hl, ↓reduceIte]
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.mpr (hlt l hl)) Filter.tendsto_id)
  have hden : Filter.Tendsto (fun b : ℝ ↦ ∑ l : Fin k, Real.exp (b * (x l - x i₀)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_finset_sum_real Finset.univ (fun l _ ↦ hterm l)
  have hdiv : Filter.Tendsto
      (fun b : ℝ ↦ Real.exp (b * (x j - x i₀)) / ∑ l : Fin k, Real.exp (b * (x l - x i₀)))
      Filter.atTop (nhds (if j = i₀ then (1 : ℝ) else 0)) := by
    have h0 := (hterm j).div hden one_ne_zero
    rw [div_one] at h0
    exact h0
  refine hdiv.congr fun b ↦ ?_
  rw [softmaxSurrogate_apply]
  have hnum : Real.exp (b * (x j - x i₀)) = Real.exp ((b • x) j) / Real.exp (b * x i₀) := by
    rw [← Real.exp_sub]; congr 1; simp [mul_sub]
  have hden_eq : ∑ l : Fin k, Real.exp (b * (x l - x i₀)) =
      (∑ l : Fin k, Real.exp ((b • x) l)) / Real.exp (b * x i₀) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← Real.exp_sub]; congr 1; simp [mul_sub]
  rw [hnum, hden_eq, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

/-- `softmaxSurrogate` has linear optimal risk with constant `1`. -/
theorem hasLinearOptimalRisk_softmaxSurrogate {k : ℕ} [NeZero k] :
    HasLinearOptimalRisk (softmaxSurrogate (k := k)) 1 := by
  refine ⟨zero_lt_one, fun p hp ↦ ?_⟩
  rw [one_mul]
  apply le_antisymm
  · exact surrogateRiskSupEReal_le_iff.mpr fun x ↦ EReal.coe_le_coe_iff.mpr <| by
      rw [surrogateRisk_def]
      calc ∑ i : Fin k, p i * softmaxSurrogate x i
          ≤ ∑ i : Fin k, vecMax p * softmaxSurrogate x i :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (le_vecMax p i) (softmaxSurrogate_nonneg x i)
        _ = vecMax p * ∑ i : Fin k, softmaxSurrogate x i := by rw [← Finset.mul_sum]
        _ = vecMax p := by rw [isSymmetricSurrogate_softmaxSurrogate x, mul_one]
  · obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax p
    let e : Fin k → ℝ := fun j ↦ if j = i₀ then 1 else 0
    have he_argmax : argmaxSet e = {i₀} := by
      have he_max : vecMax e = 1 := le_antisymm
        (vecMax_le_iff.mpr fun j ↦ by by_cases hj : j = i₀ <;> simp [e, hj])
        (by simpa [e] using le_vecMax e i₀)
      ext j
      simp only [mem_argmaxSet, Set.mem_singleton_iff, he_max]
      by_cases hj : j = i₀ <;> simp [e, hj]
    have hlim := hasAsymptoticIndicatorLimit_softmaxSurrogate e i₀ he_argmax i₀
    simp only [↓reduceIte] at hlim
    have htend : Filter.Tendsto (fun b : ℝ ↦ p i₀ * softmaxSurrogate (b • e) i₀)
        Filter.atTop (nhds (vecMax p)) := by
      simpa [hi₀] using tendsto_const_nhds.mul hlim
    have hbot : surrogateRiskSupEReal softmaxSurrogate p ≠ ⊥ := fun heq ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp (heq ▸ le_surrogateRiskSupEReal softmaxSurrogate 0 p))
    by_cases htop : surrogateRiskSupEReal softmaxSurrogate p = ⊤
    · rw [htop]; exact le_top
    · rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun b ↦ ?_)
      have hle : p i₀ * softmaxSurrogate (b • e) i₀ ≤
          surrogateRisk softmaxSurrogate (b • e) p :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp j) (softmaxSurrogate_nonneg _ j))
          (Finset.mem_univ i₀)
      have hsup : (surrogateRisk softmaxSurrogate (b • e) p : EReal) ≤
          ((surrogateRiskSupEReal softmaxSurrogate p).toReal : EReal) := by
        rw [EReal.coe_toReal htop hbot]; exact le_surrogateRiskSupEReal softmaxSurrogate (b • e) p
      exact hle.trans (EReal.coe_le_coe_iff.mp hsup)

/-- `softmaxSurrogate` is single-stage calibrated. -/
theorem isSingleStageCalibrated_softmaxSurrogate {k : ℕ} [NeZero k] :
    IsSingleStageCalibrated (softmaxSurrogate (k := k)) := by
  intro p hp
  have hopt : surrogateRiskSupEReal softmaxSurrogate p = (vecMax p : EReal) := by
    simpa using hasLinearOptimalRisk_softmaxSurrogate.2 p hp
  rw [hopt]
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ p i < vecMax p)
  by_cases hS : S.Nonempty
  · let m : ℝ := S.sup' hS p
    have hm_lt : m < vecMax p := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    let bound : ℝ := vecMax p - (1 / (k : ℝ)) * (vecMax p - m)
    have hbound_lt : bound < vecMax p := by
      have hpos : 0 < (1 / (k : ℝ)) * (vecMax p - m) :=
        mul_pos (one_div_pos.mpr hk_pos) (sub_pos.mpr hm_lt)
      linarith
    have hle : suboptimalSurrogateRiskSupEReal softmaxSurrogate p ≤ (bound : EReal) := by
      refine suboptimalSurrogateRiskSupEReal_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
      have hpm : p (pred x) ≤ m :=
        Finset.le_sup' p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      have hα_ge : 1 / (k : ℝ) ≤ softmaxSurrogate x (pred x) := by
        rw [softmaxSurrogate_apply, div_le_div_iff₀ hk_pos (sum_exp_pos x), one_mul]
        calc ∑ j : Fin k, Real.exp (x j)
            ≤ ∑ _j : Fin k, Real.exp (x (pred x)) :=
              Finset.sum_le_sum fun j _ ↦
                Real.exp_le_exp.mpr ((le_vecMax x j).trans (apply_pred_eq_vecMax x).ge)
          _ = (k : ℝ) * Real.exp (x (pred x)) := by simp
          _ = Real.exp (x (pred x)) * (k : ℝ) := mul_comm _ _
      have hsum_split : surrogateRisk softmaxSurrogate x p =
          p (pred x) * softmaxSurrogate x (pred x) +
            ∑ i ∈ Finset.univ.erase (pred x), p i * softmaxSurrogate x i := by
        rw [surrogateRisk_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (pred x))]
      have hrest_sum : ∑ i ∈ Finset.univ.erase (pred x), softmaxSurrogate x i =
          1 - softmaxSurrogate x (pred x) := by
        have h1 := isSymmetricSurrogate_softmaxSurrogate x
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pred x))] at h1
        linarith
      have hrest : ∑ i ∈ Finset.univ.erase (pred x), p i * softmaxSurrogate x i ≤
          vecMax p * (1 - softmaxSurrogate x (pred x)) := by
        calc ∑ i ∈ Finset.univ.erase (pred x), p i * softmaxSurrogate x i
            ≤ ∑ i ∈ Finset.univ.erase (pred x), vecMax p * softmaxSurrogate x i :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (le_vecMax p i) (softmaxSurrogate_nonneg x i)
          _ = vecMax p * ∑ i ∈ Finset.univ.erase (pred x), softmaxSurrogate x i := by
              rw [← Finset.mul_sum]
          _ = vecMax p * (1 - softmaxSurrogate x (pred x)) := by rw [hrest_sum]
      have hfirst : p (pred x) * softmaxSurrogate x (pred x) ≤
          m * softmaxSurrogate x (pred x) :=
        mul_le_mul_of_nonneg_right hpm (softmaxSurrogate_nonneg x (pred x))
      have hstep : (1 / (k : ℝ)) * (vecMax p - m) ≤
          softmaxSurrogate x (pred x) * (vecMax p - m) :=
        mul_le_mul_of_nonneg_right hα_ge (sub_nonneg.mpr hm_lt.le)
      linarith
    exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hbound_lt)
  · rw [suboptimalSurrogateRiskSupEReal_eq_bot_of_empty_lt _ p hS]
    exact EReal.bot_lt_coe (vecMax p)

private theorem softmaxSurrogate_sub_le {k : ℕ} [NeZero k] (i : Fin k) (x y : Fin k → ℝ) :
    softmaxSurrogate y i - softmaxSurrogate x i ≤ 2 * ‖WithLp.toLp 2 (x - y)‖ := by
  set d : ℝ := ‖WithLp.toLp 2 (x - y)‖
  have hcoord : ∀ j : Fin k, |x j - y j| ≤ d := fun j ↦ by
    simpa [d] using PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) j
  have hnum : Real.exp (y i) * Real.exp (-d) ≤ Real.exp (x i) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hcoord i)).2])
  have hden : ∑ j : Fin k, Real.exp (x j) ≤ (∑ j : Fin k, Real.exp (y j)) * Real.exp d := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hcoord j)).1])
  have hratio : softmaxSurrogate y i * Real.exp (-2 * d) ≤ softmaxSurrogate x i := by
    rw [softmaxSurrogate_apply, softmaxSurrogate_apply]
    have h1 : Real.exp (y i) * Real.exp (-d) / ((∑ j : Fin k, Real.exp (y j)) * Real.exp d) ≤
        Real.exp (x i) / ∑ j : Fin k, Real.exp (x j) :=
      div_le_div₀ (Real.exp_pos _).le hnum (sum_exp_pos x) hden
    have hexp : Real.exp (-2 * d) = Real.exp (-d) / Real.exp d := by
      rw [← Real.exp_sub]; congr 1; ring
    have h2 : Real.exp (y i) / (∑ j : Fin k, Real.exp (y j)) * Real.exp (-2 * d) =
        Real.exp (y i) * Real.exp (-d) / ((∑ j : Fin k, Real.exp (y j)) * Real.exp d) := by
      rw [hexp]; ring
    linarith
  have hexp_lb : 1 - 2 * d ≤ Real.exp (-2 * d) := by linarith [Real.add_one_le_exp (-2 * d)]
  have hmul : softmaxSurrogate y i * (1 - 2 * d) ≤ softmaxSurrogate x i :=
    (mul_le_mul_of_nonneg_left hexp_lb (softmaxSurrogate_nonneg y i)).trans hratio
  have hsy_le : softmaxSurrogate y i ≤ 1 := softmaxSurrogate_le_one y i
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  nlinarith

/-- `softmaxSurrogate` is coordinatewise `2`-Lipschitz with respect to the Euclidean norm. -/
theorem isLipschitzSurrogate_softmaxSurrogate {k : ℕ} [NeZero k] :
    IsLipschitzSurrogate (softmaxSurrogate (k := k)) 2 := by
  refine ⟨by norm_num, fun i x y ↦ abs_sub_le_iff.mpr ⟨?_, softmaxSurrogate_sub_le i x y⟩⟩
  have hsymm : ‖WithLp.toLp 2 (y - x)‖ = ‖WithLp.toLp 2 (x - y)‖ := by
    have hneg : WithLp.toLp 2 (y - x) = -WithLp.toLp 2 (x - y) := by ext j; simp
    rw [hneg, norm_neg]
  have h := softmaxSurrogate_sub_le i y x
  rw [hsymm] at h
  exact h

/-- Non-degenerate joint witness on `Fin 3`: there exists a multiclass surrogate satisfying
calibration, linear optimal risk, asymptotic indicator limit, quadratic tail decay, constant-sum
symmetry, and Lipschitz continuity simultaneously. -/
theorem exists_calibrated_surrogate_finThree :
    ∃ (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (C C_tail L : ℝ),
      IsSingleStageCalibrated φ ∧ HasLinearOptimalRisk φ C ∧
      HasAsymptoticIndicatorLimit φ C ∧ HasQuadraticTailDecay φ C_tail ∧
      IsSymmetricSurrogate φ C ∧ IsLipschitzSurrogate φ L :=
  ⟨softmaxSurrogate, 1, 2, 2,
    isSingleStageCalibrated_softmaxSurrogate, hasLinearOptimalRisk_softmaxSurrogate,
    hasAsymptoticIndicatorLimit_softmaxSurrogate, hasQuadraticTailDecay_softmaxSurrogate,
    isSymmetricSurrogate_softmaxSurrogate, isLipschitzSurrogate_softmaxSurrogate⟩

/-- Sharpness counterexample: for `2 ≤ k`, no constant surrogate is single-stage calibrated. -/
theorem not_isSingleStageCalibrated_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) (c : ℝ) :
    ¬ IsSingleStageCalibrated (fun (_ : Fin k → ℝ) (_ : Fin k) ↦ c) := by
  intro hcal
  let φ : (Fin k → ℝ) → Fin k → ℝ := fun _ _ ↦ c
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  let p : Fin k → ℝ := fun j ↦ if j = i₀ then 1 else 0
  have hp : ∀ j, 0 ≤ p j := fun j ↦ by by_cases hj : j = i₀ <;> simp [p, hj]
  have hmax : vecMax p = 1 := le_antisymm
    (vecMax_le_iff.mpr fun j ↦ by by_cases hj : j = i₀ <;> simp [p, hj])
    (by simpa [p] using le_vecMax p i₀)
  let x₁ : Fin k → ℝ := fun j ↦ if j = i₁ then 1 else 0
  have hpred : pred x₁ = i₁ := pred_eq_of_strict_max fun j hj ↦ by simp [x₁, hj]
  have hsub : p (pred x₁) < vecMax p := by rw [hpred, hmax]; simp [p, hne]
  have hrisk : ∀ x : Fin k → ℝ, surrogateRisk φ x p = c := fun x ↦ by
    simp [surrogateRisk_def, φ, p]
  have hsup_eq : surrogateRiskSupEReal φ p = (c : EReal) := by
    apply le_antisymm (surrogateRiskSupEReal_le_iff.mpr fun x ↦ by rw [hrisk x])
    calc (c : EReal) = (surrogateRisk φ x₁ p : EReal) := by rw [hrisk x₁]
      _ ≤ surrogateRiskSupEReal φ p := le_surrogateRiskSupEReal φ x₁ p
  have hsub_ge : (c : EReal) ≤ suboptimalSurrogateRiskSupEReal φ p := by
    calc (c : EReal) = (surrogateRisk φ x₁ p : EReal) := by rw [hrisk x₁]
      _ ≤ suboptimalSurrogateRiskSupEReal φ p := le_suboptimalSurrogateRiskSupEReal φ hsub
  have hlt : suboptimalSurrogateRiskSupEReal φ p < surrogateRiskSupEReal φ p := hcal p hp
  rw [hsup_eq] at hlt
  exact not_lt_of_ge hsub_ge hlt

end Statistics.Classification
