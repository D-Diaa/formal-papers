module

public import PaperLib.MeasureTheory.Capacity.MonotoneMeasure
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Simple-Function Representations and Decomposition Families

This module defines finite and countable partition and covering simple-function representations
`{(a_k, A_k)}` on measurable spaces, their pointwise evaluation, extended-real and
extended-nonnegative-real basic sums, scaling and countable padding operations, and the eight
canonical decomposition simple-function families.

## Main declarations

- `MeasureTheory.SimpleDecompRepr`: inductive type of finite (`Fin n`) and countable (`ℕ`)
  simple-function representations, with `.IsMeasurable`, `.IsNonnegCoeff`, `.IsCovering`,
  `.IsPartition`, `.IsSummableWith`, `.eval`, `.evalEReal`, `.basicSumENNReal`, `.basicSum`,
  `.scale`, and `.padCountable`.
- `MeasureTheory.DecompSimpleFamily`: inductive type indexing the eight simple-function families
  (`finPartNonneg`, `finPartSigned`, `countPartNonneg`, `countPartSigned`, `finCoverNonneg`,
  `finCoverSigned`, `countCoverNonneg`, `countCoverSigned`), with `.IsNonneg`,
  `.IsPartitionFamily`, `.IsCoveringFamily`, `.Mem`, and `.zero_mem`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-- A formal simple-function representation `{(a_k, A_k)}` indexed either finitely by `Fin n` or
countably by `ℕ`. Distinct representations having the same pointwise sum may yield different
basic sums when `μ` is non-additive. -/
inductive SimpleDecompRepr (X : Type*) where
  | finite (n : ℕ) (coeff : Fin n → ℝ) (set : Fin n → Set X) : SimpleDecompRepr X
  | countable (coeff : ℕ → ℝ) (set : ℕ → Set X) : SimpleDecompRepr X

namespace SimpleDecompRepr

section BasicPreds

variable {X : Type*}

/-- Every set in the representation is measurable. -/
def IsMeasurable [MeasurableSpace X] : SimpleDecompRepr X → Prop
  | .finite _ _ A => ∀ k, MeasurableSet (A k)
  | .countable _ A => ∀ k, MeasurableSet (A k)

@[simp]
theorem isMeasurable_finite [MeasurableSpace X] (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).IsMeasurable ↔ ∀ k, MeasurableSet (A k) :=
  Iff.rfl

@[simp]
theorem isMeasurable_countable [MeasurableSpace X] (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).IsMeasurable ↔ ∀ k, MeasurableSet (A k) :=
  Iff.rfl

/-- Every coefficient in the representation is nonnegative. -/
def IsNonnegCoeff : SimpleDecompRepr X → Prop
  | .finite _ a _ => ∀ k, 0 ≤ a k
  | .countable a _ => ∀ k, 0 ≤ a k

@[simp]
theorem isNonnegCoeff_finite (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).IsNonnegCoeff ↔ ∀ k, 0 ≤ a k :=
  Iff.rfl

@[simp]
theorem isNonnegCoeff_countable (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).IsNonnegCoeff ↔ ∀ k, 0 ≤ a k :=
  Iff.rfl

/-- The sets of the representation cover the whole space `Set.univ`. -/
def IsCovering : SimpleDecompRepr X → Prop
  | .finite _ _ A => (⋃ k, A k) = univ
  | .countable _ A => (⋃ k, A k) = univ

@[simp]
theorem isCovering_finite (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).IsCovering ↔ (⋃ k, A k) = univ :=
  Iff.rfl

@[simp]
theorem isCovering_countable (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).IsCovering ↔ (⋃ k, A k) = univ :=
  Iff.rfl

/-- The sets of the representation form a pairwise-disjoint partition of `Set.univ`. -/
def IsPartition : SimpleDecompRepr X → Prop
  | .finite _ _ A => (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ k, A k) = univ
  | .countable _ A => (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ k, A k) = univ

@[simp]
theorem isPartition_finite (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).IsPartition ↔
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ k, A k) = univ :=
  Iff.rfl

@[simp]
theorem isPartition_countable (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).IsPartition ↔
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ k, A k) = univ :=
  Iff.rfl

/-- Every partition representation is a covering representation. -/
theorem IsPartition.isCovering {φ : SimpleDecompRepr X} (hP : φ.IsPartition) : φ.IsCovering := by
  cases φ with
  | finite _ _ _ => exact hP.2
  | countable _ _ => exact hP.2

/-- Absolute convergence `∑ k, |a_k| * μ(A_k) < ∞` of the basic sum (automatic for finite
representations). -/
noncomputable def IsSummableWith (μ : Set X → ℝ≥0∞) : SimpleDecompRepr X → Prop
  | .finite _ _ _ => True
  | .countable a A => (∑' k, ENNReal.ofReal |a k| * μ (A k)) < ⊤

@[simp]
theorem isSummableWith_finite (μ : Set X → ℝ≥0∞) (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).IsSummableWith μ :=
  trivial

@[simp]
theorem isSummableWith_countable (μ : Set X → ℝ≥0∞) (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).IsSummableWith μ ↔
      (∑' k, ENNReal.ofReal |a k| * μ (A k)) < ⊤ :=
  Iff.rfl

/-- Real-valued pointwise evaluation `∑ k, a_k • 1_{A_k}(x)`. -/
noncomputable def eval : SimpleDecompRepr X → X → ℝ
  | .finite _ a A, x => ∑ k, (A k).indicator (fun _ ↦ a k) x
  | .countable a A, x => ∑' k, (A k).indicator (fun _ ↦ a k) x

@[simp]
theorem eval_finite (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) (x : X) :
    (SimpleDecompRepr.finite n a A).eval x = ∑ k, (A k).indicator (fun _ ↦ a k) x :=
  rfl

@[simp]
theorem eval_countable (a : ℕ → ℝ) (A : ℕ → Set X) (x : X) :
    (SimpleDecompRepr.countable a A).eval x = ∑' k, (A k).indicator (fun _ ↦ a k) x :=
  rfl

/-- Extended-real pointwise evaluation guarding against non-summable positive infinite covers. -/
noncomputable def evalEReal : SimpleDecompRepr X → X → EReal
  | .finite _ a A, x => ((∑ k, (A k).indicator (fun _ ↦ a k) x : ℝ) : EReal)
  | .countable a A, x => by
    classical
    exact if ∀ k, 0 ≤ a k then
      ((∑' k, ENNReal.ofReal ((A k).indicator (fun _ ↦ a k) x) : ℝ≥0∞) : EReal)
    else if Summable (fun k ↦ (A k).indicator (fun _ ↦ a k) x) then
      ((∑' k, (A k).indicator (fun _ ↦ a k) x : ℝ) : EReal)
    else
      ⊥

@[simp]
theorem evalEReal_finite (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) (x : X) :
    (SimpleDecompRepr.finite n a A).evalEReal x =
      ((∑ k, (A k).indicator (fun _ ↦ a k) x : ℝ) : EReal) :=
  rfl

@[simp]
theorem evalEReal_countable_of_nonneg {a : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ a k)
    (A : ℕ → Set X) (x : X) :
    (SimpleDecompRepr.countable a A).evalEReal x =
      ((∑' k, ENNReal.ofReal ((A k).indicator (fun _ ↦ a k) x) : ℝ≥0∞) : EReal) := by
  dsimp only [evalEReal]
  split_ifs
  rfl

/-- On a countable partition, every point belongs to a unique block and `eval` equals its
coefficient. -/
theorem eval_countable_of_isPartition {a : ℕ → ℝ} {A : ℕ → Set X}
    (hP : (SimpleDecompRepr.countable a A).IsPartition) {k₀ : ℕ} {x : X} (hx : x ∈ A k₀) :
    (SimpleDecompRepr.countable a A).eval x = a k₀ := by
  rw [eval_countable]
  have huniq : ∀ k, k ≠ k₀ → (A k).indicator (fun _ ↦ a k) x = 0 := by
    intro k hk
    rw [indicator_of_notMem]
    intro hxk
    exact Set.disjoint_left.mp (hP.1 hk) hxk hx
  rw [tsum_eq_single k₀ huniq, indicator_of_mem hx]

/-- On any partition representation, `evalEReal` coincides with the coercion of `eval`. -/
theorem evalEReal_eq_coe_eval_of_isPartition {φ : SimpleDecompRepr X} (hP : φ.IsPartition)
    (x : X) : φ.evalEReal x = (φ.eval x : EReal) := by
  cases φ with
  | finite n a A => rfl
  | countable a A =>
    have hxU : x ∈ ⋃ k, A k := hP.2.symm ▸ mem_univ x
    rcases mem_iUnion.mp hxU with ⟨k₀, hxk₀⟩
    have huniq : ∀ k, k ≠ k₀ → (A k).indicator (fun _ ↦ a k) x = 0 := by
      intro k hk
      rw [indicator_of_notMem]
      intro hxk
      exact Set.disjoint_left.mp (hP.1 hk) hxk hxk₀
    have hsum : Summable (fun k ↦ (A k).indicator (fun _ ↦ a k) x) :=
      summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ huniq k (Finset.notMem_singleton.mp hk)
    have heval : (SimpleDecompRepr.countable a A).eval x = a k₀ :=
      eval_countable_of_isPartition hP hxk₀
    dsimp only [evalEReal]
    split_ifs with hnonneg
    · have htsum : (∑' k, ENNReal.ofReal ((A k).indicator (fun _ ↦ a k) x)) =
          ENNReal.ofReal (a k₀) := by
        rw [tsum_eq_single k₀]
        · rw [indicator_of_mem hxk₀]
        · intro k hk
          rw [huniq k hk, ENNReal.ofReal_zero]
      rw [htsum, heval, EReal.coe_ennreal_ofReal, max_eq_left (hnonneg k₀)]
    · rw [← eval_countable, heval]

/-- Extended-nonnegative-real basic sum `∑ k, ENNReal.ofReal a_k * μ(A_k)`. -/
noncomputable def basicSumENNReal (μ : Set X → ℝ≥0∞) : SimpleDecompRepr X → ℝ≥0∞
  | .finite _ a A => ∑ k, ENNReal.ofReal (a k) * μ (A k)
  | .countable a A => ∑' k, ENNReal.ofReal (a k) * μ (A k)

@[simp]
theorem basicSumENNReal_finite (μ : Set X → ℝ≥0∞) (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).basicSumENNReal μ = ∑ k, ENNReal.ofReal (a k) * μ (A k) :=
  rfl

@[simp]
theorem basicSumENNReal_countable (μ : Set X → ℝ≥0∞) (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).basicSumENNReal μ = ∑' k, ENNReal.ofReal (a k) * μ (A k) :=
  rfl

/-- Extended-real basic sum `μ(φ) = ∑ k, a_k * μ(A_k)`. -/
noncomputable def basicSum (μ : Set X → ℝ≥0∞) : SimpleDecompRepr X → EReal
  | .finite _ a A => ∑ k, (a k : EReal) * (μ (A k) : EReal)
  | .countable a A => by
    classical
    exact if Summable (fun k ↦ a k * (μ (A k)).toReal) then
      ((∑' k, a k * (μ (A k)).toReal : ℝ) : EReal)
    else
      ⊥

@[simp]
theorem basicSum_finite (μ : Set X → ℝ≥0∞) (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).basicSum μ = ∑ k, (a k : EReal) * (μ (A k) : EReal) :=
  rfl

private lemma coe_ofReal_mul_ennreal {r : ℝ} (hr : 0 ≤ r) (x : ℝ≥0∞) :
    ((ENNReal.ofReal r * x : ℝ≥0∞) : EReal) = (r : EReal) * (x : EReal) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · cases x with
    | top =>
      have hposE : (0 : EReal) < (r : EReal) := EReal.coe_pos.mpr hpos
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne', EReal.coe_ennreal_top,
        EReal.mul_top_of_pos hposE]
    | coe y =>
      have hmul : ENNReal.ofReal r * (y : ℝ≥0∞) = ENNReal.ofReal (r * y) := by
        rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_coe_nnreal]
      rw [hmul, EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hr y.coe_nonneg)]
      rfl

private lemma summable_real_of_isSummableWith {μ : Set X → ℝ≥0∞} {a : ℕ → ℝ} {A : ℕ → Set X}
    (hs : (SimpleDecompRepr.countable a A).IsSummableWith μ) :
    Summable (fun k ↦ a k * (μ (A k)).toReal) := by
  have hfin : (∑' k, ENNReal.ofReal |a k| * μ (A k)) ≠ ⊤ := hs.ne
  have hnorm : ∀ k, ‖a k * (μ (A k)).toReal‖ = (ENNReal.ofReal |a k| * μ (A k)).toReal := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hsumm_enn : Summable (fun k ↦ (ENNReal.ofReal |a k| * μ (A k)).toReal) :=
    ENNReal.summable_toReal hfin
  exact hsumm_enn.of_norm_bounded fun k ↦ le_of_eq (hnorm k)

/-- On a summable countable representation, `basicSum` is the real series `∑' k, a_k * μ(A_k)`. -/
theorem basicSum_countable_of_isSummableWith {μ : Set X → ℝ≥0∞} {a : ℕ → ℝ} {A : ℕ → Set X}
    (hs : (SimpleDecompRepr.countable a A).IsSummableWith μ) :
    (SimpleDecompRepr.countable a A).basicSum μ =
      ((∑' k, a k * (μ (A k)).toReal : ℝ) : EReal) := by
  dsimp only [basicSum]
  simp [summable_real_of_isSummableWith hs]

private lemma coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]

/-- When coefficients are nonnegative and the basic sum is summable, `basicSum` equals
`basicSumENNReal` coerced to `EReal`. -/
theorem basicSum_eq_coe_basicSumENNReal {μ : Set X → ℝ≥0∞} {φ : SimpleDecompRepr X}
    (hnonneg : φ.IsNonnegCoeff) (hs : φ.IsSummableWith μ) :
    φ.basicSum μ = (φ.basicSumENNReal μ : EReal) := by
  cases φ with
  | finite n a A =>
    rw [basicSum_finite, basicSumENNReal_finite, coe_ennreal_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (coe_ofReal_mul_ennreal (hnonneg k) (μ (A k))).symm
  | countable a A =>
    rw [basicSum_countable_of_isSummableWith hs, basicSumENNReal_countable]
    have hfin : (∑' k, ENNReal.ofReal (a k) * μ (A k)) ≠ ⊤ := by
      have habs : (fun k ↦ ENNReal.ofReal |a k| * μ (A k)) =
          fun k ↦ ENNReal.ofReal (a k) * μ (A k) := by
        ext k; rw [abs_of_nonneg (hnonneg k)]
      rw [← habs]; exact hs.ne
    rw [← EReal.coe_ennreal_toReal hfin, EReal.coe_eq_coe_iff, ENNReal.tsum_toReal_eq]
    · congr 1 with k
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnonneg k)]
    · intro k
      exact ne_top_of_tsum_ne_top hfin k

/-- A summable representation with nonnegative coefficients has nonnegative `basicSum`. -/
theorem basicSum_nonneg {μ : Set X → ℝ≥0∞} {φ : SimpleDecompRepr X}
    (hnonneg : φ.IsNonnegCoeff) (hs : φ.IsSummableWith μ) : 0 ≤ φ.basicSum μ := by
  rw [basicSum_eq_coe_basicSumENNReal hnonneg hs]
  exact EReal.coe_ennreal_nonneg _

/-- Scale all coefficients of a representation by a real scalar `c`. -/
def scale (c : ℝ) : SimpleDecompRepr X → SimpleDecompRepr X
  | .finite n a A => .finite n (fun k ↦ c * a k) A
  | .countable a A => .countable (fun k ↦ c * a k) A

@[simp]
theorem scale_finite (c : ℝ) (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) :
    (SimpleDecompRepr.finite n a A).scale c = .finite n (fun k ↦ c * a k) A :=
  rfl

@[simp]
theorem scale_countable (c : ℝ) (a : ℕ → ℝ) (A : ℕ → Set X) :
    (SimpleDecompRepr.countable a A).scale c = .countable (fun k ↦ c * a k) A :=
  rfl

theorem IsMeasurable.scale [MeasurableSpace X] {φ : SimpleDecompRepr X} (hM : φ.IsMeasurable)
    (c : ℝ) : (φ.scale c).IsMeasurable := by
  cases φ <;> exact hM

theorem IsNonnegCoeff.scale {φ : SimpleDecompRepr X} (hN : φ.IsNonnegCoeff) {c : ℝ} (hc : 0 ≤ c) :
    (φ.scale c).IsNonnegCoeff := by
  cases φ with
  | finite _ a _ => exact fun k ↦ mul_nonneg hc (hN k)
  | countable a _ => exact fun k ↦ mul_nonneg hc (hN k)

theorem IsCovering.scale {φ : SimpleDecompRepr X} (hC : φ.IsCovering) (c : ℝ) :
    (φ.scale c).IsCovering := by
  cases φ <;> exact hC

theorem IsPartition.scale {φ : SimpleDecompRepr X} (hP : φ.IsPartition) (c : ℝ) :
    (φ.scale c).IsPartition := by
  cases φ <;> exact hP

theorem IsSummableWith.scale {μ : Set X → ℝ≥0∞} {φ : SimpleDecompRepr X}
    (hS : φ.IsSummableWith μ) (c : ℝ) : (φ.scale c).IsSummableWith μ := by
  cases φ with
  | finite _ _ _ => trivial
  | countable a A =>
    simp only [scale_countable, isSummableWith_countable] at hS ⊢
    have heq : (fun k ↦ ENNReal.ofReal |c * a k| * μ (A k)) =
        fun k ↦ ENNReal.ofReal |c| * (ENNReal.ofReal |a k| * μ (A k)) := by
      ext k
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c), mul_assoc]
    rw [heq, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS

theorem evalEReal_scale (φ : SimpleDecompRepr X) {c : ℝ} (hc : 0 < c) (x : X) :
    (φ.scale c).evalEReal x = (c : EReal) * φ.evalEReal x := by
  cases φ with
  | finite n a A =>
    simp only [scale_finite, evalEReal_finite]
    have hsum : (∑ k : Fin n, (A k).indicator (fun _ ↦ c * a k) x) =
        c * ∑ k : Fin n, (A k).indicator (fun _ ↦ a k) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hx : x ∈ A k <;> simp [hx]
    rw [hsum, EReal.coe_mul]
  | countable a A =>
    dsimp only [scale_countable, evalEReal]
    have hiff : (∀ k, 0 ≤ c * a k) ↔ (∀ k, 0 ≤ a k) :=
      ⟨fun h k ↦ nonneg_of_mul_nonneg_right (h k) hc, fun h k ↦ mul_nonneg hc.le (h k)⟩
    by_cases hnonneg : ∀ k, 0 ≤ a k
    · split_ifs with h1
      · have htsum : (∑' k, ENNReal.ofReal ((A k).indicator (fun _ ↦ c * a k) x)) =
            ENNReal.ofReal c * ∑' k, ENNReal.ofReal ((A k).indicator (fun _ ↦ a k) x) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1 with k
          by_cases hx : x ∈ A k <;> simp [hx, ENNReal.ofReal_mul hc.le]
        rw [htsum, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc.le]
      · exact absurd (hiff.mpr hnonneg) h1
      · exact absurd (hiff.mpr hnonneg) h1
    · have hfun : (fun k ↦ (A k).indicator (fun _ ↦ c * a k) x) =
          fun k ↦ c * (A k).indicator (fun _ ↦ a k) x := by
        ext k; by_cases hx : x ∈ A k <;> simp [hx]
      have hsumm_iff : Summable (fun k ↦ (A k).indicator (fun _ ↦ c * a k) x) ↔
          Summable (fun k ↦ (A k).indicator (fun _ ↦ a k) x) := by
        rw [hfun, summable_mul_left_iff hc.ne']
      by_cases hsum : Summable (fun k ↦ (A k).indicator (fun _ ↦ a k) x)
      · split_ifs with h1 h2
        · exact absurd (hiff.mp h1) hnonneg
        · rw [hfun, tsum_mul_left, EReal.coe_mul]
        · exact absurd (hsumm_iff.mpr hsum) h2
      · split_ifs with h1 h2
        · exact absurd (hiff.mp h1) hnonneg
        · exact absurd (hsumm_iff.mp h2) hsum
        · rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]

private lemma ereal_coe_mul_finset_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → EReal) :
    ((c : EReal) * ∑ i ∈ s, f i) = ∑ i ∈ s, (c : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c), ih]

theorem basicSum_scale (μ : Set X → ℝ≥0∞) (φ : SimpleDecompRepr X) {c : ℝ} (hc : 0 < c) :
    (φ.scale c).basicSum μ = (c : EReal) * φ.basicSum μ := by
  cases φ with
  | finite n a A =>
    simp only [scale_finite, basicSum_finite]
    rw [ereal_coe_mul_finset_sum Finset.univ hc.le]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EReal.coe_mul, mul_assoc]
  | countable a A =>
    dsimp only [scale_countable, basicSum]
    have hfun : (fun k ↦ (c * a k) * (μ (A k)).toReal) =
        fun k ↦ c * (a k * (μ (A k)).toReal) := by
      ext k; ring
    rw [hfun, summable_mul_left_iff hc.ne']
    by_cases hsum : Summable (fun k ↦ a k * (μ (A k)).toReal)
    · simp [hsum, tsum_mul_left, EReal.coe_mul]
    · simp [hsum, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]

/-- Pad a finite representation `Fin n` to a countable representation `ℕ` by appending `(0, ∅)`
for indices `k ≥ n`. -/
def padCountable (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) : SimpleDecompRepr X :=
  .countable (fun k ↦ if h : k < n then a ⟨k, h⟩ else 0)
    (fun k ↦ if h : k < n then A ⟨k, h⟩ else ∅)

theorem padCountable_isMeasurable [MeasurableSpace X] {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hM : (SimpleDecompRepr.finite n a A).IsMeasurable) :
    (padCountable n a A).IsMeasurable := by
  intro k
  dsimp only [padCountable]
  split_ifs with hk
  · exact hM ⟨k, hk⟩
  · exact MeasurableSet.empty

theorem padCountable_isNonnegCoeff {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hN : (SimpleDecompRepr.finite n a A).IsNonnegCoeff) :
    (padCountable n a A).IsNonnegCoeff := by
  intro k
  dsimp only [padCountable]
  split_ifs with hk
  · exact hN ⟨k, hk⟩
  · exact le_rfl

theorem padCountable_isCovering {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hC : (SimpleDecompRepr.finite n a A).IsCovering) :
    (padCountable n a A).IsCovering := by
  dsimp only [padCountable, IsCovering]
  rw [← hC]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with hkn
    · exact ⟨⟨k, hkn⟩, hk⟩
    · exact False.elim hk
  · rintro ⟨⟨k, hkn⟩, hk⟩
    exact ⟨k, by simp [hkn, hk]⟩

theorem padCountable_isPartition {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hP : (SimpleDecompRepr.finite n a A).IsPartition) :
    (padCountable n a A).IsPartition := by
  refine ⟨?_, padCountable_isCovering (a := a) hP.2⟩
  intro i j hij
  dsimp only [padCountable]
  split_ifs with hi hj hj
  · exact hP.1 (fun h ↦ hij (Fin.mk.inj h))
  · exact disjoint_empty _
  · exact empty_disjoint _
  · exact disjoint_empty _

theorem padCountable_isSummableWith {μ : Set X → ℝ≥0∞} {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hfin : ∀ k : Fin n, a k ≠ 0 → μ (A k) ≠ ⊤) :
    (padCountable n a A).IsSummableWith μ := by
  dsimp only [padCountable, IsSummableWith]
  have hvanish : ∀ k ∉ Finset.range n,
      ENNReal.ofReal |if h : k < n then a ⟨k, h⟩ else 0| *
        μ (if h : k < n then A ⟨k, h⟩ else ∅) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [not_lt.mpr hk]
  rw [tsum_eq_sum hvanish]
  refine ENNReal.sum_lt_top.mpr fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  split_ifs
  by_cases ha : a ⟨k, hkn⟩ = 0
  · simp [ha]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hfin ⟨k, hkn⟩ ha))

theorem evalEReal_padCountable (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) (x : X) :
    (padCountable n a A).evalEReal x = (SimpleDecompRepr.finite n a A).evalEReal x := by
  dsimp only [padCountable, evalEReal]
  have hvanish_real : ∀ k ∉ Finset.range n,
      (if h : k < n then A ⟨k, h⟩ else ∅).indicator
        (fun _ ↦ if h : k < n then a ⟨k, h⟩ else 0) x = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [not_lt.mpr hk]
  have hsum_real : (∑' k, (if h : k < n then A ⟨k, h⟩ else ∅).indicator
      (fun _ ↦ if h : k < n then a ⟨k, h⟩ else 0) x) =
      ∑ k : Fin n, (A k).indicator (fun _ ↦ a k) x := by
    rw [tsum_eq_sum hvanish_real, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  split_ifs with hnonneg hsum
  · have hvanish_enn : ∀ k ∉ Finset.range n,
        ENNReal.ofReal ((if h : k < n then A ⟨k, h⟩ else ∅).indicator
          (fun _ ↦ if h : k < n then a ⟨k, h⟩ else 0) x) = 0 := by
      intro k hk
      rw [hvanish_real k hk, ENNReal.ofReal_zero]
    rw [tsum_eq_sum hvanish_enn, ← Fin.sum_univ_eq_sum_range]
    have ha_nonneg : ∀ k : Fin n, 0 ≤ a k := fun k ↦ by simpa [k.isLt] using hnonneg k
    have heq : (∑ k : Fin n, ENNReal.ofReal ((if h : (k : ℕ) < n then A ⟨k, h⟩ else ∅).indicator
        (fun _ ↦ if h : (k : ℕ) < n then a ⟨k, h⟩ else 0) x)) =
        ENNReal.ofReal (∑ k : Fin n, (A k).indicator (fun _ ↦ a k) x) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      · intro k _
        by_cases hx : x ∈ A k <;> simp [hx, ha_nonneg k]
    have hsum_nonneg : 0 ≤ ∑ k : Fin n, (A k).indicator (fun _ ↦ a k) x := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      by_cases hx : x ∈ A k <;> simp [hx, ha_nonneg k]
    rw [heq, EReal.coe_ennreal_ofReal, max_eq_left hsum_nonneg]
  · rw [hsum_real]
  · exact absurd (summable_of_ne_finset_zero hvanish_real) hsum

private lemma coe_real_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem basicSum_padCountable {μ : Set X → ℝ≥0∞} {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hs : (padCountable n a A).IsSummableWith μ)
    (hfin : ∀ k : Fin n, a k ≠ 0 → μ (A k) ≠ ⊤) :
    (padCountable n a A).basicSum μ = (SimpleDecompRepr.finite n a A).basicSum μ := by
  have h1 : (padCountable n a A).basicSum μ =
      ((∑' k, (if h : k < n then a ⟨k, h⟩ else 0) *
        (μ (if h : k < n then A ⟨k, h⟩ else ∅)).toReal : ℝ) : EReal) :=
    basicSum_countable_of_isSummableWith hs
  rw [h1, basicSum_finite]
  have hvanish : ∀ k ∉ Finset.range n,
      (if h : k < n then a ⟨k, h⟩ else 0) * (μ (if h : k < n then A ⟨k, h⟩ else ∅)).toReal = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [not_lt.mpr hk]
  rw [tsum_eq_sum hvanish, ← Fin.sum_univ_eq_sum_range, coe_real_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · by_cases ha : a k = 0
    · simp [ha]
    · rw [EReal.coe_mul, EReal.coe_ennreal_toReal (hfin k ha)]
  · exact absurd k.isLt hk

end BasicPreds

end SimpleDecompRepr

/-! ### The Eight Simple-Function Families -/

/-- The eight simple-function families classified by partition (`P`) vs covering (`C`),
nonnegative (`+`) vs signed (`±`) coefficients, and finite vs countable (`μ`-summable) sums. -/
inductive DecompSimpleFamily where
  | finPartNonneg
  | finPartSigned
  | countPartNonneg
  | countPartSigned
  | finCoverNonneg
  | finCoverSigned
  | countCoverNonneg
  | countCoverSigned
  deriving DecidableEq

namespace DecompSimpleFamily

/-- Predicate characterizing nonnegative-coefficient families
(`𝒮^{P+}, 𝒮^{P+}_μ, 𝒮^{C+}, 𝒮^{C+}_μ`). -/
def IsNonneg : DecompSimpleFamily → Prop
  | .finPartNonneg | .countPartNonneg | .finCoverNonneg | .countCoverNonneg => True
  | .finPartSigned | .countPartSigned | .finCoverSigned | .countCoverSigned => False

/-- Predicate characterizing partition families (`𝒮^{P+}, 𝒮^{P±}, 𝒮^{P+}_μ, 𝒮^{P±}_μ`). -/
def IsPartitionFamily : DecompSimpleFamily → Prop
  | .finPartNonneg | .finPartSigned | .countPartNonneg | .countPartSigned => True
  | .finCoverNonneg | .finCoverSigned | .countCoverNonneg | .countCoverSigned => False

/-- Predicate characterizing covering families (`𝒮^{C+}, 𝒮^{C±}, 𝒮^{C+}_μ, 𝒮^{C±}_μ`). -/
def IsCoveringFamily : DecompSimpleFamily → Prop
  | .finCoverNonneg | .finCoverSigned | .countCoverNonneg | .countCoverSigned => True
  | .finPartNonneg | .finPartSigned | .countPartNonneg | .countPartSigned => False

/-- Membership `φ ∈ 𝒮` of a simple-function representation in one of the eight families. -/
def Mem {X : Type*} [MeasurableSpace X] (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    (φ : SimpleDecompRepr X) : Prop :=
  match 𝒮 with
  | .finPartNonneg =>
    ∃ n a A, φ = .finite n a A ∧ φ.IsMeasurable ∧ φ.IsNonnegCoeff ∧ φ.IsPartition
  | .finPartSigned =>
    ∃ n a A, φ = .finite n a A ∧ φ.IsMeasurable ∧ φ.IsPartition
  | .countPartNonneg =>
    ∃ a A, φ = .countable a A ∧ φ.IsMeasurable ∧ φ.IsNonnegCoeff ∧ φ.IsPartition ∧
      φ.IsSummableWith μ
  | .countPartSigned =>
    ∃ a A, φ = .countable a A ∧ φ.IsMeasurable ∧ φ.IsPartition ∧ φ.IsSummableWith μ
  | .finCoverNonneg =>
    ∃ n a A, φ = .finite n a A ∧ φ.IsMeasurable ∧ φ.IsNonnegCoeff ∧ φ.IsCovering
  | .finCoverSigned =>
    ∃ n a A, φ = .finite n a A ∧ φ.IsMeasurable ∧ φ.IsCovering
  | .countCoverNonneg =>
    ∃ a A, φ = .countable a A ∧ φ.IsMeasurable ∧ φ.IsNonnegCoeff ∧ φ.IsCovering ∧
      φ.IsSummableWith μ
  | .countCoverSigned =>
    ∃ a A, φ = .countable a A ∧ φ.IsMeasurable ∧ φ.IsCovering ∧ φ.IsSummableWith μ

section MemAPI

variable {X : Type*} [MeasurableSpace X] {μ : Set X → ℝ≥0∞}

theorem Mem.isMeasurable {𝒮 : DecompSimpleFamily} {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ) :
    φ.IsMeasurable := by
  cases 𝒮 with
  | finPartNonneg => rcases hφ with ⟨_, _, _, _, hM, _⟩; exact hM
  | finPartSigned => rcases hφ with ⟨_, _, _, _, hM, _⟩; exact hM
  | countPartNonneg => rcases hφ with ⟨_, _, _, hM, _⟩; exact hM
  | countPartSigned => rcases hφ with ⟨_, _, _, hM, _⟩; exact hM
  | finCoverNonneg => rcases hφ with ⟨_, _, _, _, hM, _⟩; exact hM
  | finCoverSigned => rcases hφ with ⟨_, _, _, _, hM, _⟩; exact hM
  | countCoverNonneg => rcases hφ with ⟨_, _, _, hM, _⟩; exact hM
  | countCoverSigned => rcases hφ with ⟨_, _, _, hM, _⟩; exact hM

theorem Mem.isCovering {𝒮 : DecompSimpleFamily} {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ) :
    φ.IsCovering := by
  cases 𝒮 with
  | finPartNonneg => rcases hφ with ⟨_, _, _, _, _, _, hP⟩; exact hP.isCovering
  | finPartSigned => rcases hφ with ⟨_, _, _, _, _, hP⟩; exact hP.isCovering
  | countPartNonneg => rcases hφ with ⟨_, _, _, _, _, hP, _⟩; exact hP.isCovering
  | countPartSigned => rcases hφ with ⟨_, _, _, _, hP, _⟩; exact hP.isCovering
  | finCoverNonneg => rcases hφ with ⟨_, _, _, _, _, _, hC⟩; exact hC
  | finCoverSigned => rcases hφ with ⟨_, _, _, _, _, hC⟩; exact hC
  | countCoverNonneg => rcases hφ with ⟨_, _, _, _, _, hC, _⟩; exact hC
  | countCoverSigned => rcases hφ with ⟨_, _, _, _, hC, _⟩; exact hC

theorem Mem.isSummableWith {𝒮 : DecompSimpleFamily} {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ) :
    φ.IsSummableWith μ := by
  cases 𝒮 with
  | finPartNonneg | finPartSigned | finCoverNonneg | finCoverSigned =>
    rcases hφ with ⟨_, _, _, rfl, _⟩; exact trivial
  | countPartNonneg => rcases hφ with ⟨_, _, _, _, _, _, hS⟩; exact hS
  | countPartSigned => rcases hφ with ⟨_, _, _, _, _, hS⟩; exact hS
  | countCoverNonneg => rcases hφ with ⟨_, _, _, _, _, _, hS⟩; exact hS
  | countCoverSigned => rcases hφ with ⟨_, _, _, _, _, hS⟩; exact hS

theorem Mem.isNonnegCoeff {𝒮 : DecompSimpleFamily} (h𝒮 : 𝒮.IsNonneg) {φ : SimpleDecompRepr X}
    (hφ : 𝒮.Mem μ φ) : φ.IsNonnegCoeff := by
  cases 𝒮 <;> simp only [IsNonneg] at h𝒮 <;> rcases hφ with ⟨_, _, h⟩ <;> tauto

theorem Mem.isPartition {𝒮 : DecompSimpleFamily} (h𝒮 : 𝒮.IsPartitionFamily)
    {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ) : φ.IsPartition := by
  cases 𝒮 <;> simp only [IsPartitionFamily] at h𝒮 <;> rcases hφ with ⟨_, _, h⟩ <;> tauto

theorem Mem.scale {𝒮 : DecompSimpleFamily} {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ)
    {c : ℝ} (hc : 0 ≤ c) : 𝒮.Mem μ (φ.scale c) := by
  cases 𝒮 with
  | finPartNonneg =>
    rcases hφ with ⟨n, a, A, rfl, hM, hN, hP⟩
    exact ⟨n, fun k ↦ c * a k, A, rfl, hM.scale c, hN.scale hc, hP.scale c⟩
  | finPartSigned =>
    rcases hφ with ⟨n, a, A, rfl, hM, hP⟩
    exact ⟨n, fun k ↦ c * a k, A, rfl, hM.scale c, hP.scale c⟩
  | countPartNonneg =>
    rcases hφ with ⟨a, A, rfl, hM, hN, hP, hS⟩
    exact ⟨fun k ↦ c * a k, A, rfl, hM.scale c, hN.scale hc, hP.scale c, hS.scale c⟩
  | countPartSigned =>
    rcases hφ with ⟨a, A, rfl, hM, hP, hS⟩
    exact ⟨fun k ↦ c * a k, A, rfl, hM.scale c, hP.scale c, hS.scale c⟩
  | finCoverNonneg =>
    rcases hφ with ⟨n, a, A, rfl, hM, hN, hC⟩
    exact ⟨n, fun k ↦ c * a k, A, rfl, hM.scale c, hN.scale hc, hC.scale c⟩
  | finCoverSigned =>
    rcases hφ with ⟨n, a, A, rfl, hM, hC⟩
    exact ⟨n, fun k ↦ c * a k, A, rfl, hM.scale c, hC.scale c⟩
  | countCoverNonneg =>
    rcases hφ with ⟨a, A, rfl, hM, hN, hC, hS⟩
    exact ⟨fun k ↦ c * a k, A, rfl, hM.scale c, hN.scale hc, hC.scale c, hS.scale c⟩
  | countCoverSigned =>
    rcases hφ with ⟨a, A, rfl, hM, hC, hS⟩
    exact ⟨fun k ↦ c * a k, A, rfl, hM.scale c, hC.scale c, hS.scale c⟩

/-- The constant zero representation `{(0, univ)}` belongs to every simple-function family. -/
theorem zero_mem (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily) :
    𝒮.Mem μ (match 𝒮 with
      | .finPartNonneg | .finPartSigned | .finCoverNonneg | .finCoverSigned =>
        .finite 1 (fun _ ↦ 0) (fun _ ↦ univ)
      | .countPartNonneg | .countPartSigned | .countCoverNonneg | .countCoverSigned =>
        SimpleDecompRepr.padCountable 1 (fun _ ↦ 0) (fun _ ↦ univ)) := by
  have hM : (SimpleDecompRepr.finite 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (univ : Set X))).IsMeasurable :=
    fun _ ↦ MeasurableSet.univ
  have hN : (SimpleDecompRepr.finite 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (univ : Set X))).IsNonnegCoeff :=
    fun _ ↦ le_rfl
  have hP : (SimpleDecompRepr.finite 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (univ : Set X))).IsPartition :=
    ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by ext x; simp⟩
  have hS :
      (SimpleDecompRepr.padCountable 1 (fun _ ↦ (0 : ℝ))
        (fun _ ↦ (univ : Set X))).IsSummableWith μ :=
    SimpleDecompRepr.padCountable_isSummableWith fun _ h ↦ absurd rfl h
  cases 𝒮 with
  | finPartNonneg => exact ⟨1, _, _, rfl, hM, hN, hP⟩
  | finPartSigned => exact ⟨1, _, _, rfl, hM, hP⟩
  | countPartNonneg =>
    exact ⟨_, _, rfl, SimpleDecompRepr.padCountable_isMeasurable hM,
      SimpleDecompRepr.padCountable_isNonnegCoeff hN,
      SimpleDecompRepr.padCountable_isPartition hP, hS⟩
  | countPartSigned =>
    exact ⟨_, _, rfl, SimpleDecompRepr.padCountable_isMeasurable hM,
      SimpleDecompRepr.padCountable_isPartition hP, hS⟩
  | finCoverNonneg => exact ⟨1, _, _, rfl, hM, hN, hP.isCovering⟩
  | finCoverSigned => exact ⟨1, _, _, rfl, hM, hP.isCovering⟩
  | countCoverNonneg =>
    exact ⟨_, _, rfl, SimpleDecompRepr.padCountable_isMeasurable hM,
      SimpleDecompRepr.padCountable_isNonnegCoeff hN,
      (SimpleDecompRepr.padCountable_isPartition hP).isCovering, hS⟩
  | countCoverSigned =>
    exact ⟨_, _, rfl, SimpleDecompRepr.padCountable_isMeasurable hM,
      (SimpleDecompRepr.padCountable_isPartition hP).isCovering, hS⟩

end MemAPI

end DecompSimpleFamily

end MeasureTheory
