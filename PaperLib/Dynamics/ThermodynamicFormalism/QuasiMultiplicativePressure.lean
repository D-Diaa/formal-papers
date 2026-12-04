module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import TauCeti.Topology.Instances.CantorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Subadditive

/-!
# Weak Quasi-Multiplicative Potentials and Partition-Sum Pressure

This module develops admissible Markov words, one-sided Markov cylinder sets, finite maximal
antichains, Feng's weak quasi-multiplicative potentials, and partition-sum pressure on one-sided
topological Markov shifts `Dynamics.OneSidedMarkovSpace T` under standard Lean axioms.

## Main Definitions

- `Dynamics.IsAdmissibleMarkovWord`: finite words admissible for a transition relation `T`.
- `Dynamics.oneSidedMarkovWordsFinset`: the finite set of length-`n` `T`-admissible words.
- `Dynamics.oneSidedMarkovCylinder`: cylinder sets `[w]` in `Dynamics.OneSidedMarkovSpace T`.
- `Dynamics.IsFiniteMaximalAntichain`: finite partitions of `Dynamics.OneSidedMarkovSpace T`
  into admissible cylinder sets.
- `Dynamics.IsWeakQuasiMultiplicative`: Feng's weak quasi-multiplicativity condition on word
  potentials `φ : List A → ℝ`.
- `Dynamics.markovPartitionSum` and `Dynamics.markovPotentialPressure`: level-`n` partition
  sums `Z_n(φ)` and asymptotic pressure `P(φ)`.

## Main Results

- `Dynamics.oneSidedMarkovCylinder_preimage_shift_iterate`: decomposition of
  `(σ^k)⁻¹([v]) ∩ [u]` into admissible cylinders `[u ++ j ++ v]`.
- `Dynamics.isFiniteMaximalAntichain_oneSidedMarkovWordsFinset`: level-`n` admissible words
  form a finite maximal antichain.
- `Dynamics.nonempty_oneSidedMarkovCylinder_of_isWeakQuasiMultiplicative`: every admissible
  word has a nonempty cylinder when a weak quasi-multiplicative potential exists.
- `Dynamics.tendsto_markovPotentialPressure_of_isWeakQuasiMultiplicative`: existence of the
  pressure limit and two-sided exponential partition-sum bounds.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

universe u

variable {A : Type u}

/-! ### Section 1: Admissible Markov Words and Finite Word Sets -/

/-- A finite word `w : List A` is `T`-admissible if every consecutive pair of letters satisfies
the transition relation `T`. -/
def IsAdmissibleMarkovWord (T : A → A → Prop) (w : List A) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < w.length), T w[i] w[i + 1]

/-- Definitional expansion of `Dynamics.IsAdmissibleMarkovWord`. -/
lemma isAdmissibleMarkovWord_def (T : A → A → Prop) (w : List A) :
    IsAdmissibleMarkovWord T w =
      ∀ (i : ℕ) (h : i + 1 < w.length), T w[i] w[i + 1] := by rfl

/-- Characterization of `Dynamics.IsAdmissibleMarkovWord`. -/
@[simp, grind =] lemma isAdmissibleMarkovWord_iff {T : A → A → Prop} {w : List A} :
    IsAdmissibleMarkovWord T w ↔
      ∀ (i : ℕ) (h : i + 1 < w.length), T w[i] w[i + 1] := by rfl

/-- The empty word is always `T`-admissible. -/
theorem isAdmissibleMarkovWord_nil (T : A → A → Prop) :
    IsAdmissibleMarkovWord T ([] : List A) := by
  intro i h; simp at h

/-- Every singleton word is `T`-admissible. -/
theorem isAdmissibleMarkovWord_singleton (T : A → A → Prop) (a : A) :
    IsAdmissibleMarkovWord T [a] := by
  intro i h; simp at h

/-- Any prefix of a `T`-admissible word is `T`-admissible. -/
theorem isAdmissibleMarkovWord_take {T : A → A → Prop} {w : List A}
    (hw : IsAdmissibleMarkovWord T w) (n : ℕ) :
    IsAdmissibleMarkovWord T (w.take n) := by
  intro i hi
  have hlen : i + 1 < w.length := by
    simp only [List.length_take] at hi; omega
  have h1 : (w.take n)[i] = w[i] := List.getElem_take
  have h2 : (w.take n)[i + 1] = w[i + 1] := List.getElem_take
  rw [h1, h2]
  exact hw i hlen

/-- Any suffix of a `T`-admissible word is `T`-admissible. -/
theorem isAdmissibleMarkovWord_drop {T : A → A → Prop} {w : List A}
    (hw : IsAdmissibleMarkovWord T w) (n : ℕ) :
    IsAdmissibleMarkovWord T (w.drop n) := by
  intro i hi
  rw [List.length_drop] at hi
  have hlen : n + i + 1 < w.length := by omega
  have h1 : (w.drop n)[i] = w[n + i] := List.getElem_drop
  have h2 : (w.drop n)[i + 1] = w[n + i + 1] := by
    simp [Nat.add_assoc]
  rw [h1, h2]
  exact hw (n + i) hlen

/-- The left factor of a `T`-admissible concatenation is `T`-admissible. -/
theorem IsAdmissibleMarkovWord.append_left {T : A → A → Prop} {u v : List A}
    (huv : IsAdmissibleMarkovWord T (u ++ v)) :
    IsAdmissibleMarkovWord T u := by
  have := isAdmissibleMarkovWord_take huv u.length
  simpa using this

/-- The right factor of a `T`-admissible concatenation is `T`-admissible. -/
theorem IsAdmissibleMarkovWord.append_right {T : A → A → Prop} {u v : List A}
    (huv : IsAdmissibleMarkovWord T (u ++ v)) :
    IsAdmissibleMarkovWord T v := by
  have := isAdmissibleMarkovWord_drop huv u.length
  simpa using this

/-- Any finite prefix of a sequence in `Dynamics.OneSidedMarkovSpace T` is `T`-admissible. -/
theorem isAdmissibleMarkovWord_of_prefix_oneSided {T : A → A → Prop}
    {x : OneSidedMarkovSpace T} {w : List A}
    (hw : ∀ (i : ℕ) (h : i < w.length), x.1 i = w[i]) :
    IsAdmissibleMarkovWord T w := by
  intro i hi
  rw [← hw i (by omega), ← hw (i + 1) hi]
  exact x.2 i

/-- The finite set of all `T`-admissible words of length `n` over a finite alphabet `A`. -/
noncomputable def oneSidedMarkovWordsFinset [Fintype A] (T : A → A → Prop) (n : ℕ) :
    Finset (List A) := by
  classical
  exact (wordsOfLengthFinset A n).filter (IsAdmissibleMarkovWord T)

/-- Membership in `Dynamics.oneSidedMarkovWordsFinset`. -/
@[simp, grind =] lemma mem_oneSidedMarkovWordsFinset_iff [Fintype A] {T : A → A → Prop}
    {n : ℕ} {w : List A} :
    w ∈ oneSidedMarkovWordsFinset T n ↔ w.length = n ∧ IsAdmissibleMarkovWord T w := by
  classical
  simp [oneSidedMarkovWordsFinset, mem_wordsOfLengthFinset_iff]

/-- At length `0`, the only `T`-admissible word is the empty word. -/
@[simp] lemma oneSidedMarkovWordsFinset_zero [Fintype A] (T : A → A → Prop) :
    oneSidedMarkovWordsFinset T 0 = {[]} := by
  ext w
  simp only [mem_oneSidedMarkovWordsFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ isAdmissibleMarkovWord_nil T⟩⟩

/-! ### Section 2: Markov Cylinders and Finite Maximal Antichains -/

/-- The cylinder set `[w]` in `Dynamics.OneSidedMarkovSpace T` of sequences beginning with `w`. -/
def oneSidedMarkovCylinder (T : A → A → Prop) (w : List A) : Set (OneSidedMarkovSpace T) :=
  {x | x.1 ∈ PiNat.wordCylinder w}

/-- Definitional expansion of `Dynamics.oneSidedMarkovCylinder`. -/
lemma oneSidedMarkovCylinder_def (T : A → A → Prop) (w : List A) :
    oneSidedMarkovCylinder T w = {x | x.1 ∈ PiNat.wordCylinder w} := by rfl

/-- Membership characterization for `Dynamics.oneSidedMarkovCylinder`. -/
@[simp, grind =] lemma mem_oneSidedMarkovCylinder_iff {T : A → A → Prop} {w : List A}
    {x : OneSidedMarkovSpace T} :
    x ∈ oneSidedMarkovCylinder T w ↔ ∀ (i : ℕ) (h : i < w.length), x.1 i = w[i] := by
  rw [oneSidedMarkovCylinder_def, Set.mem_ofPred_eq, PiNat.mem_wordCylinder_iff]

/-- The cylinder of the empty word is the whole shift space. -/
@[simp] lemma oneSidedMarkovCylinder_nil (T : A → A → Prop) :
    oneSidedMarkovCylinder T ([] : List A) = Set.univ := by
  ext x; simp

/-- Every inadmissible word has an empty cylinder in `Dynamics.OneSidedMarkovSpace T`. -/
theorem oneSidedMarkovCylinder_eq_empty_of_not_isAdmissible {T : A → A → Prop} {w : List A}
    (hw : ¬ IsAdmissibleMarkovWord T w) :
    oneSidedMarkovCylinder T w = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hx ↦ hw (isAdmissibleMarkovWord_of_prefix_oneSided
    (mem_oneSidedMarkovCylinder_iff.mp hx))

/-- Every Markov cylinder set is clopen when `A` has the discrete topology. -/
theorem isClopen_oneSidedMarkovCylinder [TopologicalSpace A] [DiscreteTopology A]
    (T : A → A → Prop) (w : List A) :
    IsClopen (oneSidedMarkovCylinder T w) :=
  (PiNat.isClopen_wordCylinder w).preimage continuous_subtype_val

/-- Every Markov cylinder set is measurable when singletons in `A` are measurable. -/
theorem measurableSet_oneSidedMarkovCylinder [MeasurableSpace A] [MeasurableSingletonClass A]
    (T : A → A → Prop) (w : List A) :
    MeasurableSet (oneSidedMarkovCylinder T w) :=
  (PiNat.measurableSet_wordCylinder w).preimage measurable_subtype_coe

/-- Incomparable words define disjoint Markov cylinder sets. -/
theorem disjoint_oneSidedMarkovCylinder_of_not_prefix {T : A → A → Prop} {u v : List A}
    (h : ¬ (u <+: v ∨ v <+: u)) :
    Disjoint (oneSidedMarkovCylinder T u) (oneSidedMarkovCylinder T v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  exact h (PiNat.prefix_or_prefix_of_mem_wordCylinder hxu hxv)

/-- Decomposition of `(σ^k)⁻¹([v]) ∩ [u]` into cylinders `[u ++ j ++ v]` for `k ≥ |u|`. -/
theorem oneSidedMarkovCylinder_preimage_shift_iterate {T : A → A → Prop}
    (u v : List A) {k : ℕ} (hk : u.length ≤ k) :
    (oneSidedMarkovShift T)^[k] ⁻¹' oneSidedMarkovCylinder T v ∩
      oneSidedMarkovCylinder T u =
      ⋃ j ∈ {j : List A | j.length = k - u.length ∧ IsAdmissibleMarkovWord T (u ++ j ++ v)},
        oneSidedMarkovCylinder T (u ++ j ++ v) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_oneSidedMarkovCylinder_iff, oneSidedMarkovShift_iterate_val_apply]
  constructor
  · rintro ⟨hv, hu⟩
    let j : List A := List.ofFn fun i : Fin (k - u.length) ↦ x.1 (u.length + i.1)
    have hjlen : j.length = k - u.length := by simp [j]
    have hmem : ∀ (i : ℕ) (hi : i < (u ++ j ++ v).length), x.1 i = (u ++ j ++ v)[i] := by
      intro i hi
      simp only [List.length_append, hjlen] at hi
      by_cases hi1 : i < u.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
        exact hu i hi1
      · by_cases hi2 : i < k
        · have hsub : i - u.length < j.length := by omega
          rw [List.getElem_append_left (by simp [hjlen]; omega),
            List.getElem_append_right (by omega)]
          simp only [j, List.getElem_ofFn]
          exact congrArg x.1 (by omega)
        · rw [List.getElem_append_right (by simp [hjlen]; omega)]
          have hsub : i - (u ++ j).length < v.length := by simp [hjlen]; omega
          have hidx : (u ++ j).length = k := by simp [hjlen]; omega
          simpa [hidx, Nat.sub_add_cancel (by omega : k ≤ i)] using hv (i - k) (by omega)
    exact ⟨j, ⟨hjlen, isAdmissibleMarkovWord_of_prefix_oneSided hmem⟩, hmem⟩
  · rintro ⟨j, ⟨hjlen, _⟩, hmem⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hlen : i + k < (u ++ j ++ v).length := by simp [hjlen]; omega
      have h1 := hmem (i + k) hlen
      rw [List.getElem_append_right (by simp [hjlen]; omega)] at h1
      have hidx : i + k - (u.length + j.length) = i := by omega
      simpa [List.length_append, hidx] using h1
    · have hlen : i < (u ++ j ++ v).length := by simp; omega
      have h1 := hmem i hlen
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi] at h1
      exact h1

/-- A finite set `Γ` of `T`-admissible words is a finite maximal antichain if its cylinders
partition `Dynamics.OneSidedMarkovSpace T`. -/
def IsFiniteMaximalAntichain (T : A → A → Prop) (Γ : Finset (List A)) : Prop :=
  (∀ w ∈ Γ, IsAdmissibleMarkovWord T w) ∧
    ∀ x : OneSidedMarkovSpace T, ∃! w ∈ Γ, x ∈ oneSidedMarkovCylinder T w

/-- Definitional expansion of `Dynamics.IsFiniteMaximalAntichain`. -/
lemma isFiniteMaximalAntichain_def (T : A → A → Prop) (Γ : Finset (List A)) :
    IsFiniteMaximalAntichain T Γ =
      ((∀ w ∈ Γ, IsAdmissibleMarkovWord T w) ∧
        ∀ x : OneSidedMarkovSpace T, ∃! w ∈ Γ, x ∈ oneSidedMarkovCylinder T w) := by rfl

/-- Characterization of `Dynamics.IsFiniteMaximalAntichain`. -/
@[simp, grind =] lemma isFiniteMaximalAntichain_iff {T : A → A → Prop} {Γ : Finset (List A)} :
    IsFiniteMaximalAntichain T Γ ↔
      (∀ w ∈ Γ, IsAdmissibleMarkovWord T w) ∧
        ∀ x : OneSidedMarkovSpace T, ∃! w ∈ Γ, x ∈ oneSidedMarkovCylinder T w := by rfl

/-- The set of all length-`n` `T`-admissible words forms a finite maximal antichain. -/
theorem isFiniteMaximalAntichain_oneSidedMarkovWordsFinset [Fintype A]
    (T : A → A → Prop) (n : ℕ) :
    IsFiniteMaximalAntichain T (oneSidedMarkovWordsFinset T n) := by
  refine ⟨fun w hw ↦ (mem_oneSidedMarkovWordsFinset_iff.mp hw).2, fun x ↦ ?_⟩
  let w : List A := List.ofFn fun i : Fin n ↦ x.1 i.1
  have hxw : x ∈ oneSidedMarkovCylinder T w :=
    mem_oneSidedMarkovCylinder_iff.mpr fun i hi ↦ by simp [w]
  refine ⟨w, ⟨mem_oneSidedMarkovWordsFinset_iff.mpr
    ⟨by simp [w], isAdmissibleMarkovWord_of_prefix_oneSided
      (mem_oneSidedMarkovCylinder_iff.mp hxw)⟩, hxw⟩, ?_⟩
  rintro v ⟨hv_mem, hxv⟩
  have hv_len : v.length = n := (mem_oneSidedMarkovWordsFinset_iff.mp hv_mem).1
  refine List.ext_getElem (by simp [w, hv_len]) fun i hi1 hi2 ↦
    (mem_oneSidedMarkovCylinder_iff.mp hxv i hi1).symm.trans
      (mem_oneSidedMarkovCylinder_iff.mp hxw i hi2)

/-- Any measure sums over the cylinders of a finite maximal antichain to the total mass. -/
theorem sum_measure_oneSidedMarkovCylinder_of_isFiniteMaximalAntichain
    [MeasurableSpace A] [MeasurableSingletonClass A] {T : A → A → Prop}
    {Γ : Finset (List A)} (hΓ : IsFiniteMaximalAntichain T Γ)
    (μ : Measure (OneSidedMarkovSpace T)) :
    ∑ w ∈ Γ, μ (oneSidedMarkovCylinder T w) = μ Set.univ := by
  have hunion : (⋃ w ∈ Γ, oneSidedMarkovCylinder T w) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hΓ.2 x with ⟨w, ⟨hwΓ, hxw⟩, _⟩
    exact ⟨w, hwΓ, hxw⟩
  have hdisj : Set.PairwiseDisjoint (Γ : Set (List A)) (oneSidedMarkovCylinder T) := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    rcases hΓ.2 x with ⟨w, _, huniq⟩
    exact huv ((huniq u ⟨hu, hxu⟩).trans (huniq v ⟨hv, hxv⟩).symm)
  rw [← hunion, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedMarkovCylinder T w)]

/-- Any probability measure sums over the cylinders of a finite maximal antichain to `1`. -/
theorem sum_measure_oneSidedMarkovCylinder_eq_one_of_isFiniteMaximalAntichain
    [MeasurableSpace A] [MeasurableSingletonClass A] {T : A → A → Prop}
    {Γ : Finset (List A)} (hΓ : IsFiniteMaximalAntichain T Γ)
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ] :
    ∑ w ∈ Γ, μ (oneSidedMarkovCylinder T w) = 1 := by
  rw [sum_measure_oneSidedMarkovCylinder_of_isFiniteMaximalAntichain hΓ μ, measure_univ]

/-! ### Section 3: Weak Quasi-Multiplicative Potentials and Pressure -/

/-- Feng's weak quasi-multiplicativity condition for a word potential `φ : List A → ℝ` on the
language of `T`-admissible finite words. -/
def IsWeakQuasiMultiplicative (T : A → A → Prop) (φ : List A → ℝ) : Prop :=
  (∀ w, IsAdmissibleMarkovWord T w → 0 ≤ φ w) ∧
  (∃ w₀, w₀ ≠ [] ∧ IsAdmissibleMarkovWord T w₀ ∧ 0 < φ w₀) ∧
  (∃ C₁ > 0, ∀ u v, IsAdmissibleMarkovWord T (u ++ v) → φ (u ++ v) ≤ C₁ * φ u * φ v) ∧
  (∃ C₂ > 0, ∃ z : ℕ, ∀ u v, IsAdmissibleMarkovWord T u → IsAdmissibleMarkovWord T v →
    ∃ k, k.length ≤ z ∧ IsAdmissibleMarkovWord T (u ++ k ++ v) ∧
      φ u * φ v ≤ C₂ * φ (u ++ k ++ v))

/-- Definitional expansion of `Dynamics.IsWeakQuasiMultiplicative`. -/
lemma isWeakQuasiMultiplicative_def (T : A → A → Prop) (φ : List A → ℝ) :
    IsWeakQuasiMultiplicative T φ =
      ((∀ w, IsAdmissibleMarkovWord T w → 0 ≤ φ w) ∧
      (∃ w₀, w₀ ≠ [] ∧ IsAdmissibleMarkovWord T w₀ ∧ 0 < φ w₀) ∧
      (∃ C₁ > 0, ∀ u v, IsAdmissibleMarkovWord T (u ++ v) → φ (u ++ v) ≤ C₁ * φ u * φ v) ∧
      (∃ C₂ > 0, ∃ z : ℕ, ∀ u v, IsAdmissibleMarkovWord T u → IsAdmissibleMarkovWord T v →
        ∃ k, k.length ≤ z ∧ IsAdmissibleMarkovWord T (u ++ k ++ v) ∧
          φ u * φ v ≤ C₂ * φ (u ++ k ++ v))) := by rfl

/-- Characterization of `Dynamics.IsWeakQuasiMultiplicative`. -/
@[simp, grind =] lemma isWeakQuasiMultiplicative_iff {T : A → A → Prop} {φ : List A → ℝ} :
    IsWeakQuasiMultiplicative T φ ↔
      (∀ w, IsAdmissibleMarkovWord T w → 0 ≤ φ w) ∧
      (∃ w₀, w₀ ≠ [] ∧ IsAdmissibleMarkovWord T w₀ ∧ 0 < φ w₀) ∧
      (∃ C₁ > 0, ∀ u v, IsAdmissibleMarkovWord T (u ++ v) → φ (u ++ v) ≤ C₁ * φ u * φ v) ∧
      (∃ C₂ > 0, ∃ z : ℕ, ∀ u v, IsAdmissibleMarkovWord T u → IsAdmissibleMarkovWord T v →
        ∃ k, k.length ≤ z ∧ IsAdmissibleMarkovWord T (u ++ k ++ v) ∧
          φ u * φ v ≤ C₂ * φ (u ++ k ++ v)) := by rfl

/-- A weak quasi-multiplicative potential is nonnegative on every admissible word. -/
theorem IsWeakQuasiMultiplicative.nonneg {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {w : List A} (hw : IsAdmissibleMarkovWord T w) :
    0 ≤ φ w :=
  hφ.1 w hw

/-- A weak quasi-multiplicative potential is strictly positive on the empty word. -/
theorem IsWeakQuasiMultiplicative.pos_nil {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) :
    0 < φ [] := by
  rcases hφ.2.1 with ⟨w₀, _, hw₀_adm, hw₀_pos⟩
  rcases hφ.2.2.1 with ⟨C₁, hC₁, hsub⟩
  have hle : φ w₀ ≤ C₁ * φ [] * φ w₀ := by
    simpa using hsub [] w₀ (by simpa using hw₀_adm)
  have h1 : 0 < C₁ * φ [] := by
    by_contra hle0
    push Not at hle0
    have : C₁ * φ [] * φ w₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hw₀_pos.le
    linarith
  exact pos_of_mul_pos_right h1 hC₁.le

/-- Positive real powers preserve weak quasi-multiplicativity. -/
theorem IsWeakQuasiMultiplicative.rpow {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {t : ℝ} (ht : 0 < t) :
    IsWeakQuasiMultiplicative T (fun w ↦ (φ w) ^ t) := by
  rcases hφ with ⟨hnn, ⟨w₀, hw₀_ne, hw₀_adm, hw₀_pos⟩, ⟨C₁, hC₁, hsub⟩, ⟨C₂, hC₂, z, hqm⟩⟩
  refine ⟨fun w hw ↦ Real.rpow_nonneg (hnn w hw) t,
    ⟨w₀, hw₀_ne, hw₀_adm, Real.rpow_pos_of_pos hw₀_pos t⟩,
    ⟨C₁ ^ t, Real.rpow_pos_of_pos hC₁ t, fun u v huv ↦ ?_⟩,
    ⟨C₂ ^ t, Real.rpow_pos_of_pos hC₂ t, z, fun u v hu hv ↦ ?_⟩⟩
  · have hu : 0 ≤ φ u := hnn u huv.append_left
    have hv : 0 ≤ φ v := hnn v huv.append_right
    calc (φ (u ++ v)) ^ t
        ≤ (C₁ * φ u * φ v) ^ t :=
          Real.rpow_le_rpow (hnn _ huv) (hsub u v huv) ht.le
      _ = (C₁ * φ u) ^ t * (φ v) ^ t :=
          Real.mul_rpow (mul_nonneg hC₁.le hu) hv
      _ = C₁ ^ t * (φ u) ^ t * (φ v) ^ t := by
          rw [Real.mul_rpow hC₁.le hu]
  · rcases hqm u v hu hv with ⟨k, hk, hadm, hle⟩
    refine ⟨k, hk, hadm, ?_⟩
    have hu0 : 0 ≤ φ u := hnn u hu
    have hv0 : 0 ≤ φ v := hnn v hv
    calc (φ u) ^ t * (φ v) ^ t
        = (φ u * φ v) ^ t := (Real.mul_rpow hu0 hv0).symm
      _ ≤ (C₂ * φ (u ++ k ++ v)) ^ t :=
          Real.rpow_le_rpow (mul_nonneg hu0 hv0) hle ht.le
      _ = C₂ ^ t * (φ (u ++ k ++ v)) ^ t := Real.mul_rpow hC₂.le (hnn _ hadm)

/-- Exponential length tilting preserves weak quasi-multiplicativity. -/
theorem IsWeakQuasiMultiplicative.mul_pow_length {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {a : ℝ} (ha : 0 < a) :
    IsWeakQuasiMultiplicative T (fun w ↦ φ w * a ^ w.length) := by
  rcases hφ with ⟨hnn, ⟨w₀, hw₀_ne, hw₀_adm, hw₀_pos⟩, ⟨C₁, hC₁, hsub⟩, ⟨C₂, hC₂, z, hqm⟩⟩
  let M : ℝ := max 1 a⁻¹
  have hM1 : 1 ≤ M := le_max_left 1 a⁻¹
  have hMa : a⁻¹ ≤ M := le_max_right 1 a⁻¹
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨fun w hw ↦ mul_nonneg (hnn w hw) (pow_nonneg ha.le _),
    ⟨w₀, hw₀_ne, hw₀_adm, mul_pos hw₀_pos (pow_pos ha _)⟩,
    ⟨C₁, hC₁, fun u v huv ↦ ?_⟩,
    ⟨C₂ * M ^ z, mul_pos hC₂ (pow_pos hMpos z), z, fun u v hu hv ↦ ?_⟩⟩
  · dsimp only
    have hlen : a ^ (u ++ v).length = a ^ u.length * a ^ v.length := by
      rw [List.length_append, pow_add]
    rw [hlen]
    have := mul_le_mul_of_nonneg_right (hsub u v huv)
      (mul_nonneg (pow_nonneg ha.le u.length) (pow_nonneg ha.le v.length))
    linarith
  · dsimp only
    rcases hqm u v hu hv with ⟨k, hk, hadm, hle⟩
    refine ⟨k, hk, hadm, ?_⟩
    have hpow : a⁻¹ ^ k.length ≤ M ^ z :=
      (pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hMa k.length).trans
        (pow_le_pow_right₀ hM1 hk)
    have hlen : a ^ (u ++ k ++ v).length = a ^ u.length * a ^ v.length * a ^ k.length := by
      simp [List.length_append, pow_add]; ring
    have ha_k : 0 < a ^ k.length := pow_pos ha k.length
    have hstep1 :
        φ u * a ^ u.length * (φ v * a ^ v.length) ≤
          C₂ * φ (u ++ k ++ v) * (a ^ u.length * a ^ v.length) := by
      have := mul_le_mul_of_nonneg_right hle
        (mul_nonneg (pow_nonneg ha.le u.length) (pow_nonneg ha.le v.length))
      linarith
    have hstep2 :
        C₂ * φ (u ++ k ++ v) * (a ^ u.length * a ^ v.length) =
          C₂ * a⁻¹ ^ k.length * (φ (u ++ k ++ v) * a ^ (u ++ k ++ v).length) := by
      rw [hlen, inv_pow]
      field_simp [ha_k.ne']
    rw [hstep2] at hstep1
    refine hstep1.trans ?_
    have hnn_rhs : 0 ≤ φ (u ++ k ++ v) * a ^ (u ++ k ++ v).length :=
      mul_nonneg (hnn _ hadm) (pow_nonneg ha.le _)
    have hC2_le : C₂ * a⁻¹ ^ k.length ≤ C₂ * M ^ z :=
      mul_le_mul_of_nonneg_left hpow hC₂.le
    exact mul_le_mul_of_nonneg_right hC2_le hnn_rhs

/-- The level-`n` partition sum `Z_n(φ) = ∑_{|w|=n} φ(w)` over `T`-admissible words. -/
noncomputable def markovPartitionSum [Fintype A] (T : A → A → Prop) (φ : List A → ℝ) (n : ℕ) :
    ℝ :=
  ∑ w ∈ oneSidedMarkovWordsFinset T n, φ w

/-- Definitional expansion of `Dynamics.markovPartitionSum`. -/
lemma markovPartitionSum_def [Fintype A] (T : A → A → Prop) (φ : List A → ℝ) (n : ℕ) :
    markovPartitionSum T φ n = ∑ w ∈ oneSidedMarkovWordsFinset T n, φ w := by rfl

/-- The asymptotic pressure `P(φ) = limsup_{n → ∞} n⁻¹ log Z_n(φ)`. -/
noncomputable def markovPotentialPressure [Fintype A] (T : A → A → Prop) (φ : List A → ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (markovPartitionSum T φ n)) Filter.atTop

/-- Definitional expansion of `Dynamics.markovPotentialPressure`. -/
lemma markovPotentialPressure_def [Fintype A] (T : A → A → Prop) (φ : List A → ℝ) :
    markovPotentialPressure T φ =
      Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (markovPartitionSum T φ n))
        Filter.atTop := by rfl

/-- For a weak quasi-multiplicative potential, every `T`-admissible word has a nonempty cylinder
in `Dynamics.OneSidedMarkovSpace T`. -/
theorem nonempty_oneSidedMarkovCylinder_of_isWeakQuasiMultiplicative {T : A → A → Prop}
    {φ : List A → ℝ} (hφ : IsWeakQuasiMultiplicative T φ) {w : List A}
    (hw : IsAdmissibleMarkovWord T w) :
    (oneSidedMarkovCylinder T w).Nonempty := by
  classical
  rcases hφ with ⟨_, ⟨w₀, hw₀_ne, hw₀_adm, _⟩, _, ⟨_, _, _, hqm⟩⟩
  have hw₀_len : 1 ≤ w₀.length := List.length_pos_of_ne_nil hw₀_ne
  let step : {v : List A // IsAdmissibleMarkovWord T v} →
      {v : List A // IsAdmissibleMarkovWord T v} := fun v ↦
    ⟨v.1 ++ (hqm v.1 w₀ v.2 hw₀_adm).choose ++ w₀,
      (hqm v.1 w₀ v.2 hw₀_adm).choose_spec.2.1⟩
  let u : ℕ → {v : List A // IsAdmissibleMarkovWord T v} :=
    Nat.rec ⟨w, hw⟩ (fun _ cur ↦ step cur)
  have hpre_succ : ∀ n, (u n).1 <+: (u (n + 1)).1 := fun n ↦
    ⟨(hqm (u n).1 w₀ (u n).2 hw₀_adm).choose ++ w₀, by simp [u, step, List.append_assoc]⟩
  have hpre : ∀ m n, m ≤ n → (u m).1 <+: (u n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hpre_succ _)
  have hlen : ∀ n, n ≤ (u n).1.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      change m + 1 ≤ ((u m).1 ++ _ ++ w₀).length
      simp only [List.length_append]; omega
  let x : ℕ → A := fun i ↦ (u (i + 1)).1[i]'(by have := hlen (i + 1); omega)
  have hx_eq : ∀ n (i : ℕ) (hi : i < (u n).1.length), x i = (u n).1[i] := by
    intro n i hi
    rcases le_total n (i + 1) with hle | hle
    · exact ((hpre n (i + 1) hle).getElem hi).symm
    · exact (hpre (i + 1) n hle).getElem (by have := hlen (i + 1); omega)
  have hx_adm : IsOneSidedMarkovAdmissible T x := fun i ↦ by
    have hi1 : i < (u (i + 2)).1.length := by have := hlen (i + 2); omega
    have hi2 : i + 1 < (u (i + 2)).1.length := by have := hlen (i + 2); omega
    rw [hx_eq (i + 2) i hi1, hx_eq (i + 2) (i + 1) hi2]
    exact (u (i + 2)).2 i hi2
  exact ⟨⟨x, hx_adm⟩, mem_oneSidedMarkovCylinder_iff.mpr (hx_eq 0)⟩

private lemma exists_admissible_ge_length_pos {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) :
    ∀ n : ℕ, ∃ w : List A, n ≤ w.length ∧ IsAdmissibleMarkovWord T w ∧ 0 < φ w := by
  rcases hφ with ⟨_, ⟨w₀, hw₀_ne, hw₀_adm, hw₀_pos⟩, _, ⟨C₂, hC₂, _, hqm⟩⟩
  have hw₀_len : 1 ≤ w₀.length := List.length_pos_of_ne_nil hw₀_ne
  intro n
  induction n with
  | zero => exact ⟨w₀, Nat.zero_le _, hw₀_adm, hw₀_pos⟩
  | succ m ih =>
    rcases ih with ⟨w, hw_len, hw_adm, hw_pos⟩
    rcases hqm w w₀ hw_adm hw₀_adm with ⟨k, _, hadm, hle⟩
    exact ⟨w ++ k ++ w₀, by simp only [List.length_append]; omega, hadm,
      pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hw_pos hw₀_pos) hle) hC₂.le⟩

/-- For a weak quasi-multiplicative potential, every level-`n` partition sum is strictly
positive. -/
theorem markovPartitionSum_pos [Fintype A] {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) (n : ℕ) :
    0 < markovPartitionSum T φ n := by
  rcases exists_admissible_ge_length_pos hφ n with ⟨W, hW_len, hW_adm, hW_pos⟩
  rcases hφ.2.2.1 with ⟨C₁, _, hsub⟩
  let u := W.take n
  have hu_adm : IsAdmissibleMarkovWord T u := isAdmissibleMarkovWord_take hW_adm n
  have hle : φ W ≤ C₁ * φ u * φ (W.drop n) := by
    have hsplit : u ++ W.drop n = W := List.take_append_drop n W
    simpa only [hsplit] using hsub u (W.drop n) (hsplit.symm ▸ hW_adm)
  have hu_pos : 0 < φ u := by
    by_contra hle0
    push Not at hle0
    rw [le_antisymm hle0 (hφ.nonneg hu_adm), mul_zero, zero_mul] at hle
    linarith
  rw [markovPartitionSum_def]
  exact lt_of_lt_of_le hu_pos
    (Finset.single_le_sum (fun w hw ↦ hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hw).2)
      (mem_oneSidedMarkovWordsFinset_iff.mpr ⟨by simp [u, hW_len], hu_adm⟩))

/-- Submultiplicativity of level partition sums under submultiplicativity of `φ`. -/
theorem markovPartitionSum_add_le [Fintype A] {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsub : ∀ u v, IsAdmissibleMarkovWord T (u ++ v) → φ (u ++ v) ≤ C₁ * φ u * φ v)
    (m n : ℕ) :
    markovPartitionSum T φ (m + n) ≤
      C₁ * markovPartitionSum T φ m * markovPartitionSum T φ n := by
  classical
  rw [markovPartitionSum_def, markovPartitionSum_def, markovPartitionSum_def]
  have hle1 :
      ∑ w ∈ oneSidedMarkovWordsFinset T (m + n), φ w ≤
        ∑ w ∈ oneSidedMarkovWordsFinset T (m + n), C₁ * φ (w.take m) * φ (w.drop m) := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hadm := (mem_oneSidedMarkovWordsFinset_iff.mp hw).2
    have hsplit : w.take m ++ w.drop m = w := List.take_append_drop m w
    simpa only [hsplit] using hsub (w.take m) (w.drop m) (hsplit.symm ▸ hadm)
  let f : List A → List A × List A := fun w ↦ (w.take m, w.drop m)
  have hfinj : Set.InjOn f (oneSidedMarkovWordsFinset T (m + n)) := by
    intro w₁ _ w₂ _ hEq
    have h1 : w₁.take m = w₂.take m := congrArg Prod.fst hEq
    have h2 : w₁.drop m = w₂.drop m := congrArg Prod.snd hEq
    rw [← List.take_append_drop m w₁, ← List.take_append_drop m w₂, h1, h2]
  have hsub_img :
      (oneSidedMarkovWordsFinset T (m + n)).image f ⊆
        oneSidedMarkovWordsFinset T m ×ˢ oneSidedMarkovWordsFinset T n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases mem_oneSidedMarkovWordsFinset_iff.mp hw with ⟨hlen, hadm⟩
    exact Finset.mem_product.mpr
      ⟨mem_oneSidedMarkovWordsFinset_iff.mpr
          ⟨by rw [List.length_take, hlen]; omega, isAdmissibleMarkovWord_take hadm m⟩,
       mem_oneSidedMarkovWordsFinset_iff.mpr
          ⟨by rw [List.length_drop, hlen]; omega, isAdmissibleMarkovWord_drop hadm m⟩⟩
  have hle2 :
      ∑ w ∈ oneSidedMarkovWordsFinset T (m + n), C₁ * φ (w.take m) * φ (w.drop m) ≤
        ∑ p ∈ oneSidedMarkovWordsFinset T m ×ˢ oneSidedMarkovWordsFinset T n,
          C₁ * φ p.1 * φ p.2 := by
    rw [← Finset.sum_image (f := fun p : List A × List A ↦ C₁ * φ p.1 * φ p.2) hfinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun p hp _ ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact mul_nonneg (mul_nonneg hC₁ (hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hp1).2))
      (hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp hp2).2)
  have heq :
      ∑ p ∈ oneSidedMarkovWordsFinset T m ×ˢ oneSidedMarkovWordsFinset T n,
        C₁ * φ p.1 * φ p.2 =
      C₁ * (∑ u ∈ oneSidedMarkovWordsFinset T m, φ u) *
        (∑ v ∈ oneSidedMarkovWordsFinset T n, φ v) := by
    rw [Finset.sum_product]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  exact hle1.trans (hle2.trans heq.le)

/-- Weak supermultiplicativity of level partition sums via bounded-length bridging words. -/
theorem markovPartitionSum_mul_le [Fintype A] {T : A → A → Prop} {φ : List A → ℝ}
    (hφ : IsWeakQuasiMultiplicative T φ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {z : ℕ}
    (hqm : ∀ u v, IsAdmissibleMarkovWord T u → IsAdmissibleMarkovWord T v →
      ∃ k, k.length ≤ z ∧ IsAdmissibleMarkovWord T (u ++ k ++ v) ∧
        φ u * φ v ≤ C₂ * φ (u ++ k ++ v))
    (m n : ℕ) :
    markovPartitionSum T φ m * markovPartitionSum T φ n ≤
      C₂ * ∑ r ∈ Finset.range (z + 1), markovPartitionSum T φ (m + n + r) := by
  classical
  let Wm := oneSidedMarkovWordsFinset T m
  let Wn := oneSidedMarkovWordsFinset T n
  let kOf : List A × List A → List A := fun p ↦
    if h : IsAdmissibleMarkovWord T p.1 ∧ IsAdmissibleMarkovWord T p.2 then
      (hqm p.1 p.2 h.1 h.2).choose
    else []
  have hk_spec : ∀ p ∈ Wm ×ˢ Wn, (kOf p).length ≤ z ∧
      IsAdmissibleMarkovWord T (p.1 ++ kOf p ++ p.2) ∧
      φ p.1 * φ p.2 ≤ C₂ * φ (p.1 ++ kOf p ++ p.2) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := (mem_oneSidedMarkovWordsFinset_iff.mp hp1).2
    have h2 := (mem_oneSidedMarkovWordsFinset_iff.mp hp2).2
    have hk : kOf p = (hqm p.1 p.2 h1 h2).choose := by
      dsimp only [kOf]; split_ifs with h
      · rfl
      · exact absurd ⟨h1, h2⟩ h
    rw [hk]
    exact (hqm p.1 p.2 h1 h2).choose_spec
  let g : List A × List A → Σ _ : ℕ, List A := fun p ↦ ⟨(kOf p).length, p.1 ++ kOf p ++ p.2⟩
  have hginj : Set.InjOn g (Wm ×ˢ Wn : Finset (List A × List A)) := by
    intro p hp q hq hEq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hp1, _⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hq) with ⟨hq1, _⟩
    have hp1l : p.1.length = m := (mem_oneSidedMarkovWordsFinset_iff.mp hp1).1
    have hq1l : q.1.length = m := (mem_oneSidedMarkovWordsFinset_iff.mp hq1).1
    have hr : (kOf p).length = (kOf q).length := congrArg Sigma.fst hEq
    have hw : p.1 ++ kOf p ++ p.2 = q.1 ++ kOf q ++ q.2 := by
      simpa [g] using congrArg Sigma.snd hEq
    have hfst : p.1 = q.1 := by
      have ht := congrArg (List.take m) hw
      rwa [List.append_assoc, List.append_assoc, List.take_left' hp1l,
        List.take_left' hq1l] at ht
    have hsnd : p.2 = q.2 := by
      have hd := congrArg (List.drop (m + (kOf p).length)) hw
      have hlp : (p.1 ++ kOf p).length = m + (kOf p).length := by simp [hp1l]
      have hlq : (q.1 ++ kOf q).length = m + (kOf p).length := by simp [hq1l, hr]
      rwa [List.drop_left' hlp, List.drop_left' hlq] at hd
    exact Prod.ext hfst hsnd
  let S : Finset (Σ _ : ℕ, List A) :=
    (Finset.range (z + 1)).sigma fun r ↦ oneSidedMarkovWordsFinset T (m + n + r)
  have hsub : (Wm ×ˢ Wn).image g ⊆ S := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases hk_spec p hp with ⟨hklen, hadm, _⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp1l : p.1.length = m := (mem_oneSidedMarkovWordsFinset_iff.mp hp1).1
    have hp2l : p.2.length = n := (mem_oneSidedMarkovWordsFinset_iff.mp hp2).1
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [g]; omega),
      mem_oneSidedMarkovWordsFinset_iff.mpr ⟨?_, hadm⟩⟩
    simp only [g, List.length_append, hp1l, hp2l]; omega
  calc markovPartitionSum T φ m * markovPartitionSum T φ n
      = ∑ p ∈ Wm ×ˢ Wn, φ p.1 * φ p.2 := by
        rw [markovPartitionSum_def, markovPartitionSum_def, Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ Wm ×ˢ Wn, C₂ * φ (g p).2 := Finset.sum_le_sum fun p hp ↦ (hk_spec p hp).2.2
    _ = ∑ q ∈ (Wm ×ˢ Wn).image g, C₂ * φ q.2 :=
        (Finset.sum_image (f := fun q : Σ _ : ℕ, List A ↦ C₂ * φ q.2) hginj).symm
    _ ≤ ∑ q ∈ S, C₂ * φ q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦
          mul_nonneg hC₂ (hφ.nonneg (mem_oneSidedMarkovWordsFinset_iff.mp
            (Finset.mem_sigma.mp hq).2).2)
    _ = C₂ * ∑ r ∈ Finset.range (z + 1), markovPartitionSum T φ (m + n + r) := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [markovPartitionSum_def, Finset.mul_sum]

/-- Existence of the pressure limit and two-sided exponential partition-sum bounds for a weak
quasi-multiplicative potential on `Dynamics.OneSidedMarkovSpace T`. -/
theorem tendsto_markovPotentialPressure_of_isWeakQuasiMultiplicative [Fintype A]
    {T : A → A → Prop} {φ : List A → ℝ} (hφ : IsWeakQuasiMultiplicative T φ) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (markovPartitionSum T φ n))
        Filter.atTop (𝓝 (markovPotentialPressure T φ)) ∧
      ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ 0 < C_hi ∧ ∀ n : ℕ,
        C_lo * Real.exp ((n : ℝ) * markovPotentialPressure T φ) ≤ markovPartitionSum T φ n ∧
        markovPartitionSum T φ n ≤ C_hi * Real.exp ((n : ℝ) * markovPotentialPressure T φ) := by
  rcases hφ.2.2.1 with ⟨C₁, hC₁, hsub⟩
  rcases hφ.2.2.2 with ⟨C₂, hC₂, z, hqm⟩
  let Z : ℕ → ℝ := markovPartitionSum T φ
  have hZpos : ∀ n, 0 < Z n := markovPartitionSum_pos hφ
  have hZsub : ∀ m n, Z (m + n) ≤ C₁ * Z m * Z n :=
    markovPartitionSum_add_le hφ hC₁.le hsub
  let S_z : ℝ := ∑ r ∈ Finset.range (z + 1), Z r
  have hSz_pos : 0 < S_z := lt_of_lt_of_le (hZpos 0)
    (Finset.single_le_sum (fun r _ ↦ (hZpos r).le) (Finset.mem_range.mpr (Nat.zero_lt_succ z)))
  let K : ℝ := C₁ * C₂ * S_z
  have hKpos : 0 < K := mul_pos (mul_pos hC₁ hC₂) hSz_pos
  have hZsup : ∀ m n, Z m * Z n ≤ K * Z (m + n) := fun m n ↦ by
    have h1 := markovPartitionSum_mul_le hφ hC₂.le hqm m n
    have h2 : ∑ r ∈ Finset.range (z + 1), Z (m + n + r) ≤
        ∑ r ∈ Finset.range (z + 1), C₁ * Z (m + n) * Z r :=
      Finset.sum_le_sum fun r _ ↦ hZsub (m + n) r
    have h3 : C₂ * ∑ r ∈ Finset.range (z + 1), C₁ * Z (m + n) * Z r = K * Z (m + n) := by
      simp only [K, S_z, ← Finset.mul_sum]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC₂.le).trans h3.le)
  let a : ℕ → ℝ := fun n ↦ Real.log (C₁ * Z n)
  let b : ℕ → ℝ := fun n ↦ -Real.log (K⁻¹ * Z n)
  have ha : Subadditive a := fun m n ↦ by
    have h1 : C₁ * Z (m + n) ≤ (C₁ * Z m) * (C₁ * Z n) := by
      have := mul_le_mul_of_nonneg_left (hZsub m n) hC₁.le; linarith
    have hlog := Real.log_le_log (mul_pos hC₁ (hZpos (m + n))) h1
    rwa [Real.log_mul (mul_pos hC₁ (hZpos m)).ne' (mul_pos hC₁ (hZpos n)).ne'] at hlog
  have hb : Subadditive b := fun m n ↦ by
    have h1 : (K⁻¹ * Z m) * (K⁻¹ * Z n) ≤ K⁻¹ * Z (m + n) := by
      have hK2 : 0 < K⁻¹ * K⁻¹ := mul_pos (inv_pos.mpr hKpos) (inv_pos.mpr hKpos)
      have := mul_le_mul_of_nonneg_left (hZsup m n) hK2.le
      have hl : K⁻¹ * K⁻¹ * (Z m * Z n) = (K⁻¹ * Z m) * (K⁻¹ * Z n) := by ring
      have hr : K⁻¹ * K⁻¹ * (K * Z (m + n)) = K⁻¹ * Z (m + n) := by field_simp [hKpos.ne']
      linarith
    have hpos_m : 0 < K⁻¹ * Z m := mul_pos (inv_pos.mpr hKpos) (hZpos m)
    have hpos_n : 0 < K⁻¹ * Z n := mul_pos (inv_pos.mpr hKpos) (hZpos n)
    have hlog := Real.log_le_log (mul_pos hpos_m hpos_n) h1
    rw [Real.log_mul hpos_m.ne' hpos_n.ne'] at hlog
    dsimp only [b]; linarith
  have hab_sum : ∀ n, a n + b n = Real.log (C₁ * K) := fun n ↦ by
    dsimp only [a, b]
    rw [Real.log_mul hC₁.ne' (hZpos n).ne',
      Real.log_mul (inv_pos.mpr hKpos).ne' (hZpos n).ne',
      Real.log_inv, Real.log_mul hC₁.ne' hKpos.ne']
    ring
  have bdd_of : ∀ (u v : ℕ → ℝ), Subadditive v → (∀ n, u n + v n = Real.log (C₁ * K)) →
      BddBelow (Set.range fun n : ℕ ↦ u n / n) := by
    intro u v hv huv
    refine ⟨min 0 (min 0 (Real.log (C₁ * K) - v 0) - v 1), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hvn : v n ≤ n * v 1 + v 0 := by simpa using hv.apply_mul_add_le n 1 0
      have hun : Real.log (C₁ * K) - v 0 - n * v 1 ≤ u n := by linarith [huv n]
      have hdiv : (Real.log (C₁ * K) - v 0) / n - v 1 ≤ u n / n := by
        have := div_le_div_of_nonneg_right hun hn0.le
        rwa [sub_div, mul_div_cancel_left₀ _ hn0.ne'] at this
      have hmin : min 0 (Real.log (C₁ * K) - v 0) ≤ (Real.log (C₁ * K) - v 0) / n := by
        by_cases hneg : Real.log (C₁ * K) - v 0 ≤ 0
        · rw [min_eq_right hneg]; exact (le_div_iff₀ hn0).mpr (by nlinarith)
        · push Not at hneg; rw [min_eq_left hneg.le]; exact div_nonneg hneg.le hn0.le
      exact (min_le_right _ _).trans (by linarith)
  have ha_bdd := bdd_of a b hb hab_sum
  have hb_bdd := bdd_of b a ha (fun n ↦ by linarith [hab_sum n])
  have ha_tendsto := ha.tendsto_lim ha_bdd
  have hb_tendsto := hb.tendsto_lim hb_bdd
  have hZ_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Z n)) Filter.atTop (𝓝 ha.lim) := by
    have hsub_t := ha_tendsto.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log C₁))
    rw [sub_zero] at hsub_t
    refine hsub_t.congr fun n ↦ ?_
    dsimp only [a]; rw [Real.log_mul hC₁.ne' (hZpos n).ne', add_div]; ring
  have hP_eq : markovPotentialPressure T φ = ha.lim := by
    rw [markovPotentialPressure_def]; exact hZ_tendsto.limsup_eq
  have hb_lim_eq : hb.lim = -ha.lim := by
    have hsum_zero : Filter.Tendsto (fun n : ℕ ↦ a n / n + b n / n) Filter.atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log (C₁ * K))).congr fun n ↦ by
        rw [← add_div, hab_sum n]
    linarith [tendsto_nhds_unique (ha_tendsto.add hb_tendsto) hsum_zero]
  refine ⟨hP_eq ▸ hZ_tendsto, C₁⁻¹, K, inv_pos.mpr hC₁, hKpos, fun n ↦ ?_⟩
  rw [hP_eq]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    have h0sub : Z 0 ≤ C₁ * Z 0 * Z 0 := by simpa using hZsub 0 0
    have h0sup : Z 0 * Z 0 ≤ K * Z 0 := by simpa using hZsup 0 0
    have hZ0 : 0 < Z 0 := hZpos 0
    exact ⟨(inv_le_iff_one_le_mul₀' hC₁).mpr (by nlinarith), by nlinarith⟩
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlo1 : (n : ℝ) * ha.lim ≤ Real.log (C₁ * Z n) := by
      have := ha.lim_le_div ha_bdd hn; rwa [le_div_iff₀ hn0, mul_comm] at this
    have hhi1 : Real.log (K⁻¹ * Z n) ≤ (n : ℝ) * ha.lim := by
      have := hb_lim_eq ▸ hb.lim_le_div hb_bdd hn
      rw [le_div_iff₀ hn0] at this; dsimp only [b] at this; linarith
    have hexp_lo : Real.exp ((n : ℝ) * ha.lim) ≤ C₁ * Z n := by
      have := Real.exp_le_exp.mpr hlo1; rwa [Real.exp_log (mul_pos hC₁ (hZpos n))] at this
    have hexp_hi : K⁻¹ * Z n ≤ Real.exp ((n : ℝ) * ha.lim) := by
      have := Real.exp_le_exp.mpr hhi1
      rwa [Real.exp_log (mul_pos (inv_pos.mpr hKpos) (hZpos n))] at this
    exact ⟨(inv_mul_le_iff₀ hC₁).mpr hexp_lo, (inv_mul_le_iff₀ hKpos).mp hexp_hi⟩

end Dynamics
