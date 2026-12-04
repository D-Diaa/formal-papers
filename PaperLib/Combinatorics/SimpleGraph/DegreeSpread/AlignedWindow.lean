/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Aligned Degree Windows, Window Weights, and Packed Sequences

Foundational definitions and elementary unfolding, monotonicity, and well-definedness API
(under standard Lean axioms) for degree-spread window analysis on finite integer sequences and
finite simple graphs:

1. **Sequence window counts and $\delta$-sequences**: `SimpleGraph.seqWindowCount`,
   `SimpleGraph.seqSpreadNum`, and `SimpleGraph.IsDeltaSequence`, together with monotonicity,
   cardinality bounds, and minimum-degree sum bounds.
2. **Aligned windows and graph aligned window counts**: `SimpleGraph.alignedWindow`
   ($I_i = [\delta + i(k + 1), \delta + i(k + 1) + k]$) and `SimpleGraph.alignedWindowCount`
   ($W_i(G) = \sum_{j \in I_i} n_j(G)$), with cardinality, pairwise disjointness, covering of
   $[\delta, \infty)$, fiber-count characterization, and graph-isomorphism invariance.
3. **Window weight and slack**: `SimpleGraph.windowWeight` ($u_t(x)$) and
   `SimpleGraph.windowSlack` ($\varepsilon_t(x)$), with evaluation on aligned windows, vanishing
   above $\delta + t(k + 1)$, and $t = 0$ identities.
4. **Linear window lower bound**: `SimpleGraph.windowLowerBound` ($f_t(n, m, \delta, k)$) and
   its reformulation in terms of average degree $d = 2m/n$.
5. **Packed sequences and maximised window bound**: `SimpleGraph.packedSeq` ($P(n, s)$),
   `SimpleGraph.packedSeqSum` ($\Sigma(n, s)$), and `SimpleGraph.maxWindowBound`
   ($s^*(n, m, \delta, k)$), with monotonicity, $\delta$-sequence membership, closed-form sum
   formula, extremal `sInf` bounds, and concrete non-vacuity evaluations.

## Main declarations

- `SimpleGraph.seqWindowCount`, `SimpleGraph.seqWindowCount_def`,
  `SimpleGraph.seqWindowCount_mono`, `SimpleGraph.seqWindowCount_le_card`,
  `SimpleGraph.seqSpreadNum`, `SimpleGraph.seqSpreadNum_def`,
  `SimpleGraph.seqWindowCount_le_seqSpreadNum`, `SimpleGraph.seqSpreadNum_le_iff`,
  `SimpleGraph.seqSpreadNum_mono`, `SimpleGraph.seqSpreadNum_le_card`,
  `SimpleGraph.IsDeltaSequence`, `SimpleGraph.isDeltaSequence_def`,
  `SimpleGraph.isDeltaSequence_iff`, `SimpleGraph.IsDeltaSequence.le_apply`,
  `SimpleGraph.IsDeltaSequence.pos`, `SimpleGraph.IsDeltaSequence.mul_le_sum`.
- `SimpleGraph.alignedWindow`, `SimpleGraph.alignedWindow_def`,
  `SimpleGraph.mem_alignedWindow`, `SimpleGraph.card_alignedWindow`,
  `SimpleGraph.pairwiseDisjoint_alignedWindow`, `SimpleGraph.mem_alignedWindow_div`,
  `SimpleGraph.exists_mem_alignedWindow_of_le`, `SimpleGraph.alignedWindowCount`,
  `SimpleGraph.alignedWindowCount_def`, `SimpleGraph.alignedWindowCount_eq_card_filter`,
  `SimpleGraph.Iso.alignedWindowCount_eq`.
- `SimpleGraph.windowWeight`, `SimpleGraph.windowWeight_def`,
  `SimpleGraph.windowWeight_of_mem_alignedWindow`, `SimpleGraph.windowWeight_eq_zero_of_le`,
  `SimpleGraph.windowWeight_zero_t`, `SimpleGraph.windowSlack`, `SimpleGraph.windowSlack_def`,
  `SimpleGraph.windowSlack_zero_t`.
- `SimpleGraph.windowLowerBound`, `SimpleGraph.windowLowerBound_def`,
  `SimpleGraph.windowLowerBound_eq_of_avg`.
- `SimpleGraph.packedSeq`, `SimpleGraph.packedSeq_def`, `SimpleGraph.packedSeq_apply`,
  `SimpleGraph.monotone_packedSeq`, `SimpleGraph.isDeltaSequence_packedSeq`,
  `SimpleGraph.packedSeqSum`, `SimpleGraph.packedSeqSum_def`,
  `SimpleGraph.packedSeqSum_eq_sum_packedSeq`, `SimpleGraph.packedSeqSum_eq_closed_form`,
  `SimpleGraph.packedSeqSum_self`, `SimpleGraph.packedSeqSum_anti`,
  `SimpleGraph.maxWindowBound`, `SimpleGraph.maxWindowBound_def`,
  `SimpleGraph.self_mem_maxWindowBound_set`, `SimpleGraph.maxWindowBound_set_nonempty`,
  `SimpleGraph.one_le_maxWindowBound`, `SimpleGraph.packedSeqSum_maxWindowBound_le`,
  `SimpleGraph.maxWindowBound_le`, `SimpleGraph.maxWindowBound_le_self`.
-/

public section

namespace SimpleGraph

/-! ### 1. Sequence Window Counts and $\delta$-Sequences -/

section SequenceWindows

/-- Number of indices `i : Fin n` whose entry `d i` lies in the closed integer window
`[p, p + k]`. -/
def seqWindowCount {n : ℕ} (d : Fin n → ℕ) (p k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ p ≤ d i ∧ d i ≤ p + k).card

/-- Definitional unfolding of `SimpleGraph.seqWindowCount`. -/
theorem seqWindowCount_def {n : ℕ} (d : Fin n → ℕ) (p k : ℕ) :
    seqWindowCount d p k =
      (Finset.univ.filter fun i : Fin n ↦ p ≤ d i ∧ d i ≤ p + k).card := by rfl

/-- Monotonicity of `SimpleGraph.seqWindowCount` in the window width `k`. -/
theorem seqWindowCount_mono {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    seqWindowCount d p k₁ ≤ seqWindowCount d p k₂ := by
  rw [seqWindowCount_def, seqWindowCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hi.2.trans (Nat.add_le_add_left h p)⟩

/-- The window count of a length-`n` sequence never exceeds `n`. -/
theorem seqWindowCount_le_card {n : ℕ} (d : Fin n → ℕ) (p k : ℕ) :
    seqWindowCount d p k ≤ n := by
  rw [seqWindowCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Maximum number of entries of `d : Fin n → ℕ` contained in any closed window `[p, p + k]` of
width `k`. -/
def seqSpreadNum {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.range ((Finset.univ.sup d) + 1)).sup fun p ↦ seqWindowCount d p k

/-- Definitional unfolding of `SimpleGraph.seqSpreadNum`. -/
theorem seqSpreadNum_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    seqSpreadNum d k =
      (Finset.range ((Finset.univ.sup d) + 1)).sup fun p ↦ seqWindowCount d p k := by rfl

/-- Every window count `seqWindowCount d p k` is bounded above by `seqSpreadNum d k`. -/
theorem seqWindowCount_le_seqSpreadNum {n : ℕ} (d : Fin n → ℕ) (p k : ℕ) :
    seqWindowCount d p k ≤ seqSpreadNum d k := by
  rw [seqSpreadNum_def]
  by_cases hp : p ≤ Finset.univ.sup d
  · exact Finset.le_sup (f := fun q ↦ seqWindowCount d q k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
  · have hzero : seqWindowCount d p k = 0 := by
      rw [seqWindowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have hle : d i ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ i)
      omega
    rw [hzero]
    exact Nat.zero_le _

/-- Characterization of upper bounds on `SimpleGraph.seqSpreadNum`. -/
theorem seqSpreadNum_le_iff {n : ℕ} (d : Fin n → ℕ) (k m : ℕ) :
    seqSpreadNum d k ≤ m ↔ ∀ p, seqWindowCount d p k ≤ m := by
  refine ⟨fun h p ↦ (seqWindowCount_le_seqSpreadNum d p k).trans h, fun h ↦ ?_⟩
  rw [seqSpreadNum_def]
  exact Finset.sup_le fun p _ ↦ h p

/-- Monotonicity of `SimpleGraph.seqSpreadNum` in the window width `k`. -/
theorem seqSpreadNum_mono {n : ℕ} (d : Fin n → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    seqSpreadNum d k₁ ≤ seqSpreadNum d k₂ :=
  (seqSpreadNum_le_iff d k₁ (seqSpreadNum d k₂)).mpr fun p ↦
    (seqWindowCount_mono d p h).trans (seqWindowCount_le_seqSpreadNum d p k₂)

/-- The spread number `seqSpreadNum d k` of a length-`n` sequence is at most `n`. -/
theorem seqSpreadNum_le_card {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    seqSpreadNum d k ≤ n :=
  (seqSpreadNum_le_iff d k n).mpr fun p ↦ seqWindowCount_le_card d p k

/-- A finite sequence `d : Fin n → ℕ` is a **$\delta$-sequence** if it is nondecreasing,
nonempty (`0 < n`), and starts at `d ⟨0, h⟩ = δ`. -/
def IsDeltaSequence {n : ℕ} (δ : ℕ) (d : Fin n → ℕ) : Prop :=
  Monotone d ∧ ∃ h : 0 < n, d ⟨0, h⟩ = δ

/-- Definitional unfolding of `SimpleGraph.IsDeltaSequence`. -/
theorem isDeltaSequence_def {n : ℕ} (δ : ℕ) (d : Fin n → ℕ) :
    IsDeltaSequence δ d = (Monotone d ∧ ∃ h : 0 < n, d ⟨0, h⟩ = δ) := by rfl

/-- Equivalence characterization of `SimpleGraph.IsDeltaSequence`. -/
@[simp]
theorem isDeltaSequence_iff {n : ℕ} (δ : ℕ) (d : Fin n → ℕ) :
    IsDeltaSequence δ d ↔ Monotone d ∧ ∃ h : 0 < n, d ⟨0, h⟩ = δ := by rfl

/-- Every entry of a $\delta$-sequence is at least `δ`. -/
theorem IsDeltaSequence.le_apply {n δ : ℕ} {d : Fin n → ℕ}
    (hd : IsDeltaSequence δ d) (i : Fin n) : δ ≤ d i := by
  rcases (isDeltaSequence_iff δ d).mp hd with ⟨hmono, hpos, h0⟩
  rw [← h0]
  exact hmono (Nat.zero_le i.val)

/-- A $\delta$-sequence has strictly positive length. -/
theorem IsDeltaSequence.pos {n δ : ℕ} {d : Fin n → ℕ} (hd : IsDeltaSequence δ d) : 0 < n :=
  ((isDeltaSequence_iff δ d).mp hd).2.1

/-- The sum of a length-`n` $\delta$-sequence is at least `n * δ`. -/
theorem IsDeltaSequence.mul_le_sum {n δ : ℕ} {d : Fin n → ℕ}
    (hd : IsDeltaSequence δ d) : n * δ ≤ ∑ i : Fin n, d i := by
  calc
    n * δ = ∑ _i : Fin n, δ := by simp
    _ ≤ ∑ i : Fin n, d i := Finset.sum_le_sum fun i _ ↦ hd.le_apply i

end SequenceWindows

/-! ### 2. Aligned Windows and Graph Aligned Window Counts -/

section AlignedWindows

/-- The `i`-th **aligned window** of width `k` starting at `δ`:
`I_i = [δ + i * (k + 1), δ + i * (k + 1) + k]`. -/
def alignedWindow (δ k i : ℕ) : Finset ℕ :=
  Finset.Icc (δ + i * (k + 1)) (δ + i * (k + 1) + k)

/-- Definitional unfolding of `SimpleGraph.alignedWindow`. -/
theorem alignedWindow_def (δ k i : ℕ) :
    alignedWindow δ k i = Finset.Icc (δ + i * (k + 1)) (δ + i * (k + 1) + k) := by rfl

/-- Membership characterization for `SimpleGraph.alignedWindow`. -/
@[simp]
theorem mem_alignedWindow {δ k i x : ℕ} :
    x ∈ alignedWindow δ k i ↔ δ + i * (k + 1) ≤ x ∧ x ≤ δ + i * (k + 1) + k := by
  rw [alignedWindow_def, Finset.mem_Icc]

/-- Every aligned window `alignedWindow δ k i` has cardinality `k + 1`. -/
theorem card_alignedWindow (δ k i : ℕ) : (alignedWindow δ k i).card = k + 1 := by
  rw [alignedWindow_def, Nat.card_Icc]
  omega

/-- Distinct aligned windows with the same base `δ` and width `k` are disjoint. -/
theorem pairwiseDisjoint_alignedWindow (δ k : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (alignedWindow δ k i) (alignedWindow δ k j) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  rw [mem_alignedWindow] at hxi hxj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hmul : (i + 1) * (k + 1) ≤ j * (k + 1) := Nat.mul_le_mul_right (k + 1) hlt
    have : i * (k + 1) + (k + 1) ≤ j * (k + 1) := by rwa [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul : (j + 1) * (k + 1) ≤ i * (k + 1) := Nat.mul_le_mul_right (k + 1) hgt
    have : j * (k + 1) + (k + 1) ≤ i * (k + 1) := by rwa [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Any `x ≥ δ` belongs to the aligned window with index `(x - δ) / (k + 1)`. -/
theorem mem_alignedWindow_div {δ k x : ℕ} (hx : δ ≤ x) :
    x ∈ alignedWindow δ k ((x - δ) / (k + 1)) := by
  rw [mem_alignedWindow]
  have hdiv : (x - δ) / (k + 1) * (k + 1) + (x - δ) % (k + 1) = x - δ := by
    rw [mul_comm]
    exact Nat.div_add_mod (x - δ) (k + 1)
  have hmod : (x - δ) % (k + 1) < k + 1 := Nat.mod_lt (x - δ) (Nat.succ_pos k)
  omega

/-- Every integer `x ≥ δ` belongs to some aligned window `alignedWindow δ k i`. -/
theorem exists_mem_alignedWindow_of_le {δ k x : ℕ} (hx : δ ≤ x) :
    ∃ i, x ∈ alignedWindow δ k i :=
  ⟨(x - δ) / (k + 1), mem_alignedWindow_div hx⟩

/-- The `i`-th **aligned window count** of a finite simple graph `G`:
`W_i(G) = ∑ j ∈ alignedWindow G.minDegree k i, G.degreeCount j`. -/
def alignedWindowCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k i : ℕ) : ℕ :=
  ∑ j ∈ alignedWindow G.minDegree k i, G.degreeCount j

/-- Definitional unfolding of `SimpleGraph.alignedWindowCount`. -/
theorem alignedWindowCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k i : ℕ) :
    G.alignedWindowCount k i = ∑ j ∈ alignedWindow G.minDegree k i, G.degreeCount j := by rfl

/-- `G.alignedWindowCount k i` equals the number of vertices whose degree lies in the `i`-th
aligned window starting at `G.minDegree`. -/
theorem alignedWindowCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k i : ℕ) :
    G.alignedWindowCount k i =
      (Finset.univ.filter fun v ↦ G.degree v ∈ alignedWindow G.minDegree k i).card := by
  rw [alignedWindowCount_def]
  simp_rw [G.degreeCount_def]
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (alignedWindow G.minDegree k i) (fun v ↦ G.degree v)

/-- Graph isomorphisms preserve `SimpleGraph.alignedWindowCount`. -/
theorem Iso.alignedWindowCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (k i : ℕ) :
    G₁.alignedWindowCount k i = G₂.alignedWindowCount k i := by
  rw [alignedWindowCount_def, alignedWindowCount_def, e.minDegree_eq]
  exact Finset.sum_congr rfl fun j _ ↦ e.degreeCount_eq j

end AlignedWindows

/-! ### 3. Window Weight and Window Slack -/

section WindowWeightSlack

/-- The **window weight** $u_t(x)$ equals $t - i$ when $x$ lies in the $i$-th aligned window
$I_i$ for some $i < t$, and $0$ otherwise. -/
def windowWeight (δ k t x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, if x ∈ alignedWindow δ k i then t - i else 0

/-- Definitional unfolding of `SimpleGraph.windowWeight`. -/
theorem windowWeight_def (δ k t x : ℕ) :
    windowWeight δ k t x =
      ∑ i ∈ Finset.range t, if x ∈ alignedWindow δ k i then t - i else 0 := by rfl

/-- If `i < t` and `x ∈ alignedWindow δ k i`, then `windowWeight δ k t x = t - i`. -/
theorem windowWeight_of_mem_alignedWindow {δ k t i x : ℕ} (hi : i < t)
    (hx : x ∈ alignedWindow δ k i) : windowWeight δ k t x = t - i := by
  rw [windowWeight_def, Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hji
    have hdisj := pairwiseDisjoint_alignedWindow δ k hji.symm
    have hnot : x ∉ alignedWindow δ k j := Finset.disjoint_left.mp hdisj hx
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

/-- For `x ≥ δ + t * (k + 1)`, the window weight `windowWeight δ k t x` vanishes. -/
theorem windowWeight_eq_zero_of_le {δ k t x : ℕ} (hx : δ + t * (k + 1) ≤ x) :
    windowWeight δ k t x = 0 := by
  rw [windowWeight_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hit : i < t := Finset.mem_range.mp hi
  have hnot : x ∉ alignedWindow δ k i := by
    rw [mem_alignedWindow]
    intro hmem
    have hmul : (i + 1) * (k + 1) ≤ t * (k + 1) := Nat.mul_le_mul_right (k + 1) hit
    have : i * (k + 1) + (k + 1) ≤ t * (k + 1) := by rwa [Nat.add_mul, Nat.one_mul] at hmul
    omega
  simp [hnot]

/-- At `t = 0`, the window weight vanishes identically. -/
@[simp]
theorem windowWeight_zero_t (δ k x : ℕ) : windowWeight δ k 0 x = 0 := by
  simp [windowWeight_def]

/-- The **window slack**
$\varepsilon_t(x) = (k + 1) u_t(x) - (\delta + t(k + 1) - x) \in \mathbb{Z}$. -/
def windowSlack (δ k t x : ℕ) : ℤ :=
  ((k + 1 : ℕ) : ℤ) * (windowWeight δ k t x : ℤ) - ((δ + t * (k + 1) : ℕ) - (x : ℤ))

/-- Definitional unfolding of `SimpleGraph.windowSlack`. -/
theorem windowSlack_def (δ k t x : ℕ) :
    windowSlack δ k t x =
      ((k + 1 : ℕ) : ℤ) * (windowWeight δ k t x : ℤ) -
        ((δ + t * (k + 1) : ℕ) - (x : ℤ)) := by rfl

/-- At `t = 0`, the window slack simplifies to `(x : ℤ) - (δ : ℤ)`. -/
@[simp]
theorem windowSlack_zero_t (δ k x : ℕ) : windowSlack δ k 0 x = (x : ℤ) - (δ : ℤ) := by
  simp [windowSlack_def]

end WindowWeightSlack

/-! ### 4. Linear Window Lower Bound -/

section WindowLowerBound

/-- The linear window lower bound function
$f_t(n, m, \delta, k) = \frac{2(n(\delta + t(k + 1)) - 2m)}{(k + 1)t(t + 1)}$. -/
noncomputable def windowLowerBound (n m δ k t : ℕ) : ℝ :=
  (2 * ((n : ℝ) * ((δ : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) - 2 * (m : ℝ))) /
    (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1))

/-- Definitional unfolding of `SimpleGraph.windowLowerBound`. -/
theorem windowLowerBound_def (n m δ k t : ℕ) :
    windowLowerBound n m δ k t =
      (2 * ((n : ℝ) * ((δ : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) - 2 * (m : ℝ))) /
        (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) := by rfl

/-- Reformulation of `SimpleGraph.windowLowerBound` in terms of average degree `d = 2m / n` and
normalized excess `x = (d - δ) / (k + 1)`. -/
theorem windowLowerBound_eq_of_avg {n m δ k t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k t =
      2 * (n : ℝ) * ((t : ℝ) - x) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  rw [windowLowerBound_def, hx, hd]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn', ht', ht1, hk1]
  ring

end WindowLowerBound

/-! ### 5. Packed Sequences and Maximised Window Bound -/

section PackedSequences

/-- The **packed sequence** $P(n, s)$ with step $k + 1$ and base $\delta$:
entry `i : Fin n` has value `δ + (i.val / s) * (k + 1)`. -/
def packedSeq (n δ k s : ℕ) (i : Fin n) : ℕ :=
  δ + (i.val / s) * (k + 1)

/-- Definitional unfolding of `SimpleGraph.packedSeq`. -/
theorem packedSeq_def (n δ k s : ℕ) :
    packedSeq n δ k s = fun i : Fin n ↦ δ + (i.val / s) * (k + 1) := by rfl

/-- Pointwise evaluation of `SimpleGraph.packedSeq`. -/
@[simp]
theorem packedSeq_apply (n δ k s : ℕ) (i : Fin n) :
    packedSeq n δ k s i = δ + (i.val / s) * (k + 1) := by rfl

/-- Every packed sequence `packedSeq n δ k s` is monotone nondecreasing. -/
theorem monotone_packedSeq (n δ k s : ℕ) : Monotone (packedSeq n δ k s) := by
  intro i j hij
  simp only [packedSeq_apply]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (k + 1) (Nat.div_le_div_right hij)) δ

/-- For `0 < n` and `0 < s`, `packedSeq n δ k s` is a $\delta$-sequence. -/
theorem isDeltaSequence_packedSeq {n δ k s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    IsDeltaSequence δ (packedSeq n δ k s) := by
  refine (isDeltaSequence_iff δ (packedSeq n δ k s)).mpr ⟨monotone_packedSeq n δ k s, hn, ?_⟩
  simp [Nat.div_eq_of_lt hs]

/-- The **packed sequence sum**
$\Sigma(n, s) = n\delta + (k + 1)\sum_{i=0}^{n-1} \lfloor i/s \rfloor$. -/
def packedSeqSum (n δ k s : ℕ) : ℕ :=
  n * δ + (k + 1) * ∑ i ∈ Finset.range n, (i / s)

/-- Definitional unfolding of `SimpleGraph.packedSeqSum`. -/
theorem packedSeqSum_def (n δ k s : ℕ) :
    packedSeqSum n δ k s = n * δ + (k + 1) * ∑ i ∈ Finset.range n, (i / s) := by rfl

/-- `packedSeqSum n δ k s` equals the sum of the entries of `packedSeq n δ k s`. -/
theorem packedSeqSum_eq_sum_packedSeq (n δ k s : ℕ) :
    packedSeqSum n δ k s = ∑ i : Fin n, packedSeq n δ k s i := by
  rw [packedSeqSum_def]
  simp only [packedSeq_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [← Finset.sum_mul, mul_comm (k + 1), Fin.sum_univ_eq_sum_range (fun i ↦ i / s) n]

private lemma sum_range_mul_div (s : ℕ) (hs : 0 < s) (t : ℕ) :
    ∑ i ∈ Finset.range (s * t), (i / s) = s * ∑ q ∈ Finset.range t, q := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_add]
    congr 1
    calc
      ∑ r ∈ Finset.range s, (s * t + r) / s = ∑ _r ∈ Finset.range s, t := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (Finset.mem_range.mp hr), Nat.add_zero]
      _ = s * t := by simp

/-- Closed form of `SimpleGraph.packedSeqSum` for `1 ≤ s`, writing `t = n / s` and `b = n % s`. -/
theorem packedSeqSum_eq_closed_form {n δ k s : ℕ} (hs : 1 ≤ s) :
    packedSeqSum n δ k s =
      n * δ + (k + 1) * (s * ((n / s) * (n / s - 1) / 2) + (n % s) * (n / s)) := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by omega)
  rw [packedSeqSum_def]
  congr 2
  conv_lhs => rw [← Nat.div_add_mod n s]
  rw [Finset.sum_range_add, sum_range_mul_div s hs0 (n / s), Finset.sum_range_id]
  congr 1
  calc
    ∑ r ∈ Finset.range (n % s), (s * (n / s) + r) / s =
        ∑ _r ∈ Finset.range (n % s), (n / s) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < s := (Finset.mem_range.mp hr).trans (Nat.mod_lt n hs0)
      rw [Nat.mul_add_div hs0, Nat.div_eq_of_lt hr', Nat.add_zero]
    _ = (n % s) * (n / s) := by simp

/-- At `s = n` (with `1 ≤ n`), every quotient `i / n` vanishes and
`packedSeqSum n δ k n = n * δ`. -/
theorem packedSeqSum_self {n δ k : ℕ} (hn : 1 ≤ n) :
    packedSeqSum n δ k n = n * δ := by
  rw [packedSeqSum_eq_closed_form hn, Nat.div_self hn, Nat.mod_self]
  simp

/-- `SimpleGraph.packedSeqSum` is antitone in the positive block size `s`. -/
theorem packedSeqSum_anti {n δ k s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    packedSeqSum n δ k s₂ ≤ packedSeqSum n δ k s₁ := by
  rw [packedSeqSum_def, packedSeqSum_def]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left (k + 1) ?_) (n * δ)
  exact Finset.sum_le_sum fun i _ ↦ Nat.div_le_div_left hle (Nat.pos_of_ne_zero (by omega))

/-- The **maximised window bound** $s^*(n, m, \delta, k)$: the smallest positive integer $s \ge 1$
whose packed sequence sum satisfies $\Sigma(n, s) \le 2m$. -/
noncomputable def maxWindowBound (n m δ k : ℕ) : ℕ :=
  sInf {s : ℕ | 1 ≤ s ∧ packedSeqSum n δ k s ≤ 2 * m}

/-- Definitional unfolding of `SimpleGraph.maxWindowBound`. -/
theorem maxWindowBound_def (n m δ k : ℕ) :
    maxWindowBound n m δ k = sInf {s : ℕ | 1 ≤ s ∧ packedSeqSum n δ k s ≤ 2 * m} := by rfl

/-- When `1 ≤ n` and `n * δ ≤ 2 * m`, `n` belongs to the defining set of `maxWindowBound`. -/
theorem self_mem_maxWindowBound_set {n m δ k : ℕ} (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    n ∈ {s : ℕ | 1 ≤ s ∧ packedSeqSum n δ k s ≤ 2 * m} :=
  ⟨hn, by rw [packedSeqSum_self hn]; exact hm⟩

/-- Nonemptiness of the defining set of `SimpleGraph.maxWindowBound` when `1 ≤ n` and
`n * δ ≤ 2 * m`. -/
theorem maxWindowBound_set_nonempty {n m δ k : ℕ} (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    ({s : ℕ | 1 ≤ s ∧ packedSeqSum n δ k s ≤ 2 * m}).Nonempty :=
  ⟨n, self_mem_maxWindowBound_set hn hm⟩

/-- When `1 ≤ n` and `n * δ ≤ 2 * m`, the maximised window bound satisfies `1 ≤ s*`. -/
theorem one_le_maxWindowBound {n m δ k : ℕ} (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    1 ≤ maxWindowBound n m δ k := by
  rw [maxWindowBound_def]
  exact (Nat.sInf_mem (maxWindowBound_set_nonempty hn hm)).1

/-- When `1 ≤ n` and `n * δ ≤ 2 * m`, the packed sequence sum at `maxWindowBound` is at most
`2 * m`. -/
theorem packedSeqSum_maxWindowBound_le {n m δ k : ℕ} (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    packedSeqSum n δ k (maxWindowBound n m δ k) ≤ 2 * m := by
  rw [maxWindowBound_def]
  exact (Nat.sInf_mem (maxWindowBound_set_nonempty hn hm)).2

/-- Any feasible positive `s` with `packedSeqSum n δ k s ≤ 2 * m` is an upper bound on
`maxWindowBound n m δ k`. -/
theorem maxWindowBound_le {n m δ k s : ℕ} (hs : 1 ≤ s) (hsum : packedSeqSum n δ k s ≤ 2 * m) :
    maxWindowBound n m δ k ≤ s := by
  rw [maxWindowBound_def]
  exact Nat.sInf_le ⟨hs, hsum⟩

/-- When `1 ≤ n` and `n * δ ≤ 2 * m`, `maxWindowBound n m δ k ≤ n`. -/
theorem maxWindowBound_le_self {n m δ k : ℕ} (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    maxWindowBound n m δ k ≤ n :=
  maxWindowBound_le hn (by rw [packedSeqSum_self hn]; exact hm)

/-! ### 6. Concrete Non-Vacuity Evaluations -/

/-- Concrete evaluation of `SimpleGraph.packedSeqSum`: `Σ(24, 4) = 132` for `δ = 3, k = 0`. -/
theorem packedSeqSum_24_3_0_4 : packedSeqSum 24 3 0 4 = 132 := by
  rw [packedSeqSum_eq_closed_form (by decide)]

/-- Concrete evaluation of `SimpleGraph.windowWeight`: `u_2(3) = 2` for `δ = 3, k = 2`. -/
theorem windowWeight_3_2_2_3 : windowWeight 3 2 2 3 = 2 := by
  refine windowWeight_of_mem_alignedWindow (i := 0) (by decide) ?_
  rw [mem_alignedWindow]
  omega

/-- Concrete evaluation of `SimpleGraph.windowSlack`: `ε_2(4) = 1` for `δ = 3, k = 2`. -/
theorem windowSlack_3_2_2_4 : windowSlack 3 2 2 4 = 1 := by
  rw [windowSlack_def]
  have hw : windowWeight 3 2 2 4 = 2 := by
    refine windowWeight_of_mem_alignedWindow (i := 0) (by decide) ?_
    rw [mem_alignedWindow]
    omega
  rw [hw]
  norm_num

/-- Concrete evaluation of `SimpleGraph.windowSlack`: `ε_2(9) = 0` for `δ = 3, k = 2`. -/
theorem windowSlack_3_2_2_9 : windowSlack 3 2 2 9 = 0 := by
  rw [windowSlack_def, windowWeight_eq_zero_of_le (by decide)]
  norm_num

end PackedSequences

end SimpleGraph
