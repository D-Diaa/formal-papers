/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.OptimalThresholding.Thresholding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Filter.Extr

/-!
# Linear Minimization over the Hypersimplex

Deterministic linear minimization over the $(k, \iota)$-hypersimplex
$\Delta_k^\iota = \{w \in [0, 1]^\iota : \sum_{i \in \iota} w_i = k\}$ by selecting the $k$
smallest-cost coordinates via a tie-broken ascending rank, proved under standard Lean axioms:

1. **Tie-broken ascending coordinate rank on `Fin d`**: `PaperLib.Optimization.smallestEntryRankFin`
   counts the coordinates strictly preceding index $j$ in the strict total order
   $(z_i, i) <_{\mathrm{lex}} (z_j, j)$, together with its strict upper bound `< d`, injectivity,
   bijectivity onto `Fin d`, full range `Finset.range d`, and value monotonicity
   (`PaperLib.Optimization.le_of_smallestEntryRankFin_lt`).
2. **Smallest-$k$ coordinate support**: `PaperLib.Optimization.smallestEntrySupport` transports
   `PaperLib.Optimization.smallestEntryRankFin` along `Fintype.equivFin ι` on arbitrary finite index
   types `{ι : Type*} [Fintype ι]`, with exact cardinality $\min(k, |\iota|)$, cardinality bounds,
   and coordinatewise dominance (`PaperLib.Optimization.le_of_mem_smallestEntrySupport`).
3. **Binary indicator and linear optimality over the hypersimplex**:
   `PaperLib.Optimization.smallestEntryIndicator` belongs to
   `PaperLib.Optimization.binarySelectionSet ι k` and `PaperLib.Optimization.hypersimplex ι k`
   whenever $k \le |\iota|$, and minimizes `dotProduct c` over
   `PaperLib.Optimization.hypersimplex ι k`
   (`PaperLib.Optimization.dotProduct_smallestEntryIndicator_le`,
   `PaperLib.Optimization.isMinOn_smallestEntryIndicator`).

## Main definitions

- `PaperLib.Optimization.smallestEntryRankFin`: tie-broken ascending rank of coordinates on `Fin d`.
- `PaperLib.Optimization.smallestEntrySupport`: support of the $\min(k, |\iota|)$ smallest
  coordinates on a finite index type.
- `PaperLib.Optimization.smallestEntryIndicator`: binary indicator vector of the smallest-$k$
  coordinate support.

## Main results

- `PaperLib.Optimization.smallestEntryRankFin_lt`,
  `PaperLib.Optimization.smallestEntryRankFin_injective`,
  `PaperLib.Optimization.smallestEntryRankFin_bijective`,
  `PaperLib.Optimization.image_smallestEntryRankFin_univ`,
  `PaperLib.Optimization.le_of_smallestEntryRankFin_lt`: bijectivity and order monotonicity of
  ascending ranks.
- `PaperLib.Optimization.card_smallestEntrySupport`,
  `PaperLib.Optimization.card_smallestEntrySupport_le`,
  `PaperLib.Optimization.card_smallestEntrySupport_of_le`,
  `PaperLib.Optimization.le_of_mem_smallestEntrySupport`: cardinality and coordinatewise dominance
  of the smallest-$k$ support.
- `PaperLib.Optimization.smallestEntryIndicator_mem_binarySelectionSet`,
  `PaperLib.Optimization.smallestEntryIndicator_mem_hypersimplex`,
  `PaperLib.Optimization.dotProduct_smallestEntryIndicator_le`,
  `PaperLib.Optimization.isMinOn_smallestEntryIndicator`: feasibility and global linear optimality
  over the hypersimplex.

## References

- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics, Springer, 2012, doi:10.1007/978-3-642-24488-9.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  doi:10.1007/978-0-8176-4948-7.
- Y.-B. Zhao and Z.-Q. Luo, *Analysis of optimal thresholding algorithms for compressed sensing*,
  Signal Processing 187 (2021), 108148, doi:10.1016/j.sigpro.2021.108148.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Tie-broken ascending coordinate rank on `Fin d` -/

section SmallestEntryRankFin

private def smallestEntryBeats {d : ℕ} (z : Fin d → ℝ) (i j : Fin d) : Prop :=
  z i < z j ∨ (z i = z j ∧ i < j)

private lemma smallestEntryBeats_irrefl {d : ℕ} (z : Fin d → ℝ) (i : Fin d) :
    ¬ smallestEntryBeats z i i := by
  rintro (hlt | ⟨_, hlt⟩)
  · exact lt_irrefl (z i) hlt
  · exact lt_irrefl i hlt

private lemma smallestEntryBeats_trans {d : ℕ} (z : Fin d → ℝ) {i j k : Fin d}
    (hij : smallestEntryBeats z i j) (hjk : smallestEntryBeats z j k) :
    smallestEntryBeats z i k := by
  rcases hij with hij | ⟨hij_eq, hij_lt⟩ <;> rcases hjk with hjk | ⟨hjk_eq, hjk_lt⟩
  · exact Or.inl (hij.trans hjk)
  · exact Or.inl (hjk_eq ▸ hij)
  · exact Or.inl (hij_eq ▸ hjk)
  · exact Or.inr ⟨hij_eq.trans hjk_eq, hij_lt.trans hjk_lt⟩

private lemma smallestEntryBeats_trichotomy {d : ℕ} (z : Fin d → ℝ) (i j : Fin d) :
    smallestEntryBeats z i j ∨ i = j ∨ smallestEntryBeats z j i := by
  rcases lt_trichotomy (z i) (z j) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inr ⟨heq, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hji⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Tie-broken ascending rank of coordinate `j : Fin d` in `z : Fin d → ℝ`, counting the
number of coordinates `i : Fin d` with `z i < z j` or `z i = z j` and `i < j`. -/
@[expose] noncomputable def smallestEntryRankFin {d : ℕ} (z : Fin d → ℝ) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ z i < z j ∨ (z i = z j ∧ i < j)).card

/-- Definitional unfolding of `PaperLib.Optimization.smallestEntryRankFin`. -/
lemma smallestEntryRankFin_def {d : ℕ} (z : Fin d → ℝ) (j : Fin d) :
    smallestEntryRankFin z j =
      (Finset.univ.filter fun i : Fin d ↦ z i < z j ∨ (z i = z j ∧ i < j)).card :=
  rfl

private lemma smallestEntryRankFin_lt_of_beats {d : ℕ} (z : Fin d → ℝ) {i j : Fin d}
    (hij : smallestEntryBeats z i j) :
    smallestEntryRankFin z i < smallestEntryRankFin z j := by
  rw [smallestEntryRankFin_def, smallestEntryRankFin_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, smallestEntryBeats_trans z hx.2 hij⟩
  · have hi : i ∈ Finset.univ.filter fun x : Fin d ↦ z x < z j ∨ (z x = z j ∧ x < j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
    rw [← heq, Finset.mem_filter] at hi
    exact smallestEntryBeats_irrefl z i hi.2

/-- Every coordinate rank `PaperLib.Optimization.smallestEntryRankFin z j` is strictly less than
`d`. -/
theorem smallestEntryRankFin_lt {d : ℕ} (z : Fin d → ℝ) (j : Fin d) :
    smallestEntryRankFin z j < d := by
  rw [smallestEntryRankFin_def]
  have hss : (Finset.univ.filter fun i : Fin d ↦ z i < z j ∨ (z i = z j ∧ i < j)) ⊂
      (Finset.univ : Finset (Fin d)) := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, lt_irrefl, and_false, or_self,
      not_false_eq_true]
  exact (Finset.card_lt_card hss).trans_eq (Finset.card_fin d)

/-- `PaperLib.Optimization.smallestEntryRankFin z` assigns distinct ranks to distinct
coordinates. -/
theorem smallestEntryRankFin_injective {d : ℕ} (z : Fin d → ℝ) :
    Function.Injective (smallestEntryRankFin z) := by
  intro i j hij
  rcases smallestEntryBeats_trichotomy z i j with h | rfl | h
  · exact absurd hij (smallestEntryRankFin_lt_of_beats z h).ne
  · rfl
  · exact absurd hij.symm (smallestEntryRankFin_lt_of_beats z h).ne

/-- Viewed as a map `Fin d → Fin d`, `PaperLib.Optimization.smallestEntryRankFin z` is
bijective. -/
theorem smallestEntryRankFin_bijective {d : ℕ} (z : Fin d → ℝ) :
    Function.Bijective
      (fun j : Fin d ↦ (⟨smallestEntryRankFin z j, smallestEntryRankFin_lt z j⟩ : Fin d)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun i j h ↦ smallestEntryRankFin_injective z (congr_arg Fin.val h), rfl⟩

private lemma exists_smallestEntryRankFin_eq {d : ℕ} (z : Fin d → ℝ) {r : ℕ} (hr : r < d) :
    ∃ j : Fin d, smallestEntryRankFin z j = r := by
  obtain ⟨j, hj⟩ := (smallestEntryRankFin_bijective z).2 ⟨r, hr⟩
  exact ⟨j, congr_arg Fin.val hj⟩

/-- The image of `Finset.univ` under `PaperLib.Optimization.smallestEntryRankFin z` is
`Finset.range d`. -/
theorem image_smallestEntryRankFin_univ {d : ℕ} (z : Fin d → ℝ) :
    Finset.univ.image (smallestEntryRankFin z) = Finset.range d := by
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ smallestEntryRankFin_lt z j,
    fun hr ↦ exists_smallestEntryRankFin_eq z hr⟩

/-- Smaller ascending rank implies smaller or equal coordinate value: if
`smallestEntryRankFin z i < smallestEntryRankFin z j`, then `z i ≤ z j`. -/
theorem le_of_smallestEntryRankFin_lt {d : ℕ} (z : Fin d → ℝ) {i j : Fin d}
    (h : smallestEntryRankFin z i < smallestEntryRankFin z j) :
    z i ≤ z j := by
  by_contra! hlt
  exact lt_asymm h (smallestEntryRankFin_lt_of_beats z (Or.inl hlt))

end SmallestEntryRankFin

/-! ### 2. Smallest-k coordinate support on arbitrary finite index types -/

section SmallestEntrySupport

/-- Support of the `min k (Fintype.card ι)` smallest coordinates of `z : ι → ℝ`, with
deterministic tie-breaking via `Fintype.equivFin ι`. -/
@[expose] noncomputable def smallestEntrySupport {ι : Type*} [Fintype ι] (k : ℕ) (z : ι → ℝ) :
    Finset ι :=
  let e := Fintype.equivFin ι
  Finset.univ.filter fun i : ι ↦ smallestEntryRankFin (z ∘ e.symm) (e i) < k

/-- Definitional unfolding of `PaperLib.Optimization.smallestEntrySupport`. -/
lemma smallestEntrySupport_def {ι : Type*} [Fintype ι] (k : ℕ) (z : ι → ℝ) :
    smallestEntrySupport k z =
      let e := Fintype.equivFin ι
      Finset.univ.filter fun i : ι ↦ smallestEntryRankFin (z ∘ e.symm) (e i) < k :=
  rfl

/-- The cardinality of `PaperLib.Optimization.smallestEntrySupport k z` equals
`min k (Fintype.card ι)`. -/
theorem card_smallestEntrySupport {ι : Type*} [Fintype ι] (k : ℕ) (z : ι → ℝ) :
    (smallestEntrySupport k z).card = min k (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  let zFin : Fin (Fintype.card ι) → ℝ := z ∘ e.symm
  let SFin : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun r : Fin (Fintype.card ι) ↦ smallestEntryRankFin zFin r < k
  have hmap : smallestEntrySupport k z = SFin.map e.symm.toEmbedding := by
    ext i
    simp [smallestEntrySupport_def, SFin, zFin, e]
  have himg : SFin.image (smallestEntryRankFin zFin) = Finset.range (min k (Fintype.card ι)) := by
    ext r
    simp only [SFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, smallestEntryRankFin_lt zFin j⟩
    · rintro ⟨hrk, hrd⟩
      obtain ⟨j, rfl⟩ := exists_smallestEntryRankFin_eq zFin hrd
      exact ⟨j, hrk, rfl⟩
  rw [hmap, Finset.card_map,
    ← Finset.card_image_of_injective SFin (smallestEntryRankFin_injective zFin),
    himg, Finset.card_range]

/-- The cardinality of `PaperLib.Optimization.smallestEntrySupport k z` is at most `k`. -/
theorem card_smallestEntrySupport_le {ι : Type*} [Fintype ι] (k : ℕ) (z : ι → ℝ) :
    (smallestEntrySupport k z).card ≤ k := by
  rw [card_smallestEntrySupport]
  exact min_le_left k (Fintype.card ι)

/-- When `k ≤ Fintype.card ι`, `PaperLib.Optimization.smallestEntrySupport k z` has cardinality
`k`. -/
theorem card_smallestEntrySupport_of_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) (z : ι → ℝ) :
    (smallestEntrySupport k z).card = k := by
  rw [card_smallestEntrySupport, Nat.min_eq_left hk]

/-- Every coordinate in `PaperLib.Optimization.smallestEntrySupport k z` is at most every coordinate
outside it: if `i ∈ smallestEntrySupport k z` and `j ∉ smallestEntrySupport k z`, then
`z i ≤ z j`. -/
theorem le_of_mem_smallestEntrySupport {ι : Type*} [Fintype ι] {k : ℕ} {z : ι → ℝ} {i j : ι}
    (hi : i ∈ smallestEntrySupport k z) (hj : j ∉ smallestEntrySupport k z) :
    z i ≤ z j := by
  simp only [smallestEntrySupport_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  push Not at hj
  have hle := le_of_smallestEntryRankFin_lt (z ∘ (Fintype.equivFin ι).symm) (lt_of_lt_of_le hi hj)
  simpa using hle

end SmallestEntrySupport

/-! ### 3. Binary indicator and linear minimization over the hypersimplex -/

section SmallestEntryIndicatorAndLinearMin

/-- Binary indicator vector of `PaperLib.Optimization.smallestEntrySupport k z`, taking value `1` on
the `min k (Fintype.card ι)` smallest coordinates of `z` and `0` elsewhere. -/
@[expose] noncomputable def smallestEntryIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ smallestEntrySupport k z then 1 else 0

/-- Definitional unfolding of `PaperLib.Optimization.smallestEntryIndicator`. -/
lemma smallestEntryIndicator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (z : ι → ℝ) :
    smallestEntryIndicator k z = fun i ↦ if i ∈ smallestEntrySupport k z then 1 else 0 :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.smallestEntryIndicator`. -/
@[simp]
lemma smallestEntryIndicator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (z : ι → ℝ) (i : ι) :
    smallestEntryIndicator k z i = if i ∈ smallestEntrySupport k z then 1 else 0 :=
  rfl

/-- When `k ≤ Fintype.card ι`, `PaperLib.Optimization.smallestEntryIndicator k z` belongs to
`PaperLib.Optimization.binarySelectionSet ι k`. -/
theorem smallestEntryIndicator_mem_binarySelectionSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (z : ι → ℝ) :
    smallestEntryIndicator k z ∈ binarySelectionSet ι k := by
  rw [mem_binarySelectionSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ smallestEntrySupport k z <;> simp [hi]
  · simp [Finset.sum_ite_mem, card_smallestEntrySupport_of_le hk z]

/-- When `k ≤ Fintype.card ι`, `PaperLib.Optimization.smallestEntryIndicator k z` belongs to
`PaperLib.Optimization.hypersimplex ι k`. -/
theorem smallestEntryIndicator_mem_hypersimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (z : ι → ℝ) :
    smallestEntryIndicator k z ∈ hypersimplex ι k :=
  binarySelectionSet_subset_hypersimplex ι k (smallestEntryIndicator_mem_binarySelectionSet hk z)

/-- Linear minimization over `PaperLib.Optimization.hypersimplex ι k`: when `k ≤ Fintype.card ι`,
the binary indicator `PaperLib.Optimization.smallestEntryIndicator k c` minimizes `dotProduct c`
over `PaperLib.Optimization.hypersimplex ι k`. -/
theorem dotProduct_smallestEntryIndicator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (c : ι → ℝ) {w : ι → ℝ} (hw : w ∈ hypersimplex ι k) :
    dotProduct c (smallestEntryIndicator k c) ≤ dotProduct c w := by
  have ⟨hw_bounds, hw_sum⟩ := mem_hypersimplex_iff.mp hw
  set S : Finset ι := smallestEntrySupport k c
  have hScard : (S.card : ℝ) = (k : ℝ) := by
    exact_mod_cast card_smallestEntrySupport_of_le hk c
  have hdot_ind : dotProduct c (smallestEntryIndicator k c) = ∑ i ∈ S, c i := by
    rw [dotProduct]
    simp only [smallestEntryIndicator_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
    rfl
  have hdot_w : dotProduct c w = (∑ i ∈ S, c i * w i) + ∑ j ∈ Sᶜ, c j * w j :=
    (Finset.sum_add_sum_compl S fun i ↦ c i * w i).symm
  have hsub_S : (∑ i ∈ S, c i * w i) - ∑ i ∈ S, c i = - ∑ i ∈ S, c i * (1 - w i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_eq : dotProduct c w - dotProduct c (smallestEntryIndicator k c) =
      (∑ j ∈ Sᶜ, c j * w j) - ∑ i ∈ S, c i * (1 - w i) := by
    linarith
  have hsum_w : (∑ i ∈ S, w i) + ∑ j ∈ Sᶜ, w j = (k : ℝ) := by
    rw [Finset.sum_add_sum_compl, hw_sum]
  have hsum_one : ∑ i ∈ S, (1 - w i) = (k : ℝ) - ∑ i ∈ S, w i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
  have hmass : ∑ i ∈ S, (1 - w i) = ∑ j ∈ Sᶜ, w j := by linarith
  have hcore : ∑ i ∈ S, c i * (1 - w i) ≤ ∑ j ∈ Sᶜ, c j * w j := by
    by_cases hS : S.Nonempty
    · by_cases hSc : Sᶜ.Nonempty
      · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S c hS
        have hle_S : ∑ i ∈ S, c i * (1 - w i) ≤ c i₀ * ∑ i ∈ S, (1 - w i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right (hmax i hi) (sub_nonneg.mpr (hw_bounds i).2)
        have hle_Sc : c i₀ * ∑ j ∈ Sᶜ, w j ≤ ∑ j ∈ Sᶜ, c j * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right
              (le_of_mem_smallestEntrySupport hi₀ (Finset.mem_compl.mp hj)) (hw_bounds j).1
        rw [hmass] at hle_S
        exact hle_S.trans hle_Sc
      · rw [Finset.not_nonempty_iff_eq_empty] at hSc
        rw [hSc, Finset.sum_empty] at hmass ⊢
        have hzero : ∀ i ∈ S, 1 - w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hw_bounds i).2).mp hmass
        rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS, Finset.sum_empty] at hmass ⊢
      have hzero : ∀ j ∈ (∅ : Finset ι)ᶜ, w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hw_bounds j).1).mp hmass.symm
      rw [Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, mul_zero]]
  linarith [hdiff_eq]

/-- `PaperLib.Optimization.smallestEntryIndicator k c` minimizes `dotProduct c` on
`PaperLib.Optimization.hypersimplex ι k` whenever `k ≤ Fintype.card ι`. -/
theorem isMinOn_smallestEntryIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (c : ι → ℝ) :
    IsMinOn (dotProduct c) (hypersimplex ι k) (smallestEntryIndicator k c) :=
  isMinOn_iff.mpr fun _ hw ↦ dotProduct_smallestEntryIndicator_le hk c hw

end SmallestEntryIndicatorAndLinearMin

end PaperLib.Optimization
