/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.SeparatorCore
public import PaperLib.Combinatorics.SurfaceEmbedding.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.RibbonGraph.RotationMap.MaxGenus
import PaperLib.Combinatorics.RibbonGraph.RotationMap.Surgeries
import PaperLib.Combinatorics.RibbonGraph.RotationMap.WedgeGenus
import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.CliqueMinor
import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Gilbert–Hutchinson–Tarjan Weighted Balanced Separators for Bounded-Genus Graphs

This module proves the Gilbert–Hutchinson–Tarjan weighted $\frac{1}{2}$-bipartition separator
theorem for finite simple graphs of bounded orientable genus under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Weighted $\frac{1}{2}$-bipartition separators and complete-graph genus bounds**:
   - `PaperLib.SimpleGraph.IsWeightedBipartitionSeparator`: partition $V = S \sqcup A \sqcup B$
     with no edges between $A$ and $B$ and $w(A), w(B) \le \frac{1}{2} w(V)$.
   - `PaperLib.SimpleGraph.completeGraph_euler_genus_bound`: Euler's formula on rotation systems
     gives $(h - 3)(h - 4) \le 12\, g_{\mathrm{rot}}(K_h)$ for every $h \ge 3$.
   - `PaperLib.SimpleGraph.genusMinorThreshold` and
     `PaperLib.SimpleGraph.not_isMinor_completeGraph_genusMinorThreshold`: every finite simple graph
     with $g_{\mathrm{rot}}(G) \le g$ excludes $K_{h(g)}$ as a minor for
     $h(g) = \lfloor\sqrt{12 g}\rfloor + 5 \le 9\sqrt{g + 1}$ (and $\le 9\sqrt{g}$ for $g \ge 1$).
2. **From unweighted $\frac{2}{3}$-separators to weighted $\frac{1}{2}$-bipartitions**:
   - `PaperLib.SimpleGraph.exists_bipartition_of_isBalancedSeparator`: grouping connected components
     of $H - S$ into two non-adjacent parts of size at most $\frac{2}{3} |V(H)|$.
   - `PaperLib.SimpleGraph.exists_weighted_bipartition_step_of_hereditary_balanced` and
     `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_hereditary_balanced`: iterative
     $\frac{2}{3}$-decay upgrade from a hereditary unweighted $\frac{2}{3}$-separator bound
     $C\sqrt{|U|}$ to a weighted $\frac{1}{2}$-bipartition separator of size at most
     $\min(|V|, \frac{11}{2} C \sqrt{|V|})$.
3. **Gilbert–Hutchinson–Tarjan theorem**:
   - `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_graphGenus_le` and
     `PaperLib.SimpleGraph.gilbertHutchinsonTarjan_boundedGenus_separator`: every finite $n$-vertex
     simple graph of combinatorial orientable genus at most $g$ and nonnegative vertex weight
     function $w$ admits a weighted $\frac{1}{2}$-bipartition separator $(S, A, B)$ with
     $|S| \le \min(n, 1040\sqrt{(g + 1) n})$ (and $|S| \le \min(n, 1040\sqrt{g n})$ for $g \ge 1$).
   - `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_hasOrientableEmbedding`,
     `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_orientableGenus_le`, and
     `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_surfaceEmbedding`: closed 2-cell
     orientable surface-embedding formulations.
4. **Non-vacuity and sharpness witnesses**:
   - Planar witness on $C_4$ (`graphGenus_cycleGraph_four`,
     `isWeightedBipartitionSeparator_cycleGraph_four`), toroidal witness on $K_7$
     (`isWeightedBipartitionSeparator_completeGraph_seven`), and linear lower bound $|S| \ge n / 2$
     on $K_n$ (`card_ge_half_of_isWeightedBipartitionSeparator_completeGraph`,
     `not_exists_uniform_sqrt_weightedBipartitionSeparator`).

## Main declarations

* `PaperLib.SimpleGraph.IsWeightedBipartitionSeparator`,
  `PaperLib.SimpleGraph.isWeightedBipartitionSeparator_def`,
  `PaperLib.SimpleGraph.isWeightedBipartitionSeparator_iff`,
  `PaperLib.SimpleGraph.IsWeightedBipartitionSeparator.isWeightedBalancedSeparator`.
* `PaperLib.SimpleGraph.completeGraph_euler_genus_bound`,
  `PaperLib.SimpleGraph.genusMinorThreshold`,
  `PaperLib.SimpleGraph.five_le_genusMinorThreshold`,
  `PaperLib.SimpleGraph.genusMinorThreshold_le_nine_mul_sqrt_add_one`,
  `PaperLib.SimpleGraph.genusMinorThreshold_le_nine_mul_sqrt`,
  `PaperLib.SimpleGraph.not_isMinor_completeGraph_genusMinorThreshold`.
* `PaperLib.SimpleGraph.exists_bipartition_of_isBalancedSeparator`,
  `PaperLib.SimpleGraph.exists_weighted_bipartition_step_of_hereditary_balanced`,
  `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_hereditary_balanced`.
* `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_graphGenus_le`,
  `PaperLib.SimpleGraph.gilbertHutchinsonTarjan_boundedGenus_separator`,
  `PaperLib.SimpleGraph.graphGenus_le_of_hasOrientableEmbedding`,
  `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_hasOrientableEmbedding`,
  `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_orientableGenus_le`,
  `PaperLib.SimpleGraph.exists_isWeightedBipartitionSeparator_of_surfaceEmbedding`.
* `PaperLib.SimpleGraph.graphGenus_cycleGraph_four`,
  `PaperLib.SimpleGraph.isWeightedBipartitionSeparator_cycleGraph_four`,
  `PaperLib.SimpleGraph.isWeightedBipartitionSeparator_completeGraph_seven`,
  `PaperLib.SimpleGraph.card_ge_half_of_isWeightedBipartitionSeparator_completeGraph`,
  `PaperLib.SimpleGraph.not_exists_uniform_sqrt_weightedBipartitionSeparator`.

## References

* J. R. Gilbert, J. P. Hutchinson, and R. E. Tarjan, "A separator theorem for graphs of bounded
  genus", *Journal of Algorithms* **5** (1984), no. 3, 391–407,
  `doi:10.1016/0196-6774(84)90019-1`.
* N. Alon, P. D. Seymour, and R. Thomas, "A separator theorem for nonplanar graphs",
  *Journal of the American Mathematical Society* **3** (1990), no. 4, 801–808,
  `doi:10.1090/s0894-0347-1990-1065053-0`.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  `doi:10.56021/9780801866890`.
-/

public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.SimpleGraph.Bramble

/-! ### 1. Weighted $\frac{1}{2}$-Bipartition Separators and Complete-Graph Genus Bounds -/

section WeightedBipartition

variable {V : Type*}

/-- A triple `(S, A, B)` of vertex subsets is a *weighted $\frac{1}{2}$-bipartition separator*
of `(G, w)` (`def:bs_bg_weighted_sep`) if `A` and `B` are disjoint with `A ∪ B = Sᶜ`, no edge of
`G` connects `A` and `B`, and both `A` and `B` have weight at most `w(V) / 2`. -/
@[expose] def IsWeightedBipartitionSeparator [Finite V] (G : SimpleGraph V) (w : V → ℝ)
    (S A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Sᶜ ∧ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
    vertexWeightSum w A ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ ∧
    vertexWeightSum w B ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsWeightedBipartitionSeparator`. -/
lemma isWeightedBipartitionSeparator_def [Finite V] (G : SimpleGraph V) (w : V → ℝ)
    (S A B : Set V) :
    IsWeightedBipartitionSeparator G w S A B =
      (Disjoint A B ∧ A ∪ B = Sᶜ ∧ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
        vertexWeightSum w A ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ ∧
        vertexWeightSum w B ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsWeightedBipartitionSeparator`. -/
theorem isWeightedBipartitionSeparator_iff [Finite V] (G : SimpleGraph V) (w : V → ℝ)
    (S A B : Set V) :
    IsWeightedBipartitionSeparator G w S A B ↔
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
        vertexWeightSum w A ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ ∧
        vertexWeightSum w B ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ := Iff.rfl

namespace IsWeightedBipartitionSeparator

variable [Finite V] {G : SimpleGraph V} {w : V → ℝ} {S A B : Set V}

/-- The two parts `A` and `B` of a weighted bipartition separator are disjoint. -/
theorem disjoint_parts (h : IsWeightedBipartitionSeparator G w S A B) : Disjoint A B :=
  let ⟨hdisj, _, _, _, _⟩ := h; hdisj

/-- The two parts `A` and `B` cover `Sᶜ`. -/
theorem union_eq_compl (h : IsWeightedBipartitionSeparator G w S A B) : A ∪ B = Sᶜ :=
  let ⟨_, hunion, _, _, _⟩ := h; hunion

/-- The separator `S` is disjoint from `A`. -/
theorem disjoint_sep_left (h : IsWeightedBipartitionSeparator G w S A B) : Disjoint S A := by
  rw [Set.disjoint_left]
  intro v hvS hvA
  have hvSc : v ∈ Sᶜ := h.union_eq_compl ▸ Or.inl hvA
  exact hvSc hvS

/-- The separator `S` is disjoint from `B`. -/
theorem disjoint_sep_right (h : IsWeightedBipartitionSeparator G w S A B) : Disjoint S B := by
  rw [Set.disjoint_left]
  intro v hvS hvB
  have hvSc : v ∈ Sᶜ := h.union_eq_compl ▸ Or.inr hvB
  exact hvSc hvS

/-- `S ∪ A ∪ B` equals `Set.univ`. -/
theorem union_eq_univ (h : IsWeightedBipartitionSeparator G w S A B) : S ∪ A ∪ B = Set.univ := by
  rw [Set.union_assoc, h.union_eq_compl, Set.union_compl_self]

/-- There are no edges of `G` between `A` and `B`. -/
theorem no_edges (h : IsWeightedBipartitionSeparator G w S A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ B) : ¬ G.Adj u v :=
  let ⟨_, _, hno, _, _⟩ := h; hno u hu v hv

/-- Weight bound `w(A) ≤ w(V) / 2`. -/
theorem weight_left_le (h : IsWeightedBipartitionSeparator G w S A B) :
    vertexWeightSum w A ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ :=
  let ⟨_, _, _, hA, _⟩ := h; hA

/-- Weight bound `w(B) ≤ w(V) / 2`. -/
theorem weight_right_le (h : IsWeightedBipartitionSeparator G w S A B) :
    vertexWeightSum w B ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ :=
  let ⟨_, _, _, _, hB⟩ := h; hB

/-- Swapping `A` and `B` preserves `IsWeightedBipartitionSeparator`. -/
theorem symm (h : IsWeightedBipartitionSeparator G w S A B) :
    IsWeightedBipartitionSeparator G w S B A :=
  ⟨h.disjoint_parts.symm, by rw [Set.union_comm, h.union_eq_compl],
    fun u hu v hv hadj ↦ h.no_edges hv hu hadj.symm, h.weight_right_le, h.weight_left_le⟩

/-- Any weighted $\frac{1}{2}$-bipartition separator `(S, A, B)` with nonnegative weights and
`|S| ≤ b` yields a $\frac{1}{2}$-weighted balanced separator `S` in the sense of
`PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator`. -/
theorem isWeightedBalancedSeparator (h : IsWeightedBipartitionSeparator G w S A B)
    (hw : ∀ v, 0 ≤ w v) {b : ℕ} (hb : S.ncard ≤ b) :
    Bramble.IsWeightedBalancedSeparator G w b S := by
  refine ⟨hb, fun C ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have hx₀_Sc : x₀.val ∈ A ∪ B := by
    rw [h.union_eq_compl]
    exact x₀.property
  have hsub_part : ∀ (P Q : Set V), Disjoint P Q → P ∪ Q = Sᶜ →
      (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) → x₀.val ∈ P → Subtype.val '' C.supp ⊆ P := by
    intro P Q hPQ_disj hPQ hno hx₀P v hv
    rcases hv with ⟨y, hy, rfl⟩
    have hySc : y.val ∈ P ∪ Q := by
      rw [hPQ]
      exact y.property
    rcases hySc with hyP | hyQ
    · exact hyP
    · exfalso
      have hC_x : (G.induce Sᶜ).connectedComponentMk x₀ = C := (C.mem_supp_iff x₀).mp hx₀
      have hC_y : (G.induce Sᶜ).connectedComponentMk y = C := (C.mem_supp_iff y).mp hy
      have hreach : (G.induce Sᶜ).Reachable x₀ y :=
        ConnectedComponent.exact (hC_x.trans hC_y.symm)
      obtain ⟨p⟩ := hreach
      suffices hwalk : ∀ {a b : ↥Sᶜ} (q : (G.induce Sᶜ).Walk a b),
          a.val ∈ P → b.val ∈ Q → False from hwalk p hx₀P hyQ
      intro a b q
      induction q with
      | nil =>
        intro haP haQ
        exact False.elim ((Set.disjoint_left.mp hPQ_disj) haP haQ)
      | cons hadj q ih =>
        intro haP hcQ
        rename_i u w₁ w₂
        have hbSc : w₁.val ∈ P ∪ Q := by
          rw [hPQ]
          exact w₁.property
        rcases hbSc with hbP | hbQ
        · exact ih hbP hcQ
        · exact hno u.val haP w₁.val hbQ hadj
  have hle_sum : ∀ {X Y : Set V}, X ⊆ Y → vertexWeightSum w X ≤ vertexWeightSum w Y := by
    intro X Y hXY
    simp only [vertexWeightSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) (fun v _ _ ↦ hw v)
    rw [Set.Finite.mem_toFinset] at hv ⊢
    exact hXY hv
  rcases hx₀_Sc with hx₀A | hx₀B
  · have hsub := hsub_part A B h.disjoint_parts h.union_eq_compl (fun u hu v hv ↦ h.no_edges hu hv)
      hx₀A
    exact (hle_sum hsub).trans h.weight_left_le
  · have hsub := hsub_part B A h.disjoint_parts.symm (by rw [Set.union_comm, h.union_eq_compl])
      (fun u hu v hv hadj ↦ h.no_edges hv hu hadj.symm) hx₀B
    exact (hle_sum hsub).trans h.weight_right_le

end IsWeightedBipartitionSeparator

end WeightedBipartition

section CompleteEuler

/-- **Euler genus bound for complete graphs** (`lem:bs_bg_complete_euler`): for every integer
`h ≥ 3`, `(h - 3) * (h - 4) ≤ 12 * (completeGraph (Fin h)).graphGenus`. -/
theorem completeGraph_euler_genus_bound {h : ℕ} (hh : 3 ≤ h) :
    ((h : ℤ) - 3) * ((h : ℤ) - 4) ≤ 12 * ((completeGraph (Fin h)).graphGenus : ℤ) := by
  let K : SimpleGraph (Fin h) := completeGraph (Fin h)
  obtain ⟨ρ, hrot, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus K
  have hdeg : ∀ v : Fin h, K.degree v = h - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree,
      show K.neighborFinset v = Finset.univ.erase v from by ext w; simp [K, ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hmin : ∀ v : Fin h, 2 ≤ K.degree v := fun v ↦ by rw [hdeg v]; omega
  have h2E : 2 * K.edgeFinset.card = h * (h - 1) := by
    have hsum := K.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have h3F_le : 3 * Fintype.card (RotationFace K ρ) ≤ 2 * K.edgeFinset.card := by
    have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges K ρ
    have h3 : ∑ _ : RotationFace K ρ, (3 : ℕ) ≤
        ∑ f : RotationFace K ρ, rotationFaceDegree K ρ f :=
      Finset.sum_le_sum fun f _ ↦ three_le_rotationFaceDegree hrot hmin f
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    omega
  have hconn : K.Connected := by
    have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact .refl _
    · exact (show K.Adj a b from hab).reachable
  have hd : Nonempty K.Dart :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)⟩⟩
  have heuler := euler_formula_of_isGraphRotation hconn hd hrot
  rw [Fintype.card_fin, hgen] at heuler
  have h2EZ : (2 : ℤ) * K.edgeFinset.card = (h : ℤ) * ((h : ℤ) - 1) := by
    have h1 : (2 * K.edgeFinset.card : ℤ) = ((h * (h - 1) : ℕ) : ℤ) := by exact_mod_cast h2E
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_one] at h1
    linarith
  have h3FZ : (3 : ℤ) * Fintype.card (RotationFace K ρ) ≤ (2 : ℤ) * K.edgeFinset.card := by
    exact_mod_cast h3F_le
  nlinarith

/-- The minor-exclusion clique threshold `h(g) = ⌊√(12 g)⌋ + 5` for graphs of orientable genus at
most `g` (`prop:bs_bg_complete_minor_free`). -/
@[expose] def genusMinorThreshold (g : ℕ) : ℕ :=
  Nat.sqrt (12 * g) + 5

/-- Definitional unfolding of `PaperLib.SimpleGraph.genusMinorThreshold`. -/
lemma genusMinorThreshold_def (g : ℕ) :
    genusMinorThreshold g = Nat.sqrt (12 * g) + 5 := rfl

/-- `genusMinorThreshold g ≥ 5` for every `g : ℕ`. -/
theorem five_le_genusMinorThreshold (g : ℕ) : 5 ≤ genusMinorThreshold g := by
  rw [genusMinorThreshold_def]
  omega

/-- Upper bound `h(g) ≤ 9 * √(g + 1)` for all `g : ℕ` (`prop:bs_bg_complete_minor_free`(1)). -/
theorem genusMinorThreshold_le_nine_mul_sqrt_add_one (g : ℕ) :
    (genusMinorThreshold g : ℝ) ≤ 9 * Real.sqrt ((g : ℝ) + 1) := by
  rw [genusMinorThreshold_def]
  set m : ℕ := Nat.sqrt (12 * g)
  have hm_sq : m * m ≤ 12 * g := Nat.sqrt_le (12 * g)
  have hm_sqR : (m : ℝ) ^ 2 ≤ 16 * ((g : ℝ) + 1) := by
    have hm12 : (m : ℝ) ^ 2 ≤ 12 * (g : ℝ) := by
      have : (m * m : ℝ) ≤ (12 * g : ℝ) := by exact_mod_cast hm_sq
      nlinarith
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    linarith
  have hm_le : (m : ℝ) ≤ 4 * Real.sqrt ((g : ℝ) + 1) := by
    have h4 : (0 : ℝ) ≤ 4 * Real.sqrt ((g : ℝ) + 1) := by positivity
    rw [← Real.sqrt_sq h4]
    have hsq : (4 * Real.sqrt ((g : ℝ) + 1)) ^ 2 = 16 * ((g : ℝ) + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [← Real.sqrt_sq (Nat.cast_nonneg m), hsq]
    exact Real.sqrt_le_sqrt hm_sqR
  have h1_le : (1 : ℝ) ≤ Real.sqrt ((g : ℝ) + 1) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) g])
  push_cast
  linarith

/-- Upper bound `h(g) ≤ 9 * √g` whenever `g ≥ 1` (`prop:bs_bg_complete_minor_free`(1)). -/
theorem genusMinorThreshold_le_nine_mul_sqrt {g : ℕ} (hg : 1 ≤ g) :
    (genusMinorThreshold g : ℝ) ≤ 9 * Real.sqrt (g : ℝ) := by
  rw [genusMinorThreshold_def]
  set m : ℕ := Nat.sqrt (12 * g)
  have hm_sq : m * m ≤ 12 * g := Nat.sqrt_le (12 * g)
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hm_sqR : (m : ℝ) ^ 2 ≤ 16 * (g : ℝ) := by
    have hm12 : (m : ℝ) ^ 2 ≤ 12 * (g : ℝ) := by
      have : (m * m : ℝ) ≤ (12 * g : ℝ) := by exact_mod_cast hm_sq
      nlinarith
    linarith
  have hm_le : (m : ℝ) ≤ 4 * Real.sqrt (g : ℝ) := by
    have h4 : (0 : ℝ) ≤ 4 * Real.sqrt (g : ℝ) := by positivity
    rw [← Real.sqrt_sq h4]
    have hsq : (4 * Real.sqrt (g : ℝ)) ^ 2 = 16 * (g : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [← Real.sqrt_sq (Nat.cast_nonneg m), hsq]
    exact Real.sqrt_le_sqrt hm_sqR
  have h1_le : (1 : ℝ) ≤ Real.sqrt (g : ℝ) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hgR
  push_cast
  linarith

/-- **Complete-graph minor exclusion for bounded genus** (`prop:bs_bg_complete_minor_free`(2)):
every finite simple graph `G` with `G.graphGenus ≤ g` excludes `K_{h(g)}` as a minor. -/
theorem not_isMinor_completeGraph_genusMinorThreshold {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} (hg : G.graphGenus ≤ g) :
    ¬ IsMinor (completeGraph (Fin (genusMinorThreshold g))) G := by
  intro hmin
  have hgen_le : (completeGraph (Fin (genusMinorThreshold g))).graphGenus ≤ g :=
    hmin.graphGenus_le.trans hg
  have heuler := completeGraph_euler_genus_bound
    (by have := five_le_genusMinorThreshold g; omega : 3 ≤ genusMinorThreshold g)
  set m : ℕ := Nat.sqrt (12 * g)
  have hlt : 12 * g < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (12 * g)
  have hgtZ : 12 * (g : ℤ) < ((m : ℤ) + 1) * ((m : ℤ) + 1) := by exact_mod_cast hlt
  have hthresh : (genusMinorThreshold g : ℤ) = (m : ℤ) + 5 := by
    rw [genusMinorThreshold_def]
    push_cast
    rfl
  rw [hthresh] at heuler
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hgenZ : ((completeGraph (Fin (genusMinorThreshold g))).graphGenus : ℤ) ≤ (g : ℤ) := by
    exact_mod_cast hgen_le
  nlinarith

end CompleteEuler

/-! ### 2. From Unweighted $\frac{2}{3}$-Separators to Weighted $\frac{1}{2}$-Bipartitions -/

section WeightedReduction

private lemma reachable_induce_of_walk_supp' {U : Type*} {H : SimpleGraph U} {R : Set U}
    {C : (H.induce R).ConnectedComponent} {a b : R} (p : (H.induce R).Walk a b)
    (ha : a ∈ C.supp) : b ∈ C.supp := by
  have hreach : (H.induce R).Reachable a b := ⟨p⟩
  exact (C.mem_supp_iff b).mpr
    ((ConnectedComponent.eq.mpr hreach).symm.trans ((C.mem_supp_iff a).mp ha))

private lemma exists_bipartition_of_le_third_aux {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (m : ℕ) (hw : ∀ i, 3 * w i ≤ m) :
    ∀ F : Finset ι, (∑ i ∈ F, w i) ≤ m →
      ∃ A B : Finset ι, Disjoint A B ∧ A ∪ B = F ∧
        3 * (∑ i ∈ A, w i) ≤ 2 * m ∧ 3 * (∑ i ∈ B, w i) ≤ 2 * m := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, ∅, Finset.disjoint_empty_left ∅, by simp, by simp, by simp⟩
  | @insert d₀ F hd₀ ih =>
    intro hsum_le
    have hsum_F : (∑ i ∈ F, w i) ≤ m := by
      have h1 : (∑ i ∈ insert d₀ F, w i) = w d₀ + ∑ i ∈ F, w i := Finset.sum_insert hd₀
      omega
    obtain ⟨A, B, hdisj, hAB, hA_le, hB_le⟩ := ih hsum_F
    have hd₀_not_A : d₀ ∉ A := fun h ↦ hd₀ (hAB ▸ Finset.mem_union_left B h)
    have hd₀_not_B : d₀ ∉ B := fun h ↦ hd₀ (hAB ▸ Finset.mem_union_right A h)
    have htot : (∑ i ∈ A, w i) + (∑ i ∈ B, w i) + w d₀ ≤ m := by
      have hsum_AB : ∑ i ∈ F, w i = (∑ i ∈ A, w i) + ∑ i ∈ B, w i := by
        rw [← hAB, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ insert d₀ F, w i = w d₀ + ∑ i ∈ F, w i := Finset.sum_insert hd₀
      omega
    have hd₀_le := hw d₀
    by_cases hcmp : (∑ i ∈ A, w i) ≤ (∑ i ∈ B, w i)
    · refine ⟨insert d₀ A, B, Finset.disjoint_insert_left.mpr ⟨hd₀_not_B, hdisj⟩, ?_, ?_, hB_le⟩
      · rw [Finset.insert_union, hAB]
      · rw [Finset.sum_insert hd₀_not_A]
        omega
    · refine ⟨A, insert d₀ B, Finset.disjoint_insert_right.mpr ⟨hd₀_not_A, hdisj⟩, ?_, hA_le, ?_⟩
      · rw [Finset.union_insert, hAB]
      · rw [Finset.sum_insert hd₀_not_B]
        omega

private lemma ncard_biUnion_finset {α ι : Type*} (A : Finset ι) (s : ι → Set α)
    (hdisj : (A : Set ι).PairwiseDisjoint s) (hfin : ∀ i ∈ A, (s i).Finite) :
    (⋃ i ∈ A, s i).ncard = ∑ i ∈ A, (s i).ncard := by
  change (⋃ i ∈ (A : Set ι), s i).ncard = ∑ i ∈ A, (s i).ncard
  rw [Set.Finite.ncard_biUnion A.finite_toSet hfin hdisj,
    finsum_mem_eq_finite_toFinset_sum _ A.finite_toSet, Finset.finite_toSet_toFinset]

/-- **Component grouping into two balanced parts** (`lem:bs_bg_component_grouping`): given a
balanced separator `S` of a finite simple graph `H` on `U`, `Sᶜ` partitions into two subsets `X` and
`Y` with no edges between them and `3 * |X| ≤ 2 * |U|`, `3 * |Y| ≤ 2 * |U|`. -/
theorem exists_bipartition_of_isBalancedSeparator {U : Type*} [Finite U] {H : SimpleGraph U}
    {S : Set U} (hS : IsBalancedSeparator H S) :
    ∃ X Y : Set U, Disjoint X Y ∧ X ∪ Y = Sᶜ ∧
      (∀ u ∈ X, ∀ v ∈ Y, ¬ H.Adj u v) ∧
      3 * X.ncard ≤ 2 * Nat.card U ∧ 3 * Y.ncard ≤ 2 * Nat.card U := by
  classical
  cases nonempty_fintype U
  have : Finite (H.induce Sᶜ).ConnectedComponent :=
    Finite.of_surjective (H.induce Sᶜ).connectedComponentMk Quot.mk_surjective
  have : Fintype (H.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  let compSet : (H.induce Sᶜ).ConnectedComponent → Set U := fun C ↦ Subtype.val '' C.supp
  have hcomp_sub : ∀ C, compSet C ⊆ Sᶜ := fun C _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
  have hcomp_disj : ∀ {C₁ C₂ : (H.induce Sᶜ).ConnectedComponent},
      C₁ ≠ C₂ → Disjoint (compSet C₁) (compSet C₂) := by
    intro C₁ C₂ hne
    rw [Set.disjoint_left]
    rintro v ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := Subtype.ext hyx.symm
    subst hxy
    exact hne (((C₁.mem_supp_iff x).mp hx).symm.trans ((C₂.mem_supp_iff x).mp hy))
  have hcomp_no_adj : ∀ {C₁ C₂ : (H.induce Sᶜ).ConnectedComponent},
      C₁ ≠ C₂ → ∀ u ∈ compSet C₁, ∀ v ∈ compSet C₂, ¬ H.Adj u v := by
    rintro C₁ C₂ hne u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ hadj
    have hadj' : (H.induce Sᶜ).Adj x y := hadj
    have hyC₁ : y ∈ C₁.supp := reachable_induce_of_walk_supp' (.cons hadj' .nil) hx
    exact hne (((C₁.mem_supp_iff y).mp hyC₁).symm.trans ((C₂.mem_supp_iff y).mp hy))
  have hcomp_bal : ∀ C, 3 * (compSet C).ncard ≤ 2 * Nat.card U := by
    intro C
    have hR := hS C
    have hmul : (3 : ℝ) * ((compSet C).ncard : ℝ) ≤ 2 * (Nat.card U : ℝ) := by linarith
    exact_mod_cast hmul
  by_cases hex : ∃ C₀ : (H.induce Sᶜ).ConnectedComponent,
      Nat.card U < 3 * (compSet C₀).ncard
  · obtain ⟨C₀, hC₀_large⟩ := hex
    refine ⟨compSet C₀, Sᶜ \ compSet C₀, disjoint_sdiff_self_right,
      Set.union_sdiff_cancel (hcomp_sub C₀), ?_, hcomp_bal C₀, ?_⟩
    · rintro u ⟨x, hx, rfl⟩ v ⟨hvSc, hvnot⟩ hadj
      have hadj' : (H.induce Sᶜ).Adj x ⟨v, hvSc⟩ := hadj
      have hvC₀ : (⟨v, hvSc⟩ : ↥Sᶜ) ∈ C₀.supp :=
        reachable_induce_of_walk_supp' (.cons hadj' .nil) hx
      exact hvnot ⟨⟨v, hvSc⟩, hvC₀, rfl⟩
    · have hsub_compl : Sᶜ \ compSet C₀ ⊆ (compSet C₀)ᶜ := fun _ hv ↦ hv.right
      have hle_compl : (Sᶜ \ compSet C₀).ncard ≤ (compSet C₀)ᶜ.ncard :=
        Set.ncard_le_ncard hsub_compl (Set.toFinite _)
      have hadd : (compSet C₀).ncard + (compSet C₀)ᶜ.ncard = Nat.card U := by
        rw [Set.ncard_add_ncard_compl (compSet C₀)]
      omega
  · push Not at hex
    have hsum_univ :
        (∑ C : (H.induce Sᶜ).ConnectedComponent, (compSet C).ncard) ≤ Nat.card U := by
      have hunion_eq :
          (⋃ C ∈ (Finset.univ : Finset (H.induce Sᶜ).ConnectedComponent), compSet C) =
            Sᶜ := by
        ext v
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
        constructor
        · rintro ⟨C, hv⟩
          exact hcomp_sub C hv
        · intro hvSc
          refine ⟨(H.induce Sᶜ).connectedComponentMk ⟨v, hvSc⟩, ⟨⟨v, hvSc⟩, ?_, rfl⟩⟩
          exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      have hcard_union :
          (⋃ C ∈ (Finset.univ : Finset (H.induce Sᶜ).ConnectedComponent), compSet C).ncard =
            ∑ C : (H.induce Sᶜ).ConnectedComponent, (compSet C).ncard := by
        rw [ncard_biUnion_finset _ _ (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne)
          (fun C _ ↦ Set.toFinite _)]
      rw [← hcard_union, hunion_eq, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    obtain ⟨A, B, hAB_disj, hAB_univ, hA_le, hB_le⟩ :=
      exists_bipartition_of_le_third_aux (fun C ↦ (compSet C).ncard) (Nat.card U) hex
        Finset.univ hsum_univ
    refine ⟨⋃ C ∈ A, compSet C, ⋃ C ∈ B, compSet C, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      simp only [Set.mem_iUnion, exists_prop]
      rintro v ⟨C₁, hC₁A, hv₁⟩ ⟨C₂, hC₂B, hv₂⟩
      have hne : C₁ ≠ C₂ := fun heq ↦ (Finset.disjoint_left.mp hAB_disj) hC₁A (heq ▸ hC₂B)
      exact (Set.disjoint_left.mp (hcomp_disj hne)) hv₁ hv₂
    · ext v
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_compl_iff]
      constructor
      · rintro (⟨C, _, hv⟩ | ⟨C, _, hv⟩)
        · exact hcomp_sub C hv
        · exact hcomp_sub C hv
      · intro hvSc
        let C := (H.induce Sᶜ).connectedComponentMk ⟨v, hvSc⟩
        have hvC : v ∈ compSet C := ⟨⟨v, hvSc⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        have hC_univ : C ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ C
        rcases Finset.mem_union.mp hC_univ with hCA | hCB
        · exact Or.inl ⟨C, hCA, hvC⟩
        · exact Or.inr ⟨C, hCB, hvC⟩
    · intro u hu v hv
      simp only [Set.mem_iUnion, exists_prop] at hu hv
      rcases hu with ⟨C₁, hC₁A, hu₁⟩
      rcases hv with ⟨C₂, hC₂B, hv₂⟩
      have hne : C₁ ≠ C₂ := fun heq ↦ (Finset.disjoint_left.mp hAB_disj) hC₁A (heq ▸ hC₂B)
      exact hcomp_no_adj hne u hu₁ v hv₂
    · rw [ncard_biUnion_finset _ _ (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne)
        (fun C _ ↦ Set.toFinite _)]
      exact hA_le
    · rw [ncard_biUnion_finset _ _ (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne)
        (fun C _ ↦ Set.toFinite _)]
      exact hB_le

private lemma vertexWeightSum_union_of_disjoint {V : Type*} [Finite V] {w : V → ℝ}
    {P Q : Set V} (hPQ : Disjoint P Q) :
    vertexWeightSum w (P ∪ Q) = vertexWeightSum w P + vertexWeightSum w Q := by
  classical
  simp only [vertexWeightSum_def]
  have htoFinset : (Set.toFinite (P ∪ Q)).toFinset =
      (Set.toFinite P).toFinset ∪ (Set.toFinite Q).toFinset := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Finset.mem_union]
  have hdisj : Disjoint (Set.toFinite P).toFinset (Set.toFinite Q).toFinset := by
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    rw [Set.Finite.mem_toFinset] at hvP hvQ
    exact (Set.disjoint_left.mp hPQ) hvP hvQ
  rw [htoFinset, Finset.sum_union hdisj]

private lemma vertexWeightSum_four_le_univ {V : Type*} [Finite V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {A₀ B₀ X₁ Y₁ : Set V}
    (hAB : Disjoint A₀ B₀) (hAX : Disjoint A₀ X₁) (hAY : Disjoint A₀ Y₁)
    (hBX : Disjoint B₀ X₁) (hBY : Disjoint B₀ Y₁) (hXY : Disjoint X₁ Y₁) :
    vertexWeightSum w A₀ + vertexWeightSum w B₀ + vertexWeightSum w X₁ + vertexWeightSum w Y₁ ≤
      vertexWeightSum w Set.univ := by
  have hdisj1 : Disjoint (A₀ ∪ B₀) (X₁ ∪ Y₁) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hAX, hAY⟩, ⟨hBX, hBY⟩⟩
  have hsum : vertexWeightSum w A₀ + vertexWeightSum w B₀ +
      (vertexWeightSum w X₁ + vertexWeightSum w Y₁) =
      vertexWeightSum w ((A₀ ∪ B₀) ∪ (X₁ ∪ Y₁)) := by
    rw [vertexWeightSum_union_of_disjoint hdisj1,
      vertexWeightSum_union_of_disjoint hAB, vertexWeightSum_union_of_disjoint hXY]
  have hle : vertexWeightSum w ((A₀ ∪ B₀) ∪ (X₁ ∪ Y₁)) ≤ vertexWeightSum w Set.univ := by
    simp only [vertexWeightSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v _ ↦ by simp) (fun v _ _ ↦ hw v)
  linarith

/-- **Iterative weighted bipartition step** (`lem:bs_bg_weighted_reduction`, inductive triple
claim): if every induced subgraph `G[U]` admits a balanced separator of size at most `C * √|U|`,
then any disjoint non-adjacent triple `(A₀, B₀, U)` with `w(A₀), w(B₀) ≤ w(V) / 2` can be
completed by `S ⊆ U` and a partition `U \ S = X ⊔ Y` so that `(A₀ ∪ X, B₀ ∪ Y)` has no crossing
edges, both weights remain `≤ w(V) / 2`, and `|S| ≤ (11 / 2) * C * √|U|`. -/
theorem exists_weighted_bipartition_step_of_hereditary_balanced {V : Type*} [Finite V]
    {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {C : ℝ} (hC : 0 ≤ C)
    (hsep : ∀ W : Set V, ∃ S_W : Set W,
      IsBalancedSeparator (G.induce W) S_W ∧
        (S_W.ncard : ℝ) ≤ C * Real.sqrt (Nat.card W : ℝ)) :
    ∀ (m : ℕ) (U A₀ B₀ : Set V), U.ncard = m →
      Disjoint A₀ B₀ → Disjoint A₀ U → Disjoint B₀ U →
      (∀ u ∈ A₀, ∀ v ∈ B₀, ¬ G.Adj u v) →
      (∀ u ∈ A₀, ∀ v ∈ U, ¬ G.Adj u v) →
      (∀ u ∈ B₀, ∀ v ∈ U, ¬ G.Adj u v) →
      vertexWeightSum w A₀ ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ →
      vertexWeightSum w B₀ ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ →
      ∃ S X Y : Set V, S ⊆ U ∧ Disjoint X Y ∧ X ∪ Y = U \ S ∧
        (∀ u ∈ A₀ ∪ X, ∀ v ∈ B₀ ∪ Y, ¬ G.Adj u v) ∧
        vertexWeightSum w (A₀ ∪ X) ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ ∧
        vertexWeightSum w (B₀ ∪ Y) ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ ∧
        (S.ncard : ℝ) ≤ (11 / 2 : ℝ) * C * Real.sqrt (U.ncard : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U A₀ B₀ hm hAB hAU hBU heAB heAU heBU hwA₀ hwB₀
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hU_empty : U = ∅ := Set.ncard_eq_zero (Set.toFinite U) |>.mp hm
      refine ⟨∅, ∅, ∅, Set.empty_subset U, disjoint_bot_left, by simp [hU_empty], ?_, ?_, ?_, ?_⟩
      · simpa using heAB
      · simpa using hwA₀
      · simpa using hwB₀
      · simp [hU_empty]
    · obtain ⟨S₁', hS₁'_bal, hS₁'_card⟩ := hsep U
      obtain ⟨X₁', Y₁', hXY'_disj, hXY'_union, hXY'_no, hX₁'_bal, hY₁'_bal⟩ :=
        exists_bipartition_of_isBalancedSeparator hS₁'_bal
      let S₁ : Set V := Subtype.val '' S₁'
      let X₁_raw : Set V := Subtype.val '' X₁'
      let Y₁_raw : Set V := Subtype.val '' Y₁'
      have hS₁_sub : S₁ ⊆ U := Subtype.coe_image_subset U S₁'
      have hX₁_raw_sub : X₁_raw ⊆ U := Subtype.coe_image_subset U X₁'
      have hY₁_raw_sub : Y₁_raw ⊆ U := Subtype.coe_image_subset U Y₁'
      have hS₁_card : S₁.ncard = S₁'.ncard :=
        Set.ncard_image_of_injective S₁' Subtype.coe_injective
      have hX₁_raw_card : X₁_raw.ncard = X₁'.ncard :=
        Set.ncard_image_of_injective X₁' Subtype.coe_injective
      have hY₁_raw_card : Y₁_raw.ncard = Y₁'.ncard :=
        Set.ncard_image_of_injective Y₁' Subtype.coe_injective
      have hU_card : Nat.card U = U.ncard := Nat.card_coe_set_eq U
      have hXY_raw_disj : Disjoint X₁_raw Y₁_raw := by
        rw [Set.disjoint_left]
        rintro v ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        exact (Set.disjoint_left.mp hXY'_disj) hx ((Subtype.ext hyx.symm) ▸ hy)
      have hXY_raw_union : X₁_raw ∪ Y₁_raw = U \ S₁ := by
        ext v
        simp only [X₁_raw, Y₁_raw, S₁, Set.mem_union, Set.mem_image, Set.mem_sdiff]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · refine ⟨x.property, ?_⟩
            rintro ⟨z, hz, hzx⟩
            have hxz : x = z := Subtype.ext hzx.symm
            have : x ∈ S₁'ᶜ := hXY'_union ▸ Or.inl hx
            exact this (hxz ▸ hz)
          · refine ⟨y.property, ?_⟩
            rintro ⟨z, hz, hzy⟩
            have hyz : y = z := Subtype.ext hzy.symm
            have : y ∈ S₁'ᶜ := hXY'_union ▸ Or.inr hy
            exact this (hyz ▸ hz)
        · rintro ⟨hvU, hvS₁⟩
          have hvS₁' : (⟨v, hvU⟩ : U) ∈ S₁'ᶜ := fun hmem ↦ hvS₁ ⟨⟨v, hvU⟩, hmem, rfl⟩
          rw [← hXY'_union] at hvS₁'
          rcases hvS₁' with hx | hy
          · exact Or.inl ⟨⟨v, hvU⟩, hx, rfl⟩
          · exact Or.inr ⟨⟨v, hvU⟩, hy, rfl⟩
      have hXY_raw_no : ∀ u ∈ X₁_raw, ∀ v ∈ Y₁_raw, ¬ G.Adj u v := by
        rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ hadj
        exact hXY'_no x hx y hy hadj
      -- Order `(X₁, Y₁)` so that `w(X₁) ≤ w(Y₁)`
      obtain ⟨X₁, Y₁, hX₁_sub, hY₁_sub, hXY_disj, hXY_union, hXY_no, hwXY, hY₁_bal⟩ :
          ∃ X₁ Y₁ : Set V, X₁ ⊆ U ∧ Y₁ ⊆ U ∧ Disjoint X₁ Y₁ ∧ X₁ ∪ Y₁ = U \ S₁ ∧
            (∀ u ∈ X₁, ∀ v ∈ Y₁, ¬ G.Adj u v) ∧
            vertexWeightSum w X₁ ≤ vertexWeightSum w Y₁ ∧
            3 * Y₁.ncard ≤ 2 * U.ncard := by
        by_cases hcmp : vertexWeightSum w X₁_raw ≤ vertexWeightSum w Y₁_raw
        · exact ⟨X₁_raw, Y₁_raw, hX₁_raw_sub, hY₁_raw_sub, hXY_raw_disj, hXY_raw_union,
            hXY_raw_no, hcmp, by rw [hY₁_raw_card, ← hU_card]; exact hY₁'_bal⟩
        · refine ⟨Y₁_raw, X₁_raw, hY₁_raw_sub, hX₁_raw_sub, hXY_raw_disj.symm,
            by rw [Set.union_comm, hXY_raw_union],
            fun u hu v hv hadj ↦ hXY_raw_no v hv u hu hadj.symm, le_of_not_ge hcmp, ?_⟩
          rw [hX₁_raw_card, ← hU_card]
          exact hX₁'_bal
      have hY₁_lt : Y₁.ncard < m := by omega
      have hAX₁ : Disjoint A₀ X₁ := hAU.mono_right hX₁_sub
      have hAY₁ : Disjoint A₀ Y₁ := hAU.mono_right hY₁_sub
      have hBX₁ : Disjoint B₀ X₁ := hBU.mono_right hX₁_sub
      have hBY₁ : Disjoint B₀ Y₁ := hBU.mono_right hY₁_sub
      have hfour : vertexWeightSum w A₀ + vertexWeightSum w B₀ +
          vertexWeightSum w X₁ + vertexWeightSum w Y₁ ≤ vertexWeightSum w Set.univ :=
        vertexWeightSum_four_le_univ hw hAB hAX₁ hAY₁ hBX₁ hBY₁ hXY_disj
      have hS₁_bound : (S₁.ncard : ℝ) ≤ C * Real.sqrt (U.ncard : ℝ) := by
        rw [hS₁_card, ← hU_card]
        exact hS₁'_card
      have hsqrt_Y₁ : Real.sqrt (Y₁.ncard : ℝ) ≤ (9 / 11 : ℝ) * Real.sqrt (U.ncard : ℝ) := by
        have hsq : (Y₁.ncard : ℝ) ≤ ((9 / 11 : ℝ) * Real.sqrt (U.ncard : ℝ)) ^ 2 := by
          have hcast : 3 * (Y₁.ncard : ℝ) ≤ 2 * (U.ncard : ℝ) := by exact_mod_cast hY₁_bal
          have hU0 : (0 : ℝ) ≤ (U.ncard : ℝ) := Nat.cast_nonneg _
          have hsqU : Real.sqrt (U.ncard : ℝ) ^ 2 = (U.ncard : ℝ) := Real.sq_sqrt hU0
          nlinarith
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (9 / 11 : ℝ) * Real.sqrt (U.ncard : ℝ))]
        exact Real.sqrt_le_sqrt hsq
      have hS_step : ∀ {S₂ : Set V},
          (S₂.ncard : ℝ) ≤ (11 / 2 : ℝ) * C * Real.sqrt (Y₁.ncard : ℝ) →
          ((S₁ ∪ S₂).ncard : ℝ) ≤ (11 / 2 : ℝ) * C * Real.sqrt (U.ncard : ℝ) := by
        intro S₂ hS₂_card
        have hS₂_bound :
            (S₂.ncard : ℝ) ≤ (11 / 2 : ℝ) * C * ((9 / 11 : ℝ) * Real.sqrt (U.ncard : ℝ)) :=
          hS₂_card.trans (mul_le_mul_of_nonneg_left hsqrt_Y₁ (by positivity))
        have hunion_le : ((S₁ ∪ S₂).ncard : ℝ) ≤ (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
          exact_mod_cast Set.ncard_union_le S₁ S₂
        linarith
      by_cases hAB_cmp : vertexWeightSum w A₀ ≤ vertexWeightSum w B₀
      · -- Case 1: absorb `X₁` into `A₀` and recurse on `U₁ = Y₁`
        have hwA₁ : vertexWeightSum w (A₀ ∪ X₁) ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ := by
          rw [vertexWeightSum_union_of_disjoint hAX₁]
          linarith
        obtain ⟨S₂, X₂, Y₂, hS₂_sub, hXY₂_disj, hXY₂_union, he_rec, hwA_rec, hwB_rec, hS₂_card⟩ :=
          ih Y₁.ncard hY₁_lt Y₁ (A₀ ∪ X₁) B₀ rfl
            (Set.disjoint_union_left.mpr ⟨hAB, hBX₁.symm⟩)
            (Set.disjoint_union_left.mpr ⟨hAY₁, hXY_disj⟩)
            hBY₁
            (fun u hu v hv ↦ by
              rcases hu with hu | hu
              · exact heAB u hu v hv
              · exact fun hadj ↦ heBU v hv u (hX₁_sub hu) hadj.symm)
            (fun u hu v hv ↦ by
              rcases hu with hu | hu
              · exact heAU u hu v (hY₁_sub hv)
              · exact hXY_no u hu v hv)
            (fun u hu v hv ↦ heBU u hu v (hY₁_sub hv))
            hwA₁ hwB₀
        refine ⟨S₁ ∪ S₂, X₁ ∪ X₂, Y₂,
          Set.union_subset hS₁_sub (hS₂_sub.trans hY₁_sub), ?_, ?_, ?_, ?_, hwB_rec,
          hS_step hS₂_card⟩
        · rw [Set.disjoint_union_left]
          refine ⟨?_, hXY₂_disj⟩
          have hY₂_sub : Y₂ ⊆ Y₁ := by
            have : Y₂ ⊆ Y₁ \ S₂ := hXY₂_union ▸ Set.subset_union_right
            exact this.trans Set.sdiff_subset
          exact hXY_disj.mono_right hY₂_sub
        · have hX₁_disj_S₂ : Disjoint X₁ S₂ := hXY_disj.mono_right hS₂_sub
          have hX₂Y₂ : X₂ ∪ Y₂ = Y₁ \ S₂ := hXY₂_union
          ext v
          constructor
          · rintro ((hv | hv) | hv)
            · have hvU : v ∈ U \ S₁ := hXY_union ▸ Or.inl hv
              exact ⟨hvU.left, fun hmem ↦ by
                rcases hmem with hS₁ | hS₂
                · exact hvU.right hS₁
                · exact (Set.disjoint_left.mp hX₁_disj_S₂) hv hS₂⟩
            · have hvY₁ : v ∈ Y₁ \ S₂ := hX₂Y₂ ▸ Or.inl hv
              have hvU : v ∈ U \ S₁ := hXY_union ▸ Or.inr hvY₁.left
              exact ⟨hvU.left, fun hmem ↦ by
                rcases hmem with hS₁ | hS₂
                · exact hvU.right hS₁
                · exact hvY₁.right hS₂⟩
            · have hvY₁ : v ∈ Y₁ \ S₂ := hX₂Y₂ ▸ Or.inr hv
              have hvU : v ∈ U \ S₁ := hXY_union ▸ Or.inr hvY₁.left
              exact ⟨hvU.left, fun hmem ↦ by
                rcases hmem with hS₁ | hS₂
                · exact hvU.right hS₁
                · exact hvY₁.right hS₂⟩
          · rintro ⟨hvU, hvS⟩
            have hvUS₁ : v ∈ U \ S₁ := ⟨hvU, fun h ↦ hvS (Or.inl h)⟩
            rw [← hXY_union] at hvUS₁
            rcases hvUS₁ with hvX₁ | hvY₁
            · exact Or.inl (Or.inl hvX₁)
            · have hvY₁S₂ : v ∈ Y₁ \ S₂ := ⟨hvY₁, fun h ↦ hvS (Or.inr h)⟩
              rw [← hX₂Y₂] at hvY₁S₂
              rcases hvY₁S₂ with hvX₂ | hvY₂
              · exact Or.inl (Or.inr hvX₂)
              · exact Or.inr hvY₂
        · simpa only [Set.union_assoc] using he_rec
        · simpa only [Set.union_assoc] using hwA_rec
      · -- Case 2: absorb `X₁` into `B₀` and recurse on `U₁ = Y₁`
        have hwB₁ : vertexWeightSum w (B₀ ∪ X₁) ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ := by
          rw [vertexWeightSum_union_of_disjoint hBX₁]
          linarith
        obtain ⟨S₂, X₂, Y₂, hS₂_sub, hXY₂_disj, hXY₂_union, he_rec, hwA_rec, hwB_rec, hS₂_card⟩ :=
          ih Y₁.ncard hY₁_lt Y₁ A₀ (B₀ ∪ X₁) rfl
            (Set.disjoint_union_right.mpr ⟨hAB, hAX₁⟩)
            hAY₁
            (Set.disjoint_union_left.mpr ⟨hBY₁, hXY_disj⟩)
            (fun u hu v hv ↦ by
              rcases hv with hv | hv
              · exact heAB u hu v hv
              · exact heAU u hu v (hX₁_sub hv))
            (fun u hu v hv ↦ heAU u hu v (hY₁_sub hv))
            (fun u hu v hv ↦ by
              rcases hu with hu | hu
              · exact heBU u hu v (hY₁_sub hv)
              · exact hXY_no u hu v hv)
            hwA₀ hwB₁
        refine ⟨S₁ ∪ S₂, X₂, X₁ ∪ Y₂,
          Set.union_subset hS₁_sub (hS₂_sub.trans hY₁_sub), ?_, ?_, ?_, hwA_rec, ?_,
          hS_step hS₂_card⟩
        · rw [Set.disjoint_union_right]
          have hX₂_sub : X₂ ⊆ Y₁ := by
            have : X₂ ⊆ Y₁ \ S₂ := hXY₂_union ▸ Set.subset_union_left
            exact this.trans Set.sdiff_subset
          exact ⟨hXY_disj.symm.mono_left hX₂_sub, hXY₂_disj⟩
        · have hX₁_disj_S₂ : Disjoint X₁ S₂ := hXY_disj.mono_right hS₂_sub
          have hX₂Y₂ : X₂ ∪ Y₂ = Y₁ \ S₂ := hXY₂_union
          ext v
          constructor
          · rintro (hv | hv | hv)
            · have hvY₁ : v ∈ Y₁ \ S₂ := hX₂Y₂ ▸ Or.inl hv
              have hvU : v ∈ U \ S₁ := hXY_union ▸ Or.inr hvY₁.left
              exact ⟨hvU.left, fun hmem ↦ by
                rcases hmem with hS₁ | hS₂
                · exact hvU.right hS₁
                · exact hvY₁.right hS₂⟩
            · have hvU : v ∈ U \ S₁ := hXY_union ▸ Or.inl hv
              exact ⟨hvU.left, fun hmem ↦ by
                rcases hmem with hS₁ | hS₂
                · exact hvU.right hS₁
                · exact (Set.disjoint_left.mp hX₁_disj_S₂) hv hS₂⟩
            · have hvY₁ : v ∈ Y₁ \ S₂ := hX₂Y₂ ▸ Or.inr hv
              have hvU : v ∈ U \ S₁ := hXY_union ▸ Or.inr hvY₁.left
              exact ⟨hvU.left, fun hmem ↦ by
                rcases hmem with hS₁ | hS₂
                · exact hvU.right hS₁
                · exact hvY₁.right hS₂⟩
          · rintro ⟨hvU, hvS⟩
            have hvUS₁ : v ∈ U \ S₁ := ⟨hvU, fun h ↦ hvS (Or.inl h)⟩
            rw [← hXY_union] at hvUS₁
            rcases hvUS₁ with hvX₁ | hvY₁
            · exact Or.inr (Or.inl hvX₁)
            · have hvY₁S₂ : v ∈ Y₁ \ S₂ := ⟨hvY₁, fun h ↦ hvS (Or.inr h)⟩
              rw [← hX₂Y₂] at hvY₁S₂
              rcases hvY₁S₂ with hvX₂ | hvY₂
              · exact Or.inl hvX₂
              · exact Or.inr (Or.inr hvY₂)
        · simpa only [Set.union_assoc] using he_rec
        · simpa only [Set.union_assoc] using hwB_rec

/-- **Weighted $\frac{1}{2}$-bipartition from hereditary unweighted $\frac{2}{3}$-separators**
(`lem:bs_bg_weighted_reduction`): if every induced subgraph `G[U]` admits a balanced separator of
size at most `C * √|U|` (`C ≥ 0`), then for any nonnegative vertex weight function `w` there exists
a weighted $\frac{1}{2}$-bipartition separator `(S, A, B)` of `(G, w)` with
`|S| ≤ min |V| ((11 / 2) * C * √|V|)`. -/
theorem exists_isWeightedBipartitionSeparator_of_hereditary_balanced {V : Type*} [Finite V]
    {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {C : ℝ} (hC : 0 ≤ C)
    (hsep : ∀ U : Set V, ∃ S_U : Set U,
      IsBalancedSeparator (G.induce U) S_U ∧
        (S_U.ncard : ℝ) ≤ C * Real.sqrt (Nat.card U : ℝ)) :
    ∃ S A B : Set V, IsWeightedBipartitionSeparator G w S A B ∧
      (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) ((11 / 2 : ℝ) * C * Real.sqrt (Nat.card V : ℝ)) := by
  have hw0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * vertexWeightSum w Set.univ :=
    mul_nonneg (by norm_num) (vertexWeightSum_nonneg hw Set.univ)
  obtain ⟨S, A, B, _, hAB_disj, hAB_union, hno, hwA, hwB, hS_card⟩ :=
    exists_weighted_bipartition_step_of_hereditary_balanced hw hC hsep
      (Set.univ : Set V).ncard Set.univ ∅ ∅ rfl
      disjoint_bot_left disjoint_bot_left disjoint_bot_left
      (by simp) (by simp) (by simp)
      (by rw [vertexWeightSum_empty]; exact hw0) (by rw [vertexWeightSum_empty]; exact hw0)
  have huniv_compl : Set.univ \ S = Sᶜ := by ext v; simp
  have hS_le_V : (S.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
    have h1 : S.ncard ≤ Nat.card V := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
    exact_mod_cast h1
  rw [Set.ncard_univ] at hS_card
  refine ⟨S, A, B, ⟨hAB_disj, huniv_compl ▸ hAB_union, ?_, ?_, ?_⟩, le_min hS_le_V ?_⟩
  · simpa using hno
  · simpa using hwA
  · simpa using hwB
  · exact hS_card

end WeightedReduction

/-! ### 3. The Gilbert–Hutchinson–Tarjan Bounded-Genus Separator Theorem -/

section GilbertHutchinsonTarjan

/-- **Gilbert–Hutchinson–Tarjan bounded-genus separator theorem** (explicit-constant form,
`thm:bs_bg_gilbert_hutchinson_tarjan`(1)): every finite `n`-vertex simple graph `G` with
`G.graphGenus ≤ g` and nonnegative vertex weight function `w : V → ℝ` admits a weighted
$\frac{1}{2}$-bipartition separator `(S, A, B)` satisfying
`|S| ≤ min n (1040 * √((g + 1) * n))`, and moreover `|S| ≤ min n (1040 * √(g * n))` if `g ≥ 1`. -/
theorem exists_isWeightedBipartitionSeparator_of_graphGenus_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} (hg : G.graphGenus ≤ g)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ S A B : Set V, IsWeightedBipartitionSeparator G w S A B ∧
      (S.ncard : ℝ) ≤
        min (Nat.card V : ℝ) (1040 * Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ))) ∧
      (1 ≤ g →
        (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) (1040 * Real.sqrt ((g : ℝ) * (Nat.card V : ℝ)))) := by
  let h : ℕ := genusMinorThreshold g
  have hh5 : 5 ≤ h := five_le_genusMinorThreshold g
  have hh3 : 3 ≤ h := by omega
  have hfree : ¬ IsMinor (completeGraph (Fin h)) G :=
    not_isMinor_completeGraph_genusMinorThreshold hg
  have hsep : ∀ U : Set V, ∃ S_U : Set U,
      IsBalancedSeparator (G.induce U) S_U ∧
        (S_U.ncard : ℝ) ≤ (21 * (h : ℝ)) * Real.sqrt (Nat.card U : ℝ) := by
    intro U
    have hfreeU : ¬ IsMinor (completeGraph (Fin h)) (G.induce U) :=
      fun hmin ↦ hfree (hmin.trans (isMinor_induce G U))
    obtain ⟨S_U, hbal, hcard⟩ :=
      exists_isBalancedSeparator_of_not_isMinor_completeGraph hh3 hfreeU
    exact ⟨S_U, hbal, hcard.trans (min_le_right _ _)⟩
  obtain ⟨S, A, B, hsep_w, hS_card⟩ :=
    exists_isWeightedBipartitionSeparator_of_hereditary_balanced hw (by positivity) hsep
  have hS_le_n : (S.ncard : ℝ) ≤ (Nat.card V : ℝ) := hS_card.trans (min_le_left _ _)
  have hS_le_h : (S.ncard : ℝ) ≤ (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
    have h1 := hS_card.trans (min_le_right _ _)
    linarith
  have hn0 : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
  have hsqrt_n0 : (0 : ℝ) ≤ Real.sqrt (Nat.card V : ℝ) := Real.sqrt_nonneg _
  refine ⟨S, A, B, hsep_w, le_min hS_le_n ?_, fun hg1 ↦ le_min hS_le_n ?_⟩
  · have hh_le : (h : ℝ) ≤ 9 * Real.sqrt ((g : ℝ) + 1) :=
      genusMinorThreshold_le_nine_mul_sqrt_add_one g
    have hmul : (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) ≤
        (2079 / 2 : ℝ) * (Real.sqrt ((g : ℝ) + 1) * Real.sqrt (Nat.card V : ℝ)) := by
      have h1 : (231 / 2 : ℝ) * (h : ℝ) ≤ (231 / 2 : ℝ) * (9 * Real.sqrt ((g : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hh_le (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_n0
      linarith
    have hsqrt_prod :
        Real.sqrt ((g : ℝ) + 1) * Real.sqrt (Nat.card V : ℝ) =
          Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ)) :=
      (Real.sqrt_mul (by positivity) (Nat.card V : ℝ)).symm
    rw [hsqrt_prod] at hmul
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ)) :=
      Real.sqrt_nonneg _
    linarith
  · have hh_le : (h : ℝ) ≤ 9 * Real.sqrt (g : ℝ) := genusMinorThreshold_le_nine_mul_sqrt hg1
    have hmul : (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) ≤
        (2079 / 2 : ℝ) * (Real.sqrt (g : ℝ) * Real.sqrt (Nat.card V : ℝ)) := by
      have h1 : (231 / 2 : ℝ) * (h : ℝ) ≤ (231 / 2 : ℝ) * (9 * Real.sqrt (g : ℝ)) :=
        mul_le_mul_of_nonneg_left hh_le (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_n0
      linarith
    have hsqrt_prod :
        Real.sqrt (g : ℝ) * Real.sqrt (Nat.card V : ℝ) =
          Real.sqrt ((g : ℝ) * (Nat.card V : ℝ)) :=
      (Real.sqrt_mul (Nat.cast_nonneg g) (Nat.card V : ℝ)).symm
    rw [hsqrt_prod] at hmul
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt ((g : ℝ) * (Nat.card V : ℝ)) := Real.sqrt_nonneg _
    linarith

/-- **Gilbert–Hutchinson–Tarjan bounded-genus separator theorem** (asymptotic $O(\cdot)$ form,
`thm:bs_bg_gilbert_hutchinson_tarjan`(2)): there exists an absolute constant `C > 0` (explicitly
`C = 1040`) bounding the weighted $\frac{1}{2}$-bipartition separator size by `C * √((g + 1) * n)`
for all `g : ℕ`, and by `C * √(g * n)` whenever `g ≥ 1`. -/
theorem gilbertHutchinsonTarjan_boundedGenus_separator.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V),
        G.graphGenus ≤ g →
        ∀ (w : V → ℝ), (∀ v, 0 ≤ w v) →
          ∃ S A B : Set V, IsWeightedBipartitionSeparator G w S A B ∧
            (S.ncard : ℝ) ≤ C * Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ)) ∧
            (1 ≤ g → (S.ncard : ℝ) ≤ C * Real.sqrt ((g : ℝ) * (Nat.card V : ℝ))) := by
  refine ⟨1040, by norm_num, fun g V _ G hg w hw ↦ ?_⟩
  obtain ⟨S, A, B, hsep, h1, h2⟩ :=
    exists_isWeightedBipartitionSeparator_of_graphGenus_le hg hw
  exact ⟨S, A, B, hsep, h1.trans (min_le_right _ _), fun hg1 ↦ (h2 hg1).trans (min_le_right _ _)⟩

/-- Every finite simple graph admitting an orientable closed 2-cell surface embedding of genus at
most `g` has combinatorial orientable genus `G.graphGenus ≤ g`. -/
theorem graphGenus_le_of_hasOrientableEmbedding {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : ℕ} (hG : G.HasOrientableEmbedding g) : G.graphGenus ≤ g := by
  obtain ⟨Φ, _, _⟩ := (G.hasOrientableEmbedding_iff g).mp hG
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · exact (graphGenus_eq_zero_of_isEmpty_dart ⟨fun d ↦ d.adj.ne (Subsingleton.elim _ _)⟩).le.trans
      (Nat.zero_le g)
  · have hconn : G.Connected := Φ.graph_connected
    have horient_eq : G.orientableGenus = (G.graphGenus : ℕ∞) :=
      orientableGenus_eq_graphGenus hconn
    have horient_le : G.orientableGenus ≤ (g : ℕ∞) :=
      (G.orientableGenus_le_iff g).mpr hG
    rw [horient_eq] at horient_le
    exact_mod_cast horient_le

/-- **Closed 2-cell surface-embedding formulation** (`cor:bs_bg_surface_embedding`, via
`HasOrientableEmbedding`): every finite `n`-vertex simple graph admitting an orientable closed
2-cell embedding of genus at most `g` has a weighted $\frac{1}{2}$-bipartition separator of size
at most `min n (1040 * √((g + 1) * n))` (and `min n (1040 * √(g * n))` if `g ≥ 1`). -/
theorem exists_isWeightedBipartitionSeparator_of_hasOrientableEmbedding {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} (hG : G.HasOrientableEmbedding g)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ S A B : Set V, IsWeightedBipartitionSeparator G w S A B ∧
      (S.ncard : ℝ) ≤
        min (Nat.card V : ℝ) (1040 * Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ))) ∧
      (1 ≤ g →
        (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) (1040 * Real.sqrt ((g : ℝ) * (Nat.card V : ℝ)))) :=
  exists_isWeightedBipartitionSeparator_of_graphGenus_le
    (graphGenus_le_of_hasOrientableEmbedding hG) hw

/-- **Closed 2-cell surface-embedding formulation** (`cor:bs_bg_surface_embedding`, via
`orientableGenus ≤ g`): every finite `n`-vertex simple graph with `G.orientableGenus ≤ g` has a
weighted $\frac{1}{2}$-bipartition separator of size at most `min n (1040 * √((g + 1) * n))`
(and `min n (1040 * √(g * n))` if `g ≥ 1`). -/
theorem exists_isWeightedBipartitionSeparator_of_orientableGenus_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} (hG : G.orientableGenus ≤ (g : ℕ∞))
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ S A B : Set V, IsWeightedBipartitionSeparator G w S A B ∧
      (S.ncard : ℝ) ≤
        min (Nat.card V : ℝ) (1040 * Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ))) ∧
      (1 ≤ g →
        (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) (1040 * Real.sqrt ((g : ℝ) * (Nat.card V : ℝ)))) :=
  exists_isWeightedBipartitionSeparator_of_hasOrientableEmbedding
    ((G.orientableGenus_le_iff g).mp hG) hw

/-- **Closed 2-cell surface-embedding formulation** (`cor:bs_bg_surface_embedding`, from an
explicit orientable closed 2-cell embedding `Φ` of genus at most `g`). -/
theorem exists_isWeightedBipartitionSeparator_of_surfaceEmbedding {V : Type*} {G : SimpleGraph V}
    {g : ℕ} (Φ : G.SurfaceEmbedding) (ho : Φ.IsOrientable) (hg : Φ.genus ≤ g)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    have : Finite V := Φ.finite_vertex
    ∃ S A B : Set V, IsWeightedBipartitionSeparator G w S A B ∧
      (S.ncard : ℝ) ≤
        min (Nat.card V : ℝ) (1040 * Real.sqrt (((g : ℝ) + 1) * (Nat.card V : ℝ))) ∧
      (1 ≤ g →
        (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) (1040 * Real.sqrt ((g : ℝ) * (Nat.card V : ℝ)))) := by
  have : Finite V := Φ.finite_vertex
  exact exists_isWeightedBipartitionSeparator_of_hasOrientableEmbedding
    (G.hasOrientableEmbedding_of_surfaceEmbedding Φ ho hg) hw

end GilbertHutchinsonTarjan

/-! ### 4. Non-Vacuity Witnesses and Sharpness -/

section Witnesses

/-- The 4-cycle `cycleGraph 4` has combinatorial orientable genus `0`
(`prop:bs_bg_witnesses`(1)). -/
theorem graphGenus_cycleGraph_four : (cycleGraph 4).graphGenus = 0 :=
  Nat.eq_zero_of_le_zero
    ((graphGenus_le_of_le (le_top : cycleGraph 4 ≤ (⊤ : SimpleGraph (Fin 4)))).trans
      graphGenus_top_fin_four.le)

/-- **Planar non-vacuity witness on $C_4$** (`prop:bs_bg_witnesses`(1)): under unit weights,
`S = {0, 2}`, `A = {1}`, `B = {3}` is a weighted $\frac{1}{2}$-bipartition separator of
`cycleGraph 4` with `|S| = 2 ≤ 1040 * √4`. -/
theorem isWeightedBipartitionSeparator_cycleGraph_four :
    let S : Set (Fin 4) := {0, 2}
    let A : Set (Fin 4) := {1}
    let B : Set (Fin 4) := {3}
    IsWeightedBipartitionSeparator (cycleGraph 4) (fun _ ↦ 1) S A B ∧
      (S.ncard : ℝ) = 2 ∧ (S.ncard : ℝ) ≤ 1040 * Real.sqrt 4 := by
  intro S A B
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    decide
  have hunion : A ∪ B = Sᶜ := by
    ext x
    fin_cases x <;> decide
  have hno : ∀ u ∈ A, ∀ v ∈ B, ¬ (cycleGraph 4).Adj u v := by
    decide
  have hwA : vertexWeightSum (fun _ : Fin 4 ↦ (1 : ℝ)) A ≤
      (1 / 2 : ℝ) * vertexWeightSum (fun _ : Fin 4 ↦ (1 : ℝ)) Set.univ := by
    dsimp only [A]
    rw [vertexWeightSum_singleton, vertexWeightSum_univ]
    norm_num
  have hwB : vertexWeightSum (fun _ : Fin 4 ↦ (1 : ℝ)) B ≤
      (1 / 2 : ℝ) * vertexWeightSum (fun _ : Fin 4 ↦ (1 : ℝ)) Set.univ := by
    dsimp only [B]
    rw [vertexWeightSum_singleton, vertexWeightSum_univ]
    norm_num
  have hS_ncard : S.ncard = 2 := by
    have hcoe : (S : Set (Fin 4)) = (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext x; simp [S]
    rw [hcoe, Set.ncard_coe_finset]
    decide
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨hdisj, hunion, hno, hwA, hwB⟩, ?_, ?_⟩
  · simp [hS_ncard]
  · rw [hS_ncard, hsqrt4]
    norm_num

/-- **Toroidal non-vacuity witness on $K_7$** (`prop:bs_bg_witnesses`(2)):
`(completeGraph (Fin 7)).graphGenus = 1`, and under unit weights, `S = {0, 1, 2, 3}`,
`A = {4, 5, 6}`, `B = ∅` is a weighted $\frac{1}{2}$-bipartition separator with
`|S| = 4 ≤ 1040 * √(1 * 7)`. -/
theorem isWeightedBipartitionSeparator_completeGraph_seven :
    (completeGraph (Fin 7)).graphGenus = 1 ∧
      let S : Set (Fin 7) := {0, 1, 2, 3}
      let A : Set (Fin 7) := {4, 5, 6}
      let B : Set (Fin 7) := ∅
      IsWeightedBipartitionSeparator (completeGraph (Fin 7)) (fun _ ↦ 1) S A B ∧
        (S.ncard : ℝ) = 4 ∧ (S.ncard : ℝ) ≤ 1040 * Real.sqrt (1 * 7) := by
  refine ⟨graphGenus_top_fin_seven, ?_⟩
  intro S A B
  have hdisj : Disjoint A B := disjoint_bot_right
  have hunion : A ∪ B = Sᶜ := by
    ext x
    fin_cases x <;> decide
  have hno : ∀ u ∈ A, ∀ v ∈ B, ¬ (completeGraph (Fin 7)).Adj u v := fun _ _ _ hv ↦ by cases hv
  have hwA : vertexWeightSum (fun _ : Fin 7 ↦ (1 : ℝ)) A ≤
      (1 / 2 : ℝ) * vertexWeightSum (fun _ : Fin 7 ↦ (1 : ℝ)) Set.univ := by
    have hA_fin : (Set.toFinite A).toFinset = {4, 5, 6} := by
      ext x
      simp [A]
    simp only [vertexWeightSum_def, hA_fin, Set.toFinite_toFinset]
    norm_num
  have hwB : vertexWeightSum (fun _ : Fin 7 ↦ (1 : ℝ)) B ≤
      (1 / 2 : ℝ) * vertexWeightSum (fun _ : Fin 7 ↦ (1 : ℝ)) Set.univ := by
    simp only [B, vertexWeightSum_empty, vertexWeightSum_univ]
    norm_num
  have hS_ncard : S.ncard = 4 := by
    have hcoe : (S : Set (Fin 7)) = (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
      ext x; simp [S]
    rw [hcoe, Set.ncard_coe_finset]
    decide
  have hsqrt : (4 : ℝ) ≤ 1040 * Real.sqrt (1 * 7) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 * 7) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine ⟨⟨hdisj, hunion, hno, hwA, hwB⟩, ?_, ?_⟩
  · simp [hS_ncard]
  · simpa [hS_ncard] using hsqrt

/-- **Sharpness on complete graphs** (`prop:bs_bg_witnesses`(3)): for every `n : ℕ`, every
weighted $\frac{1}{2}$-bipartition separator `(S, A, B)` of `completeGraph (Fin n)` under unit
weights satisfies `n / 2 ≤ |S|`. -/
theorem card_ge_half_of_isWeightedBipartitionSeparator_completeGraph (n : ℕ)
    {S A B : Set (Fin n)}
    (hsep : IsWeightedBipartitionSeparator (completeGraph (Fin n)) (fun _ ↦ 1) S A B) :
    (n : ℝ) / 2 ≤ (S.ncard : ℝ) := by
  have hAB_empty : A = ∅ ∨ B = ∅ := by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne.left
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne.right
    have hne_ab : a ≠ b := fun heq ↦ (Set.disjoint_left.mp hsep.disjoint_parts) ha (heq ▸ hb)
    exact hsep.no_edges ha hb hne_ab
  have hhalf_weight : ∀ {P : Set (Fin n)}, P = Sᶜ →
      vertexWeightSum (fun _ : Fin n ↦ (1 : ℝ)) P ≤
        (1 / 2 : ℝ) * vertexWeightSum (fun _ : Fin n ↦ (1 : ℝ)) Set.univ →
      (n : ℝ) / 2 ≤ (S.ncard : ℝ) := by
    intro P hPSc hwP
    have hw_eq : vertexWeightSum (fun _ : Fin n ↦ (1 : ℝ)) P = (P.ncard : ℝ) := by
      simp [vertexWeightSum_def, ← Set.ncard_eq_toFinset_card]
    have huniv_eq : vertexWeightSum (fun _ : Fin n ↦ (1 : ℝ)) Set.univ = (n : ℝ) := by
      simp [vertexWeightSum_univ]
    have hP_card : (P.ncard : ℝ) ≤ (n : ℝ) / 2 := by linarith
    have hadd : S.ncard + P.ncard = n := by
      rw [hPSc, Set.ncard_add_ncard_compl S, Nat.card_fin]
    have haddR : (S.ncard : ℝ) + (P.ncard : ℝ) = (n : ℝ) := by exact_mod_cast hadd
    linarith
  rcases hAB_empty with rfl | rfl
  · exact hhalf_weight (by simpa using hsep.union_eq_compl) hsep.weight_right_le
  · exact hhalf_weight (by simpa using hsep.union_eq_compl) hsep.weight_left_le

/-- **Sharpness of bounded genus** (`prop:bs_bg_witnesses`(3)): no uniform `O(√n)` weighted
$\frac{1}{2}$-bipartition separator bound holds over all finite simple graphs without a genus
bound. -/
theorem not_exists_uniform_sqrt_weightedBipartitionSeparator :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ∃ S A B : Set (Fin n),
      IsWeightedBipartitionSeparator (completeGraph (Fin n)) (fun _ ↦ 1) S A B ∧
        (S.ncard : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
  rintro ⟨C, hC⟩
  let m : ℕ := max 1 (Nat.ceil (2 * C + 1))
  let n : ℕ := m * m
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmC : 2 * C + 1 ≤ (m : ℝ) := by
    have h1 : 2 * C + 1 ≤ (Nat.ceil (2 * C + 1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * C + 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  obtain ⟨S, A, B, hsep, hle⟩ := hC n
  have hge := card_ge_half_of_isWeightedBipartitionSeparator_completeGraph n hsep
  have hsqrt : Real.sqrt (n : ℝ) = (m : ℝ) := by
    have hn_eq : (n : ℝ) = (m : ℝ) * (m : ℝ) := by push_cast [n]; rfl
    rw [hn_eq, Real.sqrt_mul_self (Nat.cast_nonneg m)]
  rw [hsqrt] at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlt : C * (m : ℝ) < (n : ℝ) / 2 := by
    have hn_eq : (n : ℝ) = (m : ℝ) * (m : ℝ) := by push_cast [n]; rfl
    rw [hn_eq]
    nlinarith
  linarith

end Witnesses

end PaperLib.SimpleGraph
