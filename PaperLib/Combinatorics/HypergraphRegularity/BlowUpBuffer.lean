module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up Lemma: Buffer Selection, Scale Partition, and Parameter Calculus

This module develops the combinatorial and analytic infrastructure for the proof of
`SimpleGraph.blow_up_lemma`:

1. **Uniformity counting**: bad-vertex bounds and small-cluster forcing for `ε`-uniform pairs
   with lower-bounded edge density.
2. **Scale-tower partition**: pigeonhole gap separating small and large clusters for arbitrary
   unequal cluster sizes, together with universal small-cluster neighborhoods.
3. **Graph distance balls and buffer selection**: greedy extraction of distance-2 disjoint-neighbor
   subsets and globally distance-4 independent buffer sets with bounded cross-cluster neighborhood
   load.
4. **Equal-fiber padding and elementary bounds**: reduction to exact cluster-fiber equality,
   rational Chernoff/Bernoulli bounds (avoiding `Real.exp`/`Real.log`), decay-with-deletions
   tracking, and explicit non-circular parameter bounds.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Uniformity and Minimum-Degree Counting -/

section UniformCounting

variable {α : Type*}

private lemma blowUp_card_interedges_eq_sum [DecidableEq α] [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (s t : Finset α) :
    #(G.interedges s t) = ∑ a ∈ s, #(G.neighborFinset a ∩ t) := by
  have h1 : #(G.interedges s t) = ∑ a ∈ s, #(t.filter (G.Adj a)) := by
    simp only [SimpleGraph.interedges, Rel.interedges, card_filter]
    rw [sum_product]
  rw [h1]
  refine sum_congr rfl fun a _ ↦ congrArg card ?_
  ext b
  simp only [mem_filter, mem_inter, mem_neighborFinset, and_comm]

/-- A nonempty pair `(s, t)` where every vertex in `s` has at least `δ * #t` neighbors in `t` has
edge density at least `δ`. -/
theorem blowUp_le_edgeDensity [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {δ : ℝ} {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hdeg : ∀ a ∈ s, δ * (#t : ℝ) ≤ (#(G.neighborFinset a ∩ t) : ℝ)) :
    δ ≤ (G.edgeDensity s t : ℝ) := by
  have hpos : (0 : ℝ) < (#s : ℝ) * (#t : ℝ) :=
    mul_pos (Nat.cast_pos.2 hs.card_pos) (Nat.cast_pos.2 ht.card_pos)
  rw [edgeDensity_def]
  push_cast
  rw [le_div_iff₀ hpos, blowUp_card_interedges_eq_sum]
  push_cast
  calc
    δ * ((#s : ℝ) * (#t : ℝ)) = ∑ _a ∈ s, δ * (#t : ℝ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ s, (#(G.neighborFinset a ∩ t) : ℝ) := sum_le_sum fun a ha ↦ hdeg a ha

/-- In an `ε`-uniform pair `(s, t)` of edge density at least `δ`, any subset `t' ⊆ t` of size at
least `ε * #t` has fewer than `ε * #s` vertices in `s` with fewer than `(δ - ε) * #t'` neighbors
in `t'`. -/
theorem blowUp_card_bad_lt [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {ε δ : ℝ} {s t t' : Finset α}
    (hunif : G.IsUniform ε s t) (hdens : δ ≤ (G.edgeDensity s t : ℝ))
    (hs : s.Nonempty) (ht : t.Nonempty)
    (ht' : t' ⊆ t) (hcard : (#t : ℝ) * ε ≤ (#t' : ℝ)) :
    (#(s.filter fun a ↦ (#(G.neighborFinset a ∩ t') : ℝ) < (δ - ε) * (#t' : ℝ)) : ℝ) <
      (#s : ℝ) * ε := by
  set bad := s.filter fun a ↦ (#(G.neighborFinset a ∩ t') : ℝ) < (δ - ε) * (#t' : ℝ)
  by_contra! hge
  have hε : 0 < ε := hunif.pos
  have hbad_pos : (0 : ℝ) < (#bad : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 hs.card_pos) hε) hge
  have hbad_ne : bad.Nonempty := card_pos.1 (Nat.cast_pos.1 hbad_pos)
  have ht'_pos : (0 : ℝ) < (#t' : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 ht.card_pos) hε) hcard
  have hlt := hunif (filter_subset _ _) ht' hge hcard
  have hsum : ∑ a ∈ bad, (#(G.neighborFinset a ∩ t') : ℝ) <
      (#bad : ℝ) * ((δ - ε) * (#t' : ℝ)) := by
    calc
      ∑ a ∈ bad, (#(G.neighborFinset a ∩ t') : ℝ) < ∑ _a ∈ bad, (δ - ε) * (#t' : ℝ) :=
        sum_lt_sum_of_nonempty hbad_ne fun a ha ↦ (mem_filter.1 ha).2
      _ = (#bad : ℝ) * ((δ - ε) * (#t' : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hd_lt : (G.edgeDensity bad t' : ℝ) < δ - ε := by
    rw [edgeDensity_def]
    push_cast
    rw [div_lt_iff₀ (mul_pos hbad_pos ht'_pos), blowUp_card_interedges_eq_sum]
    push_cast
    linarith
  have hdiff : ε < (G.edgeDensity s t : ℝ) - (G.edgeDensity bad t' : ℝ) := by linarith
  have habs : ε < |(G.edgeDensity bad t' : ℝ) - (G.edgeDensity s t : ℝ)| := by
    rw [abs_sub_comm]
    exact lt_of_lt_of_le hdiff (le_abs_self _)
  linarith

/-- If `(s, t)` is `ε`-uniform of edge density at least `δ > ε` and `#s * ε ≤ 1`, then every vertex
`a ∈ s` has fewer than `#t * ε` non-neighbors in `t`. -/
theorem blowUp_card_nonneighbors_lt [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {ε δ : ℝ}
    {s t : Finset α} (hunif : G.IsUniform ε s t) (hdens : δ ≤ (G.edgeDensity s t : ℝ))
    (hεδ : ε < δ) (hs : (#s : ℝ) * ε ≤ 1) {a : α} (ha : a ∈ s) :
    (#(t \ G.neighborFinset a) : ℝ) < (#t : ℝ) * ε := by
  by_contra! hge
  have hlt := hunif (singleton_subset_iff.2 ha) sdiff_subset (by simpa using hs) hge
  have hzero : G.edgeDensity {a} (t \ G.neighborFinset a) = 0 := by
    have hinter : G.interedges {a} (t \ G.neighborFinset a) = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_singleton, mem_sdiff, mem_neighborFinset, notMem_empty,
        iff_false]
      rintro ⟨rfl, ⟨_, hna⟩, hadj⟩
      exact hna hadj
    simp [edgeDensity_def, hinter]
  have hd_nn : (0 : ℝ) ≤ (G.edgeDensity s t : ℝ) := by
    exact_mod_cast G.edgeDensity_nonneg s t
  rw [hzero, Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hd_nn] at hlt
  linarith

/-- If `(s, t)` is `ε`-uniform of edge density at least `δ > ε` with `#s * ε ≤ 1` and `#t * ε ≤ 1`,
then every vertex in `s` is adjacent to every vertex in `t`. -/
theorem blowUp_isCompleteBetween_of_small {G : SimpleGraph α} [DecidableRel G.Adj] {ε δ : ℝ}
    {s t : Finset α} (hunif : G.IsUniform ε s t) (hdens : δ ≤ (G.edgeDensity s t : ℝ))
    (hεδ : ε < δ) (hs : (#s : ℝ) * ε ≤ 1) (ht : (#t : ℝ) * ε ≤ 1) :
    ∀ a ∈ s, ∀ b ∈ t, G.Adj a b := by
  classical
  intro a ha b hb
  by_contra hab
  have hlt := hunif (singleton_subset_iff.2 ha) (singleton_subset_iff.2 hb)
    (by simpa using hs) (by simpa using ht)
  have hzero : G.edgeDensity {a} {b} = 0 := by
    have hinter : G.interedges {a} {b} = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, rfl, hadj⟩
      exact hab hadj
    simp [edgeDensity_def, hinter]
  have hd_nn : (0 : ℝ) ≤ (G.edgeDensity s t : ℝ) := by
    exact_mod_cast G.edgeDensity_nonneg s t
  rw [hzero, Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hd_nn] at hlt
  linarith

end UniformCounting

/-! ### Section 2: Scale-Tower Gap and Small-Cluster Neighborhoods -/

section ScaleGap

/-- Pigeonhole scale-tower gap: for `r` natural numbers `n : Fin r → ℕ` and step `C ≥ 1`,
there exists `k ≤ r` such that no `n i` falls in `[C ^ k * N₀, C ^ (k + 1) * N₀)`. -/
theorem blowUp_exists_scale_gap (r N₀ C : ℕ) (hC : 1 ≤ C) (n : Fin r → ℕ) :
    ∃ k ≤ r, ∀ i : Fin r, n i < C ^ k * N₀ ∨ C ^ (k + 1) * N₀ ≤ n i := by
  classical
  let hit : Finset ℕ := (Finset.range (r + 1)).filter fun k ↦
    ∃ i : Fin r, C ^ k * N₀ ≤ n i ∧ n i < C ^ (k + 1) * N₀
  have hcard_le : #hit ≤ r := by
    let pick : ℕ → Option (Fin r) := fun k ↦
      if h : ∃ i : Fin r, C ^ k * N₀ ≤ n i ∧ n i < C ^ (k + 1) * N₀
      then some h.choose else none
    have hinj : Set.InjOn pick (hit : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (mem_filter.1 hk₁).2
      have h2 := (mem_filter.1 hk₂).2
      simp only [pick, dite_eq_left h1, dite_eq_left h2, Option.some.injEq] at heq
      have hb1 := h1.choose_spec
      have hb2 := h2.choose_spec
      rw [← heq] at hb2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : C ^ (k₁ + 1) ≤ C ^ k₂ := Nat.pow_le_pow_right hC hlt
        have hmul : C ^ (k₁ + 1) * N₀ ≤ C ^ k₂ * N₀ := Nat.mul_le_mul_right N₀ hpow
        omega
      · have hpow : C ^ (k₂ + 1) ≤ C ^ k₁ := Nat.pow_le_pow_right hC hgt
        have hmul : C ^ (k₂ + 1) * N₀ ≤ C ^ k₁ * N₀ := Nat.mul_le_mul_right N₀ hpow
        omega
    have hsub : hit.image pick ⊆ (Finset.univ : Finset (Fin r)).image some := by
      intro x hx
      rcases mem_image.1 hx with ⟨k, hk, rfl⟩
      have h1 := (mem_filter.1 hk).2
      simp only [pick, dite_eq_left h1, mem_image, mem_univ, true_and]
      exact ⟨h1.choose, rfl⟩
    calc
      #hit = #(hit.image pick) := (card_image_of_injOn hinj).symm
      _ ≤ #((Finset.univ : Finset (Fin r)).image some) := card_le_card hsub
      _ ≤ #(Finset.univ : Finset (Fin r)) := card_image_le
      _ = r := by simp
  have hlt : #hit < #(Finset.range (r + 1)) := by
    rw [card_range]
    omega
  obtain ⟨k, hk_range, hk_not⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk_range), fun i ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  exact hk_not (mem_filter.2 ⟨hk_range, i, hnot.1, hnot.2⟩)

/-- Bound on non-universal vertices in a cluster `V j` relative to all small clusters
`#(V i) < M`. -/
theorem blowUp_card_sdiff_universal_le {α : Type*} [DecidableEq α] [Fintype α]
    {r M : ℕ} {ε δ : ℝ} (R : SimpleGraph (Fin r)) [DecidableRel R.Adj]
    (G : SimpleGraph α) [DecidableRel G.Adj] (V : Fin r → Finset α)
    (hε0 : 0 < ε) (hεδ : ε < δ) (hMε : (M : ℝ) * ε ≤ 1)
    (hunif : ∀ i j : Fin r, R.Adj i j → G.IsUniform ε (V i) (V j))
    (hdegL : ∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i,
      δ * (#(V j) : ℝ) ≤ (#(G.neighborFinset a ∩ V j) : ℝ))
    (j : Fin r) :
    let U := (V j).filter fun b ↦
      ∀ i : Fin r, #(V i) < M → R.Adj i j → ∀ a ∈ V i, G.Adj a b
    (#(V j \ U) : ℝ) ≤ (r : ℝ) * (M : ℝ) * ε * (#(V j) : ℝ) := by
  intro U
  rcases (V j).eq_empty_or_nonempty with hVj_emp | hVj_ne
  · have : V j \ U = ∅ := by simp [hVj_emp]
    rw [this, card_empty, hVj_emp, card_empty]
    simp
  let smallAdj : Finset (Fin r) := Finset.univ.filter fun i ↦ #(V i) < M ∧ R.Adj i j
  have hsub : V j \ U ⊆
      smallAdj.biUnion fun i ↦ (V i).biUnion fun a ↦ V j \ G.neighborFinset a := by
    intro b hb
    rcases mem_sdiff.1 hb with ⟨hbV, hbnotU⟩
    have hnot : ¬ ∀ i : Fin r, #(V i) < M → R.Adj i j → ∀ a ∈ V i, G.Adj a b := fun h ↦
      hbnotU (mem_filter.2 ⟨hbV, h⟩)
    push Not at hnot
    rcases hnot with ⟨i, hiM, hij, a, haV, hnab⟩
    exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ i, hiM, hij⟩,
      mem_biUnion.2 ⟨a, haV, mem_sdiff.2 ⟨hbV, by simp [mem_neighborFinset, hnab]⟩⟩⟩
  have hcard_le : (#(V j \ U) : ℝ) ≤
      ∑ i ∈ smallAdj, ∑ a ∈ V i, (#(V j \ G.neighborFinset a) : ℝ) := by
    have hnat : #(V j \ U) ≤ ∑ i ∈ smallAdj, ∑ a ∈ V i, #(V j \ G.neighborFinset a) :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
    exact_mod_cast hnat
  have hterm : ∀ i ∈ smallAdj,
      ∑ a ∈ V i, (#(V j \ G.neighborFinset a) : ℝ) ≤ (M : ℝ) * ε * (#(V j) : ℝ) := by
    intro i hi
    rcases (mem_filter.1 hi).2 with ⟨hiM, hij⟩
    rcases (V i).eq_empty_or_nonempty with hVi_emp | hVi_ne
    · rw [hVi_emp, sum_empty]; positivity
    have hdens : δ ≤ (G.edgeDensity (V i) (V j) : ℝ) :=
      blowUp_le_edgeDensity hVi_ne hVj_ne (hdegL i j hij)
    have hViε : (#(V i) : ℝ) * ε ≤ 1 := by
      have hle : (#(V i) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hiM.le
      nlinarith
    have hsum_le : ∑ a ∈ V i, (#(V j \ G.neighborFinset a) : ℝ) ≤
        (#(V i) : ℝ) * ((#(V j) : ℝ) * ε) := by
      calc
        ∑ a ∈ V i, (#(V j \ G.neighborFinset a) : ℝ)
            ≤ ∑ _a ∈ V i, (#(V j) : ℝ) * ε :=
          sum_le_sum fun a ha ↦ (blowUp_card_nonneighbors_lt (hunif i j hij) hdens hεδ hViε ha).le
        _ = (#(V i) : ℝ) * ((#(V j) : ℝ) * ε) := by rw [sum_const, nsmul_eq_mul]
    have hle : (#(V i) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hiM.le
    have hmul : (#(V i) : ℝ) * ((#(V j) : ℝ) * ε) ≤ (M : ℝ) * ((#(V j) : ℝ) * ε) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    linarith
  calc
    (#(V j \ U) : ℝ) ≤ ∑ i ∈ smallAdj, ∑ a ∈ V i, (#(V j \ G.neighborFinset a) : ℝ) := hcard_le
    _ ≤ ∑ _i ∈ smallAdj, (M : ℝ) * ε * (#(V j) : ℝ) := sum_le_sum hterm
    _ = (#smallAdj : ℝ) * ((M : ℝ) * ε * (#(V j) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * ((M : ℝ) * ε * (#(V j) : ℝ)) := by
      have hsr : (#smallAdj : ℝ) ≤ (r : ℝ) := by
        have := card_le_univ smallAdj
        simpa using (Nat.cast_le (α := ℝ).2 this)
      exact mul_le_mul_of_nonneg_right hsr (by positivity)
    _ = (r : ℝ) * (M : ℝ) * ε * (#(V j) : ℝ) := by ring

/-- Vertices in cluster `j` having a neighbor in some small cluster (`#(X i) < M`) number at most
`r * Δ * M`. -/
theorem blowUp_card_touch_le {β : Type*} [Fintype β] {r Δ M : ℕ}
    (H : SimpleGraph β) [DecidableRel H.Adj] (c : β → Fin r)
    (hΔ : ∀ u : β, H.degree u ≤ Δ) (n : Fin r → ℕ)
    (hn : ∀ i : Fin r, #{u : β | c u = i} = n i) (j : Fin r) :
    #{x : β | c x = j ∧ ∃ u : β, H.Adj x u ∧ n (c u) < M} ≤ r * Δ * M := by
  classical
  let small : Finset (Fin r) := Finset.univ.filter fun i ↦ n i < M
  have hsub : ({x : β | c x = j ∧ ∃ u : β, H.Adj x u ∧ n (c u) < M} : Finset β) ⊆
      small.biUnion fun i ↦
        ({u : β | c u = i} : Finset β).biUnion (fun u ↦ H.neighborFinset u) := by
    intro x hx
    rcases (mem_filter.1 hx).2 with ⟨_, u, hxu, huM⟩
    exact mem_biUnion.2 ⟨c u, mem_filter.2 ⟨mem_univ _, huM⟩,
      mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, rfl⟩, (mem_neighborFinset H u x).2 hxu.symm⟩⟩
  calc
    #{x : β | c x = j ∧ ∃ u : β, H.Adj x u ∧ n (c u) < M}
        ≤ ∑ i ∈ small, ∑ u ∈ ({u : β | c u = i} : Finset β), #(H.neighborFinset u) :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
    _ ≤ ∑ i ∈ small, ∑ _u ∈ ({u : β | c u = i} : Finset β), Δ :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun u _ ↦ hΔ u
    _ = ∑ i ∈ small, n i * Δ := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_const, smul_eq_mul, hn i]
    _ ≤ ∑ _i ∈ small, M * Δ :=
      sum_le_sum fun i hi ↦ Nat.mul_le_mul_right Δ (mem_filter.1 hi).2.le
    _ = #small * (M * Δ) := by rw [sum_const, smul_eq_mul]
    _ ≤ r * (M * Δ) := Nat.mul_le_mul_right _ (by simpa using card_le_univ small)
    _ = r * Δ * M := by ring

end ScaleGap

/-! ### Section 3: Distance Balls, Disjoint-Neighbor Extraction, and Buffer Selection -/

section DistanceAndBuffer

variable {β : Type*} [Fintype β]

/-- Greedy extraction of `k` vertices from `S` whose `H`-neighborhoods are pairwise disjoint. -/
theorem blowUp_exists_disj_nbhd_subset {Δ : ℕ} (H : SimpleGraph β) [DecidableRel H.Adj]
    (hΔ : ∀ u : β, H.degree u ≤ Δ) (k : ℕ) (S : Finset β)
    (hS : k * (Δ ^ 2 + 1) ≤ #S + Δ ^ 2) :
    ∃ S' ⊆ S, #S' = k ∧
      ∀ x ∈ S', ∀ y ∈ S', x ≠ y → Disjoint (H.neighborFinset x) (H.neighborFinset y) := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun _ h ↦ False.elim (notMem_empty _ h)⟩
  | succ k ih =>
    have hSne : S.Nonempty := card_pos.1 (by nlinarith)
    obtain ⟨x, hxS⟩ := hSne
    let ball : Finset β := insert x ((H.neighborFinset x).biUnion (fun v ↦ H.neighborFinset v))
    have hball_card : #ball ≤ Δ ^ 2 + 1 := by
      calc
        #ball ≤ #((H.neighborFinset x).biUnion (fun v ↦ H.neighborFinset v)) + 1 :=
          card_insert_le _ _
        _ ≤ (∑ v ∈ H.neighborFinset x, #(H.neighborFinset v)) + 1 :=
          Nat.add_le_add_right card_biUnion_le 1
        _ ≤ (∑ _v ∈ H.neighborFinset x, Δ) + 1 :=
          Nat.add_le_add_right (sum_le_sum fun v _ ↦ hΔ v) 1
        _ = H.degree x * Δ + 1 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
        _ ≤ Δ * Δ + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right Δ (hΔ x)) 1
        _ = Δ ^ 2 + 1 := by ring
    have hrem : k * (Δ ^ 2 + 1) ≤ #(S \ ball) + Δ ^ 2 := by
      have hsd : #S ≤ #(S \ ball) + #ball := card_le_card_sdiff_add_card
      nlinarith
    obtain ⟨S', hS'sub, hS'card, hS'disj⟩ := ih (S \ ball) hrem
    have hxnotS' : x ∉ S' := fun hx ↦
      (mem_sdiff.1 (hS'sub hx)).2 (mem_insert_self x _)
    have hxdisj : ∀ y ∈ S', Disjoint (H.neighborFinset x) (H.neighborFinset y) := by
      intro y hy
      rw [Finset.disjoint_left]
      intro w hwx hwy
      have hynot : y ∉ ball := (mem_sdiff.1 (hS'sub hy)).2
      exact hynot (mem_insert_of_mem (mem_biUnion.2 ⟨w, hwx,
        (mem_neighborFinset H w y).2 ((mem_neighborFinset H y w).1 hwy).symm⟩))
    refine ⟨insert x S', insert_subset hxS (hS'sub.trans sdiff_subset),
      by rw [card_insert_of_notMem hxnotS', hS'card], ?_⟩
    intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact hxdisj b hb'
    · exact (hxdisj a ha').symm
    · exact hS'disj a ha' b hb' hab

private def blowUpStep [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    (A : Finset β) : Finset β :=
  A ∪ A.biUnion (fun u ↦ H.neighborFinset u)

private def blowUpBall3 [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    (u : β) : Finset β :=
  blowUpStep H (blowUpStep H (blowUpStep H {u}))

private lemma card_blowUpStep_le [DecidableEq β] {Δ : ℕ} (H : SimpleGraph β) [DecidableRel H.Adj]
    (hΔ : ∀ u : β, H.degree u ≤ Δ) (A : Finset β) :
    #(blowUpStep H A) ≤ (Δ + 1) * #A := by
  calc
    #(blowUpStep H A) ≤ #A + #(A.biUnion (fun u ↦ H.neighborFinset u)) := card_union_le _ _
    _ ≤ #A + ∑ a ∈ A, #(H.neighborFinset a) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #A + ∑ _a ∈ A, Δ := Nat.add_le_add_left (sum_le_sum fun a _ ↦ hΔ a) _
    _ = #A + #A * Δ := by rw [sum_const, smul_eq_mul]
    _ = (Δ + 1) * #A := by ring

private lemma card_blowUpBall3_le [DecidableEq β] {Δ : ℕ} (H : SimpleGraph β) [DecidableRel H.Adj]
    (hΔ : ∀ u : β, H.degree u ≤ Δ) (u : β) :
    #(blowUpBall3 H u) ≤ (Δ + 1) ^ 3 := by
  have h1 := card_blowUpStep_le H hΔ {u}
  have h2 := card_blowUpStep_le H hΔ (blowUpStep H {u})
  have h3 := card_blowUpStep_le H hΔ (blowUpStep H (blowUpStep H {u}))
  rw [card_singleton, mul_one] at h1
  calc
    #(blowUpBall3 H u) ≤ (Δ + 1) * #(blowUpStep H (blowUpStep H {u})) := h3
    _ ≤ (Δ + 1) * ((Δ + 1) * #(blowUpStep H {u})) := Nat.mul_le_mul_left _ h2
    _ ≤ (Δ + 1) * ((Δ + 1) * (Δ + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = (Δ + 1) ^ 3 := by ring

private lemma self_mem_blowUpBall3 [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    (u : β) : u ∈ blowUpBall3 H u :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton_self u)))

private lemma mem_blowUpBall3_of_adj [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    {u v : β} (h : H.Adj u v) : v ∈ blowUpBall3 H u :=
  mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_biUnion.2 ⟨u, mem_singleton_self u, (mem_neighborFinset H u v).2 h⟩)))

private lemma mem_blowUpBall3_of_path2 [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    {u w v : β} (h1 : H.Adj u w) (h2 : H.Adj w v) : v ∈ blowUpBall3 H u :=
  mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨w,
    mem_union_right _ (mem_biUnion.2 ⟨u, mem_singleton_self u, (mem_neighborFinset H u w).2 h1⟩),
    (mem_neighborFinset H w v).2 h2⟩))

private lemma mem_blowUpBall3_of_path3 [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    {u w₁ w₂ v : β} (h1 : H.Adj u w₁) (h2 : H.Adj w₁ w₂) (h3 : H.Adj w₂ v) :
    v ∈ blowUpBall3 H u :=
  mem_union_right _ (mem_biUnion.2 ⟨w₂,
    mem_union_right _ (mem_biUnion.2 ⟨w₁,
      mem_union_right _ (mem_biUnion.2 ⟨u, mem_singleton_self u, (mem_neighborFinset H u w₁).2 h1⟩),
      (mem_neighborFinset H w₁ w₂).2 h2⟩),
    (mem_neighborFinset H w₂ v).2 h3⟩)

private lemma mem_blowUpBall3_symm [DecidableEq β] (H : SimpleGraph β) [DecidableRel H.Adj]
    {u v : β} (h : v ∈ blowUpBall3 H u) : u ∈ blowUpBall3 H v := by
  have hstep : ∀ (A : Finset β) (x : β), x ∈ blowUpStep H A ↔ x ∈ A ∨ ∃ y ∈ A, H.Adj y x := by
    intro A x
    simp only [blowUpStep, mem_union, mem_biUnion, mem_neighborFinset]
  rw [blowUpBall3, hstep] at h
  rcases h with h | ⟨w₂, hw₂, hw₂v⟩
  · rw [hstep] at h
    rcases h with h | ⟨w₁, hw₁, hw₁v⟩
    · rw [hstep] at h
      rcases h with h | ⟨w₀, hw₀, hw₀v⟩
      · rw [mem_singleton.1 h]; exact self_mem_blowUpBall3 H u
      · rw [mem_singleton.1 hw₀] at hw₀v; exact mem_blowUpBall3_of_adj H hw₀v.symm
    · rw [hstep] at hw₁
      rcases hw₁ with hw₁ | ⟨w₀, hw₀, hw₀w₁⟩
      · rw [mem_singleton.1 hw₁] at hw₁v; exact mem_blowUpBall3_of_adj H hw₁v.symm
      · rw [mem_singleton.1 hw₀] at hw₀w₁
        exact mem_blowUpBall3_of_path2 H hw₁v.symm hw₀w₁.symm
  · rw [hstep] at hw₂
    rcases hw₂ with hw₂ | ⟨w₁, hw₁, hw₁w₂⟩
    · rw [hstep] at hw₂
      rcases hw₂ with hw₂ | ⟨w₀, hw₀, hw₀w₂⟩
      · rw [mem_singleton.1 hw₂] at hw₂v; exact mem_blowUpBall3_of_adj H hw₂v.symm
      · rw [mem_singleton.1 hw₀] at hw₀w₂
        exact mem_blowUpBall3_of_path2 H hw₂v.symm hw₀w₂.symm
    · rw [hstep] at hw₁
      rcases hw₁ with hw₁ | ⟨w₀, hw₀, hw₀w₁⟩
      · rw [mem_singleton.1 hw₁] at hw₁w₂
        exact mem_blowUpBall3_of_path2 H hw₂v.symm hw₁w₂.symm
      · rw [mem_singleton.1 hw₀] at hw₀w₁
        exact mem_blowUpBall3_of_path3 H hw₂v.symm hw₁w₂.symm hw₀w₁.symm

private lemma exists_ball3_indep_subset [DecidableEq β] {Δ : ℕ} (H : SimpleGraph β)
    [DecidableRel H.Adj] (hΔ : ∀ u : β, H.degree u ≤ Δ) (m : ℕ) (A : Finset β)
    (hA : m * (Δ + 1) ^ 3 ≤ #A + (Δ + 1) ^ 3 - 1) :
    ∃ B ⊆ A, #B = m ∧ ∀ u ∈ B, ∀ v ∈ B, u ≠ v → v ∉ blowUpBall3 H u := by
  induction m generalizing A with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun _ h ↦ False.elim (notMem_empty _ h)⟩
  | succ m ih =>
    have hD : 1 ≤ (Δ + 1) ^ 3 := Nat.one_le_pow 3 (Δ + 1) (Nat.succ_pos Δ)
    have hmul : (m + 1) * (Δ + 1) ^ 3 = m * (Δ + 1) ^ 3 + (Δ + 1) ^ 3 := by ring
    have hAne : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨x, hxA⟩ := hAne
    have hrem : m * (Δ + 1) ^ 3 ≤ #(A \ blowUpBall3 H x) + (Δ + 1) ^ 3 - 1 := by
      have hsd : #A ≤ #(A \ blowUpBall3 H x) + #(blowUpBall3 H x) := card_le_card_sdiff_add_card
      have hb := card_blowUpBall3_le H hΔ x
      omega
    obtain ⟨B, hBsub, hBcard, hBindep⟩ := ih (A \ blowUpBall3 H x) hrem
    have hxnotB : x ∉ B := fun hx ↦
      (mem_sdiff.1 (hBsub hx)).2 (self_mem_blowUpBall3 H x)
    refine ⟨insert x B, insert_subset hxA (hBsub.trans sdiff_subset),
      by rw [card_insert_of_notMem hxnotB, hBcard], ?_⟩
    intro u hu v hv huv
    rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hv with rfl | hv'
    · exact absurd rfl huv
    · exact (mem_sdiff.1 (hBsub hv')).2
    · exact fun hmem ↦ (mem_sdiff.1 (hBsub hu')).2 (mem_blowUpBall3_symm H hmem)
    · exact hBindep u hu' v hv' huv

/-- Global distance-4 independent buffer selection across arbitrary unequal large clusters.
For each `i ∈ Large`, produces `B i ⊆ {u | c u = i} \ Touch i` of exact cardinality
`⌊α * n i⌋₊`, such that distinct buffer vertices have pairwise distance at least `4` in `H`,
and every cluster `j : Fin r` contains at most `4 * r ^ 2 * Δ ^ 2 * α * n j` neighbors of
buffer vertices. -/
theorem blowUp_exists_buffer {r Δ : ℕ} (hr : 1 ≤ r)
    (H : SimpleGraph β) [DecidableRel H.Adj] (c : β → Fin r)
    (hΔ : ∀ u : β, H.degree u ≤ Δ) (n : Fin r → ℕ)
    (hn : ∀ i : Fin r, #{u : β | c u = i} = n i)
    (Large : Finset (Fin r)) (Touch : Fin r → Finset β)
    (hTouch : ∀ i ∈ Large, (#(Touch i) : ℝ) ≤ (1 / 8 : ℝ) * (n i : ℝ))
    {α : ℝ} (hα0 : 0 < α) (hα_buf : 8 * (r : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) * α ≤ 1) :
    ∃ B : Fin r → Finset β,
      (∀ i : Fin r, i ∉ Large → B i = ∅) ∧
      (∀ i ∈ Large, B i ⊆ ({u : β | c u = i} : Finset β) ∧ Disjoint (B i) (Touch i) ∧
        #(B i) = Nat.floor (α * (n i : ℝ))) ∧
      (∀ i j : Fin r, ∀ b₁ ∈ B i, ∀ b₂ ∈ B j, b₁ ≠ b₂ →
        ¬ H.Adj b₁ b₂ ∧
        Disjoint (H.neighborFinset b₁) (H.neighborFinset b₂) ∧
        ∀ w₁ ∈ H.neighborFinset b₁, ∀ w₂ ∈ H.neighborFinset b₂, ¬ H.Adj w₁ w₂) ∧
      (∀ j : Fin r,
        (#({u : β | c u = j ∧ ∃ i ∈ Large, ∃ b ∈ B i, H.Adj u b} : Finset β) : ℝ) ≤
          4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * α * (n j : ℝ)) := by
  classical
  let X : Fin r → Finset β := fun i ↦ {u : β | c u = i}
  let Good : Fin r → Finset β := fun i ↦
    (X i).filter fun x ↦ x ∉ Touch i ∧
      ∀ y ∈ H.neighborFinset x, (n i : ℝ) ≤ 4 * (r : ℝ) * (Δ : ℝ) * (n (c y) : ℝ)
  have hGood_card : ∀ i ∈ Large, (5 / 8 : ℝ) * (n i : ℝ) ≤ (#(Good i) : ℝ) := by
    intro i hiL
    let SmallFor : Finset (Fin r) :=
      Finset.univ.filter fun j ↦ 4 * (r : ℝ) * (Δ : ℝ) * (n j : ℝ) < (n i : ℝ)
    let BadNbr : Finset β := SmallFor.biUnion fun j ↦ (X j).biUnion (fun y ↦ H.neighborFinset y)
    have hsub : X i \ Good i ⊆ Touch i ∪ BadNbr := by
      intro x hx
      rcases mem_sdiff.1 hx with ⟨hxX, hxnotG⟩
      by_cases hxT : x ∈ Touch i
      · exact mem_union_left _ hxT
      · refine mem_union_right _ ?_
        have hnot : ¬ ∀ y ∈ H.neighborFinset x, (n i : ℝ) ≤ 4 * (r : ℝ) * (Δ : ℝ) * (n (c y) : ℝ) :=
          fun h ↦ hxnotG (mem_filter.2 ⟨hxX, hxT, h⟩)
        push Not at hnot
        rcases hnot with ⟨y, hyx, hlt⟩
        exact mem_biUnion.2 ⟨c y, mem_filter.2 ⟨mem_univ _, hlt⟩,
          mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, rfl⟩,
            (mem_neighborFinset H y x).2 ((mem_neighborFinset H x y).1 hyx).symm⟩⟩
    have hBad_card : (#BadNbr : ℝ) ≤ (1 / 4 : ℝ) * (n i : ℝ) := by
      have hnat : #BadNbr ≤ ∑ j ∈ SmallFor, n j * Δ := by
        calc
          #BadNbr ≤ ∑ j ∈ SmallFor, ∑ y ∈ X j, #(H.neighborFinset y) :=
            card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le)
          _ ≤ ∑ j ∈ SmallFor, ∑ _y ∈ X j, Δ :=
            sum_le_sum fun _ _ ↦ sum_le_sum fun y _ ↦ hΔ y
          _ = ∑ j ∈ SmallFor, n j * Δ := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_const, smul_eq_mul, hn j]
      have hreal : (#BadNbr : ℝ) ≤ ∑ j ∈ SmallFor, (n j : ℝ) * (Δ : ℝ) := by exact_mod_cast hnat
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
      have hterm : ∀ j ∈ SmallFor, (n j : ℝ) * (Δ : ℝ) ≤ (n i : ℝ) / (4 * (r : ℝ)) := by
        intro j hj
        have hlt := (mem_filter.1 hj).2
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc
        (#BadNbr : ℝ) ≤ ∑ _j ∈ SmallFor, (n i : ℝ) / (4 * (r : ℝ)) :=
          hreal.trans (sum_le_sum hterm)
        _ = (#SmallFor : ℝ) * ((n i : ℝ) / (4 * (r : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) * ((n i : ℝ) / (4 * (r : ℝ))) := by
          have hsr : (#SmallFor : ℝ) ≤ (r : ℝ) := by
            simpa using (Nat.cast_le (α := ℝ).2 (card_le_univ SmallFor))
          exact mul_le_mul_of_nonneg_right hsr (by positivity)
        _ = (1 / 4 : ℝ) * (n i : ℝ) := by field_simp [hr_pos.ne']
    have hdiff_le : (#(X i \ Good i) : ℝ) ≤ (#(Touch i) : ℝ) + (#BadNbr : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hsplit : (#(Good i) : ℝ) + (#(X i \ Good i) : ℝ) = (n i : ℝ) := by
      have hnat : #(X i \ Good i) + #(Good i) = #(X i) :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      rw [hn i] at hnat
      have hnat' : #(Good i) + #(X i \ Good i) = n i := by omega
      exact_mod_cast hnat'
    linarith [hTouch i hiL]
  have hbuild : ∀ S : Finset (Fin r), S ⊆ Large →
      ∃ B : Fin r → Finset β,
        (∀ i : Fin r, i ∉ S → B i = ∅) ∧
        (∀ i ∈ S, B i ⊆ Good i ∧ #(B i) = Nat.floor (α * (n i : ℝ))) ∧
        (∀ i j : Fin r, ∀ b₁ ∈ B i, ∀ b₂ ∈ B j, b₁ ≠ b₂ → b₂ ∉ blowUpBall3 H b₁) := by
    intro S
    induction hcardS : #S using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hSL
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨fun _ ↦ ∅, fun _ _ ↦ rfl, fun _ h ↦ False.elim (notMem_empty _ h),
          fun _ _ _ h ↦ False.elim (notMem_empty _ h)⟩
      obtain ⟨i₀, hi₀S, hi₀max⟩ := exists_max_image S n hSne
      have hcard_er : #(S.erase i₀) < k := by
        rw [card_erase_of_mem hi₀S, ← hcardS]; exact Nat.pred_lt (card_pos.2 hSne).ne'
      obtain ⟨B₀, hB₀out, hB₀in, hB₀ind⟩ :=
        ih #(S.erase i₀) hcard_er (S.erase i₀) rfl ((erase_subset _ _).trans hSL)
      let prev : Finset β := (S.erase i₀).biUnion B₀
      let forb : Finset β := prev.biUnion (blowUpBall3 H)
      have hprev_card : (#prev : ℝ) ≤ (r : ℝ) * α * (n i₀ : ℝ) := by
        have hnat : #prev ≤ ∑ j ∈ S.erase i₀, #(B₀ j) := card_biUnion_le
        have hreal : (#prev : ℝ) ≤ ∑ j ∈ S.erase i₀, (#(B₀ j) : ℝ) := by exact_mod_cast hnat
        calc
          (#prev : ℝ) ≤ ∑ j ∈ S.erase i₀, α * (n i₀ : ℝ) := by
            refine hreal.trans (sum_le_sum fun j hj ↦ ?_)
            rw [(hB₀in j hj).2]
            have hfl : (Nat.floor (α * (n j : ℝ)) : ℝ) ≤ α * (n j : ℝ) :=
              Nat.floor_le (by positivity)
            have hnj : (n j : ℝ) ≤ (n i₀ : ℝ) := by
              exact_mod_cast hi₀max j (mem_of_mem_erase hj)
            nlinarith
          _ = (#(S.erase i₀) : ℝ) * (α * (n i₀ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (r : ℝ) * (α * (n i₀ : ℝ)) := by
            have hsr : (#(S.erase i₀) : ℝ) ≤ (r : ℝ) := by
              simpa using (Nat.cast_le (α := ℝ).2 (card_le_univ (S.erase i₀)))
            exact mul_le_mul_of_nonneg_right hsr (by positivity)
          _ = (r : ℝ) * α * (n i₀ : ℝ) := by ring
      have hforb_card : (#forb : ℝ) ≤ (1 / 8 : ℝ) * (n i₀ : ℝ) := by
        have hnat : #forb ≤ #prev * (Δ + 1) ^ 3 := by
          calc
            #forb ≤ ∑ u ∈ prev, #(blowUpBall3 H u) := card_biUnion_le
            _ ≤ ∑ _u ∈ prev, (Δ + 1) ^ 3 := sum_le_sum fun u _ ↦ card_blowUpBall3_le H hΔ u
            _ = #prev * (Δ + 1) ^ 3 := by rw [sum_const, smul_eq_mul]
        have hreal : (#forb : ℝ) ≤ (#prev : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hmul : (#prev : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) ≤
            ((r : ℝ) * α * (n i₀ : ℝ)) * (((Δ + 1) ^ 3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hprev_card (by positivity)
        have hcoeff : ((r : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) * α) ≤ (1 / 8 : ℝ) := by linarith
        have hni0 : (0 : ℝ) ≤ (n i₀ : ℝ) := Nat.cast_nonneg _
        nlinarith
      have havail_card : (1 / 2 : ℝ) * (n i₀ : ℝ) ≤ (#(Good i₀ \ forb) : ℝ) := by
        have hsd : (#(Good i₀) : ℝ) ≤ (#(Good i₀ \ forb) : ℝ) + (#forb : ℝ) := by
          exact_mod_cast card_le_card_sdiff_add_card
        linarith [hGood_card i₀ (hSL hi₀S)]
      let m := Nat.floor (α * (n i₀ : ℝ))
      have hm_cond : m * (Δ + 1) ^ 3 ≤ #(Good i₀ \ forb) + (Δ + 1) ^ 3 - 1 := by
        have hD : 1 ≤ (Δ + 1) ^ 3 := Nat.one_le_pow 3 (Δ + 1) (Nat.succ_pos Δ)
        have hm_real : (m : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) ≤ (#(Good i₀ \ forb) : ℝ) := by
          have hmle : (m : ℝ) ≤ α * (n i₀ : ℝ) := Nat.floor_le (by positivity)
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hDα : (((Δ + 1) ^ 3 : ℕ) : ℝ) * α ≤ (1 / 8 : ℝ) := by nlinarith
          have hni0 : (0 : ℝ) ≤ (n i₀ : ℝ) := Nat.cast_nonneg _
          have h1 : (m : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) ≤
              (α * (n i₀ : ℝ)) * (((Δ + 1) ^ 3 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmle (by positivity)
          nlinarith
        have hm_nat : m * (Δ + 1) ^ 3 ≤ #(Good i₀ \ forb) := by exact_mod_cast hm_real
        omega
      obtain ⟨Bi₀, hBi₀sub, hBi₀card, hBi₀ind⟩ :=
        exists_ball3_indep_subset H hΔ m (Good i₀ \ forb) hm_cond
      let B : Fin r → Finset β := Function.update B₀ i₀ Bi₀
      refine ⟨B, ?_, ?_, ?_⟩
      · intro i hiS
        have hne : i ≠ i₀ := fun h ↦ hiS (h ▸ hi₀S)
        simp only [B, Function.update_of_ne hne]
        exact hB₀out i (fun h ↦ hiS (mem_of_mem_erase h))
      · intro i hiS
        by_cases h : i = i₀
        · rcases h with rfl
          simp only [B, Function.update_self]
          exact ⟨hBi₀sub.trans sdiff_subset, hBi₀card⟩
        · simp only [B, Function.update_of_ne h]
          exact hB₀in i (mem_erase.2 ⟨h, hiS⟩)
      · intro i j b₁ hb₁ b₂ hb₂ hne
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · subst hi; subst hj
          simp only [B, Function.update_self] at hb₁ hb₂
          exact hBi₀ind b₁ hb₁ b₂ hb₂ hne
        · rw [hi] at hb₁
          simp only [B, Function.update_self, Function.update_of_ne hj] at hb₁ hb₂
          have hjS : j ∈ S.erase i₀ := by
            by_contra hnot; rw [hB₀out j hnot] at hb₂; exact notMem_empty _ hb₂
          have hb₂prev : b₂ ∈ prev := mem_biUnion.2 ⟨j, hjS, hb₂⟩
          exact fun hmem ↦ (mem_sdiff.1 (hBi₀sub hb₁)).2
            (mem_biUnion.2 ⟨b₂, hb₂prev, mem_blowUpBall3_symm H hmem⟩)
        · rw [hj] at hb₂
          simp only [B, Function.update_self, Function.update_of_ne hi] at hb₁ hb₂
          have hiS : i ∈ S.erase i₀ := by
            by_contra hnot; rw [hB₀out i hnot] at hb₁; exact notMem_empty _ hb₁
          have hb₁prev : b₁ ∈ prev := mem_biUnion.2 ⟨i, hiS, hb₁⟩
          exact fun hmem ↦ (mem_sdiff.1 (hBi₀sub hb₂)).2
            (mem_biUnion.2 ⟨b₁, hb₁prev, hmem⟩)
        · simp only [B, Function.update_of_ne hi, Function.update_of_ne hj] at hb₁ hb₂
          exact hB₀ind i j b₁ hb₁ b₂ hb₂ hne
  obtain ⟨B, hBout, hBin, hBind⟩ := hbuild Large Subset.rfl
  refine ⟨B, hBout, ?_, ?_, ?_⟩
  · intro i hiL
    refine ⟨(hBin i hiL).1.trans (filter_subset _ _), ?_, (hBin i hiL).2⟩
    rw [Finset.disjoint_left]
    intro b hb
    exact (mem_filter.1 ((hBin i hiL).1 hb)).2.1
  · intro i j b₁ hb₁ b₂ hb₂ hne
    have hnot3 := hBind i j b₁ hb₁ b₂ hb₂ hne
    refine ⟨fun hadj ↦ hnot3 (mem_blowUpBall3_of_adj H hadj), ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hnot3 (mem_blowUpBall3_of_path2 H ((mem_neighborFinset H b₁ w).1 hw₁)
        ((mem_neighborFinset H b₂ w).1 hw₂).symm)
    · intro w₁ hw₁ w₂ hw₂ hadj
      exact hnot3 (mem_blowUpBall3_of_path3 H ((mem_neighborFinset H b₁ w₁).1 hw₁)
        hadj ((mem_neighborFinset H b₂ w₂).1 hw₂).symm)
  · intro j
    let BigFor : Finset (Fin r) :=
      Large.filter fun i ↦ (n i : ℝ) ≤ 4 * (r : ℝ) * (Δ : ℝ) * (n j : ℝ)
    have hsub : ({u : β | c u = j ∧ ∃ i ∈ Large, ∃ b ∈ B i, H.Adj u b} : Finset β) ⊆
        BigFor.biUnion fun i ↦ (B i).biUnion (fun b ↦ H.neighborFinset b) := by
      intro u hu
      rcases (mem_filter.1 hu).2 with ⟨hcu, i, hiL, b, hbB, hub⟩
      have hbG := (mem_filter.1 ((hBin i hiL).1 hbB)).2.2 u
        ((mem_neighborFinset H b u).2 hub.symm)
      rw [hcu] at hbG
      exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨hiL, hbG⟩,
        mem_biUnion.2 ⟨b, hbB, (mem_neighborFinset H b u).2 hub.symm⟩⟩
    have hnat : #({u : β | c u = j ∧ ∃ i ∈ Large, ∃ b ∈ B i, H.Adj u b} : Finset β) ≤
        ∑ i ∈ BigFor, #(B i) * Δ := by
      calc
        #({u : β | c u = j ∧ ∃ i ∈ Large, ∃ b ∈ B i, H.Adj u b} : Finset β)
            ≤ ∑ i ∈ BigFor, ∑ b ∈ B i, #(H.neighborFinset b) :=
          (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
        _ ≤ ∑ i ∈ BigFor, ∑ _b ∈ B i, Δ :=
          sum_le_sum fun _ _ ↦ sum_le_sum fun b _ ↦ hΔ b
        _ = ∑ i ∈ BigFor, #(B i) * Δ := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_const, smul_eq_mul]
    have hreal : (#({u : β | c u = j ∧ ∃ i ∈ Large, ∃ b ∈ B i, H.Adj u b} : Finset β) : ℝ) ≤
        ∑ i ∈ BigFor, (#(B i) : ℝ) * (Δ : ℝ) := by exact_mod_cast hnat
    have hterm : ∀ i ∈ BigFor,
        (#(B i) : ℝ) * (Δ : ℝ) ≤ 4 * (r : ℝ) * (Δ : ℝ) ^ 2 * α * (n j : ℝ) := by
      intro i hi
      rcases mem_filter.1 hi with ⟨hiL, hni⟩
      rw [(hBin i hiL).2]
      have hfl : (Nat.floor (α * (n i : ℝ)) : ℝ) ≤ α * (n i : ℝ) := Nat.floor_le (by positivity)
      have h1 : (Nat.floor (α * (n i : ℝ)) : ℝ) * (Δ : ℝ) ≤ (α * (n i : ℝ)) * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_right hfl (by positivity)
      have h2 : (α * (n i : ℝ)) * (Δ : ℝ) ≤
          (α * (4 * (r : ℝ) * (Δ : ℝ) * (n j : ℝ))) * (Δ : ℝ) := by
        have hαΔ : 0 ≤ α * (Δ : ℝ) := by positivity
        nlinarith
      linarith
    calc
      (#({u : β | c u = j ∧ ∃ i ∈ Large, ∃ b ∈ B i, H.Adj u b} : Finset β) : ℝ)
          ≤ ∑ _i ∈ BigFor, 4 * (r : ℝ) * (Δ : ℝ) ^ 2 * α * (n j : ℝ) :=
        hreal.trans (sum_le_sum hterm)
      _ = (#BigFor : ℝ) * (4 * (r : ℝ) * (Δ : ℝ) ^ 2 * α * (n j : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (4 * (r : ℝ) * (Δ : ℝ) ^ 2 * α * (n j : ℝ)) := by
        have hsr : (#BigFor : ℝ) ≤ (r : ℝ) := by
          simpa using (Nat.cast_le (α := ℝ).2 (card_le_univ BigFor))
        exact mul_le_mul_of_nonneg_right hsr (by positivity)
      _ = 4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * α * (n j : ℝ) := by ring

end DistanceAndBuffer

/-! ### Section 4: Equal-Fiber Padding and Elementary Analytic Bounds -/

section PaddingAndArithmetic

/-- Padding reduction: any pattern graph `H` with `#{u | c u = i} ≤ #(V i)` embeds into a padded
pattern graph `H'` on a finite type with exact fiber equalities `#{u | c' u = i} = #(V i)` and
the same degree bound `Δ`, such that any cluster-respecting copy of `H'` restricts to `H`. -/
theorem blowUp_pad_equal_fibers.{u, v} {α : Type u} {β : Type v} [Fintype β]
    {r Δ : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α)
    (H : SimpleGraph β) [DecidableRel H.Adj]
    (V : Fin r → Finset α) (c : H →g R)
    (hΔ : ∀ u : β, H.degree u ≤ Δ)
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hsolve : ∀ {γ : Type v} [Fintype γ] [DecidableEq γ]
      (H' : SimpleGraph γ) [DecidableRel H'.Adj] (c' : H' →g R),
      (∀ u : γ, H'.degree u ≤ Δ) →
      (∀ i : Fin r, #{u : γ | c' u = i} = #(V i)) →
      ∃ φ : H'.Copy G, ∀ u : γ, φ u ∈ V (c' u)) :
    ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) := by
  classical
  let pad : Type v := Σ i : Fin r, ULift.{v} (Fin (#(V i) - #{u : β | c u = i}))
  let γ : Type v := β ⊕ pad
  let H' : SimpleGraph γ :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl u, Sum.inl v => H.Adj u v
        | _, _ => False
      symm := ⟨fun x y h ↦ by
        cases x <;> cases y
        · exact h.symm
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h⟩
      loopless := ⟨fun x h ↦ by
        cases x
        · exact H.loopless.irrefl _ h
        · exact False.elim h⟩ }
  let c' : H' →g R :=
    { toFun := fun x ↦ match x with
        | Sum.inl u => c u
        | Sum.inr p => p.1
      map_rel' := fun {x y} h ↦ by
        cases x <;> cases y
        · exact c.map_rel h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h }
  have hΔ' : ∀ x : γ, H'.degree x ≤ Δ := by
    intro x
    cases x with
    | inl u =>
      have hnb : H'.neighborFinset (Sum.inl u) = (H.neighborFinset u).image Sum.inl := by
        ext y
        cases y with
        | inl v =>
          simp only [H', mem_neighborFinset, mem_image]
          exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ (Sum.inl.inj hEq) ▸ ha⟩
        | inr p => simp [H', mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, hnb, card_image_of_injective _ Sum.inl_injective,
        card_neighborFinset_eq_degree]
      exact hΔ u
    | inr p =>
      have hnb : H'.neighborFinset (Sum.inr p) = ∅ := by
        ext y; cases y <;> simp [H', mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, hnb, card_empty]
      exact Nat.zero_le _
  have hcard' : ∀ i : Fin r, #{x : γ | c' x = i} = #(V i) := by
    intro i
    let L : Finset γ := ({u : β | c u = i} : Finset β).image Sum.inl
    let P : Finset γ :=
      (Finset.univ : Finset (ULift.{v} (Fin (#(V i) - #{u : β | c u = i})))).image
        fun k ↦ Sum.inr ⟨i, k⟩
    have hEq : ({x : γ | c' x = i} : Finset γ) = L ∪ P := by
      ext x
      cases x with
      | inl u =>
        simp only [L, P, c', mem_filter, mem_univ, true_and, mem_union, mem_image,
          reduceCtorEq, exists_false, or_false]
        exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ (Sum.inl.inj hvu) ▸ hv⟩
      | inr p =>
        rcases p with ⟨j, k⟩
        simp only [L, P, c', mem_filter, mem_univ, true_and, mem_union, mem_image, reduceCtorEq]
        refine ⟨fun hj ↦ ?_, ?_⟩
        · rcases hj with rfl
          exact Or.inr ⟨k, rfl⟩
        · rintro (⟨_, _, hf⟩ | ⟨k', hk'⟩)
          · exact False.elim hf
          · exact (Sigma.mk.inj (Sum.inr.inj hk')).1.symm
    have hdisj : Disjoint L P := by
      rw [Finset.disjoint_left]
      intro x hxL hxP
      rcases mem_image.1 hxL with ⟨u, _, rfl⟩
      rcases mem_image.1 hxP with ⟨k, _, hEq⟩
      exact absurd hEq (by simp)
    have hcardL : #L = #{u : β | c u = i} := card_image_of_injective _ Sum.inl_injective
    have hP_inj : Function.Injective
        (fun k : ULift.{v} (Fin (#(V i) - #{u : β | c u = i})) ↦ (Sum.inr ⟨i, k⟩ : γ)) := by
      intro k₁ k₂ h
      have h1 := Sum.inr.inj h
      exact eq_of_heq (Sigma.mk.inj h1).2
    have hcardP : #P = #(V i) - #{u : β | c u = i} := by
      rw [card_image_of_injective _ hP_inj, card_univ, Fintype.card_ulift, Fintype.card_fin]
    rw [hEq, card_union_of_disjoint hdisj, hcardL, hcardP]
    exact Nat.add_sub_of_le (hcard i)
  obtain ⟨φ', hφ'⟩ := hsolve H' c' hΔ' hcard'
  refine ⟨⟨⟨fun u ↦ φ' (Sum.inl u), fun {u v} huv ↦ φ'.toHom.map_rel huv⟩,
    fun u v h ↦ Sum.inl.inj (φ'.injective h)⟩, fun u ↦ hφ' (Sum.inl u)⟩

/-- Elementary quadratic-vs-exponential bound `s ^ 2 ≤ 2 ^ s` for `s ≥ 4`. -/
theorem blowUp_sq_le_two_pow {s : ℕ} (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left h2k _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- Elementary Bernoulli bound avoiding `Real.exp`: for `0 < q ≤ 1` and `t = ⌈2 / q⌉₊ + 1`,
`(1 - q / 2) ^ t < 1 / 2`. -/
theorem blowUp_bernoulli_half {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (1 - q / 2) ^ (Nat.ceil (2 / q) + 1) < (1 / 2 : ℝ) := by
  set t := Nat.ceil (2 / q) + 1
  have h1 : (2 : ℝ) < (t : ℝ) * (q / 2) + 1 := by
    have hceil : 2 / q ≤ (Nat.ceil (2 / q) : ℝ) := Nat.le_ceil _
    have h2 : 2 ≤ (Nat.ceil (2 / q) : ℝ) * q := (div_le_iff₀ hq0).1 hceil
    have htcast : (t : ℝ) = (Nat.ceil (2 / q) : ℝ) + 1 := by simp [t]
    rw [htcast]
    nlinarith
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (q / 2) ≤ (1 + q / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hq2 : 0 ≤ q / 2 := by linarith
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hextra : 0 ≤ (k : ℝ) * (q / 2) * (q / 2) := mul_nonneg (mul_nonneg hk hq2) hq2
      calc
        1 + ((k + 1 : ℕ) : ℝ) * (q / 2) = 1 + (k : ℝ) * (q / 2) + q / 2 := by push_cast; ring
        _ ≤ (1 + (k : ℝ) * (q / 2)) * (1 + q / 2) := by linarith
        _ ≤ (1 + q / 2) ^ k * (1 + q / 2) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + q / 2) ^ (k + 1) := by rw [pow_succ]
  have hpow_gt : (2 : ℝ) < (1 + q / 2) ^ t := lt_of_lt_of_le (by linarith) (hbern t)
  have hprod : ((1 - q / 2) * (1 + q / 2)) ^ t ≤ 1 := by
    have hnn : 0 ≤ (1 - q / 2) * (1 + q / 2) := by nlinarith
    have hle1 : (1 - q / 2) * (1 + q / 2) ≤ 1 := by nlinarith
    exact pow_le_one₀ hnn hle1
  rw [mul_pow] at hprod
  have h1m_nn : 0 ≤ (1 - q / 2) ^ t := pow_nonneg (by linarith) t
  nlinarith

/-- If a quantity starts at `a₀` and undergoes `d` multiplicative shrinkings by factor `≥ ρ`
(`0 ≤ ρ ≤ 1`) interspersed with `s` unit decrements (`≥ x - 1`), then its final value is at least
`ρ ^ d * a₀ - s`. -/
theorem blowUp_decay_sub_step {a b ρ a₀ : ℝ} {d s : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (ρ ^ d * a₀ - (s : ℝ) ≤ a → ρ * a ≤ b → ρ ^ (d + 1) * a₀ - (s : ℝ) ≤ b) ∧
    (ρ ^ d * a₀ - (s : ℝ) ≤ a → a - 1 ≤ b → ρ ^ d * a₀ - ((s + 1 : ℕ) : ℝ) ≤ b) := by
  refine ⟨fun ha hb ↦ ?_, fun ha hb ↦ ?_⟩
  · have h1 : ρ * (ρ ^ d * a₀ - (s : ℝ)) ≤ ρ * a := mul_le_mul_of_nonneg_left ha hρ0
    have h2 : ρ * (s : ℝ) ≤ (s : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg s) hρ1
    rw [pow_succ']
    linarith
  · push_cast
    linarith

private lemma blowUp_tCh_growth_aux {r tCh n : ℕ} {α : ℝ} (hα : 0 < α) (ht : 1 ≤ tCh)
    (hn1 : 32 * (tCh : ℝ) / α < (n : ℝ))
    (hn2 : 4 * (r : ℝ) * (8 * (tCh : ℝ) / α) ^ 2 + 1 < (n : ℝ)) :
    4 * (r : ℝ) * (n : ℝ) < (2 : ℝ) ^ (Nat.floor (α * (n : ℝ)) / (2 * tCh)) := by
  have ht_pos : (0 : ℝ) < (tCh : ℝ) := Nat.cast_pos.2 ht
  have ht_ge1 : (1 : ℝ) ≤ (tCh : ℝ) := by exact_mod_cast ht
  have hαn : 32 * (tCh : ℝ) < α * (n : ℝ) := by
    have := (div_lt_iff₀ hα).1 hn1; linarith
  set m := Nat.floor (α * (n : ℝ))
  set s := m / (2 * tCh)
  have hm_gt : α * (n : ℝ) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (α * (n : ℝ))]
  have hm_half : α * (n : ℝ) / 2 ≤ (m : ℝ) := by linarith
  have hs_ge4 : 4 ≤ s := by
    have h8t : 8 * tCh ≤ m := by
      have : ((8 * tCh : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hs_real : α * (n : ℝ) / (8 * (tCh : ℝ)) ≤ (s : ℝ) := by
    have hdiv_nat : m < 2 * tCh * (s + 1) := Nat.lt_mul_div_succ m (by omega : 0 < 2 * tCh)
    have hdiv : (m : ℝ) < 2 * (tCh : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hdiv_nat
    have hs4R : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge4
    have hs_le : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by linarith
    have h1 : (m : ℝ) ≤ 4 * (tCh : ℝ) * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hs_le (show (0 : ℝ) ≤ 2 * (tCh : ℝ) by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsq : (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ s := by exact_mod_cast blowUp_sq_le_two_pow hs_ge4
  have hsq2 : (α * (n : ℝ) / (8 * (tCh : ℝ))) ^ 2 ≤ (s : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs_real 2
  have hpos_coeff : 0 < (α / (8 * (tCh : ℝ))) ^ 2 := by positivity
  have hrew : (α * (n : ℝ) / (8 * (tCh : ℝ))) ^ 2 =
      (α / (8 * (tCh : ℝ))) ^ 2 * (n : ℝ) * (n : ℝ) := by ring
  have hgt : 4 * (r : ℝ) < (α / (8 * (tCh : ℝ))) ^ 2 * (n : ℝ) := by
    have hinv : (α / (8 * (tCh : ℝ))) ^ 2 * (8 * (tCh : ℝ) / α) ^ 2 = 1 := by
      field_simp [hα.ne', ht_pos.ne']
    have hmul := mul_lt_mul_of_pos_left
      (by linarith : 4 * (r : ℝ) * (8 * (tCh : ℝ) / α) ^ 2 < (n : ℝ)) hpos_coeff
    calc
      4 * (r : ℝ) = 4 * (r : ℝ) * ((α / (8 * (tCh : ℝ))) ^ 2 * (8 * (tCh : ℝ) / α) ^ 2) := by
        rw [hinv, mul_one]
      _ = (α / (8 * (tCh : ℝ))) ^ 2 * (4 * (r : ℝ) * (8 * (tCh : ℝ) / α) ^ 2) := by ring
      _ < (α / (8 * (tCh : ℝ))) ^ 2 * (n : ℝ) := hmul
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) ≤ 4 * (r : ℝ) * (8 * (tCh : ℝ) / α) ^ 2 := by positivity
    linarith
  have hfinal : 4 * (r : ℝ) * (n : ℝ) < (α / (8 * (tCh : ℝ))) ^ 2 * (n : ℝ) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hgt hn_pos
  linarith

/-! ### Section 5: Non-Circular Parameter Bundle for the Blow-Up Lemma -/

/-- Explicit non-circular parameters for the Blow-Up Lemma proof at fixed `(r, Δ, δ)` with
`1 ≤ r`, `1 ≤ Δ`, and `0 < δ ≤ 1`. -/
structure BlowUpParams (r Δ : ℕ) (δ : ℝ) where
  /-- Buffer density fraction per large cluster. -/
  α : ℝ
  /-- Regime-1 Hall threshold on reservoir candidate sets. -/
  c₁ : ℝ
  /-- Per-neighbor lower bound on available candidate fraction. -/
  q₀ : ℝ
  /-- Minimum probability that a single buffer vertex covers a fixed host vertex. -/
  q : ℝ
  /-- Chernoff repetition count ensuring `(1 - q / 2) ^ tCh < 1 / 2`. -/
  tCh : ℕ
  /-- Regime-2/3 Hall matching split constant `1 / (2 * tCh)`. -/
  c₃ : ℝ
  /-- Priority-queue insertion threshold on candidate fraction. -/
  σ₁ : ℝ
  /-- Minimum guaranteed candidate fraction for queued vertices. -/
  σ₂ : ℝ
  /-- Upper bound on the historical queue fraction per large cluster. -/
  cQ : ℝ
  /-- Minimum size threshold for large clusters. -/
  N₀ : ℕ
  /-- Scale-tower separation factor `8 * r * Δ`. -/
  Cstep : ℕ
  /-- Penalty exponent for the `Φ₁₂` potential. -/
  K₁ : ℕ
  /-- Penalty exponent for the `Φ₂` queue-control potential. -/
  K₂ : ℕ
  /-- Uniformity parameter `ε > 0`. -/
  ε : ℝ
  hα_pos : 0 < α
  hα_le_half : α ≤ 1 / 2
  hα_buf : 8 * (r : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) * α ≤ 1
  hα_load : α / 2 + 4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * α ≤ (1 / 4 : ℝ) * (δ / 2) ^ Δ
  hc₁_eq : c₁ = (δ / 2) ^ Δ / 3
  hq₀_eq : q₀ = (δ / 2) ^ Δ / 2
  hq_eq : q = q₀ ^ Δ
  hq_pos : 0 < q
  hq_le_one : q ≤ 1
  htCh_pos : 1 ≤ tCh
  hbern : (1 - q / 2) ^ tCh < 1 / 2
  hc₃_eq : c₃ = 1 / (2 * (tCh : ℝ))
  hσ₁_eq : σ₁ = (δ / 2) ^ Δ * (α / 4)
  hσ₂_eq : σ₂ = (δ / 2) ^ Δ * σ₁ / 2
  hcQ_eq : cQ = (δ / 2) ^ Δ * σ₁ / 4
  hN₀_α : 6 ≤ α * (N₀ : ℝ)
  hN₀_cQ : 2 ≤ cQ * (N₀ : ℝ)
  hN₀_pow2 : 4 * (r : ℝ) < (2 : ℝ) ^ (2 * N₀)
  hN₀_tCh : ∀ n : ℕ, N₀ ≤ n →
    4 * (r : ℝ) * (n : ℝ) < (2 : ℝ) ^ (Nat.floor (α * (n : ℝ)) / (2 * tCh))
  hCstep_eq : Cstep = 8 * r * Δ
  hK₁_bound : 4 ≤ c₁ * (α / 2) * (K₁ : ℝ)
  hK₂_bound : 4 * ((Δ ^ 2 + 1 : ℕ) : ℝ) ≤ cQ * (K₂ : ℝ)
  hε_pos : 0 < ε
  hε_half_δ : ε ≤ δ / 2
  hε_c₃ : ε ≤ (δ / 2) ^ Δ * c₃ * (α / 2)
  hε_σ₁ : ε ≤ σ₁
  hε_Mr : ((Cstep ^ r * N₀ : ℕ) : ℝ) * ε ≤ 1
  hε_bad_p1 : ((2 * Δ + 1 : ℕ) : ℝ) * ε + (r : ℝ) * ((Cstep ^ r * N₀ : ℕ) : ℝ) * ε ≤
    (1 / 4 : ℝ) * (δ / 2) ^ Δ
  hε_bad_p2 : (Δ : ℝ) * ε + (r : ℝ) * ((Cstep ^ r * N₀ : ℕ) : ℝ) * ε ≤ σ₂ / 2
  hε_K₁ : (Δ : ℝ) * ε / ((1 / 4 : ℝ) * (δ / 2) ^ Δ) * (2 : ℝ) ^ K₁ ≤ 1
  hε_K₂ : (2 : ℝ) ^ (Δ + 1) * ε / σ₂ * (2 : ℝ) ^ K₂ ≤ 1

/-- Existence of a valid `BlowUpParams r Δ δ` whenever `1 ≤ r`, `1 ≤ Δ`, and `0 < δ ≤ 1`. -/
theorem blowUp_exists_params {r Δ : ℕ} (hr : 1 ≤ r) (hΔ : 1 ≤ Δ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : Nonempty (BlowUpParams r Δ δ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.2 hΔ
  have hD_pos : (0 : ℝ) < (((Δ + 1) ^ 3 : ℕ) : ℝ) := by positivity
  have hδ2_pos : (0 : ℝ) < (δ / 2) ^ Δ := by positivity
  have hδ2_le1 : (δ / 2) ^ Δ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  set α : ℝ := min (1 / (8 * (r : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ)))
    ((δ / 2) ^ Δ / (32 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_buf : 8 * (r : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) * α ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left _ _ : α ≤ _)
    linarith
  have hα_le_half : α ≤ 1 / 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hD1 : (1 : ℝ) ≤ (((Δ + 1) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow 3 (Δ + 1) (Nat.succ_pos Δ)
    have h8 : (8 : ℝ) ≤ 8 * (r : ℝ) * (((Δ + 1) ^ 3 : ℕ) : ℝ) := by nlinarith
    nlinarith
  have hα_load : α / 2 + 4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * α ≤ (1 / 4 : ℝ) * (δ / 2) ^ Δ := by
    have hmul : α * (32 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2) ≤ (δ / 2) ^ Δ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _ : α ≤ _)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      nlinarith
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by nlinarith
    nlinarith
  set c₁ : ℝ := (δ / 2) ^ Δ / 3
  set q₀ : ℝ := (δ / 2) ^ Δ / 2
  set q : ℝ := q₀ ^ Δ
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₀_le1 : q₀ ≤ 1 := by dsimp [q₀]; linarith
  have hq_pos : 0 < q := pow_pos hq₀_pos Δ
  have hq_le1 : q ≤ 1 := pow_le_one₀ hq₀_pos.le hq₀_le1
  set tCh : ℕ := Nat.ceil (2 / q) + 1
  have htCh_pos : 1 ≤ tCh := Nat.succ_le_succ (Nat.zero_le _)
  have hbern : (1 - q / 2) ^ tCh < 1 / 2 := blowUp_bernoulli_half hq_pos hq_le1
  set c₃ : ℝ := 1 / (2 * (tCh : ℝ))
  have hc₃_pos : 0 < c₃ := by positivity
  set σ₁ : ℝ := (δ / 2) ^ Δ * (α / 4)
  set σ₂ : ℝ := (δ / 2) ^ Δ * σ₁ / 2
  set cQ : ℝ := (δ / 2) ^ Δ * σ₁ / 4
  have hσ₁_pos : 0 < σ₁ := by positivity
  have hσ₂_pos : 0 < σ₂ := by positivity
  have hcQ_pos : 0 < cQ := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  set B₀ : ℝ := max (6 / α) (max (2 / cQ) (max (4 * (r : ℝ))
    (max (32 * (tCh : ℝ) / α) (4 * (r : ℝ) * (8 * (tCh : ℝ) / α) ^ 2 + 1))))
  set N₀ : ℕ := max (Nat.ceil B₀ + 1) 4
  have hN₀_ge : B₀ < (N₀ : ℝ) := by
    have h1 : B₀ ≤ (Nat.ceil B₀ : ℝ) := Nat.le_ceil B₀
    have h2 : (Nat.ceil B₀ + 1 : ℕ) ≤ N₀ := le_max_left _ _
    have h3 : ((Nat.ceil B₀ : ℝ) + 1) ≤ (N₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hN₀_α : 6 ≤ α * (N₀ : ℝ) := by
    have h1 : 6 / α < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀_ge
    exact ((div_lt_iff₀ hα_pos).1 h1).le.trans_eq (mul_comm _ _)
  have hN₀_cQ : 2 ≤ cQ * (N₀ : ℝ) := by
    have h1 : 2 / cQ < (N₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN₀_ge
    exact ((div_lt_iff₀ hcQ_pos).1 h1).le.trans_eq (mul_comm _ _)
  have hN₀_pow2 : 4 * (r : ℝ) < (2 : ℝ) ^ (2 * N₀) := by
    have h4N : 4 ≤ N₀ := le_max_right _ _
    have hsq : (2 * N₀) ^ 2 ≤ 2 ^ (2 * N₀) := blowUp_sq_le_two_pow (by omega)
    have hsqR : ((2 * N₀ : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * N₀) := by exact_mod_cast hsq
    have h4r : 4 * (r : ℝ) < (N₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN₀_ge
    have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
    push_cast at hsqR
    nlinarith
  have hN₀_tCh : ∀ n : ℕ, N₀ ≤ n →
      4 * (r : ℝ) * (n : ℝ) < (2 : ℝ) ^ (Nat.floor (α * (n : ℝ)) / (2 * tCh)) := by
    intro n hn
    have hnR : B₀ < (n : ℝ) := lt_of_lt_of_le hN₀_ge (by exact_mod_cast hn)
    exact blowUp_tCh_growth_aux hα_pos htCh_pos
      (lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))) hnR)
      (lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))) hnR)
  set Cstep : ℕ := 8 * r * Δ
  set K₁ : ℕ := Nat.ceil (4 / (c₁ * (α / 2)))
  set K₂ : ℕ := Nat.ceil (4 * ((Δ ^ 2 + 1 : ℕ) : ℝ) / cQ)
  have hK₁_bound : 4 ≤ c₁ * (α / 2) * (K₁ : ℝ) := by
    have := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil (4 / (c₁ * (α / 2))))
    linarith
  have hK₂_bound : 4 * ((Δ ^ 2 + 1 : ℕ) : ℝ) ≤ cQ * (K₂ : ℝ) := by
    have := (div_le_iff₀ hcQ_pos).1 (Nat.le_ceil (4 * ((Δ ^ 2 + 1 : ℕ) : ℝ) / cQ))
    linarith
  set Mr : ℝ := ((Cstep ^ r * N₀ : ℕ) : ℝ)
  have hMr_pos : 0 < Mr := by
    have hC1 : 1 ≤ Cstep := by dsimp [Cstep]; nlinarith
    have hN1 : 1 ≤ N₀ := le_trans (by decide : 1 ≤ 4) (le_max_right _ _)
    exact Nat.cast_pos.2 (Nat.mul_pos (Nat.pow_pos hC1) hN1)
  set e1 : ℝ := min (δ / 2) (min ((δ / 2) ^ Δ * c₃ * (α / 2)) σ₁)
  set e2 : ℝ := min (1 / Mr)
    (min (((1 / 4 : ℝ) * (δ / 2) ^ Δ) / (((2 * Δ + 1 : ℕ) : ℝ) + (r : ℝ) * Mr))
         ((σ₂ / 2) / ((Δ : ℝ) + (r : ℝ) * Mr)))
  set e3 : ℝ := min (((1 / 4 : ℝ) * (δ / 2) ^ Δ) / ((Δ : ℝ) * (2 : ℝ) ^ K₁))
    (σ₂ / ((2 : ℝ) ^ (Δ + 1) * (2 : ℝ) ^ K₂))
  set ε : ℝ := min e1 (min e2 e3)
  have he1_pos : 0 < e1 := lt_min (by positivity) (lt_min (by positivity) hσ₁_pos)
  have he2_pos : 0 < e2 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have he3_pos : 0 < e3 := lt_min (by positivity) (by positivity)
  have hε_pos : 0 < ε := lt_min he1_pos (lt_min he2_pos he3_pos)
  have hε_e1 : ε ≤ e1 := min_le_left _ _
  have hε_e2 : ε ≤ e2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_e3 : ε ≤ e3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨α, c₁, q₀, q, tCh, c₃, σ₁, σ₂, cQ, N₀, Cstep, K₁, K₂, ε,
    hα_pos, hα_le_half, hα_buf, hα_load, rfl, rfl, rfl, hq_pos, hq_le1, htCh_pos, hbern, rfl,
    rfl, rfl, rfl, hN₀_α, hN₀_cQ, hN₀_pow2, hN₀_tCh, rfl, hK₁_bound, hK₂_bound, hε_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hε_e1.trans (min_le_left _ _)
  · exact hε_e1.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hε_e1.trans ((min_le_right _ _).trans (min_le_right _ _))
  · have h := hε_e2.trans (min_le_left _ _)
    have := (le_div_iff₀ hMr_pos).1 h
    linarith
  · have h := hε_e2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : (0 : ℝ) < ((2 * Δ + 1 : ℕ) : ℝ) + (r : ℝ) * Mr := by positivity
    have := (le_div_iff₀ hden).1 h
    linarith
  · have h := hε_e2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : (0 : ℝ) < (Δ : ℝ) + (r : ℝ) * Mr := by positivity
    have := (le_div_iff₀ hden).1 h
    linarith
  · have h := hε_e3.trans (min_le_left _ _)
    have hden : (0 : ℝ) < (Δ : ℝ) * (2 : ℝ) ^ K₁ := by positivity
    have h1 := (le_div_iff₀ hden).1 h
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  · have h := hε_e3.trans (min_le_right _ _)
    have hden : (0 : ℝ) < (2 : ℝ) ^ (Δ + 1) * (2 : ℝ) ^ K₂ := by positivity
    have h1 := (le_div_iff₀ hden).1 h
    rw [div_mul_eq_mul_div, div_le_one hσ₂_pos]
    linarith

end PaddingAndArithmetic

end SimpleGraph
