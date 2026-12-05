/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteConcentration
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteTiling

/-!
# Multipartite Cover-Down Random Subgraph Sampling

Proves `SimpleGraph.exists_random_cover_subgraph`, which samples each `A`–`B_clean` edge of a
multipartite graph `G` independently with probability `q` to obtain a bipartite cover subgraph
simultaneously concentrating `A`-degrees, `B_clean`-degrees, link degrees, pair codegrees, and
triple non-neighbor counts.

Also provides supporting graph utilities in `SimpleGraph`, including `restrictGraph`, `bipGraph`,
multipartite minimum-degree bounds, a common-neighbor inclusion-exclusion bound, and the
edge-count bound `card_edgeFinset_le_of_support`.
-/

namespace SimpleGraph

public section

/-- `crossDegree` is independent of the choice of `DecidableRel` instance. -/
lemma crossDegree_congr_dec {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) (S : Finset V) (v : V) :
    @SimpleGraph.crossDegree V G d₁ S v = @SimpleGraph.crossDegree V G d₂ S v := by
  rw [crossDegree_def, crossDegree_def]
  congr 1; ext w; simp [mem_crossNeighbors_iff]

/-- Filtered finset cardinality is independent of the choice of `DecidablePred` instance. -/
lemma card_filter_congr_dec {α : Type*} (p : α → Prop)
    (d₁ d₂ : DecidablePred p) (s : Finset α) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  congr 1; ext x; simp

/-- Subgraph of `G` keeping only edges with both endpoints in `S`. -/
@[expose] def restrictGraph {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Subgraph of `G` keeping only edges with one endpoint in `A` and one in `B`. -/
@[expose] def bipGraph {V : Type*} (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

@[simp] lemma restrictGraph_adj {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (restrictGraph G S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := Iff.rfl

@[simp] lemma bipGraph_adj {V : Type*} (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    (bipGraph G A B).Adj u v ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := Iff.rfl

/-- Any individual cross-degree between distinct parts is at least `G.multipartiteMinDegree P`. -/
lemma multipartiteMinDegree_le_crossDegree {V : Type*}
    {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin r → Finset V)
    {i j : Fin r} (hij : i ≠ j) {v : V} (hv : v ∈ P i) :
    G.multipartiteMinDegree P ≤ G.crossDegree (P j) v := by
  have hmem : G.crossDegree (P j) v ∈ G.multipartiteCrossDegreeSet P :=
    (G.mem_multipartiteCrossDegreeSet_iff P _).mpr ⟨i, j, hij, v, hv, rfl⟩
  have hne : (G.multipartiteCrossDegreeSet P).Nonempty := ⟨_, hmem⟩
  simp only [multipartiteMinDegree_def, hne, dite_true]
  exact Finset.min'_le _ _ hmem

/-- For `2 ≤ r` and nonempty balanced parts (`0 < n`), `k ≤ G.multipartiteMinDegree P` whenever
every cross-degree between distinct parts is at least `k`. -/
lemma le_multipartiteMinDegree_of_forall {V : Type*}
    {r n k : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Fin r → Finset V} (hcard : ∀ i : Fin r, (P i).card = n)
    (h : ∀ i j : Fin r, i ≠ j → ∀ v ∈ P i, k ≤ G.crossDegree (P j) v) :
    k ≤ G.multipartiteMinDegree P := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp ((hcard ⟨0, by omega⟩).symm ▸ hn)
  have hcs : (G.multipartiteCrossDegreeSet P).Nonempty :=
    ⟨_, (G.mem_multipartiteCrossDegreeSet_iff P _).mpr
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], v₀, hv₀, rfl⟩⟩
  simp only [multipartiteMinDegree_def, hcs, dite_true, Finset.le_min'_iff,
    mem_multipartiteCrossDegreeSet_iff]
  rintro _ ⟨i, j, hij, v, hv, rfl⟩
  exact h i j hij v hv

/-- Inclusion-exclusion lower bound for common `G`-neighbors inside a finset `S`. -/
lemma common_neighbors_card_ge {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    G.crossDegree S u + G.crossDegree S v ≤
      S.card + (S.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card := by
  classical
  have hunion : (S.filter fun w ↦ G.Adj u w).card + (S.filter fun w ↦ G.Adj v w).card =
      ((S.filter fun w ↦ G.Adj u w) ∪ (S.filter fun w ↦ G.Adj v w)).card +
        ((S.filter fun w ↦ G.Adj u w) ∩ (S.filter fun w ↦ G.Adj v w)).card :=
    (Finset.card_union_add_card_inter _ _).symm
  have hu_le : ((S.filter fun w ↦ G.Adj u w) ∪ (S.filter fun w ↦ G.Adj v w)).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter : (S.filter fun w ↦ G.Adj u w) ∩ (S.filter fun w ↦ G.Adj v w) =
      S.filter fun w ↦ G.Adj u w ∧ G.Adj v w := by
    ext w; simp [Finset.mem_inter, Finset.mem_filter]; tauto
  have hdu : (S.filter fun w ↦ G.Adj u w).card = G.crossDegree S u := by
    rw [crossDegree_def]; congr 1
  have hdv : (S.filter fun w ↦ G.Adj v w).card = G.crossDegree S v := by
    rw [crossDegree_def]; congr 1
  rw [hinter, hdu, hdv] at hunion; omega

end

section CoverSampleHelpers

/-- Two-sided concentration for a Bernoulli subset sum on `Fin E → Bool`. -/
private lemma bernoulli_subset_tail {E : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset (Fin E)) {M u : ℝ} (hM : (S.card : ℝ) ≤ M) (hu : 0 < u) :
    let w : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight q
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) - q * (S.card : ℝ)|),
      prodDistWeight w ω ≤
        2 * Real.exp (-u ^ 2 / (4 * q * M + 2 * u)) := by
  classical
  intro w
  let f : (Fin E → Bool) → ℝ := fun ω ↦ ∑ i ∈ S, if ω i then (1 : ℝ) else 0
  have hf_eq : ∀ ω : Fin E → Bool,
      f ω = ((S.filter fun i ↦ ω i = true).card : ℝ) := fun ω ↦ by
    dsimp only [f]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hμ : ∑ ω : Fin E → Bool, prodDistWeight w ω * f ω = q * (S.card : ℝ) := by
    have h := sum_prodDistWeight_bernoulli_sum (fun _ : Fin E ↦ q) S (fun _ ↦ (1 : ℝ))
    simpa [w, f, mul_comm] using h
  let c : Fin E → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM
  have hV : ∑ i : Fin E, q * (c i) ^ 2 ≤ q * M := by
    have hsum : ∑ i : Fin E, q * (c i) ^ 2 = q * (S.card : ℝ) := by
      have hpt : ∀ i : Fin E, q * (c i) ^ 2 = if i ∈ S then q else 0 := fun i ↦ by
        dsimp only [c]; split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin E ↦ i ∈ S) = S := by ext i; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]; exact mul_le_mul_of_nonneg_left hM hq0
  have hlip : ∀ (i : Fin E) (ω : Fin E → Bool),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i := fun i ω ↦ by
    by_cases hi : i ∈ S
    · have h1 : f (Function.update ω i true) =
          (1 : ℝ) + ∑ j ∈ S.erase i, if ω j then (1 : ℝ) else 0 := by
        dsimp only [f]
        rw [← Finset.add_sum_erase S _ hi, Function.update_self]
        simp only [↓reduceIte, add_right_inj]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have h2 : f (Function.update ω i false) =
          (0 : ℝ) + ∑ j ∈ S.erase i, if ω j then (1 : ℝ) else 0 := by
        dsimp only [f]
        rw [← Finset.add_sum_erase S _ hi, Function.update_self]
        simp only [Bool.false_eq_true, ↓reduceIte, add_right_inj]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [h1, h2]; simp [c, hi]
    · have heq : f (Function.update ω i true) = f (Function.update ω i false) := by
        dsimp only [f]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
      rw [heq, sub_self, abs_zero]; dsimp only [c]; split_ifs; norm_num
  have htail := bernoulliBool_abs_tail (q := fun _ : Fin E ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1)
    f c (b := 1) (V := q * M) (u := u)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    zero_le_one hV hu hlip (by nlinarith)
  have hfilt : Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) - q * (S.card : ℝ)|) =
      Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |f ω - ∑ ω', prodDistWeight w ω' * f ω'|) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hμ, hf_eq]
  have hden : 4 * (q * M) + 2 * 1 * u = 4 * q * M + 2 * u := by ring
  rw [hfilt, ← hden]
  exact htail

/-- Two-sided concentration for a sum of pairwise disjoint Bernoulli pairs on `Fin E → Bool`. -/
private lemma bernoulli_pair_subset_tail {E : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset (Fin E × Fin E))
    (hfst : Set.InjOn Prod.fst (S : Set (Fin E × Fin E)))
    (hsnd : Set.InjOn Prod.snd (S : Set (Fin E × Fin E)))
    (hdisj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 ≠ p₂.2)
    {M u : ℝ} (hM : (S.card : ℝ) ≤ M) (hu : 0 < u) :
    let w : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight q
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true).card : ℝ) -
        q ^ 2 * (S.card : ℝ)|),
      prodDistWeight w ω ≤
        2 * Real.exp (-u ^ 2 / (8 * q * M + 2 * u)) := by
  classical
  intro w
  let f : (Fin E → Bool) → ℝ := fun ω ↦
    ∑ p ∈ S, if ω p.1 ∧ ω p.2 then (1 : ℝ) else 0
  have hf_eq : ∀ ω : Fin E → Bool,
      f ω = ((S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true).card : ℝ) := fun ω ↦ by
    dsimp only [f]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  have hμ : ∑ ω : Fin E → Bool, prodDistWeight w ω * f ω = q ^ 2 * (S.card : ℝ) := by
    dsimp only [f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ p ∈ S,
        ∑ ω : Fin E → Bool, prodDistWeight w ω * (if ω p.1 ∧ ω p.2 then (1 : ℝ) else 0) =
          q ^ 2 := fun p hp ↦ by
      have h := sum_prodDistWeight_bernoulli_pair (fun _ : Fin E ↦ q) (hdisj p hp p hp)
      simpa [w, sq] using h
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let I : Finset (Fin E) := S.image Prod.fst ∪ S.image Prod.snd
  let c : Fin E → ℝ := fun i ↦ if i ∈ I then 1 else 0
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM
  have hI_card : (I.card : ℝ) ≤ 2 * M := by
    have hnat : I.card ≤ 2 * S.card := by
      calc I.card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card := Finset.card_union_le _ _
        _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * S.card := by ring
    have hR : (I.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hV : ∑ i : Fin E, q * (c i) ^ 2 ≤ 2 * q * M := by
    have hsum : ∑ i : Fin E, q * (c i) ^ 2 = q * (I.card : ℝ) := by
      have hpt : ∀ i : Fin E, q * (c i) ^ 2 = if i ∈ I then q else 0 := fun i ↦ by
        dsimp only [c]; split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin E ↦ i ∈ I) = I := by ext i; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    calc q * (I.card : ℝ) ≤ q * (2 * M) := mul_le_mul_of_nonneg_left hI_card hq0
      _ = 2 * q * M := by ring
  have hlip : ∀ (i : Fin E) (ω : Fin E → Bool),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i := fun i ω ↦ by
    by_cases hi : i ∈ I
    · have hex : ∃ p₀ ∈ S, ∀ p ∈ S.erase p₀, p.1 ≠ i ∧ p.2 ≠ i := by
        rcases Finset.mem_union.mp hi with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨p₀, hp₀, rfl⟩
          refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
          have hpS : p ∈ S := Finset.mem_of_mem_erase hp
          have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
          exact ⟨fun heq ↦ hne (hfst hpS hp₀ heq), fun heq ↦ hdisj p₀ hp₀ p hpS heq.symm⟩
        · rcases Finset.mem_image.mp h2 with ⟨p₀, hp₀, rfl⟩
          refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
          have hpS : p ∈ S := Finset.mem_of_mem_erase hp
          have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
          exact ⟨fun heq ↦ hdisj p hpS p₀ hp₀ heq, fun heq ↦ hne (hsnd hpS hp₀ heq)⟩
      rcases hex with ⟨p₀, hp₀, hrest⟩
      have hdiff : f (Function.update ω i true) - f (Function.update ω i false) =
          (if Function.update ω i true p₀.1 ∧ Function.update ω i true p₀.2
            then (1 : ℝ) else 0) -
          (if Function.update ω i false p₀.1 ∧ Function.update ω i false p₀.2
            then (1 : ℝ) else 0) := by
        dsimp only [f]
        rw [← Finset.add_sum_erase S _ hp₀, ← Finset.add_sum_erase S _ hp₀]
        have hsum_eq :
            ∑ p ∈ S.erase p₀,
              (if Function.update ω i true p.1 ∧ Function.update ω i true p.2
                then (1 : ℝ) else 0) =
            ∑ p ∈ S.erase p₀,
              (if Function.update ω i false p.1 ∧ Function.update ω i false p.2
                then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun p hp ↦ by
            have ⟨h1, h2⟩ := hrest p hp
            rw [Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h1, Function.update_of_ne h2]
        rw [hsum_eq]; ring
      rw [hdiff]; dsimp only [c]; simp only [hi, ↓reduceIte]
      split_ifs <;> norm_num
    · have heq : f (Function.update ω i true) = f (Function.update ω i false) := by
        dsimp only [f]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have h1 : p.1 ≠ i := fun h ↦ hi (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, hp, h⟩))
        have h2 : p.2 ≠ i := fun h ↦ hi (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, hp, h⟩))
        rw [Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h2]
      rw [heq, sub_self, abs_zero]; dsimp only [c]; split_ifs; norm_num
  have htail := bernoulliBool_abs_tail (q := fun _ : Fin E ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1)
    f c (b := 1) (V := 2 * q * M) (u := u)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    zero_le_one hV hu hlip (by nlinarith)
  have hfilt : Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true).card : ℝ) -
        q ^ 2 * (S.card : ℝ)|) =
      Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |f ω - ∑ ω', prodDistWeight w ω' * f ω'|) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hμ, hf_eq]
  have hden : 4 * (2 * q * M) + 2 * 1 * u = 8 * q * M + 2 * u := by ring
  rw [hfilt, ← hden]
  exact htail

/-- Index type for the five concentration event families in `exists_random_cover_subgraph`. -/
private inductive CoverEvent (r n : ℕ)
  | degA (x : Fin r × Fin n) (c : Fin r)
  | degB (v : Fin r × Fin n) (a : Fin r)
  | link (x v : Fin r × Fin n) (c : Fin r)
  | codeg (u v : Fin r × Fin n) (c : Fin r)
  | nonnbr (u v w' : Fin r × Fin n) (k : Fin r)
  deriving DecidableEq

end CoverSampleHelpers

public section

/-- **Random `A`–`B_clean` cover subgraph `H_cd`**: samples each `A`–`B_clean` edge of `G`
independently with probability `q` to simultaneously concentrate `A`-degrees, `B_clean`-degrees,
link degrees for all `(x, v) ∈ A × B`, pair codegrees, and triple non-neighbor counts. -/
theorem exists_random_cover_subgraph {r : ℕ} (hr : 3 ≤ r)
    {p q ε_H : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε_H) :
    ∃ N_rand : ℕ, ∀ {n m : ℕ}, N_rand ≤ n →
      (p / 2) * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) →
      ∀ (B C : Finset (Fin r × Fin n)),
        (∀ i : Fin r, (B ∩ multipartitePart r n i).card = m) →
        ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
          let A := Finset.univ \ B
          let B_clean := B \ C
          ∃ H : SimpleGraph (Fin r × Fin n),
            H ≤ G ∧
            (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B_clean) ∨ (u ∈ B_clean ∧ v ∈ A)) ∧
            (∀ [DecidableRel H.Adj], ∀ x ∈ A, ∀ c : Fin r, c ≠ x.1 →
              |(H.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ) -
                q * (G.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ)| < ε_H * (m : ℝ)) ∧
            (∀ [DecidableRel H.Adj], ∀ v ∈ B_clean, ∀ a : Fin r, a ≠ v.1 →
              |(H.crossDegree (A ∩ multipartitePart r n a) v : ℝ) -
                q * (G.crossDegree (A ∩ multipartitePart r n a) v : ℝ)| < ε_H * (n : ℝ)) ∧
            (∀ [DecidableRel H.Adj], ∀ x ∈ A, ∀ v ∈ B, ∀ c : Fin r, c ≠ x.1 → c ≠ v.1 →
              |(((B_clean ∩ multipartitePart r n c).filter
                  fun w ↦ H.Adj x w ∧ G.Adj v w).card : ℝ) -
                q * (((B_clean ∩ multipartitePart r n c).filter
                  fun w ↦ G.Adj x w ∧ G.Adj v w).card : ℝ)| < ε_H * (m : ℝ)) ∧
            (∀ [DecidableRel H.Adj], ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
              ∀ c : Fin r, c ≠ u.1 → c ≠ v.1 →
                |(((B_clean ∩ multipartitePart r n c).filter
                    fun w ↦ H.Adj u w ∧ H.Adj v w).card : ℝ) -
                  q ^ 2 * (((B_clean ∩ multipartitePart r n c).filter
                    fun w ↦ G.Adj u w ∧ G.Adj v w).card : ℝ)| < ε_H * (m : ℝ)) ∧
            (∀ [DecidableRel H.Adj], ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
              ∀ w' ∈ B_clean, ∀ k : Fin r, k ≠ u.1 → k ≠ v.1 → k ≠ w'.1 →
                |(((B_clean ∩ multipartitePart r n k).filter
                    fun w ↦ H.Adj u w ∧ H.Adj v w ∧ ¬ G.Adj w' w).card : ℝ) -
                  q ^ 2 * (((B_clean ∩ multipartitePart r n k).filter
                    fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w).card : ℝ)| <
                  ε_H * (m : ℝ)) := by
  classical
  let c_min : ℝ := (ε_H ^ 2 / (8 * q + 2 * ε_H)) * (p / 2)
  have hc_pos : 0 < c_min := by positivity
  have hden_pos : 0 < 10 * (r : ℝ) ^ 4 := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_poly_exp_lt 3 hc_pos (show 0 < 1 / (10 * (r : ℝ) ^ 4) by positivity)
  refine ⟨max 1 N₀, fun {n m} hn hm_lo _hm_hi B C hBcard G _ ↦ ?_⟩
  let A : Finset (Fin r × Fin n) := Finset.univ \ B
  let B_clean : Finset (Fin r × Fin n) := B \ C
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN0 : N₀ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hdisj_AB : Disjoint A B_clean :=
    Finset.disjoint_left.mpr fun z hzA hzB ↦
      (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzB).1
  let EdgeFin : Finset ((Fin r × Fin n) × (Fin r × Fin n)) :=
    (A ×ˢ B_clean).filter fun pair ↦ G.Adj pair.1 pair.2
  let E : ℕ := EdgeFin.card
  let eEdge : Fin E ≃ EdgeFin := EdgeFin.equivFin.symm
  let H (ω : Fin E → Bool) : SimpleGraph (Fin r × Fin n) :=
    { Adj := fun u v ↦
        (∃ h : (u, v) ∈ EdgeFin, ω (eEdge.symm ⟨(u, v), h⟩) = true) ∨
        (∃ h : (v, u) ∈ EdgeFin, ω (eEdge.symm ⟨(v, u), h⟩) = true)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact G.loopless.irrefl u (Finset.mem_filter.mp h).2⟩ }
  have hH_le : ∀ ω, H ω ≤ G := fun ω u v h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2.symm
  have hH_bip : ∀ ω u v, (H ω).Adj u v →
      (u ∈ A ∧ v ∈ B_clean) ∨ (u ∈ B_clean ∧ v ∈ A) := fun ω u v h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (Finset.mem_product.mp (Finset.mem_filter.mp h).1)
    · exact Or.inr (Finset.mem_product.mp (Finset.mem_filter.mp h).1).symm
  have hH_adj_iff : ∀ (ω : Fin E → Bool) {u w : Fin r × Fin n} (h : (u, w) ∈ EdgeFin),
      (H ω).Adj u w ↔ ω (eEdge.symm ⟨(u, w), h⟩) = true := fun ω u w h ↦ by
    constructor
    · rintro (⟨h', hω⟩ | ⟨h', _⟩)
      · exact hω
      · have hwu := Finset.mem_product.mp (Finset.mem_filter.mp h').1
        have huw := Finset.mem_product.mp (Finset.mem_filter.mp h).1
        exact (Finset.disjoint_left.mp hdisj_AB huw.1 hwu.2).elim
    · intro hω; exact Or.inl ⟨h, hω⟩
  let wDist : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight q
  have hA_card : A.card ≤ r * n := by
    calc A.card ≤ (Finset.univ : Finset (Fin r × Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = r * n := by simp [Fintype.card_prod, Fintype.card_fin]
  have hB_card : B.card ≤ r * n := by
    calc B.card ≤ (Finset.univ : Finset (Fin r × Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = r * n := by simp [Fintype.card_prod, Fintype.card_fin]
  have hBc_card : B_clean.card ≤ r * n := (Finset.card_le_card Finset.sdiff_subset).trans hB_card
  have hBc_part_le : ∀ c : Fin r, (B_clean ∩ multipartitePart r n c).card ≤ m := fun c ↦ by
    rw [← hBcard c]
    exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
  have hA_part_le : ∀ a : Fin r, (A ∩ multipartitePart r n a).card ≤ n := fun a ↦ by
    calc (A ∩ multipartitePart r n a).card ≤ (multipartitePart r n a).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = n := card_multipartitePart r n a
  let I1 : Finset ((Fin r × Fin n) × Fin r) :=
    (A ×ˢ Finset.univ).filter fun p ↦ p.2 ≠ p.1.1
  let I2 : Finset ((Fin r × Fin n) × Fin r) :=
    (B_clean ×ˢ Finset.univ).filter fun p ↦ p.2 ≠ p.1.1
  let I3 : Finset ((Fin r × Fin n) × (Fin r × Fin n) × Fin r) :=
    (A ×ˢ (B ×ˢ Finset.univ)).filter fun p ↦ p.2.2 ≠ p.1.1 ∧ p.2.2 ≠ p.2.1.1
  let I4 : Finset ((Fin r × Fin n) × (Fin r × Fin n) × Fin r) :=
    (A ×ˢ (A ×ˢ Finset.univ)).filter fun p ↦
      p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.1.1 ∧ p.2.2 ≠ p.2.1.1
  let I5 : Finset ((Fin r × Fin n) × (Fin r × Fin n) × (Fin r × Fin n) × Fin r) :=
    (A ×ˢ (A ×ˢ (B_clean ×ˢ Finset.univ))).filter fun p ↦
      p.1 ≠ p.2.1 ∧ p.2.2.2 ≠ p.1.1 ∧ p.2.2.2 ≠ p.2.1.1 ∧ p.2.2.2 ≠ p.2.2.1.1
  let I : Finset (CoverEvent r n) :=
    ((I1.image fun p ↦ CoverEvent.degA p.1 p.2) ∪
      (I2.image fun p ↦ CoverEvent.degB p.1 p.2)) ∪
    ((I3.image fun p ↦ CoverEvent.link p.1 p.2.1 p.2.2) ∪
      ((I4.image fun p ↦ CoverEvent.codeg p.1 p.2.1 p.2.2) ∪
        (I5.image fun p ↦ CoverEvent.nonnbr p.1 p.2.1 p.2.2.1 p.2.2.2)))
  let Bad : CoverEvent r n → (Fin E → Bool) → Prop
    | .degA x c, ω =>
        ε_H * (m : ℝ) ≤ |((H ω).crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ) -
          q * (G.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ)|
    | .degB v a, ω =>
        ε_H * (n : ℝ) ≤ |((H ω).crossDegree (A ∩ multipartitePart r n a) v : ℝ) -
          q * (G.crossDegree (A ∩ multipartitePart r n a) v : ℝ)|
    | .link x v c, ω =>
        ε_H * (m : ℝ) ≤ |(((B_clean ∩ multipartitePart r n c).filter
            fun w ↦ (H ω).Adj x w ∧ G.Adj v w).card : ℝ) -
          q * (((B_clean ∩ multipartitePart r n c).filter
            fun w ↦ G.Adj x w ∧ G.Adj v w).card : ℝ)|
    | .codeg u v c, ω =>
        ε_H * (m : ℝ) ≤ |(((B_clean ∩ multipartitePart r n c).filter
            fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card : ℝ) -
          q ^ 2 * (((B_clean ∩ multipartitePart r n c).filter
            fun w ↦ G.Adj u w ∧ G.Adj v w).card : ℝ)|
    | .nonnbr u v w' k, ω =>
        ε_H * (m : ℝ) ≤ |(((B_clean ∩ multipartitePart r n k).filter
            fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w ∧ ¬ G.Adj w' w).card : ℝ) -
          q ^ 2 * (((B_clean ∩ multipartitePart r n k).filter
            fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w).card : ℝ)|
  have hexp_sub_m : 2 * Real.exp (-(ε_H * (m : ℝ)) ^ 2 / (4 * q * (m : ℝ) + 2 * (ε_H * (m : ℝ)))) ≤
      2 * Real.exp (-c_min * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : -(ε_H * (m : ℝ)) ^ 2 / (4 * q * (m : ℝ) + 2 * (ε_H * (m : ℝ))) =
        -(ε_H ^ 2 / (4 * q + 2 * ε_H)) * (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [h1]
    have hfrac : ε_H ^ 2 / (8 * q + 2 * ε_H) ≤ ε_H ^ 2 / (4 * q + 2 * ε_H) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hmul : (ε_H ^ 2 / (8 * q + 2 * ε_H)) * ((p / 2) * (n : ℝ)) ≤
        (ε_H ^ 2 / (4 * q + 2 * ε_H)) * (m : ℝ) :=
      mul_le_mul hfrac hm_lo (by positivity) (by positivity)
    dsimp only [c_min]; linarith
  have hexp_sub_n : 2 * Real.exp (-(ε_H * (n : ℝ)) ^ 2 / (4 * q * (n : ℝ) + 2 * (ε_H * (n : ℝ)))) ≤
      2 * Real.exp (-c_min * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : -(ε_H * (n : ℝ)) ^ 2 / (4 * q * (n : ℝ) + 2 * (ε_H * (n : ℝ))) =
        -(ε_H ^ 2 / (4 * q + 2 * ε_H)) * (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [h1]
    have hfrac : ε_H ^ 2 / (8 * q + 2 * ε_H) ≤ ε_H ^ 2 / (4 * q + 2 * ε_H) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hp2 : (p / 2) * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    have hmul : (ε_H ^ 2 / (8 * q + 2 * ε_H)) * ((p / 2) * (n : ℝ)) ≤
        (ε_H ^ 2 / (4 * q + 2 * ε_H)) * (n : ℝ) :=
      mul_le_mul hfrac hp2 (by positivity) (by positivity)
    dsimp only [c_min]; linarith
  have hexp_pair_m :
      2 * Real.exp (-(ε_H * (m : ℝ)) ^ 2 / (8 * q * (m : ℝ) + 2 * (ε_H * (m : ℝ)))) ≤
      2 * Real.exp (-c_min * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : -(ε_H * (m : ℝ)) ^ 2 / (8 * q * (m : ℝ) + 2 * (ε_H * (m : ℝ))) =
        -(ε_H ^ 2 / (8 * q + 2 * ε_H)) * (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left hm_lo
      (show 0 ≤ ε_H ^ 2 / (8 * q + 2 * ε_H) by positivity)
    dsimp only [c_min]; linarith
  have hsingle_A : ∀ (x : Fin r × Fin n) (hx : x ∈ A) (T : Finset (Fin r × Fin n))
      (hT_sub : T ⊆ B_clean) (hT_G : ∀ w ∈ T, G.Adj x w) (hT_card : (T.card : ℝ) ≤ (m : ℝ)),
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin E → Bool ↦
        ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj x w).card : ℝ) -
          q * (T.card : ℝ)|), prodDistWeight wDist ω ≤ 2 * Real.exp (-c_min * (n : ℝ)) := by
    intro x hx T hT_sub hT_G hT_card
    let fE : {w // w ∈ T} → Fin E := fun w ↦
      eEdge.symm ⟨(x, w.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, hT_sub w.2⟩, hT_G w.1 w.2⟩⟩
    have hfE_inj : Function.Injective fE := fun a b hab ↦ by
      have h1 := congrArg (fun e ↦ (eEdge e).1.2) hab
      simp only [fE, Equiv.apply_symm_apply] at h1
      exact Subtype.ext h1
    let S : Finset (Fin E) := T.attach.image fE
    have hScard : S.card = T.card := by
      rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_attach]
    have hfilt_eq : ∀ ω : Fin E → Bool,
        (S.filter fun i ↦ ω i = true).card = (T.filter fun w ↦ (H ω).Adj x w).card := fun ω ↦ by
      have hsub : S.filter (fun i ↦ ω i = true) =
          (T.attach.filter fun w ↦ (H ω).Adj x w.1).image fE := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨w, rfl⟩, hω⟩
          exact ⟨w, (hH_adj_iff ω _).mpr hω, rfl⟩
        · rintro ⟨w, hHw, rfl⟩
          exact ⟨⟨w, rfl⟩, (hH_adj_iff ω _).mp hHw⟩
      rw [hsub, Finset.card_image_of_injective _ hfE_inj]
      have hsub2 : (T.filter fun w ↦ (H ω).Adj x w) =
          (T.attach.filter fun w ↦ (H ω).Adj x w.1).image Subtype.val := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨hw, h⟩; exact ⟨w, hw, h, rfl⟩
        · rintro ⟨_, hw, h, rfl⟩; exact ⟨hw, h⟩
      rw [hsub2, Finset.card_image_of_injective _ Subtype.val_injective]
    have htail := bernoulli_subset_tail (M := (m : ℝ)) hq0.le hq1 S
      (by rw [hScard]; exact hT_card) (mul_pos hε hm_pos)
    have heq_f : Finset.univ.filter (fun ω : Fin E → Bool ↦
        ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj x w).card : ℝ) - q * (T.card : ℝ)|) =
        Finset.univ.filter (fun ω : Fin E → Bool ↦
        ε_H * (m : ℝ) ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) - q * (S.card : ℝ)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt_eq, hScard]
    rw [heq_f]
    exact htail.trans hexp_sub_m
  have hpair_A : ∀ (u v : Fin r × Fin n) (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
      (T : Finset (Fin r × Fin n)) (hT_sub : T ⊆ B_clean)
      (hT_G : ∀ w ∈ T, G.Adj u w ∧ G.Adj v w) (hT_card : (T.card : ℝ) ≤ (m : ℝ)),
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin E → Bool ↦
        ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card : ℝ) -
          q ^ 2 * (T.card : ℝ)|), prodDistWeight wDist ω ≤ 2 * Real.exp (-c_min * (n : ℝ)) := by
    intro u v hu hv huv T hT_sub hT_G hT_card
    let fE : {w // w ∈ T} → Fin E × Fin E := fun w ↦
      (eEdge.symm ⟨(u, w.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, hT_sub w.2⟩, (hT_G w.1 w.2).1⟩⟩,
       eEdge.symm ⟨(v, w.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv, hT_sub w.2⟩, (hT_G w.1 w.2).2⟩⟩)
    have hfE_inj : Function.Injective fE := fun a b hab ↦ by
      have h1 := congrArg (fun p ↦ (eEdge p.1).1.2) hab
      simp only [fE, Equiv.apply_symm_apply] at h1
      exact Subtype.ext h1
    let S : Finset (Fin E × Fin E) := T.attach.image fE
    have hScard : S.card = T.card := by
      rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_attach]
    have hfst : Set.InjOn Prod.fst (S : Set (Fin E × Fin E)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨w₂, _, rfl⟩
      have hw : w₁ = w₂ := by
        have h1 := congrArg (fun e ↦ (eEdge e).1.2) heq
        simp only [fE, Equiv.apply_symm_apply] at h1
        exact Subtype.ext h1
      rw [hw]
    have hsnd : Set.InjOn Prod.snd (S : Set (Fin E × Fin E)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨w₂, _, rfl⟩
      have hw : w₁ = w₂ := by
        have h1 := congrArg (fun e ↦ (eEdge e).1.2) heq
        simp only [fE, Equiv.apply_symm_apply] at h1
        exact Subtype.ext h1
      rw [hw]
    have hdisj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 ≠ p₂.2 := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.mp hp₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨w₂, _, rfl⟩
      have h1 := congrArg (fun e ↦ (eEdge e).1.1) heq
      simp only [fE, Equiv.apply_symm_apply] at h1
      exact huv h1
    have hfilt_eq : ∀ ω : Fin E → Bool,
        (S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true).card =
          (T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card := fun ω ↦ by
      have hsub : S.filter (fun p ↦ ω p.1 = true ∧ ω p.2 = true) =
          (T.attach.filter fun w ↦ (H ω).Adj u w.1 ∧ (H ω).Adj v w.1).image fE := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨w, rfl⟩, h1, h2⟩
          exact ⟨w, ⟨(hH_adj_iff ω _).mpr h1, (hH_adj_iff ω _).mpr h2⟩, rfl⟩
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨w, rfl⟩, (hH_adj_iff ω _).mp h1, (hH_adj_iff ω _).mp h2⟩
      rw [hsub, Finset.card_image_of_injective _ hfE_inj]
      have hsub2 : (T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w) =
          (T.attach.filter fun w ↦ (H ω).Adj u w.1 ∧ (H ω).Adj v w.1).image Subtype.val := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨hw, h⟩; exact ⟨w, hw, h, rfl⟩
        · rintro ⟨_, hw, h, rfl⟩; exact ⟨hw, h⟩
      rw [hsub2, Finset.card_image_of_injective _ Subtype.val_injective]
    have htail := bernoulli_pair_subset_tail (M := (m : ℝ)) hq0.le hq1 S hfst hsnd hdisj
      (by rw [hScard]; exact hT_card) (mul_pos hε hm_pos)
    have heq_f : Finset.univ.filter (fun ω : Fin E → Bool ↦
        ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card : ℝ) -
          q ^ 2 * (T.card : ℝ)|) =
        Finset.univ.filter (fun ω : Fin E → Bool ↦
        ε_H * (m : ℝ) ≤ |((S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true).card : ℝ) -
          q ^ 2 * (S.card : ℝ)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt_eq, hScard]
    rw [heq_f]
    exact htail.trans hexp_pair_m
  have hbad_le : ∀ ev ∈ I,
      ∑ ω ∈ Finset.univ.filter (Bad ev), prodDistWeight wDist ω ≤
        2 * Real.exp (-c_min * (n : ℝ)) := by
    intro ev hev
    simp only [I, Finset.mem_union, Finset.mem_image] at hev
    rcases hev with (⟨⟨x, c⟩, hp, rfl⟩ | ⟨⟨v, a⟩, hp, rfl⟩) |
      (⟨⟨x, v, c⟩, hp, rfl⟩ | (⟨⟨u, v, c⟩, hp, rfl⟩ | ⟨⟨u, v, w', k⟩, hp, rfl⟩))
    · have hxA : x ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      let T := G.crossNeighbors (B_clean ∩ multipartitePart r n c) x
      have hT_sub : T ⊆ B_clean := fun w hw ↦
        (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).1
      have hT_G : ∀ w ∈ T, G.Adj x w := fun w hw ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hw).2
      have hT_card : (T.card : ℝ) ≤ (m : ℝ) := by
        have hnat : T.card ≤ m :=
          (Finset.card_le_card fun w hw ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).trans
            (hBc_part_le c)
        exact_mod_cast hnat
      have hfilt : ∀ ω : Fin E → Bool,
          (T.filter fun w ↦ (H ω).Adj x w).card =
            (H ω).crossDegree (B_clean ∩ multipartitePart r n c) x := fun ω ↦ by
        rw [crossDegree_def]
        congr 1; ext w
        simp only [T, Finset.mem_filter, mem_crossNeighbors_iff]
        exact ⟨fun ⟨⟨hw, _⟩, hH⟩ ↦ ⟨hw, hH⟩, fun ⟨hw, hH⟩ ↦ ⟨⟨hw, hH_le ω hH⟩, hH⟩⟩
      have heq : Finset.univ.filter (Bad (CoverEvent.degA x c)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj x w).card : ℝ) -
              q * (T.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hfilt, crossDegree_def G]
      rw [heq]
      exact hsingle_A x hxA T hT_sub hT_G hT_card
    · have hvBc : v ∈ B_clean := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      let T := G.crossNeighbors (A ∩ multipartitePart r n a) v
      have hT_card : (T.card : ℝ) ≤ (n : ℝ) := by
        have hnat : T.card ≤ n :=
          (Finset.card_le_card fun u hu ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hu).1).trans
            (hA_part_le a)
        exact_mod_cast hnat
      let fE : {u // u ∈ T} → Fin E := fun u ↦
        eEdge.symm ⟨(u.1, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp u.2).1).1, hvBc⟩,
           ((mem_crossNeighbors_iff _ _ _ _).mp u.2).2.symm⟩⟩
      have hfE_inj : Function.Injective fE := fun x₁ x₂ h12 ↦ by
        have h1 := congrArg (fun e ↦ (eEdge e).1.1) h12
        simp only [fE, Equiv.apply_symm_apply] at h1
        exact Subtype.ext h1
      let S : Finset (Fin E) := T.attach.image fE
      have hScard : S.card = T.card := by
        rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_attach]
      have hfilt_eq : ∀ ω : Fin E → Bool,
          (S.filter fun i ↦ ω i = true).card =
            (H ω).crossDegree (A ∩ multipartitePart r n a) v := fun ω ↦ by
        have hsub : S.filter (fun i ↦ ω i = true) =
            (T.attach.filter fun u ↦ (H ω).Adj v u.1).image fE := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨u, rfl⟩, hω⟩
            exact ⟨u, ((hH_adj_iff ω _).mpr hω).symm, rfl⟩
          · rintro ⟨u, hHu, rfl⟩
            exact ⟨⟨u, rfl⟩, (hH_adj_iff ω _).mp hHu.symm⟩
        rw [hsub, Finset.card_image_of_injective _ hfE_inj, crossDegree_def]
        have hsub2 : (H ω).crossNeighbors (A ∩ multipartitePart r n a) v =
            (T.attach.filter fun u ↦ (H ω).Adj v u.1).image Subtype.val := by
          ext u
          simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            mem_crossNeighbors_iff]
          exact ⟨fun ⟨hu, hH⟩ ↦ ⟨⟨u, (mem_crossNeighbors_iff _ _ _ _).mpr ⟨hu, hH_le ω hH⟩⟩,
              hH, rfl⟩,
            fun ⟨⟨u', hu'⟩, hH, hEq⟩ ↦ hEq ▸ ⟨((mem_crossNeighbors_iff _ _ _ _).mp hu').1, hH⟩⟩
        rw [hsub2, Finset.card_image_of_injective _ Subtype.val_injective]
      have htail := bernoulli_subset_tail (M := (n : ℝ)) hq0.le hq1 S
        (by rw [hScard]; exact hT_card) (mul_pos hε hn_pos)
      have heq : Finset.univ.filter (Bad (CoverEvent.degB v a)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            ε_H * (n : ℝ) ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) -
              q * (S.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hfilt_eq, hScard, crossDegree_def G]
      rw [heq]
      exact htail.trans hexp_sub_n
    · have hxA : x ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      let T := (B_clean ∩ multipartitePart r n c).filter fun w ↦ G.Adj x w ∧ G.Adj v w
      have hT_sub : T ⊆ B_clean := fun w hw ↦
        (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1
      have hT_G : ∀ w ∈ T, G.Adj x w := fun w hw ↦ (Finset.mem_filter.mp hw).2.1
      have hT_card : (T.card : ℝ) ≤ (m : ℝ) := by
        have hnat : T.card ≤ m :=
          (Finset.card_filter_le _ _).trans (hBc_part_le c)
        exact_mod_cast hnat
      have hfilt : ∀ ω : Fin E → Bool,
          (T.filter fun w ↦ (H ω).Adj x w).card =
            ((B_clean ∩ multipartitePart r n c).filter fun w ↦ (H ω).Adj x w ∧ G.Adj v w).card :=
        fun ω ↦ by
          congr 1; ext w
          simp only [T, Finset.mem_filter]
          exact ⟨fun ⟨⟨hw, _, hGv⟩, hH⟩ ↦ ⟨hw, hH, hGv⟩,
            fun ⟨hw, hH, hGv⟩ ↦ ⟨⟨hw, hH_le ω hH, hGv⟩, hH⟩⟩
      have heq : Finset.univ.filter (Bad (CoverEvent.link x v c)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj x w).card : ℝ) -
              q * (T.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hfilt]
      rw [heq]
      exact hsingle_A x hxA T hT_sub hT_G hT_card
    · have hp' := Finset.mem_filter.mp hp
      have huA : u ∈ A := (Finset.mem_product.mp hp'.1).1
      have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_product.mp hp'.1).2).1
      have huv : u ≠ v := hp'.2.1
      let T := (B_clean ∩ multipartitePart r n c).filter fun w ↦ G.Adj u w ∧ G.Adj v w
      have hT_sub : T ⊆ B_clean := fun w hw ↦
        (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1
      have hT_G : ∀ w ∈ T, G.Adj u w ∧ G.Adj v w := fun w hw ↦ (Finset.mem_filter.mp hw).2
      have hT_card : (T.card : ℝ) ≤ (m : ℝ) := by
        have hnat : T.card ≤ m := (Finset.card_filter_le _ _).trans (hBc_part_le c)
        exact_mod_cast hnat
      have hfilt : ∀ ω : Fin E → Bool,
          (T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card =
            ((B_clean ∩ multipartitePart r n c).filter
              fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card := fun ω ↦ by
        congr 1; ext w
        simp only [T, Finset.mem_filter]
        exact ⟨fun ⟨⟨hw, _, _⟩, h1, h2⟩ ↦ ⟨hw, h1, h2⟩,
          fun ⟨hw, h1, h2⟩ ↦ ⟨⟨hw, hH_le ω h1, hH_le ω h2⟩, h1, h2⟩⟩
      have heq : Finset.univ.filter (Bad (CoverEvent.codeg u v c)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card : ℝ) -
              q ^ 2 * (T.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hfilt]
      rw [heq]
      exact hpair_A u v huA hvA huv T hT_sub hT_G hT_card
    · have hp' := Finset.mem_filter.mp hp
      have huA : u ∈ A := (Finset.mem_product.mp hp'.1).1
      have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_product.mp hp'.1).2).1
      have huv : u ≠ v := hp'.2.1
      let T := (B_clean ∩ multipartitePart r n k).filter fun w ↦
        G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w
      have hT_sub : T ⊆ B_clean := fun w hw ↦
        (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1
      have hT_G : ∀ w ∈ T, G.Adj u w ∧ G.Adj v w := fun w hw ↦
        ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2.1⟩
      have hT_card : (T.card : ℝ) ≤ (m : ℝ) := by
        have hnat : T.card ≤ m := (Finset.card_filter_le _ _).trans (hBc_part_le k)
        exact_mod_cast hnat
      have hfilt : ∀ ω : Fin E → Bool,
          (T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card =
            ((B_clean ∩ multipartitePart r n k).filter
              fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w ∧ ¬ G.Adj w' w).card := fun ω ↦ by
        congr 1; ext w
        simp only [T, Finset.mem_filter]
        exact ⟨fun ⟨⟨hw, _, _, hnn⟩, h1, h2⟩ ↦ ⟨hw, h1, h2, hnn⟩,
          fun ⟨hw, h1, h2, hnn⟩ ↦ ⟨⟨hw, hH_le ω h1, hH_le ω h2, hnn⟩, h1, h2⟩⟩
      have heq : Finset.univ.filter (Bad (CoverEvent.nonnbr u v w' k)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            ε_H * (m : ℝ) ≤ |((T.filter fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w).card : ℝ) -
              q ^ 2 * (T.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hfilt]
      rw [heq]
      exact hpair_A u v huA hvA huv T hT_sub hT_G hT_card
  have hI_card : (I.card : ℝ) ≤ 5 * (r : ℝ) ^ 4 * (n : ℝ) ^ 3 := by
    have hr1 : 1 ≤ r := by omega
    have h1 : I1.card ≤ r ^ 4 * n ^ 3 := by
      have h : I1.card ≤ r * n * r := by
        calc I1.card ≤ (A ×ˢ (Finset.univ : Finset (Fin r))).card := Finset.card_filter_le _ _
          _ = A.card * r := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ ≤ r * n * r := Nat.mul_le_mul_right r hA_card
      have hpow : r * n * r ≤ r ^ 4 * n ^ 3 := by
        have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr1
        have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
        calc r * n * r = r ^ 2 * n * 1 * 1 := by ring
          _ ≤ r ^ 2 * n * r ^ 2 * n ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hr2) hn2
          _ = r ^ 4 * n ^ 3 := by ring
      exact h.trans hpow
    have h2 : I2.card ≤ r ^ 4 * n ^ 3 := by
      have h : I2.card ≤ r * n * r := by
        calc I2.card ≤ (B_clean ×ˢ (Finset.univ : Finset (Fin r))).card := Finset.card_filter_le _ _
          _ = B_clean.card * r := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ ≤ r * n * r := Nat.mul_le_mul_right r hBc_card
      have hpow : r * n * r ≤ r ^ 4 * n ^ 3 := by
        have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr1
        have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
        calc r * n * r = r ^ 2 * n * 1 * 1 := by ring
          _ ≤ r ^ 2 * n * r ^ 2 * n ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hr2) hn2
          _ = r ^ 4 * n ^ 3 := by ring
      exact h.trans hpow
    have h3 : I3.card ≤ r ^ 4 * n ^ 3 := by
      have h : I3.card ≤ r * n * (r * n * r) := by
        calc I3.card
            ≤ (A ×ˢ (B ×ˢ (Finset.univ : Finset (Fin r)))).card := Finset.card_filter_le _ _
          _ = A.card * (B.card * r) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ ≤ r * n * (r * n * r) := Nat.mul_le_mul hA_card (Nat.mul_le_mul_right r hB_card)
      have hpow : r * n * (r * n * r) ≤ r ^ 4 * n ^ 3 := by
        calc r * n * (r * n * r) = r ^ 3 * n ^ 2 * 1 * 1 := by ring
          _ ≤ r ^ 3 * n ^ 2 * r * n :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) hn1
          _ = r ^ 4 * n ^ 3 := by ring
      exact h.trans hpow
    have h4 : I4.card ≤ r ^ 4 * n ^ 3 := by
      have h : I4.card ≤ r * n * (r * n * r) := by
        calc I4.card
            ≤ (A ×ˢ (A ×ˢ (Finset.univ : Finset (Fin r)))).card := Finset.card_filter_le _ _
          _ = A.card * (A.card * r) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ ≤ r * n * (r * n * r) := Nat.mul_le_mul hA_card (Nat.mul_le_mul_right r hA_card)
      have hpow : r * n * (r * n * r) ≤ r ^ 4 * n ^ 3 := by
        calc r * n * (r * n * r) = r ^ 3 * n ^ 2 * 1 * 1 := by ring
          _ ≤ r ^ 3 * n ^ 2 * r * n :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) hn1
          _ = r ^ 4 * n ^ 3 := by ring
      exact h.trans hpow
    have h5 : I5.card ≤ r ^ 4 * n ^ 3 := by
      have h : I5.card ≤ r * n * (r * n * (r * n * r)) := by
        calc I5.card
            ≤ (A ×ˢ (A ×ˢ (B_clean ×ˢ (Finset.univ : Finset (Fin r))))).card :=
              Finset.card_filter_le _ _
          _ = A.card * (A.card * (B_clean.card * r)) := by
              rw [Finset.card_product, Finset.card_product, Finset.card_product,
                Finset.card_univ, Fintype.card_fin]
          _ ≤ r * n * (r * n * (r * n * r)) := Nat.mul_le_mul hA_card
              (Nat.mul_le_mul hA_card (Nat.mul_le_mul_right r hBc_card))
      calc I5.card ≤ r * n * (r * n * (r * n * r)) := h
        _ = r ^ 4 * n ^ 3 := by ring
    have htot : I.card ≤ 5 * r ^ 4 * n ^ 3 := by
      have hu1 := Finset.card_union_le
        ((I1.image fun p ↦ CoverEvent.degA p.1 p.2) ∪
          (I2.image fun p ↦ CoverEvent.degB p.1 p.2))
        ((I3.image fun p ↦ CoverEvent.link p.1 p.2.1 p.2.2) ∪
          ((I4.image fun p ↦ CoverEvent.codeg p.1 p.2.1 p.2.2) ∪
            (I5.image fun p ↦ CoverEvent.nonnbr p.1 p.2.1 p.2.2.1 p.2.2.2)))
      have hu2 := Finset.card_union_le (I1.image fun p ↦ CoverEvent.degA p.1 p.2)
        (I2.image fun p ↦ CoverEvent.degB p.1 p.2)
      have hu3 := Finset.card_union_le (I3.image fun p ↦ CoverEvent.link p.1 p.2.1 p.2.2)
        ((I4.image fun p ↦ CoverEvent.codeg p.1 p.2.1 p.2.2) ∪
          (I5.image fun p ↦ CoverEvent.nonnbr p.1 p.2.1 p.2.2.1 p.2.2.2))
      have hu4 := Finset.card_union_le (I4.image fun p ↦ CoverEvent.codeg p.1 p.2.1 p.2.2)
        (I5.image fun p ↦ CoverEvent.nonnbr p.1 p.2.1 p.2.2.1 p.2.2.2)
      have hi1 : (I1.image fun p ↦ CoverEvent.degA p.1 p.2).card ≤ I1.card := Finset.card_image_le
      have hi2 : (I2.image fun p ↦ CoverEvent.degB p.1 p.2).card ≤ I2.card := Finset.card_image_le
      have hi3 : (I3.image fun p ↦ CoverEvent.link p.1 p.2.1 p.2.2).card ≤ I3.card :=
        Finset.card_image_le
      have hi4 : (I4.image fun p ↦ CoverEvent.codeg p.1 p.2.1 p.2.2).card ≤ I4.card :=
        Finset.card_image_le
      have hi5 : (I5.image fun p ↦ CoverEvent.nonnbr p.1 p.2.1 p.2.2.1 p.2.2.2).card ≤ I5.card :=
        Finset.card_image_le
      have hsum5 : I.card ≤ 5 * (r ^ 4 * n ^ 3) := by dsimp only [I]; omega
      calc I.card ≤ 5 * (r ^ 4 * n ^ 3) := hsum5
        _ = 5 * r ^ 4 * n ^ 3 := by ring
    exact_mod_cast htot
  have hsum_lt : ∑ ev ∈ I, ∑ ω ∈ Finset.univ.filter (Bad ev), prodDistWeight wDist ω < 1 := by
    have hpoly := hN₀ n hnN0
    calc ∑ ev ∈ I, ∑ ω ∈ Finset.univ.filter (Bad ev), prodDistWeight wDist ω
        ≤ ∑ _ev ∈ I, (2 * Real.exp (-c_min * (n : ℝ))) := Finset.sum_le_sum hbad_le
      _ = (I.card : ℝ) * (2 * Real.exp (-c_min * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * (r : ℝ) ^ 4 * (n : ℝ) ^ 3) * (2 * Real.exp (-c_min * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
      _ = (10 * (r : ℝ) ^ 4) * ((n : ℝ) ^ 3 * Real.exp (-c_min * (n : ℝ))) := by ring
      _ < (10 * (r : ℝ) ^ 4) * (1 / (10 * (r : ℝ) ^ 4)) :=
          mul_lt_mul_of_pos_left hpoly hden_pos
      _ = 1 := by field_simp [hden_pos.ne']
  obtain ⟨ω, hω⟩ := exists_good_of_prodDist_sum_lt_one
    (fun _ ↦ bernoulliBoolWeight_nonneg hq0.le hq1)
    (fun _ ↦ sum_bernoulliBoolWeight q) I Bad hsum_lt
  refine ⟨H ω, hH_le ω, hH_bip ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro dH x hxA c hcx
    have hmem : CoverEvent.degA x c ∈ I := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(x, c), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxA, Finset.mem_univ _⟩, hcx⟩, rfl⟩))
    have hlt := lt_of_not_ge (hω _ hmem)
    rw [crossDegree_congr_dec (H ω) dH _]
    exact hlt
  · intro dH v hvBc a hav
    have hmem : CoverEvent.degB v a ∈ I := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(v, a), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hvBc, Finset.mem_univ _⟩, hav⟩, rfl⟩))
    have hlt := lt_of_not_ge (hω _ hmem)
    rw [crossDegree_congr_dec (H ω) dH _]
    exact hlt
  · intro dH x hxA v hvB c hcx hcv
    have hmem : CoverEvent.link x v c ∈ I := Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(x, v, c), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxA, Finset.mem_product.mpr ⟨hvB, Finset.mem_univ _⟩⟩,
         hcx, hcv⟩, rfl⟩))
    have hlt := lt_of_not_ge (hω _ hmem)
    rw [card_filter_congr_dec (fun w ↦ (H ω).Adj x w ∧ G.Adj v w) _ _ _]
    exact hlt
  · intro dH u huA v hvA huv c hcu hcv
    have hmem : CoverEvent.codeg u v c ∈ I := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v, c), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨huA, Finset.mem_product.mpr ⟨hvA, Finset.mem_univ _⟩⟩,
         huv, hcu, hcv⟩, rfl⟩)))
    have hlt := lt_of_not_ge (hω _ hmem)
    rw [card_filter_congr_dec (fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w) _ _ _]
    exact hlt
  · intro dH u huA v hvA huv w' hw'Bc k hku hkv hkw
    have hmem : CoverEvent.nonnbr u v w' k ∈ I := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v, w', k), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨huA, Finset.mem_product.mpr
          ⟨hvA, Finset.mem_product.mpr ⟨hw'Bc, Finset.mem_univ _⟩⟩⟩,
         huv, hku, hkv, hkw⟩, rfl⟩)))
    have hlt := lt_of_not_ge (hω _ hmem)
    rw [card_filter_congr_dec (fun w ↦ (H ω).Adj u w ∧ (H ω).Adj v w ∧ ¬ G.Adj w' w) _ _ _]
    exact hlt

/-- Elementary edge-count bound for a graph supported on `A ⊆ Fin r × Fin n` with max cross-degree
at most `Δ`. -/
lemma card_edgeFinset_le_of_support {r n Δ : ℕ}
    (L : SimpleGraph (Fin r × Fin n)) [DecidableRel L.Adj]
    (A : Finset (Fin r × Fin n))
    (hmp : ∀ u v, L.Adj u v → u.1 ≠ v.1)
    (hsupp : ∀ u v, L.Adj u v → u ∈ A ∧ v ∈ A)
    (hdeg : ∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 → L.crossDegree (multipartitePart r n j) x ≤ Δ) :
    L.edgeFinset.card ≤ r ^ 2 * n * Δ := by
  classical
  let Ecov : Finset (Sym2 (Fin r × Fin n)) :=
    A.biUnion fun u ↦ (Finset.univ.erase u.1).biUnion fun j ↦
      (L.crossNeighbors (multipartitePart r n j) u).image fun v ↦ s(u, v)
  have hsub : L.edgeFinset ⊆ Ecov := by
    intro e he
    induction e with | _ u v =>
    have huv : L.Adj u v := mem_edgeFinset.mp he
    refine Finset.mem_biUnion.mpr ⟨u, (hsupp u v huv).1,
      Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_erase.mpr ⟨(hmp u v huv).symm, Finset.mem_univ _⟩,
        Finset.mem_image.mpr ⟨v, (mem_crossNeighbors_iff _ _ _ _).mpr
          ⟨mem_multipartitePart_iff.mpr rfl, huv⟩, rfl⟩⟩⟩
  have hA_le : A.card ≤ r * n := by
    calc A.card ≤ (Finset.univ : Finset (Fin r × Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = r * n := by simp [Fintype.card_prod, Fintype.card_fin]
  have hcard : Ecov.card ≤ A.card * (r * Δ) := by
    calc Ecov.card
        ≤ ∑ u ∈ A, ((Finset.univ.erase u.1).biUnion fun j ↦
            (L.crossNeighbors (multipartitePart r n j) u).image fun v ↦ s(u, v)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ A, ∑ j ∈ Finset.univ.erase u.1,
            ((L.crossNeighbors (multipartitePart r n j) u).image fun v ↦ s(u, v)).card :=
          Finset.sum_le_sum fun u _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ u ∈ A, ∑ j ∈ Finset.univ.erase u.1, Δ :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun j hj ↦
            Finset.card_image_le.trans (by
              rw [← crossDegree_def]; exact hdeg u hu j (Finset.mem_erase.mp hj).1)
      _ ≤ ∑ _u ∈ A, r * Δ := Finset.sum_le_sum fun u _ ↦ by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right Δ ((Finset.card_erase_le).trans (by simp))
      _ = A.card * (r * Δ) := by rw [Finset.sum_const, smul_eq_mul]
  calc L.edgeFinset.card ≤ Ecov.card := Finset.card_le_card hsub
    _ ≤ A.card * (r * Δ) := hcard
    _ ≤ (r * n) * (r * Δ) := Nat.mul_le_mul_right _ hA_le
    _ = r ^ 2 * n * Δ := by ring

end

end SimpleGraph
