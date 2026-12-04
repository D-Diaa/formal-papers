module

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Metric Ball Clustering and Shortest-Path Partitioning

Reusable Layer-3 graph clustering and shortest-path partitioning primitives:
* `SimpleGraph.IsBallCover`, `SimpleGraph.isBallCover_def`, `SimpleGraph.isBallCover_iff`,
  `SimpleGraph.IsBallCover.mono`, `SimpleGraph.not_isBallCover_empty`: finite ball covers of a
  graph.
* `SimpleGraph.exists_ball_clustering`: low-diameter, low-overlap greedy metric-ball clustering of
  a finite graph with exact radius, half-ball capture, size-growth, and volume-growth bounds.
* `SimpleGraph.IsPathPartition`, `SimpleGraph.isPathPartition_def`,
  `SimpleGraph.isPathPartition_iff`: ball-hosted decomposition of a shortest walk into subwalks.
* `SimpleGraph.exists_pathPartition`: greedy partitioning of a shortest walk into subwalks hosted
  by distinct balls of a ball cover, with `4r`-containment and segment-count bounds.

## Main declarations

* `SimpleGraph.IsBallCover`, `SimpleGraph.isBallCover_def`, `SimpleGraph.isBallCover_iff`,
  `SimpleGraph.IsBallCover.mono`, `SimpleGraph.not_isBallCover_empty`.
* `SimpleGraph.exists_ball_clustering`.
* `SimpleGraph.IsPathPartition`, `SimpleGraph.isPathPartition_def`,
  `SimpleGraph.isPathPartition_iff`, `SimpleGraph.IsPathPartition.verts_zero`,
  `SimpleGraph.IsPathPartition.verts_last`, `SimpleGraph.IsPathPartition.balls_mem`,
  `SimpleGraph.IsPathPartition.isSubwalk`, `SimpleGraph.IsPathPartition.length_eq_dist`,
  `SimpleGraph.IsPathPartition.sum_length`, `SimpleGraph.IsPathPartition.mem_metricBall`.
* `SimpleGraph.exists_pathPartition`.
* Non-vacuity `[Nontrivial]` witnesses on `Fin 3` for `IsBallCover` and `IsPathPartition`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Ball covers and path partitions -/

section Definitions

/-- A finite collection `B : Finset (V × ℕ)` of center-radius pairs `(c, r)` is a **ball cover**
of `G` if every vertex of `G` belongs to `G.metricBall b.1 b.2` for some `b ∈ B`. -/
def IsBallCover (G : SimpleGraph V) (B : Finset (V × ℕ)) : Prop :=
  ∀ v : V, ∃ b ∈ B, v ∈ G.metricBall b.1 b.2

/-- Definitional expansion of `SimpleGraph.IsBallCover`. -/
lemma isBallCover_def (G : SimpleGraph V) (B : Finset (V × ℕ)) :
    G.IsBallCover B = ∀ v : V, ∃ b ∈ B, v ∈ G.metricBall b.1 b.2 := rfl

/-- Logical characterization of `SimpleGraph.IsBallCover`. -/
@[simp, grind =]
lemma isBallCover_iff {G : SimpleGraph V} {B : Finset (V × ℕ)} :
    G.IsBallCover B ↔ ∀ v : V, ∃ b ∈ B, v ∈ G.metricBall b.1 b.2 := Iff.rfl

/-- Enlarging a ball cover preserves the covering property. -/
lemma IsBallCover.mono {G : SimpleGraph V} {B₁ B₂ : Finset (V × ℕ)} (hB : B₁ ⊆ B₂)
    (h : G.IsBallCover B₁) : G.IsBallCover B₂ := fun v ↦ by
  obtain ⟨b, hb, hvb⟩ := h v
  exact ⟨b, hB hb, hvb⟩

/-- On a nonempty vertex type, the empty collection is not a ball cover. -/
lemma not_isBallCover_empty (G : SimpleGraph V) [Nonempty V] : ¬ G.IsBallCover ∅ := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨b, hb, _⟩ := h v
  exact Finset.notMem_empty b hb

/-- A sequence of subwalks `segs` of `p : G.Walk s t` with endpoint sequence `verts` and hosting
balls `balls : Fin l → V × ℕ` from `B` is a **ball-hosted path partition** of `p` if `verts`
starts at `s` and ends at `t`, each `segs i` is a shortest subwalk of `p` with total length
`p.length`, and each `balls i` hosts `segs i` (`verts i.castSucc ∈ G.metricBall (balls i).1
(balls i).2` and `verts i.succ ∈ G.metricBall (balls i).1 (2 * (balls i).2)`). -/
def IsPathPartition {s t : V} (G : SimpleGraph V) (B : Finset (V × ℕ)) (p : G.Walk s t)
    {l : ℕ} (verts : Fin (l + 1) → V) (balls : Fin l → V × ℕ)
    (segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)) : Prop :=
  verts 0 = s ∧
  verts (Fin.last l) = t ∧
  (∀ i : Fin l, balls i ∈ B) ∧
  (∀ i : Fin l, (segs i).IsSubwalk p) ∧
  (∀ i : Fin l, (segs i).length = G.dist (verts i.castSucc) (verts i.succ)) ∧
  ∑ i : Fin l, (segs i).length = p.length ∧
  (∀ i : Fin l, verts i.castSucc ∈ G.metricBall (balls i).1 (balls i).2 ∧
    verts i.succ ∈ G.metricBall (balls i).1 (2 * (balls i).2))

/-- Definitional expansion of `SimpleGraph.IsPathPartition`. -/
lemma isPathPartition_def {s t : V} (G : SimpleGraph V) (B : Finset (V × ℕ)) (p : G.Walk s t)
    {l : ℕ} (verts : Fin (l + 1) → V) (balls : Fin l → V × ℕ)
    (segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)) :
    G.IsPathPartition B p verts balls segs =
      (verts 0 = s ∧
      verts (Fin.last l) = t ∧
      (∀ i : Fin l, balls i ∈ B) ∧
      (∀ i : Fin l, (segs i).IsSubwalk p) ∧
      (∀ i : Fin l, (segs i).length = G.dist (verts i.castSucc) (verts i.succ)) ∧
      ∑ i : Fin l, (segs i).length = p.length ∧
      (∀ i : Fin l, verts i.castSucc ∈ G.metricBall (balls i).1 (balls i).2 ∧
        verts i.succ ∈ G.metricBall (balls i).1 (2 * (balls i).2))) := rfl

/-- Logical characterization of `SimpleGraph.IsPathPartition`. -/
@[simp, grind =]
lemma isPathPartition_iff {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)} {p : G.Walk s t}
    {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)} :
    G.IsPathPartition B p verts balls segs ↔
      verts 0 = s ∧
      verts (Fin.last l) = t ∧
      (∀ i : Fin l, balls i ∈ B) ∧
      (∀ i : Fin l, (segs i).IsSubwalk p) ∧
      (∀ i : Fin l, (segs i).length = G.dist (verts i.castSucc) (verts i.succ)) ∧
      ∑ i : Fin l, (segs i).length = p.length ∧
      (∀ i : Fin l, verts i.castSucc ∈ G.metricBall (balls i).1 (balls i).2 ∧
        verts i.succ ∈ G.metricBall (balls i).1 (2 * (balls i).2)) := Iff.rfl

/-- Starting vertex of a ball-hosted path partition. -/
lemma IsPathPartition.verts_zero {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)} {p : G.Walk s t}
    {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) : verts 0 = s := h.1

/-- Ending vertex of a ball-hosted path partition. -/
lemma IsPathPartition.verts_last {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)} {p : G.Walk s t}
    {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) : verts (Fin.last l) = t := h.2.1

/-- Every hosting ball of a path partition belongs to the ball cover `B`. -/
lemma IsPathPartition.balls_mem {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)} {p : G.Walk s t}
    {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) (i : Fin l) : balls i ∈ B := h.2.2.1 i

/-- Every segment of a path partition is a contiguous subwalk of `p`. -/
lemma IsPathPartition.isSubwalk {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)} {p : G.Walk s t}
    {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) (i : Fin l) : (segs i).IsSubwalk p := h.2.2.2.1 i

/-- Every segment of a path partition is a shortest walk between its endpoints. -/
lemma IsPathPartition.length_eq_dist {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)}
    {p : G.Walk s t} {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) (i : Fin l) :
    (segs i).length = G.dist (verts i.castSucc) (verts i.succ) := h.2.2.2.2.1 i

/-- The segment lengths of a path partition sum to `p.length`. -/
lemma IsPathPartition.sum_length {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)} {p : G.Walk s t}
    {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) : ∑ i : Fin l, (segs i).length = p.length :=
  h.2.2.2.2.2.1

/-- Hosting property for the `i`-th segment of a path partition. -/
lemma IsPathPartition.mem_metricBall {s t : V} {G : SimpleGraph V} {B : Finset (V × ℕ)}
    {p : G.Walk s t} {l : ℕ} {verts : Fin (l + 1) → V} {balls : Fin l → V × ℕ}
    {segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)}
    (h : G.IsPathPartition B p verts balls segs) (i : Fin l) :
    verts i.castSucc ∈ G.metricBall (balls i).1 (balls i).2 ∧
      verts i.succ ∈ G.metricBall (balls i).1 (2 * (balls i).2) := h.2.2.2.2.2.2 i

end Definitions

/-! ### Greedy ball clustering -/

section BallClustering

private lemma metricBallFinset_eq_singleton_of_degree_zero (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {c : V} (hc : G.degree c = 0) (r : ℕ) :
    G.metricBallFinset c r = {c} := by
  classical
  ext v
  simp only [mem_metricBallFinset_iff, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ by simp⟩
  obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hv)
  cases p with
  | nil => rfl
  | @cons _ w _ hcw _ =>
    have hpos : 0 < G.degree c := G.card_neighborFinset_eq_degree c ▸
      Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset c w).mpr hcw⟩
    omega

private lemma vertexVol_metricBallFinset_eq_zero_of_degree_zero (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {c : V} (hc : G.degree c = 0) (r : ℕ) :
    G.vertexVol (G.metricBallFinset c r) = 0 := by
  rw [metricBallFinset_eq_singleton_of_degree_zero G hc r, vertexVol_def, Finset.sum_singleton, hc]

private lemma two_mul_card_edges_lt_sq (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) :
    2 * G.edgeFinset.card < Fintype.card V ^ 2 := by
  classical
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦ Finset.mem_erase.mpr
      ⟨fun hweq ↦ by subst w; exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hw),
        Finset.mem_univ w⟩
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])
  have hsum : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_le_sum fun v _ ↦ hdeg v).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hlt : Fintype.card V * (Fintype.card V - 1) < Fintype.card V ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hV zero_lt_one) hV
  omega

private lemma card_filter_rpow_lt {h : ℕ → ℕ} (hmono : ∀ j, h j ≤ h (j + 1))
    (h0 : 1 ≤ h 0) {β : ℝ} (hβ : 1 < β) (t : ℕ) :
    (((Finset.range t).filter fun j ↦ β * (h j : ℝ) < (h (j + 1) : ℝ)).Nonempty →
      β ^ ((Finset.range t).filter fun j ↦ β * (h j : ℝ) < (h (j + 1) : ℝ)).card < (h t : ℝ)) ∧
    β ^ ((Finset.range t).filter fun j ↦ β * (h j : ℝ) < (h (j + 1) : ℝ)).card ≤ (h t : ℝ) := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.not_nonempty_empty,
      Finset.card_empty, pow_zero, IsEmpty.forall_iff, true_and]
    exact_mod_cast h0
  | @succ t ih =>
    let S := (Finset.range (t + 1)).filter fun j ↦ β * (h j : ℝ) < (h (j + 1) : ℝ)
    let S' := (Finset.range t).filter fun j ↦ β * (h j : ℝ) < (h (j + 1) : ℝ)
    change (S.Nonempty → β ^ S.card < (h (t + 1) : ℝ)) ∧ β ^ S.card ≤ (h (t + 1) : ℝ)
    have hht : (h t : ℝ) ≤ (h (t + 1) : ℝ) := by exact_mod_cast hmono t
    by_cases hcond : β * (h t : ℝ) < (h (t + 1) : ℝ)
    · have hS : S = insert t S' := by
        ext j
        simp only [S, S', Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        refine ⟨fun ⟨hj, hcj⟩ ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact Or.inr ⟨hj', hcj⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hj', hcj⟩)
          · exact ⟨Nat.lt_succ_self j, hcond⟩
          · exact ⟨Nat.lt_succ_of_lt hj', hcj⟩
      have hcard : S.card = S'.card + 1 := by
        rw [hS, Finset.card_insert_of_notMem (by simp [S'])]
      have hlt : β ^ S.card < (h (t + 1) : ℝ) := by
        rw [hcard, pow_succ]
        calc β ^ S'.card * β ≤ (h t : ℝ) * β := mul_le_mul_of_nonneg_right ih.2 (by linarith)
          _ < (h (t + 1) : ℝ) := by rwa [mul_comm]
      exact ⟨fun _ ↦ hlt, hlt.le⟩
    · have hS : S = S' := by
        ext j
        simp only [S, S', Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hj, hcj⟩ ↦ ?_, fun ⟨hj', hcj⟩ ↦ ⟨Nat.lt_succ_of_lt hj', hcj⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact ⟨hj', hcj⟩
        · exact absurd hcj hcond
      rw [hS]
      exact ⟨fun hne ↦ (ih.1 hne).trans_le hht, ih.2.trans hht⟩

private noncomputable def ballGood (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (ε : ℝ) (R : ℕ) (c : V) (j : ℕ) : Prop :=
  let r := R * 8 ^ j
  ((G.metricBallFinset c (4 * r)).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ ε * ((G.metricBallFinset c (r / 2)).card : ℝ) ∧
    (G.vertexVol (G.metricBallFinset c (4 * r)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ ε * (G.vertexVol (G.metricBallFinset c (r / 2)) : ℝ)

private lemma exists_ballGood (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) (R : ℕ) (hV : 1 ≤ Fintype.card V) (c : V) :
    ∃ j : ℕ, j ≤ Nat.floor (3 / ε) ∧ ballGood G ε R c j := by
  classical
  by_cases hn1 : Fintype.card V = 1
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [ballGood, pow_zero, mul_one, hn1, Nat.cast_one, Real.one_rpow, one_mul]
    have hcard1 : ∀ r', (G.metricBallFinset c r').card = 1 := fun r' ↦ by
      have hle : (G.metricBallFinset c r').card ≤ 1 := hn1 ▸ Finset.card_le_univ _
      have hpos := G.card_metricBallFinset_pos c r'
      omega
    have hdeg0 : G.degree c = 0 := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.le
      exact ((G.mem_neighborFinset c w).mp hw).ne (Subsingleton.elim c w)
    rw [hcard1, hcard1,
      vertexVol_metricBallFinset_eq_zero_of_degree_zero G hdeg0 (4 * R),
      vertexVol_metricBallFinset_eq_zero_of_degree_zero G hdeg0 (R / 2)]
    exact ⟨le_rfl, le_rfl⟩
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
    have hn_gt1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 1 < Fintype.card V)
    let β : ℝ := (Fintype.card V : ℝ) ^ ε
    have hβ : 1 < β := Real.one_lt_rpow hn_gt1 hε
    let r : ℕ → ℕ := fun j ↦ R * 8 ^ j
    have hr_half : ∀ j, r (j + 1) / 2 = 4 * r j := fun j ↦ by
      dsimp only [r]; rw [pow_succ, ← mul_assoc]; omega
    have hfail_bound : ∀ t : ℕ, (∀ j < t, ¬ ballGood G ε R c j) → (t : ℝ) < 3 / ε := by
      intro t hfail
      let f : ℕ → ℕ := fun j ↦ (G.metricBallFinset c (r j / 2)).card
      let g : ℕ → ℕ := fun j ↦ G.vertexVol (G.metricBallFinset c (r j / 2))
      have hball_mono : ∀ j, G.metricBallFinset c (r j / 2) ⊆
          G.metricBallFinset c (r (j + 1) / 2) := fun j ↦
        hr_half j ▸ G.metricBallFinset_mono (by omega)
      have hf_mono : ∀ j, f j ≤ f (j + 1) := fun j ↦ Finset.card_le_card (hball_mono j)
      have hg_mono : ∀ j, g j ≤ g (j + 1) := fun j ↦ G.vertexVol_mono (hball_mono j)
      let S₁ := (Finset.range t).filter fun j ↦ β * (f j : ℝ) < (f (j + 1) : ℝ)
      let S₂ := (Finset.range t).filter fun j ↦ β * (g j : ℝ) < (g (j + 1) : ℝ)
      have hsub : Finset.range t ⊆ S₁ ∪ S₂ := fun j hj ↦ by
        have hng : ¬ ballGood G ε R c j := hfail j (Finset.mem_range.mp hj)
        simp only [ballGood, not_and_or, not_le] at hng
        rcases hng with h1 | h2
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hj, by simpa only [f, hr_half j, β] using h1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hj, by simpa only [g, hr_half j, β] using h2⟩)
      have ht_le : t ≤ S₁.card + S₂.card :=
        (Finset.card_range t).symm.trans_le
          ((Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂))
      have hS₁ : (S₁.card : ℝ) < 1 / ε := by
        by_cases hne : S₁.Nonempty
        · have hpow := (card_filter_rpow_lt hf_mono (G.card_metricBallFinset_pos c (r 0 / 2))
            hβ t).1 hne
          have hft : (f t : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast Finset.card_le_univ (G.metricBallFinset c (r t / 2))
          have hβ1 : β ^ (1 / ε) = (Fintype.card V : ℝ) := by
            dsimp only [β]; rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hε.ne', Real.rpow_one]
          exact (Real.rpow_lt_rpow_left_iff hβ).mp
            (by rw [Real.rpow_natCast, hβ1]; exact hpow.trans_le hft)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          exact one_div_pos.mpr hε
      have hS₂ : (S₂.card : ℝ) < 2 / ε := by
        by_cases hdeg : G.degree c = 0
        · have hS₂_empty : S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
            have hcond := (Finset.mem_filter.mp hj).2
            have hg0 : ∀ k, g k = 0 := fun k ↦
              vertexVol_metricBallFinset_eq_zero_of_degree_zero G hdeg (r k / 2)
            rw [hg0 j, hg0 (j + 1)] at hcond; simp at hcond
          rw [hS₂_empty, Finset.card_empty, Nat.cast_zero]
          exact div_pos two_pos hε
        · have hg0 : 1 ≤ g 0 := by
            have hcle : G.degree c ≤ g 0 :=
              Finset.single_le_sum (f := fun v ↦ G.degree v)
                (fun _ _ ↦ Nat.zero_le _) (G.self_mem_metricBallFinset c (r 0 / 2))
            omega
          have hpow := (card_filter_rpow_lt hg_mono hg0 hβ t).2
          have hgt : (g t : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
            exact_mod_cast
              (G.vertexVol_le_twice_card_edges _).trans_lt (two_mul_card_edges_lt_sq G hV)
          have hβ2 : β ^ (2 / ε) = (Fintype.card V : ℝ) ^ 2 := by
            dsimp only [β]
            rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ hε.ne', Real.rpow_two]
          exact (Real.rpow_lt_rpow_left_iff hβ).mp
            (by rw [Real.rpow_natCast, hβ2]; exact hpow.trans_lt hgt)
      have hreal_le : (t : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast ht_le
      have h12 : (1 : ℝ) / ε + 2 / ε = 3 / ε := by ring
      linarith
    by_contra hnone
    push Not at hnone
    have hcontra := hfail_bound (Nat.floor (3 / ε) + 1) fun j hj ↦ hnone j (Nat.lt_succ_iff.mp hj)
    have hlt := Nat.lt_floor_add_one (3 / ε)
    push_cast at hcontra
    linarith

private lemma exists_greedy_ball_cover (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {R : ℕ} (tOf : V → ℕ) :
    ∀ (k : ℕ) (B : Finset (V × ℕ)),
      (∀ v : V, ∃ b ∈ B, v ∈ G.metricBallFinset b.1 b.2) ∨
        (Finset.univ.filter fun v : V ↦ ∀ b ∈ B, v ∉ G.metricBallFinset b.1 b.2).card ≤ k →
      (∀ b ∈ B, b.2 = R * 8 ^ tOf b.1) →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
        (G.metricBallFinset b₁.1 (b₁.2 / 2) ∩ G.metricBallFinset b₂.1 (b₂.2 / 2)).Nonempty →
        tOf b₁.1 ≠ tOf b₂.1) →
      ∃ B' : Finset (V × ℕ),
        G.IsBallCover B' ∧
        (∀ b ∈ B', b.2 = R * 8 ^ tOf b.1) ∧
        (∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ ≠ b₂ →
          (G.metricBallFinset b₁.1 (b₁.2 / 2) ∩ G.metricBallFinset b₂.1 (b₂.2 / 2)).Nonempty →
          tOf b₁.1 ≠ tOf b₂.1) := by
  intro k
  induction k with
  | zero =>
    intro B hk hrad hdisj
    refine ⟨B, fun v ↦ ?_, hrad, hdisj⟩
    rcases hk with hcov | hk0
    · obtain ⟨b, hb, hv⟩ := hcov v
      exact ⟨b, hb, mem_metricBall_iff.mpr (mem_metricBallFinset_iff.mp hv)⟩
    · by_contra hnot
      push Not at hnot
      have hv : v ∈ Finset.univ.filter fun u : V ↦ ∀ b ∈ B, u ∉ G.metricBallFinset b.1 b.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          fun b hb hv ↦ hnot b hb (mem_metricBall_iff.mpr (mem_metricBallFinset_iff.mp hv))⟩
      have hpos := Finset.card_pos.mpr ⟨v, hv⟩
      omega
  | @succ k ih =>
    intro B hk hrad hdisj
    let uncovered := Finset.univ.filter fun v : V ↦ ∀ b ∈ B, v ∉ G.metricBallFinset b.1 b.2
    by_cases hcov : uncovered = ∅
    · refine ⟨B, fun v ↦ ?_, hrad, hdisj⟩
      by_contra hnot
      push Not at hnot
      have hv : v ∈ uncovered := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        fun b hb hv ↦ hnot b hb (mem_metricBall_iff.mpr (mem_metricBallFinset_iff.mp hv))⟩
      exact Finset.notMem_empty v (hcov ▸ hv)
    · obtain ⟨c, hc_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hcov
      have hc_uncov : ∀ b ∈ B, c ∉ G.metricBallFinset b.1 b.2 := (Finset.mem_filter.mp hc_mem).2
      have hk_le : uncovered.card ≤ k + 1 :=
        hk.elim (fun hcov_all ↦ let ⟨b, hb, hcb⟩ := hcov_all c; absurd hcb (hc_uncov b hb)) id
      let rc : ℕ := R * 8 ^ tOf c
      let B₁ : Finset (V × ℕ) := insert (c, rc) B
      have hcard_lt :
          (Finset.univ.filter fun v : V ↦ ∀ b ∈ B₁, v ∉ G.metricBallFinset b.1 b.2).card <
          uncovered.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, fun b hb ↦ hv b (Finset.mem_insert_of_mem hb)⟩
        · intro heq
          have hc_mem' : c ∈ Finset.univ.filter
              fun v : V ↦ ∀ b ∈ B₁, v ∉ G.metricBallFinset b.1 b.2 := heq ▸ hc_mem
          exact (Finset.mem_filter.mp hc_mem').2 (c, rc) (Finset.mem_insert_self _ _)
            (G.self_mem_metricBallFinset c rc)
      refine ih B₁ (Or.inr (by omega)) ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · rfl
        · exact hrad b hbB
      · have hnew_old : ∀ b ∈ B,
            (G.metricBallFinset c (rc / 2) ∩ G.metricBallFinset b.1 (b.2 / 2)).Nonempty →
            tOf c ≠ tOf b.1 := by
          intro b hbB ⟨v, hv⟩ heq_t
          rw [Finset.mem_inter, mem_metricBallFinset_iff, mem_metricBallFinset_iff] at hv
          have hrc_eq : rc = b.2 := by dsimp only [rc]; rw [hrad b hbB, heq_t]
          have hdist : G.edist b.1 c ≤ b.2 := by
            calc G.edist b.1 c ≤ G.edist b.1 v + G.edist v c := G.edist_triangle
              _ = G.edist b.1 v + G.edist c v := by rw [edist_comm (u := v) (v := c)]
              _ ≤ (b.2 / 2 : ℕ) + (rc / 2 : ℕ) := add_le_add hv.2 hv.1
              _ = ((b.2 / 2 + rc / 2 : ℕ) : ℕ∞) := by rw [Nat.cast_add]
              _ ≤ (b.2 : ℕ∞) := Nat.cast_le.mpr (by omega)
          exact hc_uncov b hbB (mem_metricBallFinset_iff.mpr hdist)
        intro b₁ hb₁ b₂ hb₂ hne hinter
        rcases Finset.mem_insert.mp hb₁ with rfl | hb₁B <;>
          rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
        · exact absurd rfl hne
        · exact hnew_old b₂ hb₂B hinter
        · exact (hnew_old b₁ hb₁B (by rwa [Finset.inter_comm])).symm
        · exact hdisj b₁ hb₁B b₂ hb₂B hne hinter

private lemma sum_metricBallFinset_weight (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (B : Finset (V × ℕ)) (w : V → ℕ) :
    ∑ b ∈ B, ∑ v ∈ G.metricBallFinset b.1 (b.2 / 2), w v =
      ∑ v : V, (B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card * w v := by
  calc ∑ b ∈ B, ∑ v ∈ G.metricBallFinset b.1 (b.2 / 2), w v
      = ∑ b ∈ B, ∑ v : V, (if v ∈ G.metricBallFinset b.1 (b.2 / 2) then w v else 0) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext v; simp
    _ = ∑ v : V, ∑ b ∈ B, (if v ∈ G.metricBallFinset b.1 (b.2 / 2) then w v else 0) :=
        Finset.sum_comm
    _ = ∑ v : V, (B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card * w v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- **Greedy metric-ball clustering**: for every finite simple graph `G` on `n` vertices and `m`
edges, every `ε > 0`, and every integer `R ≥ 1`, there exists a finite ball cover `B` with distinct
centers such that:
* every ball `(c, r) ∈ B` has radius `R ≤ r ≤ 2 ^ (10 / ε) * R`;
* every vertex lies in at most `3 / ε + 1` half-balls `G.metricBallFinset c (r / 2)`;
* the sum of half-ball sizes is at most `(3 / ε + 1) * n`;
* every ball `(c, r) ∈ B` satisfies `|B(c, 4r)| ≤ n ^ ε * |B(c, r / 2)|` and
  `vol(B(c, 4r)) ≤ n ^ ε * vol(B(c, r / 2))`;
* the sum of `4r`-ball sizes is at most `(3 / ε + 1) * n ^ (1 + ε)` and the sum of `4r`-ball
  volumes is at most `(3 / ε + 1) * (2 * m) * n ^ ε`. -/
theorem exists_ball_clustering (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) {R : ℕ} (hR : 1 ≤ R) :
    ∃ B : Finset (V × ℕ),
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁.1 = b₂.1 → b₁ = b₂) ∧
      G.IsBallCover B ∧
      (∀ b ∈ B, R ≤ b.2 ∧ (b.2 : ℝ) ≤ (2 : ℝ) ^ (10 / ε) * (R : ℝ)) ∧
      (∀ v : V, ((B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card : ℝ) ≤
        3 / ε + 1) ∧
      (∑ b ∈ B, (G.metricBallFinset b.1 (b.2 / 2)).card : ℝ) ≤
        (3 / ε + 1) * (Fintype.card V : ℝ) ∧
      (∀ b ∈ B, ((G.metricBallFinset b.1 (4 * b.2)).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ ε * ((G.metricBallFinset b.1 (b.2 / 2)).card : ℝ)) ∧
      (∀ b ∈ B, (G.vertexVol (G.metricBallFinset b.1 (4 * b.2)) : ℝ) ≤
        (Fintype.card V : ℝ) ^ ε * (G.vertexVol (G.metricBallFinset b.1 (b.2 / 2)) : ℝ)) ∧
      (∑ b ∈ B, (G.metricBallFinset b.1 (4 * b.2)).card : ℝ) ≤
        (3 / ε + 1) * (Fintype.card V : ℝ) ^ (1 + ε) ∧
      (∑ b ∈ B, G.vertexVol (G.metricBallFinset b.1 (4 * b.2)) : ℝ) ≤
        (3 / ε + 1) * (2 * (G.edgeFinset.card : ℝ)) * (Fintype.card V : ℝ) ^ ε := by
  by_cases hV0 : Fintype.card V = 0
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have h1e : (1 : ℝ) + ε ≠ 0 := by linarith
    refine ⟨∅, by simp, fun v ↦ hEmpty.elim v, by simp, fun v ↦ hEmpty.elim v, ?_,
      by simp, by simp, ?_, ?_⟩
    · simp only [Finset.sum_empty, Nat.cast_zero, hV0, mul_zero, le_refl]
    · simp only [Finset.sum_empty, Nat.cast_zero, hV0, Real.zero_rpow h1e, mul_zero, le_refl]
    · simp only [Finset.sum_empty, Nat.cast_zero, hV0, Real.zero_rpow hε.ne', mul_zero, le_refl]
  · have hV : 1 ≤ Fintype.card V := Nat.one_le_iff_ne_zero.mpr hV0
    let tOf : V → ℕ := fun c ↦ Classical.choose (exists_ballGood G hε R hV c)
    have ht_spec : ∀ c : V, ballGood G ε R c (tOf c) :=
      fun c ↦ (Classical.choose_spec (exists_ballGood G hε R hV c)).2
    have ht_le : ∀ c : V, tOf c ≤ Nat.floor (3 / ε) :=
      fun c ↦ (Classical.choose_spec (exists_ballGood G hε R hV c)).1
    obtain ⟨B, hcov, hrad, hdisj⟩ := exists_greedy_ball_cover G (R := R) tOf
      (Fintype.card V) ∅ (Or.inr (Finset.card_le_univ _)) (by simp) (by simp)
    have hdistinct : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁.1 = b₂.1 → b₁ = b₂ := fun b₁ hb₁ b₂ hb₂ heq ↦
      Prod.ext heq (by rw [hrad b₁ hb₁, hrad b₂ hb₂, heq])
    have h3pos : (0 : ℝ) ≤ 3 / ε := div_nonneg (by norm_num) hε.le
    have hrad_bounds : ∀ b ∈ B, R ≤ b.2 ∧ (b.2 : ℝ) ≤ (2 : ℝ) ^ (10 / ε) * (R : ℝ) := by
      intro b hb; rw [hrad b hb]
      have hR_pos : 0 < R := hR
      refine ⟨Nat.le_mul_of_pos_right R (pow_pos (by decide) _), ?_⟩
      have ht_real : (tOf b.1 : ℝ) ≤ 3 / ε :=
        (Nat.cast_le.mpr (ht_le b.1)).trans (Nat.floor_le h3pos)
      have hexp_le : ((3 * tOf b.1 : ℕ) : ℝ) ≤ 10 / ε := by
        push_cast
        have h9 : 3 * (3 / ε) = 9 / ε := by ring
        have h910 : 9 / ε ≤ 10 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
        linarith
      have hpow_eq :
          ((R * 8 ^ tOf b.1 : ℕ) : ℝ) = (2 : ℝ) ^ ((3 * tOf b.1 : ℕ) : ℝ) * (R : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm]
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
        (Nat.cast_nonneg R)
    have hcap : ∀ v : V,
        ((B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card : ℝ) ≤ 3 / ε + 1 := by
      intro v
      let F := B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)
      have hinj : Set.InjOn (fun b : V × ℕ ↦ tOf b.1) (F : Set (V × ℕ)) := by
        intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
        by_contra hne
        exact hdisj b₁ hb₁.1 b₂ hb₂.1 hne ⟨v, Finset.mem_inter.mpr ⟨hb₁.2, hb₂.2⟩⟩ heq
      have himg : F.image (fun b : V × ℕ ↦ tOf b.1) ⊆ Finset.Iic (Nat.floor (3 / ε)) := by
        intro t ht
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_Iic.mpr (ht_le b.1)
      have hcard_le : F.card ≤ Nat.floor (3 / ε) + 1 :=
        (Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card himg).trans_eq (Nat.card_Iic _))
      calc (F.card : ℝ) ≤ (Nat.floor (3 / ε) : ℝ) + 1 := by exact_mod_cast hcard_le
        _ ≤ 3 / ε + 1 := add_le_add_left (Nat.floor_le h3pos) 1
    have hhalf_sum : (∑ b ∈ B, (G.metricBallFinset b.1 (b.2 / 2)).card : ℝ) ≤
        (3 / ε + 1) * (Fintype.card V : ℝ) := by
      have hdouble : ∑ b ∈ B, (G.metricBallFinset b.1 (b.2 / 2)).card =
          ∑ v : V, (B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card := by
        simpa using sum_metricBallFinset_weight G B (fun _ ↦ 1)
      rw [← Nat.cast_sum, hdouble, Nat.cast_sum]
      calc ∑ v : V, ((B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card : ℝ)
          ≤ ∑ _v : V, (3 / ε + 1) := Finset.sum_le_sum fun v _ ↦ hcap v
        _ = (3 / ε + 1) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hgrow_size : ∀ b ∈ B, ((G.metricBallFinset b.1 (4 * b.2)).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ ε * ((G.metricBallFinset b.1 (b.2 / 2)).card : ℝ) :=
      fun b hb ↦ by rw [hrad b hb]; exact (ht_spec b.1).1
    have hgrow_vol : ∀ b ∈ B, (G.vertexVol (G.metricBallFinset b.1 (4 * b.2)) : ℝ) ≤
        (Fintype.card V : ℝ) ^ ε * (G.vertexVol (G.metricBallFinset b.1 (b.2 / 2)) : ℝ) :=
      fun b hb ↦ by rw [hrad b hb]; exact (ht_spec b.1).2
    have h4_size_sum : (∑ b ∈ B, (G.metricBallFinset b.1 (4 * b.2)).card : ℝ) ≤
        (3 / ε + 1) * (Fintype.card V : ℝ) ^ (1 + ε) := by
      have h2 : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ε =
          (Fintype.card V : ℝ) ^ (1 + ε) :=
        (Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith)).symm
      calc ∑ b ∈ B, ((G.metricBallFinset b.1 (4 * b.2)).card : ℝ)
          ≤ (Fintype.card V : ℝ) ^ ε *
              ∑ b ∈ B, ((G.metricBallFinset b.1 (b.2 / 2)).card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hgrow_size
        _ ≤ (Fintype.card V : ℝ) ^ ε * ((3 / ε + 1) * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left hhalf_sum (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (3 / ε + 1) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ε) := by ring
        _ = (3 / ε + 1) * (Fintype.card V : ℝ) ^ (1 + ε) := by rw [h2]
    have h4_vol_sum : (∑ b ∈ B, G.vertexVol (G.metricBallFinset b.1 (4 * b.2)) : ℝ) ≤
        (3 / ε + 1) * (2 * (G.edgeFinset.card : ℝ)) * (Fintype.card V : ℝ) ^ ε := by
      have hhalf_vol : (∑ b ∈ B, (G.vertexVol (G.metricBallFinset b.1 (b.2 / 2)) : ℝ)) ≤
          (3 / ε + 1) * (2 * (G.edgeFinset.card : ℝ)) := by
        simp_rw [vertexVol_def]
        rw [← Nat.cast_sum, sum_metricBallFinset_weight G B (fun v ↦ G.degree v), Nat.cast_sum]
        calc ∑ v : V,
              (((B.filter fun b ↦ v ∈ G.metricBallFinset b.1 (b.2 / 2)).card * G.degree v : ℕ) : ℝ)
            ≤ ∑ v : V, (3 / ε + 1) * (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by
              rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (hcap v) (Nat.cast_nonneg _)
          _ = (3 / ε + 1) * ∑ v : V, (G.degree v : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = (3 / ε + 1) * (2 * (G.edgeFinset.card : ℝ)) := by
              congr 1; exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc ∑ b ∈ B, (G.vertexVol (G.metricBallFinset b.1 (4 * b.2)) : ℝ)
          ≤ (Fintype.card V : ℝ) ^ ε *
              ∑ b ∈ B, (G.vertexVol (G.metricBallFinset b.1 (b.2 / 2)) : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hgrow_vol
        _ ≤ (Fintype.card V : ℝ) ^ ε * ((3 / ε + 1) * (2 * (G.edgeFinset.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hhalf_vol (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (3 / ε + 1) * (2 * (G.edgeFinset.card : ℝ)) * (Fintype.card V : ℝ) ^ ε := by ring
    exact ⟨B, hdistinct, hcov, hrad_bounds, hcap, hhalf_sum, hgrow_size, hgrow_vol, h4_size_sum,
      h4_vol_sum⟩

end BallClustering

/-! ### Shortest-path partitioning -/

section PathPartition

private def subwalkFromTo {s t : V} {G : SimpleGraph V} (p : G.Walk s t) (a b : ℕ)
    (hab : a ≤ b) : G.Walk (p.getVert a) (p.getVert b) :=
  ((p.drop a).take (b - a)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hab])

private lemma subwalkFromTo_isSubwalk {s t : V} {G : SimpleGraph V} (p : G.Walk s t) (a b : ℕ)
    (hab : a ≤ b) : (subwalkFromTo p a b hab).IsSubwalk p := by
  dsimp only [subwalkFromTo]
  exact ((Walk.isSubwalk_take (p.drop a) (b - a)).trans (Walk.isSubwalk_drop p a)).copy
    rfl (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hab]) rfl rfl

private lemma subwalkFromTo_length {s t : V} {G : SimpleGraph V} (p : G.Walk s t) {a b : ℕ}
    (hab : a ≤ b) (hbp : b ≤ p.length) : (subwalkFromTo p a b hab).length = b - a := by
  dsimp only [subwalkFromTo]
  rw [Walk.length_copy, Walk.take_length, Walk.drop_length]
  omega

private lemma exists_idx_pathPartition {s t : V} (G : SimpleGraph V) (B : Finset (V × ℕ))
    (hcov : G.IsBallCover B) {R : ℕ} (hR1 : 1 ≤ R) (hR : ∀ b ∈ B, R ≤ b.2)
    (p : G.Walk s t) :
    ∀ (m k : ℕ), k ≤ p.length → p.length - k ≤ m →
      ∃ (l : ℕ) (idx : Fin (l + 1) → ℕ) (balls : Fin l → V × ℕ),
        idx 0 = k ∧
        idx (Fin.last l) = p.length ∧
        StrictMono idx ∧
        (∀ i : Fin l, balls i ∈ B) ∧
        (∀ i : Fin l, p.getVert (idx i.castSucc) ∈ G.metricBall (balls i).1 (balls i).2 ∧
          p.getVert (idx i.succ) ∈ G.metricBall (balls i).1 (2 * (balls i).2)) ∧
        (∀ i : Fin l, ∀ j : ℕ, idx i.succ < j → j ≤ p.length →
          p.getVert j ∉ G.metricBall (balls i).1 (2 * (balls i).2)) := by
  intro m
  induction m with
  | zero =>
    intro k hk hrem
    have hkeq : k = p.length := by omega
    refine ⟨0, fun _ ↦ p.length, Fin.elim0, hkeq.symm, rfl, ?_, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    intro i j hij
    exact absurd hij (by omega)
  | @succ m ih =>
    intro k hk hrem
    by_cases hkeq : k = p.length
    · refine ⟨0, fun _ ↦ p.length, Fin.elim0, hkeq.symm, rfl, ?_, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      intro i j hij
      exact absurd hij (by omega)
    · have hkp : k < p.length := lt_of_le_of_ne hk hkeq
      obtain ⟨b, hbB, hkb⟩ := hcov (p.getVert k)
      classical
      let S : Finset ℕ :=
        (Finset.range (p.length + 1)).filter fun j ↦ p.getVert j ∈ G.metricBall b.1 (2 * b.2)
      have hkS : k ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
          G.metricBall_mono (by omega : b.2 ≤ 2 * b.2) hkb⟩
      let k' : ℕ := S.max' ⟨k, hkS⟩
      have hk'S : k' ∈ S := Finset.max'_mem S ⟨k, hkS⟩
      have hk'_le : k' ≤ p.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk'S).1)
      have hk'_ball : p.getVert k' ∈ G.metricBall b.1 (2 * b.2) := (Finset.mem_filter.mp hk'S).2
      have hk'_max : ∀ j : ℕ, k' < j → j ≤ p.length → p.getVert j ∉ G.metricBall b.1 (2 * b.2) := by
        intro j hkj hjp hmem
        have hjS : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjp), hmem⟩
        exact absurd (Finset.le_max' S j hjS) (not_le_of_gt hkj)
      have hk_lt_k' : k < k' := by
        have hk_le_k' : k ≤ k' := Finset.le_max' S k hkS
        rcases eq_or_lt_of_le hk_le_k' with hkk' | hlt
        · exfalso
          have hsucc_le : k' + 1 ≤ p.length := by omega
          have hnot_succ : p.getVert (k' + 1) ∉ G.metricBall b.1 (2 * b.2) :=
            hk'_max (k' + 1) (Nat.lt_succ_self k') hsucc_le
          have hadj : G.Adj (p.getVert k') (p.getVert (k' + 1)) :=
            p.adj_getVert_succ (by omega)
          have h1 : G.edist b.1 (p.getVert (k' + 1)) ≤ G.edist b.1 (p.getVert k') + 1 := by
            have := G.edist_triangle (u := b.1) (v := p.getVert k') (w := p.getVert (k' + 1))
            rwa [edist_eq_one_iff_adj.mpr hadj] at this
          have h2 : ((2 * b.2 : ℕ) : ℕ∞) < G.edist b.1 (p.getVert (k' + 1)) := by
            simpa only [mem_metricBall_iff, not_le] using hnot_succ
          have hkb' : G.edist b.1 (p.getVert k') ≤ (b.2 : ℕ∞) := by
            rw [← hkk']
            exact hkb
          have hrb : 1 ≤ b.2 := hR1.trans (hR b hbB)
          have hle_sum : G.edist b.1 (p.getVert k') + 1 ≤ ((2 * b.2 : ℕ) : ℕ∞) := by
            calc G.edist b.1 (p.getVert k') + 1 ≤ (b.2 : ℕ∞) + 1 := add_le_add hkb' le_rfl
              _ = ((b.2 + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
              _ ≤ ((2 * b.2 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
          exact not_lt_of_ge (h1.trans hle_sum) h2
        · exact hlt
      obtain ⟨l', idx', balls', h0', hlast', hmono', hB', hhost', hmax'⟩ :=
        ih k' hk'_le (by omega)
      refine ⟨l' + 1, Fin.cons k idx', Fin.cons b balls', by simp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show Fin.last (l' + 1) = (Fin.last l').succ from rfl, Fin.cons_succ]
        exact hlast'
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hle : idx' 0 ≤ idx' j' := hmono'.monotone (Fin.zero_le j')
            omega
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j' =>
            simp only [Fin.cons_succ]
            exact hmono' (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        induction i using Fin.cases with
        | zero => simpa using hbB
        | succ i' => simpa using hB' i'
      · intro i
        induction i using Fin.cases with
        | zero =>
          simpa [h0'] using ⟨hkb, hk'_ball⟩
        | succ i' =>
          rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
          exact hhost' i'
      · intro i j hlt hjp
        induction i using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, h0'] at hlt
          rw [Fin.cons_zero]
          exact hk'_max j hlt hjp
        | succ i' =>
          rw [Fin.cons_succ] at hlt
          rw [Fin.cons_succ]
          exact hmax' i' j hlt hjp

private lemma fin_sum_sub_strictMono {l : ℕ} {idx : Fin (l + 1) → ℕ} (hmono : StrictMono idx) :
    ∑ i : Fin l, (idx i.succ - idx i.castSucc) = idx (Fin.last l) - idx 0 := by
  have hsum_range : ∀ k : ℕ, (hk : k ≤ l) →
      ∑ i ∈ Finset.range k,
        (if hi : i < l then idx ⟨i + 1, by omega⟩ - idx ⟨i, by omega⟩ else 0) =
        idx ⟨k, Nat.lt_succ_of_le hk⟩ - idx 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | @succ k ih =>
      intro hk
      have hkl : k < l := hk
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk),
        dite_eq_left_of_eq_true (eq_true hkl)]
      have h1 : idx 0 ≤ idx ⟨k, by omega⟩ := hmono.monotone (Fin.zero_le _)
      have h2 : idx ⟨k, by omega⟩ ≤ idx ⟨k + 1, by omega⟩ :=
        hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
      omega
  have hbij : ∑ i : Fin l, (idx i.succ - idx i.castSucc) =
      ∑ i ∈ Finset.range l,
        (if hi : i < l then idx ⟨i + 1, by omega⟩ - idx ⟨i, by omega⟩ else 0) :=
    Finset.sum_bij (fun (i : Fin l) _ ↦ (i : ℕ))
      (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl)
  exact hbij.trans (hsum_range l le_rfl)

/-- **Shortest-path partitioning**: given a ball cover `B` of `G` with minimum ball radius at
least `R ≥ 1` and a shortest walk `p : G.Walk s t`, there exist `l ≤ p.length / R + 1` subwalks
`segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)` of `p` hosted by pairwise
distinct balls `balls i ∈ B` such that:
* `verts` appears in strictly increasing index order `idx` along `p`, with `verts 0 = s`,
  `verts (Fin.last l) = t`, and `G.dist (verts i) (verts j) = idx j - idx i` for all `i ≤ j`;
* every `segs i` is a shortest walk with support inside
  `G.metricBall (balls i).1 (4 * (balls i).2)`, and every shortest walk between `verts i.castSucc`
  and `verts i.succ` lies in `G.metricBall (balls i).1 (4 * (balls i).2)`;
* every non-final segment has length at least `R`, so `l ≤ p.length / R + 1` (and over `ℝ`,
  `(l : ℝ) ≤ (p.length : ℝ) / (R : ℝ) + 1`). -/
theorem exists_pathPartition {s t : V} (G : SimpleGraph V) (B : Finset (V × ℕ))
    (hcov : G.IsBallCover B) {R : ℕ} (hR1 : 1 ≤ R) (hR : ∀ b ∈ B, R ≤ b.2)
    (p : G.Walk s t) (hp : p.length = G.dist s t) :
    ∃ (l : ℕ) (verts : Fin (l + 1) → V) (balls : Fin l → V × ℕ)
      (segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ))
      (idx : Fin (l + 1) → ℕ),
      G.IsPathPartition B p verts balls segs ∧
      verts 0 = s ∧
      verts (Fin.last l) = t ∧
      idx 0 = 0 ∧
      idx (Fin.last l) = p.length ∧
      StrictMono idx ∧
      (∀ i : Fin (l + 1), verts i = p.getVert (idx i)) ∧
      (∀ i : Fin l, balls i ∈ B) ∧
      (∀ i : Fin l, (segs i).IsSubwalk p) ∧
      (∀ i : Fin l, (segs i).length = idx i.succ - idx i.castSucc) ∧
      (∀ i : Fin l, (segs i).length = G.dist (verts i.castSucc) (verts i.succ)) ∧
      (∀ i j : Fin (l + 1), i ≤ j → G.dist (verts i) (verts j) = idx j - idx i) ∧
      (∑ i : Fin l, (segs i).length = p.length) ∧
      (∀ i : Fin l, verts i.castSucc ∈ G.metricBall (balls i).1 (balls i).2 ∧
        verts i.succ ∈ G.metricBall (balls i).1 (2 * (balls i).2)) ∧
      Function.Injective balls ∧
      (∀ i : Fin l, ∀ u ∈ (segs i).support, u ∈ G.metricBall (balls i).1 (4 * (balls i).2)) ∧
      (∀ i : Fin l, ∀ q : G.Walk (verts i.castSucc) (verts i.succ),
        q.length = G.dist (verts i.castSucc) (verts i.succ) →
        ∀ u ∈ q.support, u ∈ G.metricBall (balls i).1 (4 * (balls i).2)) ∧
      (∀ i : Fin l, (i : ℕ) + 1 < l → R ≤ (segs i).length) ∧
      l ≤ p.length / R + 1 ∧
      (l : ℝ) ≤ (p.length : ℝ) / (R : ℝ) + 1 := by
  obtain ⟨l, idx, balls, h0, hlast, hmono, hB, hhost, hmax⟩ :=
    exists_idx_pathPartition G B hcov hR1 hR p p.length 0 (Nat.zero_le _) le_rfl
  let verts : Fin (l + 1) → V := fun i ↦ p.getVert (idx i)
  have hidx_le : ∀ i : Fin (l + 1), idx i ≤ p.length := fun i ↦
    hlast ▸ hmono.monotone (Fin.le_last i)
  let segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ) := fun i ↦
    subwalkFromTo p (idx i.castSucc) (idx i.succ) (hmono.monotone i.castSucc_le_succ)
  have hsegs_sub : ∀ i : Fin l, (segs i).IsSubwalk p := fun i ↦
    subwalkFromTo_isSubwalk p (idx i.castSucc) (idx i.succ) (hmono.monotone i.castSucc_le_succ)
  have hsegs_len : ∀ i : Fin l, (segs i).length = idx i.succ - idx i.castSucc := fun i ↦
    subwalkFromTo_length p (hmono.monotone i.castSucc_le_succ) (hidx_le i.succ)
  have hsegs_dist : ∀ i : Fin l, (segs i).length = G.dist (verts i.castSucc) (verts i.succ) :=
    fun i ↦ length_eq_dist_of_subwalk hp (hsegs_sub i)
  have hdist_pair : ∀ i j : Fin (l + 1), i ≤ j → G.dist (verts i) (verts j) = idx j - idx i :=
    fun i j hij ↦ (length_eq_dist_of_subwalk hp
      (subwalkFromTo_isSubwalk p (idx i) (idx j) (hmono.monotone hij))).symm.trans
      (subwalkFromTo_length p (hmono.monotone hij) (hidx_le j))
  have hsum : ∑ i : Fin l, (segs i).length = p.length := by
    calc ∑ i : Fin l, (segs i).length
        = ∑ i : Fin l, (idx i.succ - idx i.castSucc) := Finset.sum_congr rfl fun i _ ↦ hsegs_len i
      _ = idx (Fin.last l) - idx 0 := fin_sum_sub_strictMono hmono
      _ = p.length := by rw [hlast, h0, Nat.sub_zero]
  have hinj : Function.Injective balls := by
    have hlt_ne : ∀ {i j : Fin l}, i < j → balls i ≠ balls j := fun {i j} hlt hij ↦
      hmax i (idx j.succ) (hmono (Fin.succ_lt_succ_iff.mpr hlt)) (hidx_le j.succ)
        (hij ▸ (hhost j).2)
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_ne hlt)
    · rfl
    · exact absurd hij.symm (hlt_ne hgt)
  have h4r_all : ∀ i : Fin l, ∀ q : G.Walk (verts i.castSucc) (verts i.succ),
      q.length = G.dist (verts i.castSucc) (verts i.succ) →
      ∀ u ∈ q.support, u ∈ G.metricBall (balls i).1 (4 * (balls i).2) := by
    intro i q hq u hu
    refine G.walk_support_subset_metricBall_of_length_le q ?_ u hu
    have hq_edist : (q.length : ℕ∞) = G.edist (verts i.castSucc) (verts i.succ) := by
      rw [hq, q.reachable.coe_dist_eq_edist]
    have htri : G.edist (verts i.castSucc) (verts i.succ) ≤
        G.edist (balls i).1 (verts i.castSucc) + G.edist (balls i).1 (verts i.succ) := by
      rw [edist_comm (u := (balls i).1) (v := verts i.castSucc)]
      exact G.edist_triangle
    calc G.edist (balls i).1 (verts i.castSucc) + (q.length : ℕ∞)
        ≤ G.edist (balls i).1 (verts i.castSucc) +
            (G.edist (balls i).1 (verts i.castSucc) + G.edist (balls i).1 (verts i.succ)) :=
          add_le_add le_rfl (hq_edist.le.trans htri)
      _ ≤ ((balls i).2 : ℕ∞) + (((balls i).2 : ℕ∞) + ((2 * (balls i).2 : ℕ) : ℕ∞)) :=
          add_le_add (hhost i).1 (add_le_add (hhost i).1 (hhost i).2)
      _ = ((4 * (balls i).2 : ℕ) : ℕ∞) := by push_cast; ring
  have h4r_seg : ∀ i : Fin l, ∀ u ∈ (segs i).support,
      u ∈ G.metricBall (balls i).1 (4 * (balls i).2) := fun i u hu ↦
    h4r_all i (segs i) (hsegs_dist i) u hu
  have hnonfinal : ∀ i : Fin l, (i : ℕ) + 1 < l → R ≤ (segs i).length := by
    intro i hi
    have hidx_lt : idx i.succ < p.length := hlast ▸ hmono (Fin.lt_def.mpr (by simpa using hi))
    have hnot_next : p.getVert (idx i.succ + 1) ∉ G.metricBall (balls i).1 (2 * (balls i).2) :=
      hmax i (idx i.succ + 1) (Nat.lt_succ_self _) hidx_lt
    have h1 : G.edist (balls i).1 (p.getVert (idx i.succ + 1)) ≤
        G.edist (balls i).1 (verts i.succ) + 1 := by
      have := G.edist_triangle
        (u := (balls i).1) (v := verts i.succ) (w := p.getVert (idx i.succ + 1))
      rwa [edist_eq_one_iff_adj.mpr (p.adj_getVert_succ hidx_lt)] at this
    have h2 : ((2 * (balls i).2 : ℕ) : ℕ∞) < G.edist (balls i).1 (p.getVert (idx i.succ + 1)) := by
      simpa only [mem_metricBall_iff, not_le] using hnot_next
    have hed_eq : ((2 * (balls i).2 : ℕ) : ℕ∞) ≤ G.edist (balls i).1 (verts i.succ) := by
      have hsucc_lt := lt_of_lt_of_le h2 h1
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hhost i).2)
      rw [← hd] at hsucc_lt ⊢
      norm_cast at hsucc_lt ⊢; omega
    have hle_sum : ((2 * (balls i).2 : ℕ) : ℕ∞) ≤
        ((balls i).2 : ℕ∞) + ((segs i).length : ℕ∞) :=
      hed_eq.trans (G.edist_triangle.trans (add_le_add (hhost i).1 (segs i).edist_le))
    have hnat : 2 * (balls i).2 ≤ (balls i).2 + (segs i).length := by norm_cast at hle_sum
    exact (hR (balls i) (hB i)).trans (by omega)
  have hl_nat : l ≤ p.length / R + 1 := by
    cases l with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hm_mul : m * R ≤ p.length := by
        calc m * R = ∑ _i : Fin m, R := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin m, (segs i.castSucc).length :=
              Finset.sum_le_sum fun i _ ↦ hnonfinal i.castSucc (by simp [i.isLt])
          _ ≤ ∑ i : Fin (m + 1), (segs i).length := by
              rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
          _ = p.length := hsum
      exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr hm_mul) 1
  have hl_real : (l : ℝ) ≤ (p.length : ℝ) / (R : ℝ) + 1 := by
    have hdiv : ((p.length / R : ℕ) : ℝ) ≤ (p.length : ℝ) / (R : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < R) : (0 : ℝ) < R)]
      exact_mod_cast Nat.div_mul_le_self p.length R
    have hcast : (l : ℝ) ≤ ((p.length / R : ℕ) : ℝ) + 1 := by exact_mod_cast hl_nat
    linarith
  have hpart : G.IsPathPartition B p verts balls segs :=
    ⟨by simp [verts, h0], by simp [verts, hlast], hB, hsegs_sub, hsegs_dist, hsum, hhost⟩
  exact ⟨l, verts, balls, segs, idx, hpart, hpart.verts_zero, hpart.verts_last, h0, hlast, hmono,
    fun _ ↦ rfl, hB, hsegs_sub, hsegs_len, hsegs_dist, hdist_pair, hsum, hhost, hinj, h4r_seg,
    h4r_all, hnonfinal, hl_nat, hl_real⟩

end PathPartition

/-! ### Non-vacuity `[Nontrivial]` witnesses -/

section Witnesses

private lemma pathGraph3_adj_01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]

private lemma pathGraph3_adj_12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]

private lemma pathGraph3_not_adj_02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]

private lemma pathGraph3_edist_02 : (pathGraph 3).edist 0 2 = 2 := by
  refine edist_eq_two_iff.mpr ⟨by decide, pathGraph3_not_adj_02, ⟨1, ?_⟩⟩
  exact ⟨pathGraph3_adj_01, pathGraph3_adj_12.symm⟩

private def pathGraph3Walk02 : (pathGraph 3).Walk 0 2 :=
  Walk.cons pathGraph3_adj_01 (Walk.cons pathGraph3_adj_12 Walk.nil)

private lemma pathGraph3Walk02_length : pathGraph3Walk02.length = 2 := rfl

private lemma pathGraph3_dist_02 : (pathGraph 3).dist 0 2 = 2 := by
  simp [SimpleGraph.dist, pathGraph3_edist_02]

/-- Positive nontrivial witness for `IsBallCover`: `{(1, 1)}` is a ball cover of `pathGraph 3`. -/
theorem exists_nontrivial_isBallCover_witness :
    ∃ (G : SimpleGraph (Fin 3)) (B : Finset (Fin 3 × ℕ)), G.IsBallCover B ∧ B.card < 3 := by
  refine ⟨pathGraph 3, {(1, 1)}, fun v ↦ ⟨(1, 1), Finset.mem_singleton_self _, ?_⟩, by decide⟩
  fin_cases v
  · exact mem_metricBall_iff.mpr (le_of_eq (edist_eq_one_iff_adj.mpr pathGraph3_adj_01.symm))
  · exact (pathGraph 3).self_mem_metricBall 1 1
  · exact mem_metricBall_iff.mpr (le_of_eq (edist_eq_one_iff_adj.mpr pathGraph3_adj_12))

/-- Negative nontrivial witness for `IsBallCover`: `{(0, 1)}` is not a ball cover of
`pathGraph 3`. -/
theorem exists_nontrivial_not_isBallCover_witness :
    ∃ (G : SimpleGraph (Fin 3)) (B : Finset (Fin 3 × ℕ)), B.Nonempty ∧ ¬ G.IsBallCover B := by
  refine ⟨pathGraph 3, {(0, 1)}, Finset.singleton_nonempty _, fun h ↦ ?_⟩
  obtain ⟨b, hb, h2⟩ := h 2
  rw [Finset.mem_singleton] at hb
  subst hb
  rw [mem_metricBall_iff, pathGraph3_edist_02] at h2
  exact absurd h2 (by decide)

/-- Positive nontrivial witness for `IsPathPartition`: the ball cover `{(1, 1)}` hosts the
shortest `0`–`2` path in `pathGraph 3` as a single segment. -/
theorem exists_nontrivial_isPathPartition_witness :
    ∃ (G : SimpleGraph (Fin 3)) (B : Finset (Fin 3 × ℕ)) (s t : Fin 3) (p : G.Walk s t)
      (l : ℕ) (verts : Fin (l + 1) → Fin 3) (balls : Fin l → Fin 3 × ℕ)
      (segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)),
      1 ≤ l ∧ G.IsPathPartition B p verts balls segs := by
  let verts : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
  refine ⟨pathGraph 3, {(1, 1)}, 0, 2, pathGraph3Walk02, 1, verts, fun _ ↦ (1, 1),
    fun i ↦ pathGraph3Walk02.copy (by fin_cases i; rfl) (by fin_cases i; rfl), le_rfl, ?_⟩
  refine ⟨rfl, rfl, fun _ ↦ Finset.mem_singleton_self _,
    fun i ↦ (Walk.isSubwalk_rfl _).copy _ _ rfl rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    simp [verts, pathGraph3Walk02_length, pathGraph3_dist_02]
  · simp [pathGraph3Walk02_length]
  · intro i
    fin_cases i
    refine ⟨?_, ?_⟩
    · exact mem_metricBall_iff.mpr (le_of_eq (edist_eq_one_iff_adj.mpr pathGraph3_adj_01.symm))
    · refine (pathGraph 3).metricBall_mono (by decide : 1 ≤ 2 * 1) ?_
      exact mem_metricBall_iff.mpr (le_of_eq (edist_eq_one_iff_adj.mpr pathGraph3_adj_12))

/-- Negative nontrivial witness for `IsPathPartition`: `{(0, 0)}` does not host the shortest
`0`–`2` path in `pathGraph 3`. -/
theorem exists_nontrivial_not_isPathPartition_witness :
    ∃ (G : SimpleGraph (Fin 3)) (B : Finset (Fin 3 × ℕ)) (s t : Fin 3) (p : G.Walk s t)
      (l : ℕ) (verts : Fin (l + 1) → Fin 3) (balls : Fin l → Fin 3 × ℕ)
      (segs : (i : Fin l) → G.Walk (verts i.castSucc) (verts i.succ)),
      B.Nonempty ∧ ¬ G.IsPathPartition B p verts balls segs := by
  let verts : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
  refine ⟨pathGraph 3, {(0, 0)}, 0, 2, pathGraph3Walk02, 1, verts, fun _ ↦ (0, 0),
    fun i ↦ pathGraph3Walk02.copy (by fin_cases i; rfl) (by fin_cases i; rfl),
    Finset.singleton_nonempty _, fun h ↦ ?_⟩
  have h2 := (h.2.2.2.2.2.2 0).2
  have hv1 : verts ((0 : Fin 1).succ) = 2 := rfl
  rw [hv1] at h2
  simp only [mul_zero, metricBall_zero, Set.mem_singleton_iff] at h2
  exact absurd h2 (by decide)

end Witnesses

end SimpleGraph
