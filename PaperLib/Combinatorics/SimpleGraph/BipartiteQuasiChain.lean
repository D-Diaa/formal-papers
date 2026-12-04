module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
import Mathlib.Data.Finset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Bipartite Quasi-Chains, Bipartite Flips, and Bipartite Star Forests

This module develops *quasi-chains* and the *quasi-chain number*
(`PaperLib.SimpleGraph.ColoredBipartiteGraph.quasiChainNumber`), proving its linear equivalence
$\mathrm{ch}(G) \le \mathrm{qch}(G) \le 4\mathrm{ch}(G) + 2$ with ordinary chain
number on finite colored bipartite graphs, its symmetry under part swapping and bipartite
complementation, its extension and twin bounds, together with *bipartite flips*
(`IsBipartiteFlip`), *`q`-flips* (`IsBipartiteQFlip`), and *bipartite star forests*
(`IsBipartiteStarForest`) and their local degree characterization under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.HasQuasiChainOfLength`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.quasiChainNumber`: quasi-chains of length `k` and
  the maximum quasi-chain length of a colored bipartite graph.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteFlip`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteQFlip`: single and `q`-fold edge
  complementation across bipartite rectangles `A × B`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteStarForest`: bipartite graphs each of
  whose connected components is a star.

## Main results

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.chainNumber_le_quasiChainNumber`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.quasiChainNumber_le_four_mul_chainNumber_add_two`:
  for every finite colored bipartite graph `G`,
  `chainNumber G.toSimpleGraph ≤ G.quasiChainNumber ≤ 4 * chainNumber G.toSimpleGraph + 2`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.quasiChainNumber_swap`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.quasiChainNumber_bipCompl`: invariance of the
  quasi-chain number under part swapping and bipartite complementation.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.hasQuasiChainOfLength_succ_of_induce_pure`:
  extending a quasi-chain on `G.induce A B` by a pair `(x, y)` pure of opposite polarities to
  `B` and `A`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_two_flip_empty_of_quasiChainNumber_le_two`:
  every finite bipartite graph of quasi-chain number at most `2` reduces to the edgeless graph by
  at most `2` bipartite flips.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsBipartiteQFlip.symm`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.isBipartiteQFlip_of_pairwise_disjoint_list`:
  symmetry and disjoint-rectangle composition of `q`-flips.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.isBipartiteStarForest_iff_forall_adj_unique`: a
  colored bipartite graph is a star forest iff every edge has at least one endpoint of degree `1`.

## References

* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph.ColoredBipartiteGraph

variable {X Y : Type*}

/-- A colored bipartite graph `G : ColoredBipartiteGraph X Y` has a *quasi-chain of length `k`* if
there exist sequences `a : Fin k → X` and `b : Fin k → Y` (not necessarily injective) such that for
every `i : Fin k`, either `a i` is adjacent to `b j` and `a j` is non-adjacent to `b i` for all
`j < i`, or `a i` is non-adjacent to `b j` and `a j` is adjacent to `b i` for all `j < i`. -/
@[expose]
def HasQuasiChainOfLength (G : ColoredBipartiteGraph X Y) (k : ℕ) : Prop :=
  ∃ (a : Fin k → X) (b : Fin k → Y),
    ∀ i : Fin k,
      (∀ j : Fin k, j < i → G.Adj (a i) (b j) ∧ ¬G.Adj (a j) (b i)) ∨
      (∀ j : Fin k, j < i → ¬G.Adj (a i) (b j) ∧ G.Adj (a j) (b i))

/-- Every colored bipartite graph has a quasi-chain of length `0`. -/
@[simp]
theorem hasQuasiChainOfLength_zero (G : ColoredBipartiteGraph X Y) : G.HasQuasiChainOfLength 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩

/-- Downward monotonicity of `HasQuasiChainOfLength`. -/
theorem HasQuasiChainOfLength.anti {G : ColoredBipartiteGraph X Y} {k l : ℕ} (hlk : l ≤ k)
    (h : G.HasQuasiChainOfLength k) : G.HasQuasiChainOfLength l := by
  obtain ⟨a, b, hqc⟩ := h
  refine ⟨a ∘ Fin.castLE hlk, b ∘ Fin.castLE hlk, fun i ↦ ?_⟩
  rcases hqc (Fin.castLE hlk i) with h1 | h2
  · exact Or.inl fun j hj ↦ h1 (Fin.castLE hlk j) (by simpa using hj)
  · exact Or.inr fun j hj ↦ h2 (Fin.castLE hlk j) (by simpa using hj)

/-- Symmetry of `HasQuasiChainOfLength` under swapping the left and right vertex parts. -/
theorem hasQuasiChainOfLength_swap_iff (G : ColoredBipartiteGraph X Y) (k : ℕ) :
    G.swap.HasQuasiChainOfLength k ↔ G.HasQuasiChainOfLength k := by
  constructor
  · rintro ⟨b, a, hqc⟩
    refine ⟨a, b, fun i ↦ ?_⟩
    rcases hqc i with h1 | h2
    · exact Or.inr fun j hj ↦ ⟨(h1 j hj).2, (h1 j hj).1⟩
    · exact Or.inl fun j hj ↦ ⟨(h2 j hj).2, (h2 j hj).1⟩
  · rintro ⟨a, b, hqc⟩
    refine ⟨b, a, fun i ↦ ?_⟩
    rcases hqc i with h1 | h2
    · exact Or.inr fun j hj ↦ ⟨(h1 j hj).2, (h1 j hj).1⟩
    · exact Or.inl fun j hj ↦ ⟨(h2 j hj).2, (h2 j hj).1⟩

/-- Symmetry of `HasQuasiChainOfLength` under bipartite complementation. -/
theorem hasQuasiChainOfLength_bipCompl_iff (G : ColoredBipartiteGraph X Y) (k : ℕ) :
    G.bipCompl.HasQuasiChainOfLength k ↔ G.HasQuasiChainOfLength k := by
  constructor
  · rintro ⟨a, b, hqc⟩
    refine ⟨a, b, fun i ↦ ?_⟩
    rcases hqc i with h1 | h2
    · exact Or.inr fun j hj ↦ ⟨(h1 j hj).1, not_not.mp (h1 j hj).2⟩
    · exact Or.inl fun j hj ↦ ⟨not_not.mp (h2 j hj).1, (h2 j hj).2⟩
  · rintro ⟨a, b, hqc⟩
    refine ⟨a, b, fun i ↦ ?_⟩
    rcases hqc i with h1 | h2
    · exact Or.inr fun j hj ↦ ⟨not_not.mpr (h1 j hj).1, (h1 j hj).2⟩
    · exact Or.inl fun j hj ↦ ⟨(h2 j hj).1, not_not.mpr (h2 j hj).2⟩

/-- Lifting a quasi-chain from an induced bipartite subgraph `G.induce A B` into `G`. -/
theorem HasQuasiChainOfLength.of_induce {G : ColoredBipartiteGraph X Y} {A : Set X} {B : Set Y}
    {k : ℕ} (h : (G.induce A B).HasQuasiChainOfLength k) : G.HasQuasiChainOfLength k := by
  obtain ⟨a, b, hqc⟩ := h
  exact ⟨fun i ↦ (a i).1, fun i ↦ (b i).1, hqc⟩

/-- Monotonicity of `HasQuasiChainOfLength` under enlarging induced bipartite subsets. -/
theorem HasQuasiChainOfLength.mono_induce {G : ColoredBipartiteGraph X Y} {A₁ A₂ : Set X}
    {B₁ B₂ : Set Y} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) {k : ℕ}
    (h : (G.induce A₁ B₁).HasQuasiChainOfLength k) : (G.induce A₂ B₂).HasQuasiChainOfLength k := by
  obtain ⟨a, b, hqc⟩ := h
  exact ⟨fun i ↦ ⟨(a i).1, hA (a i).2⟩, fun i ↦ ⟨(b i).1, hB (b i).2⟩, hqc⟩

/-- Extending a quasi-chain of length `k` inside `G.induce A B` by a pair `(x, y)` that is pure
of opposite polarities to `B` and `A` produces a quasi-chain of length `k + 1` in `G`. -/
theorem hasQuasiChainOfLength_succ_of_induce_pure {G : ColoredBipartiteGraph X Y}
    {A : Set X} {B : Set Y} {k : ℕ}
    (h : (G.induce A B).HasQuasiChainOfLength k) (x : X) (y : Y)
    (hpure : ((∀ b ∈ B, G.Adj x b) ∧ (∀ a ∈ A, ¬G.Adj a y)) ∨
      ((∀ b ∈ B, ¬G.Adj x b) ∧ (∀ a ∈ A, G.Adj a y))) :
    G.HasQuasiChainOfLength (k + 1) := by
  obtain ⟨a, b, hqc⟩ := h
  let a' : Fin (k + 1) → X := Fin.snoc (fun i ↦ (a i).1) x
  let b' : Fin (k + 1) → Y := Fin.snoc (fun i ↦ (b i).1) y
  refine ⟨a', b', fun i ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · rcases hpure with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine Or.inl fun j hj ↦ ?_
      have hjlt : j.1 < k := by simpa [Fin.lt_def] using hj
      have hjcast : j = Fin.castSucc ⟨j.1, hjlt⟩ := Fin.ext rfl
      dsimp only [a', b']
      rw [hjcast, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hx _ (b ⟨j.1, hjlt⟩).2, hy _ (a ⟨j.1, hjlt⟩).2⟩
    · refine Or.inr fun j hj ↦ ?_
      have hjlt : j.1 < k := by simpa [Fin.lt_def] using hj
      have hjcast : j = Fin.castSucc ⟨j.1, hjlt⟩ := Fin.ext rfl
      dsimp only [a', b']
      rw [hjcast, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hx _ (b ⟨j.1, hjlt⟩).2, hy _ (a ⟨j.1, hjlt⟩).2⟩
  · rcases hqc i₀ with h1 | h2
    · refine Or.inl fun j hj ↦ ?_
      have hjlt : j.1 < k := lt_trans (by simpa [Fin.lt_def] using hj) i₀.2
      have hjcast : j = Fin.castSucc ⟨j.1, hjlt⟩ := Fin.ext rfl
      dsimp only [a', b']
      rw [hjcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h1 ⟨j.1, hjlt⟩ (by simpa [Fin.lt_def] using hj)
    · refine Or.inr fun j hj ↦ ?_
      have hjlt : j.1 < k := lt_trans (by simpa [Fin.lt_def] using hj) i₀.2
      have hjcast : j = Fin.castSucc ⟨j.1, hjlt⟩ := Fin.ext rfl
      dsimp only [a', b']
      rw [hjcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h2 ⟨j.1, hjlt⟩ (by simpa [Fin.lt_def] using hj)

/-- In any quasi-chain `(a, b)` of length `k`, no left vertex appears three times in `a`, so
`k ≤ 2 * Fintype.card X`. -/
theorem hasQuasiChainOfLength_bound [Fintype X] {G : ColoredBipartiteGraph X Y} {k : ℕ}
    (h : G.HasQuasiChainOfLength k) : k ≤ 2 * Fintype.card X := by
  classical
  obtain ⟨a, b, hqc⟩ := h
  have hfiber : ∀ x : X, (Finset.univ.filter fun i : Fin k ↦ a i = x).card ≤ 2 := by
    intro x
    by_contra hgt
    set S := Finset.univ.filter fun i : Fin k ↦ a i = x
    have hge3 : 3 ≤ S.card := by omega
    let emb := S.orderEmbOfFin rfl
    let r : Fin k := emb ⟨0, by omega⟩
    let s : Fin k := emb ⟨1, by omega⟩
    let t : Fin k := emb ⟨2, by omega⟩
    have hrs : r < s := emb.strictMono (by simp [Fin.lt_def])
    have hst : s < t := emb.strictMono (by simp [Fin.lt_def])
    have hrt : r < t := lt_trans hrs hst
    have har : a r = x := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).2
    have has : a s = x := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨1, by omega⟩)).2
    have hat : a t = x := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨2, by omega⟩)).2
    rcases hqc t with ht1 | ht2
    · have htr : G.Adj x (b r) := hat ▸ (ht1 r hrt).1
      have hts : G.Adj x (b s) := hat ▸ (ht1 s hst).1
      rcases hqc s with hs1 | hs2
      · exact (har ▸ (hs1 r hrs).2) hts
      · exact (has ▸ (hs2 r hrs).1) htr
    · have htr : ¬G.Adj x (b r) := hat ▸ (ht2 r hrt).1
      have hts : ¬G.Adj x (b s) := hat ▸ (ht2 s hst).1
      rcases hqc s with hs1 | hs2
      · exact htr (has ▸ (hs1 r hrs).1)
      · exact hts (har ▸ (hs2 r hrs).2)
  calc
    k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
    _ = ∑ x : X, (Finset.univ.filter fun i : Fin k ↦ a i = x).card :=
      (Finset.card_eq_sum_card_fiberwise (f := a) (t := Finset.univ)
        (fun i _ ↦ Finset.mem_univ (a i)))
    _ ≤ ∑ _x : X, 2 := Finset.sum_le_sum fun x _ ↦ hfiber x
    _ = 2 * Fintype.card X := by simp [mul_comm]

/-- Symmetric cardinality bound `k ≤ 2 * Fintype.card Y`. -/
theorem hasQuasiChainOfLength_bound_right [Fintype Y] {G : ColoredBipartiteGraph X Y} {k : ℕ}
    (h : G.HasQuasiChainOfLength k) : k ≤ 2 * Fintype.card Y :=
  hasQuasiChainOfLength_bound ((hasQuasiChainOfLength_swap_iff G k).mpr h)

/-- The *quasi-chain number* `G.quasiChainNumber` of a colored bipartite graph `G`. -/
noncomputable def quasiChainNumber (G : ColoredBipartiteGraph X Y) : ℕ :=
  sSup {k : ℕ | G.HasQuasiChainOfLength k}

/-- Every finite colored bipartite graph realizes its `quasiChainNumber`. -/
theorem hasQuasiChainOfLength_quasiChainNumber [Finite X] (G : ColoredBipartiteGraph X Y) :
    G.HasQuasiChainOfLength G.quasiChainNumber := by
  let _ : Fintype X := Fintype.ofFinite X
  have hne : {k : ℕ | G.HasQuasiChainOfLength k}.Nonempty := ⟨0, G.hasQuasiChainOfLength_zero⟩
  have hbdd : BddAbove {k : ℕ | G.HasQuasiChainOfLength k} :=
    ⟨2 * Fintype.card X, fun _ hk ↦ hasQuasiChainOfLength_bound hk⟩
  exact Nat.sSup_mem hne hbdd

/-- `k ≤ G.quasiChainNumber ↔ G.HasQuasiChainOfLength k` for finite `X`. -/
theorem le_quasiChainNumber_iff [Finite X] {G : ColoredBipartiteGraph X Y} {k : ℕ} :
    k ≤ G.quasiChainNumber ↔ G.HasQuasiChainOfLength k := by
  let _ : Fintype X := Fintype.ofFinite X
  have hbdd : BddAbove {l : ℕ | G.HasQuasiChainOfLength l} :=
    ⟨2 * Fintype.card X, fun _ hl ↦ hasQuasiChainOfLength_bound hl⟩
  exact ⟨fun hle ↦ (hasQuasiChainOfLength_quasiChainNumber G).anti hle, fun hk ↦ le_csSup hbdd hk⟩

/-- `G.quasiChainNumber ≤ k` iff no quasi-chain in `G` has length exceeding `k`. -/
theorem quasiChainNumber_le_iff [Finite X] {G : ColoredBipartiteGraph X Y} {k : ℕ} :
    G.quasiChainNumber ≤ k ↔ ∀ l : ℕ, G.HasQuasiChainOfLength l → l ≤ k :=
  ⟨fun hle _ hl ↦ (le_quasiChainNumber_iff.mpr hl).trans hle,
    fun h ↦ h G.quasiChainNumber (hasQuasiChainOfLength_quasiChainNumber G)⟩

/-- Invariance of `quasiChainNumber` under part swapping. -/
theorem quasiChainNumber_swap (G : ColoredBipartiteGraph X Y) :
    G.swap.quasiChainNumber = G.quasiChainNumber := by
  simp only [quasiChainNumber, hasQuasiChainOfLength_swap_iff]

/-- Invariance of `quasiChainNumber` under bipartite complementation. -/
theorem quasiChainNumber_bipCompl (G : ColoredBipartiteGraph X Y) :
    G.bipCompl.quasiChainNumber = G.quasiChainNumber := by
  simp only [quasiChainNumber, hasQuasiChainOfLength_bipCompl_iff]

/-- Monotonicity of `quasiChainNumber` for induced bipartite subgraphs. -/
theorem quasiChainNumber_induce_le [Finite X] (G : ColoredBipartiteGraph X Y)
    (A : Set X) (B : Set Y) : (G.induce A B).quasiChainNumber ≤ G.quasiChainNumber := by
  rw [quasiChainNumber_le_iff]
  intro l hl
  exact le_quasiChainNumber_iff.mpr hl.of_induce

/-- Monotonicity of `quasiChainNumber` under enlarging induced bipartite subsets. -/
theorem quasiChainNumber_induce_mono [Finite X] (G : ColoredBipartiteGraph X Y)
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    (G.induce A₁ B₁).quasiChainNumber ≤ (G.induce A₂ B₂).quasiChainNumber := by
  rw [quasiChainNumber_le_iff]
  intro l hl
  exact le_quasiChainNumber_iff.mpr (hl.mono_induce hA hB)

/-- Every chain of length `k` in `G.toSimpleGraph` yields a quasi-chain of length `k` in `G`. -/
theorem hasQuasiChainOfLength_of_hasChainOfLength {G : ColoredBipartiteGraph X Y} {k : ℕ}
    (h : HasChainOfLength G.toSimpleGraph k) : G.HasQuasiChainOfLength k := by
  obtain ⟨a, b, hadj⟩ := (hasChainOfLength_toSimpleGraph_iff G k).mp h
  let rev : Fin k → Fin k := fun r ↦ ⟨k - 1 - r.1, by omega⟩
  refine ⟨fun i ↦ a (rev i), fun i ↦ b (rev i), fun i ↦ Or.inl fun j hj ↦ ?_⟩
  have h1 : rev i ≤ rev j := by
    simp only [Fin.le_def, rev]; have := i.2; have := j.2; have := Fin.lt_def.mp hj; omega
  have h2 : ¬(rev j ≤ rev i) := by
    simp only [Fin.le_def, rev]; have := i.2; have := j.2; have := Fin.lt_def.mp hj; omega
  exact ⟨(hadj _ _).mpr h1, mt (hadj _ _).mp h2⟩

/-- Helper: any sequences `a : Fin m → X`, `b : Fin m → Y` satisfying `G.Adj (a r) (b s) ↔ r ≤ s`
are automatically injective and witness `HasChainOfLength G.toSimpleGraph m`. -/
private lemma hasChainOfLength_of_adj_iff_le {G : ColoredBipartiteGraph X Y} {m : ℕ}
    (a : Fin m → X) (b : Fin m → Y) (hadj : ∀ r s : Fin m, G.Adj (a r) (b s) ↔ r ≤ s) :
    HasChainOfLength G.toSimpleGraph m := by
  rw [hasChainOfLength_toSimpleGraph_iff]
  have ha : Function.Injective a := by
    intro r₁ r₂ heq
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have h1 : G.Adj (a r₂) (b r₁) := heq ▸ (hadj r₁ r₁).mpr le_rfl
    exact not_le_of_gt hlt ((hadj r₂ r₁).mp h1)
  have hb : Function.Injective b := by
    intro s₁ s₂ heq
    by_contra hne
    wlog hlt : s₁ < s₂ generalizing s₁ s₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have h1 : G.Adj (a s₂) (b s₁) := heq ▸ (hadj s₂ s₂).mpr le_rfl
    exact not_le_of_gt hlt ((hadj s₂ s₁).mp h1)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj⟩

/-- Every quasi-chain of length `4 * c + 3` in `G` yields a chain of length `c + 1` in
`G.toSimpleGraph`. -/
theorem hasChainOfLength_of_hasQuasiChainOfLength_four_mul_add_three
    {G : ColoredBipartiteGraph X Y} {c : ℕ}
    (h : G.HasQuasiChainOfLength (4 * c + 3)) :
    HasChainOfLength G.toSimpleGraph (c + 1) := by
  classical
  obtain ⟨a, b, hqc⟩ := h
  let P₁ (i : Fin (4 * c + 3)) : Prop :=
    ∀ j : Fin (4 * c + 3), j < i → G.Adj (a i) (b j) ∧ ¬G.Adj (a j) (b i)
  let P₂ (i : Fin (4 * c + 3)) : Prop :=
    ∀ j : Fin (4 * c + 3), j < i → ¬G.Adj (a i) (b j) ∧ G.Adj (a j) (b i)
  let T₁ := Finset.univ.filter fun i ↦ P₁ i ∧ G.Adj (a i) (b i)
  let T₂ := Finset.univ.filter fun i ↦ P₁ i ∧ ¬G.Adj (a i) (b i)
  let T₃ := Finset.univ.filter fun i ↦ P₂ i ∧ G.Adj (a i) (b i)
  let T₄ := Finset.univ.filter fun i ↦ P₂ i ∧ ¬G.Adj (a i) (b i)
  have hcov : Finset.univ ⊆ (T₁ ∪ T₂) ∪ (T₃ ∪ T₄) := by
    intro i _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T₁, T₂, T₃, T₄]
    rcases hqc i with h1 | h2 <;> by_cases hd : G.Adj (a i) (b i)
    · exact Or.inl (Or.inl ⟨h1, hd⟩)
    · exact Or.inl (Or.inr ⟨h1, hd⟩)
    · exact Or.inr (Or.inl ⟨h2, hd⟩)
    · exact Or.inr (Or.inr ⟨h2, hd⟩)
  have hsum : 4 * c + 3 ≤ T₁.card + T₂.card + T₃.card + T₄.card := by
    calc 4 * c + 3 = (Finset.univ : Finset (Fin (4 * c + 3))).card := (Fintype.card_fin _).symm
      _ ≤ ((T₁ ∪ T₂) ∪ (T₃ ∪ T₄)).card := Finset.card_le_card hcov
      _ ≤ (T₁ ∪ T₂).card + (T₃ ∪ T₄).card := Finset.card_union_le _ _
      _ ≤ (T₁.card + T₂.card) + (T₃.card + T₄.card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = T₁.card + T₂.card + T₃.card + T₄.card := by omega
  by_cases hT1 : c + 1 ≤ T₁.card
  · let emb := T₁.orderEmbOfFin rfl
    let idx (r : Fin (c + 1)) : Fin (4 * c + 3) := emb ⟨c - r.1, by omega⟩
    refine hasChainOfLength_of_adj_iff_le (fun r ↦ a (idx r)) (fun s ↦ b (idx s)) fun r s ↦ ?_
    have hp (u : Fin (c + 1)) :=
      (Finset.mem_filter.mp (T₁.orderEmbOfFin_mem rfl ⟨c - u.1, by omega⟩)).2
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · have hidx : idx s < idx r := emb.strictMono (by simp [Fin.lt_def]; omega)
      exact ⟨fun _ ↦ le_of_lt hlt, fun _ ↦ ((hp r).1 (idx s) hidx).1⟩
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ (hp r).2⟩
    · have hidx : idx r < idx s := emb.strictMono (by simp [Fin.lt_def]; omega)
      exact ⟨fun hadj ↦ False.elim (((hp s).1 (idx r) hidx).2 hadj),
        fun hle ↦ False.elim (not_le_of_gt hgt hle)⟩
  · by_cases hT3 : c + 1 ≤ T₃.card
    · let emb := T₃.orderEmbOfFin rfl
      let idx (r : Fin (c + 1)) : Fin (4 * c + 3) := emb ⟨r.1, by omega⟩
      refine hasChainOfLength_of_adj_iff_le (fun r ↦ a (idx r)) (fun s ↦ b (idx s)) fun r s ↦ ?_
      have hp (u : Fin (c + 1)) :=
        (Finset.mem_filter.mp (T₃.orderEmbOfFin_mem rfl ⟨u.1, by omega⟩)).2
      rcases lt_trichotomy r s with hlt | rfl | hgt
      · have hidx : idx r < idx s := emb.strictMono hlt
        exact ⟨fun _ ↦ le_of_lt hlt, fun _ ↦ ((hp s).1 (idx r) hidx).2⟩
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ (hp r).2⟩
      · have hidx : idx s < idx r := emb.strictMono hgt
        exact ⟨fun hadj ↦ False.elim (((hp r).1 (idx s) hidx).1 hadj),
          fun hle ↦ False.elim (not_le_of_gt hgt hle)⟩
    · by_cases hT2 : c + 2 ≤ T₂.card
      · let emb := T₂.orderEmbOfFin rfl
        let idxA (r : Fin (c + 1)) : Fin (4 * c + 3) := emb ⟨c + 1 - r.1, by omega⟩
        let idxB (s : Fin (c + 1)) : Fin (4 * c + 3) := emb ⟨c - s.1, by omega⟩
        refine hasChainOfLength_of_adj_iff_le
          (fun r ↦ a (idxA r)) (fun s ↦ b (idxB s)) fun r s ↦ ?_
        have hpA (r : Fin (c + 1)) :=
          (Finset.mem_filter.mp (T₂.orderEmbOfFin_mem rfl ⟨c + 1 - r.1, by omega⟩)).2
        have hpB (s : Fin (c + 1)) :=
          (Finset.mem_filter.mp (T₂.orderEmbOfFin_mem rfl ⟨c - s.1, by omega⟩)).2
        by_cases hle : r ≤ s
        · have hidx : idxB s < idxA r := emb.strictMono (by
            simp only [Fin.lt_def]; have := Fin.le_def.mp hle; have := r.2; have := s.2; omega)
          exact ⟨fun _ ↦ hle, fun _ ↦ ((hpA r).1 (idxB s) hidx).1⟩
        · have hgt : s < r := lt_of_not_ge hle
          by_cases heq : c + 1 - r.1 = c - s.1
          · have hidx : idxA r = idxB s := by dsimp [idxA, idxB]; congr 1; exact Fin.ext heq
            have hnot : ¬G.Adj (a (idxB s)) (b (idxB s)) := (hpB s).2
            exact ⟨fun hadj ↦ False.elim (hnot (hidx ▸ hadj)), fun h ↦ False.elim (hle h)⟩
          · have hidx : idxA r < idxB s := emb.strictMono (by
              simp only [Fin.lt_def]; have := Fin.lt_def.mp hgt; have := r.2; have := s.2; omega)
            exact ⟨fun hadj ↦ False.elim (((hpB s).1 (idxA r) hidx).2 hadj),
              fun h ↦ False.elim (hle h)⟩
      · have hT4 : c + 2 ≤ T₄.card := by omega
        let emb := T₄.orderEmbOfFin rfl
        let idxA (r : Fin (c + 1)) : Fin (4 * c + 3) := emb ⟨r.1, by omega⟩
        let idxB (s : Fin (c + 1)) : Fin (4 * c + 3) := emb ⟨s.1 + 1, by omega⟩
        refine hasChainOfLength_of_adj_iff_le
          (fun r ↦ a (idxA r)) (fun s ↦ b (idxB s)) fun r s ↦ ?_
        have hpA (r : Fin (c + 1)) :=
          (Finset.mem_filter.mp (T₄.orderEmbOfFin_mem rfl ⟨r.1, by omega⟩)).2
        have hpB (s : Fin (c + 1)) :=
          (Finset.mem_filter.mp (T₄.orderEmbOfFin_mem rfl ⟨s.1 + 1, by omega⟩)).2
        by_cases hle : r ≤ s
        · have hidx : idxA r < idxB s := emb.strictMono (by
            simp only [Fin.lt_def]; have := Fin.le_def.mp hle; omega)
          exact ⟨fun _ ↦ hle, fun _ ↦ ((hpB s).1 (idxA r) hidx).2⟩
        · have hgt : s < r := lt_of_not_ge hle
          by_cases heq : r.1 = s.1 + 1
          · have hidx : idxA r = idxB s := by dsimp [idxA, idxB]; congr 1; exact Fin.ext heq
            have hnot : ¬G.Adj (a (idxB s)) (b (idxB s)) := (hpB s).2
            exact ⟨fun hadj ↦ False.elim (hnot (hidx ▸ hadj)), fun h ↦ False.elim (hle h)⟩
          · have hidx : idxB s < idxA r := emb.strictMono (by
              simp only [Fin.lt_def]; have := Fin.lt_def.mp hgt; omega)
            exact ⟨fun hadj ↦ False.elim (((hpA r).1 (idxB s) hidx).1 hadj),
              fun h ↦ False.elim (hle h)⟩

/-- For every finite colored bipartite graph `G`,
`chainNumber G.toSimpleGraph ≤ G.quasiChainNumber`. -/
theorem chainNumber_le_quasiChainNumber [Finite X] [Finite Y]
    (G : ColoredBipartiteGraph X Y) :
    chainNumber G.toSimpleGraph ≤ G.quasiChainNumber :=
  le_quasiChainNumber_iff.mpr
    (hasQuasiChainOfLength_of_hasChainOfLength (hasChainOfLength_chainNumber G.toSimpleGraph))

/-- For every finite colored bipartite graph `G`,
`G.quasiChainNumber ≤ 4 * chainNumber G.toSimpleGraph + 2`. -/
theorem quasiChainNumber_le_four_mul_chainNumber_add_two [Finite X] [Finite Y]
    (G : ColoredBipartiteGraph X Y) :
    G.quasiChainNumber ≤ 4 * chainNumber G.toSimpleGraph + 2 := by
  rw [quasiChainNumber_le_iff]
  intro k hk
  by_contra hgt
  have hle : 4 * chainNumber G.toSimpleGraph + 3 ≤ k := by omega
  have hch := hasChainOfLength_of_hasQuasiChainOfLength_four_mul_add_three (hk.anti hle)
  have hle_cn : chainNumber G.toSimpleGraph + 1 ≤ chainNumber G.toSimpleGraph :=
    le_chainNumber_iff.mpr hch
  omega

/-- If all left vertices of `G` are twins (share identical neighborhoods in `Y`), then
`G.quasiChainNumber ≤ 2`. -/
theorem quasiChainNumber_le_two_of_left_twins [Finite X] {G : ColoredBipartiteGraph X Y}
    (htwins : ∀ (x₁ x₂ : X) (y : Y), G.Adj x₁ y ↔ G.Adj x₂ y) :
    G.quasiChainNumber ≤ 2 := by
  rw [quasiChainNumber_le_iff]
  intro k hk
  by_contra hgt
  obtain ⟨a, b, hqc⟩ := hk.anti (by omega : 3 ≤ k)
  have hneq : G.Adj (a 0) (b 0) ↔ ¬G.Adj (a 0) (b 1) := by
    rcases hqc 1 with h1 | h1
    · have h10 := h1 0 (by decide)
      have h00 : G.Adj (a 0) (b 0) := (htwins (a 1) (a 0) (b 0)).mp h10.1
      exact ⟨fun _ ↦ h10.2, fun _ ↦ h00⟩
    · have h10 := h1 0 (by decide)
      have h00 : ¬G.Adj (a 0) (b 0) := mt (htwins (a 0) (a 1) (b 0)).mp h10.1
      exact ⟨fun h ↦ False.elim (h00 h), fun h ↦ False.elim (h h10.2)⟩
  rcases hqc 2 with h2 | h2
  · have h00 : G.Adj (a 0) (b 0) := (htwins (a 2) (a 0) (b 0)).mp (h2 0 (by decide)).1
    have h01 : G.Adj (a 0) (b 1) := (htwins (a 2) (a 0) (b 1)).mp (h2 1 (by decide)).1
    exact (hneq.mp h00) h01
  · have h00 : ¬G.Adj (a 0) (b 0) := mt (htwins (a 0) (a 2) (b 0)).mp (h2 0 (by decide)).1
    have h01 : ¬G.Adj (a 0) (b 1) := mt (htwins (a 0) (a 2) (b 1)).mp (h2 1 (by decide)).1
    exact h00 (hneq.mpr h01)

/-- Symmetric twin bound: if all right vertices of `G` are twins, then `G.quasiChainNumber ≤ 2`. -/
theorem quasiChainNumber_le_two_of_right_twins [Finite Y] {G : ColoredBipartiteGraph X Y}
    (htwins : ∀ (x : X) (y₁ y₂ : Y), G.Adj x y₁ ↔ G.Adj x y₂) :
    G.quasiChainNumber ≤ 2 := by
  rw [← quasiChainNumber_swap]
  exact quasiChainNumber_le_two_of_left_twins fun y₁ y₂ x ↦ htwins x y₁ y₂

/-- Single bipartite flip: `G'` is obtained from `G` by complementing edges across `A × B` for
some `A : Set X` and `B : Set Y`. -/
@[expose]
def IsBipartiteFlip (G G' : ColoredBipartiteGraph X Y) : Prop := by
  classical
  exact ∃ (A : Set X) (B : Set Y),
    ∀ (x : X) (y : Y), G'.Adj x y ↔ (if x ∈ A ∧ y ∈ B then ¬G.Adj x y else G.Adj x y)

/-- `IsBipartiteQFlip q G G'` holds if `G'` is obtained from `G` by a sequence of `q` bipartite
flips (hence at most `q` flips, since flipping with `A = ∅` is the identity). -/
@[expose]
def IsBipartiteQFlip : ℕ → ColoredBipartiteGraph X Y → ColoredBipartiteGraph X Y → Prop
  | 0, G, G' => G' = G
  | q + 1, G, G' => ∃ H : ColoredBipartiteGraph X Y, IsBipartiteQFlip q G H ∧ IsBipartiteFlip H G'

/-- Reflexivity of `IsBipartiteFlip` (via `A = ∅`, `B = ∅`). -/
theorem isBipartiteFlip_refl (G : ColoredBipartiteGraph X Y) : IsBipartiteFlip G G := by
  classical
  exact ⟨∅, ∅, fun _ _ ↦ by simp⟩

/-- Symmetry of `IsBipartiteFlip`. -/
theorem IsBipartiteFlip.symm {G G' : ColoredBipartiteGraph X Y} (h : IsBipartiteFlip G G') :
    IsBipartiteFlip G' G := by
  classical
  obtain ⟨A, B, hAB⟩ := h
  refine ⟨A, B, fun x y ↦ ?_⟩
  specialize hAB x y
  split_ifs with hm <;> simp_all

/-- Swapping parts preserves `IsBipartiteFlip`. -/
theorem IsBipartiteFlip.swap {G G' : ColoredBipartiteGraph X Y} (h : IsBipartiteFlip G G') :
    IsBipartiteFlip G.swap G'.swap := by
  classical
  obtain ⟨A, B, hAB⟩ := h
  refine ⟨B, A, fun y x ↦ ?_⟩
  simpa [and_comm] using hAB x y

/-- Reflexivity of `IsBipartiteQFlip` for any flip budget `q`. -/
theorem isBipartiteQFlip_refl (q : ℕ) (G : ColoredBipartiteGraph X Y) :
    IsBipartiteQFlip q G G := by
  induction q with
  | zero => rfl
  | succ q ih => exact ⟨G, ih, isBipartiteFlip_refl G⟩

/-- Monotonicity of `IsBipartiteQFlip` in the flip budget `q`. -/
theorem IsBipartiteQFlip.mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {G G' : ColoredBipartiteGraph X Y}
    (h : IsBipartiteQFlip q₁ G G') : IsBipartiteQFlip q₂ G G' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction d with
  | zero => simpa using h
  | succ d ih => exact ⟨G', ih, isBipartiteFlip_refl G'⟩

/-- Composition of `q₁`-flips and `q₂`-flips. -/
theorem IsBipartiteQFlip.trans {q₁ q₂ : ℕ} {G₁ G₂ G₃ : ColoredBipartiteGraph X Y}
    (h₁ : IsBipartiteQFlip q₁ G₁ G₂) (h₂ : IsBipartiteQFlip q₂ G₂ G₃) :
    IsBipartiteQFlip (q₁ + q₂) G₁ G₃ := by
  induction q₂ generalizing G₃ with
  | zero => subst h₂; simpa using h₁
  | succ q₂ ih =>
    obtain ⟨H, hG₂H, hHG₃⟩ := h₂
    exact ⟨H, ih hG₂H, hHG₃⟩

/-- Swapping parts preserves `IsBipartiteQFlip`. -/
theorem IsBipartiteQFlip.swap {q : ℕ} {G G' : ColoredBipartiteGraph X Y}
    (h : IsBipartiteQFlip q G G') : IsBipartiteQFlip q G.swap G'.swap := by
  induction q generalizing G' with
  | zero => subst h; rfl
  | succ q ih =>
    obtain ⟨H, hGH, hHG'⟩ := h
    exact ⟨H.swap, ih hGH, hHG'.swap⟩

/-- Symmetry of `IsBipartiteQFlip`. -/
theorem IsBipartiteQFlip.symm {q : ℕ} {G G' : ColoredBipartiteGraph X Y}
    (h : IsBipartiteQFlip q G G') : IsBipartiteQFlip q G' G := by
  have hind : ∀ (r : ℕ) {A B : ColoredBipartiteGraph X Y},
      IsBipartiteQFlip r A B → IsBipartiteQFlip r B A := by
    intro r
    induction r with
    | zero => intro A B h0; exact Eq.symm h0
    | succ r ih =>
      intro A B ⟨H, hAH, hHB⟩
      have htrans : ∀ (n : ℕ) {K₁ K₂ K₃ : ColoredBipartiteGraph X Y},
          IsBipartiteFlip K₁ K₂ → IsBipartiteQFlip n K₂ K₃ → IsBipartiteQFlip (n + 1) K₁ K₃ := by
        intro n
        induction n with
        | zero => intro K₁ K₂ K₃ hf heq; subst heq; exact ⟨K₁, rfl, hf⟩
        | succ n ihn =>
          intro K₁ K₂ K₃ hf ⟨M, hKM, hMK⟩
          exact ⟨M, ihn hf hKM, hMK⟩
      exact htrans r (IsBipartiteFlip.symm hHB) (ih hAH)
  exact hind q h

/-- Complementing a list of pairwise disjoint rectangles `A × B` yields an `L.length`-flip. -/
theorem isBipartiteQFlip_of_pairwise_disjoint_list (G : ColoredBipartiteGraph X Y)
    (L : List (Set X × Set Y))
    (hdisj : L.Pairwise fun R₁ R₂ ↦ Disjoint R₁.1 R₂.1 ∨ Disjoint R₁.2 R₂.2)
    (G' : ColoredBipartiteGraph X Y)
    (hG' : ∀ (x : X) (y : Y),
      G'.Adj x y ↔ (G.Adj x y ↔ ¬∃ R ∈ L, x ∈ R.1 ∧ y ∈ R.2)) :
    IsBipartiteQFlip L.length G G' := by
  classical
  induction L generalizing G' with
  | nil =>
    have heq : G' = G := by
      ext ⟨x, y⟩
      have h := hG' x y
      simp only [List.not_mem_nil, false_and, exists_false, not_false_eq_true, iff_true] at h
      exact h
    exact heq
  | cons R₀ rest ih =>
    rw [List.pairwise_cons] at hdisj
    let M : ColoredBipartiteGraph X Y :=
      ⟨{p | G.Adj p.1 p.2 ↔ ¬∃ R ∈ rest, p.1 ∈ R.1 ∧ p.2 ∈ R.2}⟩
    have hGM : IsBipartiteQFlip rest.length G M := ih hdisj.2 M fun _ _ ↦ Iff.rfl
    refine ⟨M, hGM, R₀.1, R₀.2, fun x y ↦ ?_⟩
    rw [hG' x y]
    by_cases h0 : x ∈ R₀.1 ∧ y ∈ R₀.2
    · have hnot_rest : ¬∃ R ∈ rest, x ∈ R.1 ∧ y ∈ R.2 := by
        rintro ⟨R, hR, hxR, hyR⟩
        rcases hdisj.1 R hR with hX | hY
        · exact Set.disjoint_left.mp hX h0.1 hxR
        · exact Set.disjoint_left.mp hY h0.2 hyR
      have hex : ∃ R ∈ R₀ :: rest, x ∈ R.1 ∧ y ∈ R.2 := ⟨R₀, List.mem_cons_self, h0⟩
      have hM : M.Adj x y ↔ G.Adj x y := by
        change (G.Adj x y ↔ ¬∃ R ∈ rest, x ∈ R.1 ∧ y ∈ R.2) ↔ G.Adj x y
        exact ⟨fun h ↦ h.mpr hnot_rest, fun hg ↦ ⟨fun _ ↦ hnot_rest, fun _ ↦ hg⟩⟩
      rw [ite_eq_left h0, hM]
      exact ⟨fun h hg ↦ (h.mp hg) hex,
        fun hng ↦ ⟨fun hg ↦ False.elim (hng hg), fun hn ↦ False.elim (hn hex)⟩⟩
    · have hex_iff : (∃ R ∈ R₀ :: rest, x ∈ R.1 ∧ y ∈ R.2) ↔
          (∃ R ∈ rest, x ∈ R.1 ∧ y ∈ R.2) := by
        simp [h0]
      rw [ite_eq_right h0, hex_iff]
      rfl

/-- Any colored bipartite graph of quasi-chain number at most `2` has at most `2` distinct left
neighborhoods, and hence reduces to the edgeless graph by at most `2` bipartite flips. -/
theorem exists_two_flip_empty_of_quasiChainNumber_le_two [Finite X]
    (G : ColoredBipartiteGraph X Y) (hqch : G.quasiChainNumber ≤ 2) :
    IsBipartiteQFlip 2 G ⟨∅⟩ := by
  classical
  have hno3 : ¬G.HasQuasiChainOfLength 3 := fun h3 ↦ by
    have := le_quasiChainNumber_iff.mpr h3; omega
  let N (x : X) : Set Y := {y : Y | G.Adj x y}
  have hdisj_of_ne : ∀ u v : X, N u ≠ N v → Disjoint (N u) (N v) := by
    intro u v hne
    rw [Set.disjoint_left]
    intro y₁ hu₁ hv₁
    have hdiff : (∃ y₀ : Y, G.Adj u y₀ ∧ ¬G.Adj v y₀) ∨
        (∃ y₀ : Y, G.Adj v y₀ ∧ ¬G.Adj u y₀) := by
      by_contra hnone
      push Not at hnone
      apply hne
      ext y; exact ⟨fun hy ↦ hnone.1 y hy, fun hy ↦ hnone.2 y hy⟩
    rcases hdiff with ⟨y₀, huy₀, hvy₀⟩ | ⟨y₀, hvy₀, huy₀⟩
    · apply hno3
      refine ⟨![v, u, v], ![y₀, y₀, y₁], fun i ↦ ?_⟩
      fin_cases i
      · exact Or.inl fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)
      · exact Or.inl fun j hj ↦ by
          have hj0 : j = 0 := Fin.ext (by simp only [Fin.lt_def] at hj; omega)
          subst hj0; exact ⟨huy₀, hvy₀⟩
      · exact Or.inr fun j hj ↦ by
          have h01 : j = 0 ∨ j = 1 := by simp only [Fin.lt_def] at hj; omega
          rcases h01 with rfl | rfl
          · exact ⟨hvy₀, hv₁⟩
          · exact ⟨hvy₀, hu₁⟩
    · apply hno3
      refine ⟨![u, v, u], ![y₀, y₀, y₁], fun i ↦ ?_⟩
      fin_cases i
      · exact Or.inl fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)
      · exact Or.inl fun j hj ↦ by
          have hj0 : j = 0 := Fin.ext (by simp only [Fin.lt_def] at hj; omega)
          subst hj0; exact ⟨hvy₀, huy₀⟩
      · exact Or.inr fun j hj ↦ by
          have h01 : j = 0 ∨ j = 1 := by simp only [Fin.lt_def] at hj; omega
          rcases h01 with rfl | rfl
          · exact ⟨huy₀, hu₁⟩
          · exact ⟨huy₀, hv₁⟩
  have hatmost2 : ∀ x₁ x₂ x₃ : X, N x₁ = N x₂ ∨ N x₁ = N x₃ ∨ N x₂ = N x₃ := by
    intro x₁ x₂ x₃
    by_contra hne
    push Not at hne
    obtain ⟨h12, h13, h23⟩ := hne
    have hd12 := hdisj_of_ne x₁ x₂ h12
    have hd13 := hdisj_of_ne x₁ x₃ h13
    have hd23 := hdisj_of_ne x₂ x₃ h23
    have hcontra : ∀ (a b c : X), Disjoint (N a) (N b) → Disjoint (N a) (N c) →
        Disjoint (N b) (N c) → (N a).Nonempty → (N b).Nonempty → False := by
      rintro a b c hab hac hbc ⟨y₁, hay₁⟩ ⟨y₂, hby₂⟩
      have hcy₁ : ¬G.Adj c y₁ := fun h ↦ Set.disjoint_left.mp hac hay₁ h
      have hay₂ : ¬G.Adj a y₂ := fun h ↦ Set.disjoint_left.mp hab h hby₂
      have hcy₂ : ¬G.Adj c y₂ := fun h ↦ Set.disjoint_left.mp hbc hby₂ h
      apply hno3
      refine ⟨![a, c, a], ![y₁, y₁, y₂], fun i ↦ ?_⟩
      fin_cases i
      · exact Or.inl fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)
      · exact Or.inr fun j hj ↦ by
          have hj0 : j = 0 := Fin.ext (by simp only [Fin.lt_def] at hj; omega)
          subst hj0; exact ⟨hcy₁, hay₁⟩
      · exact Or.inl fun j hj ↦ by
          have h01 : j = 0 ∨ j = 1 := by simp only [Fin.lt_def] at hj; omega
          rcases h01 with rfl | rfl
          · exact ⟨hay₁, hay₂⟩
          · exact ⟨hay₁, hcy₂⟩
    by_cases h1 : (N x₁).Nonempty <;> by_cases h2 : (N x₂).Nonempty
    · exact hcontra x₁ x₂ x₃ hd12 hd13 hd23 h1 h2
    · have h3 : (N x₃).Nonempty := by
        by_contra h3e
        rw [Set.not_nonempty_iff_eq_empty] at h2 h3e
        exact h23 (h2.trans h3e.symm)
      exact hcontra x₁ x₃ x₂ hd13 hd12 hd23.symm h1 h3
    · have h3 : (N x₃).Nonempty := by
        by_contra h3e
        rw [Set.not_nonempty_iff_eq_empty] at h1 h3e
        exact h13 (h1.trans h3e.symm)
      exact hcontra x₂ x₃ x₁ hd23 hd12.symm hd13.symm h2 h3
    · rw [Set.not_nonempty_iff_eq_empty] at h1 h2
      exact h12 (h1.trans h2.symm)
  by_cases hX : Nonempty X
  · obtain ⟨x₁⟩ := hX
    by_cases hex : ∃ x₂ : X, N x₂ ≠ N x₁
    · obtain ⟨x₂, hx₂⟩ := hex
      let A₁ : Set X := {x : X | N x = N x₁}
      let A₂ : Set X := {x : X | N x = N x₂}
      have hdisjA : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ hx₂ (h2.symm.trans h1)
      have hL := isBipartiteQFlip_of_pairwise_disjoint_list G [(A₁, N x₁), (A₂, N x₂)]
        (by simp [hdisjA]) ⟨∅⟩ (fun x y ↦ ?_)
      · simpa using hL
      · change False ↔ (G.Adj x y ↔ ¬∃ R ∈ [(A₁, N x₁), (A₂, N x₂)], x ∈ R.1 ∧ y ∈ R.2)
        rcases hatmost2 x₁ x₂ x with h12 | h1x | h2x
        · exact False.elim (hx₂ h12.symm)
        · have hx1 : x ∈ A₁ := h1x.symm
          have hx2 : x ∉ A₂ := fun h ↦ Set.disjoint_left.mp hdisjA hx1 h
          have hxy : G.Adj x y ↔ y ∈ N x₁ := by
            change y ∈ N x ↔ y ∈ N x₁; rw [← h1x]
          simp [hx1, hx2, hxy]
        · have hx2 : x ∈ A₂ := h2x.symm
          have hx1 : x ∉ A₁ := fun h ↦ Set.disjoint_left.mp hdisjA h hx2
          have hxy : G.Adj x y ↔ y ∈ N x₂ := by
            change y ∈ N x ↔ y ∈ N x₂; rw [← h2x]
          simp [hx1, hx2, hxy]
    · push Not at hex
      have h1 : IsBipartiteFlip G ⟨∅⟩ := by
        refine ⟨Set.univ, N x₁, fun x y ↦ ?_⟩
        have hxy : G.Adj x y ↔ y ∈ N x₁ := by
          change y ∈ N x ↔ y ∈ N x₁; rw [hex x]
        split_ifs with h
        · exact ⟨False.elim, fun hnot ↦ hnot (hxy.mpr h.2)⟩
        · exact ⟨False.elim, fun hadj ↦ h ⟨trivial, hxy.mp hadj⟩⟩
      exact ⟨⟨∅⟩, ⟨G, rfl, h1⟩, isBipartiteFlip_refl ⟨∅⟩⟩
  · have heq : G = ⟨∅⟩ := by
      ext ⟨x, _⟩
      exact False.elim (hX ⟨x⟩)
    subst heq
    exact isBipartiteQFlip_refl 2 ⟨∅⟩

/-- A colored bipartite graph `F` is a *bipartite star forest* if every connected component of
`F.toSimpleGraph` has a star center vertex adjacent to every other vertex in that component and
with no other edges inside the component. -/
@[expose]
def IsBipartiteStarForest (F : ColoredBipartiteGraph X Y) : Prop :=
  ∀ C : F.toSimpleGraph.ConnectedComponent,
    ∃ z ∈ C.supp, ∀ u ∈ C.supp, ∀ v ∈ C.supp,
      F.toSimpleGraph.Adj u v ↔ (u = z ∧ v ≠ z) ∨ (v = z ∧ u ≠ z)

/-- A colored bipartite graph `F` is a bipartite star forest if and only if for every edge
`F.Adj x y`, either `y` is the unique neighbor of `x` or `x` is the unique neighbor of `y`. -/
theorem isBipartiteStarForest_iff_forall_adj_unique {F : ColoredBipartiteGraph X Y} :
    F.IsBipartiteStarForest ↔
      ∀ (x : X) (y : Y), F.Adj x y →
        (∀ y' : Y, F.Adj x y' → y' = y) ∨ (∀ x' : X, F.Adj x' y → x' = x) := by
  constructor
  · intro hsf x y hxy
    let C := F.toSimpleGraph.connectedComponentMk (Sum.inl x)
    have hxC : Sum.inl x ∈ C.supp := by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hadj0 : F.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) := hxy
    have hyC : Sum.inr y ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj0.symm.reachable
    obtain ⟨z, hzC, hstar⟩ := hsf C
    rcases (hstar (Sum.inl x) hxC (Sum.inr y) hyC).mp hadj0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · right
      intro x' hx'y
      have hx'C : Sum.inl x' ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have h1 : F.toSimpleGraph.Adj (Sum.inl x') (Sum.inr y) := hx'y
        exact SimpleGraph.ConnectedComponent.eq.mpr (h1.reachable.trans hadj0.symm.reachable)
      rcases (hstar (Sum.inl x') hx'C (Sum.inr y) hyC).mp hx'y with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Sum.inl.inj heq
      · cases heq
    · left
      intro y' hxy'
      have hy'C : Sum.inr y' ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have h1 : F.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y') := hxy'
        exact SimpleGraph.ConnectedComponent.eq.mpr h1.symm.reachable
      rcases (hstar (Sum.inl x) hxC (Sum.inr y') hy'C).mp hxy' with ⟨heq, _⟩ | ⟨heq, _⟩
      · cases heq
      · exact Sum.inr.inj heq
  · intro hdeg C
    obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
    by_cases hiso : ∀ w' : X ⊕ Y, ¬F.toSimpleGraph.Adj w₀ w'
    · refine ⟨w₀, hw₀, fun u hu v hv ↦ ?_⟩
      have huw : u = w₀ := by
        have hr : F.toSimpleGraph.Reachable w₀ u := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw₀ hu
          exact SimpleGraph.ConnectedComponent.exact (hw₀.trans hu.symm)
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim (hiso _ hadj)
      have hvw : v = w₀ := by
        have hr : F.toSimpleGraph.Reachable w₀ v := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw₀ hv
          exact SimpleGraph.ConnectedComponent.exact (hw₀.trans hv.symm)
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim (hiso _ hadj)
      subst huw; subst hvw
      simp
    · push Not at hiso
      obtain ⟨w₁, hw₀₁⟩ := hiso
      have hcenter_exists : ∃ z ∈ C.supp, ∃ l : X ⊕ Y, F.toSimpleGraph.Adj z l ∧
          ∀ w : X ⊕ Y, F.toSimpleGraph.Adj l w → w = z := by
        rcases w₀ with x | y <;> rcases w₁ with x' | y'
        · cases hw₀₁
        · rcases hdeg x y' hw₀₁ with hy_uniq | hx_uniq
          · refine ⟨Sum.inr y', ?_, Sum.inl x, hw₀₁, ?_⟩
            · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw₀ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr hw₀₁.symm.reachable).trans hw₀
            · rintro (x'' | y'') hadj
              · cases hadj
              · exact congrArg Sum.inr (hy_uniq y'' hadj)
          · refine ⟨Sum.inl x, hw₀, Sum.inr y', hw₀₁, ?_⟩
            rintro (x'' | y'') hadj
            · exact congrArg Sum.inl (hx_uniq x'' hadj)
            · cases hadj
        · rcases hdeg x' y hw₀₁ with hy_uniq | hx_uniq
          · refine ⟨Sum.inr y, hw₀, Sum.inl x', hw₀₁, ?_⟩
            rintro (x'' | y'') hadj
            · cases hadj
            · exact congrArg Sum.inr (hy_uniq y'' hadj)
          · refine ⟨Sum.inl x', ?_, Sum.inr y, hw₀₁, ?_⟩
            · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw₀ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr hw₀₁.symm.reachable).trans hw₀
            · rintro (x'' | y'') hadj
              · exact congrArg Sum.inl (hx_uniq x'' hadj)
              · cases hadj
        · cases hw₀₁
      obtain ⟨z, hzC, l₀, hzl₀, hl₀_uniq⟩ := hcenter_exists
      have hleaf_of_adj : ∀ u : X ⊕ Y, F.toSimpleGraph.Adj z u →
          ∀ v : X ⊕ Y, F.toSimpleGraph.Adj u v → v = z := by
        intro u hzu v huv
        by_cases hul : u = l₀
        · subst hul; exact hl₀_uniq v huv
        · rcases z with xz | yz <;> rcases u with xu | yu
          · cases hzu
          · rcases l₀ with xl | yl
            · cases hzl₀
            · rcases hdeg xz yu hzu with hy_uniq | hx_uniq
              · exfalso; exact hul (congrArg Sum.inr (hy_uniq yl hzl₀).symm)
              · rcases v with xv | yv
                · exact congrArg Sum.inl (hx_uniq xv huv)
                · cases huv
          · rcases l₀ with xl | yl
            · rcases hdeg xu yz hzu with hy_uniq | hx_uniq
              · rcases v with xv | yv
                · cases huv
                · exact congrArg Sum.inr (hy_uniq yv huv)
              · exfalso; exact hul (congrArg Sum.inl (hx_uniq xl hzl₀).symm)
            · cases hzl₀
          · cases hzu
      have hwalk_aux : ∀ (a b : X ⊕ Y) (p : F.toSimpleGraph.Walk a b),
          (∀ u : X ⊕ Y, F.toSimpleGraph.Adj b u → ∀ v : X ⊕ Y, F.toSimpleGraph.Adj u v → v = b) →
          a = b ∨ F.toSimpleGraph.Adj b a := by
        intro a b p
        induction p with
        | nil => exact fun _ ↦ Or.inl rfl
        | @cons a c b hac rest ih =>
          intro hleaf
          rcases ih hleaf with rfl | hbc
          · exact Or.inr hac.symm
          · exact Or.inl (hleaf c hbc a hac.symm)
      have hwalk : ∀ u : X ⊕ Y, F.toSimpleGraph.Reachable z u →
          u = z ∨ F.toSimpleGraph.Adj z u := fun u hr ↦ by
        obtain ⟨p⟩ := hr.symm
        exact hwalk_aux u z p hleaf_of_adj
      refine ⟨z, hzC, fun u hu v hv ↦ ?_⟩
      have hru : F.toSimpleGraph.Reachable z u := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzC hu
        exact SimpleGraph.ConnectedComponent.exact (hzC.trans hu.symm)
      have hrv : F.toSimpleGraph.Reachable z v := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzC hv
        exact SimpleGraph.ConnectedComponent.exact (hzC.trans hv.symm)
      constructor
      · intro huv
        rcases hwalk u hru with rfl | hzu
        · exact Or.inl ⟨rfl, (F.toSimpleGraph.ne_of_adj huv).symm⟩
        · exact Or.inr ⟨hleaf_of_adj u hzu v huv, F.toSimpleGraph.ne_of_adj hzu.symm⟩
      · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
        · rcases hwalk v hrv with rfl | hzv
          · exact absurd rfl hne
          · exact hzv
        · rcases hwalk u hru with rfl | hzu
          · exact absurd rfl hne
          · exact hzu.symm

end PaperLib.SimpleGraph.ColoredBipartiteGraph
