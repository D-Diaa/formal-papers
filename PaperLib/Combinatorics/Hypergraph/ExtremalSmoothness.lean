module

public import PaperLib.Combinatorics.Hypergraph.CopyPacking

/-!
# Finite Uniform Hypergraphs: Extremal Families, Average Degree, Boundedness, and Smoothness

This module extends `TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.TuranDensity`
and `PaperLib.Combinatorics.Hypergraph.CopyPacking`) with extremal families, extremal join
predicates, degree comparisons for `avgDegree`, and the boundedness and smoothness properties of
Turán functions:

1. **Extremal families and extremal joins (`extremalFamily`, `IsExtremalJoin`)**:
   the set `EX(n, F)` of `F`-free `r`-uniform hypergraphs on `Fin n` attaining
   `singleTuranNumber F n` hyperedges, nonemptiness criteria, and the join predicate
   `IsExtremalJoin` for `K_t^{(r)} ⋊ EX(n - t, F)`.
2. **Average degree, extremal average degree, and extremal differences**:
   degree comparisons for `avgDegree` (`avgDegree_eq_sum_degree_div`, `minDegree_le_avgDegree`,
   `avgDegree_le_maxDegree`, `Iso.avgDegree_eq`), `extremalAvgDegree`, `extremalDiff`, and the
   minimum-degree lower bound `extremalDiff_le_minDegree_of_mem_extremalFamily`.
3. **Boundedness and smoothness of Turán functions**:
   local, global, and asymptotic `(f₁, f₂)`-boundedness (`IsBoundedAt`, `IsBounded`,
   `IsEventuallyBounded`) and `g`-smoothness (`IsSmoothAt`, `IsSmooth`, `IsEventuallySmooth`).
4. **Non-vacuity and separation witnesses**:
   explicit witnesses (`exists_nontrivial_extremal_bounded_smooth_witnesses`) on `Fin 3`,
   `complete 2 (Fin 2)`, and `complete 2 (Fin 3)`.

## Main declarations

- `TauCeti.UniformHypergraph.extremalFamily`, `nonempty_extremalFamily_of_not_embeds_empty`,
  `nonempty_extremalFamily_of_edges_nonempty`, `IsExtremalJoin`, `IsExtremalJoin.card_edges_eq`
- `TauCeti.UniformHypergraph.avgDegree_eq_sum_degree_div`, `minDegree_le_avgDegree`,
  `avgDegree_le_maxDegree`, `Iso.avgDegree_eq`
- `TauCeti.UniformHypergraph.extremalAvgDegree`,
  `extremalAvgDegree_eq_avgDegree_of_mem_extremalFamily`, `extremalDiff`,
  `extremalDiff_le_minDegree_of_mem_extremalFamily`, `extremalDiff_le_extremalAvgDegree`
- `TauCeti.UniformHypergraph.IsBoundedAt`, `IsBounded`, `IsEventuallyBounded`, `IsSmoothAt`,
  `IsSmooth`, `IsEventuallySmooth`
- `TauCeti.UniformHypergraph.exists_nontrivial_extremal_bounded_smooth_witnesses`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Extremal family, average degree, boundedness, and smoothness -/

section ExtremalAndSmoothness

variable {r : ℕ} {U V W : Type*}

/-- The **extremal family** `EX(n, F)` of all `F`-free `r`-uniform hypergraphs on `Fin n` attaining
`singleTuranNumber F n` hyperedges. -/
def extremalFamily [Fintype W] (F : UniformHypergraph r W) (n : ℕ) :
    Set (UniformHypergraph r (Fin n)) :=
  {H | ¬ F.Embeds H ∧ #H.edges = singleTuranNumber F n}

/-- Definitional unfolding of `extremalFamily F n`. -/
lemma extremalFamily_def [Fintype W] (F : UniformHypergraph r W) (n : ℕ) :
    extremalFamily F n = {H | ¬ F.Embeds H ∧ #H.edges = singleTuranNumber F n} := by rfl

/-- Membership characterization for `extremalFamily F n`. -/
@[simp, grind =] lemma mem_extremalFamily_iff [Fintype W] {F : UniformHypergraph r W} {n : ℕ}
    {H : UniformHypergraph r (Fin n)} :
    H ∈ extremalFamily F n ↔ ¬ F.Embeds H ∧ #H.edges = singleTuranNumber F n := Iff.rfl

/-- If `¬ F.Embeds (empty r (Fin n))`, then `extremalFamily F n` is nonempty. -/
theorem nonempty_extremalFamily_of_not_embeds_empty [Fintype W] {F : UniformHypergraph r W} {n : ℕ}
    (h : ¬ F.Embeds (empty r (Fin n))) : (extremalFamily F n).Nonempty :=
  exists_not_embeds_card_edges_eq_singleTuranNumber h

/-- If `F` has at least one edge, then `extremalFamily F n` is nonempty for every `n : ℕ`. -/
theorem nonempty_extremalFamily_of_edges_nonempty [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (n : ℕ) : (extremalFamily F n).Nonempty := by
  refine nonempty_extremalFamily_of_not_embeds_empty fun hemb ↦ ?_
  rcases hF with ⟨e, he⟩; rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have himg := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
  rw [edges_empty] at himg; exact notMem_empty _ himg

/-- Predicate expressing that `H` on `Fin n` belongs to the extremal join family
`K_t^{(r)} ⋊ EX(n - t, F)`. -/
def IsExtremalJoin [Fintype W] (F : UniformHypergraph r W) (n t : ℕ)
    (H : UniformHypergraph r (Fin n)) : Prop :=
  ∃ G ∈ extremalFamily F (n - t), H.IsIso ((complete r (Fin t)).join G)

/-- Definitional unfolding of `IsExtremalJoin F n t H`. -/
lemma isExtremalJoin_def [Fintype W] (F : UniformHypergraph r W) (n t : ℕ)
    (H : UniformHypergraph r (Fin n)) :
    IsExtremalJoin F n t H =
      (∃ G ∈ extremalFamily F (n - t), H.IsIso ((complete r (Fin t)).join G)) := by rfl

/-- Characterization of `IsExtremalJoin F n t H`. -/
@[simp, grind =] lemma isExtremalJoin_iff [Fintype W] {F : UniformHypergraph r W} {n t : ℕ}
    {H : UniformHypergraph r (Fin n)} :
    IsExtremalJoin F n t H ↔
      ∃ G ∈ extremalFamily F (n - t), H.IsIso ((complete r (Fin t)).join G) := Iff.rfl

/-- Every hypergraph in the extremal join family `K_t^{(r)} ⋊ EX(n - t, F)` (`1 ≤ r`, `t ≤ n`)
has `n.choose r - (n - t).choose r + singleTuranNumber F (n - t)` edges. -/
theorem IsExtremalJoin.card_edges_eq [Fintype W] {F : UniformHypergraph r W} {n t : ℕ}
    (hr : 1 ≤ r) (ht : t ≤ n) {H : UniformHypergraph r (Fin n)}
    (hH : IsExtremalJoin F n t H) :
    #H.edges = n.choose r - (n - t).choose r + singleTuranNumber F (n - t) := by
  rcases hH with ⟨G, hG, hiso⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rw [φ.card_edges_eq, card_edges_join_complete hr G, Fintype.card_fin, Fintype.card_fin,
    Nat.add_sub_cancel' ht, (mem_extremalFamily_iff.mp hG).2]

/-- The average vertex degree `H.avgDegree` equals `(∑ v : V, (H.degree v : ℝ)) / |V|`. -/
theorem avgDegree_eq_sum_degree_div [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.avgDegree = (∑ v : V, (H.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  rw [avgDegree_def, ← Nat.cast_mul, ← H.sum_degree_eq_mul_card_edges, Nat.cast_sum]

/-- On a nonempty finite vertex type, `H.minDegree ≤ H.avgDegree`. -/
theorem minDegree_le_avgDegree [Fintype V] [DecidableEq V] [Nonempty V]
    (H : UniformHypergraph r V) : (H.minDegree : ℝ) ≤ H.avgDegree := by
  have hV : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgDegree_def, le_div_iff₀ hV, mul_comm]
  exact_mod_cast H.card_mul_minDegree_le

/-- On a nonempty finite vertex type, `H.avgDegree ≤ H.maxDegree`. -/
theorem avgDegree_le_maxDegree [Fintype V] [DecidableEq V] [Nonempty V]
    (H : UniformHypergraph r V) : H.avgDegree ≤ (H.maxDegree : ℝ) := by
  have hV : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgDegree_def, div_le_iff₀ hV]
  have hmul : (#H.edges : ℝ) * (r : ℝ) ≤ (H.maxDegree : ℝ) * (Fintype.card V : ℝ) := by
    rw [mul_comm, mul_comm (H.maxDegree : ℝ)]
    exact_mod_cast H.mul_card_edges_le_card_mul_maxDegree
  linarith

/-- Isomorphic uniform hypergraphs on finite vertex types have equal average degrees. -/
theorem Iso.avgDegree_eq [Fintype U] [Fintype V] {G : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : G.Iso H) : G.avgDegree = H.avgDegree := by
  rw [← φ.mapEquiv_eq, avgDegree_mapEquiv]

/-- The **extremal average degree** `d(n, F) = r * ex(n, F) / n` (`0` when `n = 0`). -/
noncomputable def extremalAvgDegree [Fintype W] (F : UniformHypergraph r W) (n : ℕ) : ℝ :=
  (r : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ)

/-- Definitional unfolding of `extremalAvgDegree F n`. -/
lemma extremalAvgDegree_def [Fintype W] (F : UniformHypergraph r W) (n : ℕ) :
    extremalAvgDegree F n = (r : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ) := by rfl

/-- The extremal average degree `extremalAvgDegree F n` is nonnegative. -/
lemma extremalAvgDegree_nonneg [Fintype W] (F : UniformHypergraph r W) (n : ℕ) :
    0 ≤ extremalAvgDegree F n := by
  rw [extremalAvgDegree_def]; positivity

/-- Every extremal `F`-free hypergraph on `Fin n` has average degree equal to `d(n, F)`. -/
theorem extremalAvgDegree_eq_avgDegree_of_mem_extremalFamily [Fintype W]
    {F : UniformHypergraph r W} {n : ℕ} {H : UniformHypergraph r (Fin n)}
    (hH : H ∈ extremalFamily F n) : extremalAvgDegree F n = H.avgDegree := by
  rw [extremalAvgDegree_def, avgDegree_def, Fintype.card_fin, (mem_extremalFamily_iff.mp hH).2]

/-- The **extremal difference** `δ(n, F) = ex(n, F) - ex(n - 1, F)` computed in `ℝ`. -/
noncomputable def extremalDiff [Fintype W] (F : UniformHypergraph r W) (n : ℕ) : ℝ :=
  (singleTuranNumber F n : ℝ) - (singleTuranNumber F (n - 1) : ℝ)

/-- Definitional unfolding of `extremalDiff F n`. -/
lemma extremalDiff_def [Fintype W] (F : UniformHypergraph r W) (n : ℕ) :
    extremalDiff F n = (singleTuranNumber F n : ℝ) - (singleTuranNumber F (n - 1) : ℝ) := by rfl

/-- When `n ≠ 0`, every extremal `F`-free hypergraph `H` on `Fin n` satisfies
`δ(n, F) ≤ δ(H)`. -/
theorem extremalDiff_le_minDegree_of_mem_extremalFamily [Fintype W] {F : UniformHypergraph r W}
    {n : ℕ} [NeZero n] {H : UniformHypergraph r (Fin n)} (hH : H ∈ extremalFamily F n) :
    extremalDiff F n ≤ (H.minDegree : ℝ) := by
  rw [extremalDiff_def]
  rcases mem_extremalFamily_iff.mp hH with ⟨hHfree, hHcard⟩
  have hex : ∀ v : Fin n, singleTuranNumber F n ≤ singleTuranNumber F (n - 1) + H.degree v := by
    intro v
    let S : Finset (Fin n) := univ.erase v
    have hH'free : ¬ F.Embeds (H.restrict S) := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨g, hg⟩
      rcases isEmbed_iff.mp (H.isInducedEmbed_restrict S).isEmbed with ⟨hvalinj, hvalhom⟩
      exact hHfree (embeds_iff.mpr ⟨Subtype.val ∘ g, isEmbed_iff.mpr
        ⟨hvalinj.comp (isEmbed_iff.mp hg).1, hvalhom.comp (isEmbed_iff.mp hg).2⟩⟩)
    have hScard : Fintype.card ↥S = n - 1 := by
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hle1 : #(H.restrict S).edges ≤ singleTuranNumber F (n - 1) := by
      simpa [hScard] using card_edges_le_singleTuranNumber_of_fintype hH'free
    have hsub : H.edges ⊆ (H.induce S).edges ∪ H.incEdges v := fun e he ↦ by
      by_cases hv : v ∈ e
      · exact mem_union_right _ (mem_incEdges_iff.mpr ⟨he, hv⟩)
      · exact mem_union_left _ (mem_induce_edges_iff.mpr ⟨he, fun x hx ↦
          mem_erase.mpr ⟨fun hEq ↦ hv (hEq ▸ hx), mem_univ x⟩⟩)
    have hle2 : #H.edges ≤ #(H.induce S).edges + H.degree v := by
      rw [degree_def]; exact (card_le_card hsub).trans (card_union_le _ _)
    rw [← card_edges_restrict H S, hHcard] at hle2; omega
  have hmin : singleTuranNumber F n ≤ singleTuranNumber F (n - 1) + H.minDegree := by
    rw [minDegree_def]
    rcases mem_image.mp (min'_mem (univ.image H.degree) (univ_nonempty.image H.degree)) with
      ⟨v, _, hv⟩
    exact hv ▸ hex v
  have hminR : (singleTuranNumber F n : ℝ) ≤
      (singleTuranNumber F (n - 1) : ℝ) + (H.minDegree : ℝ) := by exact_mod_cast hmin
  linarith

/-- For every `F` and every `n : ℕ`, `δ(n, F) ≤ d(n, F)`. -/
theorem extremalDiff_le_extremalAvgDegree [Fintype W] (F : UniformHypergraph r W) (n : ℕ) :
    extremalDiff F n ≤ extremalAvgDegree F n := by
  by_cases hn : n = 0
  · subst hn; simp [extremalDiff_def, extremalAvgDegree_def]
  · have : NeZero n := ⟨hn⟩
    by_cases hempty : ¬ F.Embeds (empty r (Fin n))
    · rcases nonempty_extremalFamily_of_not_embeds_empty hempty with ⟨H, hH⟩
      rw [extremalAvgDegree_eq_avgDegree_of_mem_extremalFamily hH]
      exact (extremalDiff_le_minDegree_of_mem_extremalFamily hH).trans H.minDegree_le_avgDegree
    · have hzero : singleTuranNumber F n = 0 := by
        rw [singleTuranNumber_def, turanNumber_def]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
        rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hG
        rcases embeds_iff.mp (not_not.mp hempty) with ⟨f, hf⟩
        exact absurd (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1,
          (isEmbed_iff.mp hf).2.mono_right (by simp)⟩⟩) hG
      rw [extremalDiff_def, extremalAvgDegree_def, hzero, Nat.cast_zero, zero_sub,
        mul_zero, zero_div, neg_nonpos]
      exact Nat.cast_nonneg _

/-- Local `(f₁, f₂)`-**boundedness** at `n`: every `F`-free `r`-uniform hypergraph `H` on `Fin n`
with `H.avgDegree ≥ d(n, F) - f₁ n` satisfies `H.maxDegree ≤ d(n, F) + f₂ n`. -/
def IsBoundedAt [Fintype W] (F : UniformHypergraph r W) (f₁ f₂ : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ [NeZero n] (H : UniformHypergraph r (Fin n)), ¬ F.Embeds H →
    extremalAvgDegree F n - f₁ n ≤ H.avgDegree → (H.maxDegree : ℝ) ≤ extremalAvgDegree F n + f₂ n

/-- Definitional unfolding of `IsBoundedAt F f₁ f₂ n`. -/
lemma isBoundedAt_def [Fintype W] (F : UniformHypergraph r W) (f₁ f₂ : ℕ → ℝ) (n : ℕ) :
    IsBoundedAt F f₁ f₂ n =
      (∀ [NeZero n] (H : UniformHypergraph r (Fin n)), ¬ F.Embeds H →
        extremalAvgDegree F n - f₁ n ≤ H.avgDegree →
        (H.maxDegree : ℝ) ≤ extremalAvgDegree F n + f₂ n) := by rfl

/-- Characterization of `IsBoundedAt F f₁ f₂ n`. -/
@[simp, grind =] lemma isBoundedAt_iff [Fintype W] {F : UniformHypergraph r W}
    {f₁ f₂ : ℕ → ℝ} {n : ℕ} :
    IsBoundedAt F f₁ f₂ n ↔
      ∀ [NeZero n] (H : UniformHypergraph r (Fin n)), ¬ F.Embeds H →
        extremalAvgDegree F n - f₁ n ≤ H.avgDegree →
        (H.maxDegree : ℝ) ≤ extremalAvgDegree F n + f₂ n := Iff.rfl

/-- Boundedness at `n` is monotone: decreasing `f₁ n` and increasing `f₂ n` preserves it. -/
lemma IsBoundedAt.mono [Fintype W] {F : UniformHypergraph r W} {f₁ f₁' f₂ f₂' : ℕ → ℝ} {n : ℕ}
    (h : IsBoundedAt F f₁ f₂ n) (h₁ : f₁' n ≤ f₁ n) (h₂ : f₂ n ≤ f₂' n) :
    IsBoundedAt F f₁' f₂' n :=
  fun [NeZero n] H hH havg ↦ (h H hH (by linarith)).trans (by linarith)

/-- Global `(f₁, f₂)`-**boundedness** of `F`: `IsBoundedAt F f₁ f₂ n` holds for all `n : ℕ`. -/
def IsBounded [Fintype W] (F : UniformHypergraph r W) (f₁ f₂ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, IsBoundedAt F f₁ f₂ n

/-- Definitional unfolding of `IsBounded F f₁ f₂`. -/
lemma isBounded_def [Fintype W] (F : UniformHypergraph r W) (f₁ f₂ : ℕ → ℝ) :
    IsBounded F f₁ f₂ = ∀ n : ℕ, IsBoundedAt F f₁ f₂ n := by rfl

/-- Characterization of `IsBounded F f₁ f₂`. -/
@[simp, grind =] lemma isBounded_iff [Fintype W] {F : UniformHypergraph r W} {f₁ f₂ : ℕ → ℝ} :
    IsBounded F f₁ f₂ ↔ ∀ n : ℕ, IsBoundedAt F f₁ f₂ n := Iff.rfl

/-- Global boundedness is monotone in `(f₁, f₂)`. -/
lemma IsBounded.mono [Fintype W] {F : UniformHypergraph r W} {f₁ f₁' f₂ f₂' : ℕ → ℝ}
    (h : IsBounded F f₁ f₂) (h₁ : ∀ n, f₁' n ≤ f₁ n) (h₂ : ∀ n, f₂ n ≤ f₂' n) :
    IsBounded F f₁' f₂' := fun n ↦ IsBoundedAt.mono (h n) (h₁ n) (h₂ n)

/-- Asymptotic `(f₁, f₂)`-**boundedness** of `F`: `IsBoundedAt F f₁ f₂ n` holds for all
sufficiently large `n`. -/
def IsEventuallyBounded [Fintype W] (F : UniformHypergraph r W) (f₁ f₂ : ℕ → ℝ) : Prop :=
  ∀ᶠ n in Filter.atTop, IsBoundedAt F f₁ f₂ n

/-- Definitional unfolding of `IsEventuallyBounded F f₁ f₂`. -/
lemma isEventuallyBounded_def [Fintype W] (F : UniformHypergraph r W) (f₁ f₂ : ℕ → ℝ) :
    IsEventuallyBounded F f₁ f₂ = ∀ᶠ n in Filter.atTop, IsBoundedAt F f₁ f₂ n := by rfl

/-- Characterization of `IsEventuallyBounded F f₁ f₂`. -/
@[simp, grind =] lemma isEventuallyBounded_iff [Fintype W] {F : UniformHypergraph r W}
    {f₁ f₂ : ℕ → ℝ} :
    IsEventuallyBounded F f₁ f₂ ↔ ∀ᶠ n in Filter.atTop, IsBoundedAt F f₁ f₂ n := Iff.rfl

/-- Eventual boundedness is monotone in `(f₁, f₂)`. -/
lemma IsEventuallyBounded.mono [Fintype W] {F : UniformHypergraph r W} {f₁ f₁' f₂ f₂' : ℕ → ℝ}
    (h : IsEventuallyBounded F f₁ f₂) (h₁ : ∀ᶠ n in Filter.atTop, f₁' n ≤ f₁ n)
    (h₂ : ∀ᶠ n in Filter.atTop, f₂ n ≤ f₂' n) : IsEventuallyBounded F f₁' f₂' := by
  filter_upwards [h, h₁, h₂] with n hn hn₁ hn₂; exact IsBoundedAt.mono hn hn₁ hn₂

/-- Local `g`-**smoothness** of `ex(·, F)` at `n`: `|δ(n, F) - d(n - 1, F)| ≤ g n`. -/
def IsSmoothAt [Fintype W] (F : UniformHypergraph r W) (g : ℕ → ℝ) (n : ℕ) : Prop :=
  |extremalDiff F n - extremalAvgDegree F (n - 1)| ≤ g n

/-- Definitional unfolding of `IsSmoothAt F g n`. -/
lemma isSmoothAt_def [Fintype W] (F : UniformHypergraph r W) (g : ℕ → ℝ) (n : ℕ) :
    IsSmoothAt F g n = (|extremalDiff F n - extremalAvgDegree F (n - 1)| ≤ g n) := by rfl

/-- Characterization of `IsSmoothAt F g n`. -/
@[simp, grind =] lemma isSmoothAt_iff [Fintype W] {F : UniformHypergraph r W} {g : ℕ → ℝ}
    {n : ℕ} : IsSmoothAt F g n ↔ |extremalDiff F n - extremalAvgDegree F (n - 1)| ≤ g n := Iff.rfl

/-- Smoothness at `n` is monotone in `g n`. -/
lemma IsSmoothAt.mono [Fintype W] {F : UniformHypergraph r W} {g g' : ℕ → ℝ} {n : ℕ}
    (h : IsSmoothAt F g n) (hgg' : g n ≤ g' n) : IsSmoothAt F g' n := h.trans hgg'

/-- Global `g`-**smoothness** of `ex(·, F)`: `IsSmoothAt F g n` holds for all `n : ℕ`. -/
def IsSmooth [Fintype W] (F : UniformHypergraph r W) (g : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, IsSmoothAt F g n

/-- Definitional unfolding of `IsSmooth F g`. -/
lemma isSmooth_def [Fintype W] (F : UniformHypergraph r W) (g : ℕ → ℝ) :
    IsSmooth F g = ∀ n : ℕ, IsSmoothAt F g n := by rfl

/-- Characterization of `IsSmooth F g`. -/
@[simp, grind =] lemma isSmooth_iff [Fintype W] {F : UniformHypergraph r W} {g : ℕ → ℝ} :
    IsSmooth F g ↔ ∀ n : ℕ, IsSmoothAt F g n := Iff.rfl

/-- Global smoothness is monotone in `g`. -/
lemma IsSmooth.mono [Fintype W] {F : UniformHypergraph r W} {g g' : ℕ → ℝ}
    (h : IsSmooth F g) (hgg' : ∀ n, g n ≤ g' n) : IsSmooth F g' :=
  fun n ↦ IsSmoothAt.mono (h n) (hgg' n)

/-- Asymptotic `g`-**smoothness** of `ex(·, F)`: `IsSmoothAt F g n` holds for all sufficiently
large `n`. -/
def IsEventuallySmooth [Fintype W] (F : UniformHypergraph r W) (g : ℕ → ℝ) : Prop :=
  ∀ᶠ n in Filter.atTop, IsSmoothAt F g n

/-- Definitional unfolding of `IsEventuallySmooth F g`. -/
lemma isEventuallySmooth_def [Fintype W] (F : UniformHypergraph r W) (g : ℕ → ℝ) :
    IsEventuallySmooth F g = ∀ᶠ n in Filter.atTop, IsSmoothAt F g n := by rfl

/-- Characterization of `IsEventuallySmooth F g`. -/
@[simp, grind =] lemma isEventuallySmooth_iff [Fintype W] {F : UniformHypergraph r W}
    {g : ℕ → ℝ} : IsEventuallySmooth F g ↔ ∀ᶠ n in Filter.atTop, IsSmoothAt F g n := Iff.rfl

/-- Eventual smoothness is monotone in `g`. -/
lemma IsEventuallySmooth.mono [Fintype W] {F : UniformHypergraph r W} {g g' : ℕ → ℝ}
    (h : IsEventuallySmooth F g) (hgg' : ∀ᶠ n in Filter.atTop, g n ≤ g' n) :
    IsEventuallySmooth F g' := by
  filter_upwards [h, hgg'] with n hn hn'; exact IsSmoothAt.mono hn hn'

end ExtremalAndSmoothness

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma singleTuranNumber_complete_two_two (n : ℕ) :
    singleTuranNumber (complete 2 (Fin 2)) n = 0 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
  suffices hzero : H.edges = ∅ by simp [hzero]
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
  let eFin : Fin 2 ≃ ↥e := (e.equivFinOfCardEq (H.edge_card e he)).symm
  refine hH (embeds_iff.mpr ⟨fun i ↦ (eFin i).1, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp eFin.injective, isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
  have himg : a.image (fun i ↦ (eFin i).1) = e := by
    rw [Finset.eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)]
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).2, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp⟩⟩
  rwa [himg]

private lemma singleTuranNumber_complete_two_three_one :
    singleTuranNumber (complete 2 (Fin 3)) 1 = 0 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H _ ↦ ?_)
  simpa [Nat.choose] using H.card_edges_le

private lemma singleTuranNumber_complete_two_three_two :
    singleTuranNumber (complete 2 (Fin 3)) 2 = 1 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine le_antisymm (Finset.sup_le fun H _ ↦ by simpa [Nat.choose] using H.card_edges_le) ?_
  have hfree : ¬ (complete 2 (Fin 3)).Embeds (complete 2 (Fin 2)) := fun hemb ↦ by
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    simp at hcard
  have hmem : complete 2 (Fin 2) ∈ freeHypergraphs 2 (singletonFamily (complete 2 (Fin 3))) 2 :=
    mem_freeHypergraphs_iff.mpr (isFree_singletonFamily_iff.mpr hfree)
  have hcard : #(complete 2 (Fin 2)).edges = 1 := by rw [card_edges_complete]; decide
  simpa [hcard] using Finset.le_sup (f := fun G : UniformHypergraph 2 (Fin 2) ↦ #G.edges) hmem

private lemma not_embeds_complete_two_three_starTwoFin3 :
    ¬ (complete 2 (Fin 3)).Embeds starTwoFin3 := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hinj := (isEmbed_iff.mp hf).1
  have hsub : (({ {0, 1}, {0, 2}, {1, 2} } : Finset (Finset (Fin 3))).image (·.image f)) ⊆
      starTwoFin3.edges := fun _ he ↦ by
    rcases mem_image.mp he with ⟨e, hemem, rfl⟩
    exact (isHom_iff.mp (isEmbed_iff.mp hf).2) e (by
      rw [mem_edges_complete]
      rcases mem_insert.mp hemem with rfl | hemem
      · decide
      · rcases mem_insert.mp hemem with rfl | hemem
        · decide
        · rw [mem_singleton.mp hemem]; decide)
  have hcard3 :
      #(({ {0, 1}, {0, 2}, {1, 2} } : Finset (Finset (Fin 3))).image (·.image f)) = 3 := by
    rw [card_image_of_injOn]
    · decide
    · intro e₁ _ e₂ _ hEq; ext x
      have hx := congrArg (f x ∈ ·) hEq
      simp only [mem_image, hinj.eq_iff, exists_eq_right] at hx
      exact eq_iff_iff.mp hx
  have hcard2 : #starTwoFin3.edges = 2 := by
    rw [edges_starTwoFin3, card_insert_of_notMem (by decide), card_singleton]
  have hle := card_le_card hsub; omega

private lemma singleTuranNumber_complete_two_three_three :
    singleTuranNumber (complete 2 (Fin 3)) 3 = 2 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine le_antisymm (Finset.sup_le fun H hH ↦ ?_) ?_
  · rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    by_contra! hgt
    have hcard : #H.edges = 3 := le_antisymm (by simpa using H.card_edges_le) hgt
    have hsub : H.edges = (complete 2 (Fin 3)).edges :=
      eq_of_subset_of_card_le (fun e he ↦ mem_edges_complete.mpr (H.edge_card e he))
        (by rw [card_edges_complete]; simpa using hcard.ge)
    exact hH (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
      isHom_iff.mpr fun e he ↦ by rw [image_id, hsub]; exact he⟩⟩)
  · have hmem : starTwoFin3 ∈ freeHypergraphs 2 (singletonFamily (complete 2 (Fin 3))) 3 :=
      mem_freeHypergraphs_iff.mpr (isFree_singletonFamily_iff.mpr
        not_embeds_complete_two_three_starTwoFin3)
    have hcard : #starTwoFin3.edges = 2 := by
      rw [edges_starTwoFin3, card_insert_of_notMem (by decide), card_singleton]
    have hle := Finset.le_sup (f := fun G : UniformHypergraph 2 (Fin 3) ↦ #G.edges) hmem
    rwa [hcard] at hle

/-- Non-vacuity and separation witnesses for `extremalFamily`, `IsBounded`, `IsBoundedAt`,
`IsSmooth`, and `IsSmoothAt` on `Fin 3`, `complete 2 (Fin 2)`, and `complete 2 (Fin 3)`. -/
theorem exists_nontrivial_extremal_bounded_smooth_witnesses :
    empty 2 (Fin 3) ∈ extremalFamily (complete 2 (Fin 2)) 3 ∧
      complete 2 (Fin 3) ∉ extremalFamily (complete 2 (Fin 2)) 3 ∧
      IsBounded (complete 2 (Fin 2)) 0 0 ∧
      IsSmooth (complete 2 (Fin 2)) 0 ∧
      starTwoFin3 ∈ extremalFamily (complete 2 (Fin 3)) 3 ∧
      ¬ IsBoundedAt (complete 2 (Fin 3)) 0 0 3 ∧
      IsSmoothAt (complete 2 (Fin 3)) (fun _ ↦ 1) 2 ∧
      ¬ IsSmoothAt (complete 2 (Fin 3)) 0 2 := by
  refine ⟨mem_extremalFamily_iff.mpr ⟨fun hemb ↦ ?_, by simp [singleTuranNumber_complete_two_two]⟩,
    fun h ↦ ?_, fun n _ H hfree _ ↦ ?_, fun n ↦ ?_, mem_extremalFamily_iff.mpr
      ⟨not_embeds_complete_two_three_starTwoFin3, ?_⟩, fun h ↦ ?_, ?_, ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have himg := (isHom_iff.mp (isEmbed_iff.mp hf).2) {0, 1} (by rw [mem_edges_complete]; decide)
    rw [edges_empty] at himg; exact notMem_empty _ himg
  · have h2 := (mem_extremalFamily_iff.mp h).2
    rw [card_edges_complete, singleTuranNumber_complete_two_two] at h2; simp at h2
  · have hle := card_edges_le_singleTuranNumber hfree
    rw [singleTuranNumber_complete_two_two, Nat.le_zero, card_eq_zero] at hle
    have hmax0 : H.maxDegree = 0 := Nat.eq_zero_of_le_zero
      (maxDegree_le_of_forall_degree_le fun v ↦ by simp [degree_def, incEdges_def, hle])
    rw [hmax0, Nat.cast_zero, extremalAvgDegree_def, singleTuranNumber_complete_two_two,
      Nat.cast_zero, mul_zero, zero_div, Pi.zero_apply, add_zero]
  · simp [extremalDiff_def, extremalAvgDegree_def, singleTuranNumber_complete_two_two]
  · rw [singleTuranNumber_complete_two_three_three, edges_starTwoFin3,
      card_insert_of_notMem (by decide), card_singleton]
  · have havg : starTwoFin3.avgDegree = extremalAvgDegree (complete 2 (Fin 3)) 3 := by
      rw [avgDegree_def, extremalAvgDegree_def, Fintype.card_fin,
        singleTuranNumber_complete_two_three_three, edges_starTwoFin3,
        card_insert_of_notMem (by decide), card_singleton]
    have hbd := h starTwoFin3 not_embeds_complete_two_three_starTwoFin3 (by simp [havg])
    have hdeg0 : starTwoFin3.degree 0 = 2 := by
      rw [degree_def, incEdges_def, edges_starTwoFin3]; decide
    have hle_max : (2 : ℝ) ≤ (starTwoFin3.maxDegree : ℝ) :=
      by exact_mod_cast hdeg0 ▸ starTwoFin3.degree_le_maxDegree 0
    have havgval : extremalAvgDegree (complete 2 (Fin 3)) 3 = 4 / 3 := by
      rw [extremalAvgDegree_def, singleTuranNumber_complete_two_three_three]; norm_num
    rw [havgval, Pi.zero_apply, add_zero] at hbd; linarith
  · rw [isSmoothAt_def, extremalDiff_def, extremalAvgDegree_def,
      singleTuranNumber_complete_two_three_two, singleTuranNumber_complete_two_three_one]
    norm_num
  · rw [isSmoothAt_def, extremalDiff_def, extremalAvgDegree_def,
      singleTuranNumber_complete_two_three_two, singleTuranNumber_complete_two_three_one]
    norm_num

end Witnesses

end TauCeti.UniformHypergraph
