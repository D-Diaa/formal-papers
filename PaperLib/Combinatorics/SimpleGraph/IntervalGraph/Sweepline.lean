module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.ClawNumber
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Open/Integer Interval Representations, Proper Interval Graphs, and Greedy Sweepline Decompositions

This module develops open real-interval graphs
(`PaperLib.Combinatorics.IntervalGraph.openIntervalGraph`), integer-endpoint open-interval graphs
(`PaperLib.Combinatorics.IntervalGraph.intIntervalGraph`), proper interval graphs
(`PaperLib.Combinatorics.IntervalGraph.IsProperIntervalGraph`, their Bogart–West equivalence with
unit-interval graphs `PaperLib.Combinatorics.IntervalGraph.IsUnitIntervalGraph`, and their
$K_{1,3}$-freeness $\psi(G) \le 2$), finite endpoint rank discretization
(`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.exists_int_representation`), and the greedy
right-endpoint sweepline clique-and-independent-set decomposition
(`PaperLib.Combinatorics.IntervalGraph.exists_sweepline_decomposition`), yielding
$\alpha(G) = \vartheta(G)$ for all finite interval graphs
(`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.indepNum_eq_cliqueCoverNumber`) and barrier
separation (`PaperLib.Combinatorics.IntervalGraph.sweepline_barrier`,
`PaperLib.Combinatorics.IntervalGraph.not_adj_of_notMem_biUnion_sweepline`).

## Main declarations

- **Open & integer interval representations**:
  `PaperLib.Combinatorics.IntervalGraph.openIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.openIntervalGraph_def`,
  `PaperLib.Combinatorics.IntervalGraph.openIntervalGraph_adj`,
  `PaperLib.Combinatorics.IntervalGraph.openIntervalGraph_adj_iff_lt`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_openIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_of_eq_openIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.intIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.intIntervalGraph_def`,
  `PaperLib.Combinatorics.IntervalGraph.intIntervalGraph_adj`,
  `PaperLib.Combinatorics.IntervalGraph.instDecidableRelIntIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_intIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.exists_int_representation`.
- **Proper interval graphs**: `PaperLib.Combinatorics.IntervalGraph.IsProperIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isProperIntervalGraph_def`,
  `PaperLib.Combinatorics.IntervalGraph.isProperIntervalGraph_iff`,
  `PaperLib.Combinatorics.IntervalGraph.IsProperIntervalGraph.isIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsUnitIntervalGraph.isProperIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsProperIntervalGraph.isUnitIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isProperIntervalGraph_iff_isUnitIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsProperIntervalGraph.clawNumber_le_two`.
- **Greedy sweepline decomposition & barriers**:
  `PaperLib.Combinatorics.IntervalGraph.exists_sweepline_decomposition`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.indepNum_eq_cliqueCoverNumber`,
  `PaperLib.Combinatorics.IntervalGraph.sweepline_barrier`,
  `PaperLib.Combinatorics.IntervalGraph.not_adj_of_notMem_biUnion_sweepline`.
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open _root_.SimpleGraph
open PaperLib.SimpleGraph (IsCliqueCoverable isCliqueCoverable_iff cliqueCoverNumber
  cliqueCoverNumber_le_iff_isCliqueCoverable indepNum_le_cliqueCoverNumber)

section OpenAndIntegerRepresentations

variable {V α : Type*}

/-- The intersection graph on `V` of open intervals `v ↦ Set.Ioo (l v) (r v)` in a linear order
`α`. -/
@[expose]
def openIntervalGraph [LinearOrder α] (l r : V → α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (Set.Ioo (l u) (r u) ∩ Set.Ioo (l v) (r v)).Nonempty
  symm := ⟨fun _ _ ⟨hne, hx⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `PaperLib.Combinatorics.IntervalGraph.openIntervalGraph`. -/
lemma openIntervalGraph_def [LinearOrder α] (l r : V → α) :
    openIntervalGraph l r =
      { Adj := fun u v ↦ u ≠ v ∧ (Set.Ioo (l u) (r u) ∩ Set.Ioo (l v) (r v)).Nonempty
        symm := ⟨fun _ _ ⟨hne, hx⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem openIntervalGraph_adj [LinearOrder α] {l r : V → α} {u v : V} :
    (openIntervalGraph l r).Adj u v ↔
      u ≠ v ∧ (Set.Ioo (l u) (r u) ∩ Set.Ioo (l v) (r v)).Nonempty := Iff.rfl

/-- In a densely ordered linear order `α`, when `l v < r v` for every vertex `v`, adjacency in
`openIntervalGraph l r` is equivalent to `u ≠ v ∧ l u < r v ∧ l v < r u`. -/
theorem openIntervalGraph_adj_iff_lt [LinearOrder α] [DenselyOrdered α] {l r : V → α}
    (hlr : ∀ v, l v < r v) {u v : V} :
    (openIntervalGraph l r).Adj u v ↔ u ≠ v ∧ l u < r v ∧ l v < r u := by
  rw [openIntervalGraph_adj, Set.Ioo_inter_Ioo, Set.nonempty_Ioo, max_lt_iff, lt_min_iff,
    lt_min_iff]
  exact ⟨fun ⟨hne, ⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ ⟨hne, h1, h2⟩,
    fun ⟨hne, h1, h2⟩ ↦ ⟨hne, ⟨hlr u, h1⟩, ⟨h2, hlr v⟩⟩⟩

/-- Every open real-interval graph `openIntervalGraph l r` with `∀ v, l v < r v` is an interval
graph. -/
theorem isIntervalGraph_openIntervalGraph {l r : V → ℝ} (hlr : ∀ v, l v < r v) :
    IsIntervalGraph (openIntervalGraph l r) :=
  ⟨fun v ↦ Set.Ioo (l v) (r v),
    ⟨fun v ↦ ⟨Set.nonempty_Ioo.mpr (hlr v), Set.ordConnected_Ioo⟩,
      fun _ _ hne ↦ ⟨And.right, fun h ↦ ⟨hne, h⟩⟩⟩⟩

/-- Any graph equal to `openIntervalGraph l r` for `l, r : V → ℝ` with `∀ v, l v < r v` is an
interval graph. -/
theorem isIntervalGraph_of_eq_openIntervalGraph {G : SimpleGraph V} {l r : V → ℝ}
    (hlr : ∀ v, l v < r v) (hG : G = openIntervalGraph l r) : IsIntervalGraph G :=
  hG ▸ isIntervalGraph_openIntervalGraph hlr

/-- The intersection graph on `V` of open intervals `(l v, r v) ⊆ ℝ` with integer endpoints
`l, r : V → ℤ`, guarding nonemptiness (`l u < r u ∧ l v < r v`) directly in adjacency. -/
@[expose]
def intIntervalGraph (l r : V → ℤ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ l u < r u ∧ l v < r v ∧ l u < r v ∧ l v < r u
  symm := ⟨fun _ _ ⟨hne, hu, hv, h1, h2⟩ ↦ ⟨hne.symm, hv, hu, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `PaperLib.Combinatorics.IntervalGraph.intIntervalGraph`. -/
lemma intIntervalGraph_def (l r : V → ℤ) :
    intIntervalGraph l r =
      { Adj := fun u v ↦ u ≠ v ∧ l u < r u ∧ l v < r v ∧ l u < r v ∧ l v < r u
        symm := ⟨fun _ _ ⟨hne, hu, hv, h1, h2⟩ ↦ ⟨hne.symm, hv, hu, h2, h1⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem intIntervalGraph_adj {l r : V → ℤ} {u v : V} :
    (intIntervalGraph l r).Adj u v ↔
      u ≠ v ∧ l u < r u ∧ l v < r v ∧ l u < r v ∧ l v < r u := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.Combinatorics.IntervalGraph.intIntervalGraph`. -/
instance instDecidableRelIntIntervalGraph [DecidableEq V] (l r : V → ℤ) :
    DecidableRel (intIntervalGraph l r).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Whenever `l v < r v` everywhere, `intIntervalGraph l r` is an interval graph. -/
theorem isIntervalGraph_intIntervalGraph {l r : V → ℤ} (hlr : ∀ v, l v < r v) :
    IsIntervalGraph (intIntervalGraph l r) := by
  refine isIntervalGraph_of_eq_openIntervalGraph
    (l := fun v ↦ (l v : ℝ)) (r := fun v ↦ (r v : ℝ))
    (fun v ↦ Int.cast_lt.mpr (hlr v)) ?_
  ext u v
  rw [intIntervalGraph_adj, openIntervalGraph_adj_iff_lt (fun w ↦ Int.cast_lt.mpr (hlr w))]
  simp [hlr u, hlr v]

/-- **Integer-endpoint representation theorem**: every finite interval graph `G` admits integer
endpoint maps `l, r : V → ℤ` with `l x < r x` for all `x` and `G = intIntervalGraph l r`. -/
theorem IsIntervalGraph.exists_int_representation [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) :
    ∃ l r : V → ℤ, (∀ x, l x < r x) ∧ G = intIntervalGraph l r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨l₀, r₀, hlr₀⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
  let E : Finset ℝ := Finset.univ.image l₀ ∪ Finset.univ.image r₀
  let rk : ℝ → ℤ := fun x ↦ ((E.filter (· < x)).card : ℤ)
  have hl_mem (v : V) : l₀ v ∈ E :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hr_mem (v : V) : r₀ v ∈ E :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hrk_le {a b : ℝ} (hb : b ∈ E) : a ≤ b ↔ rk a ≤ rk b := by
    constructor
    · intro hab
      have hsub : E.filter (· < a) ⊆ E.filter (· < b) := fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_of_lt_of_le hz.2 hab⟩
      exact Int.ofNat_le.mpr (Finset.card_le_card hsub)
    · intro hle
      by_contra hnot
      have hba : b < a := lt_of_not_ge hnot
      have hssub : E.filter (· < b) ⊂ E.filter (· < a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hba⟩
        · have hb_in : b ∈ E.filter (· < a) := Finset.mem_filter.mpr ⟨hb, hba⟩
          rw [← heq, Finset.mem_filter] at hb_in
          exact lt_irrefl b hb_in.2
      have hlt : rk b < rk a := Int.ofNat_lt.mpr (Finset.card_lt_card hssub)
      omega
  let l : V → ℤ := fun x ↦ rk (l₀ x)
  let r : V → ℤ := fun x ↦ rk (r₀ x) + 1
  have hlt (x : V) : l x < r x := by
    have hle := (hrk_le (hr_mem x)).mp (hlr₀.le x)
    dsimp only [l, r]
    omega
  refine ⟨l, r, hlt, ?_⟩
  ext u v
  by_cases hne : u = v
  · subst hne; simp
  · rw [hlr₀.adj_iff_le hne, intIntervalGraph_adj, hrk_le (hr_mem v), hrk_le (hr_mem u)]
    have hlu := hlt u
    have hlv := hlt v
    dsimp only [l, r] at hlu hlv ⊢
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hne, hlu, hlv, by omega, by omega⟩,
      fun ⟨_, _, _, h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

end OpenAndIntegerRepresentations

section ProperIntervalGraphs

variable {V : Type*}

/-- A simple graph `G` is a **proper interval graph** if it is the intersection graph of open real
intervals `(l v, r v)` with `l v < r v` in which no interval properly contains another
(`¬ (l u < l v ∧ r v < r u)`). -/
@[expose]
def IsProperIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ,
    (∀ v, l v < r v) ∧ (∀ u v, ¬ (l u < l v ∧ r v < r u)) ∧ G = openIntervalGraph l r

/-- Definitional expansion of `PaperLib.Combinatorics.IntervalGraph.IsProperIntervalGraph`. -/
lemma isProperIntervalGraph_def (G : SimpleGraph V) :
    IsProperIntervalGraph G =
      (∃ l r : V → ℝ,
        (∀ v, l v < r v) ∧ (∀ u v, ¬ (l u < l v ∧ r v < r u)) ∧ G = openIntervalGraph l r) := rfl

@[grind =]
theorem isProperIntervalGraph_iff {G : SimpleGraph V} :
    IsProperIntervalGraph G ↔
      ∃ l r : V → ℝ,
        (∀ v, l v < r v) ∧ (∀ u v, ¬ (l u < l v ∧ r v < r u)) ∧
          G = openIntervalGraph l r :=
  Iff.rfl

/-- Every proper interval graph is an interval graph. -/
theorem IsProperIntervalGraph.isIntervalGraph {G : SimpleGraph V}
    (hG : IsProperIntervalGraph G) : IsIntervalGraph G := by
  obtain ⟨l, r, hlr, _, hG_eq⟩ := hG
  exact isIntervalGraph_of_eq_openIntervalGraph hlr hG_eq

/-- Every finite unit-interval graph (closed unit intervals `[l v, l v + 1]`) is a proper
open-interval graph. -/
theorem IsUnitIntervalGraph.isProperIntervalGraph [Finite V] {G : SimpleGraph V}
    (hG : IsUnitIntervalGraph G) : IsProperIntervalGraph G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨l₀, rfl⟩ := hG
  let D : Finset ℝ := (Finset.univ : Finset (V × V)).image (fun p ↦ (l₀ p.2 + 1) - l₀ p.1)
  let Dneg : Finset ℝ := D.filter (· < 0)
  let δ : ℝ := if h : Dneg.Nonempty then min (1 / 4) (-(Dneg.max' h) / 3) else 1 / 4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · have hlt : Dneg.max' h < 0 := (Finset.mem_filter.mp (Dneg.max'_mem h)).2
      exact lt_min (by norm_num) (by linarith)
    · norm_num
  have hδ_lt : δ < 1 / 2 := by
    dsimp only [δ]
    split_ifs with h
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · norm_num
  have hδ_gap : ∀ u v : V, l₀ v + 1 < l₀ u → l₀ v + 1 + δ < l₀ u - δ := by
    intro u v huv
    have hmem : (l₀ v + 1) - l₀ u ∈ Dneg := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩, sub_neg.mpr huv⟩
    have hne : Dneg.Nonempty := ⟨_, hmem⟩
    have hle : (l₀ v + 1) - l₀ u ≤ Dneg.max' hne := Finset.le_max' Dneg _ hmem
    have hδ_le : δ ≤ -(Dneg.max' hne) / 3 := by
      have hδ_eq : δ = min (1 / 4) (-(Dneg.max' hne) / 3) := by simp [δ, hne]
      rw [hδ_eq]
      exact min_le_right _ _
    have hlt0 : Dneg.max' hne < 0 := (Finset.mem_filter.mp (Dneg.max'_mem hne)).2
    linarith
  let l : V → ℝ := fun v ↦ l₀ v - δ
  let r : V → ℝ := fun v ↦ l₀ v + 1 + δ
  have hlr : ∀ v, l v < r v := fun v ↦ by dsimp only [l, r]; linarith
  refine ⟨l, r, hlr, fun u v ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · dsimp only [l, r] at h1 h2; linarith
  · ext u v
    rw [unitIntervalGraph_adj_iff_le, openIntervalGraph_adj_iff_lt hlr]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨huv, hvu⟩
      dsimp only [l, r]
      constructor <;> linarith
    · rintro ⟨huv, hvu⟩
      dsimp only [l, r] at huv hvu
      have hle1 : l₀ u ≤ l₀ v + 1 := by
        by_contra hgt
        push Not at hgt
        have hgap := hδ_gap u v hgt
        linarith
      have hle2 : l₀ v ≤ l₀ u + 1 := by
        by_contra hgt
        push Not at hgt
        have hgap := hδ_gap v u hgt
        linarith
      exact ⟨hle1, hle2⟩

/-- **Bogart–West characterization (finite proper = unit interval graphs)**: every finite proper
open-interval graph admits a closed unit-interval representation (converting an open representation
with `¬ (l u < l v ∧ r v < r u)` into equal-length intervals `[l' v, l' v + 1]`). -/
theorem IsProperIntervalGraph.isUnitIntervalGraph [Finite V] {G : SimpleGraph V}
    (hG : IsProperIntervalGraph G) : IsUnitIntervalGraph G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨l₀, r₀, hlr₀, hprop₀, rfl⟩ := hG
  by_cases hne : IsEmpty V
  · exact ⟨fun v ↦ isEmptyElim v, by ext u; exact isEmptyElim u⟩
  · have hVne : Nonempty V := not_isEmpty_iff.mp hne
    let n := Fintype.card V
    let enum : V ≃ Fin n := Fintype.equivFin V
    let key : V → ℝ ×ₗ ℝ ×ₗ Fin n := fun v ↦ toLex (l₀ v, toLex (r₀ v, enum v))
    have hkey_inj : Function.Injective key := by
      intro u v huv
      have h3 := congrArg (fun p ↦ ofLex (ofLex p).2) huv
      exact enum.injective (congrArg Prod.snd h3)
    let K : Finset (ℝ ×ₗ ℝ ×ₗ Fin n) := Finset.univ.image key
    have hKcard : K.card = n := by
      change (Finset.univ.image key).card = Fintype.card V
      rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
    let kIso : Fin n ≃o K := Finset.orderIsoOfFin K hKcard
    let e : Fin n ≃ V :=
      { toFun := fun i ↦ Classical.choose (Finset.mem_image.mp (kIso i).2)
        invFun := fun v ↦ kIso.symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
        left_inv := fun i ↦ by
          have hspec :=
            Classical.choose_spec (Finset.mem_image.mp (kIso i).2)
          ext1
          have hk : (⟨key (Classical.choose (Finset.mem_image.mp (kIso i).2)),
              Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ : K) = kIso i :=
            Subtype.ext hspec.2
          simpa using congrArg (fun x ↦ (kIso.symm x).1) hk
        right_inv := fun v ↦ by
          have hv_mem : key v ∈ K := Finset.mem_image_of_mem key (Finset.mem_univ v)
          have hspec :=
            Classical.choose_spec (Finset.mem_image.mp (kIso (kIso.symm ⟨key v, hv_mem⟩)).2)
          have hk : key (Classical.choose (Finset.mem_image.mp
              (kIso (kIso.symm ⟨key v, hv_mem⟩)).2)) = key v := by
            rw [hspec.2]
            simp
          exact hkey_inj hk }
    have he_key : ∀ i : Fin n, key (e i) = (kIso i).1 := fun i ↦
      (Classical.choose_spec (Finset.mem_image.mp (kIso i).2)).2
    have he_mono : ∀ {i j : Fin n}, i < j →
        l₀ (e i) ≤ l₀ (e j) ∧ r₀ (e i) ≤ r₀ (e j) := by
      intro i j hij
      have hlt_k : key (e i) < key (e j) := by
        rw [he_key i, he_key j]
        exact kIso.strictMono hij
      have hlex : l₀ (e i) < l₀ (e j) ∨
          (l₀ (e i) = l₀ (e j) ∧
            (r₀ (e i) < r₀ (e j) ∨ r₀ (e i) = r₀ (e j) ∧ enum (e i) < enum (e j))) := by
        simpa [key, Prod.Lex.lt_iff] using hlt_k
      rcases hlex with hll | ⟨hleq, hrest⟩
      · refine ⟨hll.le, le_of_not_gt fun hrr ↦ ?_⟩
        exact hprop₀ (e i) (e j) ⟨hll, hrr⟩
      · rcases hrest with hrr | ⟨hreq, _⟩
        · exact ⟨hleq.le, hrr.le⟩
        · exact ⟨hleq.le, hreq.le⟩
    have hadj_contig : ∀ {i j k : Fin n}, i < j → j < k →
        (openIntervalGraph l₀ r₀).Adj (e i) (e k) →
          (openIntervalGraph l₀ r₀).Adj (e i) (e j) ∧
            (openIntervalGraph l₀ r₀).Adj (e j) (e k) := by
      intro i j k hij hjk hik
      rw [openIntervalGraph_adj_iff_lt hlr₀] at hik
      rw [openIntervalGraph_adj_iff_lt hlr₀, openIntervalGraph_adj_iff_lt hlr₀]
      have hij_m := he_mono hij
      have hjk_m := he_mono hjk
      have hnej : e i ≠ e j := e.injective.ne hij.ne
      have hnejk : e j ≠ e k := e.injective.ne hjk.ne
      have hi_lt : l₀ (e j) < r₀ (e i) := lt_of_le_of_lt hjk_m.1 hik.2.2
      have hk_lt : l₀ (e k) < r₀ (e j) := lt_of_lt_of_le hik.2.2 hij_m.2
      exact ⟨⟨hnej, lt_of_lt_of_le (hlr₀ (e i)) hij_m.2, hi_lt⟩,
        ⟨hnejk, lt_of_le_of_lt hjk_m.1 (hlr₀ (e k)), hk_lt⟩⟩
    have hn_ind : ∀ m : ℕ, (hm : m ≤ n) →
        ∃ f : Fin m → ℝ,
          (∀ {a b : Fin m}, a < b → f a < f b) ∧
          (∀ {a b : Fin m}, a < b →
            ((openIntervalGraph l₀ r₀).Adj
                (e ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩)
                (e ⟨b.1, Nat.lt_of_lt_of_le b.2 hm⟩) ↔
              f b - f a < 1) ∧
            (¬ (openIntervalGraph l₀ r₀).Adj
                (e ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩)
                (e ⟨b.1, Nat.lt_of_lt_of_le b.2 hm⟩) →
              1 < f b - f a)) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun {a} ↦ a.elim0, fun {a} ↦ a.elim0⟩
      | succ m ih =>
        intro hm
        have ha_lt_n : ∀ i : Fin m, i.1 < n := fun i ↦ lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)
        obtain ⟨f, hf_mono, hf_adj⟩ := ih (Nat.le_of_succ_le hm)
        let em : Fin m → V := fun i ↦ e ⟨i.1, ha_lt_n i⟩
        let vm : V := e ⟨m, hm⟩
        let S : Finset (Fin m) := Finset.univ.filter fun i ↦ (openIntervalGraph l₀ r₀).Adj (em i) vm
        have hstep : ∃ y : ℝ, (∀ i : Fin m, f i < y) ∧
            (∀ i : Fin m, ((openIntervalGraph l₀ r₀).Adj (em i) vm ↔ y - f i < 1) ∧
              (¬ (openIntervalGraph l₀ r₀).Adj (em i) vm → 1 < y - f i)) := by
          by_cases hm0 : m = 0
          · subst hm0
            exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            let last : Fin m := ⟨m - 1, by omega⟩
            have hi_le_last : ∀ i : Fin m, i ≤ last := fun i ↦ by
              rw [Fin.le_def]; dsimp only [last]; omega
            by_cases hSne : S.Nonempty
            · let a := S.min' hSne
              have ha_mem : a ∈ S := S.min'_mem hSne
              have ha_adj : (openIntervalGraph l₀ r₀).Adj (em a) vm :=
                (Finset.mem_filter.mp ha_mem).2
              have ha_min : ∀ i : Fin m, (openIntervalGraph l₀ r₀).Adj (em i) vm → a ≤ i :=
                fun i hi ↦ S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
              have hlast_lt_fa : f last < f a + 1 := by
                rcases eq_or_lt_of_le (hi_le_last a) with hal_eq | hal
                · rw [hal_eq]; linarith
                · have hal' : (⟨a.1, by omega⟩ : Fin n) < ⟨last.1, by omega⟩ :=
                    Fin.lt_def.mpr (Fin.lt_def.mp hal)
                  have hlm' : (⟨last.1, by omega⟩ : Fin n) < ⟨m, hm⟩ := by
                    rw [Fin.lt_def]; dsimp only [last]; omega
                  have h_al : (openIntervalGraph l₀ r₀).Adj (em a) (em last) :=
                    (hadj_contig hal' hlm' ha_adj).1
                  have hlt := ((hf_adj hal).1.mp h_al)
                  linarith
              by_cases ha0 : a.1 = 0
              · refine ⟨(f last + (f a + 1)) / 2, ?_, ?_⟩
                · intro i
                  have hile : f i ≤ f last := by
                    rcases eq_or_lt_of_le (hi_le_last i) with hil_eq | hil
                    · rw [hil_eq]
                    · exact (hf_mono hil).le
                  linarith
                · intro i
                  have hai : a ≤ i := by rw [Fin.le_def, ha0]; exact Nat.zero_le _
                  have hadj_i : (openIntervalGraph l₀ r₀).Adj (em i) vm := by
                    rcases eq_or_lt_of_le hai with hai_eq | hia
                    · rw [← hai_eq]; exact ha_adj
                    · have hai' : (⟨a.1, by omega⟩ : Fin n) < ⟨i.1, by omega⟩ :=
                        Fin.lt_def.mpr (Fin.lt_def.mp hia)
                      have him' : (⟨i.1, by omega⟩ : Fin n) < ⟨m, hm⟩ :=
                        Fin.lt_def.mpr i.2
                      exact (hadj_contig hai' him' ha_adj).2
                  have hfa_le : f a ≤ f i := by
                    rcases eq_or_lt_of_le hai with hai_eq | hia
                    · rw [hai_eq]
                    · exact (hf_mono hia).le
                  refine ⟨⟨fun _ ↦ by linarith, fun _ ↦ hadj_i⟩, fun hna ↦ absurd hadj_i hna⟩
              · let aPrev : Fin m := ⟨a.1 - 1, by omega⟩
                have haPrev_lt : aPrev < a := by
                  rw [Fin.lt_def]; dsimp only [aPrev]; omega
                have hfaPrev_lt : f aPrev + 1 < f a + 1 := by linarith [hf_mono haPrev_lt]
                let L : ℝ := max (f last) (f aPrev + 1)
                have hL_lt : L < f a + 1 := max_lt hlast_lt_fa hfaPrev_lt
                let y := (L + (f a + 1)) / 2
                have hy_gt_L : L < y := by dsimp only [y]; linarith
                have hy_lt_R : y < f a + 1 := by dsimp only [y]; linarith
                refine ⟨y, ?_, ?_⟩
                · intro i
                  have hile : f i ≤ f last := by
                    rcases eq_or_lt_of_le (hi_le_last i) with hil_eq | hil
                    · rw [hil_eq]
                    · exact (hf_mono hil).le
                  linarith [le_max_left (f last) (f aPrev + 1)]
                · intro i
                  by_cases hai : a ≤ i
                  · have hadj_i : (openIntervalGraph l₀ r₀).Adj (em i) vm := by
                      rcases eq_or_lt_of_le hai with hai_eq | hia
                      · rw [← hai_eq]; exact ha_adj
                      · have hai' : (⟨a.1, by omega⟩ : Fin n) < ⟨i.1, by omega⟩ :=
                          Fin.lt_def.mpr (Fin.lt_def.mp hia)
                        have him' : (⟨i.1, by omega⟩ : Fin n) < ⟨m, hm⟩ :=
                          Fin.lt_def.mpr i.2
                        exact (hadj_contig hai' him' ha_adj).2
                    have hfa_le : f a ≤ f i := by
                      rcases eq_or_lt_of_le hai with hai_eq | hia
                      · rw [hai_eq]
                      · exact (hf_mono hia).le
                    refine ⟨⟨fun _ ↦ by linarith, fun _ ↦ hadj_i⟩, fun hna ↦ absurd hadj_i hna⟩
                  · have hia : i < a := lt_of_not_ge hai
                    have hna_i : ¬ (openIntervalGraph l₀ r₀).Adj (em i) vm :=
                      fun hadj ↦ hai (ha_min i hadj)
                    have hfi_le : f i ≤ f aPrev := by
                      have hi_lt : i.1 < a.1 := Fin.lt_def.mp hia
                      have hiaP : i ≤ aPrev := by
                        rw [Fin.le_def]; dsimp only [aPrev]; omega
                      rcases eq_or_lt_of_le hiaP with hip_eq | hip
                      · rw [hip_eq]
                      · exact (hf_mono hip).le
                    have hgt1 : 1 < y - f i := by
                      linarith [le_max_right (f last) (f aPrev + 1)]
                    exact ⟨⟨fun h ↦ absurd h hna_i, fun h ↦ by linarith⟩, fun _ ↦ hgt1⟩
            · refine ⟨f last + 2, ?_, ?_⟩
              · intro i
                have hile : f i ≤ f last := by
                  rcases eq_or_lt_of_le (hi_le_last i) with hil_eq | hil
                  · rw [hil_eq]
                  · exact (hf_mono hil).le
                linarith
              · intro i
                have hna : ¬ (openIntervalGraph l₀ r₀).Adj (em i) vm := fun hadj ↦
                  hSne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩⟩
                have hile : f i ≤ f last := by
                  rcases eq_or_lt_of_le (hi_le_last i) with hil_eq | hil
                  · rw [hil_eq]
                  · exact (hf_mono hil).le
                exact ⟨⟨fun h ↦ absurd h hna, fun h ↦ by linarith⟩, fun _ ↦ by linarith⟩
        obtain ⟨y, hy_gt, hy_adj⟩ := hstep
        let f' : Fin (m + 1) → ℝ := fun i ↦ if hi : i.1 < m then f ⟨i.1, hi⟩ else y
        refine ⟨f', ?_, ?_⟩
        · intro a b hab
          have hab' : a.1 < b.1 := Fin.lt_def.mp hab
          by_cases hb : b.1 < m
          · have ha : a.1 < m := Nat.lt_trans hab' hb
            have hab_m : (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ := Fin.lt_def.mpr hab'
            simpa only [f', ha, hb, ↓reduceDIte] using hf_mono hab_m
          · have ha : a.1 < m := by omega
            simpa only [f', ha, hb, ↓reduceDIte] using hy_gt ⟨a.1, ha⟩
        · intro a b hab
          have hab' : a.1 < b.1 := Fin.lt_def.mp hab
          by_cases hb : b.1 < m
          · have ha : a.1 < m := Nat.lt_trans hab' hb
            have hab_m : (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ := Fin.lt_def.mpr hab'
            simpa only [f', ha, hb, ↓reduceDIte] using hf_adj hab_m
          · have ha : a.1 < m := by omega
            have hbm : b.1 = m := by omega
            have hem : e ⟨b.1, by omega⟩ = vm := congrArg e (Fin.ext hbm)
            simpa only [f', ha, hb, ↓reduceDIte, hem] using hy_adj ⟨a.1, ha⟩
    obtain ⟨f, hf_mono, hf_adj⟩ := hn_ind n le_rfl
    refine ⟨fun v ↦ f (e.symm v), ?_⟩
    ext u v
    rw [unitIntervalGraph_adj_iff_le]
    by_cases huv : u = v
    · subst huv; simp
    · have hne_idx : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
      refine and_congr_right fun _ ↦ ?_
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have hspec := hf_adj hlt
        have hu_eq : e ⟨(e.symm u).1, (e.symm u).2⟩ = u := e.apply_symm_apply u
        have hv_eq : e ⟨(e.symm v).1, (e.symm v).2⟩ = v := e.apply_symm_apply v
        rw [hu_eq, hv_eq] at hspec
        have hmono : f (e.symm u) < f (e.symm v) := hf_mono hlt
        constructor
        · intro hadj
          have hadj_g : (openIntervalGraph l₀ r₀).Adj u v := ⟨huv, hadj⟩
          have h1 := hspec.1.mp hadj_g
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨_, h2⟩
          have hadj : (openIntervalGraph l₀ r₀).Adj u v :=
            hspec.1.mpr (by_contra fun hnot ↦ by linarith [hspec.2 fun hna ↦ hnot (hspec.1.mp hna)])
          exact hadj.2
      · have hspec := hf_adj hgt
        have hu_eq : e ⟨(e.symm u).1, (e.symm u).2⟩ = u := e.apply_symm_apply u
        have hv_eq : e ⟨(e.symm v).1, (e.symm v).2⟩ = v := e.apply_symm_apply v
        rw [hv_eq, hu_eq] at hspec
        have hmono : f (e.symm v) < f (e.symm u) := hf_mono hgt
        constructor
        · intro hadj
          have hadj_uv : (openIntervalGraph l₀ r₀).Adj u v := ⟨huv, hadj⟩
          have h1 := hspec.1.mp hadj_uv.symm
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, _⟩
          have hadj_vu : (openIntervalGraph l₀ r₀).Adj v u :=
            hspec.1.mpr (by_contra fun hnot ↦ by linarith [hspec.2 fun hna ↦ hnot (hspec.1.mp hna)])
          exact hadj_vu.symm.2

/-- On any finite vertex type, `G` is a proper open-interval graph if and only if `G` is a
unit-interval graph (`IsUnitIntervalGraph`). -/
theorem isProperIntervalGraph_iff_isUnitIntervalGraph [Finite V] {G : SimpleGraph V} :
    IsProperIntervalGraph G ↔ IsUnitIntervalGraph G :=
  ⟨IsProperIntervalGraph.isUnitIntervalGraph, IsUnitIntervalGraph.isProperIntervalGraph⟩

/-- Every finite proper interval graph is $K_{1,3}$-free, i.e., has claw number at most `2`. -/
theorem IsProperIntervalGraph.clawNumber_le_two [Finite V] {G : SimpleGraph V}
    (hG : IsProperIntervalGraph G) : clawNumber G ≤ 2 := by
  classical
  obtain ⟨l, r, hlr, hprop, rfl⟩ := hG
  rw [clawNumber_le_iff_not_hasInducedStar]
  rintro ⟨c, s, hsub, hind, hcard⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hs_eq⟩ := Finset.card_eq_three.mp hcard
  rw [hs_eq] at hsub hind
  have hadj_c (u : V) (hu : u ∈ ({x, y, z} : Finset V)) : l c < r u ∧ l u < r c := by
    have ha := (openIntervalGraph_adj_iff_lt hlr).mp (hsub (Finset.mem_coe.mpr hu))
    exact ha.2
  have hsep_pair {u w : V} (hu : u ∈ ({x, y, z} : Finset V)) (hw : w ∈ ({x, y, z} : Finset V))
      (hne : u ≠ w) : r u ≤ l w ∨ r w ≤ l u := by
    have hnadj : ¬ (openIntervalGraph l r).Adj u w :=
      hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hw) hne
    rw [openIntervalGraph_adj_iff_lt hlr] at hnadj
    by_contra hboth
    push Not at hboth
    exact hnadj ⟨hne, hboth.2, hboth.1⟩
  have hmid {a b d : V} (hab : r a ≤ l b) (hbd : r b ≤ l d)
      (ha : l c < r a) (hd : l d < r c) : False :=
    hprop c b ⟨lt_of_lt_of_le ha hab, lt_of_le_of_lt hbd hd⟩
  have hx := hadj_c x (by simp)
  have hy := hadj_c y (by simp)
  have hz := hadj_c z (by simp)
  rcases hsep_pair (by simp) (by simp) hxy with hxy' | hyx' <;>
  rcases hsep_pair (by simp) (by simp) hxz with hxz' | hzx' <;>
  rcases hsep_pair (by simp) (by simp) hyz with hyz' | hzy'
  · exact hmid hxy' hyz' hx.1 hz.2
  · exact hmid hxz' hzy' hx.1 hy.2
  · have := hlr x; have := hlr y; have := hlr z; linarith
  · exact hmid hzx' hxy' hz.1 hy.2
  · exact hmid hyx' hxz' hy.1 hz.2
  · have := hlr x; have := hlr y; have := hlr z; linarith
  · exact hmid hyz' hzx' hy.1 hx.2
  · exact hmid hzy' hyx' hz.1 hx.2

end ProperIntervalGraphs

section Sweepline

private lemma exists_sweepline_finset {V : Type*} {l r : V → ℤ}
    (hlr : ∀ x, l x < r x) :
    ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∃ (j : ℕ) (T : Fin j → V) (I' : Fin j → Set V),
        (∀ i, T i ∈ I' i) ∧
        Pairwise (Function.onFun Disjoint I') ∧
        (⋃ i, I' i) = (U : Set V) ∧
        (∀ i u, u ∈ I' i → l u < r (T i) ∧ r (T i) ≤ r u) ∧
        (∀ i₁ i₂, i₁ < i₂ → ∀ u ∈ I' i₂, r (T i₁) ≤ l u) := by
  classical
  intro n
  refine Nat.strongRecOn n fun n ih U hcard ↦ ?_
  by_cases hU : U.Nonempty
  · obtain ⟨t₀, ht₀U, ht₀_min⟩ := U.exists_min_image r hU
    let U₀ : Finset V := U.filter fun u ↦ l u < r t₀
    let U' : Finset V := U.filter fun u ↦ r t₀ ≤ l u
    have ht₀_mem : t₀ ∈ U₀ := Finset.mem_filter.mpr ⟨ht₀U, hlr t₀⟩
    have ht₀_not : t₀ ∉ U' := by
      rw [Finset.mem_filter]
      intro h
      exact not_lt_of_ge h.2 (hlr t₀)
    have hU'_ssub : U' ⊂ U :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ U, fun heq ↦ ht₀_not (heq ▸ ht₀U)⟩
    have hU'_lt : U'.card < n := hcard ▸ Finset.card_lt_card hU'_ssub
    obtain ⟨j', T', J', hT', hdisj', hunion', hJ', hsep'⟩ := ih U'.card hU'_lt U' rfl
    let T : Fin (j' + 1) → V := Fin.cases t₀ T'
    let I' : Fin (j' + 1) → Set V := Fin.cases (U₀ : Set V) J'
    have hJ'_sub (k : Fin j') : J' k ⊆ (U' : Set V) := by
      intro u hu
      rw [← hunion']
      exact Set.mem_iUnion_of_mem k hu
    refine ⟨j' + 1, T, I', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k ↦ hT' k) i
      exact Finset.mem_coe.mpr ht₀_mem
    · intro i₁ i₂ hne
      refine Fin.cases (fun i₂ hne ↦ Fin.cases (fun h ↦ absurd rfl h) (fun k _ ↦ ?_) i₂ hne)
        (fun k₁ i₂ hne ↦ Fin.cases (fun _ ↦ ?_) (fun k₂ hne' ↦ ?_) i₂ hne) i₁ i₂ hne
      · rw [Function.onFun, Set.disjoint_left]
        intro u hu₀ huk
        have hlt : l u < r t₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₀)).2
        have hge : r t₀ ≤ l u := (Finset.mem_filter.mp (Finset.mem_coe.mp (hJ'_sub k huk))).2
        omega
      · rw [Function.onFun, Set.disjoint_left]
        intro u huk₁ hu₀
        have hlt : l u < r t₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₀)).2
        have hge : r t₀ ≤ l u := (Finset.mem_filter.mp (Finset.mem_coe.mp (hJ'_sub k₁ huk₁))).2
        omega
      · exact hdisj' (fun h ↦ hne' (congrArg Fin.succ h))
    · ext u
      dsimp only [I']
      simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ]
      have hunion_u := Set.ext_iff.mp hunion' u
      simp only [Set.mem_iUnion] at hunion_u
      rw [hunion_u, Finset.mem_coe, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_coe]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦
        (lt_or_ge (l u) (r t₀)).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
    · intro i u hu
      refine Fin.cases (fun hu₀ ↦ ?_) (fun k huk ↦ hJ' k u huk) i hu
      obtain ⟨huU, hlt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu₀)
      exact ⟨hlt, ht₀_min u huU⟩
    · intro i₁ i₂ hlt u hu
      cases i₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero => exact (lt_irrefl 0 hlt).elim
        | succ k => exact (Finset.mem_filter.mp (Finset.mem_coe.mp (hJ'_sub k hu))).2
      | succ k₁ =>
        cases i₂ using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hlt).elim
        | succ k₂ => exact hsep' k₁ k₂ (Fin.succ_lt_succ_iff.mp hlt) u hu
  · have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    simp [hemp]

/-- **Greedy sweepline decomposition** of a finite integer-endpoint open-interval graph
`intIntervalGraph l r` (`∀ x, l x < r x`): simultaneously produces a maximum independent set
`T : Fin j → V`, a partition of `V` into `j` cliques `I' : Fin j → Set V`, and the full unit-tip
barrier cliques `I i = {u | l u < r (T i) ∧ r (T i) ≤ r u}`, proving
`j = α(intIntervalGraph l r)` and `(j : ℕ∞) = ϑ(intIntervalGraph l r)`. -/
theorem exists_sweepline_decomposition {V : Type*} [Finite V] {l r : V → ℤ}
    (hlr : ∀ x, l x < r x) :
    ∃ (j : ℕ) (T : Fin j → V) (I' I : Fin j → Set V),
      (∀ i, T i ∈ I' i) ∧
      (∀ i, I' i ⊆ I i) ∧
      (∀ i, (intIntervalGraph l r).IsClique (I i)) ∧
      Pairwise (Function.onFun Disjoint I') ∧
      (⋃ i, I' i) = Set.univ ∧
      (∀ i u, u ∈ I' i → l u < r (T i) ∧ r (T i) ≤ r u) ∧
      (∀ i₁ i₂, i₁ < i₂ → ∀ u ∈ I' i₂, r (T i₁) ≤ l u) ∧
      (∀ i u, u ∈ I i ↔ l u < r (T i) ∧ r (T i) ≤ r u) ∧
      j = (intIntervalGraph l r).indepNum ∧
      (j : ℕ∞) = cliqueCoverNumber (intIntervalGraph l r) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨j, T, I', hT, hdisj, hunion, hI', hsep⟩ :=
    exists_sweepline_finset hlr (Fintype.card V) Finset.univ rfl
  have huniv : (⋃ i, I' i) = Set.univ := by simpa using hunion
  let I : Fin j → Set V := fun i ↦ {u | l u < r (T i) ∧ r (T i) ≤ r u}
  have hI'sub (i : Fin j) : I' i ⊆ I i := fun u hu ↦ hI' i u hu
  have hclI (i : Fin j) : (intIntervalGraph l r).IsClique (I i) := by
    intro u hu v hv hne
    rw [intIntervalGraph_adj]
    exact ⟨hne, hlr u, hlr v, lt_of_lt_of_le hu.1 hv.2, lt_of_lt_of_le hv.1 hu.2⟩
  have hT_inj : Function.Injective T := fun i₁ i₂ heq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj hne) (hT i₁) (heq ▸ hT i₂)
  let S : Finset V := Finset.univ.image T
  have hS_ind : (intIntervalGraph l r).IsIndepSet (S : Set V) := by
    intro u hu v hv hne hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨i₂, _, rfl⟩
    rw [intIntervalGraph_adj] at hadj
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := hsep i₁ i₂ hlt (T i₂) (hT i₂); omega
    · exact hne rfl
    · have := hsep i₂ i₁ hgt (T i₁) (hT i₁); omega
  have hj_le_ind : j ≤ (intIntervalGraph l r).indepNum := by
    have hcard : S.card = j := by rw [Finset.card_image_of_injective _ hT_inj, Finset.card_fin]
    exact hcard ▸ hS_ind.card_le_indepNum
  have hcov : IsCliqueCoverable (intIntervalGraph l r) j := by
    rw [isCliqueCoverable_iff]
    have hex (u : V) : ∃ i : Fin j, u ∈ I' i := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ u)
    refine ⟨Coloring.mk (fun u ↦ Classical.choose (hex u)) fun {u v} hcompl heq ↦ ?_⟩
    rw [compl_adj] at hcompl
    have hu_mem : u ∈ I' (Classical.choose (hex u)) := Classical.choose_spec (hex u)
    have hv_mem : v ∈ I' (Classical.choose (hex u)) := heq ▸ Classical.choose_spec (hex v)
    exact hcompl.2 (hclI _ (hI'sub _ hu_mem) (hI'sub _ hv_mem) hcompl.1)
  have hθ_le : cliqueCoverNumber (intIntervalGraph l r) ≤ (j : ℕ∞) :=
    cliqueCoverNumber_le_iff_isCliqueCoverable.mpr hcov
  have hind_le_θ : ((intIntervalGraph l r).indepNum : ℕ∞) ≤
      cliqueCoverNumber (intIntervalGraph l r) :=
    indepNum_le_cliqueCoverNumber (intIntervalGraph l r)
  have hj_ind : j = (intIntervalGraph l r).indepNum :=
    le_antisymm hj_le_ind hcov.indepNum_le
  have hj_cov : (j : ℕ∞) = cliqueCoverNumber (intIntervalGraph l r) :=
    le_antisymm (hj_ind ▸ hind_le_θ) hθ_le
  exact ⟨j, T, I', I, hT, hI'sub, hclI, hdisj, huniv, hI', hsep, fun _ _ ↦ Iff.rfl, hj_ind, hj_cov⟩

/-- Every finite interval graph `G` satisfies `(G.indepNum : ℕ∞) = cliqueCoverNumber G`
($\alpha(G) = \vartheta(G)$). -/
theorem IsIntervalGraph.indepNum_eq_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) : (G.indepNum : ℕ∞) = cliqueCoverNumber G := by
  obtain ⟨l, r, hlr, rfl⟩ := hG.exists_int_representation
  obtain ⟨j, _, _, _, _, _, _, _, _, _, _, _, hj_ind, hj_cov⟩ :=
    exists_sweepline_decomposition hlr
  exact hj_ind ▸ hj_cov

/-- **Sweepline barrier lemma**: if `u ∈ I' a` and `v ∈ I' b` are adjacent in
`intIntervalGraph l r` with `a ≤ i` and `i < b`, then `u` belongs to the full barrier clique
`I i = {w | l w < r (T i) ∧ r (T i) ≤ r w}`. -/
theorem sweepline_barrier {V : Type*} {j : ℕ} {l r : V → ℤ}
    {T : Fin j → V} {I' I : Fin j → Set V} {a b i : Fin j} {u v : V}
    (hT : ∀ k, T k ∈ I' k)
    (hI' : ∀ k w, w ∈ I' k → l w < r (T k) ∧ r (T k) ≤ r w)
    (hsep : ∀ i₁ i₂, i₁ < i₂ → ∀ w ∈ I' i₂, r (T i₁) ≤ l w)
    (hI : ∀ k w, w ∈ I k ↔ l w < r (T k) ∧ r (T k) ≤ r w)
    (hu : u ∈ I' a) (hv : v ∈ I' b) (hai : a ≤ i) (hib : i < b)
    (huv : (intIntervalGraph l r).Adj u v) : u ∈ I i := by
  rw [hI]
  have hu_in := hI' a u hu
  have hTi_in := hI' i (T i) (hT i)
  have hsep_ib := hsep i b hib v hv
  rw [intIntervalGraph_adj] at huv
  refine ⟨?_, by omega⟩
  rcases eq_or_lt_of_le hai with rfl | hlt
  · exact hu_in.1
  · have hsep_ai := hsep a i hlt (T i) (hT i)
    omega

/-- Removing the union `⋃ i ∈ B, I i` of any barrier index set `B` disconnects vertices across
every `m ∈ B`: if `u ∈ I' a` and `v ∈ I' b` both lie outside `⋃ i ∈ B, I i` and `m ∈ B` separates
`a` and `b` (`a ≤ m < b` or `b ≤ m < a`), then `u` and `v` are non-adjacent in
`intIntervalGraph l r`. -/
theorem not_adj_of_notMem_biUnion_sweepline {V : Type*} {j : ℕ} {l r : V → ℤ}
    {T : Fin j → V} {I' I : Fin j → Set V} {B : Set (Fin j)} {a b m : Fin j} {u v : V}
    (hT : ∀ k, T k ∈ I' k)
    (hI' : ∀ k w, w ∈ I' k → l w < r (T k) ∧ r (T k) ≤ r w)
    (hsep : ∀ i₁ i₂, i₁ < i₂ → ∀ w ∈ I' i₂, r (T i₁) ≤ l w)
    (hI : ∀ k w, w ∈ I k ↔ l w < r (T k) ∧ r (T k) ≤ r w)
    (hu : u ∈ I' a) (hv : v ∈ I' b) (hm : m ∈ B)
    (huB : u ∉ ⋃ i ∈ B, I i) (hvB : v ∉ ⋃ i ∈ B, I i)
    (hsep_ab : a ≤ m ∧ m < b ∨ b ≤ m ∧ m < a) :
    ¬ (intIntervalGraph l r).Adj u v := by
  intro hadj
  rcases hsep_ab with ⟨ham, hmb⟩ | ⟨hbm, hma⟩
  · exact huB (Set.mem_biUnion hm (sweepline_barrier hT hI' hsep hI hu hv ham hmb hadj))
  · exact hvB (Set.mem_biUnion hm (sweepline_barrier hT hI' hsep hI hv hu hbm hma hadj.symm))

end Sweepline

end PaperLib.Combinatorics.IntervalGraph
