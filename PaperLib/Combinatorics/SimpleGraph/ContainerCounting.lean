module

public import PaperLib.Combinatorics.SimpleGraph.Container
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dense-Subgraph Container Counting for Independent Sets

Reusable combinatorics formalizing the Kleitman–Winston / Kohayakawa–Lee–Rödl–Samotij (KLRS)
online peeling container procedure (`SimpleGraph.peelContainer`) and upper bound on the number of
fixed-size independent sets in locally dense finite simple graphs `G : SimpleGraph V`.

Whenever `r ≤ t`, `0 ≤ α ≤ 1`, `exp (-α * r) * |V| ≤ R`, and every vertex subset `X ⊆ V` of
cardinality `R ≤ |X|` spans at least `α * |X| ^ 2 / 2` edges (equivalently, has induced degree sum
at least `α * |X| ^ 2`), the number of `t`-element independent sets of `G` is at most
`(|V|).choose r * R.choose (t - r)`.

## Main declarations

- **Induced degree-sum handshaking identity and maximum-degree selector**:
  `SimpleGraph.sum_inducedDeg_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.sum_inducedDeg_eq_two_mul_ncard_edgeSet`,
  `SimpleGraph.inducedMaxDegVertex`, `SimpleGraph.inducedMaxDegVertex_mem`,
  `SimpleGraph.inducedDeg_le_inducedMaxDegVertex`,
  `SimpleGraph.sum_inducedDeg_le_card_mul_inducedMaxDegVertex`.
- **Online peeling container procedure and invariants**:
  `SimpleGraph.peelContainerFrom`, `SimpleGraph.peelContainer`, `SimpleGraph.peelContainer_def`,
  `SimpleGraph.peelContainer_fst_subset`,
  `SimpleGraph.card_peelContainer_fst_le`, `SimpleGraph.disjoint_peelContainer`,
  `SimpleGraph.card_peelContainer_snd_le_or_card_fst_eq`,
  `SimpleGraph.card_peelContainer_snd_le_mul_pow`,
  `SimpleGraph.card_peelContainer_snd_le_of_exp_le`,
  `SimpleGraph.sdiff_subset_peelContainer_snd_of_isIndepSet`,
  `SimpleGraph.peelContainer_eq_of_subset_union`.
- **KLRS / Kleitman–Winston independent-set counting bounds**:
  `SimpleGraph.card_filter_isIndepSet_le_choose_mul_choose_of_deg`,
  `SimpleGraph.card_filter_isIndepSet_le_choose_mul_choose`,
  `SimpleGraph.card_indepSetFinset_le_choose_mul_choose`,
  `SimpleGraph.ncard_isIndepSet_eq_le_choose_mul_choose_of_deg`,
  `SimpleGraph.ncard_isIndepSet_eq_le_choose_mul_choose`.
- **Nontrivial positive and sharpness witnesses**:
  `SimpleGraph.containerCounting_witness_pentagon`,
  `SimpleGraph.containerCounting_sharpness_empty_graph`,
  `SimpleGraph.containerCounting_sharpness_threshold_violation`,
  `SimpleGraph.containerCounting_sharpness_density_violation`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Induced Degree Sums and Handshaking on Vertex Subsets -/

section InducedDegSum

variable {V : Type*}

/-- Handshaking identity on an induced subgraph `G[X]`: the sum of `G.inducedDeg X v` over `v ∈ X`
equals twice the number of edges of `G.induce (X : Set V)`. -/
theorem sum_inducedDeg_eq_two_mul_card_edgeFinset (G : SimpleGraph V)
    (X : Finset V) [Fintype (G.induce (X : Set V)).edgeSet] :
    ∑ v ∈ X, G.inducedDeg X v = 2 * (G.induce (X : Set V)).edgeFinset.card := by
  classical
  have hsum :
      ∑ v ∈ X, G.inducedDeg X v =
        ∑ x : (X : Set V), (G.induce (X : Set V)).degree x := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact G.inducedDeg_eq_degree_induce X x.2
  rw [hsum, sum_degrees_eq_twice_card_edges]
  congr 1
  exact Finset.card_bij (fun e _ ↦ e) (fun e he ↦ by simpa using he)
    (fun _ _ _ _ h ↦ h) (fun e he ↦ ⟨e, by simpa using he, rfl⟩)

/-- `Set.ncard` form of the induced handshaking identity, requiring no decidability or `Fintype`
instances on the induced edge set. -/
theorem sum_inducedDeg_eq_two_mul_ncard_edgeSet (G : SimpleGraph V) (X : Finset V) :
    ∑ v ∈ X, G.inducedDeg X v = 2 * (G.induce (X : Set V)).edgeSet.ncard := by
  classical
  rw [sum_inducedDeg_eq_two_mul_card_edgeFinset, ← (G.induce (X : Set V)).coe_edgeFinset,
    Set.ncard_coe_finset]

/-- The vertex in a nonempty finite subset `X` maximizing `G.inducedDeg X`, tie-broken uniquely by
taking the largest vertex with respect to a fixed global well-order on `V`. -/
noncomputable def inducedMaxDegVertex (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) : V :=
  let _ : DecidableEq V := Classical.decEq V
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (X.image (G.inducedDeg X)).max' (hX.image (G.inducedDeg X))
  let Xmax : Finset V := X.filter (fun v ↦ G.inducedDeg X v = M)
  have hmax : Xmax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((X.image (G.inducedDeg X)).max'_mem (hX.image (G.inducedDeg X)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  @Finset.max' V inst Xmax hmax

/-- `G.inducedMaxDegVertex X hX` belongs to `X`. -/
lemma inducedMaxDegVertex_mem (G : SimpleGraph V) (X : Finset V) (hX : X.Nonempty) :
    G.inducedMaxDegVertex X hX ∈ X := by
  dsimp only [inducedMaxDegVertex]
  let _ : DecidableEq V := Classical.decEq V
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (X.image (G.inducedDeg X)).max' (hX.image (G.inducedDeg X))
  let Xmax : Finset V := X.filter (fun v ↦ G.inducedDeg X v = M)
  have hmax : Xmax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((X.image (G.inducedDeg X)).max'_mem (hX.image (G.inducedDeg X)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  exact (Finset.mem_filter.mp (@Finset.max'_mem V inst Xmax hmax)).1

/-- On a singleton `{v}`, `inducedMaxDegVertex` evaluates to `v`. -/
@[simp, grind =]
lemma inducedMaxDegVertex_singleton (G : SimpleGraph V) (v : V) :
    G.inducedMaxDegVertex {v} (Finset.singleton_nonempty v) = v :=
  Finset.mem_singleton.mp (G.inducedMaxDegVertex_mem {v} (Finset.singleton_nonempty v))

/-- Every vertex `w ∈ X` has induced degree at most `G.inducedDeg X (G.inducedMaxDegVertex X hX)`.
-/
lemma inducedDeg_le_inducedMaxDegVertex (G : SimpleGraph V) (X : Finset V) (hX : X.Nonempty)
    {w : V} (hw : w ∈ X) :
    G.inducedDeg X w ≤ G.inducedDeg X (G.inducedMaxDegVertex X hX) := by
  dsimp only [inducedMaxDegVertex]
  let _ : DecidableEq V := Classical.decEq V
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (X.image (G.inducedDeg X)).max' (hX.image (G.inducedDeg X))
  let Xmax : Finset V := X.filter (fun v ↦ G.inducedDeg X v = M)
  have hmax : Xmax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((X.image (G.inducedDeg X)).max'_mem (hX.image (G.inducedDeg X)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  have hmem := Finset.mem_filter.mp (@Finset.max'_mem V inst Xmax hmax)
  rw [hmem.2]
  exact Finset.le_max' (X.image (G.inducedDeg X)) _ (Finset.mem_image_of_mem _ hw)

/-- Upper bound on the induced degree sum via `inducedMaxDegVertex`. -/
lemma sum_inducedDeg_le_card_mul_inducedMaxDegVertex (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) :
    ∑ v ∈ X, G.inducedDeg X v ≤ X.card * G.inducedDeg X (G.inducedMaxDegVertex X hX) := by
  calc ∑ v ∈ X, G.inducedDeg X v
      ≤ ∑ _v ∈ X, G.inducedDeg X (G.inducedMaxDegVertex X hX) :=
        Finset.sum_le_sum fun v hv ↦ inducedDeg_le_inducedMaxDegVertex G X hX hv
    _ = X.card * G.inducedDeg X (G.inducedMaxDegVertex X hX) := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma card_erase_filter_not_adj_add [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    {u : V} (hu : u ∈ X) [DecidablePred (G.Adj u)] :
    ((X.erase u).filter (fun w ↦ ¬ G.Adj u w)).card + 1 + G.inducedDeg X u = X.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := X.erase u) (p := G.Adj u)
  have hpos : ((X.erase u).filter (G.Adj u)).card = G.inducedDeg X u := by
    rw [inducedDeg_def, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨fun hwu ↦ G.loopless.irrefl u (hwu ▸ h.2), h.1⟩, h.2⟩⟩
  have herase : (X.erase u).card + 1 = X.card := Finset.card_erase_add_one hu
  omega

end InducedDegSum

/-! ### 2. Online Peeling Container Procedure and Structural Invariants -/

section PeelContainer

/-- Auxiliary state-parametrized online peeling container recursion on `G : SimpleGraph V`,
starting from an accumulated core `F` and active container `X`. -/
noncomputable def peelContainerFrom {V : Type*} (G : SimpleGraph V) (R r : ℕ) (S : Finset V)
    (F X : Finset V) : Finset V × Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  if h : R < X.card ∧ F.card < r then
    let u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
    if u ∈ S then
      peelContainerFrom G R r S (insert u F) ((X.erase u).filter (fun w ↦ ¬ G.Adj u w))
    else
      peelContainerFrom G R r S F (X.erase u)
  else
    (F, X)
termination_by X.card
decreasing_by
  · have hu : G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1)) ∈ X :=
      G.inducedMaxDegVertex_mem X _
    exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem hu)
  · exact Finset.card_erase_lt_of_mem (G.inducedMaxDegVertex_mem X _)

private lemma peelLoop_stop {V : Type*} (G : SimpleGraph V) (R r : ℕ) (S F X : Finset V)
    (h : ¬ (R < X.card ∧ F.card < r)) :
    peelContainerFrom G R r S F X = (F, X) := by
  rw [peelContainerFrom]
  exact dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- On an empty active set `X = ∅`, `peelContainerFrom` halts immediately at `(F, ∅)`. -/
@[simp, grind =]
lemma peelContainerFrom_empty {V : Type*} (G : SimpleGraph V) (R r : ℕ) (S F : Finset V) :
    G.peelContainerFrom R r S F ∅ = (F, ∅) :=
  peelLoop_stop G R r S F ∅ (by simp)

/-- With zero fingerprint budget `r = 0`, `peelContainerFrom` halts immediately at `(F, X)`. -/
@[simp, grind =]
lemma peelContainerFrom_zero_budget {V : Type*} (G : SimpleGraph V) (R : ℕ) (S F X : Finset V) :
    G.peelContainerFrom R 0 S F X = (F, X) :=
  peelLoop_stop G R 0 S F X (by simp)

/-- Whenever `X.card ≤ R`, `peelContainerFrom` halts immediately at `(F, X)`. -/
@[simp, grind =]
lemma peelContainerFrom_of_card_le {V : Type*} (G : SimpleGraph V) {R : ℕ} (r : ℕ)
    (S F : Finset V) {X : Finset V} (hX : X.card ≤ R) :
    G.peelContainerFrom R r S F X = (F, X) :=
  peelLoop_stop G R r S F X fun h ↦ absurd h.1 (not_lt_of_ge hX)

private lemma peelLoop_step_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R r : ℕ) (S F X : Finset V) (h : R < X.card ∧ F.card < r)
    (hu : G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1)) ∈ S) :
    let u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
    peelContainerFrom G R r S F X =
      peelContainerFrom G R r S (insert u F) ((X.erase u).filter (fun w ↦ ¬ G.Adj u w)) := by
  dsimp only
  set u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
  rw [peelContainerFrom]
  rw [dite_eq_left h]
  have hu' : @Membership.mem V (Finset V) _ S u := hu
  rw [ite_eq_left hu']
  congr 1
  · ext w; simp [u]
  · ext w; simp [u]

private lemma peelLoop_step_notMem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R r : ℕ) (S F X : Finset V) (h : R < X.card ∧ F.card < r)
    (hu : G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1)) ∉ S) :
    peelContainerFrom G R r S F X =
      peelContainerFrom G R r S F
        (X.erase (G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1)))) := by
  set u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
  rw [peelContainerFrom]
  rw [dite_eq_left h]
  have hu' : ¬ @Membership.mem V (Finset V) _ S u := hu
  rw [ite_eq_right hu']
  congr 1
  ext w; simp [u]

/-- Deterministic online peeling container procedure on a finite simple graph `G : SimpleGraph V`
with container size threshold `R`, fingerprint budget `r`, and target vertex subset `S`.
Starting from `(∅, Finset.univ)`, while `R < X.card` and `F.card < r`, the vertex `u ∈ X` of
maximum induced degree `G.inducedDeg X u` (tie-broken by a fixed global well-order on `V`) is
inspected: if `u ∈ S`, `u` is inserted into `F` and `u` together with its `G`-neighbors are removed
from `X`; otherwise `u` alone is removed from `X`. -/
noncomputable def peelContainer {V : Type*} [Fintype V] (G : SimpleGraph V) (R r : ℕ)
    (S : Finset V) : Finset V × Finset V :=
  peelContainerFrom G R r S ∅ Finset.univ

lemma peelContainer_def {V : Type*} [Fintype V] (G : SimpleGraph V) (R r : ℕ) (S : Finset V) :
    G.peelContainer R r S = G.peelContainerFrom R r S ∅ Finset.univ :=
  rfl

/-- With zero fingerprint budget `r = 0`, `peelContainer` returns `(∅, Finset.univ)`. -/
@[simp, grind =]
lemma peelContainer_zero_right {V : Type*} [Fintype V] (G : SimpleGraph V) (R : ℕ) (S : Finset V) :
    G.peelContainer R 0 S = (∅, Finset.univ) :=
  peelContainerFrom_zero_budget G R S ∅ Finset.univ

/-- Whenever `Fintype.card V ≤ R`, `peelContainer` halts immediately at `(∅, Finset.univ)`. -/
@[simp, grind =]
lemma peelContainer_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {R : ℕ}
    (hR : Fintype.card V ≤ R) (r : ℕ) (S : Finset V) :
    G.peelContainer R r S = (∅, Finset.univ) :=
  peelContainerFrom_of_card_le G r S ∅ (by simpa using hR)

private lemma peelLoop_basic {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R r : ℕ) (S F X : Finset V) (hFS : F ⊆ S) (hFr : F.card ≤ r) (hdisj : Disjoint F X) :
    (peelContainerFrom G R r S F X).1 ⊆ S ∧
      F ⊆ (peelContainerFrom G R r S F X).1 ∧
      (peelContainerFrom G R r S F X).1 ⊆ F ∪ (S ∩ X) ∧
      (peelContainerFrom G R r S F X).1.card ≤ r ∧
      (peelContainerFrom G R r S F X).2 ⊆ X ∧
      Disjoint (peelContainerFrom G R r S F X).1 (peelContainerFrom G R r S F X).2 ∧
      ((peelContainerFrom G R r S F X).2.card ≤ R ∨
        (peelContainerFrom G R r S F X).1.card = r) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases h : R < X.card ∧ F.card < r
  · set u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
    have huX : u ∈ X := G.inducedMaxDegVertex_mem X _
    have huF : u ∉ F := Finset.disjoint_right.mp hdisj huX
    by_cases huS : u ∈ S
    · rw [peelLoop_step_mem G R r S F X h huS]
      set X' := (X.erase u).filter (fun w ↦ ¬ G.Adj u w)
      have hX'sub : X' ⊆ X := (Finset.filter_subset _ _).trans (Finset.erase_subset u X)
      have hF'S : insert u F ⊆ S := Finset.insert_subset huS hFS
      have hF'r : (insert u F).card ≤ r := by
        rw [Finset.card_insert_of_notMem huF]; omega
      have hdisj' : Disjoint (insert u F) X' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun huX' ↦ (Finset.mem_erase.mp (Finset.filter_subset _ _ huX')).1 rfl,
          hdisj.mono_right hX'sub⟩
      have ih := peelLoop_basic G R r S (insert u F) X' hF'S hF'r hdisj'
      refine ⟨ih.1, (Finset.subset_insert u F).trans ih.2.1, ?_, ih.2.2.2.1,
        ih.2.2.2.2.1.trans hX'sub, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩
      refine ih.2.2.1.trans fun w hw ↦ ?_
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_insert.mp hw1 with rfl | hwF
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huS, huX⟩)
        · exact Finset.mem_union_left _ hwF
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw2).1, hX'sub (Finset.mem_inter.mp hw2).2⟩)
    · rw [peelLoop_step_notMem G R r S F X h huS]
      have hX'sub : X.erase u ⊆ X := Finset.erase_subset u X
      have ih := peelLoop_basic G R r S F (X.erase u) hFS hFr (hdisj.mono_right hX'sub)
      refine ⟨ih.1, ih.2.1, ?_, ih.2.2.2.1, ih.2.2.2.2.1.trans hX'sub,
        ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩
      exact ih.2.2.1.trans (Finset.union_subset_union Finset.Subset.rfl
        (Finset.inter_subset_inter_left (Finset.erase_subset u X)))
  · rw [peelLoop_stop G R r S F X h]
    dsimp only
    refine ⟨hFS, Finset.Subset.rfl, Finset.subset_union_left, hFr, Finset.Subset.rfl, hdisj, ?_⟩
    omega
termination_by X.card
decreasing_by
  · exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem huX)
  · exact Finset.card_erase_lt_of_mem huX

private lemma peelLoop_shrink {V : Type*} (G : SimpleGraph V)
    (R r : ℕ) (S F X : Finset V) {α m : ℝ} (hα1 : α ≤ 1)
    (hdeg : ∀ Y : Finset V, R ≤ Y.card → α * (Y.card : ℝ) ^ 2 ≤ ∑ v ∈ Y, (G.inducedDeg Y v : ℝ))
    (hdisj : Disjoint F X) (hm : (X.card : ℝ) ≤ (1 - α) ^ F.card * m) :
    ((peelContainerFrom G R r S F X).2.card : ℝ) ≤
      (1 - α) ^ (peelContainerFrom G R r S F X).1.card * m := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases h : R < X.card ∧ F.card < r
  · set u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
    have huX : u ∈ X := G.inducedMaxDegVertex_mem X _
    have huF : u ∉ F := Finset.disjoint_right.mp hdisj huX
    by_cases huS : u ∈ S
    · rw [peelLoop_step_mem G R r S F X h huS]
      set X' := (X.erase u).filter (fun w ↦ ¬ G.Adj u w)
      have hX'sub : X' ⊆ X := (Finset.filter_subset _ _).trans (Finset.erase_subset u X)
      have hdisj' : Disjoint (insert u F) X' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun huX' ↦ (Finset.mem_erase.mp (Finset.filter_subset _ _ huX')).1 rfl,
          hdisj.mono_right hX'sub⟩
      have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h.1
      have hsum_le :
          ∑ v ∈ X, (G.inducedDeg X v : ℝ) ≤ (X.card : ℝ) * (G.inducedDeg X u : ℝ) := by
        exact_mod_cast G.sum_inducedDeg_le_card_mul_inducedMaxDegVertex X
          (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
      have hαX2 : α * (X.card : ℝ) ^ 2 ≤ (X.card : ℝ) * (G.inducedDeg X u : ℝ) :=
        (hdeg X h.1.le).trans hsum_le
      have hαX : α * (X.card : ℝ) ≤ (G.inducedDeg X u : ℝ) := by
        nlinarith
      have hcard_eq : (X'.card : ℝ) + 1 + (G.inducedDeg X u : ℝ) = (X.card : ℝ) := by
        exact_mod_cast card_erase_filter_not_adj_add G X huX
      have hX'le : (X'.card : ℝ) ≤ (1 - α) * (X.card : ℝ) := by linarith
      have h1α : 0 ≤ 1 - α := by linarith
      have hm' : (X'.card : ℝ) ≤ (1 - α) ^ (insert u F).card * m := by
        rw [Finset.card_insert_of_notMem huF, pow_succ']
        calc (X'.card : ℝ)
            ≤ (1 - α) * (X.card : ℝ) := hX'le
          _ ≤ (1 - α) * ((1 - α) ^ F.card * m) :=
              mul_le_mul_of_nonneg_left hm h1α
          _ = (1 - α) * (1 - α) ^ F.card * m := (mul_assoc _ _ _).symm
      exact peelLoop_shrink G R r S (insert u F) X' hα1 hdeg hdisj' hm'
    · rw [peelLoop_step_notMem G R r S F X h huS]
      have hX'sub : X.erase u ⊆ X := Finset.erase_subset u X
      have hm' : ((X.erase u).card : ℝ) ≤ (1 - α) ^ F.card * m := by
        have hle : ((X.erase u).card : ℝ) ≤ (X.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hX'sub
        exact hle.trans hm
      exact peelLoop_shrink G R r S F (X.erase u) hα1 hdeg (hdisj.mono_right hX'sub) hm'
  · rw [peelLoop_stop G R r S F X h]
    exact hm
termination_by X.card
decreasing_by
  · exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem huX)
  · exact Finset.card_erase_lt_of_mem huX

private lemma peelLoop_indep_sdiff_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R r : ℕ) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (F X : Finset V) (hsub : I \ F ⊆ X) :
    I \ (peelContainerFrom G R r I F X).1 ⊆ (peelContainerFrom G R r I F X).2 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases h : R < X.card ∧ F.card < r
  · set u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
    have huX : u ∈ X := G.inducedMaxDegVertex_mem X _
    by_cases huI : u ∈ I
    · rw [peelLoop_step_mem G R r I F X h huI]
      set X' := (X.erase u).filter (fun w ↦ ¬ G.Adj u w)
      have hsub' : I \ insert u F ⊆ X' := fun w hw ↦ by
        obtain ⟨hwI, hwF'⟩ := Finset.mem_sdiff.mp hw
        rw [Finset.mem_insert, not_or] at hwF'
        have hwX : w ∈ X := hsub (Finset.mem_sdiff.mpr ⟨hwI, hwF'.2⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwF'.1, hwX⟩, ?_⟩
        exact hI huI hwI (Ne.symm hwF'.1)
      exact peelLoop_indep_sdiff_subset G R r hI (insert u F) X' hsub'
    · rw [peelLoop_step_notMem G R r I F X h huI]
      have hsub' : I \ F ⊆ X.erase u := fun w hw ↦ by
        obtain ⟨hwI, _⟩ := Finset.mem_sdiff.mp hw
        exact Finset.mem_erase.mpr ⟨fun hwu ↦ huI (hwu ▸ hwI), hsub hw⟩
      exact peelLoop_indep_sdiff_subset G R r hI F (X.erase u) hsub'
  · rw [peelLoop_stop G R r I F X h]
    exact hsub
termination_by X.card
decreasing_by
  · exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem huX)
  · exact Finset.card_erase_lt_of_mem huX

private lemma peelLoop_pad_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R r : ℕ) (I P F X : Finset V) (hFI : F ⊆ I) (hFr : F.card ≤ r) (hdisj : Disjoint F X)
    (hsub1 : (peelContainerFrom G R r I F X).1 ⊆ P)
    (hsub2 : P ⊆ (peelContainerFrom G R r I F X).1 ∪ (I ∩ (peelContainerFrom G R r I F X).2)) :
    peelContainerFrom G R r P F X = peelContainerFrom G R r I F X := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases h : R < X.card ∧ F.card < r
  · set u := G.inducedMaxDegVertex X (Finset.card_pos.mp (Nat.zero_lt_of_lt h.1))
    have huX : u ∈ X := G.inducedMaxDegVertex_mem X _
    have huF : u ∉ F := Finset.disjoint_right.mp hdisj huX
    have hu_iff : u ∈ P ↔ u ∈ I := by
      constructor
      · intro huP
        rcases Finset.mem_union.mp (hsub2 huP) with huFstar | huIXstar
        · by_cases huI : u ∈ I
          · exact huI
          · rw [peelLoop_step_notMem G R r I F X h huI] at huFstar
            have hbas := peelLoop_basic G R r I F (X.erase u) hFI hFr
              (hdisj.mono_right (Finset.erase_subset u X))
            rcases Finset.mem_union.mp (hbas.2.2.1 huFstar) with huF' | huIX'
            · exact False.elim (huF huF')
            · exact (Finset.mem_inter.mp huIX').1
        · exact (Finset.mem_inter.mp huIXstar).1
      · intro huI
        apply hsub1
        rw [peelLoop_step_mem G R r I F X h huI]
        set X' := (X.erase u).filter (fun w ↦ ¬ G.Adj u w)
        have hX'sub : X' ⊆ X := (Finset.filter_subset _ _).trans (Finset.erase_subset u X)
        have hF'I : insert u F ⊆ I := Finset.insert_subset huI hFI
        have hF'r : (insert u F).card ≤ r := by
          rw [Finset.card_insert_of_notMem huF]; omega
        have hdisj' : Disjoint (insert u F) X' := by
          rw [Finset.disjoint_insert_left]
          exact ⟨fun huX' ↦ (Finset.mem_erase.mp (Finset.filter_subset _ _ huX')).1 rfl,
            hdisj.mono_right hX'sub⟩
        exact (peelLoop_basic G R r I (insert u F) X' hF'I hF'r hdisj').2.1
          (Finset.mem_insert_self u F)
    by_cases huI : u ∈ I
    · have huP : u ∈ P := hu_iff.mpr huI
      rw [peelLoop_step_mem G R r P F X h huP, peelLoop_step_mem G R r I F X h huI]
      set X' := (X.erase u).filter (fun w ↦ ¬ G.Adj u w)
      have hX'sub : X' ⊆ X := (Finset.filter_subset _ _).trans (Finset.erase_subset u X)
      have hF'I : insert u F ⊆ I := Finset.insert_subset huI hFI
      have hF'r : (insert u F).card ≤ r := by
        rw [Finset.card_insert_of_notMem huF]; omega
      have hdisj' : Disjoint (insert u F) X' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun huX' ↦ (Finset.mem_erase.mp (Finset.filter_subset _ _ huX')).1 rfl,
          hdisj.mono_right hX'sub⟩
      rw [peelLoop_step_mem G R r I F X h huI] at hsub1 hsub2
      exact peelLoop_pad_eq G R r I P (insert u F) X' hF'I hF'r hdisj' hsub1 hsub2
    · have huP : u ∉ P := fun huP ↦ huI (hu_iff.mp huP)
      rw [peelLoop_step_notMem G R r P F X h huP, peelLoop_step_notMem G R r I F X h huI]
      rw [peelLoop_step_notMem G R r I F X h huI] at hsub1 hsub2
      exact peelLoop_pad_eq G R r I P F (X.erase u) hFI hFr
        (hdisj.mono_right (Finset.erase_subset u X)) hsub1 hsub2
  · rw [peelLoop_stop G R r P F X h, peelLoop_stop G R r I F X h]
termination_by X.card
decreasing_by
  · exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem huX)
  · exact Finset.card_erase_lt_of_mem huX

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The peeling core `(G.peelContainer R r S).1` is always contained in `S`. -/
theorem peelContainer_fst_subset (R r : ℕ) (S : Finset V) :
    (G.peelContainer R r S).1 ⊆ S := by
  classical
  rw [peelContainer_def]
  exact (peelLoop_basic G R r S ∅ Finset.univ (Finset.empty_subset S) (Nat.zero_le r)
    (Finset.disjoint_empty_left _)).1

/-- The peeling core `(G.peelContainer R r S).1` has cardinality at most `r`. -/
theorem card_peelContainer_fst_le (R r : ℕ) (S : Finset V) :
    (G.peelContainer R r S).1.card ≤ r := by
  classical
  rw [peelContainer_def]
  exact (peelLoop_basic G R r S ∅ Finset.univ (Finset.empty_subset S) (Nat.zero_le r)
    (Finset.disjoint_empty_left _)).2.2.2.1

/-- The peeling core and peeling container of `S` are disjoint. -/
theorem disjoint_peelContainer (R r : ℕ) (S : Finset V) :
    Disjoint (G.peelContainer R r S).1 (G.peelContainer R r S).2 := by
  classical
  rw [peelContainer_def]
  exact (peelLoop_basic G R r S ∅ Finset.univ (Finset.empty_subset S) (Nat.zero_le r)
    (Finset.disjoint_empty_left _)).2.2.2.2.2.1

/-- Upon termination, either the peeling container has size at most `R` or the peeling core has
reached full size `r`. -/
theorem card_peelContainer_snd_le_or_card_fst_eq (R r : ℕ) (S : Finset V) :
    (G.peelContainer R r S).2.card ≤ R ∨ (G.peelContainer R r S).1.card = r := by
  classical
  rw [peelContainer_def]
  exact (peelLoop_basic G R r S ∅ Finset.univ (Finset.empty_subset S) (Nat.zero_le r)
    (Finset.disjoint_empty_left _)).2.2.2.2.2.2

/-- Exponential shrinkage of the peeling container under dense-subgraph degree sums:
`|(G.peelContainer R r S).2| ≤ (1 - α) ^ |(G.peelContainer R r S).1| * |V|`. -/
theorem card_peelContainer_snd_le_mul_pow (R r : ℕ) (S : Finset V) {α : ℝ} (hα1 : α ≤ 1)
    (hdeg : ∀ X : Finset V, R ≤ X.card → α * (X.card : ℝ) ^ 2 ≤ ∑ v ∈ X, (G.inducedDeg X v : ℝ)) :
    ((G.peelContainer R r S).2.card : ℝ) ≤
      (1 - α) ^ (G.peelContainer R r S).1.card * (Fintype.card V : ℝ) := by
  rw [peelContainer_def]
  refine peelLoop_shrink G R r S ∅ Finset.univ hα1 hdeg (Finset.disjoint_empty_left _) ?_
  simp

/-- Unconditional container-size bound `|(G.peelContainer R r S).2| ≤ R` whenever `0 ≤ α ≤ 1`,
`exp (-α * r) * |V| ≤ R`, and every `X` with `R ≤ |X|` has induced degree sum `≥ α * |X| ^ 2`. -/
theorem card_peelContainer_snd_le_of_exp_le (R r : ℕ) (S : Finset V) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond1 : Real.exp (-α * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (R : ℝ))
    (hdeg : ∀ X : Finset V, R ≤ X.card → α * (X.card : ℝ) ^ 2 ≤ ∑ v ∈ X, (G.inducedDeg X v : ℝ)) :
    (G.peelContainer R r S).2.card ≤ R := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hR_real : (Fintype.card V : ℝ) ≤ (R : ℝ) := by
      have hzero : -α * ((0 : ℕ) : ℝ) = 0 := by
        rw [Nat.cast_zero, mul_zero]
      have h1 : 1 ≤ Real.exp (-α * ((0 : ℕ) : ℝ)) := by
        rw [hzero, Real.exp_zero]
      calc (Fintype.card V : ℝ)
          = 1 * (Fintype.card V : ℝ) := (one_mul _).symm
        _ ≤ Real.exp (-α * ((0 : ℕ) : ℝ)) * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ (R : ℝ) := hcond1
    have hR : Fintype.card V ≤ R := by exact_mod_cast hR_real
    rw [peelContainer_zero_right, Finset.card_univ]
    exact hR
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    rcases G.card_peelContainer_snd_le_or_card_fst_eq R (r' + 1) S with hle | heq
    · exact hle
    · have hshrink := G.card_peelContainer_snd_le_mul_pow R (r' + 1) S hα1 hdeg
      rw [heq] at hshrink
      have h1α : 0 ≤ 1 - α := by linarith
      have hexp_le_one : Real.exp (-α) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα0)
      have hmin : 1 - α ≤ min (Real.exp (-α)) 1 :=
        le_min (Real.one_sub_le_exp_neg α) (by linarith)
      have hpow : (1 - α) ^ (r' + 1) ≤ Real.exp (-α * ((r' + 1 : ℕ) : ℝ)) := by
        calc (1 - α) ^ (r' + 1)
            ≤ Real.exp (-α) ^ (r' + 1) :=
              pow_le_pow_left₀ h1α (hmin.trans_eq (min_eq_left hexp_le_one)) (r' + 1)
          _ = Real.exp (-α * ((r' + 1 : ℕ) : ℝ)) := by
              rw [← Real.exp_nat_mul]
              ring_nf
      have hreal : ((G.peelContainer R (r' + 1) S).2.card : ℝ) ≤ (R : ℝ) :=
        hshrink.trans ((mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hcond1)
      exact_mod_cast hreal

/-- For any independent set `I` of `G`, every element of `I` outside the peeling core lies in the
peeling container: `I \ (G.peelContainer R r I).1 ⊆ (G.peelContainer R r I).2`. -/
theorem sdiff_subset_peelContainer_snd_of_isIndepSet [DecidableEq V] (R r : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    I \ (G.peelContainer R r I).1 ⊆ (G.peelContainer R r I).2 := by
  rw [peelContainer_def]
  exact peelLoop_indep_sdiff_subset G R r hI ∅ Finset.univ fun x _ ↦ Finset.mem_univ x

/-- **Padding stability**: if `P` contains `(G.peelContainer R r I).1` and adds only vertices from
`I ∩ (G.peelContainer R r I).2`, then `G.peelContainer R r P = G.peelContainer R r I`. -/
theorem peelContainer_eq_of_subset_union [DecidableEq V] (R r : ℕ) (I P : Finset V)
    (hsub1 : (G.peelContainer R r I).1 ⊆ P)
    (hsub2 : P ⊆ (G.peelContainer R r I).1 ∪ (I ∩ (G.peelContainer R r I).2)) :
    G.peelContainer R r P = G.peelContainer R r I := by
  rw [peelContainer_def] at hsub1 hsub2 ⊢
  rw [peelContainer_def]
  exact peelLoop_pad_eq G R r I P ∅ Finset.univ (Finset.empty_subset I) (Nat.zero_le r)
    (Finset.disjoint_empty_left _) hsub1 hsub2

end PeelContainer

/-! ### 3. The KLRS / Kleitman–Winston Independent-Set Counting Bound -/

section CountingBound

private noncomputable def takeSmallest {V : Type*} (S : Finset V) (k : ℕ) : Finset V := by
  classical
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact ((S.sort inst.le).take k).toFinset

private lemma takeSmallest_subset_and_card {V : Type*} (S : Finset V) {k : ℕ} (hk : k ≤ S.card) :
    takeSmallest S k ⊆ S ∧ (takeSmallest S k).card = k := by
  classical
  dsimp only [takeSmallest]
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  set l := S.sort inst.le
  have hnodup : (l.take k).Nodup := (S.sort_nodup inst.le).take
  have hlen : l.length = S.card := S.length_sort inst.le
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [List.mem_toFinset] at hx
    exact (S.mem_sort inst.le).mp (List.mem_of_mem_take hx)
  · rw [List.toFinset_card_of_nodup hnodup, List.length_take_of_le (hlen ▸ hk)]

/-- **KLRS / Kleitman–Winston independent-set container counting bound (degree-sum form):**
if `r ≤ t`, `0 ≤ α ≤ 1`, `exp (-α * r) * |V| ≤ R`, and every subset `X ⊆ V` with `R ≤ |X|` has
induced degree sum `∑ v ∈ X, G.inducedDeg X v ≥ α * |X| ^ 2`, then the number of `t`-element
independent sets in `G` is at most `(|V|).choose r * R.choose (t - r)`. -/
theorem card_filter_isIndepSet_le_choose_mul_choose_of_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r R t : ℕ} (hr : r ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond1 : Real.exp (-α * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (R : ℝ))
    (hcond2 : ∀ X : Finset V, R ≤ X.card → α * (X.card : ℝ) ^ 2 ≤ ∑ v ∈ X, (G.inducedDeg X v : ℝ)) :
    (((Finset.univ : Finset V).powersetCard t).filter
      (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card ≤
      (Fintype.card V).choose r * R.choose (t - r) := by
  let ℐ : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard t).filter
      (fun I : Finset V ↦ G.IsIndepSet (I : Set V))
  let ℳ : Finset (Σ _P : Finset V, Finset V) :=
    ((Finset.univ : Finset V).powersetCard r).sigma fun P ↦
      (G.peelContainer R r P).2.powersetCard (t - r)
  let pad : Finset V → Finset V := fun I ↦
    let F := (G.peelContainer R r I).1
    F ∪ takeSmallest (I \ F) (r - F.card)
  let φ : Finset V → Σ _P : Finset V, Finset V := fun I ↦ ⟨pad I, I \ pad I⟩
  have hmaps : ∀ I ∈ ℐ, φ I ∈ ℳ := by
    intro I hI
    have hImem := Finset.mem_filter.mp hI
    have hIcard : I.card = t := (Finset.mem_powersetCard.mp hImem.1).2
    have hIind : G.IsIndepSet (I : Set V) := hImem.2
    set F := (G.peelContainer R r I).1
    set X := (G.peelContainer R r I).2
    have hFI : F ⊆ I := G.peelContainer_fst_subset R r I
    have hFr : F.card ≤ r := G.card_peelContainer_fst_le R r I
    have hsdiff_sub : I \ F ⊆ X := G.sdiff_subset_peelContainer_snd_of_isIndepSet R r hIind
    have hsdiff_card : (I \ F).card = t - F.card := by
      rw [Finset.card_sdiff_of_subset hFI, hIcard]
    have hk_le : r - F.card ≤ (I \ F).card := by omega
    obtain ⟨htake_sub, htake_card⟩ := takeSmallest_subset_and_card (I \ F) hk_le
    have hdisj_pad : Disjoint F (takeSmallest (I \ F) (r - F.card)) :=
      Finset.disjoint_sdiff.mono_right htake_sub
    have hpad_sub_I : pad I ⊆ I :=
      Finset.union_subset hFI (htake_sub.trans Finset.sdiff_subset)
    have hpad_card : (pad I).card = r := by
      dsimp only [pad]
      rw [Finset.card_union_of_disjoint hdisj_pad, htake_card, Nat.add_sub_of_le hFr]
    have hpeel_eq : G.peelContainer R r (pad I) = (F, X) := by
      refine G.peelContainer_eq_of_subset_union R r I (pad I) Finset.subset_union_left ?_
      refine Finset.union_subset Finset.subset_union_left fun w hw ↦ ?_
      have hw_sdiff : w ∈ I \ F := htake_sub hw
      exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw_sdiff).1, hsdiff_sub hw_sdiff⟩)
    have hrem_sub : I \ pad I ⊆ (G.peelContainer R r (pad I)).2 := by
      rw [hpeel_eq]
      exact (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left).trans hsdiff_sub
    have hrem_card : (I \ pad I).card = t - r := by
      rw [Finset.card_sdiff_of_subset hpad_sub_I, hIcard, hpad_card]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpad_card⟩,
      Finset.mem_powersetCard.mpr ⟨hrem_sub, hrem_card⟩⟩
  have hinj : Set.InjOn φ (ℐ : Set (Finset V)) := by
    intro I₁ hI₁ I₂ hI₂ hφ
    have hpad1 : pad I₁ ⊆ I₁ := by
      have hFI₁ : (G.peelContainer R r I₁).1 ⊆ I₁ := G.peelContainer_fst_subset R r I₁
      have hFr₁ : (G.peelContainer R r I₁).1.card ≤ r := G.card_peelContainer_fst_le R r I₁
      have hcard₁ : I₁.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₁).1).2
      have hk₁ : r - (G.peelContainer R r I₁).1.card ≤ (I₁ \ (G.peelContainer R r I₁).1).card := by
        rw [Finset.card_sdiff_of_subset hFI₁, hcard₁]; omega
      exact Finset.union_subset hFI₁
        ((takeSmallest_subset_and_card _ hk₁).1.trans Finset.sdiff_subset)
    have hpad2 : pad I₂ ⊆ I₂ := by
      have hFI₂ : (G.peelContainer R r I₂).1 ⊆ I₂ := G.peelContainer_fst_subset R r I₂
      have hFr₂ : (G.peelContainer R r I₂).1.card ≤ r := G.card_peelContainer_fst_le R r I₂
      have hcard₂ : I₂.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₂).1).2
      have hk₂ : r - (G.peelContainer R r I₂).1.card ≤ (I₂ \ (G.peelContainer R r I₂).1).card := by
        rw [Finset.card_sdiff_of_subset hFI₂, hcard₂]; omega
      exact Finset.union_subset hFI₂
        ((takeSmallest_subset_and_card _ hk₂).1.trans Finset.sdiff_subset)
    have h1 : pad I₁ = pad I₂ := congrArg Sigma.fst hφ
    have h2 : I₁ \ pad I₁ = I₂ \ pad I₂ := by
      simpa [φ] using Sigma.mk.inj_iff.mp hφ |>.2
    calc I₁ = pad I₁ ∪ (I₁ \ pad I₁) := (Finset.union_sdiff_of_subset hpad1).symm
      _ = pad I₁ ∪ (I₂ \ pad I₂) := by rw [h2]
      _ = pad I₂ ∪ (I₂ \ pad I₂) := by rw [h1]
      _ = I₂ := Finset.union_sdiff_of_subset hpad2
  calc ℐ.card
      ≤ ℳ.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = ∑ P ∈ (Finset.univ : Finset V).powersetCard r,
          ((G.peelContainer R r P).2.powersetCard (t - r)).card := Finset.card_sigma _ _
    _ = ∑ P ∈ (Finset.univ : Finset V).powersetCard r,
          (G.peelContainer R r P).2.card.choose (t - r) := by
        refine Finset.sum_congr rfl fun P _ ↦ Finset.card_powersetCard _ _
    _ ≤ ∑ _P ∈ (Finset.univ : Finset V).powersetCard r, R.choose (t - r) := by
        refine Finset.sum_le_sum fun P _ ↦ Nat.choose_le_choose (t - r) ?_
        exact G.card_peelContainer_snd_le_of_exp_le R r P hα0 hα1 hcond1 hcond2
    _ = (Fintype.card V).choose r * R.choose (t - r) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

/-- **KLRS / Kleitman–Winston independent-set container counting bound (edge-count form):**
if `r ≤ t`, `0 ≤ α ≤ 1`, `exp (-α * r) * |V| ≤ R`, and every subset `X ⊆ V` with `R ≤ |X|` spans
`2 * |(G.induce X).edgeFinset| ≥ α * |X| ^ 2`, then the number of `t`-element independent sets in
`G` is at most `(|V|).choose r * R.choose (t - r)`. -/
theorem card_filter_isIndepSet_le_choose_mul_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r R t : ℕ} (hr : r ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond1 : Real.exp (-α * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (R : ℝ))
    (hcond2 : ∀ X : Finset V, R ≤ X.card →
      α * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    (((Finset.univ : Finset V).powersetCard t).filter
      (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).card ≤
      (Fintype.card V).choose r * R.choose (t - r) := by
  refine G.card_filter_isIndepSet_le_choose_mul_choose_of_deg hr hα0 hα1 hcond1 fun X hX ↦ ?_
  have hsum :
      ∑ v ∈ X, (G.inducedDeg X v : ℝ) = 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_inducedDeg_eq_two_mul_card_edgeFinset X
  rw [hsum]
  exact hcond2 X hX

/-- `SimpleGraph.indepSetFinset` form of `card_filter_isIndepSet_le_choose_mul_choose`. -/
theorem card_indepSetFinset_le_choose_mul_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r R t : ℕ} (hr : r ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond1 : Real.exp (-α * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (R : ℝ))
    (hcond2 : ∀ X : Finset V, R ≤ X.card →
      α * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    (G.indepSetFinset t).card ≤ (Fintype.card V).choose r * R.choose (t - r) := by
  have heq :
      G.indepSetFinset t =
        ((Finset.univ : Finset V).powersetCard t).filter
          (fun I : Finset V ↦ G.IsIndepSet (I : Set V)) := by
    ext I
    simp [mem_indepSetFinset_iff, isNIndepSet_iff, and_comm]
  rw [heq]
  exact G.card_filter_isIndepSet_le_choose_mul_choose hr hα0 hα1 hcond1 hcond2

/-- **KLRS / Kleitman–Winston independent-set container counting bound (`Set.ncard` and degree-sum
form):** requires no decidability typeclasses on `V` or `G.Adj`. -/
theorem ncard_isIndepSet_eq_le_choose_mul_choose_of_deg {V : Type*} [Fintype V]
    (G : SimpleGraph V) {r R t : ℕ} (hr : r ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond1 : Real.exp (-α * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (R : ℝ))
    (hcond2 : ∀ X : Finset V, R ≤ X.card → α * (X.card : ℝ) ^ 2 ≤ ∑ v ∈ X, (G.inducedDeg X v : ℝ)) :
    {I : Finset V | I.card = t ∧ G.IsIndepSet (I : Set V)}.ncard ≤
      (Fintype.card V).choose r * R.choose (t - r) := by
  classical
  have hcoe :
      (((((Finset.univ : Finset V).powersetCard t).filter
        (fun I : Finset V ↦ G.IsIndepSet (I : Set V))) : Finset (Finset V)) : Set (Finset V)) =
      {I : Finset V | I.card = t ∧ G.IsIndepSet (I : Set V)} := by
    ext I
    simp [Finset.mem_powersetCard]
  rw [← hcoe, Set.ncard_coe_finset]
  exact G.card_filter_isIndepSet_le_choose_mul_choose_of_deg hr hα0 hα1 hcond1 hcond2

/-- **KLRS / Kleitman–Winston independent-set container counting bound (`Set.ncard` and
`edgeFinset` form):** bounds `{I : Finset V | I.card = t ∧ G.IsIndepSet I}.ncard` by
`(|V|).choose r * R.choose (t - r)`. -/
theorem ncard_isIndepSet_eq_le_choose_mul_choose {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r R t : ℕ} (hr : r ≤ t) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond1 : Real.exp (-α * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (R : ℝ))
    (hcond2 : ∀ X : Finset V, R ≤ X.card →
      α * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    {I : Finset V | I.card = t ∧ G.IsIndepSet (I : Set V)}.ncard ≤
      (Fintype.card V).choose r * R.choose (t - r) := by
  classical
  refine G.ncard_isIndepSet_eq_le_choose_mul_choose_of_deg hr hα0 hα1 hcond1 fun X hX ↦ ?_
  have hsum :
      ∑ v ∈ X, (G.inducedDeg X v : ℝ) = 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_inducedDeg_eq_two_mul_card_edgeFinset X
  rw [hsum]
  exact hcond2 X hX

end CountingBound

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Active positive-density `[Nontrivial]` witness on the 5-cycle `C_5` (`SimpleGraph (Fin 5)`):
with `α = 3 / 8 ∈ (0, 1]`, `r = 1`, `R = 4`, and `t = 2`, every subset `X` of size `|X| ≥ 4` spans
at least `3` edges (`|X| = 4`) or `5` edges (`|X| = 5`), both hypotheses of
`card_filter_isIndepSet_le_choose_mul_choose` hold strictly/nontrivially, `C_5` has `5` independent
sets of size `2`, and `5 ≤ 5.choose 1 * 4.choose 1 = 20`. -/
theorem containerCounting_witness_pentagon :
    let G : SimpleGraph (Fin 5) :=
      SimpleGraph.fromRel (fun a b ↦ (a + 1 = b) ∨ (b + 1 = a))
    let α : ℝ := 3 / 8
    0 < α ∧ α ≤ 1 ∧
      Real.exp (-α * ((1 : ℕ) : ℝ)) * (Fintype.card (Fin 5) : ℝ) ≤ ((4 : ℕ) : ℝ) ∧
      (∀ X : Finset (Fin 5), 4 ≤ X.card →
        α * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set (Fin 5))).edgeFinset.card : ℝ)) ∧
      (((Finset.univ : Finset (Fin 5)).powersetCard 2).filter
        (fun I : Finset (Fin 5) ↦ G.IsIndepSet (I : Set (Fin 5)))).card = 5 ∧
      (((Finset.univ : Finset (Fin 5)).powersetCard 2).filter
        (fun I : Finset (Fin 5) ↦ G.IsIndepSet (I : Set (Fin 5)))).card ≤
          (Fintype.card (Fin 5)).choose 1 * (4 : ℕ).choose (2 - 1) := by
  let G : SimpleGraph (Fin 5) :=
    SimpleGraph.fromRel (fun a b ↦ (a + 1 = b) ∨ (b + 1 = a))
  let α : ℝ := 3 / 8
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hcond1 : Real.exp (-α * ((1 : ℕ) : ℝ)) * (Fintype.card (Fin 5) : ℝ) ≤ ((4 : ℕ) : ℝ) := by
    rw [Fintype.card_fin]
    have hexp : (5 / 4 : ℝ) ≤ Real.exp (3 / 8 : ℝ) := by
      have h1 : (5 / 4 : ℝ) ≤ (3 / 8 : ℝ) + 1 := by norm_num
      exact h1.trans (Real.add_one_le_exp (3 / 8 : ℝ))
    have hpos : (0 : ℝ) < Real.exp (3 / 8 : ℝ) := Real.exp_pos _
    have hneg : Real.exp (-α * ((1 : ℕ) : ℝ)) = (Real.exp (3 / 8 : ℝ))⁻¹ := by
      dsimp only [α]
      rw [Nat.cast_one, show -(3 / 8 : ℝ) * 1 = -(3 / 8 : ℝ) by ring, Real.exp_neg]
    rw [hneg]
    exact (inv_mul_le_iff₀ hpos).mpr (by push_cast; linarith)
  have hdeg_eq : ∀ (X : Finset (Fin 5)) (v : Fin 5),
      G.inducedDeg X v = (X.filter (G.Adj v)).card := fun X v ↦ by
    rw [inducedDeg_def, ← Set.ncard_coe_finset]
    congr 1; ext w; simp
  have hnat_all :
      ∀ X : Finset (Fin 5),
        4 ≤ X.card →
          (if X.card = 4 then 6 else 10) ≤
            ∑ v ∈ X,
              (X.filter ((SimpleGraph.fromRel
                (fun a b : Fin 5 ↦ (a + 1 = b) ∨ (b + 1 = a))).Adj v)).card := by
    decide
  have hcond2 : ∀ X : Finset (Fin 5), 4 ≤ X.card →
      α * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set (Fin 5))).edgeFinset.card : ℝ) := by
    intro X hX
    have hsum :
        2 * ((G.induce (X : Set (Fin 5))).edgeFinset.card : ℝ) =
          ∑ v ∈ X, ((X.filter (G.Adj v)).card : ℝ) := by
      have h1 := G.sum_inducedDeg_eq_two_mul_card_edgeFinset X
      have h2 : ∑ v ∈ X, G.inducedDeg X v = ∑ v ∈ X, (X.filter (G.Adj v)).card :=
        Finset.sum_congr rfl fun v _ ↦ hdeg_eq X v
      exact_mod_cast (h2.symm.trans h1).symm
    rw [hsum]
    have hnat := hnat_all X hX
    have hle : X.card ≤ 5 := by
      simpa using Finset.card_le_univ X
    have hcases : X.card = 4 ∨ X.card = 5 := by omega
    rcases hcases with h4 | h5
    · simp only [h4, ↓reduceIte] at hnat
      have hreal : (6 : ℝ) ≤ ∑ v ∈ X, ((X.filter (G.Adj v)).card : ℝ) := by exact_mod_cast hnat
      rw [h4]
      dsimp only [α]
      linarith
    · simp only [h5, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at hnat
      have hreal : (10 : ℝ) ≤ ∑ v ∈ X, ((X.filter (G.Adj v)).card : ℝ) := by exact_mod_cast hnat
      rw [h5]
      dsimp only [α]
      linarith
  have hcount :
      (((Finset.univ : Finset (Fin 5)).powersetCard 2).filter
        (fun I : Finset (Fin 5) ↦ G.IsIndepSet (I : Set (Fin 5)))).card = 5 := by
    decide
  refine ⟨hα0, hα1, hcond1, hcond2, hcount, ?_⟩
  exact G.card_filter_isIndepSet_le_choose_mul_choose (by decide) hα0.le hα1 hcond1 hcond2

/-- Exactness witness on the edgeless graph `⊥ : SimpleGraph V`: at `α = 0`, `r = 0`, and
`R = Fintype.card V`, the bound `(|V|).choose 0 * (|V|).choose t` holds with exact equality for
every `t : ℕ`. -/
theorem containerCounting_sharpness_empty_graph {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) :
    (((Finset.univ : Finset V).powersetCard t).filter
      (fun I : Finset V ↦ (⊥ : SimpleGraph V).IsIndepSet (I : Set V))).card =
        (Fintype.card V).choose 0 * (Fintype.card V).choose (t - 0) := by
  have hfilt :
      (((Finset.univ : Finset V).powersetCard t).filter
        (fun I : Finset V ↦ (⊥ : SimpleGraph V).IsIndepSet (I : Set V))) =
      (Finset.univ : Finset V).powersetCard t := by
    refine Finset.filter_eq_self.mpr fun I _ a _ b _ _ hadj ↦ hadj
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Nat.choose_zero_right, one_mul,
    Nat.sub_zero]

/-- Sharpness witness for the container-threshold hypothesis `exp (-α * r) * |V| ≤ R`: on
`⊥ : SimpleGraph (Fin 4)` with `α = 0`, `r = 1`, `R = 1`, and `t = 2`, the density condition holds
for all subsets, the threshold condition fails (`4 > 1`), and the conclusion fails (`6 > 4`). -/
theorem containerCounting_sharpness_threshold_violation :
    let G : SimpleGraph (Fin 4) := ⊥
    (∀ X : Finset (Fin 4), 1 ≤ X.card →
      (0 : ℝ) * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set (Fin 4))).edgeFinset.card : ℝ)) ∧
    ¬ (Real.exp (-(0 : ℝ) * (1 : ℝ)) * (Fintype.card (Fin 4) : ℝ) ≤ (1 : ℝ)) ∧
    ¬ ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
        (fun I : Finset (Fin 4) ↦ G.IsIndepSet (I : Set (Fin 4)))).card ≤
          (Fintype.card (Fin 4)).choose 1 * (1 : ℕ).choose (2 - 1)) := by
  let G : SimpleGraph (Fin 4) := ⊥
  refine ⟨fun X _ ↦ ?_, ?_, ?_⟩
  · rw [zero_mul]
    positivity
  · norm_num
  · rw [containerCounting_sharpness_empty_graph (V := Fin 4) 2]
    decide

/-- Sharpness witness for the dense-subgraph supersaturation hypothesis: on
`⊥ : SimpleGraph (Fin 4)` with `α = 1`, `r = 2`, `R = 1`, and `t = 4`, the threshold condition
`exp (-2) * 4 ≤ 1` holds, the density condition fails at `X = Finset.univ`, and the conclusion
fails (`1 > 0`). -/
theorem containerCounting_sharpness_density_violation :
    let G : SimpleGraph (Fin 4) := ⊥
    Real.exp (-(1 : ℝ) * (2 : ℝ)) * (Fintype.card (Fin 4) : ℝ) ≤ (1 : ℝ) ∧
    ¬ (∀ X : Finset (Fin 4), 1 ≤ X.card →
      (1 : ℝ) * (X.card : ℝ) ^ 2 ≤ 2 * ((G.induce (X : Set (Fin 4))).edgeFinset.card : ℝ)) ∧
    ¬ ((((Finset.univ : Finset (Fin 4)).powersetCard 4).filter
        (fun I : Finset (Fin 4) ↦ G.IsIndepSet (I : Set (Fin 4)))).card ≤
          (Fintype.card (Fin 4)).choose 2 * (1 : ℕ).choose (4 - 2)) := by
  let G : SimpleGraph (Fin 4) := ⊥
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      simpa [← Real.exp_nat_mul] using hsq
    have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    rw [show -(1 : ℝ) * (2 : ℝ) = -2 by ring, Real.exp_neg]
    exact (inv_mul_le_iff₀ hpos).mpr (by push_cast; linarith)
  · push Not
    refine ⟨Finset.univ, by decide, ?_⟩
    have hempty : (G.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = ∅ := by
      rw [edgeFinset_eq_empty]
      ext x y
      simp [G]
    rw [hempty]
    norm_num
  · rw [containerCounting_sharpness_empty_graph (V := Fin 4) 4]
    decide

end Witnesses

end SimpleGraph
