module

public import PaperLib.Combinatorics.Domination.OpenPacking
public import PaperLib.Combinatorics.TotalDomination.CyclePath
public import PaperLib.Combinatorics.TotalDomination.PerfectCode

/-!
# Total `{k}`-Domination in Simple Graphs

Reusable foundations for total `{k}`-dominating functions (`SimpleGraph.IsTotalKDominatingFn`) and
the total `{k}`-domination number $\gamma_t^{\{k\}}(G)$ (`SimpleGraph.totalKDominationNumber`) on
canonical `Mathlib` `SimpleGraph` carriers: equivalence with classical total domination at `k = 1`,
isomorphism invariance, binary disjoint-union additivity, primal-dual sandwich bounds
$k \rho_o(G) \le \gamma_t^{\{k\}}(G) \le k \gamma_t(G)$ between the open packing number and the
total domination number, exact `{0, k}`-valuedness whenever $\rho_o(G) = \gamma_t(G)$ (in
particular when `V` admits an open-neighborhood partition / total perfect code), and exact closed
formulas on complete graphs, star graphs, and path graphs.

## Main declarations

- **Open-neighborhood sums & total `{k}`-dominating functions**:
  `SimpleGraph.openNeighborSum`, `SimpleGraph.openNeighborSum_def`,
  `SimpleGraph.openNeighborSum_eq_sum_neighborFinset`, `SimpleGraph.openNeighborSum_zero`,
  `SimpleGraph.openNeighborSum_add`, `SimpleGraph.openNeighborSum_mul_left`,
  `SimpleGraph.openNeighborSum_mono`, `SimpleGraph.Iso.openNeighborSum_comp`,
  `SimpleGraph.IsTotalKDominatingFn`, `SimpleGraph.isTotalKDominatingFn_def`,
  `SimpleGraph.isTotalKDominatingFn_iff`, `SimpleGraph.IsTotalKDominatingFn.le`,
  `SimpleGraph.IsTotalKDominatingFn.le_openNeighborSum`,
  `SimpleGraph.IsTotalKDominatingFn.hasNoIsolatedVertices`,
  `SimpleGraph.isTotalKDominatingFn_zero_iff`, `SimpleGraph.isTotalKDominatingFn_const`,
  `SimpleGraph.IsTotalDominatingSet.isTotalKDominatingFn_indicator`,
  `SimpleGraph.IsTotalKDominatingFn.isTotalDominatingSet_of_eq_zero_or_eq`,
  `SimpleGraph.isTotalKDominatingFn_one_iff`, `SimpleGraph.Iso.isTotalKDominatingFn_comp_iff`.
- **Total `{k}`-domination number**: `SimpleGraph.totalKDominationNumber`,
  `SimpleGraph.totalKDominationNumber_def`,
  `SimpleGraph.exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber`,
  `SimpleGraph.totalKDominationNumber_le_of_isTotalKDominatingFn`,
  `SimpleGraph.totalKDominationNumber_zero`, `SimpleGraph.totalKDominationNumber_one`,
  `SimpleGraph.totalKDominationNumber_of_isEmpty`, `SimpleGraph.Iso.totalKDominationNumber_eq`,
  `SimpleGraph.totalKDominationNumber_sum`.
- **Open-packing duality, `{0, k}`-reduction, and open-neighborhood partitions**:
  `SimpleGraph.totalKDominationNumber_le_mul_totalDominationNumber`,
  `SimpleGraph.IsOpenPacking.mul_card_le_sum_of_isTotalKDominatingFn`,
  `SimpleGraph.mul_openPackingNumber_le_totalKDominationNumber`,
  `SimpleGraph.exists_zero_or_eq_isTotalKDominatingFn_of_openPackingNumber_eq`,
  `SimpleGraph.totalKDominationNumber_eq_mul_of_openPackingNumber_eq`,
  `SimpleGraph.totalKDominationNumber_eq_mul_of_isTotalPerfectCode`,
  `SimpleGraph.totalKDominationNumber_eq_mul_of_partition_neighborSet`.
- **Exact families (complete graphs, stars, and paths)**:
  `SimpleGraph.mul_le_card_sub_one_mul_totalKDominationNumber_top`,
  `SimpleGraph.totalKDominationNumber_top_fin_two`,
  `SimpleGraph.totalKDominationNumber_starGraph`,
  `SimpleGraph.pathOpenPacking`, `SimpleGraph.isOpenPacking_pathOpenPacking`,
  `SimpleGraph.card_pathOpenPacking`, `SimpleGraph.openPackingNumber_pathGraph`,
  `SimpleGraph.exists_zero_or_eq_isTotalKDominatingFn_pathGraph`,
  `SimpleGraph.totalKDominationNumber_pathGraph`,
  `SimpleGraph.totalKDominationNumber_pathGraph_six_two`,
  `SimpleGraph.totalKDominationNumber_cycleGraph_three_two`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Open-Neighborhood Weight Sums and Total `{k}`-Dominating Functions -/

section Functions

variable {V W : Type*}

/-- The sum of weights $\sum_{u \in N_G(v)} f(u)$ assigned by `f : V → ℕ` on the open neighborhood
of `v` in a finite simple graph `G`. -/
noncomputable def openNeighborSum [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (v : V) : ℕ := by
  classical exact ∑ u ∈ G.neighborFinset v, f u

lemma openNeighborSum_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (v : V) :
    G.openNeighborSum f v = ∑ u : V, if G.Adj v u then f u else 0 := by
  unfold openNeighborSum
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp [mem_neighborFinset]

/-- On a graph with decidable adjacency, `G.openNeighborSum f v` sums `f` over
`G.neighborFinset v`. -/
@[simp]
lemma openNeighborSum_eq_sum_neighborFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (v : V) :
    G.openNeighborSum f v = ∑ u ∈ G.neighborFinset v, f u := by
  rw [openNeighborSum_def, ← Finset.sum_filter]
  congr 1
  ext u
  simp [mem_neighborFinset]

@[simp]
lemma openNeighborSum_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    G.openNeighborSum (fun _ ↦ 0) v = 0 := by
  classical simp [openNeighborSum]

lemma openNeighborSum_add [Fintype V] (G : SimpleGraph V) (f g : V → ℕ) (v : V) :
    G.openNeighborSum (fun u ↦ f u + g u) v = G.openNeighborSum f v + G.openNeighborSum g v := by
  classical simp [openNeighborSum, Finset.sum_add_distrib]

lemma openNeighborSum_mul_left [Fintype V] (G : SimpleGraph V) (c : ℕ) (f : V → ℕ) (v : V) :
    G.openNeighborSum (fun u ↦ c * f u) v = c * G.openNeighborSum f v := by
  classical simp [openNeighborSum, Finset.mul_sum]

lemma openNeighborSum_mono [Fintype V] (G : SimpleGraph V) {f g : V → ℕ}
    (hfg : ∀ u, f u ≤ g u) (v : V) :
    G.openNeighborSum f v ≤ G.openNeighborSum g v := by
  classical exact Finset.sum_le_sum fun u _ ↦ hfg u

/-- Graph isomorphisms preserve open-neighborhood sums. -/
theorem Iso.openNeighborSum_comp [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : W → ℕ) (v : V) :
    G.openNeighborSum (f ∘ e) v = H.openNeighborSum f (e v) := by
  classical
  simp only [openNeighborSum]
  refine Finset.sum_bij (fun u _ ↦ e u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩) (fun _ _ ↦ rfl)
  · rw [mem_neighborFinset] at hu ⊢
    exact e.map_adj_iff.mpr hu
  · rw [mem_neighborFinset] at hw ⊢
    exact e.map_adj_iff.mp (by simpa using hw)

/-- A function `f : V → ℕ` is a **total `{k}`-dominating function** of a finite graph `G` if
`f v ≤ k` and $\sum_{u \in N_G(v)} f(u) \ge k$ for every vertex `v : V`. -/
def IsTotalKDominatingFn [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v : V, f v ≤ k) ∧ ∀ v : V, k ≤ G.openNeighborSum f v

lemma isTotalKDominatingFn_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsTotalKDominatingFn k f = ((∀ v : V, f v ≤ k) ∧ ∀ v : V, k ≤ G.openNeighborSum f v) := by
  unfold IsTotalKDominatingFn
  rfl

@[grind =]
lemma isTotalKDominatingFn_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    G.IsTotalKDominatingFn k f ↔ (∀ v : V, f v ≤ k) ∧ ∀ v : V, k ≤ G.openNeighborSum f v := by
  rw [isTotalKDominatingFn_def]

lemma IsTotalKDominatingFn.le [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsTotalKDominatingFn k f) (v : V) : f v ≤ k := hf.1 v

lemma IsTotalKDominatingFn.le_openNeighborSum [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsTotalKDominatingFn k f) (v : V) : k ≤ G.openNeighborSum f v := hf.2 v

/-- For `0 < k`, any graph admitting a total `{k}`-dominating function has no isolated vertices. -/
theorem IsTotalKDominatingFn.hasNoIsolatedVertices [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hk : 0 < k) (hf : G.IsTotalKDominatingFn k f) :
    G.HasNoIsolatedVertices := by
  classical
  intro v
  have hpos : 0 < ∑ u ∈ G.neighborFinset v, f u := by
    simpa [openNeighborSum] using hk.trans_le (hf.le_openNeighborSum v)
  obtain ⟨u, hu, _⟩ := Finset.sum_pos_iff.mp hpos
  exact ⟨u, (mem_neighborFinset G v u).mp hu⟩

@[simp]
theorem isTotalKDominatingFn_zero_iff [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    G.IsTotalKDominatingFn 0 f ↔ f = 0 := by
  simp only [isTotalKDominatingFn_iff, Nat.le_zero, zero_le, implies_true, and_true, funext_iff,
    Pi.zero_apply]

/-- On an isolate-free finite graph, the constant function `fun _ ↦ k` is a total `{k}`-dominating
function. -/
theorem isTotalKDominatingFn_const [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (k : ℕ) :
    G.IsTotalKDominatingFn k (fun _ ↦ k) := by
  classical
  refine ⟨fun _ ↦ le_rfl, fun v ↦ ?_⟩
  obtain ⟨u, hu⟩ := hG v
  have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hu
  have hle : k ≤ ∑ _w ∈ G.neighborFinset v, k :=
    Finset.single_le_sum (f := fun _ ↦ k) (fun _ _ ↦ Nat.zero_le k) hmem
  simpa [openNeighborSum] using hle

/-- Scaling the indicator of a total dominating finset `S` by `k` produces a `{0, k}`-valued total
`{k}`-dominating function of total weight `k * S.card`. -/
theorem IsTotalDominatingSet.isTotalKDominatingFn_indicator [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsTotalDominatingSet G (S : Set V)) (k : ℕ) :
    G.IsTotalKDominatingFn k (fun v ↦ if v ∈ S then k else 0) := by
  classical
  refine ⟨fun v ↦ by dsimp only; split_ifs <;> omega, fun v ↦ ?_⟩
  obtain ⟨u, huS, hadj⟩ := hS v
  have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj
  have hle : (if u ∈ S then k else 0) ≤
      ∑ w ∈ G.neighborFinset v, (if w ∈ S then k else 0) :=
    Finset.single_le_sum (f := fun w ↦ if w ∈ S then k else 0) (fun _ _ ↦ Nat.zero_le _) hmem
  simpa [openNeighborSum, Finset.mem_coe.mp huS] using hle

/-- For `0 < k`, the support `{v | f v = k}` of a `{0, k}`-valued total `{k}`-dominating function
`f` is a total dominating set. -/
theorem IsTotalKDominatingFn.isTotalDominatingSet_of_eq_zero_or_eq [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hk : 0 < k) (hf : G.IsTotalKDominatingFn k f)
    (hval : ∀ v, f v = 0 ∨ f v = k) :
    IsTotalDominatingSet G {v | f v = k} := by
  classical
  intro v
  have hpos : 0 < ∑ u ∈ G.neighborFinset v, f u := by
    simpa [openNeighborSum] using hk.trans_le (hf.le_openNeighborSum v)
  obtain ⟨u, hu, hfu⟩ := Finset.sum_pos_iff.mp hpos
  refine ⟨u, (hval u).resolve_left (Nat.ne_of_gt hfu), (mem_neighborFinset G v u).mp hu⟩

/-- At `k = 1`, `f` is a total `{1}`-dominating function iff `f` takes values in `{0, 1}` and
`{v | f v = 1}` is a total dominating set. -/
theorem isTotalKDominatingFn_one_iff [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    G.IsTotalKDominatingFn 1 f ↔
      (∀ v, f v ≤ 1) ∧ IsTotalDominatingSet G {v | f v = 1} := by
  classical
  refine ⟨fun hf ↦ ⟨hf.le, hf.isTotalDominatingSet_of_eq_zero_or_eq Nat.one_pos
      fun v ↦ by have := hf.le v; omega⟩,
    fun ⟨hle, hdom⟩ ↦ ⟨hle, fun v ↦ ?_⟩⟩
  obtain ⟨u, hu1, hadj⟩ := hdom v
  have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj
  have hle' : f u ≤ ∑ w ∈ G.neighborFinset v, f w :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hmem
  simpa [openNeighborSum, show f u = 1 from hu1] using hle'

/-- Graph isomorphisms preserve and reflect total `{k}`-dominating functions. -/
theorem Iso.isTotalKDominatingFn_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {f : W → ℕ} :
    G.IsTotalKDominatingFn k (f ∘ e) ↔ H.IsTotalKDominatingFn k f := by
  refine ⟨fun ⟨hb, hd⟩ ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩,
    fun ⟨hb, hd⟩ ↦ ⟨fun v ↦ hb (e v), fun v ↦ by rw [e.openNeighborSum_comp]; exact hd (e v)⟩⟩
  · simpa using hb (e.symm w)
  · have h := hd (e.symm w)
    rwa [e.openNeighborSum_comp, e.apply_symm_apply] at h

end Functions

/-! ### 2. The Total `{k}`-Domination Number -/

section Number

variable {V W : Type*}

/-- The **total `{k}`-domination number** $\gamma_t^{\{k\}}(G)$ of a finite simple graph `G`: the
minimum total weight $\sum_{v \in V} f(v)$ over all total `{k}`-dominating functions `f` of `G`
(defaulting to `0` when `0 < k` and `G` has an isolated vertex so no such function exists). -/
noncomputable def totalKDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w | ∃ f : V → ℕ, G.IsTotalKDominatingFn k f ∧ ∑ v : V, f v = w}

lemma totalKDominationNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.totalKDominationNumber k =
      sInf {w | ∃ f : V → ℕ, G.IsTotalKDominatingFn k f ∧ ∑ v : V, f v = w} := by
  unfold totalKDominationNumber
  rfl

/-- Every finite graph without isolated vertices admits an optimal total `{k}`-dominating function
achieving $\gamma_t^{\{k\}}(G)$. -/
theorem exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) (k : ℕ) :
    ∃ f : V → ℕ, G.IsTotalKDominatingFn k f ∧ ∑ v : V, f v = G.totalKDominationNumber k := by
  rw [totalKDominationNumber_def]
  exact Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsTotalKDominatingFn k f ∧ ∑ v : V, f v = w})
    ⟨∑ _ : V, k, fun _ ↦ k, isTotalKDominatingFn_const hG k, rfl⟩

/-- Every total `{k}`-dominating function of `G` has weight at least
`G.totalKDominationNumber k`. -/
theorem totalKDominationNumber_le_of_isTotalKDominatingFn [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : G.IsTotalKDominatingFn k f) :
    G.totalKDominationNumber k ≤ ∑ v : V, f v := by
  rw [totalKDominationNumber_def]
  exact Nat.sInf_le ⟨f, hf, rfl⟩

@[simp]
theorem totalKDominationNumber_zero [Fintype V] (G : SimpleGraph V) :
    G.totalKDominationNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (totalKDominationNumber_le_of_isTotalKDominatingFn
      ((isTotalKDominatingFn_zero_iff G 0).mpr rfl)).trans_eq (by simp)

/-- At `k = 1`, the total `{1}`-domination number coincides with the classical total domination
number $\gamma_t(G)$ on every finite simple graph. -/
@[simp]
theorem totalKDominationNumber_one [Fintype V] (G : SimpleGraph V) :
    G.totalKDominationNumber 1 = totalDominationNumber G := by
  classical
  rw [totalKDominationNumber_def, totalDominationNumber_def]
  congr 1
  ext w
  refine ⟨fun ⟨f, hf, hsum⟩ ↦ ?_, fun ⟨S, hS, hcard⟩ ↦ ?_⟩
  · obtain ⟨hle, hdom⟩ := isTotalKDominatingFn_one_iff.mp hf
    let S : Finset V := Finset.univ.filter fun v ↦ f v = 1
    have hdom' : IsTotalDominatingSet G (S : Set V) := by
      simpa [S, Set.ext_iff] using hdom
    refine ⟨S, hdom', ?_⟩
    rw [← hsum, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv := hle v
    split_ifs with h1 <;> omega
  · refine ⟨fun v ↦ if v ∈ S then 1 else 0,
      SimpleGraph.IsTotalDominatingSet.isTotalKDominatingFn_indicator hS 1, ?_⟩
    simpa [Finset.sum_boole] using hcard

@[simp]
theorem totalKDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.totalKDominationNumber k = 0 := by
  have hG : G.HasNoIsolatedVertices := fun v ↦ isEmptyElim v
  obtain ⟨f, _, hsum⟩ := exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber hG k
  rw [← hsum]
  simp

/-- Graph isomorphisms preserve the total `{k}`-domination number. -/
theorem Iso.totalKDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.totalKDominationNumber k = H.totalKDominationNumber k := by
  rw [totalKDominationNumber_def, totalKDominationNumber_def]
  congr 1
  ext w
  refine ⟨fun ⟨f, hf, hsum⟩ ↦ ⟨f ∘ e.symm, ?_, ?_⟩,
    fun ⟨g, hg, hsum⟩ ↦ ⟨g ∘ e, e.isTotalKDominatingFn_comp_iff.mpr hg, ?_⟩⟩
  · exact e.symm.isTotalKDominatingFn_comp_iff.mpr hf
  · rw [← hsum]
    exact e.symm.toEquiv.sum_comp f
  · rw [← hsum]
    exact e.toEquiv.sum_comp g

private lemma openNeighborSum_sum_inl [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : V ⊕ W → ℕ) (v : V) :
    (G ⊕g H).openNeighborSum f (.inl v) = G.openNeighborSum (f ∘ Sum.inl) v := by
  classical
  simp only [openNeighborSum]
  refine Finset.sum_bij (fun x hx ↦ match x with
      | .inl u => u
      | .inr w => False.elim (by rw [mem_neighborFinset] at hx; simp at hx))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun u hu ↦ ⟨.inl u, ?_, rfl⟩) (fun x hx ↦ ?_)
  · rcases x with u | w
    · rw [mem_neighborFinset] at hx ⊢; exact sum_adj_inl.mp hx
    · rw [mem_neighborFinset] at hx; simp at hx
  · rcases x₁ with u₁ | w₁
    · rcases x₂ with u₂ | w₂
      · exact congrArg Sum.inl h
      · rw [mem_neighborFinset] at hx₂; simp at hx₂
    · rw [mem_neighborFinset] at hx₁; simp at hx₁
  · rw [mem_neighborFinset] at hu ⊢; exact sum_adj_inl.mpr hu
  · rcases x with u | w
    · rfl
    · rw [mem_neighborFinset] at hx; simp at hx

private lemma openNeighborSum_sum_inr [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : V ⊕ W → ℕ) (w : W) :
    (G ⊕g H).openNeighborSum f (.inr w) = H.openNeighborSum (f ∘ Sum.inr) w := by
  classical
  simp only [openNeighborSum]
  refine Finset.sum_bij (fun x hx ↦ match x with
      | .inr u => u
      | .inl v => False.elim (by rw [mem_neighborFinset] at hx; simp at hx))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun u hu ↦ ⟨.inr u, ?_, rfl⟩) (fun x hx ↦ ?_)
  · rcases x with v | u
    · rw [mem_neighborFinset] at hx; simp at hx
    · rw [mem_neighborFinset] at hx ⊢; exact sum_adj_inr.mp hx
  · rcases x₁ with v₁ | u₁
    · rw [mem_neighborFinset] at hx₁; simp at hx₁
    · rcases x₂ with v₂ | u₂
      · rw [mem_neighborFinset] at hx₂; simp at hx₂
      · exact congrArg Sum.inr h
  · rw [mem_neighborFinset] at hu ⊢; exact sum_adj_inr.mpr hu
  · rcases x with v | u
    · rw [mem_neighborFinset] at hx; simp at hx
    · rfl

/-- Additivity of the total `{k}`-domination number over binary disjoint unions of isolate-free
graphs: $\gamma_t^{\{k\}}(G \oplus H) = \gamma_t^{\{k\}}(G) + \gamma_t^{\{k\}}(H)$. -/
theorem totalKDominationNumber_sum [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.HasNoIsolatedVertices) (hH : H.HasNoIsolatedVertices) (k : ℕ) :
    (G ⊕g H).totalKDominationNumber k =
      G.totalKDominationNumber k + H.totalKDominationNumber k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f₁, hf₁, hsum₁⟩ := exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber hG k
    obtain ⟨f₂, hf₂, hsum₂⟩ := exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber hH k
    have hdom : (G ⊕g H).IsTotalKDominatingFn k (Sum.elim f₁ f₂) := by
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · rcases x with v | w
        · exact hf₁.le v
        · exact hf₂.le w
      · rcases x with v | w
        · rw [openNeighborSum_sum_inl]; exact hf₁.le_openNeighborSum v
        · rw [openNeighborSum_sum_inr]; exact hf₂.le_openNeighborSum w
    exact (totalKDominationNumber_le_of_isTotalKDominatingFn hdom).trans_eq
      (by simp [Fintype.sum_sum_type, hsum₁, hsum₂])
  · obtain ⟨f, hf, hsum⟩ :=
      exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber
        (PaperLib.SimpleGraph.HasNoIsolatedVertices.sum hG hH) k
    have hf₁ : G.IsTotalKDominatingFn k (f ∘ Sum.inl) :=
      ⟨fun v ↦ hf.le (.inl v), fun v ↦ by
        rw [← openNeighborSum_sum_inl]; exact hf.le_openNeighborSum (.inl v)⟩
    have hf₂ : H.IsTotalKDominatingFn k (f ∘ Sum.inr) :=
      ⟨fun w ↦ hf.le (.inr w), fun w ↦ by
        rw [← openNeighborSum_sum_inr]; exact hf.le_openNeighborSum (.inr w)⟩
    have h₁ := totalKDominationNumber_le_of_isTotalKDominatingFn hf₁
    have h₂ := totalKDominationNumber_le_of_isTotalKDominatingFn hf₂
    rw [← hsum, Fintype.sum_sum_type]
    exact Nat.add_le_add h₁ h₂

end Number

/-! ### 3. Open-Packing Duality, `{0, k}`-Valuedness, and Open-Neighborhood Partitions -/

section Duality

variable {V : Type*}

/-- **Universal upper bound**: for any isolate-free finite graph `G` and any `k : ℕ`,
$\gamma_t^{\{k\}}(G) \le k \gamma_t(G)$. -/
theorem totalKDominationNumber_le_mul_totalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (k : ℕ) :
    G.totalKDominationNumber k ≤ k * totalDominationNumber G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  have hf := SimpleGraph.IsTotalDominatingSet.isTotalKDominatingFn_indicator hS k
  refine (totalKDominationNumber_le_of_isTotalKDominatingFn hf).trans_eq ?_
  rw [← hcard, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Open-packing weak duality**: if `B : Finset V` is an open packing of `G` and `f` is any
total `{k}`-dominating function of `G`, then $k |B| \le \sum_{v \in V} f(v)$. -/
theorem IsOpenPacking.mul_card_le_sum_of_isTotalKDominatingFn [Fintype V] {G : SimpleGraph V}
    {B : Finset V} (hB : G.IsOpenPacking (B : Set V)) {k : ℕ} {f : V → ℕ}
    (hf : G.IsTotalKDominatingFn k f) :
    k * B.card ≤ ∑ v : V, f v := by
  classical
  let nb : V → Finset V := fun b ↦ G.neighborFinset b
  have hdisj : (B : Set V).PairwiseDisjoint nb := by
    intro b₁ hb₁ b₂ hb₂ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    exact Set.disjoint_left.mp (hB hb₁ hb₂ hne)
      ((mem_neighborFinset G b₁ u).mp hu₁) ((mem_neighborFinset G b₂ u).mp hu₂)
  calc
    k * B.card = ∑ _b ∈ B, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ B, ∑ u ∈ nb b, f u :=
        Finset.sum_le_sum fun b _ ↦ by simpa [nb, openNeighborSum] using hf.le_openNeighborSum b
    _ = ∑ u ∈ B.biUnion nb, f u := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ u : V, f u := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Open-packing lower bound**: for any isolate-free finite graph `G` and any `k : ℕ`,
$k \rho_o(G) \le \gamma_t^{\{k\}}(G)$. -/
theorem mul_openPackingNumber_le_totalKDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (k : ℕ) :
    k * G.openPackingNumber ≤ G.totalKDominationNumber k := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isOpenPacking_card_eq_openPackingNumber
  obtain ⟨f, hf, hsum⟩ := exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber hG k
  rw [← hcard, ← hsum]
  exact hB.mul_card_le_sum_of_isTotalKDominatingFn hf

/-- Whenever $\rho_o(G) = \gamma_t(G)$ on an isolate-free finite graph `G`, there exists a
`{0, k}`-valued optimal total `{k}`-dominating function of `G`. -/
theorem exists_zero_or_eq_isTotalKDominatingFn_of_openPackingNumber_eq [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices)
    (heq : G.openPackingNumber = totalDominationNumber G) (k : ℕ) :
    ∃ f : V → ℕ, G.IsTotalKDominatingFn k f ∧ (∀ v, f v = 0 ∨ f v = k) ∧
      ∑ v : V, f v = G.totalKDominationNumber k := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  let g : V → ℕ := fun v ↦ if v ∈ S then k else 0
  refine ⟨g, SimpleGraph.IsTotalDominatingSet.isTotalKDominatingFn_indicator hS k,
    fun v ↦ by dsimp only [g]; split_ifs <;> simp, ?_⟩
  have hsum : ∑ v : V, g v = k * totalDominationNumber G := by
    dsimp only [g]
    rw [← hcard, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  refine le_antisymm ?_ ?_
  · rw [hsum, ← heq]
    exact mul_openPackingNumber_le_totalKDominationNumber hG k
  · exact totalKDominationNumber_le_of_isTotalKDominatingFn
      (SimpleGraph.IsTotalDominatingSet.isTotalKDominatingFn_indicator hS k)

/-- Whenever $\rho_o(G) = \gamma_t(G)$ on an isolate-free finite graph `G`, the total
`{k}`-domination number equals $k \gamma_t(G)$ for every `k : ℕ`. -/
theorem totalKDominationNumber_eq_mul_of_openPackingNumber_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (heq : G.openPackingNumber = totalDominationNumber G) (k : ℕ) :
    G.totalKDominationNumber k = k * totalDominationNumber G :=
  le_antisymm (totalKDominationNumber_le_mul_totalDominationNumber hG k)
    (heq ▸ mul_openPackingNumber_le_totalKDominationNumber hG k)

/-- If `G` admits a total perfect code `C`, then $\gamma_t^{\{k\}}(G) = k \gamma_t(G)$ for all
`k : ℕ`. -/
theorem totalKDominationNumber_eq_mul_of_isTotalPerfectCode [Fintype V] {G : SimpleGraph V}
    {C : Set V} (hC : G.IsTotalPerfectCode C) (k : ℕ) :
    G.totalKDominationNumber k = k * totalDominationNumber G := by
  classical
  have hG := hC.hasNoIsolatedVertices
  refine totalKDominationNumber_eq_mul_of_openPackingNumber_eq hG ?_ k
  refine le_antisymm hG.openPackingNumber_le_totalDominationNumber ?_
  have hpack : G.IsOpenPacking (C.toFinset : Set V) := by
    rw [Set.coe_toFinset]
    exact (isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet.mp hC).1
  have hcard : C.toFinset.card = totalDominationNumber G := by
    have h1 := hC.totalDominationNumber_eq
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact h1.symm
  rw [← hcard]
  exact G.openPackingNumber_le_of_isOpenPacking hpack

/-- **Open-neighborhood partition criterion**: if the vertex set of a finite graph `G` can be
partitioned into open neighborhoods of vertices of `G`, then $\gamma_t^{\{k\}}(G) = k \gamma_t(G)$
for every `k : ℕ`. -/
theorem totalKDominationNumber_eq_mul_of_partition_neighborSet [Fintype V] {G : SimpleGraph V}
    {P : Set (Set V)} (hP : Setoid.IsPartition P)
    (hN : ∀ B ∈ P, ∃ u : V, B = G.neighborSet u) (k : ℕ) :
    G.totalKDominationNumber k = k * totalDominationNumber G := by
  choose rep hrep using fun B : P ↦ hN B.1 B.2
  let C : Set V := Set.range rep
  have hC : G.IsTotalPerfectCode C := by
    rw [isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩ hne
      have hBne : B₁.1 ≠ B₂.1 := fun h ↦ hne (congrArg rep (Subtype.ext h))
      change Disjoint (G.neighborSet (rep B₁)) (G.neighborSet (rep B₂))
      rw [← hrep B₁, ← hrep B₂]
      exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hBne ((hP.2 v).unique ⟨B₁.2, hv₁⟩ ⟨B₂.2, hv₂⟩)
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨B, ⟨hBP, hvB⟩, _⟩ := hP.2 v
      exact ⟨rep ⟨B, hBP⟩, Set.mem_range_self _, hrep ⟨B, hBP⟩ ▸ hvB⟩
  exact totalKDominationNumber_eq_mul_of_isTotalPerfectCode hC k

end Duality

/-! ### 4. Exact Evaluations on Complete Graphs, Stars, and Paths -/

section Families

variable {V : Type*}

/-- Double-counting lower bound on a nontrivial complete graph $K_V$:
$|V| \cdot k \le (|V| - 1) \cdot \gamma_t^{\{k\}}(K_V)$. -/
theorem mul_le_card_sub_one_mul_totalKDominationNumber_top [Fintype V] [Nontrivial V] (k : ℕ) :
    Fintype.card V * k ≤
      (Fintype.card V - 1) * (⊤ : SimpleGraph V).totalKDominationNumber k := by
  classical
  obtain ⟨f, hf, hsum⟩ :=
    exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber
      (G := (⊤ : SimpleGraph V)) PaperLib.SimpleGraph.HasNoIsolatedVertices.top k
  rw [← hsum]
  have hle : ∀ v : V, k + f v ≤ ∑ u : V, f u := fun v ↦ by
    have h1 := hf.le_openNeighborSum v
    have hcompl : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by ext w; simp
    rw [openNeighborSum_eq_sum_neighborFinset, hcompl] at h1
    have herase := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
    omega
  have hsum_all : ∑ v : V, (k + f v) ≤ ∑ _v : V, ∑ u : V, f u :=
    Finset.sum_le_sum fun v _ ↦ hle v
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_all
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hmul : (Fintype.card V - 1) * (∑ u : V, f u) + ∑ u : V, f u =
      Fintype.card V * ∑ u : V, f u := by
    have h1 : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    calc (Fintype.card V - 1) * (∑ u : V, f u) + ∑ u : V, f u
        = (Fintype.card V - 1 + 1) * ∑ u : V, f u := by ring
      _ = Fintype.card V * ∑ u : V, f u := by rw [h1]
  omega

/-- On $K_2$, $\gamma_t^{\{k\}}(K_2) = 2k$. -/
theorem totalKDominationNumber_top_fin_two (k : ℕ) :
    (⊤ : SimpleGraph (Fin 2)).totalKDominationNumber k = 2 * k := by
  refine le_antisymm ?_ ?_
  · exact (totalKDominationNumber_le_mul_totalDominationNumber
      PaperLib.SimpleGraph.HasNoIsolatedVertices.top k).trans_eq
      (by rw [totalDominationNumber_top, mul_comm])
  · have h := mul_le_card_sub_one_mul_totalKDominationNumber_top (V := Fin 2) k
    simpa [Fintype.card_fin] using h

/-- On any nontrivial star graph $K_{1,t}$ ($t \ge 1$), $\gamma_t^{\{k\}}(K_{1,t}) = 2k$. -/
theorem totalKDominationNumber_starGraph [Fintype V] [Nontrivial V] (r : V) (k : ℕ) :
    (starGraph r).totalKDominationNumber k = 2 * k := by
  classical
  have hG := PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph r
  obtain ⟨l, hlr⟩ := exists_ne r
  have hpack : (starGraph r).IsOpenPacking (({r, l} : Finset V) : Set V) := by
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hne (hx.trans hy.symm)
    · rw [hx] at hzx; rw [hy] at hzy
      have hzl : z = r := (starGraph_adj.mp hzy).2.resolve_left hlr
      exact (starGraph r).loopless.irrefl r (hzl ▸ hzx)
    · rw [hx] at hzx; rw [hy] at hzy
      have hzl : z = r := (starGraph_adj.mp hzx).2.resolve_left hlr
      exact (starGraph r).loopless.irrefl r (hzl ▸ hzy)
    · exact hne (hx.trans hy.symm)
  have heq : (starGraph r).openPackingNumber = totalDominationNumber (starGraph r) := by
    refine le_antisymm hG.openPackingNumber_le_totalDominationNumber ?_
    rw [totalDominationNumber_starGraph, ← Finset.card_pair hlr.symm]
    exact (starGraph r).openPackingNumber_le_of_isOpenPacking hpack
  rw [totalKDominationNumber_eq_mul_of_openPackingNumber_eq hG heq k,
    totalDominationNumber_starGraph, mul_comm]

/-- Canonical maximum open packing `{i : Fin n | i.val % 4 < 2}` of the path graph `pathGraph n`. -/
def pathOpenPacking (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val % 4 < 2

/-- For every `n : ℕ`, `pathOpenPacking n` is an open packing of `pathGraph n`. -/
theorem isOpenPacking_pathOpenPacking (n : ℕ) :
    (pathGraph n).IsOpenPacking (pathOpenPacking n : Set (Fin n)) := by
  intro i hi j hj hne
  rw [Finset.mem_coe, pathOpenPacking, Finset.mem_filter] at hi hj
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ hne (Fin.ext ?_)
  rw [mem_neighborSet, pathGraph_adj] at hxi hxj
  omega

/-- For `2 ≤ n`, `pathOpenPacking n` has cardinality `n / 2` when `n % 4 = 0`, and `n / 2 + 1`
otherwise. -/
theorem card_pathOpenPacking {n : ℕ} (hn : 2 ≤ n) :
    (pathOpenPacking n).card = if n % 4 = 0 then n / 2 else n / 2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m _hm ih =>
    have hsplit : (pathOpenPacking (m + 1)).card =
        (pathOpenPacking m).card + if m % 4 < 2 then 1 else 0 := by
      simp only [pathOpenPacking, Finset.card_filter]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hsplit, ih]
    split_ifs <;> omega

/-- For `2 ≤ n`, the open packing number of `pathGraph n` equals its total domination number. -/
theorem openPackingNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).openPackingNumber = totalDominationNumber (pathGraph n) := by
  have hG := hasNoIsolatedVertices_pathGraph hn
  refine le_antisymm hG.openPackingNumber_le_totalDominationNumber ?_
  rw [totalDominationNumber_pathGraph hn, ← card_pathOpenPacking hn]
  exact (pathGraph n).openPackingNumber_le_of_isOpenPacking (isOpenPacking_pathOpenPacking n)

/-- Every path graph `pathGraph n` (`2 ≤ n`) admits a `{0, k}`-valued optimal total `{k}`-dominating
function. -/
theorem exists_zero_or_eq_isTotalKDominatingFn_pathGraph {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ f : Fin n → ℕ, (pathGraph n).IsTotalKDominatingFn k f ∧ (∀ v, f v = 0 ∨ f v = k) ∧
      ∑ v : Fin n, f v = (pathGraph n).totalKDominationNumber k :=
  exists_zero_or_eq_isTotalKDominatingFn_of_openPackingNumber_eq
    (hasNoIsolatedVertices_pathGraph hn) (openPackingNumber_pathGraph hn) k

/-- Exact closed-form formula for the total `{k}`-domination number of `pathGraph n` (`2 ≤ n`). -/
theorem totalKDominationNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (pathGraph n).totalKDominationNumber k =
      k * (if n % 4 = 0 then n / 2 else n / 2 + 1) := by
  rw [totalKDominationNumber_eq_mul_of_openPackingNumber_eq
    (hasNoIsolatedVertices_pathGraph hn) (openPackingNumber_pathGraph hn) k,
    totalDominationNumber_pathGraph hn]

/-- Concrete witness on $P_6$: $\gamma_t^{\{2\}}(P_6) = 8 = 2 \gamma_t(P_6)$. -/
theorem totalKDominationNumber_pathGraph_six_two :
    (pathGraph 6).totalKDominationNumber 2 = 8 := by
  rw [totalKDominationNumber_pathGraph (by decide) 2]
  decide

/-- Strict-inequality witness on $C_3$: $\gamma_t^{\{2\}}(C_3) = 3 < 4 = 2 \gamma_t(C_3)$, showing
that the universal upper bound $\gamma_t^{\{k\}}(G) \le k \gamma_t(G)$ can be strict. -/
theorem totalKDominationNumber_cycleGraph_three_two :
    (cycleGraph 3).totalKDominationNumber 2 = 3 := by
  refine le_antisymm ?_ ?_
  · have hf : (cycleGraph 3).IsTotalKDominatingFn 2 (fun _ : Fin 3 ↦ 1) := by
      refine ⟨fun _ ↦ by dsimp only; omega, fun v ↦ ?_⟩
      rw [openNeighborSum_eq_sum_neighborFinset]
      fin_cases v <;> decide
    exact (totalKDominationNumber_le_of_isTotalKDominatingFn hf).trans_eq (by decide)
  · obtain ⟨f, hf, hsum⟩ :=
      exists_isTotalKDominatingFn_sum_eq_totalKDominationNumber
        (hasNoIsolatedVertices_cycleGraph (n := 3) (by decide)) 2
    rw [← hsum]
    have h0 : 2 ≤ f 1 + f 2 := by
      have h := hf.le_openNeighborSum 0
      have heq : (cycleGraph 3).neighborFinset 0 = {1, 2} := by decide
      simpa [openNeighborSum_eq_sum_neighborFinset, heq] using h
    have h1 : 2 ≤ f 0 + f 2 := by
      have h := hf.le_openNeighborSum 1
      have heq : (cycleGraph 3).neighborFinset 1 = {0, 2} := by decide
      simpa [openNeighborSum_eq_sum_neighborFinset, heq] using h
    have h2 : 2 ≤ f 0 + f 1 := by
      have h := hf.le_openNeighborSum 2
      have heq : (cycleGraph 3).neighborFinset 2 = {0, 1} := by decide
      simpa [openNeighborSum_eq_sum_neighborFinset, heq] using h
    have htot : ∑ v : Fin 3, f v = f 0 + f 1 + f 2 := by
      simp [Fin.sum_univ_three, add_assoc]
    omega

end Families

end SimpleGraph
