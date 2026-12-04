module

public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Joint Connectivity of Switching Digraph Sequences

This module develops joint connectivity theory for discrete-time switching digraph sequences
`G : ℕ → Digraph V` on arbitrary vertex types, building on
`PaperLib.Combinatorics.Digraph.Connectivity`. All results are proved unconditionally under
standard Lean axioms:

1. **Interval and tail joint digraphs**:
   `PaperLib.Digraph.jointInterval G k₁ k₂` (the union of arcs appearing in the time window
   `[k₁, k₂)`) and `PaperLib.Digraph.jointFrom G k₀` (the union of arcs appearing from time `k₀`
   onward), with monotonicity, `iSup` comparisons (`jointInterval_le_iSup`, `jointFrom_le_iSup`),
   constant-sequence simplification, converse commutation, bijection equivariance
   (`Digraph.mapEquiv`), and localized symmetry preservation.
2. **Uniform and infinite joint connectivity**:
   `PaperLib.Digraph.IsUniformlyJointlyStronglyConnected`,
   `PaperLib.Digraph.IsUniformlyJointlyQuasiStronglyConnected`, and
   `PaperLib.Digraph.IsInfinitelyJointlyConnected`, with constant-sequence characterizations,
   `Digraph.mapEquiv` and `Digraph.reverse` invariances, and hierarchy implications
   (`IsUniformlyJointlyStronglyConnected` implies `IsUniformlyJointlyQuasiStronglyConnected` on
   nonempty `V`, and implies `IsInfinitelyJointlyConnected` when every snapshot is symmetric).
3. **Time-indexed cut-crossing theorems and `[Nontrivial]` witnesses**:
   `PaperLib.Digraph.exists_time_adj_of_isStronglyConnected_jointInterval`,
   `PaperLib.Digraph.exists_time_adj_of_preconnected_jointFrom`,
   `PaperLib.Digraph.exists_time_adj_of_isSymmetric_of_preconnected_jointFrom`, and
   `PaperLib.Digraph.IsInfinitelyJointlyConnected.exists_time_adj` over arbitrary `Set V` cuts
   without finiteness or decidability hypotheses; plus `[Nontrivial]` positive/negative witnesses
   on `Fin 3`, strict separation between uniform joint quasi-strong and strong connectivity via
   `Digraph.outStarFinThree`, and the non-constant 3-periodic sequence
   `PaperLib.Digraph.cycleStepFinThree` which is uniformly jointly strongly connected with window
   `3` despite every single snapshot failing weak preconnectivity.

### Boundary regimes
Every switching property holds for the constant complete digraph `(fun _ ↦ ⊤)` on `Fin 3` and
fails for `(fun _ ↦ ⊥)`. The constant out-star `(fun _ ↦ outStarFinThree)` separates uniform
joint quasi-strong connectivity from both uniform joint strong connectivity and infinite joint
connectivity. The periodic sequence `cycleStepFinThree` demonstrates that uniform joint strong
connectivity need not entail connectivity of any individual time slice.

## Main declarations

- `PaperLib.Digraph.jointInterval`, `PaperLib.Digraph.jointFrom`,
  `PaperLib.Digraph.jointInterval_le_iSup`, `PaperLib.Digraph.jointFrom_le_iSup`
- `PaperLib.Digraph.IsUniformlyJointlyStronglyConnected`,
  `PaperLib.Digraph.IsUniformlyJointlyQuasiStronglyConnected`,
  `PaperLib.Digraph.IsInfinitelyJointlyConnected`
- `PaperLib.Digraph.IsUniformlyJointlyStronglyConnected.isUniformlyJointlyQuasiStronglyConnected`,
  `PaperLib.Digraph.IsUniformlyJointlyStronglyConnected.isInfinitelyJointlyConnected_of_isSymmetric`
- `PaperLib.Digraph.exists_time_adj_of_isStronglyConnected_jointInterval`,
  `PaperLib.Digraph.exists_time_adj_of_preconnected_jointFrom`,
  `PaperLib.Digraph.exists_time_adj_of_isSymmetric_of_preconnected_jointFrom`,
  `PaperLib.Digraph.IsInfinitelyJointlyConnected.exists_time_adj`
- `PaperLib.Digraph.cycleStepFinThree`,
  `PaperLib.Digraph.isUniformlyJointlyStronglyConnected_cycleStepFinThree`

## References

- M. Cao, A. S. Morse, and B. D. O. Anderson, *Reaching a Consensus in a Dynamically Changing
  Environment: A Graphical Approach*, SIAM Journal on Control and Optimization (2008),
  `doi:10.1137/060657005`.
- Z. Li, G. Wen, Z. Duan, and W. Ren, *Designing Fully Distributed Consensus Protocols for Linear
  Multi-Agent Systems With Directed Graphs*, IEEE Transactions on Automatic Control (2014),
  `doi:10.1109/tac.2014.2350391`.
- J. Bang-Jensen and G. Gutin, *Classes of Directed Graphs*, Springer, Cham, 2018,
  `doi:10.1007/978-3-319-71840-8`.
- F. Harary, R. Z. Norman, and D. Cartwright, *Structural Models: An Introduction to the Theory of
  Directed Graphs*, John Wiley & Sons, New York, 1965.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open Relation _root_.Digraph

namespace PaperLib.Digraph

section JointIntervalAndFrom
variable {V W : Type*}

/-- The joint digraph of a sequence `G : ℕ → Digraph V` over the half-open time window `[k₁, k₂)`.
-/
@[expose] def jointInterval (G : ℕ → Digraph V) (k₁ k₂ : ℕ) : Digraph V where
  Adj u v := ∃ k : ℕ, k₁ ≤ k ∧ k < k₂ ∧ (G k).Adj u v

/-- Adjacency characterization for `PaperLib.Digraph.jointInterval`. -/
@[simp, grind =] theorem jointInterval_adj (G : ℕ → Digraph V) (k₁ k₂ : ℕ) (u v : V) :
    (jointInterval G k₁ k₂).Adj u v ↔ ∃ k : ℕ, k₁ ≤ k ∧ k < k₂ ∧ (G k).Adj u v := .rfl

/-- Over any nonempty interval `k₁ < k₂`, the joint digraph of a constant sequence equals `D`. -/
theorem jointInterval_const_of_lt (D : Digraph V) {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    jointInterval (fun _ ↦ D) k₁ k₂ = D := by
  ext u v
  simp only [jointInterval_adj]
  exact ⟨fun ⟨_, _, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨k₁, le_rfl, h, hadj⟩⟩

/-- Enlarging a time window increases the interval joint digraph. -/
theorem jointInterval_mono (G : ℕ → Digraph V) {k₁ k₁' k₂ k₂' : ℕ} (h₁ : k₁' ≤ k₁)
    (h₂ : k₂ ≤ k₂') : jointInterval G k₁ k₂ ≤ jointInterval G k₁' k₂' := by
  intro u v h
  obtain ⟨k, hk₁, hk₂, hadj⟩ := (jointInterval_adj G k₁ k₂ u v).mp h
  exact (jointInterval_adj G k₁' k₂' u v).mpr ⟨k, h₁.trans hk₁, hk₂.trans_le h₂, hadj⟩

/-- Every interval joint digraph is a spanning subdigraph of the global supremum `⨆ k, G k`. -/
theorem jointInterval_le_iSup (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    jointInterval G k₁ k₂ ≤ ⨆ k, G k := by
  intro u v h
  obtain ⟨k, _, _, hadj⟩ := (jointInterval_adj G k₁ k₂ u v).mp h
  exact iSup_adj.mpr ⟨k, hadj⟩

/-- Forming interval joint digraphs commutes with vertex-bijection pushforward `Digraph.mapEquiv`.
-/
theorem jointInterval_mapEquiv (G : ℕ → Digraph V) (e : V ≃ W) (k₁ k₂ : ℕ) :
    jointInterval (fun k ↦ (G k).mapEquiv e) k₁ k₂ = (jointInterval G k₁ k₂).mapEquiv e := by
  ext u v
  simp only [jointInterval_adj, mapEquiv_adj]

/-- Forming interval joint digraphs commutes with arc reversal `Digraph.reverse`. -/
@[simp] theorem jointInterval_reverse (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    jointInterval (fun k ↦ (G k).reverse) k₁ k₂ = (jointInterval G k₁ k₂).reverse := by
  ext u v
  simp only [jointInterval_adj, reverse_adj]

/-- The interval joint digraph `[k₁, k₂)` is symmetric whenever every snapshot `G k` with
`k₁ ≤ k < k₂` is symmetric. -/
theorem isSymmetric_jointInterval {G : ℕ → Digraph V} {k₁ k₂ : ℕ}
    (hG : ∀ k, k₁ ≤ k → k < k₂ → (G k).IsSymmetric) :
    (jointInterval G k₁ k₂).IsSymmetric := by
  intro u v h
  obtain ⟨k, hk₁, hk₂, hadj⟩ := (jointInterval_adj G k₁ k₂ u v).mp h
  exact (jointInterval_adj G k₁ k₂ v u).mpr ⟨k, hk₁, hk₂, hG k hk₁ hk₂ hadj⟩

/-- The tail joint digraph of a sequence `G : ℕ → Digraph V` from time `k₀` onward. -/
@[expose] def jointFrom (G : ℕ → Digraph V) (k₀ : ℕ) : Digraph V where
  Adj u v := ∃ k : ℕ, k₀ ≤ k ∧ (G k).Adj u v

/-- Adjacency characterization for `PaperLib.Digraph.jointFrom`. -/
@[simp, grind =] theorem jointFrom_adj (G : ℕ → Digraph V) (k₀ : ℕ) (u v : V) :
    (jointFrom G k₀).Adj u v ↔ ∃ k : ℕ, k₀ ≤ k ∧ (G k).Adj u v := .rfl

/-- Every finite interval joint digraph `[k₁, k₂)` is contained in the tail joint digraph
`jointFrom G k₁`. -/
theorem jointInterval_le_jointFrom (G : ℕ → Digraph V) (k₁ k₂ : ℕ) :
    jointInterval G k₁ k₂ ≤ jointFrom G k₁ := by
  intro u v h
  obtain ⟨k, hk₁, _, hadj⟩ := (jointInterval_adj G k₁ k₂ u v).mp h
  exact (jointFrom_adj G k₁ u v).mpr ⟨k, hk₁, hadj⟩

/-- Tail joint digraphs are antitone in the starting time `k₀`. -/
theorem jointFrom_anti (G : ℕ → Digraph V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    jointFrom G k₂ ≤ jointFrom G k₁ := by
  intro u v hv
  obtain ⟨k, hk₂, hadj⟩ := (jointFrom_adj G k₂ u v).mp hv
  exact (jointFrom_adj G k₁ u v).mpr ⟨k, h.trans hk₂, hadj⟩

/-- Every tail joint digraph is a spanning subdigraph of the global supremum `⨆ k, G k`. -/
theorem jointFrom_le_iSup (G : ℕ → Digraph V) (k₀ : ℕ) :
    jointFrom G k₀ ≤ ⨆ k, G k := by
  intro u v h
  obtain ⟨k, _, hadj⟩ := (jointFrom_adj G k₀ u v).mp h
  exact iSup_adj.mpr ⟨k, hadj⟩

/-- The tail joint digraph of a constant sequence equals `D`. -/
@[simp] theorem jointFrom_const (D : Digraph V) (k₀ : ℕ) :
    jointFrom (fun _ ↦ D) k₀ = D := by
  ext u v
  simp only [jointFrom_adj]
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨k₀, le_rfl, hadj⟩⟩

/-- Forming tail joint digraphs commutes with vertex-bijection pushforward `Digraph.mapEquiv`. -/
theorem jointFrom_mapEquiv (G : ℕ → Digraph V) (e : V ≃ W) (k₀ : ℕ) :
    jointFrom (fun k ↦ (G k).mapEquiv e) k₀ = (jointFrom G k₀).mapEquiv e := by
  ext u v
  simp only [jointFrom_adj, mapEquiv_adj]

/-- Forming tail joint digraphs commutes with arc reversal `Digraph.reverse`. -/
@[simp] theorem jointFrom_reverse (G : ℕ → Digraph V) (k₀ : ℕ) :
    jointFrom (fun k ↦ (G k).reverse) k₀ = (jointFrom G k₀).reverse := by
  ext u v
  simp only [jointFrom_adj, reverse_adj]

/-- The tail joint digraph from time `k₀` onward is symmetric whenever every snapshot `G k` with
`k₀ ≤ k` is symmetric. -/
theorem isSymmetric_jointFrom {G : ℕ → Digraph V} {k₀ : ℕ}
    (hG : ∀ k, k₀ ≤ k → (G k).IsSymmetric) :
    (jointFrom G k₀).IsSymmetric := by
  intro u v h
  obtain ⟨k, hk, hadj⟩ := (jointFrom_adj G k₀ u v).mp h
  exact (jointFrom_adj G k₀ v u).mpr ⟨k, hk, hG k hk hadj⟩

end JointIntervalAndFrom

section SwitchingConnectivity
variable {V W : Type*}

/-- A switching digraph sequence `G : ℕ → Digraph V` is uniformly jointly strongly connected if
there exists a uniform window length `T ≥ 1` such that `jointInterval G k (k + T)` is strongly
connected for every `k : ℕ`. -/
@[expose] def IsUniformlyJointlyStronglyConnected (G : ℕ → Digraph V) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ k : ℕ, (jointInterval G k (k + T)).IsStronglyConnected

/-- Characterization of `PaperLib.Digraph.IsUniformlyJointlyStronglyConnected` via existence of a
uniform strongly connected window length `T ≥ 1`. -/
@[grind =] theorem isUniformlyJointlyStronglyConnected_iff {G : ℕ → Digraph V} :
    IsUniformlyJointlyStronglyConnected G ↔
      ∃ T : ℕ, 1 ≤ T ∧ ∀ k : ℕ, (jointInterval G k (k + T)).IsStronglyConnected := .rfl

/-- A constant sequence `fun _ ↦ D` is uniformly jointly strongly connected if and only if `D` is
strongly connected. -/
@[simp] theorem isUniformlyJointlyStronglyConnected_const_iff {D : Digraph V} :
    IsUniformlyJointlyStronglyConnected (fun _ ↦ D) ↔ D.IsStronglyConnected := by
  rw [isUniformlyJointlyStronglyConnected_iff]
  refine ⟨fun ⟨T, hT, h⟩ ↦ ?_, fun h ↦ ⟨1, le_rfl, fun k ↦ ?_⟩⟩
  · have hk : 0 < 0 + T := by omega
    simpa only [jointInterval_const_of_lt D hk] using h 0
  · rw [jointInterval_const_of_lt D (Nat.lt_succ_self k)]
    exact h

/-- Vertex-bijection pushforward preserves and reflects uniform joint strong connectivity. -/
@[simp] theorem isUniformlyJointlyStronglyConnected_mapEquiv_iff {G : ℕ → Digraph V}
    (e : V ≃ W) :
    IsUniformlyJointlyStronglyConnected (fun k ↦ (G k).mapEquiv e) ↔
      IsUniformlyJointlyStronglyConnected G := by
  simp only [isUniformlyJointlyStronglyConnected_iff, jointInterval_mapEquiv,
    isStronglyConnected_mapEquiv_iff]

/-- Arc reversal preserves and reflects uniform joint strong connectivity. -/
@[simp] theorem isUniformlyJointlyStronglyConnected_reverse_iff {G : ℕ → Digraph V} :
    IsUniformlyJointlyStronglyConnected (fun k ↦ (G k).reverse) ↔
      IsUniformlyJointlyStronglyConnected G := by
  simp only [isUniformlyJointlyStronglyConnected_iff, jointInterval_reverse,
    isStronglyConnected_reverse_iff]

/-- A switching digraph sequence `G : ℕ → Digraph V` is uniformly jointly quasi-strongly connected
if there exists a uniform window length `T ≥ 1` such that `jointInterval G k (k + T)` is
quasi-strongly connected for every `k : ℕ`. -/
@[expose] def IsUniformlyJointlyQuasiStronglyConnected (G : ℕ → Digraph V) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ k : ℕ, (jointInterval G k (k + T)).IsQuasiStronglyConnected

/-- Characterization of `PaperLib.Digraph.IsUniformlyJointlyQuasiStronglyConnected` via existence
of a uniform quasi-strongly connected window length `T ≥ 1`. -/
@[grind =] theorem isUniformlyJointlyQuasiStronglyConnected_iff {G : ℕ → Digraph V} :
    IsUniformlyJointlyQuasiStronglyConnected G ↔
      ∃ T : ℕ, 1 ≤ T ∧ ∀ k : ℕ, (jointInterval G k (k + T)).IsQuasiStronglyConnected := .rfl

/-- A constant sequence `fun _ ↦ D` is uniformly jointly quasi-strongly connected if and only if
`D` is quasi-strongly connected. -/
@[simp] theorem isUniformlyJointlyQuasiStronglyConnected_const_iff {D : Digraph V} :
    IsUniformlyJointlyQuasiStronglyConnected (fun _ ↦ D) ↔ D.IsQuasiStronglyConnected := by
  rw [isUniformlyJointlyQuasiStronglyConnected_iff]
  refine ⟨fun ⟨T, hT, h⟩ ↦ ?_, fun h ↦ ⟨1, le_rfl, fun k ↦ ?_⟩⟩
  · have hk : 0 < 0 + T := by omega
    simpa only [jointInterval_const_of_lt D hk] using h 0
  · rw [jointInterval_const_of_lt D (Nat.lt_succ_self k)]
    exact h

/-- Vertex-bijection pushforward preserves and reflects uniform joint quasi-strong connectivity. -/
@[simp] theorem isUniformlyJointlyQuasiStronglyConnected_mapEquiv_iff {G : ℕ → Digraph V}
    (e : V ≃ W) :
    IsUniformlyJointlyQuasiStronglyConnected (fun k ↦ (G k).mapEquiv e) ↔
      IsUniformlyJointlyQuasiStronglyConnected G := by
  simp only [isUniformlyJointlyQuasiStronglyConnected_iff, jointInterval_mapEquiv,
    isQuasiStronglyConnected_mapEquiv_iff]

/-- On a nonempty vertex type, uniform joint strong connectivity implies uniform joint
quasi-strong connectivity. -/
theorem IsUniformlyJointlyStronglyConnected.isUniformlyJointlyQuasiStronglyConnected
    [Nonempty V] {G : ℕ → Digraph V} (h : IsUniformlyJointlyStronglyConnected G) :
    IsUniformlyJointlyQuasiStronglyConnected G :=
  let ⟨T, hT, hstrong⟩ := h
  ⟨T, hT, fun k ↦ (hstrong k).isQuasiStronglyConnected⟩

/-- A switching digraph sequence `G : ℕ → Digraph V` is infinitely jointly connected if every
snapshot `G k` is symmetric and every tail joint digraph `jointFrom G k` has a preconnected
inclusive underlying simple graph. -/
@[expose] def IsInfinitelyJointlyConnected (G : ℕ → Digraph V) : Prop :=
  (∀ k : ℕ, (G k).IsSymmetric) ∧ ∀ k : ℕ, (jointFrom G k).toSimpleGraphInclusive.Preconnected

/-- Characterization of `PaperLib.Digraph.IsInfinitelyJointlyConnected`. -/
@[grind =] theorem isInfinitelyJointlyConnected_iff {G : ℕ → Digraph V} :
    IsInfinitelyJointlyConnected G ↔
      (∀ k : ℕ, (G k).IsSymmetric) ∧
        ∀ k : ℕ, (jointFrom G k).toSimpleGraphInclusive.Preconnected := .rfl

/-- Every snapshot of an infinitely jointly connected sequence is symmetric. -/
theorem IsInfinitelyJointlyConnected.isSymmetric {G : ℕ → Digraph V}
    (h : IsInfinitelyJointlyConnected G) (k : ℕ) : (G k).IsSymmetric :=
  h.1 k

/-- Every tail joint digraph of an infinitely jointly connected sequence has a preconnected
inclusive underlying simple graph. -/
theorem IsInfinitelyJointlyConnected.preconnected_jointFrom {G : ℕ → Digraph V}
    (h : IsInfinitelyJointlyConnected G) (k : ℕ) :
    (jointFrom G k).toSimpleGraphInclusive.Preconnected :=
  h.2 k

/-- A constant sequence `fun _ ↦ D` is infinitely jointly connected if and only if `D` is symmetric
and `D.toSimpleGraphInclusive` is preconnected. -/
@[simp] theorem isInfinitelyJointlyConnected_const_iff {D : Digraph V} :
    IsInfinitelyJointlyConnected (fun _ ↦ D) ↔
      D.IsSymmetric ∧ D.toSimpleGraphInclusive.Preconnected := by
  simp only [isInfinitelyJointlyConnected_iff, jointFrom_const, forall_const]

/-- Vertex-bijection pushforward preserves and reflects infinite joint connectivity. -/
@[simp] theorem isInfinitelyJointlyConnected_mapEquiv_iff {G : ℕ → Digraph V} (e : V ≃ W) :
    IsInfinitelyJointlyConnected (fun k ↦ (G k).mapEquiv e) ↔
      IsInfinitelyJointlyConnected G := by
  simp only [isInfinitelyJointlyConnected_iff, isSymmetric_mapEquiv_iff, jointFrom_mapEquiv,
    preconnected_mapEquiv_iff]

/-- A uniformly jointly strongly connected sequence whose snapshots are symmetric is infinitely
jointly connected. -/
theorem IsUniformlyJointlyStronglyConnected.isInfinitelyJointlyConnected_of_isSymmetric
    {G : ℕ → Digraph V} (h : IsUniformlyJointlyStronglyConnected G)
    (hsymm : ∀ k, (G k).IsSymmetric) : IsInfinitelyJointlyConnected G := by
  obtain ⟨T, -, hstrong⟩ := h
  refine ⟨hsymm, fun k ↦ (hstrong k).preconnected.mono ?_⟩
  exact toSimpleGraphInclusive_mono (jointInterval_le_jointFrom G k (k + T))

end SwitchingConnectivity

section TimeCutCrossing
variable {V : Type*}

/-- **Finite-window cut expansion**: if `jointInterval G k₁ k₂` is strongly connected, then every
proper nonempty subset `S : Set V` has an outgoing arc `(u, v)` (`u ∈ S`, `v ∉ S`) in some
snapshot `G t` with `k₁ ≤ t < k₂`. -/
theorem exists_time_adj_of_isStronglyConnected_jointInterval {G : ℕ → Digraph V}
    {k₁ k₂ : ℕ} (h : (jointInterval G k₁ k₂).IsStronglyConnected) {S : Set V}
    (hne : S.Nonempty) (hnu : S ≠ Set.univ) :
    ∃ t, k₁ ≤ t ∧ t < k₂ ∧ ∃ u ∈ S, ∃ v ∉ S, (G t).Adj u v := by
  obtain ⟨u, hu, v, hv, hadj⟩ := h.exists_adj_mem_notMem hne hnu
  obtain ⟨t, ht₁, ht₂, hGt⟩ := (jointInterval_adj G k₁ k₂ u v).mp hadj
  exact ⟨t, ht₁, ht₂, u, hu, v, hv, hGt⟩

/-- **Tail-window cut expansion (weakly connected form)**: if
`(jointFrom G k₀).toSimpleGraphInclusive` is preconnected, then every proper nonempty subset
`S : Set V` has a time `t ≥ k₀` and endpoints `u ∈ S`, `v ∉ S` with `(G t).Adj u v` or
`(G t).Adj v u`. -/
theorem exists_time_adj_of_preconnected_jointFrom {G : ℕ → Digraph V} {k₀ : ℕ}
    (h : (jointFrom G k₀).toSimpleGraphInclusive.Preconnected) {S : Set V} (hne : S.Nonempty)
    (hnu : S ≠ Set.univ) :
    ∃ t, k₀ ≤ t ∧ ∃ u ∈ S, ∃ v ∉ S, (G t).Adj u v ∨ (G t).Adj v u := by
  obtain ⟨u, hu, v, hv, hadj⟩ := exists_adj_mem_notMem_of_preconnected h hne hnu
  rcases hadj with hadj | hadj
  · obtain ⟨t, ht, hGt⟩ := (jointFrom_adj G k₀ u v).mp hadj
    exact ⟨t, ht, u, hu, v, hv, .inl hGt⟩
  · obtain ⟨t, ht, hGt⟩ := (jointFrom_adj G k₀ v u).mp hadj
    exact ⟨t, ht, u, hu, v, hv, .inr hGt⟩

/-- **Tail-window cut expansion (symmetric form)**: if every snapshot `G k` from `k₀` onward is
symmetric and `(jointFrom G k₀).toSimpleGraphInclusive` is preconnected, then every proper
nonempty subset `S : Set V` has an outgoing arc `(u, v)` (`u ∈ S`, `v ∉ S`) in some snapshot
`G t` with `k₀ ≤ t`. -/
theorem exists_time_adj_of_isSymmetric_of_preconnected_jointFrom {G : ℕ → Digraph V} {k₀ : ℕ}
    (hsymm : ∀ k, k₀ ≤ k → (G k).IsSymmetric)
    (h : (jointFrom G k₀).toSimpleGraphInclusive.Preconnected) {S : Set V} (hne : S.Nonempty)
    (hnu : S ≠ Set.univ) : ∃ t, k₀ ≤ t ∧ ∃ u ∈ S, ∃ v ∉ S, (G t).Adj u v := by
  obtain ⟨u, hu, v, hv, hadj⟩ :=
    exists_adj_mem_notMem_of_isSymmetric_of_preconnected (isSymmetric_jointFrom hsymm) h hne hnu
  obtain ⟨t, ht, hGt⟩ := (jointFrom_adj G k₀ u v).mp hadj
  exact ⟨t, ht, u, hu, v, hv, hGt⟩

/-- In an infinitely jointly connected sequence `G`, for every starting time `k₀` and every proper
nonempty subset `S : Set V`, there exists a time `t ≥ k₀` at which an arc of `G t` leaves `S`. -/
theorem IsInfinitelyJointlyConnected.exists_time_adj {G : ℕ → Digraph V}
    (h : IsInfinitelyJointlyConnected G) (k₀ : ℕ) {S : Set V} (hne : S.Nonempty)
    (hnu : S ≠ Set.univ) : ∃ t, k₀ ≤ t ∧ ∃ u ∈ S, ∃ v ∉ S, (G t).Adj u v :=
  exists_time_adj_of_isSymmetric_of_preconnected_jointFrom
    (fun k _ ↦ h.isSymmetric k) (h.preconnected_jointFrom k₀) hne hnu

end TimeCutCrossing

section Witnesses

/-- Nontrivial positive (`⊤`) and negative (`⊥`) constant witnesses on `Fin 3` for all three
joint switching connectivity predicates. -/
theorem exists_fin_three_switching_positive_and_negative :
    (IsUniformlyJointlyStronglyConnected (fun _ ↦ (⊤ : Digraph (Fin 3))) ∧
      IsUniformlyJointlyQuasiStronglyConnected (fun _ ↦ (⊤ : Digraph (Fin 3))) ∧
      IsInfinitelyJointlyConnected (fun _ ↦ (⊤ : Digraph (Fin 3)))) ∧
      (¬ IsUniformlyJointlyStronglyConnected (fun _ ↦ (⊥ : Digraph (Fin 3))) ∧
        ¬ IsUniformlyJointlyQuasiStronglyConnected (fun _ ↦ (⊥ : Digraph (Fin 3))) ∧
        ¬ IsInfinitelyJointlyConnected (fun _ ↦ (⊥ : Digraph (Fin 3)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp
  · exact isUniformlyJointlyQuasiStronglyConnected_const_iff.mpr
      isStronglyConnected_top.isQuasiStronglyConnected
  · simp
  · simp [not_isStronglyConnected_bot_of_nontrivial]
  · simp [not_isQuasiStronglyConnected_bot_of_nontrivial]
  · simp [SimpleGraph.not_preconnected_bot]

/-- Strict separation witness on `Fin 3`: the constant out-star sequence is uniformly jointly
quasi-strongly connected yet neither uniformly jointly strongly connected nor infinitely jointly
connected. -/
theorem outStarFinThree_switching_separation :
    IsUniformlyJointlyQuasiStronglyConnected (fun _ ↦ outStarFinThree) ∧
      ¬ IsUniformlyJointlyStronglyConnected (fun _ ↦ outStarFinThree) ∧
      ¬ IsInfinitelyJointlyConnected (fun _ ↦ outStarFinThree) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using isQuasiStronglyConnected_outStarFinThree
  · simpa using not_isStronglyConnected_outStarFinThree
  · simp [not_isSymmetric_outStarFinThree]

/-- A 3-periodic sequence on `Fin 3` whose snapshot at time `k` contains only the single directed
arc `Fin.ofNat 3 k → Fin.ofNat 3 k + 1`. -/
@[expose] def cycleStepFinThree (k : ℕ) : Digraph (Fin 3) :=
  ofArcSet {(Fin.ofNat 3 k, Fin.ofNat 3 k + 1)}

/-- Adjacency characterization for `PaperLib.Digraph.cycleStepFinThree`. -/
@[simp, grind =] theorem cycleStepFinThree_adj (k : ℕ) (u v : Fin 3) :
    (cycleStepFinThree k).Adj u v ↔ u = Fin.ofNat 3 k ∧ v = Fin.ofNat 3 k + 1 := by
  simp [cycleStepFinThree, ofArcSet_adj, Prod.mk.injEq]

/-- Every individual snapshot of `cycleStepFinThree` fails to be weakly preconnected (since
`Fin.ofNat 3 k + 2` is isolated). -/
theorem not_preconnected_cycleStepFinThree (k : ℕ) :
    ¬ (cycleStepFinThree k).toSimpleGraphInclusive.Preconnected := by
  intro h
  have hne : Fin.ofNat 3 k + 2 ≠ Fin.ofNat 3 k := by simp
  obtain ⟨p⟩ := h (Fin.ofNat 3 k + 2) (Fin.ofNat 3 k)
  obtain ⟨w, hadj, -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
  rcases hadj.2 with hdir | hrev
  · rw [cycleStepFinThree_adj] at hdir
    exact hne hdir.1
  · rw [cycleStepFinThree_adj] at hrev
    have h21 : Fin.ofNat 3 k + 2 = Fin.ofNat 3 k + 1 := hrev.2
    simp at h21

/-- Every individual snapshot of `cycleStepFinThree` fails strong connectivity. -/
theorem not_isStronglyConnected_cycleStepFinThree (k : ℕ) :
    ¬ (cycleStepFinThree k).IsStronglyConnected :=
  fun h ↦ not_preconnected_cycleStepFinThree k h.preconnected

/-- Every individual snapshot of `cycleStepFinThree` fails quasi-strong connectivity. -/
theorem not_isQuasiStronglyConnected_cycleStepFinThree (k : ℕ) :
    ¬ (cycleStepFinThree k).IsQuasiStronglyConnected :=
  fun h ↦ not_preconnected_cycleStepFinThree k h.preconnected

/-- The non-constant 3-periodic sequence `cycleStepFinThree` is uniformly jointly strongly
connected with window length `T = 3`, even though no individual snapshot is even weakly
preconnected. -/
theorem isUniformlyJointlyStronglyConnected_cycleStepFinThree :
    IsUniformlyJointlyStronglyConnected cycleStepFinThree := by
  refine ⟨3, by decide, fun k ↦ ?_⟩
  rw [isStronglyConnected_iff_forall_reflTransGen]
  have hstep : ∀ x : Fin 3, (jointInterval cycleStepFinThree k (k + 3)).Adj x (x + 1) := by
    intro x
    let d : ℕ := (x - Fin.ofNat 3 k).val
    have hd : d < 3 := (x - Fin.ofNat 3 k).isLt
    have hx : Fin.ofNat 3 (k + d) = x := by
      rw [← Fin.ofNat_add, add_sub_cancel]
    refine (jointInterval_adj cycleStepFinThree k (k + 3) x (x + 1)).mpr
      ⟨k + d, Nat.le_add_right k d, Nat.add_lt_add_left hd k, ?_⟩
    rw [cycleStepFinThree_adj, hx]
    exact ⟨rfl, rfl⟩
  intro u v
  have hdelta : ∀ δ : Fin 3,
      ReflTransGen (jointInterval cycleStepFinThree k (k + 3)).Adj u (u + δ) := by
    intro δ
    fin_cases δ
    · simpa using ReflTransGen.refl
    · exact .single (hstep u)
    · change ReflTransGen _ u (u + (1 + 1))
      rw [← add_assoc]
      exact (ReflTransGen.single (hstep u)).tail (hstep (u + 1))
  simpa using hdelta (v - u)

end Witnesses

end PaperLib.Digraph
