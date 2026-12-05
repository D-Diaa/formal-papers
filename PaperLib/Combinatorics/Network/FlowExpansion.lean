module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import TauCeti.Combinatorics.Network.Decomposition

/-!
# Multicommodity Flow Congestion, Edge Expansion, and Multi-Way Flows

This module develops (under standard Lean axioms) multicommodity flow congestion and
edge-isoperimetric lower bounds on finite simple graphs, together with a calculus of multi-way
single-commodity flow (`MSF`) problems on explicit finite arrow families (`TauCeti.Assignment`):

1. **Multicommodity flows and the flow–expansion inequality**:
   unit-demand all-pairs multicommodity flows `SimpleGraph.IsMulticommodityFlow` on
   `G.toDigraph.AdjHom`, per-arc load `SimpleGraph.multicommodityArcLoad`, guarded maximum arc
   load `SimpleGraph.multicommodityMaxArcLoad`, normalized congestion
   `SimpleGraph.multicommodityCongestion`, and the flow–expansion inequality
   `SimpleGraph.one_div_two_mul_le_edgeIsoperimetric_of_isMulticommodityFlow` (`0 < ρ` and
   `1 / (2 * ρ) ≤ G.edgeIsoperimetric`).
2. **Multi-way single-commodity flows (`NetworkFlow.MSFProblem`, `NetworkFlow.IsMSF`)**:
   multi-way supply/demand problems `NetworkFlow.MSFProblem` with feasibility predicate
   `NetworkFlow.IsMSF`, four-region excess characterization `NetworkFlow.isMSF_iff_cases`, global
   surplus–demand balance `NetworkFlow.IsMSF.sum_surplus_eq_sum_demand`, sequential composition
   `NetworkFlow.MSFProblem.comp` / `NetworkFlow.IsMSF.add_of_comp`, finite superposition
   `NetworkFlow.MSFProblem.add` / `NetworkFlow.MSFProblem.finsetSum` / `NetworkFlow.IsMSF.add` /
   `NetworkFlow.IsMSF.sum`, net-supply/demand equivalence `NetworkFlow.MSFProblem.SameNet`, and
   mirror-image reversal `TauCeti.Assignment.symmRev` / `NetworkFlow.IsMSF.symmRev`.
3. **Matching transmission, embedding pushforward, and MSF-to-multicommodity decomposition**:
   uniform matching routing `NetworkFlow.matchingFlow` / `NetworkFlow.isMSF_matchingFlow`,
   simple-graph embedding pushforward `TauCeti.Assignment.pushforward` /
   `NetworkFlow.IsMSF.pushforward`, and path–cycle decomposition of a single-source unit-demand
   MSF into point-to-point commodity flows `NetworkFlow.IsMSF.exists_pointToPoint_le`, illustrated
   by explicit `Fin 3` and `Fin 4` witnesses.

## Main declarations

- `SimpleGraph.IsMulticommodityFlow`, `SimpleGraph.multicommodityArcLoad`,
  `SimpleGraph.maxArcLoad`, `SimpleGraph.multicommodityMaxArcLoad`,
  `SimpleGraph.multicommodityCongestion`,
  `SimpleGraph.one_div_two_mul_le_edgeIsoperimetric_of_isMulticommodityFlow`
- `NetworkFlow.MSFProblem`, `NetworkFlow.IsMSF`, `NetworkFlow.isMSF_iff_cases`,
  `NetworkFlow.IsMSF.sum_surplus_eq_sum_demand`, `NetworkFlow.MSFProblem.comp`,
  `NetworkFlow.IsMSF.add_of_comp`, `NetworkFlow.MSFProblem.add`, `NetworkFlow.MSFProblem.finsetSum`,
  `NetworkFlow.IsMSF.add`, `NetworkFlow.IsMSF.sum`, `NetworkFlow.MSFProblem.SameNet`,
  `NetworkFlow.IsMSF.congr_sameNet`
- `SimpleGraph.adjHomSymmEquiv`, `TauCeti.Assignment.symmRev`, `NetworkFlow.MSFProblem.rev`,
  `NetworkFlow.IsMSF.symmRev`, `SimpleGraph.maxArcLoad_symmRev`,
  `SimpleGraph.multicommodityMaxArcLoad_symmRev`
- `NetworkFlow.matchingFlow`, `NetworkFlow.isMSF_matchingFlow`,
  `TauCeti.Assignment.pushforward`, `NetworkFlow.MSFProblem.map`, `NetworkFlow.IsMSF.pushforward`,
  `SimpleGraph.maxArcLoad_pushforward_le`, `SimpleGraph.sum_pushforward_apply_le`,
  `NetworkFlow.IsMSF.exists_pointToPoint_le`
- `SimpleGraph.exists_isMulticommodityFlow_complete_fin_three`,
  `NetworkFlow.exists_msf_comp_witness_fin_four`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-- Helper exposing `DecidableRel G.toDigraph.Adj` from `[DecidableRel G.Adj]` within this
module without exporting an orphan instance or polluting `_root_`. -/
@[instance_reducible]
def instDecidableRelToDigraphAdjFlowExpansion {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel G.toDigraph.Adj :=
  fun u v ↦ ‹DecidableRel G.Adj› u v

end SimpleGraph

attribute [local instance] SimpleGraph.instDecidableRelToDigraphAdjFlowExpansion

/-! ### 1. Multicommodity flows, congestion, and the flow–expansion inequality -/

namespace SimpleGraph

section MulticommodityFlow
variable {V : Type*}

/-- An assignment family `f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ` is a unit-demand
all-pairs *multicommodity flow* on a finite simple graph `G` if every commodity flow `f s t` is
nonnegative and realizes excess `1` at `t`, `-1` at `s`, and `0` elsewhere (`0` everywhere when
`s = t`). -/
def IsMulticommodityFlow [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) : Prop :=
  let _ := Classical.decEq V
  (∀ s t, 0 ≤ f s t) ∧
    ∀ s t v : V,
      TauCeti.excessAt (f s t) v =
        (if v = t then (1 : ℝ) else 0) - (if v = s then (1 : ℝ) else 0)

lemma isMulticommodityFlow_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.IsMulticommodityFlow f =
      let _ := Classical.decEq V
      (∀ s t, 0 ≤ f s t) ∧
        ∀ s t v : V,
          TauCeti.excessAt (f s t) v =
            (if v = t then (1 : ℝ) else 0) - (if v = s then (1 : ℝ) else 0) := rfl

theorem isMulticommodityFlow_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.IsMulticommodityFlow f ↔
      (∀ s t, 0 ≤ f s t) ∧
        ∀ s t v : V,
          TauCeti.excessAt (f s t) v =
            (if v = t then (1 : ℝ) else 0) - (if v = s then (1 : ℝ) else 0) := by
  classical
  rw [isMulticommodityFlow_def]
  convert Iff.rfl

/-- Every commodity flow of a multicommodity flow is arrowwise nonnegative. -/
theorem IsMulticommodityFlow.nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : G.IsMulticommodityFlow f)
    (s t : V) : 0 ≤ f s t :=
  hf.1 s t

/-- Excess identity for a multicommodity flow using any decidable equality on vertices. -/
theorem IsMulticommodityFlow.excessAt_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ}
    (hf : G.IsMulticommodityFlow f) (s t v : V) :
    TauCeti.excessAt (f s t) v =
      (if v = t then (1 : ℝ) else 0) - (if v = s then (1 : ℝ) else 0) :=
  ((isMulticommodityFlow_iff G f).mp hf).2 s t v

/-- The total flow carried on an oriented arc `e` of `G` across all ordered commodities `(s, t)`.
-/
noncomputable def multicommodityArcLoad [Fintype V] (G : SimpleGraph V)
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) {u v : V}
    (e : G.toDigraph.AdjHom u v) : ℝ :=
  ∑ s : V, ∑ t : V, f s t e

lemma multicommodityArcLoad_def [Fintype V] (G : SimpleGraph V)
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) {u v : V}
    (e : G.toDigraph.AdjHom u v) :
    G.multicommodityArcLoad f e = ∑ s : V, ∑ t : V, f s t e := rfl

@[simp, grind =]
theorem multicommodityArcLoad_apply [Fintype V] (G : SimpleGraph V)
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) {u v : V}
    (e : G.toDigraph.AdjHom u v) :
    G.multicommodityArcLoad f e = ∑ s : V, ∑ t : V, f s t e := rfl

/-- Nonnegative commodity assignments produce nonnegative arc loads. -/
theorem multicommodityArcLoad_nonneg [Fintype V] {G : SimpleGraph V}
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : ∀ s t, 0 ≤ f s t)
    {u v : V} (e : G.toDigraph.AdjHom u v) : 0 ≤ G.multicommodityArcLoad f e :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ hf s t u v e

/-- The maximum value of a single real arrow assignment over all oriented arcs of `G`, guarded to
`0` when `G` has no arcs. -/
noncomputable def maxArcLoad [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : TauCeti.Assignment G.toDigraph.AdjHom ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Σ u v, G.toDigraph.AdjHom u v)).Nonempty then
    Finset.univ.sup' h fun a ↦ f a.2.2
  else 0

lemma maxArcLoad_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.maxArcLoad f =
      if h : (Finset.univ : Finset (Σ u v, G.toDigraph.AdjHom u v)).Nonempty then
        Finset.univ.sup' h fun a ↦ f a.2.2
      else 0 := rfl

/-- Every nonnegative assignment has nonnegative maximum arc load. -/
theorem maxArcLoad_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : 0 ≤ f) : 0 ≤ G.maxArcLoad f := by
  rw [maxArcLoad_def]
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact (hf a.1 a.2.1 a.2.2).trans
      (Finset.le_sup' (fun x : Σ u v, G.toDigraph.AdjHom u v ↦ f x.2.2) ha)
  · exact le_rfl

/-- Every arc value is bounded above by `G.maxArcLoad f`. -/
theorem apply_le_maxArcLoad [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : TauCeti.Assignment G.toDigraph.AdjHom ℝ) {u v : V} (e : G.toDigraph.AdjHom u v) :
    f e ≤ G.maxArcLoad f := by
  have hne : (Finset.univ : Finset (Σ x y, G.toDigraph.AdjHom x y)).Nonempty :=
    ⟨⟨u, v, e⟩, Finset.mem_univ _⟩
  rw [maxArcLoad_def]; split_ifs
  exact Finset.le_sup' (fun a : Σ x y, G.toDigraph.AdjHom x y ↦ f a.2.2)
    (Finset.mem_univ ⟨u, v, e⟩)

/-- Upper-bound characterization of `G.maxArcLoad f` for nonnegative assignments. -/
theorem maxArcLoad_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : 0 ≤ f) {M : ℝ} :
    G.maxArcLoad f ≤ M ↔ 0 ≤ M ∧ ∀ u v (e : G.toDigraph.AdjHom u v), f e ≤ M := by
  refine ⟨fun hM ↦ ⟨(maxArcLoad_nonneg hf).trans hM,
      fun u v e ↦ (apply_le_maxArcLoad f e).trans hM⟩, fun ⟨hM0, hle⟩ ↦ ?_⟩
  rw [maxArcLoad_def]
  split_ifs with h
  · exact Finset.sup'_le h _ fun a _ ↦ hle a.1 a.2.1 a.2.2
  · exact hM0

/-- The maximum aggregate arc load of a multicommodity flow `f` across all oriented arcs of `G`,
guarded to `0` when `G` has no arcs. -/
noncomputable def multicommodityMaxArcLoad [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) : ℝ :=
  G.maxArcLoad (fun _ _ e ↦ G.multicommodityArcLoad f e)

lemma multicommodityMaxArcLoad_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.multicommodityMaxArcLoad f =
      if h : (Finset.univ : Finset (Σ u v, G.toDigraph.AdjHom u v)).Nonempty then
        Finset.univ.sup' h fun a ↦ ∑ s : V, ∑ t : V, f s t a.2.2
      else 0 := rfl

theorem multicommodityMaxArcLoad_eq_maxArcLoad [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.multicommodityMaxArcLoad f = G.maxArcLoad (fun _ _ e ↦ G.multicommodityArcLoad f e) := rfl

/-- Nonnegative commodity assignments have nonnegative maximum arc load. -/
theorem multicommodityMaxArcLoad_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : ∀ s t, 0 ≤ f s t) :
    0 ≤ G.multicommodityMaxArcLoad f :=
  maxArcLoad_nonneg fun _ _ e ↦ multicommodityArcLoad_nonneg hf e

/-- Every arc load is bounded above by `G.multicommodityMaxArcLoad f`. -/
theorem multicommodityArcLoad_le_multicommodityMaxArcLoad [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) {u v : V}
    (e : G.toDigraph.AdjHom u v) :
    G.multicommodityArcLoad f e ≤ G.multicommodityMaxArcLoad f :=
  apply_le_maxArcLoad (fun _ _ e' ↦ G.multicommodityArcLoad f e') e

/-- Upper-bound characterization of `G.multicommodityMaxArcLoad f` for nonnegative flows. -/
theorem multicommodityMaxArcLoad_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : ∀ s t, 0 ≤ f s t) {M : ℝ} :
    G.multicommodityMaxArcLoad f ≤ M ↔
      0 ≤ M ∧ ∀ u v (e : G.toDigraph.AdjHom u v), G.multicommodityArcLoad f e ≤ M :=
  maxArcLoad_le_iff (fun _ _ e ↦ multicommodityArcLoad_nonneg hf e)

/-- Normalized multicommodity congestion `G.multicommodityMaxArcLoad f / |V|` (`0` when `V` is
empty). -/
noncomputable def multicommodityCongestion [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) : ℝ :=
  G.multicommodityMaxArcLoad f / (Fintype.card V : ℝ)

lemma multicommodityCongestion_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.multicommodityCongestion f = G.multicommodityMaxArcLoad f / (Fintype.card V : ℝ) := rfl

/-- Nonnegative commodity assignments have nonnegative congestion. -/
theorem multicommodityCongestion_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : ∀ s t, 0 ≤ f s t) :
    0 ≤ G.multicommodityCongestion f :=
  div_nonneg (multicommodityMaxArcLoad_nonneg hf) (Nat.cast_nonneg _)

/-- Every arc load is at most `G.multicommodityCongestion f * |V|`. -/
theorem multicommodityArcLoad_le_multicommodityCongestion_mul_card [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) {u v : V}
    (e : G.toDigraph.AdjHom u v) :
    G.multicommodityArcLoad f e ≤ G.multicommodityCongestion f * Fintype.card V := by
  have hpos : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  rw [multicommodityCongestion_def, div_mul_cancel₀ _ hpos]
  exact multicommodityArcLoad_le_multicommodityMaxArcLoad f e

/-- Upper-bound characterization of `G.multicommodityCongestion f` for nonnegative flows. -/
theorem multicommodityCongestion_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : ∀ s t, 0 ≤ f s t) {ρ : ℝ} :
    G.multicommodityCongestion f ≤ ρ ↔
      0 ≤ ρ ∧ ∀ u v (e : G.toDigraph.AdjHom u v),
        G.multicommodityArcLoad f e ≤ ρ * Fintype.card V := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp [multicommodityCongestion_def]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    rw [multicommodityCongestion_def, div_le_iff₀ hpos, multicommodityMaxArcLoad_le_iff hf]
    exact ⟨fun ⟨hρn, hle⟩ ↦ ⟨nonneg_of_mul_nonneg_left hρn hpos, hle⟩,
      fun ⟨hρ, hle⟩ ↦ ⟨mul_nonneg hρ hpos.le, hle⟩⟩

private lemma sum_card_adjHom_eq_outCutArcCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ u ∈ A, ∑ v ∈ Aᶜ, Fintype.card (G.toDigraph.AdjHom u v) =
      G.toDigraph.outCutArcCount A := by
  have hcard : ∀ u v : V, Fintype.card (G.toDigraph.AdjHom u v) =
      if G.toDigraph.Adj u v then 1 else 0 := fun u v ↦ by
    by_cases hadj : G.toDigraph.Adj u v
    · have : Unique (G.toDigraph.AdjHom u v) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.card_unique]; split_ifs; rfl
    · have : IsEmpty (G.toDigraph.AdjHom u v) := ⟨fun e ↦ hadj e.down⟩
      rw [Fintype.card_eq_zero]; split_ifs; rfl
  rw [Digraph.outCutArcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : (∑ u ∈ A, ∑ v ∈ Aᶜ, if G.toDigraph.Adj u v then 1 else 0) =
      ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∉ A ∧ G.toDigraph.Adj u v then 1 else 0 := by
    nth_rw 1 [← Finset.univ_inter A]
    rw [← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ A
    · simp only [hu, ↓reduceIte, true_and]
      nth_rw 1 [← Finset.univ_inter Aᶜ]
      rw [← Finset.sum_ite_mem]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ A <;> simp [hv]
    · simp [hu]
  rw [← h1]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hcard u v

/-- Cut-capacity bound for a multicommodity flow: for any `A : Finset V`,
`|A| * |Aᶜ| ≤ outCutArcCount(A) * (congestion(f) * |V|)`. -/
theorem IsMulticommodityFlow.card_mul_compl_le_outCutArcCount_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ}
    (hf : G.IsMulticommodityFlow f) (A : Finset V) :
    (A.card : ℝ) * (Aᶜ.card : ℝ) ≤
      (G.toDigraph.outCutArcCount A : ℝ) * (G.multicommodityCongestion f * Fintype.card V) := by
  have hcut : ∀ s ∈ A, ∀ t ∈ Aᶜ, (1 : ℝ) ≤ TauCeti.arrowSum (f s t) A Aᶜ := by
    intro s hs t ht
    have htA : t ∉ A := Finset.mem_compl.mp ht
    have hsum_ex : ∑ v ∈ A, TauCeti.excessAt (f s t) v = -1 := by
      simp_rw [hf.excessAt_eq s t, Finset.sum_sub_distrib]
      simp [htA, hs]
    rw [TauCeti.sum_excessAt_eq_arrowSum_sub (f s t) A] at hsum_ex
    have hback := TauCeti.arrowSum_nonneg (hf.nonneg s t) Aᶜ A
    linarith
  have hswap : (∑ s ∈ A, ∑ t ∈ Aᶜ, TauCeti.arrowSum (f s t) A Aᶜ) =
      ∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ e : G.toDigraph.AdjHom u v, ∑ s ∈ A, ∑ t ∈ Aᶜ, f s t e := by
    simp only [TauCeti.arrowSum_def]
    calc
      (∑ s ∈ A, ∑ t ∈ Aᶜ, ∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ e : G.toDigraph.AdjHom u v, f s t e)
          = ∑ s ∈ A, ∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ e : G.toDigraph.AdjHom u v, ∑ t ∈ Aᶜ, f s t e := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      _ = ∑ u ∈ A, ∑ s ∈ A, ∑ v ∈ Aᶜ, ∑ e : G.toDigraph.AdjHom u v, ∑ t ∈ Aᶜ, f s t e :=
        Finset.sum_comm
      _ = ∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ e : G.toDigraph.AdjHom u v, ∑ s ∈ A, ∑ t ∈ Aᶜ, f s t e := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  have harc : ∀ u ∈ A, ∀ v ∈ Aᶜ, ∀ e : G.toDigraph.AdjHom u v,
      ∑ s ∈ A, ∑ t ∈ Aᶜ, f s t e ≤ G.multicommodityCongestion f * Fintype.card V := by
    intro u _ v _ e
    calc
      ∑ s ∈ A, ∑ t ∈ Aᶜ, f s t e ≤ ∑ s ∈ A, ∑ t : V, f s t e :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun t _ _ ↦ hf.nonneg s t u v e
      _ ≤ ∑ s : V, ∑ t : V, f s t e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦
          Finset.sum_nonneg fun t _ ↦ hf.nonneg s t u v e
      _ ≤ G.multicommodityCongestion f * Fintype.card V :=
        multicommodityArcLoad_le_multicommodityCongestion_mul_card f e
  calc
    (A.card : ℝ) * (Aᶜ.card : ℝ) = ∑ _s ∈ A, ∑ _t ∈ Aᶜ, (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ A, ∑ t ∈ Aᶜ, TauCeti.arrowSum (f s t) A Aᶜ :=
      Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ hcut s hs t ht
    _ = ∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ e : G.toDigraph.AdjHom u v, ∑ s ∈ A, ∑ t ∈ Aᶜ, f s t e := hswap
    _ ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ _e : G.toDigraph.AdjHom u v,
          (G.multicommodityCongestion f * Fintype.card V) :=
      Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
        Finset.sum_le_sum fun e _ ↦ harc u hu v hv e
    _ = (∑ u ∈ A, ∑ v ∈ Aᶜ, (Fintype.card (G.toDigraph.AdjHom u v) : ℝ)) *
          (G.multicommodityCongestion f * Fintype.card V) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    _ = (G.toDigraph.outCutArcCount A : ℝ) * (G.multicommodityCongestion f * Fintype.card V) := by
      rw [← sum_card_adjHom_eq_outCutArcCount G A]; push_cast; rfl

/-- **Flow–expansion inequality**: any finite simple graph `G` on `|V| ≥ 2` vertices supporting
a unit-demand all-pairs multicommodity flow of congestion at most `ρ` satisfies `0 < ρ` and
`1 / (2 * ρ) ≤ G.edgeIsoperimetric`. -/
theorem one_div_two_mul_le_edgeIsoperimetric_of_isMulticommodityFlow [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} {ρ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hf : G.IsMulticommodityFlow f)
    (hρ : G.multicommodityCongestion f ≤ ρ) :
    0 < ρ ∧ 1 / (2 * ρ) ≤ G.edgeIsoperimetric := by
  classical
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hcong_pos : 0 < G.multicommodityCongestion f := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hcut := hf.card_mul_compl_le_outCutArcCount_mul {v₀}
    have hcompl_pos : 0 < ({v₀}ᶜ : Finset V).card := by
      rw [Finset.card_compl, Finset.card_singleton]; omega
    have hsing_pos : (0 : ℝ) < ({v₀} : Finset V).card := by simp
    have hprod_pos : (0 : ℝ) < (({v₀} : Finset V).card : ℝ) * (({v₀}ᶜ : Finset V).card : ℝ) :=
      mul_pos hsing_pos (Nat.cast_pos.mpr hcompl_pos)
    have hrhs_pos : (0 : ℝ) < (G.toDigraph.outCutArcCount {v₀} : ℝ) *
        (G.multicommodityCongestion f * Fintype.card V) := hprod_pos.trans_le hcut
    by_contra hle
    have hzero : G.multicommodityCongestion f = 0 :=
      le_antisymm (not_lt.mp hle) (multicommodityCongestion_nonneg hf.nonneg)
    rw [hzero, zero_mul, mul_zero] at hrhs_pos
    exact lt_irrefl (0 : ℝ) hrhs_pos
  have hρpos : 0 < ρ := hcong_pos.trans_le hρ
  refine ⟨hρpos, ?_⟩
  obtain ⟨A, hApos, hAhalf, hAeq⟩ := G.exists_finset_edgeIsoperimetric_eq hV
  rw [hAeq]
  have hcut_ρ : (A.card : ℝ) * (Aᶜ.card : ℝ) ≤
      (G.toDigraph.outCutArcCount A : ℝ) * (ρ * Fintype.card V) :=
    (hf.card_mul_compl_le_outCutArcCount_mul A).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ hVpos.le) (Nat.cast_nonneg _))
  have hcompl_real : (Fintype.card V : ℝ) ≤ 2 * (Aᶜ.card : ℝ) := by
    exact_mod_cast (by have := Finset.card_add_card_compl A; omega : Fintype.card V ≤ 2 * Aᶜ.card)
  have hAreal : (0 : ℝ) < A.card := Nat.cast_pos.mpr hApos
  have hchain : (A.card : ℝ) * Fintype.card V ≤
      2 * (G.toDigraph.outCutArcCount A : ℝ) * ρ * Fintype.card V := by
    calc
      (A.card : ℝ) * Fintype.card V ≤ (A.card : ℝ) * (2 * (Aᶜ.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcompl_real hAreal.le
      _ = 2 * ((A.card : ℝ) * (Aᶜ.card : ℝ)) := by ring
      _ ≤ 2 * ((G.toDigraph.outCutArcCount A : ℝ) * (ρ * Fintype.card V)) :=
        mul_le_mul_of_nonneg_left hcut_ρ zero_le_two
      _ = 2 * (G.toDigraph.outCutArcCount A : ℝ) * ρ * Fintype.card V := by ring
  have hmain := le_of_mul_le_mul_right hchain hVpos
  rw [div_le_div_iff₀ (by positivity) hAreal]
  linarith

end MulticommodityFlow

end SimpleGraph

/-! ### 2. Multi-way single-commodity flows (`MSFProblem` and `IsMSF`) -/

namespace NetworkFlow

open TauCeti

section MSFDefinitions
variable {V : Type*}

/-- A multi-way single-commodity flow problem on a vertex type `V`, specifying source vertices
`source`, target vertices `target`, source supplies `surplus`, and target demands `demand`. -/
@[ext]
structure MSFProblem (V : Type*) where
  /-- The finite set of source vertices. -/
  source : Finset V
  /-- The finite set of target vertices. -/
  target : Finset V
  /-- Surplus (supply) function on vertices; active on `source`. -/
  surplus : V → ℝ
  /-- Demand function on vertices; active on `target`. -/
  demand : V → ℝ

/-- An arrow assignment `f : Assignment Q ℝ` solves the multi-way single-commodity flow problem
`π : MSFProblem V` (`IsMSF f π`) if `f ≥ 0` and every vertex `v` has excess
`(if v ∈ π.target then π.demand v else 0) - (if v ∈ π.source then π.surplus v else 0)`. -/
def IsMSF [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (f : Assignment Q ℝ) (π : MSFProblem V) : Prop :=
  let _ := Classical.decEq V
  0 ≤ f ∧
    ∀ v : V,
      excessAt f v =
        (if v ∈ π.target then π.demand v else 0) - (if v ∈ π.source then π.surplus v else 0)

lemma isMSF_def [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (f : Assignment Q ℝ) (π : MSFProblem V) :
    IsMSF f π =
      let _ := Classical.decEq V
      0 ≤ f ∧
        ∀ v : V,
          excessAt f v =
            (if v ∈ π.target then π.demand v else 0) -
              (if v ∈ π.source then π.surplus v else 0) := rfl

theorem isMSF_iff [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (f : Assignment Q ℝ) (π : MSFProblem V) :
    IsMSF f π ↔
      0 ≤ f ∧
        ∀ v : V,
          excessAt f v =
            (if v ∈ π.target then π.demand v else 0) -
              (if v ∈ π.source then π.surplus v else 0) := by
  classical
  rw [isMSF_def]
  convert Iff.rfl

/-- Four-region characterization of `NetworkFlow.IsMSF` on `S \ T`, `T \ S`, `S ∩ T`, and
`(S ∪ T)ᶜ`. -/
theorem isMSF_iff_cases [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {f : Assignment Q ℝ} {π : MSFProblem V} :
    IsMSF f π ↔
      0 ≤ f ∧
        (∀ v ∈ π.source \ π.target, excessAt f v = -π.surplus v) ∧
        (∀ v ∈ π.target \ π.source, excessAt f v = π.demand v) ∧
        (∀ v ∈ π.source ∩ π.target, excessAt f v = π.demand v - π.surplus v) ∧
        (∀ v ∈ (π.source ∪ π.target)ᶜ, excessAt f v = 0) := by
  rw [isMSF_iff]
  refine and_congr_right fun _ ↦ ⟨fun hex ↦ ?_, fun ⟨h1, h2, h3, h4⟩ v ↦ ?_⟩
  · refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hv; simp [hex v, hs, ht]
    · obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp hv; simp [hex v, hs, ht]
    · obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hv; simp [hex v, hs, ht]
    · have hnot : v ∉ π.source ∧ v ∉ π.target := by
        simpa [Finset.mem_compl, Finset.mem_union, not_or] using hv
      simp [hex v, hnot.1, hnot.2]
  · by_cases hs : v ∈ π.source <;> by_cases ht : v ∈ π.target
    · simpa [hs, ht] using h3 v (Finset.mem_inter.mpr ⟨hs, ht⟩)
    · simpa [hs, ht] using h1 v (Finset.mem_sdiff.mpr ⟨hs, ht⟩)
    · simpa [hs, ht] using h2 v (Finset.mem_sdiff.mpr ⟨ht, hs⟩)
    · have hnot : v ∈ (π.source ∪ π.target)ᶜ := by simp [hs, ht]
      simpa [hs, ht] using h4 v hnot

/-- Any MSF solution is arrowwise nonnegative. -/
theorem IsMSF.nonneg [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {f : Assignment Q ℝ} {π : MSFProblem V} (hf : IsMSF f π) : 0 ≤ f :=
  hf.1

/-- Excess formula for an MSF solution using any decidable equality on vertices. -/
theorem IsMSF.excessAt_eq [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {f : Assignment Q ℝ} {π : MSFProblem V} (hf : IsMSF f π) (v : V) :
    excessAt f v =
      (if v ∈ π.target then π.demand v else 0) - (if v ∈ π.source then π.surplus v else 0) :=
  ((isMSF_iff f π).mp hf).2 v

/-- Global supply–demand conservation: if `IsMSF f π`, then total surplus equals total demand. -/
theorem IsMSF.sum_surplus_eq_sum_demand [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {f : Assignment Q ℝ} {π : MSFProblem V} (hf : IsMSF f π) :
    ∑ v ∈ π.source, π.surplus v = ∑ v ∈ π.target, π.demand v := by
  classical
  have hsum : ∑ v : V, excessAt f v = 0 := sum_excessAt f
  simp_rw [hf.excessAt_eq, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter] at hsum
  linarith

/-- Sequential composition of two MSF problems (`π₂` after `π₁`). -/
def MSFProblem.comp (π₂ π₁ : MSFProblem V) : MSFProblem V :=
  ⟨π₁.source, π₂.target, π₁.surplus, π₂.demand⟩

lemma MSFProblem.comp_def (π₂ π₁ : MSFProblem V) :
    π₂.comp π₁ = ⟨π₁.source, π₂.target, π₁.surplus, π₂.demand⟩ := rfl

@[simp, grind =] theorem MSFProblem.comp_source (π₂ π₁ : MSFProblem V) :
    (π₂.comp π₁).source = π₁.source := rfl

@[simp, grind =] theorem MSFProblem.comp_target (π₂ π₁ : MSFProblem V) :
    (π₂.comp π₁).target = π₂.target := rfl

@[simp, grind =] theorem MSFProblem.comp_surplus (π₂ π₁ : MSFProblem V) :
    (π₂.comp π₁).surplus = π₁.surplus := rfl

@[simp, grind =] theorem MSFProblem.comp_demand (π₂ π₁ : MSFProblem V) :
    (π₂.comp π₁).demand = π₂.demand := rfl

/-- Composition of MSF solutions: when `π₂.source = π₁.target` and `π₂.surplus` agrees with
`π₁.demand` on `π₁.target`, `f₁ + f₂` solves `π₂.comp π₁`. -/
theorem IsMSF.add_of_comp [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {f₁ f₂ : Assignment Q ℝ} {π₁ π₂ : MSFProblem V} (hf₁ : IsMSF f₁ π₁)
    (hf₂ : IsMSF f₂ π₂) (hsrc : π₂.source = π₁.target)
    (hbal : ∀ v ∈ π₁.target, π₂.surplus v = π₁.demand v) :
    IsMSF (f₁ + f₂) (π₂.comp π₁) := by
  classical
  refine (isMSF_iff (f₁ + f₂) (π₂.comp π₁)).mpr ⟨add_nonneg hf₁.nonneg hf₂.nonneg, fun v ↦ ?_⟩
  rw [excessAt_add, hf₁.excessAt_eq v, hf₂.excessAt_eq v]
  by_cases h1 : v ∈ π₁.source <;> by_cases h2 : v ∈ π₁.target <;>
    by_cases h3 : v ∈ π₂.target <;>
    simp [h1, h2, h3, hsrc, hbal] <;> ring

/-- Parallel superposition of two MSF problems. -/
def MSFProblem.add [DecidableEq V] (π₁ π₂ : MSFProblem V) : MSFProblem V where
  source := π₁.source ∪ π₂.source
  target := π₁.target ∪ π₂.target
  surplus v := (if v ∈ π₁.source then π₁.surplus v else 0) +
    (if v ∈ π₂.source then π₂.surplus v else 0)
  demand v := (if v ∈ π₁.target then π₁.demand v else 0) +
    (if v ∈ π₂.target then π₂.demand v else 0)

lemma MSFProblem.add_def [DecidableEq V] (π₁ π₂ : MSFProblem V) :
    π₁.add π₂ =
      ⟨π₁.source ∪ π₂.source, π₁.target ∪ π₂.target,
        fun v ↦ (if v ∈ π₁.source then π₁.surplus v else 0) +
          (if v ∈ π₂.source then π₂.surplus v else 0),
        fun v ↦ (if v ∈ π₁.target then π₁.demand v else 0) +
          (if v ∈ π₂.target then π₂.demand v else 0)⟩ := rfl

@[simp, grind =] theorem MSFProblem.add_source [DecidableEq V] (π₁ π₂ : MSFProblem V) :
    (π₁.add π₂).source = π₁.source ∪ π₂.source := rfl

@[simp, grind =] theorem MSFProblem.add_target [DecidableEq V] (π₁ π₂ : MSFProblem V) :
    (π₁.add π₂).target = π₁.target ∪ π₂.target := rfl

/-- Finite superposition of an indexed family of MSF problems over `s : Finset ι`. -/
def MSFProblem.finsetSum [DecidableEq V] {ι : Type*} (s : Finset ι) (π : ι → MSFProblem V) :
    MSFProblem V where
  source := s.biUnion fun i ↦ (π i).source
  target := s.biUnion fun i ↦ (π i).target
  surplus v := ∑ i ∈ s, if v ∈ (π i).source then (π i).surplus v else 0
  demand v := ∑ i ∈ s, if v ∈ (π i).target then (π i).demand v else 0

lemma MSFProblem.finsetSum_def [DecidableEq V] {ι : Type*} (s : Finset ι)
    (π : ι → MSFProblem V) :
    MSFProblem.finsetSum s π =
      ⟨s.biUnion fun i ↦ (π i).source, s.biUnion fun i ↦ (π i).target,
        fun v ↦ ∑ i ∈ s, if v ∈ (π i).source then (π i).surplus v else 0,
        fun v ↦ ∑ i ∈ s, if v ∈ (π i).target then (π i).demand v else 0⟩ := rfl

@[simp, grind =] theorem MSFProblem.finsetSum_source [DecidableEq V] {ι : Type*} (s : Finset ι)
    (π : ι → MSFProblem V) :
    (MSFProblem.finsetSum s π).source = s.biUnion fun i ↦ (π i).source := rfl

@[simp, grind =] theorem MSFProblem.finsetSum_target [DecidableEq V] {ι : Type*} (s : Finset ι)
    (π : ι → MSFProblem V) :
    (MSFProblem.finsetSum s π).target = s.biUnion fun i ↦ (π i).target := rfl

/-- Superposition of two MSF solutions. -/
theorem IsMSF.add [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {f₁ f₂ : Assignment Q ℝ} {π₁ π₂ : MSFProblem V} (hf₁ : IsMSF f₁ π₁)
    (hf₂ : IsMSF f₂ π₂) : IsMSF (f₁ + f₂) (π₁.add π₂) := by
  refine (isMSF_iff (f₁ + f₂) (π₁.add π₂)).mpr ⟨add_nonneg hf₁.nonneg hf₂.nonneg, fun v ↦ ?_⟩
  rw [excessAt_add, hf₁.excessAt_eq v, hf₂.excessAt_eq v]
  by_cases hs1 : v ∈ π₁.source <;> by_cases hs2 : v ∈ π₂.source <;>
    by_cases ht1 : v ∈ π₁.target <;> by_cases ht2 : v ∈ π₂.target <;>
    simp [MSFProblem.add, hs1, hs2, ht1, ht2] <;> ring

/-- Finite superposition of an indexed family of MSF solutions. -/
theorem IsMSF.sum [Fintype V] [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {ι : Type*} (s : Finset ι) (f : ι → Assignment Q ℝ) (π : ι → MSFProblem V)
    (hf : ∀ i ∈ s, IsMSF (f i) (π i)) :
    IsMSF (∑ i ∈ s, f i) (MSFProblem.finsetSum s π) := by
  refine (isMSF_iff (∑ i ∈ s, f i) (MSFProblem.finsetSum s π)).mpr ⟨?_, fun v ↦ ?_⟩
  · intro x y e
    simp only [Pi.zero_apply, Finset.sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ (hf i hi).nonneg x y e
  · have hlex : excessAt (∑ i ∈ s, f i) v = ∑ i ∈ s, excessAt (f i) v := by
      rw [← excessHom_apply, map_sum]
      simp only [Finset.sum_apply, excessHom_apply]
    have htgt : (if v ∈ (MSFProblem.finsetSum s π).target then
          (MSFProblem.finsetSum s π).demand v else 0) =
        ∑ i ∈ s, if v ∈ (π i).target then (π i).demand v else 0 := by
      by_cases h : v ∈ (MSFProblem.finsetSum s π).target
      · simp only [h, ↓reduceIte]; rfl
      · have h' : ∀ i ∈ s, v ∉ (π i).target := by
          simpa [MSFProblem.finsetSum_target, Finset.mem_biUnion] using h
        simp only [h, ↓reduceIte]
        exact (Finset.sum_eq_zero fun i hi ↦ by simp [h' i hi]).symm
    have hsrc : (if v ∈ (MSFProblem.finsetSum s π).source then
          (MSFProblem.finsetSum s π).surplus v else 0) =
        ∑ i ∈ s, if v ∈ (π i).source then (π i).surplus v else 0 := by
      by_cases h : v ∈ (MSFProblem.finsetSum s π).source
      · simp only [h, ↓reduceIte]; rfl
      · have h' : ∀ i ∈ s, v ∉ (π i).source := by
          simpa [MSFProblem.finsetSum_source, Finset.mem_biUnion] using h
        simp only [h, ↓reduceIte]
        exact (Finset.sum_eq_zero fun i hi ↦ by simp [h' i hi]).symm
    rw [hlex, htgt, hsrc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).excessAt_eq v

/-- Two MSF problems are *net-equivalent* (`SameNet`) if they induce the same effective surplus
and effective demand functions at every vertex. -/
def MSFProblem.SameNet (π₁ π₂ : MSFProblem V) : Prop :=
  let _ := Classical.decEq V
  (∀ v : V, (if v ∈ π₁.source then π₁.surplus v else 0) =
    (if v ∈ π₂.source then π₂.surplus v else 0)) ∧
  (∀ v : V, (if v ∈ π₁.target then π₁.demand v else 0) =
    (if v ∈ π₂.target then π₂.demand v else 0))

lemma MSFProblem.sameNet_def (π₁ π₂ : MSFProblem V) :
    π₁.SameNet π₂ =
      let _ := Classical.decEq V
      ((∀ v : V, (if v ∈ π₁.source then π₁.surplus v else 0) =
        (if v ∈ π₂.source then π₂.surplus v else 0)) ∧
      (∀ v : V, (if v ∈ π₁.target then π₁.demand v else 0) =
        (if v ∈ π₂.target then π₂.demand v else 0))) := rfl

theorem MSFProblem.sameNet_iff [DecidableEq V] (π₁ π₂ : MSFProblem V) :
    π₁.SameNet π₂ ↔
      (∀ v : V, (if v ∈ π₁.source then π₁.surplus v else 0) =
        (if v ∈ π₂.source then π₂.surplus v else 0)) ∧
      (∀ v : V, (if v ∈ π₁.target then π₁.demand v else 0) =
        (if v ∈ π₂.target then π₂.demand v else 0)) := by
  classical rw [sameNet_def]; convert Iff.rfl

theorem MSFProblem.SameNet.refl (π : MSFProblem V) : π.SameNet π := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem MSFProblem.SameNet.symm {π₁ π₂ : MSFProblem V} (h : π₁.SameNet π₂) : π₂.SameNet π₁ :=
  ⟨fun v ↦ (h.1 v).symm, fun v ↦ (h.2 v).symm⟩

theorem MSFProblem.SameNet.trans {π₁ π₂ π₃ : MSFProblem V} (h₁₂ : π₁.SameNet π₂)
    (h₂₃ : π₂.SameNet π₃) : π₁.SameNet π₃ :=
  ⟨fun v ↦ (h₁₂.1 v).trans (h₂₃.1 v), fun v ↦ (h₁₂.2 v).trans (h₂₃.2 v)⟩

/-- Net-equivalent MSF problems have the same solutions. -/
theorem IsMSF.congr_sameNet [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {f : Assignment Q ℝ} {π₁ π₂ : MSFProblem V} (hf : IsMSF f π₁) (h : π₁.SameNet π₂) :
    IsMSF f π₂ := by
  classical
  have h' := (MSFProblem.sameNet_iff π₁ π₂).mp h
  exact (isMSF_iff f π₂).mpr ⟨hf.nonneg, fun v ↦ by rw [hf.excessAt_eq v, h'.1 v, h'.2 v]⟩

theorem isMSF_iff_of_sameNet [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    {π₁ π₂ : MSFProblem V} (h : π₁.SameNet π₂) (f : Assignment Q ℝ) :
    IsMSF f π₁ ↔ IsMSF f π₂ :=
  ⟨fun hf ↦ hf.congr_sameNet h, fun hf ↦ hf.congr_sameNet h.symm⟩

end MSFDefinitions

end NetworkFlow

/-! ### 3. Mirror-image arc reversal symmetry -/

namespace SimpleGraph

/-- Canonical reversal equivalence `G.toDigraph.AdjHom u v ≃ G.toDigraph.AdjHom v u`. -/
def adjHomSymmEquiv {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.toDigraph.AdjHom u v ≃ G.toDigraph.AdjHom v u where
  toFun e := ⟨e.down.symm⟩
  invFun e := ⟨e.down.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SimpleGraph

namespace TauCeti.Assignment

section Symmetry
variable {V : Type*}

/-- Reverse every arc value of an assignment on `G.toDigraph.AdjHom`. -/
def symmRev {G : SimpleGraph V} {K : Type*}
    (f : Assignment G.toDigraph.AdjHom K) : Assignment G.toDigraph.AdjHom K :=
  fun _ _ e ↦ f ⟨e.down.symm⟩

lemma symmRev_def {G : SimpleGraph V} {K : Type*}
    (f : Assignment G.toDigraph.AdjHom K) :
    f.symmRev = fun _ _ e ↦ f ⟨e.down.symm⟩ := rfl

@[simp, grind =] theorem symmRev_apply {G : SimpleGraph V} {K : Type*}
    (f : Assignment G.toDigraph.AdjHom K) {u v : V} (e : G.toDigraph.AdjHom u v) :
    f.symmRev e = f ⟨e.down.symm⟩ := rfl

@[simp, grind =] theorem symmRev_symmRev {G : SimpleGraph V} {K : Type*}
    (f : Assignment G.toDigraph.AdjHom K) : f.symmRev.symmRev = f := rfl

theorem symmRev_nonneg {G : SimpleGraph V} {K : Type*} [Zero K] [LE K]
    {f : Assignment G.toDigraph.AdjHom K} (hf : 0 ≤ f) : 0 ≤ f.symmRev :=
  fun u v e ↦ hf v u ⟨e.down.symm⟩

@[simp] theorem symmRev_add {G : SimpleGraph V} {K : Type*} [Add K]
    (f g : Assignment G.toDigraph.AdjHom K) : (f + g).symmRev = f.symmRev + g.symmRev := rfl

/-- Reversing all arcs negates vertex excess at every vertex. -/
theorem excessAt_symmRev [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K : Type*} [AddCommGroup K]
    (f : Assignment G.toDigraph.AdjHom K) (v : V) :
    excessAt f.symmRev v = -excessAt f v := by
  simp only [excessAt_def, symmRev_apply]
  have h1 : (∑ w, ∑ e : G.toDigraph.AdjHom w v, f ⟨e.down.symm⟩) =
      ∑ w, ∑ e : G.toDigraph.AdjHom v w, f e :=
    Finset.sum_congr rfl fun w _ ↦ Fintype.sum_equiv (G.adjHomSymmEquiv w v) _ _ fun _ ↦ rfl
  have h2 : (∑ w, ∑ e : G.toDigraph.AdjHom v w, f ⟨e.down.symm⟩) =
      ∑ w, ∑ e : G.toDigraph.AdjHom w v, f e :=
    Finset.sum_congr rfl fun w _ ↦ Fintype.sum_equiv (G.adjHomSymmEquiv v w) _ _ fun _ ↦ rfl
  rw [h1, h2, neg_sub]

end Symmetry

end TauCeti.Assignment

namespace NetworkFlow

open TauCeti

section SymmetryMSF
variable {V : Type*}

/-- Mirror reversal of an `MSFProblem`, swapping `source`/`target` and `surplus`/`demand`. -/
def MSFProblem.rev (π : MSFProblem V) : MSFProblem V :=
  ⟨π.target, π.source, π.demand, π.surplus⟩

lemma MSFProblem.rev_def (π : MSFProblem V) :
    π.rev = ⟨π.target, π.source, π.demand, π.surplus⟩ := rfl

@[simp, grind =] theorem MSFProblem.rev_source (π : MSFProblem V) : π.rev.source = π.target := rfl

@[simp, grind =] theorem MSFProblem.rev_target (π : MSFProblem V) : π.rev.target = π.source := rfl

@[simp, grind =] theorem MSFProblem.rev_surplus (π : MSFProblem V) :
    π.rev.surplus = π.demand := rfl

@[simp, grind =] theorem MSFProblem.rev_demand (π : MSFProblem V) :
    π.rev.demand = π.surplus := rfl

@[simp] theorem MSFProblem.rev_rev (π : MSFProblem V) : π.rev.rev = π := rfl

/-- Mirror-image symmetry for MSF solutions: if `f` solves `π`, then `f.symmRev` solves
`π.rev`. -/
theorem IsMSF.symmRev [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : Assignment G.toDigraph.AdjHom ℝ}
    {π : MSFProblem V} (hf : IsMSF f π) : IsMSF f.symmRev π.rev := by
  classical
  refine (isMSF_iff f.symmRev π.rev).mpr ⟨Assignment.symmRev_nonneg hf.nonneg, fun v ↦ ?_⟩
  rw [Assignment.excessAt_symmRev, hf.excessAt_eq v, neg_sub]; rfl

end SymmetryMSF

end NetworkFlow

namespace SimpleGraph

section SymmRevLoad
variable {V : Type*}

/-- Mirror reversal preserves `maxArcLoad`. -/
@[simp]
theorem maxArcLoad_symmRev [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.maxArcLoad f.symmRev = G.maxArcLoad f := by
  rw [maxArcLoad_def, maxArcLoad_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le h _ fun a _ ↦ ?_
      exact (apply_le_maxArcLoad f ⟨a.2.2.down.symm⟩).trans_eq (by simp [maxArcLoad_def, h])
    · refine Finset.sup'_le h _ fun a _ ↦ ?_
      simpa [maxArcLoad_def, h] using apply_le_maxArcLoad f.symmRev ⟨a.2.2.down.symm⟩
  · rfl

/-- Reversing every arc of each commodity flow preserves `multicommodityMaxArcLoad`. -/
@[simp]
theorem multicommodityMaxArcLoad_symmRev [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ) :
    G.multicommodityMaxArcLoad (fun s t ↦ (f s t).symmRev) = G.multicommodityMaxArcLoad f := by
  rw [multicommodityMaxArcLoad_eq_maxArcLoad, multicommodityMaxArcLoad_eq_maxArcLoad]
  have heq : (fun u v (e : G.toDigraph.AdjHom u v) ↦
        G.multicommodityArcLoad (fun s t ↦ (f s t).symmRev) e) =
      TauCeti.Assignment.symmRev (fun _ _ e ↦ G.multicommodityArcLoad f e) := by
    funext u v e; simp [TauCeti.Assignment.symmRev_apply]
  rw [heq, maxArcLoad_symmRev]

/-- Swapping `(s, t)` and reversing arcs maps a multicommodity flow to a multicommodity flow
with identical congestion. -/
theorem IsMulticommodityFlow.symmRev [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → TauCeti.Assignment G.toDigraph.AdjHom ℝ} (hf : G.IsMulticommodityFlow f) :
    G.IsMulticommodityFlow (fun s t ↦ (f t s).symmRev) ∧
      G.multicommodityCongestion (fun s t ↦ (f t s).symmRev) = G.multicommodityCongestion f := by
  classical
  constructor
  · refine (isMulticommodityFlow_iff G _).mpr ⟨fun s t ↦
      TauCeti.Assignment.symmRev_nonneg (hf.nonneg t s), fun s t v ↦ ?_⟩
    rw [TauCeti.Assignment.excessAt_symmRev, hf.excessAt_eq t s v, neg_sub]
  · simp only [multicommodityCongestion_def]
    congr 1
    have hcomm : (fun u v (e : G.toDigraph.AdjHom u v) ↦
          G.multicommodityArcLoad (fun s t ↦ (f t s).symmRev) e) =
        TauCeti.Assignment.symmRev (fun _ _ e ↦ G.multicommodityArcLoad f e) := by
      funext u v e; simp only [multicommodityArcLoad_def, TauCeti.Assignment.symmRev_apply]
      exact Finset.sum_comm
    rw [multicommodityMaxArcLoad_eq_maxArcLoad, hcomm, maxArcLoad_symmRev,
      multicommodityMaxArcLoad_eq_maxArcLoad]

end SymmRevLoad

end SimpleGraph

/-! ### 4. Matching transmission flows and embedding pushforwards -/

namespace NetworkFlow
open TauCeti

section MatchingFlow
variable {V : Type*}

/-- Route uniform flow `w` across every directed pair `(u, v) ∈ M` in `G.toDigraph.AdjHom` and
`0` elsewhere. -/
noncomputable def matchingFlow (G : SimpleGraph V) (M : Finset (V × V)) (w : ℝ) :
    Assignment G.toDigraph.AdjHom ℝ :=
  let _ := Classical.decEq V
  fun u v _ ↦ if (u, v) ∈ M then w else 0

lemma matchingFlow_def (G : SimpleGraph V) (M : Finset (V × V)) (w : ℝ) :
    matchingFlow G M w =
      let _ := Classical.decEq V
      fun u v _ ↦ if (u, v) ∈ M then w else 0 := rfl

@[simp, grind =]
theorem matchingFlow_apply [DecidableEq V] (G : SimpleGraph V) (M : Finset (V × V)) (w : ℝ)
    {u v : V} (e : G.toDigraph.AdjHom u v) :
    matchingFlow G M w e = if (u, v) ∈ M then w else 0 := by
  classical rw [matchingFlow_def]; convert rfl

theorem matchingFlow_apply_eq_zero_or (G : SimpleGraph V) (M : Finset (V × V)) (w : ℝ)
    {u v : V} (e : G.toDigraph.AdjHom u v) :
    matchingFlow G M w e = 0 ∨ matchingFlow G M w e = w := by
  classical rw [matchingFlow_apply]; split_ifs <;> simp

theorem matchingFlow_nonneg (G : SimpleGraph V) (M : Finset (V × V)) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ matchingFlow G M w := by
  classical intro u v e; rw [matchingFlow_apply]; split_ifs <;> [exact hw; exact le_rfl]

theorem matchingFlow_apply_le (G : SimpleGraph V) (M : Finset (V × V)) {w : ℝ} (hw : 0 ≤ w)
    {u v : V} (e : G.toDigraph.AdjHom u v) : matchingFlow G M w e ≤ w := by
  classical rw [matchingFlow_apply]; split_ifs <;> [exact le_rfl; exact hw]

/-- A directed matching `M` in `G` (adjacent pairs with injective first and second projections)
supports an MSF flow of uniform weight `w ≥ 0` from `M.image Prod.fst` to `M.image Prod.snd`. -/
theorem isMSF_matchingFlow [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Finset (V × V)}
    (hM : ∀ p ∈ M, G.Adj p.1 p.2)
    (hfst : Set.InjOn Prod.fst (M : Set (V × V)))
    (hsnd : Set.InjOn Prod.snd (M : Set (V × V))) {w : ℝ} (hw : 0 ≤ w) :
    IsMSF (matchingFlow G M w) ⟨M.image Prod.fst, M.image Prod.snd, fun _ ↦ w, fun _ ↦ w⟩ := by
  refine (isMSF_iff _ _).mpr ⟨matchingFlow_nonneg G M hw, fun v ↦ ?_⟩
  have harc : ∀ u x : V,
      (∑ e : G.toDigraph.AdjHom u x, matchingFlow G M w e) = if (u, x) ∈ M then w else 0 := by
    intro u x
    by_cases hux : (u, x) ∈ M
    · have hadj : G.toDigraph.Adj u x := hM (u, x) hux
      let _ : Unique (G.toDigraph.AdjHom u x) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique, matchingFlow_apply]
    · simp [matchingFlow_apply, hux]
  have hin : (∑ u : V, ∑ e : G.toDigraph.AdjHom u v, matchingFlow G M w e) =
      if v ∈ M.image Prod.snd then w else 0 := by
    simp_rw [harc]
    by_cases hv : v ∈ M.image Prod.snd
    · obtain ⟨p, hpM, hpv⟩ := Finset.mem_image.mp hv
      have huniq : ∀ u : V, u ≠ p.1 → (if (u, v) ∈ M then w else 0) = 0 := fun u hne ↦ by
        split_ifs with huv
        · exact False.elim (hne (congrArg Prod.fst (hsnd huv hpM hpv.symm)))
        · rfl
      rw [Finset.sum_eq_single p.1 (fun u _ hne ↦ huniq u hne) (by simp)]
      have hp' : (p.1, v) ∈ M := by rw [← hpv]; exact hpM
      simp [hp', hv]
    · simp only [hv, ↓reduceIte]
      exact Finset.sum_eq_zero fun u _ ↦ by
        split_ifs with huv
        · exact False.elim (hv (Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩))
        · rfl
  have hout : (∑ x : V, ∑ e : G.toDigraph.AdjHom v x, matchingFlow G M w e) =
      if v ∈ M.image Prod.fst then w else 0 := by
    simp_rw [harc]
    by_cases hv : v ∈ M.image Prod.fst
    · obtain ⟨p, hpM, hpv⟩ := Finset.mem_image.mp hv
      have huniq : ∀ x : V, x ≠ p.2 → (if (v, x) ∈ M then w else 0) = 0 := fun x hne ↦ by
        split_ifs with hvx
        · exact False.elim (hne (congrArg Prod.snd (hfst hvx hpM hpv.symm)))
        · rfl
      rw [Finset.sum_eq_single p.2 (fun x _ hne ↦ huniq x hne) (by simp)]
      have hp' : (v, p.2) ∈ M := by rw [← hpv]; exact hpM
      simp [hp', hv]
    · simp only [hv, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with hvx
        · exact False.elim (hv (Finset.mem_image.mpr ⟨(v, x), hvx, rfl⟩))
        · rfl
  rw [excessAt_def, hin, hout]

end MatchingFlow
end NetworkFlow

namespace TauCeti.Assignment

section EmbeddingPushforward
variable {W V : Type*}

/-- Push an arrow assignment on `H.toDigraph.AdjHom` forward along a graph embedding
`φ : H ↪g G`, extending by zero outside `Set.range φ`. -/
noncomputable def pushforward {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) : Assignment G.toDigraph.AdjHom K :=
  fun u v e ↦
    let _ := Classical.dec (u ∈ Set.range φ)
    let _ := Classical.dec (v ∈ Set.range φ)
    if hu : u ∈ Set.range φ then
      if hv : v ∈ Set.range φ then
        f ⟨φ.map_adj_iff.mp (hu.choose_spec.symm ▸ hv.choose_spec.symm ▸ e.down)⟩
      else 0
    else 0

lemma pushforward_def {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) :
    f.pushforward φ =
      (fun u v e ↦
        let _ := Classical.dec (u ∈ Set.range φ)
        let _ := Classical.dec (v ∈ Set.range φ)
        if hu : u ∈ Set.range φ then
          if hv : v ∈ Set.range φ then
            f ⟨φ.map_adj_iff.mp (hu.choose_spec.symm ▸ hv.choose_spec.symm ▸ e.down)⟩
          else 0
        else 0) := rfl

private lemma congr_adjHom {K : Type*} {H : SimpleGraph W}
    (f : Assignment H.toDigraph.AdjHom K) {a a' b b' : W} (ha : a = a') (hb : b = b')
    (e : H.toDigraph.AdjHom a b) (e' : H.toDigraph.AdjHom a' b') : f e = f e' := by
  subst ha hb; rcases e with ⟨h1⟩; rcases e' with ⟨h2⟩; rfl

theorem pushforward_apply_mem_range {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) {a b : W} (e : G.toDigraph.AdjHom (φ a) (φ b)) :
    f.pushforward φ e = f ⟨φ.map_adj_iff.mp e.down⟩ := by
  classical
  have ha : φ a ∈ Set.range φ := ⟨a, rfl⟩
  have hb : φ b ∈ Set.range φ := ⟨b, rfl⟩
  rw [pushforward_def]
  change (if hu : φ a ∈ Set.range φ then if hv : φ b ∈ Set.range φ then _ else 0 else 0) = _
  split_ifs
  exact congr_adjHom f (φ.injective ‹φ a ∈ Set.range φ›.choose_spec)
    (φ.injective ‹φ b ∈ Set.range φ›.choose_spec) _ _

theorem pushforward_apply_map {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) {a b : W} (e : H.toDigraph.AdjHom a b) :
    f.pushforward φ ⟨φ.map_adj_iff.mpr e.down⟩ = f e := by
  rw [pushforward_apply_mem_range]

theorem pushforward_apply_of_notMem_range_left {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) {u v : V} (hu : u ∉ Set.range φ)
    (e : G.toDigraph.AdjHom u v) : f.pushforward φ e = 0 := by
  classical
  rw [pushforward_def]
  change (if hu' : u ∈ Set.range φ then if _ : v ∈ Set.range φ then _ else 0 else 0) = 0
  split_ifs; rfl

theorem pushforward_apply_of_notMem_range_right {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) {u v : V} (hv : v ∉ Set.range φ)
    (e : G.toDigraph.AdjHom u v) : f.pushforward φ e = 0 := by
  classical
  rw [pushforward_def]
  change (if hu : u ∈ Set.range φ then if hv' : v ∈ Set.range φ then _ else 0 else 0) = 0
  split_ifs <;> rfl

theorem pushforward_nonneg {K : Type*} [Zero K] [Preorder K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    {f : Assignment H.toDigraph.AdjHom K} (hf : 0 ≤ f) : 0 ≤ f.pushforward φ := by
  intro u v e
  by_cases hu : u ∈ Set.range φ
  · by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
      rw [pushforward_apply_mem_range]; exact hf a b _
    · rw [pushforward_apply_of_notMem_range_right φ f hv e]; simp only [Pi.zero_apply, le_refl]
  · rw [pushforward_apply_of_notMem_range_left φ f hu e]; simp only [Pi.zero_apply, le_refl]

theorem pushforward_mono {K : Type*} [Zero K] [Preorder K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    {f g : Assignment H.toDigraph.AdjHom K} (h : f ≤ g) :
    f.pushforward φ ≤ g.pushforward φ := by
  intro u v e
  by_cases hu : u ∈ Set.range φ
  · by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
      simp only [pushforward_apply_mem_range]; exact h a b _
    · simp only [pushforward_apply_of_notMem_range_right φ _ hv e, le_refl]
  · simp only [pushforward_apply_of_notMem_range_left φ _ hu e, le_refl]

@[simp]
theorem pushforward_zero {K : Type*} [Zero K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G) :
    (0 : Assignment H.toDigraph.AdjHom K).pushforward φ = 0 := by
  funext u v e
  by_cases hu : u ∈ Set.range φ
  · by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; rw [pushforward_apply_mem_range]; rfl
    · rw [pushforward_apply_of_notMem_range_right φ _ hv e]; rfl
  · rw [pushforward_apply_of_notMem_range_left φ _ hu e]; rfl

@[simp]
theorem pushforward_add {K : Type*} [AddZeroClass K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f g : Assignment H.toDigraph.AdjHom K) :
    (f + g).pushforward φ = f.pushforward φ + g.pushforward φ := by
  funext u v e
  by_cases hu : u ∈ Set.range φ
  · by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; simp [pushforward_apply_mem_range]
    · simp [pushforward_apply_of_notMem_range_right φ _ hv e]
  · simp [pushforward_apply_of_notMem_range_left φ _ hu e]

theorem pushforward_sum {K : Type*} [AddCommMonoid K] {ι : Type*} (s : Finset ι)
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (f : ι → Assignment H.toDigraph.AdjHom K) :
    (∑ i ∈ s, f i).pushforward φ = ∑ i ∈ s, (f i).pushforward φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pushforward_add, ih]

/-- Arc-level upper-bound preservation under embedding pushforward. -/
theorem pushforward_apply_le {K : Type*} [Zero K] [Preorder K]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    {f : Assignment H.toDigraph.AdjHom K} {M : K} (hM : 0 ≤ M)
    (hf : ∀ a b (e' : H.toDigraph.AdjHom a b), f e' ≤ M) {u v : V}
    (e : G.toDigraph.AdjHom u v) : f.pushforward φ e ≤ M := by
  by_cases hu : u ∈ Set.range φ
  · by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
      rw [pushforward_apply_mem_range]; exact hf a b _
    · rw [pushforward_apply_of_notMem_range_right φ _ hv e]; exact hM
  · rw [pushforward_apply_of_notMem_range_left φ _ hu e]; exact hM

private def adjHomEquivOfEmbedding {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G)
    (a b : W) : G.toDigraph.AdjHom (φ a) (φ b) ≃ H.toDigraph.AdjHom a b where
  toFun e := ⟨φ.map_adj_iff.mp e.down⟩
  invFun e := ⟨φ.map_adj_iff.mpr e.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_comp_embedding_of_zero_off_range [Fintype W] [Fintype V] {K : Type*}
    [AddCommMonoid K] (φ : W ↪ V) (g : V → K) (hg : ∀ v, v ∉ Set.range φ → g v = 0) :
    ∑ v : V, g v = ∑ a : W, g (φ a) := by
  classical
  have hsub : (∑ v : V, g v) = ∑ v ∈ Finset.univ.image φ, g v :=
    (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦
      hg v fun ⟨a, ha⟩ ↦ hv (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)).symm
  rw [hsub, Finset.sum_image fun a _ b _ hab ↦ φ.injective hab]

/-- Pushforward preserves vertex excess on the image of `φ`. -/
theorem excessAt_pushforward_apply [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    {K : Type*} [AddCommGroup K] (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) (a : W) :
    excessAt (f.pushforward φ) (φ a) = excessAt f a := by
  have hin : (∑ u : V, ∑ e : G.toDigraph.AdjHom u (φ a), f.pushforward φ e) =
      ∑ b : W, ∑ e : H.toDigraph.AdjHom b a, f e := by
    rw [sum_comp_embedding_of_zero_off_range φ.toEmbedding _ fun u hu ↦
      Finset.sum_eq_zero fun e _ ↦ pushforward_apply_of_notMem_range_left φ f hu e]
    exact Finset.sum_congr rfl fun b _ ↦ Fintype.sum_equiv (adjHomEquivOfEmbedding φ b a) _ _
      fun e ↦ pushforward_apply_mem_range φ f e
  have hout : (∑ v : V, ∑ e : G.toDigraph.AdjHom (φ a) v, f.pushforward φ e) =
      ∑ b : W, ∑ e : H.toDigraph.AdjHom a b, f e := by
    rw [sum_comp_embedding_of_zero_off_range φ.toEmbedding _ fun v hv ↦
      Finset.sum_eq_zero fun e _ ↦ pushforward_apply_of_notMem_range_right φ f hv e]
    exact Finset.sum_congr rfl fun b _ ↦ Fintype.sum_equiv (adjHomEquivOfEmbedding φ a b) _ _
      fun e ↦ pushforward_apply_mem_range φ f e
  rw [excessAt_def, hin, hout, excessAt_def]

/-- Pushforward has zero excess at every vertex outside `Set.range φ`. -/
theorem excessAt_pushforward_of_notMem_range [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Type*} [AddCommGroup K] (φ : H ↪g G)
    (f : Assignment H.toDigraph.AdjHom K) {v : V} (hv : v ∉ Set.range φ) :
    excessAt (f.pushforward φ) v = 0 := by
  have hin : (∑ u : V, ∑ e : G.toDigraph.AdjHom u v, f.pushforward φ e) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦
      pushforward_apply_of_notMem_range_right φ f hv e
  have hout : (∑ w : V, ∑ e : G.toDigraph.AdjHom v w, f.pushforward φ e) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦
      pushforward_apply_of_notMem_range_left φ f hv e
  rw [excessAt_def, hin, hout, sub_zero]

end EmbeddingPushforward
end TauCeti.Assignment

namespace NetworkFlow
open TauCeti

section EmbeddingMap
variable {W V : Type*}

/-- Transport an `MSFProblem` forward along an injective map `φ : W ↪ V`, extending supplies and
demands by zero outside `Set.range φ`. -/
noncomputable def MSFProblem.map (φ : W ↪ V) (π : MSFProblem W) : MSFProblem V where
  source := π.source.map φ
  target := π.target.map φ
  surplus v :=
    let _ := Classical.dec (v ∈ Set.range φ)
    if hv : v ∈ Set.range φ then π.surplus hv.choose else 0
  demand v :=
    let _ := Classical.dec (v ∈ Set.range φ)
    if hv : v ∈ Set.range φ then π.demand hv.choose else 0

lemma MSFProblem.map_def (φ : W ↪ V) (π : MSFProblem W) :
    π.map φ =
      ⟨π.source.map φ, π.target.map φ,
        fun v ↦
          let _ := Classical.dec (v ∈ Set.range φ)
          if hv : v ∈ Set.range φ then π.surplus hv.choose else 0,
        fun v ↦
          let _ := Classical.dec (v ∈ Set.range φ)
          if hv : v ∈ Set.range φ then π.demand hv.choose else 0⟩ := rfl

@[simp, grind =] theorem MSFProblem.map_source (φ : W ↪ V) (π : MSFProblem W) :
    (π.map φ).source = π.source.map φ := rfl

@[simp, grind =] theorem MSFProblem.map_target (φ : W ↪ V) (π : MSFProblem W) :
    (π.map φ).target = π.target.map φ := rfl

@[simp]
theorem MSFProblem.map_surplus_apply (φ : W ↪ V) (π : MSFProblem W) (a : W) :
    (π.map φ).surplus (φ a) = π.surplus a := by
  classical
  have ha : φ a ∈ Set.range φ := ⟨a, rfl⟩
  change (if h : φ a ∈ Set.range φ then π.surplus h.choose else 0) = π.surplus a
  split_ifs
  rw [φ.injective ‹φ a ∈ Set.range φ›.choose_spec]

@[simp]
theorem MSFProblem.map_demand_apply (φ : W ↪ V) (π : MSFProblem W) (a : W) :
    (π.map φ).demand (φ a) = π.demand a := by
  classical
  have ha : φ a ∈ Set.range φ := ⟨a, rfl⟩
  change (if h : φ a ∈ Set.range φ then π.demand h.choose else 0) = π.demand a
  split_ifs
  rw [φ.injective ‹φ a ∈ Set.range φ›.choose_spec]

/-- Pushforward along a graph embedding `φ : H ↪g G` maps any solution of `π` to a solution
of `π.map φ.toEmbedding`. -/
theorem IsMSF.pushforward [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (φ : H ↪g G) {f : Assignment H.toDigraph.AdjHom ℝ} {π : MSFProblem W}
    (hf : IsMSF f π) : IsMSF (f.pushforward φ) (π.map φ.toEmbedding) := by
  classical
  refine (isMSF_iff _ _).mpr ⟨Assignment.pushforward_nonneg φ hf.nonneg, fun v ↦ ?_⟩
  by_cases hv : v ∈ Set.range φ
  · obtain ⟨a, rfl⟩ := hv
    have hs' : φ a ∈ (π.map φ.toEmbedding).source ↔ a ∈ π.source := by simp
    have ht' : φ a ∈ (π.map φ.toEmbedding).target ↔ a ∈ π.target := by simp
    have hsurp : (π.map φ.toEmbedding).surplus (φ a) = π.surplus a :=
      MSFProblem.map_surplus_apply φ.toEmbedding π a
    have hdem : (π.map φ.toEmbedding).demand (φ a) = π.demand a :=
      MSFProblem.map_demand_apply φ.toEmbedding π a
    rw [Assignment.excessAt_pushforward_apply, hf.excessAt_eq a]
    simp only [hs', ht', hsurp, hdem]
  · rw [Assignment.excessAt_pushforward_of_notMem_range φ f hv]
    have hns : v ∉ (π.map φ.toEmbedding).source := by
      simp only [MSFProblem.map_source, Finset.mem_map, RelEmbedding.coe_toEmbedding]
      rintro ⟨a, _, ha⟩; exact hv ⟨a, ha⟩
    have hnt : v ∉ (π.map φ.toEmbedding).target := by
      simp only [MSFProblem.map_target, Finset.mem_map, RelEmbedding.coe_toEmbedding]
      rintro ⟨a, _, ha⟩; exact hv ⟨a, ha⟩
    simp only [hns, hnt, ↓reduceIte, sub_zero]

end EmbeddingMap
end NetworkFlow

namespace SimpleGraph
section PushforwardLoad
variable {W V : Type*}

/-- Pushing forward a nonnegative assignment along `φ : H ↪g G` does not increase `maxArcLoad`. -/
theorem maxArcLoad_pushforward_le [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (φ : H ↪g G)
    {f : TauCeti.Assignment H.toDigraph.AdjHom ℝ} (hf : 0 ≤ f) :
    G.maxArcLoad (f.pushforward φ) ≤ H.maxArcLoad f :=
  (maxArcLoad_le_iff (TauCeti.Assignment.pushforward_nonneg φ hf)).mpr
    ⟨maxArcLoad_nonneg hf, fun _ _ e ↦ TauCeti.Assignment.pushforward_apply_le φ
      (maxArcLoad_nonneg hf) (fun _ _ e' ↦ apply_le_maxArcLoad f e') e⟩

/-- Pushing forward a family of nonnegative assignments indexed by `ι` preserves arc-load upper
bounds. -/
theorem sum_pushforward_apply_le {ι : Type*} (s : Finset ι) {H : SimpleGraph W}
    {G : SimpleGraph V} (φ : H ↪g G) (f : ι → TauCeti.Assignment H.toDigraph.AdjHom ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ a b (e' : H.toDigraph.AdjHom a b), (∑ i ∈ s, f i e') ≤ M)
    {u v : V} (e : G.toDigraph.AdjHom u v) :
    (∑ i ∈ s, (f i).pushforward φ e) ≤ M := by
  have hsum : (∑ i ∈ s, (f i).pushforward φ e) = (∑ i ∈ s, f i).pushforward φ e := by
    rw [TauCeti.Assignment.pushforward_sum]; simp only [Finset.sum_apply]
  rw [hsum]
  exact TauCeti.Assignment.pushforward_apply_le φ hM (fun a b e' ↦ by
    simpa only [Finset.sum_apply] using hle a b e') e

end PushforwardLoad
end SimpleGraph

/-! ### 5. MSF-to-multicommodity decomposition and concrete witnesses -/

namespace NetworkFlow
open TauCeti

section PointToPointDecomposition
variable {V : Type*}

private lemma sum_filter_map_assignment_eq [DecidableEq V] {Q : V → V → Type*}
    (T : Finset V) (L : List (WeightedWalk Q ℝ)) (hL : ∀ p ∈ L, p.target ∈ T) :
    ∑ t ∈ T, ((L.filter fun p ↦ p.target = t).map WeightedWalk.assignment).sum =
      (L.map WeightedWalk.assignment).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hpT : p.target ∈ T := hL p (by simp)
    have hL' : ∀ q ∈ L, q.target ∈ T := fun q hq ↦ hL q (by simp [hq])
    have hstep : ∀ t ∈ T,
        (((p :: L).filter fun q ↦ q.target = t).map WeightedWalk.assignment).sum =
          (if p.target = t then p.assignment else 0) +
            ((L.filter fun q ↦ q.target = t).map WeightedWalk.assignment).sum := fun t _ ↦ by
      by_cases ht : p.target = t <;> simp [ht]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hL']
    have hfirst : (∑ t ∈ T, if p.target = t then p.assignment else 0) = p.assignment := by
      simp [eq_comm, hpT]
    rw [hfirst, List.map_cons, List.sum_cons]

/-- **MSF-to-multicommodity point-to-point decomposition**: if `f_s` solves the single-source
unit-demand MSF problem `⟨{s}, T, fun _ ↦ |T|, fun _ ↦ 1⟩` with `s ∉ T`, then `f_s` bounds a
sum of nonnegative point-to-point commodity flows `g : T → Assignment Q ℝ` delivering one unit
from `s` to each `t ∈ T`. -/
theorem IsMSF.exists_pointToPoint_le [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {s : V} {T : Finset V} (hs : s ∉ T) {f_s : Assignment Q ℝ}
    (hf : IsMSF f_s ⟨{s}, T, fun _ ↦ (T.card : ℝ), fun _ ↦ 1⟩) :
    ∃ g : T → Assignment Q ℝ,
      (∀ t, 0 ≤ g t) ∧ (∑ t : T, g t ≤ f_s) ∧
      ∀ t v, excessAt (g t) v =
        (if v = t.1 then (1 : ℝ) else 0) - (if v = s then (1 : ℝ) else 0) := by
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition hf.nonneg
  have hex := hf.excessAt_eq
  have hsrc : ∀ p ∈ D.paths, p.source = s := fun p hp ↦ by
    by_contra hne
    have hneg := D.excessAt_source_neg p hp
    rw [hex p.source] at hneg
    simp only [Finset.mem_singleton, hne, ↓reduceIte, sub_zero] at hneg
    split_ifs at hneg <;> linarith
  have htgt : ∀ p ∈ D.paths, p.target ∈ T := fun p hp ↦ by
    by_contra hnot
    have hpos := D.excessAt_target_pos p hp
    rw [hex p.target] at hpos
    simp only [hnot, ↓reduceIte, zero_sub] at hpos
    split_ifs at hpos <;> linarith
  have hwt : ∀ t : T, ((D.paths.filter fun p ↦ p.target = t.1).map WeightedWalk.weight).sum = 1 :=
    fun t ↦ by
      have hts : t.1 ≠ s := fun heq ↦ hs (heq ▸ t.2)
      have hft_src : (D.paths.filter fun p ↦ p.source = t.1) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hsrc p hp, hts.symm]
      have heq := D.excessAt_eq_sum_sub_sum t.1
      rw [hex t.1, hft_src] at heq
      simp only [t.2, ↓reduceIte, Finset.mem_singleton, hts, sub_zero, List.map_nil,
        List.sum_nil] at heq
      exact heq.symm
  let g : T → Assignment Q ℝ := fun t ↦
    ((D.paths.filter fun p ↦ p.target = t.1).map WeightedWalk.assignment).sum
  refine ⟨g, fun t ↦ List.sum_nonneg ?_, ?_, fun t v ↦ ?_⟩
  · intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact D.assignment_nonneg_of_mem_paths (List.mem_filter.mp hp).1
  · have hsum_g : ∑ t : T, g t = (D.paths.map WeightedWalk.assignment).sum := by
      rw [Finset.sum_coe_sort T fun t ↦
        ((D.paths.filter fun p ↦ p.target = t).map WeightedWalk.assignment).sum]
      exact sum_filter_map_assignment_eq T D.paths htgt
    rw [hsum_g, ← D.pathAssignment_def]; exact D.pathAssignment_le
  · rw [WeightedWalk.excessAt_sum_map_assignment]
    have hfirst : (((D.paths.filter fun p ↦ p.target = t.1).filter fun p ↦ p.target = v).map
          WeightedWalk.weight).sum = if v = t.1 then (1 : ℝ) else 0 := by
      by_cases hvt : v = t.1
      · rw [hvt]
        have hfilt : (D.paths.filter fun p ↦ p.target = t.1).filter (fun p ↦ p.target = t.1) =
            D.paths.filter fun p ↦ p.target = t.1 :=
          List.filter_eq_self.mpr fun p hp ↦ (List.mem_filter.mp hp).2
        simp [hfilt, hwt t]
      · have hfilt : (D.paths.filter fun p ↦ p.target = t.1).filter (fun p ↦ p.target = v) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp ↦ by
            have hp' : p.target = t.1 := by simpa using (List.mem_filter.mp hp).2
            rw [decide_eq_true_eq, hp']; exact Ne.symm hvt
        simp [hvt, hfilt]
    have hsecond : (((D.paths.filter fun p ↦ p.target = t.1).filter fun p ↦ p.source = v).map
          WeightedWalk.weight).sum = if v = s then (1 : ℝ) else 0 := by
      by_cases hvs : v = s
      · rw [hvs]
        have hfilt : (D.paths.filter fun p ↦ p.target = t.1).filter (fun p ↦ p.source = s) =
            D.paths.filter fun p ↦ p.target = t.1 :=
          List.filter_eq_self.mpr fun p hp ↦ by simp [hsrc p (List.mem_filter.mp hp).1]
        simp [hfilt, hwt t]
      · have hfilt : (D.paths.filter fun p ↦ p.target = t.1).filter (fun p ↦ p.source = v) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp ↦ by
            simp [hsrc p (List.mem_filter.mp hp).1, Ne.symm hvs]
        simp [hvs, hfilt]
    rw [hfirst, hsecond]

end PointToPointDecomposition
end NetworkFlow

/-! ### 6. Concrete witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

namespace SimpleGraph

/-- **Concrete multicommodity flow–expansion witness on `completeGraph (Fin 3)`**: routing every
ordered distinct pair `(s, t)` directly across the edge `s → t` produces a unit-demand
multicommodity flow of congestion `1 / 3` (`maxArcLoad = 1`), certifying `3 / 2 ≤ edgeIsoperimetric`
(whereas the true edge-isoperimetric number of `K_3` is `2`). -/
theorem exists_isMulticommodityFlow_complete_fin_three :
    ∃ f : Fin 3 → Fin 3 → TauCeti.Assignment (⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom ℝ,
      (⊤ : SimpleGraph (Fin 3)).IsMulticommodityFlow f ∧
      (⊤ : SimpleGraph (Fin 3)).multicommodityMaxArcLoad f = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).multicommodityCongestion f = 1 / 3 ∧
      (3 : ℝ) / 2 ≤ (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric := by
  let f : Fin 3 → Fin 3 → TauCeti.Assignment (⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom ℝ :=
    fun s t u v _ ↦ if s = u ∧ t = v then 1 else 0
  have hf_flow : (⊤ : SimpleGraph (Fin 3)).IsMulticommodityFlow f := by
    refine (isMulticommodityFlow_iff _ f).mpr ⟨fun s t u v _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num, fun s t v ↦ ?_⟩
    have hsum : ∀ x y : Fin 3,
        (∑ e : (⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom x y, f s t e) =
          if x ≠ y ∧ s = x ∧ t = y then (1 : ℝ) else 0 := fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy
        have : IsEmpty ((⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom x x) :=
          ⟨fun e ↦ (⊤ : SimpleGraph (Fin 3)).irrefl e.down⟩
        simp
      · have hadj : (⊤ : SimpleGraph (Fin 3)).toDigraph.Adj x y := hxy
        let _ : Unique ((⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom x y) :=
          ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
        rw [Fintype.sum_unique]; dsimp only [f]
        split_ifs with h1 h2 <;> simp_all
    rw [TauCeti.excessAt_def]; simp only [hsum]
    have hin : (∑ x : Fin 3, if x ≠ v ∧ s = x ∧ t = v then (1 : ℝ) else 0) =
        if s ≠ v ∧ t = v then 1 else 0 := by
      rw [Finset.sum_eq_single s (fun x _ hne ↦ by simp [hne.symm]) (by simp)]
      by_cases h1 : s ≠ v ∧ t = v <;> simp [h1]
    have hout : (∑ y : Fin 3, if v ≠ y ∧ s = v ∧ t = y then (1 : ℝ) else 0) =
        if v ≠ t ∧ s = v then 1 else 0 := by
      rw [Finset.sum_eq_single t (fun y _ hne ↦ by simp [hne.symm]) (by simp)]
      by_cases h1 : v ≠ t ∧ s = v <;> simp [h1]
    rw [hin, hout]; by_cases hvt : v = t <;> by_cases hvs : v = s <;> simp_all [Ne.symm]
  have hload : ∀ u v (e : (⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom u v),
      (⊤ : SimpleGraph (Fin 3)).multicommodityArcLoad f e = 1 := fun u v _ ↦ by
    rw [multicommodityArcLoad_def]; simp only [f]
    rw [Finset.sum_eq_single u (fun s _ hne ↦ Finset.sum_eq_zero fun t _ ↦ by simp [hne]) (by simp),
      Finset.sum_eq_single v (fun t _ hne ↦ by simp [hne]) (by simp)]; simp
  have hmax : (⊤ : SimpleGraph (Fin 3)).multicommodityMaxArcLoad f = 1 :=
    le_antisymm ((multicommodityMaxArcLoad_le_iff hf_flow.nonneg).mpr
      ⟨zero_le_one, fun u v e ↦ (hload u v e).le⟩)
      (let e01 : (⊤ : SimpleGraph (Fin 3)).toDigraph.AdjHom 0 1 := ⟨by decide⟩
       (hload 0 1 e01).symm.trans_le (multicommodityArcLoad_le_multicommodityMaxArcLoad f e01))
  have hcong : (⊤ : SimpleGraph (Fin 3)).multicommodityCongestion f = 1 / 3 := by
    rw [multicommodityCongestion_def, hmax, Fintype.card_fin]; norm_num
  have hiso : (3 : ℝ) / 2 ≤ (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric := by
    have hbound :=
      (⊤ : SimpleGraph (Fin 3)).one_div_two_mul_le_edgeIsoperimetric_of_isMulticommodityFlow
        (by decide : 2 ≤ Fintype.card (Fin 3)) hf_flow hcong.le
    norm_num at hbound; exact hbound
  exact ⟨f, hf_flow, hmax, hcong, hiso⟩

end SimpleGraph

namespace NetworkFlow
open TauCeti

/-- **Concrete MSF composition and matching witness on `Fin 4`**: on the 4-vertex path
`0 — 1 — 2 — 3`, composing a unit-capacity routing from `{0}` to `{1, 2}` with a matching-type
routing from `{1, 2}` to `{3}` solves `⟨{0}, {3}, fun _ ↦ 2, fun _ ↦ 2⟩`, and decomposes via
`IsMSF.exists_pointToPoint_le`. -/
theorem exists_msf_comp_witness_fin_four :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (f₁ f₂ : Assignment G.toDigraph.AdjHom ℝ) (π₁ π₂ : MSFProblem (Fin 4)),
      IsMSF f₁ π₁ ∧ IsMSF f₂ π₂ ∧ IsMSF (f₁ + f₂) (π₂.comp π₁) ∧
      ∃ g : ({(1 : Fin 4), 2} : Finset (Fin 4)) → Assignment G.toDigraph.AdjHom ℝ,
        (∀ t, 0 ≤ g t) ∧ (∑ t, g t ≤ f₁) ∧
        ∀ t v, excessAt (g t) v =
          (if v = t.1 then (1 : ℝ) else 0) - (if v = 0 then (1 : ℝ) else 0) := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v : Fin 4 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
  let _ : DecidableRel G.Adj := inferInstance
  let f₁ : Assignment G.toDigraph.AdjHom ℝ := fun u v _ ↦
    if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then 1 else 0
  let f₂ : Assignment G.toDigraph.AdjHom ℝ := fun u v _ ↦
    if u = 1 ∧ v = 2 then 1 else if u = 2 ∧ v = 3 then 2 else 0
  let π₁ : MSFProblem (Fin 4) := ⟨{0}, {1, 2}, fun _ ↦ 2, fun _ ↦ 1⟩
  let π₂ : MSFProblem (Fin 4) := ⟨{1, 2}, {3}, fun _ ↦ 1, fun _ ↦ 2⟩
  have harc₁ : ∀ x y : Fin 4, (∑ e : G.toDigraph.AdjHom x y, f₁ e) =
      if x = 0 ∧ y = 1 then 2 else if x = 1 ∧ y = 2 then 1 else 0 := fun x y ↦ by
    by_cases hadj : G.toDigraph.Adj x y
    · let _ : Unique (G.toDigraph.AdjHom x y) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
    · have : IsEmpty (G.toDigraph.AdjHom x y) := ⟨fun e ↦ hadj e.down⟩
      rw [Fintype.sum_empty]; fin_cases x <;> fin_cases y <;> simp_all [G]
  have harc₂ : ∀ x y : Fin 4, (∑ e : G.toDigraph.AdjHom x y, f₂ e) =
      if x = 1 ∧ y = 2 then 1 else if x = 2 ∧ y = 3 then 2 else 0 := fun x y ↦ by
    by_cases hadj : G.toDigraph.Adj x y
    · let _ : Unique (G.toDigraph.AdjHom x y) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ rfl⟩
      rw [Fintype.sum_unique]
    · have : IsEmpty (G.toDigraph.AdjHom x y) := ⟨fun e ↦ hadj e.down⟩
      rw [Fintype.sum_empty]; fin_cases x <;> fin_cases y <;> simp_all [G]
  have hf₁ : IsMSF f₁ π₁ := by
    refine (isMSF_iff f₁ π₁).mpr ⟨fun u v _ ↦ by dsimp [f₁]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    rw [excessAt_def]; simp_rw [harc₁]; fin_cases v <;> simp [π₁]; norm_num
  have hf₂ : IsMSF f₂ π₂ := by
    refine (isMSF_iff f₂ π₂).mpr ⟨fun u v _ ↦ by dsimp [f₂]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    rw [excessAt_def]; simp_rw [harc₂]; fin_cases v <;> simp [π₂]; norm_num
  have hcomp : IsMSF (f₁ + f₂) (π₂.comp π₁) := hf₁.add_of_comp hf₂ rfl fun _ _ ↦ rfl
  have hf₁' : IsMSF f₁ ⟨{0}, {(1 : Fin 4), 2},
      fun _ ↦ (({(1 : Fin 4), 2} : Finset (Fin 4)).card : ℝ), fun _ ↦ 1⟩ := by
    convert hf₁ using 2; norm_num
  obtain ⟨g, hg0, hgle, hgex⟩ := hf₁'.exists_pointToPoint_le
    (by decide : (0 : Fin 4) ∉ ({(1 : Fin 4), 2} : Finset (Fin 4)))
  exact ⟨G, inferInstance, f₁, f₂, π₁, π₂, hf₁, hf₂, hcomp, g, hg0, hgle, hgex⟩

end NetworkFlow
end Witnesses
