module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The Erdős–Gyárfás Conjecture on Power-of-Two Cycles

Reusable simple-graph infrastructure and canonical open-conjecture predicates for the
**Erdős–Gyárfás conjecture** (1997) on simple cycles whose lengths are powers of two:
1. **Power-of-two cycles & the Erdős–Gyárfás property**: `SimpleGraph.HasPowerOfTwoCycle`,
   `SimpleGraph.hasPowerOfTwoCycle_def`, `SimpleGraph.hasPowerOfTwoCycle_iff`, pushforward along
   injective graph homomorphisms (`SimpleGraph.HasPowerOfTwoCycle.of_hom_injective`), subgraph
   monotonicity (`SimpleGraph.HasPowerOfTwoCycle.mono`), induced-subgraph lifting
   (`SimpleGraph.HasPowerOfTwoCycle.induce`), isomorphism invariance
   (`SimpleGraph.Iso.hasPowerOfTwoCycle_iff`, `SimpleGraph.Iso.satisfiesErdosGyarfas_iff`),
   `SimpleGraph.SatisfiesErdosGyarfas` (with `_def`, degree characterization
   `SimpleGraph.satisfiesErdosGyarfas_iff_degree`, and connected-component reduction
   `SimpleGraph.satisfiesErdosGyarfas_of_forall_connectedComponent`).
2. **Canonical open conjecture predicates**: `SimpleGraph.ErdosGyarfasConjectureOn`,
   `SimpleGraph.ErdosGyarfasConjecture`, `SimpleGraph.BipartiteErdosGyarfasConjecture`, and
   `SimpleGraph.CubicErdosGyarfasConjecture` with `_def` lemmas, arbitrary finite-carrier
   equivalences (`SimpleGraph.erdosGyarfasConjecture_iff_forall_fintype`,
   `SimpleGraph.bipartiteErdosGyarfasConjecture_iff_forall_fintype`,
   `SimpleGraph.cubicErdosGyarfasConjecture_iff_forall_fintype`), connected-graph reduction
   (`SimpleGraph.erdosGyarfasConjecture_iff_forall_connected`), and specialization implications.
3. **Unconditional base cases & sharpness witnesses**: small-order vacuity on `≤ 3` vertices
   (`SimpleGraph.satisfiesErdosGyarfas_of_card_le_three`,
   `SimpleGraph.not_hasPowerOfTwoCycle_of_card_le_three`), the `3`-regular complete graph
   `completeGraph (Fin 4)` (`SimpleGraph.hasPowerOfTwoCycle_completeGraph_four`,
   `SimpleGraph.satisfiesErdosGyarfas_completeGraph_four`), and sharpness witnesses showing that
   minimum degree `3` cannot be relaxed to `2`
   (`SimpleGraph.not_hasPowerOfTwoCycle_cycleGraph_three`,
   `SimpleGraph.exists_minDegree_two_not_hasPowerOfTwoCycle`) or `0`
   (`SimpleGraph.not_hasPowerOfTwoCycle_bot_fin_four`).

## Main declarations

- **Core predicates & invariance**: `SimpleGraph.HasPowerOfTwoCycle`,
  `SimpleGraph.hasPowerOfTwoCycle_def`, `SimpleGraph.hasPowerOfTwoCycle_iff`,
  `SimpleGraph.HasPowerOfTwoCycle.of_hom_injective`, `SimpleGraph.HasPowerOfTwoCycle.mono`,
  `SimpleGraph.HasPowerOfTwoCycle.induce`, `SimpleGraph.Iso.hasPowerOfTwoCycle_iff`,
  `SimpleGraph.SatisfiesErdosGyarfas`, `SimpleGraph.satisfiesErdosGyarfas_def`,
  `SimpleGraph.satisfiesErdosGyarfas_iff_degree`, `SimpleGraph.Iso.satisfiesErdosGyarfas_iff`,
  `SimpleGraph.satisfiesErdosGyarfas_of_forall_connectedComponent`.
- **Canonical open conjectures & equivalences**: `SimpleGraph.ErdosGyarfasConjectureOn`,
  `SimpleGraph.erdosGyarfasConjectureOn_def`, `SimpleGraph.ErdosGyarfasConjecture`,
  `SimpleGraph.erdosGyarfasConjecture_def`, `SimpleGraph.BipartiteErdosGyarfasConjecture`,
  `SimpleGraph.bipartiteErdosGyarfasConjecture_def`, `SimpleGraph.CubicErdosGyarfasConjecture`,
  `SimpleGraph.cubicErdosGyarfasConjecture_def`,
  `SimpleGraph.erdosGyarfasConjecture_iff_forall_fintype`,
  `SimpleGraph.bipartiteErdosGyarfasConjecture_iff_forall_fintype`,
  `SimpleGraph.cubicErdosGyarfasConjecture_iff_forall_fintype`,
  `SimpleGraph.erdosGyarfasConjecture_iff_forall_connected`,
  `SimpleGraph.ErdosGyarfasConjecture.bipartiteErdosGyarfasConjecture`,
  `SimpleGraph.ErdosGyarfasConjecture.cubicErdosGyarfasConjecture`.
- **Base cases & sharpness witnesses**: `SimpleGraph.satisfiesErdosGyarfas_of_card_le_three`,
  `SimpleGraph.not_hasPowerOfTwoCycle_of_card_le_three`,
  `SimpleGraph.hasPowerOfTwoCycle_completeGraph_four`,
  `SimpleGraph.isRegularOfDegree_completeGraph_fin_four`,
  `SimpleGraph.satisfiesErdosGyarfas_completeGraph_four`,
  `SimpleGraph.not_hasPowerOfTwoCycle_cycleGraph_three`,
  `SimpleGraph.isRegularOfDegree_cycleGraph_three`,
  `SimpleGraph.minDegree_cycleGraph_three`,
  `SimpleGraph.exists_minDegree_two_not_hasPowerOfTwoCycle`,
  `SimpleGraph.not_hasPowerOfTwoCycle_bot`,
  `SimpleGraph.not_hasPowerOfTwoCycle_bot_fin_four`.
-/

public section

namespace SimpleGraph

/-! ### 1. Power-of-Two Cycles and the Erdős–Gyárfás Property -/

section Definitions

private lemma iso_ncard_neighborSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  simp only [Set.ncard]
  exact congrArg ENat.toNat (ENat.card_congr (e.mapNeighborSet v))

/-- A simple graph `G` **contains a power-of-two cycle** if there exist a vertex `v`, a simple
cycle `p` in `G` based at `v`, and a natural number `k` such that `p.length = 2 ^ k`. -/
@[expose] def HasPowerOfTwoCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k

/-- Definitional expansion of `SimpleGraph.HasPowerOfTwoCycle`. -/
lemma hasPowerOfTwoCycle_def {V : Type*} (G : SimpleGraph V) :
    G.HasPowerOfTwoCycle =
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k :=
  rfl

/-- Logical characterization of `SimpleGraph.HasPowerOfTwoCycle`. -/
theorem hasPowerOfTwoCycle_iff {V : Type*} {G : SimpleGraph V} :
    G.HasPowerOfTwoCycle ↔
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k :=
  Iff.rfl

/-- An injective graph homomorphism pushes forward power-of-two cycles. -/
theorem HasPowerOfTwoCycle.of_hom_injective {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.HasPowerOfTwoCycle) (f : G →g H)
    (hf : Function.Injective f) : H.HasPowerOfTwoCycle := by
  obtain ⟨v, p, hp, k, hlen⟩ := h
  exact ⟨f v, p.map f, hp.map hf, k, by simpa using hlen⟩

/-- Subgraph monotonicity for `SimpleGraph.HasPowerOfTwoCycle`: if `G ≤ H` and `G` contains a
power-of-two cycle, then `H` contains a power-of-two cycle. -/
theorem HasPowerOfTwoCycle.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (h : G.HasPowerOfTwoCycle) : H.HasPowerOfTwoCycle :=
  h.of_hom_injective (Hom.ofLE hle) Function.injective_id

/-- Lifting a power-of-two cycle from an induced subgraph `G.induce s` to `G`. -/
theorem HasPowerOfTwoCycle.induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    (h : (G.induce s).HasPowerOfTwoCycle) : G.HasPowerOfTwoCycle :=
  h.of_hom_injective (Embedding.induce s).toHom Subtype.val_injective

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasPowerOfTwoCycle`. -/
theorem Iso.hasPowerOfTwoCycle_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HasPowerOfTwoCycle ↔ H.HasPowerOfTwoCycle :=
  ⟨fun h ↦ h.of_hom_injective e.toHom e.injective,
   fun h ↦ h.of_hom_injective e.symm.toHom e.symm.injective⟩

/-- A finite simple graph `G` **satisfies the Erdős–Gyárfás property** if whenever `V` is
finite and nonempty and every vertex has degree at least `3`, `G` contains a power-of-two cycle. -/
@[expose] def SatisfiesErdosGyarfas {V : Type*} (G : SimpleGraph V) : Prop :=
  Finite V → Nonempty V → (∀ v : V, 3 ≤ (G.neighborSet v).ncard) → G.HasPowerOfTwoCycle

/-- Definitional expansion of `SimpleGraph.SatisfiesErdosGyarfas`. -/
lemma satisfiesErdosGyarfas_def {V : Type*} (G : SimpleGraph V) :
    G.SatisfiesErdosGyarfas =
      (Finite V → Nonempty V → (∀ v : V, 3 ≤ (G.neighborSet v).ncard) →
        G.HasPowerOfTwoCycle) :=
  rfl

/-- Degree characterization of `SimpleGraph.SatisfiesErdosGyarfas` under `[DecidableRel G.Adj]`. -/
theorem satisfiesErdosGyarfas_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesErdosGyarfas ↔
      Nonempty V → (∀ v : V, 3 ≤ G.degree v) → G.HasPowerOfTwoCycle := by
  simp_rw [SatisfiesErdosGyarfas, ncard_neighborSet]
  exact ⟨fun h ↦ h inferInstance, fun h _ ↦ h⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.SatisfiesErdosGyarfas`. -/
theorem Iso.satisfiesErdosGyarfas_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.SatisfiesErdosGyarfas ↔ H.SatisfiesErdosGyarfas := by
  refine ⟨fun hG _ hW hdeg ↦ ?_, fun hH _ hV hdeg ↦ ?_⟩
  · refine e.hasPowerOfTwoCycle_iff.mp (hG (Finite.of_equiv W e.symm.toEquiv) (hW.map e.symm)
      fun v ↦ ?_)
    rw [iso_ncard_neighborSet e v]
    exact hdeg (e v)
  · refine e.hasPowerOfTwoCycle_iff.mpr (hH (Finite.of_equiv V e.toEquiv) (hV.map e) fun w ↦ ?_)
    rw [iso_ncard_neighborSet e.symm w]
    exact hdeg (e.symm w)

/-- Connected-component reduction for `SimpleGraph.SatisfiesErdosGyarfas`: if every connected
component of `G` satisfies the Erdős–Gyárfás property, then `G` satisfies it. -/
theorem satisfiesErdosGyarfas_of_forall_connectedComponent {V : Type*}
    {G : SimpleGraph V}
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).SatisfiesErdosGyarfas) :
    G.SatisfiesErdosGyarfas := by
  classical
  rintro hfin ⟨v₀⟩ hdeg
  have _ := Fintype.ofFinite V
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  have hCne : Nonempty C.supp := ⟨⟨v₀, rfl⟩⟩
  have hCdeg : ∀ w : C.supp, 3 ≤ ((G.induce C.supp).neighborSet w).ncard := by
    intro w
    rw [ncard_neighborSet,
      G.degree_induce_of_neighborSet_subset fun _ hu ↦ C.mem_supp_of_adj_mem_supp w.2 hu,
      ← ncard_neighborSet]
    exact hdeg w.1
  exact (h C inferInstance hCne hCdeg).induce

end Definitions

/-! ### 2. Canonical Open Conjecture Predicates and Structural Equivalences -/

section Conjectures

universe u

private lemma iso_isBipartite_iff_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

private lemma congr_conjecture_forall_fintype
    (P₀ : ∀ {W : Type 0}, SimpleGraph W → Prop)
    (P₁ : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hiso : ∀ {V : Type u} {W : Type 0} {G : SimpleGraph V} {H : SimpleGraph W},
      (G ≃g H) → (P₁ G ↔ P₀ H)) :
    (∀ (n : ℕ) [NeZero n] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      P₀ H → (∀ w : Fin n, 3 ≤ H.degree w) → H.HasPowerOfTwoCycle) ↔
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      P₁ G → G.SatisfiesErdosGyarfas) := by
  classical
  refine ⟨fun h V _ G hP _ ⟨v₀⟩ hdeg ↦ ?_, fun h n _ H _ hP hdeg ↦ ?_⟩
  · have hnz : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨v₀⟩)⟩
    let e := Fintype.equivFin V
    let iso : G ≃g G.comap e.symm := (Iso.comap e.symm G).symm
    have hdeg' : ∀ w : Fin (Fintype.card V), 3 ≤ (G.comap e.symm).degree w := fun w ↦ by
      rw [← ncard_neighborSet, iso_ncard_neighborSet iso.symm w]
      exact hdeg (e.symm w)
    exact iso.hasPowerOfTwoCycle_iff.mpr
      (h (Fintype.card V) (G.comap e.symm) ((hiso iso).mp hP) hdeg')
  · let e := Equiv.ulift.{u} (α := Fin n)
    let iso : H.comap e ≃g H := Iso.comap e H
    have hne : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0, NeZero.pos n⟩⟩⟩
    have hdeg' : ∀ v : ULift.{u} (Fin n), 3 ≤ ((H.comap e).neighborSet v).ncard := fun v ↦ by
      rw [iso_ncard_neighborSet iso v, ncard_neighborSet]
      exact hdeg (e v)
    exact iso.hasPowerOfTwoCycle_iff.mp
      (h (H.comap e) ((hiso iso).mpr hP) inferInstance hne hdeg')

/-- The **Erdős–Gyárfás conjecture restricted to a graph class `F`**: every finite simple graph
in `F` satisfies `SimpleGraph.SatisfiesErdosGyarfas`. -/
@[expose] def ErdosGyarfasConjectureOn (F : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), F G → G.SatisfiesErdosGyarfas

/-- Definitional expansion of `SimpleGraph.ErdosGyarfasConjectureOn`. -/
lemma erdosGyarfasConjectureOn_def (F : ∀ {W : Type u}, SimpleGraph W → Prop) :
    ErdosGyarfasConjectureOn F =
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), F G → G.SatisfiesErdosGyarfas :=
  rfl

/-- **The Erdős–Gyárfás Conjecture (1997)** (open): every finite nonempty simple graph of
minimum degree at least `3` contains a simple cycle whose length is a power of `2`. -/
@[expose] def ErdosGyarfasConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, 3 ≤ G.degree v) → G.HasPowerOfTwoCycle

/-- Definitional expansion of `SimpleGraph.ErdosGyarfasConjecture`. -/
lemma erdosGyarfasConjecture_def :
    ErdosGyarfasConjecture =
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v : Fin n, 3 ≤ G.degree v) → G.HasPowerOfTwoCycle :=
  rfl

/-- **The Bipartite Erdős–Gyárfás Conjecture** (open): every finite nonempty bipartite simple
graph of minimum degree at least `3` contains a simple cycle whose length is a power of `2`. -/
@[expose] def BipartiteErdosGyarfasConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsBipartite → (∀ v : Fin n, 3 ≤ G.degree v) → G.HasPowerOfTwoCycle

/-- Definitional expansion of `SimpleGraph.BipartiteErdosGyarfasConjecture`. -/
lemma bipartiteErdosGyarfasConjecture_def :
    BipartiteErdosGyarfasConjecture =
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsBipartite → (∀ v : Fin n, 3 ≤ G.degree v) → G.HasPowerOfTwoCycle :=
  rfl

/-- **The Cubic Erdős–Gyárfás Conjecture** (open): every finite nonempty `3`-regular simple
graph contains a simple cycle whose length is a power of `2`. -/
@[expose] def CubicErdosGyarfasConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.HasPowerOfTwoCycle

/-- Definitional expansion of `SimpleGraph.CubicErdosGyarfasConjecture`. -/
lemma cubicErdosGyarfasConjecture_def :
    CubicErdosGyarfasConjecture =
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree 3 → G.HasPowerOfTwoCycle :=
  rfl

/-- `SimpleGraph.ErdosGyarfasConjecture` holds if and only if every finite simple graph on an
arbitrary `[Fintype V]` carrier satisfies `SimpleGraph.SatisfiesErdosGyarfas`. -/
theorem erdosGyarfasConjecture_iff_forall_fintype :
    ErdosGyarfasConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.SatisfiesErdosGyarfas := by
  simpa [ErdosGyarfasConjecture] using
    congr_conjecture_forall_fintype.{u} (@fun _ _ ↦ True) (@fun _ _ ↦ True) fun _ ↦ Iff.rfl

/-- `SimpleGraph.BipartiteErdosGyarfasConjecture` holds if and only if every finite bipartite
simple graph on an arbitrary `[Fintype V]` carrier satisfies
`SimpleGraph.SatisfiesErdosGyarfas`. -/
theorem bipartiteErdosGyarfasConjecture_iff_forall_fintype :
    BipartiteErdosGyarfasConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.IsBipartite → G.SatisfiesErdosGyarfas :=
  congr_conjecture_forall_fintype.{u}
    (@fun _ G ↦ G.IsBipartite) (@fun _ G ↦ G.IsBipartite) iso_isBipartite_iff_aux

/-- `SimpleGraph.CubicErdosGyarfasConjecture` holds if and only if every finite `3`-regular
simple graph on an arbitrary `[Fintype V]` carrier satisfies `SimpleGraph.SatisfiesErdosGyarfas`. -/
theorem cubicErdosGyarfasConjecture_iff_forall_fintype :
    CubicErdosGyarfasConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree 3 → G.SatisfiesErdosGyarfas := by
  have h0 : CubicErdosGyarfasConjecture ↔
      ∀ (n : ℕ) [NeZero n] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ w : Fin n, (H.neighborSet w).ncard = 3) →
          (∀ w : Fin n, 3 ≤ H.degree w) → H.HasPowerOfTwoCycle := by
    refine ⟨fun h n _ H _ hreg _ ↦ h n H fun w ↦ (ncard_neighborSet H w).symm.trans (hreg w),
      fun h n _ H _ hreg ↦ h n H (fun w ↦ (ncard_neighborSet H w).trans (hreg w))
        fun w ↦ (hreg w).ge⟩
  have h1 : (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree 3 → G.SatisfiesErdosGyarfas) ↔
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (∀ v : V, (G.neighborSet v).ncard = 3) → G.SatisfiesErdosGyarfas) := by
    refine ⟨fun h V _ G hreg ↦ ?_, fun h V _ G _ hreg ↦
      h G fun v ↦ (ncard_neighborSet G v).trans (hreg v)⟩
    classical
    exact h G fun v ↦ (ncard_neighborSet G v).symm.trans (hreg v)
  rw [h0, h1]
  exact congr_conjecture_forall_fintype.{u}
    (@fun _ H ↦ ∀ w, (H.neighborSet w).ncard = 3)
    (@fun _ G ↦ ∀ v, (G.neighborSet v).ncard = 3)
    fun e ↦ ⟨fun h w ↦ (iso_ncard_neighborSet e.symm w).trans (h (e.symm w)),
      fun h v ↦ (iso_ncard_neighborSet e v).trans (h (e v))⟩

/-- `SimpleGraph.ErdosGyarfasConjecture` holds if and only if every finite connected simple
graph satisfies `SimpleGraph.SatisfiesErdosGyarfas`. -/
theorem erdosGyarfasConjecture_iff_forall_connected :
    ErdosGyarfasConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected → G.SatisfiesErdosGyarfas := by
  classical
  rw [erdosGyarfasConjecture_iff_forall_fintype.{u}]
  exact ⟨fun h V _ G _ ↦ h G, fun h V _ G ↦
    satisfiesErdosGyarfas_of_forall_connectedComponent fun C ↦
      let _ := Fintype.ofFinite C.supp
      h (G.induce C.supp) C.connected_toSimpleGraph⟩

/-- The general Erdős–Gyárfás conjecture implies the bipartite Erdős–Gyárfás conjecture. -/
theorem ErdosGyarfasConjecture.bipartiteErdosGyarfasConjecture
    (h : ErdosGyarfasConjecture) : BipartiteErdosGyarfasConjecture :=
  fun n _ G _ _ hdeg ↦ h n G hdeg

/-- The general Erdős–Gyárfás conjecture implies the cubic Erdős–Gyárfás conjecture. -/
theorem ErdosGyarfasConjecture.cubicErdosGyarfasConjecture
    (h : ErdosGyarfasConjecture) : CubicErdosGyarfasConjecture :=
  fun n _ G _ hreg ↦ h n G fun v ↦ (hreg v).ge

end Conjectures

/-! ### 3. Unconditional Base Cases and Sharpness Witnesses -/

section Witnesses

/-- No simple graph on at most `3` vertices contains a power-of-two cycle, since any simple
cycle has length at least `3` and at most the number of vertices, while `2 ^ k ≠ 3`. -/
theorem not_hasPowerOfTwoCycle_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : ¬ G.HasPowerOfTwoCycle := by
  rintro ⟨_, p, hp, k, hlen⟩
  have hge : 3 ≤ p.length := hp.three_le_length
  have htail : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have hle : p.length ≤ Fintype.card V := htail ▸ hp.support_nodup.length_le_card
  have hp3 : 2 ^ k = 3 := by omega
  rcases le_or_gt k 1 with hk | hk
  · have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hk
    omega
  · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega

/-- Every finite simple graph on at most `3` vertices satisfies `SimpleGraph.SatisfiesErdosGyarfas`
vacuously, since every vertex has degree at most `Fintype.card V - 1 ≤ 2 < 3`. -/
theorem satisfiesErdosGyarfas_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : G.SatisfiesErdosGyarfas := by
  classical
  rintro _ ⟨v⟩ hdeg
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  have hdv : (G.neighborSet v).ncard = G.degree v := G.ncard_neighborSet v
  have h3 : 3 ≤ (G.neighborSet v).ncard := hdeg v
  omega

/-- The complete graph `completeGraph (Fin 4)` contains a power-of-two cycle (namely a `4`-cycle
of length `2 ^ 2`). -/
theorem hasPowerOfTwoCycle_completeGraph_four :
    (completeGraph (Fin 4)).HasPowerOfTwoCycle :=
  HasPowerOfTwoCycle.mono le_top
    ⟨0, cycleGraph.cycle 1, cycleGraph.isCycle_cycle, 2, by simp⟩

/-- The complete graph `completeGraph (Fin 4)` is `3`-regular. -/
theorem isRegularOfDegree_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
  simpa using IsRegularOfDegree.top (V := Fin 4)

/-- The complete graph `completeGraph (Fin 4)` satisfies `SimpleGraph.SatisfiesErdosGyarfas`. -/
theorem satisfiesErdosGyarfas_completeGraph_four :
    (completeGraph (Fin 4)).SatisfiesErdosGyarfas :=
  fun _ _ _ ↦ hasPowerOfTwoCycle_completeGraph_four

/-- The `3`-cycle `cycleGraph 3` contains no power-of-two cycle. -/
theorem not_hasPowerOfTwoCycle_cycleGraph_three :
    ¬ (cycleGraph 3).HasPowerOfTwoCycle :=
  not_hasPowerOfTwoCycle_of_card_le_three (cycleGraph 3) (by simp)

/-- The `3`-cycle `cycleGraph 3` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_three :
    (cycleGraph 3).IsRegularOfDegree 2 :=
  fun v ↦ cycleGraph_degree_three_le (n := 0) (v := v)

/-- The `3`-cycle `cycleGraph 3` has minimum degree `2`. -/
theorem minDegree_cycleGraph_three :
    (cycleGraph 3).minDegree = 2 :=
  isRegularOfDegree_cycleGraph_three.minDegree_eq

/-- Sharpness of minimum degree `3` in `SimpleGraph.ErdosGyarfasConjecture`: there exists a
nonempty finite simple graph on `Fin n` with minimum degree `2` (namely `cycleGraph 3`) containing
no power-of-two cycle. -/
theorem exists_minDegree_two_not_hasPowerOfTwoCycle :
    ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.minDegree = 2 ∧ ¬ G.HasPowerOfTwoCycle :=
  ⟨3, inferInstance, cycleGraph 3, inferInstance,
    minDegree_cycleGraph_three, not_hasPowerOfTwoCycle_cycleGraph_three⟩

/-- Every edgeless graph `⊥ : SimpleGraph V` contains no power-of-two cycle. -/
theorem not_hasPowerOfTwoCycle_bot (V : Type*) :
    ¬ (⊥ : SimpleGraph V).HasPowerOfTwoCycle := by
  rintro ⟨_, p, hp, _⟩
  exact hp.isCircuit.ne_bot rfl

/-- The edgeless graph `⊥ : SimpleGraph (Fin 4)` contains no power-of-two cycle. -/
theorem not_hasPowerOfTwoCycle_bot_fin_four :
    ¬ (⊥ : SimpleGraph (Fin 4)).HasPowerOfTwoCycle :=
  not_hasPowerOfTwoCycle_bot (Fin 4)

end Witnesses

end SimpleGraph
