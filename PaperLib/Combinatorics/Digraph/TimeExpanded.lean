module

public import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Time-Expanded Digraphs and Temporal Walk Lifting

This module formalizes the classical Ford–Fulkerson time-expansion of a directed graph
`D : Digraph V` equipped with nonnegative integer transit times `τ : V → V → ℕ`:

1. **Timed vertex horizons and time-expanded digraphs (`Digraph.timedNodeSet`,
   `Digraph.timedNodeFinset`, `Digraph.timeExpandedMovement`, `Digraph.holdoverDigraph`,
   `Digraph.timeExpanded`, `Digraph.infiniteTimeExpanded`)**:
   replicates `V` across discrete times `0, …, T` (or all of `ℕ`), adding movement arcs
   `((u, t), (v, t + τ u v))` and unit holdover arcs `((v, t), (v, t + 1))`.
2. **Structural properties (`Digraph.timeExpandedMovement_inf_holdoverDigraph`,
   `Digraph.IsLoopless.timeExpanded`, `Digraph.isAcyclic_infiniteTimeExpanded`,
   `Digraph.isAcyclic_timeExpanded`)**:
   monotonicity in the base digraph and horizon `T`, disjointness of movement and holdover arcs on
   loopless base digraphs, looplessness inheritance, and acyclicity under strictly positive transit
   times under standard Lean axioms.
3. **Temporal walk projection and lifting (`Digraph.walkDuration`,
   `Digraph.exists_base_walk_of_infiniteTimeExpanded_walk`,
   `Digraph.exists_base_walk_of_timeExpanded_walk`,
   `Digraph.exists_timeExpanded_walk_of_base_walk`)**:
   equivalence between feasible arrival horizons in `D.timeExpanded τ T` and transit durations of
   directed walks in `D`.

## Main declarations

- `Digraph.timedNodeSet`, `Digraph.timedNodeFinset`, `Digraph.card_timedNodeFinset`
- `Digraph.timeExpandedMovement`, `Digraph.infiniteTimeExpandedMovement`,
  `Digraph.holdoverDigraph`, `Digraph.infiniteHoldoverDigraph`,
  `Digraph.timeExpanded`, `Digraph.infiniteTimeExpanded`
- `Digraph.infiniteTimeExpandedMovement_inf_infiniteHoldoverDigraph`,
  `Digraph.timeExpandedMovement_inf_holdoverDigraph`,
  `Digraph.IsLoopless.infiniteTimeExpanded`, `Digraph.IsLoopless.timeExpanded`,
  `Digraph.isAcyclic_infiniteTimeExpanded`, `Digraph.isAcyclic_timeExpanded`
- `Digraph.walkDuration`, `Digraph.exists_base_walk_of_infiniteTimeExpanded_walk`,
  `Digraph.exists_base_walk_of_timeExpanded_walk`,
  `Digraph.exists_timeExpanded_walk_of_base_walk`,
  `Digraph.exists_fin_three_timeExpanded_witness`
-/

public section

namespace Digraph

open Relation

universe u

section Definitions

variable (V : Type u)

/-- The set of timed vertices `(v, t)` with `t ≤ T`. -/
def timedNodeSet (T : ℕ) : Set (V × ℕ) :=
  {p : V × ℕ | p.2 ≤ T}

theorem timedNodeSet_def (T : ℕ) : timedNodeSet V T = {p : V × ℕ | p.2 ≤ T} := by rfl

@[simp, grind =]
theorem mem_timedNodeSet_iff {V : Type u} {T : ℕ} {p : V × ℕ} :
    p ∈ timedNodeSet V T ↔ p.2 ≤ T := Iff.rfl

theorem timedNodeSet_mono {V : Type u} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    timedNodeSet V T₁ ⊆ timedNodeSet V T₂ :=
  fun _ hp ↦ le_trans hp hT

/-- The finite set of timed vertices `V × {0, …, T}` when `V` is finite. -/
def timedNodeFinset [Fintype V] (T : ℕ) : Finset (V × ℕ) :=
  Finset.univ ×ˢ Finset.Iic T

theorem timedNodeFinset_def [Fintype V] (T : ℕ) :
    timedNodeFinset V T = Finset.univ ×ˢ Finset.Iic T := by rfl

@[simp, grind =]
theorem mem_timedNodeFinset_iff {V : Type u} [Fintype V] {T : ℕ} {p : V × ℕ} :
    p ∈ timedNodeFinset V T ↔ p.2 ≤ T := by
  simp [timedNodeFinset_def]

@[simp]
theorem coe_timedNodeFinset [Fintype V] (T : ℕ) :
    (timedNodeFinset V T : Set (V × ℕ)) = timedNodeSet V T := by
  ext p
  simp

/-- The finite timed vertex horizon `V × {0, …, T}` has cardinality `|V| * (T + 1)`. -/
@[simp]
theorem card_timedNodeFinset [Fintype V] (T : ℕ) :
    (timedNodeFinset V T).card = Fintype.card V * (T + 1) := by
  simp [timedNodeFinset_def]

/-- The finite-horizon unit holdover digraph on `V × ℕ`, connecting `(v, t)` to `(v, t + 1)`
whenever `t < T`. -/
def holdoverDigraph (T : ℕ) : Digraph (V × ℕ) where
  Adj p q := q.1 = p.1 ∧ p.2 < T ∧ q.2 = p.2 + 1

theorem holdoverDigraph_def (T : ℕ) :
    holdoverDigraph V T = ⟨fun p q ↦ q.1 = p.1 ∧ p.2 < T ∧ q.2 = p.2 + 1⟩ := by rfl

@[simp, grind =]
theorem holdoverDigraph_adj {V : Type u} {T : ℕ} (p q : V × ℕ) :
    (holdoverDigraph V T).Adj p q ↔ q.1 = p.1 ∧ p.2 < T ∧ q.2 = p.2 + 1 := Iff.rfl

instance instDecidableRelHoldoverDigraphAdj [DecidableEq V] (T : ℕ) :
    DecidableRel (holdoverDigraph V T).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (q.1 = p.1 ∧ p.2 < T ∧ q.2 = p.2 + 1))

/-- The infinite-horizon unit holdover digraph on `V × ℕ`, connecting `(v, t)` to `(v, t + 1)` for
all `t : ℕ`. -/
def infiniteHoldoverDigraph : Digraph (V × ℕ) where
  Adj p q := q.1 = p.1 ∧ q.2 = p.2 + 1

theorem infiniteHoldoverDigraph_def :
    infiniteHoldoverDigraph V = ⟨fun p q ↦ q.1 = p.1 ∧ q.2 = p.2 + 1⟩ := by rfl

@[simp, grind =]
theorem infiniteHoldoverDigraph_adj {V : Type u} (p q : V × ℕ) :
    (infiniteHoldoverDigraph V).Adj p q ↔ q.1 = p.1 ∧ q.2 = p.2 + 1 := Iff.rfl

instance instDecidableRelInfiniteHoldoverDigraphAdj [DecidableEq V] :
    DecidableRel (infiniteHoldoverDigraph V).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (q.1 = p.1 ∧ q.2 = p.2 + 1))

end Definitions

section MovementAndExpansion

variable {V : Type u}

/-- The finite-horizon movement digraph of `D` under transit times `τ` and horizon `T`, containing
`((u, t₁), (v, t₂))` iff `D.Adj u v`, `t₁ + τ u v ≤ T`, and `t₂ = t₁ + τ u v`. -/
def timeExpandedMovement (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) : Digraph (V × ℕ) where
  Adj p q := D.Adj p.1 q.1 ∧ p.2 + τ p.1 q.1 ≤ T ∧ q.2 = p.2 + τ p.1 q.1

theorem timeExpandedMovement_def (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) :
    D.timeExpandedMovement τ T =
      ⟨fun p q ↦ D.Adj p.1 q.1 ∧ p.2 + τ p.1 q.1 ≤ T ∧ q.2 = p.2 + τ p.1 q.1⟩ := by rfl

@[simp, grind =]
theorem timeExpandedMovement_adj (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) (p q : V × ℕ) :
    (D.timeExpandedMovement τ T).Adj p q ↔
      D.Adj p.1 q.1 ∧ p.2 + τ p.1 q.1 ≤ T ∧ q.2 = p.2 + τ p.1 q.1 := Iff.rfl

instance instDecidableRelTimeExpandedMovementAdj (D : Digraph V) [DecidableRel D.Adj]
    (τ : V → V → ℕ) (T : ℕ) : DecidableRel (D.timeExpandedMovement τ T).Adj :=
  fun p q ↦
    inferInstanceAs (Decidable (D.Adj p.1 q.1 ∧ p.2 + τ p.1 q.1 ≤ T ∧ q.2 = p.2 + τ p.1 q.1))

/-- The infinite-horizon movement digraph of `D` under transit times `τ`, containing
`((u, t₁), (v, t₂))` iff `D.Adj u v` and `t₂ = t₁ + τ u v`. -/
def infiniteTimeExpandedMovement (D : Digraph V) (τ : V → V → ℕ) : Digraph (V × ℕ) where
  Adj p q := D.Adj p.1 q.1 ∧ q.2 = p.2 + τ p.1 q.1

theorem infiniteTimeExpandedMovement_def (D : Digraph V) (τ : V → V → ℕ) :
    D.infiniteTimeExpandedMovement τ =
      ⟨fun p q ↦ D.Adj p.1 q.1 ∧ q.2 = p.2 + τ p.1 q.1⟩ := by rfl

@[simp, grind =]
theorem infiniteTimeExpandedMovement_adj (D : Digraph V) (τ : V → V → ℕ) (p q : V × ℕ) :
    (D.infiniteTimeExpandedMovement τ).Adj p q ↔ D.Adj p.1 q.1 ∧ q.2 = p.2 + τ p.1 q.1 :=
  Iff.rfl

instance instDecidableRelInfiniteTimeExpandedMovementAdj (D : Digraph V) [DecidableRel D.Adj]
    (τ : V → V → ℕ) : DecidableRel (D.infiniteTimeExpandedMovement τ).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (D.Adj p.1 q.1 ∧ q.2 = p.2 + τ p.1 q.1))

/-- The Ford–Fulkerson finite-horizon time-expanded digraph `D_T = (N_T, A_T ∪ H_T)`. -/
def timeExpanded (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) : Digraph (V × ℕ) :=
  D.timeExpandedMovement τ T ⊔ holdoverDigraph V T

theorem timeExpanded_def (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) :
    D.timeExpanded τ T = D.timeExpandedMovement τ T ⊔ holdoverDigraph V T := by rfl

@[simp, grind =]
theorem timeExpanded_adj (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) (p q : V × ℕ) :
    (D.timeExpanded τ T).Adj p q ↔
      (D.Adj p.1 q.1 ∧ p.2 + τ p.1 q.1 ≤ T ∧ q.2 = p.2 + τ p.1 q.1) ∨
        (q.1 = p.1 ∧ p.2 < T ∧ q.2 = p.2 + 1) := by
  simp [timeExpanded_def, sup_adj]

instance instDecidableRelTimeExpandedAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (τ : V → V → ℕ) (T : ℕ) : DecidableRel (D.timeExpanded τ T).Adj := by
  rw [timeExpanded_def]
  infer_instance

/-- The Ford–Fulkerson infinite-horizon time-expanded digraph `D_∞`. -/
def infiniteTimeExpanded (D : Digraph V) (τ : V → V → ℕ) : Digraph (V × ℕ) :=
  D.infiniteTimeExpandedMovement τ ⊔ infiniteHoldoverDigraph V

theorem infiniteTimeExpanded_def (D : Digraph V) (τ : V → V → ℕ) :
    D.infiniteTimeExpanded τ = D.infiniteTimeExpandedMovement τ ⊔ infiniteHoldoverDigraph V := by
  rfl

@[simp, grind =]
theorem infiniteTimeExpanded_adj (D : Digraph V) (τ : V → V → ℕ) (p q : V × ℕ) :
    (D.infiniteTimeExpanded τ).Adj p q ↔
      (D.Adj p.1 q.1 ∧ q.2 = p.2 + τ p.1 q.1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) := by
  simp [infiniteTimeExpanded_def, sup_adj]

instance instDecidableRelInfiniteTimeExpandedAdj [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (τ : V → V → ℕ) : DecidableRel (D.infiniteTimeExpanded τ).Adj := by
  rw [infiniteTimeExpanded_def]
  infer_instance

/-- Every finite-horizon time-expanded digraph embeds as a subdigraph of the infinite-horizon
time-expanded digraph. -/
theorem timeExpanded_le_infiniteTimeExpanded (D : Digraph V) (τ : V → V → ℕ) (T : ℕ) :
    D.timeExpanded τ T ≤ D.infiniteTimeExpanded τ := by
  intro p q hpq
  rcases (timeExpanded_adj D τ T p q).mp hpq with ⟨hadj, _, ht⟩ | ⟨heq, _, ht⟩
  · exact (infiniteTimeExpanded_adj D τ p q).mpr (Or.inl ⟨hadj, ht⟩)
  · exact (infiniteTimeExpanded_adj D τ p q).mpr (Or.inr ⟨heq, ht⟩)

/-- Monotonicity of finite-horizon time-expansion in both the base digraph and the horizon `T`. -/
theorem timeExpanded_mono {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (τ : V → V → ℕ)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) : D₁.timeExpanded τ T₁ ≤ D₂.timeExpanded τ T₂ := by
  intro p q hpq
  rcases (timeExpanded_adj D₁ τ T₁ p q).mp hpq with ⟨hadj, hle, ht⟩ | ⟨heq, hlt, ht⟩
  · exact (timeExpanded_adj D₂ τ T₂ p q).mpr
      (Or.inl ⟨hD hadj, le_trans hle hT, ht⟩)
  · exact (timeExpanded_adj D₂ τ T₂ p q).mpr
      (Or.inr ⟨heq, lt_of_lt_of_le hlt hT, ht⟩)

/-- Every arc of `D.timeExpanded τ T` is nondecreasing in time and bounded above by `T`. -/
theorem timeExpanded_adj_le_horizon {D : Digraph V} {τ : V → V → ℕ} {T : ℕ} {p q : V × ℕ}
    (hpq : (D.timeExpanded τ T).Adj p q) : p.2 ≤ q.2 ∧ q.2 ≤ T := by
  rcases (timeExpanded_adj D τ T p q).mp hpq with ⟨_, hle, ht⟩ | ⟨_, hlt, ht⟩ <;> omega

theorem infiniteTimeExpanded_adj_time_le {D : Digraph V} {τ : V → V → ℕ} {p q : V × ℕ}
    (hpq : (D.infiniteTimeExpanded τ).Adj p q) : p.2 ≤ q.2 := by
  rcases (infiniteTimeExpanded_adj D τ p q).mp hpq with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega

/-- On a loopless base digraph, movement arcs and holdover arcs in `D_∞` are disjoint. -/
theorem infiniteTimeExpandedMovement_inf_infiniteHoldoverDigraph {D : Digraph V}
    (hD : D.IsLoopless) (τ : V → V → ℕ) :
    D.infiniteTimeExpandedMovement τ ⊓ infiniteHoldoverDigraph V = ⊥ := by
  rw [← adj_inj]
  funext p q
  simp only [inf_adj, infiniteTimeExpandedMovement_adj, infiniteHoldoverDigraph_adj, bot_adj,
    eq_iff_iff, iff_false]
  rintro ⟨⟨hadj, _⟩, ⟨heq, _⟩⟩
  exact hD.ne_of_adj hadj heq.symm

/-- On a loopless base digraph, finite-horizon movement arcs and holdover arcs are disjoint. -/
theorem timeExpandedMovement_inf_holdoverDigraph {D : Digraph V} (hD : D.IsLoopless)
    (τ : V → V → ℕ) (T : ℕ) :
    D.timeExpandedMovement τ T ⊓ holdoverDigraph V T = ⊥ := by
  rw [← adj_inj]
  funext p q
  simp only [inf_adj, timeExpandedMovement_adj, holdoverDigraph_adj, bot_adj, eq_iff_iff,
    iff_false]
  rintro ⟨⟨hadj, _, _⟩, ⟨heq, _, _⟩⟩
  exact hD.ne_of_adj hadj heq.symm

/-- If `D` is loopless, then `D.infiniteTimeExpanded τ` is loopless. -/
theorem IsLoopless.infiniteTimeExpanded {D : Digraph V} (hD : D.IsLoopless) (τ : V → V → ℕ) :
    (D.infiniteTimeExpanded τ).IsLoopless := by
  rw [isLoopless_iff]
  rintro ⟨v, t⟩ hp
  rcases (infiniteTimeExpanded_adj D τ (v, t) (v, t)).mp hp with ⟨hadj, _⟩ | ⟨_, ht⟩
  · exact hD.not_adj_self v hadj
  · omega

/-- If `D` is loopless, then `D.timeExpanded τ T` is loopless. -/
theorem IsLoopless.timeExpanded {D : Digraph V} (hD : D.IsLoopless) (τ : V → V → ℕ) (T : ℕ) :
    (D.timeExpanded τ T).IsLoopless :=
  (hD.infiniteTimeExpanded τ).anti (timeExpanded_le_infiniteTimeExpanded D τ T)

private lemma infiniteTimeExpanded_time_lt_of_transGen {D : Digraph V} {τ : V → V → ℕ}
    (hτ : ∀ u v, D.Adj u v → 0 < τ u v) {p q : V × ℕ}
    (hpq : TransGen (D.infiniteTimeExpanded τ).Adj p q) : p.2 < q.2 := by
  induction hpq with
  | single h =>
    rcases (infiniteTimeExpanded_adj D τ p _).mp h with ⟨hadj, ht⟩ | ⟨_, ht⟩
    · have hpos := hτ p.1 _ hadj
      omega
    · omega
  | tail _ h ih =>
    rcases (infiniteTimeExpanded_adj D τ _ _).mp h with ⟨hadj, ht⟩ | ⟨_, ht⟩
    · have hpos := hτ _ _ hadj
      omega
    · omega

/-- When every arc of `D` has strictly positive transit time, `D.infiniteTimeExpanded τ` is
acyclic. -/
theorem isAcyclic_infiniteTimeExpanded {D : Digraph V} {τ : V → V → ℕ}
    (hτ : ∀ u v, D.Adj u v → 0 < τ u v) : (D.infiniteTimeExpanded τ).IsAcyclic := by
  rw [isAcyclic_iff]
  intro p hp
  exact lt_irrefl p.2 (infiniteTimeExpanded_time_lt_of_transGen hτ hp)

/-- When every arc of `D` has strictly positive transit time, `D.timeExpanded τ T` is acyclic. -/
theorem isAcyclic_timeExpanded {D : Digraph V} {τ : V → V → ℕ}
    (hτ : ∀ u v, D.Adj u v → 0 < τ u v) (T : ℕ) : (D.timeExpanded τ T).IsAcyclic :=
  (isAcyclic_infiniteTimeExpanded hτ).anti (timeExpanded_le_infiniteTimeExpanded D τ T)

end MovementAndExpansion

section WalkProjectionAndLifting

variable {V : Type u}

/-- Total transit duration of a directed walk in `D` under arc transit times `τ`. -/
def walkDuration {D : Digraph V} (τ : V → V → ℕ) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : ℕ :=
  (p.arrows.map fun a ↦ τ a.1 a.2.1).sum

theorem walkDuration_def {D : Digraph V} (τ : V → V → ℕ) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    walkDuration τ p = (p.arrows.map fun a ↦ τ a.1 a.2.1).sum := by rfl

@[simp]
theorem walkDuration_nil {D : Digraph V} (τ : V → V → ℕ) (u : V) :
    walkDuration τ (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) = 0 := by
  simp [walkDuration_def]

@[simp]
theorem walkDuration_cons {D : Digraph V} (τ : V → V → ℕ) {u x v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u x) (e : D.AdjHom x v) :
    walkDuration τ (p.cons e) = walkDuration τ p + τ x v := by
  simp [walkDuration_def]

@[simp]
theorem walkDuration_comp {D : Digraph V} (τ : V → V → ℕ) {u x v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u x) (q : TauCeti.ArrowWalk D.AdjHom x v) :
    walkDuration τ (p.comp q) = walkDuration τ p + walkDuration τ q := by
  simp [walkDuration_def]

/-- Every directed walk in `D.infiniteTimeExpanded τ` from `(u, t₁)` to `(v, t₂)` projects to a
directed walk `p` in `D` from `u` to `v` with `t₁ + walkDuration τ p ≤ t₂`. -/
theorem exists_base_walk_of_infiniteTimeExpanded_walk {D : Digraph V} {τ : V → V → ℕ}
    {p₁ p₂ : V × ℕ} (W : TauCeti.ArrowWalk (D.infiniteTimeExpanded τ).AdjHom p₁ p₂) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom p₁.1 p₂.1, p₁.2 + walkDuration τ p ≤ p₂.2 := by
  induction W with
  | nil =>
    exact ⟨TauCeti.ArrowWalk.nil p₁.1, by simp⟩
  | @cons q r W' e ih =>
    rcases ih with ⟨p', hp'⟩
    rcases (infiniteTimeExpanded_adj D τ q r).mp e.down with ⟨hadj, ht⟩ | ⟨heq, ht⟩
    · refine ⟨p'.cons ⟨hadj⟩, ?_⟩
      simp only [walkDuration_cons]
      omega
    · cases r with
      | mk r₁ r₂ =>
        cases q with
        | mk q₁ q₂ =>
          dsimp at heq ht p' hp' ⊢
          subst heq
          exact ⟨p', by omega⟩

/-- Every directed walk in `D.timeExpanded τ T` from `(u, t₁)` to `(v, t₂)` projects to a
directed walk `p` in `D` from `u` to `v` with `t₁ + walkDuration τ p ≤ t₂`. -/
theorem exists_base_walk_of_timeExpanded_walk {D : Digraph V} {τ : V → V → ℕ} {T : ℕ}
    {p₁ p₂ : V × ℕ} (W : TauCeti.ArrowWalk (D.timeExpanded τ T).AdjHom p₁ p₂) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom p₁.1 p₂.1, p₁.2 + walkDuration τ p ≤ p₂.2 := by
  let φ : (D.timeExpanded τ T).Hom (D.infiniteTimeExpanded τ) :=
    ⟨id, fun h ↦ timeExpanded_le_infiniteTimeExpanded D τ T h⟩
  exact exists_base_walk_of_infiniteTimeExpanded_walk (φ.mapArrowWalk W)

private lemma exists_movement_walk_of_base_walk {D : Digraph V} {τ : V → V → ℕ} {T : ℕ}
    {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) (t₀ : ℕ) (ht : t₀ + walkDuration τ p ≤ T) :
    Nonempty
      (TauCeti.ArrowWalk (D.timeExpanded τ T).AdjHom (u, t₀) (v, t₀ + walkDuration τ p)) := by
  induction p with
  | nil =>
    have h0 : walkDuration (D := D) τ (TauCeti.ArrowWalk.nil u) = 0 :=
      walkDuration_nil τ u
    change Nonempty (TauCeti.ArrowWalk (D.timeExpanded τ T).AdjHom (u, t₀)
      (u, t₀ + walkDuration τ (TauCeti.ArrowWalk.nil u)))
    rw [h0, Nat.add_zero]
    exact ⟨TauCeti.ArrowWalk.nil (u, t₀)⟩
  | @cons x y p' e ih =>
    simp only [walkDuration_cons] at ht ⊢
    obtain ⟨W'⟩ := ih (by omega)
    have hadj : (D.timeExpanded τ T).Adj (x, t₀ + walkDuration τ p')
        (y, t₀ + (walkDuration τ p' + τ x y)) := by
      rw [timeExpanded_adj]
      exact Or.inl ⟨e.down, by dsimp; omega, by dsimp; omega⟩
    exact ⟨W'.cons ⟨hadj⟩⟩

private lemma exists_holdover_walk {D : Digraph V} {τ : V → V → ℕ} {T : ℕ}
    (v : V) {t₁ : ℕ} : ∀ {t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ T →
    Nonempty (TauCeti.ArrowWalk (D.timeExpanded τ T).AdjHom (v, t₁) (v, t₂)) := by
  intro t₂ h₁₂ h₂T
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₁₂
  induction k with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨TauCeti.ArrowWalk.nil (v, t₁)⟩
  | succ k ih =>
    obtain ⟨W'⟩ := ih (Nat.le_add_right t₁ k) (by omega)
    have hadj : (D.timeExpanded τ T).Adj (v, t₁ + k) (v, t₁ + (k + 1)) :=
      (timeExpanded_adj D τ T _ _).mpr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    exact ⟨W'.cons ⟨hadj⟩⟩

/-- Any base walk `p` in `D` from `u` to `v` satisfying `t₀ + walkDuration τ p ≤ t₁ ≤ T` lifts to
a directed walk in `D.timeExpanded τ T` from `(u, t₀)` to `(v, t₁)`. -/
theorem exists_timeExpanded_walk_of_base_walk {D : Digraph V} {τ : V → V → ℕ} {T : ℕ}
    {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) {t₀ t₁ : ℕ}
    (hdur : t₀ + walkDuration τ p ≤ t₁) (hT : t₁ ≤ T) :
    Nonempty (TauCeti.ArrowWalk (D.timeExpanded τ T).AdjHom (u, t₀) (v, t₁)) := by
  obtain ⟨W₁⟩ := exists_movement_walk_of_base_walk p t₀ (le_trans hdur hT)
  obtain ⟨W₂⟩ := exists_holdover_walk (D := D) (τ := τ) v hdur hT
  exact ⟨W₁.comp W₂⟩

/-- Concrete non-degenerate witness on `Fin 3` verifying acyclicity, movement-holdover
disjointness, and exact arrival-time reachability in `D.timeExpanded τ 3`. -/
theorem exists_fin_three_timeExpanded_witness :
    ∃ (D : Digraph (Fin 3)) (τ : Fin 3 → Fin 3 → ℕ),
      D.IsLoopless ∧ (D.timeExpanded τ 3).IsAcyclic ∧
      D.timeExpandedMovement τ 3 ⊓ holdoverDigraph (Fin 3) 3 = ⊥ ∧
      Nonempty (TauCeti.ArrowWalk (D.timeExpanded τ 3).AdjHom (0, 0) (2, 3)) ∧
      IsEmpty (TauCeti.ArrowWalk (D.timeExpanded τ 3).AdjHom (0, 0) (2, 1)) := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  let τ : Fin 3 → Fin 3 → ℕ := fun _ _ ↦ 1
  have hloop : D.IsLoopless := by
    rw [isLoopless_iff]
    intro v hv
    rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
  have hpos : ∀ u v, D.Adj u v → 0 < τ u v := fun _ _ _ ↦ Nat.zero_lt_one
  refine ⟨D, τ, hloop, isAcyclic_timeExpanded hpos 3,
    timeExpandedMovement_inf_holdoverDigraph hloop τ 3, ?_, ?_⟩
  · have h01 : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : D.Adj 1 2 := Or.inr ⟨rfl, rfl⟩
    let p : TauCeti.ArrowWalk D.AdjHom 0 2 :=
      ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) 0).cons ⟨h01⟩).cons ⟨h12⟩
    have hp : 0 + walkDuration τ p ≤ 3 := by
      simp [p, τ]
    exact exists_timeExpanded_walk_of_base_walk p hp (by omega)
  · refine ⟨fun W ↦ ?_⟩
    obtain ⟨p, hp⟩ := exists_base_walk_of_timeExpanded_walk W
    cases p with
    | @cons x _ p' e =>
      cases p' with
      | nil =>
        rcases e.down with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
      | @cons y _ p'' e' =>
        simp only [walkDuration_cons, τ] at hp
        omega

end WalkProjectionAndLifting

end Digraph
