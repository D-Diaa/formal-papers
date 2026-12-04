module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# Rooted Butcher Trees, Elementary Weights, and Simplifying Assumptions

Rooted Butcher trees (`NumericalAnalysis.ButcherTree`), tree order and tree density, Runge–Kutta
stage vectors $\Phi(t)$ and elementary weights $\varphi(t)$, algebraic Butcher tree order conditions
(`ButcherTableau.HasButcherOrder`), Butcher's internal consistency simplifying assumption $D(q)$
(`ButcherTableau.HasInternalConsistencyOrder`), Butcher's fundamental simplifying-assumption
order-reduction theorem ($B(p)$, $C(q)$, $D(r)$ with $p \le q + r + 1$ and $p \le 2q + 2$),
explicit Runge–Kutta stage-order and $C(q)$/$D(q)$ impossibility barriers for $q \ge 2$, and
concrete positive and negative witnesses on Forward Euler, Heun RK2, Shu–Osher RK3, and Implicit
Midpoint tableaus.

## Main declarations

- `NumericalAnalysis.ButcherTree`, `NumericalAnalysis.ButcherTree.leaf`,
  `NumericalAnalysis.ButcherTree.bushy`, `NumericalAnalysis.ButcherTree.tall`,
  `NumericalAnalysis.ButcherTree.ind`, `NumericalAnalysis.ButcherTree.order`,
  `NumericalAnalysis.ButcherTree.internalNodes`, `NumericalAnalysis.ButcherTree.density`,
  `NumericalAnalysis.ButcherTree.order_leaf`, `NumericalAnalysis.ButcherTree.order_bushy`,
  `NumericalAnalysis.ButcherTree.order_tall`, `NumericalAnalysis.ButcherTree.order_mem_children_lt`,
  `NumericalAnalysis.ButcherTree.one_le_order`, `NumericalAnalysis.ButcherTree.one_le_density`,
  `NumericalAnalysis.ButcherTree.density_pos`, `NumericalAnalysis.ButcherTree.density_leaf`,
  `NumericalAnalysis.ButcherTree.density_bushy`, `NumericalAnalysis.ButcherTree.density_tall`.
- `NumericalAnalysis.ButcherTree.stageVector`, `NumericalAnalysis.ButcherTree.elementaryWeight`,
  `NumericalAnalysis.ButcherTree.stageVector_leaf`,
  `NumericalAnalysis.ButcherTree.stageVector_node`,
  `NumericalAnalysis.ButcherTree.stageVector_bushy`,
  `NumericalAnalysis.ButcherTree.stageVector_tall_eq_pow_mulVec`,
  `NumericalAnalysis.ButcherTree.elementaryWeight_leaf`,
  `NumericalAnalysis.ButcherTree.elementaryWeight_bushy`,
  `NumericalAnalysis.ButcherTree.elementaryWeight_tall_two`.
- `ButcherTableau.HasButcherOrder`, `ButcherTableau.HasButcherOrder.mono`,
  `ButcherTableau.HasButcherOrder.hasQuadratureOrder`, `ButcherTableau.hasButcherOrder_one_iff`,
  `ButcherTableau.hasButcherOrder_two_iff`, `ButcherTableau.hasButcherOrder_three_iff`,
  `ButcherTableau.IsExplicit.order_le_stages`, `ButcherTableau.IsExplicit.not_hasButcherOrder_succ`.
- `ButcherTableau.HasInternalConsistencyOrder`,
  `ButcherTableau.HasInternalConsistencyOrder.mono`,
  `ButcherTableau.hasStageOrder_one_iff_isNodeConsistent`,
  `ButcherTableau.HasInternalConsistencyOrder.hasQuadratureOrder_succ`,
  `ButcherTableau.hasButcherOrder_of_simplifying`,
  `ButcherTableau.isOrderThree_of_hasInternalConsistencyOrder_one`.
- `ButcherTableau.IsExplicit.nodes_eq_zero_of_hasStageOrder`,
  `ButcherTableau.IsExplicit.not_hasStageOrder_two`,
  `ButcherTableau.IsExplicit.weights_mul_one_sub_nodes_eq_zero_of_hasInternalConsistencyOrder`,
  `ButcherTableau.IsExplicit.not_hasInternalConsistencyOrder_two`.
- `ButcherTableau.forwardEulerTableau_hasButcherOrder_one`,
  `ButcherTableau.not_forwardEulerTableau_hasButcherOrder_two`,
  `ButcherTableau.not_forwardEulerTableau_hasInternalConsistencyOrder_one`,
  `ButcherTableau.not_forwardEulerTableau_hasInternalConsistencyOrder_two`,
  `ButcherTableau.heunTableau_hasButcherOrder_two`,
  `ButcherTableau.not_heunTableau_hasButcherOrder_three`,
  `ButcherTableau.heunTableau_hasInternalConsistencyOrder_one`,
  `ButcherTableau.not_heunTableau_hasInternalConsistencyOrder_two`,
  `ButcherTableau.shuOsherRK3Tableau_hasButcherOrder_three`,
  `ButcherTableau.not_shuOsherRK3Tableau_hasButcherOrder_four`,
  `ButcherTableau.not_shuOsherRK3Tableau_hasInternalConsistencyOrder_one`,
  `ButcherTableau.implicitMidpointTableau_hasButcherOrder_two`,
  `ButcherTableau.not_implicitMidpointTableau_hasButcherOrder_three`,
  `ButcherTableau.implicitMidpointTableau_hasInternalConsistencyOrder_one`,
  `ButcherTableau.not_implicitMidpointTableau_hasInternalConsistencyOrder_two`,
  `ButcherTableau.exists_isExplicit_and_hasStageOrder`,
  `ButcherTableau.exists_isExplicit_and_hasInternalConsistencyOrder`.
-/

@[expose] public section

open scoped Matrix

/-! ### Rooted Butcher Trees, Order, and Density -/

namespace NumericalAnalysis

/-- Rooted ordered Butcher tree `t = [t₁, …, t_m]` encoded inductively by its list of child
subtrees. The unique empty-children node `.node []` represents the single-vertex leaf tree `τ`. -/
inductive ButcherTree : Type where
  | node (children : List ButcherTree) : ButcherTree

namespace ButcherTree

/-- The single-vertex leaf tree `τ = []`. -/
def leaf : ButcherTree := .node []

lemma leaf_def : leaf = .node [] := rfl

/-- The bushy Butcher tree `τ^k = [τ, …, τ]` of order `k + 1` with `k` leaf children. -/
def bushy (k : ℕ) : ButcherTree := .node (List.replicate k leaf)

lemma bushy_def (k : ℕ) : bushy k = .node (List.replicate k leaf) := rfl

@[simp, grind =] lemma bushy_zero : bushy 0 = leaf := rfl

lemma bushy_succ (k : ℕ) : bushy (k + 1) = .node (leaf :: List.replicate k leaf) := rfl

/-- The tall (linear-chain) Butcher tree of height `k` and order `k + 1`, with `tall 0 = leaf`
and `tall (k + 1) = [tall k]`. -/
def tall : ℕ → ButcherTree
  | 0 => leaf
  | k + 1 => .node [tall k]

lemma tall_def (k : ℕ) : tall k = match k with | 0 => leaf | m + 1 => .node [tall m] := by
  cases k <;> rfl

@[simp, grind =] lemma tall_zero : tall 0 = leaf := rfl

@[simp, grind =] lemma tall_succ (k : ℕ) : tall (k + 1) = .node [tall k] := rfl

lemma tall_one_eq_bushy_one : tall 1 = bushy 1 := rfl

/-- Structural induction principle for `ButcherTree`: to prove `P t` for all `t`, it suffices to
show `P (.node cs)` assuming `P u` for every child `u ∈ cs`. -/
@[elab_as_elim]
theorem ind {P : ButcherTree → Prop}
    (hnode : ∀ cs : List ButcherTree, (∀ u ∈ cs, P u) → P (.node cs)) (t : ButcherTree) : P t := by
  suffices hrec : ∀ n : ℕ, ∀ u : ButcherTree, sizeOf u ≤ n → P u from hrec (sizeOf t) t le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u with
    | node cs =>
      have hpos : 0 < sizeOf (node cs) := by simp
      omega
  | succ m ih =>
    intro u hu
    cases u with
    | node cs =>
      refine hnode cs fun v hv ↦ ih v ?_
      have hv_lt : sizeOf v < sizeOf (node cs) := by
        have h1 : sizeOf v < sizeOf cs := List.sizeOf_lt_of_mem hv
        simp only [node.sizeOf_spec]
        omega
      omega

/-- The order `|t|` (vertex count) of a Butcher tree `t`, satisfying
`|node cs| = 1 + ∑ u ∈ cs, |u|`. -/
def order : ButcherTree → ℕ
  | .node cs => 1 + (cs.map order).sum

lemma order_def (t : ButcherTree) :
    t.order = match t with | .node cs => 1 + (cs.map order).sum := by
  cases t with
  | node cs => rw [order]

@[simp, grind =] lemma order_node (cs : List ButcherTree) :
    (node cs).order = 1 + (cs.map order).sum := by
  rw [order]

@[simp, grind =] lemma order_leaf : leaf.order = 1 := by
  rw [leaf_def, order_node]
  simp

/-- Every Butcher tree has order at least `1`. -/
theorem one_le_order (t : ButcherTree) : 1 ≤ t.order := by
  cases t with
  | node cs =>
    rw [order_node]
    exact Nat.le_add_right 1 _

/-- Every Butcher tree has strictly positive order. -/
theorem order_pos (t : ButcherTree) : 0 < t.order := t.one_le_order

/-- Every child `u ∈ cs` has strictly smaller order than `.node cs`. -/
theorem order_mem_children_lt {cs : List ButcherTree} {u : ButcherTree} (hu : u ∈ cs) :
    u.order < (node cs).order := by
  rw [order_node]
  have hle : u.order ≤ (cs.map order).sum := List.le_sum_of_mem (List.mem_map_of_mem hu)
  omega

/-- The bushy tree `bushy k` has order `k + 1`. -/
@[simp, grind =] lemma order_bushy (k : ℕ) : (bushy k).order = k + 1 := by
  rw [bushy_def, order_node, List.map_replicate, order_leaf, List.sum_replicate, smul_eq_mul,
    mul_one, Nat.add_comm]

/-- The tall tree `tall k` has order `k + 1`. -/
@[simp, grind =] lemma order_tall (k : ℕ) : (tall k).order = k + 1 := by
  induction k with
  | zero => simp
  | succ m ih => simp [ih, Nat.add_comm]

/-- Number of non-leaf (internal) nodes of a Butcher tree `t`: `0` at `leaf`, and
`1 + ∑ u ∈ cs, internalNodes u` whenever `cs ≠ []`. -/
def internalNodes : ButcherTree → ℕ
  | .node [] => 0
  | .node (c :: cs) => 1 + c.internalNodes + (cs.map internalNodes).sum

lemma internalNodes_def (t : ButcherTree) :
    t.internalNodes = match t with
      | .node [] => 0
      | .node (c :: cs) => 1 + c.internalNodes + (cs.map internalNodes).sum := by
  cases t with
  | node cs =>
    cases cs with
    | nil => rw [internalNodes]
    | cons c rest => rw [internalNodes]

@[simp, grind =] lemma internalNodes_leaf : leaf.internalNodes = 0 := by
  rw [leaf_def, internalNodes]

lemma internalNodes_node_cons (c : ButcherTree) (cs : List ButcherTree) :
    (node (c :: cs)).internalNodes = 1 + ((c :: cs).map internalNodes).sum := by
  rw [internalNodes]
  simp only [List.map_cons, List.sum_cons]
  omega

lemma internalNodes_node_of_ne_nil {cs : List ButcherTree} (hcs : cs ≠ []) :
    (node cs).internalNodes = 1 + (cs.map internalNodes).sum := by
  cases cs with
  | nil => exact (hcs rfl).elim
  | cons c rest => exact internalNodes_node_cons c rest

lemma internalNodes_eq_zero_iff (t : ButcherTree) : t.internalNodes = 0 ↔ t = leaf := by
  cases t with
  | node cs =>
    cases cs with
    | nil => rw [← leaf_def]; simp
    | cons c rest =>
      rw [internalNodes_node_cons]
      refine ⟨fun h ↦ by omega, fun h ↦ by cases h⟩

@[simp, grind =] lemma internalNodes_bushy_succ (k : ℕ) : (bushy (k + 1)).internalNodes = 1 := by
  rw [bushy_succ, internalNodes_node_cons]
  simp

/-- The density `γ(t)` of a Butcher tree `t`, defined recursively by
`γ(node cs) = |node cs| * ∏ u ∈ cs, γ(u)`. -/
def density : ButcherTree → ℕ
  | .node cs => (node cs).order * (cs.map density).prod

lemma density_def (t : ButcherTree) :
    t.density = match t with | .node cs => (node cs).order * (cs.map density).prod := by
  cases t with
  | node cs => rw [density]

@[simp, grind =] lemma density_node (cs : List ButcherTree) :
    (node cs).density = (node cs).order * (cs.map density).prod := by
  rw [density]

@[simp, grind =] lemma density_leaf : leaf.density = 1 := by
  rw [leaf_def, density_node]
  simp

/-- Every Butcher tree has density at least `1`. -/
theorem one_le_density (t : ButcherTree) : 1 ≤ t.density := by
  induction t using ButcherTree.ind with
  | hnode cs ih =>
    rw [density_node]
    have hprod : 1 ≤ (cs.map density).prod := by
      induction cs with
      | nil => simp
      | cons c rest ih_list =>
        rw [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (ih c (by simp)) (ih_list fun u hu ↦ ih u (by simp [hu]))
    exact Nat.mul_pos (node cs).order_pos hprod

/-- Every Butcher tree has strictly positive density. -/
theorem density_pos (t : ButcherTree) : 0 < t.density := t.one_le_density

/-- The bushy tree `bushy k` has density `k + 1`. -/
@[simp, grind =] lemma density_bushy (k : ℕ) : (bushy k).density = k + 1 := by
  rw [bushy_def, density_node, ← bushy_def, order_bushy, List.map_replicate, density_leaf,
    List.prod_replicate, one_pow, mul_one]

/-- The tall tree `tall k` has density `(k + 1)!`. -/
@[simp, grind =] lemma density_tall (k : ℕ) : (tall k).density = (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [tall_succ, density_node, ← tall_succ, order_tall, List.map_singleton, List.prod_singleton,
      ih, Nat.factorial_succ (m + 1)]

/-- Characterization of order-1 Butcher trees: `t.order = 1` iff `t = leaf`. -/
theorem order_eq_one_iff {t : ButcherTree} : t.order = 1 ↔ t = leaf := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ order_leaf⟩
  cases t with
  | node cs =>
    cases cs with
    | nil => rfl
    | cons u rest =>
      rw [order_node, List.map_cons, List.sum_cons] at ht
      have hu := u.one_le_order
      omega

/-- Characterization of Butcher trees of order `≤ 1`: `t.order ≤ 1` iff `t = leaf`. -/
theorem order_le_one_iff {t : ButcherTree} : t.order ≤ 1 ↔ t = leaf :=
  ⟨fun h ↦ order_eq_one_iff.mp (le_antisymm h t.one_le_order), fun h ↦ by simp [h]⟩

/-- Characterization of order-2 Butcher trees: `t.order = 2` iff `t = .node [leaf]`. -/
theorem order_eq_two_iff {t : ButcherTree} : t.order = 2 ↔ t = node [leaf] := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ by simp [ht]⟩
  cases t with
  | node cs =>
    cases cs with
    | nil => simp at ht
    | cons u rest =>
      cases rest with
      | nil =>
        rw [order_node, List.map_singleton, List.sum_singleton] at ht
        have hu : u = leaf := order_eq_one_iff.mp (by omega)
        simp [hu]
      | cons v tail =>
        rw [order_node, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at ht
        have hu := u.one_le_order
        have hv := v.one_le_order
        omega

/-- Characterization of Butcher trees of order `≤ 2`. -/
theorem order_le_two_iff {t : ButcherTree} : t.order ≤ 2 ↔ t = leaf ∨ t = bushy 1 := by
  refine ⟨fun ht ↦ ?_, ?_⟩
  · have hcases : t.order = 1 ∨ t.order = 2 := by have := t.one_le_order; omega
    rcases hcases with h1 | h2
    · exact Or.inl (order_eq_one_iff.mp h1)
    · exact Or.inr (order_eq_two_iff.mp h2)
  · rintro (rfl | rfl) <;> simp

/-- Characterization of order-3 Butcher trees: `t.order = 3` iff `t = bushy 2 ∨ t = tall 2`. -/
theorem order_eq_three_iff {t : ButcherTree} : t.order = 3 ↔ t = bushy 2 ∨ t = tall 2 := by
  refine ⟨fun ht ↦ ?_, ?_⟩
  · cases t with
    | node cs =>
      cases cs with
      | nil => simp at ht
      | cons u rest =>
        cases rest with
        | nil =>
          rw [order_node, List.map_singleton, List.sum_singleton] at ht
          have hu : u = node [leaf] := order_eq_two_iff.mp (by omega)
          exact Or.inr (by simp [hu, tall_succ, tall_zero, leaf_def])
        | cons v tail =>
          cases tail with
          | nil =>
            rw [order_node, List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton]
              at ht
            have hu := u.one_le_order
            have hv := v.one_le_order
            have hu1 : u = leaf := order_eq_one_iff.mp (by omega)
            have hv1 : v = leaf := order_eq_one_iff.mp (by omega)
            exact Or.inl (by simp [hu1, hv1, bushy_def])
          | cons w more =>
            rw [order_node, List.map_cons, List.map_cons, List.map_cons, List.sum_cons,
              List.sum_cons, List.sum_cons] at ht
            have hu := u.one_le_order
            have hv := v.one_le_order
            have hw := w.one_le_order
            omega
  · rintro (rfl | rfl) <;> simp

/-- Characterization of Butcher trees of order `≤ 3`. -/
theorem order_le_three_iff {t : ButcherTree} :
    t.order ≤ 3 ↔ t = leaf ∨ t = bushy 1 ∨ t = bushy 2 ∨ t = tall 2 := by
  refine ⟨fun ht ↦ ?_, ?_⟩
  · have hcases : t.order ≤ 2 ∨ t.order = 3 := by omega
    rcases hcases with h12 | h3
    · rcases order_le_two_iff.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases order_eq_three_iff.mp h3 with hb | ht3
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr ht3))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-! ### Stage Vectors and Elementary Weights -/

section ElementaryWeights
variable {s : ℕ}

private lemma list_prod_pi_apply {α : Type*} (l : List (α → ℝ)) (i : α) :
    l.prod i = (l.map fun f ↦ f i).prod := by
  induction l with
  | nil => simp
  | cons f rest ih => simp [ih]

/-- The Runge–Kutta stage vector `Φ(t) : Fin s → ℝ` associated with a Butcher tableau `T` and
a Butcher tree `t`, defined recursively by `Φ(node cs) = ∏ u ∈ cs, A *ᵥ Φ(u)`. -/
noncomputable def stageVector (T : ButcherTableau s) : ButcherTree → (Fin s → ℝ)
  | .node cs => (cs.map (fun u ↦ T.matrix *ᵥ stageVector T u)).prod

lemma stageVector_def (T : ButcherTableau s) (t : ButcherTree) :
    t.stageVector T = match t with
      | .node cs => (cs.map (fun u ↦ T.matrix *ᵥ u.stageVector T)).prod := by
  cases t with
  | node cs => rw [stageVector]

@[simp, grind =] lemma stageVector_node (T : ButcherTableau s) (cs : List ButcherTree) :
    (node cs).stageVector T = (cs.map (fun u ↦ T.matrix *ᵥ u.stageVector T)).prod := by
  rw [stageVector]

@[simp, grind =] lemma stageVector_leaf (T : ButcherTableau s) : leaf.stageVector T = 1 := by
  rw [leaf_def, stageVector_node]
  simp

lemma stageVector_leaf_apply (T : ButcherTableau s) (i : Fin s) : leaf.stageVector T i = 1 := by
  simp

lemma stageVector_singleton (T : ButcherTableau s) (u : ButcherTree) :
    (node [u]).stageVector T = T.matrix *ᵥ u.stageVector T := by
  simp

lemma stageVector_node_cons (T : ButcherTableau s) (u : ButcherTree) (cs : List ButcherTree) :
    (node (u :: cs)).stageVector T = (T.matrix *ᵥ u.stageVector T) * (node cs).stageVector T := by
  simp

lemma stageVector_node_append (T : ButcherTableau s) (cs₁ cs₂ : List ButcherTree) :
    (node (cs₁ ++ cs₂)).stageVector T = (node cs₁).stageVector T * (node cs₂).stageVector T := by
  simp

/-- Componentwise product formula for `(node cs).stageVector T i`. -/
lemma stageVector_apply (T : ButcherTableau s) (cs : List ButcherTree) (i : Fin s) :
    (node cs).stageVector T i =
      (cs.map (fun u ↦ ∑ j : Fin s, T.matrix i j * u.stageVector T j)).prod := by
  rw [stageVector_node, list_prod_pi_apply, List.map_map]
  rfl

private lemma mulVec_one_eq_nodes {T : ButcherTableau s} (hT : T.IsNodeConsistent) :
    T.matrix *ᵥ (1 : Fin s → ℝ) = T.nodes := by
  ext i
  simp [Matrix.mulVec, dotProduct, hT i]

/-- Under node consistency `T.IsNodeConsistent`, the stage vector of `bushy k` equals the
componentwise node power `T.nodes ^ k`. -/
theorem stageVector_bushy {T : ButcherTableau s} (hT : T.IsNodeConsistent) (k : ℕ) :
    (bushy k).stageVector T = T.nodes ^ k := by
  rw [bushy_def, stageVector_node, List.map_replicate, stageVector_leaf, mulVec_one_eq_nodes hT,
    List.prod_replicate]

/-- Stage-vector step recurrence for tall trees: `(tall (k + 1)).stageVector T =
T.matrix *ᵥ (tall k).stageVector T`. -/
theorem stageVector_tall_succ (T : ButcherTableau s) (k : ℕ) :
    (tall (k + 1)).stageVector T = T.matrix *ᵥ (tall k).stageVector T := by
  rw [tall_succ, stageVector_singleton]

/-- Explicit matrix-power formula `(tall k).stageVector T = (T.matrix ^ k) *ᵥ 1`. -/
theorem stageVector_tall_eq_pow_mulVec (T : ButcherTableau s) (k : ℕ) :
    (tall k).stageVector T = (T.matrix ^ k) *ᵥ (1 : Fin s → ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [stageVector_tall_succ, ih, Matrix.mulVec_mulVec, pow_succ']

/-- Under node consistency, `(tall 2).stageVector T = T.matrix *ᵥ T.nodes`. -/
theorem stageVector_tall_two {T : ButcherTableau s} (hT : T.IsNodeConsistent) :
    (tall 2).stageVector T = T.matrix *ᵥ T.nodes := by
  rw [stageVector_tall_succ, tall_one_eq_bushy_one, stageVector_bushy hT 1, pow_one]

/-- The elementary weight `φ(t) = b ⬝ Φ(t)` of a Butcher tree `t` for a tableau `T`. -/
noncomputable def elementaryWeight (T : ButcherTableau s) (t : ButcherTree) : ℝ :=
  dotProduct T.weights (t.stageVector T)

lemma elementaryWeight_def (T : ButcherTableau s) (t : ButcherTree) :
    t.elementaryWeight T = dotProduct T.weights (t.stageVector T) := rfl

/-- Expanded weighted sum formula for `elementaryWeight`. -/
lemma elementaryWeight_eq_sum (T : ButcherTableau s) (t : ButcherTree) :
    t.elementaryWeight T = ∑ i : Fin s, T.weights i * t.stageVector T i := rfl

@[simp, grind =] lemma elementaryWeight_leaf (T : ButcherTableau s) :
    leaf.elementaryWeight T = ∑ i : Fin s, T.weights i := by
  simp [elementaryWeight_eq_sum]

/-- Under node consistency, `(bushy k).elementaryWeight T = ∑ i, b_i * c_i ^ k`. -/
theorem elementaryWeight_bushy {T : ButcherTableau s} (hT : T.IsNodeConsistent) (k : ℕ) :
    (bushy k).elementaryWeight T = ∑ i : Fin s, T.weights i * T.nodes i ^ k := by
  simp [elementaryWeight_eq_sum, stageVector_bushy hT]

/-- Under node consistency, `(tall 2).elementaryWeight T = ∑ i, ∑ j, b_i * a_{ij} * c_j`. -/
theorem elementaryWeight_tall_two {T : ButcherTableau s} (hT : T.IsNodeConsistent) :
    (tall 2).elementaryWeight T =
      ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j := by
  rw [elementaryWeight_eq_sum, stageVector_tall_two hT]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end ElementaryWeights

end ButcherTree

end NumericalAnalysis

/-! ### Butcher Tree Order Conditions and Simplifying Assumption $D(q)$ -/

namespace ButcherTableau

open NumericalAnalysis

section ButcherOrder
variable {s : ℕ}

/-- A Butcher tableau `T` satisfies the algebraic Butcher tree order conditions up to order `p` if
`t.elementaryWeight T = (t.density : ℝ)⁻¹` for every Butcher tree `t` with `t.order ≤ p`. -/
def HasButcherOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ t : ButcherTree, t.order ≤ p → t.elementaryWeight T = ((t.density : ℝ))⁻¹

lemma hasButcherOrder_def (T : ButcherTableau s) (p : ℕ) :
    T.HasButcherOrder p =
      ∀ t : ButcherTree, t.order ≤ p → t.elementaryWeight T = ((t.density : ℝ))⁻¹ := rfl

@[simp, grind =] lemma hasButcherOrder_iff {T : ButcherTableau s} {p : ℕ} :
    T.HasButcherOrder p ↔
      ∀ t : ButcherTree, t.order ≤ p → t.elementaryWeight T = ((t.density : ℝ))⁻¹ := Iff.rfl

/-- Every Butcher tableau trivially has Butcher order `0`. -/
theorem hasButcherOrder_zero (T : ButcherTableau s) : T.HasButcherOrder 0 := fun t ht ↦ by
  have h1 := t.one_le_order
  omega

/-- Butcher order `HasButcherOrder` is downward-monotone in `p`. -/
theorem HasButcherOrder.mono {T : ButcherTableau s} {p q : ℕ} (h : T.HasButcherOrder p)
    (hqp : q ≤ p) : T.HasButcherOrder q :=
  fun t ht ↦ h t (ht.trans hqp)

/-- Under node consistency `T.IsNodeConsistent`, `T.HasButcherOrder p` implies quadrature order
$B(p)$ (`T.HasQuadratureOrder p`). -/
theorem HasButcherOrder.hasQuadratureOrder {T : ButcherTableau s} {p : ℕ}
    (h : T.HasButcherOrder p) (hcons : T.IsNodeConsistent) : T.HasQuadratureOrder p := by
  intro k hk1 hkp
  have hbush := h (ButcherTree.bushy (k - 1)) (by simp; omega)
  rw [ButcherTree.elementaryWeight_bushy hcons, ButcherTree.density_bushy,
    Nat.sub_add_cancel hk1] at hbush
  exact hbush

/-- Unconditional equivalence between `T.HasButcherOrder 1` and `T.IsOrderOne`. -/
theorem hasButcherOrder_one_iff {T : ButcherTableau s} : T.HasButcherOrder 1 ↔ T.IsOrderOne := by
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [isOrderOne_iff] using h ButcherTree.leaf (by simp)
  · obtain rfl := ButcherTree.order_le_one_iff.mp ht
    simpa [isOrderOne_iff] using h

/-- Butcher order `p ≥ 1` implies `T.IsOrderOne`. -/
theorem HasButcherOrder.isOrderOne {T : ButcherTableau s} {p : ℕ} (h : T.HasButcherOrder p)
    (hp : 1 ≤ p) : T.IsOrderOne :=
  hasButcherOrder_one_iff.mp (h.mono hp)

/-- Under node consistency, `T.HasButcherOrder 2` is equivalent to `T.IsOrderTwo`. -/
theorem hasButcherOrder_two_iff {T : ButcherTableau s} (hcons : T.IsNodeConsistent) :
    T.HasButcherOrder 2 ↔ T.IsOrderTwo := by
  refine ⟨fun h ↦ ⟨(h.mono (by omega)).isOrderOne le_rfl, ?_⟩, fun h t ht ↦ ?_⟩
  · simpa [ButcherTree.elementaryWeight_bushy hcons, one_div] using
      h (ButcherTree.bushy 1) (by simp)
  · rcases ButcherTree.order_le_two_iff.mp ht with rfl | rfl
    · simpa using h.1
    · simpa [ButcherTree.elementaryWeight_bushy hcons, one_div] using h.2

/-- Under node consistency, Butcher order `p ≥ 2` implies `T.IsOrderTwo`. -/
theorem HasButcherOrder.isOrderTwo {T : ButcherTableau s} {p : ℕ} (h : T.HasButcherOrder p)
    (hcons : T.IsNodeConsistent) (hp : 2 ≤ p) : T.IsOrderTwo :=
  (hasButcherOrder_two_iff hcons).mp (h.mono hp)

/-- Under node consistency, `T.HasButcherOrder 3` is equivalent to `T.IsOrderThree`. -/
theorem hasButcherOrder_three_iff {T : ButcherTableau s} (hcons : T.IsNodeConsistent) :
    T.HasButcherOrder 3 ↔ T.IsOrderThree := by
  have hfac : (((2 + 1).factorial : ℕ) : ℝ) = 6 := by norm_num
  refine ⟨fun h ↦ ⟨(h.mono (by omega)).isOrderTwo hcons le_rfl, ?_, ?_⟩, fun h t ht ↦ ?_⟩
  · simpa [ButcherTree.elementaryWeight_bushy hcons, one_div] using
      h (ButcherTree.bushy 2) (by simp)
  · have htall := h (ButcherTree.tall 2) (by simp)
    rw [ButcherTree.elementaryWeight_tall_two hcons, ButcherTree.density_tall, hfac] at htall
    simpa [one_div] using htall
  · rcases ButcherTree.order_le_three_iff.mp ht with rfl | rfl | rfl | rfl
    · simpa using h.1.1
    · simpa [ButcherTree.elementaryWeight_bushy hcons, one_div] using h.1.2
    · simpa [ButcherTree.elementaryWeight_bushy hcons, one_div] using h.2.1
    · rw [ButcherTree.elementaryWeight_tall_two hcons, ButcherTree.density_tall, hfac]
      simpa [one_div] using h.2.2

/-- Under node consistency, Butcher order `p ≥ 3` implies `T.IsOrderThree`. -/
theorem HasButcherOrder.isOrderThree {T : ButcherTableau s} {p : ℕ} (h : T.HasButcherOrder p)
    (hcons : T.IsNodeConsistent) (hp : 3 ≤ p) : T.IsOrderThree :=
  (hasButcherOrder_three_iff hcons).mp (h.mono hp)

/-- For an explicit tableau `T`, stage `i` of `(tall k).stageVector T` vanishes whenever
`i.1 < k`. -/
theorem IsExplicit.stageVector_tall_apply_eq_zero {T : ButcherTableau s} (hT : T.IsExplicit) :
    ∀ k : ℕ, ∀ i : Fin s, i.1 < k → (ButcherTree.tall k).stageVector T i = 0
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    rw [ButcherTree.stageVector_tall_succ, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · rw [stageVector_tall_apply_eq_zero hT k j (by omega), mul_zero]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      rw [hT i j hij, zero_mul]

/-- For an explicit `s`-stage tableau `T`, `(tall k).stageVector T = 0` whenever `s ≤ k`. -/
theorem IsExplicit.stageVector_tall_eq_zero {T : ButcherTableau s} (hT : T.IsExplicit)
    {k : ℕ} (hk : s ≤ k) : (ButcherTree.tall k).stageVector T = 0 := by
  ext i
  exact hT.stageVector_tall_apply_eq_zero k i (i.2.trans_le hk)

/-- For an explicit `s`-stage tableau `T`, `(tall k).elementaryWeight T = 0` whenever `s ≤ k`. -/
theorem IsExplicit.elementaryWeight_tall_eq_zero {T : ButcherTableau s} (hT : T.IsExplicit)
    {k : ℕ} (hk : s ≤ k) : (ButcherTree.tall k).elementaryWeight T = 0 := by
  simp [ButcherTree.elementaryWeight_def, hT.stageVector_tall_eq_zero hk]

/-- **Explicit Runge–Kutta Stage-Order Barrier**: an explicit `s`-stage tableau cannot attain
Butcher order exceeding `s`. -/
theorem IsExplicit.order_le_stages {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ}
    (hp : T.HasButcherOrder p) : p ≤ s := by
  by_contra! hlt
  have htall := hp (ButcherTree.tall s) (by simp; omega)
  rw [hT.elementaryWeight_tall_eq_zero le_rfl, ButcherTree.density_tall] at htall
  have hpos : (0 : ℝ) < (((s + 1).factorial : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (s + 1)))
  linarith

/-- An explicit `s`-stage Runge–Kutta tableau never satisfies `HasButcherOrder (s + 1)`. -/
theorem IsExplicit.not_hasButcherOrder_succ {T : ButcherTableau s} (hT : T.IsExplicit) :
    ¬ T.HasButcherOrder (s + 1) := fun h ↦ by
  have hle := hT.order_le_stages h
  omega

end ButcherOrder

section InternalConsistency
variable {s : ℕ}

/-- Butcher simplifying assumption $D(q)$ (internal consistency order `q`):
`(T.weights * T.nodes ^ (k - 1)) ᵥ* T.matrix = ((k : ℝ)⁻¹) • (T.weights * (1 - T.nodes ^ k))`
for every `1 ≤ k ≤ q`. -/
def HasInternalConsistencyOrder (T : ButcherTableau s) (q : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ q →
    (T.weights * T.nodes ^ (k - 1)) ᵥ* T.matrix =
      ((k : ℝ)⁻¹) • (T.weights * (1 - T.nodes ^ k))

lemma hasInternalConsistencyOrder_def (T : ButcherTableau s) (q : ℕ) :
    T.HasInternalConsistencyOrder q =
      (∀ k : ℕ, 1 ≤ k → k ≤ q →
        (T.weights * T.nodes ^ (k - 1)) ᵥ* T.matrix =
          ((k : ℝ)⁻¹) • (T.weights * (1 - T.nodes ^ k))) := rfl

@[simp, grind =] lemma hasInternalConsistencyOrder_iff {T : ButcherTableau s} {q : ℕ} :
    T.HasInternalConsistencyOrder q ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ q →
        (T.weights * T.nodes ^ (k - 1)) ᵥ* T.matrix =
          ((k : ℝ)⁻¹) • (T.weights * (1 - T.nodes ^ k)) := Iff.rfl

/-- Componentwise characterization of Butcher's internal consistency assumption $D(q)$. -/
theorem hasInternalConsistencyOrder_iff_forall {T : ButcherTableau s} {q : ℕ} :
    T.HasInternalConsistencyOrder q ↔
      ∀ j : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ q →
        (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1) * T.matrix i j) =
          T.weights j * (1 - T.nodes j ^ k) / k := by
  refine ⟨fun h j k hk1 hkq ↦ ?_, fun h k hk1 hkq ↦ ?_⟩
  · have hvec := congrFun ((hasInternalConsistencyOrder_iff.mp h) k hk1 hkq) j
    simpa [Matrix.vecMul, dotProduct, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc]
      using hvec
  · ext j
    simpa [Matrix.vecMul, dotProduct, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc]
      using h j k hk1 hkq

/-- Every Butcher tableau trivially satisfies $D(0)$. -/
theorem hasInternalConsistencyOrder_zero (T : ButcherTableau s) :
    T.HasInternalConsistencyOrder 0 := by
  rw [hasInternalConsistencyOrder_iff]
  intro k hk1 hkq
  omega

/-- Internal consistency order $D(q)$ is downward-monotone in `q`. -/
theorem HasInternalConsistencyOrder.mono {T : ButcherTableau s} {q r : ℕ}
    (h : T.HasInternalConsistencyOrder q) (hrq : r ≤ q) : T.HasInternalConsistencyOrder r := by
  rw [hasInternalConsistencyOrder_iff] at h ⊢
  exact fun k hk1 hkr ↦ h k hk1 (hkr.trans hrq)

/-- Stage order $C(1)$ is equivalent to node consistency `T.IsNodeConsistent`. -/
theorem hasStageOrder_one_iff_isNodeConsistent {T : ButcherTableau s} :
    T.HasStageOrder 1 ↔ T.IsNodeConsistent := by
  refine ⟨fun h ↦ h.isNodeConsistent le_rfl, fun h i k hk1 hk ↦ ?_⟩
  have hk_eq : k = 1 := by omega
  subst hk_eq
  simpa using (h i).symm

/-- Under node consistency and `T.IsOrderOne`, internal consistency $D(q)$ automatically implies
quadrature order $B(q + 1)$. -/
theorem HasInternalConsistencyOrder.hasQuadratureOrder_succ {T : ButcherTableau s} {q : ℕ}
    (hD : T.HasInternalConsistencyOrder q) (hcons : T.IsNodeConsistent) (h1 : T.IsOrderOne) :
    T.HasQuadratureOrder (q + 1) := by
  intro k hk1 hkq
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk_gt
  · have h1_eq := isOrderOne_iff.mp h1
    simpa using h1_eq
  · have hm1 : 1 ≤ k - 1 := by omega
    have hmq : k - 1 ≤ q := by omega
    have hD_k := hasInternalConsistencyOrder_iff_forall.mp hD
    have hsum_eq :
        (∑ j : Fin s, ∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1 - 1) * T.matrix i j) =
          ∑ j : Fin s, T.weights j * (1 - T.nodes j ^ (k - 1)) / ((k - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ hD_k j (k - 1) hm1 hmq
    have hlhs :
        (∑ j : Fin s, ∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1 - 1) * T.matrix i j) =
          ∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← hcons i]
      have hpow : k - 1 - 1 + 1 = k - 1 := by omega
      rw [mul_assoc (T.weights i), ← pow_succ, hpow]
    have hrhs :
        (∑ j : Fin s, T.weights j * (1 - T.nodes j ^ (k - 1)) / ((k - 1 : ℕ) : ℝ)) =
          (1 - ∑ j : Fin s, T.weights j * T.nodes j ^ (k - 1)) / ((k - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_div]
      congr 1
      have hsub : ∀ j : Fin s,
          T.weights j * (1 - T.nodes j ^ (k - 1)) =
            T.weights j - T.weights j * T.nodes j ^ (k - 1) := fun j ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, isOrderOne_iff.mp h1]
    rw [hlhs, hrhs] at hsum_eq
    have hm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : k - 1 + 1 = k := by omega
      exact_mod_cast this
    have hmul := (eq_div_iff hm_pos.ne').mp hsum_eq
    have hfinal : (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) * (k : ℝ) = 1 := by
      rw [← hm_cast, mul_add, mul_one, hmul]
      ring
    exact eq_inv_of_mul_eq_one_left hfinal

/-- Under node consistency and `T.IsOrderOne`, internal consistency $D(1)$ implies
`T.IsOrderTwo`. -/
theorem HasInternalConsistencyOrder.isOrderTwo {T : ButcherTableau s}
    (hD : T.HasInternalConsistencyOrder 1) (hcons : T.IsNodeConsistent) (h1 : T.IsOrderOne) :
    T.IsOrderTwo :=
  (hD.hasQuadratureOrder_succ hcons h1).isOrderTwo le_rfl

private lemma exists_split_of_not_all_leaves (cs : List ButcherTree)
    (h : ¬ ∀ u ∈ cs, u = ButcherTree.leaf) :
    ∃ cs₁ u cs₂, cs = cs₁ ++ u :: cs₂ ∧ u ≠ ButcherTree.leaf := by
  classical
  have hex : ∃ u ∈ cs, u ≠ ButcherTree.leaf := by
    by_contra! hall
    exact h hall
  obtain ⟨u, hu_mem, hu_ne⟩ := hex
  obtain ⟨cs₁, cs₂, hcs⟩ := List.mem_iff_append.mp hu_mem
  exact ⟨cs₁, u, cs₂, hcs, hu_ne⟩

private inductive HasSubtreeLE (q : ℕ) : ButcherTree → Prop
  | self {t : ButcherTree} : t ≠ ButcherTree.leaf → t.order ≤ q → HasSubtreeLE q t
  | child {cs : List ButcherTree} (u : ButcherTree) :
      u ∈ cs → HasSubtreeLE q u → HasSubtreeLE q (ButcherTree.node cs)

private lemma hasStageOrder_bushy_mulVec {T : ButcherTableau s} (hcons : T.IsNodeConsistent)
    {q : ℕ} (hC : T.HasStageOrder q) {m : ℕ} (hm1 : 1 ≤ m + 1) (hmq : m + 1 ≤ q) :
    T.matrix *ᵥ (ButcherTree.bushy m).stageVector T =
      (((m + 1 : ℕ) : ℝ)⁻¹) • T.nodes ^ (m + 1) := by
  rw [ButcherTree.stageVector_bushy hcons m]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
  have hCi := hC i (m + 1) hm1 hmq
  simpa [div_eq_inv_mul, mul_comm] using hCi

private lemma stage_reduction_of_hasSubtreeLE {T : ButcherTableau s}
    (hcons : T.IsNodeConsistent) {q : ℕ} (hC : T.HasStageOrder q) (v : ButcherTree)
    (hv_ne : v ≠ ButcherTree.leaf) (hv_sub : HasSubtreeLE q v) :
    ∃ (m : ℕ) (rep : List ButcherTree),
      1 ≤ m ∧
      (rep.map ButcherTree.order).sum = v.order ∧
      (rep.map ButcherTree.internalNodes).sum + 1 = v.internalNodes ∧
      (rep.map ButcherTree.density).prod * m = v.density ∧
      T.matrix *ᵥ v.stageVector T =
        ((m : ℝ)⁻¹) • (rep.map (fun w ↦ T.matrix *ᵥ w.stageVector T)).prod := by
  induction v using ButcherTree.ind with
  | hnode cs ih =>
    by_cases hall : ∀ u ∈ cs, u = ButcherTree.leaf
    · have hle : (ButcherTree.node cs).order ≤ q := by
        cases hv_sub with
        | self _ h => exact h
        | child u hu hu_sub =>
          have hleaf := hall u hu
          rw [hleaf] at hu_sub
          cases hu_sub with
          | self hne _ => exact (hne rfl).elim
          | child _ hw _ => simp at hw
      have hcs : cs = List.replicate cs.length ButcherTree.leaf :=
        List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      refine ⟨cs.length + 1, List.replicate (cs.length + 1) ButcherTree.leaf,
        by omega, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_replicate, ButcherTree.order_leaf, List.sum_replicate, smul_eq_mul,
          mul_one]
        rw [hcs, ← ButcherTree.bushy_def, ButcherTree.order_bushy, List.length_replicate]
      · have hne : cs ≠ [] := fun h0 ↦ hv_ne (by simp [h0, ButcherTree.leaf_def])
        rw [ButcherTree.internalNodes_node_of_ne_nil hne, hcs]
        simp
      · rw [List.map_replicate, ButcherTree.density_leaf, List.prod_replicate, one_pow, one_mul,
          hcs, ← ButcherTree.bushy_def, ButcherTree.density_bushy, List.length_replicate]
      · have hord_le : cs.length + 1 ≤ q := by
          rw [hcs, ← ButcherTree.bushy_def, ButcherTree.order_bushy] at hle
          exact hle
        have hred := hasStageOrder_bushy_mulVec hcons hC (by omega) hord_le
        rw [hcs, ← ButcherTree.bushy_def, hred, List.map_replicate, ButcherTree.stageVector_leaf,
          ButcherTree.mulVec_one_eq_nodes hcons, List.prod_replicate, List.length_replicate]
    · have hex : ∃ u ∈ cs, u ≠ ButcherTree.leaf ∧ HasSubtreeLE q u := by
        cases hv_sub with
        | self _ hvq =>
          obtain ⟨_, u, _, hcs_eq, hu_ne⟩ := exists_split_of_not_all_leaves cs hall
          have hu_mem : u ∈ cs := by simp [hcs_eq]
          have hu_lt := ButcherTree.order_mem_children_lt hu_mem
          exact ⟨u, hu_mem, hu_ne, HasSubtreeLE.self hu_ne (by omega)⟩
        | child u hu hu_sub =>
          by_cases hu_leaf : u = ButcherTree.leaf
          · rw [hu_leaf] at hu_sub
            cases hu_sub with
            | self hne _ => exact (hne rfl).elim
            | child _ hw _ => simp at hw
          · exact ⟨u, hu, hu_leaf, hu_sub⟩
      obtain ⟨u, hu_mem, hu_ne, hu_sub⟩ := hex
      obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.mem_iff_append.mp hu_mem
      obtain ⟨m, rep_u, hm1, hord, hint, hdens, hvec⟩ := ih u hu_mem hu_ne hu_sub
      let cs' := cs₁ ++ rep_u ++ cs₂
      have hcs'_ne : cs' ≠ [] := by
        have hlen_rep : 0 < rep_u.length := by
          have hu_pos := u.order_pos
          cases rep_u with
          | nil => simp only [List.map_nil, List.sum_nil] at hord; omega
          | cons _ _ => simp
        have hlen_cs' : 0 < cs'.length := by
          simp only [cs', List.length_append]
          omega
        intro h0
        rw [h0] at hlen_cs'
        simp at hlen_cs'
      refine ⟨m, [ButcherTree.node cs'], hm1, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ButcherTree.order_node, hcs_eq, List.map_append, List.sum_append, cs']
        omega
      · have hcs_ne : cs ≠ [] := fun h0 ↦ by simp [h0] at hcs_eq
        rw [List.map_singleton, List.sum_singleton,
          ButcherTree.internalNodes_node_of_ne_nil hcs'_ne,
          ButcherTree.internalNodes_node_of_ne_nil hcs_ne, hcs_eq]
        simp only [cs', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      · rw [List.map_singleton, List.prod_singleton, ButcherTree.density_node,
          ButcherTree.density_node, hcs_eq]
        have hord_eq : (ButcherTree.node cs').order =
            (ButcherTree.node (cs₁ ++ u :: cs₂)).order := by
          simp only [ButcherTree.order_node, cs', List.map_append, List.map_cons,
            List.sum_append, List.sum_cons]
          omega
        rw [hord_eq]
        simp only [cs', List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [← hdens]
        ring
      · rw [List.map_singleton, List.prod_singleton]
        have hstage : (ButcherTree.node cs).stageVector T =
            ((m : ℝ)⁻¹) • (ButcherTree.node cs').stageVector T := by
          rw [hcs_eq, ButcherTree.stageVector_node, ButcherTree.stageVector_node]
          simp only [cs', List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          rw [hvec, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
        rw [hstage, Matrix.mulVec_smul]

private lemma internalConsistency_dot_mulVec {T : ButcherTableau s} {r m : ℕ}
    (hD : T.HasInternalConsistencyOrder r) (hcons : T.IsNodeConsistent)
    (hm1 : 1 ≤ m) (hmr : m ≤ r) (u : ButcherTree) :
    dotProduct T.weights (T.nodes ^ (m - 1) * (T.matrix *ᵥ u.stageVector T)) =
      ((m : ℝ)⁻¹) * (u.elementaryWeight T -
        (ButcherTree.node (List.replicate m ButcherTree.leaf ++
          match u with | .node cs => cs)).elementaryWeight T) := by
  have h0 : dotProduct T.weights (T.nodes ^ (m - 1) * (T.matrix *ᵥ u.stageVector T)) =
      dotProduct (T.weights * T.nodes ^ (m - 1)) (T.matrix *ᵥ u.stageVector T) := by
    simp [dotProduct, mul_assoc]
  have h1 : dotProduct (T.weights * T.nodes ^ (m - 1)) (T.matrix *ᵥ u.stageVector T) =
      dotProduct ((T.weights * T.nodes ^ (m - 1)) ᵥ* T.matrix) (u.stageVector T) :=
    Matrix.dotProduct_mulVec _ _ _
  rw [h0, h1, (hasInternalConsistencyOrder_iff.mp hD) m hm1 hmr, smul_dotProduct, smul_eq_mul]
  congr 1
  cases u with
  | node cs =>
    simp only [ButcherTree.elementaryWeight_def, dotProduct, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply, Pi.pow_apply, ButcherTree.stageVector_node, List.map_append,
      List.map_replicate, ButcherTree.stageVector_leaf, ButcherTree.mulVec_one_eq_nodes hcons,
      List.prod_append, List.prod_replicate]
    simp only [sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]

private lemma list_prod_density_pos (cs : List ButcherTree) :
    0 < (cs.map ButcherTree.density).prod := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos c.density_pos ih

/-- **Butcher's Simplifying Assumption Order Theorem**: if a node-consistent Butcher tableau `T`
satisfies $B(p)$, $C(q)$, and $D(r)$ with `p ≤ q + r + 1` and `p ≤ 2 * q + 2`, then `T` has
Butcher tree order `p` (`T.HasButcherOrder p`). -/
theorem hasButcherOrder_of_simplifying {p q r : ℕ} {T : ButcherTableau s}
    (hcons : T.IsNodeConsistent) (hB : T.HasQuadratureOrder p)
    (hC : T.HasStageOrder q) (hD : T.HasInternalConsistencyOrder r)
    (hqr : p ≤ q + r + 1) (hq : p ≤ 2 * q + 2) : T.HasButcherOrder p := by
  intro t ht
  suffices hrec : ∀ N : ℕ, ∀ u : ButcherTree,
      u.internalNodes ≤ N → u.order ≤ p → u.elementaryWeight T = ((u.density : ℝ))⁻¹ from
    hrec t.internalNodes t le_rfl ht
  intro N
  induction N with
  | zero =>
    intro u huN hu_ord
    have hu_leaf : u = ButcherTree.leaf :=
      (ButcherTree.internalNodes_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero huN)
    subst hu_leaf
    simpa using hB 1 le_rfl (by have := ButcherTree.order_leaf; omega)
  | succ N ih =>
    intro u huN hu_ord
    cases u with
    | node cs =>
      by_cases hall : ∀ w ∈ cs, w = ButcherTree.leaf
      · have hcs : cs = List.replicate cs.length ButcherTree.leaf :=
          List.eq_replicate_iff.mpr ⟨rfl, hall⟩
        have hu_len : cs.length + 1 ≤ p := by
          rw [hcs, ← ButcherTree.bushy_def, ButcherTree.order_bushy] at hu_ord
          exact hu_ord
        have hB_eq := hB (cs.length + 1) (by omega) hu_len
        rw [hcs, ← ButcherTree.bushy_def, ButcherTree.elementaryWeight_bushy hcons,
          ButcherTree.density_bushy]
        simpa using hB_eq
      · by_cases hex : ∃ v ∈ cs, v ≠ ButcherTree.leaf ∧ HasSubtreeLE q v
        · obtain ⟨v, hv_mem, hv_ne, hsub⟩ := hex
          obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.mem_iff_append.mp hv_mem
          obtain ⟨m, rep, hm1, hord, hint, hdens, hvec⟩ :=
            stage_reduction_of_hasSubtreeLE hcons hC v hv_ne hsub
          let u' := ButcherTree.node (cs₁ ++ rep ++ cs₂)
          have hcs_ne : cs ≠ [] := fun h0 ↦ by simp [h0] at hcs_eq
          have hu'_int : u'.internalNodes ≤ N := by
            by_cases hu'_empty : cs₁ ++ rep ++ cs₂ = []
            · simp [u', hu'_empty, ButcherTree.internalNodes]
            · rw [ButcherTree.internalNodes_node_of_ne_nil hu'_empty]
              rw [ButcherTree.internalNodes_node_of_ne_nil hcs_ne, hcs_eq] at huN
              simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
                at huN ⊢
              omega
          have hu'_ord : u'.order ≤ p := by
            have hord_eq : u'.order = (ButcherTree.node cs).order := by
              rw [hcs_eq]
              simp only [u', ButcherTree.order_node, List.map_append, List.map_cons,
                List.sum_append, List.sum_cons]
              omega
            exact hord_eq ▸ hu_ord
          have ih_u' := ih u' hu'_int hu'_ord
          have hwt : (ButcherTree.node cs).elementaryWeight T =
              ((m : ℝ)⁻¹) * u'.elementaryWeight T := by
            rw [hcs_eq, ButcherTree.elementaryWeight_def, ButcherTree.stageVector_node]
            simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
            rw [hvec, smul_mul_assoc, mul_smul_comm, ← mul_assoc, dotProduct_smul, smul_eq_mul]
            congr 1
            simp only [u', ButcherTree.elementaryWeight_def, ButcherTree.stageVector_node,
              List.map_append, List.prod_append, mul_assoc]
          have hdens_eq : ((ButcherTree.node cs).density : ℝ) = (u'.density : ℝ) * (m : ℝ) := by
            have hnat : (ButcherTree.node cs).density = u'.density * m := by
              have hord_eq : (ButcherTree.node cs).order = u'.order := by
                rw [hcs_eq]
                simp only [u', ButcherTree.order_node, List.map_append, List.map_cons,
                  List.sum_append, List.sum_cons]
                omega
              rw [ButcherTree.density_node, ButcherTree.density_node, ← hord_eq, hcs_eq]
              simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
              rw [← hdens]
              ring
            exact_mod_cast hnat
          rw [hwt, ih_u', hdens_eq, mul_inv, mul_comm ((u'.density : ℝ)⁻¹)]
        · obtain ⟨cs₁, v, cs₂, hcs_eq, hv_ne⟩ := exists_split_of_not_all_leaves cs hall
          have hv_mem : v ∈ cs := by simp [hcs_eq]
          have hv_gt : q < v.order := by
            by_contra hle
            exact hex ⟨v, hv_mem, hv_ne, HasSubtreeLE.self hv_ne (by omega)⟩
          have hother_leaf : ∀ w ∈ cs₁ ++ cs₂, w = ButcherTree.leaf := by
            intro w hw
            by_contra hw_ne
            have hw_mem : w ∈ cs := by
              rw [hcs_eq]
              rcases List.mem_append.mp hw with hw1 | hw2
              · exact List.mem_append_left _ hw1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hw2)
            have hw_gt : q < w.order := by
              by_contra hle
              exact hex ⟨w, hw_mem, hw_ne, HasSubtreeLE.self hw_ne (by omega)⟩
            have hsum_ge : 1 + v.order + w.order ≤ (ButcherTree.node cs).order := by
              rw [hcs_eq, ButcherTree.order_node, List.map_append, List.map_cons,
                List.sum_append, List.sum_cons]
              rcases List.mem_append.mp hw with hw1 | hw2
              · have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := ButcherTree.order) hw1)
                omega
              · have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := ButcherTree.order) hw2)
                omega
            omega
          have hcs₁_leaf : ∀ w ∈ cs₁, w = ButcherTree.leaf := fun w hw ↦
            hother_leaf w (List.mem_append_left _ hw)
          have hcs₂_leaf : ∀ w ∈ cs₂, w = ButcherTree.leaf := fun w hw ↦
            hother_leaf w (List.mem_append_right _ hw)
          have hcs₁_eq : cs₁ = List.replicate cs₁.length ButcherTree.leaf :=
            List.eq_replicate_iff.mpr ⟨rfl, hcs₁_leaf⟩
          have hcs₂_eq : cs₂ = List.replicate cs₂.length ButcherTree.leaf :=
            List.eq_replicate_iff.mpr ⟨rfl, hcs₂_leaf⟩
          let k := cs₁.length + cs₂.length
          let m := k + 1
          have hord_u : (ButcherTree.node cs).order = m + v.order := by
            rw [hcs_eq, ButcherTree.order_node, List.map_append, List.map_cons,
              List.sum_append, List.sum_cons, hcs₁_eq, hcs₂_eq]
            simp [m, k]
            omega
          have hmr : m ≤ r := by omega
          have hm1 : 1 ≤ m := by omega
          cases hv_eq : v with
          | node vcs =>
            have hv_int_lt : v.internalNodes < (ButcherTree.node cs).internalNodes := by
              have hcs_ne : cs ≠ [] := fun h0 ↦ by simp [h0] at hcs_eq
              rw [ButcherTree.internalNodes_node_of_ne_nil hcs_ne, hcs_eq]
              simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              omega
            have hv_int : v.internalNodes ≤ N := by omega
            have hv_ord : v.order ≤ p := by omega
            have ih_v := ih v hv_int hv_ord
            let t' := ButcherTree.node (List.replicate m ButcherTree.leaf ++ vcs)
            have ht'_ord : t'.order = (ButcherTree.node cs).order := by
              rw [hord_u, hv_eq]
              simp only [t', ButcherTree.order_node, List.map_append, List.map_replicate,
                ButcherTree.order_leaf, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
              omega
            have hvcs_ne : vcs ≠ [] := fun h0 ↦ hv_ne (by simp [hv_eq, h0, ButcherTree.leaf_def])
            have ht'_int : t'.internalNodes ≤ N := by
              have ht'_ne : List.replicate m ButcherTree.leaf ++ vcs ≠ [] := by
                intro h0
                have := congrArg List.length h0
                simp [m] at this
              rw [ButcherTree.internalNodes_node_of_ne_nil ht'_ne]
              have hv_int_eq : v.internalNodes = 1 + (vcs.map ButcherTree.internalNodes).sum := by
                rw [hv_eq]
                exact ButcherTree.internalNodes_node_of_ne_nil hvcs_ne
              simp only [List.map_append, List.map_replicate, ButcherTree.internalNodes_leaf,
                List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
              omega
            have ih_t' := ih t' ht'_int (ht'_ord ▸ hu_ord)
            have hwt_eq : (ButcherTree.node cs).elementaryWeight T =
                dotProduct T.weights (T.nodes ^ (m - 1) * (T.matrix *ᵥ v.stageVector T)) := by
              rw [ButcherTree.elementaryWeight_def, hcs_eq, ButcherTree.stageVector_node,
                List.map_append, List.map_cons, List.prod_append, List.prod_cons, hcs₁_eq, hcs₂_eq]
              simp only [List.map_replicate, ButcherTree.stageVector_leaf,
                ButcherTree.mulVec_one_eq_nodes hcons, List.prod_replicate]
              congr 1
              have hpow : m - 1 = cs₁.length + cs₂.length := by simp [m, k]
              rw [hpow, pow_add]
              ring
            have hD_rel := internalConsistency_dot_mulVec hD hcons hm1 hmr v
            rw [hv_eq] at hwt_eq hD_rel
            have hD_rel' : dotProduct T.weights
                (T.nodes ^ (m - 1) * (T.matrix *ᵥ (ButcherTree.node vcs).stageVector T)) =
                ((m : ℝ)⁻¹) * ((ButcherTree.node vcs).elementaryWeight T -
                  t'.elementaryWeight T) := hD_rel
            rw [hwt_eq, hD_rel', ← hv_eq, ih_v, ih_t']
            change ((m : ℝ)⁻¹) * (((v.density : ℝ))⁻¹ - ((t'.density : ℝ))⁻¹) =
              (((ButcherTree.node cs).density : ℝ))⁻¹
            have hdens_t' : (t'.density : ℝ) =
                ((ButcherTree.node cs).order : ℝ) *
                  (((vcs.map ButcherTree.density).prod : ℕ) : ℝ) := by
              have hnat : t'.density =
                  (ButcherTree.node cs).order * (vcs.map ButcherTree.density).prod := by
                rw [ButcherTree.density_node, ht'_ord]
                simp
              exact_mod_cast hnat
            have hdens_v : (v.density : ℝ) =
                (v.order : ℝ) * (((vcs.map ButcherTree.density).prod : ℕ) : ℝ) := by
              have hnat : v.density = v.order * (vcs.map ButcherTree.density).prod := by
                conv_lhs => rw [hv_eq]
                rw [ButcherTree.density_node, ← hv_eq]
              exact_mod_cast hnat
            have hdens_u : ((ButcherTree.node cs).density : ℝ) =
                ((ButcherTree.node cs).order : ℝ) * (v.density : ℝ) := by
              have hnat :
                  (ButcherTree.node cs).density = (ButcherTree.node cs).order * v.density := by
                rw [ButcherTree.density_node, hcs_eq, List.map_append, List.map_cons,
                  List.prod_append, List.prod_cons, hcs₁_eq, hcs₂_eq]
                simp [ButcherTree.density_leaf]
              exact_mod_cast hnat
            have hprod_pos : (0 : ℝ) < (((vcs.map ButcherTree.density).prod : ℕ) : ℝ) := by
              exact_mod_cast list_prod_density_pos vcs
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
            have hv_pos : (0 : ℝ) < (v.order : ℝ) := Nat.cast_pos.mpr v.order_pos
            have hu_pos : (0 : ℝ) < ((ButcherTree.node cs).order : ℝ) :=
              Nat.cast_pos.mpr (ButcherTree.node cs).order_pos
            have hord_real : ((ButcherTree.node cs).order : ℝ) = (m : ℝ) + (v.order : ℝ) := by
              exact_mod_cast hord_u
            rw [hdens_t', hdens_u, hdens_v]
            field_simp
            rw [hord_real]
            ring

/-- When `1 ≤ q`, `T.HasStageOrder q` automatically supplies node consistency in
`hasButcherOrder_of_simplifying`. -/
theorem hasButcherOrder_of_simplifying_of_stageOrder_pos {p q r : ℕ} {T : ButcherTableau s}
    (hq_pos : 1 ≤ q) (hB : T.HasQuadratureOrder p) (hC : T.HasStageOrder q)
    (hD : T.HasInternalConsistencyOrder r) (hqr : p ≤ q + r + 1) (hq : p ≤ 2 * q + 2) :
    T.HasButcherOrder p :=
  hasButcherOrder_of_simplifying (hC.isNodeConsistent hq_pos) hB hC hD hqr hq

/-- Butcher simplifying assumptions $B(3)$ and $D(1)$ together with node consistency imply both
`T.HasButcherOrder 3` and `T.IsOrderThree`. -/
theorem isOrderThree_of_hasInternalConsistencyOrder_one {T : ButcherTableau s}
    (hcons : T.IsNodeConsistent) (hB : T.HasQuadratureOrder 3)
    (hD : T.HasInternalConsistencyOrder 1) : T.IsOrderThree :=
  (hasButcherOrder_of_simplifying hcons hB
    (hasStageOrder_one_iff_isNodeConsistent.mpr hcons) hD le_rfl (by omega)).isOrderThree
    hcons le_rfl

end InternalConsistency

/-! ### Explicit Runge–Kutta Impossibility for $C(q)$ and $D(q)$ ($q \ge 2$) -/

section ExplicitImpossibility
variable {s : ℕ}

/-- Every explicit Butcher tableau satisfying stage order $C(q)$ with `2 ≤ q` must have all
nodes vanishing: `T.nodes = 0`. -/
theorem IsExplicit.nodes_eq_zero_of_hasStageOrder {T : ButcherTableau s} (hExp : T.IsExplicit)
    {q : ℕ} (hC : T.HasStageOrder q) (hq : 2 ≤ q) : T.nodes = 0 := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k → T.nodes m = 0 from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hCm := hC m 2 (by omega) hq
    have hsum0 : (∑ j : Fin s, T.matrix m j * T.nodes j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 < m.1
      · rw [ih j.1 (hm ▸ hj) j rfl, mul_zero]
      · have hmj : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
        rw [hExp m j hmj, zero_mul]
    have hsq : T.nodes m ^ 2 / 2 = 0 := by simpa [hsum0] using hCm.symm
    have hpow : T.nodes m ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hpow

/-- No explicit Butcher tableau with quadrature order $B(2)$ can satisfy stage order $C(2)$. -/
theorem IsExplicit.not_hasStageOrder_two {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hB : T.HasQuadratureOrder 2) : ¬ T.HasStageOrder 2 := fun hC ↦ by
  have hnodes : T.nodes = 0 := hExp.nodes_eq_zero_of_hasStageOrder hC le_rfl
  have hB2 := hB 2 (by omega) le_rfl
  simp [hnodes] at hB2

/-- No explicit Butcher tableau with quadrature order $B(2)$ can satisfy stage order $C(q)$ for
any `2 ≤ q`. -/
theorem IsExplicit.not_hasStageOrder_of_le {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hB : T.HasQuadratureOrder 2) {q : ℕ} (hq : 2 ≤ q) : ¬ T.HasStageOrder q := fun hC ↦
  hExp.not_hasStageOrder_two hB (hC.mono hq)

/-- Every explicit Butcher tableau satisfying internal consistency $D(q)$ with `2 ≤ q` obeys
`T.weights * (1 - T.nodes) = 0`. -/
theorem IsExplicit.weights_mul_one_sub_nodes_eq_zero_of_hasInternalConsistencyOrder
    {T : ButcherTableau s} (hExp : T.IsExplicit) {q : ℕ}
    (hD : T.HasInternalConsistencyOrder q) (hq : 2 ≤ q) : T.weights * (1 - T.nodes) = 0 := by
  have hD_all := hasInternalConsistencyOrder_iff_forall.mp hD
  suffices hback : ∀ d : ℕ, ∀ j : Fin s, s - j.1 ≤ d → T.weights j * (1 - T.nodes j) = 0 by
    ext j
    exact hback (s - j.1) j le_rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    omega
  | succ d ih =>
    intro j hj
    have hD1 := hD_all j 1 (by omega) (by omega)
    have hD2 := hD_all j 2 (by omega) hq
    have hsum_eq :
        (∑ i : Fin s, T.weights i * T.nodes i ^ (2 - 1) * T.matrix i j) =
          ∑ i : Fin s, T.weights i * T.nodes i ^ (1 - 1) * T.matrix i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i ≤ j
      · simp [hExp i j hij]
      · have hji : j.1 < i.1 := Nat.lt_of_not_le (fun hle ↦ hij (Fin.le_def.mpr hle))
        have hi_eq := ih i (by omega)
        have hwc : T.weights i * T.nodes i = T.weights i := by linarith
        simp [hwc]
    rw [hsum_eq, hD1] at hD2
    simp only [pow_one, Nat.cast_one] at hD1
    simp only [Nat.cast_ofNat] at hD2
    have hsq : (T.weights j * (1 - T.nodes j)) ^ 2 =
        T.weights j * (T.weights j * (1 - T.nodes j) / 1 -
          T.weights j * (1 - T.nodes j ^ 2) / 2) * 2 := by ring
    have hD12 : T.weights j * (1 - T.nodes j) / 1 =
        T.weights j * (1 - T.nodes j ^ 2) / 2 := by
      simpa [pow_one, Nat.cast_one] using hD2
    rw [hD12] at hsq
    have hzero : (T.weights j * (1 - T.nodes j)) ^ 2 = 0 := by
      rw [hsq]
      ring
    exact sq_eq_zero_iff.mp hzero

/-- No explicit Butcher tableau with quadrature order $B(2)$ can satisfy internal consistency
$D(2)$. -/
theorem IsExplicit.not_hasInternalConsistencyOrder_two {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hB : T.HasQuadratureOrder 2) :
    ¬ T.HasInternalConsistencyOrder 2 := fun hD ↦ by
  have hmul0 := hExp.weights_mul_one_sub_nodes_eq_zero_of_hasInternalConsistencyOrder hD le_rfl
  have hwc : ∀ j : Fin s, T.weights j * T.nodes j = T.weights j := fun j ↦ by
    have hj := congrFun hmul0 j
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at hj
    linarith
  have hB1 := hB 1 (by omega) (by omega)
  have hB2 := hB 2 (by omega) le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, inv_one] at hB1
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hB2
  have hsum : (∑ j : Fin s, T.weights j * T.nodes j) = ∑ j : Fin s, T.weights j :=
    Finset.sum_congr rfl fun j _ ↦ hwc j
  rw [hsum, hB1] at hB2
  norm_num at hB2

/-- No explicit Butcher tableau with quadrature order $B(2)$ can satisfy internal consistency
$D(q)$ for any `2 ≤ q`. -/
theorem IsExplicit.not_hasInternalConsistencyOrder_of_le {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hB : T.HasQuadratureOrder 2) {q : ℕ} (hq : 2 ≤ q) :
    ¬ T.HasInternalConsistencyOrder q := fun hD ↦
  hExp.not_hasInternalConsistencyOrder_two hB (hD.mono hq)

end ExplicitImpossibility

/-! ### Concrete Butcher Tree and Internal-Consistency Witnesses -/

section ButcherTreeWitnesses

/-- Forward Euler satisfies `HasButcherOrder 1`. -/
theorem forwardEulerTableau_hasButcherOrder_one : forwardEulerTableau.HasButcherOrder 1 :=
  hasButcherOrder_one_iff.mpr forwardEulerTableau_isOrderOne

/-- Forward Euler violates `HasButcherOrder 2` (by the explicit stage-order barrier). -/
theorem not_forwardEulerTableau_hasButcherOrder_two :
    ¬ forwardEulerTableau.HasButcherOrder 2 :=
  forwardEulerTableau_isExplicit.not_hasButcherOrder_succ

/-- Forward Euler violates internal consistency $D(1)$ (`0 ≠ 1`). -/
theorem not_forwardEulerTableau_hasInternalConsistencyOrder_one :
    ¬ forwardEulerTableau.HasInternalConsistencyOrder 1 := fun hD ↦ by
  have h1 := (hasInternalConsistencyOrder_iff_forall.mp hD) 0 1 le_rfl le_rfl
  norm_num at h1

/-- Forward Euler violates internal consistency $D(2)$. -/
theorem not_forwardEulerTableau_hasInternalConsistencyOrder_two :
    ¬ forwardEulerTableau.HasInternalConsistencyOrder 2 := fun hD ↦
  not_forwardEulerTableau_hasInternalConsistencyOrder_one (hD.mono (by omega))

/-- The 2-stage explicit Heun tableau satisfies `HasButcherOrder 2`. -/
theorem heunTableau_hasButcherOrder_two : heunTableau.HasButcherOrder 2 :=
  (hasButcherOrder_two_iff heunTableau_isNodeConsistent).mpr heunTableau_isOrderTwo

/-- The 2-stage explicit Heun tableau violates `HasButcherOrder 3`. -/
theorem not_heunTableau_hasButcherOrder_three : ¬ heunTableau.HasButcherOrder 3 :=
  heunTableau_isExplicit.not_hasButcherOrder_succ

/-- The 2-stage explicit Heun tableau satisfies internal consistency $D(1)$. -/
theorem heunTableau_hasInternalConsistencyOrder_one :
    heunTableau.HasInternalConsistencyOrder 1 := by
  rw [hasInternalConsistencyOrder_iff_forall]
  intro j k hk1 hkq
  have hk : k = 1 := by omega
  subst hk
  fin_cases j <;> norm_num [Fin.sum_univ_two]

/-- The 2-stage explicit Heun tableau violates internal consistency $D(2)$. -/
theorem not_heunTableau_hasInternalConsistencyOrder_two :
    ¬ heunTableau.HasInternalConsistencyOrder 2 :=
  heunTableau_isExplicit.not_hasInternalConsistencyOrder_two heunTableau_hasQuadratureOrder_two

/-- The 3-stage explicit Shu–Osher RK3 tableau satisfies `HasButcherOrder 3`. -/
theorem shuOsherRK3Tableau_hasButcherOrder_three : shuOsherRK3Tableau.HasButcherOrder 3 :=
  (hasButcherOrder_three_iff shuOsherRK3Tableau_isNodeConsistent).mpr
    shuOsherRK3Tableau_isOrderThree

/-- The 3-stage explicit Shu–Osher RK3 tableau violates `HasButcherOrder 4`. -/
theorem not_shuOsherRK3Tableau_hasButcherOrder_four :
    ¬ shuOsherRK3Tableau.HasButcherOrder 4 :=
  shuOsherRK3Tableau_isExplicit.not_hasButcherOrder_succ

/-- The 3-stage explicit Shu–Osher RK3 tableau violates internal consistency $D(1)$ at stage
index `2` (`0 ≠ 1 / 3`). -/
theorem not_shuOsherRK3Tableau_hasInternalConsistencyOrder_one :
    ¬ shuOsherRK3Tableau.HasInternalConsistencyOrder 1 := fun hD ↦ by
  have h2 := (hasInternalConsistencyOrder_iff_forall.mp hD) 2 1 le_rfl le_rfl
  norm_num [Fin.sum_univ_three] at h2

/-- Implicit Midpoint satisfies `HasButcherOrder 2`. -/
theorem implicitMidpointTableau_hasButcherOrder_two :
    implicitMidpointTableau.HasButcherOrder 2 :=
  (hasButcherOrder_two_iff implicitMidpointTableau_isNodeConsistent).mpr
    implicitMidpointTableau_isOrderTwo

/-- Implicit Midpoint violates `HasButcherOrder 3`. -/
theorem not_implicitMidpointTableau_hasButcherOrder_three :
    ¬ implicitMidpointTableau.HasButcherOrder 3 := fun h ↦
  not_implicitMidpointTableau_isOrderThree
    (h.isOrderThree implicitMidpointTableau_isNodeConsistent le_rfl)

/-- Implicit Midpoint satisfies internal consistency $D(1)$. -/
theorem implicitMidpointTableau_hasInternalConsistencyOrder_one :
    implicitMidpointTableau.HasInternalConsistencyOrder 1 := by
  rw [hasInternalConsistencyOrder_iff_forall]
  intro j k hk1 hkq
  have hk : k = 1 := by omega
  subst hk
  norm_num

/-- Implicit Midpoint violates internal consistency $D(2)$. -/
theorem not_implicitMidpointTableau_hasInternalConsistencyOrder_two :
    ¬ implicitMidpointTableau.HasInternalConsistencyOrder 2 := fun hD ↦ by
  have h2 := (hasInternalConsistencyOrder_iff_forall.mp hD) 0 2 (by omega) le_rfl
  norm_num at h2

/-- Joint satisfiability witness for `IsExplicit`, `IsNodeConsistent`, `HasQuadratureOrder 1`,
and `HasStageOrder q` (`forwardEulerTableau`), showing the `HasQuadratureOrder 2` hypothesis in
`IsExplicit.not_hasStageOrder_two` is sharp. -/
theorem exists_isExplicit_and_hasStageOrder (q : ℕ) :
    ∃ T : ButcherTableau 1, T.IsExplicit ∧ T.IsNodeConsistent ∧ T.HasQuadratureOrder 1 ∧
      T.HasStageOrder q :=
  ⟨forwardEulerTableau, forwardEulerTableau_isExplicit, forwardEulerTableau_isNodeConsistent,
    forwardEulerTableau_hasQuadratureOrder_one, forwardEulerTableau_hasStageOrder q⟩

/-- Joint satisfiability witness for `IsExplicit`, `HasQuadratureOrder 1`, and
`HasInternalConsistencyOrder q` (`A = (0)`, `b = (1)`, `c = (1)`), showing the
`HasQuadratureOrder 2` hypothesis in `IsExplicit.not_hasInternalConsistencyOrder_two` is sharp. -/
theorem exists_isExplicit_and_hasInternalConsistencyOrder (q : ℕ) :
    ∃ T : ButcherTableau 1, T.IsExplicit ∧ T.HasQuadratureOrder 1 ∧
      T.HasInternalConsistencyOrder q := by
  refine ⟨⟨0, fun _ ↦ 1, fun _ ↦ 1⟩, ?_, ?_, ?_⟩
  · intro i j _
    simp
  · intro k hk1 hk
    have hk_eq : k = 1 := by omega
    subst hk_eq
    simp
  · rw [hasInternalConsistencyOrder_iff_forall]
    intro j k _ _
    simp

end ButcherTreeWitnesses

end ButcherTableau
