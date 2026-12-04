module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Sort

/-!
# Shift Graphs and the Erdős–Hajnal Unbounded Chromatic Number Theorem

This module formalizes **$k$-uniform shift graphs** on preordered and linearly ordered sets
(Erdős and Hajnal, 1968), the **Harner–Entringer exponential step-down theorem** for shift-graph
colorability (Harner and Entringer, 1972), the **Erdős–Hajnal iterated exponential tower lower
bound** proving unbounded chromatic number (while remaining triangle-free for all `k ≥ 2`), and the
exact chromatic threshold for `2`-shift graphs on `Fin m`:

1. **Strictly increasing `k`-tuples (`SimpleGraph.ShiftVertex`)**:
   Bundled strictly monotone maps `Fin k → α` on a `[Preorder α]`, equipped with `CoeFun`,
   `DecidableEq`, prefix/suffix projections `ShiftVertex.init` and `ShiftVertex.tail`, order
   embedding functoriality `ShiftVertex.map`, and for `[LinearOrder α]` the canonical equivalence
   `SimpleGraph.shiftVertexEquivFinsetCard : ShiftVertex α k ≃ {s : Finset α // s.card = k}`
   yielding `Fintype` and `Fintype.card (ShiftVertex α k) = (Fintype.card α).choose k`.
2. **Shift steps and shift graphs (`SimpleGraph.IsShiftStep`, `SimpleGraph.shiftGraph`)**:
   Directed shift steps `IsShiftStep u v` (`1 ≤ k` and `∃ w, w.init = u ∧ w.tail = v`), explicit
   coordinate and line-digraph characterizations (`isShiftStep_iff_coord`,
   `isShiftStep_succ_iff_tail_eq_init`), irreflexivity and asymmetry, the undirected shift graph
   `shiftGraph α k`, order-embedding and order-isomorphism functoriality (`shiftGraphMap`,
   `shiftGraphIso`), and universal triangle-freeness `cliqueFree_three_shiftGraph` for `2 ≤ k`.
3. **Boundary uniformity regimes (`k = 0` and `k = 1`)**:
   `shiftGraph_zero_eq_bot`, the complete-graph isomorphism `shiftGraphOneIsoTop` on linear orders,
   and `chromaticNumber_shiftGraph_fin_one`.
4. **Harner–Entringer step-down and Erdős–Hajnal chromatic growth**:
   Single-step palette exponentiation `colorable_shiftGraph_of_succ` (`C ↦ 2 ^ C` for `1 ≤ k`),
   the base-`2` exponential tower `shiftTower`, iterated step-down
   `colorable_shiftGraph_shiftTower_of_add`, finite non-colorability `not_colorable_shiftGraph_fin`,
   and unbounded chromatic number `lt_chromaticNumber_shiftGraph_fin` and
   `exists_not_colorable_shiftGraph_fin`.
5. **Exact `2`-shift threshold and concrete sharpness witnesses**:
   Midpoint-halving `r`-colorability `colorable_shiftGraph_fin_two_pow` on `Fin (2 ^ r)`, exact
   evaluations `chromaticNumber_shiftGraph_fin_two_pow` and
   `chromaticNumber_shiftGraph_fin_two_pow_succ`, and the concrete benchmark
   `shiftGraph_fin_four_five_sharpness` (`(shiftGraph (Fin 4) 2).Colorable 2 ∧
   ¬ (shiftGraph (Fin 5) 2).Colorable 2`).

## Main declarations

- `SimpleGraph.ShiftVertex`, `SimpleGraph.ShiftVertex.init`, `SimpleGraph.ShiftVertex.tail`,
  `SimpleGraph.ShiftVertex.map`, `SimpleGraph.shiftVertexEquivFinsetCard`,
  `SimpleGraph.card_shiftVertex`, `SimpleGraph.card_shiftVertex_fin`
- `SimpleGraph.IsShiftStep`, `SimpleGraph.isShiftStep_iff_coord`,
  `SimpleGraph.isShiftStep_succ_iff_tail_eq_init`, `SimpleGraph.shiftGraph`,
  `SimpleGraph.shiftGraphMap`, `SimpleGraph.shiftGraphIso`,
  `SimpleGraph.cliqueFree_three_shiftGraph`
- `SimpleGraph.shiftGraph_zero_eq_bot`, `SimpleGraph.shiftGraphOneIsoTop`,
  `SimpleGraph.chromaticNumber_shiftGraph_fin_one`
- `SimpleGraph.colorable_shiftGraph_of_succ`, `SimpleGraph.shiftTower`,
  `SimpleGraph.colorable_shiftGraph_shiftTower_of_add`, `SimpleGraph.not_colorable_shiftGraph_fin`,
  `SimpleGraph.lt_chromaticNumber_shiftGraph_fin`,
  `SimpleGraph.exists_not_colorable_shiftGraph_fin`
- `SimpleGraph.colorable_shiftGraph_fin_two_pow`,
  `SimpleGraph.colorable_shiftGraph_fin_two_of_le_two_pow`,
  `SimpleGraph.chromaticNumber_shiftGraph_fin_two_pow`,
  `SimpleGraph.chromaticNumber_shiftGraph_fin_two_pow_succ`,
  `SimpleGraph.shiftGraph_fin_four_five_sharpness`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Strictly Increasing $k$-Tuples (`ShiftVertex`) -/

/-- A vertex of the `k`-uniform shift graph on a preordered type `α`: a strictly increasing
`k`-tuple `Fin k → α`. -/
@[ext]
structure ShiftVertex (α : Type*) [Preorder α] (k : ℕ) where
  /-- The underlying `k`-tuple `Fin k → α`. -/
  toFun : Fin k → α
  /-- Strict monotonicity of `toFun` with respect to the standard order on `Fin k`. -/
  strictMono' : StrictMono toFun

namespace ShiftVertex

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β] {k : ℕ}

/-- Coerce a `ShiftVertex α k` to its underlying function `Fin k → α`. -/
instance : CoeFun (ShiftVertex α k) (fun _ ↦ Fin k → α) :=
  ⟨ShiftVertex.toFun⟩

@[simp]
theorem mk_apply (f : Fin k → α) (hf : StrictMono f) (i : Fin k) :
    (⟨f, hf⟩ : ShiftVertex α k) i = f i := rfl

/-- The underlying function of a `ShiftVertex α k` is strictly monotone. -/
theorem strictMono (u : ShiftVertex α k) : StrictMono u :=
  u.strictMono'

/-- Every `ShiftVertex α k` is an injective `k`-tuple. -/
theorem injective (u : ShiftVertex α k) : Function.Injective u :=
  u.strictMono.injective

/-- Decidable equality on `ShiftVertex α k` induced from `DecidableEq α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (ShiftVertex α k) :=
  fun u v ↦ decidable_of_iff (u.toFun = v.toFun) ShiftVertex.ext_iff.symm

/-- At uniformity `k = 0`, `ShiftVertex α 0` has a unique inhabitant (the empty tuple). -/
instance instUniqueZero : Unique (ShiftVertex α 0) where
  default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  uniq u := by ext i; exact Fin.elim0 i

/-- The initial `k`-prefix `(w 0, …, w (k - 1))` of `w : ShiftVertex α (k + 1)`. -/
def init (w : ShiftVertex α (k + 1)) : ShiftVertex α k where
  toFun i := w i.castSucc
  strictMono' := fun _ _ h ↦ w.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h)

/-- Definitional unfolding of `ShiftVertex.init`. -/
theorem init_def (w : ShiftVertex α (k + 1)) :
    w.init = ⟨fun i ↦ w i.castSucc,
      fun _ _ h ↦ w.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h)⟩ := rfl

@[simp, grind =]
theorem init_apply (w : ShiftVertex α (k + 1)) (i : Fin k) :
    w.init i = w i.castSucc := rfl

/-- The terminal `k`-suffix `(w 1, …, w k)` of `w : ShiftVertex α (k + 1)`. -/
def tail (w : ShiftVertex α (k + 1)) : ShiftVertex α k where
  toFun i := w i.succ
  strictMono' := fun _ _ h ↦ w.strictMono (Fin.succ_lt_succ_iff.mpr h)

/-- Definitional unfolding of `ShiftVertex.tail`. -/
theorem tail_def (w : ShiftVertex α (k + 1)) :
    w.tail = ⟨fun i ↦ w i.succ,
      fun _ _ h ↦ w.strictMono (Fin.succ_lt_succ_iff.mpr h)⟩ := rfl

@[simp, grind =]
theorem tail_apply (w : ShiftVertex α (k + 1)) (i : Fin k) :
    w.tail i = w i.succ := rfl

/-- Functorial action of an order embedding `f : α ↪o β` on `ShiftVertex α k`. -/
def map (f : α ↪o β) (u : ShiftVertex α k) : ShiftVertex β k where
  toFun i := f (u i)
  strictMono' := f.strictMono.comp u.strictMono

/-- Definitional unfolding of `ShiftVertex.map`. -/
theorem map_def (f : α ↪o β) (u : ShiftVertex α k) :
    u.map f = ⟨fun i ↦ f (u i), f.strictMono.comp u.strictMono⟩ := rfl

@[simp, grind =]
theorem map_apply (f : α ↪o β) (u : ShiftVertex α k) (i : Fin k) :
    u.map f i = f (u i) := rfl

/-- `ShiftVertex.map f` is injective for every order embedding `f : α ↪o β`. -/
theorem map_injective (f : α ↪o β) : Function.Injective (map (k := k) f) := by
  intro u v huv
  ext i
  exact f.injective (congrArg (fun x : ShiftVertex β k ↦ x i) huv)

@[simp, grind =]
theorem map_init (f : α ↪o β) (w : ShiftVertex α (k + 1)) :
    (w.map f).init = w.init.map f := rfl

@[simp, grind =]
theorem map_tail (f : α ↪o β) (w : ShiftVertex α (k + 1)) :
    (w.map f).tail = w.tail.map f := rfl

end Preorder

end ShiftVertex

section LinearOrder

variable {α : Type*} [LinearOrder α] {k : ℕ}

/-- Canonical equivalence between strictly increasing `k`-tuples in a linear order `α` and
`k`-element finite subsets of `α`, mapping `u` to `Finset.univ.map ⟨u, u.injective⟩` and
`⟨s, hs⟩` to `s.orderEmbOfFin hs`. -/
def shiftVertexEquivFinsetCard : ShiftVertex α k ≃ {s : Finset α // s.card = k} where
  toFun u := ⟨Finset.univ.map ⟨u, u.injective⟩, by simp⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv u := by
    ext i
    have h := Finset.orderEmbOfFin_unique
      (s := Finset.univ.map ⟨u, u.injective⟩) (by simp) (fun j ↦ by simp) u.strictMono
    exact (congrFun h i).symm
  right_inv s := by
    ext a
    have hmap : Finset.map ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono.injective⟩
        Finset.univ = s.1 := Finset.map_orderEmbOfFin_univ s.1 s.2
    simp [hmap]

/-- Definitional unfolding of `SimpleGraph.shiftVertexEquivFinsetCard` on elements. -/
theorem shiftVertexEquivFinsetCard_apply (u : ShiftVertex α k) :
    (shiftVertexEquivFinsetCard u).1 = Finset.univ.map ⟨u, u.injective⟩ := rfl

@[simp, grind =]
theorem shiftVertexEquivFinsetCard_symm_apply (s : {s : Finset α // s.card = k}) (i : Fin k) :
    shiftVertexEquivFinsetCard.symm s i = s.1.orderEmbOfFin s.2 i := rfl

/-- Finite type instance on `ShiftVertex α k` for a finite linear order `α`, transported from
`{s : Finset α // s.card = k}` via `SimpleGraph.shiftVertexEquivFinsetCard`. -/
instance ShiftVertex.instFintype [Fintype α] : Fintype (ShiftVertex α k) :=
  Fintype.ofEquiv {s : Finset α // s.card = k} shiftVertexEquivFinsetCard.symm

end LinearOrder

/-- A finite linear order `α` admits `(Fintype.card α).choose k` strictly increasing `k`-tuples. -/
@[simp, grind =]
theorem card_shiftVertex (α : Type*) [LinearOrder α] [Fintype α] (k : ℕ) :
    Fintype.card (ShiftVertex α k) = (Fintype.card α).choose k := by
  rw [Fintype.card_congr shiftVertexEquivFinsetCard, Fintype.card_finset_len]

/-- On `Fin m`, there are `m.choose k` strictly increasing `k`-tuples. -/
theorem card_shiftVertex_fin (m k : ℕ) :
    Fintype.card (ShiftVertex (Fin m) k) = m.choose k := by
  simp

/-- When `Fintype.card α < k`, `ShiftVertex α k` is empty. -/
theorem isEmpty_shiftVertex_of_card_lt {α : Type*} [LinearOrder α] [Fintype α] {k : ℕ}
    (h : Fintype.card α < k) : IsEmpty (ShiftVertex α k) :=
  Fintype.card_eq_zero_iff.mp (by rw [card_shiftVertex, Nat.choose_eq_zero_of_lt h])

/-! ### 2. Shift Steps, Shift Graphs, Functoriality, and Triangle-Freeness -/

section ShiftStep

variable {α : Type*} [Preorder α] {k : ℕ}

/-- Directed shift-step relation on `ShiftVertex α k`: `IsShiftStep u v` holds when `1 ≤ k` and
there exists a strictly increasing `(k + 1)`-tuple `w` with `w.init = u` and `w.tail = v`. -/
def IsShiftStep (u v : ShiftVertex α k) : Prop :=
  1 ≤ k ∧ ∃ w : ShiftVertex α (k + 1), w.init = u ∧ w.tail = v

/-- Definitional unfolding of `SimpleGraph.IsShiftStep`. -/
theorem isShiftStep_def (u v : ShiftVertex α k) :
    IsShiftStep u v = (1 ≤ k ∧ ∃ w : ShiftVertex α (k + 1), w.init = u ∧ w.tail = v) := rfl

@[simp, grind =]
theorem isShiftStep_iff (u v : ShiftVertex α k) :
    IsShiftStep u v ↔ 1 ≤ k ∧ ∃ w : ShiftVertex α (k + 1), w.init = u ∧ w.tail = v := Iff.rfl

/-- Explicit coordinate characterization of `SimpleGraph.IsShiftStep` for `1 ≤ k`: `u` shifts to
`v` iff `u (i + 1) = v i` for all `i + 1 < k` and `u (k - 1) < v (k - 1)`. -/
theorem isShiftStep_iff_coord (hk : 1 ≤ k) (u v : ShiftVertex α k) :
    IsShiftStep u v ↔
      (∀ i : Fin k, ∀ h : i.1 + 1 < k, u ⟨i.1 + 1, h⟩ = v ⟨i.1, by omega⟩) ∧
        u ⟨k - 1, by omega⟩ < v ⟨k - 1, by omega⟩ := by
  rw [isShiftStep_iff]
  refine ⟨fun ⟨_, w, hinit, htail⟩ ↦ ⟨?_, ?_⟩, fun ⟨hshift, hlast⟩ ↦ ⟨hk, ?_⟩⟩
  · intro i hi
    have hu : u ⟨i.1 + 1, hi⟩ = w ⟨i.1 + 1, by omega⟩ := by
      rw [← hinit]; rfl
    have hv : v ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ := by
      rw [← htail]; rfl
    exact hu.trans hv.symm
  · have hu : u ⟨k - 1, by omega⟩ = w ⟨k - 1, by omega⟩ := by
      rw [← hinit]; rfl
    have hv : v ⟨k - 1, by omega⟩ = w ⟨(k - 1) + 1, by omega⟩ := by
      rw [← htail]; rfl
    rw [hu, hv]
    exact w.strictMono (by simp [Fin.lt_def])
  · refine ⟨⟨fun j ↦ if hj : j.1 < k then u ⟨j.1, hj⟩ else v ⟨k - 1, by omega⟩, ?_⟩, ?_, ?_⟩
    · intro a b hab
      have ha : a.1 < k := by omega
      simp only [ha, ↓reduceDIte]
      split_ifs with hb
      · exact u.strictMono (Fin.mk_lt_mk.mpr hab)
      · obtain ha_lt | ha_eq : a.1 < k - 1 ∨ a.1 = k - 1 := by omega
        · exact lt_trans (u.strictMono (Fin.mk_lt_mk.mpr ha_lt)) hlast
        · have hmk : (⟨a.1, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext ha_eq
          rwa [hmk]
    · ext i
      simp [i.2]
    · ext i
      simp only [ShiftVertex.tail_apply, Fin.val_succ]
      split_ifs with hi
      · exact hshift i hi
      · exact congrArg v (Fin.ext (show k - 1 = i.1 by omega))

/-- Line-digraph characterization of shift steps at uniformity `k + 1` (`1 ≤ k`): for
`w, w' : ShiftVertex α (k + 1)`, `IsShiftStep w w'` holds if and only if `w.tail = w'.init`. -/
theorem isShiftStep_succ_iff_tail_eq_init (hk : 1 ≤ k) (w w' : ShiftVertex α (k + 1)) :
    IsShiftStep w w' ↔ w.tail = w'.init := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [isShiftStep_iff_coord (Nat.le_add_left 1 (m + 1)) w w']
  refine ⟨fun ⟨hshift, _⟩ ↦ ?_, fun hEq ↦ ⟨?_, ?_⟩⟩
  · ext i
    exact hshift ⟨i.1, by omega⟩ (show i.1 + 1 < m + 1 + 1 by omega)
  · intro i hi
    exact congrArg (fun x : ShiftVertex α (m + 1) ↦ x ⟨i.1, by omega⟩) hEq
  · have hlast : w ⟨m + 1, by omega⟩ = w' ⟨m, by omega⟩ :=
      congrArg (fun x : ShiftVertex α (m + 1) ↦ x ⟨m, by omega⟩) hEq
    simp only [Nat.add_sub_cancel]
    rw [hlast]
    exact w'.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))

/-- Every directed shift step strictly increases the initial coordinate `0`. -/
theorem IsShiftStep.lt_zero {u v : ShiftVertex α k} (h : IsShiftStep u v) :
    u ⟨0, h.1⟩ < v ⟨0, h.1⟩ := by
  obtain ⟨_, w, rfl, rfl⟩ := h
  exact w.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)

/-- No vertex shifts to itself (`IsShiftStep` is irreflexive). -/
theorem IsShiftStep.ne {u v : ShiftVertex α k} (h : IsShiftStep u v) : u ≠ v := by
  rintro rfl
  exact lt_irrefl _ h.lt_zero

/-- `IsShiftStep` is asymmetric on any preordered type `α`. -/
theorem IsShiftStep.asymm {u v : ShiftVertex α k} (h : IsShiftStep u v) : ¬ IsShiftStep v u :=
  fun hvu ↦ lt_asymm h.lt_zero hvu.lt_zero

end ShiftStep

/-- The **`k`-uniform shift graph** on a preordered type `α` (Erdős–Hajnal, 1968), with vertex
type `ShiftVertex α k` and undirected adjacency `IsShiftStep u v ∨ IsShiftStep v u`. -/
def shiftGraph (α : Type*) [Preorder α] (k : ℕ) : SimpleGraph (ShiftVertex α k) where
  Adj u v := IsShiftStep u v ∨ IsShiftStep v u
  symm.symm _ _ h := h.symm
  loopless := ⟨fun u h ↦ h.elim (fun hu ↦ hu.ne (Eq.refl u)) (fun hu ↦ hu.ne (Eq.refl u))⟩

/-- Definitional unfolding of `SimpleGraph.shiftGraph` adjacency. -/
theorem shiftGraph_def (α : Type*) [Preorder α] (k : ℕ) :
    (shiftGraph α k).Adj = fun u v ↦ IsShiftStep u v ∨ IsShiftStep v u := rfl

section ShiftGraph

variable {α β : Type*} [Preorder α] [Preorder β] {k : ℕ}

@[simp, grind =]
theorem shiftGraph_adj (u v : ShiftVertex α k) :
    (shiftGraph α k).Adj u v ↔ IsShiftStep u v ∨ IsShiftStep v u := Iff.rfl

/-- An order embedding `f : α ↪o β` preserves and reflects `IsShiftStep`. -/
theorem isShiftStep_map_iff (f : α ↪o β) (u v : ShiftVertex α k) :
    IsShiftStep (u.map f) (v.map f) ↔ IsShiftStep u v := by
  by_cases hk : 1 ≤ k
  · simp only [isShiftStep_iff_coord hk, ShiftVertex.map_apply, f.injective.eq_iff, f.lt_iff_lt]
  · simp [hk]

/-- Functorial induced-subgraph embedding `shiftGraph α k ↪g shiftGraph β k` induced by an order
embedding `f : α ↪o β`. -/
def shiftGraphMap (f : α ↪o β) (k : ℕ) : shiftGraph α k ↪g shiftGraph β k where
  toFun := ShiftVertex.map f
  inj' := ShiftVertex.map_injective f
  map_rel_iff' := by
    intro u v
    simp only [Function.Embedding.coeFn_mk, shiftGraph_adj, isShiftStep_map_iff]

/-- Definitional unfolding of `SimpleGraph.shiftGraphMap`. -/
theorem shiftGraphMap_def (f : α ↪o β) (k : ℕ) :
    ⇑(shiftGraphMap f k) = ShiftVertex.map f := rfl

@[simp, grind =]
theorem shiftGraphMap_apply (f : α ↪o β) (k : ℕ) (u : ShiftVertex α k) :
    shiftGraphMap f k u = u.map f := rfl

/-- Graph isomorphism `shiftGraph α k ≃g shiftGraph β k` induced by an order isomorphism
`e : α ≃o β`. -/
def shiftGraphIso (e : α ≃o β) (k : ℕ) : shiftGraph α k ≃g shiftGraph β k where
  toFun := ShiftVertex.map e.toOrderEmbedding
  invFun := ShiftVertex.map e.symm.toOrderEmbedding
  left_inv u := by ext i; simp
  right_inv v := by ext i; simp
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, shiftGraph_adj, isShiftStep_map_iff]

/-- Definitional unfolding of `SimpleGraph.shiftGraphIso`. -/
theorem shiftGraphIso_def (e : α ≃o β) (k : ℕ) :
    ⇑(shiftGraphIso e k) = ShiftVertex.map e.toOrderEmbedding := rfl

@[simp, grind =]
theorem shiftGraphIso_apply (e : α ≃o β) (k : ℕ) (u : ShiftVertex α k) :
    shiftGraphIso e k u = u.map e.toOrderEmbedding := rfl

@[simp, grind =]
theorem shiftGraphIso_symm_apply (e : α ≃o β) (k : ℕ) (v : ShiftVertex β k) :
    (shiftGraphIso e k).symm v = v.map e.symm.toOrderEmbedding := rfl

private lemma not_adj_of_isShiftStep_trans (hk : 2 ≤ k) {x y z : ShiftVertex α k}
    (hxy : IsShiftStep x y) (hyz : IsShiftStep y z) :
    ¬ (shiftGraph α k).Adj x z := by
  have hk1 : 1 ≤ k := by omega
  have h01 : (⟨0, hk1⟩ : Fin k).1 + 1 < k := by change 0 + 1 < k; omega
  have hxy_coord := ((isShiftStep_iff_coord hk1 x y).mp hxy).1 ⟨0, hk1⟩ h01
  have hyz_lt := hyz.lt_zero
  rintro (hxz | hzx)
  · have hxz_coord := ((isShiftStep_iff_coord hk1 x z).mp hxz).1 ⟨0, hk1⟩ h01
    have hyz_eq : y ⟨0, hk1⟩ = z ⟨0, hk1⟩ := hxy_coord.symm.trans hxz_coord
    exact (ne_of_lt hyz_lt) hyz_eq
  · exact lt_irrefl _ (lt_trans (lt_trans hxy.lt_zero hyz_lt) hzx.lt_zero)

/-- Every shift graph `shiftGraph α k` of uniformity `k ≥ 2` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_shiftGraph (hk : 2 ≤ k) : (shiftGraph α k).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  rcases shiftGraph_adj a b |>.mp hab with hab' | hba' <;>
    rcases shiftGraph_adj b c |>.mp hbc with hbc' | hcb'
  · exact not_adj_of_isShiftStep_trans hk hab' hbc' hac
  · rcases shiftGraph_adj a c |>.mp hac with hac' | hca'
    · exact not_adj_of_isShiftStep_trans hk hac' hcb' hab
    · exact not_adj_of_isShiftStep_trans hk hca' hab' hbc.symm
  · rcases shiftGraph_adj a c |>.mp hac with hac' | hca'
    · exact not_adj_of_isShiftStep_trans hk hba' hac' hbc
    · exact not_adj_of_isShiftStep_trans hk hbc' hca' hab.symm
  · exact not_adj_of_isShiftStep_trans hk hcb' hba' hac.symm

end ShiftGraph

/-! ### 3. Boundary Uniformity Regimes (`k = 0` and `k = 1`) -/

section BoundaryCases

/-- At uniformity `k = 0`, `shiftGraph α 0` is the edgeless graph `⊥`. -/
@[simp, grind =]
theorem shiftGraph_zero_eq_bot (α : Type*) [Preorder α] : shiftGraph α 0 = ⊥ := by
  ext u v
  simp

/-- On any linear order `α`, the `1`-uniform shift graph `shiftGraph α 1` is canonically isomorphic
to the complete graph `⊤ : SimpleGraph α` via `u ↦ u 0`. -/
def shiftGraphOneIsoTop {α : Type*} [LinearOrder α] : shiftGraph α 1 ≃g (⊤ : SimpleGraph α) where
  toFun u := u 0
  invFun a := ⟨fun _ ↦ a, Subsingleton.strictMono _⟩
  left_inv u := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, top_adj, shiftGraph_adj, isShiftStep_iff_coord (le_refl 1)]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        exact ⟨fun i hi ↦ by omega, hlt⟩
      · right
        exact ⟨fun i hi ↦ by omega, hgt⟩
    · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩)
      · exact ne_of_lt hlt
      · exact ne_of_gt hlt

/-- Definitional unfolding of `SimpleGraph.shiftGraphOneIsoTop`. -/
theorem shiftGraphOneIsoTop_def {α : Type*} [LinearOrder α] :
    ⇑(shiftGraphOneIsoTop (α := α)) = fun u : ShiftVertex α 1 ↦ u 0 := rfl

@[simp, grind =]
theorem shiftGraphOneIsoTop_apply {α : Type*} [LinearOrder α] (u : ShiftVertex α 1) :
    shiftGraphOneIsoTop u = u 0 := rfl

@[simp, grind =]
theorem shiftGraphOneIsoTop_symm_apply {α : Type*} [LinearOrder α] (a : α) (i : Fin 1) :
    shiftGraphOneIsoTop.symm a i = a := rfl

/-- On any linear order `α`, `(shiftGraph α 1).chromaticNumber = ENat.card α`. -/
theorem chromaticNumber_shiftGraph_one (α : Type*) [LinearOrder α] :
    (shiftGraph α 1).chromaticNumber = ENat.card α := by
  rw [chromaticNumber_congr (shiftGraphOneIsoTop (α := α)), chromaticNumber_top_eq_enat_card]

/-- On `Fin m`, the `1`-uniform shift graph has chromatic number `m`. -/
@[simp, grind =]
theorem chromaticNumber_shiftGraph_fin_one (m : ℕ) :
    (shiftGraph (Fin m) 1).chromaticNumber = m := by
  rw [chromaticNumber_congr (shiftGraphOneIsoTop (α := Fin m)), chromaticNumber_top,
    Fintype.card_fin]

end BoundaryCases

/-! ### 4. Harner–Entringer Step-Down and Erdős–Hajnal Chromatic Growth -/

section ErdosHajnal

/-- **Harner–Entringer exponential step-down theorem**: for any preordered type `α`, uniformity
`k ≥ 1`, and palette size `C`, if `shiftGraph α (k + 1)` is `C`-colorable, then `shiftGraph α k` is
`(2 ^ C)`-colorable. -/
theorem colorable_shiftGraph_of_succ {α : Type*} [Preorder α] {k C : ℕ} (hk : 1 ≤ k)
    (hc : (shiftGraph α (k + 1)).Colorable C) :
    (shiftGraph α k).Colorable (2 ^ C) := by
  classical
  obtain ⟨c⟩ := hc
  let S : ShiftVertex α k → (Fin C → Bool) :=
    fun u col ↦ decide (∃ w : ShiftVertex α (k + 1), w.init = u ∧ c w = col)
  have hS : ∀ {u v : ShiftVertex α k}, IsShiftStep u v → S u ≠ S v := by
    intro u v huv heq
    obtain ⟨_, w, hw_init, hw_tail⟩ := huv
    have hmem_u : S u (c w) = true := by
      simpa [S] using ⟨w, hw_init, rfl⟩
    have hmem_v : S v (c w) = true := heq ▸ hmem_u
    obtain ⟨w', hw'_init, hc_eq⟩ : ∃ w' : ShiftVertex α (k + 1), w'.init = v ∧ c w' = c w := by
      simpa [S] using hmem_v
    have hstep : IsShiftStep w w' :=
      (isShiftStep_succ_iff_tail_eq_init hk w w').mpr (hw_tail.trans hw'_init.symm)
    have hadj : (shiftGraph α (k + 1)).Adj w w' := Or.inl hstep
    exact c.valid hadj hc_eq.symm
  let e : (Fin C → Bool) ≃ Fin (2 ^ C) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨Coloring.mk (fun u ↦ e (S u)) fun {u v} hadj hcol ↦ ?_⟩
  have hSuv : S u = S v := e.injective hcol
  rcases hadj with huv | hvu
  · exact hS huv hSuv
  · exact hS hvu hSuv.symm

/-- Iterated base-`2` exponential tower `shiftTower d r` ($T_0(r) = r$,
$T_{d+1}(r) = 2^{T_d(r)}$) governing the Erdős–Hajnal chromatic bound on shift graphs. -/
def shiftTower : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => 2 ^ shiftTower k r

@[simp, grind =]
theorem shiftTower_zero (r : ℕ) : shiftTower 0 r = r := rfl

@[simp, grind =]
theorem shiftTower_succ (k r : ℕ) : shiftTower (k + 1) r = 2 ^ shiftTower k r := rfl

/-- Iterated step-down along `d` uniformity levels (`k ≥ 1`): if `shiftGraph α (k + d)` is
`C`-colorable, then `shiftGraph α k` is `(shiftTower d C)`-colorable. -/
theorem colorable_shiftGraph_shiftTower_of_add {α : Type*} [Preorder α] {k d C : ℕ} (hk : 1 ≤ k)
    (hc : (shiftGraph α (k + d)).Colorable C) :
    (shiftGraph α k).Colorable (shiftTower d C) := by
  induction d generalizing k C with
  | zero => simpa using hc
  | succ d ih =>
    have hc' : (shiftGraph α ((k + 1) + d)).Colorable C := by
      rwa [Nat.add_right_comm]
    exact colorable_shiftGraph_of_succ hk (ih (Nat.le_add_left 1 k) hc')

/-- **Erdős–Hajnal finite shift-graph non-colorability**: for every uniformity `k ≥ 1`, palette
bound `r`, and `m > shiftTower (k - 1) r`, `shiftGraph (Fin m) k` is not `r`-colorable. -/
theorem not_colorable_shiftGraph_fin {k r m : ℕ} (hk : 1 ≤ k) (hm : shiftTower (k - 1) r < m) :
    ¬ (shiftGraph (Fin m) k).Colorable r := by
  intro hc
  have hc' : (shiftGraph (Fin m) (1 + (k - 1))).Colorable r := by
    rwa [Nat.add_sub_of_le hk]
  have hc1 : (shiftGraph (Fin m) 1).Colorable (shiftTower (k - 1) r) :=
    colorable_shiftGraph_shiftTower_of_add (le_refl 1) hc'
  have hle : (shiftGraph (Fin m) 1).chromaticNumber ≤ shiftTower (k - 1) r :=
    hc1.chromaticNumber_le
  rw [chromaticNumber_shiftGraph_fin_one, Nat.cast_le] at hle
  omega

/-- **Erdős–Hajnal shift-graph chromatic lower bound**: for every uniformity `k ≥ 1`, palette bound
`r`, and `m > shiftTower (k - 1) r`, `(r : ℕ∞) < (shiftGraph (Fin m) k).chromaticNumber`. -/
theorem lt_chromaticNumber_shiftGraph_fin {k r m : ℕ} (hk : 1 ≤ k)
    (hm : shiftTower (k - 1) r < m) :
    (r : ℕ∞) < (shiftGraph (Fin m) k).chromaticNumber := by
  by_contra! hle
  exact not_colorable_shiftGraph_fin hk hm (chromaticNumber_le_iff_colorable.mp hle)

/-- **Unbounded chromatic number of finite `k`-uniform shift graphs**: for every uniformity `k ≥ 1`
and palette size `r : ℕ`, there exists `m : ℕ` such that `shiftGraph (Fin m) k` is not
`r`-colorable (and hence `(r : ℕ∞) < (shiftGraph (Fin m) k).chromaticNumber`). -/
theorem exists_not_colorable_shiftGraph_fin {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ m : ℕ, ¬ (shiftGraph (Fin m) k).Colorable r :=
  ⟨shiftTower (k - 1) r + 1, not_colorable_shiftGraph_fin hk (Nat.lt_succ_self _)⟩

end ErdosHajnal

/-! ### 5. Exact $2$-Shift Threshold and Concrete Sharpness Witnesses -/

section TwoShiftSharpness

private def shiftTwoLeft {r : ℕ} (u : ShiftVertex (Fin (2 ^ (r + 1))) 2)
    (h : (u 1).1 < 2 ^ r) : ShiftVertex (Fin (2 ^ r)) 2 where
  toFun i := ⟨(u i).1, by
    fin_cases i
    · exact lt_trans (u.strictMono (by decide)) h
    · exact h⟩
  strictMono' := fun i j hij ↦ Fin.mk_lt_mk.mpr (u.strictMono hij)

private def shiftTwoRight {r : ℕ} (u : ShiftVertex (Fin (2 ^ (r + 1))) 2)
    (h : 2 ^ r ≤ (u 0).1) : ShiftVertex (Fin (2 ^ r)) 2 where
  toFun i := ⟨(u i).1 - 2 ^ r, by
    have hlt : (u i).1 < 2 ^ (r + 1) := (u i).2
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
    omega⟩
  strictMono' := fun i j hij ↦ by
    have hij_lt : (u i).1 < (u j).1 := u.strictMono hij
    have hi_ge : 2 ^ r ≤ (u i).1 := by
      fin_cases i
      · exact h
      · exact le_of_lt (lt_of_le_of_lt h (u.strictMono (by decide)))
    exact Fin.mk_lt_mk.mpr (by omega)

/-- **Sharpness upper bound for `2`-shift graphs**: for every `r : ℕ`, `shiftGraph (Fin (2 ^ r)) 2`
is `r`-colorable via recursive midpoint halving. -/
theorem colorable_shiftGraph_fin_two_pow (r : ℕ) :
    (shiftGraph (Fin (2 ^ r)) 2).Colorable r := by
  induction r with
  | zero =>
    have := isEmpty_shiftVertex_of_card_lt (α := Fin (2 ^ 0)) (k := 2) (by decide)
    exact Colorable.of_isEmpty 0
  | succ r ih =>
    obtain ⟨c⟩ := ih
    let col : ShiftVertex (Fin (2 ^ (r + 1))) 2 → Fin (r + 1) := fun u ↦
      if h1 : (u 1).1 < 2 ^ r then
        (c (shiftTwoLeft u h1)).castSucc
      else if h0 : 2 ^ r ≤ (u 0).1 then
        (c (shiftTwoRight u h0)).castSucc
      else
        Fin.last r
    have hstep : ∀ {u v : ShiftVertex (Fin (2 ^ (r + 1))) 2},
        IsShiftStep u v → col u ≠ col v := by
      intro u v huv heq
      have huv_coord := (isShiftStep_iff_coord (by decide) u v).mp huv
      have hmid : u 1 = v 0 := huv_coord.1 ⟨0, by decide⟩ (by decide)
      have hmid_val : (u 1).1 = (v 0).1 := congrArg Fin.val hmid
      have huv1 : (u ⟨1, by decide⟩).1 < (v ⟨1, by decide⟩).1 := huv_coord.2
      by_cases hu1 : (u 1).1 < 2 ^ r
      · simp only [col, hu1, ↓reduceDIte] at heq
        by_cases hv1 : (v 1).1 < 2 ^ r
        · simp only [hv1, ↓reduceDIte] at heq
          have hc_eq : c (shiftTwoLeft u hu1) = c (shiftTwoLeft v hv1) :=
            Fin.castSucc_injective r heq
          have hL : IsShiftStep (shiftTwoLeft u hu1) (shiftTwoLeft v hv1) := by
            rw [isShiftStep_iff_coord (by decide)]
            refine ⟨fun i hi ↦ ?_, Fin.mk_lt_mk.mpr huv1⟩
            fin_cases i
            · ext
              simpa [shiftTwoLeft] using hmid_val
            · simp at hi
          exact c.valid (Or.inl hL) hc_eq
        · have hv0 : ¬ 2 ^ r ≤ (v 0).1 := by omega
          simp only [hv1, hv0, ↓reduceDIte] at heq
          exact Fin.castSucc_ne_last _ heq
      · have hv1 : ¬ (v 1).1 < 2 ^ r := by
          have hv_lt : (v 0).1 < (v 1).1 := v.strictMono (by decide)
          omega
        have hv0 : 2 ^ r ≤ (v 0).1 := by omega
        simp only [col, hu1, hv1, hv0, ↓reduceDIte] at heq
        by_cases hu0 : 2 ^ r ≤ (u 0).1
        · simp only [hu0, ↓reduceDIte] at heq
          have hc_eq : c (shiftTwoRight u hu0) = c (shiftTwoRight v hv0) :=
            Fin.castSucc_injective r heq
          have hR : IsShiftStep (shiftTwoRight u hu0) (shiftTwoRight v hv0) := by
            rw [isShiftStep_iff_coord (by decide)]
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · fin_cases i
              · ext
                simpa [shiftTwoRight] using congrArg (· - 2 ^ r) hmid_val
              · simp at hi
            · have hu1' : ¬ (u ⟨1, by decide⟩).1 < 2 ^ r := hu1
              simp only [Nat.reduceSub, shiftTwoRight, Fin.mk_lt_mk]
              omega
          exact c.valid (Or.inl hR) hc_eq
        · simp only [hu0, ↓reduceDIte] at heq
          exact Fin.castSucc_ne_last _ heq.symm
    refine ⟨Coloring.mk col fun {u v} hadj heq ↦ ?_⟩
    rcases hadj with huv | hvu
    · exact hstep huv heq
    · exact hstep hvu heq.symm

/-- For every `m ≤ 2 ^ r`, `shiftGraph (Fin m) 2` is `r`-colorable. -/
theorem colorable_shiftGraph_fin_two_of_le_two_pow {m r : ℕ} (hm : m ≤ 2 ^ r) :
    (shiftGraph (Fin m) 2).Colorable r :=
  (colorable_shiftGraph_fin_two_pow r).of_hom (shiftGraphMap (Fin.castLEOrderEmb hm) 2).toHom

/-- Exact chromatic number at the power-of-two threshold: for every `r : ℕ`,
`(shiftGraph (Fin (2 ^ r)) 2).chromaticNumber = r`. -/
theorem chromaticNumber_shiftGraph_fin_two_pow (r : ℕ) :
    (shiftGraph (Fin (2 ^ r)) 2).chromaticNumber = r := by
  cases r with
  | zero =>
    have := isEmpty_shiftVertex_of_card_lt (α := Fin (2 ^ 0)) (k := 2) (by decide)
    simp
  | succ s =>
    rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨colorable_shiftGraph_fin_two_pow (s + 1), ?_⟩
    apply not_colorable_shiftGraph_fin (by decide)
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    change 2 ^ s < 2 ^ (s + 1)
    rw [pow_succ]
    omega

/-- Exact chromatic jump immediately past `2 ^ r`: for every `r : ℕ`,
`(shiftGraph (Fin (2 ^ r + 1)) 2).chromaticNumber = r + 1`. -/
theorem chromaticNumber_shiftGraph_fin_two_pow_succ (r : ℕ) :
    (shiftGraph (Fin (2 ^ r + 1)) 2).chromaticNumber = r + 1 := by
  rw [chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨colorable_shiftGraph_fin_two_of_le_two_pow ?_, ?_⟩
  · have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [pow_succ]
    omega
  · apply not_colorable_shiftGraph_fin (by decide)
    simp

/-- Concrete benchmark evaluation: `(shiftGraph (Fin 4) 2).chromaticNumber = 2`. -/
theorem chromaticNumber_shiftGraph_fin_four_two :
    (shiftGraph (Fin 4) 2).chromaticNumber = 2 :=
  chromaticNumber_shiftGraph_fin_two_pow 2

/-- Concrete benchmark evaluation: `(shiftGraph (Fin 5) 2).chromaticNumber = 3`. -/
theorem chromaticNumber_shiftGraph_fin_five_two :
    (shiftGraph (Fin 5) 2).chromaticNumber = 3 :=
  chromaticNumber_shiftGraph_fin_two_pow_succ 2

/-- Concrete sharpness benchmark at `k = 2, r = 2` (`shiftTower 1 2 = 4`):
`shiftGraph (Fin 4) 2` is `2`-colorable while the triangle-free graph `shiftGraph (Fin 5) 2` is not
`2`-colorable. -/
theorem shiftGraph_fin_four_five_sharpness :
    (shiftGraph (Fin 4) 2).Colorable 2 ∧ ¬ (shiftGraph (Fin 5) 2).Colorable 2 :=
  ⟨colorable_shiftGraph_fin_two_pow 2, not_colorable_shiftGraph_fin (by decide) (by decide)⟩

end TwoShiftSharpness

end SimpleGraph
