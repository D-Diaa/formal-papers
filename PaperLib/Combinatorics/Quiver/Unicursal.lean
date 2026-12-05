module

public import PaperLib.Combinatorics.Quiver.Subpath
public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph

import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki

/-!
# Unicursal Paths, Flow Balance, Swan's Parity Theorem, and Disconnecting Arrows

This module develops unicursal paths (Eulerian tours) in arbitrary quivers `V`, vertex flow
balance, Swan's parity theorem via Amitsur--Levitzki, and disconnecting-arrow component splittings:

1. **Unicursal paths and permutation signs**: `Quiver.Path.IsUnicursal` characterizes paths whose
   arrow sequence `Quiver.Path.toTotalList` is duplicate-free and exhaustive on `Quiver.Total V`.
   Existence of a unicursal path forces `Finite (Quiver.Total V)` and
   `p.length = Nat.card (Quiver.Total V)`, making `Quiver.UnicursalPath V i j` unconditionally
   finite (`Quiver.instFiniteUnicursalPath`). Relative to `e : Quiver.Total V ≃ Fin m`,
   `Quiver.Path.unicursalPerm` and `Quiver.Path.unicursalSign` transform equivariantly under
   renumbering.
2. **Vertex flow balance and Swan's Proposition 1**: `Quiver.flow V v` is the integer difference
   `outDegree V v - inDegree V v`. Any unicursal path `p : Path i j` balances all interior vertices
   to `0`, balances `i` to `0` when `i = j`, and assigns flows `1, -1` to `i, j` when `i ≠ j`
   (`Quiver.Path.IsUnicursal.flow_eq`). Underlying-graph preconnectedness holds iff
   `HasNoIsolatedVertex V ∨ Subsingleton V`; under `HasNoIsolatedVertex V`, every pair of vertices
   admits a directed path in at least one direction, upgrading to `Quiver.IsStronglyConnected V`
   when all flows vanish. `Quiver.IsolatedVertexUnicursalCounterexample` witnesses the necessity
   of ruling out isolated vertices.
3. **Swan's parity theorem**: for finite `G` with `2 * Nat.card G ≤ Nat.card (Quiver.Total G)`,
   evaluating `S_m = 0` on integer matrix units proves `Quiver.finsum_unicursalSign_eq_zero`,
   `Quiver.sum_unicursalSign_eq_zero`, and `Quiver.card_unicursalPath_sign_eq`, with positive
   witness `Quiver.SwanDoubleTwoCycle` and sharpness counterexample
   `Quiver.SwanTwoCycleCounterexample`.
4. **Disconnecting arrows and component splitting**: splitting a unicursal path at `α` as
   `γ₁.comp (α.hom.toPath.comp γ₂)` (`Quiver.Path.IsUnicursal.split_at_arrow`), when `α` lies on
   no positive-length oriented cycle, produces disjoint vertex supports equal to the weak components
   of `α.left` and `α.right` in `TauCeti.Quiver.TotalPath.avoidArrowSubquiver α`, proving
   `Quiver.Path.IsUnicursal.not_preconnected_avoidArrowSubquiver` and path-independence of the
   component arrow sets.

## Main declarations

* `Quiver.Path.IsUnicursal`, `Quiver.UnicursalPath`, `Quiver.instFiniteUnicursalPath`,
  `Quiver.Path.IsUnicursal.length_eq_natCard`, `Quiver.Path.unicursalPerm`,
  `Quiver.Path.unicursalSign`, `Quiver.Path.unicursalSign_comp_equiv`.
* `Quiver.flow`, `Quiver.Path.IsUnicursal.flow_eq`,
  `Quiver.Path.IsUnicursal.preconnected_underlyingGraph`,
  `Quiver.Path.IsUnicursal.preconnected_underlyingGraph_iff`,
  `Quiver.Path.IsUnicursal.connected_underlyingGraph`,
  `Quiver.path_connected_of_exists_isUnicursal`,
  `Quiver.isStronglyConnected_of_exists_isUnicursal_of_flow_eq_zero`,
  `Quiver.IsolatedVertexUnicursalCounterexample`.
* `Quiver.finsum_unicursalSign_eq_zero`, `Quiver.sum_unicursalSign_eq_zero`,
  `Quiver.card_unicursalPath_sign_eq`, `Quiver.SwanDoubleTwoCycle`,
  `Quiver.SwanTwoCycleCounterexample`.
* `Quiver.Path.IsUnicursal.split_at_arrow`,
  `Quiver.Path.IsUnicursal.disjoint_vertices_of_split`,
  `Quiver.Path.IsUnicursal.mem_vertices_left_iff_reachable`,
  `Quiver.Path.IsUnicursal.mem_vertices_right_iff_reachable`,
  `Quiver.Path.IsUnicursal.mem_toTotalList_left_iff_reachable`,
  `Quiver.Path.IsUnicursal.mem_toTotalList_right_iff_reachable`,
  `Quiver.Path.IsUnicursal.mem_toTotalList_left_iff_of_isUnicursal`,
  `Quiver.Path.IsUnicursal.not_reachable_avoidArrowSubquiver`,
  `Quiver.Path.IsUnicursal.not_preconnected_avoidArrowSubquiver`.
-/

@[expose] public section

universe u v

namespace Quiver

/-! ### 1. Unicursal paths and permutation signs -/

section UnicursalPaths

variable {V : Type u} [Quiver.{v} V]

/-- A directed path `p : Path i j` is *unicursal* (an Eulerian tour) if its arrow sequence
`p.toTotalList` is duplicate-free and contains every bundled arrow of `Quiver.Total V`. -/
def Path.IsUnicursal {i j : V} (p : Path i j) : Prop :=
  p.toTotalList.Nodup ∧ ∀ a : Quiver.Total V, a ∈ p.toTotalList

/-- Defining equation for `Quiver.Path.IsUnicursal`. -/
theorem Path.isUnicursal_def {i j : V} (p : Path i j) :
    p.IsUnicursal = (p.toTotalList.Nodup ∧ ∀ a : Quiver.Total V, a ∈ p.toTotalList) := rfl

/-- `p.IsUnicursal` holds iff `p.toTotalList` has no duplicates and contains every arrow of `V`. -/
@[simp, grind =]
theorem Path.isUnicursal_iff {i j : V} {p : Path i j} :
    p.IsUnicursal ↔ p.toTotalList.Nodup ∧ ∀ a : Quiver.Total V, a ∈ p.toTotalList := Iff.rfl

/-- The arrow list of a unicursal path has no duplicates. -/
theorem Path.IsUnicursal.nodup {i j : V} {p : Path i j} (hp : p.IsUnicursal) :
    p.toTotalList.Nodup := hp.1

/-- Every bundled arrow of `V` occurs in the arrow list of a unicursal path. -/
theorem Path.IsUnicursal.mem_toTotalList {i j : V} {p : Path i j} (hp : p.IsUnicursal)
    (a : Quiver.Total V) : a ∈ p.toTotalList := hp.2 a

/-- A quiver admitting a unicursal path has finitely many bundled arrows. -/
theorem Path.IsUnicursal.finite_total {i j : V} {p : Path i j} (hp : p.IsUnicursal) :
    Finite (Quiver.Total V) :=
  @Finite.of_fintype _ ⟨⟨p.toTotalList, hp.1⟩, hp.2⟩

/-- The length of any unicursal path equals `Nat.card (Quiver.Total V)`. -/
theorem Path.IsUnicursal.length_eq_natCard {i j : V} {p : Path i j} (hp : p.IsUnicursal) :
    p.length = Nat.card (Quiver.Total V) := by
  let f : Fintype (Quiver.Total V) := ⟨⟨p.toTotalList, hp.1⟩, hp.2⟩
  rw [@Nat.card_eq_fintype_card (Quiver.Total V) f]
  exact (Path.length_toTotalList p).symm

/-- Relative to an arrow numbering `e : Quiver.Total V ≃ Fin m`, every unicursal path has arrow list
of length `m`. -/
theorem Path.IsUnicursal.length_toTotalList_eq {m : ℕ} (e : Quiver.Total V ≃ Fin m)
    {i j : V} {p : Path i j} (hp : p.IsUnicursal) : p.toTotalList.length = m := by
  rw [Path.length_toTotalList, hp.length_eq_natCard, Nat.card_congr e, Nat.card_fin]

/-- The type of unicursal paths (Eulerian tours) from `i` to `j` in a quiver `V`. -/
abbrev UnicursalPath (V : Type u) [Quiver.{v} V] (i j : V) :=
  { p : Path i j // p.IsUnicursal }

/-- The permutation in `Equiv.Perm (Fin m)` recording the order in which a unicursal path `p`
traverses the arrows of `V` under the numbering `e : Quiver.Total V ≃ Fin m`. -/
noncomputable def Path.unicursalPerm {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective
    (fun k : Fin m ↦ e (p.toTotalList[k.1]'(by rw [hp.length_toTotalList_eq e]; exact k.2)))
    (Finite.injective_iff_bijective.mp fun _ _ h ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hp.1).mp (e.injective h)))

/-- Defining equation for `Quiver.Path.unicursalPerm`. -/
theorem Path.unicursalPerm_def {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) :
    Path.unicursalPerm e p hp =
      Equiv.ofBijective
        (fun k : Fin m ↦ e (p.toTotalList[k.1]'(by rw [hp.length_toTotalList_eq e]; exact k.2)))
        (Finite.injective_iff_bijective.mp fun _ _ h ↦
          Fin.ext ((List.Nodup.getElem_inj_iff hp.1).mp (e.injective h))) := rfl

/-- Evaluating `unicursalPerm e p hp` at step `k` gives the `e`-index of the `k`-th arrow of `p`. -/
@[simp, grind =]
theorem Path.unicursalPerm_apply {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) (k : Fin m) :
    Path.unicursalPerm e p hp k =
      e (p.toTotalList[k.1]'(by rw [hp.length_toTotalList_eq e]; exact k.2)) := rfl

/-- Applying `e.symm` along `unicursalPerm e p hp` reconstructs `p.toTotalList`. -/
theorem Path.ofFn_unicursalPerm {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) :
    List.ofFn (fun k : Fin m ↦ e.symm (Path.unicursalPerm e p hp k)) = p.toTotalList :=
  List.ext_getElem (by simp [hp.length_toTotalList_eq e]) fun _ _ _ ↦ by simp

/-- Two unicursal paths with the same endpoints and the same traversal permutation are equal. -/
theorem Path.eq_of_unicursalPerm_eq {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    {p q : Path i j} {hp : p.IsUnicursal} {hq : q.IsUnicursal}
    (h : Path.unicursalPerm e p hp = Path.unicursalPerm e q hq) : p = q := by
  apply Path.toTotalList_injective i j
  rw [← Path.ofFn_unicursalPerm e p hp, ← Path.ofFn_unicursalPerm e q hq, h]

/-- At fixed endpoints `i, j`, `unicursalPerm e` is injective on `UnicursalPath V i j`. -/
theorem unicursalPerm_injective {m : ℕ} (e : Quiver.Total V ≃ Fin m) (i j : V) :
    Function.Injective (fun p : UnicursalPath V i j ↦ Path.unicursalPerm e p.1 p.2) :=
  fun _ _ h ↦ Subtype.ext (Path.eq_of_unicursalPerm_eq e h)

/-- For any quiver `V` and vertices `i, j`, `UnicursalPath V i j` is unconditionally finite. -/
instance instFiniteUnicursalPath (V : Type u) [Quiver.{v} V] (i j : V) :
    Finite (UnicursalPath V i j) := by
  rcases isEmpty_or_nonempty (UnicursalPath V i j) with h | ⟨⟨_, hp₀⟩⟩
  · infer_instance
  · have : Finite (Quiver.Total V) := hp₀.finite_total
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quiver.Total V)
    exact Finite.of_injective _ (unicursalPerm_injective e i j)

/-- Renumbering arrows by `τ : Equiv.Perm (Fin m)` left-multiplies `unicursalPerm` by `τ`. -/
theorem Path.unicursalPerm_comp_equiv {m : ℕ} (e : Quiver.Total V ≃ Fin m)
    (τ : Equiv.Perm (Fin m)) {i j : V} (p : Path i j) (hp : p.IsUnicursal) :
    Path.unicursalPerm (e.trans τ) p hp = τ * Path.unicursalPerm e p hp := by
  ext k; simp [Equiv.Perm.mul_apply]

/-- The permutation sign `ℤˣ` of a unicursal path `p` relative to an arrow numbering
`e : Quiver.Total V ≃ Fin m`. -/
noncomputable def Path.unicursalSign {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) : ℤˣ :=
  Equiv.Perm.sign (Path.unicursalPerm e p hp)

/-- Defining equation for `Quiver.Path.unicursalSign`. -/
theorem Path.unicursalSign_def {m : ℕ} (e : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) :
    Path.unicursalSign e p hp = Equiv.Perm.sign (Path.unicursalPerm e p hp) := rfl

/-- Renumbering arrows by `τ : Equiv.Perm (Fin m)` multiplies `unicursalSign` by `sign τ`. -/
theorem Path.unicursalSign_comp_equiv {m : ℕ} (e : Quiver.Total V ≃ Fin m)
    (τ : Equiv.Perm (Fin m)) {i j : V} (p : Path i j) (hp : p.IsUnicursal) :
    Path.unicursalSign (e.trans τ) p hp = Equiv.Perm.sign τ * Path.unicursalSign e p hp := by
  rw [Path.unicursalSign_def, Path.unicursalPerm_comp_equiv, map_mul, ← Path.unicursalSign_def]

/-- Changing between any two arrow numberings `e₁, e₂ : Quiver.Total V ≃ Fin m` multiplies
`unicursalSign` by the sign of the transition permutation `e₁.symm.trans e₂`. -/
theorem Path.unicursalSign_congr_equiv {m : ℕ} (e₁ e₂ : Quiver.Total V ≃ Fin m) {i j : V}
    (p : Path i j) (hp : p.IsUnicursal) :
    Path.unicursalSign e₂ p hp =
      Equiv.Perm.sign (e₁.symm.trans e₂) * Path.unicursalSign e₁ p hp := by
  have he : e₁.trans (e₁.symm.trans e₂) = e₂ := by ext x; simp
  conv_lhs => rw [← he]
  exact Path.unicursalSign_comp_equiv e₁ (e₁.symm.trans e₂) p hp

end UnicursalPaths

/-! ### 2. Vertex flow balance, Swan's Proposition 1, and connectivity -/

section FlowAndConnectivity

variable {V : Type u} [Quiver.{v} V]

/-- The integer flow of a vertex `v` in a quiver `V`: out-degree minus in-degree. -/
noncomputable def flow (V : Type u) [Quiver.{v} V] (v : V) : ℤ :=
  (Quiver.outDegree V v : ℤ) - (Quiver.inDegree V v : ℤ)

/-- Defining equation for `Quiver.flow`. -/
theorem flow_def (V : Type u) [Quiver.{v} V] (v : V) :
    flow V v = (Quiver.outDegree V v : ℤ) - (Quiver.inDegree V v : ℤ) := rfl

/-- A vertex has flow zero iff its out-degree equals its in-degree. -/
theorem flow_eq_zero_iff (V : Type u) [Quiver.{v} V] (v : V) :
    flow V v = 0 ↔ Quiver.outDegree V v = Quiver.inDegree V v := by
  rw [flow_def, sub_eq_zero, Nat.cast_inj]

/-- A quiver is balanced iff every vertex has flow zero. -/
theorem isBalanced_iff_forall_flow_eq_zero (V : Type u) [Quiver.{v} V] :
    IsBalanced V ↔ ∀ v : V, flow V v = 0 := by
  simp only [isBalanced_iff, flow_eq_zero_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- Reversing all arrows negates the flow at every vertex. -/
@[simp, grind =]
theorem flow_op (V : Type u) [Quiver.{v} V] (v : V) :
    flow Vᵒᵖ (Opposite.op v) = -flow V v := by
  rw [flow_def, flow_def, outDegree_op, inDegree_op, neg_sub]

private def totalLeftEquivStar (v : V) :
    { a : Quiver.Total V // a.left = v } ≃ Quiver.Star v where
  toFun | ⟨⟨_, r, f⟩, rfl⟩ => ⟨r, f⟩
  invFun s := ⟨⟨v, s.1, s.2⟩, rfl⟩
  left_inv := by rintro ⟨⟨_, _, _⟩, rfl⟩; rfl
  right_inv := by rintro ⟨_, _⟩; rfl

private def totalRightEquivCostar (v : V) :
    { a : Quiver.Total V // a.right = v } ≃ Quiver.Costar v where
  toFun | ⟨⟨l, _, f⟩, rfl⟩ => ⟨l, f⟩
  invFun c := ⟨⟨c.1, v, c.2⟩, rfl⟩
  left_inv := by rintro ⟨⟨_, _, _⟩, rfl⟩; rfl
  right_inv := by rintro ⟨_, _⟩; rfl

private theorem natCard_subtype_eq_countP {α : Type*} (l : List α) (hl : l.Nodup)
    (hmem : ∀ x : α, x ∈ l) (P : α → Prop) [DecidablePred P] :
    Nat.card { x : α // P x } = l.countP (fun x ↦ decide (P x)) := by
  let l' : List { x : α // P x } :=
    (l.filter (fun x ↦ decide (P x))).pmap
      (fun x hx ↦ ⟨x, of_decide_eq_true hx⟩) (fun _ hx ↦ (List.mem_filter.mp hx).2)
  have hl'_nodup : l'.Nodup := (hl.filter _).pmap fun _ _ _ _ h ↦ congrArg Subtype.val h
  have hl'_mem : ∀ y : { x : α // P x }, y ∈ l' := fun ⟨x, hx⟩ ↦
    List.mem_pmap.mpr ⟨x, List.mem_filter.mpr ⟨hmem x, decide_eq_true hx⟩, rfl⟩
  let f : Fintype { x : α // P x } := ⟨⟨l', hl'_nodup⟩, hl'_mem⟩
  rw [@Nat.card_eq_fintype_card _ f]
  change l'.length = l.countP (fun x ↦ decide (P x))
  rw [List.length_pmap, List.countP_eq_length_filter]

private theorem path_out_sub_in_count [DecidableEq V] {i j : V} (p : Path i j) (v : V) :
    (p.toTotalList.countP (fun a ↦ decide (a.left = v)) : ℤ) -
      (p.toTotalList.countP (fun a ↦ decide (a.right = v)) : ℤ) =
      (if i = v then 1 else 0) - (if j = v then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons b c q e ih =>
    simp only [Path.toTotalList_cons, List.countP_append, List.countP_cons, List.countP_nil,
      Nat.cast_add]
    have hb : (if decide (b = v) = true then 1 else 0 : ℤ) = if b = v then 1 else 0 := by
      split_ifs <;> simp_all
    have hc : (if decide (c = v) = true then 1 else 0 : ℤ) = if c = v then 1 else 0 := by
      split_ifs <;> simp_all
    grind

/-- **Swan's Proposition 1 (flow balance)**: if `p : Path i j` is a unicursal path in `V`, then
every vertex other than `i` and `j` has flow `0`, `i` has flow `0` when `i = j`, and `i, j` have
flows `1, -1` respectively when `i ≠ j`. -/
theorem Path.IsUnicursal.flow_eq {i j : V} {p : Path i j} (hp : p.IsUnicursal) :
    (∀ v : V, v ≠ i → v ≠ j → flow V v = 0) ∧
    (i = j → flow V i = 0) ∧
    (i ≠ j → flow V i = 1 ∧ flow V j = -1) := by
  classical
  have hflow : ∀ v : V, flow V v = (if i = v then 1 else 0) - (if j = v then 1 else 0) := by
    intro v
    rw [flow_def, outDegree_def, inDegree_def,
      ← Nat.card_congr (totalLeftEquivStar v), ← Nat.card_congr (totalRightEquivCostar v),
      natCard_subtype_eq_countP p.toTotalList hp.1 hp.2 (fun a ↦ a.left = v),
      natCard_subtype_eq_countP p.toTotalList hp.1 hp.2 (fun a ↦ a.right = v)]
    exact path_out_sub_in_count p v
  refine ⟨fun v hvi hvj ↦ by simp [hflow v, hvi.symm, hvj.symm],
    fun hij ↦ by subst hij; simp [hflow i],
    fun hij ↦ ⟨by simp [hflow i, hij.symm], by simp [hflow j, hij]⟩⟩

/-- If a unicursal path `p : Path i j` exists in a quiver where every vertex has flow `0`, then
`p` is closed (`i = j`). -/
theorem Path.IsUnicursal.eq_of_forall_flow_eq_zero {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) (hflow : ∀ x : V, flow V x = 0) : i = j := by
  by_contra hij
  have hi : flow V i = 1 := (hp.flow_eq.2.2 hij).1
  have h0 : flow V i = 0 := hflow i
  omega

private theorem left_mem_vertices_of_mem_toTotalList {i j : V} {p : Path i j}
    {a : Quiver.Total V} (ha : a ∈ p.toTotalList) : a.left ∈ p.vertices := by
  induction p with
  | nil => simp at ha
  | @cons _ _ q _ ih =>
    simp only [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at ha
    rw [Path.mem_vertices_cons]
    rcases ha with ha | rfl
    · exact Or.inl (ih ha)
    · exact Or.inl q.end_mem_vertices

private theorem right_mem_vertices_of_mem_toTotalList {i j : V} {p : Path i j}
    {a : Quiver.Total V} (ha : a ∈ p.toTotalList) : a.right ∈ p.vertices := by
  induction p with
  | nil => simp at ha
  | @cons _ _ q _ ih =>
    simp only [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at ha
    rw [Path.mem_vertices_cons]
    rcases ha with ha | rfl
    · exact Or.inl (ih ha)
    · exact Or.inr rfl

private theorem reachable_underlyingGraph_of_path {u v : V} (p : Path u v) :
    (TauCeti.Quiver.underlyingGraph V).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl u
  | @cons b c _ e ih =>
    by_cases hbc : b = c
    · exact hbc ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (TauCeti.Quiver.underlyingGraph_adj_of_hom e hbc))

private theorem exists_path_or_path_of_mem_vertices {a b u v : V} (p : Path a b)
    (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) :
    Nonempty (Path u v) ∨ Nonempty (Path v u) := by
  obtain ⟨m, hm, rfl⟩ := List.exists_mem_iff_getElem.mp ⟨u, hu, rfl⟩
  obtain ⟨n, hn, rfl⟩ := List.exists_mem_iff_getElem.mp ⟨v, hv, rfl⟩
  have hsub : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < p.vertices.length) (hk₂ : k₂ < p.vertices.length),
      k₁ ≤ k₂ → Nonempty (Path p.vertices[k₁] p.vertices[k₂]) := by
    intro k₁ k₂ hk₁ hk₂ hle
    obtain ⟨w₁, p₁, p₂, hp₁, hlen₁, hw₁⟩ := p.exists_eq_comp_and_length_eq_of_lt_length k₁ hk₁
    have hle₂ : k₂ - k₁ ≤ p₂.length := by
      have hplen := congrArg Path.length hp₁
      rw [Path.length_comp, hlen₁] at hplen; rw [Path.vertices_length] at hk₂; omega
    obtain ⟨w₂, q₁, q₂, hq, hqlen⟩ := p₂.exists_eq_comp_of_le_length hle₂
    have hw₂ : p.vertices[k₂] = w₂ := by
      have h1 : (p₁.comp q₁).length = k₂ := by rw [Path.length_comp, hlen₁, hqlen]; omega
      have h2 : p = (p₁.comp q₁).comp q₂ := by rw [hp₁, hq, Path.comp_assoc]
      subst h2 h1; simp
    rw [← hw₁, hw₂]; exact ⟨q₁⟩
  rcases le_total m n with hmn | hnm
  · exact Or.inl (hsub hm hn hmn)
  · exact Or.inr (hsub hn hm hnm)

/-- If `V` has no isolated vertices, every unicursal path visits every vertex of `V`. -/
theorem Path.IsUnicursal.mem_vertices_of_hasNoIsolatedVertex {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) (hno : HasNoIsolatedVertex V) (v : V) : v ∈ p.vertices := by
  rcases (hasNoIsolatedVertex_iff V).mp hno v with hs | hc
  · obtain ⟨⟨w, e⟩⟩ := hs; exact left_mem_vertices_of_mem_toTotalList (hp.2 ⟨v, w, e⟩)
  · obtain ⟨⟨u, e⟩⟩ := hc; exact right_mem_vertices_of_mem_toTotalList (hp.2 ⟨u, v, e⟩)

/-- **Path-connectedness of unicursal quivers without isolated vertices**: for every two vertices
`u, v`, there exists a directed path from `u` to `v` or from `v` to `u`. -/
theorem Path.IsUnicursal.nonempty_path_or_nonempty_path {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) (hno : HasNoIsolatedVertex V) (u v : V) :
    Nonempty (Path u v) ∨ Nonempty (Path v u) :=
  exists_path_or_path_of_mem_vertices p (hp.mem_vertices_of_hasNoIsolatedVertex hno u)
    (hp.mem_vertices_of_hasNoIsolatedVertex hno v)

/-- If a quiver without isolated vertices admits a unicursal path, then every pair of vertices is
joined by a directed path in at least one direction. -/
theorem path_connected_of_exists_isUnicursal
    (hex : ∃ (i j : V) (p : Path i j), p.IsUnicursal) (hno : HasNoIsolatedVertex V) (u v : V) :
    Nonempty (Path u v) ∨ Nonempty (Path v u) := by
  obtain ⟨_, _, _, hp⟩ := hex; exact hp.nonempty_path_or_nonempty_path hno u v

/-- **Swan's Proposition 1 (connectedness)**: if a quiver admits a unicursal path and has no
isolated vertices (or is a subsingleton), its underlying simple graph is preconnected. -/
theorem Path.IsUnicursal.preconnected_underlyingGraph {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) (h : HasNoIsolatedVertex V ∨ Subsingleton V) :
    (TauCeti.Quiver.underlyingGraph V).Preconnected := by
  intro u v
  rcases h with hno | hsub
  · rcases hp.nonempty_path_or_nonempty_path hno u v with hq | hq
    · obtain ⟨q⟩ := hq; exact reachable_underlyingGraph_of_path q
    · obtain ⟨q⟩ := hq; exact (reachable_underlyingGraph_of_path q).symm
  · rw [Subsingleton.elim u v]

/-- In a quiver admitting a unicursal path, underlying-graph preconnectedness holds if and only if
the quiver has no isolated vertices or is a subsingleton. -/
theorem Path.IsUnicursal.preconnected_underlyingGraph_iff {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) :
    (TauCeti.Quiver.underlyingGraph V).Preconnected ↔ HasNoIsolatedVertex V ∨ Subsingleton V := by
  refine ⟨fun hpre ↦ ?_, hp.preconnected_underlyingGraph⟩
  by_cases hsub : Subsingleton V
  · exact Or.inr hsub
  · refine Or.inl ((hasNoIsolatedVertex_iff V).mpr fun v ↦ ?_)
    have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hwv⟩ := exists_ne v
    obtain ⟨walk⟩ := hpre v w
    cases walk with
    | nil => exact (hwv rfl).elim
    | @cons _ u _ hadj _ =>
      rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with he | he
      · obtain ⟨e⟩ := he; exact Or.inl ⟨⟨u, e⟩⟩
      · obtain ⟨e⟩ := he; exact Or.inr ⟨⟨u, e⟩⟩

/-- A nonempty quiver admitting a unicursal path and having no isolated vertices (or a single
vertex) has connected underlying simple graph. -/
theorem Path.IsUnicursal.connected_underlyingGraph [Nonempty V] {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) (h : HasNoIsolatedVertex V ∨ Subsingleton V) :
    (TauCeti.Quiver.underlyingGraph V).Connected :=
  ⟨hp.preconnected_underlyingGraph h⟩

/-- **Strong path-connectedness of zero-flow unicursal quivers**: if a quiver without isolated
vertices admits a unicursal path and every vertex has flow `0`, then the quiver is strongly
connected. -/
theorem Path.IsUnicursal.isStronglyConnected_of_flow_eq_zero {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) (hno : HasNoIsolatedVertex V) (hflow : ∀ x : V, flow V x = 0) :
    IsStronglyConnected V := by
  obtain rfl : i = j := hp.eq_of_forall_flow_eq_zero hflow
  intro u v
  obtain ⟨_, pu₂, -⟩ :=
    p.exists_eq_comp_of_mem_vertices (hp.mem_vertices_of_hasNoIsolatedVertex hno u)
  obtain ⟨qv₁, _, -⟩ :=
    p.exists_eq_comp_of_mem_vertices (hp.mem_vertices_of_hasNoIsolatedVertex hno v)
  exact ⟨pu₂.comp qv₁⟩

/-- If a quiver without isolated vertices admits a unicursal path and every vertex has flow `0`,
then it is strongly connected. -/
theorem isStronglyConnected_of_exists_isUnicursal_of_flow_eq_zero
    (hex : ∃ (i j : V) (p : Path i j), p.IsUnicursal) (hno : HasNoIsolatedVertex V)
    (hflow : ∀ x : V, flow V x = 0) : IsStronglyConnected V := by
  obtain ⟨_, _, _, hp⟩ := hex; exact hp.isStronglyConnected_of_flow_eq_zero hno hflow

/-- Errata witness for Swan's Proposition 1: the three-vertex quiver on `Fin 3` carrying a single
arrow `0 ⟶ 1` and isolated vertex `2`. It admits a unicursal path `0 ⟶* 1`, yet its underlying
graph is disconnected. -/
@[ext]
structure IsolatedVertexUnicursalCounterexample : Type where
  /-- Underlying vertex label in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Arrow family of `IsolatedVertexUnicursalCounterexample`: a single arrow `⟨0⟩ ⟶ ⟨1⟩`. -/
inductive IsolatedVertexHom :
    IsolatedVertexUnicursalCounterexample → IsolatedVertexUnicursalCounterexample → Type
  | /-- The unique arrow from vertex `0` to vertex `1`. -/
    arrow01 : IsolatedVertexHom ⟨0⟩ ⟨1⟩

/-- Canonical quiver instance on `IsolatedVertexUnicursalCounterexample`. -/
instance instQuiverIsolatedVertexUnicursalCounterexample :
    Quiver IsolatedVertexUnicursalCounterexample := ⟨IsolatedVertexHom⟩

/-- `IsolatedVertexUnicursalCounterexample` is nontrivial (`⟨0⟩ ≠ ⟨2⟩`). -/
instance instNontrivialIsolatedVertexUnicursalCounterexample :
    Nontrivial IsolatedVertexUnicursalCounterexample := ⟨⟨⟨0⟩, ⟨2⟩, by decide⟩⟩

namespace IsolatedVertexUnicursalCounterexample

/-- `IsolatedVertexUnicursalCounterexample` admits a unicursal path from `⟨0⟩` to `⟨1⟩`. -/
theorem exists_isUnicursal :
    ∃ p : Path (⟨0⟩ : IsolatedVertexUnicursalCounterexample) ⟨1⟩, p.IsUnicursal := by
  refine ⟨Quiver.Hom.toPath (V := IsolatedVertexUnicursalCounterexample) IsolatedVertexHom.arrow01,
    by simp, ?_⟩
  rintro ⟨_, _, f⟩; cases f; simp

/-- The underlying graph of `IsolatedVertexUnicursalCounterexample` is not preconnected. -/
theorem not_preconnected_underlyingGraph :
    ¬ (TauCeti.Quiver.underlyingGraph IsolatedVertexUnicursalCounterexample).Preconnected := by
  intro hpre; obtain ⟨w⟩ := hpre ⟨2⟩ ⟨0⟩
  cases w with
  | @cons _ _ _ hadj _ =>
    rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with hf | hf
    · obtain ⟨f⟩ := hf; cases f
    · obtain ⟨f⟩ := hf; cases f

/-- `IsolatedVertexUnicursalCounterexample` fails `HasNoIsolatedVertex` at vertex `⟨2⟩`. -/
theorem not_hasNoIsolatedVertex :
    ¬ HasNoIsolatedVertex IsolatedVertexUnicursalCounterexample := by
  intro hno
  rcases (hasNoIsolatedVertex_iff IsolatedVertexUnicursalCounterexample).mp hno ⟨2⟩ with hs | hc
  · obtain ⟨⟨_, f⟩⟩ := hs; cases f
  · obtain ⟨⟨_, f⟩⟩ := hc; cases f

end IsolatedVertexUnicursalCounterexample

end FlowAndConnectivity

/-! ### 3. Swan's parity theorem via Amitsur--Levitzki -/

section SwanParityTheorem

private theorem prod_map_matrixSingle_apply {G : Type u} [Quiver.{v} G] [Fintype G]
    [DecidableEq G] (l : List (Quiver.Total G)) (i j : G) :
    ((∃ p : Path i j, p.toTotalList = l) →
        (l.map fun a ↦ Matrix.single a.left a.right (1 : ℤ)).prod i j = 1) ∧
    ((¬ ∃ p : Path i j, p.toTotalList = l) →
        (l.map fun a ↦ Matrix.single a.left a.right (1 : ℤ)).prod i j = 0) := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      rw [ite_eq_left_iff]; intro hne; exact (hne (Path.toTotalList_eq_nil_iff.mp hp).1).elim
    · intro hne
      rw [ite_eq_right_iff]; rintro rfl; exact (hne ⟨Path.nil, Path.toTotalList_nil⟩).elim
  | append_singleton l' a ih =>
    rcases a with ⟨u, w, f⟩
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    by_cases hwj : j = w
    · subst hwj
      rw [Matrix.mul_single_apply_same, mul_one]
      have hiff : (∃ p : Path i j, p.toTotalList = l' ++ [⟨u, j, f⟩]) ↔
          ∃ q : Path i u, q.toTotalList = l' := by
        refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨q.cons f, by simp [hq]⟩⟩
        rintro ⟨p, hp⟩
        cases p with
        | nil => simp at hp
        | @cons b _ q g =>
          rw [Path.toTotalList_cons] at hp
          obtain ⟨hlist, hlast⟩ := List.append_inj' hp rfl
          simp only [List.cons.injEq, and_true, Total.mk.injEq] at hlast
          obtain ⟨rfl, -, -⟩ := hlast; exact ⟨q, hlist⟩
      exact ⟨fun h ↦ (ih u).1 (hiff.mp h), fun h ↦ (ih u).2 (mt hiff.mpr h)⟩
    · rw [Matrix.mul_single_apply_of_ne (hbj := hwj)]
      refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun _ ↦ rfl⟩
      cases p with
      | nil => simp at hp
      | @cons b _ q g =>
        rw [Path.toTotalList_cons] at hp
        obtain ⟨-, hlast⟩ := List.append_inj' hp rfl
        simp only [List.cons.injEq, and_true, Total.mk.injEq] at hlast
        exact (hwj hlast.2.1).elim

private theorem sum_unicursalSign_eq_zero_of_fintype {G : Type u} [Quiver.{v} G] [Fintype G]
    {m : ℕ} (e : Quiver.Total G ≃ Fin m) (hm : 2 * Fintype.card G ≤ m) (i j : G)
    [Fintype (UnicursalPath G i j)] :
    ∑ p : UnicursalPath G i j, (Path.unicursalSign e p.1 p.2 : ℤ) = 0 := by
  classical
  let M : Fin m → Matrix G G ℤ :=
    fun r ↦ Matrix.single (e.symm r).left (e.symm r).right (1 : ℤ)
  have hstd : (Algebra.standardIdentity m M) i j = 0 := by
    rw [PaperLib.Matrix.standardIdentity_eq_zero_of_two_mul_card_le ℤ hm M]; rfl
  rw [Algebra.standardIdentity_def, Matrix.sum_apply] at hstd
  let emb : UnicursalPath G i j → Equiv.Perm (Fin m) := fun p ↦ Path.unicursalPerm e p.1 p.2
  have hemb_inj : Function.Injective emb := unicursalPerm_injective e i j
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ • (List.ofFn fun k : Fin m ↦ M (σ k)).prod) i j =
        if σ ∈ Finset.univ.image emb then (Equiv.Perm.sign σ : ℤ) else 0 := by
    intro σ
    rw [Matrix.smul_apply, Units.smul_def, zsmul_eq_mul]
    have hmap : (List.ofFn fun k : Fin m ↦ M (σ k)) =
        (List.ofFn fun k : Fin m ↦ e.symm (σ k)).map
          (fun a ↦ Matrix.single a.left a.right (1 : ℤ)) := by rw [List.map_ofFn]; rfl
    rw [hmap]
    have hiff : (∃ p : Path i j, p.toTotalList = List.ofFn fun k : Fin m ↦ e.symm (σ k)) ↔
        σ ∈ Finset.univ.image emb := by
      refine ⟨?_, fun hσ ↦ ?_⟩
      · rintro ⟨p, hp⟩
        have hnd : p.toTotalList.Nodup :=
          hp ▸ List.nodup_ofFn.mpr (e.symm.injective.comp σ.injective)
        have hmem : ∀ a : Quiver.Total G, a ∈ p.toTotalList := fun a ↦ by
          rw [hp, List.mem_ofFn]; exact ⟨σ.symm (e a), by simp⟩
        refine Finset.mem_image.mpr ⟨⟨p, hnd, hmem⟩, Finset.mem_univ _, ?_⟩
        ext k; simp [emb, hp]
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hσ
        exact ⟨p.1, (Path.ofFn_unicursalPerm e p.1 p.2).symm⟩
    have hprod := prod_map_matrixSingle_apply (List.ofFn fun k : Fin m ↦ e.symm (σ k)) i j
    by_cases hmem : σ ∈ Finset.univ.image emb
    · rw [hprod.1 (hiff.mpr hmem), mul_one]; simp [hmem]
    · rw [hprod.2 (mt hiff.mp hmem), mul_zero]; simp [hmem]
  have hsum :
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ • (List.ofFn fun k : Fin m ↦ M (σ k)).prod) i j =
        ∑ p : UnicursalPath G i j, (Path.unicursalSign e p.1 p.2 : ℤ) := by
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]; rfl
  exact hsum.symm.trans hstd

/-- **Swan's parity theorem (finsum form)**: in a finite quiver `G` with
`2 * Nat.card G ≤ Nat.card (Quiver.Total G)`, the signed sum of all unicursal paths from `i` to `j`
vanishes for every arrow numbering `e : Quiver.Total G ≃ Fin m`. -/
theorem finsum_unicursalSign_eq_zero {G : Type u} [Quiver.{v} G] [Finite G] {m : ℕ}
    (e : Quiver.Total G ≃ Fin m) (hm : 2 * Nat.card G ≤ Nat.card (Quiver.Total G)) (i j : G) :
    ∑ᶠ p : UnicursalPath G i j, (Path.unicursalSign e p.1 p.2 : ℤ) = 0 := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (UnicursalPath G i j) := Fintype.ofFinite (UnicursalPath G i j)
  rw [finsum_eq_sum_of_fintype]
  have hm' : 2 * Fintype.card G ≤ m := by
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_fin m, ← Nat.card_congr e]
  exact sum_unicursalSign_eq_zero_of_fintype e hm' i j

/-- **Swan's parity theorem (Fintype sum form)**: in a finite quiver `G` with
`2 * Nat.card G ≤ Nat.card (Quiver.Total G)`, the sum of `unicursalSign e p.1 p.2` over
`UnicursalPath G i j` is `0`. -/
theorem sum_unicursalSign_eq_zero {G : Type u} [Quiver.{v} G] [Finite G] {m : ℕ}
    (e : Quiver.Total G ≃ Fin m) (hm : 2 * Nat.card G ≤ Nat.card (Quiver.Total G)) (i j : G)
    [Fintype (UnicursalPath G i j)] :
    ∑ p : UnicursalPath G i j, (Path.unicursalSign e p.1 p.2 : ℤ) = 0 := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_unicursalSign_eq_zero e hm i j

/-- **Swan's parity theorem**: in a finite quiver `G` with
`2 * Nat.card G ≤ Nat.card (Quiver.Total G)`, for every arrow numbering `e : Quiver.Total G ≃ Fin m`
and all vertices `i, j : G`, equally many unicursal paths from `i` to `j` have sign `1` and sign
`-1`. -/
theorem card_unicursalPath_sign_eq {G : Type u} [Quiver.{v} G] [Finite G] {m : ℕ}
    (e : Quiver.Total G ≃ Fin m) (hm : 2 * Nat.card G ≤ Nat.card (Quiver.Total G)) (i j : G) :
    Nat.card { p : UnicursalPath G i j // Path.unicursalSign e p.1 p.2 = 1 } =
      Nat.card { p : UnicursalPath G i j // Path.unicursalSign e p.1 p.2 = -1 } := by
  classical
  have : Fintype (UnicursalPath G i j) := Fintype.ofFinite (UnicursalPath G i j)
  let sgn : UnicursalPath G i j → ℤˣ := fun p ↦ Path.unicursalSign e p.1 p.2
  have hsum : ∑ p : UnicursalPath G i j, (sgn p : ℤ) = 0 := sum_unicursalSign_eq_zero e hm i j
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ sgn p = 1)] at hsum
  have hpos : ∑ p ∈ Finset.univ.filter (fun p ↦ sgn p = 1), (sgn p : ℤ) =
      ((Finset.univ.filter (fun p ↦ sgn p = 1)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun _ hp ↦ congrArg Units.val (Finset.mem_filter.mp hp).2]; simp
  have hnf : Finset.univ.filter (fun p ↦ ¬ sgn p = 1) =
      Finset.univ.filter (fun p ↦ sgn p = -1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (sgn p) with h | h <;> simp [h]
  have hneg : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ sgn p = 1), (sgn p : ℤ) =
      -((Finset.univ.filter (fun p ↦ sgn p = -1)).card : ℤ) := by
    rw [hnf, Finset.sum_congr rfl fun _ hp ↦ congrArg Units.val (Finset.mem_filter.mp hp).2]; simp
  rw [hpos, hneg] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  change (Finset.univ.filter (fun p ↦ sgn p = 1)).card =
    (Finset.univ.filter (fun p ↦ sgn p = -1)).card
  omega

/-! #### Positive `[Nontrivial]` witness and sharpness counterexample for Swan's theorem -/

/-- Positive `[Nontrivial]` witness for Swan's parity theorem: two vertices (`Fin 2`) joined by two
forward arrows `0 ⟶ 1` and two backward arrows `1 ⟶ 0`, achieving `4 = 2 * 2` with two positive-sign
and two negative-sign unicursal paths `0 ⟶* 0`. -/
@[ext] structure SwanDoubleTwoCycle : Type where
  /-- Underlying vertex label in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- Arrow family of `SwanDoubleTwoCycle`: two arrows `0 ⟶ 1` and two arrows `1 ⟶ 0`. -/
inductive SwanDoubleTwoCycleHom : SwanDoubleTwoCycle → SwanDoubleTwoCycle → Type
  | /-- First forward arrow `0 ⟶ 1`. -/ fwd₀ : SwanDoubleTwoCycleHom ⟨0⟩ ⟨1⟩
  | /-- Second forward arrow `0 ⟶ 1`. -/ fwd₁ : SwanDoubleTwoCycleHom ⟨0⟩ ⟨1⟩
  | /-- First backward arrow `1 ⟶ 0`. -/ bwd₀ : SwanDoubleTwoCycleHom ⟨1⟩ ⟨0⟩
  | /-- Second backward arrow `1 ⟶ 0`. -/ bwd₁ : SwanDoubleTwoCycleHom ⟨1⟩ ⟨0⟩
  deriving DecidableEq

/-- Canonical quiver instance on `SwanDoubleTwoCycle`. -/
instance instQuiverSwanDoubleTwoCycle : Quiver SwanDoubleTwoCycle := ⟨SwanDoubleTwoCycleHom⟩

/-- `SwanDoubleTwoCycle` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivialSwanDoubleTwoCycle : Nontrivial SwanDoubleTwoCycle :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Vertex equivalence `SwanDoubleTwoCycle ≃ Fin 2`. -/
def SwanDoubleTwoCycle.vertexEquiv : SwanDoubleTwoCycle ≃ Fin 2 :=
  ⟨SwanDoubleTwoCycle.val, SwanDoubleTwoCycle.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `SwanDoubleTwoCycle` is finite of cardinality `2`. -/
instance instFiniteSwanDoubleTwoCycle : Finite SwanDoubleTwoCycle :=
  Finite.of_equiv (Fin 2) SwanDoubleTwoCycle.vertexEquiv.symm

namespace SwanDoubleTwoCycle

/-- Arrow numbering `Quiver.Total SwanDoubleTwoCycle ≃ Fin 4`:
`0 ↦ fwd₀`, `1 ↦ bwd₀`, `2 ↦ fwd₁`, `3 ↦ bwd₁`. -/
def arrowEquiv : Quiver.Total SwanDoubleTwoCycle ≃ Fin 4 where
  toFun | ⟨_, _, .fwd₀⟩ => 0 | ⟨_, _, .bwd₀⟩ => 1 | ⟨_, _, .fwd₁⟩ => 2 | ⟨_, _, .bwd₁⟩ => 3
  invFun
    | ⟨0, _⟩ => ⟨⟨0⟩, ⟨1⟩, .fwd₀⟩ | ⟨1, _⟩ => ⟨⟨1⟩, ⟨0⟩, .bwd₀⟩
    | ⟨2, _⟩ => ⟨⟨0⟩, ⟨1⟩, .fwd₁⟩ | ⟨3, _⟩ => ⟨⟨1⟩, ⟨0⟩, .bwd₁⟩
  left_inv := by rintro ⟨_, _, f⟩; cases f <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

/-- `SwanDoubleTwoCycle` satisfies `2 * Nat.card G ≤ Nat.card (Total G)` with `4 = 2 * 2`. -/
theorem two_mul_card_le :
    2 * Nat.card SwanDoubleTwoCycle ≤ Nat.card (Quiver.Total SwanDoubleTwoCycle) := by
  rw [Nat.card_congr vertexEquiv, Nat.card_congr arrowEquiv, Nat.card_fin, Nat.card_fin]

private def mkTour (f₁ f₂ : (⟨0⟩ : SwanDoubleTwoCycle) ⟶ ⟨1⟩)
    (b₁ b₂ : (⟨1⟩ : SwanDoubleTwoCycle) ⟶ ⟨0⟩) : Path (⟨0⟩ : SwanDoubleTwoCycle) ⟨0⟩ :=
  ((f₁.toPath.cons b₁).cons f₂).cons b₂

private theorem isUnicursal_mkTour (f₁ f₂ : (⟨0⟩ : SwanDoubleTwoCycle) ⟶ ⟨1⟩)
    (b₁ b₂ : (⟨1⟩ : SwanDoubleTwoCycle) ⟶ ⟨0⟩) (hf : f₁ ≠ f₂) (hb : b₁ ≠ b₂) :
    (mkTour f₁ f₂ b₁ b₂).IsUnicursal := by
  refine ⟨?_, fun ⟨_, _, e⟩ ↦ ?_⟩
  · cases f₁ <;> cases f₂ <;> cases b₁ <;> cases b₂ <;> simp_all [mkTour, Hom.toPath]
  · cases e <;> cases f₁ <;> cases f₂ <;> cases b₁ <;> cases b₂ <;> simp_all [mkTour, Hom.toPath]

private theorem unicursalPath_eq_four_cases (p : UnicursalPath SwanDoubleTwoCycle ⟨0⟩ ⟨0⟩) :
    p.1 = mkTour .fwd₀ .fwd₁ .bwd₀ .bwd₁ ∨ p.1 = mkTour .fwd₁ .fwd₀ .bwd₁ .bwd₀ ∨
      p.1 = mkTour .fwd₀ .fwd₁ .bwd₁ .bwd₀ ∨ p.1 = mkTour .fwd₁ .fwd₀ .bwd₀ .bwd₁ := by
  rcases p with ⟨p, hp⟩
  have hlen : p.length = 4 := by
    rw [hp.length_eq_natCard, Nat.card_congr arrowEquiv, Nat.card_fin]
  cases p with
  | nil => simp at hlen
  | cons q₃ e₄ =>
    cases e₄; all_goals cases q₃ with
    | cons q₂ e₃ =>
      cases e₃; all_goals cases q₂ with
      | nil => simp only [Path.length_cons, Path.length_nil] at hlen; omega
      | cons q₁ e₂ =>
        cases e₂; all_goals cases q₁ with
        | cons q₀ e₁ =>
          cases e₁; all_goals
            have hq0 : q₀.length = 0 := by simp only [Path.length_cons] at hlen; omega
            obtain rfl := q₀.eq_nil_of_length_zero hq0
            first
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
            | (have hnd := hp.1; simp [Path.toTotalList_cons] at hnd)

/-- In `SwanDoubleTwoCycle`, there are exactly `2` unicursal paths `0 ⟶* 0` of sign `1`. -/
theorem card_unicursalPath_sign_one_eq_two :
    Nat.card { p : UnicursalPath SwanDoubleTwoCycle ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = 1 } = 2 := by
  have hu₀₀ := isUnicursal_mkTour .fwd₀ .fwd₁ .bwd₀ .bwd₁
    (by intro h; cases h) (by intro h; cases h)
  have hu₁₁ := isUnicursal_mkTour .fwd₁ .fwd₀ .bwd₁ .bwd₀
    (by intro h; cases h) (by intro h; cases h)
  have hs₀₀ : Path.unicursalSign arrowEquiv _ hu₀₀ = 1 := by
    have hp : Path.unicursalPerm arrowEquiv _ hu₀₀ = 1 := by
      ext k; fin_cases k <;> simp [mkTour, Hom.toPath, arrowEquiv]
    rw [Path.unicursalSign_def, hp, map_one]
  have hs₁₁ : Path.unicursalSign arrowEquiv _ hu₁₁ = 1 := by
    have hp : Path.unicursalPerm arrowEquiv _ hu₁₁ =
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
      ext k; fin_cases k <;> simp [mkTour, Hom.toPath, arrowEquiv, Equiv.swap_apply_def]
    rw [Path.unicursalSign_def, hp, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]; rfl
  let p₁ : { p : UnicursalPath SwanDoubleTwoCycle ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = 1 } := ⟨⟨_, hu₀₀⟩, hs₀₀⟩
  let p₂ : { p : UnicursalPath SwanDoubleTwoCycle ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = 1 } := ⟨⟨_, hu₁₁⟩, hs₁₁⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have hl := congrArg (fun x ↦ x.1.1.toTotalList) h; simp [p₁, p₂, mkTour, Hom.toPath] at hl
  let e : Bool ≃ { p : UnicursalPath SwanDoubleTwoCycle ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = 1 } :=
    Equiv.ofBijective (fun b ↦ if b then p₁ else p₂) ⟨by
      intro b₁ b₂ hb; cases b₁ <;> cases b₂ <;> simp_all [hne.symm], by
      rintro ⟨⟨q, hq⟩, hs⟩
      rcases unicursalPath_eq_four_cases ⟨q, hq⟩ with rfl | rfl | rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
      · have hp : Path.unicursalPerm arrowEquiv _ hq = Equiv.swap (1 : Fin 4) 3 := by
          ext k; fin_cases k <;> simp [mkTour, Hom.toPath, arrowEquiv, Equiv.swap_apply_def]
        rw [Path.unicursalSign_def, hp, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)] at hs
        exact absurd hs (by decide)
      · have hp : Path.unicursalPerm arrowEquiv _ hq = Equiv.swap (0 : Fin 4) 2 := by
          ext k; fin_cases k <;> simp [mkTour, Hom.toPath, arrowEquiv, Equiv.swap_apply_def]
        rw [Path.unicursalSign_def, hp, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2)] at hs
        exact absurd hs (by decide)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- In `SwanDoubleTwoCycle`, there are exactly `2` unicursal paths `0 ⟶* 0` of sign `-1`. -/
theorem card_unicursalPath_sign_neg_one_eq_two :
    Nat.card { p : UnicursalPath SwanDoubleTwoCycle ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = -1 } = 2 := by
  rw [← card_unicursalPath_sign_eq arrowEquiv two_mul_card_le ⟨0⟩ ⟨0⟩,
    card_unicursalPath_sign_one_eq_two]

end SwanDoubleTwoCycle

/-- Sharpness counterexample for Swan's parity theorem: two vertices (`Fin 2`) with two arrows
`0 ⟶ 1` and `1 ⟶ 0`, giving `2 < 4 = 2 * 2` arrows and a unique unicursal path `0 ⟶* 0`. -/
@[ext] structure SwanTwoCycleCounterexample : Type where
  /-- Underlying vertex label in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- Arrow family of `SwanTwoCycleCounterexample`: one arrow `0 ⟶ 1` and one arrow `1 ⟶ 0`. -/
inductive SwanTwoCycleHom : SwanTwoCycleCounterexample → SwanTwoCycleCounterexample → Type
  | /-- Forward arrow `0 ⟶ 1`. -/ fwd : SwanTwoCycleHom ⟨0⟩ ⟨1⟩
  | /-- Backward arrow `1 ⟶ 0`. -/ bwd : SwanTwoCycleHom ⟨1⟩ ⟨0⟩
  deriving DecidableEq

/-- Canonical quiver instance on `SwanTwoCycleCounterexample`. -/
instance instQuiverSwanTwoCycleCounterexample : Quiver SwanTwoCycleCounterexample :=
  ⟨SwanTwoCycleHom⟩

/-- `SwanTwoCycleCounterexample` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivialSwanTwoCycleCounterexample : Nontrivial SwanTwoCycleCounterexample :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Vertex equivalence `SwanTwoCycleCounterexample ≃ Fin 2`. -/
def SwanTwoCycleCounterexample.vertexEquiv : SwanTwoCycleCounterexample ≃ Fin 2 :=
  ⟨SwanTwoCycleCounterexample.val, SwanTwoCycleCounterexample.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `SwanTwoCycleCounterexample` is finite of cardinality `2`. -/
instance instFiniteSwanTwoCycleCounterexample : Finite SwanTwoCycleCounterexample :=
  Finite.of_equiv (Fin 2) SwanTwoCycleCounterexample.vertexEquiv.symm

namespace SwanTwoCycleCounterexample

/-- Arrow numbering `Quiver.Total SwanTwoCycleCounterexample ≃ Fin 2`: `0 ↦ fwd`, `1 ↦ bwd`. -/
def arrowEquiv : Quiver.Total SwanTwoCycleCounterexample ≃ Fin 2 where
  toFun | ⟨_, _, .fwd⟩ => 0 | ⟨_, _, .bwd⟩ => 1
  invFun | ⟨0, _⟩ => ⟨⟨0⟩, ⟨1⟩, .fwd⟩ | ⟨1, _⟩ => ⟨⟨1⟩, ⟨0⟩, .bwd⟩
  left_inv := by rintro ⟨_, _, f⟩; cases f <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

/-- `SwanTwoCycleCounterexample` strictly violates Swan's threshold (`2 < 4`). -/
theorem card_total_lt_two_mul :
    Nat.card (Quiver.Total SwanTwoCycleCounterexample) <
      2 * Nat.card SwanTwoCycleCounterexample := by
  rw [Nat.card_congr vertexEquiv, Nat.card_congr arrowEquiv, Nat.card_fin]; omega

/-- The unique unicursal path `0 ⟶* 0` in `SwanTwoCycleCounterexample`. -/
def uniqueTour : Path (⟨0⟩ : SwanTwoCycleCounterexample) ⟨0⟩ :=
  (Quiver.Hom.toPath (V := SwanTwoCycleCounterexample) SwanTwoCycleHom.fwd).cons SwanTwoCycleHom.bwd

/-- `uniqueTour` is unicursal. -/
theorem isUnicursal_uniqueTour : uniqueTour.IsUnicursal := by
  refine ⟨by simp [uniqueTour, Hom.toPath], fun ⟨_, _, f⟩ ↦ ?_⟩
  cases f <;> simp [uniqueTour, Hom.toPath]

/-- Every unicursal path `0 ⟶* 0` in `SwanTwoCycleCounterexample` equals `uniqueTour`. -/
theorem eq_uniqueTour (p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩) :
    p.1 = uniqueTour := by
  rcases p with ⟨p, hp⟩
  have hlen : p.length = 2 := by
    rw [hp.length_eq_natCard, Nat.card_congr arrowEquiv, Nat.card_fin]
  cases p with
  | nil => simp at hlen
  | cons q₁ e₂ =>
    cases e₂; cases q₁ with
    | cons q₀ e₁ =>
      cases e₁
      have hq0 : q₀.length = 0 := by simp only [Path.length_cons] at hlen; omega
      obtain rfl := q₀.eq_nil_of_length_zero hq0; rfl

/-- In `SwanTwoCycleCounterexample`, there is `1` unicursal path `0 ⟶* 0` of sign `1` and `0` of
sign `-1`, witnessing sharpness of `2 * Nat.card G ≤ Nat.card (Quiver.Total G)`. -/
theorem card_unicursalPath_sign_ne :
    Nat.card { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = 1 } ≠
    Nat.card { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = -1 } := by
  have hs : Path.unicursalSign arrowEquiv uniqueTour isUnicursal_uniqueTour = 1 := by
    have hp : Path.unicursalPerm arrowEquiv uniqueTour isUnicursal_uniqueTour = 1 := by
      ext k; fin_cases k <;> simp [uniqueTour, Hom.toPath, arrowEquiv]
    rw [Path.unicursalSign_def, hp, map_one]
  have hpos : Nat.card { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = 1 } = 1 := by
    have : Unique { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
        Path.unicursalSign arrowEquiv p.1 p.2 = 1 } :=
      ⟨⟨⟨⟨uniqueTour, isUnicursal_uniqueTour⟩, hs⟩⟩, fun ⟨p, _⟩ ↦
        Subtype.ext (Subtype.ext (eq_uniqueTour p))⟩
    exact Nat.card_unique
  have hneg : Nat.card { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
      Path.unicursalSign arrowEquiv p.1 p.2 = -1 } = 0 := by
    have : IsEmpty { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
        Path.unicursalSign arrowEquiv p.1 p.2 = -1 } :=
      ⟨fun ⟨⟨q, hqu⟩, hp⟩ ↦ by
        obtain rfl : q = uniqueTour := eq_uniqueTour ⟨q, hqu⟩
        rw [hs] at hp; exact absurd hp (by decide)⟩
    have : Fintype { p : UnicursalPath SwanTwoCycleCounterexample ⟨0⟩ ⟨0⟩ //
        Path.unicursalSign arrowEquiv p.1 p.2 = -1 } := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  rw [hpos, hneg]; decide

end SwanTwoCycleCounterexample

end SwanParityTheorem

/-! ### 4. Disconnecting arrows and component splitting -/

section DisconnectingArrows

open TauCeti.Quiver TauCeti.Quiver.TotalPath

variable {V : Type u} [Quiver.{v} V]

private theorem exists_split_of_mem_toTotalList {i j : V} {p : Path i j} {α : Quiver.Total V}
    (hα : α ∈ p.toTotalList) :
    ∃ (γ₁ : Path i α.left) (γ₂ : Path α.right j), p = γ₁.comp (α.hom.toPath.comp γ₂) := by
  induction p with
  | nil => simp at hα
  | @cons _ _ q e ih =>
    simp only [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hα
    rcases hα with hq | rfl
    · obtain ⟨γ₁, γ₂, rfl⟩ := ih hq; exact ⟨γ₁, γ₂.cons e, by simp⟩
    · exact ⟨q, Path.nil, by simp [Hom.toPath]⟩

private theorem split_toTotalList {i j : V} {p : Path i j} {α : Quiver.Total V}
    {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hsplit : p = γ₁.comp (α.hom.toPath.comp γ₂)) :
    p.toTotalList = γ₁.toTotalList ++ α :: γ₂.toTotalList := by
  rw [hsplit, Path.toTotalList_comp, Path.toTotalList_comp, Path.toTotalList_toPath,
    List.singleton_append]

/-- Every unicursal path `p : Path i j` splits at any bundled arrow `α : Quiver.Total V` as
`p = γ₁.comp (α.hom.toPath.comp γ₂)`, where `γ₁ : Path i α.left` and `γ₂ : Path α.right j` both
avoid `α` and partition `Quiver.Total V \ {α}` into two disjoint sets of arrows. -/
theorem Path.IsUnicursal.split_at_arrow {i j : V} {p : Path i j} (hp : p.IsUnicursal)
    (α : Quiver.Total V) :
    ∃ (γ₁ : Path i α.left) (γ₂ : Path α.right j),
      p = γ₁.comp (α.hom.toPath.comp γ₂) ∧ α ∉ γ₁.toTotalList ∧ α ∉ γ₂.toTotalList ∧
      (∀ β : Quiver.Total V, β ≠ α → (β ∈ γ₁.toTotalList ↔ β ∉ γ₂.toTotalList)) := by
  obtain ⟨γ₁, γ₂, hp_eq⟩ := exists_split_of_mem_toTotalList (hp.2 α)
  have hlist := split_toTotalList hp_eq
  have hnd : (γ₁.toTotalList ++ α :: γ₂.toTotalList).Nodup := hlist ▸ hp.1
  rw [List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨-, ⟨hα₂, -⟩, hdisj⟩ := hnd
  have hα₁ : α ∉ γ₁.toTotalList := fun h ↦ hdisj α h α List.mem_cons_self rfl
  refine ⟨γ₁, γ₂, hp_eq, hα₁, hα₂, fun β hβα ↦ ⟨fun hβ₁ hβ₂ ↦
    hdisj β hβ₁ β (List.mem_cons_of_mem α hβ₂) rfl, fun hβ₂ ↦ ?_⟩⟩
  have hmem := hp.2 β; rw [hlist, List.mem_append, List.mem_cons] at hmem
  rcases hmem with h | rfl | h
  · exact h
  · exact (hβα rfl).elim
  · exact (hβ₂ h).elim

/-- If `α` lies on no positive-length oriented cycle in `V`, then no vertex occurs in the support of
both factors of a splitting `γ₁ : Path i α.left`, `γ₂ : Path α.right j`. -/
theorem Path.IsUnicursal.disjoint_vertices_of_split {i j : V} {α : Quiver.Total V}
    {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList) :
    ∀ v : V, v ∈ γ₁.vertices → v ∉ γ₂.vertices := by
  intro v hv₁ hv₂
  obtain ⟨_, r₁, -⟩ := γ₁.exists_eq_comp_of_mem_vertices hv₁
  obtain ⟨r₂, _, -⟩ := γ₂.exists_eq_comp_of_mem_vertices hv₂
  refine hnoCycle ⟨v, r₁.comp (α.hom.toPath.comp r₂), ?_, ?_⟩
  · simp only [Path.length_comp, Hom.toPath, Path.length_cons, Path.length_nil]; omega
  · simp [Path.toTotalList_comp, Path.toTotalList_toPath]

private theorem reachable_avoidArrow_of_path {α : Quiver.Total V} {u v : V} (q : Path u v)
    (hq : α ∉ q.toTotalList) : (underlyingGraph (avoidArrowSubquiver α)).Reachable u v := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl u
  | @cons b c _ e ih =>
    simp only [Path.toTotalList_cons, List.mem_append, List.mem_singleton, not_or] at hq
    have hih := ih hq.1
    by_cases hbc : b = c
    · exact hbc ▸ hih
    · have he : e ∈ avoidArrowSubquiver α b c := mem_avoidArrowSubquiver_iff.mpr (Ne.symm hq.2)
      exact hih.trans (SimpleGraph.Adj.reachable
        (underlyingGraph_adj_of_hom (V := avoidArrowSubquiver α) ⟨e, he⟩ hbc))

private theorem walk_preserves_mem_vertices {i j : V} {p : Path i j} (hp : p.IsUnicursal)
    {α : Quiver.Total V} {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hsplit : p = γ₁.comp (α.hom.toPath.comp γ₂))
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList)
    {a b : avoidArrowSubquiver α} (w : (underlyingGraph (avoidArrowSubquiver α)).Walk a b) :
    ((a : V) ∈ γ₁.vertices → (b : V) ∈ γ₁.vertices) ∧
      ((a : V) ∈ γ₂.vertices → (b : V) ∈ γ₂.vertices) := by
  have hdisj := Path.IsUnicursal.disjoint_vertices_of_split (γ₁ := γ₁) (γ₂ := γ₂) hnoCycle
  have hlist := split_toTotalList hsplit
  have hstep : ∀ {x y : avoidArrowSubquiver α} (f : x ⟶ y),
      ((x : V) ∈ γ₁.vertices → (y : V) ∈ γ₁.vertices) ∧
      ((y : V) ∈ γ₁.vertices → (x : V) ∈ γ₁.vertices) ∧
      ((x : V) ∈ γ₂.vertices → (y : V) ∈ γ₂.vertices) ∧
      ((y : V) ∈ γ₂.vertices → (x : V) ∈ γ₂.vertices) := by
    intro x y f
    have hne : (⟨x, y, f.1⟩ : Quiver.Total V) ≠ α := mem_avoidArrowSubquiver_iff.mp f.2
    have hmem := hp.2 ⟨x, y, f.1⟩
    rw [hlist, List.mem_append, List.mem_cons] at hmem
    rcases hmem with h1 | heq | h2
    · have hx1 := left_mem_vertices_of_mem_toTotalList h1
      have hy1 := right_mem_vertices_of_mem_toTotalList h1
      exact ⟨fun _ ↦ hy1, fun _ ↦ hx1, fun hx2 ↦ (hdisj x hx1 hx2).elim,
        fun hy2 ↦ (hdisj y hy1 hy2).elim⟩
    · exact (hne heq).elim
    · have hx2 := left_mem_vertices_of_mem_toTotalList h2
      have hy2 := right_mem_vertices_of_mem_toTotalList h2
      exact ⟨fun hx1 ↦ (hdisj x hx1 hx2).elim, fun hy1 ↦ (hdisj y hy1 hy2).elim,
        fun _ ↦ hy2, fun _ ↦ hx2⟩
  induction w with
  | nil => exact ⟨id, id⟩
  | @cons _ _ _ hadj _ ih =>
    rcases (underlyingGraph_adj.mp hadj).2 with hf | hf
    · obtain ⟨f⟩ := hf; exact ⟨fun hx ↦ ih.1 ((hstep f).1 hx), fun hx ↦ ih.2 ((hstep f).2.2.1 hx)⟩
    · obtain ⟨f⟩ := hf; exact ⟨fun hx ↦ ih.1 ((hstep f).2.1 hx), fun hx ↦ ih.2 ((hstep f).2.2.2 hx)⟩

/-- When `α` lies on no oriented cycle, the vertex support of the prefix factor `γ₁` of a unicursal
path splitting at `α` is the weak connected component of `α.left` in `avoidArrowSubquiver α`. -/
theorem Path.IsUnicursal.mem_vertices_left_iff_reachable {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) {α : Quiver.Total V} {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hsplit : p = γ₁.comp (α.hom.toPath.comp γ₂))
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList) (v : V) :
    v ∈ γ₁.vertices ↔ (underlyingGraph (avoidArrowSubquiver α)).Reachable α.left v := by
  refine ⟨fun hv ↦ ?_, fun ⟨w⟩ ↦ (walk_preserves_mem_vertices hp hsplit hnoCycle w).1
    γ₁.end_mem_vertices⟩
  obtain ⟨_, r₁, hr₁⟩ := γ₁.exists_eq_comp_of_mem_vertices hv
  have hα₁ : α ∉ γ₁.toTotalList := by
    have hnd : (γ₁.toTotalList ++ α :: γ₂.toTotalList).Nodup := split_toTotalList hsplit ▸ hp.1
    rw [List.nodup_append] at hnd; exact fun h ↦ hnd.2.2 α h α List.mem_cons_self rfl
  exact (reachable_avoidArrow_of_path r₁ fun h ↦
    hα₁ (by rw [hr₁, Path.toTotalList_comp, List.mem_append]; exact Or.inr h)).symm

/-- When `α` lies on no oriented cycle, the vertex support of the suffix factor `γ₂` of a unicursal
path splitting at `α` is the weak connected component of `α.right` in `avoidArrowSubquiver α`. -/
theorem Path.IsUnicursal.mem_vertices_right_iff_reachable {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) {α : Quiver.Total V} {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hsplit : p = γ₁.comp (α.hom.toPath.comp γ₂))
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList) (v : V) :
    v ∈ γ₂.vertices ↔ (underlyingGraph (avoidArrowSubquiver α)).Reachable α.right v := by
  refine ⟨fun hv ↦ ?_, fun ⟨w⟩ ↦ (walk_preserves_mem_vertices hp hsplit hnoCycle w).2
    γ₂.start_mem_vertices⟩
  obtain ⟨r₂, _, hr₂⟩ := γ₂.exists_eq_comp_of_mem_vertices hv
  have hα₂ : α ∉ γ₂.toTotalList := by
    have hnd : (γ₁.toTotalList ++ α :: γ₂.toTotalList).Nodup := split_toTotalList hsplit ▸ hp.1
    rw [List.nodup_append, List.nodup_cons] at hnd; exact hnd.2.1.1
  exact reachable_avoidArrow_of_path r₂ fun h ↦
    hα₂ (by rw [hr₂, Path.toTotalList_comp, List.mem_append]; exact Or.inl h)

/-- **Disconnecting arrows (non-reachability)**: if `p : Path i j` is unicursal and `α` lies on no
positive-length oriented cycle, then `α.left` and `α.right` are not reachable in
`avoidArrowSubquiver α`. -/
theorem Path.IsUnicursal.not_reachable_avoidArrowSubquiver {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) {α : Quiver.Total V}
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList) :
    ¬ (underlyingGraph (avoidArrowSubquiver α)).Reachable α.left α.right := by
  obtain ⟨_, γ₂, hsplit, -, -, -⟩ := hp.split_at_arrow α
  intro hreach
  exact Path.IsUnicursal.disjoint_vertices_of_split hnoCycle α.right
    ((hp.mem_vertices_left_iff_reachable hsplit hnoCycle α.right).mpr hreach)
    γ₂.start_mem_vertices

/-- **Disconnecting arrows (`Lemma:DisconnectingArrows`)**: if `p : Path i j` is unicursal and `α`
lies on no positive-length oriented cycle, then the underlying simple graph of
`avoidArrowSubquiver α` is not preconnected. -/
theorem Path.IsUnicursal.not_preconnected_avoidArrowSubquiver {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) {α : Quiver.Total V}
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList) :
    ¬ (underlyingGraph (avoidArrowSubquiver α)).Preconnected :=
  fun hpre ↦ hp.not_reachable_avoidArrowSubquiver hnoCycle (hpre α.left α.right)

/-- When `α` lies on no oriented cycle, the arrows of the prefix factor `γ₁` of a unicursal path
splitting at `α` are precisely those arrows with both endpoints in the weak connected component of
`α.left` in `avoidArrowSubquiver α`. -/
theorem Path.IsUnicursal.mem_toTotalList_left_iff_reachable {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) {α : Quiver.Total V} {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hsplit : p = γ₁.comp (α.hom.toPath.comp γ₂))
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList)
    (β : Quiver.Total V) :
    β ∈ γ₁.toTotalList ↔ (underlyingGraph (avoidArrowSubquiver α)).Reachable α.left β.left ∧
      (underlyingGraph (avoidArrowSubquiver α)).Reachable α.left β.right := by
  refine ⟨fun hβ ↦ ⟨(hp.mem_vertices_left_iff_reachable hsplit hnoCycle β.left).mp
      (left_mem_vertices_of_mem_toTotalList hβ),
    (hp.mem_vertices_left_iff_reachable hsplit hnoCycle β.right).mp
      (right_mem_vertices_of_mem_toTotalList hβ)⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  have hβα : β ≠ α := by rintro rfl; exact hp.not_reachable_avoidArrowSubquiver hnoCycle hR
  have hmem := hp.2 β; rw [split_toTotalList hsplit, List.mem_append, List.mem_cons] at hmem
  rcases hmem with h1 | rfl | h2
  · exact h1
  · exact (hβα rfl).elim
  · exact (Path.IsUnicursal.disjoint_vertices_of_split hnoCycle β.left
      ((hp.mem_vertices_left_iff_reachable hsplit hnoCycle β.left).mpr hL)
      (left_mem_vertices_of_mem_toTotalList h2)).elim

/-- When `α` lies on no oriented cycle, the arrows of the suffix factor `γ₂` of a unicursal path
splitting at `α` are precisely those arrows with both endpoints in the weak connected component of
`α.right` in `avoidArrowSubquiver α`. -/
theorem Path.IsUnicursal.mem_toTotalList_right_iff_reachable {i j : V} {p : Path i j}
    (hp : p.IsUnicursal) {α : Quiver.Total V} {γ₁ : Path i α.left} {γ₂ : Path α.right j}
    (hsplit : p = γ₁.comp (α.hom.toPath.comp γ₂))
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList)
    (β : Quiver.Total V) :
    β ∈ γ₂.toTotalList ↔ (underlyingGraph (avoidArrowSubquiver α)).Reachable α.right β.left ∧
      (underlyingGraph (avoidArrowSubquiver α)).Reachable α.right β.right := by
  refine ⟨fun hβ ↦ ⟨(hp.mem_vertices_right_iff_reachable hsplit hnoCycle β.left).mp
      (left_mem_vertices_of_mem_toTotalList hβ),
    (hp.mem_vertices_right_iff_reachable hsplit hnoCycle β.right).mp
      (right_mem_vertices_of_mem_toTotalList hβ)⟩, fun ⟨hL, _⟩ ↦ ?_⟩
  have hβα : β ≠ α := by rintro rfl; exact hp.not_reachable_avoidArrowSubquiver hnoCycle hL.symm
  have hmem := hp.2 β; rw [split_toTotalList hsplit, List.mem_append, List.mem_cons] at hmem
  rcases hmem with h1 | rfl | h2
  · exact (Path.IsUnicursal.disjoint_vertices_of_split hnoCycle β.left
      (left_mem_vertices_of_mem_toTotalList h1)
      ((hp.mem_vertices_right_iff_reachable hsplit hnoCycle β.left).mpr hL)).elim
  · exact (hβα rfl).elim
  · exact h2

/-- **Independence of component arrow sets**: if `α` lies on no positive-length oriented cycle, the
set of arrows appearing before `α` (and symmetrically after `α`) in a unicursal path is independent
of the choice of unicursal path. -/
theorem Path.IsUnicursal.mem_toTotalList_left_iff_of_isUnicursal
    {i₁ j₁ i₂ j₂ : V} {p₁ : Path i₁ j₁} {p₂ : Path i₂ j₂}
    (hp₁ : p₁.IsUnicursal) (hp₂ : p₂.IsUnicursal) {α : Quiver.Total V}
    {γ₁ : Path i₁ α.left} {γ₂ : Path α.right j₁}
    {δ₁ : Path i₂ α.left} {δ₂ : Path α.right j₂}
    (hsplit₁ : p₁ = γ₁.comp (α.hom.toPath.comp γ₂))
    (hsplit₂ : p₂ = δ₁.comp (α.hom.toPath.comp δ₂))
    (hnoCycle : ¬ ∃ (v : V) (c : Path v v), 0 < c.length ∧ α ∈ c.toTotalList)
    (β : Quiver.Total V) :
    β ∈ γ₁.toTotalList ↔ β ∈ δ₁.toTotalList := by
  rw [hp₁.mem_toTotalList_left_iff_reachable hsplit₁ hnoCycle,
    hp₂.mem_toTotalList_left_iff_reachable hsplit₂ hnoCycle]

end DisconnectingArrows

end Quiver
