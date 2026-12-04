/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure.Basic

/-!
# Incidence Trees: Short Cycles, Edge-Deletion Splitting, and Tree Gluing

This module develops short-cycle exclusion (incidence girth), unique trails and edge-deletion
branch decomposition of tree structures, disjoint-union edge gluing of trees, and positive and
negative witnesses over arbitrary first-order languages `L : FirstOrder.Language.{u, v}`:

1. **Short cycles and incidence girth (`HasNoShortCycles`)**: `HasNoShortCycles L A g` states
   that every cycle in `incidenceGraph L A` has length strictly greater than `2 * g`. We prove
   monotonicity, tuple injectivity for `1 ≤ g`, isomorphism invariance, characterization of
   `IsTreeStructure` via connectedness and `∀ g, HasNoShortCycles L A g`, evenness of closed
   walks, and the alternating-chain bridge equivalence for `1 ≤ g`.
2. **Unique trails and edge-deletion splitting**: unique trails/paths in `incidenceGraph L T` and
   edge-deletion branch substructures `branchSubstructure L T R hx i` around a true tuple `R x`,
   proving disjointness, covering (`iSup = ⊤`), tree permanence, localization of other true
   tuples, and strict edge-count descent (`Nat.card`) for `2 ≤ k`.
3. **Disjoint-union tree gluing (`edgeGlue`)**: `edgeGlueStructure` / `edgeGlue` joining trees
   `A i` along a new `k`-ary tuple `(r 0, ..., r (k - 1))` in `R`, inclusions, universal
   homomorphisms, unary isomorphism when `R ![r 0]` already holds, and preservation of
   `IsTreeStructure`.
4. **Positive and negative witnesses**: explicit `(2 * n)`-cycles in `directedCycle n` (`2 ≤ n`),
   acyclicity and `IsTreeStructure` for `directedPath n`, strict splitting of `directedPath 2`,
   and both unary subcases of `edgeGlue`.
-/

public section

universe u v w w₁ w₂

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure CategoryTheory
open scoped Graph

private abbrev RelTuple (L : Language.{u, v}) (A : Type w) [L.Structure A] :=
  Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }

private abbrev RelEdge (L : Language.{u, v}) (A : Type w) [L.Structure A] :=
  Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n

private def RelEdge.tuple {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (e : RelEdge L A) : RelTuple L A :=
  ⟨e.1, e.2.1, e.2.2.1⟩

/-! ### 1. Short Cycles and Incidence Girth -/

section ShortCycles

variable (L : Language.{u, v})

/-- An `L`-structure `A` has no short cycles up to girth `g` if every cycle in its incidence
multigraph `incidenceGraph L A` has length strictly greater than `2 * g`. -/
def HasNoShortCycles (A : Type w) [L.Structure A] (g : ℕ) : Prop :=
  ∀ v (p : (incidenceGraph L A).Walk v v), p.IsCycle → 2 * g < p.length

/-- Definitional equality for `PaperLib.FirstOrder.Language.HasNoShortCycles`. -/
theorem hasNoShortCycles_def (A : Type w) [L.Structure A] (g : ℕ) :
    HasNoShortCycles L A g =
      (∀ v (p : (incidenceGraph L A).Walk v v), p.IsCycle → 2 * g < p.length) := by
  rw [HasNoShortCycles]

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.HasNoShortCycles`. -/
@[grind =]
theorem hasNoShortCycles_iff (A : Type w) [L.Structure A] (g : ℕ) :
    HasNoShortCycles L A g ↔
      ∀ v (p : (incidenceGraph L A).Walk v v), p.IsCycle → 2 * g < p.length := by
  rw [HasNoShortCycles]

variable {L}

/-- Every `L`-structure trivially satisfies `HasNoShortCycles L A 0`, since every cycle has
positive length. -/
theorem hasNoShortCycles_zero (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    HasNoShortCycles L A 0 := by
  intro v p hp
  simp only [Nat.mul_zero]
  exact Nat.pos_of_ne_zero fun h ↦ hp.not_nil (Graph.Walk.length_eq_zero_iff.mp h)

/-- Lowering the girth parameter preserves `HasNoShortCycles`. -/
theorem HasNoShortCycles.anti {A : Type w} [L.Structure A] {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂)
    (h : HasNoShortCycles L A g₂) : HasNoShortCycles L A g₁ :=
  fun v p hp ↦ lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (h v p hp)

/-- Construct an explicit length-`2` cycle in `incidenceGraph L A` from a repeated coordinate
`x i = x j` (`i ≠ j`) in a true tuple `RelMap R x`. -/
theorem exists_isCycle_length_two_of_not_injective {A : Type w} [L.Structure A]
    {n : ℕ} (R : L.Relations n) {x : Fin n → A} (hx : RelMap R x)
    {i j : Fin n} (hij : i ≠ j) (hxy : x i = x j) :
    ∃ p : (incidenceGraph L A).Walk (Sum.inl (x i)) (Sum.inl (x i)),
      p.IsCycle ∧ p.length = 2 := by
  let e₁ : RelEdge L A := ⟨n, R, ⟨x, hx⟩, i⟩
  let e₂ : RelEdge L A := ⟨n, R, ⟨x, hx⟩, j⟩
  have he₁ := incidenceGraph_isLink_mk R x hx i
  have he₂ : (incidenceGraph L A).IsLink e₂ (Sum.inr ⟨n, R, ⟨x, hx⟩⟩) (Sum.inl (x i)) := by
    rw [hxy]; exact (incidenceGraph_isLink_mk R x hx j).symm
  let p : (incidenceGraph L A).Walk (Sum.inl (x i)) (Sum.inl (x i)) :=
    Graph.Walk.cons e₁ he₁ (Graph.Walk.cons e₂ he₂ .nil)
  refine ⟨p, (Graph.Walk.cons_isCycle_iff _ _ _).mpr ⟨?_, ?_⟩, by simp [p]⟩
  · simp [Graph.Walk.isPath_cons]
  · simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_singleton]
    intro heq
    exact hij (by simpa [e₁, e₂] using heq)

/-- If `HasNoShortCycles L A g` holds with `1 ≤ g`, then every true relation tuple has pairwise
distinct coordinates. -/
theorem HasNoShortCycles.injective_of_relMap {A : Type w} [L.Structure A] {g : ℕ}
    (hg : 1 ≤ g) (h : HasNoShortCycles L A g) {n : ℕ} (R : L.Relations n) {x : Fin n → A}
    (hx : RelMap R x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  obtain ⟨p, hp, hlen⟩ := exists_isCycle_length_two_of_not_injective R hx hne hij
  have hlt := h (Sum.inl (x i)) p hp
  omega

/-- Having no short cycles up to `g` is invariant under first-order isomorphism. -/
theorem Equiv.hasNoShortCycles_iff {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (g : ℕ) : HasNoShortCycles L A g ↔ HasNoShortCycles L B g := by
  refine ⟨fun h v p hp ↦ ?_, fun h v p hp ↦ ?_⟩
  · let iso := Equiv.incidenceGraphIso e.symm
    let v' : V(incidenceGraph L B) := ⟨v, Set.mem_univ _⟩
    simpa [iso.length_mapWalk] using h (iso.vertexEquiv v').1
      (iso.mapWalk (x := v') (y := v') p) ((iso.isCycle_mapWalk (x := v') p).mpr hp)
  · let iso := Equiv.incidenceGraphIso e
    let v' : V(incidenceGraph L A) := ⟨v, Set.mem_univ _⟩
    simpa [iso.length_mapWalk] using h (iso.vertexEquiv v').1
      (iso.mapWalk (x := v') (y := v') p) ((iso.isCycle_mapWalk (x := v') p).mpr hp)

/-- Every tree structure has no short cycles of any girth `g`. -/
theorem IsTreeStructure.hasNoShortCycles {A : Type w} [L.Structure A]
    (h : IsTreeStructure L A) (g : ℕ) : HasNoShortCycles L A g :=
  fun _ p hp ↦ (Graph.isForest_def.mp h.isTree.isForest p hp).elim

/-- On a nonempty structure `A`, `IsTreeStructure L A` holds iff `incidenceGraph L A` is connected
and `A` has no short cycles of any girth `g : ℕ`. -/
theorem isTreeStructure_iff_connected_and_forall_hasNoShortCycles {A : Type w} [L.Structure A]
    (hne : Nonempty A) :
    IsTreeStructure L A ↔ (incidenceGraph L A).Connected ∧ ∀ g : ℕ, HasNoShortCycles L A g := by
  refine ⟨fun h ↦ ⟨h.isTree.connected, h.hasNoShortCycles⟩, fun ⟨hconn, hg⟩ ↦ ?_⟩
  refine (isTreeStructure_iff L A).mpr
    ⟨hne, (Graph.isTree_def _).mpr ⟨hconn, Graph.isForest_def.mpr fun v p hp ↦ ?_⟩⟩
  have hlt := hg p.length v p hp
  omega

/-- Every closed walk in `incidenceGraph L A` has even length, since `incidenceGraph L A` is
bipartite. -/
theorem incidenceGraph_walk_even_of_closed {A : Type w} [L.Structure A]
    {v : A ⊕ Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }}
    (p : (incidenceGraph L A).Walk v v) : Even p.length :=
  (incidenceGraph_isBipartiteWith A).even_length_closed_walk p

private theorem tuple_ext {A : Type w} [L.Structure A]
    {n₁ n₂ : ℕ} {R₁ : L.Relations n₁} {R₂ : L.Relations n₂}
    {x₁ : Fin n₁ → A} {x₂ : Fin n₂ → A} {hx₁ : RelMap R₁ x₁} {hx₂ : RelMap R₂ x₂}
    (h : (⟨n₁, R₁, ⟨x₁, hx₁⟩⟩ : RelTuple L A) = ⟨n₂, R₂, ⟨x₂, hx₂⟩⟩) :
    ∃ hn : n₁ = n₂, hn ▸ R₁ = R₂ ∧ ∀ i : Fin n₁, x₁ i = x₂ (Fin.cast hn i) := by
  simp only [Sigma.mk.injEq] at h; rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Sigma.mk.injEq] at h; rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Subtype.mk.injEq] at h
  exact ⟨rfl, rfl, fun i ↦ congrFun h i⟩

private theorem tuple_val_inj {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    {f : A → B} (hf : Function.Injective f)
    (hpres : ∀ {n} {S : L.Relations n} {z : Fin n → A}, RelMap S z → RelMap S (f ∘ z))
    {t₁ t₂ : RelTuple L A}
    (h : (⟨t₁.1, t₁.2.1, ⟨f ∘ t₁.2.2.1, hpres t₁.2.2.2⟩⟩ : RelTuple L B) =
      ⟨t₂.1, t₂.2.1, ⟨f ∘ t₂.2.2.1, hpres t₂.2.2.2⟩⟩) : t₁ = t₂ := by
  rcases t₁ with ⟨n₁, S₁, ⟨z₁, hz₁⟩⟩; rcases t₂ with ⟨n₂, S₂, ⟨z₂, hz₂⟩⟩; dsimp only at h
  obtain ⟨rfl, rfl, hzz⟩ := tuple_ext h
  have hz : z₁ = z₂ := funext fun m ↦ hf (hzz m); subst hz; rfl

private theorem edge_ext {A : Type w} [L.Structure A] {e₁ e₂ : RelEdge L A}
    (ht : e₁.tuple = e₂.tuple) (hi : Fin.cast (congrArg Sigma.fst ht) e₁.2.2.2 = e₂.2.2.2) :
    e₁ = e₂ := by
  rcases e₁ with ⟨n₁, R₁, ⟨x₁, hx₁⟩, i₁⟩; rcases e₂ with ⟨n₂, R₂, ⟨x₂, hx₂⟩, i₂⟩
  dsimp only [RelEdge.tuple] at ht hi
  obtain ⟨rfl, rfl, hxy⟩ := tuple_ext ht
  have hx : x₁ = x₂ := funext hxy; subst hx
  have hi' : i₁ = i₂ := hi; subst hi'; rfl

private theorem tuple_ne_edge_ne {A : Type w} [L.Structure A]
    {t₁ t₂ : RelTuple L A} (i₁ : Fin t₁.1) (i₂ : Fin t₂.1) (h : t₁ ≠ t₂) :
    (⟨t₁.1, t₁.2.1, t₁.2.2, i₁⟩ : RelEdge L A) ≠ ⟨t₂.1, t₂.2.1, t₂.2.2, i₂⟩ :=
  fun heq ↦ h (congrArg RelEdge.tuple heq)

private theorem isCycle_rotate {α : Type*} [DecidableEq α] {β : Type*} {G : Graph α β}
    {u y : α} {c : G.Walk u u} (hc : c.IsCycle) (hy : y ∈ c.support) :
    ((c.dropUntil y hy).append (c.takeUntil y hy)).IsCycle ∧
      ((c.dropUntil y hy).append (c.takeUntil y hy)).length = c.length := by
  let q := c.takeUntil y hy; let r := c.dropUntil y hy
  have hqr : q.append r = c := c.takeUntil_append_dropUntil hy
  have hlen : (r.append q).length = c.length := by
    simpa [Graph.Walk.length_append, Nat.add_comm] using congrArg Graph.Walk.length hqr
  refine ⟨?_, hlen⟩
  by_cases hyu : y = u
  · subst hyu; simpa [q, r] using hc
  · have hq_nil : ¬ q.Nil := fun h ↦ hyu h.eq.symm
    have hne_nil : r.append q ≠ .nil := fun h ↦
      hc.ne_nil (Graph.Walk.length_eq_zero_iff.mp (by rw [← hlen, h, Graph.Walk.length_nil])).eq_nil
    have he_perm : (r.append q).edges.Perm c.edges := by
      have h1 : c.edges = q.edges ++ r.edges := by
        simpa [Graph.Walk.edges_append] using congrArg Graph.Walk.edges hqr.symm
      rw [h1, Graph.Walk.edges_append]; exact List.perm_append_comm
    have hq_tail_ne : q.support.tail ≠ [] := fun htail ↦
      hq_nil (Graph.Walk.length_eq_zero_iff.mp (by
        have hls := q.length_support
        rw [← q.cons_tail_support, htail] at hls
        exact Nat.succ.inj hls.symm))
    have hq_dl : q.support.dropLast = u :: q.support.tail.dropLast := by
      rw [← q.cons_tail_support, List.dropLast_cons_of_ne_nil hq_tail_ne]; simp
    have hq_tail : q.support.tail = q.support.tail.dropLast ++ [y] := by
      have hcat : q.support.dropLast ++ [y] = q.support := by
        simpa [q.getLast_support] using List.dropLast_append_getLast q.support_ne_nil
      rw [hq_dl, ← q.cons_tail_support, List.cons_append, List.cons.injEq] at hcat
      exact hcat.2.symm
    have hc_supp : c.support.tail = q.support.tail.dropLast ++ (y :: r.support.tail) := by
      have h' := (congrArg Graph.Walk.support hqr).trans c.cons_tail_support.symm
      rw [Graph.Walk.support_append_eq_support_dropLast_append, hq_dl, List.cons_append,
        ← r.cons_tail_support] at h'
      exact (List.cons.inj h'.symm).2
    have hs_perm : (r.append q).support.tail.Perm c.support.tail := by
      rw [Graph.Walk.support_append, r.cons_tail_support.symm, List.cons_append, List.tail_cons,
        hq_tail, hc_supp]
      exact List.perm_append_comm.trans (by rw [List.append_assoc, List.singleton_append])
    exact (Graph.Walk.isCycle_def _).mpr ⟨hne_nil,
      he_perm.nodup_iff.mpr ((Graph.Walk.isTrail_def _).mp hc.isTrail),
      hs_perm.nodup_iff.mpr hc.support_tail_nodup⟩

private def chainStep {A : Type w} [L.Structure A] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ → A) (t : Fin ℓ → RelTuple L A) (p q : ∀ s : Fin ℓ, Fin (t s).1)
    (hp : ∀ s, (t s).2.2.1 (p s) = a s)
    (hq : ∀ s, (t s).2.2.1 (q s) = a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) (s : Fin ℓ) :
    (incidenceGraph L A).Walk
      (Sum.inl (a s)) (Sum.inl (a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)) :=
  have h₁ : (incidenceGraph L A).IsLink ⟨(t s).1, (t s).2.1, (t s).2.2, p s⟩
      (Sum.inl (a s)) (Sum.inr (t s)) := by
    rw [← hp s]; exact incidenceGraph_isLink_mk (t s).2.1 (t s).2.2.1 (t s).2.2.2 (p s)
  have h₂ : (incidenceGraph L A).IsLink ⟨(t s).1, (t s).2.1, (t s).2.2, q s⟩
      (Sum.inr (t s)) (Sum.inl (a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)) := by
    rw [← hq s]; exact (incidenceGraph_isLink_mk (t s).2.1 (t s).2.2.1 (t s).2.2.2 (q s)).symm
  Graph.Walk.cons _ h₁ (Graph.Walk.cons _ h₂ .nil)

private def chainWalk {A : Type w} [L.Structure A] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ → A) (t : Fin ℓ → RelTuple L A) (p q : ∀ s : Fin ℓ, Fin (t s).1)
    (hp : ∀ s, (t s).2.2.1 (p s) = a s)
    (hq : ∀ s, (t s).2.2.1 (q s) = a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) :
    ∀ (m : ℕ) (hm : m < ℓ),
      (incidenceGraph L A).Walk (Sum.inl (a ⟨0, hℓ⟩)) (Sum.inl (a ⟨m, hm⟩))
  | 0, _ => .nil
  | m + 1, hm =>
    let s : Fin ℓ := ⟨m, Nat.lt_of_succ_lt hm⟩
    let step : (incidenceGraph L A).Walk (Sum.inl (a s)) (Sum.inl (a ⟨m + 1, hm⟩)) :=
      (chainStep hℓ a t p q hp hq s).copy rfl
        (congrArg (fun k ↦ Sum.inl (a k)) (Fin.ext (Nat.mod_eq_of_lt hm)))
    (chainWalk hℓ a t p q hp hq m (Nat.lt_of_succ_lt hm)).append step

private theorem chainWalk_props {A : Type w} [L.Structure A] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ → A) (t : Fin ℓ → RelTuple L A) (p q : ∀ s : Fin ℓ, Fin (t s).1)
    (ha : Function.Injective a) (ht : Function.Injective t)
    (hp : ∀ s, (t s).2.2.1 (p s) = a s)
    (hq : ∀ s, (t s).2.2.1 (q s) = a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) :
    ∀ (m : ℕ) (hm : m < ℓ),
      let w := chainWalk hℓ a t p q hp hq m hm
      w.length = 2 * m ∧ w.IsPath ∧
      (∀ b, Sum.inl b ∈ w.support → ∃ j : Fin ℓ, j.1 ≤ m ∧ b = a j) ∧
      (∀ u, Sum.inr u ∈ w.support → ∃ j : Fin ℓ, j.1 < m ∧ u = t j) ∧
      (∀ e, e ∈ w.edges → ∃ j : Fin ℓ, j.1 < m ∧ RelEdge.tuple e = t j)
  | 0, hm => ⟨by simp [chainWalk], by simp [chainWalk],
      fun b hb ↦ ⟨⟨0, hℓ⟩, Nat.zero_le 0, by simpa [chainWalk] using hb⟩,
      fun u hu ↦ by simp [chainWalk] at hu, fun e he ↦ by simp [chainWalk] at he⟩
  | m + 1, hm => by
    have hm' : m < ℓ := Nat.lt_of_succ_lt hm
    obtain ⟨ih_len, ih_path, ih_inl, ih_inr, ih_edge⟩ :=
      chainWalk_props hℓ a t p q ha ht hp hq m hm'
    let w := chainWalk hℓ a t p q hp hq m hm'; let s : Fin ℓ := ⟨m, hm'⟩
    have ha_eq : a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = a ⟨m + 1, hm⟩ :=
      congrArg a (Fin.ext (Nat.mod_eq_of_lt hm))
    let step : (incidenceGraph L A).Walk (Sum.inl (a s)) (Sum.inl (a ⟨m + 1, hm⟩)) :=
      (chainStep hℓ a t p q hp hq s).copy rfl (congrArg Sum.inl ha_eq)
    have hstep_tail : step.support.tail = [Sum.inr (t s), Sum.inl (a ⟨m + 1, hm⟩)] := by
      have hs : step.support = [Sum.inl (a s), Sum.inr (t s), Sum.inl (a ⟨m + 1, hm⟩)] := by
        simp [step, chainStep, ha_eq]
      rw [hs]; rfl
    have hts_not : Sum.inr (t s) ∉ w.support := fun hmem ↦ by
      obtain ⟨j, hj, hju⟩ := ih_inr (t s) hmem
      have hjm : j.1 = m := congrArg Fin.val (ht hju.symm); omega
    have ham_not : Sum.inl (a ⟨m + 1, hm⟩) ∉ w.support := fun hmem ↦ by
      obtain ⟨j, hj, hjb⟩ := ih_inl (a ⟨m + 1, hm⟩) hmem
      have hjm : j.1 = m + 1 := congrArg Fin.val (ha hjb.symm); omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (w.append step).length = 2 * (m + 1)
      have hsl : step.length = 2 := by simp [step, chainStep]
      rw [Graph.Walk.length_append, ih_len, hsl]; omega
    · change (w.append step).IsPath
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append, hstep_tail, List.nodup_append]
      refine ⟨ih_path.support_nodup, List.Nodup.cons (by simp) (List.nodup_singleton _), ?_⟩
      rintro z hz₁ z' hz₂ rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₂
      exact hz₂.elim (fun h ↦ hts_not (h ▸ hz₁)) (fun h ↦ ham_not (h ▸ hz₁))
    · intro b hb; change Sum.inl b ∈ (w.append step).support at hb
      rw [Graph.Walk.support_append, hstep_tail, List.mem_append] at hb
      refine hb.elim (fun h ↦ let ⟨j, hj, hjb⟩ := ih_inl b h; ⟨j, Nat.le_succ_of_le hj, hjb⟩)
        fun h ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (fun h' ↦ by cases h') (fun h' ↦ ⟨⟨m + 1, hm⟩, le_rfl, Sum.inl.inj h'⟩)
    · intro u hu; change Sum.inr u ∈ (w.append step).support at hu
      rw [Graph.Walk.support_append, hstep_tail, List.mem_append] at hu
      refine hu.elim (fun h ↦ let ⟨j, hj, hju⟩ := ih_inr u h; ⟨j, Nat.lt_succ_of_lt hj, hju⟩)
        fun h ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (fun h' ↦ ⟨s, Nat.lt_succ_self m, Sum.inr.inj h'⟩) (fun h' ↦ by cases h')
    · intro e he; change e ∈ (w.append step).edges at he
      rw [Graph.Walk.edges_append, List.mem_append] at he
      refine he.elim (fun h ↦ let ⟨j, hj, hje⟩ := ih_edge e h; ⟨j, Nat.lt_succ_of_lt hj, hje⟩)
        fun h ↦ ?_
      simp only [step, Graph.Walk.edges_copy, chainStep, Graph.Walk.edges_cons,
        Graph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨s, Nat.lt_succ_self m, rfl⟩

/-- Construct an explicit cycle of length `2 * ℓ` in `incidenceGraph L A` from a simple
alternating closed chain of length `ℓ ≥ 2`. -/
theorem exists_isCycle_of_alternatingChain {A : Type w} [L.Structure A] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (a : Fin ℓ → A)
    (t : Fin ℓ → Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x })
    (p q : ∀ s : Fin ℓ, Fin (t s).1) (ha : Function.Injective a) (ht : Function.Injective t)
    (hp : ∀ s, (t s).2.2.1 (p s) = a s)
    (hq : ∀ s, (t s).2.2.1 (q s) = a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) :
    ∃ c : (incidenceGraph L A).Walk (Sum.inl (a ⟨0, by omega⟩)) (Sum.inl (a ⟨0, by omega⟩)),
      c.IsCycle ∧ c.length = 2 * ℓ := by
  have hpos : 0 < ℓ := by omega
  have hm : ℓ - 1 < ℓ := by omega
  let w := chainWalk hpos a t p q hp hq (ℓ - 1) hm
  obtain ⟨hw_len, hw_path, _, hw_inr, hw_edge⟩ :=
    chainWalk_props hpos a t p q ha ht hp hq (ℓ - 1) hm
  let s : Fin ℓ := ⟨ℓ - 1, hm⟩
  have ha_eq : a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ hpos⟩ = a ⟨0, hpos⟩ :=
    congrArg a (Fin.ext (by simp [s, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]))
  let step : (incidenceGraph L A).Walk (Sum.inl (a s)) (Sum.inl (a ⟨0, hpos⟩)) :=
    (chainStep hpos a t p q hp hq s).copy rfl (congrArg Sum.inl ha_eq)
  have hstep_supp : step.support = [Sum.inl (a s), Sum.inr (t s), Sum.inl (a ⟨0, hpos⟩)] := by
    simp [step, chainStep, ha_eq]
  have hstep_path : step.IsPath := by
    rw [Graph.Walk.isPath_def, hstep_supp]
    refine List.Nodup.cons ?_ (List.Nodup.cons (by simp) (List.nodup_singleton _))
    simp only [List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false, not_or]
    exact ⟨by simp, fun heq ↦ by have := congrArg Fin.val (ha heq); simp [s] at this; omega⟩
  have hv_disj : w.support.tail.Disjoint step.support.tail := by
    rw [hstep_supp, List.tail_cons]; intro z hz₁ hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₂
    rcases hz₂ with rfl | rfl
    · obtain ⟨j, _, hju⟩ := hw_inr (t s) (List.mem_of_mem_tail hz₁)
      have := congrArg Fin.val (ht hju.symm); simp [s] at this; omega
    · exact (List.nodup_cons.mp (w.cons_tail_support.symm ▸ hw_path.support_nodup)).1 hz₁
  have he_disj : w.edges.Disjoint step.edges := by
    intro e he₁ he₂; obtain ⟨j, _, hje⟩ := hw_edge e he₁
    simp only [step, Graph.Walk.edges_copy, chainStep, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he₂
    rcases he₂ with rfl | rfl <;> · have := congrArg Fin.val (ht hje); simp [s] at this; omega
  have hstep_len : step.length = 2 := by simp [step, chainStep]
  refine ⟨w.append step, hw_path.isCycle_append hstep_path hv_disj he_disj (Or.inr (by omega)), ?_⟩
  rw [Graph.Walk.length_append, hw_len, hstep_len]; omega

private theorem extract_even_walk {A : Type w} [L.Structure A] :
    ∀ (m : ℕ) {u v : A} (w : (incidenceGraph L A).Walk (Sum.inl u) (Sum.inl v)),
      w.length = 2 * m →
      ∃ (a : Fin (m + 1) → A) (t : Fin m → RelTuple L A) (p q : ∀ s : Fin m, Fin (t s).1),
        a 0 = u ∧ a (Fin.last m) = v ∧
        (∀ s : Fin m, (t s).2.2.1 (p s) = a s.castSucc ∧ (t s).2.2.1 (q s) = a s.succ) ∧
        (List.ofFn (fun s : Fin m ↦ Sum.inr (t s))).Sublist w.support.tail ∧
        (List.ofFn (fun s : Fin m ↦ Sum.inl (a s.succ))).Sublist w.support.tail ∧
        (w.edges.Nodup → ∀ s : Fin m, p s ≠ q s)
  | 0, u, v, w, hw => by
    cases w with
    | nil => exact ⟨fun _ ↦ u, Fin.elim0, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, rfl, rfl,
        fun s ↦ Fin.elim0 s, by simp, by simp, fun _ s ↦ Fin.elim0 s⟩
    | cons _ _ _ => simp only [Graph.Walk.length_cons, Nat.mul_zero] at hw; omega
  | m + 1, u, v, w, hw => by
    cases w with
    | nil => simp at hw
    | @cons _ y _ e₁ h₁ w₁ =>
      cases w₁ with
      | nil => simp only [Graph.Walk.length_cons, Graph.Walk.length_nil] at hw; omega
      | @cons _ z _ e₂ h₂ w' =>
        rcases y with b | t₀
        · exact (incidenceGraph_isLink_inl_inl e₁ u b h₁).elim
        · rcases z with u' | t'
          · have h₁' := (incidenceGraph_isLink_inl_inr e₁ u t₀).mp h₁
            have h₂' := (incidenceGraph_isLink_inr_inl e₂ t₀ u').mp h₂
            have hlen : w'.length = 2 * m := by simp only [Graph.Walk.length_cons] at hw; omega
            obtain ⟨a', t', p', q', ha'0, ha'last, hstep', hsub_t, hsub_a, hnodup'⟩ :=
              extract_even_walk m w' hlen
            let t₀' : RelTuple L A := RelEdge.tuple e₁
            have ht₀ : t₀' = t₀ := h₁'.2
            have he₂_eq : RelEdge.tuple e₂ = t₀' := h₂'.2.trans ht₀.symm
            obtain ⟨hn₂, -, hx₂⟩ := tuple_ext he₂_eq
            let p₀ : Fin t₀'.1 := e₁.2.2.2; let q₀ : Fin t₀'.1 := Fin.cast hn₂ e₂.2.2.2
            have hq₀ : t₀'.2.2.1 q₀ = u' := (hx₂ e₂.2.2.2).symm.trans h₂'.1
            have hsupp : (Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂ w')).support.tail =
                Sum.inr t₀ :: Sum.inl u' :: w'.support.tail := by
              rw [Graph.Walk.support_cons, List.tail_cons, Graph.Walk.support_cons,
                w'.cons_tail_support]
            refine ⟨Fin.cons u a', Fin.cons t₀' t', Fin.cases p₀ p', Fin.cases q₀ q',
              rfl, ha'last, ?_, ?_, ?_, ?_⟩
            · intro s; refine Fin.cases ⟨h₁'.1, ?_⟩ (fun j ↦ hstep' j) s
              exact hq₀.trans ha'0.symm
            · rw [hsupp, List.ofFn_succ]; simp only [Fin.cons_zero, Fin.cons_succ, ht₀]
              exact List.Sublist.cons_cons _ (List.Sublist.cons _ hsub_t)
            · rw [hsupp, List.ofFn_succ]; simp only [Fin.cons_succ, ha'0]
              exact List.Sublist.cons _ (List.Sublist.cons_cons _ hsub_a)
            · intro hnd s
              simp only [Graph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
              refine Fin.cases (fun hpq0 ↦ hnd.1.1 ?_) (fun j ↦ hnodup' hnd.2.2 j) s
              exact (edge_ext he₂_eq hpq0.symm).symm
          · exact (incidenceGraph_isLink_inr_inr e₂ t₀ t' h₂).elim

/-- **Simple-Cycle Bridge (Sufficient Criterion)**: if every true tuple is injective and `A`
admits no simple alternating closed chain of length `2 * ℓ` with `2 ≤ ℓ ≤ g`, then
`HasNoShortCycles L A g` holds. -/
theorem hasNoShortCycles_of_alternatingChain {A : Type w} [L.Structure A] {g : ℕ}
    (hinj : ∀ {n : ℕ} (R : L.Relations n) {x : Fin n → A}, RelMap R x → Function.Injective x)
    (hchain : ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ), ℓ ≤ g →
      ∀ (a : Fin ℓ → A)
        (t : Fin ℓ → Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x })
        (p q : ∀ s : Fin ℓ, Fin (t s).1),
        Function.Injective a → Function.Injective t →
        (∀ s, p s ≠ q s) →
        (∀ s, (t s).2.2.1 (p s) = a s) →
        (∀ s, (t s).2.2.1 (q s) = a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) → False) :
    HasNoShortCycles L A g := by
  intro v c hc; by_contra hle; push Not at hle
  obtain ⟨ℓ, hℓlen⟩ := incidenceGraph_walk_even_of_closed c
  have hℓ2 : c.length = 2 * ℓ := by omega
  have hℓpos : 1 ≤ ℓ := by
    have : 0 < c.length :=
      Nat.pos_of_ne_zero fun h ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h)
    omega
  have hℓg : ℓ ≤ g := by omega
  have hFromInl : ∀ {a₀ : A} (w : (incidenceGraph L A).Walk (Sum.inl a₀) (Sum.inl a₀)),
      w.IsCycle → w.length = 2 * ℓ → False := by
    intro a₀ w hw hwlen
    obtain ⟨a, t, p, q, ha0, halast, hstep, hsub_t, hsub_a, hnodup⟩ := extract_even_walk ℓ w hwlen
    have hpq := hnodup ((Graph.Walk.isTrail_def _).mp hw.isTrail)
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1; exact hpq 0 (hinj (t 0).2.1 (t 0).2.2.2
        (((hstep 0).1.trans ha0).trans ((hstep 0).2.trans halast).symm))
    · have h2ℓ : 2 ≤ ℓ := by omega
      have ha_succ_inj : Function.Injective (fun s : Fin ℓ ↦ a s.succ) := fun s₁ s₂ h ↦
        List.nodup_ofFn.mp (hsub_a.nodup hw.support_tail_nodup) (congrArg Sum.inl h)
      have ht_inj : Function.Injective t := fun s₁ s₂ h ↦
        List.nodup_ofFn.mp (hsub_t.nodup hw.support_tail_nodup) (congrArg Sum.inr h)
      let a' : Fin ℓ → A := fun s ↦ a s.castSucc
      have ha'_inj : Function.Injective a' := by
        let σ : Fin ℓ → Fin ℓ := fun s ↦ if s.1 = 0 then ⟨ℓ - 1, by omega⟩ else ⟨s.1 - 1, by omega⟩
        have hσ_inj : Function.Injective σ := fun s₁ s₂ h ↦ by
          dsimp only [σ] at h; split_ifs at h with hs₁ hs₂ hs₂
          · ext; omega
          · have := congrArg Fin.val h; simp at this; omega
          · have := congrArg Fin.val h; simp at this; omega
          · ext; have := congrArg Fin.val h; simp at this; omega
        have ha'_eq : ∀ s : Fin ℓ, a' s = a (σ s).succ := fun s ↦ by
          dsimp only [a', σ]; split_ifs with h0
          · have hcast : s.castSucc = 0 := by ext; exact h0
            have hsuc : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = Fin.last ℓ := by ext; simp; omega
            rw [hcast, hsuc]; exact ha0.trans halast.symm
          · congr 1; ext; simp; omega
        intro s₁ s₂ h; rw [ha'_eq s₁, ha'_eq s₂] at h; exact hσ_inj (ha_succ_inj h)
      refine hchain ℓ h2ℓ hℓg a' t p q ha'_inj ht_inj hpq (fun s ↦ (hstep s).1) (fun s ↦ ?_)
      rw [(hstep s).2]; dsimp only [a']
      by_cases hsl : s.1 + 1 < ℓ
      · congr 1; ext; simp [Nat.mod_eq_of_lt hsl]
      · have hsl' : s.1 + 1 = ℓ := by omega
        have hlast : s.succ = Fin.last ℓ := by ext; simp [hsl']
        have hz : (⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ).castSucc = 0 := by
          ext; simp [hsl', Nat.mod_self]
        rw [hlast, hz]; exact halast.trans ha0.symm
  rcases v with a₀ | t₀
  · exact hFromInl c hc hℓ2
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ y _ e h q =>
      rcases y with a₀ | t₁
      · classical
        obtain ⟨hc', hlen'⟩ := isCycle_rotate hc (by simp : Sum.inl a₀ ∈ _)
        exact hFromInl _ hc' (hlen'.trans hℓ2)
      · exact (incidenceGraph_isLink_inr_inr e t₀ t₁ h).elim

/-- **Characterization of Incidence Girth (`1 ≤ g`)**: `HasNoShortCycles L A g` holds if and only
if every true tuple is injective and `A` contains no simple alternating closed chain of length
`2 * ℓ` (`2 ≤ ℓ ≤ g`). -/
theorem hasNoShortCycles_iff_of_one_le {A : Type w} [L.Structure A] {g : ℕ} (hg : 1 ≤ g) :
    HasNoShortCycles L A g ↔
      (∀ {n : ℕ} (R : L.Relations n) {x : Fin n → A}, RelMap R x → Function.Injective x) ∧
      ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ), ℓ ≤ g →
        ∀ (a : Fin ℓ → A)
          (t : Fin ℓ → Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x })
          (p q : ∀ s : Fin ℓ, Fin (t s).1),
          Function.Injective a → Function.Injective t →
          (∀ s, p s ≠ q s) →
          (∀ s, (t s).2.2.1 (p s) = a s) →
          (∀ s, (t s).2.2.1 (q s) = a ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) → False := by
  refine ⟨fun h ↦ ⟨fun R x hx ↦ h.injective_of_relMap hg R hx, ?_⟩,
    fun ⟨hinj, hchain⟩ ↦ hasNoShortCycles_of_alternatingChain hinj hchain⟩
  intro ℓ hℓ hℓg a t p q ha ht _ hp hq
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_of_alternatingChain hℓ a t p q ha ht hp hq
  have hlt := h (Sum.inl (a ⟨0, by omega⟩)) c hc; omega

end ShortCycles

/-! ### 2. Unique Trails and Edge-Deletion Tree Splitting -/

section TreeSplitting

/-- In a tree structure, any two vertices in `incidenceGraph L A` are joined by a unique trail. -/
theorem IsTreeStructure.existsUnique_isTrail {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (h : IsTreeStructure L A)
    (u v : A ⊕ Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) :
    ∃! p : (incidenceGraph L A).Walk u v, p.IsTrail :=
  h.isTree.existsUnique_isTrail (Set.mem_univ u) (Set.mem_univ v)

/-- In a tree structure, any two vertices in `incidenceGraph L A` are joined by a unique path. -/
theorem IsTreeStructure.existsUnique_isPath {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (h : IsTreeStructure L A)
    (u v : A ⊕ Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) :
    ∃! p : (incidenceGraph L A).Walk u v, p.IsPath :=
  h.isTree.existsUnique_isPath (Set.mem_univ u) (Set.mem_univ v)

/-- The `i`-th branch substructure obtained from a relational structure `T` by deleting the
incidence link `(⟨k, R, ⟨x, hx⟩⟩, i)` from `incidenceGraph L T` and taking the domain elements
reachable from `Sum.inl (x i)`. -/
def branchSubstructure (L : Language.{u, v}) [L.IsRelational] (T : Type w) [L.Structure T]
    {k : ℕ} (R : L.Relations k) {x : Fin k → T} (hx : RelMap R x) (i : Fin k) :
    L.Substructure T where
  carrier :=
    { a : T |
      ((incidenceGraph L T).deleteEdges {⟨k, R, ⟨x, hx⟩, i⟩}).Reachable
        (Sum.inl a) (Sum.inl (x i)) }
  fun_mem {_} f := isEmptyElim f

/-- Definitional equality for `PaperLib.FirstOrder.Language.branchSubstructure`. -/
theorem branchSubstructure_def (L : Language.{u, v}) [L.IsRelational] (T : Type w) [L.Structure T]
    {k : ℕ} (R : L.Relations k) {x : Fin k → T} (hx : RelMap R x) (i : Fin k) :
    (branchSubstructure L T R hx i : Set T) =
      { a : T | ((incidenceGraph L T).deleteEdges {⟨k, R, ⟨x, hx⟩, i⟩}).Reachable
        (Sum.inl a) (Sum.inl (x i)) } := by rw [branchSubstructure]; rfl

/-- Membership characterization for `PaperLib.FirstOrder.Language.branchSubstructure`. -/
@[simp, grind =]
theorem mem_branchSubstructure_iff {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] {k : ℕ} {R : L.Relations k} {x : Fin k → T} {hx : RelMap R x} {i : Fin k}
    (a : T) : a ∈ branchSubstructure L T R hx i ↔
      ((incidenceGraph L T).deleteEdges {⟨k, R, ⟨x, hx⟩, i⟩}).Reachable
        (Sum.inl a) (Sum.inl (x i)) := by rw [← SetLike.mem_coe, branchSubstructure_def]; rfl

/-- The `i`-th coordinate `x i` always belongs to the `i`-th branch substructure. -/
theorem mem_branchSubstructure_self {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] {k : ℕ} (R : L.Relations k) {x : Fin k → T} (hx : RelMap R x) (i : Fin k) :
    x i ∈ branchSubstructure L T R hx i :=
  (mem_branchSubstructure_iff (x i)).mpr (Graph.Reachable.refl (by simp))

/-- Distinct branches around a true tuple in a tree structure are pairwise disjoint. -/
theorem branchSubstructure_pairwise_disjoint {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) {k : ℕ} (R : L.Relations k) {x : Fin k → T}
    (hx : RelMap R x) : Pairwise fun i j : Fin k ↦
      Disjoint (branchSubstructure L T R hx i : Set T)
        (branchSubstructure L T R hx j : Set T) := by
  classical
  intro i j hij; rw [Set.disjoint_left]; intro a hai haj
  rw [SetLike.mem_coe, mem_branchSubstructure_iff] at hai haj
  let eᵢ : RelEdge L T := ⟨k, R, ⟨x, hx⟩, i⟩; let eⱼ : RelEdge L T := ⟨k, R, ⟨x, hx⟩, j⟩
  let t₀ : RelTuple L T := ⟨k, R, ⟨x, hx⟩⟩
  have hne_e : eᵢ ≠ eⱼ := fun h ↦ hij (by simpa [eᵢ, eⱼ] using h)
  have hli := incidenceGraph_isLink_mk R x hx i; have hlj := incidenceGraph_isLink_mk R x hx j
  have hbi := hT.isTree.isForest.isBridge hli.edge_mem
  have hbj := hT.isTree.isForest.isBridge hlj.edge_mem
  obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp hai
  have ht₀_not : Sum.inr t₀ ∉ q.support := fun hmem ↦
    hbi.not_reachable_deleteEdges hli ((q.dropUntil (Sum.inr t₀) hmem).reachable (by simp)).symm
  have hlj_del : ((incidenceGraph L T).deleteEdges {eᵢ}).IsLink eⱼ (Sum.inl (x j)) (Sum.inr t₀) :=
    (Graph.deleteEdges_isLink ..).mpr ⟨hlj, by simpa using hne_e.symm⟩
  have hej_not : eⱼ ∉ q.edges := fun hemem ↦
    ht₀_not (q.mem_support_of_isLink_of_mem_edges hlj_del.symm hemem)
  have hxi_a : ((incidenceGraph L T).deleteEdges {eⱼ}).Reachable (Sum.inl (x i)) (Sum.inl a) := by
    rw [Graph.reachable_deleteEdges_iff_exists_walk]
    refine ⟨by simp, (q.mapLe Graph.deleteEdges_le).reverse, fun e he hmem ↦ ?_⟩
    rw [Graph.Walk.edges_reverse, Graph.Walk.edges_mapLe_eq_edges, List.mem_reverse] at he
    rw [Set.mem_singleton_iff] at hmem; exact hej_not (hmem ▸ he)
  have ht₀_xi : ((incidenceGraph L T).deleteEdges {eⱼ}).Reachable (Sum.inr t₀) (Sum.inl (x i)) :=
    Graph.IsLink.reachable ((Graph.deleteEdges_isLink ..).mpr ⟨hli.symm, by simpa using hne_e⟩)
  exact hbj.not_reachable_deleteEdges hlj.symm (ht₀_xi.trans (hxi_a.trans haj))

/-- Every domain element of a tree structure belongs to a unique branch around any true tuple. -/
theorem existsUnique_mem_branchSubstructure {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) {k : ℕ} (R : L.Relations k) {x : Fin k → T}
    (hx : RelMap R x) (a : T) :
    ∃! i : Fin k, a ∈ branchSubstructure L T R hx i := by
  let t₀ : RelTuple L T := ⟨k, R, ⟨x, hx⟩⟩
  obtain ⟨p, hp, -⟩ := hT.existsUnique_isPath (Sum.inr t₀) (Sum.inl a)
  cases p with
  | @cons _ y _ e h q =>
    rcases y with a' | t'
    · have hpq := (Graph.Walk.isPath_cons _ h q).mp hp
      have h' := (incidenceGraph_isLink_inr_inl e t₀ a').mp h
      let i : Fin k := Fin.cast (congrArg Sigma.fst h'.2) e.2.2.2
      have he_eq : e = ⟨k, R, ⟨x, hx⟩, i⟩ := edge_ext h'.2 rfl
      have ha' : a' = x i := by
        obtain ⟨hn, -, hxy⟩ := tuple_ext h'.2; exact h'.1.symm.trans (hxy e.2.2.2)
      have he_not : (⟨k, R, ⟨x, hx⟩, i⟩ : RelEdge L T) ∉ q.edges := fun hmem ↦ by
        have hlink : (incidenceGraph L T).IsLink ⟨k, R, ⟨x, hx⟩, i⟩ (Sum.inr t₀) (Sum.inl a') := by
          rw [← he_eq]; exact h
        exact hpq.2 (q.mem_support_of_isLink_of_mem_edges hlink hmem)
      have ha_in : a ∈ branchSubstructure L T R hx i := by
        rw [mem_branchSubstructure_iff, Graph.reachable_deleteEdges_iff_exists_walk]
        refine ⟨by simp, (q.copy (congrArg Sum.inl ha') rfl).reverse, fun f hf hmem ↦ ?_⟩
        rw [Graph.Walk.edges_reverse, Graph.Walk.edges_copy, List.mem_reverse] at hf
        rw [Set.mem_singleton_iff] at hmem; exact he_not (hmem ▸ hf)
      exact ⟨i, ha_in, fun j hj ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (branchSubstructure_pairwise_disjoint hT R hx hne) hj ha_in⟩
    · exact (incidenceGraph_isLink_inr_inr e t₀ t' h).elim

/-- The branch substructures around any true tuple cover the entire tree structure (`⨆ i = ⊤`). -/
theorem iSup_branchSubstructure_eq_top {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) {k : ℕ} (R : L.Relations k) {x : Fin k → T}
    (hx : RelMap R x) :
    (⨆ i : Fin k, branchSubstructure L T R hx i) = ⊤ := by
  rw [eq_top_iff]; intro a _
  obtain ⟨i, hi, -⟩ := existsUnique_mem_branchSubstructure hT R hx a
  exact (le_iSup (branchSubstructure L T R hx) i) hi

/-- Every true tuple distinct from `(k, R, x)` in a tree structure has all of its coordinates
contained in a unique branch substructure. -/
theorem branchSubstructure_relMap_ne {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) {k : ℕ} (R : L.Relations k) {x : Fin k → T}
    (hx : RelMap R x) {n : ℕ} (S : L.Relations n) (y : Fin n → T) (hy : RelMap S y)
    (hne : (⟨n, S, ⟨y, hy⟩⟩ :
      Σ (m : ℕ) (Q : L.Relations m), { z : Fin m → T // RelMap Q z }) ≠ ⟨k, R, ⟨x, hx⟩⟩) :
    ∃! i : Fin k, ∀ m : Fin n, y m ∈ branchSubstructure L T R hx i := by
  let m₀ : Fin n := ⟨0, hT.relMap_pos S y hy⟩
  obtain ⟨i, hi, huniq⟩ := existsUnique_mem_branchSubstructure hT R hx (y m₀)
  refine ⟨i, fun m ↦ ?_, fun j hj ↦ huniq j (hj m₀)⟩
  rw [mem_branchSubstructure_iff] at hi ⊢
  let eᵢ : RelEdge L T := ⟨k, R, ⟨x, hx⟩, i⟩
  have hl₁ : ((incidenceGraph L T).deleteEdges {eᵢ}).IsLink ⟨n, S, ⟨y, hy⟩, m⟩
      (Sum.inl (y m)) (Sum.inr ⟨n, S, ⟨y, hy⟩⟩) :=
    (Graph.deleteEdges_isLink ..).mpr
      ⟨incidenceGraph_isLink_mk S y hy m, Set.notMem_singleton_iff.mpr (tuple_ne_edge_ne m i hne)⟩
  have hl₂ : ((incidenceGraph L T).deleteEdges {eᵢ}).IsLink ⟨n, S, ⟨y, hy⟩, m₀⟩
      (Sum.inr ⟨n, S, ⟨y, hy⟩⟩) (Sum.inl (y m₀)) :=
    (Graph.deleteEdges_isLink ..).mpr
      ⟨(incidenceGraph_isLink_mk S y hy m₀).symm,
        Set.notMem_singleton_iff.mpr (tuple_ne_edge_ne m₀ i hne)⟩
  exact (hl₁.reachable.trans hl₂.reachable).trans hi

/-- When `k = 1`, the unique branch substructure around a unary true tuple equals `⊤`. -/
theorem branchSubstructure_eq_top_of_arity_one {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) (R : L.Relations 1) {x : Fin 1 → T}
    (hx : RelMap R x) (i : Fin 1) :
    branchSubstructure L T R hx i = ⊤ := by
  rw [eq_top_iff]; intro a _
  obtain ⟨j, hj, -⟩ := existsUnique_mem_branchSubstructure hT R hx a
  rwa [Subsingleton.elim i j]

/-- Each branch substructure around a true tuple in a tree structure is itself a tree structure.
-/
theorem isTreeStructure_branchSubstructure {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) {k : ℕ} (R : L.Relations k) {x : Fin k → T}
    (hx : RelMap R x) (i : Fin k) :
    IsTreeStructure L (branchSubstructure L T R hx i) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [branchSubstructure_eq_top_of_arity_one hT R hx i]
    exact (Equiv.isTreeStructure_iff (Substructure.topEquiv (L := L) (M := T))).mpr hT
  · have hkpos : 0 < k := hT.relMap_pos R x hx
    have hk2 : 2 ≤ k := by omega
    let B := branchSubstructure L T R hx i
    let t₀ : RelTuple L T := ⟨k, R, ⟨x, hx⟩⟩
    let eᵢ : RelEdge L T := ⟨k, R, ⟨x, hx⟩, i⟩
    let G := incidenceGraph L T; let G' := G.deleteEdges {eᵢ}
    let C := G'.connectedComponentOf (Sum.inl (x i)) (by simp [G', G])
    have hli := incidenceGraph_isLink_mk R x hx i
    have ht₀_not_C : Sum.inr t₀ ∉ V(C.1) := by
      rw [Graph.mem_vertexSet_connectedComponentOf_iff]
      exact (hT.isTree.isForest.isBridge hli.edge_mem).not_reachable_deleteEdges hli
    have hC_inl : ∀ a : T, Sum.inl a ∈ V(C.1) ↔ a ∈ B := fun a ↦ by
      rw [Graph.mem_vertexSet_connectedComponentOf_iff, mem_branchSubstructure_iff]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have hC_inr : ∀ t : RelTuple L T, Sum.inr t ∈ V(C.1) ↔ ∀ m : Fin t.1, t.2.2.1 m ∈ B := by
      rintro ⟨n, S, ⟨y, hy⟩⟩
      constructor
      · intro hmem m
        have hne : (⟨n, S, ⟨y, hy⟩⟩ : RelTuple L T) ≠ t₀ := fun h ↦ ht₀_not_C (h ▸ hmem)
        have hl : G'.IsLink ⟨n, S, ⟨y, hy⟩, m⟩ (Sum.inr ⟨n, S, ⟨y, hy⟩⟩) (Sum.inl (y m)) :=
          (Graph.deleteEdges_isLink ..).mpr
            ⟨(incidenceGraph_isLink_mk S y hy m).symm,
              Set.notMem_singleton_iff.mpr (tuple_ne_edge_ne m i hne)⟩
        rw [Graph.mem_vertexSet_connectedComponentOf_iff] at hmem
        exact (mem_branchSubstructure_iff (y m)).mpr (hmem.trans hl.reachable).symm
      · intro hyB
        have hne : (⟨n, S, ⟨y, hy⟩⟩ : RelTuple L T) ≠ t₀ := by
          let j : Fin k := if _ : i.1 = 0 then ⟨1, hk2⟩ else ⟨0, hkpos⟩
          have hij : j ≠ i := by
            dsimp only [j]; split_ifs with h0 <;>
              · intro h; have := congrArg Fin.val h; simp at this; omega
          intro heq; obtain ⟨hn, -, hxy⟩ := tuple_ext heq
          have hxjB : x j ∈ B :=
            (by simpa using hxy (Fin.cast hn.symm j) : y (Fin.cast hn.symm j) = x j) ▸
              hyB (Fin.cast hn.symm j)
          exact Set.disjoint_left.mp (branchSubstructure_pairwise_disjoint hT R hx hij)
            (mem_branchSubstructure_self R hx j) hxjB
        let m₀ : Fin n := ⟨0, hT.relMap_pos S y hy⟩
        have hl : G'.IsLink ⟨n, S, ⟨y, hy⟩, m₀⟩ (Sum.inl (y m₀)) (Sum.inr ⟨n, S, ⟨y, hy⟩⟩) :=
          (Graph.deleteEdges_isLink ..).mpr
            ⟨incidenceGraph_isLink_mk S y hy m₀,
              Set.notMem_singleton_iff.mpr (tuple_ne_edge_ne m₀ i hne)⟩
        rw [Graph.mem_vertexSet_connectedComponentOf_iff]
        exact ((mem_branchSubstructure_iff (y m₀)).mp (hyB m₀)).symm.trans hl.reachable
    let φV : (B ⊕ RelTuple L B) → (T ⊕ RelTuple L T) :=
      Sum.map Subtype.val fun t ↦ ⟨t.1, t.2.1, ⟨Subtype.val ∘ t.2.2.1, t.2.2.2⟩⟩
    have hφV_inj : Function.Injective φV :=
      Function.Injective.sumMap Subtype.coe_injective
        fun _ _ h ↦ tuple_val_inj Subtype.coe_injective (fun {_ _ _} hz ↦ hz) h
    have hφV_mem : ∀ w, φV w ∈ V(C.1) := by
      rintro (b | ⟨n, S, ⟨z, hz⟩⟩)
      · exact (hC_inl b.1).mpr b.2
      · exact (hC_inr ⟨n, S, ⟨Subtype.val ∘ z, hz⟩⟩).mpr fun m ↦ (z m).2
    let φE : RelEdge L B → RelEdge L T :=
      fun e ↦ ⟨e.1, e.2.1, ⟨Subtype.val ∘ e.2.2.1.1, e.2.2.1.2⟩, e.2.2.2⟩
    have hφE_mem : ∀ e, φE e ∈ E(C.1) := by
      rintro ⟨n, S, ⟨z, hz⟩, m⟩
      have ht_in : Sum.inr ⟨n, S, ⟨Subtype.val ∘ z, hz⟩⟩ ∈ V(C.1) :=
        (hC_inr ⟨n, S, ⟨Subtype.val ∘ z, hz⟩⟩).mpr fun r ↦ (z r).2
      have ha_in : Sum.inl ((z m).1) ∈ V(C.1) := (hC_inl (z m).1).mpr (z m).2
      have hl : G'.IsLink ⟨n, S, ⟨Subtype.val ∘ z, hz⟩, m⟩
          (Sum.inl (z m).1) (Sum.inr ⟨n, S, ⟨Subtype.val ∘ z, hz⟩⟩) :=
        (Graph.deleteEdges_isLink ..).mpr ⟨incidenceGraph_isLink_mk S (Subtype.val ∘ z) hz m,
          Set.notMem_singleton_iff.mpr (@tuple_ne_edge_ne L T _ ⟨n, S, ⟨Subtype.val ∘ z, hz⟩⟩ t₀
            m i fun h ↦ ht₀_not_C (h ▸ ht_in))⟩
      exact ((C.property.isClosedSubgraph.isLink_congr ha_in).mpr hl).edge_mem
    have hφE_inj : Function.Injective φE := by
      rintro ⟨n₁, S₁, ⟨z₁, hz₁⟩, m₁⟩ ⟨n₂, S₂, ⟨z₂, hz₂⟩, m₂⟩ h
      have h' := tuple_ext (congrArg RelEdge.tuple h)
      dsimp only [φE, RelEdge.tuple] at h'
      rcases h' with ⟨rfl, rfl, hzz⟩
      have hz : z₁ = z₂ := funext fun r ↦ Subtype.ext (hzz r); subst hz
      have hm : m₁ = m₂ := by simpa [φE] using h
      subst hm; rfl
    let vEquiv : V(incidenceGraph L B) ≃ V(C.1) :=
      Equiv.ofBijective (fun v ↦ ⟨φV v.1, hφV_mem v.1⟩)
        ⟨fun _ _ h ↦ Subtype.ext (hφV_inj (congrArg Subtype.val h)), by
          rintro ⟨a | ⟨n, S, ⟨y, hy⟩⟩, hv⟩
          · exact ⟨⟨Sum.inl ⟨a, (hC_inl a).mp hv⟩, Set.mem_univ _⟩, rfl⟩
          · exact ⟨⟨Sum.inr ⟨n, S, ⟨fun m ↦ ⟨y m, (hC_inr ⟨n, S, ⟨y, hy⟩⟩).mp hv m⟩, hy⟩⟩,
              Set.mem_univ _⟩, rfl⟩⟩
    let eEquiv : E(incidenceGraph L B) ≃ E(C.1) :=
      Equiv.ofBijective (fun e ↦ ⟨φE e.1, hφE_mem e.1⟩)
        ⟨fun _ _ h ↦ Subtype.ext (hφE_inj (congrArg Subtype.val h)), by
          rintro ⟨⟨n, S, ⟨y, hy⟩, m⟩, he⟩
          have hyB : ∀ r : Fin n, y r ∈ B := by
            obtain ⟨u, v, huv⟩ := C.1.exists_isLink_of_mem_edgeSet he
            have huv' := huv.mono (C.property.le.trans Graph.deleteEdges_le)
            have hinr : Sum.inr ⟨n, S, ⟨y, hy⟩⟩ ∈ V(C.1) := by
              rcases (incidenceGraph_isLink_mk S y hy m).eq_and_eq_or_eq_and_eq huv' with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv.right_mem
              · exact huv.left_mem
            exact (hC_inr ⟨n, S, ⟨y, hy⟩⟩).mp hinr
          exact ⟨⟨⟨n, S, ⟨fun r ↦ ⟨y r, hyB r⟩, hy⟩, m⟩, Set.mem_univ _⟩, rfl⟩⟩
    let iso : (incidenceGraph L B).Iso C.1 :=
      { vertexEquiv := vEquiv
        edgeEquiv := eEquiv
        map_isLink_iff := fun ⟨⟨n, S, ⟨z, hz⟩, m⟩, _⟩ ⟨u, _⟩ ⟨v, _⟩ ↦ by
          have hleCG : C.1 ≤ G := C.property.le.trans Graph.deleteEdges_le
          change C.1.IsLink (φE ⟨n, S, ⟨z, hz⟩, m⟩) (φV u) (φV v) ↔ _
          rw [hleCG.isLink_iff (hφE_mem ⟨n, S, ⟨z, hz⟩, m⟩), incidenceGraph_isLink_iff]
          change Sym2.map φV s(u, v) = Sym2.map φV s(Sum.inl (z m), Sum.inr ⟨n, S, ⟨z, hz⟩⟩) ↔ _
          exact (Sym2.map.injective hφV_inj).eq_iff }
    exact (isTreeStructure_iff L B).mpr
      ⟨⟨⟨x i, mem_branchSubstructure_self R hx i⟩⟩, iso.isTree_iff.mpr ((Graph.isTree_def _).mpr
        ⟨C.property.connected,
          hT.isTree.isForest.anti (C.property.le.trans Graph.deleteEdges_le)⟩)⟩

/-- The number of true tuples in any branch substructure is at most the number of true tuples in
the ambient tree structure. -/
theorem ncard_edges_branchSubstructure_le {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] {k : ℕ} (R : L.Relations k) {x : Fin k → T} (hx : RelMap R x) (i : Fin k)
    [Finite (Σ (n : ℕ) (S : L.Relations n), { y : Fin n → T // RelMap S y })] :
    Nat.card (Σ (n : ℕ) (S : L.Relations n),
      { z : Fin n → branchSubstructure L T R hx i // RelMap S z }) ≤
      Nat.card (Σ (n : ℕ) (S : L.Relations n), { y : Fin n → T // RelMap S y }) :=
  Nat.card_le_card_of_injective
    (fun t ↦ ⟨t.1, t.2.1, ⟨Subtype.val ∘ t.2.2.1, t.2.2.2⟩⟩)
    (fun _ _ h ↦ tuple_val_inj Subtype.coe_injective (fun {_ _ _} hz ↦ hz) h)

/-- When splitting a tree structure along a true tuple of arity `2 ≤ k`, every branch
substructure contains strictly fewer true tuples than the ambient structure. -/
theorem ncard_edges_branchSubstructure_lt {L : Language.{u, v}} [L.IsRelational] {T : Type w}
    [L.Structure T] (hT : IsTreeStructure L T) {k : ℕ} (hk : 2 ≤ k) (R : L.Relations k)
    {x : Fin k → T} (hx : RelMap R x) (i : Fin k)
    [Finite (Σ (n : ℕ) (S : L.Relations n), { y : Fin n → T // RelMap S y })] :
    Nat.card (Σ (n : ℕ) (S : L.Relations n),
      { z : Fin n → branchSubstructure L T R hx i // RelMap S z }) <
      Nat.card (Σ (n : ℕ) (S : L.Relations n), { y : Fin n → T // RelMap S y }) := by
  let B := branchSubstructure L T R hx i
  let ι : RelTuple L B → RelTuple L T :=
    fun t ↦ ⟨t.1, t.2.1, ⟨Subtype.val ∘ t.2.2.1, t.2.2.2⟩⟩
  have hι : Function.Injective ι :=
    fun _ _ h ↦ tuple_val_inj Subtype.coe_injective (fun {_ _ _} hz ↦ hz) h
  let t₀ : RelTuple L T := ⟨k, R, ⟨x, hx⟩⟩
  have ht₀_not : t₀ ∉ Set.range ι := by
    let j : Fin k := if _ : i.1 = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
    have hij : j ≠ i := by
      dsimp only [j]; split_ifs with h0
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
      · intro heq; have := congrArg Fin.val heq; simp at this; exact h0 this.symm
    rintro ⟨⟨n, S, ⟨z, hz⟩⟩, h⟩
    obtain ⟨hn, -, hzz⟩ := tuple_ext h
    have hxjB : x j ∈ B := by
      have hxj' : (z (Fin.cast hn.symm j)).1 = x j := by simpa using hzz (Fin.cast hn.symm j)
      exact hxj' ▸ (z (Fin.cast hn.symm j)).2
    exact Set.disjoint_left.mp (branchSubstructure_pairwise_disjoint hT R hx hij)
      (mem_branchSubstructure_self R hx j) hxjB
  have hss : Set.range ι ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun huniv ↦
    ht₀_not (huniv ▸ Set.mem_univ t₀)
  have hcard : Nat.card (RelTuple L B) = Nat.card (Set.range ι) :=
    Nat.card_congr (Equiv.ofBijective (Set.rangeFactorization ι)
      ⟨fun _ _ hab ↦ hι (congrArg Subtype.val hab), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)
  rw [hcard]
  simpa [Set.ncard_univ, Nat.card_coe_set_eq] using Set.ncard_lt_ncard hss (Set.toFinite Set.univ)

end TreeSplitting

/-! ### 3. Disjoint-Union Tree Gluing (`edgeGlue`) -/

section EdgeGlue

/-- The `L.Structure` on `Σ i : Fin k, A i` obtained by taking the disjoint union of the
component structures `A i` together with one distinguished `k`-ary tuple `(r 0, ..., r (k - 1))`
in relation `R`. -/
@[expose, instance_reducible]
def edgeGlueStructure (L : Language.{u, v}) [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) :
    L.Structure (Σ i : Fin k, A i) where
  funMap {_} f := isEmptyElim f
  RelMap {n} S y :=
    (∃ (i : Fin k) (z : Fin n → A i), (∀ m, y m = ⟨i, z m⟩) ∧ RelMap S z) ∨
      (∃ h : n = k, h ▸ S = R ∧ ∀ m : Fin n, y m = ⟨Fin.cast h m, r (Fin.cast h m)⟩)

/-- The bundled `L`-structure obtained by gluing `k` structures `A i` at distinguished roots
`r i : A i` along a `k`-ary relation symbol `R`. -/
@[expose]
def edgeGlue (L : Language.{u, v}) [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) :
    Bundled.{w} L.Structure :=
  ⟨Σ i : Fin k, A i, edgeGlueStructure L R A r⟩

/-- Definitional equality for the carrier of `PaperLib.FirstOrder.Language.edgeGlue`. -/
theorem coe_edgeGlue (L : Language.{u, v}) [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) :
    (edgeGlue L R A r : Type w) = (Σ i : Fin k, A i) := rfl

/-- Definitional equality for `PaperLib.FirstOrder.Language.edgeGlueStructure`. -/
theorem edgeGlueStructure_def (L : Language.{u, v}) [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) {n : ℕ}
    (S : L.Relations n) (y : Fin n → Σ i : Fin k, A i) :
    @RelMap L _ (edgeGlueStructure L R A r) n S y =
      ((∃ (i : Fin k) (z : Fin n → A i), (∀ m, y m = ⟨i, z m⟩) ∧ RelMap S z) ∨
        (∃ h : n = k, h ▸ S = R ∧ ∀ m : Fin n, y m = ⟨Fin.cast h m, r (Fin.cast h m)⟩)) := rfl

/-- Characterization of relation tuples in `PaperLib.FirstOrder.Language.edgeGlue`. -/
@[grind =]
theorem edgeGlue_relMap_iff {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) {n : ℕ}
    (S : L.Relations n) (y : Fin n → edgeGlue L R A r) :
    RelMap S y ↔
      (∃ (i : Fin k) (z : Fin n → A i), (∀ m, y m = ⟨i, z m⟩) ∧ RelMap S z) ∨
        (∃ h : n = k, h ▸ S = R ∧ ∀ m : Fin n, y m = ⟨Fin.cast h m, r (Fin.cast h m)⟩) := Iff.rfl

/-- The glued root tuple holds in `edgeGlue L R A r` under `R`. -/
theorem edgeGlue_relMap_glue {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) :
    @RelMap L _ (edgeGlue L R A r).str k R (fun m : Fin k ↦ (⟨m, r m⟩ : edgeGlue L R A r)) :=
  (edgeGlue_relMap_iff R A r R _).mpr (Or.inr ⟨rfl, rfl, fun _ ↦ rfl⟩)

/-- Every true tuple in a component `A i` maps to a true tuple in `edgeGlue L R A r`. -/
theorem edgeGlue_relMap_of_component {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    (i : Fin k) {n : ℕ} (S : L.Relations n) {z : Fin n → A i} (hz : RelMap S z) :
    @RelMap L _ (edgeGlue L R A r).str n S (fun m ↦ (⟨i, z m⟩ : edgeGlue L R A r)) :=
  (edgeGlue_relMap_iff R A r S _).mpr (Or.inl ⟨i, z, fun _ ↦ rfl, hz⟩)

/-- Canonical inclusion homomorphism from the `i`-th component `A i` into `edgeGlue L R A r`. -/
@[expose]
def edgeGlue.inlHom {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) :
    A i →[L] edgeGlue L R A r where
  toFun a := ⟨i, a⟩
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} S _ hz := edgeGlue_relMap_of_component R A r i S hz

/-- Applying `edgeGlue.inlHom` wraps an element in the `i`-th summand. -/
@[simp, grind =]
theorem edgeGlue.inlHom_apply {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) (a : A i) :
    edgeGlue.inlHom R A r i a = ⟨i, a⟩ := rfl

/-- Universal homomorphism out of `edgeGlue L R A r` induced by component homomorphisms
`f i : A i →[L] B` whose values on the roots `r i` satisfy `RelMap R`. -/
@[expose]
def edgeGlue.liftHom {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w₁) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    {B : Type w₂} [L.Structure B] (f : ∀ i : Fin k, A i →[L] B)
    (hf : RelMap R (fun i ↦ f i (r i))) : edgeGlue L R A r →[L] B where
  toFun x := f x.1 x.2
  map_fun' {_} fn := isEmptyElim fn
  map_rel' {_} S y hy := by
    rcases (edgeGlue_relMap_iff R A r S y).mp hy with ⟨i, z, hyz, hz⟩ | ⟨rfl, hS, hyr⟩
    · have hcomp : (fun x : edgeGlue L R A r ↦ f x.1 x.2) ∘ y = f i ∘ z :=
        funext fun m ↦ by dsimp [Function.comp]; rw [hyz m]
      rw [hcomp]; exact (f i).map_rel S z hz
    · dsimp only at hS; subst S
      have hcomp : (fun x : edgeGlue L R A r ↦ f x.1 x.2) ∘ y = fun m ↦ f m (r m) :=
        funext fun m ↦ by dsimp [Function.comp]; rw [hyr m]; rfl
      rw [hcomp]; exact hf

/-- Evaluating `edgeGlue.liftHom` on a summand element `⟨i, a⟩` yields `f i a`. -/
@[simp, grind =]
theorem edgeGlue.liftHom_apply {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w₁) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    {B : Type w₂} [L.Structure B] (f : ∀ i : Fin k, A i →[L] B)
    (hf : RelMap R (fun i ↦ f i (r i))) (i : Fin k) (a : A i) :
    edgeGlue.liftHom R A r f hf ⟨i, a⟩ = f i a := rfl

/-- When `k = 1` and `RelMap R (fun _ ↦ r 0)` already holds in `A 0`, `Sigma.mk 0` defines a
first-order isomorphism `A 0 ≃[L] edgeGlue L R A r`. -/
@[expose]
def edgeGlue.equivOfOne {L : Language.{u, v}} [L.IsRelational] (R : L.Relations 1)
    (A : Fin 1 → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    (hR : RelMap R (fun _ : Fin 1 ↦ r 0)) : A 0 ≃[L] edgeGlue L R A r where
  toFun a := ⟨0, a⟩
  invFun x := Subsingleton.elim (0 : Fin 1) x.1 ▸ x.2
  left_inv _ := rfl
  right_inv := fun ⟨i, a⟩ ↦ by rcases Subsingleton.elim i 0 with rfl; rfl
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} S z := by
    rw [edgeGlue_relMap_iff]; refine ⟨?_, fun hz ↦ Or.inl ⟨0, z, fun _ ↦ rfl, hz⟩⟩
    rintro (⟨i, z', hzz', hz'⟩ | ⟨rfl, hS, hzr⟩)
    · rcases Subsingleton.elim i 0 with rfl
      exact (funext fun m ↦ eq_of_heq (Sigma.mk.inj (hzz' m)).2 : z = z') ▸ hz'
    · dsimp only at hS; subst S
      have hz0 : z = fun _ : Fin 1 ↦ r 0 := funext fun m ↦ by
        rcases Subsingleton.elim m 0 with rfl; exact eq_of_heq (Sigma.mk.inj (hzr 0)).2
      exact hz0 ▸ hR

/-- Applying `edgeGlue.equivOfOne` wraps `a` in summand `0`. -/
@[simp, grind =]
theorem edgeGlue.equivOfOne_apply {L : Language.{u, v}} [L.IsRelational] (R : L.Relations 1)
    (A : Fin 1 → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    (hR : RelMap R (fun _ : Fin 1 ↦ r 0)) (a : A 0) :
    edgeGlue.equivOfOne R A r hR a = ⟨0, a⟩ := rfl

private def edgeGlueMapV {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) :
    (A i ⊕ RelTuple L (A i)) → (edgeGlue L R A r ⊕ RelTuple L (edgeGlue L R A r)) :=
  Sum.map (fun a ↦ (⟨i, a⟩ : edgeGlue L R A r))
    (fun t : RelTuple L (A i) ↦ (⟨t.1, t.2.1, ⟨fun m ↦ ⟨i, t.2.2.1 m⟩,
      edgeGlue_relMap_of_component R A r i t.2.1 t.2.2.2⟩⟩ : RelTuple L (edgeGlue L R A r)))

private theorem edgeGlueMapV_injective {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    (i : Fin k) : Function.Injective (edgeGlueMapV R A r i) :=
  Function.Injective.sumMap
    (fun _ _ (h : (_ : edgeGlue L R A r) = _) ↦ eq_of_heq (Sigma.mk.inj h).2)
    fun ⟨_, _, ⟨y₁, _⟩⟩ ⟨_, _, ⟨y₂, _⟩⟩ (h : (_ : RelTuple L (edgeGlue L R A r)) = _) ↦ by
      dsimp only at h; obtain ⟨rfl, rfl, hy⟩ := tuple_ext (A := edgeGlue L R A r) h
      have hy' : y₁ = y₂ := funext fun m ↦ eq_of_heq (Sigma.mk.inj (hy m)).2
      subst hy'; rfl

private def edgeGlueMapE {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) :
    RelEdge L (A i) → RelEdge L (edgeGlue L R A r) :=
  fun e ↦ ⟨e.1, e.2.1, ⟨fun m ↦ ⟨i, e.2.2.1.1 m⟩,
    edgeGlue_relMap_of_component R A r i e.2.1 e.2.2.1.2⟩, e.2.2.2⟩

private def edgeGlueLiftWalk {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) :
    ∀ {u v : A i ⊕ RelTuple L (A i)}, (incidenceGraph L (A i)).Walk u v →
      (incidenceGraph L (edgeGlue L R A r)).Walk (edgeGlueMapV R A r i u) (edgeGlueMapV R A r i v)
  | _, _, .nil => .nil
  | u, _, @Graph.Walk.cons _ _ _ _ y _ e h p => by
    have h' : (incidenceGraph L (edgeGlue L R A r)).IsLink (edgeGlueMapE R A r i e)
        (edgeGlueMapV R A r i u) (edgeGlueMapV R A r i y) := by
      rw [incidenceGraph_isLink_iff]; exact congrArg (Sym2.map (edgeGlueMapV R A r i)) h
    exact Graph.Walk.cons (edgeGlueMapE R A r i e) h' (edgeGlueLiftWalk R A r i p)

private def edgeGlueInSummand {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (R : L.Relations k)
    (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) :
    (edgeGlue L R A r ⊕ RelTuple L (edgeGlue L R A r)) → Prop
  | Sum.inl x => x.1 = i
  | Sum.inr t => ∀ m : Fin t.1, (t.2.2.1 m).1 = i

private theorem edgeGlue_tuple_eq_glue {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    {n : ℕ} {S : L.Relations n} {y : Fin n → edgeGlue L R A r} {hy : RelMap S y}
    (hn : n = k) (hS : hn ▸ S = R)
    (hyr : ∀ m : Fin n, y m = ⟨Fin.cast hn m, r (Fin.cast hn m)⟩) :
    (⟨n, S, ⟨y, hy⟩⟩ : RelTuple L (edgeGlue L R A r)) =
      ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ := by
  subst hn; rcases hS with rfl
  have hy_eq : y = fun m ↦ ⟨m, r m⟩ := funext fun m ↦ by simpa using hyr m
  subst hy_eq; rfl

private theorem edgeGlue_inSummand_of_walk {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k) :
    ∀ {u v : edgeGlue L R A r ⊕ RelTuple L (edgeGlue L R A r)}
      (w : (incidenceGraph L (edgeGlue L R A r)).Walk u v),
      Sum.inr ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ ∉ w.support →
      edgeGlueInSummand R A r i u → edgeGlueInSummand R A r i v
  | _, _, .nil, _, hu => hu
  | u, _, @Graph.Walk.cons _ _ _ _ y _ e h q, hnot, hu => by
    have hnot_q : Sum.inr ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ ∉ q.support :=
      fun hmem ↦ hnot (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hmem)
    have hy : edgeGlueInSummand R A r i y := by
      rcases u with x | t <;> rcases y with x' | t'
      · exact (incidenceGraph_isLink_inl_inl e x x' h).elim
      · have hlink := (incidenceGraph_isLink_inl_inr e x t').mp h
        rcases e with ⟨n, S, ⟨ye, hye⟩, m⟩; dsimp only at hlink
        rcases hlink with ⟨hlink1, rfl⟩
        have ht_ne : (⟨n, S, ⟨ye, hye⟩⟩ : RelTuple L (edgeGlue L R A r)) ≠
            ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ :=
          fun heq ↦ hnot_q (by rw [← congrArg Sum.inr heq]; exact q.start_mem_support)
        rcases (edgeGlue_relMap_iff R A r S ye).mp hye with ⟨i₁, z₁, hyz, _⟩ | ⟨hn, hR, hyr⟩
        · have hi₁ : i₁ = i := (congrArg Sigma.fst ((hyz m).symm.trans hlink1)).trans hu
          intro m'; simp [hyz m', hi₁]
        · exact (ht_ne (edgeGlue_tuple_eq_glue R A r hn hR hyr)).elim
      · have hlink := (incidenceGraph_isLink_inr_inl e t x').mp h
        rcases e with ⟨n, S, ⟨ye, hye⟩, m⟩; dsimp only at hlink
        rcases hlink with ⟨hlink1, rfl⟩
        exact (congrArg Sigma.fst hlink1).symm.trans (hu m)
      · exact (incidenceGraph_isLink_inr_inr e t t' h).elim
    exact edgeGlue_inSummand_of_walk R A r i q hnot_q hy

private theorem edgeGlue_pullback_walk {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i) (i : Fin k)
    {u v : edgeGlue L R A r ⊕ RelTuple L (edgeGlue L R A r)}
    (w : (incidenceGraph L (edgeGlue L R A r)).Walk u v)
    (hnot : Sum.inr ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ ∉ w.support) :
    ∀ {u' v'}, edgeGlueMapV R A r i u' = u → edgeGlueMapV R A r i v' = v →
      ∃ w' : (incidenceGraph L (A i)).Walk u' v',
        w'.support.map (edgeGlueMapV R A r i) = w.support ∧
        w'.edges.map (edgeGlueMapE R A r i) = w.edges := by
  induction w with
  | nil =>
    intro u' v' hu' hv'; subst hu'
    obtain rfl : u' = v' := edgeGlueMapV_injective R A r i hv'.symm
    exact ⟨.nil, by rw [Graph.Walk.support_nil, Graph.Walk.support_nil]; rfl,
      by rw [Graph.Walk.edges_nil, Graph.Walk.edges_nil]; rfl⟩
  | @cons u y v e h q ih =>
    intro u' v' hu' hv'; subst hu'
    have hnot_q : Sum.inr ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ ∉ q.support :=
      fun hmem ↦ hnot (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hmem)
    rcases u' with a' | ⟨n', S', ⟨z', hz'⟩⟩
    · rcases y with x' | t'
      · exact (incidenceGraph_isLink_inl_inl e ⟨i, a'⟩ x' h).elim
      · have hlink := (incidenceGraph_isLink_inl_inr e ⟨i, a'⟩ t').mp h
        rcases e with ⟨n, S, ⟨ye, hye⟩, m⟩; dsimp only at hlink; rcases hlink with ⟨hlink1, rfl⟩
        have ht_ne : (⟨n, S, ⟨ye, hye⟩⟩ : RelTuple L (edgeGlue L R A r)) ≠
            ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩ :=
          fun heq ↦ hnot_q (by rw [← congrArg Sum.inr heq]; exact q.start_mem_support)
        rcases (edgeGlue_relMap_iff R A r S ye).mp hye with ⟨i₁, z₁, hyz, hz₁⟩ | ⟨hn, hR, hyr⟩
        · have hi₁ : i₁ = i := by simpa using congrArg Sigma.fst ((hyz m).symm.trans hlink1)
          subst i₁; rcases (funext hyz).symm with rfl
          let e' : RelEdge L (A i) := ⟨n, S, ⟨z₁, hz₁⟩, m⟩
          have h' : (incidenceGraph L (A i)).IsLink e' (Sum.inl a') (Sum.inr ⟨n, S, ⟨z₁, hz₁⟩⟩) :=
            (incidenceGraph_isLink_inl_inr e' a' _).mpr ⟨eq_of_heq (Sigma.mk.inj hlink1).2, rfl⟩
          obtain ⟨q', hq'_s, hq'_e⟩ := ih hnot_q (u' := Sum.inr ⟨n, S, ⟨z₁, hz₁⟩⟩) rfl hv'
          exact ⟨.cons e' h' q',
            by rw [Graph.Walk.support_cons, List.map_cons, hq'_s, Graph.Walk.support_cons],
            by rw [Graph.Walk.edges_cons, List.map_cons, hq'_e, Graph.Walk.edges_cons]; rfl⟩
        · exact (ht_ne (edgeGlue_tuple_eq_glue R A r hn hR hyr)).elim
    · rcases y with x' | t'
      · have hlink := (incidenceGraph_isLink_inr_inl e _ x').mp h
        rcases e with ⟨n, S, ⟨ye, hye⟩, m⟩; dsimp only at hlink
        rcases tuple_ext hlink.2 with ⟨rfl, rfl, hyz⟩
        have hx' : x' = ⟨i, z' m⟩ := hlink.1.symm.trans (hyz m)
        have hye_eq : ye = fun x ↦ ⟨i, z' x⟩ := funext hyz; subst hye_eq
        let e' : RelEdge L (A i) := ⟨n, S, ⟨z', hz'⟩, m⟩
        have h' : (incidenceGraph L (A i)).IsLink e' (Sum.inr ⟨n, S, ⟨z', hz'⟩⟩) (Sum.inl (z' m)) :=
          (incidenceGraph_isLink_inr_inl e' ⟨n, S, ⟨z', hz'⟩⟩ (z' m)).mpr ⟨rfl, rfl⟩
        obtain ⟨q', hq'_s, hq'_e⟩ := ih hnot_q
          (u' := Sum.inl (z' m)) (by dsimp [edgeGlueMapV, Sum.map]; rw [hx']; rfl) hv'
        exact ⟨.cons e' h' q',
          by rw [Graph.Walk.support_cons, List.map_cons, hq'_s, Graph.Walk.support_cons],
          by rw [Graph.Walk.edges_cons, List.map_cons, hq'_e, Graph.Walk.edges_cons]; rfl⟩
      · exact (incidenceGraph_isLink_inr_inr e _ t' h).elim

private theorem edgeGlue_no_cycle_through_glue {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)] (r : ∀ i, A i)
    {c : (incidenceGraph L (edgeGlue L R A r)).Walk
      (Sum.inr ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩)
      (Sum.inr ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩)}
    (hc : c.IsCycle) : False := by
  let t_glue : RelTuple L (edgeGlue L R A r) :=
    ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ y₁ _ e₁ h₁ q =>
    rcases y₁ with x₁ | t₁
    · have hnd := (Graph.Walk.cons_isCycle_iff e₁ h₁ q).mp hc
      have hlink₁ := (incidenceGraph_isLink_inr_inl e₁ t_glue x₁).mp h₁
      let i : Fin k := Fin.cast (congrArg Sigma.fst hlink₁.2) e₁.2.2.2
      have he₁_eq : e₁ = ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩, i⟩ :=
        edge_ext hlink₁.2 rfl
      have hx₁ : x₁ = ⟨i, r i⟩ := by
        obtain ⟨_, -, hy₁⟩ := tuple_ext hlink₁.2; exact hlink₁.1.symm.trans (hy₁ e₁.2.2.2)
      cases hqr : q.reverse with
      | @cons _ y₂ _ e₂ h₂ p =>
        rcases y₂ with x₂ | t₂
        · have hlink₂ := (incidenceGraph_isLink_inr_inl e₂ t_glue x₂).mp h₂
          let j : Fin k := Fin.cast (congrArg Sigma.fst hlink₂.2) e₂.2.2.2
          have he₂_eq : e₂ = ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩, j⟩ :=
            edge_ext hlink₂.2 rfl
          have hx₂ : x₂ = ⟨j, r j⟩ := by
            obtain ⟨_, -, hy₂⟩ := tuple_ext hlink₂.2; exact hlink₂.1.symm.trans (hy₂ e₂.2.2.2)
          have he_ne : e₁ ≠ e₂ := fun heq ↦ hnd.2 (by
            rw [heq, ← List.mem_reverse, ← Graph.Walk.edges_reverse, hqr, Graph.Walk.edges_cons]
            exact List.mem_cons_self)
          have hij : i ≠ j := fun hij ↦ he_ne (he₁_eq.trans (by rw [hij]; exact he₂_eq.symm))
          have hnot_p : Sum.inr t_glue ∉ p.support := by
            have hnd_rev : q.reverse.support.Nodup := by
              rw [Graph.Walk.support_reverse, List.nodup_reverse]; exact hnd.1.support_nodup
            rw [hqr, Graph.Walk.support_cons, List.nodup_cons] at hnd_rev; exact hnd_rev.1
          have hx₁_in := edgeGlue_inSummand_of_walk R A r j p hnot_p
            (by simp [edgeGlueInSummand, hx₂])
          simp only [edgeGlueInSummand, hx₁] at hx₁_in; exact hij hx₁_in
        · exact (incidenceGraph_isLink_inr_inr e₂ t_glue t₂ h₂).elim
    · exact (incidenceGraph_isLink_inr_inr e₁ t_glue t₁ h₁).elim

/-- Gluing `k > 0` tree structures `A i` along a `k`-ary relation `R` at distinguished roots
`r i : A i` yields a tree structure `edgeGlue L R A r`. -/
theorem isTreeStructure_edgeGlue {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (hk : 0 < k)
    (R : L.Relations k) (A : Fin k → Type w) [∀ i, L.Structure (A i)]
    (hA : ∀ i, IsTreeStructure L (A i)) (r : ∀ i, A i) :
    IsTreeStructure L (edgeGlue L R A r) := by
  classical
  let G := incidenceGraph L (edgeGlue L R A r)
  let t_glue : RelTuple L (edgeGlue L R A r) :=
    ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩⟩
  have hne : Nonempty (edgeGlue L R A r) := ⟨⟨⟨0, hk⟩, (hA ⟨0, hk⟩).nonempty.some⟩⟩
  have hconn : G.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨Sum.inr t_glue, Set.mem_univ _⟩, fun u v _ _ ↦ ?_⟩
    have hreach : ∀ w, G.Reachable w (Sum.inr t_glue) := fun w ↦ by
      have hl_glue : ∀ i : Fin k,
          G.IsLink ⟨k, R, ⟨fun m ↦ ⟨m, r m⟩, edgeGlue_relMap_glue R A r⟩, i⟩
            (Sum.inl (⟨i, r i⟩ : edgeGlue L R A r)) (Sum.inr t_glue) := fun i ↦
        @incidenceGraph_isLink_mk L (edgeGlue L R A r) (edgeGlue L R A r).str k R
          (fun m ↦ (⟨m, r m⟩ : edgeGlue L R A r)) (edgeGlue_relMap_glue R A r) i
      rcases w with ⟨i, a⟩ | ⟨n, S, ⟨y, hy⟩⟩
      · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp ((hA i).isTree.connected.reachable
          (x := Sum.inl a) (y := Sum.inl (r i)) (Set.mem_univ _) (Set.mem_univ _))
        exact ((edgeGlueLiftWalk R A r i p).reachable (Set.mem_univ _)).trans
          (hl_glue i).reachable
      · rcases (edgeGlue_relMap_iff R A r S y).mp hy with ⟨i, z, hyz, hz⟩ | ⟨hn, hR, hyr⟩
        · rcases funext hyz with rfl
          obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp ((hA i).isTree.connected.reachable
            (x := Sum.inr ⟨n, S, ⟨z, hz⟩⟩) (y := Sum.inl (r i)) (Set.mem_univ _) (Set.mem_univ _))
          exact ((edgeGlueLiftWalk R A r i p).reachable (Set.mem_univ _)).trans
            (hl_glue i).reachable
        · rw [edgeGlue_tuple_eq_glue R A r hn hR hyr]; exact Graph.Reachable.refl (Set.mem_univ _)
    exact (hreach u).trans (hreach v).symm
  have hforest : G.IsForest := by
    rw [Graph.isForest_def]; intro v c hc
    by_cases hmem : Sum.inr t_glue ∈ c.support
    · obtain ⟨hc', -⟩ := isCycle_rotate hc hmem; exact edgeGlue_no_cycle_through_glue R A r hc'
    · have hex : ∃ (i : Fin k) (v' : A i ⊕ RelTuple L (A i)), edgeGlueMapV R A r i v' = v := by
        rcases v with ⟨i, a⟩ | ⟨n, S, ⟨y, hy⟩⟩
        · exact ⟨i, Sum.inl a, rfl⟩
        · rcases (edgeGlue_relMap_iff R A r S y).mp hy with ⟨i, z, hyz, hz⟩ | ⟨hn, hR, hyr⟩
          · rcases funext hyz with rfl; exact ⟨i, Sum.inr ⟨n, S, ⟨z, hz⟩⟩, rfl⟩
          · exact (hmem (congrArg Sum.inr
              (edgeGlue_tuple_eq_glue R A r hn hR hyr) ▸ c.start_mem_support)).elim
      obtain ⟨i, v', hv'⟩ := hex
      obtain ⟨c', hc'_supp, hc'_edges⟩ := edgeGlue_pullback_walk R A r i c hmem hv' hv'
      have hc'_ne : c' ≠ .nil := fun hnil ↦ by
        rw [hnil, Graph.Walk.edges_nil, List.map_nil] at hc'_edges
        exact hc.ne_nil (Graph.Walk.edges_eq_nil.mp hc'_edges.symm).eq_nil
      have hc'_tail : c'.support.tail.Nodup := by
        have ht : c'.support.tail.map (edgeGlueMapV R A r i) = c.support.tail := by
          rw [List.map_tail]; exact congrArg List.tail hc'_supp
        exact List.Nodup.of_map _ (ht ▸ hc.support_tail_nodup)
      exact (Graph.isForest_def.mp (hA i).isTree.isForest) c'
        ((Graph.Walk.isCycle_def _).mpr ⟨hc'_ne,
          List.Nodup.of_map _ (hc'_edges ▸ (Graph.Walk.isTrail_def _).mp hc.isTrail), hc'_tail⟩)
  exact (isTreeStructure_iff L (edgeGlue L R A r)).mpr
    ⟨hne, (Graph.isTree_def _).mpr ⟨hconn, hforest⟩⟩

end EdgeGlue

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- The directed cycle `Language.graph`-structure on `Fin n` with edges `i → (i + 1) mod n`. -/
@[expose, instance_reducible]
def directedCycleStructure (n : ℕ) : Language.graph.Structure (Fin n) where
  funMap {_} f := isEmptyElim f
  RelMap {m} R x := match m, R with | 2, .adj => ((x 0).1 + 1) % n = (x 1).1

/-- The bundled directed cycle `C_n` in `FirstOrder.Language.graph`. -/
@[expose]
def directedCycle (n : ℕ) : Bundled.{0} Language.graph.Structure :=
  ⟨Fin n, directedCycleStructure n⟩

/-- The underlying carrier of `directedCycle n` is `Fin n`. -/
@[simp, grind =]
theorem coe_directedCycle (n : ℕ) : (directedCycle n : Type) = Fin n := rfl

/-- Definitional equality for `PaperLib.FirstOrder.Language.directedCycleStructure`. -/
theorem directedCycleStructure_def (n : ℕ) (x : Fin 2 → Fin n) :
    @RelMap Language.graph _ (directedCycleStructure n) 2 adj x = (((x 0).1 + 1) % n = (x 1).1) :=
  rfl

/-- Characterization of adjacency in `PaperLib.FirstOrder.Language.directedCycle`. -/
@[simp, grind =]
theorem directedCycle_relMap_iff (n : ℕ) (x : Fin 2 → directedCycle n) :
    RelMap adj x ↔ ((x 0).1 + 1) % n = (x 1).1 := Iff.rfl

/-- For every `n ≥ 2`, `directedCycle n` contains an explicit incidence cycle of length `2 * n`.
-/
theorem directedCycle_isCycle {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : (incidenceGraph Language.graph (directedCycle n)).Walk
        (Sum.inl (⟨0, by omega⟩ : directedCycle n))
        (Sum.inl (⟨0, by omega⟩ : directedCycle n)),
      c.IsCycle ∧ c.length = 2 * n := by
  let t : Fin n → RelTuple Language.graph (directedCycle n) :=
    fun s ↦ ⟨2, adj, ⟨![(s : directedCycle n), ⟨(s.1 + 1) % n, Nat.mod_lt _ (by omega)⟩],
      (directedCycle_relMap_iff n _).mpr rfl⟩⟩
  have ht_inj : Function.Injective t := fun s₁ s₂ h ↦ by
    obtain ⟨_, -, hxy⟩ := tuple_ext h; simpa [t] using hxy 0
  let a : Fin n → directedCycle n := fun s ↦ s
  exact exists_isCycle_of_alternatingChain hn a t (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ h ↦ h) ht_inj (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For every `n ≥ 2`, `directedCycle n` fails
`HasNoShortCycles Language.graph (directedCycle n) n`. -/
theorem not_hasNoShortCycles_directedCycle {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasNoShortCycles Language.graph (directedCycle n) n := by
  intro h; obtain ⟨c, hc, hlen⟩ := directedCycle_isCycle hn
  have hlt := h (Sum.inl (⟨0, by omega⟩ : directedCycle n)) c hc; omega

/-- For every `n ≥ 2`, `directedCycle n` is not a tree structure. -/
theorem not_isTreeStructure_directedCycle {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsTreeStructure Language.graph (directedCycle n) :=
  fun h ↦ not_hasNoShortCycles_directedCycle hn (h.hasNoShortCycles n)

/-- The directed path `Language.graph`-structure on `Fin (n + 1)` with edges `i → i + 1`. -/
@[expose, instance_reducible]
def directedPathStructure (n : ℕ) : Language.graph.Structure (Fin (n + 1)) where
  funMap {_} f := isEmptyElim f
  RelMap {m} R x := match m, R with | 2, .adj => (x 0).1 + 1 = (x 1).1

/-- The bundled directed path `P_{n + 1}` on `n + 1` vertices in `FirstOrder.Language.graph`. -/
@[expose]
def directedPath (n : ℕ) : Bundled.{0} Language.graph.Structure :=
  ⟨Fin (n + 1), directedPathStructure n⟩

/-- The underlying carrier of `directedPath n` is `Fin (n + 1)`. -/
@[simp, grind =]
theorem coe_directedPath (n : ℕ) : (directedPath n : Type) = Fin (n + 1) := rfl

/-- Definitional equality for `PaperLib.FirstOrder.Language.directedPathStructure`. -/
theorem directedPathStructure_def (n : ℕ) (x : Fin 2 → Fin (n + 1)) :
    @RelMap Language.graph _ (directedPathStructure n) 2 adj x = ((x 0).1 + 1 = (x 1).1) := rfl

/-- Characterization of adjacency in `PaperLib.FirstOrder.Language.directedPath`. -/
@[simp, grind =]
theorem directedPath_relMap_iff (n : ℕ) (x : Fin 2 → directedPath n) :
    RelMap adj x ↔ (x 0).1 + 1 = (x 1).1 := Iff.rfl

private def directedPathZeroEquiv :
    directedPath 0 ≃[Language.graph] vertexOne Language.graph where
  toFun _ := ()
  invFun _ := (0 : Fin 1)
  left_inv (x : Fin 1) := Subsingleton.elim _ x
  right_inv _ := rfl
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} S x := by
    cases S; refine ⟨fun h ↦ (vertexOne_relMap adj _ h).elim, fun h ↦ ?_⟩
    rw [directedPath_relMap_iff] at h; have := (x 0 : Fin 1).2; have := (x 1 : Fin 1).2; omega

private def pathSplitComp (n : ℕ) : Fin 2 → Bundled.{0} Language.graph.Structure
  | ⟨0, _⟩ => directedPath n
  | ⟨1, _⟩ => vertexOne Language.graph

private def pathSplitRoot (n : ℕ) : ∀ i : Fin 2, pathSplitComp n i
  | ⟨0, _⟩ => (Fin.last n : directedPath n)
  | ⟨1, _⟩ => (() : vertexOne Language.graph)

private def pathSplitMap (n : ℕ) (y : Fin (n + 2)) :
    edgeGlue Language.graph Language.adj (fun i ↦ pathSplitComp n i) (pathSplitRoot n) :=
  if h : y.1 < n + 1 then ⟨0, ⟨y.1, h⟩⟩ else ⟨1, ()⟩

private theorem pathSplitMap_eq_zero {n : ℕ} {b : Fin (n + 2)} {w : pathSplitComp n 0}
    (hb : pathSplitMap n b = ⟨0, w⟩) : b.1 = (w : Fin (n + 1)).1 := by
  unfold pathSplitMap at hb; by_cases hlt : b.1 < n + 1
  · simp only [hlt, ↓reduceDIte] at hb
    exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj hb).2)
  · simp only [hlt, ↓reduceDIte] at hb; exact absurd (Sigma.mk.inj hb).1 (by decide)

private def directedPathSuccEquiv (n : ℕ) :
    directedPath (n + 1) ≃[Language.graph]
      edgeGlue Language.graph Language.adj (fun i ↦ pathSplitComp n i) (pathSplitRoot n) where
  toFun := pathSplitMap n
  invFun
    | ⟨⟨0, _⟩, a⟩ => ((a : Fin (n + 1)).castSucc : Fin (n + 2))
    | ⟨⟨1, _⟩, _⟩ => (Fin.last (n + 1) : Fin (n + 2))
  left_inv (x : Fin (n + 2)) := by
    apply Fin.ext; unfold pathSplitMap
    by_cases h : x.1 < n + 1
    · simp [h]
    · have hx : x.1 = n + 1 := by have := x.2; omega
      simp [hx]
  right_inv := by
    rintro ⟨⟨_ | _ | _, hi⟩, a⟩
    · let a' : Fin (n + 1) := a
      change pathSplitMap n a'.castSucc = ⟨0, a'⟩
      unfold pathSplitMap; simp only [Fin.val_castSucc, a'.2, ↓reduceDIte]; rfl
    · rcases a with ⟨⟩; change pathSplitMap n (Fin.last (n + 1)) = ⟨1, ()⟩
      unfold pathSplitMap; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl
    · omega
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} S x := by
    rcases S with ⟨⟩
    change @RelMap Language.graph _ (edgeGlue _ _ _ _).str 2 Language.adj (pathSplitMap n ∘ x) ↔
      @RelMap Language.graph _ (directedPath (n + 1)).str 2 Language.adj x
    rw [edgeGlue_relMap_iff, directedPath_relMap_iff]
    let a₀ : Fin (n + 2) := x 0; let a₁ : Fin (n + 2) := x 1
    constructor
    · rintro (⟨⟨_ | _ | _, hi⟩, z, hyz, hz⟩ | ⟨hn, _, hyr⟩)
      · have hz' : (z 0 : Fin (n + 1)).1 + 1 = (z 1 : Fin (n + 1)).1 := hz
        have h0 := pathSplitMap_eq_zero (hyz 0); have h1 := pathSplitMap_eq_zero (hyz 1)
        change a₀.1 + 1 = a₁.1; omega
      · exact (vertexOne_relMap adj z hz).elim
      · omega
      · obtain rfl : hn = rfl := Subsingleton.elim _ _
        have hx0 : a₀.1 = n := pathSplitMap_eq_zero (hyr 0)
        have h1 : pathSplitMap n a₁ = ⟨1, ()⟩ := hyr 1
        have hx1 : a₁.1 = n + 1 := by
          unfold pathSplitMap at h1; by_cases hlt : a₁.1 < n + 1
          · simp only [hlt, ↓reduceDIte] at h1; exact absurd (Sigma.mk.inj h1).1 (by decide)
          · have := a₁.2; omega
        change a₀.1 + 1 = a₁.1; omega
    · intro (h : a₀.1 + 1 = a₁.1)
      have h0lt : a₀.1 < n + 1 := by have := a₁.2; omega
      by_cases h1lt : a₁.1 < n + 1
      · refine Or.inl ⟨0, ![⟨a₀.1, h0lt⟩, ⟨a₁.1, h1lt⟩], fun m ↦ ?_, h⟩
        rcases m with ⟨_ | _ | _, hm⟩
        · change pathSplitMap n a₀ = ⟨0, ⟨a₀.1, h0lt⟩⟩
          simp only [pathSplitMap, h0lt, ↓reduceDIte]; rfl
        · change pathSplitMap n a₁ = ⟨0, ⟨a₁.1, h1lt⟩⟩
          simp only [pathSplitMap, h1lt, ↓reduceDIte]; rfl
        · omega
      · have hx0 : a₀.1 = n := by have := a₁.2; omega
        refine Or.inr ⟨rfl, rfl, fun m ↦ ?_⟩
        rcases m with ⟨_ | _ | _, hm⟩
        · change pathSplitMap n a₀ = ⟨0, Fin.last n⟩; simp only [pathSplitMap, h0lt, ↓reduceDIte]
          exact congrArg (@Sigma.mk (Fin 2) (fun j ↦ pathSplitComp n j) 0)
            (@Fin.ext (n + 1) ⟨a₀.1, h0lt⟩ (Fin.last n) hx0)
        · change pathSplitMap n a₁ = ⟨1, ()⟩
          simp only [pathSplitMap, h1lt, ↓reduceDIte]; rfl
        · omega

/-- Every directed path `P_{n + 1}` is a tree structure in `FirstOrder.Language.graph`. -/
theorem isTreeStructure_directedPath (n : ℕ) :
    IsTreeStructure Language.graph (directedPath n) := by
  induction n with
  | zero =>
    exact (Equiv.isTreeStructure_iff directedPathZeroEquiv).mpr (isTreeStructure_vertexOne _)
  | succ n ih =>
    refine (Equiv.isTreeStructure_iff (directedPathSuccEquiv n)).mpr
      (isTreeStructure_edgeGlue (by decide) adj (fun i ↦ pathSplitComp n i) (fun i ↦ ?_) _)
    rcases i with ⟨_ | _ | _, hi⟩
    · exact ih
    · exact isTreeStructure_vertexOne Language.graph
    · omega

/-- Every directed path `P_{n + 1}` has no short cycles of any girth `g`. -/
theorem directedPath_hasNoShortCycles (n g : ℕ) :
    HasNoShortCycles Language.graph (directedPath n) g :=
  (isTreeStructure_directedPath n).hasNoShortCycles g

/-- Splitting the 3-vertex directed path `P_3` along its first edge `(0, 1)` yields two disjoint
tree-structure branches with strictly smaller true-tuple counts (`1 < 2`). -/
theorem exists_branchSubstructure_strict_split :
    ∃ (T : Bundled.{0} Language.graph.Structure) (R : Language.graph.Relations 2)
      (x : Fin 2 → T) (hx : RelMap R x), IsTreeStructure Language.graph T ∧
      (∀ i : Fin 2, IsTreeStructure Language.graph (branchSubstructure Language.graph T R hx i)) ∧
      (∀ i : Fin 2, Nat.card (Σ (n : ℕ) (S : Language.graph.Relations n),
        { z : Fin n → branchSubstructure Language.graph T R hx i // RelMap S z }) <
        Nat.card (Σ (n : ℕ) (S : Language.graph.Relations n),
          { y : Fin n → T // RelMap S y })) := by
  have hfin : Finite (RelTuple Language.graph (directedPath 2)) := by
    refine Finite.of_injective (fun t : RelTuple Language.graph (directedPath 2) ↦
      (match t with | ⟨2, .adj, ⟨y, _⟩⟩ => (y 0, y 1) : Fin 3 × Fin 3)) ?_
    rintro ⟨_ | _ | _ | _, S, ⟨y₁, _⟩⟩ ⟨_ | _ | _ | _, S', ⟨y₂, _⟩⟩ h <;> cases S <;> cases S'
    have hy : y₁ = y₂ := funext fun m ↦ by
      rcases m with ⟨_ | _ | _, hm⟩
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · omega
    subst hy; rfl
  exact ⟨directedPath 2, adj, ![(0 : Fin 3), (1 : Fin 3)], rfl, isTreeStructure_directedPath 2,
    fun i ↦ isTreeStructure_branchSubstructure (isTreeStructure_directedPath 2) adj rfl i,
    fun i ↦ @ncard_edges_branchSubstructure_lt Language.graph _ (directedPath 2)
      (directedPath 2).str (isTreeStructure_directedPath 2) 2 le_rfl adj _ rfl i hfin⟩

/-- Gluing a single tree structure along a unary relation symbol `R` that did not previously hold
on the chosen root produces a new tree structure in which `R ![r 0]` holds (`k = 1` new-edge
subcase of `isTreeStructure_edgeGlue`). -/
theorem exists_isTreeStructure_edgeGlue_unary_new :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (R : L.Relations 1)
      (A : Fin 1 → Bundled.{0} L.Structure) (r : ∀ i, A i),
      (∀ i, IsTreeStructure L (A i)) ∧ ¬ RelMap R (fun _ : Fin 1 ↦ r 0) ∧
      IsTreeStructure L (edgeGlue L R (fun i ↦ A i) r) ∧
      @RelMap L _ (edgeGlue L R (fun i ↦ A i) r).str 1 R
        (fun m : Fin 1 ↦ (⟨m, r m⟩ : edgeGlue L R (fun i ↦ A i) r)) := by
  let L : Language.{0, 0} := ⟨fun _ ↦ Empty, fun n ↦ PLift (n = 1)⟩
  have hrel : L.IsRelational := fun _ ↦ inferInstance; let R : L.Relations 1 := ⟨rfl⟩
  let A : Fin 1 → Bundled.{0} L.Structure := fun _ ↦ vertexOne L; let r : ∀ i, A i := fun _ ↦ ()
  exact ⟨L, hrel, R, A, r, fun _ ↦ isTreeStructure_vertexOne L, vertexOne_relMap R _,
    isTreeStructure_edgeGlue (by decide) R (fun i ↦ A i) (fun _ ↦ isTreeStructure_vertexOne L) r,
    edgeGlue_relMap_glue R (fun i ↦ A i) r⟩

end Witnesses

end PaperLib.FirstOrder.Language
