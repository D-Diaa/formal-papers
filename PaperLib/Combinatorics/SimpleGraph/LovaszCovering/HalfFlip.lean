module

public import PaperLib.Combinatorics.SimpleGraph.LovaszCovering.PathCycleLists

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Sym.Sym2

/-!
# Simultaneous Half-Flipping and Even-Neighbor Star Absorption

This module proves the orbit-telescoping lemma for partial injections, the simultaneous half-flip
lemma (`PaperLib.LovaszCovering.simultaneous_half_flip`), and Lovász's even-neighbor star
absorption theorem (`PaperLib.pathCycleDecomposition_of_delete_even_neighbors`): deleting the edges
between a vertex `x` and its even-degree neighbors does not decrease the minimum number of
edge-disjoint nonempty simple paths and simple cycles needed to decompose a finite simple graph.

## References

- L. Lovász, *On covering of graphs*, in *Theory of Graphs (Proc. Colloq., Tihany, 1966)*,
  Academic Press, New York, 1968, pp. 231–236 (Theorem 1).
-/

public section

namespace PaperLib.LovaszCovering

open SimpleGraph

/-! ### 3. Disjoint Orbits of a Partial Injection -/

section PartialInjectionOrbits

variable {V : Type*}

/-- Iterate a partial map `f : V → Option V` starting from `y`. -/
private def iterOpt (f : V → Option V) (y : V) : ℕ → Option V
  | 0 => some y
  | n + 1 => (iterOpt f y n).bind f

private lemma iterOpt_injective_aux {f : V → Option V}
    (hinj : ∀ u₁ u₂ v, f u₁ = some v → f u₂ = some v → u₁ = u₂)
    {y₁ y₂ : V} (hy₁ : ∀ u, f u ≠ some y₁) (hy₂ : ∀ u, f u ≠ some y₂) :
    ∀ {n₁ n₂ : ℕ} {v : V},
      iterOpt f y₁ n₁ = some v → iterOpt f y₂ n₂ = some v → y₁ = y₂ ∧ n₁ = n₂
  | 0, 0, _, h1, h2 => by
    simp only [iterOpt, Option.some.injEq] at h1 h2
    exact ⟨h1.trans h2.symm, rfl⟩
  | 0, _ + 1, _, h1, h2 => by
    simp only [iterOpt, Option.some.injEq] at h1
    subst h1
    simp only [iterOpt, Option.bind_eq_some_iff] at h2
    obtain ⟨u, _, hu⟩ := h2
    exact absurd hu (hy₁ u)
  | _ + 1, 0, _, h1, h2 => by
    simp only [iterOpt, Option.some.injEq] at h2
    subst h2
    simp only [iterOpt, Option.bind_eq_some_iff] at h1
    obtain ⟨u, _, hu⟩ := h1
    exact absurd hu (hy₂ u)
  | n₁ + 1, n₂ + 1, v, h1, h2 => by
    simp only [iterOpt, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨u₁, hu₁, hf₁⟩ := h1
    obtain ⟨u₂, hu₂, hf₂⟩ := h2
    have hu : u₁ = u₂ := hinj u₁ u₂ v hf₁ hf₂
    subst hu
    obtain ⟨hy, hn⟩ := iterOpt_injective_aux hinj hy₁ hy₂ hu₁ hu₂
    exact ⟨hy, congrArg Nat.succ hn⟩

private lemma exists_iterOpt_none [Finite V] {f : V → Option V}
    (hinj : ∀ u₁ u₂ v, f u₁ = some v → f u₂ = some v → u₁ = u₂)
    {y : V} (hy : ∀ u, f u ≠ some y) :
    ∃ n : ℕ, iterOpt f y n = none := by
  by_contra h
  push Not at h
  have hsome : ∀ n : ℕ, ∃ v : V, iterOpt f y n = some v := fun n ↦
    Option.ne_none_iff_exists'.mp (h n)
  choose g hg using hsome
  have hginj : Function.Injective g := fun n₁ n₂ hgn ↦
    (iterOpt_injective_aux hinj hy hy (hg n₁) (hgn ▸ hg n₂)).2
  have : Finite ℕ := Finite.of_injective g hginj
  exact not_finite ℕ

/-- The unique stopping time `r` where `iterOpt f y r = some w` and `f w = none`. -/
private lemma exists_orbit_terminal [Finite V] {f : V → Option V}
    (hinj : ∀ u₁ u₂ v, f u₁ = some v → f u₂ = some v → u₁ = u₂)
    {y : V} (hy : ∀ u, f u ≠ some y) :
    ∃ (r : ℕ) (w : V), iterOpt f y r = some w ∧ f w = none ∧
      ∀ t ≤ r, (iterOpt f y t).isSome := by
  classical
  have hex := exists_iterOpt_none hinj hy
  let k := Nat.find hex
  have hk : iterOpt f y k = none := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, iterOpt] at hk
    cases hk
  let r := k - 1
  have hr_lt : r < k := by omega
  have hr_ne : iterOpt f y r ≠ none := Nat.find_min hex hr_lt
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hr_ne
  refine ⟨r, w, hw, ?_, ?_⟩
  · have hstep : iterOpt f y (r + 1) = none := by
      have : r + 1 = k := by omega
      rwa [this]
    simpa [iterOpt, hw] using hstep
  · intro t ht
    have ht_lt : t < k := by omega
    exact Option.isSome_iff_ne_none.mpr (Nat.find_min hex ht_lt)

/-- Orbit data for a partial injection `f` on a finite type `V` starting from a set `A`
disjoint from the image of `f`. -/
private lemma orbit_telescoping [Finite V] {f : V → Option V}
    (hinj : ∀ u₁ u₂ v, f u₁ = some v → f u₂ = some v → u₁ = u₂)
    {A : Set V} (hA : ∀ y ∈ A, ∀ u, f u ≠ some y) :
    ∃ (term : ∀ y, y ∈ A → V) (inSrc inTgt : Set V),
      (∀ y hy, f (term y hy) = none) ∧
      (∀ y hy, term y hy ∈ A ∨ term y hy ∈ inTgt) ∧
      (∀ y₁ hy₁ y₂ hy₂, term y₁ hy₁ = term y₂ hy₂ → y₁ = y₂) ∧
      (∀ u ∈ inSrc, ∃ v, f u = some v ∧ v ∈ inTgt) ∧
      (∀ v ∈ inTgt, ∃ u ∈ inSrc, f u = some v) ∧
      (∀ v, v ∈ A → v ∉ inTgt) ∧
      (∀ v, (∃ y hy, v = term y hy) → v ∉ inSrc) ∧
      (∀ v, (v ∈ A ∨ v ∈ inTgt) ↔ ((∃ y hy, v = term y hy) ∨ v ∈ inSrc)) := by
  have hex : ∀ y (hy : y ∈ A), ∃ (r : ℕ) (w : V),
      iterOpt f y r = some w ∧ f w = none ∧ ∀ t ≤ r, (iterOpt f y t).isSome :=
    fun y hy ↦ exists_orbit_terminal hinj (hA y hy)
  let r : ∀ y, y ∈ A → ℕ := fun y hy ↦ (hex y hy).choose
  let term : ∀ y, y ∈ A → V := fun y hy ↦ (hex y hy).choose_spec.choose
  have hterm_eq : ∀ y hy, iterOpt f y (r y hy) = some (term y hy) :=
    fun y hy ↦ (hex y hy).choose_spec.choose_spec.1
  have hterm_none : ∀ y hy, f (term y hy) = none :=
    fun y hy ↦ (hex y hy).choose_spec.choose_spec.2.1
  have hsome : ∀ y hy t, t ≤ r y hy → (iterOpt f y t).isSome :=
    fun y hy ↦ (hex y hy).choose_spec.choose_spec.2.2
  let inSrc : Set V := {u | ∃ y hy t, t < r y hy ∧ iterOpt f y t = some u}
  let inTgt : Set V := {v | ∃ y hy t, t < r y hy ∧ iterOpt f y (t + 1) = some v}
  refine ⟨term, inSrc, inTgt, hterm_none, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    cases hr : r y hy with
    | zero =>
      left
      have := hterm_eq y hy
      rw [hr, iterOpt, Option.some.injEq] at this
      exact this ▸ hy
    | succ s =>
      right
      refine ⟨y, hy, s, by omega, ?_⟩
      simpa [hr] using hterm_eq y hy
  · intro y₁ hy₁ y₂ hy₂ heq
    exact (iterOpt_injective_aux hinj (hA y₁ hy₁) (hA y₂ hy₂)
      (hterm_eq y₁ hy₁) (heq ▸ hterm_eq y₂ hy₂)).1
  · rintro u ⟨y, hy, t, ht, hu⟩
    have hnext := hsome y hy (t + 1) (by omega)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hnext
    refine ⟨v, ?_, y, hy, t, ht, hv⟩
    simpa [iterOpt, hu] using hv
  · rintro v ⟨y, hy, t, ht, hv⟩
    simp only [iterOpt, Option.bind_eq_some_iff] at hv
    obtain ⟨u, hu, hfu⟩ := hv
    exact ⟨u, ⟨y, hy, t, ht, hu⟩, hfu⟩
  · rintro v hv ⟨y, hy, t, _, hvt⟩
    simp only [iterOpt, Option.bind_eq_some_iff] at hvt
    obtain ⟨u, _, hfu⟩ := hvt
    exact hA v hv u hfu
  · rintro v ⟨y, hy, rfl⟩ ⟨y', hy', t, ht, hvt⟩
    have hnext := hsome y' hy' (t + 1) (by omega)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hnext
    have hfw : f (term y hy) = some w := by simpa [iterOpt, hvt] using hw
    rw [hterm_none y hy] at hfw
    cases hfw
  · intro v
    constructor
    · rintro (hvA | ⟨y, hy, t, ht, hvt⟩)
      · cases hr : r v hvA with
        | zero =>
          left
          refine ⟨v, hvA, ?_⟩
          have := hterm_eq v hvA
          rw [hr, iterOpt, Option.some.injEq] at this
          exact this
        | succ s =>
          right
          exact ⟨v, hvA, 0, by omega, rfl⟩
      · by_cases hlast : t + 1 = r y hy
        · left
          refine ⟨y, hy, ?_⟩
          have := hterm_eq y hy
          rw [← hlast, hvt, Option.some.injEq] at this
          exact this
        · right
          exact ⟨y, hy, t + 1, by omega, hvt⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, t, ht, hvt⟩)
      · cases hr : r y hy with
        | zero =>
          left
          have := hterm_eq y hy
          rw [hr, iterOpt, Option.some.injEq] at this
          exact this ▸ hy
        | succ s =>
          right
          refine ⟨y, hy, s, by omega, ?_⟩
          simpa [hr] using hterm_eq y hy
      · cases t with
        | zero =>
          left
          simp only [iterOpt, Option.some.injEq] at hvt
          exact hvt ▸ hy
        | succ s =>
          right
          exact ⟨y, hy, s, by omega, hvt⟩

end PartialInjectionOrbits

section SimultaneousHalfFlip

variable {V : Type*}

/-- **Simultaneous Half-Flip Lemma**: given a pairwise edge-disjoint family `parts` of paths and
cycles in a subgraph `G' ≤ G` and a set `A` of neighbors of `x` in `G` whose edges `s(x, y)` are
uncovered by `parts`, we can simultaneously flip disjoint chains of halves of paths containing `x`
internally, producing a new pairwise edge-disjoint family `flipped` in `G` and an injective
terminal map `term : A → V \ {x}` such that:
1. All parts not containing `x` internally are unchanged (lifted to `G`).
2. Each `term y` is not an endpoint of any path in `parts` containing `x` internally, and lies in
   `A` or is adjacent to `x` in some part of `parts`.
3. Every non-`x`-incident edge keeps its exact owner; the `x`-incident edges of `flipped` are
   precisely `({x-edges of parts} ∪ {s(x, y) | y ∈ A}) \ {s(x, term y) | y ∈ A}`.
4. Endpoint counts change by moving one endpoint from each orbit source to its orbit target. -/
theorem simultaneous_half_flip [Finite V] [DecidableEq V] {G' G : SimpleGraph V}
    (hle : G' ≤ G) (x : V) {k : ℕ} (parts : Fin k → ListPart G')
    (hdisj : Pairwise (fun i j ↦ Disjoint (parts i).edgeSet (parts j).edgeSet))
    {A : Set V} (hA_adj : ∀ y ∈ A, G.Adj x y)
    (hA_uncov : ∀ y ∈ A, ∀ i : Fin k, s(x, y) ∉ (parts i).edgeSet) :
    ∃ (flipped : Fin k → ListPart G) (term : ∀ y, y ∈ A → V) (inSrc inTgt : Set V),
      Pairwise (fun i j ↦ Disjoint (flipped i).edgeSet (flipped j).edgeSet) ∧
      (∀ i, (∀ p, parts i = .inl p → ¬isInternal p x) → flipped i = (parts i).mapLe hle) ∧
      (∀ i p, parts i = .inl p → ∃ p', flipped i = .inl p') ∧
      (∀ y hy, term y hy ≠ x ∧ G.Adj x (term y hy) ∧
        (term y hy ∈ A ∨ ∃ i : Fin k, s(x, term y hy) ∈ (parts i).edgeSet)) ∧
      (∀ y₁ hy₁ y₂ hy₂, term y₁ hy₁ = term y₂ hy₂ → y₁ = y₂) ∧
      (∀ y hy i (p : ListPath G'), parts i = .inl p → isInternal p x →
        term y hy ≠ p.head ∧ term y hy ≠ p.last) ∧
      (∀ i e, x ∉ e → (e ∈ (flipped i).edgeSet ↔ e ∈ (parts i).edgeSet)) ∧
      (∀ v, (∃ i, s(x, v) ∈ (flipped i).edgeSet) ↔
        ((∃ i, s(x, v) ∈ (parts i).edgeSet) ∨ v ∈ A) ∧ ¬(∃ y hy, v = term y hy)) ∧
      (∀ v, v ∈ A → v ∉ inTgt) ∧
      (∀ v, (∃ y hy, v = term y hy) → v ∉ inSrc) ∧
      (∀ v, (v ∈ A ∨ v ∈ inTgt) ↔ ((∃ y hy, v = term y hy) ∨ v ∈ inSrc)) ∧
      (∀ [DecidablePred (· ∈ inSrc)] [DecidablePred (· ∈ inTgt)] (v : V),
        (∑ i : Fin k, (flipped i).endAt v) + (if v ∈ inSrc then 1 else 0) =
        (∑ i : Fin k, (parts i).endAt v) + (if v ∈ inTgt then 1 else 0)) := by
  classical
  -- Step 1: Canonical internal split for every path containing x internally.
  let isIntIdx (i : Fin k) : Prop := ∃ p, parts i = .inl p ∧ isInternal p x
  have hsplit : ∀ i, isIntIdx i →
      ∃ (p : ListPath G') (l r : List V),
        parts i = .inl p ∧ l ≠ [] ∧ r ≠ [] ∧ p.verts = l ++ x :: r := by
    rintro i ⟨p, hpi, hint⟩
    obtain ⟨l, r, hl, hr, hlr⟩ := p.split_internal hint
    exact ⟨p, l, r, hpi, hl, hr, hlr⟩
  -- Helper extractors on active half indices (i, side) with side = false (left), true (right).
  let halfData (i : Fin k) (hi : isIntIdx i) :=
    let p := (hsplit i hi).choose
    let l := (hsplit i hi).choose_spec.choose
    let r := (hsplit i hi).choose_spec.choose_spec.choose
    let hspec := (hsplit i hi).choose_spec.choose_spec.choose_spec
    PProd.mk p (PProd.mk l (PProd.mk r (PProd.mk hspec.1
      (PProd.mk hspec.2.1 (PProd.mk hspec.2.2.1 hspec.2.2.2)))))
  let sideList (i : Fin k) (hi : isIntIdx i) (b : Bool) : List V :=
    if b then (halfData i hi).2.2.1 else (halfData i hi).2.1
  have hsideNe : ∀ i hi b, sideList i hi b ≠ [] := fun i hi b ↦ by
    cases b
    · exact (halfData i hi).2.2.2.2.1
    · exact (halfData i hi).2.2.2.2.2.1
  let halfOuter (i : Fin k) (hi : isIntIdx i) (b : Bool) : V :=
    if b then (halfData i hi).2.2.1.getLast (halfData i hi).2.2.2.2.2.1
    else (halfData i hi).2.1.head (halfData i hi).2.2.2.2.1
  let halfInner (i : Fin k) (hi : isIntIdx i) (b : Bool) : V :=
    if b then (halfData i hi).2.2.1.head (halfData i hi).2.2.2.2.2.1
    else (halfData i hi).2.1.getLast (halfData i hi).2.2.2.2.1
  have hpath_cons : ∀ (t : List V) (ht : t ≠ []),
      pathEdges (x :: t) = s(x, t.head ht) :: pathEdges t := fun t ht ↦ by
    cases t with
    | nil => exact absurd rfl ht
    | cons y s => rfl
  have houter_congr : ∀ {h₁ h₂ : Fin k × Bool} (ha₁ : isIntIdx h₁.1) (ha₂ : isIntIdx h₂.1),
      h₁ = h₂ → halfOuter h₁.1 ha₁ h₁.2 = halfOuter h₂.1 ha₂ h₂.2 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ha₁ ha₂ heq
    cases heq; rfl
  have hinner_congr : ∀ {h₁ h₂ : Fin k × Bool} (ha₁ : isIntIdx h₁.1) (ha₂ : isIntIdx h₂.1),
      h₁ = h₂ → halfInner h₁.1 ha₁ h₁.2 = halfInner h₂.1 ha₂ h₂.2 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ha₁ ha₂ heq
    cases heq; rfl
  have hside_congr : ∀ {h₁ h₂ : Fin k × Bool} (ha₁ : isIntIdx h₁.1) (ha₂ : isIntIdx h₂.1),
      h₁ = h₂ → (sideList h₁.1 ha₁ h₁.2).length = (sideList h₂.1 ha₂ h₂.2).length := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ha₁ ha₂ heq
    cases heq; rfl
  have houter_eq : ∀ i hi b,
      halfOuter i hi b =
        if b then (halfData i hi).1.last else (halfData i hi).1.head := by
    intro i hi b
    have hlr := (halfData i hi).2.2.2.2.2.2
    have hl := (halfData i hi).2.2.2.2.1
    have hr := (halfData i hi).2.2.2.2.2.1
    have hhd_eq : ∀ {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hlt_eq : ∀ {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by
      rintro _ _ _ _ rfl; rfl
    cases b
    · simp only [halfOuter, ListPath.head_eq, Bool.false_eq_true, ↓reduceIte]
      rw [hhd_eq (halfData i hi).1.ne_nil (List.append_ne_nil_of_left_ne_nil hl _) hlr,
        List.head_append_of_ne_nil hl]
    · simp only [halfOuter, ListPath.last_eq, ↓reduceIte]
      rw [hlt_eq (halfData i hi).1.ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x _)) hlr,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil x _), List.getLast_cons hr]
  have hinner_edge : ∀ i hi b, s(x, halfInner i hi b) ∈ (parts i).edgeSet := by
    intro i hi b
    have hpi := (halfData i hi).2.2.2.1
    have hl := (halfData i hi).2.2.2.2.1
    have hr := (halfData i hi).2.2.2.2.2.1
    have hlr := (halfData i hi).2.2.2.2.2.2
    rw [ListPart.mem_edgeSet, hpi]
    change s(x, halfInner i hi b) ∈ pathEdges (halfData i hi).1.verts
    rw [hlr, pathEdges_append_cons, pathEdges_append_singleton _ hl x]
    cases b
    · simp only [halfInner, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
      left; right; exact Sym2.eq_swap
    · simp only [halfInner, ↓reduceIte, List.mem_append]
      right
      rw [hpath_cons _ hr]
      exact List.mem_cons_self ..
  have hinner_ne_side : ∀ i hi, halfInner i hi false ≠ halfInner i hi true := by
    intro i hi heq
    have hlr := (halfData i hi).2.2.2.2.2.2
    have hnd := hlr ▸ (halfData i hi).1.nodup
    have hdisj_lr := (List.nodup_append.mp hnd).2.2
    have hmemL : halfInner i hi false ∈ (halfData i hi).2.1 :=
      List.getLast_mem (halfData i hi).2.2.2.2.1
    have hmemR : halfInner i hi true ∈ (halfData i hi).2.2.1 :=
      List.head_mem (halfData i hi).2.2.2.2.2.1
    exact hdisj_lr _ hmemL _ (List.mem_cons_of_mem x hmemR) heq
  -- Active halves: length ≥ 2 halves of internal paths at x.
  let isActive (h : Fin k × Bool) : Prop :=
    ∃ hi : isIntIdx h.1, 2 ≤ (sideList h.1 hi h.2).length
  have hinner_inj : ∀ h₁ h₂ (ha₁ : isActive h₁) (ha₂ : isActive h₂),
      halfInner h₁.1 ha₁.choose h₁.2 = halfInner h₂.1 ha₂.choose h₂.2 → h₁ = h₂ := by
    intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ha₁ ha₂ heq
    have he1 := hinner_edge i₁ ha₁.choose b₁
    have he2 := hinner_edge i₂ ha₂.choose b₂
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) he1 (heq ▸ he2)
    subst hi_eq
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd heq (hinner_ne_side i₁ ha₁.choose)
      · exact absurd heq.symm (hinner_ne_side i₁ ha₁.choose)
      · rfl
    rw [hb_eq]
  -- Partial injection f : V → Option V via choosing one active half per outer vertex.
  let hasActiveAt (u : V) : Prop :=
    ∃ (h : Fin k × Bool) (ha : isActive h), halfOuter h.1 ha.choose h.2 = u
  let chosenHalf (u : V) (hu : hasActiveAt u) : Fin k × Bool := hu.choose
  have hchosen_act : ∀ u hu, isActive (chosenHalf u hu) := fun u hu ↦ hu.choose_spec.choose
  have hchosen_out : ∀ u hu,
      halfOuter (chosenHalf u hu).1 (hchosen_act u hu).choose (chosenHalf u hu).2 = u :=
    fun u hu ↦ hu.choose_spec.choose_spec
  let f : V → Option V := fun u ↦
    if hu : hasActiveAt u then
      some (halfInner (chosenHalf u hu).1 (hchosen_act u hu).choose (chosenHalf u hu).2)
    else none
  have hf_inj : ∀ u₁ u₂ v, f u₁ = some v → f u₂ = some v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    simp only [f] at h1 h2
    split_ifs at h1 h2 with hu₁ hu₂
    · simp only [Option.some.injEq] at h1 h2
      have hch_eq := hinner_inj _ _ (hchosen_act u₁ hu₁) (hchosen_act u₂ hu₂) (h1.trans h2.symm)
      rw [← hchosen_out u₁ hu₁, ← hchosen_out u₂ hu₂]
      exact houter_congr (hchosen_act u₁ hu₁).choose (hchosen_act u₂ hu₂).choose hch_eq
  have hf_not_A : ∀ y ∈ A, ∀ u, f u ≠ some y := by
    intro y hy u hfu
    simp only [f] at hfu
    split_ifs at hfu with hu
    simp only [Option.some.injEq] at hfu
    exact hA_uncov y hy (chosenHalf u hu).1
      (hfu ▸ hinner_edge (chosenHalf u hu).1 (hchosen_act u hu).choose (chosenHalf u hu).2)
  -- Step 2: Apply orbit_telescoping to (f, A).
  obtain ⟨term, inSrc, inTgt, hterm_none, hterm_in, hterm_inj, hsrc_f, htgt_f,
    hA_disj_tgt, hterm_disj_src, htele⟩ := orbit_telescoping hf_inj hf_not_A
  -- Step 3: Flipped half predicate on (i, b).
  let isFlipped (h : Fin k × Bool) : Prop :=
    ∃ (u : V) (hu : u ∈ inSrc) (ha : hasActiveAt u), chosenHalf u ha = h
  have hflip_src_uniq : ∀ {u₁ u₂ : V} (ha₁ : hasActiveAt u₁) (ha₂ : hasActiveAt u₂),
      chosenHalf u₁ ha₁ = chosenHalf u₂ ha₂ → u₁ = u₂ := by
    intro u₁ u₂ ha₁ ha₂ heq
    rw [← hchosen_out u₁ ha₁, ← hchosen_out u₂ ha₂]
    exact houter_congr (hchosen_act u₁ ha₁).choose (hchosen_act u₂ ha₂).choose heq
  have hsrc_hasActive : ∀ u ∈ inSrc, hasActiveAt u := by
    intro u hu
    obtain ⟨v, hfv, _⟩ := hsrc_f u hu
    simp only [f] at hfv
    split_ifs at hfv with ha
    exact ha
  have hsrc_adj : ∀ u ∈ inSrc, G.Adj x u := by
    intro u hu
    rcases (htele u).mpr (Or.inr hu) with huA | huT
    · exact hA_adj u huA
    · obtain ⟨u', _, hfu'⟩ := htgt_f u huT
      simp only [f] at hfu'
      split_ifs at hfu' with ha'
      simp only [Option.some.injEq] at hfu'
      have hedge :=
        hinner_edge (chosenHalf u' ha').1 (hchosen_act u' ha').choose (chosenHalf u' ha').2
      rw [hfu'] at hedge
      exact hle ((parts _).edges_subset_edgeSet hedge)
  -- Step 4: Construct flipped parts.
  let flipped : Fin k → ListPart G := fun i ↦
    if hi : isIntIdx i then
      let bL := decide (isFlipped (i, false))
      let bR := decide (isFlipped (i, true))
      have hL : bL = true → G.Adj x ((halfData i hi).2.1.head (halfData i hi).2.2.2.2.1) := by
        intro hb
        obtain ⟨u, hu, ha, hch⟩ := of_decide_eq_true hb
        have hout : halfOuter i hi false = u :=
          (houter_congr (hchosen_act u ha).choose hi hch).symm.trans (hchosen_out u ha)
        have : (halfData i hi).2.1.head (halfData i hi).2.2.2.2.1 = u := by
          simpa [halfOuter] using hout
        rw [this]
        exact hsrc_adj u hu
      have hR : bR = true →
          G.Adj x ((halfData i hi).2.2.1.getLast (halfData i hi).2.2.2.2.2.1) := by
        intro hb
        obtain ⟨u, hu, ha, hch⟩ := of_decide_eq_true hb
        have hout : halfOuter i hi true = u :=
          (houter_congr (hchosen_act u ha).choose hi hch).symm.trans (hchosen_out u ha)
        have : (halfData i hi).2.2.1.getLast (halfData i hi).2.2.2.2.2.1 = u := by
          simpa [halfOuter] using hout
        rw [this]
        exact hsrc_adj u hu
      .inl (flipSplitPath hle (halfData i hi).2.2.2.2.1 (halfData i hi).2.2.2.2.2.1
        (halfData i hi).2.2.2.2.2.2 bL bR hL hR)
    else (parts i).mapLe hle
  -- Helper: exact membership of edges in flipped i when hi : isIntIdx i.
  have hflip_int_edges : ∀ i (hi : isIntIdx i) (e : Sym2 V),
      e ∈ (flipped i).edgeSet ↔
        e ∈ pathEdges (halfData i hi).2.1 ∨ e ∈ pathEdges (halfData i hi).2.2.1 ∨
        e = s(x, if isFlipped (i, false) then halfOuter i hi false else halfInner i hi false) ∨
        e = s(x, if isFlipped (i, true) then halfOuter i hi true else halfInner i hi true) := by
    intro i hi e
    simp only [flipped, hi, ↓reduceDIte, ListPart.mem_edgeSet, ListPart.edges_inl]
    rw [mem_edges_flipSplitPath]
    by_cases h1 : isFlipped (i, false) <;> by_cases h2 : isFlipped (i, true) <;>
      simp only [h1, h2, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
        halfOuter, halfInner] <;> rfl
  have hparts_int_edges : ∀ i (hi : isIntIdx i) (e : Sym2 V),
      e ∈ (parts i).edgeSet ↔
        e ∈ pathEdges (halfData i hi).2.1 ∨ e ∈ pathEdges (halfData i hi).2.2.1 ∨
        e = s(x, halfInner i hi false) ∨ e = s(x, halfInner i hi true) := by
    intro i hi e
    have hpi := (halfData i hi).2.2.2.1
    have hl := (halfData i hi).2.2.2.2.1
    have hr := (halfData i hi).2.2.2.2.2.1
    have hlr := (halfData i hi).2.2.2.2.2.2
    conv_lhs => rw [ListPart.mem_edgeSet, hpi]
    change e ∈ pathEdges (halfData i hi).1.verts ↔ _
    conv_lhs => rw [hlr, pathEdges_append_cons, pathEdges_append_singleton _ hl x, hpath_cons _ hr]
    simp only [List.mem_append, List.mem_cons, halfInner, Bool.false_eq_true, ↓reduceIte]
    rw [Sym2.eq_swap (a := (halfData i hi).2.1.getLast hl) (b := x)]
    tauto
  have hnotx_lr : ∀ i (hi : isIntIdx i) e,
      e ∈ pathEdges (halfData i hi).2.1 ∨ e ∈ pathEdges (halfData i hi).2.2.1 → x ∉ e := by
    intro i hi e he hxe
    have hlr := (halfData i hi).2.2.2.2.2.2
    have hnd := hlr ▸ (halfData i hi).1.nodup
    rcases he with he | he
    · exact (List.nodup_append.mp hnd).2.2 x (mem_of_mem_pathEdges he hxe) x
        (List.mem_cons_self ..) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (mem_of_mem_pathEdges he hxe)
  -- Non-x edges are preserved per index.
  have hnonx : ∀ i e, x ∉ e → (e ∈ (flipped i).edgeSet ↔ e ∈ (parts i).edgeSet) := by
    intro i e hxe
    by_cases hi : isIntIdx i
    · rw [hflip_int_edges i hi e, hparts_int_edges i hi e]
      have hne1 : ∀ v, e ≠ s(x, v) := fun v h ↦ hxe (h ▸ Sym2.mem_iff.mpr (Or.inl rfl))
      simp [hne1]
    · simp [flipped, hi, ListPart.mapLe_edgeSet]
  -- Characterize x-incident edges of flipped i.
  have hflip_is_inner_or_outer : ∀ i (hi : isIntIdx i) b,
      isFlipped (i, b) →
        halfOuter i hi b ∈ inSrc ∧ halfInner i hi b ∈ inTgt ∧
        f (halfOuter i hi b) = some (halfInner i hi b) := by
    intro i hi b ⟨u, hu, ha, hch⟩
    have hout : halfOuter i hi b = u :=
      (houter_congr (hchosen_act u ha).choose hi hch).symm.trans (hchosen_out u ha)
    have hfu : f u = some (halfInner i hi b) := by
      simp only [f, ha, ↓reduceDIte]
      exact congrArg some (hinner_congr (hchosen_act u ha).choose hi hch)
    obtain ⟨v, hfv, hvt⟩ := hsrc_f u hu
    have hv_eq : v = halfInner i hi b := Option.some.inj (hfv.symm.trans hfu)
    exact ⟨hout ▸ hu, hv_eq ▸ hvt, hout ▸ hfu⟩
  -- For any i, characterize when s(x, v) ∈ (flipped i).edgeSet.
  have hx_mem_flip : ∀ i v, s(x, v) ∈ (flipped i).edgeSet ↔
      (∃ (hi : isIntIdx i) (b : Bool),
        (isFlipped (i, b) ∧ halfOuter i hi b = v) ∨
        (¬isFlipped (i, b) ∧ halfInner i hi b = v)) ∨
      (¬isIntIdx i ∧ s(x, v) ∈ (parts i).edgeSet) := by
    intro i v
    by_cases hi : isIntIdx i
    · rw [hflip_int_edges i hi s(x, v)]
      have hnotl : s(x, v) ∉ pathEdges (halfData i hi).2.1 :=
        fun h ↦ hnotx_lr i hi _ (Or.inl h) (Sym2.mem_iff.mpr (Or.inl rfl))
      have hnotr : s(x, v) ∉ pathEdges (halfData i hi).2.2.1 :=
        fun h ↦ hnotx_lr i hi _ (Or.inr h) (Sym2.mem_iff.mpr (Or.inl rfl))
      have hnot_hi : ¬(¬isIntIdx i ∧ s(x, v) ∈ (parts i).edgeSet) := fun h ↦ h.1 hi
      simp only [hnotl, hnotr, false_or, hnot_hi, or_false]
      constructor
      · rintro (heq | heq)
        · have hv := (Sym2.congr_right.mp heq).symm
          refine ⟨hi, false, ?_⟩
          by_cases hf : isFlipped (i, false)
          · left; exact ⟨hf, by simpa [hf] using hv⟩
          · right; exact ⟨hf, by simpa [hf] using hv⟩
        · have hv := (Sym2.congr_right.mp heq).symm
          refine ⟨hi, true, ?_⟩
          by_cases hf : isFlipped (i, true)
          · left; exact ⟨hf, by simpa [hf] using hv⟩
          · right; exact ⟨hf, by simpa [hf] using hv⟩
      · rintro ⟨_, b, ⟨hf, hv⟩ | ⟨hf, hv⟩⟩
        · cases b
          · left; simp [hf, hv]
          · right; simp [hf, hv]
        · cases b
          · left; simp [hf, hv]
          · right; simp [hf, hv]
    · simp [flipped, hi, ListPart.mapLe_edgeSet]
  -- Helper: if v ∈ inTgt, then the unique part containing s(x, v) in parts is a flipped half!
  have htgt_is_flipped : ∀ v ∈ inTgt,
      ∃ (i : Fin k) (hi : isIntIdx i) (b : Bool),
        isFlipped (i, b) ∧ halfInner i hi b = v := by
    intro v hv
    obtain ⟨u, hu, hfu⟩ := htgt_f v hv
    have ha := hsrc_hasActive u hu
    simp only [f, ha, ↓reduceDIte, Option.some.injEq] at hfu
    exact ⟨(chosenHalf u ha).1, (hchosen_act u ha).choose, (chosenHalf u ha).2,
      ⟨u, hu, ha, rfl⟩, hfu⟩
  -- Helper: if v ∈ inSrc, then there is a unique flipped half with outer = v.
  have hsrc_is_flipped : ∀ v ∈ inSrc,
      ∃ (i : Fin k) (hi : isIntIdx i) (b : Bool),
        isFlipped (i, b) ∧ halfOuter i hi b = v := by
    intro v hv
    have ha := hsrc_hasActive v hv
    exact ⟨(chosenHalf v ha).1, (hchosen_act v ha).choose, (chosenHalf v ha).2,
      ⟨v, hv, ha, rfl⟩, hchosen_out v ha⟩
  -- Helper: any unflipped x-edge s(x, v) in flipped has v ∉ inTgt and v ∉ A.
  have hunflipped_not_tgt : ∀ i v,
      ((∃ (hi : isIntIdx i) (b : Bool), ¬isFlipped (i, b) ∧ halfInner i hi b = v) ∨
       (¬isIntIdx i ∧ s(x, v) ∈ (parts i).edgeSet)) →
      v ∉ inTgt ∧ v ∉ A := by
    intro i v h
    have hmem : s(x, v) ∈ (parts i).edgeSet := by
      rcases h with ⟨hi, b, _, rfl⟩ | ⟨_, hm⟩
      · exact hinner_edge i hi b
      · exact hm
    refine ⟨?_, fun hvA ↦ hA_uncov v hvA i hmem⟩
    intro hvT
    obtain ⟨i', hi', b', hfl', hin'⟩ := htgt_is_flipped v hvT
    have hmem' : s(x, v) ∈ (parts i').edgeSet := hin' ▸ hinner_edge i' hi' b'
    have hii' : i = i' := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hmem hmem'
    subst hii'
    rcases h with ⟨hi, b, hnf, hin⟩ | ⟨hni, _⟩
    · have hbb' : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact absurd (hin.trans hin'.symm) (hinner_ne_side i hi)
        · exact absurd (hin'.trans hin.symm) (hinner_ne_side i hi)
        · rfl
      exact hnf (hbb' ▸ hfl')
    · exact hni hi'
  -- Step 5: Pairwise edge-disjointness of flipped.
  have hflip_disj : Pairwise (fun i j ↦ Disjoint (flipped i).edgeSet (flipped j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    by_cases hxe : x ∈ e
    · obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      rw [hx_mem_flip] at hei hej
      -- Split on whether each comes from a flipped half (v ∈ inSrc) or unflipped edge (v ∉ inSrc)
      rcases hei with ⟨hi, b, ⟨hfi, hoi⟩ | ⟨hnfi, hini⟩⟩ | ⟨hni, hmi⟩
      · have hv_src : v ∈ inSrc := hoi ▸ (hflip_is_inner_or_outer i hi b hfi).1
        have hv_At : v ∈ A ∨ v ∈ inTgt := (htele v).mpr (Or.inr hv_src)
        rcases hej with ⟨hj, b', ⟨hfj, hoj⟩ | ⟨hnfj, hinj⟩⟩ | ⟨hnj, hmj⟩
        · obtain ⟨u₁, _, ha₁, hch₁⟩ := hfi
          obtain ⟨u₂, _, ha₂, hch₂⟩ := hfj
          have hu1 : u₁ = v := (hchosen_out u₁ ha₁).symm.trans
            ((houter_congr (hchosen_act u₁ ha₁).choose hi hch₁).trans hoi)
          have hu2 : u₂ = v := (hchosen_out u₂ ha₂).symm.trans
            ((houter_congr (hchosen_act u₂ ha₂).choose hj hch₂).trans hoj)
          have hch_eq : (i, b) = (j, b') := by
            rw [← hch₁, ← hch₂]; subst hu1; subst hu2; rfl
          exact hij (congrArg Prod.fst hch_eq)
        · have ⟨hnt, hnA⟩ := hunflipped_not_tgt j v (Or.inl ⟨hj, b', hnfj, hinj⟩)
          exact hv_At.elim hnA hnt
        · have ⟨hnt, hnA⟩ := hunflipped_not_tgt j v (Or.inr ⟨hnj, hmj⟩)
          exact hv_At.elim hnA hnt
      · have hmi : s(x, v) ∈ (parts i).edgeSet := hini ▸ hinner_edge i hi b
        have ⟨hnt, hnA⟩ := hunflipped_not_tgt i v (Or.inl ⟨hi, b, hnfi, hini⟩)
        rcases hej with ⟨hj, b', ⟨hfj, hoj⟩ | ⟨hnfj, hinj⟩⟩ | ⟨hnj, hmj⟩
        · have hv_src : v ∈ inSrc := hoj ▸ (hflip_is_inner_or_outer j hj b' hfj).1
          exact ((htele v).mpr (Or.inr hv_src)).elim hnA hnt
        · exact Set.disjoint_left.mp (hdisj hij) hmi (hinj ▸ hinner_edge j hj b')
        · exact Set.disjoint_left.mp (hdisj hij) hmi hmj
      · have ⟨hnt, hnA⟩ := hunflipped_not_tgt i v (Or.inr ⟨hni, hmi⟩)
        rcases hej with ⟨hj, b', ⟨hfj, hoj⟩ | ⟨hnfj, hinj⟩⟩ | ⟨hnj, hmj⟩
        · have hv_src : v ∈ inSrc := hoj ▸ (hflip_is_inner_or_outer j hj b' hfj).1
          exact ((htele v).mpr (Or.inr hv_src)).elim hnA hnt
        · exact Set.disjoint_left.mp (hdisj hij) hmi (hinj ▸ hinner_edge j hj b')
        · exact Set.disjoint_left.mp (hdisj hij) hmi hmj
    · rw [hnonx i e hxe] at hei
      rw [hnonx j e hxe] at hej
      exact Set.disjoint_left.mp (hdisj hij) hei hej
  -- Step 6: Prove all remaining properties and package the existential!
  refine ⟨flipped, term, inSrc, inTgt, hflip_disj, ?_, ?_, ?_, hterm_inj, ?_, hnonx, ?_,
    hA_disj_tgt, hterm_disj_src, htele, ?_⟩
  · -- Untouched parts
    intro i hnot
    have hni : ¬isIntIdx i := fun ⟨p, hpi, hint⟩ ↦ hnot p hpi hint
    simp [flipped, hni]
  · -- Paths remain paths
    intro i p hpi
    by_cases hi : isIntIdx i
    · simp only [flipped, hi, ↓reduceDIte]
      exact ⟨_, rfl⟩
    · exact ⟨p.mapLe hle, by simp [flipped, hi, hpi, ListPart.mapLe_inl]⟩
  · -- Properties of term y hy
    intro y hy
    rcases hterm_in y hy with hwA | hwT
    · have hadj := hA_adj _ hwA
      exact ⟨(G.ne_of_adj hadj).symm, hadj, Or.inl hwA⟩
    · obtain ⟨i, hi, b, _, hin⟩ := htgt_is_flipped _ hwT
      have hmem : s(x, term y hy) ∈ (parts i).edgeSet := hin ▸ hinner_edge i hi b
      have hadj : G.Adj x (term y hy) := hle ((parts i).edges_subset_edgeSet hmem)
      exact ⟨(G.ne_of_adj hadj).symm, hadj, Or.inr ⟨i, hmem⟩⟩
  · -- term y hy is NOT an endpoint of any path in parts containing x internally
    intro y hy i p hpi hint
    have hi : isIntIdx i := ⟨p, hpi, hint⟩
    have hp_eq : (halfData i hi).1 = p := Sum.inl.inj ((halfData i hi).2.2.2.1.symm.trans hpi)
    have hnot_side : ∀ b : Bool, term y hy ≠ halfOuter i hi b := by
      intro b heq
      by_cases hlen : 2 ≤ (sideList i hi b).length
      · have ha : hasActiveAt (term y hy) := ⟨(i, b), ⟨hi, hlen⟩, heq.symm⟩
        have hfn := hterm_none y hy
        simp [f, ha] at hfn
      · -- Length-1 half: outer = inner, so s(x, term y hy) = s(x, halfInner i hi b)
        have hlen1 : (sideList i hi b).length = 1 := by
          have hpos := List.length_pos_of_ne_nil (hsideNe i hi b)
          omega
        have hoi : halfOuter i hi b = halfInner i hi b := by
          cases b
          · simp only [sideList, Bool.false_eq_true, ↓reduceIte] at hlen1
            cases hlv : (halfData i hi).2.1 with
            | nil => simp [hlv] at hlen1
            | cons a t =>
              cases t with
              | nil => simp [halfOuter, halfInner, hlv]
              | cons _ _ => simp [hlv] at hlen1
          · simp only [sideList, ↓reduceIte] at hlen1
            cases hrv : (halfData i hi).2.2.1 with
            | nil => simp [hrv] at hlen1
            | cons a t =>
              cases t with
              | nil => simp [halfOuter, halfInner, hrv]
              | cons _ _ => simp [hrv] at hlen1
        have hmem_l1 : s(x, term y hy) ∈ (parts i).edgeSet :=
          (heq.trans hoi) ▸ hinner_edge i hi b
        rcases hterm_in y hy with hwA | hwT
        · exact hA_uncov _ hwA i hmem_l1
        · obtain ⟨i', hi', b', hfl', hin'⟩ := htgt_is_flipped _ hwT
          obtain ⟨u, _, ha', hch'⟩ := hfl'
          have hlen2 : 2 ≤ (sideList i' hi' b').length := by
            have hact := (hchosen_act u ha').choose_spec
            rwa [hside_congr (hchosen_act u ha').choose hi' hch'] at hact
          have hmem2 : s(x, term y hy) ∈ (parts i').edgeSet := hin' ▸ hinner_edge i' hi' b'
          have hii' : i = i' := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) hmem_l1 hmem2
          subst hii'
          have hbb' : b = b' := by
            cases b <;> cases b'
            · rfl
            · exact absurd ((heq.trans hoi).symm.trans hin'.symm) (hinner_ne_side i hi)
            · exact absurd (hin'.trans (heq.trans hoi)) (hinner_ne_side i hi)
            · rfl
          subst hbb'
          omega
    constructor
    · simpa [houter_eq i hi false, hp_eq] using hnot_side false
    · simpa [houter_eq i hi true, hp_eq] using hnot_side true
  · -- x-incident edge coverage of flipped
    intro v
    constructor
    · rintro ⟨i, hmem⟩
      rw [hx_mem_flip] at hmem
      rcases hmem with ⟨hi, b, ⟨hfl, hout⟩ | ⟨hnf, hin⟩⟩ | ⟨hni, hmp⟩
      · have hv_src : v ∈ inSrc := hout ▸ (hflip_is_inner_or_outer i hi b hfl).1
        refine ⟨?_, fun ht ↦ hterm_disj_src v ht hv_src⟩
        rcases (htele v).mpr (Or.inr hv_src) with hvA | hvT
        · exact Or.inr hvA
        · obtain ⟨i', hi', b', _, hin'⟩ := htgt_is_flipped v hvT
          exact Or.inl ⟨i', hin' ▸ hinner_edge i' hi' b'⟩
      · have ⟨hnt, hnA⟩ := hunflipped_not_tgt i v (Or.inl ⟨hi, b, hnf, hin⟩)
        refine ⟨Or.inl ⟨i, hin ▸ hinner_edge i hi b⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        exact (hterm_in y hy).elim hnA hnt
      · have ⟨hnt, hnA⟩ := hunflipped_not_tgt i v (Or.inr ⟨hni, hmp⟩)
        refine ⟨Or.inl ⟨i, hmp⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        exact (hterm_in y hy).elim hnA hnt
    · rintro ⟨hcov, hnot_term⟩
      by_cases hv_src : v ∈ inSrc
      · obtain ⟨i, hi, b, hfl, hout⟩ := hsrc_is_flipped v hv_src
        exact ⟨i, (hx_mem_flip i v).mpr (Or.inl ⟨hi, b, Or.inl ⟨hfl, hout⟩⟩)⟩
      · have hnot_At : ¬(v ∈ A ∨ v ∈ inTgt) := by
          rw [htele]
          exact not_or.mpr ⟨hnot_term, hv_src⟩
        have hv_notA : v ∉ A := fun h ↦ hnot_At (Or.inl h)
        have hv_notT : v ∉ inTgt := fun h ↦ hnot_At (Or.inr h)
        obtain ⟨i, hmi⟩ := hcov.resolve_right hv_notA
        refine ⟨i, (hx_mem_flip i v).mpr ?_⟩
        by_cases hi : isIntIdx i
        · left
          rw [hparts_int_edges i hi s(x, v)] at hmi
          have hnotl : s(x, v) ∉ pathEdges (halfData i hi).2.1 :=
            fun h ↦ hnotx_lr i hi _ (Or.inl h) (Sym2.mem_iff.mpr (Or.inl rfl))
          have hnotr : s(x, v) ∉ pathEdges (halfData i hi).2.2.1 :=
            fun h ↦ hnotx_lr i hi _ (Or.inr h) (Sym2.mem_iff.mpr (Or.inl rfl))
          simp only [hnotl, hnotr, false_or] at hmi
          rcases hmi with heq | heq
          · have hv_eq : halfInner i hi false = v := (Sym2.congr_right.mp heq).symm
            refine ⟨hi, false, Or.inr ⟨?_, hv_eq⟩⟩
            intro hfl
            exact hv_notT (hv_eq ▸ (hflip_is_inner_or_outer i hi false hfl).2.1)
          · have hv_eq : halfInner i hi true = v := (Sym2.congr_right.mp heq).symm
            refine ⟨hi, true, Or.inr ⟨?_, hv_eq⟩⟩
            intro hfl
            exact hv_notT (hv_eq ▸ (hflip_is_inner_or_outer i hi true hfl).2.1)
        · exact Or.inr ⟨hi, hmi⟩
  · -- Endpoint-count accounting
    intro dSrc dTgt v
    -- Compute each half's contribution to endAt before and after flipping
    have hend_part : ∀ i : Fin k,
        (flipped i).endAt v +
          (if ∃ hi : isIntIdx i, isFlipped (i, false) ∧ halfOuter i hi false = v then 1 else 0) +
          (if ∃ hi : isIntIdx i, isFlipped (i, true) ∧ halfOuter i hi true = v then 1 else 0) =
        (parts i).endAt v +
          (if ∃ hi : isIntIdx i, isFlipped (i, false) ∧ halfInner i hi false = v then 1 else 0) +
          (if ∃ hi : isIntIdx i, isFlipped (i, true) ∧ halfInner i hi true = v then 1 else 0) := by
      intro i
      by_cases hi : isIntIdx i
      · have hpi := (halfData i hi).2.2.2.1
        have hhd_old : (halfData i hi).1.head = halfOuter i hi false :=
          (houter_eq i hi false).symm
        have hlt_old : (halfData i hi).1.last = halfOuter i hi true :=
          (houter_eq i hi true).symm
        have hpart_end : (parts i).endAt v =
            (if v = halfOuter i hi false then 1 else 0) +
            (if v = halfOuter i hi true then 1 else 0) := by
          rw [hpi]
          change (if v = (halfData i hi).1.head then 1 else 0) +
            (if v = (halfData i hi).1.last then 1 else 0) = _
          rw [hhd_old, hlt_old]
        have hflip_end : (flipped i).endAt v =
            (if v = (if isFlipped (i, false) then halfInner i hi false else halfOuter i hi false)
              then 1 else 0) +
            (if v = (if isFlipped (i, true) then halfInner i hi true else halfOuter i hi true)
              then 1 else 0) := by
          simp only [flipped, hi, ↓reduceDIte, ListPart.endAt_inl, flipSplitPath_head,
            flipSplitPath_last]
          by_cases h1 : isFlipped (i, false) <;> by_cases h2 : isFlipped (i, true) <;>
            simp only [h1, h2, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
              halfOuter, halfInner] <;>
            congr 1
        rw [hpart_end, hflip_end]
        have hside : ∀ b : Bool,
            (if v = (if isFlipped (i, b) then halfInner i hi b else halfOuter i hi b)
              then 1 else 0) +
              (if ∃ hi : isIntIdx i, isFlipped (i, b) ∧ halfOuter i hi b = v then 1 else 0) =
            (if v = halfOuter i hi b then 1 else 0) +
              (if ∃ hi : isIntIdx i, isFlipped (i, b) ∧ halfInner i hi b = v then 1 else 0) := by
          intro b
          by_cases hfl : isFlipped (i, b)
          · have he1 : (∃ hi' : isIntIdx i, isFlipped (i, b) ∧ halfOuter i hi' b = v) ↔
                v = halfOuter i hi b :=
              ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hi, hfl, h.symm⟩⟩
            have he2 : (∃ hi' : isIntIdx i, isFlipped (i, b) ∧ halfInner i hi' b = v) ↔
                v = halfInner i hi b :=
              ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hi, hfl, h.symm⟩⟩
            simp only [he1, he2]
            simp only [hfl, ↓reduceIte]
            omega
          · simp [hfl]
        have hF := hside false
        have hT := hside true
        omega
      · have hfeq : (flipped i).endAt v = (parts i).endAt v := by
          simp only [flipped, hi, ↓reduceDIte]
          cases parts i <;> rfl
        simp [hi, hfeq]
    have hsum_all :=
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl (fun i _ ↦ hend_part i)
    simp only [Finset.sum_add_distrib] at hsum_all
    -- Sum of source-indicators over (i, b) equals (if v ∈ inSrc then 1 else 0)
    have hsum_src :
        (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, false) ∧ halfOuter i hi false = v
          then 1 else 0) +
        (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, true) ∧ halfOuter i hi true = v
          then 1 else 0) =
        @ite ℕ (v ∈ inSrc) (dSrc v) 1 0 := by
      have hpair :
          (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, false) ∧ halfOuter i hi false = v
            then 1 else 0) +
          (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, true) ∧ halfOuter i hi true = v
            then 1 else 0) =
          ∑ h : Fin k × Bool,
            if ∃ hi : isIntIdx h.1, isFlipped h ∧ halfOuter h.1 hi h.2 = v then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        rw [Finset.sum_add_distrib, add_comm]
      rw [hpair]
      by_cases hv : v ∈ inSrc
      · simp only [hv, ↓reduceIte]
        obtain ⟨i₀, hi₀, b₀, hfl₀, ho₀⟩ := hsrc_is_flipped v hv
        rw [Finset.sum_eq_single (i₀, b₀)]
        · simp [hi₀, hfl₀, ho₀]
        · rintro ⟨i, b⟩ _ hne
          have hnot : ¬∃ hi : isIntIdx i, isFlipped (i, b) ∧ halfOuter i hi b = v := by
            rintro ⟨hi, hfl, ho⟩
            obtain ⟨u₁, _, ha₁, hch₁⟩ := hfl₀
            obtain ⟨u₂, _, ha₂, hch₂⟩ := hfl
            have hu1 : u₁ = v := (hchosen_out u₁ ha₁).symm.trans
              ((houter_congr (hchosen_act u₁ ha₁).choose hi₀ hch₁).trans ho₀)
            have hu2 : u₂ = v := (hchosen_out u₂ ha₂).symm.trans
              ((houter_congr (hchosen_act u₂ ha₂).choose hi hch₂).trans ho)
            exact hne (by rw [← hch₁, ← hch₂]; subst hu1; subst hu2; rfl)
          simp only [hnot, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨i, b⟩ _ ↦ ?_
        have hnot : ¬∃ hi : isIntIdx i, isFlipped (i, b) ∧ halfOuter i hi b = v := by
          rintro ⟨hi, hfl, ho⟩
          exact hv (ho ▸ (hflip_is_inner_or_outer i hi b hfl).1)
        simp only [hnot, ↓reduceIte]
    -- Sum of target-indicators over (i, b) equals (if v ∈ inTgt then 1 else 0)
    have hsum_tgt :
        (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, false) ∧ halfInner i hi false = v
          then 1 else 0) +
        (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, true) ∧ halfInner i hi true = v
          then 1 else 0) =
        @ite ℕ (v ∈ inTgt) (dTgt v) 1 0 := by
      have hpair :
          (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, false) ∧ halfInner i hi false = v
            then 1 else 0) +
          (∑ i : Fin k, if ∃ hi : isIntIdx i, isFlipped (i, true) ∧ halfInner i hi true = v
            then 1 else 0) =
          ∑ h : Fin k × Bool,
            if ∃ hi : isIntIdx h.1, isFlipped h ∧ halfInner h.1 hi h.2 = v then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        rw [Finset.sum_add_distrib, add_comm]
      rw [hpair]
      by_cases hv : v ∈ inTgt
      · simp only [hv, ↓reduceIte]
        obtain ⟨i₀, hi₀, b₀, hfl₀, hin₀⟩ := htgt_is_flipped v hv
        rw [Finset.sum_eq_single (i₀, b₀)]
        · simp [hi₀, hfl₀, hin₀]
        · rintro ⟨i, b⟩ _ hne
          have hnot : ¬∃ hi : isIntIdx i, isFlipped (i, b) ∧ halfInner i hi b = v := by
            rintro ⟨hi, hfl, hin⟩
            obtain ⟨u₁, _, ha₁, hch₁⟩ := hfl₀
            obtain ⟨u₂, _, ha₂, hch₂⟩ := hfl
            have ha₁' : isActive (i₀, b₀) := hch₁ ▸ hchosen_act u₁ ha₁
            have ha₂' : isActive (i, b) := hch₂ ▸ hchosen_act u₂ ha₂
            exact hne (hinner_inj (i, b) (i₀, b₀) ha₂' ha₁' (hin.trans hin₀.symm))
          simp only [hnot, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨i, b⟩ _ ↦ ?_
        have hnot : ¬∃ hi : isIntIdx i, isFlipped (i, b) ∧ halfInner i hi b = v := by
          rintro ⟨hi, hfl, hin⟩
          exact hv (hin ▸ (hflip_is_inner_or_outer i hi b hfl).2.1)
        simp only [hnot, ↓reduceIte]
    rw [Nat.add_assoc, hsum_src, Nat.add_assoc, hsum_tgt] at hsum_all
    exact hsum_all

end SimultaneousHalfFlip

end PaperLib.LovaszCovering

namespace PaperLib

open SimpleGraph LovaszCovering

/-- **Even-neighbor star absorption (Lovász 1968)**: for any finite simple graph `G` on `V` and any
vertex `x : V`, deleting the edges from `x` to its even-degree neighbors does not decrease the
minimum number of edge-disjoint nonempty simple paths and cycles needed to decompose `G`. -/
theorem pathCycleDecomposition_of_delete_even_neighbors
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (k : ℕ) :
    let G' := G.deleteEdges {e | ∃ w, G.Adj x w ∧ Even (G.degree w) ∧ e = s(x, w)}
    (∃ S : Fin k → Set (Sym2 V),
      (∀ i, (S i).Nonempty ∧
        ((∃ (u v : V) (p : G'.Walk u v), p.IsPath ∧ p.edgeSet = S i) ∨
         (∃ (u : V) (c : G'.Walk u u), c.IsCycle ∧ c.edgeSet = S i))) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ i, S i) = G'.edgeSet) →
    ∃ S : Fin k → Set (Sym2 V),
      (∀ i, (S i).Nonempty ∧
        ((∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S i) ∨
         (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = S i))) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ i, S i) = G.edgeSet := by
  classical
  intro G' ⟨S, hS_pc, hS_disj, hS_cov⟩
  -- Convert S to ListPart G'
  have hpart_ex : ∀ i : Fin k, ∃ q : ListPart G', q.edgeSet = S i := by
    intro i
    rcases hS_pc i with ⟨hne, ⟨u, v, p, hp, hp_eq⟩ | ⟨u, c, hc, hc_eq⟩⟩
    · exact ⟨.inl (ofPathWalk p hp (hp_eq ▸ hne)),
        (ofPathWalk_edgeSet p hp (hp_eq ▸ hne)).trans hp_eq⟩
    · exact ⟨.inr (ofCycleWalk c hc), (ofCycleWalk_edgeSet c hc).trans hc_eq⟩
  choose parts hparts_eq using hpart_ex
  have hdisj : Pairwise (fun i j ↦ Disjoint (parts i).edgeSet (parts j).edgeSet) := by
    intro i j hij; rw [hparts_eq i, hparts_eq j]; exact hS_disj hij
  have hcov : (⋃ i, (parts i).edgeSet) = G'.edgeSet := by
    simpa only [hparts_eq] using hS_cov
  let A : Set V := {w | G.Adj x w ∧ Even (G.degree w)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hA_uncov : ∀ y ∈ A, ∀ i : Fin k, s(x, y) ∉ (parts i).edgeSet := by
    intro y hy i hmem
    have hmemG' : s(x, y) ∈ G'.edgeSet := hcov ▸ Set.mem_iUnion.mpr ⟨i, hmem⟩
    rw [SimpleGraph.edgeSet_deleteEdges] at hmemG'
    exact hmemG'.2 ⟨y, hy.1, hy.2, rfl⟩
  -- Every neighbor v of x in G has odd degree in G', hence ≥ 1 endpoint in parts.
  have hdeg'_odd : ∀ v, G.Adj x v → Odd (G'.degree v) := by
    intro v hxv
    have hvx : v ≠ x := (G.ne_of_adj hxv).symm
    by_cases hev : Even (G.degree v)
    · have hnb : G'.neighborFinset v = (G.neighborFinset v).erase x := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G',
          SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hvw, hnot⟩
          refine ⟨?_, hvw⟩
          rintro rfl
          exact hnot ⟨v, hxv, hev, Sym2.eq_swap⟩
        · rintro ⟨hwx, hvw⟩
          refine ⟨hvw, ?_⟩
          rintro ⟨u, _, _, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hvx h1
          · exact hwx h2
      have hcard : G'.degree v + 1 = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree,
          hnb, Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G v x).mpr hxv.symm)]
      obtain ⟨m, hm⟩ := hev
      have hpos : 0 < m := by omega
      exact ⟨m - 1, by omega⟩
    · have hodd : Odd (G.degree v) := Nat.not_even_iff_odd.mp hev
      have hnb : G'.neighborFinset v = G.neighborFinset v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
          Set.mem_ofPred_eq, and_iff_left_iff_imp]
        rintro hvw ⟨u, _, hu_ev, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hvx h1
        · exact hev (h1 ▸ hu_ev)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hodd
  have hodd_end : ∀ v, G.Adj x v → 0 < ∑ i : Fin k, (parts i).endAt v := by
    intro v hxv
    have hpar := degree_add_endCount G' parts hdisj v
    dsimp only at hpar
    have hH0 : ∀ (inst : Fintype ((G'.deleteEdges (⋃ i, (parts i).edgeSet)).neighborSet v)),
        @SimpleGraph.degree V (G'.deleteEdges (⋃ i, (parts i).edgeSet)) v inst = 0 := by
      intro inst
      rw [← @SimpleGraph.card_neighborFinset_eq_degree V _ v inst, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw
      exact hw.2 (hcov.symm ▸ hw.1)
    rw [hH0 _, zero_add] at hpar
    have hodd := hdeg'_odd v hxv
    by_contra h0
    have hsum0 : ∑ i : Fin k, (parts i).endAt v = 0 := by omega
    rw [hsum0, add_zero] at hpar
    obtain ⟨m, hm⟩ := hodd
    omega
  -- Apply Simultaneous Half-Flip at x for A!
  obtain ⟨flipped, term, _, _, hflip_disj, hflip_untouched, _, hterm_prop, hterm_inj,
    hterm_not_int, hnonx, hx_cov, _, _, _, _⟩ :=
    simultaneous_half_flip hle x parts hdisj (A := A) (fun y hy ↦ hy.1) hA_uncov
  -- For every y ∈ A, term y hy is an endpoint of some path in parts NOT containing x internally!
  have hassign_ex : ∀ y (hy : y ∈ A),
      ∃ (i : Fin k) (p : ListPath G'),
        parts i = .inl p ∧ ¬isInternal p x ∧ (term y hy = p.head ∨ term y hy = p.last) := by
    intro y hy
    have hpos := hodd_end (term y hy) (hterm_prop y hy).2.1
    obtain ⟨i, _, hi_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    cases hpi : parts i with
    | inr c => simp [ListPart.endAt, hpi] at hi_pos
    | inl p =>
      have hnot_int : ¬isInternal p x := by
        intro hint
        have ⟨h1, h2⟩ := hterm_not_int y hy i p hpi hint
        simp [ListPart.endAt, hpi, h1, h2] at hi_pos
      have hend : term y hy = p.head ∨ term y hy = p.last := by
        by_contra hne
        push Not at hne
        simp [ListPart.endAt, hpi, hne.1, hne.2] at hi_pos
      exact ⟨i, p, hpi, hnot_int, hend⟩
  let assign : ∀ y, y ∈ A → Fin k := fun y hy ↦ (hassign_ex y hy).choose
  have hassign_spec : ∀ y hy, ∃ p : ListPath G',
      parts (assign y hy) = .inl p ∧ ¬isInternal p x ∧
      (term y hy = p.head ∨ term y hy = p.last) := fun y hy ↦ (hassign_ex y hy).choose_spec
  -- Helper: for each i, check whether head / last of p (when parts i = .inl p, ¬isInternal p x)
  -- is assigned to i as term y hy.
  let hasTermAt (i : Fin k) (w : V) : Prop :=
    ∃ (y : V) (hy : y ∈ A), assign y hy = i ∧ term y hy = w
  -- Construct the final family `final : Fin k → ListPart G` together with its exact edge sets.
  have hfinal_ex : ∀ i : Fin k,
      ∃ q : ListPart G,
        q.edgeSet =
          (flipped i).edgeSet ∪
            {e | ∃ (y : V) (hy : y ∈ A), assign y hy = i ∧ e = s(x, term y hy)} := by
    intro i
    by_cases h : ∃ p : ListPath G', parts i = .inl p ∧ ¬isInternal p x
    · obtain ⟨p, hp_eq, hni⟩ := h
      let pG : ListPath G := p.mapLe hle
      have hfl_eq : (flipped i).edgeSet = pG.edgeSet := by
        have := hflip_untouched i (fun p' hp' ↦ by
          have := Sum.inl.inj (hp'.symm.trans hp_eq)
          exact this ▸ hni)
        rw [this, ListPart.mapLe_edgeSet, hp_eq]; rfl
      have hterm_end : ∀ y hy, assign y hy = i → term y hy = p.head ∨ term y hy = p.last := by
        intro y hy hass
        obtain ⟨p', hp', _, hend⟩ := hassign_spec y hy
        rw [hass] at hp'
        have := Sum.inl.inj (hp'.symm.trans hp_eq)
        exact this ▸ hend
      by_cases hx_mem : x ∈ p.verts
      · by_cases hxH : x = p.head
        · by_cases hL' : hasTermAt i p.last
          · have hadj : G.Adj pG.last pG.head := by
              obtain ⟨y, hy, _, htw⟩ := hL'
              exact (hxH ▸ (hterm_prop y hy).2.1.symm) |> (htw ▸ ·)
            have hnot : s(pG.last, pG.head) ∉ pG.edges := by
              obtain ⟨y, hy, _, htw⟩ := hL'
              intro hmem
              have hmem_flip : s(x, term y hy) ∈ (flipped i).edgeSet := by
                rw [hfl_eq]
                change s(x, term y hy) ∈ pG.edges
                rw [hxH, htw, Sym2.eq_swap]; exact hmem
              exact ((hx_cov (term y hy)).mp ⟨i, hmem_flip⟩).2 ⟨y, hy, rfl⟩
            refine ⟨.inr (pG.closeCycle hadj hnot), ?_⟩
            ext e
            change e ∈ (pG.closeCycle hadj hnot).edgeSet ↔ _
            rw [ListPath.closeCycle_edgeSet, hfl_eq]
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | he)
              · right; obtain ⟨y, hy, hass, htw⟩ := hL'
                exact ⟨y, hy, hass, by rw [hxH, htw, Sym2.eq_swap]; rfl⟩
              · exact Or.inl he
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact Or.inr he
              · left
                rcases hterm_end y hy hass with h1 | h2
                · exact absurd (h1.trans hxH.symm) (hterm_prop y hy).1
                · rw [hxH, h2, Sym2.eq_swap]; rfl
          · refine ⟨.inl pG, ?_⟩
            ext e
            change e ∈ pG.edgeSet ↔ _
            rw [hfl_eq]
            simp only [Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · exact Or.inl
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact he
              · rcases hterm_end y hy hass with h1 | h2
                · exact absurd (h1.trans hxH.symm) (hterm_prop y hy).1
                · exact absurd ⟨y, hy, hass, h2⟩ hL'
        · have hxL : x = p.last := by unfold isInternal at hni; tauto
          by_cases hH' : hasTermAt i p.head
          · have hadj : G.Adj pG.last pG.head := by
              obtain ⟨y, hy, _, htw⟩ := hH'
              exact (hxL ▸ (hterm_prop y hy).2.1) |> (htw ▸ ·)
            have hnot : s(pG.last, pG.head) ∉ pG.edges := by
              obtain ⟨y, hy, _, htw⟩ := hH'
              intro hmem
              have hmem_flip : s(x, term y hy) ∈ (flipped i).edgeSet := by
                rw [hfl_eq]
                change s(x, term y hy) ∈ pG.edges
                rw [hxL, htw]; exact hmem
              exact ((hx_cov (term y hy)).mp ⟨i, hmem_flip⟩).2 ⟨y, hy, rfl⟩
            refine ⟨.inr (pG.closeCycle hadj hnot), ?_⟩
            ext e
            change e ∈ (pG.closeCycle hadj hnot).edgeSet ↔ _
            rw [ListPath.closeCycle_edgeSet, hfl_eq]
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | he)
              · right; obtain ⟨y, hy, hass, htw⟩ := hH'
                exact ⟨y, hy, hass, by rw [hxL, htw]; rfl⟩
              · exact Or.inl he
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact Or.inr he
              · left
                rcases hterm_end y hy hass with h1 | h2
                · rw [hxL, h1]; rfl
                · exact absurd (h2.trans hxL.symm) (hterm_prop y hy).1
          · refine ⟨.inl pG, ?_⟩
            ext e
            change e ∈ pG.edgeSet ↔ _
            rw [hfl_eq]
            simp only [Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · exact Or.inl
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact he
              · rcases hterm_end y hy hass with h1 | h2
                · exact absurd ⟨y, hy, hass, h1⟩ hH'
                · exact absurd (h2.trans hxL.symm) (hterm_prop y hy).1
      · have hxG : x ∉ pG.verts := hx_mem
        by_cases hH' : hasTermAt i p.head
        · have hadjH : G.Adj x pG.head := by
            obtain ⟨y, hy, _, htw⟩ := hH'
            exact htw ▸ (hterm_prop y hy).2.1
          by_cases hL' : hasTermAt i p.last
          · have hadjL : G.Adj pG.last x := by
              obtain ⟨y, hy, _, htw⟩ := hL'
              exact (htw ▸ (hterm_prop y hy).2.1).symm
            refine ⟨.inr (pG.closeVia x hxG hadjH hadjL), ?_⟩
            ext e
            change e ∈ (pG.closeVia x hxG hadjH hadjL).edgeSet ↔ _
            rw [ListPath.closeVia_edgeSet, hfl_eq]
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | rfl | he)
              · right; obtain ⟨y, hy, hass, htw⟩ := hL'; exact ⟨y, hy, hass, by rw [htw]; rfl⟩
              · right; obtain ⟨y, hy, hass, htw⟩ := hH'; exact ⟨y, hy, hass, by rw [htw]; rfl⟩
              · exact Or.inl he
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact Or.inr (Or.inr he)
              · rcases hterm_end y hy hass with h1 | h2
                · exact Or.inr (Or.inl (by rw [h1]; rfl))
                · exact Or.inl (by rw [h2]; rfl)
          · refine ⟨.inl (pG.prepend x hxG hadjH), ?_⟩
            ext e
            change e ∈ (pG.prepend x hxG hadjH).edgeSet ↔ _
            rw [ListPath.prepend_edgeSet, hfl_eq]
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | he)
              · right; obtain ⟨y, hy, hass, htw⟩ := hH'; exact ⟨y, hy, hass, by rw [htw]; rfl⟩
              · exact Or.inl he
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact Or.inr he
              · rcases hterm_end y hy hass with h1 | h2
                · exact Or.inl (by rw [h1]; rfl)
                · exact absurd ⟨y, hy, hass, h2⟩ hL'
        · by_cases hL' : hasTermAt i p.last
          · have hadjL : G.Adj pG.last x := by
              obtain ⟨y, hy, _, htw⟩ := hL'
              exact (htw ▸ (hterm_prop y hy).2.1).symm
            refine ⟨.inl (pG.appendVert x hxG hadjL), ?_⟩
            ext e
            change e ∈ (pG.appendVert x hxG hadjL).edgeSet ↔ _
            rw [ListPath.appendVert_edgeSet, hfl_eq]
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | he)
              · right; obtain ⟨y, hy, hass, htw⟩ := hL'; exact ⟨y, hy, hass, by rw [htw]; rfl⟩
              · exact Or.inl he
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact Or.inr he
              · rcases hterm_end y hy hass with h1 | h2
                · exact absurd ⟨y, hy, hass, h1⟩ hH'
                · exact Or.inl (by rw [h2]; rfl)
          · refine ⟨.inl pG, ?_⟩
            ext e
            change e ∈ pG.edgeSet ↔ _
            rw [hfl_eq]
            simp only [Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · exact Or.inl
            · rintro (he | ⟨y, hy, hass, rfl⟩)
              · exact he
              · rcases hterm_end y hy hass with h1 | h2
                · exact absurd ⟨y, hy, hass, h1⟩ hH'
                · exact absurd ⟨y, hy, hass, h2⟩ hL'
    · refine ⟨flipped i, ?_⟩
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, iff_self_or]
      rintro ⟨y, hy, hass, _⟩
      obtain ⟨p', hp', hni', _⟩ := hassign_spec y hy
      exact absurd ⟨p', hass ▸ hp', hni'⟩ h
  choose final hfinal_edges using hfinal_ex
  -- Convert `final` back to `S' : Fin k → Set (Sym2 V)` and verify disjointness + coverage!
  refine ⟨fun i ↦ (final i).edgeSet, fun i ↦ (final i).toWalk, ?_, ?_⟩
  · intro i j hij
    dsimp only
    rw [hfinal_edges i, hfinal_edges j, Set.disjoint_left]
    rintro e (hei | ⟨y₁, hy₁, hass₁, rfl⟩) (hej | ⟨y₂, hy₂, hass₂, heq⟩)
    · exact Set.disjoint_left.mp (hflip_disj hij) hei hej
    · rw [heq] at hei
      exact ((hx_cov (term y₂ hy₂)).mp ⟨i, hei⟩).2 ⟨y₂, hy₂, rfl⟩
    · exact ((hx_cov (term y₁ hy₁)).mp ⟨j, hej⟩).2 ⟨y₁, hy₁, rfl⟩
    · have htw : term y₁ hy₁ = term y₂ hy₂ := Sym2.congr_right.mp heq
      have hy_eq : y₁ = y₂ := hterm_inj y₁ hy₁ y₂ hy₂ htw
      subst hy_eq
      exact hij (hass₁.symm.trans hass₂)
  · ext e
    simp only [Set.mem_iUnion, hfinal_edges, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hxe : x ∈ e
    · obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      constructor
      · rintro ⟨i, hi | ⟨y, hy, _, heq⟩⟩
        · exact (flipped i).edges_subset_edgeSet hi
        · rw [heq]; exact (hterm_prop y hy).2.1
      · intro hxv
        by_cases ht : ∃ y hy, v = term y hy
        · obtain ⟨y, hy, rfl⟩ := ht
          exact ⟨assign y hy, Or.inr ⟨y, hy, rfl, rfl⟩⟩
        · have hcov_v : (∃ i, s(x, v) ∈ (parts i).edgeSet) ∨ v ∈ A := by
            by_cases hev : Even (G.degree v)
            · exact Or.inr ⟨hxv, hev⟩
            · left
              have hmemG' : s(x, v) ∈ G'.edgeSet := by
                rw [SimpleGraph.edgeSet_deleteEdges]
                refine ⟨hxv, ?_⟩
                rintro ⟨w, _, hw_ev, heq⟩
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hev (h2 ▸ hw_ev)
                · exact G.ne_of_adj hxv h2.symm
              exact Set.mem_iUnion.mp (hcov.symm ▸ hmemG')
          obtain ⟨i, hi⟩ := (hx_cov v).mpr ⟨hcov_v, ht⟩
          exact ⟨i, Or.inl hi⟩
    · constructor
      · rintro ⟨i, hi | ⟨_, _, _, heq⟩⟩
        · rw [hnonx i e hxe] at hi
          exact SimpleGraph.edgeSet_mono hle ((parts i).edges_subset_edgeSet hi)
        · exact absurd (heq ▸ Sym2.mem_iff.mpr (Or.inl rfl)) hxe
      · intro heG
        have heG' : e ∈ G'.edgeSet := by
          rw [SimpleGraph.edgeSet_deleteEdges]
          refine ⟨heG, ?_⟩
          rintro ⟨_, _, _, rfl⟩
          exact hxe (Sym2.mem_iff.mpr (Or.inl rfl))
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ heG')
        exact ⟨i, Or.inl ((hnonx i e hxe).mpr hi)⟩

end PaperLib
