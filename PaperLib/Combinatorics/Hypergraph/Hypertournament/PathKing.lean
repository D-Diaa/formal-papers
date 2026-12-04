module

public import PaperLib.Combinatorics.Hypergraph.Hypertournament.Multipartite

/-!
# Hypertournament Directed Paths, $q$-Kings, and Transmitter Dominance

This module develops directed paths, extended $q$-kings, existence of $2$-kings in finite
hypertournaments, and transmitter $2$-king dominance in finite multipartite hypertournaments,
building on `PaperLib.Combinatorics.Hypergraph.Hypertournament.Basic` and
`PaperLib.Combinatorics.Hypergraph.Hypertournament.Multipartite`:

1. **Precedence transitivity, directed paths, and $q$-kings in hypertournaments**:
   transitivity of `PaperLib.Hypertournament.Precedes` on duplicate-free lists
   (`PaperLib.Hypertournament.Precedes.trans`), simple directed paths
   (`PaperLib.Hypertournament.IsPath` and `PaperLib.Hypertournament.IsPathFromTo`) with vertex and
   arc duplicate-freeness, singleton/pair/triple/`Fin`-indexed/concatenation/prefix-truncation/
   reversal/transport APIs, $q$-kings (`PaperLib.Hypertournament.IsQKing`), and the $k = 2$
   equivalence with `Digraph.IsQKing` on `T.toDigraph`
   (`PaperLib.Hypertournament.toDigraph_isQKing_iff`).
2. **Brcanov--Petrović--Treml $2$-king theorem (`PaperLib.Hypertournament.exists_isQKing_two`)**:
   every finite $k$-hypertournament with $2 \le k \le |V|$ admits at least one $2$-king, proved by
   extracting a king of a majority tournament and lifting $2$-step paths via
   `PaperLib.Hypertournament.Precedes.trans` or distinct arcs.
3. **Multipartite hypertournament directed paths and $q$-kings**:
   cross-part simple directed paths (`PaperLib.MultipartiteHypertournament.IsPath` and
   `PaperLib.MultipartiteHypertournament.IsPathFromTo`), invariance under reversal, vertex
   transport, and part-index relabeling, lifting from monochromatic deletion
   (`PaperLib.MultipartiteHypertournament.IsPathFromTo.ofHypertournament` and
   `PaperLib.MultipartiteHypertournament.isQKing_ofHypertournament_of_injective`), and the $k = 2$
   equivalence with `Digraph.IsQKing` on `H.toDigraph`
   (`PaperLib.MultipartiteHypertournament.toDigraph_isQKing_iff`).
4. **Transmitter $2$-king theorem and sharpness witnesses**:
   proof that in any finite multipartite $k$-hypertournament with $2 \le k < |V|$ and at most one
   transmitter, any transmitter is a $2$-king
   (`PaperLib.MultipartiteHypertournament.isQKing_two_of_isTransmitter`), together with concrete
   positive and sharpness witnesses on `Fin 2`, `Fin 3`, and `Fin 4`.

## Main definitions

- `PaperLib.Hypertournament.IsPath`, `PaperLib.Hypertournament.IsPathFromTo`,
  `PaperLib.Hypertournament.IsQKing`
- `PaperLib.MultipartiteHypertournament.IsPath`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo`,
  `PaperLib.MultipartiteHypertournament.IsQKing`

## Main results

- `PaperLib.Hypertournament.Precedes.trans`
- `PaperLib.Hypertournament.isPathFromTo_singleton`,
  `PaperLib.Hypertournament.isPathFromTo_pair`,
  `PaperLib.Hypertournament.isPathFromTo_triple`,
  `PaperLib.Hypertournament.IsPathFromTo.concat`,
  `PaperLib.Hypertournament.isPathFromTo_of_fin`,
  `PaperLib.Hypertournament.IsPathFromTo.take`,
  `PaperLib.Hypertournament.IsPathFromTo.reverse`,
  `PaperLib.Hypertournament.IsPathFromTo.mapEquiv`,
  `PaperLib.Hypertournament.toDigraph_isQKing_iff`,
  `PaperLib.Hypertournament.exists_isQKing_two`
- `PaperLib.MultipartiteHypertournament.isPathFromTo_singleton`,
  `PaperLib.MultipartiteHypertournament.isPathFromTo_pair`,
  `PaperLib.MultipartiteHypertournament.isPathFromTo_triple`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo.concat`,
  `PaperLib.MultipartiteHypertournament.isPathFromTo_of_fin`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo.take`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo.reverse`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo.mapEquiv`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo.compEquiv`,
  `PaperLib.MultipartiteHypertournament.IsPathFromTo.ofHypertournament`,
  `PaperLib.MultipartiteHypertournament.isQKing_ofHypertournament_of_injective`,
  `PaperLib.MultipartiteHypertournament.toDigraph_isQKing_iff`,
  `PaperLib.MultipartiteHypertournament.isQKing_two_of_isTransmitter`
- `PaperLib.Hypertournament.exists_fin_four_three_ht_isQKing_two`,
  `PaperLib.Hypertournament.exists_fin_two_three_ht_no_qKing`,
  `PaperLib.Hypertournament.exists_fin_two_one_ht_no_qKing`,
  `PaperLib.MultipartiteHypertournament.exists_fin_three_transmitter_not_isQKing`,
  `PaperLib.MultipartiteHypertournament.exists_fin_four_unique_transmitter_isQKing_two`

## References

- D. Brcanov, V. Petrović, and M. Treml, *Kings in Hypertournaments*,
  Graphs and Combinatorics **29** (2013), no. 3, 349--357,
  DOI `10.1007/s00373-012-1131-9`.
- G. Gutin and A. Yeo, *Hamiltonian paths and cycles in hypertournaments*,
  Journal of Graph Theory **25** (1997), no. 4, 277--286,
  DOI `10.1002/(sici)1097-0118(199708)25:4<277::aid-jgt5>3.0.co;2-h`.
- H. Li, S. Li, Y. Guo, and M. Surmacs, *On the vertex-pancyclicity of hypertournaments*,
  Discrete Applied Mathematics **161** (2013), no. 16--17, 2749--2752,
  DOI `10.1016/j.dam.2013.05.036`.
- C. Berge, *Hypergraphs - Combinatorics of Finite Sets*,
  North-Holland, 1989, ISBN `9780444874894`.
-/

public section

open Finset Function
open scoped List

namespace PaperLib

section PathKingHelpers

private lemma sublist_cons_cases {α : Type*} {a b : α} {as bs : List α}
    (h : a :: as <+ b :: bs) : a :: as <+ bs ∨ (a = b ∧ as <+ bs) := by
  match h with
  | .cons _ h' => exact .inl h'
  | .cons_cons _ h' => exact .inr ⟨rfl, h'⟩

private lemma forall₂_append {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β},
      List.Forall₂ r l₁ m₁ → List.Forall₂ r l₂ m₂ → List.Forall₂ r (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hr h₁, h₂ => .cons hr (forall₂_append h₁ h₂)

private lemma forall₂_reverse_of_forall₂ {α β : Type*} {r : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ r l m → List.Forall₂ r l.reverse m.reverse
  | _, _, .nil => .nil
  | _, _, .cons hr h => by
    simpa only [List.reverse_cons] using
      forall₂_append (forall₂_reverse_of_forall₂ h) (.cons hr .nil)

private lemma forall₂_of_getElem {α β : Type*} {r : α → β → Prop} :
    ∀ {l : List α} {m : List β}, l.length = m.length →
      (∀ (i : ℕ) (hi₁ : i < l.length) (hi₂ : i < m.length), r l[i] m[i]) →
      List.Forall₂ r l m
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hstep => by
    refine .cons (hstep 0 (by simp) (by simp)) (forall₂_of_getElem (by simpa using hlen) ?_)
    intro i hi₁ hi₂
    exact hstep (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂)

private lemma getElem_of_forall₂ {α β : Type*} {r : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ r l m →
      ∀ (i : ℕ) (hi₁ : i < l.length) (hi₂ : i < m.length), r l[i] m[i]
  | _, _, .cons hr _, 0, _, _ => hr
  | _, _, .cons _ h, i + 1, hi₁, hi₂ =>
    getElem_of_forall₂ h i (Nat.lt_of_succ_lt_succ hi₁) (Nat.lt_of_succ_lt_succ hi₂)

private lemma zip_append_singleton_tail {α : Type*} :
    ∀ (xs : List α) (hne : xs ≠ []) (v : α),
      (xs ++ [v]).zip (xs ++ [v]).tail = xs.zip xs.tail ++ [(xs.getLast hne, v)]
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | _ :: y :: rest, _, v => by
    simpa [List.getLast_cons (List.cons_ne_nil y rest)] using
      zip_append_singleton_tail (y :: rest) (List.cons_ne_nil y rest) v

private lemma zip_reverse_tail {α : Type*} (xs : List α) :
    xs.reverse.zip xs.reverse.tail = (xs.zip xs.tail).reverse.map Prod.swap := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hil : i + 1 < xs.length := by
    simp only [List.length_zip, List.length_reverse, List.length_tail] at hi₁
    omega
  rw [List.getElem_zip, List.getElem_tail, List.getElem_reverse, List.getElem_reverse,
    List.getElem_map, List.getElem_reverse, List.getElem_zip, List.getElem_tail]
  simp only [List.length_zip, List.length_tail]
  apply Prod.ext <;> dsimp [Prod.swap]
  · congr 1; omega
  · congr 1; omega

private lemma nodup_zip_tail {α : Type*} :
    ∀ {l : List α}, l.Nodup → (l.zip l.tail).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | _ :: b :: t, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ (List.nodup_cons.mp h).1 (List.of_mem_zip hmem).1,
      nodup_zip_tail (List.nodup_cons.mp h).2⟩

private lemma rel_of_mem_zip_tail_of_isChain {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α}, l.IsChain r → ∀ {u v : α}, (u, v) ∈ l.zip l.tail → r u v
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | _ :: b :: t, hl, u, v, h => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hl
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with hpair | hmem
    · cases hpair; exact hab
    · exact rel_of_mem_zip_tail_of_isChain hbt hmem

private lemma length_succ_of_forall₂_zip_tail {α β : Type*} {r : α → β × β → Prop}
    {as : List α} {xs : List β} (hne : xs ≠ [])
    (hf : List.Forall₂ r as (xs.zip xs.tail)) : as.length + 1 = xs.length := by
  have hlen := hf.length_eq
  simp only [List.length_zip, List.length_tail] at hlen
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  omega

private lemma step_of_forall₂_zip_tail {α β : Type*} {r : α → β × β → Prop}
    {as : List α} {xs : List β} (hle : as.length + 1 = xs.length)
    (hf : List.Forall₂ r as (xs.zip xs.tail)) {i : ℕ} (hi : i < as.length) :
    r as[i] (xs[i]'(by omega), xs[i + 1]'(by omega)) := by
  have hstep := getElem_of_forall₂ hf i hi (by simp; omega)
  simpa [List.getElem_zip, List.getElem_tail] using hstep

private lemma forall₂_zip_tail_of_fin {α β : Type*} {r : α → β × β → Prop} {m : ℕ}
    {f : Fin (m + 1) → β} {g : Fin m → α}
    (hstep : ∀ i : Fin m, r (g i) (f i.castSucc, f i.succ)) :
    List.Forall₂ r (List.ofFn g) ((List.ofFn f).zip (List.ofFn f).tail) := by
  refine forall₂_of_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_zip, List.getElem_tail]
  exact hstep ⟨i, hi₁⟩

private lemma forall₂_zip_tail_take {α β : Type*} {r : α → β × β → Prop}
    {as : List α} {xs : List β} (hle : as.length + 1 = xs.length)
    (hf : List.Forall₂ r as (xs.zip xs.tail)) {n : ℕ} (hn : n ≤ as.length) :
    List.Forall₂ r (as.take n) ((xs.take (n + 1)).zip (xs.take (n + 1)).tail) := by
  refine forall₂_of_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.length_take] at hi₁
  have hlt : i < n := lt_of_lt_of_le hi₁ (Nat.min_le_left _ _)
  have hstep := step_of_forall₂_zip_tail hle hf (lt_of_lt_of_le hlt hn)
  simpa [List.getElem_zip, List.getElem_tail, List.getElem_take] using hstep

private lemma forall₂_zip_tail_reverse {α β : Type*} {r r' : α → β × β → Prop}
    {rev : α → α} (hrev : ∀ {a : α} {u v : β}, r a (u, v) → r' (rev a) (v, u))
    {as : List α} {xs : List β} (hf : List.Forall₂ r as (xs.zip xs.tail)) :
    List.Forall₂ r' (as.reverse.map rev) (xs.reverse.zip xs.reverse.tail) := by
  rw [zip_reverse_tail, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (forall₂_reverse_of_forall₂ hf).imp fun a p h ↦ hrev h

private lemma zip_tail_map {α β : Type*} (f : α → β) :
    ∀ xs : List α,
      (xs.map f).zip (xs.map f).tail = (xs.zip xs.tail).map fun p ↦ (f p.1, f p.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simpa [List.tail_cons, List.zip_cons_cons] using
      congrArg ((f a, f b) :: ·) (zip_tail_map f (b :: t))

private lemma forall₂_zip_tail_map {α₁ α₂ β₁ β₂ : Type*} {r₁ : α₁ → β₁ × β₁ → Prop}
    {r₂ : α₂ → β₂ × β₂ → Prop} {fa : α₁ → α₂} {fv : β₁ → β₂}
    (hmap : ∀ {a : α₁} {u v : β₁}, r₁ a (u, v) → r₂ (fa a) (fv u, fv v))
    {as : List α₁} {xs : List β₁} (hf : List.Forall₂ r₁ as (xs.zip xs.tail)) :
    List.Forall₂ r₂ (as.map fa) ((xs.map fv).zip (xs.map fv).tail) := by
  rw [zip_tail_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hf.imp fun a p h ↦ hmap h

private lemma take_head_and_getLast {β : Type*} {xs : List β} {u : β}
    (hu : xs.head? = some u) {n : ℕ} (hn : n < xs.length) :
    (xs.take (n + 1)).head? = some u ∧ (xs.take (n + 1)).getLast? = some xs[n] := by
  refine ⟨?_, ?_⟩
  · cases xs with
    | nil => simp at hn
    | cons x xt => simpa using hu
  · rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega), Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]

private lemma list_ofFn_head_last {β : Type*} {m : ℕ} (f : Fin (m + 1) → β) :
    (List.ofFn f).head? = some (f 0) ∧
      (List.ofFn f).getLast? = some (f (Fin.last m)) := by
  refine ⟨?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    rfl
  · rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    rfl

private lemma edist_le_of_chain_endpoints {V : Type*} {D : Digraph V} {x y : V}
    {xs : List V} (hchain : xs.IsChain D.Adj) (hh : xs.head? = some x)
    (hl : xs.getLast? = some y) {as_len : ℕ} (hle : as_len + 1 = xs.length) :
    D.edist x y ≤ as_len := by
  let p : TauCeti.ArrowWalk D.AdjHom x y :=
    (D.arrowWalkEquiv x y).symm ⟨xs, hchain, hh, hl⟩
  have hpv : p.vertices = xs := Digraph.vertices_arrowWalkEquiv_symm_apply _
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ x y p
  have hplen : p.length = as_len := by
    rw [hpv, ← hle] at hvlen
    omega
  exact (Digraph.edist_le_length p).trans_eq (by rw [hplen])

private lemma arrowWalk_isPath_zip_tail_spec {V : Type*} {D : Digraph V} {x y : V}
    (p : TauCeti.ArrowWalk D.AdjHom x y) (hp : p.IsPath) :
    p.vertices ≠ [] ∧ p.vertices.Nodup ∧
      ((p.vertices.zip p.vertices.tail).map fun u ↦ [u.1, u.2]).Nodup ∧
      (∀ u ∈ p.vertices.zip p.vertices.tail, D.Adj u.1 u.2) ∧
      p.vertices.head? = some x ∧ p.vertices.getLast? = some y ∧
      ((p.vertices.zip p.vertices.tail).map fun u ↦ [u.1, u.2]).length = p.length := by
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ x y p
  have hnod : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have has_nod : ((p.vertices.zip p.vertices.tail).map fun u ↦ [u.1, u.2]).Nodup := by
    refine (nodup_zip_tail hnod).map fun u₁ u₂ hu ↦ ?_
    rcases List.cons.inj hu with ⟨h1, h2⟩
    exact Prod.ext h1 (List.cons.inj h2).1
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ x y p
  refine ⟨hne, hnod, has_nod, fun u hu ↦
    rel_of_mem_zip_tail_of_isChain (Digraph.isChain_vertices p) hu,
    @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ x y p, p.vertices_getLast?, ?_⟩
  simp only [List.length_map, List.length_zip, List.length_tail, hvlen]
  omega

private lemma two_le_choose_add (m t : ℕ) : 2 ≤ (m + t + 2).choose (m + 1) := by
  induction t with
  | zero =>
    rw [add_zero, show m + 1 = (m + 2) - 1 by omega, Nat.choose_symm (by omega),
      Nat.choose_one_right]
    omega
  | succ t ih =>
    rw [show m + (t + 1) + 2 = (m + t + 2) + 1 by omega, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one] at ih ⊢
    omega

private lemma two_le_length_of_head_ne_last {α : Type*} {xs : List α} {u v : α}
    (hne : xs ≠ []) (hh : xs.head? = some u) (hl : xs.getLast? = some v) (huv : u ≠ v) :
    2 ≤ xs.length := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · exact (hne rfl).elim
  · have hx : x = u := by simpa using hh
    have hy : x = v := by simpa using hl
    exact (huv (hx.symm.trans hy)).elim
  · simp

private lemma eq_pair_of_head_getLast_length_le_two {α : Type*} {xs : List α} {u v : α}
    (hne : xs ≠ []) (hh : xs.head? = some u) (hl : xs.getLast? = some v) (huv : u ≠ v)
    (hle : xs.length ≤ 2) : xs = [u, v] := by
  have h2 := two_le_length_of_head_ne_last hne hh hl huv
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · exact (hne rfl).elim
  · simp at h2
  · have hx : x = u := by simpa using hh
    have hy : y = v := by simpa using hl
    rw [hx, hy]
  · simp at hle

end PathKingHelpers

/-! ### 1. Precedence Transitivity, Directed Paths, and $q$-Kings in Hypertournaments -/

namespace Hypertournament

section PrecedesAndPaths

variable {k : ℕ} {V W : Type*}

/-- Precedence in a duplicate-free list `a` is transitive: if `u` precedes `v` and `v` precedes
`w` in `a`, then `u` precedes `w` in `a`. -/
theorem Precedes.trans {a : List V} (ha : a.Nodup) {u v w : V}
    (huv : Precedes a u v) (hvw : Precedes a v w) : Precedes a u w := by
  rw [precedes_iff] at huv hvw ⊢
  induction a with
  | nil => cases huv
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp ha
    rcases sublist_cons_cases huv with huv' | ⟨rfl, huv'⟩
    · rcases sublist_cons_cases hvw with hvw' | ⟨rfl, _⟩
      · exact List.Sublist.cons x (ih hcons.2 huv' hvw')
      · exact absurd (huv'.subset (by simp)) hcons.1
    · rcases sublist_cons_cases hvw with hvw' | ⟨hvx, _⟩
      · exact List.Sublist.cons_cons u (List.singleton_sublist.mpr (hvw'.subset (by simp)))
      · exact absurd (hvx ▸ huv'.subset (by simp)) hcons.1

/-- A directed path in a hypertournament `T` consists of a nonempty duplicate-free list `xs` of
vertices and a duplicate-free list `as` of distinct arcs such that each step `(xs[i], xs[i + 1])`
is realized by `as[i] ∈ T.arcsBetween xs[i] xs[i + 1]`. -/
@[expose] def IsPath (T : Hypertournament k V) (xs : List V) (as : List (List V)) : Prop :=
  xs ≠ [] ∧ xs.Nodup ∧ as.Nodup ∧
    List.Forall₂ (fun a p ↦ a ∈ T.arcsBetween p.1 p.2) as (xs.zip xs.tail)

/-- Definitional unfolding of `Hypertournament.IsPath`. -/
lemma isPath_def (T : Hypertournament k V) (xs : List V) (as : List (List V)) :
    T.IsPath xs as = (xs ≠ [] ∧ xs.Nodup ∧ as.Nodup ∧
      List.Forall₂ (fun a p ↦ a ∈ T.arcsBetween p.1 p.2) as (xs.zip xs.tail)) := rfl

/-- Characterization of `Hypertournament.IsPath`. -/
@[grind =] theorem isPath_iff {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} :
    T.IsPath xs as ↔ xs ≠ [] ∧ xs.Nodup ∧ as.Nodup ∧
      List.Forall₂ (fun a p ↦ a ∈ T.arcsBetween p.1 p.2) as (xs.zip xs.tail) := .rfl

/-- The vertex list of a directed path in `T` is nonempty. -/
theorem IsPath.ne_nil {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    (h : T.IsPath xs as) : xs ≠ [] := h.1

/-- The vertex list of a directed path in `T` is duplicate-free. -/
theorem IsPath.nodup_vertices {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    (h : T.IsPath xs as) : xs.Nodup := h.2.1

/-- The arc list of a directed path in `T` is duplicate-free. -/
theorem IsPath.nodup_arcs {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    (h : T.IsPath xs as) : as.Nodup := h.2.2.1

/-- The `List.Forall₂` step-realization witness of a directed path in `T`. -/
theorem IsPath.forall₂ {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    (h : T.IsPath xs as) :
    List.Forall₂ (fun a p ↦ a ∈ T.arcsBetween p.1 p.2) as (xs.zip xs.tail) := h.2.2.2

/-- The arc list length plus one equals the vertex list length for any directed path in `T`. -/
theorem IsPath.length_succ_eq {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    (h : T.IsPath xs as) : as.length + 1 = xs.length :=
  length_succ_of_forall₂_zip_tail h.ne_nil h.forall₂

/-- Every step `i < as.length` of a directed path in `T` realizes `as[i] ∈ T.arcsBetween xs[i]
xs[i + 1]`. -/
theorem IsPath.step_mem_arcsBetween {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} (h : T.IsPath xs as) {i : ℕ} (hi : i < as.length) :
    as[i] ∈ T.arcsBetween
      (xs[i]'(by have := h.length_succ_eq; omega))
      (xs[i + 1]'(by have := h.length_succ_eq; omega)) :=
  step_of_forall₂_zip_tail h.length_succ_eq h.forall₂ hi

/-- A directed path from `u` to `v` in `T` is a directed path `(xs, as)` starting at `u` and
ending at `v`. -/
@[expose] def IsPathFromTo (T : Hypertournament k V) (xs : List V) (as : List (List V))
    (u v : V) : Prop :=
  T.IsPath xs as ∧ xs.head? = some u ∧ xs.getLast? = some v

/-- Definitional unfolding of `Hypertournament.IsPathFromTo`. -/
lemma isPathFromTo_def (T : Hypertournament k V) (xs : List V) (as : List (List V))
    (u v : V) :
    T.IsPathFromTo xs as u v =
      (T.IsPath xs as ∧ xs.head? = some u ∧ xs.getLast? = some v) := rfl

/-- Characterization of `Hypertournament.IsPathFromTo`. -/
@[grind =] theorem isPathFromTo_iff {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} :
    T.IsPathFromTo xs as u v ↔
      T.IsPath xs as ∧ xs.head? = some u ∧ xs.getLast? = some v := .rfl

/-- Extract `T.IsPath xs as` from `T.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.isPath {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u v : V} (h : T.IsPathFromTo xs as u v) : T.IsPath xs as := h.1

/-- Extract `xs.head? = some u` from `T.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.head? {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u v : V} (h : T.IsPathFromTo xs as u v) : xs.head? = some u := h.2.1

/-- Extract `xs.getLast? = some v` from `T.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.getLast? {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u v : V} (h : T.IsPathFromTo xs as u v) : xs.getLast? = some v := h.2.2

/-- The vertex list of a path from `u` to `v` in `T` is nonempty. -/
theorem IsPathFromTo.ne_nil {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u v : V} (h : T.IsPathFromTo xs as u v) : xs ≠ [] := h.1.ne_nil

/-- The vertex list of a path from `u` to `v` in `T` is duplicate-free. -/
theorem IsPathFromTo.nodup_vertices {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} (h : T.IsPathFromTo xs as u v) : xs.Nodup :=
  h.1.nodup_vertices

/-- The arc list of a path from `u` to `v` in `T` is duplicate-free. -/
theorem IsPathFromTo.nodup_arcs {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} (h : T.IsPathFromTo xs as u v) : as.Nodup :=
  h.1.nodup_arcs

/-- The arc list length plus one equals the vertex list length for `T.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.length_succ_eq {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} (h : T.IsPathFromTo xs as u v) :
    as.length + 1 = xs.length := h.1.length_succ_eq

/-- Every singleton vertex list `[u]` with empty arc list `[]` is a path from `u` to `u`. -/
theorem isPathFromTo_singleton (T : Hypertournament k V) (u : V) :
    T.IsPathFromTo [u] [] u u := by
  simp [isPathFromTo_iff, isPath_iff]

/-- Any arc `a ∈ T.arcsBetween u v` yields a `1`-arc path `([u, v], [a])` from `u` to `v`. -/
theorem isPathFromTo_pair {T : Hypertournament k V} {u v : V} {a : List V}
    (ha : a ∈ T.arcsBetween u v) : T.IsPathFromTo [u, v] [a] u v :=
  let huv : u ≠ v := ha.2.ne (T.nodup_of_mem_arcs ha.1)
  ⟨⟨by simp, by simp [huv], by simp, .cons ha .nil⟩, rfl, rfl⟩

/-- Any two distinct arcs `a₁ ∈ T.arcsBetween u w` and `a₂ ∈ T.arcsBetween w v` with `u ≠ v`
yield a `2`-arc path `([u, w, v], [a₁, a₂])` from `u` to `v`. -/
theorem isPathFromTo_triple {T : Hypertournament k V} {u w v : V} {a₁ a₂ : List V}
    (huw : a₁ ∈ T.arcsBetween u w) (hwv : a₂ ∈ T.arcsBetween w v)
    (hne_uv : u ≠ v) (hne_a : a₁ ≠ a₂) :
    T.IsPathFromTo [u, w, v] [a₁, a₂] u v :=
  let huw_ne : u ≠ w := huw.2.ne (T.nodup_of_mem_arcs huw.1)
  let hwv_ne : w ≠ v := hwv.2.ne (T.nodup_of_mem_arcs hwv.1)
  ⟨⟨by simp, by simp [huw_ne, hwv_ne, hne_uv], by simp [hne_a], .cons huw (.cons hwv .nil)⟩,
    rfl, rfl⟩

/-- Appending a fresh vertex `v` and fresh arc `a ∈ T.arcsBetween w v` extends a path from `u`
to `w` to a path from `u` to `v`. -/
theorem IsPathFromTo.concat {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u w v : V} {a : List V} (h : T.IsPathFromTo xs as u w)
    (ha : a ∈ T.arcsBetween w v) (hv : v ∉ xs) (has : a ∉ as) :
    T.IsPathFromTo (xs ++ [v]) (as ++ [a]) u v := by
  have hlast : xs.getLast h.ne_nil = w := by
    have := h.getLast?
    rw [List.getLast?_eq_some_getLast h.ne_nil, Option.some.injEq] at this
    exact this
  refine ⟨⟨by simp, List.nodup_append.mpr ⟨h.nodup_vertices, List.nodup_singleton v,
      fun x hx y hy hxy ↦ hv (by simpa [hxy, show y = v by simpa using hy] using hx)⟩,
    List.nodup_append.mpr ⟨h.nodup_arcs, List.nodup_singleton a,
      fun x hx y hy hxy ↦ has (by simpa [hxy, show y = a by simpa using hy] using hx)⟩, ?_⟩,
    by rw [List.head?_append_of_ne_nil _ h.ne_nil, h.head?], List.getLast?_concat⟩
  rw [zip_append_singleton_tail xs h.ne_nil v, hlast]
  exact forall₂_append h.isPath.forall₂ (.cons ha .nil)

/-- Construct a directed path `(List.ofFn f, List.ofFn g)` from `f 0` to `f (Fin.last m)` from
injective vertex and arc indexings satisfying step containment. -/
theorem isPathFromTo_of_fin {T : Hypertournament k V} {m : ℕ}
    {f : Fin (m + 1) → V} (hf : Function.Injective f)
    {g : Fin m → List V} (hg : Function.Injective g)
    (hstep : ∀ i : Fin m, g i ∈ T.arcsBetween (f i.castSucc) (f i.succ)) :
    T.IsPathFromTo (List.ofFn f) (List.ofFn g) (f 0) (f (Fin.last m)) :=
  let hhl := list_ofFn_head_last f
  ⟨⟨by simp, List.nodup_ofFn.mpr hf, List.nodup_ofFn.mpr hg,
    forall₂_zip_tail_of_fin hstep⟩, hhl.1, hhl.2⟩

/-- Truncating a path `T.IsPathFromTo xs as u v` at `n ≤ as.length` yields a path from `u` to
`xs[n]`. -/
theorem IsPathFromTo.take {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u v : V} (h : T.IsPathFromTo xs as u v) {n : ℕ} (hn : n ≤ as.length) :
    T.IsPathFromTo (xs.take (n + 1)) (as.take n) u
      (xs[n]'(by have := h.length_succ_eq; omega)) :=
  let hhl := take_head_and_getLast h.head? (by have := h.length_succ_eq; omega)
  ⟨⟨by simp [h.ne_nil], h.nodup_vertices.sublist (List.take_sublist _ _),
    h.nodup_arcs.sublist (List.take_sublist _ _),
    forall₂_zip_tail_take h.length_succ_eq h.isPath.forall₂ hn⟩, hhl.1, hhl.2⟩

/-- Reversing the vertex and arc lists of a path from `u` to `v` in `T` yields a path from `v` to
`u` in `T.reverse`. -/
theorem IsPathFromTo.reverse {T : Hypertournament k V} {xs : List V} {as : List (List V)}
    {u v : V} (h : T.IsPathFromTo xs as u v) :
    T.reverse.IsPathFromTo xs.reverse (as.reverse.map List.reverse) v u := by
  refine ⟨⟨by simp [h.ne_nil], List.nodup_reverse.mpr h.nodup_vertices,
    (List.nodup_reverse.mpr h.nodup_arcs).map List.reverse_injective, ?_⟩,
    by rw [List.head?_reverse, h.getLast?], by rw [List.getLast?_reverse, h.head?]⟩
  exact forall₂_zip_tail_reverse (fun {a x y} ha ↦
    by rw [arcsBetween_reverse]; exact ⟨a, ha, rfl⟩) h.isPath.forall₂

/-- Reversal equivalence for directed paths between `T` and `T.reverse`. -/
theorem isPathFromTo_reverse_iff {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} :
    T.reverse.IsPathFromTo xs.reverse (as.reverse.map List.reverse) v u ↔
      T.IsPathFromTo xs as u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reverse⟩
  have hrev := h.reverse
  simp only [T.reverse_reverse, List.reverse_reverse, List.map_reverse, List.map_map] at hrev
  simpa [Function.comp_def] using hrev

/-- Transporting a path along a vertex equivalence `e : V ≃ W` yields a path in `T.mapEquiv e`.
-/
theorem IsPathFromTo.mapEquiv (e : V ≃ W) {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} (h : T.IsPathFromTo xs as u v) :
    (T.mapEquiv e).IsPathFromTo (xs.map e) (as.map (List.map e)) (e u) (e v) := by
  refine ⟨⟨by simp [h.ne_nil], h.nodup_vertices.map e.injective,
    h.nodup_arcs.map (List.map_injective_iff.mpr e.injective), ?_⟩,
    by rw [List.head?_map, h.head?]; rfl, by rw [List.getLast?_map, h.getLast?]; rfl⟩
  exact forall₂_zip_tail_map (fun {a x y} ha ↦ by
    rw [arcsBetween_mapEquiv, e.symm_apply_apply, e.symm_apply_apply]
    exact ⟨a, ha, rfl⟩) h.isPath.forall₂

/-- Transporting a path along a vertex equivalence `e : V ≃ W` preserves and reflects
`IsPathFromTo`. -/
theorem isPathFromTo_mapEquiv_iff (e : V ≃ W) {T : Hypertournament k V} {xs : List V}
    {as : List (List V)} {u v : V} :
    (T.mapEquiv e).IsPathFromTo (xs.map e) (as.map (List.map e)) (e u) (e v) ↔
      T.IsPathFromTo xs as u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have h' := h.mapEquiv e.symm
  rw [← mapEquiv_trans, e.self_trans_symm, mapEquiv_refl, List.map_map, List.map_map] at h'
  simpa [Function.comp_def, List.map_id'] using h'

/-- A vertex `x` is a `q`-king in a hypertournament `T` if every vertex `y` is reached from `x` by
a directed path `(xs, as)` of at most `q` arcs (`as.length ≤ q`). -/
@[expose] def IsQKing (T : Hypertournament k V) (q : ℕ) (x : V) : Prop :=
  ∀ y : V, ∃ xs as, T.IsPathFromTo xs as x y ∧ as.length ≤ q

/-- Definitional unfolding of `Hypertournament.IsQKing`. -/
lemma isQKing_def (T : Hypertournament k V) (q : ℕ) (x : V) :
    T.IsQKing q x = ∀ y : V, ∃ xs as, T.IsPathFromTo xs as x y ∧ as.length ≤ q := rfl

/-- Characterization of `Hypertournament.IsQKing`. -/
@[grind =] theorem isQKing_iff {T : Hypertournament k V} {q : ℕ} {x : V} :
    T.IsQKing q x ↔ ∀ y : V, ∃ xs as, T.IsPathFromTo xs as x y ∧ as.length ≤ q := .rfl

/-- Every `q₁`-king in `T` is a `q₂`-king whenever `q₁ ≤ q₂`. -/
theorem IsQKing.mono {T : Hypertournament k V} {q₁ q₂ : ℕ} {x : V} (hq : q₁ ≤ q₂)
    (hx : T.IsQKing q₁ x) : T.IsQKing q₂ x :=
  fun y ↦ let ⟨xs, as, hpath, hlen⟩ := hx y; ⟨xs, as, hpath, hlen.trans hq⟩

/-- Reversal duality for `q`-kings: `x` is a `q`-king in `T.reverse` if and only if every vertex
`y` reaches `x` in `T` by a directed path of at most `q` arcs. -/
theorem isQKing_reverse_iff (T : Hypertournament k V) (q : ℕ) (x : V) :
    T.reverse.IsQKing q x ↔
      ∀ y : V, ∃ xs as, T.IsPathFromTo xs as y x ∧ as.length ≤ q := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h y
    have hrev := hpath.reverse
    rw [T.reverse_reverse] at hrev
    exact ⟨xs.reverse, as.reverse.map List.reverse, hrev, by simpa using hlen⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h y
    exact ⟨xs.reverse, as.reverse.map List.reverse, hpath.reverse, by simpa using hlen⟩

/-- Vertex equivalences preserve and reflect `q`-kings in hypertournaments. -/
theorem isQKing_mapEquiv_iff (e : V ≃ W) (T : Hypertournament k V) (q : ℕ) (x : V) :
    (T.mapEquiv e).IsQKing q (e x) ↔ T.IsQKing q x := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h (e y)
    have h' := hpath.mapEquiv e.symm
    rw [← mapEquiv_trans, e.self_trans_symm, mapEquiv_refl, e.symm_apply_apply,
      e.symm_apply_apply] at h'
    exact ⟨xs.map e.symm, as.map (List.map e.symm), h', by simpa using hlen⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h (e.symm y)
    have h' := hpath.mapEquiv e
    rw [e.apply_symm_apply] at h'
    exact ⟨xs.map e, as.map (List.map e), h', by simpa using hlen⟩

/-- For `k = 2`, `x` is a `q`-king in `T` if and only if `x` is a `q`-king in `T.toDigraph`. -/
theorem toDigraph_isQKing_iff (T : Hypertournament 2 V) (q : ℕ) (x : V) :
    T.IsQKing q x ↔ T.toDigraph.IsQKing q x := by
  rw [isQKing_iff, Digraph.isQKing_iff_forall_exists_arrowWalk_isPath]
  refine forall_congr' fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, as, hpath, hlen⟩
    have hchain : xs.IsChain T.toDigraph.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i < as.length := by have := hpath.length_succ_eq; omega
      have hmem := hpath.isPath.step_mem_arcsBetween hi'
      exact (T.toDigraph_adj_iff_arcsBetween_nonempty _ _).mpr ⟨as[i]'hi', hmem⟩
    have hed : T.toDigraph.edist x y ≤ (as.length : ℕ∞) :=
      edist_le_of_chain_endpoints hchain hpath.head? hpath.getLast? hpath.length_succ_eq
    obtain ⟨p, hp, hplen⟩ :=
      Digraph.edist_le_iff_exists_isPath.mp (hed.trans (Nat.cast_le.mpr hlen))
    exact ⟨p, hp, hplen⟩
  · rintro ⟨p, hp, hplen⟩
    obtain ⟨hne, hnod, has_nod, hchain, hh, hl, hlen⟩ := arrowWalk_isPath_zip_tail_spec p hp
    let xs := p.vertices
    let as := (xs.zip xs.tail).map fun u ↦ [u.1, u.2]
    refine ⟨xs, as, ⟨⟨hne, hnod, has_nod, ?_⟩, hh, hl⟩, hlen.symm ▸ hplen⟩
    rw [List.forall₂_map_left_iff]
    refine forall₂_of_getElem rfl fun i hi _ ↦ ?_
    have hadj : T.toDigraph.Adj (xs.zip xs.tail)[i].1 (xs.zip xs.tail)[i].2 :=
      hchain _ (List.getElem_mem hi)
    exact ⟨(T.toDigraph_adj _ _).mp hadj,
      (precedes_iff [(xs.zip xs.tail)[i].1, (xs.zip xs.tail)[i].2] _ _).mpr (List.Sublist.refl _)⟩

end PrecedesAndPaths

/-! ### 2. Existence of $2$-Kings in Finite Hypertournaments -/

section Existence

variable {k : ℕ} {V : Type*}

/-- **Brcanov--Petrović--Treml (2013)**: every finite $k$-hypertournament `T` with
`2 ≤ k ≤ Fintype.card V` possesses at least one `2`-king. -/
theorem exists_isQKing_two [Fintype V] (T : Hypertournament k V) (hk : 2 ≤ k)
    (hcard : k ≤ Fintype.card V) : ∃ v : V, T.IsQKing 2 v := by
  let c : ℕ := (Fintype.card V - 2).choose (k - 2)
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  let D : Digraph V :=
    { Adj u w := u ≠ w ∧
        (c < 2 * (T.arcsBetween u w).ncard ∨
          (2 * (T.arcsBetween u w).ncard = c ∧ WellOrderingRel u w)) }
  have hD : D.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
    refine ⟨fun v hv ↦ hv.1 rfl, fun u w hne ↦ ?_⟩
    have hsum : (T.arcsBetween u w).ncard + (T.arcsBetween w u).ncard = c :=
      T.ncard_arcsBetween_add_symm hk hne
    refine ⟨fun ⟨_, huw⟩ ⟨_, hwu⟩ ↦ ?_, fun hnot ↦ ⟨hne, ?_⟩⟩
    · rcases huw with hlt | ⟨heq, hord⟩ <;> rcases hwu with hlt' | ⟨heq', hord'⟩
      · omega
      · omega
      · omega
      · exact asymm hord hord'
    · rcases lt_trichotomy (2 * (T.arcsBetween u w).ncard) c with hlt | heq | hgt
      · exact (hnot ⟨hne.symm, .inl (by omega)⟩).elim
      · have heq' : 2 * (T.arcsBetween w u).ncard = c := by omega
        rcases trichotomous_of WellOrderingRel u w with hord | rfl | hord
        · exact .inr ⟨heq, hord⟩
        · exact (hne rfl).elim
        · exact (hnot ⟨hne.symm, .inr ⟨heq', hord⟩⟩).elim
      · exact .inl hgt
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx⟩ := hD.exists_isKing
  have hnonempty_arc : ∀ {u w : V}, D.Adj u w → (T.arcsBetween u w).Nonempty := by
    intro u w ⟨_, huw⟩
    refine (Set.ncard_pos (T.finite_arcsBetween u w)).mp ?_
    rcases huw with hlt | ⟨heq, _⟩ <;> omega
  refine ⟨x, fun y ↦ ?_⟩
  by_cases hyx : y = x
  · rw [hyx]; exact ⟨[x], [], T.isPathFromTo_singleton x, by simp⟩
  rcases hx y with rfl | hxy | ⟨z, hxz, hzy⟩
  · exact (hyx rfl).elim
  · obtain ⟨a, ha⟩ := hnonempty_arc hxy
    exact ⟨[x, y], [a], T.isPathFromTo_pair ha, by simp⟩
  · obtain ⟨a₁, ha₁⟩ := hnonempty_arc hxz
    obtain ⟨a₂, ha₂⟩ := hnonempty_arc hzy
    by_cases ha_eq : a₁ = a₂
    · subst ha_eq
      have hpre : Precedes a₁ x y :=
        ha₁.2.trans (T.nodup_of_mem_arcs ha₁.1) ha₂.2
      exact ⟨[x, y], [a₁], T.isPathFromTo_pair ⟨ha₁.1, hpre⟩, by simp⟩
    · exact ⟨[x, z, y], [a₁, a₂], T.isPathFromTo_triple ha₁ ha₂ (Ne.symm hyx) ha_eq, by simp⟩

end Existence

end Hypertournament

/-! ### 3. Directed Paths and $q$-Kings in Multipartite Hypertournaments -/

namespace MultipartiteHypertournament

section PathsAndKings

variable {k : ℕ} {V W ι κ : Type*} {part : V → ι}

/-- A directed path in a multipartite hypertournament `H` consists of a nonempty duplicate-free
vertex list `xs` and a duplicate-free arc list `as` such that each step `(xs[i], xs[i + 1])` is
realized by `as[i] ∈ H.arcsBetween xs[i] xs[i + 1]` (hence across distinct parts). -/
@[expose] def IsPath (H : MultipartiteHypertournament k part) (xs : List V)
    (as : List (List V)) : Prop :=
  xs ≠ [] ∧ xs.Nodup ∧ as.Nodup ∧
    List.Forall₂ (fun a p ↦ a ∈ H.arcsBetween p.1 p.2) as (xs.zip xs.tail)

/-- Definitional unfolding of `MultipartiteHypertournament.IsPath`. -/
lemma isPath_def (H : MultipartiteHypertournament k part) (xs : List V)
    (as : List (List V)) :
    H.IsPath xs as = (xs ≠ [] ∧ xs.Nodup ∧ as.Nodup ∧
      List.Forall₂ (fun a p ↦ a ∈ H.arcsBetween p.1 p.2) as (xs.zip xs.tail)) := rfl

/-- Characterization of `MultipartiteHypertournament.IsPath`. -/
@[grind =] theorem isPath_iff {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} :
    H.IsPath xs as ↔ xs ≠ [] ∧ xs.Nodup ∧ as.Nodup ∧
      List.Forall₂ (fun a p ↦ a ∈ H.arcsBetween p.1 p.2) as (xs.zip xs.tail) := .rfl

/-- The vertex list of a directed path in `H` is nonempty. -/
theorem IsPath.ne_nil {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} (h : H.IsPath xs as) : xs ≠ [] := h.1

/-- The vertex list of a directed path in `H` is duplicate-free. -/
theorem IsPath.nodup_vertices {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} (h : H.IsPath xs as) : xs.Nodup := h.2.1

/-- The arc list of a directed path in `H` is duplicate-free. -/
theorem IsPath.nodup_arcs {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} (h : H.IsPath xs as) : as.Nodup := h.2.2.1

/-- The `List.Forall₂` step-realization witness of a directed path in `H`. -/
theorem IsPath.forall₂ {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} (h : H.IsPath xs as) :
    List.Forall₂ (fun a p ↦ a ∈ H.arcsBetween p.1 p.2) as (xs.zip xs.tail) := h.2.2.2

/-- The arc list length plus one equals the vertex list length for any directed path in `H`. -/
theorem IsPath.length_succ_eq {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} (h : H.IsPath xs as) : as.length + 1 = xs.length :=
  length_succ_of_forall₂_zip_tail h.ne_nil h.forall₂

/-- Every step `i < as.length` of a directed path in `H` realizes `as[i] ∈ H.arcsBetween xs[i]
xs[i + 1]`. -/
theorem IsPath.step_mem_arcsBetween {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} (h : H.IsPath xs as) {i : ℕ} (hi : i < as.length) :
    as[i] ∈ H.arcsBetween
      (xs[i]'(by have := h.length_succ_eq; omega))
      (xs[i + 1]'(by have := h.length_succ_eq; omega)) :=
  step_of_forall₂_zip_tail h.length_succ_eq h.forall₂ hi

/-- A directed path from `u` to `v` in `H` is a directed path `(xs, as)` starting at `u` and
ending at `v`. -/
@[expose] def IsPathFromTo (H : MultipartiteHypertournament k part) (xs : List V)
    (as : List (List V)) (u v : V) : Prop :=
  H.IsPath xs as ∧ xs.head? = some u ∧ xs.getLast? = some v

/-- Definitional unfolding of `MultipartiteHypertournament.IsPathFromTo`. -/
lemma isPathFromTo_def (H : MultipartiteHypertournament k part) (xs : List V)
    (as : List (List V)) (u v : V) :
    H.IsPathFromTo xs as u v =
      (H.IsPath xs as ∧ xs.head? = some u ∧ xs.getLast? = some v) := rfl

/-- Characterization of `MultipartiteHypertournament.IsPathFromTo`. -/
@[grind =] theorem isPathFromTo_iff {H : MultipartiteHypertournament k part}
    {xs : List V} {as : List (List V)} {u v : V} :
    H.IsPathFromTo xs as u v ↔
      H.IsPath xs as ∧ xs.head? = some u ∧ xs.getLast? = some v := .rfl

/-- Extract `H.IsPath xs as` from `H.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.isPath {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) : H.IsPath xs as := h.1

/-- Extract `xs.head? = some u` from `H.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.head? {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) : xs.head? = some u := h.2.1

/-- Extract `xs.getLast? = some v` from `H.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.getLast? {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) : xs.getLast? = some v :=
  h.2.2

/-- The vertex list of a path from `u` to `v` in `H` is nonempty. -/
theorem IsPathFromTo.ne_nil {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) : xs ≠ [] := h.1.ne_nil

/-- The vertex list of a path from `u` to `v` in `H` is duplicate-free. -/
theorem IsPathFromTo.nodup_vertices {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) : xs.Nodup :=
  h.1.nodup_vertices

/-- The arc list of a path from `u` to `v` in `H` is duplicate-free. -/
theorem IsPathFromTo.nodup_arcs {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) : as.Nodup :=
  h.1.nodup_arcs

/-- The arc list length plus one equals the vertex list length for `H.IsPathFromTo xs as u v`. -/
theorem IsPathFromTo.length_succ_eq {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) :
    as.length + 1 = xs.length := h.1.length_succ_eq

/-- Every singleton vertex list `[u]` with empty arc list `[]` is a path from `u` to `u` in `H`.
-/
theorem isPathFromTo_singleton (H : MultipartiteHypertournament k part) (u : V) :
    H.IsPathFromTo [u] [] u u := by
  simp [isPathFromTo_iff, isPath_iff]

/-- Any cross-part arc `a ∈ H.arcsBetween u v` yields a `1`-arc path `([u, v], [a])` from `u`
to `v`. -/
theorem isPathFromTo_pair {H : MultipartiteHypertournament k part} {u v : V} {a : List V}
    (ha : a ∈ H.arcsBetween u v) : H.IsPathFromTo [u, v] [a] u v :=
  let huv : u ≠ v := H.ne_of_mem_arcsBetween ha
  ⟨⟨by simp, by simp [huv], by simp, .cons ha .nil⟩, rfl, rfl⟩

/-- Any two distinct cross-part arcs `a₁ ∈ H.arcsBetween u w` and `a₂ ∈ H.arcsBetween w v` with
`u ≠ v` yield a `2`-arc path `([u, w, v], [a₁, a₂])` from `u` to `v`. -/
theorem isPathFromTo_triple {H : MultipartiteHypertournament k part} {u w v : V}
    {a₁ a₂ : List V} (huw : a₁ ∈ H.arcsBetween u w) (hwv : a₂ ∈ H.arcsBetween w v)
    (hne_uv : u ≠ v) (hne_a : a₁ ≠ a₂) :
    H.IsPathFromTo [u, w, v] [a₁, a₂] u v :=
  let huw_ne : u ≠ w := H.ne_of_mem_arcsBetween huw
  let hwv_ne : w ≠ v := H.ne_of_mem_arcsBetween hwv
  ⟨⟨by simp, by simp [huw_ne, hwv_ne, hne_uv], by simp [hne_a], .cons huw (.cons hwv .nil)⟩,
    rfl, rfl⟩

/-- Appending a fresh vertex `v` and fresh cross-part arc `a ∈ H.arcsBetween w v` extends a path
from `u` to `w` to a path from `u` to `v`. -/
theorem IsPathFromTo.concat {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u w v : V} {a : List V} (h : H.IsPathFromTo xs as u w)
    (ha : a ∈ H.arcsBetween w v) (hv : v ∉ xs) (has : a ∉ as) :
    H.IsPathFromTo (xs ++ [v]) (as ++ [a]) u v := by
  have hlast : xs.getLast h.ne_nil = w := by
    have := h.getLast?
    rw [List.getLast?_eq_some_getLast h.ne_nil, Option.some.injEq] at this
    exact this
  refine ⟨⟨by simp, List.nodup_append.mpr ⟨h.nodup_vertices, List.nodup_singleton v,
      fun x hx y hy hxy ↦ hv (by simpa [hxy, show y = v by simpa using hy] using hx)⟩,
    List.nodup_append.mpr ⟨h.nodup_arcs, List.nodup_singleton a,
      fun x hx y hy hxy ↦ has (by simpa [hxy, show y = a by simpa using hy] using hx)⟩, ?_⟩,
    by rw [List.head?_append_of_ne_nil _ h.ne_nil, h.head?], List.getLast?_concat⟩
  rw [zip_append_singleton_tail xs h.ne_nil v, hlast]
  exact forall₂_append h.isPath.forall₂ (.cons ha .nil)

/-- Construct a directed path `(List.ofFn f, List.ofFn g)` from `f 0` to `f (Fin.last m)` in `H`
from injective vertex and arc indexings satisfying step containment. -/
theorem isPathFromTo_of_fin {H : MultipartiteHypertournament k part} {m : ℕ}
    {f : Fin (m + 1) → V} (hf : Function.Injective f)
    {g : Fin m → List V} (hg : Function.Injective g)
    (hstep : ∀ i : Fin m, g i ∈ H.arcsBetween (f i.castSucc) (f i.succ)) :
    H.IsPathFromTo (List.ofFn f) (List.ofFn g) (f 0) (f (Fin.last m)) :=
  let hhl := list_ofFn_head_last f
  ⟨⟨by simp, List.nodup_ofFn.mpr hf, List.nodup_ofFn.mpr hg,
    forall₂_zip_tail_of_fin hstep⟩, hhl.1, hhl.2⟩

/-- Truncating a path `H.IsPathFromTo xs as u v` at `n ≤ as.length` yields a path from `u` to
`xs[n]`. -/
theorem IsPathFromTo.take {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) {n : ℕ}
    (hn : n ≤ as.length) :
    H.IsPathFromTo (xs.take (n + 1)) (as.take n) u
      (xs[n]'(by have := h.length_succ_eq; omega)) :=
  let hhl := take_head_and_getLast h.head? (by have := h.length_succ_eq; omega)
  ⟨⟨by simp [h.ne_nil], h.nodup_vertices.sublist (List.take_sublist _ _),
    h.nodup_arcs.sublist (List.take_sublist _ _),
    forall₂_zip_tail_take h.length_succ_eq h.isPath.forall₂ hn⟩, hhl.1, hhl.2⟩

/-- Reversing the vertex and arc lists of a path from `u` to `v` in `H` yields a path from `v` to
`u` in `H.reverse`. -/
theorem IsPathFromTo.reverse {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) :
    H.reverse.IsPathFromTo xs.reverse (as.reverse.map List.reverse) v u := by
  refine ⟨⟨by simp [h.ne_nil], List.nodup_reverse.mpr h.nodup_vertices,
    (List.nodup_reverse.mpr h.nodup_arcs).map List.reverse_injective, ?_⟩,
    by rw [List.head?_reverse, h.getLast?], by rw [List.getLast?_reverse, h.head?]⟩
  exact forall₂_zip_tail_reverse (fun {a x y} ha ↦
    by rw [arcsBetween_reverse]; exact ⟨a, ha, rfl⟩) h.isPath.forall₂

/-- Reversal equivalence for directed paths between `H` and `H.reverse`. -/
theorem isPathFromTo_reverse_iff {H : MultipartiteHypertournament k part} {xs : List V}
    {as : List (List V)} {u v : V} :
    H.reverse.IsPathFromTo xs.reverse (as.reverse.map List.reverse) v u ↔
      H.IsPathFromTo xs as u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reverse⟩
  have hrev := h.reverse
  simp only [H.reverse_reverse, List.reverse_reverse, List.map_reverse, List.map_map] at hrev
  simpa [Function.comp_def] using hrev

/-- Transporting a path along a vertex equivalence `e : V ≃ W` yields a path in `H.mapEquiv e`.
-/
theorem IsPathFromTo.mapEquiv (e : V ≃ W) {H : MultipartiteHypertournament k part}
    {xs : List V} {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) :
    (H.mapEquiv e).IsPathFromTo (xs.map e) (as.map (List.map e)) (e u) (e v) := by
  refine ⟨⟨by simp [h.ne_nil], h.nodup_vertices.map e.injective,
    h.nodup_arcs.map (List.map_injective_iff.mpr e.injective), ?_⟩,
    by rw [List.head?_map, h.head?]; rfl, by rw [List.getLast?_map, h.getLast?]; rfl⟩
  exact forall₂_zip_tail_map (fun {a x y} ha ↦ by
    rw [arcsBetween_mapEquiv, e.symm_apply_apply, e.symm_apply_apply]
    exact ⟨a, ha, rfl⟩) h.isPath.forall₂

/-- Pulling back a path in `H.mapEquiv e` along `e.symm` yields a path in `H`. -/
theorem IsPathFromTo.of_mapEquiv {e : V ≃ W} {H : MultipartiteHypertournament k part}
    {xs : List W} {as : List (List W)} {u v : W}
    (h : (H.mapEquiv e).IsPathFromTo xs as u v) :
    H.IsPathFromTo (xs.map e.symm) (as.map (List.map e.symm)) (e.symm u) (e.symm v) := by
  refine ⟨⟨by simp [h.ne_nil], h.nodup_vertices.map e.symm.injective,
    h.nodup_arcs.map (List.map_injective_iff.mpr e.symm.injective), ?_⟩,
    by rw [List.head?_map, h.head?]; rfl, by rw [List.getLast?_map, h.getLast?]; rfl⟩
  refine forall₂_zip_tail_map (fun {b x y} hb ↦ ?_) h.isPath.forall₂
  rw [arcsBetween_mapEquiv] at hb
  rcases hb with ⟨a, ha, rfl⟩
  simpa using ha

/-- Transporting a path along a vertex equivalence `e : V ≃ W` preserves and reflects
`IsPathFromTo`. -/
theorem isPathFromTo_mapEquiv_iff (e : V ≃ W) {H : MultipartiteHypertournament k part}
    {xs : List V} {as : List (List V)} {u v : V} :
    (H.mapEquiv e).IsPathFromTo (xs.map e) (as.map (List.map e)) (e u) (e v) ↔
      H.IsPathFromTo xs as u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  simpa [List.map_map, Function.comp_def, List.map_id'] using h.of_mapEquiv

/-- Relabeling the part-index type along `e : ι ≃ κ` preserves directed paths. -/
theorem IsPathFromTo.compEquiv (e : ι ≃ κ) {H : MultipartiteHypertournament k part}
    {xs : List V} {as : List (List V)} {u v : V} (h : H.IsPathFromTo xs as u v) :
    (H.compEquiv e).IsPathFromTo xs as u v := by
  simpa [isPathFromTo_iff, isPath_iff, arcsBetween_compEquiv] using h

/-- Relabeling the part-index type along `e : ι ≃ κ` preserves and reflects directed paths. -/
theorem isPathFromTo_compEquiv_iff (e : ι ≃ κ) {H : MultipartiteHypertournament k part}
    {xs : List V} {as : List (List V)} {u v : V} :
    (H.compEquiv e).IsPathFromTo xs as u v ↔ H.IsPathFromTo xs as u v := by
  simp [isPathFromTo_iff, isPath_iff, arcsBetween_compEquiv]

/-- A vertex `x` is a `q`-king in a multipartite hypertournament `H` if every vertex `y` is reached
from `x` by a directed cross-part path `(xs, as)` of at most `q` arcs (`as.length ≤ q`). -/
@[expose] def IsQKing (H : MultipartiteHypertournament k part) (q : ℕ) (x : V) : Prop :=
  ∀ y : V, ∃ xs as, H.IsPathFromTo xs as x y ∧ as.length ≤ q

/-- Definitional unfolding of `MultipartiteHypertournament.IsQKing`. -/
lemma isQKing_def (H : MultipartiteHypertournament k part) (q : ℕ) (x : V) :
    H.IsQKing q x = ∀ y : V, ∃ xs as, H.IsPathFromTo xs as x y ∧ as.length ≤ q := rfl

/-- Characterization of `MultipartiteHypertournament.IsQKing`. -/
@[grind =] theorem isQKing_iff {H : MultipartiteHypertournament k part} {q : ℕ}
    {x : V} :
    H.IsQKing q x ↔ ∀ y : V, ∃ xs as, H.IsPathFromTo xs as x y ∧ as.length ≤ q := .rfl

/-- Every `q₁`-king in `H` is a `q₂`-king whenever `q₁ ≤ q₂`. -/
theorem IsQKing.mono {H : MultipartiteHypertournament k part} {q₁ q₂ : ℕ} {x : V}
    (hq : q₁ ≤ q₂) (hx : H.IsQKing q₁ x) : H.IsQKing q₂ x :=
  fun y ↦ let ⟨xs, as, hpath, hlen⟩ := hx y; ⟨xs, as, hpath, hlen.trans hq⟩

/-- Reversal duality for `q`-kings in multipartite hypertournaments. -/
theorem isQKing_reverse_iff (H : MultipartiteHypertournament k part) (q : ℕ) (x : V) :
    H.reverse.IsQKing q x ↔
      ∀ y : V, ∃ xs as, H.IsPathFromTo xs as y x ∧ as.length ≤ q := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h y
    have hrev := hpath.reverse
    rw [H.reverse_reverse] at hrev
    exact ⟨xs.reverse, as.reverse.map List.reverse, hrev, by simpa using hlen⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h y
    exact ⟨xs.reverse, as.reverse.map List.reverse, hpath.reverse, by simpa using hlen⟩

/-- Vertex equivalences preserve and reflect `q`-kings in multipartite hypertournaments. -/
theorem isQKing_mapEquiv_iff (e : V ≃ W) (H : MultipartiteHypertournament k part)
    (q : ℕ) (x : V) : (H.mapEquiv e).IsQKing q (e x) ↔ H.IsQKing q x := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h (e y)
    have h' := hpath.of_mapEquiv
    rw [e.symm_apply_apply, e.symm_apply_apply] at h'
    exact ⟨xs.map e.symm, as.map (List.map e.symm), h', by simpa using hlen⟩
  · obtain ⟨xs, as, hpath, hlen⟩ := h (e.symm y)
    have h' := hpath.mapEquiv e
    rw [e.apply_symm_apply] at h'
    exact ⟨xs.map e, as.map (List.map e), h', by simpa using hlen⟩

/-- Part-index relabeling preserves and reflects `q`-kings in multipartite hypertournaments. -/
theorem isQKing_compEquiv_iff (e : ι ≃ κ) (H : MultipartiteHypertournament k part)
    (q : ℕ) (x : V) : (H.compEquiv e).IsQKing q x ↔ H.IsQKing q x := by
  simp only [isQKing_iff, isPathFromTo_compEquiv_iff]

/-- Every directed path in `T` lifts to a directed path in `ofHypertournament T part hsurj hnt`
when `part` is injective. -/
theorem IsPathFromTo.ofHypertournament {T : Hypertournament k V} {part : V → ι}
    (hinj : Function.Injective part) (hsurj : Function.Surjective part)
    (hnt : Nontrivial ι) {xs : List V} {as : List (List V)} {u v : V}
    (h : T.IsPathFromTo xs as u v) :
    (ofHypertournament T part hsurj hnt).IsPathFromTo xs as u v := by
  refine ⟨⟨h.ne_nil, h.nodup_vertices, h.nodup_arcs, h.isPath.forall₂.imp fun a p ha ↦ ?_⟩,
    h.head?, h.getLast?⟩
  have hne : p.1 ≠ p.2 := ha.2.ne (T.nodup_of_mem_arcs ha.1)
  rwa [arcsBetween_ofHypertournament (T := T) (part := part) hsurj hnt (hinj.ne hne)]

/-- Every directed path in `ofHypertournament T part hsurj hnt` forgets to a directed path in `T`.
-/
theorem IsPathFromTo.toHypertournament {T : Hypertournament k V} {part : V → ι}
    {hsurj : Function.Surjective part} {hnt : Nontrivial ι}
    {xs : List V} {as : List (List V)} {u v : V}
    (h : (MultipartiteHypertournament.ofHypertournament T part hsurj hnt).IsPathFromTo
      xs as u v) :
    T.IsPathFromTo xs as u v := by
  refine ⟨⟨h.ne_nil, h.nodup_vertices, h.nodup_arcs, h.isPath.forall₂.imp fun a p ha ↦ ?_⟩,
    h.head?, h.getLast?⟩
  have hpart : part p.1 ≠ part p.2 := ha.2.1
  rwa [← arcsBetween_ofHypertournament (T := T) (part := part) hsurj hnt hpart]

/-- When `part` is injective, any `q`-king of `T` remains a `q`-king of
`ofHypertournament T part hsurj hnt`. -/
theorem isQKing_ofHypertournament_of_injective {T : Hypertournament k V} {part : V → ι}
    (hinj : Function.Injective part) (hsurj : Function.Surjective part)
    (hnt : Nontrivial ι) {q : ℕ} {x : V} (hx : T.IsQKing q x) :
    (ofHypertournament T part hsurj hnt).IsQKing q x :=
  fun y ↦ let ⟨xs, as, hpath, hlen⟩ := hx y
    ⟨xs, as, IsPathFromTo.ofHypertournament hinj hsurj hnt hpath, hlen⟩

/-- For `k = 2`, `x` is a `q`-king in a binary multipartite hypertournament `H` if and only if
`x` is a `q`-king in its underlying multipartite tournament `H.toDigraph`. -/
theorem toDigraph_isQKing_iff (H : MultipartiteHypertournament 2 part) (q : ℕ) (x : V) :
    H.IsQKing q x ↔ H.toDigraph.IsQKing q x := by
  rw [isQKing_iff, Digraph.isQKing_iff_forall_exists_arrowWalk_isPath]
  refine forall_congr' fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, as, hpath, hlen⟩
    have hchain : xs.IsChain H.toDigraph.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i < as.length := by have := hpath.length_succ_eq; omega
      have hmem := hpath.isPath.step_mem_arcsBetween hi'
      exact (H.toDigraph_adj_iff_arcsBetween_nonempty _ _).mpr ⟨as[i]'hi', hmem⟩
    have hed : H.toDigraph.edist x y ≤ (as.length : ℕ∞) :=
      edist_le_of_chain_endpoints hchain hpath.head? hpath.getLast? hpath.length_succ_eq
    obtain ⟨p, hp, hplen⟩ :=
      Digraph.edist_le_iff_exists_isPath.mp (hed.trans (Nat.cast_le.mpr hlen))
    exact ⟨p, hp, hplen⟩
  · rintro ⟨p, hp, hplen⟩
    obtain ⟨hne, hnod, has_nod, hchain, hh, hl, hlen⟩ := arrowWalk_isPath_zip_tail_spec p hp
    let xs := p.vertices
    let as := (xs.zip xs.tail).map fun u ↦ [u.1, u.2]
    refine ⟨xs, as, ⟨⟨hne, hnod, has_nod, ?_⟩, hh, hl⟩, hlen.symm ▸ hplen⟩
    rw [List.forall₂_map_left_iff]
    refine forall₂_of_getElem rfl fun i hi _ ↦ ?_
    have hadj : H.toDigraph.Adj (xs.zip xs.tail)[i].1 (xs.zip xs.tail)[i].2 :=
      hchain _ (List.getElem_mem hi)
    have hpre : Hypertournament.Precedes [(xs.zip xs.tail)[i].1, (xs.zip xs.tail)[i].2]
        (xs.zip xs.tail)[i].1 (xs.zip xs.tail)[i].2 :=
      (Hypertournament.precedes_iff _ _ _).mpr (List.Sublist.refl _)
    have harc : [(xs.zip xs.tail)[i].1, (xs.zip xs.tail)[i].2] ∈ H.arcs :=
      (H.toDigraph_adj _ _).mp hadj
    exact ⟨harc, H.part_ne_of_precedes harc hpre, hpre⟩

end PathsAndKings

/-! ### 4. Transmitter $2$-King Theorem and Sharpness Witnesses -/

section TransmitterTwoKing

variable {k : ℕ} {V ι : Type*} {part : V → ι}

/-- In a finite multipartite `k`-hypertournament `H` with `2 ≤ k < Fintype.card V` and at most
one transmitter, any transmitter `s` is a `2`-king of `H`. -/
theorem isQKing_two_of_isTransmitter [Fintype V] {H : MultipartiteHypertournament k part}
    (hk : 2 ≤ k) (hlt : k < Fintype.card V)
    (hsub : {v : V | H.IsTransmitter v}.Subsingleton) {s : V} (hs : H.IsTransmitter s) :
    H.IsQKing 2 s := by
  intro y
  by_cases hys : y = s
  · rw [hys]; exact ⟨[s], [], H.isPathFromTo_singleton s, by simp⟩
  by_cases hpart : part y = part s
  · have hny : ¬ H.IsTransmitter y := fun hy ↦ hys (hsub hy hs)
    rw [isTransmitter_iff] at hny
    push Not at hny
    obtain ⟨u, huy_part, e₁, he₁⟩ := hny
    have hus_part : part u ≠ part s := hpart ▸ huy_part
    have hex_e₂ : ∃ e₂ ∈ H.arcsBetween s u, e₂ ≠ e₁ := by
      rcases Nat.eq_or_lt_of_le hk with hk2 | hk3
      · obtain ⟨e₂, he₂⟩ := hs.arcsBetween_nonempty hk hlt.le hus_part
        have hlen1 : e₁.length = 2 := hk2 ▸ H.length_of_mem_arcs he₁.1
        have hlen2 : e₂.length = 2 := hk2 ▸ H.length_of_mem_arcs he₂.1
        have he₁_eq : e₁ = [u, y] :=
          (((Hypertournament.precedes_iff e₁ u y).mp he₁.2.2).eq_of_length
            (by simp [hlen1])).symm
        have he₂_eq : e₂ = [s, u] :=
          (((Hypertournament.precedes_iff e₂ s u).mp he₂.2.2).eq_of_length
            (by simp [hlen2])).symm
        refine ⟨e₂, he₂, fun h_eq ↦ ?_⟩
        rw [he₁_eq, he₂_eq] at h_eq
        exact hus_part (congrArg part (List.cons.inj h_eq).1.symm)
      · have htwo_le : 2 ≤ (H.arcsBetween s u).ncard := by
          rw [hs.ncard_arcsBetween_eq hk hus_part]
          have hchoose : Fintype.card V - 2 = (k - 3) + (Fintype.card V - (k + 1)) + 2 := by
            omega
          rw [hchoose, show k - 2 = (k - 3) + 1 by omega]
          exact two_le_choose_add (k - 3) (Fintype.card V - (k + 1))
        by_contra hno
        push Not at hno
        have hsub_singleton : H.arcsBetween s u ⊆ ({e₁} : Set (List V)) := fun a ha ↦ hno a ha
        have hle1 : (H.arcsBetween s u).ncard ≤ 1 := by
          simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub_singleton (Set.toFinite _)
        omega
    obtain ⟨e₂, he₂, hne_e⟩ := hex_e₂
    exact ⟨[s, u, y], [e₂, e₁], H.isPathFromTo_triple he₂ he₁ (Ne.symm hys) hne_e, by simp⟩
  · obtain ⟨a, ha⟩ := hs.arcsBetween_nonempty hk hlt.le hpart
    exact ⟨[s, y], [a], H.isPathFromTo_pair ha, by simp⟩

end TransmitterTwoKing

end MultipartiteHypertournament

section Witnesses

namespace Hypertournament

private lemma fin4_erase_cases_ht {S : Finset (Fin 4)} (hS : S.card = 3) :
    S = {0, 1, 2} ∨ S = {1, 2, 3} ∨ S = {2, 3, 0} ∨ S = {3, 0, 1} := by
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcompl
  have hSy : S = Finset.univ.erase y := by
    ext x
    have hx : x ∈ Finset.univ \ S ↔ x = y := by rw [hy, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hx ⊢
    tauto
  rw [hSy]
  fin_cases y
  · exact .inr (.inl (by decide))
  · exact .inr (.inr (.inl (by decide)))
  · exact .inr (.inr (.inr (by decide)))
  · exact .inl (by decide)

private lemma not_isQKing_of_forall_arcsBetween_eq_empty {k : ℕ} {V : Type*} [Nontrivial V]
    {T : Hypertournament k V} (h : ∀ u w : V, T.arcsBetween u w = ∅) (q : ℕ) (v : V) :
    ¬ T.IsQKing q v := by
  intro hking
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨xs, as, hpath, -⟩ := hking w
  have hxs_len := two_le_length_of_head_ne_last hpath.ne_nil hpath.head? hpath.getLast? hw.symm
  have has_pos : 0 < as.length := by have := hpath.length_succ_eq; omega
  have hmem := hpath.isPath.step_mem_arcsBetween (i := 0) has_pos
  rw [h] at hmem
  exact hmem

/-- Positive witness on `Fin 4`: the cyclic `3`-hypertournament on `Fin 4` with arcs
`{[0, 1, 2], [1, 2, 3], [2, 3, 0], [3, 0, 1]}` admits a `2`-king (in fact every vertex is a
`2`-king) while no vertex is a `1`-king, witnessing non-vacuity and tightness of `q = 2` in
`Hypertournament.exists_isQKing_two`. -/
theorem exists_fin_four_three_ht_isQKing_two :
    ∃ T : Hypertournament 3 (Fin 4),
      (∃ v : Fin 4, T.IsQKing 2 v) ∧ (∀ v : Fin 4, ¬ T.IsQKing 1 v) := by
  let arcs4 : Set (List (Fin 4)) := {[0, 1, 2], [1, 2, 3], [2, 3, 0], [3, 0, 1]}
  let T : Hypertournament 3 (Fin 4) :=
    { arcs := arcs4
      arc_valid := by rintro a (rfl | rfl | rfl | rfl) <;> decide
      unique_arc S hS := by
        rcases fin4_erase_cases_ht hS with rfl | rfl | rfl | rfl
        · refine ⟨[0, 1, 2], ⟨by simp [arcs4], fun x ↦ by simp⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · rfl
          all_goals exact absurd ((hb 3).mp (by simp)) (by decide)
        · refine ⟨[1, 2, 3], ⟨by simp [arcs4], fun x ↦ by simp⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · exact absurd ((hb 0).mp (by simp)) (by decide)
          · rfl
          all_goals exact absurd ((hb 0).mp (by simp)) (by decide)
        · refine ⟨[2, 3, 0], ⟨by simp [arcs4], fun x ↦ by simp [or_comm]⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · exact absurd ((hb 1).mp (by simp)) (by decide)
          · exact absurd ((hb 1).mp (by simp)) (by decide)
          · rfl
          · exact absurd ((hb 1).mp (by simp)) (by decide)
        · refine ⟨[3, 0, 1], ⟨by simp [arcs4], fun x ↦ by simp [or_comm]⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · exact absurd ((hb 2).mp (by simp)) (by decide)
          · exact absurd ((hb 2).mp (by simp)) (by decide)
          · exact absurd ((hb 2).mp (by simp)) (by decide)
          · rfl }
  have hking : T.IsQKing 2 0 := by
    intro y
    have h01 : [0, 1, 2] ∈ T.arcsBetween 0 1 :=
      ⟨by simp [T, arcs4], (precedes_iff [0, 1, 2] 0 1).mpr (by decide)⟩
    have h02 : [0, 1, 2] ∈ T.arcsBetween 0 2 :=
      ⟨by simp [T, arcs4], (precedes_iff [0, 1, 2] 0 2).mpr (by decide)⟩
    have h13 : [1, 2, 3] ∈ T.arcsBetween 1 3 :=
      ⟨by simp [T, arcs4], (precedes_iff [1, 2, 3] 1 3).mpr (by decide)⟩
    fin_cases y
    · exact ⟨[0], [], T.isPathFromTo_singleton 0, by simp⟩
    · exact ⟨[0, 1], [[0, 1, 2]], T.isPathFromTo_pair h01, by simp⟩
    · exact ⟨[0, 2], [[0, 1, 2]], T.isPathFromTo_pair h02, by simp⟩
    · exact ⟨[0, 1, 3], [[0, 1, 2], [1, 2, 3]],
        T.isPathFromTo_triple h01 h13 (by decide) (by decide), by simp⟩
  have hno1 : ∀ v : Fin 4, ¬ T.IsQKing 1 v := by
    intro v hv
    let w : Fin 4 := v + 3
    have hvw : v ≠ w := by fin_cases v <;> decide
    obtain ⟨xs, as, hpath, hlen⟩ := hv w
    have hsucc := hpath.length_succ_eq
    have hxs_eq : xs = [v, w] :=
      eq_pair_of_head_getLast_length_le_two hpath.ne_nil hpath.head? hpath.getLast? hvw
        (by omega)
    have has_eq1 : as.length = 1 := by
      have hlen2 := two_le_length_of_head_ne_last hpath.ne_nil hpath.head? hpath.getLast? hvw
      omega
    have hstep := hpath.isPath.step_mem_arcsBetween (i := 0) (by omega)
    have hmem_a : as[0] ∈ arcs4 := hstep.1
    have hpre : [v, w] <+ as[0] := by
      have := hstep.2
      simp only [hxs_eq, List.getElem_cons_zero, List.getElem_cons_succ, precedes_iff] at this
      exact this
    rcases hmem_a with ha | ha | ha | ha <;> rw [ha] at hpre <;> revert hpre <;>
      fin_cases v <;> decide
  exact ⟨T, ⟨0, hking⟩, hno1⟩

/-- Negative boundary witness for `k ≤ Fintype.card V`: on `Fin 2`, a `3`-hypertournament
exists and has no `q`-king for any `q`. -/
theorem exists_fin_two_three_ht_no_qKing :
    ∃ T : Hypertournament 3 (Fin 2), ∀ (q : ℕ) (v : Fin 2), ¬ T.IsQKing q v := by
  let T : Hypertournament 3 (Fin 2) := ofLinearOrder inferInstance 3
  refine ⟨T, not_isQKing_of_forall_arcsBetween_eq_empty fun u w ↦ ?_⟩
  ext a
  simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha _
  have hle : a.toFinset.card ≤ (Finset.univ : Finset (Fin 2)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [T.toFinset_card_of_mem_arcs ha, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Negative boundary witness for `2 ≤ k`: on `Fin 2`, a `1`-hypertournament exists and has no
`q`-king for any `q`. -/
theorem exists_fin_two_one_ht_no_qKing :
    ∃ T : Hypertournament 1 (Fin 2), ∀ (q : ℕ) (v : Fin 2), ¬ T.IsQKing q v :=
  ⟨ofLinearOrder inferInstance 1,
    not_isQKing_of_forall_arcsBetween_eq_empty fun u w ↦
      arcsBetween_eq_empty_of_lt_two (by decide) u w⟩

end Hypertournament

namespace MultipartiteHypertournament

/-- Sharpness witness on `Fin 3` for `k < Fintype.card V` in
`MultipartiteHypertournament.isQKing_two_of_isTransmitter`: with `k = 3` and `Bool` parts
`{0, 1}` and `{2}`, the multipartite `3`-hypertournament with unique arc `[0, 2, 1]` has `0` as
its unique transmitter, yet `¬ H.IsQKing q 0` for every `q`. -/
theorem exists_fin_three_transmitter_not_isQKing :
    let part : Fin 3 → Bool := fun x ↦ decide (x = 2)
    ∃ H : MultipartiteHypertournament 3 part,
      H.IsTransmitter 0 ∧ (∀ v : Fin 3, H.IsTransmitter v → v = 0) ∧
        ∀ q : ℕ, ¬ H.IsQKing q 0 := by
  let part : Fin 3 → Bool := fun x ↦ decide (x = 2)
  have hsurj : Function.Surjective part := fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
  let H : MultipartiteHypertournament 3 part :=
    { arcs := {[0, 2, 1]}
      arc_valid := by rintro a rfl; decide
      unique_arc S hS _ := by
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
        subst hSu
        refine ⟨[0, 2, 1], ⟨rfl, fun x ↦ by fin_cases x <;> decide⟩, ?_⟩
        rintro b ⟨rfl, _⟩
        rfl
      not_same_part := by
        rintro a rfl ⟨i, hi⟩
        cases i
        · exact absurd (hi 2 (by simp)) (by decide)
        · exact absurd (hi 0 (by simp)) (by decide)
      surjective := hsurj
      nontrivial := inferInstance }
  have h0 : H.IsTransmitter 0 := by
    rw [isTransmitter_iff]
    intro u _
    ext a
    simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha _ hpre
    change a = [0, 2, 1] at ha
    subst ha
    revert hpre
    rw [Hypertournament.precedes_iff]
    fin_cases u <;> decide
  have huniq : ∀ v : Fin 3, H.IsTransmitter v → v = 0 := by
    intro v hv
    fin_cases v <;> dsimp at hv
    · rfl
    · have hmem : [0, 2, 1] ∈ H.arcsBetween 2 1 :=
        ⟨rfl, by decide, (Hypertournament.precedes_iff [0, 2, 1] 2 1).mpr (by decide)⟩
      have hemp := hv.arcsBetween_eq_empty 2
      rw [hemp] at hmem
      exact False.elim hmem
    · have hmem : [0, 2, 1] ∈ H.arcsBetween 0 2 :=
        ⟨rfl, by decide, (Hypertournament.precedes_iff [0, 2, 1] 0 2).mpr (by decide)⟩
      have hemp := hv.arcsBetween_eq_empty 0
      rw [hemp] at hmem
      exact False.elim hmem
  have hno_king : ∀ q : ℕ, ¬ H.IsQKing q 0 := by
    intro q hking
    obtain ⟨xs, as, hpath, -⟩ := hking 1
    have hsucc := hpath.length_succ_eq
    have hxs_len := two_le_length_of_head_ne_last hpath.ne_nil hpath.head? hpath.getLast?
      (by decide)
    have has_pos : 0 < as.length := by omega
    have has_le1 : as.length ≤ 1 := by
      rcases as with _ | ⟨a₀, _ | ⟨a₁, rest⟩⟩
      · simp
      · simp
      · have h0 : a₀ = [0, 2, 1] := hpath.isPath.step_mem_arcsBetween (i := 0) (by simp) |>.1
        have h1 : a₁ = [0, 2, 1] := hpath.isPath.step_mem_arcsBetween (i := 1) (by simp) |>.1
        have hnod := hpath.nodup_arcs
        rw [h0, h1, List.nodup_cons] at hnod
        exact (hnod.1 (by simp)).elim
    have hxs_eq : xs = [0, 1] :=
      eq_pair_of_head_getLast_length_le_two hpath.ne_nil hpath.head? hpath.getLast?
        (by decide) (by omega)
    have hstep := hpath.isPath.step_mem_arcsBetween (i := 0) has_pos
    have hpart01 : part 0 ≠ part 1 := by
      simpa [hxs_eq] using hstep.2.1
    exact hpart01 (by decide)
  exact ⟨H, h0, huniq, hno_king⟩

/-- Positive joint non-vacuity witness on `Fin 4`: deleting monochromatic triples from the ordinal
`3`-hypertournament on `Fin 4` with `Bool` parts `{0, 2}` and `{1, 3}` produces a multipartite
`3`-hypertournament in which `0` is the unique transmitter (`{v | H.IsTransmitter v} = {0}`) and
a `2`-king (`H.IsQKing 2 0`), while `¬ H.IsQKing 1 0` (since `part 0 = part 2`) and no other
vertex is a `q`-king for any `q`. -/
theorem exists_fin_four_unique_transmitter_isQKing_two :
    let part : Fin 4 → Bool := fun x ↦ decide (x = 0 ∨ x = 2)
    ∃ H : MultipartiteHypertournament 3 part,
      H.IsTransmitter 0 ∧ {v : Fin 4 | H.IsTransmitter v}.Subsingleton ∧
        H.IsQKing 2 0 ∧ ¬ H.IsQKing 1 0 ∧ ∀ v : Fin 4, v ≠ 0 → ∀ q : ℕ, ¬ H.IsQKing q v := by
  let part : Fin 4 → Bool := fun x ↦ decide (x = 0 ∨ x = 2)
  have hsurj : Function.Surjective part := fun b ↦ by cases b <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  let T : Hypertournament 3 (Fin 4) := Hypertournament.ofLinearOrder inferInstance 3
  let H : MultipartiteHypertournament 3 part := ofHypertournament T part hsurj inferInstance
  have h012 : [0, 1, 2] ∈ H.arcs := by
    rw [mem_arcs_ofHypertournament]
    refine ⟨Hypertournament.mem_arcs_ofLinearOrder.mpr (by decide), ?_⟩
    rintro ⟨i, hi⟩
    cases i
    · exact absurd (hi 0 (by simp)) (by decide)
    · exact absurd (hi 1 (by simp)) (by decide)
  have h013 : [0, 1, 3] ∈ H.arcs := by
    rw [mem_arcs_ofHypertournament]
    refine ⟨Hypertournament.mem_arcs_ofLinearOrder.mpr (by decide), ?_⟩
    rintro ⟨i, hi⟩
    cases i
    · exact absurd (hi 0 (by simp)) (by decide)
    · exact absurd (hi 1 (by simp)) (by decide)
  have ht0 : H.IsTransmitter 0 := by
    rw [isTransmitter_iff]
    intro u _
    ext a
    simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha _ hpre
    rw [mem_arcs_ofHypertournament] at ha
    have hlt := ((Hypertournament.precedes_of_mem_arcs_ofLinearOrder ha.1).mp hpre).2.2
    exact Nat.not_lt_zero u.1 hlt
  have hsub : {v : Fin 4 | H.IsTransmitter v}.Subsingleton := by
    have hnot : ∀ v : Fin 4, v ≠ 0 → ¬ H.IsTransmitter v := by
      intro v hv_ne hv
      fin_cases v <;> dsimp at hv hv_ne
      · exact (hv_ne rfl).elim
      · have hmem : [0, 1, 2] ∈ H.arcsBetween 0 1 :=
          ⟨h012, by decide, (Hypertournament.precedes_iff [0, 1, 2] 0 1).mpr (by decide)⟩
        have hemp := hv.arcsBetween_eq_empty 0
        rw [hemp] at hmem
        exact hmem
      · have hmem : [0, 1, 2] ∈ H.arcsBetween 1 2 :=
          ⟨h012, by decide, (Hypertournament.precedes_iff [0, 1, 2] 1 2).mpr (by decide)⟩
        have hemp := hv.arcsBetween_eq_empty 1
        rw [hemp] at hmem
        exact hmem
      · have hmem : [0, 1, 3] ∈ H.arcsBetween 0 3 :=
          ⟨h013, by decide, (Hypertournament.precedes_iff [0, 1, 3] 0 3).mpr (by decide)⟩
        have hemp := hv.arcsBetween_eq_empty 0
        rw [hemp] at hmem
        exact hmem
    intro x hx y hy
    by_contra hxy
    by_cases hx0 : x = 0
    · exact hnot y (hx0 ▸ Ne.symm hxy) hy
    · exact hnot x hx0 hx
  have hking : H.IsQKing 2 0 :=
    H.isQKing_two_of_isTransmitter (by decide) (by decide) hsub ht0
  have hnot1 : ¬ H.IsQKing 1 0 := by
    intro hk1
    obtain ⟨xs, as, hpath, hlen⟩ := hk1 2
    have hsucc := hpath.length_succ_eq
    have hxs_eq : xs = [0, 2] :=
      eq_pair_of_head_getLast_length_le_two hpath.ne_nil hpath.head? hpath.getLast?
        (by decide) (by omega)
    have has_pos : 0 < as.length := by
      rw [hxs_eq] at hsucc
      simp only [List.length_cons, List.length_nil] at hsucc
      omega
    have hstep := hpath.isPath.step_mem_arcsBetween (i := 0) has_pos
    have hpart02 : part 0 ≠ part 2 := by simpa [hxs_eq] using hstep.2.1
    exact hpart02 (by decide)
  have hother : ∀ v : Fin 4, v ≠ 0 → ∀ q : ℕ, ¬ H.IsQKing q v := by
    intro v hv q hkv
    obtain ⟨xs, as, hpath, -⟩ := hkv 0
    have hsucc := hpath.length_succ_eq
    have hxs_len := two_le_length_of_head_ne_last hpath.ne_nil hpath.head? hpath.getLast? hv
    have _has_pos : 0 < as.length := by omega
    have hstep := hpath.isPath.step_mem_arcsBetween (i := as.length - 1) (by omega)
    have hlast_eq : xs[as.length]'(by omega) = 0 := by
      have hl := hpath.getLast?
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hl
      simpa [show xs.length - 1 = as.length by omega] using hl
    simp only [show as.length - 1 + 1 = as.length by omega, hlast_eq] at hstep
    rw [ht0.arcsBetween_eq_empty _] at hstep
    exact hstep
  exact ⟨H, ht0, hsub, hking, hnot1, hother⟩

end MultipartiteHypertournament

end Witnesses

end PaperLib
