module

public import PaperLib.Combinatorics.ImpartialGame.Grundy

/-!
# Conway–Paterson Sprouts, Move Bounds, Base Cases, and the Sprouts Conjecture

This module formalizes Conway and Paterson's planar normal-play impartial game of **Sprouts** on
Mathlib's canonical directed-graph carrier `Digraph SproutsPos`, building on the game-digraph
height, P/N-position, and remoteness API from `PaperLib.Combinatorics.ImpartialGame.Remoteness`
and the Conway pre-game and Sprague–Grundy nimber API from
`PaperLib.Combinatorics.ImpartialGame.Grundy`.

## Main definitions

* `PaperLib.Digraph.SproutsPos`: planar facial-corner Sprouts position recording vertex count,
  undirected edge segments, and facial boundary corner-incidence walks.
* `PaperLib.Digraph.SproutsPos.degree`, `PaperLib.Digraph.SproutsPos.canConnect`,
  `PaperLib.Digraph.sproutsInit`: combinatorial vertex degree, subcubic connection guard, and the
  `n`-spot starting position.
* `PaperLib.Digraph.SproutsMoveParam`, `PaperLib.Digraph.applySproutsMove`,
  `PaperLib.Digraph.SproutsStep`, `PaperLib.Digraph.sproutsDigraph`: planar merge, loop, and chord
  move execution, single-step transition relation, and impartial game digraph.
* `PaperLib.Digraph.sproutsPotential`: remaining-lives potential
  `∑ u ∈ Finset.range p.numVerts, (3 - p.degree u)`.
* `PaperLib.Digraph.SproutsPlayer1Wins`, `PaperLib.Digraph.SproutsPlayer2Wins`,
  `PaperLib.Digraph.sproutsPGame`, `PaperLib.Digraph.sproutsNimber`: normal-play winning
  predicates, Conway pre-game realization, and natural-number Sprague–Grundy nimber.
* `PaperLib.Digraph.SproutsConjecture`: the open conjecture that the first player wins `n`-spot
  normal-play Sprouts if and only if `n % 6 ∈ {3, 4, 5}`.

## Main results

* `PaperLib.Digraph.SproutsStep.degree_numVerts`,
  `PaperLib.Digraph.SproutsStep.sproutsPotential_add_one`,
  `PaperLib.Digraph.SproutsStep.one_le_sproutsPotential`: newly created midpoint degree `2`, exact
  unit-drop potential law, and positive residual potential after every move.
* `PaperLib.Digraph.sproutsWellFounded`, `PaperLib.Digraph.sproutsIsOutLocallyFinite`:
  well-foundedness of reverse moves and out-local finiteness of `PaperLib.Digraph.sproutsDigraph`.
* `PaperLib.Digraph.sproutsHeight_lt_three_mul`, `PaperLib.Digraph.sproutsHeight_le`:
  Conway–Paterson upper bound `height ≤ 3 * n - 1` for `1 ≤ n`.
* `PaperLib.Digraph.sproutsPlayer1Wins_iff_not_sproutsPlayer2Wins`,
  `PaperLib.Digraph.sproutsPlayer1Wins_iff_toPGame_fuzzy_zero`,
  `PaperLib.Digraph.sproutsPlayer2Wins_iff_toPGame_equiv_zero`,
  `PaperLib.Digraph.sproutsPlayer1Wins_iff_sproutsNimber_pos`,
  `PaperLib.Digraph.sproutsPlayer2Wins_iff_sproutsNimber_eq_zero`: determinacy and Conway
  pre-game / nimber outcome equivalences.
* `PaperLib.Digraph.sproutsHeight_zero`, `PaperLib.Digraph.sproutsPlayer2Wins_zero`,
  `PaperLib.Digraph.not_sproutsPlayer1Wins_zero`, `PaperLib.Digraph.sproutsHeight_one`,
  `PaperLib.Digraph.sproutsPlayer2Wins_one`, `PaperLib.Digraph.not_sproutsPlayer1Wins_one`,
  `PaperLib.Digraph.sproutsRemoteness_zero`, `PaperLib.Digraph.sproutsRemoteness_one`: exact base
  cases `n = 0` and `n = 1`.
* `PaperLib.Digraph.SproutsConjecture.sproutsPlayer1Wins_iff`,
  `PaperLib.Digraph.SproutsConjecture.sproutsPlayer2Wins_iff`,
  `PaperLib.Digraph.sproutsPlayer1Wins_zero_iff_mod_six`,
  `PaperLib.Digraph.sproutsPlayer1Wins_one_iff_mod_six`: conditional modulo-`6` characterizations
  and unconditional verifications at `n = 0, 1`.

## References

* J. H. Conway, *On Numbers and Games*, 2nd ed., A K Peters/CRC Press, 2000,
  DOI `10.1201/9781439864159`.
* E. R. Berlekamp, J. H. Conway, and R. K. Guy, *Winning Ways for Your Mathematical Plays*,
  A K Peters/CRC Press, 2018, DOI `10.1201/9780429487330`.
* G. D. Prichett, *The Game of Sprouts*, The Two-Year College Mathematics Journal **7** (1976),
  no. 4, 21–25, DOI `10.2307/3027053`.
* M. Copper, *Graph Theory and the Game of Sprouts*, Amer. Math. Monthly **100** (1993), no. 5,
  478–482, DOI `10.1080/00029890.1993.11990436`.
* J. Lemoine and S. Viennot, *Computer analysis of Sprouts with nimbers*, in
  *Games of No Chance 4*, Cambridge University Press, 2015, pp. 161–181,
  DOI `10.1017/9780511820809.013`.
* M. Gardner, *Mathematical Games: Of sprouts and Brussels sprouts; games with a topological
  flavor*, Scientific American **217** (1967), no. 1, 112–115.
* D. Applegate, G. Jacobson, and D. Sleator, *Computer analysis of Sprouts*, Technical Report
  CMU-CS-91-144, Carnegie Mellon University, 1991.
-/

public section

open Finset Function

namespace PaperLib.Digraph

open _root_.Digraph

section PositionsAndMoves

/-- A planar position in Conway and Paterson's normal-play game of **Sprouts**, recording the
number of vertices `numVerts` (`0, ..., numVerts - 1`), the list `edges` of undirected arc segments
as endpoint pairs, and the list `faces` of planar regions, where each region is a list of boundary
components represented by cyclic facial corner-incidence walks of vertex indices. -/
@[ext]
structure SproutsPos where
  /-- Number of spots currently present (`0, ..., numVerts - 1`). -/
  numVerts : ℕ
  /-- Undirected edge segments recorded as endpoint pairs `(a, b)`. -/
  edges : List (ℕ × ℕ)
  /-- Planar regions, each represented as a list of facial boundary corner walks. -/
  faces : List (List (List ℕ))
  deriving DecidableEq

/-- Combinatorial degree of spot `u` in a Sprouts position `p`, counting endpoint occurrences
`(a = u → +1) + (b = u → +1)` across all edge segments `(a, b) ∈ p.edges`. -/
def SproutsPos.degree (p : SproutsPos) (u : ℕ) : ℕ :=
  (p.edges.map fun e ↦ (if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0)).sum

/-- Definitional unfolding of `PaperLib.Digraph.SproutsPos.degree`. -/
lemma SproutsPos.degree_def (p : SproutsPos) (u : ℕ) :
    p.degree u =
      (p.edges.map fun e ↦ (if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0)).sum := by
  rfl

/-- Every vertex has degree `0` in an edgeless Sprouts position. -/
@[simp] theorem SproutsPos.degree_nil (numVerts : ℕ) (faces : List (List (List ℕ))) (u : ℕ) :
    ({ numVerts := numVerts, edges := [], faces := faces } : SproutsPos).degree u = 0 := by
  rfl

/-- Boolean guard checking that all existing edges in `p` have endpoints `< p.numVerts` and that
spots `u, v < p.numVerts` satisfy the subcubic remaining-lives constraint (`p.degree u + 2 ≤ 3`
when `u = v`, and `p.degree u + 1 ≤ 3 ∧ p.degree v + 1 ≤ 3` when `u ≠ v`). -/
def SproutsPos.canConnect (p : SproutsPos) (u v : ℕ) : Bool :=
  p.edges.all (fun e ↦ decide (e.1 < p.numVerts ∧ e.2 < p.numVerts)) &&
    decide (u < p.numVerts ∧ v < p.numVerts) &&
    if u = v then decide (p.degree u + 2 ≤ 3)
    else decide (p.degree u + 1 ≤ 3 ∧ p.degree v + 1 ≤ 3)

/-- Definitional unfolding of `PaperLib.Digraph.SproutsPos.canConnect`. -/
lemma SproutsPos.canConnect_def (p : SproutsPos) (u v : ℕ) :
    p.canConnect u v =
      (p.edges.all (fun e ↦ decide (e.1 < p.numVerts ∧ e.2 < p.numVerts)) &&
        decide (u < p.numVerts ∧ v < p.numVerts) &&
        if u = v then decide (p.degree u + 2 ≤ 3)
        else decide (p.degree u + 1 ≤ 3 ∧ p.degree v + 1 ≤ 3)) := by
  rfl

/-- The initial `n`-spot Sprouts position, consisting of `n` isolated spots `0, ..., n - 1` of
degree `0` lying as singleton boundary components inside a single ambient planar face. -/
def sproutsInit (n : ℕ) : SproutsPos where
  numVerts := n
  edges := []
  faces := [List.ofFn fun i : Fin n ↦ [i.1]]

/-- Definitional unfolding of `PaperLib.Digraph.sproutsInit`. -/
lemma sproutsInit_def (n : ℕ) :
    sproutsInit n =
      { numVerts := n, edges := [], faces := [List.ofFn fun i : Fin n ↦ [i.1]] } := by
  rfl

/-- Vertex count of `PaperLib.Digraph.sproutsInit`. -/
@[simp] theorem sproutsInit_numVerts (n : ℕ) : (sproutsInit n).numVerts = n := by rfl

/-- Edge list of `PaperLib.Digraph.sproutsInit`. -/
@[simp] theorem sproutsInit_edges (n : ℕ) : (sproutsInit n).edges = [] := by rfl

/-- Face list of `PaperLib.Digraph.sproutsInit`. -/
@[simp] theorem sproutsInit_faces (n : ℕ) :
    (sproutsInit n).faces = [List.ofFn fun i : Fin n ↦ [i.1]] := by
  rfl

/-- Every vertex has degree `0` in `sproutsInit n`. -/
@[simp] theorem degree_sproutsInit (n u : ℕ) : (sproutsInit n).degree u = 0 := by rfl

/-- Explicit finite-parameter descriptor for a single planar Sprouts move:
merging two distinct boundary components of a face (`merge`), inserting a loop at a single facial
corner and partitioning the remaining boundary components (`loop`), or inserting a chord between
two distinct corners of a single boundary component and partitioning the remaining boundary
components (`chord`). -/
inductive SproutsMoveParam where
  /-- Merge boundary components `c₁ < c₂` of face `fIdx` along corners `i₁` and `i₂`. -/
  | merge (fIdx c₁ c₂ i₁ i₂ : ℕ)
  /-- Insert a loop at corner `i` of boundary component `c` in face `fIdx`, partitioning the
  remaining boundary components of `fIdx` via `mask`. -/
  | loop (fIdx c i : ℕ) (mask : List Bool)
  /-- Insert a chord between corners `i₁ < i₂` of boundary component `c` in face `fIdx`,
  partitioning the remaining boundary components of `fIdx` via `mask`. -/
  | chord (fIdx c i₁ i₂ : ℕ) (mask : List Bool)
  deriving DecidableEq

/-- Execute the planar Sprouts move parameterized by `m` on position `p`, creating fresh midpoint
spot `w := p.numVerts`, appending `[(u, w), (w, v)]` to `p.edges`, and updating `p.faces` when all
index bounds, mask lengths, and subcubic degree constraints hold; returns `none` otherwise. -/
def applySproutsMove (p : SproutsPos) (m : SproutsMoveParam) : Option SproutsPos :=
  let w := p.numVerts
  match m with
  | .merge fIdx c₁ c₂ i₁ i₂ =>
      if hf : fIdx < p.faces.length then
        let F := p.faces[fIdx]
        if hc : c₁ < c₂ ∧ c₂ < F.length then
          let b₁ := F[c₁]'(Nat.lt_trans hc.1 hc.2)
          let b₂ := F[c₂]'hc.2
          if hi : i₁ < b₁.length ∧ i₂ < b₂.length then
            let u := b₁[i₁]'hi.1
            let v := b₂[i₂]'hi.2
            if p.canConnect u v then
              let seg₁ :=
                if b₁.length ≤ 1 then [u] else [u] ++ b₁.drop (i₁ + 1) ++ b₁.take i₁ ++ [u]
              let seg₂ :=
                if b₂.length ≤ 1 then [v] else [v] ++ b₂.drop (i₂ + 1) ++ b₂.take i₂ ++ [v]
              let bNew := seg₁ ++ [w] ++ seg₂ ++ [w]
              let F' := ((F.eraseIdx c₂).eraseIdx c₁) ++ [bNew]
              some {
                numVerts := w + 1
                edges := p.edges ++ [(u, w), (w, v)]
                faces := (p.faces.eraseIdx fIdx) ++ [F']
              }
            else none
          else none
        else none
      else none
  | .loop fIdx c i mask =>
      if hf : fIdx < p.faces.length then
        let F := p.faces[fIdx]
        if hc : c < F.length then
          let b := F[c]
          if hi : i < b.length ∧ mask.length = (F.eraseIdx c).length then
            let u := b[i]'hi.1
            if p.canConnect u u then
              let rest := F.eraseIdx c
              let part₁ := ((rest.zip mask).filter fun x ↦ x.2).map Prod.fst
              let part₂ := ((rest.zip mask).filter fun x ↦ !x.2).map Prod.fst
              let F₁ := part₁ ++ [[u, w]]
              let outer :=
                if b.length ≤ 1 then [u, w] else b.take i ++ [u, w, u] ++ b.drop (i + 1)
              let F₂ := part₂ ++ [outer]
              some {
                numVerts := w + 1
                edges := p.edges ++ [(u, w), (w, u)]
                faces := (p.faces.eraseIdx fIdx) ++ [F₁, F₂]
              }
            else none
          else none
        else none
      else none
  | .chord fIdx c i₁ i₂ mask =>
      if hf : fIdx < p.faces.length then
        let F := p.faces[fIdx]
        if hc : c < F.length then
          let b := F[c]
          if hi : i₁ < i₂ ∧ i₂ < b.length ∧ mask.length = (F.eraseIdx c).length then
            let u := b[i₁]'(Nat.lt_trans hi.1 hi.2.1)
            let v := b[i₂]'hi.2.1
            if p.canConnect u v then
              let rest := F.eraseIdx c
              let part₁ := ((rest.zip mask).filter fun x ↦ x.2).map Prod.fst
              let part₂ := ((rest.zip mask).filter fun x ↦ !x.2).map Prod.fst
              let seg₁ := [u] ++ (b.drop (i₁ + 1)).take (i₂ - i₁ - 1) ++ [v, w]
              let seg₂ := [v] ++ b.drop (i₂ + 1) ++ b.take i₁ ++ [u, w]
              let F₁ := part₁ ++ [seg₁]
              let F₂ := part₂ ++ [seg₂]
              some {
                numVerts := w + 1
                edges := p.edges ++ [(u, w), (w, v)]
                faces := (p.faces.eraseIdx fIdx) ++ [F₁, F₂]
              }
            else none
          else none
        else none
      else none

/-- Legal single-move transition relation `SproutsStep p p'` in Conway and Paterson's Sprouts. -/
def SproutsStep (p p' : SproutsPos) : Prop :=
  ∃ m : SproutsMoveParam, applySproutsMove p m = some p'

/-- Definitional unfolding of `PaperLib.Digraph.SproutsStep`. -/
lemma sproutsStep_def (p p' : SproutsPos) :
    SproutsStep p p' = ∃ m : SproutsMoveParam, applySproutsMove p m = some p' := by
  rfl

/-- Characterization of `PaperLib.Digraph.SproutsStep` via
`PaperLib.Digraph.applySproutsMove`. -/
@[grind =] theorem sproutsStep_iff {p p' : SproutsPos} :
    SproutsStep p p' ↔ ∃ m : SproutsMoveParam, applySproutsMove p m = some p' :=
  .rfl

/-- The impartial normal-play game digraph of planar Sprouts on `SproutsPos`. -/
def sproutsDigraph : Digraph SproutsPos where
  Adj := SproutsStep

/-- Definitional unfolding of `PaperLib.Digraph.sproutsDigraph`. -/
lemma sproutsDigraph_def : sproutsDigraph = { Adj := SproutsStep } := by rfl

/-- Adjacency in `PaperLib.Digraph.sproutsDigraph` is `PaperLib.Digraph.SproutsStep`. -/
@[simp, grind =] theorem sproutsDigraph_adj {p p' : SproutsPos} :
    sproutsDigraph.Adj p p' ↔ SproutsStep p p' :=
  .rfl

end PositionsAndMoves

section PotentialAndBounds

/-- The remaining-lives potential `∑ u ∈ Finset.range p.numVerts, (3 - p.degree u)` of a Sprouts
position `p`. -/
def sproutsPotential (p : SproutsPos) : ℕ :=
  ∑ u ∈ Finset.range p.numVerts, (3 - p.degree u)

/-- Definitional unfolding of `PaperLib.Digraph.sproutsPotential`. -/
lemma sproutsPotential_def (p : SproutsPos) :
    sproutsPotential p = ∑ u ∈ Finset.range p.numVerts, (3 - p.degree u) := by
  rfl

/-- The initial `n`-spot Sprouts position has `3 * n` remaining lives. -/
@[simp] theorem sproutsPotential_sproutsInit (n : ℕ) :
    sproutsPotential (sproutsInit n) = 3 * n := by
  simp [sproutsPotential, Nat.mul_comm]

private lemma sum_endpoint_eq_zero_of_all_lt {n x : ℕ} :
    ∀ (l : List (ℕ × ℕ)), (∀ e ∈ l, e.1 < n ∧ e.2 < n) → n ≤ x →
      (l.map fun e ↦ (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)).sum = 0
  | [], _, _ => rfl
  | e :: es, hall, hx => by
      obtain ⟨h1, h2⟩ := hall e List.mem_cons_self
      have hrec :=
        sum_endpoint_eq_zero_of_all_lt es (fun e' he' ↦ hall e' (List.mem_cons_of_mem e he')) hx
      simp only [List.map_cons, List.sum_cons, hrec]
      split_ifs <;> omega

private lemma degree_mk_append_pair (p : SproutsPos) (numVerts' : ℕ)
    (faces' : List (List (List ℕ))) (u w v x : ℕ) :
    ({ numVerts := numVerts', edges := p.edges ++ [(u, w), (w, v)],
       faces := faces' } : SproutsPos).degree x =
      p.degree x + (if u = x then 1 else 0) + (if w = x then 1 else 0) +
        (if w = x then 1 else 0) + (if v = x then 1 else 0) := by
  simp only [SproutsPos.degree, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private lemma canConnect_iff {p : SproutsPos} {u v : ℕ} :
    p.canConnect u v = true ↔
      (∀ e ∈ p.edges, e.1 < p.numVerts ∧ e.2 < p.numVerts) ∧
        u < p.numVerts ∧ v < p.numVerts ∧
        ((u = v ∧ p.degree u + 2 ≤ 3) ∨
          (u ≠ v ∧ p.degree u + 1 ≤ 3 ∧ p.degree v + 1 ≤ 3)) := by
  rw [SproutsPos.canConnect]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    tauto
  · simp only [huv, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    tauto

private lemma SproutsStep.exists_canConnect {p p' : SproutsPos} (h : SproutsStep p p') :
    ∃ (u v : ℕ) (faces' : List (List (List ℕ))),
      p.canConnect u v = true ∧
      p' = { numVerts := p.numVerts + 1
             edges := p.edges ++ [(u, p.numVerts), (p.numVerts, v)]
             faces := faces' } := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | merge fIdx c₁ c₂ i₁ i₂ =>
      dsimp only [applySproutsMove] at hm
      split_ifs at hm with hf hc hi hconn <;>
        (injection hm with hm'; exact ⟨_, _, _, hconn, hm'.symm⟩)
  | loop fIdx c i mask =>
      dsimp only [applySproutsMove] at hm
      split_ifs at hm with hf hc hi hconn <;>
        (injection hm with hm'; exact ⟨_, _, _, hconn, hm'.symm⟩)
  | chord fIdx c i₁ i₂ mask =>
      dsimp only [applySproutsMove] at hm
      split_ifs at hm with hf hc hi hconn
      injection hm with hm'
      exact ⟨_, _, _, hconn, hm'.symm⟩

/-- Every legal Sprouts move increments `numVerts` by `1`. -/
theorem SproutsStep.numVerts_eq {p p' : SproutsPos} (h : SproutsStep p p') :
    p'.numVerts = p.numVerts + 1 := by
  obtain ⟨_, _, _, _, rfl⟩ := h.exists_canConnect
  rfl

/-- After any legal move `SproutsStep p p'`, the newly created midpoint vertex `p.numVerts` has
degree `2` in `p'`. -/
theorem SproutsStep.degree_numVerts {p p' : SproutsPos} (h : SproutsStep p p') :
    p'.degree p.numVerts = 2 := by
  obtain ⟨u, v, faces', hconn, rfl⟩ := h.exists_canConnect
  obtain ⟨hall, hu, hv, -⟩ := canConnect_iff.mp hconn
  rw [degree_mk_append_pair]
  have hdeg0 : p.degree p.numVerts = 0 := sum_endpoint_eq_zero_of_all_lt p.edges hall le_rfl
  rw [hdeg0]
  split_ifs <;> omega

/-- Every legal Sprouts move decreases `sproutsPotential` by `1` (`-2` lives at the endpoints of the
drawn arc plus `+1` remaining life at the newly inserted midpoint spot). -/
theorem SproutsStep.sproutsPotential_add_one {p p' : SproutsPos} (h : SproutsStep p p') :
    sproutsPotential p' + 1 = sproutsPotential p := by
  have hdeg_w : p'.degree p.numVerts = 2 := h.degree_numVerts
  obtain ⟨u, v, faces', hconn, rfl⟩ := h.exists_canConnect
  obtain ⟨_, hu, hv, hdeg⟩ := canConnect_iff.mp hconn
  let p' : SproutsPos :=
    { numVerts := p.numVerts + 1
      edges := p.edges ++ [(u, p.numVerts), (p.numVerts, v)]
      faces := faces' }
  change sproutsPotential p' + 1 = sproutsPotential p
  change p'.degree p.numVerts = 2 at hdeg_w
  rw [sproutsPotential_def p', Finset.sum_range_succ, hdeg_w, sproutsPotential_def p]
  rcases hdeg with ⟨rfl, hu2⟩ | ⟨huv, hu1, hv1⟩
  · have hmem_u : u ∈ Finset.range p.numVerts := Finset.mem_range.mpr hu
    rw [← Finset.sum_erase_add (Finset.range p.numVerts) (fun x ↦ 3 - p'.degree x) hmem_u,
      ← Finset.sum_erase_add (Finset.range p.numVerts) (fun x ↦ 3 - p.degree x) hmem_u]
    have hrest :
        ∑ x ∈ (Finset.range p.numVerts).erase u, (3 - p'.degree x) =
          ∑ x ∈ (Finset.range p.numVerts).erase u, (3 - p.degree x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hxu, hxlt⟩ := Finset.mem_erase.mp hx
      have hxlt' : x < p.numVerts := Finset.mem_range.mp hxlt
      have hdx : p'.degree x = p.degree x := by
        dsimp only [p']
        rw [degree_mk_append_pair]
        split_ifs <;> omega
      rw [hdx]
    have hdu : p'.degree u = p.degree u + 2 := by
      dsimp only [p']
      rw [degree_mk_append_pair]
      split_ifs <;> omega
    rw [hrest, hdu]
    omega
  · have hmem_u : u ∈ Finset.range p.numVerts := Finset.mem_range.mpr hu
    have hmem_v : v ∈ (Finset.range p.numVerts).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_range.mpr hv⟩
    rw [← Finset.sum_erase_add (Finset.range p.numVerts) (fun x ↦ 3 - p'.degree x) hmem_u,
      ← Finset.sum_erase_add ((Finset.range p.numVerts).erase u) (fun x ↦ 3 - p'.degree x) hmem_v,
      ← Finset.sum_erase_add (Finset.range p.numVerts) (fun x ↦ 3 - p.degree x) hmem_u,
      ← Finset.sum_erase_add ((Finset.range p.numVerts).erase u) (fun x ↦ 3 - p.degree x) hmem_v]
    have hrest :
        ∑ x ∈ ((Finset.range p.numVerts).erase u).erase v, (3 - p'.degree x) =
          ∑ x ∈ ((Finset.range p.numVerts).erase u).erase v, (3 - p.degree x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hxv, hx1⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxu, hxlt⟩ := Finset.mem_erase.mp hx1
      have hxlt' : x < p.numVerts := Finset.mem_range.mp hxlt
      have hdx : p'.degree x = p.degree x := by
        dsimp only [p']
        rw [degree_mk_append_pair]
        split_ifs <;> omega
      rw [hdx]
    have hdu : p'.degree u = p.degree u + 1 := by
      dsimp only [p']
      rw [degree_mk_append_pair]
      split_ifs <;> omega
    have hdv : p'.degree v = p.degree v + 1 := by
      dsimp only [p']
      rw [degree_mk_append_pair]
      split_ifs <;> omega
    rw [hrest, hdu, hdv]
    omega

/-- Every legal Sprouts move strictly decreases `sproutsPotential`. -/
theorem SproutsStep.sproutsPotential_lt {p p' : SproutsPos} (h : SproutsStep p p') :
    sproutsPotential p' < sproutsPotential p := by
  have hpot := h.sproutsPotential_add_one
  omega

/-- After any legal move `SproutsStep p p'`, at least `1` life remains in `p'` (contributed by the
newly created midpoint vertex `p.numVerts` of degree `2`). -/
theorem SproutsStep.one_le_sproutsPotential {p p' : SproutsPos} (h : SproutsStep p p') :
    1 ≤ sproutsPotential p' := by
  have hmem : p.numVerts ∈ Finset.range p'.numVerts := by
    rw [h.numVerts_eq, Finset.mem_range]
    exact Nat.lt_succ_self p.numVerts
  have hle : 3 - p'.degree p.numVerts ≤ sproutsPotential p' :=
    Finset.single_le_sum (f := fun u ↦ 3 - p'.degree u) (fun _ _ ↦ Nat.zero_le _) hmem
  rw [h.degree_numVerts] at hle
  exact hle

/-- Reverse adjacency in `sproutsDigraph` is well-founded, witnessed by `sproutsPotential`. -/
theorem sproutsWellFounded : WellFounded (flip sproutsDigraph.Adj) :=
  wellFounded_flip_of_measure (f := sproutsPotential) fun h ↦ h.sproutsPotential_lt

private def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).map (true :: ·) ++ (boolLists k).map (false :: ·)

private lemma mem_boolLists_of_length_eq :
    ∀ {k : ℕ} {bs : List Bool}, bs.length = k → bs ∈ boolLists k
  | 0, [], _ => by simp [boolLists]
  | k + 1, b :: bs, hlen => by
      have hrec := mem_boolLists_of_length_eq (Nat.succ.inj hlen)
      cases b with
      | true =>
          exact List.mem_append_left _ (List.mem_map.mpr ⟨bs, hrec, rfl⟩)
      | false =>
          exact List.mem_append_right _ (List.mem_map.mpr ⟨bs, hrec, rfl⟩)

private def faceMoveCandidates (fIdx : ℕ) (F : List (List ℕ)) : List SproutsMoveParam :=
  let merges := (List.finRange F.length).flatMap fun c₁ ↦
    (List.finRange F.length).flatMap fun c₂ ↦
      (List.range F[c₁].length).flatMap fun i₁ ↦
        (List.range F[c₂].length).map fun i₂ ↦
          SproutsMoveParam.merge fIdx c₁.1 c₂.1 i₁ i₂
  let loops := (List.finRange F.length).flatMap fun c ↦
    (List.range F[c].length).flatMap fun i ↦
      (boolLists (F.eraseIdx c.1).length).map fun mask ↦
        SproutsMoveParam.loop fIdx c.1 i mask
  let chords := (List.finRange F.length).flatMap fun c ↦
    (List.range F[c].length).flatMap fun i₁ ↦
      (List.range F[c].length).flatMap fun i₂ ↦
        (boolLists (F.eraseIdx c.1).length).map fun mask ↦
          SproutsMoveParam.chord fIdx c.1 i₁ i₂ mask
  merges ++ loops ++ chords

private def sproutsMoveCandidates (p : SproutsPos) : List SproutsMoveParam :=
  (List.finRange p.faces.length).flatMap fun fIdx ↦
    faceMoveCandidates fIdx.1 p.faces[fIdx]

private lemma mem_sproutsMoveCandidates_of_apply {p p' : SproutsPos} {m : SproutsMoveParam}
    (hm : applySproutsMove p m = some p') : m ∈ sproutsMoveCandidates p := by
  cases m with
  | merge fIdx c₁ c₂ i₁ i₂ =>
      dsimp only [applySproutsMove] at hm
      split_ifs at hm with hf hc hi <;>
      · refine List.mem_flatMap.mpr ⟨⟨fIdx, hf⟩, List.mem_finRange _, ?_⟩
        dsimp only [faceMoveCandidates]
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        have hc₁ : c₁ < p.faces[fIdx].length := Nat.lt_trans hc.1 hc.2
        refine List.mem_flatMap.mpr ⟨⟨c₁, hc₁⟩, List.mem_finRange _, ?_⟩
        refine List.mem_flatMap.mpr ⟨⟨c₂, hc.2⟩, List.mem_finRange _, ?_⟩
        refine List.mem_flatMap.mpr ⟨i₁, List.mem_range.mpr hi.1, ?_⟩
        exact List.mem_map.mpr ⟨i₂, List.mem_range.mpr hi.2, rfl⟩
  | loop fIdx c i mask =>
      dsimp only [applySproutsMove] at hm
      split_ifs at hm with hf hc hi <;>
      · refine List.mem_flatMap.mpr ⟨⟨fIdx, hf⟩, List.mem_finRange _, ?_⟩
        dsimp only [faceMoveCandidates]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_finRange _, ?_⟩
        refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi.1, ?_⟩
        exact List.mem_map.mpr ⟨mask, mem_boolLists_of_length_eq hi.2, rfl⟩
  | chord fIdx c i₁ i₂ mask =>
      dsimp only [applySproutsMove] at hm
      split_ifs at hm with hf hc hi
      refine List.mem_flatMap.mpr ⟨⟨fIdx, hf⟩, List.mem_finRange _, ?_⟩
      dsimp only [faceMoveCandidates]
      refine List.mem_append_right _ ?_
      have hi₁ : i₁ < p.faces[fIdx][c].length := Nat.lt_trans hi.1 hi.2.1
      refine List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_finRange _, ?_⟩
      refine List.mem_flatMap.mpr ⟨i₁, List.mem_range.mpr hi₁, ?_⟩
      refine List.mem_flatMap.mpr ⟨i₂, List.mem_range.mpr hi.2.1, ?_⟩
      exact List.mem_map.mpr ⟨mask, mem_boolLists_of_length_eq hi.2.2, rfl⟩

/-- The Sprouts game digraph `sproutsDigraph` is out-locally finite: every position has only
finitely many legal successor positions. -/
theorem sproutsIsOutLocallyFinite : sproutsDigraph.IsOutLocallyFinite := by
  refine isOutLocallyFinite_iff.mpr fun p ↦ ?_
  let opts := ((sproutsMoveCandidates p).filterMap (applySproutsMove p)).toFinset
  refine opts.finite_toSet.subset fun p' hp' ↦ ?_
  obtain ⟨m, hm⟩ := hp'
  exact List.mem_toFinset.mpr
    (List.mem_filterMap.mpr ⟨m, mem_sproutsMoveCandidates_of_apply hm, hm⟩)

/-- Any Sprouts position with at most `1` remaining life is terminal (`IsSink`). -/
theorem isSink_of_sproutsPotential_le_one {p : SproutsPos} (hp : sproutsPotential p ≤ 1) :
    sproutsDigraph.IsSink p := by
  refine isSink_iff.mpr fun p' hadj ↦ ?_
  have h1 := hadj.one_le_sproutsPotential
  have h2 := hadj.sproutsPotential_add_one
  omega

/-- For every Sprouts position `p` with `1 ≤ sproutsPotential p`, the longest-path game height is
strictly less than `sproutsPotential p`. -/
theorem sproutsHeight_lt_sproutsPotential {p : SproutsPos} (hp : 1 ≤ sproutsPotential p) :
    sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite p < sproutsPotential p := by
  induction p using sproutsWellFounded.induction with
  | h p ih =>
    by_cases hs : sproutsDigraph.IsSink p
    · rw [height_eq_zero_of_isSink hs]
      omega
    · obtain ⟨p', hp', hheight⟩ :=
        exists_adj_height_add_one (hwf := sproutsWellFounded) (hfin := sproutsIsOutLocallyFinite) hs
      have hih := ih p' hp' hp'.one_le_sproutsPotential
      have hpot := hp'.sproutsPotential_add_one
      omega

/-- Conway–Paterson strict move bound: for `1 ≤ n`, every game of `n`-spot Sprouts lasts strictly
fewer than `3 * n` moves. -/
theorem sproutsHeight_lt_three_mul {n : ℕ} (hn : 1 ≤ n) :
    sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit n) < 3 * n := by
  have hp : 1 ≤ sproutsPotential (sproutsInit n) := by
    rw [sproutsPotential_sproutsInit]
    omega
  simpa only [sproutsPotential_sproutsInit] using sproutsHeight_lt_sproutsPotential hp

/-- Conway–Paterson classic upper bound on the length of Sprouts: for `1 ≤ n`, the longest-path
height of `n`-spot Sprouts is at most `3 * n - 1`. -/
theorem sproutsHeight_le {n : ℕ} (hn : 1 ≤ n) :
    sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit n) ≤
      3 * n - 1 := by
  have hlt := sproutsHeight_lt_three_mul hn
  omega

end PotentialAndBounds

section WinningPredicatesAndBaseCases

/-- First-player winning predicate for `n`-spot normal-play Sprouts: `sproutsInit n` is an
N-position of `sproutsDigraph`. -/
def SproutsPlayer1Wins (n : ℕ) : Prop :=
  sproutsDigraph.IsNPosition sproutsWellFounded (sproutsInit n)

/-- Definitional unfolding of `PaperLib.Digraph.SproutsPlayer1Wins`. -/
lemma sproutsPlayer1Wins_def (n : ℕ) :
    SproutsPlayer1Wins n = sproutsDigraph.IsNPosition sproutsWellFounded (sproutsInit n) := by
  rfl

/-- Characterization of `PaperLib.Digraph.SproutsPlayer1Wins` via `Digraph.IsNPosition`. -/
@[simp, grind =] theorem sproutsPlayer1Wins_iff {n : ℕ} :
    SproutsPlayer1Wins n ↔ sproutsDigraph.IsNPosition sproutsWellFounded (sproutsInit n) :=
  .rfl

/-- Second-player winning predicate for `n`-spot normal-play Sprouts: `sproutsInit n` is a
P-position of `sproutsDigraph`. -/
def SproutsPlayer2Wins (n : ℕ) : Prop :=
  sproutsDigraph.IsPPosition sproutsWellFounded (sproutsInit n)

/-- Definitional unfolding of `PaperLib.Digraph.SproutsPlayer2Wins`. -/
lemma sproutsPlayer2Wins_def (n : ℕ) :
    SproutsPlayer2Wins n = sproutsDigraph.IsPPosition sproutsWellFounded (sproutsInit n) := by
  rfl

/-- Characterization of `PaperLib.Digraph.SproutsPlayer2Wins` via `Digraph.IsPPosition`. -/
@[simp, grind =] theorem sproutsPlayer2Wins_iff {n : ℕ} :
    SproutsPlayer2Wins n ↔ sproutsDigraph.IsPPosition sproutsWellFounded (sproutsInit n) :=
  .rfl

/-- Determinacy of `n`-spot Sprouts: the first player has a winning strategy if and only if the
second player does not. -/
theorem sproutsPlayer1Wins_iff_not_sproutsPlayer2Wins {n : ℕ} :
    SproutsPlayer1Wins n ↔ ¬ SproutsPlayer2Wins n := by
  rw [sproutsPlayer1Wins_iff, sproutsPlayer2Wins_iff, isNPosition_iff_not_isPPosition]

/-- Dual determinacy of `n`-spot Sprouts: the second player has a winning strategy if and only if
the first player does not. -/
theorem sproutsPlayer2Wins_iff_not_sproutsPlayer1Wins {n : ℕ} :
    SproutsPlayer2Wins n ↔ ¬ SproutsPlayer1Wins n := by
  rw [sproutsPlayer1Wins_iff_not_sproutsPlayer2Wins, not_not]

/-- The `0`-spot initial Sprouts position is a sink. -/
theorem isSink_sproutsInit_zero : sproutsDigraph.IsSink (sproutsInit 0) :=
  isSink_of_sproutsPotential_le_one (by simp)

/-- The game height of `0`-spot Sprouts is `0`. -/
theorem sproutsHeight_zero :
    sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 0) = 0 :=
  height_eq_zero_of_isSink isSink_sproutsInit_zero

/-- Smith's remoteness of `0`-spot Sprouts is `0`. -/
theorem sproutsRemoteness_zero :
    sproutsDigraph.remoteness sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 0) = 0 :=
  remoteness_eq_zero_of_isSink isSink_sproutsInit_zero

/-- The second player wins `0`-spot normal-play Sprouts immediately. -/
theorem sproutsPlayer2Wins_zero : SproutsPlayer2Wins 0 :=
  sproutsPlayer2Wins_iff.mpr (isPPosition_of_isSink isSink_sproutsInit_zero)

/-- The first player has no winning move in `0`-spot normal-play Sprouts. -/
theorem not_sproutsPlayer1Wins_zero : ¬ SproutsPlayer1Wins 0 :=
  sproutsPlayer1Wins_iff_not_sproutsPlayer2Wins.not.mpr (not_not.mpr sproutsPlayer2Wins_zero)

private def sproutsOneLoopPos : SproutsPos where
  numVerts := 2
  edges := [(0, 1), (1, 0)]
  faces := [[[0, 1]], [[0, 1]]]

private def sproutsOneChordPos : SproutsPos where
  numVerts := 3
  edges := [(0, 1), (1, 0), (0, 2), (2, 1)]
  faces := [[[0, 1]], [[0, 1, 2]], [[1, 0, 2]]]

private lemma sproutsStep_init_one_iff (q : SproutsPos) :
    SproutsStep (sproutsInit 1) q ↔ q = sproutsOneLoopPos := by
  constructor
  · rintro ⟨m, hm⟩
    have hfaces : (sproutsInit 1).faces = [[[0]]] := rfl
    cases m with
    | merge fIdx c₁ c₂ i₁ i₂ =>
        dsimp only [applySproutsMove] at hm
        split_ifs at hm with hf hc <;>
        · have hf0 : fIdx = 0 := by
            rw [hfaces, List.length_singleton] at hf
            omega
          subst hf0
          simp only [hfaces, List.getElem_cons_zero, List.length_singleton] at hc
          omega
    | loop fIdx c i mask =>
        dsimp only [applySproutsMove] at hm
        split_ifs at hm with hf hc hi hconn hlen <;>
        · have hf0 : fIdx = 0 := by
            rw [hfaces, List.length_singleton] at hf
            omega
          subst hf0
          have hc0 : c = 0 := by
            simp only [hfaces, List.getElem_cons_zero, List.length_singleton] at hc
            omega
          subst hc0
          have hi0 : i = 0 := by
            simp only [hfaces, List.getElem_cons_zero, List.length_singleton] at hi
            omega
          subst hi0
          have hmask : mask = [] := by
            apply List.eq_nil_of_length_eq_zero
            simpa only [hfaces, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons,
              List.length_nil] using hi.2
          subst hmask
          first
          | (injection hm with hm'; exact hm'.symm)
          | contradiction
    | chord fIdx c i₁ i₂ mask =>
        dsimp only [applySproutsMove] at hm
        split_ifs at hm with hf hc hi
        have hf0 : fIdx = 0 := by
          rw [hfaces, List.length_singleton] at hf
          omega
        subst hf0
        have hc0 : c = 0 := by
          simp only [hfaces, List.getElem_cons_zero, List.length_singleton] at hc
          omega
        subst hc0
        simp only [hfaces, List.getElem_cons_zero, List.length_singleton] at hi
        omega
  · rintro rfl
    exact ⟨.loop 0 0 0 [], rfl⟩

private lemma sproutsStep_oneLoop_oneChord :
    SproutsStep sproutsOneLoopPos sproutsOneChordPos :=
  ⟨.chord 0 0 0 1 [], rfl⟩

private lemma isSink_of_sproutsStep_oneLoop {q : SproutsPos}
    (hq : SproutsStep sproutsOneLoopPos q) : sproutsDigraph.IsSink q := by
  have hstep1 : SproutsStep (sproutsInit 1) sproutsOneLoopPos :=
    (sproutsStep_init_one_iff sproutsOneLoopPos).mpr rfl
  have hpot1 := hstep1.sproutsPotential_add_one
  rw [sproutsPotential_sproutsInit] at hpot1
  have hpot2 := hq.sproutsPotential_add_one
  exact isSink_of_sproutsPotential_le_one (by omega)

private lemma sproutsHeight_oneLoopPos :
    sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite sproutsOneLoopPos = 1 := by
  have hns : ¬ sproutsDigraph.IsSink sproutsOneLoopPos := fun hs ↦
    isSink_iff.mp hs sproutsOneChordPos sproutsStep_oneLoop_oneChord
  have hle :
      sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite sproutsOneLoopPos ≤
        0 + 1 := by
    refine (height_le_iff_of_not_isSink (hwf := sproutsWellFounded)
      (hfin := sproutsIsOutLocallyFinite) hns).mpr fun q hq ↦ ?_
    rw [height_eq_zero_of_isSink (isSink_of_sproutsStep_oneLoop hq)]
  have hlt :
      sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite sproutsOneChordPos <
        sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite sproutsOneLoopPos :=
    height_lt_of_adj sproutsStep_oneLoop_oneChord
  rw [height_eq_zero_of_isSink (isSink_of_sproutsStep_oneLoop sproutsStep_oneLoop_oneChord)] at hlt
  omega

private lemma isNPosition_oneLoopPos :
    sproutsDigraph.IsNPosition sproutsWellFounded sproutsOneLoopPos :=
  isNPosition_iff.mpr ⟨sproutsOneChordPos, sproutsStep_oneLoop_oneChord,
    isPPosition_of_isSink (isSink_of_sproutsStep_oneLoop sproutsStep_oneLoop_oneChord)⟩

/-- The game height of `1`-spot Sprouts is `2` (one loop at spot `0`, followed by one chord between
spot `0` and the loop's midpoint). -/
theorem sproutsHeight_one :
    sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 1) = 2 := by
  have hstep1 : sproutsDigraph.Adj (sproutsInit 1) sproutsOneLoopPos :=
    (sproutsStep_init_one_iff sproutsOneLoopPos).mpr rfl
  have hns : ¬ sproutsDigraph.IsSink (sproutsInit 1) := fun hs ↦
    isSink_iff.mp hs sproutsOneLoopPos hstep1
  have hle :
      sproutsDigraph.height sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 1) ≤
        1 + 1 := by
    refine (height_le_iff_of_not_isSink (hwf := sproutsWellFounded)
      (hfin := sproutsIsOutLocallyFinite) hns).mpr fun q hq ↦ ?_
    rw [(sproutsStep_init_one_iff q).mp hq, sproutsHeight_oneLoopPos]
  have hlt :=
    height_lt_of_adj (hwf := sproutsWellFounded) (hfin := sproutsIsOutLocallyFinite) hstep1
  rw [sproutsHeight_oneLoopPos] at hlt
  omega

/-- The second player wins `1`-spot normal-play Sprouts. -/
theorem sproutsPlayer2Wins_one : SproutsPlayer2Wins 1 := by
  rw [sproutsPlayer2Wins_iff, isPPosition_iff_forall_isNPosition]
  intro q hq
  rw [(sproutsStep_init_one_iff q).mp hq]
  exact isNPosition_oneLoopPos

/-- The first player loses `1`-spot normal-play Sprouts under optimal play. -/
theorem not_sproutsPlayer1Wins_one : ¬ SproutsPlayer1Wins 1 :=
  sproutsPlayer1Wins_iff_not_sproutsPlayer2Wins.not.mpr (not_not.mpr sproutsPlayer2Wins_one)

/-- Smith's remoteness of `1`-spot Sprouts is `2`. -/
theorem sproutsRemoteness_one :
    sproutsDigraph.remoteness sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 1) = 2 := by
  have hstep1 : sproutsDigraph.Adj (sproutsInit 1) sproutsOneLoopPos :=
    (sproutsStep_init_one_iff sproutsOneLoopPos).mpr rfl
  have hns : ¬ sproutsDigraph.IsSink (sproutsInit 1) := fun hs ↦
    isSink_iff.mp hs sproutsOneLoopPos hstep1
  have hne :
      sproutsDigraph.remoteness sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 1) ≠ 0 :=
    fun h0 ↦ hns (remoteness_eq_zero_iff_isSink.mp h0)
  have hev :
      Even (sproutsDigraph.remoteness sproutsWellFounded sproutsIsOutLocallyFinite
        (sproutsInit 1)) :=
    (isPPosition_iff_even_remoteness (hfin := sproutsIsOutLocallyFinite)).mp
      (sproutsPlayer2Wins_iff.mp sproutsPlayer2Wins_one)
  have hle :
      sproutsDigraph.remoteness sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit 1) ≤ 2 :=
    (remoteness_le_height (sproutsInit 1)).trans (le_of_eq sproutsHeight_one)
  obtain ⟨k, hk⟩ := hev
  omega

end WinningPredicatesAndBaseCases

section Conjecture

/-- **The Sprouts Conjecture** (Conway and Paterson, 1967; Gardner, *Sci. Amer.* 217(1), 1967,
112–115; Applegate, Jacobson, and Sleator, 1991): in normal-play planar Sprouts starting from `n`
isolated spots, the first player has a winning strategy if and only if `n` is congruent to `3`,
`4`, or `5` modulo `6`. -/
def SproutsConjecture : Prop :=
  ∀ n : ℕ, SproutsPlayer1Wins n ↔ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5

/-- Definitional unfolding of `PaperLib.Digraph.SproutsConjecture`. -/
lemma sproutsConjecture_def :
    SproutsConjecture = ∀ n : ℕ, SproutsPlayer1Wins n ↔ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
  rfl

/-- Characterization of `PaperLib.Digraph.SproutsConjecture`. -/
@[grind =] theorem sproutsConjecture_iff :
    SproutsConjecture ↔ ∀ n : ℕ, SproutsPlayer1Wins n ↔ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 :=
  .rfl

/-- Under `SproutsConjecture`, the first player wins `n`-spot Sprouts if and only if
`n % 6 ∈ {3, 4, 5}`. -/
theorem SproutsConjecture.sproutsPlayer1Wins_iff (h : SproutsConjecture) (n : ℕ) :
    SproutsPlayer1Wins n ↔ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 :=
  h n

/-- Under `SproutsConjecture`, the second player wins `n`-spot Sprouts if and only if
`n % 6 ∈ {0, 1, 2}`. -/
theorem SproutsConjecture.sproutsPlayer2Wins_iff (h : SproutsConjecture) (n : ℕ) :
    SproutsPlayer2Wins n ↔ n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 := by
  rw [sproutsPlayer2Wins_iff_not_sproutsPlayer1Wins, h.sproutsPlayer1Wins_iff n]
  omega

/-- Unconditional verification of the modulo-`6` Sprouts criterion at `n = 0`. -/
theorem sproutsPlayer1Wins_zero_iff_mod_six :
    SproutsPlayer1Wins 0 ↔ 0 % 6 = 3 ∨ 0 % 6 = 4 ∨ 0 % 6 = 5 :=
  iff_of_false not_sproutsPlayer1Wins_zero (by omega)

/-- Unconditional verification of the modulo-`6` Sprouts criterion at `n = 1`. -/
theorem sproutsPlayer1Wins_one_iff_mod_six :
    SproutsPlayer1Wins 1 ↔ 1 % 6 = 3 ∨ 1 % 6 = 4 ∨ 1 % 6 = 5 :=
  iff_of_false not_sproutsPlayer1Wins_one (by omega)

end Conjecture

section PGameAndNimberBridge

/-- The canonical Conway impartial pre-game of `n`-spot planar Sprouts. -/
noncomputable def sproutsPGame (n : ℕ) : SetTheory.PGame.{0} :=
  sproutsDigraph.toPGame sproutsWellFounded (sproutsInit n)

/-- Definitional unfolding of `PaperLib.Digraph.sproutsPGame`. -/
lemma sproutsPGame_def (n : ℕ) :
    sproutsPGame n = sproutsDigraph.toPGame sproutsWellFounded (sproutsInit n) := by
  rfl

/-- The natural-number Sprague–Grundy nimber of `n`-spot planar Sprouts. -/
noncomputable def sproutsNimber (n : ℕ) : ℕ :=
  sproutsDigraph.grundy sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit n)

/-- Definitional unfolding of `PaperLib.Digraph.sproutsNimber`. -/
lemma sproutsNimber_def (n : ℕ) :
    sproutsNimber n =
      sproutsDigraph.grundy sproutsWellFounded sproutsIsOutLocallyFinite (sproutsInit n) := by
  rfl

/-- The first player wins `n`-spot Sprouts if and only if `sproutsPGame n` is fuzzy with `0`. -/
theorem sproutsPlayer1Wins_iff_toPGame_fuzzy_zero (n : ℕ) :
    SproutsPlayer1Wins n ↔ (sproutsPGame n).Fuzzy 0 := by
  rw [sproutsPlayer1Wins_iff, sproutsPGame_def, toPGame_fuzzy_zero_iff_isNPosition]

/-- The second player wins `n`-spot Sprouts if and only if `sproutsPGame n` is Conway-equivalent to
`0`. -/
theorem sproutsPlayer2Wins_iff_toPGame_equiv_zero (n : ℕ) :
    SproutsPlayer2Wins n ↔ (sproutsPGame n).Equiv 0 := by
  rw [sproutsPlayer2Wins_iff, sproutsPGame_def, toPGame_equiv_zero_iff_isPPosition]

/-- The first player wins `n`-spot Sprouts if and only if its nimber is positive. -/
theorem sproutsPlayer1Wins_iff_sproutsNimber_pos (n : ℕ) :
    SproutsPlayer1Wins n ↔ 0 < sproutsNimber n := by
  rw [sproutsPlayer1Wins_iff, sproutsNimber_def,
    grundy_pos_iff_isNPosition (hfin := sproutsIsOutLocallyFinite)]

/-- The second player wins `n`-spot Sprouts if and only if its nimber is `0`. -/
theorem sproutsPlayer2Wins_iff_sproutsNimber_eq_zero (n : ℕ) :
    SproutsPlayer2Wins n ↔ sproutsNimber n = 0 := by
  rw [sproutsPlayer2Wins_iff, sproutsNimber_def,
    grundy_eq_zero_iff_isPPosition (hfin := sproutsIsOutLocallyFinite)]

end PGameAndNimberBridge

end PaperLib.Digraph
