module

public import PaperLib.Combinatorics.Grid.SnakeGraphDuality
public import PaperLib.Combinatorics.Grid.SnakeDimerCoords

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# North-East Lattice Paths and Mixed Lattice Paths on Planar Snake Graphs

This module develops North-East (NE) lattice paths and mixed lattice paths on a planar snake
graph `Combinatorics.Grid.snakeGraph w` (`1 ≤ w.length`):

1. **North-East lattice paths (`Combinatorics.Grid.SnakeNEPath`)**: paths stepping unit-east
   `(1, 0)` or unit-north `(0, 1)` inside `snakeVertices w`, exact path-length identity
   `SnakeNEPath.len_eq`, step-edge injectivity `SnakeNEPath.stepEdge_injective`, `0/1`-valued
   edge multiplicities `SnakeNEPath.edgeMult`, path concatenation `SnakeNEPath.append`, and
   canonical path prefixes and suffixes (`canonicalPrefixNEPath`, `canonicalNEPath`).
2. **Mixed lattice paths (`Combinatorics.Grid.MixedLatticePath`)**: nonnegative edge-multiplicity
   assignments realizable as the multiset sum of `w.length + 2` NE paths starting along the
   canonical lattice path `P_0` at `canonicalPathVertex w hw ⟨w.length + 1 - i, _⟩` and ending at
   the top-right corner `snakeTileTR w (Fin.last w.length)`.
3. **DAG flow characterization and greedy path peeling (`isMixedLatticePath_iff_flow`)**:
   exact equivalence between `IsMixedLatticePath w hw f` and vertex flow conservation
   `neOutDeg w f u - neInDeg w f u = canonicalFlowNet w hw u` via greedy path peeling on the NE
   directed acyclic graph.
4. **Tile-flip circulation basis and partial order**: unit tile-flip vectors
   `latticeFlipDelta w k` ($RU \mapsto UR$ on tile $T_k$), uniqueness of circulation expansion
   `circulation_eq_sum_latticeFlipDelta`, single-tile flip steps `mixedLatticePathFlipAt`, and the
   flip partial order `PartialOrder (MixedLatticePath w hw)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Combinatorics.Grid

section NEPaths

private lemma mem_snakeVertices_le_last (w : List SnakeStep) {v : ℤ × ℤ}
    (hv : v ∈ snakeVertices w) :
    v.1 ≤ (snakeTileOrigin w (Fin.last w.length)).1 + 1 ∧
    v.2 ≤ (snakeTileOrigin w (Fin.last w.length)).2 + 1 := by
  obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv
  have h1 := snakeTileOrigin_fst_mono w (Fin.le_last k)
  have h2 := snakeTileOrigin_snd_mono w (Fin.le_last k)
  rw [mem_unitSquareVertices] at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega

private lemma mem_snakeVertices_nonneg (w : List SnakeStep) {v : ℤ × ℤ}
    (hv : v ∈ snakeVertices w) : 0 ≤ v.1 ∧ 0 ≤ v.2 := by
  obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv
  have h1 := snakeTileOrigin_fst_nonneg w k; have h2 := snakeTileOrigin_snd_nonneg w k
  rw [mem_unitSquareVertices] at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega

private lemma snakeVertices_sum_le_TR (w : List SnakeStep) (v : snakeVertices w) :
    (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 ≤
      (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).1 +
      (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).2 := by
  have hle := mem_snakeVertices_le_last w v.2; rw [snakeTileTR_val]; omega

private lemma snakeVertices_eq_TR_of_sum_eq (w : List SnakeStep) (v : snakeVertices w)
    (h : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 =
      (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).1 +
      (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).2) :
    v = snakeTileTR w (Fin.last w.length) := by
  have hle := mem_snakeVertices_le_last w v.2
  apply Subtype.ext; rw [snakeTileTR_val] at h ⊢; exact Prod.ext (by omega) (by omega)

/-- A North-East (NE) lattice path in `snakeGraph w` from `u` to `v`, moving unit east `(1, 0)`
or unit north `(0, 1)` at each step. -/
structure SnakeNEPath (w : List SnakeStep) (u v : snakeVertices w) where
  /-- Number of steps in the lattice path. -/
  len : ℕ
  /-- Sequence of visited vertices in `snakeVertices w`. -/
  verts : Fin (len + 1) → snakeVertices w
  /-- Initial vertex equals `u`. -/
  start_eq : verts 0 = u
  /-- Terminal vertex equals `v`. -/
  end_eq : verts (Fin.last len) = v
  /-- Each consecutive step adds `(1, 0)` or `(0, 1)`. -/
  step_ne : ∀ i : Fin len,
    ((verts i.succ : ℤ × ℤ).1 = (verts i.castSucc : ℤ × ℤ).1 + 1 ∧
      (verts i.succ : ℤ × ℤ).2 = (verts i.castSucc : ℤ × ℤ).2) ∨
    ((verts i.succ : ℤ × ℤ).1 = (verts i.castSucc : ℤ × ℤ).1 ∧
      (verts i.succ : ℤ × ℤ).2 = (verts i.castSucc : ℤ × ℤ).2 + 1)

namespace SnakeNEPath

/-- Along any NE lattice path, the coordinate sum increases by `1` at every step. -/
theorem verts_sum_coords {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (j : Fin (p.len + 1)) :
    (p.verts j : ℤ × ℤ).1 + (p.verts j : ℤ × ℤ).2 =
      (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 + j.val := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (p.len + 1)) = 0 := Fin.ext rfl
    rw [h0, p.start_eq]; simp
  | succ k ih =>
    have hk' : k < p.len := Nat.lt_of_succ_lt_succ hk
    have hprev := ih (Nat.lt_trans hk' (Nat.lt_succ_self _))
    let i : Fin p.len := ⟨k, hk'⟩
    have hsucc : (⟨k + 1, hk⟩ : Fin (p.len + 1)) = i.succ := rfl
    have hcast : (⟨k, Nat.lt_trans hk' (Nat.lt_succ_self _)⟩ : Fin (p.len + 1)) =
      i.castSucc := rfl
    rw [hcast] at hprev; rw [hsucc]
    have h1 : (i.succ : ℕ) = k + 1 := rfl
    have h2 : (i.castSucc : ℕ) = k := rfl
    rcases p.step_ne i with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

/-- The length of any NE lattice path from `u` to `v` equals `(v.1 - u.1) + (v.2 - u.2)`. -/
theorem len_eq {w : List SnakeStep} {u v : snakeVertices w} (p : SnakeNEPath w u v) :
    (p.len : ℤ) = ((v : ℤ × ℤ).1 - (u : ℤ × ℤ).1) + ((v : ℤ × ℤ).2 - (u : ℤ × ℤ).2) := by
  have h := p.verts_sum_coords (Fin.last p.len)
  rw [p.end_eq, Fin.val_last] at h; omega

/-- Extensionality for `SnakeNEPath` via coordinatewise equality of vertices (since `len` is
determined by `u` and `v`). -/
theorem ext_verts {w : List SnakeStep} {u v : snakeVertices w} {p q : SnakeNEPath w u v}
    (h : ∀ (i : ℕ) (hi₁ : i < p.len + 1) (hi₂ : i < q.len + 1),
      p.verts ⟨i, hi₁⟩ = q.verts ⟨i, hi₂⟩) : p = q := by
  have hlen : p.len = q.len := by have hp := p.len_eq; have hq := q.len_eq; omega
  rcases p with ⟨lp, vp, sp, ep, stp⟩
  rcases q with ⟨lq, vq, sq, eq, stq⟩
  dsimp only at hlen; subst hlen
  have hv : vp = vq := funext fun i ↦ h i.val i.isLt i.isLt
  subst hv; rfl

/-- Every NE lattice path from `canonicalPathVertex w hw ⟨w.length + 1 - i.val, _⟩` to
`snakeTileTR w (Fin.last w.length)` automatically has length `i.val + 1`. -/
theorem len_from_canonicalPathVertex (w : List SnakeStep) (hw : 1 ≤ w.length)
    (i : Fin (w.length + 2))
    (p : SnakeNEPath w (canonicalPathVertex w hw ⟨w.length + 1 - i.val, by omega⟩)
      (snakeTileTR w (Fin.last w.length))) :
    p.len = i.val + 1 := by
  have hlen := p.len_eq
  have hstart := canonicalPathVertex_sum_coords w hw ⟨w.length + 1 - i.val, by omega⟩
  have ho := fst_add_snd_snakeTileOrigin w (Fin.last w.length)
  rw [Fin.val_last] at ho
  have htr := snakeTileTR_val w (Fin.last w.length)
  have hlast : (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).1 +
      (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).2 = (w.length : ℤ) + 2 := by
    rw [htr]; change ((snakeTileOrigin w (Fin.last w.length)).1 + 1) +
      ((snakeTileOrigin w (Fin.last w.length)).2 + 1) = (w.length : ℤ) + 2; omega
  have hi : i.val ≤ w.length + 1 := by have := i.isLt; omega
  dsimp only at hstart
  change (p.len : ℤ) = ((snakeTileTR w (Fin.last w.length) : ℤ × ℤ).1 -
      (canonicalPathVertex w hw ⟨w.length + 1 - i.val, _⟩ : ℤ × ℤ).1) +
      ((snakeTileTR w (Fin.last w.length) : ℤ × ℤ).2 -
      (canonicalPathVertex w hw ⟨w.length + 1 - i.val, _⟩ : ℤ × ℤ).2) at hlen
  exact Int.ofNat.inj (by change (p.len : ℤ) = (i.val : ℤ) + 1; omega)

/-- Each step `i : Fin p.len` of an NE lattice path traverses an edge of `snakeGraph w`. -/
@[expose] def stepEdge {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (i : Fin p.len) : (snakeGraph w).edgeSet :=
  ⟨s(p.verts i.castSucc, p.verts i.succ), by
    rw [SimpleGraph.mem_edgeSet, snakeGraph_adj, gridGraphZ2_adj]
    rcases p.step_ne i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `SnakeNEPath.stepEdge`. -/
theorem stepEdge_def {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (i : Fin p.len) :
    (p.stepEdge i : Sym2 (snakeVertices w)) = s(p.verts i.castSucc, p.verts i.succ) := rfl

/-- Along any NE lattice path, `p.stepEdge` is injective because the coordinate sum strictly
increases at every step. -/
theorem stepEdge_injective {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) : Function.Injective p.stepEdge := by
  intro i j hij
  have hval := congrArg (Subtype.val : (snakeGraph w).edgeSet → Sym2 (snakeVertices w)) hij
  rw [stepEdge_def, stepEdge_def, Sym2.eq_iff] at hval
  have hs1 := p.verts_sum_coords i.castSucc; have hs2 := p.verts_sum_coords j.castSucc
  have hs3 := p.verts_sum_coords i.succ; have hs4 := p.verts_sum_coords j.succ
  rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [h1] at hs1; exact Fin.ext (by simp only [Fin.val_castSucc] at hs1 hs2; omega)
  · rw [h1] at hs1; rw [h2] at hs3
    simp only [Fin.val_castSucc, Fin.val_succ] at hs1 hs2 hs3 hs4; omega

/-- Multiplicity of an edge `e` along an NE lattice path `p` (counting indices `i` with
`p.stepEdge i = e`). -/
@[expose] def edgeMult {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (e : (snakeGraph w).edgeSet) : ℕ :=
  (Finset.univ.filter fun i : Fin p.len ↦ p.stepEdge i = e).card

/-- Definitional unfolding of `SnakeNEPath.edgeMult`. -/
theorem edgeMult_def {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (e : (snakeGraph w).edgeSet) :
    p.edgeMult e = (Finset.univ.filter fun i : Fin p.len ↦ p.stepEdge i = e).card := rfl

/-- Every edge has multiplicity at most `1` in a single NE lattice path. -/
theorem edgeMult_le_one {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (e : (snakeGraph w).edgeSet) : p.edgeMult e ≤ 1 := by
  rw [edgeMult_def, Finset.card_le_one]; intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact p.stepEdge_injective (hi.trans hj.symm)

/-- An edge has multiplicity `1` in `p` if and only if it is traversed by some step of `p`. -/
@[simp]
theorem edgeMult_eq_one_iff {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (e : (snakeGraph w).edgeSet) :
    p.edgeMult e = 1 ↔ ∃ i : Fin p.len, p.stepEdge i = e := by
  constructor
  · intro h
    have hpos : 0 < (Finset.univ.filter fun i : Fin p.len ↦ p.stepEdge i = e).card := by
      rw [← edgeMult_def]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    have hsing : (Finset.univ.filter fun j : Fin p.len ↦ p.stepEdge j = e) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ p.stepEdge_injective (hj.trans hi.symm), fun hj ↦ hj ▸ hi⟩
    rw [edgeMult_def, hsing, Finset.card_singleton]

/-- Every edge has multiplicity `0` or `1` in a single NE lattice path. -/
theorem edgeMult_eq_zero_or_one {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (e : (snakeGraph w).edgeSet) :
    p.edgeMult e = 0 ∨ p.edgeMult e = 1 := by have h := p.edgeMult_le_one e; omega

/-- Every traversed step edge has multiplicity `1` in `p`. -/
@[simp]
theorem edgeMult_stepEdge {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (i : Fin p.len) :
    p.edgeMult (p.stepEdge i) = 1 :=
  (p.edgeMult_eq_one_iff (p.stepEdge i)).mpr ⟨i, rfl⟩

/-- An edge has multiplicity `0` in `p` if and only if no step of `p` traverses it. -/
theorem edgeMult_eq_zero_iff {w : List SnakeStep} {u v : snakeVertices w}
    (p : SnakeNEPath w u v) (e : (snakeGraph w).edgeSet) :
    p.edgeMult e = 0 ↔ ∀ i : Fin p.len, p.stepEdge i ≠ e := by
  have h := p.edgeMult_eq_zero_or_one e; have h1 := p.edgeMult_eq_one_iff e
  constructor
  · intro hz i hi; have := h1.mpr ⟨i, hi⟩; omega
  · intro hne; rcases h with hz | ho
    · exact hz
    · obtain ⟨i, hi⟩ := h1.mp ho; exact absurd hi (hne i)

/-- The trivial `0`-step NE lattice path from `u` to `u`. -/
@[expose] def refl {w : List SnakeStep} (u : snakeVertices w) : SnakeNEPath w u u where
  len := 0; verts _ := u; start_eq := rfl; end_eq := rfl; step_ne i := Fin.elim0 i

@[simp]
theorem refl_edgeMult {w : List SnakeStep} (u : snakeVertices w)
    (e : (snakeGraph w).edgeSet) : (refl u).edgeMult e = 0 :=
  (refl u |>.edgeMult_eq_zero_iff e).mpr fun i ↦ Fin.elim0 i

/-- Concatenation of an NE lattice path from `u` to `v` with one from `v` to `t`. -/
@[expose] def append {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) : SnakeNEPath w u t where
  len := p.len + q.len
  verts i := if hi : i.val ≤ p.len then p.verts ⟨i.val, Nat.lt_succ_of_le hi⟩
    else q.verts ⟨i.val - p.len, by omega⟩
  start_eq := by simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact p.start_eq
  end_eq := by
    by_cases hq : q.len = 0
    · rw [dite_eq_left (by simp [hq]), show (⟨(Fin.last (p.len + q.len)).val, _⟩ : Fin (p.len +
      1)) =
        Fin.last p.len from Fin.ext (by simp [hq]), p.end_eq]
      exact ((Fin.ext (by simp [hq]) : (0 : Fin (q.len + 1)) =
        Fin.last q.len) ▸ q.start_eq).symm.trans q.end_eq
    · rw [dite_eq_right (by simp; omega),
        show (⟨(Fin.last (p.len + q.len)).val - p.len, _⟩ : Fin (q.len + 1)) =
        Fin.last q.len from Fin.ext (by simp), q.end_eq]
  step_ne i := by
    by_cases hi1 : i.val + 1 ≤ p.len
    · have hi0 : i.val ≤ p.len := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, hi0, hi1, ↓reduceDIte]
      exact p.step_ne ⟨i.val, by omega⟩
    · by_cases hi0 : i.val ≤ p.len
      · have hieq : i.val = p.len := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hi0, hi1, ↓reduceDIte]
        let j0 : Fin q.len := ⟨0, by omega⟩
        rw [show p.verts ⟨i.val, Nat.lt_succ_of_le hi0⟩ = q.verts j0.castSucc from by
            rw [show (⟨i.val, Nat.lt_succ_of_le hi0⟩ : Fin (p.len + 1)) = Fin.last p.len from
              Fin.ext (by simp [hieq]), p.end_eq, show j0.castSucc =
                0 from Fin.ext rfl, q.start_eq],
          show (⟨i.val + 1 - p.len, by omega⟩ : Fin (q.len + 1)) = j0.succ from
            Fin.ext (by simp [j0, hieq])]
        exact q.step_ne j0
      · simp only [Fin.val_succ, Fin.val_castSucc, hi0, hi1, ↓reduceDIte]
        let j : Fin q.len := ⟨i.val - p.len, by omega⟩
        rw [show (⟨i.val - p.len, by omega⟩ : Fin (q.len + 1)) = j.castSucc from Fin.ext rfl,
          show (⟨i.val + 1 - p.len, by omega⟩ : Fin (q.len + 1)) =
            j.succ from Fin.ext (by simp [j]; omega)]
        exact q.step_ne j

@[simp]
theorem append_len {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) : (p.append q).len = p.len + q.len := rfl

theorem append_verts_of_le {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) {k : ℕ} (hk : k ≤ p.len) :
    (p.append q).verts ⟨k, by dsimp [append]; omega⟩ = p.verts ⟨k, Nat.lt_succ_of_le hk⟩ :=
  dite_eq_left hk

theorem append_verts_of_ge {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) {k : ℕ} (hk1 : p.len ≤ k)
    (hk2 : k ≤ p.len + q.len) :
    (p.append q).verts ⟨k, by dsimp [append]; omega⟩ = q.verts ⟨k - p.len, by omega⟩ := by
  by_cases hlt : p.len < k
  · exact dite_eq_right (Nat.not_le_of_gt hlt)
  · obtain rfl : k = p.len := by omega
    rw [append_verts_of_le p q le_rfl,
      show (⟨p.len, Nat.lt_succ_self p.len⟩ : Fin (p.len + 1)) = Fin.last p.len from Fin.ext rfl,
      p.end_eq,
      show (⟨p.len - p.len, by omega⟩ : Fin (q.len + 1)) = 0 from Fin.ext (Nat.sub_self p.len),
      q.start_eq]

private lemma append_stepEdge_of_lt {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) (i : Fin p.len) :
    (p.append q).stepEdge ⟨i.val, by dsimp [append]; omega⟩ = p.stepEdge i := by
  apply Subtype.ext; rw [stepEdge_def, stepEdge_def]
  change s((p.append q).verts ⟨i.val, _⟩, (p.append q).verts ⟨i.val + 1, _⟩) =
    s(p.verts i.castSucc, p.verts i.succ)
  rw [append_verts_of_le p q (Nat.le_of_lt i.isLt), append_verts_of_le p q i.isLt]; rfl

private lemma append_stepEdge_of_ge {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) (j : Fin q.len) :
    (p.append q).stepEdge ⟨p.len + j.val, by dsimp [append]; omega⟩ = q.stepEdge j := by
  apply Subtype.ext; rw [stepEdge_def, stepEdge_def]
  change s((p.append q).verts ⟨p.len + j.val, _⟩, (p.append q).verts ⟨p.len + j.val + 1, _⟩) =
    s(q.verts j.castSucc, q.verts j.succ)
  rw [append_verts_of_ge p q (by omega) (by omega), append_verts_of_ge p q (by omega) (by omega)]
  refine congrArg₂ Sym2.mk (congrArg q.verts (Fin.ext ?_)) (congrArg q.verts (Fin.ext ?_)) <;>
    · dsimp; omega

/-- Concatenation of NE lattice paths adds edge multiplicities pointwise. -/
@[simp]
theorem append_edgeMult {w : List SnakeStep} {u v t : snakeVertices w}
    (p : SnakeNEPath w u v) (q : SnakeNEPath w v t) (e : (snakeGraph w).edgeSet) :
    (p.append q).edgeMult e = p.edgeMult e + q.edgeMult e := by
  rcases (p.append q).edgeMult_eq_zero_or_one e with h0 | h1
  · rw [h0, (p.edgeMult_eq_zero_iff e).mpr fun i hi ↦
        ((p.append q).edgeMult_eq_zero_iff e).mp h0 _ (append_stepEdge_of_lt p q i ▸ hi),
      (q.edgeMult_eq_zero_iff e).mpr fun j hj ↦
        ((p.append q).edgeMult_eq_zero_iff e).mp h0 _ (append_stepEdge_of_ge p q j ▸ hj)]
  · rw [h1]; obtain ⟨k, hk⟩ := ((p.append q).edgeMult_eq_one_iff e).mp h1
    by_cases hlt : k.val < p.len
    · let i : Fin p.len := ⟨k.val, hlt⟩
      have hp1 := (p.edgeMult_eq_one_iff e).mpr ⟨i, (append_stepEdge_of_lt p q i).symm.trans
        ((Fin.ext rfl : (⟨i.val, _⟩ : Fin _) = k) ▸ hk)⟩
      have hq0 := (q.edgeMult_eq_zero_iff e).mpr fun j hj ↦ by
        have hv := congrArg Fin.val ((p.append q).stepEdge_injective
          ((append_stepEdge_of_ge p q j).trans (hj.trans hk.symm)))
        dsimp at hv; omega
      omega
    · have hklt : k.val < p.len + q.len := k.isLt
      let j : Fin q.len := ⟨k.val - p.len, by omega⟩
      have hq1 := (q.edgeMult_eq_one_iff e).mpr ⟨j, (append_stepEdge_of_ge p q j).symm.trans
        ((Fin.ext (by simp [j]; omega) : (⟨p.len + j.val, _⟩ : Fin _) = k) ▸ hk)⟩
      have hp0 := (p.edgeMult_eq_zero_iff e).mpr fun i hi ↦ by
        have hv := congrArg Fin.val ((p.append q).stepEdge_injective
          ((append_stepEdge_of_lt p q i).trans (hi.trans hk.symm)))
        dsimp at hv; omega
      omega

end SnakeNEPath

/-- The suffix of the canonical lattice path $P_0$ of length `i.val + 1`, starting at
`canonicalPathVertex w hw ⟨w.length + 1 - i.val, _⟩` and ending at
`snakeTileTR w (Fin.last w.length)`. -/
@[expose] def canonicalNEPath (w : List SnakeStep) (hw : 1 ≤ w.length)
    (i : Fin (w.length + 2)) :
    SnakeNEPath w (canonicalPathVertex w hw ⟨w.length + 1 - i.val, by omega⟩)
      (snakeTileTR w (Fin.last w.length)) where
  len := i.val + 1
  verts j := canonicalPathVertex w hw ⟨(w.length + 1 - i.val) + j.val, by omega⟩
  start_eq := congrArg (canonicalPathVertex w hw) (Fin.ext (by simp))
  end_eq := by
    rw [show (⟨(w.length + 1 - i.val) + (Fin.last (i.val + 1)).val, _⟩ : Fin (w.length + 3)) =
      Fin.last (w.length + 2) from Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega),
      canonicalPathVertex_last]
  step_ne j := by
    have hjlt := j.isLt; let idx : Fin (w.length + 2) := ⟨(w.length + 1 - i.val) + j.val, by omega⟩
    rw [show (⟨(w.length + 1 - i.val) + j.castSucc.val, _⟩ : Fin (w.length + 3)) =
        idx.castSucc from Fin.ext rfl,
      show (⟨(w.length + 1 - i.val) + j.succ.val, _⟩ : Fin (w.length + 3)) =
        idx.succ from Fin.ext (by simp only [Fin.val_succ, idx]; omega)]
    exact canonicalPathVertex_step w hw idx

@[simp]
theorem canonicalNEPath_len (w : List SnakeStep) (hw : 1 ≤ w.length) (i : Fin (w.length + 2)) :
    (canonicalNEPath w hw i).len = i.val + 1 := rfl

/-- The prefix of the canonical lattice path $P_0$ from `snakeTileBL w 0` to
`canonicalPathVertex w hw k`. -/
@[expose] def canonicalPrefixNEPath (w : List SnakeStep) (hw : 1 ≤ w.length)
    (k : Fin (w.length + 3)) :
    SnakeNEPath w (snakeTileBL w 0) (canonicalPathVertex w hw k) where
  len := k.val
  verts j := canonicalPathVertex w hw ⟨j.val, by omega⟩
  start_eq := by
    rw [show (⟨(0 : Fin (k.val + 1)).val, by omega⟩ : Fin (w.length + 3)) = 0 from Fin.ext rfl,
      canonicalPathVertex_zero]
  end_eq := congrArg (canonicalPathVertex w hw) (Fin.ext rfl)
  step_ne j := by
    have hjlt := j.isLt; let idx : Fin (w.length + 2) := ⟨j.val, by omega⟩
    rw [show (⟨j.castSucc.val, by omega⟩ : Fin (w.length + 3)) = idx.castSucc from Fin.ext rfl,
      show (⟨j.succ.val, by omega⟩ : Fin (w.length + 3)) = idx.succ from Fin.ext rfl]
    exact canonicalPathVertex_step w hw idx

@[simp]
theorem canonicalPrefixNEPath_len (w : List SnakeStep) (hw : 1 ≤ w.length)
    (k : Fin (w.length + 3)) : (canonicalPrefixNEPath w hw k).len = k.val := rfl

private lemma canonicalNEPath_stepEdge_eq (w : List SnakeStep) (hw : 1 ≤ w.length)
    (i : Fin (w.length + 2)) (s : Fin (canonicalNEPath w hw i).len) :
    (canonicalNEPath w hw i).stepEdge s =
      canonicalPathEdge w hw ⟨(w.length + 1 - i.val) + s.val, by
        have hs : s.val < i.val + 1 := s.isLt; omega⟩ := by
  apply Subtype.ext; rw [SnakeNEPath.stepEdge_def, canonicalPathEdge_def]
  change s(canonicalPathVertex w hw _, canonicalPathVertex w hw _) =
    s(canonicalPathVertex w hw _, canonicalPathVertex w hw _)
  refine congrArg₂ Sym2.mk (congrArg _ (Fin.ext rfl)) (congrArg _ (Fin.ext rfl))

@[simp]
theorem canonicalNEPath_edgeMult_canonicalPathEdge (w : List SnakeStep) (hw : 1 ≤ w.length)
    (i j : Fin (w.length + 2)) :
    (canonicalNEPath w hw i).edgeMult (canonicalPathEdge w hw j) =
      if w.length + 1 - i.val ≤ j.val then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : w.length + 1 - i.val ≤ j.val
  · rw [ite_eq_left hij, SnakeNEPath.edgeMult_eq_one_iff]
    refine ⟨⟨j.val - (w.length + 1 - i.val), by dsimp [canonicalNEPath]; omega⟩, ?_⟩
    rw [canonicalNEPath_stepEdge_eq]; exact congrArg (canonicalPathEdge w hw)
      (Fin.ext (by simp; omega))
  · rw [ite_eq_right hij, SnakeNEPath.edgeMult_eq_zero_iff]
    intro s hs; rw [canonicalNEPath_stepEdge_eq] at hs
    have hidx := congrArg Fin.val (canonicalPathEdge_injective w hw hs); dsimp at hidx; omega

end NEPaths

section MixedLatticePaths

/-- Predicate asserting that an integer edge-multiplicity vector `f` on `snakeGraph w` is a
**mixed lattice path**: `f` is the multiset sum of `w.length + 2` NE lattice paths `L i` from
`canonicalPathVertex w hw ⟨w.length + 1 - i.val, _⟩` to `snakeTileTR w (Fin.last w.length)`. -/
@[expose] def IsMixedLatticePath (w : List SnakeStep) (hw : 1 ≤ w.length)
    (f : (snakeGraph w).edgeSet → ℕ) : Prop :=
  ∃ L : ∀ i : Fin (w.length + 2),
      SnakeNEPath w (canonicalPathVertex w hw ⟨w.length + 1 - i.val, by omega⟩)
        (snakeTileTR w (Fin.last w.length)),
    ∀ e : (snakeGraph w).edgeSet, f e = ∑ i : Fin (w.length + 2), (L i).edgeMult e

/-- Definitional unfolding of `Combinatorics.Grid.IsMixedLatticePath`. -/
theorem isMixedLatticePath_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (f : (snakeGraph w).edgeSet → ℕ) :
    IsMixedLatticePath w hw f ↔
      ∃ L : ∀ i : Fin (w.length + 2),
          SnakeNEPath w (canonicalPathVertex w hw ⟨w.length + 1 - i.val, by omega⟩)
            (snakeTileTR w (Fin.last w.length)),
        ∀ e : (snakeGraph w).edgeSet, f e = ∑ i : Fin (w.length + 2), (L i).edgeMult e := Iff.rfl

/-- A mixed lattice path on `snakeGraph w` (`1 ≤ w.length`). -/
@[ext]
structure MixedLatticePath (w : List SnakeStep) (hw : 1 ≤ w.length) where
  /-- Edge multiplicity assigned to each edge of `snakeGraph w`. -/
  mult : (snakeGraph w).edgeSet → ℕ
  /-- Witness that `mult` is a mixed lattice path. -/
  isMixed : IsMixedLatticePath w hw mult

namespace MixedLatticePath

/-- Pointwise extensionality for `MixedLatticePath`. -/
theorem ext_mult {w : List SnakeStep} {hw : 1 ≤ w.length}
    {P₁ P₂ : MixedLatticePath w hw} (h : ∀ e, P₁.mult e = P₂.mult e) : P₁ = P₂ :=
  MixedLatticePath.ext (funext h)

/-- Every edge multiplicity of a mixed lattice path is bounded by `w.length + 2`. -/
theorem mult_le {w : List SnakeStep} {hw : 1 ≤ w.length} (P : MixedLatticePath w hw)
    (e : (snakeGraph w).edgeSet) : P.mult e ≤ w.length + 2 := by
  obtain ⟨L, hL⟩ := P.isMixed; rw [hL e]
  calc ∑ i : Fin (w.length + 2), (L i).edgeMult e
      ≤ ∑ _i : Fin (w.length + 2), 1 := Finset.sum_le_sum fun i _ ↦ (L i).edgeMult_le_one e
    _ = w.length + 2 := by simp

instance instDecidableEq (w : List SnakeStep) (hw : 1 ≤ w.length) :
    DecidableEq (MixedLatticePath w hw) := fun P₁ P₂ ↦
  decidable_of_iff (∀ e : (snakeGraph w).edgeSet, P₁.mult e = P₂.mult e)
    ⟨ext_mult, fun h _ ↦ h ▸ rfl⟩

instance instFinite (w : List SnakeStep) (hw : 1 ≤ w.length) :
    Finite (MixedLatticePath w hw) :=
  Finite.of_injective (fun P e ↦ (⟨P.mult e, Nat.lt_succ_of_le (P.mult_le e)⟩ : Fin (w.length + 3)))
    fun _ _ h ↦ ext_mult fun e ↦ congrArg Fin.val (congrFun h e)

noncomputable instance instFintype (w : List SnakeStep) (hw : 1 ≤ w.length) :
    Fintype (MixedLatticePath w hw) := Fintype.ofFinite _

end MixedLatticePath

/-- The canonical mixed lattice path `P_0^mixed` realized by the suffixes
`canonicalNEPath w hw i`, assigning multiplicity `j.val + 1` to `canonicalPathEdge w hw j`
and `0` elsewhere. -/
@[expose] def canonicalMixedLatticePath (w : List SnakeStep) (hw : 1 ≤ w.length) :
    MixedLatticePath w hw where
  mult e := ∑ i : Fin (w.length + 2), (canonicalNEPath w hw i).edgeMult e
  isMixed := ⟨canonicalNEPath w hw, fun _ ↦ rfl⟩

/-- Definitional unfolding of `Combinatorics.Grid.canonicalMixedLatticePath`. -/
theorem canonicalMixedLatticePath_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (e : (snakeGraph w).edgeSet) :
    (canonicalMixedLatticePath w hw).mult e =
      ∑ i : Fin (w.length + 2), (canonicalNEPath w hw i).edgeMult e := rfl

/-- On `canonicalPathEdge w hw j`, `canonicalMixedLatticePath` assigns multiplicity `j.val + 1`. -/
@[simp]
theorem canonicalMixedLatticePath_mult_canonicalPathEdge (w : List SnakeStep)
    (hw : 1 ≤ w.length) (j : Fin (w.length + 2)) :
    (canonicalMixedLatticePath w hw).mult (canonicalPathEdge w hw j) = j.val + 1 := by
  rw [canonicalMixedLatticePath_def]; simp_rw [canonicalNEPath_edgeMult_canonicalPathEdge]
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun i : Fin (w.length + 2) ↦ w.length + 1 - i.val ≤ j.val) =
      Finset.univ.filter fun i : Fin (w.length + 2) ↦ w.length + 1 - j.val ≤ i.val := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt]
  have hbij : (Finset.univ.filter fun i : Fin (w.length + 2) ↦
      w.length + 1 - j.val ≤ i.val).card = j.val + 1 := by
    have heq := Finset.card_bij
      (s := Finset.univ.filter fun i : Fin (w.length + 2) ↦ w.length + 1 - j.val ≤ i.val)
      (t := Finset.range (j.val + 1)) (fun i _ ↦ i.val - (w.length + 1 - j.val))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range]; have := i.isLt; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hi₁ hi₂; exact Fin.ext (by omega))
      (fun m hm ↦ by
        simp only [Finset.mem_range] at hm
        let idx : Fin (w.length + 2) := ⟨(w.length + 1 - j.val) + m, by have := j.isLt; omega⟩
        exact ⟨idx, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega,
          by have hjlt := j.isLt; dsimp [idx]; omega⟩)
    rwa [Finset.card_range] at heq
  rw [hbij, Nat.cast_id]

/-- Off the range of `canonicalPathEdge w hw`, `canonicalMixedLatticePath` assigns multiplicity
`0`. -/
theorem canonicalMixedLatticePath_mult_of_notMem (w : List SnakeStep) (hw : 1 ≤ w.length)
    (e : (snakeGraph w).edgeSet) (he : ∀ j, canonicalPathEdge w hw j ≠ e) :
    (canonicalMixedLatticePath w hw).mult e = 0 := by
  rw [canonicalMixedLatticePath_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [SnakeNEPath.edgeMult_eq_zero_iff]; intro s hs; rw [canonicalNEPath_stepEdge_eq] at hs
  exact he _ hs

end MixedLatticePaths

section NEDAGFlow
/-- The endpoint of an unordered pair `e` opposite to `u` (or `u` if `u ∉ e`). -/
@[expose] def otherEndpoint (V : Type*) [DecidableEq V] (e : Sym2 V) (u : V) : V :=
  Sym2.lift ⟨fun a b ↦ if a = u then b else if b = u then a else u, fun a b ↦ by
    dsimp only; split_ifs <;> subst_vars <;> rfl⟩ e

private lemma otherEndpoint_mk_left {V : Type*} [DecidableEq V] (a b : V) :
    otherEndpoint V s(a, b) a = b := by
  change (if a = a then b else if b = a then a else a) = b; simp

private lemma otherEndpoint_mk_right {V : Type*} [DecidableEq V] (a b : V) (hab : a ≠ b) :
    otherEndpoint V s(a, b) b = a := by
  change (if a = b then b else if b = b then a else b) = a; simp [hab]

private lemma mk_otherEndpoint_eq {V : Type*} [DecidableEq V] {e : Sym2 V} {u : V}
    (hu : u ∈ e) : s(u, otherEndpoint V e u) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · change s(u, if u = u then b else if b = u then u else u) = s(u, b); simp
    · change s(u, if a = u then u else if u = u then a else u) = s(a, u)
      by_cases hau : a = u <;> simp [hau, Sym2.eq_swap]

/-- Outgoing NE degree of `f : (snakeGraph w).edgeSet → ℕ` at vertex `u`: sum of `f e` over
edges `e` incident to `u` whose other endpoint has strictly larger coordinate sum `x + y`. -/
@[expose] noncomputable def neOutDeg (w : List SnakeStep) (f : (snakeGraph w).edgeSet → ℕ)
    (u : snakeVertices w) : ℕ :=
  ∑ e : (snakeGraph w).incidenceSet u,
    let v := otherEndpoint (snakeVertices w) e.1 u
    if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then
      f ⟨e.1, (snakeGraph w).incidenceSet_subset u e.2⟩ else 0

/-- Incoming NE degree of `f : (snakeGraph w).edgeSet → ℕ` at vertex `u`: sum of `f e` over
edges `e` incident to `u` whose other endpoint has strictly smaller coordinate sum `x + y`. -/
@[expose] noncomputable def neInDeg (w : List SnakeStep) (f : (snakeGraph w).edgeSet → ℕ)
    (u : snakeVertices w) : ℕ :=
  ∑ e : (snakeGraph w).incidenceSet u,
    let v := otherEndpoint (snakeVertices w) e.1 u
    if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then
      f ⟨e.1, (snakeGraph w).incidenceSet_subset u e.2⟩ else 0

/-- Net flow `(neOutDeg w f u : ℤ) - (neInDeg w f u : ℤ)` for any integer edge weight
`g : (snakeGraph w).edgeSet → ℤ`, expressed directly over `edgeSet` for linearity. -/
@[expose] noncomputable def edgeNetFlow (w : List SnakeStep) (g : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) : ℤ :=
  ∑ e : (snakeGraph w).edgeSet,
    if u ∈ (e : Sym2 (snakeVertices w)) then
      let v := otherEndpoint (snakeVertices w) e.1 u
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then g e
      else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -g e
      else 0
    else 0

private lemma sum_incidenceSet_eq (w : List SnakeStep) (u : snakeVertices w)
    (h : (e : Sym2 (snakeVertices w)) → e ∈ (snakeGraph w).edgeSet → ℤ) :
    (∑ e : (snakeGraph w).incidenceSet u, h e.1 ((snakeGraph w).incidenceSet_subset u e.2)) =
      ∑ e : (snakeGraph w).edgeSet, if u ∈ (e : Sym2 (snakeVertices w)) then h e.1 e.2 else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_bij
    (fun e _ ↦ (⟨e.1, (snakeGraph w).incidenceSet_subset u e.2⟩ : (snakeGraph w).edgeSet))
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : (snakeGraph w).edgeSet → _) heq))
    (fun e he ↦ ⟨⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma neOutDeg_sub_neInDeg_eq_edgeNetFlow (w : List SnakeStep)
    (f : (snakeGraph w).edgeSet → ℕ) (u : snakeVertices w) :
    (neOutDeg w f u : ℤ) - (neInDeg w f u : ℤ) = edgeNetFlow w (fun e ↦ (f e : ℤ)) u := by
  classical
  rw [neOutDeg, neInDeg, Nat.cast_sum, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_zero]
  rw [sum_incidenceSet_eq w u (fun e he ↦
      let v := otherEndpoint (snakeVertices w) e u
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then (f ⟨e, he⟩ : ℤ) else 0),
    sum_incidenceSet_eq w u (fun e he ↦
      let v := otherEndpoint (snakeVertices w) e u
      if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then (f ⟨e, he⟩ : ℤ) else 0),
    ← Finset.sum_sub_distrib, edgeNetFlow]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ (e : Sym2 (snakeVertices w))
  · simp only [hu, ↓reduceIte]; have hfe : (f ⟨e.1, e.2⟩ : ℤ) = (f e : ℤ) := rfl
    rw [hfe]; split_ifs <;> omega
  · simp [hu]

private lemma edgeNetFlow_add (w : List SnakeStep) (g₁ g₂ : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ g₁ e + g₂ e) u = edgeNetFlow w g₁ u + edgeNetFlow w g₂ u := by
  simp only [edgeNetFlow, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ (e : Sym2 (snakeVertices w)) <;> simp only [hu, ↓reduceIte]
  · split_ifs <;> ring
  · rfl

private lemma edgeNetFlow_sub (w : List SnakeStep) (g₁ g₂ : (snakeGraph w).edgeSet → ℤ)
    (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ g₁ e - g₂ e) u = edgeNetFlow w g₁ u - edgeNetFlow w g₂ u := by
  simp only [edgeNetFlow, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ (e : Sym2 (snakeVertices w)) <;> simp only [hu, ↓reduceIte]
  · split_ifs <;> ring
  · rfl

private lemma edgeNetFlow_sum {ι : Type*} (s : Finset ι) (w : List SnakeStep)
    (g : ι → (snakeGraph w).edgeSet → ℤ) (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ ∑ i ∈ s, g i e) u = ∑ i ∈ s, edgeNetFlow w (g i) u := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, edgeNetFlow]
    exact Finset.sum_eq_zero fun e _ ↦ by
      by_cases hu : u ∈ (e : Sym2 (snakeVertices w)) <;> simp only [hu, ↓reduceIte]
      · split_ifs <;> rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [edgeNetFlow_add, ih]

private lemma edgeNetFlow_single_ne_step (w : List SnakeStep) {a b : snakeVertices w}
    (hab : (snakeGraph w).Adj a b)
    (hstep : (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 = (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 + 1)
    (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ if e = ⟨s(a, b), hab⟩ then (1 : ℤ) else 0) u =
      (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  let e₀ : (snakeGraph w).edgeSet := ⟨s(a, b), hab⟩
  rw [edgeNetFlow, Finset.sum_eq_single e₀]
  · have hne_ab : a ≠ b := (snakeGraph w).ne_of_adj hab
    by_cases hua : u = a
    · subst hua; simp only [show u ∈ (e₀ : Sym2 (snakeVertices w)) from Sym2.mem_mk_left u b,
        ↓reduceIte, e₀, otherEndpoint_mk_left]
      have hlt : (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 := by omega
      simp [hlt, hne_ab]
    · by_cases hub : u = b
      · subst hub; simp only [show u ∈ (e₀ : Sym2 (snakeVertices w)) from Sym2.mem_mk_right a u,
          ↓reduceIte, e₀, otherEndpoint_mk_right a u hne_ab]
        have hlt : (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 := by omega
        have hnot : ¬ ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2) := by omega
        simp [hlt, hnot, hua]
      · have hu_not : u ∉ (e₀ : Sym2 (snakeVertices w)) := by
          change u ∉ s(a, b); rw [Sym2.mem_iff]; tauto
        simp [hu_not, hua, hub]
  · intro e _ hne; by_cases hu : u ∈ (e : Sym2 (snakeVertices w))
    · simp only [hu, ↓reduceIte]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; split_ifs <;> rfl
    · simp [hu]
  · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim

private lemma edgeNetFlow_nePath (w : List SnakeStep) {a b : snakeVertices w}
    (p : SnakeNEPath w a b) (u : snakeVertices w) :
    edgeNetFlow w (fun e ↦ (p.edgeMult e : ℤ)) u =
      (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  have hmult : (fun e : (snakeGraph w).edgeSet ↦ (p.edgeMult e : ℤ)) =
      fun e ↦ ∑ i : Fin p.len, if e = p.stepEdge i then (1 : ℤ) else 0 := by
    ext e; rcases p.edgeMult_eq_zero_or_one e with h0 | h1
    · rw [h0, Nat.cast_zero]; symm
      exact Finset.sum_eq_zero fun i _ ↦ by simp [((p.edgeMult_eq_zero_iff e).mp h0 i).symm]
    · obtain ⟨i₀, hi₀⟩ := (p.edgeMult_eq_one_iff e).mp h1
      rw [h1, Nat.cast_one]; symm; rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        simp [show e ≠ p.stepEdge i from fun h ↦ hne (p.stepEdge_injective (hi₀.trans h).symm)]
      · intro hm; exact (hm (Finset.mem_univ i₀)).elim
  rw [hmult, edgeNetFlow_sum]
  have hterm : ∀ i : Fin p.len,
      edgeNetFlow w (fun e ↦ if e = p.stepEdge i then (1 : ℤ) else 0) u =
        (if u = p.verts i.castSucc then 1 else 0) - (if u = p.verts i.succ then 1 else 0) :=
    fun i ↦ edgeNetFlow_single_ne_step w (p.stepEdge i).2 (by
      have h1 := p.verts_sum_coords i.castSucc; have h2 := p.verts_sum_coords i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      change (p.verts i.succ : ℤ × ℤ).1 + (p.verts i.succ : ℤ × ℤ).2 =
        (p.verts i.castSucc : ℤ × ℤ).1 + (p.verts i.castSucc : ℤ × ℤ).2 + 1; omega) u
  simp_rw [hterm]
  have htele : ∀ (m : ℕ) (verts : Fin (m + 1) → snakeVertices w),
      (∑ i : Fin m, ((if u = verts i.castSucc then (1 : ℤ) else 0) -
          (if u = verts i.succ then 1 else 0))) =
        (if u = verts 0 then (1 : ℤ) else 0) - (if u = verts (Fin.last m) then 1 else 0) := by
    intro m; induction m with
    | zero => intro verts; simp
    | succ m ih =>
      intro verts; rw [Fin.sum_univ_castSucc]
      rw [show (fun i : Fin m ↦ ((if u = verts i.castSucc.castSucc then (1 : ℤ) else 0) -
            (if u = verts i.castSucc.succ then 1 else 0))) =
          fun i : Fin m ↦ ((if u = verts i.castSucc.castSucc then (1 : ℤ) else 0) -
            (if u = verts i.succ.castSucc then 1 else 0)) from rfl,
        ih (fun k ↦ verts k.castSucc), show (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2))
          from Fin.ext rfl, show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl]
      ring
  rw [htele p.len p.verts, p.start_eq, p.end_eq]

/-- Canonical net flow at vertex `u`: `+1` at each starting vertex
`canonicalPathVertex w hw j.castSucc` (`j : Fin (w.length + 2)`), `-(w.length + 2)` at
`snakeTileTR w (Fin.last w.length)`, and `0` at all other vertices. -/
@[expose] def canonicalFlowNet (w : List SnakeStep) (hw : 1 ≤ w.length)
    (u : snakeVertices w) : ℤ :=
  (∑ j : Fin (w.length + 2), if u = canonicalPathVertex w hw j.castSucc then 1 else 0) -
    if u = snakeTileTR w (Fin.last w.length) then (w.length + 2 : ℤ) else 0

/-- Definitional unfolding of `Combinatorics.Grid.canonicalFlowNet`. -/
theorem canonicalFlowNet_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (u : snakeVertices w) :
    canonicalFlowNet w hw u =
      (∑ j : Fin (w.length + 2), if u = canonicalPathVertex w hw j.castSucc then 1 else 0) -
        if u = snakeTileTR w (Fin.last w.length) then (w.length + 2 : ℤ) else 0 := rfl

private lemma sum_canonical_starts_eq (w : List SnakeStep) (hw : 1 ≤ w.length)
    (u : snakeVertices w) :
    (∑ i : Fin (w.length + 2),
      if u = canonicalPathVertex w hw ⟨w.length + 1 - i.val, by omega⟩ then (1 : ℤ) else 0) =
      ∑ j : Fin (w.length + 2), if u = canonicalPathVertex w hw j.castSucc then 1 else 0 :=
  Fintype.sum_equiv (Equiv.ofBijective
    (fun i : Fin (w.length + 2) ↦ (⟨w.length + 1 - i.val, by omega⟩ : Fin (w.length + 2)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      have h1 := i₁.isLt; have h2 := i₂.isLt; exact Fin.ext (by omega), rfl⟩)) _ _ fun _ ↦ rfl

private lemma exists_neOut_edge_of_pos (w : List SnakeStep) (f : (snakeGraph w).edgeSet → ℕ)
    (u : snakeVertices w) (hu : 0 < neOutDeg w f u) :
    ∃ (v : snakeVertices w) (huv : (snakeGraph w).Adj u v),
      (((v : ℤ × ℤ).1 = (u : ℤ × ℤ).1 + 1 ∧ (v : ℤ × ℤ).2 = (u : ℤ × ℤ).2) ∨
       ((v : ℤ × ℤ).1 = (u : ℤ × ℤ).1 ∧ (v : ℤ × ℤ).2 = (u : ℤ × ℤ).2 + 1)) ∧
      1 ≤ f ⟨s(u, v), huv⟩ := by
  classical
  have hex : ∃ e : (snakeGraph w).incidenceSet u,
      (let v := otherEndpoint (snakeVertices w) e.1 u
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then
        f ⟨e.1, (snakeGraph w).incidenceSet_subset u e.2⟩ else 0) ≠ 0 := by
    by_contra! hall; have hz : neOutDeg w f u = 0 := Finset.sum_eq_zero fun e _ ↦ hall e; omega
  obtain ⟨e, he⟩ := hex; dsimp only at he; split_ifs at he with hlt
  · let v := otherEndpoint (snakeVertices w) e.1 u
    have he_eq : s(u, v) = e.1 := mk_otherEndpoint_eq e.2.2
    have huv : (snakeGraph w).Adj u v := by
      rw [← SimpleGraph.mem_edgeSet, he_eq]; exact (snakeGraph w).incidenceSet_subset u e.2
    have hadj := snakeGraph_adj.mp huv; rw [gridGraphZ2_adj_iff] at hadj
    change (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 at hlt
    have hstep : ((v : ℤ × ℤ).1 = (u : ℤ × ℤ).1 + 1 ∧ (v : ℤ × ℤ).2 = (u : ℤ × ℤ).2) ∨
        ((v : ℤ × ℤ).1 = (u : ℤ × ℤ).1 ∧ (v : ℤ × ℤ).2 = (u : ℤ × ℤ).2 + 1) := by
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> [ (exfalso; omega);
        exact Or.inr ⟨h1.symm, by omega⟩; (exfalso; omega); exact Or.inl ⟨by omega, h1.symm⟩ ]
    exact ⟨v, huv, hstep, (Subtype.ext he_eq : (⟨s(u, v), huv⟩ : (snakeGraph w).edgeSet) =
      ⟨e.1, (snakeGraph w).incidenceSet_subset u e.2⟩) ▸ Nat.pos_of_ne_zero he⟩
  · exact absurd rfl he

private lemma le_neOutDeg_of_adj {w : List SnakeStep} {f : (snakeGraph w).edgeSet → ℕ}
    {a b : snakeVertices w} (hab : (snakeGraph w).Adj a b)
    (hlt : (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2) :
    f ⟨s(a, b), hab⟩ ≤ neOutDeg w f a := by
  let inc : (snakeGraph w).incidenceSet a := ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩
  have hle := Finset.single_le_sum (f := fun x : (snakeGraph w).incidenceSet a ↦
    let u' := otherEndpoint (snakeVertices w) x.1 a
    if (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (u' : ℤ × ℤ).1 + (u' : ℤ × ℤ).2 then
      f ⟨x.1, (snakeGraph w).incidenceSet_subset a x.2⟩ else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ inc)
  dsimp only at hle
  rwa [otherEndpoint_mk_left a b, ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt hnot)] at hle

private lemma le_neInDeg_of_adj {w : List SnakeStep} {f : (snakeGraph w).edgeSet → ℕ}
    {a b : snakeVertices w} (hab : (snakeGraph w).Adj a b)
    (hlt : (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2) :
    f ⟨s(a, b), hab⟩ ≤ neInDeg w f b := by
  let inc : (snakeGraph w).incidenceSet b := ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩
  have hle := Finset.single_le_sum (f := fun x : (snakeGraph w).incidenceSet b ↦
    let u' := otherEndpoint (snakeVertices w) x.1 b
    if (u' : ℤ × ℤ).1 + (u' : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 then
      f ⟨x.1, (snakeGraph w).incidenceSet_subset b x.2⟩ else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ inc)
  dsimp only at hle
  rwa [otherEndpoint_mk_right a b ((snakeGraph w).ne_of_adj hab),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt hnot)] at hle

private lemma exists_nePath_peel (w : List SnakeStep) (f : (snakeGraph w).edgeSet → ℕ)
    (a : snakeVertices w) (ha : 0 < neOutDeg w f a)
    (hnoSink : ∀ v : snakeVertices w, v ≠ snakeTileTR w (Fin.last w.length) →
      0 < neInDeg w f v → neInDeg w f v ≤ neOutDeg w f v) :
    ∃ p : SnakeNEPath w a (snakeTileTR w (Fin.last w.length)),
      ∀ i : Fin p.len, 1 ≤ f (p.stepEdge i) := by
  let t := snakeTileTR w (Fin.last w.length); let M : ℤ := (t : ℤ × ℤ).1 + (t : ℤ × ℤ).2
  suffices hmain : ∀ d : ℕ, ∀ u : snakeVertices w, M - ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2) = d →
      (u = a ∨ 0 < neInDeg w f u) → ∃ q : SnakeNEPath w u t, ∀ i : Fin q.len, 1 ≤ f (q.stepEdge i)
    from hmain (M - ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2)).toNat a
      (Int.toNat_of_nonneg (sub_nonneg.mpr (snakeVertices_sum_le_TR w a))).symm (Or.inl rfl)
  intro d; induction d with
  | zero =>
    intro u hd _
    obtain rfl : u = t := snakeVertices_eq_TR_of_sum_eq w u (by linarith [show M - _ = 0 from hd])
    exact ⟨SnakeNEPath.refl t, fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro u hd hu_cond
    have hu_ne : u ≠ t := fun heq ↦ by subst heq; change M - M = ((d + 1 : ℕ) : ℤ) at hd; omega
    have hu_out : 0 < neOutDeg w f u := by
      rcases hu_cond with rfl | hin
      · exact ha
      · exact lt_of_lt_of_le hin (hnoSink u hu_ne hin)
    obtain ⟨v, huv, hstep, hfuv⟩ := exists_neOut_edge_of_pos w f u hu_out
    have hlt_uv : (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 := by
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hin_v : 0 < neInDeg w f v := lt_of_lt_of_le hfuv (le_neInDeg_of_adj huv hlt_uv)
    have hsum_v : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 = (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 + 1 := by
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hdv : M - ((v : ℤ × ℤ).1 + (v : ℤ × ℤ).2) = d := by
      rw [hsum_v]; have : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := Nat.cast_succ d; linarith
    obtain ⟨q, hq⟩ := ih v hdv (Or.inr hin_v)
    let step1 : SnakeNEPath w u v :=
      { len := 1, verts := fun j ↦ if j.val = 0 then u else v,
        start_eq := rfl, end_eq := rfl, step_ne := fun j ↦ by fin_cases j; exact hstep }
    refine ⟨step1.append q, fun i ↦ ?_⟩
    have heq1 := (step1.append q).edgeMult_stepEdge i
    have hadd := SnakeNEPath.append_edgeMult step1 q ((step1.append q).stepEdge i)
    rcases step1.edgeMult_eq_zero_or_one ((step1.append q).stepEdge i) with hs0 | hs1
    · rw [heq1, hs0, zero_add] at hadd
      obtain ⟨j, hj⟩ := (q.edgeMult_eq_one_iff _).mp hadd.symm; rw [← hj]; exact hq j
    · obtain ⟨j, hj⟩ := (step1.edgeMult_eq_one_iff _).mp hs1
      have heq : step1.stepEdge j = ⟨s(u, v), huv⟩ := by fin_cases j; exact Subtype.ext rfl
      rw [← hj, heq]; exact hfuv

private lemma zero_of_circulation (w : List SnakeStep) (r : (snakeGraph w).edgeSet → ℕ)
    (hcirc : ∀ u : snakeVertices w, edgeNetFlow w (fun e ↦ (r e : ℤ)) u = 0)
    (e : (snakeGraph w).edgeSet) : r e = 0 := by
  have hnonneg : ∀ v : snakeVertices w, 0 ≤ (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 := fun v ↦ by
    have h := mem_snakeVertices_nonneg w v.2; omega
  have hzero_vertex : ∀ u : snakeVertices w, neInDeg w r u = 0 ∧ neOutDeg w r u = 0 := by
    suffices hnat : ∀ n : ℕ, ∀ v : snakeVertices w,
        ((v : ℤ × ℤ).1 + (v : ℤ × ℤ).2).toNat = n → neInDeg w r v = 0 ∧ neOutDeg w r v = 0
      from fun u ↦ hnat _ u rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      have hin : neInDeg w r v = 0 := by
        rw [neInDeg]; refine Finset.sum_eq_zero fun inc _ ↦ ?_; dsimp only; split_ifs with hlt
        · let u' := otherEndpoint (snakeVertices w) inc.1 v
          have hu'0 := hnonneg u'; have hv0 := hnonneg v
          have hlt' : (u' : ℤ × ℤ).1 + (u' : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 := hlt
          have hout_u' := (ih _ (by rw [← hv]; exact (Int.toNat_lt_toNat
            (lt_of_le_of_lt hu'0 hlt')).mpr hlt') u' rfl).2
          have he_eq : s(u', v) = inc.1 := Eq.trans Sym2.eq_swap (mk_otherEndpoint_eq inc.2.2)
          have hu'v : (snakeGraph w).Adj u' v := by
            rw [← SimpleGraph.mem_edgeSet, he_eq]; exact (snakeGraph w).incidenceSet_subset v inc.2
          rw [show (⟨inc.1, (snakeGraph w).incidenceSet_subset v inc.2⟩ : (snakeGraph w).edgeSet) =
            ⟨s(u', v), hu'v⟩ from Subtype.ext he_eq.symm]
          exact Nat.eq_zero_of_le_zero ((le_neOutDeg_of_adj (f := r) hu'v hlt').trans hout_u'.le)
        · rfl
      have hnet := hcirc v
      rw [← neOutDeg_sub_neInDeg_eq_edgeNetFlow, hin, Nat.cast_zero, sub_zero,
        Nat.cast_eq_zero] at hnet
      exact ⟨hin, hnet⟩
  rcases e with ⟨⟨a, b⟩, hab⟩; have hadj := snakeGraph_adj.mp hab
  rw [gridGraphZ2_adj_iff] at hadj; dsimp at hadj
  rcases (by rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> [exact Or.inr (by omega);
    exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inl (by omega)] :
    ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2) ∨
    ((b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 < (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2)) with hlt | hlt
  · exact Nat.eq_zero_of_le_zero ((le_neOutDeg_of_adj (f := r) hab hlt).trans (hzero_vertex a).2.le)
  · rw [show (⟨s(a, b), hab⟩ : (snakeGraph w).edgeSet) = ⟨s(b, a), hab.symm⟩ from
      Subtype.ext Sym2.eq_swap]
    exact Nat.eq_zero_of_le_zero
      ((le_neOutDeg_of_adj (f := r) hab.symm hlt).trans (hzero_vertex b).2.le)

/-- **DAG flow characterization of mixed lattice paths**: an edge-multiplicity assignment
`f : (snakeGraph w).edgeSet → ℕ` is a mixed lattice path if and only if at every vertex `u`,
`(neOutDeg w f u : ℤ) - (neInDeg w f u : ℤ) = canonicalFlowNet w hw u`. -/
theorem isMixedLatticePath_iff_flow (w : List SnakeStep) (hw : 1 ≤ w.length)
    (f : (snakeGraph w).edgeSet → ℕ) :
    IsMixedLatticePath w hw f ↔ ∀ u : snakeVertices w,
      (neOutDeg w f u : ℤ) - (neInDeg w f u : ℤ) = canonicalFlowNet w hw u := by
  constructor
  · rintro ⟨L, hL⟩ u
    rw [neOutDeg_sub_neInDeg_eq_edgeNetFlow, show (fun e ↦ (f e : ℤ)) =
      fun e ↦ ∑ i : Fin (w.length + 2), ((L i).edgeMult e : ℤ) from
      funext fun e ↦ by rw [hL e, Nat.cast_sum], edgeNetFlow_sum]
    simp_rw [edgeNetFlow_nePath]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_ite, mul_one, mul_zero, sum_canonical_starts_eq, canonicalFlowNet_def]; simp
  · intro hflow; simp_rw [neOutDeg_sub_neInDeg_eq_edgeNetFlow] at hflow
    let t := snakeTileTR w (Fin.last w.length)
    let startV : ℕ → snakeVertices w := fun m ↦
      if hm : m < w.length + 2 then canonicalPathVertex w hw ⟨w.length + 1 - m, by omega⟩ else t
    have hpeel : ∀ k : ℕ, k ≤ w.length + 2 →
        ∃ (L : ∀ i : Fin k, SnakeNEPath w (startV i.val) t) (r : (snakeGraph w).edgeSet → ℕ),
          (∀ e, f e = r e + ∑ i : Fin k, (L i).edgeMult e) ∧
          (∀ u : snakeVertices w, edgeNetFlow w (fun e ↦ (r e : ℤ)) u =
            (∑ j : Fin (w.length + 2 - k),
              if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0) -
            if u = t then ((w.length + 2 - k : ℕ) : ℤ) else 0) := by
      intro k; induction k with
      | zero =>
        intro _; refine ⟨fun i ↦ Fin.elim0 i, f, fun e ↦ by simp, fun u ↦ ?_⟩
        rw [hflow u, canonicalFlowNet_def]
        exact congrArg₂ (· - ·)
          (Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun _ ↦ rfl) rfl
      | succ k ih =>
        intro hk; obtain ⟨Lprev, r, hdecomp, hrflow⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Fin (w.length + 2 - k) := ⟨w.length + 1 - k, by omega⟩
        let idxFull : Fin (w.length + 3) := ⟨w.length + 1 - k, by omega⟩
        have hstart_eq : startV k = canonicalPathVertex w hw idxFull := dite_eq_left (by omega)
        have ha_out : 0 < neOutDeg w r (startV k) := by
          have hnet := hrflow (canonicalPathVertex w hw idxFull)
          rw [← neOutDeg_sub_neInDeg_eq_edgeNetFlow] at hnet
          have hne_t : canonicalPathVertex w hw idxFull ≠ t := by
            intro heq
            have hs1 := canonicalPathVertex_sum_coords w hw idxFull
            have hs2 := fst_add_snd_snakeTileOrigin w (Fin.last w.length)
            have ht1 := congrArg Prod.fst (snakeTileTR_val w (Fin.last w.length))
            have ht2 := congrArg Prod.snd (snakeTileTR_val w (Fin.last w.length))
            rw [heq] at hs1; simp only [Fin.val_last] at hs2
            have hsum_t : (t : ℤ × ℤ).1 + (t : ℤ × ℤ).2 = (w.length : ℤ) + 2 := by
              change (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).1 +
                (snakeTileTR w (Fin.last w.length) : ℤ × ℤ).2 = _; rw [ht1, ht2]; omega
            change (t : ℤ × ℤ).1 + (t : ℤ × ℤ).2 = ((w.length + 1 - k : ℕ) : ℤ) at hs1
            omega
          have hle := Finset.single_le_sum
            (f := fun j : Fin (w.length + 2 - k) ↦ if canonicalPathVertex w hw idxFull =
              canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0)
            (fun _ _ ↦ by split_ifs <;> omega) (Finset.mem_univ idx)
          rw [show (⟨idx.val, by omega⟩ : Fin (w.length + 3)) = idxFull from Fin.ext rfl] at hle
          simp only [↓reduceIte] at hle
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_t), sub_zero] at hnet
          rw [hstart_eq]; exact Nat.cast_lt.mp (by omega :
            (0 : ℤ) < (neOutDeg w r (canonicalPathVertex w hw idxFull) : ℤ))
        have hnoSink : ∀ v : snakeVertices w,
            v ≠ t → 0 < neInDeg w r v → neInDeg w r v ≤ neOutDeg w r v := by
          intro v hvt _; have hnet := hrflow v
          rw [← neOutDeg_sub_neInDeg_eq_edgeNetFlow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hvt), sub_zero] at hnet
          have hsum_nn : (0 : ℤ) ≤ ∑ j : Fin (w.length + 2 - k),
              if v = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0 :=
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
          omega
        obtain ⟨p, hp⟩ := exists_nePath_peel w r (startV k) ha_out hnoSink
        let r' : (snakeGraph w).edgeSet → ℕ := fun e ↦ r e - p.edgeMult e
        have hr'_eq : ∀ e, (r' e : ℤ) = (r e : ℤ) - (p.edgeMult e : ℤ) := fun e ↦ by
          rcases p.edgeMult_eq_zero_or_one e with h0 | h1
          · simp [r', h0]
          · obtain ⟨s, hs⟩ := (p.edgeMult_eq_one_iff e).mp h1
            simp [r', h1, Int.ofNat_sub (hs ▸ hp s)]
        let Lnext : ∀ i : Fin (k + 1), SnakeNEPath w (startV i.val) t := fun i ↦
          if hi : i.val < k then Lprev ⟨i.val, hi⟩ else Equiv.cast (congrArg
            (fun v ↦ SnakeNEPath w v t) (congrArg startV (show k = i.val by omega))) p
        refine ⟨Lnext, r', fun e ↦ ?_, fun u ↦ ?_⟩
        · have hsnoc : (∑ i : Fin (k + 1), (Lnext i).edgeMult e) =
              (∑ i : Fin k, (Lprev i).edgeMult e) + p.edgeMult e := by
            rw [Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ (Lnext i).edgeMult e)]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
            · dsimp only [Lnext]; rw [dite_eq_left (by simp [i.isLt])]; rfl
            · dsimp only [Lnext]; rw [dite_eq_right (by simp : ¬ (Fin.last k).val < k)]
              exact (by rintro u₁ _ rfl q; rfl :
                ∀ {u₁ u₂ : snakeVertices w} (h : u₁ = u₂) (q : SnakeNEPath w u₁ t),
                  (Equiv.cast (congrArg (fun v ↦ SnakeNEPath w v t) h) q).edgeMult e = q.edgeMult e)
                (congrArg startV (Fin.val_last k).symm) p
          have hle : p.edgeMult e ≤ r e := by
            rcases p.edgeMult_eq_zero_or_one e with h0 | h1
            · omega
            · obtain ⟨s, hs⟩ := (p.edgeMult_eq_one_iff e).mp h1; exact h1 ▸ hs ▸ hp s
          rw [hdecomp e, hsnoc]; dsimp [r']; omega
        · rw [show (fun e ↦ (r' e : ℤ)) = fun e ↦ (r e : ℤ) - (p.edgeMult e : ℤ) from funext hr'_eq,
            edgeNetFlow_sub, hrflow u, edgeNetFlow_nePath (w := w) p u]
          have hsplit : (∑ j : Fin (w.length + 2 - k),
              if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0) =
              (∑ j : Fin (w.length + 2 - (k + 1)),
                if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0) +
              if u = startV k then 1 else 0 := by
            let m := w.length + 2 - (k + 1)
            have hm_eq : w.length + 2 - k = m + 1 := by omega
            have h1 := Fintype.sum_equiv (Fin.castOrderIso hm_eq).toEquiv
              (fun j : Fin (w.length + 2 - k) ↦
                if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0)
              (fun j : Fin (m + 1) ↦
                if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0) fun _ ↦ rfl
            rw [h1, Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦
              if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0)]
            congr 1; rw [hstart_eq]; congr 1
            exact congrArg (fun v ↦ (u = v)) (congrArg (canonicalPathVertex w hw) (Fin.ext (by
              rw [Fin.val_last]; change w.length + 2 - (k + 1) = w.length + 1 - k; omega)))
          rw [hsplit, show ((w.length + 2 - k : ℕ) : ℤ) = ((w.length + 2 - (k + 1) : ℕ) : ℤ) + 1
            from by omega]
          by_cases hut : u = t <;> simp only [t, hut, ↓reduceIte] <;> ring
    obtain ⟨L, r, hdecomp, hrflow⟩ := hpeel (w.length + 2) le_rfl
    have hr_zero : ∀ e, r e = 0 := zero_of_circulation w r fun u ↦ by
      have h := hrflow u; have hsub : w.length + 2 - (w.length + 2) = 0 := Nat.sub_self _
      have hsum0 : (∑ j : Fin (w.length + 2 - (w.length + 2)),
          if u = canonicalPathVertex w hw ⟨j.val, by omega⟩ then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (Fin.cast hsub j)
      rwa [hsum0, zero_sub, hsub, Nat.cast_zero, ite_self, neg_zero] at h
    have hst_all : ∀ i : Fin (w.length + 2),
        startV i.val = canonicalPathVertex w hw ⟨w.length + 1 - i.val, by omega⟩ := fun i ↦
      dite_eq_left i.isLt
    refine ⟨fun i ↦ Equiv.cast (congrArg (fun v ↦ SnakeNEPath w v t) (hst_all i)) (L i), fun e ↦ ?_⟩
    rw [hdecomp e, hr_zero e, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ (by rintro u₁ _ rfl q; rfl :
      ∀ {u₁ u₂ : snakeVertices w} (h : u₁ = u₂) (q : SnakeNEPath w u₁ t),
        q.edgeMult e = (Equiv.cast (congrArg (fun v ↦ SnakeNEPath w v t) h) q).edgeMult e)
      (hst_all i) (L i)

end NEDAGFlow

section TileFlipOrder

/-- Integer edge-multiplicity delta of a positive $RU \mapsto UR$ tile flip on tile $T_k$:
`-1` on the bottom and right edges of $T_k$, `+1` on the left and top edges of $T_k$, and `0`
on all other edges of `snakeGraph w`. -/
@[expose] noncomputable def latticeFlipDelta (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) : ℤ :=
  if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k ∨
      (e : Sym2 (snakeVertices w)) = snakeTileTopEdge w k then 1
  else if (e : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k ∨
      (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w k then -1
  else 0

/-- Definitional unfolding of `Combinatorics.Grid.latticeFlipDelta`. -/
theorem latticeFlipDelta_def (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) :
    latticeFlipDelta w k e =
      if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k ∨
          (e : Sym2 (snakeVertices w)) = snakeTileTopEdge w k then 1
      else if (e : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k ∨
          (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w k then -1
      else 0 := rfl

@[simp] theorem latticeFlipDelta_left (w : List SnakeStep) (k : Fin (w.length + 1)) :
    latticeFlipDelta w k ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ = 1 := by
  rw [latticeFlipDelta_def]; simp

@[simp] theorem latticeFlipDelta_top (w : List SnakeStep) (k : Fin (w.length + 1)) :
    latticeFlipDelta w k ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ = 1 := by
  rw [latticeFlipDelta_def]; simp

@[simp] theorem latticeFlipDelta_bottom (w : List SnakeStep) (k : Fin (w.length + 1)) :
    latticeFlipDelta w k ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ = -1 := by
  rw [latticeFlipDelta_def]
  simp [(snakeTileHorizontal_ne_vertical w k).1, snakeTileBottomEdge_ne_topEdge w k]

@[simp] theorem latticeFlipDelta_right (w : List SnakeStep) (k : Fin (w.length + 1)) :
    latticeFlipDelta w k ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ = -1 := by
  rw [latticeFlipDelta_def]
  simp [(snakeTileLeftEdge_ne_rightEdge w k).symm,
    (snakeTileHorizontal_ne_vertical w k).2.2.2.symm]

theorem latticeFlipDelta_of_ne (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet)
    (hB : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k)
    (hT : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k)
    (hL : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k)
    (hR : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k) :
    latticeFlipDelta w k e = 0 := by rw [latticeFlipDelta_def]; simp [hB, hT, hL, hR]

theorem latticeFlipDelta_tileBoundaryProbeEdge_of_ne (w : List SnakeStep)
    {j k : Fin (w.length + 1)} (hjk : j ≠ k) :
    latticeFlipDelta w j (tileBoundaryProbeEdge w k) = 0 := by
  have hne := tileBoundaryProbeEdge_ne_tileEdges w hjk
  exact latticeFlipDelta_of_ne w j _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2

theorem latticeFlipDelta_tileBoundaryProbeEdge_sq (w : List SnakeStep)
    (k : Fin (w.length + 1)) :
    latticeFlipDelta w k (tileBoundaryProbeEdge w k) *
      latticeFlipDelta w k (tileBoundaryProbeEdge w k) = 1 := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rw [tileBoundaryProbeEdge_zero, latticeFlipDelta_left]; ring
  · cases hi : w[i.val] with
    | right => rw [tileBoundaryProbeEdge_succ_right w i hi, latticeFlipDelta_bottom]; ring
    | up => rw [tileBoundaryProbeEdge_succ_up w i hi, latticeFlipDelta_left]; ring

/-- Every tile-flip delta `latticeFlipDelta w k` has net flow `0` at every vertex `u`. -/
theorem netFlow_latticeFlipDelta (w : List SnakeStep) (k : Fin (w.length + 1))
    (u : snakeVertices w) :
    edgeNetFlow w (latticeFlipDelta w k) u = 0 := by
  classical
  let eL : (snakeGraph w).edgeSet := ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
  let eT : (snakeGraph w).edgeSet := ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩
  let eB : (snakeGraph w).edgeSet := ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
  let eR : (snakeGraph w).edgeSet := ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
  have hLT : eL ≠ eT := fun h ↦
    (snakeTileHorizontal_ne_vertical w k).2.2.1 (congrArg Subtype.val h).symm
  have hLB : eL ≠ eB := fun h ↦
    (snakeTileHorizontal_ne_vertical w k).1 (congrArg Subtype.val h).symm
  have hLR : eL ≠ eR := fun h ↦ snakeTileLeftEdge_ne_rightEdge w k (congrArg Subtype.val h)
  have hTB : eT ≠ eB := fun h ↦ snakeTileBottomEdge_ne_topEdge w k (congrArg Subtype.val h).symm
  have hTR : eT ≠ eR := fun h ↦ (snakeTileHorizontal_ne_vertical w k).2.2.2 (congrArg Subtype.val h)
  have hBR : eB ≠ eR := fun h ↦ (snakeTileHorizontal_ne_vertical w k).2.1 (congrArg Subtype.val h)
  have hdecomp : latticeFlipDelta w k = fun e ↦ (if e = eL then (1 : ℤ) else 0) +
      (if e = eT then 1 else 0) - ((if e = eB then 1 else 0) + (if e = eR then 1 else 0)) := by
    ext e
    by_cases h1 : e = eL
    · subst h1; simp [eL, latticeFlipDelta_left, hLT, hLB, hLR]
    · by_cases h2 : e = eT
      · subst h2; simp [eT, latticeFlipDelta_top, h1, hTB, hTR]
      · by_cases h3 : e = eB
        · subst h3; simp [eB, latticeFlipDelta_bottom, h1, h2, hBR]
        · by_cases h4 : e = eR
          · subst h4; simp [eR, latticeFlipDelta_right, h1, h2, h3]
          · simp [latticeFlipDelta_of_ne w k e (fun h ↦ h3 (Subtype.ext h))
              (fun h ↦ h2 (Subtype.ext h)) (fun h ↦ h1 (Subtype.ext h))
              (fun h ↦ h4 (Subtype.ext h)), h1, h2, h3, h4]
  rw [hdecomp, edgeNetFlow_sub, edgeNetFlow_add, edgeNetFlow_add]
  have hadjL : (snakeGraph w).Adj (snakeTileBL w k) (snakeTileTL w k) :=
    (snakeGraph w).mem_edgeSet.mp (snakeTileLeftEdge_def w k ▸ snakeTileLeftEdge_mem_edgeSet w k)
  have hadjT : (snakeGraph w).Adj (snakeTileTL w k) (snakeTileTR w k) :=
    (snakeGraph w).mem_edgeSet.mp (snakeTileTopEdge_def w k ▸ snakeTileTopEdge_mem_edgeSet w k)
  have hadjB : (snakeGraph w).Adj (snakeTileBL w k) (snakeTileBR w k) :=
    (snakeGraph w).mem_edgeSet.mp
      (snakeTileBottomEdge_def w k ▸ snakeTileBottomEdge_mem_edgeSet w k)
  have hadjR : (snakeGraph w).Adj (snakeTileBR w k) (snakeTileTR w k) :=
    (snakeGraph w).mem_edgeSet.mp (snakeTileRightEdge_def w k ▸ snakeTileRightEdge_mem_edgeSet w k)
  rw [show eL = ⟨s(snakeTileBL w k, snakeTileTL w k), hadjL⟩ from
      Subtype.ext (snakeTileLeftEdge_def w k),
    edgeNetFlow_single_ne_step w hadjL (by simp only [snakeTileBL_val, snakeTileTL_val]; omega) u,
    show eT = ⟨s(snakeTileTL w k, snakeTileTR w k), hadjT⟩ from
      Subtype.ext (snakeTileTopEdge_def w k),
    edgeNetFlow_single_ne_step w hadjT (by simp only [snakeTileTL_val, snakeTileTR_val]; omega) u,
    show eB = ⟨s(snakeTileBL w k, snakeTileBR w k), hadjB⟩ from
      Subtype.ext (snakeTileBottomEdge_def w k),
    edgeNetFlow_single_ne_step w hadjB (by simp only [snakeTileBL_val, snakeTileBR_val]; omega) u,
    show eR = ⟨s(snakeTileBR w k, snakeTileTR w k), hadjR⟩ from
      Subtype.ext (snakeTileRightEdge_def w k),
    edgeNetFlow_single_ne_step w hadjR (by simp only [snakeTileBR_val, snakeTileTR_val]; omega) u]
  ring

private lemma edge_minSum_parity_sign (w : List SnakeStep) (e : (snakeGraph w).edgeSet) :
    ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ (u : snakeVertices w), u ∈ (e : Sym2 (snakeVertices w)) →
        let v := otherEndpoint (snakeVertices w) e.1 u
        (if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then sgn
         else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -sgn
         else 0) = if Even ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2) then 1 else -1 := by
  have hev_succ : ∀ m : ℤ,
      (if Even (m + 1) then (1 : ℤ) else -1) = -(if Even m then (1 : ℤ) else -1) := fun m ↦ by
    by_cases hm : Even m
    · have hnot : ¬ Even (m + 1) := by
        rw [Int.not_even_iff_odd]; obtain ⟨r, hr⟩ := hm; exact ⟨r, by omega⟩
      simp [hm, hnot]
    · have hm1 : Even (m + 1) := by
        obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hm; exact ⟨r + 1, by omega⟩
      simp [hm, hm1]
  have hmk : ∀ {a b : snakeVertices w} (hx : s(a, b) ∈ (snakeGraph w).edgeSet)
      (hlt : (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 + 1 = (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2),
      ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ ∀ u ∈ s(a, b),
        let v := otherEndpoint (snakeVertices w) s(a, b) u
        (if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then sgn
         else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -sgn
         else 0) = if Even ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2) then 1 else -1 := by
    intro a b _ hlt
    refine ⟨if Even ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2) then 1 else -1, by split_ifs <;> simp, ?_⟩
    intro u hu; rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl
    · dsimp only; rw [otherEndpoint_mk_left, ite_eq_left_iff.mpr (by omega)]
    · have hne : a ≠ u := fun heq ↦ by rw [heq] at hlt; omega
      dsimp only; rw [otherEndpoint_mk_right a u hne, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), ← hlt, hev_succ]
  rcases e with ⟨x, hx⟩; revert hx; induction x using Sym2.ind with
  | _ a b =>
    intro hx
    have hadj : gridGraphZ2.Adj (a : ℤ × ℤ) (b : ℤ × ℤ) := by
      rw [← snakeGraph_adj, ← SimpleGraph.mem_edgeSet]; exact hx
    rw [gridGraphZ2_adj_iff] at hadj
    have hdiff : ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 + 1 = (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2) ∨
        ((b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 + 1 = (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2) := by
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> [right; left; right; left] <;> omega
    rcases hdiff with hlt | hlt
    · exact hmk hx hlt
    · have hx' : s(b, a) ∈ (snakeGraph w).edgeSet := by rwa [Sym2.eq_swap]
      simpa [Sym2.eq_swap] using hmk hx' hlt

/-- **Cycle-basis decomposition for lattice-path circulations**: any integer edge weight
`g : (snakeGraph w).edgeSet → ℤ` with net flow `0` at every vertex `u` is uniquely represented as
a linear combination `∑ k, c k * latticeFlipDelta w k e`. -/
theorem circulation_eq_sum_latticeFlipDelta (w : List SnakeStep)
    (g : (snakeGraph w).edgeSet → ℤ) (hflow : ∀ u, edgeNetFlow w g u = 0)
    (e : (snakeGraph w).edgeSet) :
    g e = ∑ k : Fin (w.length + 1),
      (latticeFlipDelta w k (tileBoundaryProbeEdge w k) * g (tileBoundaryProbeEdge w k)) *
        latticeFlipDelta w k e := by
  classical
  let sgn : (snakeGraph w).edgeSet → ℤ := fun x ↦ Classical.choose (edge_minSum_parity_sign w x)
  have hsgn_pm : ∀ x, sgn x = 1 ∨ sgn x = -1 := fun x ↦
    (Classical.choose_spec (edge_minSum_parity_sign w x)).1
  have hsgn_eq : ∀ (x : (snakeGraph w).edgeSet) (u : snakeVertices w),
      u ∈ (x : Sym2 (snakeVertices w)) →
      let v := otherEndpoint (snakeVertices w) x.1 u
      (if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then sgn x
       else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -sgn x
       else 0) = if Even ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2) then 1 else -1 := fun x u hu ↦
    (Classical.choose_spec (edge_minSum_parity_sign w x)).2 u hu
  have hsgn_sq : ∀ x, sgn x * sgn x = 1 := fun x ↦ by rcases hsgn_pm x with h | h <;> simp [h]
  have hsgn_edge : ∀ {a b : snakeVertices w} (hab : (snakeGraph w).Adj a b),
      (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 →
      sgn ⟨s(a, b), hab⟩ = if Even ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2) then 1 else -1 := by
    intro a b hab hlt
    have h := hsgn_eq ⟨s(a, b), hab⟩ a (Sym2.mem_mk_left a b)
    dsimp only at h
    rwa [otherEndpoint_mk_left, ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt hnot)] at h
  have hflip_parity : ∀ k (x : (snakeGraph w).edgeSet),
      sgn x * latticeFlipDelta w k x = bipartiteTwistDelta w false k x := by
    intro k x
    have hk_sum : (snakeTileOrigin w k).1 + (snakeTileOrigin w k).2 = k.val :=
      fst_add_snd_snakeTileOrigin w k
    have hev_succ : ∀ m : ℤ,
        (if Even (m + 1) then (1 : ℤ) else -1) = -(if Even m then (1 : ℤ) else -1) := fun m ↦ by
      by_cases hm : Even m
      · have hnot : ¬ Even (m + 1) := by
          rw [Int.not_even_iff_odd]; obtain ⟨r, hr⟩ := hm; exact ⟨r, by omega⟩
        simp [hm, hnot]
      · have hm1 : Even (m + 1) := by
          obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hm; exact ⟨r + 1, by omega⟩
        simp [hm, hm1]
    have hpar_iff : (if Even (k.val : ℤ) then (1 : ℤ) else -1) =
        if xor false (decide (Odd k.val)) then -1 else 1 := by
      by_cases hodd : Odd k.val
      · have hnot : ¬ Even (k.val : ℤ) := Int.not_even_iff_odd.mpr (by
          obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩)
        simp [hodd, hnot]
      · have hev : Even (k.val : ℤ) := by
          obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd; exact ⟨r, by omega⟩
        simp [hodd, hev]
    have hsgn_at : ∀ {a b : snakeVertices w} {e₀ : Sym2 (snakeVertices w)}
        (hmem : e₀ ∈ (snakeGraph w).edgeSet) (hdef : e₀ = s(a, b))
        (hlt : (a : ℤ × ℤ).1 + (a : ℤ × ℤ).2 < (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2),
        sgn ⟨e₀, hmem⟩ = if Even ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2) then 1 else -1 := by
      intro a b e₀ hmem hdef hlt
      have hadj : (snakeGraph w).Adj a b := by rw [← SimpleGraph.mem_edgeSet, ← hdef]; exact hmem
      rw [show (⟨e₀, hmem⟩ : (snakeGraph w).edgeSet) = ⟨s(a, b), hadj⟩ from Subtype.ext hdef]
      exact hsgn_edge hadj hlt
    by_cases hxL : (x : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k
    · have hx : x = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ := Subtype.ext hxL
      have hs := hsgn_at (snakeTileLeftEdge_mem_edgeSet w k) (snakeTileLeftEdge_def w k)
        (by simp only [snakeTileBL_val, snakeTileTL_val]; omega)
      rw [snakeTileBL_val, hk_sum] at hs
      rw [hx, hs, latticeFlipDelta_left, bipartiteTwistDelta_left, mul_one, hpar_iff]
    · by_cases hxT : (x : Sym2 (snakeVertices w)) = snakeTileTopEdge w k
      · have hx : x = ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ := Subtype.ext hxT
        have hs := hsgn_at (snakeTileTopEdge_mem_edgeSet w k) (snakeTileTopEdge_def w k)
          (by simp only [snakeTileTL_val, snakeTileTR_val]; omega)
        rw [snakeTileTL_val, show (snakeTileOrigin w k).1 + ((snakeTileOrigin w k).2 + 1) =
          (k.val : ℤ) + 1 from by omega, hev_succ] at hs
        rw [hx, hs, latticeFlipDelta_top, bipartiteTwistDelta_top, mul_one, hpar_iff]
        by_cases hodd : (false ^^ decide (Odd k.val)) = true <;> simp [hodd]
      · by_cases hxB : (x : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k
        · have hx : x = ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ :=
            Subtype.ext hxB
          have hs := hsgn_at (snakeTileBottomEdge_mem_edgeSet w k) (snakeTileBottomEdge_def w k)
            (by simp only [snakeTileBL_val, snakeTileBR_val]; omega)
          rw [snakeTileBL_val, hk_sum] at hs
          rw [hx, hs, latticeFlipDelta_bottom, bipartiteTwistDelta_bottom, mul_neg_one, hpar_iff]
          by_cases hodd : (false ^^ decide (Odd k.val)) = true <;> simp [hodd]
        · by_cases hxR : (x : Sym2 (snakeVertices w)) = snakeTileRightEdge w k
          · have hx : x = ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ :=
              Subtype.ext hxR
            have hs := hsgn_at (snakeTileRightEdge_mem_edgeSet w k) (snakeTileRightEdge_def w k)
              (by simp only [snakeTileBR_val, snakeTileTR_val]; omega)
            rw [snakeTileBR_val, show ((snakeTileOrigin w k).1 + 1) + (snakeTileOrigin w k).2 =
              (k.val : ℤ) + 1 from by omega, hev_succ] at hs
            rw [hx, hs, latticeFlipDelta_right, bipartiteTwistDelta_right, mul_neg_one, hpar_iff]
            by_cases hodd : (false ^^ decide (Odd k.val)) = true <;> simp [hodd]
          · rw [latticeFlipDelta_of_ne w k x hxB hxT hxL hxR,
              bipartiteTwistDelta_of_ne w false k x hxB hxT hxL hxR, mul_zero]
  have hsum_sgn : ∀ u : snakeVertices w,
      (∑ inc : (snakeGraph w).incidenceSet u,
        sgn ⟨inc.1, (snakeGraph w).incidenceSet_subset u inc.2⟩ *
          g ⟨inc.1, (snakeGraph w).incidenceSet_subset u inc.2⟩) = 0 := by
    intro u; let pu : ℤ := if Even ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2) then 1 else -1
    have hflow0 := hflow u
    rw [edgeNetFlow, ← sum_incidenceSet_eq w u (fun e he ↦
      let v := otherEndpoint (snakeVertices w) e u
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then g ⟨e, he⟩
      else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -g ⟨e, he⟩
      else 0)] at hflow0
    have hmul := congrArg (pu * ·) hflow0; rw [mul_zero, Finset.mul_sum] at hmul; rw [← hmul]
    refine Finset.sum_congr rfl fun inc _ ↦ ?_; dsimp only
    let eInc : (snakeGraph w).edgeSet := ⟨inc.1, (snakeGraph w).incidenceSet_subset u inc.2⟩
    let v : snakeVertices w := otherEndpoint (snakeVertices w) inc.1 u
    have hs := hsgn_eq eInc u inc.2.2
    change (if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then sgn eInc
      else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -sgn eInc
      else 0) = pu at hs
    change sgn eInc * g eInc = pu *
      if (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 then g eInc
      else if (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 then -g eInc else 0
    by_cases h1 : (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 < (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2
    · rw [ite_eq_left h1] at hs ⊢; rw [← hs]
    · by_cases h2 : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 < (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2
      · rw [ite_eq_right h1, ite_eq_left h2] at hs ⊢; rw [← hs]; ring
      · rw [ite_eq_right h1, ite_eq_right h2] at hs; exfalso
        dsimp [pu] at hs; split_ifs at hs; simp at hs
  let M : ℕ := Finset.univ.sup fun x : (snakeGraph w).edgeSet ↦ Int.natAbs (g x)
  have hnonneg : ∀ x : (snakeGraph w).edgeSet, 0 ≤ (M : ℤ) + sgn x * g x := fun x ↦ by
    have hle : Int.natAbs (g x) ≤ M :=
      Finset.le_sup (f := fun x : (snakeGraph w).edgeSet ↦ Int.natAbs (g x)) (Finset.mem_univ x)
    have hsg : -(Int.natAbs (g x) : ℤ) ≤ sgn x * g x := by
      rcases hsgn_pm x with h | h
      · rw [h]; omega
      · rw [h]; omega
    omega
  let d₀ : snakeVertices w → ℕ := fun u ↦ ∑ _ : (snakeGraph w).incidenceSet u, M
  let D₀ : (snakeGraph w).MixedDimerCover d₀ :=
    { mult := fun _ ↦ M, sum_incidence := fun _ ↦ rfl }
  let D : (snakeGraph w).MixedDimerCover d₀ :=
    { mult := fun x ↦ ((M : ℤ) + sgn x * g x).toNat,
      sum_incidence := fun u ↦ by
        zify; rw [Nat.cast_sum]
        rw [Finset.sum_congr rfl fun inc _ ↦ Int.toNat_of_nonneg (hnonneg
          ⟨inc.1, (snakeGraph w).incidenceSet_subset u inc.2⟩),
          Finset.sum_add_distrib, hsum_sgn u, add_zero] }
  have hmult := mult_eq_add_sum_snakeTwistCoord w d₀ false D₀ D e
  have hdiff : ∀ x : (snakeGraph w).edgeSet, (D.mult x : ℤ) - (D₀.mult x : ℤ) = sgn x * g x :=
    fun x ↦ by
      change (((M : ℤ) + sgn x * g x).toNat : ℤ) - (M : ℤ) = sgn x * g x
      rw [Int.toNat_of_nonneg (hnonneg x)]; ring
  have hmult' : sgn e * g e = ∑ k : Fin (w.length + 1),
      snakeTwistCoord w d₀ false D₀ D k * bipartiteTwistDelta w false k e := by
    have hde := hdiff e; linarith
  have hcoord : ∀ k : Fin (w.length + 1),
      snakeTwistCoord w d₀ false D₀ D k =
        latticeFlipDelta w k (tileBoundaryProbeEdge w k) * g (tileBoundaryProbeEdge w k) := by
    intro k; rw [snakeTwistCoord_def, hdiff, ← hflip_parity]
    calc _ = (sgn (tileBoundaryProbeEdge w k) * sgn (tileBoundaryProbeEdge w k)) *
          (latticeFlipDelta w k (tileBoundaryProbeEdge w k) * g (tileBoundaryProbeEdge w k)) := by
            ring
      _ = _ := by rw [hsgn_sq (tileBoundaryProbeEdge w k), one_mul]
  have hmul_sgn := congrArg (sgn e * ·) hmult'
  rw [show sgn e * (sgn e * g e) = g e from by rw [← mul_assoc, hsgn_sq e, one_mul],
    Finset.mul_sum] at hmul_sgn
  rw [hmul_sgn]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hcoord k]
  calc sgn e * (_ * bipartiteTwistDelta w false k e)
      = (latticeFlipDelta w k (tileBoundaryProbeEdge w k) * g (tileBoundaryProbeEdge w k)) *
        (sgn e * bipartiteTwistDelta w false k e) := by ring
    _ = _ := by rw [← hflip_parity k e, ← mul_assoc (sgn e), hsgn_sq e, one_mul]

/-- Signed integer tile-flip coordinate of `P` relative to `P₀` at tile $T_k$. -/
@[expose] noncomputable def mixedLatticeFlipCoord (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P : MixedLatticePath w hw) (k : Fin (w.length + 1)) : ℤ :=
  latticeFlipDelta w k (tileBoundaryProbeEdge w k) *
    ((P.mult (tileBoundaryProbeEdge w k) : ℤ) - (P₀.mult (tileBoundaryProbeEdge w k) : ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.mixedLatticeFlipCoord`. -/
theorem mixedLatticeFlipCoord_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P : MixedLatticePath w hw) (k : Fin (w.length + 1)) :
    mixedLatticeFlipCoord w hw P₀ P k =
      latticeFlipDelta w k (tileBoundaryProbeEdge w k) *
        ((P.mult (tileBoundaryProbeEdge w k) : ℤ) - (P₀.mult (tileBoundaryProbeEdge w k) : ℤ)) :=
  rfl

theorem mixedLatticePath_mult_eq_add_sum (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₀ P : MixedLatticePath w hw) (e : (snakeGraph w).edgeSet) :
    (P.mult e : ℤ) = (P₀.mult e : ℤ) +
      ∑ k : Fin (w.length + 1), mixedLatticeFlipCoord w hw P₀ P k * latticeFlipDelta w k e := by
  have hf0 := (isMixedLatticePath_iff_flow w hw P₀.mult).mp P₀.isMixed
  have hf := (isMixedLatticePath_iff_flow w hw P.mult).mp P.isMixed
  have hflow : ∀ u, edgeNetFlow w (fun x ↦ (P.mult x : ℤ) - (P₀.mult x : ℤ)) u = 0 := fun u ↦ by
    rw [edgeNetFlow_sub, ← neOutDeg_sub_neInDeg_eq_edgeNetFlow,
      ← neOutDeg_sub_neInDeg_eq_edgeNetFlow, hf u, hf0 u, sub_self]
  have hcirc := circulation_eq_sum_latticeFlipDelta w
    (fun x ↦ (P.mult x : ℤ) - (P₀.mult x : ℤ)) hflow e
  change (P.mult e : ℤ) - (P₀.mult e : ℤ) = ∑ k : Fin (w.length + 1),
    mixedLatticeFlipCoord w hw P₀ P k * latticeFlipDelta w k e at hcirc; omega

/-- A single positive $RU \mapsto UR$ tile flip on tile $T_k$ transforming `P₁` into `P₂`. -/
@[expose] def mixedLatticePathFlipAt (w : List SnakeStep) (hw : 1 ≤ w.length)
    (k : Fin (w.length + 1)) (P₁ P₂ : MixedLatticePath w hw) : Prop :=
  1 ≤ P₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ ∧
  1 ≤ P₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ ∧
  ∀ e : (snakeGraph w).edgeSet, (P₂.mult e : ℤ) = (P₁.mult e : ℤ) + latticeFlipDelta w k e

/-- Definitional unfolding of `Combinatorics.Grid.mixedLatticePathFlipAt`. -/
theorem mixedLatticePathFlipAt_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (k : Fin (w.length + 1)) (P₁ P₂ : MixedLatticePath w hw) :
    mixedLatticePathFlipAt w hw k P₁ P₂ ↔
      1 ≤ P₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ ∧
      1 ≤ P₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ ∧
      ∀ e : (snakeGraph w).edgeSet, (P₂.mult e : ℤ) = (P₁.mult e : ℤ) + latticeFlipDelta w k e :=
  Iff.rfl

/-- Elementary $RU \mapsto UR$ tile-flip step between mixed lattice paths on `snakeGraph w`. -/
@[expose] def mixedLatticePathFlipStep (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₁ P₂ : MixedLatticePath w hw) : Prop :=
  ∃ k : Fin (w.length + 1), mixedLatticePathFlipAt w hw k P₁ P₂

/-- Definitional unfolding of `Combinatorics.Grid.mixedLatticePathFlipStep`. -/
theorem mixedLatticePathFlipStep_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₁ P₂ : MixedLatticePath w hw) :
    mixedLatticePathFlipStep w hw P₁ P₂ ↔ ∃ k : Fin (w.length + 1),
      mixedLatticePathFlipAt w hw k P₁ P₂ := Iff.rfl

/-- Reflexive-transitive closure of $RU \mapsto UR$ tile flips on `MixedLatticePath w hw`. -/
@[expose] def mixedLatticePathLE (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₁ P₂ : MixedLatticePath w hw) : Prop :=
  Relation.ReflTransGen (mixedLatticePathFlipStep w hw) P₁ P₂

/-- Definitional unfolding of `Combinatorics.Grid.mixedLatticePathLE`. -/
theorem mixedLatticePathLE_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₁ P₂ : MixedLatticePath w hw) :
    mixedLatticePathLE w hw P₁ P₂ = Relation.ReflTransGen (mixedLatticePathFlipStep w hw) P₁ P₂ :=
  rfl

private lemma mixedLatticeFlipCoord_of_step {w : List SnakeStep} {hw : 1 ≤ w.length}
    (P₀ : MixedLatticePath w hw) {k₀ : Fin (w.length + 1)}
    {P₁ P₂ : MixedLatticePath w hw} (hstep : mixedLatticePathFlipAt w hw k₀ P₁ P₂)
    (k : Fin (w.length + 1)) :
    mixedLatticeFlipCoord w hw P₀ P₂ k =
      mixedLatticeFlipCoord w hw P₀ P₁ k + if k = k₀ then 1 else 0 := by
  rw [mixedLatticeFlipCoord_def, mixedLatticeFlipCoord_def, hstep.2.2]
  have hcalc : latticeFlipDelta w k (tileBoundaryProbeEdge w k) *
      ((P₁.mult (tileBoundaryProbeEdge w k) : ℤ) +
        latticeFlipDelta w k₀ (tileBoundaryProbeEdge w k) -
        (P₀.mult (tileBoundaryProbeEdge w k) : ℤ)) =
      latticeFlipDelta w k (tileBoundaryProbeEdge w k) *
        ((P₁.mult (tileBoundaryProbeEdge w k) : ℤ) - (P₀.mult (tileBoundaryProbeEdge w k) : ℤ)) +
      latticeFlipDelta w k (tileBoundaryProbeEdge w k) *
        latticeFlipDelta w k₀ (tileBoundaryProbeEdge w k) := by ring
  rw [hcalc]; congr 1
  by_cases hk : k = k₀
  · subst hk; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    latticeFlipDelta_tileBoundaryProbeEdge_sq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      latticeFlipDelta_tileBoundaryProbeEdge_of_ne w (Ne.symm hk), mul_zero]

private lemma mixedLatticeFlipCoord_le_of_le {w : List SnakeStep} {hw : 1 ≤ w.length}
    (P₀ : MixedLatticePath w hw) {P₁ P₂ : MixedLatticePath w hw}
    (hle : mixedLatticePathLE w hw P₁ P₂) (k : Fin (w.length + 1)) :
    mixedLatticeFlipCoord w hw P₀ P₁ k ≤ mixedLatticeFlipCoord w hw P₀ P₂ k := by
  induction hle with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    obtain ⟨k₀, hk₀⟩ := hbc; rw [mixedLatticeFlipCoord_of_step P₀ hk₀ k]; split_ifs <;> omega

instance MixedLatticePath.instPartialOrder (w : List SnakeStep) (hw : 1 ≤ w.length) :
    PartialOrder (MixedLatticePath w hw) where
  le := mixedLatticePathLE w hw
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm P₁ P₂ h₁₂ h₂₁ := by
    refine MixedLatticePath.ext_mult fun e ↦ ?_
    have hc : ∀ k, mixedLatticeFlipCoord w hw (canonicalMixedLatticePath w hw) P₁ k =
        mixedLatticeFlipCoord w hw (canonicalMixedLatticePath w hw) P₂ k := fun k ↦
      le_antisymm (mixedLatticeFlipCoord_le_of_le (canonicalMixedLatticePath w hw) h₁₂ k)
        (mixedLatticeFlipCoord_le_of_le (canonicalMixedLatticePath w hw) h₂₁ k)
    have h1 := mixedLatticePath_mult_eq_add_sum w hw (canonicalMixedLatticePath w hw) P₁ e
    have h2 := mixedLatticePath_mult_eq_add_sum w hw (canonicalMixedLatticePath w hw) P₂ e
    have hsum : (∑ k : Fin (w.length + 1),
        mixedLatticeFlipCoord w hw (canonicalMixedLatticePath w hw) P₁ k *
          latticeFlipDelta w k e) =
        ∑ k : Fin (w.length + 1),
          mixedLatticeFlipCoord w hw (canonicalMixedLatticePath w hw) P₂ k *
            latticeFlipDelta w k e := Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
    omega

theorem MixedLatticePath.le_iff (w : List SnakeStep) (hw : 1 ≤ w.length)
    (P₁ P₂ : MixedLatticePath w hw) : P₁ ≤ P₂ ↔ mixedLatticePathLE w hw P₁ P₂ := Iff.rfl

end TileFlipOrder

end Combinatorics.Grid
