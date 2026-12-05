module

public import PaperLib.Combinatorics.Grid.SnakeGraph.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.FinCases

/-!
# Diagonal Orientations, Shear Signs, and Matching Weights of Snake Graphs

Level-by-level characterization of perfect matchings of a snake graph $\mathcal{G}(dirs)$:
every perfect matching induces a canonical orientation (`up` or `down`) on each tile diagonal,
governed by the parity of vertices matched downward vs. upward across coordinate-sum levels.
This module defines the induced diagonal orientation, consecutive-tile transition constraints,
$\mathcal{L}_T$-oriented tile predicates with respect to shear coordinates `ShearSign`, and
weighted monomial products $x(P)$ and $y_{\mathcal{L}_T}(P)$ over a commutative monoid.

## Main declarations

- `PaperLib.Combinatorics.SnakeGraph.DiagOrientation`: diagonal orientation (`up` / `down`) and
  involution `DiagOrientation.flip`.
- `PaperLib.Combinatorics.SnakeGraph.ShearSign`: shear coordinate sign `pos` (`+1`) / `neg`
  (`-1`).
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.partner`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.tile_diag_partition`: level-by-level
  matching decomposition across coordinate-sum levels.
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_zero_eq_up_iff`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_last_eq_up_iff_of_odd`:
  canonical tile diagonal orientations and boundary equivalences with
  `usesA`/`usesB`/`usesW`/`usesZ`.
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_succ_of_north_down`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_succ_of_east_up`:
  forced consecutive diagonal orientation transitions.
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.isLTOriented`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeWeightProd`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.laminationProd`:
  $\mathcal{L}_T$-orientation predicate, edge-weight monomials $x(P)$, and coefficient monomials
  $y_{\mathcal{L}_T}(P)$.
-/

public section

open Finset
open Combinatorics.Grid

namespace PaperLib.Combinatorics.SnakeGraph

/-! ### 1. Diagonal Orientations and Shear Signs -/

/-- Orientation of a tile's northwest--southeast diagonal along the unique alternating
SW-to-NE path of a perfect matching: `up` from SE to NW, `down` from NW to SE. -/
inductive DiagOrientation : Type
  | up
  | down
  deriving DecidableEq, Repr

namespace DiagOrientation

instance : Fintype DiagOrientation :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ cond b .up .down
      invFun := fun o ↦ match o with | .up => true | .down => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }

/-- Reversing the diagonal orientation (`up ↔ down`). -/
def flip : DiagOrientation → DiagOrientation
  | .up => .down
  | .down => .up

@[simp, grind =] theorem flip_up : flip .up = .down := by rfl

@[simp, grind =] theorem flip_down : flip .down = .up := by rfl

@[simp, grind =]
theorem flip_flip (o : DiagOrientation) : o.flip.flip = o := by
  cases o <;> rfl

theorem flip_involutive : Function.Involutive flip := flip_flip

end DiagOrientation

/-- Shear-coordinate sign $b_T(\mathcal{L}_T, \tau) \in \{+1, -1\}$ associated to a tile
diagonal with respect to a principal lamination. -/
inductive ShearSign : Type
  | pos
  | neg
  deriving DecidableEq, Repr

namespace ShearSign

instance : Fintype ShearSign :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ cond b .pos .neg
      invFun := fun s ↦ match s with | .pos => true | .neg => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Integer value `+1` or `-1` of a shear sign. -/
def toInt : ShearSign → ℤ
  | .pos => 1
  | .neg => -1

@[simp, grind =] theorem toInt_pos : toInt .pos = 1 := by rfl

@[simp, grind =] theorem toInt_neg : toInt .neg = -1 := by rfl

/-- Negating a shear sign (`pos ↔ neg`). -/
def flip : ShearSign → ShearSign
  | .pos => .neg
  | .neg => .pos

@[simp, grind =] theorem flip_pos : flip .pos = .neg := by rfl

@[simp, grind =] theorem flip_neg : flip .neg = .pos := by rfl

@[simp, grind =]
theorem flip_flip (s : ShearSign) : s.flip.flip = s := by
  cases s <;> rfl

end ShearSign

/-! ### 2. Level-by-Level Partner Decomposition -/

namespace SnakePerfectMatching

/-- The partner vertex in `ℤ × ℤ` assigned to `v ∈ snakeVertices dirs` by `P`. -/
def partner {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) (v : ℤ × ℤ)
    (hv : v ∈ snakeVertices dirs) : ℤ × ℤ :=
  (P.toPerfectMatching.val ⟨v, hv⟩).1

/-- Definitional unfolding of `partner`. -/
theorem partner_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) (v : ℤ × ℤ)
    (hv : v ∈ snakeVertices dirs) :
    P.partner v hv = (P.toPerfectMatching.val ⟨v, hv⟩).1 := by rfl

theorem partner_mem_snakeVertices {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    P.partner v hv ∈ snakeVertices dirs :=
  (P.toPerfectMatching.val ⟨v, hv⟩).2

@[simp, grind =]
theorem partner_partner {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    P.partner (P.partner v hv) (P.partner_mem_snakeVertices hv) = v :=
  congrArg Subtype.val (P.toPerfectMatching.apply_apply ⟨v, hv⟩)

theorem partner_ne {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    P.partner v hv ≠ v :=
  fun h ↦ P.toPerfectMatching.apply_ne ⟨v, hv⟩ (Subtype.ext h)

theorem partner_eq_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {u v : ℤ × ℤ} (hu : u ∈ snakeVertices dirs) (hv : v ∈ snakeVertices dirs) :
    P.partner u hu = v ↔ P.partner v hv = u :=
  ⟨fun h ↦ by subst h; exact P.partner_partner hu,
   fun h ↦ by subst h; exact P.partner_partner hv⟩

theorem partner_inj {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {u v : ℤ × ℤ} (hu : u ∈ snakeVertices dirs) (hv : v ∈ snakeVertices dirs)
    (h : P.partner u hu = P.partner v hv) : u = v := by
  have h1 := congrArg (fun x ↦ P.toPerfectMatching.val x)
    (show P.toPerfectMatching.val ⟨u, hu⟩ = P.toPerfectMatching.val ⟨v, hv⟩ from Subtype.ext h)
  simpa [partner] using congrArg Subtype.val h1

theorem partner_mem_edgeSet {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    s(v, P.partner v hv) ∈ P.edgeSet :=
  mem_edgeSet_iff.mpr ⟨hv, rfl⟩

theorem partner_eq_of_mem_edgeSet {dirs : List SnakeDir} {P : SnakePerfectMatching dirs}
    {u v : ℤ × ℤ} (hu : u ∈ snakeVertices dirs) (h : s(u, v) ∈ P.edgeSet) :
    P.partner u hu = v := by
  rcases mem_edgeSet_iff.mp h with ⟨_, hval⟩
  exact hval

theorem partner_adj {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    gridGraphZ2.Adj v (P.partner v hv) :=
  (snakeEdges_adj (P.mem_edges ⟨v, hv⟩)).2.2

/-- Any matched pair `(v, P.partner v hv)` shifts the coordinate sum `x + y` by `±1`. -/
theorem partner_coord_sum {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    (P.partner v hv).1 + (P.partner v hv).2 = v.1 + v.2 - 1 ∨
      (P.partner v hv).1 + (P.partner v hv).2 = v.1 + v.2 + 1 := by
  have hadj := P.partner_adj hv
  rw [gridGraphZ2_adj_iff] at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> [left; right; left; right] <;> omega

private lemma partner_zero_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs)
    (hsum : (P.partner v hv).1 + (P.partner v hv).2 = 0) :
    P.partner v hv = (0, 0) := by
  have hmem : P.partner v hv ∈ levelVertices dirs 0 :=
    mem_levelVertices.mpr ⟨P.partner_mem_snakeVertices hv, hsum⟩
  rw [levelVertices_zero, Finset.mem_singleton] at hmem
  exact hmem

private lemma partner_level_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) {k : ℕ} (hk : k ≤ dirs.length)
    (hsum : (P.partner v hv).1 + (P.partner v hv).2 = (k : ℤ) + 1) :
    P.partner v hv = tileNW dirs k ∨ P.partner v hv = tileSE dirs k := by
  have hmem : P.partner v hv ∈ levelVertices dirs ((k : ℤ) + 1) :=
    mem_levelVertices.mpr ⟨P.partner_mem_snakeVertices hv, hsum⟩
  rw [levelVertices_eq_pair hk, Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem

private lemma tile_diag_step_aux {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} {u d w w' : ℤ × ℤ}
    (hu : u ∈ snakeVertices dirs) (hd : d ∈ snakeVertices dirs)
    (hw : w ∈ snakeVertices dirs) (hw' : w' ∈ snakeVertices dirs)
    (hlevel : ∀ z ∈ snakeVertices dirs, z.1 + z.2 = (k : ℤ) + 1 → z = u ∨ z = d)
    (hsu : u.1 + u.2 = (k : ℤ) + 1)
    (hww' : w ≠ w') (hsww' : w'.1 + w'.2 = (k : ℤ) + 2)
    (hpu : P.partner u hu = w) (hpd_sum : (P.partner d hd).1 + (P.partner d hd).2 = (k : ℤ)) :
    (P.partner w hw).1 + (P.partner w hw).2 = (k + 1 : ℤ) ∧
      (P.partner w' hw').1 + (P.partner w' hw').2 = (k + 1 : ℤ) + 2 := by
  have hpw : P.partner w hw = u := (P.partner_eq_iff hw hu).mpr hpu
  refine ⟨by rw [hpw]; omega, ?_⟩
  rcases P.partner_coord_sum hw' with hdown | hup
  · exfalso
    rcases hlevel (P.partner w' hw') (P.partner_mem_snakeVertices hw') (by omega) with hEq | hEq
    · exact hww' (P.partner_inj hw hw' (hpw.trans hEq.symm))
    · have hpd : P.partner d hd = w' := (P.partner_eq_iff hd hw').mpr hEq
      rw [hpd] at hpd_sum; omega
  · omega

/-- **Level-by-level diagonal partition theorem**: on every tile `k ≤ dirs.length`, one of the
two diagonal corners `{tileNW dirs k, tileSE dirs k}` is matched by `P` downward to coordinate sum
`k` and the other upward to coordinate sum `k + 2`. -/
theorem tile_diag_partition {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    ∀ {k : ℕ} (hk : k ≤ dirs.length),
      ((P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).1 +
          (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).2 = (k : ℤ) ∧
        (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).1 +
          (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).2 = (k : ℤ) + 2) ∨
      ((P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).1 +
          (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).2 = (k : ℤ) ∧
        (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).1 +
          (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).2 = (k : ℤ) + 2)
  | 0, hk => by
    have hsSE := (tileCorners_sums hk).2.1
    have hsNW := (tileCorners_sums hk).2.2.1
    rcases P.usesA_or_usesB with hA | hB
    · left
      rw [usesA_iff, initAEdge_def, tileSW_def, tileCoord_zero] at hA
      have hpSE : P.partner (tileSE dirs 0) (tileSE_mem_snakeVertices hk) = (0, 0) :=
        (P.partner_eq_iff (tileSE_mem_snakeVertices hk) (zero_mem_snakeVertices dirs)).mpr
          (P.partner_eq_of_mem_edgeSet (zero_mem_snakeVertices dirs) hA)
      refine ⟨by rw [hpSE]; simp, ?_⟩
      rcases P.partner_coord_sum (tileNW_mem_snakeVertices hk) with hdown | hup
      · exfalso
        have hzero := P.partner_zero_mem (tileNW_mem_snakeVertices hk) (by omega)
        exact tileSE_ne_tileNW dirs 0
          (P.partner_inj (tileSE_mem_snakeVertices hk) (tileNW_mem_snakeVertices hk)
            (hpSE.trans hzero.symm))
      · omega
    · right
      rw [usesB_iff, initBEdge_def, tileSW_def, tileCoord_zero] at hB
      have hpNW : P.partner (tileNW dirs 0) (tileNW_mem_snakeVertices hk) = (0, 0) :=
        (P.partner_eq_iff (tileNW_mem_snakeVertices hk) (zero_mem_snakeVertices dirs)).mpr
          (P.partner_eq_of_mem_edgeSet (zero_mem_snakeVertices dirs) hB)
      refine ⟨by rw [hpNW]; simp, ?_⟩
      rcases P.partner_coord_sum (tileSE_mem_snakeVertices hk) with hdown | hup
      · exfalso
        have hzero := P.partner_zero_mem (tileSE_mem_snakeVertices hk) (by omega)
        exact tileSE_ne_tileNW dirs 0
          (P.partner_inj (tileSE_mem_snakeVertices hk) (tileNW_mem_snakeVertices hk)
            (hzero.trans hpNW.symm))
      · omega
  | k + 1, hk => by
    have hk' : k ≤ dirs.length := Nat.le_of_lt hk
    have hsum_k := tileCorners_sums hk'
    have hsum_k1 := tileCorners_sums hk
    have hpair : ∀ z ∈ snakeVertices dirs, z.1 + z.2 = (k : ℤ) + 1 →
        z = tileNW dirs k ∨ z = tileSE dirs k := by
      intro z hz hzs
      have hz' : z ∈ levelVertices dirs ((k : ℤ) + 1) := mem_levelVertices.mpr ⟨hz, hzs⟩
      rw [levelVertices_eq_pair hk', Finset.mem_insert, Finset.mem_singleton] at hz'
      exact hz'
    rcases P.tile_diag_partition hk' with ⟨hSE_down, hNW_up⟩ | ⟨hNW_down, hSE_up⟩
    · rcases P.partner_level_mem (tileNW_mem_snakeVertices hk') hk (by push_cast; omega) with
        hNW | hSE
      · right
        have hstep := P.tile_diag_step_aux
          (tileNW_mem_snakeVertices hk') (tileSE_mem_snakeVertices hk')
          (tileNW_mem_snakeVertices hk) (tileSE_mem_snakeVertices hk)
          hpair hsum_k.2.2.1 (tileSE_ne_tileNW dirs (k + 1)).symm (by omega) hNW hSE_down
        push_cast at hstep ⊢; exact hstep
      · left
        have hstep := P.tile_diag_step_aux
          (tileNW_mem_snakeVertices hk') (tileSE_mem_snakeVertices hk')
          (tileSE_mem_snakeVertices hk) (tileNW_mem_snakeVertices hk)
          hpair hsum_k.2.2.1 (tileSE_ne_tileNW dirs (k + 1)) (by omega) hSE hSE_down
        push_cast at hstep ⊢; exact hstep
    · rcases P.partner_level_mem (tileSE_mem_snakeVertices hk') hk (by push_cast; omega) with
        hNW | hSE
      · right
        have hstep := P.tile_diag_step_aux
          (tileSE_mem_snakeVertices hk') (tileNW_mem_snakeVertices hk')
          (tileNW_mem_snakeVertices hk) (tileSE_mem_snakeVertices hk)
          (fun z hz hzs ↦ (hpair z hz hzs).symm) hsum_k.2.1 (tileSE_ne_tileNW dirs (k + 1)).symm
          (by omega) hNW hNW_down
        push_cast at hstep ⊢; exact hstep
      · left
        have hstep := P.tile_diag_step_aux
          (tileSE_mem_snakeVertices hk') (tileNW_mem_snakeVertices hk')
          (tileSE_mem_snakeVertices hk) (tileNW_mem_snakeVertices hk)
          (fun z hz hzs ↦ (hpair z hz hzs).symm) hsum_k.2.1 (tileSE_ne_tileNW dirs (k + 1))
          (by omega) hSE hNW_down
        push_cast at hstep ⊢; exact hstep

/-! ### 3. Induced Tile Diagonal Orientations and Transitions -/

/-- Canonical orientation of tile `k`'s diagonal induced by a perfect matching `P`:
`.up` (SE to NW) when `tileSE dirs k` is matched downward, `.down` (NW to SE) otherwise. -/
noncomputable def diagOrientation {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (k : ℕ) : DiagOrientation :=
  if hk : k ≤ dirs.length then
    if (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).1 +
        (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).2 = (k : ℤ) then
      .up
    else
      .down
  else
    .up

theorem diagOrientation_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) (k : ℕ) :
    P.diagOrientation k =
      if hk : k ≤ dirs.length then
        if (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).1 +
            (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).2 = (k : ℤ) then
          .up
        else
          .down
      else
        .up := by rfl

theorem diagOrientation_eq_up_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k ≤ dirs.length) :
    P.diagOrientation k = .up ↔
      (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).1 +
        (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).2 = (k : ℤ) := by
  rw [diagOrientation_def]
  split_ifs <;> simp_all

theorem diagOrientation_eq_down_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k ≤ dirs.length) :
    P.diagOrientation k = .down ↔
      (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).1 +
        (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).2 = (k : ℤ) := by
  rcases P.tile_diag_partition hk with ⟨hSE, hNW⟩ | ⟨hNW, hSE⟩
  · have hup : P.diagOrientation k = .up := (P.diagOrientation_eq_up_iff hk).mpr hSE
    constructor
    · intro hd; rw [hup] at hd; cases hd
    · intro hNW'; omega
  · have hdown : P.diagOrientation k = .down := by
      rw [diagOrientation_def]
      split_ifs
      · exfalso; omega
      · rfl
    exact ⟨fun _ ↦ hNW, fun _ ↦ hdown⟩

theorem diagOrientation_eq_up_iff_nw_up {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k ≤ dirs.length) :
    P.diagOrientation k = .up ↔
      (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).1 +
        (P.partner (tileNW dirs k) (tileNW_mem_snakeVertices hk)).2 = (k : ℤ) + 2 := by
  rcases P.tile_diag_partition hk with ⟨hSE, hNW⟩ | ⟨hNW, _⟩
  · exact ⟨fun _ ↦ hNW, fun _ ↦ (P.diagOrientation_eq_up_iff hk).mpr hSE⟩
  · constructor
    · intro hu
      have hd : P.diagOrientation k = .down := (P.diagOrientation_eq_down_iff hk).mpr hNW
      rw [hu] at hd; cases hd
    · intro h; omega

theorem diagOrientation_eq_down_iff_se_up {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k ≤ dirs.length) :
    P.diagOrientation k = .down ↔
      (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).1 +
        (P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)).2 = (k : ℤ) + 2 := by
  rcases P.tile_diag_partition hk with ⟨hSE, _⟩ | ⟨hNW, hSE⟩
  · constructor
    · intro hd
      have hu : P.diagOrientation k = .up := (P.diagOrientation_eq_up_iff hk).mpr hSE
      rw [hd] at hu; cases hu
    · intro h; omega
  · exact ⟨fun _ ↦ hSE, fun _ ↦ (P.diagOrientation_eq_down_iff hk).mpr hNW⟩

theorem diagOrientation_zero_eq_up_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.diagOrientation 0 = .up ↔ P.usesA := by
  rw [diagOrientation_eq_up_iff P (Nat.zero_le _), usesA_iff, initAEdge_def, tileSW_def,
    tileCoord_zero]
  constructor
  · intro h
    have h0 := P.partner_zero_mem (tileSE_mem_snakeVertices (Nat.zero_le _)) (by simpa using h)
    rw [← h0, Sym2.eq_swap]
    exact P.partner_mem_edgeSet _
  · intro h
    have h0 := (P.partner_eq_iff (tileSE_mem_snakeVertices (Nat.zero_le _))
      (zero_mem_snakeVertices dirs)).mpr (P.partner_eq_of_mem_edgeSet _ h)
    rw [h0]; simp

theorem diagOrientation_zero_eq_down_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.diagOrientation 0 = .down ↔ P.usesB := by
  have hup := P.diagOrientation_zero_eq_up_iff
  rcases P.usesA_or_usesB with hA | hB
  · have hnot := P.not_usesA_and_usesB
    have ho : P.diagOrientation 0 = .up := hup.mpr hA
    refine ⟨fun hd ↦ ?_, fun hB' ↦ (hnot ⟨hA, hB'⟩).elim⟩
    rw [hd] at ho; cases ho
  · have ho : P.diagOrientation 0 ≠ .up := fun hu ↦ P.not_usesA_and_usesB ⟨hup.mp hu, hB⟩
    have hdown : P.diagOrientation 0 = .down := by
      cases h : P.diagOrientation 0 with
      | up => exact (ho h).elim
      | down => rfl
    exact ⟨fun _ ↦ hB, fun _ ↦ hdown⟩

private lemma partner_top_iff_mem_edgeSet {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices dirs) :
    ((P.partner v hv).1 + (P.partner v hv).2 = (dirs.length : ℤ) + 2) ↔
      s(v, tileNE dirs dirs.length) ∈ P.edgeSet := by
  constructor
  · intro h
    have hmem : P.partner v hv ∈ levelVertices dirs ((dirs.length : ℤ) + 2) :=
      mem_levelVertices.mpr ⟨P.partner_mem_snakeVertices hv, h⟩
    rw [levelVertices_top, Finset.mem_singleton] at hmem
    rw [← hmem]
    exact P.partner_mem_edgeSet hv
  · intro h
    have hp := P.partner_eq_of_mem_edgeSet hv h
    rw [hp]
    exact (tileCorners_sums le_rfl).2.2.2

theorem diagOrientation_last_eq_up_iff_of_odd {dirs : List SnakeDir}
    (P : SnakePerfectMatching dirs) (hodd : (dirs.length + 1) % 2 = 1) :
    P.diagOrientation dirs.length = .up ↔ P.usesW := by
  rw [diagOrientation_eq_up_iff_nw_up P le_rfl,
    P.partner_top_iff_mem_edgeSet _, usesW_iff, finalWEdge_def]
  split_ifs; rfl

theorem diagOrientation_last_eq_down_iff_of_odd {dirs : List SnakeDir}
    (P : SnakePerfectMatching dirs) (hodd : (dirs.length + 1) % 2 = 1) :
    P.diagOrientation dirs.length = .down ↔ P.usesZ := by
  rw [diagOrientation_eq_down_iff_se_up P le_rfl,
    P.partner_top_iff_mem_edgeSet _, usesZ_iff, finalZEdge_def]
  split_ifs; rfl

theorem diagOrientation_last_eq_down_iff_of_even {dirs : List SnakeDir}
    (P : SnakePerfectMatching dirs) (heven : (dirs.length + 1) % 2 = 0) :
    P.diagOrientation dirs.length = .down ↔ P.usesW := by
  rw [diagOrientation_eq_down_iff_se_up P le_rfl,
    P.partner_top_iff_mem_edgeSet _, usesW_iff, finalWEdge_def]
  split_ifs with h
  · omega
  · rfl

theorem diagOrientation_last_eq_up_iff_of_even {dirs : List SnakeDir}
    (P : SnakePerfectMatching dirs) (heven : (dirs.length + 1) % 2 = 0) :
    P.diagOrientation dirs.length = .up ↔ P.usesZ := by
  rw [diagOrientation_eq_up_iff_nw_up P le_rfl,
    P.partner_top_iff_mem_edgeSet _, usesZ_iff, finalZEdge_def]
  split_ifs with h
  · omega
  · rfl

/-- On a `.north` gluing step at `k`, `tileSW (k + 1) = tileNW k` and
`tileSE (k + 1) = tileNE k`. -/
theorem tile_north_glue {dirs : List SnakeDir} {k : ℕ} (hk : k < dirs.length)
    (hdir : dirs[k] = .north) :
    tileSW dirs (k + 1) = tileNW dirs k ∧ tileSE dirs (k + 1) = tileNE dirs k := by
  have hs := tileCoord_succ hk
  rw [hdir, SnakeDir.step_north] at hs
  refine ⟨?_, ?_⟩
  · simp [tileSW_def, tileNW_def, hs]
  · simp [tileSE_def, tileNE_def, hs]

/-- On an `.east` gluing step at `k`, `tileSW (k + 1) = tileSE k` and
`tileNW (k + 1) = tileNE k`. -/
theorem tile_east_glue {dirs : List SnakeDir} {k : ℕ} (hk : k < dirs.length)
    (hdir : dirs[k] = .east) :
    tileSW dirs (k + 1) = tileSE dirs k ∧ tileNW dirs (k + 1) = tileNE dirs k := by
  have hs := tileCoord_succ hk
  rw [hdir, SnakeDir.step_east] at hs
  refine ⟨?_, ?_⟩
  · simp [tileSW_def, tileSE_def, hs]
  · simp [tileNW_def, tileNE_def, hs]

/-- When `dirs[k] = .north` and `P.diagOrientation k = .down`, the upward edge from `tileSE dirs k`
must be the east edge of tile `k`, forcing `P.diagOrientation (k + 1) = .up`. -/
theorem diagOrientation_succ_of_north_down {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k < dirs.length) (hdir : dirs[k] = .north)
    (hd : P.diagOrientation k = .down) :
    P.diagOrientation (k + 1) = .up ∧
      P.partner (tileSE dirs k) (tileSE_mem_snakeVertices (Nat.le_of_lt hk)) =
        tileSE dirs (k + 1) := by
  have hup := (P.diagOrientation_eq_down_iff_se_up (Nat.le_of_lt hk)).mp hd
  have hp := P.partner_level_mem (tileSE_mem_snakeVertices (Nat.le_of_lt hk)) hk
    (by push_cast at hup ⊢; omega)
  have hadj := P.partner_adj (tileSE_mem_snakeVertices (Nat.le_of_lt hk))
  rcases hp with hNW | hSE
  · exfalso
    rw [hNW, gridGraphZ2_adj] at hadj
    have hcoord := tileCoord_succ hk
    rw [hdir, SnakeDir.step_north] at hcoord
    simp only [tileSE_def, tileNW_def, hcoord] at hadj
    omega
  · refine ⟨(P.diagOrientation_eq_up_iff hk).mpr ?_, hSE⟩
    have hback := (P.partner_eq_iff (tileSE_mem_snakeVertices (Nat.le_of_lt hk))
      (tileSE_mem_snakeVertices hk)).mp hSE
    rw [hback]
    have hs := (tileCorners_sums (Nat.le_of_lt hk)).2.1
    push_cast; omega

/-- When `dirs[k] = .east` and `P.diagOrientation k = .up`, the upward edge from `tileNW dirs k`
must be the north edge of tile `k`, forcing `P.diagOrientation (k + 1) = .down`. -/
theorem diagOrientation_succ_of_east_up {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k < dirs.length) (hdir : dirs[k] = .east)
    (hu : P.diagOrientation k = .up) :
    P.diagOrientation (k + 1) = .down ∧
      P.partner (tileNW dirs k) (tileNW_mem_snakeVertices (Nat.le_of_lt hk)) =
        tileNW dirs (k + 1) := by
  have hup := (P.diagOrientation_eq_up_iff_nw_up (Nat.le_of_lt hk)).mp hu
  have hp := P.partner_level_mem (tileNW_mem_snakeVertices (Nat.le_of_lt hk)) hk
    (by push_cast at hup ⊢; omega)
  have hadj := P.partner_adj (tileNW_mem_snakeVertices (Nat.le_of_lt hk))
  rcases hp with hNW | hSE
  · refine ⟨(P.diagOrientation_eq_down_iff hk).mpr ?_, hNW⟩
    have hback := (P.partner_eq_iff (tileNW_mem_snakeVertices (Nat.le_of_lt hk))
      (tileNW_mem_snakeVertices hk)).mp hNW
    rw [hback]
    have hs := (tileCorners_sums (Nat.le_of_lt hk)).2.2.1
    push_cast; omega
  · exfalso
    rw [hSE, gridGraphZ2_adj] at hadj
    have hcoord := tileCoord_succ hk
    rw [hdir, SnakeDir.step_east] at hcoord
    simp only [tileNW_def, tileSE_def, hcoord] at hadj
    omega

/-! ### 4. $\mathcal{L}_T$-Orientation and Monomial Weights -/

/-- Whether the `k`-th tile (`0`-indexed) of a snake graph is $\mathcal{L}_T$-oriented for
perfect matching `P` under shear-coordinate sign assignment `shear`. -/
noncomputable def isLTOriented {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (shear : ℕ → ShearSign) (k : ℕ) : Bool :=
  match k % 2 == 0, shear k, P.diagOrientation k with
  | true,  .pos, .down => true
  | true,  .neg, .up   => true
  | false, .pos, .up   => true
  | false, .neg, .down => true
  | _,     _,    _     => false

theorem isLTOriented_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (shear : ℕ → ShearSign) (k : ℕ) :
    P.isLTOriented shear k =
      match k % 2 == 0, shear k, P.diagOrientation k with
      | true,  .pos, .down => true
      | true,  .neg, .up   => true
      | false, .pos, .up   => true
      | false, .neg, .down => true
      | _,     _,    _     => false := by rfl

@[simp]
theorem isLTOriented_flip_shear {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (shear : ℕ → ShearSign) (k : ℕ) :
    P.isLTOriented (fun j ↦ (shear j).flip) k = !P.isLTOriented shear k := by
  rw [isLTOriented_def, isLTOriented_def]
  cases k % 2 == 0 <;> cases shear k <;> cases P.diagOrientation k <;> rfl

/-- Edge-weight product $x(P) = \prod_{e \in P} w(e)$ over a commutative monoid `R`. -/
noncomputable def edgeWeightProd {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : R :=
  ∏ e ∈ P.edgeSet, w e

theorem edgeWeightProd_def {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.edgeWeightProd w = ∏ e ∈ P.edgeSet, w e := by rfl

/-- Lamination coefficient monomial $y_{\mathcal{L}_T}(P) = \prod_k y_k^{[k \text{ is }
\mathcal{L}_T\text{-oriented}]}$ over a commutative monoid `R`. -/
noncomputable def laminationProd {R : Type*} [CommMonoid R] (y : ℕ → R)
    (shear : ℕ → ShearSign) {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : R :=
  ∏ k : Fin (dirs.length + 1), if P.isLTOriented shear k then y k else 1

theorem laminationProd_def {R : Type*} [CommMonoid R] (y : ℕ → R) (shear : ℕ → ShearSign)
    {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.laminationProd y shear =
      ∏ k : Fin (dirs.length + 1), if P.isLTOriented shear k then y k else 1 := by rfl

@[simp, grind =]
theorem laminationProd_ones {R : Type*} [CommMonoid R] (shear : ℕ → ShearSign)
    {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.laminationProd (fun _ ↦ (1 : R)) shear = 1 := by
  simp [laminationProd_def]

end SnakePerfectMatching

end PaperLib.Combinatorics.SnakeGraph

