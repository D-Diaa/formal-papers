module

public import TauCeti.KnotTheory.GaussCode.Grid
public import TauCeti.KnotTheory.Grid.Homology.HalfTurn
public import TauCeti.KnotTheory.Grid.Homology.NonTorsion

import PaperLib.KnotTheory.GaussCode.Grid

/-!
# Legendrian Front Cusps and Canonical Grid States

Rotating the rectilinear planar diagram of an $n \times n$ toroidal grid diagram
`G : TauCeti.GridDiagram n` counterclockwise by $\pi / 4$ and smoothing northeast and southwest
corners into horizontal cusps produces the front projection of an oriented Legendrian link in
standard contact $\mathbb{R}^3$. Because negative-slope front strands cross over positive-slope
front strands, every planar crossing changes sign relative to the vertical-over-horizontal grid
projection, so the Legendrian front represents the mirror of the planar grid diagram.

This module defines the planar writhe `G.writhe`, the four Legendrian corner cusp sets
`G.neOCorners`, `G.neXCorners`, `G.swOCorners`, and `G.swXCorners`, the Thurston–Bennequin number
`G.thurstonBennequin`, the doubled rotation number `G.doubleRotationNumber`, and the canonical
northeast marking states `G.xPlus` and `G.oPlus` together with `G.XPlusCycle` and `G.XPlusClass`.
It establishes planar writhe symmetries and agreement with Gauss-code writhe, cusp balance,
dihedral symmetries of classical Legendrian invariants, half-turn transport of canonical states and
unblocked homology classes, and non-vacuity/non-tautology witnesses on `unknot 0`.

## Main declarations

- `TauCeti.GridDiagram.writhe`, `TauCeti.GridDiagram.isCrossing_transpose`,
  `TauCeti.GridDiagram.crossings_transpose`, `TauCeti.GridDiagram.crossingSign_transpose`,
  `TauCeti.GridDiagram.writhe_relabelRows_revPerm`,
  `TauCeti.GridDiagram.writhe_relabelColumns_revPerm`, `TauCeti.GridDiagram.writhe_transpose`,
  `TauCeti.GridDiagram.writhe_rotate`, `TauCeti.GridDiagram.writhe_swapMarkings`,
  `TauCeti.GridDiagram.IsKnot.writhe_gaussCode_eq_writhe`: planar writhe of general link grids,
  symmetries, and agreement with Gauss-code writhe on knot grids.
- `TauCeti.GridDiagram.IsNEOCorner`, `TauCeti.GridDiagram.neOCorners`,
  `TauCeti.GridDiagram.IsNEXCorner`, `TauCeti.GridDiagram.neXCorners`,
  `TauCeti.GridDiagram.IsSWOCorner`, `TauCeti.GridDiagram.swOCorners`,
  `TauCeti.GridDiagram.IsSWXCorner`, `TauCeti.GridDiagram.swXCorners`,
  `TauCeti.GridDiagram.thurstonBennequin`, `TauCeti.GridDiagram.doubleRotationNumber`,
  `TauCeti.GridDiagram.card_neOCorners_add_card_neXCorners`: Legendrian front corner cusp sets,
  classical Legendrian invariants, cusp balance, and dihedral symmetries.
- `TauCeti.GridDiagram.xPlus`, `TauCeti.GridDiagram.oPlus`,
  `TauCeti.GridDiagram.halfTurn_rotate_X`, `TauCeti.GridDiagram.XPlusCycle`,
  `TauCeti.GridDiagram.XPlusClass`,
  `TauCeti.GridDiagram.unblockedHomologyRotateEquiv_symm_XMarkingClass`: canonical northeast grid
  states, torus half-turn transport, and unblocked grid homology classes.
-/

public section

open Set Function MvPolynomial

namespace TauCeti.GridDiagram

variable {n : ℕ}

/-! ### Planar writhe of general link grids and diagrammatic symmetries -/

section Writhe

/-- The planar writhe $w(G) = \sum_{p \in \mathcal{C}(G)} \varepsilon_G(p) \in \mathbb{Z}$ of an
$n \times n$ toroidal grid diagram `G`. -/
def writhe (G : GridDiagram n) : ℤ := ∑ p ∈ G.crossings, (G.crossingSign p : ℤ)

/-- Definitional expansion of `GridDiagram.writhe` as the signed crossing sum. -/
theorem writhe_def (G : GridDiagram n) :
    G.writhe = ∑ p ∈ G.crossings, (G.crossingSign p : ℤ) := (rfl)

/-- A grid diagram of grid number $n \le 2$ has no planar crossings. -/
@[simp] theorem crossings_of_le_two (G : GridDiagram n) (hn : n ≤ 2) : G.crossings = ∅ := by
  ext ⟨c, r⟩; simp only [mem_crossings, isCrossing_iff, mem_uIoo, Finset.notMem_empty, iff_false]
  have := c.isLt; have := r.isLt; have := (G.O c).isLt; have := (G.X c).isLt
  simp only [Fin.lt_def]; omega

/-- Any grid diagram of grid number $n \le 2$ has zero planar writhe. -/
@[simp] theorem writhe_of_le_two (G : GridDiagram n) (hn : n ≤ 2) : G.writhe = 0 := by
  simp [writhe_def, crossings_of_le_two G hn]

/-- Diagonal transposition swaps the coordinates of planar crossings: `(c, r)` is a crossing of
`G.transpose` if and only if `(r, c)` is a crossing of `G`. -/
@[simp] theorem isCrossing_transpose (G : GridDiagram n) (p : Fin n × Fin n) :
    G.transpose.IsCrossing p ↔ G.IsCrossing p.swap := by
  rcases p with ⟨c, r⟩
  rw [isCrossing_iff, isCrossing_iff, transpose_O, transpose_X, GridState.transpose_transpose,
    GridState.transpose_transpose]
  exact and_comm

/-- Diagonal transposition maps the crossing set of `G` by coordinate swap `(c, r) ↦ (r, c)`. -/
theorem crossings_transpose (G : GridDiagram n) :
    G.transpose.crossings = G.crossings.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding := by
  ext ⟨c, r⟩; simp [Finset.mem_map_equiv]

/-- Diagonal transposition preserves the number of planar crossings of a grid diagram. -/
@[simp] theorem card_crossings_transpose (G : GridDiagram n) :
    G.transpose.crossings.card = G.crossings.card := by
  rw [crossings_transpose, Finset.card_map]

/-- Diagonal transposition preserves crossing signs at swapped coordinates. -/
@[simp] theorem crossingSign_transpose (G : GridDiagram n) (p : Fin n × Fin n) :
    G.transpose.crossingSign p = G.crossingSign p.swap := by
  have units_eq {u v : ℤˣ} : u = v ↔ (u = 1 ↔ v = 1) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide
  rw [units_eq, crossingSign_eq_one_iff, crossingSign_eq_one_iff, transpose_O, transpose_X,
    GridState.transpose_transpose, GridState.transpose_transpose]
  exact iff_comm

/-- Row reflection by `Fin.revPerm` negates the planar writhe of any grid diagram. -/
@[simp] theorem writhe_relabelRows_revPerm (G : GridDiagram n) :
    (G.relabelRows Fin.revPerm).writhe = -G.writhe := by
  rw [writhe_def, writhe_def, crossings_relabelRows_revPerm, Finset.sum_map,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Column reflection by `Fin.revPerm` negates the planar writhe of any grid diagram. -/
@[simp] theorem writhe_relabelColumns_revPerm (G : GridDiagram n) :
    (G.relabelColumns Fin.revPerm).writhe = -G.writhe := by
  rw [writhe_def, writhe_def, crossings_relabelColumns_revPerm, Finset.sum_map,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Diagonal transposition preserves the planar writhe of any grid diagram. -/
@[simp] theorem writhe_transpose (G : GridDiagram n) : G.transpose.writhe = G.writhe := by
  rw [writhe_def, writhe_def, crossings_transpose, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Coordinate half-turn rotation preserves the planar writhe of any grid diagram. -/
@[simp] theorem writhe_rotate (G : GridDiagram n) : G.rotate.writhe = G.writhe := by
  rw [writhe_def, writhe_def, crossings_rotate, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Marking exchange `G.swapMarkings` preserves the planar writhe of any grid diagram. -/
@[simp] theorem writhe_swapMarkings (G : GridDiagram n) : G.swapMarkings.writhe = G.writhe := by
  simp [writhe_def]

/-- On a single-component knot grid diagram, the writhe of the based oriented Gauss code read from
any starting column `c₀` equals `G.writhe`. -/
theorem IsKnot.writhe_gaussCode_eq_writhe {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    (hG.gaussCode c₀).writhe = G.writhe :=
  hG.writhe_gaussCode c₀

end Writhe

/-! ### Legendrian front corner cusp sets, cusp balance, and dihedral symmetries -/

section Cusps

/-- Column `c` carries a northeast $O$-corner (upward right cusp in the Legendrian front) when
`G.X c < G.O c` and `G.X.transpose (G.O c) < c`. -/
def IsNEOCorner (G : GridDiagram n) (c : Fin n) : Prop :=
  G.X c < G.O c ∧ G.X.transpose (G.O c) < c

/-- Characterization of `GridDiagram.IsNEOCorner`. -/
@[simp, grind =] theorem isNEOCorner_iff (G : GridDiagram n) (c : Fin n) :
    G.IsNEOCorner c ↔ G.X c < G.O c ∧ G.X.transpose (G.O c) < c := Iff.rfl

/-- Decidability of `GridDiagram.IsNEOCorner`. -/
instance instDecidablePredIsNEOCorner (G : GridDiagram n) : DecidablePred G.IsNEOCorner :=
  fun c ↦ decidable_of_iff _ (G.isNEOCorner_iff c).symm

/-- Finite set $\mathcal{K}_{\mathrm{NE}}^{O}(G)$ of columns carrying a northeast $O$-corner. -/
def neOCorners (G : GridDiagram n) : Finset (Fin n) := Finset.univ.filter G.IsNEOCorner

/-- Definitional expansion of `GridDiagram.neOCorners`. -/
theorem neOCorners_def (G : GridDiagram n) :
    G.neOCorners = Finset.univ.filter G.IsNEOCorner := (rfl)

/-- Membership characterization for `GridDiagram.neOCorners`. -/
@[simp] theorem mem_neOCorners (G : GridDiagram n) (c : Fin n) :
    c ∈ G.neOCorners ↔ G.X c < G.O c ∧ G.X.transpose (G.O c) < c := by simp [neOCorners_def]

/-- Column `c` carries a northeast $X$-corner (downward right cusp in the Legendrian front) when
`G.O c < G.X c` and `G.O.transpose (G.X c) < c`. -/
def IsNEXCorner (G : GridDiagram n) (c : Fin n) : Prop :=
  G.O c < G.X c ∧ G.O.transpose (G.X c) < c

/-- Characterization of `GridDiagram.IsNEXCorner`. -/
@[simp, grind =] theorem isNEXCorner_iff (G : GridDiagram n) (c : Fin n) :
    G.IsNEXCorner c ↔ G.O c < G.X c ∧ G.O.transpose (G.X c) < c := Iff.rfl

/-- Decidability of `GridDiagram.IsNEXCorner`. -/
instance instDecidablePredIsNEXCorner (G : GridDiagram n) : DecidablePred G.IsNEXCorner :=
  fun c ↦ decidable_of_iff _ (G.isNEXCorner_iff c).symm

/-- Finite set $\mathcal{K}_{\mathrm{NE}}^{X}(G)$ of columns carrying a northeast $X$-corner. -/
def neXCorners (G : GridDiagram n) : Finset (Fin n) := Finset.univ.filter G.IsNEXCorner

/-- Definitional expansion of `GridDiagram.neXCorners`. -/
theorem neXCorners_def (G : GridDiagram n) :
    G.neXCorners = Finset.univ.filter G.IsNEXCorner := (rfl)

/-- Membership characterization for `GridDiagram.neXCorners`. -/
@[simp] theorem mem_neXCorners (G : GridDiagram n) (c : Fin n) :
    c ∈ G.neXCorners ↔ G.O c < G.X c ∧ G.O.transpose (G.X c) < c := by simp [neXCorners_def]

/-- Column `c` carries a southwest $O$-corner (downward left cusp in the Legendrian front) when
`G.O c < G.X c` and `c < G.X.transpose (G.O c)`. -/
def IsSWOCorner (G : GridDiagram n) (c : Fin n) : Prop :=
  G.O c < G.X c ∧ c < G.X.transpose (G.O c)

/-- Characterization of `GridDiagram.IsSWOCorner`. -/
@[simp, grind =] theorem isSWOCorner_iff (G : GridDiagram n) (c : Fin n) :
    G.IsSWOCorner c ↔ G.O c < G.X c ∧ c < G.X.transpose (G.O c) := Iff.rfl

/-- Decidability of `GridDiagram.IsSWOCorner`. -/
instance instDecidablePredIsSWOCorner (G : GridDiagram n) : DecidablePred G.IsSWOCorner :=
  fun c ↦ decidable_of_iff _ (G.isSWOCorner_iff c).symm

/-- Finite set $\mathcal{K}_{\mathrm{SW}}^{O}(G)$ of columns carrying a southwest $O$-corner. -/
def swOCorners (G : GridDiagram n) : Finset (Fin n) := Finset.univ.filter G.IsSWOCorner

/-- Definitional expansion of `GridDiagram.swOCorners`. -/
theorem swOCorners_def (G : GridDiagram n) :
    G.swOCorners = Finset.univ.filter G.IsSWOCorner := (rfl)

/-- Membership characterization for `GridDiagram.swOCorners`. -/
@[simp] theorem mem_swOCorners (G : GridDiagram n) (c : Fin n) :
    c ∈ G.swOCorners ↔ G.O c < G.X c ∧ c < G.X.transpose (G.O c) := by simp [swOCorners_def]

/-- Column `c` carries a southwest $X$-corner (upward left cusp in the Legendrian front) when
`G.X c < G.O c` and `c < G.O.transpose (G.X c)`. -/
def IsSWXCorner (G : GridDiagram n) (c : Fin n) : Prop :=
  G.X c < G.O c ∧ c < G.O.transpose (G.X c)

/-- Characterization of `GridDiagram.IsSWXCorner`. -/
@[simp, grind =] theorem isSWXCorner_iff (G : GridDiagram n) (c : Fin n) :
    G.IsSWXCorner c ↔ G.X c < G.O c ∧ c < G.O.transpose (G.X c) := Iff.rfl

/-- Decidability of `GridDiagram.IsSWXCorner`. -/
instance instDecidablePredIsSWXCorner (G : GridDiagram n) : DecidablePred G.IsSWXCorner :=
  fun c ↦ decidable_of_iff _ (G.isSWXCorner_iff c).symm

/-- Finite set $\mathcal{K}_{\mathrm{SW}}^{X}(G)$ of columns carrying a southwest $X$-corner. -/
def swXCorners (G : GridDiagram n) : Finset (Fin n) := Finset.univ.filter G.IsSWXCorner

/-- Definitional expansion of `GridDiagram.swXCorners`. -/
theorem swXCorners_def (G : GridDiagram n) :
    G.swXCorners = Finset.univ.filter G.IsSWXCorner := (rfl)

/-- Membership characterization for `GridDiagram.swXCorners`. -/
@[simp] theorem mem_swXCorners (G : GridDiagram n) (c : Fin n) :
    c ∈ G.swXCorners ↔ G.X c < G.O c ∧ c < G.O.transpose (G.X c) := by simp [swXCorners_def]

/-- The Thurston–Bennequin number
$\mathrm{tb}(G) = -w(G) - (|\mathcal{K}_{\mathrm{NE}}^{O}(G)| +
|\mathcal{K}_{\mathrm{NE}}^{X}(G)|) \in \mathbb{Z}$ of the Legendrian front associated to `G`. -/
def thurstonBennequin (G : GridDiagram n) : ℤ :=
  -G.writhe - ((G.neOCorners.card : ℤ) + G.neXCorners.card)

/-- Definitional formula for `GridDiagram.thurstonBennequin`. -/
theorem thurstonBennequin_def (G : GridDiagram n) :
    G.thurstonBennequin = -G.writhe - ((G.neOCorners.card : ℤ) + G.neXCorners.card) := (rfl)

/-- The doubled rotation number
$\rho_2(G) = (|\mathcal{K}_{\mathrm{NE}}^{O}(G)| + |\mathcal{K}_{\mathrm{SW}}^{X}(G)|) -
(|\mathcal{K}_{\mathrm{SW}}^{O}(G)| + |\mathcal{K}_{\mathrm{NE}}^{X}(G)|) \in \mathbb{Z}$
counting upward minus downward cusps in the Legendrian front of `G`. -/
def doubleRotationNumber (G : GridDiagram n) : ℤ :=
  ((G.neOCorners.card : ℤ) + G.swXCorners.card) - ((G.swOCorners.card : ℤ) + G.neXCorners.card)

/-- Definitional formula for `GridDiagram.doubleRotationNumber`. -/
theorem doubleRotationNumber_def (G : GridDiagram n) :
    G.doubleRotationNumber =
      ((G.neOCorners.card : ℤ) + G.swXCorners.card) -
        ((G.swOCorners.card : ℤ) + G.neXCorners.card) := (rfl)

/-- Partition of upward-oriented columns into northeast $O$-corners and remaining columns. -/
theorem card_XO_eq_neOCorners_add (G : GridDiagram n) :
    (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c).card = G.neOCorners.card +
      (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c ∧ c < G.X.transpose (G.O c)).card := by
  have h := (Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c)
    fun c ↦ G.X.transpose (G.O c) < c).symm
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have heq1 : (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c ∧ G.X.transpose (G.O c) < c) =
      G.neOCorners := Finset.filter_congr fun _ _ ↦ Iff.rfl
  have heq2 : (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c ∧ ¬ G.X.transpose (G.O c) < c) =
      Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c ∧ c < G.X.transpose (G.O c) :=
    Finset.filter_congr fun c _ ↦ and_congr_right fun _ ↦
      ⟨fun hn ↦ (lt_or_gt_of_ne (by
        have hd : G.O.transpose (G.O c) ≠ G.X.transpose (G.O c) := G.transpose.disjoint (G.O c)
        rwa [G.O.transpose_apply_apply] at hd)).resolve_right hn, not_lt_of_gt⟩
  rwa [heq1, heq2] at h

/-- Partition of rightward horizontal $O$-to-$X$ columns by vertical orientation. -/
theorem card_lt_X_transpose_O_eq_add_swOCorners (G : GridDiagram n) :
    (Finset.univ.filter fun c : Fin n ↦ c < G.X.transpose (G.O c)).card =
      (Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c ∧ c < G.X.transpose (G.O c)).card +
        G.swOCorners.card := by
  have h := (Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c : Fin n ↦ c < G.X.transpose (G.O c))
    fun c ↦ G.X c < G.O c).symm
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have heq1 : (Finset.univ.filter fun c : Fin n ↦ c < G.X.transpose (G.O c) ∧ G.X c < G.O c) =
      Finset.univ.filter fun c : Fin n ↦ G.X c < G.O c ∧ c < G.X.transpose (G.O c) :=
    Finset.filter_congr fun _ _ ↦ and_comm
  have heq2 : (Finset.univ.filter fun c : Fin n ↦ c < G.X.transpose (G.O c) ∧ ¬ G.X c < G.O c) =
      G.swOCorners := Finset.filter_congr fun c _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(lt_or_gt_of_ne (G.disjoint c)).resolve_right h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2, not_lt_of_gt h1⟩⟩
  rwa [heq1, heq2] at h

private theorem card_transpose_lt_eq_card_lt_transpose (x y : GridState n) :
    (Finset.univ.filter fun r : Fin n ↦ x.transpose r < y.transpose r).card =
      (Finset.univ.filter fun c : Fin n ↦ c < y.transpose (x c)).card := by
  refine Finset.card_bij (fun r _ ↦ x.transpose r) (fun r hr ↦ ?_)
    (fun r₁ _ r₂ _ h ↦ x.transpose.toPerm.injective h)
    (fun c hc ↦ ⟨x c, ?_, x.transpose_apply_apply c⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rwa [x.apply_transpose_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rwa [x.transpose_apply_apply]

private theorem card_lt_add_card_gt_of_disjoint (f g : Fin n → Fin n) (hd : ∀ i, f i ≠ g i) :
    (Finset.univ.filter fun i : Fin n ↦ f i < g i).card +
      (Finset.univ.filter fun i : Fin n ↦ g i < f i).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n ↦ f i < g i
  have heq : (Finset.univ.filter fun i : Fin n ↦ ¬ f i < g i) =
      Finset.univ.filter fun i : Fin n ↦ g i < f i :=
    Finset.filter_congr fun i _ ↦ ⟨fun hn ↦ (lt_or_gt_of_ne (hd i)).resolve_left hn, not_lt_of_gt⟩
  rw [heq, Finset.card_univ, Fintype.card_fin] at h; exact h

/-- **Cusp Balance**: on every grid diagram, the total number of northeast (right) cusps equals
the total number of southwest (left) cusps:
$|\mathcal{K}_{\mathrm{NE}}^{O}(G)| + |\mathcal{K}_{\mathrm{NE}}^{X}(G)| =
|\mathcal{K}_{\mathrm{SW}}^{O}(G)| + |\mathcal{K}_{\mathrm{SW}}^{X}(G)|$. -/
theorem card_neOCorners_add_card_neXCorners (G : GridDiagram n) :
    G.neOCorners.card + G.neXCorners.card = G.swOCorners.card + G.swXCorners.card := by
  have hO_comp := card_transpose_lt_eq_card_lt_transpose G.O G.X
  have hX_comp := card_transpose_lt_eq_card_lt_transpose G.X G.O
  have hV := card_lt_add_card_gt_of_disjoint G.X G.O fun c ↦ (G.disjoint c).symm
  have hH := card_lt_add_card_gt_of_disjoint G.X.transpose G.O.transpose fun r ↦
    (G.transpose.disjoint r).symm
  have hO1 := card_XO_eq_neOCorners_add G
  have hO2 := card_lt_X_transpose_O_eq_add_swOCorners G
  have hX1 := card_XO_eq_neOCorners_add G.swapMarkings
  have hX2 := card_lt_X_transpose_O_eq_add_swOCorners G.swapMarkings
  have hneX : G.swapMarkings.neOCorners = G.neXCorners := by ext c; simp
  have hswX : G.swapMarkings.swOCorners = G.swXCorners := by ext c; simp
  simp only [swapMarkings_O, swapMarkings_X, hneX, hswX] at hX1 hX2
  omega

/-- Diagonal transposition maps northeast $O$-corners via `G.O.transpose`. -/
theorem isNEOCorner_transpose (G : GridDiagram n) (r : Fin n) :
    G.transpose.IsNEOCorner r ↔ G.IsNEOCorner (G.O.transpose r) := by
  rw [isNEOCorner_iff, isNEOCorner_iff, transpose_O, transpose_X, GridState.transpose_transpose,
    G.O.apply_transpose_apply, and_comm]

/-- Diagonal transposition maps southwest $O$-corners via `G.O.transpose`. -/
theorem isSWOCorner_transpose (G : GridDiagram n) (r : Fin n) :
    G.transpose.IsSWOCorner r ↔ G.IsSWOCorner (G.O.transpose r) := by
  rw [isSWOCorner_iff, isSWOCorner_iff, transpose_O, transpose_X, GridState.transpose_transpose,
    G.O.apply_transpose_apply, and_comm]

/-- Diagonal transposition maps northeast $X$-corners via `G.X.transpose`. -/
theorem isNEXCorner_transpose (G : GridDiagram n) (r : Fin n) :
    G.transpose.IsNEXCorner r ↔ G.IsNEXCorner (G.X.transpose r) := by
  rw [isNEXCorner_iff, isNEXCorner_iff, transpose_O, transpose_X, GridState.transpose_transpose,
    G.X.apply_transpose_apply, and_comm]

/-- Diagonal transposition maps southwest $X$-corners via `G.X.transpose`. -/
theorem isSWXCorner_transpose (G : GridDiagram n) (r : Fin n) :
    G.transpose.IsSWXCorner r ↔ G.IsSWXCorner (G.X.transpose r) := by
  rw [isSWXCorner_iff, isSWXCorner_iff, transpose_O, transpose_X, GridState.transpose_transpose,
    G.X.apply_transpose_apply, and_comm]

private theorem card_filter_transpose_eq (s : GridState n) {P Q : Fin n → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ r, P r ↔ Q (s.transpose r)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun r _ ↦ s.transpose r) (fun r hr ↦ ?_)
    (fun r₁ _ r₂ _ h ↦ s.transpose.toPerm.injective h)
    (fun c hc ↦ ⟨s c, ?_, s.transpose_apply_apply c⟩)
  · rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_univ _, (hPQ r).mp hr.2⟩
  · rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, (hPQ (s c)).mpr ?_⟩; rw [s.transpose_apply_apply]; exact hc.2

/-- Diagonal transposition preserves the number of northeast $O$-corners. -/
@[simp] theorem card_neOCorners_transpose (G : GridDiagram n) :
    G.transpose.neOCorners.card = G.neOCorners.card :=
  card_filter_transpose_eq G.O G.isNEOCorner_transpose

/-- Diagonal transposition preserves the number of southwest $O$-corners. -/
@[simp] theorem card_swOCorners_transpose (G : GridDiagram n) :
    G.transpose.swOCorners.card = G.swOCorners.card :=
  card_filter_transpose_eq G.O G.isSWOCorner_transpose

/-- Diagonal transposition preserves the number of northeast $X$-corners. -/
@[simp] theorem card_neXCorners_transpose (G : GridDiagram n) :
    G.transpose.neXCorners.card = G.neXCorners.card :=
  card_filter_transpose_eq G.X G.isNEXCorner_transpose

/-- Diagonal transposition preserves the number of southwest $X$-corners. -/
@[simp] theorem card_swXCorners_transpose (G : GridDiagram n) :
    G.transpose.swXCorners.card = G.swXCorners.card :=
  card_filter_transpose_eq G.X G.isSWXCorner_transpose

/-- Marking exchange swaps northeast $O$-corners with northeast $X$-corners. -/
theorem isNEOCorner_swapMarkings (G : GridDiagram n) (c : Fin n) :
    G.swapMarkings.IsNEOCorner c ↔ G.IsNEXCorner c := Iff.rfl

/-- Marking exchange swaps northeast $X$-corners with northeast $O$-corners. -/
theorem isNEXCorner_swapMarkings (G : GridDiagram n) (c : Fin n) :
    G.swapMarkings.IsNEXCorner c ↔ G.IsNEOCorner c := Iff.rfl

/-- Marking exchange swaps southwest $O$-corners with southwest $X$-corners. -/
theorem isSWOCorner_swapMarkings (G : GridDiagram n) (c : Fin n) :
    G.swapMarkings.IsSWOCorner c ↔ G.IsSWXCorner c := Iff.rfl

/-- Marking exchange swaps southwest $X$-corners with southwest $O$-corners. -/
theorem isSWXCorner_swapMarkings (G : GridDiagram n) (c : Fin n) :
    G.swapMarkings.IsSWXCorner c ↔ G.IsSWOCorner c := Iff.rfl

/-- Marking exchange identifies northeast $O$-corners with the original northeast $X$-corners. -/
@[simp] theorem neOCorners_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.neOCorners = G.neXCorners := by ext c; simp

/-- Marking exchange identifies northeast $X$-corners with the original northeast $O$-corners. -/
@[simp] theorem neXCorners_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.neXCorners = G.neOCorners := by ext c; simp

/-- Marking exchange identifies southwest $O$-corners with the original southwest $X$-corners. -/
@[simp] theorem swOCorners_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.swOCorners = G.swXCorners := by ext c; simp

/-- Marking exchange identifies southwest $X$-corners with the original southwest $O$-corners. -/
@[simp] theorem swXCorners_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.swXCorners = G.swOCorners := by ext c; simp

/-- Coordinate rotation maps southwest $O$-corners at `c.rev` to northeast $O$-corners. -/
theorem isNEOCorner_rotate (G : GridDiagram n) (c : Fin n) :
    G.rotate.IsNEOCorner c ↔ G.IsSWOCorner c.rev := by
  rw [isNEOCorner_iff, isSWOCorner_iff, rotate_O, rotate_X, ← GridState.transpose_rotate,
    GridState.rotate_apply, GridState.rotate_apply, GridState.rotate_apply, Fin.rev_rev,
    Fin.rev_lt_rev]
  exact and_congr_right fun _ ↦ by rw [← Fin.rev_lt_rev, Fin.rev_rev]

/-- Coordinate rotation maps northeast $O$-corners at `c.rev` to southwest $O$-corners. -/
theorem isSWOCorner_rotate (G : GridDiagram n) (c : Fin n) :
    G.rotate.IsSWOCorner c ↔ G.IsNEOCorner c.rev := by
  rw [isSWOCorner_iff, isNEOCorner_iff, rotate_O, rotate_X, ← GridState.transpose_rotate,
    GridState.rotate_apply, GridState.rotate_apply, GridState.rotate_apply, Fin.rev_rev,
    Fin.rev_lt_rev]
  exact and_congr_right fun _ ↦ by rw [← Fin.rev_lt_rev, Fin.rev_rev]

/-- Coordinate rotation maps southwest $X$-corners at `c.rev` to northeast $X$-corners. -/
theorem isNEXCorner_rotate (G : GridDiagram n) (c : Fin n) :
    G.rotate.IsNEXCorner c ↔ G.IsSWXCorner c.rev := by
  rw [isNEXCorner_iff, isSWXCorner_iff, rotate_O, rotate_X, ← GridState.transpose_rotate,
    GridState.rotate_apply, GridState.rotate_apply, GridState.rotate_apply, Fin.rev_rev,
    Fin.rev_lt_rev]
  exact and_congr_right fun _ ↦ by rw [← Fin.rev_lt_rev, Fin.rev_rev]

/-- Coordinate rotation maps northeast $X$-corners at `c.rev` to southwest $X$-corners. -/
theorem isSWXCorner_rotate (G : GridDiagram n) (c : Fin n) :
    G.rotate.IsSWXCorner c ↔ G.IsNEXCorner c.rev := by
  rw [isSWXCorner_iff, isNEXCorner_iff, rotate_O, rotate_X, ← GridState.transpose_rotate,
    GridState.rotate_apply, GridState.rotate_apply, GridState.rotate_apply, Fin.rev_rev,
    Fin.rev_lt_rev]
  exact and_congr_right fun _ ↦ by rw [← Fin.rev_lt_rev, Fin.rev_rev]

private theorem filter_eq_map_revPerm {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ c, P c ↔ Q c.rev) :
    Finset.univ.filter P = (Finset.univ.filter Q).map Fin.revPerm.toEmbedding := by
  ext c; rw [Finset.mem_filter, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply,
    Finset.mem_filter, hPQ]; simp only [Finset.mem_univ]

/-- Coordinate half-turn rotation maps southwest $O$-corners to northeast $O$-corners via
`Fin.revPerm`. -/
theorem neOCorners_rotate (G : GridDiagram n) :
    G.rotate.neOCorners = G.swOCorners.map Fin.revPerm.toEmbedding :=
  filter_eq_map_revPerm G.isNEOCorner_rotate

/-- Coordinate half-turn rotation maps northeast $O$-corners to southwest $O$-corners via
`Fin.revPerm`. -/
theorem swOCorners_rotate (G : GridDiagram n) :
    G.rotate.swOCorners = G.neOCorners.map Fin.revPerm.toEmbedding :=
  filter_eq_map_revPerm G.isSWOCorner_rotate

/-- Coordinate half-turn rotation maps southwest $X$-corners to northeast $X$-corners via
`Fin.revPerm`. -/
theorem neXCorners_rotate (G : GridDiagram n) :
    G.rotate.neXCorners = G.swXCorners.map Fin.revPerm.toEmbedding :=
  filter_eq_map_revPerm G.isNEXCorner_rotate

/-- Coordinate half-turn rotation maps northeast $X$-corners to southwest $X$-corners via
`Fin.revPerm`. -/
theorem swXCorners_rotate (G : GridDiagram n) :
    G.rotate.swXCorners = G.neXCorners.map Fin.revPerm.toEmbedding :=
  filter_eq_map_revPerm G.isSWXCorner_rotate

/-- Coordinate half-turn rotation maps the northeast $O$-corner count to the southwest $O$-corner
count. -/
@[simp] theorem card_neOCorners_rotate (G : GridDiagram n) :
    G.rotate.neOCorners.card = G.swOCorners.card := by rw [neOCorners_rotate, Finset.card_map]

/-- Coordinate half-turn rotation maps the southwest $O$-corner count to the northeast $O$-corner
count. -/
@[simp] theorem card_swOCorners_rotate (G : GridDiagram n) :
    G.rotate.swOCorners.card = G.neOCorners.card := by rw [swOCorners_rotate, Finset.card_map]

/-- Coordinate half-turn rotation maps the northeast $X$-corner count to the southwest $X$-corner
count. -/
@[simp] theorem card_neXCorners_rotate (G : GridDiagram n) :
    G.rotate.neXCorners.card = G.swXCorners.card := by rw [neXCorners_rotate, Finset.card_map]

/-- Coordinate half-turn rotation maps the southwest $X$-corner count to the northeast $X$-corner
count. -/
@[simp] theorem card_swXCorners_rotate (G : GridDiagram n) :
    G.rotate.swXCorners.card = G.neXCorners.card := by rw [swXCorners_rotate, Finset.card_map]

/-- Diagonal transposition preserves the Thurston–Bennequin number. -/
@[simp] theorem thurstonBennequin_transpose (G : GridDiagram n) :
    G.transpose.thurstonBennequin = G.thurstonBennequin := by simp [thurstonBennequin_def]

/-- Marking exchange preserves the Thurston–Bennequin number. -/
@[simp] theorem thurstonBennequin_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.thurstonBennequin = G.thurstonBennequin := by
  simp [thurstonBennequin_def, add_comm]

/-- Coordinate half-turn rotation preserves the Thurston–Bennequin number. -/
@[simp] theorem thurstonBennequin_rotate (G : GridDiagram n) :
    G.rotate.thurstonBennequin = G.thurstonBennequin := by
  have hbal := G.card_neOCorners_add_card_neXCorners
  simp only [thurstonBennequin_def, writhe_rotate, card_neOCorners_rotate, card_neXCorners_rotate]
  omega

/-- Diagonal transposition preserves the doubled rotation number. -/
@[simp] theorem doubleRotationNumber_transpose (G : GridDiagram n) :
    G.transpose.doubleRotationNumber = G.doubleRotationNumber := by simp [doubleRotationNumber_def]

/-- Marking exchange negates the doubled rotation number. -/
@[simp] theorem doubleRotationNumber_swapMarkings (G : GridDiagram n) :
    G.swapMarkings.doubleRotationNumber = -G.doubleRotationNumber := by
  simp only [doubleRotationNumber_def, neOCorners_swapMarkings, swXCorners_swapMarkings,
    swOCorners_swapMarkings, neXCorners_swapMarkings]; ring

/-- Coordinate half-turn rotation negates the doubled rotation number. -/
@[simp] theorem doubleRotationNumber_rotate (G : GridDiagram n) :
    G.rotate.doubleRotationNumber = -G.doubleRotationNumber := by
  simp only [doubleRotationNumber_def, card_neOCorners_rotate, card_swXCorners_rotate,
    card_swOCorners_rotate, card_neXCorners_rotate]; ring

end Cusps

/-! ### Canonical Legendrian grid states and unblocked homology classes -/

section CanonicalStates

/-- The canonical northeast $X$-marking state $x^{+}(G) = \gamma_n \circ \mathbb{X} \circ
\gamma_n^{-1}$, placing each grid point at the upper-right corner of the $X$-marked square in the
preceding column. -/
def xPlus (G : GridDiagram n) : GridState n :=
  (G.X.relabelColumns (finRotate n)).relabelRows (finRotate n)

/-- Definitional expansion of `GridDiagram.xPlus`. -/
theorem xPlus_def (G : GridDiagram n) :
    G.xPlus = (G.X.relabelColumns (finRotate n)).relabelRows (finRotate n) := (rfl)

/-- Pointwise evaluation of the northeast $X$-state `G.xPlus`. -/
@[simp] theorem xPlus_apply (G : GridDiagram n) (c : Fin n) :
    G.xPlus c = finRotate n (G.X ((finRotate n).symm c)) := (rfl)

/-- The canonical northeast $O$-marking state $o^{+}(G) = \gamma_n \circ \mathbb{O} \circ
\gamma_n^{-1}$, placing each grid point at the upper-right corner of the $O$-marked square in the
preceding column. -/
def oPlus (G : GridDiagram n) : GridState n :=
  (G.O.relabelColumns (finRotate n)).relabelRows (finRotate n)

/-- Definitional expansion of `GridDiagram.oPlus`. -/
theorem oPlus_def (G : GridDiagram n) :
    G.oPlus = (G.O.relabelColumns (finRotate n)).relabelRows (finRotate n) := (rfl)

/-- Pointwise evaluation of the northeast $O$-state `G.oPlus`. -/
@[simp] theorem oPlus_apply (G : GridDiagram n) (c : Fin n) :
    G.oPlus c = finRotate n (G.O ((finRotate n).symm c)) := (rfl)

/-- Marking exchange sends `xPlus` to `oPlus`. -/
@[simp] theorem swapMarkings_xPlus (G : GridDiagram n) : G.swapMarkings.xPlus = G.oPlus := (rfl)

/-- Marking exchange sends `oPlus` to `xPlus`. -/
@[simp] theorem swapMarkings_oPlus (G : GridDiagram n) : G.swapMarkings.oPlus = G.xPlus := (rfl)

private theorem rev_finRotate_rev_eq_symm {m : ℕ} (c : Fin m) :
    (finRotate m c.rev).rev = (finRotate m).symm c := by
  cases m with | zero => exact c.elim0 | succ k => simp

/-- The torus half-turn maps the rotated $X$-marking state `G.X.rotate` to `G.xPlus`. -/
@[simp] theorem halfTurn_X_rotate (G : GridDiagram n) : G.X.rotate.halfTurn = G.xPlus := by
  ext c; rw [GridState.halfTurn_apply, GridState.rotate_apply, Fin.rev_rev,
    rev_finRotate_rev_eq_symm, xPlus_apply]

/-- The torus half-turn maps the southwest $X$-state `G.rotate.X` of `G.rotate` to `G.xPlus`. -/
theorem halfTurn_rotate_X (G : GridDiagram n) : G.rotate.X.halfTurn = G.xPlus :=
  G.halfTurn_X_rotate

/-- The torus half-turn maps `G.xPlus` to the southwest $X$-state `G.rotate.X` of `G.rotate`. -/
@[simp] theorem halfTurn_xPlus (G : GridDiagram n) : G.xPlus.halfTurn = G.rotate.X := by
  rw [← G.halfTurn_rotate_X, GridState.halfTurn_halfTurn]

/-- The torus half-turn maps the rotated $O$-marking state `G.O.rotate` to `G.oPlus`. -/
@[simp] theorem halfTurn_O_rotate (G : GridDiagram n) : G.O.rotate.halfTurn = G.oPlus :=
  G.swapMarkings.halfTurn_X_rotate

/-- The torus half-turn maps the southwest $O$-state `G.rotate.O` of `G.rotate` to `G.oPlus`. -/
theorem halfTurn_rotate_O (G : GridDiagram n) : G.rotate.O.halfTurn = G.oPlus :=
  G.halfTurn_O_rotate

/-- The torus half-turn maps `G.oPlus` to the southwest $O$-state `G.rotate.O` of `G.rotate`. -/
@[simp] theorem halfTurn_oPlus (G : GridDiagram n) : G.oPlus.halfTurn = G.rotate.O :=
  G.swapMarkings.halfTurn_xPlus

/-- Over any commutative semiring `R`, the canonical northeast $X$-state `G.xPlus` is a cycle in
the unblocked grid complex `GC⁻(G)`. -/
theorem unblockedDifferential_single_xPlus (G : GridDiagram n)
    (R : Type*) [CommSemiring R] : G.unblockedDifferential R (Finsupp.single G.xPlus 1) = 0 := by
  have h1 :
      GridChain.halfTurnRenameEquiv R (Finsupp.single G.rotate.X (1 : MvPolynomial (Fin n) R)) =
        Finsupp.single G.xPlus 1 := by
    rw [GridChain.halfTurnRenameEquiv_single, G.halfTurn_rotate_X, map_one]
  rw [← h1, G.unblockedDifferential_halfTurnRenameEquiv R, G.rotate.unblockedDifferential_single_X,
    map_zero]

/-- The unblocked generator differential vanishes on the canonical northeast state `G.xPlus`. -/
@[simp] theorem unblockedDifferentialOnGenerator_xPlus (G : GridDiagram n)
    (R : Type*) [CommSemiring R] : G.unblockedDifferentialOnGenerator R G.xPlus = 0 := by
  rw [← unblockedDifferential_single, unblockedDifferential_single_xPlus]

/-- The northeast $X$-state `G.xPlus` packaged as an unblocked cycle in
`LinearMap.ker (G.unblockedDifferential R)`. -/
noncomputable def XPlusCycle (G : GridDiagram n) (R : Type*) [CommSemiring R] :
    LinearMap.ker (G.unblockedDifferential R) :=
  ⟨Finsupp.single G.xPlus 1, LinearMap.mem_ker.mpr (G.unblockedDifferential_single_xPlus R)⟩

/-- Underlying chain of the canonical northeast cycle `G.XPlusCycle R`. -/
@[simp] theorem coe_XPlusCycle (G : GridDiagram n) (R : Type*) [CommSemiring R] :
    (G.XPlusCycle R : GridChainMinus R n) = Finsupp.single G.xPlus 1 := (rfl)

/-- The canonical Legendrian homology class $\lambda^{+}(G) = [x^{+}(G)] \in \mathrm{GH}^{-}(G; R)$
over a commutative ring `R` of characteristic two. -/
noncomputable def XPlusClass (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2] :
    G.unblockedHomology R :=
  G.unblockedHomologyClass R (G.XPlusCycle R)

/-- Definitional expansion of `GridDiagram.XPlusClass` as the homology class of `G.XPlusCycle`. -/
theorem XPlusClass_def (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2] :
    G.XPlusClass R = G.unblockedHomologyClass R (G.XPlusCycle R) := (rfl)

/-- The inverse half-turn equivalence on unblocked grid homology carries the southwest class
`G.rotate.XMarkingClass R` of `G.rotate` to the northeast class `G.XPlusClass R` of `G`. -/
@[simp] theorem unblockedHomologyRotateEquiv_symm_XMarkingClass (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] :
    (G.unblockedHomologyRotateEquiv R).symm (G.rotate.XMarkingClass R) = G.XPlusClass R := by
  rw [XMarkingClass_def, unblockedHomologyRotateEquiv_symm_unblockedHomologyClass, XPlusClass_def]
  apply congrArg (G.unblockedHomologyClass R); apply Subtype.ext
  change GridChain.halfTurnRenameEquiv R (G.rotate.XMarkingCycle R : GridChainMinus R n) =
    (G.XPlusCycle R : GridChainMinus R n)
  rw [coe_XMarkingCycle, GridChain.halfTurnRenameEquiv_single, G.halfTurn_rotate_X, map_one,
    coe_XPlusCycle]

/-- The half-turn equivalence on unblocked grid homology carries `G.XPlusClass R` to
`G.rotate.XMarkingClass R`. -/
@[simp] theorem unblockedHomologyRotateEquiv_XPlusClass (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] :
    G.unblockedHomologyRotateEquiv R (G.XPlusClass R) = G.rotate.XMarkingClass R := by
  rw [← G.unblockedHomologyRotateEquiv_symm_XMarkingClass R, LinearEquiv.apply_symm_apply]

end CanonicalStates

/-! ### Standard unknot corner sets and non-vacuity witnesses -/

section CornerWitnesses

/-- The northeast $O$-corner set of the $2 \times 2$ unknot grid `unknot 0` is `{1}`. -/
@[simp] theorem neOCorners_unknot_zero : (unknot 0).neOCorners = {1} := by
  ext c; simp only [mem_neOCorners, GridState.transpose_apply, unknot_O_toPerm, unknot_X_toPerm]
  revert c; decide

/-- The $2 \times 2$ unknot grid `unknot 0` has no northeast $X$-corners. -/
@[simp] theorem neXCorners_unknot_zero : (unknot 0).neXCorners = ∅ := by
  ext c; simp only [mem_neXCorners, GridState.transpose_apply, unknot_O_toPerm, unknot_X_toPerm]
  revert c; decide

/-- The southwest $O$-corner set of the $2 \times 2$ unknot grid `unknot 0` is `{0}`. -/
@[simp] theorem swOCorners_unknot_zero : (unknot 0).swOCorners = {0} := by
  ext c; simp only [mem_swOCorners, GridState.transpose_apply, unknot_O_toPerm, unknot_X_toPerm]
  revert c; decide

/-- The $2 \times 2$ unknot grid `unknot 0` has no southwest $X$-corners. -/
@[simp] theorem swXCorners_unknot_zero : (unknot 0).swXCorners = ∅ := by
  ext c; simp only [mem_swXCorners, GridState.transpose_apply, unknot_O_toPerm, unknot_X_toPerm]
  revert c; decide


/-- Positive witness for `IsNEOCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_isNEOCorner : ∃ (G : GridDiagram 2) (c : Fin 2), G.IsNEOCorner c :=
  ⟨unknot 0, 1, by rw [isNEOCorner_iff, ← mem_neOCorners, neOCorners_unknot_zero]; decide⟩

/-- Negative witness for `IsNEOCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isNEOCorner : ∃ (G : GridDiagram 2) (c : Fin 2), ¬ G.IsNEOCorner c :=
  ⟨unknot 0, 0, by rw [isNEOCorner_iff, ← mem_neOCorners, neOCorners_unknot_zero]; decide⟩

/-- Positive witness for `IsNEXCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_isNEXCorner : ∃ (G : GridDiagram 2) (c : Fin 2), G.IsNEXCorner c :=
  ⟨(unknot 0).swapMarkings, 1, by
    rw [isNEXCorner_swapMarkings, isNEOCorner_iff, ← mem_neOCorners, neOCorners_unknot_zero]
    decide⟩

/-- Negative witness for `IsNEXCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isNEXCorner : ∃ (G : GridDiagram 2) (c : Fin 2), ¬ G.IsNEXCorner c :=
  ⟨unknot 0, 0, by rw [isNEXCorner_iff, ← mem_neXCorners, neXCorners_unknot_zero]; decide⟩

/-- Positive witness for `IsSWOCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_isSWOCorner : ∃ (G : GridDiagram 2) (c : Fin 2), G.IsSWOCorner c :=
  ⟨unknot 0, 0, by rw [isSWOCorner_iff, ← mem_swOCorners, swOCorners_unknot_zero]; decide⟩

/-- Negative witness for `IsSWOCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isSWOCorner : ∃ (G : GridDiagram 2) (c : Fin 2), ¬ G.IsSWOCorner c :=
  ⟨unknot 0, 1, by rw [isSWOCorner_iff, ← mem_swOCorners, swOCorners_unknot_zero]; decide⟩

/-- Positive witness for `IsSWXCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_isSWXCorner : ∃ (G : GridDiagram 2) (c : Fin 2), G.IsSWXCorner c :=
  ⟨(unknot 0).swapMarkings, 0, by
    rw [isSWXCorner_swapMarkings, isSWOCorner_iff, ← mem_swOCorners, swOCorners_unknot_zero]
    decide⟩

/-- Negative witness for `IsSWXCorner` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isSWXCorner : ∃ (G : GridDiagram 2) (c : Fin 2), ¬ G.IsSWXCorner c :=
  ⟨unknot 0, 0, by rw [isSWXCorner_iff, ← mem_swXCorners, swXCorners_unknot_zero]; decide⟩

end CornerWitnesses

end TauCeti.GridDiagram
