module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.ProjIcc

/-!
# Little K-Boxes, Operadic Composition, and Cube-Boundary Lipschitz Criteria

This module develops little `K`-boxes in `(0, 1)^K`, operadic box composition and clamped
affine rescaling maps, canonical disjoint base box families, and the facewise Lipschitz criterion
on the cube boundary `∂([0, 1]^r)`, working under standard Lean axioms.

## Main definitions

* `PaperLib.KhovanovHomotopy.LittleBox`, `PaperLib.KhovanovHomotopy.LittleBox.Disjoint`,
  `PaperLib.KhovanovHomotopy.LittleBox.compose`, `PaperLib.KhovanovHomotopy.LittleBox.contains`,
  `PaperLib.KhovanovHomotopy.LittleBox.rescale`: little `K`-boxes in `(0, 1)^K`, strict
  disjointness, operadic composition, open containment, and clamped affine rescaling.
* `PaperLib.KhovanovHomotopy.baseBoxFamily`: canonical pairwise disjoint family of little
  `K`-boxes indexed by a finite type when `1 ≤ K`.
* `PaperLib.KhovanovHomotopy.unitCubeSet`, `PaperLib.KhovanovHomotopy.cubeFace`,
  `PaperLib.KhovanovHomotopy.cubeBoundarySet`: the closed unit `r`-cube `[0, 1]^r`, its
  codimension-`1` faces, and its boundary `∂([0, 1]^r)`.

## Main results

* `PaperLib.KhovanovHomotopy.LittleBox.compose_assoc`,
  `PaperLib.KhovanovHomotopy.LittleBox.compose_disjoint_left`,
  `PaperLib.KhovanovHomotopy.LittleBox.compose_disjoint_right`: associativity and disjointness
  preservation under operadic little-box composition.
* `PaperLib.KhovanovHomotopy.LittleBox.contains_compose_iff`,
  `PaperLib.KhovanovHomotopy.LittleBox.rescale_compose`: open-containment characterization and
  functoriality of clamped rescaling under box composition.
* `PaperLib.KhovanovHomotopy.baseBoxFamily_disjoint`: strict disjointness of distinct boxes in
  the canonical base family.
* `PaperLib.KhovanovHomotopy.isCompact_cubeBoundarySet`,
  `PaperLib.KhovanovHomotopy.lipschitzOnWith_cubeBoundary_of_faces`: compactness of
  `∂([0, 1]^r)` and the facewise Lipschitz criterion on cube boundaries.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology unitInterval

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Little `K`-Boxes, Disjointness, Composition, and Rescaling -/

/-- A little `K`-box `∏ r, (lo r, hi r)` whose closure lies in `(0, 1)^K`. -/
@[ext]
structure LittleBox (K : ℕ) : Type where
  /-- Lower endpoint in each coordinate `r : Fin K`. -/
  lo : Fin K → ℝ
  /-- Upper endpoint in each coordinate `r : Fin K`. -/
  hi : Fin K → ℝ
  /-- Strict positivity of lower endpoints. -/
  lo_pos : ∀ r, 0 < lo r
  /-- Strict ordering `lo r < hi r` in every coordinate. -/
  lo_lt_hi : ∀ r, lo r < hi r
  /-- Upper endpoints lie strictly below `1`. -/
  hi_lt_one : ∀ r, hi r < 1

/-- Positive width `hi r - lo r > 0` in every coordinate. -/
theorem LittleBox.width_pos {K : ℕ} (B : LittleBox K) (r : Fin K) :
    0 < B.hi r - B.lo r := sub_pos.mpr (B.lo_lt_hi r)

/-- Strict disjointness of closed little `K`-boxes in at least one coordinate. -/
def LittleBox.Disjoint {K : ℕ} (B₁ B₂ : LittleBox K) : Prop :=
  ∃ r : Fin K, B₁.hi r < B₂.lo r ∨ B₂.hi r < B₁.lo r

/-- Definitional unfolding lemma for `LittleBox.Disjoint`. -/
theorem LittleBox.disjoint_iff {K : ℕ} (B₁ B₂ : LittleBox K) :
    B₁.Disjoint B₂ ↔ ∃ r : Fin K, B₁.hi r < B₂.lo r ∨ B₂.hi r < B₁.lo r := Iff.rfl

/-- Symmetry of `LittleBox.Disjoint`. -/
theorem LittleBox.Disjoint.symm {K : ℕ} {B₁ B₂ : LittleBox K} (h : B₁.Disjoint B₂) :
    B₂.Disjoint B₁ := let ⟨r, hr⟩ := h; ⟨r, hr.symm⟩

/-- Commutativity of `LittleBox.Disjoint`. -/
theorem LittleBox.disjoint_comm {K : ℕ} (B₁ B₂ : LittleBox K) :
    B₁.Disjoint B₂ ↔ B₂.Disjoint B₁ := ⟨LittleBox.Disjoint.symm, LittleBox.Disjoint.symm⟩

/-- Irreflexivity of `LittleBox.Disjoint`. -/
theorem LittleBox.Disjoint.irrefl {K : ℕ} (B : LittleBox K) : ¬ B.Disjoint B := by
  rintro ⟨r, h | h⟩ <;> exact (B.lo_lt_hi r).not_gt h

/-- Operadic composition of little `K`-boxes `B₁` and `B₂`, placing `B₂` inside `B₁`. -/
def LittleBox.compose {K : ℕ} (B₁ B₂ : LittleBox K) : LittleBox K where
  lo r := B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.lo r
  hi r := B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.hi r
  lo_pos r := by have := B₁.lo_pos r; have := B₁.width_pos r; have := B₂.lo_pos r; nlinarith
  lo_lt_hi r := by have := B₁.width_pos r; have := B₂.lo_lt_hi r; nlinarith
  hi_lt_one r := by
    have := B₁.width_pos r; have := B₂.hi_lt_one r; have := B₁.hi_lt_one r; nlinarith

/-- Lower endpoint formula for `LittleBox.compose`. -/
@[simp] theorem LittleBox.compose_lo {K : ℕ} (B₁ B₂ : LittleBox K) (r : Fin K) :
    (B₁.compose B₂).lo r = B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.lo r := by rfl

/-- Upper endpoint formula for `LittleBox.compose`. -/
@[simp] theorem LittleBox.compose_hi {K : ℕ} (B₁ B₂ : LittleBox K) (r : Fin K) :
    (B₁.compose B₂).hi r = B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.hi r := by rfl

/-- Associativity of little-box composition. -/
theorem LittleBox.compose_assoc {K : ℕ} (B₁ B₂ B₃ : LittleBox K) :
    (B₁.compose B₂).compose B₃ = B₁.compose (B₂.compose B₃) := by
  ext r <;> simp only [LittleBox.compose_lo, LittleBox.compose_hi] <;> ring

/-- Composition preserves strict disjointness in the outer box. -/
theorem LittleBox.compose_disjoint_left {K : ℕ} {B₁ B₂ C₁ C₂ : LittleBox K}
    (h : B₁.Disjoint B₂) : (B₁.compose C₁).Disjoint (B₂.compose C₂) := by
  rcases h with ⟨r, hlt | hlt⟩ <;> [refine ⟨r, Or.inl ?_⟩; refine ⟨r, Or.inr ?_⟩] <;>
    · simp only [compose_hi, compose_lo]
      nlinarith [B₁.width_pos r, B₂.width_pos r, C₁.lo_pos r, C₁.hi_lt_one r,
        C₂.lo_pos r, C₂.hi_lt_one r]

/-- Composition preserves strict disjointness in the inner box. -/
theorem LittleBox.compose_disjoint_right {K : ℕ} (B : LittleBox K) {C₁ C₂ : LittleBox K}
    (h : C₁.Disjoint C₂) : (B.compose C₁).Disjoint (B.compose C₂) := by
  rcases h with ⟨r, hlt | hlt⟩ <;> [refine ⟨r, .inl ?_⟩; refine ⟨r, .inr ?_⟩] <;>
    · simp only [compose_hi, compose_lo]; nlinarith [B.width_pos r]

/-- Open containment of a point `v : Fin K → I` inside a `LittleBox K`. -/
def LittleBox.contains {K : ℕ} (B : LittleBox K) (v : Fin K → unitInterval) : Prop :=
  ∀ r, B.lo r < (v r : ℝ) ∧ (v r : ℝ) < B.hi r

/-- Definitional unfolding lemma for `LittleBox.contains`. -/
theorem LittleBox.contains_iff {K : ℕ} (B : LittleBox K) (v : Fin K → unitInterval) :
    B.contains v ↔ ∀ r, B.lo r < (v r : ℝ) ∧ (v r : ℝ) < B.hi r := Iff.rfl

/-- Strictly disjoint little boxes cannot openly contain the same point. -/
theorem LittleBox.not_contains_of_disjoint {K : ℕ} {B₁ B₂ : LittleBox K} (h : B₁.Disjoint B₂)
    {v : Fin K → unitInterval} (h₁ : B₁.contains v) (h₂ : B₂.contains v) : False := by
  rcases h with ⟨r, hlt | hlt⟩
  · linarith [(h₁ r).2, (h₂ r).1]
  · linarith [(h₂ r).2, (h₁ r).1]

/-- Clamped affine rescaling `I^K → I^K` collapsing the complement of `B` onto `∂(I^K)`. -/
def LittleBox.rescale {K : ℕ} (B : LittleBox K) (v : Fin K → unitInterval) : Fin K → unitInterval :=
  fun r ↦ Set.projIcc 0 1 zero_le_one (((v r : ℝ) - B.lo r) / (B.hi r - B.lo r))

/-- Coordinate evaluation of `LittleBox.rescale`. -/
theorem LittleBox.rescale_apply {K : ℕ} (B : LittleBox K) (v : Fin K → unitInterval)
    (r : Fin K) :
    B.rescale v r = Set.projIcc 0 1 zero_le_one (((v r : ℝ) - B.lo r) / (B.hi r - B.lo r)) := by
  rfl

/-- Continuity of `LittleBox.rescale`. -/
@[continuity, fun_prop]
theorem LittleBox.continuous_rescale {K : ℕ} (B : LittleBox K) : Continuous B.rescale :=
  continuous_pi fun r ↦ continuous_projIcc.comp
    (((continuous_subtype_val.comp (continuous_apply r)).sub continuous_const).div_const _)

/-- If `(v r : ℝ) ≤ B.lo r`, then `B.rescale v r = 0`. -/
theorem LittleBox.rescale_eq_zero_of_le_lo {K : ℕ} (B : LittleBox K)
    {v : Fin K → unitInterval} {r : Fin K} (hr : (v r : ℝ) ≤ B.lo r) : B.rescale v r = 0 := by
  rw [LittleBox.rescale_apply, projIcc_eq_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (B.width_pos r).le

/-- If `B.hi r ≤ (v r : ℝ)`, then `B.rescale v r = 1`. -/
theorem LittleBox.rescale_eq_one_of_hi_le {K : ℕ} (B : LittleBox K)
    {v : Fin K → unitInterval} {r : Fin K} (hr : B.hi r ≤ (v r : ℝ)) : B.rescale v r = 1 := by
  rw [LittleBox.rescale_apply, projIcc_eq_one, le_div_iff₀ (B.width_pos r), one_mul]; linarith

/-- Any point outside `B` maps under `B.rescale` to a boundary face of `I^K`. -/
theorem LittleBox.rescale_eq_zero_or_one_of_not_contains {K : ℕ} {B : LittleBox K}
    {v : Fin K → unitInterval} (hv : ¬ B.contains v) :
    ∃ r : Fin K, B.rescale v r = 0 ∨ B.rescale v r = 1 := by
  rw [LittleBox.contains_iff, not_forall] at hv; rcases hv with ⟨r, hr⟩
  rw [not_and_or, not_lt, not_lt] at hr
  exact hr.elim (fun h ↦ ⟨r, .inl (B.rescale_eq_zero_of_le_lo h)⟩)
    (fun h ↦ ⟨r, .inr (B.rescale_eq_one_of_hi_le h)⟩)

/-- Open containment in `B₁.compose B₂` agrees with open containment of `B₁.rescale v` in `B₂`. -/
theorem LittleBox.contains_compose_iff {K : ℕ} (B₁ B₂ : LittleBox K) (v : Fin K → unitInterval) :
    (B₁.compose B₂).contains v ↔ B₂.contains (B₁.rescale v) := by
  simp only [contains_iff, compose_lo, compose_hi, rescale_apply]
  refine forall_congr' fun r ↦ ?_
  have hw₁ := B₁.width_pos r; have h02 := B₂.lo_pos r; have h21 := B₂.hi_lt_one r
  set x : ℝ := ((v r : ℝ) - B₁.lo r) / (B₁.hi r - B₁.lo r)
  rw [show (v r : ℝ) = B₁.lo r + (B₁.hi r - B₁.lo r) * x from by
    dsimp [x]; field_simp [hw₁.ne']; ring]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [Set.projIcc_of_le_left zero_le_one hx0]
    exact ⟨fun h ↦ absurd h.1 (by nlinarith), fun h ↦ absurd h.1 (by linarith)⟩
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [Set.projIcc_of_right_le zero_le_one hx1]
      exact ⟨fun h ↦ absurd h.2 (by nlinarith), fun h ↦ absurd h.2 (by linarith)⟩
    · rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]
      exact ⟨fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩,
        fun h ↦ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩

/-- Compatibility of `LittleBox.rescale` with `LittleBox.compose` for all `v : Fin K → I`. -/
theorem LittleBox.rescale_compose {K : ℕ} (B₁ B₂ : LittleBox K) (v : Fin K → unitInterval) :
    (B₁.compose B₂).rescale v = B₂.rescale (B₁.rescale v) := by
  ext r; simp only [rescale_apply, compose_lo, compose_hi]
  have hw₁ := B₁.width_pos r; have hw₂ := B₂.width_pos r
  have h02 := B₂.lo_pos r; have h21 := B₂.hi_lt_one r
  set x : ℝ := ((v r : ℝ) - B₁.lo r) / (B₁.hi r - B₁.lo r)
  have hx : (v r : ℝ) = B₁.lo r + (B₁.hi r - B₁.lo r) * x := by
    dsimp [x]; field_simp [hw₁.ne']; ring
  rw [show (B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.hi r) -
      (B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.lo r) = (B₁.hi r - B₁.lo r) * (B₂.hi r - B₂.lo r)
    from by ring, show ((v r : ℝ) - (B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.lo r)) /
      ((B₁.hi r - B₁.lo r) * (B₂.hi r - B₂.lo r)) = (x - B₂.lo r) / (B₂.hi r - B₂.lo r)
    from by rw [hx]; field_simp [hw₁.ne', hw₂.ne']; ring]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hw₂.le),
      Set.projIcc_of_le_left zero_le_one hx0, Set.projIcc_of_le_left zero_le_one
        (div_nonpos_of_nonpos_of_nonneg (by dsimp; linarith) hw₂.le)]
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [Set.projIcc_of_right_le zero_le_one (by rw [le_div_iff₀ hw₂]; linarith),
        Set.projIcc_of_right_le zero_le_one (by
          rw [Set.projIcc_of_right_le zero_le_one hx1, le_div_iff₀ hw₂]; dsimp; linarith)]
    · rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]

/-- Canonical pairwise disjoint family of little `K`-boxes indexed by a finite type when
`1 ≤ K`. -/
def baseBoxFamily {K : ℕ} (_hK : 1 ≤ K) {A : Type*} [Finite A] : A → LittleBox K :=
  let _ : Fintype A := Fintype.ofFinite A
  let e := Fintype.equivFin A; let N : ℕ := Fintype.card A
  fun a ↦
    { lo := fun _ ↦ ((e a : ℕ) + (1 / 4 : ℝ)) / (N + 1)
      hi := fun _ ↦ ((e a : ℕ) + (3 / 4 : ℝ)) / (N + 1)
      lo_pos := fun _ ↦ by positivity
      lo_lt_hi := fun _ ↦ by rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith
      hi_lt_one := fun _ ↦ by
        have : ((e a : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (e a).isLt
        rw [div_lt_one (by positivity)]; linarith }

/-- Distinct elements of `A` map to strictly disjoint boxes under `baseBoxFamily`. -/
theorem baseBoxFamily_disjoint {K : ℕ} (hK : 1 ≤ K) {A : Type*} [Finite A]
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) : (baseBoxFamily hK a₁).Disjoint (baseBoxFamily hK a₂) := by
  let _ : Fintype A := Fintype.ofFinite A; let e := Fintype.equivFin A
  have hne' : (e a₁ : ℕ) ≠ (e a₂ : ℕ) := fun h ↦ hne (e.injective (Fin.ext h))
  let r₀ : Fin K := ⟨0, hK⟩; have hden : (0 : ℝ) < (Fintype.card A : ℝ) + 1 := by positivity
  dsimp only [baseBoxFamily, LittleBox.Disjoint]
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt <;> [refine ⟨r₀, .inl ?_⟩; refine ⟨r₀, .inr ?_⟩]
  · rw [div_lt_div_iff_of_pos_right hden]
    linarith [show ((e a₁ : ℕ) : ℝ) + 1 ≤ (e a₂ : ℕ) from by exact_mod_cast hlt]
  · rw [div_lt_div_iff_of_pos_right hden]
    linarith [show ((e a₂ : ℕ) : ℝ) + 1 ≤ (e a₁ : ℕ) from by exact_mod_cast hgt]

/-! ### 2. Unit Cube, Faces, Boundary, and Facewise Lipschitz Criterion -/

/-- The closed `r`-cube `[0, 1]^r ⊆ Fin r → ℝ`. -/
def unitCubeSet (r : ℕ) : Set (Fin r → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Membership characterization of `unitCubeSet r`. -/
theorem mem_unitCubeSet_iff {r : ℕ} {t : Fin r → ℝ} :
    t ∈ unitCubeSet r ↔ ∀ j, t j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitCubeSet, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Compactness of `unitCubeSet r`. -/
theorem isCompact_unitCubeSet (r : ℕ) : IsCompact (unitCubeSet r) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Closedness of `unitCubeSet r`. -/
theorem isClosed_unitCubeSet (r : ℕ) : IsClosed (unitCubeSet r) :=
  (isCompact_unitCubeSet r).isClosed

/-- Codimension-`1` face `{t ∈ [0, 1]^r | t j = b}` of the `r`-cube. -/
def cubeFace (r : ℕ) (j : Fin r) (b : ℝ) : Set (Fin r → ℝ) := {t ∈ unitCubeSet r | t j = b}

/-- Membership characterization of `cubeFace`. -/
theorem mem_cubeFace_iff {r : ℕ} {j : Fin r} {b : ℝ} {t : Fin r → ℝ} :
    t ∈ cubeFace r j b ↔ t ∈ unitCubeSet r ∧ t j = b := by rfl

/-- Topological boundary `∂([0, 1]^r) = {t ∈ [0, 1]^r | ∃ j, t j = 0 ∨ t j = 1}`. -/
def cubeBoundarySet (r : ℕ) : Set (Fin r → ℝ) := {t ∈ unitCubeSet r | ∃ j, t j = 0 ∨ t j = 1}

/-- Membership characterization of `cubeBoundarySet`. -/
theorem mem_cubeBoundarySet_iff {r : ℕ} {t : Fin r → ℝ} :
    t ∈ cubeBoundarySet r ↔ t ∈ unitCubeSet r ∧ ∃ j, t j = 0 ∨ t j = 1 := by rfl

/-- Inclusion `cubeBoundarySet r ⊆ unitCubeSet r`. -/
theorem cubeBoundarySet_subset_unitCubeSet (r : ℕ) : cubeBoundarySet r ⊆ unitCubeSet r :=
  fun _ ht ↦ ht.1

/-- Inclusion of each face `cubeFace r j b` (`b = 0` or `b = 1`) in `cubeBoundarySet r`. -/
theorem cubeFace_subset_cubeBoundarySet {r : ℕ} {j : Fin r} {b : ℝ} (hb : b = 0 ∨ b = 1) :
    cubeFace r j b ⊆ cubeBoundarySet r := fun _ ht ↦ ⟨ht.1, j, ht.2 ▸ hb⟩

/-- Closedness of `cubeBoundarySet r`. -/
theorem isClosed_cubeBoundarySet (r : ℕ) : IsClosed (cubeBoundarySet r) := by
  have hface (b : ℝ) (j : Fin r) : IsClosed (cubeFace r j b) :=
    (isClosed_unitCubeSet r).inter (isClosed_eq (continuous_apply j) continuous_const)
  rw [show cubeBoundarySet r = ⋃ j : Fin r, (cubeFace r j 0 ∪ cubeFace r j 1) from by
    ext t; simp only [mem_cubeBoundarySet_iff, mem_iUnion, mem_union, mem_cubeFace_iff]
    exact ⟨fun ⟨ht, j, h⟩ ↦ ⟨j, h.elim (.inl ⟨ht, ·⟩) (.inr ⟨ht, ·⟩)⟩,
      fun ⟨j, h⟩ ↦ h.elim (fun ⟨ht, h⟩ ↦ ⟨ht, j, .inl h⟩) (fun ⟨ht, h⟩ ↦ ⟨ht, j, .inr h⟩)⟩]
  exact isClosed_iUnion_of_finite fun j ↦ (hface 0 j).union (hface 1 j)

/-- Compactness of `cubeBoundarySet r`. -/
theorem isCompact_cubeBoundarySet (r : ℕ) : IsCompact (cubeBoundarySet r) :=
  (isCompact_unitCubeSet r).of_isClosed_subset (isClosed_cubeBoundarySet r)
    (cubeBoundarySet_subset_unitCubeSet r)

/-- Any map bounded by `M` on `cubeBoundarySet r` and `L_face`-Lipschitz on every codimension-`1`
face `cubeFace r j b` (`b ∈ {0, 1}`) is globally Lipschitz on `cubeBoundarySet r` with constant
`max (2 * L_face) (Real.toNNReal M)`. -/
theorem lipschitzOnWith_cubeBoundary_of_faces {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin r → ℝ) → E} {M : ℝ} {L_face : ℝ≥0}
    (hbound : ∀ x ∈ cubeBoundarySet r, ∀ y ∈ cubeBoundarySet r, ‖f x - f y‖ ≤ M)
    (hface : ∀ (j : Fin r) (b : ℝ), b ∈ ({0, 1} : Set ℝ) →
      LipschitzOnWith L_face f (cubeFace r j b)) :
    LipschitzOnWith (max (2 * L_face) (Real.toNNReal M)) f (cubeBoundarySet r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rcases hx with ⟨hx_cube, i, hxi⟩; rcases hy with ⟨hy_cube, j, hyj⟩
  by_cases hij : i = j
  · subst hij; by_cases hxy : x i = y i
    · have h1 := (hface i (x i) (by simpa using hxi)).dist_le_mul x ⟨hx_cube, rfl⟩ y
        ⟨hy_cube, hxy.symm⟩
      push_cast; exact h1.trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (by linarith [L_face.coe_nonneg])) dist_nonneg)
    · have hcoord : dist (x i) (y i) = 1 := by
        rcases hxi with h0 | h1 <;> rcases hyj with k0 | k1 <;> simp_all [Real.dist_eq]
      have hbd : dist (f x) (f y) ≤ (Real.toNNReal M : ℝ) := by
        rw [dist_eq_norm]
        exact (hbound x ⟨hx_cube, i, hxi⟩ y ⟨hy_cube, i, hyj⟩).trans (Real.le_coe_toNNReal M)
      push_cast; exact (hbd.trans (le_mul_of_one_le_right (by positivity)
        (hcoord ▸ dist_le_pi_dist x y i))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · let z := Function.update x j (y j)
    have hz_cube : z ∈ unitCubeSet r := fun k ↦ by
      by_cases hkj : k = j <;> simp [z, hkj, hx_cube k, hy_cube j]
    have hxz : dist x z ≤ dist x y := (dist_pi_le_iff dist_nonneg).2 fun k ↦ by
      by_cases hkj : k = j <;> simp [z, hkj, dist_nonneg]; simpa [hkj] using dist_le_pi_dist x y k
    have hzy : dist z y ≤ dist x y := (dist_pi_le_iff dist_nonneg).2 fun k ↦ by
      by_cases hkj : k = j <;> simp [z, hkj, dist_nonneg]; simpa [hkj] using dist_le_pi_dist x y k
    have h1 := (hface i (x i) (by simpa using hxi)).dist_le_mul x ⟨hx_cube, rfl⟩ z
      ⟨hz_cube, by simp [z, hij]⟩
    have h2 := (hface j (y j) (by simpa using hyj)).dist_le_mul z ⟨hz_cube, by simp [z]⟩ y
      ⟨hy_cube, rfl⟩
    push_cast; exact ((dist_triangle (f x) (f z) (f y)).trans
      (by nlinarith [L_face.coe_nonneg])).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      dist_nonneg)

/-- Non-vacuity witness instantiating `LittleBox.compose_assoc`, `LittleBox.contains`,
and `LittleBox.rescale_compose` on concrete unequal boxes in `(0, 1)^2`. -/
private theorem littleBox_compose_assoc_witness :
    ∃ (B₁ B₂ B₃ : LittleBox 2) (v : Fin 2 → unitInterval),
      (B₁.compose B₂).compose B₃ = B₁.compose (B₂.compose B₃) ∧
      (B₁.compose B₂).contains v ∧ (B₁.compose B₂).rescale v = B₂.rescale (B₁.rescale v) := by
  let B₁ : LittleBox 2 := ⟨![1 / 8, 1 / 4], ![7 / 8, 3 / 4], fun r ↦ by fin_cases r <;> norm_num,
    fun r ↦ by fin_cases r <;> norm_num, fun r ↦ by fin_cases r <;> norm_num⟩
  let B₂ : LittleBox 2 := ⟨![1 / 4, 1 / 3], ![3 / 4, 2 / 3], fun r ↦ by fin_cases r <;> norm_num,
    fun r ↦ by fin_cases r <;> norm_num, fun r ↦ by fin_cases r <;> norm_num⟩
  let B₃ : LittleBox 2 := ⟨![1 / 5, 2 / 5], ![4 / 5, 3 / 5], fun r ↦ by fin_cases r <;> norm_num,
    fun r ↦ by fin_cases r <;> norm_num, fun r ↦ by fin_cases r <;> norm_num⟩
  let v : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨B₁, B₂, B₃, v, LittleBox.compose_assoc B₁ B₂ B₃, ?_, LittleBox.rescale_compose B₁ B₂ v⟩
  intro r; fin_cases r <;> simp [B₁, B₂, v] <;> norm_num

end PaperLib.KhovanovHomotopy

end
