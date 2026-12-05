module

public import PaperLib.Topology.Connected.Continuum
public import Mathlib.Analysis.Convex.Basic

import PaperLib.Topology.FixedPoint.AcuteAngleZero

/-!
# Planar Unit-Square Separation, Oriented Rectangles, and Subinterval Extraction

This module develops planar separation and fixed-point infrastructure under standard Lean axioms on
the unit square $[0, 1]^2 \subseteq \mathbb{R} \times \mathbb{R}$ and on homeomorphically embedded
*oriented rectangles*, together with continuous subinterval extraction lemmas on `unitInterval`:

1. **Unit square and boundary sides**: `planarUnitSquare`, `unitSquareLeft`, `unitSquareRight`,
   `unitSquareBottom`, `unitSquareTop`, `unitSquareSides`, and `unitSquareSwap`.
2. **Oriented rectangles**: `OrientedRectangle`, opposite-side API (`leftSide`, `rightSide`,
   `bottomSide`, `topSide`, `sides`), continuum properties, and `OrientedRectangle.reorient`.
3. **Poincaré–Miranda on `[0, 1]²`**: `exists_zero_poincare_miranda_unitSquare` from
   `exists_zero_poincare_miranda_unitCube`.
4. **Path-avoidance separation and fixed-point crossing**:
   `exists_isContinuum_inter_bottom_top_of_forall_path_inter`,
   `exists_fixedPt_of_stretches_unitSquare`, and `exists_fixedPt_of_stretches_orientedRectangle`.
5. **Scalar/angular subinterval extraction**: `exists_Icc_mapsTo_Icc_endpoints` and
   `exists_disjoint_Icc_mapsTo_Icc`.
6. **Witnesses**: `parabolicOrientedRectangle`, `not_convex_parabolicOrientedRectangle_base`,
   `exists_fixedPt_stretches_unitSquare_witness`, `exists_path_avoiding_horizontal_gap_witness`,
   and `exists_disjoint_Icc_mapsTo_Icc_witness`.

## Main declarations

- `TopologicalSpace.planarUnitSquare`, `TopologicalSpace.unitSquareLeft`,
  `TopologicalSpace.unitSquareRight`, `TopologicalSpace.unitSquareBottom`,
  `TopologicalSpace.unitSquareTop`, `TopologicalSpace.unitSquareSides`,
  `TopologicalSpace.unitSquareSwap`
- `TopologicalSpace.OrientedRectangle`, `TopologicalSpace.OrientedRectangle.leftSide`,
  `TopologicalSpace.OrientedRectangle.rightSide`, `TopologicalSpace.OrientedRectangle.bottomSide`,
  `TopologicalSpace.OrientedRectangle.topSide`, `TopologicalSpace.OrientedRectangle.sides`,
  `TopologicalSpace.OrientedRectangle.reorient`, `TopologicalSpace.unitSquareRectangle`
- `TopologicalSpace.exists_zero_poincare_miranda_unitSquare`
- `TopologicalSpace.exists_isContinuum_inter_bottom_top_of_forall_path_inter`
- `TopologicalSpace.exists_fixedPt_of_stretches_unitSquare`,
  `TopologicalSpace.exists_fixedPt_of_stretches_orientedRectangle`
- `TopologicalSpace.exists_Icc_mapsTo_Icc_endpoints`,
  `TopologicalSpace.exists_disjoint_Icc_mapsTo_Icc`
- `TopologicalSpace.parabolicOrientedRectangle`,
  `TopologicalSpace.not_convex_parabolicOrientedRectangle_base`,
  `TopologicalSpace.exists_fixedPt_stretches_unitSquare_witness`,
  `TopologicalSpace.exists_path_avoiding_horizontal_gap_witness`,
  `TopologicalSpace.exists_disjoint_Icc_mapsTo_Icc_witness`
-/

@[expose] public section

namespace TopologicalSpace

open Set

section UnitSquare

/-- The closed unit square $[0, 1] \times [0, 1]$ in $\mathbb{R} \times \mathbb{R}$. -/
def planarUnitSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma planarUnitSquare_def : planarUnitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
lemma mem_planarUnitSquare_iff {p : ℝ × ℝ} :
    p ∈ planarUnitSquare ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [planarUnitSquare, mem_prod, mem_Icc, and_assoc]

/-- The unit square `planarUnitSquare` is compact. -/
lemma isCompact_planarUnitSquare : IsCompact planarUnitSquare := isCompact_Icc.prod isCompact_Icc

/-- The unit square `planarUnitSquare` is closed. -/
lemma isClosed_unitSquare : IsClosed planarUnitSquare := isCompact_planarUnitSquare.isClosed

/-- The unit square `planarUnitSquare` is connected. -/
lemma isConnected_unitSquare : IsConnected planarUnitSquare :=
  (isConnected_Icc zero_le_one).prod (isConnected_Icc zero_le_one)

/-- The unit square `planarUnitSquare` is convex. -/
lemma convex_unitSquare : Convex ℝ planarUnitSquare :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

/-- The unit square `planarUnitSquare` is nonempty. -/
lemma unitSquare_nonempty : planarUnitSquare.Nonempty := isConnected_unitSquare.nonempty

/-- The left vertical side $\{0\} \times [0, 1]$ of `planarUnitSquare`. -/
def unitSquareLeft : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1

/-- The right vertical side $\{1\} \times [0, 1]$ of `planarUnitSquare`. -/
def unitSquareRight : Set (ℝ × ℝ) := {(1 : ℝ)} ×ˢ Icc (0 : ℝ) 1

/-- The bottom horizontal side $[0, 1] \times \{0\}$ of `planarUnitSquare`. -/
def unitSquareBottom : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}

/-- The top horizontal side $[0, 1] \times \{1\}$ of `planarUnitSquare`. -/
def unitSquareTop : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}

/-- The union of the left and right vertical sides of `planarUnitSquare`. -/
def unitSquareSides : Set (ℝ × ℝ) := unitSquareLeft ∪ unitSquareRight

lemma unitSquareLeft_def : unitSquareLeft = {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 := rfl

lemma unitSquareRight_def : unitSquareRight = {(1 : ℝ)} ×ˢ Icc (0 : ℝ) 1 := rfl

lemma unitSquareBottom_def : unitSquareBottom = Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := rfl

lemma unitSquareTop_def : unitSquareTop = Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} := rfl

lemma unitSquareSides_def : unitSquareSides = unitSquareLeft ∪ unitSquareRight := rfl

@[simp, grind =]
lemma mem_unitSquareLeft_iff {p : ℝ × ℝ} : p ∈ unitSquareLeft ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [unitSquareLeft, mem_prod, mem_singleton_iff, mem_Icc]

@[simp, grind =]
lemma mem_unitSquareRight_iff {p : ℝ × ℝ} : p ∈ unitSquareRight ↔ p.1 = 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp only [unitSquareRight, mem_prod, mem_singleton_iff, mem_Icc]

@[simp, grind =]
lemma mem_unitSquareBottom_iff {p : ℝ × ℝ} :
    p ∈ unitSquareBottom ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0 := by
  simp only [unitSquareBottom, mem_prod, mem_Icc, mem_singleton_iff, and_assoc]

@[simp, grind =]
lemma mem_unitSquareTop_iff {p : ℝ × ℝ} : p ∈ unitSquareTop ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 1 := by
  simp only [unitSquareTop, mem_prod, mem_Icc, mem_singleton_iff, and_assoc]

@[simp, grind =]
lemma mem_unitSquareSides_iff {p : ℝ × ℝ} :
    p ∈ unitSquareSides ↔ p ∈ unitSquareLeft ∨ p ∈ unitSquareRight := Iff.rfl

lemma unitSquareLeft_subset : unitSquareLeft ⊆ planarUnitSquare := fun _ hp ↦
  let h := mem_unitSquareLeft_iff.mp hp
  mem_planarUnitSquare_iff.mpr ⟨h.1.ge, h.1.le.trans zero_le_one, h.2⟩

lemma unitSquareRight_subset : unitSquareRight ⊆ planarUnitSquare := fun _ hp ↦
  let h := mem_unitSquareRight_iff.mp hp
  mem_planarUnitSquare_iff.mpr ⟨zero_le_one.trans h.1.ge, h.1.le, h.2⟩

lemma unitSquareBottom_subset : unitSquareBottom ⊆ planarUnitSquare := fun _ hp ↦
  let h := mem_unitSquareBottom_iff.mp hp
  mem_planarUnitSquare_iff.mpr ⟨h.1, h.2.1, h.2.2.ge, h.2.2.le.trans zero_le_one⟩

lemma unitSquareTop_subset : unitSquareTop ⊆ planarUnitSquare := fun _ hp ↦
  let h := mem_unitSquareTop_iff.mp hp
  mem_planarUnitSquare_iff.mpr ⟨h.1, h.2.1, zero_le_one.trans h.2.2.ge, h.2.2.le⟩

lemma unitSquareSides_subset : unitSquareSides ⊆ planarUnitSquare :=
  union_subset unitSquareLeft_subset unitSquareRight_subset

lemma disjoint_unitSquareLeft_unitSquareRight : Disjoint unitSquareLeft unitSquareRight :=
  disjoint_left.mpr fun _ hL hR ↦
    zero_ne_one ((mem_unitSquareLeft_iff.mp hL).1.symm.trans (mem_unitSquareRight_iff.mp hR).1)

lemma disjoint_unitSquareBottom_unitSquareTop : Disjoint unitSquareBottom unitSquareTop :=
  disjoint_left.mpr fun _ hB hT ↦
    zero_ne_one ((mem_unitSquareBottom_iff.mp hB).2.2.symm.trans (mem_unitSquareTop_iff.mp hT).2.2)

lemma isCompact_unitSquareLeft : IsCompact unitSquareLeft :=
  isCompact_singleton.prod isCompact_Icc

lemma isCompact_unitSquareRight : IsCompact unitSquareRight :=
  isCompact_singleton.prod isCompact_Icc

lemma isCompact_unitSquareBottom : IsCompact unitSquareBottom :=
  isCompact_Icc.prod isCompact_singleton

lemma isCompact_unitSquareTop : IsCompact unitSquareTop :=
  isCompact_Icc.prod isCompact_singleton

lemma isCompact_unitSquareSides : IsCompact unitSquareSides :=
  isCompact_unitSquareLeft.union isCompact_unitSquareRight

lemma isClosed_unitSquareLeft : IsClosed unitSquareLeft := isCompact_unitSquareLeft.isClosed

lemma isClosed_unitSquareRight : IsClosed unitSquareRight := isCompact_unitSquareRight.isClosed

lemma isClosed_unitSquareBottom : IsClosed unitSquareBottom := isCompact_unitSquareBottom.isClosed

lemma isClosed_unitSquareTop : IsClosed unitSquareTop := isCompact_unitSquareTop.isClosed

lemma isClosed_unitSquareSides : IsClosed unitSquareSides := isCompact_unitSquareSides.isClosed

lemma isConnected_unitSquareLeft : IsConnected unitSquareLeft :=
  isConnected_singleton.prod (isConnected_Icc zero_le_one)

lemma isConnected_unitSquareRight : IsConnected unitSquareRight :=
  isConnected_singleton.prod (isConnected_Icc zero_le_one)

lemma isConnected_unitSquareBottom : IsConnected unitSquareBottom :=
  (isConnected_Icc zero_le_one).prod isConnected_singleton

lemma isConnected_unitSquareTop : IsConnected unitSquareTop :=
  (isConnected_Icc zero_le_one).prod isConnected_singleton

lemma unitSquareLeft_nonempty : unitSquareLeft.Nonempty := isConnected_unitSquareLeft.nonempty

lemma unitSquareRight_nonempty : unitSquareRight.Nonempty := isConnected_unitSquareRight.nonempty

lemma unitSquareBottom_nonempty : unitSquareBottom.Nonempty := isConnected_unitSquareBottom.nonempty

lemma unitSquareTop_nonempty : unitSquareTop.Nonempty := isConnected_unitSquareTop.nonempty

/-- The coordinate-swap self-homeomorphism $(x, y) \mapsto (y, x)$ on `planarUnitSquare`. -/
def unitSquareSwap : planarUnitSquare ≃ₜ planarUnitSquare where
  toFun p := ⟨(p.1.2, p.1.1),
    let h := mem_planarUnitSquare_iff.mp p.2
    mem_planarUnitSquare_iff.mpr ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩⟩
  invFun p := ⟨(p.1.2, p.1.1),
    let h := mem_planarUnitSquare_iff.mp p.2
    mem_planarUnitSquare_iff.mpr ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  continuous_toFun :=
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _

@[simp, grind =]
lemma unitSquareSwap_apply (p : planarUnitSquare) :
    (unitSquareSwap p : ℝ × ℝ) = ((p : ℝ × ℝ).2, (p : ℝ × ℝ).1) := rfl

@[simp, grind =]
lemma unitSquareSwap_symm_apply (p : planarUnitSquare) :
    (unitSquareSwap.symm p : ℝ × ℝ) = ((p : ℝ × ℝ).2, (p : ℝ × ℝ).1) := rfl

end UnitSquare

section OrientedRectangles

/-- An *oriented rectangle* in the plane $\mathbb{R} \times \mathbb{R}$ is a subset `base`
equipped with a parametrizing homeomorphism `homeo : planarUnitSquare ≃ₜ base` from the closed unit
square $[0, 1]^2$. -/
structure OrientedRectangle where
  /-- The underlying planar subset of the oriented rectangle. -/
  base : Set (ℝ × ℝ)
  /-- The parametrizing homeomorphism from `planarUnitSquare` onto `base`. -/
  homeo : planarUnitSquare ≃ₜ base

namespace OrientedRectangle

/-- The image of `unitSquareLeft` under `R.homeo`. -/
def leftSide (R : OrientedRectangle) : Set (ℝ × ℝ) :=
  (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareLeft)

/-- The image of `unitSquareRight` under `R.homeo`. -/
def rightSide (R : OrientedRectangle) : Set (ℝ × ℝ) :=
  (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareRight)

/-- The image of `unitSquareBottom` under `R.homeo`. -/
def bottomSide (R : OrientedRectangle) : Set (ℝ × ℝ) :=
  (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareBottom)

/-- The image of `unitSquareTop` under `R.homeo`. -/
def topSide (R : OrientedRectangle) : Set (ℝ × ℝ) :=
  (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareTop)

/-- The union of the left and right sides of an oriented rectangle `R`. -/
def sides (R : OrientedRectangle) : Set (ℝ × ℝ) := R.leftSide ∪ R.rightSide

lemma leftSide_def (R : OrientedRectangle) : R.leftSide =
    (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareLeft) := rfl

lemma rightSide_def (R : OrientedRectangle) : R.rightSide =
    (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareRight) := rfl

lemma bottomSide_def (R : OrientedRectangle) : R.bottomSide =
    (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareBottom) := rfl

lemma topSide_def (R : OrientedRectangle) : R.topSide =
    (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' unitSquareTop) := rfl

lemma sides_def (R : OrientedRectangle) : R.sides = R.leftSide ∪ R.rightSide := rfl

private lemma mem_side_image_iff (R : OrientedRectangle) (S : Set (ℝ × ℝ)) {q : ℝ × ℝ} :
    q ∈ (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' S) ↔
      ∃ hq : q ∈ R.base, (R.homeo.symm ⟨q, hq⟩ : ℝ × ℝ) ∈ S := by
  constructor
  · rintro ⟨p, hpS, rfl⟩; exact ⟨(R.homeo p).2, by simpa using hpS⟩
  · rintro ⟨hq, hS⟩; exact ⟨R.homeo.symm ⟨q, hq⟩, hS, by simp⟩

@[simp, grind =]
lemma mem_leftSide_iff (R : OrientedRectangle) {q : ℝ × ℝ} :
    q ∈ R.leftSide ↔ ∃ hq : q ∈ R.base, (R.homeo.symm ⟨q, hq⟩ : ℝ × ℝ) ∈ unitSquareLeft :=
  mem_side_image_iff R unitSquareLeft

@[simp, grind =]
lemma mem_rightSide_iff (R : OrientedRectangle) {q : ℝ × ℝ} :
    q ∈ R.rightSide ↔ ∃ hq : q ∈ R.base, (R.homeo.symm ⟨q, hq⟩ : ℝ × ℝ) ∈ unitSquareRight :=
  mem_side_image_iff R unitSquareRight

@[simp, grind =]
lemma mem_bottomSide_iff (R : OrientedRectangle) {q : ℝ × ℝ} :
    q ∈ R.bottomSide ↔ ∃ hq : q ∈ R.base, (R.homeo.symm ⟨q, hq⟩ : ℝ × ℝ) ∈ unitSquareBottom :=
  mem_side_image_iff R unitSquareBottom

@[simp, grind =]
lemma mem_topSide_iff (R : OrientedRectangle) {q : ℝ × ℝ} :
    q ∈ R.topSide ↔ ∃ hq : q ∈ R.base, (R.homeo.symm ⟨q, hq⟩ : ℝ × ℝ) ∈ unitSquareTop :=
  mem_side_image_iff R unitSquareTop

@[simp, grind =]
lemma mem_sides_iff (R : OrientedRectangle) {q : ℝ × ℝ} :
    q ∈ R.sides ↔ q ∈ R.leftSide ∨ q ∈ R.rightSide := Iff.rfl

private lemma side_image_subset (R : OrientedRectangle) (S : Set (ℝ × ℝ)) :
    (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' S) ⊆ R.base := by
  rintro _ ⟨p, -, rfl⟩; exact (R.homeo p).2

lemma leftSide_subset (R : OrientedRectangle) : R.leftSide ⊆ R.base :=
  side_image_subset R _

lemma rightSide_subset (R : OrientedRectangle) : R.rightSide ⊆ R.base :=
  side_image_subset R _

lemma bottomSide_subset (R : OrientedRectangle) : R.bottomSide ⊆ R.base :=
  side_image_subset R _

lemma topSide_subset (R : OrientedRectangle) : R.topSide ⊆ R.base :=
  side_image_subset R _

lemma sides_subset (R : OrientedRectangle) : R.sides ⊆ R.base :=
  union_subset R.leftSide_subset R.rightSide_subset

lemma disjoint_leftSide_rightSide (R : OrientedRectangle) : Disjoint R.leftSide R.rightSide :=
  disjoint_left.mpr fun _ hL hR ↦
    let ⟨_, hL'⟩ := R.mem_leftSide_iff.mp hL
    let ⟨_, hR'⟩ := R.mem_rightSide_iff.mp hR
    disjoint_left.mp disjoint_unitSquareLeft_unitSquareRight hL' hR'

lemma disjoint_bottomSide_topSide (R : OrientedRectangle) : Disjoint R.bottomSide R.topSide :=
  disjoint_left.mpr fun _ hB hT ↦
    let ⟨_, hB'⟩ := R.mem_bottomSide_iff.mp hB
    let ⟨_, hT'⟩ := R.mem_topSide_iff.mp hT
    disjoint_left.mp disjoint_unitSquareBottom_unitSquareTop hB' hT'

private lemma continuous_toAmbient (R : OrientedRectangle) :
    Continuous (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) :=
  continuous_subtype_val.comp R.homeo.continuous

private lemma range_toAmbient (R : OrientedRectangle) :
    range (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) = R.base := by
  ext q
  exact ⟨by rintro ⟨p, rfl⟩; exact (R.homeo p).2, fun hq ↦ ⟨R.homeo.symm ⟨q, hq⟩, by simp⟩⟩

private lemma compactSpace_unitSquare : CompactSpace planarUnitSquare :=
  isCompact_iff_compactSpace.mp isCompact_planarUnitSquare

/-- The underlying set `R.base` of an oriented rectangle is nonempty. -/
lemma nonempty_base (R : OrientedRectangle) : R.base.Nonempty :=
  let ⟨p, hp⟩ := unitSquare_nonempty
  ⟨(R.homeo ⟨p, hp⟩ : ℝ × ℝ), (R.homeo ⟨p, hp⟩).2⟩

/-- The underlying set `R.base` of an oriented rectangle is compact. -/
lemma isCompact (R : OrientedRectangle) : IsCompact R.base := by
  have : CompactSpace planarUnitSquare := compactSpace_unitSquare
  rw [← R.range_toAmbient, ← image_univ]
  exact isCompact_univ.image R.continuous_toAmbient

/-- The underlying set `R.base` of an oriented rectangle is closed. -/
lemma isClosed (R : OrientedRectangle) : IsClosed R.base := R.isCompact.isClosed

/-- The underlying set `R.base` of an oriented rectangle is connected. -/
lemma isConnected (R : OrientedRectangle) : IsConnected R.base := by
  have : ConnectedSpace planarUnitSquare := isConnected_iff_connectedSpace.mp isConnected_unitSquare
  rw [← R.range_toAmbient, ← image_univ]
  exact isConnected_univ.image _ R.continuous_toAmbient.continuousOn

/-- The underlying set `R.base` of an oriented rectangle is a continuum (`IsContinuum`). -/
lemma isContinuum (R : OrientedRectangle) : IsContinuum R.base :=
  ⟨R.nonempty_base, R.isCompact, R.isConnected⟩

private lemma isCompact_side_image (R : OrientedRectangle) {S : Set (ℝ × ℝ)} (hS : IsClosed S) :
    IsCompact ((fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' S)) := by
  have : CompactSpace planarUnitSquare := compactSpace_unitSquare
  exact (hS.preimage continuous_subtype_val).isCompact.image R.continuous_toAmbient

private lemma isConnected_side_image (R : OrientedRectangle) {S : Set (ℝ × ℝ)}
    (hS : IsConnected S) (hS_sub : S ⊆ planarUnitSquare) :
    IsConnected ((fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' S)) := by
  have hpre : IsPreconnected (Subtype.val ⁻¹' S : Set planarUnitSquare) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr hS_sub]
    exact hS.isPreconnected
  obtain ⟨p, hpS⟩ := hS.nonempty
  have hconn : IsConnected (Subtype.val ⁻¹' S : Set planarUnitSquare) :=
    ⟨⟨⟨p, hS_sub hpS⟩, hpS⟩, hpre⟩
  exact hconn.image _ R.continuous_toAmbient.continuousOn

lemma isCompact_leftSide (R : OrientedRectangle) : IsCompact R.leftSide :=
  isCompact_side_image R isClosed_unitSquareLeft

lemma isCompact_rightSide (R : OrientedRectangle) : IsCompact R.rightSide :=
  isCompact_side_image R isClosed_unitSquareRight

lemma isCompact_bottomSide (R : OrientedRectangle) : IsCompact R.bottomSide :=
  isCompact_side_image R isClosed_unitSquareBottom

lemma isCompact_topSide (R : OrientedRectangle) : IsCompact R.topSide :=
  isCompact_side_image R isClosed_unitSquareTop

lemma isCompact_sides (R : OrientedRectangle) : IsCompact R.sides :=
  R.isCompact_leftSide.union R.isCompact_rightSide

lemma isClosed_leftSide (R : OrientedRectangle) : IsClosed R.leftSide :=
  R.isCompact_leftSide.isClosed

lemma isClosed_rightSide (R : OrientedRectangle) : IsClosed R.rightSide :=
  R.isCompact_rightSide.isClosed

lemma isClosed_bottomSide (R : OrientedRectangle) : IsClosed R.bottomSide :=
  R.isCompact_bottomSide.isClosed

lemma isClosed_topSide (R : OrientedRectangle) : IsClosed R.topSide :=
  R.isCompact_topSide.isClosed

lemma isClosed_sides (R : OrientedRectangle) : IsClosed R.sides := R.isCompact_sides.isClosed

lemma isConnected_leftSide (R : OrientedRectangle) : IsConnected R.leftSide :=
  isConnected_side_image R isConnected_unitSquareLeft unitSquareLeft_subset

lemma isConnected_rightSide (R : OrientedRectangle) : IsConnected R.rightSide :=
  isConnected_side_image R isConnected_unitSquareRight unitSquareRight_subset

lemma isConnected_bottomSide (R : OrientedRectangle) : IsConnected R.bottomSide :=
  isConnected_side_image R isConnected_unitSquareBottom unitSquareBottom_subset

lemma isConnected_topSide (R : OrientedRectangle) : IsConnected R.topSide :=
  isConnected_side_image R isConnected_unitSquareTop unitSquareTop_subset

/-- Reorient an `OrientedRectangle` by precomposing its parametrization with `unitSquareSwap`,
exchanging horizontal and vertical boundary sides. -/
def reorient (R : OrientedRectangle) : OrientedRectangle where
  base := R.base
  homeo := unitSquareSwap.trans R.homeo

lemma base_reorient (R : OrientedRectangle) : R.reorient.base = R.base := rfl

@[simp, grind =]
lemma reorient_homeo_apply (R : OrientedRectangle) (p : planarUnitSquare) :
    (R.reorient.homeo p : ℝ × ℝ) = (R.homeo (unitSquareSwap p) : ℝ × ℝ) := rfl

private lemma reorient_side_eq (R : OrientedRectangle) {S T : Set (ℝ × ℝ)}
    (hST : ∀ p : planarUnitSquare, (unitSquareSwap p : ℝ × ℝ) ∈ S ↔ (p : ℝ × ℝ) ∈ T) :
    (fun p : planarUnitSquare ↦ (R.reorient.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' T) =
      (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' S) := by
  ext q
  constructor
  · rintro ⟨p, hpT, rfl⟩; exact ⟨unitSquareSwap p, (hST p).mpr hpT, rfl⟩
  · rintro ⟨p, hpS, rfl⟩
    refine ⟨unitSquareSwap.symm p, (hST (unitSquareSwap.symm p)).mp (by simpa using hpS), ?_⟩
    dsimp only; rw [reorient_homeo_apply, Homeomorph.apply_symm_apply]

lemma leftSide_reorient (R : OrientedRectangle) : R.reorient.leftSide = R.bottomSide :=
  (reorient_side_eq R fun _ ↦ by
    simp [mem_unitSquareBottom_iff, mem_unitSquareLeft_iff, and_comm, and_left_comm])

lemma rightSide_reorient (R : OrientedRectangle) : R.reorient.rightSide = R.topSide :=
  (reorient_side_eq R fun _ ↦ by
    simp [mem_unitSquareTop_iff, mem_unitSquareRight_iff, and_comm, and_left_comm])

lemma bottomSide_reorient (R : OrientedRectangle) : R.reorient.bottomSide = R.leftSide :=
  (reorient_side_eq R fun _ ↦ by
    simp [mem_unitSquareBottom_iff, mem_unitSquareLeft_iff, and_comm, and_left_comm])

lemma topSide_reorient (R : OrientedRectangle) : R.reorient.topSide = R.rightSide :=
  (reorient_side_eq R fun _ ↦ by
    simp [mem_unitSquareTop_iff, mem_unitSquareRight_iff, and_comm, and_left_comm])

end OrientedRectangle

/-- The canonical oriented rectangle on `planarUnitSquare` with `Homeomorph.refl`. -/
def unitSquareRectangle : OrientedRectangle where
  base := planarUnitSquare
  homeo := Homeomorph.refl planarUnitSquare

end OrientedRectangles

section PoincareMirandaUnitSquare

/-- **Poincaré–Miranda Theorem on `[0, 1]²`**: let $F : \mathbb{R} \times \mathbb{R} \to
\mathbb{R} \times \mathbb{R}$ be continuous on `planarUnitSquare` such that for all $p$ in it,
$p_1 = 0 \implies F(p)_1 \le 0$, $p_1 = 1 \implies 0 \le F(p)_1$,
$p_2 = 0 \implies F(p)_2 \le 0$, and $p_2 = 1 \implies 0 \le F(p)_2$.
Then there exists $p \in [0, 1]^2$ such that $F(p) = 0$. -/
theorem exists_zero_poincare_miranda_unitSquare {F : ℝ × ℝ → ℝ × ℝ}
    (hF_cont : ContinuousOn F planarUnitSquare)
    (hleft : ∀ p ∈ planarUnitSquare, p.1 = 0 → (F p).1 ≤ 0)
    (hright : ∀ p ∈ planarUnitSquare, p.1 = 1 → 0 ≤ (F p).1)
    (hbottom : ∀ p ∈ planarUnitSquare, p.2 = 0 → (F p).2 ≤ 0)
    (htop : ∀ p ∈ planarUnitSquare, p.2 = 1 → 0 ≤ (F p).2) :
    ∃ p ∈ planarUnitSquare, F p = 0 := by
  let φ : (Fin 2 → ℝ) → ℝ × ℝ := fun y ↦ ((y 0 + 1) / 2, (y 1 + 1) / 2)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_maps : MapsTo φ (unitCube 2) planarUnitSquare := fun y hy ↦ by
    rw [mem_unitCube] at hy; rw [mem_planarUnitSquare_iff]; dsimp only [φ]
    exact ⟨by linarith [(hy 0).1], by linarith [(hy 0).2],
      by linarith [(hy 1).1], by linarith [(hy 1).2]⟩
  let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦ if i = 0 then (F (φ y)).1 else (F (φ y)).2
  have hFφ_cont : ContinuousOn (fun y ↦ F (φ y)) (unitCube 2) :=
    hF_cont.comp hφ_cont.continuousOn hφ_maps
  have hG_cont : ContinuousOn G (unitCube 2) := continuousOn_pi.mpr fun i ↦ by
    by_cases hi : i = 0
    · simp only [G, hi, ↓reduceIte]; exact continuous_fst.comp_continuousOn hFφ_cont
    · simp only [G, hi, ↓reduceIte]; exact continuous_snd.comp_continuousOn hFφ_cont
  have hlo : ∀ y ∈ unitCube 2, ∀ i : Fin 2, y i = -1 → G y i ≤ 0 := fun y hy i hyi ↦ by
    by_cases hi : i = 0
    · simp only [G, hi, ↓reduceIte]; rw [hi] at hyi
      exact hleft (φ y) (hφ_maps hy) (by simp [φ, hyi])
    · have hi1 : i = 1 := by omega
      simp only [G, hi, ↓reduceIte]; rw [hi1] at hyi
      exact hbottom (φ y) (hφ_maps hy) (by simp [φ, hyi])
  have hhi : ∀ y ∈ unitCube 2, ∀ i : Fin 2, y i = 1 → 0 ≤ G y i := fun y hy i hyi ↦ by
    by_cases hi : i = 0
    · simp only [G, hi, ↓reduceIte]; rw [hi] at hyi
      exact hright (φ y) (hφ_maps hy) (by simp [φ, hyi])
    · have hi1 : i = 1 := by omega
      simp only [G, hi, ↓reduceIte]; rw [hi1] at hyi
      exact htop (φ y) (hφ_maps hy) (by simp [φ, hyi])
  obtain ⟨yStar, hyStar, hGzero⟩ := exists_zero_poincare_miranda_unitCube hG_cont hlo hhi
  exact ⟨φ yStar, hφ_maps hyStar, Prod.ext
    (by simpa [G] using congrFun hGzero 0) (by simpa [G] using congrFun hGzero 1)⟩

end PoincareMirandaUnitSquare

section PathAvoidanceSeparation

private lemma exists_isClopen_bipartition_of_disjoint_connectedComponent
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A₀ B₀ : Set X} (hA₀ : IsClosed A₀) (hB₀ : IsClosed B₀)
    (hdisj_cc : ∀ x ∈ A₀, Disjoint (connectedComponent x) B₀) :
    ∃ K_A K_B : Set X,
      IsClopen K_A ∧ IsClopen K_B ∧ Disjoint K_A K_B ∧ K_A ∪ K_B = univ ∧
        A₀ ⊆ K_A ∧ B₀ ⊆ K_B := by
  have hpoint : ∀ x ∈ A₀, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Disjoint U B₀ := fun x hx ↦ by
    have hcx_disj : Disjoint B₀ (connectedComponent x) := (hdisj_cc x hx).symm
    rw [connectedComponent_eq_iInter_isClopen x] at hcx_disj
    obtain ⟨fin_x, hfin_x⟩ := hB₀.isCompact.elim_finite_subfamily_closed
      (fun s : { s : Set X // IsClopen s ∧ x ∈ s } ↦ s.1) (fun s ↦ s.2.1.isClosed) hcx_disj
    exact ⟨⋂ s ∈ fin_x, s.1, isClopen_biInter_finset fun s _ ↦ s.2.1,
      mem_iInter₂.mpr fun s _ ↦ s.2.2, hfin_x.symm⟩
  choose! U hU_clopen hxU hU_disj using hpoint
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hA₀.isCompact.elim_finite_subcover_image
    (fun x hx ↦ (hU_clopen x hx).isOpen) (fun x hx ↦ mem_iUnion₂_of_mem hx (hxU x hx))
  let K_A : Set X := ⋃ x ∈ t, U x
  have hK_A : IsClopen K_A := ht_fin.isClopen_biUnion fun x hx ↦ hU_clopen x (ht_sub hx)
  have hK_A_disj : Disjoint K_A B₀ :=
    disjoint_iUnion₂_left.mpr fun x hx ↦ hU_disj x (ht_sub hx)
  exact ⟨K_A, K_Aᶜ, hK_A, hK_A.compl, disjoint_compl_right, union_compl_self K_A, ht_cov,
    hK_A_disj.subset_compl_left⟩

/-- **Planar Unit-Square Path-Avoidance Separation Theorem**: let $Z \subseteq [0, 1]^2$ be a
closed set intersecting the range of every continuous path $\gamma : [0, 1] \to [0, 1]^2$ with
$\gamma(0) \in \{0\} \times [0, 1]$ and $\gamma(1) \in \{1\} \times [0, 1]$. Then $Z$ contains a
continuum $C$ (`IsContinuum C`) meeting both the bottom side $[0, 1] \times \{0\}$ and the top side
$[0, 1] \times \{1\}$. -/
theorem exists_isContinuum_inter_bottom_top_of_forall_path_inter
    {Z : Set (ℝ × ℝ)} (hZ_cl : IsClosed Z) (hZ_sub : Z ⊆ planarUnitSquare)
    (hpath : ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ planarUnitSquare →
      γ 0 ∈ unitSquareLeft → γ 1 ∈ unitSquareRight → (range γ ∩ Z).Nonempty) :
    ∃ C ⊆ Z, IsContinuum C ∧ (C ∩ unitSquareBottom).Nonempty ∧ (C ∩ unitSquareTop).Nonempty := by
  by_contra hno
  have hZ_comp : IsCompact Z := isCompact_planarUnitSquare.of_isClosed_subset hZ_cl hZ_sub
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_comp
  let A₀ : Set Z := Subtype.val ⁻¹' unitSquareBottom
  let B₀ : Set Z := Subtype.val ⁻¹' unitSquareTop
  have hdisj_cc : ∀ x ∈ A₀, Disjoint (connectedComponent x) B₀ := fun x hx ↦
    disjoint_left.mpr fun y hy hyB ↦ hno
      ⟨Subtype.val '' connectedComponent x, Subtype.coe_image_subset Z _,
        ⟨⟨(x : ℝ × ℝ), ⟨x, mem_connectedComponent, rfl⟩⟩,
          isClosed_connectedComponent.isCompact.image continuous_subtype_val,
          isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩,
        ⟨(x : ℝ × ℝ), ⟨x, mem_connectedComponent, rfl⟩, hx⟩,
        ⟨(y : ℝ × ℝ), ⟨y, hy, rfl⟩, hyB⟩⟩
  obtain ⟨K_A, K_B, hK_A, hK_B, hK_disj, hK_cov, hA₀_sub, hB₀_sub⟩ :=
    exists_isClopen_bipartition_of_disjoint_connectedComponent
      (isClosed_unitSquareBottom.preimage continuous_subtype_val)
      (isClosed_unitSquareTop.preimage continuous_subtype_val) hdisj_cc
  let Z₁ : Set (ℝ × ℝ) := Subtype.val '' K_A
  let Z₂ : Set (ℝ × ℝ) := Subtype.val '' K_B
  have hZ_cov : Z ⊆ Z₁ ∪ Z₂ := fun p hp ↦ (eq_univ_iff_forall.mp hK_cov ⟨p, hp⟩).elim
    (fun h ↦ Or.inl ⟨⟨p, hp⟩, h, rfl⟩) (fun h ↦ Or.inr ⟨⟨p, hp⟩, h, rfl⟩)
  have hZ₁₂_disj : Disjoint Z₁ Z₂ := by
    rw [disjoint_left]
    rintro _ ⟨⟨q₁, hq₁⟩, hq₁A, rfl⟩ ⟨⟨q₂, hq₂⟩, hq₂B, heq⟩
    have hqq : (⟨q₁, hq₁⟩ : Z) = ⟨q₂, hq₂⟩ := Subtype.ext heq.symm
    exact disjoint_left.mp hK_disj hq₁A (hqq ▸ hq₂B)
  have hZ₁_top : Disjoint Z₁ unitSquareTop := by
    rw [disjoint_left]; rintro _ ⟨x, hxA, rfl⟩ hxT; exact disjoint_left.mp hK_disj hxA (hB₀_sub hxT)
  have hZ₂_bot : Disjoint unitSquareBottom Z₂ := by
    rw [disjoint_left]
    rintro _ hxB ⟨x, hxKB, rfl⟩
    exact disjoint_left.mp hK_disj (hA₀_sub hxB) hxKB
  let A : Set (ℝ × ℝ) := Z₁ ∪ unitSquareBottom
  let B : Set (ℝ × ℝ) := Z₂ ∪ unitSquareTop
  have hA_cl : IsClosed A :=
    (hK_A.isClosed.isCompact.image continuous_subtype_val).isClosed.union isClosed_unitSquareBottom
  have hB_cl : IsClosed B :=
    (hK_B.isClosed.isCompact.image continuous_subtype_val).isClosed.union isClosed_unitSquareTop
  have hA_ne : A.Nonempty :=
    ⟨(0, 0), Or.inr (mem_unitSquareBottom_iff.mpr ⟨le_rfl, zero_le_one, rfl⟩)⟩
  have hB_ne : B.Nonempty :=
    ⟨(0, 1), Or.inr (mem_unitSquareTop_iff.mpr ⟨le_rfl, zero_le_one, rfl⟩)⟩
  have hAB_disj : Disjoint A B := (hZ₁₂_disj.union_right hZ₁_top).union_left
    (hZ₂_bot.union_right disjoint_unitSquareBottom_unitSquareTop)
  let U : Set planarUnitSquare := Subtype.val ⁻¹' (A ∪ B)ᶜ
  let U_L : Set planarUnitSquare :=
    {x : planarUnitSquare | x ∈ U ∧ ∃ y : planarUnitSquare, y ∈ U ∧ (y : ℝ × ℝ) ∈ unitSquareLeft ∧
      JoinedIn U y x}
  let U_R : Set planarUnitSquare := U \ U_L
  have hball_joined : ∀ x ∈ U, ∃ N : Set planarUnitSquare, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
      ∀ z ∈ N, JoinedIn N x z := fun x hxU ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (hA_cl.union hB_cl).isOpen_compl (x : ℝ × ℝ) hxU
    refine ⟨Subtype.val ⁻¹' Metric.ball (x : ℝ × ℝ) r,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hr_pos,
      fun z hz ↦ hr_sub hz, fun z hz ↦ ?_⟩
    have hpc := ((convex_ball (x : ℝ × ℝ) r).inter convex_unitSquare).isPathConnected
      ⟨(x : ℝ × ℝ), Metric.mem_ball_self hr_pos, x.2⟩
    obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn (x : ℝ × ℝ) ⟨Metric.mem_ball_self hr_pos, x.2⟩
      (z : ℝ × ℝ) ⟨hz, z.2⟩
    exact ⟨⟨⟨fun t ↦ ⟨γ t, (hγ_mem t).2⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩, fun t ↦ (hγ_mem t).1⟩
  have hUL_open : IsOpen U_L := isOpen_iff_forall_mem_open.mpr fun x ⟨hxU, y, hyU, hyL, hyx⟩ ↦
    let ⟨N, hN_open, hxN, hN_sub, hN_join⟩ := hball_joined x hxU
    ⟨N, fun z hzN ↦ ⟨hN_sub hzN, y, hyU, hyL, hyx.trans ((hN_join z hzN).mono hN_sub)⟩,
      hN_open, hxN⟩
  have hUR_open : IsOpen U_R := isOpen_iff_forall_mem_open.mpr fun x ⟨hxU, hxnotL⟩ ↦
    let ⟨N, hN_open, hxN, hN_sub, hN_join⟩ := hball_joined x hxU
    ⟨N, fun z hzN ↦ ⟨hN_sub hzN, fun ⟨_, y, hyU, hyL, hyz⟩ ↦
      hxnotL ⟨hxU, y, hyU, hyL, hyz.trans ((hN_join z hzN).symm.mono hN_sub)⟩⟩, hN_open, hxN⟩
  have hUL_miss_right : ∀ x ∈ U_L, (x : ℝ × ℝ) ∉ unitSquareRight := by
    rintro x ⟨hxU, y, hyU, hyL, hyx⟩ hxR
    obtain ⟨γ, hγ⟩ := hyx
    obtain ⟨_, ⟨t, rfl⟩, hpZ⟩ := hpath (fun t ↦ (γ t : ℝ × ℝ))
      (continuous_subtype_val.comp γ.continuous) (by rintro _ ⟨t, rfl⟩; exact (γ t).2)
      (by simpa using hyL) (by simpa using hxR)
    exact (hγ t) ((hZ_cov hpZ).elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h)))
  have hUR_miss_left : ∀ x ∈ U_R, (x : ℝ × ℝ) ∉ unitSquareLeft :=
    fun x ⟨hxU, hxnotL⟩ hxL ↦ hxnotL ⟨hxU, x, hxU, hxL, JoinedIn.refl hxU⟩
  have : CompactSpace planarUnitSquare := isCompact_iff_compactSpace.mp isCompact_planarUnitSquare
  let S_L : Set (ℝ × ℝ) := Subtype.val '' (U_Lᶜ : Set planarUnitSquare)
  let S_R : Set (ℝ × ℝ) := Subtype.val '' (U_Rᶜ : Set planarUnitSquare)
  have hSL_cl : IsClosed S_L :=
    (hUL_open.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hSR_cl : IsClosed S_R :=
    (hUR_open.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have h00_sq : (0, 0) ∈ planarUnitSquare :=
    mem_planarUnitSquare_iff.mpr ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
  have h00_A : (0, 0) ∈ A := Or.inr (mem_unitSquareBottom_iff.mpr ⟨le_rfl, zero_le_one, rfl⟩)
  have hSL_ne : S_L.Nonempty := ⟨(0, 0), ⟨(0, 0), h00_sq⟩, fun h ↦ h.1 (Or.inl h00_A), rfl⟩
  have hSR_ne : S_R.Nonempty := ⟨(0, 0), ⟨(0, 0), h00_sq⟩, fun h ↦ h.1 (Or.inl h00_A), rfl⟩
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (Metric.infDist p S_R - Metric.infDist p S_L, Metric.infDist p A - Metric.infDist p B)
  have hF_cont : Continuous F :=
    ((Metric.continuous_infDist_pt S_R).sub (Metric.continuous_infDist_pt S_L)).prodMk
      ((Metric.continuous_infDist_pt A).sub (Metric.continuous_infDist_pt B))
  obtain ⟨p, hp_sq, hFp⟩ := exists_zero_poincare_miranda_unitSquare hF_cont.continuousOn
    (fun p hp hp1 ↦ by
      have hpSR : p ∈ S_R := ⟨⟨p, hp⟩, fun h ↦ hUR_miss_left ⟨p, hp⟩ h
        (mem_unitSquareLeft_iff.mpr ⟨hp1, (mem_planarUnitSquare_iff.mp hp).2.2⟩), rfl⟩
      dsimp only [F]
      linarith [Metric.infDist_zero_of_mem hpSR, Metric.infDist_nonneg (x := p) (s := S_L)])
    (fun p hp hp1 ↦ by
      have hpSL : p ∈ S_L := ⟨⟨p, hp⟩, fun h ↦ hUL_miss_right ⟨p, hp⟩ h
        (mem_unitSquareRight_iff.mpr ⟨hp1, (mem_planarUnitSquare_iff.mp hp).2.2⟩), rfl⟩
      dsimp only [F]
      linarith [Metric.infDist_zero_of_mem hpSL, Metric.infDist_nonneg (x := p) (s := S_R)])
    (fun p hp hp2 ↦ by
      have hpA : p ∈ A := Or.inr (mem_unitSquareBottom_iff.mpr
        ⟨(mem_planarUnitSquare_iff.mp hp).1, (mem_planarUnitSquare_iff.mp hp).2.1, hp2⟩)
      dsimp only [F]
      linarith [Metric.infDist_zero_of_mem hpA, Metric.infDist_nonneg (x := p) (s := B)])
    (fun p hp hp2 ↦ by
      have hpB : p ∈ B := Or.inr (mem_unitSquareTop_iff.mpr
        ⟨(mem_planarUnitSquare_iff.mp hp).1, (mem_planarUnitSquare_iff.mp hp).2.1, hp2⟩)
      dsimp only [F]
      linarith [Metric.infDist_zero_of_mem hpB, Metric.infDist_nonneg (x := p) (s := A)])
  have hp1_eq : Metric.infDist p S_R = Metric.infDist p S_L :=
    sub_eq_zero.mp (congrArg Prod.fst hFp)
  have hp2_eq : Metric.infDist p A = Metric.infDist p B := sub_eq_zero.mp (congrArg Prod.snd hFp)
  have hp_not_A : p ∉ A := fun hpA ↦ disjoint_left.mp hAB_disj hpA
    ((hB_cl.mem_iff_infDist_zero hB_ne).mpr
      (by rw [← hp2_eq]; exact Metric.infDist_zero_of_mem hpA))
  have hp_not_B : p ∉ B := fun hpB ↦ disjoint_left.mp hAB_disj
    ((hA_cl.mem_iff_infDist_zero hA_ne).mpr
      (by rw [hp2_eq]; exact Metric.infDist_zero_of_mem hpB)) hpB
  have hpU : (⟨p, hp_sq⟩ : planarUnitSquare) ∈ U := fun h ↦ h.elim hp_not_A hp_not_B
  by_cases hpUL : (⟨p, hp_sq⟩ : planarUnitSquare) ∈ U_L
  · have hdL : Metric.infDist p S_L = 0 := by
      rw [← hp1_eq]; exact Metric.infDist_zero_of_mem ⟨⟨p, hp_sq⟩, fun h ↦ h.2 hpUL, rfl⟩
    obtain ⟨q, hq, hqp⟩ := (hSL_cl.mem_iff_infDist_zero hSL_ne).mpr hdL
    exact hq ((Subtype.ext hqp : q = ⟨p, hp_sq⟩) ▸ hpUL)
  · have hdR : Metric.infDist p S_R = 0 := by
      rw [hp1_eq]; exact Metric.infDist_zero_of_mem ⟨⟨p, hp_sq⟩, hpUL, rfl⟩
    obtain ⟨q, hq, hqp⟩ := (hSR_cl.mem_iff_infDist_zero hSR_ne).mpr hdR
    exact hq ((Subtype.ext hqp : q = ⟨p, hp_sq⟩) ▸ ⟨hpU, hpUL⟩)

end PathAvoidanceSeparation

section FixedPointCrossing

private lemma projIcc_mem_Icc_of_Icc {t' t'' : unitInterval} {x : ℝ}
    (hx : x ∈ Icc (t' : ℝ) (t'' : ℝ)) : projIcc 0 1 zero_le_one x ∈ Icc t' t'' := by
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨t'.2.1.trans hx.1, hx.2.trans t''.2.2⟩
  refine ⟨Subtype.coe_le_coe.mp ?_, Subtype.coe_le_coe.mp ?_⟩
  · simpa [projIcc_of_mem zero_le_one hx01] using hx.1
  · simpa [projIcc_of_mem zero_le_one hx01] using hx.2

/-- **Unit-Square Stretching Fixed-Point Theorem**: let $M \subseteq [0, 1]^2$ be compact and
$g : \mathbb{R}^2 \to \mathbb{R}^2$ be continuous on $M$ with $g(M) \subseteq [0, 1]^2$. If every
continuous path $\gamma : [0, 1] \to [0, 1]^2$ from `unitSquareLeft` to `unitSquareRight`
contains a subinterval $[t', t'']$ mapped by $\gamma$ into $M$ whose endpoints map under $g$ into
opposite vertical sides of $[0, 1]^2$, then $g$ has a fixed point in $M$. -/
theorem exists_fixedPt_of_stretches_unitSquare {M : Set (ℝ × ℝ)}
    (hM_comp : IsCompact M) (hM_sub : M ⊆ planarUnitSquare) {g : ℝ × ℝ → ℝ × ℝ}
    (hg_cont : ContinuousOn g M) (hg_maps : ∀ p ∈ M, g p ∈ planarUnitSquare)
    (hstretch : ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ planarUnitSquare →
      γ 0 ∈ unitSquareLeft → γ 1 ∈ unitSquareRight →
      ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ M ∧
        ((g (γ t') ∈ unitSquareLeft ∧ g (γ t'') ∈ unitSquareRight) ∨
          (g (γ t') ∈ unitSquareRight ∧ g (γ t'') ∈ unitSquareLeft))) :
    ∃ p ∈ M, g p = p := by
  let Z : Set (ℝ × ℝ) := {p ∈ M | (g p).1 = p.1}
  have hZ_sub_M : Z ⊆ M := fun _ hp ↦ hp.1
  have hZ_cl : IsClosed Z := by
    have heq : Z = M ∩ (fun p ↦ (g p).1 - p.1) ⁻¹' {0} := by ext p; simp [Z, sub_eq_zero]
    rw [heq]
    exact ((continuous_fst.comp_continuousOn hg_cont).sub
      continuousOn_fst).preimage_isClosed_of_isClosed hM_comp.isClosed isClosed_singleton
  have hpath : ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ planarUnitSquare →
      γ 0 ∈ unitSquareLeft → γ 1 ∈ unitSquareRight → (range γ ∩ Z).Nonempty := by
    intro γ hγ hγ_range hγ0 hγ1
    obtain ⟨t', t'', htt, hγ_sub, hcases⟩ := hstretch γ hγ hγ_range hγ0 hγ1
    let φ : ℝ → ℝ := fun x ↦
      (g (γ (projIcc 0 1 zero_le_one x))).1 - (γ (projIcc 0 1 zero_le_one x)).1
    have hproj_maps : MapsTo (fun x ↦ γ (projIcc 0 1 zero_le_one x))
        (Icc (t' : ℝ) (t'' : ℝ)) M := fun _ hx ↦ hγ_sub ⟨_, projIcc_mem_Icc_of_Icc hx, rfl⟩
    have hφ_cont : ContinuousOn φ (Icc (t' : ℝ) (t'' : ℝ)) := by
      have hγp : Continuous (fun x : ℝ ↦ γ (projIcc 0 1 zero_le_one x)) :=
        hγ.comp continuous_projIcc
      exact (continuous_fst.comp_continuousOn (hg_cont.comp hγp.continuousOn hproj_maps)).sub
        (continuous_fst.comp hγp).continuousOn
    have hφ_t' : φ (t' : ℝ) = (g (γ t')).1 - (γ t').1 := by simp [φ]
    have hφ_t'' : φ (t'' : ℝ) = (g (γ t'')).1 - (γ t'').1 := by simp [φ]
    have ht'_sq := mem_planarUnitSquare_iff.mp (hγ_range ⟨t', rfl⟩)
    have ht''_sq := mem_planarUnitSquare_iff.mp (hγ_range ⟨t'', rfl⟩)
    have hex : ∃ x ∈ Icc (t' : ℝ) (t'' : ℝ), φ x = 0 := by
      rcases hcases with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · exact intermediate_value_Icc (Subtype.coe_le_coe.mpr htt) hφ_cont
          ⟨by rw [hφ_t', (mem_unitSquareLeft_iff.mp hL).1]; linarith [ht'_sq.1],
            by rw [hφ_t'', (mem_unitSquareRight_iff.mp hR).1]; linarith [ht''_sq.2.1]⟩
      · exact intermediate_value_Icc' (Subtype.coe_le_coe.mpr htt) hφ_cont
          ⟨by rw [hφ_t'', (mem_unitSquareLeft_iff.mp hL).1]; linarith [ht''_sq.1],
            by rw [hφ_t', (mem_unitSquareRight_iff.mp hR).1]; linarith [ht'_sq.2.1]⟩
    obtain ⟨x, hx, hx0⟩ := hex
    let t : unitInterval := projIcc 0 1 zero_le_one x
    exact ⟨γ t, ⟨t, rfl⟩, hγ_sub ⟨t, projIcc_mem_Icc_of_Icc hx, rfl⟩, sub_eq_zero.mp hx0⟩
  obtain ⟨C, hCZ, hC, ⟨p₀, hp₀C, hp₀B⟩, ⟨p₁, hp₁C, hp₁T⟩⟩ :=
    exists_isContinuum_inter_bottom_top_of_forall_path_inter hZ_cl (hZ_sub_M.trans hM_sub) hpath
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (g p).2 - p.2
  have hψ_cont : ContinuousOn ψ C :=
    ((continuous_snd.comp_continuousOn hg_cont).sub continuousOn_snd).mono (hCZ.trans hZ_sub_M)
  have hψ₀ : 0 ≤ ψ p₀ := by
    have hg₀ := (mem_planarUnitSquare_iff.mp (hg_maps p₀ (hZ_sub_M (hCZ hp₀C)))).2.2.1
    have hp₀2 := (mem_unitSquareBottom_iff.mp hp₀B).2.2
    dsimp only [ψ]; linarith
  have hψ₁ : ψ p₁ ≤ 0 := by
    have hg₁ := (mem_planarUnitSquare_iff.mp (hg_maps p₁ (hZ_sub_M (hCZ hp₁C)))).2.2.2
    have hp₁2 := (mem_unitSquareTop_iff.mp hp₁T).2.2
    dsimp only [ψ]; linarith
  obtain ⟨p, hpC, hp2⟩ := (hC.isPreconnected.image ψ hψ_cont).ordConnected.out
    (mem_image_of_mem ψ hp₁C) (mem_image_of_mem ψ hp₀C) ⟨hψ₁, hψ₀⟩
  exact ⟨p, hZ_sub_M (hCZ hpC), Prod.ext (hCZ hpC).2 (sub_eq_zero.mp hp2)⟩

/-- **Oriented-Rectangle Stretching Fixed-Point Theorem**: for an oriented rectangle `R`, a
compact subset `M ⊆ R.base`, and a map `g : ℝ² → ℝ²` continuous on `M` with `g(M) ⊆ R.base`,
if every continuous path `γ : [0, 1] → R.base` from `R.leftSide` to `R.rightSide` admits a
subinterval `[t', t'']` mapped by `γ` into `M` with endpoints mapped by `g` into opposite sides
`R.leftSide` and `R.rightSide`, then `g` has a fixed point in `M`. -/
theorem exists_fixedPt_of_stretches_orientedRectangle (R : OrientedRectangle)
    {M : Set (ℝ × ℝ)} (hM_comp : IsCompact M) (hM_sub : M ⊆ R.base) {g : ℝ × ℝ → ℝ × ℝ}
    (hg_cont : ContinuousOn g M) (hg_maps : ∀ p ∈ M, g p ∈ R.base)
    (hstretch : ∀ γ : unitInterval → ℝ × ℝ, Continuous γ → range γ ⊆ R.base →
      γ 0 ∈ R.leftSide → γ 1 ∈ R.rightSide →
      ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ '' Icc t' t'' ⊆ M ∧
        ((g (γ t') ∈ R.leftSide ∧ g (γ t'') ∈ R.rightSide) ∨
          (g (γ t') ∈ R.rightSide ∧ g (γ t'') ∈ R.leftSide))) :
    ∃ p ∈ M, g p = p := by
  classical
  let M₀ : Set (ℝ × ℝ) := Subtype.val '' (R.homeo.symm '' (Subtype.val ⁻¹' M))
  have hM₀_sub : M₀ ⊆ planarUnitSquare := by rintro _ ⟨p, -, rfl⟩; exact p.2
  have hM₀_comp : IsCompact M₀ := by
    have : CompactSpace R.base := isCompact_iff_compactSpace.mp R.isCompact
    exact (((hM_comp.isClosed.preimage continuous_subtype_val).isCompact).image
      R.homeo.symm.continuous).image continuous_subtype_val
  have hM₀_iff : ∀ p : ℝ × ℝ,
      p ∈ M₀ ↔ ∃ hp : p ∈ planarUnitSquare, (R.homeo ⟨p, hp⟩ : ℝ × ℝ) ∈ M := fun p ↦ by
    constructor
    · rintro ⟨q, ⟨r, hrM, rfl⟩, hqp⟩
      have hps : p ∈ planarUnitSquare := hqp ▸ (R.homeo.symm r).2
      have hq_eq : R.homeo ⟨p, hps⟩ = r := R.homeo.symm.injective (Subtype.ext (by simp [hqp]))
      exact ⟨hps, by simpa [hq_eq] using hrM⟩
    · rintro ⟨hp, hpM⟩
      exact ⟨⟨p, hp⟩, ⟨R.homeo ⟨p, hp⟩, hpM, R.homeo.symm_apply_apply _⟩, rfl⟩
  let g₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    if hp : ∃ hp' : p ∈ planarUnitSquare, (R.homeo ⟨p, hp'⟩ : ℝ × ℝ) ∈ M then
      (R.homeo.symm ⟨g (R.homeo ⟨p, hp.1⟩ : ℝ × ℝ), hg_maps _ hp.2⟩ : ℝ × ℝ)
    else (0, 0)
  have hg₀_eq : ∀ (p : ℝ × ℝ) (hp : p ∈ planarUnitSquare) (hpM : (R.homeo ⟨p, hp⟩ : ℝ × ℝ) ∈ M),
      g₀ p = (R.homeo.symm ⟨g (R.homeo ⟨p, hp⟩ : ℝ × ℝ), hg_maps _ hpM⟩ : ℝ × ℝ) := by
    intro p hp hpM
    have hcond : ∃ hp' : p ∈ planarUnitSquare, (R.homeo ⟨p, hp'⟩ : ℝ × ℝ) ∈ M := ⟨hp, hpM⟩
    simp only [g₀, hcond, ↓reduceDIte]
  have hg₀_maps : ∀ p ∈ M₀, g₀ p ∈ planarUnitSquare := fun p hp ↦ by
    have hcond := (hM₀_iff p).mp hp; rw [hg₀_eq p hcond.1 hcond.2]; exact (R.homeo.symm _).2
  have hg₀_cont : ContinuousOn g₀ M₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun x : M₀ ↦
        (⟨(R.homeo ⟨x.1, hM₀_sub x.2⟩ : ℝ × ℝ), ((hM₀_iff x.1).mp x.2).2⟩ : M)) :=
      ((continuous_subtype_val.comp R.homeo.continuous).comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _
    have h2 : Continuous (fun y : M ↦ (⟨g y.1, hg_maps y.1 y.2⟩ : R.base)) :=
      (continuousOn_iff_continuous_domRestrict.mp hg_cont).subtype_mk _
    have hcomp : Continuous (fun x : M₀ ↦ (R.homeo.symm ⟨g (R.homeo ⟨x.1, hM₀_sub x.2⟩ : ℝ × ℝ),
        hg_maps _ ((hM₀_iff x.1).mp x.2).2⟩ : ℝ × ℝ)) :=
      (continuous_subtype_val.comp R.homeo.symm.continuous).comp (h2.comp h1)
    exact hcomp.congr fun x ↦ (hg₀_eq x.1 (hM₀_sub x.2) ((hM₀_iff x.1).mp x.2).2).symm
  have hstretch₀ : ∀ γ₀ : unitInterval → ℝ × ℝ, Continuous γ₀ → range γ₀ ⊆ planarUnitSquare →
      γ₀ 0 ∈ unitSquareLeft → γ₀ 1 ∈ unitSquareRight →
      ∃ t' t'' : unitInterval, t' ≤ t'' ∧ γ₀ '' Icc t' t'' ⊆ M₀ ∧
        ((g₀ (γ₀ t') ∈ unitSquareLeft ∧ g₀ (γ₀ t'') ∈ unitSquareRight) ∨
          (g₀ (γ₀ t') ∈ unitSquareRight ∧ g₀ (γ₀ t'') ∈ unitSquareLeft)) := by
    intro γ₀ hγ₀ hγ₀_range hγ₀0 hγ₀1
    let γ : unitInterval → ℝ × ℝ := fun t ↦ (R.homeo ⟨γ₀ t, hγ₀_range ⟨t, rfl⟩⟩ : ℝ × ℝ)
    have hγ_cont : Continuous γ :=
      continuous_subtype_val.comp (R.homeo.continuous.comp (hγ₀.subtype_mk _))
    obtain ⟨t', t'', htt, hsub, hcases⟩ := hstretch γ hγ_cont
      (by rintro _ ⟨t, rfl⟩; exact (R.homeo _).2)
      ⟨⟨γ₀ 0, hγ₀_range ⟨0, rfl⟩⟩, hγ₀0, rfl⟩ ⟨⟨γ₀ 1, hγ₀_range ⟨1, rfl⟩⟩, hγ₀1, rfl⟩
    have ht'_M : γ t' ∈ M := hsub ⟨t', left_mem_Icc.mpr htt, rfl⟩
    have ht''_M : γ t'' ∈ M := hsub ⟨t'', right_mem_Icc.mpr htt, rfl⟩
    have hg₀_t' := hg₀_eq (γ₀ t') (hγ₀_range ⟨t', rfl⟩) ht'_M
    have hg₀_t'' := hg₀_eq (γ₀ t'') (hγ₀_range ⟨t'', rfl⟩) ht''_M
    refine ⟨t', t'', htt, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hM₀_iff (γ₀ t)).mpr ⟨hγ₀_range ⟨t, rfl⟩, hsub ⟨t, ht, rfl⟩⟩
    · rcases hcases with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · exact Or.inl ⟨by obtain ⟨_, hm⟩ := R.mem_leftSide_iff.mp hL; rwa [hg₀_t'],
          by obtain ⟨_, hm⟩ := R.mem_rightSide_iff.mp hR; rwa [hg₀_t'']⟩
      · exact Or.inr ⟨by obtain ⟨_, hm⟩ := R.mem_rightSide_iff.mp hR; rwa [hg₀_t'],
          by obtain ⟨_, hm⟩ := R.mem_leftSide_iff.mp hL; rwa [hg₀_t'']⟩
  obtain ⟨p₀, hp₀M₀, hg₀_fix⟩ :=
    exists_fixedPt_of_stretches_unitSquare hM₀_comp hM₀_sub hg₀_cont hg₀_maps hstretch₀
  have hM_img : (fun p : planarUnitSquare ↦ (R.homeo p : ℝ × ℝ)) '' (Subtype.val ⁻¹' M₀) = M := by
    ext q
    refine ⟨by rintro ⟨p, hp, rfl⟩; exact ((hM₀_iff (p : ℝ × ℝ)).mp hp).2, fun hqM ↦ ?_⟩
    exact ⟨R.homeo.symm ⟨q, hM_sub hqM⟩,
      ⟨R.homeo.symm ⟨q, hM_sub hqM⟩, ⟨⟨q, hM_sub hqM⟩, hqM, rfl⟩, rfl⟩, by simp⟩
  have hpM : (R.homeo ⟨p₀, hM₀_sub hp₀M₀⟩ : ℝ × ℝ) ∈ M :=
    hM_img ▸ mem_image_of_mem _ (by simpa using hp₀M₀)
  refine ⟨(R.homeo ⟨p₀, hM₀_sub hp₀M₀⟩ : ℝ × ℝ), hpM, ?_⟩
  have hsymm_eq :
      (R.homeo.symm ⟨g (R.homeo ⟨p₀, hM₀_sub hp₀M₀⟩ : ℝ × ℝ), hg_maps _ hpM⟩ : ℝ × ℝ) = p₀ := by
    rw [← hg₀_eq p₀ (hM₀_sub hp₀M₀) hpM, hg₀_fix]
  have hsub_eq :
      R.homeo.symm ⟨g (R.homeo ⟨p₀, hM₀_sub hp₀M₀⟩ : ℝ × ℝ), hg_maps _ hpM⟩ =
        ⟨p₀, hM₀_sub hp₀M₀⟩ :=
    Subtype.ext hsymm_eq
  exact congrArg (fun x : R.base ↦ (x : ℝ × ℝ)) (R.homeo.symm_apply_eq.mp hsub_eq)

end FixedPointCrossing

section SubintervalExtraction

private lemma exists_Icc_mapsTo_Icc_of_lt {θ : unitInterval → ℝ} (hθ : Continuous θ)
    {a b : ℝ} (hab : a < b) {t₀ t₁ : unitInterval} (ht₀₁ : t₀ < t₁)
    (ht₀ : θ t₀ ≤ a) (ht₁ : b ≤ θ t₁) :
    ∃ t' t'' : unitInterval, t' ≤ t'' ∧ θ '' Icc t' t'' ⊆ Icc a b ∧ θ t' = a ∧ θ t'' = b := by
  let θR : ℝ → ℝ := fun x ↦ θ (projIcc 0 1 zero_le_one x)
  have hθR : Continuous θR := hθ.comp continuous_projIcc
  have hθR_coe : ∀ t : unitInterval, θR (t : ℝ) = θ t := fun t ↦ by simp [θR]
  let E₁ : Set ℝ := Icc (t₀ : ℝ) (t₁ : ℝ) ∩ θR ⁻¹' Ici b
  have hE₁_ne : E₁.Nonempty :=
    ⟨t₁, right_mem_Icc.mpr (Subtype.coe_le_coe.mpr ht₀₁.le), by simpa [hθR_coe] using ht₁⟩
  have hE₁_bdd : BddBelow E₁ := ⟨(t₀ : ℝ), fun _ hx ↦ hx.1.1⟩
  let x'' : ℝ := sInf E₁
  have hx''_mem : x'' ∈ E₁ :=
    (isClosed_Icc.inter (isClosed_Ici.preimage hθR)).csInf_mem hE₁_ne hE₁_bdd
  have ht₀_lt_x'' : (t₀ : ℝ) < x'' := lt_of_le_of_ne hx''_mem.1.1 fun heq ↦ by
    have h : b ≤ θR (t₀ : ℝ) := heq ▸ hx''_mem.2; rw [hθR_coe] at h; linarith
  have hx''_lt_b : ∀ x ∈ Ico (t₀ : ℝ) x'', θR x < b := fun x hx ↦ by_contra fun hge ↦
    not_le_of_gt hx.2 (csInf_le hE₁_bdd ⟨⟨hx.1, hx.2.le.trans hx''_mem.1.2⟩, not_lt.mp hge⟩)
  have hx''_eq : θR x'' = b := le_antisymm (by
    have hcl : closure (Ico (t₀ : ℝ) x'') ⊆ θR ⁻¹' Iic b :=
      closure_minimal (fun x hx ↦ (hx''_lt_b x hx).le) (isClosed_Iic.preimage hθR)
    rw [closure_Ico ht₀_lt_x''.ne] at hcl; exact hcl ⟨ht₀_lt_x''.le, le_rfl⟩) hx''_mem.2
  let E₀ : Set ℝ := Icc (t₀ : ℝ) x'' ∩ θR ⁻¹' Iic a
  have hE₀_ne : E₀.Nonempty :=
    ⟨t₀, left_mem_Icc.mpr ht₀_lt_x''.le, by simpa [hθR_coe] using ht₀⟩
  have hE₀_bdd : BddAbove E₀ := ⟨x'', fun _ hx ↦ hx.1.2⟩
  let x' : ℝ := sSup E₀
  have hx'_mem : x' ∈ E₀ :=
    (isClosed_Icc.inter (isClosed_Iic.preimage hθR)).csSup_mem hE₀_ne hE₀_bdd
  have hx'_lt_x'' : x' < x'' := lt_of_le_of_ne hx'_mem.1.2 fun heq ↦ by
    have h : θR x'' ≤ a := heq ▸ hx'_mem.2; rw [hx''_eq] at h; linarith
  have hx'_gt_a : ∀ x ∈ Ioc x' x'', a < θR x := fun x hx ↦ by_contra fun hle ↦
    not_le_of_gt hx.1 (le_csSup hE₀_bdd ⟨⟨hx'_mem.1.1.trans hx.1.le, hx.2⟩, not_lt.mp hle⟩)
  have hx'_eq : θR x' = a := le_antisymm hx'_mem.2 (by
    have hcl : closure (Ioc x' x'') ⊆ θR ⁻¹' Ici a :=
      closure_minimal (fun x hx ↦ (hx'_gt_a x hx).le) (isClosed_Ici.preimage hθR)
    rw [closure_Ioc hx'_lt_x''.ne] at hcl; exact hcl ⟨le_rfl, hx'_lt_x''.le⟩)
  let t' : unitInterval :=
    ⟨x', t₀.2.1.trans hx'_mem.1.1, hx'_mem.1.2.trans (hx''_mem.1.2.trans t₁.2.2)⟩
  let t'' : unitInterval := ⟨x'', t₀.2.1.trans hx''_mem.1.1, hx''_mem.1.2.trans t₁.2.2⟩
  refine ⟨t', t'', Subtype.coe_le_coe.mp hx'_lt_x''.le, ?_,
    by rw [← hθR_coe t']; exact hx'_eq, by rw [← hθR_coe t'']; exact hx''_eq⟩
  rintro _ ⟨t, ht, rfl⟩; rw [← hθR_coe t]
  have htx : (t : ℝ) ∈ Icc x' x'' := ⟨Subtype.coe_le_coe.mpr ht.1, Subtype.coe_le_coe.mpr ht.2⟩
  exact ⟨(eq_or_lt_of_le htx.1).elim (fun h ↦ by rw [← h, hx'_eq])
      (fun h ↦ (hx'_gt_a t ⟨h, htx.2⟩).le),
    (eq_or_lt_of_le htx.2).elim (fun h ↦ by rw [h, hx''_eq])
      (fun h ↦ (hx''_lt_b t ⟨hx'_mem.1.1.trans htx.1, h⟩).le)⟩

/-- **Continuous Scalar/Angular Subinterval Extraction**: given a continuous function
$\theta : [0, 1] \to \mathbb{R}$ and $a < b$ with $\theta(t_0) \le a$ and $b \le \theta(t_1)$ for
some $t_0, t_1 \in [0, 1]$, there exist $t' \le t''$ in $[0, 1]$ such that
$\theta([t', t'']) \subseteq [a, b]$ and either $(\theta(t') = a, \theta(t'') = b)$ or
$(\theta(t') = b, \theta(t'') = a)$. -/
theorem exists_Icc_mapsTo_Icc_endpoints {θ : unitInterval → ℝ} (hθ : Continuous θ)
    {a b : ℝ} (hab : a < b) (hlo : ∃ t₀, θ t₀ ≤ a) (hhi : ∃ t₁, b ≤ θ t₁) :
    ∃ t' t'' : unitInterval, t' ≤ t'' ∧ θ '' Icc t' t'' ⊆ Icc a b ∧
      ((θ t' = a ∧ θ t'' = b) ∨ (θ t' = b ∧ θ t'' = a)) := by
  obtain ⟨t₀, ht₀⟩ := hlo; obtain ⟨t₁, ht₁⟩ := hhi
  have hne : t₀ ≠ t₁ := fun h ↦ by subst h; linarith
  rcases lt_or_gt_of_ne hne with ht₀₁ | ht₁₀
  · obtain ⟨t', t'', htt, himg, ha, hb⟩ := exists_Icc_mapsTo_Icc_of_lt hθ hab ht₀₁ ht₀ ht₁
    exact ⟨t', t'', htt, himg, Or.inl ⟨ha, hb⟩⟩
  · have hσ : Continuous (unitInterval.symm : unitInterval → unitInterval) :=
      (continuous_const.sub continuous_subtype_val).subtype_mk _
    have ht₀₁' : unitInterval.symm t₀ < unitInterval.symm t₁ := by
      rw [← Subtype.coe_lt_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith [show (t₁ : ℝ) < t₀ from ht₁₀]
    obtain ⟨s', s'', hss, himg, ha, hb⟩ := exists_Icc_mapsTo_Icc_of_lt (hθ.comp hσ) hab ht₀₁'
      (by simpa using ht₀) (by simpa using ht₁)
    let t' := unitInterval.symm s''; let t'' := unitInterval.symm s'
    have htt : t' ≤ t'' := Subtype.coe_le_coe.mp (by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith [show (s' : ℝ) ≤ s'' from hss])
    refine ⟨t', t'', htt, ?_, Or.inr ⟨by simpa [t'] using hb, by simpa [t''] using ha⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    refine himg ⟨unitInterval.symm t, ⟨Subtype.coe_le_coe.mp ?_, Subtype.coe_le_coe.mp ?_⟩, by simp⟩
    · simp only [unitInterval.coe_symm_eq, t''] at ht ⊢
      linarith [show (t : ℝ) ≤ 1 - (s' : ℝ) from ht.2]
    · simp only [unitInterval.coe_symm_eq, t'] at ht ⊢
      linarith [show 1 - (s'' : ℝ) ≤ (t : ℝ) from ht.1]

/-- **Disjoint Subinterval Extraction**: given a continuous function $\theta : [0, 1] \to
\mathbb{R}$ and $a_0 < b_0 < a_1 < b_1$ with $\theta(t_0) \le a_0$ and $b_1 \le \theta(t_1)$,
there exist disjoint closed subintervals $[t_0', t_0'']$ and $[t_1', t_1'']$ in $[0, 1]$ mapped by
$\theta$ into $[a_0, b_0]$ and $[a_1, b_1]$ respectively, with endpoints attaining $\{a_0, b_0\}$
and $\{a_1, b_1\}$. -/
theorem exists_disjoint_Icc_mapsTo_Icc {θ : unitInterval → ℝ} (hθ : Continuous θ)
    {a₀ b₀ a₁ b₁ : ℝ} (hab₀ : a₀ < b₀) (hba : b₀ < a₁) (hab₁ : a₁ < b₁)
    (hlo : ∃ t₀, θ t₀ ≤ a₀) (hhi : ∃ t₁, b₁ ≤ θ t₁) :
    ∃ t₀' t₀'' t₁' t₁'' : unitInterval,
      t₀' ≤ t₀'' ∧ t₁' ≤ t₁'' ∧ Disjoint (Icc t₀' t₀'') (Icc t₁' t₁'') ∧
        θ '' Icc t₀' t₀'' ⊆ Icc a₀ b₀ ∧
        ((θ t₀' = a₀ ∧ θ t₀'' = b₀) ∨ (θ t₀' = b₀ ∧ θ t₀'' = a₀)) ∧
        θ '' Icc t₁' t₁'' ⊆ Icc a₁ b₁ ∧
        ((θ t₁' = a₁ ∧ θ t₁'' = b₁) ∨ (θ t₁' = b₁ ∧ θ t₁'' = a₁)) := by
  obtain ⟨t₀, ht₀⟩ := hlo; obtain ⟨t₁, ht₁⟩ := hhi
  obtain ⟨t₀', t₀'', htt₀, himg₀, hend₀⟩ :=
    exists_Icc_mapsTo_Icc_endpoints hθ hab₀ ⟨t₀, ht₀⟩ ⟨t₁, (hba.trans hab₁).le.trans ht₁⟩
  obtain ⟨t₁', t₁'', htt₁, himg₁, hend₁⟩ :=
    exists_Icc_mapsTo_Icc_endpoints hθ hab₁ ⟨t₀, ht₀.trans (hab₀.trans hba).le⟩ ⟨t₁, ht₁⟩
  have hdisj : Disjoint (Icc t₀' t₀'') (Icc t₁' t₁'') := disjoint_left.mpr fun t ht0 ht1 ↦ by
    have h0 := (himg₀ ⟨t, ht0, rfl⟩).2; have h1 := (himg₁ ⟨t, ht1, rfl⟩).1; linarith
  exact ⟨t₀', t₀'', t₁', t₁'', htt₀, htt₁, hdisj, himg₀, hend₀, himg₁, hend₁⟩

end SubintervalExtraction

section Witnesses

/-- Non-affine parabolic curved `OrientedRectangle` formed by bending `[0, 1]²` along
`(x, y) ↦ (x, y + x ^ 2)`. -/
def parabolicOrientedRectangle : OrientedRectangle where
  base := {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ q.1 ^ 2 ≤ q.2 ∧ q.2 ≤ 1 + q.1 ^ 2}
  homeo :=
    { toFun p := ⟨(p.1.1, p.1.2 + p.1.1 ^ 2), let h := mem_planarUnitSquare_iff.mp p.2
        ⟨h.1, h.2.1, by nlinarith [h.2.2.1], by nlinarith [h.2.2.2]⟩⟩
      invFun q := ⟨(q.1.1, q.1.2 - q.1.1 ^ 2), mem_planarUnitSquare_iff.mpr
        ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2.1], by linarith [q.2.2.2.2]⟩⟩
      left_inv _ := by ext <;> simp
      right_inv _ := by ext <;> simp
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).add
          ((continuous_fst.comp continuous_subtype_val).pow 2))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).sub
          ((continuous_fst.comp continuous_subtype_val).pow 2))).subtype_mk _ }

/-- The curved rectangle `parabolicOrientedRectangle.base` is not convex (hence non-affine). -/
theorem not_convex_parabolicOrientedRectangle_base :
    ¬ Convex ℝ parabolicOrientedRectangle.base := fun hconv ↦ by
  have h01 : (0, 1) ∈ parabolicOrientedRectangle.base := by
    dsimp [parabolicOrientedRectangle]; norm_num
  have h12 : (1, 2) ∈ parabolicOrientedRectangle.base := by
    dsimp [parabolicOrientedRectangle]; norm_num
  have hmid := hconv h01 h12 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp [parabolicOrientedRectangle] at hmid; norm_num at hmid

/-- Positive fixed-point crossing witness for `exists_fixedPt_of_stretches_unitSquare` on the
vertical slab `M = [1/4, 3/4] × [0, 1]` under `g(x, y) = (2(x - 1/4), y/2 + 1/4)`. -/
theorem exists_fixedPt_stretches_unitSquare_witness :
    ∃ p ∈ (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1),
      (fun q : ℝ × ℝ ↦ (2 * (q.1 - 1 / 4), (1 / 2 : ℝ) * q.2 + 1 / 4)) p = p := by
  let M : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ (2 * (q.1 - 1 / 4), (1 / 2 : ℝ) * q.2 + 1 / 4)
  refine exists_fixedPt_of_stretches_unitSquare (isCompact_Icc.prod isCompact_Icc)
    (fun _ hp ↦ mem_planarUnitSquare_iff.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2], hp.2⟩)
    (Continuous.continuousOn (by fun_prop))
    (fun _ hp ↦ mem_planarUnitSquare_iff.mpr ⟨by dsimp [g]; linarith [hp.1.1],
      by dsimp [g]; linarith [hp.1.2], by dsimp [g]; linarith [hp.2.1],
      by dsimp [g]; linarith [hp.2.2]⟩)
    (fun γ hγ hγ_range hγ0 hγ1 ↦ ?_)
  obtain ⟨t', t'', htt, himg, hend⟩ := exists_Icc_mapsTo_Icc_endpoints (continuous_fst.comp hγ)
    (a := 1 / 4) (b := 3 / 4) (by norm_num)
    ⟨0, by dsimp; linarith [(mem_unitSquareLeft_iff.mp hγ0).1]⟩
    ⟨1, by dsimp; linarith [(mem_unitSquareRight_iff.mp hγ1).1]⟩
  have hyt' := mem_planarUnitSquare_iff.mp (hγ_range ⟨t', rfl⟩)
  have hyt'' := mem_planarUnitSquare_iff.mp (hγ_range ⟨t'', rfl⟩)
  refine ⟨t', t'', htt, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨himg ⟨t, ht, rfl⟩, (mem_planarUnitSquare_iff.mp (hγ_range ⟨t, rfl⟩)).2.2⟩
  rcases hend with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl ⟨mem_unitSquareLeft_iff.mpr ⟨by dsimp [g] at *; linarith,
      by dsimp [g]; linarith [hyt'.2.2.1], by dsimp [g]; linarith [hyt'.2.2.2]⟩,
      mem_unitSquareRight_iff.mpr ⟨by dsimp [g] at *; linarith,
        by dsimp [g]; linarith [hyt''.2.2.1], by dsimp [g]; linarith [hyt''.2.2.2]⟩⟩
  · exact Or.inr ⟨mem_unitSquareRight_iff.mpr ⟨by dsimp [g] at *; linarith,
      by dsimp [g]; linarith [hyt'.2.2.1], by dsimp [g]; linarith [hyt'.2.2.2]⟩,
      mem_unitSquareLeft_iff.mpr ⟨by dsimp [g] at *; linarith,
        by dsimp [g]; linarith [hyt''.2.2.1], by dsimp [g]; linarith [hyt''.2.2.2]⟩⟩

/-- Negative path-avoidance witness: the closed set
`Z = ([0, 1] × [0, 1/3]) ∪ ([0, 1] × [2/3, 1]) ⊆ planarUnitSquare` meets both `unitSquareBottom` and
`unitSquareTop`, yet is avoided by `t ↦ (t, 1/2)` and contains no continuum meeting both sides. -/
theorem exists_path_avoiding_horizontal_gap_witness :
    let Z : Set (ℝ × ℝ) :=
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 3)) ∪ (Icc (0 : ℝ) 1 ×ˢ Icc (2 / 3 : ℝ) 1)
    IsClosed Z ∧ Z ⊆ planarUnitSquare ∧
      (Z ∩ unitSquareBottom).Nonempty ∧ (Z ∩ unitSquareTop).Nonempty ∧
      (∃ γ : unitInterval → ℝ × ℝ, Continuous γ ∧ range γ ⊆ planarUnitSquare ∧
        γ 0 ∈ unitSquareLeft ∧ γ 1 ∈ unitSquareRight ∧ range γ ∩ Z = ∅) ∧
      ¬ ∃ C ⊆ Z, IsContinuum C ∧
        (C ∩ unitSquareBottom).Nonempty ∧ (C ∩ unitSquareTop).Nonempty := by
  intro Z
  refine ⟨(isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc), ?_,
    ⟨(0, 0), Or.inl ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩,
      mem_unitSquareBottom_iff.mpr ⟨le_rfl, zero_le_one, rfl⟩⟩,
    ⟨(0, 1), Or.inr ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, le_rfl⟩⟩,
      mem_unitSquareTop_iff.mpr ⟨le_rfl, zero_le_one, rfl⟩⟩, ?_, ?_⟩
  · rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mem_planarUnitSquare_iff.mpr ⟨h1.1, h1.2, h2.1, by linarith [h2.2]⟩
    · exact mem_planarUnitSquare_iff.mpr ⟨h1.1, h1.2, by linarith [h2.1], h2.2⟩
  · refine ⟨fun t ↦ ((t : ℝ), 1 / 2), (continuous_subtype_val.prodMk continuous_const), ?_,
      mem_unitSquareLeft_iff.mpr ⟨rfl, by norm_num, by norm_num⟩,
      mem_unitSquareRight_iff.mpr ⟨rfl, by norm_num, by norm_num⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩; exact mem_planarUnitSquare_iff.mpr ⟨t.2.1, t.2.2, by norm_num, by norm_num⟩
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨t, rfl⟩, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> linarith [h2.1, h2.2]
  · rintro ⟨C, hCZ, hC, ⟨p₀, hp₀C, hp₀B⟩, ⟨p₁, hp₁C, hp₁T⟩⟩
    obtain ⟨q, _, hq_lt, hq_gt⟩ := hC.isPreconnected
      {p : ℝ × ℝ | p.2 < 1 / 2} {p : ℝ × ℝ | 1 / 2 < p.2}
      (isOpen_Iio.preimage continuous_snd) (isOpen_Ioi.preimage continuous_snd)
      (fun p hpC ↦ (hCZ hpC).elim (fun ⟨_, h2⟩ ↦ Or.inl (by change p.2 < 1 / 2; linarith [h2.2]))
        (fun ⟨_, h2⟩ ↦ Or.inr (by change 1 / 2 < p.2; linarith [h2.1])))
      ⟨p₀, hp₀C, by change p₀.2 < 1 / 2; rw [(mem_unitSquareBottom_iff.mp hp₀B).2.2]; norm_num⟩
      ⟨p₁, hp₁C, by change 1 / 2 < p₁.2; rw [(mem_unitSquareTop_iff.mp hp₁T).2.2]; norm_num⟩
    have hlt : q.2 < 1 / 2 := hq_lt; have hgt : 1 / 2 < q.2 := hq_gt; exact lt_asymm hlt hgt

/-- Witness for `exists_disjoint_Icc_mapsTo_Icc` on `unitInterval` using `t ↦ (t : ℝ)` across
`[1/8, 3/8]` and `[5/8, 7/8]`. -/
theorem exists_disjoint_Icc_mapsTo_Icc_witness :
    ∃ t₀' t₀'' t₁' t₁'' : unitInterval,
      t₀' ≤ t₀'' ∧ t₁' ≤ t₁'' ∧ Disjoint (Icc t₀' t₀'') (Icc t₁' t₁'') ∧
        (fun t : unitInterval ↦ (t : ℝ)) '' Icc t₀' t₀'' ⊆ Icc (1 / 8 : ℝ) (3 / 8) ∧
        (fun t : unitInterval ↦ (t : ℝ)) '' Icc t₁' t₁'' ⊆ Icc (5 / 8 : ℝ) (7 / 8) := by
  obtain ⟨t₀', t₀'', t₁', t₁'', htt₀, htt₁, hdisj, himg₀, _, himg₁, _⟩ :=
    exists_disjoint_Icc_mapsTo_Icc continuous_subtype_val
      (a₀ := 1 / 8) (b₀ := 3 / 8) (a₁ := 5 / 8) (b₁ := 7 / 8)
      (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  exact ⟨t₀', t₀'', t₁', t₁'', htt₀, htt₁, hdisj, himg₀, himg₁⟩

end Witnesses

end TopologicalSpace
