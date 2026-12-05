module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic

/-!
# Elementary Intervals and Elementary Cubes in Euclidean Space

This module develops the geometric building blocks of cubical sets in Euclidean space
`EuclideanSpace ℝ ι`:

1. **Elementary intervals (`PaperLib.ElementaryInterval`)**: degenerate intervals `[a, a] = {a}`
   and unit intervals `[a, a + 1]` for `a : ℤ`, equipped with `SetLike`, midpoint inclusion, face
   order `≤`, computable intersection, and open `1/3`-thickenings.
2. **Elementary cubes (`PaperLib.ElementaryCube ι`)**: Cartesian products `∏ i, Q i` in
   `EuclideanSpace ℝ ι`, equipped with `SetLike`, midpoint inclusion, face order `≤`,
   combinatorial dimension, codimension-`1` facets, convexity, compactness, closedness,
   connectedness, finite face sets, and order-isomorphism with faces below `Q.topSubcube`.

## Main definitions

* `PaperLib.ElementaryInterval`, `PaperLib.ElementaryInterval.point`,
  `PaperLib.ElementaryInterval.unit`, `PaperLib.ElementaryInterval.upperBase`,
  `PaperLib.ElementaryInterval.midpoint`, `PaperLib.ElementaryInterval.lowerFace`,
  `PaperLib.ElementaryInterval.upperFace`, `PaperLib.ElementaryInterval.inter?`,
  `PaperLib.ElementaryInterval.thicken`.
* `PaperLib.ElementaryCube`, `PaperLib.ElementaryCube.midpoint`,
  `PaperLib.ElementaryCube.lowerVertex`, `PaperLib.ElementaryCube.facet`,
  `PaperLib.ElementaryCube.thicken`, `PaperLib.ElementaryCube.freeFinset`,
  `PaperLib.ElementaryCube.dim`, `PaperLib.ElementaryCube.inter?`,
  `PaperLib.ElementaryCube.topSubcube`, `PaperLib.ElementaryCube.subface`,
  `PaperLib.ElementaryCube.toSubcubeBelow`, `PaperLib.ElementaryCube.facesFinset`.

## Main results

* `PaperLib.ElementaryInterval.midpoint_mem_iff`, `PaperLib.ElementaryInterval.coe_inter?`,
  `PaperLib.ElementaryInterval.thicken_inter_thicken_eq`.
* `PaperLib.ElementaryCube.midpoint_mem_iff`, `PaperLib.ElementaryCube.le_iff_forall_le`,
  `PaperLib.ElementaryCube.convex`, `PaperLib.ElementaryCube.isCompact`,
  `PaperLib.ElementaryCube.isClosed`, `PaperLib.ElementaryCube.isPathConnected`,
  `PaperLib.ElementaryCube.isConnected`, `PaperLib.ElementaryCube.coe_inter?`,
  `PaperLib.ElementaryCube.thicken_inter_thicken_eq`,
  `PaperLib.ElementaryCube.subface_toSubcubeBelow`,
  `PaperLib.ElementaryCube.toSubcubeBelow_subface`,
  `PaperLib.ElementaryCube.subface_le_subface_iff`,
  `PaperLib.ElementaryCube.mem_facesFinset_iff`.

## References

* Tomasz Kaczyński, Konstantin Mischaikow, and Marian Mrozek, *Computational Homology*,
  Applied Mathematical Sciences, vol. 157, Springer, New York, 2004,
  doi:10.1007/b97315.
-/

public section

namespace PaperLib

open Set

/-! ### 1. Elementary Intervals in `ℝ` -/

/-- An **elementary interval** in `ℝ`: either a degenerate singleton `{a} = [a, a]`
(`isNondegen = false`) or a unit interval `[a, a + 1]` (`isNondegen = true`), for `a : ℤ`. -/
@[ext]
structure ElementaryInterval where
  /-- Left integer endpoint of the interval. -/
  base : ℤ
  /-- Non-degeneracy flag: `false` for `{base}`, `true` for `[base, base + 1]`. -/
  isNondegen : Bool
  deriving DecidableEq

namespace ElementaryInterval

/-- The degenerate elementary interval `{a} = [a, a]`. -/
@[expose] def point (a : ℤ) : ElementaryInterval := ⟨a, false⟩

/-- The unit non-degenerate elementary interval `[a, a + 1]`. -/
@[expose] def unit (a : ℤ) : ElementaryInterval := ⟨a, true⟩

@[simp] lemma point_base (a : ℤ) : (point a).base = a := rfl

@[simp] lemma point_isNondegen (a : ℤ) : (point a).isNondegen = false := rfl

@[simp] lemma unit_base (a : ℤ) : (unit a).base = a := rfl

@[simp] lemma unit_isNondegen (a : ℤ) : (unit a).isNondegen = true := rfl

/-- Every elementary interval is either `point a` or `unit a` for some `a : ℤ`. -/
theorem eq_point_or_unit (I : ElementaryInterval) :
    (∃ a, I = point a) ∨ (∃ a, I = unit a) := by
  rcases I with ⟨a, _ | _⟩
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨a, rfl⟩

/-- Upper integer endpoint: `base` when degenerate, `base + 1` when non-degenerate. -/
@[expose] def upperBase (I : ElementaryInterval) : ℤ :=
  if I.isNondegen then I.base + 1 else I.base

/-- Definitional expansion of `ElementaryInterval.upperBase`. -/
lemma upperBase_def (I : ElementaryInterval) :
    I.upperBase = if I.isNondegen then I.base + 1 else I.base := rfl

@[simp] lemma upperBase_point (a : ℤ) : (point a).upperBase = a := rfl

@[simp] lemma upperBase_unit (a : ℤ) : (unit a).upperBase = a + 1 := rfl

/-- The underlying closed interval `[(I.base : ℝ), (I.upperBase : ℝ)]` of `I` in `ℝ`. -/
@[expose] def carrier (I : ElementaryInterval) : Set ℝ :=
  if I.isNondegen then Icc (I.base : ℝ) ((I.base : ℝ) + 1) else {(I.base : ℝ)}

/-- `SetLike` instance identifying `ElementaryInterval` with its subset of `ℝ`. -/
instance instSetLike : SetLike ElementaryInterval ℝ where
  coe := carrier
  coe_injective I J h := by
    change carrier I = carrier J at h
    rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases J.eq_point_or_unit with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [carrier, point, Bool.false_eq_true, ↓reduceIte, Set.singleton_eq_singleton_iff,
        Int.cast_inj] at h
      subst h; rfl
    · simp only [carrier, point, unit, Bool.false_eq_true, ↓reduceIte] at h
      have h1 : (b : ℝ) ∈ ({(a : ℝ)} : Set ℝ) := h ▸ left_mem_Icc.mpr (by linarith)
      have h2 : (b : ℝ) + 1 ∈ ({(a : ℝ)} : Set ℝ) := h ▸ right_mem_Icc.mpr (by linarith)
      rw [mem_singleton_iff] at h1 h2
      linarith
    · simp only [carrier, point, unit, Bool.false_eq_true, ↓reduceIte] at h
      have h1 : (a : ℝ) ∈ ({(b : ℝ)} : Set ℝ) := h.symm ▸ left_mem_Icc.mpr (by linarith)
      have h2 : (a : ℝ) + 1 ∈ ({(b : ℝ)} : Set ℝ) := h.symm ▸ right_mem_Icc.mpr (by linarith)
      rw [mem_singleton_iff] at h1 h2
      linarith
    · simp only [carrier, unit, ↓reduceIte] at h
      have h1 : (a : ℝ) ∈ Icc (b : ℝ) ((b : ℝ) + 1) := h ▸ left_mem_Icc.mpr (by linarith)
      have h2 : (b : ℝ) ∈ Icc (a : ℝ) ((a : ℝ) + 1) := h.symm ▸ left_mem_Icc.mpr (by linarith)
      have hab : a ≤ b := Int.cast_le.mp h2.1
      have hba : b ≤ a := Int.cast_le.mp h1.1
      obtain rfl : a = b := le_antisymm hab hba
      rfl

/-- Characterization of membership in `point a`. -/
@[simp, grind =]
theorem mem_point_iff {a : ℤ} {x : ℝ} : x ∈ point a ↔ x = (a : ℝ) := by
  change x ∈ carrier (point a) ↔ x = (a : ℝ)
  simp [carrier, point]

/-- Characterization of membership in `unit a`. -/
@[simp, grind =]
theorem mem_unit_iff {a : ℤ} {x : ℝ} :
    x ∈ unit a ↔ (a : ℝ) ≤ x ∧ x ≤ (a : ℝ) + 1 := by
  change x ∈ carrier (unit a) ↔ _
  simp [carrier, unit]

/-- Coercing `I : ElementaryInterval` equals `Icc (I.base : ℝ) (I.upperBase : ℝ)`. -/
theorem coe_eq_Icc (I : ElementaryInterval) :
    (I : Set ℝ) = Icc (I.base : ℝ) (I.upperBase : ℝ) := by
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · ext x; simp [SetLike.mem_coe, le_antisymm_iff]
  · ext x; simp [SetLike.mem_coe]

/-- Every elementary interval is convex in `ℝ`. -/
theorem convex (I : ElementaryInterval) : Convex ℝ (I : Set ℝ) := by
  rw [coe_eq_Icc]
  exact convex_Icc _ _

/-- Every elementary interval is compact in `ℝ`. -/
theorem isCompact (I : ElementaryInterval) : IsCompact (I : Set ℝ) := by
  rw [coe_eq_Icc]
  exact isCompact_Icc

/-- Every elementary interval is closed in `ℝ`. -/
theorem isClosed (I : ElementaryInterval) : IsClosed (I : Set ℝ) :=
  I.isCompact.isClosed

/-- Every elementary interval is nonempty. -/
theorem nonempty (I : ElementaryInterval) : (I : Set ℝ).Nonempty := by
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨a, mem_point_iff.mpr rfl⟩
  · exact ⟨a, mem_unit_iff.mpr ⟨le_rfl, by linarith⟩⟩

/-- Canonical midpoint of an elementary interval: `a` for `{a}` and `a + 1/2` for `[a, a + 1]`. -/
@[expose] noncomputable def midpoint (I : ElementaryInterval) : ℝ :=
  if I.isNondegen then (I.base : ℝ) + 1 / 2 else (I.base : ℝ)

/-- Definitional expansion of `ElementaryInterval.midpoint`. -/
lemma midpoint_def (I : ElementaryInterval) :
    I.midpoint = if I.isNondegen then (I.base : ℝ) + 1 / 2 else (I.base : ℝ) := rfl

@[simp] lemma midpoint_point (a : ℤ) : (point a).midpoint = (a : ℝ) := rfl

@[simp] lemma midpoint_unit (a : ℤ) : (unit a).midpoint = (a : ℝ) + 1 / 2 := rfl

/-- Every elementary interval contains its midpoint. -/
theorem midpoint_mem (I : ElementaryInterval) : I.midpoint ∈ (I : Set ℝ) := by
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp [SetLike.mem_coe]
  · simp only [SetLike.mem_coe, midpoint_unit, mem_unit_iff]
    constructor <;> linarith

/-- **Midpoint inclusion lemma**: `I.midpoint ∈ (J : Set ℝ)` iff `(I : Set ℝ) ⊆ (J : Set ℝ)`. -/
theorem midpoint_mem_iff {I J : ElementaryInterval} :
    I.midpoint ∈ (J : Set ℝ) ↔ (I : Set ℝ) ⊆ (J : Set ℝ) := by
  constructor
  · intro hmem x hx
    rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases J.eq_point_or_unit with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [SetLike.mem_coe, midpoint_point, mem_point_iff] at hmem hx ⊢
      exact hx.trans hmem
    · simp only [SetLike.mem_coe, midpoint_point, mem_unit_iff] at hmem ⊢
      simp only [SetLike.mem_coe, mem_point_iff] at hx
      rwa [hx]
    · simp only [SetLike.mem_coe, midpoint_unit, mem_point_iff] at hmem
      exfalso
      have h2z : 2 * a + 1 = 2 * b := by
        exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = 2 * b)
      omega
    · simp only [SetLike.mem_coe, midpoint_unit, mem_unit_iff] at hmem ⊢
      have hba : (b : ℝ) ≤ (a : ℝ) + 1 / 2 := hmem.1
      have hab : (a : ℝ) + 1 / 2 ≤ (b : ℝ) + 1 := hmem.2
      have h2ba : 2 * b ≤ 2 * a + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * b ≤ 2 * a + 1)
      have h2ab : 2 * a + 1 ≤ 2 * b + 2 := by
        exact_mod_cast (by linarith : (2 : ℝ) * a + 1 ≤ 2 * b + 2)
      obtain rfl : a = b := by omega
      exact mem_unit_iff.mp hx
  · intro hsub
    exact hsub I.midpoint_mem

/-- Face inclusion partial order on `ElementaryInterval`, matching set inclusion in `ℝ`. -/
instance instPartialOrder : PartialOrder ElementaryInterval :=
  PartialOrder.lift (fun I : ElementaryInterval ↦ (I : Set ℝ)) SetLike.coe_injective

/-- Characterization of `I ≤ J` as inclusion in `ℝ`. -/
@[simp]
theorem le_iff_subset {I J : ElementaryInterval} : I ≤ J ↔ (I : Set ℝ) ⊆ (J : Set ℝ) := Iff.rfl

/-- Characterization of `I ≤ J` via midpoint membership. -/
theorem le_iff_midpoint_mem {I J : ElementaryInterval} : I ≤ J ↔ I.midpoint ∈ (J : Set ℝ) :=
  midpoint_mem_iff.symm

/-- Lower endpoint face `point I.base ≤ I`. -/
@[expose] def lowerFace (I : ElementaryInterval) : ElementaryInterval := point I.base

/-- Upper endpoint face `point I.upperBase ≤ I`. -/
@[expose] def upperFace (I : ElementaryInterval) : ElementaryInterval := point I.upperBase

@[simp] lemma lowerFace_base (I : ElementaryInterval) : I.lowerFace.base = I.base := rfl

@[simp] lemma lowerFace_isNondegen (I : ElementaryInterval) : I.lowerFace.isNondegen = false := rfl

@[simp] lemma upperFace_base (I : ElementaryInterval) : I.upperFace.base = I.upperBase := rfl

@[simp] lemma upperFace_isNondegen (I : ElementaryInterval) : I.upperFace.isNondegen = false := rfl

/-- The lower endpoint `I.lowerFace` is a sub-interval of `I`. -/
theorem lowerFace_le (I : ElementaryInterval) : I.lowerFace ≤ I := by
  rw [le_iff_midpoint_mem]
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [lowerFace, SetLike.mem_coe]

/-- The upper endpoint `I.upperFace` is a sub-interval of `I`. -/
theorem upperFace_le (I : ElementaryInterval) : I.upperFace ≤ I := by
  rw [le_iff_midpoint_mem]
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [upperFace, SetLike.mem_coe]

/-- Computable intersection of two elementary intervals in `ℝ`, returning `none` if disjoint. -/
@[expose] def inter? (I J : ElementaryInterval) : Option ElementaryInterval :=
  match I.isNondegen, J.isNondegen with
  | false, false => if I.base = J.base then some (point I.base) else none
  | false, true =>
      if I.base = J.base ∨ I.base = J.base + 1 then some (point I.base) else none
  | true, false =>
      if J.base = I.base ∨ J.base = I.base + 1 then some (point J.base) else none
  | true, true =>
      if I.base = J.base then some (unit I.base)
      else if I.base + 1 = J.base then some (point J.base)
      else if J.base + 1 = I.base then some (point I.base)
      else none

/-- Correctness of `ElementaryInterval.inter?`: its realization is `(I : Set ℝ) ∩ (J : Set ℝ)`. -/
theorem coe_inter? (I J : ElementaryInterval) :
    (I.inter? J).elim (∅ : Set ℝ) (fun K ↦ (K : Set ℝ)) = (I : Set ℝ) ∩ (J : Set ℝ) := by
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases J.eq_point_or_unit with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · by_cases hab : a = b
    · subst hab; ext x; simp [inter?]
    · rw [show (point a).inter? (point b) = none by simp [inter?, hab], Option.elim_none,
        eq_comm, eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      simp only [SetLike.mem_coe, mem_point_iff] at hxa hxb
      exact hab (Int.cast_injective (hxa.symm.trans hxb))
  · by_cases h : a = b ∨ a = b + 1
    · rw [show (point a).inter? (unit b) = some (point a) by simp [inter?, h], Option.elim_some]
      ext x
      simp only [SetLike.mem_coe, mem_inter_iff, mem_point_iff, mem_unit_iff]
      refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
      subst hx
      rcases h with rfl | rfl <;> constructor <;> push_cast <;> linarith
    · rw [show (point a).inter? (unit b) = none by simp [inter?, h], Option.elim_none,
        eq_comm, eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      simp only [SetLike.mem_coe, mem_point_iff] at hxa
      simp only [SetLike.mem_coe, mem_unit_iff] at hxb
      subst hxa
      have hba : b ≤ a := Int.cast_le.mp hxb.1
      have hab1 : a ≤ b + 1 := by exact_mod_cast hxb.2
      omega
  · by_cases h : b = a ∨ b = a + 1
    · rw [show (unit a).inter? (point b) = some (point b) by simp [inter?, h], Option.elim_some]
      ext x
      simp only [SetLike.mem_coe, mem_inter_iff, mem_unit_iff, mem_point_iff]
      refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
      subst hx
      rcases h with rfl | rfl <;> constructor <;> push_cast <;> linarith
    · rw [show (unit a).inter? (point b) = none by simp [inter?, h], Option.elim_none,
        eq_comm, eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      simp only [SetLike.mem_coe, mem_unit_iff] at hxa
      simp only [SetLike.mem_coe, mem_point_iff] at hxb
      subst hxb
      have hab : a ≤ b := Int.cast_le.mp hxa.1
      have hba1 : b ≤ a + 1 := by exact_mod_cast hxa.2
      omega
  · by_cases h1 : a = b
    · subst h1; ext x; simp [inter?]
    · by_cases h2 : a + 1 = b
      · rw [show (unit a).inter? (unit b) = some (point b) by simp [inter?, h1, h2],
          Option.elim_some]
        ext x
        simp only [SetLike.mem_coe, mem_point_iff, mem_inter_iff, mem_unit_iff]
        have h2' : (b : ℝ) = (a : ℝ) + 1 := by exact_mod_cast h2.symm
        rw [h2']
        constructor
        · intro hx; subst hx; exact ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
        · rintro ⟨ha, hb⟩; linarith
      · by_cases h3 : b + 1 = a
        · rw [show (unit a).inter? (unit b) = some (point a) by simp [inter?, h1, h2, h3],
            Option.elim_some]
          ext x
          simp only [SetLike.mem_coe, mem_point_iff, mem_inter_iff, mem_unit_iff]
          have h3' : (a : ℝ) = (b : ℝ) + 1 := by exact_mod_cast h3.symm
          rw [h3']
          constructor
          · intro hx; subst hx; exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
          · rintro ⟨ha, hb⟩; linarith
        · rw [show (unit a).inter? (unit b) = none by simp [inter?, h1, h2, h3], Option.elim_none,
            eq_comm, eq_empty_iff_forall_notMem]
          rintro x ⟨ha, hb⟩
          simp only [SetLike.mem_coe, mem_unit_iff] at ha hb
          have hba1 : b ≤ a + 1 := by exact_mod_cast (ha.2.trans' hb.1)
          have hab1 : a ≤ b + 1 := by exact_mod_cast (hb.2.trans' ha.1)
          omega

/-- Open `1/3`-thickening `((I.base : ℝ) - 1/3, (I.upperBase : ℝ) + 1/3)` of `I` in `ℝ`. -/
@[expose] noncomputable def thicken (I : ElementaryInterval) : Set ℝ :=
  Ioo ((I.base : ℝ) - 1 / 3) ((I.upperBase : ℝ) + 1 / 3)

/-- `I.thicken` is open in `ℝ`. -/
theorem isOpen_thicken (I : ElementaryInterval) : IsOpen I.thicken :=
  isOpen_Ioo

/-- `(I : Set ℝ) ⊆ I.thicken`. -/
theorem subset_thicken (I : ElementaryInterval) : (I : Set ℝ) ⊆ I.thicken := by
  intro x hx
  rw [coe_eq_Icc] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma mem_thicken_point_iff {a : ℤ} {x : ℝ} :
    x ∈ (point a).thicken ↔ (a : ℝ) - 1 / 3 < x ∧ x < (a : ℝ) + 1 / 3 := by
  simp [thicken, upperBase_point]

private lemma mem_thicken_unit_iff {a : ℤ} {x : ℝ} :
    x ∈ (unit a).thicken ↔ (a : ℝ) - 1 / 3 < x ∧ x < (a : ℝ) + 1 + 1 / 3 := by
  simp [thicken, upperBase_unit]

/-- Two `1/3`-thickenings `I.thicken` and `J.thicken` intersect if and only if `I` and `J`
intersect, in which case `I.thicken ∩ J.thicken = (I ∩ J).thicken`. -/
theorem thicken_inter_thicken_eq (I J : ElementaryInterval) :
    I.thicken ∩ J.thicken = (I.inter? J).elim (∅ : Set ℝ) (fun K ↦ K.thicken) := by
  rcases I.eq_point_or_unit with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases J.eq_point_or_unit with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · by_cases hab : a = b
    · subst hab; ext x; simp [inter?]
    · rw [show (point a).inter? (point b) = none by simp [inter?, hab], Option.elim_none,
        eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      rw [mem_thicken_point_iff] at hxa hxb
      have h1 : 3 * b - 1 < 3 * a + 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) * b - 1 < 3 * a + 1)
      have h2 : 3 * a - 1 < 3 * b + 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) * a - 1 < 3 * b + 1)
      omega
  · by_cases h : a = b ∨ a = b + 1
    · rw [show (point a).inter? (unit b) = some (point a) by simp [inter?, h], Option.elim_some]
      ext x
      simp only [mem_inter_iff, mem_thicken_point_iff, mem_thicken_unit_iff]
      rcases h with rfl | rfl <;> constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, ⟨h1, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; push_cast at h1 h2 ⊢; exact ⟨⟨h1, h2⟩, ⟨by linarith, h2⟩⟩
    · rw [show (point a).inter? (unit b) = none by simp [inter?, h], Option.elim_none,
        eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      rw [mem_thicken_point_iff] at hxa
      rw [mem_thicken_unit_iff] at hxb
      have h1 : 3 * b - 1 < 3 * a + 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) * b - 1 < 3 * a + 1)
      have h2 : 3 * a - 1 < 3 * (b + 1) + 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) * a - 1 < 3 * ((b : ℝ) + 1) + 1)
      omega
  · by_cases h : b = a ∨ b = a + 1
    · rw [show (unit a).inter? (point b) = some (point b) by simp [inter?, h], Option.elim_some]
      ext x
      simp only [mem_inter_iff, mem_thicken_unit_iff, mem_thicken_point_iff]
      rcases h with rfl | rfl <;> constructor
      · rintro ⟨_, ⟨h1, h2⟩⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, ⟨h1, h2⟩⟩
      · rintro ⟨_, ⟨h1, h2⟩⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; push_cast at h1 h2 ⊢; exact ⟨⟨by linarith, h2⟩, ⟨h1, h2⟩⟩
    · rw [show (unit a).inter? (point b) = none by simp [inter?, h], Option.elim_none,
        eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      rw [mem_thicken_unit_iff] at hxa
      rw [mem_thicken_point_iff] at hxb
      have h1 : 3 * a - 1 < 3 * b + 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) * a - 1 < 3 * b + 1)
      have h2 : 3 * b - 1 < 3 * (a + 1) + 1 := by
        exact_mod_cast (by linarith : (3 : ℝ) * b - 1 < 3 * ((a : ℝ) + 1) + 1)
      omega
  · by_cases h1 : a = b
    · subst h1; ext x; simp [inter?]
    · by_cases h2 : a + 1 = b
      · rw [show (unit a).inter? (unit b) = some (point b) by simp [inter?, h1, h2],
          Option.elim_some]
        ext x
        simp only [mem_inter_iff, mem_thicken_unit_iff, mem_thicken_point_iff]
        have h2' : (b : ℝ) = (a : ℝ) + 1 := by exact_mod_cast h2.symm
        rw [h2']
        constructor
        · rintro ⟨⟨_, ha2⟩, ⟨hb1, _⟩⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · by_cases h3 : b + 1 = a
        · rw [show (unit a).inter? (unit b) = some (point a) by simp [inter?, h1, h2, h3],
            Option.elim_some]
          ext x
          simp only [mem_inter_iff, mem_thicken_unit_iff, mem_thicken_point_iff]
          have h3' : (a : ℝ) = (b : ℝ) + 1 := by exact_mod_cast h3.symm
          rw [h3']
          constructor
          · rintro ⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩; exact ⟨by linarith, by linarith⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rw [show (unit a).inter? (unit b) = none by simp [inter?, h1, h2, h3], Option.elim_none,
            eq_empty_iff_forall_notMem]
          rintro x ⟨hxa, hxb⟩
          rw [mem_thicken_unit_iff] at hxa hxb
          have ha1 : 3 * a - 1 < 3 * (b + 1) + 1 := by
            exact_mod_cast (by linarith : (3 : ℝ) * a - 1 < 3 * ((b : ℝ) + 1) + 1)
          have hb1 : 3 * b - 1 < 3 * (a + 1) + 1 := by
            exact_mod_cast (by linarith : (3 : ℝ) * b - 1 < 3 * ((a : ℝ) + 1) + 1)
          omega

end ElementaryInterval

/-! ### 2. Elementary Cubes in `EuclideanSpace ℝ ι` -/

/-- An **elementary cube** in `EuclideanSpace ℝ ι`: a Cartesian product `∏ i, Q.coord i` of
elementary intervals. -/
structure ElementaryCube (ι : Type*) where
  /-- Coordinate elementary interval at each index `i : ι`. -/
  coord : ι → ElementaryInterval

namespace ElementaryCube

section Core

variable {ι : Type*}

/-- Function coercion from `ElementaryCube ι` to `ι → ElementaryInterval`. -/
instance instCoeFun : CoeFun (ElementaryCube ι) (fun _ ↦ ι → ElementaryInterval) where
  coe := ElementaryCube.coord

@[simp] lemma coe_mk (f : ι → ElementaryInterval) (i : ι) :
    (⟨f⟩ : ElementaryCube ι) i = f i := rfl

/-- Two elementary cubes are equal iff they agree on every coordinate. -/
@[ext (iff := false)]
theorem ext {Q P : ElementaryCube ι} (h : ∀ i, Q i = P i) : Q = P := by
  cases Q
  cases P
  congr 1
  exact funext h

/-- Two elementary cubes are equal iff they agree on every coordinate. -/
theorem ext_iff {Q P : ElementaryCube ι} : Q = P ↔ ∀ i, Q i = P i :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- `SetLike` instance embedding `ElementaryCube ι` into `Set (EuclideanSpace ℝ ι)` as the
Cartesian product `∏ i, (Q i : Set ℝ)`. -/
instance instSetLike : SetLike (ElementaryCube ι) (EuclideanSpace ℝ ι) where
  coe Q := {x | ∀ i, x i ∈ (Q i : Set ℝ)}
  coe_injective Q P h := by
    classical
    refine ElementaryCube.ext fun i ↦ SetLike.coe_injective (Set.ext fun r ↦ ?_)
    have htest (A B : ElementaryCube ι)
        (heq : ({x : EuclideanSpace ℝ ι | ∀ j, x j ∈ (A j : Set ℝ)}) =
          {x | ∀ j, x j ∈ (B j : Set ℝ)})
        (hr : r ∈ (A i : Set ℝ)) : r ∈ (B i : Set ℝ) := by
      let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ if j = i then r else (A j).midpoint
      have hxA : x ∈ {z : EuclideanSpace ℝ ι | ∀ j, z j ∈ (A j : Set ℝ)} := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [x] using hr
        · simpa [x, hji] using (A j).midpoint_mem
      have hxB : x ∈ {z : EuclideanSpace ℝ ι | ∀ j, z j ∈ (B j : Set ℝ)} := heq ▸ hxA
      simpa [x] using hxB i
    exact ⟨htest Q P h, htest P Q h.symm⟩

/-- Membership characterization for `ElementaryCube ι`. -/
@[grind =]
theorem mem_coe_iff {Q : ElementaryCube ι} {x : EuclideanSpace ℝ ι} :
    x ∈ Q ↔ ∀ i, x i ∈ (Q i : Set ℝ) := Iff.rfl

/-- Canonical midpoint of `Q : ElementaryCube ι` in `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def midpoint (Q : ElementaryCube ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (Q i).midpoint

/-- Coordinate evaluation of `ElementaryCube.midpoint`. -/
@[simp, grind =]
lemma midpoint_apply (Q : ElementaryCube ι) (i : ι) :
    Q.midpoint i = (Q i).midpoint := rfl

/-- Every elementary cube contains its midpoint. -/
theorem midpoint_mem (Q : ElementaryCube ι) : Q.midpoint ∈ (Q : Set (EuclideanSpace ℝ ι)) :=
  fun i ↦ (Q i).midpoint_mem

/-- Every elementary cube is nonempty. -/
theorem nonempty (Q : ElementaryCube ι) : (Q : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨Q.midpoint, Q.midpoint_mem⟩

/-- **Midpoint inclusion lemma for elementary cubes**: `Q.midpoint ∈ (P : Set _)` iff
`(Q : Set _) ⊆ (P : Set _)`. -/
theorem midpoint_mem_iff {Q P : ElementaryCube ι} :
    Q.midpoint ∈ (P : Set (EuclideanSpace ℝ ι)) ↔
      (Q : Set (EuclideanSpace ℝ ι)) ⊆ (P : Set (EuclideanSpace ℝ ι)) := by
  constructor
  · intro hmem x hx i
    exact (ElementaryInterval.midpoint_mem_iff.mp (hmem i)) (hx i)
  · intro hsub
    exact hsub Q.midpoint_mem

/-- Face partial order on `ElementaryCube ι`, matching geometric inclusion in
`EuclideanSpace ℝ ι`. -/
instance instPartialOrder : PartialOrder (ElementaryCube ι) :=
  PartialOrder.lift (fun Q : ElementaryCube ι ↦ (Q : Set (EuclideanSpace ℝ ι)))
    SetLike.coe_injective

/-- Characterization of `Q ≤ P` as geometric inclusion. -/
@[simp]
theorem le_iff_subset {Q P : ElementaryCube ι} :
    Q ≤ P ↔ (Q : Set (EuclideanSpace ℝ ι)) ⊆ (P : Set (EuclideanSpace ℝ ι)) := Iff.rfl

/-- Characterization of `Q ≤ P` via midpoint membership. -/
theorem le_iff_midpoint_mem {Q P : ElementaryCube ι} :
    Q ≤ P ↔ Q.midpoint ∈ (P : Set (EuclideanSpace ℝ ι)) :=
  midpoint_mem_iff.symm

/-- Coordinatewise characterization of face inclusion `Q ≤ P`. -/
theorem le_iff_forall_le {Q P : ElementaryCube ι} : Q ≤ P ↔ ∀ i, Q i ≤ P i := by
  rw [le_iff_midpoint_mem, SetLike.mem_coe, mem_coe_iff]
  exact forall_congr' fun i ↦ ElementaryInterval.le_iff_midpoint_mem.symm

/-- Every elementary cube is convex in `EuclideanSpace ℝ ι`. -/
theorem convex (Q : ElementaryCube ι) : Convex ℝ (Q : Set (EuclideanSpace ℝ ι)) := by
  intro x hx y hy a b ha hb hab i
  exact (Q i).convex (hx i) (hy i) ha hb hab

/-- Lower vertex cube `i ↦ (Q i).lowerFace` of `Q`. -/
@[expose] def lowerVertex (Q : ElementaryCube ι) : ElementaryCube ι :=
  ⟨fun i ↦ (Q i).lowerFace⟩

@[simp]
lemma lowerVertex_apply (Q : ElementaryCube ι) (i : ι) :
    Q.lowerVertex i = (Q i).lowerFace := rfl

/-- `Q.lowerVertex` is a face of `Q`. -/
theorem lowerVertex_le (Q : ElementaryCube ι) : Q.lowerVertex ≤ Q :=
  le_iff_forall_le.mpr fun i ↦ (Q i).lowerFace_le

/-- The `(i, b)`-facet of `Q`, fixing coordinate `i` to its lower (`b = false`) or upper
(`b = true`) endpoint. -/
@[expose] def facet [DecidableEq ι] (Q : ElementaryCube ι) (i : ι) (b : Bool) :
    ElementaryCube ι :=
  ⟨Function.update Q.coord i (if b then (Q i).upperFace else (Q i).lowerFace)⟩

/-- Definitional expansion of `ElementaryCube.facet`. -/
lemma facet_def [DecidableEq ι] (Q : ElementaryCube ι) (i : ι) (b : Bool) :
    Q.facet i b = ⟨Function.update Q.coord i (if b then (Q i).upperFace else (Q i).lowerFace)⟩ :=
  rfl

@[simp, grind =]
theorem facet_apply_self [DecidableEq ι] (Q : ElementaryCube ι) (i : ι) (b : Bool) :
    Q.facet i b i = if b then (Q i).upperFace else (Q i).lowerFace := by
  change Function.update Q.coord i _ i = _
  exact Function.update_self i _ Q.coord

@[grind =]
theorem facet_apply_of_ne [DecidableEq ι] {Q : ElementaryCube ι} {i j : ι} (hji : j ≠ i)
    (b : Bool) : Q.facet i b j = Q j := by
  change Function.update Q.coord i _ j = Q.coord j
  exact Function.update_of_ne hji _ Q.coord

/-- Every facet `Q.facet i b` is a face of `Q`. -/
theorem facet_le [DecidableEq ι] (Q : ElementaryCube ι) (i : ι) (b : Bool) : Q.facet i b ≤ Q := by
  rw [le_iff_forall_le]
  intro j
  by_cases hji : j = i
  · subst hji; rw [facet_apply_self]
    cases b
    · exact (Q j).lowerFace_le
    · exact (Q j).upperFace_le
  · rw [facet_apply_of_ne hji]

/-- Taking facets along distinct coordinates commutes. -/
theorem facet_comm [DecidableEq ι] {Q : ElementaryCube ι} {i j : ι} (hij : i ≠ j)
    (b₁ b₂ : Bool) : (Q.facet i b₁).facet j b₂ = (Q.facet j b₂).facet i b₁ := by
  refine ElementaryCube.ext fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    rw [facet_apply_self, facet_apply_of_ne hij.symm, facet_apply_of_ne hij.symm, facet_apply_self]
  · by_cases hki : k = i
    · subst hki
      rw [facet_apply_of_ne hkj, facet_apply_self, facet_apply_self, facet_apply_of_ne hkj]
    · rw [facet_apply_of_ne hkj, facet_apply_of_ne hki, facet_apply_of_ne hki,
        facet_apply_of_ne hkj]

/-- Open `1/3`-thickening `{x | ∀ i, x i ∈ (Q i).thicken}` of `Q` in `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def thicken (Q : ElementaryCube ι) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ∈ (Q i).thicken}

/-- `(Q : Set (EuclideanSpace ℝ ι)) ⊆ Q.thicken`. -/
theorem subset_thicken (Q : ElementaryCube ι) :
    (Q : Set (EuclideanSpace ℝ ι)) ⊆ Q.thicken :=
  fun _ hx i ↦ (Q i).subset_thicken (hx i)

/-- Every elementary cube in `EuclideanSpace ℝ ι` is compact. -/
theorem isCompact (Q : ElementaryCube ι) : IsCompact (Q : Set (EuclideanSpace ℝ ι)) := by
  have heq : (Q : Set (EuclideanSpace ℝ ι)) =
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm '' Set.univ.pi (fun i ↦ (Q i : Set ℝ)) := by
    ext x
    simp only [SetLike.mem_coe, mem_coe_iff, mem_image, mem_pi, mem_univ, true_implies]
    constructor
    · intro hx
      refine ⟨PiLp.homeomorph 2 (fun _ : ι ↦ ℝ) x, hx, Homeomorph.symm_apply_apply _ x⟩
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ (Q i).isCompact).image
    (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm.continuous

/-- Every elementary cube in `EuclideanSpace ℝ ι` is closed. -/
theorem isClosed (Q : ElementaryCube ι) : IsClosed (Q : Set (EuclideanSpace ℝ ι)) := by
  have heq : (Q : Set (EuclideanSpace ℝ ι)) =
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)) ⁻¹' Set.univ.pi (fun i ↦ (Q i : Set ℝ)) := by
    ext x
    simp [SetLike.mem_coe, mem_coe_iff, PiLp.homeomorph]
  rw [heq]
  exact (isClosed_set_pi fun i _ ↦ (Q i).isClosed).preimage
    (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).continuous

end Core

section FiniteTopologyProps

variable {ι : Type*} [Finite ι]

/-- Every elementary cube in `EuclideanSpace ℝ ι` (`[Finite ι]`) is path-connected. -/
theorem isPathConnected (Q : ElementaryCube ι) :
    IsPathConnected (Q : Set (EuclideanSpace ℝ ι)) := by
  let _ := Fintype.ofFinite ι
  exact Q.convex.isPathConnected Q.nonempty

/-- Every elementary cube in `EuclideanSpace ℝ ι` (`[Finite ι]`) is connected. -/
theorem isConnected (Q : ElementaryCube ι) : IsConnected (Q : Set (EuclideanSpace ℝ ι)) := by
  let _ := Fintype.ofFinite ι
  exact Q.convex.isConnected Q.nonempty

/-- The open `1/3`-thickening `Q.thicken` is open in `EuclideanSpace ℝ ι` (`[Finite ι]`). -/
theorem isOpen_thicken (Q : ElementaryCube ι) : IsOpen Q.thicken := by
  have heq : Q.thicken =
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)) ⁻¹' Set.univ.pi (fun i ↦ (Q i).thicken) := by
    ext x
    simp [thicken, PiLp.homeomorph]
  rw [heq]
  exact (isOpen_set_pi finite_univ fun i _ ↦ (Q i).isOpen_thicken).preimage
    (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).continuous

end FiniteTopologyProps

section FintypeProps

variable {ι : Type*} [Fintype ι]

/-- The `Finset` of non-degenerate (free) coordinates of `Q : ElementaryCube ι`. -/
@[expose] def freeFinset (Q : ElementaryCube ι) : Finset ι :=
  Finset.univ.filter fun i ↦ (Q i).isNondegen

/-- Definitional expansion of `ElementaryCube.freeFinset`. -/
lemma freeFinset_def (Q : ElementaryCube ι) :
    Q.freeFinset = Finset.univ.filter fun i ↦ (Q i).isNondegen := rfl

@[simp, grind =]
lemma mem_freeFinset_iff {Q : ElementaryCube ι} {i : ι} :
    i ∈ Q.freeFinset ↔ (Q i).isNondegen = true := by
  simp [freeFinset_def]

/-- Combinatorial dimension of `Q : ElementaryCube ι`, defined as the number of non-degenerate
coordinates. -/
@[expose] def dim (Q : ElementaryCube ι) : ℕ := Q.freeFinset.card

/-- Definitional expansion of `ElementaryCube.dim`. -/
lemma dim_def (Q : ElementaryCube ι) : Q.dim = Q.freeFinset.card := rfl

/-- A cube has dimension `0` iff all its coordinate intervals are degenerate points. -/
theorem dim_eq_zero_iff {Q : ElementaryCube ι} :
    Q.dim = 0 ↔ ∀ i, (Q i).isNondegen = false := by
  simp [dim_def, freeFinset_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Every `0`-dimensional cube equals its `lowerVertex`. -/
theorem eq_lowerVertex_of_dim_eq_zero {Q : ElementaryCube ι} (h : Q.dim = 0) :
    Q = Q.lowerVertex := by
  have hnd := dim_eq_zero_iff.mp h
  refine ElementaryCube.ext fun i ↦ ElementaryInterval.ext rfl (hnd i)

/-- `lowerVertex` always has dimension `0`. -/
@[simp]
theorem dim_lowerVertex (Q : ElementaryCube ι) : Q.lowerVertex.dim = 0 :=
  dim_eq_zero_iff.mpr fun _ ↦ rfl

/-- Dimension is monotone under face inclusion `Q ≤ P`. -/
theorem dim_mono {Q P : ElementaryCube ι} (hQP : Q ≤ P) : Q.dim ≤ P.dim := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [mem_freeFinset_iff] at hi ⊢
  have hle : Q i ≤ P i := le_iff_forall_le.mp hQP i
  rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
  · simp [hQi] at hi
  · rcases (P i).eq_point_or_unit with ⟨b, hPi⟩ | ⟨b, hPi⟩
    · exfalso
      rw [ElementaryInterval.le_iff_midpoint_mem, hQi, hPi] at hle
      simp only [SetLike.mem_coe, ElementaryInterval.midpoint_unit,
        ElementaryInterval.mem_point_iff] at hle
      have h2 : 2 * a + 1 = 2 * b := by
        exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = 2 * b)
      omega
    · simp [hPi]

/-- If `Q ≤ P` and `Q.dim = P.dim`, then `Q = P`. -/
theorem eq_of_le_of_dim_eq {Q P : ElementaryCube ι} (hQP : Q ≤ P) (hdim : Q.dim = P.dim) :
    Q = P := by
  have hsub : Q.freeFinset ⊆ P.freeFinset := fun i hi ↦ by
    rw [mem_freeFinset_iff] at hi ⊢
    have hle := le_iff_forall_le.mp hQP i
    rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
    · simp [hQi] at hi
    · rcases (P i).eq_point_or_unit with ⟨b, hPi⟩ | ⟨b, hPi⟩
      · exfalso
        rw [ElementaryInterval.le_iff_midpoint_mem, hQi, hPi] at hle
        simp only [SetLike.mem_coe, ElementaryInterval.midpoint_unit,
          ElementaryInterval.mem_point_iff] at hle
        have h2 : 2 * a + 1 = 2 * b := by
          exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = 2 * b)
        omega
      · simp [hPi]
  have hfree : Q.freeFinset = P.freeFinset := Finset.eq_of_subset_of_card_le hsub hdim.ge
  refine ElementaryCube.ext fun i ↦ ?_
  by_cases hi : i ∈ Q.freeFinset
  · have hiP : i ∈ P.freeFinset := hfree ▸ hi
    rw [mem_freeFinset_iff] at hi hiP
    have hle := le_iff_forall_le.mp hQP i
    rw [ElementaryInterval.le_iff_midpoint_mem] at hle
    rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
    · simp [hQi] at hi
    · rcases (P i).eq_point_or_unit with ⟨b, hPi⟩ | ⟨b, hPi⟩
      · simp [hPi] at hiP
      · rw [hQi, hPi] at hle ⊢
        simp only [SetLike.mem_coe, ElementaryInterval.midpoint_unit,
          ElementaryInterval.mem_unit_iff] at hle
        have h2ba : 2 * b ≤ 2 * a + 1 := by
          exact_mod_cast (by linarith : (2 : ℝ) * b ≤ 2 * a + 1)
        have h2ab : 2 * a + 1 ≤ 2 * b + 2 := by
          exact_mod_cast (by linarith : (2 : ℝ) * a + 1 ≤ 2 * b + 2)
        obtain rfl : a = b := by omega
        rfl
  · have hiP : i ∉ P.freeFinset := hfree ▸ hi
    rw [mem_freeFinset_iff] at hi hiP
    have hle := le_iff_forall_le.mp hQP i
    rw [ElementaryInterval.le_iff_midpoint_mem] at hle
    rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
    · rcases (P i).eq_point_or_unit with ⟨b, hPi⟩ | ⟨b, hPi⟩
      · rw [hQi, hPi] at hle ⊢
        simp only [SetLike.mem_coe, ElementaryInterval.midpoint_point,
          ElementaryInterval.mem_point_iff] at hle
        have hab : a = b := Int.cast_injective hle
        subst hab; rfl
      · exfalso; apply hiP; simp [hPi]
    · exfalso; apply hi; simp [hQi]

/-- Taking the `(i, b)`-facet removes `i` from `freeFinset`. -/
@[simp]
theorem freeFinset_facet [DecidableEq ι] (Q : ElementaryCube ι) (i : ι) (b : Bool) :
    (Q.facet i b).freeFinset = Q.freeFinset.erase i := by
  ext j
  rw [mem_freeFinset_iff, Finset.mem_erase, mem_freeFinset_iff]
  by_cases hji : j = i
  · subst hji; rw [facet_apply_self]; cases b <;> simp
  · rw [facet_apply_of_ne hji]; simp [hji]

/-- Fixing a non-degenerate coordinate drops dimension by `1`. -/
theorem dim_facet_of_mem_freeFinset [DecidableEq ι] {Q : ElementaryCube ι} {i : ι}
    (hi : i ∈ Q.freeFinset) (b : Bool) : (Q.facet i b).dim + 1 = Q.dim := by
  rw [dim_def, dim_def, freeFinset_facet]
  exact Finset.card_erase_add_one hi

/-- Computable intersection of two elementary cubes, returning `none` if disjoint. -/
@[expose] def inter? (Q P : ElementaryCube ι) : Option (ElementaryCube ι) :=
  if h : ∀ i, ((Q i).inter? (P i)).isSome then
    some ⟨fun i ↦ ((Q i).inter? (P i)).get (h i)⟩
  else none

/-- Correctness of `ElementaryCube.inter?`: its realization is `(Q : Set _) ∩ (P : Set _)`. -/
theorem coe_inter? (Q P : ElementaryCube ι) :
    (Q.inter? P).elim (∅ : Set (EuclideanSpace ℝ ι)) (fun K ↦ (K : Set (EuclideanSpace ℝ ι))) =
      (Q : Set (EuclideanSpace ℝ ι)) ∩ (P : Set (EuclideanSpace ℝ ι)) := by
  by_cases h : ∀ i, ((Q i).inter? (P i)).isSome
  · rw [inter?, dite_eq_left h, Option.elim_some]
    ext x
    simp only [SetLike.mem_coe, mem_coe_iff, mem_inter_iff]
    have heq : (∀ i, x i ∈ (((Q i).inter? (P i)).get (h i) : Set ℝ)) ↔
        (∀ i, x i ∈ (Q i : Set ℝ) ∧ x i ∈ (P i : Set ℝ)) := by
      refine forall_congr' fun i ↦ ?_
      have hi := Option.some_get (h i)
      have hcoe := (Q i).coe_inter? (P i)
      rw [← hi, Option.elim_some] at hcoe
      exact Set.ext_iff.mp hcoe (x i)
    exact heq.trans forall_and
  · rw [inter?, dite_eq_right h, Option.elim_none]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hnone : (Q i).inter? (P i) = none := by
      cases hqp : (Q i).inter? (P i) with
      | none => rfl
      | some _ => simp [hqp] at hi
    rw [eq_comm, eq_empty_iff_forall_notMem]
    rintro x ⟨hxQ, hxP⟩
    have hcoe := (Q i).coe_inter? (P i)
    rw [hnone, Option.elim_none] at hcoe
    exact (hcoe ▸ ⟨hxQ i, hxP i⟩ : x i ∈ (∅ : Set ℝ))

/-- Correctness of `ElementaryCube.inter?` on `1/3`-thickenings:
`Q.thicken ∩ P.thicken = (Q.inter? P).elim ∅ thicken`. -/
theorem thicken_inter_thicken_eq (Q P : ElementaryCube ι) :
    Q.thicken ∩ P.thicken =
      (Q.inter? P).elim (∅ : Set (EuclideanSpace ℝ ι)) (fun K ↦ K.thicken) := by
  by_cases h : ∀ i, ((Q i).inter? (P i)).isSome
  · rw [inter?, dite_eq_left h, Option.elim_some]
    ext x
    simp only [mem_inter_iff, thicken]
    have heq : (∀ i, x i ∈ (Q i).thicken ∧ x i ∈ (P i).thicken) ↔
        ∀ i, x i ∈ (((Q i).inter? (P i)).get (h i)).thicken := by
      refine forall_congr' fun i ↦ ?_
      have hi := Option.some_get (h i)
      have hth := (Q i).thicken_inter_thicken_eq (P i)
      rw [← hi, Option.elim_some] at hth
      exact Set.ext_iff.mp hth (x i)
    exact forall_and.symm.trans heq
  · rw [inter?, dite_eq_right h, Option.elim_none]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hnone : (Q i).inter? (P i) = none := by
      cases hqp : (Q i).inter? (P i) with
      | none => rfl
      | some _ => simp [hqp] at hi
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxQ, hxP⟩
    have hth := (Q i).thicken_inter_thicken_eq (P i)
    rw [hnone, Option.elim_none] at hth
    exact (hth ▸ ⟨hxQ i, hxP i⟩ : x i ∈ (∅ : Set ℝ))

end FintypeProps

section SubcubeIso

variable {ι : Type*}

/-- The maximal `Subcube ι` modeling the local face structure of `Q`: free (`none`) on
non-degenerate coordinates of `Q`, and `some false` on degenerate coordinates. -/
@[expose] def topSubcube (Q : ElementaryCube ι) : Subcube ι :=
  ⟨fun i ↦ if (Q i).isNondegen then none else some false⟩

@[simp]
lemma topSubcube_apply (Q : ElementaryCube ι) (i : ι) :
    Q.topSubcube i = if (Q i).isNondegen then none else some false := rfl

/-- The face of `Q : ElementaryCube ι` determined by a pattern `c : Subcube ι`: on non-degenerate
coordinates of `Q`, `none` leaves `Q i` unchanged, `some false` takes `lowerFace`, and `some true`
takes `upperFace`. -/
@[expose] def subface (Q : ElementaryCube ι) (c : Subcube ι) : ElementaryCube ι :=
  ⟨fun i ↦
    if (Q i).isNondegen then
      match c i with
      | none => Q i
      | some false => (Q i).lowerFace
      | some true => (Q i).upperFace
    else Q i⟩

/-- Definitional expansion of `ElementaryCube.subface`. -/
lemma subface_def (Q : ElementaryCube ι) (c : Subcube ι) :
    Q.subface c = ⟨fun i ↦
      if (Q i).isNondegen then
        match c i with
        | none => Q i
        | some false => (Q i).lowerFace
        | some true => (Q i).upperFace
      else Q i⟩ := rfl

lemma subface_apply (Q : ElementaryCube ι) (c : Subcube ι) (i : ι) :
    Q.subface c i =
      if (Q i).isNondegen then
        match c i with
        | none => Q i
        | some false => (Q i).lowerFace
        | some true => (Q i).upperFace
      else Q i := rfl

/-- Every `Q.subface c` is a face of `Q`. -/
theorem subface_le (Q : ElementaryCube ι) (c : Subcube ι) : Q.subface c ≤ Q := by
  rw [le_iff_forall_le]
  intro i
  rw [subface_apply]
  split_ifs
  · cases c i with
    | none => exact le_rfl
    | some b =>
      cases b
      · exact (Q i).lowerFace_le
      · exact (Q i).upperFace_le
  · exact le_rfl

/-- Inverse pattern extraction: for any face `P ≤ Q`, the corresponding `Subcube ι` below
`Q.topSubcube`. -/
@[expose] def toSubcubeBelow (Q P : ElementaryCube ι) : Subcube ι :=
  ⟨fun i ↦
    if (Q i).isNondegen then
      if (P i).isNondegen then none
      else if (P i).base = (Q i).base then some false else some true
    else some false⟩

/-- `Q.toSubcubeBelow P` is always bounded above by `Q.topSubcube`. -/
theorem toSubcubeBelow_le_topSubcube (Q P : ElementaryCube ι) :
    Q.toSubcubeBelow P ≤ Q.topSubcube := by
  intro i b h
  simp only [topSubcube_apply] at h
  by_cases hnd : (Q i).isNondegen = true
  · simp [hnd] at h
  · rw [ite_eq_right hnd, Option.some.injEq] at h
    subst h
    simp [toSubcubeBelow, hnd]

/-- If `P ≤ Q`, then `Q.subface (Q.toSubcubeBelow P)` recovers `P`. -/
theorem subface_toSubcubeBelow {Q P : ElementaryCube ι} (hPQ : P ≤ Q) :
    Q.subface (Q.toSubcubeBelow P) = P := by
  refine ElementaryCube.ext fun i ↦ ?_
  have hle := le_iff_forall_le.mp hPQ i
  rw [ElementaryInterval.le_iff_midpoint_mem] at hle
  rw [subface_apply]
  dsimp only [toSubcubeBelow, Subcube.coe_mk]
  rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩ <;>
    rcases (P i).eq_point_or_unit with ⟨b, hPi⟩ | ⟨b, hPi⟩
  · rw [hQi, hPi] at hle ⊢
    simp only [SetLike.mem_coe, ElementaryInterval.midpoint_point,
      ElementaryInterval.mem_point_iff] at hle
    have hab : b = a := Int.cast_injective hle
    subst hab; rfl
  · exfalso
    rw [hQi, hPi] at hle
    simp only [SetLike.mem_coe, ElementaryInterval.midpoint_unit,
      ElementaryInterval.mem_point_iff] at hle
    have h2 : 2 * b + 1 = 2 * a := by
      exact_mod_cast (by linarith : (2 : ℝ) * b + 1 = 2 * a)
    omega
  · rw [hQi, hPi] at hle ⊢
    simp only [SetLike.mem_coe, ElementaryInterval.midpoint_point,
      ElementaryInterval.mem_unit_iff] at hle
    have hab : a ≤ b := Int.cast_le.mp hle.1
    have hba1 : b ≤ a + 1 := by exact_mod_cast hle.2
    by_cases hba : b = a
    · subst hba; simp [ElementaryInterval.lowerFace]
    · have hba' : b = a + 1 := by omega
      subst hba'
      simp [ElementaryInterval.upperFace, ElementaryInterval.point]
  · rw [hQi, hPi] at hle ⊢
    simp only [SetLike.mem_coe, ElementaryInterval.midpoint_unit,
      ElementaryInterval.mem_unit_iff] at hle
    have h2ab : 2 * a ≤ 2 * b + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * a ≤ 2 * b + 1)
    have h2ba : 2 * b + 1 ≤ 2 * a + 2 := by
      exact_mod_cast (by linarith : (2 : ℝ) * b + 1 ≤ 2 * a + 2)
    obtain rfl : b = a := by omega
    rfl

/-- If `c ≤ Q.topSubcube`, then `Q.toSubcubeBelow (Q.subface c)` recovers `c`. -/
theorem toSubcubeBelow_subface {Q : ElementaryCube ι} {c : Subcube ι} (hc : c ≤ Q.topSubcube) :
    Q.toSubcubeBelow (Q.subface c) = c := by
  refine Subcube.ext fun i ↦ ?_
  dsimp only [toSubcubeBelow, Subcube.coe_mk]
  rw [subface_apply]
  rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
  · have htop : Q.topSubcube i = some false := by simp [topSubcube_apply, hQi]
    simp only [hQi, ElementaryInterval.point_isNondegen, Bool.false_eq_true, ↓reduceIte]
    exact (hc i false htop).symm
  · simp only [hQi, ElementaryInterval.unit_isNondegen, ↓reduceIte]
    cases hci : c i with
    | none => simp
    | some b =>
      cases b
      · simp [ElementaryInterval.lowerFace]
      · simp [ElementaryInterval.upperFace]

/-- Order-embedding characterization for `ElementaryCube.subface` below `Q.topSubcube`:
`Q.subface c₁ ≤ Q.subface c₂` if and only if `c₁ ≤ c₂`. -/
theorem subface_le_subface_iff {Q : ElementaryCube ι} {c₁ c₂ : Subcube ι}
    (hc₁ : c₁ ≤ Q.topSubcube) (hc₂ : c₂ ≤ Q.topSubcube) :
    Q.subface c₁ ≤ Q.subface c₂ ↔ c₁ ≤ c₂ := by
  rw [le_iff_forall_le]
  constructor
  · intro h i b hc₂i
    have hi := ElementaryInterval.le_iff_midpoint_mem.mp (h i)
    rw [subface_apply, subface_apply] at hi
    rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
    · have htop : Q.topSubcube i = some false := by simp [topSubcube_apply, hQi]
      have hb := hc₂ i false htop
      rw [hc₂i, Option.some.injEq] at hb
      subst hb
      exact hc₁ i false htop
    · simp only [hQi, ElementaryInterval.unit_isNondegen, ↓reduceIte, hc₂i] at hi
      cases hc₁i : c₁ i with
      | none =>
        rw [hc₁i] at hi
        cases b
        · simp only [SetLike.mem_coe, ElementaryInterval.lowerFace,
            ElementaryInterval.unit_base, ElementaryInterval.midpoint_unit,
            ElementaryInterval.mem_point_iff] at hi
          have h2 : 2 * a + 1 = 2 * a := by
            exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = 2 * a)
          omega
        · simp only [SetLike.mem_coe, ElementaryInterval.upperFace,
            ElementaryInterval.upperBase_unit, ElementaryInterval.midpoint_unit,
            ElementaryInterval.mem_point_iff] at hi
          push_cast at hi
          have h2 : 2 * a + 1 = 2 * (a + 1) := by
            exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = 2 * ((a : ℝ) + 1))
          omega
      | some b₁ =>
        rw [hc₁i] at hi
        cases b₁ <;> cases b <;>
          simp only [SetLike.mem_coe, ElementaryInterval.lowerFace, ElementaryInterval.upperFace,
            ElementaryInterval.upperBase_unit, ElementaryInterval.unit_base,
            ElementaryInterval.midpoint_point, ElementaryInterval.mem_point_iff] at hi ⊢ <;>
          (have hz := Int.cast_injective hi; omega)
  · intro h i
    rw [subface_apply, subface_apply]
    split_ifs with hnd
    · cases hc₂i : c₂ i with
      | none =>
        cases c₁ i with
        | none => exact le_rfl
        | some b =>
          cases b
          · exact (Q i).lowerFace_le
          · exact (Q i).upperFace_le
      | some b =>
        rw [h i b hc₂i]
    · exact le_rfl

/-- `Q.subface` commutes with taking facets when `i` is free in `c` and `c ≤ Q.topSubcube`. -/
theorem subface_facet [DecidableEq ι] {Q : ElementaryCube ι} {c : Subcube ι}
    (hc : c ≤ Q.topSubcube) {i : ι} (hi : i ∈ c.freeSet) (b : Bool) :
    Q.subface (c.facet i b) = (Q.subface c).facet i b := by
  have hnd : (Q i).isNondegen = true := by
    by_contra h
    have hndf : (Q i).isNondegen = false := Bool.eq_false_iff.mpr h
    have htop : Q.topSubcube i = some false := by simp [topSubcube_apply, hndf]
    have hc_false := hc i false htop
    rw [Subcube.mem_freeSet_iff.mp hi] at hc_false
    cases hc_false
  refine ElementaryCube.ext fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [subface_apply, Subcube.facet_apply_self, facet_apply_self, subface_apply]
    simp only [hnd, ↓reduceIte, Subcube.mem_freeSet_iff.mp hi]
    cases b <;> rfl
  · rw [subface_apply, Subcube.facet_apply_of_ne hji, facet_apply_of_ne hji, subface_apply]

section FintypeSubcubeIso

variable [Fintype ι]

/-- For `c ≤ Q.topSubcube`, the non-degenerate coordinates of `Q.subface c` match `c.freeFinset`.
-/
theorem freeFinset_subface {Q : ElementaryCube ι} {c : Subcube ι} (hc : c ≤ Q.topSubcube)
    (hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c) :
    (Q.subface c).freeFinset = hc_fin.freeFinset := by
  ext i
  rw [mem_freeFinset_iff, Subcube.mem_freeFinset_iff, subface_apply]
  by_cases hnd : (Q i).isNondegen = true
  · simp only [hnd, ↓reduceIte]
    cases hci : c i
    · simp [hnd]
    · rename_i b; cases b <;> simp
  · have hndf : (Q i).isNondegen = false := Bool.eq_false_iff.mpr hnd
    have htop : Q.topSubcube i = some false := by simp [topSubcube_apply, hndf]
    have hci : c i = some false := hc i false htop
    simp [hndf, hci]

/-- For `c ≤ Q.topSubcube`, `(Q.subface c).dim = c.dim`. -/
theorem dim_subface {Q : ElementaryCube ι} {c : Subcube ι} (hc : c ≤ Q.topSubcube) :
    (Q.subface c).dim = c.dim := by
  have hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  rw [dim_def, freeFinset_subface hc hc_fin, hc_fin.card_freeFinset]

end FintypeSubcubeIso

section FiniteSubcubeIso

variable [Finite ι]

/-- The finite set of all faces `P ≤ Q` of an elementary cube `Q : ElementaryCube ι`. -/
@[expose] noncomputable def facesFinset (Q : ElementaryCube ι) : Finset (ElementaryCube ι) := by
  classical
  let _ := Fintype.ofFinite ι
  exact (Finset.univ : Finset (Subcube ι)).image Q.subface

/-- Membership characterization for `ElementaryCube.facesFinset`. -/
@[simp, grind =]
theorem mem_facesFinset_iff {Q P : ElementaryCube ι} : P ∈ Q.facesFinset ↔ P ≤ Q := by
  classical
  let _ := Fintype.ofFinite ι
  rw [facesFinset, Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact Q.subface_le c
  · intro hPQ
    exact ⟨Q.toSubcubeBelow P, Finset.mem_univ _, subface_toSubcubeBelow hPQ⟩

end FiniteSubcubeIso

end SubcubeIso

end ElementaryCube

end PaperLib
