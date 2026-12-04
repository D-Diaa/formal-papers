module

public import PaperLib.Combinatorics.ConvexGeometry.Extreme
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.FinCases

/-!
# Ordinal Convex Geometries

This module develops ordinal convex geometries following Edelman and Jamison (1985):

1. **Lower-set construction (`ConvexGeometry.ordinal`)**: for a finite nonempty poset `(X, ≤)`,
   `ordinal X := {G : Set X | IsLowerSet G}` forms a convex geometry whose extreme operator picks
   the `≤`-maximal elements of any subset (`ConvexGeometry.mem_extreme_ordinal_iff`) and which
   is closed under binary unions.
2. **Edelman–Jamison characterization (`ConvexGeometry.IsConvexGeometry.isOrdinal_iff_union_mem`,
   `ConvexGeometry.IsConvexGeometry.existsUnique_partialOrder_eq_ordinal`)**: a convex geometry `𝒢`
   is ordinal if and only if `𝒢` is closed under union, in which case there is a unique
   `PartialOrder X` representing `𝒢` (`x ≤ y ↔ x ∈ hull 𝒢 {y}`).
3. **Sharpness and separation witnesses**:
   - `ConvexGeometry.isOrdinal_chainFin2`: `chainFin2` is ordinal.
   - `ConvexGeometry.not_isOrdinal_veeWithRoofFin3`: `veeWithRoofFin3` is not ordinal (it fails
     union closure on `{1} ∪ {2}`).
   - `ConvexGeometry.not_isConvexGeometry_ordinal_indiscretePreorderFin2`: lower sets of an
     indiscrete preorder on `Fin 2` fail upgradability `(G3)`, showing antisymmetry is sharp.

## Main declarations

- `ConvexGeometry.ordinal`, `ConvexGeometry.ordinal_def`, `ConvexGeometry.mem_ordinal_iff`,
  `ConvexGeometry.isConvexGeometry_ordinal`, `ConvexGeometry.mem_extreme_ordinal_iff`,
  `ConvexGeometry.isAtomistic_ordinal_iff`: lower-set convex geometry and extreme elements.
- `ConvexGeometry.IsOrdinal`, `ConvexGeometry.isOrdinal_def`, `ConvexGeometry.isOrdinal_iff`,
  `ConvexGeometry.IsIso.isOrdinal`, `ConvexGeometry.IsConvexGeometry.associatedOrder`,
  `ConvexGeometry.IsConvexGeometry.isOrdinal_iff_union_mem`,
  `ConvexGeometry.IsConvexGeometry.existsUnique_partialOrder_eq_ordinal`: Edelman–Jamison union
  characterization and unique partial order.
- `ConvexGeometry.isOrdinal_chainFin2`, `ConvexGeometry.not_isOrdinal_veeWithRoofFin3`,
  `ConvexGeometry.indiscretePreorderFin2`,
  `ConvexGeometry.not_isConvexGeometry_ordinal_indiscretePreorderFin2`: positive and sharpness
  witnesses.
-/

@[expose] public section

namespace ConvexGeometry

section Ordinal

variable (X : Type*)

/-- The collection of all lower sets (order ideals) of a preorder `(X, ≤)`. -/
def ordinal [Preorder X] : Set (Set X) :=
  {G | IsLowerSet G}

/-- Definitional equality for `ConvexGeometry.ordinal`. -/
theorem ordinal_def [Preorder X] : ordinal X = {G | IsLowerSet G} :=
  rfl

/-- Membership characterization for `ConvexGeometry.ordinal`. -/
@[simp, grind =]
theorem mem_ordinal_iff [Preorder X] {G : Set X} : G ∈ ordinal X ↔ IsLowerSet G :=
  Iff.rfl

variable {X}

/-- Ordinal convex geometries are closed under binary union. -/
theorem union_mem_ordinal [Preorder X] {F G : Set X} (hF : F ∈ ordinal X) (hG : G ∈ ordinal X) :
    F ∪ G ∈ ordinal X :=
  IsLowerSet.union hF hG

/-- Every finite nonempty partial order yields a convex geometry via its lower sets. -/
theorem isConvexGeometry_ordinal [Finite X] [Nonempty X] [PartialOrder X] :
    IsConvexGeometry (ordinal X) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  refine ⟨‹Finite X›, ‹Nonempty X›, isLowerSet_empty, fun F G hF hG ↦ hF.inter hG, ?_⟩
  intro G hG hne
  let s : Finset X := Finset.univ.filter (· ∉ G)
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hmem : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [h] at hmem
    exact Finset.notMem_empty x hmem
  obtain ⟨m, hmS, hmin⟩ :=
    Finset.exists_min_image s (fun y ↦ (Finset.univ.filter fun z ↦ z ≤ y).card) hsne
  have hmG : m ∉ G := (Finset.mem_filter.mp hmS).2
  refine ⟨m, hmG, ?_⟩
  intro a b hba ha
  rcases ha with ham | haG
  · rw [ham] at hba
    rcases eq_or_lt_of_le hba with hbm | hlt
    · exact Or.inl hbm
    · by_contra hbnot
      have hbS : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun hbG ↦
        hbnot (Or.inr hbG)⟩
      have hsub : (Finset.univ.filter fun z ↦ z ≤ b) ⊂ (Finset.univ.filter fun z ↦ z ≤ m) := by
        rw [Finset.ssubset_iff_of_subset (fun z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hba⟩)]
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_rfl⟩, fun hmb ↦
          hlt.not_ge (Finset.mem_filter.mp hmb).2⟩
      exact (Finset.card_lt_card hsub).not_ge (hmin b hbS)
  · exact Or.inr (hG hba haG)

end Ordinal

section AssociatedOrder

variable {X : Type*}

/-- Predicate asserting that `𝒢 : Set (Set X)` is an **ordinal convex geometry**, i.e., equals
the lower sets of some `PartialOrder X`. -/
def IsOrdinal (𝒢 : Set (Set X)) : Prop :=
  ∃ p : PartialOrder X, 𝒢 = @ordinal X p.toPreorder

/-- Definitional equality for `ConvexGeometry.IsOrdinal`. -/
theorem isOrdinal_def (𝒢 : Set (Set X)) :
    IsOrdinal 𝒢 = ∃ p : PartialOrder X, 𝒢 = @ordinal X p.toPreorder :=
  rfl

/-- Logical characterization of `ConvexGeometry.IsOrdinal`. -/
@[simp, grind =]
theorem isOrdinal_iff (𝒢 : Set (Set X)) :
    IsOrdinal 𝒢 ↔ ∃ p : PartialOrder X, 𝒢 = @ordinal X p.toPreorder :=
  Iff.rfl

/-- Every `ordinal X` is ordinal. -/
theorem isOrdinal_ordinal [PartialOrder X] : IsOrdinal (ordinal X) :=
  ⟨inferInstance, rfl⟩

/-- Isomorphisms preserve ordinality. -/
theorem IsIso.isOrdinal {Y : Type*} {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (h : IsIso 𝒢 ℋ)
    (h𝒢 : IsOrdinal 𝒢) : IsOrdinal ℋ := by
  obtain ⟨e⟩ := h
  obtain ⟨p, rfl⟩ := h𝒢
  let q : PartialOrder Y := @PartialOrder.lift Y X p e.toEquiv.symm e.toEquiv.symm.injective
  refine ⟨q, ?_⟩
  ext H
  rw [← e.preimage_mem_iff H]
  simp only [mem_ordinal_iff, IsLowerSet]
  constructor
  · intro hlow yhi ylo hle hyhi
    have hle' : @LE.le X p.toLE (e.symm ylo) (e.symm yhi) := hle
    have hyhi' : e.symm yhi ∈ e ⁻¹' H := by simpa using hyhi
    have hlo' : e.symm ylo ∈ e ⁻¹' H := hlow hle' hyhi'
    simpa using hlo'
  · intro hlow xhi xlo hle hxhi
    have hle' : @LE.le Y q.toLE (e xlo) (e xhi) := by
      change @LE.le X p.toLE (e.symm (e xlo)) (e.symm (e xhi))
      simpa using hle
    exact hlow hle' (by simpa using hxhi)

/-- Convex hull in `ordinal X` coincides with the downward closure `{z | ∃ y ∈ A, z ≤ y}`. -/
theorem hull_ordinal_eq [PartialOrder X] (A : Set X) :
    hull (ordinal X) A = {z | ∃ y ∈ A, z ≤ y} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine hull_minimal (fun a ha ↦ ⟨a, ha, le_rfl⟩) ?_
    rintro x y hxy ⟨z, hzA, hyz⟩
    exact ⟨z, hzA, hxy.trans hyz⟩
  · rintro z ⟨y, hyA, hzy⟩
    rw [mem_hull_iff]
    intro G hG hAG
    exact hG hzy (hAG hyA)

/-- Extreme elements in `ordinal X` are the maximal elements of `A` with respect to `≤`. -/
theorem mem_extreme_ordinal_iff [PartialOrder X] {A : Set X} {a : X} :
    a ∈ extreme (ordinal X) A ↔ a ∈ A ∧ ∀ a' ∈ A, a ≤ a' → a = a' := by
  rw [mem_extreme_iff, hull_ordinal_eq]
  refine and_congr_right fun haA ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, not_exists, not_and]
  exact ⟨fun h a' ha' hle ↦ by_contra fun hne ↦ h a' ⟨ha', Ne.symm hne⟩ hle,
    fun h a' ⟨ha'A, hne⟩ hle ↦ hne (h a' ha'A hle).symm⟩

/-- An ordinal convex geometry is atomistic iff its partial order is discrete (no strict
comparisons). -/
theorem isAtomistic_ordinal_iff [PartialOrder X] :
    IsAtomistic (ordinal X) ↔ ∀ x y : X, x ≤ y → x = y := by
  refine ⟨fun hat x y hle ↦ hat y hle rfl, fun hdisc x a b hba hb ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hb ⊢
  exact (hdisc b a hba).trans hb

variable {𝒢 : Set (Set X)}

/-- The canonical **associated partial order** on a convex geometry: `x ≤ y` holds iff
`x ∈ hull 𝒢 {y}`. Antisymmetry uses the anti-exchange property. -/
@[instance_reducible]
noncomputable def IsConvexGeometry.associatedOrder (h𝒢 : IsConvexGeometry 𝒢) : PartialOrder X where
  le x y := x ∈ hull 𝒢 ({y} : Set X)
  le_refl x := subset_hull 𝒢 {x} rfl
  le_trans _ y _ hxy hyz := hull_minimal (Set.singleton_subset_iff.mpr hyz) (h𝒢.hull_mem _) hxy
  le_antisymm x y hxy hyx := by_contra fun hne ↦
    h𝒢.anti_exchange (A := ∅) hne (by simp [h𝒢.hull_empty]) (by simp [h𝒢.hull_empty])
      (by simpa using hyx) (by simpa using hxy)

/-- Defining relation of `IsConvexGeometry.associatedOrder`: `x ≤ y ↔ x ∈ hull 𝒢 {y}`. -/
@[simp]
theorem IsConvexGeometry.associatedOrder_le_iff (h𝒢 : IsConvexGeometry 𝒢) (x y : X) :
    @LE.le X (h𝒢.associatedOrder.toLE) x y ↔ x ∈ hull 𝒢 ({y} : Set X) :=
  Iff.rfl

/-- **Edelman–Jamison Characterization of Ordinal Convex Geometries**: a convex geometry is
ordinal if and only if it is closed under binary union. -/
theorem IsConvexGeometry.isOrdinal_iff_union_mem (h𝒢 : IsConvexGeometry 𝒢) :
    IsOrdinal 𝒢 ↔ ∀ ⦃F G : Set X⦄, F ∈ 𝒢 → G ∈ 𝒢 → F ∪ G ∈ 𝒢 := by
  classical
  have : Finite X := h𝒢.finite
  constructor
  · rintro ⟨p, rfl⟩ F G hF hG
    exact @union_mem_ordinal X p.toPreorder F G hF hG
  · intro hunion
    refine ⟨h𝒢.associatedOrder, ?_⟩
    ext G
    constructor
    · intro hG x y hxy hyG
      exact hull_minimal (Set.singleton_subset_iff.mpr hyG) hG hxy
    · intro hlow
      rcases G.eq_empty_or_nonempty with rfl | hGne
      · exact h𝒢.empty_mem
      · have hGeq : G = ⋃ y ∈ G, hull 𝒢 ({y} : Set X) := by
          ext x
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨fun hx ↦ ⟨x, hx, subset_hull 𝒢 {x} rfl⟩,
            fun ⟨y, hyG, hxy⟩ ↦ hlow hxy hyG⟩
        let s : Finset X := (Set.toFinite G).toFinset
        have hsne : s.Nonempty := by
          rw [← Finset.coe_nonempty, (Set.toFinite G).coe_toFinset]
          exact hGne
        have hbi : ⋃ y ∈ G, hull 𝒢 ({y} : Set X) = ⋃ y ∈ s, hull 𝒢 ({y} : Set X) := by
          ext z
          simp only [Set.mem_iUnion, exists_prop]
          exact exists_congr fun y ↦ and_congr_left fun _ ↦
            ((Set.toFinite G).mem_toFinset).symm
        rw [hGeq, hbi]
        have haux : ∀ t : Finset X, t.Nonempty → ⋃ y ∈ t, hull 𝒢 ({y} : Set X) ∈ 𝒢 := by
          intro t
          induction t using Finset.induction with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | @insert y t _ ih =>
              intro _
              have hins : (⋃ w ∈ insert y t, hull 𝒢 ({w} : Set X)) =
                  hull 𝒢 ({y} : Set X) ∪ ⋃ w ∈ t, hull 𝒢 ({w} : Set X) := by
                ext z
                simp [Set.mem_iUnion, Finset.mem_insert]
              rw [hins]
              rcases t.eq_empty_or_nonempty with rfl | htne
              · have hempty : (⋃ w ∈ (∅ : Finset X), hull 𝒢 ({w} : Set X)) = ∅ := by
                  ext z
                  simp
                rw [hempty, Set.union_empty]
                exact h𝒢.hull_mem ({y} : Set X)
              · exact hunion (h𝒢.hull_mem _) (ih htne)
        exact haux s hsne

private lemma associatedOrder_eq_of_eq_ordinal (h𝒢 : IsConvexGeometry 𝒢) (q : PartialOrder X)
    (hq : 𝒢 = @ordinal X q.toPreorder) : h𝒢.associatedOrder = q := by
  apply PartialOrder.ext
  intro x y
  rw [h𝒢.associatedOrder_le_iff]
  constructor
  · intro hxy
    have hlow : ({z | @LE.le X q.toLE z y} : Set X) ∈ 𝒢 := by
      rw [hq]
      intro a b hba ha
      exact @le_trans X q.toPreorder b a y hba ha
    exact hull_minimal (Set.singleton_subset_iff.mpr (@le_refl X q.toPreorder y)) hlow hxy
  · intro hxy
    rw [hq, mem_hull_iff]
    intro G hG hyG
    exact hG hxy (hyG rfl)

/-- **Uniqueness of Associated Partial Order**: a convex geometry closed under union arises as
`@ordinal X p.toPreorder` for a unique `PartialOrder X`, namely `h𝒢.associatedOrder`. -/
theorem IsConvexGeometry.existsUnique_partialOrder_eq_ordinal (h𝒢 : IsConvexGeometry 𝒢)
    (hunion : ∀ ⦃F G : Set X⦄, F ∈ 𝒢 → G ∈ 𝒢 → F ∪ G ∈ 𝒢) :
    ∃! p : PartialOrder X, 𝒢 = @ordinal X p.toPreorder := by
  obtain ⟨p, hp⟩ := h𝒢.isOrdinal_iff_union_mem.mpr hunion
  refine ⟨h𝒢.associatedOrder, ?_, fun q hq ↦ (associatedOrder_eq_of_eq_ordinal h𝒢 q hq).symm⟩
  dsimp only
  rw [associatedOrder_eq_of_eq_ordinal h𝒢 p hp, ← hp]

end AssociatedOrder

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- `chainFin2` is an ordinal convex geometry. -/
theorem isOrdinal_chainFin2 : IsOrdinal chainFin2 :=
  isConvexGeometry_chainFin2.isOrdinal_iff_union_mem.mpr fun F G hF hG ↦ by
    rw [mem_chainFin2_iff] at hF hG ⊢
    rcases hF with rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp))
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp))
    · exact Or.inr (Or.inr (by simp))

/-- `veeWithRoofFin3` is a convex geometry that is not ordinal (failing union closure on `{1} ∪
{2}`). -/
theorem not_isOrdinal_veeWithRoofFin3 : ¬ IsOrdinal veeWithRoofFin3 := by
  rw [isConvexGeometry_veeWithRoofFin3.isOrdinal_iff_union_mem]
  intro hunion
  have h12 : ({1} : Set (Fin 3)) ∪ {2} ∈ veeWithRoofFin3 :=
    hunion (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rcases h12 with h | h | h | h | h | h | h
  · exact absurd (Set.ext_iff.mp h 1 |>.mp (Or.inl rfl)) (by simp)
  · exact absurd (Set.ext_iff.mp h 1 |>.mp (Or.inl rfl)) (by decide)
  · exact absurd (Set.ext_iff.mp h 2 |>.mp (Or.inr rfl)) (by decide)
  · exact absurd (Set.ext_iff.mp h 1 |>.mp (Or.inl rfl)) (by decide)
  · exact absurd (Set.ext_iff.mp h 2 |>.mp (Or.inr rfl)) (by decide)
  · exact absurd (Set.ext_iff.mp h 1 |>.mp (Or.inl rfl)) (by decide)
  · exact absurd (Set.ext_iff.mp h 0 |>.mpr (Set.mem_univ 0)) (by decide)

/-- The indiscrete preorder on `Fin 2` in which `x ≤ y` holds for all `x, y : Fin 2`. -/
@[instance_reducible]
def indiscretePreorderFin2 : Preorder (Fin 2) where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

/-- The indiscrete preorder on `Fin 2` yields lower sets `{∅, Set.univ}`, which fails
`IsConvexGeometry`, demonstrating that antisymmetry (`PartialOrder`) is sharp. -/
theorem not_isConvexGeometry_ordinal_indiscretePreorderFin2 :
    ¬ IsConvexGeometry (@ordinal (Fin 2) indiscretePreorderFin2) := by
  have heq : @ordinal (Fin 2) indiscretePreorderFin2 = nonConvexGeometryFin2 := by
    ext G
    rw [mem_ordinal_iff, mem_nonConvexGeometryFin2_iff]
    constructor
    · intro h
      by_cases hG : G.Nonempty
      · obtain ⟨y, hy⟩ := hG
        exact Or.inr (Set.eq_univ_of_forall fun x ↦
          h (by trivial : @LE.le _ indiscretePreorderFin2.toLE x y) hy)
      · rw [Set.not_nonempty_iff_eq_empty] at hG
        exact Or.inl hG
    · rintro (rfl | rfl)
      · exact @isLowerSet_empty (Fin 2) indiscretePreorderFin2.toLE
      · exact @isLowerSet_univ (Fin 2) indiscretePreorderFin2.toLE
  rw [heq]
  exact not_isConvexGeometry_nonConvexGeometryFin2.2.2

end Witnesses

end ConvexGeometry
