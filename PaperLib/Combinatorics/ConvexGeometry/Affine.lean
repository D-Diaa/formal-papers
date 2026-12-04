module

public import PaperLib.Combinatorics.ConvexGeometry.Extreme
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Affine Convex Geometries and the Exchange Property

This module develops affinely embedded finite convex geometries (`ConvexGeometry.inducedAffine`
and `ConvexGeometry.IsAffine`), their extreme-point and linear-functional separation
characterizations, and the Levi–Sierksma exchange property
(`ConvexGeometry.SatisfiesExchangeProperty`):

1. **Affinely induced geometries (`ConvexGeometry.inducedAffine`, `ConvexGeometry.IsAffine`)**:
   for any finite nonempty subset `S` of a real vector space `E`, `inducedAffine S` consists of
   the traces `Subtype.val ⁻¹' C` of convex sets `C ⊆ E`, equivalently `{G | Subtype.val ⁻¹'
   convexHull ℝ (Subtype.val '' G) = G}`. Transporting `Submodule.span ℝ S` to Euclidean space
   `EuclideanSpace ℝ (Fin d)` proves that `inducedAffine S` is an atomistic affine convex
   geometry (`ConvexGeometry.isConvexGeometry_inducedAffine`,
   `ConvexGeometry.isAffine_inducedAffine`) and that affine convex geometries are closed under
   subgeometries (`ConvexGeometry.IsAffine.subgeometry`).
2. **Extreme elements (`ConvexGeometry.extreme_inducedAffine_eq_extremePoints`,
   `ConvexGeometry.mem_extreme_inducedAffine_iff_exists_strongDual`)**: extreme elements of
   `A ⊆ S` in `inducedAffine S` coincide with the Euclidean extreme points of `convexHull ℝ
   (Subtype.val '' A)`, equivalently points strictly separated from `A \ {a}` by a continuous
   linear functional.
3. **Levi–Sierksma exchange property (`ConvexGeometry.SatisfiesExchangeProperty`)**:
   `p ∈ hull 𝒢 A → hull 𝒢 A ⊆ ⋃ a ∈ A, hull 𝒢 (insert p (A \ {a}))` holds for every affine
   convex geometry (`ConvexGeometry.IsAffine.satisfiesExchangeProperty`).
4. **Witnesses**:
   - `ConvexGeometry.collinearFin3`: a concrete non-discrete 3-point collinear configuration in
     `EuclideanSpace ℝ (Fin 1)` satisfying `IsAffine`, `IsAtomistic`, and `(EP)` whose middle
     point lies in `hull` of the two endpoints and is not extreme.
   - `ConvexGeometry.nonAffineAtomisticFin4`: the 4-element atomistic convex geometry
     `Set.univ \ {{0, 3}, {0, 1, 3}, {0, 2, 3}}` on `Fin 4`, failing `SatisfiesExchangeProperty`
     (hence failing `IsAffine`).

## Main declarations

- `ConvexGeometry.inducedAffine`, `ConvexGeometry.inducedAffine_def`,
  `ConvexGeometry.mem_inducedAffine_iff`, `ConvexGeometry.mem_inducedAffine_iff_convexHull`,
  `ConvexGeometry.hull_inducedAffine`, `ConvexGeometry.isAtomistic_inducedAffine`,
  `ConvexGeometry.isConvexGeometry_inducedAffine`, `ConvexGeometry.isAffine_inducedAffine`:
  affinely induced set families and convex hull formula.
- `ConvexGeometry.IsAffine`, `ConvexGeometry.isAffine_def`, `ConvexGeometry.isAffine_iff`,
  `ConvexGeometry.IsIso.isAffine`, `ConvexGeometry.IsAffine.isConvexGeometry`,
  `ConvexGeometry.IsAffine.isAtomistic`, `ConvexGeometry.IsAffine.subgeometry`: affine convex
  geometries and heredity.
- `ConvexGeometry.extreme_inducedAffine_eq_extremePoints`,
  `ConvexGeometry.mem_extreme_inducedAffine_iff_exists_strongDual`: extreme points and dual
  functional separation.
- `ConvexGeometry.SatisfiesExchangeProperty`, `ConvexGeometry.satisfiesExchangeProperty_def`,
  `ConvexGeometry.satisfiesExchangeProperty_iff`, `ConvexGeometry.convexHull_exchange`,
  `ConvexGeometry.satisfiesExchangeProperty_inducedAffine`,
  `ConvexGeometry.IsAffine.satisfiesExchangeProperty`: Levi–Sierksma exchange property.
- `ConvexGeometry.collinearFin3`, `ConvexGeometry.nonAffineAtomisticFin4`,
  `ConvexGeometry.not_satisfiesExchangeProperty_nonAffineAtomisticFin4`,
  `ConvexGeometry.not_isAffine_nonAffineAtomisticFin4`: positive and sharpness witnesses.
-/

@[expose] public section

namespace ConvexGeometry

section InducedAffine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **affinely induced family** on a subset `S : Set E`: subsets `G : Set S` cut out by
convex sets `C ⊆ E`. -/
def inducedAffine (S : Set E) : Set (Set S) :=
  {G | ∃ C : Set E, Convex ℝ C ∧ G = Subtype.val ⁻¹' C}

/-- Definitional equality for `ConvexGeometry.inducedAffine`. -/
theorem inducedAffine_def (S : Set E) :
    inducedAffine S = {G | ∃ C : Set E, Convex ℝ C ∧ G = Subtype.val ⁻¹' C} :=
  rfl

/-- Membership characterization for `ConvexGeometry.inducedAffine`. -/
@[simp, grind =]
theorem mem_inducedAffine_iff {S : Set E} {G : Set S} :
    G ∈ inducedAffine S ↔ ∃ C : Set E, Convex ℝ C ∧ G = Subtype.val ⁻¹' C :=
  Iff.rfl

/-- A subset `G : Set S` belongs to `inducedAffine S` iff `S ∩ convexHull ℝ G = G`. -/
theorem mem_inducedAffine_iff_convexHull {S : Set E} {G : Set S} :
    G ∈ inducedAffine S ↔ Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' G) = G := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine Set.Subset.antisymm ?_ fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    have hsub : (Subtype.val : S → E) '' (Subtype.val ⁻¹' C) ⊆ C :=
      Set.image_preimage_subset Subtype.val C
    exact Set.preimage_mono (convexHull_min hsub hC)
  · intro h
    exact ⟨convexHull ℝ (Subtype.val '' G), convex_convexHull ℝ _, h.symm⟩

/-- The convex hull in `inducedAffine S` equals the restriction of `convexHull ℝ` to `S`. -/
@[simp]
theorem hull_inducedAffine (S : Set E) (A : Set S) :
    hull (inducedAffine S) A = Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' A) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine hull_minimal (fun a ha ↦ subset_convexHull ℝ _ ⟨a, ha, rfl⟩) ?_
    refine mem_inducedAffine_iff_convexHull.mpr ?_
    have himg : (Subtype.val : S → E) '' ((Subtype.val : S → E) ⁻¹'
        convexHull ℝ ((Subtype.val : S → E) '' A)) ⊆ convexHull ℝ (Subtype.val '' A) :=
      Set.image_preimage_subset Subtype.val _
    exact Set.Subset.antisymm
      (Set.preimage_mono (convexHull_min himg (convex_convexHull ℝ _)))
      fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  · intro a ha
    rw [mem_hull_iff]
    rintro _ ⟨C, hC, rfl⟩ hAC
    have himg : Subtype.val '' A ⊆ C := Set.image_subset_iff.mpr hAC
    exact convexHull_min himg hC ha

/-- Every affinely induced family is atomistic because singletons are convex in `E`. -/
theorem isAtomistic_inducedAffine (S : Set E) : IsAtomistic (inducedAffine S) := by
  intro x
  refine ⟨{x.1}, convex_singleton x.1, ?_⟩
  ext y
  simp [Subtype.ext_iff]

/-- An isomorphism `e : Iso 𝒢 ℋ` induces an isomorphism on subgeometries `Y ↦ e '' Y`. -/
noncomputable def Iso.subgeometry {X Y' : Type*} {𝒢 : Set (Set X)} {ℋ : Set (Set Y')}
    (e : Iso 𝒢 ℋ) (Y : Set X) :
    Iso (subgeometry 𝒢 Y) (subgeometry ℋ (e '' Y)) where
  toEquiv := Equiv.Set.image (fun x ↦ e x) Y e.toEquiv.injective
  map_mem_iff' {H} := by
    let eSub := Equiv.Set.image (fun x ↦ e x) Y e.toEquiv.injective
    have hesymm_val : ∀ z : (e : X → Y') '' Y, e (eSub.symm z).1 = z.1 := fun z ↦
      congrArg Subtype.val (eSub.apply_symm_apply z)
    simp only [mem_subgeometry_iff]
    constructor
    · rintro ⟨H', hH', himg⟩
      refine ⟨e ⁻¹' H', (e.preimage_mem_iff H').mpr hH', ?_⟩
      ext y
      have hmem : y ∈ H ↔ eSub y ∈ eSub '' H := (eSub.injective.mem_set_image).symm
      rw [hmem, himg]
      rfl
    · rintro ⟨G, hG, rfl⟩
      refine ⟨e '' G, (e.map_mem_iff G).mpr hG, ?_⟩
      ext z
      have hmem : z ∈ eSub '' (Subtype.val ⁻¹' G) ↔ eSub.symm z ∈ Subtype.val ⁻¹' G := by
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hz
          exact ⟨eSub.symm z, hz, eSub.apply_symm_apply z⟩
      rw [hmem]
      simp only [Set.mem_preimage]
      constructor
      · intro hz
        exact ⟨(eSub.symm z).1, hz, hesymm_val z⟩
      · rintro ⟨g, hg, hfg⟩
        have heq : g = (eSub.symm z).1 := e.toEquiv.injective (hfg.trans (hesymm_val z).symm)
        exact heq ▸ hg

/-- The subgeometry of `inducedAffine S` on `Y : Set S` is isomorphic to
`inducedAffine (Subtype.val '' Y)`. -/
noncomputable def isoSubgeometryInducedAffine (S : Set E) (Y : Set S) :
    Iso (subgeometry (inducedAffine S) Y) (inducedAffine (Subtype.val '' Y)) where
  toEquiv := Equiv.Set.image Subtype.val Y Subtype.val_injective
  map_mem_iff' {H} := by
    let e := Equiv.Set.image Subtype.val Y Subtype.val_injective
    have hesymm_val : ∀ z : Subtype.val '' Y, (e.symm z).1.1 = z.1 := fun z ↦
      congrArg Subtype.val (e.apply_symm_apply z)
    simp only [mem_inducedAffine_iff, mem_subgeometry_iff]
    constructor
    · rintro ⟨C, hC, himg⟩
      refine ⟨Subtype.val ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
      ext y
      have hmem : y ∈ H ↔ e y ∈ e '' H := (e.injective.mem_set_image).symm
      rw [hmem, himg]
      rfl
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨C, hC, ?_⟩
      ext z
      have hmem : z ∈ e '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' C)) ↔
          e.symm z ∈ Subtype.val ⁻¹' (Subtype.val ⁻¹' C) := by
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hz
          exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
      rw [hmem]
      change (e.symm z).1.1 ∈ C ↔ z.1 ∈ C
      rw [hesymm_val z]

/-- An injective linear map induces an isomorphism between affinely induced families. -/
noncomputable def isoInducedAffineOfInjectiveLinear {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (f : E₁ →ₗ[ℝ] E₂) (hf : Function.Injective f) (S : Set E₁) :
    Iso (inducedAffine S) (inducedAffine (f '' S)) where
  toEquiv := Equiv.Set.image f S hf
  map_mem_iff' {G} := by
    let e := Equiv.Set.image f S hf
    have hesymm_val : ∀ z : f '' S, f (e.symm z).1 = z.1 := fun z ↦
      congrArg Subtype.val (e.apply_symm_apply z)
    simp only [mem_inducedAffine_iff]
    constructor
    · rintro ⟨C, hC, himg⟩
      refine ⟨f ⁻¹' C, hC.linear_preimage f, ?_⟩
      ext x
      have hmem : x ∈ G ↔ e x ∈ e '' G := (e.injective.mem_set_image).symm
      rw [hmem, himg]
      rfl
    · rintro ⟨C, hC, rfl⟩
      refine ⟨f '' C, hC.linear_image f, ?_⟩
      ext z
      have hmem : z ∈ e '' (Subtype.val ⁻¹' C) ↔ e.symm z ∈ Subtype.val ⁻¹' C := by
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hz
          exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
      rw [hmem]
      simp only [Set.mem_preimage]
      constructor
      · intro hx
        exact ⟨(e.symm z).1, hx, hesymm_val z⟩
      · rintro ⟨c, hc, hfc⟩
        have heq : c = (e.symm z).1 := hf (hfc.trans (hesymm_val z).symm)
        exact heq ▸ hc

end InducedAffine

/-! ### Affine Convex Geometries and Exchange Property Definitions -/

section Definition

variable {X : Type*}

/-- Predicate asserting that `(X, 𝒢)` is an **affine convex geometry**, i.e., isomorphic to
`(S, inducedAffine S)` for some finite nonempty subset `S` of a Euclidean space `ℝ^d`. -/
def IsAffine (𝒢 : Set (Set X)) : Prop :=
  ∃ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
    S.Finite ∧ S.Nonempty ∧ IsIso 𝒢 (inducedAffine S)

/-- Definitional equality for `ConvexGeometry.IsAffine`. -/
theorem isAffine_def (𝒢 : Set (Set X)) :
    IsAffine 𝒢 = ∃ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
      S.Finite ∧ S.Nonempty ∧ IsIso 𝒢 (inducedAffine S) :=
  rfl

/-- Logical characterization of `ConvexGeometry.IsAffine`. -/
@[simp, grind =]
theorem isAffine_iff (𝒢 : Set (Set X)) :
    IsAffine 𝒢 ↔ ∃ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
      S.Finite ∧ S.Nonempty ∧ IsIso 𝒢 (inducedAffine S) :=
  Iff.rfl

/-- Isomorphisms preserve the property of being an affine convex geometry. -/
theorem IsIso.isAffine {Y : Type*} {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (h : IsIso 𝒢 ℋ)
    (h𝒢 : IsAffine 𝒢) : IsAffine ℋ := by
  obtain ⟨d, S, hS, hSne, hiso⟩ := h𝒢
  exact ⟨d, S, hS, hSne, h.symm.trans hiso⟩

/-- The **Levi–Sierksma exchange property** `(EP)`: for all `A : Set X` and `p ∈ hull 𝒢 A`,
`hull 𝒢 A ⊆ ⋃ a ∈ A, hull 𝒢 (insert p (A \ {a}))`. -/
def SatisfiesExchangeProperty (𝒢 : Set (Set X)) : Prop :=
  ∀ ⦃A : Set X⦄ ⦃p : X⦄, p ∈ hull 𝒢 A → hull 𝒢 A ⊆ ⋃ a ∈ A, hull 𝒢 (insert p (A \ {a}))

/-- Definitional equality for `ConvexGeometry.SatisfiesExchangeProperty`. -/
theorem satisfiesExchangeProperty_def (𝒢 : Set (Set X)) :
    SatisfiesExchangeProperty 𝒢 =
      ∀ ⦃A : Set X⦄ ⦃p : X⦄, p ∈ hull 𝒢 A → hull 𝒢 A ⊆ ⋃ a ∈ A, hull 𝒢 (insert p (A \ {a})) :=
  rfl

/-- Logical characterization of `ConvexGeometry.SatisfiesExchangeProperty`. -/
@[simp, grind =]
theorem satisfiesExchangeProperty_iff (𝒢 : Set (Set X)) :
    SatisfiesExchangeProperty 𝒢 ↔
      ∀ ⦃A : Set X⦄ ⦃p : X⦄, p ∈ hull 𝒢 A → hull 𝒢 A ⊆ ⋃ a ∈ A, hull 𝒢 (insert p (A \ {a})) :=
  Iff.rfl

/-- Isomorphisms preserve the Levi–Sierksma exchange property. -/
theorem IsIso.satisfiesExchangeProperty {Y : Type*} {𝒢 : Set (Set X)} {ℋ : Set (Set Y)}
    (h : IsIso 𝒢 ℋ) (h𝒢 : SatisfiesExchangeProperty 𝒢) : SatisfiesExchangeProperty ℋ := by
  obtain ⟨e⟩ := h
  intro B q hq y hy
  let A : Set X := e.symm '' B
  have hB : (e : X → Y) '' A = B := by
    simp only [A, Set.image_image]
    ext b
    simp
  have hqA : e.symm q ∈ hull 𝒢 A := by
    have hq' : q ∈ hull ℋ ((e : X → Y) '' A) := hB.symm ▸ hq
    rw [← e.image_hull] at hq'
    obtain ⟨p, hp, hpe⟩ := hq'
    have heq : p = e.symm q := e.toEquiv.eq_symm_apply.mpr hpe
    exact heq ▸ hp
  have hyA : e.symm y ∈ hull 𝒢 A := by
    have hy' : y ∈ hull ℋ ((e : X → Y) '' A) := hB.symm ▸ hy
    rw [← e.image_hull] at hy'
    obtain ⟨z, hz, hze⟩ := hy'
    have heq : z = e.symm y := e.toEquiv.eq_symm_apply.mpr hze
    exact heq ▸ hz
  have hyS := h𝒢 hqA hyA
  simp only [Set.mem_iUnion, exists_prop] at hyS
  obtain ⟨a, haA, hy_hull⟩ := hyS
  have ha_eq : (e : X → Y) '' insert (e.symm q) (A \ {a}) = insert q (B \ {e a}) := by
    rw [Set.image_insert_eq, e.apply_symm_apply, Set.image_sdiff e.toEquiv.injective, hB,
      Set.image_singleton]
  have hy_img : y ∈ (e : X → Y) '' hull 𝒢 (insert (e.symm q) (A \ {a})) :=
    ⟨e.symm y, hy_hull, e.apply_symm_apply y⟩
  rw [e.image_hull, ha_eq] at hy_img
  refine Set.mem_iUnion.mpr ⟨e a, Set.mem_iUnion.mpr ⟨?_, hy_img⟩⟩
  have hmem : e a ∈ (e : X → Y) '' A := ⟨a, haA, rfl⟩
  rwa [hB] at hmem

end Definition

/-! ### Convex Geometry Structure, Subgeometries, and Extreme Points -/

section ConvexGeometryAndExtreme

/-- A finite nonempty subset `S` of Euclidean space `EuclideanSpace ℝ (Fin d)` induces a convex
geometry `inducedAffine S`. -/
theorem isConvexGeometry_inducedAffine_euclidean {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Finite) (hSne : S.Nonempty) : IsConvexGeometry (inducedAffine S) := by
  classical
  have : Finite S := hS.to_subtype
  have : Nonempty S := hSne.to_subtype
  have : Fintype S := Fintype.ofFinite S
  refine ⟨‹Finite S›, ‹Nonempty S›, ⟨∅, convex_empty, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩
    exact ⟨C₁ ∩ C₂, hC₁.inter hC₂, rfl⟩
  · intro G hG hne
    rcases G.eq_empty_or_nonempty with rfl | hGne
    · obtain ⟨x₀⟩ := ‹Nonempty S›
      exact ⟨x₀, Set.notMem_empty x₀, {x₀.1}, convex_singleton x₀.1, by
        ext y; simp [Subtype.ext_iff]⟩
    · let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Subtype.val '' G)
      have hK_ne : K.Nonempty := (hGne.image Subtype.val).convexHull
      have hK_conv : Convex ℝ K := convex_convexHull ℝ _
      have hK_fin : (Subtype.val '' G).Finite := (Set.toFinite G).image Subtype.val
      have hK_closed : IsClosed K := hK_fin.isClosed_convexHull ℝ
      have hK_comp : IsComplete K := hK_closed.isComplete
      have hKG : Subtype.val ⁻¹' K = G := mem_inducedAffine_iff_convexHull.mp hG
      let U : Finset S := Finset.univ.filter (· ∉ G)
      have hUne : U.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hne
        ext x
        simp only [Set.mem_univ, iff_true]
        by_contra hx
        have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [h] at hxU
        exact Finset.notMem_empty x hxU
      let δ : S → ℝ := fun u ↦ ⨅ w : K, ‖u.1 - w.1‖
      obtain ⟨x₀, hx₀U, hx₀min⟩ := Finset.exists_min_image U δ hUne
      have hx₀G : x₀ ∉ G := (Finset.mem_filter.mp hx₀U).2
      have hx₀K : x₀.1 ∉ K := fun hmem ↦ hx₀G (hKG ▸ hmem)
      obtain ⟨p, hpK, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x₀.1
      have hpos : 0 < ‖x₀.1 - p‖ := norm_sub_pos_iff.mpr fun heq ↦ hx₀K (heq ▸ hpK)
      refine ⟨x₀, hx₀G, mem_inducedAffine_iff_convexHull.mpr ?_⟩
      refine Set.Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦
        subset_convexHull ℝ _ ⟨y, hy, rfl⟩
      by_contra hynot
      have hyG : y ∉ G := fun h ↦ hynot (Set.mem_insert_of_mem x₀ h)
      have hyne : y ≠ x₀ := fun h ↦ hynot (h ▸ Set.mem_insert x₀ G)
      have hy_join : y.1 ∈ convexJoin ℝ {x₀.1} K := by
        have hy' : y.1 ∈ convexHull ℝ (insert x₀.1 (Subtype.val '' G)) := by
          simpa [Set.image_insert_eq] using hy
        rwa [convexHull_insert (hGne.image Subtype.val)] at hy'
      rw [mem_convexJoin] at hy_join
      obtain ⟨x', hx', k, hkK, hseg⟩ := hy_join
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hseg
      have ha0 : a ≠ 0 := by
        intro ha_eq
        rw [ha_eq, zero_add] at hab
        rw [ha_eq, zero_smul, zero_add, hab, one_smul] at hy_eq
        have hy_in_K : y.1 ∈ K := hy_eq ▸ hkK
        exact hyG (hKG ▸ hy_in_K)
      have hb0 : b ≠ 0 := by
        intro hb_eq
        rw [hb_eq, add_zero] at hab
        rw [hb_eq, zero_smul, add_zero, hab, one_smul] at hy_eq
        exact hyne (Subtype.ext hy_eq.symm)
      have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
      have hb_pos : 0 < b := lt_of_le_of_ne hb hb0.symm
      have ha_lt : a < 1 := by linarith
      let q : EuclideanSpace ℝ (Fin d) := a • p + b • k
      have hqK : q ∈ K := hK_conv hpK hkK ha hb hab
      have hdiff : y.1 - q = a • (x₀.1 - p) := by
        rw [← hy_eq, smul_sub]
        dsimp [q]
        abel
      have hnorm : ‖y.1 - q‖ = a * ‖x₀.1 - p‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg ha]
      have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyG⟩
      have hinf_le : δ y ≤ ‖y.1 - q‖ :=
        ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨q, hqK⟩ : K)
      have hle_min : ‖x₀.1 - p‖ ≤ ‖y.1 - q‖ := by
        calc
          ‖x₀.1 - p‖ = δ x₀ := hpmin
          _ ≤ δ y := hx₀min y hyU
          _ ≤ ‖y.1 - q‖ := hinf_le
      have hlt : ‖y.1 - q‖ < ‖x₀.1 - p‖ := by
        rw [hnorm]
        exact mul_lt_of_lt_one_left hpos ha_lt
      linarith

/-- Every finite nonempty subset `S` of an arbitrary real vector space induces an affine family
`inducedAffine S`. -/
theorem isAffine_inducedAffine {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : S.Finite) (hSne : S.Nonempty) : IsAffine (inducedAffine S) := by
  let V : Submodule ℝ E := Submodule.span ℝ S
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS
  let d : ℕ := Module.finrank ℝ V
  let b : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let eEuc : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    b.equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  let S_V : Set V := V.subtype ⁻¹' S
  have hS_V_eq : V.subtype '' S_V = S := by
    ext x
    simp only [S_V, Set.mem_image, Submodule.coe_subtype, Set.mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Submodule.subset_span hx, hx⟩⟩
  have hS_V_fin : S_V.Finite := hS.preimage V.subtype_injective.injOn
  have hS_V_ne : S_V.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨⟨x, Submodule.subset_span hx⟩, hx⟩
  let eCongr : ↥(V.subtype '' S_V) ≃ ↥S :=
    { toFun := fun x ↦ ⟨x.1, hS_V_eq ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hS_V_eq.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let isoCongr : Iso (inducedAffine (V.subtype '' S_V)) (inducedAffine S) :=
    { toEquiv := eCongr
      map_mem_iff' := fun {G} ↦ by
        simp only [mem_inducedAffine_iff]
        constructor
        · rintro ⟨C, hC, himg⟩
          refine ⟨C, hC, ?_⟩
          ext x
          have hmem : x ∈ G ↔ eCongr x ∈ eCongr '' G :=
            (eCongr.injective.mem_set_image).symm
          rw [hmem, himg]
          rfl
        · rintro ⟨C, hC, rfl⟩
          refine ⟨C, hC, ?_⟩
          ext y
          have hmem : y ∈ eCongr '' (Subtype.val ⁻¹' C) ↔ eCongr.symm y ∈ Subtype.val ⁻¹' C := by
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact hx
            · intro hy
              exact ⟨eCongr.symm y, hy, eCongr.apply_symm_apply y⟩
          rw [hmem]
          rfl }
  let isoSub : Iso (inducedAffine S) (inducedAffine S_V) :=
    ((isoInducedAffineOfInjectiveLinear V.subtype V.subtype_injective S_V).trans isoCongr).symm
  let isoEuc : Iso (inducedAffine S_V) (inducedAffine (eEuc '' S_V)) :=
    isoInducedAffineOfInjectiveLinear eEuc.toLinearMap eEuc.injective S_V
  refine ⟨d, eEuc '' S_V, hS_V_fin.image eEuc, hS_V_ne.image eEuc, ⟨isoSub.trans isoEuc⟩⟩

/-- Every affine convex geometry is a convex geometry. -/
theorem IsAffine.isConvexGeometry {X : Type*} {𝒢 : Set (Set X)} (h𝒢 : IsAffine 𝒢) :
    IsConvexGeometry 𝒢 := by
  obtain ⟨d, S, hS, hSne, hiso⟩ := h𝒢
  exact hiso.symm.isConvexGeometry (isConvexGeometry_inducedAffine_euclidean hS hSne)

/-- Any finite nonempty subset of a real vector space yields a convex geometry `inducedAffine S`.
-/
theorem isConvexGeometry_inducedAffine {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : S.Finite) (hSne : S.Nonempty) : IsConvexGeometry (inducedAffine S) :=
  (isAffine_inducedAffine hS hSne).isConvexGeometry

/-- Every affine convex geometry is atomistic. -/
theorem IsAffine.isAtomistic {X : Type*} {𝒢 : Set (Set X)} (h𝒢 : IsAffine 𝒢) :
    IsAtomistic 𝒢 := by
  obtain ⟨d, S, _, _, hiso⟩ := h𝒢
  exact hiso.symm.isAtomistic (isAtomistic_inducedAffine S)

/-- Any nonempty subgeometry of an affine convex geometry is affine. -/
theorem IsAffine.subgeometry {X : Type*} {𝒢 : Set (Set X)} (h𝒢 : IsAffine 𝒢)
    {Y : Set X} (hY : Y.Nonempty) : IsAffine (subgeometry 𝒢 Y) := by
  obtain ⟨d, S, hS, _, ⟨e⟩⟩ := h𝒢
  have : Finite S := hS.to_subtype
  let Y' : Set S := (e : X → S) '' Y
  have hY'_fin : (Subtype.val '' Y').Finite := (Set.toFinite Y').image Subtype.val
  have hY'_ne : (Subtype.val '' Y').Nonempty := (hY.image e).image Subtype.val
  exact ⟨d, Subtype.val '' Y', hY'_fin, hY'_ne,
    ⟨(e.subgeometry Y).trans (isoSubgeometryInducedAffine S Y')⟩⟩

/-- In any real vector space, the extreme elements of `A : Set S` with respect to
`inducedAffine S` match the Euclidean extreme points of `convexHull ℝ (Subtype.val '' A)`. -/
theorem extreme_inducedAffine_eq_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (A : Set S) :
    Subtype.val '' extreme (inducedAffine S) A =
      (convexHull ℝ (Subtype.val '' A)).extremePoints ℝ := by
  ext x
  simp only [Set.mem_image, mem_extreme_iff, hull_inducedAffine, Set.mem_preimage]
  have hsdiff (a : S) : Subtype.val '' (A \ {a}) = (Subtype.val '' A) \ {a.1} := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, ⟨hbA, hba⟩, rfl⟩
      exact ⟨⟨b, hbA, rfl⟩, fun h ↦ hba (Subtype.ext h)⟩
    · rintro ⟨⟨b, hbA, rfl⟩, hba⟩
      exact ⟨b, ⟨hbA, fun h ↦ hba (congrArg Subtype.val h)⟩, rfl⟩
  constructor
  · rintro ⟨a, ⟨haA, ha_not⟩, rfl⟩
    rw [hsdiff] at ha_not
    rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ _ ⟨a, haA, rfl⟩, fun y hy z hz hseg ↦ ?_⟩
    rcases ((Subtype.val '' A) \ {a.1}).eq_empty_or_nonempty with h_emp | h_ne
    · have hsub : Subtype.val '' A = {a.1} := by
        ext w
        refine ⟨fun hw ↦ ?_, ?_⟩
        · by_contra hwa
          have hmem : w ∈ (Subtype.val '' A) \ {a.1} := ⟨hw, hwa⟩
          rw [h_emp] at hmem
          exact hmem
        · rintro rfl
          exact ⟨a, haA, rfl⟩
      rw [hsub, convexHull_singleton] at hy hz
      exact ⟨hy, hz⟩
    · by_contra hneq
      let K : Set E := convexHull ℝ ((Subtype.val '' A) \ {a.1})
      have hconv_eq : convexHull ℝ (Subtype.val '' A) = convexJoin ℝ {a.1} K := by
        have hins : insert a.1 ((Subtype.val '' A) \ {a.1}) = Subtype.val '' A :=
          Set.insert_sdiff_self_of_mem ⟨a, haA, rfl⟩
        rw [← hins, convexHull_insert h_ne]
      rw [hconv_eq, mem_convexJoin] at hy hz
      obtain ⟨y₀, hy₀, y', hy'K, hy_seg⟩ := hy
      obtain ⟨z₀, hz₀, z', hz'K, hz_seg⟩ := hz
      rw [Set.mem_singleton_iff] at hy₀ hz₀
      subst hy₀ hz₀
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hy_eq⟩ := hy_seg
      obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hz_eq⟩ := hz_seg
      obtain ⟨α, β, hα, hβ, hαβ, hmix⟩ := hseg
      have hb_pos : 0 < α * b₁ + β * b₂ := by
        by_contra hc
        have hc0 : α * b₁ + β * b₂ = 0 :=
          le_antisymm (not_lt.mp hc) (add_nonneg (mul_nonneg hα.le hb₁) (mul_nonneg hβ.le hb₂))
        have hb₁0 : b₁ = 0 := by
          have := (add_eq_zero_iff_of_nonneg (mul_nonneg hα.le hb₁)
            (mul_nonneg hβ.le hb₂)).mp hc0 |>.1
          exact (mul_eq_zero.mp this).resolve_left hα.ne'
        have hb₂0 : b₂ = 0 := by
          have := (add_eq_zero_iff_of_nonneg (mul_nonneg hα.le hb₁)
            (mul_nonneg hβ.le hb₂)).mp hc0 |>.2
          exact (mul_eq_zero.mp this).resolve_left hβ.ne'
        rw [hb₁0, add_zero] at hab₁
        rw [hb₂0, add_zero] at hab₂
        rw [hb₁0, zero_smul, add_zero, hab₁, one_smul] at hy_eq
        rw [hb₂0, zero_smul, add_zero, hab₂, one_smul] at hz_eq
        exact hneq ⟨hy_eq.symm, hz_eq.symm⟩
      let c : ℝ := α * b₁ + β * b₂
      have hc_eq : 1 - (α * a₁ + β * a₂) = c := by
        dsimp [c]
        calc
          1 - (α * a₁ + β * a₂) = α * (a₁ + b₁) + β * (a₂ + b₂) - (α * a₁ + β * a₂) := by
            rw [hab₁, hab₂, mul_one, mul_one, hαβ]
          _ = α * b₁ + β * b₂ := by ring
      have ha_comb : (α * b₁) • y' + (β * b₂) • z' = c • a.1 := by
        have h1 : α • y + β • z =
            (α * a₁ + β * a₂) • a.1 + ((α * b₁) • y' + (β * b₂) • z') := by
          rw [← hy_eq, ← hz_eq]
          module
        rw [hmix] at h1
        calc
          (α * b₁) • y' + (β * b₂) • z' = a.1 - (α * a₁ + β * a₂) • a.1 := by
            nth_rw 1 [h1]
            abel
          _ = (1 - (α * a₁ + β * a₂)) • a.1 := by rw [sub_smul, one_smul]
          _ = c • a.1 := by rw [hc_eq]
      have ha_in_K : a.1 ∈ K := by
        have hw1 : 0 ≤ α * b₁ / c := div_nonneg (mul_nonneg hα.le hb₁) hb_pos.le
        have hw2 : 0 ≤ β * b₂ / c := div_nonneg (mul_nonneg hβ.le hb₂) hb_pos.le
        have hw_sum : α * b₁ / c + β * b₂ / c = 1 := by
          rw [← add_div, div_self hb_pos.ne']
        have hrepr : (α * b₁ / c) • y' + (β * b₂ / c) • z' = a.1 := by
          apply smul_right_injective E hb_pos.ne'
          calc
            c • ((α * b₁ / c) • y' + (β * b₂ / c) • z') =
                (c * (α * b₁ / c)) • y' + (c * (β * b₂ / c)) • z' := by
              rw [smul_add, smul_smul, smul_smul]
            _ = (α * b₁) • y' + (β * b₂) • z' := by
              rw [mul_div_cancel₀ _ hb_pos.ne', mul_div_cancel₀ _ hb_pos.ne']
            _ = c • a.1 := ha_comb
        exact hrepr ▸ (convex_convexHull ℝ _) hy'K hz'K hw1 hw2 hw_sum
      exact ha_not ha_in_K
  · intro hx
    obtain ⟨a, haA, rfl⟩ := extremePoints_convexHull_subset hx
    refine ⟨a, ⟨haA, ?_⟩, rfl⟩
    rw [hsdiff]
    have hconv : Convex ℝ (convexHull ℝ (Subtype.val '' A) \ {a.1}) :=
      ((convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.mp hx).2
    intro hmem
    exact (convexHull_min (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)) hconv hmem).2 rfl

/-- In Euclidean space, `a ∈ extreme (inducedAffine S) A` iff `a ∈ A` and some continuous linear
functional strictly separates `a` from `A \ {a}`. -/
theorem mem_extreme_inducedAffine_iff_exists_strongDual {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite) {A : Set S} {a : S} :
    a ∈ extreme (inducedAffine S) A ↔
      a ∈ A ∧ ∃ l : StrongDual ℝ (EuclideanSpace ℝ (Fin d)), ∀ b ∈ A, b ≠ a → l b.1 < l a.1 := by
  have : Finite S := hS.to_subtype
  constructor
  · intro ha
    refine ⟨ha.1, ?_⟩
    have hnot : a.1 ∉ convexHull ℝ (Subtype.val '' (A \ {a})) := by
      simpa [mem_extreme_iff, hull_inducedAffine] using ha.2
    let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Subtype.val '' (A \ {a}))
    have hK_fin : (Subtype.val '' (A \ {a})).Finite := (Set.toFinite _).image Subtype.val
    obtain ⟨l, u, hlK, hla⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (hK_fin.isClosed_convexHull ℝ)
        hnot
    refine ⟨l, fun b hbA hba ↦ ?_⟩
    have hbK : b.1 ∈ K := subset_convexHull ℝ _ ⟨b, ⟨hbA, hba⟩, rfl⟩
    exact (hlK b.1 hbK).trans hla
  · rintro ⟨haA, l, hsep⟩
    refine ⟨haA, fun ha_hull ↦ ?_⟩
    rw [hull_inducedAffine, Set.mem_preimage] at ha_hull
    let H : Set (EuclideanSpace ℝ (Fin d)) := {x | l x < l a.1}
    have hH_conv : Convex ℝ H := (convex_Iio (l a.1)).linear_preimage l.toLinearMap
    have hsub : Subtype.val '' (A \ {a}) ⊆ H := by
      rintro _ ⟨b, ⟨hbA, hba⟩, rfl⟩
      exact hsep b hbA hba
    exact lt_irrefl (l a.1) (convexHull_min hsub hH_conv ha_hull)

end ConvexGeometryAndExtreme

/-! ### Levi–Sierksma Exchange Property -/

section ExchangeProperty

/-- **Euclidean/Vector-Space Exchange Lemma**: for any `p, x ∈ convexHull ℝ A` in a real vector
space, there exists `a ∈ A` with `x ∈ convexHull ℝ (insert p (A \ {a}))`. -/
theorem convexHull_exchange {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E} {p x : E}
    (hp : p ∈ convexHull ℝ A) (hx : x ∈ convexHull ℝ A) :
    ∃ a ∈ A, x ∈ convexHull ℝ (insert p (A \ {a})) := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hp hx
  simp only [Set.mem_iUnion] at hp hx
  obtain ⟨t₁, ht₁A, hpt₁⟩ := hp
  obtain ⟨t₂, ht₂A, hxt₂⟩ := hx
  let s : Finset E := t₁ ∪ t₂
  have hsA : (s : Set E) ⊆ A := by
    rw [Finset.coe_union]
    exact Set.union_subset ht₁A ht₂A
  have hps : p ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono Finset.subset_union_left hpt₁
  have hxs : x ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono Finset.subset_union_right hxt₂
  obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := Finset.mem_convexHull'.mp hps
  obtain ⟨d, hd_nn, hd_sum, hd_eq⟩ := Finset.mem_convexHull'.mp hxs
  let t : Finset E := s.filter (fun y ↦ 0 < c y)
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hc_zero : ∀ y ∈ s, c y = 0 := fun y hy ↦ by
      have hnot : ¬ (0 < c y) := fun hpos ↦ by
        have hmem : y ∈ t := Finset.mem_filter.mpr ⟨hy, hpos⟩
        rw [h] at hmem
        exact Finset.notMem_empty y hmem
      exact le_antisymm (not_lt.mp hnot) (hc_nn y hy)
    have hsum0 : ∑ y ∈ s, c y = 0 := Finset.sum_eq_zero hc_zero
    linarith
  obtain ⟨a, ha_t, ha_min⟩ := Finset.exists_min_image t (fun y ↦ d y / c y) ht_ne
  have ha_s : a ∈ s := (Finset.mem_filter.mp ha_t).1
  have hca_pos : 0 < c a := (Finset.mem_filter.mp ha_t).2
  let r : ℝ := d a / c a
  have hr_nn : 0 ≤ r := div_nonneg (hd_nn a ha_s) hca_pos.le
  have hle_y : ∀ y ∈ s, r * c y ≤ d y := fun y hy ↦ by
    by_cases hy_pos : 0 < c y
    · have hy_t : y ∈ t := Finset.mem_filter.mpr ⟨hy, hy_pos⟩
      exact (le_div_iff₀ hy_pos).mp (ha_min y hy_t)
    · have hcy0 : c y = 0 := le_antisymm (not_lt.mp hy_pos) (hc_nn y hy)
      rw [hcy0, mul_zero]
      exact hd_nn y hy
  have hc_t_sum : ∑ y ∈ t, c y = 1 := by
    rw [← hc_sum]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun y hy hnt ↦ ?_
    have hnot : ¬ (0 < c y) := fun hpos ↦ hnt (Finset.mem_filter.mpr ⟨hy, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hc_nn y hy)
  have hr_le : r ≤ 1 := by
    calc
      r = r * ∑ y ∈ t, c y := by rw [hc_t_sum, mul_one]
      _ = ∑ y ∈ t, r * c y := Finset.mul_sum t c r
      _ ≤ ∑ y ∈ t, d y := Finset.sum_le_sum fun y hy ↦ hle_y y (Finset.mem_filter.mp hy).1
      _ ≤ ∑ y ∈ s, d y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ ↦ hd_nn y hy
      _ = 1 := hd_sum
  have hsub_ext : insert p ↑(s.erase a) ⊆ insert p (A \ {a}) := by
    refine Set.insert_subset_insert ?_
    intro y hy
    rw [Finset.coe_erase] at hy
    exact ⟨hsA hy.1, hy.2⟩
  refine ⟨a, hsA ha_s, convexHull_mono hsub_ext ?_⟩
  rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
  · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hrc_a : r * c a = d a := div_mul_cancel₀ (d a) hca_pos.ne'
    let d' : E → ℝ := fun y ↦ (1 - r)⁻¹ * (d y - r * c y)
    have hd'_nn : ∀ y ∈ s.erase a, 0 ≤ d' y := fun y hy ↦
      mul_nonneg (inv_nonneg.mpr h1r_pos.le) (sub_nonneg.mpr (hle_y y (Finset.mem_of_mem_erase hy)))
    have hsum_c_er : ∑ y ∈ s.erase a, c y = 1 - c a := by
      have := Finset.add_sum_erase s c ha_s
      linarith
    have hsum_d_er : ∑ y ∈ s.erase a, d y = 1 - d a := by
      have := Finset.add_sum_erase s d ha_s
      linarith
    have hd'_sum : ∑ y ∈ s.erase a, d' y = 1 := by
      have hsum_diff : ∑ y ∈ s.erase a, (d y - r * c y) = 1 - r := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_d_er, hsum_c_er]
        linarith
      dsimp [d']
      rw [← Finset.mul_sum, hsum_diff, inv_mul_cancel₀ h1r_pos.ne']
    let k : E := ∑ y ∈ s.erase a, d' y • y
    have hk_mem : k ∈ convexHull ℝ (insert p ↑(s.erase a)) := by
      apply convexHull_mono (Set.subset_insert p _)
      exact Finset.mem_convexHull'.mpr ⟨d', hd'_nn, hd'_sum, rfl⟩
    have hp_mem : p ∈ convexHull ℝ (insert p ↑(s.erase a)) :=
      subset_convexHull ℝ _ (Set.mem_insert p _)
    have hcombo : r • p + (1 - r) • k = x := by
      have h1rk : (1 - r) • k = ∑ y ∈ s.erase a, (d y - r * c y) • y := by
        dsimp [k, d']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ h1r_pos.ne', one_mul]
      have hlin_diff : ∑ y ∈ s.erase a, (d y - r * c y) • y =
          (∑ y ∈ s.erase a, d y • y) - r • (∑ y ∈ s.erase a, c y • y) := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      have hpc : c a • a + ∑ y ∈ s.erase a, c y • y = p := by
        rw [Finset.add_sum_erase s (fun y ↦ c y • y) ha_s, hc_eq]
      have hxd : d a • a + ∑ y ∈ s.erase a, d y • y = x := by
        rw [Finset.add_sum_erase s (fun y ↦ d y • y) ha_s, hd_eq]
      rw [h1rk, hlin_diff]
      calc
        r • p + ((∑ y ∈ s.erase a, d y • y) - r • ∑ y ∈ s.erase a, c y • y) =
            r • (c a • a + ∑ y ∈ s.erase a, c y • y) +
              ((∑ y ∈ s.erase a, d y • y) - r • ∑ y ∈ s.erase a, c y • y) := by
          nth_rw 1 [← hpc]
        _ = (r * c a) • a + ∑ y ∈ s.erase a, d y • y := by
          rw [smul_add, smul_smul]
          abel
        _ = d a • a + ∑ y ∈ s.erase a, d y • y := by rw [hrc_a]
        _ = x := hxd
    have hx_seg : x ∈ segment ℝ k p :=
      ⟨1 - r, r, sub_nonneg.mpr hr_le, hr_nn, sub_add_cancel 1 r, by
        rw [add_comm, hcombo]⟩
    exact (convex_convexHull ℝ _).segment_subset hk_mem hp_mem hx_seg
  · have hsum_diff0 : ∑ y ∈ s, (d y - c y) = 0 := by
      rw [Finset.sum_sub_distrib, hd_sum, hc_sum, sub_self]
    have hdiff_nn : ∀ y ∈ s, 0 ≤ d y - c y := fun y hy ↦ by
      have := hle_y y hy
      rw [hr_eq, one_mul] at this
      exact sub_nonneg.mpr this
    have heq_coeff : ∀ y ∈ s, d y = c y := fun y hy ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_diff0 y hy
      exact sub_eq_zero.mp h0
    have hxp : x = p := by
      rw [← hd_eq, ← hc_eq]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [heq_coeff y hy]
    rw [hxp]
    exact subset_convexHull ℝ _ (Set.mem_insert p _)

/-- Every affinely induced family satisfies the Levi–Sierksma exchange property `(EP)`. -/
theorem satisfiesExchangeProperty_inducedAffine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) : SatisfiesExchangeProperty (inducedAffine S) := by
  intro A p hp x hx
  rw [hull_inducedAffine, Set.mem_preimage] at hp hx
  obtain ⟨b, ⟨a, haA, rfl⟩, hx_cov⟩ := convexHull_exchange hp hx
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨haA, ?_⟩⟩
  rw [hull_inducedAffine, Set.mem_preimage]
  have hsdiff : insert p.1 ((Subtype.val '' A) \ {a.1}) = Subtype.val '' insert p (A \ {a}) := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨⟨c, hcA, rfl⟩, hca⟩)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨c, Or.inr ⟨hcA, fun h ↦ hca (congrArg Subtype.val h)⟩, rfl⟩
    · rintro ⟨c, rfl | ⟨hcA, hca⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨c, hcA, rfl⟩, fun h ↦ hca (Subtype.ext h)⟩
  rwa [← hsdiff]

/-- Every affine convex geometry satisfies the Levi–Sierksma exchange property `(EP)`. -/
theorem IsAffine.satisfiesExchangeProperty {X : Type*} {𝒢 : Set (Set X)} (h𝒢 : IsAffine 𝒢) :
    SatisfiesExchangeProperty 𝒢 := by
  obtain ⟨d, S, _, _, hiso⟩ := h𝒢
  exact hiso.symm.satisfiesExchangeProperty (satisfiesExchangeProperty_inducedAffine S)

end ExchangeProperty

/-! ### Positive and Non-Affine Atomistic Witnesses -/

section Witnesses

/-- Three collinear points `{0, 1, 2}` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def collinearFin3 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2}

/-- `collinearFin3` is finite. -/
theorem finite_collinearFin3 : collinearFin3.Finite := by
  let pt (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)
  have heq : collinearFin3 = {pt 0, pt 1, pt 2} := by
    ext x
    simp only [collinearFin3, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h0 | h1 | h2)
      · exact Or.inl (by ext i; fin_cases i; exact h0)
      · exact Or.inr (Or.inl (by ext i; fin_cases i; exact h1))
      · exact Or.inr (Or.inr (by ext i; fin_cases i; exact h2))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rw [heq]
  exact Set.toFinite _

/-- `collinearFin3` is nonempty. -/
theorem nonempty_collinearFin3 : collinearFin3.Nonempty :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 0), Or.inl rfl⟩

/-- `inducedAffine collinearFin3` is an affine convex geometry. -/
theorem isAffine_inducedAffine_collinearFin3 : IsAffine (inducedAffine collinearFin3) :=
  isAffine_inducedAffine finite_collinearFin3 nonempty_collinearFin3

/-- `inducedAffine collinearFin3` is a convex geometry. -/
theorem isConvexGeometry_inducedAffine_collinearFin3 :
    IsConvexGeometry (inducedAffine collinearFin3) :=
  isConvexGeometry_inducedAffine finite_collinearFin3 nonempty_collinearFin3

/-- In `collinearFin3`, the midpoint `1` belongs to `hull` of `{0, 2}` and is not extreme in
`Set.univ`, showing `inducedAffine collinearFin3` is a genuine non-discrete affine convex
geometry. -/
theorem midPoint_mem_hull_collinearFin3 :
    let pt0 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 0)
    let pt1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let pt2 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 2)
    let p0 : collinearFin3 := ⟨pt0, Or.inl rfl⟩
    let p1 : collinearFin3 := ⟨pt1, Or.inr (Or.inl rfl)⟩
    let p2 : collinearFin3 := ⟨pt2, Or.inr (Or.inr rfl)⟩
    p1 ∈ hull (inducedAffine collinearFin3) ({p0, p2} : Set collinearFin3) ∧
      p1 ∉ extreme (inducedAffine collinearFin3) Set.univ := by
  intro pt0 pt1 pt2 p0 p1 p2
  have hmid : pt1 ∈ convexHull ℝ ({pt0, pt2} : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hcombo : (1 / 2 : ℝ) • pt0 + (1 / 2 : ℝ) • pt2 = pt1 := by
      ext i
      change (1 / 2 : ℝ) * (0 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) = (1 : ℝ)
      norm_num
    have hseg : pt1 ∈ segment ℝ pt0 pt2 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcombo⟩
    exact segment_subset_convexHull (Or.inl rfl) (Or.inr rfl) hseg
  have hp1_hull : p1 ∈ hull (inducedAffine collinearFin3) ({p0, p2} : Set collinearFin3) := by
    rw [hull_inducedAffine, Set.mem_preimage]
    simpa [p0, p1, p2, Set.image_pair] using hmid
  refine ⟨hp1_hull, fun hext ↦ ?_⟩
  have hsub : ({p0, p2} : Set collinearFin3) ⊆ Set.univ \ {p1} := by
    rintro x (rfl | rfl)
    · refine ⟨Set.mem_univ _, fun h ↦ ?_⟩
      have hv := congrArg (fun z : collinearFin3 ↦ z.1 0) h
      change (0 : ℝ) = (1 : ℝ) at hv
      norm_num at hv
    · refine ⟨Set.mem_univ _, fun h ↦ ?_⟩
      have hv := congrArg (fun z : collinearFin3 ↦ z.1 0) h
      change (2 : ℝ) = (1 : ℝ) at hv
      norm_num at hv
  exact hext.2 (hull_mono (inducedAffine collinearFin3) hsub hp1_hull)

/-- The 4-element atomistic convex geometry `2^{0,1,2,3} \ {{0, 3}, {0, 1, 3}, {0, 2, 3}}` on
`Fin 4`, failing the Levi–Sierksma exchange property and hence non-affine. -/
def nonAffineAtomisticFin4 : Set (Set (Fin 4)) :=
  Set.univ \ {({0, 3} : Set (Fin 4)), {0, 1, 3}, {0, 2, 3}}

/-- Definitional equality for `ConvexGeometry.nonAffineAtomisticFin4`. -/
theorem nonAffineAtomisticFin4_def :
    nonAffineAtomisticFin4 = Set.univ \ {({0, 3} : Set (Fin 4)), {0, 1, 3}, {0, 2, 3}} :=
  rfl

/-- Membership characterization for `ConvexGeometry.nonAffineAtomisticFin4`. -/
@[simp, grind =]
theorem mem_nonAffineAtomisticFin4_iff (G : Set (Fin 4)) :
    G ∈ nonAffineAtomisticFin4 ↔
      G ≠ {0, 3} ∧ G ≠ {0, 1, 3} ∧ G ≠ {0, 2, 3} := by
  simp [nonAffineAtomisticFin4, not_or]

private lemma mem_nonAffineAtomisticFin4_iff_imp (G : Set (Fin 4)) :
    G ∈ nonAffineAtomisticFin4 ↔
      ((0 : Fin 4) ∈ G → (3 : Fin 4) ∈ G → (1 : Fin 4) ∈ G ∧ (2 : Fin 4) ∈ G) := by
  rw [mem_nonAffineAtomisticFin4_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ h0G h3G
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with h1n | h2n
    · by_cases h2G : (2 : Fin 4) ∈ G
      · apply h3
        ext i; fin_cases i <;> simp [h0G, h1n, h2G, h3G]
      · apply h1
        ext i; fin_cases i <;> simp [h0G, h1n, h2G, h3G]
    · by_cases h1G : (1 : Fin 4) ∈ G
      · apply h2
        ext i; fin_cases i <;> simp [h0G, h1G, h2n, h3G]
      · apply h1
        ext i; fin_cases i <;> simp [h0G, h1G, h2n, h3G]
  · intro himp
    refine ⟨?_, ?_, ?_⟩ <;> intro heq
    · have := himp (heq ▸ by simp) (heq ▸ by simp)
      have h1_mem : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := heq ▸ this.1
      simp at h1_mem
    · have := himp (heq ▸ by simp) (heq ▸ by simp)
      have h2_mem : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) := heq ▸ this.2
      simp at h2_mem
    · have := himp (heq ▸ by simp) (heq ▸ by simp)
      have h1_mem : (1 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)) := heq ▸ this.1
      simp at h1_mem

/-- `nonAffineAtomisticFin4` is a convex geometry on `Fin 4`. -/
theorem isConvexGeometry_nonAffineAtomisticFin4 : IsConvexGeometry nonAffineAtomisticFin4 := by
  refine ⟨inferInstance, inferInstance,
    by rw [mem_nonAffineAtomisticFin4_iff_imp]; intro h0; exact absurd h0 (by simp), ?_, ?_⟩
  · intro F G hF hG
    rw [mem_nonAffineAtomisticFin4_iff_imp] at hF hG ⊢
    exact fun h0 h3 ↦ ⟨⟨(hF h0.1 h3.1).1, (hG h0.2 h3.2).1⟩,
      ⟨(hF h0.1 h3.1).2, (hG h0.2 h3.2).2⟩⟩
  · intro G hG hne
    rw [mem_nonAffineAtomisticFin4_iff_imp] at hG
    by_cases h1 : (1 : Fin 4) ∈ G
    · by_cases h2 : (2 : Fin 4) ∈ G
      · obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ G := by
          by_contra h
          push Not at h
          exact hne (Set.eq_univ_of_forall h)
        refine ⟨x, hx, ?_⟩
        rw [mem_nonAffineAtomisticFin4_iff_imp]
        exact fun _ _ ↦ ⟨Set.mem_insert_of_mem x h1, Set.mem_insert_of_mem x h2⟩
      · refine ⟨2, h2, ?_⟩
        rw [mem_nonAffineAtomisticFin4_iff_imp]
        intro h0 h3
        rcases h0 with h02 | h0G
        · exact absurd h02 (by decide)
        · rcases h3 with h32 | h3G
          · exact absurd h32 (by decide)
          · exact ⟨Set.mem_insert_of_mem 2 (hG h0G h3G).1, Set.mem_insert 2 G⟩
    · refine ⟨1, h1, ?_⟩
      rw [mem_nonAffineAtomisticFin4_iff_imp]
      intro h0 h3
      rcases h0 with h01 | h0G
      · exact absurd h01 (by decide)
      · rcases h3 with h31 | h3G
        · exact absurd h31 (by decide)
        · exact ⟨Set.mem_insert 1 G, Set.mem_insert_of_mem 1 (hG h0G h3G).2⟩

/-- `nonAffineAtomisticFin4` is atomistic. -/
theorem isAtomistic_nonAffineAtomisticFin4 : IsAtomistic nonAffineAtomisticFin4 := by
  intro x
  rw [mem_nonAffineAtomisticFin4_iff_imp]
  intro h0 h3
  rw [Set.mem_singleton_iff] at h0 h3
  exact absurd (h0.trans h3.symm) (by decide)

/-- `nonAffineAtomisticFin4` fails the Levi–Sierksma exchange property `(EP)` on `A = {0, 3}`
with `p = 1 ∈ hull {0, 3}` and `2 ∈ hull {0, 3}`. -/
theorem not_satisfiesExchangeProperty_nonAffineAtomisticFin4 :
    ¬ SatisfiesExchangeProperty nonAffineAtomisticFin4 := by
  intro hex
  have h03_univ : hull nonAffineAtomisticFin4 ({0, 3} : Set (Fin 4)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [mem_hull_iff]
    intro G hG hsub
    rw [mem_nonAffineAtomisticFin4_iff_imp] at hG
    have h12 := hG (hsub (Or.inl rfl)) (hsub (Or.inr rfl))
    fin_cases y
    · exact hsub (Or.inl rfl)
    · exact h12.1
    · exact h12.2
    · exact hsub (Or.inr rfl)
  have h1 : (1 : Fin 4) ∈ hull nonAffineAtomisticFin4 ({0, 3} : Set (Fin 4)) := by
    rw [h03_univ]; exact Set.mem_univ 1
  have h2 : (2 : Fin 4) ∈ hull nonAffineAtomisticFin4 ({0, 3} : Set (Fin 4)) := by
    rw [h03_univ]; exact Set.mem_univ 2
  have hunion := hex h1 h2
  simp only [Set.mem_iUnion, exists_prop] at hunion
  obtain ⟨a, haA, h2_in⟩ := hunion
  rcases haA with rfl | rfl
  · have hmem13 : insert (1 : Fin 4) (({0, 3} : Set (Fin 4)) \ {0}) ∈ nonAffineAtomisticFin4 := by
      rw [mem_nonAffineAtomisticFin4_iff_imp]
      intro h0
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h0
      rcases h0 with h01 | ⟨(h00 | h03), h0n⟩
      · exact absurd h01 (by decide)
      · exact absurd h00 h0n
      · exact absurd h03 (by decide)
    have h2_mem := hull_minimal Set.Subset.rfl hmem13 h2_in
    simp at h2_mem
  · have hmem01 : insert (1 : Fin 4) (({0, 3} : Set (Fin 4)) \ {3}) ∈ nonAffineAtomisticFin4 := by
      rw [mem_nonAffineAtomisticFin4_iff_imp]
      intro _ h3
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at h3
      rcases h3 with h31 | ⟨(h30 | h33), h3n⟩
      · exact absurd h31 (by decide)
      · exact absurd h30 (by decide)
      · exact absurd h33 h3n
    have h2_mem := hull_minimal Set.Subset.rfl hmem01 h2_in
    simp at h2_mem

/-- `nonAffineAtomisticFin4` is not an affine convex geometry. -/
theorem not_isAffine_nonAffineAtomisticFin4 : ¬ IsAffine nonAffineAtomisticFin4 :=
  fun h ↦ not_satisfiesExchangeProperty_nonAffineAtomisticFin4 h.satisfiesExchangeProperty

end Witnesses

end ConvexGeometry
