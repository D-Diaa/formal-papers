module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Closure

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Finite Convex Geometries: Axioms, Convex Hulls, Subgeometries, and Isomorphisms

This module develops the axiomatic foundations of finite convex geometries following Edelman and
Jamison (1985), modeled directly on `Set (Set X)` without proxy wrapper structs:

1. **Convex geometry axioms (`ConvexGeometry.IsConvexGeometry`)**: finiteness and nonemptiness
   of the ground set `X`, empty-set containment, closure under binary (hence arbitrary)
   intersection, and upgradability (`G ≠ Set.univ → ∃ x ∉ G, insert x G ∈ 𝒢`). Also defines
   atomisticity (`ConvexGeometry.IsAtomistic`).
2. **Convex hull operator (`ConvexGeometry.hull`)**: intersection of all convex supersets,
   bundled as a `ClosureOperator (Set X)` with fixed points equal to `𝒢`, together with the
   chain-slicing lemma and the **anti-exchange property**
   (`ConvexGeometry.IsConvexGeometry.anti_exchange`).
3. **Subgeometries (`ConvexGeometry.subgeometry`)**: the induced convex geometry on any nonempty
   subset `Y ⊆ Z`, with exact hull restriction `hull (subgeometry 𝒢 Y) A = Subtype.val ⁻¹'
   hull 𝒢 (Subtype.val '' A)`.
4. **Isomorphisms (`ConvexGeometry.Iso`, `ConvexGeometry.IsIso`)**: universe-polymorphic
   bijections preserving and reflecting convex sets, preserving `IsConvexGeometry`, `IsAtomistic`,
   and `hull`.
5. **Non-vacuity and sharpness witnesses on `Fin 2`**: `ConvexGeometry.chainFin2` (non-atomistic
   convex geometry), `ConvexGeometry.discreteFin2` (atomistic convex geometry), and
   `ConvexGeometry.nonConvexGeometryFin2` (satisfies empty-set and intersection closure yet fails
   upgradability).

## Main declarations

- `ConvexGeometry.IsConvexGeometry`, `ConvexGeometry.isConvexGeometry_def`,
  `ConvexGeometry.isConvexGeometry_iff`, `ConvexGeometry.IsConvexGeometry.finite`,
  `ConvexGeometry.IsConvexGeometry.nonempty`, `ConvexGeometry.IsAtomistic`,
  `ConvexGeometry.isAtomistic_def`, `ConvexGeometry.isAtomistic_iff`: predicates and core API.
- `ConvexGeometry.hull`, `ConvexGeometry.hull_def`, `ConvexGeometry.subset_hull`,
  `ConvexGeometry.hull_mono`, `ConvexGeometry.IsConvexGeometry.hull_mem`,
  `ConvexGeometry.IsConvexGeometry.closureOperator`,
  `ConvexGeometry.IsConvexGeometry.anti_exchange`: convex hull closure operator and anti-exchange.
- `ConvexGeometry.subgeometry`, `ConvexGeometry.subgeometry_def`,
  `ConvexGeometry.mem_subgeometry_iff`, `ConvexGeometry.IsConvexGeometry.subgeometry`,
  `ConvexGeometry.hull_subgeometry`: induced subgeometries.
- `ConvexGeometry.Iso`, `ConvexGeometry.IsIso`, `ConvexGeometry.isIso_refl`,
  `ConvexGeometry.IsIso.symm`, `ConvexGeometry.IsIso.trans`,
  `ConvexGeometry.IsIso.isConvexGeometry`, `ConvexGeometry.IsIso.isAtomistic`: isomorphism API.
- `ConvexGeometry.chainFin2`, `ConvexGeometry.discreteFin2`,
  `ConvexGeometry.nonConvexGeometryFin2`: concrete positive, separation, and sharpness witnesses.
-/

@[expose] public section

namespace ConvexGeometry

section Axioms

variable {X : Type*}

/-- A family `𝒢 : Set (Set X)` on a finite nonempty set `X` is a **convex geometry** if `∅ ∈ 𝒢`,
`𝒢` is closed under binary intersection, and every proper convex set `G ≠ Set.univ` can be
upgraded to `insert x G ∈ 𝒢` for some `x ∉ G`. -/
def IsConvexGeometry (𝒢 : Set (Set X)) : Prop :=
  Finite X ∧ Nonempty X ∧ (∅ : Set X) ∈ 𝒢 ∧
    (∀ ⦃F G : Set X⦄, F ∈ 𝒢 → G ∈ 𝒢 → F ∩ G ∈ 𝒢) ∧
    ∀ ⦃G : Set X⦄, G ∈ 𝒢 → G ≠ Set.univ → ∃ x ∉ G, insert x G ∈ 𝒢

/-- Definitional equality for `ConvexGeometry.IsConvexGeometry`. -/
theorem isConvexGeometry_def (𝒢 : Set (Set X)) :
    IsConvexGeometry 𝒢 =
      (Finite X ∧ Nonempty X ∧ (∅ : Set X) ∈ 𝒢 ∧
        (∀ ⦃F G : Set X⦄, F ∈ 𝒢 → G ∈ 𝒢 → F ∩ G ∈ 𝒢) ∧
        ∀ ⦃G : Set X⦄, G ∈ 𝒢 → G ≠ Set.univ → ∃ x ∉ G, insert x G ∈ 𝒢) :=
  rfl

/-- Logical characterization of `ConvexGeometry.IsConvexGeometry`. -/
theorem isConvexGeometry_iff (𝒢 : Set (Set X)) :
    IsConvexGeometry 𝒢 ↔
      Finite X ∧ Nonempty X ∧ (∅ : Set X) ∈ 𝒢 ∧
        (∀ ⦃F G : Set X⦄, F ∈ 𝒢 → G ∈ 𝒢 → F ∩ G ∈ 𝒢) ∧
        ∀ ⦃G : Set X⦄, G ∈ 𝒢 → G ≠ Set.univ → ∃ x ∉ G, insert x G ∈ 𝒢 :=
  Iff.rfl

/-- A set family `𝒢 : Set (Set X)` is **atomistic** if every singleton `{x}` belongs to `𝒢`. -/
def IsAtomistic (𝒢 : Set (Set X)) : Prop :=
  ∀ x : X, ({x} : Set X) ∈ 𝒢

/-- Definitional equality for `ConvexGeometry.IsAtomistic`. -/
theorem isAtomistic_def (𝒢 : Set (Set X)) :
    IsAtomistic 𝒢 = ∀ x : X, ({x} : Set X) ∈ 𝒢 :=
  rfl

/-- Logical characterization of `ConvexGeometry.IsAtomistic`. -/
@[simp, grind =]
theorem isAtomistic_iff (𝒢 : Set (Set X)) :
    IsAtomistic 𝒢 ↔ ∀ x : X, ({x} : Set X) ∈ 𝒢 :=
  Iff.rfl

/-- Every singleton is convex in an atomistic family. -/
theorem IsAtomistic.singleton_mem {𝒢 : Set (Set X)} (h𝒢 : IsAtomistic 𝒢) (x : X) :
    ({x} : Set X) ∈ 𝒢 :=
  h𝒢 x

variable {𝒢 : Set (Set X)}

/-- The ground set of a convex geometry is finite. -/
theorem IsConvexGeometry.finite (h𝒢 : IsConvexGeometry 𝒢) : Finite X :=
  h𝒢.1

/-- The ground set of a convex geometry is nonempty. -/
theorem IsConvexGeometry.nonempty (h𝒢 : IsConvexGeometry 𝒢) : Nonempty X :=
  h𝒢.2.1

/-- The empty set belongs to every convex geometry. -/
theorem IsConvexGeometry.empty_mem (h𝒢 : IsConvexGeometry 𝒢) : (∅ : Set X) ∈ 𝒢 :=
  h𝒢.2.2.1

/-- Convex sets in a convex geometry are closed under binary intersection. -/
theorem IsConvexGeometry.inter_mem (h𝒢 : IsConvexGeometry 𝒢) {F G : Set X} (hF : F ∈ 𝒢)
    (hG : G ∈ 𝒢) : F ∩ G ∈ 𝒢 :=
  h𝒢.2.2.2.1 hF hG

/-- Every proper convex set `G ≠ Set.univ` can be enlarged by one element `x ∉ G` inside `𝒢`. -/
theorem IsConvexGeometry.exists_insert_mem (h𝒢 : IsConvexGeometry 𝒢) {G : Set X} (hG : G ∈ 𝒢)
    (hne : G ≠ Set.univ) : ∃ x ∉ G, insert x G ∈ 𝒢 :=
  h𝒢.2.2.2.2 hG hne

private lemma exists_univ_of_mem_aux [Finite X] (h𝒢 : IsConvexGeometry 𝒢) :
    ∀ (k : ℕ) {G : Set X}, G ∈ 𝒢 → (Set.univ \ G).ncard = k → Set.univ ∈ 𝒢
  | 0, G, hG, hzero => by
      have hfin : (Set.univ \ G).Finite := Set.toFinite _
      rw [Set.ncard_eq_zero hfin, Set.sdiff_eq_empty, Set.univ_subset_iff] at hzero
      rwa [← hzero]
  | k + 1, G, hG, hcard => by
      have hne : G ≠ Set.univ := by
        intro heq
        rw [heq, Set.sdiff_self, Set.ncard_empty] at hcard
        exact Nat.succ_ne_zero k hcard.symm
      obtain ⟨x, hxG, hins⟩ := h𝒢.exists_insert_mem hG hne
      have hsub : Set.univ \ insert x G ⊂ Set.univ \ G := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
        · intro y hy
          exact ⟨hy.1, fun hyG ↦ hy.2 (Set.mem_insert_of_mem x hyG)⟩
        · have hxmem : x ∈ Set.univ \ G := ⟨Set.mem_univ x, hxG⟩
          rw [← heq] at hxmem
          exact hxmem.2 (Set.mem_insert x G)
      have hfin : (Set.univ \ G).Finite := Set.toFinite _
      have _hlt : (Set.univ \ insert x G).ncard < k + 1 :=
        hcard ▸ Set.ncard_lt_ncard hsub hfin
      exact exists_univ_of_mem_aux h𝒢 (Set.univ \ insert x G).ncard hins rfl
termination_by k => k

/-- The ground set `Set.univ` belongs to every convex geometry. -/
theorem IsConvexGeometry.univ_mem (h𝒢 : IsConvexGeometry 𝒢) : Set.univ ∈ 𝒢 := by
  have : Finite X := h𝒢.finite
  exact exists_univ_of_mem_aux h𝒢 (Set.univ \ (∅ : Set X)).ncard h𝒢.empty_mem rfl

private lemma sInter_finset_mem (h𝒢 : IsConvexGeometry 𝒢) {ℱ : Finset (Set X)}
    (hℱ : ∀ G ∈ ℱ, G ∈ 𝒢) : ⋂ G ∈ ℱ, G ∈ 𝒢 := by
  classical
  induction ℱ using Finset.induction with
  | empty => simp [h𝒢.univ_mem]
  | @insert G ℱ hG ih =>
      rw [Finset.set_biInter_insert]
      exact h𝒢.inter_mem (hℱ G (Finset.mem_insert_self G ℱ))
        (ih fun H hH ↦ hℱ H (Finset.mem_insert_of_mem hH))

/-- Convex sets in a convex geometry are closed under arbitrary `sInter`. -/
theorem IsConvexGeometry.sInter_mem (h𝒢 : IsConvexGeometry 𝒢) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ 𝒢) :
    ⋂₀ ℱ ∈ 𝒢 := by
  classical
  have : Finite X := h𝒢.finite
  have hfin : ℱ.Finite := Set.toFinite ℱ
  rw [Set.sInter_eq_biInter, ← hfin.coe_toFinset]
  exact sInter_finset_mem h𝒢 fun G hG ↦ hℱ (hfin.mem_toFinset.mp hG)

end Axioms

/-! ### Convex Hull Operator and Anti-Exchange -/

section Hull

variable {X : Type*}

/-- The **convex hull** of `A : Set X` with respect to `𝒢 : Set (Set X)` is the intersection of
all members of `𝒢` containing `A`. -/
noncomputable def hull (𝒢 : Set (Set X)) (A : Set X) : Set X :=
  ⋂₀ {G ∈ 𝒢 | A ⊆ G}

/-- Definitional equality for `ConvexGeometry.hull`. -/
theorem hull_def (𝒢 : Set (Set X)) (A : Set X) :
    hull 𝒢 A = ⋂₀ {G ∈ 𝒢 | A ⊆ G} :=
  rfl

/-- Every set is contained in its convex hull. -/
theorem subset_hull (𝒢 : Set (Set X)) (A : Set X) : A ⊆ hull 𝒢 A :=
  Set.subset_sInter fun _ h ↦ h.2

/-- Any convex superset of `A` contains `hull 𝒢 A`. -/
theorem hull_minimal {𝒢 : Set (Set X)} {A G : Set X} (hAG : A ⊆ G) (hG : G ∈ 𝒢) :
    hull 𝒢 A ⊆ G :=
  Set.sInter_subset_of_mem ⟨hG, hAG⟩

/-- `hull 𝒢 A ⊆ G` iff `A ⊆ G`, whenever `G ∈ 𝒢`. -/
theorem hull_subset_iff {𝒢 : Set (Set X)} {A G : Set X} (hG : G ∈ 𝒢) :
    hull 𝒢 A ⊆ G ↔ A ⊆ G :=
  ⟨(subset_hull 𝒢 A).trans, fun h ↦ hull_minimal h hG⟩

/-- Membership characterization for `ConvexGeometry.hull`. -/
theorem mem_hull_iff {𝒢 : Set (Set X)} {A : Set X} {x : X} :
    x ∈ hull 𝒢 A ↔ ∀ G ∈ 𝒢, A ⊆ G → x ∈ G := by
  simp [hull]

/-- The convex hull operator is monotone. -/
theorem hull_mono (𝒢 : Set (Set X)) {A B : Set X} (hAB : A ⊆ B) : hull 𝒢 A ⊆ hull 𝒢 B :=
  Set.sInter_subset_sInter fun _ h ↦ ⟨h.1, hAB.trans h.2⟩

/-- Taking convex hull is idempotent on any set family containing its hulls (and in general). -/
@[simp]
theorem hull_hull (𝒢 : Set (Set X)) (A : Set X) : hull 𝒢 (hull 𝒢 A) = hull 𝒢 A :=
  Set.Subset.antisymm
    (Set.sInter_subset_sInter fun _ hG ↦ ⟨hG.1, (hull_minimal hG.2 hG.1)⟩)
    (subset_hull 𝒢 (hull 𝒢 A))

/-- Transport along a bijection maps convex hulls to convex hulls. -/
theorem image_hull_equiv {Y : Type*} (e : X ≃ Y) (𝒢 : Set (Set X)) (A : Set X) :
    e '' hull 𝒢 A = hull ((fun G : Set X ↦ e '' G) '' 𝒢) (e '' A) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Set.mem_image, e.apply_eq_iff_eq, exists_eq_right, mem_hull_iff, forall_exists_index,
    and_imp]
  constructor
  · intro hx _ G hG rfl hAG
    exact ⟨x, hx G hG ((Set.image_subset_image_iff e.injective).mp hAG), rfl⟩
  · intro hx G hG hAG
    obtain ⟨x', hx', heq⟩ := hx (e '' G) G hG rfl (Set.image_mono hAG)
    exact e.injective heq ▸ hx'

variable {𝒢 : Set (Set X)}

/-- The convex hull of any subset belongs to `𝒢`. -/
theorem IsConvexGeometry.hull_mem (h𝒢 : IsConvexGeometry 𝒢) (A : Set X) : hull 𝒢 A ∈ 𝒢 :=
  h𝒢.sInter_mem fun _ h ↦ h.1

/-- A subset equals its convex hull iff it belongs to `𝒢`. -/
theorem IsConvexGeometry.hull_eq_self_iff_mem (h𝒢 : IsConvexGeometry 𝒢) {A : Set X} :
    hull 𝒢 A = A ↔ A ∈ 𝒢 :=
  ⟨fun h ↦ h ▸ h𝒢.hull_mem A, fun hA ↦ Set.Subset.antisymm (hull_minimal Set.Subset.rfl hA)
    (subset_hull 𝒢 A)⟩

/-- The convex hull of `∅` is `∅`. -/
@[simp]
theorem IsConvexGeometry.hull_empty (h𝒢 : IsConvexGeometry 𝒢) : hull 𝒢 (∅ : Set X) = ∅ :=
  h𝒢.hull_eq_self_iff_mem.mpr h𝒢.empty_mem

/-- The convex hull of `Set.univ` is `Set.univ`. -/
@[simp]
theorem IsConvexGeometry.hull_univ (h𝒢 : IsConvexGeometry 𝒢) : hull 𝒢 Set.univ = Set.univ :=
  h𝒢.hull_eq_self_iff_mem.mpr h𝒢.univ_mem

/-- The convex hull of a convex geometry viewed as a Mathlib `ClosureOperator (Set X)`. -/
noncomputable def IsConvexGeometry.closureOperator (_h𝒢 : IsConvexGeometry 𝒢) :
    ClosureOperator (Set X) :=
  ClosureOperator.mk' (hull 𝒢) (fun _ _ hAB ↦ hull_mono 𝒢 hAB) (subset_hull 𝒢)
    (fun A ↦ (hull_hull 𝒢 A).subset)

/-- Evaluating `h𝒢.closureOperator` recovers `hull 𝒢`. -/
@[simp]
theorem IsConvexGeometry.closureOperator_apply (h𝒢 : IsConvexGeometry 𝒢) (A : Set X) :
    h𝒢.closureOperator A = hull 𝒢 A :=
  rfl

private lemma exists_insert_inter_subset_aux [Finite X] (h𝒢 : IsConvexGeometry 𝒢) (T : Set X) :
    ∀ (k : ℕ) {G : Set X}, G ∈ 𝒢 → (Set.univ \ G).ncard = k → (T \ G).Nonempty →
      ∃ x ∈ T \ G, ∃ G' ∈ 𝒢, G ⊆ G' ∧ T ∩ G' = insert x (T ∩ G)
  | _, G, hG, hcard, hne => by
      have hGne : G ≠ Set.univ := by
        intro heq
        rw [heq] at hne
        obtain ⟨x, hx⟩ := hne
        exact hx.2 (Set.mem_univ x)
      obtain ⟨z, hzG, hzmem⟩ := h𝒢.exists_insert_mem hG hGne
      by_cases hzT : z ∈ T
      · refine ⟨z, ⟨hzT, hzG⟩, insert z G, hzmem, Set.subset_insert z G, ?_⟩
        ext w
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hwT, hw⟩ ↦ hw.elim Or.inl (fun h ↦ Or.inr ⟨hwT, h⟩),
          fun h ↦ h.elim (fun hw ↦ ⟨hw ▸ hzT, Or.inl hw⟩) fun hw ↦ ⟨hw.1, Or.inr hw.2⟩⟩
      · have hinter : T ∩ insert z G = T ∩ G := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_insert_iff]
          exact ⟨fun ⟨hwT, hw⟩ ↦ ⟨hwT, hw.resolve_left fun h ↦ hzT (h ▸ hwT)⟩,
            fun ⟨hwT, hwG⟩ ↦ ⟨hwT, Or.inr hwG⟩⟩
        have hdiff : T \ insert z G = T \ G := by
          ext w
          exact and_congr_right fun hwT ↦
            ⟨fun hw h ↦ hw (Or.inr h), fun hw h ↦ h.elim (fun heq ↦ hzT (heq ▸ hwT)) hw⟩
        have hsub : Set.univ \ insert z G ⊂ Set.univ \ G := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
          · intro y hy
            exact ⟨hy.1, fun hyG ↦ hy.2 (Set.mem_insert_of_mem z hyG)⟩
          · have hz_diff : z ∈ Set.univ \ G := ⟨Set.mem_univ z, hzG⟩
            rw [← heq] at hz_diff
            exact hz_diff.2 (Set.mem_insert z G)
        have hlt : (Set.univ \ insert z G).ncard < (Set.univ \ G).ncard :=
          Set.ncard_lt_ncard hsub (Set.toFinite _)
        rw [hcard] at hlt
        obtain ⟨x, hx, G', hG', hsubG', hTG'⟩ :=
          exists_insert_inter_subset_aux h𝒢 T (Set.univ \ insert z G).ncard hzmem rfl
            (hdiff ▸ hne)
        exact ⟨x, hdiff ▸ hx, G', hG', (Set.subset_insert z G).trans hsubG', hinter ▸ hTG'⟩
termination_by k => k

/-- **Chain-slicing property**: whenever `G ∈ 𝒢` fails to cover a subset `T`, there exist
`x ∈ T \ G` and a convex superset `G' ⊇ G` such that `T ∩ G' = insert x (T ∩ G)`. -/
theorem IsConvexGeometry.exists_insert_inter_subset (h𝒢 : IsConvexGeometry 𝒢) {G T : Set X}
    (hG : G ∈ 𝒢) (hne : (T \ G).Nonempty) :
    ∃ x ∈ T \ G, ∃ G' ∈ 𝒢, G ⊆ G' ∧ T ∩ G' = insert x (T ∩ G) := by
  have : Finite X := h𝒢.finite
  exact exists_insert_inter_subset_aux h𝒢 T (Set.univ \ G).ncard hG rfl hne

/-- **Anti-exchange property**: in a convex geometry, if `x ≠ y` both lie outside `hull 𝒢 A`
and `y ∈ hull 𝒢 (insert x A)`, then `x ∉ hull 𝒢 (insert y A)`. -/
theorem IsConvexGeometry.anti_exchange (h𝒢 : IsConvexGeometry 𝒢) {A : Set X} {x y : X}
    (hxy : x ≠ y) (hx : x ∉ hull 𝒢 A) (hy : y ∉ hull 𝒢 A) (hyx : y ∈ hull 𝒢 (insert x A)) :
    x ∉ hull 𝒢 (insert y A) := by
  intro hxy_mem
  have hne : (({x, y} : Set X) \ hull 𝒢 A).Nonempty := ⟨x, by simp [hx]⟩
  obtain ⟨z, hz, G', hG', hsub, hTG'⟩ :=
    h𝒢.exists_insert_inter_subset (h𝒢.hull_mem A) hne
  have hdisj : ({x, y} : Set X) ∩ hull 𝒢 A = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> assumption
  rw [hdisj] at hTG'
  have hz_eq : z = x ∨ z = y := by simpa using hz.1
  rcases hz_eq with rfl | rfl
  · have hzG' : z ∈ G' := (show z ∈ ({z, y} : Set X) ∩ G' from
      hTG'.symm ▸ Set.mem_insert z ∅).2
    have hsub_ins : insert z A ⊆ G' := Set.insert_subset hzG' ((subset_hull 𝒢 A).trans hsub)
    have hyG' : y ∈ G' := hull_minimal hsub_ins hG' hyx
    have hyz : y ∈ ({z, y} : Set X) ∩ G' := ⟨by simp, hyG'⟩
    rw [hTG'] at hyz
    exact hxy (by simpa using hyz : y = z).symm
  · have hzG' : z ∈ G' := (show z ∈ ({x, z} : Set X) ∩ G' from
      hTG'.symm ▸ Set.mem_insert z ∅).2
    have hsub_ins : insert z A ⊆ G' := Set.insert_subset hzG' ((subset_hull 𝒢 A).trans hsub)
    have hxG' : x ∈ G' := hull_minimal hsub_ins hG' hxy_mem
    have hxz : x ∈ ({x, z} : Set X) ∩ G' := ⟨by simp, hxG'⟩
    rw [hTG'] at hxz
    exact hxy (by simpa using hxz : x = z)

end Hull

/-! ### Induced Subgeometries -/

section Subgeometry

variable {Z : Type*}

/-- The **subgeometry** induced by a family `𝒢 : Set (Set Z)` on a subset `X ⊆ Z`. -/
def subgeometry (𝒢 : Set (Set Z)) (X : Set Z) : Set (Set X) :=
  {H | ∃ G ∈ 𝒢, H = Subtype.val ⁻¹' G}

/-- Definitional equality for `ConvexGeometry.subgeometry`. -/
theorem subgeometry_def (𝒢 : Set (Set Z)) (X : Set Z) :
    subgeometry 𝒢 X = {H | ∃ G ∈ 𝒢, H = Subtype.val ⁻¹' G} :=
  rfl

/-- Membership characterization for `ConvexGeometry.subgeometry`. -/
@[simp, grind =]
theorem mem_subgeometry_iff {𝒢 : Set (Set Z)} {X : Set Z} {H : Set X} :
    H ∈ subgeometry 𝒢 X ↔ ∃ G ∈ 𝒢, H = Subtype.val ⁻¹' G :=
  Iff.rfl

/-- The convex hull in a subgeometry restricts the ambient convex hull. -/
theorem hull_subgeometry {𝒢 : Set (Set Z)} {X : Set Z} (A : Set X) :
    hull (subgeometry 𝒢 X) A = Subtype.val ⁻¹' hull 𝒢 (Subtype.val '' A) := by
  ext x
  simp only [Set.mem_preimage, mem_hull_iff, mem_subgeometry_iff, forall_exists_index, and_imp]
  constructor
  · intro hx G hG hAG
    exact hx (Subtype.val ⁻¹' G) G hG rfl fun a ha ↦ hAG ⟨a, ha, rfl⟩
  · rintro hx _ G hG rfl hAG
    exact hx G hG (Set.image_subset_iff.mpr hAG)

/-- A subgeometry of a convex geometry on a nonempty subset is a convex geometry. -/
theorem IsConvexGeometry.subgeometry {𝒢 : Set (Set Z)} (h𝒢 : IsConvexGeometry 𝒢) {X : Set Z}
    (hX : X.Nonempty) : IsConvexGeometry (subgeometry 𝒢 X) := by
  have : Finite Z := h𝒢.finite
  have : Nonempty X := hX.to_subtype
  refine ⟨inferInstance, inferInstance, ⟨∅, h𝒢.empty_mem, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨F ∩ G, h𝒢.inter_mem hF hG, rfl⟩
  · rintro _ ⟨G, hG, rfl⟩ hne
    have hXne : (X \ G).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact hne (Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ h hx)
    obtain ⟨x, ⟨hxX, hxG⟩, G', hG', _, hTG'⟩ :=
      h𝒢.exists_insert_inter_subset hG hXne
    refine ⟨⟨x, hxX⟩, hxG, G', hG', ?_⟩
    ext ⟨y, hyX⟩
    simp only [Set.mem_insert_iff, Subtype.mk.injEq, Set.mem_preimage]
    constructor
    · rintro (rfl | hyG)
      · exact (show y ∈ X ∩ G' from hTG'.symm ▸ Set.mem_insert y (X ∩ G)).2
      · exact (show y ∈ X ∩ G' from hTG'.symm ▸
          Set.mem_insert_of_mem x ⟨hyX, hyG⟩).2
    · intro hyG'
      have hy_mem : y ∈ X ∩ G' := ⟨hyX, hyG'⟩
      rw [hTG'] at hy_mem
      rcases hy_mem with rfl | hyG
      · exact Or.inl rfl
      · exact Or.inr hyG.2

end Subgeometry

/-! ### Isomorphisms of Convex Geometries -/

section Isomorphism

variable {X Y Z : Type*}

/-- An **isomorphism** of set families `(X, 𝒢)` and `(Y, ℋ)` is a bijection `X ≃ Y` preserving
and reflecting membership. -/
@[ext]
structure Iso (𝒢 : Set (Set X)) (ℋ : Set (Set Y)) extends X ≃ Y where
  map_mem_iff' : ∀ {G : Set X}, toEquiv '' G ∈ ℋ ↔ G ∈ 𝒢

/-- Predicate stating that `(X, 𝒢)` and `(Y, ℋ)` are isomorphic. -/
def IsIso (𝒢 : Set (Set X)) (ℋ : Set (Set Y)) : Prop :=
  Nonempty (Iso 𝒢 ℋ)

/-- Definitional equality for `ConvexGeometry.IsIso`. -/
theorem isIso_def (𝒢 : Set (Set X)) (ℋ : Set (Set Y)) :
    IsIso 𝒢 ℋ = Nonempty (Iso 𝒢 ℋ) :=
  rfl

/-- Characterization of `ConvexGeometry.IsIso`. -/
@[simp, grind =]
theorem isIso_iff (𝒢 : Set (Set X)) (ℋ : Set (Set Y)) :
    IsIso 𝒢 ℋ ↔ Nonempty (Iso 𝒢 ℋ) :=
  Iff.rfl

/-- An isomorphism induces a bijection on elements (`DFunLike` / `EquivLike`). -/
instance {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} : CoeFun (Iso 𝒢 ℋ) (fun _ ↦ X → Y) where
  coe e := e.toEquiv

/-- An isomorphism maps `G` to a member of `ℋ` iff `G ∈ 𝒢`. -/
@[simp]
theorem Iso.map_mem_iff {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ) (G : Set X) :
    e '' G ∈ ℋ ↔ G ∈ 𝒢 :=
  e.map_mem_iff'

/-- An isomorphism maps preimages into `𝒢` iff the target set lies in `ℋ`. -/
@[simp]
theorem Iso.preimage_mem_iff {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ) (H : Set Y) :
    e ⁻¹' H ∈ 𝒢 ↔ H ∈ ℋ := by
  have himg : e '' (e ⁻¹' H) = H := e.toEquiv.image_preimage H
  rw [← e.map_mem_iff (e ⁻¹' H), himg]

/-- Identity isomorphism on `(X, 𝒢)`. -/
def Iso.refl (𝒢 : Set (Set X)) : Iso 𝒢 𝒢 where
  toEquiv := Equiv.refl X
  map_mem_iff' := by simp

/-- Inverse isomorphism. -/
def Iso.symm {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ) : Iso ℋ 𝒢 where
  toEquiv := e.toEquiv.symm
  map_mem_iff' {H} := by
    rw [Equiv.image_symm_eq_preimage, e.preimage_mem_iff]

/-- Composition of isomorphisms. -/
def Iso.trans {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} {𝒦 : Set (Set Z)}
    (e₁ : Iso 𝒢 ℋ) (e₂ : Iso ℋ 𝒦) : Iso 𝒢 𝒦 where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mem_iff' {G} := by
    rw [Equiv.coe_trans, Set.image_comp, e₂.map_mem_iff, e₁.map_mem_iff]

@[simp]
theorem Iso.refl_apply (𝒢 : Set (Set X)) (x : X) : Iso.refl 𝒢 x = x :=
  rfl

@[simp]
theorem Iso.trans_apply {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} {𝒦 : Set (Set Z)}
    (e₁ : Iso 𝒢 ℋ) (e₂ : Iso ℋ 𝒦) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  rfl

@[simp]
theorem Iso.apply_symm_apply {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ) (y : Y) :
    e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp]
theorem Iso.symm_apply_apply {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ) (x : X) :
    e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Reflexivity of `IsIso`. -/
theorem isIso_refl (𝒢 : Set (Set X)) : IsIso 𝒢 𝒢 :=
  ⟨Iso.refl 𝒢⟩

/-- Symmetry of `IsIso`. -/
theorem IsIso.symm {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (h : IsIso 𝒢 ℋ) : IsIso ℋ 𝒢 :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `IsIso`. -/
theorem IsIso.trans {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} {𝒦 : Set (Set Z)}
    (h₁ : IsIso 𝒢 ℋ) (h₂ : IsIso ℋ 𝒦) : IsIso 𝒢 𝒦 :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Isomorphisms commute with convex hull. -/
theorem Iso.image_hull {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ) (A : Set X) :
    e '' hull 𝒢 A = hull ℋ (e '' A) := by
  ext y
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  simp only [Set.mem_image, e.toEquiv.apply_eq_iff_eq, exists_eq_right, mem_hull_iff]
  constructor
  · intro hx H hH hAH
    have hx' : x ∈ e ⁻¹' H := hx (e ⁻¹' H) ((e.preimage_mem_iff H).mpr hH)
      fun a ha ↦ hAH ⟨a, ha, rfl⟩
    exact hx'
  · intro hx G hG hAG
    exact e.toEquiv.injective.mem_set_image.mp (hx (e '' G) ((e.map_mem_iff G).mpr hG)
      (Set.image_mono hAG))

/-- Bijections transport convex geometries. -/
theorem IsConvexGeometry.of_iso {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (h𝒢 : IsConvexGeometry 𝒢)
    (e : Iso 𝒢 ℋ) : IsConvexGeometry ℋ := by
  have : Finite X := h𝒢.finite
  refine ⟨Finite.of_equiv X e.toEquiv, h𝒢.nonempty.map e, ?_, ?_, ?_⟩
  · rw [← Set.image_empty (f := (e : X → Y)), e.map_mem_iff]
    exact h𝒢.empty_mem
  · intro F H hF hH
    have hpre : e ⁻¹' (F ∩ H) = (e ⁻¹' F) ∩ (e ⁻¹' H) := rfl
    rw [← e.preimage_mem_iff, hpre]
    exact h𝒢.inter_mem ((e.preimage_mem_iff F).mpr hF) ((e.preimage_mem_iff H).mpr hH)
  · intro H hH hne
    have hpre_ne : e ⁻¹' H ≠ Set.univ := fun heq ↦ hne <| by
      ext y
      have := Set.ext_iff.mp heq (e.symm y)
      simpa using this
    obtain ⟨x, hx, hins⟩ := h𝒢.exists_insert_mem ((e.preimage_mem_iff H).mpr hH) hpre_ne
    refine ⟨e x, ?_, ?_⟩
    · simpa using hx
    · rw [← e.map_mem_iff (insert x (e ⁻¹' H))] at hins
      simpa [Set.image_insert_eq, e.toEquiv.image_preimage] using hins

/-- Isomorphism invariance of `IsConvexGeometry`. -/
theorem IsIso.isConvexGeometry {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (h : IsIso 𝒢 ℋ)
    (h𝒢 : IsConvexGeometry 𝒢) : IsConvexGeometry ℋ :=
  h.elim fun e ↦ h𝒢.of_iso e

/-- Isomorphism invariance of `IsAtomistic`. -/
theorem IsIso.isAtomistic {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (h : IsIso 𝒢 ℋ)
    (h𝒢 : IsAtomistic 𝒢) : IsAtomistic ℋ := by
  obtain ⟨e⟩ := h
  intro y
  rw [← e.preimage_mem_iff]
  have hsing : e ⁻¹' ({y} : Set Y) = {e.symm y} := by
    ext x
    change e.toEquiv x = y ↔ x = e.toEquiv.symm y
    exact Equiv.eq_symm_apply e.toEquiv |>.symm
  rw [hsing]
  exact h𝒢 (e.symm y)

/-- Transporting `𝒢` along an equivalence `e : X ≃ Y` produces an isomorphic family. -/
def Iso.ofEquiv (𝒢 : Set (Set X)) (e : X ≃ Y) :
    Iso 𝒢 ((fun G : Set X ↦ e '' G) '' 𝒢) where
  toEquiv := e
  map_mem_iff' {G} :=
    ⟨fun ⟨_, hF, heq⟩ ↦ (Set.image_injective.mpr e.injective heq) ▸ hF,
      fun hG ↦ ⟨G, hG, rfl⟩⟩

/-- Transporting a convex geometry along `e : X ≃ Y` yields an isomorphic convex geometry. -/
theorem IsConvexGeometry.map_equiv {𝒢 : Set (Set X)} (h𝒢 : IsConvexGeometry 𝒢) (e : X ≃ Y) :
    IsConvexGeometry ((fun G : Set X ↦ e '' G) '' 𝒢) :=
  h𝒢.of_iso (Iso.ofEquiv 𝒢 e)

end Isomorphism

/-! ### Non-Vacuity, Atomistic Separation, and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- The chain convex geometry `{∅, {0}, Set.univ}` on `Fin 2`: a genuine non-atomistic convex
geometry. -/
def chainFin2 : Set (Set (Fin 2)) :=
  {∅, ({0} : Set (Fin 2)), Set.univ}

/-- Definitional equality for `ConvexGeometry.chainFin2`. -/
theorem chainFin2_def :
    chainFin2 = {∅, ({0} : Set (Fin 2)), Set.univ} :=
  rfl

/-- Membership characterization for `ConvexGeometry.chainFin2`. -/
@[simp, grind =]
theorem mem_chainFin2_iff (G : Set (Fin 2)) :
    G ∈ chainFin2 ↔ G = ∅ ∨ G = {0} ∨ G = Set.univ :=
  Iff.rfl

/-- `chainFin2` is a convex geometry on `Fin 2`. -/
theorem isConvexGeometry_chainFin2 : IsConvexGeometry chainFin2 := by
  refine ⟨inferInstance, inferInstance, Or.inl rfl, ?_, ?_⟩
  · rintro F G (rfl | rfl | rfl) (rfl | rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by simp))
  · rintro G (rfl | rfl | rfl) hne
    · refine ⟨0, by simp, Or.inr (Or.inl (by simp))⟩
    · refine ⟨1, by simp, Or.inr (Or.inr ?_)⟩
      ext i
      fin_cases i <;> simp
    · exact absurd rfl hne

/-- `chainFin2` is not atomistic because `{1} ∉ chainFin2`. -/
theorem not_isAtomistic_chainFin2 : ¬ IsAtomistic chainFin2 := by
  intro h
  rcases h 1 with h0 | h1 | h2
  · exact Set.singleton_ne_empty 1 h0
  · exact absurd (Set.ext_iff.mp h1 1 |>.mp rfl) (by decide)
  · exact absurd (Set.ext_iff.mp h2 0 |>.mpr (Set.mem_univ 0)) (by decide)

/-- The discrete family `Set.univ` on `Fin 2`: a genuine atomistic convex geometry. -/
def discreteFin2 : Set (Set (Fin 2)) :=
  Set.univ

/-- Definitional equality for `ConvexGeometry.discreteFin2`. -/
theorem discreteFin2_def : discreteFin2 = Set.univ :=
  rfl

/-- `discreteFin2` is an atomistic convex geometry on `Fin 2`. -/
theorem isConvexGeometry_discreteFin2 : IsConvexGeometry discreteFin2 :=
  ⟨inferInstance, inferInstance, Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ hne ↦ by
    obtain ⟨x, hx⟩ : ∃ x : Fin 2, x ∉ _ := by
      by_contra h
      push Not at h
      exact hne (Set.eq_univ_of_forall h)
    exact ⟨x, hx, Set.mem_univ _⟩⟩

/-- `discreteFin2` is atomistic. -/
theorem isAtomistic_discreteFin2 : IsAtomistic discreteFin2 :=
  fun _ ↦ Set.mem_univ _

/-- The indiscrete family `{∅, Set.univ}` on `Fin 2`, witnessing a non-convex-geometry that
satisfies `(G1)` and `(G2)` yet violates upgradability `(G3)`. -/
def nonConvexGeometryFin2 : Set (Set (Fin 2)) :=
  {∅, Set.univ}

/-- Definitional equality for `ConvexGeometry.nonConvexGeometryFin2`. -/
theorem nonConvexGeometryFin2_def :
    nonConvexGeometryFin2 = {∅, Set.univ} :=
  rfl

/-- Membership characterization for `ConvexGeometry.nonConvexGeometryFin2`. -/
@[simp, grind =]
theorem mem_nonConvexGeometryFin2_iff (G : Set (Fin 2)) :
    G ∈ nonConvexGeometryFin2 ↔ G = ∅ ∨ G = Set.univ :=
  Iff.rfl

/-- `nonConvexGeometryFin2` satisfies `(G1)` and `(G2)` yet fails `IsConvexGeometry`. -/
theorem not_isConvexGeometry_nonConvexGeometryFin2 :
    (∅ : Set (Fin 2)) ∈ nonConvexGeometryFin2 ∧
      (∀ ⦃F G : Set (Fin 2)⦄, F ∈ nonConvexGeometryFin2 → G ∈ nonConvexGeometryFin2 →
        F ∩ G ∈ nonConvexGeometryFin2) ∧
      ¬ IsConvexGeometry nonConvexGeometryFin2 := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rintro F G (rfl | rfl) (rfl | rfl) <;> simp [nonConvexGeometryFin2]
  · intro h
    obtain ⟨x, -, hins⟩ := h.exists_insert_mem (Or.inl rfl) (Set.empty_ne_univ)
    rcases hins with h0 | h1
    · simp at h0
    · have hx0 : (0 : Fin 2) ∈ insert x ∅ := h1 ▸ Set.mem_univ 0
      have hx1 : (1 : Fin 2) ∈ insert x ∅ := h1 ▸ Set.mem_univ 1
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx0 hx1
      exact absurd (hx0.trans hx1.symm) (by decide)

end Witnesses

end ConvexGeometry
