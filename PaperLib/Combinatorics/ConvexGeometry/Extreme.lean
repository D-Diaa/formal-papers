module

public import PaperLib.Combinatorics.ConvexGeometry.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Extreme Elements of Finite Convex Geometries

This module develops the extreme-element operator `ConvexGeometry.extreme 𝒢 A` (`{a ∈ A | a ∉
hull 𝒢 (A \ {a})}`) on finite convex geometries, following Edelman–Jamison (1985),
Monjardet–Raderanirina (2001), and Cantone–Doignon–Giarlotta–Watson (2021):

1. **Characterizations and nonemptiness**: every nonempty subset `A` has an extreme element
   (`ConvexGeometry.IsConvexGeometry.nonempty_extreme`), and for `a ∈ A` the conditions
   `a ∈ extreme 𝒢 A`, `hull 𝒢 (A \ {a}) ⊂ hull 𝒢 A`, and `∃ G ∈ 𝒢, A \ {a} ⊆ G ∧ a ∉ G` are
   equivalent (`ConvexGeometry.IsConvexGeometry.mem_extreme_tfae`).
2. **Edelman–Jamison structure lemmas**: for convex `G ∈ 𝒢`, extreme elements are precisely those
   whose removal leaves a convex set (`ConvexGeometry.IsConvexGeometry.mem_extreme_mem_iff`),
   `G = hull 𝒢 (extreme 𝒢 G)` (`ConvexGeometry.IsConvexGeometry.eq_hull_extreme_of_mem`), and
   deleting any subset of `extreme 𝒢 G` stays convex
   (`ConvexGeometry.IsConvexGeometry.sdiff_mem_of_subset_extreme`).
3. **Monjardet–Raderanirina identities**: `extreme 𝒢 (hull 𝒢 A) = extreme 𝒢 A` and
   `hull 𝒢 (extreme 𝒢 A) = hull 𝒢 A`.
4. **Contraction and absorption properties**: Chernoff contraction `A ⊆ B → A ∩ extreme 𝒢 B ⊆
   extreme 𝒢 A` (`ConvexGeometry.IsConvexGeometry.extreme_anti`), Aizerman property, and
   extreme-union absorption (`ConvexGeometry.IsConvexGeometry.nonempty_extreme_union_inter`),
   together with a `Fin 3` counterexample (`ConvexGeometry.veeWithRoofFin3`) showing that
   inclusion `extreme 𝒢 A ∩ B ⊆ extreme 𝒢 (A ∪ B) ∩ B` fails in general.
5. **Subgeometry and isomorphism compatibility**: `ConvexGeometry.extreme_subgeometry` and
   `ConvexGeometry.Iso.image_extreme`.

## Main declarations

- `ConvexGeometry.extreme`, `ConvexGeometry.extreme_def`, `ConvexGeometry.mem_extreme_iff`,
  `ConvexGeometry.IsConvexGeometry.nonempty_extreme`,
  `ConvexGeometry.IsConvexGeometry.mem_extreme_tfae`: definition, nonemptiness, and equivalences.
- `ConvexGeometry.IsConvexGeometry.mem_extreme_mem_iff`,
  `ConvexGeometry.IsConvexGeometry.eq_hull_extreme_of_mem`,
  `ConvexGeometry.IsConvexGeometry.sdiff_mem_of_subset_extreme`: Edelman–Jamison lemmas.
- `ConvexGeometry.IsConvexGeometry.extreme_hull`, `ConvexGeometry.IsConvexGeometry.hull_extreme`:
  Monjardet–Raderanirina identities.
- `ConvexGeometry.IsConvexGeometry.extreme_anti`,
  `ConvexGeometry.IsConvexGeometry.nonempty_extreme_union_inter`,
  `ConvexGeometry.IsConvexGeometry.extreme_aizerman`: contraction, absorption, and Aizerman.
- `ConvexGeometry.extreme_subgeometry`, `ConvexGeometry.Iso.image_extreme`: functoriality.
- `ConvexGeometry.veeWithRoofFin3`,
  `ConvexGeometry.not_extreme_inter_subset_extreme_union_veeWithRoofFin3`: sharpness witness on
  `Fin 3`.
-/

@[expose] public section

namespace ConvexGeometry

section Definition

variable {X : Type*}

/-- The set of **extreme elements** of `A : Set X` in `𝒢 : Set (Set X)`: elements `a ∈ A`
lying outside `hull 𝒢 (A \ {a})`. -/
noncomputable def extreme (𝒢 : Set (Set X)) (A : Set X) : Set X :=
  {a ∈ A | a ∉ hull 𝒢 (A \ {a})}

/-- Definitional equality for `ConvexGeometry.extreme`. -/
theorem extreme_def (𝒢 : Set (Set X)) (A : Set X) :
    extreme 𝒢 A = {a ∈ A | a ∉ hull 𝒢 (A \ {a})} :=
  rfl

/-- Membership characterization for `ConvexGeometry.extreme`. -/
@[simp, grind =]
theorem mem_extreme_iff {𝒢 : Set (Set X)} {A : Set X} {a : X} :
    a ∈ extreme 𝒢 A ↔ a ∈ A ∧ a ∉ hull 𝒢 (A \ {a}) :=
  Iff.rfl

/-- Every extreme element of `A` belongs to `A`. -/
theorem extreme_subset (𝒢 : Set (Set X)) (A : Set X) : extreme 𝒢 A ⊆ A :=
  fun _ h ↦ h.1

/-- The extreme set of the empty set is empty. -/
@[simp]
theorem extreme_empty (𝒢 : Set (Set X)) : extreme 𝒢 (∅ : Set X) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ h.1

/-- Extreme elements commute with induced subgeometries. -/
theorem extreme_subgeometry {Z : Type*} (𝒢 : Set (Set Z)) (X : Set Z) (A : Set X) :
    Subtype.val '' extreme (subgeometry 𝒢 X) A = extreme 𝒢 (Subtype.val '' A) := by
  ext z
  simp only [Set.mem_image, mem_extreme_iff, Subtype.exists, exists_and_right, exists_eq_right,
    hull_subgeometry, Set.mem_preimage]
  constructor
  · rintro ⟨hzX, hzA, hnot⟩
    refine ⟨⟨hzX, hzA⟩, fun hmem ↦ hnot ?_⟩
    rwa [show Subtype.val '' (A \ {⟨z, hzX⟩}) = (Subtype.val '' A) \ {z} from by
      ext w
      simp [Set.mem_image, Subtype.mk.injEq]]
  · rintro ⟨⟨hzX, hzA⟩, hnot⟩
    refine ⟨hzX, hzA, fun hmem ↦ hnot ?_⟩
    rwa [← show Subtype.val '' (A \ {⟨z, hzX⟩}) = (Subtype.val '' A) \ {z} from by
      ext w
      simp [Set.mem_image, Subtype.mk.injEq]]

/-- Isomorphisms commute with extreme operators. -/
theorem Iso.image_extreme {Y : Type*} {𝒢 : Set (Set X)} {ℋ : Set (Set Y)} (e : Iso 𝒢 ℋ)
    (A : Set X) : e '' extreme 𝒢 A = extreme ℋ (e '' A) := by
  ext y
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  simp only [Set.mem_image, e.toEquiv.apply_eq_iff_eq, exists_eq_right, mem_extreme_iff]
  have hsdiff : (e : X → Y) '' (A \ {x}) = (e : X → Y) '' A \ {e x} := by
    rw [Set.image_sdiff e.toEquiv.injective, Set.image_singleton]
  constructor
  · rintro ⟨hxA, hnot⟩
    refine ⟨hxA, fun hmem ↦ hnot ?_⟩
    change e.toEquiv x ∈ hull ℋ ((e : X → Y) '' A \ {e x}) at hmem
    rw [← hsdiff, ← e.image_hull] at hmem
    exact e.toEquiv.injective.mem_set_image.mp hmem
  · rintro ⟨hxA, hnot⟩
    refine ⟨hxA, fun hmem ↦ hnot ?_⟩
    have hx_img : e x ∈ (e : X → Y) '' hull 𝒢 (A \ {x}) := Set.mem_image_of_mem _ hmem
    rw [e.image_hull, hsdiff] at hx_img
    exact hx_img

end Definition

/-! ### Characterizations, Nonemptiness, Edelman–Jamison, and Monjardet–Raderanirina -/

section Characterizations

variable {X : Type*} {𝒢 : Set (Set X)}

/-- Three-way characterization of extreme elements `a ∈ A` in a convex geometry. -/
theorem IsConvexGeometry.mem_extreme_tfae (h𝒢 : IsConvexGeometry 𝒢) {A : Set X} {a : X}
    (ha : a ∈ A) :
    [ a ∈ extreme 𝒢 A,
      hull 𝒢 (A \ {a}) ⊂ hull 𝒢 A,
      ∃ G ∈ 𝒢, A \ {a} ⊆ G ∧ a ∉ G ].TFAE := by
  tfae_have 1 → 2 := by
    intro hmem
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨hull_mono 𝒢 Set.sdiff_subset, fun heq ↦ hmem.2 ?_⟩
    exact heq ▸ subset_hull 𝒢 A ha
  tfae_have 2 → 3 := by
    intro hss
    refine ⟨hull 𝒢 (A \ {a}), h𝒢.hull_mem _, subset_hull 𝒢 _, fun ha_mem ↦ ?_⟩
    exact hss.ne (Set.Subset.antisymm (hull_mono 𝒢 Set.sdiff_subset)
      (hull_minimal (Set.insert_subset ha_mem (subset_hull 𝒢 _) |>.trans'
        (by rw [Set.insert_sdiff_singleton]; exact Set.subset_insert a A))
        (h𝒢.hull_mem _)))
  tfae_have 3 → 1 := by
    rintro ⟨G, hG, hsub, hnot⟩
    exact ⟨ha, fun hmem ↦ hnot (hull_minimal hsub hG hmem)⟩
  tfae_finish

/-- Membership in `extreme 𝒢 A` via a separating convex set `G ∈ 𝒢`. -/
theorem IsConvexGeometry.mem_extreme_iff_exists_mem (h𝒢 : IsConvexGeometry 𝒢) {A : Set X}
    {a : X} : a ∈ extreme 𝒢 A ↔ a ∈ A ∧ ∃ G ∈ 𝒢, A \ {a} ⊆ G ∧ a ∉ G :=
  ⟨fun h ↦ ⟨h.1, ((h𝒢.mem_extreme_tfae h.1).out 1 3).mp h⟩,
    fun ⟨ha, h⟩ ↦ ((h𝒢.mem_extreme_tfae ha).out 3 1).mp h⟩

/-- Membership in `extreme 𝒢 A` via strict convex-hull containment. -/
theorem IsConvexGeometry.mem_extreme_iff_ssubset_hull (h𝒢 : IsConvexGeometry 𝒢) {A : Set X}
    {a : X} : a ∈ extreme 𝒢 A ↔ a ∈ A ∧ hull 𝒢 (A \ {a}) ⊂ hull 𝒢 A :=
  ⟨fun h ↦ ⟨h.1, ((h𝒢.mem_extreme_tfae h.1).out 1 2).mp h⟩,
    fun ⟨ha, h⟩ ↦ ((h𝒢.mem_extreme_tfae ha).out 2 1).mp h⟩

/-- The unique element of a singleton is always extreme. -/
@[simp]
theorem IsConvexGeometry.extreme_singleton (h𝒢 : IsConvexGeometry 𝒢) (x : X) :
    extreme 𝒢 ({x} : Set X) = {x} := by
  ext a
  rw [mem_extreme_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  rw [Set.sdiff_self, h𝒢.hull_empty]
  exact Set.notMem_empty a

/-- Every nonempty subset of a convex geometry possesses at least one extreme element. -/
theorem IsConvexGeometry.nonempty_extreme (h𝒢 : IsConvexGeometry 𝒢) {A : Set X}
    (hA : A.Nonempty) : (extreme 𝒢 A).Nonempty := by
  classical
  have : Finite X := h𝒢.finite
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  let candidates : Finset (Set X) :=
    (Finset.univ : Finset (Set X)).filter fun M ↦ M ∈ 𝒢 ∧ ¬ A ⊆ M
  have h0 : (∅ : Set X) ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h𝒢.empty_mem, fun h ↦
      hA.ne_empty (Set.subset_empty_iff.mp h)⟩
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image candidates (fun M ↦ M.ncard) ⟨∅, h0⟩
  rcases Finset.mem_filter.mp hM with ⟨_, hMG, hMnotA⟩
  have hMne : M ≠ Set.univ := fun heq ↦ hMnotA (heq ▸ Set.subset_univ A)
  obtain ⟨x, hxM, hxins⟩ := h𝒢.exists_insert_mem hMG hMne
  have hAins : A ⊆ insert x M := by
    by_contra hnot
    have hmem : insert x M ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxins, hnot⟩
    have hlt : M.ncard < (insert x M).ncard :=
      Set.ncard_lt_ncard (Set.ssubset_insert hxM) (Set.toFinite _)
    exact hlt.not_ge (hMmax _ hmem)
  have hxA : x ∈ A := by
    by_contra hxnot
    exact hMnotA fun a ha ↦ (hAins ha).resolve_left fun heq ↦ hxnot (heq ▸ ha)
  have hsub : A \ {x} ⊆ M := fun a ha ↦
    (hAins ha.1).resolve_left ha.2
  exact ⟨x, h𝒢.mem_extreme_iff_exists_mem.mpr ⟨hxA, M, hMG, hsub, hxM⟩⟩

/-- **Edelman–Jamison (i)**: for `G ∈ 𝒢` and `g ∈ G`, `g` is extreme in `G` iff `G \ {g} ∈ 𝒢`. -/
theorem IsConvexGeometry.mem_extreme_mem_iff (h𝒢 : IsConvexGeometry 𝒢) {G : Set X} (hG : G ∈ 𝒢)
    {g : X} (hg : g ∈ G) : g ∈ extreme 𝒢 G ↔ G \ {g} ∈ 𝒢 := by
  refine ⟨fun h ↦ ?_, fun hdiff ↦
    h𝒢.mem_extreme_iff_exists_mem.mpr ⟨hg, G \ {g}, hdiff, Set.Subset.rfl, fun hm ↦ hm.2 rfl⟩⟩
  have hsub : hull 𝒢 (G \ {g}) ⊆ G := hull_minimal Set.sdiff_subset hG
  have heq : hull 𝒢 (G \ {g}) = G \ {g} := Set.Subset.antisymm
    (fun y hy ↦ ⟨hsub hy, fun heq ↦ h.2 (heq ▸ hy)⟩) (subset_hull 𝒢 _)
  rw [← heq]
  exact h𝒢.hull_mem _

/-- **Edelman–Jamison (ii)**: every convex set is the convex hull of its extreme elements. -/
theorem IsConvexGeometry.eq_hull_extreme_of_mem (h𝒢 : IsConvexGeometry 𝒢) {G : Set X}
    (hG : G ∈ 𝒢) : G = hull 𝒢 (extreme 𝒢 G) := by
  classical
  have : Finite X := h𝒢.finite
  have : Fintype (Set X) := Fintype.ofFinite (Set X)
  refine Set.Subset.antisymm ?_ (hull_minimal (extreme_subset 𝒢 G) hG)
  set K := hull 𝒢 (extreme 𝒢 G)
  by_contra hnot
  let candidates : Finset (Set X) :=
    (Finset.univ : Finset (Set X)).filter fun M ↦ M ∈ 𝒢 ∧ K ⊆ M ∧ ¬ G ⊆ M
  have hKmem : K ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒢.hull_mem _, Set.Subset.rfl, hnot⟩
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image candidates (fun M ↦ M.ncard) ⟨K, hKmem⟩
  rcases Finset.mem_filter.mp hM with ⟨_, hMG, hKM, hGnotM⟩
  have hMne : M ≠ Set.univ := fun heq ↦ hGnotM (heq ▸ Set.subset_univ G)
  obtain ⟨z, hzM, hzins⟩ := h𝒢.exists_insert_mem hMG hMne
  have hGins : G ⊆ insert z M := by
    by_contra hnotG
    have hmem : insert z M ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzins, hKM.trans (Set.subset_insert z M), hnotG⟩
    have hlt : M.ncard < (insert z M).ncard :=
      Set.ncard_lt_ncard (Set.ssubset_insert hzM) (Set.toFinite _)
    exact hlt.not_ge (hMmax _ hmem)
  have hzG : z ∈ G := by
    by_contra hznot
    exact hGnotM fun g hg ↦ (hGins hg).resolve_left fun heq ↦ hznot (heq ▸ hg)
  have hdiff_eq : G \ {z} = G ∩ M := by
    ext g
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨hgG, hgz⟩ ↦ ⟨hgG, (hGins hgG).resolve_left hgz⟩,
      fun ⟨hgG, hgM⟩ ↦ ⟨hgG, fun heq ↦ hzM (heq ▸ hgM)⟩⟩
  have hdiff_mem : G \ {z} ∈ 𝒢 := hdiff_eq ▸ h𝒢.inter_mem hG hMG
  have hz_ext : z ∈ extreme 𝒢 G := (h𝒢.mem_extreme_mem_iff hG hzG).mpr hdiff_mem
  exact hzM (hKM (subset_hull 𝒢 _ hz_ext))

/-- **Chernoff contraction property (`α`)**: `A ⊆ B → A ∩ extreme 𝒢 B ⊆ extreme 𝒢 A`. -/
theorem IsConvexGeometry.extreme_anti (h𝒢 : IsConvexGeometry 𝒢) {A B : Set X} (hAB : A ⊆ B) :
    A ∩ extreme 𝒢 B ⊆ extreme 𝒢 A := by
  rintro a ⟨haA, haB⟩
  obtain ⟨G, hG, hsub, hanot⟩ := h𝒢.mem_extreme_iff_exists_mem.mp haB |>.2
  exact h𝒢.mem_extreme_iff_exists_mem.mpr ⟨haA, G, hG,
    (Set.sdiff_subset_sdiff_left hAB).trans hsub, hanot⟩

/-- **Monjardet–Raderanirina (i)**: `extreme 𝒢 (hull 𝒢 A) = extreme 𝒢 A`. -/
@[simp]
theorem IsConvexGeometry.extreme_hull (h𝒢 : IsConvexGeometry 𝒢) (A : Set X) :
    extreme 𝒢 (hull 𝒢 A) = extreme 𝒢 A := by
  have hsub_A : extreme 𝒢 (hull 𝒢 A) ⊆ A := by
    intro g hg
    by_contra hgnot
    have hdiff_mem : hull 𝒢 A \ {g} ∈ 𝒢 :=
      (h𝒢.mem_extreme_mem_iff (h𝒢.hull_mem A) hg.1).mp hg
    have hA_sub : A ⊆ hull 𝒢 A \ {g} := fun a ha ↦
      ⟨subset_hull 𝒢 A ha, fun heq ↦ hgnot (heq ▸ ha)⟩
    exact (hull_minimal hA_sub hdiff_mem hg.1).2 rfl
  have hleft : extreme 𝒢 (hull 𝒢 A) ⊆ extreme 𝒢 A := fun g hg ↦
    h𝒢.extreme_anti (subset_hull 𝒢 A) ⟨hsub_A hg, hg⟩
  have hhull : hull 𝒢 (extreme 𝒢 A) = hull 𝒢 A := by
    refine Set.Subset.antisymm (hull_mono 𝒢 (extreme_subset 𝒢 A)) ?_
    calc
      hull 𝒢 A = hull 𝒢 (extreme 𝒢 (hull 𝒢 A)) := h𝒢.eq_hull_extreme_of_mem (h𝒢.hull_mem A)
      _ ⊆ hull 𝒢 (extreme 𝒢 A) := hull_mono 𝒢 hleft
  refine Set.Subset.antisymm hleft fun a ha ↦ ?_
  by_contra hanot
  have hext_sub : extreme 𝒢 (hull 𝒢 A) ⊆ A \ {a} := fun g hg ↦
    ⟨hsub_A hg, fun heq ↦ hanot (heq ▸ hg)⟩
  have ha_in : a ∈ hull 𝒢 (extreme 𝒢 (hull 𝒢 A)) := by
    rw [← h𝒢.eq_hull_extreme_of_mem (h𝒢.hull_mem A)]
    exact subset_hull 𝒢 A ha.1
  exact ha.2 (hull_mono 𝒢 hext_sub ha_in)

/-- **Monjardet–Raderanirina (ii)**: `hull 𝒢 (extreme 𝒢 A) = hull 𝒢 A`. -/
@[simp]
theorem IsConvexGeometry.hull_extreme (h𝒢 : IsConvexGeometry 𝒢) (A : Set X) :
    hull 𝒢 (extreme 𝒢 A) = hull 𝒢 A := by
  rw [← h𝒢.extreme_hull A, ← h𝒢.eq_hull_extreme_of_mem (h𝒢.hull_mem A)]

private lemma sdiff_mem_of_subset_extreme_aux [Finite X] (h𝒢 : IsConvexGeometry 𝒢) :
    ∀ (k : ℕ) {G E : Set X}, G ∈ 𝒢 → E ⊆ extreme 𝒢 G → E.ncard = k → G \ E ∈ 𝒢
  | 0, G, E, hG, _, hzero => by
      rw [Set.ncard_eq_zero (Set.toFinite E)] at hzero
      simpa [hzero] using hG
  | k + 1, G, E, hG, hEG, hcard => by
      have hne : E.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite E)]
        omega
      obtain ⟨e, heE⟩ := hne
      have he_ext : e ∈ extreme 𝒢 G := hEG heE
      have hG' : G \ {e} ∈ 𝒢 := (h𝒢.mem_extreme_mem_iff hG he_ext.1).mp he_ext
      have hsub' : E \ {e} ⊆ extreme 𝒢 (G \ {e}) := by
        intro x ⟨hxE, hxe⟩
        exact h𝒢.extreme_anti Set.sdiff_subset ⟨⟨(hEG hxE).1, hxe⟩, hEG hxE⟩
      have hlt : (E \ {e}).ncard = k := by
        have hinc : (E \ {e}).ncard + 1 = E.ncard := Set.ncard_sdiff_singleton_add_one heE
          (Set.toFinite _)
        omega
      have hrec := sdiff_mem_of_subset_extreme_aux h𝒢 k hG' hsub' hlt
      have hdiff_eq : (G \ {e}) \ (E \ {e}) = G \ E := by
        ext x
        by_cases hxe : x = e <;> simp [hxe, heE]
      rwa [hdiff_eq] at hrec

/-- **Edelman–Jamison (iii)**: removing any subset of `extreme 𝒢 G` from `G ∈ 𝒢` yields a
convex set. -/
theorem IsConvexGeometry.sdiff_mem_of_subset_extreme (h𝒢 : IsConvexGeometry 𝒢) {G E : Set X}
    (hG : G ∈ 𝒢) (hEG : E ⊆ extreme 𝒢 G) : G \ E ∈ 𝒢 := by
  have : Finite X := h𝒢.finite
  exact sdiff_mem_of_subset_extreme_aux h𝒢 E.ncard hG hEG rfl

/-- **Aizerman property** for convex geometries: `extreme 𝒢 B ⊆ A ⊆ B → extreme 𝒢 A ⊆ extreme 𝒢 B`.
-/
theorem IsConvexGeometry.extreme_aizerman (h𝒢 : IsConvexGeometry 𝒢) {A B : Set X}
    (hsub1 : extreme 𝒢 B ⊆ A) (hsub2 : A ⊆ B) : extreme 𝒢 A ⊆ extreme 𝒢 B := by
  have hhull : hull 𝒢 A = hull 𝒢 B := Set.Subset.antisymm (hull_mono 𝒢 hsub2)
    (by rw [← h𝒢.hull_extreme B]; exact hull_mono 𝒢 hsub1)
  rw [← h𝒢.extreme_hull A, hhull, h𝒢.extreme_hull B]

/-- **Extreme-union absorption (`ρ`)**: if `B` meets `extreme 𝒢 A`, then `B` meets
`extreme 𝒢 (A ∪ B)`. -/
theorem IsConvexGeometry.nonempty_extreme_union_inter (h𝒢 : IsConvexGeometry 𝒢) {A B : Set X}
    (hne : (extreme 𝒢 A ∩ B).Nonempty) : (extreme 𝒢 (A ∪ B) ∩ B).Nonempty := by
  obtain ⟨p, hpext, hpB⟩ := hne
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have hex_sub : extreme 𝒢 (A ∪ B) ⊆ A := fun x hx ↦
    (hx.1).resolve_right fun hxB ↦ (Set.eq_empty_iff_forall_notMem.mp hnot x) ⟨hx, hxB⟩
  have hB_sub : B ⊆ hull 𝒢 A := fun b hb ↦ by
    have hb_hull : b ∈ hull 𝒢 (A ∪ B) := subset_hull 𝒢 _ (Or.inr hb)
    rw [← h𝒢.hull_extreme (A ∪ B)] at hb_hull
    exact hull_mono 𝒢 hex_sub hb_hull
  have hp_hull : p ∈ extreme 𝒢 (hull 𝒢 A) := by simpa [h𝒢.extreme_hull A] using hpext
  have hdiff_mem : hull 𝒢 A \ {p} ∈ 𝒢 :=
    (h𝒢.mem_extreme_mem_iff (h𝒢.hull_mem A) hp_hull.1).mp hp_hull
  have hAB_diff : (A ∪ B) \ {p} ⊆ hull 𝒢 A \ {p} := by
    rintro x ⟨hxA | hxB, hxp⟩
    · exact ⟨subset_hull 𝒢 A hxA, hxp⟩
    · exact ⟨hB_sub hxB, hxp⟩
  have hp_ext_union : p ∈ extreme 𝒢 (A ∪ B) :=
    h𝒢.mem_extreme_iff_exists_mem.mpr ⟨Or.inl hpext.1, hull 𝒢 A \ {p}, hdiff_mem, hAB_diff,
      fun h ↦ h.2 rfl⟩
  exact Set.eq_empty_iff_forall_notMem.mp hnot p ⟨hp_ext_union, hpB⟩

end Characterizations

/-! ### Sharpness Witness on `Fin 3` -/

section Witnesses

/-- The 3-element convex geometry `𝒢₅ = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, Set.univ}` on `Fin 3`,
separating weak extreme-union absorption from literal inclusion. -/
def veeWithRoofFin3 : Set (Set (Fin 3)) :=
  {∅, ({0} : Set (Fin 3)), {1}, {2}, {0, 1}, {0, 2}, Set.univ}

/-- Definitional equality for `ConvexGeometry.veeWithRoofFin3`. -/
theorem veeWithRoofFin3_def :
    veeWithRoofFin3 = {∅, ({0} : Set (Fin 3)), {1}, {2}, {0, 1}, {0, 2}, Set.univ} :=
  rfl

/-- Membership characterization for `ConvexGeometry.veeWithRoofFin3`. -/
@[simp, grind =]
theorem mem_veeWithRoofFin3_iff (G : Set (Fin 3)) :
    G ∈ veeWithRoofFin3 ↔
      G = ∅ ∨ G = {0} ∨ G = {1} ∨ G = {2} ∨ G = {0, 1} ∨ G = {0, 2} ∨ G = Set.univ :=
  Iff.rfl

private lemma veeWithRoofFin3_mem_iff_imp (G : Set (Fin 3)) :
    G ∈ veeWithRoofFin3 ↔ ((1 : Fin 3) ∈ G → (2 : Fin 3) ∈ G → (0 : Fin 3) ∈ G) := by
  rw [mem_veeWithRoofFin3_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) h1 h2
    · exact absurd h1 (by simp)
    · rw [Set.mem_singleton_iff] at h1
      exact absurd h1 (by decide)
    · rw [Set.mem_singleton_iff] at h2
      exact absurd h2 (by decide)
    · rw [Set.mem_singleton_iff] at h1
      exact absurd h1 (by decide)
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      exact absurd h2 (by decide)
    · exact Or.inl rfl
    · exact Set.mem_univ _
  · intro himp
    by_cases h0 : (0 : Fin 3) ∈ G <;> by_cases h1 : (1 : Fin 3) ∈ G <;>
      by_cases h2 : (2 : Fin 3) ∈ G
    · right; right; right; right; right; right
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · exact False.elim (h0 (himp h1 h2))
    · right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · left
      ext i; fin_cases i <;> simp [h0, h1, h2]

/-- `veeWithRoofFin3` is a convex geometry on `Fin 3`. -/
theorem isConvexGeometry_veeWithRoofFin3 : IsConvexGeometry veeWithRoofFin3 := by
  refine ⟨inferInstance, inferInstance, Or.inl rfl, ?_, ?_⟩
  · intro F G hF hG
    rw [veeWithRoofFin3_mem_iff_imp] at hF hG ⊢
    exact fun h1 h2 ↦ ⟨hF h1.1 h2.1, hG h1.2 h2.2⟩
  · intro G hG hne
    rw [mem_veeWithRoofFin3_iff] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨0, by simp, Or.inr (Or.inl (by simp))⟩
    · refine ⟨1, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by ext i; fin_cases i <;> simp)))))⟩
    · refine ⟨0, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by ext i; fin_cases i <;> simp)))))⟩
    · refine ⟨0, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by ext i; fin_cases i <;> simp))))))⟩
    · refine ⟨2, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (by ext i; fin_cases i <;> simp))))))⟩
    · refine ⟨1, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (by ext i; fin_cases i <;> simp))))))⟩
    · exact absurd rfl hne

/-- In `veeWithRoofFin3`, `A = {0, 2}` and `B = Set.univ` satisfy
`(extreme veeWithRoofFin3 A ∩ B).Nonempty`, yet `0 ∈ extreme veeWithRoofFin3 A ∩ B` while
`0 ∉ extreme veeWithRoofFin3 (A ∪ B) ∩ B`. -/
theorem not_extreme_inter_subset_extreme_union_veeWithRoofFin3 :
    let A : Set (Fin 3) := {0, 2}
    let B : Set (Fin 3) := Set.univ
    (extreme veeWithRoofFin3 A ∩ B).Nonempty ∧
      ¬ (extreme veeWithRoofFin3 A ∩ B ⊆ extreme veeWithRoofFin3 (A ∪ B) ∩ B) := by
  intro A B
  have h0_ext : (0 : Fin 3) ∈ extreme veeWithRoofFin3 A :=
    isConvexGeometry_veeWithRoofFin3.mem_extreme_iff_exists_mem.mpr
      ⟨by simp [A], {2}, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        by intro x hx; simp [A] at hx; simp [hx], by decide⟩
  have h0_not_ext : (0 : Fin 3) ∉ extreme veeWithRoofFin3 (A ∪ B) := by
    intro hmem
    obtain ⟨G, hG, hsub, hnot⟩ :=
      (isConvexGeometry_veeWithRoofFin3.mem_extreme_iff_exists_mem.mp hmem).2
    have h1G : (1 : Fin 3) ∈ G := hsub ⟨by simp [B], by decide⟩
    have h2G : (2 : Fin 3) ∈ G := hsub ⟨by simp [B], by decide⟩
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [Set.mem_univ]
  exact ⟨⟨0, h0_ext, Set.mem_univ 0⟩, fun hsub ↦
    h0_not_ext (hsub ⟨h0_ext, Set.mem_univ 0⟩).1⟩

end Witnesses

end ConvexGeometry
