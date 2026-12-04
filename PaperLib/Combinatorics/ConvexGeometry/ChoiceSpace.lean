module

public import PaperLib.Combinatorics.ConvexGeometry.Extreme

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Path-Independent Choice Spaces and Koshevoy Duality

This module formalizes Plott's path-independent choice spaces, the Aizerman–Malishevski (1981)
equivalence with Chernoff contraction (`α`) and the Aizerman property, and Koshevoy's (1999)
bijection between convex geometries and path-independent choice spaces on a finite nonempty ground
set `X`:

1. **Choice correspondences (`ChoiceSpace.IsChoiceCorrespondence`)**, **path independence
   (`ChoiceSpace.IsPathIndependent`)**, **Chernoff (`α`) (`ChoiceSpace.SatisfiesChernoff`)**, and
   the **Aizerman property (`ChoiceSpace.SatisfiesAizerman`)**.
2. **Aizerman–Malishevski theorem (`ChoiceSpace.isPathIndependent_iff_chernoff_and_aizerman`)**:
   a choice correspondence is path independent if and only if it satisfies both Chernoff contraction
   and the Aizerman property.
3. **Koshevoy's theorem**:
   - Every convex geometry induces a path-independent choice correspondence via `extreme 𝒢`
     (`ConvexGeometry.IsConvexGeometry.isPathIndependent_extreme`).
   - Conversely, every path-independent choice correspondence `c` determines a unique convex
     geometry `ChoiceSpace.koshevoyGeometry c` (`{G | ∀ A, c A = c G → A ⊆ G}`) whose extreme
     operator equals `c` (`ChoiceSpace.extreme_koshevoyGeometry`,
     `ChoiceSpace.koshevoyGeometry_unique`), and `koshevoyGeometry (extreme 𝒢) = 𝒢`
     (`ConvexGeometry.koshevoyGeometry_extreme`).
4. **Sharpness and non-vacuity witnesses on `Fin 3`**: reconstructing
   `ConvexGeometry.veeWithRoofFin3` via `koshevoyGeometry`, and exhibiting a concrete cyclic
   tournament choice correspondence on `Fin 3` that fails path independence.

## Main declarations

- `ChoiceSpace.IsChoiceCorrespondence`, `ChoiceSpace.IsPathIndependent`,
  `ChoiceSpace.SatisfiesChernoff`, `ChoiceSpace.SatisfiesAizerman`: choice-space predicates and API.
- `ChoiceSpace.isPathIndependent_iff_chernoff_and_aizerman`: Aizerman–Malishevski equivalence.
- `ChoiceSpace.koshevoyGeometry`, `ChoiceSpace.isConvexGeometry_koshevoyGeometry`,
  `ChoiceSpace.extreme_koshevoyGeometry`, `ChoiceSpace.koshevoyGeometry_unique`: Koshevoy duality.
- `ConvexGeometry.IsConvexGeometry.isChoiceCorrespondence_extreme`,
  `ConvexGeometry.IsConvexGeometry.isPathIndependent_extreme`,
  `ConvexGeometry.koshevoyGeometry_extreme`: convex-geometry bridge.
- `ChoiceSpace.condorcetCycleFin3`, `ChoiceSpace.isChoiceCorrespondence_condorcetCycleFin3`,
  `ChoiceSpace.not_isPathIndependent_condorcetCycleFin3`: separation witness on `Fin 3`.
-/

@[expose] public section

namespace ChoiceSpace

section Definitions

variable {X : Type*}

/-- A map `c : Set X → Set X` is a **choice correspondence** on `X` if `c A ⊆ A` for all `A`
and `c A` is nonempty whenever `A` is nonempty. -/
def IsChoiceCorrespondence (c : Set X → Set X) : Prop :=
  (∀ A : Set X, c A ⊆ A) ∧ ∀ A : Set X, A.Nonempty → (c A).Nonempty

/-- Definitional equality for `ChoiceSpace.IsChoiceCorrespondence`. -/
theorem isChoiceCorrespondence_def (c : Set X → Set X) :
    IsChoiceCorrespondence c =
      ((∀ A : Set X, c A ⊆ A) ∧ ∀ A : Set X, A.Nonempty → (c A).Nonempty) :=
  rfl

/-- Logical characterization of `ChoiceSpace.IsChoiceCorrespondence`. -/
@[simp, grind =]
theorem isChoiceCorrespondence_iff (c : Set X → Set X) :
    IsChoiceCorrespondence c ↔
      (∀ A : Set X, c A ⊆ A) ∧ ∀ A : Set X, A.Nonempty → (c A).Nonempty :=
  Iff.rfl

/-- Every chosen subset lies inside the menu `A`. -/
theorem IsChoiceCorrespondence.subset {c : Set X → Set X} (hc : IsChoiceCorrespondence c)
    (A : Set X) : c A ⊆ A :=
  hc.1 A

/-- Every nonempty menu has a nonempty chosen subset. -/
theorem IsChoiceCorrespondence.nonempty {c : Set X → Set X} (hc : IsChoiceCorrespondence c)
    {A : Set X} (hA : A.Nonempty) : (c A).Nonempty :=
  hc.2 A hA

/-- Every choice correspondence maps the empty set to the empty set. -/
theorem IsChoiceCorrespondence.empty_eq {c : Set X → Set X} (hc : IsChoiceCorrespondence c) :
    c (∅ : Set X) = ∅ :=
  Set.subset_empty_iff.mp (hc.subset ∅)

/-- A choice correspondence `c` satisfies **path independence** (Plott) if
`c (A ∪ B) = c (c A ∪ c B)` for all `A, B : Set X`. -/
def IsPathIndependent (c : Set X → Set X) : Prop :=
  ∀ A B : Set X, c (A ∪ B) = c (c A ∪ c B)

/-- Definitional equality for `ChoiceSpace.IsPathIndependent`. -/
theorem isPathIndependent_def (c : Set X → Set X) :
    IsPathIndependent c = ∀ A B : Set X, c (A ∪ B) = c (c A ∪ c B) :=
  rfl

/-- Logical characterization of `ChoiceSpace.IsPathIndependent`. -/
@[simp, grind =]
theorem isPathIndependent_iff (c : Set X → Set X) :
    IsPathIndependent c ↔ ∀ A B : Set X, c (A ∪ B) = c (c A ∪ c B) :=
  Iff.rfl

/-- Chernoff's contraction property (`α`): `A ⊆ B → A ∩ c B ⊆ c A`. -/
def SatisfiesChernoff (c : Set X → Set X) : Prop :=
  ∀ ⦃A B : Set X⦄, A ⊆ B → A ∩ c B ⊆ c A

/-- Definitional equality for `ChoiceSpace.SatisfiesChernoff`. -/
theorem satisfiesChernoff_def (c : Set X → Set X) :
    SatisfiesChernoff c = ∀ ⦃A B : Set X⦄, A ⊆ B → A ∩ c B ⊆ c A :=
  rfl

/-- Logical characterization of `ChoiceSpace.SatisfiesChernoff`. -/
@[simp, grind =]
theorem satisfiesChernoff_iff (c : Set X → Set X) :
    SatisfiesChernoff c ↔ ∀ ⦃A B : Set X⦄, A ⊆ B → A ∩ c B ⊆ c A :=
  Iff.rfl

/-- Aizerman's property: `c B ⊆ A → A ⊆ B → c A ⊆ c B`. -/
def SatisfiesAizerman (c : Set X → Set X) : Prop :=
  ∀ ⦃A B : Set X⦄, c B ⊆ A → A ⊆ B → c A ⊆ c B

/-- Definitional equality for `ChoiceSpace.SatisfiesAizerman`. -/
theorem satisfiesAizerman_def (c : Set X → Set X) :
    SatisfiesAizerman c = ∀ ⦃A B : Set X⦄, c B ⊆ A → A ⊆ B → c A ⊆ c B :=
  rfl

/-- Logical characterization of `ChoiceSpace.SatisfiesAizerman`. -/
@[simp, grind =]
theorem satisfiesAizerman_iff (c : Set X → Set X) :
    SatisfiesAizerman c ↔ ∀ ⦃A B : Set X⦄, c B ⊆ A → A ⊆ B → c A ⊆ c B :=
  Iff.rfl

/-- A path-independent choice correspondence is idempotent: `c (c A) = c A`. -/
theorem IsPathIndependent.idem {c : Set X → Set X} (hpi : IsPathIndependent c) (A : Set X) :
    c (c A) = c A := by
  have h := hpi A A
  rw [Set.union_self, Set.union_self] at h
  exact h.symm

/-- **Aizerman–Malishevski Theorem (1981)**: a choice correspondence is path independent if and
only if it satisfies both Chernoff contraction and the Aizerman property. -/
theorem isPathIndependent_iff_chernoff_and_aizerman {c : Set X → Set X}
    (hc : IsChoiceCorrespondence c) :
    IsPathIndependent c ↔ SatisfiesChernoff c ∧ SatisfiesAizerman c := by
  constructor
  · intro hpi
    refine ⟨?_, ?_⟩
    · intro A B hAB
      have hB_eq : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
      rw [hB_eq, hpi A (B \ A)]
      rintro x ⟨hxA, hx⟩
      have hx_mem : x ∈ c A ∪ c (B \ A) := hc.subset _ hx
      exact hx_mem.resolve_right fun hx_diff ↦ (hc.subset _ hx_diff).2 hxA
    · intro A B hBA hAB
      have heq : A = A ∪ c B := (Set.union_eq_left.mpr hBA).symm
      exact (calc
        c A = c (A ∪ c B) := congrArg c heq
        _ = c (c A ∪ c (c B)) := hpi A (c B)
        _ = c (c A ∪ c B) := by rw [hpi.idem B]
        _ = c (A ∪ B) := (hpi A B).symm
        _ = c B := by rw [Set.union_eq_right.mpr hAB]).subset
  · rintro ⟨hch, haiz⟩ A B
    have hsub1 : c (A ∪ B) ⊆ c A ∪ c B := by
      intro x hx
      rcases hc.subset (A ∪ B) hx with hxA | hxB
      · exact Or.inl (hch Set.subset_union_left ⟨hxA, hx⟩)
      · exact Or.inr (hch Set.subset_union_right ⟨hxB, hx⟩)
    have hsub2 : c A ∪ c B ⊆ A ∪ B :=
      Set.union_subset ((hc.subset A).trans Set.subset_union_left)
        ((hc.subset B).trans Set.subset_union_right)
    exact Set.Subset.antisymm (fun x hx ↦ hch hsub2 ⟨hsub1 hx, hx⟩) (haiz hsub1 hsub2)

end Definitions

/-! ### Koshevoy's Bijection -/

section Koshevoy

variable {X : Type*}

/-- The **Koshevoy convex geometry** associated to a choice correspondence `c : Set X → Set X`:
subsets `G` such that any `A` sharing `c A = c G` satisfies `A ⊆ G`. -/
def koshevoyGeometry (c : Set X → Set X) : Set (Set X) :=
  {G | ∀ A : Set X, c A = c G → A ⊆ G}

/-- Definitional equality for `ChoiceSpace.koshevoyGeometry`. -/
theorem koshevoyGeometry_def (c : Set X → Set X) :
    koshevoyGeometry c = {G | ∀ A : Set X, c A = c G → A ⊆ G} :=
  rfl

/-- Membership characterization for `ChoiceSpace.koshevoyGeometry`. -/
@[simp, grind =]
theorem mem_koshevoyGeometry_iff {c : Set X → Set X} {G : Set X} :
    G ∈ koshevoyGeometry c ↔ ∀ A : Set X, c A = c G → A ⊆ G :=
  Iff.rfl

private lemma koshevoy_closure_step {c : Set X → Set X} (hpi : IsPathIndependent c)
    {B : Set X} (s : Finset X) (hs : ∀ z ∈ s, c (insert z B) = c B) :
    c (B ∪ (s : Set X)) = c B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert z s _ ih =>
      have hz : c (insert z B) = c B := hs z (Finset.mem_insert_self z s)
      have hs' : c (B ∪ (s : Set X)) = c B :=
        ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)
      have hset : B ∪ (↑(insert z s) : Set X) = insert z B ∪ (B ∪ (s : Set X)) := by
        ext w
        simp [Set.mem_insert_iff, or_left_comm, or_comm]
      rw [hset, hpi (insert z B) (B ∪ (s : Set X)), hz, hs', Set.union_self, hpi.idem B]

private lemma koshevoy_closure_mem {c : Set X → Set X} [Finite X]
    (hc : IsChoiceCorrespondence c) (hpi : IsPathIndependent c) (B : Set X) :
    {z | c (insert z B) = c B} ∈ koshevoyGeometry c := by
  classical
  let K : Set X := {z | c (insert z B) = c B}
  have hch_aiz := (isPathIndependent_iff_chernoff_and_aizerman hc).mp hpi
  have hKB : B ⊆ K := fun b hb ↦ by
    change c (insert b B) = c B
    rw [Set.insert_eq_of_mem hb]
  have hcK : c K = c B := by
    let kFin : Finset X := (Set.toFinite K).toFinset
    have hk_eq : (kFin : Set X) = K := (Set.toFinite K).coe_toFinset
    have hstep : c (B ∪ K) = c B := by
      rw [← hk_eq]
      exact koshevoy_closure_step hpi kFin fun z hz ↦ (Set.toFinite K).mem_toFinset.mp hz
    rwa [Set.union_eq_right.mpr hKB] at hstep
  intro A hAK a ha
  have hAB : c A = c B := hAK.trans hcK
  have hc_union : c (A ∪ B) = c B := by
    rw [hpi A B, hAB, Set.union_self, hpi.idem B]
  have hsub1 : insert a B ⊆ A ∪ B := Set.insert_subset (Or.inl ha) Set.subset_union_right
  have hsub2 : c B ⊆ c (insert a B) := by
    have := hch_aiz.1 hsub1
    rw [hc_union] at this
    exact fun x hx ↦ this ⟨Set.mem_insert_of_mem a (hc.subset B hx), hx⟩
  have hsub3 : c (insert a B) ⊆ c B := by
    rw [← hc_union]
    exact hch_aiz.2 (hc_union.symm ▸ (hc.subset B).trans (Set.subset_insert a B)) hsub1
  exact Set.Subset.antisymm hsub3 hsub2

private lemma hull_koshevoyGeometry_eq {c : Set X → Set X} [Finite X]
    (hc : IsChoiceCorrespondence c) (hpi : IsPathIndependent c) (B : Set X) :
    ConvexGeometry.hull (koshevoyGeometry c) B = {z | c (insert z B) = c B} := by
  let K : Set X := {z | c (insert z B) = c B}
  have hKB : B ⊆ K := fun b hb ↦ by
    change c (insert b B) = c B
    rw [Set.insert_eq_of_mem hb]
  have hK_mem : K ∈ koshevoyGeometry c := koshevoy_closure_mem hc hpi B
  refine Set.Subset.antisymm (ConvexGeometry.hull_minimal hKB hK_mem) ?_
  rw [ConvexGeometry.hull_def, Set.subset_sInter_iff]
  rintro G ⟨hG, hBG⟩ z hz
  have hGins : c (insert z G) = c G := by
    have hset : insert z G = G ∪ insert z B := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_union]
      exact ⟨fun hw ↦ hw.elim (fun h ↦ Or.inr (Or.inl h)) Or.inl,
        fun hw ↦ hw.elim Or.inr (fun h ↦ h.elim Or.inl fun hB ↦ Or.inr (hBG hB))⟩
    have hz' : c (insert z B) = c B := hz
    rw [hset, hpi G (insert z B), hz', ← hpi G B, Set.union_eq_left.mpr hBG]
  exact hG (insert z G) hGins (Set.mem_insert z G)

/-- **Koshevoy's Converse Theorem (1999)**: if `(X, c)` is a finite nonempty path-independent
choice space, then `koshevoyGeometry c` is a convex geometry on `X` whose extreme operator equals
`c`. -/
theorem isConvexGeometry_koshevoyGeometry [Finite X] [Nonempty X] {c : Set X → Set X}
    (hc : IsChoiceCorrespondence c) (hpi : IsPathIndependent c) :
    ConvexGeometry.IsConvexGeometry (koshevoyGeometry c) := by
  classical
  have hch_aiz := (isPathIndependent_iff_chernoff_and_aizerman hc).mp hpi
  refine ⟨‹Finite X›, ‹Nonempty X›, ?_, ?_, ?_⟩
  · intro A hA
    rw [hc.empty_eq] at hA
    by_contra hnot
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr fun heq ↦ hnot (heq ▸ Set.Subset.rfl)
    have hne : (c A).Nonempty := hc.nonempty ⟨a, ha⟩
    rw [hA] at hne
    exact hne.ne_empty rfl
  · intro F G hF hG A hA
    have hF_eq : c (F ∪ A) = c F := by
      rw [hpi F A, hA, ← hpi F (F ∩ G), Set.union_eq_left.mpr Set.inter_subset_left]
    have hG_eq : c (G ∪ A) = c G := by
      rw [hpi G A, hA, ← hpi G (F ∩ G), Set.union_eq_left.mpr Set.inter_subset_right]
    exact Set.subset_inter (fun a ha ↦ hF (F ∪ A) hF_eq (Or.inr ha))
      (fun a ha ↦ hG (G ∪ A) hG_eq (Or.inr ha))
  · intro G hG hGne
    have hmem_of_not : ∀ y ∉ G, y ∈ c (insert y G) := by
      intro y hy
      by_contra hynot
      have hsub : c (insert y G) ⊆ G := fun z hz ↦
        (hc.subset _ hz).resolve_left fun heq ↦ hynot (heq ▸ hz)
      have heq1 : c (insert y G) ⊆ c G := hch_aiz.1 (Set.subset_insert y G) |>.trans'
        (fun z hz ↦ ⟨hsub hz, hz⟩)
      have heq2 : c G ⊆ c (insert y G) := hch_aiz.2 hsub (Set.subset_insert y G)
      exact hy (hG (insert y G) (Set.Subset.antisymm heq1 heq2) (Set.mem_insert y G))
    have hdiff_ne : (Set.univ \ G).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty, Set.univ_subset_iff] at h
      exact hGne h
    let S : Finset X := (Set.toFinite (Set.univ \ G)).toFinset
    have hSne : S.Nonempty := by
      rw [← Finset.coe_nonempty, (Set.toFinite (Set.univ \ G)).coe_toFinset]
      exact hdiff_ne
    obtain ⟨x₀, hx₀S, hx₀min⟩ := Finset.exists_min_image S
      (fun y ↦ (ConvexGeometry.hull (koshevoyGeometry c) (insert y G)).ncard) hSne
    have hx₀G : x₀ ∉ G := ((Set.toFinite _).mem_toFinset.mp hx₀S).2
    refine ⟨x₀, hx₀G, ?_⟩
    set K₀ := ConvexGeometry.hull (koshevoyGeometry c) (insert x₀ G)
    have hK₀_mem : K₀ ∈ koshevoyGeometry c := by
      dsimp [K₀]
      rw [hull_koshevoyGeometry_eq hc hpi (insert x₀ G)]
      exact koshevoy_closure_mem hc hpi (insert x₀ G)
    have hK₀_eq : K₀ = insert x₀ G := by
      refine Set.Subset.antisymm ?_ (ConvexGeometry.subset_hull _ _)
      intro x₁ hx₁
      by_contra hx₁not
      have hx₁G : x₁ ∉ G := fun h ↦ hx₁not (Set.mem_insert_of_mem x₀ h)
      have hx₁S : x₁ ∈ S := (Set.toFinite _).mem_toFinset.mpr ⟨Set.mem_univ x₁, hx₁G⟩
      set K₁ := ConvexGeometry.hull (koshevoyGeometry c) (insert x₁ G)
      have hx₁_mem_hull : x₁ ∈ ConvexGeometry.hull (koshevoyGeometry c) (insert x₀ G) := hx₁
      rw [hull_koshevoyGeometry_eq hc hpi] at hx₁_mem_hull
      have hc_eq₀ : c (insert x₁ (insert x₀ G)) = c (insert x₀ G) := hx₁_mem_hull
      have hK₁_sub : K₁ ⊆ K₀ := ConvexGeometry.hull_minimal (Set.insert_subset hx₁
        (ConvexGeometry.subset_hull _ _ |>.trans' (Set.subset_insert x₀ G))) hK₀_mem
      have hK₁_eq : K₁ = K₀ :=
        Set.eq_of_subset_of_ncard_le hK₁_sub (hx₀min x₁ hx₁S) (Set.toFinite _)
      have hx₀K₁ : x₀ ∈ K₁ := hK₁_eq ▸ ConvexGeometry.subset_hull _ _ (Set.mem_insert x₀ G)
      dsimp [K₁] at hx₀K₁
      rw [hull_koshevoyGeometry_eq hc hpi] at hx₀K₁
      have hc_eq₁ : c (insert x₀ (insert x₁ G)) = c (insert x₁ G) := hx₀K₁
      have hins_comm : insert x₀ (insert x₁ G) = insert x₁ (insert x₀ G) := Set.insert_comm x₀ x₁ G
      have hc_same : c (insert x₁ G) = c (insert x₀ G) := by
        rw [← hc_eq₁, hins_comm, hc_eq₀]
      have hx₁_c : x₁ ∈ c (insert x₁ G) := hmem_of_not x₁ hx₁G
      rw [hc_same] at hx₁_c
      exact hx₁not (hc.subset _ hx₁_c)
    rwa [← hK₀_eq]

/-- The extreme operator of `koshevoyGeometry c` equals `c`. -/
theorem extreme_koshevoyGeometry [Finite X] {c : Set X → Set X}
    (hc : IsChoiceCorrespondence c) (hpi : IsPathIndependent c) :
    ConvexGeometry.extreme (koshevoyGeometry c) = c := by
  funext A
  ext a
  have hch_aiz := (isPathIndependent_iff_chernoff_and_aizerman hc).mp hpi
  rw [ConvexGeometry.mem_extreme_iff, hull_koshevoyGeometry_eq hc hpi]
  change (a ∈ A ∧ c (insert a (A \ {a})) ≠ c (A \ {a})) ↔ a ∈ c A
  by_cases haA : a ∈ A
  · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem haA]
    refine ⟨fun ⟨_, hne⟩ ↦ by_contra fun hanot ↦ hne ?_, fun hacA ↦ ⟨haA, fun heq ↦ ?_⟩⟩
    · have hsub : c A ⊆ A \ {a} := fun x hx ↦ ⟨hc.subset A hx, fun heq ↦ hanot (heq ▸ hx)⟩
      exact Set.Subset.antisymm (hch_aiz.1 Set.sdiff_subset |>.trans' fun z hz ↦ ⟨hsub hz, hz⟩)
        (hch_aiz.2 hsub Set.sdiff_subset)
    · have := hc.subset (A \ {a}) (heq ▸ hacA)
      exact this.2 rfl
  · exact ⟨fun h ↦ absurd h.1 haA, fun h ↦ absurd (hc.subset A h) haA⟩

/-- **Uniqueness in Koshevoy's Theorem**: if `𝒢` is a convex geometry on `X` with
`extreme 𝒢 = c`, then `𝒢 = koshevoyGeometry c`. -/
theorem koshevoyGeometry_unique {𝒢 : Set (Set X)} {c : Set X → Set X}
    (h𝒢 : ConvexGeometry.IsConvexGeometry 𝒢) (heq : ConvexGeometry.extreme 𝒢 = c) :
    𝒢 = koshevoyGeometry c := by
  ext G
  constructor
  · intro hG A hA
    have hhull : ConvexGeometry.hull 𝒢 A = G := by
      rw [← h𝒢.hull_extreme A, heq, hA, ← heq, h𝒢.hull_extreme G, h𝒢.hull_eq_self_iff_mem.mpr hG]
    exact hhull ▸ ConvexGeometry.subset_hull 𝒢 A
  · intro hG
    have hc_eq : c (ConvexGeometry.hull 𝒢 G) = c G := by
      rw [← heq]
      exact h𝒢.extreme_hull G
    have hsub : ConvexGeometry.hull 𝒢 G ⊆ G := hG _ hc_eq
    have heqG : ConvexGeometry.hull 𝒢 G = G :=
      Set.Subset.antisymm hsub (ConvexGeometry.subset_hull 𝒢 G)
    exact heqG ▸ h𝒢.hull_mem G

end Koshevoy

end ChoiceSpace

namespace ConvexGeometry

section Bridge

variable {X : Type*} {𝒢 : Set (Set X)}

/-- The extreme operator of a convex geometry is a choice correspondence. -/
theorem IsConvexGeometry.isChoiceCorrespondence_extreme (h𝒢 : IsConvexGeometry 𝒢) :
    ChoiceSpace.IsChoiceCorrespondence (extreme 𝒢) :=
  ⟨extreme_subset 𝒢, fun _ hA ↦ h𝒢.nonempty_extreme hA⟩

/-- **Koshevoy's Forward Theorem (1999)**: the extreme operator of a convex geometry is path
independent. -/
theorem IsConvexGeometry.isPathIndependent_extreme (h𝒢 : IsConvexGeometry 𝒢) :
    ChoiceSpace.IsPathIndependent (extreme 𝒢) :=
  (ChoiceSpace.isPathIndependent_iff_chernoff_and_aizerman
    h𝒢.isChoiceCorrespondence_extreme).mpr
    ⟨fun _ _ hAB ↦ h𝒢.extreme_anti hAB, fun _ _ h1 h2 ↦ h𝒢.extreme_aizerman h1 h2⟩

/-- Reconstructing a convex geometry from its extreme operator yields the original geometry. -/
@[simp]
theorem koshevoyGeometry_extreme (h𝒢 : IsConvexGeometry 𝒢) :
    ChoiceSpace.koshevoyGeometry (extreme 𝒢) = 𝒢 :=
  (ChoiceSpace.koshevoyGeometry_unique h𝒢 rfl).symm

end Bridge

end ConvexGeometry

namespace ChoiceSpace

section Witnesses

/-- A cyclic tournament (Condorcet cycle) choice correspondence on `Fin 3`: `0` beats `1`,
`1` beats `2`, and `2` beats `0`, returning maximal elements when they exist and the whole
3-element cycle otherwise. This witnesses a genuine choice correspondence failing path
independence. -/
def condorcetCycleFin3 (A : Set (Fin 3)) : Set (Fin 3) :=
  {x ∈ A | ((0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) ∨
    ∀ y ∈ A, ¬ ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 0))}

/-- Definitional equality for `ChoiceSpace.condorcetCycleFin3`. -/
theorem condorcetCycleFin3_def (A : Set (Fin 3)) :
    condorcetCycleFin3 A =
      {x ∈ A | ((0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) ∨
        ∀ y ∈ A, ¬ ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 0))} :=
  rfl

/-- Membership characterization for `ChoiceSpace.condorcetCycleFin3`. -/
@[simp, grind =]
theorem mem_condorcetCycleFin3_iff {A : Set (Fin 3)} {x : Fin 3} :
    x ∈ condorcetCycleFin3 A ↔
      x ∈ A ∧ (((0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) ∨
        ∀ y ∈ A, ¬ ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 0))) :=
  Iff.rfl

/-- `condorcetCycleFin3` is a genuine choice correspondence on `Fin 3`. -/
theorem isChoiceCorrespondence_condorcetCycleFin3 :
    IsChoiceCorrespondence condorcetCycleFin3 := by
  refine ⟨fun A _ hx ↦ hx.1, fun A ⟨a, ha⟩ ↦ ?_⟩
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
    by_cases h2 : (2 : Fin 3) ∈ A
  · exact ⟨a, ha, Or.inl ⟨h0, h1, h2⟩⟩
  · exact ⟨0, h0, Or.inr fun y hy hbeat ↦ by
      rcases hbeat with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, _⟩
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · exact h2 hy⟩
  · exact ⟨2, h2, Or.inr fun y hy hbeat ↦ by
      rcases hbeat with ⟨_, heq⟩ | ⟨rfl, _⟩ | ⟨_, heq⟩
      · exact absurd heq (by decide)
      · exact h1 hy
      · exact absurd heq (by decide)⟩
  · exact ⟨0, h0, Or.inr fun y hy hbeat ↦ by
      rcases hbeat with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, _⟩
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · exact h2 hy⟩
  · exact ⟨1, h1, Or.inr fun y hy hbeat ↦ by
      rcases hbeat with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact h0 hy
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)⟩
  · exact ⟨1, h1, Or.inr fun y hy hbeat ↦ by
      rcases hbeat with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact h0 hy
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)⟩
  · exact ⟨2, h2, Or.inr fun y hy hbeat ↦ by
      rcases hbeat with ⟨_, heq⟩ | ⟨rfl, _⟩ | ⟨_, heq⟩
      · exact absurd heq (by decide)
      · exact h1 hy
      · exact absurd heq (by decide)⟩
  · fin_cases a <;> contradiction

/-- `condorcetCycleFin3` fails path independence: on `A = {0, 1}` and `B = {2}`,
`c (A ∪ B) = {0, 1, 2}` whereas `c (c A ∪ c B) = c ({0, 2}) = {2}`. -/
theorem not_isPathIndependent_condorcetCycleFin3 :
    ¬ IsPathIndependent condorcetCycleFin3 := by
  intro hpi
  have h := hpi ({0, 1} : Set (Fin 3)) {2}
  have h0_lhs : (0 : Fin 3) ∈ condorcetCycleFin3 (({0, 1} : Set (Fin 3)) ∪ {2}) :=
    ⟨by simp, Or.inl ⟨by simp, by simp, by simp⟩⟩
  have hc01 : condorcetCycleFin3 ({0, 1} : Set (Fin 3)) = {0} := by
    ext x
    fin_cases x <;> dsimp
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by simp, Or.inr fun y hy hbeat ↦ ?_⟩⟩
      rcases hy with rfl | rfl <;> simp at hbeat
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases h with ⟨_, _, h2⟩ | hmax
      · simp at h2
      · exact False.elim (hmax 0 (by simp) (Or.inl ⟨rfl, rfl⟩))
    · simp [mem_condorcetCycleFin3_iff]
  have hc2 : condorcetCycleFin3 ({2} : Set (Fin 3)) = {2} := by
    ext x
    fin_cases x <;> dsimp
    · simp [mem_condorcetCycleFin3_iff]
    · simp [mem_condorcetCycleFin3_iff]
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, Or.inr fun y hy hbeat ↦ ?_⟩⟩
      subst hy
      simp at hbeat
  rw [h, hc01, hc2, mem_condorcetCycleFin3_iff] at h0_lhs
  rcases h0_lhs with ⟨_, ⟨_, h1, _⟩ | hmax⟩
  · simp at h1
  · exact hmax 2 (Or.inr rfl) (Or.inr (Or.inr ⟨rfl, rfl⟩))

end Witnesses

end ChoiceSpace
