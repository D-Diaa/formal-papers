/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BinaryCycle

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Rainbow Circuits, Bounded Colorings, and Color-Singular Elements

This module develops general rainbow coloring theory for matroids under standard Lean axioms:
color classes, rainbow subsets, rainbow circuits and cycles, circuit-achromaticity, color-singular
elements, $k$-bounded and $k$-uniform colorings, and general $k$-bounded defect bounds yielding
unique color-singular elements in the $2$-bounded near-extremal case.

## Main definitions

- `PaperLib.Matroid.colorClass`: the color class of a color `s` in `M.E` under `c`.
- `PaperLib.Matroid.IsRainbowSubset`: a subset `A ⊆ M.E` on which `c` is injective.
- `PaperLib.Matroid.IsRainbowCircuit`: a circuit of `M` on which `c` is injective.
- `PaperLib.Matroid.IsRainbowCycle`: a nonempty cycle of `M` on which `c` is injective.
- `PaperLib.Matroid.HasRainbowCircuit`: existence of a rainbow circuit in `(M, c)`.
- `PaperLib.Matroid.IsCircuitAchromatic`: absence of rainbow circuits in `(M, c)`.
- `PaperLib.Matroid.IsColorSingular`: an element `e ∈ M.E` whose color class is `{e}`.
- `PaperLib.Matroid.IsColorBounded`: every color class has extended cardinality at most `k`.
- `PaperLib.Matroid.IsColorUniform`: every color class has extended cardinality `k`.

## Main results

- `PaperLib.Matroid.IsRainbowCycle.exists_isRainbowCircuit_subset`: every rainbow cycle contains a
  rainbow circuit.
- `PaperLib.Matroid.IsCircuitAchromatic.ncard_image_le_rank`: in a finite circuit-achromatic
  matroid, the number of used colors is at most `M.rank`.
- `PaperLib.Matroid.IsCircuitAchromatic.mul_rank_sub_ncard_image_le_of_isColorBounded`,
  `PaperLib.Matroid.IsCircuitAchromatic.ncard_image_eq_rank_of_isColorBounded_of_lt`,
  `PaperLib.Matroid.IsCircuitAchromatic.sum_colorClass_defect_eq_of_isColorBounded`,
  `PaperLib.Matroid.IsCircuitAchromatic.existsUnique_colorClass_ncard_eq_sub_one_of_isColorBounded`:
  general $k$-bounded defect bounds when `M.E.ncard + d = k * M.rank`.
- `PaperLib.Matroid.IsCircuitAchromatic.existsUnique_isColorSingular`: a finite circuit-achromatic
  matroid with a $2$-bounded coloring and `|E| + 1 = 2 * r(M)` has a unique color-singular
  element.

## References

- James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
- Béla Bollobás, *Modern Graph Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- Jack Edmonds, *Minimum partition of a matroid into independent subsets*,
  J. Res. Nat. Bur. Standards Sect. B 69B (1965), 67–72,
  DOI `10.6028/jres.069b.004`.
- Richard A. Brualdi, *Comments on bases in dependence structures*,
  Bull. Austral. Math. Soc. 1 (1969), 161–167,
  DOI `10.1017/s000497270004140x`.
-/

public section

open Set Function
open _root_.Matroid
open scoped BigOperators

namespace PaperLib.Matroid

/-! ### 1. Color Classes and Rainbow Subsets -/

section RainbowSubset

variable {α γ : Type*}

/-- The color class of color `s` in a matroid `M` under element coloring `c`. -/
@[expose]
def colorClass (M : Matroid α) (c : α → γ) (s : γ) : Set α :=
  {e ∈ M.E | c e = s}

/-- Unfolded equality for `PaperLib.Matroid.colorClass`. -/
theorem colorClass_def (M : Matroid α) (c : α → γ) (s : γ) :
    colorClass M c s = {e ∈ M.E | c e = s} := rfl

/-- Membership characterization for `PaperLib.Matroid.colorClass`. -/
@[simp]
theorem mem_colorClass_iff {M : Matroid α} {c : α → γ} {s : γ} {e : α} :
    e ∈ colorClass M c s ↔ e ∈ M.E ∧ c e = s := Iff.rfl

theorem colorClass_subset_ground (M : Matroid α) (c : α → γ) (s : γ) :
    colorClass M c s ⊆ M.E := fun _ he ↦ he.1

theorem pairwise_disjoint_colorClass (M : Matroid α) (c : α → γ) :
    Pairwise (Disjoint on colorClass M c) := by
  intro s₁ s₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro e he₁ he₂
  exact hne (he₁.2.symm.trans he₂.2)

theorem ground_subset_iUnion_colorClass (M : Matroid α) (c : α → γ) :
    M.E ⊆ ⋃ s, colorClass M c s := fun e he ↦ Set.mem_iUnion.mpr ⟨c e, he, rfl⟩

theorem iUnion_colorClass (M : Matroid α) (c : α → γ) :
    (⋃ s, colorClass M c s) = M.E :=
  Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ colorClass_subset_ground _ _ _)
    (ground_subset_iUnion_colorClass _ _)

/-- A subset `A` of the ground set `M.E` is a rainbow subset under `c` if `c` is injective on
`A`. -/
def IsRainbowSubset (M : Matroid α) (c : α → γ) (A : Set α) : Prop :=
  A ⊆ M.E ∧ Set.InjOn c A

/-- Logical characterization of `PaperLib.Matroid.IsRainbowSubset`. -/
theorem isRainbowSubset_iff {M : Matroid α} {c : α → γ} {A : Set α} :
    IsRainbowSubset M c A ↔ A ⊆ M.E ∧ Set.InjOn c A := Iff.rfl

theorem IsRainbowSubset.subset_ground {M : Matroid α} {c : α → γ} {A : Set α}
    (h : IsRainbowSubset M c A) : A ⊆ M.E := h.1

theorem IsRainbowSubset.injOn {M : Matroid α} {c : α → γ} {A : Set α}
    (h : IsRainbowSubset M c A) : Set.InjOn c A := h.2

theorem IsRainbowSubset.mono {M : Matroid α} {c : α → γ} {A B : Set α}
    (hAB : A ⊆ B) (hB : IsRainbowSubset M c B) : IsRainbowSubset M c A :=
  ⟨hAB.trans hB.1, hB.2.mono hAB⟩

theorem IsRainbowSubset.empty (M : Matroid α) (c : α → γ) :
    IsRainbowSubset M c ∅ := ⟨empty_subset _, Set.injOn_empty _⟩

theorem IsRainbowSubset.singleton {M : Matroid α} (c : α → γ) {e : α} (he : e ∈ M.E) :
    IsRainbowSubset M c {e} := ⟨singleton_subset_iff.mpr he, Set.injOn_singleton _ _⟩

theorem restrict_isRainbowSubset_iff {M : Matroid α} {R : Set α} (hR : R ⊆ M.E)
    {c : α → γ} {A : Set α} :
    IsRainbowSubset (M ↾ R) c A ↔ IsRainbowSubset M c A ∧ A ⊆ R := by
  simp only [isRainbowSubset_iff, restrict_ground_eq]
  exact ⟨fun ⟨hAR, hinj⟩ ↦ ⟨⟨hAR.trans hR, hinj⟩, hAR⟩, fun ⟨⟨_, hinj⟩, hAR⟩ ↦ ⟨hAR, hinj⟩⟩

theorem delete_isRainbowSubset_iff {M : Matroid α} {D : Set α} {c : α → γ} {A : Set α} :
    IsRainbowSubset (M ＼ D) c A ↔ IsRainbowSubset M c A ∧ Disjoint A D := by
  simp only [isRainbowSubset_iff, delete_ground, subset_sdiff]
  tauto

end RainbowSubset

/-! ### 2. Rainbow Circuits, Rainbow Cycles, and Circuit-Achromaticity -/

section RainbowCircuitCycle

variable {α γ : Type*}

/-- A subset `C` is a rainbow circuit of `(M, c)` if `C` is a circuit of `M` and `c` is injective
on `C`. -/
def IsRainbowCircuit (M : Matroid α) (c : α → γ) (C : Set α) : Prop :=
  M.IsCircuit C ∧ Set.InjOn c C

/-- Logical characterization of `PaperLib.Matroid.IsRainbowCircuit`. -/
theorem isRainbowCircuit_iff {M : Matroid α} {c : α → γ} {C : Set α} :
    IsRainbowCircuit M c C ↔ M.IsCircuit C ∧ Set.InjOn c C := Iff.rfl

theorem IsRainbowCircuit.isCircuit {M : Matroid α} {c : α → γ} {C : Set α}
    (h : IsRainbowCircuit M c C) : M.IsCircuit C := h.1

theorem IsRainbowCircuit.injOn {M : Matroid α} {c : α → γ} {C : Set α}
    (h : IsRainbowCircuit M c C) : Set.InjOn c C := h.2

theorem IsRainbowCircuit.isRainbowSubset {M : Matroid α} {c : α → γ} {C : Set α}
    (h : IsRainbowCircuit M c C) : IsRainbowSubset M c C :=
  ⟨h.1.subset_ground, h.2⟩

/-- A subset `S` is a rainbow cycle of `(M, c)` if `S` is a nonempty cycle of `M` and `c` is
injective on `S`. -/
def IsRainbowCycle (M : Matroid α) (c : α → γ) (S : Set α) : Prop :=
  M.IsCycle S ∧ S.Nonempty ∧ Set.InjOn c S

/-- Logical characterization of `PaperLib.Matroid.IsRainbowCycle`. -/
theorem isRainbowCycle_iff {M : Matroid α} {c : α → γ} {S : Set α} :
    IsRainbowCycle M c S ↔ M.IsCycle S ∧ S.Nonempty ∧ Set.InjOn c S := Iff.rfl

theorem IsRainbowCycle.isCycle {M : Matroid α} {c : α → γ} {S : Set α}
    (h : IsRainbowCycle M c S) : M.IsCycle S := h.1

theorem IsRainbowCycle.nonempty {M : Matroid α} {c : α → γ} {S : Set α}
    (h : IsRainbowCycle M c S) : S.Nonempty := h.2.1

theorem IsRainbowCycle.injOn {M : Matroid α} {c : α → γ} {S : Set α}
    (h : IsRainbowCycle M c S) : Set.InjOn c S := h.2.2

theorem IsRainbowCycle.isRainbowSubset {M : Matroid α} {c : α → γ} {S : Set α}
    (h : IsRainbowCycle M c S) : IsRainbowSubset M c S :=
  ⟨h.1.subset_ground, h.2.2⟩

theorem IsRainbowCircuit.isRainbowCycle {M : Matroid α} {c : α → γ} {C : Set α}
    (h : IsRainbowCircuit M c C) : IsRainbowCycle M c C :=
  ⟨h.1.isCycle, h.1.nonempty, h.2⟩

theorem IsRainbowCycle.exists_isRainbowCircuit_subset {M : Matroid α} {c : α → γ} {S : Set α}
    (h : IsRainbowCycle M c S) : ∃ C ⊆ S, IsRainbowCircuit M c C := by
  obtain ⟨𝒞, _, h𝒞, rfl⟩ := isCycle_iff.mp h.1
  obtain ⟨e, he⟩ := h.2.1
  obtain ⟨C, hCmem, _⟩ := Set.mem_sUnion.mp he
  have hCS : C ⊆ ⋃₀ 𝒞 := Set.subset_sUnion_of_mem hCmem
  exact ⟨C, hCS, h𝒞 C hCmem, h.2.2.mono hCS⟩

/-- `(M, c)` has a rainbow circuit if there exists a rainbow circuit in `(M, c)`. -/
def HasRainbowCircuit (M : Matroid α) (c : α → γ) : Prop :=
  ∃ C, IsRainbowCircuit M c C

/-- Logical characterization of `PaperLib.Matroid.HasRainbowCircuit`. -/
theorem hasRainbowCircuit_iff {M : Matroid α} {c : α → γ} :
    HasRainbowCircuit M c ↔ ∃ C, IsRainbowCircuit M c C := Iff.rfl

theorem hasRainbowCircuit_iff_exists_isRainbowCycle {M : Matroid α} {c : α → γ} :
    HasRainbowCircuit M c ↔ ∃ S, IsRainbowCycle M c S := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, hC.isRainbowCycle⟩
  · rintro ⟨S, hS⟩
    obtain ⟨C, _, hC⟩ := hS.exists_isRainbowCircuit_subset
    exact ⟨C, hC⟩

/-- A colored matroid `(M, c)` is circuit-achromatic if it contains no rainbow circuits. -/
def IsCircuitAchromatic (M : Matroid α) (c : α → γ) : Prop :=
  ¬ HasRainbowCircuit M c

/-- Logical characterization of `PaperLib.Matroid.IsCircuitAchromatic`. -/
theorem isCircuitAchromatic_iff {M : Matroid α} {c : α → γ} :
    IsCircuitAchromatic M c ↔ ∀ C, M.IsCircuit C → ¬ Set.InjOn c C := by
  simp [IsCircuitAchromatic, HasRainbowCircuit, IsRainbowCircuit]

theorem isCircuitAchromatic_iff_not_exists_isRainbowCycle {M : Matroid α} {c : α → γ} :
    IsCircuitAchromatic M c ↔ ¬ ∃ S, IsRainbowCycle M c S := by
  rw [IsCircuitAchromatic, hasRainbowCircuit_iff_exists_isRainbowCycle]

theorem IsCircuitAchromatic.not_isRainbowCircuit {M : Matroid α} {c : α → γ}
    (h : IsCircuitAchromatic M c) {C : Set α} : ¬ IsRainbowCircuit M c C :=
  fun hC ↦ h ⟨C, hC⟩

theorem IsCircuitAchromatic.not_isRainbowCycle {M : Matroid α} {c : α → γ}
    (h : IsCircuitAchromatic M c) {S : Set α} : ¬ IsRainbowCycle M c S :=
  fun hS ↦ (isCircuitAchromatic_iff_not_exists_isRainbowCycle.mp h) ⟨S, hS⟩

theorem IsCircuitAchromatic.loopless {M : Matroid α} {c : α → γ}
    (h : IsCircuitAchromatic M c) : M.Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e _ he
  exact h ⟨{e}, singleton_isCircuit.mpr he, Set.injOn_singleton _ _⟩

theorem IsCircuitAchromatic.indep_of_injOn {M : Matroid α} {c : α → γ}
    (h : IsCircuitAchromatic M c) {I : Set α} (hIE : I ⊆ M.E)
    (hinj : Set.InjOn c I) : M.Indep I := by
  by_contra hni
  have hdep : M.Dep I := dep_iff.mpr ⟨hni, hIE⟩
  obtain ⟨C, hCI, hCM⟩ := hdep.exists_isCircuit_subset
  exact (isCircuitAchromatic_iff.mp h) C hCM (hinj.mono hCI)

theorem IsCircuitAchromatic.indep_of_isRainbowSubset {M : Matroid α} {c : α → γ}
    (h : IsCircuitAchromatic M c) {I : Set α} (hI : IsRainbowSubset M c I) : M.Indep I :=
  h.indep_of_injOn hI.1 hI.2

theorem IsCircuitAchromatic.ncard_image_le_rank {M : Matroid α} [M.Finite] {c : α → γ}
    (h : IsCircuitAchromatic M c) : (c '' M.E).ncard ≤ M.rank := by
  classical
  have hmem : ∀ s : (c '' M.E), ∃ e ∈ M.E, c e = s.1 := fun s ↦ s.2
  let f : (c '' M.E) → α := fun s ↦ Classical.choose (hmem s)
  have hf_mem : ∀ s, f s ∈ M.E := fun s ↦ (Classical.choose_spec (hmem s)).1
  have hf_eq : ∀ s, c (f s) = s.1 := fun s ↦ (Classical.choose_spec (hmem s)).2
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hs
    apply Subtype.ext
    rw [← hf_eq s₁, ← hf_eq s₂, hs]
  let I : Set α := Set.range f
  have hIE : I ⊆ M.E := by
    rintro _ ⟨s, rfl⟩
    exact hf_mem s
  have hIinj : Set.InjOn c I := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hcs
    rw [hf_eq s₁, hf_eq s₂] at hcs
    exact congrArg f (Subtype.ext hcs)
  have hIind : M.Indep I := h.indep_of_injOn hIE hIinj
  have hcard : I.ncard = (c '' M.E).ncard := by
    have hfin : (c '' M.E).Finite := M.ground_finite.image c
    have : Finite (c '' M.E) := hfin.to_subtype
    dsimp only [I]
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq]
  have hle : I.encard ≤ M.eRank := Matroid.Indep.encard_le_eRank hIind
  rw [← (M.ground_finite.subset hIE).cast_ncard_eq, ← M.cast_rank_eq] at hle
  norm_cast at hle
  exact hcard ▸ hle

theorem IsCircuitAchromatic.of_isRestriction {M N : Matroid α} {c : α → γ}
    (hNM : N ≤r M) (h : IsCircuitAchromatic M c) : IsCircuitAchromatic N c := by
  obtain ⟨R, hR, rfl⟩ := hNM
  rw [isCircuitAchromatic_iff]
  intro C hCN
  exact (isCircuitAchromatic_iff.mp h) C (restrict_isCircuit_iff hR |>.mp hCN).1

theorem IsCircuitAchromatic.delete {M : Matroid α} {c : α → γ}
    (h : IsCircuitAchromatic M c) (D : Set α) : IsCircuitAchromatic (M ＼ D) c :=
  h.of_isRestriction (delete_isRestriction M D)

end RainbowCircuitCycle

/-! ### 3. Color-Singular Elements, Bounded Colorings, and Uniform Colorings -/

section ColorCardinality

variable {α γ : Type*}

/-- An element `e ∈ M.E` is color-singular in `(M, c)` if no other element of `M.E` shares its
color. -/
def IsColorSingular (M : Matroid α) (c : α → γ) (e : α) : Prop :=
  e ∈ M.E ∧ ∀ f ∈ M.E, c f = c e → f = e

/-- Logical characterization of `PaperLib.Matroid.IsColorSingular`. -/
theorem isColorSingular_iff {M : Matroid α} {c : α → γ} {e : α} :
    IsColorSingular M c e ↔ e ∈ M.E ∧ ∀ f ∈ M.E, c f = c e → f = e := Iff.rfl

theorem IsColorSingular.mem_ground {M : Matroid α} {c : α → γ} {e : α}
    (h : IsColorSingular M c e) : e ∈ M.E := h.1

theorem IsColorSingular.eq_of_eq {M : Matroid α} {c : α → γ} {e f : α}
    (h : IsColorSingular M c e) (hf : f ∈ M.E) (hcf : c f = c e) : f = e := h.2 f hf hcf

theorem IsColorSingular.colorClass_eq_singleton {M : Matroid α} {c : α → γ} {e : α}
    (h : IsColorSingular M c e) : colorClass M c (c e) = {e} := by
  ext f
  simp only [mem_colorClass_iff, mem_singleton_iff]
  exact ⟨fun ⟨hf, hcf⟩ ↦ h.eq_of_eq hf hcf, by rintro rfl; exact ⟨h.1, rfl⟩⟩

theorem isColorSingular_iff_encard_eq_one {M : Matroid α} {c : α → γ} {e : α} :
    IsColorSingular M c e ↔ e ∈ M.E ∧ (colorClass M c (c e)).encard = 1 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [h.colorClass_eq_singleton, Set.encard_singleton]
  · rintro ⟨he, hcard⟩
    refine ⟨he, fun f hf hcf ↦ ?_⟩
    rw [Set.encard_eq_one] at hcard
    obtain ⟨x, hx⟩ := hcard
    have hfe : f ∈ colorClass M c (c e) := ⟨hf, hcf⟩
    have hee : e ∈ colorClass M c (c e) := ⟨he, rfl⟩
    rw [hx, mem_singleton_iff] at hfe hee
    exact hfe.trans hee.symm

/-- A coloring `c` of `M` is `k`-bounded if every color class has extended cardinality at most
`k`. -/
def IsColorBounded (M : Matroid α) (c : α → γ) (k : ℕ) : Prop :=
  ∀ s : γ, (colorClass M c s).encard ≤ k

/-- Logical characterization of `PaperLib.Matroid.IsColorBounded`. -/
theorem isColorBounded_iff {M : Matroid α} {c : α → γ} {k : ℕ} :
    IsColorBounded M c k ↔ ∀ s : γ, (colorClass M c s).encard ≤ k := Iff.rfl

theorem isColorBounded_iff_ncard {M : Matroid α} [M.Finite] {c : α → γ} {k : ℕ} :
    IsColorBounded M c k ↔ ∀ s : γ, (colorClass M c s).ncard ≤ k := by
  refine forall_congr' fun s ↦ ?_
  have hfin : (colorClass M c s).Finite := M.ground_finite.subset (colorClass_subset_ground _ _ _)
  rw [← hfin.cast_ncard_eq, Nat.cast_le]

theorem IsColorBounded.mono {M : Matroid α} {c : α → γ} {k m : ℕ}
    (h : IsColorBounded M c k) (hkm : k ≤ m) : IsColorBounded M c m :=
  fun s ↦ (h s).trans (by exact_mod_cast hkm)

theorem IsColorBounded.restrict {M : Matroid α} {c : α → γ} {k : ℕ}
    (h : IsColorBounded M c k) {R : Set α} (hR : R ⊆ M.E) : IsColorBounded (M ↾ R) c k := by
  intro s
  refine le_trans (Set.encard_le_encard ?_) (h s)
  intro e ⟨heR, hce⟩
  exact ⟨hR heR, hce⟩

theorem IsColorBounded.delete {M : Matroid α} {c : α → γ} {k : ℕ}
    (h : IsColorBounded M c k) (D : Set α) : IsColorBounded (M ＼ D) c k :=
  h.restrict sdiff_subset

private lemma sum_ncard_colorClass_eq {M : Matroid α} [M.Finite] (c : α → γ) :
    ∑ s ∈ (M.ground_finite.image c).toFinset, (colorClass M c s).ncard = M.E.ncard := by
  have hfin : (c '' M.E).Finite := M.ground_finite.image c
  have hME : M.E = ⋃ s ∈ (c '' M.E), colorClass M c s := by
    ext e
    simp only [mem_iUnion, mem_colorClass_iff, mem_image, exists_prop]
    exact ⟨fun he ↦ ⟨c e, ⟨e, he, rfl⟩, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  have h1 := hfin.ncard_biUnion
    (fun s _ ↦ M.ground_finite.subset (colorClass_subset_ground M c s))
    (fun _ _ _ _ hne ↦ pairwise_disjoint_colorClass M c hne)
  rw [← hME, finsum_mem_eq_finite_toFinset_sum _ hfin] at h1
  exact h1.symm

theorem IsColorBounded.ncard_ground_le_mul {M : Matroid α} [M.Finite] {c : α → γ} {k : ℕ}
    (h : IsColorBounded M c k) : M.E.ncard ≤ k * (c '' M.E).ncard := by
  have hfin : (c '' M.E).Finite := M.ground_finite.image c
  rw [← sum_ncard_colorClass_eq c]
  have hle : ∑ s ∈ hfin.toFinset, (colorClass M c s).ncard ≤ ∑ _s ∈ hfin.toFinset, k :=
    Finset.sum_le_sum fun s _ ↦ isColorBounded_iff_ncard.mp h s
  refine hle.trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  congr 1
  exact (Set.ncard_eq_toFinset_card (c '' M.E) hfin).symm

/-- A coloring `c` of `M` is `k`-uniform if every color class has extended cardinality `k`. -/
def IsColorUniform (M : Matroid α) (c : α → γ) (k : ℕ) : Prop :=
  ∀ s : γ, (colorClass M c s).encard = k

/-- Logical characterization of `PaperLib.Matroid.IsColorUniform`. -/
theorem isColorUniform_iff {M : Matroid α} {c : α → γ} {k : ℕ} :
    IsColorUniform M c k ↔ ∀ s : γ, (colorClass M c s).encard = k := Iff.rfl

theorem IsColorUniform.isColorBounded {M : Matroid α} {c : α → γ} {k : ℕ}
    (h : IsColorUniform M c k) : IsColorBounded M c k :=
  fun s ↦ (h s).le

theorem IsColorUniform.not_isColorSingular {M : Matroid α} {c : α → γ} {k : ℕ}
    (h : IsColorUniform M c k) (hk : 2 ≤ k) (e : α) : ¬ IsColorSingular M c e := by
  intro he
  rw [isColorSingular_iff_encard_eq_one] at he
  have h1 := he.2
  rw [h (c e)] at h1
  norm_cast at h1
  omega

theorem IsColorUniform.ncard_ground_eq {M : Matroid α} [M.Finite] [Fintype γ] {c : α → γ} {k : ℕ}
    (h : IsColorUniform M c k) : M.E.ncard = k * Fintype.card γ := by
  classical
  have hground : M.E.ncard = ∑ s : γ, (colorClass M c s).ncard := by
    rw [← iUnion_colorClass M c,
      Set.ncard_iUnion_of_finite
        (fun s ↦ M.ground_finite.subset (colorClass_subset_ground M c s))
        (pairwise_disjoint_colorClass M c),
      finsum_eq_sum_of_fintype]
  rw [hground]
  have hclass : ∀ s : γ, (colorClass M c s).ncard = k := by
    intro s
    have hs := h s
    have hfin : (colorClass M c s).Finite := M.ground_finite.subset (colorClass_subset_ground M c s)
    rw [← hfin.cast_ncard_eq] at hs
    exact Nat.cast_injective hs
  simp [hclass, mul_comm]

theorem IsCircuitAchromatic.mul_rank_sub_ncard_image_le_of_isColorBounded
    {M : Matroid α} [M.Finite] {c : α → γ} {k d : ℕ}
    (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c k)
    (heps : M.E.ncard + d = k * M.rank) :
    k * (M.rank - (c '' M.E).ncard) ≤ d := by
  have hle : (c '' M.E).ncard ≤ M.rank := hach.ncard_image_le_rank
  have hbd_mul : M.E.ncard ≤ k * (c '' M.E).ncard := hbd.ncard_ground_le_mul
  have hmul : k * (M.rank - (c '' M.E).ncard) + k * (c '' M.E).ncard = k * M.rank := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

theorem IsCircuitAchromatic.ncard_image_eq_rank_of_isColorBounded_of_lt
    {M : Matroid α} [M.Finite] {c : α → γ} {k d : ℕ}
    (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c k)
    (heps : M.E.ncard + d = k * M.rank) (hd : d < k) :
    (c '' M.E).ncard = M.rank := by
  have hmul := hach.mul_rank_sub_ncard_image_le_of_isColorBounded hbd heps
  have hle : (c '' M.E).ncard ≤ M.rank := hach.ncard_image_le_rank
  have hzero : M.rank - (c '' M.E).ncard = 0 := by
    by_contra hne
    have hpos : k ≤ k * (M.rank - (c '' M.E).ncard) :=
      Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)
    omega
  omega

theorem IsCircuitAchromatic.sum_colorClass_defect_eq_of_isColorBounded
    {M : Matroid α} [M.Finite] {c : α → γ} {k d : ℕ}
    (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c k)
    (heps : M.E.ncard + d = k * M.rank) (hd : d < k) :
    ∑ s ∈ (M.ground_finite.image c).toFinset, (k - (colorClass M c s).ncard) = d := by
  have hfin : (c '' M.E).Finite := M.ground_finite.image c
  let S : Finset γ := hfin.toFinset
  have hScard : S.card = M.rank := by
    rw [← Set.ncard_eq_toFinset_card (c '' M.E) hfin]
    exact hach.ncard_image_eq_rank_of_isColorBounded_of_lt hbd heps hd
  have hle : ∀ s ∈ S, (colorClass M c s).ncard ≤ k :=
    fun s _ ↦ isColorBounded_iff_ncard.mp hbd s
  have hadd : ∑ s ∈ S, (k - (colorClass M c s).ncard) +
      ∑ s ∈ S, (colorClass M c s).ncard = k * M.rank := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ s ∈ S, ((k - (colorClass M c s).ncard) + (colorClass M c s).ncard) =
        ∑ _s ∈ S, k :=
      Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hle s hs)
    rw [hcongr, Finset.sum_const, smul_eq_mul, hScard, Nat.mul_comm]
  rw [sum_ncard_colorClass_eq c] at hadd
  dsimp only [S] at hadd
  omega

private lemma existsUnique_eq_one_of_sum_eq_one
    {S : Finset γ} {f : γ → ℕ} (hsum : ∑ s ∈ S, f s = 1) :
    ∃! s, s ∈ S ∧ f s = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hsum
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hsum
    rcases (by omega : (f a = 1 ∧ ∑ s ∈ S, f s = 0) ∨ (f a = 0 ∧ ∑ s ∈ S, f s = 1)) with
      ⟨hfa, hS⟩ | ⟨hfa, hS⟩
    · refine ⟨a, ⟨Finset.mem_insert_self a S, hfa⟩, ?_⟩
      rintro s ⟨hs, hfs⟩
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · rfl
      · have hzero : f s = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hsS).trans_eq hS)
        omega
    · obtain ⟨s₀, ⟨hs₀S, hfs₀⟩, huniq⟩ := ih hS
      refine ⟨s₀, ⟨Finset.mem_insert_of_mem hs₀S, hfs₀⟩, ?_⟩
      rintro s ⟨hs, hfs⟩
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · omega
      · exact huniq s ⟨hsS, hfs⟩

theorem IsCircuitAchromatic.existsUnique_colorClass_ncard_eq_sub_one_of_isColorBounded
    {M : Matroid α} [M.Finite] {c : α → γ} {k : ℕ}
    (hk : 2 ≤ k) (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c k)
    (heps : M.E.ncard + 1 = k * M.rank) :
    ∃! s ∈ c '' M.E, (colorClass M c s).ncard = k - 1 := by
  classical
  have hfin : (c '' M.E).Finite := M.ground_finite.image c
  let S : Finset γ := hfin.toFinset
  have hsum : ∑ s ∈ S, (k - (colorClass M c s).ncard) = 1 :=
    hach.sum_colorClass_defect_eq_of_isColorBounded hbd heps (by omega)
  obtain ⟨s₀, ⟨hs₀S, hs₀_eq⟩, hs₀_uniq⟩ := existsUnique_eq_one_of_sum_eq_one hsum
  have hle_s₀ : (colorClass M c s₀).ncard ≤ k := isColorBounded_iff_ncard.mp hbd s₀
  refine ⟨s₀, ⟨hfin.mem_toFinset.mp hs₀S, by omega⟩, ?_⟩
  rintro s ⟨hs_img, hs_card⟩
  have hsS : s ∈ S := hfin.mem_toFinset.mpr hs_img
  exact hs₀_uniq s ⟨hsS, by omega⟩

theorem IsCircuitAchromatic.ncard_image_eq_rank_of_isColorBounded {M : Matroid α} [M.Finite]
    {c : α → γ} (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c 2)
    (heps : M.E.ncard + 1 = 2 * M.rank) : (c '' M.E).ncard = M.rank :=
  hach.ncard_image_eq_rank_of_isColorBounded_of_lt hbd heps (by decide)

/-- A finite circuit-achromatic matroid with a `2`-bounded coloring and `|E| + 1 = 2 r(M)` has a
unique color-singular element. -/
theorem IsCircuitAchromatic.existsUnique_isColorSingular {M : Matroid α} [M.Finite]
    {c : α → γ} (hach : IsCircuitAchromatic M c) (hbd : IsColorBounded M c 2)
    (heps : M.E.ncard + 1 = 2 * M.rank) : ∃! e, IsColorSingular M c e := by
  obtain ⟨s₀, ⟨_, hs₀_card⟩, hs₀_uniq⟩ :=
    hach.existsUnique_colorClass_ncard_eq_sub_one_of_isColorBounded (by decide) hbd heps
  obtain ⟨e₀, he₀_eq⟩ := Set.ncard_eq_one.mp hs₀_card
  have he₀_mem : e₀ ∈ colorClass M c s₀ := he₀_eq ▸ Set.mem_singleton e₀
  have he₀_sing : IsColorSingular M c e₀ := by
    refine ⟨he₀_mem.1, fun f hf hcf ↦ ?_⟩
    have hfe : f ∈ colorClass M c s₀ := ⟨hf, hcf.trans he₀_mem.2⟩
    rw [he₀_eq, mem_singleton_iff] at hfe
    exact hfe
  refine ⟨e₀, he₀_sing, fun e he ↦ ?_⟩
  have hnc : (colorClass M c (c e)).ncard = 1 := by
    rw [he.colorClass_eq_singleton, Set.ncard_singleton]
  have hce_eq : c e = s₀ := hs₀_uniq (c e) ⟨⟨e, he.1, rfl⟩, hnc⟩
  exact he₀_sing.eq_of_eq he.1 (hce_eq.trans he₀_mem.2.symm)

end ColorCardinality

end PaperLib.Matroid
