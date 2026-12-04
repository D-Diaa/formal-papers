module

public import PaperLib.Combinatorics.Additive.SumFree
public import PaperLib.ModelTheory.Classification.Distal
public import PaperLib.ModelTheory.Classification.Nip
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.ModelTheory.Definability
public import TauCeti.ModelTheory.Algebra.Group.Basic

import PaperLib.ModelTheory.LinearOrder.DenseOrder
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multipartite Strong Erdős–Hajnal Relations, Distal Theories, and Definable Groups

This module develops multipartite relation homogeneity (`Set.IsRelHomogeneous`), the finitary
multipartite strong Erdős–Hajnal property (`Set.HasStrongErdosHajnal`), theory-level distality of
first-order theories (`FirstOrder.Language.Theory.IsDistal`), parameter-definable groups in
first-order structures (`FirstOrder.Language.IsDefinableGroup`), and uniform product-free density
predicates and Stonestrom's distal product-free conjecture
(`Group.HasUniformMulFreeDensity`,
`FirstOrder.Language.DistalGroupUniformMulFreeConjecture`) under standard Lean axioms.

## Main declarations

- `Set.IsRelHomogeneous`, `Set.isRelHomogeneous_def`, `Set.isRelHomogeneous_iff`:
  homogeneity of an `ι`-partite relation `R : Set (∀ i, X i)` on a product box `∏ i, U i`.
- `Set.HasStrongErdosHajnal`, `Set.hasStrongErdosHajnal_def`, `Set.hasStrongErdosHajnal_iff`,
  `Set.HasStrongErdosHajnal.preimage_pi`, `Set.HasStrongErdosHajnal.reindex`,
  `Set.HasStrongErdosHajnal.preimage_piCongrLeft`:
  uniform polynomial-density homogeneous subboxes inside arbitrary finite vertex sets, together with
  pullback along coordinatewise injections and index equivalences.
- `Set.hasStrongErdosHajnal_of_isEmpty`, `Set.hasStrongErdosHajnal_of_unique`,
  `Set.hasStrongErdosHajnal_of_finite`, `Set.not_hasStrongErdosHajnal_natBitRel`:
  unconditional base cases for arity `0`, arity `1`, and finite ambient domains, contrasted with
  failure of the strong Erdős–Hajnal property for the binary bit-extraction relation on `ℕ`.
- `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.hasStrongErdosHajnal`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.hasStrongErdosHajnal_homogeneous`:
  bridge from weak distal cell decompositions of partitioned formulas to `Set.HasStrongErdosHajnal`.
- `FirstOrder.Language.Theory.IsDistal`, `FirstOrder.Language.isDistal_dlo`,
  `FirstOrder.Language.isDistal_completeTheory_rat_order`,
  `FirstOrder.Language.isDistal_completeTheory_real_order`,
  `FirstOrder.Language.isDistalIn_of_finite`,
  `FirstOrder.Language.isDistal_completeTheory_of_finite`,
  `FirstOrder.Language.not_isDistal_completeTheory_empty_int`:
  theory-level distality for dense linear orders without endpoints and finite structures, plus
  separation on infinite pure sets.
- `FirstOrder.Language.IsDefinableGroup`,
  `FirstOrder.Language.definable_range_of_definable_mulGraph`,
  `FirstOrder.Language.definable_tripleProdEq_of_definable_mulGraph`,
  `FirstOrder.Language.definable_tripleProdEq_of_isDefinableGroup`,
  `FirstOrder.Language.isDefinableGroup_self_of_structureOfGroup`,
  `FirstOrder.Language.isDefinableGroup_perm_fin_three`,
  `FirstOrder.Language.not_isDefinableGroup_of_finite_of_infinite`:
  parameter-definable groups, domain and 6-ary triple-product definability, and non-abelian and
  negative witnesses.
- `Group.HasUniformMulFreeDensity`, `Group.hasUniformMulFreeDensity_of_finite`,
  `FirstOrder.Language.DistalGroupUniformMulFreeConjecture`,
  `FirstOrder.Language.DistalGroupUniformMulFreeConjecture.hasUniformMulFreeDensity`:
  uniform linear-density product-free subsets in groups, unconditional finite-group case, and
  Stonestrom's conjecture for groups definable in distal structures.
-/

public section

universe u v w u₁

namespace Set

/-! ### 1. Multipartite Relation Homogeneity and the Strong Erdős–Hajnal Property -/

section MultipartiteHomogeneity

/-- An `ι`-partite relation `R : Set (∀ i, X i)` is homogeneous on a coordinatewise family of
subsets `U : ∀ i, Set (X i)` if the Cartesian box `Set.pi Set.univ U` is either contained in `R`
or disjoint from `R`. -/
def IsRelHomogeneous {ι : Type*} {X : ι → Type*} (R : Set (∀ i, X i))
    (U : ∀ i, Set (X i)) : Prop :=
  Set.pi Set.univ U ⊆ R ∨ Disjoint (Set.pi Set.univ U) R

/-- Definitional equality for `Set.IsRelHomogeneous`. -/
theorem isRelHomogeneous_def {ι : Type*} {X : ι → Type*} (R : Set (∀ i, X i))
    (U : ∀ i, Set (X i)) :
    IsRelHomogeneous R U = (Set.pi Set.univ U ⊆ R ∨ Disjoint (Set.pi Set.univ U) R) := by rfl

/-- Characterization of `Set.IsRelHomogeneous` in terms of subset inclusion or disjointness of the
product box `Set.pi Set.univ U`. -/
theorem isRelHomogeneous_iff_subset_or_disjoint {ι : Type*} {X : ι → Type*}
    {R : Set (∀ i, X i)} {U : ∀ i, Set (X i)} :
    IsRelHomogeneous R U ↔ Set.pi Set.univ U ⊆ R ∨ Disjoint (Set.pi Set.univ U) R := by rfl

/-- Pointwise characterization of `Set.IsRelHomogeneous`: either every tuple in `∏ i, U i` lies in
`R`, or every tuple in `∏ i, U i` lies outside `R`. -/
@[simp, grind =]
theorem isRelHomogeneous_iff {ι : Type*} {X : ι → Type*} {R : Set (∀ i, X i)}
    {U : ∀ i, Set (X i)} :
    IsRelHomogeneous R U ↔
      (∀ x, (∀ i, x i ∈ U i) → x ∈ R) ∨ (∀ x, (∀ i, x i ∈ U i) → x ∉ R) := by
  rw [IsRelHomogeneous, Set.disjoint_left]
  simp [Set.subset_def]

/-- Homogeneity of a multipartite relation is preserved under coordinatewise shrinking of the box
factors. -/
theorem IsRelHomogeneous.mono {ι : Type*} {X : ι → Type*} {R : Set (∀ i, X i)}
    {U V : ∀ i, Set (X i)} (hUV : ∀ i, U i ⊆ V i) (hV : IsRelHomogeneous R V) :
    IsRelHomogeneous R U := by
  rw [isRelHomogeneous_iff] at hV ⊢
  rcases hV with hpos | hneg
  · exact Or.inl fun x hx ↦ hpos x fun i ↦ hUV i (hx i)
  · exact Or.inr fun x hx ↦ hneg x fun i ↦ hUV i (hx i)

/-- Complementing an `ι`-partite relation preserves homogeneity on every product box. -/
theorem isRelHomogeneous_compl_iff {ι : Type*} {X : ι → Type*} {R : Set (∀ i, X i)}
    {U : ∀ i, Set (X i)} :
    IsRelHomogeneous Rᶜ U ↔ IsRelHomogeneous R U := by
  simp [or_comm]

/-- The empty relation is homogeneous on every product box. -/
theorem isRelHomogeneous_empty_rel {ι : Type*} {X : ι → Type*} (U : ∀ i, Set (X i)) :
    IsRelHomogeneous (∅ : Set (∀ i, X i)) U := by
  simp

/-- The universal relation is homogeneous on every product box. -/
theorem isRelHomogeneous_univ_rel {ι : Type*} {X : ι → Type*} (U : ∀ i, Set (X i)) :
    IsRelHomogeneous (Set.univ : Set (∀ i, X i)) U := by
  simp

/-- Any relation is homogeneous on a product box that has at least one empty coordinate factor. -/
theorem isRelHomogeneous_of_exists_eq_empty {ι : Type*} {X : ι → Type*}
    (R : Set (∀ i, X i)) {U : ∀ i, Set (X i)} (h : ∃ i, U i = ∅) :
    IsRelHomogeneous R U := by
  rcases h with ⟨i₀, hi₀⟩
  rw [isRelHomogeneous_iff]
  refine Or.inl fun x hx ↦ ?_
  have hmem := hx i₀
  rw [hi₀] at hmem
  exact False.elim hmem

/-- Any relation is homogeneous on a product box whose coordinate factors are all subsingletons. -/
theorem isRelHomogeneous_of_forall_subsingleton {ι : Type*} {X : ι → Type*}
    (R : Set (∀ i, X i)) {U : ∀ i, Set (X i)} (hU : ∀ i, (U i).Subsingleton) :
    IsRelHomogeneous R U := by
  rw [isRelHomogeneous_iff]
  by_cases h : ∃ x, (∀ i, x i ∈ U i) ∧ x ∈ R
  · rcases h with ⟨x₀, hx₀U, hx₀R⟩
    refine Or.inl fun x hx ↦ ?_
    have heq : x = x₀ := funext fun i ↦ hU i (hx i) (hx₀U i)
    exact heq ▸ hx₀R
  · push Not at h
    exact Or.inr h

/-- An `ι`-partite relation `R : Set (∀ i, X i)` satisfies the strong Erdős–Hajnal property if
there exists a uniform density constant `δ ∈ (0, 1)` such that every family of finite vertex sets
`W : ∀ i, Finset (X i)` contains subsets `U i ⊆ W i` of cardinality `#(U i) ≥ δ * #(W i)` on whose
Cartesian product `R` is homogeneous. -/
def HasStrongErdosHajnal {ι : Type*} {X : ι → Type*} (R : Set (∀ i, X i)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ W : ∀ i, Finset (X i), ∃ U : ∀ i, Finset (X i),
      (∀ i, U i ⊆ W i) ∧
      (∀ i, δ * ((W i).card : ℝ) ≤ ((U i).card : ℝ)) ∧
      IsRelHomogeneous R (fun i ↦ (U i : Set (X i)))

/-- Definitional equality for `Set.HasStrongErdosHajnal`. -/
theorem hasStrongErdosHajnal_def {ι : Type*} {X : ι → Type*} (R : Set (∀ i, X i)) :
    HasStrongErdosHajnal R =
      (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ W : ∀ i, Finset (X i), ∃ U : ∀ i, Finset (X i),
          (∀ i, U i ⊆ W i) ∧
          (∀ i, δ * ((W i).card : ℝ) ≤ ((U i).card : ℝ)) ∧
          IsRelHomogeneous R (fun i ↦ (U i : Set (X i)))) := by rfl

/-- Characterization of `Set.HasStrongErdosHajnal` in terms of `Set.IsRelHomogeneous`. -/
theorem hasStrongErdosHajnal_iff_isRelHomogeneous {ι : Type*} {X : ι → Type*}
    {R : Set (∀ i, X i)} :
    HasStrongErdosHajnal R ↔
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ W : ∀ i, Finset (X i), ∃ U : ∀ i, Finset (X i),
          (∀ i, U i ⊆ W i) ∧
          (∀ i, δ * ((W i).card : ℝ) ≤ ((U i).card : ℝ)) ∧
          IsRelHomogeneous R (fun i ↦ (U i : Set (X i))) := by rfl

/-- Unfolded pointwise characterization of `Set.HasStrongErdosHajnal`. -/
@[simp, grind =]
theorem hasStrongErdosHajnal_iff {ι : Type*} {X : ι → Type*} {R : Set (∀ i, X i)} :
    HasStrongErdosHajnal R ↔
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ W : ∀ i, Finset (X i), ∃ U : ∀ i, Finset (X i),
          (∀ i, U i ⊆ W i) ∧
          (∀ i, δ * ((W i).card : ℝ) ≤ ((U i).card : ℝ)) ∧
          ((∀ x, (∀ i, x i ∈ U i) → x ∈ R) ∨ (∀ x, (∀ i, x i ∈ U i) → x ∉ R)) := by
  simp [HasStrongErdosHajnal]

/-- The strong Erdős–Hajnal property is invariant under taking the complement of a relation. -/
theorem hasStrongErdosHajnal_compl_iff {ι : Type*} {X : ι → Type*} {R : Set (∀ i, X i)} :
    HasStrongErdosHajnal Rᶜ ↔ HasStrongErdosHajnal R := by
  simp only [hasStrongErdosHajnal_iff_isRelHomogeneous, isRelHomogeneous_compl_iff]

/-- The empty `ι`-partite relation satisfies the strong Erdős–Hajnal property. -/
theorem hasStrongErdosHajnal_empty {ι : Type*} {X : ι → Type*} :
    HasStrongErdosHajnal (∅ : Set (∀ i, X i)) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun W ↦ ⟨W, fun _ ↦ Subset.rfl, fun i ↦ ?_, ?_⟩⟩
  · have h0 : (0 : ℝ) ≤ ((W i).card : ℝ) := Nat.cast_nonneg _
    linarith
  · exact isRelHomogeneous_empty_rel _

/-- The universal `ι`-partite relation satisfies the strong Erdős–Hajnal property. -/
theorem hasStrongErdosHajnal_univ {ι : Type*} {X : ι → Type*} :
    HasStrongErdosHajnal (Set.univ : Set (∀ i, X i)) := by
  rw [← compl_empty, hasStrongErdosHajnal_compl_iff]
  exact hasStrongErdosHajnal_empty

/-- Pulling back an `ι`-partite relation along coordinatewise injections preserves the strong
Erdős–Hajnal property with the same density constant. -/
theorem HasStrongErdosHajnal.preimage_pi {ι : Type*} {X Y : ι → Type*} {R : Set (∀ i, X i)}
    (f : ∀ i, Y i → X i) (hf : ∀ i, Function.Injective (f i)) (hR : HasStrongErdosHajnal R) :
    HasStrongErdosHajnal ((fun y i ↦ f i (y i)) ⁻¹' R) := by
  classical
  rcases hR with ⟨δ, hδ0, hδ1, hEH⟩
  refine ⟨δ, hδ0, hδ1, fun W ↦ ?_⟩
  obtain ⟨U', hU'sub, hU'card, hU'hom⟩ := hEH (fun i ↦ (W i).image (f i))
  let U : ∀ i, Finset (Y i) := fun i ↦ (W i).filter (fun y ↦ f i y ∈ U' i)
  have himg : ∀ i, (U i).image (f i) = U' i := by
    intro i
    ext x
    simp only [U, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hyU'⟩, rfl⟩
      exact hyU'
    · intro hxU'
      have hxW : x ∈ (W i).image (f i) := hU'sub i hxU'
      rcases Finset.mem_image.mp hxW with ⟨y, hyW, rfl⟩
      exact ⟨y, ⟨hyW, hxU'⟩, rfl⟩
  refine ⟨U, fun i ↦ Finset.filter_subset _ (W i), fun i ↦ ?_, ?_⟩
  · have hWcard : ((W i).image (f i)).card = (W i).card :=
      Finset.card_image_of_injective (W i) (hf i)
    have hUcard : (U' i).card = (U i).card := by
      rw [← himg i, Finset.card_image_of_injective (U i) (hf i)]
    simpa [hWcard, hUcard] using hU'card i
  · rw [isRelHomogeneous_iff] at hU'hom ⊢
    rcases hU'hom with hpos | hneg
    · refine Or.inl fun y hy ↦ hpos (fun i ↦ f i (y i)) fun i ↦ ?_
      exact (Finset.mem_filter.mp (hy i)).2
    · refine Or.inr fun y hy ↦ hneg (fun i ↦ f i (y i)) fun i ↦ ?_
      exact (Finset.mem_filter.mp (hy i)).2

private lemma eqRec_finset_subset {κ : Type*} {Y : κ → Type*} {k₁ k₂ : κ} (h : k₁ = k₂)
    {s : Finset (Y k₁)} {t : Finset (Y k₂)} (hs : s ⊆ h.symm ▸ t) : (h ▸ s) ⊆ t := by
  subst h
  exact hs

private lemma eqRec_symm_apply {κ : Type*} {Y : κ → Type*} (W : ∀ k, Finset (Y k))
    {k₁ k₂ : κ} (h : k₁ = k₂) : (h.symm ▸ W k₂ : Finset (Y k₁)) = W k₁ := by
  subst h
  rfl

private lemma eqRec_finset_card {κ : Type*} {Y : κ → Type*} {k₁ k₂ : κ} (h : k₁ = k₂)
    (s : Finset (Y k₁)) : (h ▸ s).card = s.card := by
  subst h
  rfl

private lemma card_congr_idx {κ : Type*} {Y : κ → Type*} (W : ∀ k, Finset (Y k))
    {k₁ k₂ : κ} (h : k₁ = k₂) : (W k₁).card = (W k₂).card := by
  subst h
  rfl

private lemma mem_congr_symm {ι κ : Type*} {Y : κ → Type*} (g : ι → κ)
    (U' : ∀ i, Finset (Y (g i))) (y : ∀ k, Y k) {i₁ i₂ : ι} (hi : i₁ = i₂)
    (hh : g i₁ = g i₂) (hy : y (g i₂) ∈ (hh ▸ U' i₁ : Finset (Y (g i₂)))) :
    y (g i₂) ∈ U' i₂ := by
  subst hi
  obtain rfl : hh = rfl := Subsingleton.elim _ _
  exact hy

private lemma eqRec_injective {α : Type*} {P : α → Type*} {a₁ a₂ : α} (h : a₁ = a₂) :
    Function.Injective (fun x : P a₁ ↦ (h ▸ x : P a₂)) := by
  subst h
  exact Function.injective_id

/-- Reindexing the coordinate sort of a multipartite relation along an equivalence `e : κ ≃ ι`
preserves the strong Erdős–Hajnal property. -/
theorem HasStrongErdosHajnal.reindex {ι κ : Type*} {Y : κ → Type*} (e : κ ≃ ι)
    {R : Set (∀ i, Y (e.symm i))} (hR : HasStrongErdosHajnal R) :
    HasStrongErdosHajnal ((fun (y : ∀ k, Y k) i ↦ y (e.symm i)) ⁻¹' R) := by
  rcases hR with ⟨δ, hδ0, hδ1, hEH⟩
  refine ⟨δ, hδ0, hδ1, fun W ↦ ?_⟩
  obtain ⟨U', hU'sub, hU'card, hU'hom⟩ := hEH (fun i ↦ W (e.symm i))
  let U : ∀ k : κ, Finset (Y k) := fun k ↦ e.symm_apply_apply k ▸ U' (e k)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro k
    refine eqRec_finset_subset (e.symm_apply_apply k) ?_
    rw [eqRec_symm_apply W (e.symm_apply_apply k)]
    exact hU'sub (e k)
  · intro k
    have hcardU : (U k).card = (U' (e k)).card := eqRec_finset_card (e.symm_apply_apply k) _
    have hcardW : (W (e.symm (e k))).card = (W k).card :=
      card_congr_idx W (e.symm_apply_apply k)
    simpa [hcardU, hcardW] using hU'card (e k)
  · rw [isRelHomogeneous_iff] at hU'hom ⊢
    have hmem : ∀ (y : ∀ k, Y k), (∀ k, y k ∈ U k) → ∀ i, y (e.symm i) ∈ U' i := fun y hy i ↦
      mem_congr_symm e.symm U' y (e.apply_symm_apply i) (e.symm_apply_apply (e.symm i))
        (hy (e.symm i))
    rcases hU'hom with hpos | hneg
    · exact Or.inl fun y hy ↦ hpos (fun i ↦ y (e.symm i)) (hmem y hy)
    · exact Or.inr fun y hy ↦ hneg (fun i ↦ y (e.symm i)) (hmem y hy)

/-- Pulling back a dependent `ι`-partite relation along `Equiv.piCongrLeft X e` preserves the
strong Erdős–Hajnal property. -/
theorem HasStrongErdosHajnal.preimage_piCongrLeft {ι κ : Type*} {X : ι → Type*}
    (e : κ ≃ ι) {R : Set (∀ i, X i)} (hR : HasStrongErdosHajnal R) :
    HasStrongErdosHajnal (Equiv.piCongrLeft X e ⁻¹' R) := by
  let f : ∀ i : ι, X (e (e.symm i)) → X i := fun i x ↦ e.apply_symm_apply i ▸ x
  have hf : ∀ i, Function.Injective (f i) := fun i ↦ eqRec_injective (e.apply_symm_apply i)
  have h1 := HasStrongErdosHajnal.reindex (Y := fun k ↦ X (e k)) e
    (HasStrongErdosHajnal.preimage_pi f hf hR)
  have heq : ((fun (y : ∀ k, X (e k)) i ↦ y (e.symm i)) ⁻¹'
      ((fun z i ↦ f i (z i)) ⁻¹' R)) = (Equiv.piCongrLeft X e ⁻¹' R) := by
    ext y
    simp only [mem_preimage]
    have hfun : (fun i ↦ f i (y (e.symm i))) = Equiv.piCongrLeft X e y := by
      funext i
      rw [Equiv.piCongrLeft_apply]
    rw [hfun]
  rwa [heq] at h1

/-- Base case of the strong Erdős–Hajnal property on an empty coordinate index type (e.g.
`Fin 0`). -/
theorem hasStrongErdosHajnal_of_isEmpty {ι : Type*} [IsEmpty ι] {X : ι → Type*}
    (R : Set (∀ i, X i)) : HasStrongErdosHajnal R := by
  refine ⟨1 / 2, by norm_num, by norm_num,
    fun W ↦ ⟨W, fun i ↦ IsEmpty.elim ‹IsEmpty ι› i,
      fun i ↦ IsEmpty.elim ‹IsEmpty ι› i, ?_⟩⟩
  exact isRelHomogeneous_of_forall_subsingleton R fun i ↦ IsEmpty.elim ‹IsEmpty ι› i

/-- Base case of the strong Erdős–Hajnal property on a unique coordinate index type (e.g. `Fin 1`
or `Unit`): splitting the single vertex set according to membership in `R` yields a homogeneous
subset of density at least `1 / 2`. -/
theorem hasStrongErdosHajnal_of_unique {ι : Type*} [Unique ι] {X : ι → Type*}
    (R : Set (∀ i, X i)) : HasStrongErdosHajnal R := by
  classical
  refine ⟨1 / 2, by norm_num, by norm_num, fun W ↦ ?_⟩
  let mkPt : X default → ∀ i, X i := fun a i ↦ (Unique.eq_default i).symm ▸ a
  have hmkPt : ∀ x : ∀ i, X i, mkPt (x default) = x := by
    intro x
    funext i
    obtain rfl := Unique.eq_default i
    rfl
  let Wpos : Finset (X default) := (W default).filter (fun a ↦ mkPt a ∈ R)
  let Wneg : Finset (X default) := W default \ Wpos
  have hsub_pos : Wpos ⊆ W default := Finset.filter_subset _ _
  have hcard_neg : Wneg.card = (W default).card - Wpos.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_pos]
  have hpos_le : Wpos.card ≤ (W default).card := Finset.card_le_card hsub_pos
  by_cases hle : (W default).card ≤ 2 * Wpos.card
  · let U : ∀ i, Finset (X i) := fun i ↦ (Unique.eq_default i).symm ▸ Wpos
    refine ⟨U, ?_, ?_, ?_⟩
    · intro i
      obtain rfl := Unique.eq_default i
      exact hsub_pos
    · intro i
      obtain rfl := Unique.eq_default i
      have hcast : ((W default).card : ℝ) ≤ 2 * (Wpos.card : ℝ) := by exact_mod_cast hle
      change (1 / 2 : ℝ) * ((W default).card : ℝ) ≤ (Wpos.card : ℝ)
      linarith
    · rw [isRelHomogeneous_iff]
      refine Or.inl fun x hx ↦ ?_
      have hx0 : x default ∈ Wpos := hx default
      have hmem := (Finset.mem_filter.mp hx0).2
      rwa [hmkPt x] at hmem
  · have hneg_le : (W default).card ≤ 2 * Wneg.card := by omega
    let U : ∀ i, Finset (X i) := fun i ↦ (Unique.eq_default i).symm ▸ Wneg
    refine ⟨U, ?_, ?_, ?_⟩
    · intro i
      obtain rfl := Unique.eq_default i
      exact Finset.sdiff_subset
    · intro i
      obtain rfl := Unique.eq_default i
      have hcast : ((W default).card : ℝ) ≤ 2 * (Wneg.card : ℝ) := by exact_mod_cast hneg_le
      change (1 / 2 : ℝ) * ((W default).card : ℝ) ≤ (Wneg.card : ℝ)
      linarith
    · rw [isRelHomogeneous_iff]
      refine Or.inr fun x hx ↦ ?_
      have hx0 : x default ∈ Wneg := hx default
      rcases Finset.mem_sdiff.mp hx0 with ⟨hxW, hxnot⟩
      have hmem : mkPt (x default) ∉ R := fun hR ↦ hxnot (Finset.mem_filter.mpr ⟨hxW, hR⟩)
      rwa [hmkPt x] at hmem

/-- Base case of the strong Erdős–Hajnal property when the index type `ι` and all ambient vertex
domains `X i` are finite: choosing singletons inside nonempty vertex sets yields a subsingleton
box of uniform positive density. -/
theorem hasStrongErdosHajnal_of_finite {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, Finite (X i)] (R : Set (∀ i, X i)) : HasStrongErdosHajnal R := by
  classical
  cases nonempty_fintype ι
  let B : ℕ := Finset.univ.sup (fun i : ι ↦ Nat.card (X i))
  let δ : ℝ := 1 / (2 * ((B : ℝ) + 1))
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hdenom : (2 : ℝ) ≤ 2 * ((B : ℝ) + 1) := by linarith
  have hδ0 : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨δ, hδ0, hδ1, fun W ↦ ?_⟩
  by_cases hemp : ∃ i, W i = ∅
  · refine ⟨W, fun _ ↦ Subset.rfl, fun i ↦ ?_, ?_⟩
    · have hW0 : (0 : ℝ) ≤ ((W i).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rcases hemp with ⟨i₀, hi₀⟩
      exact isRelHomogeneous_of_exists_eq_empty R ⟨i₀, Finset.coe_eq_empty.mpr hi₀⟩
  · push Not at hemp
    let U : ∀ i, Finset (X i) := fun i ↦ {(hemp i).choose}
    refine ⟨U, fun i ↦ Finset.singleton_subset_iff.mpr (hemp i).choose_spec, fun i ↦ ?_, ?_⟩
    · cases nonempty_fintype (X i)
      have hW_le_nat : (W i).card ≤ Nat.card (X i) := by
        rw [Nat.card_eq_fintype_card]
        exact Finset.card_le_univ (W i)
      have hnat_le_B : Nat.card (X i) ≤ B :=
        Finset.le_sup (f := fun i : ι ↦ Nat.card (X i)) (Finset.mem_univ i)
      have hW_le_B : ((W i).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans hW_le_nat hnat_le_B
      have hδB : δ * (B : ℝ) ≤ 1 := by
        dsimp [δ]
        rw [one_div_mul_eq_div, div_le_one (by linarith)]
        linarith
      have hU1 : ((U i).card : ℝ) = 1 := by simp [U]
      rw [hU1]
      exact le_trans (mul_le_mul_of_nonneg_left hW_le_B (le_of_lt hδ0)) hδB
    · refine isRelHomogeneous_of_forall_subsingleton R fun i ↦ ?_
      simp [U]

private lemma eq_of_div_two_pow_mod_two_eq :
    ∀ {m y₁ y₂ : ℕ}, y₁ < 2 ^ m → y₂ < 2 ^ m →
      (∀ j < m, (y₁ / 2 ^ j) % 2 = (y₂ / 2 ^ j) % 2) → y₁ = y₂
  | 0, y₁, y₂, hy₁, hy₂, _ => by
    simp only [pow_zero] at hy₁ hy₂
    omega
  | m + 1, y₁, y₂, hy₁, hy₂, h => by
    have h0 : y₁ % 2 = y₂ % 2 := by
      simpa using h 0 (Nat.zero_lt_succ m)
    have hy₁' : y₁ / 2 < 2 ^ m := by
      rw [pow_succ'] at hy₁
      omega
    have hy₂' : y₂ / 2 < 2 ^ m := by
      rw [pow_succ'] at hy₂
      omega
    have hrec : y₁ / 2 = y₂ / 2 :=
      eq_of_div_two_pow_mod_two_eq hy₁' hy₂' fun j hj ↦ by
        have hj' := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj'
    omega

/-- Negative sharpness theorem: the binary bit-extraction relation
`{(x, y) ∈ ℕ × ℕ | (y / 2 ^ x) % 2 = 1}` fails `Set.HasStrongErdosHajnal`. -/
theorem not_hasStrongErdosHajnal_natBitRel :
    ¬ Set.HasStrongErdosHajnal {p : Fin 2 → ℕ | (p 1 / 2 ^ p 0) % 2 = 1} := by
  intro ⟨δ, hδ0, _, hEH⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let k₀ : ℕ := N + 1
  have hk₀_gt : 1 / δ < ((2 ^ k₀ : ℕ) : ℝ) := by
    have hlt_nat : N < 2 ^ k₀ := lt_trans (Nat.lt_succ_self N) k₀.lt_two_pow_self
    exact lt_trans hN (by exact_mod_cast hlt_nat)
  have hδ_pow : 1 < δ * ((2 ^ k₀ : ℕ) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hk₀_gt hδ0
    rwa [mul_one_div_cancel (ne_of_gt hδ0)] at hmul
  obtain ⟨m, hm⟩ := exists_nat_gt ((k₀ : ℝ) / δ)
  have hk₀_lt_δm : (k₀ : ℝ) < δ * (m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hm hδ0
    rwa [mul_div_cancel₀ _ (ne_of_gt hδ0)] at hmul
  let W : Fin 2 → Finset ℕ := ![Finset.range m, Finset.range (2 ^ m)]
  obtain ⟨U, hUsub, hUcard, hUhom⟩ := hEH W
  have hU0_sub : U 0 ⊆ Finset.range m := hUsub 0
  have hU1_sub : U 1 ⊆ Finset.range (2 ^ m) := hUsub 1
  let k : ℕ := (U 0).card
  have hk_le_m : k ≤ m := by
    simpa using Finset.card_le_card hU0_sub
  have hk₀_le_k : k₀ ≤ k := by
    have h0 : δ * (m : ℝ) ≤ (k : ℝ) := by simpa [W, k] using hUcard 0
    have hlt : (k₀ : ℝ) < (k : ℝ) := lt_of_lt_of_le hk₀_lt_δm h0
    exact le_of_lt (by exact_mod_cast hlt)
  let S : Finset ℕ := Finset.range m \ U 0
  have hScard : S.card = m - k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU0_sub, Finset.card_range]
  let f : ℕ → (S → Bool) := fun y i ↦ decide ((y / 2 ^ i.1) % 2 = 1)
  have hinj : Set.InjOn f (U 1 : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hfy
    have hy₁_lt : y₁ < 2 ^ m := Finset.mem_range.mp (hU1_sub hy₁)
    have hy₂_lt : y₂ < 2 ^ m := Finset.mem_range.mp (hU1_sub hy₂)
    refine eq_of_div_two_pow_mod_two_eq hy₁_lt hy₂_lt fun j hj ↦ ?_
    by_cases hjU0 : j ∈ U 0
    · rw [isRelHomogeneous_iff] at hUhom
      have hp₁ : ∀ i : Fin 2, (![j, y₁] : Fin 2 → ℕ) i ∈ U i := by
        intro i; fin_cases i <;> assumption
      have hp₂ : ∀ i : Fin 2, (![j, y₂] : Fin 2 → ℕ) i ∈ U i := by
        intro i; fin_cases i <;> assumption
      rcases hUhom with hpos | hneg
      · have h₁ : (y₁ / 2 ^ j) % 2 = 1 := hpos ![j, y₁] hp₁
        have h₂ : (y₂ / 2 ^ j) % 2 = 1 := hpos ![j, y₂] hp₂
        omega
      · have h₁ : (y₁ / 2 ^ j) % 2 ≠ 1 := hneg ![j, y₁] hp₁
        have h₂ : (y₂ / 2 ^ j) % 2 ≠ 1 := hneg ![j, y₂] hp₂
        omega
    · have hjS : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, hjU0⟩
      have hbit := congrFun hfy ⟨j, hjS⟩
      simp only [f, decide_eq_decide] at hbit
      omega
  have hU1_le : (U 1).card ≤ 2 ^ (m - k) := by
    have h1 : (U 1).card ≤ (Finset.univ : Finset (S → Bool)).card :=
      Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Fintype.card_fun, Fintype.card_coe, hScard] using h1
  have hU1_real : δ * ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ (m - k) : ℕ) : ℝ) := by
    have h1 : δ * ((2 ^ m : ℕ) : ℝ) ≤ ((U 1).card : ℝ) := by simpa [W] using hUcard 1
    exact le_trans h1 (by exact_mod_cast hU1_le)
  have hpow_split : (2 ^ m : ℕ) = 2 ^ (m - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le_m]
  have hδ_le_one : δ * ((2 ^ k : ℕ) : ℝ) ≤ 1 := by
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hU1_real (le_of_lt h2k_pos)
    have hrhs : ((2 ^ (m - k) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hpow_split.symm
    rw [hrhs] at hmul
    nlinarith
  have hpow_mono : ((2 ^ k₀ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk₀_le_k
  have hδ_mono : δ * ((2 ^ k₀ : ℕ) : ℝ) ≤ δ * ((2 ^ k : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hpow_mono (le_of_lt hδ0)
  linarith

end MultipartiteHomogeneity

end Set

namespace FirstOrder.Language

/-! ### 2. Weak Distal Cell Bridge, Theory-Level Distality, and Definable Groups -/

section WeakDistalBridge

/-- Any partitioned formula `φ : L.Formula (α ⊕ β)` admitting a weak distal cell decomposition in
`M` defines a binary relation satisfying `Set.HasStrongErdosHajnal`. -/
theorem Formula.AdmitsWeakDistalDecompIn.hasStrongErdosHajnal {L : Language.{u, v}}
    {α β : Type u₁} {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.AdmitsWeakDistalDecompIn M) :
    Set.HasStrongErdosHajnal
      {p : ∀ i : Fin 2, Fin.cases (α → M) (fun _ ↦ β → M) i |
        φ.Realize (Sum.elim (p 0) (p 1))} := by
  obtain ⟨δ, hδ0, hδ4, hEH⟩ := hφ.exists_strong_erdos_hajnal
  have hδ1 : δ < 1 := by linarith
  refine ⟨δ, hδ0, hδ1, fun W ↦ ?_⟩
  by_cases hW0 : W 0 = ∅
  · refine ⟨W, fun _ ↦ Finset.Subset.rfl, fun i ↦ ?_,
      Set.isRelHomogeneous_of_exists_eq_empty _ ⟨0, Finset.coe_eq_empty.mpr hW0⟩⟩
    have h0 : (0 : ℝ) ≤ ((W i).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · by_cases hW1 : W 1 = ∅
    · refine ⟨W, fun _ ↦ Finset.Subset.rfl, fun i ↦ ?_,
        Set.isRelHomogeneous_of_exists_eq_empty _ ⟨1, Finset.coe_eq_empty.mpr hW1⟩⟩
      have h0 : (0 : ℝ) ≤ ((W i).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hA : (W 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hW0
      have hB : (W 1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hW1
      obtain ⟨A', B', hA'sub, hB'sub, _, _, hA'card, hB'card, hhom⟩ := hEH (W 0) hA (W 1) hB
      let U : ∀ i : Fin 2, Finset (Fin.cases (α → M) (fun _ ↦ β → M) i) :=
        Fin.cases A' (fun _ ↦ B')
      refine ⟨U, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hA'sub
        · exact hB'sub
      · intro i
        fin_cases i
        · exact hA'card
        · exact hB'card
      · rw [Set.isRelHomogeneous_iff]
        rcases hhom with hpos | hneg
        · exact Or.inl fun x hx ↦ hpos (x 0) (hx 0) (x 1) (hx 1)
        · exact Or.inr fun x hx ↦ hneg (x 0) (hx 0) (x 1) (hx 1)

/-- Homogeneous-sort specialization of `Formula.AdmitsWeakDistalDecompIn.hasStrongErdosHajnal` for
formulas `φ : L.Formula (α ⊕ α)`. -/
theorem Formula.AdmitsWeakDistalDecompIn.hasStrongErdosHajnal_homogeneous {L : Language.{u, v}}
    {α : Type u₁} {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M]
    (hφ : φ.AdmitsWeakDistalDecompIn M) :
    Set.HasStrongErdosHajnal {p : Fin 2 → (α → M) | φ.Realize (Sum.elim (p 0) (p 1))} := by
  let f : ∀ i : Fin 2, (α → M) → Fin.cases (α → M) (fun _ ↦ α → M) i :=
    Fin.cases id (fun _ ↦ id)
  have hf : ∀ i : Fin 2, Function.Injective (f i) := by
    intro i
    fin_cases i <;> exact Function.injective_id
  have h1 := hφ.hasStrongErdosHajnal.preimage_pi f hf
  have heq : ((fun (y : Fin 2 → α → M) i ↦ f i (y i)) ⁻¹'
      {p : ∀ i : Fin 2, Fin.cases (α → M) (fun _ ↦ α → M) i |
        φ.Realize (Sum.elim (p 0) (p 1))}) =
      {p : Fin 2 → (α → M) | φ.Realize (Sum.elim (p 0) (p 1))} := rfl
  rwa [heq] at h1

end WeakDistalBridge

section DistalTheories

/-- A first-order `L`-theory `T` is distal if every nonempty `L`-structure `N : Type (max u v)`
modeling `T` satisfies Simon's indiscernible cut-extension property `L.IsDistalIn N`. -/
def Theory.IsDistal {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → L.IsDistalIn N

/-- Definitional equality for `FirstOrder.Language.Theory.IsDistal`. -/
theorem Theory.isDistal_def {L : Language.{u, v}} (T : L.Theory) :
    T.IsDistal =
      (∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → L.IsDistalIn N) := by rfl

/-- Characterization of `FirstOrder.Language.Theory.IsDistal`. -/
@[simp, grind =]
theorem Theory.isDistal_iff {L : Language.{u, v}} {T : L.Theory} :
    T.IsDistal ↔
      ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → L.IsDistalIn N := by rfl

/-- Extending a distal theory by additional axioms preserves distality. -/
theorem Theory.IsDistal.mono {L : Language.{u, v}} {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂)
    (hT₁ : T₁.IsDistal) : T₂.IsDistal := by
  intro N _ _ hN
  exact hT₁ N (Theory.Model.mono hN hsub)

/-- The theory `Language.order.dlo` of dense linear orders without endpoints is distal. -/
theorem isDistal_dlo : Language.order.dlo.IsDistal := by
  classical
  intro N _ _ hN
  have : N ⊨ Language.order.dlo := hN
  let instLO : LinearOrder N := Language.order.linearOrderOfModels N
  have instOrd : @Language.OrderedStructure Language.order N _ instLO.toLE _ :=
    ⟨fun x ↦ by
      change Language.Structure.RelMap leSymb x ↔ Language.Structure.RelMap leSymb ![x 0, x 1]
      have hx : x = ![x 0, x 1] := by
        ext i
        fin_cases i <;> rfl
      conv_lhs => rw [hx]⟩
  refine isDistalIn_of_forall_admitsWeakDistalDecompIn fun k m φ ↦ ?_
  let φ_qf : Language.order.Formula (Fin k ⊕ Fin m) := dlo.effectiveQE.elimFormula φ
  have hqf : φ_qf.IsQF := dlo.effectiveQE.isQF_elimFormula dlo.isSound_effectiveQE φ
  have hcell_qf : φ_qf.AdmitsWeakDistalDecompIn N :=
    @Formula.admitsWeakDistalDecompIn_of_isQF_order _ _ N instLO _ instOrd φ_qf hqf
  have hequiv : φ ⇔[Language.order.dlo] φ_qf :=
    dlo.effectiveQE.iff_elimFormula dlo.isSound_effectiveQE φ
  refine hcell_qf.congr fun a b ↦ ?_
  exact (hequiv.realize_bd_iff (M := N) (v := Sum.elim a b) (xs := default)).symm

/-- The complete theory of `(ℚ, ≤)` in `Language.order` is distal. -/
theorem isDistal_completeTheory_rat_order :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    (Language.order.completeTheory ℚ).IsDistal := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have hsub : Language.order.dlo ⊆ Language.order.completeTheory ℚ :=
    fun φ hφ ↦ Rat.model_dlo_order.realize_of_mem φ hφ
  exact isDistal_dlo.mono hsub

/-- The complete theory of `(ℝ, ≤)` in `Language.order` is distal. -/
theorem isDistal_completeTheory_real_order :
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    (Language.order.completeTheory ℝ).IsDistal := by
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  have hsub : Language.order.dlo ⊆ Language.order.completeTheory ℝ :=
    fun φ hφ ↦ Real.model_dlo_order.realize_of_mem φ hφ
  exact isDistal_dlo.mono hsub

/-- Every finite `L`-structure `M` satisfies `L.IsDistalIn M`, since every `∅`-indiscernible
sequence indexed by an infinite cut-sum into `Fin m → M` is constant. -/
theorem isDistalIn_of_finite {L : Language.{u, v}} (M : Type w) [L.Structure M] [Finite M] :
    L.IsDistalIn M := by
  rw [isDistalIn_iff]
  intro m I₁ I₂ _ _ _ _ _ _ A a ha₀ _
  have : Infinite I₁ := NoMaxOrder.infinite
  have hinj_cut : Function.Injective
      (fun i₁ : I₁ ↦ (toLex (Sum.inl (toLex (Sum.inl i₁))) : (I₁ ⊕ₗ Unit) ⊕ₗ I₂)) := by
    intro x y hxy
    simpa using hxy
  have : Infinite ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) := Infinite.of_injective _ hinj_cut
  rcases ha₀.const_or_injective with hconst | hinj
  · let c₀ : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inr ())))
    have ha_eq : a = fun _ ↦ a c₀ := funext fun x ↦ hconst x c₀
    rw [ha_eq]
    exact IsIndiscernibleSeq.const L A _ (a c₀)
  · exfalso
    have : Finite ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) := Finite.of_injective a hinj
    exact not_finite ((I₁ ⊕ₗ Unit) ⊕ₗ I₂)

private noncomputable def cardAtMostSentence (L : Language.{u, v}) (n : ℕ) : L.Sentence :=
  (BoundedFormula.iSup fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} ↦
    ((&p.1.1 : L.Term (Empty ⊕ Fin (n + 1))).bdEqual (&p.1.2))).alls

private lemma realize_cardAtMostSentence_of_card_le {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Fintype M] {n : ℕ} (hn : Fintype.card M ≤ n) :
    M ⊨ cardAtMostSentence L n := by
  rw [Sentence.Realize, cardAtMostSentence, BoundedFormula.realize_alls]
  intro xs
  rw [BoundedFormula.realize_iSup]
  have hlt : Fintype.card M < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hxs⟩ := Fintype.exists_ne_map_eq_of_card_lt xs hlt
  refine ⟨⟨(i, j), hij⟩, ?_⟩
  simpa using hxs

private lemma finite_of_realize_cardAtMostSentence {L : Language.{u, v}} {N : Type w}
    [L.Structure N] {n : ℕ} (hN : N ⊨ cardAtMostSentence L n) : Finite N := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  rw [Sentence.Realize, cardAtMostSentence, BoundedFormula.realize_alls] at hN
  let e := Infinite.natEmbedding N
  have hreal := hN (fun i : Fin (n + 1) ↦ e i.1)
  rw [BoundedFormula.realize_iSup] at hreal
  rcases hreal with ⟨⟨⟨i, j⟩, hij⟩, heq⟩
  simp only [BoundedFormula.realize_bdEqual] at heq
  exact hij (Fin.ext (e.injective heq))

/-- For any finite `L`-structure `M`, the complete theory `L.completeTheory M` is distal. -/
theorem isDistal_completeTheory_of_finite {L : Language.{u, v}} (M : Type w) [L.Structure M]
    [Finite M] : (L.completeTheory M).IsDistal := by
  classical
  cases nonempty_fintype M
  intro N _ _ hN
  have hmem : cardAtMostSentence L (Fintype.card M) ∈ L.completeTheory M :=
    realize_cardAtMostSentence_of_card_le le_rfl
  have hN_card : N ⊨ cardAtMostSentence L (Fintype.card M) :=
    hN.realize_of_mem _ hmem
  have : Finite N := finite_of_realize_cardAtMostSentence hN_card
  exact isDistalIn_of_finite N

/-- Negative witness: the complete theory of the infinite pure set `(ℤ, ∅)` is not distal. -/
theorem not_isDistal_completeTheory_empty_int :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ¬ (Language.empty.completeTheory ℤ).IsDistal := by
  dsimp only
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  intro hdist
  have hmodel : ℤ ⊨ Language.empty.completeTheory ℤ := ⟨fun _ hφ ↦ hφ⟩
  exact not_isDistalIn_empty_int (hdist ℤ hmodel)

end DistalTheories

section DefinableGroups

/-- A group `G` is definable (with parameters) in an `L`-structure `M` if `G` embeds into
`Fin d → M` for some arity `d : ℕ` such that the graph of multiplication on the image of `G` is
`Set.univ`-definable in `M`. -/
def IsDefinableGroup (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (G : Type*) [Group G] : Prop :=
  ∃ (d : ℕ) (emb : G → Fin d → M),
    Function.Injective emb ∧
    (Set.univ : Set M).Definable L
      {v : Fin 3 × Fin d → M |
        ∃ x y : G, (fun j ↦ v (0, j)) = emb x ∧
          (fun j ↦ v (1, j)) = emb y ∧ (fun j ↦ v (2, j)) = emb (x * y)}

/-- Definitional equality for `FirstOrder.Language.IsDefinableGroup`. -/
theorem isDefinableGroup_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (G : Type*) [Group G] :
    L.IsDefinableGroup M G =
      (∃ (d : ℕ) (emb : G → Fin d → M),
        Function.Injective emb ∧
        (Set.univ : Set M).Definable L
          {v : Fin 3 × Fin d → M |
            ∃ x y : G, (fun j ↦ v (0, j)) = emb x ∧
              (fun j ↦ v (1, j)) = emb y ∧ (fun j ↦ v (2, j)) = emb (x * y)}) := by rfl

/-- Characterization of `FirstOrder.Language.IsDefinableGroup`. -/
@[simp, grind =]
theorem isDefinableGroup_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {G : Type*} [Group G] :
    L.IsDefinableGroup M G ↔
      ∃ (d : ℕ) (emb : G → Fin d → M),
        Function.Injective emb ∧
        (Set.univ : Set M).Definable L
          {v : Fin 3 × Fin d → M |
            ∃ x y : G, (fun j ↦ v (0, j)) = emb x ∧
              (fun j ↦ v (1, j)) = emb y ∧ (fun j ↦ v (2, j)) = emb (x * y)} := by rfl

/-- If the multiplication graph of `emb : G → Fin d → M` is `Set.univ`-definable in `M`, then the
domain `Set.range emb` is also `Set.univ`-definable in `M`. -/
theorem definable_range_of_definable_mulGraph {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {G : Type*} [Group G] {d : ℕ} {emb : G → Fin d → M}
    (hΓ : (Set.univ : Set M).Definable L
      {v : Fin 3 × Fin d → M |
        ∃ x y : G, (fun j ↦ v (0, j)) = emb x ∧
          (fun j ↦ v (1, j)) = emb y ∧ (fun j ↦ v (2, j)) = emb (x * y)}) :
    (Set.univ : Set M).Definable L (Set.range emb) := by
  let g : Fin 3 × Fin d → Fin d ⊕ (Fin 2 × Fin d) :=
    fun p ↦ match p.1 with
      | 0 => Sum.inl p.2
      | 1 => Sum.inr (0, p.2)
      | 2 => Sum.inr (1, p.2)
  have hproj := (hΓ.preimage_comp g).exists_of_finite
  have heq : {u : Fin d → M | ∃ r : Fin 2 × Fin d → M,
      Sum.elim u r ∈ (fun g₁ : Fin d ⊕ (Fin 2 × Fin d) → M ↦ g₁ ∘ g) ⁻¹'
        {v : Fin 3 × Fin d → M |
          ∃ x y : G, (fun j ↦ v (0, j)) = emb x ∧
            (fun j ↦ v (1, j)) = emb y ∧ (fun j ↦ v (2, j)) = emb (x * y)}} =
      Set.range emb := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨r, x, _, hx, _, _⟩
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨fun p ↦ match p.1 with | 0 => emb 1 p.2 | 1 => emb x p.2, x, 1, rfl, rfl, ?_⟩
      simp [g]
  rwa [heq] at hproj

private def tripleAuxCoord (d : ℕ) (s₀ s₁ s₂ : Fin 6 ⊕ Fin 3) :
    Fin 3 × Fin d → (Σ _ : Fin 6, Fin d) ⊕ (Fin 3 × Fin d) :=
  fun p ↦
    match (match p.1 with | 0 => s₀ | 1 => s₁ | 2 => s₂) with
    | Sum.inl i => Sum.inl ⟨i, p.2⟩
    | Sum.inr k => Sum.inr (k, p.2)

/-- Given an injective embedding `emb : G → Fin d → M` with `Set.univ`-definable multiplication
graph, the 6-ary triple-product equality relation `x 0 * x 1 * x 2 = x 3 * x 4 * x 5` on
`Set.range emb` is `Set.univ`-definable in `M`. -/
theorem definable_tripleProdEq_of_definable_mulGraph {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {G : Type*} [Group G] {d : ℕ} {emb : G → Fin d → M}
    (hemb : Function.Injective emb)
    (hΓ : (Set.univ : Set M).Definable L
      {v : Fin 3 × Fin d → M |
        ∃ x y : G, (fun j ↦ v (0, j)) = emb x ∧
          (fun j ↦ v (1, j)) = emb y ∧ (fun j ↦ v (2, j)) = emb (x * y)}) :
    (Set.univ : Set M).Definable L
      {v : (Σ _ : Fin 6, Fin d) → M |
        ∃ x : Fin 6 → G, (∀ i : Fin 6, (fun j ↦ v ⟨i, j⟩) = emb (x i)) ∧
          x 0 * x 1 * x 2 = x 3 * x 4 * x 5} := by
  have hS₁ := hΓ.preimage_comp (tripleAuxCoord d (Sum.inl 0) (Sum.inl 1) (Sum.inr 0))
  have hS₂ := hΓ.preimage_comp (tripleAuxCoord d (Sum.inr 0) (Sum.inl 2) (Sum.inr 2))
  have hS₃ := hΓ.preimage_comp (tripleAuxCoord d (Sum.inl 3) (Sum.inl 4) (Sum.inr 1))
  have hS₄ := hΓ.preimage_comp (tripleAuxCoord d (Sum.inr 1) (Sum.inl 5) (Sum.inr 2))
  have hdef := (((hS₁.inter hS₂).inter hS₃).inter hS₄).exists_of_finite
  refine Eq.mp ?_ hdef
  congr 1
  ext v
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def,
    tripleAuxCoord]
  constructor
  · rintro ⟨u, ⟨⟨⟨⟨x₀, x₁, hx₀, hx₁, ha⟩, ⟨x', x₂, ha', hx₂, hc⟩⟩,
        ⟨x₃, x₄, hx₃, hx₄, hb⟩⟩, ⟨x'', x₅, hb', hx₅, hc'⟩⟩⟩
    have hx' : x' = x₀ * x₁ := hemb (ha'.symm.trans ha)
    have hx'' : x'' = x₃ * x₄ := hemb (hb'.symm.trans hb)
    have hceq : x₀ * x₁ * x₂ = x₃ * x₄ * x₅ := by
      apply hemb
      rw [← hx', ← hc, hc', hx'']
    refine ⟨![x₀, x₁, x₂, x₃, x₄, x₅], fun i ↦ ?_, hceq⟩
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
    · exact hx₅
  · rintro ⟨x, hx, hprod⟩
    let u : Fin 3 × Fin d → M := fun p ↦
      match p.1 with
      | 0 => emb (x 0 * x 1) p.2
      | 1 => emb (x 3 * x 4) p.2
      | 2 => emb (x 0 * x 1 * x 2) p.2
    refine ⟨u, ⟨⟨⟨⟨x 0, x 1, hx 0, hx 1, rfl⟩, ⟨x 0 * x 1, x 2, rfl, hx 2, rfl⟩⟩,
      ⟨x 3, x 4, hx 3, hx 4, rfl⟩⟩, ⟨x 3 * x 4, x 5, rfl, hx 5, ?_⟩⟩⟩
    change emb (x 0 * x 1 * x 2) = emb (x 3 * x 4 * x 5)
    rw [hprod]

/-- For any group `G` definable in an `L`-structure `M`, there exists an injective parameter-tuple
embedding `emb : G → Fin d → M` on which the 6-ary triple-product relation
`x 0 * x 1 * x 2 = x 3 * x 4 * x 5` is `Set.univ`-definable in `M`. -/
theorem definable_tripleProdEq_of_isDefinableGroup {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {G : Type*} [Group G] (hG : L.IsDefinableGroup M G) :
    ∃ (d : ℕ) (emb : G → Fin d → M),
      Function.Injective emb ∧
      (Set.univ : Set M).Definable L
        {v : (Σ _ : Fin 6, Fin d) → M |
          ∃ x : Fin 6 → G, (∀ i : Fin 6, (fun j ↦ v ⟨i, j⟩) = emb (x i)) ∧
            x 0 * x 1 * x 2 = x 3 * x 4 * x 5} := by
  rcases hG with ⟨d, emb, hemb, hΓ⟩
  exact ⟨d, emb, hemb, definable_tripleProdEq_of_definable_mulGraph hemb hΓ⟩

/-- Every group `G`, equipped with its canonical `Language.group`-structure
`TauCeti.Group.structureOfGroup G`, is definable in itself at arity `d = 1`. -/
theorem isDefinableGroup_self_of_structureOfGroup (G : Type w) [Group G] :
    let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
    Language.group.IsDefinableGroup G G := by
  dsimp only
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  refine ⟨1, fun g _ ↦ g, fun a b hab ↦ congrFun hab 0, ?_⟩
  let φ : Language.group.Formula (Fin 3 × Fin 1) :=
    (Term.var (2, 0)).equal (Term.var (0, 0) * Term.var (1, 0))
  have h0 : (∅ : Set G).Definable Language.group
      {v : Fin 3 × Fin 1 → G |
        ∃ x y : G, (fun j ↦ v (0, j)) = (fun _ ↦ x) ∧
          (fun j ↦ v (1, j)) = (fun _ ↦ y) ∧ (fun j ↦ v (2, j)) = (fun _ ↦ x * y)} := by
    rw [Set.empty_definable_iff]
    refine ⟨φ, ?_⟩
    ext v
    simp only [φ, Set.mem_ofPred_eq, Formula.realize_equal, TauCeti.Group.realize_mul,
      Term.realize_var]
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      have hx0 : v (0, 0) = x := congrFun hx 0
      have hy0 : v (1, 0) = y := congrFun hy 0
      have hxy0 : v (2, 0) = x * y := congrFun hxy 0
      rw [hx0, hy0, hxy0]
    · intro hmul
      refine ⟨v (0, 0), v (1, 0), ?_, ?_, ?_⟩
      · funext j; rw [Subsingleton.elim j 0]
      · funext j; rw [Subsingleton.elim j 0]
      · funext j; rw [Subsingleton.elim j 0, hmul]
  exact h0.mono (Set.empty_subset _)

/-- Concrete non-abelian group witness: the symmetric group `Equiv.Perm (Fin 3)` is non-abelian,
has distal complete theory in `Language.group`, and is a definable group in itself. -/
theorem isDefinableGroup_perm_fin_three :
    let _ : Language.group.Structure (Equiv.Perm (Fin 3)) :=
      TauCeti.Group.structureOfGroup (Equiv.Perm (Fin 3))
    (∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ) ∧
      (Language.group.completeTheory (Equiv.Perm (Fin 3))).IsDistal ∧
      Language.group.IsDefinableGroup (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) := by
  dsimp only
  let _ : Language.group.Structure (Equiv.Perm (Fin 3)) :=
    TauCeti.Group.structureOfGroup (Equiv.Perm (Fin 3))
  refine ⟨⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩,
    isDistal_completeTheory_of_finite (Equiv.Perm (Fin 3)),
    isDefinableGroup_self_of_structureOfGroup (Equiv.Perm (Fin 3))⟩
  intro hcomm
  have h0 := Equiv.Perm.ext_iff.mp hcomm 0
  simp [Equiv.swap_apply_def] at h0

/-- Negative witness: no infinite group `G` can be definable in a finite `L`-structure `M`. -/
theorem not_isDefinableGroup_of_finite_of_infinite {L : Language.{u, v}} (M : Type w)
    [L.Structure M] [Finite M] (G : Type*) [Group G] [Infinite G] :
    ¬ L.IsDefinableGroup M G := by
  rintro ⟨d, emb, hemb, _⟩
  have : Finite G := Finite.of_injective emb hemb
  exact not_finite G

end DefinableGroups

end FirstOrder.Language

namespace Group

/-! ### 3. Uniform Product-Free Density and Stonestrom's Distal Group Conjecture -/

/-- A group `G` has uniform product-free subset density if there exists a constant `δ > 0` such
that every finite subset `X : Finset G` distinct from `{(1 : G)}` contains a product-free subset
`P ⊆ X` of cardinality `#P ≥ δ * #X`. -/
def HasUniformMulFreeDensity (G : Type*) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ X : Finset G, (X : Set G) ≠ {(1 : G)} →
      ∃ P ⊆ X, Set.IsMulFree (P : Set G) ∧ δ * (X.card : ℝ) ≤ (P.card : ℝ)

/-- Definitional equality for `Group.HasUniformMulFreeDensity`. -/
theorem hasUniformMulFreeDensity_def (G : Type*) [Group G] :
    HasUniformMulFreeDensity G =
      (∃ δ : ℝ, 0 < δ ∧
        ∀ X : Finset G, (X : Set G) ≠ {(1 : G)} →
          ∃ P ⊆ X, Set.IsMulFree (P : Set G) ∧ δ * (X.card : ℝ) ≤ (P.card : ℝ)) := by rfl

/-- Characterization of `Group.HasUniformMulFreeDensity`. -/
@[simp, grind =]
theorem hasUniformMulFreeDensity_iff {G : Type*} [Group G] :
    HasUniformMulFreeDensity G ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ X : Finset G, (X : Set G) ≠ {(1 : G)} →
          ∃ P ⊆ X, Set.IsMulFree (P : Set G) ∧ δ * (X.card : ℝ) ≤ (P.card : ℝ) := by rfl

/-- Every individual finite group `G` satisfies `Group.HasUniformMulFreeDensity` with constant
`δ = 1 / (|G| + 1)`. -/
theorem hasUniformMulFreeDensity_of_finite (G : Type*) [Group G] [Finite G] :
    HasUniformMulFreeDensity G := by
  classical
  cases nonempty_fintype G
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) + 1 := by positivity
  refine ⟨1 / ((Fintype.card G : ℝ) + 1), one_div_pos.mpr hpos, fun X hX ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  · have hex : ∃ z ∈ X, z ≠ (1 : G) := by
      by_contra! hall
      apply hX
      ext x
      simp only [Finset.mem_coe, Set.mem_singleton_iff]
      refine ⟨hall x, ?_⟩
      rintro rfl
      obtain ⟨y, hy⟩ := hne
      exact hall y hy ▸ hy
    obtain ⟨z, hzX, hz1⟩ := hex
    refine ⟨{z}, Finset.singleton_subset_iff.mpr hzX, ?_, ?_⟩
    · rw [Finset.coe_singleton, Set.isMulFree_singleton_iff]
      intro hzz
      exact hz1 (mul_left_cancel (hzz.trans (mul_one z).symm))
    · have hle : (X.card : ℝ) ≤ (Fintype.card G : ℝ) := by
        exact_mod_cast Finset.card_le_univ X
      rw [Finset.card_singleton, Nat.cast_one, one_div_mul_eq_div, div_le_one hpos]
      linarith

end Group

namespace FirstOrder.Language

/-- **Stonestrom's Conjecture on Uniform Product-Free Density in Distal Definable Groups**
(Atticus Stonestrom, *Discrete Mathematics* **346**(10), 113532, 2023): every group `G` definable
with parameters in a nonempty structure `M` whose complete first-order theory is distal satisfies
`Group.HasUniformMulFreeDensity G`. -/
def DistalGroupUniformMulFreeConjecture : Prop :=
  ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M],
    (L.completeTheory M).IsDistal →
    ∀ {G : Type u₁} [Group G], L.IsDefinableGroup M G → Group.HasUniformMulFreeDensity G

/-- Definitional equality for `FirstOrder.Language.DistalGroupUniformMulFreeConjecture`. -/
theorem distalGroupUniformMulFreeConjecture_def :
    DistalGroupUniformMulFreeConjecture.{u, v, w, u₁} =
      (∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M],
        (L.completeTheory M).IsDistal →
        ∀ {G : Type u₁} [Group G], L.IsDefinableGroup M G → Group.HasUniformMulFreeDensity G) := by
  rfl

/-- Characterization of `FirstOrder.Language.DistalGroupUniformMulFreeConjecture`. -/
theorem distalGroupUniformMulFreeConjecture_iff :
    DistalGroupUniformMulFreeConjecture.{u, v, w, u₁} ↔
      ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M],
        (L.completeTheory M).IsDistal →
        ∀ {G : Type u₁} [Group G], L.IsDefinableGroup M G → Group.HasUniformMulFreeDensity G := by
  rfl

/-- Conditional elimination of `DistalGroupUniformMulFreeConjecture` on any definable group `G` in
a nonempty structure `M` with distal complete theory. -/
theorem DistalGroupUniformMulFreeConjecture.hasUniformMulFreeDensity
    (hconj : DistalGroupUniformMulFreeConjecture.{u, v, w, u₁})
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {G : Type u₁} [Group G] (hG : L.IsDefinableGroup M G) :
    Group.HasUniformMulFreeDensity G :=
  hconj hdist hG

end FirstOrder.Language
