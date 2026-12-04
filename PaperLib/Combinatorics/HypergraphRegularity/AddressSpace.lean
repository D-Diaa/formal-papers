module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyadic Address Spaces and Approximate Partition Refinement

Exact and approximate partition refinement (`PartRefines`, `ApproxPartRefines`), canonical polyadic
address spaces (`AddressSpace a ℓ r`, `IsSubAddress`, `restrict`), and normalized `L¹`-distance
between density functions on polyadic address spaces (`addressDensityDist`).

## Main declarations

* `TauCeti.PartRefines`, `TauCeti.ApproxPartRefines`, `TauCeti.ApproxPartRefines.trans`
* `TauCeti.AddressSpace`, `TauCeti.IsSubAddress`, `TauCeti.AddressSpace.restrict`,
  `TauCeti.card_addressSpace`, `TauCeti.addressDensityDist`, `TauCeti.addressDensityDist_le_one`
-/

public section

open Finset

namespace TauCeti

/-! ### Exact and approximate partition refinement -/

section PartitionRefinement

variable {α : Type*} [DecidableEq α]

/-- Exact refinement `F ≺ G` relative to ground sets `A, B`. -/
@[expose] def PartRefines (A B : Finset α) (F G : Finset (Finset α)) : Prop :=
  ∀ P ∈ F, (∃ Q ∈ G, P ⊆ Q) ∨ P ⊆ A \ B

@[grind =] lemma partRefines_iff {A B : Finset α} {F G : Finset (Finset α)} :
    PartRefines A B F G ↔ ∀ P ∈ F, (∃ Q ∈ G, P ⊆ Q) ∨ P ⊆ A \ B := by rfl

/-- Approximate `ν`-refinement `F ≺_ν G` relative to ground sets `A, B`. -/
@[expose] def ApproxPartRefines (A B : Finset α) (ν : ℝ) (F G : Finset (Finset α)) : Prop :=
  ∃ f : Finset α → Finset α,
    (∀ P ∈ F, f P ∈ insert (A \ B) G) ∧ (∑ P ∈ F, (#(P \ f P) : ℝ)) ≤ ν * (#A : ℝ)

@[grind =] lemma approxPartRefines_iff {A B : Finset α} {ν : ℝ} {F G : Finset (Finset α)} :
    ApproxPartRefines A B ν F G ↔ ∃ f : Finset α → Finset α,
      (∀ P ∈ F, f P ∈ insert (A \ B) G) ∧ (∑ P ∈ F, (#(P \ f P) : ℝ)) ≤ ν * (#A : ℝ) := by rfl

lemma ApproxPartRefines.mono {A B : Finset α} {ν₁ ν₂ : ℝ} {F G : Finset (Finset α)}
    (hν : ν₁ ≤ ν₂) (h : ApproxPartRefines A B ν₁ F G) : ApproxPartRefines A B ν₂ F G :=
  let ⟨f, hf, hs⟩ := h; ⟨f, hf, hs.trans (mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _))⟩

/-- Exact refinement is equivalent to `0`-refinement. -/
theorem approxPartRefines_zero_iff_partRefines {A B : Finset α} {F G : Finset (Finset α)} :
    ApproxPartRefines A B 0 F G ↔ PartRefines A B F G := by
  classical
  refine ⟨fun ⟨f, hf, hsum⟩ P hP ↦ ?_, fun href ↦ ?_⟩
  · have h0 : (#(P \ f P) : ℝ) = 0 := le_antisymm
      ((single_le_sum (fun X _ ↦ Nat.cast_nonneg #(X \ f X)) hP).trans (by rwa [zero_mul] at hsum))
      (Nat.cast_nonneg _)
    have hsub : P ⊆ f P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.cast_eq_zero.mp h0))
    exact (mem_insert.mp (hf P hP)).elim (fun h ↦ Or.inr (h ▸ hsub)) (fun h ↦ Or.inl ⟨f P, h, hsub⟩)
  · let f : Finset α → Finset α := fun P ↦ if h : ∃ Q ∈ G, P ⊆ Q then h.choose else A \ B
    refine ⟨f, fun P _ ↦ by dsimp only [f]; split_ifs with h
                            · exact mem_insert_of_mem h.choose_spec.1
                            · exact mem_insert_self _ _, ?_⟩
    rw [sum_eq_zero fun P hP ↦ ?_, zero_mul]
    have hsub : P ⊆ f P := by
      dsimp only [f]; split_ifs with h; · exact h.choose_spec.2
      exact (href P hP).resolve_left h
    simp [sdiff_eq_empty_iff_subset.mpr hsub]

/-- Triangle inequality for approximate partition refinement. -/
theorem ApproxPartRefines.trans {A A' A'' : Finset α} {ν ν' : ℝ}
    {F F' F'' : Finset (Finset α)} (hA'' : A'' ⊆ A') (hA' : A' ⊆ A)
    (hdisj : (F : Set (Finset α)).PairwiseDisjoint id) (hν' : 0 ≤ ν')
    (h1 : ApproxPartRefines A A' ν F F') (h2 : ApproxPartRefines A' A'' ν' F' F'') :
    ApproxPartRefines A A'' (ν + ν') F F'' := by
  classical
  rcases h1 with ⟨f₁, hf₁, hsum₁⟩; rcases h2 with ⟨f₂, hf₂, hsum₂⟩
  let f : Finset α → Finset α := fun P ↦
    if f₁ P ∈ F' ∧ f₂ (f₁ P) ∈ F'' then f₂ (f₁ P) else A \ A''
  refine ⟨f, fun P _ ↦ by dsimp only [f]; split_ifs with h
                          · exact mem_insert_of_mem h.2
                          · exact mem_insert_self _ _, ?_⟩
  have hpoint : ∀ P ∈ F,
      #(P \ f P) ≤ #(P \ f₁ P) + if f₁ P ∈ F' then #(P ∩ (f₁ P \ f₂ (f₁ P))) else 0 := fun P hP ↦ by
    by_cases h1P : f₁ P ∈ F'
    · simp only [h1P, ↓reduceIte]
      have hf₂sub : f₂ (f₁ P) ⊆ f P := by
        dsimp only [f]; split_ifs with h; · exact Subset.rfl
        rw [(mem_insert.mp (hf₂ _ h1P)).resolve_right fun h'' ↦ h ⟨h1P, h''⟩]
        exact sdiff_subset_sdiff hA' Subset.rfl
      refine (card_le_card fun x hx ↦ ?_).trans (card_union_le _ _)
      rcases mem_sdiff.mp hx with ⟨hxP, hxf⟩
      by_cases hx1 : x ∈ f₁ P
      · exact mem_union_right _ (mem_inter.mpr ⟨hxP, mem_sdiff.mpr ⟨hx1, fun h ↦ hxf (hf₂sub h)⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hxP, hx1⟩)
    · simp only [h1P, ↓reduceIte, add_zero]
      have hfsub : f₁ P ⊆ f P := by
        dsimp only [f]
        rw [ite_eq_right (fun h ↦ absurd h.1 h1P), (mem_insert.mp (hf₁ P hP)).resolve_right h1P]
        exact sdiff_subset_sdiff Subset.rfl hA''
      exact card_le_card (sdiff_subset_sdiff Subset.rfl hfsub)
  have hfiber : (∑ P ∈ F, if f₁ P ∈ F' then #(P ∩ (f₁ P \ f₂ (f₁ P))) else 0) ≤
      ∑ Q ∈ F', #(Q \ f₂ Q) := by
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (fun _ h ↦ (mem_filter.mp h).2)]
    refine sum_le_sum fun Q _ ↦ ?_
    let sQ := (F.filter (fun P ↦ f₁ P ∈ F')).filter (fun P ↦ f₁ P = Q)
    have hdisjQ : (sQ : Set (Finset α)).PairwiseDisjoint (fun P ↦ P ∩ (Q \ f₂ Q)) :=
      fun _ h₁ _ h₂ hne ↦ (hdisj (mem_filter.mp (mem_filter.mp h₁).1).1
        (mem_filter.mp (mem_filter.mp h₂).1).1 hne).mono inter_subset_left inter_subset_left
    calc ∑ P ∈ sQ, #(P ∩ (f₁ P \ f₂ (f₁ P)))
        = #(sQ.biUnion fun P ↦ P ∩ (Q \ f₂ Q)) := by
          rw [card_biUnion hdisjQ]; exact sum_congr rfl fun P hP ↦ by rw [(mem_filter.mp hP).2]
      _ ≤ #(Q \ f₂ Q) := card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
  have hreal : (∑ P ∈ F, (#(P \ f P) : ℝ)) ≤
      (∑ P ∈ F, (#(P \ f₁ P) : ℝ)) + ∑ Q ∈ F', (#(Q \ f₂ Q) : ℝ) := by
    exact_mod_cast (sum_le_sum hpoint).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left hfiber _)
  have hcard : (#A' : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hA')
  nlinarith

/-- Exact refinement is transitive when `A'' ⊆ A' ⊆ A` and `F` is pairwise disjoint. -/
theorem PartRefines.trans {A A' A'' : Finset α} {F F' F'' : Finset (Finset α)}
    (hA'' : A'' ⊆ A') (hA' : A' ⊆ A) (hdisj : (F : Set (Finset α)).PairwiseDisjoint id)
    (h1 : PartRefines A A' F F') (h2 : PartRefines A' A'' F' F'') : PartRefines A A'' F F'' := by
  rw [← approxPartRefines_zero_iff_partRefines] at h1 h2 ⊢
  simpa only [add_zero] using h1.trans hA'' hA' hdisj le_rfl h2

/-- Nontrivial positive and negative witnesses for `PartRefines` and `ApproxPartRefines`. -/
lemma exists_partRefines_witnesses :
    (∃ (A B : Finset (Fin 2)) (F G : Finset (Finset (Fin 2))),
      PartRefines A B F G ∧ ApproxPartRefines A B 0 F G) ∧
    (∃ (A B : Finset (Fin 2)) (F G : Finset (Finset (Fin 2))),
      ¬ PartRefines A B F G ∧ ¬ ApproxPartRefines A B (1 / 4) F G) := by
  refine ⟨⟨univ, univ, {{0}, {1}}, {univ},
    fun P _ ↦ Or.inl ⟨univ, mem_singleton_self _, subset_univ P⟩,
    approxPartRefines_zero_iff_partRefines.mpr
      fun P _ ↦ Or.inl ⟨univ, mem_singleton_self _, subset_univ P⟩⟩,
    ⟨univ, univ, {univ}, {{0}, {1}}, fun h ↦ ?_, fun ⟨f, hf, hsum⟩ ↦ ?_⟩⟩
  · rcases h univ (mem_singleton_self _) with ⟨Q, hQ, hsub⟩ | hsub
    · rcases mem_insert.mp hQ with rfl | hQ
      · exact absurd (hsub (mem_univ (1 : Fin 2))) (by decide)
      · rw [mem_singleton.mp hQ] at hsub; exact absurd (hsub (mem_univ (0 : Fin 2))) (by decide)
    · rw [sdiff_self] at hsub; exact absurd (hsub (mem_univ (0 : Fin 2))) (by decide)
  · rw [sdiff_self] at hf; rw [sum_singleton] at hsum
    have hcard : 1 ≤ #((univ : Finset (Fin 2)) \ f univ) := by
      rcases mem_insert.mp (hf univ (mem_singleton_self _)) with h0 | h1; · rw [h0]; decide
      rcases mem_insert.mp h1 with h2 | h3; · rw [h2]; decide
      rw [mem_singleton.mp h3]; decide
    have hge : (1 : ℝ) ≤ (#((univ : Finset (Fin 2)) \ f univ) : ℝ) := by exact_mod_cast hcard
    have hA : (#(univ : Finset (Fin 2)) : ℝ) = 2 := by norm_num
    rw [hA] at hsum; linarith

end PartitionRefinement

/-! ### Canonical polyadic address spaces -/

section AddressSpace

/-- Canonical polyadic address space `\hat{A}(ℓ, r, a)`. -/
@[ext]
structure AddressSpace (a : ℕ → ℕ) (ℓ r : ℕ) where
  /-- The `ℓ`-element subset of vertex cluster indices in `Fin (a 1)`. -/
  clusters : Finset (Fin (a 1))
  card_clusters : #clusters = ℓ
  /-- Cell index assigned to each `j`-subset of `clusters` (`2 ≤ j ≤ r`), and `0` otherwise. -/
  label : ℕ → Finset (Fin (a 1)) → ℕ
  label_lt : ∀ j ∈ Icc 2 r, ∀ Λ ∈ clusters.powersetCard j, label j Λ < a j
  label_eq_zero : ∀ j Λ, ¬ (j ∈ Icc 2 r ∧ Λ ∈ clusters.powersetCard j) → label j Λ = 0

/-- Active `(level, subset)` pairs `(j, Λ)` for an address over `S` up to level `r`. -/
def addressDomain {m : ℕ} (r : ℕ) (S : Finset (Fin m)) : Finset (ℕ × Finset (Fin m)) :=
  (Icc 2 r).biUnion fun j ↦ (S.powersetCard j).image (j, ·)

@[simp, grind =] lemma mem_addressDomain {m : ℕ} {r : ℕ} {S : Finset (Fin m)}
    {p : ℕ × Finset (Fin m)} :
    p ∈ addressDomain r S ↔ p.1 ∈ Icc 2 r ∧ p.2 ∈ S.powersetCard p.1 := by
  simp only [addressDomain, mem_biUnion, mem_image, Prod.ext_iff]
  exact ⟨fun ⟨j, hj, Λ, hΛ, hp1, hp2⟩ ↦ ⟨hp1 ▸ hj, hp1 ▸ hp2 ▸ hΛ⟩,
    fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, p.2, h2, rfl, rfl⟩⟩

/-- Canonical equivalence decomposing `AddressSpace a ℓ r` into clusters and active labels. -/
def addressSpaceEquiv (a : ℕ → ℕ) (ℓ r : ℕ) :
    AddressSpace a ℓ r ≃
      (Λ : {S : Finset (Fin (a 1)) // #S = ℓ}) × (∀ p : addressDomain r Λ.1, Fin (a p.1.1)) where
  toFun x := ⟨⟨x.clusters, x.card_clusters⟩, fun p ↦ ⟨x.label p.1.1 p.1.2,
    x.label_lt p.1.1 (mem_addressDomain.mp p.2).1 p.1.2 (mem_addressDomain.mp p.2).2⟩⟩
  invFun y :=
    { clusters := y.1.1, card_clusters := y.1.2
      label := fun j Λ ↦ if h : (j, Λ) ∈ addressDomain r y.1.1 then (y.2 ⟨(j, Λ), h⟩).1 else 0
      label_lt := fun j hj Λ hΛ ↦ by
        have hm : (j, Λ) ∈ addressDomain r y.1.1 := mem_addressDomain.mpr ⟨hj, hΛ⟩
        simp only [hm, ↓reduceDIte]; exact (y.2 ⟨(j, Λ), hm⟩).2
      label_eq_zero := fun j Λ h ↦ by
        simp only [show (j, Λ) ∉ addressDomain r y.1.1 from fun hm ↦ h (mem_addressDomain.mp hm),
          ↓reduceDIte] }
  left_inv x := AddressSpace.ext rfl <| funext fun j ↦ funext fun Λ ↦ by
    dsimp only; split_ifs with h; · rfl
    exact (x.label_eq_zero j Λ fun hm ↦ h (mem_addressDomain.mpr hm)).symm
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦
    Sigma.ext rfl (heq_of_eq (funext fun ⟨⟨_, _⟩, h⟩ ↦ Fin.ext (by simp only [h, ↓reduceDIte])))

instance instDecidableEqAddressSpace (a : ℕ → ℕ) (ℓ r : ℕ) : DecidableEq (AddressSpace a ℓ r) :=
  (addressSpaceEquiv a ℓ r).decidableEq

instance instFintypeAddressSpace (a : ℕ → ℕ) (ℓ r : ℕ) : Fintype (AddressSpace a ℓ r) :=
  Fintype.ofEquiv _ (addressSpaceEquiv a ℓ r).symm

/-- Exact cardinality formula for `AddressSpace a ℓ r`. -/
theorem card_addressSpace (a : ℕ → ℕ) (ℓ r : ℕ) :
    Fintype.card (AddressSpace a ℓ r) = (a 1).choose ℓ * ∏ j ∈ Icc 2 r, (a j) ^ (ℓ.choose j) := by
  rw [Fintype.card_congr (addressSpaceEquiv a ℓ r), Fintype.card_sigma]
  have hfiber : ∀ Λ : {S : Finset (Fin (a 1)) // #S = ℓ},
      Fintype.card (∀ p : addressDomain r Λ.1, Fin (a p.1.1)) =
        ∏ j ∈ Icc 2 r, (a j) ^ (ℓ.choose j) := fun Λ ↦ by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]
    rw [prod_coe_sort (addressDomain r Λ.1) (fun p ↦ a p.1), addressDomain, prod_biUnion]
    · exact prod_congr rfl fun j _ ↦ by
        rw [prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]; simp [Λ.2]
    · exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
  simp_rw [hfiber, sum_const, smul_eq_mul, card_univ]; congr 1
  rw [Fintype.card_subtype, show (univ.filter fun S : Finset (Fin (a 1)) ↦ #S = ℓ) =
      (univ : Finset (Fin (a 1))).powersetCard ℓ by ext S; simp,
    card_powersetCard, card_univ, Fintype.card_fin]

namespace AddressSpace

/-- Restriction ordering `y ≤_{ℓ', r'} x` on polyadic addresses. -/
@[expose] def IsSubAddress {a : ℕ → ℕ} {ℓ' r' ℓ r : ℕ}
    (y : AddressSpace a ℓ' r') (x : AddressSpace a ℓ r) : Prop :=
  r' ≤ r ∧ y.clusters ⊆ x.clusters ∧
    ∀ j ∈ Icc 2 r', ∀ Λ ∈ y.clusters.powersetCard j, y.label j Λ = x.label j Λ

@[grind =] lemma isSubAddress_iff {a : ℕ → ℕ} {ℓ' r' ℓ r : ℕ}
    {y : AddressSpace a ℓ' r'} {x : AddressSpace a ℓ r} :
    y.IsSubAddress x ↔ r' ≤ r ∧ y.clusters ⊆ x.clusters ∧
      ∀ j ∈ Icc 2 r', ∀ Λ ∈ y.clusters.powersetCard j, y.label j Λ = x.label j Λ := by rfl

instance instDecidableIsSubAddress {a : ℕ → ℕ} {ℓ' r' ℓ r : ℕ}
    (y : AddressSpace a ℓ' r') (x : AddressSpace a ℓ r) : Decidable (y.IsSubAddress x) :=
  decidable_of_iff' _ isSubAddress_iff

lemma IsSubAddress.refl {a : ℕ → ℕ} {ℓ r : ℕ} (x : AddressSpace a ℓ r) : x.IsSubAddress x :=
  ⟨le_rfl, Subset.rfl, fun _ _ _ _ ↦ rfl⟩

lemma IsSubAddress.trans {a : ℕ → ℕ} {ℓ'' r'' ℓ' r' ℓ r : ℕ}
    {z : AddressSpace a ℓ'' r''} {y : AddressSpace a ℓ' r'} {x : AddressSpace a ℓ r}
    (hzy : z.IsSubAddress y) (hyx : y.IsSubAddress x) : z.IsSubAddress x :=
  ⟨hzy.1.trans hyx.1, hzy.2.1.trans hyx.2.1, fun j hj Λ hΛ ↦ (hzy.2.2 j hj Λ hΛ).trans
    (hyx.2.2 j (Icc_subset_Icc_right hzy.1 hj) Λ (powersetCard_mono hzy.2.1 hΛ))⟩

lemma eq_of_isSubAddress_of_clusters_eq {a : ℕ → ℕ} {ℓ' r' ℓ r : ℕ}
    {y₁ y₂ : AddressSpace a ℓ' r'} {x : AddressSpace a ℓ r}
    (h₁ : y₁.IsSubAddress x) (h₂ : y₂.IsSubAddress x) (hcl : y₁.clusters = y₂.clusters) :
    y₁ = y₂ :=
  AddressSpace.ext hcl <| funext fun j ↦ funext fun Λ ↦ by
    by_cases h : j ∈ Icc 2 r' ∧ Λ ∈ y₁.clusters.powersetCard j
    · rw [h₁.2.2 j h.1 Λ h.2, h₂.2.2 j h.1 Λ (hcl ▸ h.2)]
    · rw [y₁.label_eq_zero j Λ h, y₂.label_eq_zero j Λ (hcl ▸ h)]

/-- Canonical restriction of `x : AddressSpace a ℓ r` to level `r' ≤ r` and `S ⊆ x.clusters`. -/
def restrict {a : ℕ → ℕ} {ℓ r ℓ' r' : ℕ} (x : AddressSpace a ℓ r) (hr' : r' ≤ r)
    (S : Finset (Fin (a 1))) (hS : S ⊆ x.clusters) (hcard : #S = ℓ') : AddressSpace a ℓ' r' where
  clusters := S
  card_clusters := hcard
  label j Λ := if j ∈ Icc 2 r' ∧ Λ ∈ S.powersetCard j then x.label j Λ else 0
  label_lt j hj Λ hΛ := by
    simp only [hj, hΛ, and_self, ↓reduceIte]
    exact x.label_lt j (Icc_subset_Icc_right hr' hj) Λ (powersetCard_mono hS hΛ)
  label_eq_zero j Λ h := by simp only [h, ↓reduceIte]

@[simp, grind =] lemma restrict_clusters {a : ℕ → ℕ} {ℓ r ℓ' r' : ℕ} (x : AddressSpace a ℓ r)
    (hr' : r' ≤ r) (S : Finset (Fin (a 1))) (hS : S ⊆ x.clusters) (hcard : #S = ℓ') :
    (x.restrict hr' S hS hcard).clusters = S := by rfl

@[simp, grind =] lemma restrict_label {a : ℕ → ℕ} {ℓ r ℓ' r' : ℕ} (x : AddressSpace a ℓ r)
    (hr' : r' ≤ r) (S : Finset (Fin (a 1))) (hS : S ⊆ x.clusters) (hcard : #S = ℓ')
    {j : ℕ} (hj : j ∈ Icc 2 r') {Λ : Finset (Fin (a 1))} (hΛ : Λ ∈ S.powersetCard j) :
    (x.restrict hr' S hS hcard).label j Λ = x.label j Λ := by
  change (if j ∈ Icc 2 r' ∧ Λ ∈ S.powersetCard j then x.label j Λ else 0) = x.label j Λ
  simp only [hj, hΛ, and_self, ↓reduceIte]

lemma restrict_isSubAddress {a : ℕ → ℕ} {ℓ r ℓ' r' : ℕ} (x : AddressSpace a ℓ r)
    (hr' : r' ≤ r) (S : Finset (Fin (a 1))) (hS : S ⊆ x.clusters) (hcard : #S = ℓ') :
    (x.restrict hr' S hS hcard).IsSubAddress x :=
  ⟨hr', hS, fun _ hj _ hΛ ↦ restrict_label x hr' S hS hcard hj hΛ⟩

/-- Characterization of sub-addresses as canonical restrictions. -/
theorem isSubAddress_iff_eq_restrict {a : ℕ → ℕ} {ℓ' r' ℓ r : ℕ} (hr' : r' ≤ r)
    {y : AddressSpace a ℓ' r'} {x : AddressSpace a ℓ r} :
    y.IsSubAddress x ↔ ∃ (hS : y.clusters ⊆ x.clusters) (hcard : #y.clusters = ℓ'),
      y = x.restrict hr' y.clusters hS hcard :=
  ⟨fun h ↦ ⟨h.2.1, y.card_clusters,
    eq_of_isSubAddress_of_clusters_eq h (x.restrict_isSubAddress hr' _ h.2.1 y.card_clusters) rfl⟩,
    fun ⟨hS, hcard, hy⟩ ↦ hy ▸ x.restrict_isSubAddress hr' _ hS hcard⟩

/-- Exact count of `(ℓ', r')`-sub-addresses of `x : AddressSpace a ℓ r` (`r' ≤ r`). -/
theorem card_filter_isSubAddress {a : ℕ → ℕ} {ℓ r ℓ' r' : ℕ} (hr' : r' ≤ r)
    (x : AddressSpace a ℓ r) :
    #(univ.filter fun y : AddressSpace a ℓ' r' ↦ y.IsSubAddress x) = ℓ.choose ℓ' := by
  have hbij : #(x.clusters.powersetCard ℓ') =
      #(univ.filter fun y : AddressSpace a ℓ' r' ↦ y.IsSubAddress x) :=
    card_bij (fun S hS ↦ x.restrict hr' S (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS).2)
      (fun S _ ↦ mem_filter.mpr ⟨mem_univ _, x.restrict_isSubAddress hr' S _ _⟩)
      (fun _ _ _ _ h ↦ congrArg clusters h) fun y hy ↦
        let ⟨hS, hc, heq⟩ := (isSubAddress_iff_eq_restrict hr').mp (mem_filter.mp hy).2
        ⟨y.clusters, mem_powersetCard.mpr ⟨hS, hc⟩, heq.symm⟩
  rw [← hbij, card_powersetCard, x.card_clusters]

end AddressSpace

/-- Normalized `L¹`-distance between density functions on `AddressSpace a k (k - 1)`. -/
noncomputable def addressDensityDist (a : ℕ → ℕ) (k : ℕ)
    (d₁ d₂ : AddressSpace a k (k - 1) → ℝ) : ℝ :=
  (k.factorial : ℝ) * (∏ i ∈ Icc 1 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) *
    ∑ x : AddressSpace a k (k - 1), |d₁ x - d₂ x|

lemma addressDensityDist_def (a : ℕ → ℕ) (k : ℕ) (d₁ d₂ : AddressSpace a k (k - 1) → ℝ) :
    addressDensityDist a k d₁ d₂ =
      (k.factorial : ℝ) * (∏ i ∈ Icc 1 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) *
        ∑ x : AddressSpace a k (k - 1), |d₁ x - d₂ x| := by rfl

private lemma addressDensityWeight_nonneg (a : ℕ → ℕ) (k : ℕ) :
    0 ≤ (k.factorial : ℝ) * ∏ i ∈ Icc 1 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹ :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ ↦ by positivity)

lemma addressDensityDist_nonneg (a : ℕ → ℕ) (k : ℕ) (d₁ d₂ : AddressSpace a k (k - 1) → ℝ) :
    0 ≤ addressDensityDist a k d₁ d₂ :=
  mul_nonneg (addressDensityWeight_nonneg a k) (sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma addressDensityDist_symm (a : ℕ → ℕ) (k : ℕ) (d₁ d₂ : AddressSpace a k (k - 1) → ℝ) :
    addressDensityDist a k d₁ d₂ = addressDensityDist a k d₂ d₁ := by
  simp only [addressDensityDist_def, abs_sub_comm]

@[simp, grind =] lemma addressDensityDist_self (a : ℕ → ℕ) (k : ℕ)
    (d : AddressSpace a k (k - 1) → ℝ) : addressDensityDist a k d d = 0 := by
  simp [addressDensityDist_def]

lemma addressDensityDist_triangle (a : ℕ → ℕ) (k : ℕ) (d₁ d₂ d₃ : AddressSpace a k (k - 1) → ℝ) :
    addressDensityDist a k d₁ d₃ ≤ addressDensityDist a k d₁ d₂ + addressDensityDist a k d₂ d₃ := by
  rw [addressDensityDist_def, addressDensityDist_def, addressDensityDist_def, ← mul_add,
    ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ abs_sub_le (d₁ x) (d₂ x) (d₃ x))
    (addressDensityWeight_nonneg a k)

/-- Any two `[0, 1]`-valued density functions on `AddressSpace a k (k - 1)` (`2 ≤ k`) have
`addressDensityDist` at most `1`. -/
theorem addressDensityDist_le_one (a : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k)
    {d₁ d₂ : AddressSpace a k (k - 1) → ℝ}
    (hd₁ : ∀ x, d₁ x ∈ Set.Icc (0 : ℝ) 1) (hd₂ : ∀ x, d₂ x ∈ Set.Icc (0 : ℝ) 1) :
    addressDensityDist a k d₁ d₂ ≤ 1 := by
  rw [addressDensityDist_def]
  have hsum : (∑ x : AddressSpace a k (k - 1), |d₁ x - d₂ x|) ≤
      (Fintype.card (AddressSpace a k (k - 1)) : ℝ) :=
    (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ abs_le.mpr
      ⟨by linarith [(hd₁ x).1, (hd₂ x).2], by linarith [(hd₁ x).2, (hd₂ x).1]⟩).trans (by simp)
  by_cases hzero : ∃ i ∈ Icc 1 (k - 1), a i = 0
  · rcases hzero with ⟨i, hi, hai⟩
    have hcard0 : Fintype.card (AddressSpace a k (k - 1)) = 0 := by
      rw [card_addressSpace]; have hi2 := (mem_Icc.mp hi).2
      rcases eq_or_lt_of_le (mem_Icc.mp hi).1 with rfl | hgt
      · rw [hai, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      · rw [prod_eq_zero (mem_Icc.mpr ⟨by omega, hi2⟩)
          (by rw [hai, zero_pow (Nat.choose_pos (by omega)).ne']), mul_zero]
    rw [le_antisymm (hsum.trans (by rw [hcard0]; norm_num)) (sum_nonneg fun _ _ ↦ abs_nonneg _),
      mul_zero]; exact zero_le_one
  · push Not at hzero
    have hsplit : (∏ i ∈ Icc 1 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) =
        ((a 1 : ℝ) ^ k)⁻¹ * ∏ i ∈ Icc 2 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹ := by
      rw [show Icc 1 (k - 1) = insert 1 (Icc 2 (k - 1)) by ext i; simp; omega,
        prod_insert (by simp), Nat.choose_one_right]
    have hcancel : (∏ i ∈ Icc 2 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) *
        (∏ i ∈ Icc 2 (k - 1), (a i : ℝ) ^ (k.choose i)) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun i hi ↦ inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr
        (hzero i (mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2⟩))))
    have hdesc : (k.factorial : ℝ) * ((a 1).choose k : ℝ) ≤ (a 1 : ℝ) ^ k := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (a 1) k ▸
        Nat.descFactorial_le_pow (a 1) k)
    have ha1pos : (0 : ℝ) < (a 1 : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hzero 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)))) k
    calc (k.factorial : ℝ) * (∏ i ∈ Icc 1 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) *
          ∑ x : AddressSpace a k (k - 1), |d₁ x - d₂ x|
        ≤ (k.factorial : ℝ) * (∏ i ∈ Icc 1 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) *
            (Fintype.card (AddressSpace a k (k - 1)) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (addressDensityWeight_nonneg a k)
      _ = (k.factorial : ℝ) * ((a 1).choose k : ℝ) * ((a 1 : ℝ) ^ k)⁻¹ *
            ((∏ i ∈ Icc 2 (k - 1), ((a i : ℝ) ^ (k.choose i))⁻¹) *
              (∏ i ∈ Icc 2 (k - 1), (a i : ℝ) ^ (k.choose i))) := by
          rw [card_addressSpace, hsplit]; push_cast; ring
      _ ≤ (a 1 : ℝ) ^ k * ((a 1 : ℝ) ^ k)⁻¹ := by
          rw [hcancel, mul_one]; exact mul_le_mul_of_nonneg_right hdesc (inv_nonneg.mpr ha1pos.le)
      _ = 1 := mul_inv_cancel₀ ha1pos.ne'

/-- Nontrivial positive and negative witnesses for `AddressSpace.IsSubAddress` and
`addressDensityDist`. -/
lemma exists_addressSpace_witnesses :
    let a : ℕ → ℕ := fun _ ↦ 3
    (∃ (x : AddressSpace a 2 2) (y : AddressSpace a 1 0), y.IsSubAddress x) ∧
    (∃ (x y : AddressSpace a 2 2), ¬ y.IsSubAddress x) ∧
    0 < addressDensityDist a 2 (fun _ ↦ 0) (fun _ ↦ 1) := by
  let a : ℕ → ℕ := fun _ ↦ 3
  let x₀ : AddressSpace a 2 2 :=
    ⟨{0, 1}, by decide, fun _ _ ↦ 0, fun _ _ _ _ ↦ by dsimp [a]; omega, fun _ _ _ ↦ rfl⟩
  let x₁ : AddressSpace a 2 2 :=
    ⟨{0, 1}, by decide, fun j Λ ↦ if j = 2 ∧ Λ = {0, 1} then 1 else 0,
      fun _ _ _ _ ↦ by dsimp only [a]; split_ifs <;> omega,
      fun j Λ h ↦ ite_eq_right fun ⟨hj, hΛ⟩ ↦
        absurd ⟨by simp [hj], mem_powersetCard.mpr ⟨hΛ ▸ Subset.rfl, by rw [hΛ, hj]; decide⟩⟩ h⟩
  refine ⟨⟨x₀, x₀.restrict (Nat.zero_le 2) {0} (by decide) (by decide),
    x₀.restrict_isSubAddress _ _ _ _⟩,
    ⟨x₀, x₁, fun h ↦ by have hl := h.2.2 2 (by simp) {0, 1} (by decide); simp [x₀, x₁] at hl⟩, ?_⟩
  rw [addressDensityDist_def]
  have hcard : Fintype.card (AddressSpace a 2 1) = 3 := by rw [card_addressSpace]; norm_num [a]
  have hsum : (∑ _x : AddressSpace a 2 1, |(0 : ℝ) - 1|) = 3 := by simp [hcard]
  have hprod : (∏ i ∈ Icc 1 (2 - 1), ((a i : ℝ) ^ ((2 : ℕ).choose i))⁻¹) = (9 : ℝ)⁻¹ := by
    norm_num [a]
  rw [hsum, hprod]; norm_num

end AddressSpace

end TauCeti
