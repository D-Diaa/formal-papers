module

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases

/-!
# Generalized $(k, r)$-Cover-Free Families and Lower Bounds

This module develops generalized $(k, r)$-cover-free set families (`Finset.IsKCoverFree`), their
minimum ground-set cardinality function `Finset.kCoverFreeMin` ($C(k, r, d)$), the exact
$k = 1$ equivalence with `Finset.IsCoverFree`, basic monotonicity and embedding-invariance APIs,
an exact greedy-peeling lower bound for $(1, s + t)$-cover-free families, the classical
Erdős–Frankl–Füredi / Alon–Asodi logarithmic lower bound on $C(1, r, d)$, and a complete
combinatorial proof of the Michel–Scott lower bound (Michel and Scott, 2025):
for positive integers $k, d$ and natural numbers $s, t$ with $d \ge k + t$,
$$C(k, s + t, d) \ge \frac{1}{2 k^k} \min\{d^k, s (k + t)^k\}.$$

## Main declarations

- `Finset.IsKCoverFree`, `Finset.isKCoverFree_def`, `Finset.isKCoverFree_iff`: definition and
  characterization of $(k, r)$-cover-free families.
- `Finset.isKCoverFree_one_iff_isCoverFree`: exact equivalence between `(1, r)`-cover-free and
  `r`-cover-free families (`Finset.IsCoverFree`).
- `Finset.kCoverFreeMin`, `Finset.kCoverFreeMin_def`: minimum ground-set size $C(k, r, d)$
  admitting a $(k, r)$-cover-free family of cardinality $d$.
- `Finset.exists_isKCoverFree_card_eq_kCoverFreeMin`, `Finset.kCoverFreeMin_le_card`:
  attainment and universal lower-bound property of $C(k, r, d)$.
- `Finset.min_le_card_of_isKCoverFree_one`, `Finset.min_le_kCoverFreeMin_one`: greedy-peeling
  lower bound $C(1, s + t, d) \ge \min\{d, s (t + 1)\}$.
- `Finset.furedi_kCoverFreeMin_one_lower_bound`: logarithmic lower bound
  $C(1, r, d) > \frac{1}{128} \frac{r^2 \log d}{\log r}$ for $r \ge 2$ and $d \ge r^2$.
- `Finset.min_choose_le_two_mul_card_of_isKCoverFree`,
  `Finset.min_pow_le_two_mul_pow_mul_card_of_isKCoverFree`,
  `Finset.michelScott_kCoverFreeMin_lower_bound`: Michel–Scott lower bound on $C(k, s + t, d)$.
-/

public section

namespace Finset

/-! ### Core Definitions and Basic API -/

section Core

/-- A finite set family `ℱ` is `(k, r)`-cover-free if for every `k`-element subfamily `𝒜 ⊆ ℱ`
and every subfamily `ℬ ⊆ ℱ` disjoint from `𝒜` of cardinality at most `r`, there is an element `x`
lying in every `A ∈ 𝒜` and in no `B ∈ ℬ`. -/
def IsKCoverFree {α : Type*} (k r : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ 𝒜 : Finset (Finset α), 𝒜 ⊆ ℱ → 𝒜.card = k →
    ∀ ℬ : Finset (Finset α), ℬ ⊆ ℱ → Disjoint 𝒜 ℬ → ℬ.card ≤ r →
      ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ ∀ B ∈ ℬ, x ∉ B

/-- Definitional unfolding of `IsKCoverFree`. -/
theorem isKCoverFree_def {α : Type*} (k r : ℕ) (ℱ : Finset (Finset α)) :
    ℱ.IsKCoverFree k r ↔
      ∀ 𝒜 : Finset (Finset α), 𝒜 ⊆ ℱ → 𝒜.card = k →
        ∀ ℬ : Finset (Finset α), ℬ ⊆ ℱ → Disjoint 𝒜 ℬ → ℬ.card ≤ r →
          ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ ∀ B ∈ ℬ, x ∉ B :=
  Iff.rfl

/-- Characterization of `IsKCoverFree` via `sdiff` and `biUnion`. -/
theorem isKCoverFree_iff {α : Type*} [DecidableEq α] {k r : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.IsKCoverFree k r ↔
      ∀ 𝒜 ∈ ℱ.powersetCard k, ∀ ℬ ⊆ ℱ \ 𝒜, ℬ.card ≤ r →
        ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ x ∉ ℬ.biUnion id := by
  rw [isKCoverFree_def]
  constructor
  · intro h 𝒜 h𝒜 ℬ hℬ hℬcard
    rw [mem_powersetCard] at h𝒜
    have hℬsub : ℬ ⊆ ℱ := hℬ.trans sdiff_subset
    have hdisj : Disjoint 𝒜 ℬ := disjoint_left.mpr fun A hA hAℬ ↦ (mem_sdiff.mp (hℬ hAℬ)).2 hA
    obtain ⟨x, hx𝒜, hxℬ⟩ := h 𝒜 h𝒜.1 h𝒜.2 ℬ hℬsub hdisj hℬcard
    exact ⟨x, hx𝒜, by simpa [mem_biUnion] using hxℬ⟩
  · intro h 𝒜 h𝒜sub h𝒜card ℬ hℬsub hdisj hℬcard
    have hℬdiff : ℬ ⊆ ℱ \ 𝒜 := fun B hB ↦
      mem_sdiff.mpr ⟨hℬsub hB, disjoint_right.mp hdisj hB⟩
    obtain ⟨x, hx𝒜, hxℬ⟩ := h 𝒜 (mem_powersetCard.mpr ⟨h𝒜sub, h𝒜card⟩) ℬ hℬdiff hℬcard
    exact ⟨x, hx𝒜, fun B hB hxB ↦ hxℬ (mem_biUnion.mpr ⟨B, hB, hxB⟩)⟩

/-- A family is `(1, r)`-cover-free if and only if it is `r`-cover-free (`Finset.IsCoverFree`). -/
theorem isKCoverFree_one_iff_isCoverFree {α : Type*} {r : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.IsKCoverFree 1 r ↔ ℱ.IsCoverFree r := by
  rw [isKCoverFree_def, isCoverFree_def]
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA ℬ hℬ hℬcard ↦ ?_⟩
    · obtain ⟨x, hxA, _⟩ := h {A} (singleton_subset_iff.mpr hA) (card_singleton A)
        ∅ (empty_subset ℱ) (disjoint_empty_right _) (Nat.zero_le r)
      exact ⟨x, hxA A (mem_singleton_self A)⟩
    · have hℬsub : ℬ ⊆ ℱ := fun B hB ↦ (hℬ B hB).1
      have hdisj : Disjoint ({A} : Finset (Finset α)) ℬ :=
        disjoint_singleton_left.mpr fun hAℬ ↦ (hℬ A hAℬ).2 rfl
      obtain ⟨x, hxA, hxℬ⟩ := h {A} (singleton_subset_iff.mpr hA) (card_singleton A)
        ℬ hℬsub hdisj hℬcard
      exact ⟨x, hxA A (mem_singleton_self A), hxℬ⟩
  · intro h 𝒜 h𝒜sub h𝒜card ℬ hℬsub hdisj hℬcard
    obtain ⟨A, rfl⟩ := card_eq_one.mp h𝒜card
    have hA : A ∈ ℱ := h𝒜sub (mem_singleton_self A)
    have hℬ' : ∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A := fun B hB ↦
      ⟨hℬsub hB, fun heq ↦ disjoint_singleton_left.mp hdisj (heq ▸ hB)⟩
    obtain ⟨x, hxA, hxℬ⟩ := h.2 A hA ℬ hℬ' hℬcard
    exact ⟨x, fun C hC ↦ (mem_singleton.mp hC) ▸ hxA, hxℬ⟩

/-- The empty family is `(k, r)`-cover-free whenever `1 ≤ k`. -/
@[simp]
theorem isKCoverFree_empty {α : Type*} {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (∅ : Finset (Finset α)).IsKCoverFree k r := by
  intro 𝒜 h𝒜 h𝒜card
  have h𝒜0 : 𝒜 = ∅ := subset_empty.mp h𝒜
  subst h𝒜0
  simp at h𝒜card
  omega

/-- Any subfamily of a `(k, r)`-cover-free family is `(k, r)`-cover-free. -/
theorem IsKCoverFree.subset {α : Type*} {k r : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ.IsKCoverFree k r) (hsub : 𝒢 ⊆ ℱ) : 𝒢.IsKCoverFree k r :=
  fun 𝒜 h𝒜 h𝒜card ℬ hℬ hdisj hℬcard ↦
    hℱ 𝒜 (h𝒜.trans hsub) h𝒜card ℬ (hℬ.trans hsub) hdisj hℬcard

/-- If `ℱ` is `(k, r₂)`-cover-free and `r₁ ≤ r₂`, then `ℱ` is `(k, r₁)`-cover-free. -/
theorem IsKCoverFree.mono_right {α : Type*} {k r₁ r₂ : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsKCoverFree k r₂) (hr : r₁ ≤ r₂) : ℱ.IsKCoverFree k r₁ :=
  fun 𝒜 h𝒜 h𝒜card ℬ hℬ hdisj hℬcard ↦ hℱ 𝒜 h𝒜 h𝒜card ℬ hℬ hdisj (hℬcard.trans hr)

/-- Mapping a family along an embedding `f : α ↪ β` preserves and reflects `IsKCoverFree`
whenever `1 ≤ k`. -/
theorem isKCoverFree_map_embedding_iff {α β : Type*} {k r : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsKCoverFree k r ↔ ℱ.IsKCoverFree k r := by
  classical
  let F : Finset α ↪ Finset β := (Finset.mapEmbedding f).toEmbedding
  have hF_apply : ∀ A : Finset α, F A = A.map f := fun _ ↦ rfl
  constructor
  · intro h 𝒜 h𝒜sub h𝒜card ℬ hℬsub hdisj hℬcard
    have h𝒜map : 𝒜.map F ⊆ ℱ.map F := map_subset_map.mpr h𝒜sub
    have hℬmap : ℬ.map F ⊆ ℱ.map F := map_subset_map.mpr hℬsub
    have hdisj' : Disjoint (𝒜.map F) (ℬ.map F) := disjoint_left.mpr fun C hC1 hC2 ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hC1
      obtain ⟨B, hB, hAB⟩ := mem_map.mp hC2
      exact disjoint_left.mp hdisj hA (F.injective hAB ▸ hB)
    obtain ⟨y, hy𝒜, hyℬ⟩ := h (𝒜.map F) h𝒜map (by simpa [card_map] using h𝒜card)
      (ℬ.map F) hℬmap hdisj' (by simpa [card_map] using hℬcard)
    obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < 𝒜.card)
    have hyA₀ : y ∈ A₀.map f := by
      simpa [hF_apply] using hy𝒜 (F A₀) (mem_map.mpr ⟨A₀, hA₀, rfl⟩)
    obtain ⟨x, _, rfl⟩ := mem_map.mp hyA₀
    refine ⟨x, fun A hA ↦ ?_, fun B hB hxB ↦ ?_⟩
    · have hfx : f x ∈ A.map f := by
        simpa [hF_apply] using hy𝒜 (F A) (mem_map.mpr ⟨A, hA, rfl⟩)
      exact (mem_map' f).mp hfx
    · exact hyℬ (F B) (mem_map.mpr ⟨B, hB, rfl⟩) (by simpa [hF_apply] using (mem_map' f).mpr hxB)
  · intro h 𝒜' h𝒜'sub h𝒜'card ℬ' hℬ'sub hdisj' hℬ'card
    let 𝒜 : Finset (Finset α) := ℱ.filter fun A ↦ F A ∈ 𝒜'
    let ℬ : Finset (Finset α) := ℱ.filter fun B ↦ F B ∈ ℬ'
    have h𝒜_map : 𝒜.map F = 𝒜' := by
      ext C; simp only [𝒜, mem_map, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hC⟩, heq⟩ ↦ heq ▸ hC, fun hC ↦ ?_⟩
      obtain ⟨A, hA, rfl⟩ := mem_map.mp (h𝒜'sub hC)
      exact ⟨A, ⟨hA, hC⟩, rfl⟩
    have hℬ_map : ℬ.map F = ℬ' := by
      ext C; simp only [ℬ, mem_map, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hC⟩, heq⟩ ↦ heq ▸ hC, fun hC ↦ ?_⟩
      obtain ⟨B, hB, rfl⟩ := mem_map.mp (hℬ'sub hC)
      exact ⟨B, ⟨hB, hC⟩, rfl⟩
    have hdisj : Disjoint 𝒜 ℬ := disjoint_left.mpr fun A hA1 hA2 ↦
      disjoint_left.mp hdisj' (mem_filter.mp hA1).2 (mem_filter.mp hA2).2
    obtain ⟨x, hx𝒜, hxℬ⟩ := h 𝒜 (filter_subset _ _) (by simpa [← h𝒜_map, card_map] using h𝒜'card)
      ℬ (filter_subset _ _) hdisj (by simpa [← hℬ_map, card_map] using hℬ'card)
    refine ⟨f x, fun C hC ↦ ?_, fun C hC hfxC ↦ ?_⟩
    · obtain ⟨A, hA, rfl⟩ := mem_map.mp (h𝒜'sub hC)
      exact (mem_map' f).mpr (hx𝒜 A (mem_filter.mpr ⟨hA, hC⟩))
    · obtain ⟨B, hB, rfl⟩ := mem_map.mp (hℬ'sub hC)
      exact hxℬ B (mem_filter.mpr ⟨hB, hC⟩) ((mem_map' f).mp (by simpa [hF_apply] using hfxC))

/-- Mapping a `(k, r)`-cover-free family along an embedding preserves `IsKCoverFree` for `1 ≤ k`. -/
theorem IsKCoverFree.image_embedding {α β : Type*} {k r : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsKCoverFree k r) (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsKCoverFree k r :=
  (isKCoverFree_map_embedding_iff hk f).mpr hℱ

/-- Concrete construction witnessing a `(k, r)`-cover-free family of cardinality `d` for any
`1 ≤ k` and `r : ℕ`. -/
private theorem exists_isKCoverFree_fin (k r d : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsKCoverFree k r ∧ ℱ.card = d := by
  classical
  let fam : Fin d → Finset (Finset (Fin d) ⊕ Fin d) := fun i ↦
    (((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun S ↦ i ∈ S)).image Sum.inl ∪
      {Sum.inr i}
  have hfam_inj : Function.Injective fam := fun i j hij ↦ by
    have hmem : Sum.inr i ∈ fam j := by rw [← hij]; simp [fam]
    simp only [fam, mem_union, mem_image, mem_singleton, reduceCtorEq, and_false, exists_false,
      false_or, Sum.inr.injEq] at hmem
    exact hmem
  let ℱX : Finset (Finset (Finset (Fin d) ⊕ Fin d)) := Finset.univ.image fam
  have hℱX_card : ℱX.card = d := by
    rw [card_image_of_injective _ hfam_inj, card_univ, Fintype.card_fin]
  have hℱX_cf : ℱX.IsKCoverFree k r := by
    intro 𝒜 h𝒜sub h𝒜card ℬ hℬsub hdisj _
    let K : Finset (Fin d) := Finset.univ.filter fun i ↦ fam i ∈ 𝒜
    have hK_image : K.image fam = 𝒜 := by
      ext A; simp only [K, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hA ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp (h𝒜sub hA)
      exact ⟨i, hA, rfl⟩
    have hK_card : K.card = k := by
      rw [← card_image_of_injective K hfam_inj, hK_image, h𝒜card]
    refine ⟨Sum.inl K, fun A hA ↦ ?_, fun B hB hKB ↦ ?_⟩
    · obtain ⟨i, hiK, rfl⟩ := mem_image.mp (hK_image.symm ▸ hA)
      simp only [fam, mem_union, mem_image, mem_filter, mem_powersetCard, subset_univ, true_and,
        mem_singleton, reduceCtorEq, or_false]
      exact ⟨K, ⟨hK_card, hiK⟩, rfl⟩
    · obtain ⟨j, _, rfl⟩ := mem_image.mp (hℬsub hB)
      simp only [fam, mem_union, mem_image, mem_filter, mem_powersetCard, subset_univ, true_and,
        mem_singleton, reduceCtorEq, or_false] at hKB
      obtain ⟨K', ⟨_, hjK'⟩, hK'eq⟩ := hKB
      have hKeq : K' = K := Sum.inl.inj hK'eq
      have hjK : j ∈ K := hKeq ▸ hjK'
      have hfam_in_𝒜 : fam j ∈ 𝒜 := (mem_filter.mp hjK).2
      exact disjoint_left.mp hdisj hfam_in_𝒜 hB
  let e : (Finset (Fin d) ⊕ Fin d) ≃ Fin (Fintype.card (Finset (Fin d) ⊕ Fin d)) :=
    Fintype.equivFin _
  exact ⟨Fintype.card (Finset (Fin d) ⊕ Fin d),
    ℱX.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    hℱX_cf.image_embedding hk e.toEmbedding, by simpa [card_map] using hℱX_card⟩

/-- Nontrivial positive and negative witnesses for `IsKCoverFree` on `Fin 3` with `k = 2`. -/
theorem exists_isKCoverFree_and_not_isKCoverFree_fin_three :
    (∃ ℱ : Finset (Finset (Fin 3)), ℱ.IsKCoverFree 2 1 ∧ ℱ.card = 3) ∧
      (∃ ℱ : Finset (Finset (Fin 3)), ¬ ℱ.IsKCoverFree 2 1 ∧ ℱ.card = 3) := by
  constructor
  · let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    refine ⟨ℱ, ?_, by decide⟩
    intro 𝒜 h𝒜 h𝒜card ℬ hℬ hdisj _
    have h𝒜_cases : 𝒜 = {{0, 1}, {0, 2}} ∨ 𝒜 = {{0, 1}, {1, 2}} ∨ 𝒜 = {{0, 2}, {1, 2}} := by
      have : ∀ S ⊆ ℱ, S.card = 2 →
          S = {{0, 1}, {0, 2}} ∨ S = {{0, 1}, {1, 2}} ∨ S = {{0, 2}, {1, 2}} := by decide
      exact this 𝒜 h𝒜 h𝒜card
    rcases h𝒜_cases with rfl | rfl | rfl
    · refine ⟨(0 : Fin 3), by decide, fun B hB ↦ ?_⟩
      have hB' : B ∈ ℱ \ {{0, 1}, {0, 2}} := mem_sdiff.mpr ⟨hℬ hB, disjoint_right.mp hdisj hB⟩
      have hB_eq : B = {1, 2} := by
        have : ∀ C ∈ ℱ \ {{0, 1}, {0, 2}}, C = {1, 2} := by decide
        exact this B hB'
      subst hB_eq; decide
    · refine ⟨(1 : Fin 3), by decide, fun B hB ↦ ?_⟩
      have hB' : B ∈ ℱ \ {{0, 1}, {1, 2}} := mem_sdiff.mpr ⟨hℬ hB, disjoint_right.mp hdisj hB⟩
      have hB_eq : B = {0, 2} := by
        have : ∀ C ∈ ℱ \ {{0, 1}, {1, 2}}, C = {0, 2} := by decide
        exact this B hB'
      subst hB_eq; decide
    · refine ⟨(2 : Fin 3), by decide, fun B hB ↦ ?_⟩
      have hB' : B ∈ ℱ \ {{0, 2}, {1, 2}} := mem_sdiff.mpr ⟨hℬ hB, disjoint_right.mp hdisj hB⟩
      have hB_eq : B = {0, 1} := by
        have : ∀ C ∈ ℱ \ {{0, 2}, {1, 2}}, C = {0, 1} := by decide
        exact this B hB'
      subst hB_eq; decide
  · let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {0, 1, 2}}
    refine ⟨ℱ, fun h ↦ ?_, by decide⟩
    obtain ⟨x, hxA, hxB⟩ := h {{0, 1}, {0, 2}} (by decide) (by decide) {{0, 1, 2}}
      (by decide) (by decide) (by decide)
    have h01 : x ∈ ({0, 1} : Finset (Fin 3)) := hxA {0, 1} (by decide)
    have h02 : x ∈ ({0, 2} : Finset (Fin 3)) := hxA {0, 2} (by decide)
    have h012 : x ∉ ({0, 1, 2} : Finset (Fin 3)) := hxB {0, 1, 2} (by decide)
    fin_cases x <;> simp_all

end Core

/-! ### Minimum Ground-Set Size `kCoverFreeMin` -/

section MinGroundSet

/-- The minimum ground-set cardinality `C(k, r, d)` such that there exists a `(k, r)`-cover-free
family of cardinality `d` on `Fin n` (defaulting to `0` if no such `n` exists). -/
noncomputable def kCoverFreeMin (k r d : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsKCoverFree k r ∧ ℱ.card = d}

/-- Definitional unfolding of `kCoverFreeMin`. -/
theorem kCoverFreeMin_def (k r d : ℕ) :
    kCoverFreeMin k r d =
      sInf {n : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsKCoverFree k r ∧ ℱ.card = d} := by
  rfl

/-- For `1 ≤ k`, `kCoverFreeMin k r d` is attained by a `(k, r)`-cover-free family of cardinality
`d` on `Fin (kCoverFreeMin k r d)`. -/
theorem exists_isKCoverFree_card_eq_kCoverFreeMin {k : ℕ} (hk : 1 ≤ k) (r d : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (kCoverFreeMin k r d))), ℱ.IsKCoverFree k r ∧ ℱ.card = d := by
  have hne : {n : ℕ | ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsKCoverFree k r ∧ ℱ.card = d}.Nonempty :=
    exists_isKCoverFree_fin k r d hk
  exact Nat.sInf_mem hne

/-- Any `(k, r)`-cover-free family of cardinality `d` on `Fin n` witnesses
`kCoverFreeMin k r d ≤ n`. -/
theorem kCoverFreeMin_le_of_fin {k r d n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsKCoverFree k r) (hcard : ℱ.card = d) :
    kCoverFreeMin k r d ≤ n :=
  Nat.sInf_le ⟨ℱ, hℱ, hcard⟩

/-- Any `(k, r)`-cover-free family of cardinality `d` on a finite type `α` witnesses
`kCoverFreeMin k r d ≤ Fintype.card α` whenever `1 ≤ k`. -/
theorem kCoverFreeMin_le_card {α : Type*} [Fintype α] {k r d : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsKCoverFree k r) (hcard : ℱ.card = d) :
    kCoverFreeMin k r d ≤ Fintype.card α := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact kCoverFreeMin_le_of_fin (hℱ.image_embedding hk e.toEmbedding)
    (by simpa [card_map] using hcard)

/-- `kCoverFreeMin k r d` is monotone in `r` for `1 ≤ k`. -/
theorem kCoverFreeMin_mono_r {k r₁ r₂ d : ℕ} (hk : 1 ≤ k) (hr : r₁ ≤ r₂) :
    kCoverFreeMin k r₁ d ≤ kCoverFreeMin k r₂ d := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isKCoverFree_card_eq_kCoverFreeMin hk r₂ d
  exact kCoverFreeMin_le_of_fin (hℱ.mono_right hr) hcard

/-- `kCoverFreeMin k r d` is monotone in `d` for `1 ≤ k`. -/
theorem kCoverFreeMin_mono_d {k r d₁ d₂ : ℕ} (hk : 1 ≤ k) (hd : d₁ ≤ d₂) :
    kCoverFreeMin k r d₁ ≤ kCoverFreeMin k r d₂ := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isKCoverFree_card_eq_kCoverFreeMin hk r d₂
  obtain ⟨𝒢, h𝒢sub, h𝒢card⟩ := exists_subset_card_eq (hcard.symm ▸ hd)
  exact kCoverFreeMin_le_of_fin (hℱ.subset h𝒢sub) h𝒢card

end MinGroundSet

/-! ### Greedy Peeling and Logarithmic Lower Bounds for $k = 1$ -/

section GreedyAndLogOne

/-- Single-set peeling step for `(1, r + 1)`-cover-free families (`1 ≤ r`): removing a member
`A ∈ ℱ` and projecting all remaining sets onto `U \ A` preserves cardinality `ℱ.card - 1` and
yields a `(1, r)`-cover-free family. -/
private theorem peel_step_one {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {U : Finset α} {ℱ : Finset (Finset α)} (hsub : ∀ B ∈ ℱ, B ⊆ U)
    (hcf : ℱ.IsKCoverFree 1 (r + 1)) {A : Finset α} (hA : A ∈ ℱ) :
    let ℱ' := (ℱ.erase A).image (fun F ↦ F \ A)
    (∀ B ∈ ℱ', B ⊆ U \ A) ∧ ℱ'.IsKCoverFree 1 r ∧ ℱ'.card = ℱ.card - 1 := by
  intro ℱ'
  have hinj : Set.InjOn (fun F : Finset α ↦ F \ A) (ℱ.erase A : Set (Finset α)) := by
    intro F₁ hF₁ F₂ hF₂ heq
    rw [mem_coe, mem_erase] at hF₁ hF₂
    by_contra hne
    have hℬsub : ({A, F₂} : Finset (Finset α)) ⊆ ℱ := by
      intro B hB; simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl; exacts [hA, hF₂.2]
    have hdisj : Disjoint ({F₁} : Finset (Finset α)) {A, F₂} := by
      rw [disjoint_singleton_left]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hF₁.1, hne⟩
    have hℬcard : ({A, F₂} : Finset (Finset α)).card ≤ r + 1 := by
      have h2 : ({A, F₂} : Finset (Finset α)).card ≤ 2 := card_le_two
      omega
    obtain ⟨x, hxF₁, hxℬ⟩ := hcf {F₁} (singleton_subset_iff.mpr hF₁.2)
      (card_singleton F₁) {A, F₂} hℬsub hdisj hℬcard
    have hx1 : x ∈ F₁ \ A :=
      mem_sdiff.mpr ⟨hxF₁ F₁ (mem_singleton_self F₁), hxℬ A (mem_insert_self A _)⟩
    have hx2 : x ∈ F₂ \ A := by dsimp only at heq; rwa [← heq]
    exact hxℬ F₂ (mem_insert_of_mem (mem_singleton_self F₂)) (mem_sdiff.mp hx2).1
  refine ⟨fun B hB ↦ ?_, ?_, ?_⟩
  · obtain ⟨F, hF, rfl⟩ := mem_image.mp hB
    exact sdiff_subset_sdiff (hsub F (mem_erase.mp hF).2) Subset.rfl
  · intro 𝒜 h𝒜sub h𝒜card ℬ hℬsub hdisj hℬcard
    obtain ⟨B₀, rfl⟩ := card_eq_one.mp h𝒜card
    obtain ⟨F₀, hF₀, rfl⟩ := mem_image.mp (h𝒜sub (mem_singleton_self _))
    have hF₀e := mem_erase.mp hF₀
    let ℬpre : Finset (Finset α) := (ℱ.erase A).filter fun F ↦ F \ A ∈ ℬ
    have hℬpre_img : ℬpre.image (fun F ↦ F \ A) = ℬ := by
      ext C; simp only [ℬpre, mem_image, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hC⟩, heq⟩ ↦ heq ▸ hC, fun hC ↦ ?_⟩
      obtain ⟨F, hF, rfl⟩ := mem_image.mp (hℬsub hC)
      exact ⟨F, ⟨hF, hC⟩, rfl⟩
    have hℬpre_card : ℬpre.card = ℬ.card := by
      rw [← hℬpre_img]
      exact (card_image_of_injOn (hinj.mono (fun F hF ↦
        mem_coe.mpr (filter_subset _ _ (mem_coe.mp hF))))).symm
    let ℬfull : Finset (Finset α) := insert A ℬpre
    have hℬfull_sub : ℬfull ⊆ ℱ := insert_subset hA
      ((filter_subset _ _).trans (erase_subset A ℱ))
    have hdisj_full : Disjoint ({F₀} : Finset (Finset α)) ℬfull := by
      rw [disjoint_singleton_left]
      intro hmem
      rcases mem_insert.mp hmem with rfl | hmem'
      · exact hF₀e.1 rfl
      · exact disjoint_singleton_left.mp hdisj (mem_filter.mp hmem').2
    have hℬfull_card : ℬfull.card ≤ r + 1 := by
      have h1 : ℬfull.card ≤ ℬpre.card + 1 := card_insert_le A ℬpre
      omega
    obtain ⟨x, hxF₀, hxfull⟩ := hcf {F₀} (singleton_subset_iff.mpr hF₀e.2)
      (card_singleton F₀) ℬfull hℬfull_sub hdisj_full hℬfull_card
    refine ⟨x, fun D hD ↦ ?_, fun C hC hxC ↦ ?_⟩
    · rw [mem_singleton.mp hD]
      exact mem_sdiff.mpr ⟨hxF₀ F₀ (mem_singleton_self F₀), hxfull A (mem_insert_self A _)⟩
    · obtain ⟨F, hF, rfl⟩ := mem_image.mp (hℬsub hC)
      exact hxfull F (mem_insert_of_mem (mem_filter.mpr ⟨hF, hC⟩)) (mem_sdiff.mp hxC).1
  · rw [card_image_of_injOn hinj, card_erase_of_mem hA]

/-- Private-element injection when every member of a `(1, r)`-cover-free family has size `≤ r`. -/
private theorem card_le_of_forall_card_le_one {α : Type*} {r : ℕ}
    {U : Finset α} {ℱ : Finset (Finset α)} (hsub : ∀ A ∈ ℱ, A ⊆ U)
    (hcf : ℱ.IsKCoverFree 1 r) (hsmall : ∀ A ∈ ℱ, A.card ≤ r) :
    ℱ.card ≤ U.card := by
  classical
  have hpriv : ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B := by
    intro A hA
    by_contra hall
    push Not at hall
    let witness : α → Finset α := fun x ↦
      if h : ∃ B ∈ ℱ, B ≠ A ∧ x ∈ B then Classical.choose h else ∅
    have hwit_eq : ∀ x (hex : ∃ B ∈ ℱ, B ≠ A ∧ x ∈ B), witness x = Classical.choose hex :=
      fun x hex ↦ dite_eq_left_of_eq_true (eq_true hex)
    let ℬ : Finset (Finset α) := A.image witness
    have hℬsub : ℬ ⊆ ℱ := by
      intro B hB
      obtain ⟨x, hxA, rfl⟩ := mem_image.mp hB
      obtain ⟨C, hC, hCA, hxC⟩ := hall x hxA
      rw [hwit_eq x ⟨C, hC, hCA, hxC⟩]
      exact (Classical.choose_spec (p := fun B ↦ B ∈ ℱ ∧ B ≠ A ∧ x ∈ B) ⟨C, hC, hCA, hxC⟩).1
    have hdisj : Disjoint ({A} : Finset (Finset α)) ℬ := by
      rw [disjoint_singleton_left]
      intro hAℬ
      obtain ⟨x, hxA, hwx⟩ := mem_image.mp hAℬ
      obtain ⟨C, hC, hCA, hxC⟩ := hall x hxA
      have hex : ∃ B ∈ ℱ, B ≠ A ∧ x ∈ B := ⟨C, hC, hCA, hxC⟩
      rw [hwit_eq x hex] at hwx
      exact (Classical.choose_spec hex).2.1 hwx
    have hℬcard : ℬ.card ≤ r := card_image_le.trans (hsmall A hA)
    obtain ⟨x, hxA, hxℬ⟩ := hcf {A} (singleton_subset_iff.mpr hA) (card_singleton A)
      ℬ hℬsub hdisj hℬcard
    have hxA' : x ∈ A := hxA A (mem_singleton_self A)
    obtain ⟨C, hC, hCA, hxC⟩ := hall x hxA'
    have hex : ∃ B ∈ ℱ, B ≠ A ∧ x ∈ B := ⟨C, hC, hCA, hxC⟩
    have hx_in : x ∈ witness x := by
      rw [hwit_eq x hex]; exact (Classical.choose_spec hex).2.2
    exact hxℬ (witness x) (mem_image_of_mem witness hxA') hx_in
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · simp
  · obtain ⟨A₀, hA₀⟩ := hℱne
    obtain ⟨x₀, _, _⟩ := hpriv A₀ hA₀
    let g : Finset α → α := fun A ↦ if h : A ∈ ℱ then Classical.choose (hpriv A h) else x₀
    have hg_eq : ∀ A (hA : A ∈ ℱ), g A = Classical.choose (hpriv A hA) := fun A hA ↦
      dite_eq_left_of_eq_true (eq_true hA)
    have hg_mem : ∀ A ∈ ℱ, g A ∈ U := fun A hA ↦ by
      rw [hg_eq A hA]; exact hsub A hA (Classical.choose_spec (hpriv A hA)).1
    have hg_inj : Set.InjOn g (ℱ : Set (Finset α)) := by
      intro A hA B hB heq
      rw [mem_coe] at hA hB
      by_contra hne
      have hxA : g A ∈ A := by rw [hg_eq A hA]; exact (Classical.choose_spec (hpriv A hA)).1
      have hxB : g B ∉ A := by
        rw [hg_eq B hB]; exact (Classical.choose_spec (hpriv B hB)).2 A hA hne
      exact hxB (heq ▸ hxA)
    calc ℱ.card = (ℱ.image g).card := (card_image_of_injOn hg_inj).symm
      _ ≤ U.card := card_le_card (image_subset_iff.mpr hg_mem)

/-- Greedy peeling lower bound for `(1, s + t)`-cover-free families: any `(1, s + t)`-cover-free
family of subsets of a finite set `U` satisfies `min ℱ.card (s * (t + 1)) ≤ U.card`. -/
private theorem min_le_card_sub_of_isKCoverFree_one {α : Type*} (s t : ℕ) :
    ∀ (U : Finset α) (ℱ : Finset (Finset α)),
      (∀ A ∈ ℱ, A ⊆ U) → ℱ.IsKCoverFree 1 (s + t) →
        min ℱ.card (s * (t + 1)) ≤ U.card := by
  classical
  induction s with
  | zero => intro _ _ _ _; simp
  | succ s ih =>
    intro U ℱ hsub hcf
    by_cases hbig : ∃ A ∈ ℱ, t + 1 ≤ A.card
    · obtain ⟨A, hA, hAcard⟩ := hbig
      by_cases hst : s + t = 0
      · have hs0 : s = 0 := by omega
        have ht0 : t = 0 := by omega
        subst hs0; subst ht0
        have h1 : 1 ≤ U.card := hAcard.trans (card_le_card (hsub A hA))
        omega
      · have hcf' : ℱ.IsKCoverFree 1 ((s + t) + 1) := by
          have : s + 1 + t = (s + t) + 1 := by omega
          rwa [this] at hcf
        obtain ⟨hℱ'_sub, hℱ'_cf, hℱ'_card⟩ :=
          peel_step_one (r := s + t) (by omega) hsub hcf' hA
        have hih := ih (U \ A) ((ℱ.erase A).image (fun F ↦ F \ A)) hℱ'_sub hℱ'_cf
        have hU_split : (U \ A).card + A.card = U.card := card_sdiff_add_card_eq_card (hsub A hA)
        rw [hℱ'_card] at hih
        have h1 : (s + 1) * (t + 1) = (t + 1) + s * (t + 1) := by ring
        omega
    · push Not at hbig
      have hle := card_le_of_forall_card_le_one hsub hcf fun A hA ↦ by
        have := hbig A hA; omega
      exact (min_le_left _ _).trans hle

/-- Greedy peeling bound for `(1, s + t)`-cover-free families on a finite type `α`:
`min ℱ.card (s * (t + 1)) ≤ Fintype.card α`. -/
theorem min_le_card_of_isKCoverFree_one {α : Type*} [Fintype α] {s t : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsKCoverFree 1 (s + t)) :
    min ℱ.card (s * (t + 1)) ≤ Fintype.card α := by
  classical
  simpa [Finset.card_univ] using
    min_le_card_sub_of_isKCoverFree_one s t Finset.univ ℱ (fun _ _ ↦ subset_univ _) hℱ

/-- Greedy peeling lower bound on `C(1, s + t, d)`:
`min d (s * (t + 1)) ≤ kCoverFreeMin 1 (s + t) d`. -/
theorem min_le_kCoverFreeMin_one (s t d : ℕ) :
    min d (s * (t + 1)) ≤ kCoverFreeMin 1 (s + t) d := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isKCoverFree_card_eq_kCoverFreeMin (k := 1) le_rfl (s + t) d
  have h := min_le_card_of_isKCoverFree_one hℱ
  simpa [hcard, Fintype.card_fin] using h

/-- Iterated peeling of large sets: if `U.card < (q + 1) * (k + 1)`, peeling at most `q` sets of
residual size `≥ k + 1` leaves a `(1, m)`-cover-free family of cardinality `≥ ℱ.card - q` whose
members all have cardinality `≤ k`. -/
private theorem exists_peeled_small_members {α : Type*} {q m k : ℕ}
    (hm : 1 ≤ m) :
    ∀ (U : Finset α) (ℱ : Finset (Finset α)),
      U.card < (q + 1) * (k + 1) →
      (∀ B ∈ ℱ, B ⊆ U) →
      ℱ.IsKCoverFree 1 (q + m) →
      ∃ U' ⊆ U, ∃ ℱ' : Finset (Finset α),
        (∀ B ∈ ℱ', B ⊆ U') ∧ ℱ'.IsKCoverFree 1 m ∧
        ℱ.card ≤ ℱ'.card + q ∧ ∀ B ∈ ℱ', B.card ≤ k := by
  classical
  induction q with
  | zero =>
    intro U ℱ hU hsub hcf
    by_cases hbig : ∃ A ∈ ℱ, k + 1 ≤ A.card
    · obtain ⟨A, hA, hAcard⟩ := hbig
      have hle : A.card ≤ U.card := card_le_card (hsub A hA)
      omega
    · push Not at hbig
      exact ⟨U, Subset.rfl, ℱ, hsub, by simpa using hcf, by omega,
        fun B hB ↦ Nat.lt_succ_iff.mp (hbig B hB)⟩
  | succ q ih =>
    intro U ℱ hU hsub hcf
    by_cases hbig : ∃ A ∈ ℱ, k + 1 ≤ A.card
    · obtain ⟨A, hA, hAcard⟩ := hbig
      have hcf' : ℱ.IsKCoverFree 1 ((q + m) + 1) := by
        have : q + 1 + m = (q + m) + 1 := by omega
        rwa [this] at hcf
      obtain ⟨hsub1, hcf1, hcard1⟩ := peel_step_one (r := q + m) (by omega) hsub hcf' hA
      have hU_split : (U \ A).card + A.card = U.card := card_sdiff_add_card_eq_card (hsub A hA)
      have hU' : (U \ A).card < (q + 1) * (k + 1) := by nlinarith
      obtain ⟨U'', hU''sub, ℱ'', hsub2, hcf2, hcard2, hsmall⟩ :=
        ih (U \ A) ((ℱ.erase A).image (fun F ↦ F \ A)) hU' hsub1 hcf1
      exact ⟨U'', hU''sub.trans sdiff_subset, ℱ'', hsub2, hcf2, by omega, hsmall⟩
    · push Not at hbig
      exact ⟨U, Subset.rfl, ℱ, hsub, hcf.mono_right (by omega), by omega,
        fun B hB ↦ Nat.lt_succ_iff.mp (hbig B hB)⟩

/-- In a `(1, m)`-cover-free family (`1 ≤ m`), every member `A ∈ ℱ` of size `≤ k` contains a
nonempty private subset `W ⊆ A` of size `≤ k / m + 1` contained in no other member of `ℱ`. -/
private theorem exists_private_subset_furedi {α : Type*} {m k : ℕ}
    (hm : 1 ≤ m) {ℱ : Finset (Finset α)} (hcf : ℱ.IsKCoverFree 1 m)
    {A : Finset α} (hA : A ∈ ℱ) (hAcard : A.card ≤ k) :
    ∃ W ⊆ A, W.Nonempty ∧ W.card ≤ k / m + 1 ∧ ∀ B ∈ ℱ, B ≠ A → ¬ W ⊆ B := by
  classical
  let w : ℕ := k / m + 1
  have hw_pos : 1 ≤ w := Nat.succ_pos _
  have hmw : k < m * w := by
    have hdiv := Nat.div_add_mod k m
    have hmod : k % m < m := Nat.mod_lt k (by omega)
    dsimp [w]; nlinarith
  have huncov : ∀ ℬ ⊆ ℱ.erase A, ℬ.card ≤ m → ∃ x ∈ A, ∀ B ∈ ℬ, x ∉ B := by
    intro ℬ hℬ hℬcard
    have hℬsub : ℬ ⊆ ℱ := hℬ.trans (erase_subset A ℱ)
    have hdisj : Disjoint ({A} : Finset (Finset α)) ℬ :=
      disjoint_singleton_left.mpr fun hAℬ ↦ (mem_erase.mp (hℬ hAℬ)).1 rfl
    obtain ⟨x, hxA, hxℬ⟩ := hcf {A} (singleton_subset_iff.mpr hA) (card_singleton A)
      ℬ hℬsub hdisj hℬcard
    exact ⟨x, hxA A (mem_singleton_self A), hxℬ⟩
  by_cases hAsmall : A.card ≤ w
  · obtain ⟨x₀, hx₀A, _⟩ := huncov ∅ (empty_subset _) (Nat.zero_le m)
    refine ⟨A, Subset.rfl, ⟨x₀, hx₀A⟩, hAsmall, fun B hB hBne hAB ↦ ?_⟩
    obtain ⟨y, hyA, hyB⟩ := huncov {B} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hBne, hB⟩))
      (by simp; omega)
    exact hyB B (mem_singleton_self B) (hAB hyA)
  · push Not at hAsmall
    by_contra hall
    push Not at hall
    have hstep : ∀ j ≤ m, ∃ ℬ ⊆ ℱ.erase A, ℬ.card ≤ j ∧
        ((A \ ℬ.biUnion id) = ∅ ∨ (A \ ℬ.biUnion id).card + j * w ≤ A.card) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨∅, empty_subset _, le_rfl, Or.inr (by simp)⟩
      | succ j ih =>
        intro hjm
        obtain ⟨ℬ, hℬsub, hℬcard, hℬrem⟩ := ih (by omega)
        let R : Finset α := A \ ℬ.biUnion id
        rcases hℬrem with hR0 | hRcard
        · exact ⟨ℬ, hℬsub, hℬcard.trans (Nat.le_succ j), Or.inl hR0⟩
        · rcases R.eq_empty_or_nonempty with hR0 | hRne
          · exact ⟨ℬ, hℬsub, hℬcard.trans (Nat.le_succ j), Or.inl hR0⟩
          · by_cases hRlt : R.card < w
            · obtain ⟨B, hB, hBne, hRB⟩ := hall R sdiff_subset hRne (le_of_lt hRlt)
              have h_empty : A \ (insert B ℬ).biUnion id = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                intro x hx
                obtain ⟨hxA, hxnot⟩ := mem_sdiff.mp hx
                rw [mem_biUnion] at hxnot
                by_cases hxU : ∃ C ∈ ℬ, x ∈ C
                · obtain ⟨C, hC, hxC⟩ := hxU
                  exact hxnot ⟨C, mem_insert_of_mem hC, hxC⟩
                · have hxR : x ∈ R := mem_sdiff.mpr ⟨hxA, by simpa [mem_biUnion] using hxU⟩
                  exact hxnot ⟨B, mem_insert_self B ℬ, hRB hxR⟩
              exact ⟨insert B ℬ, insert_subset (mem_erase.mpr ⟨hBne, hB⟩) hℬsub,
                (card_insert_le B ℬ).trans (Nat.add_le_add_right hℬcard 1), Or.inl h_empty⟩
            · push Not at hRlt
              obtain ⟨W, hWR, hWcard⟩ := exists_subset_card_eq hRlt
              have hWne : W.Nonempty := card_pos.mp (hWcard ▸ hw_pos)
              obtain ⟨B, hB, hBne, hWB⟩ := hall W (hWR.trans sdiff_subset) hWne (le_of_eq hWcard)
              have hsub_R : A \ (insert B ℬ).biUnion id ⊆ R \ W := by
                intro x hx
                obtain ⟨hxA, hxnot⟩ := mem_sdiff.mp hx
                rw [mem_biUnion] at hxnot
                refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxA, ?_⟩, fun hxW ↦ ?_⟩
                · rw [mem_biUnion]
                  rintro ⟨C, hC, hxC⟩
                  exact hxnot ⟨C, mem_insert_of_mem hC, hxC⟩
                · exact hxnot ⟨B, mem_insert_self B ℬ, hWB hxW⟩
              have hrem' : (A \ (insert B ℬ).biUnion id).card + (j + 1) * w ≤ A.card := by
                have h1 : (A \ (insert B ℬ).biUnion id).card ≤ R.card - w := by
                  have hle := card_le_card hsub_R
                  rw [card_sdiff_of_subset hWR, hWcard] at hle
                  exact hle
                have hR_eq : R.card = (A \ ℬ.biUnion id).card := rfl
                rw [← hR_eq] at hRcard
                have h2 : (j + 1) * w = j * w + w := by ring
                omega
              exact ⟨insert B ℬ, insert_subset (mem_erase.mpr ⟨hBne, hB⟩) hℬsub,
                (card_insert_le B ℬ).trans (Nat.add_le_add_right hℬcard 1), Or.inr hrem'⟩
    obtain ⟨ℬ, hℬsub, hℬcard, hℬrem⟩ := hstep m le_rfl
    obtain ⟨x, hxA, hx_not⟩ := huncov ℬ hℬsub hℬcard
    have hxR : x ∈ A \ ℬ.biUnion id :=
      mem_sdiff.mpr ⟨hxA, by simpa [mem_biUnion] using hx_not⟩
    rcases hℬrem with hR0 | hRcard
    · rw [hR0] at hxR; exact notMem_empty x hxR
    · have h1 : 1 ≤ (A \ ℬ.biUnion id).card := card_pos.mpr ⟨x, hxR⟩
      omega

/-- Exponential-tilting binomial prefix bound: for `1 ≤ w ≤ N`,
`∑ i ∈ Iic w, (N.choose i : ℝ) ≤ (Real.exp 1 * N / w) ^ w`. -/
private theorem sum_Iic_choose_le_pow {w N : ℕ} (hw : 1 ≤ w) (hwN : w ≤ N) :
    (∑ i ∈ Iic w, (N.choose i : ℝ)) ≤ (Real.exp 1 * (N : ℝ) / (w : ℝ)) ^ w := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (w : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hw_pos hN_pos
  have hx_le_one : x ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hwN)
  have h1 : x ^ w * ∑ i ∈ Iic w, (N.choose i : ℝ) ≤ Real.exp 1 ^ w := by
    calc
      x ^ w * ∑ i ∈ Iic w, (N.choose i : ℝ)
          = ∑ i ∈ Iic w, (N.choose i : ℝ) * x ^ w := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ i ∈ Iic w, (N.choose i : ℝ) * x ^ i := sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hx_pos.le hx_le_one (mem_Iic.mp hi)) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (N + 1), (N.choose i : ℝ) * x ^ i := by
            refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ by positivity
            rw [mem_range]; have := mem_Iic.mp hi; omega
      _ = (x + 1) ^ N := by
            rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
      _ ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
      _ = Real.exp ((N : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((w : ℝ) * 1) := by congr 1; simp only [x]; field_simp
      _ = Real.exp 1 ^ w := by rw [Real.exp_nat_mul]
  refine ((le_div_iff₀' (pow_pos hx_pos w)).mpr h1).trans_eq ?_
  rw [← div_pow]; congr 1; simp only [x]; field_simp

/-- Cardinality bound on subsets of `U` of size at most `w` (`1 ≤ w ≤ U.card`). -/
private theorem card_powersetCardLe_le {α : Type*} (U : Finset α)
    {w : ℕ} (hw : 1 ≤ w) (hwU : w ≤ U.card) :
    ((U.powerset.filter fun V ↦ V.card ≤ w).card : ℝ) ≤
      (Real.exp 1 * (U.card : ℝ) / (w : ℝ)) ^ w := by
  classical
  have hpart : (U.powerset.filter fun V ↦ V.card ≤ w) =
      (Iic w).biUnion fun i ↦ U.powersetCard i := by
    ext V
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Iic, mem_powersetCard]
    exact ⟨fun ⟨hVU, hVw⟩ ↦ ⟨V.card, hVw, hVU, rfl⟩,
      fun ⟨i, hiw, hVU, hVi⟩ ↦ ⟨hVU, hVi ▸ hiw⟩⟩
  have hdisj : ((Iic w : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i ↦ U.powersetCard i) := by
    intro i _ j _ hne
    rw [Function.onFun, disjoint_left]
    intro V hVi hVj
    exact hne ((mem_powersetCard.mp hVi).2.symm.trans (mem_powersetCard.mp hVj).2)
  have hcard : (U.powerset.filter fun V ↦ V.card ≤ w).card =
      ∑ i ∈ Iic w, U.card.choose i := by
    rw [hpart, card_biUnion hdisj]
    exact sum_congr rfl fun i _ ↦ card_powersetCard i U
  rw [hcard, Nat.cast_sum]
  exact sum_Iic_choose_le_pow hw hwU

/-- Elementary upper bound `Real.exp 1 < 4` obtained from `(1 - 1 / 4) ≤ Real.exp (-1 / 4)`. -/
private theorem exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h2 : (3 / 4 : ℝ) ^ 4 ≤ (Real.exp (-1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have h3 : (Real.exp (-1 / 4 : ℝ)) ^ 4 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul]
    have : (4 : ℕ) * (-1 / 4 : ℝ) = -1 := by norm_num
    rw [this, Real.exp_neg]
  rw [h3] at h2
  have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 4)
    (lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < (3 / 4) ^ 4) h2)
  rw [inv_inv] at this; norm_num at this; exact this

/-- Real-analytic logarithm deduction completing the `(1, r)`-cover-free lower bound. -/
private theorem furedi_real_finish {r d n : ℕ} (hr : 2 ≤ r) (hd : r ^ 2 ≤ d)
    (hs_mul_le_n : (r / 2) * (r / 2 + 1) ≤ n)
    (hd2_lt_pow : (d : ℝ) / 2 <
      (Real.exp 1 * (n : ℝ) / (((n / (r / 2)) / (r - (r / 2 - 1)) + 1 : ℕ) : ℝ)) ^
        ((n / (r / 2)) / (r - (r / 2 - 1)) + 1)) :
    (1 / 128 : ℝ) * ((r : ℝ) ^ 2 * Real.log (d : ℝ) / Real.log (r : ℝ)) < (n : ℝ) := by
  set s : ℕ := r / 2
  set k : ℕ := n / s
  set q : ℕ := s - 1
  set m : ℕ := r - q
  set w : ℕ := k / m + 1
  have hs1 : 1 ≤ s := by omega
  have hm_ge : s + 1 ≤ m := by omega
  have hw_pos : 1 ≤ w := Nat.succ_pos _
  have hd_ge4 : 4 ≤ d := by nlinarith
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr)
  have hn_lt_smw : n < s * (m + 1) * w := by
    have hdiv_ns : s * k + n % s = n := Nat.div_add_mod n s
    have hmod_ns : n % s < s := Nat.mod_lt n (by omega)
    have hdiv_km : m * (k / m) + k % m = k := Nat.div_add_mod k m
    have hmod_km : k % m < m := Nat.mod_lt k (by omega)
    have h1 : n < s * (k + 1) := by nlinarith
    have h2 : k + 1 ≤ m * (k / m + 1) := by
      have : m * (k / m + 1) = m * (k / m) + m := by ring
      omega
    have h3 : m * w = m * (k / m + 1) := rfl
    nlinarith
  have hsm_le : s * (m + 1) ≤ r ^ 2 := by
    have h1 : 2 * s ≤ r := by omega
    have h2 : s + m = r + 1 := by omega
    nlinarith
  have hbase_lt : Real.exp 1 * (n : ℝ) / (w : ℝ) < (r : ℝ) ^ 4 := by
    have he4 : Real.exp 1 < 4 := exp_one_lt_four
    have hr2_ge4 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : 4 ≤ r ^ 2 := by nlinarith
      exact_mod_cast this
    have hn_le_r2w : (n : ℝ) ≤ (r : ℝ) ^ 2 * (w : ℝ) := by
      have : n ≤ r ^ 2 * w := le_of_lt (lt_of_lt_of_le hn_lt_smw (Nat.mul_le_mul_right w hsm_le))
      exact_mod_cast this
    have hw_rpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
    rw [div_lt_iff₀ hw_rpos]
    calc Real.exp 1 * (n : ℝ)
        ≤ Real.exp 1 * ((r : ℝ) ^ 2 * (w : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le_r2w (le_of_lt (Real.exp_pos 1))
      _ < 4 * ((r : ℝ) ^ 2 * (w : ℝ)) :=
          mul_lt_mul_of_pos_right he4 (by positivity)
      _ ≤ (r : ℝ) ^ 2 * ((r : ℝ) ^ 2 * (w : ℝ)) :=
          mul_le_mul_of_nonneg_right hr2_ge4 (by positivity)
      _ = (r : ℝ) ^ 4 * (w : ℝ) := by ring
  have hd2_lt_r4w : (d : ℝ) / 2 < ((r : ℝ) ^ 4) ^ w :=
    lt_trans hd2_lt_pow (pow_lt_pow_left₀ hbase_lt (by positivity) (by omega))
  have hlog_d2 : Real.log ((d : ℝ) / 2) < (w : ℝ) * (4 * Real.log (r : ℝ)) := by
    have h1 := Real.log_lt_log (by positivity) hd2_lt_r4w
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog_half : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ Real.log ((d : ℝ) / 2) := by
    have hsq : (d : ℝ) ≤ ((d : ℝ) / 2) ^ 2 := by
      have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge4
      nlinarith
    have h1 := Real.log_le_log hd_rpos hsq
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hw_gt_log : Real.log (d : ℝ) / (8 * Real.log (r : ℝ)) < (w : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  by_cases hw1 : w = 1
  · have hw1_r : (w : ℝ) = 1 := by exact_mod_cast hw1
    rw [hw1_r] at hw_gt_log
    have hd_lt_r8 : Real.log (d : ℝ) < 8 * Real.log (r : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log (r : ℝ))).mp hw_gt_log
      linarith
    have hs_r2 : (r : ℝ) ^ 2 ≤ 6 * ((s * (s + 1) : ℕ) : ℝ) := by
      have h1 : r ≤ 2 * s + 1 := by omega
      have : r ^ 2 ≤ 6 * (s * (s + 1)) := by nlinarith
      exact_mod_cast this
    have hn_ge : (r : ℝ) ^ 2 / 6 ≤ (n : ℝ) := by
      have : ((s * (s + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs_mul_le_n
      linarith
    have hdiv_lt : Real.log (d : ℝ) / Real.log (r : ℝ) < 8 :=
      (div_lt_iff₀ hlogr_pos).mpr hd_lt_r8
    have hmul := mul_lt_mul_of_pos_left hdiv_lt
      (show (0 : ℝ) < (1 / 128 : ℝ) * (r : ℝ) ^ 2 by positivity)
    have hrew : (1 / 128 : ℝ) * ((r : ℝ) ^ 2 * Real.log (d : ℝ) / Real.log (r : ℝ)) =
        ((1 / 128 : ℝ) * (r : ℝ) ^ 2) * (Real.log (d : ℝ) / Real.log (r : ℝ)) := by ring
    linarith
  · have hw2 : 2 ≤ w := by omega
    have hkm_ge : w ≤ 2 * (k / m) := by omega
    have hn_ge_sm : s * m * (k / m) ≤ n := by
      have h1 : m * (k / m) ≤ k := Nat.mul_div_le k m
      have h2 : s * k ≤ n := Nat.mul_div_le n s
      calc s * m * (k / m) = s * (m * (k / m)) := by ring
        _ ≤ s * k := Nat.mul_le_mul_left s h1
        _ ≤ n := h2
    have hsm_ge : r ^ 2 ≤ 6 * (s * m) := by
      have : r ≤ 2 * s + 1 := by omega
      nlinarith
    have hn_ge_w : (r : ℝ) ^ 2 * (w : ℝ) ≤ 12 * (n : ℝ) := by
      have hnat : r ^ 2 * w ≤ 12 * n := by
        calc r ^ 2 * w ≤ (6 * (s * m)) * (2 * (k / m)) := Nat.mul_le_mul hsm_ge hkm_ge
          _ = 12 * (s * m * (k / m)) := by ring
          _ ≤ 12 * n := Nat.mul_le_mul_left 12 hn_ge_sm
      exact_mod_cast hnat
    have hmul := mul_lt_mul_of_pos_left hw_gt_log (show (0 : ℝ) < (r : ℝ) ^ 2 by positivity)
    have hlhs : (r : ℝ) ^ 2 * (Real.log (d : ℝ) / (8 * Real.log (r : ℝ))) =
        (1 / 8 : ℝ) * ((r : ℝ) ^ 2 * Real.log (d : ℝ) / Real.log (r : ℝ)) := by ring
    rw [hlhs] at hmul
    linarith

/-- **Logarithmic Lower Bound for `(1, r)`-Cover-Free Families**
(Erdős–Frankl–Füredi 1985 / Alon–Asodi 2005): for integers `r ≥ 2` and `d ≥ r ^ 2`,
`C(1, r, d) > (1 / 128) * (r ^ 2 * log d / log r)`. -/
theorem furedi_kCoverFreeMin_one_lower_bound {r d : ℕ} (hr : 2 ≤ r) (hd : r ^ 2 ≤ d) :
    (1 / 128 : ℝ) * ((r : ℝ) ^ 2 * Real.log (d : ℝ) / Real.log (r : ℝ)) <
      (kCoverFreeMin 1 r d : ℝ) := by
  classical
  let n : ℕ := kCoverFreeMin 1 r d
  obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_isKCoverFree_card_eq_kCoverFreeMin (k := 1) le_rfl r d
  have hd_ge4 : 4 ≤ d := by nlinarith
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
  let s : ℕ := r / 2
  have hs1 : 1 ≤ s := by omega
  have hs_mul_le_n : s * (s + 1) ≤ n := by
    have hpeel : min d (s * (r - s + 1)) ≤ n := by
      have h1 := min_le_kCoverFreeMin_one s (r - s) d
      have : s + (r - s) = r := by omega
      rwa [this] at h1
    have h1 : s * (s + 1) ≤ s * (r - s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : s * (s + 1) ≤ d := by
      have h2s : 2 * s ≤ r := by omega
      nlinarith
    exact (le_min h2 h1).trans hpeel
  let k : ℕ := n / s
  have hk_ge : s + 1 ≤ k := by
    have := Nat.div_le_div_right (c := s) hs_mul_le_n
    rwa [Nat.mul_div_cancel_left _ (by omega)] at this
  let q : ℕ := s - 1
  let m : ℕ := r - q
  have hm_ge : s + 1 ≤ m := by omega
  have hqm : q + m = r := by omega
  have hn_lt_qk : (Finset.univ : Finset (Fin n)).card < (q + 1) * (k + 1) := by
    rw [card_univ, Fintype.card_fin]
    have hq1 : q + 1 = s := by omega
    rw [hq1]
    have hdiv : s * k + n % s = n := Nat.div_add_mod n s
    have hmod : n % s < s := Nat.mod_lt n (by omega)
    nlinarith
  obtain ⟨_, _, ℱ', _, hℱ'cf, hℱ'card_ge, hℱ'small⟩ :=
    exists_peeled_small_members (q := q) (m := m) (k := k) (by omega)
      (Finset.univ : Finset (Fin n)) ℱ hn_lt_qk (fun _ _ ↦ subset_univ _) (hqm ▸ hℱ)
  have hℱ'card_gt : (d : ℝ) / 2 < (ℱ'.card : ℝ) := by
    have hq_lt : 2 * q < d := by
      have h2s : 2 * s ≤ r := by omega
      nlinarith
    have hcard_nat : d ≤ ℱ'.card + q := hℱcard ▸ hℱ'card_ge
    have hcast : (d : ℝ) ≤ (ℱ'.card : ℝ) + (q : ℝ) := by exact_mod_cast hcard_nat
    have hq_cast : 2 * (q : ℝ) < (d : ℝ) := by exact_mod_cast hq_lt
    linarith
  let w : ℕ := k / m + 1
  have hℱ'ne : ℱ'.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < (ℱ'.card : ℝ) := by linarith
    exact_mod_cast this)
  obtain ⟨A₀, hA₀⟩ := hℱ'ne
  obtain ⟨W₀, _, _, _, _⟩ := exists_private_subset_furedi (by omega) hℱ'cf hA₀ (hℱ'small A₀ hA₀)
  let priv : Finset (Fin n) → Finset (Fin n) := fun A ↦
    if h : A ∈ ℱ' then
      Classical.choose (exists_private_subset_furedi (by omega) hℱ'cf h (hℱ'small A h))
    else W₀
  have hpriv_spec : ∀ A ∈ ℱ', priv A ⊆ A ∧ (priv A).Nonempty ∧ (priv A).card ≤ w ∧
      ∀ B ∈ ℱ', B ≠ A → ¬ priv A ⊆ B := by
    intro A hA
    have heq : priv A =
        Classical.choose (exists_private_subset_furedi (by omega) hℱ'cf hA (hℱ'small A hA)) :=
      dite_eq_left_of_eq_true (eq_true hA)
    rw [heq]
    exact Classical.choose_spec (exists_private_subset_furedi (by omega) hℱ'cf hA (hℱ'small A hA))
  have hpriv_inj : Set.InjOn priv (ℱ' : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    rw [mem_coe] at hA₁ hA₂
    by_contra hne
    exact (hpriv_spec A₁ hA₁).2.2.2 A₂ hA₂ (Ne.symm hne) (heq ▸ (hpriv_spec A₂ hA₂).1)
  let target : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun V ↦ V.card ≤ w
  have hℱ'_le_target : ℱ'.card ≤ target.card := by
    rw [← card_image_of_injOn hpriv_inj]
    exact card_le_card fun V hV ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hV
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (hpriv_spec A hA).2.2.1⟩
  have hw_le_n : w ≤ n := by
    have hk_le_n : k ≤ n := Nat.div_le_self n s
    have hkm_lt_k : k / m < k := Nat.div_lt_self (by omega) (by omega)
    dsimp [w]; omega
  have htarget_le : (target.card : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (w : ℝ)) ^ w := by
    have hw_univ : w ≤ (Finset.univ : Finset (Fin n)).card := by
      rwa [card_univ, Fintype.card_fin]
    have h := card_powersetCardLe_le (Finset.univ : Finset (Fin n)) (Nat.succ_pos _) hw_univ
    rwa [card_univ, Fintype.card_fin] at h
  exact furedi_real_finish hr hd hs_mul_le_n
    (lt_of_lt_of_le hℱ'card_gt ((Nat.cast_le.mpr hℱ'_le_target).trans htarget_le))

end GreedyAndLogOne

/-! ### Michel–Scott Lower Bound for General $(k, s + t)$-Cover-Free Families -/

section MichelScott

/-- Product formula for descending factorials: `∏ i ∈ range k, (m - i) = m.descFactorial k`. -/
private theorem prod_range_sub_eq_descFactorial (m k : ℕ) :
    ∏ i ∈ range k, (m - i) = m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

/-- Elementary binomial lower bound: `m ^ k ≤ k ^ k * m.choose k` for `k ≤ m`. -/
private theorem pow_le_pow_mul_choose {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ k ^ k * m.choose k := by
  have hmul : k ^ k * m.descFactorial k ≥ m ^ k * k.factorial := by
    have hprod : ∀ i < k, m * (k - i) ≤ k * (m - i) := fun i hi ↦ by
      have hi_le_m : i ≤ m := le_trans (le_of_lt hi) hkm
      zify [le_of_lt hi, hi_le_m]
      nlinarith
    have h1 : (∏ i ∈ range k, (m * (k - i))) ≤ ∏ i ∈ range k, (k * (m - i)) :=
      Finset.prod_le_prod fun i hi ↦ hprod i (mem_range.mp hi)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_range] at h1
    have hdesc : ∏ i ∈ range k, (m - i) = m.descFactorial k :=
      prod_range_sub_eq_descFactorial m k
    have hfac : ∏ i ∈ range k, (k - i) = k.factorial := by
      rw [prod_range_sub_eq_descFactorial, Nat.descFactorial_self]
    rwa [hdesc, hfac] at h1
  have hcho : m.descFactorial k = m.choose k * k.factorial :=
    Nat.descFactorial_eq_factorial_mul_choose m k |>.trans (mul_comm _ _)
  rw [hcho, ← mul_assoc] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

/-- Double-counting step in Michel–Scott: if at least half of all `k`-subfamilies of `ℱ` are
non-isolated, there exists a `(k + t)`-subfamily `𝒮 ⊆ ℱ` containing at least `(k + t).choose k / 2`
non-isolated `k`-subfamilies. -/
private theorem exists_subfamily_many_nonIsolated {α : Type*} [DecidableEq α]
    {k t d : ℕ} (hdt : k + t ≤ d) {ℱ : Finset (Finset α)} (hcard : ℱ.card = d)
    {nonIso : Finset (Finset (Finset α))} (hsub_k : nonIso ⊆ ℱ.powersetCard k)
    (hnonIso : d.choose k ≤ 2 * nonIso.card) :
    ∃ 𝒮 ∈ ℱ.powersetCard (k + t),
      (k + t).choose k ≤ 2 * (nonIso.filter fun 𝒜 ↦ 𝒜 ⊆ 𝒮).card := by
  let allKT : Finset (Finset (Finset α)) := ℱ.powersetCard (k + t)
  have hallKT_card : allKT.card = d.choose (k + t) := by
    simp [allKT, card_powersetCard, hcard]
  have hallKT_pos : 0 < allKT.card := hallKT_card ▸ Nat.choose_pos hdt
  have hdouble :
      ∑ 𝒮 ∈ allKT, (nonIso.filter fun 𝒜 ↦ 𝒜 ⊆ 𝒮).card = nonIso.card * (d - k).choose t := by
    have hswap :
        ∑ 𝒮 ∈ allKT, (nonIso.filter fun 𝒜 ↦ 𝒜 ⊆ 𝒮).card =
          ∑ 𝒜 ∈ nonIso, (allKT.filter fun 𝒮 ↦ 𝒜 ⊆ 𝒮).card := by
      simp_rw [card_eq_sum_ones, sum_filter]; exact sum_comm
    rw [hswap]
    have hfib : ∀ 𝒜 ∈ nonIso, (allKT.filter fun 𝒮 ↦ 𝒜 ⊆ 𝒮).card = (d - k).choose t := by
      intro 𝒜 h𝒜
      obtain ⟨h𝒜sub, h𝒜card⟩ := mem_powersetCard.mp (hsub_k h𝒜)
      let f : Finset (Finset α) → Finset (Finset α) := fun 𝒯 ↦ 𝒜 ∪ 𝒯
      have hf_img : ((ℱ \ 𝒜).powersetCard t).image f = allKT.filter fun 𝒮 ↦ 𝒜 ⊆ 𝒮 := by
        ext 𝒮
        simp only [mem_image, mem_powersetCard, mem_filter, allKT, f]
        constructor
        · rintro ⟨𝒯, ⟨h𝒯sub, h𝒯card⟩, rfl⟩
          have hdisj : Disjoint 𝒜 𝒯 :=
            disjoint_left.mpr fun A hA hAT ↦ (mem_sdiff.mp (h𝒯sub hAT)).2 hA
          exact ⟨⟨union_subset h𝒜sub (h𝒯sub.trans sdiff_subset), by
            rw [card_union_of_disjoint hdisj, h𝒜card, h𝒯card]⟩, subset_union_left⟩
        · rintro ⟨⟨h𝒮sub, h𝒮card⟩, h𝒜𝒮⟩
          refine ⟨𝒮 \ 𝒜, ⟨sdiff_subset_sdiff h𝒮sub Subset.rfl, ?_⟩, union_sdiff_of_subset h𝒜𝒮⟩
          rw [card_sdiff_of_subset h𝒜𝒮, h𝒮card, h𝒜card]; omega
      have hf_inj : Set.InjOn f (((ℱ \ 𝒜).powersetCard t) : Set (Finset (Finset α))) := by
        intro 𝒯₁ h𝒯₁ 𝒯₂ h𝒯₂ heq
        rw [mem_coe, mem_powersetCard] at h𝒯₁ h𝒯₂
        have hd1 : Disjoint 𝒜 𝒯₁ :=
          disjoint_left.mpr fun A hA hAT ↦ (mem_sdiff.mp (h𝒯₁.1 hAT)).2 hA
        have hd2 : Disjoint 𝒜 𝒯₂ :=
          disjoint_left.mpr fun A hA hAT ↦ (mem_sdiff.mp (h𝒯₂.1 hAT)).2 hA
        have h1 : (𝒜 ∪ 𝒯₁) \ 𝒜 = 𝒯₁ := union_sdiff_cancel_left hd1
        have h2 : (𝒜 ∪ 𝒯₂) \ 𝒜 = 𝒯₂ := union_sdiff_cancel_left hd2
        have heq' : 𝒜 ∪ 𝒯₁ = 𝒜 ∪ 𝒯₂ := heq
        calc 𝒯₁ = (𝒜 ∪ 𝒯₁) \ 𝒜 := h1.symm
          _ = (𝒜 ∪ 𝒯₂) \ 𝒜 := by rw [heq']
          _ = 𝒯₂ := h2
      rw [← hf_img, card_image_of_injOn hf_inj, card_powersetCard, card_sdiff_of_subset h𝒜sub,
        hcard, h𝒜card]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hbinom_id : d.choose k * (d - k).choose t = d.choose (k + t) * (k + t).choose k := by
    have h1 := Nat.choose_mul (n := d) (k := k + t) (s := k) (Nat.le_add_right k t)
    have h2 : k + t - k = t := Nat.add_sub_cancel_left k t
    rw [h2] at h1; linarith
  have hsum_ge : allKT.card * (k + t).choose k ≤
      ∑ 𝒮 ∈ allKT, 2 * (nonIso.filter fun 𝒜 ↦ 𝒜 ⊆ 𝒮).card := by
    rw [← mul_sum, hdouble, hallKT_card, ← hbinom_id]
    calc d.choose k * (d - k).choose t
        ≤ (2 * nonIso.card) * (d - k).choose t := Nat.mul_le_mul_right _ hnonIso
      _ = 2 * (nonIso.card * (d - k).choose t) := by ring
  by_contra hall
  push Not at hall
  have hlt : ∑ 𝒮 ∈ allKT, 2 * (nonIso.filter fun 𝒜 ↦ 𝒜 ⊆ 𝒮).card <
      ∑ _𝒮 ∈ allKT, (k + t).choose k :=
    sum_lt_sum_of_nonempty (card_pos.mp hallKT_pos) hall
  rw [sum_const, smul_eq_mul] at hlt
  omega

/-- Exact combinatorial Michel–Scott lower bound: for any `(k, s + t)`-cover-free family `ℱ` of
cardinality `d ≥ k + t` on a finite type `α`,
`min (d.choose k) ((s + 1) * (k + t).choose k) ≤ 2 * Fintype.card α`. -/
theorem min_choose_le_two_mul_card_of_isKCoverFree {α : Type*} [Fintype α] {k s t d : ℕ}
    (hdt : k + t ≤ d) {ℱ : Finset (Finset α)} (hℱ : ℱ.IsKCoverFree k (s + t))
    (hcard : ℱ.card = d) :
    min (d.choose k) ((s + 1) * (k + t).choose k) ≤ 2 * Fintype.card α := by
  classical
  let star : α → Finset (Finset α) := fun x ↦ ℱ.filter fun F ↦ x ∈ F
  let allK : Finset (Finset (Finset α)) := ℱ.powersetCard k
  let iso : Finset (Finset (Finset α)) := allK.filter fun 𝒜 ↦ ∃ x : α, star x = 𝒜
  let nonIso : Finset (Finset (Finset α)) := allK.filter fun 𝒜 ↦ ¬ ∃ x : α, star x = 𝒜
  have hallK_card : allK.card = d.choose k := by simp [allK, card_powersetCard, hcard]
  have hpart : iso.card + nonIso.card = d.choose k := by
    rw [← hallK_card]
    exact card_filter_add_card_filter_not (p := fun 𝒜 ↦ ∃ x : α, star x = 𝒜)
  by_cases hcase : d.choose k ≤ 2 * iso.card
  · have hiso_le : iso.card ≤ Fintype.card α := by
      have hsub : iso ⊆ (Finset.univ : Finset α).image star := fun 𝒜 h𝒜 ↦ by
        obtain ⟨x, hx⟩ := (mem_filter.mp h𝒜).2
        exact mem_image.mpr ⟨x, mem_univ x, hx⟩
      calc iso.card ≤ ((Finset.univ : Finset α).image star).card := card_le_card hsub
        _ ≤ (Finset.univ : Finset α).card := card_image_le
        _ = Fintype.card α := card_univ
    exact (min_le_left _ _).trans (hcase.trans (Nat.mul_le_mul_left 2 hiso_le))
  · have hnonIso : d.choose k ≤ 2 * nonIso.card := by omega
    obtain ⟨𝒮, h𝒮mem, h𝒮ge⟩ :=
      exists_subfamily_many_nonIsolated hdt hcard (filter_subset _ _) hnonIso
    obtain ⟨h𝒮sub, h𝒮card⟩ := mem_powersetCard.mp h𝒮mem
    let 𝒩𝒮 : Finset (Finset (Finset α)) := nonIso.filter fun 𝒜 ↦ 𝒜 ⊆ 𝒮
    let W : Finset (Finset α) → Finset α := fun 𝒜 ↦
      Finset.univ.filter fun x ↦ star x ∩ 𝒮 = 𝒜
    have hW_disj : (𝒩𝒮 : Set (Finset (Finset α))).PairwiseDisjoint W := by
      intro 𝒜₁ _ 𝒜₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro x hx1 hx2
      exact hne (((mem_filter.mp hx1).2).symm.trans (mem_filter.mp hx2).2)
    have hW_card : ∀ 𝒜 ∈ 𝒩𝒮, s + 1 ≤ (W 𝒜).card := by
      intro 𝒜 h𝒜
      obtain ⟨h𝒜nonIso, h𝒜𝒮⟩ := mem_filter.mp h𝒜
      obtain ⟨h𝒜allK, h𝒜notIso⟩ := mem_filter.mp h𝒜nonIso
      obtain ⟨h𝒜sub, h𝒜card⟩ := mem_powersetCard.mp h𝒜allK
      by_contra hlt
      have hex_extra : ∀ x ∈ W 𝒜, ∃ B ∈ ℱ, B ∉ 𝒜 ∧ x ∈ B := by
        intro x hxW
        have hcap : star x ∩ 𝒮 = 𝒜 := (mem_filter.mp hxW).2
        have hsubA : 𝒜 ⊆ star x := hcap ▸ inter_subset_left
        have hneA : star x ≠ 𝒜 := fun heq ↦ h𝒜notIso ⟨x, heq⟩
        obtain ⟨B, hBstar, hBnotA⟩ :=
          exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsubA, hneA.symm⟩)
        exact ⟨B, (mem_filter.mp hBstar).1, hBnotA, (mem_filter.mp hBstar).2⟩
      let pick : α → Finset α := fun x ↦
        if h : x ∈ W 𝒜 then Classical.choose (hex_extra x h) else ∅
      have hpick_eq : ∀ x (hx : x ∈ W 𝒜), pick x = Classical.choose (hex_extra x hx) :=
        fun x hx ↦ dite_eq_left_of_eq_true (eq_true hx)
      let ℬ : Finset (Finset α) := (𝒮 \ 𝒜) ∪ (W 𝒜).image pick
      have hℬsub : ℬ ⊆ ℱ := union_subset (sdiff_subset.trans h𝒮sub) fun B hB ↦ by
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp hB
        rw [hpick_eq x hxW]; exact (Classical.choose_spec (hex_extra x hxW)).1
      have hℬdisj : Disjoint 𝒜 ℬ := disjoint_union_right.mpr ⟨disjoint_sdiff,
        disjoint_left.mpr fun A hA hAimg ↦ by
          obtain ⟨x, hxW, hpx⟩ := mem_image.mp hAimg
          rw [hpick_eq x hxW] at hpx
          exact (Classical.choose_spec (hex_extra x hxW)).2.1 (hpx ▸ hA)⟩
      have hℬcard : ℬ.card ≤ s + t := by
        have h1 : ℬ.card ≤ (𝒮 \ 𝒜).card + ((W 𝒜).image pick).card := card_union_le _ _
        have h2 : (𝒮 \ 𝒜).card = t := by rw [card_sdiff_of_subset h𝒜𝒮, h𝒮card, h𝒜card]; omega
        have h3 : ((W 𝒜).image pick).card ≤ (W 𝒜).card := card_image_le
        omega
      obtain ⟨y, hy𝒜, hyℬ⟩ := hℱ 𝒜 h𝒜sub h𝒜card ℬ hℬsub hℬdisj hℬcard
      have hyW : y ∈ W 𝒜 := mem_filter.mpr ⟨mem_univ y, by
        ext F; simp only [mem_inter, star, mem_filter]
        exact ⟨fun ⟨⟨_, hyF⟩, hF𝒮⟩ ↦ by_contra fun hFnotA ↦
          hyℬ F (mem_union_left _ (mem_sdiff.mpr ⟨hF𝒮, hFnotA⟩)) hyF,
          fun hFA ↦ ⟨⟨h𝒜sub hFA, hy𝒜 F hFA⟩, h𝒜𝒮 hFA⟩⟩⟩
      have hy_in : y ∈ pick y := by
        rw [hpick_eq y hyW]; exact (Classical.choose_spec (hex_extra y hyW)).2.2
      exact hyℬ (pick y) (mem_union_right _ (mem_image_of_mem pick hyW)) hy_in
    have hsum_le_card : ∑ 𝒜 ∈ 𝒩𝒮, (W 𝒜).card ≤ Fintype.card α := by
      rw [← card_biUnion hW_disj]; exact card_le_univ _
    have hbound : (s + 1) * (k + t).choose k ≤ 2 * Fintype.card α := by
      have h1 : 𝒩𝒮.card * (s + 1) ≤ ∑ 𝒜 ∈ 𝒩𝒮, (W 𝒜).card := by
        calc 𝒩𝒮.card * (s + 1) = ∑ _𝒜 ∈ 𝒩𝒮, (s + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ 𝒜 ∈ 𝒩𝒮, (W 𝒜).card := sum_le_sum hW_card
      calc (s + 1) * (k + t).choose k
          ≤ (s + 1) * (2 * 𝒩𝒮.card) := Nat.mul_le_mul_left (s + 1) h𝒮ge
        _ = 2 * (𝒩𝒮.card * (s + 1)) := by ring
        _ ≤ 2 * ∑ 𝒜 ∈ 𝒩𝒮, (W 𝒜).card := Nat.mul_le_mul_left 2 h1
        _ ≤ 2 * Fintype.card α := Nat.mul_le_mul_left 2 hsum_le_card
    exact (min_le_right _ _).trans hbound

/-- Natural-number polynomial Michel–Scott bound: for any `(k, s + t)`-cover-free family `ℱ` of
cardinality `d ≥ k + t` on a finite type `α`,
`min (d ^ k) (s * (k + t) ^ k) ≤ 2 * k ^ k * Fintype.card α`. -/
theorem min_pow_le_two_mul_pow_mul_card_of_isKCoverFree {α : Type*} [Fintype α] {k s t d : ℕ}
    (hdt : k + t ≤ d) {ℱ : Finset (Finset α)} (hℱ : ℱ.IsKCoverFree k (s + t))
    (hcard : ℱ.card = d) :
    min (d ^ k) (s * (k + t) ^ k) ≤ 2 * k ^ k * Fintype.card α := by
  have h1 := min_choose_le_two_mul_card_of_isKCoverFree hdt hℱ hcard
  have hkd : k ≤ d := le_trans (Nat.le_add_right k t) hdt
  have hcho_d : d ^ k ≤ k ^ k * d.choose k := pow_le_pow_mul_choose hkd
  have hcho_kt : s * (k + t) ^ k ≤ k ^ k * ((s + 1) * (k + t).choose k) := by
    have h2 : (k + t) ^ k ≤ k ^ k * (k + t).choose k :=
      pow_le_pow_mul_choose (Nat.le_add_right k t)
    calc s * (k + t) ^ k
        ≤ s * (k ^ k * (k + t).choose k) := Nat.mul_le_mul_left s h2
      _ ≤ (s + 1) * (k ^ k * (k + t).choose k) := Nat.mul_le_mul_right _ (Nat.le_succ s)
      _ = k ^ k * ((s + 1) * (k + t).choose k) := by ring
  have hmin : min (d ^ k) (s * (k + t) ^ k) ≤
      k ^ k * min (d.choose k) ((s + 1) * (k + t).choose k) := by
    rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
    exact min_le_min hcho_d hcho_kt
  calc min (d ^ k) (s * (k + t) ^ k)
      ≤ k ^ k * min (d.choose k) ((s + 1) * (k + t).choose k) := hmin
    _ ≤ k ^ k * (2 * Fintype.card α) := Nat.mul_le_mul_left (k ^ k) h1
    _ = 2 * k ^ k * Fintype.card α := by ring

/-- **Michel–Scott Lower Bound** (Michel and Scott, 2025):
for integers `k ≥ 1`, `s, t : ℕ`, and `d ≥ k + t`,
`C(k, s + t, d) ≥ (1 / (2 * k ^ k)) * min (d ^ k) (s * (k + t) ^ k)`. -/
theorem michelScott_kCoverFreeMin_lower_bound {k s t d : ℕ}
    (hk : 1 ≤ k) (hdt : k + t ≤ d) :
    (1 / (2 * (k : ℝ) ^ k)) * min ((d : ℝ) ^ k) ((s : ℝ) * ((k : ℝ) + (t : ℝ)) ^ k) ≤
      (kCoverFreeMin k (s + t) d : ℝ) := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isKCoverFree_card_eq_kCoverFreeMin hk (s + t) d
  have hnat : min (d ^ k) (s * (k + t) ^ k) ≤ 2 * k ^ k * kCoverFreeMin k (s + t) d := by
    simpa [Fintype.card_fin] using min_pow_le_two_mul_pow_mul_card_of_isKCoverFree hdt hℱ hcard
  have hreal : ((min (d ^ k) (s * (k + t) ^ k) : ℕ) : ℝ) ≤
      ((2 * k ^ k * kCoverFreeMin k (s + t) d : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  have hpos : (0 : ℝ) < 2 * (k : ℝ) ^ k := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [Nat.cast_min] at hreal
  push_cast at hreal
  rw [one_div, inv_mul_le_iff₀ hpos]
  linarith

end MichelScott

end Finset
