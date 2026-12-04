module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.SubsetSum

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-!
# Szemerédi's Theorem on the Erdős–Eggleston Conjecture

This module develops the theory of nonempty subset-sum sets `Finset.nonemptySubsetSum` and
formalizes Szemerédi's quadratic lower bound settling the Erdős–Eggleston conjecture in arbitrary
additive commutative groups, together with the Erdős–Heilbronn zero-sum corollaries and concrete
non-vacuity and sharpness witnesses.

1. **Nonempty subset-sum sets (`Finset.nonemptySubsetSum`)**: complementing `Finset.subsetSum` from
   `Mathlib.Combinatorics.Additive.SubsetSum`, `A.nonemptySubsetSum` collects all sums
   `∑ b ∈ B, b` over nonempty subsets `B ⊆ A`. We establish its definitional unfolding
   (`Finset.nonemptySubsetSum_def`), membership equivalence (`Finset.mem_nonemptySubsetSum`),
   empty and singleton evaluations (`Finset.nonemptySubsetSum_empty`,
   `Finset.nonemptySubsetSum_singleton`), inclusion (`Finset.subset_nonemptySubsetSum`),
   monotonicity (`Finset.nonemptySubsetSum_mono`), cardinality lower bound
   (`Finset.card_le_card_nonemptySubsetSum`), relation to `Finset.subsetSum`
   (`Finset.insert_zero_nonemptySubsetSum_eq_subsetSum`), additive-homomorphism transfer
   (`Finset.nonemptySubsetSum_image_subset`, `Finset.nonemptySubsetSum_image_of_injOn`,
   `Finset.nonemptySubsetSum_map`), and zero-sum characterization
   (`Finset.zero_mem_nonemptySubsetSum_iff`).
2. **Szemerédi's Erdős–Eggleston theorem (`Finset.card_sq_le_mul_card_nonemptySubsetSum`,
   `Finset.card_sq_div_le_card_nonemptySubsetSum`)**: for any finite subset `A` of an additive
   commutative group `G` with `0 ∉ A.nonemptySubsetSum`, we prove `#A ^ 2 ≤ 10000 *
   #A.nonemptySubsetSum` (and `(#A : ℝ) ^ 2 / 10000 ≤ #A.nonemptySubsetSum`) by a pure `ℕ`
   double-counting argument over permutation chains, bipartite link densities between levels
   `k₀ = #A / 4` and `k₀ + 2 * (#A / 4)`, degree averaging, and two-sided sum cancellation.
3. **Erdős–Heilbronn zero-sum corollaries (`Finset.zero_mem_nonemptySubsetSum_of_card_sq_gt`,
   `Finset.zero_mem_nonemptySubsetSum_of_sqrt_le`, `ZMod.zero_mem_nonemptySubsetSum_of_le`)**:
   in any finite additive commutative group `G` (and in `ZMod n` for `[NeZero n]`),
   `10000 * Nat.card G < #A ^ 2` — and in particular `101 * Real.sqrt (Nat.card G) ≤ #A` —
   guarantees `0 ∈ A.nonemptySubsetSum`.
4. **Non-vacuity and sharpness witnesses (`Finset.erdosEggleston_pos_witness_int`,
   `Finset.erdosEggleston_quadratic_witness_int`, `ZMod.not_erdosEggleston_of_zero_mem`)**:
   concrete witnesses in `ℤ` (including the quadratic interval family `Icc 1 t`) and in
   `ZMod 20001` demonstrating joint consistency, optimality of the quadratic exponent, and
   necessity of `0 ∉ A.nonemptySubsetSum`.

## Main declarations

- `Finset.nonemptySubsetSum`, `Finset.nonemptySubsetSum_def`, `Finset.mem_nonemptySubsetSum`,
  `Finset.nonemptySubsetSum_empty`, `Finset.nonemptySubsetSum_singleton`,
  `Finset.subset_nonemptySubsetSum`, `Finset.nonemptySubsetSum_mono`,
  `Finset.card_le_card_nonemptySubsetSum`, `Finset.insert_zero_nonemptySubsetSum_eq_subsetSum`,
  `Finset.nonemptySubsetSum_image_subset`, `Finset.nonemptySubsetSum_image_of_injOn`,
  `Finset.nonemptySubsetSum_map`, `Finset.zero_mem_nonemptySubsetSum_iff`: nonempty subset sums
  and their basic API.
- `Finset.card_sq_le_mul_card_nonemptySubsetSum`,
  `Finset.card_sq_div_le_card_nonemptySubsetSum`: Szemerédi's theorem on the Erdős–Eggleston
  conjecture in arbitrary additive commutative groups.
- `Finset.zero_mem_nonemptySubsetSum_of_card_sq_gt`,
  `Finset.zero_mem_nonemptySubsetSum_of_sqrt_le`, `ZMod.zero_mem_nonemptySubsetSum_of_le`:
  Erdős–Heilbronn zero-sum corollaries.
- `Finset.erdosEggleston_pos_witness_int`, `Finset.erdosEggleston_quadratic_witness_int`,
  `ZMod.not_erdosEggleston_of_zero_mem`: concrete non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace Finset

/-! ### 1. Nonempty subset-sum sets -/

section AddCommMonoid

variable {G : Type*} [DecidableEq G] [AddCommMonoid G]

/-- The set of all sums of nonempty subsets of a finite set `A` in an additive commutative
monoid `G`. -/
def nonemptySubsetSum (A : Finset G) : Finset G :=
  (A.powerset.filter Finset.Nonempty).image fun B ↦ ∑ b ∈ B, b

/-- Definitional unfolding of `Finset.nonemptySubsetSum`. -/
theorem nonemptySubsetSum_def (A : Finset G) :
    A.nonemptySubsetSum = (A.powerset.filter Finset.Nonempty).image fun B ↦ ∑ b ∈ B, b :=
  rfl

@[simp, grind =]
theorem mem_nonemptySubsetSum {A : Finset G} {x : G} :
    x ∈ A.nonemptySubsetSum ↔ ∃ B ⊆ A, B.Nonempty ∧ ∑ b ∈ B, b = x := by
  simp only [nonemptySubsetSum, mem_image, mem_filter, mem_powerset, and_assoc]

@[simp]
theorem nonemptySubsetSum_empty : (∅ : Finset G).nonemptySubsetSum = ∅ := by
  ext x; simp

@[simp]
theorem nonemptySubsetSum_singleton (a : G) : ({a} : Finset G).nonemptySubsetSum = {a} := by
  ext x
  simp only [mem_nonemptySubsetSum, mem_singleton]
  constructor
  · rintro ⟨B, hB, hBne, rfl⟩
    rw [hBne.subset_singleton_iff.mp hB, sum_singleton]
  · rintro rfl
    exact ⟨{x}, Subset.rfl, singleton_nonempty x, by simp⟩

/-- Every element of `A` belongs to `A.nonemptySubsetSum`. -/
theorem subset_nonemptySubsetSum (A : Finset G) : A ⊆ A.nonemptySubsetSum := fun a ha ↦
  mem_nonemptySubsetSum.mpr ⟨{a}, singleton_subset_iff.mpr ha, singleton_nonempty a, by simp⟩

/-- Monotonicity of `Finset.nonemptySubsetSum` under inclusion. -/
@[gcongr]
theorem nonemptySubsetSum_mono {A B : Finset G} (hAB : A ⊆ B) :
    A.nonemptySubsetSum ⊆ B.nonemptySubsetSum := by
  intro x hx
  obtain ⟨S, hSA, hSne, hsum⟩ := mem_nonemptySubsetSum.mp hx
  exact mem_nonemptySubsetSum.mpr ⟨S, hSA.trans hAB, hSne, hsum⟩

/-- Cardinality lower bound `#A ≤ #A.nonemptySubsetSum`. -/
theorem card_le_card_nonemptySubsetSum (A : Finset G) : #A ≤ #A.nonemptySubsetSum :=
  card_le_card (subset_nonemptySubsetSum A)

/-- Inserting `0` into `A.nonemptySubsetSum` recovers `A.subsetSum`. -/
theorem insert_zero_nonemptySubsetSum_eq_subsetSum (A : Finset G) :
    insert 0 A.nonemptySubsetSum = A.subsetSum := by
  ext x
  simp only [mem_insert, mem_nonemptySubsetSum, mem_subsetSum_iff]
  constructor
  · rintro (rfl | ⟨B, hBA, _, rfl⟩)
    · exact ⟨∅, empty_subset A, sum_empty⟩
    · exact ⟨B, hBA, rfl⟩
  · rintro ⟨B, hBA, hsum⟩
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Or.inl (by simpa using hsum.symm)
    · exact Or.inr ⟨B, hBA, hBne, hsum⟩

/-- Characterization of `0 ∈ A.nonemptySubsetSum`. -/
theorem zero_mem_nonemptySubsetSum_iff (A : Finset G) :
    (0 : G) ∈ A.nonemptySubsetSum ↔ ∃ B ⊆ A, B.Nonempty ∧ ∑ b ∈ B, b = 0 :=
  mem_nonemptySubsetSum

section Homomorphism

variable {H : Type*} [DecidableEq H] [AddCommMonoid H]

/-- Every nonempty subset sum of `A.image φ` is the `φ`-image of a nonempty subset sum of `A`. -/
theorem nonemptySubsetSum_image_subset (φ : G →+ H) (A : Finset G) :
    (A.image φ).nonemptySubsetSum ⊆ A.nonemptySubsetSum.image φ := by
  classical
  intro y hy
  obtain ⟨B', hB'sub, hB'ne, rfl⟩ := mem_nonemptySubsetSum.mp hy
  have hmem : ∀ z ∈ B', ∃ x ∈ A, φ x = z := fun z hz ↦ mem_image.mp (hB'sub hz)
  choose g hgA hgφ using fun z (hz : z ∈ B') ↦ hmem z hz
  let B : Finset G := B'.attach.image fun z ↦ g z.1 z.2
  have hB_sub : B ⊆ A := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact hgA z.1 z.2
  have hB_ne : B.Nonempty := by
    obtain ⟨z, hz⟩ := hB'ne
    exact ⟨g z hz, mem_image.mpr ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩⟩
  have hinj : Function.Injective (fun z : {z // z ∈ B'} ↦ g z.1 z.2) := by
    intro z₁ z₂ heq
    exact Subtype.ext ((hgφ z₁.1 z₁.2).symm.trans ((congrArg φ heq).trans (hgφ z₂.1 z₂.2)))
  have hsum : φ (∑ b ∈ B, b) = ∑ z ∈ B', z := by
    rw [map_sum]
    change ∑ b ∈ B'.attach.image (fun z : {z // z ∈ B'} ↦ g z.1 z.2), φ b = ∑ z ∈ B', z
    rw [sum_image fun z₁ _ z₂ _ h ↦ hinj h]
    exact (sum_congr rfl fun z _ ↦ hgφ z.1 z.2).trans (sum_attach B' id)
  exact mem_image.mpr ⟨∑ b ∈ B, b, mem_nonemptySubsetSum.mpr ⟨B, hB_sub, hB_ne, rfl⟩, hsum⟩

/-- Homomorphism transfer for `Finset.image` when `φ` is injective on `A`. -/
theorem nonemptySubsetSum_image_of_injOn (φ : G →+ H) {A : Finset G} (hφ : Set.InjOn φ A) :
    (A.image φ).nonemptySubsetSum = A.nonemptySubsetSum.image φ := by
  refine Subset.antisymm (nonemptySubsetSum_image_subset φ A) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨B, hBA, hBne, rfl⟩ := mem_nonemptySubsetSum.mp hx
  refine mem_nonemptySubsetSum.mpr ⟨B.image φ, image_subset_image hBA, hBne.image φ, ?_⟩
  rw [sum_image (hφ.mono hBA), ← map_sum]

/-- Homomorphism transfer of `Finset.nonemptySubsetSum` along an injective `AddMonoidHom`. -/
theorem nonemptySubsetSum_map (φ : G →+ H) (hφ : Function.Injective φ) (A : Finset G) :
    (A.map ⟨φ, hφ⟩).nonemptySubsetSum = A.nonemptySubsetSum.map ⟨φ, hφ⟩ := by
  simp only [map_eq_image, Function.Embedding.coeFn_mk]
  exact nonemptySubsetSum_image_of_injOn φ hφ.injOn

end Homomorphism

end AddCommMonoid

/-! ### 2. Szemerédi's theorem on the Erdős–Eggleston conjecture -/

section ChainHelpers

section DecidableG

variable {G : Type*} [DecidableEq G]

private def linkPairs (A : Finset G) (k : ℕ) : Finset (Finset G × Finset G) :=
  (A.powersetCard k ×ˢ A.powersetCard (k + 1)).filter fun p ↦ p.1 ⊆ p.2

private def permChain {ℓ : ℕ} (ι : Fin ℓ → G) (σ : Equiv.Perm (Fin ℓ)) (m : ℕ) : Finset G :=
  ((Finset.univ : Finset (Fin ℓ)).filter fun i ↦ i.val < m).image (ι ∘ σ)

private lemma permChain_subset_image {ℓ : ℕ} (ι : Fin ℓ → G) (σ : Equiv.Perm (Fin ℓ)) (m : ℕ) :
    permChain ι σ m ⊆ Finset.univ.image ι := by
  intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_image_of_mem ι (mem_univ (σ i))

private lemma permChain_mono {ℓ : ℕ} (ι : Fin ℓ → G) (σ : Equiv.Perm (Fin ℓ)) {m n : ℕ}
    (hmn : m ≤ n) : permChain ι σ m ⊆ permChain ι σ n := by
  intro x hx
  simp only [permChain, mem_image, mem_filter, mem_univ, true_and, Function.comp_apply] at hx ⊢
  obtain ⟨i, him, rfl⟩ := hx; exact ⟨i, lt_of_lt_of_le him hmn, rfl⟩

private lemma card_filter_val_lt (ℓ m : ℕ) (hm : m ≤ ℓ) :
    #((Finset.univ : Finset (Fin ℓ)).filter fun i ↦ i.val < m) = m := by
  have heq : ((Finset.univ : Finset (Fin ℓ)).filter fun i ↦ i.val < m) =
      (Finset.univ : Finset (Fin m)).image (Fin.castLE hm) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, card_image_of_injective _ (Fin.castLE_injective hm), card_fin]

private lemma card_permChain {ℓ : ℕ} {ι : Fin ℓ → G} (hι : Function.Injective ι)
    (σ : Equiv.Perm (Fin ℓ)) {m : ℕ} (hm : m ≤ ℓ) : #(permChain ι σ m) = m := by
  rw [permChain, card_image_of_injective _ (hι.comp σ.injective), card_filter_val_lt ℓ m hm]

private lemma permChain_succ {ℓ : ℕ} (ι : Fin ℓ → G) (σ : Equiv.Perm (Fin ℓ)) {m : ℕ}
    (hm : m < ℓ) : permChain ι σ (m + 1) = insert (ι (σ ⟨m, hm⟩)) (permChain ι σ m) := by
  ext x
  simp only [permChain, mem_image, mem_filter, mem_univ, true_and, Function.comp_apply, mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | him
    · exact Or.inr ⟨i, him, rfl⟩
    · exact Or.inl (by rw [show i = ⟨m, hm⟩ from Fin.ext him])
  · rintro (rfl | ⟨i, him, rfl⟩)
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
    · exact ⟨i, Nat.lt_succ_of_lt him, rfl⟩

private lemma permChain_mem_linkPairs {ℓ : ℕ} {A : Finset G} {ι : Fin ℓ → G}
    (hι : Function.Injective ι) (hA : Finset.univ.image ι = A) (σ : Equiv.Perm (Fin ℓ))
    {k : ℕ} (hk : k + 1 ≤ ℓ) : (permChain ι σ k, permChain ι σ (k + 1)) ∈ linkPairs A k := by
  simp only [linkPairs, mem_filter, mem_product, mem_powersetCard]
  refine ⟨⟨⟨hA ▸ permChain_subset_image ι σ k, card_permChain hι σ (Nat.le_of_succ_le hk)⟩,
    ⟨hA ▸ permChain_subset_image ι σ (k + 1), card_permChain hι σ hk⟩⟩,
    permChain_mono ι σ (Nat.le_succ k)⟩

private lemma permChain_pair_eq_iff {ℓ k : ℕ} {ι : Fin ℓ → G}
    (hι : Function.Injective ι) (hk : k + 1 ≤ ℓ) (σ : Equiv.Perm (Fin ℓ))
    {S : Finset (Fin ℓ)} (hS_card : #S = k) {y : Fin ℓ}
    {X Y : Finset G} (hX : S.image ι = X) (hY : insert (ι y) X = Y) :
    (permChain ι σ k, permChain ι σ (k + 1)) = (X, Y) ↔
      (∀ i : Fin ℓ, i.val < k → σ i ∈ S) ∧ σ ⟨k, hk⟩ = y := by
  let P : Finset (Fin ℓ) := (Finset.univ : Finset (Fin ℓ)).filter fun i ↦ i.val < k
  have hP_card : #P = k := card_filter_val_lt ℓ k (Nat.le_of_succ_le hk)
  have hpc : permChain ι σ k = (P.image σ).image ι := by simp [permChain, P, image_image]
  have hchain_eq : permChain ι σ k = X ↔ ∀ i : Fin ℓ, i.val < k → σ i ∈ S := by
    rw [hpc, ← hX, (image_injective hι).eq_iff]
    refine ⟨fun heq i hi ↦ heq ▸ mem_image_of_mem σ (mem_filter.mpr ⟨mem_univ i, hi⟩),
      fun hsub ↦ eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact hsub i (mem_filter.mp hi).2
    · rw [card_image_of_injective P σ.injective, hP_card, hS_card]
  rw [Prod.ext_iff]; dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := hchain_eq.mp h1
    refine ⟨h1', ?_⟩
    rw [permChain_succ ι σ hk, h1, ← hY] at h2
    have hP_eq : P.image σ = S := (image_injective hι) (hpc.symm.trans (h1.trans hX.symm))
    have hnotX : ι (σ ⟨k, hk⟩) ∉ X := by
      rw [← hX]; intro hmem
      obtain ⟨j, hjS, hj_eq⟩ := mem_image.mp hmem
      have hmemP : σ ⟨k, hk⟩ ∈ P.image σ := hP_eq.symm ▸ (hι hj_eq ▸ hjS)
      obtain ⟨i, hiP, hi_eq⟩ := mem_image.mp hmemP
      have hlt : i.val < k := (mem_filter.mp hiP).2
      rw [σ.injective hi_eq] at hlt; exact Nat.lt_irrefl k hlt
    exact hι ((mem_insert.mp (h2 ▸ mem_insert_self _ _)).resolve_right hnotX)
  · rintro ⟨h1, h2⟩
    have h1' := hchain_eq.mpr h1
    exact ⟨h1', by rw [permChain_succ ι σ hk, h1', h2, hY]⟩

private lemma extract_finset_witness {ℓ k : ℕ} {A : Finset G} {ι : Fin ℓ → G}
    (hι : Function.Injective ι) (hA : Finset.univ.image ι = A) {p : Finset G × Finset G}
    (hp : p ∈ linkPairs A k) :
    ∃ (S : Finset (Fin ℓ)) (y : Fin ℓ),
      #S = k ∧ y ∉ S ∧ S.image ι = p.1 ∧ insert (ι y) p.1 = p.2 := by
  simp only [linkPairs, mem_filter, mem_product, mem_powersetCard] at hp
  obtain ⟨⟨⟨hp1A, hp1c⟩, ⟨hp2A, hp2c⟩⟩, hp12⟩ := hp
  have hsdiff_card : #(p.2 \ p.1) = 1 := by rw [card_sdiff_of_subset hp12, hp1c, hp2c]; omega
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hsdiff_card
  have hz2 : z ∈ p.2 := (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).1
  have hz1 : z ∉ p.1 := (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).2
  obtain ⟨y, _, rfl⟩ := mem_image.mp (hA ▸ hp2A hz2)
  let S : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ ι i ∈ p.1
  have hS_img : S.image ι = p.1 := by
    ext x; simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hx ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hA ▸ hp1A hx); exact ⟨i, hx, rfl⟩⟩
  have hS_card : #S = k := by rw [← card_image_of_injective S hι, hS_img, hp1c]
  have hins : insert (ι y) p.1 = p.2 := by
    rw [← sdiff_union_of_subset hp12, hz_eq, singleton_union]
  exact ⟨S, y, hS_card, fun h ↦ hz1 (mem_filter.mp h).2, hS_img, hins⟩

end DecidableG

private lemma exists_perm_image_eq {ℓ : ℕ} (S₁ S₂ : Finset (Fin ℓ)) (hcard : #S₁ = #S₂) :
    ∃ τ : Equiv.Perm (Fin ℓ), ∀ i : Fin ℓ, τ i ∈ S₂ ↔ i ∈ S₁ := by
  classical
  have eIn : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe])
  have eOut : (S₁ᶜ : Finset (Fin ℓ)) ≃ (S₂ᶜ : Finset (Fin ℓ)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, card_compl, hcard])
  let toF : Fin ℓ → Fin ℓ := fun i ↦
    if hi : i ∈ S₁ then (eIn ⟨i, hi⟩).1 else (eOut ⟨i, mem_compl.mpr hi⟩).1
  let invF : Fin ℓ → Fin ℓ := fun j ↦
    if hj : j ∈ S₂ then (eIn.symm ⟨j, hj⟩).1 else (eOut.symm ⟨j, mem_compl.mpr hj⟩).1
  have hto_in : ∀ {i} (hi : i ∈ S₁), toF i ∈ S₂ := fun {i} hi ↦ by
    dsimp only [toF]; split_ifs; exact (eIn ⟨i, hi⟩).2
  have hto_out : ∀ {i} (hi : i ∉ S₁), toF i ∉ S₂ := fun {i} hi ↦ by
    dsimp only [toF]; split_ifs; exact mem_compl.mp (eOut ⟨i, mem_compl.mpr hi⟩).2
  have hinv_in : ∀ {j} (hj : j ∈ S₂), invF j ∈ S₁ := fun {j} hj ↦ by
    dsimp only [invF]; split_ifs; exact (eIn.symm ⟨j, hj⟩).2
  have hinv_out : ∀ {j} (hj : j ∉ S₂), invF j ∉ S₁ := fun {j} hj ↦ by
    dsimp only [invF]; split_ifs; exact mem_compl.mp (eOut.symm ⟨j, mem_compl.mpr hj⟩).2
  refine ⟨⟨toF, invF, fun i ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases hi : i ∈ S₁
    · have _ := hto_in hi; dsimp only [invF]; split_ifs
      simp only [toF, hi, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · have _ := hto_out hi; dsimp only [invF]; split_ifs
      simp only [toF, hi, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  · by_cases hj : j ∈ S₂
    · have _ := hinv_in hj; dsimp only [toF]; split_ifs
      simp only [invF, hj, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · have _ := hinv_out hj; dsimp only [toF]; split_ifs
      simp only [invF, hj, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  · exact ⟨fun h ↦ by_contra fun hi ↦ hto_out hi h, fun hi ↦ hto_in hi⟩

private lemma exists_perm_image_eq_and_apply_eq {ℓ : ℕ} (S₁ S₂ : Finset (Fin ℓ))
    (hcard : #S₁ = #S₂) {y₁ y₂ : Fin ℓ} (hy₁ : y₁ ∉ S₁) (hy₂ : y₂ ∉ S₂) :
    ∃ τ : Equiv.Perm (Fin ℓ), (∀ i : Fin ℓ, τ i ∈ S₂ ↔ i ∈ S₁) ∧ τ y₁ = y₂ := by
  obtain ⟨τ₁, hτ₁⟩ := exists_perm_image_eq S₁ S₂ hcard
  let τ : Equiv.Perm (Fin ℓ) := Equiv.swap (τ₁ y₁) y₂ * τ₁
  have hτy₁_not : τ₁ y₁ ∉ S₂ := fun h ↦ hy₁ ((hτ₁ y₁).mp h)
  refine ⟨τ, fun i ↦ ?_, by simp [τ]⟩
  simp only [τ, Equiv.Perm.mul_apply, ← hτ₁ i]
  by_cases h1 : τ₁ i = τ₁ y₁
  · rw [h1, Equiv.swap_apply_left]
    exact ⟨fun h ↦ False.elim (hy₂ h), fun h ↦ False.elim (hτy₁_not h)⟩
  · by_cases h2 : τ₁ i = y₂
    · rw [h2, Equiv.swap_apply_right]
      exact ⟨fun h ↦ False.elim (hτy₁_not h), fun h ↦ False.elim (hy₂ h)⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma card_perm_fiber_eq {G : Type*} [DecidableEq G] {ℓ k : ℕ} {A : Finset G}
    {ι : Fin ℓ → G} (hι : Function.Injective ι) (hA : Finset.univ.image ι = A) (hk : k + 1 ≤ ℓ)
    {p₁ p₂ : Finset G × Finset G} (hp₁ : p₁ ∈ linkPairs A k) (hp₂ : p₂ ∈ linkPairs A k) :
    #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p₁) =
      #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p₂) := by
  obtain ⟨S₁, y₁, hS₁c, hy₁, hX₁, hY₁⟩ := extract_finset_witness hι hA hp₁
  obtain ⟨S₂, y₂, hS₂c, hy₂, hX₂, hY₂⟩ := extract_finset_witness hι hA hp₂
  obtain ⟨τ, hτS, hτy⟩ := exists_perm_image_eq_and_apply_eq S₁ S₂ (hS₁c.trans hS₂c.symm) hy₁ hy₂
  refine card_nbij' (fun σ ↦ τ * σ) (fun σ ↦ τ⁻¹ * σ) ?_ ?_ (fun σ _ ↦ by simp) (fun σ _ ↦ by simp)
  · intro σ hσ; simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    rw [permChain_pair_eq_iff hι hk σ hS₁c hX₁ hY₁] at hσ
    rw [permChain_pair_eq_iff hι hk (τ * σ) hS₂c hX₂ hY₂]
    exact ⟨fun i hi ↦ (hτS (σ i)).mpr (hσ.1 i hi), by simp [hσ.2, hτy]⟩
  · intro σ hσ; simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    rw [permChain_pair_eq_iff hι hk σ hS₂c hX₂ hY₂] at hσ
    rw [permChain_pair_eq_iff hι hk (τ⁻¹ * σ) hS₁c hX₁ hY₁]
    refine ⟨fun i hi ↦ ?_, τ.injective (by simpa [hτy] using hσ.2)⟩
    rw [← hτS]
    have hinv : τ ((τ⁻¹ * σ) i) = σ i := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
    rw [hinv]; exact hσ.1 i hi

private lemma card_perm_filter_mem_subset {G : Type*} [DecidableEq G] {ℓ k : ℕ} {A : Finset G}
    {ι : Fin ℓ → G} (hι : Function.Injective ι) (hA : Finset.univ.image ι = A) (hk : k + 1 ≤ ℓ)
    {p₀ : Finset G × Finset G} (hp₀ : p₀ ∈ linkPairs A k)
    {Q : Finset (Finset G × Finset G)} (hQ : Q ⊆ linkPairs A k) :
    #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) ∈ Q) =
      #Q * #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p₀) := by
  let fiber : Finset G × Finset G → Finset (Equiv.Perm (Fin ℓ)) := fun p ↦
    (Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
      fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p
  have hpart : ((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
      fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) ∈ Q) = Q.biUnion fiber := by
    ext σ; simp only [mem_filter, mem_univ, true_and, mem_biUnion, fiber]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hp, hσ⟩ ↦ hσ ▸ hp⟩
  have hdisj : Set.PairwiseDisjoint (Q : Set (Finset G × Finset G)) fiber := by
    refine fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦ ?_
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hc_eq : ∀ p ∈ Q, #(fiber p) = #(fiber p₀) :=
    fun p hp ↦ card_perm_fiber_eq hι hA hk (hQ hp) hp₀
  rw [hpart, card_biUnion hdisj, sum_congr rfl hc_eq, sum_const, smul_eq_mul]

private lemma two_mul_card_filter_le_lt {α : Type*} (s : Finset α) (deg : α → ℕ) (d t : ℕ)
    (hbound : ∀ x ∈ s, deg x ≤ d) (hs_pos : 0 < #s)
    (hdeg_sum : 2 * (#s * d) ≤ 3 * ∑ x ∈ s, deg x) (ht : 3 * t < d) :
    2 * #(s.filter fun x ↦ deg x ≤ t) < #s := by
  classical
  let bad := s.filter fun x ↦ deg x ≤ t
  let good := s.filter fun x ↦ ¬ (deg x ≤ t)
  have hcard_split : #bad + #good = #s := card_filter_add_card_filter_not (fun x ↦ deg x ≤ t)
  have hsum_split : ∑ x ∈ bad, deg x + ∑ x ∈ good, deg x = ∑ x ∈ s, deg x :=
    sum_filter_add_sum_filter_not s (fun x ↦ deg x ≤ t) deg
  have hbad_le : ∑ x ∈ bad, deg x ≤ #bad * t :=
    (sum_le_card_nsmul bad deg t fun x hx ↦ (mem_filter.mp hx).2).trans_eq (smul_eq_mul _ _)
  have hgood_le : ∑ x ∈ good, deg x ≤ #good * d :=
    (sum_le_card_nsmul good deg d fun x hx ↦ hbound x (mem_filter.mp hx).1).trans_eq
      (smul_eq_mul _ _)
  by_contra! hle
  change #s ≤ 2 * #bad at hle
  nlinarith

end ChainHelpers

section SzemerediErdosEggleston

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def isGoodLink (ℓ : ℕ) (p : Finset G × Finset G) : Prop :=
  100 * #(p.2.nonemptySubsetSum \ p.1.nonemptySubsetSum) ≤ ℓ

private instance (ℓ : ℕ) : DecidablePred (isGoodLink (G := G) ℓ) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ≤ _))

private lemma card_missing_links_lt {ℓ k₀ L : ℕ} {A : Finset G} {ι : Fin ℓ → G}
    (hℓ : 0 < ℓ) (hA : Finset.univ.image ι = A)
    (hcontra : 10000 * #A.nonemptySubsetSum < ℓ ^ 2) (σ : Equiv.Perm (Fin ℓ)) :
    100 * #((Ico k₀ (k₀ + L)).filter fun k ↦
      ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) < ℓ := by
  classical
  let S : ℕ → Finset G := fun k ↦
    (permChain ι σ (k + 1)).nonemptySubsetSum \ (permChain ι σ k).nonemptySubsetSum
  let miss : Finset ℕ := (Ico k₀ (k₀ + L)).filter fun k ↦
    ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))
  change 100 * #miss < ℓ
  rcases miss.eq_empty_or_nonempty with hm_emp | hm_ne
  · simpa [hm_emp] using hℓ
  have hdisj : Set.PairwiseDisjoint (miss : Set ℕ) S := by
    refine fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (mem_sdiff.mp hx₂).2 (nonemptySubsetSum_mono (permChain_mono ι σ hlt)
        (mem_sdiff.mp hx₁).1)
    · exact (mem_sdiff.mp hx₁).2 (nonemptySubsetSum_mono (permChain_mono ι σ hlt)
        (mem_sdiff.mp hx₂).1)
  have hbi_sub : miss.biUnion S ⊆ A.nonemptySubsetSum := by
    intro x hx; obtain ⟨k, _, hxk⟩ := mem_biUnion.mp hx
    exact nonemptySubsetSum_mono (hA ▸ permChain_subset_image ι σ (k + 1)) (mem_sdiff.mp hxk).1
  have hsum_le : ∑ k ∈ miss, #(S k) ≤ #A.nonemptySubsetSum := by
    rw [← card_biUnion hdisj]; exact card_le_card hbi_sub
  have hterm : ∀ k ∈ miss, ℓ < 100 * #(S k) := fun k hk ↦ by
    simpa only [isGoodLink, S, not_le] using (mem_filter.mp hk).2
  have hsum_lt : #miss * ℓ < 100 * ∑ k ∈ miss, #(S k) := by
    calc
      #miss * ℓ = ∑ _k ∈ miss, ℓ := by simp [sum_const, smul_eq_mul]
      _ < ∑ k ∈ miss, 100 * #(S k) := sum_lt_sum_of_nonempty hm_ne hterm
      _ = 100 * ∑ k ∈ miss, #(S k) := (mul_sum miss (fun k ↦ #(S k)) 100).symm
  have hmul_lt : 100 * #miss * ℓ < ℓ * ℓ := by
    calc
      100 * #miss * ℓ = 100 * (#miss * ℓ) := by ring
      _ < 100 * (100 * ∑ k ∈ miss, #(S k)) := Nat.mul_lt_mul_of_pos_left hsum_lt (by omega)
      _ ≤ 100 * (100 * #A.nonemptySubsetSum) := by gcongr
      _ = 10000 * #A.nonemptySubsetSum := by ring
      _ < ℓ ^ 2 := hcontra
      _ = ℓ * ℓ := sq ℓ
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

private lemma card_badPairs_mul_card_perm_le {ℓ k : ℕ} {A : Finset G} {ι : Fin ℓ → G}
    (hι : Function.Injective ι) (hA : Finset.univ.image ι = A) (hk : k + 1 ≤ ℓ)
    (hbad : 3 * #((linkPairs A k).filter (isGoodLink ℓ)) < 2 * #(linkPairs A k)) :
    #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) <
      3 * #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) := by
  classical
  let p₀ : Finset G × Finset G := (permChain ι 1 k, permChain ι 1 (k + 1))
  have hp₀ : p₀ ∈ linkPairs A k := permChain_mem_linkPairs hι hA 1 hk
  have huniv_eq : #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) =
      #(linkPairs A k) * #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p₀) := by
    have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        (fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) ∈ linkPairs A k) = Finset.univ := by
      ext σ; simp [permChain_mem_linkPairs hι hA σ hk]
    calc
      #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) =
          #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
            fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) ∈ linkPairs A k) := by rw [hfilt]
      _ = _ := card_perm_filter_mem_subset hι hA hk hp₀ Subset.rfl
  let badPairs := (linkPairs A k).filter (fun p ↦ ¬ isGoodLink ℓ p)
  have hbad_perm_eq : #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) =
      #badPairs * #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p₀) := by
    have hfilt : ((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
          fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) =
        ((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
          fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) ∈ badPairs) := by
      ext σ; simp only [mem_filter, mem_univ, true_and, badPairs]
      exact ⟨fun h ↦ ⟨permChain_mem_linkPairs hι hA σ hk, h⟩, fun h ↦ h.2⟩
    rw [hfilt]
    exact card_perm_filter_mem_subset hι hA hk hp₀ (filter_subset _ _)
  have hsplit := card_filter_add_card_filter_not (isGoodLink (G := G) ℓ) (s := linkPairs A k)
  have hpos_fib : 0 < #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
      fun σ ↦ (permChain ι σ k, permChain ι σ (k + 1)) = p₀) :=
    card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ 1, rfl⟩⟩
  rw [huniv_eq, hbad_perm_eq]
  nlinarith

private lemma exists_two_consecutive_dense_levels {A : Finset G} (hℓ : 10000 < #A)
    (hcontra : 10000 * #A.nonemptySubsetSum < #A ^ 2) :
    ∃ k ∈ Ico (#A / 4 + 1) (#A / 4 + 2 * (#A / 4)),
      2 * #(linkPairs A k) ≤ 3 * #((linkPairs A k).filter (isGoodLink #A)) ∧
      2 * #(linkPairs A (k - 1)) ≤ 3 * #((linkPairs A (k - 1)).filter (isGoodLink #A)) := by
  classical
  let ℓ := #A
  let q := ℓ / 4
  let k₀ := q
  let L := 2 * q
  let e : Fin ℓ ≃ A := (Fintype.equivFinOfCardEq (by simp [ℓ])).symm
  let ι : Fin ℓ → G := fun i ↦ (e i).1
  have hι : Function.Injective ι := Subtype.coe_injective.comp e.injective
  have hA : Finset.univ.image ι = A := by
    ext x; simp only [mem_image, mem_univ, true_and, ι]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  let badLevels : Finset ℕ := (Ico k₀ (k₀ + L)).filter fun k ↦
    3 * #((linkPairs A k).filter (isGoodLink ℓ)) < 2 * #(linkPairs A k)
  let missPerm : Equiv.Perm (Fin ℓ) → Finset ℕ := fun σ ↦
    (Ico k₀ (k₀ + L)).filter fun k ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))
  have hmiss_lt : ∀ σ : Equiv.Perm (Fin ℓ), 100 * #(missPerm σ) < ℓ :=
    fun σ ↦ card_missing_links_lt (by omega) hA hcontra σ
  have hsum_swap : ∑ k ∈ badLevels, #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
        fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) ≤
      ∑ σ : Equiv.Perm (Fin ℓ), #(missPerm σ) := by
    have hle1 : ∑ k ∈ badLevels, #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
          fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) ≤
        ∑ k ∈ Ico k₀ (k₀ + L), #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
          fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) :=
      sum_le_sum_of_subset (filter_subset _ _)
    refine hle1.trans_eq ?_
    simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
    exact sum_congr rfl fun σ _ ↦ by simp only [missPerm, sum_filter]
  have hbad_bound : 100 * #badLevels < 3 * ℓ := by
    have h1 : #badLevels * #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) ≤
        3 * ∑ σ : Equiv.Perm (Fin ℓ), #(missPerm σ) := by
      calc
        #badLevels * #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) =
            ∑ _k ∈ badLevels, #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) := by
          simp [sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ badLevels, 3 * #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
            fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) :=
          sum_le_sum fun k hk ↦ (card_badPairs_mul_card_perm_le hι hA
            (by have := (mem_Ico.mp (mem_filter.mp hk).1).2; omega)
            (mem_filter.mp hk).2).le
        _ = 3 * ∑ k ∈ badLevels, #((Finset.univ : Finset (Equiv.Perm (Fin ℓ))).filter
            fun σ ↦ ¬ isGoodLink ℓ (permChain ι σ k, permChain ι σ (k + 1))) :=
          (mul_sum _ _ _).symm
        _ ≤ 3 * ∑ σ : Equiv.Perm (Fin ℓ), #(missPerm σ) := by gcongr
    have h2 : 100 * ∑ σ : Equiv.Perm (Fin ℓ), #(missPerm σ) <
        ℓ * #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) := by
      calc
        100 * ∑ σ : Equiv.Perm (Fin ℓ), #(missPerm σ) =
            ∑ σ : Equiv.Perm (Fin ℓ), 100 * #(missPerm σ) := mul_sum _ _ _
        _ < ∑ _σ : Equiv.Perm (Fin ℓ), ℓ :=
          sum_lt_sum_of_nonempty ⟨1, mem_univ 1⟩ fun σ _ ↦ hmiss_lt σ
        _ = ℓ * #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) := by
          simp [sum_const, smul_eq_mul, mul_comm]
    exact Nat.lt_of_mul_lt_mul_right (by nlinarith :
      100 * #badLevels * #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))) <
        3 * ℓ * #(Finset.univ : Finset (Equiv.Perm (Fin ℓ))))
  by_contra! hno
  have hpair_hit : ∀ j ∈ range q, k₀ + 2 * j ∈ badLevels ∨ k₀ + 2 * j + 1 ∈ badLevels := by
    intro j hj; have hjq : j < q := mem_range.mp hj
    have hnot := hno (k₀ + 2 * j + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hnot
    by_contra! hboth
    have hm1 : k₀ + 2 * j ∈ Ico k₀ (k₀ + L) := mem_Ico.mpr ⟨by omega, by omega⟩
    have hm2 : k₀ + 2 * j + 1 ∈ Ico k₀ (k₀ + L) := mem_Ico.mpr ⟨by omega, by omega⟩
    have h1 := hboth.1; have h2 := hboth.2
    simp only [badLevels, mem_filter, hm1, hm2, true_and, not_lt] at h1 h2
    have hlt := hnot h2; dsimp only [ℓ] at h1 hlt; omega
  let pick : ℕ → ℕ := fun j ↦ if k₀ + 2 * j ∈ badLevels then k₀ + 2 * j else k₀ + 2 * j + 1
  have hpick_mem : ∀ j ∈ range q, pick j ∈ badLevels := fun j hj ↦ by
    dsimp only [pick]; split_ifs with h
    · exact h
    · exact (hpair_hit j hj).resolve_left h
  have hpick_inj : Set.InjOn pick (range q) := fun j₁ _ j₂ _ heq ↦ by
    dsimp only [pick] at heq; split_ifs at heq <;> omega
  have hq_le : q ≤ #badLevels := by
    rw [← card_range q]; exact card_le_card_of_injOn pick hpick_mem hpick_inj
  omega

private lemma card_linkPairs_and_filter_upper {A : Finset G} {k : ℕ} :
    #(linkPairs A k) = #(A.powersetCard k) * (#A - k) ∧
      #((linkPairs A k).filter (isGoodLink #A)) =
        ∑ D ∈ A.powersetCard k, #((A \ D).filter fun b ↦ isGoodLink #A (D, insert b D)) := by
  classical
  let F : Finset G → Finset (Finset G × Finset G) := fun D ↦
    (A \ D).image fun b ↦ (D, insert b D)
  have hlink_eq : linkPairs A k = (A.powersetCard k).biUnion F := by
    ext ⟨X, Y⟩
    simp only [linkPairs, mem_filter, mem_product, mem_powersetCard, mem_biUnion, mem_image, F]
    constructor
    · rintro ⟨⟨⟨hXA, hXc⟩, ⟨hYA, hYc⟩⟩, hXY⟩
      have hsdiff : #(Y \ X) = 1 := by rw [card_sdiff_of_subset hXY, hXc, hYc]; omega
      obtain ⟨b, hb_eq⟩ := card_eq_one.mp hsdiff
      have hb_sdiff : b ∈ Y \ X := hb_eq ▸ mem_singleton_self b
      refine ⟨X, ⟨hXA, hXc⟩, b, mem_sdiff.mpr ⟨hYA (mem_sdiff.mp hb_sdiff).1,
        (mem_sdiff.mp hb_sdiff).2⟩, Prod.ext rfl ?_⟩
      dsimp only; rw [← sdiff_union_of_subset hXY, hb_eq, singleton_union]
    · rintro ⟨D, ⟨hDA, hDc⟩, b, hb, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      exact ⟨⟨⟨hDA, hDc⟩, ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hb).1, hDA⟩,
        by rw [card_insert_of_notMem (mem_sdiff.mp hb).2, hDc]⟩⟩, subset_insert b D⟩
  have hdisj : Set.PairwiseDisjoint (A.powersetCard k : Set (Finset G)) F := by
    refine fun D₁ _ D₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨b₁, _, rfl⟩ := mem_image.mp hp₁
    obtain ⟨b₂, _, heq⟩ := mem_image.mp hp₂
    exact hne (congrArg Prod.fst heq).symm
  have hinj : ∀ D ∈ A.powersetCard k,
      Set.InjOn (fun b ↦ (D, insert b D)) ((A \ D : Finset G) : Set G) := fun D _ b₁ hb₁ b₂ _ heq ↦
    let h2 : insert b₁ D = insert b₂ D := congrArg Prod.snd heq
    (mem_insert.mp (h2 ▸ mem_insert_self b₁ D)).resolve_right (mem_sdiff.mp (mem_coe.mp hb₁)).2
  constructor
  · rw [hlink_eq, card_biUnion hdisj]
    have hterm : ∀ D ∈ A.powersetCard k, #(F D) = #A - k := fun D hD ↦ by
      obtain ⟨hDA, hDc⟩ := mem_powersetCard.mp hD
      dsimp only [F]; rw [card_image_of_injOn (hinj D hD), card_sdiff_of_subset hDA, hDc]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  · rw [hlink_eq, filter_biUnion, card_biUnion]
    · refine sum_congr rfl fun D hD ↦ ?_
      dsimp only [F]; rw [filter_image]
      exact card_image_of_injOn ((hinj D hD).mono (coe_subset.mpr (filter_subset _ _)))
    · exact fun D₁ hD₁ D₂ hD₂ hne ↦ (hdisj hD₁ hD₂ hne).mono (filter_subset _ _) (filter_subset _ _)

private lemma card_linkPairs_pred_and_filter_lower {A : Finset G} {k : ℕ} (hk1 : 1 ≤ k) :
    #(linkPairs A (k - 1)) = #(A.powersetCard k) * k ∧
      #((linkPairs A (k - 1)).filter (isGoodLink #A)) =
        ∑ D ∈ A.powersetCard k, #(D.filter fun a ↦ isGoodLink #A (D.erase a, D)) := by
  classical
  let F : Finset G → Finset (Finset G × Finset G) := fun D ↦ D.image fun a ↦ (D.erase a, D)
  have hlink_eq : linkPairs A (k - 1) = (A.powersetCard k).biUnion F := by
    ext ⟨X, D⟩
    simp only [linkPairs, mem_filter, mem_product, mem_powersetCard, mem_biUnion, mem_image, F]
    rw [Nat.sub_add_cancel hk1]
    constructor
    · rintro ⟨⟨⟨hXA, hXc⟩, ⟨hDA, hDc⟩⟩, hXD⟩
      have hsdiff : #(D \ X) = 1 := by rw [card_sdiff_of_subset hXD, hXc, hDc]; omega
      obtain ⟨a, ha_eq⟩ := card_eq_one.mp hsdiff
      have ha_sdiff : a ∈ D \ X := ha_eq ▸ mem_singleton_self a
      refine ⟨D, ⟨hDA, hDc⟩, a, (mem_sdiff.mp ha_sdiff).1, Prod.ext ?_ rfl⟩
      ext z; constructor
      · intro hzD; obtain ⟨hza, hzD'⟩ := mem_erase.mp hzD
        exact by_contra fun hzX ↦ hza (mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨hzD', hzX⟩))
      · intro hzX; exact mem_erase.mpr ⟨fun hza ↦ (mem_sdiff.mp ha_sdiff).2 (hza ▸ hzX), hXD hzX⟩
    · rintro ⟨D', ⟨hD'A, hD'c⟩, a, haD', hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      exact ⟨⟨⟨(erase_subset a D').trans hD'A, by rw [card_erase_of_mem haD', hD'c]⟩,
        ⟨hD'A, hD'c⟩⟩, erase_subset a D'⟩
  have hdisj : Set.PairwiseDisjoint (A.powersetCard k : Set (Finset G)) F := by
    refine fun D₁ _ D₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp hp₁; obtain ⟨a₂, _, heq⟩ := mem_image.mp hp₂
    exact hne (congrArg Prod.snd heq).symm
  have hinj : ∀ D ∈ A.powersetCard k, Set.InjOn (fun a ↦ (D.erase a, D)) D := by
    intro D _ a₁ ha₁ a₂ ha₂ heq
    have h1 : D.erase a₁ = D.erase a₂ := congrArg Prod.fst heq
    exact by_contra fun hne ↦ (h1 ▸ notMem_erase a₁ D) (mem_erase.mpr ⟨hne, mem_coe.mp ha₁⟩)
  constructor
  · rw [hlink_eq, card_biUnion hdisj]
    have hterm : ∀ D ∈ A.powersetCard k, #(F D) = k := fun D hD ↦ by
      dsimp only [F]; rw [card_image_of_injOn (hinj D hD), (mem_powersetCard.mp hD).2]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  · rw [hlink_eq, filter_biUnion, card_biUnion]
    · refine sum_congr rfl fun D hD ↦ ?_
      dsimp only [F]; rw [filter_image]
      exact card_image_of_injOn ((hinj D hD).mono (coe_subset.mpr (filter_subset _ _)))
    · exact fun D₁ hD₁ D₂ hD₂ hne ↦ (hdisj hD₁ hD₂ hne).mono (filter_subset _ _) (filter_subset _ _)

private lemma exists_subset_dense_deg {A : Finset G} (hℓ : 10000 < #A)
    (hcontra : 10000 * #A.nonemptySubsetSum < #A ^ 2) :
    ∃ (k : ℕ) (D : Finset G), D ∈ A.powersetCard k ∧
      #A / 48 < #((A \ D).filter fun b ↦ isGoodLink #A (D, insert b D)) ∧
      #A / 48 < #(D.filter fun a ↦ isGoodLink #A (D.erase a, D)) := by
  obtain ⟨k, hkIco, hdens_up, hdens_lo⟩ := exists_two_consecutive_dense_levels hℓ hcontra
  obtain ⟨hk_lo, hk_hi⟩ := mem_Ico.mp hkIco
  have hk_le : k ≤ #A := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hlinks_up, hsum_up⟩ := card_linkPairs_and_filter_upper (A := A) (k := k)
  obtain ⟨hlinks_lo, hsum_lo⟩ := card_linkPairs_pred_and_filter_lower (A := A) hk1
  let upperDeg : Finset G → ℕ := fun D ↦ #((A \ D).filter fun b ↦ isGoodLink #A (D, insert b D))
  let lowerDeg : Finset G → ℕ := fun D ↦ #(D.filter fun a ↦ isGoodLink #A (D.erase a, D))
  let BAD_up := (A.powersetCard k).filter fun D ↦ upperDeg D ≤ #A / 48
  let BAD_lo := (A.powersetCard k).filter fun D ↦ lowerDeg D ≤ #A / 48
  have hM_pos : 0 < #(A.powersetCard k) := by rw [card_powersetCard]; exact Nat.choose_pos hk_le
  have hBAD_up_bound : 2 * #BAD_up < #(A.powersetCard k) := by
    refine two_mul_card_filter_le_lt (A.powersetCard k) upperDeg (#A - k) (#A / 48)
      (fun D hD ↦ ?_) hM_pos ?_ (by omega)
    · obtain ⟨hDA, hDc⟩ := mem_powersetCard.mp hD
      exact (card_filter_le _ _).trans_eq (by rw [card_sdiff_of_subset hDA, hDc])
    · rw [← hlinks_up, ← hsum_up]; exact hdens_up
  have hBAD_lo_bound : 2 * #BAD_lo < #(A.powersetCard k) := by
    refine two_mul_card_filter_le_lt (A.powersetCard k) lowerDeg k (#A / 48)
      (fun D hD ↦ (card_filter_le _ _).trans_eq (mem_powersetCard.mp hD).2) hM_pos ?_ (by omega)
    rw [← hlinks_lo, ← hsum_lo]; exact hdens_lo
  have hdiff_ne : (A.powersetCard k \ (BAD_up ∪ BAD_lo)).Nonempty := by
    rw [← card_pos]
    have hsub : BAD_up ∪ BAD_lo ⊆ A.powersetCard k :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hunion_le := card_union_le BAD_up BAD_lo
    rw [card_sdiff_of_subset hsub]
    omega
  obtain ⟨D, hD⟩ := hdiff_ne
  obtain ⟨hDk, hDnot⟩ := mem_sdiff.mp hD
  refine ⟨k, D, hDk, ?_, ?_⟩
  · by_contra! hle; exact hDnot (mem_union_left _ (mem_filter.mpr ⟨hDk, hle⟩))
  · by_contra! hle; exact hDnot (mem_union_right _ (mem_filter.mpr ⟨hDk, hle⟩))

private lemma zero_mem_nonemptySubsetSum_of_dense_deg {A D : Finset G} (hDA : D ⊆ A)
    (hup : #A / 48 < #((A \ D).filter fun b ↦ isGoodLink #A (D, insert b D)))
    (hlo : #A / 48 < #(D.filter fun a ↦ isGoodLink #A (D.erase a, D))) :
    (0 : G) ∈ A.nonemptySubsetSum := by
  classical
  let D_up := (A \ D).filter fun b ↦ isGoodLink #A (D, insert b D)
  let D_lo := D.filter fun a ↦ isGoodLink #A (D.erase a, D)
  let s : G := ∑ x ∈ D, x
  let c : ℕ := #A / 100
  have hstep1 : ∀ b ∈ D_up, #D_lo - c ≤ #(D_lo.filter fun a ↦ s - a + b ∈ D.nonemptySubsetSum) := by
    intro b hb
    have hb_good : 100 * #((insert b D).nonemptySubsetSum \ D.nonemptySubsetSum) ≤ #A :=
      (mem_filter.mp hb).2
    have hbD : b ∉ D := (mem_sdiff.mp (mem_filter.mp hb).1).2
    have hdiff_le : #((insert b D).nonemptySubsetSum \ D.nonemptySubsetSum) ≤ c :=
      Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [mul_comm] using hb_good)
    let f : G → G := fun a ↦ s - a + b
    have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ by
      dsimp only [f] at h
      have hsub : s - a₁ = s - a₂ := add_right_cancel h
      rw [sub_eq_add_neg, sub_eq_add_neg] at hsub
      exact neg_inj.mp (add_left_cancel hsub)
    have hf_mem : ∀ a ∈ D_lo, f a ∈ (insert b D).nonemptySubsetSum := fun a ha ↦ by
      have haD : a ∈ D := (mem_filter.mp ha).1
      have hb_not_er : b ∉ D.erase a := fun h ↦ hbD (mem_of_mem_erase h)
      have hsum : ∑ x ∈ insert b (D.erase a), x = f a := by
        rw [sum_insert hb_not_er, sum_erase_eq_sub haD]; simp only [s, f]; abel
      exact mem_nonemptySubsetSum.mpr ⟨insert b (D.erase a),
        insert_subset_insert b (erase_subset a D), insert_nonempty b _, hsum⟩
    let badA := D_lo.filter fun a ↦ f a ∉ D.nonemptySubsetSum
    have hbadA_sub : badA.image f ⊆ (insert b D).nonemptySubsetSum \ D.nonemptySubsetSum := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨hf_mem a (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
    have hbadA_le : #badA ≤ c := by
      rw [← card_image_of_injective badA hf_inj]; exact (card_le_card hbadA_sub).trans hdiff_le
    have hsplit := card_filter_add_card_filter_not (fun a ↦ f a ∈ D.nonemptySubsetSum) (s := D_lo)
    change #(D_lo.filter fun a ↦ s - a + b ∈ D.nonemptySubsetSum) + #badA = #D_lo at hsplit
    omega
  have hsum_comm : ∑ b ∈ D_up, #(D_lo.filter fun a ↦ s - a + b ∈ D.nonemptySubsetSum) =
      ∑ a ∈ D_lo, #(D_up.filter fun b ↦ s - a + b ∈ D.nonemptySubsetSum) := by
    simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
  have hsum_pairs : #D_up * (#D_lo - c) ≤
      ∑ a ∈ D_lo, #(D_up.filter fun b ↦ s - a + b ∈ D.nonemptySubsetSum) := by
    rw [← hsum_comm]
    calc
      #D_up * (#D_lo - c) = ∑ _b ∈ D_up, (#D_lo - c) := by simp [sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ D_up, #(D_lo.filter fun a ↦ s - a + b ∈ D.nonemptySubsetSum) := sum_le_sum hstep1
  have h2c : 2 * (#A / 100) ≤ #A / 48 := by omega
  have hu_ge : 2 * c + 1 ≤ #D_up := by
    change 2 * (#A / 100) + 1 ≤ #D_up; change #A / 48 < #D_up at hup; omega
  have hv_ge : 2 * c + 1 ≤ #D_lo := by
    change 2 * (#A / 100) + 1 ≤ #D_lo; change #A / 48 < #D_lo at hlo; omega
  let d : ℕ := #D_lo - c
  have hd_eq : #D_lo = d + c := by omega
  have hd_pos : c + 1 ≤ d := by omega
  have hprod_gt : #D_lo * c < #D_up * (#D_lo - c) := by
    calc
      #D_lo * c = (d + c) * c := by rw [hd_eq]
      _ < #D_up * d := by nlinarith
  have hsum_gt : #D_lo * c < ∑ a ∈ D_lo, #(D_up.filter fun b ↦ s - a + b ∈ D.nonemptySubsetSum) :=
    hprod_gt.trans_le hsum_pairs
  have hex_a : ∃ a₀ ∈ D_lo, c < #(D_up.filter fun b ↦ s - a₀ + b ∈ D.nonemptySubsetSum) := by
    by_contra! hle
    have := sum_le_sum hle; simp only [sum_const, smul_eq_mul] at this; omega
  obtain ⟨a₀, ha₀_mem, ha₀_gt⟩ := hex_a
  have ha₀D : a₀ ∈ D := (mem_filter.mp ha₀_mem).1
  have ha₀_good : 100 * #(D.nonemptySubsetSum \ (D.erase a₀).nonemptySubsetSum) ≤ #A :=
    (mem_filter.mp ha₀_mem).2
  have hdiff_le' : #(D.nonemptySubsetSum \ (D.erase a₀).nonemptySubsetSum) ≤ c :=
    Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [mul_comm] using ha₀_good)
  let W := D_up.filter fun b ↦ s - a₀ + b ∈ D.nonemptySubsetSum
  let g : G → G := fun b ↦ s - a₀ + b
  have hg_inj : Function.Injective g := fun _ _ h ↦ add_left_cancel h
  have hWg_card : c < #(W.image g) := by rw [card_image_of_injective W hg_inj]; exact ha₀_gt
  have hnot_sub : ¬ (W.image g ⊆ D.nonemptySubsetSum \ (D.erase a₀).nonemptySubsetSum) := by
    intro hsub; have := (card_le_card hsub).trans hdiff_le'; omega
  rw [not_subset] at hnot_sub
  obtain ⟨y, hyW, hy_not⟩ := hnot_sub
  obtain ⟨b₀, hb₀W, rfl⟩ := mem_image.mp hyW
  have hb₀_sdiff : b₀ ∈ A \ D := (mem_filter.mp (mem_filter.mp hb₀W).1).1
  have hb₀A : b₀ ∈ A := (mem_sdiff.mp hb₀_sdiff).1
  have hb₀D : b₀ ∉ D := (mem_sdiff.mp hb₀_sdiff).2
  have hy_er : s - a₀ + b₀ ∈ (D.erase a₀).nonemptySubsetSum :=
    by_contra fun hnot ↦ hy_not (mem_sdiff.mpr ⟨(mem_filter.mp hb₀W).2, hnot⟩)
  obtain ⟨D₁, hD₁_sub, _, hD₁_sum⟩ := mem_nonemptySubsetSum.mp hy_er
  have hDer_split : ∑ x ∈ (D.erase a₀) \ D₁, x + ∑ x ∈ D₁, x = ∑ x ∈ D.erase a₀, x :=
    sum_sdiff hD₁_sub
  have hzero_sum : ∑ x ∈ insert b₀ ((D.erase a₀) \ D₁), x = 0 := by
    have hb₀_not : b₀ ∉ (D.erase a₀) \ D₁ := fun h ↦
      hb₀D (mem_of_mem_erase (mem_sdiff.mp h).1)
    have hs_sub : s - a₀ = ∑ x ∈ D.erase a₀, x := (sum_erase_eq_sub ha₀D).symm
    rw [sum_insert hb₀_not]
    calc
      b₀ + ∑ x ∈ (D.erase a₀) \ D₁, x =
          (∑ x ∈ (D.erase a₀) \ D₁, x + ∑ x ∈ D₁, x + b₀) - ∑ x ∈ D₁, x := by abel
      _ = (s - a₀ + b₀) - ∑ x ∈ D₁, x := by rw [hDer_split, hs_sub]
      _ = ∑ x ∈ D₁, x - ∑ x ∈ D₁, x := by rw [hD₁_sum]
      _ = 0 := sub_self _
  exact mem_nonemptySubsetSum.mpr ⟨insert b₀ ((D.erase a₀) \ D₁),
    insert_subset_iff.mpr ⟨hb₀A, sdiff_subset.trans ((erase_subset a₀ D).trans hDA)⟩,
    insert_nonempty b₀ _, hzero_sum⟩

/-- **Szemerédi's theorem on the Erdős–Eggleston conjecture**: for any finite subset `A` of an
additive commutative group `G` such that `0 ∉ A.nonemptySubsetSum`, we have
`A.card ^ 2 ≤ 10000 * A.nonemptySubsetSum.card`. -/
theorem card_sq_le_mul_card_nonemptySubsetSum {A : Finset G} (h0 : (0 : G) ∉ A.nonemptySubsetSum) :
    #A ^ 2 ≤ 10000 * #A.nonemptySubsetSum := by
  rcases le_or_gt #A 10000 with hle | hgt
  · calc
      #A ^ 2 = #A * #A := sq #A
      _ ≤ 10000 * #A := Nat.mul_le_mul_right #A hle
      _ ≤ 10000 * #A.nonemptySubsetSum :=
        Nat.mul_le_mul_left 10000 (card_le_card_nonemptySubsetSum A)
  · by_contra! hcontra
    obtain ⟨k, D, hDk, hup, hlo⟩ := exists_subset_dense_deg hgt hcontra
    exact h0 (zero_mem_nonemptySubsetSum_of_dense_deg (mem_powersetCard.mp hDk).1 hup hlo)

/-- Real-division form of Szemerédi's theorem on the Erdős–Eggleston conjecture: if
`0 ∉ A.nonemptySubsetSum`, then `(A.card : ℝ) ^ 2 / 10000 ≤ A.nonemptySubsetSum.card`. -/
theorem card_sq_div_le_card_nonemptySubsetSum {A : Finset G} (h0 : (0 : G) ∉ A.nonemptySubsetSum) :
    (A.card : ℝ) ^ 2 / 10000 ≤ (A.nonemptySubsetSum.card : ℝ) := by
  have hnat : (A.card : ℝ) ^ 2 ≤ 10000 * (A.nonemptySubsetSum.card : ℝ) := by
    exact_mod_cast card_sq_le_mul_card_nonemptySubsetSum h0
  linarith

end SzemerediErdosEggleston

/-! ### 3. Erdős–Heilbronn zero-sum corollaries -/

private lemma card_le_natCard_of_finite {G : Type*} [Finite G] (s : Finset G) :
    #s ≤ Nat.card G :=
  (Nat.card_eq_finsetCard s).symm.trans_le
    (Nat.card_le_card_of_injective (Subtype.val : s → G) Subtype.coe_injective)

section ErdosHeilbronn

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- **Erdős–Heilbronn zero-sum corollary (quadratic cardinality threshold)**: in any finite
additive commutative group `G`, any finite subset `A ⊆ G` with `10000 * Nat.card G < #A ^ 2`
contains a nonempty subset summing to `0`. -/
theorem zero_mem_nonemptySubsetSum_of_card_sq_gt {A : Finset G}
    (hA : 10000 * Nat.card G < #A ^ 2) : (0 : G) ∈ A.nonemptySubsetSum := by
  by_contra h0
  have hbound := card_sq_le_mul_card_nonemptySubsetSum h0
  have hcard : #A.nonemptySubsetSum ≤ Nat.card G := card_le_natCard_of_finite A.nonemptySubsetSum
  have hmul : #A ^ 2 ≤ 10000 * Nat.card G := hbound.trans (Nat.mul_le_mul_left 10000 hcard)
  omega

/-- **Erdős–Heilbronn zero-sum corollary (square-root threshold)**: in any finite additive
commutative group `G`, any subset `A ⊆ G` with `101 * Real.sqrt (Nat.card G) ≤ #A` contains a
nonempty subset summing to `0`. -/
theorem zero_mem_nonemptySubsetSum_of_sqrt_le {A : Finset G}
    (hA : 101 * Real.sqrt (Nat.card G) ≤ (A.card : ℝ)) : (0 : G) ∈ A.nonemptySubsetSum := by
  apply zero_mem_nonemptySubsetSum_of_card_sq_gt
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hsqrt_nonneg : 0 ≤ 101 * Real.sqrt (Nat.card G) := by positivity
  have hsq : (101 * Real.sqrt (Nat.card G)) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ hsqrt_nonneg hA 2
  have hsq_eval : (101 * Real.sqrt (Nat.card G)) ^ 2 = 10201 * (Nat.card G : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Nat.card G))]; ring
  have hreal_lt : (10000 * Nat.card G : ℝ) < (A.card : ℝ) ^ 2 := by
    have hG_real : (1 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG_pos
    nlinarith
  exact_mod_cast hreal_lt

end ErdosHeilbronn

end Finset

namespace ZMod

/-- **Cyclic Erdős–Heilbronn zero-sum theorem**: for `n ≥ 1`, any subset `A ⊆ ZMod n` satisfying
`101 * Real.sqrt n ≤ #A` admits a nonempty subset summing to `0`. -/
theorem zero_mem_nonemptySubsetSum_of_le {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hA : 101 * Real.sqrt n ≤ (A.card : ℝ)) : (0 : ZMod n) ∈ A.nonemptySubsetSum := by
  apply Finset.zero_mem_nonemptySubsetSum_of_sqrt_le
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using hA

end ZMod

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

namespace Finset

/-- Non-vacuity witness for `Finset.card_sq_le_mul_card_nonemptySubsetSum`: in `ℤ`,
`A = {1, 2, 3}` satisfies `0 ∉ A.nonemptySubsetSum`, `#A = 3`, `#A.nonemptySubsetSum = 6`, and
`9 ≤ 10000 * 6`. -/
theorem erdosEggleston_pos_witness_int :
    (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ).nonemptySubsetSum ∧
      ({1, 2, 3} : Finset ℤ).card = 3 ∧
      ({1, 2, 3} : Finset ℤ).nonemptySubsetSum.card = 6 ∧
      ({1, 2, 3} : Finset ℤ).card ^ 2 ≤ 10000 * ({1, 2, 3} : Finset ℤ).nonemptySubsetSum.card := by
  decide

/-- Quadratic sharpness family in `ℤ`: for every `t : ℕ`, the set `A = {1, ..., t}` satisfies
`0 ∉ A.nonemptySubsetSum` and `#A.nonemptySubsetSum ≤ t * (t + 1) / 2`. -/
theorem erdosEggleston_quadratic_witness_int (t : ℕ) :
    (0 : ℤ) ∉ ((Finset.Icc 1 t).image Int.ofNat).nonemptySubsetSum ∧
      #(((Finset.Icc 1 t).image Int.ofNat).nonemptySubsetSum) ≤ t * (t + 1) / 2 := by
  let A : Finset ℤ := (Finset.Icc 1 t).image Int.ofNat
  have hpos : ∀ x ∈ A, (0 : ℤ) < x := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact Int.natCast_pos.mpr (mem_Icc.mp hk).1
  have h0 : (0 : ℤ) ∉ A.nonemptySubsetSum := fun hmem ↦ by
    obtain ⟨B, hBA, hBne, hsum⟩ := mem_nonemptySubsetSum.mp hmem
    have hsum_pos : (0 : ℤ) < ∑ b ∈ B, b := sum_pos (fun b hb ↦ hpos b (hBA hb)) hBne
    linarith
  have hsum_Icc : ∑ k ∈ Finset.Icc 1 t, k = t * (t + 1) / 2 := by
    have h1 : ∑ k ∈ Finset.range (t + 1), k = ∑ k ∈ Finset.Icc 1 t, k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.add_one_pos t),
        Nat.zero_add, zero_add, Finset.Ico_add_one_right_eq_Icc]
    have h2 := Finset.sum_range_id (t + 1)
    simp only [Nat.add_sub_cancel, Nat.mul_comm (t + 1) t] at h2
    omega
  have hsub : A.nonemptySubsetSum ⊆ (Finset.Icc 1 (t * (t + 1) / 2)).image Int.ofNat := by
    intro y hy
    obtain ⟨B, hBA, hBne, rfl⟩ := mem_nonemptySubsetSum.mp hy
    have hnonneg : ∀ x ∈ A, (0 : ℤ) ≤ x := fun x hx ↦ (hpos x hx).le
    have hsum_pos : (1 : ℤ) ≤ ∑ b ∈ B, b := by
      obtain ⟨b₀, hb₀⟩ := hBne
      have h1 := single_le_sum (fun b hb ↦ hnonneg b (hBA hb)) hb₀
      have hb₀_pos := hpos b₀ (hBA hb₀)
      omega
    have hsum_le : ∑ b ∈ B, b ≤ ∑ x ∈ A, x :=
      sum_le_sum_of_subset_of_nonneg hBA fun x hx _ ↦ hnonneg x hx
    have hA_sum : ∑ x ∈ A, x = ((t * (t + 1) / 2 : ℕ) : ℤ) := by
      rw [sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
      have hcast : ∑ k ∈ Finset.Icc 1 t, Int.ofNat k = ((∑ k ∈ Finset.Icc 1 t, k : ℕ) : ℤ) := by
        change ∑ k ∈ Finset.Icc 1 t, (k : ℤ) = _; push_cast; rfl
      rw [hcast, hsum_Icc]
    have hle_nat : ∑ b ∈ B, b ≤ ((t * (t + 1) / 2 : ℕ) : ℤ) := hsum_le.trans_eq hA_sum
    lift (∑ b ∈ B, b) to ℕ using (by omega) with m hm
    exact mem_image.mpr
      ⟨m, mem_Icc.mpr ⟨by exact_mod_cast hsum_pos, by exact_mod_cast hle_nat⟩, rfl⟩
  have hcard_le : #A.nonemptySubsetSum ≤ #((Finset.Icc 1 (t * (t + 1) / 2)).image Int.ofNat) :=
    card_le_card hsub
  have hcard_rhs : #((Finset.Icc 1 (t * (t + 1) / 2)).image Int.ofNat) = t * (t + 1) / 2 := by
    rw [card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Nat.card_Icc]; omega
  exact ⟨h0, hcard_le.trans_eq hcard_rhs⟩

end Finset

namespace ZMod

/-- Necessity of `0 ∉ A.nonemptySubsetSum`: in `ZMod 20001`, `A = Finset.univ` satisfies
`0 ∈ A.nonemptySubsetSum` and `10000 * A.nonemptySubsetSum.card < A.card ^ 2`. -/
theorem not_erdosEggleston_of_zero_mem :
    (0 : ZMod 20001) ∈ (Finset.univ : Finset (ZMod 20001)).nonemptySubsetSum ∧
      10000 * (Finset.univ : Finset (ZMod 20001)).nonemptySubsetSum.card <
        (Finset.univ : Finset (ZMod 20001)).card ^ 2 := by
  refine ⟨Finset.subset_nonemptySubsetSum Finset.univ (Finset.mem_univ 0), ?_⟩
  have hle : (Finset.univ : Finset (ZMod 20001)).nonemptySubsetSum.card ≤ 20001 := by
    simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_le_univ ((Finset.univ : Finset (ZMod 20001)).nonemptySubsetSum)
  rw [Finset.card_univ, ZMod.card] at *
  omega

end ZMod
