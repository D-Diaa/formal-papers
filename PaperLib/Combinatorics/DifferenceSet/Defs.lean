module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Difference Multiplicities, Multiplicative Difference Sets, PDSs, RDSs, and EDFs

This module establishes the foundational definitions, `@[to_additive]` multiplicative–additive
bridges, isomorphism transport lemmas, counting identities, and `[Nontrivial]` witnesses for:

1. **Difference multiplicities and inverse closure** (`Finset.mulDiffCount`,
   `Finset.addDiffCount`, `Finset.IsInvClosed`, `Finset.IsNegClosed`).
2. **Multiplicative and additive difference sets** (`Finset.IsMulDifferenceSet`, bridged via
   `@[to_additive existing Finset.IsDifferenceSet]`).
3. **Partial difference sets, regularity, and Type II discriminants**
   (`Finset.IsMulPartialDifferenceSet`, `Finset.IsPartialDifferenceSet`, `Finset.IsRegularMulPDS`,
   `Finset.IsRegularPDS`, `Finset.pdsDiscriminant`, `Finset.IsTypeIIMulPDS`,
   `Finset.IsTypeIIPDS`).
4. **Relative difference sets** (`Finset.IsMulRelativeDifferenceSet`,
   `Finset.IsRelativeDifferenceSet`).
5. **External difference families and external partial difference families**
   (`Finset.IsMulExternalDifferenceFamily`, `Finset.IsExternalDifferenceFamily`,
   `Finset.IsMulExternalPartialDifferenceFamily`, `Finset.IsExternalPartialDifferenceFamily`).

## Main declarations

- `Finset.mulDiffCount`, `Finset.addDiffCount`, `Finset.mulDiffCount_one_eq_card_inter`,
  `Finset.mulDiffCount_self_one`, `Finset.sum_mulDiffCount`, `Finset.mulDiffCount_inv`,
  `Finset.mulDiffCount_map_mulEquiv`, `Finset.mulDiffCount_map_ofAdd`.
- `Finset.IsInvClosed`, `Finset.IsNegClosed`, `Finset.IsInvClosed.inv_mem_of_mem`,
  `Finset.isInvClosed_iff_inv_eq`.
- `Finset.IsMulDifferenceSet`, `Finset.IsMulDifferenceSet.mul_sub_one_eq`,
  `MulEquiv.isMulDifferenceSet_map_iff`, `Finset.isMulDifferenceSet_map_ofAdd_iff`,
  `Finset.isDifferenceSet_map_ofMul_iff`.
- `Finset.IsMulPartialDifferenceSet`, `Finset.IsPartialDifferenceSet`, `Finset.IsRegularMulPDS`,
  `Finset.IsRegularPDS`, `Finset.pdsDiscriminant`, `Finset.IsTypeIIMulPDS`, `Finset.IsTypeIIPDS`,
  `Finset.IsMulPartialDifferenceSet.isInvClosed_of_ne_of_notMem`,
  `Finset.IsRegularMulPDS.counting_eq`.
- `Finset.IsMulRelativeDifferenceSet`, `Finset.IsRelativeDifferenceSet`,
  `Finset.IsMulRelativeDifferenceSet.eq_of_mul_inv_mem`,
  `Finset.IsMulRelativeDifferenceSet.card_le`,
  `Finset.IsMulRelativeDifferenceSet.mul_sub_one_eq`.
- `Finset.IsMulExternalDifferenceFamily`, `Finset.IsExternalDifferenceFamily`,
  `Finset.IsMulExternalPartialDifferenceFamily`, `Finset.IsExternalPartialDifferenceFamily`,
  `Finset.IsMulExternalDifferenceFamily.counting_eq`,
  `Finset.IsMulExternalPartialDifferenceFamily.counting_eq`.
-/

@[expose] public section

namespace Finset

section DiffCount

variable {G : Type*} [Group G] [DecidableEq G]

/-- Number of pairs `(a, b) ∈ A ×ˢ B` with `a * b⁻¹ = g`. -/
@[to_additive
/-- Number of pairs `(a, b) ∈ A ×ˢ B` with `a + -b = g` (equivalently `a - b = g`). -/]
def mulDiffCount (A B : Finset G) (g : G) : ℕ :=
  #((A ×ˢ B).filter fun p ↦ p.1 * p.2⁻¹ = g)

@[to_additive]
lemma mulDiffCount_def (A B : Finset G) (g : G) :
    mulDiffCount A B g = #((A ×ˢ B).filter fun p ↦ p.1 * p.2⁻¹ = g) := rfl

@[to_additive]
lemma mulDiffCount_eq_card_filter_div (A B : Finset G) (g : G) :
    mulDiffCount A B g = #((A ×ˢ B).filter fun p ↦ p.1 / p.2 = g) := by
  simp only [mulDiffCount, div_eq_mul_inv]

@[to_additive (attr := simp)]
lemma mulDiffCount_empty_left (B : Finset G) (g : G) : mulDiffCount ∅ B g = 0 := by
  simp [mulDiffCount]

@[to_additive (attr := simp)]
lemma mulDiffCount_empty_right (A : Finset G) (g : G) : mulDiffCount A ∅ g = 0 := by
  simp [mulDiffCount]

@[to_additive]
lemma mulDiffCount_singleton (a b g : G) :
    mulDiffCount {a} {b} g = if a * b⁻¹ = g then 1 else 0 := by
  rw [mulDiffCount, singleton_product, map_singleton]
  split_ifs with h
  · rw [filter_eq_self.mpr (by simp [h]), card_singleton]
  · rw [filter_eq_empty_iff.mpr (by simp [h]), card_empty]

@[to_additive]
lemma mulDiffCount_pos_iff {A B : Finset G} {g : G} :
    0 < mulDiffCount A B g ↔ ∃ a ∈ A, ∃ b ∈ B, a * b⁻¹ = g := by
  rw [mulDiffCount, Finset.card_pos]
  constructor
  · rintro ⟨⟨a, b⟩, hp⟩
    rw [mem_filter, mem_product] at hp
    exact ⟨a, hp.1.1, b, hp.1.2, hp.2⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩⟩

@[to_additive]
lemma mulDiffCount_pos_of_mem {A B : Finset G} {a b g : G} (ha : a ∈ A) (hb : b ∈ B)
    (hab : a * b⁻¹ = g) : 0 < mulDiffCount A B g :=
  mulDiffCount_pos_iff.mpr ⟨a, ha, b, hb, hab⟩

/-- The multiplicity of `1` as a difference `a * b⁻¹` with `(a, b) ∈ A ×ˢ B` is `#(A ∩ B)`. -/
@[to_additive
/-- The multiplicity of `0` as a difference `a - b` with `(a, b) ∈ A ×ˢ B` is `#(A ∩ B)`. -/]
lemma mulDiffCount_one_eq_card_inter (A B : Finset G) :
    mulDiffCount A B 1 = #(A ∩ B) := by
  rw [mulDiffCount]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    exact mem_inter.mpr ⟨hp.1.1, mul_inv_eq_one.mp hp.2 ▸ hp.1.2⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
    rw [mem_filter] at hp₁ hp₂
    exact Prod.ext rfl ((mul_inv_eq_one.mp hp₁.2).symm.trans (mul_inv_eq_one.mp hp₂.2))
  · intro a ha
    rw [mem_inter] at ha
    exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ha, mul_inv_cancel a⟩, rfl⟩

/-- The identity `1` occurs `#A` times as `a * b⁻¹` in `A ×ˢ A`. -/
@[to_additive
/-- Zero occurs `#A` times as `a - b` in `A ×ˢ A`. -/]
lemma mulDiffCount_self_one (A : Finset G) : mulDiffCount A A 1 = #A := by
  rw [mulDiffCount_one_eq_card_inter, inter_self]

@[to_additive]
lemma mulDiffCount_one_eq_zero_of_disjoint {A B : Finset G} (hAB : Disjoint A B) :
    mulDiffCount A B 1 = 0 := by
  rw [mulDiffCount_one_eq_card_inter, Finset.disjoint_iff_inter_eq_empty.mp hAB, card_empty]

/-- Summing `Finset.mulDiffCount A B g` over all `g : G` yields `#A * #B`. -/
@[to_additive
/-- Summing `Finset.addDiffCount A B g` over all `g : G` yields `#A * #B`. -/]
theorem sum_mulDiffCount [Fintype G] (A B : Finset G) :
    ∑ g : G, mulDiffCount A B g = #A * #B := by
  have hpart := card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 * p.2⁻¹)
    (s := A ×ˢ B) (t := (univ : Finset G)) (fun _ _ ↦ mem_univ _)
  rw [card_product] at hpart
  simpa [mulDiffCount] using hpart.symm

/-- Summing `Finset.mulDiffCount A A g` over all `g ≠ 1` yields `#A * (#A - 1)`. -/
@[to_additive
/-- Summing `Finset.addDiffCount A A g` over all `g ≠ 0` yields `#A * (#A - 1)`. -/]
theorem sum_mulDiffCount_erase_one [Fintype G] (A : Finset G) :
    ∑ g ∈ (univ : Finset G).erase 1, mulDiffCount A A g = #A * (#A - 1) := by
  have hsum := sum_mulDiffCount A A
  rw [← add_sum_erase (univ : Finset G) (fun g ↦ mulDiffCount A A g) (mem_univ (1 : G)),
    mulDiffCount_self_one] at hsum
  have hle : #A ≤ #A * #A := Nat.le_mul_self #A
  have hmul : #A * #A - #A = #A * (#A - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

@[to_additive]
lemma mulDiffCount_inv_comm (A B : Finset G) (g : G) :
    mulDiffCount A B g⁻¹ = mulDiffCount B A g := by
  simp only [mulDiffCount]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    simpa [mul_inv_rev] using congrArg (·⁻¹) hp.2
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with h1 h2; exact Prod.ext h2 h1
  · rintro ⟨b, a⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, ?_⟩, rfl⟩
    simpa [mul_inv_rev] using congrArg (·⁻¹) hp.2

/-- Self-difference multiplicity is invariant under inversion:
`mulDiffCount A A g⁻¹ = mulDiffCount A A g`. -/
@[to_additive
/-- Self-difference multiplicity is invariant under negation:
`addDiffCount A A (-g) = addDiffCount A A g`. -/]
theorem mulDiffCount_inv (A : Finset G) (g : G) :
    mulDiffCount A A g⁻¹ = mulDiffCount A A g :=
  mulDiffCount_inv_comm A A g

/-- Simultaneous right translation preserves `Finset.mulDiffCount`. -/
@[to_additive
/-- Simultaneous right translation preserves `Finset.addDiffCount`. -/]
theorem mulDiffCount_image_mul_right (A B : Finset G) (g x : G) :
    mulDiffCount (A.image (· * x)) (B.image (· * x)) g = mulDiffCount A B g := by
  simp only [mulDiffCount]
  refine Finset.card_bij (fun p _ ↦ (p.1 * x⁻¹, p.2 * x⁻¹)) ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    rcases mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
    rcases mem_image.mp hp.1.2 with ⟨b, hb, rfl⟩
    simp only [mul_inv_cancel_right]
    exact ⟨⟨ha, hb⟩, by simpa [mul_assoc] using hp.2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with ha hb
    exact Prod.ext ((mul_left_inj x⁻¹).mp ha) ((mul_left_inj x⁻¹).mp hb)
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    exact ⟨(a * x, b * x), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩,
      by dsimp; simpa [mul_assoc] using hp.2⟩, by simp⟩

/-- Transport along a group isomorphism preserves `Finset.mulDiffCount`. -/
@[to_additive
/-- Transport along an additive group isomorphism preserves `Finset.addDiffCount`. -/]
theorem mulDiffCount_map_mulEquiv {H : Type*} [Group H] [DecidableEq H]
    (e : G ≃* H) (A B : Finset G) (g : G) :
    mulDiffCount (A.map e.toEmbedding) (B.map e.toEmbedding) (e g) = mulDiffCount A B g := by
  simp only [mulDiffCount]
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    rcases mem_map.mp hp.1.1 with ⟨a, ha, rfl⟩
    rcases mem_map.mp hp.1.2 with ⟨b, hb, rfl⟩
    dsimp at hp ⊢; rw [e.symm_apply_apply, e.symm_apply_apply]
    exact ⟨⟨ha, hb⟩, e.injective (by simpa [map_mul, map_inv] using hp.2)⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with ha hb; exact Prod.ext (e.symm.injective ha) (e.symm.injective hb)
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    exact ⟨(e a, e b), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩,
      by dsimp; rw [← map_inv, ← map_mul, hp.2]⟩, by simp⟩

/-- Passing from `H` to `Multiplicative H` via `Multiplicative.ofAdd` preserves
difference counts. -/
theorem mulDiffCount_map_ofAdd {H : Type*} [AddGroup H] [DecidableEq H]
    (A B : Finset H) (g : H) :
    mulDiffCount (A.map Multiplicative.ofAdd.toEmbedding)
      (B.map Multiplicative.ofAdd.toEmbedding) (Multiplicative.ofAdd g) = addDiffCount A B g := by
  simp only [mulDiffCount, addDiffCount]
  refine Finset.card_bij (fun p _ ↦ (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)) ?_ ?_ ?_
  · rintro ⟨_, _⟩ hp; rw [mem_filter, mem_product] at hp ⊢
    rcases mem_map.mp hp.1.1 with ⟨a, ha, rfl⟩; rcases mem_map.mp hp.1.2 with ⟨b, hb, rfl⟩
    exact ⟨⟨ha, hb⟩, hp.2⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; injection h with ha hb; exact Prod.ext ha hb
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
    exact ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩, hp.2⟩, rfl⟩

/-- Passing from `G` to `Additive G` via `Additive.ofMul` preserves difference counts. -/
theorem addDiffCount_map_ofMul (A B : Finset G) (g : G) :
    addDiffCount (A.map Additive.ofMul.toEmbedding)
      (B.map Additive.ofMul.toEmbedding) (Additive.ofMul g) = mulDiffCount A B g := by
  simp only [addDiffCount, mulDiffCount]
  refine Finset.card_bij (fun p _ ↦ (Additive.toMul p.1, Additive.toMul p.2)) ?_ ?_ ?_
  · rintro ⟨_, _⟩ hp; rw [mem_filter, mem_product] at hp ⊢
    rcases mem_map.mp hp.1.1 with ⟨a, ha, rfl⟩; rcases mem_map.mp hp.1.2 with ⟨b, hb, rfl⟩
    exact ⟨⟨ha, hb⟩, hp.2⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; injection h with ha hb; exact Prod.ext ha hb
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
    exact ⟨(Additive.ofMul a, Additive.ofMul b), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩, hp.2⟩, rfl⟩

end DiffCount

section InvClosed

open scoped Pointwise

/-- A finite subset `D : Finset G` is *inverse-closed* if `d ∈ D → d⁻¹ ∈ D`. -/
@[to_additive
/-- A finite subset `D : Finset G` is *negation-closed* if `d ∈ D → -d ∈ D`. -/]
def IsInvClosed {G : Type*} [Inv G] (D : Finset G) : Prop :=
  ∀ ⦃d : G⦄, d ∈ D → d⁻¹ ∈ D

@[to_additive]
lemma isInvClosed_def {G : Type*} [Inv G] (D : Finset G) :
    D.IsInvClosed = (∀ ⦃d : G⦄, d ∈ D → d⁻¹ ∈ D) := rfl

@[to_additive (attr := simp, grind =)]
lemma isInvClosed_iff {G : Type*} [Inv G] {D : Finset G} :
    D.IsInvClosed ↔ ∀ ⦃d : G⦄, d ∈ D → d⁻¹ ∈ D := Iff.rfl

@[to_additive]
lemma IsInvClosed.inv_mem_of_mem {G : Type*} [Inv G] {D : Finset G} (hD : D.IsInvClosed)
    {d : G} (hd : d ∈ D) : d⁻¹ ∈ D :=
  hD hd

/-- A finite subset `D` of an involutive-inverse type is inverse-closed iff `D⁻¹ = D`. -/
@[to_additive
/-- A finite subset `D` of an involutive-negation type is negation-closed iff `-D = D`. -/]
theorem isInvClosed_iff_inv_eq {G : Type*} [InvolutiveInv G] [DecidableEq G] (D : Finset G) :
    D.IsInvClosed ↔ D⁻¹ = D := by
  constructor
  · intro hD
    ext x
    rw [mem_inv']
    exact ⟨fun hx ↦ inv_inv x ▸ hD hx, fun hx ↦ hD hx⟩
  · intro hD d hd
    rw [← hD, mem_inv', inv_inv]
    exact hd

/-- Transport along a group isomorphism preserves and reflects `Finset.IsInvClosed`. -/
@[to_additive
/-- Transport along an additive group isomorphism preserves and reflects `Finset.IsNegClosed`. -/]
theorem _root_.MulEquiv.isInvClosed_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {D : Finset G} :
    (D.map e.toEmbedding).IsInvClosed ↔ D.IsInvClosed := by
  constructor
  · intro h d hd
    have hmem : e d⁻¹ ∈ D.map e.toEmbedding := by
      rw [map_inv]
      exact h (mem_map_of_mem _ hd)
    rcases mem_map.mp hmem with ⟨x, hx, hxe⟩
    have hxd : x = d⁻¹ := e.injective (by simpa using hxe)
    exact hxd ▸ hx
  · intro h y hy
    rcases mem_map.mp hy with ⟨d, hd, rfl⟩
    change (e d)⁻¹ ∈ D.map e.toEmbedding
    rw [← map_inv]
    exact mem_map_of_mem _ (h hd)

theorem isInvClosed_map_ofAdd_iff {G : Type*} [AddGroup G] {D : Finset G} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsInvClosed ↔ D.IsNegClosed := by
  simp [isInvClosed_iff, isNegClosed_iff]

theorem isNegClosed_map_ofMul_iff {G : Type*} [Group G] {D : Finset G} :
    (D.map Additive.ofMul.toEmbedding).IsNegClosed ↔ D.IsInvClosed := by
  simp [isInvClosed_iff, isNegClosed_iff]

end InvClosed

section MulDifferenceSet

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A finite subset `D` of a finite multiplicative group `G` is a `(v, k, l)`-difference set if
`Fintype.card G = v`, `#D = k`, and every non-identity `d ∈ G` has `l` representations
`x * y⁻¹ = d` with `(x, y) ∈ D ×ˢ D`. -/
@[to_additive existing Finset.IsDifferenceSet]
def IsMulDifferenceSet (v k l : ℕ) (D : Finset G) : Prop :=
  Fintype.card G = v ∧ #D = k ∧ ∀ d : G, d ≠ 1 → mulDiffCount D D d = l

lemma isMulDifferenceSet_def (v k l : ℕ) (D : Finset G) :
    D.IsMulDifferenceSet v k l = (Fintype.card G = v ∧ #D = k ∧
      ∀ d : G, d ≠ 1 → mulDiffCount D D d = l) := rfl

@[simp, grind =]
lemma isMulDifferenceSet_iff {v k l : ℕ} {D : Finset G} :
    D.IsMulDifferenceSet v k l ↔ Fintype.card G = v ∧ #D = k ∧
      ∀ d : G, d ≠ 1 → mulDiffCount D D d = l := Iff.rfl

lemma isDifferenceSet_iff_addDiffCount {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {v k l : ℕ} {D : Finset H} :
    D.IsDifferenceSet v k l ↔ Fintype.card H = v ∧ #D = k ∧
      ∀ d : H, d ≠ 0 → addDiffCount D D d = l := by
  simp only [isDifferenceSet_iff, addDiffCount_eq_card_filter_sub]

lemma IsMulDifferenceSet.card_group {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) : Fintype.card G = v := hD.1

lemma IsMulDifferenceSet.card {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) : #D = k := hD.2.1

lemma IsMulDifferenceSet.mulDiffCount_eq {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) {d : G} (hd : d ≠ 1) :
    mulDiffCount D D d = l := hD.2.2 d hd

/-- Every multiplicative `(v, k, l)`-difference set `D ⊆ G` satisfies
`k * (k - 1) = l * (v - 1)`. -/
theorem IsMulDifferenceSet.mul_sub_one_eq {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) : k * (k - 1) = l * (v - 1) := by
  have hsum : ∑ d ∈ (univ : Finset G).erase 1, mulDiffCount D D d = (v - 1) * l := by
    rw [sum_congr rfl fun _ hd ↦ hD.mulDiffCount_eq (mem_erase.mp hd).1, sum_const,
      card_erase_of_mem (mem_univ (1 : G)), card_univ, hD.card_group, smul_eq_mul]
  rw [← hD.card, ← sum_mulDiffCount_erase_one D, hsum, Nat.mul_comm]

/-- Right translation by `g ∈ G` preserves multiplicative `(v, k, l)`-difference sets. -/
theorem IsMulDifferenceSet.image_mul_right {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) (g : G) :
    (D.image (· * g)).IsMulDifferenceSet v k l := by
  refine ⟨hD.card_group, ?_, fun d hd ↦ ?_⟩
  · rw [card_image_of_injective D (mul_left_injective g), hD.card]
  · rw [mulDiffCount_image_mul_right, hD.mulDiffCount_eq hd]

/-- Transporting across `e : G ≃* H` preserves and reflects `Finset.IsMulDifferenceSet`. -/
@[to_additive existing AddEquiv.isDifferenceSet_map_iff]
theorem _root_.MulEquiv.isMulDifferenceSet_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {v k l : ℕ} {D : Finset G} :
    (D.map e.toEmbedding).IsMulDifferenceSet v k l ↔ D.IsMulDifferenceSet v k l := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [isMulDifferenceSet_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    rw [← mulDiffCount_map_mulEquiv e D D d]
    exact hdiff (e d) (by simpa using hd)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun d' hd' ↦ ?_⟩
    have hed : e.symm d' ≠ 1 := by simpa using hd'
    have heq : d' = e (e.symm d') := (e.apply_symm_apply d').symm
    rw [heq, mulDiffCount_map_mulEquiv]
    exact hdiff (e.symm d') hed

/-- Passing from `G` to `Multiplicative G` preserves and reflects difference sets. -/
theorem isMulDifferenceSet_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {v k l : ℕ} {D : Finset H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsMulDifferenceSet v k l ↔
      D.IsDifferenceSet v k l := by
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    (Fintype.card_congr Multiplicative.ofAdd).symm
  simp only [isMulDifferenceSet_iff, isDifferenceSet_iff_addDiffCount, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    rw [← mulDiffCount_map_ofAdd D D d]
    exact hdiff (Multiplicative.ofAdd d) (by simpa using hd)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    have hd0 : Multiplicative.toAdd d ≠ 0 := by simpa using hd
    have h1 := hdiff (Multiplicative.toAdd d) hd0
    rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd d)] at h1

/-- Passing from `G` to `Additive G` preserves and reflects difference sets. -/
theorem isDifferenceSet_map_ofMul_iff {v k l : ℕ} {D : Finset G} :
    (D.map Additive.ofMul.toEmbedding).IsDifferenceSet v k l ↔
      D.IsMulDifferenceSet v k l := by
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    (Fintype.card_congr Additive.ofMul).symm
  simp only [isDifferenceSet_iff_addDiffCount, isMulDifferenceSet_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    rw [← addDiffCount_map_ofMul D D d]
    exact hdiff (Additive.ofMul d) (by simpa using hd)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    have hd1 : Additive.toMul d ≠ 1 := by simpa using hd
    have h1 := hdiff (Additive.toMul d) hd1
    rwa [← addDiffCount_map_ofMul D D (Additive.toMul d)] at h1

/-- Any singleton `{a} ⊆ G` is a multiplicative `(Fintype.card G, 1, 0)`-difference set. -/
theorem isMulDifferenceSet_singleton (a : G) :
    ({a} : Finset G).IsMulDifferenceSet (Fintype.card G) 1 0 :=
  isDifferenceSet_map_ofMul_iff.mp (by simpa using isDifferenceSet_singleton (Additive.ofMul a))

/-- The full group `univ : Finset G` is a multiplicative
`(Fintype.card G, Fintype.card G, Fintype.card G)`-difference set. -/
theorem isMulDifferenceSet_univ :
    (univ : Finset G).IsMulDifferenceSet (Fintype.card G) (Fintype.card G) (Fintype.card G) := by
  have h1 : (univ : Finset G).map Additive.ofMul.toEmbedding = univ := by
    ext x; simp
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    (Fintype.card_congr Additive.ofMul).symm
  have h := isDifferenceSet_univ (G := Additive G)
  rw [hcard, ← h1] at h
  exact isDifferenceSet_map_ofMul_iff.mp h

/-- For any `a ∈ G`, the punctured group `univ.erase a` is a multiplicative
`(Fintype.card G, Fintype.card G - 1, Fintype.card G - 2)`-difference set. -/
theorem isMulDifferenceSet_univ_erase (a : G) :
    ((univ : Finset G).erase a).IsMulDifferenceSet
      (Fintype.card G) (Fintype.card G - 1) (Fintype.card G - 2) := by
  have h1 : ((univ : Finset G).erase a).map Additive.ofMul.toEmbedding =
      (univ : Finset (Additive G)).erase (Additive.ofMul a) := by
    ext x
    simp only [mem_map, mem_erase, mem_univ, and_true, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun h ↦ hy (Additive.ofMul.injective h)
    · intro hx
      exact ⟨Additive.toMul x, fun h ↦ hx (by simpa using congrArg Additive.ofMul h), by simp⟩
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    (Fintype.card_congr Additive.ofMul).symm
  have h := isDifferenceSet_univ_erase (G := Additive G) (Additive.ofMul a)
  rw [hcard, ← h1] at h
  exact isDifferenceSet_map_ofMul_iff.mp h

end MulDifferenceSet

section PartialDifferenceSet

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A subset `D` of a finite group `G` is a `(v, k, l, m)`-*partial difference set* if
`Fintype.card G = v`, `#D = k`, every non-identity `g ∈ D` has `mulDiffCount D D g = l`, and
every non-identity `g ∉ D` has `mulDiffCount D D g = m`. -/
@[to_additive IsPartialDifferenceSet
/-- A subset `D` of a finite additive group `G` is a `(v, k, l, m)`-*partial difference set* if
`Fintype.card G = v`, `#D = k`, every nonzero `g ∈ D` has `addDiffCount D D g = l`, and every
nonzero `g ∉ D` has `addDiffCount D D g = m`. -/]
def IsMulPartialDifferenceSet (v k l m : ℕ) (D : Finset G) : Prop :=
  Fintype.card G = v ∧ #D = k ∧
    ∀ g : G, g ≠ 1 → (g ∈ D → mulDiffCount D D g = l) ∧ (g ∉ D → mulDiffCount D D g = m)

@[to_additive isPartialDifferenceSet_def]
lemma isMulPartialDifferenceSet_def (v k l m : ℕ) (D : Finset G) :
    D.IsMulPartialDifferenceSet v k l m = (Fintype.card G = v ∧ #D = k ∧
      ∀ g : G, g ≠ 1 → (g ∈ D → mulDiffCount D D g = l) ∧ (g ∉ D → mulDiffCount D D g = m)) := rfl

@[to_additive (attr := simp, grind =) isPartialDifferenceSet_iff]
lemma isMulPartialDifferenceSet_iff {v k l m : ℕ} {D : Finset G} :
    D.IsMulPartialDifferenceSet v k l m ↔ Fintype.card G = v ∧ #D = k ∧
      ∀ g : G, g ≠ 1 → (g ∈ D → mulDiffCount D D g = l) ∧ (g ∉ D → mulDiffCount D D g = m) :=
  Iff.rfl

@[to_additive]
lemma IsMulPartialDifferenceSet.card_group {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) : Fintype.card G = v := hD.1

@[to_additive]
lemma IsMulPartialDifferenceSet.card {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) : #D = k := hD.2.1

@[to_additive]
lemma IsMulPartialDifferenceSet.mulDiffCount_eq_of_mem {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) {g : G} (hg1 : g ≠ 1) (hgD : g ∈ D) :
    mulDiffCount D D g = l :=
  (hD.2.2 g hg1).1 hgD

@[to_additive]
lemma IsMulPartialDifferenceSet.mulDiffCount_eq_of_notMem {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) {g : G} (hg1 : g ≠ 1) (hgD : g ∉ D) :
    mulDiffCount D D g = m :=
  (hD.2.2 g hg1).2 hgD

/-- A `(v, k, l, l)`-partial difference set is the same as a `(v, k, l)`-difference set. -/
theorem isMulPartialDifferenceSet_same_iff_isMulDifferenceSet {v k l : ℕ} {D : Finset G} :
    D.IsMulPartialDifferenceSet v k l l ↔ D.IsMulDifferenceSet v k l := by
  simp only [isMulPartialDifferenceSet_iff, isMulDifferenceSet_iff]
  constructor
  · rintro ⟨hv, hk, h⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    by_cases hmem : d ∈ D
    · exact (h d hd).1 hmem
    · exact (h d hd).2 hmem
  · rintro ⟨hv, hk, h⟩
    exact ⟨hv, hk, fun d hd ↦ ⟨fun _ ↦ h d hd, fun _ ↦ h d hd⟩⟩

/-- An additive `(v, k, l, l)`-partial difference set is the same as a
`(v, k, l)`-difference set. -/
theorem isPartialDifferenceSet_same_iff_isDifferenceSet {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {v k l : ℕ} {D : Finset H} :
    D.IsPartialDifferenceSet v k l l ↔ D.IsDifferenceSet v k l := by
  simp only [isPartialDifferenceSet_iff, isDifferenceSet_iff_addDiffCount]
  constructor
  · rintro ⟨hv, hk, h⟩
    refine ⟨hv, hk, fun d hd ↦ ?_⟩
    by_cases hmem : d ∈ D
    · exact (h d hd).1 hmem
    · exact (h d hd).2 hmem
  · rintro ⟨hv, hk, h⟩
    exact ⟨hv, hk, fun d hd ↦ ⟨fun _ ↦ h d hd, fun _ ↦ h d hd⟩⟩

/-- When `l ≠ m` and `1 ∉ D`, every `(v, k, l, m)`-partial difference set is inverse-closed. -/
@[to_additive
/-- When `l ≠ m` and `0 ∉ D`, every additive `(v, k, l, m)`-partial difference set is
negation-closed. -/]
theorem IsMulPartialDifferenceSet.isInvClosed_of_ne_of_notMem {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) (hne : l ≠ m) (h1 : (1 : G) ∉ D) :
    D.IsInvClosed := by
  intro d hd
  have hd1 : d ≠ 1 := fun h ↦ h1 (h ▸ hd)
  by_contra hnot
  have heq : l = m := calc
    l = mulDiffCount D D d := (hD.mulDiffCount_eq_of_mem hd1 hd).symm
    _ = mulDiffCount D D d⁻¹ := (mulDiffCount_inv D d).symm
    _ = m := hD.mulDiffCount_eq_of_notMem (inv_ne_one.mpr hd1) hnot
  exact hne heq

@[to_additive]
lemma IsMulPartialDifferenceSet.card_le_sub_one {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) (h1 : (1 : G) ∉ D) : k ≤ v - 1 := by
  have hsub : D ⊆ (univ : Finset G).erase 1 :=
    fun x hx ↦ mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), mem_univ x⟩
  have hle := card_le_card hsub
  rwa [card_erase_of_mem (mem_univ (1 : G)), card_univ, hD.card_group, hD.card] at hle

/-- Counting identity for a `(v, k, l, m)`-partial difference set with `1 ∉ D`:
`k * (k - 1) = k * l + (v - 1 - k) * m`. -/
@[to_additive
/-- Counting identity for an additive `(v, k, l, m)`-partial difference set with `0 ∉ D`:
`k * (k - 1) = k * l + (v - 1 - k) * m`. -/]
theorem IsMulPartialDifferenceSet.counting_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) (h1 : (1 : G) ∉ D) :
    k * (k - 1) = k * l + (v - 1 - k) * m := by
  have hsub : D ⊆ (univ : Finset G).erase 1 :=
    fun x hx ↦ mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), mem_univ x⟩
  have hsplit := sum_sdiff hsub (f := fun g ↦ mulDiffCount D D g)
  have hDsum : ∑ g ∈ D, mulDiffCount D D g = k * l := by
    rw [sum_congr rfl fun g hg ↦
      hD.mulDiffCount_eq_of_mem (mem_erase.mp (hsub hg)).1 hg, sum_const, hD.card, smul_eq_mul]
  have hCsum : ∑ g ∈ (univ : Finset G).erase 1 \ D, mulDiffCount D D g = (v - 1 - k) * m := by
    have hconst : ∑ g ∈ (univ : Finset G).erase 1 \ D, mulDiffCount D D g =
        #((univ : Finset G).erase 1 \ D) * m := by
      rw [sum_congr rfl fun g hg ↦ ?_, sum_const, smul_eq_mul]
      rw [mem_sdiff, mem_erase] at hg
      exact hD.mulDiffCount_eq_of_notMem hg.1.1 hg.2
    rw [hconst, card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ (1 : G)), card_univ,
      hD.card_group, hD.card]
  rw [sum_mulDiffCount_erase_one D, hD.card] at hsplit
  rw [← hsplit, hCsum, hDsum, add_comm]

/-- Transporting across `e : G ≃* H` preserves and reflects `Finset.IsMulPartialDifferenceSet`. -/
@[to_additive AddEquiv.isPartialDifferenceSet_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects `Finset.IsPartialDifferenceSet`. -/]
theorem _root_.MulEquiv.isMulPartialDifferenceSet_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {v k l m : ℕ} {D : Finset G} :
    (D.map e.toEmbedding).IsMulPartialDifferenceSet v k l m ↔
      D.IsMulPartialDifferenceSet v k l m := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [isMulPartialDifferenceSet_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩
    · rw [← mulDiffCount_map_mulEquiv e D D g]
      exact (hdiff (e g) (by simpa using hg)).1 (mem_map_of_mem _ hgD)
    · rw [← mulDiffCount_map_mulEquiv e D D g]
      exact (hdiff (e g) (by simpa using hg)).2 (by simpa using hgD)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g' hg' ↦ ⟨fun hgD' ↦ ?_, fun hgD' ↦ ?_⟩⟩
    · have heg : e.symm g' ≠ 1 := by simpa using hg'
      have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hmem : e.symm g' ∈ D := by
        rcases mem_map.mp hgD' with ⟨x, hx, hxe⟩
        have hxeq : x = e.symm g' := e.injective (by simpa using hxe)
        exact hxeq ▸ hx
      rw [heq, mulDiffCount_map_mulEquiv]
      exact (hdiff (e.symm g') heg).1 hmem
    · have heg : e.symm g' ≠ 1 := by simpa using hg'
      have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hnmem : e.symm g' ∉ D := fun hx ↦ hgD' (by simpa using mem_map_of_mem e.toEmbedding hx)
      rw [heq, mulDiffCount_map_mulEquiv]
      exact (hdiff (e.symm g') heg).2 hnmem

/-- Passing from `G` to `Multiplicative G` preserves and reflects partial difference sets. -/
theorem isMulPartialDifferenceSet_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {v k l m : ℕ} {D : Finset H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsMulPartialDifferenceSet v k l m ↔
      D.IsPartialDifferenceSet v k l m := by
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    (Fintype.card_congr Multiplicative.ofAdd).symm
  simp only [isMulPartialDifferenceSet_iff, isPartialDifferenceSet_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩
    · rw [← mulDiffCount_map_ofAdd D D g]
      exact (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).1 (mem_map_of_mem _ hgD)
    · rw [← mulDiffCount_map_ofAdd D D g]
      exact (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).2 (by simpa using hgD)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩
    · have hg0 : Multiplicative.toAdd g ≠ 0 := by simpa using hg
      have h1 := (hdiff (Multiplicative.toAdd g) hg0).1 (by simpa using hgD)
      rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd g)] at h1
    · have hg0 : Multiplicative.toAdd g ≠ 0 := by simpa using hg
      have h1 := (hdiff (Multiplicative.toAdd g) hg0).2 (by simpa using hgD)
      rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd g)] at h1

/-- Passing from `G` to `Additive G` preserves and reflects partial difference sets. -/
theorem isPartialDifferenceSet_map_ofMul_iff {v k l m : ℕ} {D : Finset G} :
    (D.map Additive.ofMul.toEmbedding).IsPartialDifferenceSet v k l m ↔
      D.IsMulPartialDifferenceSet v k l m := by
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr Additive.ofMul.symm
  simp only [isPartialDifferenceSet_iff, isMulPartialDifferenceSet_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩
    · rw [← addDiffCount_map_ofMul D D g]
      exact (hdiff (Additive.ofMul g) (by simpa using hg)).1 (mem_map_of_mem _ hgD)
    · rw [← addDiffCount_map_ofMul D D g]
      exact (hdiff (Additive.ofMul g) (by simpa using hg)).2 (by simpa using hgD)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩
    · have hg1 : Additive.toMul g ≠ 1 := by simpa using hg
      have h1 := (hdiff (Additive.toMul g) hg1).1 (by simpa using hgD)
      rwa [← addDiffCount_map_ofMul D D (Additive.toMul g)] at h1
    · have hg1 : Additive.toMul g ≠ 1 := by simpa using hg
      have h1 := (hdiff (Additive.toMul g) hg1).2 (by simpa using hgD)
      rwa [← addDiffCount_map_ofMul D D (Additive.toMul g)] at h1

/-- A `(v, k, l, m)`-partial difference set `D` in `G` is *regular* if `1 ∉ D` and `D` is
inverse-closed. -/
@[to_additive IsRegularPDS
/-- An additive `(v, k, l, m)`-partial difference set `D` in `G` is *regular* if `0 ∉ D` and
`D` is negation-closed. -/]
def IsRegularMulPDS (v k l m : ℕ) (D : Finset G) : Prop :=
  IsMulPartialDifferenceSet v k l m D ∧ (1 : G) ∉ D ∧ D.IsInvClosed

@[to_additive isRegularPDS_def]
lemma isRegularMulPDS_def (v k l m : ℕ) (D : Finset G) :
    D.IsRegularMulPDS v k l m =
      (D.IsMulPartialDifferenceSet v k l m ∧ (1 : G) ∉ D ∧ D.IsInvClosed) := rfl

@[to_additive (attr := simp, grind =) isRegularPDS_iff]
lemma isRegularMulPDS_iff {v k l m : ℕ} {D : Finset G} :
    D.IsRegularMulPDS v k l m ↔
      D.IsMulPartialDifferenceSet v k l m ∧ (1 : G) ∉ D ∧ D.IsInvClosed := Iff.rfl

@[to_additive]
lemma IsRegularMulPDS.isMulPartialDifferenceSet {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) : D.IsMulPartialDifferenceSet v k l m := hD.1

@[to_additive]
lemma IsRegularMulPDS.one_notMem {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) : (1 : G) ∉ D := hD.2.1

@[to_additive]
lemma IsRegularMulPDS.isInvClosed {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) : D.IsInvClosed := hD.2.2

/-- Any `(v, k, l, m)`-partial difference set with `l ≠ m` and `1 ∉ D` is regular. -/
@[to_additive IsPartialDifferenceSet.isRegularPDS_of_ne_of_notMem
/-- Any additive `(v, k, l, m)`-partial difference set with `l ≠ m` and `0 ∉ D` is regular. -/]
theorem IsMulPartialDifferenceSet.isRegularMulPDS_of_ne_of_notMem {v k l m : ℕ} {D : Finset G}
    (hD : D.IsMulPartialDifferenceSet v k l m) (hne : l ≠ m) (h1 : (1 : G) ∉ D) :
    D.IsRegularMulPDS v k l m :=
  ⟨hD, h1, hD.isInvClosed_of_ne_of_notMem hne h1⟩

@[to_additive]
lemma IsRegularMulPDS.card_lt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) : k < v := by
  have hle := hD.1.card_le_sub_one hD.2.1
  have hv : 0 < v := hD.1.card_group ▸ Fintype.card_pos
  omega

/-- Parameter identity for a regular `(v, k, l, m)`-PDS:
`k * (k - 1) = k * l + (v - 1 - k) * m`. -/
@[to_additive
/-- Parameter identity for an additive regular `(v, k, l, m)`-PDS:
`k * (k - 1) = k * l + (v - 1 - k) * m`. -/]
theorem IsRegularMulPDS.counting_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) : k * (k - 1) = k * l + (v - 1 - k) * m :=
  hD.1.counting_eq hD.2.1

/-- Subtraction-free form of the parameter identity for a regular `(v, k, l, m)`-PDS:
`k * (k - 1) + k * m = k * l + (v - 1) * m`. -/
@[to_additive
/-- Subtraction-free form of the parameter identity for an additive regular `(v, k, l, m)`-PDS:
`k * (k - 1) + k * m = k * l + (v - 1) * m`. -/]
theorem IsRegularMulPDS.counting_add_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) : k * (k - 1) + k * m = k * l + (v - 1) * m := by
  have hle : k ≤ v - 1 := hD.1.card_le_sub_one hD.2.1
  rw [hD.counting_eq, add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hle]

/-- Transporting across `e : G ≃* H` preserves and reflects `Finset.IsRegularMulPDS`. -/
@[to_additive AddEquiv.isRegularPDS_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects `Finset.IsRegularPDS`. -/]
theorem _root_.MulEquiv.isRegularMulPDS_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {v k l m : ℕ} {D : Finset G} :
    (D.map e.toEmbedding).IsRegularMulPDS v k l m ↔ D.IsRegularMulPDS v k l m := by
  simp only [isRegularMulPDS_iff, e.isMulPartialDifferenceSet_map_iff, e.isInvClosed_map_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [← map_one e]; simp

/-- Passing from `G` to `Multiplicative G` preserves and reflects regular PDSs. -/
theorem isRegularMulPDS_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {v k l m : ℕ} {D : Finset H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS v k l m ↔
      D.IsRegularPDS v k l m := by
  simp only [isRegularMulPDS_iff, isRegularPDS_iff, isMulPartialDifferenceSet_map_ofAdd_iff,
    isInvClosed_map_ofAdd_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have h1 : (1 : Multiplicative H) = Multiplicative.ofAdd (0 : H) := rfl
  rw [h1, not_iff_not, mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ Multiplicative.ofAdd.injective (by simpa using h) ▸ ha,
    fun h ↦ ⟨0, h, rfl⟩⟩

/-- Passing from `G` to `Additive G` preserves and reflects regular PDSs. -/
theorem isRegularPDS_map_ofMul_iff {v k l m : ℕ} {D : Finset G} :
    (D.map Additive.ofMul.toEmbedding).IsRegularPDS v k l m ↔
      D.IsRegularMulPDS v k l m := by
  simp only [isRegularPDS_iff, isRegularMulPDS_iff, isPartialDifferenceSet_map_ofMul_iff,
    isNegClosed_map_ofMul_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have h0 : (0 : Additive G) = Additive.ofMul (1 : G) := rfl
  rw [h0, not_iff_not, mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ Additive.ofMul.injective (by simpa using h) ▸ ha,
    fun h ↦ ⟨1, h, rfl⟩⟩

/-- The discriminant `Δ(k, l, m) = (l - m)^2 + 4(k - m)` of a `(v, k, l, m)`-PDS. -/
def pdsDiscriminant (k l m : ℕ) : ℤ :=
  ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m)

lemma pdsDiscriminant_def (k l m : ℕ) :
    pdsDiscriminant k l m = ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m) := rfl

/-- A `(v, k, l, m)`-partial difference set `D` in `G` is of *Type II* if it is regular and its
discriminant `Finset.pdsDiscriminant k l m` is a perfect square in `ℤ`. -/
@[to_additive IsTypeIIPDS
/-- An additive `(v, k, l, m)`-partial difference set `D` in `G` is of *Type II* if it is
regular and its discriminant `Finset.pdsDiscriminant k l m` is a perfect square in `ℤ`. -/]
def IsTypeIIMulPDS (v k l m : ℕ) (D : Finset G) : Prop :=
  IsRegularMulPDS v k l m D ∧ IsSquare (pdsDiscriminant k l m)

@[to_additive isTypeIIPDS_def]
lemma isTypeIIMulPDS_def (v k l m : ℕ) (D : Finset G) :
    D.IsTypeIIMulPDS v k l m =
      (D.IsRegularMulPDS v k l m ∧ IsSquare (pdsDiscriminant k l m)) := rfl

@[to_additive (attr := simp, grind =) isTypeIIPDS_iff]
lemma isTypeIIMulPDS_iff {v k l m : ℕ} {D : Finset G} :
    D.IsTypeIIMulPDS v k l m ↔
      D.IsRegularMulPDS v k l m ∧ IsSquare (pdsDiscriminant k l m) := Iff.rfl

/-- Transporting across `e : G ≃* H` preserves and reflects `Finset.IsTypeIIMulPDS`. -/
@[to_additive AddEquiv.isTypeIIPDS_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects `Finset.IsTypeIIPDS`. -/]
theorem _root_.MulEquiv.isTypeIIMulPDS_map_iff {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (e : G ≃* H) {v k l m : ℕ} {D : Finset G} :
    (D.map e.toEmbedding).IsTypeIIMulPDS v k l m ↔ D.IsTypeIIMulPDS v k l m := by
  simp only [isTypeIIMulPDS_iff, e.isRegularMulPDS_map_iff]

/-- Passing from `G` to `Multiplicative G` preserves and reflects Type II PDSs. -/
theorem isTypeIIMulPDS_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {v k l m : ℕ} {D : Finset H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsTypeIIMulPDS v k l m ↔
      D.IsTypeIIPDS v k l m := by
  simp only [isTypeIIMulPDS_iff, isTypeIIPDS_iff, isRegularMulPDS_map_ofAdd_iff]

/-- Passing from `G` to `Additive G` preserves and reflects Type II PDSs. -/
theorem isTypeIIPDS_map_ofMul_iff {v k l m : ℕ} {D : Finset G} :
    (D.map Additive.ofMul.toEmbedding).IsTypeIIPDS v k l m ↔
      D.IsTypeIIMulPDS v k l m := by
  simp only [isTypeIIPDS_iff, isTypeIIMulPDS_iff, isRegularPDS_map_ofMul_iff]

end PartialDifferenceSet

section RelativeDifferenceSet

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A subset `D` of a finite multiplicative group `G` is an `(m, u, k, l)`-*relative difference
set* relative to the forbidden subgroup `U : Subgroup G` if `Fintype.card G = m * u`,
`Nat.card U = u`, `#D = k`, every non-identity `g ∈ U` has `mulDiffCount D D g = 0`, and every
`g ∉ U` has `mulDiffCount D D g = l`. -/
@[to_additive IsRelativeDifferenceSet
/-- A subset `D` of a finite additive group `G` is an `(m, u, k, l)`-*relative difference set*
relative to the forbidden subgroup `U : AddSubgroup G` if `Fintype.card G = m * u`,
`Nat.card U = u`, `#D = k`, every nonzero `g ∈ U` has `addDiffCount D D g = 0`, and every
`g ∉ U` has `addDiffCount D D g = l`. -/]
def IsMulRelativeDifferenceSet (m u k l : ℕ) (D : Finset G) (U : Subgroup G) : Prop :=
  Fintype.card G = m * u ∧ Nat.card U = u ∧ #D = k ∧
    ∀ g : G, g ≠ 1 → (g ∈ U → mulDiffCount D D g = 0) ∧ (g ∉ U → mulDiffCount D D g = l)

@[to_additive isRelativeDifferenceSet_def]
lemma isMulRelativeDifferenceSet_def (m u k l : ℕ) (D : Finset G) (U : Subgroup G) :
    D.IsMulRelativeDifferenceSet m u k l U = (Fintype.card G = m * u ∧ Nat.card U = u ∧ #D = k ∧
      ∀ g : G, g ≠ 1 → (g ∈ U → mulDiffCount D D g = 0) ∧ (g ∉ U → mulDiffCount D D g = l)) :=
  rfl

@[to_additive (attr := simp, grind =) isRelativeDifferenceSet_iff]
lemma isMulRelativeDifferenceSet_iff {m u k l : ℕ} {D : Finset G} {U : Subgroup G} :
    D.IsMulRelativeDifferenceSet m u k l U ↔ Fintype.card G = m * u ∧ Nat.card U = u ∧ #D = k ∧
      ∀ g : G, g ≠ 1 → (g ∈ U → mulDiffCount D D g = 0) ∧ (g ∉ U → mulDiffCount D D g = l) :=
  Iff.rfl

@[to_additive]
lemma IsMulRelativeDifferenceSet.card_group {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : Fintype.card G = m * u := hD.1

@[to_additive]
lemma IsMulRelativeDifferenceSet.card_subgroup {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : Nat.card U = u := hD.2.1

@[to_additive]
lemma IsMulRelativeDifferenceSet.card {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : #D = k := hD.2.2.1

@[to_additive]
lemma IsMulRelativeDifferenceSet.pos_left {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : 0 < m :=
  Nat.pos_of_mul_pos_right (hD.card_group ▸ Fintype.card_pos)

@[to_additive]
lemma IsMulRelativeDifferenceSet.pos_right {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : 0 < u :=
  Nat.pos_of_mul_pos_left (hD.card_group ▸ Fintype.card_pos)

@[to_additive]
lemma IsMulRelativeDifferenceSet.mulDiffCount_eq_zero {m u k l : ℕ} {D : Finset G}
    {U : Subgroup G} (hD : D.IsMulRelativeDifferenceSet m u k l U) {g : G} (hg1 : g ≠ 1)
    (hgU : g ∈ U) : mulDiffCount D D g = 0 :=
  (hD.2.2.2 g hg1).1 hgU

@[to_additive]
lemma IsMulRelativeDifferenceSet.mulDiffCount_eq {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) {g : G} (hgU : g ∉ U) :
    mulDiffCount D D g = l :=
  (hD.2.2.2 g (fun h ↦ hgU (h ▸ U.one_mem))).2 hgU

/-- Two elements `a, b ∈ D` of a relative difference set with `a * b⁻¹ ∈ U` must be equal. -/
@[to_additive IsRelativeDifferenceSet.eq_of_sub_mem
/-- Two elements `a, b ∈ D` of an additive relative difference set with `a - b ∈ U` must be
equal. -/]
theorem IsMulRelativeDifferenceSet.eq_of_mul_inv_mem {m u k l : ℕ} {D : Finset G}
    {U : Subgroup G} (hD : D.IsMulRelativeDifferenceSet m u k l U) {a b : G} (ha : a ∈ D)
    (hb : b ∈ D) (hab : a * b⁻¹ ∈ U) : a = b := by
  by_contra hne
  have hg1 : a * b⁻¹ ≠ 1 := fun h ↦ hne (mul_inv_eq_one.mp h)
  have hpos := mulDiffCount_pos_of_mem ha hb rfl
  rw [hD.mulDiffCount_eq_zero hg1 hab] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Each right coset of `U` intersects a relative difference set `D` in at most one element. -/
@[to_additive IsRelativeDifferenceSet.card_inter_coset_le_one
/-- Each coset of `U` intersects an additive relative difference set `D` in at most one
element. -/]
theorem IsMulRelativeDifferenceSet.card_inter_rightCoset_le_one {m u k l : ℕ} {D : Finset G}
    {U : Subgroup G} [DecidablePred (· ∈ U)] (hD : D.IsMulRelativeDifferenceSet m u k l U)
    (x : G) : #(D.filter fun a ↦ a * x⁻¹ ∈ U) ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  have hab : a * b⁻¹ ∈ U := by
    have hmul : (a * x⁻¹) * (b * x⁻¹)⁻¹ ∈ U := U.mul_mem ha.2 (U.inv_mem hb.2)
    simpa [mul_assoc] using hmul
  exact hD.eq_of_mul_inv_mem ha.1 hb.1 hab

/-- Every `(m, u, k, l)`-relative difference set satisfies `k ≤ m`. -/
@[to_additive]
theorem IsMulRelativeDifferenceSet.card_le {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : k ≤ m := by
  classical
  let Ufin : Finset G := univ.filter (· ∈ U)
  have hUcard : #Ufin = u := by
    rw [← hD.card_subgroup, Nat.card_eq_fintype_card]
    simpa [Ufin] using (Fintype.card_subtype (fun x : G ↦ x ∈ U)).symm
  have hinj : (D ×ˢ Ufin).card ≤ (univ : Finset G).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2 * p.1) (fun _ _ ↦ mem_univ _) ?_
    rintro ⟨d₁, u₁⟩ h₁ ⟨d₂, u₂⟩ h₂ heq
    rw [mem_coe, mem_product] at h₁ h₂
    dsimp at heq
    have hu₁ : u₁ ∈ U := (mem_filter.mp h₁.2).2
    have hu₂ : u₂ ∈ U := (mem_filter.mp h₂.2).2
    have hdiff : d₁ * d₂⁻¹ ∈ U := by
      have hsub : u₁⁻¹ * u₂ ∈ U := U.mul_mem (U.inv_mem hu₁) hu₂
      have hmul : d₁ * d₂⁻¹ = u₁⁻¹ * u₂ := by
        calc
          d₁ * d₂⁻¹ = u₁⁻¹ * (u₁ * d₁) * d₂⁻¹ := by simp
          _ = u₁⁻¹ * (u₂ * d₂) * d₂⁻¹ := by rw [heq]
          _ = u₁⁻¹ * u₂ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hmul]
    have hd : d₁ = d₂ := hD.eq_of_mul_inv_mem h₁.1 h₂.1 hdiff
    subst hd
    exact Prod.ext rfl (mul_right_cancel heq)
  rw [card_product, hD.card, hUcard, card_univ, hD.card_group] at hinj
  exact Nat.le_of_mul_le_mul_right hinj hD.pos_right

/-- Counting identity for an `(m, u, k, l)`-relative difference set:
`k * (k - 1) = l * (m * u - u)`. -/
@[to_additive IsRelativeDifferenceSet.mul_sub_one_eq
/-- Counting identity for an additive `(m, u, k, l)`-relative difference set:
`k * (k - 1) = l * (m * u - u)`. -/]
theorem IsMulRelativeDifferenceSet.mul_sub_one_eq {m u k l : ℕ} {D : Finset G} {U : Subgroup G}
    (hD : D.IsMulRelativeDifferenceSet m u k l U) : k * (k - 1) = l * (m * u - u) := by
  classical
  let Ufin : Finset G := univ.filter (· ∈ U)
  have hUcard : #Ufin = u := by
    rw [← hD.card_subgroup, Nat.card_eq_fintype_card]
    simpa [Ufin] using (Fintype.card_subtype (fun x : G ↦ x ∈ U)).symm
  have hsub : Ufin.erase 1 ⊆ (univ : Finset G).erase 1 := erase_subset_erase 1 (filter_subset _ _)
  have h1U : (1 : G) ∈ Ufin := mem_filter.mpr ⟨mem_univ 1, U.one_mem⟩
  have hsplit := sum_sdiff hsub (f := fun g ↦ mulDiffCount D D g)
  have hUsum : ∑ g ∈ Ufin.erase 1, mulDiffCount D D g = 0 :=
    sum_eq_zero fun g hg ↦ hD.mulDiffCount_eq_zero (mem_erase.mp hg).1
      (mem_filter.mp (mem_erase.mp hg).2).2
  have hCcard : #((univ : Finset G).erase 1 \ Ufin.erase 1) = m * u - u := by
    have hu : 1 ≤ u := hD.pos_right
    have hmu : u ≤ m * u := Nat.le_mul_of_pos_left u hD.pos_left
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ 1), card_erase_of_mem h1U,
      card_univ, hD.card_group, hUcard]
    omega
  have hCsum : ∑ g ∈ (univ : Finset G).erase 1 \ Ufin.erase 1, mulDiffCount D D g =
      (m * u - u) * l := by
    rw [sum_congr rfl fun g hg ↦ ?_, sum_const, hCcard, smul_eq_mul]
    rw [mem_sdiff, mem_erase, mem_erase] at hg
    exact hD.mulDiffCount_eq fun h ↦ hg.2 ⟨hg.1.1, mem_filter.mpr ⟨mem_univ g, h⟩⟩
  rw [sum_mulDiffCount_erase_one D, hD.card] at hsplit
  rw [← hsplit, hUsum, add_zero, hCsum, Nat.mul_comm]

/-- Factored counting identity for an `(m, u, k, l)`-relative difference set:
`k * (k - 1) = l * ((m - 1) * u)`. -/
@[to_additive IsRelativeDifferenceSet.mul_sub_one_eq_mul_sub_one
/-- Factored counting identity for an additive `(m, u, k, l)`-relative difference set:
`k * (k - 1) = l * ((m - 1) * u)`. -/]
theorem IsMulRelativeDifferenceSet.mul_sub_one_eq_mul_sub_one {m u k l : ℕ} {D : Finset G}
    {U : Subgroup G} (hD : D.IsMulRelativeDifferenceSet m u k l U) :
    k * (k - 1) = l * ((m - 1) * u) := by
  rw [hD.mul_sub_one_eq, Nat.mul_sub_right_distrib, one_mul]

/-- Transporting across `e : G ≃* H` preserves and reflects `Finset.IsMulRelativeDifferenceSet`. -/
@[to_additive AddEquiv.isRelativeDifferenceSet_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects `Finset.IsRelativeDifferenceSet`. -/]
theorem _root_.MulEquiv.isMulRelativeDifferenceSet_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {m u k l : ℕ} {D : Finset G} {U : Subgroup G} :
    (D.map e.toEmbedding).IsMulRelativeDifferenceSet m u k l (U.map e.toMonoidHom) ↔
      D.IsMulRelativeDifferenceSet m u k l U := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hU : Nat.card (U.map e.toMonoidHom) = Nat.card U :=
    Nat.card_congr (e.subgroupMap U).symm.toEquiv
  simp only [isMulRelativeDifferenceSet_iff, hcard, hU, card_map]
  constructor
  · rintro ⟨hmu, hu, hk, hdiff⟩
    refine ⟨hmu, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · rw [← mulDiffCount_map_mulEquiv e D D g]
      exact (hdiff (e g) (by simpa using hg)).1 (Subgroup.mem_map_of_mem e.toMonoidHom hgU)
    · rw [← mulDiffCount_map_mulEquiv e D D g]
      exact (hdiff (e g) (by simpa using hg)).2 (by simpa using hgU)
  · rintro ⟨hmu, hu, hk, hdiff⟩
    refine ⟨hmu, hu, hk, fun g' hg' ↦ ⟨fun hgU' ↦ ?_, fun hgU' ↦ ?_⟩⟩
    · have heg : e.symm g' ≠ 1 := by simpa using hg'
      have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hmem : e.symm g' ∈ U := by
        rcases Subgroup.mem_map.mp hgU' with ⟨x, hx, hxe⟩
        have hxeq : x = e.symm g' := e.injective (by simpa using hxe)
        exact hxeq ▸ hx
      rw [heq, mulDiffCount_map_mulEquiv]
      exact (hdiff (e.symm g') heg).1 hmem
    · have heg : e.symm g' ≠ 1 := by simpa using hg'
      have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hnmem : e.symm g' ∉ U := fun hx ↦
        hgU' (e.apply_symm_apply g' ▸ Subgroup.mem_map_of_mem e.toMonoidHom hx)
      rw [heq, mulDiffCount_map_mulEquiv]
      exact (hdiff (e.symm g') heg).2 hnmem

/-- Passing from `G` to `Multiplicative G` preserves and reflects relative difference sets. -/
theorem isMulRelativeDifferenceSet_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {m u k l : ℕ} {D : Finset H} {U : AddSubgroup H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsMulRelativeDifferenceSet m u k l U.toSubgroup ↔
      D.IsRelativeDifferenceSet m u k l U := by
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    (Fintype.card_congr Multiplicative.ofAdd).symm
  have hU : Nat.card U.toSubgroup = Nat.card U := rfl
  simp only [isMulRelativeDifferenceSet_iff, isRelativeDifferenceSet_iff, hcard, hU, card_map]
  constructor
  · rintro ⟨hmu, hu, hk, hdiff⟩
    refine ⟨hmu, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · rw [← mulDiffCount_map_ofAdd D D g]
      exact (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).1 hgU
    · rw [← mulDiffCount_map_ofAdd D D g]
      exact (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).2 hgU
  · rintro ⟨hmu, hu, hk, hdiff⟩
    refine ⟨hmu, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have hg0 : Multiplicative.toAdd g ≠ 0 := by simpa using hg
      have h1 := (hdiff (Multiplicative.toAdd g) hg0).1 hgU
      rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd g)] at h1
    · have hg0 : Multiplicative.toAdd g ≠ 0 := by simpa using hg
      have h1 := (hdiff (Multiplicative.toAdd g) hg0).2 hgU
      rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd g)] at h1

/-- Passing from `G` to `Additive G` preserves and reflects relative difference sets. -/
theorem isRelativeDifferenceSet_map_ofMul_iff {m u k l : ℕ} {D : Finset G} {U : Subgroup G} :
    (D.map Additive.ofMul.toEmbedding).IsRelativeDifferenceSet m u k l U.toAddSubgroup ↔
      D.IsMulRelativeDifferenceSet m u k l U := by
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr Additive.ofMul.symm
  have hU : Nat.card U.toAddSubgroup = Nat.card U := rfl
  simp only [isRelativeDifferenceSet_iff, isMulRelativeDifferenceSet_iff, hcard, hU, card_map]
  constructor
  · rintro ⟨hmu, hu, hk, hdiff⟩
    refine ⟨hmu, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · rw [← addDiffCount_map_ofMul D D g]
      exact (hdiff (Additive.ofMul g) (by simpa using hg)).1 hgU
    · rw [← addDiffCount_map_ofMul D D g]
      exact (hdiff (Additive.ofMul g) (by simpa using hg)).2 hgU
  · rintro ⟨hmu, hu, hk, hdiff⟩
    refine ⟨hmu, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have hg1 : Additive.toMul g ≠ 1 := by simpa using hg
      have h1 := (hdiff (Additive.toMul g) hg1).1 hgU
      rwa [← addDiffCount_map_ofMul D D (Additive.toMul g)] at h1
    · have hg1 : Additive.toMul g ≠ 1 := by simpa using hg
      have h1 := (hdiff (Additive.toMul g) hg1).2 hgU
      rwa [← addDiffCount_map_ofMul D D (Additive.toMul g)] at h1

end RelativeDifferenceSet

section ExternalDifferenceFamily

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family `F : ι → Finset G` in a finite group `G` is a `(v, m, k, l)`-*external difference
family* (EDF) if `Fintype.card G = v`, `Fintype.card ι = m`, the blocks `F i` are pairwise
disjoint of cardinality `k`, and every non-identity `g ∈ G` occurs `l` times as a cross-difference
`x * y⁻¹` with `x ∈ F i`, `y ∈ F j`, `i ≠ j`. -/
@[to_additive IsExternalDifferenceFamily
/-- A family `F : ι → Finset G` in a finite additive group `G` is a `(v, m, k, l)`-*external
difference family* (EDF) if `Fintype.card G = v`, `Fintype.card ι = m`, the blocks `F i` are
pairwise disjoint of cardinality `k`, and every nonzero `g ∈ G` occurs `l` times as a
cross-difference `x - y` with `x ∈ F i`, `y ∈ F j`, `i ≠ j`. -/]
def IsMulExternalDifferenceFamily (v m k l : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ g : G, g ≠ 1 → (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = l

@[to_additive isExternalDifferenceFamily_def]
lemma isMulExternalDifferenceFamily_def (v m k l : ℕ) (F : ι → Finset G) :
    IsMulExternalDifferenceFamily v m k l F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ g : G, g ≠ 1 →
        (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = l) := rfl

@[to_additive (attr := simp, grind =) isExternalDifferenceFamily_iff]
lemma isMulExternalDifferenceFamily_iff {v m k l : ℕ} {F : ι → Finset G} :
    IsMulExternalDifferenceFamily v m k l F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ g : G, g ≠ 1 →
        (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = l := Iff.rfl

@[to_additive]
private lemma sum_erase_sum_mulDiffCount_eq
    (F : ι → Finset G) {m k : ℕ} (hm : Fintype.card ι = m) (hk : ∀ i : ι, #(F i) = k)
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) :
    ∑ g ∈ (univ : Finset G).erase 1,
        ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g =
      m * (m - 1) * (k * k) := by
  rw [sum_comm]
  calc
    ∑ i : ι, ∑ g ∈ (univ : Finset G).erase 1,
        ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g
      = ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i,
          ∑ g ∈ (univ : Finset G).erase 1, mulDiffCount (F i) (F j) g :=
        sum_congr rfl fun i _ ↦ sum_comm
    _ = ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, (k * k) := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
        have h1 : mulDiffCount (F i) (F j) 1 = 0 :=
          mulDiffCount_one_eq_zero_of_disjoint (hdisj (mem_erase.mp hj).1.symm)
        have htot := sum_mulDiffCount (F i) (F j)
        rw [← add_sum_erase (univ : Finset G) (fun g ↦ mulDiffCount (F i) (F j) g)
          (mem_univ (1 : G)), h1, zero_add, hk i, hk j] at htot
        exact htot
    _ = m * (m - 1) * (k * k) := by
        simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, hm, smul_eq_mul]
        ring

/-- Counting identity for a `(v, m, k, l)`-external difference family:
`m * (m - 1) * (k * k) = l * (v - 1)`. -/
@[to_additive
/-- Counting identity for an additive `(v, m, k, l)`-external difference family:
`m * (m - 1) * (k * k) = l * (v - 1)`. -/]
theorem IsMulExternalDifferenceFamily.counting_eq {v m k l : ℕ} {F : ι → Finset G}
    (hF : IsMulExternalDifferenceFamily v m k l F) :
    m * (m - 1) * (k * k) = l * (v - 1) := by
  rcases hF with ⟨hv, hm, hk, hdisj, hdiff⟩
  have hlhs : ∑ g ∈ (univ : Finset G).erase 1,
      ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g = (v - 1) * l := by
    rw [sum_congr rfl fun _ hg ↦ hdiff _ (mem_erase.mp hg).1, sum_const,
      card_erase_of_mem (mem_univ (1 : G)), card_univ, hv, smul_eq_mul]
  rw [← sum_erase_sum_mulDiffCount_eq F hm hk hdisj, hlhs, Nat.mul_comm]

/-- A family `F : ι → Finset G` in a finite group `G` is a `(v, m, k, l, μ)`-*external partial
difference family* (EPDF) if `Fintype.card G = v`, `Fintype.card ι = m`, the blocks `F i` are
pairwise disjoint of cardinality `k`, and every non-identity `g ∈ G` occurs `l` times as a
cross-difference when `g ∈ univ.biUnion F` and `μ` times when `g ∉ univ.biUnion F`. -/
@[to_additive IsExternalPartialDifferenceFamily
/-- A family `F : ι → Finset G` in a finite additive group `G` is a `(v, m, k, l, μ)`-*external
partial difference family* (EPDF) if `Fintype.card G = v`, `Fintype.card ι = m`, the blocks `F i`
are pairwise disjoint of cardinality `k`, and every nonzero `g ∈ G` occurs `l` times as a
cross-difference when `g ∈ univ.biUnion F` and `μ` times when `g ∉ univ.biUnion F`. -/]
def IsMulExternalPartialDifferenceFamily (v m k l μ : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ g : G, g ≠ 1 →
      (g ∈ univ.biUnion F →
        (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = l) ∧
      (g ∉ univ.biUnion F →
        (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = μ)

@[to_additive isExternalPartialDifferenceFamily_def]
lemma isMulExternalPartialDifferenceFamily_def (v m k l μ : ℕ) (F : ι → Finset G) :
    IsMulExternalPartialDifferenceFamily v m k l μ F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ g : G, g ≠ 1 →
        (g ∈ univ.biUnion F →
          (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = l) ∧
        (g ∉ univ.biUnion F →
          (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = μ)) := rfl

@[to_additive (attr := simp, grind =) isExternalPartialDifferenceFamily_iff]
lemma isMulExternalPartialDifferenceFamily_iff {v m k l μ : ℕ} {F : ι → Finset G} :
    IsMulExternalPartialDifferenceFamily v m k l μ F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ g : G, g ≠ 1 →
        (g ∈ univ.biUnion F →
          (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = l) ∧
        (g ∉ univ.biUnion F →
          (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = μ) := Iff.rfl

/-- A `(v, m, k, l, l)`-EPDF is equivalent to a `(v, m, k, l)`-EDF. -/
@[to_additive isExternalPartialDifferenceFamily_same_iff
/-- An additive `(v, m, k, l, l)`-EPDF is equivalent to a `(v, m, k, l)`-EDF. -/]
theorem isMulExternalPartialDifferenceFamily_same_iff {v m k l : ℕ} {F : ι → Finset G} :
    IsMulExternalPartialDifferenceFamily v m k l l F ↔
      IsMulExternalDifferenceFamily v m k l F := by
  simp only [isMulExternalPartialDifferenceFamily_iff, isMulExternalDifferenceFamily_iff]
  constructor
  · rintro ⟨hv, hm, hk, hdisj, hdiff⟩
    refine ⟨hv, hm, hk, hdisj, fun g hg ↦ ?_⟩
    by_cases hmem : g ∈ univ.biUnion F
    · exact (hdiff g hg).1 hmem
    · exact (hdiff g hg).2 hmem
  · rintro ⟨hv, hm, hk, hdisj, hdiff⟩
    exact ⟨hv, hm, hk, hdisj, fun g hg ↦ ⟨fun _ ↦ hdiff g hg, fun _ ↦ hdiff g hg⟩⟩

/-- Counting identity for a `(v, m, k, l, μ)`-external partial difference family with
`1 ∉ univ.biUnion F`: `m * (m - 1) * (k * k) = m * k * l + (v - 1 - m * k) * μ`. -/
@[to_additive
/-- Counting identity for an additive `(v, m, k, l, μ)`-external partial difference family with
`0 ∉ univ.biUnion F`: `m * (m - 1) * (k * k) = m * k * l + (v - 1 - m * k) * μ`. -/]
theorem IsMulExternalPartialDifferenceFamily.counting_eq {v m k l μ : ℕ} {F : ι → Finset G}
    (hF : IsMulExternalPartialDifferenceFamily v m k l μ F) (h1 : (1 : G) ∉ univ.biUnion F) :
    m * (m - 1) * (k * k) = m * k * l + (v - 1 - m * k) * μ := by
  rcases hF with ⟨hv, hm, hk, hdisj, hdiff⟩
  let D : Finset G := univ.biUnion F
  have hDsub : D ⊆ (univ : Finset G).erase 1 :=
    fun x hx ↦ mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), mem_univ x⟩
  have hDcard : #D = m * k := by
    rw [card_biUnion fun i _ j _ hij ↦ hdisj hij]
    simp [hk, hm]
  have hlhs : ∑ g ∈ (univ : Finset G).erase 1,
      ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g =
      m * k * l + (v - 1 - m * k) * μ := by
    have hsplit := sum_sdiff hDsub
      (f := fun g ↦ ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g)
    have hDsum : ∑ g ∈ D,
        ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g = m * k * l := by
      rw [sum_congr rfl fun g hg ↦ (hdiff g (mem_erase.mp (hDsub hg)).1).1 hg,
        sum_const, hDcard, smul_eq_mul]
    have hCsum : ∑ g ∈ (univ : Finset G).erase 1 \ D,
        ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g =
        (v - 1 - m * k) * μ := by
      have hconst : ∑ g ∈ (univ : Finset G).erase 1 \ D,
          ∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g =
          #((univ : Finset G).erase 1 \ D) * μ := by
        rw [sum_congr rfl fun g hg ↦ ?_, sum_const, smul_eq_mul]
        rw [mem_sdiff, mem_erase] at hg
        exact (hdiff g hg.1.1).2 hg.2
      rw [hconst, card_sdiff_of_subset hDsub, card_erase_of_mem (mem_univ (1 : G)), card_univ, hv,
        hDcard]
    rw [← hsplit, hCsum, hDsum, add_comm]
  rw [← sum_erase_sum_mulDiffCount_eq F hm hk hdisj, hlhs]

/-- Transporting across `e : G ≃* H` preserves and reflects
`Finset.IsMulExternalDifferenceFamily`. -/
@[to_additive AddEquiv.isExternalDifferenceFamily_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects
`Finset.IsExternalDifferenceFamily`. -/]
theorem _root_.MulEquiv.isMulExternalDifferenceFamily_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {v m k l : ℕ} {F : ι → Finset G} :
    IsMulExternalDifferenceFamily v m k l (fun i ↦ (F i).map e.toEmbedding) ↔
      IsMulExternalDifferenceFamily v m k l F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hdisj : Pairwise (fun i j ↦ Disjoint ((F i).map e.toEmbedding) ((F j).map e.toEmbedding)) ↔
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by simp only [Pairwise, disjoint_map]
  simp only [isMulExternalDifferenceFamily_iff, hcard, card_map, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h g hg
    simpa only [mulDiffCount_map_mulEquiv] using h (e g) (by simpa using hg)
  · intro h g' hg'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := h (e.symm g') (by simpa using hg')
    simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

/-- Transporting across `e : G ≃* H` preserves and reflects
`Finset.IsMulExternalPartialDifferenceFamily`. -/
@[to_additive AddEquiv.isExternalPartialDifferenceFamily_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects
`Finset.IsExternalPartialDifferenceFamily`. -/]
theorem _root_.MulEquiv.isMulExternalPartialDifferenceFamily_map_iff {H : Type*} [Group H]
    [Fintype H] [DecidableEq H] (e : G ≃* H) {v m k l μ : ℕ} {F : ι → Finset G} :
    IsMulExternalPartialDifferenceFamily v m k l μ (fun i ↦ (F i).map e.toEmbedding) ↔
      IsMulExternalPartialDifferenceFamily v m k l μ F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hdisj : Pairwise (fun i j ↦ Disjoint ((F i).map e.toEmbedding) ((F j).map e.toEmbedding)) ↔
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by simp only [Pairwise, disjoint_map]
  simp only [isMulExternalPartialDifferenceFamily_iff, hcard, card_map, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h g hg
    have hmem : e g ∈ univ.biUnion (fun i ↦ (F i).map e.toEmbedding) ↔ g ∈ univ.biUnion F := by
      simp [mem_biUnion]
    simpa only [hmem, mulDiffCount_map_mulEquiv] using h (e g) (by simpa using hg)
  · intro h g' hg'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have hmem : g' ∈ univ.biUnion (fun i ↦ (F i).map e.toEmbedding) ↔
        e.symm g' ∈ univ.biUnion F := by
      simp only [mem_biUnion, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨i, x, hx, hxe⟩
        have hxeq : x = e.symm g' := e.injective (by simpa using hxe)
        exact ⟨i, hxeq ▸ hx⟩
      · rintro ⟨i, hx⟩
        exact ⟨i, e.symm g', hx, e.apply_symm_apply g'⟩
    have h1 := h (e.symm g') (by simpa using hg')
    simpa only [hmem, ← mulDiffCount_map_mulEquiv e, ← heq] using h1

end ExternalDifferenceFamily

section Witnesses

/-- Positive witness: `Finset.paleySevenDiffSet` transported to `Multiplicative (ZMod 7)` is a
multiplicative `(7, 3, 1)`-difference set. -/
theorem isMulDifferenceSet_paleySevenDiffSet :
    (paleySevenDiffSet.map Multiplicative.ofAdd.toEmbedding).IsMulDifferenceSet 7 3 1 :=
  isMulDifferenceSet_map_ofAdd_iff.mpr isDifferenceSet_paleySevenDiffSet

/-- Negative witness: `{0, 1, 2}` transported to `Multiplicative (ZMod 7)` is not a
multiplicative `(7, 3, 1)`-difference set. -/
theorem not_isMulDifferenceSet_zero_one_two_zmod_seven :
    ¬ (({0, 1, 2} : Finset (ZMod 7)).map Multiplicative.ofAdd.toEmbedding).IsMulDifferenceSet
      7 3 1 := by
  rw [isMulDifferenceSet_map_ofAdd_iff]
  exact not_isDifferenceSet_zero_one_two_zmod_seven

/-- Positive witness: `{1, 4} ⊆ ZMod 5` is a regular `(5, 2, 0, 1)`-partial difference set. -/
theorem isRegularPDS_paleyFive :
    ({1, 4} : Finset (ZMod 5)).IsRegularPDS 5 2 0 1 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isPartialDifferenceSet_iff, ZMod.card 5]; decide
  · rw [isNegClosed_iff]; decide

/-- Multiplicative positive witness on `Multiplicative (ZMod 5)`. -/
theorem isRegularMulPDS_paleyFive :
    (({1, 4} : Finset (ZMod 5)).map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS 5 2 0 1 :=
  isRegularMulPDS_map_ofAdd_iff.mpr isRegularPDS_paleyFive

/-- Negative Type II witness: `{1, 4} ⊆ ZMod 5` is regular but not Type II (`Δ = 5`). -/
theorem not_isTypeIIPDS_paleyFive :
    ¬ ({1, 4} : Finset (ZMod 5)).IsTypeIIPDS 5 2 0 1 := by
  rintro ⟨_, ⟨r, hr⟩⟩
  have h5 : pdsDiscriminant 2 0 1 = 5 := by decide
  rw [h5] at hr
  have hle : r.natAbs * r.natAbs = 5 := by
    have := congrArg Int.natAbs hr
    simpa [Int.natAbs_mul] using this.symm
  have hlt : r.natAbs ≤ 2 := by nlinarith
  interval_cases r.natAbs <;> simp at hle

/-- Positive Type II witness: `{1, 3} ⊆ ZMod 4` is a Type II regular `(4, 2, 0, 2)`-PDS. -/
theorem isTypeIIPDS_zmod_four :
    ({1, 3} : Finset (ZMod 4)).IsTypeIIPDS 4 2 0 2 := by
  refine ⟨⟨?_, by decide, ?_⟩, 2, by decide⟩
  · rw [isPartialDifferenceSet_iff, ZMod.card 4]; decide
  · rw [isNegClosed_iff]; decide

/-- Multiplicative Type II witness on `Multiplicative (ZMod 4)`. -/
theorem isTypeIIMulPDS_zmod_four :
    (({1, 3} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding).IsTypeIIMulPDS 4 2 0 2 :=
  isTypeIIMulPDS_map_ofAdd_iff.mpr isTypeIIPDS_zmod_four

/-- Negative PDS witness: `{1, 2} ⊆ ZMod 5` is not a `(5, 2, 0, 1)`-partial difference set. -/
theorem not_isPartialDifferenceSet_one_two_zmod_five :
    ¬ ({1, 2} : Finset (ZMod 5)).IsPartialDifferenceSet 5 2 0 1 := by
  rw [isPartialDifferenceSet_iff, ZMod.card 5]; decide

/-- Positive RDS witness: `{0, 1} ⊆ ZMod 4` is a `(2, 2, 2, 1)`-RDS relative to `2 • ZMod 4`. -/
theorem isRelativeDifferenceSet_zmod_four :
    ({0, 1} : Finset (ZMod 4)).IsRelativeDifferenceSet 2 2 2 1
      (AddSubgroup.zmultiples (2 : ZMod 4)) := by
  have hUcard : Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2 := by
    rw [Nat.card_zmultiples, addOrderOf_eq_iff (by decide)]; decide
  refine ⟨by rw [ZMod.card 4], hUcard, by decide, fun g hg ↦ ?_⟩
  have hmem : ∀ x : ZMod 4, x ∈ AddSubgroup.zmultiples (2 : ZMod 4) ↔ x = 0 ∨ x = 2 := by
    intro x; rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have heq : k • (2 : ZMod 4) = (k % 2) • (2 : ZMod 4) := by
        have h2 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
        have hk : (k / 2) * 2 + k % 2 = k := Int.ediv_mul_add_emod k 2
        calc
          k • (2 : ZMod 4) = ((k / 2) * 2 + k % 2) • (2 : ZMod 4) := by rw [hk]
          _ = (k / 2) • ((2 : ℤ) • (2 : ZMod 4)) + (k % 2) • (2 : ZMod 4) := by
            rw [add_smul, mul_smul]
          _ = (k % 2) • (2 : ZMod 4) := by rw [h2, smul_zero, zero_add]
      rw [heq]
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · left; simp [h0]
      · right; simp [h1]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  fin_cases g
  · exact False.elim (hg rfl)
  · refine ⟨fun h ↦ False.elim ?_, fun _ ↦ by decide⟩
    rcases (hmem 1).mp h with h0 | h0 <;> exact absurd h0 (by decide)
  · refine ⟨fun _ ↦ by decide, fun h ↦ False.elim (h ((hmem 2).mpr (Or.inr rfl)))⟩
  · refine ⟨fun h ↦ False.elim ?_, fun _ ↦ by decide⟩
    rcases (hmem 3).mp h with h0 | h0 <;> exact absurd h0 (by decide)

/-- Multiplicative RDS witness on `Multiplicative (ZMod 4)`. -/
theorem isMulRelativeDifferenceSet_zmod_four :
    (({0, 1} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding).IsMulRelativeDifferenceSet
      2 2 2 1 (AddSubgroup.zmultiples (2 : ZMod 4)).toSubgroup :=
  isMulRelativeDifferenceSet_map_ofAdd_iff.mpr isRelativeDifferenceSet_zmod_four

/-- Negative RDS witness: `{0, 2} ⊆ ZMod 4` is not a `(2, 2, 2, 1)`-RDS relative to
`2 • ZMod 4`. -/
theorem not_isRelativeDifferenceSet_zmod_four :
    ¬ ({0, 2} : Finset (ZMod 4)).IsRelativeDifferenceSet 2 2 2 1
      (AddSubgroup.zmultiples (2 : ZMod 4)) := by
  rintro ⟨_, _, _, hdiff⟩
  have h0 := (hdiff 2 (by decide)).1 (AddSubgroup.mem_zmultiples 2)
  have hval : addDiffCount ({0, 2} : Finset (ZMod 4)) ({0, 2} : Finset (ZMod 4)) 2 = 2 := by
    decide
  omega

/-- Positive EDF witness: `({1, 4}, {2, 3})` in `ZMod 5` is a `(5, 2, 2, 2)`-EDF. -/
theorem isExternalDifferenceFamily_zmod_five :
    IsExternalDifferenceFamily 5 2 2 2
      (![({1, 4} : Finset (ZMod 5)), ({2, 3} : Finset (ZMod 5))]) := by
  rw [isExternalDifferenceFamily_iff, ZMod.card 5, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, disjoint_insert_right, mem_insert, mem_singleton, not_or,
      disjoint_singleton_right] <;> decide
  · intro g hg
    fin_cases g
    · exact False.elim (hg rfl)
    all_goals
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide

/-- Positive EPDF witness: `({1}, {4})` in `ZMod 5` is a `(5, 2, 1, 0, 1)`-EPDF. -/
theorem isExternalPartialDifferenceFamily_zmod_five :
    IsExternalPartialDifferenceFamily 5 2 1 0 1
      (![({1} : Finset (ZMod 5)), ({4} : Finset (ZMod 5))]) := by
  rw [isExternalPartialDifferenceFamily_iff, ZMod.card 5, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, disjoint_singleton] <;> decide
  · intro g hg
    have hmem : ∀ x : ZMod 5,
        x ∈ univ.biUnion ![({1} : Finset (ZMod 5)), ({4} : Finset (ZMod 5))] ↔
          x = 1 ∨ x = 4 := by
      intro x
      simp [Fin.exists_fin_two]
    fin_cases g
    · exact False.elim (hg rfl)
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (h ((hmem 1).mpr (Or.inl rfl)))⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide
    · refine ⟨fun h ↦ False.elim ?_, fun _ ↦ ?_⟩
      · rcases (hmem 2).mp h with h1 | h1 <;> exact absurd h1 (by decide)
      · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        decide
    · refine ⟨fun h ↦ False.elim ?_, fun _ ↦ ?_⟩
      · rcases (hmem 3).mp h with h1 | h1 <;> exact absurd h1 (by decide)
      · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        decide
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (h ((hmem 4).mpr (Or.inr rfl)))⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide

/-- Negative EPDF witness: `({1}, {2})` in `ZMod 5` is not a `(5, 2, 1, 0, 1)`-EPDF. -/
theorem not_isExternalPartialDifferenceFamily_zmod_five :
    ¬ IsExternalPartialDifferenceFamily 5 2 1 0 1
      (![({1} : Finset (ZMod 5)), ({2} : Finset (ZMod 5))]) := by
  rintro ⟨_, _, _, _, hdiff⟩
  have hmem : (1 : ZMod 5) ∈ univ.biUnion ![({1} : Finset (ZMod 5)), ({2} : Finset (ZMod 5))] :=
    mem_biUnion.mpr ⟨0, mem_univ 0, by simp⟩
  have hval := (hdiff 1 (by decide)).1 hmem
  have hcomp : (∑ i : Fin 2, ∑ j ∈ (univ : Finset (Fin 2)).erase i,
      addDiffCount (![({1} : Finset (ZMod 5)), ({2} : Finset (ZMod 5))] i)
        (![({1} : Finset (ZMod 5)), ({2} : Finset (ZMod 5))] j) 1) = 1 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  rw [hcomp] at hval
  omega

end Witnesses

end Finset
