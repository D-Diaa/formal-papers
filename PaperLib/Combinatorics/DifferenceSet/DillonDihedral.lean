module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Ring

/-!
# Dillon's Dihedral Trick and Its Partial Converse

This module develops coset-decomposition formulas for difference multiplicities in index-$2$ group
extensions, the abelian fourth-energy identity equating difference-count and product-count
$L^2$-norms, **Dillon's Dihedral Trick** transferring arbitrary difference sets from a generalized
dihedral group $\mathrm{Dih}(H)$ to any abelian group containing $H$ with index $2$, the **partial
converse to Dillon's Dihedral Trick** for inverse-closed difference sets and regular partial
difference sets, and concrete order-$16$ Menon $(16, 6, 2)$-difference set witnesses showing
sharpness of the hypotheses.

## Main declarations

* `PaperLib.Finset.mulProdCount`, `PaperLib.Finset.addSumCount`,
  `PaperLib.Finset.sum_sq_mulProdCount_eq_mulEnergy`,
  `PaperLib.Finset.sum_sq_mulDiffCount_eq_mulEnergy`,
  `PaperLib.Finset.sum_sq_mulDiffCount_eq_sum_sq_mulProdCount`,
  `PaperLib.Finset.forall_mulDiffCount_eq_iff_forall_mulProdCount_eq`: product multiplicities and
  the abelian fourth-energy identity.
* `PaperLib.Combinatorics.DifferenceSet.extCosetUnion`,
  `PaperLib.Combinatorics.DifferenceSet.mulDiffCount_extCosetUnion_apply`,
  `PaperLib.Combinatorics.DifferenceSet.mulDiffCount_extCosetUnion_apply_mul_of_conj`,
  `PaperLib.Combinatorics.DifferenceSet.mulDiffCount_extCosetUnion_apply_mul`,
  `PaperLib.GeneralizedDihedral.cosetUnion`, `PaperLib.GeneralizedDihedral.rotPart`,
  `PaperLib.GeneralizedDihedral.reflPart`,
  `PaperLib.GeneralizedDihedral.mulDiffCount_cosetUnion_rot`,
  `PaperLib.GeneralizedDihedral.mulDiffCount_cosetUnion_refl`: coset decompositions.
* `PaperLib.GeneralizedDihedral.dillonTransferredSet`,
  `PaperLib.GeneralizedDihedral.dillon_dihedral_trick`,
  `PaperLib.GeneralizedDihedral.isMulDifferenceSet_dillonTransferredSet`,
  `PaperLib.GeneralizedDihedral.exists_isMulDifferenceSet_of_range_index_eq_two`,
  `PaperLib.GeneralizedDihedral.exists_isMulDifferenceSet_of_index_two`: Dillon's Dihedral Trick.
* `PaperLib.GeneralizedDihedral.dillonConverseSet`,
  `PaperLib.GeneralizedDihedral.isMulDifferenceSet_dillonConverseSet_iff`,
  `PaperLib.GeneralizedDihedral.isMulPartialDifferenceSet_dillonConverseSet_iff`,
  `PaperLib.GeneralizedDihedral.isRegularMulPDS_dillonConverseSet_iff`,
  `PaperLib.GeneralizedDihedral.isTypeIIMulPDS_dillonConverseSet_iff`,
  `PaperLib.GeneralizedDihedral.exists_isRegularMulPDS_generalizedDihedral_of_index_two`,
  `exists_isInvClosed_isMulDifferenceSet_generalizedDihedral_of_index_two`
  (in `PaperLib.GeneralizedDihedral`),
  `PaperLib.GeneralizedDihedral.exists_isMulDifferenceSet_of_isInvClosed_of_index_two`,
  `PaperLib.GeneralizedDihedral.exists_isMulDifferenceSet_generalizedDihedral_iff_of_sq_eq_one`:
  partial converse, abelian index-$2$ transfer, and exponent-$2$ equivalence.
* `PaperLib.GeneralizedDihedral.DillonExample16.menonBaseDS`,
  `PaperLib.GeneralizedDihedral.DillonExample16.menonDihedralDS`,
  `PaperLib.GeneralizedDihedral.DillonExample16.menonTargetDS`,
  `PaperLib.GeneralizedDihedral.not_exists_isMulDifferenceSet_generalizedDihedral_zmod_eight`,
  `PaperLib.GeneralizedDihedral.not_exists_isMulDifferenceSet_dihedralGroup_eight`: order-$16$
  Menon witnesses and dihedral non-existence obstruction.
-/

public section

namespace PaperLib

open scoped Combinatorics.Additive Pointwise

namespace Finset

open _root_.Finset

/-! ### 1. Product Multiplicities and the Abelian Fourth-Energy Identity -/

section ProdCount

variable {G : Type*} [Mul G] [DecidableEq G]

/-- Number of pairs `(a, b) ∈ A ×ˢ B` with `a * b = g`. -/
@[expose, to_additive /-- Number of pairs `(a, b) ∈ A ×ˢ B` with `a + b = g`. -/]
def mulProdCount (A B : Finset G) (g : G) : ℕ := #((A ×ˢ B).filter fun p ↦ p.1 * p.2 = g)

@[to_additive]
lemma mulProdCount_def (A B : Finset G) (g : G) :
    mulProdCount A B g = #((A ×ˢ B).filter fun p ↦ p.1 * p.2 = g) := rfl

@[to_additive (attr := simp, grind =)]
lemma mulProdCount_empty_left (B : Finset G) (g : G) : mulProdCount ∅ B g = 0 := by
  simp [mulProdCount_def]

@[to_additive (attr := simp, grind =)]
lemma mulProdCount_empty_right (A : Finset G) (g : G) : mulProdCount A ∅ g = 0 := by
  simp [mulProdCount_def]

@[to_additive]
lemma mulProdCount_pos_iff {A B : Finset G} {g : G} :
    0 < mulProdCount A B g ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  rw [mulProdCount_def, card_pos]
  exact ⟨fun ⟨⟨a, b⟩, hp⟩ ↦ ⟨a, (mem_product.mp (mem_filter.mp hp).1).1,
    b, (mem_product.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩⟩⟩

/-- Summing `PaperLib.Finset.mulProdCount A B g` over all `g : G` yields `#A * #B`. -/
@[to_additive
/-- Summing `PaperLib.Finset.addSumCount A B g` over all `g : G` yields `#A * #B`. -/]
theorem sum_mulProdCount [Fintype G] (A B : Finset G) :
    ∑ g : G, mulProdCount A B g = #A * #B := by
  have hpart := card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 * p.2)
    (s := A ×ˢ B) (t := (univ : Finset G)) (fun _ _ ↦ mem_univ _)
  rw [card_product] at hpart; simpa [mulProdCount_def] using hpart.symm

/-- For finite `G`, the $L^2$-norm of `mulProdCount A B` equals `Eₘ[A, B]`. -/
@[to_additive /-- For finite `G`, the $L^2$-norm of `addSumCount A B` equals `E[A, B]`. -/]
theorem sum_sq_mulProdCount_eq_mulEnergy [Fintype G] (A B : Finset G) :
    ∑ g : G, mulProdCount A B g ^ 2 = Eₘ[A, B] := by
  simpa [mulProdCount_def] using (mulEnergy_eq_sum_sq A B).symm

end ProdCount

section ProdCountComm

variable {H : Type*} [CommMagma H] [DecidableEq H]

/-- In a commutative magma, `mulProdCount A B g = mulProdCount B A g`. -/
@[to_additive /-- In an additive commutative magma, `addSumCount A B g = addSumCount B A g`. -/]
theorem mulProdCount_comm (A B : Finset H) (g : H) : mulProdCount A B g = mulProdCount B A g :=
  card_bij (fun p _ ↦ (p.2, p.1))
    (fun ⟨a, b⟩ hp ↦ mem_filter.mpr ⟨mem_product.mpr (mem_product.mp (mem_filter.mp hp).1).symm,
      (mul_comm a b).symm.trans (mem_filter.mp hp).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun ⟨b, a⟩ hp ↦ ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr
      (mem_product.mp (mem_filter.mp hp).1).symm,
      (mul_comm b a).symm.trans (mem_filter.mp hp).2⟩, rfl⟩)

end ProdCountComm

section ProdDiffBridge

variable {G : Type*} [Group G] [DecidableEq G]

/-- Replacing `B` by `B.image (·⁻¹)` converts `mulDiffCount` into `mulProdCount`. -/
@[to_additive /-- Replacing `B` by `B.image (-·)` converts `addDiffCount` into `addSumCount`. -/]
theorem mulDiffCount_image_inv_right (A B : Finset G) (g : G) :
    mulDiffCount A (B.image (·⁻¹)) g = mulProdCount A B g := by
  refine card_bij (fun p _ ↦ (p.1, p.2⁻¹)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1 (inv_injective (Prod.mk.inj h).2)) ?_
  · rintro ⟨a, _⟩ hp; rw [mem_filter, mem_product, mem_image] at hp
    rcases hp.1.2 with ⟨b, hb, rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, by simpa using hb⟩, by simpa using hp.2⟩
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
    exact ⟨(a, b⁻¹), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, mem_image_of_mem _ hp.1.2⟩,
      by simpa using hp.2⟩, by simp⟩

/-- Replacing `B` by `B.image (·⁻¹)` converts `mulProdCount` into `mulDiffCount`. -/
@[to_additive /-- Replacing `B` by `B.image (-·)` converts `addSumCount` into `addDiffCount`. -/]
theorem mulProdCount_image_inv_right (A B : Finset G) (g : G) :
    mulProdCount A (B.image (·⁻¹)) g = mulDiffCount A B g := by
  have hinv : (B.image (·⁻¹)).image (·⁻¹) = B := by ext x; simp
  rw [← mulDiffCount_image_inv_right, hinv]

end ProdDiffBridge

section EnergyInv

variable {H : Type*} [CommGroup H] [DecidableEq H]

@[to_additive]
private lemma mulEnergy_image_inv_right (A B : Finset H) : Eₘ[A, B.image (·⁻¹)] = Eₘ[A, B] := by
  simp only [mulEnergy]
  refine card_bij (fun x _ ↦ ((x.1.1, x.1.2), (x.2.2⁻¹, x.2.1⁻¹))) ?_
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by
      simp only [Prod.mk.injEq, inv_inj] at h
      exact Prod.ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.2 h.2.1)) ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨_, _⟩⟩ hx
    rw [mem_filter, mem_product, mem_product, mem_product, mem_image, mem_image] at hx
    rcases hx.1.2.1 with ⟨b₁, hb₁, rfl⟩; rcases hx.1.2.2 with ⟨b₂, hb₂, rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr hx.1.1,
      mem_product.mpr ⟨by simpa using hb₂, by simpa using hb₁⟩⟩, ?_⟩
    dsimp at hx ⊢
    calc
      a₁ * (b₂⁻¹)⁻¹ = (a₁ * b₁⁻¹) * b₁ * b₂ := by simp [mul_assoc]
      _ = (a₂ * b₂⁻¹) * b₁ * b₂ := by rw [hx.2]
      _ = a₂ * (b₁⁻¹)⁻¹ := by simp [mul_assoc, mul_left_comm]
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    rw [mem_filter, mem_product, mem_product, mem_product] at hx
    refine ⟨((a₁, a₂), (b₂⁻¹, b₁⁻¹)), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr hx.1.1, mem_product.mpr ⟨mem_image_of_mem _ hx.1.2.2,
        mem_image_of_mem _ hx.1.2.1⟩⟩, ?_⟩, by simp⟩
    dsimp at hx ⊢
    calc
      a₁ * b₂⁻¹ = (a₁ * b₁) * b₁⁻¹ * b₂⁻¹ := by simp [mul_assoc]
      _ = (a₂ * b₂) * b₁⁻¹ * b₂⁻¹ := by rw [hx.2]
      _ = a₂ * b₁⁻¹ := by simp [mul_assoc]

end EnergyInv

private lemma forall_eq_const_of_sum_eq_of_sum_sq_eq {α : Type*} [Fintype α] (f : α → ℕ)
    (c : ℕ) (hsum : ∑ x : α, f x = Fintype.card α * c)
    (hsq : ∑ x : α, f x ^ 2 = Fintype.card α * c ^ 2) : ∀ x : α, f x = c := by
  have hzero : (∑ x : α, ((f x : ℤ) - c) ^ 2) = 0 := by
    have hsumZ : (∑ x : α, (f x : ℤ)) = (Fintype.card α : ℤ) * c := by exact_mod_cast hsum
    have hsqZ : (∑ x : α, (f x : ℤ) ^ 2) = (Fintype.card α : ℤ) * (c : ℤ) ^ 2 := by
      exact_mod_cast hsq
    calc
      ∑ x : α, ((f x : ℤ) - c) ^ 2
        = ∑ x : α, ((f x : ℤ) ^ 2 - 2 * c * (f x : ℤ) + (c : ℤ) ^ 2) :=
            sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ x : α, (f x : ℤ) ^ 2) - 2 * c * (∑ x : α, (f x : ℤ)) +
            ∑ _x : α, (c : ℤ) ^ 2 := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = (Fintype.card α : ℤ) * (c : ℤ) ^ 2 - 2 * c * ((Fintype.card α : ℤ) * c) +
            (Fintype.card α : ℤ) * (c : ℤ) ^ 2 := by
            rw [hsqZ, hsumZ, sum_const, card_univ, nsmul_eq_mul]
      _ = 0 := by ring
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
  intro x; have hsub0 : (f x : ℤ) - c = 0 := sq_eq_zero_iff.mp (hzero x (mem_univ x)); omega

section FourthEnergy

variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]

/-- **Abelian fourth-energy identity (energy form)**: for finite subsets `A, B` of a finite
commutative group `H`, `∑ h : H, mulDiffCount A B h ^ 2 = Eₘ[A, B]`. -/
@[to_additive
/-- **Abelian fourth-energy identity (energy form)**: for finite subsets `A, B` of a finite
additive commutative group `H`, `∑ h : H, addDiffCount A B h ^ 2 = E[A, B]`. -/]
theorem sum_sq_mulDiffCount_eq_mulEnergy (A B : Finset H) :
    ∑ h : H, mulDiffCount A B h ^ 2 = Eₘ[A, B] := by
  rw [show ∑ h : H, mulDiffCount A B h ^ 2 = ∑ h : H, mulProdCount A (B.image (·⁻¹)) h ^ 2 from
    sum_congr rfl fun h _ ↦ by rw [mulProdCount_image_inv_right],
    sum_sq_mulProdCount_eq_mulEnergy, mulEnergy_image_inv_right]

/-- **Abelian fourth-energy identity**: for finite subsets `A, B` of a finite commutative group
`H`, `∑ h : H, mulDiffCount A B h ^ 2 = ∑ h : H, mulProdCount A B h ^ 2`. -/
@[to_additive
/-- **Abelian fourth-energy identity**: for finite subsets `A, B` of a finite additive
commutative group `H`, `∑ h : H, addDiffCount A B h ^ 2 = ∑ h : H, addSumCount A B h ^ 2`. -/]
theorem sum_sq_mulDiffCount_eq_sum_sq_mulProdCount (A B : Finset H) :
    ∑ h : H, mulDiffCount A B h ^ 2 = ∑ h : H, mulProdCount A B h ^ 2 := by
  rw [sum_sq_mulDiffCount_eq_mulEnergy, sum_sq_mulProdCount_eq_mulEnergy]

end FourthEnergy

section ConstEquiv

variable {H : Type*} [CommGroup H] [Finite H] [DecidableEq H]

/-- In a finite commutative group `H`, `mulDiffCount A B` takes the constant value `c` everywhere
if and only if `mulProdCount A B` takes the constant value `c` everywhere. -/
@[to_additive
/-- In a finite additive commutative group `H`, `addDiffCount A B` takes the constant value `c`
everywhere if and only if `addSumCount A B` takes the constant value `c` everywhere. -/]
theorem forall_mulDiffCount_eq_iff_forall_mulProdCount_eq (A B : Finset H) (c : ℕ) :
    (∀ h : H, mulDiffCount A B h = c) ↔ (∀ h : H, mulProdCount A B h = c) := by
  cases nonempty_fintype H
  refine ⟨fun hdiff ↦ forall_eq_const_of_sum_eq_of_sum_sq_eq (mulProdCount A B) c
      (by rw [sum_mulProdCount, ← sum_mulDiffCount A B]; simp [hdiff])
      (by rw [← sum_sq_mulDiffCount_eq_sum_sq_mulProdCount]; simp [hdiff]),
    fun hprod ↦ forall_eq_const_of_sum_eq_of_sum_sq_eq (mulDiffCount A B) c
      (by rw [sum_mulDiffCount, ← sum_mulProdCount A B]; simp [hprod])
      (by rw [sum_sq_mulDiffCount_eq_sum_sq_mulProdCount]; simp [hprod])⟩

end ConstEquiv

end Finset

/-! ### 2. Coset Decompositions in `GeneralizedDihedral` and Index-$2$ Extensions -/

namespace Combinatorics.DifferenceSet

open _root_.Finset

section ExtCosetUnion

/-- Given `ι : H →* G`, `g₀ : G`, and `A, B : Finset H`, the coset union `ι(A) ∪ ι(B) * g₀ ⊆ G`. -/
@[expose]
def extCosetUnion {H G : Type*} [Group H] [Group G] [DecidableEq G] (ι : H →* G) (g₀ : G)
    (A B : Finset H) : Finset G := A.image ι ∪ B.image fun b ↦ ι b * g₀

lemma extCosetUnion_def {H G : Type*} [Group H] [Group G] [DecidableEq G] (ι : H →* G)
    (g₀ : G) (A B : Finset H) :
    extCosetUnion ι g₀ A B = A.image ι ∪ B.image fun b ↦ ι b * g₀ := rfl

private lemma mul_right_injective_comp {H G : Type*} [Group H] [Group G]
    (ι : H →* G) (hι : Function.Injective ι) (g₀ : G) :
    Function.Injective (fun b : H ↦ ι b * g₀) := fun _ _ h ↦ hι (mul_right_cancel h)

section GroupProps

variable {H G : Type*} [Group H] [Group G] [DecidableEq G]

lemma mem_extCosetUnion_apply {ι : H →* G} (hι : Function.Injective ι) {g₀ : G}
    (hg₀ : ∀ h : H, ι h ≠ g₀) {A B : Finset H} {h : H} :
    ι h ∈ extCosetUnion ι g₀ A B ↔ h ∈ A := by
  simp only [extCosetUnion_def, mem_union, mem_image, hι.eq_iff, exists_eq_right]
  exact ⟨fun hmem ↦ hmem.elim id fun ⟨b, _, hb⟩ ↦
    absurd (by rw [map_mul, map_inv, ← hb, inv_mul_cancel_left]) (hg₀ (b⁻¹ * h)), Or.inl⟩

lemma mem_extCosetUnion_apply_mul {ι : H →* G} (hι : Function.Injective ι) {g₀ : G}
    (hg₀ : ∀ h : H, ι h ≠ g₀) {A B : Finset H} {h : H} :
    ι h * g₀ ∈ extCosetUnion ι g₀ A B ↔ h ∈ B := by
  simp only [extCosetUnion_def, mem_union, mem_image,
    (mul_right_injective_comp ι hι g₀).eq_iff, exists_eq_right]
  exact ⟨fun hmem ↦ hmem.elim (fun ⟨a, _, ha⟩ ↦
    absurd (by rw [map_mul, map_inv, ha, inv_mul_cancel_left]) (hg₀ (h⁻¹ * a))) id, Or.inr⟩

lemma disjoint_image_extCoset {ι : H →* G} {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (A B : Finset H) : Disjoint (A.image ι) (B.image fun b ↦ ι b * g₀) := by
  rw [disjoint_left]
  rintro _ hx hy
  rcases mem_image.mp hx with ⟨a, _, rfl⟩; rcases mem_image.mp hy with ⟨b, _, hb⟩
  exact hg₀ (b⁻¹ * a) (by rw [map_mul, map_inv, ← hb, inv_mul_cancel_left])

@[grind =]
lemma card_extCosetUnion {ι : H →* G} (hι : Function.Injective ι) {g₀ : G}
    (hg₀ : ∀ h : H, ι h ≠ g₀) (A B : Finset H) :
    (extCosetUnion ι g₀ A B).card = A.card + B.card := by
  rw [extCosetUnion_def, card_union_of_disjoint (disjoint_image_extCoset hg₀ A B),
    card_image_of_injective A hι,
    card_image_of_injective B (mul_right_injective_comp ι hι g₀)]

end GroupProps

section IndexTwoCover

variable {H G : Type*} [Group H] [Group G]

/-- If `ι : H →* G` and `g₀ ∈ G \ ι(H)` satisfy `G = ι(H) ∪ ι(H) g₀`, then `g₀ ^ 2 ∈ ι(H)`. -/
lemma exists_sq_eq_of_index_two_cover (ι : H →* G) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ x : G, (∃ h : H, x = ι h) ∨ (∃ h : H, x = ι h * g₀)) : ∃ h₀ : H, g₀ * g₀ = ι h₀ :=
  (hcover (g₀ * g₀)).elim id fun ⟨h₀, hh₀⟩ ↦ absurd (mul_right_cancel hh₀).symm (hg₀ h₀)

/-- If `ι : H →* G` and `g₀ ∈ G \ ι(H)` satisfy `G = ι(H) ∪ ι(H) g₀`, then `ι.range` has
index `2` in `G`. -/
lemma index_eq_two_of_coset_cover (ι : H →* G) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ x : G, (∃ h : H, x = ι h) ∨ (∃ h : H, x = ι h * g₀)) : ι.range.index = 2 := by
  obtain ⟨h₀, hsq⟩ := exists_sq_eq_of_index_two_cover ι hg₀ hcover
  rw [Subgroup.index_eq_two_iff]
  refine ⟨g₀, fun b ↦ ?_⟩
  rcases hcover b with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inr ⟨⟨h, rfl⟩, fun ⟨h', hh'⟩ ↦
      hg₀ (h⁻¹ * h') (by rw [map_mul, map_inv, hh', inv_mul_cancel_left])⟩
  · exact Or.inl ⟨⟨h * h₀, by rw [map_mul, ← hsq, mul_assoc]⟩, fun ⟨h', hh'⟩ ↦
      hg₀ (h⁻¹ * h') (by rw [map_mul, map_inv, hh', inv_mul_cancel_left])⟩

/-- For finite `H` and `G`, an injective homomorphism `ι : H →* G` with a coset cover by `g₀`
forces `Fintype.card G = 2 * Fintype.card H`. -/
lemma card_eq_two_mul_of_index_two_cover [Fintype H] [Fintype G] (ι : H →* G)
    (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ x : G, (∃ h : H, x = ι h) ∨ (∃ h : H, x = ι h * g₀)) :
    Fintype.card G = 2 * Fintype.card H := by
  classical
  have hbij : Function.Bijective ι.rangeRestrict :=
    ⟨ι.rangeRestrict_injective_iff.mpr hι, ι.rangeRestrict_surjective⟩
  have hlag := Subgroup.index_mul_card ι.range
  rw [index_eq_two_of_coset_cover ι hg₀ hcover, ← Nat.card_congr (Equiv.ofBijective _ hbij),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
  exact hlag.symm

/-- Given `ι : H →* G` whose range has index `2`, there exists `g₀ ∈ G \ ι(H)` covering
`G = ι(H) ∪ ι(H) g₀`. -/
lemma exists_cosetRep_of_range_index_eq_two (ι : H →* G) (hidx : ι.range.index = 2) :
    ∃ g₀ : G, (∀ h : H, ι h ≠ g₀) ∧
      (∀ x : G, (∃ h : H, x = ι h) ∨ (∃ h : H, x = ι h * g₀)) := by
  obtain ⟨a, ha_not, ha_cov⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hidx
  refine ⟨a⁻¹, fun h hh ↦ ha_not (inv_inv a ▸ hh ▸ Subgroup.inv_mem _ ⟨h, rfl⟩), fun x ↦ ?_⟩
  exact (ha_cov x).elim (fun ⟨h, hh⟩ ↦ Or.inr ⟨h, by rw [hh, mul_inv_cancel_right]⟩)
    (fun ⟨h, hh⟩ ↦ Or.inl ⟨h, hh.symm⟩)

end IndexTwoCover

section CosetDiffCount

private lemma mulDiffCount_union_four {G : Type*} [Group G] [DecidableEq G]
    {X Y : Finset G} (hXY : Disjoint X Y) (g : G) :
    mulDiffCount (X ∪ Y) (X ∪ Y) g =
      mulDiffCount X X g + mulDiffCount Y Y g + mulDiffCount X Y g + mulDiffCount Y X g := by
  have hprod : (X ∪ Y) ×ˢ (X ∪ Y) = ((X ×ˢ X) ∪ (Y ×ˢ Y)) ∪ ((X ×ˢ Y) ∪ (Y ×ˢ X)) := by
    ext ⟨a, b⟩; simp only [mem_product, mem_union]; tauto
  have h1 : Disjoint (X ×ˢ X) (Y ×ˢ Y) := disjoint_product.mpr (Or.inl hXY)
  have h2 : Disjoint (X ×ˢ Y) (Y ×ˢ X) := disjoint_product.mpr (Or.inl hXY)
  have h3 : Disjoint ((X ×ˢ X) ∪ (Y ×ˢ Y)) ((X ×ˢ Y) ∪ (Y ×ˢ X)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨disjoint_product.mpr (Or.inr hXY), disjoint_product.mpr (Or.inl hXY)⟩,
      disjoint_union_right.mpr ⟨disjoint_product.mpr (Or.inl hXY.symm),
        disjoint_product.mpr (Or.inr hXY.symm)⟩⟩
  rw [mulDiffCount_def, hprod, filter_union, card_union_of_disjoint (disjoint_filter_filter h3),
    filter_union, card_union_of_disjoint (disjoint_filter_filter h1),
    filter_union, card_union_of_disjoint (disjoint_filter_filter h2), ← add_assoc]
  rfl

private lemma card_filter_image_product {H G : Type*} [DecidableEq G]
    (A B : Finset H) (f₁ f₂ : H → G) (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (P : G → G → Prop)
    [DecidablePred (fun p : G × G ↦ P p.1 p.2)]
    [DecidablePred (fun p : H × H ↦ P (f₁ p.1) (f₂ p.2))] :
    #(((A.image f₁) ×ˢ (B.image f₂)).filter fun p ↦ P p.1 p.2) =
      #((A ×ˢ B).filter fun p ↦ P (f₁ p.1) (f₂ p.2)) := by
  classical
  refine (card_bij (fun p _ ↦ (f₁ p.1, f₂ p.2))
    (fun ⟨a, b⟩ hp ↦ mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1,
        mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (hf₁ (Prod.mk.inj h).1) (hf₂ (Prod.mk.inj h).2))
    fun ⟨_, _⟩ hp ↦ ?_).symm
  rw [mem_filter, mem_product, mem_image, mem_image] at hp
  rcases hp.1.1 with ⟨a, ha, rfl⟩; rcases hp.1.2 with ⟨b, hb, rfl⟩
  exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hp.2⟩, rfl⟩

/-- Difference multiplicity of `ι z` inside `extCosetUnion ι g₀ A B` in an arbitrary group `G`
with subgroup embedding `ι : H →* G` and `g₀ ∉ ι(H)` decomposes as
`mulDiffCount A A z + mulDiffCount B B z`. -/
theorem mulDiffCount_extCosetUnion_apply {H G : Type*} [Group H] [Group G]
    [DecidableEq H] [DecidableEq G] (ι : H →* G) (hι : Function.Injective ι)
    {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀) (A B : Finset H) (z : H) :
    mulDiffCount (extCosetUnion ι g₀ A B) (extCosetUnion ι g₀ A B) (ι z) =
      mulDiffCount A A z + mulDiffCount B B z := by
  classical
  have hinjB := mul_right_injective_comp ι hι g₀
  rw [extCosetUnion_def, mulDiffCount_union_four (disjoint_image_extCoset hg₀ A B)]
  have hAA : mulDiffCount (A.image ι) (A.image ι) (ι z) = mulDiffCount A A z := by
    rw [mulDiffCount_def, mulDiffCount_def,
      card_filter_image_product A A ι ι hι hι (fun x y ↦ x * y⁻¹ = ι z)]
    congr 1; ext ⟨a₁, a₂⟩; simp only [mem_filter, mem_product, ← map_inv, ← map_mul, hι.eq_iff]
  have hBB : mulDiffCount (B.image fun b ↦ ι b * g₀) (B.image fun b ↦ ι b * g₀) (ι z) =
      mulDiffCount B B z := by
    rw [mulDiffCount_def, mulDiffCount_def,
      card_filter_image_product B B (fun b ↦ ι b * g₀) (fun b ↦ ι b * g₀) hinjB hinjB
        (fun x y ↦ x * y⁻¹ = ι z)]
    congr 1; ext ⟨b₁, b₂⟩
    simp only [mem_filter, mem_product, and_congr_right_iff, mul_inv_rev]; intro _
    rw [mul_assoc (ι b₁) g₀ _, ← mul_assoc g₀ g₀⁻¹ _, mul_inv_cancel, one_mul,
      ← map_inv, ← map_mul, hι.eq_iff]
  have hAB : mulDiffCount (A.image ι) (B.image fun b ↦ ι b * g₀) (ι z) = 0 := by
    rw [mulDiffCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨_, _⟩ hxy heq; rw [mem_product, mem_image, mem_image] at hxy
    rcases hxy.1 with ⟨a, _, rfl⟩; rcases hxy.2 with ⟨b, _, rfl⟩
    have h' : g₀⁻¹ * (ι b)⁻¹ = (ι a)⁻¹ * ι z :=
      eq_inv_mul_of_mul_eq (by simpa [mul_inv_rev, mul_assoc] using heq)
    have h2 : g₀⁻¹ = (ι a)⁻¹ * ι z * ι b := by simpa [inv_inv] using eq_mul_inv_of_mul_eq h'
    exact hg₀ (b⁻¹ * (z⁻¹ * a))
      (by simpa [map_mul, map_inv, mul_inv_rev, mul_assoc] using (congrArg (·⁻¹) h2).symm)
  have hBA : mulDiffCount (B.image fun b ↦ ι b * g₀) (A.image ι) (ι z) = 0 := by
    rw [mulDiffCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨_, _⟩ hxy heq; rw [mem_product, mem_image, mem_image] at hxy
    rcases hxy.1 with ⟨b, _, rfl⟩; rcases hxy.2 with ⟨a, _, rfl⟩
    have h2 : g₀ * (ι a)⁻¹ = (ι b)⁻¹ * ι z :=
      eq_inv_mul_of_mul_eq (by simpa [mul_assoc] using heq)
    exact hg₀ (b⁻¹ * z * a)
      (by simpa [map_mul, map_inv, inv_inv] using (eq_mul_inv_of_mul_eq h2).symm)
  rw [hAA, hBB, hAB, hBA, add_zero, add_zero]

/-- Difference multiplicity of `ι w * g₀` inside `extCosetUnion ι g₀ A B` in a group `G` where
`ι.range` is normalized by `g₀` via `σ : H ≃* H` (`g₀ * ι h = ι (σ h) * g₀`) and
`g₀ * g₀ = ι h₀`. -/
theorem mulDiffCount_extCosetUnion_apply_mul_of_conj {H G : Type*} [Group H] [Group G]
    [DecidableEq H] [DecidableEq G] (ι : H →* G) (hι : Function.Injective ι)
    {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀) {h₀ : H} (hsq : g₀ * g₀ = ι h₀)
    (σ : H ≃* H) (hconj : ∀ h : H, g₀ * ι h = ι (σ h) * g₀) (A B : Finset H) (w : H) :
    mulDiffCount (extCosetUnion ι g₀ A B) (extCosetUnion ι g₀ A B) (ι w * g₀) =
      mulDiffCount A (B.map σ.symm.toEmbedding) (w * h₀) +
        mulDiffCount B (A.map σ.toEmbedding) w := by
  classical
  have hinjB := mul_right_injective_comp ι hι g₀
  rw [extCosetUnion_def, mulDiffCount_union_four (disjoint_image_extCoset hg₀ A B)]
  have hAA : mulDiffCount (A.image ι) (A.image ι) (ι w * g₀) = 0 := by
    rw [mulDiffCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨_, _⟩ hxy heq; rw [mem_product, mem_image, mem_image] at hxy
    rcases hxy.1 with ⟨a₁, _, rfl⟩; rcases hxy.2 with ⟨a₂, _, rfl⟩
    exact hg₀ (w⁻¹ * (a₁ * a₂⁻¹))
      (by simpa [map_mul, map_inv] using (eq_inv_mul_of_mul_eq heq.symm).symm)
  have hBB :
      mulDiffCount (B.image fun b ↦ ι b * g₀) (B.image fun b ↦ ι b * g₀) (ι w * g₀) = 0 := by
    rw [mulDiffCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨_, _⟩ hxy heq; rw [mem_product, mem_image, mem_image] at hxy
    rcases hxy.1 with ⟨b₁, _, rfl⟩; rcases hxy.2 with ⟨b₂, _, rfl⟩
    have h1 : ι b₁ * (ι b₂)⁻¹ = ι w * g₀ := by
      simpa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using heq
    exact hg₀ (w⁻¹ * (b₁ * b₂⁻¹))
      (by simpa [map_mul, map_inv] using (eq_inv_mul_of_mul_eq h1.symm).symm)
  have hginv : g₀⁻¹ = ι h₀⁻¹ * g₀ := by
    apply mul_left_cancel (a := g₀)
    have hcomm : g₀ * ι h₀ = ι h₀ * g₀ := by rw [← hsq, mul_assoc, hsq]
    have hcomm_inv : g₀ * (ι h₀)⁻¹ = (ι h₀)⁻¹ * g₀ := by
      calc
        g₀ * (ι h₀)⁻¹ = (ι h₀)⁻¹ * (ι h₀ * g₀) * (ι h₀)⁻¹ := by simp
        _ = (ι h₀)⁻¹ * (g₀ * ι h₀) * (ι h₀)⁻¹ := by rw [hcomm]
        _ = (ι h₀)⁻¹ * g₀ := by simp [mul_assoc]
    rw [mul_inv_cancel, ← mul_assoc, map_inv, hcomm_inv, mul_assoc, hsq, inv_mul_cancel]
  have hconj_symm : ∀ x : H, g₀⁻¹ * ι x = ι (σ.symm x) * g₀⁻¹ := fun x ↦ by
    have hc := hconj (σ.symm x); rw [σ.apply_symm_apply] at hc
    calc
      g₀⁻¹ * ι x = g₀⁻¹ * (ι x * g₀ * g₀⁻¹) := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = g₀⁻¹ * (g₀ * ι (σ.symm x) * g₀⁻¹) := by rw [hc]
      _ = ι (σ.symm x) * g₀⁻¹ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hprodAB : ∀ a b : H, ι a * (ι b * g₀)⁻¹ = ι (a * (σ.symm b)⁻¹ * h₀⁻¹) * g₀ :=
    fun a b ↦ by
      rw [mul_inv_rev, ← map_inv, hconj_symm b⁻¹, map_inv, hginv]; simp only [map_mul, mul_assoc]
  have hAB : mulDiffCount (A.image ι) (B.image fun b ↦ ι b * g₀) (ι w * g₀) =
      mulDiffCount A (B.map σ.symm.toEmbedding) (w * h₀) := by
    rw [mulDiffCount_def, card_filter_image_product A B ι (fun b ↦ ι b * g₀) hι hinjB
      (fun x y ↦ x * y⁻¹ = ι w * g₀), mulDiffCount_def]
    refine card_bij (fun p _ ↦ (p.1, σ.symm p.2))
      (fun ⟨a, b⟩ hp ↦ mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
          mem_map_of_mem _ (mem_product.mp (mem_filter.mp hp).1).2⟩, by
          have heq := hι (mul_right_cancel ((hprodAB a b).symm.trans (mem_filter.mp hp).2))
          dsimp; simpa [inv_inv] using eq_mul_inv_of_mul_eq heq⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1 (σ.symm.injective (Prod.mk.inj h).2))
      fun ⟨a, _⟩ hp ↦ ?_
    rw [mem_filter, mem_product, mem_map] at hp; rcases hp.1.2 with ⟨b, hb, rfl⟩
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, hb⟩, ?_⟩, rfl⟩
    have hw : a * (σ.symm b)⁻¹ * h₀⁻¹ = w := mul_inv_eq_of_eq_mul hp.2
    rw [hprodAB a b, hw]
  have hprodBA : ∀ b a : H, (ι b * g₀) * (ι a)⁻¹ = ι (b * (σ a)⁻¹) * g₀ := fun b a ↦ by
    rw [mul_assoc, ← map_inv, hconj a⁻¹, map_inv, ← mul_assoc, ← map_mul]
  have hBA : mulDiffCount (B.image fun b ↦ ι b * g₀) (A.image ι) (ι w * g₀) =
      mulDiffCount B (A.map σ.toEmbedding) w := by
    rw [mulDiffCount_def, card_filter_image_product B A (fun b ↦ ι b * g₀) ι hinjB hι
      (fun x y ↦ x * y⁻¹ = ι w * g₀), mulDiffCount_def]
    refine card_bij (fun p _ ↦ (p.1, σ p.2))
      (fun ⟨b, a⟩ hp ↦ mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
          mem_map_of_mem _ (mem_product.mp (mem_filter.mp hp).1).2⟩,
          hι (mul_right_cancel ((hprodBA b a).symm.trans (mem_filter.mp hp).2))⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1 (σ.injective (Prod.mk.inj h).2))
      fun ⟨b, _⟩ hp ↦ ?_
    rw [mem_filter, mem_product, mem_map] at hp; rcases hp.1.2 with ⟨a, ha, rfl⟩
    exact ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, ha⟩,
      by dsimp at hp; rw [hprodBA b a, hp.2]⟩, rfl⟩
  rw [hAA, hBB, hAB, hBA, add_zero, zero_add]

/-- In a commutative group `G` containing `H` via `ι : H →* G` with `g₀ ∉ ι(H)` and
`g₀ * g₀ = ι h₀`, the difference multiplicity of `ι w * g₀` inside `extCosetUnion ι g₀ A B`
equals `mulDiffCount A B (w * h₀) + mulDiffCount B A w`. -/
theorem mulDiffCount_extCosetUnion_apply_mul {H G : Type*} [Group H] [CommGroup G]
    [DecidableEq H] [DecidableEq G] (ι : H →* G) (hι : Function.Injective ι)
    {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀) {h₀ : H} (hsq : g₀ * g₀ = ι h₀)
    (A B : Finset H) (w : H) :
    mulDiffCount (extCosetUnion ι g₀ A B) (extCosetUnion ι g₀ A B) (ι w * g₀) =
      mulDiffCount A B (w * h₀) + mulDiffCount B A w := by
  have h := mulDiffCount_extCosetUnion_apply_mul_of_conj ι hι hg₀ hsq (MulEquiv.refl H)
    (fun x ↦ mul_comm g₀ (ι x)) A B w
  have hmap₁ : B.map (MulEquiv.refl H).symm.toEmbedding = B := by ext x; simp
  have hmap₂ : A.map (MulEquiv.refl H).toEmbedding = A := by ext x; simp
  rwa [hmap₁, hmap₂] at h

end CosetDiffCount

end ExtCosetUnion

end Combinatorics.DifferenceSet

namespace GeneralizedDihedral

open _root_.GeneralizedDihedral _root_.Finset PaperLib.Finset PaperLib.Combinatorics.DifferenceSet

section CosetUnion

variable {H : Type*} [CommGroup H] [DecidableEq H]

/-- Subset of `GeneralizedDihedral H` assembled from rotation part `A` and reflection part `B`:
`A.image rot ∪ B.image refl`. -/
@[expose]
def cosetUnion (A B : Finset H) : Finset (GeneralizedDihedral H) := A.image rot ∪ B.image refl

lemma cosetUnion_def (A B : Finset H) : cosetUnion A B = A.image rot ∪ B.image refl := rfl

lemma cosetUnion_eq_extCosetUnion (A B : Finset H) :
    cosetUnion A B = extCosetUnion SemidirectProduct.inl (refl (1 : H)) A B := by
  have hrefl_fn : (refl : H → GeneralizedDihedral H) =
      fun b ↦ SemidirectProduct.inl b * (refl (1 : H) : GeneralizedDihedral H) :=
    funext fun b ↦ by rw [← rot_def, rot_mul_refl, mul_one]
  rw [cosetUnion_def, extCosetUnion_def, ← hrefl_fn]; rfl

@[simp, grind =]
lemma mem_cosetUnion_rot {A B : Finset H} {h : H} : rot h ∈ cosetUnion A B ↔ h ∈ A := by
  rw [cosetUnion_eq_extCosetUnion, rot_def]
  exact mem_extCosetUnion_apply rot_injective (fun a ↦ rot_ne_refl a 1)

@[simp, grind =]
lemma mem_cosetUnion_refl {A B : Finset H} {h : H} : refl h ∈ cosetUnion A B ↔ h ∈ B := by
  have hrefl :
      refl h = SemidirectProduct.inl h * (refl (1 : H) : GeneralizedDihedral H) := by
    rw [← rot_def, rot_mul_refl, mul_one]
  rw [cosetUnion_eq_extCosetUnion, hrefl]
  exact mem_extCosetUnion_apply_mul rot_injective (fun a ↦ rot_ne_refl a 1)

lemma mem_cosetUnion_iff {A B : Finset H} {x : GeneralizedDihedral H} :
    x ∈ cosetUnion A B ↔ (∃ a ∈ A, x = rot a) ∨ (∃ b ∈ B, x = refl b) := by
  simp only [cosetUnion_def, mem_union, mem_image, eq_comm]

lemma disjoint_image_rot_image_refl (A B : Finset H) :
    Disjoint (A.image rot) (B.image refl) := by
  rw [disjoint_left]
  rintro _ hx hy
  rcases mem_image.mp hx with ⟨a, _, rfl⟩; rcases mem_image.mp hy with ⟨b, _, hb⟩
  exact rot_ne_refl a b hb.symm

@[simp, grind =]
lemma card_cosetUnion (A B : Finset H) : (cosetUnion A B).card = A.card + B.card := by
  rw [cosetUnion_def, card_union_of_disjoint (disjoint_image_rot_image_refl A B),
    card_image_of_injective A rot_injective,
    card_image_of_injective B refl_injective]

/-- `cosetUnion A B` is inverse-closed in `GeneralizedDihedral H` iff `A` is inverse-closed
in `H` (since every reflection is an involution). -/
theorem isInvClosed_cosetUnion_iff (A B : Finset H) :
    (cosetUnion A B).IsInvClosed ↔ A.IsInvClosed := by
  rw [isInvClosed_iff, isInvClosed_iff]
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ ?_⟩
  · have hinv := h (mem_cosetUnion_rot.mpr ha); rwa [rot_inv, mem_cosetUnion_rot] at hinv
  · rcases eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [rot_inv, mem_cosetUnion_rot]; exact h (mem_cosetUnion_rot.mp hx)
    · rwa [inv_refl]

private lemma map_invAut_eq_image_inv (S : Finset H) :
    S.map (invAut H).toEmbedding = S.image (·⁻¹) := by
  ext x; rw [mem_map, mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Iff.rfl

private lemma map_invAut_symm_eq_image_inv (S : Finset H) :
    S.map (invAut H).symm.toEmbedding = S.image (·⁻¹) := by
  have hsymm : (invAut H).symm = invAut H := by ext y; rfl
  rw [hsymm, map_invAut_eq_image_inv]

/-- Difference multiplicity of `rot z` inside `cosetUnion A B` decomposes as
`mulDiffCount A A z + mulDiffCount B B z`. -/
theorem mulDiffCount_cosetUnion_rot (A B : Finset H) (z : H) :
    mulDiffCount (cosetUnion A B) (cosetUnion A B) (rot z) =
      mulDiffCount A A z + mulDiffCount B B z := by
  rw [cosetUnion_eq_extCosetUnion, rot_def]
  exact mulDiffCount_extCosetUnion_apply SemidirectProduct.inl rot_injective
    (fun a ↦ rot_ne_refl a 1) A B z

/-- Difference multiplicity of `refl w` inside `cosetUnion A B` equals
`2 * mulProdCount A B w`. -/
theorem mulDiffCount_cosetUnion_refl (A B : Finset H) (w : H) :
    mulDiffCount (cosetUnion A B) (cosetUnion A B) (refl w) =
      2 * mulProdCount A B w := by
  have hrefl :
      refl w = SemidirectProduct.inl w * (refl (1 : H) : GeneralizedDihedral H) := by
    rw [← rot_def, rot_mul_refl, mul_one]
  have hsq :
      (refl (1 : H) : GeneralizedDihedral H) * refl (1 : H) = SemidirectProduct.inl (1 : H) := by
    rw [refl_mul_refl, inv_one, mul_one, rot_def]
  have hconj : ∀ h : H, refl (1 : H) * SemidirectProduct.inl h =
      SemidirectProduct.inl (invAut H h) * (refl (1 : H) : GeneralizedDihedral H) :=
    fun h ↦ by
      rw [← rot_def, ← rot_def, refl_mul_rot, rot_mul_refl, one_mul, mul_one, invAut_apply]
  rw [cosetUnion_eq_extCosetUnion, hrefl,
    mulDiffCount_extCosetUnion_apply_mul_of_conj SemidirectProduct.inl rot_injective
      (fun a ↦ rot_ne_refl a 1) hsq (invAut H) hconj A B w, mul_one,
    map_invAut_symm_eq_image_inv, map_invAut_eq_image_inv,
    mulDiffCount_image_inv_right, mulDiffCount_image_inv_right,
    mulProdCount_comm B A w]
  omega

end CosetUnion

section Parts

variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]

/-- Rotation part `{h : H | rot h ∈ D}` of a finite subset `D ⊆ GeneralizedDihedral H`. -/
@[expose]
def rotPart (D : Finset (GeneralizedDihedral H)) : Finset H :=
  univ.filter fun h : H ↦ rot h ∈ D

/-- Reflection part `{h : H | refl h ∈ D}` of a finite subset `D ⊆ GeneralizedDihedral H`. -/
@[expose]
def reflPart (D : Finset (GeneralizedDihedral H)) : Finset H :=
  univ.filter fun h : H ↦ refl h ∈ D

lemma rotPart_def (D : Finset (GeneralizedDihedral H)) :
    rotPart D = univ.filter fun h : H ↦ rot h ∈ D := rfl

lemma reflPart_def (D : Finset (GeneralizedDihedral H)) :
    reflPart D = univ.filter fun h : H ↦ refl h ∈ D := rfl

@[simp, grind =]
lemma mem_rotPart_iff {D : Finset (GeneralizedDihedral H)} {h : H} :
    h ∈ rotPart D ↔ rot h ∈ D := by simp [rotPart_def]

@[simp, grind =]
lemma mem_reflPart_iff {D : Finset (GeneralizedDihedral H)} {h : H} :
    h ∈ reflPart D ↔ refl h ∈ D := by simp [reflPart_def]

@[simp]
lemma cosetUnion_rotPart_reflPart (D : Finset (GeneralizedDihedral H)) :
    cosetUnion (rotPart D) (reflPart D) = D := by
  ext x; rcases eq_rot_or_refl x with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp

@[simp]
lemma rotPart_cosetUnion (A B : Finset H) : rotPart (cosetUnion A B) = A := by ext h; simp

@[simp]
lemma reflPart_cosetUnion (A B : Finset H) : reflPart (cosetUnion A B) = B := by ext h; simp

lemma card_rotPart_add_card_reflPart (D : Finset (GeneralizedDihedral H)) :
    (rotPart D).card + (reflPart D).card = D.card := by
  rw [← card_cosetUnion, cosetUnion_rotPart_reflPart]

end Parts

/-! ### 3. Dillon's Dihedral Trick -/

section DillonTrick

/-- Subset of `G` obtained from `D ⊆ GeneralizedDihedral H` by replacing the reflection
generator `refl 1` with a coset representative `g₀ ∈ G \ ι(H)`:
`dillonTransferredSet ι g₀ D = extCosetUnion ι g₀ (rotPart D) (reflPart D)`. -/
@[expose]
def dillonTransferredSet {H G : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [Group G] [DecidableEq G] (ι : H →* G) (g₀ : G)
    (D : Finset (GeneralizedDihedral H)) : Finset G :=
  extCosetUnion ι g₀ (rotPart D) (reflPart D)

lemma dillonTransferredSet_def {H G : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [Group G] [DecidableEq G] (ι : H →* G) (g₀ : G)
    (D : Finset (GeneralizedDihedral H)) :
    dillonTransferredSet ι g₀ D = extCosetUnion ι g₀ (rotPart D) (reflPart D) := rfl

@[simp, grind =]
lemma dillonTransferredSet_cosetUnion {H G : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [Group G] [DecidableEq G] (ι : H →* G) (g₀ : G) (A B : Finset H) :
    dillonTransferredSet ι g₀ (cosetUnion A B) = extCosetUnion ι g₀ A B := by
  simp [dillonTransferredSet_def]

/-- **Dillon's Dihedral Trick (coset-union form)**: if `cosetUnion A B` is a
`(v, k, l)`-difference set in `GeneralizedDihedral H`, then `extCosetUnion ι g₀ A B` is a
`(v, k, l)`-difference set in any finite abelian group `G` containing `H` via `ι : H ↪ G` as a
subgroup of index `2` with coset representative `g₀`. -/
theorem dillon_dihedral_trick {H G : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ x : G, (∃ h : H, x = ι h) ∨ (∃ h : H, x = ι h * g₀))
    {A B : Finset H} {v k l : ℕ} (hD : (cosetUnion A B).IsMulDifferenceSet v k l) :
    (extCosetUnion ι g₀ A B).IsMulDifferenceSet v k l := by
  obtain ⟨hv, hk, hdiff⟩ := hD
  have hv' : Fintype.card G = v := by
    rw [card_eq_two_mul_of_index_two_cover ι hι hg₀ hcover, ← card_eq_two_mul, hv]
  have hk' : #(extCosetUnion ι g₀ A B) = k := by
    rw [card_extCosetUnion hι hg₀, ← card_cosetUnion A B, hk]
  have hprod_const : ∀ w : H, 2 * mulProdCount A B w = l := fun w ↦ by
    simpa [mulDiffCount_cosetUnion_refl] using
      hdiff (refl w) (by rw [← rot_one]; exact refl_ne_rot w 1)
  have hdiffAB : ∀ w : H, mulDiffCount A B w = mulProdCount A B 1 :=
    (forall_mulDiffCount_eq_iff_forall_mulProdCount_eq A B (mulProdCount A B 1)).mpr fun w ↦ by
      have h1 := hprod_const w; have h2 := hprod_const 1; omega
  obtain ⟨h₀, hsq⟩ := exists_sq_eq_of_index_two_cover ι hg₀ hcover
  refine ⟨hv', hk', fun x hx ↦ ?_⟩
  rcases hcover x with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · rw [mulDiffCount_extCosetUnion_apply ι hι hg₀]
    simpa [mulDiffCount_cosetUnion_rot] using
      hdiff (rot z) (by rw [← rot_one, ne_eq, rot_inj]; exact fun h1 ↦ hx (by simp [h1]))
  · rw [mulDiffCount_extCosetUnion_apply_mul ι hι hg₀ hsq, ← mulDiffCount_inv_comm A B w,
      hdiffAB (w * h₀), hdiffAB w⁻¹]
    have h1 := hprod_const 1; omega

/-- **Dillon's Dihedral Trick** for an arbitrary difference set `D ⊆ GeneralizedDihedral H` and
explicit coset representative `g₀ ∈ G \ ι(H)`. -/
theorem isMulDifferenceSet_dillonTransferredSet {H G : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ x : G, (∃ h : H, x = ι h) ∨ (∃ h : H, x = ι h * g₀))
    {D : Finset (GeneralizedDihedral H)} {v k l : ℕ} (hD : D.IsMulDifferenceSet v k l) :
    (dillonTransferredSet ι g₀ D).IsMulDifferenceSet v k l := by
  rw [dillonTransferredSet_def]
  exact dillon_dihedral_trick ι hι hg₀ hcover (by rwa [cosetUnion_rotPart_reflPart])

/-- **Dillon's Dihedral Trick** (range-index-$2$ form): if `GeneralizedDihedral H` contains a
`(v, k, l)`-difference set, then every finite abelian group `G` receiving an injective homomorphism
`ι : H →* G` whose image has index `2` also contains a `(v, k, l)`-difference set. -/
theorem exists_isMulDifferenceSet_of_range_index_eq_two {H G : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) (hidx : ι.range.index = 2)
    {D : Finset (GeneralizedDihedral H)} {v k l : ℕ} (hD : D.IsMulDifferenceSet v k l) :
    ∃ S : Finset G, S.IsMulDifferenceSet v k l := by
  obtain ⟨g₀, hg₀, hcover⟩ := exists_cosetRep_of_range_index_eq_two ι hidx
  exact ⟨dillonTransferredSet ι g₀ D,
    isMulDifferenceSet_dillonTransferredSet ι hι hg₀ hcover hD⟩

/-- **Dillon's Dihedral Trick** (subgroup form): if `GeneralizedDihedral H` contains a
`(v, k, l)`-difference set for an index-$2$ subgroup `H ≤ G` of a finite abelian group `G`, then
`G` also contains a `(v, k, l)`-difference set. -/
theorem exists_isMulDifferenceSet_of_index_two {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (H : Subgroup G) [Fintype H] [DecidableEq H] (hidx : H.index = 2)
    {D : Finset (GeneralizedDihedral H)} {v k l : ℕ} (hD : D.IsMulDifferenceSet v k l) :
    ∃ S : Finset G, S.IsMulDifferenceSet v k l :=
  exists_isMulDifferenceSet_of_range_index_eq_two H.subtype Subtype.val_injective
    ((Subgroup.range_subtype H).symm ▸ hidx) hD

end DillonTrick

/-! ### 4. Partial Converse to Dillon's Dihedral Trick -/

section DillonConverse

/-- Map `GeneralizedDihedral H → G` sending `rot h ↦ ι h` and `refl h ↦ ι h⁻¹ * g₀`. -/
@[expose]
def dillonLift {H G : Type*} [CommGroup H] [Group G] (ι : H →* G) (g₀ : G)
    (z : GeneralizedDihedral H) : G := if z.right = 1 then ι z.left else ι z.left⁻¹ * g₀

@[simp, grind =]
lemma dillonLift_rot {H G : Type*} [CommGroup H] [Group G] (ι : H →* G) (g₀ : G) (h : H) :
    dillonLift ι g₀ (rot h) = ι h := by simp [dillonLift]

@[simp, grind =]
lemma dillonLift_refl {H G : Type*} [CommGroup H] [Group G] (ι : H →* G) (g₀ : G) (h : H) :
    dillonLift ι g₀ (refl h) = ι h⁻¹ * g₀ := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  change (if (refl h).right = 1 then ι (refl h).left else ι (refl h).left⁻¹ * g₀) =
    ι h⁻¹ * g₀
  simp [hne]

lemma dillonLift_injective {H G : Type*} [CommGroup H] [Group G] (ι : H →* G)
    (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀) :
    Function.Injective (dillonLift ι g₀) := fun z₁ z₂ hz ↦ by
  rcases eq_rot_or_refl z₁ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases eq_rot_or_refl z₂ with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp only [dillonLift_rot, hι.eq_iff] at hz; rw [hz]
  · simp only [dillonLift_rot, dillonLift_refl] at hz
    exact absurd (by rw [map_mul, hz, map_inv, mul_inv_cancel_left]) (hg₀ (b * a))
  · simp only [dillonLift_refl, dillonLift_rot] at hz
    exact absurd (by rw [map_mul, ← hz, map_inv, mul_inv_cancel_left]) (hg₀ (a * b))
  · simp only [dillonLift_refl] at hz; rw [inv_injective (hι (mul_right_cancel hz))]

lemma dillonLift_surjective {H G : Type*} [CommGroup H] [Group G] (ι : H →* G) {g₀ : G}
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀)) :
    Function.Surjective (dillonLift ι g₀) := fun g ↦
  (hcover g).elim (fun ⟨h, hh⟩ ↦ ⟨rot h, by simp [hh]⟩)
    fun ⟨h, hh⟩ ↦ ⟨refl h⁻¹, by simp [hh]⟩

/-- Converse-transfer subset of `GeneralizedDihedral H` attached to `D ⊆ G` via `ι : H →* G`
and coset representative `g₀`: `dillonConverseSet ι g₀ D = {z | dillonLift ι g₀ z ∈ D}`. -/
@[expose]
def dillonConverseSet {H G : Type*} [CommGroup H] [Fintype H] [Group G] [DecidableEq G]
    (ι : H →* G) (g₀ : G) (D : Finset G) : Finset (GeneralizedDihedral H) :=
  univ.filter fun z ↦ dillonLift ι g₀ z ∈ D

lemma dillonConverseSet_def {H G : Type*} [CommGroup H] [Fintype H] [Group G] [DecidableEq G]
    (ι : H →* G) (g₀ : G) (D : Finset G) :
    dillonConverseSet ι g₀ D = univ.filter fun z ↦ dillonLift ι g₀ z ∈ D := rfl

@[simp, grind =]
lemma mem_dillonConverseSet_iff {H G : Type*} [CommGroup H] [Fintype H] [Group G]
    [DecidableEq G] (ι : H →* G) (g₀ : G) (D : Finset G) (z : GeneralizedDihedral H) :
    z ∈ dillonConverseSet ι g₀ D ↔ dillonLift ι g₀ z ∈ D := by simp [dillonConverseSet_def]

lemma dillonConverseSet_eq_cosetUnion {H G : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [Group G] [DecidableEq G] (ι : H →* G) (g₀ : G) (D : Finset G) :
    dillonConverseSet ι g₀ D = cosetUnion (univ.filter fun h : H ↦ ι h ∈ D)
      (univ.filter fun h : H ↦ ι h⁻¹ * g₀ ∈ D) := by
  ext z; rcases eq_rot_or_refl z with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp

lemma card_dillonConverseSet {H G : Type*} [CommGroup H] [Fintype H]
    [Group G] [DecidableEq G] (ι : H →* G) (hι : Function.Injective ι)
    {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀)) (D : Finset G) :
    #(dillonConverseSet ι g₀ D) = #D := by
  refine card_bij (fun z _ ↦ dillonLift ι g₀ z)
    (fun z hz ↦ (mem_dillonConverseSet_iff ι g₀ D z).mp hz)
    (fun _ _ _ _ hz ↦ dillonLift_injective ι hι hg₀ hz) fun d hd ↦ ?_
  obtain ⟨z, rfl⟩ := dillonLift_surjective ι hcover d
  exact ⟨z, (mem_dillonConverseSet_iff ι g₀ D z).mpr hd, rfl⟩

/-- If `D ⊆ G` is inverse-closed, then `dillonConverseSet ι g₀ D` is inverse-closed in
`GeneralizedDihedral H`. -/
theorem isInvClosed_dillonConverseSet_of_isInvClosed {H G : Type*} [CommGroup H] [Fintype H]
    [Group G] [DecidableEq G] (ι : H →* G) (g₀ : G) {D : Finset G} (hD : D.IsInvClosed) :
    (dillonConverseSet ι g₀ D).IsInvClosed := fun z hz ↦ by
  rcases eq_rot_or_refl z with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [rot_inv, mem_dillonConverseSet_iff, dillonLift_rot, map_inv]
    exact hD ((mem_dillonConverseSet_iff ι g₀ D (rot h)).mp hz)
  · rwa [inv_refl]

private lemma mulDiffCount_image_inv_self {H : Type*} [CommGroup H] [DecidableEq H]
    (B : Finset H) (z : H) :
    mulDiffCount (B.image (·⁻¹)) (B.image (·⁻¹)) z = mulDiffCount B B z := by
  have hz : z = invAut H z⁻¹ := by simp
  rw [← map_invAut_eq_image_inv, ← mulDiffCount_inv B z]
  conv_lhs => rw [hz]
  exact mulDiffCount_map_mulEquiv (invAut H) B B z⁻¹

/-- Core difference-count bridge: for an inverse-closed subset `D ⊆ G` of a finite abelian
group `G`, the difference multiplicity of `z ∈ GeneralizedDihedral H` in
`dillonConverseSet ι g₀ D` equals the difference multiplicity of `dillonLift ι g₀ z` in `D`. -/
theorem mulDiffCount_dillonConverseSet {H G : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [CommGroup G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀))
    {D : Finset G} (hrev : D.IsInvClosed) (z : GeneralizedDihedral H) :
    mulDiffCount (dillonConverseSet ι g₀ D) (dillonConverseSet ι g₀ D) z =
      mulDiffCount D D (dillonLift ι g₀ z) := by
  let A : Finset H := univ.filter fun h : H ↦ ι h ∈ D
  let B : Finset H := univ.filter fun h : H ↦ ι h * g₀ ∈ D
  let B' : Finset H := univ.filter fun h : H ↦ ι h⁻¹ * g₀ ∈ D
  have hB'_eq : B' = B.image (·⁻¹) := by
    ext h; simp only [B', B, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun hh ↦ ⟨h⁻¹, by simpa using hh, inv_inv h⟩,
      fun ⟨_, hx, hxh⟩ ↦ by simpa [← hxh]⟩
  have hD_eq : extCosetUnion ι g₀ A B = D := by
    ext g
    simp only [A, B, extCosetUnion_def, mem_union, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun hmem ↦ hmem.elim (fun ⟨_, hh, h1⟩ ↦ h1 ▸ hh) (fun ⟨_, hh, h1⟩ ↦ h1 ▸ hh),
      fun hg ↦ (hcover g).elim (fun ⟨h, hh⟩ ↦ Or.inl ⟨h, hh ▸ hg, hh.symm⟩)
        fun ⟨h, hh⟩ ↦ Or.inr ⟨h, hh ▸ hg, hh.symm⟩⟩
  have hC_eq : dillonConverseSet ι g₀ D = cosetUnion A B' :=
    dillonConverseSet_eq_cosetUnion ι g₀ D
  obtain ⟨h₀, hsq⟩ := exists_sq_eq_of_index_two_cover ι hg₀ hcover
  have hginv : g₀⁻¹ = ι h₀⁻¹ * g₀ := mul_left_cancel (a := g₀)
    (by rw [mul_inv_cancel, map_inv, mul_comm (ι h₀)⁻¹ g₀, ← mul_assoc, hsq, mul_inv_cancel])
  rcases eq_rot_or_refl z with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [dillonLift_rot, hC_eq, mulDiffCount_cosetUnion_rot, hB'_eq,
      mulDiffCount_image_inv_self B h, ← mulDiffCount_extCosetUnion_apply ι hι hg₀ A B h,
      hD_eq]
  · rw [dillonLift_refl, hC_eq, mulDiffCount_cosetUnion_refl, hB'_eq,
      ← mulDiffCount_image_inv_right, image_image]
    have hinv_id : B.image ((·⁻¹) ∘ (·⁻¹)) = B := by ext x; simp
    rw [hinv_id, ← hD_eq, mulDiffCount_extCosetUnion_apply_mul ι hι hg₀ hsq]
    have hstep : ∀ {u v : H}, u⁻¹ * h₀ = v →
        ∀ p ∈ (A ×ˢ B).filter (fun p ↦ p.1 * p.2⁻¹ = u),
          (p.1⁻¹, p.2⁻¹ * h₀⁻¹) ∈ (A ×ˢ B).filter (fun p ↦ p.1 * p.2⁻¹ = v) := by
      rintro u v huv ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp ⊢
      have ha' : a⁻¹ ∈ A := by
        simp only [A, mem_filter, mem_univ, true_and, map_inv]
        exact hrev (mem_filter.mp hp.1.1).2
      have hb' : b⁻¹ * h₀⁻¹ ∈ B := by
        simp only [B, mem_filter, mem_univ, true_and]
        have hinv_eq : (ι b * g₀)⁻¹ = ι (b⁻¹ * h₀⁻¹) * g₀ := by
          rw [mul_inv_rev, mul_comm g₀⁻¹, hginv, ← mul_assoc, ← map_inv, ← map_mul]
        exact hinv_eq ▸ hrev (mem_filter.mp hp.1.2).2
      refine ⟨⟨ha', hb'⟩, ?_⟩; dsimp at hp ⊢
      calc
        a⁻¹ * (b⁻¹ * h₀⁻¹)⁻¹ = (a * b⁻¹)⁻¹ * h₀ := by
          rw [mul_inv_rev, inv_inv, inv_inv, mul_inv_rev, inv_inv, mul_comm h₀ b,
            mul_comm b a⁻¹, mul_assoc]
        _ = v := by rw [hp.2, huv]
    have hAB_eq : mulDiffCount A B (h⁻¹ * h₀) = mulDiffCount A B h :=
      card_bij (fun p _ ↦ (p.1⁻¹, p.2⁻¹ * h₀⁻¹))
        (hstep
          (by rw [mul_inv_rev, inv_inv, mul_comm h₀⁻¹ h, mul_assoc, inv_mul_cancel, mul_one]))
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by
          simp only [Prod.mk.injEq, inv_inj, mul_left_inj] at heq
          exact Prod.ext heq.1 heq.2)
        fun ⟨a, b⟩ hp ↦ ⟨(a⁻¹, b⁻¹ * h₀⁻¹), hstep rfl (a, b) hp, by
          simp [mul_inv_rev, mul_comm h₀ b, mul_assoc]⟩
    rw [hAB_eq, mulDiffCount_inv_comm B A h]; omega

/-- **Partial Converse to Dillon's Dihedral Trick** (difference set equivalence): for an
inverse-closed subset `D ⊆ G` of a finite abelian group `G`, `dillonConverseSet ι g₀ D` is a
`(v, k, l)`-difference set in `GeneralizedDihedral H` iff `D` is a `(v, k, l)`-difference set
in `G`. -/
theorem isMulDifferenceSet_dillonConverseSet_iff {H G : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀))
    {D : Finset G} (hrev : D.IsInvClosed) (v k l : ℕ) :
    (dillonConverseSet ι g₀ D).IsMulDifferenceSet v k l ↔ D.IsMulDifferenceSet v k l := by
  have hcardG : Fintype.card G = Fintype.card (GeneralizedDihedral H) := by
    rw [card_eq_two_mul_of_index_two_cover ι hι hg₀ hcover, card_eq_two_mul]
  have lift_one : dillonLift ι g₀ (1 : GeneralizedDihedral H) = 1 := by
    rw [← rot_one, dillonLift_rot, map_one]
  rw [isMulDifferenceSet_iff, isMulDifferenceSet_iff, hcardG,
    card_dillonConverseSet ι hι hg₀ hcover D]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := dillonLift_surjective ι hcover g
    rw [← mulDiffCount_dillonConverseSet ι hι hg₀ hcover hrev z]
    exact h z fun h1 ↦ hg (h1 ▸ lift_one)
  · rw [mulDiffCount_dillonConverseSet ι hι hg₀ hcover hrev z]
    exact h (dillonLift ι g₀ z) fun heq ↦
      hz (dillonLift_injective ι hι hg₀ (heq.trans lift_one.symm))

/-- **Partial Converse to Dillon's Dihedral Trick** (partial difference set equivalence): for an
inverse-closed subset `D ⊆ G`, `dillonConverseSet ι g₀ D` is a `(v, k, l, m)`-partial difference
set in `GeneralizedDihedral H` iff `D` is a `(v, k, l, m)`-partial difference set in `G`. -/
theorem isMulPartialDifferenceSet_dillonConverseSet_iff {H G : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀))
    {D : Finset G} (hrev : D.IsInvClosed) (v k l m : ℕ) :
    (dillonConverseSet ι g₀ D).IsMulPartialDifferenceSet v k l m ↔
      D.IsMulPartialDifferenceSet v k l m := by
  have hcardG : Fintype.card G = Fintype.card (GeneralizedDihedral H) := by
    rw [card_eq_two_mul_of_index_two_cover ι hι hg₀ hcover, card_eq_two_mul]
  have lift_one : dillonLift ι g₀ (1 : GeneralizedDihedral H) = 1 := by
    rw [← rot_one, dillonLift_rot, map_one]
  rw [isMulPartialDifferenceSet_iff, isMulPartialDifferenceSet_iff, hcardG,
    card_dillonConverseSet ι hι hg₀ hcover D]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := dillonLift_surjective ι hcover g
    rw [← mulDiffCount_dillonConverseSet ι hι hg₀ hcover hrev z,
      ← mem_dillonConverseSet_iff ι g₀]
    exact h z fun h1 ↦ hg (h1 ▸ lift_one)
  · rw [mulDiffCount_dillonConverseSet ι hι hg₀ hcover hrev z, mem_dillonConverseSet_iff]
    exact h (dillonLift ι g₀ z) fun heq ↦
      hz (dillonLift_injective ι hι hg₀ (heq.trans lift_one.symm))

/-- **Partial Converse to Dillon's Dihedral Trick** for regular partial difference sets. -/
theorem isRegularMulPDS_dillonConverseSet_iff {H G : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀))
    {D : Finset G} (hrev : D.IsInvClosed) (v k l m : ℕ) :
    (dillonConverseSet ι g₀ D).IsRegularMulPDS v k l m ↔ D.IsRegularMulPDS v k l m := by
  have hone : (1 : GeneralizedDihedral H) ∈ dillonConverseSet ι g₀ D ↔ (1 : G) ∈ D := by
    rw [← rot_one, mem_dillonConverseSet_iff, dillonLift_rot, map_one]
  rw [isRegularMulPDS_iff, isRegularMulPDS_iff,
    isMulPartialDifferenceSet_dillonConverseSet_iff ι hι hg₀ hcover hrev v k l m, hone]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun _ ↦ hrev, isInvClosed_dillonConverseSet_of_isInvClosed ι g₀⟩

/-- **Partial Converse to Dillon's Dihedral Trick** for Type II partial difference sets. -/
theorem isTypeIIMulPDS_dillonConverseSet_iff {H G : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : H →* G) (hι : Function.Injective ι) {g₀ : G} (hg₀ : ∀ h : H, ι h ≠ g₀)
    (hcover : ∀ g : G, (∃ h : H, g = ι h) ∨ (∃ h : H, g = ι h * g₀))
    {D : Finset G} (hrev : D.IsInvClosed) (v k l m : ℕ) :
    (dillonConverseSet ι g₀ D).IsTypeIIMulPDS v k l m ↔ D.IsTypeIIMulPDS v k l m := by
  rw [isTypeIIMulPDS_iff, isTypeIIMulPDS_iff,
    isRegularMulPDS_dillonConverseSet_iff ι hι hg₀ hcover hrev v k l m]

/-- **Partial Converse to Dillon's Dihedral Trick** (regular PDS, subgroup form): if `G` is a
finite abelian group with an index-$2$ subgroup `H ≤ G` and contains a regular
`(v, k, l, m)`-PDS, then `GeneralizedDihedral H` also contains a regular `(v, k, l, m)`-PDS. -/
theorem exists_isRegularMulPDS_generalizedDihedral_of_index_two {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H] [DecidableEq H] (hidx : H.index = 2)
    {D : Finset G} {v k l m : ℕ} (hD : D.IsRegularMulPDS v k l m) :
    ∃ D' : Finset (GeneralizedDihedral H), D'.IsRegularMulPDS v k l m := by
  obtain ⟨g₀, hg₀, hcover⟩ := exists_cosetRep_of_range_index_eq_two H.subtype
    ((Subgroup.range_subtype H).symm ▸ hidx)
  exact ⟨dillonConverseSet H.subtype g₀ D,
    (isRegularMulPDS_dillonConverseSet_iff H.subtype Subtype.val_injective hg₀ hcover
      hD.isInvClosed v k l m).mpr hD⟩

/-- **Partial Converse to Dillon's Dihedral Trick** (inverse-closed DS, subgroup form): if `G` is
a finite abelian group with an index-$2$ subgroup `H ≤ G` and contains an inverse-closed
`(v, k, l)`-DS, then `GeneralizedDihedral H` also contains an inverse-closed `(v, k, l)`-DS. -/
theorem exists_isInvClosed_isMulDifferenceSet_generalizedDihedral_of_index_two {G : Type*}
    [CommGroup G] [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H] [DecidableEq H]
    (hidx : H.index = 2) {D : Finset G} {v k l : ℕ}
    (hrev : D.IsInvClosed) (hD : D.IsMulDifferenceSet v k l) :
    ∃ D' : Finset (GeneralizedDihedral H), D'.IsInvClosed ∧ D'.IsMulDifferenceSet v k l := by
  obtain ⟨g₀, hg₀, hcover⟩ := exists_cosetRep_of_range_index_eq_two H.subtype
    ((Subgroup.range_subtype H).symm ▸ hidx)
  exact ⟨dillonConverseSet H.subtype g₀ D,
    isInvClosed_dillonConverseSet_of_isInvClosed H.subtype g₀ hrev,
    (isMulDifferenceSet_dillonConverseSet_iff H.subtype Subtype.val_injective hg₀ hcover
      hrev v k l).mpr hD⟩

/-- **Abelian Index-$2$ Transfer**: if a finite abelian group `G` contains an inverse-closed
`(v, k, l)`-difference set `D` and an index-$2$ subgroup `H ≤ G`, then every finite abelian
group `K` containing `H` as a subgroup of index `2` (via an injective homomorphism `ι : H →* K`)
also contains a `(v, k, l)`-difference set. -/
theorem exists_isMulDifferenceSet_of_isInvClosed_of_index_two {G K : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] [CommGroup K] [Fintype K] [DecidableEq K]
    (H : Subgroup G) (hidx_G : H.index = 2)
    (ι : H →* K) (hι : Function.Injective ι) (hidx_K : ι.range.index = 2)
    {D : Finset G} {v k l : ℕ} (hrev : D.IsInvClosed) (hD : D.IsMulDifferenceSet v k l) :
    ∃ S : Finset K, S.IsMulDifferenceSet v k l := by
  classical
  obtain ⟨D', _, hD'⟩ :=
    exists_isInvClosed_isMulDifferenceSet_generalizedDihedral_of_index_two H hidx_G hrev hD
  exact exists_isMulDifferenceSet_of_range_index_eq_two ι hι hidx_K hD'

/-- In a finite abelian group `G` of exponent dividing `2` (`∀ g : G, g ^ 2 = 1`) with an
index-$2$ subgroup `H ≤ G`, `GeneralizedDihedral H` contains a `(v, k, l)`-difference set if and
only if `G` contains a `(v, k, l)`-difference set. -/
theorem exists_isMulDifferenceSet_generalizedDihedral_iff_of_sq_eq_one {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] (hexp : ∀ g : G, g ^ 2 = 1)
    (H : Subgroup G) [Fintype H] [DecidableEq H] (hidx : H.index = 2) (v k l : ℕ) :
    (∃ D' : Finset (GeneralizedDihedral H), D'.IsMulDifferenceSet v k l) ↔
      (∃ D : Finset G, D.IsMulDifferenceSet v k l) := by
  refine ⟨fun ⟨D', hD'⟩ ↦ exists_isMulDifferenceSet_of_index_two H hidx hD', fun ⟨D, hD⟩ ↦ ?_⟩
  have hrev : D.IsInvClosed := fun g hg ↦
    (inv_eq_of_mul_eq_one_right (by simpa [sq] using hexp g)).symm ▸ hg
  obtain ⟨D', _, hD'⟩ :=
    exists_isInvClosed_isMulDifferenceSet_generalizedDihedral_of_index_two H hidx hrev hD
  exact ⟨D', hD'⟩

end DillonConverse

/-! ### 5. Order-$16$ Menon Sharpness Witnesses and Dihedral Obstruction -/

section Witnesses

namespace DillonExample16

/-- Base group `C_4 × C_2 × C_2` of order `16`. -/
abbrev BaseGroup : Type :=
  Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- Common index-`2` subgroup `C_4 × C_2` of order `8`. -/
abbrev IndexTwoSubgroup : Type := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)

/-- Target group `C_8 × C_2` of order `16`. -/
abbrev TargetGroup : Type := Multiplicative (ZMod 8) × Multiplicative (ZMod 2)

/-- Order-`4` generator `a = (1, 0, 0)` of `BaseGroup`. -/
@[expose] def genA : BaseGroup := (Multiplicative.ofAdd (1 : ZMod 4), (1, 1))

/-- First order-`2` generator `b = (0, 1, 0)` of `BaseGroup`. -/
@[expose] def genB : BaseGroup := (1, (Multiplicative.ofAdd (1 : ZMod 2), 1))

/-- Second order-`2` generator `c = (0, 0, 1)` of `BaseGroup`. -/
@[expose] def genC : BaseGroup := (1, (1, Multiplicative.ofAdd (1 : ZMod 2)))

/-- Order-`4` generator `h = (1, 0)` of `IndexTwoSubgroup`. -/
@[expose] def genH : IndexTwoSubgroup := (Multiplicative.ofAdd (1 : ZMod 4), 1)

/-- Order-`2` generator `x = (0, 1)` of `IndexTwoSubgroup`. -/
@[expose] def genX : IndexTwoSubgroup := (1, Multiplicative.ofAdd (1 : ZMod 2))

/-- Order-`8` generator `k = (1, 0)` of `TargetGroup`. -/
@[expose] def genK : TargetGroup := (Multiplicative.ofAdd (1 : ZMod 8), 1)

/-- Explicit inverse-closed `(16, 6, 2)`-difference set `{1, a, b, c, a^3, a^2 b c}` in
`C_4 × C_2 × C_2`. -/
@[expose]
def menonBaseDS : Finset BaseGroup := {1, genA, genB, genC, genA ^ 3, genA ^ 2 * genB * genC}

/-- `menonBaseDS` is a `(16, 6, 2)`-difference set in `C_4 × C_2 × C_2`. -/
theorem isMulDifferenceSet_menonBaseDS : menonBaseDS.IsMulDifferenceSet 16 6 2 := by
  rw [isMulDifferenceSet_iff]; decide

/-- `menonBaseDS` is inverse-closed in `C_4 × C_2 × C_2`. -/
theorem isInvClosed_menonBaseDS : menonBaseDS.IsInvClosed := by rw [isInvClosed_iff]; decide

/-- Canonical index-`2` embedding `C_4 × C_2 ↪ C_4 × C_2 × C_2`. -/
@[expose]
def baseEmbedding : IndexTwoSubgroup →* BaseGroup :=
  ⟨⟨fun p ↦ (p.1, (p.2, 1)), rfl⟩, fun _ _ ↦ by ext <;> simp⟩

private lemma baseEmbedding_injective : Function.Injective baseEmbedding :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1

private lemma baseEmbedding_ne_genC (p : IndexTwoSubgroup) : baseEmbedding p ≠ genC := by
  revert p; decide

private lemma baseGroup_cover (g : BaseGroup) :
    (∃ p : IndexTwoSubgroup, g = baseEmbedding p) ∨
      (∃ p : IndexTwoSubgroup, g = baseEmbedding p * genC) := by revert g; decide

/-- Explicit `(16, 6, 2)`-difference set `{1, rot h, rot x, rot h^3, refl 1, refl (h^2 x)}` in
`GeneralizedDihedral (C_4 × C_2)`. -/
@[expose]
def menonDihedralDS : Finset (GeneralizedDihedral IndexTwoSubgroup) :=
  {1, rot genH, rot genX, rot (genH ^ 3), refl 1, refl (genH ^ 2 * genX)}

lemma menonDihedralDS_eq_dillonConverseSet :
    menonDihedralDS = dillonConverseSet baseEmbedding genC menonBaseDS := by decide

/-- `menonDihedralDS` is a `(16, 6, 2)`-difference set in `GeneralizedDihedral (C_4 × C_2)`. -/
theorem isMulDifferenceSet_menonDihedralDS : menonDihedralDS.IsMulDifferenceSet 16 6 2 := by
  rw [menonDihedralDS_eq_dillonConverseSet,
    isMulDifferenceSet_dillonConverseSet_iff baseEmbedding baseEmbedding_injective
      baseEmbedding_ne_genC baseGroup_cover isInvClosed_menonBaseDS]
  exact isMulDifferenceSet_menonBaseDS

/-- `menonDihedralDS` is inverse-closed in `GeneralizedDihedral (C_4 × C_2)`. -/
theorem isInvClosed_menonDihedralDS : menonDihedralDS.IsInvClosed := by
  rw [menonDihedralDS_eq_dillonConverseSet]
  exact isInvClosed_dillonConverseSet_of_isInvClosed baseEmbedding genC isInvClosed_menonBaseDS

/-- Doubling homomorphism `C_4 ↪ C_8` sending `u ↦ 2u mod 8`. -/
@[expose]
def c4ToC8Hom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 8) :=
  ⟨⟨fun u ↦ Multiplicative.ofAdd ((2 : ZMod 8) * (Multiplicative.toAdd u).val), by decide⟩,
    fun a b ↦ by revert a b; decide⟩

/-- Canonical index-`2` embedding `C_4 × C_2 ↪ C_8 × C_2`. -/
@[expose]
def targetEmbedding : IndexTwoSubgroup →* TargetGroup :=
  ⟨⟨fun p ↦ (c4ToC8Hom p.1, p.2), by ext <;> decide⟩, fun a b ↦ by revert a b; decide⟩

private lemma targetEmbedding_injective : Function.Injective targetEmbedding := by
  intro a b; revert a b; decide

private lemma targetEmbedding_ne_genK (p : IndexTwoSubgroup) : targetEmbedding p ≠ genK := by
  revert p; decide

private lemma targetGroup_cover (w : TargetGroup) :
    (∃ p : IndexTwoSubgroup, w = targetEmbedding p) ∨
      (∃ p : IndexTwoSubgroup, w = targetEmbedding p * genK) := by revert w; decide

/-- Explicit non-inverse-closed `(16, 6, 2)`-difference set `{1, h, x, h^3, k, h^2 x k}` in
`C_8 × C_2` obtained via Dillon's Dihedral Trick. -/
@[expose]
def menonTargetDS : Finset TargetGroup :=
  {1, targetEmbedding genH, targetEmbedding genX, targetEmbedding (genH ^ 3),
    genK, targetEmbedding (genH ^ 2 * genX) * genK}

lemma menonTargetDS_eq_dillonTransferredSet :
    menonTargetDS = dillonTransferredSet targetEmbedding genK menonDihedralDS := by decide

/-- `menonTargetDS` is a `(16, 6, 2)`-difference set in `C_8 × C_2`. -/
theorem isMulDifferenceSet_menonTargetDS : menonTargetDS.IsMulDifferenceSet 16 6 2 := by
  rw [menonTargetDS_eq_dillonTransferredSet]
  exact isMulDifferenceSet_dillonTransferredSet targetEmbedding targetEmbedding_injective
    targetEmbedding_ne_genK targetGroup_cover isMulDifferenceSet_menonDihedralDS

/-- `menonTargetDS` is **not** inverse-closed (`genK ∈ menonTargetDS` while
`genK⁻¹ ∉ menonTargetDS`), showing that Dillon's Dihedral Trick does not preserve inverse closure.
-/
theorem not_isInvClosed_menonTargetDS : ¬ menonTargetDS.IsInvClosed := fun hrev ↦
  (by decide : genK⁻¹ ∉ menonTargetDS) (hrev (by decide : genK ∈ menonTargetDS))

end DillonExample16

private lemma mulDiffCount_map_mulRight {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (c z : G) :
    mulDiffCount (S.map (Equiv.mulRight c).toEmbedding)
      (S.map (Equiv.mulRight c).toEmbedding) z = mulDiffCount S S z := by
  rw [mulDiffCount_def, mulDiffCount_def]
  refine card_bij (fun p _ ↦ (p.1 * c⁻¹, p.2 * c⁻¹)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_product, mem_map, mem_map] at hp
    rcases hp.1.1 with ⟨s₁, hs₁, rfl⟩
    rcases hp.1.2 with ⟨s₂, hs₂, rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨by simpa using hs₁, by simpa using hs₂⟩, ?_⟩
    dsimp at hp ⊢
    calc
      s₁ * c * c⁻¹ * (s₂ * c * c⁻¹)⁻¹ = (s₁ * c) * (s₂ * c)⁻¹ := by group
      _ = z := hp.2
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_right_cancel h.1) (mul_right_cancel h.2)
  · rintro ⟨s₁, s₂⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(s₁ * c, s₂ * c), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map.mpr ⟨s₁, hp.1.1, rfl⟩, mem_map.mpr ⟨s₂, hp.1.2, rfl⟩⟩, ?_⟩, by simp⟩
    dsimp
    calc
      (s₁ * c) * (s₂ * c)⁻¹ = s₁ * (c * c⁻¹) * s₂⁻¹ := by group
      _ = z := by simp [hp.2]

private lemma mulDiffCount_eq_zero_or_eq_zero_of_mulProdCount_le_one {H : Type*} [CommGroup H]
    [DecidableEq H] {T S : Finset H} (hprod : ∀ w : H, mulProdCount T S w ≤ 1)
    {z : H} (hz : z ≠ 1) :
    mulDiffCount T T z = 0 ∨ mulDiffCount S S z = 0 := by
  by_contra! hboth
  rcases card_pos.mp (Nat.pos_of_ne_zero hboth.1) with ⟨⟨t₁, t₂⟩, ht⟩
  rcases card_pos.mp (Nat.pos_of_ne_zero hboth.2) with ⟨⟨s₁, s₂⟩, hs⟩
  rw [mem_filter, mem_product] at ht hs
  have hp₁ : (t₁, s₂) ∈ (T ×ˢ S).filter (fun p ↦ p.1 * p.2 = t₁ * s₂) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ht.1.1, hs.1.2⟩, rfl⟩
  have hp₂ : (t₂, s₁) ∈ (T ×ˢ S).filter (fun p ↦ p.1 * p.2 = t₁ * s₂) := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ht.1.2, hs.1.1⟩, ?_⟩
    calc
      t₂ * s₁ = t₂ * (s₁ * s₂⁻¹ * s₂) := by rw [inv_mul_cancel_right]
      _ = t₂ * (t₁ * t₂⁻¹ * s₂) := by rw [hs.2, ht.2]
      _ = t₁ * s₂ := by rw [mul_comm t₁ t₂⁻¹, ← mul_assoc, mul_inv_cancel_left]
  have hle := hprod (t₁ * s₂)
  rw [mulProdCount_def] at hle
  have heq := card_le_one.mp hle (t₁, s₂) hp₁ (t₂, s₁) hp₂
  exact hz (by rw [← ht.2, (Prod.mk.injEq _ _ _ _).mp heq |>.1, mul_inv_cancel])

private lemma not_c8_two_four_mulDiffCount {T S : Finset (Multiplicative (ZMod 8))}
    (hT : #T = 2) (hS : #S = 4)
    (hprod : ∀ w : Multiplicative (ZMod 8), mulProdCount T S w = 1)
    (hdiff : ∀ z : Multiplicative (ZMod 8), z ≠ 1 →
      mulDiffCount T T z + mulDiffCount S S z = 2) :
    False := by
  have hprod_le : ∀ w : Multiplicative (ZMod 8), mulProdCount T S w ≤ 1 := fun w ↦ (hprod w).le
  rcases card_eq_two.mp hT with ⟨t₁, t₂, htne, rfl⟩
  have hu_ne : t₁ * t₂⁻¹ ≠ 1 := fun h ↦ htne (mul_inv_eq_one.mp h)
  have hTu_pos : 0 < mulDiffCount ({t₁, t₂} : Finset (Multiplicative (ZMod 8)))
      ({t₁, t₂} : Finset (Multiplicative (ZMod 8))) (t₁ * t₂⁻¹) :=
    mulDiffCount_pos_of_mem (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) rfl
  have hSu_zero : mulDiffCount S S (t₁ * t₂⁻¹) = 0 := by
    rcases mulDiffCount_eq_zero_or_eq_zero_of_mulProdCount_le_one hprod_le hu_ne with h | h
    · omega
    · exact h
  have hTu_two : mulDiffCount ({t₁, t₂} : Finset (Multiplicative (ZMod 8)))
      ({t₁, t₂} : Finset (Multiplicative (ZMod 8))) (t₁ * t₂⁻¹) = 2 := by
    have hsum := hdiff (t₁ * t₂⁻¹) hu_ne
    omega
  have hc8_pair : ∀ x y : Multiplicative (ZMod 8),
      mulDiffCount ({x, y} : Finset (Multiplicative (ZMod 8)))
        ({x, y} : Finset (Multiplicative (ZMod 8))) (x * y⁻¹) = 2 →
      mulDiffCount ({x, y} : Finset (Multiplicative (ZMod 8)))
        ({x, y} : Finset (Multiplicative (ZMod 8))) (Multiplicative.ofAdd 4) = 2 ∧
      mulDiffCount ({x, y} : Finset (Multiplicative (ZMod 8)))
        ({x, y} : Finset (Multiplicative (ZMod 8))) (Multiplicative.ofAdd 1) = 0 ∧
      mulDiffCount ({x, y} : Finset (Multiplicative (ZMod 8)))
        ({x, y} : Finset (Multiplicative (ZMod 8))) (Multiplicative.ofAdd 2) = 0 ∧
      mulDiffCount ({x, y} : Finset (Multiplicative (ZMod 8)))
        ({x, y} : Finset (Multiplicative (ZMod 8))) (Multiplicative.ofAdd 3) = 0 := by
    decide
  obtain ⟨hT4, hT1, hT2, hT3⟩ := hc8_pair t₁ t₂ hTu_two
  have hS4 : mulDiffCount S S (Multiplicative.ofAdd 4) = 0 := by
    rcases mulDiffCount_eq_zero_or_eq_zero_of_mulProdCount_le_one hprod_le
      (z := Multiplicative.ofAdd 4) (by decide) with h | h
    · omega
    · exact h
  have hS1 : mulDiffCount S S (Multiplicative.ofAdd 1) = 2 := by
    have h1 := hdiff (Multiplicative.ofAdd 1) (by decide); omega
  have hS2 : mulDiffCount S S (Multiplicative.ofAdd 2) = 2 := by
    have h2 := hdiff (Multiplicative.ofAdd 2) (by decide); omega
  have hS3 : mulDiffCount S S (Multiplicative.ofAdd 3) = 2 := by
    have h3 := hdiff (Multiplicative.ofAdd 3) (by decide); omega
  have hS2_pos : 0 < mulDiffCount S S (Multiplicative.ofAdd 2) := by omega
  rcases mulDiffCount_pos_iff.mp hS2_pos with ⟨s₁, hs₁, s₂, hs₂, hs12⟩
  let S' := S.map (Equiv.mulRight s₂⁻¹).toEmbedding
  have h1_mem : (1 : Multiplicative (ZMod 8)) ∈ S' :=
    mem_map.mpr ⟨s₂, hs₂, mul_inv_cancel s₂⟩
  have h2_mem : (Multiplicative.ofAdd 2 : Multiplicative (ZMod 8)) ∈ S'.erase 1 :=
    mem_erase.mpr ⟨by decide, mem_map.mpr ⟨s₁, hs₁, hs12⟩⟩
  have hcard_erase1 : #(S'.erase 1) = 3 := by
    rw [card_erase_of_mem h1_mem, card_map, hS]
  have hcard_erase2 : #((S'.erase 1).erase (Multiplicative.ofAdd 2)) = 2 := by
    rw [card_erase_of_mem h2_mem, hcard_erase1]
  rcases card_eq_two.mp hcard_erase2 with ⟨b₁, b₂, _, hb⟩
  have hS'_eq : S' = {1, Multiplicative.ofAdd 2, b₁, b₂} := by
    rw [← insert_erase h1_mem, ← insert_erase h2_mem, hb]
  have hno_64 : ∀ x y : Multiplicative (ZMod 8),
      ¬ (mulDiffCount ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          (Multiplicative.ofAdd 4) = 0 ∧
        mulDiffCount ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          (Multiplicative.ofAdd 1) = 2 ∧
        mulDiffCount ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          (Multiplicative.ofAdd 2) = 2 ∧
        mulDiffCount ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          ({1, Multiplicative.ofAdd 2, x, y} : Finset (Multiplicative (ZMod 8)))
          (Multiplicative.ofAdd 3) = 2) := by
    decide
  refine hno_64 b₁ b₂ ?_
  rw [← hS'_eq]
  exact ⟨by rw [mulDiffCount_map_mulRight, hS4], by rw [mulDiffCount_map_mulRight, hS1],
    by rw [mulDiffCount_map_mulRight, hS2], by rw [mulDiffCount_map_mulRight, hS3]⟩

/-- The dihedral group of order `16`, `GeneralizedDihedral (Multiplicative (ZMod 8))`, contains
no `(16, 6, 2)`-difference set. Together with `DillonExample16.menonTargetDS` in `C_8 × C_2`,
this proves that the converse to Dillon's Dihedral Trick fails without inverse closure. -/
theorem not_exists_isMulDifferenceSet_generalizedDihedral_zmod_eight :
    ¬ ∃ D : Finset (GeneralizedDihedral (Multiplicative (ZMod 8))),
      D.IsMulDifferenceSet 16 6 2 := by
  rintro ⟨D, _, hcardD, hdiffD⟩
  let A := rotPart D
  let B := reflPart D
  have hcoset : cosetUnion A B = D := cosetUnion_rotPart_reflPart D
  have hcardAB : #A + #B = 6 := by
    rw [← card_cosetUnion, hcoset, hcardD]
  have hprod : ∀ w : Multiplicative (ZMod 8), mulProdCount A B w = 1 := by
    intro w
    have hw : refl w ≠ (1 : GeneralizedDihedral (Multiplicative (ZMod 8))) :=
      fun h ↦ rot_ne_refl 1 w (rot_one.trans h.symm)
    have hd := hdiffD (refl w) hw
    rw [← hcoset, mulDiffCount_cosetUnion_refl] at hd
    omega
  have hmulAB : #A * #B = 8 := by
    have hsum := sum_mulProdCount A B
    simp only [hprod, sum_const, card_univ, smul_eq_mul, mul_one] at hsum
    rw [← hsum]
    decide
  have hdiffAB : ∀ z : Multiplicative (ZMod 8), z ≠ 1 →
      mulDiffCount A A z + mulDiffCount B B z = 2 := by
    intro z hz
    have hz0 : rot z ≠ (1 : GeneralizedDihedral (Multiplicative (ZMod 8))) :=
      fun h ↦ hz (rot_injective (h.trans rot_one.symm))
    have hd := hdiffD (rot z) hz0
    rwa [← hcoset, mulDiffCount_cosetUnion_rot] at hd
  have hcases : (#A = 2 ∧ #B = 4) ∨ (#B = 2 ∧ #A = 4) := by
    rcases (by omega :
      #A = 0 ∨ #A = 1 ∨ #A = 2 ∨ #A = 3 ∨ #A = 4 ∨ #A = 5 ∨ #A = 6) with
      hA | hA | hA | hA | hA | hA | hA <;>
      · rw [hA] at hmulAB; omega
  rcases hcases with ⟨hA2, hB4⟩ | ⟨hB2, hA4⟩
  · exact not_c8_two_four_mulDiffCount hA2 hB4 hprod hdiffAB
  · exact not_c8_two_four_mulDiffCount hB2 hA4
      (fun w ↦ by rw [mulProdCount_comm, hprod])
      (fun z hz ↦ by rw [add_comm, hdiffAB z hz])

/-- The classical dihedral group `DihedralGroup 8` of order `16` contains no
`(16, 6, 2)`-difference set. -/
theorem not_exists_isMulDifferenceSet_dihedralGroup_eight :
    ¬ ∃ D : Finset (DihedralGroup 8), D.IsMulDifferenceSet 16 6 2 := by
  classical
  rintro ⟨D, hD⟩
  exact not_exists_isMulDifferenceSet_generalizedDihedral_zmod_eight
    ⟨D.map (mulEquivDihedralGroup 8).symm.toEmbedding,
      (mulEquivDihedralGroup 8).symm.isMulDifferenceSet_map_iff.mpr hD⟩

end Witnesses

end GeneralizedDihedral

end PaperLib

end
