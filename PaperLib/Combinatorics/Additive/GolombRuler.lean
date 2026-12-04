module

public import PaperLib.Combinatorics.Additive.Sidon

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Generalized Golomb Rulers ($\gamma$-Golomb Rulers), Upper Bounds, and Constructions

This module develops reusable additive-combinatorial infrastructure for generalized Golomb rulers
($\gamma$-Golomb rulers), i.e., subsets in which every non-identity ratio (or nonzero difference)
admits at most $\gamma$ representations.

## Main declarations

* `Set.IsMulGolombRuler`, `Set.IsAddGolombRuler`, `Set.isMulGolombRuler_def`,
  `Set.isAddGolombRuler_def`, `Set.isMulGolombRuler_iff`, `Set.isAddGolombRuler_iff`,
  `Set.isMulGolombRuler_coe_iff_convolution_inv_le`,
  `Set.isAddGolombRuler_coe_iff_addConvolution_neg_le`,
  `Set.isMulGolombRuler_one_iff_isMulSidon`, `Set.isAddGolombRuler_one_iff_isAddSidon`:
  group $\gamma$-Golomb rulers, convolution characterizations, and Sidon bridges.
* `Set.IsNatGolombRuler`, `Set.isNatGolombRuler_def`, `Set.isNatGolombRuler_iff`,
  `Set.isNatGolombRuler_iff_add`, `Set.isAddGolombRuler_image_natCast_iff`,
  `Set.isNatGolombRuler_one_iff_isAddSidon`: natural-number $\gamma$-Golomb rulers and bridges.
* `Finset.mul_card_sq_le_golomb_erdos_turan`,
  `Finset.card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler`,
  `Finset.card_lt_sqrt_add_rpow_quarter_add_one_of_isNatGolombRuler`,
  `Finset.card_lt_three_mul_sqrt_of_isNatGolombRuler`,
  `Finset.card_le_three_mul_sqrt_of_isNatGolombRuler`,
  `Finset.card_lt_rpow_of_isNatGolombRuler_of_max_sub_min_lt`,
  `Finset.card_lt_three_mul_sqrt_of_isNatGolombRuler_of_max_sub_min_lt`,
  `Finset.card_le_rpow_of_isNatGolombRuler_of_subset_Ico`,
  `Finset.card_le_three_mul_sqrt_of_isNatGolombRuler_of_subset_Ico`,
  `Set.ncard_inter_Ico_le_rpow_of_isNatGolombRuler`,
  `Set.ncard_inter_Ico_le_sqrt_add_rpow_of_isNatGolombRuler`,
  `Set.ncard_inter_Ico_le_three_mul_sqrt_of_isNatGolombRuler`:
  Caicedo–Martos–Trujillo generalized Erdős–Turán bounds.
* `Finset.exists_isNatGolombRuler_of_isPrimePow`,
  `Finset.exists_isNatGolombRuler_subset_Ico_of_isPrimePow`,
  `Set.exists_isNatGolombRuler_subset_Ico_of_isPrimePow`:
  Bose–Chowla / Caicedo–Martos–Trujillo finite-field construction.
* `Finset.exists_subset_union_isNatGolombRuler`,
  `Finset.exists_subset_union_isNatGolombRuler_real`,
  `Finset.not_exists_subset_union_isNatGolombRuler_zero`:
  generalized Halberstam–Roth splicing lemma and $\gamma = 0$ sharpness witness.
-/

@[expose] public section

open Finset
open scoped Pointwise RightActions

private lemma exists_finset_subset_of_directed {α : Type*} {ι : Sort*} {f : ι → Set α}
    (hdir : Directed (· ⊆ ·) f) (F : Finset α) (hF : ∀ x ∈ F, ∃ i, x ∈ f i)
    (hne : F.Nonempty) : ∃ k, (F : Set α) ⊆ f k := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s _ ih =>
    rcases hF a (mem_insert_self a s) with ⟨i, hi⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨i, fun x hx ↦ by
        simp only [mem_coe, insert_empty_eq, mem_singleton] at hx
        exact hx ▸ hi⟩
    · obtain ⟨j, hj⟩ := ih (fun x hx ↦ hF x (mem_insert_of_mem hx)) hs
      obtain ⟨k, hik, hjk⟩ := hdir i j
      refine ⟨k, fun x hx ↦ ?_⟩
      rcases mem_insert.mp (mem_coe.mp hx) with rfl | hxs
      · exact hik hi
      · exact hjk (hj (mem_coe.mpr hxs))

namespace Set

/-! ### 1. Group $\gamma$-Golomb Rulers -/

section Group

variable {G : Type*} [Group G] {S T : Set G} {γ γ₁ γ₂ : ℕ}

/-- A subset `S` of a multiplicative group `G` is a *multiplicative $\gamma$-Golomb ruler*
if every non-identity ratio `g ≠ 1` has at most `γ` representations `p.1 / p.2 = g` with
`p.1, p.2 ∈ S`. -/
@[to_additive
/-- A subset `S` of an additive group `G` is an *additive $\gamma$-Golomb ruler* if every
nonzero difference `g ≠ 0` has at most `γ` representations `p.1 - p.2 = g` with
`p.1, p.2 ∈ S`. -/]
def IsMulGolombRuler (S : Set G) (γ : ℕ) : Prop :=
  ∀ g : G, g ≠ 1 →
    ∀ F : Finset (G × G), (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 / p.2 = g) → #F ≤ γ

/-- Definitional equality unfolding `Set.IsMulGolombRuler` on a subset of a group. -/
@[to_additive
/-- Definitional equality unfolding `Set.IsAddGolombRuler` on a subset of an additive group. -/]
theorem isMulGolombRuler_def (S : Set G) (γ : ℕ) :
    IsMulGolombRuler S γ =
      (∀ g : G, g ≠ 1 →
        ∀ F : Finset (G × G), (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 / p.2 = g) → #F ≤ γ) :=
  rfl

/-- Logical characterization of `Set.IsMulGolombRuler` by bounded ratio fibers. -/
@[to_additive (attr := grind =)
/-- Logical characterization of `Set.IsAddGolombRuler` by bounded difference fibers. -/]
theorem isMulGolombRuler_iff {S : Set G} {γ : ℕ} :
    IsMulGolombRuler S γ ↔
      ∀ g : G, g ≠ 1 →
        ∀ F : Finset (G × G), (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 / p.2 = g) → #F ≤ γ :=
  Iff.rfl

/-- Subsets of multiplicative $\gamma$-Golomb rulers are multiplicative $\gamma$-Golomb rulers. -/
@[to_additive
/-- Subsets of additive $\gamma$-Golomb rulers are additive $\gamma$-Golomb rulers. -/]
theorem IsMulGolombRuler.mono (hST : S ⊆ T) (hT : IsMulGolombRuler T γ) :
    IsMulGolombRuler S γ :=
  fun g hg F hF ↦ hT g hg F fun p hp ↦ ⟨hST (hF p hp).1, hST (hF p hp).2.1, (hF p hp).2.2⟩

/-- Enlarging the multiplicity bound preserves the multiplicative $\gamma$-Golomb ruler
property. -/
@[to_additive
/-- Enlarging the multiplicity bound preserves the additive $\gamma$-Golomb ruler property. -/]
theorem IsMulGolombRuler.mono_bound (hγ : γ₁ ≤ γ₂) (hS : IsMulGolombRuler S γ₁) :
    IsMulGolombRuler S γ₂ :=
  fun g hg F hF ↦ (hS g hg F hF).trans hγ

/-- The empty subset of a group is a multiplicative $\gamma$-Golomb ruler for every `γ`. -/
@[to_additive (attr := simp)
/-- The empty subset of an additive group is an additive $\gamma$-Golomb ruler for every
`γ`. -/]
theorem isMulGolombRuler_empty : IsMulGolombRuler (∅ : Set G) γ := fun _ _ F hF ↦ by
  rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · exact (hF p hp).1.elim

/-- Every subsingleton subset of a group is a multiplicative $\gamma$-Golomb ruler for every
`γ : ℕ`. -/
@[to_additive
/-- Every subsingleton subset of an additive group is an additive $\gamma$-Golomb ruler for
every `γ : ℕ`. -/]
theorem Subsingleton.isMulGolombRuler (hS : S.Subsingleton) : IsMulGolombRuler S γ :=
  fun _ hg F hF ↦ by
    rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · exact (hg ((hF p hp).2.2.symm.trans (hS (hF p hp).1 (hF p hp).2.1 ▸ div_self' p.2))).elim

/-- Every singleton subset of a group is a multiplicative $\gamma$-Golomb ruler for every `γ`. -/
@[to_additive (attr := simp)
/-- Every singleton subset of an additive group is an additive $\gamma$-Golomb ruler for every
`γ`. -/]
theorem isMulGolombRuler_singleton (a : G) : IsMulGolombRuler ({a} : Set G) γ :=
  subsingleton_singleton.isMulGolombRuler

/-- A subset of a group is a multiplicative $0$-Golomb ruler if and only if it is a
subsingleton. -/
@[to_additive (attr := simp)
/-- A subset of an additive group is an additive $0$-Golomb ruler if and only if it is a
subsingleton. -/]
theorem isMulGolombRuler_zero_iff : IsMulGolombRuler S 0 ↔ S.Subsingleton := by
  refine ⟨fun hS a ha b hb ↦ ?_, fun hS ↦ hS.isMulGolombRuler⟩
  by_contra hab
  have hle := hS (a / b) (div_ne_one.mpr hab) {(a, b)} (by simp [ha, hb])
  simp at hle

/-- Multiplicative $\gamma$-Golomb rulers in a group are invariant under left translation. -/
@[to_additive
/-- Additive $\gamma$-Golomb rulers in an additive group are invariant under left translation. -/]
theorem IsMulGolombRuler.smul_set (hS : IsMulGolombRuler S γ) (g : G) :
    IsMulGolombRuler (g • S) γ := by
  classical
  intro d hd F hF
  have hd' : g⁻¹ * d * g ≠ 1 := fun heq ↦ hd <| by
    have hconj : g * (g⁻¹ * d * g) * g⁻¹ = g * 1 * g⁻¹ := by rw [heq]
    simpa [mul_assoc] using hconj
  rw [← Finset.card_image_of_injective F
    ((mul_right_injective g⁻¹).prodMap (mul_right_injective g⁻¹))]
  refine hS (g⁻¹ * d * g) hd' (F.image fun p ↦ (g⁻¹ * p.1, g⁻¹ * p.2)) ?_
  rintro ⟨a, b⟩ hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rcases hF (x, y) hxy with ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hdiv⟩
  refine ⟨by simpa [smul_eq_mul] using ha, by simpa [smul_eq_mul] using hb, ?_⟩
  calc g⁻¹ * (g • a) / (g⁻¹ * (g • b)) = a / b := by simp [smul_eq_mul, div_eq_mul_inv]
    _ = g⁻¹ * ((g • a) / (g • b)) * g := by simp [smul_eq_mul, div_eq_mul_inv, mul_assoc]
    _ = g⁻¹ * d * g := by rw [hdiv]

/-- A left translate `g • S` of a subset `S` of a group is a multiplicative $\gamma$-Golomb ruler
if and only if `S` is a multiplicative $\gamma$-Golomb ruler. -/
@[to_additive (attr := simp)
/-- A left translate `g +ᵥ S` of a subset `S` of an additive group is an additive
$\gamma$-Golomb ruler if and only if `S` is an additive $\gamma$-Golomb ruler. -/]
theorem isMulGolombRuler_smul_set {g : G} :
    IsMulGolombRuler (g • S) γ ↔ IsMulGolombRuler S γ :=
  ⟨fun h ↦ by simpa using h.smul_set g⁻¹, fun h ↦ h.smul_set g⟩

/-- Multiplicative $\gamma$-Golomb rulers in a group are invariant under right translation. -/
@[to_additive
/-- Additive $\gamma$-Golomb rulers in an additive group are invariant under right
translation. -/]
theorem IsMulGolombRuler.op_smul_set (hS : IsMulGolombRuler S γ) (g : G) :
    IsMulGolombRuler (S <• g) γ := by
  classical
  intro d hd F hF
  rw [← Finset.card_image_of_injective F
    ((mul_left_injective g⁻¹).prodMap (mul_left_injective g⁻¹))]
  refine hS d hd (F.image fun p ↦ (p.1 * g⁻¹, p.2 * g⁻¹)) ?_
  rintro ⟨a, b⟩ hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rcases hF (x, y) hxy with ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hdiv⟩
  exact ⟨by simpa [op_smul_eq_mul] using ha, by simpa [op_smul_eq_mul] using hb,
    by simpa [op_smul_eq_mul, div_eq_mul_inv, mul_assoc] using hdiv⟩

/-- A right translate `S <• g` of a subset `S` of a group is a multiplicative $\gamma$-Golomb
ruler if and only if `S` is a multiplicative $\gamma$-Golomb ruler. -/
@[to_additive (attr := simp)
/-- A right translate `S <+ᵥ g` of a subset `S` of an additive group is an additive
$\gamma$-Golomb ruler if and only if `S` is an additive $\gamma$-Golomb ruler. -/]
theorem isMulGolombRuler_op_smul_set {g : G} :
    IsMulGolombRuler (S <• g) γ ↔ IsMulGolombRuler S γ :=
  ⟨fun h ↦ by simpa using h.op_smul_set g⁻¹, fun h ↦ h.op_smul_set g⟩

/-- A directed union of multiplicative $\gamma$-Golomb rulers in a group is a multiplicative
$\gamma$-Golomb ruler. -/
@[to_additive
/-- A directed union of additive $\gamma$-Golomb rulers in an additive group is an additive
$\gamma$-Golomb ruler. -/]
theorem isMulGolombRuler_iUnion_of_directed {ι : Sort*} {f : ι → Set G}
    (hdir : Directed (· ⊆ ·) f) (hf : ∀ i, IsMulGolombRuler (f i) γ) :
    IsMulGolombRuler (⋃ i, f i) γ := by
  classical
  intro g hg F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  · let V : Finset G := F.image Prod.fst ∪ F.image Prod.snd
    have hVmem : ∀ x ∈ V, ∃ i, x ∈ f i := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1; exact Set.mem_iUnion.mp (hF p hp).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx2; exact Set.mem_iUnion.mp (hF p hp).2.1
    obtain ⟨k, hk⟩ := exists_finset_subset_of_directed hdir V hVmem
      ⟨p₀.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₀)⟩
    refine hf k g hg F fun p hp ↦ ⟨hk ?_, hk ?_, (hF p hp).2.2⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

/-- A monotone union of multiplicative $\gamma$-Golomb rulers over a directed preorder is a
multiplicative $\gamma$-Golomb ruler. -/
@[to_additive
/-- A monotone union of additive $\gamma$-Golomb rulers over a directed preorder is an additive
$\gamma$-Golomb ruler. -/]
theorem isMulGolombRuler_iUnion_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {f : ι → Set G} (hf_mono : Monotone f) (hf : ∀ i, IsMulGolombRuler (f i) γ) :
    IsMulGolombRuler (⋃ i, f i) γ :=
  isMulGolombRuler_iUnion_of_directed hf_mono.directed_le hf

end Group

section GroupDecidable

variable {G : Type*} [Group G] [DecidableEq G] {A : Finset G} {γ : ℕ}

/-- A finite subset `A` of a group `G` is a multiplicative $\gamma$-Golomb ruler if and only if
for every `g ≠ 1`, the ratio fiber `#((A ×ˢ A).filter fun p ↦ p.1 / p.2 = g)` is at most `γ`. -/
@[to_additive
/-- A finite subset `A` of an additive group `G` is an additive $\gamma$-Golomb ruler if and
only if for every `g ≠ 0`, the difference fiber `#((A ×ˢ A).filter fun p ↦ p.1 - p.2 = g)` is
at most `γ`. -/]
theorem isMulGolombRuler_coe_iff :
    IsMulGolombRuler (A : Set G) γ ↔
      ∀ g : G, g ≠ 1 → #((A ×ˢ A).filter fun p ↦ p.1 / p.2 = g) ≤ γ := by
  refine ⟨fun h g hg ↦ h g hg _ fun p hp ↦ ?_, fun h g hg F hF ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · refine (Finset.card_le_card fun p hp ↦ ?_).trans (h g hg)
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(hF p hp).1, (hF p hp).2.1⟩, (hF p hp).2.2⟩

/-- A finite subset `A` of a group `G` is a multiplicative $\gamma$-Golomb ruler if and only if
the difference convolution `A.convolution A⁻¹ g` is at most `γ` for every `g ≠ 1`. -/
@[to_additive isAddGolombRuler_coe_iff_addConvolution_neg_le
/-- A finite subset `A` of an additive group `G` is an additive $\gamma$-Golomb ruler if and
only if the difference convolution `A.addConvolution (-A) d` is at most `γ` for every
`d ≠ 0`. -/]
theorem isMulGolombRuler_coe_iff_convolution_inv_le :
    IsMulGolombRuler (A : Set G) γ ↔ ∀ g : G, g ≠ 1 → A.convolution A⁻¹ g ≤ γ := by
  simp_rw [isMulGolombRuler_coe_iff, Finset.card_div_eq]

/-- Off-diagonal finite characterization of `Set.IsMulGolombRuler` on `A : Finset G`. -/
@[to_additive
/-- Off-diagonal finite characterization of `Set.IsAddGolombRuler` on `A : Finset G`. -/]
theorem isMulGolombRuler_coe_iff_offDiag :
    IsMulGolombRuler (A : Set G) γ ↔
      ∀ p ∈ A.offDiag, #((A ×ˢ A).filter fun q ↦ q.1 / q.2 = p.1 / p.2) ≤ γ := by
  rw [isMulGolombRuler_coe_iff]
  refine ⟨fun h p hp ↦ h _ (div_ne_one.mpr (Finset.mem_offDiag.mp hp).2.2), fun h g hg ↦ ?_⟩
  rcases ((A ×ˢ A).filter fun p ↦ p.1 / p.2 = g).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · simp [hemp]
  · simp only [Finset.mem_filter, Finset.mem_product] at hp
    simpa [hp.2] using h p (Finset.mem_offDiag.mpr ⟨hp.1.1, hp.1.2,
      fun heq ↦ hg (by rw [← hp.2, heq, div_self'])⟩)

/-- Whether a finite subset of a group with decidable equality is a multiplicative
$\gamma$-Golomb ruler is decidable. -/
@[to_additive
/-- Whether a finite subset of an additive group with decidable equality is an additive
$\gamma$-Golomb ruler is decidable. -/]
instance IsMulGolombRuler.instDecidable : Decidable (IsMulGolombRuler (A : Set G) γ) :=
  decidable_of_iff
    (∀ p ∈ A.offDiag, #((A ×ˢ A).filter fun q ↦ q.1 / q.2 = p.1 / p.2) ≤ γ)
    isMulGolombRuler_coe_iff_offDiag.symm

end GroupDecidable

section CommGroup

variable {G : Type*} [CommGroup G] {S : Set G} {γ : ℕ}

/-- Multiplicative $\gamma$-Golomb rulers in a commutative group are invariant under pointwise
inversion. -/
@[to_additive
/-- Additive $\gamma$-Golomb rulers in an additive commutative group are invariant under
pointwise negation. -/]
theorem IsMulGolombRuler.inv (hS : IsMulGolombRuler S γ) : IsMulGolombRuler S⁻¹ γ := by
  classical
  intro g hg F hF
  rw [← Finset.card_image_of_injective F (inv_injective.prodMap inv_injective)]
  refine hS g⁻¹ (inv_ne_one.mpr hg) (F.image fun p ↦ (p.1⁻¹, p.2⁻¹)) ?_
  rintro ⟨a, b⟩ hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rcases hF (x, y) hxy with ⟨hx, hy, hdiv⟩
  exact ⟨Set.mem_inv.mp hx, Set.mem_inv.mp hy,
    by dsimp only; rw [← hdiv]; simp [div_eq_mul_inv, mul_comm]⟩

/-- The pointwise inverse `S⁻¹` of a subset `S` of a commutative group is a multiplicative
$\gamma$-Golomb ruler if and only if `S` is a multiplicative $\gamma$-Golomb ruler. -/
@[to_additive (attr := simp)
/-- The pointwise negation `-S` of a subset `S` of an additive commutative group is an additive
$\gamma$-Golomb ruler if and only if `S` is an additive $\gamma$-Golomb ruler. -/]
theorem isMulGolombRuler_inv : IsMulGolombRuler S⁻¹ γ ↔ IsMulGolombRuler S γ :=
  ⟨fun h ↦ by simpa using h.inv, fun h ↦ h.inv⟩

/-- **Bridge to `Set.IsMulSidon`**: a subset `S` of a commutative group is a multiplicative
$1$-Golomb ruler if and only if `S` is a multiplicative Sidon set. -/
@[to_additive (attr := simp) isAddGolombRuler_one_iff_isAddSidon
/-- **Bridge to `Set.IsAddSidon`**: a subset `S` of an additive commutative group is an additive
$1$-Golomb ruler if and only if `S` is an additive Sidon set. -/]
theorem isMulGolombRuler_one_iff_isMulSidon : IsMulGolombRuler S 1 ↔ IsMulSidon S := by
  classical
  rw [isMulSidon_iff_div_eq_div]
  refine ⟨fun h a ha b hb c hc d hd hab hdiv ↦ ?_, fun h g hg F hF ↦ ?_⟩
  · have hcard := h (a / b) (div_ne_one.mpr hab) {(a, b), (c, d)} fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨ha, hb, rfl⟩
      · rw [Finset.mem_singleton.mp hp']; exact ⟨hc, hd, hdiv.symm⟩
    by_contra hne
    rw [Finset.card_pair (fun hpeq ↦ hne (Prod.mk.inj hpeq))] at hcard; omega
  · refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    obtain ⟨h1, h2⟩ := h (hF p hp).1 (hF p hp).2.1 (hF q hq).1 (hF q hq).2.1
      (fun heq ↦ hg (by rw [← (hF p hp).2.2, heq, div_self']))
      ((hF p hp).2.2.trans (hF q hq).2.2.symm)
    exact Prod.ext h1 h2

end CommGroup

/-! ### 2. Natural-Number $\gamma$-Golomb Rulers -/

section Nat

/-- A subset `A ⊆ ℕ` is a *natural-number $\gamma$-Golomb ruler* if every positive difference
`d > 0` has at most `γ` representations `p.1 - p.2 = d` with `p.1, p.2 ∈ A`. -/
def IsNatGolombRuler (A : Set ℕ) (γ : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d) → #F ≤ γ

/-- Definitional equality unfolding `Set.IsNatGolombRuler`. -/
theorem isNatGolombRuler_def (A : Set ℕ) (γ : ℕ) :
    IsNatGolombRuler A γ =
      (∀ d : ℕ, 0 < d →
        ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d) → #F ≤ γ) :=
  rfl

/-- Logical characterization unfolding `Set.IsNatGolombRuler`. -/
@[grind =]
theorem isNatGolombRuler_iff {A : Set ℕ} {γ : ℕ} :
    IsNatGolombRuler A γ ↔
      ∀ d : ℕ, 0 < d →
        ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d) → #F ≤ γ :=
  Iff.rfl

/-- Truncated-subtraction-free formulation of `Set.IsNatGolombRuler` via `p.2 + d = p.1`. -/
theorem isNatGolombRuler_iff_add {A : Set ℕ} {γ : ℕ} :
    IsNatGolombRuler A γ ↔
      ∀ d : ℕ, 0 < d →
        ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 + d = p.1) → #F ≤ γ :=
  ⟨fun h d hd F hF ↦ h d hd F fun p hp ↦
    ⟨(hF p hp).1, (hF p hp).2.1, by have hpd := (hF p hp).2.2; omega⟩,
   fun h d hd F hF ↦ h d hd F fun p hp ↦
    ⟨(hF p hp).1, (hF p hp).2.1, by have hpd := (hF p hp).2.2; omega⟩⟩

private lemma card_natCast_preimage_le {A : Set ℕ} {γ : ℕ}
    (hN : IsNatGolombRuler A γ) {d : ℕ} (hd : 0 < d) {F : Finset (ℤ × ℤ)}
    (hF : ∀ p ∈ F, p.1 ∈ (Nat.cast : ℕ → ℤ) '' A ∧ p.2 ∈ (Nat.cast : ℕ → ℤ) '' A ∧
      p.1 - p.2 = (d : ℤ)) : #F ≤ γ := by
  classical
  let f : ℤ × ℤ → ℕ × ℕ := fun p ↦ (p.1.toNat, p.2.toNat)
  have hf_inj : (F : Set (ℤ × ℤ)).InjOn f := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hfeq
    rcases hF (x₁, y₁) (Finset.mem_coe.mp h1) with ⟨⟨a₁, _, rfl⟩, ⟨b₁, _, rfl⟩, _⟩
    rcases hF (x₂, y₂) (Finset.mem_coe.mp h2) with ⟨⟨a₂, _, rfl⟩, ⟨b₂, _, rfl⟩, _⟩
    have h' := Prod.mk.inj hfeq
    dsimp only [f] at h'; simp only [Int.toNat_natCast] at h'; rw [h'.1, h'.2]
  rw [← Finset.card_image_of_injOn hf_inj]
  refine hN d hd (F.image f) ?_
  rintro ⟨a, b⟩ hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rcases hF (x, y) hxy with ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hsub⟩
  simpa [f] using ⟨ha, hb, by omega⟩

/-- **Integer-embedding bridge**: `(Nat.cast : ℕ → ℤ) '' A` is an additive $\gamma$-Golomb ruler in
`ℤ` if and only if `A` is a natural-number $\gamma$-Golomb ruler in `ℕ`. -/
@[simp]
theorem isAddGolombRuler_image_natCast_iff {A : Set ℕ} {γ : ℕ} :
    IsAddGolombRuler ((Nat.cast : ℕ → ℤ) '' A) γ ↔ IsNatGolombRuler A γ := by
  classical
  refine ⟨fun hZ d hd F hF ↦ ?_, fun hN d hd F hF ↦ ?_⟩
  · let f : ℕ × ℕ → ℤ × ℤ := fun p ↦ (p.1, p.2)
    have hf_inj : Function.Injective f :=
      (Nat.cast_injective (R := ℤ)).prodMap (Nat.cast_injective (R := ℤ))
    rw [← Finset.card_image_of_injective F hf_inj]
    refine hZ (d : ℤ) (Int.ofNat_ne_zero.mpr hd.ne') (F.image f) ?_
    rintro ⟨x, y⟩ hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases hF (a, b) hab with ⟨ha, hb, hsub⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by dsimp only; omega⟩
  · rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · rw [← Finset.card_image_of_injective F (Equiv.prodComm ℤ ℤ).injective]
      refine card_natCast_preimage_le hN (by omega : 0 < (-d).toNat) ?_
      rintro ⟨x, y⟩ hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rcases hF (a, b) hab with ⟨ha, hb, hsub⟩
      exact ⟨hb, ha, by dsimp only; omega⟩
    · exact (hd rfl).elim
    · exact card_natCast_preimage_le hN (by omega : 0 < d.toNat) fun p hp ↦
        ⟨(hF p hp).1, (hF p hp).2.1, by have := (hF p hp).2.2; omega⟩

/-- **Bridge to `Set.IsAddSidon` on `ℕ`**: a subset `A ⊆ ℕ` is a natural-number $1$-Golomb ruler
if and only if `A` is an additive Sidon set. -/
@[simp]
theorem isNatGolombRuler_one_iff_isAddSidon {A : Set ℕ} :
    IsNatGolombRuler A 1 ↔ IsAddSidon A := by
  rw [← isAddGolombRuler_image_natCast_iff, isAddGolombRuler_one_iff_isAddSidon,
    isAddSidon_iff, isAddSidon_iff]
  refine ⟨fun h a ha b hb c hc d hd habcd ↦ ?_, fun h ↦ ?_⟩
  · rcases h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ (by exact_mod_cast habcd) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
    · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ habcd
    rcases h ha hb hc hd (by exact_mod_cast habcd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

section Basic

variable {A B : Set ℕ} {γ γ₁ γ₂ : ℕ}

private lemma image_natCast_image_add_right (A : Set ℕ) (c : ℕ) :
    (Nat.cast : ℕ → ℤ) '' ((· + c) '' A) = (c : ℤ) +ᵥ ((Nat.cast : ℕ → ℤ) '' A) := by
  ext z
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨(a : ℤ), ⟨a, ha, rfl⟩, by push_cast; ring⟩,
    by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a + c, ⟨a, ha, rfl⟩, by push_cast; ring⟩⟩

/-- Subsets of natural-number $\gamma$-Golomb rulers are natural-number $\gamma$-Golomb
rulers. -/
theorem IsNatGolombRuler.mono (hAB : A ⊆ B) (hB : IsNatGolombRuler B γ) :
    IsNatGolombRuler A γ :=
  fun d hd F hF ↦ hB d hd F fun p hp ↦ ⟨hAB (hF p hp).1, hAB (hF p hp).2.1, (hF p hp).2.2⟩

/-- Enlarging the multiplicity bound preserves the natural-number $\gamma$-Golomb ruler
property. -/
theorem IsNatGolombRuler.mono_bound (hγ : γ₁ ≤ γ₂) (hA : IsNatGolombRuler A γ₁) :
    IsNatGolombRuler A γ₂ :=
  fun d hd F hF ↦ (hA d hd F hF).trans hγ

/-- The empty subset of `ℕ` is a natural-number $\gamma$-Golomb ruler for every `γ`. -/
@[simp]
theorem isNatGolombRuler_empty : IsNatGolombRuler (∅ : Set ℕ) γ := by
  rw [← isAddGolombRuler_image_natCast_iff, Set.image_empty]
  exact isAddGolombRuler_empty

/-- Every subsingleton subset of `ℕ` is a natural-number $\gamma$-Golomb ruler for every `γ`. -/
theorem Subsingleton.isNatGolombRuler (hA : A.Subsingleton) : IsNatGolombRuler A γ :=
  isAddGolombRuler_image_natCast_iff.mp (hA.image _).isAddGolombRuler

/-- Every singleton subset of `ℕ` is a natural-number $\gamma$-Golomb ruler for every `γ`. -/
@[simp]
theorem isNatGolombRuler_singleton (a : ℕ) : IsNatGolombRuler ({a} : Set ℕ) γ :=
  subsingleton_singleton.isNatGolombRuler

/-- A subset of `ℕ` is a natural-number $0$-Golomb ruler if and only if it is a
subsingleton. -/
@[simp]
theorem isNatGolombRuler_zero_iff : IsNatGolombRuler A 0 ↔ A.Subsingleton := by
  rw [← isAddGolombRuler_image_natCast_iff, isAddGolombRuler_zero_iff]
  exact ⟨fun h a ha b hb ↦ Nat.cast_injective (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩), fun h ↦ h.image _⟩

/-- Shifting a natural-number $\gamma$-Golomb ruler upward by `c` preserves the
$\gamma$-Golomb ruler property. -/
theorem IsNatGolombRuler.image_add_right (hA : IsNatGolombRuler A γ) (c : ℕ) :
    IsNatGolombRuler ((· + c) '' A) γ := by
  rw [← isAddGolombRuler_image_natCast_iff, image_natCast_image_add_right] at *
  exact hA.vadd_set (c : ℤ)

/-- An upward translate `(· + c) '' A` in `ℕ` is a $\gamma$-Golomb ruler if and only if `A`
is. -/
@[simp]
theorem isNatGolombRuler_image_add_right_iff (c : ℕ) :
    IsNatGolombRuler ((· + c) '' A) γ ↔ IsNatGolombRuler A γ := by
  rw [← isAddGolombRuler_image_natCast_iff, image_natCast_image_add_right,
    isAddGolombRuler_vadd_set, isAddGolombRuler_image_natCast_iff]

private lemma image_add_image_sub_cancel {A : Set ℕ} {c : ℕ} (hc : ∀ a ∈ A, c ≤ a) :
    (· + c) '' ((· - c) '' A) = A := by
  ext a
  simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rwa [Nat.sub_add_cancel (hc b hb)],
    fun ha ↦ ⟨a - c, ⟨a, ha, rfl⟩, Nat.sub_add_cancel (hc a ha)⟩⟩

/-- Shifting a natural-number $\gamma$-Golomb ruler downward by `c` (when every element is at
least `c`) preserves the $\gamma$-Golomb ruler property. -/
theorem IsNatGolombRuler.image_sub_right (hA : IsNatGolombRuler A γ) {c : ℕ}
    (hc : ∀ a ∈ A, c ≤ a) : IsNatGolombRuler ((· - c) '' A) γ := by
  rw [← isNatGolombRuler_image_add_right_iff c, image_add_image_sub_cancel hc]
  exact hA

/-- When every element of `A` is at least `c`, the downward translate `(· - c) '' A` is a
natural-number $\gamma$-Golomb ruler if and only if `A` is. -/
theorem isNatGolombRuler_image_sub_right_iff {c : ℕ} (hc : ∀ a ∈ A, c ≤ a) :
    IsNatGolombRuler ((· - c) '' A) γ ↔ IsNatGolombRuler A γ :=
  ⟨fun h ↦ (image_add_image_sub_cancel hc) ▸ h.image_add_right c, fun h ↦ h.image_sub_right hc⟩

/-- Reflecting a bounded natural-number $\gamma$-Golomb ruler via `M - ·` preserves the
$\gamma$-Golomb ruler property. -/
theorem IsNatGolombRuler.image_sub_left (hA : IsNatGolombRuler A γ) {M : ℕ}
    (hM : ∀ a ∈ A, a ≤ M) : IsNatGolombRuler ((M - ·) '' A) γ := by
  rw [← isAddGolombRuler_image_natCast_iff] at hA ⊢
  have himg : (Nat.cast : ℕ → ℤ) '' ((M - ·) '' A) =
      (M : ℤ) +ᵥ (-((Nat.cast : ℕ → ℤ) '' A)) := by
    ext z; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_neg, vadd_eq_add]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              exact ⟨-(a : ℤ), ⟨a, ha, by simp⟩, by have := hM a ha; omega⟩,
      by rintro ⟨_, ⟨a, ha, _⟩, rfl⟩; exact ⟨M - a, ⟨a, ha, rfl⟩, by have := hM a ha; omega⟩⟩
  rw [himg, isAddGolombRuler_vadd_set, isAddGolombRuler_neg]; exact hA

/-- When every element of `A` is at most `M`, the reflection `(M - ·) '' A` is a
natural-number $\gamma$-Golomb ruler if and only if `A` is. -/
theorem isNatGolombRuler_image_sub_left_iff {M : ℕ} (hM : ∀ a ∈ A, a ≤ M) :
    IsNatGolombRuler ((M - ·) '' A) γ ↔ IsNatGolombRuler A γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_sub_left hM⟩
  have himg : (M - ·) '' ((M - ·) '' A) = A := by
    ext a; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rwa [Nat.sub_sub_self (hM b hb)],
      fun ha ↦ ⟨M - a, ⟨a, ha, rfl⟩, Nat.sub_sub_self (hM a ha)⟩⟩
  rw [← himg]; exact h.image_sub_left (by rintro _ ⟨a, _, rfl⟩; exact Nat.sub_le M a)

/-- A finite subset `A : Finset ℕ` is a natural-number $\gamma$-Golomb ruler if and only if
every positive difference `d > 0` has `#((A ×ˢ A).filter fun p ↦ p.1 - p.2 = d) ≤ γ`. -/
theorem isNatGolombRuler_coe_iff {A : Finset ℕ} {γ : ℕ} :
    IsNatGolombRuler (A : Set ℕ) γ ↔
      ∀ d : ℕ, 0 < d → #((A ×ˢ A).filter fun p ↦ p.1 - p.2 = d) ≤ γ := by
  refine ⟨fun h d hd ↦ h d hd _ fun p hp ↦ ?_, fun h d hd F hF ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · refine (Finset.card_le_card fun p hp ↦ ?_).trans (h d hd)
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(hF p hp).1, (hF p hp).2.1⟩, (hF p hp).2.2⟩

/-- Truncated-subtraction-free finite-set characterization of `Set.IsNatGolombRuler`. -/
theorem isNatGolombRuler_coe_iff_add {A : Finset ℕ} {γ : ℕ} :
    IsNatGolombRuler (A : Set ℕ) γ ↔
      ∀ d : ℕ, 0 < d → #((A ×ˢ A).filter fun p ↦ p.2 + d = p.1) ≤ γ := by
  rw [isNatGolombRuler_coe_iff]
  refine forall₂_congr fun d _ ↦ ?_
  rw [show ((A ×ˢ A).filter fun p ↦ p.1 - p.2 = d) = ((A ×ˢ A).filter fun p ↦ p.2 + d = p.1) by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩]

/-- Ordered-pair finite-set characterization of `Set.IsNatGolombRuler`. -/
theorem isNatGolombRuler_coe_iff_lt {A : Finset ℕ} {γ : ℕ} :
    IsNatGolombRuler (A : Set ℕ) γ ↔
      ∀ d : ℕ, 0 < d → #((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 = d) ≤ γ := by
  rw [isNatGolombRuler_coe_iff]
  refine forall₂_congr fun d _ ↦ ?_
  have hcard : #((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 = d) =
      #((A ×ˢ A).filter fun p ↦ p.1 - p.2 = d) :=
    Finset.card_equiv (Equiv.prodComm ℕ ℕ) fun ⟨a, b⟩ ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap]
      exact ⟨fun ⟨⟨ha, hb⟩, _, hsub⟩ ↦ ⟨⟨hb, ha⟩, hsub⟩,
        fun ⟨⟨hb, ha⟩, hsub⟩ ↦ ⟨⟨ha, hb⟩, by omega, hsub⟩⟩
  rw [hcard]

/-- Ordered-pair membership characterization of `Set.IsNatGolombRuler` on `A : Finset ℕ`. -/
theorem isNatGolombRuler_coe_iff_ordered {A : Finset ℕ} {γ : ℕ} :
    IsNatGolombRuler (A : Set ℕ) γ ↔
      ∀ p ∈ A ×ˢ A, p.2 < p.1 → #((A ×ˢ A).filter fun q ↦ q.1 - q.2 = p.1 - p.2) ≤ γ := by
  rw [isNatGolombRuler_coe_iff]
  refine ⟨fun h p _ hlt ↦ h (p.1 - p.2) (Nat.sub_pos_of_lt hlt), fun h d hd ↦ ?_⟩
  rcases ((A ×ˢ A).filter fun p ↦ p.1 - p.2 = d).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · simp [hemp]
  · simp only [Finset.mem_filter, Finset.mem_product] at hp
    simpa [hp.2] using h p (Finset.mem_product.mpr hp.1) (by omega)

/-- Whether a finite subset of `ℕ` is a natural-number $\gamma$-Golomb ruler is decidable. -/
instance IsNatGolombRuler.instDecidable {A : Finset ℕ} {γ : ℕ} :
    Decidable (IsNatGolombRuler (A : Set ℕ) γ) :=
  decidable_of_iff
    (∀ p ∈ A ×ˢ A, p.2 < p.1 → #((A ×ˢ A).filter fun q ↦ q.1 - q.2 = p.1 - p.2) ≤ γ)
    isNatGolombRuler_coe_iff_ordered.symm

/-- A directed union of natural-number $\gamma$-Golomb rulers is a natural-number
$\gamma$-Golomb ruler. -/
theorem isNatGolombRuler_iUnion_of_directed {ι : Sort*} {f : ι → Set ℕ}
    (hdir : Directed (· ⊆ ·) f) (hf : ∀ i, IsNatGolombRuler (f i) γ) :
    IsNatGolombRuler (⋃ i, f i) γ := by
  rw [← isAddGolombRuler_image_natCast_iff, Set.image_iUnion]
  refine isAddGolombRuler_iUnion_of_directed ?_ fun i ↦
    isAddGolombRuler_image_natCast_iff.mpr (hf i)
  intro i j
  obtain ⟨k, hik, hjk⟩ := hdir i j
  exact ⟨k, Set.image_mono hik, Set.image_mono hjk⟩

/-- A monotone union of natural-number $\gamma$-Golomb rulers over a directed preorder is a
natural-number $\gamma$-Golomb ruler. -/
theorem isNatGolombRuler_iUnion_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {f : ι → Set ℕ} (hf_mono : Monotone f) (hf : ∀ i, IsNatGolombRuler (f i) γ) :
    IsNatGolombRuler (⋃ i, f i) γ :=
  isNatGolombRuler_iUnion_of_directed hf_mono.directed_le hf

end Basic

end Nat

section Witnesses

/-- Non-vacuity and sharpness witness: `{0, 1, 2}` is a natural-number $2$-Golomb ruler that is
not a $1$-Golomb ruler. -/
theorem exists_isNatGolombRuler_two_not_one :
    ∃ A : Finset ℕ, #A = 3 ∧ IsNatGolombRuler (A : Set ℕ) 2 ∧ ¬ IsNatGolombRuler (A : Set ℕ) 1 :=
  ⟨{0, 1, 2}, by decide⟩

/-- Non-vacuity witness: `{0, 1, 4, 6}` is a $4$-element natural-number $1$-Golomb ruler. -/
theorem exists_isNatGolombRuler_one :
    ∃ A : Finset ℕ, #A = 4 ∧ IsNatGolombRuler (A : Set ℕ) 1 :=
  ⟨{0, 1, 4, 6}, by decide⟩

/-- Non-vacuity and sharpness witness in `ℤ`: `{0, 1, 2}` is an additive $2$-Golomb ruler that
is not an additive $1$-Golomb ruler. -/
theorem exists_isAddGolombRuler_int :
    ∃ A : Finset ℤ, #A = 3 ∧ IsAddGolombRuler (A : Set ℤ) 2 ∧ ¬ IsAddGolombRuler (A : Set ℤ) 1 :=
  ⟨{0, 1, 2}, by decide⟩

/-- Non-vacuity and sharpness witness in `ℚˣ`: `{1, 2, 4}` is a multiplicative $2$-Golomb ruler
that is not a multiplicative $1$-Golomb ruler. -/
theorem exists_isMulGolombRuler_ratUnits :
    ∃ A : Finset ℚˣ, #A = 3 ∧ IsMulGolombRuler (A : Set ℚˣ) 2 ∧
      ¬ IsMulGolombRuler (A : Set ℚˣ) 1 := by
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let u4 : ℚˣ := Units.mk0 4 (by norm_num)
  let A : Finset ℚˣ := {1, u2, u4}
  have h12 : (1 : ℚˣ) ≠ u2 := by simp [u2, Units.ext_iff]
  have h14 : (1 : ℚˣ) ≠ u4 := by simp [u4, Units.ext_iff]
  have h24 : u2 ≠ u4 := by simp [u2, u4, Units.ext_iff]
  have hcard : #A = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h14]),
      Finset.card_insert_of_notMem (by simp [h24]), Finset.card_singleton]
  refine ⟨A, hcard, fun g hg F hF ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra! hgt
    have hinj : (F : Set (ℚˣ × ℚˣ)).InjOn Prod.fst := fun p hp q hq hpq ↦ Prod.ext hpq
      (div_right_inj.mp (hpq ▸ (hF p (Finset.mem_coe.mp hp)).2.2.trans
        (hF q (Finset.mem_coe.mp hq)).2.2.symm))
    have himg_eq : F.image Prod.fst = A := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact (hF p hp).1)
      (by rw [Finset.card_image_of_injOn hinj, hcard]; omega)
    have hmem1 : (1 : ℚˣ) ∈ F.image Prod.fst := by rw [himg_eq]; simp [A]
    have hmem4 : u4 ∈ F.image Prod.fst := by rw [himg_eq]; simp [A]
    rcases Finset.mem_image.mp hmem1 with ⟨p₁, hp₁F, hp₁1⟩
    rcases Finset.mem_image.mp hmem4 with ⟨p₄, hp₄F, hp₄4⟩
    have h4mul : (p₄.2 : ℚ) = 4 * (p₁.2 : ℚ) := by
      have h1d := congrArg Units.val (hF p₁ hp₁F).2.2
      have h4d := congrArg Units.val (hF p₄ hp₄F).2.2
      rw [hp₁1] at h1d; rw [hp₄4] at h4d
      have hrat : (4 : ℚ) / (p₄.2 : ℚ) = 1 / (p₁.2 : ℚ) := by simpa [u4] using h4d.trans h1d.symm
      have hp1_ne : (p₁.2 : ℚ) ≠ 0 := p₁.2.ne_zero
      have hp4_ne : (p₄.2 : ℚ) ≠ 0 := p₄.2.ne_zero
      field_simp at hrat; linarith
    have hp1_mem : p₁.2 = 1 ∨ p₁.2 = u2 ∨ p₁.2 = u4 := by simpa [A] using (hF p₁ hp₁F).2.1
    have hp4_mem : p₄.2 = 1 ∨ p₄.2 = u2 ∨ p₄.2 = u4 := by simpa [A] using (hF p₄ hp₄F).2.1
    have hp1_val : (p₁.2 : ℚ) = 1 := by
      rcases hp1_mem with h1 | h1 | h1 <;> rcases hp4_mem with h4 | h4 | h4 <;>
        rw [h1, h4] at h4mul <;> simp only [h1, Units.val_one, Units.val_mk0, u2, u4] at h4mul ⊢ <;>
        linarith
    have hg1 : (g : ℚ) = 1 := by
      have h1d := congrArg Units.val (hF p₁ hp₁F).2.2
      rw [hp₁1] at h1d; simp [hp1_val] at h1d; exact h1d.symm
    exact hg (Units.ext hg1)
  · have hle := h1 u2 h12.symm {(u2, 1), (u4, u2)} fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _,
          div_one u2⟩
      · rw [Finset.mem_singleton.mp hp']
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Units.ext (by simp [u2, u4]; norm_num)⟩
    rw [Finset.card_pair (fun h ↦ h24 (Prod.mk.inj h).1)] at hle; omega

end Witnesses

end Set

/-! ### 3. Caicedo–Martos–Trujillo Generalized Erdős–Turán Upper Bounds -/

namespace Finset

section UpperBound

private lemma sq_card_eq_card_add_two_mul_card_lt (S : Finset ℕ) :
    #S ^ 2 = #S + 2 * #{x ∈ S ×ˢ S | x.1 < x.2} := by
  set u : Finset (ℕ × ℕ) := {x ∈ S ×ˢ S | x.1 < x.2}
  set v : Finset (ℕ × ℕ) := {x ∈ S ×ˢ S | x.2 < x.1}
  have disj : Disjoint u v := by grind [disjoint_left]
  have union : u.disjUnion v disj = S.offDiag := by grind
  have swap : #u = #v := Finset.card_equiv (Equiv.prodComm ℕ ℕ) (by grind)
  have hcard : #u + #v = #S * #S - #S := by rw [← card_disjUnion u v disj, union, offDiag_card]
  have hle : #S ≤ #S * #S := Nat.le_mul_self #S
  have hsq : #S ^ 2 = #S * #S := sq #S
  omega

/-- **Caicedo–Martos–Trujillo windowed inequality**: if `A ⊆ Finset.range N` is a
natural-number $\gamma$-Golomb ruler and `1 ≤ m`, then
`m * #A ^ 2 ≤ (N + m - 1) * (#A + γ * (m - 1))`. -/
theorem mul_card_sq_le_golomb_erdos_turan {γ N m : ℕ} (hm : 1 ≤ m)
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    m * #A ^ 2 ≤ (N + m - 1) * (#A + γ * (m - 1)) := by
  let M := N + m - 1
  let W (j : ℕ) : Finset ℕ := A.filter fun a ↦ a ≤ j ∧ j < a + m
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 < p.1 + m
  have h_filter_a : ∀ a ∈ A, #{j ∈ range M | a ≤ j ∧ j < a + m} = m := fun a ha ↦ by
    have haN : a < N := mem_range.mp (hAN ha)
    rw [show {j ∈ range M | a ≤ j ∧ j < a + m} = Ico a (a + m) by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico,
      Nat.add_sub_cancel_left]
  have h_sum_W : ∑ j ∈ range M, #(W j) = m * #A := by
    simp_rw [W, card_filter]; rw [sum_comm]; simp_rw [← card_filter]
    rw [sum_congr rfl h_filter_a, sum_const, smul_eq_mul, mul_comm]
  have h_filter_W (j : ℕ) :
      {x ∈ W j ×ˢ W j | x.1 < x.2} = {p ∈ P | p.2 ≤ j ∧ j < p.1 + m} := by
    ext ⟨a, b⟩; simp only [W, P, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨ha, _, hjam⟩, hb, hbj, _⟩, hab⟩ ↦ ⟨⟨⟨ha, hb⟩, hab, by omega⟩, hbj, hjam⟩,
      fun ⟨⟨⟨ha, hb⟩, hab, _⟩, hbj, hjam⟩ ↦ ⟨⟨⟨ha, by omega, hjam⟩, hb, hbj, by omega⟩, hab⟩⟩
  have h_sum_pairs :
      ∑ j ∈ range M, #{x ∈ W j ×ˢ W j | x.1 < x.2} = ∑ p ∈ P, (p.1 + m - p.2) := by
    simp_rw [h_filter_W, card_filter]; rw [sum_comm]; simp_rw [← card_filter]
    refine sum_congr rfl fun ⟨a, b⟩ hp ↦ ?_
    simp only [P, mem_filter, mem_product] at hp
    have haN : a < N := mem_range.mp (hAN hp.1.1)
    rw [show {j ∈ range M | b ≤ j ∧ j < a + m} = Ico b (a + m) by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]
  have h_fiber :
      ∑ p ∈ P, (p.1 + m - p.2) =
        ∑ d ∈ Ico 1 m, ∑ _p ∈ P.filter (fun p ↦ p.2 - p.1 = d), (m - d) := by
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ p.2 - p.1) (P : Set (ℕ × ℕ)) (Ico 1 m : Set ℕ) :=
      fun ⟨a, b⟩ hp ↦ by
        simp only [P, mem_coe, mem_filter, mem_product] at hp
        simp only [mem_coe, mem_Ico]; omega
    rw [← sum_fiberwise_of_maps_to hmaps (fun p ↦ p.1 + m - p.2)]
    exact sum_congr rfl fun d _ ↦ sum_congr rfl fun p hp ↦ by
      simp only [P, mem_filter, mem_product] at hp; omega
  have h_two_sum : 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ γ * (m * (m - 1)) := by
    have hsum_le : ∑ p ∈ P, (p.1 + m - p.2) ≤ ∑ d ∈ Ico 1 m, γ * (m - d) := by
      rw [h_fiber]
      refine sum_le_sum fun d hd ↦ ?_
      rw [sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right (m - d) ((card_le_card fun p hp ↦ ?_).trans
        (Set.isNatGolombRuler_coe_iff_lt.mp hA d (mem_Ico.mp hd).1))
      simp only [P, mem_filter, mem_product] at hp ⊢; exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
    have hIco_sum : ∑ d ∈ Ico 1 m, (m - d) = ∑ k ∈ range m, k := by
      have h1 : ∑ d ∈ Ico 1 m, (m - d) = ∑ k ∈ Ico 1 m, k :=
        sum_nbij' (fun d ↦ m - d) (fun k ↦ m - k)
          (fun d hd ↦ by simp only [mem_Ico] at hd ⊢; omega)
          (fun k hk ↦ by simp only [mem_Ico] at hk ⊢; omega)
          (fun d hd ↦ by simp only [mem_Ico] at hd; omega)
          (fun k hk ↦ by simp only [mem_Ico] at hk; omega) (fun _ _ ↦ rfl)
      rw [h1, ← show insert 0 (Ico 1 m) = range m by
        ext k; simp only [mem_insert, mem_Ico, mem_range]; omega, sum_insert (by simp), zero_add]
    have h2 : 2 * ∑ k ∈ range m, k = m * (m - 1) := by rw [mul_comm 2 _, sum_range_id_mul_two m]
    calc 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ 2 * (γ * ∑ k ∈ range m, k) :=
          Nat.mul_le_mul_left 2 (hsum_le.trans_eq (by rw [← mul_sum, hIco_sum]))
      _ = γ * (m * (m - 1)) := by rw [← mul_assoc, mul_comm 2 γ, mul_assoc, h2]
  have h_sum_sq : ∑ j ∈ range M, #(W j) ^ 2 ≤ m * (#A + γ * (m - 1)) := by
    simp_rw [sq_card_eq_card_add_two_mul_card_lt]
    rw [sum_add_distrib, ← mul_sum, h_sum_W, h_sum_pairs]
    calc m * #A + 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ m * #A + γ * (m * (m - 1)) :=
          Nat.add_le_add_left h_two_sum _
      _ = m * (#A + γ * (m - 1)) := by ring
  have h_cs : (m * #A) ^ 2 ≤ M * ∑ j ∈ range M, #(W j) ^ 2 := by
    simpa [h_sum_W] using sum_mul_sq_le_sq_mul_sq (range M) 1 (fun j ↦ #(W j))
  have h_mul : m * (m * #A ^ 2) ≤ m * (M * (#A + γ * (m - 1))) := by
    calc m * (m * #A ^ 2) = (m * #A) ^ 2 := by ring
      _ ≤ M * ∑ j ∈ range M, #(W j) ^ 2 := h_cs
      _ ≤ M * (m * (#A + γ * (m - 1))) := Nat.mul_le_mul_left M h_sum_sq
      _ = m * (M * (#A + γ * (m - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left h_mul hm

/-- **Caicedo–Martos–Trujillo interval bound**: for `1 ≤ γ` and any natural-number
$\gamma$-Golomb ruler `A ⊆ Finset.range N`,
`(#A : ℝ) < ((γ : ℝ) * N) ^ (1 / 2 : ℝ) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1`. -/
theorem card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler {γ N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) < ((γ : ℝ) * N) ^ (1 / 2 : ℝ) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hAN)
    simp [hA0]
  have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hγN_nonneg : (0 : ℝ) ≤ (γ : ℝ) * N := by positivity
  let u : ℝ := ((γ : ℝ) * N) ^ (1 / 4 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hγ hN) (by norm_num)
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = ((γ : ℝ) * N) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hγN_nonneg]; norm_num
  have hu4 : u ^ 4 = (γ : ℝ) * N := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hγN_nonneg]; norm_num
  rw [← hu2]
  rcases lt_or_ge (u ^ 3) (γ : ℝ) with hsmall | _
  · have hNu : (N : ℝ) < u := by
      have hmul : (γ : ℝ) * N < (γ : ℝ) * u := by
        calc
          (γ : ℝ) * N = u ^ 4 := hu4.symm
          _ = u ^ 3 * u := by ring
          _ < (γ : ℝ) * u := mul_lt_mul_of_pos_right hsmall hu0
      exact lt_of_mul_lt_mul_left hmul hγ_pos.le
    have hAN_card : (#A : ℝ) ≤ N := by exact_mod_cast (card_le_card hAN).trans_eq (card_range N)
    nlinarith
  · let k : ℕ := ⌊u ^ 3 / (γ : ℝ)⌋₊
    let t : ℝ := (k : ℝ)
    let s : ℝ := u ^ 3 / (γ : ℝ) - t
    let z : ℝ := (γ : ℝ) * t
    have ht_le : t ≤ u ^ 3 / (γ : ℝ) := Nat.floor_le (by positivity)
    have hu3_lt : u ^ 3 / (γ : ℝ) < t + 1 := Nat.lt_floor_add_one (u ^ 3 / (γ : ℝ))
    have hs0 : 0 ≤ s := sub_nonneg.mpr ht_le
    have hs1 : 0 < 1 - s := by linarith
    have hz_nonneg : 0 ≤ z := mul_nonneg hγ_pos.le (Nat.cast_nonneg k)
    have hz_eq : z = u ^ 3 - (γ : ℝ) * s := by
      dsimp only [z, s]; field_simp [hγ_pos.ne']; ring
    have het_nat := mul_card_sq_le_golomb_erdos_turan (Nat.le_add_left 1 k) hAN hA
    rw [Nat.add_succ_sub_one, Nat.add_succ_sub_one] at het_nat
    have het : (z + (γ : ℝ)) * (#A : ℝ) ^ 2 ≤ (u ^ 4 + z) * ((#A : ℝ) + z) := by
      have hcast : ((k + 1 : ℕ) : ℝ) * (#A : ℝ) ^ 2 ≤
          ((N + k : ℕ) : ℝ) * ((#A + γ * k : ℕ) : ℝ) := by exact_mod_cast het_nat
      push_cast at hcast
      calc (z + (γ : ℝ)) * (#A : ℝ) ^ 2 = (γ : ℝ) * ((t + 1) * (#A : ℝ) ^ 2) := by
            dsimp only [z]; ring
        _ ≤ (γ : ℝ) * ((N + t) * ((#A : ℝ) + (γ : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hcast hγ_pos.le
        _ = (u ^ 4 + z) * ((#A : ℝ) + z) := by
            dsimp only [z]; linear_combination -((#A : ℝ) + (γ : ℝ) * t) * hu4
    by_contra! hge
    let d : ℝ := (#A : ℝ) - (u ^ 2 + u + 1)
    have hd0 : 0 ≤ d := sub_nonneg.mpr hge
    have h_pos : 0 < (z + (γ : ℝ)) * (#A : ℝ) ^ 2 - (u ^ 4 + z) * ((#A : ℝ) + z) := by
      have h_id : (z + (γ : ℝ)) * (#A : ℝ) ^ 2 - (u ^ 4 + z) * ((#A : ℝ) + z) =
          u ^ 5 + (γ : ℝ) * (1 - s) * (u ^ 2 + u + 1) ^ 2 +
            (γ : ℝ) * s * (z + u ^ 4 + u ^ 3 + u ^ 2 + u + 1) +
            d * (2 * u ^ 5 + u ^ 4 + u ^ 3 + 2 * (γ : ℝ) * (1 - s) * (u ^ 2 + u + 1) +
              (γ : ℝ) * s + (z + (γ : ℝ)) * d) := by
        rw [show (#A : ℝ) = u ^ 2 + u + 1 + d by dsimp only [d]; ring, hz_eq]; ring
      rw [h_id]; positivity
    linarith

/-- Square-root spelling of
`Finset.card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler`. -/
theorem card_lt_sqrt_add_rpow_quarter_add_one_of_isNatGolombRuler {γ N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) < Real.sqrt ((γ : ℝ) * N) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1 := by
  rw [Real.sqrt_eq_rpow]
  exact card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler hγ hAN hA

private lemma rpow_half_add_rpow_quarter_add_one_le_three_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    x ^ (1 / 2 : ℝ) + x ^ (1 / 4 : ℝ) + 1 ≤ 3 * Real.sqrt x := by
  let u : ℝ := x ^ (1 / 4 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hu2 : u ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (by linarith)]; norm_num
  rw [Real.sqrt_eq_rpow, ← hu2]; nlinarith

/-- Strict `3 * √(γ N)` upper bound for a natural-number $\gamma$-Golomb ruler in
`Finset.range N` with `1 ≤ γ` and `1 ≤ N`. -/
theorem card_lt_three_mul_sqrt_of_isNatGolombRuler {γ N : ℕ} (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) < 3 * Real.sqrt ((γ : ℝ) * N) :=
  (card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler hγ hAN hA).trans_le
    (rpow_half_add_rpow_quarter_add_one_le_three_mul_sqrt
      (by exact_mod_cast Nat.mul_pos hγ hN))

/-- Non-strict `3 * √(γ N)` upper bound for a natural-number $\gamma$-Golomb ruler in
`Finset.range N` for `1 ≤ γ` and all `N : ℕ`. -/
theorem card_le_three_mul_sqrt_of_isNatGolombRuler {γ N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) ≤ 3 * Real.sqrt ((γ : ℝ) * N) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hAN)
    simp [hA0]
  · exact (card_lt_three_mul_sqrt_of_isNatGolombRuler hγ (Nat.pos_of_ne_zero hN0) hAN hA).le

private lemma exists_shift_range_of_subset_Ico {γ L N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Ico L (L + N)) (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    ∃ A' : Finset ℕ, A' ⊆ Finset.range N ∧ #A' = #A ∧ Set.IsNatGolombRuler (A' : Set ℕ) γ := by
  refine ⟨A.image (· - L), fun x hx ↦ ?_, card_image_of_injOn fun a ha b hb hab ↦ ?_, ?_⟩
  · rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    have := mem_Ico.mp (hsub ha); rw [mem_range]; omega
  · have := (mem_Ico.mp (hsub (mem_coe.mp ha))).1
    have := (mem_Ico.mp (hsub (mem_coe.mp hb))).1; omega
  · rw [Finset.coe_image]
    exact hA.image_sub_right fun a ha ↦ (mem_Ico.mp (hsub (mem_coe.mp ha))).1

/-- Translation-invariant diameter form of the Caicedo–Martos–Trujillo upper bound: if `A` is a
nonempty natural-number $\gamma$-Golomb ruler with `A.max' hne - A.min' hne < N` and `1 ≤ γ`,
then `(#A : ℝ) < ((γ : ℝ) * N) ^ (1 / 2 : ℝ) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1`. -/
theorem card_lt_rpow_of_isNatGolombRuler_of_max_sub_min_lt {γ N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hne : A.Nonempty) (hdiam : A.max' hne - A.min' hne < N)
    (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) < ((γ : ℝ) * N) ^ (1 / 2 : ℝ) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1 := by
  have hsub : A ⊆ Finset.Ico (A.min' hne) (A.min' hne + N) := fun a ha ↦ mem_Ico.mpr
    ⟨min'_le A a ha, by have := le_max' A a ha; omega⟩
  obtain ⟨A', hA'_sub, hA'_card, hA'_gol⟩ := exists_shift_range_of_subset_Ico hsub hA
  exact hA'_card ▸ card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler hγ hA'_sub hA'_gol

/-- Translation-invariant `3 * √(γ N)` diameter bound for nonempty natural-number
$\gamma$-Golomb rulers. -/
theorem card_lt_three_mul_sqrt_of_isNatGolombRuler_of_max_sub_min_lt {γ N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hne : A.Nonempty) (hdiam : A.max' hne - A.min' hne < N)
    (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) < 3 * Real.sqrt ((γ : ℝ) * N) :=
  (card_lt_rpow_of_isNatGolombRuler_of_max_sub_min_lt hγ hne hdiam hA).trans_le
    (rpow_half_add_rpow_quarter_add_one_le_three_mul_sqrt
      (by exact_mod_cast Nat.mul_pos hγ (by omega : 1 ≤ N)))

/-- Shifted-interval Caicedo–Martos–Trujillo upper bound for `A ⊆ Finset.Ico L (L + N)`. -/
theorem card_le_rpow_of_isNatGolombRuler_of_subset_Ico {γ L N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hsub : A ⊆ Finset.Ico L (L + N))
    (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) ≤ ((γ : ℝ) * N) ^ (1 / 2 : ℝ) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1 := by
  obtain ⟨A', hA'_sub, hA'_card, hA'_gol⟩ := exists_shift_range_of_subset_Ico hsub hA
  exact hA'_card ▸
    (card_lt_rpow_half_add_rpow_quarter_add_one_of_isNatGolombRuler hγ hA'_sub hA'_gol).le

/-- Shifted-interval `3 * √(γ N)` upper bound for `A ⊆ Finset.Ico L (L + N)` for all
`L, N : ℕ`. -/
theorem card_le_three_mul_sqrt_of_isNatGolombRuler_of_subset_Ico {γ L N : ℕ} (hγ : 1 ≤ γ)
    {A : Finset ℕ} (hsub : A ⊆ Finset.Ico L (L + N))
    (hA : Set.IsNatGolombRuler (A : Set ℕ) γ) :
    (#A : ℝ) ≤ 3 * Real.sqrt ((γ : ℝ) * N) := by
  obtain ⟨A', hA'_sub, hA'_card, hA'_gol⟩ := exists_shift_range_of_subset_Ico hsub hA
  exact hA'_card ▸ card_le_three_mul_sqrt_of_isNatGolombRuler hγ hA'_sub hA'_gol

end UpperBound

end Finset

namespace Set

section UpperBoundSet

private lemma exists_finset_inter_Ico {γ : ℕ} {A : Set ℕ} (hA : IsNatGolombRuler A γ) (L N : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.Ico L (L + N) ∧ #F = (A ∩ Set.Ico L (L + N)).ncard ∧
      IsNatGolombRuler (F : Set ℕ) γ := by
  have hfin : (A ∩ Set.Ico L (L + N)).Finite :=
    (Set.finite_Ico L (L + N)).subset Set.inter_subset_right
  exact ⟨hfin.toFinset, fun _ ha ↦ Finset.mem_Ico.mpr (hfin.mem_toFinset.mp ha).2,
    by rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset],
    hA.mono fun _ ha ↦ (hfin.mem_toFinset.mp ha).1⟩

/-- Infinite-set interval-intersection upper bound: for any `A : Set ℕ` satisfying
`A.IsNatGolombRuler γ` with `1 ≤ γ` and any `L, N : ℕ`,
`((A ∩ Set.Ico L (L + N)).ncard : ℝ)` is at most `((γ : ℝ) * N) ^ (1 / 2 : ℝ) +
((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1`. -/
theorem ncard_inter_Ico_le_rpow_of_isNatGolombRuler {γ : ℕ} (hγ : 1 ≤ γ)
    {A : Set ℕ} (hA : IsNatGolombRuler A γ) (L N : ℕ) :
    ((A ∩ Set.Ico L (L + N)).ncard : ℝ) ≤
      ((γ : ℝ) * N) ^ (1 / 2 : ℝ) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1 := by
  obtain ⟨F, hsub, hcard, hgol⟩ := exists_finset_inter_Ico hA L N
  exact hcard ▸ Finset.card_le_rpow_of_isNatGolombRuler_of_subset_Ico hγ hsub hgol

/-- Square-root spelling of `Set.ncard_inter_Ico_le_rpow_of_isNatGolombRuler`. -/
theorem ncard_inter_Ico_le_sqrt_add_rpow_of_isNatGolombRuler {γ : ℕ} (hγ : 1 ≤ γ)
    {A : Set ℕ} (hA : IsNatGolombRuler A γ) (L N : ℕ) :
    ((A ∩ Set.Ico L (L + N)).ncard : ℝ) ≤
      Real.sqrt ((γ : ℝ) * N) + ((γ : ℝ) * N) ^ (1 / 4 : ℝ) + 1 := by
  rw [Real.sqrt_eq_rpow]; exact ncard_inter_Ico_le_rpow_of_isNatGolombRuler hγ hA L N

/-- Infinite-set `3 * √(γ N)` interval-intersection upper bound for all `L, N : ℕ`. -/
theorem ncard_inter_Ico_le_three_mul_sqrt_of_isNatGolombRuler {γ : ℕ} (hγ : 1 ≤ γ)
    {A : Set ℕ} (hA : IsNatGolombRuler A γ) (L N : ℕ) :
    ((A ∩ Set.Ico L (L + N)).ncard : ℝ) ≤ 3 * Real.sqrt ((γ : ℝ) * N) := by
  obtain ⟨F, hsub, hcard, hgol⟩ := exists_finset_inter_Ico hA L N
  exact hcard ▸ Finset.card_le_three_mul_sqrt_of_isNatGolombRuler_of_subset_Ico hγ hsub hgol

end UpperBoundSet

end Set

/-! ### 4. Bose–Chowla / Caicedo–Martos–Trujillo Finite-Field Construction -/

namespace Finset

section BoseChowla

private lemma boseChowla_subfield_card {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (g : (GaloisField p (2 * k))ˣ) (hg : ∀ x : (GaloisField p (2 * k))ˣ, x ∈ Subgroup.zpowers g) :
    let E := GaloisField p (2 * k)
    let q : ℕ := p ^ k
    orderOf g = q ^ 2 - 1 ∧
      (∃ Kfin : Finset E, (∀ x, x ∈ Kfin ↔ x ^ q = x) ∧ #Kfin = q) ∧
      (g : E) ∉ {x : E | x ^ q = x} := by
  classical
  let E := GaloisField p (2 * k)
  let instFinE : Fintype E := Fintype.ofFinite E
  let q : ℕ := p ^ k
  have hq2 : 2 ≤ q := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hq_pos : 0 < q := by omega
  have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h4 : 1 ≤ q ^ 2 := by nlinarith
    zify [h4, show 1 ≤ q by omega]; ring
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * k) (by omega)]
    dsimp only [q]; rw [mul_comm, pow_mul]
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcardE]
  let Kfin : Finset E := Finset.univ.filter fun x : E ↦ x ^ q = x
  have hK_le : #Kfin ≤ q := by
    let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < q)
    have hsub : Kfin ⊆ P.roots.toFinset := fun x hx ↦ by
      rw [mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact hx.2
    exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans_eq (Polynomial.natDegree_X_pow_sub_X (by omega : 1 < q))))
  have hK_ge : q ≤ #Kfin := by
    let f : ℕ → E := fun i ↦ ((g ^ ((q + 1) * i) : Eˣ) : E)
    have hf_mem : ∀ i ∈ range (q - 1), f i ∈ Kfin := fun i _ ↦ by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hpow_u : (g ^ ((q + 1) * i)) ^ (q - 1) = 1 := by
        rw [← pow_mul, show (q + 1) * i * (q - 1) = (q ^ 2 - 1) * i by rw [hq2_sub]; ring,
          ← hord, pow_mul, pow_orderOf_eq_one, one_pow]
      have hpow : f i ^ (q - 1) = 1 := by
        dsimp only [f]; rw [← Units.val_pow_eq_pow_val, hpow_u, Units.val_one]
      rw [← Nat.sub_add_cancel hq_pos, pow_add, pow_one, hpow, one_mul]
    have hf_inj : (range (q - 1) : Set ℕ).InjOn f := by
      have hdvd_diff : ∀ a b : ℕ, a ≤ b → b < q - 1 →
          g ^ ((q + 1) * a) = g ^ ((q + 1) * b) → a = b := fun a b hab hblt heq ↦ by
        have h1 : g ^ ((q + 1) * (b - a)) = 1 := by
          apply mul_left_cancel (a := g ^ ((q + 1) * a))
          rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hab, heq, mul_one]
        have hdvd : (q + 1) * (q - 1) ∣ (q + 1) * (b - a) := by
          rw [mul_comm (q + 1), ← hq2_sub, ← hord]; exact orderOf_dvd_of_pow_eq_one h1
        have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt
          (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q + 1) hdvd) (by omega)
        omega
      intro i hi j hj hfeq
      rw [mem_coe, mem_range] at hi hj
      rcases le_total i j with hij | hji
      · exact hdvd_diff i j hij hj (Units.ext hfeq)
      · exact (hdvd_diff j i hji hi (Units.ext hfeq).symm).symm
    have h0_not : (0 : E) ∉ (range (q - 1)).image f := by
      simp only [mem_image, not_exists, not_and]; intro i _ h0; exact Units.ne_zero _ h0
    have hsub : insert (0 : E) ((range (q - 1)).image f) ⊆ Kfin := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨mem_univ _, zero_pow hq_pos.ne'⟩
      · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩; exact hf_mem i hi
    have hcard_ins : #(insert (0 : E) ((range (q - 1)).image f)) = q := by
      rw [card_insert_of_notMem h0_not, card_image_of_injOn hf_inj, card_range]; omega
    exact hcard_ins ▸ card_le_card hsub
  have hg_not_K : (g : E) ∉ {x : E | x ^ q = x} := fun hgK ↦ by
    have hpow1 : g ^ (q - 1) = 1 := by
      apply mul_left_cancel (a := g)
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel hq_pos]
      exact Units.ext hgK
    have hle : q ^ 2 - 1 ≤ q - 1 := Nat.le_of_dvd (by omega) <| by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow1
    have hle' : (q : ℤ) ^ 2 - 1 ≤ (q : ℤ) - 1 := by
      zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega] at hle; exact hle
    nlinarith
  exact ⟨hord, ⟨Kfin, fun x ↦ by simp [Kfin, q], le_antisymm hK_le hK_ge⟩, hg_not_K⟩

private lemma exists_isNatGolombRuler_prime_pow {γ p k : ℕ} (hγ : 1 ≤ γ) [Fact p.Prime]
    (hk : 0 < k) (hmod : p ^ k ≡ 1 [MOD γ]) :
    ∃ B : Finset ℕ, B ⊆ Finset.range (((p ^ k) ^ 2 - 1) / γ) ∧
      #B = p ^ k ∧ Set.IsNatGolombRuler (B : Set ℕ) γ := by
  classical
  let q : ℕ := p ^ k
  let E := GaloisField p (2 * k)
  let instFinE : Fintype E := Fintype.ofFinite E
  have hq2 : 2 ≤ q := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hq_pos : 0 < q := by omega
  have h4 : 4 ≤ q ^ 2 := by nlinarith
  have hq2_pos : 0 < q ^ 2 - 1 := by omega
  have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q ^ 2 by omega, show 1 ≤ q by omega]; ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  obtain ⟨hord, ⟨Kfin, hKfin_mem, hKcard⟩, hg_not_K⟩ := boseChowla_subfield_card hk g hg
  have hord_pos : 0 < orderOf g := by rw [hord]; exact hq2_pos
  let φ : E →+* E := iterateFrobenius E p k
  have hφ : ∀ x : E, φ x = x ^ q := fun x ↦ iterateFrobenius_def p k x
  let K : Set E := {x : E | x ^ q = x}
  have hK_one : (1 : E) ∈ K := one_pow q
  have hK_sub : ∀ {x y : E}, x ∈ K → y ∈ K → x - y ∈ K := fun {x y} hx hy ↦ by
    change φ (x - y) = x - y; rw [φ.map_sub, hφ x, hφ y, hx, hy]
  have hK_mul : ∀ {x y : E}, x ∈ K → y ∈ K → x * y ∈ K := fun {x y} hx hy ↦ by
    change φ (x * y) = x * y; rw [φ.map_mul, hφ x, hφ y, hx, hy]
  have hK_div : ∀ {x y : E}, x ∈ K → y ∈ K → x / y ∈ K := fun {x y} hx hy ↦ by
    change φ (x / y) = x / y; rw [map_div₀, hφ x, hφ y, hx, hy]
  have hK_neg : ∀ {x : E}, x ∈ K → -x ∈ K := fun {x} hx ↦ by
    change φ (-x) = -x; rw [φ.map_neg, hφ x, hx]
  have hγ_dvd_q1 : γ ∣ q - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hmod.symm
  have hγ_dvd : γ ∣ q ^ 2 - 1 := hq2_sub ▸ dvd_mul_of_dvd_left hγ_dvd_q1 (q + 1)
  let M : ℕ := (q ^ 2 - 1) / γ
  have hγM : γ * M = q ^ 2 - 1 := Nat.mul_div_cancel' hγ_dvd
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
    rw [hM0, mul_zero] at hγM; exact hq2_pos.ne hγM
  have hzpow_mem_K : ∀ j : ℤ, (((g ^ M) ^ j : Eˣ) : E) ∈ K := fun j ↦ by
    obtain ⟨r, hr⟩ := hγ_dvd_q1
    have hMq1 : M * (q - 1) = orderOf g * r := by
      calc M * (q - 1) = M * (γ * r) := by rw [hr]
        _ = (γ * M) * r := by ring
        _ = (q ^ 2 - 1) * r := by rw [hγM]
        _ = orderOf g * r := by rw [hord]
    have hwq1 : (g ^ M) ^ (q - 1) = 1 := by
      rw [← pow_mul, hMq1, pow_mul, pow_orderOf_eq_one, one_pow]
    have hzj : ((g ^ M) ^ j) ^ (q - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm j _, zpow_mul, zpow_natCast, hwq1, one_zpow]
    have hval : (((g ^ M) ^ j : Eˣ) : E) ^ (q - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hzj, Units.val_one]
    change (((g ^ M) ^ j : Eˣ) : E) ^ q = (((g ^ M) ^ j : Eˣ) : E)
    rw [← Nat.sub_add_cancel hq_pos, pow_add, pow_one, hval, one_mul]
  have hga_ne : ∀ a ∈ K, (g : E) + a ≠ 0 := fun a ha heq ↦
    hg_not_K ((eq_neg_of_add_eq_zero_left heq) ▸ hK_neg ha)
  let u : ∀ a : E, a ∈ K → Eˣ := fun a ha ↦ Units.mk0 ((g : E) + a) (hga_ne a ha)
  have hex_exp : ∀ a (ha : a ∈ K), ∃ n < q ^ 2 - 1, g ^ n = u a ha := fun a ha ↦ by
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hg (u a ha))
    dsimp only at hm
    exact ⟨m % orderOf g, hord ▸ Nat.mod_lt m hord_pos, by rw [pow_mod_orderOf, hm]⟩
  let e : E → ℕ := fun a ↦ if ha : a ∈ K then Nat.find (hex_exp a ha) else 0
  have he_spec : ∀ {a : E} (ha : a ∈ K), g ^ e a = u a ha := fun {a} ha ↦ by
    simp only [e]; split_ifs; exact (Nat.find_spec (hex_exp a ha)).2
  let b : E → ℕ := fun a ↦ e a % M
  have hb_inj : (Kfin : Set E).InjOn b := by
    intro a₁ ha₁ a₂ ha₂ hbeq
    have ha₁K : a₁ ∈ K := (hKfin_mem a₁).mp (mem_coe.mp ha₁)
    have ha₂K : a₂ ∈ K := (hKfin_mem a₂).mp (mem_coe.mp ha₂)
    have hbeq' : e a₁ % M = e a₂ % M := hbeq
    have hdiv_sub : (e a₁ : ℤ) - (e a₂ : ℤ) = (M : ℤ) * ((e a₁ / M : ℤ) - (e a₂ / M : ℤ)) := by
      have h1 : e a₁ = M * (e a₁ / M) + e a₁ % M := (Nat.div_add_mod _ M).symm
      have h2 : e a₂ = M * (e a₂ / M) + e a₂ % M := (Nat.div_add_mod _ M).symm
      zify at h1 h2 hbeq'; linear_combination h1 - h2 + hbeq'
    let j : ℤ := (e a₁ / M : ℤ) - (e a₂ / M : ℤ)
    have hratio : u a₁ ha₁K * (u a₂ ha₂K)⁻¹ = (g ^ M) ^ j := by
      rw [← he_spec ha₁K, ← he_spec ha₂K, ← zpow_natCast g (e a₁), ← zpow_natCast g (e a₂),
        ← zpow_sub, hdiv_sub, zpow_mul, zpow_natCast]
    let ζ : E := (((g ^ M) ^ j : Eˣ) : E)
    have hζK : ζ ∈ K := hzpow_mem_K j
    have hrel : (g : E) + a₁ = ζ * ((g : E) + a₂) := by
      have h1 : (u a₁ ha₁K : E) = (u a₁ ha₁K * (u a₂ ha₂K)⁻¹ : Eˣ) * (u a₂ ha₂K : Eˣ) := by simp
      rw [hratio] at h1; simpa [u, ζ] using h1
    have hlin : (g : E) * (1 - ζ) = ζ * a₂ - a₁ := by linear_combination hrel
    have h1ζ : 1 - ζ = 0 := by
      by_contra hne
      apply hg_not_K
      rw [(eq_div_iff hne).mpr hlin]
      exact hK_div (hK_sub (hK_mul hζK ha₂K) ha₁K) (hK_sub hK_one hζK)
    have hζ1 : ζ = 1 := by linear_combination -h1ζ
    rw [hζ1, one_mul] at hrel; exact add_left_cancel hrel
  let B : Finset ℕ := Kfin.image b
  refine ⟨B, fun x hx ↦ ?_, ?_, ?_⟩
  · rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact mem_range.mpr (Nat.mod_lt _ hM_pos)
  · rw [card_image_of_injOn hb_inj, hKcard]
  · rw [Set.isNatGolombRuler_coe_iff_add]
    intro d hd
    by_cases hdM : M ≤ d
    · have hemp : (B ×ˢ B).filter (fun p ↦ p.2 + d = p.1) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy hsum
        rcases mem_image.mp (mem_product.mp hxy).1 with ⟨a, _, rfl⟩
        have hxM : b a < M := Nat.mod_lt _ hM_pos
        dsimp only at hsum; omega
      simp [hemp]
    · let P := (B ×ˢ B).filter fun p ↦ p.2 + d = p.1
      have hpre : ∀ p : ℕ × ℕ, p ∈ P →
          ∃ ac : E × E, ac.1 ∈ K ∧ ac.2 ∈ K ∧ b ac.1 = p.1 ∧ b ac.2 = p.2 := by
        rintro ⟨x, y⟩ hp; simp only [P, mem_filter, mem_product] at hp
        rcases mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
        rcases mem_image.mp hp.1.2 with ⟨c, hc, rfl⟩
        exact ⟨(a, c), (hKfin_mem a).mp ha, (hKfin_mem c).mp hc, rfl, rfl⟩
      let pre : P → E × E := fun p ↦ Classical.choose (hpre p.1 p.2)
      have hpre_spec : ∀ p : P,
          (pre p).1 ∈ K ∧ (pre p).2 ∈ K ∧ b (pre p).1 = p.1.1 ∧ b (pre p).2 = p.1.2 :=
        fun p ↦ Classical.choose_spec (hpre p.1 p.2)
      let S : Finset E := (range γ).image fun j ↦ (((g ^ d * (g ^ M) ^ j : Eˣ) : E))
      let ψ : P → E := fun p ↦ ((g : E) + (pre p).1) / ((g : E) + (pre p).2)
      have hψ_maps : ∀ p : P, ψ p ∈ S := fun p ↦ by
        obtain ⟨haK, hcK, hba, hbc⟩ := hpre_spec p
        have hp_sum : p.1.2 + d = p.1.1 := (mem_filter.mp p.2).2
        have hba' : e (pre p).1 % M = p.1.1 := hba
        have hbc' : e (pre p).2 % M = p.1.2 := hbc
        have he_sub : (e (pre p).1 : ℤ) - (e (pre p).2 : ℤ) =
            (d : ℤ) + (M : ℤ) * ((e (pre p).1 / M : ℤ) - (e (pre p).2 / M : ℤ)) := by
          have h1 : e (pre p).1 = M * (e (pre p).1 / M) + e (pre p).1 % M :=
            (Nat.div_add_mod _ M).symm
          have h2 : e (pre p).2 = M * (e (pre p).2 / M) + e (pre p).2 % M :=
            (Nat.div_add_mod _ M).symm
          zify at h1 h2 hba' hbc' hp_sum; linear_combination h1 - h2 + hba' - hbc' - hp_sum
        let j0 : ℤ := (e (pre p).1 / M : ℤ) - (e (pre p).2 / M : ℤ)
        have hγ_int : (0 : ℤ) < (γ : ℤ) := by exact_mod_cast hγ
        have hj0_eq : j0 = (γ : ℤ) * (j0 / (γ : ℤ)) + j0 % (γ : ℤ) :=
          (Int.mul_ediv_add_emod j0 (γ : ℤ)).symm
        have hr0_nonneg : 0 ≤ j0 % (γ : ℤ) := Int.emod_nonneg j0 hγ_int.ne'
        have hr0_lt : j0 % (γ : ℤ) < (γ : ℤ) := Int.emod_lt_of_pos j0 hγ_int
        let j : ℕ := (j0 % (γ : ℤ)).toNat
        have hj_cast : (j : ℤ) = j0 % (γ : ℤ) := Int.toNat_of_nonneg hr0_nonneg
        have hunit_eq : u (pre p).1 haK * (u (pre p).2 hcK)⁻¹ = g ^ d * (g ^ M) ^ j := by
          have hgγM : (g : Eˣ) ^ ((γ * M : ℕ) : ℤ) = 1 := by
            rw [zpow_natCast, hγM, ← hord, pow_orderOf_eq_one]
          rw [← he_spec haK, ← he_spec hcK, ← zpow_natCast g (e (pre p).1),
            ← zpow_natCast g (e (pre p).2), ← zpow_sub, he_sub]
          change g ^ ((d : ℤ) + (M : ℤ) * j0) = g ^ d * (g ^ M) ^ j
          rw [hj0_eq]
          have hexp : (d : ℤ) + (M : ℤ) * ((γ : ℤ) * (j0 / (γ : ℤ)) + j0 % (γ : ℤ)) =
              (d : ℤ) + ((γ * M : ℕ) : ℤ) * (j0 / (γ : ℤ)) + (M : ℤ) * (j : ℤ) := by
            push_cast; rw [hj_cast]; ring
          rw [hexp, zpow_add, zpow_add, zpow_mul, zpow_mul, hgγM, one_zpow, mul_one,
            zpow_natCast, zpow_natCast, zpow_natCast]
        rw [mem_image]
        exact ⟨j, mem_range.mpr (by omega), by rw [← hunit_eq]; simp [ψ, u, div_eq_mul_inv]⟩
      have hψ_inj : Function.Injective ψ := fun p₁ p₂ hψeq ↦ by
        obtain ⟨ha₁K, hc₁K, hba₁, hbc₁⟩ := hpre_spec p₁
        obtain ⟨ha₂K, hc₂K, hba₂, hbc₂⟩ := hpre_spec p₂
        have hac₁ : (pre p₁).1 ≠ (pre p₁).2 := fun heq ↦ by
          have hp₁_sum : p₁.1.2 + d = p₁.1.1 := (mem_filter.mp p₁.2).2
          have : p₁.1.1 = p₁.1.2 := by rw [← hba₁, ← hbc₁, heq]
          omega
        have hcross : ((g : E) + (pre p₁).1) * ((g : E) + (pre p₂).2) =
            ((g : E) + (pre p₂).1) * ((g : E) + (pre p₁).2) :=
          (div_eq_div_iff (hga_ne _ hc₁K) (hga_ne _ hc₂K)).mp hψeq
        have hlin : (g : E) * ((pre p₁).1 + (pre p₂).2 - (pre p₂).1 - (pre p₁).2) =
            (pre p₂).1 * (pre p₁).2 - (pre p₁).1 * (pre p₂).2 := by linear_combination hcross
        have hcoeff : (pre p₁).1 + (pre p₂).2 - (pre p₂).1 - (pre p₁).2 = 0 := by
          by_contra hne
          apply hg_not_K
          rw [(eq_div_iff hne).mpr hlin]
          exact hK_div (hK_sub (hK_mul ha₂K hc₁K) (hK_mul ha₁K hc₂K))
            (hK_sub (hK_sub (hK_sub ha₁K (hK_neg hc₂K)) ha₂K) hc₁K |> fun h ↦
              by simpa [sub_eq_add_neg, add_assoc] using h)
        have hconst : (pre p₂).1 * (pre p₁).2 - (pre p₁).1 * (pre p₂).2 = 0 := by
          rw [hcoeff, mul_zero] at hlin; exact hlin.symm
        have hprod : ((pre p₁).1 - (pre p₂).1) * ((pre p₁).1 - (pre p₁).2) = 0 := by
          linear_combination (pre p₁).1 * hcoeff + hconst
        rcases mul_eq_zero.mp hprod with ha_eq | hac_eq
        · have ha12 : (pre p₁).1 = (pre p₂).1 := sub_eq_zero.mp ha_eq
          have hc12 : (pre p₁).2 = (pre p₂).2 := by linear_combination -hcoeff + ha12
          exact Subtype.ext (Prod.ext (by rw [← hba₁, ← hba₂, ha12]) (by rw [← hbc₁, ← hbc₂, hc12]))
        · exact (hac₁ (sub_eq_zero.mp hac_eq)).elim
      calc #P = Fintype.card P := (Fintype.card_coe P).symm
        _ ≤ Fintype.card S := Fintype.card_le_of_injective (fun p ↦ ⟨ψ p, hψ_maps p⟩)
          fun p₁ p₂ h ↦ hψ_inj (Subtype.mk.inj h)
        _ = #S := Fintype.card_coe S
        _ ≤ #(range γ) := card_image_le
        _ = γ := card_range γ

/-- **Bose–Chowla / Caicedo–Martos–Trujillo finite-field construction**: if `1 ≤ γ`, `q` is a
prime power, and `q ≡ 1 [MOD γ]`, then there exists a natural-number $\gamma$-Golomb ruler
`B ⊆ Finset.range ((q ^ 2 - 1) / γ)` of cardinality `q`. -/
theorem exists_isNatGolombRuler_of_isPrimePow {γ q : ℕ} (hγ : 1 ≤ γ)
    (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD γ]) :
    ∃ B : Finset ℕ, B ⊆ Finset.range ((q ^ 2 - 1) / γ) ∧
      #B = q ∧ Set.IsNatGolombRuler (B : Set ℕ) γ := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  exact exists_isNatGolombRuler_prime_pow hγ hk hmod

/-- Shifted-interval version of `Finset.exists_isNatGolombRuler_of_isPrimePow` inside
`Finset.Ico L (L + (q ^ 2 - 1) / γ)`. -/
theorem exists_isNatGolombRuler_subset_Ico_of_isPrimePow {γ q : ℕ} (hγ : 1 ≤ γ)
    (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD γ]) (L : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.Ico L (L + (q ^ 2 - 1) / γ) ∧
      #B = q ∧ Set.IsNatGolombRuler (B : Set ℕ) γ := by
  obtain ⟨B₀, hsub, hcard, hgol⟩ := exists_isNatGolombRuler_of_isPrimePow hγ hq hmod
  refine ⟨B₀.image (· + L), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩
    have hb_lt := mem_range.mp (hsub hb)
    rw [mem_Ico]; omega
  · rw [card_image_of_injective _ (add_left_injective L), hcard]
  · rw [Finset.coe_image]; exact hgol.image_add_right L

end BoseChowla

end Finset

namespace Set

/-- Set-level version of the Bose–Chowla / Caicedo–Martos–Trujillo finite-field construction
inside `Set.Ico 0 ((q ^ 2 - 1) / γ)`. -/
theorem exists_isNatGolombRuler_subset_Ico_of_isPrimePow {γ q : ℕ} (hγ : 1 ≤ γ)
    (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD γ]) :
    ∃ B : Set ℕ, B ⊆ Set.Ico 0 ((q ^ 2 - 1) / γ) ∧ B.ncard = q ∧ IsNatGolombRuler B γ := by
  obtain ⟨B, hsub, hcard, hgol⟩ := Finset.exists_isNatGolombRuler_of_isPrimePow hγ hq hmod
  exact ⟨(B : Set ℕ), fun x hx ↦ ⟨Nat.zero_le x, Finset.mem_range.mp (hsub (Finset.mem_coe.mp hx))⟩,
    by simpa using hcard, hgol⟩

end Set

/-! ### 5. Generalized Halberstam–Roth Splicing Lemma -/

namespace Finset

section Splicing

private lemma card_lt_pairs_eq_choose_two (V : Finset ℕ) :
    #((V ×ˢ V).filter fun p ↦ p.2 < p.1) = (#V).choose 2 := by
  set u : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p ↦ p.1 < p.2
  set v : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p ↦ p.2 < p.1
  have disj : Disjoint u v := by grind [disjoint_left]
  have union : u.disjUnion v disj = V.offDiag := by grind
  have swap : #u = #v := Finset.card_equiv (Equiv.prodComm ℕ ℕ) (by grind)
  have hcard : #u + #v = #V * #V - #V := by rw [← card_disjUnion u v disj, union, offDiag_card]
  have hcho : 2 * (#V).choose 2 = #V * (#V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #V).two_dvd
  have hmul : #V * #V - #V = #V * (#V - 1) := by rw [Nat.mul_sub_one]
  omega

/-- **Generalized Halberstam–Roth splicing lemma**: given `1 ≤ γ` and two $\gamma$-Golomb
rulers `V ⊆ [V₁, V₂]` and `W ⊆ [W₁, W₂]` separated by a gap `max (V₂ - V₁) (W₂ - W₁) < W₁ - V₂`,
there exists a subset `W' ⊆ W` with `#W ≤ #W' + γ * (#V).choose 2` such that `V ∪ W'` is a
$\gamma$-Golomb ruler. -/
theorem exists_subset_union_isNatGolombRuler {γ V₁ V₂ W₁ W₂ : ℕ} (hγ : 1 ≤ γ)
    (hVW : V₂ < W₁) (hgap : max (V₂ - V₁) (W₂ - W₁) < W₁ - V₂)
    {V W : Finset ℕ} (hV_sub : (V : Set ℕ) ⊆ Set.Icc V₁ V₂)
    (hW_sub : (W : Set ℕ) ⊆ Set.Icc W₁ W₂)
    (hV_gol : Set.IsNatGolombRuler (V : Set ℕ) γ)
    (hW_gol : Set.IsNatGolombRuler (W : Set ℕ) γ) :
    ∃ W' ⊆ W, #W ≤ #W' + γ * (#V).choose 2 ∧
      Set.IsNatGolombRuler ((V ∪ W' : Finset ℕ) : Set ℕ) γ := by
  let Vpairs : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p ↦ p.2 < p.1
  let DV : Finset ℕ := Vpairs.image fun p ↦ p.1 - p.2
  let badPairs : Finset (ℕ × ℕ) := (W ×ˢ W).filter fun q ↦ q.2 < q.1 ∧ q.1 - q.2 ∈ DV
  let bad : Finset ℕ := badPairs.image Prod.fst
  let W' : Finset ℕ := W \ bad
  have hDV_card : #DV ≤ (#V).choose 2 :=
    card_image_le.trans_eq (card_lt_pairs_eq_choose_two V)
  have hbadPairs_card : #badPairs ≤ γ * (#V).choose 2 := by
    have hmaps : Set.MapsTo (fun q : ℕ × ℕ ↦ q.1 - q.2) (badPairs : Set (ℕ × ℕ)) (DV : Set ℕ) :=
      fun q hq ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp hq)).2.2
    have hsum : #badPairs = ∑ d ∈ DV, #(badPairs.filter fun q ↦ q.1 - q.2 = d) := by
      rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps]
      exact sum_congr rfl fun d _ ↦ (card_eq_sum_ones _).symm
    have hfiber : ∀ d ∈ DV, #(badPairs.filter fun q ↦ q.1 - q.2 = d) ≤ γ := fun d hd ↦ by
      rcases mem_image.mp hd with ⟨p, hp, rfl⟩
      refine (card_le_card fun q hq ↦ ?_).trans
        (Set.isNatGolombRuler_coe_iff.mp hW_gol _ (Nat.sub_pos_of_lt (mem_filter.mp hp).2))
      simp only [badPairs, mem_filter, mem_product] at hq ⊢; exact ⟨hq.1.1, hq.2⟩
    calc #badPairs = ∑ d ∈ DV, #(badPairs.filter fun q ↦ q.1 - q.2 = d) := hsum
      _ ≤ ∑ _d ∈ DV, γ := sum_le_sum hfiber
      _ = #DV * γ := by rw [sum_const, smul_eq_mul]
      _ ≤ (#V).choose 2 * γ := Nat.mul_le_mul_right γ hDV_card
      _ = γ * (#V).choose 2 := mul_comm _ _
  have hW'_card : #W ≤ #W' + γ * (#V).choose 2 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_image_le.trans hbadPairs_card) #W')
  have hno_cross : ∀ w₁ ∈ W', ∀ w₂ ∈ W', w₂ < w₁ → w₁ - w₂ ∉ DV := fun w₁ hw₁ w₂ hw₂ hlt hmem ↦
    (mem_sdiff.mp hw₁).2 (mem_image.mpr ⟨(w₁, w₂), mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_sdiff.mp hw₁).1, (mem_sdiff.mp hw₂).1⟩, hlt, hmem⟩, rfl⟩)
  have hV_bounds : ∀ v ∈ V, V₁ ≤ v ∧ v ≤ V₂ := fun v hv ↦ hV_sub (mem_coe.mpr hv)
  have hW'_bounds : ∀ w ∈ W', W₁ ≤ w ∧ w ≤ W₂ :=
    fun w hw ↦ hW_sub (mem_coe.mpr (sdiff_subset hw))
  have hVW'_lt : ∀ v ∈ V, ∀ w ∈ W', v < w := fun v hv w hw ↦ by
    have := hV_bounds v hv; have := hW'_bounds w hw; omega
  refine ⟨W', sdiff_subset, hW'_card, fun d hd F hF ↦ ?_⟩
  rcases lt_or_ge d (W₁ - V₂) with hd_small | _
  · have hpair_cases : ∀ p ∈ F, p ∈ V ×ˢ V ∨ p ∈ W' ×ˢ W' := fun p hp ↦ by
      have hp' := hF p hp
      rcases mem_union.mp (mem_coe.mp hp'.1) with h1V | h1W <;>
        rcases mem_union.mp (mem_coe.mp hp'.2.1) with h2V | h2W
      · exact Or.inl (mem_product.mpr ⟨h1V, h2V⟩)
      · exfalso; have := hVW'_lt p.1 h1V p.2 h2W; omega
      · exfalso; have := (hW'_bounds p.1 h1W).1; have := (hV_bounds p.2 h2V).2; omega
      · exact Or.inr (mem_product.mpr ⟨h1W, h2W⟩)
    by_cases hexV : ∃ p ∈ F, p ∈ V ×ˢ V
    · obtain ⟨p₀, hp₀F, hp₀V⟩ := hexV
      have hd_DV : d ∈ DV := mem_image.mpr
        ⟨p₀, mem_filter.mpr ⟨hp₀V, by have := (hF p₀ hp₀F).2.2; omega⟩, (hF p₀ hp₀F).2.2⟩
      refine hV_gol d hd F fun p hp ↦ ?_
      rcases hpair_cases p hp with hV | hW'
      · exact ⟨(mem_product.mp hV).1, (mem_product.mp hV).2, (hF p hp).2.2⟩
      · exfalso; have hW'm := mem_product.mp hW'; have hsub := (hF p hp).2.2
        exact hno_cross p.1 hW'm.1 p.2 hW'm.2 (by omega) (hsub ▸ hd_DV)
    · refine hW_gol d hd F fun p hp ↦ ?_
      rcases hpair_cases p hp with hV | hW'
      · exact (hexV ⟨p, hp, hV⟩).elim
      · exact ⟨sdiff_subset (mem_product.mp hW').1, sdiff_subset (mem_product.mp hW').2,
          (hF p hp).2.2⟩
  · have hF_WV : ∀ p ∈ F, p.1 ∈ W' ∧ p.2 ∈ V := fun p hp ↦ by
      have hp' := hF p hp
      rcases mem_union.mp (mem_coe.mp hp'.1) with h1V | h1W <;>
        rcases mem_union.mp (mem_coe.mp hp'.2.1) with h2V | h2W
      · exfalso; have := hV_bounds p.1 h1V; have := hV_bounds p.2 h2V
        have hlt := lt_of_le_of_lt (by omega : p.1 - p.2 ≤ V₂ - V₁)
          (lt_of_le_of_lt (le_max_left _ _) hgap); omega
      · exfalso; have := hVW'_lt p.1 h1V p.2 h2W; omega
      · exact ⟨h1W, h2V⟩
      · exfalso; have := hW'_bounds p.1 h1W; have := hW'_bounds p.2 h2W
        have hlt := lt_of_le_of_lt (by omega : p.1 - p.2 ≤ W₂ - W₁)
          (lt_of_le_of_lt (le_max_right _ _) hgap); omega
    refine (card_le_one.mpr fun p hp q hq ↦ ?_).trans hγ
    have hpWV := hF_WV p hp; have hqWV := hF_WV q hq
    have hpd := (hF p hp).2.2; have hqd := (hF q hq).2.2
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact (hno_cross q.1 hqWV.1 p.1 hpWV.1 hlt (mem_image.mpr ⟨(q.2, p.2),
        mem_filter.mpr ⟨mem_product.mpr ⟨hqWV.2, hpWV.2⟩, by omega⟩, by omega⟩)).elim
    · exact Prod.ext heq (by omega)
    · exact (hno_cross p.1 hpWV.1 q.1 hqWV.1 hgt (mem_image.mpr ⟨(p.2, q.2),
        mem_filter.mpr ⟨mem_product.mpr ⟨hpWV.2, hqWV.2⟩, by omega⟩, by omega⟩)).elim

/-- Real-cast version of `Finset.exists_subset_union_isNatGolombRuler`:
`(#W : ℝ) - (γ : ℝ) * ((#V).choose 2 : ℝ) ≤ (#W' : ℝ)`. -/
theorem exists_subset_union_isNatGolombRuler_real {γ V₁ V₂ W₁ W₂ : ℕ} (hγ : 1 ≤ γ)
    (hVW : V₂ < W₁) (hgap : max (V₂ - V₁) (W₂ - W₁) < W₁ - V₂)
    {V W : Finset ℕ} (hV_sub : (V : Set ℕ) ⊆ Set.Icc V₁ V₂)
    (hW_sub : (W : Set ℕ) ⊆ Set.Icc W₁ W₂)
    (hV_gol : Set.IsNatGolombRuler (V : Set ℕ) γ)
    (hW_gol : Set.IsNatGolombRuler (W : Set ℕ) γ) :
    ∃ W' ⊆ W, (#W : ℝ) - (γ : ℝ) * ((#V).choose 2 : ℝ) ≤ (#W' : ℝ) ∧
      Set.IsNatGolombRuler ((V ∪ W' : Finset ℕ) : Set ℕ) γ := by
  obtain ⟨W', hW'_sub, hcard, hgol⟩ :=
    exists_subset_union_isNatGolombRuler hγ hVW hgap hV_sub hW_sub hV_gol hW_gol
  have hcast : (#W : ℝ) ≤ (#W' : ℝ) + (γ : ℝ) * ((#V).choose 2 : ℝ) := by exact_mod_cast hcard
  exact ⟨W', hW'_sub, by linarith, hgol⟩

/-- **Sharpness at `γ = 0`**: the hypothesis `1 ≤ γ` in
`Finset.exists_subset_union_isNatGolombRuler` cannot be dropped, as witnessed by `V = {0}`,
`W = {2}`, `V₁ = V₂ = 0`, `W₁ = W₂ = 2`. -/
theorem not_exists_subset_union_isNatGolombRuler_zero :
    let V : Finset ℕ := {0}
    let W : Finset ℕ := {2}
    (V : Set ℕ) ⊆ Set.Icc 0 0 ∧ (W : Set ℕ) ⊆ Set.Icc 2 2 ∧
      max (0 - 0) (2 - 2) < 2 - 0 ∧
      Set.IsNatGolombRuler (V : Set ℕ) 0 ∧ Set.IsNatGolombRuler (W : Set ℕ) 0 ∧
      ¬ ∃ W' ⊆ W, #W ≤ #W' + 0 * (#V).choose 2 ∧
        Set.IsNatGolombRuler ((V ∪ W' : Finset ℕ) : Set ℕ) 0 := by
  refine ⟨by simp, by simp, by decide, Finset.coe_singleton 0 ▸ Set.isNatGolombRuler_singleton 0,
    Finset.coe_singleton 2 ▸ Set.isNatGolombRuler_singleton 2, ?_⟩
  rintro ⟨W', hW'_sub, hcard, hgol⟩
  rcases subset_singleton_iff.mp hW'_sub with rfl | rfl
  · simp at hcard
  · exact (by decide : ¬ Set.IsNatGolombRuler (({0} ∪ {2} : Finset ℕ) : Set ℕ) 0) hgol

end Splicing

end Finset
