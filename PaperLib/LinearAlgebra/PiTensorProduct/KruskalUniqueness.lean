module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Slotwise Non-Collinearity, Collinear Loci, and Kruskal Rank-Two Uniqueness

This module develops slotwise non-collinearity, three-slot independence, two-slot collinear
rank-at-most-two decompositions, the collinear decomposition locus $\Sigma_2^{\le 2}$, the
classification dichotomy on $\Sigma_2 \setminus \Sigma_1$, and Kruskal's rank-two uniqueness
theorem over arbitrary fields:

1. Slotwise non-collinearity `PiTensorProduct.IsNoncollinearAt`, three-slot independence
   `PiTensorProduct.IsThreeSlotIndependent`, two-slot collinear rank-at-most-two decompositions
   `PiTensorProduct.IsTwoSlotCollinearRankTwo`, and the collinear decomposition locus
   `PiTensorProduct.coordCollinearDecompLocus` ($\Sigma_2^{\le 2}$), together with the inclusions
   $\Sigma_1 \subseteq \Sigma_2^{\le 2} \subseteq \Sigma_2$.
2. Coordinate $2 \times 2$ minor witnesses
   (`PiTensorProduct.exists_wedge_witness_of_isNoncollinearAt`)
   and biorthogonal dual functional pairs
   (`PiTensorProduct.exists_biorthogonal_dual_of_isNoncollinearAt`) over arbitrary fields.
3. The rank-two classification dichotomy on $\Sigma_2 \setminus \Sigma_1$
   (`PiTensorProduct.mem_isTwoSlotCollinear_or_exists_isThreeSlotIndependent`,
   `PiTensorProduct.exists_isThreeSlotIndependent_of_mem_diff_collinearDecompLocus`) and Kruskal's
   rank-two uniqueness equivalence in both abstract tensor form
   (`PiTensorProduct.tprod_add_tprod_eq_iff_of_isThreeSlotIndependent`) and coordinate form
   (`PiTensorProduct.coordSegreMap_add_eq_iff_of_isThreeSlotIndependent`).
4. Explicit nontrivial positive and negative witnesses on `Fin 3 → Fin 2` factor spaces over `ℝ`,
   including membership of `PiTensorProduct.stdRankTwo` in
   `coordSigmaLocus ℝ _ 2 \ coordCollinearDecompLocus ℝ _`.

## Main declarations

* `PiTensorProduct.IsNoncollinearAt`, `PiTensorProduct.IsThreeSlotIndependent`,
  `PiTensorProduct.IsTwoSlotCollinearRankTwo`, `PiTensorProduct.coordCollinearDecompLocus`:
  slotwise non-collinearity, three-slot independence, two-slot collinear rank-at-most-two tensors,
  and the collinear decomposition locus $\Sigma_2^{\le 2}$.
* `PiTensorProduct.coordSegreCone_subset_coordCollinearDecompLocus`,
  `PiTensorProduct.coordCollinearDecompLocus_subset_coordSigmaLocus_two`: inclusions
  $\Sigma_1 \subseteq \Sigma_2^{\le 2} \subseteq \Sigma_2$.
* `PiTensorProduct.exists_wedge_witness_of_isNoncollinearAt`,
  `PiTensorProduct.exists_biorthogonal_dual_of_isNoncollinearAt`: $2 \times 2$ minor and
  biorthogonal dual functional extraction for non-collinear factor pairs over a field.
* `PiTensorProduct.mem_isTwoSlotCollinear_or_exists_isThreeSlotIndependent`,
  `PiTensorProduct.exists_isThreeSlotIndependent_of_mem_diff_collinearDecompLocus`: dichotomy
  separating two-slot collinear decompositions from three-slot independent sums.
* `PiTensorProduct.tprod_add_tprod_eq_iff_of_isThreeSlotIndependent`,
  `PiTensorProduct.coordSegreMap_add_eq_iff_of_isThreeSlotIndependent`: Kruskal's rank-two
  uniqueness theorem up to swapping the two pure summands over an arbitrary field.
* `PiTensorProduct.exists_nontrivial_isNoncollinearAt`,
  `PiTensorProduct.exists_nontrivial_not_isNoncollinearAt`,
  `PiTensorProduct.exists_nontrivial_isThreeSlotIndependent`,
  `PiTensorProduct.exists_nontrivial_not_isThreeSlotIndependent`,
  `PiTensorProduct.exists_nontrivial_isTwoSlotCollinearRankTwo`,
  `PiTensorProduct.exists_nontrivial_not_isTwoSlotCollinearRankTwo`,
  `PiTensorProduct.exists_nontrivial_mem_coordCollinearDecompLocus`,
  `PiTensorProduct.stdRankTwo_fin_three_mem_diff_coordCollinearDecompLocus`,
  `PiTensorProduct.exists_nontrivial_mem_diff_coordCollinearDecompLocus`: nontrivial positive and
  negative witnesses.
-/

@[expose] public section

open Set
open scoped TensorProduct

namespace PiTensorProduct

/-! ### Slotwise non-collinearity, three-slot independence, and collinear decomposition locus -/

section NoncollinearityAndCollinearLocus

variable {R : Type*} [CommSemiring R] {ι : Type*}

variable (R) in
/-- Two factor tuples `h g : ∀ j, M j` are non-collinear (linearly independent) at slot `i : ι`
over `R` if `a • h i + b • g i = 0` implies `a = 0` and `b = 0` for all `a b : R`. -/
def IsNoncollinearAt {M : ι → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    (i : ι) (h g : ∀ j, M j) : Prop :=
  ∀ a b : R, a • h i + b • g i = 0 → a = 0 ∧ b = 0

/-- Logical characterization of `PiTensorProduct.IsNoncollinearAt`. -/
@[grind =]
theorem isNoncollinearAt_iff {M : ι → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    {i : ι} {h g : ∀ j, M j} :
    IsNoncollinearAt R i h g ↔ ∀ a b : R, a • h i + b • g i = 0 → a = 0 ∧ b = 0 := Iff.rfl

/-- Over a nontrivial commutative ring `R`, a factor tuple is never non-collinear with itself at
any slot `i : ι`. -/
@[simp]
theorem not_isNoncollinearAt_self {S : Type*} [CommRing S] [Nontrivial S] {M : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module S (M j)] (i : ι) (h : ∀ j, M j) :
    ¬ IsNoncollinearAt S i h h := fun hnc ↦
  one_ne_zero (hnc 1 (-1) (by rw [one_smul, neg_one_smul, add_neg_cancel])).1

variable (R) in
/-- Two factor tuples `h g : ∀ j, M j` are three-slot independent over `R` if there exist three
pairwise distinct slots `i₀ i₁ i₂ : ι` at each of which `h` and `g` satisfy
`PiTensorProduct.IsNoncollinearAt`. -/
def IsThreeSlotIndependent {M : ι → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    (h g : ∀ j, M j) : Prop :=
  ∃ i₀ i₁ i₂ : ι, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
    IsNoncollinearAt R i₀ h g ∧ IsNoncollinearAt R i₁ h g ∧ IsNoncollinearAt R i₂ h g

/-- Logical characterization of `PiTensorProduct.IsThreeSlotIndependent`. -/
@[grind =]
theorem isThreeSlotIndependent_iff {M : ι → Type*} [∀ j, AddCommMonoid (M j)]
    [∀ j, Module R (M j)] {h g : ∀ j, M j} :
    IsThreeSlotIndependent R h g ↔
      ∃ i₀ i₁ i₂ : ι, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        IsNoncollinearAt R i₀ h g ∧ IsNoncollinearAt R i₁ h g ∧ IsNoncollinearAt R i₂ h g :=
  Iff.rfl

/-- Over a nontrivial commutative ring `R`, a factor tuple is never three-slot independent from
itself. -/
@[simp]
theorem not_isThreeSlotIndependent_self {S : Type*} [CommRing S] [Nontrivial S] {M : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module S (M j)] (h : ∀ j, M j) :
    ¬ IsThreeSlotIndependent S h h := by
  rintro ⟨i₀, _, _, _, _, _, hnc, _, _⟩
  exact not_isNoncollinearAt_self i₀ h hnc

variable (R) in
/-- A coordinate tensor `T : (∀ i, κ i) → R` is two-slot collinear of rank at most two at slots
`i₀ i₁ : ι` if `T = P(x) + P(y)` for factor tuples agreeing on every slot outside `{i₀, i₁}`. -/
def IsTwoSlotCollinearRankTwo [Fintype ι] [DecidableEq ι] (κ : ι → Type*) (i₀ i₁ : ι)
    (T : (∀ i, κ i) → R) : Prop :=
  ∃ (v : ∀ i, κ i → R) (x₀ y₀ : κ i₀ → R) (x₁ y₁ : κ i₁ → R),
    coordSegreMap R κ
      (fun i ↦ if h0 : i = i₀ then h0 ▸ x₀ else if h1 : i = i₁ then h1 ▸ x₁ else v i) +
    coordSegreMap R κ
      (fun i ↦ if h0 : i = i₀ then h0 ▸ y₀ else if h1 : i = i₁ then h1 ▸ y₁ else v i) = T

/-- Logical characterization of `PiTensorProduct.IsTwoSlotCollinearRankTwo`. -/
@[grind =]
theorem isTwoSlotCollinearRankTwo_iff [Fintype ι] [DecidableEq ι] {κ : ι → Type*} {i₀ i₁ : ι}
    {T : (∀ i, κ i) → R} :
    IsTwoSlotCollinearRankTwo R κ i₀ i₁ T ↔
      ∃ (v : ∀ i, κ i → R) (x₀ y₀ : κ i₀ → R) (x₁ y₁ : κ i₁ → R),
        coordSegreMap R κ
          (fun i ↦ if h0 : i = i₀ then h0 ▸ x₀ else if h1 : i = i₁ then h1 ▸ x₁ else v i) +
        coordSegreMap R κ
          (fun i ↦ if h0 : i = i₀ then h0 ▸ y₀ else if h1 : i = i₁ then h1 ▸ y₁ else v i) = T :=
  Iff.rfl

variable (R) in
/-- The collinear decomposition locus $\Sigma_2^{\le 2}(R, \kappa) \subseteq ((\forall i, \kappa_i)
\to R)$, defined as the union of `PiTensorProduct.coordSegreCone` with all two-slot collinear
rank-at-most-two loci over distinct pairs `i₀ ≠ i₁`. -/
def coordCollinearDecompLocus [Fintype ι] [DecidableEq ι] (κ : ι → Type*) :
    Set ((∀ i, κ i) → R) :=
  coordSegreCone R κ ∪
    {T | ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ IsTwoSlotCollinearRankTwo R κ i₀ i₁ T}

/-- Membership characterization of `PiTensorProduct.coordCollinearDecompLocus`. -/
@[grind =]
theorem mem_coordCollinearDecompLocus_iff [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    {T : (∀ i, κ i) → R} :
    T ∈ coordCollinearDecompLocus R κ ↔
      T ∈ coordSegreCone R κ ∨
        ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ IsTwoSlotCollinearRankTwo R κ i₀ i₁ T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.coordCollinearDecompLocus`. -/
theorem coordCollinearDecompLocus_def [Fintype ι] [DecidableEq ι] (κ : ι → Type*) :
    coordCollinearDecompLocus R κ =
      coordSegreCone R κ ∪
        {T | ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ IsTwoSlotCollinearRankTwo R κ i₀ i₁ T} := rfl

/-- Inclusion `coordSegreCone R κ ⊆ coordCollinearDecompLocus R κ`. -/
theorem coordSegreCone_subset_coordCollinearDecompLocus [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} :
    coordSegreCone R κ ⊆ coordCollinearDecompLocus R κ :=
  subset_union_left

/-- Inclusion `coordCollinearDecompLocus R κ ⊆ coordSigmaLocus R κ 2` over a nonempty index type. -/
theorem coordCollinearDecompLocus_subset_coordSigmaLocus_two [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {κ : ι → Type*} :
    coordCollinearDecompLocus R κ ⊆ coordSigmaLocus R κ 2 := by
  rintro T (h1 | ⟨i₀, i₁, _, v, x₀, y₀, x₁, y₁, rfl⟩)
  · exact coordSegreCone_subset_coordSigmaLocus_two h1
  · exact mem_coordSigmaLocus_two_iff.mpr ⟨_, _, rfl⟩

end NoncollinearityAndCollinearLocus

/-! ### Wedge and biorthogonal dual witnesses, classification dichotomy, and Kruskal uniqueness -/

section DualWitnessesAndDichotomy

variable {K : Type*} [Field K] {ι : Type*}

/-- Non-collinear coordinate vectors `h i, g i : κ i → K` over a field `K` admit indices
`r s : κ i` with nonzero $2 \times 2$ minor `h i r * g i s - h i s * g i r ≠ 0`. -/
theorem exists_wedge_witness_of_isNoncollinearAt {κ : ι → Type*}
    {i : ι} {h g : ∀ j, κ j → K} (hnc : IsNoncollinearAt K i h g) :
    ∃ r s : κ i, h i r * g i s - h i s * g i r ≠ 0 := by
  by_contra! hall
  have hhi_ne : h i ≠ 0 := fun h0 ↦
    one_ne_zero (hnc 1 0 (by rw [h0, smul_zero, zero_smul, add_zero])).1
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hhi_ne
  have hrel : g i r • h i + (-h i r) • g i = 0 := by
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply]
    linear_combination -(hall r s)
  exact hr (neg_eq_zero.mp (hnc (g i r) (-h i r) hrel).2)

/-- Biorthogonal dual functional extraction for two non-collinear vectors `h i, g i : V i` over
an arbitrary field `K`. -/
theorem exists_biorthogonal_dual_of_isNoncollinearAt {V : ι → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] {i : ι} {h g : ∀ j, V j}
    (hnc : IsNoncollinearAt K i h g) :
    ∃ α β : Module.Dual K (V i),
      α (h i) = 1 ∧ α (g i) = 0 ∧ β (h i) = 0 ∧ β (g i) = 1 := by
  have hli : LinearIndependent K ![h i, g i] := LinearIndependent.pair_iff.mpr hnc
  obtain ⟨f, hf⟩ := hli.exists_dual_forall_apply_eq_ite
  exact ⟨f 0, f 1, by simpa using hf 0 0, by simpa using hf 0 1,
    by simpa using hf 1 0, by simpa using hf 1 1⟩

/-- Classification dichotomy on `coordSigmaLocus K κ 2 \ coordSegreCone K κ` when
`2 ≤ Fintype.card ι`: every exact-rank-two coordinate tensor over a field `K` is either two-slot
collinear at some `i₀ ≠ i₁` or a sum `P(h) + P(g)` of three-slot independent nonzero tuples. -/
theorem mem_isTwoSlotCollinear_or_exists_isThreeSlotIndependent [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (hι : 2 ≤ Fintype.card ι) {T : (∀ i, κ i) → K}
    (hT : T ∈ coordSigmaLocus K κ 2 \ coordSegreCone K κ) :
    (∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ IsTwoSlotCollinearRankTwo K κ i₀ i₁ T) ∨
      ∃ h g : ∀ i, κ i → K, h ∈ NonzeroFactors (fun i ↦ κ i → K) ∧
        g ∈ NonzeroFactors (fun i ↦ κ i → K) ∧ IsThreeSlotIndependent K h g ∧
        coordSegreMap K κ h + coordSegreMap K κ g = T := by
  classical
  rcases hT with ⟨hT2, hT_not1⟩
  obtain ⟨h, g, rfl⟩ := mem_coordSigmaLocus_two_iff.mp hT2
  have hh_nz : h ∈ NonzeroFactors (fun i ↦ κ i → K) := by
    rw [mem_nonzeroFactors_iff]
    intro i hi
    have h0 : coordSegreMap K κ h = 0 := funext fun p ↦ by
      rw [coordSegreMap_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)
    exact hT_not1 (mem_coordSegreCone_iff.mpr ⟨g, by rw [h0, zero_add]⟩)
  have hg_nz : g ∈ NonzeroFactors (fun i ↦ κ i → K) := by
    rw [mem_nonzeroFactors_iff]
    intro i gi
    have g0 : coordSegreMap K κ g = 0 := funext fun p ↦ by
      rw [coordSegreMap_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [gi]; rfl)
    exact hT_not1 (mem_coordSegreCone_iff.mpr ⟨h, by rw [g0, add_zero]⟩)
  by_cases h3 : IsThreeSlotIndependent K h g
  · exact Or.inr ⟨h, g, hh_nz, hg_nz, h3, rfl⟩
  · left
    let S : Finset ι := Finset.univ.filter fun i ↦ IsNoncollinearAt K i h g
    have hScard : S.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨s₃, hs₃_sub, hs₃_card⟩ := Finset.exists_subset_card_eq hgt
      rw [Finset.card_eq_three] at hs₃_card
      rcases hs₃_card with ⟨i₀, i₁, i₂, h01, h02, h12, rfl⟩
      have m0 := (Finset.mem_filter.mp (hs₃_sub (x := i₀) (by simp))).2
      have m1 := (Finset.mem_filter.mp (hs₃_sub (x := i₁) (by simp))).2
      have m2 := (Finset.mem_filter.mp (hs₃_sub (x := i₂) (by simp))).2
      exact h3 ⟨i₀, i₁, i₂, h01, h02, h12, m0, m1, m2⟩
    have hex_pair : ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ S ⊆ {i₀, i₁} := by
      obtain ⟨a₀, b₀, hab₀⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
      have hcS : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcS with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero] at hc0
        exact ⟨a₀, b₀, hab₀, by simp [hc0]⟩
      · obtain ⟨i₀, hSi⟩ := Finset.card_eq_one.mp hc1
        by_cases hia : i₀ = a₀
        · subst hia; exact ⟨i₀, b₀, hab₀, by simp [hSi]⟩
        · exact ⟨i₀, a₀, hia, by simp [hSi]⟩
      · obtain ⟨i₀, i₁, h01, hSi⟩ := Finset.card_eq_two.mp hc2
        exact ⟨i₀, i₁, h01, by rw [hSi]⟩
    rcases hex_pair with ⟨i₀, i₁, h01, hS_sub⟩
    have hcol : ∀ i : ι, i ≠ i₀ → i ≠ i₁ → ∃ c : K, g i = c • h i := fun i hi0 hi1 ↦ by
      have hnot : ¬ IsNoncollinearAt K i h g := fun hnc ↦ by
        have hm := hS_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnc⟩)
        simp [hi0, hi1] at hm
      simp only [IsNoncollinearAt, not_forall] at hnot
      rcases hnot with ⟨a, b, hab_eq, hab_ne⟩
      have hb_ne : b ≠ 0 := fun hb0 ↦ by
        rw [hb0, zero_smul, add_zero] at hab_eq
        have ha0 : a = 0 :=
          (smul_eq_zero.mp hab_eq).resolve_right (mem_nonzeroFactors_iff.mp hh_nz i)
        exact hab_ne ⟨ha0, hb0⟩
      refine ⟨-b⁻¹ * a, funext fun z ↦ ?_⟩
      have hz := congrFun hab_eq z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz ⊢
      calc g i z = b⁻¹ * (b * g i z) := by rw [inv_mul_cancel_left₀ hb_ne]
        _ = b⁻¹ * (-a * h i z) := by congr 1; linear_combination hz
        _ = -b⁻¹ * a * h i z := by ring
    let Rset : Finset ι := (Finset.univ.erase i₀).erase i₁
    let μfn : ι → K := fun i ↦
      if hc : i ≠ i₀ ∧ i ≠ i₁ then (hcol i hc.1 hc.2).choose else 1
    have hμfn : ∀ i ∈ Rset, g i = μfn i • h i := fun i hi ↦ by
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hc : i ≠ i₀ ∧ i ≠ i₁ := ⟨hi0, hi1⟩
      simp only [μfn, hi0, hi1, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
      exact (hcol i hi0 hi1).choose_spec
    let C : K := ∏ i ∈ Rset, μfn i
    let g₂ : ∀ i, κ i → K := fun i ↦
      if h_0 : i = i₀ then h_0 ▸ (C • g i₀) else if h_1 : i = i₁ then h_1 ▸ g i₁ else h i
    refine ⟨i₀, i₁, h01, h, h i₀, C • g i₀, h i₁, g i₁, ?_⟩
    congr 1
    · refine congrArg (coordSegreMap K κ) (funext fun i ↦ ?_)
      by_cases h_0 : i = i₀
      · subst h_0; simp
      · by_cases h_1 : i = i₁
        · subst h_1; simp [h01.symm]
        · simp [h_0, h_1]
    · ext p
      change coordSegreMap K κ g₂ p = coordSegreMap K κ g p
      simp only [coordSegreMap_apply]
      have hsplit : ∀ f : ι → K, (∏ i : ι, f i) = f i₀ * (f i₁ * ∏ i ∈ Rset, f i) := fun f ↦ by
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) f
            (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
      rw [hsplit, hsplit]
      have hg2_0 : g₂ i₀ (p i₀) = C * g i₀ (p i₀) := by simp [g₂]
      have hg2_1 : g₂ i₁ (p i₁) = g i₁ (p i₁) := by simp [g₂, h01.symm]
      have hRprod : (∏ i ∈ Rset, g₂ i (p i)) = ∏ i ∈ Rset, h i (p i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [g₂, hi0, hi1]
      rw [hg2_0, hg2_1, hRprod]
      have hC_eq : C * (∏ i ∈ Rset, h i (p i)) = ∏ i ∈ Rset, g i (p i) := by
        dsimp only [C]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hgi := congrFun (hμfn i hi) (p i)
        simpa using hgi.symm
      calc C * g i₀ (p i₀) * (g i₁ (p i₁) * ∏ i ∈ Rset, h i (p i))
          = g i₀ (p i₀) * (g i₁ (p i₁) * (C * ∏ i ∈ Rset, h i (p i))) := by ring
        _ = g i₀ (p i₀) * (g i₁ (p i₁) * ∏ i ∈ Rset, g i (p i)) := by rw [hC_eq]

/-- Every tensor in `coordSigmaLocus K κ 2 \ coordCollinearDecompLocus K κ` decomposes as
`P(h) + P(g)` for nonzero factor tuples `h, g` satisfying `IsThreeSlotIndependent`. -/
theorem exists_isThreeSlotIndependent_of_mem_diff_collinearDecompLocus [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (hι : 2 ≤ Fintype.card ι) {T : (∀ i, κ i) → K}
    (hT : T ∈ coordSigmaLocus K κ 2 \ coordCollinearDecompLocus K κ) :
    ∃ h g : ∀ i, κ i → K, h ∈ NonzeroFactors (fun i ↦ κ i → K) ∧
      g ∈ NonzeroFactors (fun i ↦ κ i → K) ∧ IsThreeSlotIndependent K h g ∧
      coordSegreMap K κ h + coordSegreMap K κ g = T := by
  rcases hT with ⟨hT2, hnot⟩
  have hnot1 : T ∉ coordSegreCone K κ :=
    fun h1 ↦ hnot (mem_coordCollinearDecompLocus_iff.mpr (Or.inl h1))
  have hnot2 : ¬ ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ IsTwoSlotCollinearRankTwo K κ i₀ i₁ T :=
    fun h2 ↦ hnot (mem_coordCollinearDecompLocus_iff.mpr (Or.inr h2))
  exact (mem_isTwoSlotCollinear_or_exists_isThreeSlotIndependent hι ⟨hT2, hnot1⟩).resolve_left
    hnot2

end DualWitnessesAndDichotomy

section KruskalRankTwoUniqueness

variable {K : Type*} [Field K] {ι : Type*}

private lemma tprod_eq_of_matching_biorthogonal [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {h g x y : ∀ i, V i}
    (hh : h ∈ NonzeroFactors V)
    {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    {α₀ : Module.Dual K (V i₀)} {α₁ : Module.Dual K (V i₁)}
    (hα₀h : α₀ (h i₀) = 1) (hα₀g : α₀ (g i₀) = 0)
    (hα₁h : α₁ (h i₁) = 1) (hα₁g : α₁ (g i₁) = 0)
    (heq : (⨂ₜ[K] i, h i) + (⨂ₜ[K] i, g i) = (⨂ₜ[K] i, x i) + (⨂ₜ[K] i, y i))
    (hy_a0 : α₀ (y i₀) = 0) (hy_a1 : α₁ (y i₁) = 0) :
    (⨂ₜ[K] i, x i) = (⨂ₜ[K] i, h i) ∧ (⨂ₜ[K] i, y i) = (⨂ₜ[K] i, g i) := by
  classical
  cases nonempty_fintype ι
  have hh' := mem_nonzeroFactors_iff.mp hh
  let φh : ∀ i, Module.Dual K (V i) := fun i ↦
    (Module.Projective.exists_dual_eq_one K (hh' i)).choose
  have hφh : ∀ i, φh i (h i) = 1 := fun i ↦
    (Module.Projective.exists_dual_eq_one K (hh' i)).choose_spec
  let ω' : ∀ i, Module.Dual K (V i) := fun i ↦
    if h_0 : i = i₀ then h_0 ▸ α₀
    else if h_1 : i = i₁ then h_1 ▸ α₁
    else φh i
  have hω'_h : ∀ i, ω' i (h i) = 1 := fun i ↦ by
    by_cases h_0 : i = i₀
    · subst h_0; simp [ω', hα₀h]
    · by_cases h_1 : i = i₁
      · subst h_1; simp [ω', h_0, hα₁h]
      · simp [ω', h_0, h_1, hφh i]
  have hω'_g0 : ω' i₀ (g i₀) = 0 := by simp [ω', hα₀g]
  have hω'_g1 : ω' i₁ (g i₁) = 0 := by simp [ω', h01.symm, hα₁g]
  have hω'_y0 : ω' i₀ (y i₀) = 0 := by simp [ω', hy_a0]
  have hω'_y1 : ω' i₁ (y i₁) = 0 := by simp [ω', h01.symm, hy_a1]
  have hprod_x : (∏ i, ω' i (x i)) = 1 := by
    have h1 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] i, ω' i)) heq
    simp only [map_add, PiTensorProduct.dualDistrib_apply] at h1
    have hp_h : (∏ i, ω' i (h i)) = 1 := Finset.prod_eq_one fun i _ ↦ hω'_h i
    have hp_g : (∏ i, ω' i (g i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hω'_g0
    have hp_y : (∏ i, ω' i (y i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hω'_y0
    rw [hp_h, hp_g, hp_y, add_zero, add_zero] at h1
    exact h1.symm
  have hω'_x_ne : ∀ i, ω' i (x i) ≠ 0 := fun i h0 ↦
    one_ne_zero (hprod_x.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))
  have hx_col : ∀ j : ι, x j = ω' j (x j) • h j := fun j ↦ by
    obtain ⟨k, hk_ne, hω_gk, hω_yk⟩ :
        ∃ k : ι, k ≠ j ∧ ω' k (g k) = 0 ∧ ω' k (y k) = 0 := by
      by_cases hj0 : j = i₀
      · subst hj0; exact ⟨i₁, h01.symm, hω'_g1, hω'_y1⟩
      · exact ⟨i₀, Ne.symm hj0, hω'_g0, hω'_y0⟩
    by_contra hne
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hne)
    let η : Module.Dual K (V j) := ψ - ψ (h j) • ω' j
    have hη_h : η (h j) = 0 := by simp [η, hω'_h j]
    have h1 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] i, Function.update ω' j η i)) heq
    simp only [map_add, PiTensorProduct.dualDistrib_apply] at h1
    have hp_h : (∏ i, Function.update ω' j η i (h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hη_h])
    have hp_g : (∏ i, Function.update ω' j η i (g i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Function.update_of_ne hk_ne]; exact hω_gk)
    have hp_y : (∏ i, Function.update ω' j η i (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Function.update_of_ne hk_ne]; exact hω_yk)
    rw [hp_h, hp_g, hp_y, add_zero, add_zero] at h1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self] at h1
    have herase_ne : (∏ i ∈ Finset.univ.erase j, Function.update ω' j η i (x i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        exact hω'_x_ne i
    have hη_x : η (x j) = 0 := (mul_eq_zero.mp h1.symm).resolve_right herase_ne
    have hψ_sub : ψ (x j - ω' j (x j) • h j) = 0 := by simpa [η, sub_eq_zero, mul_comm] using hη_x
    exact one_ne_zero (hψ.symm.trans hψ_sub)
  have hx_eq_h : (⨂ₜ[K] i, x i) = (⨂ₜ[K] i, h i) :=
    SegreScaleEquiv.tprod_eq (segreScaleEquiv_iff.mpr ⟨fun j ↦ ω' j (x j), hprod_x, hx_col⟩)
  refine ⟨hx_eq_h, ?_⟩
  have heq' := heq
  rw [hx_eq_h] at heq'
  exact (add_left_cancel heq').symm

private lemma kruskal_slice_det_eq {K' : Type*} [CommRing K']
    {a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 Ch Cg : K'}
    (h1 : Ch = a0 * (a1 * a2) + c0 * (c1 * c2))
    (h2 : Cg = b0 * (b1 * b2) + d0 * (d1 * d2))
    (h3 : 0 = a0 * (a1 * b2) + c0 * (c1 * d2))
    (h4 : 0 = b0 * (b1 * a2) + d0 * (d1 * c2)) :
    (a2 * d2 - b2 * c2) * ((a0 * a1) * (d0 * d1) - (b0 * b1) * (c0 * c1)) = Ch * Cg := by
  calc (a2 * d2 - b2 * c2) * ((a0 * a1) * (d0 * d1) - (b0 * b1) * (c0 * c1))
      = (a0 * (a1 * a2) + c0 * (c1 * c2)) * (b0 * (b1 * b2) + d0 * (d1 * d2)) -
        (a0 * (a1 * b2) + c0 * (c1 * d2)) * (b0 * (b1 * a2) + d0 * (d1 * c2)) := by ring
    _ = Ch * Cg - 0 * 0 := by rw [← h1, ← h2, ← h3, ← h4]
    _ = Ch * Cg := by ring

/-- Kruskal's rank-two uniqueness theorem over an arbitrary field `K`: if `h, g ∈ NonzeroFactors V`
satisfy `PiTensorProduct.IsThreeSlotIndependent`, then
`(⨂ₜ[K] i, h i) + (⨂ₜ[K] i, g i) = (⨂ₜ[K] i, x i) + (⨂ₜ[K] i, y i)` holds if and only if the
pure summands match directly or after transposition. -/
theorem tprod_add_tprod_eq_iff_of_isThreeSlotIndependent [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {h g x y : ∀ i, V i}
    (hh : h ∈ NonzeroFactors V) (hg : g ∈ NonzeroFactors V)
    (h3 : IsThreeSlotIndependent K h g) :
    ((⨂ₜ[K] i, h i) + (⨂ₜ[K] i, g i) = (⨂ₜ[K] i, x i) + (⨂ₜ[K] i, y i)) ↔
      (((⨂ₜ[K] i, x i) = (⨂ₜ[K] i, h i) ∧ (⨂ₜ[K] i, y i) = (⨂ₜ[K] i, g i)) ∨
        ((⨂ₜ[K] i, x i) = (⨂ₜ[K] i, g i) ∧ (⨂ₜ[K] i, y i) = (⨂ₜ[K] i, h i))) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · classical
    have hh' := mem_nonzeroFactors_iff.mp hh
    have hg' := mem_nonzeroFactors_iff.mp hg
    have hdual_both : ∀ i : ι, ∃ α : Module.Dual K (V i), α (h i) ≠ 0 ∧ α (g i) ≠ 0 := fun i ↦ by
      obtain ⟨α₁, hα₁⟩ := Module.Projective.exists_dual_eq_one K (hh' i)
      obtain ⟨α₂, hα₂⟩ := Module.Projective.exists_dual_eq_one K (hg' i)
      by_cases h1 : α₁ (g i) = 0
      · by_cases h2 : α₂ (h i) = 0
        · exact ⟨α₁ + α₂, by simp [hα₁, h2], by simp [h1, hα₂]⟩
        · exact ⟨α₂, h2, by rw [hα₂]; exact one_ne_zero⟩
      · exact ⟨α₁, by rw [hα₁]; exact one_ne_zero, h1⟩
    cases nonempty_fintype ι
    let fn : ∀ i, Module.Dual K (V i) := fun i ↦ (hdual_both i).choose
    have hfn : ∀ i, fn i (h i) ≠ 0 ∧ fn i (g i) ≠ 0 := fun i ↦ (hdual_both i).choose_spec
    rcases h3 with ⟨i₀, i₁, i₂, h01, h02, h12, hnc0, hnc1, hnc2⟩
    obtain ⟨α₀, β₀, hα₀h, hα₀g, hβ₀h, hβ₀g⟩ := exists_biorthogonal_dual_of_isNoncollinearAt hnc0
    obtain ⟨α₁, β₁, hα₁h, hα₁g, hβ₁h, hβ₁g⟩ := exists_biorthogonal_dual_of_isNoncollinearAt hnc1
    obtain ⟨α₂, β₂, hα₂h, hα₂g, hβ₂h, hβ₂g⟩ := exists_biorthogonal_dual_of_isNoncollinearAt hnc2
    let Rset : Finset ι := ((Finset.univ.erase i₀).erase i₁).erase i₂
    have hsplit : ∀ f : ι → K,
        (∏ i : ι, f i) = f i₀ * (f i₁ * (f i₂ * ∏ i ∈ Rset, f i)) := fun f ↦ by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) f
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
        ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase i₁) f
          (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i₂⟩⟩)]
    let mkDual : Module.Dual K (V i₀) → Module.Dual K (V i₁) → Module.Dual K (V i₂) →
        (∀ i, Module.Dual K (V i)) := fun φ₀ φ₁ φ₂ i ↦
      if h_0 : i = i₀ then h_0 ▸ φ₀
      else if h_1 : i = i₁ then h_1 ▸ φ₁
      else if h_2 : i = i₂ then h_2 ▸ φ₂
      else fn i
    have hmk_0 : ∀ φ₀ φ₁ φ₂, mkDual φ₀ φ₁ φ₂ i₀ = φ₀ := fun _ _ _ ↦ by simp [mkDual]
    have hmk_1 : ∀ φ₀ φ₁ φ₂, mkDual φ₀ φ₁ φ₂ i₁ = φ₁ := fun _ _ _ ↦ by simp [mkDual, h01.symm]
    have hmk_2 : ∀ φ₀ φ₁ φ₂, mkDual φ₀ φ₁ φ₂ i₂ = φ₂ :=
      fun _ _ _ ↦ by simp [mkDual, h02.symm, h12.symm]
    have hmk_R : ∀ φ₀ φ₁ φ₂, ∀ i ∈ Rset, mkDual φ₀ φ₁ φ₂ i = fn i := fun _ _ _ i hi ↦ by
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi0 : i ≠ i₀ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
      simp [mkDual, hi0, hi1, hi2]
    have heval : ∀ (φ₀ : Module.Dual K (V i₀)) (φ₁ : Module.Dual K (V i₁))
        (φ₂ : Module.Dual K (V i₂)),
        φ₀ (h i₀) * (φ₁ (h i₁) * (φ₂ (h i₂) * ∏ i ∈ Rset, fn i (h i))) +
          φ₀ (g i₀) * (φ₁ (g i₁) * (φ₂ (g i₂) * ∏ i ∈ Rset, fn i (g i))) =
        φ₀ (x i₀) * (φ₁ (x i₁) * (φ₂ (x i₂) * ∏ i ∈ Rset, fn i (x i))) +
          φ₀ (y i₀) * (φ₁ (y i₁) * (φ₂ (y i₂) * ∏ i ∈ Rset, fn i (y i))) := fun φ₀ φ₁ φ₂ ↦ by
      have h1 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] i, mkDual φ₀ φ₁ φ₂ i)) heq
      simp only [map_add, PiTensorProduct.dualDistrib_apply] at h1
      rw [hsplit, hsplit, hsplit, hsplit] at h1
      simp only [hmk_0, hmk_1, hmk_2] at h1
      have pr : ∀ z : ∀ i, V i,
          (∏ i ∈ Rset, mkDual φ₀ φ₁ φ₂ i (z i)) = ∏ i ∈ Rset, fn i (z i) := fun z ↦
        Finset.prod_congr rfl fun i hi ↦ by rw [hmk_R φ₀ φ₁ φ₂ i hi]
      simpa only [pr] using h1
    let Ch : K := ∏ i ∈ Rset, fn i (h i)
    let Cg : K := ∏ i ∈ Rset, fn i (g i)
    let Cx : K := ∏ i ∈ Rset, fn i (x i)
    let Cy : K := ∏ i ∈ Rset, fn i (y i)
    have hCh_ne : Ch ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hfn i).1
    have hCg_ne : Cg ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hfn i).2
    have e_aaa := heval α₀ α₁ α₂
    have e_bbb := heval β₀ β₁ β₂
    have e_aab := heval α₀ α₁ β₂
    have e_aba := heval α₀ β₁ α₂
    have e_baa := heval β₀ α₁ α₂
    have e_abb := heval α₀ β₁ β₂
    have e_bab := heval β₀ α₁ β₂
    have e_bba := heval β₀ β₁ α₂
    simp only [hα₀h, hα₀g, hβ₀h, hβ₀g, hα₁h, hα₁g, hβ₁h, hβ₁g, hα₂h, hα₂g, hβ₂h, hβ₂g,
      one_mul, zero_mul, add_zero, zero_add] at e_aaa e_bbb e_aab e_aba e_baa e_abb e_bab e_bba
    change Ch = α₀ (x i₀) * (α₁ (x i₁) * (α₂ (x i₂) * Cx)) +
      α₀ (y i₀) * (α₁ (y i₁) * (α₂ (y i₂) * Cy)) at e_aaa
    change Cg = β₀ (x i₀) * (β₁ (x i₁) * (β₂ (x i₂) * Cx)) +
      β₀ (y i₀) * (β₁ (y i₁) * (β₂ (y i₂) * Cy)) at e_bbb
    change 0 = α₀ (x i₀) * (α₁ (x i₁) * (β₂ (x i₂) * Cx)) +
      α₀ (y i₀) * (α₁ (y i₁) * (β₂ (y i₂) * Cy)) at e_aab
    change 0 = α₀ (x i₀) * (β₁ (x i₁) * (α₂ (x i₂) * Cx)) +
      α₀ (y i₀) * (β₁ (y i₁) * (α₂ (y i₂) * Cy)) at e_aba
    change 0 = β₀ (x i₀) * (α₁ (x i₁) * (α₂ (x i₂) * Cx)) +
      β₀ (y i₀) * (α₁ (y i₁) * (α₂ (y i₂) * Cy)) at e_baa
    change 0 = α₀ (x i₀) * (β₁ (x i₁) * (β₂ (x i₂) * Cx)) +
      α₀ (y i₀) * (β₁ (y i₁) * (β₂ (y i₂) * Cy)) at e_abb
    change 0 = β₀ (x i₀) * (α₁ (x i₁) * (β₂ (x i₂) * Cx)) +
      β₀ (y i₀) * (α₁ (y i₁) * (β₂ (y i₂) * Cy)) at e_bab
    change 0 = β₀ (x i₀) * (β₁ (x i₁) * (α₂ (x i₂) * Cx)) +
      β₀ (y i₀) * (β₁ (y i₁) * (α₂ (y i₂) * Cy)) at e_bba
    have hD2_id :
        (α₂ (x i₂) * β₂ (y i₂) - β₂ (x i₂) * α₂ (y i₂)) *
          ((α₀ (x i₀) * α₁ (x i₁)) * (β₀ (y i₀) * β₁ (y i₁)) -
            (β₀ (x i₀) * β₁ (x i₁)) * (α₀ (y i₀) * α₁ (y i₁))) * (Cx * Cy) = Ch * Cg := by
      linear_combination kruskal_slice_det_eq
        (a0 := α₀ (x i₀)) (b0 := β₀ (x i₀)) (a1 := α₁ (x i₁)) (b1 := β₁ (x i₁))
        (a2 := α₂ (x i₂) * Cx) (b2 := β₂ (x i₂) * Cx)
        (c0 := α₀ (y i₀)) (d0 := β₀ (y i₀)) (c1 := α₁ (y i₁)) (d1 := β₁ (y i₁))
        (c2 := α₂ (y i₂) * Cy) (d2 := β₂ (y i₂) * Cy) e_aaa e_bbb e_aab e_bba
    have hD0_id :
        (α₀ (x i₀) * β₀ (y i₀) - β₀ (x i₀) * α₀ (y i₀)) *
          ((α₁ (x i₁) * α₂ (x i₂)) * (β₁ (y i₁) * β₂ (y i₂)) -
            (β₁ (x i₁) * β₂ (x i₂)) * (α₁ (y i₁) * α₂ (y i₂))) * (Cx * Cy) = Ch * Cg := by
      linear_combination kruskal_slice_det_eq
        (a0 := α₁ (x i₁)) (b0 := β₁ (x i₁)) (a1 := α₂ (x i₂) * Cx) (b1 := β₂ (x i₂) * Cx)
        (a2 := α₀ (x i₀)) (b2 := β₀ (x i₀))
        (c0 := α₁ (y i₁)) (d0 := β₁ (y i₁)) (c1 := α₂ (y i₂) * Cy) (d1 := β₂ (y i₂) * Cy)
        (c2 := α₀ (y i₀)) (d2 := β₀ (y i₀)) (Ch := Ch) (Cg := Cg)
        (by linear_combination e_aaa) (by linear_combination e_bbb)
        (by linear_combination e_baa) (by linear_combination e_abb)
    have hD1_id :
        (α₁ (x i₁) * β₁ (y i₁) - β₁ (x i₁) * α₁ (y i₁)) *
          ((α₀ (x i₀) * α₂ (x i₂)) * (β₀ (y i₀) * β₂ (y i₂)) -
            (β₀ (x i₀) * β₂ (x i₂)) * (α₀ (y i₀) * α₂ (y i₂))) * (Cx * Cy) = Ch * Cg := by
      linear_combination kruskal_slice_det_eq
        (a0 := α₀ (x i₀)) (b0 := β₀ (x i₀)) (a1 := α₂ (x i₂) * Cx) (b1 := β₂ (x i₂) * Cx)
        (a2 := α₁ (x i₁)) (b2 := β₁ (x i₁))
        (c0 := α₀ (y i₀)) (d0 := β₀ (y i₀)) (c1 := α₂ (y i₂) * Cy) (d1 := β₂ (y i₂) * Cy)
        (c2 := α₁ (y i₁)) (d2 := β₁ (y i₁)) (Ch := Ch) (Cg := Cg)
        (by linear_combination e_aaa) (by linear_combination e_bbb)
        (by linear_combination e_aba) (by linear_combination e_bab)
    have hChg_ne : Ch * Cg ≠ 0 := mul_ne_zero hCh_ne hCg_ne
    have hD0_ne : α₀ (x i₀) * β₀ (y i₀) - β₀ (x i₀) * α₀ (y i₀) ≠ 0 :=
      fun h0 ↦ hChg_ne (by rw [← hD0_id, h0]; ring)
    have hD1_ne : α₁ (x i₁) * β₁ (y i₁) - β₁ (x i₁) * α₁ (y i₁) ≠ 0 :=
      fun h0 ↦ hChg_ne (by rw [← hD1_id, h0]; ring)
    have hD2_ne : α₂ (x i₂) * β₂ (y i₂) - β₂ (x i₂) * α₂ (y i₂) ≠ 0 :=
      fun h0 ↦ hChg_ne (by rw [← hD2_id, h0]; ring)
    have hCy_ne : Cy ≠ 0 := fun h0 ↦ hChg_ne (by rw [← hD0_id, h0]; ring)
    have hy_a0b1 : α₀ (y i₀) * β₁ (y i₁) = 0 := by
      have hc : (α₂ (x i₂) * β₂ (y i₂) - β₂ (x i₂) * α₂ (y i₂)) *
          (α₀ (y i₀) * β₁ (y i₁) * Cy) = 0 := by
        linear_combination -α₂ (x i₂) * e_abb + β₂ (x i₂) * e_aba
      exact ((mul_eq_zero.mp hc).resolve_left hD2_ne |> mul_eq_zero.mp).resolve_right hCy_ne
    have hy_b0a1 : β₀ (y i₀) * α₁ (y i₁) = 0 := by
      have hc : (α₂ (x i₂) * β₂ (y i₂) - β₂ (x i₂) * α₂ (y i₂)) *
          (β₀ (y i₀) * α₁ (y i₁) * Cy) = 0 := by
        linear_combination -α₂ (x i₂) * e_bab + β₂ (x i₂) * e_baa
      exact ((mul_eq_zero.mp hc).resolve_left hD2_ne |> mul_eq_zero.mp).resolve_right hCy_ne
    have hy0_not_both : ¬ (α₀ (y i₀) = 0 ∧ β₀ (y i₀) = 0) := by
      rintro ⟨ha0, hb0⟩
      exact hD0_ne (by rw [ha0, hb0]; ring)
    rcases not_and_or.mp hy0_not_both with ha0y_ne | hb0y_ne
    · right
      have hb1y : β₁ (y i₁) = 0 := (mul_eq_zero.mp hy_a0b1).resolve_left ha0y_ne
      have ha1y_ne : α₁ (y i₁) ≠ 0 := fun h0 ↦ hD1_ne (by rw [h0, hb1y]; ring)
      have hb0y : β₀ (y i₀) = 0 := (mul_eq_zero.mp hy_b0a1).resolve_right ha1y_ne
      have heq_swap : (⨂ₜ[K] i, g i) + (⨂ₜ[K] i, h i) = (⨂ₜ[K] i, x i) + (⨂ₜ[K] i, y i) := by
        rw [add_comm]; exact heq
      exact tprod_eq_of_matching_biorthogonal hg h01 hβ₀g hβ₀h hβ₁g hβ₁h heq_swap hb0y hb1y
    · left
      have ha1y : α₁ (y i₁) = 0 := (mul_eq_zero.mp hy_b0a1).resolve_left hb0y_ne
      have hb1y_ne : β₁ (y i₁) ≠ 0 := fun h0 ↦ hD1_ne (by rw [ha1y, h0]; ring)
      have ha0y : α₀ (y i₀) = 0 := (mul_eq_zero.mp hy_a0b1).resolve_right hb1y_ne
      exact tprod_eq_of_matching_biorthogonal hh h01 hα₀h hα₀g hα₁h hα₁g heq ha0y ha1y
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [hx, hy]
    · rw [hx, hy, add_comm]

/-- Coordinate Kruskal rank-two uniqueness over an arbitrary field `K`: if `h, g` have all slot
entries nonzero and satisfy `PiTensorProduct.IsThreeSlotIndependent`, then
`P(h) + P(g) = P(x) + P(y)` holds if and only if the pure coordinate summands match directly or
after transposition. -/
theorem coordSegreMap_add_eq_iff_of_isThreeSlotIndependent [Fintype ι] {κ : ι → Type*}
    [∀ i, Finite (κ i)]
    {h g x y : ∀ i, κ i → K}
    (hh : h ∈ NonzeroFactors (fun i ↦ κ i → K))
    (hg : g ∈ NonzeroFactors (fun i ↦ κ i → K))
    (h3 : IsThreeSlotIndependent K h g) :
    (coordSegreMap K κ h + coordSegreMap K κ g =
      coordSegreMap K κ x + coordSegreMap K κ y) ↔
      ((coordSegreMap K κ x = coordSegreMap K κ h ∧
          coordSegreMap K κ y = coordSegreMap K κ g) ∨
        (coordSegreMap K κ x = coordSegreMap K κ g ∧
          coordSegreMap K κ y = coordSegreMap K κ h)) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have ht : (⨂ₜ[K] i, h i) + (⨂ₜ[K] i, g i) = (⨂ₜ[K] i, x i) + (⨂ₜ[K] i, y i) := by
      apply (piFunEquiv (R := K) κ).injective
      simpa [map_add] using heq
    rcases (tprod_add_tprod_eq_iff_of_isThreeSlotIndependent hh hg h3).mp ht with
      ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; exact ⟨by simpa using congrArg (piFunEquiv (R := K) κ) hx,
        by simpa using congrArg (piFunEquiv (R := K) κ) hy⟩
    · right; exact ⟨by simpa using congrArg (piFunEquiv (R := K) κ) hx,
        by simpa using congrArg (piFunEquiv (R := K) κ) hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [hx, hy]
    · rw [hx, hy, add_comm]

end KruskalRankTwoUniqueness

/-! ### Nontrivial positive and negative witnesses -/

section NonVacuityWitnesses

private lemma finThreeStdBasis_isNoncollinearAt (i : Fin 3) :
    IsNoncollinearAt ℝ (M := fun _ : Fin 3 ↦ Fin 2 → ℝ) i
      (fun _ : Fin 3 ↦ Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ))
      (fun _ : Fin 3 ↦ Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)) := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have s00 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have s01 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have s10 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have s11 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  rw [s00, s10, mul_one, mul_zero, add_zero] at h0
  rw [s01, s11, mul_zero, mul_one, zero_add] at h1
  exact ⟨h0, h1⟩

private lemma finThreeStdBasis_isThreeSlotIndependent :
    IsThreeSlotIndependent ℝ (M := fun _ : Fin 3 ↦ Fin 2 → ℝ)
      (fun _ : Fin 3 ↦ Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ))
      (fun _ : Fin 3 ↦ Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)) :=
  ⟨0, 1, 2, by decide, by decide, by decide,
    finThreeStdBasis_isNoncollinearAt 0,
    finThreeStdBasis_isNoncollinearAt 1,
    finThreeStdBasis_isNoncollinearAt 2⟩

private lemma stdRankTwo_fin_three_not_isTwoSlotCollinearRankTwo {i₀ i₁ : Fin 3} (h01 : i₀ ≠ i₁) :
    ¬ IsTwoSlotCollinearRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) i₀ i₁
      (stdRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ 0) (fun _ ↦ 1)) := by
  intro hcol
  rcases isTwoSlotCollinearRankTwo_iff.mp hcol with ⟨v, x₀, y₀, x₁, y₁, heq⟩
  rw [stdRankTwo_def] at heq
  let κ₃ : Fin 3 → Type := fun _ ↦ Fin 2
  let h : ∀ i, κ₃ i → ℝ := fun _ ↦ Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)
  let g : ∀ i, κ₃ i → ℝ := fun _ ↦ Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)
  have hh : h ∈ NonzeroFactors (fun i ↦ κ₃ i → ℝ) :=
    mem_nonzeroFactors_iff.mpr fun _ hi ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h] using congrFun hi (0 : Fin 2))
  have hg : g ∈ NonzeroFactors (fun i ↦ κ₃ i → ℝ) :=
    mem_nonzeroFactors_iff.mpr fun _ gi ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [g] using congrFun gi (1 : Fin 2))
  have h3 : IsThreeSlotIndependent ℝ h g := finThreeStdBasis_isThreeSlotIndependent
  let S : Finset (Fin 3) := (Finset.univ.erase i₀).erase i₁
  have hS_pos : 0 < S.card := by
    have hc1 := Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)
    have hc0 := Finset.card_erase_of_mem (Finset.mem_univ i₀)
    change 0 < ((Finset.univ.erase i₀).erase i₁).card
    rw [hc1, hc0, Finset.card_fin]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hS_pos
  have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
  have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  let x' : ∀ i, κ₃ i → ℝ := fun i ↦
    if h_0 : i = i₀ then h_0 ▸ x₀ else if h_1 : i = i₁ then h_1 ▸ x₁ else v i
  let y' : ∀ i, κ₃ i → ℝ := fun i ↦
    if h_0 : i = i₀ then h_0 ▸ y₀ else if h_1 : i = i₁ then h_1 ▸ y₁ else v i
  have hxk : x' k = v k := by simp [x', hk0, hk1]
  have hyk : y' k = v k := by simp [y', hk0, hk1]
  have heq' : coordSegreMap ℝ κ₃ h + coordSegreMap ℝ κ₃ g =
      coordSegreMap ℝ κ₃ x' + coordSegreMap ℝ κ₃ y' := heq.symm
  have s01 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have hcontra : ∀ u w : ∀ i, κ₃ i → ℝ, u k = v k → w k = v k →
      coordSegreMap ℝ κ₃ u = coordSegreMap ℝ κ₃ h →
      coordSegreMap ℝ κ₃ w = coordSegreMap ℝ κ₃ g → False := by
    intro u w huk hwk huh hwg
    rcases segreScaleEquiv_iff.mp
      ((coordSegreMap_eq_iff_segreScaleEquiv hh).mp huh.symm) with ⟨μ, hμ_prod, hμ⟩
    rcases segreScaleEquiv_iff.mp
      ((coordSegreMap_eq_iff_segreScaleEquiv hg).mp hwg.symm) with ⟨ν, _, hν⟩
    have hμk := congrFun (hμ k) (1 : Fin 2)
    simp only [h, Pi.smul_apply, smul_eq_mul, s01, huk] at hμk
    have hμk_ne : μ k ≠ 0 := fun z ↦
      (one_ne_zero : (1 : ℝ) ≠ 0)
        (hμ_prod.symm.trans (Finset.prod_eq_zero (Finset.mem_univ k) z))
    have hvk1 : v k 1 = 0 := (mul_eq_zero.mp hμk.symm).resolve_left hμk_ne
    have hgk1 := congrFun (hν k) (1 : Fin 2)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hwk, hvk1, mul_zero] at hgk1
    exact (one_ne_zero : (1 : ℝ) ≠ 0) hgk1
  rcases (coordSegreMap_add_eq_iff_of_isThreeSlotIndependent hh hg h3).mp heq' with
    ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hcontra x' y' hxk hyk hx hy
  · exact hcontra y' x' hyk hxk hy hx

/-- Positive non-vacuity witness on `Fin 3 → Fin 2 → ℝ` for `PiTensorProduct.IsNoncollinearAt`. -/
theorem exists_nontrivial_isNoncollinearAt :
    ∃ h g : Fin 3 → Fin 2 → ℝ,
      Nontrivial (Fin 3 → Fin 2 → ℝ) ∧ IsNoncollinearAt ℝ (0 : Fin 3) h g :=
  ⟨_, _, inferInstance, finThreeStdBasis_isNoncollinearAt 0⟩

/-- Negative non-tautology witness on `Fin 3 → Fin 2 → ℝ` for `PiTensorProduct.IsNoncollinearAt`
with nonzero collinear tuples `(1, 1)` and `(2, 2)`. -/
theorem exists_nontrivial_not_isNoncollinearAt :
    ∃ h g : Fin 3 → Fin 2 → ℝ,
      Nontrivial (Fin 3 → Fin 2 → ℝ) ∧
        h ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 2 → ℝ) ∧
        g ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 2 → ℝ) ∧
        ¬ IsNoncollinearAt ℝ (0 : Fin 3) h g := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 2, inferInstance,
    mem_nonzeroFactors_iff.mpr fun _ h0 ↦ one_ne_zero (congrFun h0 0),
    mem_nonzeroFactors_iff.mpr fun _ g0 ↦ two_ne_zero (congrFun g0 0), fun hnc ↦ ?_⟩
  have hrel : (2 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) + (-1 : ℝ) • (fun _ : Fin 2 ↦ (2 : ℝ)) = 0 := by
    ext z; simp
  exact two_ne_zero (hnc 2 (-1) hrel).1

/-- Positive non-vacuity witness on `Fin 3 → Fin 2 → ℝ` for
`PiTensorProduct.IsThreeSlotIndependent`. -/
theorem exists_nontrivial_isThreeSlotIndependent :
    ∃ h g : Fin 3 → Fin 2 → ℝ,
      Nontrivial (Fin 3 → Fin 2 → ℝ) ∧ IsThreeSlotIndependent ℝ h g :=
  ⟨_, _, inferInstance, finThreeStdBasis_isThreeSlotIndependent⟩

/-- Negative non-tautology witness on `Fin 3 → Fin 2 → ℝ` for
`PiTensorProduct.IsThreeSlotIndependent` with nonzero factor tuples. -/
theorem exists_nontrivial_not_isThreeSlotIndependent :
    ∃ h g : Fin 3 → Fin 2 → ℝ,
      Nontrivial (Fin 3 → Fin 2 → ℝ) ∧
        h ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 2 → ℝ) ∧
        g ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 2 → ℝ) ∧
        ¬ IsThreeSlotIndependent ℝ h g := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 2, inferInstance,
    mem_nonzeroFactors_iff.mpr fun _ h0 ↦ one_ne_zero (congrFun h0 0),
    mem_nonzeroFactors_iff.mpr fun _ g0 ↦ two_ne_zero (congrFun g0 0), ?_⟩
  rintro ⟨i₀, _, _, _, _, _, hnc0, _, _⟩
  have hrel : (2 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) + (-1 : ℝ) • (fun _ : Fin 2 ↦ (2 : ℝ)) = 0 := by
    ext z; simp
  exact two_ne_zero (hnc0 2 (-1) hrel).1

/-- Positive non-vacuity witness on `(Fin 3 → Fin 2) → ℝ` for
`PiTensorProduct.IsTwoSlotCollinearRankTwo` at slots `(0, 1)`. -/
theorem exists_nontrivial_isTwoSlotCollinearRankTwo :
    ∃ T : (Fin 3 → Fin 2) → ℝ,
      Nontrivial ((Fin 3 → Fin 2) → ℝ) ∧ T ≠ 0 ∧
        IsTwoSlotCollinearRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) 0 1 T := by
  let e0 : Fin 2 → ℝ := Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1
  let e1 : Fin 2 → ℝ := Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 1
  let f2 : Fin 3 → Fin 2 → ℝ := fun i ↦ if i = 2 then e0 else e1
  let T : (Fin 3 → Fin 2) → ℝ :=
    coordSegreMap ℝ (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ e0) +
      coordSegreMap ℝ (fun _ : Fin 3 ↦ Fin 2) f2
  refine ⟨T, inferInstance, ?_, ⟨fun _ ↦ e0, e0, e1, e0, e1, ?_⟩⟩
  · intro h0
    have hval := congrFun h0 (fun _ ↦ 0)
    simp only [T, f2, Pi.add_apply, coordSegreMap_apply, Fin.prod_univ_three, Pi.zero_apply]
      at hval
    have s00 : e0 0 = 1 := by simp [e0]
    have s10 : e1 0 = 0 := by simp [e1]
    have h02 : ((0 : Fin 3) = 2) = False := by decide
    simp only [h02, ↓reduceIte, s00, s10] at hval
    norm_num at hval
  · ext p
    simp only [T, f2, Pi.add_apply, coordSegreMap_apply]
    apply congrArg₂ (· + ·)
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      fin_cases i <;> rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      fin_cases i <;> rfl

/-- Negative non-tautology witness on `(Fin 3 → Fin 2) → ℝ` for
`PiTensorProduct.IsTwoSlotCollinearRankTwo` at slots `(0, 1)`. -/
theorem exists_nontrivial_not_isTwoSlotCollinearRankTwo :
    ∃ T : (Fin 3 → Fin 2) → ℝ,
      Nontrivial ((Fin 3 → Fin 2) → ℝ) ∧
        T ∈ coordSigmaLocus ℝ (fun _ : Fin 3 ↦ Fin 2) 2 ∧
        ¬ IsTwoSlotCollinearRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) 0 1 T := by
  refine ⟨stdRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ 0) (fun _ ↦ 1), inferInstance, ?_,
    stdRankTwo_fin_three_not_isTwoSlotCollinearRankTwo (by decide)⟩
  rw [stdRankTwo_def]
  exact mem_coordSigmaLocus_two_iff.mpr ⟨_, _, rfl⟩

/-- Positive non-vacuity witness on `(Fin 3 → Fin 2) → ℝ` for
`PiTensorProduct.coordCollinearDecompLocus`. -/
theorem exists_nontrivial_mem_coordCollinearDecompLocus :
    ∃ T : (Fin 3 → Fin 2) → ℝ,
      Nontrivial ((Fin 3 → Fin 2) → ℝ) ∧ T ≠ 0 ∧
        T ∈ coordCollinearDecompLocus ℝ (fun _ : Fin 3 ↦ Fin 2) := by
  obtain ⟨T, hnt, hne, hcol⟩ := exists_nontrivial_isTwoSlotCollinearRankTwo
  exact ⟨T, hnt, hne, mem_coordCollinearDecompLocus_iff.mpr (Or.inr ⟨0, 1, by decide, hcol⟩)⟩

/-- On `Fin 3 → Fin 2` over `ℝ`, the standard rank-two tensor
`stdRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ 0) (fun _ ↦ 1)` belongs to
`coordSigmaLocus ℝ _ 2 \ coordCollinearDecompLocus ℝ _`. -/
theorem stdRankTwo_fin_three_mem_diff_coordCollinearDecompLocus :
    stdRankTwo ℝ (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ 0) (fun _ ↦ 1) ∈
      coordSigmaLocus ℝ (fun _ : Fin 3 ↦ Fin 2) 2 \
        coordCollinearDecompLocus ℝ (fun _ : Fin 3 ↦ Fin 2) := by
  refine ⟨by rw [stdRankTwo_def]; exact mem_coordSigmaLocus_two_iff.mpr ⟨_, _, rfl⟩, ?_⟩
  rw [mem_coordCollinearDecompLocus_iff]
  rintro (h1 | ⟨i₀, i₁, h01, hcol⟩)
  · rcases mem_coordSegreCone_iff.mp h1 with ⟨z, hz⟩
    have p000 := congrFun hz (fun _ ↦ 0)
    have p111 := congrFun hz (fun _ ↦ 1)
    have p011 := congrFun hz (fun i : Fin 3 ↦ if i = 0 then 0 else 1)
    simp only [coordSegreMap_apply, stdRankTwo_apply, Fin.prod_univ_three] at p000 p111 p011
    have s00 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)) 0 = 1 := by simp
    have s01 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)) 1 = 0 := by simp
    have s10 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 (1 : ℝ)) 0 = 0 := by simp
    have s11 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 (1 : ℝ)) 1 = 1 := by simp
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    simp only [↓reduceIte, h10, h20, s00, s01, s10, s11] at p000 p111 p011
    have hz00 : z 0 0 ≠ 0 := fun h0 ↦ by rw [h0] at p000; norm_num at p000
    have hz11 : z 1 1 ≠ 0 := fun h0 ↦ by rw [h0] at p111; norm_num at p111
    have hz21 : z 2 1 ≠ 0 := fun h0 ↦ by rw [h0] at p111; norm_num at p111
    exact mul_ne_zero (mul_ne_zero hz00 hz11) hz21 (by linarith)
  · exact stdRankTwo_fin_three_not_isTwoSlotCollinearRankTwo h01 hcol

/-- Negative non-tautology witness on `(Fin 3 → Fin 2) → ℝ` showing that
`PiTensorProduct.coordCollinearDecompLocus` is a proper subset of `coordSigmaLocus ℝ _ 2`. -/
theorem exists_nontrivial_mem_diff_coordCollinearDecompLocus :
    ∃ T : (Fin 3 → Fin 2) → ℝ,
      Nontrivial ((Fin 3 → Fin 2) → ℝ) ∧
        T ∈ coordSigmaLocus ℝ (fun _ : Fin 3 ↦ Fin 2) 2 \
          coordCollinearDecompLocus ℝ (fun _ : Fin 3 ↦ Fin 2) :=
  ⟨_, inferInstance, stdRankTwo_fin_three_mem_diff_coordCollinearDecompLocus⟩

end NonVacuityWitnesses

end PiTensorProduct
