module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Induction.GelfandPair
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import PaperLib.RepresentationTheory.SymmetricGroup.TwoRowDimensions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.RepresentationTheory.Symmetric.Alternating
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# Symmetric Gelfand Pair $(S_{k+l}, S_k \times S_l)$ and Two-Row Character Vanishing

This module defines subgroup-averaged spherical functions on finite groups and the block-overlap
statistic on `S_{k+l}`, proves that `(S_{k+l}, Equiv.Perm.finBlockSubgroup k l)` is a finite
Gelfand pair, computes the identity value of its Specht spherical functions, and establishes
vanishing of block-averaged Specht characters outside two-row partitions `(k + l - h, h)` with
`h ≤ min k l` under standard Lean axioms.

## Main declarations

* `Subgroup.sphericalFunction`, `Subgroup.sphericalFunction_def`,
  `Subgroup.sphericalFunction_apply`, `Subgroup.sphericalFunction_zero`,
  `Subgroup.sphericalFunction_bot`, `Subgroup.sphericalFunction_const`,
  `Subgroup.sphericalFunction_one`, `Subgroup.sphericalFunction_mul_left`,
  `Subgroup.sphericalFunction_mul_right`, `Subgroup.sphericalFunction_inv`.
* `Equiv.Perm.finBlockOverlap`,
  `Equiv.Perm.finBlockOverlap_def`, `Equiv.Perm.finBlockOverlap_one`,
  `Equiv.Perm.finBlockOverlap_le_left`, `Equiv.Perm.finBlockOverlap_le_right`,
  `Equiv.Perm.sub_finBlockOverlap_le_min`, `Equiv.Perm.finBlockOverlap_inv`,
  `Equiv.Perm.finBlockOverlap_finSumPerm_mul`, `Equiv.Perm.finBlockOverlap_mul_finSumPerm`,
  `Equiv.Perm.finBlockOverlap_mul_left`, `Equiv.Perm.finBlockOverlap_mul_right`,
  `Equiv.Perm.finBlockOverlap_mul_left_right`, `Equiv.Perm.card_sub_finBlockOverlap_eq`.
* `Equiv.Perm.isGelfandPair_finBlockSubgroup`,
  `Equiv.Perm.sphericalFunction_finBlockSubgroup_one`,
  `Equiv.Perm.sum_finBlockSubgroup_spechtChar_eq_zero_of_not_twoRow`,
  `Equiv.Perm.sum_finBlockSubgroup_mul_spechtChar_eq_zero_of_not_twoRow`,
  `Equiv.Perm.sum_finSumPerm_inv_mul_spechtChar_eq_zero_of_not_twoRow`,
  `Equiv.Perm.sum_finSumPerm_spechtChar_eq_zero_of_not_twoRow`.

## Source correspondence

* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups:
  Representation Theory, Gelfand Pairs and Markov Chains*, Cambridge Univ. Press (2008).
-/

public section

open CategoryTheory Finset
open scoped BigOperators Nat

/-! ### 1. Subgroup-Averaged Spherical Functions -/

namespace Subgroup

/-- The $H$-averaged spherical function attached to $\chi : G \to K$, defined via finite-support
summation as $\omega(g) = |H|^{-1} \sum_{u \in H} \chi(g^{-1} u)$. -/
noncomputable def sphericalFunction {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) (χ : G → K) (g : G) : K :=
  (Nat.card H : K)⁻¹ * ∑ᶠ u : H, χ (g⁻¹ * (u : G))

/-- Unapplied definitional equation for `Subgroup.sphericalFunction`. -/
theorem sphericalFunction_def {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) (χ : G → K) :
    H.sphericalFunction χ = fun g ↦ (Nat.card H : K)⁻¹ * ∑ᶠ u : H, χ (g⁻¹ * (u : G)) := by
  rfl

/-- Pointwise evaluation formula for `Subgroup.sphericalFunction`. -/
theorem sphericalFunction_apply {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) (χ : G → K) (g : G) :
    H.sphericalFunction χ g = (Nat.card H : K)⁻¹ * ∑ᶠ u : H, χ (g⁻¹ * (u : G)) := by
  rfl

/-- Averaging the zero function yields zero. -/
@[simp, grind =]
theorem sphericalFunction_zero {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) (g : G) :
    H.sphericalFunction (0 : G → K) g = 0 := by
  simp [sphericalFunction_apply]

/-- Averaging over the trivial subgroup `⊥` evaluates `χ` at `g⁻¹`. -/
@[simp, grind =]
theorem sphericalFunction_bot {G K : Type*} [Group G] [Field K]
    (χ : G → K) (g : G) :
    (⊥ : Subgroup G).sphericalFunction χ g = χ g⁻¹ := by
  have : Fintype (⊥ : Subgroup G) := Fintype.ofFinite _
  rw [sphericalFunction_apply, finsum_eq_sum_of_fintype, Subgroup.card_bot, Nat.cast_one,
    inv_one, one_mul, Fintype.sum_unique, Subsingleton.elim (default : (⊥ : Subgroup G)) 1,
    Subgroup.coe_one, mul_one]

/-- In characteristic zero, averaging a constant function returns that constant. -/
@[simp]
theorem sphericalFunction_const {G K : Type*} [Group G] [Field K] [CharZero K]
    (H : Subgroup G) [Finite H] (c : K) (g : G) :
    H.sphericalFunction (fun _ ↦ c) g = c := by
  have : Fintype H := Fintype.ofFinite H
  rw [sphericalFunction_apply, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- Value of `Subgroup.sphericalFunction` at `1 : G`. -/
theorem sphericalFunction_one {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) (χ : G → K) :
    H.sphericalFunction χ 1 = (Nat.card H : K)⁻¹ * ∑ᶠ u : H, χ (u : G) := by
  simp [sphericalFunction_apply]

/-- Left $H$-invariance of `Subgroup.sphericalFunction`. -/
@[simp, grind =]
theorem sphericalFunction_mul_left {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) [Finite H] (χ : G → K) (u₀ : H) (g : G) :
    H.sphericalFunction χ ((u₀ : G) * g) = H.sphericalFunction χ g := by
  have : Fintype H := Fintype.ofFinite H
  rw [sphericalFunction_apply, sphericalFunction_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft u₀⁻¹) _ _ fun _ ↦ by simp [mul_assoc]

/-- Right $H$-invariance of `Subgroup.sphericalFunction` for conjugation-invariant functions. -/
theorem sphericalFunction_mul_right {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) [Finite H] {χ : G → K} (hχ : ∀ x y : G, χ (x * y * x⁻¹) = χ y)
    (g : G) (u₀ : H) :
    H.sphericalFunction χ (g * (u₀ : G)) = H.sphericalFunction χ g := by
  have : Fintype H := Fintype.ofFinite H
  rw [sphericalFunction_apply, sphericalFunction_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight u₀⁻¹) _ _ fun u ↦ ?_
  simpa [mul_assoc] using hχ (u₀ : G)⁻¹ (g⁻¹ * ((u * u₀⁻¹ : H) : G))

/-- Inversion symmetry of `Subgroup.sphericalFunction` for inversion-symmetric class functions. -/
theorem sphericalFunction_inv {G K : Type*} [Group G] [Field K]
    (H : Subgroup G) [Finite H] {χ : G → K} (hχ : ∀ x y : G, χ (x * y * x⁻¹) = χ y)
    (hinv : ∀ x : G, χ x⁻¹ = χ x) (g : G) :
    H.sphericalFunction χ g⁻¹ = H.sphericalFunction χ g := by
  have : Fintype H := Fintype.ofFinite H
  rw [sphericalFunction_apply, sphericalFunction_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun u ↦ ?_
  rw [inv_inv, ← hinv (g * (u : G)), mul_inv_rev]
  simpa [mul_assoc] using hχ (u : G)⁻¹ (g⁻¹ * ((u⁻¹ : H) : G))

end Subgroup

/-! ### 2. Block-Overlap Statistic on $S_{k+l}$ -/

namespace Equiv.Perm

@[instance_reducible] private noncomputable def fintypeFinBlockSubgroup (a b : ℕ) :
    Fintype (finBlockSubgroup a b) :=
  Fintype.ofEquiv (Perm (Fin a) × Perm (Fin b)) (finSumPermRangeEquiv a b).toEquiv

/-- Number of elements of the first block `{0, ..., k - 1}` kept inside `{0, ..., k - 1}` by
`g : Equiv.Perm (Fin (k + l))`. -/
def finBlockOverlap {k l : ℕ} (g : Equiv.Perm (Fin (k + l))) : ℕ :=
  #{i : Fin k | (g (Fin.castAdd l i)).1 < k}

/-- Definitional expansion of `Equiv.Perm.finBlockOverlap`. -/
theorem finBlockOverlap_def {k l : ℕ} (g : Equiv.Perm (Fin (k + l))) :
    finBlockOverlap g = #{i : Fin k | (g (Fin.castAdd l i)).1 < k} := by
  rfl

/-- At the identity permutation, `finBlockOverlap` equals `k`. -/
@[simp, grind =]
theorem finBlockOverlap_one {k l : ℕ} :
    finBlockOverlap (1 : Equiv.Perm (Fin (k + l))) = k := by
  rw [finBlockOverlap_def, Finset.filter_eq_self.mpr fun i _ ↦ i.isLt,
    Finset.card_univ, Fintype.card_fin]

/-- `finBlockOverlap g` is bounded above by `k`. -/
theorem finBlockOverlap_le_left {k l : ℕ} (g : Equiv.Perm (Fin (k + l))) :
    finBlockOverlap g ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The number `k - finBlockOverlap g` of elements moved out of the first block is at most `l`. -/
theorem finBlockOverlap_le_right {k l : ℕ} (g : Equiv.Perm (Fin (k + l))) :
    k - finBlockOverlap g ≤ l := by
  rw [finBlockOverlap_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i : Fin k ↦ (g (Fin.castAdd l i)).1 < k)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hle : (Finset.univ.filter fun i : Fin k ↦ ¬ (g (Fin.castAdd l i)).1 < k).card ≤ l := by
    refine (Finset.card_le_card_of_injOn (t := Finset.range l)
      (fun i : Fin k ↦ (g (Fin.castAdd l i)).1 - k) (fun i hi ↦ ?_) ?_).trans_eq
      (Finset.card_range l)
    · rw [Finset.mem_coe, Finset.mem_range]; dsimp only
      have hge := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
      have hlt := (g (Fin.castAdd l i)).isLt; omega
    · intro i₁ hi₁ i₂ hi₂ heq; dsimp only at heq
      have h₁ := Nat.not_lt.mp (Finset.mem_filter.mp hi₁).2
      have h₂ := Nat.not_lt.mp (Finset.mem_filter.mp hi₂).2
      exact Fin.castAdd_injective k l (g.injective (Fin.ext (by omega)))
  omega

/-- `k - finBlockOverlap g` lies in `{0, ..., min k l}`. -/
theorem sub_finBlockOverlap_le_min {k l : ℕ} (g : Equiv.Perm (Fin (k + l))) :
    k - finBlockOverlap g ≤ min k l :=
  le_min (Nat.sub_le _ _) (finBlockOverlap_le_right g)

/-- `finBlockOverlap` is invariant under permutation inversion. -/
@[simp, grind =]
theorem finBlockOverlap_inv {k l : ℕ} (g : Equiv.Perm (Fin (k + l))) :
    finBlockOverlap g⁻¹ = finBlockOverlap g := by
  rw [finBlockOverlap_def, finBlockOverlap_def]
  refine Finset.card_bij
    (fun i hi ↦ (⟨(g⁻¹ (Fin.castAdd l i)).1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : Fin.castAdd l ⟨(g⁻¹ (Fin.castAdd l i)).1, (Finset.mem_filter.mp hi).2⟩ =
        g⁻¹ (Fin.castAdd l i) := Fin.ext rfl
    rw [hcast, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact i.isLt
  · exact Fin.castAdd_injective k l
      (g⁻¹.injective (Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)))
  · have hj' : (g (Fin.castAdd l j)).1 < k := (Finset.mem_filter.mp hj).2
    have hcast : Fin.castAdd l ⟨(g (Fin.castAdd l j)).1, hj'⟩ = g (Fin.castAdd l j) := Fin.ext rfl
    refine ⟨⟨(g (Fin.castAdd l j)).1, hj'⟩, ?_, Fin.ext (by simp [hcast])⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcast, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; exact j.isLt

private lemma finSumPerm_val_lt_iff {k l : ℕ} (σ : Perm (Fin k)) (τ : Perm (Fin l))
    (x : Fin (k + l)) :
    (finSumPerm σ τ x).1 < k ↔ x.1 < k := by
  induction x using Fin.addCases with
  | left i => simp [i.isLt]
  | right j => simp

/-- Left multiplication by `finSumPerm σ τ` preserves `finBlockOverlap`. -/
@[simp, grind =]
theorem finBlockOverlap_finSumPerm_mul {k l : ℕ} (σ : Perm (Fin k)) (τ : Perm (Fin l))
    (g : Perm (Fin (k + l))) :
    finBlockOverlap (finSumPerm σ τ * g) = finBlockOverlap g := by
  simp only [finBlockOverlap_def, Perm.mul_apply, finSumPerm_val_lt_iff]

/-- Right multiplication by `finSumPerm σ τ` preserves `finBlockOverlap`. -/
@[simp, grind =]
theorem finBlockOverlap_mul_finSumPerm {k l : ℕ} (g : Perm (Fin (k + l)))
    (σ : Perm (Fin k)) (τ : Perm (Fin l)) :
    finBlockOverlap (g * finSumPerm σ τ) = finBlockOverlap g := by
  rw [finBlockOverlap_def, finBlockOverlap_def]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun _ hi ↦ by simpa using (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ⁻¹ j, by simpa using (Finset.mem_filter.mp hj).2, σ.apply_symm_apply j⟩)

/-- Left multiplication by an element of `finBlockSubgroup k l` preserves `finBlockOverlap`. -/
theorem finBlockOverlap_mul_left {k l : ℕ} (u : finBlockSubgroup k l)
    (g : Perm (Fin (k + l))) :
    finBlockOverlap ((u : Perm (Fin (k + l))) * g) = finBlockOverlap g := by
  rw [← coe_finSumPermRangeEquiv_symm_apply k l u, finBlockOverlap_finSumPerm_mul]

/-- Right multiplication by an element of `finBlockSubgroup k l` preserves `finBlockOverlap`. -/
theorem finBlockOverlap_mul_right {k l : ℕ} (g : Perm (Fin (k + l)))
    (u : finBlockSubgroup k l) :
    finBlockOverlap (g * (u : Perm (Fin (k + l)))) = finBlockOverlap g := by
  rw [← coe_finSumPermRangeEquiv_symm_apply k l u, finBlockOverlap_mul_finSumPerm]

/-- Double-coset invariance of `finBlockOverlap` under `finBlockSubgroup k l`. -/
theorem finBlockOverlap_mul_left_right {k l : ℕ} (u₁ : finBlockSubgroup k l)
    (g : Perm (Fin (k + l))) (u₂ : finBlockSubgroup k l) :
    finBlockOverlap ((u₁ : Perm (Fin (k + l))) * g * (u₂ : Perm (Fin (k + l)))) =
      finBlockOverlap g := by
  rw [finBlockOverlap_mul_right, finBlockOverlap_mul_left]

/-! ### 3. Overlap Fiber Cardinality, Gelfand Pair Property, and Character Vanishing -/

private lemma finset_map_perm_one {m : ℕ} (S : Finset (Fin m)) :
    S.map (1 : Equiv.Perm (Fin m)).toEmbedding = S := by
  ext x; rw [Finset.mem_map_equiv]; rfl

private lemma finset_map_perm_eq_iff {m : ℕ} (A B : Finset (Fin m)) (w : Equiv.Perm (Fin m)) :
    A.map w.toEmbedding = B ↔ ∀ x : Fin m, w x ∈ B ↔ x ∈ A := by
  refine ⟨fun h x ↦ by rw [← h, Finset.mem_map_equiv]; simp, fun h ↦ ?_⟩
  ext y; rw [Finset.mem_map_equiv]
  exact ⟨fun hy ↦ by simpa using (h (w.symm y)).mpr hy,
    fun hy ↦ (h (w.symm y)).mp (by simpa using hy)⟩

private lemma finset_map_perm_comp {m : ℕ} (u v : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (S.map v.toEmbedding).map u.toEmbedding = S.map (u * v).toEmbedding := by
  ext y; simp only [Finset.mem_map_equiv]; rfl

private lemma card_inter_compl_add {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) :
    (S ∩ T).card + (S ∩ Tᶜ).card = S.card := by
  rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff]

private lemma card_powerset_union_filter {α : Type*} [DecidableEq α] (U V : Finset α)
    (hUV : _root_.Disjoint U V) (p q : Finset α → Prop) [DecidablePred p] [DecidablePred q] :
    ((U ∪ V).powerset.filter fun A ↦ p (A ∩ U) ∧ q (A ∩ V)).card =
      (U.powerset.filter p).card * (V.powerset.filter q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun A _ ↦ (A ∩ U, A ∩ V)) (fun A hA ↦ ?_)
    (fun A₁ h₁ A₂ h₂ heq ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨_, hpA, hqA⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hpA⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hqA⟩⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj heq
    rw [← Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1),
      Finset.inter_union_distrib_left, e₁, e₂, ← Finset.inter_union_distrib_left,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1)]
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hb
    obtain ⟨hs₁, hB₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hs₂, hB₂⟩ := Finset.mem_filter.mp hp₂
    rw [Finset.mem_powerset] at hs₁ hs₂
    have hiU : (b.1 ∪ b.2) ∩ U = b.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hUV.symm.mono_left hs₂), Finset.union_empty]
    have hiV : (b.1 ∪ b.2) ∩ V = b.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hUV.mono_left hs₁),
        Finset.inter_eq_left.mpr hs₂, Finset.empty_union]
    exact ⟨b.1 ∪ b.2, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hs₁ hs₂),
       hiU.symm ▸ hB₁, hiV.symm ▸ hB₂⟩, Prod.ext hiU hiV⟩

private lemma card_powerset_split {α : Type*} [DecidableEq α] (U V : Finset α)
    (hUV : _root_.Disjoint U V) (c₁ c₂ : ℕ) :
    ((U ∪ V).powerset.filter fun A ↦ (A ∩ U).card = c₁ ∧ (A ∩ V).card = c₂).card =
      U.card.choose c₁ * V.card.choose c₂ := by
  rw [card_powerset_union_filter U V hUV (fun B ↦ B.card = c₁) (fun B ↦ B.card = c₂),
    ← Finset.powersetCard_eq_filter, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_powersetCard]

private def firstBlockFinset (k l : ℕ) : Finset (Fin (k + l)) :=
  Finset.univ.map ⟨Fin.castAdd l, Fin.castAdd_injective k l⟩

private lemma mem_firstBlockFinset_iff {k l : ℕ} {x : Fin (k + l)} :
    x ∈ firstBlockFinset k l ↔ x.1 < k := by
  rw [firstBlockFinset, Finset.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x.1, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩⟩

private lemma card_firstBlockFinset (k l : ℕ) : (firstBlockFinset k l).card = k := by
  simp [firstBlockFinset]

private lemma finBlockOverlap_eq_card_inter {k l : ℕ} (g : Perm (Fin (k + l))) :
    finBlockOverlap g = ((firstBlockFinset k l).map g.toEmbedding ∩ firstBlockFinset k l).card := by
  rw [finBlockOverlap_def]
  refine Finset.card_bij (fun i _ ↦ g (Fin.castAdd l i)) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castAdd_injective k l (g.injective h)) (fun y hy ↦ ?_)
  · rw [Finset.mem_inter, Finset.mem_map_equiv, g.symm_apply_apply]
    exact ⟨mem_firstBlockFinset_iff.mpr i.isLt,
      mem_firstBlockFinset_iff.mpr (Finset.mem_filter.mp hi).2⟩
  · obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy; rw [Finset.mem_map_equiv] at hy1
    have hlt1 : (g⁻¹ y).1 < k := mem_firstBlockFinset_iff.mp hy1
    have hcast : Fin.castAdd l ⟨(g⁻¹ y).1, hlt1⟩ = g⁻¹ y := Fin.ext rfl
    refine ⟨⟨(g⁻¹ y).1, hlt1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
      rw [hcast, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    exact mem_firstBlockFinset_iff.mp hy2

/-- Number of permutations `g : Equiv.Perm (Fin (k + l))` satisfying `k - finBlockOverlap g = x`
whenever `x ≤ min k l`. -/
theorem card_sub_finBlockOverlap_eq {k l x : ℕ} (hx : x ≤ min k l) :
    (Finset.univ.filter fun g : Perm (Fin (k + l)) ↦ k - finBlockOverlap g = x).card =
      k.factorial * l.factorial * k.choose x * l.choose x := by
  classical
  have hxk : x ≤ k := hx.trans (min_le_left k l)
  let I₀ := firstBlockFinset k l
  have hI₀c : I₀.card = k := card_firstBlockFinset k l
  have hJ₀c : (I₀ᶜ : Finset (Fin (k + l))).card = l := by
    rw [Finset.card_compl, Fintype.card_fin, hI₀c, Nat.add_sub_cancel_left]
  let tA := Finset.univ.powerset.filter fun A : Finset (Fin (k + l)) ↦
    (A ∩ I₀).card = k - x ∧ (A ∩ I₀ᶜ).card = x
  have hfilt : (Finset.univ.filter fun g : Perm (Fin (k + l)) ↦ k - finBlockOverlap g = x) =
      Finset.univ.filter fun g : Perm (Fin (k + l)) ↦ I₀.map g.toEmbedding ∈ tA := by
    ext g
    simp only [tA, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ,
      true_and, finBlockOverlap_eq_card_inter g]
    have hpart := card_inter_compl_add (I₀.map g.toEmbedding) I₀
    rw [Finset.card_map, hI₀c] at hpart
    have hle := finBlockOverlap_le_left g
    rw [finBlockOverlap_eq_card_inter g] at hle
    dsimp only [I₀] at hpart hle ⊢
    omega
  rw [hfilt, Finset.card_eq_sum_card_fiberwise
    (f := fun g : Perm (Fin (k + l)) ↦ I₀.map g.toEmbedding) (t := tA)
    fun g hg ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2]
  have hfib : ∀ A ∈ tA,
      ((Finset.univ.filter fun g : Perm (Fin (k + l)) ↦ I₀.map g.toEmbedding ∈ tA).filter
        fun g ↦ I₀.map g.toEmbedding = A).card = k.factorial * l.factorial := fun A hA ↦ by
    obtain ⟨_, hc1, hc2⟩ := Finset.mem_filter.mp hA
    have hAc : A.card = k := by have hp := card_inter_compl_add A I₀; omega
    have hfeq : ((Finset.univ.filter fun g : Perm (Fin (k + l)) ↦ I₀.map g.toEmbedding ∈ tA).filter
        fun g ↦ I₀.map g.toEmbedding = A) =
        Finset.univ.filter fun g : Perm (Fin (k + l)) ↦ I₀.map g.toEmbedding = A := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hg ↦ hg ▸ hA
    rw [hfeq, card_filter_map_eq, hI₀c, hAc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hc := card_powerset_split I₀ I₀ᶜ disjoint_compl_right (k - x) x
  rw [Finset.union_compl, hI₀c, hJ₀c, Nat.choose_symm hxk] at hc
  rw [show tA.card = k.choose x * l.choose x from hc]; ring

private lemma card_fixed_subsets_eq_min {k l : ℕ} (σ : Perm (Fin (k + l))) :
    ((Finset.univ.powersetCard k).filter (fun A ↦ A.map σ.toEmbedding = A)).card =
      ((Finset.univ.powersetCard (min k l)).filter (fun B ↦ B.map σ.toEmbedding = B)).card := by
  by_cases hkl : k ≤ l
  · rw [min_eq_left hkl]
  · rw [min_eq_right (Nat.le_of_not_ge hkl)]
    refine Finset.card_bij (fun A _ ↦ Aᶜ) (fun A hA ↦ ?_)
      (fun _ _ _ _ h ↦ compl_inj_iff.mp h) (fun B hB ↦ ⟨Bᶜ, ?_, compl_compl B⟩)
    · obtain ⟨hAk, hAfix⟩ := Finset.mem_filter.mp hA
      have hAc : (Aᶜ : Finset (Fin (k + l))).card = l := by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hAk).2]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, ?_⟩
      rw [finset_map_perm_eq_iff] at hAfix ⊢; exact fun x ↦ by simp [hAfix x]
    · obtain ⟨hBl, hBfix⟩ := Finset.mem_filter.mp hB
      have hBc : (Bᶜ : Finset (Fin (k + l))).card = k := by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hBl).2]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩, ?_⟩
      rw [finset_map_perm_eq_iff] at hBfix ⊢; exact fun x ↦ by simp [hBfix x]

private lemma mem_finBlockSubgroup_iff_map_firstBlockFinset {k l : ℕ}
    (u : Perm (Fin (k + l))) :
    u ∈ finBlockSubgroup k l ↔ (firstBlockFinset k l).map u.toEmbedding = firstBlockFinset k l := by
  classical
  let S := (Finset.univ : Finset (Perm (Fin (k + l)))).filter
    fun v ↦ (firstBlockFinset k l).map v.toEmbedding = firstBlockFinset k l
  let T := (Finset.univ : Finset (Perm (Fin (k + l)))).filter fun v ↦ v ∈ finBlockSubgroup k l
  have hsub : T ⊆ S := fun v hv ↦ by
    obtain ⟨p, rfl⟩ := mem_finBlockSubgroup_iff.mp (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (finset_map_perm_eq_iff _ _ _).mpr fun x ↦ ?_⟩
    rw [mem_firstBlockFinset_iff, mem_firstBlockFinset_iff, finSumPerm_val_lt_iff]
  have hScard : S.card = k.factorial * l.factorial := by
    have hc := card_filter_map_eq (firstBlockFinset k l) (firstBlockFinset k l)
    rw [card_firstBlockFinset, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.add_sub_cancel_left]
      at hc
    exact hc
  have hTcard : T.card = k.factorial * l.factorial := by
    let : Fintype (finBlockSubgroup k l) := fintypeFinBlockSubgroup k l
    rw [← natCard_finBlockSubgroup k l, Nat.card_eq_fintype_card (α := finBlockSubgroup k l)]
    exact Finset.card_bij
      (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : finBlockSubgroup k l))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
  simpa [T, S] using Finset.ext_iff.mp
    (Finset.eq_of_subset_of_card_le hsub (hScard.trans hTcard.symm).le) u

private lemma avg_finBlockSubgroup_spechtChar_one {k l : ℕ} (lam : (k + l).Partition) :
    (Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ *
      ∑ᶠ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ) =
      if ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega) then 1
      else 0 := by
  classical
  let : Fintype (finBlockSubgroup k l) := fintypeFinBlockSubgroup k l
  have hcard_conj : ∀ σ : Perm (Fin (k + l)),
      (Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
        w⁻¹ * σ * w ∈ finBlockSubgroup k l).card =
      k.factorial * l.factorial *
        ((Finset.univ.powersetCard k).filter fun A ↦ A.map σ.toEmbedding = A).card := fun σ ↦ by
    have hrew : (Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
        w⁻¹ * σ * w ∈ finBlockSubgroup k l) =
        Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
          ((firstBlockFinset k l).map w.toEmbedding).map σ.toEmbedding =
            (firstBlockFinset k l).map w.toEmbedding := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_finBlockSubgroup_iff_map_firstBlockFinset]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' := congrArg (Finset.map w.toEmbedding) h
        have hmul : w * (w⁻¹ * σ * w) = σ * w := by group
        rwa [finset_map_perm_comp, hmul, ← finset_map_perm_comp] at h'
      · have h' := congrArg (Finset.map w⁻¹.toEmbedding) h
        rwa [finset_map_perm_comp, finset_map_perm_comp, finset_map_perm_comp,
          inv_mul_cancel, finset_map_perm_one] at h'
    rw [hrew, Finset.card_eq_sum_card_fiberwise
      (f := fun w : Perm (Fin (k + l)) ↦ (firstBlockFinset k l).map w.toEmbedding)
      (t := (Finset.univ.powersetCard k).filter fun A ↦ A.map σ.toEmbedding = A)
      fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_map _).trans (card_firstBlockFinset k l)⟩,
        (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2⟩)]
    have hfib : ∀ A ∈ (Finset.univ.powersetCard k).filter (fun A ↦ A.map σ.toEmbedding = A),
        ((Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
          ((firstBlockFinset k l).map w.toEmbedding).map σ.toEmbedding =
            (firstBlockFinset k l).map w.toEmbedding).filter
          fun w ↦ (firstBlockFinset k l).map w.toEmbedding = A).card =
        k.factorial * l.factorial := fun A hA ↦ by
      obtain ⟨hAk, hAσ⟩ := Finset.mem_filter.mp hA
      have hfeq : ((Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
          ((firstBlockFinset k l).map w.toEmbedding).map σ.toEmbedding =
            (firstBlockFinset k l).map w.toEmbedding).filter
          fun w ↦ (firstBlockFinset k l).map w.toEmbedding = A) =
          Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
            (firstBlockFinset k l).map w.toEmbedding = A := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hw ↦ by rw [hw, hAσ]
      rw [hfeq, card_filter_map_eq, card_firstBlockFinset, (Finset.mem_powersetCard.mp hAk).2,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdbl1 : ∑ σ : Perm (Fin (k + l)), (TauCeti.spechtChar lam σ : ℚ) *
      ((Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
        w⁻¹ * σ * w ∈ finBlockSubgroup k l).card : ℚ) =
      ((k + l).factorial : ℚ) *
        ∑ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ) := by
    have hswap_lhs :
        ∑ σ : Perm (Fin (k + l)), (TauCeti.spechtChar lam σ : ℚ) *
          ((Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
            w⁻¹ * σ * w ∈ finBlockSubgroup k l).card : ℚ) =
        ∑ w : Perm (Fin (k + l)), ∑ σ : Perm (Fin (k + l)),
          (TauCeti.spechtChar lam σ : ℚ) *
            (if w⁻¹ * σ * w ∈ finBlockSubgroup k l then (1 : ℚ) else 0) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> simp
    rw [hswap_lhs]
    have hconst : ∑ _ : Perm (Fin (k + l)),
        ∑ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ) =
        ((k + l).factorial : ℚ) *
          ∑ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← hconst]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc
      (∑ σ : Perm (Fin (k + l)), (TauCeti.spechtChar lam σ : ℚ) *
          (if w⁻¹ * σ * w ∈ finBlockSubgroup k l then (1 : ℚ) else 0))
        = ∑ τ : Perm (Fin (k + l)),
            if τ ∈ finBlockSubgroup k l then (TauCeti.spechtChar lam τ : ℚ) else 0 := by
          refine Fintype.sum_equiv ((Equiv.mulLeft w⁻¹).trans (Equiv.mulRight w)) _ _
            fun σ ↦ ?_
          have hconj := TauCeti.spechtChar_conj lam σ w⁻¹
          rw [inv_inv] at hconj
          change (TauCeti.spechtChar lam σ : ℚ) *
              (if w⁻¹ * σ * w ∈ finBlockSubgroup k l then (1 : ℚ) else 0) =
            if w⁻¹ * σ * w ∈ finBlockSubgroup k l then
              (TauCeti.spechtChar lam (w⁻¹ * σ * w) : ℚ) else 0
          rw [hconj]; split_ifs <;> simp
      _ = ∑ τ ∈ Finset.univ.filter (· ∈ finBlockSubgroup k l),
            (TauCeti.spechtChar lam τ : ℚ) := by rw [Finset.sum_filter]
      _ = ∑ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ) :=
          Finset.sum_subtype (F := fintypeFinBlockSubgroup k l)
            (Finset.univ.filter (· ∈ finBlockSubgroup k l)) (by simp)
            (fun τ ↦ (TauCeti.spechtChar lam τ : ℚ))
  have hdbl2 : ∑ σ : Perm (Fin (k + l)), (TauCeti.spechtChar lam σ : ℚ) *
      ((Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
        w⁻¹ * σ * w ∈ finBlockSubgroup k l).card : ℚ) =
      ((k + l).factorial : ℚ) * (((k.factorial * l.factorial : ℕ) : ℚ) *
        (TauCeti.kostkaNumber lam (Nat.Partition.twoRow (k + l) (min k l) (by omega)) : ℚ)) := by
    have hstep : ∀ σ : Perm (Fin (k + l)),
        (TauCeti.spechtChar lam σ : ℚ) * ((Finset.univ.filter fun w : Perm (Fin (k + l)) ↦
          w⁻¹ * σ * w ∈ finBlockSubgroup k l).card : ℚ) =
        ((k.factorial * l.factorial : ℕ) : ℚ) * ((TauCeti.spechtChar lam σ : ℚ) *
          (TauCeti.permutationModule (R := ℚ)
            (Nat.Partition.twoRow (k + l) (min k l) (by omega))).ρ.character σ) := fun σ ↦ by
      rw [hcard_conj σ, card_fixed_subsets_eq_min σ]; push_cast
      rw [← Nat.Partition.char_permutationModule_twoRow (r := min k l) (by omega) σ]; ring
    simp_rw [hstep, ← Finset.mul_sum, TauCeti.sum_spechtChar_mul_char_permutationModule]; ring
  have hfac_ne : ((k + l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hH_ne : ((k.factorial * l.factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  have heq' := mul_left_cancel₀ hfac_ne (hdbl1.symm.trans hdbl2)
  rw [natCard_finBlockSubgroup, finsum_eq_sum_of_fintype, heq', inv_mul_cancel_left₀ hH_ne,
    TauCeti.kostkaNumber_twoRow (by omega) lam]
  split_ifs <;> simp

/-- Identity-element value of the `finBlockSubgroup k l`-spherical function attached to
`TauCeti.spechtChar lam` over any characteristic-zero field `K`: equals `1` if `lam` is a two-row
partition `(k + l - h, h)` with `h ≤ min k l`, and `0` otherwise. -/
theorem sphericalFunction_finBlockSubgroup_one (K : Type*) [Field K] [CharZero K]
    {k l : ℕ} (lam : (k + l).Partition) :
    (finBlockSubgroup k l).sphericalFunction (fun σ ↦ (TauCeti.spechtChar lam σ : K)) 1 =
      if ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega) then 1
      else 0 := by
  let : Fintype (finBlockSubgroup k l) := fintypeFinBlockSubgroup k l
  have hrat := congrArg (algebraMap ℚ K) (avg_finBlockSubgroup_spechtChar_one lam)
  rw [← (finBlockSubgroup k l).sphericalFunction_one
    (fun σ ↦ (TauCeti.spechtChar lam σ : ℚ))] at hrat
  have hL : (algebraMap ℚ K)
      ((finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar lam σ : ℚ)) 1) =
      (finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar lam σ : K)) 1 := by
    simp only [Subgroup.sphericalFunction_apply, finsum_eq_sum_of_fintype, map_mul, map_inv₀,
      map_natCast, map_sum, map_intCast]
  rw [hL] at hrat
  rw [hrat]; split_ifs <;> simp

private lemma inv_card_subgroup_mul_trace_averageMap {G K W : Type*} [Group G] [Field K]
    [AddCommGroup W] [Module K W]
    (H : Subgroup G) [Fintype H] (ρ : Representation K G W) (A : W →ₗ[K] W)
    [Invertible (Fintype.card H : K)] :
    LinearMap.trace K W (A ∘ₗ Representation.averageMap (ρ.comp H.subtype)) =
      (Nat.card H : K)⁻¹ * ∑ u : H, LinearMap.trace K W (A ∘ₗ ρ (u : G)) := by
  have havg : Representation.averageMap (ρ.comp H.subtype) =
      (Nat.card H : K)⁻¹ • ∑ u : H, ρ (u : G) := by
    ext v
    rw [Representation.averageMap_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      invOf_eq_inv, Nat.card_eq_fintype_card]; rfl
  have hcomp : A ∘ₗ Representation.averageMap (ρ.comp H.subtype) =
      (Nat.card H : K)⁻¹ • ∑ u : H, A ∘ₗ ρ (u : G) := by
    rw [havg, LinearMap.comp_smul, ← Module.End.mul_eq_comp, Finset.mul_sum]; rfl
  rw [hcomp, map_smul, smul_eq_mul, map_sum]

/-- $(S_{k+l}, S_k \times S_l)$ is a finite Gelfand pair. -/
theorem isGelfandPair_finBlockSubgroup (k l : ℕ) :
    Subgroup.IsGelfandPair (Equiv.Perm (Fin (k + l))) (Equiv.Perm.finBlockSubgroup k l) := by
  let : Fintype (finBlockSubgroup k l) := fintypeFinBlockSubgroup k l
  rw [Subgroup.isGelfandPair_iff_finrank_invariants]; intro V _
  obtain ⟨lam, hchar, -⟩ := TauCeti.existsUnique_character_eq_spechtChar V
  let : Invertible (Nat.card (finBlockSubgroup k l) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let VH := FDRep.of (V.ρ.comp (finBlockSubgroup k l).subtype)
  have havg := FDRep.average_char_eq_finrank_invariants VH
  have hrat := congrArg (algebraMap ℚ ℂ) (avg_finBlockSubgroup_spechtChar_one lam)
  rw [finsum_eq_sum_of_fintype] at hrat
  have hL : (algebraMap ℚ ℂ) ((Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ *
      ∑ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ)) =
      (Nat.card (finBlockSubgroup k l) : ℂ)⁻¹ * ∑ u : finBlockSubgroup k l, VH.character u := by
    simp only [map_mul, map_inv₀, map_natCast, map_sum, map_intCast]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (congrFun hchar (u : Perm (Fin (k + l)))).symm
  have hfin : (Module.finrank ℂ
      (Representation.invariants (V.ρ.comp (finBlockSubgroup k l).subtype)) : ℂ) =
      (if ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega)
        then 1 else 0 : ℂ) := by
    change (Module.finrank ℂ (Representation.invariants VH.ρ) : ℂ) = _
    rw [← havg, ← hL, hrat]; split_ifs <;> simp
  split_ifs at hfin
  · have : Module.finrank ℂ
        (Representation.invariants (V.ρ.comp (finBlockSubgroup k l).subtype)) = 1 := by
      exact_mod_cast hfin
    omega
  · have : Module.finrank ℂ
        (Representation.invariants (V.ρ.comp (finBlockSubgroup k l).subtype)) = 0 := by
      exact_mod_cast hfin
    omega

/-- The `finBlockSubgroup k l`-summed Specht character $\sum_{u \in H} \chi^\lambda(g^{-1} u)$
vanishes whenever $\lambda$ is not of the form `Nat.Partition.twoRow (k + l) h` with
`h ≤ min k l`. -/
theorem sum_finBlockSubgroup_spechtChar_eq_zero_of_not_twoRow {k l : ℕ}
    {lam : (k + l).Partition}
    (hlam : ¬ ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega))
    (g : Equiv.Perm (Fin (k + l))) :
    ∑ᶠ u : Equiv.Perm.finBlockSubgroup k l,
      TauCeti.spechtChar lam (g⁻¹ * (u : Equiv.Perm (Fin (k + l)))) = 0 := by
  let : Fintype (finBlockSubgroup k l) := fintypeFinBlockSubgroup k l
  let V := TauCeti.spechtModule (R := ℚ) lam
  let : Invertible (Fintype.card (finBlockSubgroup k l) : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let : Invertible (Nat.card (finBlockSubgroup k l) : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let P := Representation.averageMap (V.ρ.comp (finBlockSubgroup k l).subtype)
  have htr_eq : LinearMap.trace ℚ V P = (Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ *
      ∑ u : finBlockSubgroup k l, (TauCeti.spechtChar lam (u : Perm (Fin (k + l))) : ℚ) := by
    have h1 := inv_card_subgroup_mul_trace_averageMap (finBlockSubgroup k l) V.ρ LinearMap.id
    simp only [LinearMap.id_comp] at h1
    rw [h1]; congr 1; exact Finset.sum_congr rfl fun u _ ↦ (TauCeti.spechtChar_cast lam _).symm
  have havg_one := avg_finBlockSubgroup_spechtChar_one lam
  rw [finsum_eq_sum_of_fintype] at havg_one
  rw [havg_one, ite_eq_right_iff.mpr fun h ↦ absurd h hlam,
    (Representation.isProj_averageMap _).trace] at htr_eq
  have hinv0 : Representation.invariants (V.ρ.comp (finBlockSubgroup k l).subtype) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by exact_mod_cast htr_eq)
  have hP0 : P = 0 := LinearMap.ext fun v ↦ by
    have hv := Representation.averageMap_invariant (V.ρ.comp (finBlockSubgroup k l).subtype) v
    rw [hinv0, Submodule.mem_bot] at hv; exact hv
  have htr_g := inv_card_subgroup_mul_trace_averageMap (finBlockSubgroup k l) V.ρ (V.ρ g⁻¹)
  change LinearMap.trace ℚ V (V.ρ g⁻¹ ∘ₗ P) = _ at htr_g
  rw [hP0, LinearMap.comp_zero, map_zero] at htr_g
  have hsum_q := (mul_eq_zero.mp htr_g.symm).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hsum_z : ∑ u : finBlockSubgroup k l,
      (TauCeti.spechtChar lam (g⁻¹ * (u : Perm (Fin (k + l)))) : ℚ) = 0 := by
    rw [← hsum_q]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    change _ = LinearMap.trace ℚ V (V.ρ g⁻¹ * V.ρ (u : Perm (Fin (k + l))))
    dsimp only [V]
    rw [← map_mul]
    exact TauCeti.spechtChar_cast lam _
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast hsum_z

/-- Right-multiplication variant of `sum_finBlockSubgroup_spechtChar_eq_zero_of_not_twoRow` for
`g * u`. -/
theorem sum_finBlockSubgroup_mul_spechtChar_eq_zero_of_not_twoRow {k l : ℕ}
    {lam : (k + l).Partition}
    (hlam : ¬ ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega))
    (g : Equiv.Perm (Fin (k + l))) :
    ∑ᶠ u : Equiv.Perm.finBlockSubgroup k l,
      TauCeti.spechtChar lam (g * (u : Equiv.Perm (Fin (k + l)))) = 0 := by
  simpa using sum_finBlockSubgroup_spechtChar_eq_zero_of_not_twoRow hlam g⁻¹

/-- Product-indexed `g⁻¹ * finSumPerm p.1 p.2` vanishing outside two-row shapes. -/
theorem sum_finSumPerm_inv_mul_spechtChar_eq_zero_of_not_twoRow {k l : ℕ}
    {lam : (k + l).Partition}
    (hlam : ¬ ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega))
    (g : Equiv.Perm (Fin (k + l))) :
    ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
      TauCeti.spechtChar lam (g⁻¹ * Equiv.Perm.finSumPerm p.1 p.2) = 0 := by
  let : Fintype (finBlockSubgroup k l) := fintypeFinBlockSubgroup k l
  have hz := sum_finBlockSubgroup_spechtChar_eq_zero_of_not_twoRow hlam g
  rw [finsum_eq_sum_of_fintype] at hz
  rw [← hz]
  refine Fintype.sum_equiv (finSumPermRangeEquiv k l).toEquiv _ _ fun p ↦ ?_
  change TauCeti.spechtChar lam (g⁻¹ * finSumPerm p.1 p.2) =
    TauCeti.spechtChar lam (g⁻¹ * (finSumPermRangeEquiv k l p : Perm (Fin (k + l))))
  rw [coe_finSumPermRangeEquiv_apply]

/-- Product-indexed `g * finSumPerm p.1 p.2` vanishing outside two-row shapes. -/
theorem sum_finSumPerm_spechtChar_eq_zero_of_not_twoRow {k l : ℕ}
    {lam : (k + l).Partition}
    (hlam : ¬ ∃ (h : ℕ) (_ : h ≤ min k l), lam = Nat.Partition.twoRow (k + l) h (by omega))
    (g : Equiv.Perm (Fin (k + l))) :
    ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
      TauCeti.spechtChar lam (g * Equiv.Perm.finSumPerm p.1 p.2) = 0 := by
  simpa using sum_finSumPerm_inv_mul_spechtChar_eq_zero_of_not_twoRow hlam g⁻¹

end Equiv.Perm
