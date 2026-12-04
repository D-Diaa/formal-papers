module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.PermutationReconstruction.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Hamming Permutation Codes, Isometries, Singleton Bound, and Deza–Frankl Optimality

This module develops the foundational theory of Hamming permutation codes on finite symmetric
groups: pairwise Hamming distance formulas in terms of permutation support and fixed points,
bi-invariance and relabeling isometries, the `PaperLib.Equiv.Perm.IsHammingCode` predicate and its
subgroup criterion, the minimum Hamming distance `PaperLib.Equiv.Perm.hammingCodeMinDist`, the
extremal code size `PaperLib.Equiv.Perm.maxHammingCodeSize` with its boundary values, the
coordinate-stabilizer recurrence and factorial Singleton bound, bounded fixed-point group codes,
and Deza–Frankl optimality for sharply $k$-transitive group actions
(`PaperLib.MulAction.IsSharplyMultiplyTransitive`).

## Main declarations

* `PaperLib.Equiv.Perm.hammingDist_perm_eq_card_support_inv_mul`,
  `PaperLib.Equiv.Perm.hammingDist_perm_add_card_fixedPoints`,
  `PaperLib.Equiv.Perm.hammingDist_mul_left`, `PaperLib.Equiv.Perm.hammingDist_mul_right`,
  `PaperLib.Equiv.Perm.hammingDist_inv`, `PaperLib.Equiv.Perm.hammingDist_permCongr`.
* `PaperLib.Equiv.Perm.IsHammingCode`, `PaperLib.Equiv.Perm.isHammingCode_def`,
  `PaperLib.Equiv.Perm.isHammingCode_iff`, `PaperLib.Equiv.Perm.isHammingCode_empty`,
  `PaperLib.Equiv.Perm.isHammingCode_singleton`, `PaperLib.Equiv.Perm.isHammingCode_zero`,
  `PaperLib.Equiv.Perm.IsHammingCode.subset`, `PaperLib.Equiv.Perm.IsHammingCode.mono_dist`,
  `PaperLib.Equiv.Perm.IsHammingCode.map_mulLeft`,
  `PaperLib.Equiv.Perm.IsHammingCode.map_mulRight`,
  `PaperLib.Equiv.Perm.IsHammingCode.map_inv`,
  `PaperLib.Equiv.Perm.IsHammingCode.map_permCongr`,
  `PaperLib.Equiv.Perm.isHammingCode_subgroup_iff`,
  `PaperLib.Equiv.Perm.isHammingCode_subgroup_iff_fixedPoints`.
* `PaperLib.Equiv.Perm.hammingCodeMinDist`, `PaperLib.Equiv.Perm.hammingCodeMinDist_def`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_empty`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_singleton`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_pair`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_eq_zero_iff`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_pos_iff`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_le`,
  `PaperLib.Equiv.Perm.exists_hammingDist_eq_hammingCodeMinDist`,
  `PaperLib.Equiv.Perm.le_hammingCodeMinDist_iff`,
  `PaperLib.Equiv.Perm.isHammingCode_hammingCodeMinDist`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_le_card`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_map_mulLeft`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_map_mulRight`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_map_inv`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_map_permCongr`,
  `PaperLib.Equiv.Perm.hammingCodeMinDist_subgroup_eq`.
* `PaperLib.Equiv.Perm.maxHammingCodeSize`, `PaperLib.Equiv.Perm.maxHammingCodeSize_def`,
  `PaperLib.Equiv.Perm.IsHammingCode.card_le_maxHammingCodeSize`,
  `PaperLib.Equiv.Perm.exists_isHammingCode_card_eq_maxHammingCodeSize`,
  `PaperLib.Equiv.Perm.one_le_maxHammingCodeSize`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_le_factorial`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_anti_dist`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_eq_factorial_of_le_two`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_eq_one_of_gt`.
* `PaperLib.Equiv.Perm.maxHammingCodeSize_succ_le`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_le_mul_pred`,
  `PaperLib.Equiv.Perm.factorial_mul_maxHammingCodeSize_le`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_le_div_factorial`,
  `PaperLib.Equiv.Perm.exists_isHammingCode_of_fixedPoints_le`,
  `PaperLib.Equiv.Perm.card_le_maxHammingCodeSize_of_fixedPoints_le`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_eq_of_fixedPoints_le`.
* `PaperLib.MulAction.IsSharplyMultiplyTransitive`,
  `PaperLib.MulAction.isSharplyMultiplyTransitive_def`,
  `PaperLib.MulAction.isSharplyMultiplyTransitive_iff`,
  `PaperLib.MulAction.IsSharplyMultiplyTransitive.faithfulSMul`,
  `PaperLib.MulAction.IsSharplyMultiplyTransitive.natCard_mul_factorial`,
  `PaperLib.MulAction.IsSharplyMultiplyTransitive.natCard_fixedPoints_le`,
  `PaperLib.Equiv.Perm.maxHammingCodeSize_eq_of_isSharplyMultiplyTransitive`.
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

/-! ### Pairwise Hamming distance and isometries on permutations -/

section DistanceAndIsometries

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Hamming distance between two permutations $\sigma, \tau \in \mathfrak{S}(X)$ equals the
cardinality of the support of $\sigma^{-1}\tau$. -/
theorem hammingDist_perm_eq_card_support_inv_mul (σ τ : Perm α) :
    hammingDist ⇑σ ⇑τ = (σ⁻¹ * τ).support.card := by
  simp only [hammingDist, Perm.support, mul_apply, ne_eq, inv_eq_iff_eq]
  simp only [ne_comm]

/-- The Hamming distance between $\sigma$ and $\tau$ plus the number of fixed points of
$\sigma^{-1}\tau$ equals $|X|$. -/
theorem hammingDist_perm_add_card_fixedPoints (σ τ : Perm α) :
    hammingDist ⇑σ ⇑τ + Fintype.card (Function.fixedPoints (σ⁻¹ * τ)) = Fintype.card α := by
  rw [hammingDist_perm_eq_card_support_inv_mul]
  have hcard : Fintype.card (Function.fixedPoints (σ⁻¹ * τ)) = (σ⁻¹ * τ).supportᶜ.card := by
    rw [Fintype.card_of_subtype (σ⁻¹ * τ).supportᶜ]
    intro x
    rw [Finset.mem_compl, Perm.mem_support, not_not, Function.mem_fixedPoints_iff]
  rw [hcard, Finset.card_add_card_compl]

/-- Left multiplication on `Perm α` preserves Hamming distance. -/
theorem hammingDist_mul_left (π σ τ : Perm α) :
    hammingDist ⇑(π * σ) ⇑(π * τ) = hammingDist ⇑σ ⇑τ := by
  rw [hammingDist_perm_eq_card_support_inv_mul, hammingDist_perm_eq_card_support_inv_mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Right multiplication on `Perm α` preserves Hamming distance. -/
theorem hammingDist_mul_right (σ τ π : Perm α) :
    hammingDist ⇑(σ * π) ⇑(τ * π) = hammingDist ⇑σ ⇑τ :=
  PaperLib.InformationTheory.Coding.hammingDist_perm_mul_right σ τ π

/-- Inversion on `Perm α` preserves Hamming distance. -/
theorem hammingDist_inv (σ τ : Perm α) :
    hammingDist ⇑σ⁻¹ ⇑τ⁻¹ = hammingDist ⇑σ ⇑τ := by
  rw [hammingDist_perm_eq_card_support_inv_mul, inv_inv,
    ← PaperLib.InformationTheory.Coding.hammingDist_perm_eq_card_support_mul_inv]

/-- Conjugating permutations by an equivalence $e : X \xrightarrow{\sim} Y$ preserves Hamming
distance. -/
theorem hammingDist_permCongr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (σ τ : Perm α) :
    hammingDist ⇑(e.permCongr σ) ⇑(e.permCongr τ) = hammingDist ⇑σ ⇑τ := by
  simp only [hammingDist]
  exact (Finset.card_equiv e (fun x ↦ by simp [Equiv.permCongr_apply])).symm

end DistanceAndIsometries

/-! ### Hamming permutation codes and isometry invariance -/

section IsHammingCode

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite subset $C \subseteq \mathfrak{S}(X)$ is a Hamming permutation code of distance
threshold $d$ if every pair of distinct permutations in $C$ has Hamming distance at least $d$. -/
@[expose]
def IsHammingCode (d : ℕ) (C : Finset (Perm α)) : Prop :=
  (C : Set (Perm α)).Pairwise fun σ τ ↦ d ≤ hammingDist ⇑σ ⇑τ

/-- Unfolding equation for `IsHammingCode`. -/
theorem isHammingCode_def (d : ℕ) (C : Finset (Perm α)) :
    IsHammingCode d C = (C : Set (Perm α)).Pairwise fun σ τ ↦ d ≤ hammingDist ⇑σ ⇑τ := rfl

@[grind =]
theorem isHammingCode_iff {d : ℕ} {C : Finset (Perm α)} :
    IsHammingCode d C ↔ ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → d ≤ hammingDist ⇑σ ⇑τ := Iff.rfl

/-- The empty code is vacuously a Hamming permutation code for every distance threshold $d$. -/
theorem isHammingCode_empty (d : ℕ) : IsHammingCode d (∅ : Finset (Perm α)) := by
  simp [isHammingCode_iff]

/-- Every singleton set of permutations is vacuously a Hamming permutation code for every $d$. -/
theorem isHammingCode_singleton (d : ℕ) (σ : Perm α) :
    IsHammingCode d ({σ} : Finset (Perm α)) := by
  simp [isHammingCode_iff]

/-- Every finite set of permutations is a Hamming permutation code of distance threshold $0$. -/
theorem isHammingCode_zero (C : Finset (Perm α)) : IsHammingCode 0 C := by
  simp [isHammingCode_iff]

/-- Any subset of a Hamming permutation code of distance threshold $d$ also has threshold $d$. -/
theorem IsHammingCode.subset {d : ℕ} {C D : Finset (Perm α)}
    (hD : IsHammingCode d D) (hCD : C ⊆ D) : IsHammingCode d C :=
  fun _ hσ _ hπ hne ↦ hD (hCD hσ) (hCD hπ) hne

/-- Decreasing the distance threshold preserves `IsHammingCode`. -/
theorem IsHammingCode.mono_dist {d₁ d₂ : ℕ} {C : Finset (Perm α)}
    (hC : IsHammingCode d₂ C) (hd : d₁ ≤ d₂) : IsHammingCode d₁ C :=
  fun _ hσ _ hπ hne ↦ le_trans hd (hC hσ hπ hne)

private lemma isHammingCode_map_of_isometry {β : Type*} [Fintype β] [DecidableEq β]
    {d : ℕ} {C : Finset (Perm α)} (f : Perm α ↪ Perm β)
    (hf : ∀ σ τ : Perm α, hammingDist ⇑(f σ) ⇑(f τ) = hammingDist ⇑σ ⇑τ) :
    IsHammingCode d (C.map f) ↔ IsHammingCode d C := by
  constructor
  · intro hMap σ hσ τ hτ hne
    rw [← hf σ τ]
    exact hMap (Finset.mem_map_of_mem f hσ) (Finset.mem_map_of_mem f hτ) (f.injective.ne hne)
  · intro hC σ₁ hσ₁ σ₂ hσ₂ hne
    rcases Finset.mem_map.mp hσ₁ with ⟨π₁, hπ₁, rfl⟩
    rcases Finset.mem_map.mp hσ₂ with ⟨π₂, hπ₂, rfl⟩
    rw [hf]
    exact hC hπ₁ hπ₂ (fun h ↦ hne (congrArg f h))

/-- Left translation preserves the Hamming permutation code property. -/
theorem IsHammingCode.map_mulLeft {d : ℕ} {C : Finset (Perm α)}
    (hC : IsHammingCode d C) (π : Perm α) :
    IsHammingCode d (C.map (Equiv.mulLeft π).toEmbedding) :=
  (isHammingCode_map_of_isometry (Equiv.mulLeft π).toEmbedding
    (fun σ τ ↦ hammingDist_mul_left π σ τ)).mpr hC

/-- Right translation preserves the Hamming permutation code property. -/
theorem IsHammingCode.map_mulRight {d : ℕ} {C : Finset (Perm α)}
    (hC : IsHammingCode d C) (π : Perm α) :
    IsHammingCode d (C.map (Equiv.mulRight π).toEmbedding) :=
  (isHammingCode_map_of_isometry (Equiv.mulRight π).toEmbedding
    (fun σ τ ↦ hammingDist_mul_right σ τ π)).mpr hC

/-- Group inversion preserves the Hamming permutation code property. -/
theorem IsHammingCode.map_inv {d : ℕ} {C : Finset (Perm α)}
    (hC : IsHammingCode d C) :
    IsHammingCode d (C.map (Equiv.inv (Perm α)).toEmbedding) :=
  (isHammingCode_map_of_isometry (Equiv.inv (Perm α)).toEmbedding hammingDist_inv).mpr hC

/-- Transport along a bijection $e : X \xrightarrow{\sim} Y$ preserves the Hamming permutation code
property. -/
theorem IsHammingCode.map_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    {d : ℕ} {C : Finset (Perm α)} (hC : IsHammingCode d C) (e : α ≃ β) :
    IsHammingCode d (C.map e.permCongr.toEmbedding) :=
  (isHammingCode_map_of_isometry e.permCongr.toEmbedding (hammingDist_permCongr e)).mpr hC

/-- A permutation subgroup $H \le \mathfrak{S}(X)$ is a Hamming permutation code of distance
threshold $d$ if and only if every non-identity element of $H$ has support cardinality at least
$d$. -/
theorem isHammingCode_subgroup_iff {d : ℕ} (H : Subgroup (Perm α)) [Fintype H] :
    IsHammingCode d ((Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩) ↔
      ∀ π ∈ H, π ≠ 1 → d ≤ π.support.card := by
  constructor
  · intro hH π hπ hne
    have h1 : (1 : Perm α) ∈ (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨⟨1, H.one_mem⟩, Finset.mem_univ _, rfl⟩
    have hm : π ∈ (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨⟨π, hπ⟩, Finset.mem_univ _, rfl⟩
    have hd : d ≤ hammingDist ⇑(1 : Perm α) ⇑π := hH h1 hm hne.symm
    rwa [hammingDist_perm_eq_card_support_inv_mul, inv_one, one_mul] at hd
  · intro hsupp σ hσ τ hτ hne
    rcases Finset.mem_map.mp hσ with ⟨⟨σ, hσH⟩, -, rfl⟩
    rcases Finset.mem_map.mp hτ with ⟨⟨τ, hτH⟩, -, rfl⟩
    rw [hammingDist_perm_eq_card_support_inv_mul]
    exact hsupp (σ⁻¹ * τ) (H.mul_mem (H.inv_mem hσH) hτH) (fun h ↦ hne (eq_of_inv_mul_eq_one h))

/-- For a subgroup $H \le \mathfrak{S}(X)$ and $d \le |X|$, $H$ is a Hamming permutation code of
distance threshold $d$ if and only if every non-identity element of $H$ fixes at most $|X| - d$
points. -/
theorem isHammingCode_subgroup_iff_fixedPoints {d : ℕ} (hd : d ≤ Fintype.card α)
    (H : Subgroup (Perm α)) [Fintype H] :
    IsHammingCode d ((Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩) ↔
      ∀ π ∈ H, π ≠ 1 → Fintype.card (Function.fixedPoints π) ≤ Fintype.card α - d := by
  rw [isHammingCode_subgroup_iff]
  refine forall₂_congr fun π _ ↦ imp_congr_right fun _ ↦ ?_
  have hsum := hammingDist_perm_add_card_fixedPoints (1 : Perm α) π
  rw [hammingDist_perm_eq_card_support_inv_mul, inv_one, one_mul] at hsum
  omega

end IsHammingCode

/-! ### Minimum Hamming distance of a permutation code -/

section MinDist

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The minimum Hamming distance of a finite permutation code $C \subseteq \mathfrak{S}(X)$,
returning $0$ when $|C| \le 1$. -/
noncomputable def hammingCodeMinDist (C : Finset (Perm α)) : ℕ :=
  Set.hammingMinDist ((fun σ : Perm α ↦ (⇑σ : α → α)) '' (C : Set (Perm α)))

/-- Unfolding equation for `hammingCodeMinDist`. -/
theorem hammingCodeMinDist_def (C : Finset (Perm α)) :
    hammingCodeMinDist C =
      Set.hammingMinDist ((fun σ : Perm α ↦ (⇑σ : α → α)) '' (C : Set (Perm α))) := by rfl

/-- The empty permutation code has minimum Hamming distance $0$. -/
@[simp]
theorem hammingCodeMinDist_empty : hammingCodeMinDist (∅ : Finset (Perm α)) = 0 := by
  simp [hammingCodeMinDist_def]

/-- Any singleton permutation code has minimum Hamming distance $0$. -/
@[simp]
theorem hammingCodeMinDist_singleton (σ : Perm α) :
    hammingCodeMinDist ({σ} : Finset (Perm α)) = 0 := by
  simp [hammingCodeMinDist_def]

/-- The minimum Hamming distance of a two-element permutation code equals the Hamming distance
between its two permutations. -/
@[simp]
theorem hammingCodeMinDist_pair (σ τ : Perm α) :
    hammingCodeMinDist ({σ, τ} : Finset (Perm α)) = hammingDist ⇑σ ⇑τ := by
  simp [hammingCodeMinDist_def]

/-- The minimum Hamming distance of $C$ vanishes if and only if $|C| \le 1$. -/
theorem hammingCodeMinDist_eq_zero_iff {C : Finset (Perm α)} :
    hammingCodeMinDist C = 0 ↔ C.card ≤ 1 := by
  rw [hammingCodeMinDist_def, Set.hammingMinDist_eq_zero_iff]
  refine ⟨fun h ↦ Finset.card_le_one.mpr fun σ hσ τ hτ ↦
      DFunLike.coe_injective (h ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩), fun h ↦ ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  exact congrArg _ (Finset.card_le_one.mp h σ hσ τ hτ)

/-- The minimum Hamming distance of $C$ is positive if and only if $|C| \ge 2$. -/
theorem hammingCodeMinDist_pos_iff {C : Finset (Perm α)} :
    0 < hammingCodeMinDist C ↔ 2 ≤ C.card := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hammingCodeMinDist_eq_zero_iff, not_le]
  omega

/-- The minimum Hamming distance bounds the distance between any two distinct codewords. -/
theorem hammingCodeMinDist_le {C : Finset (Perm α)} {σ τ : Perm α}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (hne : σ ≠ τ) :
    hammingCodeMinDist C ≤ hammingDist ⇑σ ⇑τ :=
  Set.hammingMinDist_le (Set.mem_image_of_mem _ hσ) (Set.mem_image_of_mem _ hτ)
    (DFunLike.coe_injective.ne hne)

/-- Every permutation code of cardinality at least $2$ attains its minimum Hamming distance at a
pair of distinct codewords. -/
theorem exists_hammingDist_eq_hammingCodeMinDist {C : Finset (Perm α)} (hC : 2 ≤ C.card) :
    ∃ σ ∈ C, ∃ τ ∈ C, σ ≠ τ ∧ hammingDist ⇑σ ⇑τ = hammingCodeMinDist C := by
  have hnt : ((fun σ : Perm α ↦ (⇑σ : α → α)) '' (C : Set (Perm α))).Nontrivial :=
    (Finset.one_lt_card_iff_nontrivial.mp (by omega)).image DFunLike.coe_injective
  obtain ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hne, hdist⟩ :=
    Set.exists_hammingDist_eq_hammingMinDist hnt
  exact ⟨σ, hσ, τ, hτ, fun h ↦ hne (congrArg _ h), hdist⟩

/-- For a permutation code of cardinality at least $2$, `IsHammingCode d C` is equivalent to
$d \le d_{\mathrm{H}}(C)$. -/
theorem le_hammingCodeMinDist_iff {C : Finset (Perm α)} (hC : 2 ≤ C.card) {d : ℕ} :
    d ≤ hammingCodeMinDist C ↔ IsHammingCode d C := by
  refine ⟨fun hd σ hσ τ hτ hne ↦ hd.trans (hammingCodeMinDist_le hσ hτ hne), fun hcode ↦ ?_⟩
  obtain ⟨σ, hσ, τ, hτ, hne, hdist⟩ := exists_hammingDist_eq_hammingCodeMinDist hC
  exact hdist ▸ hcode hσ hτ hne

/-- Every permutation code $C$ is a Hamming permutation code of distance threshold
`hammingCodeMinDist C`. -/
theorem isHammingCode_hammingCodeMinDist (C : Finset (Perm α)) :
    IsHammingCode (hammingCodeMinDist C) C :=
  fun _ hσ _ hτ hne ↦ hammingCodeMinDist_le hσ hτ hne

/-- The minimum Hamming distance of a permutation code never exceeds $|X|$. -/
theorem hammingCodeMinDist_le_card (C : Finset (Perm α)) :
    hammingCodeMinDist C ≤ Fintype.card α :=
  Set.hammingMinDist_le_card

private lemma hammingCodeMinDist_map_of_isometry {β : Type*} [Fintype β] [DecidableEq β]
    (f : Perm α ↪ Perm β) (hf : ∀ σ τ : Perm α, hammingDist ⇑(f σ) ⇑(f τ) = hammingDist ⇑σ ⇑τ)
    (C : Finset (Perm α)) :
    hammingCodeMinDist (C.map f) = hammingCodeMinDist C := by
  by_cases hC : 2 ≤ C.card
  · have hMap : 2 ≤ (C.map f).card := by rwa [Finset.card_map]
    apply le_antisymm
    · rw [le_hammingCodeMinDist_iff hC, ← isHammingCode_map_of_isometry f hf]
      exact isHammingCode_hammingCodeMinDist (C.map f)
    · rw [le_hammingCodeMinDist_iff hMap, isHammingCode_map_of_isometry f hf]
      exact isHammingCode_hammingCodeMinDist C
  · have hle : C.card ≤ 1 := by omega
    have hMap : (C.map f).card ≤ 1 := by rwa [Finset.card_map]
    rw [hammingCodeMinDist_eq_zero_iff.mpr hMap, hammingCodeMinDist_eq_zero_iff.mpr hle]

/-- Left translation preserves the minimum Hamming distance of a permutation code. -/
theorem hammingCodeMinDist_map_mulLeft (π : Perm α) (C : Finset (Perm α)) :
    hammingCodeMinDist (C.map (Equiv.mulLeft π).toEmbedding) = hammingCodeMinDist C :=
  hammingCodeMinDist_map_of_isometry (Equiv.mulLeft π).toEmbedding
    (fun σ τ ↦ hammingDist_mul_left π σ τ) C

/-- Right translation preserves the minimum Hamming distance of a permutation code. -/
theorem hammingCodeMinDist_map_mulRight (π : Perm α) (C : Finset (Perm α)) :
    hammingCodeMinDist (C.map (Equiv.mulRight π).toEmbedding) = hammingCodeMinDist C :=
  hammingCodeMinDist_map_of_isometry (Equiv.mulRight π).toEmbedding
    (fun σ τ ↦ hammingDist_mul_right σ τ π) C

/-- Group inversion preserves the minimum Hamming distance of a permutation code. -/
theorem hammingCodeMinDist_map_inv (C : Finset (Perm α)) :
    hammingCodeMinDist (C.map (Equiv.inv (Perm α)).toEmbedding) = hammingCodeMinDist C :=
  hammingCodeMinDist_map_of_isometry (Equiv.inv (Perm α)).toEmbedding hammingDist_inv C

/-- Transport along a bijection $e : X \xrightarrow{\sim} Y$ preserves the minimum Hamming
distance of a permutation code. -/
theorem hammingCodeMinDist_map_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (C : Finset (Perm α)) :
    hammingCodeMinDist (C.map e.permCongr.toEmbedding) = hammingCodeMinDist C :=
  hammingCodeMinDist_map_of_isometry e.permCongr.toEmbedding (hammingDist_permCongr e) C

/-- For a subgroup $H \le \mathfrak{S}(X)$ with $|H| \ge 2$, the minimum Hamming distance of $H$
equals the minimum support cardinality among non-identity elements of $H$. -/
theorem hammingCodeMinDist_subgroup_eq (H : Subgroup (Perm α)) [Fintype H]
    (hH : 2 ≤ Fintype.card H) :
    hammingCodeMinDist ((Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩) =
      sInf {d : ℕ | ∃ π ∈ H, π ≠ 1 ∧ π.support.card = d} := by
  let S : Finset (Perm α) := (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : 2 ≤ S.card := by simpa [S, Finset.card_map, Finset.card_univ] using hH
  have hne : {d : ℕ | ∃ π ∈ H, π ≠ 1 ∧ π.support.card = d}.Nonempty := by
    obtain ⟨σ, hσ, τ, hτ, hne', -⟩ := exists_hammingDist_eq_hammingCodeMinDist hS
    rcases Finset.mem_map.mp hσ with ⟨⟨σ, hσH⟩, -, rfl⟩
    rcases Finset.mem_map.mp hτ with ⟨⟨τ, hτH⟩, -, rfl⟩
    exact ⟨(σ⁻¹ * τ).support.card, σ⁻¹ * τ, H.mul_mem (H.inv_mem hσH) hτH,
      fun h ↦ hne' (eq_of_inv_mul_eq_one h), rfl⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro d ⟨π, hπ, hpi1, rfl⟩
    have h1 : (1 : Perm α) ∈ S := Finset.mem_map.mpr ⟨⟨1, H.one_mem⟩, Finset.mem_univ _, rfl⟩
    have hm : π ∈ S := Finset.mem_map.mpr ⟨⟨π, hπ⟩, Finset.mem_univ _, rfl⟩
    have hle := hammingCodeMinDist_le h1 hm hpi1.symm
    rwa [hammingDist_perm_eq_card_support_inv_mul, inv_one, one_mul] at hle
  · refine Nat.sInf_le ?_
    obtain ⟨σ, hσ, τ, hτ, hne', hdist⟩ := exists_hammingDist_eq_hammingCodeMinDist hS
    rcases Finset.mem_map.mp hσ with ⟨⟨σ', hσH⟩, -, rfl⟩
    rcases Finset.mem_map.mp hτ with ⟨⟨τ', hτH⟩, -, rfl⟩
    refine ⟨σ'⁻¹ * τ', H.mul_mem (H.inv_mem hσH) hτH,
      fun h ↦ hne' (eq_of_inv_mul_eq_one h), ?_⟩
    rw [← hammingDist_perm_eq_card_support_inv_mul]
    exact hdist

end MinDist

/-! ### Extremal code size $M(n, d)$ and boundary regimes -/

section ExtremalSize

/-- The maximum cardinality $M(n, d)$ of a Hamming permutation code in $\mathfrak{S}_n$ of
distance threshold $d$. -/
noncomputable def maxHammingCodeSize (n d : ℕ) : ℕ :=
  sSup ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsHammingCode d C})

/-- Unfolding equation for `maxHammingCodeSize`. -/
theorem maxHammingCodeSize_def (n d : ℕ) :
    maxHammingCodeSize n d =
      sSup ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsHammingCode d C}) := by rfl

private lemma bddAbove_hammingCode_cards (n d : ℕ) :
    BddAbove ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsHammingCode d C}) := by
  refine ⟨n.factorial, ?_⟩
  rintro _ ⟨C, -, rfl⟩
  calc C.card ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_univ C
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Any Hamming permutation code of distance threshold $d$ in $\mathfrak{S}_n$ has cardinality at
most $M(n, d)$. -/
theorem IsHammingCode.card_le_maxHammingCodeSize {n d : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsHammingCode d C) : C.card ≤ maxHammingCodeSize n d :=
  le_csSup (bddAbove_hammingCode_cards n d) ⟨C, hC, rfl⟩

/-- There exists an optimal Hamming permutation code in $\mathfrak{S}_n$ attaining cardinality
$M(n, d)$. -/
theorem exists_isHammingCode_card_eq_maxHammingCodeSize (n d : ℕ) :
    ∃ C : Finset (Perm (Fin n)), IsHammingCode d C ∧ C.card = maxHammingCodeSize n d := by
  have hne : ((Finset.card : Finset (Perm (Fin n)) → ℕ) '' {C | IsHammingCode d C}).Nonempty :=
    ⟨1, {1}, isHammingCode_singleton d 1, Finset.card_singleton 1⟩
  exact Nat.sSup_mem hne (bddAbove_hammingCode_cards n d)

/-- Every parameter pair $(n, d)$ satisfies $1 \le M(n, d)$. -/
theorem one_le_maxHammingCodeSize (n d : ℕ) : 1 ≤ maxHammingCodeSize n d := by
  simpa using (isHammingCode_singleton d (1 : Perm (Fin n))).card_le_maxHammingCodeSize

/-- Every parameter pair $(n, d)$ satisfies $M(n, d) \le n!$. -/
theorem maxHammingCodeSize_le_factorial (n d : ℕ) : maxHammingCodeSize n d ≤ n.factorial := by
  obtain ⟨C, -, hcard⟩ := exists_isHammingCode_card_eq_maxHammingCodeSize n d
  rw [← hcard]
  calc C.card ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_univ C
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The extremal code size $M(n, d)$ is antitone in the distance threshold $d$. -/
theorem maxHammingCodeSize_anti_dist (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxHammingCodeSize n d₂ ≤ maxHammingCodeSize n d₁ := by
  obtain ⟨C, hC, hcard⟩ := exists_isHammingCode_card_eq_maxHammingCodeSize n d₂
  rw [← hcard]
  exact (hC.mono_dist hd).card_le_maxHammingCodeSize

/-- Whenever $d \le 2$, the full symmetric group $\mathfrak{S}_n$ is a Hamming permutation code of
distance threshold $d$, so $M(n, d) = n!$. -/
theorem maxHammingCodeSize_eq_factorial_of_le_two (n : ℕ) {d : ℕ} (hd : d ≤ 2) :
    maxHammingCodeSize n d = n.factorial := by
  apply le_antisymm (maxHammingCodeSize_le_factorial n d)
  have hU : IsHammingCode d (Finset.univ : Finset (Perm (Fin n))) := by
    intro σ _ τ _ hne
    rw [hammingDist_perm_eq_card_support_inv_mul]
    exact hd.trans (two_le_card_support_of_ne_one (fun h ↦ hne (eq_of_inv_mul_eq_one h)))
  have h := hU.card_le_maxHammingCodeSize
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

/-- Whenever $d > n$, no two distinct permutations in $\mathfrak{S}_n$ can disagree at $d$
coordinates, so $M(n, d) = 1$. -/
theorem maxHammingCodeSize_eq_one_of_gt {n d : ℕ} (hd : n < d) :
    maxHammingCodeSize n d = 1 := by
  apply le_antisymm _ (one_le_maxHammingCodeSize n d)
  obtain ⟨C, hC, hcard⟩ := exists_isHammingCode_card_eq_maxHammingCodeSize n d
  rw [← hcard]
  by_contra hgt
  have htwo : 1 < C.card := Nat.lt_of_not_ge hgt
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.mp htwo
  have hdist := hC hσ hτ hne
  have hmax : hammingDist ⇑σ ⇑τ ≤ n := by
    simpa using hammingDist_le_card_fintype (x := ⇑σ) (y := ⇑τ)
  omega

end ExtremalSize

/-! ### Coordinate-stabilizer recurrence, Singleton bound, and bounded fixed-point codes -/

section SingletonAndFixedPoints

/-- Coordinate-stabilizer pigeonhole recurrence: $M(n + 1, d) \le (n + 1) M(n, d)$. -/
theorem maxHammingCodeSize_succ_le (n d : ℕ) :
    maxHammingCodeSize (n + 1) d ≤ (n + 1) * maxHammingCodeSize n d := by
  obtain ⟨C, hC, hcard⟩ := exists_isHammingCode_card_eq_maxHammingCodeSize (n + 1) d
  rw [← hcard]
  have hdist : ∀ (y : Fin (n + 1)) (e₁ e₂ : Perm (Fin n)),
      hammingDist ⇑(decomposeFin.symm (y, e₁)) ⇑(decomposeFin.symm (y, e₂)) =
        hammingDist ⇑e₁ ⇑e₂ := by
    intro y e₁ e₂
    simp only [hammingDist, Finset.card_filter]
    rw [Fin.sum_univ_succ]
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.succ_inj]
  have hfiber : ∀ y : Fin (n + 1),
      (C.filter fun σ ↦ (decomposeFin σ).1 = y).card ≤ maxHammingCodeSize n d := by
    intro y
    let Cy := C.filter fun σ ↦ (decomposeFin σ).1 = y
    let Dy := Cy.image fun σ ↦ (decomposeFin σ).2
    have hinj : Set.InjOn (fun σ : Perm (Fin (n + 1)) ↦ (decomposeFin σ).2) Cy := by
      intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hf₁ : (decomposeFin σ₁).1 = y := (Finset.mem_filter.mp hσ₁).2
      have hf₂ : (decomposeFin σ₂).1 = y := (Finset.mem_filter.mp hσ₂).2
      exact decomposeFin.injective (Prod.ext (hf₁.trans hf₂.symm) heq)
    have hDy : IsHammingCode d Dy := by
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨σ₁, hσ₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨σ₂, hσ₂, rfl⟩
      have hσ₁C : σ₁ ∈ C := (Finset.mem_filter.mp hσ₁).1
      have hσ₂C : σ₂ ∈ C := (Finset.mem_filter.mp hσ₂).1
      have hy₁ : (decomposeFin σ₁).1 = y := (Finset.mem_filter.mp hσ₁).2
      have hy₂ : (decomposeFin σ₂).1 = y := (Finset.mem_filter.mp hσ₂).2
      have hσne : σ₁ ≠ σ₂ := fun h ↦ hne (congrArg (fun σ ↦ (decomposeFin σ).2) h)
      have hdec₁ : decomposeFin.symm (y, (decomposeFin σ₁).2) = σ₁ := by
        rw [← hy₁]; exact decomposeFin.symm_apply_apply σ₁
      have hdec₂ : decomposeFin.symm (y, (decomposeFin σ₂).2) = σ₂ := by
        rw [← hy₂]; exact decomposeFin.symm_apply_apply σ₂
      rw [← hdist y, hdec₁, hdec₂]
      exact hC hσ₁C hσ₂C hσne
    calc Cy.card = Dy.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ maxHammingCodeSize n d := hDy.card_le_maxHammingCodeSize
  calc C.card
      = ∑ y : Fin (n + 1), (C.filter fun σ ↦ (decomposeFin σ).1 = y).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ ↦ (decomposeFin σ).1)
          (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ ∑ _y : Fin (n + 1), maxHammingCodeSize n d := Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = (n + 1) * maxHammingCodeSize n d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Predecessor form of the coordinate-stabilizer recurrence: $M(n, d) \le n M(n - 1, d)$
whenever $n \ge 1$. -/
theorem maxHammingCodeSize_le_mul_pred {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    maxHammingCodeSize n d ≤ n * maxHammingCodeSize (n - 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact maxHammingCodeSize_succ_le m d

/-- Division-free factorial Singleton bound: $(d - 1)!\,M(n, d) \le n!$ whenever
$1 \le d \le n + 1$. -/
theorem factorial_mul_maxHammingCodeSize_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n + 1) :
    (d - 1).factorial * maxHammingCodeSize n d ≤ n.factorial := by
  induction n with
  | zero =>
    have hd : d = 1 := by omega
    subst hd
    rw [maxHammingCodeSize_eq_factorial_of_le_two 0 (by omega)]
    simp
  | succ m ih =>
    rcases lt_or_ge (m + 1) d with hgt | hle
    · have hd : d = m + 2 := by omega
      subst hd
      rw [maxHammingCodeSize_eq_one_of_gt hgt, mul_one]
      simp
    · calc (d - 1).factorial * maxHammingCodeSize (m + 1) d
          ≤ (d - 1).factorial * ((m + 1) * maxHammingCodeSize m d) :=
            Nat.mul_le_mul_left _ (maxHammingCodeSize_succ_le m d)
        _ = (m + 1) * ((d - 1).factorial * maxHammingCodeSize m d) := Nat.mul_left_comm _ _ _
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_left _ (ih hle)
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm

/-- Factorial Singleton bound: $M(n, d) \le n! / (d - 1)!$ whenever $1 \le d \le n + 1$. -/
theorem maxHammingCodeSize_le_div_factorial {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n + 1) :
    maxHammingCodeSize n d ≤ n.factorial / (d - 1).factorial :=
  (Nat.le_div_iff_mul_le (Nat.factorial_pos (d - 1))).mpr
    (mul_comm (maxHammingCodeSize n d) (d - 1).factorial ▸
      factorial_mul_maxHammingCodeSize_le hd1 hdn)

/-- A finite group $G$ acting faithfully on a finite set $\alpha$ such that every non-identity
element fixes at most $k - 1$ points ($1 \le k \le |\alpha| + 1$) yields a Hamming permutation code
of cardinality $|G|$ and distance threshold $|\alpha| + 1 - k$ in $\mathfrak{S}_{|\alpha|}$. -/
theorem exists_isHammingCode_of_fixedPoints_le {G α : Type*} [Group G] [Finite G]
    [Fintype α] [MulAction G α] [FaithfulSMul G α]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α + 1)
    (hfix : ∀ g : G, g ≠ 1 →
      Nat.card (Function.fixedPoints (MulAction.toPerm g : Perm α)) ≤ k - 1) :
    ∃ C : Finset (Perm (Fin (Fintype.card α))),
      IsHammingCode (Fintype.card α + 1 - k) C ∧ C.card = Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let C₀ : Finset (Perm α) := Finset.univ.image (fun g : G ↦ (MulAction.toPerm g : Perm α))
  have hC₀ : IsHammingCode (Fintype.card α + 1 - k) C₀ := by
    intro σ hσ τ hτ hne
    rcases Finset.mem_image.mp hσ with ⟨g₁, -, rfl⟩
    rcases Finset.mem_image.mp hτ with ⟨g₂, -, rfl⟩
    have hgne : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ hne (congrArg (MulAction.toPerm : G → Perm α)
      (eq_of_inv_mul_eq_one h))
    have hmul : (MulAction.toPerm g₁ : Perm α)⁻¹ * (MulAction.toPerm g₂ : Perm α) =
        MulAction.toPerm (g₁⁻¹ * g₂) := by
      simp only [← MulAction.coe_toPermHom, ← map_inv, ← map_mul]
    have hsum := hammingDist_perm_add_card_fixedPoints
      (MulAction.toPerm g₁ : Perm α) (MulAction.toPerm g₂ : Perm α)
    rw [hmul, ← Nat.card_eq_fintype_card] at hsum
    have hfp := hfix (g₁⁻¹ * g₂) hgne
    omega
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨C₀.map e.permCongr.toEmbedding, hC₀.map_permCongr e, ?_⟩
  rw [Finset.card_map, Finset.card_image_of_injective _ MulAction.toPerm_injective,
    Finset.card_univ, Nat.card_eq_fintype_card]

/-- Any finite group $G$ acting faithfully on a finite set $\alpha$ with at most $k - 1$ fixed
points per non-identity element ($1 \le k \le |\alpha| + 1$) satisfies
$|G| \le M(|\alpha|, |\alpha| + 1 - k)$. -/
theorem card_le_maxHammingCodeSize_of_fixedPoints_le {G α : Type*} [Group G] [Finite G]
    [Fintype α] [MulAction G α] [FaithfulSMul G α]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α + 1)
    (hfix : ∀ g : G, g ≠ 1 →
      Nat.card (Function.fixedPoints (MulAction.toPerm g : Perm α)) ≤ k - 1) :
    Nat.card G ≤ maxHammingCodeSize (Fintype.card α) (Fintype.card α + 1 - k) := by
  obtain ⟨C, hC, hcard⟩ := exists_isHammingCode_of_fixedPoints_le hk1 hkn hfix
  rw [← hcard]
  exact hC.card_le_maxHammingCodeSize

/-- Deza–Frankl equality for bounded fixed-point group actions: when $1 \le k \le |\alpha|$, every
non-identity element fixes at most $k - 1$ points, and $|G|\,(|\alpha| - k)! = |\alpha|!$, we have
$M(|\alpha|, |\alpha| - k + 1) = |G| = |\alpha|! / (|\alpha| - k)!$. -/
theorem maxHammingCodeSize_eq_of_fixedPoints_le {G α : Type*} [Group G] [Finite G]
    [Fintype α] [MulAction G α] [FaithfulSMul G α]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (Function.fixedPoints (MulAction.toPerm g : Perm α)) ≤ k - 1)
    (hcard : Nat.card G * (Fintype.card α - k).factorial = (Fintype.card α).factorial) :
    maxHammingCodeSize (Fintype.card α) (Fintype.card α - k + 1) = Nat.card G ∧
      maxHammingCodeSize (Fintype.card α) (Fintype.card α - k + 1) =
        (Fintype.card α).factorial / (Fintype.card α - k).factorial := by
  have hd_eq : Fintype.card α - k + 1 = Fintype.card α + 1 - k := by omega
  have hlow : Nat.card G ≤ maxHammingCodeSize (Fintype.card α) (Fintype.card α - k + 1) := by
    rw [hd_eq]
    exact card_le_maxHammingCodeSize_of_fixedPoints_le hk1 (by omega) hfix
  have hsing := factorial_mul_maxHammingCodeSize_le
    (n := Fintype.card α) (d := Fintype.card α - k + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel, ← hcard, mul_comm (Nat.card G)] at hsing
  have hupp : maxHammingCodeSize (Fintype.card α) (Fintype.card α - k + 1) ≤ Nat.card G :=
    Nat.le_of_mul_le_mul_left hsing (Nat.factorial_pos _)
  have heq : maxHammingCodeSize (Fintype.card α) (Fintype.card α - k + 1) = Nat.card G :=
    le_antisymm hupp hlow
  exact ⟨heq, heq.trans (Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) hcard)⟩

end SingletonAndFixedPoints

end PaperLib.Equiv.Perm

/-! ### Sharply $k$-transitive actions and Deza–Frankl optimality -/

namespace PaperLib.MulAction

open _root_.MulAction

/-- An action of a group $G$ on $\alpha$ is sharply $k$-transitive if for every pair of ordered
$k$-tuples of pairwise distinct elements (`Fin k ↪ α`), there exists a unique $g \in G$ mapping the
first tuple coordinatewise to the second. -/
@[expose]
def IsSharplyMultiplyTransitive (G α : Type*) [Group G] [MulAction G α] (k : ℕ) : Prop :=
  ∀ f₁ f₂ : Fin k ↪ α, ∃! g : G, ∀ i : Fin k, g • f₁ i = f₂ i

/-- Unfolding equation for `PaperLib.MulAction.IsSharplyMultiplyTransitive`. -/
theorem isSharplyMultiplyTransitive_def (G α : Type*) [Group G] [MulAction G α] (k : ℕ) :
    IsSharplyMultiplyTransitive G α k =
      (∀ f₁ f₂ : Fin k ↪ α, ∃! g : G, ∀ i : Fin k, g • f₁ i = f₂ i) := rfl

@[grind =]
theorem isSharplyMultiplyTransitive_iff {G α : Type*} [Group G] [MulAction G α] {k : ℕ} :
    IsSharplyMultiplyTransitive G α k ↔
      ∀ f₁ f₂ : Fin k ↪ α, ∃! g : G, ∀ i : Fin k, g • f₁ i = f₂ i := Iff.rfl

section SharpBounds

variable {G α : Type*} [Group G] [MulAction G α]

/-- A sharply $k$-transitive action with $k \le |\alpha|$ is faithful. -/
theorem IsSharplyMultiplyTransitive.faithfulSMul [Fintype α] {k : ℕ} (hkn : k ≤ Fintype.card α)
    (h : IsSharplyMultiplyTransitive G α k) : FaithfulSMul G α := by
  classical
  let f : Fin k ↪ α := (Fin.castLEEmb hkn).trans (Fintype.equivFin α).symm.toEmbedding
  refine ⟨fun {g₁ g₂} hsmul ↦ ?_⟩
  let f₂ : Fin k ↪ α := ⟨fun i ↦ g₁ • f i, (_root_.MulAction.injective g₁).comp f.injective⟩
  obtain ⟨g, -, huniq⟩ := h f f₂
  exact (huniq g₁ fun _ ↦ rfl).trans (huniq g₂ fun i ↦ (hsmul (f i)).symm).symm

/-- For a sharply $k$-transitive action on a finite set $\alpha$ with $k \le |\alpha|$, the group
order satisfies $|G|\,(|\alpha| - k)! = |\alpha|!$. -/
theorem IsSharplyMultiplyTransitive.natCard_mul_factorial [Fintype α] {k : ℕ}
    (hkn : k ≤ Fintype.card α) (h : IsSharplyMultiplyTransitive G α k) :
    Nat.card G * (Fintype.card α - k).factorial = (Fintype.card α).factorial := by
  classical
  let f₀ : Fin k ↪ α := (Fin.castLEEmb hkn).trans (Fintype.equivFin α).symm.toEmbedding
  let φ : G → (Fin k ↪ α) := fun g ↦
    ⟨fun i ↦ g • f₀ i, (_root_.MulAction.injective g).comp f₀.injective⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun g₁ g₂ heq ↦ ?_, fun f₂ ↦ ?_⟩
    · obtain ⟨g, -, huniq⟩ := h f₀ (φ g₁)
      have hg₁ : g₁ = g := huniq g₁ (fun _ ↦ rfl)
      have hg₂ : g₂ = g := huniq g₂ (fun i ↦ DFunLike.congr_fun heq i |>.symm)
      exact hg₁.trans hg₂.symm
    · obtain ⟨g, hg, -⟩ := h f₀ f₂
      exact ⟨g, DFunLike.ext _ _ hg⟩
  have hcardG : Nat.card G = (Fintype.card α).descFactorial k := by
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin]
  rw [hcardG, mul_comm, Nat.factorial_mul_descFactorial hkn]

/-- In a sharply $k$-transitive action ($k \ge 1$) on a finite set $\alpha$, every non-identity
element fixes at most $k - 1$ points. -/
theorem IsSharplyMultiplyTransitive.natCard_fixedPoints_le [Finite α] {k : ℕ} (hk1 : 1 ≤ k)
    (h : IsSharplyMultiplyTransitive G α k) :
    ∀ g : G, g ≠ 1 →
      Nat.card (Function.fixedPoints (_root_.MulAction.toPerm g : _root_.Equiv.Perm α)) ≤
        k - 1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro g hg
  by_contra hlt
  have : Fintype (Function.fixedPoints (_root_.MulAction.toPerm g : _root_.Equiv.Perm α)) :=
    Fintype.ofFinite _
  have hk_le :
      k ≤ Fintype.card
        (Function.fixedPoints (_root_.MulAction.toPerm g : _root_.Equiv.Perm α)) := by
    rw [← Nat.card_eq_fintype_card]
    omega
  let e : Fin k ↪ Function.fixedPoints (_root_.MulAction.toPerm g : _root_.Equiv.Perm α) :=
    (Fin.castLEEmb hk_le).trans (Fintype.equivFin _).symm.toEmbedding
  let f : Fin k ↪ α := e.trans (Function.Embedding.subtype _)
  have hg_fix : ∀ i : Fin k, g • f i = f i := fun i ↦ (e i).property
  obtain ⟨g', -, huniq⟩ := h f f
  exact hg ((huniq g hg_fix).trans (huniq 1 (fun _ ↦ one_smul G _)).symm)

end SharpBounds

end PaperLib.MulAction

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

/-- **Deza–Frankl theorem**: if a finite group $G$ acts sharply $k$-transitively on a finite set
$\alpha$ of cardinality $n$ with $1 \le k \le n$, then
$M(n, n - k + 1) = n! / (n - k)!$. -/
theorem maxHammingCodeSize_eq_of_isSharplyMultiplyTransitive {G α : Type*} [Group G] [Finite G]
    [Fintype α] [MulAction G α] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (h : PaperLib.MulAction.IsSharplyMultiplyTransitive G α k) :
    maxHammingCodeSize (Fintype.card α) (Fintype.card α - k + 1) =
      (Fintype.card α).factorial / (Fintype.card α - k).factorial := by
  have : FaithfulSMul G α := h.faithfulSMul hkn
  exact (maxHammingCodeSize_eq_of_fixedPoints_le hk1 hkn
    (h.natCard_fixedPoints_le hk1) (h.natCard_mul_factorial hkn)).2

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive and negative witnesses for `IsHammingCode 3` of cardinality at least $2$ on
`Perm (Fin 3)`, together with sharp $2$-transitivity of `Perm (Fin 3)` on `Fin 3`. -/
theorem isHammingCode_witnesses_fin_three :
    (∃ C : Finset (Perm (Fin 3)), 2 ≤ C.card ∧ IsHammingCode 3 C) ∧
      (∃ C : Finset (Perm (Fin 3)), 2 ≤ C.card ∧ ¬ IsHammingCode 3 C) ∧
      PaperLib.MulAction.IsSharplyMultiplyTransitive (Perm (Fin 3)) (Fin 3) 2 := by
  refine ⟨⟨{1, finRotate 3}, by decide, ?_⟩, ⟨Finset.univ, by decide, ?_⟩, ?_⟩
  · intro σ hσ τ hτ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hσ hτ
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim
  · intro h
    have hd := h (Finset.mem_univ (1 : Perm (Fin 3)))
      (Finset.mem_univ (Equiv.swap 0 1 : Perm (Fin 3))) (by decide)
    revert hd; decide
  · have hfin : ∀ a₀ a₁ b₀ b₁ : Fin 3, a₀ ≠ a₁ → b₀ ≠ b₁ →
        ∃ g : Perm (Fin 3), (g a₀ = b₀ ∧ g a₁ = b₁) ∧
          ∀ g' : Perm (Fin 3), g' a₀ = b₀ ∧ g' a₁ = b₁ → g' = g := by decide
    intro f₁ f₂
    obtain ⟨g, hg, huniq⟩ := hfin (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1)
      (f₁.injective.ne (by decide)) (f₂.injective.ne (by decide))
    refine ⟨g, fun i ↦ ?_, fun g' hg' ↦ huniq g' ⟨hg' 0, hg' 1⟩⟩
    fin_cases i
    · exact hg.1
    · exact hg.2

end PaperLib.Equiv.Perm
