/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.BKSpace

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Köthe Duals, Perfect Sequence Spaces, and Phillips's Lemma

Köthe duality theory for sequence spaces `(E, ι)` embedded linearly into `ℕ → 𝕜` (`𝕜 = ℝ` or `ℂ`).

## Main declarations

* **Properties**: `SequenceSpace.IsNormalSeqSpace`, `SequenceSpace.isNormalSeqSpace_def`,
  `SequenceSpace.IsNormalSeqSpace.mem_of_norm_le`, `SequenceSpace.IsMonotoneSeqNorm`,
  `SequenceSpace.isMonotoneSeqNorm_def`, `SequenceSpace.IsMonotoneSeqNorm.norm_le_of_forall_le`,
  `SequenceSpace.IsMonotoneSeqNorm.coord_mul_norm_unit_le`, `SequenceSpace.IsSymmetricSeqSpace`,
  `SequenceSpace.isSymmetricSeqSpace_def`, `SequenceSpace.IsKSymmetricSeqNorm`,
  `SequenceSpace.isKSymmetricSeqNorm_def`, `SequenceSpace.IsKSymmetricSeqNorm.isSymmetricSeqSpace`,
  `SequenceSpace.HasFinSpanSeq`, `SequenceSpace.hasFinSpanSeq_def`,
  `SequenceSpace.HasFinSpanSeq.unitVec`, `SequenceSpace.HasFinSpanSeq.apply_unitVec`,
  `SequenceSpace.IsAKSpace.hasFinSpanSeq`, `SequenceSpace.HasFatouSeqProperty`,
  `SequenceSpace.HasIsometricFatouSeqProperty`.
* **Köthe duals**: `SequenceSpace.koetheDual`, `SequenceSpace.koetheDual_def`,
  `SequenceSpace.mem_koetheDual_iff`, `SequenceSpace.koetheDual_normal`,
  `SequenceSpace.koetheDual_symmetric`, `SequenceSpace.subset_koetheDual_koetheDual`,
  `SequenceSpace.koetheDualNorm`, `SequenceSpace.koetheDualNorm_def`,
  `SequenceSpace.bddAbove_koetheDualNorm`, `SequenceSpace.koetheDualNorm_nonneg`,
  `SequenceSpace.sum_norm_mul_le_norm_mul_koetheDualNorm`,
  `SequenceSpace.koetheDualNorm_le_of_forall`, `SequenceSpace.norm_apply_mul_le_koetheDualNorm`,
  `SequenceSpace.KoetheDualSpace`, `SequenceSpace.koetheDualToSeqLM`,
  `SequenceSpace.isBKSpace_koetheDualSpace`, `SequenceSpace.isNormalSeqSpace_koetheDualSpace`,
  `SequenceSpace.isMonotoneSeqNorm_koetheDualSpace`,
  `SequenceSpace.isKSymmetricSeqNorm_koetheDualSpace`,
  `SequenceSpace.hasFatouSeqProperty_koetheDualSpace`, `SequenceSpace.IsKoethePerfect`,
  `SequenceSpace.IsKoethePerfect.mem_range_of_bddAbove_partialSum`,
  `SequenceSpace.koetheBidualEquiv`, `SequenceSpace.exists_pos_mul_norm_le_koetheDualNorm_bidual`.
* **Instances & Phillips's lemma**: `SequenceSpace.isNormalSeqSpace_lp`,
  `SequenceSpace.isMonotoneSeqNorm_lp`, `SequenceSpace.isKSymmetricSeqNorm_lp`,
  `SequenceSpace.hasFinSpanSeq_lp`, `SequenceSpace.koetheDual_range_lpToSeqLM`,
  `SequenceSpace.isKoethePerfect_lp`, `SequenceSpace.hasIsometricFatouSeqProperty_lp`,
  `SequenceSpace.isNormalSeqSpace_c0`, `SequenceSpace.isMonotoneSeqNorm_c0`,
  `SequenceSpace.isKSymmetricSeqNorm_c0`, `SequenceSpace.hasFinSpanSeq_c0`,
  `SequenceSpace.koetheDual_range_c0ToSeqLM`, `SequenceSpace.not_isKoethePerfect_c0`,
  `SequenceSpace.tendsto_apply_single_zero_of_clm_c0`.
-/

public section

open Filter Function Topology
open scoped ENNReal Pointwise ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Structural properties of sequence spaces -/

section SeqSpaceProperties

variable {𝕜 E : Type*}

section BasicProps

variable [Semiring 𝕜] [Norm 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- A linear sequence space `(E, ι)` is **normal** (solid) if `α ∈ range ι` and
`∀ n, ‖β n‖ ≤ ‖α n‖` imply `β ∈ range ι`. -/
def IsNormalSeqSpace (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  ∀ {α β : ℕ → 𝕜}, α ∈ Set.range ι → (∀ n, ‖β n‖ ≤ ‖α n‖) → β ∈ Set.range ι

/-- Definitional unfolding of `IsNormalSeqSpace`. -/
theorem isNormalSeqSpace_def (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : IsNormalSeqSpace ι ↔
    ∀ {α β : ℕ → 𝕜}, α ∈ Set.range ι → (∀ n, ‖β n‖ ≤ ‖α n‖) → β ∈ Set.range ι := Iff.rfl

/-- Coordinatewise norm domination preserves membership in a normal sequence space. -/
theorem IsNormalSeqSpace.mem_of_norm_le {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (h : IsNormalSeqSpace ι)
    {α β : ℕ → 𝕜} (hα : α ∈ Set.range ι) (hβα : ∀ n, ‖β n‖ ≤ ‖α n‖) :
    β ∈ Set.range ι := h hα hβα

/-- A normed sequence space `(E, ι)` has a **monotone norm** if `∀ n, ‖ι x n‖ ≤ ‖ι y n‖`
implies `‖x‖ ≤ ‖y‖`. -/
def IsMonotoneSeqNorm [Norm E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  ∀ {x y : E}, (∀ n, ‖ι x n‖ ≤ ‖ι y n‖) → ‖x‖ ≤ ‖y‖

/-- Definitional unfolding of `IsMonotoneSeqNorm`. -/
theorem isMonotoneSeqNorm_def [Norm E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    IsMonotoneSeqNorm ι ↔ ∀ {x y : E}, (∀ n, ‖ι x n‖ ≤ ‖ι y n‖) → ‖x‖ ≤ ‖y‖ := Iff.rfl

/-- Coordinatewise norm domination implies norm inequality for a monotone sequence norm. -/
theorem IsMonotoneSeqNorm.norm_le_of_forall_le [Norm E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (h : IsMonotoneSeqNorm ι) {x y : E} (hxy : ∀ n, ‖ι x n‖ ≤ ‖ι y n‖) : ‖x‖ ≤ ‖y‖ := h hxy

end BasicProps

/-- Finite coordinate truncations of elements of a normal sequence space stay in `Set.range ι`. -/
theorem IsNormalSeqSpace.prefix_mem_range [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (h : IsNormalSeqSpace ι) (x : E) (N : ℕ) :
    (fun n ↦ if n < N then ι x n else 0) ∈ Set.range ι :=
  h.mem_of_norm_le ⟨x, rfl⟩ fun _ ↦ by split_ifs <;> simp

/-- In a sequence space with monotone norm, `ι e = unitSeq n` implies `‖ι x n‖ * ‖e‖ ≤ ‖x‖`. -/
theorem IsMonotoneSeqNorm.coord_mul_norm_unit_le [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (h : IsMonotoneSeqNorm ι)
    {e : E} {n : ℕ} (he : ι e = unitSeq n) (x : E) : ‖ι x n‖ * ‖e‖ ≤ ‖x‖ := by
  rw [← norm_smul]; refine h.norm_le_of_forall_le fun k ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, he]
  by_cases hkn : k = n <;> simp [unitSeq_ne, hkn]

section SymmAndFinSpan

variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- A sequence space `(E, ι)` is **symmetric** if `Set.range ι` is permutation-invariant. -/
def IsSymmetricSeqSpace (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  ∀ (π : Equiv.Perm ℕ) {α : ℕ → 𝕜}, α ∈ Set.range ι → (α ∘ π) ∈ Set.range ι

/-- Definitional unfolding of `IsSymmetricSeqSpace`. -/
theorem isSymmetricSeqSpace_def (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : IsSymmetricSeqSpace ι ↔
    ∀ (π : Equiv.Perm ℕ) {α : ℕ → 𝕜}, α ∈ Set.range ι → (α ∘ π) ∈ Set.range ι := Iff.rfl

/-- Precomposing with a permutation preserves range membership in a symmetric sequence space. -/
theorem IsSymmetricSeqSpace.comp_perm_mem_range {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (h : IsSymmetricSeqSpace ι) (π : Equiv.Perm ℕ) {α : ℕ → 𝕜} (hα : α ∈ Set.range ι) :
    (α ∘ π) ∈ Set.range ι := h π hα

/-- A normed sequence space `(E, ι)` has a **$K$-symmetric norm** if every `x : E` and
`π : Equiv.Perm ℕ` admit `y : E` with `ι y = ι x ∘ π` and `‖y‖ = ‖x‖`. -/
def IsKSymmetricSeqNorm [Norm E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  ∀ (x : E) (π : Equiv.Perm ℕ), ∃ y : E, ι y = ι x ∘ π ∧ ‖y‖ = ‖x‖

/-- Definitional unfolding of `IsKSymmetricSeqNorm`. -/
theorem isKSymmetricSeqNorm_def [Norm E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : IsKSymmetricSeqNorm ι ↔
    ∀ (x : E) (π : Equiv.Perm ℕ), ∃ y : E, ι y = ι x ∘ π ∧ ‖y‖ = ‖x‖ := Iff.rfl

/-- Every sequence space with a $K$-symmetric norm is symmetric. -/
theorem IsKSymmetricSeqNorm.isSymmetricSeqSpace [Norm E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (h : IsKSymmetricSeqNorm ι) : IsSymmetricSeqSpace ι := by
  rintro π _ ⟨x, rfl⟩; obtain ⟨y, hy, _⟩ := h x π; exact ⟨y, hy⟩

/-- A sequence space `(E, ι)` **contains the finite sequences** if every `unitSeq n` lies in
`Set.range ι`. -/
def HasFinSpanSeq (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop := ∀ n : ℕ, unitSeq n ∈ Set.range ι

/-- Definitional unfolding of `HasFinSpanSeq`. -/
theorem hasFinSpanSeq_def (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    HasFinSpanSeq ι ↔ ∀ n : ℕ, unitSeq n ∈ Set.range ι := Iff.rfl

/-- Chosen `n`-th unit coordinate vector in `E` when `HasFinSpanSeq ι` holds. -/
noncomputable def HasFinSpanSeq.unitVec {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (h : HasFinSpanSeq ι) (n : ℕ) :
    E := (h n).choose

/-- Applying `ι` to `h.unitVec n` yields `unitSeq n`. -/
@[simp] theorem HasFinSpanSeq.apply_unitVec {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (h : HasFinSpanSeq ι) (n : ℕ) :
    ι (h.unitVec n) = unitSeq n := (h n).choose_spec

/-- Every unit coordinate vector `h.unitVec n` is nonzero over a nontrivial semiring. -/
theorem HasFinSpanSeq.unitVec_ne_zero [Nontrivial 𝕜] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (h : HasFinSpanSeq ι) (n : ℕ) : h.unitVec n ≠ 0 := by
  intro h0; have h1 : ι (h.unitVec n) n = 1 := by simp
  rw [h0, map_zero, Pi.zero_apply] at h1; exact zero_ne_one h1

/-- Applying `ι` to `∑ k ∈ Finset.range N, α k • h.unitVec k` truncates `α` to `k < N`. -/
theorem HasFinSpanSeq.apply_sum_unitVec {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (h : HasFinSpanSeq ι) (α : ℕ → 𝕜) (N n : ℕ) :
    ι (∑ k ∈ Finset.range N, α k • h.unitVec k) n = if n < N then α n else 0 := by
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, h.apply_unitVec, smul_eq_mul]
  by_cases hn : n < N
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [unitSeq_ne hkn.symm]
    · intro hmem; exact (hmem (Finset.mem_range.2 hn)).elim
  · rw [ite_eq_right hn, Finset.sum_eq_zero]
    intro k hk; exact mul_eq_zero_of_right _ (unitSeq_ne (by have := Finset.mem_range.1 hk; omega))

end SymmAndFinSpan

/-- Every unit coordinate vector `h.unitVec n` has strictly positive norm. -/
theorem HasFinSpanSeq.norm_unitVec_pos [Semiring 𝕜] [Nontrivial 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (h : HasFinSpanSeq ι) (n : ℕ) :
    0 < ‖h.unitVec n‖ := norm_pos_iff.2 (h.unitVec_ne_zero n)

/-- Every AK-space contains all standard unit coordinate sequences (`HasFinSpanSeq`). -/
theorem IsAKSpace.hasFinSpanSeq [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) : HasFinSpanSeq ι := hAK.unitSeq_mem_range

section FatouProps

variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Norm E]

/-- A normed sequence space `(E, ι)` has the **Fatou property** if it contains all unit vectors
and every scalar sequence with norm-bounded finite coordinate sections lies in `Set.range ι`. -/
structure HasFatouSeqProperty (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop where
  /-- Every unit coordinate vector `unitSeq n` lies in `Set.range ι`. -/
  hasFinSpanSeq : HasFinSpanSeq ι
  /-- Norm-boundedness of finite coordinate sections implies membership in `Set.range ι`. -/
  mem_range_of_bddAbove' : ∀ (hSpan : HasFinSpanSeq ι) (α : ℕ → 𝕜),
    BddAbove (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, α k • hSpan.unitVec k‖) →
    α ∈ Set.range ι

/-- Norm-bounded finite coordinate sections imply membership in `Set.range ι` under Fatou. -/
theorem HasFatouSeqProperty.mem_range_of_bddAbove {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hFatou : HasFatouSeqProperty ι) (hSpan : HasFinSpanSeq ι) {α : ℕ → 𝕜}
    (hbdd : BddAbove (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, α k • hSpan.unitVec k‖)) :
    α ∈ Set.range ι := hFatou.mem_range_of_bddAbove' hSpan α hbdd

/-- Constructor for `HasFatouSeqProperty` from a fixed `HasFinSpanSeq ι` witness. -/
theorem hasFatouSeqProperty_of_bddAbove {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hSpan : HasFinSpanSeq ι)
    (h : ∀ α : ℕ → 𝕜,
      BddAbove (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, α k • hSpan.unitVec k‖) →
      α ∈ Set.range ι) : HasFatouSeqProperty ι := ⟨hSpan, fun _ α hbdd ↦ h α hbdd⟩

/-- Characterization of `HasFatouSeqProperty` given `HasFinSpanSeq ι`. -/
theorem hasFatouSeqProperty_iff {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hSpan : HasFinSpanSeq ι) :
    HasFatouSeqProperty ι ↔ ∀ α : ℕ → 𝕜,
      BddAbove (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, α k • hSpan.unitVec k‖) →
      α ∈ Set.range ι :=
  ⟨fun h _ hbdd ↦ h.mem_range_of_bddAbove hSpan hbdd, hasFatouSeqProperty_of_bddAbove hSpan⟩

/-- A normed sequence space `(E, ι)` has the **isometric Fatou property** if it has the Fatou
property and the norms of the finite coordinate sections of every `x : E` converge to `‖x‖`. -/
structure HasIsometricFatouSeqProperty (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop extends
    HasFatouSeqProperty ι where
  /-- The norms of the finite coordinate sections of every `x : E` converge to `‖x‖`. -/
  tendsto_norm_section' : ∀ (hSpan : HasFinSpanSeq ι) (x : E),
    Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, ι x k • hSpan.unitVec k‖) atTop (𝓝 ‖x‖)

/-- Norms of finite coordinate sections converge to `‖x‖` under the isometric Fatou property. -/
theorem HasIsometricFatouSeqProperty.tendsto_norm_section {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hIso : HasIsometricFatouSeqProperty ι) (hSpan : HasFinSpanSeq ι) (x : E) :
    Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, ι x k • hSpan.unitVec k‖) atTop (𝓝 ‖x‖) :=
  hIso.tendsto_norm_section' hSpan x

/-- Under the isometric Fatou property, `‖x‖` is at most the `sSup` of section norms. -/
theorem HasIsometricFatouSeqProperty.norm_le_sSup {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hIso : HasIsometricFatouSeqProperty ι) (hSpan : HasFinSpanSeq ι) (x : E) :
    ‖x‖ ≤ sSup (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, ι x k • hSpan.unitVec k‖) :=
  le_of_tendsto (hIso.tendsto_norm_section hSpan x) (Eventually.of_forall fun N ↦
    le_csSup (Metric.isBounded_range_of_tendsto _ (hIso.tendsto_norm_section hSpan x)).bddAbove
      ⟨N, rfl⟩)

end FatouProps

/-- Under monotone norm and isometric Fatou property, `‖x‖` equals the `sSup` of section norms. -/
theorem HasIsometricFatouSeqProperty.norm_eq_sSup [SeminormedRing 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [Norm E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hIso : HasIsometricFatouSeqProperty ι) (hMono : IsMonotoneSeqNorm ι)
    (hSpan : HasFinSpanSeq ι) (x : E) :
    ‖x‖ = sSup (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, ι x k • hSpan.unitVec k‖) := by
  refine le_antisymm (hIso.norm_le_sSup hSpan x) (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨N, rfl⟩; refine hMono.norm_le_of_forall_le fun k ↦ ?_
  rw [hSpan.apply_sum_unitVec]; split_ifs <;> simp

end SeqSpaceProperties

/-! ### Section 2: Köthe α-duals, Köthe dual spaces, and perfect sequence spaces -/

section KoetheDualDefs

variable {𝕜 : Type*}

/-- The **Köthe $\alpha$-dual** `S^×` of `S : Set (ℕ → 𝕜)`: all sequences `β` such that
`∑' n, ‖α n‖ * ‖β n‖` converges for every `α ∈ S`. -/
def koetheDual [Norm 𝕜] (S : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  {β | ∀ α ∈ S, Summable fun n ↦ ‖α n‖ * ‖β n‖}

/-- Definitional unfolding of `koetheDual`. -/
theorem koetheDual_def [Norm 𝕜] (S : Set (ℕ → 𝕜)) :
    koetheDual S = {β | ∀ α ∈ S, Summable fun n ↦ ‖α n‖ * ‖β n‖} := (rfl)

/-- Membership characterization for `koetheDual S`. -/
@[simp] theorem mem_koetheDual_iff [Norm 𝕜] {S : Set (ℕ → 𝕜)} {β : ℕ → 𝕜} :
    β ∈ koetheDual S ↔ ∀ α ∈ S, Summable fun n ↦ ‖α n‖ * ‖β n‖ := Iff.rfl

/-- Taking the Köthe $\alpha$-dual reverses set inclusions (`S ⊆ T → T^× ⊆ S^×`). -/
theorem koetheDual_antitone [Norm 𝕜] : Antitone (koetheDual (𝕜 := 𝕜)) :=
  fun _ _ hST _ hβ α hα ↦ hβ α (hST hα)

/-- Every Köthe $\alpha$-dual is normal (closed under coordinatewise norm domination). -/
theorem koetheDual_normal [SeminormedAddCommGroup 𝕜] {S : Set (ℕ → 𝕜)}
    {β γ : ℕ → 𝕜} (hβ : β ∈ koetheDual S) (hγβ : ∀ n, ‖γ n‖ ≤ ‖β n‖) : γ ∈ koetheDual S :=
  mem_koetheDual_iff.2 fun α hα ↦ (mem_koetheDual_iff.1 hβ α hα).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left (hγβ n) (norm_nonneg _))

/-- If `S : Set (ℕ → 𝕜)` is permutation-invariant, then so is `koetheDual S`. -/
theorem koetheDual_symmetric [Norm 𝕜] {S : Set (ℕ → 𝕜)}
    (hS : ∀ (π : Equiv.Perm ℕ) {α : ℕ → 𝕜}, α ∈ S → (α ∘ π) ∈ S)
    (π : Equiv.Perm ℕ) {β : ℕ → 𝕜} (hβ : β ∈ koetheDual S) : (β ∘ π) ∈ koetheDual S :=
  mem_koetheDual_iff.2 fun α hα ↦ π.symm.summable_iff.1 <| by
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using
      mem_koetheDual_iff.1 hβ (α ∘ π.symm) (hS π.symm hα)

/-- Every sequence set is contained in its Köthe bidual (`S ⊆ S^{××}`). -/
theorem subset_koetheDual_koetheDual [Norm 𝕜] (S : Set (ℕ → 𝕜)) :
    S ⊆ koetheDual (koetheDual S) := fun _ hα ↦
  mem_koetheDual_iff.2 fun _ hβ ↦ by simpa only [mul_comm] using mem_koetheDual_iff.1 hβ _ hα

/-- The zero sequence belongs to `koetheDual S`. -/
theorem zero_mem_koetheDual [SeminormedAddCommGroup 𝕜] (S : Set (ℕ → 𝕜)) :
    (0 : ℕ → 𝕜) ∈ koetheDual S := mem_koetheDual_iff.2 fun _ _ ↦ by simp

/-- `koetheDual S` is closed under pointwise addition. -/
theorem add_mem_koetheDual [SeminormedAddCommGroup 𝕜] {S : Set (ℕ → 𝕜)}
    {β γ : ℕ → 𝕜} (hβ : β ∈ koetheDual S) (hγ : γ ∈ koetheDual S) : β + γ ∈ koetheDual S := by
  refine mem_koetheDual_iff.2 fun α hα ↦
    ((mem_koetheDual_iff.1 hβ α hα).add (mem_koetheDual_iff.1 hγ α hα)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
  calc ‖α n‖ * ‖(β + γ) n‖ ≤ ‖α n‖ * (‖β n‖ + ‖γ n‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = ‖α n‖ * ‖β n‖ + ‖α n‖ * ‖γ n‖ := mul_add _ _ _

/-- `koetheDual S` is closed under pointwise scalar multiplication. -/
theorem smul_mem_koetheDual [SeminormedRing 𝕜] {S : Set (ℕ → 𝕜)} (c : 𝕜)
    {β : ℕ → 𝕜} (hβ : β ∈ koetheDual S) : c • β ∈ koetheDual S := by
  refine mem_koetheDual_iff.2 fun α hα ↦
    ((mem_koetheDual_iff.1 hβ α hα).mul_left ‖c‖).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
  calc ‖α n‖ * ‖(c • β) n‖ ≤ ‖α n‖ * (‖c‖ * ‖β n‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le c (β n)) (norm_nonneg _)
    _ = ‖c‖ * (‖α n‖ * ‖β n‖) := mul_left_comm _ _ _

/-- Every standard unit coordinate sequence `unitSeq k` belongs to `koetheDual S`. -/
theorem unitSeq_mem_koetheDual [SeminormedRing 𝕜]
    (S : Set (ℕ → 𝕜)) (k : ℕ) : (unitSeq k : ℕ → 𝕜) ∈ koetheDual S :=
  mem_koetheDual_iff.2 fun _ _ ↦ summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn; simp [unitSeq_ne hn]

end KoetheDualDefs

section KoetheDualNormSec

variable {𝕜 E : Type*}

/-- The **Köthe dual norm** `‖β‖^× = sup_{‖x‖ ≤ 1} ∑' n, ‖ι x n‖ * ‖β n‖` of `β` relative to
`(E, ι)`. -/
noncomputable def koetheDualNorm [Semiring 𝕜] [Norm 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (β : ℕ → 𝕜) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1, (∑' n, ‖ι x n‖ * ‖β n‖) = r }

/-- Definitional unfolding of `koetheDualNorm`. -/
theorem koetheDualNorm_def [Semiring 𝕜] [Norm 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (β : ℕ → 𝕜) : koetheDualNorm ι β =
    sSup { r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1, (∑' n, ‖ι x n‖ * ‖β n‖) = r } := (rfl)

/-- The Köthe dual norm is always nonnegative. -/
theorem koetheDualNorm_nonneg [SeminormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (β : ℕ → 𝕜) : 0 ≤ koetheDualNorm ι β :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; positivity

/-- An upper bound on `∑' n, ‖ι x n‖ * ‖β n‖` over the unit closed ball bounds `koetheDualNorm`. -/
theorem koetheDualNorm_le_of_forall [SeminormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {β : ℕ → 𝕜} {C : ℝ}
    (hC : ∀ x ∈ Metric.closedBall (0 : E) 1, (∑' n, ‖ι x n‖ * ‖β n‖) ≤ C) :
    koetheDualNorm ι β ≤ C :=
  csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hC x hx)

section BanachKoetheNorm

variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Scalar homogeneity of `koetheDualNorm`. -/
theorem koetheDualNorm_smul (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (c : 𝕜) (β : ℕ → 𝕜) :
    koetheDualNorm ι (c • β) = ‖c‖ * koetheDualNorm ι β := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, norm_zero, zero_mul]
    exact le_antisymm (koetheDualNorm_le_of_forall fun _ _ ↦ by simp) (koetheDualNorm_nonneg ι 0)
  · have hset : { r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
        (∑' n, ‖ι x n‖ * ‖(c • β) n‖) = r } =
        ‖c‖ • { r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
          (∑' n, ‖ι x n‖ * ‖β n‖) = r } := by
      ext r; simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq, Pi.smul_apply, norm_mul]
      refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨∑' n, ‖ι x n‖ * ‖β n‖, ⟨x, hx, rfl⟩, ?_⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, ?_⟩⟩ <;>
        · rw [← hr, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    rw [koetheDualNorm_def, koetheDualNorm_def, hset]
    exact Real.sSup_smul_of_nonneg (norm_nonneg c) _

variable [CompleteSpace E]

/-- **Banach–Steinhaus boundedness of the Köthe dual norm**: on a Banach BK-space `(E, ι)`, for
every `β ∈ (range ι)^×` the set `{ ∑' n, ‖ι x n‖ * ‖β n‖ : ‖x‖ ≤ 1 }` is bounded above. -/
theorem bddAbove_koetheDualNorm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hBK : IsBKSpace ι)
    {β : ℕ → 𝕜} (hβ : β ∈ koetheDual (Set.range ι)) :
    BddAbove { r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1, (∑' n, ‖ι x n‖ * ‖β n‖) = r } := by
  let L : ℕ → E →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := fun N ↦
    { toFun x := ⟨fun k ↦ if k < N then β k * ι x k else 0, memℓp_gen <| by
        simpa only [ENNReal.toReal_one, Real.rpow_one] using
          summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
            rw [Finset.mem_range] at hk; simp [hk]⟩
      map_add' x y := by ext k; simp only [map_add, Pi.add_apply, lp.coeFn_add]; split_ifs <;>
        simp [mul_add]
      map_smul' c x := by
        ext k; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lp.coeFn_smul]
        split_ifs <;> simp [mul_left_comm] }
  have hL_norm (N : ℕ) (x : E) : ‖L N x‖ = ∑ k ∈ Finset.range N, ‖ι x k‖ * ‖β k‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    change (∑' k, ‖if k < N then β k * ι x k else 0‖) = _
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk; simp [hk, norm_mul,
        mul_comm]
    · intro k hk; rw [Finset.mem_range] at hk; simp [hk]
  let T : ℕ → E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := fun N ↦
    (L N).mkContinuous (∑ k ∈ Finset.range N, ‖β k‖ * ‖hBK.coordCLM k‖) fun x ↦ by
      rw [hL_norm, Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm ‖ι x k‖ ‖β k‖, mul_assoc, ← hBK.coordCLM_apply k x]
      exact mul_le_mul_of_nonneg_left ((hBK.coordCLM k).le_opNorm x) (norm_nonneg _)
  have hbdd_pt : ∀ x : E, ∃ C : ℝ, ∀ N : ℕ, ‖T N x‖ ≤ C := fun x ↦
    ⟨∑' n, ‖ι x n‖ * ‖β n‖, fun N ↦ by
      change ‖L N x‖ ≤ _; rw [hL_norm]
      exact (mem_koetheDual_iff.1 hβ (ι x) ⟨x, rfl⟩).sum_le_tsum (Finset.range N)
        fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd_pt
  refine ⟨max C 0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  refine le_of_tendsto (mem_koetheDual_iff.1 hβ (ι x) ⟨x, rfl⟩).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  have hle : ‖T N x‖ ≤ max C 0 := ((T N).le_opNorm x).trans <|
    (mul_le_mul ((hC N).trans (le_max_left C 0)) hx1 (norm_nonneg _) (le_max_right C 0)).trans_eq
      (mul_one _)
  simpa only [T, LinearMap.mkContinuous_apply, hL_norm] using hle

/-- Köthe–Hölder pairing bound: for `β ∈ (range ι)^×` on a Banach BK-space,
`∑' n, ‖ι x n‖ * ‖β n‖ ≤ ‖x‖ * koetheDualNorm ι β`. -/
theorem sum_norm_mul_le_norm_mul_koetheDualNorm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hBK : IsBKSpace ι)
    {β : ℕ → 𝕜} (hβ : β ∈ koetheDual (Set.range ι)) (x : E) :
    (∑' n, ‖ι x n‖ * ‖β n‖) ≤ ‖x‖ * koetheDualNorm ι β := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    let y : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hy : y ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hsup := le_csSup (bddAbove_koetheDualNorm hBK hβ) ⟨y, hy, rfl⟩
    have hscale : (∑' n, ‖ι y n‖ * ‖β n‖) = ‖x‖⁻¹ * ∑' n, ‖ι x n‖ * ‖β n‖ := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by
        simp only [y, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 hxpos.le), mul_assoc]
    rwa [hscale, inv_mul_le_iff₀ hxpos] at hsup

/-- Coordinate bound: `‖β n‖ * ‖hSpan.unitVec n‖⁻¹ ≤ koetheDualNorm ι β`. -/
theorem norm_apply_mul_le_koetheDualNorm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hBK : IsBKSpace ι)
    (hSpan : HasFinSpanSeq ι) {β : ℕ → 𝕜} (hβ : β ∈ koetheDual (Set.range ι)) (n : ℕ) :
    ‖β n‖ * ‖hSpan.unitVec n‖⁻¹ ≤ koetheDualNorm ι β := by
  set e := hSpan.unitVec n; have hepos : 0 < ‖e‖ := hSpan.norm_unitVec_pos n
  let x : E := ((‖e‖⁻¹ : ℝ) : 𝕜) • e
  have hx : x ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.2 hepos.le), inv_mul_cancel₀ hepos.ne']
  have hsum : (∑' k, ‖ι x k‖ * ‖β k‖) = ‖β n‖ * ‖e‖⁻¹ := by
    rw [tsum_eq_single n]
    · simp [x, e, mul_comm]
    · intro k hkn; simp [x, e, unitSeq_ne hkn]
  exact le_csSup (bddAbove_koetheDualNorm hBK hβ) ⟨x, hx, hsum⟩

/-- Coordinate upper bound `‖β n‖ ≤ koetheDualNorm ι β * ‖hSpan.unitVec n‖`. -/
theorem norm_apply_le_koetheDualNorm_mul {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hBK : IsBKSpace ι)
    (hSpan : HasFinSpanSeq ι) {β : ℕ → 𝕜} (hβ : β ∈ koetheDual (Set.range ι)) (n : ℕ) :
    ‖β n‖ ≤ koetheDualNorm ι β * ‖hSpan.unitVec n‖ := by
  have h := norm_apply_mul_le_koetheDualNorm hBK hSpan hβ n
  rwa [← le_div_iff₀ (inv_pos.2 (hSpan.norm_unitVec_pos n)), div_inv_eq_mul] at h

/-- Triangle inequality for `koetheDualNorm` on `koetheDual (Set.range ι)`. -/
theorem koetheDualNorm_add_le {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hBK : IsBKSpace ι)
    {β γ : ℕ → 𝕜} (hβ : β ∈ koetheDual (Set.range ι)) (hγ : γ ∈ koetheDual (Set.range ι)) :
    koetheDualNorm ι (β + γ) ≤ koetheDualNorm ι β + koetheDualNorm ι γ := by
  refine koetheDualNorm_le_of_forall fun x hx ↦ ?_
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsum : (∑' n, ‖ι x n‖ * ‖(β + γ) n‖) ≤
      (∑' n, ‖ι x n‖ * ‖β n‖) + ∑' n, ‖ι x n‖ * ‖γ n‖ := by
    rw [← (mem_koetheDual_iff.1 hβ (ι x) ⟨x, rfl⟩).tsum_add
      (mem_koetheDual_iff.1 hγ (ι x) ⟨x, rfl⟩)]
    refine (add_mem_koetheDual hβ hγ (ι x) ⟨x, rfl⟩).tsum_le_tsum (fun n ↦ ?_)
      ((mem_koetheDual_iff.1 hβ (ι x) ⟨x, rfl⟩).add (mem_koetheDual_iff.1 hγ (ι x) ⟨x, rfl⟩))
    calc ‖ι x n‖ * ‖(β + γ) n‖ ≤ ‖ι x n‖ * (‖β n‖ + ‖γ n‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖ι x n‖ * ‖β n‖ + ‖ι x n‖ * ‖γ n‖ := mul_add _ _ _
  calc (∑' n, ‖ι x n‖ * ‖(β + γ) n‖) ≤ (∑' n, ‖ι x n‖ * ‖β n‖) + ∑' n, ‖ι x n‖ * ‖γ n‖ := hsum
    _ ≤ ‖x‖ * koetheDualNorm ι β + ‖x‖ * koetheDualNorm ι γ :=
        add_le_add (sum_norm_mul_le_norm_mul_koetheDualNorm hBK hβ x)
          (sum_norm_mul_le_norm_mul_koetheDualNorm hBK hγ x)
    _ ≤ 1 * koetheDualNorm ι β + 1 * koetheDualNorm ι γ :=
        add_le_add (mul_le_mul_of_nonneg_right hx1 (koetheDualNorm_nonneg ι β))
          (mul_le_mul_of_nonneg_right hx1 (koetheDualNorm_nonneg ι γ))
    _ = koetheDualNorm ι β + koetheDualNorm ι γ := by simp

end BanachKoetheNorm

end KoetheDualNormSec

/-! #### The Banach space `KoetheDualSpace ι` -/

/-- The Köthe $\alpha$-dual space `(range ι)^×` of a sequence space `(E, ι)`. -/
structure KoetheDualSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) where
  /-- The underlying sequence in `koetheDual (Set.range ι)`. -/
  toSeq : ℕ → 𝕜
  /-- Proof that `toSeq` belongs to `koetheDual (Set.range ι)`. -/
  mem_koetheDual : toSeq ∈ koetheDual (Set.range ι)

namespace KoetheDualSpace

section AlgebraAndNorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)}

/-- Two elements of `KoetheDualSpace ι` are equal if their underlying sequences agree. -/
@[ext] theorem ext {x y : KoetheDualSpace ι} (h : x.toSeq = y.toSeq) : x = y := by
  cases x; cases y; simp_all

/-- `AddCommGroup` instance on `KoetheDualSpace ι`. -/
instance instAddCommGroup : AddCommGroup (KoetheDualSpace ι) where
  zero := ⟨0, zero_mem_koetheDual _⟩
  add x y := ⟨x.toSeq + y.toSeq, add_mem_koetheDual x.mem_koetheDual y.mem_koetheDual⟩
  neg x := ⟨-x.toSeq, by simpa only [neg_one_smul] using smul_mem_koetheDual (-1 : 𝕜) x.2⟩
  sub x y := ⟨x.toSeq - y.toSeq, by
    rw [sub_eq_add_neg]; exact add_mem_koetheDual x.2
      (by simpa only [neg_one_smul] using smul_mem_koetheDual (-1 : 𝕜) y.2)⟩
  nsmul n x := ⟨n • x.toSeq, by
    simpa only [← Nat.cast_smul_eq_nsmul 𝕜 n x.toSeq] using smul_mem_koetheDual (n : 𝕜) x.2⟩
  zsmul n x := ⟨n • x.toSeq, by
    simpa only [← Int.cast_smul_eq_zsmul 𝕜 n x.toSeq] using smul_mem_koetheDual (n : 𝕜) x.2⟩
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n x := ext (succ_nsmul x.toSeq n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (((n + 1 : ℕ) : ℤ) • x.toSeq) = (n : ℤ) • x.toSeq + x.toSeq
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.toSeq) = -((n.succ : ℤ) • x.toSeq); rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- `Module 𝕜` instance on `KoetheDualSpace ι`. -/
instance instModule : Module 𝕜 (KoetheDualSpace ι) where
  smul c x := ⟨c • x.toSeq, smul_mem_koetheDual c x.mem_koetheDual⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul x := ext (zero_smul 𝕜 x.toSeq)

@[simp] theorem toSeq_zero : (0 : KoetheDualSpace ι).toSeq = 0 := (rfl)

@[simp] theorem toSeq_add (x y : KoetheDualSpace ι) : (x + y).toSeq = x.toSeq + y.toSeq := (rfl)

@[simp] theorem toSeq_neg (x : KoetheDualSpace ι) : (-x).toSeq = -x.toSeq := (rfl)

@[simp] theorem toSeq_sub (x y : KoetheDualSpace ι) : (x - y).toSeq = x.toSeq - y.toSeq := (rfl)

@[simp] theorem toSeq_smul (c : 𝕜) (x : KoetheDualSpace ι) :
    (c • x).toSeq = c • x.toSeq := (rfl)

/-- `Norm` instance on `KoetheDualSpace ι` given by `‖x‖ = koetheDualNorm ι x.toSeq`. -/
noncomputable instance instNorm : Norm (KoetheDualSpace ι) := ⟨fun x ↦ koetheDualNorm ι x.toSeq⟩

/-- Definitional unfolding of the norm on `KoetheDualSpace ι`. -/
theorem norm_def (x : KoetheDualSpace ι) : ‖x‖ = koetheDualNorm ι x.toSeq := (rfl)

end AlgebraAndNorm

private theorem tendsto_finset_sum' {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ℕ) (f : ℕ → α → M) (g : ℕ → M)
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun n ↦ ∑ k ∈ s, f k n) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

section NormedAndComplete

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : E →ₗ[𝕜] (ℕ → 𝕜)}

/-- `NormedSpace.Core` witness for `KoetheDualSpace ι`. -/
theorem normedSpaceCore [CompleteSpace E] (hBK : IsBKSpace ι) (hSpan : HasFinSpanSeq ι) :
    NormedSpace.Core 𝕜 (KoetheDualSpace ι) where
  norm_nonneg x := koetheDualNorm_nonneg ι x.toSeq
  norm_smul c x := koetheDualNorm_smul ι c x.toSeq
  norm_triangle x y := koetheDualNorm_add_le hBK x.mem_koetheDual y.mem_koetheDual
  norm_eq_zero_iff x := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by
      subst hx; rw [norm_def, toSeq_zero]
      exact le_antisymm (koetheDualNorm_le_of_forall fun _ _ ↦ by simp)
        (koetheDualNorm_nonneg ι 0)⟩
    ext n; have hle := norm_apply_mul_le_koetheDualNorm hBK hSpan x.mem_koetheDual n
    rw [norm_def] at hx; rw [hx] at hle
    exact norm_eq_zero.1 (le_antisymm
      (nonpos_of_mul_nonpos_left hle (inv_pos.2 (hSpan.norm_unitVec_pos n))) (norm_nonneg _))

/-- `NormedAddCommGroup` instance on `KoetheDualSpace ι` when `(E, ι)` is a Banach BK-space
containing the finite sequences (`HasFinSpanSeq ι`). -/
noncomputable instance instNormedAddCommGroup [CompleteSpace E] [Fact (IsBKSpace ι)]
    [Fact (HasFinSpanSeq ι)] : NormedAddCommGroup (KoetheDualSpace ι) :=
  NormedAddCommGroup.ofCore (normedSpaceCore Fact.out Fact.out)

/-- `NormedSpace 𝕜` instance on `KoetheDualSpace ι`. -/
noncomputable instance instNormedSpace [CompleteSpace E] [Fact (IsBKSpace ι)]
    [Fact (HasFinSpanSeq ι)] : NormedSpace 𝕜 (KoetheDualSpace ι) :=
  NormedSpace.ofCore (normedSpaceCore Fact.out Fact.out)

/-- Explicit `NormedAddCommGroup` constructor for `KoetheDualSpace ι`. -/
@[instance_reducible] noncomputable def normedAddCommGroup [CompleteSpace E] (hBK : IsBKSpace ι)
    (hSpan : HasFinSpanSeq ι) : NormedAddCommGroup (KoetheDualSpace ι) :=
  NormedAddCommGroup.ofCore (normedSpaceCore hBK hSpan)

/-- Explicit `NormedSpace 𝕜` constructor for `KoetheDualSpace ι`. -/
@[instance_reducible] noncomputable def normedSpace [CompleteSpace E] (hBK : IsBKSpace ι)
    (hSpan : HasFinSpanSeq ι) :
    @NormedSpace 𝕜 (KoetheDualSpace ι) _ (normedAddCommGroup hBK hSpan).toSeminormedAddCommGroup :=
  @NormedSpace.ofCore 𝕜 (KoetheDualSpace ι) _
    (normedAddCommGroup hBK hSpan).toSeminormedAddCommGroup instModule (normedSpaceCore hBK hSpan)

/-- `CompleteSpace` instance on `KoetheDualSpace ι` when `(E, ι)` is a Banach BK-space with
`HasFinSpanSeq ι`. -/
noncomputable instance instCompleteSpace [CompleteSpace E]
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] :
    CompleteSpace (KoetheDualSpace ι) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  have hcoord_cauchy (k : ℕ) : CauchySeq fun n ↦ (u n).toSeq k := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hpos : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / ‖hSpan.unitVec k‖) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hdist : ‖u m - u n‖ < ε / ‖hSpan.unitVec k‖ := by
      simpa only [dist_eq_norm] using hN m hm n hn
    exact (norm_apply_le_koetheDualNorm_mul hBK hSpan (u m - u n).mem_koetheDual k).trans_lt
      ((mul_lt_mul_of_pos_right hdist hpos).trans_eq (div_mul_cancel₀ ε hpos.ne'))
  choose β hβ_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range
  have hβ_mem : β ∈ koetheDual (Set.range ι) := by
    refine mem_koetheDual_iff.2 ?_; rintro _ ⟨x, rfl⟩
    refine summable_of_sum_range_le (c := ‖x‖ * M)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun N ↦ ?_
    have ht := tendsto_finset_sum' (Finset.range N) (fun k n ↦ ‖ι x k‖ * ‖(u n).toSeq k‖)
      (fun k ↦ ‖ι x k‖ * ‖β k‖) fun k _ ↦ tendsto_const_nhds.mul (hβ_lim k).norm
    refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    exact ((mem_koetheDual_iff.1 (u n).mem_koetheDual (ι x) ⟨x, rfl⟩).sum_le_tsum
      (Finset.range N) fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      ((sum_norm_mul_le_norm_mul_koetheDualNorm hBK (u n).mem_koetheDual x).trans
        (mul_le_mul_of_nonneg_left (hM (u n) ⟨n, rfl⟩) (norm_nonneg x)))
  let b : KoetheDualSpace ι := ⟨β, hβ_mem⟩
  refine ⟨b, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨K, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_def]
  refine (koetheDualNorm_le_of_forall fun x hx ↦ ?_).trans_lt (half_lt_self hε)
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  refine le_of_tendsto
    (mem_koetheDual_iff.1 (u m - b).mem_koetheDual (ι x) ⟨x, rfl⟩).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  have ht := tendsto_finset_sum' (Finset.range N) (fun k n ↦ ‖ι x k‖ * ‖(u m - u n).toSeq k‖)
    (fun k ↦ ‖ι x k‖ * ‖(u m - b).toSeq k‖) fun k _ ↦
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (hβ_lim k)).norm
  refine le_of_tendsto ht ?_; filter_upwards [eventually_ge_atTop K] with n hn
  have hdist : ‖u m - u n‖ ≤ ε / 2 := by simpa only [dist_eq_norm] using (hK m hm n hn).le
  exact ((mem_koetheDual_iff.1 (u m - u n).mem_koetheDual (ι x) ⟨x, rfl⟩).sum_le_tsum
    (Finset.range N) fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    ((sum_norm_mul_le_norm_mul_koetheDualNorm hBK (u m - u n).mem_koetheDual x).trans
      ((mul_le_mul hx1 hdist (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))

end NormedAndComplete

end KoetheDualSpace

section KoetheDualSpaceProperties

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Canonical linear embedding of `KoetheDualSpace ι` into `ℕ → 𝕜`. -/
def koetheDualToSeqLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : KoetheDualSpace ι →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x := x.toSeq; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Applying `koetheDualToSeqLM ι` returns `x.toSeq`. -/
@[simp] theorem koetheDualToSeqLM_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (x : KoetheDualSpace ι) (n : ℕ) :
    koetheDualToSeqLM ι x n = x.toSeq n := (rfl)

/-- `koetheDualToSeqLM ι` is injective. -/
theorem koetheDualToSeqLM_injective (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    Function.Injective (koetheDualToSeqLM ι) := fun _ _ h ↦ KoetheDualSpace.ext h

/-- The range of `koetheDualToSeqLM ι` is `koetheDual (Set.range ι)`. -/
@[simp] theorem range_koetheDualToSeqLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    Set.range (koetheDualToSeqLM ι) = koetheDual (Set.range ι) := by
  ext β; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mem_koetheDual, fun hβ ↦ ⟨⟨β, hβ⟩, rfl⟩⟩

/-- `KoetheDualSpace ι` contains all standard unit coordinate sequences (`HasFinSpanSeq`). -/
theorem hasFinSpanSeq_koetheDualSpace (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    HasFinSpanSeq (koetheDualToSeqLM ι) := fun n ↦ by
  rw [range_koetheDualToSeqLM]; exact unitSeq_mem_koetheDual (Set.range ι) n

/-- `KoetheDualSpace ι` is always a normal sequence space. -/
theorem isNormalSeqSpace_koetheDualSpace (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    IsNormalSeqSpace (koetheDualToSeqLM ι) := by
  intro α β hα hβα; rw [range_koetheDualToSeqLM] at hα ⊢; exact koetheDual_normal hα hβα

/-- `KoetheDualSpace ι` is a BK-space whenever `(E, ι)` is a Banach BK-space with
`HasFinSpanSeq ι`. -/
theorem isBKSpace_koetheDualSpace [CompleteSpace E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] :
    IsBKSpace (koetheDualToSeqLM ι) where
  injective := koetheDualToSeqLM_injective ι
  continuous_coord k := by
    have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
    let f : KoetheDualSpace ι →ₗ[𝕜] 𝕜 :=
      { toFun x := x.toSeq k, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    exact (f.mkContinuous ‖hSpan.unitVec k‖ fun x ↦ by
      rw [mul_comm]; exact norm_apply_le_koetheDualNorm_mul hBK hSpan x.mem_koetheDual k).continuous

/-- `KoetheDualSpace ι` has a monotone sequence norm whenever `(E, ι)` is a Banach BK-space. -/
theorem isMonotoneSeqNorm_koetheDualSpace [CompleteSpace E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : IsBKSpace ι) : IsMonotoneSeqNorm (koetheDualToSeqLM ι) := by
  intro (x : KoetheDualSpace ι) (y : KoetheDualSpace ι) hxy
  rw [KoetheDualSpace.norm_def, KoetheDualSpace.norm_def]
  refine koetheDualNorm_le_of_forall fun z hz ↦ ?_
  exact ((mem_koetheDual_iff.1 x.mem_koetheDual (ι z) ⟨z, rfl⟩).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (hxy n) (norm_nonneg _))
    (mem_koetheDual_iff.1 y.mem_koetheDual (ι z) ⟨z, rfl⟩)).trans
    (le_csSup (bddAbove_koetheDualNorm hBK y.mem_koetheDual) ⟨z, hz, rfl⟩)

/-- If `(E, ι)` has a $K$-symmetric norm, then so does `KoetheDualSpace ι`. -/
theorem isKSymmetricSeqNorm_koetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hSym : IsKSymmetricSeqNorm ι) : IsKSymmetricSeqNorm (koetheDualToSeqLM ι) := by
  intro (x : KoetheDualSpace ι) π
  refine ⟨⟨x.toSeq ∘ π, koetheDual_symmetric
    (fun σ _ hα ↦ hSym.isSymmetricSeqSpace σ hα) π x.mem_koetheDual⟩, rfl, ?_⟩
  rw [KoetheDualSpace.norm_def, KoetheDualSpace.norm_def]
  have hset : { r : ℝ | ∃ z ∈ Metric.closedBall (0 : E) 1,
      (∑' n, ‖ι z n‖ * ‖(x.toSeq ∘ π) n‖) = r } =
      { r : ℝ | ∃ w ∈ Metric.closedBall (0 : E) 1,
        (∑' n, ‖ι w n‖ * ‖x.toSeq n‖) = r } := by
    ext r; simp only [Set.mem_ofPred_eq, Function.comp_apply]; constructor
    · rintro ⟨z, hz, rfl⟩; obtain ⟨w, hw_eq, hw_norm⟩ := hSym z π.symm
      exact ⟨w, by simpa only [Metric.mem_closedBall, dist_zero_right, hw_norm] using hz,
        (Equiv.tsum_eq π _).symm.trans (tsum_congr fun n ↦ by
          simp only [hw_eq, Function.comp_apply, Equiv.symm_apply_apply])⟩
    · rintro ⟨w, hw, rfl⟩; obtain ⟨z, hz_eq, hz_norm⟩ := hSym w π
      exact ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right, hz_norm] using hw,
        (Equiv.tsum_eq π.symm _).symm.trans (tsum_congr fun n ↦ by
          simp only [hz_eq, Function.comp_apply, Equiv.apply_symm_apply])⟩
  rw [koetheDualNorm_def, koetheDualNorm_def, hset]

private theorem tsum_norm_mul_prefix {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (hSpan : HasFinSpanSeq ι) (α β : ℕ → 𝕜) (N : ℕ) :
    (∑' n, ‖ι (∑ k ∈ Finset.range N, α k • hSpan.unitVec k) n‖ * ‖β n‖) =
      ∑ n ∈ Finset.range N, ‖α n‖ * ‖β n‖ := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.mem_range] at hn; simp [
      hSpan.apply_sum_unitVec, hn]
  · intro n hn; rw [Finset.mem_range] at hn; simp [hSpan.apply_sum_unitVec, hn]

/-- **Sequential Fatou / truncation completeness of `koetheDual`**: if all finite prefixes of
`β : ℕ → 𝕜` have Köthe dual norm at most `M`, then `β ∈ koetheDual (Set.range ι)` and
`koetheDualNorm ι β ≤ M`. -/
theorem mem_koetheDual_and_norm_le_of_trunc [CompleteSpace E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : IsBKSpace ι) {β : ℕ → 𝕜} {M : ℝ}
    (hM : ∀ N : ℕ, koetheDualNorm ι (fun n ↦ if n < N then β n else 0) ≤ M) :
    β ∈ koetheDual (Set.range ι) ∧ koetheDualNorm ι β ≤ M := by
  have hβN_mem (N : ℕ) : (fun n ↦ if n < N then β n else 0) ∈ koetheDual (Set.range ι) :=
    mem_koetheDual_iff.2 fun _ _ ↦ summable_of_ne_finset_zero (s := Finset.range N)
      fun n hn ↦ by rw [Finset.mem_range] at hn; simp [hn]
  have hprefix_le (x : E) (N : ℕ) :
      ∑ n ∈ Finset.range N, ‖ι x n‖ * ‖β n‖ ≤
        ‖x‖ * koetheDualNorm ι (fun n ↦ if n < N then β n else 0) := by
    have htsum : (∑' n, ‖ι x n‖ * ‖if n < N then β n else 0‖) =
        ∑ n ∈ Finset.range N, ‖ι x n‖ * ‖β n‖ := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.mem_range] at hn; simp [hn]
      · intro n hn; rw [Finset.mem_range] at hn; simp [hn]
    rw [← htsum]; exact sum_norm_mul_le_norm_mul_koetheDualNorm hBK (hβN_mem N) x
  have hβ : β ∈ koetheDual (Set.range ι) := by
    refine mem_koetheDual_iff.2 ?_; rintro _ ⟨x, rfl⟩
    exact summable_of_sum_range_le (c := ‖x‖ * M)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun N ↦ (hprefix_le x N).trans (mul_le_mul_of_nonneg_left (hM N) (norm_nonneg x))
  refine ⟨hβ, koetheDualNorm_le_of_forall fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  refine le_of_tendsto (mem_koetheDual_iff.1 hβ (ι x) ⟨x, rfl⟩).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  exact (hprefix_le x N).trans <|
    (mul_le_mul hx1 (hM N) (koetheDualNorm_nonneg ι _) zero_le_one).trans_eq (one_mul M)

/-- `KoetheDualSpace ι` has the Fatou sequence property whenever `(E, ι)` is a Banach BK-space
with `HasFinSpanSeq ι`. -/
theorem hasFatouSeqProperty_koetheDualSpace [CompleteSpace E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] :
    HasFatouSeqProperty (koetheDualToSeqLM ι) := by
  have hBK : IsBKSpace ι := Fact.out
  refine hasFatouSeqProperty_of_bddAbove (hasFinSpanSeq_koetheDualSpace ι) fun α ⟨M, hM⟩ ↦ ?_
  obtain ⟨hα, _⟩ := mem_koetheDual_and_norm_le_of_trunc hBK fun N ↦ by
    let s : KoetheDualSpace ι :=
      ∑ k ∈ Finset.range N, α k • (hasFinSpanSeq_koetheDualSpace ι).unitVec k
    have hs_eq : s.toSeq = fun n ↦ if n < N then α n else 0 :=
      funext fun n ↦ (hasFinSpanSeq_koetheDualSpace ι).apply_sum_unitVec α N n
    rw [← hs_eq, ← KoetheDualSpace.norm_def s]; exact hM ⟨N, rfl⟩
  rw [range_koetheDualToSeqLM]; exact hα

instance instFactIsBKSpaceKoetheDualSpace [CompleteSpace E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] :
    Fact (IsBKSpace (koetheDualToSeqLM ι)) := ⟨isBKSpace_koetheDualSpace⟩

instance instFactHasFinSpanSeqKoetheDualSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)} :
    Fact (HasFinSpanSeq (koetheDualToSeqLM ι)) := ⟨hasFinSpanSeq_koetheDualSpace ι⟩

end KoetheDualSpaceProperties

section KoethePerfectSec

variable {𝕜 E : Type*} [Semiring 𝕜] [Norm 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- A sequence space `(E, ι)` is **Köthe perfect** if `koetheDual (koetheDual (Set.range ι)) =
Set.range ι`. -/
def IsKoethePerfect (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  koetheDual (koetheDual (Set.range ι)) = Set.range ι

/-- Definitional unfolding of `IsKoethePerfect`. -/
theorem isKoethePerfect_def (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    IsKoethePerfect ι ↔ koetheDual (koetheDual (Set.range ι)) = Set.range ι := Iff.rfl

/-- A sequence space `(E, ι)` is Köthe perfect iff `koetheDual (koetheDual (Set.range ι)) ⊆
Set.range ι`. -/
theorem isKoethePerfect_iff_subset (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    IsKoethePerfect ι ↔ koetheDual (koetheDual (Set.range ι)) ⊆ Set.range ι :=
  ⟨fun h ↦ h.subset, fun h ↦ le_antisymm h (subset_koetheDual_koetheDual _)⟩

end KoethePerfectSec

section PerfectAndBidual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Canonical linear embedding of `(E, ι)` into its Köthe bidual
`KoetheDualSpace (koetheDualToSeqLM ι)`. -/
def toKoetheBidualLM (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] :
    E →ₗ[𝕜] KoetheDualSpace (koetheDualToSeqLM ι) where
  toFun x := ⟨ι x, fun β hβ ↦ by
    obtain ⟨y, rfl⟩ := hβ
    simpa only [koetheDualToSeqLM_apply, mul_comm] using y.mem_koetheDual (ι x) ⟨x, rfl⟩⟩
  map_add' x y := by ext n; simp
  map_smul' c x := by ext n; simp

/-- Applying `toKoetheBidualLM ι` yields `ι x` as the underlying sequence. -/
@[simp] theorem toKoetheBidualLM_apply (ι : E →ₗ[𝕜] (ℕ → 𝕜))
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] (x : E) (n : ℕ) :
    (toKoetheBidualLM ι x).toSeq n = ι x n := (rfl)

/-- The bidual Köthe dual norm of `ι x` never exceeds `‖x‖`. -/
theorem koetheDualNorm_koetheDualToSeqLM_le {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] (x : E) :
    koetheDualNorm (koetheDualToSeqLM ι) (ι x) ≤ ‖x‖ := by
  have hBK : IsBKSpace ι := Fact.out
  refine koetheDualNorm_le_of_forall fun β hβ ↦ ?_
  have hβ1 : koetheDualNorm ι β.toSeq ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, KoetheDualSpace.norm_def] using hβ
  have hcomm : (∑' n, ‖koetheDualToSeqLM ι β n‖ * ‖ι x n‖) = ∑' n, ‖ι x n‖ * ‖β.toSeq n‖ :=
    tsum_congr fun _ ↦ mul_comm _ _
  rw [hcomm]
  exact (sum_norm_mul_le_norm_mul_koetheDualNorm hBK β.mem_koetheDual x).trans
    (mul_le_of_le_one_right (norm_nonneg x) hβ1)

/-- In a Köthe-perfect Banach BK-space with finite span, any sequence whose finite coordinate
sections are norm-bounded by `M` belongs to `Set.range ι`. -/
theorem IsKoethePerfect.mem_range_of_bddAbove_partialSum {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : IsBKSpace ι) (hSpan : HasFinSpanSeq ι) (hPerf : IsKoethePerfect ι)
    {α : ℕ → 𝕜} {M : ℝ}
    (hM : ∀ N : ℕ, ‖∑ k ∈ Finset.range N, α k • hSpan.unitVec k‖ ≤ M) :
    α ∈ Set.range ι := by
  rw [← hPerf, mem_koetheDual_iff]; intro β hβ
  refine summable_of_sum_range_le (c := M * koetheDualNorm ι β)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun N ↦ ?_
  have hcomm : ∑ n ∈ Finset.range N, ‖β n‖ * ‖α n‖ = ∑ n ∈ Finset.range N, ‖α n‖ * ‖β n‖ :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, ← tsum_norm_mul_prefix ι hSpan α β N]
  exact (sum_norm_mul_le_norm_mul_koetheDualNorm hBK hβ _).trans
    (mul_le_mul_of_nonneg_right (hM N) (koetheDualNorm_nonneg ι β))

/-- In a Banach BK-space with finite span, if the bidual Köthe dual norm dominates `‖x‖` for
all `x : E`, then any `y : E` with `ι y = α` and finite sections bounded by `M` has `‖y‖ ≤ M`. -/
theorem norm_le_of_bddAbove_partialSum {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)]
    (hIso : ∀ x : E, ‖x‖ ≤ koetheDualNorm (koetheDualToSeqLM ι) (ι x))
    {α : ℕ → 𝕜} {M : ℝ}
    (hM : ∀ N : ℕ, ‖∑ k ∈ Finset.range N, α k • (Fact.out : HasFinSpanSeq ι).unitVec k‖ ≤ M)
    {y : E} (hy : ι y = α) : ‖y‖ ≤ M := by
  have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (hIso y).trans ?_; rw [hy]; refine koetheDualNorm_le_of_forall fun β hβ ↦ ?_
  have hβ1 : koetheDualNorm ι β.toSeq ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, KoetheDualSpace.norm_def] using hβ
  have hsum : Summable fun n ↦ ‖koetheDualToSeqLM ι β n‖ * ‖α n‖ := by
    simpa only [koetheDualToSeqLM_apply, ← hy, mul_comm] using
      mem_koetheDual_iff.1 β.mem_koetheDual (ι y) ⟨y, rfl⟩
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hcomm : ∑ n ∈ Finset.range N, ‖koetheDualToSeqLM ι β n‖ * ‖α n‖ =
      ∑ n ∈ Finset.range N, ‖α n‖ * ‖β.toSeq n‖ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, ← tsum_norm_mul_prefix ι hSpan α β.toSeq N]
  exact (sum_norm_mul_le_norm_mul_koetheDualNorm hBK β.mem_koetheDual _).trans <|
    (mul_le_mul (hM N) hβ1 (koetheDualNorm_nonneg ι β.toSeq) hM0).trans_eq (mul_one M)

/-- Canonical topological linear isomorphism `E ≃L[𝕜] KoetheDualSpace (koetheDualToSeqLM ι)` for
a Köthe-perfect Banach BK-space with `HasFinSpanSeq ι`, via the Bounded Inverse Theorem. -/
noncomputable def koetheBidualEquiv {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] (hPerf : IsKoethePerfect ι) :
    E ≃L[𝕜] KoetheDualSpace (koetheDualToSeqLM ι) := by
  have hBK : IsBKSpace ι := Fact.out
  refine (LinearEquiv.ofBijective (toKoetheBidualLM ι)
    ⟨fun x y hxy ↦ hBK.injective (funext fun n ↦
      congrArg (fun w : KoetheDualSpace (koetheDualToSeqLM ι) ↦ w.toSeq n) hxy),
     fun z ↦ ?_⟩).toContinuousLinearEquivOfContinuous
    (((toKoetheBidualLM ι).mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact koetheDualNorm_koetheDualToSeqLM_le x).continuous)
  have hz : z.toSeq ∈ Set.range ι := by
    rw [← hPerf]; simpa only [range_koetheDualToSeqLM] using z.mem_koetheDual
  obtain ⟨x, hx⟩ := hz; exact ⟨x, KoetheDualSpace.ext hx⟩

@[simp] theorem koetheBidualEquiv_apply {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] (hPerf : IsKoethePerfect ι)
    (x : E) (n : ℕ) : (koetheBidualEquiv hPerf x).toSeq n = ι x n := (rfl)

/-- **Norm equivalence between `(E, ι)` and its Köthe bidual**: in any Köthe-perfect Banach
BK-space with finite span, there exists `c > 0` such that
`c * ‖x‖ ≤ koetheDualNorm (koetheDualToSeqLM ι) (ι x) ≤ ‖x‖` for all `x : E`. -/
theorem exists_pos_mul_norm_le_koetheDualNorm_bidual {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)] (hPerf : IsKoethePerfect ι) :
    ∃ c > 0, ∀ x : E,
      c * ‖x‖ ≤ koetheDualNorm (koetheDualToSeqLM ι) (ι x) ∧
        koetheDualNorm (koetheDualToSeqLM ι) (ι x) ≤ ‖x‖ := by
  let e := koetheBidualEquiv hPerf
  let C : ℝ := max ‖(e.symm : KoetheDualSpace (koetheDualToSeqLM ι) →L[𝕜] E)‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨C⁻¹, inv_pos.2 hC, fun x ↦ ⟨?_, koetheDualNorm_koetheDualToSeqLM_le x⟩⟩
  rw [inv_mul_le_iff₀ hC]
  calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : KoetheDualSpace (koetheDualToSeqLM ι) →L[𝕜] E)‖ * ‖e x‖ :=
        (e.symm : KoetheDualSpace (koetheDualToSeqLM ι) →L[𝕜] E).le_opNorm (e x)
    _ ≤ C * ‖e x‖ := mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
    _ = C * koetheDualNorm (koetheDualToSeqLM ι) (ι x) := by rw [KoetheDualSpace.norm_def]; congr 2

end PerfectAndBidual

/-! ### Section 3: Canonical `ℓ^p` and `c₀` instances, and Phillips's Lemma -/

section CanonicalLpAndC0

variable (𝕜 : Type*) [RCLike 𝕜]

/-- `lp (fun _ : ℕ ↦ 𝕜) p` is a normal sequence space under `lpToSeqLM 𝕜 p`. -/
theorem isNormalSeqSpace_lp (p : ℝ≥0∞) : IsNormalSeqSpace (lpToSeqLM 𝕜 p) := by
  rintro α β ⟨x, rfl⟩ hβα; simp only [lpToSeqLM_apply] at hβα
  have hx : Memℓp (x : ℕ → 𝕜) p := lp.memℓp x
  refine ⟨⟨β, ?_⟩, by ext n; simp⟩
  rcases p.trichotomy with rfl | rfl | hp
  · exact memℓp_zero (hx.finite_dsupport.subset fun n hn h0 ↦ hn
      (norm_eq_zero.1 (le_antisymm (by simpa [h0] using hβα n) (norm_nonneg _))))
  · obtain ⟨M, hM⟩ := hx.bddAbove
    exact memℓp_infty ⟨M, fun _ ⟨n, hn⟩ ↦ hn ▸ (hβα n).trans (hM ⟨n, rfl⟩)⟩
  · exact memℓp_gen ((hx.summable hp).of_nonneg_of_le (fun _ ↦ by positivity)
      fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (hβα n) hp.le)

/-- `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) has a monotone sequence norm. -/
theorem isMonotoneSeqNorm_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsMonotoneSeqNorm (lpToSeqLM 𝕜 p) := by
  intro x y hxy; simp only [lpToSeqLM_apply] at hxy
  exact lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hxy

/-- `lp (fun _ : ℕ ↦ 𝕜) p` has a $K$-symmetric sequence norm. -/
theorem isKSymmetricSeqNorm_lp (p : ℝ≥0∞) : IsKSymmetricSeqNorm (lpToSeqLM 𝕜 p) := by
  intro x π
  have hxπ : Memℓp (x ∘ π) p := by
    simpa only [Set.indicator_univ] using
      (lp.memℓp x).indicator_comp (g := π) (Set.injOn_univ.2 π.injective)
  refine ⟨⟨x ∘ π, hxπ⟩, by ext n; simp, ?_⟩
  exact le_antisymm
    (lp.norm_le_of_forall_eq_indicator_comp (Set.injOn_univ.2 π.injective) fun _ ↦ by simp)
    (lp.norm_le_of_forall_eq_indicator_comp (Set.injOn_univ.2 π.symm.injective)
      fun _ ↦ by simp)

/-- `lp (fun _ : ℕ ↦ 𝕜) p` contains all unit coordinate sequences (`HasFinSpanSeq`). -/
theorem hasFinSpanSeq_lp (p : ℝ≥0∞) : HasFinSpanSeq (lpToSeqLM 𝕜 p) := fun n ↦
  ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) p n 1, by
    ext k; simp [lp.single_apply, Pi.single_apply, unitSeq_apply]⟩

/-- The Köthe $\alpha$-dual of `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) is `lp (fun _ : ℕ ↦ 𝕜) q` for
the Hölder conjugate exponent `q`. -/
theorem koetheDual_range_lpToSeqLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] :
    koetheDual (Set.range (lpToSeqLM 𝕜 p)) = Set.range (lpToSeqLM 𝕜 q) := by
  ext β; rw [mem_koetheDual_iff]
  constructor
  · intro hβ
    rcases eq_or_ne p ∞ with rfl | hp
    · obtain rfl : q = 1 := by
        have h := ‹∞.HolderConjugate q›.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, zero_add] at h; simpa using congrArg (·⁻¹) h
      have h1 : Summable fun n ↦ ‖β n‖ := by
        have h := hβ (lpToSeqLM 𝕜 ∞ (cConstOne 𝕜).1) ⟨(cConstOne 𝕜).1, rfl⟩
        simpa only [lpToSeqLM_apply, cConstOne_apply, norm_one, one_mul] using h
      exact ⟨⟨β, memℓp_gen (by simpa using h1)⟩, by ext n; simp⟩
    · have hβ_beta : β ∈ betaDual (Set.range (lpToSeqLM 𝕜 p)) :=
        mem_betaDual_iff.2 fun α hα ↦ (memL1Seq_def _).2
          (by simpa only [norm_mul, mul_comm] using hβ α hα) |>.memCSSeq
      let Λ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := betaDualCLM (isBKSpace_lp 𝕜 p) hβ_beta
      refine ⟨(lp.dualEquiv 𝕜 ℕ q p hp).symm Λ, funext fun n ↦ ?_⟩
      rw [lpToSeqLM_apply, lp.dualEquiv_symm_apply]; simp only [Λ, betaDualCLM_apply]
      have hsingle : (fun k ↦ β k * lpToSeqLM 𝕜 p (lp.single (E := fun _ : ℕ ↦ 𝕜) p n 1) k) =
          fun k ↦ β k * unitSeq n k := by ext k; simp [lp.single_apply, unitSeq_def]
      rw [hsingle, seriesLim_mul_unitSeq]
  · rintro ⟨b, rfl⟩ _ ⟨x, rfl⟩
    have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by simp
    have hmem : Memℓp (fun n ↦ ‖x n‖ * ‖b n‖) 1 := by
      simpa only [ContinuousLinearMap.mul_apply'] using
        (lp.memℓp x).norm.holder 1 (lp.memℓp b).norm
          (fun _ : ℕ ↦ ContinuousLinearMap.mul ℝ ℝ) (fun _ ↦ hmul)
    simpa only [lpToSeqLM_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.toReal_one, Real.rpow_one] using (memℓp_gen_iff zero_lt_one).1 hmem

/-- `lp (fun _ : ℕ ↦ 𝕜) p` is a Köthe-perfect sequence space for every `1 ≤ p ≤ ∞`. -/
theorem isKoethePerfect_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsKoethePerfect (lpToSeqLM 𝕜 p) := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  rw [isKoethePerfect_def, koetheDual_range_lpToSeqLM 𝕜 p q, koetheDual_range_lpToSeqLM 𝕜 q p]

/-- `lp (fun _ : ℕ ↦ 𝕜) p` has the isometric Fatou sequence property for every `1 ≤ p < ∞`. -/
theorem hasIsometricFatouSeqProperty_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    HasIsometricFatouSeqProperty (lpToSeqLM 𝕜 p) := by
  have hSpan : HasFinSpanSeq (lpToSeqLM 𝕜 p) := hasFinSpanSeq_lp 𝕜 p
  refine ⟨hasFatouSeqProperty_of_bddAbove hSpan fun α hbdd ↦ ?_, fun hSpan' x ↦
    ((isAKSpace_lp 𝕜 p hp).tendsto_section x hSpan'.unitVec hSpan'.apply_unitVec).norm⟩
  have hbc := lp.isBoundedlyComplete_toSchauderBasis_unconditionalBasis (𝕜 := 𝕜) (p := p) hp
  rw [SchauderBasis.isBoundedlyComplete_iff] at hbc
  obtain ⟨x, hx⟩ := hbc α (hbdd.imp fun M hM _ ⟨N, hN⟩ ↦ hN ▸ by
    have heq : (∑ k ∈ Finset.range N, α k •
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis k) =
        ∑ k ∈ Finset.range N, α k • hSpan.unitVec k :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (α k • ·) (lpToSeqLM_injective 𝕜 p (by
        ext m
        have h1 : lpToSeqLM 𝕜 p ((lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
          hp).toSchauderBasis k) m = Pi.single (M := fun _ ↦ 𝕜) k (1 : 𝕜) m := by
            simp [lp.single_apply]
        have h2 : lpToSeqLM 𝕜 p (hSpan.unitVec k) m = unitSeq k m := by rw [hSpan.apply_unitVec]
        rw [h1, h2]; by_cases hmk : m = k <;> simp [hmk]))
    dsimp only; rw [heq]; exact hM ⟨N, rfl⟩)
  exact ⟨x, funext fun k ↦ by simpa using hx k⟩

/-- `C₀(ℕ, 𝕜)` (`c₀`) is a normal sequence space under `c0ToSeqLM 𝕜`. -/
theorem isNormalSeqSpace_c0 : IsNormalSeqSpace (c0ToSeqLM 𝕜) := by
  intro α β hα hβα; rw [range_c0ToSeqLM, Set.mem_ofPred_eq, memC0Seq_def] at hα ⊢
  exact squeeze_zero_norm hβα (by simpa only [norm_zero] using hα.norm)

/-- `C₀(ℕ, 𝕜)` (`c₀`) has a monotone sequence norm under `c0ToSeqLM 𝕜`. -/
theorem isMonotoneSeqNorm_c0 : IsMonotoneSeqNorm (c0ToSeqLM 𝕜) := by
  intro x y hxy; simp only [c0ToSeqLM_apply] at hxy
  exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg y)).2 fun n ↦
    (hxy n).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm y n)

/-- `C₀(ℕ, 𝕜)` (`c₀`) has a $K$-symmetric sequence norm under `c0ToSeqLM 𝕜`. -/
theorem isKSymmetricSeqNorm_c0 : IsKSymmetricSeqNorm (c0ToSeqLM 𝕜) := by
  intro x π
  let y : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.mkOfDiscrete (x ∘ π)
    (x.tendsto_cofinite.comp π.injective.tendsto_cofinite)
  refine ⟨y, by ext n; simp [y], ?_⟩
  rw [← supSeqNorm_coe_zeroAtInfty, ← supSeqNorm_coe_zeroAtInfty, supSeqNorm_def, supSeqNorm_def]
  have hrange : (Set.range fun k ↦ ‖(y : ℕ → 𝕜) k‖) = Set.range fun k ↦ ‖(x : ℕ → 𝕜) k‖ := by
    ext r; simp only [Set.mem_range, y, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
      Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simp [hk]⟩⟩
  rw [hrange]

/-- `C₀(ℕ, 𝕜)` (`c₀`) contains all unit coordinate sequences (`HasFinSpanSeq`). -/
theorem hasFinSpanSeq_c0 : HasFinSpanSeq (c0ToSeqLM 𝕜) := (isAKSpace_c0 𝕜).hasFinSpanSeq

/-- The Köthe $\alpha$-dual of `C₀(ℕ, 𝕜)` is `lp (fun _ : ℕ ↦ 𝕜) 1`. -/
theorem koetheDual_range_c0ToSeqLM :
    koetheDual (Set.range (c0ToSeqLM 𝕜)) = Set.range (lpToSeqLM 𝕜 1) := by
  ext β; rw [mem_koetheDual_iff]
  constructor
  · intro hβ
    have hβ_beta : β ∈ betaDual (Set.range (c0ToSeqLM 𝕜)) :=
      mem_betaDual_iff.2 fun α hα ↦ (memL1Seq_def _).2
        (by simpa only [norm_mul, mul_comm] using hβ α hα) |>.memCSSeq
    let Λ : StrongDual 𝕜 C₀(ℕ, 𝕜) := betaDualCLM (isBKSpace_c0 𝕜) hβ_beta
    refine ⟨(ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ, funext fun n ↦ ?_⟩
    rw [lpToSeqLM_apply, ZeroAtInftyContinuousMap.dualEquiv_symm_apply]
    simp only [Λ, betaDualCLM_apply]
    have hsingle : (fun k ↦ β k * c0ToSeqLM 𝕜 (ZeroAtInftyContinuousMap.single n (1 : 𝕜)) k) =
        fun k ↦ β k * unitSeq n k := by
      ext k; simp only [c0ToSeqLM_apply, ZeroAtInftyContinuousMap.single_apply, unitSeq_def,
        Pi.single_apply]
    rw [hsingle, seriesLim_mul_unitSeq]
  · rintro ⟨b, rfl⟩ α hα
    rw [range_c0ToSeqLM, Set.mem_ofPred_eq] at hα
    obtain ⟨M, hM⟩ := (memLInftySeq_def _).1 hα.memConvergentSeq.memLInftySeq
    have hb : Summable fun n ↦ ‖b n‖ := by simpa using (memℓp_gen_iff zero_lt_one).1 (lp.memℓp b)
    exact (hb.mul_left M).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ by
        simpa only [lpToSeqLM_apply] using mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (norm_nonneg _))

/-- `C₀(ℕ, 𝕜)` is not a Köthe-perfect sequence space (`c₀^{××} = ℓ_∞ ≠ c₀`). -/
theorem not_isKoethePerfect_c0 : ¬ IsKoethePerfect (c0ToSeqLM 𝕜) := by
  intro hperf
  have hbidual : koetheDual (koetheDual (Set.range (c0ToSeqLM 𝕜))) =
      Set.range (lpToSeqLM 𝕜 ∞) := by
    rw [koetheDual_range_c0ToSeqLM 𝕜]; exact koetheDual_range_lpToSeqLM 𝕜 1 ∞
  rw [isKoethePerfect_def, hbidual, range_lpToSeqLM_infty, range_c0ToSeqLM] at hperf
  have hmem : (constOneSeq : ℕ → 𝕜) ∈ {x | MemLInftySeq x} := memLInftySeq_constOneSeq
  rw [hperf] at hmem; exact not_memC0Seq_constOneSeq hmem

/-! #### Phillips's Lemma -/

private noncomputable def indicatorLpInfty (A : Set ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ := by
  classical exact ⟨fun n ↦ if n ∈ A then (1 : ℝ) else 0,
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

private theorem indicatorLpInfty_apply (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    indicatorLpInfty A n = if n ∈ A then 1 else 0 := by
  classical dsimp only [indicatorLpInfty]; split_ifs <;> simp_all

private theorem indicatorLpInfty_singleton (n : ℕ) :
    indicatorLpInfty ({n} : Set ℕ) = lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1 := by
  ext k; rw [indicatorLpInfty_apply, lp.single_apply, Pi.single_apply]
  by_cases hkn : k = n <;> simp [hkn]

private theorem indicatorLpInfty_union {A B : Set ℕ} (hAB : Disjoint A B) :
    indicatorLpInfty (A ∪ B) = indicatorLpInfty A + indicatorLpInfty B := by
  classical ext n; simp only [indicatorLpInfty_apply, Set.mem_union, lp.coeFn_add, Pi.add_apply]
  by_cases hA : n ∈ A <;> by_cases hB : n ∈ B
  · exact (Set.disjoint_left.1 hAB hA hB).elim
  all_goals simp [hA, hB]

private theorem sum_abs_apply_indicatorLpInfty_le
    (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (s : Finset ℕ) (C : ℕ → Set ℕ)
    (hC : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (C p) (C q)) :
    ∑ p ∈ s, |Λ (indicatorLpInfty (C p))| ≤ ‖Λ‖ := by
  classical
  let σ : ℕ → ℝ := fun p ↦ if 0 ≤ Λ (indicatorLpInfty (C p)) then 1 else -1
  let z : lp (fun _ : ℕ ↦ ℝ) ∞ := ∑ p ∈ s, σ p • indicatorLpInfty (C p)
  have hz_norm : ‖z‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    simp only [z, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      indicatorLpInfty_apply]
    by_cases hk : ∃ p ∈ s, k ∈ C p
    · obtain ⟨p, hps, hkp⟩ := hk; rw [Finset.sum_eq_single p]
      · simp only [hkp, ↓reduceIte, mul_one, σ]; split_ifs <;> simp
      · intro q hqs hqp; simp [Set.disjoint_left.1 (hC p hps q hqs hqp.symm) hkp]
      · intro hp_not; exact (hp_not hps).elim
    · push Not at hk; rw [Finset.sum_eq_zero (fun p hp ↦ by simp [hk p hp]), norm_zero]
      exact zero_le_one
  have hΛz : Λ z = ∑ p ∈ s, |Λ (indicatorLpInfty (C p))| := by
    simp only [z, map_sum, map_smul, smul_eq_mul, σ]
    refine Finset.sum_congr rfl fun p _ ↦ by
      split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, lt_of_not_ge, h]
  exact hΛz ▸ (Real.le_norm_self _).trans ((Λ.le_opNorm z).trans <|
    (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg Λ)).trans_eq (mul_one _))

private theorem tendsto_abs_apply_single_zero
    (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    Tendsto (fun n ↦ |Λ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)|) atTop (𝓝 0) :=
  (summable_of_sum_le (c := ‖Λ‖) (fun _ ↦ abs_nonneg _) fun s ↦ by
    simp_rw [← indicatorLpInfty_singleton]
    exact sum_abs_apply_indicatorLpInfty_le Λ s (fun n ↦ {n})
      (fun _ _ _ _ hpq ↦ Set.disjoint_singleton.2 hpq)).tendsto_atTop_zero

private theorem list_mem_le_foldr_max {α : Type*} (l : List α) (f : α → ℕ) {q : α} (hq : q ∈ l) :
    f q < (l.map f).foldr max 0 + 1 := by
  suffices hle : f q ≤ (l.map f).foldr max 0 from Nat.lt_succ_of_le hle
  induction l with
  | nil => simp at hq
  | cons hd tl ih =>
    rcases List.mem_cons.1 hq with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem exists_c0_tail_bound (f : List (ℕ × ℕ)) (g : ℕ → C₀(ℕ, ℝ))
    (I₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ I₀, ∀ q ∈ f, ∀ i ≥ M, |(g q.1) i| < δ := by
  induction f with
  | nil => exact ⟨I₀, le_rfl, fun _ hq ↦ by simp at hq⟩
  | cons hd tl ih =>
    obtain ⟨M₁, hM₁_le, hM₁⟩ := ih
    have htend : Tendsto (fun i ↦ |(g hd.1) i|) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      simpa only [Real.norm_eq_abs, norm_zero] using (g hd.1).tendsto_cofinite.norm
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.1 htend δ hδ
    refine ⟨max M₁ M₂, hM₁_le.trans (le_max_left _ _), fun q hq i hi ↦ ?_⟩
    rcases List.mem_cons.1 hq with rfl | htl
    · simpa only [Real.dist_eq, sub_zero, abs_abs] using hM₂ i ((le_max_right M₁ M₂).trans hi)
    · exact hM₁ q htl i ((le_max_left M₁ M₂).trans hi)

private theorem exists_eval_tail_bound (S : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ))
    (N₀ M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N ≥ N₀, ∀ i < M, ∀ n ≥ N, |(S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)) i| < δ := by
  induction M with
  | zero => exact ⟨N₀, le_rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ M ih =>
    obtain ⟨N₁, hN₁_le, hN₁⟩ := ih
    let Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := (ZeroAtInftyContinuousMap.evalCLM ℝ M).comp S
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (tendsto_abs_apply_single_zero Λ) δ hδ
    refine ⟨max N₁ N₂, hN₁_le.trans (le_max_left _ _), fun i hi n hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact hN₁ i hi' n ((le_max_left N₁ N₂).trans hn)
    · simpa only [Λ, ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
        Real.dist_eq, sub_zero, abs_abs] using hN₂ n ((le_max_right N₁ N₂).trans hn)

private theorem exists_gliding_hump_of_not_tendsto
    (S : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hlarge : ∀ N : ℕ, ∃ n ≥ N, 3 * ε ≤ ‖S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)‖) :
    ∃ (n i : ℕ → ℕ), StrictMono n ∧ StrictMono i ∧
      (∀ k, 2 * ε < |(S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (n k) 1)) (i k)|) ∧
      (∀ j k, j ≠ k →
        |(S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (n j) 1)) (i k)| < ε / 2 ^ (max j k + 2)) := by
  classical
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun m ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m 1
  have hstep : ∀ prev : List (ℕ × ℕ), ∃ p : ℕ × ℕ,
      (∀ q ∈ prev, q.1 < p.1 ∧ q.2 < p.2) ∧ 2 * ε < |(S (e p.1)) p.2| ∧
      (∀ q ∈ prev, |(S (e q.1)) p.2| < ε / 2 ^ (prev.length + 2) ∧
        |(S (e p.1)) q.2| < ε / 2 ^ (prev.length + 2)) := by
    intro prev; let δ : ℝ := ε / 2 ^ (prev.length + 2); have hδ : 0 < δ := by positivity
    obtain ⟨M, hMI₀, hM⟩ := exists_c0_tail_bound prev (fun m ↦ S (e m))
      ((prev.map Prod.snd).foldr max 0 + 1) hδ
    obtain ⟨N, hNN₀, hN⟩ := exists_eval_tail_bound S ((prev.map Prod.fst).foldr max 0 + 1) M hδ
    obtain ⟨n_k, hn_kN, hn_norm⟩ := hlarge N
    obtain ⟨i_k, hi_k⟩ : ∃ i_k : ℕ, 2 * ε < |(S (e n_k)) i_k| := by
      by_contra hno; push Not at hno
      have hle : ‖S (e n_k)‖ ≤ 2 * ε := (ZeroAtInftyContinuousMap.norm_le (by positivity)).2
        fun i ↦ by simpa only [Real.norm_eq_abs] using hno i
      linarith
    have hMi_k : M ≤ i_k := by
      by_contra hlt; rw [not_le] at hlt
      have hlt' : |(S (e n_k)) i_k| < δ := hN i_k hlt n_k hn_kN
      have hpow : (1 : ℝ) ≤ 2 ^ (prev.length + 2) := by exact_mod_cast Nat.one_le_two_pow
      have hδ2 : δ ≤ 2 * ε :=
        (div_le_div_of_nonneg_left hε.le zero_lt_one hpow).trans (by rw [div_one]; linarith)
      linarith
    refine ⟨(n_k, i_k), fun q hq ↦ ⟨(list_mem_le_foldr_max prev Prod.fst hq).trans_le
        (hNN₀.trans hn_kN), (list_mem_le_foldr_max prev Prod.snd hq).trans_le (hMI₀.trans hMi_k)⟩,
      hi_k, fun q hq ↦ ⟨hM q hq i_k hMi_k,
        hN q.2 ((list_mem_le_foldr_max prev Prod.snd hq).trans_le hMI₀) n_k hn_kN⟩⟩
  let next : List (ℕ × ℕ) → ℕ × ℕ := fun prev ↦ (hstep prev).choose
  have hnext_spec (prev : List (ℕ × ℕ)) := (hstep prev).choose_spec
  let build : ℕ → List (ℕ × ℕ) := Nat.rec [] (fun _ acc ↦ next acc :: acc)
  have hbuild_len (k : ℕ) : (build k).length = k :=
    Nat.rec rfl (fun _ ih ↦ by simp [build, ih]) k
  have hmem_build : ∀ {j k : ℕ}, j < k → next (build j) ∈ build k := by
    intro j k hjk; induction k with
    | zero => exact (Nat.not_lt_zero _ hjk).elim
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | rfl
      · exact List.mem_cons_of_mem _ (ih hjk')
      · exact List.mem_cons_self
  let n : ℕ → ℕ := fun k ↦ (next (build k)).1; let i : ℕ → ℕ := fun k ↦ (next (build k)).2
  refine ⟨n, i, strictMono_nat_of_lt_succ fun k ↦ ((hnext_spec (build (k + 1))).1
      (next (build k)) (hmem_build (Nat.lt_succ_self k))).1,
    strictMono_nat_of_lt_succ fun k ↦ ((hnext_spec (build (k + 1))).1
      (next (build k)) (hmem_build (Nat.lt_succ_self k))).2,
    fun k ↦ (hnext_spec (build k)).2.1, fun j k hjk ↦ ?_⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [max_eq_right hlt.le]; conv_rhs => rw [← hbuild_len k]
    exact ((hnext_spec (build k)).2.2 (next (build j)) (hmem_build hlt)).1
  · exact (hjk rfl).elim
  · rw [max_eq_left hgt.le]; conv_rhs => rw [← hbuild_len j]
    exact ((hnext_spec (build j)).2.2 (next (build k)) (hmem_build hgt)).2

private def unpairSlice (D : Set ℕ) (p : ℕ) : Set ℕ :=
  { x | ∃ j : ℕ, (Nat.unpair j).1 = p ∧ Nat.nth (· ∈ D) j = x }

private theorem unpairSlice_subset {D : Set ℕ} (hD : D.Infinite) (p : ℕ) :
    unpairSlice D p ⊆ D := by rintro _ ⟨j, _, rfl⟩; exact Nat.nth_mem_of_infinite hD j

private theorem unpairSlice_infinite {D : Set ℕ} (hD : D.Infinite) (p : ℕ) :
    (unpairSlice D p).Infinite :=
  Set.infinite_of_injective_forall_mem ((Nat.nth_injective hD).comp fun q₁ q₂ hq ↦ by
    have := congrArg (fun x ↦ (Nat.unpair x).2) hq; simpa only [Nat.unpair_pair] using this)
    fun q ↦ ⟨Nat.pair p q, by simp [Nat.unpair_pair], rfl⟩

private theorem unpairSlice_pairwise_disjoint {D : Set ℕ} (hD : D.Infinite) :
    Pairwise (Disjoint on unpairSlice D) := by
  intro p₁ p₂ hp; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  rintro _ ⟨j₁, rfl, rfl⟩ ⟨j₂, hj₂, hj_eq⟩
  have hjeq : j₁ = j₂ := Nat.nth_injective hD hj_eq.symm; rw [hjeq] at hp; exact hp hj₂

private theorem exists_tail_bound_on_disjoint
    (S : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ)) (n i : ℕ → ℕ) (hn : Function.Injective n)
    (k : ℕ) {P : ℕ → Set ℕ} (hP : Pairwise (Disjoint on P)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, ∀ p ≥ Q, ∀ E ⊆ P p, |(S (indicatorLpInfty (n '' E))) (i k)| ≤ δ := by
  classical
  by_contra hno; push Not at hno
  have hstep : ∀ N : ℕ, ∃ p ≥ N, ∃ E ⊆ P p, δ < |(S (indicatorLpInfty (n '' E))) (i k)| := hno
  let build : ℕ → Σ p : ℕ, Set ℕ :=
    Nat.rec ⟨(hstep 0).choose, (hstep 0).choose_spec.2.choose⟩
      (fun _ prev ↦ ⟨(hstep (prev.1 + 1)).choose, (hstep (prev.1 + 1)).choose_spec.2.choose⟩)
  have hp_mono : StrictMono (fun r ↦ (build r).1) := strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (hstep ((build r).1 + 1)).choose_spec.1
  have hE_sub : ∀ r : ℕ, (build r).2 ⊆ P (build r).1
    | 0 => (hstep 0).choose_spec.2.choose_spec.1
    | r + 1 => (hstep ((build r).1 + 1)).choose_spec.2.choose_spec.1
  have hE_gt : ∀ r : ℕ, δ < |(S (indicatorLpInfty (n '' (build r).2))) (i k)|
    | 0 => (hstep 0).choose_spec.2.choose_spec.2
    | r + 1 => (hstep ((build r).1 + 1)).choose_spec.2.choose_spec.2
  let Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := (ZeroAtInftyContinuousMap.evalCLM ℝ (i k)).comp S
  obtain ⟨K, hK⟩ := exists_nat_gt (‖Λ‖ / δ)
  have hsum_le : ∑ r ∈ Finset.range K, |(S (indicatorLpInfty (n '' (build r).2))) (i k)| ≤ ‖Λ‖ := by
    simpa only [Λ, ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply] using
      sum_abs_apply_indicatorLpInfty_le Λ (Finset.range K) (fun r ↦ n '' (build r).2)
        fun p _ q _ hpq ↦ Set.disjoint_image_of_injective hn
          ((hP (hp_mono.injective.ne hpq)).mono (hE_sub p) (hE_sub q))
  have hKpos : 0 < K := by
    by_contra hK0; have hK_eq : K = 0 := by omega
    rw [hK_eq, Nat.cast_zero, div_lt_iff₀ hδ, zero_mul] at hK; exact (norm_nonneg Λ).not_gt hK
  have h1 : ‖Λ‖ < (K : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hK
  have h2 : (K : ℝ) * δ <
      ∑ r ∈ Finset.range K, |(S (indicatorLpInfty (n '' (build r).2))) (i k)| := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hKpos.ne') fun r _ ↦ hE_gt r
  linarith

private theorem exists_glidingStep (S : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ)) (n i : ℕ → ℕ)
    (hn : Function.Injective n) {ε : ℝ} (hε : 0 < ε) (D : Set ℕ) (hD : D.Infinite) :
    ∃ D' : Set ℕ, D'.Infinite ∧ D' ⊆ D \ {hD.nonempty.some} ∧
      ∀ E ⊆ D', |(S (indicatorLpInfty (n '' E))) (i hD.nonempty.some)| ≤ ε / 2 := by
  let m := hD.nonempty.some; have hD₁ : (D \ {m}).Infinite := hD.sdiff (Set.finite_singleton m)
  obtain ⟨Q, hQ⟩ := exists_tail_bound_on_disjoint S n i hn m
    (unpairSlice_pairwise_disjoint hD₁) (half_pos hε)
  exact ⟨unpairSlice (D \ {m}) Q, unpairSlice_infinite hD₁ Q, unpairSlice_subset hD₁ Q,
    fun E hE ↦ hQ Q le_rfl E hE⟩

private theorem sum_range_inv_two_pow_add_two (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (N + 1) := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Phillips's Lemma**: every continuous linear operator `S : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ)`
sends the unit coordinate vectors `lp.single ∞ n 1` to a norm-null sequence in `C₀(ℕ, ℝ)`. -/
theorem tendsto_apply_single_zero_of_clm_c0
    (S : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ)) :
    Tendsto (fun n ↦ ‖S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)‖) atTop (𝓝 0) := by
  classical
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  let ε : ℝ := ε₀ / 3; have hε : 0 < ε := by positivity
  have hlarge : ∀ N : ℕ, ∃ n ≥ N, 3 * ε ≤ ‖S (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1)‖ := by
    intro N; obtain ⟨n, hnN, hdist⟩ := hfreq N; refine ⟨n, hnN, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    have h3 : 3 * ε = ε₀ := by ring
    linarith
  obtain ⟨n, i, hn_mono, hi_mono, hdiag, hoff⟩ := exists_gliding_hump_of_not_tendsto S hε hlarge
  let ν : ℕ → Set ℕ → ℝ := fun k B ↦ (S (indicatorLpInfty (n '' B))) (i k)
  have hν_disj (k : ℕ) {A B : Set ℕ} (hAB : Disjoint A B) : ν k (A ∪ B) = ν k A + ν k B := by
    simp only [ν, Set.image_union, indicatorLpInfty_union (Set.disjoint_image_of_injective
      hn_mono.injective hAB), map_add, FunLike.coe_add, Pi.add_apply]
  have hν_insert (k : ℕ) {a : ℕ} {B : Set ℕ} (ha : a ∉ B) :
      ν k (insert a B) = ν k {a} + ν k B := by
    rw [← Set.singleton_union]; exact hν_disj k (Set.disjoint_singleton_left.2 ha)
  have hν_finset_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) :
      ν k (f '' (s : Set ℕ)) = ∑ r ∈ s, ν k {f r} := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : indicatorLpInfty (∅ : Set ℕ) = 0 := by ext m; simp [indicatorLpInfty_apply]
      simp [ν, h0]
    | insert a s has ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Finset.sum_insert has, hν_insert k, ih]
      rintro ⟨b, hbs, hab⟩; exact has (hf hab ▸ hbs)
  have hν_diag (k : ℕ) : 2 * ε < |ν k {k}| := by
    simpa only [ν, Set.image_singleton, indicatorLpInfty_singleton] using hdiag k
  have hν_off_sum (k : ℕ) (s : Finset ℕ) (hk : k ∉ s) : ∑ r ∈ s, |ν k {r}| < ε / 2 := by
    let N : ℕ := s.sup id + 1
    have hsN : s ⊆ (Finset.range N).erase k := fun r hr ↦ Finset.mem_erase.2
      ⟨fun h ↦ hk (h ▸ hr), Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))⟩
    have hsum1 : ∑ r ∈ s, |ν k {r}| ≤ ∑ r ∈ (Finset.range N).erase k, ε * (1 / 2 : ℝ) ^ (r + 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsN (fun _ _ _ ↦ abs_nonneg _)).trans
        (Finset.sum_le_sum fun r hr ↦ by
          have hrk : r ≠ k := (Finset.mem_erase.1 hr).1
          have h1 : |ν k {r}| < ε / 2 ^ (max r k + 2) := by
            simpa only [ν, Set.image_singleton, indicatorLpInfty_singleton] using hoff r k hrk
          have hpow : (2 : ℝ) ^ (r + 2) ≤ 2 ^ (max r k + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact h1.le.trans ((div_le_div_of_nonneg_left hε.le (by positivity) hpow).trans_eq
            (by rw [one_div, inv_pow, div_eq_mul_inv])))
    have hsum2 : ∑ r ∈ (Finset.range N).erase k, ε * (1 / 2 : ℝ) ^ (r + 2) ≤
        ε * (1 / 2 - (1 / 2 : ℝ) ^ (N + 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ ↦ mul_nonneg hε.le (by positivity))).trans_eq
        (by rw [← Finset.mul_sum, sum_range_inv_two_pow_add_two N])
    have hsub : ε * (1 / 2 - (1 / 2 : ℝ) ^ (N + 1)) = ε / 2 - ε * (1 / 2 : ℝ) ^ (N + 1) := by ring
    have hmul_pos : 0 < ε * (1 / 2 : ℝ) ^ (N + 1) := mul_pos hε (by positivity)
    linarith
  let step : (Σ' D : Set ℕ, D.Infinite) → Σ' D : Set ℕ, D.Infinite := fun st ↦
    ⟨(exists_glidingStep S n i hn_mono.injective hε st.1 st.2).choose,
     (exists_glidingStep S n i hn_mono.injective hε st.1 st.2).choose_spec.1⟩
  let st : ℕ → Σ' D : Set ℕ, D.Infinite := fun k ↦ step^[k] ⟨Set.univ, Set.infinite_univ⟩
  let D : ℕ → Set ℕ := fun k ↦ (st k).1
  have hD : ∀ k : ℕ, (D k).Infinite := fun k ↦ (st k).2
  let m : ℕ → ℕ := fun k ↦ (hD k).nonempty.some
  have hm_mem (k : ℕ) : m k ∈ D k := (hD k).nonempty.some_mem
  have hstep_spec (k : ℕ) :=
    (exists_glidingStep S n i hn_mono.injective hε (st k).1 (st k).2).choose_spec.2
  have hD_succ_sub (k : ℕ) : D (k + 1) ⊆ D k \ {m k} := by
    simpa only [st, D, m, step, Function.iterate_succ_apply'] using (hstep_spec k).1
  have hD_anti : Antitone D :=
    antitone_nat_of_succ_le fun k ↦ (hD_succ_sub k).trans Set.sdiff_subset
  have hm_notMem_succ (k : ℕ) : m k ∉ D (k + 1) := fun h ↦ (hD_succ_sub k h).2 rfl
  have hm_mem_succ_of_lt : ∀ {k r : ℕ}, k < r → m r ∈ D (k + 1) := fun hkr ↦ hD_anti hkr (hm_mem _)
  have hm_inj : Function.Injective m := by
    intro a b hab; rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hm_notMem_succ a (hab ▸ hm_mem_succ_of_lt hlt)).elim
    · rfl
    · exact (hm_notMem_succ b (hab.symm ▸ hm_mem_succ_of_lt hgt)).elim
  have htail_bound (k : ℕ) : ∀ E ⊆ D (k + 1), |ν (m k) E| ≤ ε / 2 := by
    simpa only [st, D, m, step, ν, Function.iterate_succ_apply'] using (hstep_spec k).2
  let B : Set ℕ := Set.range m
  have hB_not_tendsto : ¬ Tendsto (fun q ↦ ν q B) atTop (𝓝 0) := by
    intro ht
    have hm_tendsto : Tendsto m atTop atTop := tendsto_atTop_atTop.2 fun N ↦ by
      let s : Finset ℕ := (Finset.range N).preimage m hm_inj.injOn
      refine ⟨s.sup id + 1, fun k hk ↦ ?_⟩; by_contra hlt; rw [not_le] at hlt
      have hle : k ≤ s.sup id :=
        Finset.le_sup (f := id) (Finset.mem_preimage.2 (Finset.mem_range.2 hlt))
      omega
    have ht_sub : Tendsto (fun k ↦ |ν (m k) B|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, norm_zero] using (ht.comp hm_tendsto).norm
    have hge : ∀ k : ℕ, ε ≤ |ν (m k) B| := fun k ↦ by
      let B_le : Set ℕ := m '' (Finset.range (k + 1) : Set ℕ)
      let B_gt : Set ℕ := m '' {r | k < r}
      have hB_eq : B = B_le ∪ B_gt := by
        ext x; simp only [B, B_le, B_gt, Set.mem_range, Set.mem_union, Set.mem_image,
          Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (lt_or_ge k r).elim (fun h ↦ Or.inr ⟨r, h, rfl⟩)
          (fun h ↦ Or.inl ⟨r, Nat.lt_succ_of_le h, rfl⟩),
          by rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> exact ⟨r, rfl⟩⟩
      have hB_disj : Disjoint B_le B_gt := by
        rw [Set.disjoint_left]; rintro _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, hr_eq⟩
        simp only [Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq] at hr₁ hr₂
        have : r₁ = r₂ := hm_inj hr_eq.symm; omega
      have hνB : ν (m k) B =
          (∑ r ∈ Finset.range k, ν (m k) {m r}) + ν (m k) {m k} + ν (m k) B_gt := by
        rw [hB_eq, hν_disj (m k) hB_disj, hν_finset_sum (m k) (Finset.range (k + 1)) m hm_inj,
          Finset.sum_range_succ]
      have hnot_mem : m k ∉ (Finset.range k).image m := by
        rw [Finset.mem_image]; rintro ⟨r, hr, hrk⟩; exact (Finset.mem_range.1 hr).ne (hm_inj hrk)
      have hlt_abs : |∑ r ∈ Finset.range k, ν (m k) {m r}| < ε / 2 := by
        calc |∑ r ∈ Finset.range k, ν (m k) {m r}|
            ≤ ∑ r ∈ Finset.range k, |ν (m k) {m r}| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q ∈ (Finset.range k).image m, |ν (m k) {q}| := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ hm_inj hab)]
          _ < ε / 2 := hν_off_sum (m k) ((Finset.range k).image m) hnot_mem
      have hgt_abs : |ν (m k) B_gt| ≤ ε / 2 :=
        htail_bound k B_gt (by rintro _ ⟨r, hr, rfl⟩; exact hm_mem_succ_of_lt hr)
      have hdiag_mk : 2 * ε < |ν (m k) {m k}| := hν_diag (m k)
      have htri : |ν (m k) {m k}| ≤
          |ν (m k) B| + |∑ r ∈ Finset.range k, ν (m k) {m r}| + |ν (m k) B_gt| := by
        have heq : ν (m k) {m k} =
            ν (m k) B - (∑ r ∈ Finset.range k, ν (m k) {m r}) - ν (m k) B_gt := by linarith
        rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith
    have hle0 : ε ≤ 0 := ge_of_tendsto ht_sub (Eventually.of_forall hge)
    linarith
  apply hB_not_tendsto
  have hc0 : Tendsto (fun q ↦ |(S (indicatorLpInfty (n '' B))) q|) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs, norm_zero] using
      (S (indicatorLpInfty (n '' B))).tendsto_cofinite.norm
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 (hc0.comp hi_mono.tendsto_atTop)

end CanonicalLpAndC0

end SequenceSpace
