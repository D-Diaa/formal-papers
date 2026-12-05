module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.Perm.Fin

/-!
# V-Shaped Permutations and Blessenohl–Laue Generalized Jacobi Identities

This module develops V-shaped (peakless) permutations in `Equiv.Perm (Fin n)`, the V-shaped
expansion of right-nested associative commutators in arbitrary associative rings, and the
Blessenohl–Laue generalized Jacobi identities and first-index-fixing linear reduction for
right-nested iterated Lie brackets in arbitrary Lie rings and Lie algebras:

1. **V-shaped permutations**: `Equiv.Perm.IsVShapedAt`, `Equiv.Perm.IsVShaped`,
   `Equiv.Perm.vShapedFinsetAt`, and `Equiv.Perm.vShapedFinset`, with unique valley `j = ξ.symm 0`,
   boundary fibers `{1}` and `{Fin.revPerm}`, zero-stabilizer equivalences, inductive bijection
   `vShapedSuccEquiv`, cardinalities `#(vShapedFinsetAt (m + 1) j) = m.choose j` and
   `#(vShapedFinset (m + 1)) = 2 ^ m`, and tail-fixing bijection `vShapedFilterZeroEqEquiv`.
2. **Associative right-nested commutators**: `Ring.iteratedCommutatorRight` and its V-shaped
   monomial expansion `Ring.iteratedCommutatorRight_eq_sum_vShaped`.
3. **Right-nested Lie brackets & Blessenohl–Laue identities**: `LieRing.iteratedBracketRight`,
   `LieHom.map_iteratedBracketRight`, `LieAlgebra.ad_iteratedBracketRight`, the identity
   `LieRing.blessenohl_laue_identity`, the reduced `ξ ≠ 1` expansion for `σ 0 ≠ 0`, first-index
   spanning `LieRing.span_range_iteratedBracketRight_comp_perm_eq_fixZero`, weighted symmetric sum
   reduction `LieRing.sum_perm_smul_iteratedBracketRight_eq_fixZero` (and functional corollaries),
   and concrete non-vacuity and sharpness witnesses on `Fin 3` and `Module.End R (Fin 2 → R)`.

## Main declarations

* `Equiv.Perm.IsVShapedAt`, `Equiv.Perm.IsVShaped`, `Equiv.Perm.vShapedFinsetAt`,
  `Equiv.Perm.vShapedFinset`, `Equiv.Perm.extendLast`, `Equiv.Perm.prependLast`,
  `Equiv.Perm.vShapedTailFixLift`, `Equiv.Perm.vShapedSuccEquiv`,
  `Equiv.Perm.vShapedFilterZeroEqEquiv`, `Equiv.Perm.card_vShapedFinsetAt`,
  `Equiv.Perm.card_vShapedFinset`.
* `Ring.iteratedCommutatorRight`, `Ring.iteratedCommutatorRight_eq_sum_vShaped`.
* `LieRing.iteratedBracketRight`, `LieHom.map_iteratedBracketRight`,
  `LieAlgebra.ad_iteratedBracketRight`, `LieRing.blessenohl_laue_identity`,
  `LieRing.iteratedBracketRight_comp_perm_eq_sum_vShaped_erase_one`,
  `LieRing.span_range_iteratedBracketRight_comp_perm_eq_fixZero`,
  `LieRing.sum_perm_smul_iteratedBracketRight_eq_fixZero`,
  `LieRing.sum_perm_smul_apply_iteratedBracketRight_eq_fixZero`,
  `LieRing.sum_perm_mul_apply_iteratedBracketRight_eq_fixZero`.
-/

public section

open scoped Finset

/-! ### Part 1: V-Shaped (Peakless) Permutations -/

namespace Equiv.Perm

section Basic

variable {n : ℕ}

/-- A permutation `ξ : Equiv.Perm (Fin n)` is **V-shaped (peakless) with valley at `j : Fin n`** if
`ξ 0 > ξ 1 > ⋯ > ξ j = 0 < ξ (j + 1) < ⋯ < ξ (n - 1)`. -/
def IsVShapedAt (j : Fin n) (ξ : Equiv.Perm (Fin n)) : Prop :=
  (∀ a b : Fin n, a < b → b ≤ j → ξ b < ξ a) ∧ (ξ j : ℕ) = 0 ∧
    (∀ a b : Fin n, j ≤ a → a < b → ξ a < ξ b)

/-- Decidability of `IsVShapedAt j ξ`. -/
instance instDecidableIsVShapedAt (j : Fin n) (ξ : Equiv.Perm (Fin n)) :
    Decidable (IsVShapedAt j ξ) :=
  inferInstanceAs (Decidable ((∀ a b : Fin n, a < b → b ≤ j → ξ b < ξ a) ∧ (ξ j : ℕ) = 0 ∧
    (∀ a b : Fin n, j ≤ a → a < b → ξ a < ξ b)))

/-- A permutation `ξ : Equiv.Perm (Fin n)` is **V-shaped** (or **peakless**) if `IsVShapedAt j ξ`
holds for some valley index `j : Fin n`. -/
def IsVShaped (ξ : Equiv.Perm (Fin n)) : Prop := ∃ j : Fin n, IsVShapedAt j ξ

/-- Decidability of `IsVShaped ξ`. -/
instance instDecidableIsVShaped (ξ : Equiv.Perm (Fin n)) : Decidable (IsVShaped ξ) :=
  inferInstanceAs (Decidable (∃ j : Fin n, IsVShapedAt j ξ))

theorem isVShapedAt_def (j : Fin n) (ξ : Equiv.Perm (Fin n)) :
    IsVShapedAt j ξ ↔ (∀ a b : Fin n, a < b → b ≤ j → ξ b < ξ a) ∧ (ξ j : ℕ) = 0 ∧
      (∀ a b : Fin n, j ≤ a → a < b → ξ a < ξ b) := by rfl

@[grind =] theorem isVShapedAt_iff [NeZero n] {j : Fin n} {ξ : Equiv.Perm (Fin n)} :
    IsVShapedAt j ξ ↔ (∀ a b : Fin n, a < b → b ≤ j → ξ b < ξ a) ∧ ξ j = 0 ∧
      (∀ a b : Fin n, j ≤ a → a < b → ξ a < ξ b) := by rw [IsVShapedAt, Fin.val_eq_zero_iff]

theorem isVShaped_def (ξ : Equiv.Perm (Fin n)) :
    IsVShaped ξ ↔ ∃ j : Fin n, IsVShapedAt j ξ := by rfl

@[grind =] theorem isVShaped_iff {ξ : Equiv.Perm (Fin n)} :
    IsVShaped ξ ↔ ∃ j : Fin n, IsVShapedAt j ξ := by rfl

theorem IsVShapedAt.lt_of_lt_of_le {j a b : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h : IsVShapedAt j ξ) (hab : a < b) (hbj : b ≤ j) : ξ b < ξ a := h.1 a b hab hbj

theorem IsVShapedAt.val_apply_eq_zero {j : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h : IsVShapedAt j ξ) : (ξ j : ℕ) = 0 := h.2.1

theorem IsVShapedAt.apply_eq_zero [NeZero n] {j : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h : IsVShapedAt j ξ) : ξ j = 0 := Fin.val_eq_zero_iff.mp h.2.1

theorem IsVShapedAt.lt_of_le_of_lt {j a b : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h : IsVShapedAt j ξ) (hja : j ≤ a) (hab : a < b) : ξ a < ξ b := h.2.2 a b hja hab

theorem IsVShapedAt.isVShaped {j : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h : IsVShapedAt j ξ) : IsVShaped ξ := ⟨j, h⟩

/-- Characterization of `IsVShapedAt j ξ` via `StrictAntiOn` on `Set.Iic j` and `StrictMonoOn` on
`Set.Ici j`. -/
theorem isVShapedAt_iff_strictAntiOn_and_strictMonoOn {j : Fin n} {ξ : Equiv.Perm (Fin n)} :
    IsVShapedAt j ξ ↔ StrictAntiOn ξ (Set.Iic j) ∧ StrictMonoOn ξ (Set.Ici j) := by
  refine ⟨fun h ↦ ⟨fun a _ b hb hab ↦ h.1 a b hab hb, fun a ha b _ hab ↦ h.2.2 a b ha hab⟩,
    fun ⟨hanti, hmono⟩ ↦ ⟨fun a b hab hbj ↦ hanti (hab.le.trans hbj) hbj hab, ?_,
      fun a b hja hab ↦ hmono hja (hja.trans hab.le) hab⟩⟩
  obtain ⟨k, hk⟩ := ξ.surjective ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have hlt := hanti (Set.mem_Iic.mpr hkj.le) (Set.mem_Iic.mpr le_rfl) hkj
    rw [hk] at hlt; exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
  · exact congrArg Fin.val hk
  · have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hjk.le) hjk
    rw [hk] at hlt; exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)

/-- The valley index `j` of a V-shaped permutation `ξ` is unique. -/
theorem IsVShapedAt.unique {j₁ j₂ : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h₁ : IsVShapedAt j₁ ξ) (h₂ : IsVShapedAt j₂ ξ) : j₁ = j₂ :=
  ξ.injective (Fin.ext (h₁.val_apply_eq_zero.trans h₂.val_apply_eq_zero.symm))

/-- If `IsVShapedAt j ξ`, then `j = ξ.symm 0`. -/
theorem IsVShapedAt.eq_symm_zero [NeZero n] {j : Fin n} {ξ : Equiv.Perm (Fin n)}
    (h : IsVShapedAt j ξ) : j = ξ.symm 0 := ξ.eq_symm_apply.mpr h.apply_eq_zero

/-- On a nonempty `Fin n`, `ξ` is V-shaped if and only if it is V-shaped at `ξ.symm 0`. -/
theorem isVShaped_iff_isVShapedAt_symm_zero [NeZero n] {ξ : Equiv.Perm (Fin n)} :
    IsVShaped ξ ↔ IsVShapedAt (ξ.symm 0) ξ :=
  ⟨fun ⟨_, hj⟩ ↦ hj.eq_symm_zero ▸ hj, fun h ↦ ⟨ξ.symm 0, h⟩⟩

@[simp] theorem not_isVShaped_zero (ξ : Equiv.Perm (Fin 0)) : ¬ IsVShaped ξ :=
  fun ⟨j, _⟩ ↦ Fin.elim0 j

/-- The finite set of permutations of `Fin n` that are V-shaped with valley at `j`. -/
def vShapedFinsetAt (n : ℕ) (j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsVShapedAt j)

/-- The finite set of all V-shaped permutations of `Fin n`. -/
def vShapedFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter IsVShaped

theorem vShapedFinsetAt_def (n : ℕ) (j : Fin n) :
    vShapedFinsetAt n j = Finset.univ.filter (IsVShapedAt j) := by rfl

theorem vShapedFinset_def (n : ℕ) : vShapedFinset n = Finset.univ.filter IsVShaped := by rfl

@[simp, grind =] theorem mem_vShapedFinsetAt_iff {j : Fin n} {ξ : Equiv.Perm (Fin n)} :
    ξ ∈ vShapedFinsetAt n j ↔ IsVShapedAt j ξ := by simp [vShapedFinsetAt]

@[simp, grind =] theorem mem_vShapedFinset_iff {ξ : Equiv.Perm (Fin n)} :
    ξ ∈ vShapedFinset n ↔ IsVShaped ξ := by simp [vShapedFinset]

@[simp, grind =] theorem vShapedFinset_zero : vShapedFinset 0 = ∅ := by ext ξ; simp

/-- Distinct valley indices yield disjoint fibers `vShapedFinsetAt n j`. -/
theorem disjoint_vShapedFinsetAt {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    _root_.Disjoint (vShapedFinsetAt n j₁) (vShapedFinsetAt n j₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_vShapedFinsetAt_iff.mp h₁).unique (mem_vShapedFinsetAt_iff.mp h₂))

/-- The family `j ↦ vShapedFinsetAt n j` is pairwise disjoint across `Fin n`. -/
theorem pairwiseDisjoint_vShapedFinsetAt (n : ℕ) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (vShapedFinsetAt n) :=
  fun _ _ _ _ hne ↦ disjoint_vShapedFinsetAt hne

/-- `vShapedFinset n` is the disjoint union of `vShapedFinsetAt n j` over `j : Fin n`. -/
theorem vShapedFinset_eq_disjiUnion (n : ℕ) :
    vShapedFinset n =
      Finset.univ.disjiUnion (vShapedFinsetAt n) (pairwiseDisjoint_vShapedFinsetAt n) := by
  ext ξ; simp [IsVShaped]

/-- `vShapedFinset n` is the indexed union `biUnion` of `vShapedFinsetAt n j` over `j : Fin n`. -/
theorem vShapedFinset_eq_biUnion (n : ℕ) :
    vShapedFinset n = Finset.univ.biUnion (vShapedFinsetAt n) := by
  rw [vShapedFinset_eq_disjiUnion, Finset.disjiUnion_eq_biUnion]

end Basic

section BoundaryAndStabilizer

variable {n m : ℕ}

private lemma strictMono_perm_fin_eq_one {ξ : Equiv.Perm (Fin n)} (hξ : StrictMono ξ) : ξ = 1 := by
  have hid_le : ∀ {f : Fin n → Fin n}, StrictMono f → ∀ i : Fin n, i ≤ f i := by
    intro f hf ⟨k, hk⟩; induction k with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ k ih => exact Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
        (Fin.le_def.mp (ih (Nat.lt_of_succ_lt hk))) (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))))
  have hsymm : StrictMono ξ.symm := fun a b hab ↦ by
    rcases lt_trichotomy (ξ.symm a) (ξ.symm b) with hlt | heq | hgt
    · exact hlt
    · exact absurd (ξ.symm.injective heq) hab.ne
    · exact absurd (ξ.apply_symm_apply b ▸ ξ.apply_symm_apply a ▸ hξ hgt) hab.not_gt
  ext i; exact le_antisymm (by simpa using hξ.monotone (hid_le hsymm i)) (hid_le hξ i)

/-- A permutation `ξ : Equiv.Perm (Fin n)` (`[NeZero n]`) is V-shaped at `0` iff `ξ = 1`. -/
@[simp, grind =] theorem isVShapedAt_zero_iff [NeZero n] {ξ : Equiv.Perm (Fin n)} :
    IsVShapedAt 0 ξ ↔ ξ = 1 :=
  ⟨fun h ↦ strictMono_perm_fin_eq_one fun a b hab ↦ h.lt_of_le_of_lt (Fin.zero_le a) hab, by
    rintro rfl; exact ⟨fun a b hab hb0 ↦ absurd (lt_of_lt_of_le hab hb0) (Fin.not_lt_zero a),
      Fin.val_zero n, fun _ _ _ hab ↦ hab⟩⟩

/-- Right-multiplying by `Fin.revPerm` reflects the valley index `j ↦ j.rev`. -/
@[simp, grind =] theorem isVShapedAt_mul_revPerm_iff {j : Fin n} {ξ : Equiv.Perm (Fin n)} :
    IsVShapedAt j.rev (ξ * Fin.revPerm) ↔ IsVShapedAt j ξ := by
  have haux : ∀ {k : Fin n} {η : Equiv.Perm (Fin n)},
      IsVShapedAt k η → IsVShapedAt k.rev (η * Fin.revPerm) := fun h ↦
    ⟨fun a b hab hbj ↦ by
      simpa using h.lt_of_le_of_lt (Fin.le_rev_iff.mp hbj) (Fin.rev_lt_rev.mpr hab),
      by simpa using h.val_apply_eq_zero, fun a b hja hab ↦ by
      simpa using h.lt_of_lt_of_le (Fin.rev_lt_rev.mpr hab) (Fin.rev_le_iff.mp hja)⟩
  refine ⟨fun h ↦ ?_, haux⟩
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext i; simp
  simpa [Fin.rev_rev, mul_assoc, hrev] using haux h

/-- Right-multiplying by `Fin.revPerm` preserves `IsVShaped`. -/
@[simp, grind =] theorem isVShaped_mul_revPerm_iff {ξ : Equiv.Perm (Fin n)} :
    IsVShaped (ξ * Fin.revPerm) ↔ IsVShaped ξ :=
  ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, isVShapedAt_mul_revPerm_iff.mp (by simpa using hj)⟩,
    fun ⟨j, hj⟩ ↦ ⟨j.rev, isVShapedAt_mul_revPerm_iff.mpr hj⟩⟩

/-- A permutation `ξ : Equiv.Perm (Fin (m + 1))` is V-shaped at `Fin.last m` iff
`ξ = Fin.revPerm`. -/
@[simp, grind =] theorem isVShapedAt_last_iff {ξ : Equiv.Perm (Fin (m + 1))} :
    IsVShapedAt (Fin.last m) ξ ↔ ξ = Fin.revPerm := by
  rw [← isVShapedAt_mul_revPerm_iff, Fin.rev_last, isVShapedAt_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i; simp⟩
  have hrev : (Fin.revPerm : Equiv.Perm (Fin (m + 1))) * Fin.revPerm = 1 := by ext i; simp
  simpa [mul_assoc, hrev] using congrArg (· * (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) h

/-- The identity permutation on a nonempty `Fin n` is V-shaped. -/
@[simp] theorem isVShaped_one [NeZero n] : IsVShaped (1 : Equiv.Perm (Fin n)) :=
  ⟨0, isVShapedAt_zero_iff.mpr rfl⟩

/-- The order-reversing permutation `Fin.revPerm` on `Fin (m + 1)` is V-shaped. -/
@[simp] theorem isVShaped_revPerm (m : ℕ) : IsVShaped (Fin.revPerm : Equiv.Perm (Fin (m + 1))) :=
  ⟨Fin.last m, isVShapedAt_last_iff.mpr rfl⟩

/-- At valley `0`, the only V-shaped permutation of `Fin (m + 1)` is `1`. -/
@[simp, grind =] theorem vShapedFinsetAt_zero (m : ℕ) : vShapedFinsetAt (m + 1) 0 = {1} := by
  ext ξ; simp

/-- At valley `Fin.last m`, the only V-shaped permutation of `Fin (m + 1)` is `Fin.revPerm`. -/
@[simp, grind =] theorem vShapedFinsetAt_last (m : ℕ) :
    vShapedFinsetAt (m + 1) (Fin.last m) = {Fin.revPerm} := by ext ξ; simp

/-- At `n = 1`, `vShapedFinset 1 = {1}`. -/
@[simp, grind =] theorem vShapedFinset_one : vShapedFinset 1 = {1} := by
  ext ξ; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim ξ 1),
    fun h ↦ by rw [Finset.mem_singleton.mp h]; exact mem_vShapedFinset_iff.mpr isVShaped_one⟩

/-- The identity permutation lies in `vShapedFinset (m + 1)`. -/
theorem one_mem_vShapedFinset (m : ℕ) :
    (1 : Equiv.Perm (Fin (m + 1))) ∈ vShapedFinset (m + 1) :=
  mem_vShapedFinset_iff.mpr isVShaped_one

/-- For a V-shaped permutation `ξ` on a nonempty `Fin n`, `ξ.symm 0 = 0 ↔ ξ = 1`. -/
theorem IsVShaped.symm_zero_eq_zero_iff [NeZero n] {ξ : Equiv.Perm (Fin n)} (hξ : IsVShaped ξ) :
    ξ.symm 0 = 0 ↔ ξ = 1 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; rfl⟩
  have hj := isVShaped_iff_isVShapedAt_symm_zero.mp hξ; rw [h0] at hj
  exact isVShapedAt_zero_iff.mp hj

/-- For a V-shaped permutation `ξ` on a nonempty `Fin n`, `ξ 0 = 0 ↔ ξ = 1`. -/
theorem IsVShaped.apply_zero_eq_zero_iff [NeZero n] {ξ : Equiv.Perm (Fin n)} (hξ : IsVShaped ξ) :
    ξ 0 = 0 ↔ ξ = 1 := by rw [← ξ.eq_symm_apply, eq_comm, hξ.symm_zero_eq_zero_iff]

/-- If `σ 0 = 0` and `ξ` is V-shaped on a nonempty `Fin n`, then `σ (ξ.symm 0) = 0 ↔ ξ = 1`. -/
theorem IsVShaped.apply_symm_zero_eq_zero_iff [NeZero n] {σ ξ : Equiv.Perm (Fin n)}
    (hσ : σ 0 = 0) (hξ : IsVShaped ξ) : σ (ξ.symm 0) = 0 ↔ ξ = 1 := by
  rw [σ.injective.eq_iff' hσ, hξ.symm_zero_eq_zero_iff]

/-- If `σ 0 = 0` and `ξ` is V-shaped on a nonempty `Fin n`, then `(σ * ξ⁻¹) 0 = 0 ↔ ξ = 1`. -/
theorem IsVShaped.mul_inv_zero_eq_zero_iff [NeZero n] {σ ξ : Equiv.Perm (Fin n)}
    (hσ : σ 0 = 0) (hξ : IsVShaped ξ) : (σ * ξ⁻¹) 0 = 0 ↔ ξ = 1 :=
  hξ.apply_symm_zero_eq_zero_iff hσ

end BoundaryAndStabilizer

section InductiveAndTailFixing

variable {n m : ℕ}

/-- Extend `η : Equiv.Perm (Fin n)` to `Fin (n + 1)` by fixing `Fin.last n` and acting on
`i.castSucc` as `(η i).castSucc`. -/
def extendLast (η : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (η i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (η.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

@[simp, grind =] theorem extendLast_last (η : Equiv.Perm (Fin n)) :
    extendLast η (Fin.last n) = Fin.last n := by simp [extendLast]

@[simp, grind =] theorem extendLast_castSucc (η : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLast η i.castSucc = (η i).castSucc := by simp [extendLast]

@[simp, grind =] theorem extendLast_symm (η : Equiv.Perm (Fin n)) :
    (extendLast η).symm = extendLast η.symm := by rfl

theorem extendLast_injective (n : ℕ) : Function.Injective (@extendLast n) := fun _ _ h ↦ by
  ext i; exact congrArg Fin.val (by simpa using congrArg (fun ξ ↦ ξ i.castSucc) h)

@[grind =] theorem extendLast_symm_zero (η : Equiv.Perm (Fin (m + 1))) :
    (extendLast η).symm 0 = (η.symm 0).castSucc := extendLast_castSucc η.symm 0

private def unextendLast (ξ : Equiv.Perm (Fin (n + 1)))
    (hlast : ξ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) :=
  let hlt (i : Fin n) : (ξ i.castSucc : ℕ) < n := Fin.val_lt_last fun heq ↦
    (Fin.castSucc_ne_last i) (ξ.injective (heq.trans hlast.symm))
  let hlt_s (i : Fin n) : (ξ.symm i.castSucc : ℕ) < n := Fin.val_lt_last fun heq ↦
    (Fin.castSucc_ne_last i) (ξ.symm.injective (heq.trans (ξ.eq_symm_apply.mpr hlast)))
  { toFun := fun i ↦ ⟨ξ i.castSucc, hlt i⟩, invFun := fun i ↦ ⟨ξ.symm i.castSucc, hlt_s i⟩
    left_inv := fun i ↦ Fin.ext <| by
      dsimp only; rw [show (⟨(ξ i.castSucc : ℕ), hlt i⟩ : Fin n).castSucc = ξ i.castSucc from rfl,
        ξ.symm_apply_apply]; rfl
    right_inv := fun i ↦ Fin.ext <| by
      dsimp only; rw [show (⟨(ξ.symm i.castSucc : ℕ), hlt_s i⟩ : Fin n).castSucc =
        ξ.symm i.castSucc from rfl, ξ.apply_symm_apply]; rfl }

private lemma extendLast_unextendLast (ξ : Equiv.Perm (Fin (n + 1)))
    (hlast : ξ (Fin.last n) = Fin.last n) : extendLast (unextendLast ξ hlast) = ξ :=
  Equiv.ext (Fin.lastCases (by simp [hlast]) fun _ ↦ by simp [unextendLast])

@[simp, grind =] theorem isVShapedAt_castSucc_extendLast_iff {j : Fin n} {η : Equiv.Perm (Fin n)} :
    IsVShapedAt j.castSucc (extendLast η) ↔ IsVShapedAt j η := by
  refine ⟨fun h ↦ ⟨fun a b hab hbj ↦ ?_, by simpa using h.val_apply_eq_zero, fun a b hja hab ↦ ?_⟩,
    fun h ↦ ⟨fun a b hab hbj ↦ ?_, by simpa using h.val_apply_eq_zero, fun a b hja hab ↦ ?_⟩⟩
  · simpa using h.1 a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab)
      (Fin.castSucc_le_castSucc_iff.mpr hbj)
  · simpa using h.2.2 a.castSucc b.castSucc (Fin.castSucc_le_castSucc_iff.mpr hja)
      (Fin.castSucc_lt_castSucc_iff.mpr hab)
  · refine Fin.lastCases (fun _ hbl ↦ absurd hbl (Fin.castSucc_lt_last j).not_ge)
      (fun b' hab' hbj' ↦ Fin.lastCases (fun hal ↦ absurd hal (Fin.le_last _).not_gt)
        (fun a' hab'' ↦ ?_) a hab') b hab hbj
    simpa using h.1 a' b' (Fin.castSucc_lt_castSucc_iff.mp hab'')
      (Fin.castSucc_le_castSucc_iff.mp hbj')
  · refine Fin.lastCases (fun _ hal ↦ absurd hal (Fin.le_last b).not_gt)
      (fun a' hja' hab' ↦ Fin.lastCases (fun _ ↦ by simp [Fin.castSucc_lt_last])
        (fun b' hab'' ↦ ?_) b hab') a hja hab
    simpa using h.2.2 a' b' (Fin.castSucc_le_castSucc_iff.mp hja')
      (Fin.castSucc_lt_castSucc_iff.mp hab'')

theorem not_isVShapedAt_last_extendLast (η : Equiv.Perm (Fin (m + 1))) :
    ¬ IsVShapedAt (Fin.last (m + 1)) (extendLast η) := fun h ↦
  Nat.succ_ne_zero m (by simpa using h.val_apply_eq_zero)

@[simp, grind =] theorem isVShaped_extendLast_iff {η : Equiv.Perm (Fin (m + 1))} :
    IsVShaped (extendLast η) ↔ IsVShaped η :=
  ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun h ↦ absurd h (not_isVShapedAt_last_extendLast η))
      (fun j' hj' ↦ ⟨j', isVShapedAt_castSucc_extendLast_iff.mp hj'⟩) j hj,
    fun ⟨j, hj⟩ ↦ ⟨j.castSucc, isVShapedAt_castSucc_extendLast_iff.mpr hj⟩⟩

/-- Prepend `Fin.last n` at `0` to `η : Equiv.Perm (Fin n)`, sending `0 ↦ Fin.last n` and
`i.succ ↦ (η i).castSucc`. -/
def prependLast (η : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases (Fin.last n) (fun i ↦ (η i).castSucc)
  invFun := Fin.lastCases 0 (fun i ↦ (η.symm i).succ)
  left_inv := Fin.cases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

@[simp, grind =] theorem prependLast_zero (η : Equiv.Perm (Fin n)) :
    prependLast η 0 = Fin.last n := by rfl

@[simp, grind =] theorem prependLast_succ (η : Equiv.Perm (Fin n)) (i : Fin n) :
    prependLast η i.succ = (η i).castSucc := by rfl

@[simp, grind =] theorem prependLast_symm_last (η : Equiv.Perm (Fin n)) :
    (prependLast η).symm (Fin.last n) = 0 := by simp [prependLast]

@[simp, grind =] theorem prependLast_symm_castSucc (η : Equiv.Perm (Fin n)) (i : Fin n) :
    (prependLast η).symm i.castSucc = (η.symm i).succ := by simp [prependLast]

theorem prependLast_injective (n : ℕ) : Function.Injective (@prependLast n) := fun _ _ h ↦ by
  ext i; exact congrArg Fin.val (by simpa using congrArg (fun ξ ↦ ξ i.succ) h)

@[simp, grind =] theorem prependLast_symm_zero (η : Equiv.Perm (Fin (m + 1))) :
    (prependLast η).symm 0 = (η.symm 0).succ := prependLast_symm_castSucc η 0

theorem extendLast_ne_prependLast (η₁ η₂ : Equiv.Perm (Fin (m + 1))) :
    extendLast η₁ ≠ prependLast η₂ := fun h ↦ by
  have hlast := congrArg (fun ξ ↦ ξ (Fin.last (m + 1))) h
  rw [extendLast_last, show Fin.last (m + 1) = (Fin.last m).succ from rfl, prependLast_succ]
    at hlast
  exact (Fin.castSucc_lt_last (η₂ (Fin.last m))).ne hlast.symm

private def unprependLast (ξ : Equiv.Perm (Fin (n + 1)))
    (hzero : ξ 0 = Fin.last n) : Equiv.Perm (Fin n) :=
  let hlt (i : Fin n) : (ξ i.succ : ℕ) < n := Fin.val_lt_last fun heq ↦
    (Fin.succ_ne_zero i) (ξ.injective (heq.trans hzero.symm))
  let hpos (i : Fin n) : 0 < (ξ.symm i.castSucc : ℕ) := Nat.pos_of_ne_zero fun hz ↦
    (Fin.castSucc_ne_last i) (by simpa [hzero] using congrArg ξ (Fin.val_eq_zero_iff.mp hz))
  let hsub (i : Fin n) : (ξ.symm i.castSucc : ℕ) - 1 < n := by
    have := (ξ.symm i.castSucc).isLt; have := hpos i; omega
  { toFun := fun i ↦ ⟨ξ i.succ, hlt i⟩, invFun := fun i ↦ ⟨(ξ.symm i.castSucc : ℕ) - 1, hsub i⟩
    left_inv := fun i ↦ Fin.ext <| by
      dsimp only
      rw [show (⟨(ξ i.succ : ℕ), hlt i⟩ : Fin n).castSucc = ξ i.succ from rfl, ξ.symm_apply_apply]
      simp
    right_inv := fun i ↦ Fin.ext <| by
      dsimp only
      have hs : (⟨(ξ.symm i.castSucc : ℕ) - 1, hsub i⟩ : Fin n).succ = ξ.symm i.castSucc :=
        Fin.ext (by have := hpos i; simp; omega)
      rw [hs, ξ.apply_symm_apply]; rfl }

private lemma prependLast_unprependLast (ξ : Equiv.Perm (Fin (n + 1)))
    (hzero : ξ 0 = Fin.last n) : prependLast (unprependLast ξ hzero) = ξ :=
  Equiv.ext (Fin.cases hzero.symm fun _ ↦ Fin.ext rfl)

@[simp, grind =] theorem isVShapedAt_succ_prependLast_iff {j : Fin n} {η : Equiv.Perm (Fin n)} :
    IsVShapedAt j.succ (prependLast η) ↔ IsVShapedAt j η := by
  refine ⟨fun h ↦ ⟨fun a b hab hbj ↦ ?_, by simpa using h.val_apply_eq_zero, fun a b hja hab ↦ ?_⟩,
    fun h ↦ ⟨fun a b hab hbj ↦ ?_, by simpa using h.val_apply_eq_zero, fun a b hja hab ↦ ?_⟩⟩
  · simpa using h.1 a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) (Fin.succ_le_succ_iff.mpr hbj)
  · simpa using h.2.2 a.succ b.succ (Fin.succ_le_succ_iff.mpr hja) (Fin.succ_lt_succ_iff.mpr hab)
  · refine Fin.cases (fun hab0 ↦ absurd hab0 (Fin.not_lt_zero a))
      (fun b' hab' hbj' ↦ Fin.cases (fun _ ↦ by simp [Fin.castSucc_lt_last])
        (fun a' hab'' ↦ ?_) a hab') b hab hbj
    simpa using h.1 a' b' (Fin.succ_lt_succ_iff.mp hab'') (Fin.succ_le_succ_iff.mp hbj')
  · refine Fin.cases (fun hja0 _ ↦ absurd hja0 (Fin.succ_pos j).not_ge)
      (fun a' hja' hab' ↦ Fin.cases (fun hab0 ↦ absurd hab0 (Fin.not_lt_zero _))
        (fun b' hab'' ↦ ?_) b hab') a hja hab
    simpa using h.2.2 a' b' (Fin.succ_le_succ_iff.mp hja') (Fin.succ_lt_succ_iff.mp hab'')

theorem not_isVShapedAt_zero_prependLast (η : Equiv.Perm (Fin (m + 1))) :
    ¬ IsVShapedAt 0 (prependLast η) := fun h ↦
  Nat.succ_ne_zero m (by simpa using h.val_apply_eq_zero)

@[simp, grind =] theorem isVShaped_prependLast_iff {η : Equiv.Perm (Fin (m + 1))} :
    IsVShaped (prependLast η) ↔ IsVShaped η :=
  ⟨fun ⟨j, hj⟩ ↦ Fin.cases (fun h ↦ absurd h (not_isVShapedAt_zero_prependLast η))
      (fun j' hj' ↦ ⟨j', isVShapedAt_succ_prependLast_iff.mp hj'⟩) j hj,
    fun ⟨j, hj⟩ ↦ ⟨j.succ, isVShapedAt_succ_prependLast_iff.mpr hj⟩⟩

/-- **Inductive Dichotomy for V-Shaped Permutations**: every V-shaped permutation
`ξ : Equiv.Perm (Fin (m + 2))` is either `extendLast η` or `prependLast η` for a V-shaped `η`. -/
theorem IsVShaped.eq_extendLast_or_prependLast {ξ : Equiv.Perm (Fin (m + 2))} (hξ : IsVShaped ξ) :
    (∃ η : Equiv.Perm (Fin (m + 1)), IsVShaped η ∧ ξ = extendLast η) ∨
      (∃ η : Equiv.Perm (Fin (m + 1)), IsVShaped η ∧ ξ = prependLast η) := by
  obtain ⟨j, hj⟩ := hξ; obtain ⟨p, hp⟩ := ξ.surjective (Fin.last (m + 1))
  rcases eq_or_lt_of_le (Fin.zero_le p) with rfl | hp0
  · have heq := (prependLast_unprependLast ξ hp).symm
    exact .inr ⟨unprependLast ξ hp, isVShaped_prependLast_iff.mp (heq ▸ ⟨j, hj⟩), heq⟩
  · rcases eq_or_lt_of_le (Fin.le_last p) with rfl | hpl
    · have heq := (extendLast_unextendLast ξ hp).symm
      exact .inl ⟨unextendLast ξ hp, isVShaped_extendLast_iff.mp (heq ▸ ⟨j, hj⟩), heq⟩
    · rcases le_or_gt p j with hpj | hjp
      · have hlt := hj.lt_of_lt_of_le hp0 hpj; rw [hp] at hlt
        exact absurd hlt (Fin.le_last (ξ 0)).not_gt
      · have hlt := hj.lt_of_le_of_lt hjp.le hpl; rw [hp] at hlt
        exact absurd hlt (Fin.le_last (ξ (Fin.last (m + 1)))).not_gt

/-- Disjointness of the `extendLast` and `prependLast` images of `vShapedFinset (m + 1)`. -/
theorem disjoint_map_extendLast_prependLast (m : ℕ) :
    _root_.Disjoint ((vShapedFinset (m + 1)).map ⟨extendLast, extendLast_injective (m + 1)⟩)
      ((vShapedFinset (m + 1)).map ⟨prependLast, prependLast_injective (m + 1)⟩) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨η₁, _, rfl⟩; rcases Finset.mem_map.mp h₂ with ⟨η₂, _, h⟩
    exact extendLast_ne_prependLast η₁ η₂ h.symm

/-- **Inductive Decomposition of `vShapedFinset (m + 2)`** into `extendLast` and `prependLast`. -/
theorem vShapedFinset_succ_succ (m : ℕ) :
    vShapedFinset (m + 2) =
      ((vShapedFinset (m + 1)).map ⟨extendLast, extendLast_injective (m + 1)⟩).disjUnion
        ((vShapedFinset (m + 1)).map ⟨prependLast, prependLast_injective (m + 1)⟩)
        (disjoint_map_extendLast_prependLast m) := by
  ext ξ; simp only [Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_vShapedFinset_iff]
  refine ⟨fun hξ ↦ hξ.eq_extendLast_or_prependLast.imp
    (fun ⟨η, hη, h⟩ ↦ ⟨η, hη, h.symm⟩) (fun ⟨η, hη, h⟩ ↦ ⟨η, hη, h.symm⟩), ?_⟩
  rintro (⟨η, hη, rfl⟩ | ⟨η, hη, rfl⟩)
  · exact isVShaped_extendLast_iff.mpr hη
  · exact isVShaped_prependLast_iff.mpr hη

/-- Explicit bijection `vShapedFinset (m + 1) ⊕ vShapedFinset (m + 1) ≃ vShapedFinset (m + 2)`
sending `Sum.inl η` to `extendLast η` and `Sum.inr η` to `prependLast η`. -/
def vShapedSuccEquiv (m : ℕ) :
    vShapedFinset (m + 1) ⊕ vShapedFinset (m + 1) ≃ vShapedFinset (m + 2) where
  toFun
    | .inl η => ⟨extendLast η.1,
        mem_vShapedFinset_iff.mpr (isVShaped_extendLast_iff.mpr (mem_vShapedFinset_iff.mp η.2))⟩
    | .inr η => ⟨prependLast η.1,
        mem_vShapedFinset_iff.mpr (isVShaped_prependLast_iff.mpr (mem_vShapedFinset_iff.mp η.2))⟩
  invFun ξ :=
    if hlast : ξ.1 (Fin.last (m + 1)) = Fin.last (m + 1) then
      .inl ⟨unextendLast ξ.1 hlast, by
        rw [mem_vShapedFinset_iff, ← isVShaped_extendLast_iff, extendLast_unextendLast]
        exact mem_vShapedFinset_iff.mp ξ.2⟩
    else
      have hzero : ξ.1 0 = Fin.last (m + 1) := by
        rcases (mem_vShapedFinset_iff.mp ξ.2).eq_extendLast_or_prependLast with
          ⟨η, _, h⟩ | ⟨η, _, h⟩
        · exact absurd (h ▸ extendLast_last η) hlast
        · exact h ▸ prependLast_zero η
      .inr ⟨unprependLast ξ.1 hzero, by
        rw [mem_vShapedFinset_iff, ← isVShaped_prependLast_iff, prependLast_unprependLast]
        exact mem_vShapedFinset_iff.mp ξ.2⟩
  left_inv
    | .inl η => by
        simp only [extendLast_last η.1, ↓reduceDIte, Sum.inl.injEq]
        exact Subtype.ext (extendLast_injective _
          (extendLast_unextendLast (extendLast η.1) (extendLast_last η.1)))
    | .inr η => by
        have hne : prependLast η.1 (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
          rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, prependLast_succ]
          exact (Fin.castSucc_lt_last _).ne
        simp only [hne, ↓reduceDIte, Sum.inr.injEq]
        exact Subtype.ext (prependLast_injective _
          (prependLast_unprependLast (prependLast η.1) (prependLast_zero η.1)))
  right_inv ξ := by
    by_cases hlast : ξ.1 (Fin.last (m + 1)) = Fin.last (m + 1) <;> simp only [hlast, ↓reduceDIte]
    · exact Subtype.ext (extendLast_unextendLast ξ.1 hlast)
    · exact Subtype.ext (prependLast_unprependLast ξ.1 _)

@[simp, grind =] theorem vShapedSuccEquiv_apply_inl (η : vShapedFinset (m + 1)) :
    (vShapedSuccEquiv m (.inl η) : Equiv.Perm (Fin (m + 2))) = extendLast η.1 := by rfl

@[simp, grind =] theorem vShapedSuccEquiv_apply_inr (η : vShapedFinset (m + 1)) :
    (vShapedSuccEquiv m (.inr η) : Equiv.Perm (Fin (m + 2))) = prependLast η.1 := by rfl

/-- Exact cardinality of `vShapedFinset (m + 1)`: `#(vShapedFinset (m + 1)) = 2 ^ m`. -/
@[simp, grind =] theorem card_vShapedFinset (m : ℕ) : #(vShapedFinset (m + 1)) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [vShapedFinset_succ_succ, Finset.card_disjUnion, Finset.card_map, Finset.card_map, ih,
      pow_succ, mul_two]

/-- Exact fiber cardinality: `#(vShapedFinsetAt (m + 1) j) = m.choose j` for all `j`. -/
@[simp, grind =] theorem card_vShapedFinsetAt (m : ℕ) (j : Fin (m + 1)) :
    #(vShapedFinsetAt (m + 1) j) = m.choose j := by
  induction m with
  | zero => rw [Fin.eq_zero j, vShapedFinsetAt_zero]; simp
  | succ m ih =>
    refine Fin.cases (by rw [vShapedFinsetAt_zero]; simp) (Fin.lastCases ?_ fun k ↦ ?_) j
    · change #(vShapedFinsetAt (m + 2) (Fin.last (m + 1))) = (m + 1).choose (m + 1)
      rw [vShapedFinsetAt_last]; simp
    · have hsplit : vShapedFinsetAt (m + 2) k.castSucc.succ =
          ((vShapedFinsetAt (m + 1) k.succ).map ⟨extendLast, extendLast_injective _⟩).disjUnion
            ((vShapedFinsetAt (m + 1) k.castSucc).map ⟨prependLast, prependLast_injective _⟩)
            (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
              rcases Finset.mem_map.mp h₁ with ⟨η₁, _, rfl⟩
              rcases Finset.mem_map.mp h₂ with ⟨η₂, _, h⟩
              exact extendLast_ne_prependLast η₁ η₂ h.symm) := by
        have hcs : k.castSucc.succ = k.succ.castSucc := (Fin.succ_castSucc k).symm
        ext ξ; simp only [Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
          mem_vShapedFinsetAt_iff]
        refine ⟨fun hξ ↦ ?_, fun h ↦ ?_⟩
        · rcases hξ.isVShaped.eq_extendLast_or_prependLast with ⟨η, _, rfl⟩ | ⟨η, _, rfl⟩
          · exact .inl ⟨η, by rwa [hcs, isVShapedAt_castSucc_extendLast_iff] at hξ, rfl⟩
          · exact .inr ⟨η, by rwa [isVShapedAt_succ_prependLast_iff] at hξ, rfl⟩
        · rcases h with ⟨η, hη, rfl⟩ | ⟨η, hη, rfl⟩
          · rwa [hcs, isVShapedAt_castSucc_extendLast_iff]
          · rwa [isVShapedAt_succ_prependLast_iff]
      rw [hsplit, Finset.card_disjUnion, Finset.card_map, Finset.card_map, ih k.succ, ih k.castSucc,
        Fin.val_succ, Fin.val_castSucc, add_comm (m.choose (k + 1)), ← Nat.choose_succ_succ m k]
      rfl

/-- Any V-shaped permutation `ξ : Equiv.Perm (Fin (m + 1))` fixes every index strictly greater than
`ξ 0`. -/
theorem IsVShaped.apply_eq_self_of_apply_zero_lt {ξ : Equiv.Perm (Fin (m + 1))} (hξ : IsVShaped ξ)
    {k : Fin (m + 1)} (hk : ξ 0 < k) : ξ k = k := by
  induction m with
  | zero => rw [Fin.eq_zero k, Fin.eq_zero (ξ 0)] at hk; exact absurd hk (lt_irrefl 0)
  | succ m ih =>
    rcases hξ.eq_extendLast_or_prependLast with ⟨η, hη, rfl⟩ | ⟨η, _, rfl⟩
    · refine Fin.lastCases (fun _ ↦ extendLast_last η) (fun k' hk' ↦ ?_) k hk
      rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, extendLast_castSucc] at hk'
      rw [extendLast_castSucc, ih hη (Fin.castSucc_lt_castSucc_iff.mp hk')]
    · exact absurd (prependLast_zero η ▸ hk) (Fin.le_last k).not_gt

/-- Lift `η : Equiv.Perm (Fin r)` (`r : Fin (m + 1)`) to `Equiv.Perm (Fin (m + 1))` by sending
`0 ↦ r`, `(k + 1) ↦ η k` for `k < r`, and `k ↦ k` for `k > r`. -/
def vShapedTailFixLift :
    ∀ {m : ℕ} (r : Fin (m + 1)), Equiv.Perm (Fin (r : ℕ)) → Equiv.Perm (Fin (m + 1))
  | 0, _, _ => 1
  | p + 1, r, η => Fin.lastCases
      (motive := fun r : Fin (p + 2) ↦ Equiv.Perm (Fin (r : ℕ)) → Equiv.Perm (Fin (p + 2)))
      prependLast (fun r' η' ↦ extendLast (vShapedTailFixLift r' η')) r η

@[simp, grind =] theorem vShapedTailFixLift_last :
    ∀ {m : ℕ} (η : Equiv.Perm (Fin m)), vShapedTailFixLift (Fin.last m) η = prependLast η
  | 0, _ => Equiv.ext fun _ ↦ (Fin.eq_zero (_ : Fin 1)).trans (Fin.eq_zero (_ : Fin 1)).symm
  | _ + 1, _ => by simp [vShapedTailFixLift]

@[simp, grind =] theorem vShapedTailFixLift_castSucc (r : Fin (m + 1))
    (η : Equiv.Perm (Fin (r : ℕ))) :
    vShapedTailFixLift r.castSucc η = extendLast (vShapedTailFixLift r η) := by
  simp [vShapedTailFixLift]

@[simp, grind =] theorem vShapedTailFixLift_zero :
    ∀ {m : ℕ} (r : Fin (m + 1)) (η : Equiv.Perm (Fin (r : ℕ))), vShapedTailFixLift r η 0 = r
  | 0, r, _ => (Fin.eq_zero r).symm
  | p + 1, r, η => Fin.lastCases (motive := fun r ↦ ∀ η, vShapedTailFixLift r η 0 = r)
      (fun _ ↦ by simp) (fun r' η' ↦ by
        rw [vShapedTailFixLift_castSucc, show (0 : Fin (p + 2)) = (0 : Fin (p + 1)).castSucc
          from rfl, extendLast_castSucc, vShapedTailFixLift_zero r' η']) r η

@[grind =] theorem vShapedTailFixLift_succ_castLE :
    ∀ {m : ℕ} (r : Fin (m + 1)) (η : Equiv.Perm (Fin (r : ℕ))) (k : Fin (r : ℕ)),
      vShapedTailFixLift r η (k.succ.castLE (Nat.succ_le_of_lt r.isLt)) =
        (η k).castLE (Nat.le_of_lt r.isLt)
  | 0, r, _, k => by have := r.isLt; have := k.isLt; omega
  | _ + 1, r, η, k => Fin.lastCases
      (motive := fun r ↦ ∀ η k, vShapedTailFixLift r η
        (k.succ.castLE (Nat.succ_le_of_lt r.isLt)) = (η k).castLE (Nat.le_of_lt r.isLt))
      (fun η' k' ↦ by rw [vShapedTailFixLift_last]; exact prependLast_succ η' k')
      (fun r' η' k' ↦ by
        rw [vShapedTailFixLift_castSucc]
        change extendLast (vShapedTailFixLift r' η')
          (k'.succ.castLE (Nat.succ_le_of_lt r'.isLt)).castSucc =
          ((η' k').castLE (Nat.le_of_lt r'.isLt)).castSucc
        rw [extendLast_castSucc, vShapedTailFixLift_succ_castLE r' η' k']) r η k

@[simp, grind =] theorem vShapedTailFixLift_of_gt :
    ∀ {m : ℕ} (r : Fin (m + 1)) (η : Equiv.Perm (Fin (r : ℕ))) {k : Fin (m + 1)},
      r < k → vShapedTailFixLift r η k = k
  | 0, r, _, k, hk => by rw [Fin.eq_zero r, Fin.eq_zero k] at hk; exact absurd hk (lt_irrefl 0)
  | _ + 1, r, η, k, hk => Fin.lastCases
      (motive := fun r ↦ ∀ η, r < k → vShapedTailFixLift r η k = k)
      (fun _ hkl ↦ absurd hkl (Fin.le_last k).not_gt)
      (fun r' η' hkr ↦ by
        rw [vShapedTailFixLift_castSucc]
        refine Fin.lastCases (fun _ ↦ extendLast_last _) (fun k' hkr' ↦ ?_) k hkr
        rw [extendLast_castSucc,
          vShapedTailFixLift_of_gt r' η' (Fin.castSucc_lt_castSucc_iff.mp hkr')]) r η hk

theorem vShapedTailFixLift_injective (r : Fin (m + 1)) :
    Function.Injective (vShapedTailFixLift r) := fun _ _ h ↦ by
  ext k; have hk := congrArg (fun ξ ↦ ξ (k.succ.castLE (Nat.succ_le_of_lt r.isLt))) h
  rw [vShapedTailFixLift_succ_castLE, vShapedTailFixLift_succ_castLE] at hk
  simpa using congrArg Fin.val hk

theorem val_symm_zero_vShapedTailFixLift :
    ∀ {m : ℕ} {r : Fin (m + 1)} (hr : r ≠ 0) (η : Equiv.Perm (Fin (r : ℕ))),
      ((vShapedTailFixLift r η).symm 0 : ℕ) =
        (η.symm ⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr)⟩ : ℕ) + 1
  | 0, r, hr, _ => absurd (Fin.eq_zero r) hr
  | _ + 1, r, hr, η => Fin.lastCases
      (motive := fun r ↦ ∀ (hr : r ≠ 0) (η : Equiv.Perm (Fin (r : ℕ))),
        ((vShapedTailFixLift r η).symm 0 : ℕ) =
          (η.symm ⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr)⟩ : ℕ) + 1)
      (fun _ _ ↦ by rw [vShapedTailFixLift_last, prependLast_symm_zero]; rfl)
      (fun r' hr' η' ↦ by
        have hr'0 : r' ≠ 0 := fun h0 ↦ hr' (by simp [h0])
        rw [vShapedTailFixLift_castSucc r' η', extendLast_symm_zero, Fin.val_castSucc,
          val_symm_zero_vShapedTailFixLift hr'0 η']) r hr η

theorem isVShaped_vShapedTailFixLift_iff :
    ∀ {m : ℕ} {r : Fin (m + 1)} (_ : r ≠ 0) {η : Equiv.Perm (Fin (r : ℕ))},
      IsVShaped (vShapedTailFixLift r η) ↔ IsVShaped η
  | 0, r, hr, _ => absurd (Fin.eq_zero r) hr
  | _ + 1, r, hr, _ => Fin.lastCases
      (motive := fun r ↦ ∀ (_ : r ≠ 0) {η : Equiv.Perm (Fin (r : ℕ))},
        IsVShaped (vShapedTailFixLift r η) ↔ IsVShaped η)
      (fun _ {_} ↦ by rw [vShapedTailFixLift_last, isVShaped_prependLast_iff])
      (fun r' hr' {_} ↦ by
        rw [vShapedTailFixLift_castSucc, isVShaped_extendLast_iff,
          isVShaped_vShapedTailFixLift_iff (fun h0 ↦ hr' (by simp [h0]))]) r hr

private def unvShapedTailFixLift :
    ∀ {m : ℕ} (r : Fin (m + 1)) (ξ : Equiv.Perm (Fin (m + 1))),
      IsVShaped ξ → ξ 0 = r → Equiv.Perm (Fin (r : ℕ))
  | 0, _, _, _, _ => 1
  | _ + 1, r, ξ, hξ, h0 => Fin.lastCases (motive := fun r ↦ ξ 0 = r → Equiv.Perm (Fin (r : ℕ)))
      (fun hl ↦ unprependLast ξ hl)
      (fun r' hc ↦
        have hlast := hξ.apply_eq_self_of_apply_zero_lt (hc ▸ Fin.castSucc_lt_last r')
        unvShapedTailFixLift r' (unextendLast ξ hlast)
          (isVShaped_extendLast_iff.mp ((extendLast_unextendLast ξ hlast).symm ▸ hξ))
          (Fin.castSucc_inj.mp (by
            rw [← extendLast_castSucc (unextendLast ξ hlast) 0, extendLast_unextendLast]
            exact hc))) r h0

private lemma vShapedTailFixLift_unvShapedTailFixLift :
    ∀ {m : ℕ} {r : Fin (m + 1)} (_ : r ≠ 0) (ξ : Equiv.Perm (Fin (m + 1)))
      (hξ : IsVShaped ξ) (h0 : ξ 0 = r),
      vShapedTailFixLift r (unvShapedTailFixLift r ξ hξ h0) = ξ
  | 0, r, hr, _, _, _ => absurd (Fin.eq_zero r) hr
  | _ + 1, r, hr, ξ, hξ, h0 => Fin.lastCases
      (motive := fun r ↦ ∀ (_ : r ≠ 0) (h0 : ξ 0 = r),
        vShapedTailFixLift r (unvShapedTailFixLift r ξ hξ h0) = ξ)
      (fun _ _ ↦ by
        unfold unvShapedTailFixLift
        rw [Fin.lastCases_last, vShapedTailFixLift_last, prependLast_unprependLast])
      (fun r' hr' _ ↦ by
        unfold unvShapedTailFixLift
        rw [Fin.lastCases_castSucc, vShapedTailFixLift_castSucc,
          vShapedTailFixLift_unvShapedTailFixLift (fun h0' ↦ hr' (by simp [h0'])),
          extendLast_unextendLast]) r hr h0

/-- For `r ≠ 0`, `{ξ ∈ vShapedFinset (m + 1) | ξ 0 = r}` is the image of `vShapedFinset r` under
`vShapedTailFixLift r`. -/
theorem vShapedFinset_filter_apply_zero_eq {r : Fin (m + 1)} (hr : r ≠ 0) :
    (vShapedFinset (m + 1)).filter (fun ξ ↦ ξ 0 = r) =
      (vShapedFinset (r : ℕ)).map ⟨vShapedTailFixLift r, vShapedTailFixLift_injective r⟩ := by
  ext ξ; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_vShapedFinset_iff]
  refine ⟨fun ⟨hξ, h0⟩ ↦ ⟨unvShapedTailFixLift r ξ hξ h0, (isVShaped_vShapedTailFixLift_iff hr).mp
      ((vShapedTailFixLift_unvShapedTailFixLift hr ξ hξ h0).symm ▸ hξ),
    vShapedTailFixLift_unvShapedTailFixLift hr ξ hξ h0⟩, ?_⟩
  rintro ⟨η, hη, rfl⟩
  exact ⟨(isVShaped_vShapedTailFixLift_iff hr).mpr hη, vShapedTailFixLift_zero r η⟩

/-- Explicit bijection between `vShapedFinset r` and `{ξ ∈ vShapedFinset (m + 1) | ξ 0 = r}` for
`r ≠ 0`, given by `vShapedTailFixLift r`. -/
def vShapedFilterZeroEqEquiv (r : Fin (m + 1)) (hr : r ≠ 0) :
    vShapedFinset (r : ℕ) ≃
      {ξ : Equiv.Perm (Fin (m + 1)) // ξ ∈ vShapedFinset (m + 1) ∧ ξ 0 = r} where
  toFun η := ⟨vShapedTailFixLift r η.1, mem_vShapedFinset_iff.mpr
    ((isVShaped_vShapedTailFixLift_iff hr).mpr (mem_vShapedFinset_iff.mp η.2)),
    vShapedTailFixLift_zero r η.1⟩
  invFun ξ := ⟨unvShapedTailFixLift r ξ.1 (mem_vShapedFinset_iff.mp ξ.2.1) ξ.2.2, by
    rw [mem_vShapedFinset_iff, ← isVShaped_vShapedTailFixLift_iff hr,
      vShapedTailFixLift_unvShapedTailFixLift hr]; exact mem_vShapedFinset_iff.mp ξ.2.1⟩
  left_inv η := Subtype.ext <| vShapedTailFixLift_injective r <|
    vShapedTailFixLift_unvShapedTailFixLift hr (vShapedTailFixLift r η.1)
      ((isVShaped_vShapedTailFixLift_iff hr).mpr (mem_vShapedFinset_iff.mp η.2))
      (vShapedTailFixLift_zero r η.1)
  right_inv ξ := Subtype.ext <|
    vShapedTailFixLift_unvShapedTailFixLift hr ξ.1 (mem_vShapedFinset_iff.mp ξ.2.1) ξ.2.2

@[simp, grind =] theorem vShapedFilterZeroEqEquiv_apply (r : Fin (m + 1)) (hr : r ≠ 0)
    (η : vShapedFinset (r : ℕ)) :
    (vShapedFilterZeroEqEquiv r hr η : Equiv.Perm (Fin (m + 1))) = vShapedTailFixLift r η.1 := by
  rfl

end InductiveAndTailFixing

end Equiv.Perm

/-! ### Part 2: Associative Right-Nested Commutators -/

namespace Ring

section IteratedCommutatorRight

variable {A : Type*} [Ring A]

/-- Right-nested associative commutator `[a_{n - 1}, […, [a_1, a_0]…]]` in an associative ring `A`,
sending `Fin 0 → A` to `0`, `Fin 1 → A` to `a 0`, and `Fin (m + 2) → A` to
`a (Fin.last (m + 1)) * iteratedCommutatorRight (Fin.init a) -
  iteratedCommutatorRight (Fin.init a) * a (Fin.last (m + 1))`. -/
def iteratedCommutatorRight : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 0
  | 1, a => a 0
  | _ + 2, a => a (Fin.last _) * iteratedCommutatorRight (Fin.init a) -
      iteratedCommutatorRight (Fin.init a) * a (Fin.last _)

@[simp, grind =] theorem iteratedCommutatorRight_zero (a : Fin 0 → A) :
    iteratedCommutatorRight a = 0 := by rfl

@[simp, grind =] theorem iteratedCommutatorRight_one (a : Fin 1 → A) :
    iteratedCommutatorRight a = a 0 := by rfl

theorem iteratedCommutatorRight_succ_succ {m : ℕ} (a : Fin (m + 2) → A) :
    iteratedCommutatorRight a = a (Fin.last (m + 1)) * iteratedCommutatorRight (Fin.init a) -
      iteratedCommutatorRight (Fin.init a) * a (Fin.last (m + 1)) := by rfl

@[simp, grind =] theorem iteratedCommutatorRight_two (a : Fin 2 → A) :
    iteratedCommutatorRight a = a 1 * a 0 - a 0 * a 1 := by rfl

@[simp, grind =] theorem iteratedCommutatorRight_snoc_succ {m : ℕ} (a : Fin (m + 1) → A) (x : A) :
    iteratedCommutatorRight (Fin.snoc a x) =
      x * iteratedCommutatorRight a - iteratedCommutatorRight a * x := by
  rw [iteratedCommutatorRight_succ_succ, Fin.snoc_last, Fin.init_snoc]

theorem iteratedCommutatorRight_snoc {n : ℕ} (hn : 1 ≤ n) (a : Fin n → A) (x : A) :
    iteratedCommutatorRight (Fin.snoc a x) =
      x * iteratedCommutatorRight a - iteratedCommutatorRight a * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact iteratedCommutatorRight_snoc_succ a x

/-- Every ring homomorphism preserves `Ring.iteratedCommutatorRight`. -/
@[simp, grind =] theorem map_iteratedCommutatorRight {B F : Type*} [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) : ∀ {n : ℕ} (a : Fin n → A),
    f (iteratedCommutatorRight a) = iteratedCommutatorRight (f ∘ a)
  | 0, _ => map_zero f
  | 1, _ => rfl
  | _ + 2, a => by
      rw [iteratedCommutatorRight_succ_succ, iteratedCommutatorRight_succ_succ, map_sub, map_mul,
        map_mul, map_iteratedCommutatorRight f (Fin.init a)]; rfl

/-- **Associative V-Shaped Expansion**: in any associative ring `A`, `iteratedCommutatorRight a`
equals `∑ ξ ∈ vShapedFinset (m + 1), (-1) ^ (ξ.symm 0) • a_{ξ m} ⋯ a_{ξ 0}`. -/
theorem iteratedCommutatorRight_eq_sum_vShaped {m : ℕ} (a : Fin (m + 1) → A) :
    iteratedCommutatorRight a =
      ∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
        (-1 : ℤ) ^ (ξ.symm 0 : ℕ) • (List.ofFn fun k : Fin (m + 1) ↦ a (ξ k.rev)).prod := by
  induction m with
  | zero =>
    rw [iteratedCommutatorRight_one, Equiv.Perm.vShapedFinset_one, Finset.sum_singleton]; simp
  | succ m ih =>
    rw [iteratedCommutatorRight_succ_succ, ih (Fin.init a), Equiv.Perm.vShapedFinset_succ_succ,
      Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map, Finset.mul_sum, Finset.sum_mul,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    · refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hprod : (List.ofFn fun k : Fin (m + 2) ↦ a (Equiv.Perm.extendLast η k.rev)).prod =
          a (Fin.last (m + 1)) * (List.ofFn fun i : Fin (m + 1) ↦ Fin.init a (η i.rev)).prod := by
        rw [List.ofFn_succ, List.prod_cons, Fin.rev_zero, Equiv.Perm.extendLast_last]
        exact congrArg (a (Fin.last (m + 1)) * ·) (congrArg List.prod (congrArg List.ofFn
          (funext fun i ↦ by rw [Fin.rev_succ, Equiv.Perm.extendLast_castSucc, Fin.init])))
      rw [Function.Embedding.coeFn_mk, Equiv.Perm.extendLast_symm_zero, Fin.val_castSucc, hprod,
        mul_smul_comm]
    · refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hprod : (List.ofFn fun k : Fin (m + 2) ↦ a (Equiv.Perm.prependLast η k.rev)).prod =
          (List.ofFn fun i : Fin (m + 1) ↦ Fin.init a (η i.rev)).prod * a (Fin.last (m + 1)) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
          Fin.rev_last, Equiv.Perm.prependLast_zero]
        exact congrArg (· * a (Fin.last (m + 1))) (congrArg List.prod (congrArg List.ofFn
          (funext fun i ↦ by rw [Fin.rev_castSucc, Equiv.Perm.prependLast_succ, Fin.init])))
      rw [Function.Embedding.coeFn_mk, Equiv.Perm.prependLast_symm_zero, Fin.val_succ, pow_succ,
        mul_neg, mul_one, neg_smul, hprod, smul_mul_assoc]

end IteratedCommutatorRight

end Ring

/-! ### Part 3: Right-Nested Lie Brackets and Blessenohl–Laue Generalized Jacobi Identities -/

namespace LieRing

section IteratedBracketRight

variable {L : Type*} [LieRing L]

/-- Right-nested iterated Lie bracket `[g_{n - 1}, […, [g_1, g_0]…]]` in a Lie ring `L`, sending
`Fin 0 → L` to `0`, `Fin 1 → L` to `g 0`, and `Fin (m + 2) → L` to
`⁅g (Fin.last (m + 1)), iteratedBracketRight (Fin.init g)⁆`. -/
def iteratedBracketRight : ∀ {n : ℕ}, (Fin n → L) → L
  | 0, _ => 0
  | 1, g => g 0
  | _ + 2, g => ⁅g (Fin.last _), iteratedBracketRight (Fin.init g)⁆

@[simp, grind =] theorem iteratedBracketRight_zero (g : Fin 0 → L) :
    iteratedBracketRight g = 0 := by rfl

@[simp, grind =] theorem iteratedBracketRight_one (g : Fin 1 → L) :
    iteratedBracketRight g = g 0 := by rfl

theorem iteratedBracketRight_succ_succ {m : ℕ} (g : Fin (m + 2) → L) :
    iteratedBracketRight g = ⁅g (Fin.last (m + 1)), iteratedBracketRight (Fin.init g)⁆ := by rfl

@[simp, grind =] theorem iteratedBracketRight_two (g : Fin 2 → L) :
    iteratedBracketRight g = ⁅g 1, g 0⁆ := by rfl

@[simp, grind =] theorem iteratedBracketRight_three (g : Fin 3 → L) :
    iteratedBracketRight g = ⁅g 2, ⁅g 1, g 0⁆⁆ := by rfl

@[simp, grind =] theorem iteratedBracketRight_snoc_succ {m : ℕ} (g : Fin (m + 1) → L) (x : L) :
    iteratedBracketRight (Fin.snoc g x) = ⁅x, iteratedBracketRight g⁆ := by
  rw [iteratedBracketRight_succ_succ, Fin.snoc_last, Fin.init_snoc]

theorem iteratedBracketRight_snoc {n : ℕ} (hn : 1 ≤ n) (g : Fin n → L) (x : L) :
    iteratedBracketRight (Fin.snoc g x) = ⁅x, iteratedBracketRight g⁆ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact iteratedBracketRight_snoc_succ g x

omit [LieRing L] in
private lemma init_update_last {m : ℕ} [DecidableEq (Fin (m + 2))] (g : Fin (m + 2) → L) (u : L) :
    Fin.init (Function.update g (Fin.last (m + 1)) u) = Fin.init g := by
  ext k; exact Function.update_of_ne (Fin.castSucc_ne_last k) u g

omit [LieRing L] in
private lemma init_update_castSucc {m : ℕ} [DecidableEq (Fin (m + 2))] [DecidableEq (Fin (m + 1))]
    (g : Fin (m + 2) → L) (j : Fin (m + 1)) (u : L) :
    Fin.init (Function.update g j.castSucc u) = Function.update (Fin.init g) j u := by
  ext k; by_cases hk : k = j
  · subst hk; simp [Fin.init]
  · simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne (Fin.castSucc_inj.not.mpr hk)]

/-- Vanishing of `LieRing.iteratedBracketRight` when any coordinate is `0`. -/
@[simp, grind =] theorem iteratedBracketRight_update_zero :
    ∀ {n : ℕ} [DecidableEq (Fin n)] (g : Fin n → L) (i : Fin n),
      iteratedBracketRight (Function.update g i 0) = 0
  | 0, _, _, i => Fin.elim0 i
  | 1, _, _, i => by rw [Subsingleton.elim i 0]; simp
  | _ + 2, _, g, i => Fin.lastCases (by simp [iteratedBracketRight_succ_succ, init_update_last])
      (fun j ↦ by
        rw [iteratedBracketRight_succ_succ, Function.update_of_ne (Fin.castSucc_ne_last j).symm,
          init_update_castSucc, iteratedBracketRight_update_zero (Fin.init g) j, lie_zero]) i

/-- Slot-wise additivity of `LieRing.iteratedBracketRight`. -/
@[simp, grind =] theorem iteratedBracketRight_update_add :
    ∀ {n : ℕ} [DecidableEq (Fin n)] (g : Fin n → L) (i : Fin n) (x y : L),
      iteratedBracketRight (Function.update g i (x + y)) =
        iteratedBracketRight (Function.update g i x) + iteratedBracketRight (Function.update g i y)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | 1, _, _, i, _, _ => by rw [Subsingleton.elim i 0]; simp
  | _ + 2, _, g, i, x, y =>
      Fin.lastCases (by simp [iteratedBracketRight_succ_succ, init_update_last, add_lie])
        (fun j ↦ by
          simp only [iteratedBracketRight_succ_succ,
            Function.update_of_ne (Fin.castSucc_ne_last j).symm, init_update_castSucc]
          rw [iteratedBracketRight_update_add (Fin.init g) j x y, lie_add]) i

/-- Slot-wise scalar linearity of `LieRing.iteratedBracketRight` over any `[CommRing R]`. -/
@[simp, grind =] theorem iteratedBracketRight_update_smul {R : Type*} [CommRing R]
    [LieAlgebra R L] : ∀ {n : ℕ} [DecidableEq (Fin n)] (g : Fin n → L) (i : Fin n) (c : R) (x : L),
      iteratedBracketRight (Function.update g i (c • x)) =
        c • iteratedBracketRight (Function.update g i x)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | 1, _, _, i, _, _ => by rw [Subsingleton.elim i 0]; simp
  | _ + 2, _, g, i, c, x =>
      Fin.lastCases (by simp [iteratedBracketRight_succ_succ, init_update_last, smul_lie])
        (fun j ↦ by
          simp only [iteratedBracketRight_succ_succ,
            Function.update_of_ne (Fin.castSucc_ne_last j).symm, init_update_castSucc]
          rw [iteratedBracketRight_update_smul (Fin.init g) j c x, lie_smul]) i

end IteratedBracketRight

end LieRing

namespace LieHom

/-- Every Lie algebra homomorphism preserves `LieRing.iteratedBracketRight`. -/
@[simp, grind =] theorem map_iteratedBracketRight {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁]
    [LieRing L₂] [LieAlgebra R L₁] [LieAlgebra R L₂] (f : L₁ →ₗ⁅R⁆ L₂) :
    ∀ {n : ℕ} (g : Fin n → L₁),
      f (LieRing.iteratedBracketRight g) = LieRing.iteratedBracketRight (f ∘ g)
  | 0, _ => f.map_zero
  | 1, _ => rfl
  | _ + 2, g => by
      rw [LieRing.iteratedBracketRight_succ_succ, LieRing.iteratedBracketRight_succ_succ,
        f.map_lie, map_iteratedBracketRight f (Fin.init g)]; rfl

end LieHom

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The adjoint representation `LieAlgebra.ad R L` intertwines `LieRing.iteratedBracketRight` in `L`
with `Ring.iteratedCommutatorRight` in `Module.End R L`. -/
@[grind =] theorem ad_iteratedBracketRight {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] : ∀ {n : ℕ} (g : Fin n → L),
      (ad R L (LieRing.iteratedBracketRight g) : Module.End R L) =
        Ring.iteratedCommutatorRight (fun i ↦ (ad R L (g i) : Module.End R L))
  | 0, _ => (ad R L).map_zero
  | 1, _ => rfl
  | _ + 2, g => by
      rw [LieRing.iteratedBracketRight_succ_succ, Ring.iteratedCommutatorRight_succ_succ,
        (ad R L).map_lie, ad_iteratedBracketRight (Fin.init g),
        LieRing.of_associative_ring_bracket]; rfl

end LieAlgebra

namespace LieRing

section BlessenohlLaue

private lemma end_list_ofFn_ad_prod_apply {L : Type*} [LieRing L] :
    ∀ {q : ℕ} (u : Fin q → L) (x : L),
      ((List.ofFn fun k : Fin q ↦ (LieAlgebra.ad ℤ L (u k) : Module.End ℤ L)).prod) x =
        iteratedBracketRight (Fin.cons (α := fun _ ↦ L) x (fun k ↦ u k.rev))
  | 0, _, _ => rfl
  | r + 1, u, x => by
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, LieAlgebra.ad_apply,
        end_list_ofFn_ad_prod_apply (fun k : Fin r ↦ u k.succ) x, iteratedBracketRight_succ_succ]
      have hlast :
          Fin.cons (α := fun _ ↦ L) x (fun k : Fin (r + 1) ↦ u k.rev) (Fin.last (r + 1)) =
            u 0 := by
        change Fin.cons (α := fun _ ↦ L) x (fun k : Fin (r + 1) ↦ u k.rev) (Fin.last r).succ = u 0
        rw [Fin.cons_succ, Fin.rev_last]
      have hinit : Fin.init (Fin.cons (α := fun _ ↦ L) x (fun k : Fin (r + 1) ↦ u k.rev)) =
          Fin.cons (α := fun _ ↦ L) x (fun k : Fin r ↦ u k.rev.succ) := by
        ext i; refine Fin.cases rfl (fun k ↦ ?_) i
        change Fin.cons (α := fun _ ↦ L) x (fun k : Fin (r + 1) ↦ u k.rev) k.succ.castSucc =
          u k.rev.succ
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.rev_castSucc]
      rw [hlast, hinit]

private lemma iteratedBracketRight_add_sum_vShapedTailFixLift_eq_zero {L : Type*} [LieRing L] :
    ∀ {m : ℕ} (h : Fin (m + 1) → L) {r : Fin (m + 1)} (hr : r ≠ 0),
      iteratedBracketRight h +
        ∑ η ∈ Equiv.Perm.vShapedFinset (r : ℕ),
          (-1 : ℤ) ^ (η.symm ⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr)⟩ : ℕ) •
            iteratedBracketRight (h ∘ Equiv.Perm.vShapedTailFixLift r η) = 0
  | 0, _, r, hr => absurd (Fin.eq_zero r) hr
  | p + 1, h, r, hr =>
      Fin.lastCases (fun hr_last ↦ by
        have hexp : iteratedBracketRight h = -∑ η ∈ Equiv.Perm.vShapedFinset (p + 1),
              (-1 : ℤ) ^ (η.symm 0 : ℕ) • iteratedBracketRight (h ∘ Equiv.Perm.prependLast η) := by
          rw [iteratedBracketRight_succ_succ, ← lie_skew (h (Fin.last (p + 1))),
            ← LieAlgebra.ad_apply (R := ℤ), LieAlgebra.ad_iteratedBracketRight,
            Ring.iteratedCommutatorRight_eq_sum_vShaped, LinearMap.sum_apply]
          congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [LinearMap.smul_apply, end_list_ofFn_ad_prod_apply]
          congr 2; ext i; exact Fin.cases (by simp) (fun k ↦ by simp [Fin.init]) i
        have hsum : ∑ η ∈ Equiv.Perm.vShapedFinset (Fin.last (p + 1) : ℕ),
              (-1 : ℤ) ^ (η.symm ⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr_last)⟩ : ℕ) •
                iteratedBracketRight (h ∘ Equiv.Perm.vShapedTailFixLift (Fin.last (p + 1)) η) =
            ∑ η ∈ Equiv.Perm.vShapedFinset (p + 1),
              (-1 : ℤ) ^ (η.symm 0 : ℕ) • iteratedBracketRight (h ∘ Equiv.Perm.prependLast η) :=
          Finset.sum_congr rfl fun η _ ↦ by
            have h0 : (⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr_last)⟩ :
                Fin (Fin.last (p + 1) : ℕ)) = (0 : Fin (p + 1)) := rfl
            rw [h0, Equiv.Perm.vShapedTailFixLift_last]
        rw [hexp, hsum, neg_add_cancel])
      (fun r' hr' ↦ by
        have hr'0 : r' ≠ 0 := fun h0 ↦ hr' (by simp [h0])
        have hcomp : ∀ η : Equiv.Perm (Fin (r' : ℕ)),
            iteratedBracketRight (h ∘ Equiv.Perm.vShapedTailFixLift r'.castSucc η) =
              ⁅h (Fin.last (p + 1)),
                iteratedBracketRight (Fin.init h ∘ Equiv.Perm.vShapedTailFixLift r' η)⁆ :=
          fun η ↦ by
            rw [Equiv.Perm.vShapedTailFixLift_castSucc, iteratedBracketRight_succ_succ]; congr 1
            · simp
            · congr 1; ext k; simp [Fin.init]
        rw [iteratedBracketRight_succ_succ]
        trans ⁅h (Fin.last (p + 1)), iteratedBracketRight (Fin.init h) +
          ∑ η ∈ Equiv.Perm.vShapedFinset (r' : ℕ),
            (-1 : ℤ) ^ (η.symm ⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr'0)⟩ : ℕ) •
              iteratedBracketRight (Fin.init h ∘ Equiv.Perm.vShapedTailFixLift r' η)⁆
        · rw [lie_add, lie_sum]; congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
          have h0 : (⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr')⟩ :
              Fin (r'.castSucc : ℕ)) =
              (⟨0, Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hr'0)⟩ : Fin (r' : ℕ)) := rfl
          rw [h0, hcomp η, lie_zsmul]
        · rw [iteratedBracketRight_add_sum_vShapedTailFixLift_eq_zero (Fin.init h) hr'0,
            lie_zero]) r hr

/-- **Blessenohl–Laue Generalized Jacobi Identity**: in any Lie ring `L`, for every tuple
`g : Fin (m + 1) → L` and every permutation `σ : Equiv.Perm (Fin (m + 1))`,
`iteratedBracketRight (g ∘ σ)` plus the signed sum over V-shaped permutations `ξ` satisfying
`σ (ξ 0) = 0` vanishes. -/
theorem blessenohl_laue_identity {L : Type*} [LieRing L] {m : ℕ} (g : Fin (m + 1) → L)
    (σ : Equiv.Perm (Fin (m + 1))) :
    iteratedBracketRight (g ∘ σ) +
      ∑ ξ ∈ (Equiv.Perm.vShapedFinset (m + 1)).filter (fun ξ ↦ σ (ξ 0) = 0),
        (-1 : ℤ) ^ ((ξ.symm 0 : ℕ) + 1) • iteratedBracketRight (g ∘ σ ∘ ξ) = 0 := by
  by_cases hσ : σ 0 = 0
  · have hfilt : (Equiv.Perm.vShapedFinset (m + 1)).filter (fun ξ ↦ σ (ξ 0) = 0) = {1} := by
      ext ξ; simp only [Finset.mem_filter, Equiv.Perm.mem_vShapedFinset_iff, Finset.mem_singleton,
        σ.injective.eq_iff' hσ]
      exact ⟨fun ⟨hξ, h0⟩ ↦ hξ.apply_zero_eq_zero_iff.mp h0,
        fun h1 ↦ ⟨h1 ▸ Equiv.Perm.isVShaped_one, by simp [h1]⟩⟩
    rw [hfilt, Finset.sum_singleton,
      show ((1 : Equiv.Perm (Fin (m + 1))).symm 0 : ℕ) = 0 from Fin.val_zero (m + 1)]; simp
  · let r : Fin (m + 1) := σ.symm 0
    have hr : r ≠ 0 := fun hr0 ↦ hσ (by simpa [r, hr0] using σ.apply_symm_apply 0)
    have hfilt : (Equiv.Perm.vShapedFinset (m + 1)).filter (fun ξ ↦ σ (ξ 0) = 0) =
        (Equiv.Perm.vShapedFinset (m + 1)).filter (fun ξ ↦ ξ 0 = r) :=
      Finset.filter_congr fun _ _ ↦ σ.eq_symm_apply.symm
    rw [hfilt, Equiv.Perm.vShapedFinset_filter_apply_zero_eq hr, Finset.sum_map,
      ← iteratedBracketRight_add_sum_vShapedTailFixLift_eq_zero (g ∘ σ) hr]
    congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Function.Embedding.coeFn_mk, Equiv.Perm.val_symm_zero_vShapedTailFixLift hr η, pow_succ,
      pow_succ, mul_assoc]; simp; rfl

/-- Solved form of `blessenohl_laue_identity` in an `R`-Lie algebra, valid for all permutations
`σ : Equiv.Perm (Fin (m + 1))`. -/
theorem iteratedBracketRight_comp_perm_eq_sum_vShaped {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {m : ℕ} (g : Fin (m + 1) → L) (σ : Equiv.Perm (Fin (m + 1))) :
    iteratedBracketRight (g ∘ σ) =
      ∑ ξ ∈ (Equiv.Perm.vShapedFinset (m + 1)).filter (fun ξ ↦ σ (ξ 0) = 0),
        (-1 : R) ^ (ξ.symm 0 : ℕ) • iteratedBracketRight (g ∘ σ ∘ ξ) := by
  rw [eq_neg_of_add_eq_zero_left (blessenohl_laue_identity g σ), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [pow_succ, mul_neg, mul_one, neg_smul, neg_neg, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- **Reduced Blessenohl–Laue Expansion for `σ 0 ≠ 0`**: when `σ 0 ≠ 0`, `1` is excluded from
`{ξ ∈ vShapedFinset (m + 1) | σ (ξ 0) = 0}`, expressing `iteratedBracketRight (g ∘ σ)` strictly in
terms of non-identity V-shaped permutations `ξ ≠ 1` with `(σ * ξ) 0 = 0`. -/
theorem iteratedBracketRight_comp_perm_eq_sum_vShaped_erase_one {L : Type*} [LieRing L] {m : ℕ}
    (g : Fin (m + 1) → L) {σ : Equiv.Perm (Fin (m + 1))} (hσ : σ 0 ≠ 0) :
    iteratedBracketRight (g ∘ σ) =
      ∑ ξ ∈ ((Equiv.Perm.vShapedFinset (m + 1)).erase 1).filter (fun ξ ↦ σ (ξ 0) = 0),
        (-1 : ℤ) ^ (ξ.symm 0 : ℕ) • iteratedBracketRight (g ∘ σ ∘ ξ) := by
  rw [iteratedBracketRight_comp_perm_eq_sum_vShaped (R := ℤ) g σ]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ξ; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hξ, h0⟩ ↦ ⟨⟨fun h1 ↦ hσ (by simpa [h1] using h0), hξ⟩, h0⟩,
    fun ⟨⟨_, hξ⟩, h0⟩ ↦ ⟨hξ, h0⟩⟩

/-- **First-Index-Fixing Spanning**: over any commutative ring `R`, the `R`-submodule spanned by
all `n!` permuted right-nested Lie brackets `iteratedBracketRight (g ∘ σ)` coincides with the
`R`-submodule spanned by the `(n - 1)!` brackets with `σ 0 = 0`. -/
theorem span_range_iteratedBracketRight_comp_perm_eq_fixZero {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {m : ℕ} (g : Fin (m + 1) → L) :
    Submodule.span R
        (Set.range fun σ : Equiv.Perm (Fin (m + 1)) ↦ iteratedBracketRight (g ∘ σ)) =
      Submodule.span R
        ((fun σ : Equiv.Perm (Fin (m + 1)) ↦ iteratedBracketRight (g ∘ σ)) '' {σ | σ 0 = 0}) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
  rintro _ ⟨σ, rfl⟩; dsimp only
  rw [SetLike.mem_coe, iteratedBracketRight_comp_perm_eq_sum_vShaped (R := R) g σ]
  exact Submodule.sum_mem _ fun ξ hξ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨σ * ξ, (Finset.mem_filter.mp hξ).2, rfl⟩)

/-- **Weighted Symmetric Sum Reduction**: any `R`-weighted sum of `iteratedBracketRight (g ∘ σ)`
over all `σ : Equiv.Perm (Fin (m + 1))` collapses to `{σ | σ 0 = 0}` with V-shaped alternating
weight `∑ ξ ∈ vShapedFinset (m + 1), (-1) ^ (ξ.symm 0) * w (σ * ξ⁻¹)`. -/
theorem sum_perm_smul_iteratedBracketRight_eq_fixZero {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {m : ℕ} (g : Fin (m + 1) → L) (w : Equiv.Perm (Fin (m + 1)) → R) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), w σ • iteratedBracketRight (g ∘ σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0),
        (∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
          (-1 : R) ^ (ξ.symm 0 : ℕ) * w (σ * ξ⁻¹)) • iteratedBracketRight (g ∘ σ) := by
  calc
    ∑ τ : Equiv.Perm (Fin (m + 1)), w τ • iteratedBracketRight (g ∘ τ)
      = ∑ τ : Equiv.Perm (Fin (m + 1)), ∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
          if τ (ξ 0) = 0 then
            ((-1 : R) ^ (ξ.symm 0 : ℕ) * w τ) • iteratedBracketRight (g ∘ ⇑(τ * ξ)) else 0 := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        nth_rw 1 [iteratedBracketRight_comp_perm_eq_sum_vShaped (R := R) g τ]
        rw [Finset.smul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        split_ifs
        · rw [smul_smul, mul_comm]; rfl
        · rfl
    _ = ∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1), ∑ τ : Equiv.Perm (Fin (m + 1)),
          if (τ * ξ) 0 = 0 then
            ((-1 : R) ^ (ξ.symm 0 : ℕ) * w τ) • iteratedBracketRight (g ∘ ⇑(τ * ξ))
          else 0 := Finset.sum_comm
    _ = ∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0),
            ((-1 : R) ^ (ξ.symm 0 : ℕ) * w (σ * ξ⁻¹)) • iteratedBracketRight (g ∘ σ) := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_; rw [Finset.sum_filter]
        refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
          (Equiv.sum_comp (Equiv.mulRight ξ) fun σ : Equiv.Perm (Fin (m + 1)) ↦
            if σ 0 = 0 then
              ((-1 : R) ^ (ξ.symm 0 : ℕ) * w (σ * ξ⁻¹)) • iteratedBracketRight (g ∘ σ) else 0)
        change _ = if (τ * ξ) 0 = 0 then
            ((-1 : R) ^ (ξ.symm 0 : ℕ) * w (τ * ξ * ξ⁻¹)) • iteratedBracketRight (g ∘ ⇑(τ * ξ))
          else 0
        rw [mul_inv_cancel_right]
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0),
          (∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
            (-1 : R) ^ (ξ.symm 0 : ℕ) * w (σ * ξ⁻¹)) • iteratedBracketRight (g ∘ σ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm

/-- Module-valued linear-map corollary of `sum_perm_smul_iteratedBracketRight_eq_fixZero` for any
`φ : L →ₗ[R] M`. -/
theorem sum_perm_smul_apply_iteratedBracketRight_eq_fixZero {R L M : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] {m : ℕ}
    (g : Fin (m + 1) → L) (w : Equiv.Perm (Fin (m + 1)) → R) (φ : L →ₗ[R] M) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), w σ • φ (iteratedBracketRight (g ∘ σ)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0),
        (∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
          (-1 : R) ^ (ξ.symm 0 : ℕ) * w (σ * ξ⁻¹)) • φ (iteratedBracketRight (g ∘ σ)) := by
  simpa only [map_sum, map_smul] using
    congrArg φ (sum_perm_smul_iteratedBracketRight_eq_fixZero g w)

/-- Scalar-functional corollary of `sum_perm_smul_iteratedBracketRight_eq_fixZero` for any
`φ : L →ₗ[R] R`. -/
theorem sum_perm_mul_apply_iteratedBracketRight_eq_fixZero {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {m : ℕ}
    (g : Fin (m + 1) → L) (w : Equiv.Perm (Fin (m + 1)) → R) (φ : L →ₗ[R] R) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), w σ * φ (iteratedBracketRight (g ∘ σ)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0),
        (∑ ξ ∈ Equiv.Perm.vShapedFinset (m + 1),
          (-1 : R) ^ (ξ.symm 0 : ℕ) * w (σ * ξ⁻¹)) * φ (iteratedBracketRight (g ∘ σ)) := by
  simpa only [smul_eq_mul] using sum_perm_smul_apply_iteratedBracketRight_eq_fixZero g w φ

end BlessenohlLaue

end LieRing

/-! ### Part 4: Concrete Non-Vacuity and Sharpness Witnesses -/

namespace Equiv.Perm

/-- Negative witness: the `3`-cycle `finRotate 3` (`0 ↦ 1 ↦ 2 ↦ 0`) on `Fin 3` is not V-shaped. -/
theorem not_isVShaped_finRotate_three : ¬ IsVShaped (finRotate 3) := by
  rw [isVShaped_iff_isVShapedAt_symm_zero]; intro h
  have hsymm : (finRotate 3).symm 0 = 2 := by decide
  rw [hsymm] at h
  exact absurd (h.lt_of_lt_of_le (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) ≤ 2))
    (by decide)

/-- Non-tautology witness on `Fin 3`: there exist both V-shaped and non-V-shaped permutations in
`Equiv.Perm (Fin 3)`. -/
theorem exists_not_isVShaped_fin_three :
    (∃ ξ : Equiv.Perm (Fin 3), IsVShaped ξ) ∧ (∃ ξ : Equiv.Perm (Fin 3), ¬ IsVShaped ξ) :=
  ⟨⟨1, isVShaped_one⟩, ⟨finRotate 3, not_isVShaped_finRotate_three⟩⟩

end Equiv.Perm

namespace LieRing

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private def endE10 (R : Type*) [CommRing R] : Module.End R (Fin 2 → R) where
  toFun v := ![0, v 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def endE00 (R : Type*) [CommRing R] : Module.End R (Fin 2 → R) where
  toFun v := ![v 0, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def endE01 (R : Type*) [CommRing R] : Module.End R (Fin 2 → R) where
  toFun v := ![v 1, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Non-vanishing witness: over any nontrivial commutative ring `R`, the right-nested Lie bracket
`[E_{01}, [E_{00}, E_{10}]]` in `Module.End R (Fin 2 → R)` is nonzero. -/
theorem iteratedBracketRight_end_witness_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ g : Fin 3 → Module.End R (Fin 2 → R), iteratedBracketRight g ≠ 0 := by
  refine ⟨![endE10 R, endE00 R, endE01 R], fun h ↦ ?_⟩
  have heval := congrArg (fun T : Module.End R (Fin 2 → R) ↦ T ![0, 1] 1) h
  simp [iteratedBracketRight_three, LieRing.of_associative_ring_bracket, endE10, endE00, endE01]
    at heval

/-- Active non-vacuity and sharpness witness for `blessenohl_laue_identity` and
`iteratedBracketRight_comp_perm_eq_sum_vShaped_erase_one` on `Module.End R (Fin 2 → R)`. -/
theorem exists_blessenohl_laue_active_witness (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (g : Fin 3 → Module.End R (Fin 2 → R)) (σ : Equiv.Perm (Fin 3)),
      σ 0 ≠ 0 ∧ iteratedBracketRight (g ∘ σ) ≠ 0 ∧
        iteratedBracketRight (g ∘ (1 : Equiv.Perm (Fin 3))) ≠
          ∑ ξ ∈ ((Equiv.Perm.vShapedFinset 3).erase 1).filter
              (fun ξ ↦ (1 : Equiv.Perm (Fin 3)) (ξ 0) = 0),
            (-1 : ℤ) ^ (ξ.symm 0 : ℕ) •
              iteratedBracketRight (g ∘ (1 : Equiv.Perm (Fin 3)) ∘ ξ) := by
  refine ⟨![endE10 R, endE00 R, endE01 R], Fin.revPerm, by decide, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heval := congrArg (fun T : Module.End R (Fin 2 → R) ↦ T ![0, 1] 1) h
    simp [iteratedBracketRight_three, LieRing.of_associative_ring_bracket, endE10, endE00, endE01]
      at heval
  · have hempty : ((Equiv.Perm.vShapedFinset 3).erase 1).filter
        (fun ξ ↦ (1 : Equiv.Perm (Fin 3)) (ξ 0) = 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ξ hξ h0 ↦ (Finset.mem_erase.mp hξ).1
        ((Equiv.Perm.mem_vShapedFinset_iff.mp (Finset.mem_erase.mp hξ).2).apply_zero_eq_zero_iff.mp
          h0)
    rw [hempty, Finset.sum_empty] at h
    have heval := congrArg (fun T : Module.End R (Fin 2 → R) ↦ T ![0, 1] 1) h
    simp [iteratedBracketRight_three, LieRing.of_associative_ring_bracket, endE10, endE00, endE01]
      at heval

end Witnesses

end LieRing
