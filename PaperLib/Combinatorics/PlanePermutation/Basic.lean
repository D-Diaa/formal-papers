module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Combinatorics.PermutationTriple.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Plane Permutations and Block Interchanges

A **plane permutation** on a type `α` is a pair `P = (s, π)` of permutations of `α`, typically
equipped with a single-cycle top row `s` (`P.IsSingleCycle`, meaning `TauCeti.orbitCount P.s = 1`).
Its **diagonal** permutation `P.diagonal = P.s * P.π⁻¹` satisfies the two-row cyclic relation
`P.diagonal (P.π ((P.s ^ k) x₀)) = (P.s ^ (k + 1)) x₀`.

## Main declarations

* `PlanePerm`: pairs `(s, π)` of permutations of `α`, with equivalence transport
  `PlanePerm.mapEquiv` and bridge `PlanePerm.toPermutationTriple` to `TauCeti.PermutationTriple`.
* `PlanePerm.diagonal`: the diagonal permutation `P.s * P.π⁻¹`, with cyclic two-row identities
  `PlanePerm.diagonal_apply_π`, `PlanePerm.diagonal_apply_π_pow`,
  `PlanePerm.diagonal_apply_π_zpow`, and `PlanePerm.diagonal_apply_π_pow_pred`.
* `PlanePerm.IsSingleCycle`: single-cycle predicate `TauCeti.orbitCount P.s = 1`, with equivalence
  transport `PlanePerm.isSingleCycle_mapEquiv_iff`, transitive characterization
  `PlanePerm.isSingleCycle_iff_forall_sameCycle`, and nontrivial `Fin 3` witnesses
  `PlanePerm.isSingleCycle_finRotate_three`, `PlanePerm.not_isSingleCycle_one_fin_three`, and
  `PlanePerm.exists_isSingleCycle_and_not_isSingleCycle_fin_three`.
* `PlanePerm.actPerm`, `PlanePerm.transformTop`, `PlanePerm.blockInterchange`: top-row
  re-indexing, diagonal-preserving top-row transformations, and the 2-transposition
  block-interchange operation `P.blockInterchange u₁ v₁ u₂ v₂` with its `±2` orbit-count bounds
  `PlanePerm.orbitCount_blockInterchange_π_le` and `PlanePerm.orbitCount_π_le_blockInterchange`.
* `blockInterchangeFwdVal`, `blockInterchangeInvVal`, `blockInterchangePerm`, `finPredIdx`, and
  `blockInterchangePerm_conj_finRotate`: explicit 2-block transposition on `Fin (m + 1)`
  conjugating `finRotate (m + 1)` to `finRotate (m + 1) * Equiv.swap (finPredIdx i)
  (finPredIdx k) * Equiv.swap j l`.
-/

public section

/-- A **plane permutation** on a type `α` consists of a top-row permutation `s` and a bottom-row
permutation `π` of `α`. -/
@[ext]
structure PlanePerm (α : Type*) where
  /-- The top-row permutation on `α`. -/
  s : Equiv.Perm α
  /-- The bottom-row permutation on `α`. -/
  π : Equiv.Perm α

namespace PlanePerm

section Basic

variable {α β γ : Type*}

/-- The **diagonal** permutation `s * π⁻¹` of a plane permutation `P = (s, π)`. -/
@[expose] def diagonal (P : PlanePerm α) : Equiv.Perm α :=
  P.s * P.π⁻¹

/-- Definitional characterization of `PlanePerm.diagonal`. -/
theorem diagonal_def (P : PlanePerm α) : P.diagonal = P.s * P.π⁻¹ :=
  (rfl)

/-- Pointwise evaluation of the diagonal permutation `P.diagonal = P.s * P.π⁻¹`. -/
@[simp, grind =]
theorem diagonal_apply (P : PlanePerm α) (x : α) : P.diagonal x = P.s (P.π⁻¹ x) :=
  (rfl)

/-- The diagonal maps `P.π x` to `P.s x`. -/
@[grind =]
theorem diagonal_apply_π (P : PlanePerm α) (x : α) : P.diagonal (P.π x) = P.s x := by
  simp

/-- In the two-row representation with `s_k = (P.s ^ k) x₀`, the diagonal maps `P.π s_k` to
`s_{k + 1}`. -/
theorem diagonal_apply_π_pow (P : PlanePerm α) (x₀ : α) (k : ℕ) :
    P.diagonal (P.π ((P.s ^ k) x₀)) = (P.s ^ (k + 1)) x₀ := by
  rw [P.diagonal_apply_π, pow_succ', Equiv.Perm.mul_apply]

/-- Integer-exponent two-row cyclic diagonal identity: `P.diagonal (P.π ((P.s ^ k) x₀)) =
(P.s ^ (k + 1)) x₀` for every `k : ℤ`. -/
theorem diagonal_apply_π_zpow (P : PlanePerm α) (x₀ : α) (k : ℤ) :
    P.diagonal (P.π ((P.s ^ k) x₀)) = (P.s ^ (k + 1)) x₀ := by
  rw [P.diagonal_apply_π, add_comm k 1, zpow_one_add, Equiv.Perm.mul_apply]

/-- Cyclic wrap-around of the diagonal: if `(P.s ^ n) x₀ = x₀` with `0 < n`, then
`P.diagonal (P.π ((P.s ^ (n - 1)) x₀)) = x₀`. -/
theorem diagonal_apply_π_pow_pred (P : PlanePerm α) (x₀ : α) {n : ℕ} (hn : 0 < n)
    (hpow : (P.s ^ n) x₀ = x₀) :
    P.diagonal (P.π ((P.s ^ (n - 1)) x₀)) = x₀ := by
  rw [P.diagonal_apply_π_pow, Nat.sub_add_cancel hn, hpow]

/-- Recovery of `P.π` from `P.diagonal` and `P.s`: `P.π = P.diagonal⁻¹ * P.s`. -/
theorem π_eq_diagonal_inv_mul_s (P : PlanePerm α) : P.π = P.diagonal⁻¹ * P.s := by
  rw [diagonal_def, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Recovery of `P.s` from `P.diagonal` and `P.π`: `P.s = P.diagonal * P.π`. -/
theorem s_eq_diagonal_mul_π (P : PlanePerm α) : P.s = P.diagonal * P.π := by
  rw [diagonal_def, mul_assoc, inv_mul_cancel, mul_one]

/-- Transporting a plane permutation `P` along an equivalence `e : α ≃ β` by conjugating both
`s` and `π`. -/
@[expose] def mapEquiv (e : α ≃ β) (P : PlanePerm α) : PlanePerm β where
  s := e.permCongr P.s
  π := e.permCongr P.π

/-- Definitional characterization of `PlanePerm.mapEquiv`. -/
theorem mapEquiv_def (e : α ≃ β) (P : PlanePerm α) :
    P.mapEquiv e = ⟨e.permCongr P.s, e.permCongr P.π⟩ :=
  (rfl)

/-- The top-row permutation of `P.mapEquiv e` is `e.permCongr P.s`. -/
@[simp, grind =]
theorem mapEquiv_s (e : α ≃ β) (P : PlanePerm α) : (P.mapEquiv e).s = e.permCongr P.s :=
  (rfl)

/-- The bottom-row permutation of `P.mapEquiv e` is `e.permCongr P.π`. -/
@[simp, grind =]
theorem mapEquiv_π (e : α ≃ β) (P : PlanePerm α) : (P.mapEquiv e).π = e.permCongr P.π :=
  (rfl)

/-- Transporting a plane permutation along `e` conjugates its diagonal by `e`. -/
@[simp, grind =]
theorem mapEquiv_diagonal (e : α ≃ β) (P : PlanePerm α) :
    (P.mapEquiv e).diagonal = e.permCongr P.diagonal := by
  rw [diagonal_def, mapEquiv_s, mapEquiv_π, diagonal_def]
  change e.permCongrHom P.s * (e.permCongrHom P.π)⁻¹ = e.permCongrHom (P.s * P.π⁻¹)
  rw [map_mul, map_inv]

/-- Transporting along the identity equivalence leaves `P` unchanged. -/
@[simp]
theorem mapEquiv_refl (P : PlanePerm α) : P.mapEquiv (Equiv.refl α) = P := by
  ext x <;> simp

/-- Transporting along a composition `e.trans f` equals transporting along `e` and then `f`. -/
@[simp]
theorem mapEquiv_trans (e : α ≃ β) (f : β ≃ γ) (P : PlanePerm α) :
    (P.mapEquiv e).mapEquiv f = P.mapEquiv (e.trans f) := by
  ext x <;> simp [Equiv.permCongr_apply]

/-! ### Single-cycle condition -/

/-- A plane permutation `P = (s, π)` is **single-cycle** when its top-row permutation `s` has a
single orbit on `α` (`TauCeti.orbitCount P.s = 1`). -/
def IsSingleCycle (P : PlanePerm α) : Prop :=
  TauCeti.orbitCount P.s = 1

/-- Definitional characterization of `PlanePerm.IsSingleCycle`. -/
theorem isSingleCycle_def (P : PlanePerm α) : P.IsSingleCycle ↔ TauCeti.orbitCount P.s = 1 :=
  Iff.rfl

/-- Characterization of `PlanePerm.IsSingleCycle`. -/
@[simp]
theorem isSingleCycle_iff (P : PlanePerm α) : P.IsSingleCycle ↔ TauCeti.orbitCount P.s = 1 :=
  Iff.rfl

/-- A single-cycle plane permutation must be defined on a nonempty type. -/
theorem IsSingleCycle.nonempty {P : PlanePerm α} (hP : P.IsSingleCycle) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : TauCeti.orbitCount P.s = 0 := by
    rw [TauCeti.orbitCount_def]
    exact Nat.card_of_isEmpty
  rw [isSingleCycle_def] at hP
  omega

/-- On a finite nonempty type `α`, `P` is single-cycle if and only if any two elements of `α` lie
in the same cycle of `P.s`. -/
theorem isSingleCycle_iff_forall_sameCycle [Finite α] [Nonempty α] (P : PlanePerm α) :
    P.IsSingleCycle ↔ ∀ x y, P.s.SameCycle x y := by
  rw [isSingleCycle_def]
  constructor
  · intro h
    exact TauCeti.orbitCount_le_one_iff.mp (by omega)
  · exact TauCeti.orbitCount_eq_one_of_forall_sameCycle

/-- Transporting a plane permutation along an equivalence preserves the single-cycle condition. -/
theorem isSingleCycle_mapEquiv_iff (e : α ≃ β) (P : PlanePerm α) :
    (P.mapEquiv e).IsSingleCycle ↔ P.IsSingleCycle := by
  simp

/-- Positive witness on `Fin 3`: `(finRotate 3, 1)` is a single-cycle plane permutation. -/
theorem isSingleCycle_finRotate_three :
    (⟨finRotate 3, 1⟩ : PlanePerm (Fin 3)).IsSingleCycle := by
  simp [TauCeti.orbitCount_finRotate]

/-- Negative witness on `Fin 3`: `(1, 1)` has `3` top-row orbits and is not single-cycle. -/
theorem not_isSingleCycle_one_fin_three :
    ¬ (⟨1, 1⟩ : PlanePerm (Fin 3)).IsSingleCycle := by
  simp

/-- Non-vacuity and non-tautology of `PlanePerm.IsSingleCycle` on the nontrivial carrier `Fin 3`. -/
theorem exists_isSingleCycle_and_not_isSingleCycle_fin_three :
    (∃ P : PlanePerm (Fin 3), P.IsSingleCycle) ∧
      (∃ P : PlanePerm (Fin 3), ¬ P.IsSingleCycle) :=
  ⟨⟨⟨finRotate 3, 1⟩, isSingleCycle_finRotate_three⟩,
    ⟨⟨1, 1⟩, not_isSingleCycle_one_fin_three⟩⟩

/-! ### Top-row transformations and block interchanges -/

/-- Right-acting on the bottom row of `P` by `h⁻¹`, producing `⟨P.s, P.π * h⁻¹⟩`. -/
@[expose] def actPerm (P : PlanePerm α) (h : Equiv.Perm α) : PlanePerm α where
  s := P.s
  π := P.π * h⁻¹

/-- Definitional characterization of `PlanePerm.actPerm`. -/
theorem actPerm_def (P : PlanePerm α) (h : Equiv.Perm α) : P.actPerm h = ⟨P.s, P.π * h⁻¹⟩ :=
  (rfl)

/-- The top-row permutation of `P.actPerm h` is `P.s`. -/
@[simp, grind =]
theorem actPerm_s (P : PlanePerm α) (h : Equiv.Perm α) : (P.actPerm h).s = P.s :=
  (rfl)

/-- The bottom-row permutation of `P.actPerm h` is `P.π * h⁻¹`. -/
@[simp, grind =]
theorem actPerm_π (P : PlanePerm α) (h : Equiv.Perm α) : (P.actPerm h).π = P.π * h⁻¹ :=
  (rfl)

/-- The diagonal of `P.actPerm h` is `P.s * h * P.π⁻¹`. -/
@[simp, grind =]
theorem diagonal_actPerm (P : PlanePerm α) (h : Equiv.Perm α) :
    (P.actPerm h).diagonal = P.s * h * P.π⁻¹ := by
  rw [diagonal_def, actPerm_s, actPerm_π, mul_inv_rev, inv_inv, mul_assoc]

/-- Acting on the bottom row preserves the single-cycle condition. -/
theorem isSingleCycle_actPerm_iff (P : PlanePerm α) (h : Equiv.Perm α) :
    (P.actPerm h).IsSingleCycle ↔ P.IsSingleCycle := by
  simp

/-- Replacing the top-row permutation of `P` by `s'` while preserving the diagonal `P.diagonal`,
producing `⟨s', P.diagonal⁻¹ * s'⟩`. -/
@[expose] def transformTop (P : PlanePerm α) (s' : Equiv.Perm α) : PlanePerm α where
  s := s'
  π := P.diagonal⁻¹ * s'

/-- Definitional characterization of `PlanePerm.transformTop`. -/
theorem transformTop_def (P : PlanePerm α) (s' : Equiv.Perm α) :
    P.transformTop s' = ⟨s', P.diagonal⁻¹ * s'⟩ :=
  (rfl)

/-- The top-row permutation of `P.transformTop s'` is `s'`. -/
@[simp, grind =]
theorem transformTop_s (P : PlanePerm α) (s' : Equiv.Perm α) : (P.transformTop s').s = s' :=
  (rfl)

/-- The bottom-row permutation of `P.transformTop s'` is `P.diagonal⁻¹ * s'`. -/
@[simp, grind =]
theorem transformTop_π (P : PlanePerm α) (s' : Equiv.Perm α) :
    (P.transformTop s').π = P.diagonal⁻¹ * s' :=
  (rfl)

/-- Preserving the diagonal under `PlanePerm.transformTop`: `(P.transformTop s').diagonal =
P.diagonal`. -/
@[simp, grind =]
theorem diagonal_transformTop (P : PlanePerm α) (s' : Equiv.Perm α) :
    (P.transformTop s').diagonal = P.diagonal := by
  rw [diagonal_def, transformTop_s, transformTop_π, mul_inv_rev, inv_inv, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- Right-multiplying the top row of `P` by `h` while preserving `P.diagonal` right-multiplies
`P.π` by `h`. -/
@[grind =]
theorem transformTop_mul_π (P : PlanePerm α) (h : Equiv.Perm α) :
    (P.transformTop (P.s * h)).π = P.π * h := by
  rw [transformTop_π, ← mul_assoc, ← P.π_eq_diagonal_inv_mul_s]

/-- Right-multiplying the top row of `P` by `h⁻¹` while preserving `P.diagonal` right-multiplies
`P.π` by `h⁻¹`. -/
@[grind =]
theorem transformTop_mul_inv_π (P : PlanePerm α) (h : Equiv.Perm α) :
    (P.transformTop (P.s * h⁻¹)).π = P.π * h⁻¹ :=
  P.transformTop_mul_π h⁻¹

/-- Re-indexing the top row of `P` by `h⁻¹` via `transformTop` induces the same bottom row
`P.π * h⁻¹` as `P.actPerm h`. -/
theorem transformTop_mul_inv_π_eq_actPerm_π (P : PlanePerm α) (h : Equiv.Perm α) :
    (P.transformTop (P.s * h⁻¹)).π = (P.actPerm h).π :=
  P.transformTop_mul_inv_π h

/-- The **block-interchange transformation** on a plane permutation `P = (s, π)` induced by two
transpositions `Equiv.swap u₁ v₁` and `Equiv.swap u₂ v₂`, setting `s' = P.s * Equiv.swap u₁ v₁ *
Equiv.swap u₂ v₂` and preserving `P.diagonal`. -/
@[expose] def blockInterchange [DecidableEq α] (P : PlanePerm α) (u₁ v₁ u₂ v₂ : α) :
    PlanePerm α :=
  P.transformTop (P.s * Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂)

/-- Definitional characterization of `PlanePerm.blockInterchange`. -/
theorem blockInterchange_def [DecidableEq α] (P : PlanePerm α) (u₁ v₁ u₂ v₂ : α) :
    P.blockInterchange u₁ v₁ u₂ v₂ =
      P.transformTop (P.s * Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂) :=
  (rfl)

/-- The top-row permutation of `P.blockInterchange u₁ v₁ u₂ v₂` is
`P.s * Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂`. -/
@[simp, grind =]
theorem blockInterchange_s [DecidableEq α] (P : PlanePerm α) (u₁ v₁ u₂ v₂ : α) :
    (P.blockInterchange u₁ v₁ u₂ v₂).s = P.s * Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂ :=
  (rfl)

/-- The bottom-row permutation of `P.blockInterchange u₁ v₁ u₂ v₂` satisfies
`P.diagonal⁻¹ * (P.blockInterchange u₁ v₁ u₂ v₂).s`. -/
theorem blockInterchange_π_eq_diagonal_inv_mul_s [DecidableEq α] (P : PlanePerm α)
    (u₁ v₁ u₂ v₂ : α) :
    (P.blockInterchange u₁ v₁ u₂ v₂).π =
      P.diagonal⁻¹ * (P.blockInterchange u₁ v₁ u₂ v₂).s :=
  (rfl)

/-- The bottom-row permutation of `P.blockInterchange u₁ v₁ u₂ v₂` is
`P.π * Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂`. -/
@[simp, grind =]
theorem blockInterchange_π [DecidableEq α] (P : PlanePerm α) (u₁ v₁ u₂ v₂ : α) :
    (P.blockInterchange u₁ v₁ u₂ v₂).π = P.π * Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂ := by
  rw [blockInterchange_def, mul_assoc P.s, transformTop_mul_π, mul_assoc]

/-- A block-interchange transformation preserves the diagonal of `P`. -/
@[simp, grind =]
theorem diagonal_blockInterchange [DecidableEq α] (P : PlanePerm α) (u₁ v₁ u₂ v₂ : α) :
    (P.blockInterchange u₁ v₁ u₂ v₂).diagonal = P.diagonal :=
  P.diagonal_transformTop _

private theorem orbitCount_mul_swap_le [Finite α] [DecidableEq α] (σ : Equiv.Perm α) (u v : α) :
    TauCeti.orbitCount (σ * Equiv.swap u v) ≤ TauCeti.orbitCount σ + 1 := by
  have h := (σ * Equiv.swap u v).orbitCount_le_orbitCount_mul_swap_add_one u v
  rwa [mul_assoc, Equiv.swap_mul_self, mul_one] at h

/-- A block-interchange transformation increases the number of orbits of `P.π` by at most `2`. -/
theorem orbitCount_blockInterchange_π_le [Finite α] [DecidableEq α] (P : PlanePerm α)
    (u₁ v₁ u₂ v₂ : α) :
    TauCeti.orbitCount (P.blockInterchange u₁ v₁ u₂ v₂).π ≤ TauCeti.orbitCount P.π + 2 := by
  rw [blockInterchange_π]
  have h₁ := orbitCount_mul_swap_le P.π u₁ v₁
  have h₂ := orbitCount_mul_swap_le (P.π * Equiv.swap u₁ v₁) u₂ v₂
  omega

/-- A block-interchange transformation decreases the number of orbits of `P.π` by at most `2`. -/
theorem orbitCount_π_le_blockInterchange [Finite α] [DecidableEq α] (P : PlanePerm α)
    (u₁ v₁ u₂ v₂ : α) :
    TauCeti.orbitCount P.π ≤ TauCeti.orbitCount (P.blockInterchange u₁ v₁ u₂ v₂).π + 2 := by
  rw [blockInterchange_π]
  have h₁ := P.π.orbitCount_le_orbitCount_mul_swap_add_one u₁ v₁
  have h₂ := (P.π * Equiv.swap u₁ v₁).orbitCount_le_orbitCount_mul_swap_add_one u₂ v₂
  omega

/-! ### Bridge to `TauCeti.PermutationTriple` -/

/-- Interpreting a plane permutation `P = (s, π)` as a `TauCeti.PermutationTriple n` along a
numbering `e : α ≃ Fin n`, with `σ0 = e.permCongr P.π`, `σ1 = e.permCongr P.diagonal`, and
`σinf = e.permCongr P.s⁻¹`. -/
@[expose] def toPermutationTriple {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    TauCeti.PermutationTriple n :=
  TauCeti.PermutationTriple.ofTwo (e.permCongr P.π) (e.permCongr P.diagonal)

/-- Definitional characterization of `PlanePerm.toPermutationTriple`. -/
theorem toPermutationTriple_def {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    P.toPermutationTriple e =
      TauCeti.PermutationTriple.ofTwo (e.permCongr P.π) (e.permCongr P.diagonal) :=
  (rfl)

/-- The `0`-monodromy of `P.toPermutationTriple e` is `e.permCongr P.π`. -/
@[simp, grind =]
theorem toPermutationTriple_σ0 {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    (P.toPermutationTriple e).σ0 = e.permCongr P.π :=
  (rfl)

/-- The `1`-monodromy of `P.toPermutationTriple e` is `e.permCongr P.diagonal`. -/
@[simp, grind =]
theorem toPermutationTriple_σ1 {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    (P.toPermutationTriple e).σ1 = e.permCongr P.diagonal :=
  (rfl)

/-- The `∞`-monodromy of `P.toPermutationTriple e` is `e.permCongr P.s⁻¹`. -/
@[simp, grind =]
theorem toPermutationTriple_σinf {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    (P.toPermutationTriple e).σinf = e.permCongr P.s⁻¹ := by
  rw [toPermutationTriple_def, TauCeti.PermutationTriple.ofTwo_σinf]
  change (e.permCongrHom P.diagonal * e.permCongrHom P.π)⁻¹ = e.permCongrHom P.s⁻¹
  rw [← map_mul, ← P.s_eq_diagonal_mul_π, map_inv]

/-- The `0`-monodromy orbit count of `P.toPermutationTriple e` equals `TauCeti.orbitCount P.π`. -/
theorem orbitCount_toPermutationTriple_σ0 {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    TauCeti.orbitCount (P.toPermutationTriple e).σ0 = TauCeti.orbitCount P.π := by
  simp

/-- The `1`-monodromy orbit count of `P.toPermutationTriple e` equals
`TauCeti.orbitCount P.diagonal`. -/
theorem orbitCount_toPermutationTriple_σ1 {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    TauCeti.orbitCount (P.toPermutationTriple e).σ1 = TauCeti.orbitCount P.diagonal := by
  simp

/-- The `∞`-monodromy orbit count of `P.toPermutationTriple e` equals `TauCeti.orbitCount P.s`. -/
theorem orbitCount_toPermutationTriple_σinf {n : ℕ} (e : α ≃ Fin n) (P : PlanePerm α) :
    TauCeti.orbitCount (P.toPermutationTriple e).σinf = TauCeti.orbitCount P.s := by
  simp

end Basic

end PlanePerm

/-! ### Explicit 2-block transposition on `Fin (m + 1)` -/

section TwoBlockTransposition

/-- Forward index map on `ℕ` for transposing the intervals `[i, j]` and `[k, l]` when
`i ≤ j < k ≤ l`, acting as the identity outside `[i, l]` and when the interval ordering fails. -/
@[expose] def blockInterchangeFwdVal (i j k l t : ℕ) : ℕ :=
  if i ≤ j ∧ j < k ∧ k ≤ l then
    if t < i then t
    else if t + k ≤ i + l then t + k - i
    else if t + j < i + l then t + j + k - i - l
    else if t ≤ l then t + j - l
    else t
  else t

/-- Inverse index map on `ℕ` for transposing the intervals `[i, j]` and `[k, l]` when
`i ≤ j < k ≤ l`, acting as the identity outside `[i, l]` and when the interval ordering fails. -/
@[expose] def blockInterchangeInvVal (i j k l x : ℕ) : ℕ :=
  if i ≤ j ∧ j < k ∧ k ≤ l then
    if x < i then x
    else if x ≤ j then x + l - j
    else if x < k then x + i + l - j - k
    else if x ≤ l then x + i - k
    else x
  else x

/-- Definitional equation for `blockInterchangeFwdVal`. -/
lemma blockInterchangeFwdVal_def (i j k l t : ℕ) :
    blockInterchangeFwdVal i j k l t =
      if i ≤ j ∧ j < k ∧ k ≤ l then
        if t < i then t
        else if t + k ≤ i + l then t + k - i
        else if t + j < i + l then t + j + k - i - l
        else if t ≤ l then t + j - l
        else t
      else t :=
  rfl

/-- Definitional equation for `blockInterchangeInvVal`. -/
lemma blockInterchangeInvVal_def (i j k l x : ℕ) :
    blockInterchangeInvVal i j k l x =
      if i ≤ j ∧ j < k ∧ k ≤ l then
        if x < i then x
        else if x ≤ j then x + l - j
        else if x < k then x + i + l - j - k
        else if x ≤ l then x + i - k
        else x
      else x :=
  rfl

/-- `blockInterchangeFwdVal` fixes indices strictly before `i`. -/
lemma blockInterchangeFwdVal_of_lt_left {i j k l t : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (ht : t < i) : blockInterchangeFwdVal i j k l t = t := by
  dsimp only [blockInterchangeFwdVal]; split_ifs; rfl

/-- `blockInterchangeFwdVal` shifts the image of `[k, l]` into `[i, i + l - k]`. -/
lemma blockInterchangeFwdVal_of_block_two {i j k l t : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (ht1 : i ≤ t) (ht2 : t + k ≤ i + l) :
    blockInterchangeFwdVal i j k l t = t + k - i := by
  dsimp only [blockInterchangeFwdVal]; split_ifs <;> omega

/-- `blockInterchangeFwdVal` shifts the middle segment between `[i, j]` and `[k, l]`. -/
lemma blockInterchangeFwdVal_of_mid {i j k l t : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (ht1 : i + l < t + k) (ht2 : t + j < i + l) :
    blockInterchangeFwdVal i j k l t = t + j + k - i - l := by
  dsimp only [blockInterchangeFwdVal]; split_ifs <;> omega

/-- `blockInterchangeFwdVal` shifts the image of `[i, j]` into `[i + l - j, l]`. -/
lemma blockInterchangeFwdVal_of_block_one {i j k l t : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (ht1 : i + l ≤ t + j) (ht2 : t ≤ l) :
    blockInterchangeFwdVal i j k l t = t + j - l := by
  dsimp only [blockInterchangeFwdVal]; split_ifs <;> omega

/-- `blockInterchangeFwdVal` fixes indices strictly after `l`. -/
lemma blockInterchangeFwdVal_of_gt_right {i j k l t : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (ht : l < t) : blockInterchangeFwdVal i j k l t = t := by
  dsimp only [blockInterchangeFwdVal]; split_ifs <;> omega

/-- `blockInterchangeInvVal` fixes indices strictly before `i`. -/
lemma blockInterchangeInvVal_of_lt_left {i j k l x : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (hx : x < i) : blockInterchangeInvVal i j k l x = x := by
  dsimp only [blockInterchangeInvVal]; split_ifs; rfl

/-- `blockInterchangeInvVal` maps `[i, j]` to the trailing segment ending at `l`. -/
lemma blockInterchangeInvVal_of_block_one {i j k l x : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (hx1 : i ≤ x) (hx2 : x ≤ j) :
    blockInterchangeInvVal i j k l x = x + l - j := by
  dsimp only [blockInterchangeInvVal]; split_ifs <;> omega

/-- `blockInterchangeInvVal` maps the middle segment `(j, k)` to its shifted position. -/
lemma blockInterchangeInvVal_of_mid {i j k l x : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (hx1 : j < x) (hx2 : x < k) :
    blockInterchangeInvVal i j k l x = x + i + l - j - k := by
  dsimp only [blockInterchangeInvVal]; split_ifs <;> omega

/-- `blockInterchangeInvVal` maps `[k, l]` to the leading segment starting at `i`. -/
lemma blockInterchangeInvVal_of_block_two {i j k l x : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (hx1 : k ≤ x) (hx2 : x ≤ l) :
    blockInterchangeInvVal i j k l x = x + i - k := by
  dsimp only [blockInterchangeInvVal]; split_ifs <;> omega

/-- `blockInterchangeInvVal` fixes indices strictly after `l`. -/
lemma blockInterchangeInvVal_of_gt_right {i j k l x : ℕ}
    (h : i ≤ j ∧ j < k ∧ k ≤ l) (hx : l < x) : blockInterchangeInvVal i j k l x = x := by
  dsimp only [blockInterchangeInvVal]; split_ifs <;> omega

/-- Bounds preservation of `blockInterchangeFwdVal` on `Fin n`. -/
theorem blockInterchangeFwdVal_lt {n : ℕ} (i j k l t : Fin n) :
    blockInterchangeFwdVal i.val j.val k.val l.val t.val < n := by
  dsimp only [blockInterchangeFwdVal]; split_ifs <;> omega

/-- Bounds preservation of `blockInterchangeInvVal` on `Fin n`. -/
theorem blockInterchangeInvVal_lt {n : ℕ} (i j k l x : Fin n) :
    blockInterchangeInvVal i.val j.val k.val l.val x.val < n := by
  dsimp only [blockInterchangeInvVal]; split_ifs <;> omega

/-- Left inverse identity between `blockInterchangeInvVal` and `blockInterchangeFwdVal`. -/
theorem blockInterchangeInvVal_fwd (i j k l t : ℕ) :
    blockInterchangeInvVal i j k l (blockInterchangeFwdVal i j k l t) = t := by
  dsimp only [blockInterchangeFwdVal, blockInterchangeInvVal]
  split_ifs <;> omega

/-- Right inverse identity between `blockInterchangeFwdVal` and `blockInterchangeInvVal`. -/
theorem blockInterchangeFwdVal_inv (i j k l x : ℕ) :
    blockInterchangeFwdVal i j k l (blockInterchangeInvVal i j k l x) = x := by
  dsimp only [blockInterchangeFwdVal, blockInterchangeInvVal]
  split_ifs <;> omega

/-- The **2-block transposition permutation** on `Fin n` exchanging the two intervals `[i, j]` and
`[k, l]` when `i ≤ j < k ≤ l`, and acting as the identity otherwise. -/
@[expose] def blockInterchangePerm {n : ℕ} (i j k l : Fin n) : Equiv.Perm (Fin n) where
  toFun t := ⟨blockInterchangeFwdVal i.val j.val k.val l.val t.val,
    blockInterchangeFwdVal_lt i j k l t⟩
  invFun x := ⟨blockInterchangeInvVal i.val j.val k.val l.val x.val,
    blockInterchangeInvVal_lt i j k l x⟩
  left_inv t := Fin.ext (blockInterchangeInvVal_fwd i.val j.val k.val l.val t.val)
  right_inv x := Fin.ext (blockInterchangeFwdVal_inv i.val j.val k.val l.val x.val)

/-- Value of `blockInterchangePerm i j k l t` as a natural number. -/
@[simp, grind =]
theorem blockInterchangePerm_val {n : ℕ} (i j k l t : Fin n) :
    (blockInterchangePerm i j k l t).val =
      blockInterchangeFwdVal i.val j.val k.val l.val t.val :=
  (rfl)

/-- Value of `(blockInterchangePerm i j k l)⁻¹ x` as a natural number. -/
@[grind =]
theorem blockInterchangePerm_inv_val {n : ℕ} (i j k l x : Fin n) :
    ((blockInterchangePerm i j k l)⁻¹ x).val =
      blockInterchangeInvVal i.val j.val k.val l.val x.val :=
  (rfl)

/-- The predecessor index `max (i - 1) 0` of `i : Fin (m + 1)`. -/
@[expose] def finPredIdx {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨i.val - 1, by omega⟩

/-- Value of `finPredIdx i` as a natural number. -/
@[simp, grind =]
theorem finPredIdx_val {m : ℕ} (i : Fin (m + 1)) : (finPredIdx i).val = i.val - 1 :=
  (rfl)

private lemma finRotate_val_eq_ite {m : ℕ} (x : Fin (m + 1)) :
    (finRotate (m + 1) x).val = if x.val < m then x.val + 1 else 0 := by
  rw [coe_finRotate]
  by_cases h : x = Fin.last m
  · simp [h]
  · have hlt : x.val < m := Fin.val_lt_last h
    simp [h, hlt]

private lemma blockInterchangePerm_conj_finRotate_apply_j {m : ℕ} {i j k l : Fin (m + 1)}
    (hi : 0 < i.val) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) :
    (blockInterchangePerm i j k l * finRotate (m + 1) * (blockInterchangePerm i j k l)⁻¹) j =
      (finRotate (m + 1) * Equiv.swap (finPredIdx i) (finPredIdx k) * Equiv.swap j l) j := by
  have hlt_j : j.val < k.val := hjk
  have hle_kl : k.val ≤ l.val := hkl
  have hne1 : l ≠ finPredIdx i := by simp only [ne_eq, Fin.ext_iff, finPredIdx_val]; omega
  have hne2 : l ≠ finPredIdx k := by simp only [ne_eq, Fin.ext_iff, finPredIdx_val]; omega
  ext
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hne1 hne2, blockInterchangePerm_val, finRotate_val_eq_ite,
    blockInterchangePerm_inv_val]
  rw [blockInterchangeInvVal_of_block_one ⟨hij, hjk, hkl⟩ hij le_rfl]
  have hjl : j.val + l.val - j.val = l.val := by omega
  rw [hjl]
  by_cases hlm : l.val < m
  · simp only [hlm, ↓reduceIte]
    exact blockInterchangeFwdVal_of_gt_right ⟨hij, hjk, hkl⟩ (by omega)
  · simp only [hlm, ↓reduceIte]
    exact blockInterchangeFwdVal_of_lt_left ⟨hij, hjk, hkl⟩ hi

private lemma blockInterchangePerm_conj_finRotate_apply_l {m : ℕ} {i j k l : Fin (m + 1)}
    (hi : 0 < i.val) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) :
    (blockInterchangePerm i j k l * finRotate (m + 1) * (blockInterchangePerm i j k l)⁻¹) l =
      (finRotate (m + 1) * Equiv.swap (finPredIdx i) (finPredIdx k) * Equiv.swap j l) l := by
  have ⟨hle_ij, hlt_j, hle_kl⟩ : i.val ≤ j.val ∧ j.val < k.val ∧ k.val ≤ l.val := ⟨hij, hjk, hkl⟩
  ext
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, blockInterchangePerm_val,
    finRotate_val_eq_ite, blockInterchangePerm_inv_val]
  rw [blockInterchangeInvVal_of_block_two ⟨hij, hjk, hkl⟩ hkl le_rfl]
  simp only [show l.val + i.val - k.val < m by omega, ↓reduceIte]
  by_cases hjk1 : j = finPredIdx k
  · have hswap : Equiv.swap (finPredIdx i) (finPredIdx k) j = finPredIdx i := by
      rw [hjk1, Equiv.swap_apply_right]
    rw [hswap]
    have hjeq : j.val = k.val - 1 := congrArg Fin.val hjk1
    simp only [finPredIdx_val, show i.val - 1 < m by omega, ↓reduceIte]
    rw [blockInterchangeFwdVal_of_block_one ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
    omega
  · have hne1 : j ≠ finPredIdx i := by simp only [ne_eq, Fin.ext_iff, finPredIdx_val]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hjk1]
    have hjne : j.val ≠ k.val - 1 := fun h ↦ hjk1 (Fin.ext h)
    simp only [show j.val < m by omega, ↓reduceIte]
    rw [blockInterchangeFwdVal_of_mid ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
    omega

private lemma blockInterchangePerm_conj_finRotate_apply_pred_i {m : ℕ} {i j k l : Fin (m + 1)}
    (hi : 0 < i.val) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) :
    (blockInterchangePerm i j k l * finRotate (m + 1) * (blockInterchangePerm i j k l)⁻¹)
      (finPredIdx i) =
      (finRotate (m + 1) * Equiv.swap (finPredIdx i) (finPredIdx k) * Equiv.swap j l)
        (finPredIdx i) := by
  have ⟨hle_ij, hlt_j, hle_kl⟩ : i.val ≤ j.val ∧ j.val < k.val ∧ k.val ≤ l.val := ⟨hij, hjk, hkl⟩
  have hne1 : finPredIdx i ≠ j := by simp only [ne_eq, Fin.ext_iff, finPredIdx_val]; omega
  have hne2 : finPredIdx i ≠ l := by simp only [ne_eq, Fin.ext_iff, finPredIdx_val]; omega
  ext
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
    Equiv.swap_apply_left, blockInterchangePerm_val, finRotate_val_eq_ite,
    blockInterchangePerm_inv_val, finPredIdx_val]
  rw [blockInterchangeInvVal_of_lt_left ⟨hij, hjk, hkl⟩ (by omega)]
  simp only [show i.val - 1 < m by omega, show k.val - 1 < m by omega, ↓reduceIte]
  rw [blockInterchangeFwdVal_of_block_two ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
  omega

private lemma blockInterchangePerm_conj_finRotate_apply_pred_k {m : ℕ} {i j k l : Fin (m + 1)}
    (hi : 0 < i.val) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) (hjk1 : finPredIdx k ≠ j) :
    (blockInterchangePerm i j k l * finRotate (m + 1) * (blockInterchangePerm i j k l)⁻¹)
      (finPredIdx k) =
      (finRotate (m + 1) * Equiv.swap (finPredIdx i) (finPredIdx k) * Equiv.swap j l)
        (finPredIdx k) := by
  have ⟨hle_ij, hlt_j, hle_kl⟩ : i.val ≤ j.val ∧ j.val < k.val ∧ k.val ≤ l.val := ⟨hij, hjk, hkl⟩
  have hjne : k.val - 1 ≠ j.val := fun h ↦ hjk1 (Fin.ext h)
  have hne2 : finPredIdx k ≠ l := by simp only [ne_eq, Fin.ext_iff, finPredIdx_val]; omega
  ext
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hjk1 hne2,
    Equiv.swap_apply_right, blockInterchangePerm_val, finRotate_val_eq_ite,
    blockInterchangePerm_inv_val, finPredIdx_val]
  rw [blockInterchangeInvVal_of_mid ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
  simp only [show (k.val - 1) + i.val + l.val - j.val - k.val < m by omega,
    show i.val - 1 < m by omega, ↓reduceIte]
  rw [blockInterchangeFwdVal_of_block_one ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
  omega

/-- Conjugating `finRotate (m + 1)` by `blockInterchangePerm i j k l` for `0 < i.val`, `i ≤ j`,
`j < k`, and `k ≤ l` right-multiplies `finRotate (m + 1)` by the two boundary transpositions
`Equiv.swap (finPredIdx i) (finPredIdx k) * Equiv.swap j l`. -/
theorem blockInterchangePerm_conj_finRotate {m : ℕ} {i j k l : Fin (m + 1)}
    (hi : 0 < i.val) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) :
    blockInterchangePerm i j k l * finRotate (m + 1) * (blockInterchangePerm i j k l)⁻¹ =
      finRotate (m + 1) * Equiv.swap (finPredIdx i) (finPredIdx k) * Equiv.swap j l := by
  have ⟨hle_ij, hlt_j, hle_kl⟩ : i.val ≤ j.val ∧ j.val < k.val ∧ k.val ≤ l.val := ⟨hij, hjk, hkl⟩
  ext x : 1
  by_cases hxj : x = j
  · rw [hxj, blockInterchangePerm_conj_finRotate_apply_j hi hij hjk hkl]
  · by_cases hxl : x = l
    · rw [hxl, blockInterchangePerm_conj_finRotate_apply_l hi hij hjk hkl]
    · by_cases hxi : x = finPredIdx i
      · rw [hxi, blockInterchangePerm_conj_finRotate_apply_pred_i hi hij hjk hkl]
      · by_cases hxk : x = finPredIdx k
        · rw [hxk, blockInterchangePerm_conj_finRotate_apply_pred_k hi hij hjk hkl (hxk ▸ hxj)]
        · ext
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxj hxl,
            Equiv.swap_apply_of_ne_of_ne hxi hxk, blockInterchangePerm_val, finRotate_val_eq_ite,
            blockInterchangePerm_inv_val]
          have hne_j : x.val ≠ j.val := fun h ↦ hxj (Fin.ext h)
          have hne_l : x.val ≠ l.val := fun h ↦ hxl (Fin.ext h)
          have hne_i : x.val ≠ i.val - 1 := fun h ↦ hxi (Fin.ext h)
          have hne_k : x.val ≠ k.val - 1 := fun h ↦ hxk (Fin.ext h)
          by_cases hx1 : x.val < i.val
          · rw [blockInterchangeInvVal_of_lt_left ⟨hij, hjk, hkl⟩ hx1]
            simp only [show x.val < m by omega, ↓reduceIte]
            exact blockInterchangeFwdVal_of_lt_left ⟨hij, hjk, hkl⟩ (by omega)
          · by_cases hx2 : x.val ≤ j.val
            · rw [blockInterchangeInvVal_of_block_one ⟨hij, hjk, hkl⟩ (by omega) hx2]
              simp only [show x.val + l.val - j.val < m by omega, show x.val < m by omega,
                ↓reduceIte]
              rw [blockInterchangeFwdVal_of_block_one ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
              omega
            · by_cases hx3 : x.val < k.val
              · rw [blockInterchangeInvVal_of_mid ⟨hij, hjk, hkl⟩ (by omega) hx3]
                simp only [show x.val + i.val + l.val - j.val - k.val < m by omega,
                  show x.val < m by omega, ↓reduceIte]
                rw [blockInterchangeFwdVal_of_mid ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
                omega
              · by_cases hx4 : x.val ≤ l.val
                · rw [blockInterchangeInvVal_of_block_two ⟨hij, hjk, hkl⟩ (by omega) hx4]
                  simp only [show x.val + i.val - k.val < m by omega, show x.val < m by omega,
                    ↓reduceIte]
                  rw [blockInterchangeFwdVal_of_block_two ⟨hij, hjk, hkl⟩ (by omega) (by omega)]
                  omega
                · rw [blockInterchangeInvVal_of_gt_right ⟨hij, hjk, hkl⟩ (by omega)]
                  by_cases hlt_xm : x.val < m
                  · simp only [hlt_xm, ↓reduceIte]
                    exact blockInterchangeFwdVal_of_gt_right ⟨hij, hjk, hkl⟩ (by omega)
                  · simp only [hlt_xm, ↓reduceIte]
                    exact blockInterchangeFwdVal_of_lt_left ⟨hij, hjk, hkl⟩ hi

end TwoBlockTransposition
