module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Family-Orthogonality, Operator Trajectories, Small Projection, and Traversal Lemmas

This module develops Hilbert-space traversal bounds against sequences of linear isometries (such as
local quantum gates) under standard Lean axioms:

1. Family-orthogonality of vectors and subspaces relative to a set `𝒢` of linear endomorphisms
   (`PaperLib.Quantum.IsOrthogonalRel`, `PaperLib.Quantum.IsSubspaceOrthogonalRel`), including
   adjoint symmetry and orthogonal-projection annihilation.
2. Iterated operator trajectories (`PaperLib.Quantum.applySeq`) and composed operator products
   (`PaperLib.Quantum.compSeq`), with norm preservation along isometric steps.
3. Orthogonal-projection identities for orthogonal subspaces `S ⊥ T` and nested subspaces
   `S, T ≤ U` using `Submodule.starProjection`.
4. The Small Projection Lemma (`PaperLib.Quantum.small_projection_lemma`,
   `PaperLib.Quantum.small_projection_lemma_of_id_mem`) and Modified Traversal Lemma
   (`PaperLib.Quantum.modified_traversal_linear_bound`,
   `PaperLib.Quantum.modified_traversal_lemma`).

## Main definitions

* `PaperLib.Quantum.IsOrthogonalRel`: vector orthogonality relative to an operator family `𝒢`.
* `PaperLib.Quantum.IsSubspaceOrthogonalRel`: subspace orthogonality relative to `𝒢`.
* `PaperLib.Quantum.applySeq`: iterated trajectory `ψ₀, U₀ ψ₀, …, U_{m-1} ⋯ U₀ ψ₀`.
* `PaperLib.Quantum.compSeq`: composed linear operator `U_{m-1} ∘ₗ ⋯ ∘ₗ U₀`.

## Main results

* `PaperLib.Quantum.IsSubspaceOrthogonalRel.starProjection_comp_starProjection`: `Π_T (U (Π_S v))`
  vanishes whenever `T` is `𝒢`-orthogonal to `S` and `U ∈ 𝒢`.
* `PaperLib.Quantum.small_projection_lemma`: bounds `‖Π_T ψ_i‖ ≤ i * ζ` and
  `1 - (i + 1) * ζ ≤ ‖Π_S ψ_i‖` when intermediate leakage outside `S ⊕ T` is at most `ζ`.
* `PaperLib.Quantum.modified_traversal_linear_bound`: linear traversal lower bound
  `1 - ε ≤ m * √(2 * (m + 1) * δ + ζ)`.
* `PaperLib.Quantum.modified_traversal_lemma`: squared traversal lower bound for `ε ≤ 1`.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, ISBN 978-1-107-00217-3.
* S. Gharibian and J. Sikora, *Ground state connectivity of local Hamiltonians*, SIAM Journal on
  Computing 47(3) (2018), 950–972, doi:10.1137/16M105732X.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Quantum

section FamilyOrthogonality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two vectors `ψ, φ ∈ H` are orthogonal relative to a family `𝒢` of `ℂ`-linear endomorphisms on
`H` if `⟪ψ, U φ⟫_ℂ = 0` for every `U ∈ 𝒢`. -/
@[expose]
def IsOrthogonalRel (𝒢 : Set (H →ₗ[ℂ] H)) (ψ φ : H) : Prop :=
  ∀ U ∈ 𝒢, ⟪ψ, U φ⟫_ℂ = 0

/-- Characterization of `IsOrthogonalRel` by vanishing matrix elements across `𝒢`. -/
theorem isOrthogonalRel_iff (𝒢 : Set (H →ₗ[ℂ] H)) (ψ φ : H) :
    IsOrthogonalRel 𝒢 ψ φ ↔ ∀ U ∈ 𝒢, ⟪ψ, U φ⟫_ℂ = 0 :=
  Iff.rfl

/-- If `𝒢` is closed under adjoints on a finite-dimensional complex inner product space, then
`IsOrthogonalRel 𝒢` is symmetric. -/
theorem IsOrthogonalRel.symm_of_adjoint [FiniteDimensional ℂ H]
    {𝒢 : Set (H →ₗ[ℂ] H)} (h𝒢 : ∀ U ∈ 𝒢, U.adjoint ∈ 𝒢)
    {ψ φ : H} (h : IsOrthogonalRel 𝒢 ψ φ) :
    IsOrthogonalRel 𝒢 φ ψ := by
  intro U hU
  have h1 : ⟪ψ, U.adjoint φ⟫_ℂ = 0 := h U.adjoint (h𝒢 U hU)
  rw [LinearMap.adjoint_inner_right] at h1
  exact inner_eq_zero_symm.mp h1

/-- Two subspaces `S, T ≤ H` are orthogonal relative to an operator family `𝒢` if every `ψ ∈ S`
and `φ ∈ T` satisfy `IsOrthogonalRel 𝒢 ψ φ`. -/
@[expose]
def IsSubspaceOrthogonalRel (𝒢 : Set (H →ₗ[ℂ] H)) (S T : Submodule ℂ H) : Prop :=
  ∀ ψ ∈ S, ∀ φ ∈ T, IsOrthogonalRel 𝒢 ψ φ

/-- Characterization of `IsSubspaceOrthogonalRel` by pairwise `IsOrthogonalRel`. -/
theorem isSubspaceOrthogonalRel_iff (𝒢 : Set (H →ₗ[ℂ] H)) (S T : Submodule ℂ H) :
    IsSubspaceOrthogonalRel 𝒢 S T ↔ ∀ ψ ∈ S, ∀ φ ∈ T, IsOrthogonalRel 𝒢 ψ φ :=
  Iff.rfl

/-- If `𝒢` is closed under adjoints on a finite-dimensional space, then
`IsSubspaceOrthogonalRel 𝒢` is symmetric. -/
theorem IsSubspaceOrthogonalRel.symm_of_adjoint [FiniteDimensional ℂ H]
    {𝒢 : Set (H →ₗ[ℂ] H)} (h𝒢 : ∀ U ∈ 𝒢, U.adjoint ∈ 𝒢)
    {S T : Submodule ℂ H} (h : IsSubspaceOrthogonalRel 𝒢 S T) :
    IsSubspaceOrthogonalRel 𝒢 T S :=
  fun φ hφ ψ hψ ↦ (h ψ hψ φ hφ).symm_of_adjoint h𝒢

/-- If `LinearMap.id ∈ 𝒢` and `S` is `𝒢`-orthogonal to `T`, then `S` and `T` are orthogonal in
the inner product. -/
theorem IsSubspaceOrthogonalRel.inner_eq_zero {𝒢 : Set (H →ₗ[ℂ] H)} (hid : LinearMap.id ∈ 𝒢)
    {S T : Submodule ℂ H} (h : IsSubspaceOrthogonalRel 𝒢 S T)
    {ψ φ : H} (hψ : ψ ∈ S) (hφ : φ ∈ T) :
    ⟪ψ, φ⟫_ℂ = 0 := by
  simpa [IsSubspaceOrthogonalRel, IsOrthogonalRel] using h ψ hψ φ hφ LinearMap.id hid

/-- If `T` is `𝒢`-orthogonal to `S`, then for every `U ∈ 𝒢` and `v ∈ S`, the orthogonal
projection of `U v` onto `T` vanishes. -/
theorem IsSubspaceOrthogonalRel.starProjection_comp_apply_eq_zero [FiniteDimensional ℂ H]
    {𝒢 : Set (H →ₗ[ℂ] H)} {S T : Submodule ℂ H} (h : IsSubspaceOrthogonalRel 𝒢 T S)
    {U : H →ₗ[ℂ] H} (hU : U ∈ 𝒢) {v : H} (hv : v ∈ S) :
    T.starProjection (U v) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  intro w hw
  exact h w hw v hv U hU

/-- If `T` is `𝒢`-orthogonal to `S` and `U ∈ 𝒢`, then `Π_T (U (Π_S v)) = 0` for every `v ∈ H`. -/
theorem IsSubspaceOrthogonalRel.starProjection_comp_starProjection [FiniteDimensional ℂ H]
    {𝒢 : Set (H →ₗ[ℂ] H)} {S T : Submodule ℂ H} (h : IsSubspaceOrthogonalRel 𝒢 T S)
    {U : H →ₗ[ℂ] H} (hU : U ∈ 𝒢) (v : H) :
    T.starProjection (U (S.starProjection v)) = 0 :=
  h.starProjection_comp_apply_eq_zero hU (Submodule.starProjection_apply_mem S v)

end FamilyOrthogonality

section Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def applySeqAux {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) (ψ₀ : H) :
    ∀ k : ℕ, k ≤ m → H
  | 0, _ => ψ₀
  | k + 1, hk => U ⟨k, hk⟩ (applySeqAux U ψ₀ k (Nat.le_of_succ_le hk))

/-- Iterated operator trajectory `ψ₀, U₀ ψ₀, …, U_{m-1} ⋯ U₀ ψ₀` indexed by `Fin (m + 1)`. -/
def applySeq {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) (ψ₀ : H) (i : Fin (m + 1)) : H :=
  applySeqAux U ψ₀ i.val (Nat.le_of_lt_succ i.isLt)

/-- The initial state of `applySeq U ψ₀` is `ψ₀`. -/
@[simp]
theorem applySeq_zero {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) (ψ₀ : H) :
    applySeq U ψ₀ 0 = ψ₀ := by
  unfold applySeq applySeqAux
  rfl

/-- Step recurrence of `applySeq`: applying `U i` to the `i`-th state yields the `(i + 1)`-th
state. -/
@[simp]
theorem applySeq_succ {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) (ψ₀ : H) (i : Fin m) :
    applySeq U ψ₀ i.succ = U i (applySeq U ψ₀ i.castSucc) := by
  unfold applySeq
  rfl

/-- If every operator in `U` preserves vector norms, then every state along `applySeq U ψ₀` has
the same norm as `ψ₀`. -/
theorem norm_applySeq {m : ℕ} {U : Fin m → (H →ₗ[ℂ] H)}
    (hU : ∀ j v, ‖U j v‖ = ‖v‖) (ψ₀ : H) (i : Fin (m + 1)) :
    ‖applySeq U ψ₀ i‖ = ‖ψ₀‖ := by
  refine Fin.induction ?_ ?_ i
  · simp
  · intro j ih
    rw [applySeq_succ, hU, ih]

private def compSeqAux {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) :
    ∀ k : ℕ, k ≤ m → (H →ₗ[ℂ] H)
  | 0, _ => LinearMap.id
  | k + 1, hk => U ⟨k, hk⟩ ∘ₗ compSeqAux U k (Nat.le_of_succ_le hk)

/-- The composed linear operator `U_{m-1} ∘ₗ ⋯ ∘ₗ U₀` of a sequence of `m` linear operators. -/
def compSeq {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H :=
  compSeqAux U m le_rfl

/-- Evaluating `compSeq ∅` yields the identity operator. -/
@[simp]
theorem compSeq_zero (U : Fin 0 → (H →ₗ[ℂ] H)) :
    compSeq U = LinearMap.id := by
  unfold compSeq compSeqAux
  rfl

/-- Evaluating `compSeq U` on `ψ₀` yields the final state `applySeq U ψ₀ (Fin.last m)`. -/
@[simp]
theorem compSeq_apply {m : ℕ} (U : Fin m → (H →ₗ[ℂ] H)) (ψ₀ : H) :
    compSeq U ψ₀ = applySeq U ψ₀ (Fin.last m) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      compSeqAux U k hk ψ₀ = applySeqAux U ψ₀ k hk from h m le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    simp only [compSeqAux, applySeqAux, LinearMap.comp_apply]
    rw [ih (Nat.le_of_succ_le hk)]

end Trajectory

section ProjectionCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- If `S` and `T` are orthogonal subspaces and `u ∈ S`, then `Π_T u = 0`. -/
theorem starProjection_apply_of_orthogonal {S T : Submodule ℂ H}
    (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) {u : H} (hu : u ∈ S) :
    T.starProjection u = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  intro v hv
  exact inner_eq_zero_symm.mp (hST u hu v hv)

/-- If `S` and `T` are orthogonal subspaces, then `Π_T (Π_S v) = 0` for all `v ∈ H`. -/
theorem starProjection_comp_starProjection_of_orthogonal {S T : Submodule ℂ H}
    (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    T.starProjection (S.starProjection v) = 0 :=
  starProjection_apply_of_orthogonal hST (Submodule.starProjection_apply_mem S v)

/-- The sum `Q = Π_S + Π_T` of two orthogonal projections is symmetric. -/
theorem starProjection_add_isSymmetric (S T : Submodule ℂ H) :
    ((S.starProjection + T.starProjection : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, add_apply, inner_add_left,
    inner_add_right, Submodule.inner_starProjection_left_eq_right]

/-- If `S` and `T` are orthogonal subspaces, then `Q = Π_S + Π_T` is idempotent. -/
theorem starProjection_add_idem {S T : Submodule ℂ H}
    (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    (S.starProjection + T.starProjection) ((S.starProjection + T.starProjection) v) =
      (S.starProjection + T.starProjection) v := by
  have hTS : ∀ u ∈ T, ∀ w ∈ S, ⟪u, w⟫_ℂ = 0 :=
    fun u hu w hw ↦ inner_eq_zero_symm.mp (hST w hw u hu)
  have hS : S.starProjection (S.starProjection v) = S.starProjection v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)
  have hT : T.starProjection (T.starProjection v) = T.starProjection v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem T v)
  simp only [add_apply, map_add, hS, hT,
    starProjection_comp_starProjection_of_orthogonal hST,
    starProjection_comp_starProjection_of_orthogonal hTS, add_zero, zero_add]

/-- Pythagorean decomposition `‖(Π_S + Π_T) v‖ ^ 2 = ‖Π_S v‖ ^ 2 + ‖Π_T v‖ ^ 2` for `S ⊥ T`. -/
theorem norm_sq_starProjection_add {S T : Submodule ℂ H}
    (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    ‖(S.starProjection + T.starProjection) v‖ ^ 2 =
      ‖S.starProjection v‖ ^ 2 + ‖T.starProjection v‖ ^ 2 := by
  have horth : ⟪S.starProjection v, T.starProjection v⟫_ℂ = 0 :=
    hST _ (Submodule.starProjection_apply_mem S v) _ (Submodule.starProjection_apply_mem T v)
  simpa only [add_apply, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (S.starProjection v) (T.starProjection v) horth

/-- Complement Pythagorean identity `‖(Π_S + Π_T - id) v‖ ^ 2 = ‖v‖ ^ 2 - ‖(Π_S + Π_T) v‖ ^ 2`
when `S ⊥ T`. -/
theorem norm_sq_starProjection_add_sub_id {S T : Submodule ℂ H}
    (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    ‖(S.starProjection + T.starProjection - ContinuousLinearMap.id ℂ H) v‖ ^ 2 =
      ‖v‖ ^ 2 - ‖(S.starProjection + T.starProjection) v‖ ^ 2 := by
  let Q : H →L[ℂ] H := S.starProjection + T.starProjection
  have hQ_idem : Q (Q v) = Q v := starProjection_add_idem hST v
  have hQ_symm : ∀ x y, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := starProjection_add_isSymmetric S T
  have horth : ⟪Q v, v - Q v⟫_ℂ = 0 := by
    rw [inner_sub_right, hQ_symm v (Q v), hQ_idem, hQ_symm v v, sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖v - Q v‖ ^ 2 := by
    have hsplit : Q v + (v - Q v) = v := add_sub_cancel _ _
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q v) (v - Q v) horth
    rw [hsplit] at h
    simpa only [sq] using h
  have hneg : ‖(Q - ContinuousLinearMap.id ℂ H) v‖ = ‖v - Q v‖ := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, norm_sub_rev]
  change ‖(Q - ContinuousLinearMap.id ℂ H) v‖ ^ 2 = ‖v‖ ^ 2 - ‖Q v‖ ^ 2
  rw [hneg]
  linarith

/-- For `S, T ≤ U` with `S ⊥ T`, the difference operator `P = Π_U - (Π_S + Π_T)` is symmetric. -/
theorem starProjection_sub_add_isSymmetric (S T U : Submodule ℂ H) :
    ((U.starProjection - (S.starProjection + T.starProjection) : H →L[ℂ] H) :
      H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, sub_apply,
    add_apply, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, Submodule.inner_starProjection_left_eq_right]

/-- For `S, T ≤ U` with `S ⊥ T`, the difference operator `P = Π_U - (Π_S + Π_T)` is idempotent. -/
theorem starProjection_sub_add_idem {S T U : Submodule ℂ H}
    (hSU : S ≤ U) (hTU : T ≤ U) (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    (U.starProjection - (S.starProjection + T.starProjection))
      ((U.starProjection - (S.starProjection + T.starProjection)) v) =
      (U.starProjection - (S.starProjection + T.starProjection)) v := by
  let Q : H →L[ℂ] H := S.starProjection + T.starProjection
  have hQ_idem : Q (Q v) = Q v := starProjection_add_idem hST v
  have hU_idem : U.starProjection (U.starProjection v) = U.starProjection v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v)
  have hSU_app : S.starProjection (U.starProjection v) = S.starProjection v := by
    have h := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hSU) v
    simpa only [ContinuousLinearMap.comp_apply] using h
  have hTU_app : T.starProjection (U.starProjection v) = T.starProjection v := by
    have h := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hTU) v
    simpa only [ContinuousLinearMap.comp_apply] using h
  have hQU : Q (U.starProjection v) = Q v := by
    simp only [Q, add_apply, hSU_app, hTU_app]
  have hUQ : U.starProjection (Q v) = Q v :=
    Submodule.starProjection_eq_self_iff.mpr
      (U.add_mem (hSU (Submodule.starProjection_apply_mem S v))
        (hTU (Submodule.starProjection_apply_mem T v)))
  change (U.starProjection - Q) ((U.starProjection - Q) v) = (U.starProjection - Q) v
  simp only [sub_apply, map_sub, hU_idem, hUQ, hQU, hQ_idem]
  abel

/-- For `S, T ≤ U` with `S ⊥ T`, `‖(Π_U - (Π_S + Π_T)) v‖ ^ 2 = ‖Π_U v‖ ^ 2 - ‖(Π_S + Π_T) v‖ ^ 2`.
-/
theorem norm_sq_starProjection_sub_add {S T U : Submodule ℂ H}
    (hSU : S ≤ U) (hTU : T ≤ U) (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    ‖(U.starProjection - (S.starProjection + T.starProjection)) v‖ ^ 2 =
      ‖U.starProjection v‖ ^ 2 - ‖(S.starProjection + T.starProjection) v‖ ^ 2 := by
  let Q : H →L[ℂ] H := S.starProjection + T.starProjection
  let P : H →L[ℂ] H := U.starProjection - Q
  have hQ_idem : Q (Q v) = Q v := starProjection_add_idem hST v
  have hQ_symm : ∀ x y, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := starProjection_add_isSymmetric S T
  have hSU_app : S.starProjection (U.starProjection v) = S.starProjection v := by
    have h := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hSU) v
    simpa only [ContinuousLinearMap.comp_apply] using h
  have hTU_app : T.starProjection (U.starProjection v) = T.starProjection v := by
    have h := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hTU) v
    simpa only [ContinuousLinearMap.comp_apply] using h
  have hQU : Q (U.starProjection v) = Q v := by
    simp only [Q, add_apply, hSU_app, hTU_app]
  have horth : ⟪Q v, P v⟫_ℂ = 0 := by
    change ⟪Q v, U.starProjection v - Q v⟫_ℂ = 0
    rw [inner_sub_right, hQ_symm v (U.starProjection v), hQU, hQ_symm v (Q v), hQ_idem, sub_self]
  have hsplit : Q v + P v = U.starProjection v := add_sub_cancel _ _
  have hpyth : ‖U.starProjection v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖P v‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q v) (P v) horth
    rw [hsplit] at h
    simpa only [sq] using h
  change ‖P v‖ ^ 2 = ‖U.starProjection v‖ ^ 2 - ‖Q v‖ ^ 2
  linarith

/-- Rearranged form `‖(Π_S + Π_T) v‖ ^ 2 = ‖Π_U v‖ ^ 2 - ‖(Π_U - (Π_S + Π_T)) v‖ ^ 2`. -/
theorem norm_sq_starProjection_add_eq_sub {S T U : Submodule ℂ H}
    (hSU : S ≤ U) (hTU : T ≤ U) (hST : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) (v : H) :
    ‖(S.starProjection + T.starProjection) v‖ ^ 2 =
      ‖U.starProjection v‖ ^ 2 -
        ‖(U.starProjection - (S.starProjection + T.starProjection)) v‖ ^ 2 := by
  have h := norm_sq_starProjection_sub_add hSU hTU hST v
  linarith

end ProjectionCalculus

section SmallProjectionAndTraversal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma norm_id_sub_starProjection_sub_eq (S T : Submodule ℂ H) (v : H) :
    ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection) v‖ =
      ‖(S.starProjection + T.starProjection - ContinuousLinearMap.id ℂ H) v‖ := by
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.id_apply, sub_sub]
  exact norm_sub_rev _ _

/-- **Small Projection Lemma**: Let `S, T ≤ H` be orthogonal subspaces with `T` orthogonal to `S`
relative to `𝒢`, and let `U₀, …, U_{m-1} ∈ 𝒢` be linear isometries. If `ψ₀ ∈ S` has unit norm
`‖ψ₀‖ = 1` and every intermediate state `ψ_{i+1}` satisfies `‖(I - Π_S - Π_T) ψ_{i+1}‖ ≤ ζ`, then
`‖Π_T ψ_i‖ ≤ i * ζ` and `1 - (i + 1) * ζ ≤ ‖Π_S ψ_i‖` for every `i : Fin (m + 1)`. -/
theorem small_projection_lemma {m : ℕ} {𝒢 : Set (H →ₗ[ℂ] H)}
    {S T : Submodule ℂ H} (hST_orth : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0)
    (hTS : IsSubspaceOrthogonalRel 𝒢 T S)
    {U : Fin m → (H →ₗ[ℂ] H)} (hU_mem : ∀ j, U j ∈ 𝒢)
    (hU_iso : ∀ j v, ‖U j v‖ = ‖v‖)
    {ψ₀ : H} (hψ₀_mem : ψ₀ ∈ S) (hψ₀_norm : ‖ψ₀‖ = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hLeak : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection)
        (applySeq U ψ₀ i.succ)‖ ≤ ζ)
    (i : Fin (m + 1)) :
    ‖T.starProjection (applySeq U ψ₀ i)‖ ≤ (i : ℝ) * ζ ∧
      1 - ((i : ℝ) + 1) * ζ ≤ ‖S.starProjection (applySeq U ψ₀ i)‖ := by
  have hnorm_all : ∀ k : Fin (m + 1), ‖applySeq U ψ₀ k‖ = 1 := fun k ↦ by
    rw [norm_applySeq hU_iso, hψ₀_norm]
  have hLeak_all : ∀ k : Fin (m + 1),
      ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection)
        (applySeq U ψ₀ k)‖ ≤ ζ := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simp only [applySeq_zero, sub_apply, ContinuousLinearMap.id_apply,
        Submodule.starProjection_eq_self_iff.mpr hψ₀_mem,
        starProjection_apply_of_orthogonal hST_orth hψ₀_mem, sub_self, norm_zero]
      exact hζ
    · intro j
      exact hLeak j
  have hT_bound : ∀ k : Fin (m + 1), ‖T.starProjection (applySeq U ψ₀ k)‖ ≤ (k : ℝ) * ζ := by
    intro k
    refine Fin.induction ?_ ?_ k
    · simp [starProjection_apply_of_orthogonal hST_orth hψ₀_mem]
    · intro j ih
      let ψj := applySeq U ψ₀ j.castSucc
      let E : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection
      have hdecomp : ψj = S.starProjection ψj + T.starProjection ψj + E ψj := by
        simp only [E, sub_apply, ContinuousLinearMap.id_apply]
        abel
      have hstep : T.starProjection (applySeq U ψ₀ j.succ) =
          T.starProjection (U j (T.starProjection ψj)) + T.starProjection (U j (E ψj)) := by
        rw [applySeq_succ]
        change T.starProjection (U j ψj) = _
        conv_lhs => rw [hdecomp]
        rw [map_add, map_add, map_add, map_add,
          hTS.starProjection_comp_starProjection (hU_mem j) ψj, zero_add]
      have h1 : ‖T.starProjection (U j (T.starProjection ψj))‖ ≤ ‖T.starProjection ψj‖ := by
        calc ‖T.starProjection (U j (T.starProjection ψj))‖
            ≤ ‖U j (T.starProjection ψj)‖ := T.norm_starProjection_apply_le _
          _ = ‖T.starProjection ψj‖ := hU_iso j _
      have h2 : ‖T.starProjection (U j (E ψj))‖ ≤ ‖E ψj‖ := by
        calc ‖T.starProjection (U j (E ψj))‖
            ≤ ‖U j (E ψj)‖ := T.norm_starProjection_apply_le _
          _ = ‖E ψj‖ := hU_iso j _
      have hEj : ‖E ψj‖ ≤ ζ := hLeak_all j.castSucc
      calc ‖T.starProjection (applySeq U ψ₀ j.succ)‖
          = ‖T.starProjection (U j (T.starProjection ψj)) + T.starProjection (U j (E ψj))‖ := by
            rw [hstep]
        _ ≤ ‖T.starProjection (U j (T.starProjection ψj))‖ + ‖T.starProjection (U j (E ψj))‖ :=
            norm_add_le _ _
        _ ≤ ‖T.starProjection ψj‖ + ‖E ψj‖ := add_le_add h1 h2
        _ ≤ (j.castSucc : ℝ) * ζ + ζ := add_le_add ih hEj
        _ = ((j.succ : Fin (m + 1)) : ℝ) * ζ := by
            simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
  have hTi := hT_bound i
  refine ⟨hTi, ?_⟩
  let ψi := applySeq U ψ₀ i
  let E : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection
  have hsplit : ψi = S.starProjection ψi + T.starProjection ψi + E ψi := by
    simp only [E, sub_apply, ContinuousLinearMap.id_apply]
    abel
  have htri : ‖ψi‖ ≤ ‖S.starProjection ψi‖ + ‖T.starProjection ψi‖ + ‖E ψi‖ := by
    calc ‖ψi‖ = ‖S.starProjection ψi + T.starProjection ψi + E ψi‖ := by rw [← hsplit]
      _ ≤ ‖S.starProjection ψi + T.starProjection ψi‖ + ‖E ψi‖ := norm_add_le _ _
      _ ≤ ‖S.starProjection ψi‖ + ‖T.starProjection ψi‖ + ‖E ψi‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  have hnorm_i : ‖ψi‖ = 1 := hnorm_all i
  have hEi : ‖E ψi‖ ≤ ζ := hLeak_all i
  linarith

/-- Variant of `small_projection_lemma` when `LinearMap.id ∈ 𝒢`, automatically deducing
orthogonality of `S` and `T` from `IsSubspaceOrthogonalRel 𝒢 T S`. -/
theorem small_projection_lemma_of_id_mem {m : ℕ} {𝒢 : Set (H →ₗ[ℂ] H)}
    (hid : LinearMap.id ∈ 𝒢) {S T : Submodule ℂ H} (hTS : IsSubspaceOrthogonalRel 𝒢 T S)
    {U : Fin m → (H →ₗ[ℂ] H)} (hU_mem : ∀ j, U j ∈ 𝒢)
    (hU_iso : ∀ j v, ‖U j v‖ = ‖v‖)
    {ψ₀ : H} (hψ₀_mem : ψ₀ ∈ S) (hψ₀_norm : ‖ψ₀‖ = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hLeak : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection)
        (applySeq U ψ₀ i.succ)‖ ≤ ζ)
    (i : Fin (m + 1)) :
    ‖T.starProjection (applySeq U ψ₀ i)‖ ≤ (i : ℝ) * ζ ∧
      1 - ((i : ℝ) + 1) * ζ ≤ ‖S.starProjection (applySeq U ψ₀ i)‖ := by
  have hST_orth : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0 :=
    fun u hu v hv ↦ inner_eq_zero_symm.mp (hTS.inner_eq_zero hid hv hu)
  exact small_projection_lemma hST_orth hTS hU_mem hU_iso hψ₀_mem hψ₀_norm hζ hLeak i

/-- **Modified Traversal Lemma (linear form)**: Let `S, T ≤ U` with `S ⊥ T` and `U ⊥ V`, where `T`
is `𝒢`-orthogonal to `S` and `V` is `𝒢`-orthogonal to `U`. If an isometric trajectory
`W₀, …, W_{m-1} ∈ 𝒢` starts from a unit vector `ψ₀ ∈ S`, ends within distance `ε` of a unit vector
`φ ∈ T`, and satisfies `‖(I - Π_U - Π_V) ψ_{i+1}‖ ≤ δ` and
`‖(Π_U - (Π_S + Π_T)) ψ_{i+1}‖ ^ 2 ≤ ζ` for all `i : Fin m`, then
`1 - ε ≤ m * √(2 * (m + 1) * δ + ζ)`. -/
theorem modified_traversal_linear_bound {m : ℕ} {𝒢 : Set (H →ₗ[ℂ] H)}
    {S T U V : Submodule ℂ H}
    (hSU : S ≤ U) (hTU : T ≤ U)
    (hST_orth : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0)
    (hUV_orth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℂ = 0)
    (hTS : IsSubspaceOrthogonalRel 𝒢 T S) (hVU : IsSubspaceOrthogonalRel 𝒢 V U)
    {W : Fin m → (H →ₗ[ℂ] H)} (hW_mem : ∀ j, W j ∈ 𝒢)
    (hW_iso : ∀ j v, ‖W j v‖ = ‖v‖)
    {ψ₀ φ : H} (hψ₀_mem : ψ₀ ∈ S) (hψ₀_norm : ‖ψ₀‖ = 1)
    (hφ_mem : φ ∈ T) (hφ_norm : ‖φ‖ = 1)
    {ε δ ζ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ‖φ - applySeq W ψ₀ (Fin.last m)‖ ≤ ε)
    (hLeak : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ H - U.starProjection - V.starProjection)
        (applySeq W ψ₀ i.succ)‖ ≤ δ)
    (hP : ∀ i : Fin m,
      ‖(U.starProjection - (S.starProjection + T.starProjection))
        (applySeq W ψ₀ i.succ)‖ ^ 2 ≤ ζ) :
    1 - ε ≤ (m : ℝ) * Real.sqrt (2 * ((m : ℝ) + 1) * δ + ζ) := by
  let η : ℝ := Real.sqrt (2 * ((m : ℝ) + 1) * δ + ζ)
  have hη_nonneg : 0 ≤ η := Real.sqrt_nonneg _
  have hLeak_ST : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection)
        (applySeq W ψ₀ i.succ)‖ ≤ η := by
    intro i
    let ψ := applySeq W ψ₀ i.succ
    have hU_lower : 1 - ((i.succ : Fin (m + 1)) : ℝ) * δ - δ ≤ ‖U.starProjection ψ‖ := by
      have hsp := small_projection_lemma hUV_orth hVU hW_mem hW_iso (hSU hψ₀_mem) hψ₀_norm hδ
        hLeak i.succ
      linarith [hsp.2]
    have hi_le : ((i.succ : Fin (m + 1)) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ i.succ.isLt
    have hU_lower' : 1 - ((m : ℝ) + 1) * δ ≤ ‖U.starProjection ψ‖ := by
      have hmul : ((i.succ : Fin (m + 1)) : ℝ) * δ ≤ (m : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hi_le hδ
      linarith
    have hU_sq : 1 - 2 * ((m : ℝ) + 1) * δ ≤ ‖U.starProjection ψ‖ ^ 2 := by
      by_cases h1 : 0 ≤ 1 - ((m : ℝ) + 1) * δ
      · have hsq : (1 - ((m : ℝ) + 1) * δ) ^ 2 ≤ ‖U.starProjection ψ‖ ^ 2 :=
          pow_le_pow_left₀ h1 hU_lower' 2
        have hexp : 1 - 2 * ((m : ℝ) + 1) * δ ≤ (1 - ((m : ℝ) + 1) * δ) ^ 2 := by
          nlinarith [sq_nonneg (((m : ℝ) + 1) * δ)]
        exact le_trans hexp hsq
      · push Not at h1
        have hnonneg : 0 ≤ ‖U.starProjection ψ‖ ^ 2 := sq_nonneg _
        linarith
    have hnorm_ψ : ‖ψ‖ = 1 := by
      rw [norm_applySeq hW_iso, hψ₀_norm]
    have hQ_sub :
        ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection) ψ‖ ^ 2 =
          1 - ‖U.starProjection ψ‖ ^ 2 +
            ‖(U.starProjection - (S.starProjection + T.starProjection)) ψ‖ ^ 2 := by
      rw [norm_id_sub_starProjection_sub_eq, norm_sq_starProjection_add_sub_id hST_orth,
        norm_sq_starProjection_add_eq_sub hSU hTU hST_orth, hnorm_ψ]
      ring
    have hsq_bound :
        ‖(ContinuousLinearMap.id ℂ H - S.starProjection - T.starProjection) ψ‖ ^ 2 ≤
          2 * ((m : ℝ) + 1) * δ + ζ := by
      have hPi := hP i
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hsp_last :=
    small_projection_lemma hST_orth hTS hW_mem hW_iso hψ₀_mem hψ₀_norm hη_nonneg hLeak_ST
      (Fin.last m)
  have hT_last : ‖T.starProjection (applySeq W ψ₀ (Fin.last m))‖ ≤ (m : ℝ) * η := by
    simpa [Fin.val_last] using hsp_last.1
  have hφ_proj : T.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφ_mem
  have hdiff_proj :
      ‖φ - T.starProjection (applySeq W ψ₀ (Fin.last m))‖ ≤ ε := by
    calc ‖φ - T.starProjection (applySeq W ψ₀ (Fin.last m))‖
        = ‖T.starProjection (φ - applySeq W ψ₀ (Fin.last m))‖ := by
          rw [map_sub, hφ_proj]
      _ ≤ ‖φ - applySeq W ψ₀ (Fin.last m)‖ := T.norm_starProjection_apply_le _
      _ ≤ ε := hclose
  have hrev : ‖φ‖ - ‖T.starProjection (applySeq W ψ₀ (Fin.last m))‖ ≤
      ‖φ - T.starProjection (applySeq W ψ₀ (Fin.last m))‖ :=
    norm_sub_norm_le φ (T.starProjection (applySeq W ψ₀ (Fin.last m)))
  linarith

/-- **Modified Traversal Lemma**: Under the hypotheses of `modified_traversal_linear_bound` with
`ε ≤ 1`, there exists an index `i : Fin m` (in particular `m > 0`) such that
`((1 - ε) / m) ^ 2 - 2 * (m + 1) * δ ≤ ‖(Π_U - (Π_S + Π_T)) ψ_{i+1}‖ ^ 2`. -/
theorem modified_traversal_lemma {m : ℕ} {𝒢 : Set (H →ₗ[ℂ] H)}
    {S T U V : Submodule ℂ H}
    (hSU : S ≤ U) (hTU : T ≤ U)
    (hST_orth : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0)
    (hUV_orth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℂ = 0)
    (hTS : IsSubspaceOrthogonalRel 𝒢 T S) (hVU : IsSubspaceOrthogonalRel 𝒢 V U)
    {W : Fin m → (H →ₗ[ℂ] H)} (hW_mem : ∀ j, W j ∈ 𝒢)
    (hW_iso : ∀ j v, ‖W j v‖ = ‖v‖)
    {ψ₀ φ : H} (hψ₀_mem : ψ₀ ∈ S) (hψ₀_norm : ‖ψ₀‖ = 1)
    (hφ_mem : φ ∈ T) (hφ_norm : ‖φ‖ = 1)
    {ε δ : ℝ} (hε₁ : ε ≤ 1) (hδ : 0 ≤ δ)
    (hclose : ‖φ - applySeq W ψ₀ (Fin.last m)‖ ≤ ε)
    (hLeak : ∀ i : Fin m,
      ‖(ContinuousLinearMap.id ℂ H - U.starProjection - V.starProjection)
        (applySeq W ψ₀ i.succ)‖ ≤ δ) :
    ∃ i : Fin m,
      ((1 - ε) / (m : ℝ)) ^ 2 - 2 * ((m : ℝ) + 1) * δ ≤
        ‖(U.starProjection - (S.starProjection + T.starProjection))
          (applySeq W ψ₀ i.succ)‖ ^ 2 := by
  have hm_ne : m ≠ 0 := by
    rintro rfl
    have hlast : applySeq W ψ₀ (Fin.last 0) = ψ₀ := rfl
    rw [hlast] at hclose
    have horth : ⟪φ, -ψ₀⟫_ℂ = 0 := by
      rw [inner_neg_right, inner_eq_zero_symm.mp (hST_orth ψ₀ hψ₀_mem φ hφ_mem), neg_zero]
    have hsq : ‖φ - ψ₀‖ ^ 2 = 2 := by
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero φ (-ψ₀) horth
      rw [← sub_eq_add_neg, norm_neg, hφ_norm, hψ₀_norm] at hpyth
      simpa only [sq] using by linarith
    have hε_sq : ‖φ - ψ₀‖ ^ 2 ≤ 1 := by
      have hle : ‖φ - ψ₀‖ ≤ 1 := le_trans hclose hε₁
      nlinarith [norm_nonneg (φ - ψ₀)]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hm_ne
  by_contra hcontra
  push Not at hcontra
  let B : ℝ := ((1 - ε) / (m : ℝ)) ^ 2 - 2 * ((m : ℝ) + 1) * δ
  by_cases hB_nonpos : B ≤ 0
  · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm_ne⟩
    have hlt := hcontra i0
    have hnonneg :
        0 ≤ ‖(U.starProjection - (S.starProjection + T.starProjection))
          (applySeq W ψ₀ i0.succ)‖ ^ 2 := sq_nonneg _
    linarith
  · push Not at hB_nonpos
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm_ne⟩, Finset.mem_univ _⟩
    let f : Fin m → ℝ := fun i ↦
      ‖(U.starProjection - (S.starProjection + T.starProjection))
        (applySeq W ψ₀ i.succ)‖ ^ 2
    obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ f hne
    let ζ : ℝ := f i_max
    have hP : ∀ i : Fin m, f i ≤ ζ := fun i ↦ hi_max i (Finset.mem_univ i)
    have hlin := modified_traversal_linear_bound hSU hTU hST_orth hUV_orth hTS hVU
      hW_mem hW_iso hψ₀_mem hψ₀_norm hφ_mem hφ_norm hδ hclose hLeak hP
    have hζ_lt : ζ < B := hcontra i_max
    have hrad_lt : 2 * ((m : ℝ) + 1) * δ + ζ < ((1 - ε) / (m : ℝ)) ^ 2 := by
      dsimp only [B] at hζ_lt
      linarith
    have h1ε : 0 ≤ (1 - ε) / (m : ℝ) := div_nonneg (by linarith) (le_of_lt hm_pos)
    have hsqrt_lt : Real.sqrt (2 * ((m : ℝ) + 1) * δ + ζ) < (1 - ε) / (m : ℝ) := by
      calc Real.sqrt (2 * ((m : ℝ) + 1) * δ + ζ)
          < Real.sqrt (((1 - ε) / (m : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hrad_lt
        _ = (1 - ε) / (m : ℝ) := Real.sqrt_sq h1ε
    have hmul_lt : (m : ℝ) * Real.sqrt (2 * ((m : ℝ) + 1) * δ + ζ) < 1 - ε := by
      have h := mul_lt_mul_of_pos_left hsqrt_lt hm_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hm_pos)] at h
    linarith

end SmallProjectionAndTraversal

section PrivateWitnesses

private noncomputable def basisFin3 (k : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single k 1

private lemma norm_basisFin3 (k : Fin 3) : ‖basisFin3 k‖ = 1 := by
  simp [basisFin3]

private lemma inner_basisFin3_ne {j k : Fin 3} (h : j ≠ k) :
    ⟪basisFin3 j, basisFin3 k⟫_ℂ = 0 := by
  simp [basisFin3, EuclideanSpace.inner_single_left, h]

private noncomputable def cyclicShiftFin3 :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun x := WithLp.toLp 2 (fun
    | 0 => x.ofLp 2
    | 1 => x.ofLp 0
    | 2 => x.ofLp 1)
  map_add' _ _ := by
    ext i
    fin_cases i <;> rfl
  map_smul' _ _ := by
    ext i
    fin_cases i <;> rfl

private lemma cyclicShiftFin3_basis0 : cyclicShiftFin3 (basisFin3 0) = basisFin3 1 := by
  ext i
  fin_cases i <;> simp [cyclicShiftFin3, basisFin3]

private lemma cyclicShiftFin3_basis1 : cyclicShiftFin3 (basisFin3 1) = basisFin3 2 := by
  ext i
  fin_cases i <;> simp [cyclicShiftFin3, basisFin3]

private lemma norm_cyclicShiftFin3 (x : EuclideanSpace ℂ (Fin 3)) :
    ‖cyclicShiftFin3 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change ‖x.ofLp 2‖ ^ 2 + ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 =
    ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2
  ring

private theorem modified_traversal_nonvacuity :
    ∃ (𝒢 : Set (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
      (S T U V : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (W : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
      (ψ₀ φ : EuclideanSpace ℂ (Fin 3)),
      S ≤ U ∧ T ≤ U ∧
      (∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0) ∧
      (∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℂ = 0) ∧
      IsSubspaceOrthogonalRel 𝒢 T S ∧ IsSubspaceOrthogonalRel 𝒢 V U ∧
      (∀ j, W j ∈ 𝒢) ∧ (∀ j v, ‖W j v‖ = ‖v‖) ∧
      ψ₀ ∈ S ∧ ‖ψ₀‖ = 1 ∧ φ ∈ T ∧ ‖φ‖ = 1 ∧
      ‖φ - applySeq W ψ₀ (Fin.last 2)‖ ≤ 0 ∧
      (∀ i : Fin 2,
        ‖(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 3)) -
            U.starProjection - V.starProjection)
          (applySeq W ψ₀ i.succ)‖ ≤ 0) ∧
      ∃ i : Fin 2,
        ((1 - (0 : ℝ)) / (2 : ℝ)) ^ 2 ≤
          ‖(U.starProjection - (S.starProjection + T.starProjection))
            (applySeq W ψ₀ i.succ)‖ ^ 2 := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ℂ ∙ basisFin3 0
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ℂ ∙ basisFin3 2
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ⊤
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ⊥
  let 𝒢 : Set (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := {cyclicShiftFin3}
  let W : Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    fun _ ↦ cyclicShiftFin3
  have hSU : S ≤ U := le_top
  have hTU : T ≤ U := le_top
  have hST_orth : ∀ u ∈ S, ∀ v ∈ T, ⟪u, v⟫_ℂ = 0 := by
    intro u hu v hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [inner_smul_left, inner_smul_right, inner_basisFin3_ne (by decide)]
    ring
  have hUV_orth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℂ = 0 := by
    intro u _ v hv
    have hv0 : v = 0 := by simpa [V] using hv
    rw [hv0, inner_zero_right]
  have hTS : IsSubspaceOrthogonalRel 𝒢 T S := by
    intro w hw u hu A hA
    rcases Set.mem_singleton_iff.mp hA with rfl
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨b, rfl⟩
    rw [map_smul, cyclicShiftFin3_basis0, inner_smul_left, inner_smul_right,
      inner_basisFin3_ne (by decide)]
    ring
  have hVU : IsSubspaceOrthogonalRel 𝒢 V U := by
    intro w hw _ _ _ _
    have hw0 : w = 0 := by simpa [V] using hw
    rw [hw0, inner_zero_left]
  have hW_mem : ∀ j, W j ∈ 𝒢 := fun _ ↦ Set.mem_singleton _
  have hW_iso : ∀ j v, ‖W j v‖ = ‖v‖ := fun _ v ↦ norm_cyclicShiftFin3 v
  have hψ₀_mem : basisFin3 0 ∈ S := Submodule.mem_span_singleton_self _
  have hφ_mem : basisFin3 2 ∈ T := Submodule.mem_span_singleton_self _
  have hlast : applySeq W (basisFin3 0) (Fin.last 2) = basisFin3 2 := by
    have h1 : applySeq W (basisFin3 0) (0 : Fin 2).succ = basisFin3 1 := cyclicShiftFin3_basis0
    have h2 : applySeq W (basisFin3 0) (Fin.last 2) =
        cyclicShiftFin3 (applySeq W (basisFin3 0) (0 : Fin 2).succ) := rfl
    rw [h2, h1, cyclicShiftFin3_basis1]
  have hclose : ‖basisFin3 2 - applySeq W (basisFin3 0) (Fin.last 2)‖ ≤ (0 : ℝ) := by
    rw [hlast, sub_self, norm_zero]
  have hLeak : ∀ i : Fin 2,
      ‖(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 3)) -
          U.starProjection - V.starProjection)
        (applySeq W (basisFin3 0) i.succ)‖ ≤ (0 : ℝ) := by
    intro i
    simp [U, V, Submodule.starProjection_top, Submodule.starProjection_bot]
  have hconcl := modified_traversal_lemma hSU hTU hST_orth hUV_orth hTS hVU
    hW_mem hW_iso hψ₀_mem (norm_basisFin3 0) hφ_mem (norm_basisFin3 2)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl hclose hLeak
  refine ⟨𝒢, S, T, U, V, W, basisFin3 0, basisFin3 2,
    hSU, hTU, hST_orth, hUV_orth, hTS, hVU, hW_mem, hW_iso,
    hψ₀_mem, norm_basisFin3 0, hφ_mem, norm_basisFin3 2, hclose, hLeak, ?_⟩
  simpa using hconcl

end PrivateWitnesses

end PaperLib.Quantum
