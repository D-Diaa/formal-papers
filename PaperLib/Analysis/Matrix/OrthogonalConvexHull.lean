/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor

import Mathlib.Analysis.Convex.Combination
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Convex Hull of the Orthogonal Group, Spectral Unit Ball, and Nuclear-Norm LMO

Characterization of the real convex hull of the orthogonal group `Matrix.orthogonalGroup n ℝ` as
the closed spectral unit ball `Matrix.spectralUnitBall n = {X | ‖X‖_op ≤ 1}` over any finite
index type `n : Type*`, together with its convexity, compactness, exact Frobenius diameter
bound `2 * √|n|`, and variational linear-minimization characterization via the nuclear norm and
subdifferential.

All results are proved under standard Lean axioms.

## Main definitions

- `Matrix.spectralUnitBall`: the closed unit spectral ball `{X : Matrix n n ℝ | ‖X‖_op ≤ 1}` with
  respect to the Euclidean operator norm `Matrix.Norms.L2Operator`.

## Main results

- `Matrix.convex_spectralUnitBall`, `Matrix.orthogonalGroup_subset_spectralUnitBall`: convexity of
  `Matrix.spectralUnitBall n` and containment of `Matrix.orthogonalGroup n ℝ`.
- `Matrix.convexHull_orthogonalGroup`, `Matrix.isCompact_spectralUnitBall`,
  `Matrix.isClosed_spectralUnitBall`: Journée–Bach–Absil–Sepulchre characterization
  `convexHull ℝ (orthogonalGroup n ℝ) = spectralUnitBall n` and compactness.
- `Matrix.frobenius_norm_le_sqrt_card_of_mem_spectralUnitBall`,
  `Matrix.frobenius_norm_sub_le_two_mul_sqrt_card_of_mem_spectralUnitBall`: Frobenius-norm diameter
  bounds on `Matrix.spectralUnitBall n`.
- `Matrix.polarFactor_neg_mem_spectralUnitBall`, `Matrix.polarFactor_neg_attains_lmo`,
  `Matrix.isLeast_trace_transpose_mul_spectralUnitBall`,
  `Matrix.mul_transpose_mem_nuclearNormSubdiff_and_attains_lmo_of_svd`: linear minimization oracle
  over the spectral unit ball via `-Matrix.nuclearNorm (-G)` and `Matrix.nuclearNormSubdiff (-G)`.

## References

- M. Journée, F. Bach, P.-A. Absil, and R. Sepulchre, *Low-Rank Optimization on the Cone of
  Positive Semidefinite Matrices*, SIAM J. Optim. **20** (2010), no. 5, 2327–2351.
  `doi:10.1137/080731359`.
- G. A. Watson, *Characterization of the subdifferential of some matrix norms*, Linear Algebra
  Appl. **170** (1992), 33–45. `doi:10.1016/0024-3795(92)90407-2`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
- R. T. Rockafellar and R. J. B. Wets, *Variational Analysis*, Springer, 1998.
-/

public section

noncomputable section

namespace Matrix

open PaperLib.Matrix (polarFactor l2_opNorm_polarFactor_le_one
  polarFactor_eq_mul_transpose_of_real_svd_pos)

/-! ### 1. Closed Spectral Unit Ball -/

section SpectralUnitBall

open scoped Matrix.Norms.L2Operator in
/-- The closed unit spectral ball `{X : Matrix n n ℝ | ‖X‖_op ≤ 1}` with respect to the Euclidean
operator norm `Matrix.Norms.L2Operator`. -/
@[expose]
def spectralUnitBall (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℝ) :=
  {X | ‖X‖ ≤ 1}

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `Matrix.spectralUnitBall`. -/
theorem spectralUnitBall_def :
    spectralUnitBall n = {X : Matrix n n ℝ | ‖X‖ ≤ 1} := rfl

open scoped Matrix.Norms.L2Operator in
/-- Membership characterization of `Matrix.spectralUnitBall` under `Matrix.Norms.L2Operator`. -/
@[simp, grind =]
theorem mem_spectralUnitBall_iff {X : Matrix n n ℝ} :
    X ∈ spectralUnitBall n ↔ ‖X‖ ≤ 1 := Iff.rfl

/-- Norm-scope-independent membership characterization of `Matrix.spectralUnitBall`. -/
theorem mem_spectralUnitBall_iff_l2_opNorm {X : Matrix n n ℝ} :
    X ∈ spectralUnitBall n ↔
      @Norm.norm (Matrix n n ℝ) instL2OpNormedAddCommGroup.toNorm X ≤ 1 := Iff.rfl

/-- The zero matrix belongs to `Matrix.spectralUnitBall n`. -/
theorem zero_mem_spectralUnitBall : (0 : Matrix n n ℝ) ∈ spectralUnitBall n := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_spectralUnitBall_iff, norm_zero]
  exact zero_le_one

/-- `Matrix.spectralUnitBall n` is convex. -/
theorem convex_spectralUnitBall : Convex ℝ (spectralUnitBall n) := by
  open scoped Matrix.Norms.L2Operator in
  intro X hX Y hY a b ha hb hab
  rw [mem_spectralUnitBall_iff] at hX hY ⊢
  calc ‖a • X + b • Y‖ ≤ ‖a • X‖ + ‖b • Y‖ := norm_add_le _ _
    _ = |a| * ‖X‖ + |b| * ‖Y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = a * ‖X‖ + b * ‖Y‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- Every real orthogonal matrix belongs to `Matrix.spectralUnitBall n`. -/
theorem mem_spectralUnitBall_of_orthogonal {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Q ∈ spectralUnitBall n := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_spectralUnitBall_iff]
  exact l2_opNorm_unitary_le_one ⟨Q, hQ⟩

/-- The orthogonal group is contained in `Matrix.spectralUnitBall n`. -/
theorem orthogonalGroup_subset_spectralUnitBall :
    (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ⊆ spectralUnitBall n :=
  fun _ hQ ↦ mem_spectralUnitBall_of_orthogonal hQ

end SpectralUnitBall

/-! ### 2. Convex Hull of the Orthogonal Group -/

section ConvexHullOrthogonal

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sum_signWeights_fin :
    ∀ (k : ℕ) (σ : Fin k → ℝ),
      ∑ s : Fin k → Bool, (∏ i : Fin k, (1 + (if s i then (1 : ℝ) else -1) * σ i) / 2) = 1
  | 0, _ => by simp
  | k + 1, σ => by
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun ⟨b, s⟩ ↦ Fin.cons b s
        invFun := fun s ↦ (s 0, fun i ↦ s i.succ)
        left_inv := fun ⟨b, s⟩ ↦ Prod.ext rfl (funext fun i ↦ rfl)
        right_inv := fun s ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (s : Fin k → Bool),
        (∏ i : Fin (k + 1), (1 + (if e (b, s) i then (1 : ℝ) else -1) * σ i) / 2) =
          ((1 + (if b then (1 : ℝ) else -1) * σ 0) / 2) *
            ∏ i : Fin k, (1 + (if s i then (1 : ℝ) else -1) * σ i.succ) / 2 := by
      intro b s
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hsplit, ← Finset.mul_sum, sum_signWeights_fin k (fun i ↦ σ i.succ), mul_one,
      Fintype.sum_bool]
    norm_num
    ring

private lemma prod_signWeights_piCongrLeft {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (s : Fin (Fintype.card ι) → Bool) :
    (∏ i : ι, (1 + (if Equiv.piCongrLeft' (fun _ ↦ Bool) (Fintype.equivFin ι).symm s i
      then (1 : ℝ) else -1) * σ i) / 2) =
      ∏ k : Fin (Fintype.card ι),
        (1 + (if s k then (1 : ℝ) else -1) * σ ((Fintype.equivFin ι).symm k)) / 2 := by
  refine Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i ↦ ?_
  simp only [Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

private lemma sum_signWeights_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) :
    ∑ s : ι → Bool, (∏ i : ι, (1 + (if s i then (1 : ℝ) else -1) * σ i) / 2) = 1 := by
  let ep : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
    Equiv.piCongrLeft' (fun _ ↦ Bool) (Fintype.equivFin ι).symm
  rw [← Equiv.sum_comp ep]
  dsimp only [ep]
  simp_rw [prod_signWeights_piCongrLeft σ]
  exact sum_signWeights_fin (Fintype.card ι) (fun k ↦ σ ((Fintype.equivFin ι).symm k))

private lemma sum_signWeights_mul_sign_fin (k : ℕ) (σ : Fin k → ℝ) (j : Fin k) :
    ∑ s : Fin k → Bool,
      ((∏ i : Fin k, (1 + (if s i then (1 : ℝ) else -1) * σ i) / 2) *
        (if s j then (1 : ℝ) else -1)) = σ j := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m =>
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun ⟨b, s⟩ ↦ j.insertNth b s
        invFun := fun s ↦ (s j, Fin.removeNth j s)
        left_inv := fun ⟨b, s⟩ ↦ by
          ext
          · exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) j b s
          · exact congrFun (Fin.removeNth_insertNth (α := fun _ ↦ Bool) j b s) _
        right_inv := fun s ↦ j.insertNth_self_removeNth s }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (s : Fin m → Bool),
        (∏ i : Fin (m + 1), (1 + (if e (b, s) i then (1 : ℝ) else -1) * σ i) / 2) *
            (if e (b, s) j then (1 : ℝ) else -1) =
          (((1 + (if b then (1 : ℝ) else -1) * σ j) / 2) * (if b then (1 : ℝ) else -1)) *
            ∏ i : Fin m, (1 + (if s i then (1 : ℝ) else -1) * σ (j.succAbove i)) / 2 := by
      intro b s
      rw [Fin.prod_univ_succAbove _ j]
      have hej : e (b, s) j = b :=
        Fin.insertNth_apply_same (α := fun _ ↦ Bool) j b s
      have hesucc (i : Fin m) : e (b, s) (j.succAbove i) = s i :=
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) j b s i
      simp_rw [hej, hesucc]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, sum_signWeights_fin m (fun i ↦ σ (j.succAbove i)), mul_one,
      Fintype.sum_bool]
    norm_num
    ring

private lemma sum_signWeights_mul_sign_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (j : ι) :
    ∑ s : ι → Bool,
      ((∏ i : ι, (1 + (if s i then (1 : ℝ) else -1) * σ i) / 2) *
        (if s j then (1 : ℝ) else -1)) = σ j := by
  let ep : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
    Equiv.piCongrLeft' (fun _ ↦ Bool) (Fintype.equivFin ι).symm
  rw [← Equiv.sum_comp ep]
  have hterm : ∀ s : Fin (Fintype.card ι) → Bool,
      (∏ i : ι, (1 + (if ep s i then (1 : ℝ) else -1) * σ i) / 2) *
          (if ep s j then (1 : ℝ) else -1) =
        (∏ k : Fin (Fintype.card ι),
            (1 + (if s k then (1 : ℝ) else -1) * σ ((Fintype.equivFin ι).symm k)) / 2) *
          (if s (Fintype.equivFin ι j) then (1 : ℝ) else -1) := by
    intro s
    rw [prod_signWeights_piCongrLeft σ s]
    simp only [ep, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  simp_rw [hterm]
  simpa only [Equiv.symm_apply_apply] using
    sum_signWeights_mul_sign_fin (Fintype.card ι)
      (fun k ↦ σ ((Fintype.equivFin ι).symm k)) (Fintype.equivFin ι j)

private lemma mem_orthogonalGroup_of_transpose_mul_self
    {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) : U ∈ orthogonalGroup n ℝ :=
  mem_unitaryGroup_iff'.mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU)

private lemma transpose_mem_orthogonalGroup_of_transpose_mul_self
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) : Vᵀ ∈ orthogonalGroup n ℝ :=
  mem_unitaryGroup_iff.mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose] using hV)

private lemma diagonal_sign_mem_orthogonalGroup (s : n → Bool) :
    diagonal (fun i ↦ if s i then (1 : ℝ) else -1) ∈ orthogonalGroup n ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    diagonal_transpose, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hs : s i <;> simp [hs]
  · simp [hij]

/-- **Convex hull of the real orthogonal group**:
`convexHull ℝ (orthogonalGroup n ℝ) = spectralUnitBall n`.
Every real `n × n` matrix with `ℓ²` operator norm at most `1` is a convex combination of
orthogonal matrices via its real SVD and sign-vertex factorization on `[-1, 1]ⁿ`. -/
theorem convexHull_orthogonalGroup :
    convexHull ℝ (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) = spectralUnitBall n := by
  refine subset_antisymm
    (convexHull_min orthogonalGroup_subset_spectralUnitBall convex_spectralUnitBall) ?_
  intro X hX
  obtain ⟨U, V, σ, hU, hV, hσ, hX_svd⟩ := exists_real_svd X
  have hUt_orth : Uᵀᵀ * Uᵀ = 1 := by
    simpa only [transpose_transpose] using mul_eq_one_comm.mp hU
  have hdiag_norm :
      @Norm.norm (Matrix n n ℝ) instL2OpNormedAddCommGroup.toNorm (diagonal σ) ≤ 1 := by
    have heq : Uᵀ * X * V = diagonal σ := by
      rw [hX_svd]
      calc Uᵀ * (U * diagonal σ * Vᵀ) * V
          = (Uᵀ * U) * diagonal σ * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = diagonal σ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    open scoped Matrix.Norms.L2Operator in
    rw [← heq]
    have h1 : ‖Uᵀ * X * V‖ ≤ ‖Uᵀ‖ * ‖X‖ * ‖V‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    have hUt_le : ‖Uᵀ‖ ≤ 1 :=
      l2_opNorm_unitary_le_one ⟨Uᵀ, mem_orthogonalGroup_of_transpose_mul_self hUt_orth⟩
    have hV_le : ‖V‖ ≤ 1 :=
      l2_opNorm_unitary_le_one ⟨V, mem_orthogonalGroup_of_transpose_mul_self hV⟩
    have hX_le : ‖X‖ ≤ 1 := hX
    calc ‖Uᵀ * X * V‖ ≤ ‖Uᵀ‖ * ‖X‖ * ‖V‖ := h1
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hσ_le : ∀ i : n, σ i ≤ 1 := fun i ↦ by
    open scoped Matrix.Norms.L2Operator in
    have h0 : ‖diagonal σ‖ ≤ 1 := hdiag_norm
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one] at h0
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h0 i)
  let sgn : (n → Bool) → (n → ℝ) := fun s i ↦ if s i then 1 else -1
  let w : (n → Bool) → ℝ := fun s ↦ ∏ i : n, (1 + sgn s i * σ i) / 2
  let Q : (n → Bool) → Matrix n n ℝ := fun s ↦ U * diagonal (sgn s) * Vᵀ
  have hw_nonneg : ∀ s ∈ (Finset.univ : Finset (n → Bool)), 0 ≤ w s := fun s _ ↦
    Finset.prod_nonneg fun i _ ↦ by
      have hi0 : 0 ≤ σ i := hσ i
      have hi1 : σ i ≤ 1 := hσ_le i
      by_cases hs : s i <;> simp [sgn, hs] <;> linarith
  have hw_sum : ∑ s ∈ (Finset.univ : Finset (n → Bool)), w s = 1 := sum_signWeights_eq_one σ
  have hQ_orth : ∀ s ∈ (Finset.univ : Finset (n → Bool)),
      Q s ∈ (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := fun s _ ↦
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (mem_orthogonalGroup_of_transpose_mul_self hU)
        (diagonal_sign_mem_orthogonalGroup s))
      (transpose_mem_orthogonalGroup_of_transpose_mul_self hV)
  have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (n → Bool))
    hw_nonneg (by rw [hw_sum]; exact zero_lt_one) hQ_orth
  have hX_eq : Finset.univ.centerMass w Q = X := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    have hsum_diag : ∑ s : n → Bool, w s • diagonal (sgn s) = diagonal σ := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp_rw [diagonal_apply_eq]
        exact sum_signWeights_mul_sign_eq σ i
      · simp [hij]
    calc ∑ s : n → Bool, w s • (U * diagonal (sgn s) * Vᵀ)
        = ∑ s : n → Bool, U * (w s • diagonal (sgn s)) * Vᵀ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (∑ s : n → Bool, w s • diagonal (sgn s)) * Vᵀ := by
          simp_rw [← Finset.sum_mul, ← Matrix.mul_sum]
      _ = U * diagonal σ * Vᵀ := by rw [hsum_diag]
      _ = X := hX_svd.symm
  rwa [hX_eq] at hcm

/-- Membership in `convexHull ℝ (orthogonalGroup n ℝ)` is equivalent to membership in
`Matrix.spectralUnitBall n`. -/
@[simp]
theorem mem_convexHull_orthogonalGroup_iff {X : Matrix n n ℝ} :
    X ∈ convexHull ℝ (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ↔ X ∈ spectralUnitBall n := by
  rw [convexHull_orthogonalGroup]

/-- Under `Matrix.Norms.L2Operator`, `X ∈ convexHull ℝ (orthogonalGroup n ℝ)` iff `‖X‖ ≤ 1`. -/
theorem mem_convexHull_orthogonalGroup_iff_l2_opNorm {X : Matrix n n ℝ} :
    X ∈ convexHull ℝ (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ↔
      @Norm.norm (Matrix n n ℝ) instL2OpNormedAddCommGroup.toNorm X ≤ 1 := by
  rw [convexHull_orthogonalGroup, mem_spectralUnitBall_iff_l2_opNorm]

/-- `Matrix.spectralUnitBall n` is compact in `Matrix n n ℝ`. -/
theorem isCompact_spectralUnitBall : IsCompact (spectralUnitBall n) := by
  rw [← convexHull_orthogonalGroup]
  exact (TauCeti.Matrix.isCompact_unitaryGroup (n := n) (𝕜 := ℝ)).convexHull

/-- `Matrix.spectralUnitBall n` is closed in `Matrix n n ℝ`. -/
theorem isClosed_spectralUnitBall : IsClosed (spectralUnitBall n) :=
  isCompact_spectralUnitBall.isClosed

end ConvexHullOrthogonal

/-! ### 3. Frobenius Diameter and Nuclear-Norm LMO on the Spectral Unit Ball -/

section DiameterAndLMO

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma trace_transpose_mul_eq_neg_trace_transpose_neg (G S : Matrix n n ℝ) :
    (Gᵀ * S).trace = -(Sᵀ * (-G)).trace := by
  have h1 : (Gᵀ * S).trace = -(((-G)ᵀ * S).trace) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  have h2 : ((-G)ᵀ * S).trace = (Sᵀ * (-G)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  rw [h1, h2]

open scoped Matrix.Norms.Frobenius in
/-- Every matrix `X ∈ spectralUnitBall n` has Frobenius norm at most `√(Fintype.card n)`. -/
theorem frobenius_norm_le_sqrt_card_of_mem_spectralUnitBall {X : Matrix n n ℝ}
    (hX : X ∈ spectralUnitBall n) :
    ‖X‖ ≤ Real.sqrt (Fintype.card n : ℝ) := by
  have h := frobenius_norm_le_sqrt_card_mul_l2_opNorm X
  have hop : @Norm.norm (Matrix n n ℝ) instL2OpNormedAddCommGroup.toNorm X ≤ 1 :=
    mem_spectralUnitBall_iff_l2_opNorm.mp hX
  exact h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hop)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius diameter bound on `Matrix.spectralUnitBall n`**: for any
`X, Y ∈ spectralUnitBall n`, `‖X - Y‖_F ≤ 2 * √(Fintype.card n)`. -/
theorem frobenius_norm_sub_le_two_mul_sqrt_card_of_mem_spectralUnitBall {X Y : Matrix n n ℝ}
    (hX : X ∈ spectralUnitBall n) (hY : Y ∈ spectralUnitBall n) :
    ‖X - Y‖ ≤ 2 * Real.sqrt (Fintype.card n : ℝ) := by
  calc ‖X - Y‖ ≤ ‖X‖ + ‖Y‖ := norm_sub_le X Y
    _ ≤ Real.sqrt (Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ) :=
      add_le_add (frobenius_norm_le_sqrt_card_of_mem_spectralUnitBall hX)
        (frobenius_norm_le_sqrt_card_of_mem_spectralUnitBall hY)
    _ = 2 * Real.sqrt (Fintype.card n : ℝ) := by ring

/-- For any `G : Matrix n n ℝ`, the negated canonical polar factor `polarFactor (-G)` lies in
`Matrix.spectralUnitBall n`. -/
theorem polarFactor_neg_mem_spectralUnitBall (G : Matrix n n ℝ) :
    polarFactor (-G) ∈ spectralUnitBall n := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_spectralUnitBall_iff]
  exact l2_opNorm_polarFactor_le_one (-G)

/-- LMO optimality: for any `G : Matrix n n ℝ`, `polarFactor (-G)` belongs to
`Matrix.spectralUnitBall n`, belongs to `Matrix.nuclearNormSubdiff (-G)`, and achieves
`(Gᵀ * polarFactor (-G)).trace = -nuclearNorm (-G)`. -/
theorem polarFactor_neg_attains_lmo (G : Matrix n n ℝ) :
    polarFactor (-G) ∈ spectralUnitBall n ∧
      polarFactor (-G) ∈ nuclearNormSubdiff (-G) ∧
      (Gᵀ * polarFactor (-G)).trace = -nuclearNorm (-G) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hG⟩ := exists_compactSVD_pos (-G)
  have hpol : polarFactor (-G) = U * Vᵀ :=
    polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ hG
  have htr : ((polarFactor (-G))ᵀ * (-G)).trace = nuclearNorm (-G) := by
    rw [hpol]
    exact trace_transpose_mul_of_svd hU hV (fun i ↦ (hσ i).le) hG
  have hsub : polarFactor (-G) ∈ nuclearNormSubdiff (-G) := by
    open scoped Matrix.Norms.L2Operator in
    rw [mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq]
    exact ⟨l2_opNorm_polarFactor_le_one (-G), htr⟩
  have hlmo : (Gᵀ * polarFactor (-G)).trace = -nuclearNorm (-G) := by
    rw [trace_transpose_mul_eq_neg_trace_transpose_neg, htr]
  exact ⟨polarFactor_neg_mem_spectralUnitBall G, hsub, hlmo⟩

/-- **Linear minimization oracle over `Matrix.spectralUnitBall n`**: for every `G : Matrix n n ℝ`,
the least value of `S ↦ (Gᵀ * S).trace` over `spectralUnitBall n` is `-nuclearNorm (-G)`. -/
theorem isLeast_trace_transpose_mul_spectralUnitBall (G : Matrix n n ℝ) :
    IsLeast ((fun S ↦ (Gᵀ * S).trace) '' spectralUnitBall n) (-nuclearNorm (-G)) := by
  obtain ⟨hmem, _, hlmo⟩ := polarFactor_neg_attains_lmo G
  refine ⟨⟨polarFactor (-G), hmem, hlmo⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  open scoped Matrix.Norms.L2Operator in
  have hS_op : ‖S‖ ≤ 1 := mem_spectralUnitBall_iff.mp hS
  have hbound : |(Sᵀ * (-G)).trace| ≤ nuclearNorm (-G) := by
    calc |(Sᵀ * (-G)).trace|
        ≤ ‖S‖ * nuclearNorm (-G) := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm S (-G)
      _ ≤ 1 * nuclearNorm (-G) := mul_le_mul_of_nonneg_right hS_op (nuclearNorm_nonneg _)
      _ = nuclearNorm (-G) := one_mul _
  dsimp only
  rw [trace_transpose_mul_eq_neg_trace_transpose_neg]
  linarith [(abs_le.mp hbound).2]

/-- Any full SVD `-G = U * diagonal σ * Vᵀ` yields an orthogonal LMO solution `U * Vᵀ` in
`Matrix.nuclearNormSubdiff (-G)` attaining `(Gᵀ * (U * Vᵀ)).trace = -nuclearNorm (-G)`. -/
theorem mul_transpose_mem_nuclearNormSubdiff_and_attains_lmo_of_svd
    {G U V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hG : -G = U * diagonal σ * Vᵀ) :
    U * Vᵀ ∈ orthogonalGroup n ℝ ∧
      U * Vᵀ ∈ nuclearNormSubdiff (-G) ∧
      (Gᵀ * (U * Vᵀ)).trace = -nuclearNorm (-G) := by
  have hUV : U * Vᵀ ∈ orthogonalGroup n ℝ :=
    Submonoid.mul_mem _ (mem_orthogonalGroup_of_transpose_mul_self hU)
      (transpose_mem_orthogonalGroup_of_transpose_mul_self hV)
  have htr : ((U * Vᵀ)ᵀ * (-G)).trace = nuclearNorm (-G) :=
    trace_transpose_mul_of_svd hU hV hσ hG
  have hsub : U * Vᵀ ∈ nuclearNormSubdiff (-G) := by
    open scoped Matrix.Norms.L2Operator in
    rw [mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq]
    exact ⟨mem_spectralUnitBall_of_orthogonal hUV, htr⟩
  have hlmo : (Gᵀ * (U * Vᵀ)).trace = -nuclearNorm (-G) := by
    rw [trace_transpose_mul_eq_neg_trace_transpose_neg, htr]
  exact ⟨hUV, hsub, hlmo⟩

end DiameterAndLMO

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- A non-orthogonal strict contraction `diagonal ![1/2, -1/2]` belongs to
`convexHull ℝ (orthogonalGroup (Fin 2) ℝ)`. -/
theorem half_sub_half_mem_convexHull_orthogonalGroup_fin_two :
    diagonal (![1 / 2, -1 / 2] : Fin 2 → ℝ) ∈
      convexHull ℝ (orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_convexHull_orthogonalGroup_iff, mem_spectralUnitBall_iff, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> norm_num

/-- `2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)` does not belong to
`convexHull ℝ (orthogonalGroup (Fin 2) ℝ)`. -/
theorem two_smul_one_not_mem_convexHull_orthogonalGroup_fin_two :
    (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉
      convexHull ℝ (orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_convexHull_orthogonalGroup_iff, mem_spectralUnitBall_iff, norm_smul, l2_opNorm_one,
    mul_one, Real.norm_of_nonneg (by norm_num)]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- Sharpness of the `2 * √|n|` Frobenius diameter bound on `Matrix.spectralUnitBall (Fin 2)`:
`‖1 - (-1)‖_F = 2 * √2 > √(2 * 2)`. -/
theorem frobenius_norm_one_sub_neg_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralUnitBall (Fin 2) ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralUnitBall (Fin 2) ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 * Real.sqrt 2 ∧
      Real.sqrt (2 * 2) < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralUnitBall (Fin 2) :=
    mem_spectralUnitBall_of_orthogonal (Submonoid.one_mem _)
  have hneg1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralUnitBall (Fin 2) := by
    refine mem_spectralUnitBall_of_orthogonal ?_
    rw [mem_unitaryGroup_iff]
    simp
  have hnorm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ =
      2 * Real.sqrt 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), norm_smul,
      frobenius_norm_one, Fintype.card_fin, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨h1, hneg1, hnorm, ?_⟩
  rw [hnorm]
  have hsq : Real.sqrt (2 * 2) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

end Witnesses

end Matrix

end
