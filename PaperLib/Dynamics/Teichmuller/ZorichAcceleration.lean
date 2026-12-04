module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Boundary
public import PaperLib.Dynamics.Teichmuller.IntervalExchange.GIET
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Aperiodicity
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Iteration
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RokhlinCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Zorich Cocycle Acceleration, Oseledets Splittings, and Exponential Convergence

Foundations (under standard Lean axioms) for block acceleration of matrix cocycles, 3-way Oseledets
direct-sum splittings with continuous linear projections, generic Zorich acceleration conditions,
the Exponential Convergence (EC) renormalization condition with unconditional accelerated
return-interval distortion control, canonical generalized/affine interval exchange and literature
predicates (Trujillo–Ulcigrai, Marmi–Moussa–Yoccoz, Ghazouani–Ulcigrai, Zorich–Cobo duality),
and `[Nontrivial]` positive and negative sharpness witnesses.

## Main declarations

- `PaperLib.Dynamics.orderedMatProd`, `PaperLib.Dynamics.revOrderedMatProd`,
  `PaperLib.Dynamics.cocycleBlock`, `PaperLib.Dynamics.revCocycleBlock`,
  `PaperLib.Dynamics.orderedMatProd_mul`, `PaperLib.Dynamics.revOrderedMatProd_mul`,
  `PaperLib.Dynamics.transpose_orderedMatProd`,
  `PaperLib.Dynamics.orderedMatProd_rauzyVeechStepMatrix`,
  `PaperLib.Dynamics.orderedMatProd_cocycleBlock`,
  `PaperLib.Dynamics.revOrderedMatProd_revCocycleBlock`: ordered matrix products, transpose duality,
  and block acceleration.
- `PaperLib.Dynamics.IsDirectSum3`, `PaperLib.Dynamics.IsDirectSum3.proj₁`..`proj₃L`,
  `PaperLib.Dynamics.IsInvariantDirectSumSplitting`, `PaperLib.Dynamics.stableGrowthSubmodule`,
  `PaperLib.Dynamics.nonposGrowthSubmodule`: 3-way direct-sum splittings and Lyapunov spaces.
- `PaperLib.Dynamics.IsSublinearTimeSeq`, `PaperLib.Dynamics.IsBalancedLengthSeq`,
  `PaperLib.Dynamics.IsBoundedCentralCocycle`, `PaperLib.Dynamics.HasBoundedExpGrowthCocycle`,
  `PaperLib.Dynamics.HasOneStepRothTypeBound`,
  `PaperLib.Dynamics.SatisfiesZorichGenericCondition`,
  `PaperLib.Dynamics.oneStep_exp_bound_of_rothType`: generic Zorich acceleration conditions.
- `PaperLib.Dynamics.IsZoomC1Close`, `PaperLib.Dynamics.hasDerivWithinAt_zoomOperator`,
  `PaperLib.Dynamics.derivWithin_zoomOperator`,
  `PaperLib.Dynamics.branch_deriv_ratio_sub_one_le_of_isZoomC1Close`,
  `PaperLib.Dynamics.SatisfiesECCondition`,
  `PaperLib.Dynamics.accelerated_return_distortion_of_ec`,
  `PaperLib.Dynamics.accelerated_return_distortion_forall_of_ec`: zoom operator, EC, and
  distortion decay.
- `PaperLib.Dynamics.IsSemiconjugatedOn`, `PaperLib.Dynamics.IsC0ConjugatedOn`,
  `PaperLib.Dynamics.IsAIETOn`, `PaperLib.Dynamics.IsGIETOn`,
  `PaperLib.Dynamics.HasZeroMeanNonlinearity`, `PaperLib.Dynamics.IsRotationTypePermPair`,
  `PaperLib.Dynamics.TrujilloUlcigraiAIETConjProperty`,
  `PaperLib.Dynamics.MMYAIETBirkhoffGeneralizationProperty`,
  `PaperLib.Dynamics.GhazouaniUlcigraiECProperty`,
  `PaperLib.Dynamics.symplecticRange_eq_orthogonal_ietKernelSubspace`,
  `PaperLib.Dynamics.orthProjKer_bijective_of_isCompl`,
  `PaperLib.Dynamics.ZorichOseledetsDualityProperty`: GIET/AIET conjugacy definitions,
  literature predicates, and Zorich–Cobo duality.
- `PaperLib.Dynamics.witnessDiagMatrix`,
  `PaperLib.Dynamics.satisfiesZorichGenericCondition_witnessDiagMatrix`,
  `PaperLib.Dynamics.not_forall_opNorm_le_exp_of_witnessDiagMatrix`,
  `PaperLib.Dynamics.witnessECBranch`, `PaperLib.Dynamics.satisfiesECCondition_witnessECBranch`:
  concrete `Fin 3` `[Nontrivial]` witnesses.

## References

- A. Zorich, *Finite Gauss measure on the space of interval exchange transformations. Lyapunov
  exponents*, Ann. Inst. Fourier (Grenoble) **46** (1996), no. 2, 325–370,
  `doi:10.5802/aif.1517`.
- A. Zorich, *Deviation for interval exchange transformations*, Ergodic Theory Dynam. Systems
  **17** (1997), no. 6, 1477–1499.
- M. Cobo, *Piece-wise affine maps conjugate to interval exchanges*, Ergodic Theory Dynam. Systems
  **22** (2002), no. 2, 375–407.
- S. Marmi, P. Moussa, and J.-C. Yoccoz, *The cohomological equation for Roth-type interval
  exchange maps*, J. Amer. Math. Soc. **18** (2005), no. 4, 823–872,
  `doi:10.1090/s0894-0347-05-00490-x`.
- M. Viana, *Ergodic Theory of Interval Exchange Maps*, Rev. Mat. Complut. **19** (2006), no. 1,
  7–100, `doi:10.5209/rev_rema.2006.v19.n1.16621`.
- F. Trujillo and C. Ulcigrai, *Affine interval exchange maps with a wandering interval*,
  Preprint (2022) / *Ergodic Theory Dynam. Systems*.
- S. Ghazouani and C. Ulcigrai, *A priori bounds for GIETs, affine shadows and rigidity of
  foliations in genus two*, Publ. Math. Inst. Hautes Études Sci. **138** (2023), 229–366.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set _root_.Dynamics
open scoped _root_.Dynamics Matrix Topology

namespace PaperLib.Dynamics

/-! ### 1. Ordered matrix products, transpose duality, and block acceleration -/

section OrderedCocycleProducts
section SemiringProd
variable {R 𝒜 : Type*} [Semiring R] [Fintype 𝒜] [DecidableEq 𝒜]

/-- Forward ordered matrix product `A m * A (m + 1) * ⋯ * A (n - 1)` over indices in `[m, n)`,
equal to `1` when `n ≤ m`. -/
@[expose] def orderedMatProd (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ) : ℕ → Matrix 𝒜 𝒜 R
  | 0 => 1
  | n + 1 => if n < m then 1 else orderedMatProd A m n * A n

lemma orderedMatProd_def (A : ℕ → Matrix 𝒜 𝒜 R) (m n : ℕ) :
    orderedMatProd A m n =
      Nat.rec 1 (fun k acc ↦ if k < m then 1 else acc * A k) n := by
  induction n with | zero => rfl | succ k ih =>
    dsimp only [orderedMatProd]; split_ifs <;> [rfl; exact congrArg (· * A k) ih]

lemma orderedMatProd_of_le (A : ℕ → Matrix 𝒜 𝒜 R) {m n : ℕ} (h : n ≤ m) :
    orderedMatProd A m n = 1 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [orderedMatProd, ite_eq_left_iff.mpr fun hc ↦ (hc (Nat.lt_of_succ_le h)).elim]

@[simp, grind =] lemma orderedMatProd_self (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ) :
    orderedMatProd A m m = 1 := orderedMatProd_of_le A le_rfl

lemma orderedMatProd_succ_of_le (A : ℕ → Matrix 𝒜 𝒜 R) {m n : ℕ} (h : m ≤ n) :
    orderedMatProd A m (n + 1) = orderedMatProd A m n * A n :=
  ite_eq_right_iff.mpr fun hc ↦ (not_lt.mpr h hc).elim

@[simp, grind =] lemma orderedMatProd_one_step (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ) :
    orderedMatProd A m (m + 1) = A m := by
  rw [orderedMatProd_succ_of_le A le_rfl, orderedMatProd_self, Matrix.one_mul]

/-- Multiplicative cocycle law `orderedMatProd A m k * orderedMatProd A k n = orderedMatProd A m n`
for `m ≤ k ≤ n`. -/
theorem orderedMatProd_mul (A : ℕ → Matrix 𝒜 𝒜 R) {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    orderedMatProd A m k * orderedMatProd A k n = orderedMatProd A m n := by
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero hkn; cases Nat.eq_zero_of_le_zero hmk; exact Matrix.one_mul 1
  | succ r ih =>
    rcases eq_or_lt_of_le hkn with rfl | hkr
    · rw [orderedMatProd_self, Matrix.mul_one]
    · have hkr' : k ≤ r := Nat.lt_succ_iff.mp hkr
      rw [orderedMatProd_succ_of_le A hkr', orderedMatProd_succ_of_le A (hmk.trans hkr'),
        ← Matrix.mul_assoc, ih hkr']

/-- Reversed (cocycle-composition) ordered matrix product `A (n - 1) * ⋯ * A m` over `[m, n)`,
equal to `1` when `n ≤ m`. -/
@[expose] def revOrderedMatProd (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ) : ℕ → Matrix 𝒜 𝒜 R
  | 0 => 1
  | n + 1 => if n < m then 1 else A n * revOrderedMatProd A m n

lemma revOrderedMatProd_def (A : ℕ → Matrix 𝒜 𝒜 R) (m n : ℕ) :
    revOrderedMatProd A m n =
      Nat.rec 1 (fun k acc ↦ if k < m then 1 else A k * acc) n := by
  induction n with | zero => rfl | succ k ih =>
    dsimp only [revOrderedMatProd]; split_ifs <;> [rfl; exact congrArg (A k * ·) ih]

lemma revOrderedMatProd_of_le (A : ℕ → Matrix 𝒜 𝒜 R) {m n : ℕ} (h : n ≤ m) :
    revOrderedMatProd A m n = 1 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [revOrderedMatProd, ite_eq_left_iff.mpr fun hc ↦ (hc (Nat.lt_of_succ_le h)).elim]

@[simp, grind =] lemma revOrderedMatProd_self (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ) :
    revOrderedMatProd A m m = 1 := revOrderedMatProd_of_le A le_rfl

lemma revOrderedMatProd_succ_of_le (A : ℕ → Matrix 𝒜 𝒜 R) {m n : ℕ} (h : m ≤ n) :
    revOrderedMatProd A m (n + 1) = A n * revOrderedMatProd A m n :=
  ite_eq_right_iff.mpr fun hc ↦ (not_lt.mpr h hc).elim

@[simp, grind =] lemma revOrderedMatProd_one_step (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ) :
    revOrderedMatProd A m (m + 1) = A m := by
  rw [revOrderedMatProd_succ_of_le A le_rfl, revOrderedMatProd_self, Matrix.mul_one]

/-- Left-acting cocycle law `revOrderedMatProd A k n * revOrderedMatProd A m k =
revOrderedMatProd A m n` for `m ≤ k ≤ n`. -/
theorem revOrderedMatProd_mul (A : ℕ → Matrix 𝒜 𝒜 R) {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    revOrderedMatProd A k n * revOrderedMatProd A m k = revOrderedMatProd A m n := by
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero hkn; cases Nat.eq_zero_of_le_zero hmk; exact Matrix.one_mul 1
  | succ r ih =>
    rcases eq_or_lt_of_le hkn with rfl | hkr
    · rw [revOrderedMatProd_self, Matrix.one_mul]
    · have hkr' : k ≤ r := Nat.lt_succ_iff.mp hkr
      rw [revOrderedMatProd_succ_of_le A hkr', revOrderedMatProd_succ_of_le A (hmk.trans hkr'),
        Matrix.mul_assoc, ih hkr']

/-- Vector-action cocycle law for `revOrderedMatProd`. -/
theorem revOrderedMatProd_mulVec (A : ℕ → Matrix 𝒜 𝒜 R) {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (v : 𝒜 → R) :
    revOrderedMatProd A k n *ᵥ (revOrderedMatProd A m k *ᵥ v) = revOrderedMatProd A m n *ᵥ v := by
  rw [Matrix.mulVec_mulVec, revOrderedMatProd_mul A hmk hkn]

/-- Subsequence block matrix in forward order: `orderedMatProd A (m k) (m (k + 1))`. -/
@[expose] def cocycleBlock (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ → ℕ) (k : ℕ) : Matrix 𝒜 𝒜 R :=
  orderedMatProd A (m k) (m (k + 1))
lemma cocycleBlock_def (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ → ℕ) (k : ℕ) :
    cocycleBlock A m k = orderedMatProd A (m k) (m (k + 1)) := rfl

/-- Subsequence block matrix in reversed cocycle order: `revOrderedMatProd A (m k) (m (k + 1))`. -/
@[expose] def revCocycleBlock (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ → ℕ) (k : ℕ) : Matrix 𝒜 𝒜 R :=
  revOrderedMatProd A (m k) (m (k + 1))
lemma revCocycleBlock_def (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ → ℕ) (k : ℕ) :
    revCocycleBlock A m k = revOrderedMatProd A (m k) (m (k + 1)) := rfl

/-- Block acceleration telescopes forward ordered matrix products along any monotone sequence. -/
theorem orderedMatProd_cocycleBlock (A : ℕ → Matrix 𝒜 𝒜 R) {m : ℕ → ℕ} (hm : Monotone m)
    {k l : ℕ} (hkl : k ≤ l) :
    orderedMatProd (cocycleBlock A m) k l = orderedMatProd A (m k) (m l) := by
  induction l with
  | zero => cases Nat.eq_zero_of_le_zero hkl; simp
  | succ r ih =>
    rcases eq_or_lt_of_le hkl with rfl | hkr
    · simp
    · rw [orderedMatProd_succ_of_le _ (Nat.lt_succ_iff.mp hkr), ih (Nat.lt_succ_iff.mp hkr),
        cocycleBlock_def]
      exact orderedMatProd_mul A (hm (Nat.lt_succ_iff.mp hkr)) (hm (Nat.le_succ r))

/-- Block acceleration telescopes reversed ordered matrix products along any monotone sequence. -/
theorem revOrderedMatProd_revCocycleBlock (A : ℕ → Matrix 𝒜 𝒜 R) {m : ℕ → ℕ} (hm : Monotone m)
    {k l : ℕ} (hkl : k ≤ l) :
    revOrderedMatProd (revCocycleBlock A m) k l = revOrderedMatProd A (m k) (m l) := by
  induction l with
  | zero => cases Nat.eq_zero_of_le_zero hkl; simp
  | succ r ih =>
    rcases eq_or_lt_of_le hkl with rfl | hkr
    · simp
    · rw [revOrderedMatProd_succ_of_le _ (Nat.lt_succ_iff.mp hkr), ih (Nat.lt_succ_iff.mp hkr),
        revCocycleBlock_def]
      exact revOrderedMatProd_mul A (hm (Nat.lt_succ_iff.mp hkr)) (hm (Nat.le_succ r))
end SemiringProd

section CommSemiringTranspose
variable {R 𝒜 : Type*} [CommSemiring R] [Fintype 𝒜] [DecidableEq 𝒜]

/-- Transpose duality reverses forward ordered products into reversed ordered products. -/
theorem transpose_orderedMatProd (A : ℕ → Matrix 𝒜 𝒜 R) (m n : ℕ) :
    (orderedMatProd A m n)ᵀ = revOrderedMatProd (fun k ↦ (A k)ᵀ) m n := by
  induction n with
  | zero => simp [orderedMatProd_of_le A (Nat.zero_le m), revOrderedMatProd_of_le _ (Nat.zero_le m)]
  | succ k ih =>
    by_cases hkm : k < m
    · rw [orderedMatProd_of_le A (Nat.succ_le_of_lt hkm),
        revOrderedMatProd_of_le _ (Nat.succ_le_of_lt hkm), Matrix.transpose_one]
    · rw [orderedMatProd_succ_of_le A (not_lt.mp hkm),
        revOrderedMatProd_succ_of_le _ (not_lt.mp hkm), Matrix.transpose_mul, ih]

/-- Transpose duality converts reversed ordered products into forward ordered products. -/
theorem transpose_revOrderedMatProd (A : ℕ → Matrix 𝒜 𝒜 R) (m n : ℕ) :
    (revOrderedMatProd A m n)ᵀ = orderedMatProd (fun k ↦ (A k)ᵀ) m n := by
  have h := congrArg Matrix.transpose (transpose_orderedMatProd (fun k ↦ (A k)ᵀ) m n)
  simpa only [Matrix.transpose_transpose] using h.symm

/-- Transpose duality for subsequence blocks. -/
theorem transpose_cocycleBlock (A : ℕ → Matrix 𝒜 𝒜 R) (m : ℕ → ℕ) (k : ℕ) :
    (cocycleBlock A m k)ᵀ = revCocycleBlock (fun i ↦ (A i)ᵀ) m k :=
  transpose_orderedMatProd A (m k) (m (k + 1))
end CommSemiringTranspose

section RauzyBridge
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜]

/-- Identification of `PaperLib.Dynamics.orderedMatProd` applied to
`Dynamics.rauzyVeechStepMatrix` with `Dynamics.rauzyVeechCocycleMatrix`. -/
theorem orderedMatProd_rauzyVeechStepMatrix (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (m n : ℕ) :
    orderedMatProd (fun k ↦ rauzyVeechStepMatrix k π ℓ) m n = rauzyVeechCocycleMatrix m n π ℓ := by
  induction n with
  | zero =>
    rw [orderedMatProd_of_le _ (Nat.zero_le m), rauzyVeechCocycleMatrix_of_le (Nat.zero_le m)]
    ext i j; simp [Matrix.one_apply]
  | succ k ih =>
    by_cases hkm : k < m
    · rw [orderedMatProd_of_le _ (Nat.succ_le_of_lt hkm),
        rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hkm)]
      ext i j; simp [Matrix.one_apply]
    · rw [orderedMatProd_succ_of_le _ (not_lt.mp hkm),
        rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hkm), ih]

/-- The Rauzy–Veech height cocycle `(rauzyVeechCocycleMatrix m n π ℓ)ᵀ` equals the reversed
ordered product of transposed step matrices. -/
theorem transpose_rauzyVeechCocycleMatrix_eq_revOrderedMatProd (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ)
    (m n : ℕ) :
    (rauzyVeechCocycleMatrix m n π ℓ)ᵀ =
      revOrderedMatProd (fun k ↦ (rauzyVeechStepMatrix k π ℓ)ᵀ) m n := by
  rw [← orderedMatProd_rauzyVeechStepMatrix, transpose_orderedMatProd]

/-- Block acceleration of the Rauzy–Veech cocycle along a monotone sequence `m : ℕ → ℕ`. -/
theorem orderedMatProd_cocycleBlock_rauzyVeech (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ)
    {m : ℕ → ℕ} (hm : Monotone m) {k l : ℕ} (hkl : k ≤ l) :
    orderedMatProd (cocycleBlock (fun i ↦ rauzyVeechStepMatrix i π ℓ) m) k l =
      rauzyVeechCocycleMatrix (m k) (m l) π ℓ := by
  rw [orderedMatProd_cocycleBlock _ hm hkl, orderedMatProd_rauzyVeechStepMatrix]
end RauzyBridge
end OrderedCocycleProducts

/-! ### 2. 3-way Oseledets direct-sum splittings, continuous projections, and Lyapunov subspaces -/

section OseledetsSplitting
section AlgebraicDirectSum3
variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Three submodules `E₁`, `E₂`, `E₃` form an internal direct sum `E₁ ⊕ E₂ ⊕ E₃ = E`. -/
def IsDirectSum3 (E₁ E₂ E₃ : Submodule R E) : Prop :=
  E₁ ⊓ (E₂ ⊔ E₃) = ⊥ ∧ E₂ ⊓ E₃ = ⊥ ∧ E₁ ⊔ E₂ ⊔ E₃ = ⊤
@[grind =] lemma isDirectSum3_iff {E₁ E₂ E₃ : Submodule R E} :
    IsDirectSum3 E₁ E₂ E₃ ↔ E₁ ⊓ (E₂ ⊔ E₃) = ⊥ ∧ E₂ ⊓ E₃ = ⊥ ∧ E₁ ⊔ E₂ ⊔ E₃ = ⊤ := Iff.rfl

namespace IsDirectSum3
theorem isCompl₁ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) :
    IsCompl E₁ (E₂ ⊔ E₃) :=
  ⟨disjoint_iff.mpr h.1, codisjoint_iff.mpr (by rw [← sup_assoc]; exact h.2.2)⟩
theorem inf_eq_bot₁₂ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : E₁ ⊓ E₂ = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_left E₁ le_sup_left).trans h.1.le)
theorem inf_eq_bot₁₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : E₁ ⊓ E₃ = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_left E₁ le_sup_right).trans h.1.le)
theorem inf_eq_bot₂₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : E₂ ⊓ E₃ = ⊥ := h.2.1
theorem perm₂₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : IsDirectSum3 E₁ E₃ E₂ :=
  ⟨by rw [sup_comm]; exact h.1, by rw [inf_comm]; exact h.2.1,
    by rw [sup_assoc, sup_comm E₃ E₂, ← sup_assoc]; exact h.2.2⟩
theorem perm₁₂ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : IsDirectSum3 E₂ E₁ E₃ := by
  refine ⟨eq_bot_iff.mpr fun x ⟨hx₂, hx₁₃⟩ ↦ ?_, h.inf_eq_bot₁₃,
    by rw [sup_comm E₂ E₁]; exact h.2.2⟩
  obtain ⟨x₁, hx₁, x₃, hx₃, hsum⟩ := Submodule.mem_sup.mp hx₁₃
  have hx₁_mem : x₁ ∈ E₁ ⊓ (E₂ ⊔ E₃) :=
    ⟨hx₁, Submodule.mem_sup.mpr ⟨x, hx₂, -x₃, E₃.neg_mem hx₃, by rw [← hsum]; abel⟩⟩
  rw [h.1] at hx₁_mem
  have hx₁_zero : x₁ = 0 := hx₁_mem
  have hx₃_mem : x ∈ E₂ ⊓ E₃ := ⟨hx₂, by rw [← hsum, hx₁_zero, zero_add]; exact hx₃⟩
  rw [h.2.1] at hx₃_mem; exact hx₃_mem
theorem isCompl₂ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) :
    IsCompl E₂ (E₁ ⊔ E₃) := h.perm₁₂.isCompl₁
theorem isCompl₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) :
    IsCompl E₃ (E₁ ⊔ E₂) := h.perm₂₃.perm₁₂.isCompl₁

/-- Linear projection onto the first summand `E₁` along `E₂ ⊔ E₃`. -/
@[expose] def proj₁ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : E →ₗ[R] E :=
  E₁.projection (E₂ ⊔ E₃) h.isCompl₁
/-- Linear projection onto the second summand `E₂` along `E₁ ⊔ E₃`. -/
@[expose] def proj₂ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : E →ₗ[R] E :=
  E₂.projection (E₁ ⊔ E₃) h.isCompl₂
/-- Linear projection onto the third summand `E₃` along `E₁ ⊔ E₂`. -/
@[expose] def proj₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) : E →ₗ[R] E :=
  E₃.projection (E₁ ⊔ E₂) h.isCompl₃
lemma proj₁_def {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) :
    h.proj₁ = E₁.projection (E₂ ⊔ E₃) h.isCompl₁ := rfl
lemma proj₂_def {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) :
    h.proj₂ = E₂.projection (E₁ ⊔ E₃) h.isCompl₂ := rfl
lemma proj₃_def {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) :
    h.proj₃ = E₃.projection (E₁ ⊔ E₂) h.isCompl₃ := rfl

@[simp] lemma proj₁_apply_mem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₁ x ∈ E₁ := Submodule.projection_apply_mem h.isCompl₁ x
@[simp] lemma proj₂_apply_mem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₂ x ∈ E₂ := Submodule.projection_apply_mem h.isCompl₂ x
@[simp] lemma proj₃_apply_mem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₃ x ∈ E₃ := Submodule.projection_apply_mem h.isCompl₃ x

lemma proj₁_apply_of_mem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₁) : h.proj₁ x = x := Submodule.projection_apply_of_mem_left h.isCompl₁ hx
lemma proj₂_apply_of_mem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₂) : h.proj₂ x = x := Submodule.projection_apply_of_mem_left h.isCompl₂ hx
lemma proj₃_apply_of_mem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₃) : h.proj₃ x = x := Submodule.projection_apply_of_mem_left h.isCompl₃ hx

lemma proj₁_apply_of_mem_snd {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₂) : h.proj₁ x = 0 :=
  Submodule.projection_apply_of_mem_right h.isCompl₁ (Submodule.mem_sup_left hx)
lemma proj₁_apply_of_mem_trd {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₃) : h.proj₁ x = 0 :=
  Submodule.projection_apply_of_mem_right h.isCompl₁ (Submodule.mem_sup_right hx)
lemma proj₂_apply_of_mem_fst {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₁) : h.proj₂ x = 0 :=
  Submodule.projection_apply_of_mem_right h.isCompl₂ (Submodule.mem_sup_left hx)
lemma proj₂_apply_of_mem_trd {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₃) : h.proj₂ x = 0 :=
  Submodule.projection_apply_of_mem_right h.isCompl₂ (Submodule.mem_sup_right hx)
lemma proj₃_apply_of_mem_fst {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₁) : h.proj₃ x = 0 :=
  Submodule.projection_apply_of_mem_right h.isCompl₃ (Submodule.mem_sup_left hx)
lemma proj₃_apply_of_mem_snd {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) {x : E}
    (hx : x ∈ E₂) : h.proj₃ x = 0 :=
  Submodule.projection_apply_of_mem_right h.isCompl₃ (Submodule.mem_sup_right hx)

@[simp, grind =] lemma proj₁_idem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₁ (h.proj₁ x) = h.proj₁ x := h.proj₁_apply_of_mem (h.proj₁_apply_mem x)
@[simp, grind =] lemma proj₂_idem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₂ (h.proj₂ x) = h.proj₂ x := h.proj₂_apply_of_mem (h.proj₂_apply_mem x)
@[simp, grind =] lemma proj₃_idem {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₃ (h.proj₃ x) = h.proj₃ x := h.proj₃_apply_of_mem (h.proj₃_apply_mem x)

@[simp] lemma proj₁_proj₂ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₁ (h.proj₂ x) = 0 := h.proj₁_apply_of_mem_snd (h.proj₂_apply_mem x)
@[simp] lemma proj₁_proj₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₁ (h.proj₃ x) = 0 := h.proj₁_apply_of_mem_trd (h.proj₃_apply_mem x)
@[simp] lemma proj₂_proj₁ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₂ (h.proj₁ x) = 0 := h.proj₂_apply_of_mem_fst (h.proj₁_apply_mem x)
@[simp] lemma proj₂_proj₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₂ (h.proj₃ x) = 0 := h.proj₂_apply_of_mem_trd (h.proj₃_apply_mem x)
@[simp] lemma proj₃_proj₁ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₃ (h.proj₁ x) = 0 := h.proj₃_apply_of_mem_fst (h.proj₁_apply_mem x)
@[simp] lemma proj₃_proj₂ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    h.proj₃ (h.proj₂ x) = 0 := h.proj₃_apply_of_mem_snd (h.proj₂_apply_mem x)

/-- Uniqueness of the 3-way direct-sum decomposition. -/
theorem eq_proj_of_add_eq {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃)
    {x x₁ x₂ x₃ : E} (hx₁ : x₁ ∈ E₁) (hx₂ : x₂ ∈ E₂) (hx₃ : x₃ ∈ E₃) (hsum : x₁ + x₂ + x₃ = x) :
    x₁ = h.proj₁ x ∧ x₂ = h.proj₂ x ∧ x₃ = h.proj₃ x :=
  ⟨by rw [← hsum, map_add, map_add, h.proj₁_apply_of_mem hx₁, h.proj₁_apply_of_mem_snd hx₂,
        h.proj₁_apply_of_mem_trd hx₃, add_zero, add_zero],
    by rw [← hsum, map_add, map_add, h.proj₂_apply_of_mem_fst hx₁, h.proj₂_apply_of_mem hx₂,
        h.proj₂_apply_of_mem_trd hx₃, zero_add, add_zero],
    by rw [← hsum, map_add, map_add, h.proj₃_apply_of_mem_fst hx₁, h.proj₃_apply_of_mem_snd hx₂,
        h.proj₃_apply_of_mem hx₃, zero_add, zero_add]⟩

/-- Every vector decomposes uniquely as `x = h.proj₁ x + h.proj₂ x + h.proj₃ x`. -/
theorem eq_proj₁_add_proj₂_add_proj₃ {E₁ E₂ E₃ : Submodule R E} (h : IsDirectSum3 E₁ E₂ E₃)
    (x : E) : x = h.proj₁ x + h.proj₂ x + h.proj₃ x := by
  have h1 : x ∈ E₁ ⊔ (E₂ ⊔ E₃) := by rw [← sup_assoc, h.2.2]; trivial
  obtain ⟨x₁, hx₁, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨x₂, hx₂, x₃, hx₃, hy23⟩ := Submodule.mem_sup.mp hy
  obtain ⟨e₁, e₂, e₃⟩ := h.eq_proj_of_add_eq hx₁ hx₂ hx₃ (by rw [add_assoc, hy23, hxy])
  rw [← e₁, ← e₂, ← e₃, add_assoc, hy23, hxy]
end IsDirectSum3
end AlgebraicDirectSum3

section NormedDirectSum3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle inequality bound `‖x‖ ≤ ‖h.proj₁ x‖ + ‖h.proj₂ x‖ + ‖h.proj₃ x‖`. -/
theorem IsDirectSum3.norm_le_sum_proj {E₁ E₂ E₃ : Submodule ℝ E}
    (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    ‖x‖ ≤ ‖h.proj₁ x‖ + ‖h.proj₂ x‖ + ‖h.proj₃ x‖ := by
  conv_lhs => rw [h.eq_proj₁_add_proj₂_add_proj₃ x]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

variable [FiniteDimensional ℝ E]
namespace IsDirectSum3
/-- Continuous linear projection onto the first summand `E₁` along `E₂ ⊔ E₃`. -/
@[expose] def proj₁L {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) : E →L[ℝ] E :=
  h.proj₁.toContinuousLinearMap
/-- Continuous linear projection onto the second summand `E₂` along `E₁ ⊔ E₃`. -/
@[expose] def proj₂L {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) : E →L[ℝ] E :=
  h.proj₂.toContinuousLinearMap
/-- Continuous linear projection onto the third summand `E₃` along `E₁ ⊔ E₂`. -/
@[expose] def proj₃L {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) : E →L[ℝ] E :=
  h.proj₃.toContinuousLinearMap
lemma proj₁L_def {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) :
    h.proj₁L = h.proj₁.toContinuousLinearMap := rfl
lemma proj₂L_def {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) :
    h.proj₂L = h.proj₂.toContinuousLinearMap := rfl
lemma proj₃L_def {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) :
    h.proj₃L = h.proj₃.toContinuousLinearMap := rfl

@[simp, grind =] lemma proj₁L_apply {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃)
    (x : E) : h.proj₁L x = h.proj₁ x := rfl
@[simp, grind =] lemma proj₂L_apply {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃)
    (x : E) : h.proj₂L x = h.proj₂ x := rfl
@[simp, grind =] lemma proj₃L_apply {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃)
    (x : E) : h.proj₃L x = h.proj₃ x := rfl

theorem norm_proj₁_le {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    ‖h.proj₁ x‖ ≤ ‖h.proj₁L‖ * ‖x‖ := h.proj₁L.le_opNorm x
theorem norm_proj₂_le {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    ‖h.proj₂ x‖ ≤ ‖h.proj₂L‖ * ‖x‖ := h.proj₂L.le_opNorm x
theorem norm_proj₃_le {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃) (x : E) :
    ‖h.proj₃ x‖ ≤ ‖h.proj₃L‖ * ‖x‖ := h.proj₃L.le_opNorm x

/-- Any nontrivial first summand forces `1 ≤ ‖h.proj₁L‖`. -/
theorem one_le_norm_proj₁L {E₁ E₂ E₃ : Submodule ℝ E} (h : IsDirectSum3 E₁ E₂ E₃)
    (hne : E₁ ≠ ⊥) : 1 ≤ ‖h.proj₁L‖ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : ‖v‖ ≤ ‖h.proj₁L‖ * ‖v‖ := by
    simpa only [proj₁L_apply, h.proj₁_apply_of_mem hv] using h.norm_proj₁_le v
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv0)).mp (by simpa only [one_mul] using hle)
end IsDirectSum3
end NormedDirectSum3

section InvariantSplitting
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A sequence of 3-way direct-sum splittings `(Es, Ec, Eu)` along `ℕ` is invariant under a
linear step cocycle `T : ℕ → E →ₗ[ℝ] E` when each step maps each summand onto the next. -/
@[expose] def IsInvariantDirectSumSplitting (T : ℕ → E →ₗ[ℝ] E)
    (Es Ec Eu : ℕ → Submodule ℝ E) : Prop :=
  (∀ n, IsDirectSum3 (Es n) (Ec n) (Eu n)) ∧
    (∀ n, T n '' (Es n : Set E) = (Es (n + 1) : Set E)) ∧
    (∀ n, T n '' (Ec n : Set E) = (Ec (n + 1) : Set E)) ∧
    (∀ n, T n '' (Eu n : Set E) = (Eu (n + 1) : Set E))

@[grind =] lemma isInvariantDirectSumSplitting_iff {T : ℕ → E →ₗ[ℝ] E}
    {Es Ec Eu : ℕ → Submodule ℝ E} :
    IsInvariantDirectSumSplitting T Es Ec Eu ↔
      (∀ n, IsDirectSum3 (Es n) (Ec n) (Eu n)) ∧
        (∀ n, T n '' (Es n : Set E) = (Es (n + 1) : Set E)) ∧
        (∀ n, T n '' (Ec n : Set E) = (Ec (n + 1) : Set E)) ∧
        (∀ n, T n '' (Eu n : Set E) = (Eu (n + 1) : Set E)) := Iff.rfl

namespace IsInvariantDirectSumSplitting
/-- The stable projection at step `n`. -/
@[expose] def projS {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) : E →ₗ[ℝ] E := (h.1 n).proj₁
lemma projS_def {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) : h.projS n = (h.1 n).proj₁ := rfl
/-- The central projection at step `n`. -/
@[expose] def projC {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) : E →ₗ[ℝ] E := (h.1 n).proj₂
lemma projC_def {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) : h.projC n = (h.1 n).proj₂ := rfl
/-- The unstable projection at step `n`. -/
@[expose] def projU {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) : E →ₗ[ℝ] E := (h.1 n).proj₃
lemma projU_def {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) : h.projU n = (h.1 n).proj₃ := rfl
theorem eq_projS_add_projC_add_projU {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) (x : E) :
    x = h.projS n x + h.projC n x + h.projU n x := (h.1 n).eq_proj₁_add_proj₂_add_proj₃ x

/-- Cocycle equivariance of `projS`, `projC`, `projU` with respect to `T n`. -/
theorem proj_succ_apply_map {T : ℕ → E →ₗ[ℝ] E} {Es Ec Eu : ℕ → Submodule ℝ E}
    (h : IsInvariantDirectSumSplitting T Es Ec Eu) (n : ℕ) (x : E) :
    h.projS (n + 1) (T n x) = T n (h.projS n x) ∧
      h.projC (n + 1) (T n x) = T n (h.projC n x) ∧
      h.projU (n + 1) (T n x) = T n (h.projU n x) := by
  have hs : T n (h.projS n x) ∈ Es (n + 1) := by
    rw [← SetLike.mem_coe, ← h.2.1 n]; exact ⟨h.projS n x, (h.1 n).proj₁_apply_mem x, rfl⟩
  have hc : T n (h.projC n x) ∈ Ec (n + 1) := by
    rw [← SetLike.mem_coe, ← h.2.2.1 n]; exact ⟨h.projC n x, (h.1 n).proj₂_apply_mem x, rfl⟩
  have hu : T n (h.projU n x) ∈ Eu (n + 1) := by
    rw [← SetLike.mem_coe, ← h.2.2.2 n]; exact ⟨h.projU n x, (h.1 n).proj₃_apply_mem x, rfl⟩
  have hsum : T n (h.projS n x) + T n (h.projC n x) + T n (h.projU n x) = T n x := by
    rw [← map_add, ← map_add, ← h.eq_projS_add_projC_add_projU n x]
  obtain ⟨e₁, e₂, e₃⟩ := (h.1 (n + 1)).eq_proj_of_add_eq hs hc hu hsum
  exact ⟨e₁.symm, e₂.symm, e₃.symm⟩
end IsInvariantDirectSumSplitting
end InvariantSplitting

section LyapunovSubmodules
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stable Lyapunov submodule `E^s(T)` of vectors decaying exponentially under `T n`. -/
def stableGrowthSubmodule (T : ℕ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v : E | ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, ‖T n v‖ ≤ C * Real.exp (-γ * n)}
  zero_mem' := ⟨1, one_pos, 1, one_pos, fun _ ↦ by simpa using (Real.exp_pos _).le⟩
  add_mem' := by
    rintro u v ⟨γ₁, hγ₁, C₁, hC₁, hu⟩ ⟨γ₂, hγ₂, C₂, hC₂, hv⟩
    refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, C₁ + C₂, add_pos hC₁ hC₂, fun n ↦ ?_⟩
    have h1 := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left γ₁ γ₂)) (Nat.cast_nonneg n))
    have h2 := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right γ₁ γ₂)) (Nat.cast_nonneg n))
    rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add
      ((hu n).trans (mul_le_mul_of_nonneg_left h1 hC₁.le))
      ((hv n).trans (mul_le_mul_of_nonneg_left h2 hC₂.le)))
  smul_mem' := by
    rintro c v ⟨γ, hγ, C, hC, hv⟩
    refine ⟨γ, hγ, |c| * C + 1, by positivity, fun n ↦ ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖T n v‖ ≤ (|c| * C) * Real.exp (-γ * n) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hv n) (abs_nonneg c)
      _ ≤ (|c| * C + 1) * Real.exp (-γ * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

@[grind =] lemma mem_stableGrowthSubmodule_iff {T : ℕ → E →L[ℝ] E} {v : E} :
    v ∈ stableGrowthSubmodule T ↔
      ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, ‖T n v‖ ≤ C * Real.exp (-γ * n) := Iff.rfl

/-- Central-stable Lyapunov submodule `E^{cs}(T)` of vectors with nonpositive top growth rate. -/
def nonposGrowthSubmodule (T : ℕ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v : E | ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, ‖T n v‖ ≤ C * Real.exp (ε * n)}
  zero_mem' := fun _ _ ↦ ⟨1, one_pos, fun _ ↦ by simpa using (Real.exp_pos _).le⟩
  add_mem' := fun {u v} hu hv ε hε ↦ by
    obtain ⟨C₁, hC₁, hu'⟩ := hu ε hε; obtain ⟨C₂, hC₂, hv'⟩ := hv ε hε
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n ↦ ?_⟩
    rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (hu' n) (hv' n))
  smul_mem' := fun c {v} hv ε hε ↦ by
    obtain ⟨C, hC, hv'⟩ := hv ε hε
    refine ⟨|c| * C + 1, by positivity, fun n ↦ ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖T n v‖ ≤ (|c| * C) * Real.exp (ε * n) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hv' n) (abs_nonneg c)
      _ ≤ (|c| * C + 1) * Real.exp (ε * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

@[grind =] lemma mem_nonposGrowthSubmodule_iff {T : ℕ → E →L[ℝ] E} {v : E} :
    v ∈ nonposGrowthSubmodule T ↔
      ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, ‖T n v‖ ≤ C * Real.exp (ε * n) := Iff.rfl

/-- Exponentially decaying vectors have nonpositive Lyapunov growth. -/
theorem stableGrowthSubmodule_le_nonposGrowthSubmodule (T : ℕ → E →L[ℝ] E) :
    stableGrowthSubmodule T ≤ nonposGrowthSubmodule T := by
  intro v hv ε hε
  obtain ⟨γ, hγ, C, hC, hv'⟩ := mem_stableGrowthSubmodule_iff.mp hv
  refine ⟨C, hC, fun n ↦ (hv' n).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
end LyapunovSubmodules
end OseledetsSplitting

/-! ### 3. Generic Zorich acceleration conditions and valid Roth-type exponential bound -/

section GenericZorichCondition
/-- A sequence of acceleration times `m : ℕ → ℕ` is sublinear if `∃ M > 0, ∀ n ≥ 1, m n ≤ M * n`. -/
def IsSublinearTimeSeq (m : ℕ → ℕ) : Prop := ∃ M > (0 : ℝ), ∀ n ≥ 1, (m n : ℝ) ≤ M * n
@[grind =] lemma isSublinearTimeSeq_iff {m : ℕ → ℕ} :
    IsSublinearTimeSeq m ↔ ∃ M > (0 : ℝ), ∀ n ≥ 1, (m n : ℝ) / n ≤ M :=
  ⟨fun ⟨M, hM, h⟩ ↦ ⟨M, hM, fun n hn ↦ (div_le_iff₀ (by exact_mod_cast hn)).mpr (h n hn)⟩,
    fun ⟨M, hM, h⟩ ↦ ⟨M, hM, fun n hn ↦ (div_le_iff₀ (by exact_mod_cast hn)).mp (h n hn)⟩⟩

/-- A sequence of length vectors `ℓ` has a uniformly balanced base if
`∃ c₀ > 0, ∀ n α β, c₀ * ℓ n β < ℓ n α`. -/
def IsBalancedLengthSeq {𝒜 : Type*} (ℓ : ℕ → 𝒜 → ℝ) : Prop :=
  ∃ c₀ > (0 : ℝ), ∀ (n : ℕ) (α β : 𝒜), c₀ * ℓ n β < ℓ n α
lemma isBalancedLengthSeq_iff_lt_div {𝒜 : Type*} {ℓ : ℕ → 𝒜 → ℝ}
    (hpos : ∀ n, IsPosLengthVec (ℓ n)) :
    IsBalancedLengthSeq ℓ ↔ ∃ c₀ > (0 : ℝ), ∀ (n : ℕ) (α β : 𝒜), c₀ < ℓ n α / ℓ n β :=
  ⟨fun ⟨c₀, hc₀, h⟩ ↦ ⟨c₀, hc₀, fun n α β ↦ (lt_div_iff₀ (hpos n β)).mpr (h n α β)⟩,
    fun ⟨c₀, hc₀, h⟩ ↦ ⟨c₀, hc₀, fun n α β ↦ (lt_div_iff₀ (hpos n β)).mp (h n α β)⟩⟩

section CocycleBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform upper and positive lower operator-norm bounds on the restriction of `Tprod n`
to `Ec`. -/
def IsBoundedCentralCocycle (Tprod : ℕ → E →L[ℝ] E) (Ec : Submodule ℝ E) : Prop :=
  ∃ C > (0 : ℝ), ∀ n ≥ 1, C⁻¹ ≤ ‖(Tprod n).comp Ec.subtypeL‖ ∧ ‖(Tprod n).comp Ec.subtypeL‖ < C
@[grind =] lemma isBoundedCentralCocycle_iff {Tprod : ℕ → E →L[ℝ] E} {Ec : Submodule ℝ E} :
    IsBoundedCentralCocycle Tprod Ec ↔
      ∃ C > (0 : ℝ), ∀ n ≥ 1,
        C⁻¹ ≤ ‖(Tprod n).comp Ec.subtypeL‖ ∧ ‖(Tprod n).comp Ec.subtypeL‖ < C := Iff.rfl

/-- Exponential growth bound `∃ C₀ > 0, ∀ n ≥ 1, Real.log ‖Tprod n‖ / n < C₀`. -/
def HasBoundedExpGrowthCocycle (Tprod : ℕ → E →L[ℝ] E) : Prop :=
  ∃ C₀ > (0 : ℝ), ∀ n ≥ 1, Real.log ‖Tprod n‖ / n < C₀
@[grind =] lemma hasBoundedExpGrowthCocycle_iff {Tprod : ℕ → E →L[ℝ] E} :
    HasBoundedExpGrowthCocycle Tprod ↔
      ∃ C₀ > (0 : ℝ), ∀ n ≥ 1, Real.log ‖Tprod n‖ / n < C₀ := Iff.rfl

/-- Guarded exponential upper bound `‖Tprod n‖ ≤ Real.exp (C₀ * n)` for all `n ≥ 1`. -/
theorem norm_le_exp_of_log_div_lt {Tprod : ℕ → E →L[ℝ] E} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (h : ∀ n ≥ 1, Real.log ‖Tprod n‖ / n < C₀) {n : ℕ} (hn : 1 ≤ n) :
    ‖Tprod n‖ ≤ Real.exp (C₀ * n) := by
  rcases le_or_gt ‖Tprod n‖ 1 with hle1 | hgt1
  · exact hle1.trans (Real.one_le_exp (mul_nonneg hC₀.le (Nat.cast_nonneg n)))
  · have hlog : Real.log ‖Tprod n‖ < C₀ * n := (div_lt_iff₀ (by exact_mod_cast hn)).mp (h n hn)
    rw [← Real.exp_log (zero_lt_one.trans hgt1)]; exact Real.exp_le_exp.mpr hlog.le

/-- One-step Roth-type bound `∀ τ > 0, ∃ C > 0, ∀ n ≥ 1, ‖Tstep (n - 1)‖ ≤ C * ‖Tprod n‖ ^ τ`. -/
def HasOneStepRothTypeBound (Tstep Tprod : ℕ → E →L[ℝ] E) : Prop :=
  ∀ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n ≥ 1, ‖Tstep (n - 1)‖ ≤ C * ‖Tprod n‖ ^ τ
@[grind =] lemma hasOneStepRothTypeBound_iff {Tstep Tprod : ℕ → E →L[ℝ] E} :
    HasOneStepRothTypeBound Tstep Tprod ↔
      ∀ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n ≥ 1, ‖Tstep (n - 1)‖ ≤ C * ‖Tprod n‖ ^ τ := Iff.rfl

/-- **Subexponential one-step bound from exponential growth and Roth-type**: combining
`HasBoundedExpGrowthCocycle Tprod` with `HasOneStepRothTypeBound Tstep Tprod` yields, for every
`ε > 0`, a constant `C' > 0` such that `‖Tstep (n - 1)‖ ≤ C' * Real.exp (n * ε)` for `n ≥ 1`. -/
theorem oneStep_exp_bound_of_rothType {Tstep Tprod : ℕ → E →L[ℝ] E}
    (hexp : HasBoundedExpGrowthCocycle Tprod) (hroth : HasOneStepRothTypeBound Tstep Tprod) :
    ∀ ε > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ n ≥ 1, ‖Tstep (n - 1)‖ ≤ C' * Real.exp (n * ε) := by
  intro ε hε
  obtain ⟨C₀, hC₀, hlog⟩ := hexp
  have hτ : 0 < ε / C₀ := div_pos hε hC₀
  obtain ⟨C, hC, hstep⟩ := hroth (ε / C₀) hτ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hrpow : ‖Tprod n‖ ^ (ε / C₀) ≤ Real.exp (C₀ * n) ^ (ε / C₀) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_le_exp_of_log_div_lt hC₀ hlog hn) hτ.le
  rw [← Real.exp_mul, show C₀ * (n : ℝ) * (ε / C₀) = (n : ℝ) * ε by field_simp [hC₀.ne']]
    at hrpow
  exact (hstep n hn).trans (mul_le_mul_of_nonneg_left hrpow hC.le)

/-- The 5 generic Zorich acceleration conditions (sublinear acceleration times, balanced base
lengths, bounded central restriction, exponential growth, and valid one-step Roth-type bound). -/
def SatisfiesZorichGenericCondition {𝒜 : Type*} (m : ℕ → ℕ) (ℓ : ℕ → 𝒜 → ℝ)
    (Tstep Tprod : ℕ → E →L[ℝ] E) (Ec : Submodule ℝ E) : Prop :=
  IsSublinearTimeSeq m ∧ IsBalancedLengthSeq ℓ ∧ IsBoundedCentralCocycle Tprod Ec ∧
    HasBoundedExpGrowthCocycle Tprod ∧ HasOneStepRothTypeBound Tstep Tprod ∧
    (∀ ε > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ n ≥ 1, ‖Tstep (n - 1)‖ ≤ C' * Real.exp (n * ε))
@[grind =] lemma satisfiesZorichGenericCondition_iff {𝒜 : Type*} {m : ℕ → ℕ}
    {ℓ : ℕ → 𝒜 → ℝ} {Tstep Tprod : ℕ → E →L[ℝ] E} {Ec : Submodule ℝ E} :
    SatisfiesZorichGenericCondition m ℓ Tstep Tprod Ec ↔
      IsSublinearTimeSeq m ∧ IsBalancedLengthSeq ℓ ∧ IsBoundedCentralCocycle Tprod Ec ∧
        HasBoundedExpGrowthCocycle Tprod ∧ HasOneStepRothTypeBound Tstep Tprod ∧
        (∀ ε > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ n ≥ 1,
          ‖Tstep (n - 1)‖ ≤ C' * Real.exp (n * ε)) := Iff.rfl

/-- Constructor deriving item 5's subexponential bound automatically via
`oneStep_exp_bound_of_rothType`. -/
theorem satisfiesZorichGenericCondition_of_five {𝒜 : Type*} {m : ℕ → ℕ}
    {ℓ : ℕ → 𝒜 → ℝ} {Tstep Tprod : ℕ → E →L[ℝ] E} {Ec : Submodule ℝ E}
    (hm : IsSublinearTimeSeq m) (hℓ : IsBalancedLengthSeq ℓ)
    (hc : IsBoundedCentralCocycle Tprod Ec) (hexp : HasBoundedExpGrowthCocycle Tprod)
    (hroth : HasOneStepRothTypeBound Tstep Tprod) :
    SatisfiesZorichGenericCondition m ℓ Tstep Tprod Ec :=
  ⟨hm, hℓ, hc, hexp, hroth, oneStep_exp_bound_of_rothType hexp hroth⟩
end CocycleBounds
end GenericZorichCondition

/-! ### 4. Zoom operator, EC condition, and exponential distortion convergence -/

section ECCondition
/-- Chain rule for `zoomOperator a b c d f` on `Set.Icc 0 1` when `a ≤ b`. -/
theorem hasDerivWithinAt_zoomOperator {a b c d : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {f' : ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc a b) (a + (b - a) * t)) :
    HasDerivWithinAt (zoomOperator a b c d f) (((b - a) / (d - c)) * f') (Set.Icc 0 1) t := by
  have hφ := (hasDerivWithinAt_const t (Set.Icc 0 1) a).fun_add
    ((hasDerivWithinAt_id t (Set.Icc 0 1)).const_mul (b - a))
  rw [zero_add, mul_one] at hφ
  have hmaps : Set.MapsTo (fun s ↦ a + (b - a) * s) (Set.Icc 0 1) (Set.Icc a b) := fun s hs ↦
    ⟨by nlinarith [hs.1, hab], by nlinarith [hs.2, hab]⟩
  have hdiv := ((HasDerivWithinAt.comp t hf hφ hmaps).sub_const c).div_const (d - c)
  rw [show f' * (b - a) / (d - c) = (b - a) / (d - c) * f' by ring] at hdiv; exact hdiv

/-- Exact `derivWithin` formula for `zoomOperator a b c d f` on `Set.Icc 0 1`. -/
theorem derivWithin_zoomOperator {a b c d : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {f' : ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) (a + (b - a) * t)) :
    derivWithin (zoomOperator a b c d f) (Set.Icc 0 1) t = ((b - a) / (d - c)) * f' :=
  (hasDerivWithinAt_zoomOperator hab hf).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)

/-- A map `g : ℝ → ℝ` is `ε`-close to `id` in $C^1([0, 1])$. -/
def IsZoomC1Close (g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - t| ≤ ε ∧ |derivWithin g (Set.Icc 0 1) t - 1| ≤ ε
@[grind =] lemma isZoomC1Close_iff {g : ℝ → ℝ} {ε : ℝ} :
    IsZoomC1Close g ε ↔ ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - t| ≤ ε ∧ |derivWithin g (Set.Icc 0 1) t - 1| ≤ ε := Iff.rfl

/-- **Zoom-to-Branch Derivative Distortion Bound**: if `zoomOperator a b c d f` (`a < b`, `c < d`)
is `ε`-close to `id` in $C^1([0, 1])$ with `0 ≤ ε < 1`, then `0 < f' y` and
`|f' x / f' y - 1| ≤ 2 * ε / (1 - ε)` on `Set.Icc a b`. -/
theorem branch_deriv_ratio_sub_one_le_of_isZoomC1Close {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f f' : ℝ → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hf : ∀ z ∈ Set.Icc a b, HasDerivWithinAt f (f' z) (Set.Icc a b) z)
    (hzoom : IsZoomC1Close (zoomOperator a b c d f) ε) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      0 < f' y ∧ |f' x - f' y| ≤ (2 * ε / (1 - ε)) * f' y ∧
        |f' x / f' y - 1| ≤ 2 * ε / (1 - ε) := by
  intro x hx y hy
  let r : ℝ := (b - a) / (d - c)
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  let tx : ℝ := (x - a) / (b - a); let ty : ℝ := (y - a) / (b - a)
  have htx : tx ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩
  have hty : ty ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hy.2])⟩
  have hax : a + (b - a) * tx = x := by dsimp only [tx]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hay : a + (b - a) * ty = y := by dsimp only [ty]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hbx : |r * f' x - 1| ≤ ε := by
    rw [← derivWithin_zoomOperator (c := c) (d := d) (f' := f' x) hab.le htx
      (by rw [hax]; exact hf x hx)]
    exact (hzoom.2 tx htx).2
  have hby : |r * f' y - 1| ≤ ε := by
    rw [← derivWithin_zoomOperator (c := c) (d := d) (f' := f' y) hab.le hty
      (by rw [hay]; exact hf y hy)]
    exact (hzoom.2 ty hty).2
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hry_lb : 1 - ε ≤ r * f' y := by linarith [(abs_le.mp hby).1]
  have hry_pos : 0 < r * f' y := h1ε.trans_le hry_lb
  have hfy_pos : 0 < f' y := (mul_pos_iff_of_pos_left hr_pos).mp hry_pos
  have hdiff_r : |r * f' x - r * f' y| ≤ 2 * ε := by
    calc |r * f' x - r * f' y| = |(r * f' x - 1) - (r * f' y - 1)| := by ring_nf
      _ ≤ |r * f' x - 1| + |r * f' y - 1| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have hratio : |f' x / f' y - 1| ≤ 2 * ε / (1 - ε) := by
    rw [show f' x / f' y - 1 = (r * f' x - r * f' y) / (r * f' y) by
        field_simp [hr_pos.ne', hfy_pos.ne'], abs_div, abs_of_pos hry_pos]
    exact div_le_div₀ (mul_nonneg two_pos.le hε0) hdiff_r h1ε hry_lb
  have hmul : |f' x - f' y| ≤ (2 * ε / (1 - ε)) * f' y := by
    rw [show |f' x - f' y| = |f' x / f' y - 1| * |f' y| by
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hfy_pos.ne', one_mul], abs_of_pos hfy_pos]
    exact mul_le_mul_of_nonneg_right hratio hfy_pos.le
  exact ⟨hfy_pos, hmul, hratio⟩

/-- **Exponential Convergence (EC) Condition** along a renormalization orbit. -/
def SatisfiesECCondition {𝒜 : Type*} [Fintype 𝒜]
    (branchZoom : ℕ → 𝒜 → (ℝ → ℝ)) (logSlope : ℕ → EuclideanSpace ℝ 𝒜)
    (Es Ec Eu : ℕ → Submodule ℝ (EuclideanSpace ℝ 𝒜))
    (hSplit : ∀ n, IsDirectSum3 (Es n) (Ec n) (Eu n)) : Prop :=
  ∃ C > (0 : ℝ), ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
    (∀ α : 𝒜, IsZoomC1Close (branchZoom n α) (C * c ^ n)) ∧
      ‖(hSplit n).proj₁ (logSlope n)‖ ≤ C * c ^ n ∧ ‖(hSplit n).proj₃ (logSlope n)‖ ≤ C * c ^ n
@[grind =] lemma satisfiesECCondition_iff {𝒜 : Type*} [Fintype 𝒜]
    {branchZoom : ℕ → 𝒜 → (ℝ → ℝ)} {logSlope : ℕ → EuclideanSpace ℝ 𝒜}
    {Es Ec Eu : ℕ → Submodule ℝ (EuclideanSpace ℝ 𝒜)}
    {hSplit : ∀ n, IsDirectSum3 (Es n) (Ec n) (Eu n)} :
    SatisfiesECCondition branchZoom logSlope Es Ec Eu hSplit ↔
      ∃ C > (0 : ℝ), ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
        (∀ α : 𝒜, IsZoomC1Close (branchZoom n α) (C * c ^ n)) ∧
          ‖(hSplit n).proj₁ (logSlope n)‖ ≤ C * c ^ n ∧
          ‖(hSplit n).proj₃ (logSlope n)‖ ≤ C * c ^ n := Iff.rfl

/-- **Eventual Exponential Distortion Convergence along Accelerated Return Intervals**. -/
theorem accelerated_return_distortion_of_ec {𝒜 : Type*} [Fintype 𝒜]
    {branchZoom : ℕ → 𝒜 → (ℝ → ℝ)} {logSlope : ℕ → EuclideanSpace ℝ 𝒜}
    {Es Ec Eu : ℕ → Submodule ℝ (EuclideanSpace ℝ 𝒜)}
    {hSplit : ∀ n, IsDirectSum3 (Es n) (Ec n) (Eu n)}
    (hec : SatisfiesECCondition branchZoom logSlope Es Ec Eu hSplit)
    {m : ℕ → ℕ} (hm : StrictMono m)
    {a b cIm dIm : ℕ → 𝒜 → ℝ} (hab : ∀ n α, a n α < b n α) (hcd : ∀ n α, cIm n α < dIm n α)
    {retBranch retDeriv : ℕ → 𝒜 → (ℝ → ℝ)}
    (hderiv : ∀ n α, ∀ z ∈ Set.Icc (a n α) (b n α),
      HasDerivWithinAt (retBranch n α) (retDeriv n α z) (Set.Icc (a n α) (b n α)) z)
    (hzoomEq : ∀ n α, zoomOperator (a n α) (b n α) (cIm n α) (dIm n α) (retBranch n α) =
      branchZoom (m n) α) :
    ∃ (C : ℝ) (c : ℝ) (N₀ : ℕ), 0 < C ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n ≥ N₀, ∀ (α : 𝒜), ∀ x ∈ Set.Icc (a n α) (b n α), ∀ y ∈ Set.Icc (a n α) (b n α),
        0 < retDeriv n α y ∧ |retDeriv n α x / retDeriv n α y - 1| ≤ 4 * C * c ^ n := by
  obtain ⟨C, hC, c, hc, hEC⟩ := hec
  have htend : Tendsto (fun k : ℕ ↦ C * c ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨C, c, N₀, hC, hc, fun n hn α x hx y hy ↦ ?_⟩
  have hc_pow_le : c ^ m n ≤ c ^ n := pow_le_pow_of_le_one hc.1.le hc.2.le (hm.id_le n)
  have hε_half : C * c ^ m n ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hc_pow_le.trans (pow_le_pow_of_le_one hc.1.le hc.2.le hn))
      hC.le).trans (hN₀ N₀ le_rfl)
  have hε0 : 0 ≤ C * c ^ m n := mul_nonneg hC.le (pow_nonneg hc.1.le _)
  have hzoom_n : IsZoomC1Close (zoomOperator (a n α) (b n α) (cIm n α) (dIm n α) (retBranch n α))
      (C * c ^ m n) := by rw [hzoomEq n α]; exact (hEC (m n)).1 α
  obtain ⟨hpos, _, hratio⟩ := branch_deriv_ratio_sub_one_le_of_isZoomC1Close (hab n α) (hcd n α)
    hε0 (hε_half.trans_lt (by norm_num)) (hderiv n α) hzoom_n x hx y hy
  refine ⟨hpos, hratio.trans ?_⟩
  calc 2 * (C * c ^ m n) / (1 - C * c ^ m n) ≤ 2 * (C * c ^ m n) / (1 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two hε0) (by positivity) (by linarith)
    _ = 4 * (C * c ^ m n) := by ring
    _ ≤ 4 * C * c ^ n := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_pow_le hC.le)
          (by norm_num)

/-- **Global Uniform Exponential Distortion Convergence** (`∀ n : ℕ`, absorbing finitely many
initial steps `n < N₀` when `retDeriv` is positive and continuous on `[a n α, b n α]`). -/
theorem accelerated_return_distortion_forall_of_ec {𝒜 : Type*} [Fintype 𝒜]
    {branchZoom : ℕ → 𝒜 → (ℝ → ℝ)} {logSlope : ℕ → EuclideanSpace ℝ 𝒜}
    {Es Ec Eu : ℕ → Submodule ℝ (EuclideanSpace ℝ 𝒜)}
    {hSplit : ∀ n, IsDirectSum3 (Es n) (Ec n) (Eu n)}
    (hec : SatisfiesECCondition branchZoom logSlope Es Ec Eu hSplit)
    {m : ℕ → ℕ} (hm : StrictMono m)
    {a b cIm dIm : ℕ → 𝒜 → ℝ} (hab : ∀ n α, a n α < b n α) (hcd : ∀ n α, cIm n α < dIm n α)
    {retBranch retDeriv : ℕ → 𝒜 → (ℝ → ℝ)}
    (hderiv : ∀ n α, ∀ z ∈ Set.Icc (a n α) (b n α),
      HasDerivWithinAt (retBranch n α) (retDeriv n α z) (Set.Icc (a n α) (b n α)) z)
    (hcont : ∀ n α, ContinuousOn (retDeriv n α) (Set.Icc (a n α) (b n α)))
    (hpos : ∀ n α, ∀ z ∈ Set.Icc (a n α) (b n α), 0 < retDeriv n α z)
    (hzoomEq : ∀ n α, zoomOperator (a n α) (b n α) (cIm n α) (dIm n α) (retBranch n α) =
      branchZoom (m n) α) :
    ∃ (C' : ℝ) (c : ℝ), 0 < C' ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, ∀ (α : 𝒜), ∀ x ∈ Set.Icc (a n α) (b n α), ∀ y ∈ Set.Icc (a n α) (b n α),
        |retDeriv n α x / retDeriv n α y - 1| ≤ C' * c ^ n := by
  obtain ⟨C, c, N₀, hC, hc, heventual⟩ :=
    accelerated_return_distortion_of_ec hec hm hab hcd hderiv hzoomEq
  have hfin_bdd : ∀ n α, ∃ B > (0 : ℝ), ∀ x ∈ Set.Icc (a n α) (b n α),
      ∀ y ∈ Set.Icc (a n α) (b n α), |retDeriv n α x / retDeriv n α y - 1| ≤ B := fun n α ↦ by
    have hne : (Set.Icc (a n α) (b n α)).Nonempty := ⟨a n α, left_mem_Icc.mpr (hab n α).le⟩
    obtain ⟨ymin, hymin_mem, hymin⟩ := isCompact_Icc.exists_isMinOn hne (hcont n α)
    obtain ⟨ymax, hymax_mem, hymax⟩ := isCompact_Icc.exists_isMaxOn hne (hcont n α)
    have hmin_pos : 0 < retDeriv n α ymin := hpos n α ymin hymin_mem
    refine ⟨retDeriv n α ymax / retDeriv n α ymin + 1,
      add_pos (div_pos (hpos n α ymax hymax_mem) hmin_pos) one_pos, fun x hx y hy ↦ ?_⟩
    have hratio_le := div_le_div₀ (hpos n α ymax hymax_mem).le (hymax hx) hmin_pos (hymin hy)
    have hratio_nonneg := div_nonneg (hpos n α x hx).le (hpos n α y hy).le
    rw [abs_le]; exact ⟨by linarith [div_pos (hpos n α ymax hymax_mem) hmin_pos], by linarith⟩
  choose B hB_pos hB_le using hfin_bdd
  let Bmax : ℝ := 1 + ∑ k ∈ Finset.range N₀, ∑ α : 𝒜, B k α
  have hBmax_pos : 0 < Bmax := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ (hB_pos k α).le)
  have hpow_pos : ∀ k : ℕ, 0 < c ^ k := fun k ↦ pow_pos hc.1 k
  refine ⟨max (4 * C) (Bmax / c ^ N₀), c, lt_of_lt_of_le (by positivity) (le_max_left _ _), hc,
    fun n α x hx y hy ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (heventual n hn α x hx y hy).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpow_pos n).le)
  · have hlt : n < N₀ := not_le.mp hn
    have h1 : B n α ≤ ∑ β : 𝒜, B n β :=
      Finset.single_le_sum (fun β _ ↦ (hB_pos n β).le) (Finset.mem_univ α)
    have h2 : (∑ β : 𝒜, B n β) ≤ ∑ k ∈ Finset.range N₀, ∑ β : 𝒜, B k β :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun β _ ↦ (hB_pos k β).le)
        (Finset.mem_range.mpr hlt)
    calc |retDeriv n α x / retDeriv n α y - 1| ≤ B n α := hB_le n α x hx y hy
      _ ≤ Bmax := by linarith
      _ = (Bmax / c ^ N₀) * c ^ N₀ := by field_simp [(hpow_pos N₀).ne']
      _ ≤ (Bmax / c ^ N₀) * c ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hc.1.le hc.2.le hlt.le) (div_nonneg hBmax_pos.le (hpow_pos N₀).le)
      _ ≤ max (4 * C) (Bmax / c ^ N₀) * c ^ n :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hpow_pos n).le
end ECCondition

/-! ### 5. Canonical literature predicates and Zorich–Cobo Oseledets duality -/

section LiteratureProperties
section GIETPredicates
/-- Semiconjugacy of `f` to `g` on an interval `I`. -/
def IsSemiconjugatedOn (f g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ h : ℝ → ℝ, MonotoneOn h (closure I) ∧ ContinuousOn h (closure I) ∧
    h '' closure I = closure I ∧ Set.MapsTo h I I ∧ ∀ x ∈ I, h (f x) = g (h x)
@[grind =] lemma isSemiconjugatedOn_iff {f g : ℝ → ℝ} {I : Set ℝ} :
    IsSemiconjugatedOn f g I ↔
      ∃ h : ℝ → ℝ, MonotoneOn h (closure I) ∧ ContinuousOn h (closure I) ∧
        h '' closure I = closure I ∧ Set.MapsTo h I I ∧ ∀ x ∈ I, h (f x) = g (h x) := Iff.rfl

/-- Topological ($C^0$) conjugacy of `f` to `g` on an interval `I`. -/
def IsC0ConjugatedOn (f g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ h : ℝ → ℝ, StrictMonoOn h (closure I) ∧ ContinuousOn h (closure I) ∧
    Set.BijOn h I I ∧ ∀ x ∈ I, h (f x) = g (h x)
@[grind =] lemma isC0ConjugatedOn_iff {f g : ℝ → ℝ} {I : Set ℝ} :
    IsC0ConjugatedOn f g I ↔
      ∃ h : ℝ → ℝ, StrictMonoOn h (closure I) ∧ ContinuousOn h (closure I) ∧
        Set.BijOn h I I ∧ ∀ x ∈ I, h (f x) = g (h x) := Iff.rfl

/-- Every $C^0$ conjugacy on `Set.Ico a b` (`a < b`) is in particular a semiconjugacy. -/
theorem isSemiconjugatedOn_of_isC0ConjugatedOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : IsC0ConjugatedOn f g (Set.Ico a b)) : IsSemiconjugatedOn f g (Set.Ico a b) := by
  obtain ⟨h, hmono, hcont, hbij, hconj⟩ := hc
  have hcl : closure (Set.Ico a b) = Set.Icc a b := closure_Ico hab.ne
  refine ⟨h, hmono.monotoneOn, hcont, ?_, hbij.mapsTo, hconj⟩
  rw [hcl] at hcont ⊢
  refine Subset.antisymm ?_ ?_
  · have hclosed := hcont.preimage_isClosed_of_isClosed (t := Set.Icc a b) isClosed_Icc isClosed_Icc
    rintro y ⟨x, hx, rfl⟩
    exact ((hcl ▸ hclosed.closure_subset_iff.mpr fun z hz ↦
      ⟨Ico_subset_Icc_self hz, Ico_subset_Icc_self (hbij.mapsTo hz)⟩) hx).2
  · have himg : Set.Ico a b ⊆ h '' Set.Icc a b :=
      hbij.image_eq ▸ Set.image_mono Ico_subset_Icc_self
    exact hcl ▸ (isCompact_Icc.image_of_continuousOn hcont).isClosed.closure_subset_iff.mpr himg

/-- Affine interval exchange transformation (AIET) over `π` with lengths `ℓS` and log-slope `ω`. -/
def IsAIETOn {𝒜 : Type*} [Fintype 𝒜] (π : PermPair 𝒜) (ℓS ω : 𝒜 → ℝ) (S : ℝ → ℝ) : Prop :=
  IsPosLengthVec ℓS ∧
    ietTotalLength (fun β ↦ Real.exp (ω β) * ℓS β) = ietTotalLength ℓS ∧
    ∀ (α : 𝒜), ∀ x ∈ ietTopSubinterval π ℓS α,
      S x = ietTopLeft π.swap (fun β ↦ Real.exp (ω β) * ℓS β) α +
        Real.exp (ω α) * (x - ietTopLeft π ℓS α)
@[grind =] lemma isAIETOn_iff {𝒜 : Type*} [Fintype 𝒜] {π : PermPair 𝒜}
    {ℓS ω : 𝒜 → ℝ} {S : ℝ → ℝ} :
    IsAIETOn π ℓS ω S ↔
      IsPosLengthVec ℓS ∧
        ietTotalLength (fun β ↦ Real.exp (ω β) * ℓS β) = ietTotalLength ℓS ∧
        ∀ (α : 𝒜), ∀ x ∈ ietTopSubinterval π ℓS α,
          S x = ietTopLeft π.swap (fun β ↦ Real.exp (ω β) * ℓS β) α +
            Real.exp (ω α) * (x - ietTopLeft π ℓS α) := Iff.rfl

/-- Piecewise $C^r$ generalized interval exchange transformation (GIET) over `π`. -/
def IsGIETOn {𝒜 : Type*} [Fintype 𝒜] (r : ℕ∞) (π : PermPair 𝒜) (ℓ ℓIm : 𝒜 → ℝ)
    (f : ℝ → ℝ) (branchExt : 𝒜 → ℝ → ℝ) : Prop :=
  IsPosLengthVec ℓ ∧ IsPosLengthVec ℓIm ∧ ietTotalLength ℓIm = ietTotalLength ℓ ∧
    ∀ α : 𝒜,
      let a := ietTopLeft π ℓ α; let b := ietTopRight π ℓ α
      let c := ietTopLeft π.swap ℓIm α; let d := ietTopRight π.swap ℓIm α
      Set.EqOn f (branchExt α) (ietTopSubinterval π ℓ α) ∧
        ContDiffOn ℝ r (branchExt α) (Set.Icc a b) ∧
        branchExt α a = c ∧ branchExt α b = d ∧ StrictMonoOn (branchExt α) (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, 0 < derivWithin (branchExt α) (Set.Icc a b) x

lemma isGIETOn_iff {𝒜 : Type*} [Fintype 𝒜] {r : ℕ∞} {π : PermPair 𝒜} {ℓ ℓIm : 𝒜 → ℝ}
    {f : ℝ → ℝ} {branchExt : 𝒜 → ℝ → ℝ} :
    IsGIETOn r π ℓ ℓIm f branchExt ↔
      IsPosLengthVec ℓ ∧ IsPosLengthVec ℓIm ∧ ietTotalLength ℓIm = ietTotalLength ℓ ∧
        ∀ α : 𝒜,
          let a := ietTopLeft π ℓ α; let b := ietTopRight π ℓ α
          let c := ietTopLeft π.swap ℓIm α; let d := ietTopRight π.swap ℓIm α
          Set.EqOn f (branchExt α) (ietTopSubinterval π ℓ α) ∧
            ContDiffOn ℝ r (branchExt α) (Set.Icc a b) ∧
            branchExt α a = c ∧ branchExt α b = d ∧ StrictMonoOn (branchExt α) (Set.Icc a b) ∧
            ∀ x ∈ Set.Icc a b, 0 < derivWithin (branchExt α) (Set.Icc a b) x := Iff.rfl

/-- Zero mean non-linearity `𝒩(f) = ∑_α (log Df_α(b_α) - log Df_α(a_α)) = 0`. -/
def HasZeroMeanNonlinearity {𝒜 : Type*} [Fintype 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ)
    (branchExt : 𝒜 → ℝ → ℝ) : Prop :=
  ∑ α : 𝒜,
    (Real.log (derivWithin (branchExt α)
        (Set.Icc (ietTopLeft π ℓ α) (ietTopRight π ℓ α)) (ietTopRight π ℓ α)) -
      Real.log (derivWithin (branchExt α)
        (Set.Icc (ietTopLeft π ℓ α) (ietTopRight π ℓ α)) (ietTopLeft π ℓ α))) = 0

lemma hasZeroMeanNonlinearity_iff {𝒜 : Type*} [Fintype 𝒜] {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    {branchExt : 𝒜 → ℝ → ℝ} :
    HasZeroMeanNonlinearity π ℓ branchExt ↔
      ∑ α : 𝒜,
        (Real.log (derivWithin (branchExt α)
            (Set.Icc (ietTopLeft π ℓ α) (ietTopRight π ℓ α)) (ietTopRight π ℓ α)) -
          Real.log (derivWithin (branchExt α)
            (Set.Icc (ietTopLeft π ℓ α) (ietTopRight π ℓ α)) (ietTopLeft π ℓ α))) = 0 := Iff.rfl

/-- Every IET `ietMap π ℓ` with positive length vector `ℓ` is an AIET with zero log-slope. -/
theorem isAIETOn_ietMap {𝒜 : Type*} [Fintype 𝒜] (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) : IsAIETOn π ℓ 0 (ietMap π ℓ) := by
  refine ⟨hℓ, by simp, fun α x hx ↦ ?_⟩
  rw [ietMap_of_mem_ietTopSubinterval hℓ.nonneg hx, ietTranslationVec_apply]
  simp only [Pi.zero_apply, Real.exp_zero, one_mul]; ring

/-- A permutation pair `π` has rotation type if `π.bot` is a nonzero cyclic shift of `π.top`. -/
def IsRotationTypePermPair {𝒜 : Type*} [Fintype 𝒜] (π : PermPair 𝒜) : Prop :=
  ∃ s : ℕ, 0 < s ∧ s < Fintype.card 𝒜 ∧
    ∀ α : 𝒜, (π.bot α : ℕ) = ((π.top α : ℕ) + s) % Fintype.card 𝒜
@[grind =] lemma isRotationTypePermPair_iff {𝒜 : Type*} [Fintype 𝒜] {π : PermPair 𝒜} :
    IsRotationTypePermPair π ↔
      ∃ s : ℕ, 0 < s ∧ s < Fintype.card 𝒜 ∧
        ∀ α : 𝒜, (π.bot α : ℕ) = ((π.top α : ℕ) + s) % Fintype.card 𝒜 := Iff.rfl

/-- Unit cyclic shift `(π.bot α : ℕ) = ((π.top α : ℕ) + 1) % |𝒜|` is always irreducible. -/
theorem isIrreduciblePermPair_of_rotationShiftOne {𝒜 : Type*} [Fintype 𝒜] {π : PermPair 𝒜}
    (hrot : ∀ α : 𝒜, (π.bot α : ℕ) = ((π.top α : ℕ) + 1) % Fintype.card 𝒜) :
    IsIrreduciblePermPair π := by
  rw [isIrreduciblePermPair_iff]; intro k hk1 hkd hEq
  let α : 𝒜 := π.top.symm ⟨k - 1, by omega⟩
  have htop : (π.top α : ℕ) = k - 1 := by simp [α]
  have hmem : α ∈ {β : 𝒜 | (π.top β : ℕ) < k} := by simp only [Set.mem_ofPred_eq, htop]; omega
  rw [hEq] at hmem; have hbot : (π.bot α : ℕ) < k := hmem
  rw [hrot α, htop, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkd] at hbot; omega
end GIETPredicates

section LiteraturePredicates
/-- **Trujillo–Ulcigrai AIET Conjugacy Property** (Trujillo–Ulcigrai 2022, Theorem 1). -/
def TrujilloUlcigraiAIETConjProperty {𝒜 : Type*} [Fintype 𝒜]
    (π : PermPair 𝒜) (Ecs : (𝒜 → ℝ) → Submodule ℝ (𝒜 → ℝ)) : Prop :=
  IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      ∀ ω ∈ Ecs ℓ, ∀ (ℓS : 𝒜 → ℝ) (S : ℝ → ℝ),
        ietTotalLength ℓS = ietTotalLength ℓ → IsAIETOn π ℓS ω S →
        IsSemiconjugatedOn S (ietMap π ℓ) (ietInterval ℓ) →
        IsC0ConjugatedOn S (ietMap π ℓ) (ietInterval ℓ)

lemma trujilloUlcigraiAIETConjProperty_iff {𝒜 : Type*} [Fintype 𝒜]
    {π : PermPair 𝒜} {Ecs : (𝒜 → ℝ) → Submodule ℝ (𝒜 → ℝ)} :
    TrujilloUlcigraiAIETConjProperty π Ecs ↔
      (IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
        ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
          ∀ ω ∈ Ecs ℓ, ∀ (ℓS : 𝒜 → ℝ) (S : ℝ → ℝ),
            ietTotalLength ℓS = ietTotalLength ℓ → IsAIETOn π ℓS ω S →
            IsSemiconjugatedOn S (ietMap π ℓ) (ietInterval ℓ) →
            IsC0ConjugatedOn S (ietMap π ℓ) (ietInterval ℓ)) := Iff.rfl

/-- **Marmi–Moussa–Yoccoz AIET Birkhoff-Sum Generalization Hypothesis**. -/
def MMYAIETBirkhoffGeneralizationProperty {𝒜 : Type*} [Fintype 𝒜]
    (π : PermPair 𝒜) : Prop :=
  IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      ∀ (ℓS ω : 𝒜 → ℝ) (S : ℝ → ℝ),
        ietTotalLength ℓS = ietTotalLength ℓ → IsAIETOn π ℓS ω S →
        IsSemiconjugatedOn S (ietMap π ℓ) (ietInterval ℓ) →
        IsC0ConjugatedOn S (ietMap π ℓ) (ietInterval ℓ) ∧ ∃ (B : ℝ), 0 < B ∧ ∀ α : 𝒜, |ω α| ≤ B

lemma mmyAIETBirkhoffGeneralizationProperty_iff {𝒜 : Type*} [Fintype 𝒜] {π : PermPair 𝒜} :
    MMYAIETBirkhoffGeneralizationProperty π ↔
      (IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
        ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
          ∀ (ℓS ω : 𝒜 → ℝ) (S : ℝ → ℝ),
            ietTotalLength ℓS = ietTotalLength ℓ → IsAIETOn π ℓS ω S →
            IsSemiconjugatedOn S (ietMap π ℓ) (ietInterval ℓ) →
            IsC0ConjugatedOn S (ietMap π ℓ) (ietInterval ℓ) ∧
              ∃ (B : ℝ), 0 < B ∧ ∀ α : 𝒜, |ω α| ≤ B) := Iff.rfl

/-- **Ghazouani–Ulcigrai EC Property** (Ghazouani–Ulcigrai 2023). -/
def GhazouaniUlcigraiECProperty {𝒜 : Type*} [Fintype 𝒜]
    (π : PermPair 𝒜) (branchZoom : (ℝ → ℝ) → ℕ → 𝒜 → (ℝ → ℝ))
    (logSlope : (ℝ → ℝ) → ℕ → EuclideanSpace ℝ 𝒜)
    (Es Ec Eu : (𝒜 → ℝ) → ℕ → Submodule ℝ (EuclideanSpace ℝ 𝒜))
    (hSplit : ∀ ℓ n, IsDirectSum3 (Es ℓ n) (Ec ℓ n) (Eu ℓ n)) : Prop :=
  IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
    (IsRotationTypePermPair π ∨ Fintype.card 𝒜 = 4 ∨ Fintype.card 𝒜 = 5 ∨
      MMYAIETBirkhoffGeneralizationProperty π) →
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      ∀ (ℓIm : 𝒜 → ℝ) (f : ℝ → ℝ) (branchExt : 𝒜 → ℝ → ℝ),
        IsGIETOn 3 π ℓ ℓIm f branchExt → HasZeroMeanNonlinearity π ℓ branchExt →
        IsSemiconjugatedOn f (ietMap π ℓ) (ietInterval ℓ) →
        SatisfiesECCondition (branchZoom f) (logSlope f) (Es ℓ) (Ec ℓ) (Eu ℓ) (hSplit ℓ)

lemma ghazouaniUlcigraiECProperty_iff {𝒜 : Type*} [Fintype 𝒜]
    {π : PermPair 𝒜} {branchZoom : (ℝ → ℝ) → ℕ → 𝒜 → (ℝ → ℝ)}
    {logSlope : (ℝ → ℝ) → ℕ → EuclideanSpace ℝ 𝒜}
    {Es Ec Eu : (𝒜 → ℝ) → ℕ → Submodule ℝ (EuclideanSpace ℝ 𝒜)}
    {hSplit : ∀ ℓ n, IsDirectSum3 (Es ℓ n) (Ec ℓ n) (Eu ℓ n)} :
    GhazouaniUlcigraiECProperty π branchZoom logSlope Es Ec Eu hSplit ↔
      (IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
        (IsRotationTypePermPair π ∨ Fintype.card 𝒜 = 4 ∨ Fintype.card 𝒜 = 5 ∨
          MMYAIETBirkhoffGeneralizationProperty π) →
        ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
          ∀ (ℓIm : 𝒜 → ℝ) (f : ℝ → ℝ) (branchExt : 𝒜 → ℝ → ℝ),
            IsGIETOn 3 π ℓ ℓIm f branchExt → HasZeroMeanNonlinearity π ℓ branchExt →
            IsSemiconjugatedOn f (ietMap π ℓ) (ietInterval ℓ) →
            SatisfiesECCondition (branchZoom f) (logSlope f) (Es ℓ) (Ec ℓ) (Eu ℓ) (hSplit ℓ)) :=
  Iff.rfl
end LiteraturePredicates

section ZorichCoboDuality
section OrthProjDuality
variable {𝒜 : Type*} [Fintype 𝒜]

/-- Orthogonal projection onto `K` restricted to a subspace `Esub` in `EuclideanSpace ℝ 𝒜`. -/
@[expose] def orthProjSubmodule (K Esub : Submodule ℝ (EuclideanSpace ℝ 𝒜)) : Esub →ₗ[ℝ] K :=
  K.orthogonalProjectionOnto.toLinearMap ∘ₗ Esub.subtype
lemma orthProjSubmodule_def (K Esub : Submodule ℝ (EuclideanSpace ℝ 𝒜)) :
    orthProjSubmodule K Esub = K.orthogonalProjectionOnto.toLinearMap ∘ₗ Esub.subtype := rfl

/-- Injectivity characterization of `orthProjSubmodule K Esub` via `Kᗮ ⊓ Esub = ⊥`. -/
theorem orthProjSubmodule_injective_iff (K Esub : Submodule ℝ (EuclideanSpace ℝ 𝒜)) :
    Function.Injective (orthProjSubmodule K Esub) ↔ Kᗮ ⊓ Esub = ⊥ := by
  rw [← LinearMap.ker_eq_bot]
  refine ⟨fun hker ↦ eq_bot_iff.mpr fun x ⟨hxK, hxE⟩ ↦ ?_,
    fun hinf ↦ eq_bot_iff.mpr fun ⟨x, hxE⟩ hx ↦ ?_⟩
  · have hmem : (⟨x, hxE⟩ : Esub) ∈ LinearMap.ker (orthProjSubmodule K Esub) := by
      rw [LinearMap.mem_ker, orthProjSubmodule_def, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, Submodule.subtype_apply, Subtype.ext_iff,
        Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
      exact K.starProjection_apply_eq_zero_iff.mpr hxK
    rw [hker] at hmem; exact congrArg Subtype.val hmem
  · rw [LinearMap.mem_ker, orthProjSubmodule_def, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, Submodule.subtype_apply, Subtype.ext_iff,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero,
      K.starProjection_apply_eq_zero_iff] at hx
    exact Subtype.ext (by have hm : x ∈ Kᗮ ⊓ Esub := ⟨hx, hxE⟩; rwa [hinf] at hm)

/-- **Orthogonal Projection Isomorphism Criterion** (under standard Lean axioms): if
`IsCompl Esub Kᗮ`, then `orthProjSubmodule K Esub : Esub →ₗ[ℝ] K` is bijective. -/
theorem orthProjKer_bijective_of_isCompl {K Esub : Submodule ℝ (EuclideanSpace ℝ 𝒜)}
    (hcompl : IsCompl Esub Kᗮ) : Function.Bijective (orthProjSubmodule K Esub) := by
  have hinj : Function.Injective (orthProjSubmodule K Esub) :=
    (orthProjSubmodule_injective_iff K Esub).mpr (by rw [inf_comm]; exact hcompl.disjoint.eq_bot)
  have hfin : Module.finrank ℝ Esub = Module.finrank ℝ K := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    have h2 := K.finrank_add_finrank_orthogonal; omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- **Dimension-Counting Complement Criterion** (under standard Lean axioms): for any 3-way
direct sum `IsDirectSum3 Es Ec Eu`, if `Es ≤ Kᗮ`, `Eu ≤ Kᗮ`, and
`finrank Kᗮ ≤ finrank Es + finrank Eu`, then `Kᗮ ⊓ Ec = ⊥`, `IsCompl Ec Kᗮ`, and
`orthProjSubmodule K Ec` is bijective. -/
theorem orthProjKer_bijective_of_isDirectSum3 {K Es Ec Eu : Submodule ℝ (EuclideanSpace ℝ 𝒜)}
    (hsum : IsDirectSum3 Es Ec Eu) (hs : Es ≤ Kᗮ) (hu : Eu ≤ Kᗮ)
    (hrk : Module.finrank ℝ Kᗮ ≤ Module.finrank ℝ Es + Module.finrank ℝ Eu) :
    Kᗮ ⊓ Ec = ⊥ ∧ IsCompl Ec Kᗮ ∧ Function.Bijective (orthProjSubmodule K Ec) := by
  have hsup_le : Es ⊔ Eu ≤ Kᗮ := sup_le hs hu
  have hfin_sup : Module.finrank ℝ ↥(Es ⊔ Eu) = Module.finrank ℝ Es + Module.finrank ℝ Eu := by
    linarith [Submodule.finrank_sup_add_finrank_inf_eq Es Eu,
      Submodule.finrank_eq_zero.mpr hsum.inf_eq_bot₁₃]
  have hsup_eq : Es ⊔ Eu = Kᗮ := Submodule.eq_of_le_of_finrank_eq hsup_le
    (le_antisymm (Submodule.finrank_mono hsup_le) (hfin_sup ▸ hrk))
  have hcompl : IsCompl Ec Kᗮ := by rw [← hsup_eq]; exact hsum.isCompl₂
  exact ⟨by rw [inf_comm]; exact hcompl.disjoint.eq_bot, hcompl,
    orthProjKer_bijective_of_isCompl hcompl⟩
end OrthProjDuality

section IntersectionDuality
variable {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]

/-- Symplectic range `im Ω_π` of `ietIntersectionMatrix π` inside `EuclideanSpace ℝ 𝒜`. -/
@[expose] def ietSymplecticRangeSpace (π : PermPair 𝒜) : Submodule ℝ (EuclideanSpace ℝ 𝒜) :=
  LinearMap.range (Matrix.toLpLin 2 2 ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)))
lemma ietSymplecticRangeSpace_def (π : PermPair 𝒜) : ietSymplecticRangeSpace π =
    LinearMap.range (Matrix.toLpLin 2 2 ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ))) := rfl

/-- Skew-symmetry of `Matrix.toLpLin 2 2 ((ietIntersectionMatrix π).map Int.cast)` on
`EuclideanSpace ℝ 𝒜`. -/
theorem inner_toLpLin_ietIntersectionMatrix_skew (π : PermPair 𝒜)
    (x y : EuclideanSpace ℝ 𝒜) :
    inner ℝ x (Matrix.toLpLin 2 2 ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)) y) =
      -inner ℝ (Matrix.toLpLin 2 2 ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)) x) y := by
  have htr : ∀ α β : 𝒜,
      (ietIntersectionMatrix π β α : ℝ) = -(ietIntersectionMatrix π α β : ℝ) := fun α β ↦ by
    have h := congrArg (fun M : Matrix 𝒜 𝒜 ℤ ↦ M α β) (ietIntersectionMatrix_transpose π)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact_mod_cast h
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [htr α β]; ring

/-- **Skew-Symmetry Orthogonality Identity** (under standard Lean axioms):
`ietSymplecticRangeSpace π = (ietKernelSubspace π)ᗮ`. -/
theorem symplecticRange_eq_orthogonal_ietKernelSubspace (π : PermPair 𝒜) :
    ietSymplecticRangeSpace π = (ietKernelSubspace π)ᗮ := by
  let L := Matrix.toLpLin 2 2 ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ))
  have hker : LinearMap.ker L = ietKernelSubspace π := by
    ext v; rw [LinearMap.mem_ker, mem_ietKernelSubspace_iff]
    constructor <;> intro hv
    · ext α; exact congrArg (fun w : EuclideanSpace ℝ 𝒜 ↦ w α) hv
    · ext α; exact congrFun hv α
  have hle : ietSymplecticRangeSpace π ≤ (ietKernelSubspace π)ᗮ := by
    rintro u ⟨y, rfl⟩ v hv
    have hvL : L v = 0 := by rwa [← hker, LinearMap.mem_ker] at hv
    rw [inner_toLpLin_ietIntersectionMatrix_skew, hvL, inner_zero_left, neg_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hort := (ietKernelSubspace π).finrank_add_finrank_orthogonal
  rw [hker] at hrk
  change Module.finrank ℝ (ietSymplecticRangeSpace π) + Module.finrank ℝ (ietKernelSubspace π) =
    Module.finrank ℝ (EuclideanSpace ℝ 𝒜) at hrk
  omega

/-- **Zorich–Cobo Oseledets Duality Property** (Zorich 1997; Cobo 2002). -/
def ZorichOseledetsDualityProperty (π : PermPair 𝒜)
    (Es Ec Eu : (𝒜 → ℝ) → Submodule ℝ (EuclideanSpace ℝ 𝒜)) : Prop :=
  IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      IsDirectSum3 (Es ℓ) (Ec ℓ) (Eu ℓ) ∧
        Es ℓ ≤ (ℝ ∙ WithLp.toLp 2 ℓ)ᗮ ⊓ (ietKernelSubspace π)ᗮ ∧
        (ietKernelSubspace π)ᗮ ⊓ Ec ℓ = ⊥ ∧
        Function.Bijective (orthProjSubmodule (ietKernelSubspace π) (Ec ℓ))

omit [DecidableEq 𝒜] in
lemma zorichOseledetsDualityProperty_iff {π : PermPair 𝒜}
    {Es Ec Eu : (𝒜 → ℝ) → Submodule ℝ (EuclideanSpace ℝ 𝒜)} :
    ZorichOseledetsDualityProperty π Es Ec Eu ↔
      (IsIrreduciblePermPair π → 2 ≤ Fintype.card 𝒜 →
        ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
          IsDirectSum3 (Es ℓ) (Ec ℓ) (Eu ℓ) ∧
            Es ℓ ≤ (ℝ ∙ WithLp.toLp 2 ℓ)ᗮ ⊓ (ietKernelSubspace π)ᗮ ∧
            (ietKernelSubspace π)ᗮ ⊓ Ec ℓ = ⊥ ∧
            Function.Bijective (orthProjSubmodule (ietKernelSubspace π) (Ec ℓ))) := Iff.rfl
end IntersectionDuality
end ZorichCoboDuality
end LiteratureProperties

/-! ### 6. Concrete `Fin 3` `[Nontrivial]` positive and negative sharpness witnesses -/

section ZorichWitnesses
private lemma nontrivial_euclideanSpace_fin_three : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0⟩⟩

/-- Canonical `3 × 3` hyperbolic-central diagonal step matrix `diag(2, 1, 1/2)`. -/
@[expose] def witnessDiagMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 2⁻¹
lemma witnessDiagMatrix_def : witnessDiagMatrix =
    Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (2 : ℝ) else if i = 1 then 1 else 2⁻¹) := rfl

/-- Concrete `Fin 3` 1-dimensional contracting subspace `span {e₂}`. -/
def witnessEs : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {EuclideanSpace.single 2 (1 : ℝ)}
/-- Concrete `Fin 3` 1-dimensional central subspace `span {e₁}`. -/
def witnessEc : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)}
/-- Concrete `Fin 3` 1-dimensional expanding subspace `span {e₀}`. -/
def witnessEu : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}

private lemma witnessEs_mem_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ witnessEs ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [witnessEs, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp,
    fun ⟨h0, h1⟩ ↦ ⟨x 2, by ext i; fin_cases i <;> simp [h0, h1]⟩⟩
private lemma witnessEc_mem_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ witnessEc ↔ x 0 = 0 ∧ x 2 = 0 := by
  rw [witnessEc, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp,
    fun ⟨h0, h2⟩ ↦ ⟨x 1, by ext i; fin_cases i <;> simp [h0, h2]⟩⟩
private lemma witnessEu_mem_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ witnessEu ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [witnessEu, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp,
    fun ⟨h1, h2⟩ ↦ ⟨x 0, by ext i; fin_cases i <;> simp [h1, h2]⟩⟩

/-- `(witnessEs, witnessEc, witnessEu)` forms a genuine 3-way direct-sum splitting. -/
theorem isDirectSum3_finThree : IsDirectSum3 witnessEs witnessEc witnessEu := by
  refine ⟨eq_bot_iff.mpr fun x ⟨hx_s, hx_cu⟩ ↦ ?_,
    eq_bot_iff.mpr fun x ⟨hx_c, hx_u⟩ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · obtain ⟨hx0, hx1⟩ := (witnessEs_mem_iff x).mp hx_s
    obtain ⟨xc, hxc, xu, hxu, hsum⟩ := Submodule.mem_sup.mp hx_cu
    obtain ⟨_, hxc2⟩ := (witnessEc_mem_iff xc).mp hxc
    obtain ⟨_, hxu2⟩ := (witnessEu_mem_iff xu).mp hxu
    ext i; fin_cases i
    · exact hx0
    · exact hx1
    · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum
      simp only [PiLp.add_apply, hxc2, hxu2, add_zero] at h2; exact h2.symm
  · obtain ⟨hx0, hx2⟩ := (witnessEc_mem_iff x).mp hx_c
    obtain ⟨hx1, _⟩ := (witnessEu_mem_iff x).mp hx_u; ext i; fin_cases i <;> assumption
  · rw [show x = x 2 • EuclideanSpace.single 2 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) +
      x 0 • EuclideanSpace.single 0 (1 : ℝ) by ext i; fin_cases i <;> simp]
    have hs := witnessEs.smul_mem (x 2) (Submodule.subset_span (Set.mem_singleton _))
    have hc := witnessEc.smul_mem (x 1) (Submodule.subset_span (Set.mem_singleton _))
    have hu := witnessEu.smul_mem (x 0) (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.add_mem _ (Submodule.mem_sup_left
      (Submodule.add_mem _ (Submodule.mem_sup_left hs) (Submodule.mem_sup_right hc)))
      (Submodule.mem_sup_right hu)

/-- Negative sharpness witness for `IsDirectSum3`. -/
theorem not_isDirectSum3_overlapping :
    ¬ IsDirectSum3 witnessEs (witnessEs ⊔ witnessEc) witnessEu := fun h ↦ by
  have hmem : EuclideanSpace.single 2 (1 : ℝ) ∈ witnessEs ⊓ ((witnessEs ⊔ witnessEc) ⊔ witnessEu) :=
    ⟨Submodule.subset_span (Set.mem_singleton _),
      Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))⟩
  rw [h.1] at hmem; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hmem

private lemma revOrderedMatProd_const_witnessDiag (n : ℕ) :
    revOrderedMatProd (fun _ ↦ witnessDiagMatrix) 0 n = witnessDiagMatrix ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ k ih => rw [revOrderedMatProd_succ_of_le _ (Nat.zero_le k), ih, pow_succ']

private lemma toLpLin_witnessDiagMatrix_pow_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    (Matrix.toLpLin 2 2 (witnessDiagMatrix ^ n) x) i =
      (if i = 0 then (2 : ℝ) ^ n else if i = 1 then 1 else (2⁻¹ : ℝ) ^ n) * x i := by
  have hpow : witnessDiagMatrix ^ n =
      Matrix.diagonal (fun j : Fin 3 ↦ if j = 0 then (2 : ℝ) ^ n else if j = 1 then 1 else
        (2⁻¹ : ℝ) ^ n) := by
    rw [witnessDiagMatrix_def, Matrix.diagonal_pow]; congr 1; ext j; fin_cases j <;> simp
  rw [hpow, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal]

private lemma toLpLin_witnessDiagMatrix_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (Matrix.toLpLin 2 2 witnessDiagMatrix x) i =
      (if i = 0 then (2 : ℝ) else if i = 1 then 1 else 2⁻¹) * x i := by
  simpa only [pow_one] using toLpLin_witnessDiagMatrix_pow_apply 1 x i

/-- Exact invariance of `(witnessEs, witnessEc, witnessEu)` under `witnessDiagMatrix`. -/
theorem isInvariantDirectSumSplitting_finThree :
    IsInvariantDirectSumSplitting (fun _ ↦ Matrix.toLpLin 2 2 witnessDiagMatrix)
      (fun _ ↦ witnessEs) (fun _ ↦ witnessEc) (fun _ ↦ witnessEu) := by
  refine ⟨fun _ ↦ isDirectSum3_finThree, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨(2 : ℝ) • x, witnessEs.smul_mem 2 hx, ?_⟩⟩
    · rw [← hyx]; simp only [SetLike.mem_coe, witnessEs_mem_iff] at hy ⊢
      exact ⟨by rw [toLpLin_witnessDiagMatrix_apply, hy.1, mul_zero],
        by rw [toLpLin_witnessDiagMatrix_apply, hy.2, mul_zero]⟩
    · obtain ⟨hx0, hx1⟩ := (witnessEs_mem_iff x).mp hx
      ext i; rw [toLpLin_witnessDiagMatrix_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [hx0, hx1]
  · ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
    · rw [← hyx]; simp only [SetLike.mem_coe, witnessEc_mem_iff] at hy ⊢
      exact ⟨by rw [toLpLin_witnessDiagMatrix_apply, hy.1, mul_zero],
        by rw [toLpLin_witnessDiagMatrix_apply, hy.2, mul_zero]⟩
    · obtain ⟨hx0, hx2⟩ := (witnessEc_mem_iff x).mp hx
      ext i; rw [toLpLin_witnessDiagMatrix_apply]; fin_cases i <;> simp [hx0, hx2]
  · ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨(2⁻¹ : ℝ) • x, witnessEu.smul_mem 2⁻¹ hx, ?_⟩⟩
    · rw [← hyx]; simp only [SetLike.mem_coe, witnessEu_mem_iff] at hy ⊢
      exact ⟨by rw [toLpLin_witnessDiagMatrix_apply, hy.1, mul_zero],
        by rw [toLpLin_witnessDiagMatrix_apply, hy.2, mul_zero]⟩
    · obtain ⟨hx1, hx2⟩ := (witnessEu_mem_iff x).mp hx
      ext i; rw [toLpLin_witnessDiagMatrix_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [hx1, hx2]

/-- Exact operator norm of the `n`-step cocycle for `witnessDiagMatrix` equals `2 ^ n`. -/
theorem opNorm_witnessDiag_prod (n : ℕ) :
    ‖(Matrix.toLpLin 2 2
        (revOrderedMatProd (fun _ ↦ witnessDiagMatrix) 0 n)).toContinuousLinearMap‖ =
      (2 : ℝ) ^ n := by
  let T := (Matrix.toLpLin 2 2
    (revOrderedMatProd (fun _ ↦ witnessDiagMatrix) 0 n)).toContinuousLinearMap
  have hpow_le : ∀ i : Fin 3,
      |(if i = 0 then (2 : ℝ) ^ n else if i = 1 then 1 else (2⁻¹ : ℝ) ^ n)| ≤ (2 : ℝ) ^ n := by
    intro i; fin_cases i
    · exact (abs_of_nonneg (pow_nonneg zero_le_two n)).le
    · change |(1 : ℝ)| ≤ (2 : ℝ) ^ n; simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · change |(2⁻¹ : ℝ) ^ n| ≤ (2 : ℝ) ^ n
      rw [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n)]
      exact (pow_le_one₀ (by norm_num) (by norm_num)).trans
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hle : ‖T‖ ≤ (2 : ℝ) ^ n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg zero_le_two n) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg zero_le_two n) (norm_nonneg _)),
      EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [T, LinearMap.coe_toContinuousLinearMap', revOrderedMatProd_const_witnessDiag,
      toLpLin_witnessDiagMatrix_pow_apply, Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hpow_le i) 2) (sq_nonneg _)
  have hge : (2 : ℝ) ^ n ≤ ‖T‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hTe₀ : T e₀ = (2 : ℝ) ^ n • e₀ := by
      ext i
      simp only [T, LinearMap.coe_toContinuousLinearMap', revOrderedMatProd_const_witnessDiag,
        toLpLin_witnessDiagMatrix_pow_apply, PiLp.smul_apply, smul_eq_mul, e₀]
      fin_cases i <;> simp
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    simpa [he₀, hTe₀, norm_smul] using T.le_opNorm e₀
  exact le_antisymm hle hge

/-- Positive `[Nontrivial]` witness for `PaperLib.Dynamics.SatisfiesZorichGenericCondition`. -/
theorem satisfiesZorichGenericCondition_witnessDiagMatrix :
    Nontrivial (EuclideanSpace ℝ (Fin 3)) ∧
      SatisfiesZorichGenericCondition (𝒜 := Fin 3) (fun n ↦ 2 * n) (fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ (Matrix.toLpLin 2 2 witnessDiagMatrix).toContinuousLinearMap)
        (fun n ↦ (Matrix.toLpLin 2 2
          (revOrderedMatProd (fun _ ↦ witnessDiagMatrix) 0 n)).toContinuousLinearMap)
        witnessEc := by
  refine ⟨nontrivial_euclideanSpace_fin_three,
    satisfiesZorichGenericCondition_of_five ?_ ?_ ?_ ?_ ?_⟩
  · exact ⟨2, by norm_num, fun n _ ↦ by push_cast; linarith⟩
  · exact ⟨1 / 2, by norm_num, fun _ _ _ ↦ by norm_num⟩
  · refine ⟨2, by norm_num, fun n _ ↦ ?_⟩
    let Tc := ((Matrix.toLpLin 2 2
      (revOrderedMatProd (fun _ ↦ witnessDiagMatrix) 0 n)).toContinuousLinearMap).comp
        witnessEc.subtypeL
    have hTc : ∀ x : witnessEc, Tc x = x.1 := fun x ↦ by
      obtain ⟨hx0, hx2⟩ := (witnessEc_mem_iff x.1).mp x.2
      ext i; simp only [Tc, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Submodule.subtypeL_apply, revOrderedMatProd_const_witnessDiag,
        toLpLin_witnessDiagMatrix_pow_apply]; fin_cases i <;> simp [hx0, hx2]
    have hle : ‖Tc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x ↦ by rw [hTc x, one_mul]; rfl
    have hge : 1 ≤ ‖Tc‖ := by
      let e₁ : witnessEc := ⟨EuclideanSpace.single 1 1, Submodule.subset_span (Set.mem_singleton _)⟩
      have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
      have hnorm : ‖Tc e₁‖ = 1 := by rw [hTc e₁]; simpa [AddSubgroupClass.coe_norm] using he₁
      simpa [he₁, hnorm] using Tc.le_opNorm e₁
    exact ⟨by linarith, hle.trans_lt (by norm_num)⟩
  · refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    rw [opNorm_witnessDiag_prod n, Real.log_pow]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_eq (by norm_num)
    rw [div_lt_iff₀ hn0, one_mul, mul_comm]
    exact (mul_lt_mul_of_pos_right hlog2 hn0).trans_eq (one_mul _)
  · refine fun τ hτ ↦ ⟨2, by norm_num, fun n _ ↦ ?_⟩
    have hstep : ‖(Matrix.toLpLin 2 2 witnessDiagMatrix).toContinuousLinearMap‖ = 2 := by
      simpa only [revOrderedMatProd_one_step, pow_one] using opNorm_witnessDiag_prod 1
    rw [hstep, opNorm_witnessDiag_prod n]
    linarith [Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) hτ.le]

/-- **Negative Sharpness Witness for Generic Zorich Conditions**:
`witnessDiagMatrix` has `‖T_{0, n}‖ = 2 ^ n`, violating `‖T_{0, n}‖ ≤ C' * exp (n * τ)` at
`τ = Real.log 2 / 2`. -/
theorem not_forall_opNorm_le_exp_of_witnessDiagMatrix :
    ¬ ∃ C' > (0 : ℝ), ∀ n ≥ 1,
      ‖(Matrix.toLpLin 2 2
        (revOrderedMatProd (fun _ ↦ witnessDiagMatrix) 0 n)).toContinuousLinearMap‖ ≤
        C' * Real.exp (n * (Real.log 2 / 2)) := by
  rintro ⟨C', _, hbd⟩
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (n * (Real.log 2 / 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity : 0 < Real.log 2 / 2))
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((htend.eventually_gt_atTop C').and (eventually_ge_atTop 1))
  have hle := hbd N (hN N le_rfl).2
  rw [opNorm_witnessDiag_prod N, show (2 : ℝ) ^ N = Real.exp (N * Real.log 2) by
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul],
    show (N : ℝ) * Real.log 2 = N * (Real.log 2 / 2) + N * (Real.log 2 / 2) by ring,
    Real.exp_add] at hle
  linarith [(mul_le_mul_iff_left₀ (Real.exp_pos ((N : ℝ) * (Real.log 2 / 2)))).mp hle,
    (hN N le_rfl).1]

/-- Concrete nonlinear zoomed branch `t + (1 / 2) ^ (n + 3) * (t ^ 2 - t)`. -/
@[expose] def witnessECBranch (n : ℕ) (_α : Fin 3) (t : ℝ) : ℝ :=
  t + (1 / 2 : ℝ) ^ (n + 3) * (t ^ 2 - t)
lemma witnessECBranch_def (n : ℕ) (α : Fin 3) (t : ℝ) :
    witnessECBranch n α t = t + (1 / 2 : ℝ) ^ (n + 3) * (t ^ 2 - t) := rfl

private lemma witnessECBranch_isZoomC1Close (n : ℕ) (α : Fin 3) :
    IsZoomC1Close (witnessECBranch n α) ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (n + 3)
  have hε_eq : ε = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by dsimp only [ε]; rw [pow_add]; norm_num; ring
  refine ⟨contDiffOn_id.add (contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_id)),
    fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt (witnessECBranch n α) (1 + ε * (2 * t - 1)) (Set.Icc 0 1) t :=
    (hasDerivWithinAt_id t (Set.Icc 0 1)).fun_add
      ((((by simpa using (hasDerivWithinAt_id t (Set.Icc 0 1)).fun_pow 2 :
        HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) (Set.Icc 0 1) t).fun_sub
          (hasDerivWithinAt_id t (Set.Icc 0 1)))).const_mul ε)
  have hdw := hderiv.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
  have hε0 : 0 ≤ ε := by positivity
  rw [← hε_eq]; constructor
  · rw [show witnessECBranch n α t - t = ε * (t ^ 2 - t) by simp [witnessECBranch_def, ε],
      abs_mul, abs_of_nonneg hε0]
    exact (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩) hε0).trans_eq (mul_one _)
  · rw [hdw, add_sub_cancel_left, abs_mul, abs_of_nonneg hε0]
    exact (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩) hε0).trans_eq (mul_one _)

/-- Positive `[Nontrivial]` witness for `PaperLib.Dynamics.SatisfiesECCondition`. -/
theorem satisfiesECCondition_witnessECBranch :
    Nontrivial (EuclideanSpace ℝ (Fin 3)) ∧
      SatisfiesECCondition witnessECBranch
        (fun n ↦ ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n) • EuclideanSpace.single 0 (1 : ℝ))
        (fun _ ↦ witnessEs) (fun _ ↦ witnessEc) (fun _ ↦ witnessEu)
        (fun _ ↦ isDirectSum3_finThree) := by
  refine ⟨nontrivial_euclideanSpace_fin_three, 1 / 8, by norm_num, 1 / 2, by norm_num, fun n ↦ ?_⟩
  have he0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ witnessEu :=
    Submodule.subset_span (Set.mem_singleton _)
  refine ⟨fun α ↦ witnessECBranch_isZoomC1Close n α, ?_, ?_⟩
  · rw [(isDirectSum3_finThree).proj₁_apply_of_mem_trd (witnessEu.smul_mem _ he0), norm_zero]
    positivity
  · rw [(isDirectSum3_finThree).proj₃_apply_of_mem (witnessEu.smul_mem _ he0), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), PiLp.norm_single]; simp

/-- Negative sharpness witness for `PaperLib.Dynamics.SatisfiesECCondition`. -/
theorem not_satisfiesECCondition_const_nonlinear :
    ¬ SatisfiesECCondition (fun _ _ t ↦ t + (t ^ 2 - t)) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
        (fun _ ↦ witnessEs) (fun _ ↦ witnessEc) (fun _ ↦ witnessEu)
        (fun _ ↦ isDirectSum3_finThree) := by
  rintro ⟨C, _, c, hc, hEC⟩
  have htend : Tendsto (fun n : ℕ ↦ C * c ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hzoom := ((hEC N).1 0).2 0 (left_mem_Icc.mpr zero_le_one)
  have hderiv : HasDerivWithinAt (fun t : ℝ ↦ t + (t ^ 2 - t)) 0 (Set.Icc 0 1) 0 := by
    rw [show (fun t : ℝ ↦ t + (t ^ 2 - t)) = fun t : ℝ ↦ t ^ 2 by ext t; ring]
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 1)).fun_pow 2
  have hdw := hderiv.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))
  rw [hdw, zero_sub, abs_neg, abs_one] at hzoom; linarith [hzoom.2, hN N le_rfl]
end ZorichWitnesses

end PaperLib.Dynamics
end
