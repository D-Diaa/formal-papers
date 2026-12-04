/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SymmetricAdjoint

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Matrix Lax Equations, Power Commutators, Trace First Integrals, and 2×2 Lax Pairs

Entrywise differentiation of matrix-valued functions, the matrix Lax equation
`L'(t) = [L(t), M(t)] = L(t) M(t) - M(t) L(t)` expressed via `Matrix.adCommutator`,
isospectral eigenvector compatibility, preservation of the Lax equation under matrix powers,
conservation of trace first integrals `tr(L(t)^k)` and `tr(L(t)^k) / k!` along convex real
intervals, and explicit traceless symmetric `2×2` Lax pairs with non-vacuity and non-tautology
witnesses.

## Main declarations

- `Matrix.HasEntryDerivAt`, `Matrix.hasEntryDerivAt_iff`, `Matrix.HasEntryDerivAt.apply`,
  `Matrix.HasEntryDerivAt.congr_deriv`, `Matrix.HasEntryDerivAt.const`,
  `Matrix.HasEntryDerivAt.add`, `Matrix.HasEntryDerivAt.sub`, `Matrix.HasEntryDerivAt.neg`,
  `Matrix.HasEntryDerivAt.smul`, `Matrix.HasEntryDerivAt.const_smul`,
  `Matrix.HasEntryDerivAt.transpose`, `Matrix.HasEntryDerivAt.mul`,
  `Matrix.HasEntryDerivAt.pow`, `Matrix.HasEntryDerivAt.trace`,
  `Matrix.HasEntryDerivAt.mulVec`, `Matrix.HasEntryDerivAt.of_hasDerivAt`,
  `Matrix.HasEntryDerivAt.hasDerivAt`, `Matrix.hasEntryDerivAt_iff_hasDerivAt`
- `Matrix.IsLaxPairAt`, `Matrix.isLaxPairAt_iff`, `Matrix.isLaxPair_mulVec_zero_of_isospectral`,
  `Matrix.hasDerivAt_eigenvector_residual_of_isLaxPairAt`, `Matrix.IsLaxPairAt.pow`,
  `Matrix.IsLaxPairAt.hasDerivAt_trace_pow`,
  `Matrix.IsLaxPairAt.hasDerivAt_trace_pow_div_factorial`,
  `Matrix.trace_pow_eq_of_isLaxPairOn`, `Matrix.trace_pow_div_factorial_eq_of_isLaxPairOn`
- `Matrix.tracelessSymmTwo`, `Matrix.tracelessSymmTwo_def`, `Matrix.skewTwo`,
  `Matrix.skewTwo_def`, `Matrix.trace_tracelessSymmTwo`, `Matrix.isSymm_tracelessSymmTwo`,
  `Matrix.transpose_tracelessSymmTwo`, `Matrix.transpose_skewTwo`, `Matrix.trace_skewTwo`,
  `Matrix.tracelessSymmTwo_sq`, `Matrix.trace_tracelessSymmTwo_sq`,
  `Matrix.trace_tracelessSymmTwo_sq_div_two`, `Matrix.det_tracelessSymmTwo`,
  `Matrix.det_skewTwo`, `Matrix.adCommutator_tracelessSymmTwo_skewTwo`,
  `Matrix.isLaxPairAt_tracelessSymmTwo_skewTwo_iff`,
  `Matrix.isLaxPairAt_tracelessSymmTwo_cos_sin`,
  `Matrix.not_isLaxPairAt_tracelessSymmTwo_id_one_zero`
-/

public section

namespace Matrix

open scoped Matrix

/-! ### Entrywise Matrix Derivatives -/

section EntryDeriv

variable {𝕜 𝕜' l m n ι : Type*} [NontriviallyNormedField 𝕜]

section NormedSpace

variable [NormedAddCommGroup 𝕜'] [NormedSpace 𝕜 𝕜']

/-- A matrix-valued function `A : 𝕜 → Matrix m n 𝕜'` has entrywise derivative `A'` at `t` if
each entry `s ↦ A s i j` has derivative `A' i j` at `t`. -/
def HasEntryDerivAt (A : 𝕜 → Matrix m n 𝕜') (A' : Matrix m n 𝕜') (t : 𝕜) : Prop :=
  ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t

@[simp, grind =]
theorem hasEntryDerivAt_iff {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'} {t : 𝕜} :
    HasEntryDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t :=
  Iff.rfl

/-- Extract the derivative of the `(i, j)` entry from `HasEntryDerivAt`. -/
theorem HasEntryDerivAt.apply {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) (i : m) (j : n) :
    HasDerivAt (fun s ↦ A s i j) (A' i j) t :=
  hA i j

/-- Replace the entrywise derivative matrix by an equal matrix. -/
theorem HasEntryDerivAt.congr_deriv {A : 𝕜 → Matrix m n 𝕜'} {A' B' : Matrix m n 𝕜'}
    {t : 𝕜} (hA : HasEntryDerivAt A A' t) (h : A' = B') : HasEntryDerivAt A B' t :=
  h ▸ hA

/-- Every constant matrix-valued function has entrywise derivative `0`. -/
theorem HasEntryDerivAt.const (C : Matrix m n 𝕜') (t : 𝕜) :
    HasEntryDerivAt (fun _ ↦ C) 0 t :=
  fun i j ↦ hasDerivAt_const t (C i j)

/-- Entrywise derivative of a sum of matrix-valued functions. -/
theorem HasEntryDerivAt.add {A B : 𝕜 → Matrix m n 𝕜'} {A' B' : Matrix m n 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) (hB : HasEntryDerivAt B B' t) :
    HasEntryDerivAt (fun s ↦ A s + B s) (A' + B') t :=
  fun i j ↦ (hA i j).add (hB i j)

/-- Entrywise derivative of a difference of matrix-valued functions. -/
theorem HasEntryDerivAt.sub {A B : 𝕜 → Matrix m n 𝕜'} {A' B' : Matrix m n 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) (hB : HasEntryDerivAt B B' t) :
    HasEntryDerivAt (fun s ↦ A s - B s) (A' - B') t :=
  fun i j ↦ (hA i j).sub (hB i j)

/-- Entrywise derivative of the negation of a matrix-valued function. -/
theorem HasEntryDerivAt.neg {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) : HasEntryDerivAt (fun s ↦ -A s) (-A') t :=
  fun i j ↦ (hA i j).neg

/-- Entrywise derivative of a scalar-multiplied matrix-valued function. -/
theorem HasEntryDerivAt.smul {c : 𝕜 → 𝕜} {c' : 𝕜} {A : 𝕜 → Matrix m n 𝕜'}
    {A' : Matrix m n 𝕜'} {t : 𝕜} (hc : HasDerivAt c c' t) (hA : HasEntryDerivAt A A' t) :
    HasEntryDerivAt (fun s ↦ c s • A s) (c' • A t + c t • A') t :=
  fun i j ↦ (hc.smul (hA i j)).congr_deriv (add_comm _ _)

/-- Entrywise derivative of a constant scalar multiple of a matrix-valued function. -/
theorem HasEntryDerivAt.const_smul (c : 𝕜) {A : 𝕜 → Matrix m n 𝕜'}
    {A' : Matrix m n 𝕜'} {t : 𝕜} (hA : HasEntryDerivAt A A' t) :
    HasEntryDerivAt (fun s ↦ c • A s) (c • A') t :=
  fun i j ↦ (hA i j).const_smul c

/-- Entrywise derivative of the transpose of a matrix-valued function. -/
theorem HasEntryDerivAt.transpose {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) : HasEntryDerivAt (fun s ↦ (A s)ᵀ) A'ᵀ t :=
  fun i j ↦ hA j i

/-- Entrywise differentiability implies differentiability of the matrix trace. -/
theorem HasEntryDerivAt.trace [Fintype ι] {A : 𝕜 → Matrix ι ι 𝕜'}
    {A' : Matrix ι ι 𝕜'} {t : 𝕜} (hA : HasEntryDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).trace) A'.trace t := by
  simpa only [Matrix.trace, Matrix.diag_apply] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hA i i

/-- Entrywise differentiability of a matrix-valued function is equivalent to `HasDerivAt`
in the product (equivalently Frobenius, for finite index types) topology on `Matrix m n 𝕜'`. -/
theorem hasEntryDerivAt_iff_hasDerivAt {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'}
    {t : 𝕜} : HasEntryDerivAt A A' t ↔ HasDerivAt A A' t := by
  simp only [HasEntryDerivAt, HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact (Asymptotics.isLittleOTVS_pi.trans
    (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)).symm

/-- A matrix-valued function satisfying `HasDerivAt` is entrywise differentiable with the
same derivative matrix. -/
theorem HasEntryDerivAt.of_hasDerivAt {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'}
    {t : 𝕜} (hA : HasDerivAt A A' t) : HasEntryDerivAt A A' t :=
  hasEntryDerivAt_iff_hasDerivAt.mpr hA

/-- Convert entrywise differentiability into `HasDerivAt` on `Matrix m n 𝕜'`. -/
theorem HasEntryDerivAt.hasDerivAt {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'}
    {t : 𝕜} (hA : HasEntryDerivAt A A' t) : HasDerivAt A A' t :=
  hasEntryDerivAt_iff_hasDerivAt.mp hA

end NormedSpace

section NormedAlgebra

variable [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- Product rule for entrywise derivatives of matrix products. -/
theorem HasEntryDerivAt.mul [Fintype m] {A : 𝕜 → Matrix l m 𝕜'}
    {B : 𝕜 → Matrix m n 𝕜'} {A' : Matrix l m 𝕜'} {B' : Matrix m n 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) (hB : HasEntryDerivAt B B' t) :
    HasEntryDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : m, A s i k * B s k j)
      (∑ k : m, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hA i k).mul (hB k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Noncommutative Leibniz rule for entrywise derivatives of matrix powers `s ↦ (A s) ^ k`. -/
theorem HasEntryDerivAt.pow [Fintype ι] [DecidableEq ι] {A : 𝕜 → Matrix ι ι 𝕜'}
    {A' : Matrix ι ι 𝕜'} {t : 𝕜} (hA : HasEntryDerivAt A A' t) (k : ℕ) :
    HasEntryDerivAt (fun s ↦ A s ^ k)
      (∑ j ∈ Finset.range k, A t ^ j * A' * A t ^ (k - 1 - j)) t := by
  induction k with
  | zero =>
    simpa only [pow_zero, Finset.range_zero, Finset.sum_empty] using
      HasEntryDerivAt.const (1 : Matrix ι ι 𝕜') t
  | succ k ih =>
    have hmul : HasEntryDerivAt (fun s ↦ A s ^ k * A s)
        ((∑ j ∈ Finset.range k, A t ^ j * A' * A t ^ (k - 1 - j)) * A t + A t ^ k * A') t :=
      ih.mul hA
    refine hmul.congr_deriv ?_
    rw [Finset.sum_range_succ, Finset.sum_mul, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub : k - 1 - j + 1 = k - j := by omega
    rw [Matrix.mul_assoc, ← pow_succ, hsub]

/-- Product rule for entrywise derivatives of matrix-vector products `s ↦ A s *ᵥ ψ s`. -/
theorem HasEntryDerivAt.mulVec [Fintype n] {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'}
    {ψ : 𝕜 → n → 𝕜'} {ψ' : n → 𝕜'} {t : 𝕜}
    (hA : HasEntryDerivAt A A' t) (hψ : ∀ j, HasDerivAt (fun s ↦ ψ s j) (ψ' j) t) :
    ∀ i, HasDerivAt (fun s ↦ (A s *ᵥ ψ s) i) ((A' *ᵥ ψ t + A t *ᵥ ψ') i) t := by
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ j : n, A s i j * ψ s j)
      (∑ j : n, (A' i j * ψ t j + A t i j * ψ' j)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hA i j).mul (hψ j)
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum

end NormedAlgebra

end EntryDeriv

/-! ### Matrix Lax Pair Equations and Trace First Integrals -/

section LaxPair

variable {𝕜 𝕜' ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

section CommRing

variable [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- A pair `(L, M)` of square matrix-valued functions satisfies the Lax pair equation at `t` if
`L'(t) = [L(t), M(t)] = L(t) * M(t) - M(t) * L(t)` entrywise. -/
def IsLaxPairAt (L M : 𝕜 → Matrix ι ι 𝕜') (t : 𝕜) : Prop :=
  HasEntryDerivAt L (adCommutator (L t) (M t)) t

@[simp, grind =]
theorem isLaxPairAt_iff {L M : 𝕜 → Matrix ι ι 𝕜'} {t : 𝕜} :
    IsLaxPairAt L M t ↔ HasEntryDerivAt L (adCommutator (L t) (M t)) t :=
  Iff.rfl

/-- Isospectral compatibility: if `ψ` is an eigenvector curve of `L` for a constant eigenvalue
`lam` solving `ψ'(t) = -M(t) ψ(t)` and `L` has entrywise derivative `L'` at `t`, then
`(L' - [L(t), M(t)]) ψ(t) = 0`. -/
theorem isLaxPair_mulVec_zero_of_isospectral {L M : 𝕜 → Matrix ι ι 𝕜'}
    {L' : Matrix ι ι 𝕜'} {ψ : 𝕜 → ι → 𝕜'} {lam : 𝕜'} {t : 𝕜}
    (heig : ∀ s, L s *ᵥ ψ s = lam • ψ s)
    (hψ : ∀ i, HasDerivAt (fun s ↦ ψ s i) (-(M t *ᵥ ψ t) i) t)
    (hL : HasEntryDerivAt L L' t) :
    (L' - adCommutator (L t) (M t)) *ᵥ ψ t = 0 := by
  ext i
  have hlhs : HasDerivAt (fun s ↦ (L s *ᵥ ψ s) i)
      ((L' *ᵥ ψ t + L t *ᵥ (-(M t *ᵥ ψ t))) i) t :=
    hL.mulVec hψ i
  have hrhs : HasDerivAt (fun s ↦ (L s *ᵥ ψ s) i) (lam * (-(M t *ᵥ ψ t) i)) t :=
    ((hψ i).const_mul lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only
        rw [heig s, Pi.smul_apply, smul_eq_mul])
  have heq : (L' *ᵥ ψ t + L t *ᵥ (-(M t *ᵥ ψ t))) i = lam * (-(M t *ᵥ ψ t) i) :=
    hlhs.unique hrhs
  have hML : (M t * L t) *ᵥ ψ t = lam • (M t *ᵥ ψ t) := by
    rw [← Matrix.mulVec_mulVec, heig t, Matrix.mulVec_smul]
  have hMLi : ((M t * L t) *ᵥ ψ t) i = lam * (M t *ᵥ ψ t) i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hML i
  simp only [Matrix.sub_mulVec, adCommutator_apply, Pi.sub_apply, Pi.zero_apply]
  simp only [Pi.add_apply, Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec] at heq
  rw [hMLi]
  linear_combination heq

/-- Along a Lax pair `(L, M)` at `t`, if `ψ` evolves by `ψ'(t) = -M(t) ψ(t)` and satisfies
`L(t) ψ(t) = lam • ψ(t)`, then `(L(s) - lam • 1) ψ(s)` has derivative `0` at `t`. -/
theorem hasDerivAt_eigenvector_residual_of_isLaxPairAt [DecidableEq ι]
    {L M : 𝕜 → Matrix ι ι 𝕜'} {ψ : 𝕜 → ι → 𝕜'} {lam : 𝕜'} {t : 𝕜}
    (hLM : IsLaxPairAt L M t)
    (hψ : ∀ i, HasDerivAt (fun s ↦ ψ s i) (-(M t *ᵥ ψ t) i) t)
    (heig : L t *ᵥ ψ t = lam • ψ t) :
    ∀ i, HasDerivAt (fun s ↦ ((L s - lam • (1 : Matrix ι ι 𝕜')) *ᵥ ψ s) i) 0 t := by
  have hLsub : HasEntryDerivAt (fun s ↦ L s - lam • (1 : Matrix ι ι 𝕜'))
      (adCommutator (L t) (M t)) t := by
    simpa only [sub_zero] using
      hLM.sub (HasEntryDerivAt.const (lam • (1 : Matrix ι ι 𝕜')) t)
  intro i
  refine (hLsub.mulVec hψ i).congr_deriv ?_
  have hMLi : ((M t * L t) *ᵥ ψ t) i = lam * (M t *ᵥ ψ t) i := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  change (adCommutator (L t) (M t) *ᵥ ψ t +
    (L t - lam • (1 : Matrix ι ι 𝕜')) *ᵥ -(M t *ᵥ ψ t)) i = 0
  simp only [Pi.add_apply, adCommutator_apply, Matrix.sub_mulVec, Matrix.mulVec_neg,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← Matrix.mulVec_mulVec, hMLi]
  ring

/-- Power Lax equation: if `(L, M)` satisfies the Lax equation at `t`, then every power `L ^ k`
satisfies `(L ^ k)'(t) = [L(t) ^ k, M(t)]` entrywise. -/
theorem IsLaxPairAt.pow [DecidableEq ι] {L M : 𝕜 → Matrix ι ι 𝕜'} {t : 𝕜}
    (h : IsLaxPairAt L M t) (k : ℕ) :
    HasEntryDerivAt (fun s ↦ L s ^ k) (adCommutator (L t ^ k) (M t)) t := by
  induction k with
  | zero =>
    simpa only [pow_zero, adCommutator_one_left] using
      HasEntryDerivAt.const (1 : Matrix ι ι 𝕜') t
  | succ k ih =>
    refine (ih.mul h).congr_deriv ?_
    simp only [adCommutator_apply, pow_succ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel

/-- Every power trace `s ↦ tr(L(s) ^ k)` has derivative `0` at a Lax-pair point `t`. -/
theorem IsLaxPairAt.hasDerivAt_trace_pow [DecidableEq ι] {L M : 𝕜 → Matrix ι ι 𝕜'}
    {t : 𝕜} (h : IsLaxPairAt L M t) (k : ℕ) :
    HasDerivAt (fun s ↦ (L s ^ k).trace) 0 t :=
  (h.pow k).trace.congr_deriv (trace_adCommutator (L t ^ k) (M t))

end CommRing

section NormedField

variable [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- Every normalized power trace `s ↦ tr(L(s) ^ k) / k!` has derivative `0` at a Lax-pair
point `t`. -/
theorem IsLaxPairAt.hasDerivAt_trace_pow_div_factorial [DecidableEq ι]
    {L M : 𝕜 → Matrix ι ι 𝕜'} {t : 𝕜} (h : IsLaxPairAt L M t) (k : ℕ) :
    HasDerivAt (fun s ↦ (L s ^ k).trace / (Nat.factorial k : 𝕜')) 0 t :=
  ((h.hasDerivAt_trace_pow k).div_const (Nat.factorial k : 𝕜')).congr_deriv (zero_div _)

end NormedField

section RealConvex

/-- Trace first integrals: if `(L, M)` satisfies the Lax equation at every point of a convex set
`s ⊆ ℝ`, then `t ↦ tr(L(t) ^ k)` is constant on `s`. -/
theorem trace_pow_eq_of_isLaxPairOn [DecidableEq ι] {𝕜' : Type*} [NormedCommRing 𝕜']
    [NormedAlgebra ℝ 𝕜'] {L M : ℝ → Matrix ι ι 𝕜'} {s : Set ℝ} (hs : Convex ℝ s)
    (hLM : ∀ t ∈ s, IsLaxPairAt L M t) (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s)
    (ht₂ : t₂ ∈ s) :
    (L t₁ ^ k).trace = (L t₂ ^ k).trace := by
  have hfd : ∀ t ∈ s,
      HasFDerivWithinAt (fun r ↦ (L r ^ k).trace) (0 : ℝ →L[ℝ] 𝕜') s t := fun t ht ↦ by
    have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : 𝕜') = 0 := by
      ext
      simp
    rw [← h0]
    exact ((hLM t ht).hasDerivAt_trace_pow k).hasFDerivAt.hasFDerivWithinAt
  have hle : ‖(L t₂ ^ k).trace - (L t₁ ^ k).trace‖ ≤ 0 * ‖t₂ - t₁‖ :=
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (fun _ _ ↦ by simp) ht₁ ht₂
  rw [zero_mul] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

/-- Normalized trace first integrals: if `(L, M)` satisfies the Lax equation at every point of a
convex set `s ⊆ ℝ`, then `t ↦ tr(L(t) ^ k) / k!` is constant on `s`. -/
theorem trace_pow_div_factorial_eq_of_isLaxPairOn [DecidableEq ι] {𝕜' : Type*}
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] {L M : ℝ → Matrix ι ι 𝕜'} {s : Set ℝ}
    (hs : Convex ℝ s) (hLM : ∀ t ∈ s, IsLaxPairAt L M t) (k : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (L t₁ ^ k).trace / (Nat.factorial k : 𝕜') =
      (L t₂ ^ k).trace / (Nat.factorial k : 𝕜') :=
  congrArg (· / (Nat.factorial k : 𝕜')) (trace_pow_eq_of_isLaxPairOn hs hLM k ht₁ ht₂)

end RealConvex

end LaxPair

/-! ### Traceless Symmetric 2×2 Lax Matrices -/

section TracelessSymmTwo

/-- The traceless symmetric `2×2` matrix `[[a, b], [b, -a]]`. -/
def tracelessSymmTwo {R : Type*} [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | 1, 1 => -a

theorem tracelessSymmTwo_def {R : Type*} [Neg R] (a b : R) :
    tracelessSymmTwo a b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => b
      | 1, 1 => -a := by
  rfl

@[simp, grind =]
theorem tracelessSymmTwo_zero_zero {R : Type*} [Neg R] (a b : R) :
    tracelessSymmTwo a b 0 0 = a := by rfl

@[simp, grind =]
theorem tracelessSymmTwo_zero_one {R : Type*} [Neg R] (a b : R) :
    tracelessSymmTwo a b 0 1 = b := by rfl

@[simp, grind =]
theorem tracelessSymmTwo_one_zero {R : Type*} [Neg R] (a b : R) :
    tracelessSymmTwo a b 1 0 = b := by rfl

@[simp, grind =]
theorem tracelessSymmTwo_one_one {R : Type*} [Neg R] (a b : R) :
    tracelessSymmTwo a b 1 1 = -a := by rfl

/-- The skew-symmetric `2×2` matrix `[[0, c], [-c, 0]]`. -/
def skewTwo {R : Type*} [Zero R] [Neg R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => c
    | 1, 0 => -c
    | 1, 1 => 0

theorem skewTwo_def {R : Type*} [Zero R] [Neg R] (c : R) :
    skewTwo c = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => c
      | 1, 0 => -c
      | 1, 1 => 0 := by
  rfl

@[simp, grind =]
theorem skewTwo_zero_zero {R : Type*} [Zero R] [Neg R] (c : R) :
    skewTwo c 0 0 = 0 := by rfl

@[simp, grind =]
theorem skewTwo_zero_one {R : Type*} [Zero R] [Neg R] (c : R) :
    skewTwo c 0 1 = c := by rfl

@[simp, grind =]
theorem skewTwo_one_zero {R : Type*} [Zero R] [Neg R] (c : R) :
    skewTwo c 1 0 = -c := by rfl

@[simp, grind =]
theorem skewTwo_one_one {R : Type*} [Zero R] [Neg R] (c : R) :
    skewTwo c 1 1 = 0 := by rfl

@[simp, grind =]
theorem tracelessSymmTwo_zero {R : Type*} [AddGroup R] :
    tracelessSymmTwo (0 : R) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem skewTwo_zero {R : Type*} [AddGroup R] :
    skewTwo (0 : R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem transpose_tracelessSymmTwo {R : Type*} [Neg R] (a b : R) :
    (tracelessSymmTwo a b)ᵀ = tracelessSymmTwo a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem isSymm_tracelessSymmTwo {R : Type*} [Neg R] (a b : R) :
    (tracelessSymmTwo a b).IsSymm :=
  transpose_tracelessSymmTwo a b

@[simp, grind =]
theorem trace_tracelessSymmTwo {R : Type*} [AddCommGroup R] (a b : R) :
    (tracelessSymmTwo a b).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp, grind =]
theorem transpose_skewTwo {R : Type*} [AddGroup R] (c : R) :
    (skewTwo c)ᵀ = -skewTwo c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem trace_skewTwo {R : Type*} [AddCommMonoid R] [Neg R] (c : R) :
    (skewTwo c).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The square of `tracelessSymmTwo a b` is the scalar matrix `(a ^ 2 + b ^ 2) • 1`. -/
theorem tracelessSymmTwo_sq {R : Type*} [CommRing R] (a b : R) :
    tracelessSymmTwo a b ^ 2 = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =]
theorem trace_tracelessSymmTwo_sq {R : Type*} [CommRing R] (a b : R) :
    (tracelessSymmTwo a b ^ 2).trace = 2 * (a ^ 2 + b ^ 2) := by
  rw [tracelessSymmTwo_sq, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- Over a field of characteristic different from `2`, `tr((tracelessSymmTwo a b)^2) / 2`
recovers `a ^ 2 + b ^ 2`. -/
theorem trace_tracelessSymmTwo_sq_div_two {R : Type*} [Field R] [NeZero (2 : R)] (a b : R) :
    (tracelessSymmTwo a b ^ 2).trace / 2 = a ^ 2 + b ^ 2 := by
  rw [trace_tracelessSymmTwo_sq, mul_div_cancel_left₀ _ (NeZero.ne (2 : R))]

@[simp, grind =]
theorem det_tracelessSymmTwo {R : Type*} [CommRing R] (a b : R) :
    (tracelessSymmTwo a b).det = -(a ^ 2 + b ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [tracelessSymmTwo_zero_zero, tracelessSymmTwo_zero_one, tracelessSymmTwo_one_zero,
    tracelessSymmTwo_one_one]
  ring

@[simp, grind =]
theorem det_skewTwo {R : Type*} [CommRing R] (c : R) :
    (skewTwo c).det = c ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [skewTwo_zero_zero, skewTwo_zero_one, skewTwo_one_zero, skewTwo_one_one]
  ring

/-- Explicit commutator formula `[tracelessSymmTwo a b, skewTwo c]`. -/
@[grind =]
theorem adCommutator_tracelessSymmTwo_skewTwo {R : Type*} [CommRing R] (a b c : R) :
    adCommutator (tracelessSymmTwo a b) (skewTwo c) =
      tracelessSymmTwo (-2 * b * c) (2 * a * c) := by
  ext i j
  rw [adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Characterization of the `2×2` traceless symmetric Lax pair equation as a coupled first-order
system for `a` and `b`. -/
theorem isLaxPairAt_tracelessSymmTwo_skewTwo_iff {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] {a b c : 𝕜 → 𝕜'} {t : 𝕜} :
    IsLaxPairAt (fun s ↦ tracelessSymmTwo (a s) (b s)) (fun s ↦ skewTwo (c s)) t ↔
      HasDerivAt a (-2 * b t * c t) t ∧ HasDerivAt b (2 * a t * c t) t := by
  rw [isLaxPairAt_iff, adCommutator_tracelessSymmTwo_skewTwo, hasEntryDerivAt_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 0, by simpa using h 0 1⟩
  · rintro ⟨ha, hb⟩ i j
    fin_cases i <;> fin_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hb
    · simpa using ha.fun_neg

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive witness: the harmonic oscillator `a(t) = cos t`, `b(t) = sin t`, `c(t) = 1 / 2`
satisfies the `2×2` traceless symmetric Lax equation at every `t : ℝ`. -/
theorem isLaxPairAt_tracelessSymmTwo_cos_sin (t : ℝ) :
    IsLaxPairAt (fun s ↦ tracelessSymmTwo (Real.cos s) (Real.sin s))
      (fun _ ↦ skewTwo (1 / 2 : ℝ)) t := by
  rw [isLaxPairAt_tracelessSymmTwo_skewTwo_iff]
  refine ⟨(Real.hasDerivAt_cos t).congr_deriv (by ring),
    (Real.hasDerivAt_sin t).congr_deriv (by ring)⟩

/-- Negative witness: `a(t) = t`, `b(t) = 1`, `c(t) = 0` fails the `2×2` Lax equation
at `t = 0`. -/
theorem not_isLaxPairAt_tracelessSymmTwo_id_one_zero :
    ¬ IsLaxPairAt (fun s : ℝ ↦ tracelessSymmTwo s 1) (fun _ ↦ skewTwo (0 : ℝ)) 0 := by
  rw [isLaxPairAt_tracelessSymmTwo_skewTwo_iff]
  rintro ⟨ha, _⟩
  have h10 : (1 : ℝ) = -2 * 1 * 0 := (hasDerivAt_id (0 : ℝ)).unique ha
  norm_num at h10

end TracelessSymmTwo

end Matrix
