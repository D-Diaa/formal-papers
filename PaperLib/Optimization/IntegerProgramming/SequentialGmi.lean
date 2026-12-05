module

public import PaperLib.Optimization.IntegerProgramming.GomoryMixedInteger

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Sequential Gomory Mixed-Integer Cuts and Degree-Exponential Sensitivity Pullbacks

This module develops true sequential `K`-round Gomory mixed-integer (GMI) cutting planes
incorporating continuous nonnegative slack variables from previously added cuts, together with
their dual coordinate packing, uniform exponential norm bounds, discrete cell-tag polynomial
representations, round-by-round Stage-1 hypersurface arrangements, and Stage-2 sensitivity
pullback theorems:

1. **Sequential dual coordinate packing (`Optimization.seqDualDim`, `Optimization.seqCoordEquiv`,
   `Optimization.seqPack`, `Optimization.seqUnpack`)**: packs dependent `K`-round dual multiplier
   tuples `u : ∀ k : Fin K, Fin (m + k.1) → ℝ` (where round `k` has `m` multipliers for the
   original equality constraints and `k` multipliers for the continuous slacks of prior cuts)
   into Euclidean space `Fin (seqDualDim m K) → ℝ` of dimension `K * m + K * (K - 1) / 2`.
2. **True sequential GMI recurrence with continuous slacks (`Optimization.seqGmiStep`,
   `Optimization.seqGmiCuts`)**: applies `Optimization.gmiMixedCut_valid_of_eq` at each round `k`
   on the `(n + k)`-variable system with integer primal variables `x ∈ intPoints (Fin n)` and
   nonnegative continuous slack variables `s j = β_j - α_j ⬝ᵥ x ≥ 0` (`j < k`), eliminating the
   slacks to yield pure `x`-space halfspace cuts `(α_k, β_k)` satisfying
   `Optimization.seqGmiCuts_valid`. At `k = 0`, this agrees identically with
   `(gmiCutLeCoeffs, gmiCutLeRhs)` (`Optimization.seqGmiCuts_zero`).
3. **Exponential coefficient and combination bounds**: for multipliers in `[-U, U]`, every
   cut entry satisfies `|(seqGmiCuts A b u k).1 i| ≤ (1 / 4) * (1 + U) ^ k.1` and
   `|(seqGmiCuts A b u k).2| ≤ (1 / 4) * (1 + U) ^ k.1` (`Optimization.seqGmiCuts_abs_le`),
   bounding `|L_k|` and `|R_{k,i}|` along the entire sequence.
4. **Discrete cell tags, degree-`2^(k+2)-2` polynomial recurrence, and Stage-1/Stage-2 pullback**:
   `Optimization.SeqStepTag`, `Optimization.seqGmiCellPolys`, and `Optimization.seqGmiCutLeSubst`
   represent sequential GMI cuts on each arrangement cell as multivariate polynomials of degree
   `≤ 2 ^ (k.1 + 2) - 2` (`≤ 2 ^ (K + 1) - 2` across `K` rounds). Round-by-round Stage-1
   hypersurfaces `Optimization.seqRoundPolys` and `Optimization.seqFullRoundPolys` (total degree
   `≤ 2 ^ K - 1` and explicit polynomial count bound) certify exact agreement with
   `packCuts (seqGmiCuts A b u)` across sign cells
   (`Optimization.seqGmiCutLeSubst_eval_eq_of_sign_eq`,
   `Optimization.image_signCell_seqGmi_overlay_subset`).
5. **Concrete `K = 2` sequential separation witness on `Fin 2`**:
   `Optimization.seqGmi_separates_fin_two` exercises a negative continuous slack multiplier
   `w_{1,0} = -2 < 0` in round 1 on `2 x₀ + x₁ = 3` (`x ≥ 0`), separating `![3 / 2, 0]` while
   preserving validity on all nonnegative integer solutions.

## Main declarations

- `Optimization.seqDualDim`, `Optimization.seqCoordEquiv`, `Optimization.seqCoordVar`,
  `Optimization.seqPackEquiv`, `Optimization.seqPack`, `Optimization.seqUnpack`: sequential dual
  parameter packing.
- `Optimization.seqGmiStep`, `Optimization.seqGmiCuts`, `Optimization.seqGmiCuts_zero`,
  `Optimization.seqGmiStep_valid`, `Optimization.seqGmiCuts_valid`,
  `Optimization.seqGmiCuts_abs_le`: sequential GMI cut operator, slack-elimination validity, and
  `(1 + U)^k / 4` coefficient bounds.
- `Optimization.SeqStepTag`, `Optimization.seqTagAt`, `Optimization.seqLPoly`,
  `Optimization.seqRPoly`, `Optimization.seqGmiCellPolys`, `Optimization.seqGmiCutLeSubst`,
  `Optimization.totalDegree_seqGmiCellPolys_le`, `Optimization.totalDegree_seqGmiCutLeSubst_le`,
  `Optimization.totalDegree_bind₁_seqGmi_le`: cell-wise polynomial representation and exponential
  degree bounds.
- `Optimization.seqRoundPolys`, `Optimization.seqFullRoundList`, `Optimization.seqFullRoundPolys`,
  `Optimization.seqFullRoundPolys_totalDegree_le`, `Optimization.seqFullRoundList_length_le`,
  `Optimization.seqGmiCutLeSubst_eval_eq_of_sign_eq`,
  `Optimization.seqGmiCutLeSubst_eval_eq_of_mem_signCell`,
  `Optimization.image_signCell_seqGmi_overlay_subset`: Stage-1 sequential hypersurfaces and
  Stage-2 sensitivity pullback.
- `Optimization.seqGmi_separates_fin_two`: concrete `K = 2`, `Fin 2` sequential witness.
-/

@[expose] public section

open scoped Matrix
open PaperLib.Matrix (vecL1Norm vecL1Norm_def vecL1Norm_nonneg)

namespace Optimization

private lemma totalDegree_sub_le'' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul R q]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le _ _))

private lemma totalDegree_one_sub_le' {σ : Type*} (p : MvPolynomial σ ℝ) :
    (1 - p).totalDegree ≤ max 0 p.totalDegree := by
  have h1 : (1 : MvPolynomial σ ℝ).totalDegree = 0 := by
    simpa only [map_one] using MvPolynomial.totalDegree_C (1 : ℝ)
  exact (totalDegree_sub_le'' 1 p).trans (by rw [h1])

/-! ### Sequential Dual Parameter Packing -/

section SeqDualPack

/-- Ambient Euclidean dimension `∑ k < K, (m + k)` of `K` sequential dual multiplier vectors. -/
def seqDualDim (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => seqDualDim m k + (m + k)

lemma seqDualDim_def (m K : ℕ) : seqDualDim m K = ∑ k : Fin K, (m + k.1) := by
  induction K with
  | zero => simp [seqDualDim]
  | succ k ih => rw [seqDualDim, ih, Fin.sum_univ_castSucc]; simp

@[simp] lemma seqDualDim_zero (m : ℕ) : seqDualDim m 0 = 0 := rfl

@[simp] lemma seqDualDim_succ (m k : ℕ) : seqDualDim m (k + 1) = seqDualDim m k + (m + k) := rfl

lemma seqDualDim_one (m : ℕ) : seqDualDim m 1 = m := by simp

/-- Exact quadratic dimension identity `2 * seqDualDim m K + K = K * (2 * m + K)`. -/
theorem two_mul_seqDualDim_add (m K : ℕ) : 2 * seqDualDim m K + K = K * (2 * m + K) := by
  induction K with
  | zero => simp
  | succ k ih => rw [seqDualDim_succ]; linarith

/-- Splitting equivalence peeling the last round `Fin (m + K)` from
`(k : Fin (K + 1)) × Fin (m + k)`. -/
def seqSplitEquiv (m K : ℕ) :
    ((k : Fin (K + 1)) × Fin (m + k.1)) ≃ ((k : Fin K) × Fin (m + k.1)) ⊕ Fin (m + K) where
  toFun p := Fin.lastCases (motive := fun k ↦ Fin (m + k.1) →
    ((k' : Fin K) × Fin (m + k'.1)) ⊕ Fin (m + K))
      (fun q ↦ Sum.inr q) (fun k' q ↦ Sum.inl ⟨k', q⟩) p.1 p.2
  invFun := Sum.elim (fun p ↦ ⟨p.1.castSucc, p.2⟩) (fun q ↦ ⟨Fin.last K, q⟩)
  left_inv p := by
    rcases p with ⟨k, q⟩
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k (motive := fun k ↦
      ∀ q : Fin (m + k.1), Sum.elim (fun p : (k' : Fin K) × Fin (m + k'.1) ↦
        (⟨p.1.castSucc, p.2⟩ : (j : Fin (K + 1)) × Fin (m + j.1)))
        (fun q ↦ ⟨Fin.last K, q⟩)
        (Fin.lastCases (motive := fun k ↦ Fin (m + k.1) →
          ((k' : Fin K) × Fin (m + k'.1)) ⊕ Fin (m + K))
          (fun q ↦ Sum.inr q) (fun k' q ↦ Sum.inl ⟨k', q⟩) k q) = ⟨k, q⟩) q
    · intro q'; simp
    · intro q'; simp
  right_inv s := by rcases s with ⟨k', q⟩ | q <;> simp

/-- Equivalence indexing sequential dual coordinates `(k, q)` into `Fin (seqDualDim m K)`. -/
def seqCoordEquiv (m : ℕ) : (K : ℕ) → ((k : Fin K) × Fin (m + k.1)) ≃ Fin (seqDualDim m K)
  | 0 =>
    { toFun := fun ⟨k, _⟩ ↦ k.elim0, invFun := fun idx ↦ idx.elim0
      left_inv := fun ⟨k, _⟩ ↦ k.elim0, right_inv := fun idx ↦ idx.elim0 }
  | k + 1 => (seqSplitEquiv m k).trans
      ((Equiv.sumCongr (seqCoordEquiv m k) (Equiv.refl _)).trans finSumFinEquiv)

lemma seqCoordEquiv_succ_castSucc (m k : ℕ) (j : Fin k) (q : Fin (m + j.1)) :
    seqCoordEquiv m (k + 1) ⟨j.castSucc, q⟩ =
      finSumFinEquiv (Sum.inl (seqCoordEquiv m k ⟨j, q⟩)) := by
  simp only [seqCoordEquiv, seqSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    Fin.lastCases_castSucc]; rfl

lemma seqCoordEquiv_succ_last (m k : ℕ) (q : Fin (m + k)) :
    seqCoordEquiv m (k + 1) ⟨Fin.last k, q⟩ = finSumFinEquiv (Sum.inr q) := by
  simp only [seqCoordEquiv, seqSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    Fin.lastCases_last]; rfl

/-- Sequential coordinate index `Fin (seqDualDim m K)` for round `k` and constraint `q`. -/
def seqCoordVar {m K : ℕ} (k : Fin K) (q : Fin (m + k.1)) : Fin (seqDualDim m K) :=
  seqCoordEquiv m K ⟨k, q⟩

lemma seqCoordVar_def {m K : ℕ} (k : Fin K) (q : Fin (m + k.1)) :
    seqCoordVar k q = seqCoordEquiv m K ⟨k, q⟩ := rfl

lemma seqCoordVar_inj {m K : ℕ} {k₁ k₂ : Fin K} {q₁ : Fin (m + k₁.1)} {q₂ : Fin (m + k₂.1)}
    (h : seqCoordVar k₁ q₁ = seqCoordVar k₂ q₂) :
    (⟨k₁, q₁⟩ : (k : Fin K) × Fin (m + k.1)) = ⟨k₂, q₂⟩ :=
  (seqCoordEquiv m K).injective h

/-- Equivalence packing `K` sequential dual vectors into `Fin (seqDualDim m K) → ℝ`. -/
def seqPackEquiv (m K : ℕ) :
    (∀ k : Fin K, Fin (m + k.1) → ℝ) ≃ (Fin (seqDualDim m K) → ℝ) where
  toFun u idx := let p := (seqCoordEquiv m K).symm idx; u p.1 p.2
  invFun w k q := w (seqCoordVar k q)
  left_inv u := by ext k q; dsimp only [seqCoordVar]; rw [Equiv.symm_apply_apply]
  right_inv w := by
    ext idx; obtain ⟨⟨k, q⟩, rfl⟩ := (seqCoordEquiv m K).surjective idx
    dsimp only [seqCoordVar]; rw [Equiv.symm_apply_apply]

/-- Pack a dependent tuple of `K` sequential dual multipliers into `Fin (seqDualDim m K) → ℝ`. -/
def seqPack {m K : ℕ} (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) : Fin (seqDualDim m K) → ℝ :=
  seqPackEquiv m K u

/-- Unpack `w : Fin (seqDualDim m K) → ℝ` into `K` sequential dual multiplier vectors. -/
def seqUnpack {m K : ℕ} (w : Fin (seqDualDim m K) → ℝ) : ∀ k : Fin K, Fin (m + k.1) → ℝ :=
  (seqPackEquiv m K).symm w

lemma seqPack_def {m K : ℕ} (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqPack u = seqPackEquiv m K u := rfl

lemma seqUnpack_def {m K : ℕ} (w : Fin (seqDualDim m K) → ℝ) :
    seqUnpack w = (seqPackEquiv m K).symm w := rfl

@[simp] lemma seqPack_seqUnpack {m K : ℕ} (w : Fin (seqDualDim m K) → ℝ) :
    seqPack (seqUnpack w) = w := (seqPackEquiv m K).apply_symm_apply w

@[simp] lemma seqUnpack_seqPack {m K : ℕ} (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqUnpack (seqPack u) = u := (seqPackEquiv m K).symm_apply_apply u

@[simp, grind =] lemma seqPack_apply {m K : ℕ} (u : ∀ k : Fin K, Fin (m + k.1) → ℝ)
    (k : Fin K) (q : Fin (m + k.1)) : seqPack u (seqCoordVar k q) = u k q := by
  change u ((seqCoordEquiv m K).symm (seqCoordEquiv m K ⟨k, q⟩)).1
    ((seqCoordEquiv m K).symm (seqCoordEquiv m K ⟨k, q⟩)).2 = u k q
  rw [Equiv.symm_apply_apply]

@[simp, grind =] lemma seqUnpack_apply {m K : ℕ} (w : Fin (seqDualDim m K) → ℝ)
    (k : Fin K) (q : Fin (m + k.1)) : seqUnpack w k q = w (seqCoordVar k q) := rfl

lemma seqPack_mem_box_iff {m K : ℕ} {U : ℝ} (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    (seqPack u ∈ Set.pi Set.univ fun _ : Fin (seqDualDim m K) ↦ Set.Icc (-U) U) ↔
      ∀ k : Fin K, ∀ q : Fin (m + k.1), |u k q| ≤ U := by
  refine ⟨fun hu k q ↦ abs_le.mpr ?_, fun hu idx _ ↦ ?_⟩
  · simpa [seqPack_apply] using hu (seqCoordVar k q) (Set.mem_univ _)
  · obtain ⟨⟨k, q⟩, rfl⟩ := (seqCoordEquiv m K).surjective idx
    change seqPack u (seqCoordVar k q) ∈ Set.Icc (-U) U
    rw [seqPack_apply]; exact abs_le.mp (hu k q)

end SeqDualPack

/-! ### Sequential GMI Cuts with Continuous Slack Variables -/

section SeqGmiCuts

/-- Combined RHS linear functional `u_k^T [b; prev.2]` at round `k`. -/
def seqStepL {m n k : ℕ} (b : Fin m → ℝ) (prev : Fin k → (Fin n → ℝ) × ℝ)
    (uk : Fin (m + k) → ℝ) : ℝ :=
  (∑ r : Fin m, uk (Fin.castAdd k r) * b r) + ∑ j : Fin k, uk (Fin.natAdd m j) * (prev j).2

lemma seqStepL_def {m n k : ℕ} (b : Fin m → ℝ) (prev : Fin k → (Fin n → ℝ) × ℝ)
    (uk : Fin (m + k) → ℝ) :
    seqStepL b prev uk = (∑ r : Fin m, uk (Fin.castAdd k r) * b r) +
      ∑ j : Fin k, uk (Fin.natAdd m j) * (prev j).2 := rfl

/-- Combined `i`-th column linear functional `u_k^T [A.col i; prev.1 i]` at round `k`. -/
def seqStepR {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (prev : Fin k → (Fin n → ℝ) × ℝ)
    (uk : Fin (m + k) → ℝ) (i : Fin n) : ℝ :=
  (∑ r : Fin m, uk (Fin.castAdd k r) * A r i) + ∑ j : Fin k, uk (Fin.natAdd m j) * (prev j).1 i

lemma seqStepR_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (prev : Fin k → (Fin n → ℝ) × ℝ)
    (uk : Fin (m + k) → ℝ) (i : Fin n) :
    seqStepR A prev uk i = (∑ r : Fin m, uk (Fin.castAdd k r) * A r i) +
      ∑ j : Fin k, uk (Fin.natAdd m j) * (prev j).1 i := rfl

/-- Single sequential GMI step taking previous halfspace cuts `prev : Fin k → (Fin n → ℝ) × ℝ`
and round multiplier `uk : Fin (m + k) → ℝ`, introducing continuous slacks `s_j = β_j - α_j ⬝ᵥ x`
and eliminating them via the mixed-integer GMI formula into a halfspace cut `(α_k, β_k)`. -/
noncomputable def seqGmiStep {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Fin k → (Fin n → ℝ) × ℝ) (uk : Fin (m + k) → ℝ) : (Fin n → ℝ) × ℝ :=
  let f₀ := Int.fract (seqStepL b prev uk)
  let γ := fun j : Fin k ↦ gmiMixedClearedContCoeff f₀ (uk (Fin.natAdd m j))
  (fun i ↦ (∑ j : Fin k, γ j * (prev j).1 i) -
      gmiClearedCoeff f₀ (Int.fract (seqStepR A prev uk i)),
    (∑ j : Fin k, γ j * (prev j).2) - gmiClearedRhs f₀)

lemma seqGmiStep_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Fin k → (Fin n → ℝ) × ℝ) (uk : Fin (m + k) → ℝ) :
    seqGmiStep A b prev uk =
      let f₀ := Int.fract (seqStepL b prev uk)
      let γ := fun j : Fin k ↦ gmiMixedClearedContCoeff f₀ (uk (Fin.natAdd m j))
      (fun i ↦ (∑ j : Fin k, γ j * (prev j).1 i) -
          gmiClearedCoeff f₀ (Int.fract (seqStepR A prev uk i)),
        (∑ j : Fin k, γ j * (prev j).2) - gmiClearedRhs f₀) := rfl

/-- When `k = 0`, `seqGmiStep` reduces identically to
`(gmiCutLeCoeffs A b uk, gmiCutLeRhs b uk)`. -/
theorem seqGmiStep_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Fin 0 → (Fin n → ℝ) × ℝ) (uk : Fin (m + 0) → ℝ) :
    seqGmiStep A b prev uk = (gmiCutLeCoeffs A b uk, gmiCutLeRhs b uk) := by
  have hL : seqStepL b prev uk = uk ⬝ᵥ b := by simp [seqStepL_def, dotProduct]
  have hR (i : Fin n) : seqStepR A prev uk i = uk ⬝ᵥ A.col i := by
    simp [seqStepR_def, dotProduct]
  ext i
  · simp [seqGmiStep_def, hL, hR, gmiCutLeCoeffs_apply, gmiCutCoeffs_apply]
  · simp [seqGmiStep_def, hL, gmiCutLeRhs_def, gmiCutRhs_def]

/-- Single-step validity of `seqGmiStep` via `gmiMixedCut_valid_of_eq` with `k` continuous
nonnegative slack variables `s j = (prev j).2 - (prev j).1 ⬝ᵥ x`. -/
theorem seqGmiStep_valid {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Fin k → (Fin n → ℝ) × ℝ) (uk : Fin (m + k) → ℝ) {x : Fin n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ intPoints (Fin n))
    (hprev : ∀ j : Fin k, (prev j).1 ⬝ᵥ x ≤ (prev j).2) :
    (seqGmiStep A b prev uk).1 ⬝ᵥ x ≤ (seqGmiStep A b prev uk).2 := by
  classical
  let s : Fin k → ℝ := fun j ↦ (prev j).2 - (prev j).1 ⬝ᵥ x
  let M : Matrix (Fin (m + k)) (Fin n ⊕ Fin k) ℝ := Matrix.of
    (Fin.append (fun r ↦ Sum.elim (A r) 0) (fun j ↦ Sum.elim (prev j).1 (Pi.single j 1)))
  let rhs : Fin (m + k) → ℝ := Fin.append b (fun j ↦ (prev j).2)
  let y : Fin n ⊕ Fin k → ℝ := Sum.elim x s
  have hMy : M *ᵥ y = rhs := by
    ext q; refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) q
    · have hAxr := congrFun hAx r
      simp only [M, y, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Fin.append_left, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      simpa [Matrix.mulVec, dotProduct] using hAxr
    · simp only [M, y, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Fin.append_right, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [s, dotProduct]
  have hy0 : 0 ≤ y := fun q ↦ Sum.casesOn q (fun i ↦ hx0 i) (fun j ↦ sub_nonneg.mpr (hprev j))
  have hy_mix : y ∈ mixedIntPoints (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin k)) := by
    rw [mem_mixedIntPoints_iff]; rintro q ⟨i, rfl⟩; exact (mem_intPoints_iff.mp hxint) i
  have hvalid := gmiMixedCut_valid_of_eq M rhs (Set.range Sum.inl) uk hMy hy0 hy_mix
  have hurhs : uk ⬝ᵥ rhs = seqStepL b prev uk := by
    rw [dotProduct, Fin.sum_univ_add, seqStepL_def]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by simp [rhs]
  have huinl (i : Fin n) : uk ⬝ᵥ M.col (Sum.inl i) = seqStepR A prev uk i := by
    rw [dotProduct, Fin.sum_univ_add, seqStepR_def]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by simp [M]
  have huinr (j : Fin k) : uk ⬝ᵥ M.col (Sum.inr j) = uk (Fin.natAdd m j) := by
    rw [dotProduct, Fin.sum_univ_add]
    have h1 : ∑ r : Fin m, uk (Fin.castAdd k r) * M.col (Sum.inr j) (Fin.castAdd k r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [M]
    have h2 : ∑ j' : Fin k, uk (Fin.natAdd m j') * M.col (Sum.inr j) (Fin.natAdd m j') =
        uk (Fin.natAdd m j) := by simp [M, Pi.single_apply]
    rw [h1, h2, zero_add]
  rw [gmiCutRhs_def, hurhs] at hvalid
  have hdot : gmiMixedCutCoeffs M rhs (Set.range Sum.inl) uk ⬝ᵥ y =
      (∑ i : Fin n, gmiClearedCoeff (Int.fract (seqStepL b prev uk))
          (Int.fract (seqStepR A prev uk i)) * x i) +
        ∑ j : Fin k, gmiMixedClearedContCoeff (Int.fract (seqStepL b prev uk))
          (uk (Fin.natAdd m j)) * s j := by
    rw [dotProduct, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : Sum.inl i ∈ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin k) := ⟨i, rfl⟩
      simp [gmiMixedCutCoeffs_apply, hi, hurhs, huinl i, y]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : Sum.inr j ∉ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin k) := by rintro ⟨i, h⟩; cases h
      simp [gmiMixedCutCoeffs_apply, hj, hurhs, huinr j, y]
  rw [hdot] at hvalid
  have hs_expand : ∑ j : Fin k, gmiMixedClearedContCoeff (Int.fract (seqStepL b prev uk))
        (uk (Fin.natAdd m j)) * s j =
      (∑ j : Fin k, gmiMixedClearedContCoeff (Int.fract (seqStepL b prev uk))
          (uk (Fin.natAdd m j)) * (prev j).2) -
        ∑ j : Fin k, gmiMixedClearedContCoeff (Int.fract (seqStepL b prev uk))
          (uk (Fin.natAdd m j)) * ((prev j).1 ⬝ᵥ x) := by
    simp only [s, mul_sub, Finset.sum_sub_distrib]
  rw [hs_expand] at hvalid
  have hswap : (∑ j : Fin k, gmiMixedClearedContCoeff (Int.fract (seqStepL b prev uk))
        (uk (Fin.natAdd m j)) * ((prev j).1 ⬝ᵥ x)) =
      ∑ i : Fin n, (∑ j : Fin k, gmiMixedClearedContCoeff (Int.fract (seqStepL b prev uk))
        (uk (Fin.natAdd m j)) * (prev j).1 i) * x i := by
    simp_rw [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  rw [seqGmiStep_def, dotProduct]; dsimp only
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← hswap]; linarith

/-- Prefix family of sequential GMI cuts up to round `k ≤ K`. -/
noncomputable def seqGmiCutsPrefix {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) : (k : ℕ) → k ≤ K → Fin k → (Fin n → ℝ) × ℝ
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := seqGmiCutsPrefix A b u k (Nat.le_of_succ_le hk)
    Fin.snoc (α := fun _ ↦ (Fin n → ℝ) × ℝ) prev (seqGmiStep A b prev (u ⟨k, hk⟩))

/-- Full `K`-round family of sequential GMI halfspace cuts `(α_k, β_k)` for dual multipliers `u`. -/
noncomputable def seqGmiCuts {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) : Fin K → (Fin n → ℝ) × ℝ :=
  seqGmiCutsPrefix A b u K le_rfl

lemma seqGmiCuts_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqGmiCuts A b u = seqGmiCutsPrefix A b u K le_rfl := rfl

lemma seqGmiCutsPrefix_eq {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ K) (j : Fin k),
      seqGmiCutsPrefix A b u k hk j = seqGmiCuts A b u ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  have hcongr : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ ≤ K) (h₂ : k₂ ≤ K) (h : k₁ ≤ k₂) (j : Fin k₁),
      seqGmiCutsPrefix A b u k₁ h₁ j =
        seqGmiCutsPrefix A b u k₂ h₂ ⟨j.1, lt_of_lt_of_le j.2 h⟩ := by
    intro k₁ k₂ h₁ h₂ h; induction h with
    | refl => intro j; rfl
    | @step m' hm ih =>
      intro j; dsimp only [seqGmiCutsPrefix]
      change seqGmiCutsPrefix A b u k₁ h₁ j =
        Fin.snoc (α := fun _ ↦ (Fin n → ℝ) × ℝ)
          (seqGmiCutsPrefix A b u m' (Nat.le_of_succ_le h₂))
          (seqGmiStep A b _ (u ⟨m', h₂⟩)) (Fin.castSucc ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
      rw [Fin.snoc_castSucc]; exact ih (Nat.le_of_succ_le h₂) j
  intro k hk j; exact hcongr k K hk le_rfl hk j

/-- Recurrence equation expressing `seqGmiCuts A b u k` in terms of `seqGmiStep` on `< k`. -/
theorem seqGmiCuts_eq_step {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) (k : Fin K) :
    seqGmiCuts A b u k =
      seqGmiStep A b (fun j : Fin k.1 ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 k.2⟩) (u k) := by
  rcases k with ⟨k, hk⟩
  have h1 := seqGmiCutsPrefix_eq A b u (k + 1) hk (Fin.last k)
  change seqGmiCutsPrefix A b u (k + 1) hk (Fin.last k) = seqGmiCuts A b u ⟨k, hk⟩ at h1
  rw [← h1]; dsimp only [seqGmiCutsPrefix]; rw [Fin.snoc_last]; congr 1
  funext j; exact seqGmiCutsPrefix_eq A b u k (Nat.le_of_succ_le hk) j

/-- Round `0` of `seqGmiCuts` agrees identically with `(gmiCutLeCoeffs, gmiCutLeRhs)`. -/
theorem seqGmiCuts_zero {m n K : ℕ} (hK : 0 < K) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqGmiCuts A b u ⟨0, hK⟩ = (gmiCutLeCoeffs A b (u ⟨0, hK⟩), gmiCutLeRhs b (u ⟨0, hK⟩)) := by
  rw [seqGmiCuts_eq_step]; exact seqGmiStep_zero A b _ (u ⟨0, hK⟩)

/-- **Sequential GMI cut validity.** Every nonnegative integer solution `x` to `A *ᵥ x = b`
satisfies all `K` sequential GMI halfspace cuts `seqGmiCuts A b u k`. -/
theorem seqGmiCuts_valid {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) {x : Fin n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ intPoints (Fin n)) :
    ∀ k : Fin K, (seqGmiCuts A b u k).1 ⬝ᵥ x ≤ (seqGmiCuts A b u k).2 := by
  have hstrong : ∀ k' : ℕ, ∀ hk' : k' < K,
      (seqGmiCuts A b u ⟨k', hk'⟩).1 ⬝ᵥ x ≤ (seqGmiCuts A b u ⟨k', hk'⟩).2 := by
    intro k'; induction k' using Nat.strong_induction_on with
    | _ k' ih =>
      intro hk'; rw [seqGmiCuts_eq_step]
      exact seqGmiStep_valid A b _ (u ⟨k', hk'⟩) hAx hx0 hxint fun j ↦
        ih j.1 j.2 (lt_trans j.2 hk')
  intro k; exact hstrong k.1 k.2

private lemma one_add_mul_geom_sum {U : ℝ} (k : ℕ) :
    U * (∑ j : Fin k, (1 + U) ^ j.1) + 1 = (1 + U) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add]
    calc U * (∑ i : Fin k, (1 + U) ^ i.1) + U * (1 + U) ^ k + 1
        = (U * (∑ i : Fin k, (1 + U) ^ i.1) + 1) + U * (1 + U) ^ k := by ring
      _ = (1 + U) ^ k + U * (1 + U) ^ k := by rw [ih]
      _ = (1 + U) ^ (k + 1) := by ring

private lemma abs_sum_mul_sub_le {k : ℕ} {U c : ℝ} (hU : 0 ≤ U)
    {γ prev : Fin k → ℝ} (hγ : ∀ j, |γ j| ≤ U)
    (hp : ∀ j, |prev j| ≤ (1 / 4) * (1 + U) ^ j.1) (hc : 0 ≤ c ∧ c ≤ 1 / 4) :
    |(∑ j : Fin k, γ j * prev j) - c| ≤ (1 / 4) * (1 + U) ^ k := by
  have hsum : |∑ j : Fin k, γ j * prev j| ≤ U * (∑ j : Fin k, (1 / 4) * (1 + U) ^ j.1) := by
    calc |∑ j : Fin k, γ j * prev j| ≤ ∑ j : Fin k, |γ j * prev j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, |γ j| * |prev j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin k, U * ((1 / 4) * (1 + U) ^ j.1) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hγ j) (hp j) (abs_nonneg _) hU
      _ = U * (∑ j : Fin k, (1 / 4) * (1 + U) ^ j.1) := (Finset.mul_sum _ _ _).symm
  have hgeom : U * (∑ j : Fin k, (1 / 4) * (1 + U) ^ j.1) + 1 / 4 = (1 / 4) * (1 + U) ^ k := by
    rw [← Finset.mul_sum]; have hg := one_add_mul_geom_sum (U := U) k; linarith
  calc |(∑ j : Fin k, γ j * prev j) - c| ≤ |∑ j : Fin k, γ j * prev j| + |c| := abs_sub _ _
    _ ≤ U * (∑ j : Fin k, (1 / 4) * (1 + U) ^ j.1) + 1 / 4 := by
        rw [abs_of_nonneg hc.1]; exact add_le_add hsum hc.2
    _ = (1 / 4) * (1 + U) ^ k := hgeom

/-- Exponential coefficient bound: if `∀ k q, |u k q| ≤ U` (`0 ≤ U`), then every entry of
`seqGmiCuts A b u k` is bounded in absolute value by `(1 / 4) * (1 + U) ^ k.1`. -/
theorem seqGmiCuts_abs_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {U : ℝ} (hU : 0 ≤ U) {u : ∀ k : Fin K, Fin (m + k.1) → ℝ}
    (hu : ∀ k : Fin K, ∀ q : Fin (m + k.1), |u k q| ≤ U) :
    ∀ k : Fin K,
      (∀ i : Fin n, |(seqGmiCuts A b u k).1 i| ≤ (1 / 4) * (1 + U) ^ k.1) ∧
        |(seqGmiCuts A b u k).2| ≤ (1 / 4) * (1 + U) ^ k.1 := by
  have hstrong : ∀ k' : ℕ, ∀ hk' : k' < K,
      (∀ i : Fin n, |(seqGmiCuts A b u ⟨k', hk'⟩).1 i| ≤ (1 / 4) * (1 + U) ^ k') ∧
        |(seqGmiCuts A b u ⟨k', hk'⟩).2| ≤ (1 / 4) * (1 + U) ^ k' := by
    intro k'; induction k' using Nat.strong_induction_on with
    | _ k' ih =>
      intro hk'; rw [seqGmiCuts_eq_step]
      set prev : Fin k' → (Fin n → ℝ) × ℝ := fun j ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 hk'⟩
      set f₀ := Int.fract (seqStepL b prev (u ⟨k', hk'⟩))
      set γ : Fin k' → ℝ := fun j ↦ gmiMixedClearedContCoeff f₀ (u ⟨k', hk'⟩ (Fin.natAdd m j))
      have hf00 : 0 ≤ f₀ := Int.fract_nonneg _
      have hf01 : f₀ ≤ 1 := (Int.fract_lt_one _).le
      have hγ_le (j : Fin k') : |γ j| ≤ U := by
        rw [abs_of_nonneg (gmiMixedClearedContCoeff_nonneg hf00 hf01 _)]
        exact (gmiMixedClearedContCoeff_le_abs hf00 hf01 _).trans (hu ⟨k', hk'⟩ (Fin.natAdd m j))
      refine ⟨fun i ↦ abs_sum_mul_sub_le hU hγ_le
        (fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).1 i)
        (gmiClearedCoeff_nonneg_and_le hf00 hf01 (Int.fract_nonneg _) (Int.fract_lt_one _).le),
        abs_sum_mul_sub_le hU hγ_le (fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).2)
          (gmiClearedRhs_nonneg_and_le hf00 hf01)⟩
  intro k; exact hstrong k.1 k.2

private lemma seqStep_abs_le_aux {m k : ℕ} {U : ℝ} (hU : 0 ≤ U) (v : Fin m → ℝ)
    (uk : Fin (m + k) → ℝ) (huk : ∀ q, |uk q| ≤ U) (prevVal : Fin k → ℝ)
    (hprev : ∀ j : Fin k, |prevVal j| ≤ (1 / 4) * (1 + U) ^ j.1) :
    |(∑ r : Fin m, uk (Fin.castAdd k r) * v r) + ∑ j : Fin k, uk (Fin.natAdd m j) * prevVal j| ≤
      U * vecL1Norm v + (1 + U) ^ k := by
  have h1 : |∑ r : Fin m, uk (Fin.castAdd k r) * v r| ≤ U * vecL1Norm v := by
    calc |∑ r : Fin m, uk (Fin.castAdd k r) * v r|
        ≤ ∑ r : Fin m, |uk (Fin.castAdd k r) * v r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin m, |uk (Fin.castAdd k r)| * |v r| := Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
      _ ≤ ∑ r : Fin m, U * |v r| := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (huk (Fin.castAdd k r)) (abs_nonneg _)
      _ = U * vecL1Norm v := by rw [vecL1Norm_def, Finset.mul_sum]
  have h2 : |∑ j : Fin k, uk (Fin.natAdd m j) * prevVal j| ≤ (1 + U) ^ k := by
    calc |∑ j : Fin k, uk (Fin.natAdd m j) * prevVal j|
        ≤ ∑ j : Fin k, |uk (Fin.natAdd m j) * prevVal j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, |uk (Fin.natAdd m j)| * |prevVal j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin k, U * ((1 / 4) * (1 + U) ^ j.1) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (huk (Fin.natAdd m j)) (hprev j) (abs_nonneg _) hU
      _ = U * (∑ j : Fin k, (1 / 4) * (1 + U) ^ j.1) := (Finset.mul_sum _ _ _).symm
      _ ≤ U * (∑ j : Fin k, (1 + U) ^ j.1) + 1 := by
          have hsum_nn : 0 ≤ ∑ j : Fin k, (1 + U) ^ j.1 :=
            Finset.sum_nonneg fun j _ ↦ pow_nonneg (by linarith) _
          have hmul_le : U * (∑ j : Fin k, (1 / 4) * (1 + U) ^ j.1) ≤
              U * (∑ j : Fin k, (1 + U) ^ j.1) := by
            rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hU; nlinarith
          linarith
      _ = (1 + U) ^ k := one_add_mul_geom_sum k
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Bound on `|seqStepL|` along sequential GMI cuts with multipliers in `[-U, U]`. -/
theorem seqStepL_abs_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {U : ℝ} (hU : 0 ≤ U) {u : ∀ k : Fin K, Fin (m + k.1) → ℝ}
    (hu : ∀ k : Fin K, ∀ q : Fin (m + k.1), |u k q| ≤ U) (k : Fin K) :
    |seqStepL b (fun j : Fin k.1 ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 k.2⟩) (u k)| ≤
      U * vecL1Norm b + (1 + U) ^ k.1 :=
  seqStep_abs_le_aux hU b (u k) (hu k) _ fun j ↦
    (seqGmiCuts_abs_le A b hU hu ⟨j.1, lt_trans j.2 k.2⟩).2

/-- Bound on `|seqStepR|` along sequential GMI cuts with multipliers in `[-U, U]`. -/
theorem seqStepR_abs_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {U : ℝ} (hU : 0 ≤ U) {u : ∀ k : Fin K, Fin (m + k.1) → ℝ}
    (hu : ∀ k : Fin K, ∀ q : Fin (m + k.1), |u k q| ≤ U) (k : Fin K) (i : Fin n) :
    |seqStepR A (fun j : Fin k.1 ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 k.2⟩) (u k) i| ≤
      U * Matrix.colL1Norm A i + (1 + U) ^ k.1 := by
  have hcol : vecL1Norm (A.col i) = Matrix.colL1Norm A i :=
    Finset.sum_congr rfl fun r _ ↦ (Real.norm_eq_abs (A r i)).symm
  rw [← hcol]
  exact seqStep_abs_le_aux hU (A.col i) (u k) (hu k) _ fun j ↦
    (seqGmiCuts_abs_le A b hU hu ⟨j.1, lt_trans j.2 k.2⟩).1 i

end SeqGmiCuts

/-! ### Discrete Cell Tags and Degree-`2^(k+2)-2` Polynomial Representations -/

section SeqGmiPolys

/-- Discrete cell signature at sequential GMI round `k`: integer floors `k0`, `ki`,
fractional-part comparisons `f_{k,i} ≤ f_{k,0}`, and continuous slack multiplier signs. -/
structure SeqStepTag (n k : ℕ) where
  /-- Floor `⌊L_k⌋` of the combined RHS linear functional at round `k`. -/
  k0 : ℤ
  /-- Floors `⌊R_{k,i}⌋` of the combined column linear functionals for `i : Fin n`. -/
  ki : Fin n → ℤ
  /-- Boolean comparison flags `Int.fract (R_{k,i}) ≤ Int.fract L_k`. -/
  cmp : Fin n → Bool
  /-- Nonnegativity flags `0 ≤ u_k (m + j)` for continuous slack multipliers `j < k`. -/
  slackNonneg : Fin k → Bool
  deriving DecidableEq

/-- Exact discrete cell signature realized by dual multiplier sequence `u` at round `k`. -/
noncomputable def seqTagAt {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) (k : Fin K) : SeqStepTag n k.1 :=
  let prev : Fin k.1 → (Fin n → ℝ) × ℝ := fun j ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 k.2⟩
  let L := seqStepL b prev (u k)
  let R := seqStepR A prev (u k)
  { k0 := ⌊L⌋
    ki := fun i ↦ ⌊R i⌋
    cmp := fun i ↦ decide (Int.fract (R i) ≤ Int.fract L)
    slackNonneg := fun j ↦ decide (0 ≤ u k (Fin.natAdd m j)) }

lemma seqTagAt_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (m + k.1) → ℝ) (k : Fin K) :
    seqTagAt A b u k =
      let prev : Fin k.1 → (Fin n → ℝ) × ℝ := fun j ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 k.2⟩
      let L := seqStepL b prev (u k)
      let R := seqStepR A prev (u k)
      { k0 := ⌊L⌋
        ki := fun i ↦ ⌊R i⌋
        cmp := fun i ↦ decide (Int.fract (R i) ≤ Int.fract L)
        slackNonneg := fun j ↦ decide (0 ≤ u k (Fin.natAdd m j)) } := rfl

/-- Polynomial `L_k` in `MvPolynomial (Fin (seqDualDim m K)) ℝ` given prior cut polynomials. -/
noncomputable def seqLPoly {m n K : ℕ} (b : Fin m → ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) : MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  (∑ r : Fin m, MvPolynomial.X (seqCoordVar k (Fin.castAdd k.1 r)) * MvPolynomial.C (b r)) +
    ∑ j : Fin k.1, MvPolynomial.X (seqCoordVar k (Fin.natAdd m j)) * (prev j).2

lemma seqLPoly_def {m n K : ℕ} (b : Fin m → ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) :
    seqLPoly b k prev =
      (∑ r : Fin m, MvPolynomial.X (seqCoordVar k (Fin.castAdd k.1 r)) * MvPolynomial.C (b r)) +
        ∑ j : Fin k.1, MvPolynomial.X (seqCoordVar k (Fin.natAdd m j)) * (prev j).2 := rfl

/-- Polynomial `R_{k,i}` in `MvPolynomial (Fin (seqDualDim m K)) ℝ` given prior cut polynomials. -/
noncomputable def seqRPoly {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) (i : Fin n) :
    MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  (∑ r : Fin m, MvPolynomial.X (seqCoordVar k (Fin.castAdd k.1 r)) * MvPolynomial.C (A r i)) +
    ∑ j : Fin k.1, MvPolynomial.X (seqCoordVar k (Fin.natAdd m j)) * (prev j).1 i

lemma seqRPoly_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) (i : Fin n) :
    seqRPoly A k prev i =
      (∑ r : Fin m, MvPolynomial.X (seqCoordVar k (Fin.castAdd k.1 r)) * MvPolynomial.C (A r i)) +
        ∑ j : Fin k.1, MvPolynomial.X (seqCoordVar k (Fin.natAdd m j)) * (prev j).1 i := rfl

/-- Single-step polynomial cut tuple on the arrangement cell tagged by `tag : SeqStepTag n k.1`. -/
noncomputable def seqStepCellPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : Fin K) (tag : SeqStepTag n k.1)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) :
    (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) × MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  let f₀ := seqLPoly b k prev - MvPolynomial.C (tag.k0 : ℝ)
  let γ : Fin k.1 → MvPolynomial (Fin (seqDualDim m K)) ℝ := fun j ↦
    if tag.slackNonneg j then (1 - f₀) * MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))
    else -f₀ * MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))
  (fun i ↦ let fi := seqRPoly A k prev i - MvPolynomial.C (tag.ki i : ℝ)
      (∑ j : Fin k.1, γ j * (prev j).1 i) -
        (if tag.cmp i then fi * (1 - f₀) else f₀ * (1 - fi)),
    (∑ j : Fin k.1, γ j * (prev j).2) - f₀ * (1 - f₀))

lemma seqStepCellPolys_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : Fin K) (tag : SeqStepTag n k.1)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) :
    seqStepCellPolys A b k tag prev =
      let f₀ := seqLPoly b k prev - MvPolynomial.C (tag.k0 : ℝ)
      let γ : Fin k.1 → MvPolynomial (Fin (seqDualDim m K)) ℝ := fun j ↦
        if tag.slackNonneg j then (1 - f₀) * MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))
        else -f₀ * MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))
      (fun i ↦ let fi := seqRPoly A k prev i - MvPolynomial.C (tag.ki i : ℝ)
          (∑ j : Fin k.1, γ j * (prev j).1 i) -
            (if tag.cmp i then fi * (1 - f₀) else f₀ * (1 - fi)),
        (∑ j : Fin k.1, γ j * (prev j).2) - f₀ * (1 - f₀)) := rfl

/-- Prefix construction of sequential cell-wise cut polynomials up to `k ≤ K`. -/
noncomputable def seqGmiCellPolysPrefix {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (tags : ∀ k : Fin K, SeqStepTag n k.1) :
    (k : ℕ) → k ≤ K → Fin k →
      (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) × MvPolynomial (Fin (seqDualDim m K)) ℝ
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := seqGmiCellPolysPrefix A b tags k (Nat.le_of_succ_le hk)
    Fin.snoc (α := fun _ ↦ (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) prev
      (seqStepCellPolys A b ⟨k, hk⟩ (tags ⟨k, hk⟩) prev)

/-- Cell-wise cut polynomial tuples for all `K` sequential rounds on cell signature `tags`. -/
noncomputable def seqGmiCellPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (tags : ∀ k : Fin K, SeqStepTag n k.1) :
    Fin K → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  seqGmiCellPolysPrefix A b tags K le_rfl

lemma seqGmiCellPolys_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (tags : ∀ k : Fin K, SeqStepTag n k.1) :
    seqGmiCellPolys A b tags = seqGmiCellPolysPrefix A b tags K le_rfl := rfl

lemma seqGmiCellPolysPrefix_eq {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (tags : ∀ k : Fin K, SeqStepTag n k.1) :
    ∀ (k : ℕ) (hk : k ≤ K) (j : Fin k),
      seqGmiCellPolysPrefix A b tags k hk j =
        seqGmiCellPolys A b tags ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  have hcongr : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ ≤ K) (h₂ : k₂ ≤ K) (h : k₁ ≤ k₂) (j : Fin k₁),
      seqGmiCellPolysPrefix A b tags k₁ h₁ j =
        seqGmiCellPolysPrefix A b tags k₂ h₂ ⟨j.1, lt_of_lt_of_le j.2 h⟩ := by
    intro k₁ k₂ h₁ h₂ h; induction h with
    | refl => intro j; rfl
    | @step m' hm ih =>
      intro j; dsimp only [seqGmiCellPolysPrefix]
      change seqGmiCellPolysPrefix A b tags k₁ h₁ j =
        Fin.snoc (α := fun _ ↦ (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
          MvPolynomial (Fin (seqDualDim m K)) ℝ)
          (seqGmiCellPolysPrefix A b tags m' (Nat.le_of_succ_le h₂))
          (seqStepCellPolys A b ⟨m', h₂⟩ (tags ⟨m', h₂⟩) _)
          (Fin.castSucc ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
      rw [Fin.snoc_castSucc]; exact ih (Nat.le_of_succ_le h₂) j
  intro k hk j; exact hcongr k K hk le_rfl hk j

/-- Prior cut polynomials `< k` extracted from `seqGmiCellPolys`. -/
noncomputable def seqPrevCellPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (tags : ∀ k : Fin K, SeqStepTag n k.1) (k : Fin K) :
    Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  fun j ↦ seqGmiCellPolys A b tags ⟨j.1, lt_trans j.2 k.2⟩

lemma seqPrevCellPolys_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (tags : ∀ k : Fin K, SeqStepTag n k.1) (k : Fin K) :
    seqPrevCellPolys A b tags k = fun j ↦ seqGmiCellPolys A b tags ⟨j.1, lt_trans j.2 k.2⟩ := rfl

/-- Recurrence equation for `seqGmiCellPolys` at round `k`. -/
theorem seqGmiCellPolys_eq_step {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (tags : ∀ k : Fin K, SeqStepTag n k.1) (k : Fin K) :
    seqGmiCellPolys A b tags k =
      seqStepCellPolys A b k (tags k) (seqPrevCellPolys A b tags k) := by
  rcases k with ⟨k, hk⟩
  have h1 := seqGmiCellPolysPrefix_eq A b tags (k + 1) hk (Fin.last k)
  change seqGmiCellPolysPrefix A b tags (k + 1) hk (Fin.last k) =
    seqGmiCellPolys A b tags ⟨k, hk⟩ at h1
  rw [← h1]; dsimp only [seqGmiCellPolysPrefix]; rw [Fin.snoc_last]; congr 1
  funext j; exact seqGmiCellPolysPrefix_eq A b tags k (Nat.le_of_succ_le hk) j

/-- Packed sequential `K`-cut cell substitution around dual parameter tuple `u₀`. -/
noncomputable def seqGmiCutLeSubst {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    Fin (K * (n + 1)) → MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  packCutPolys (seqGmiCellPolys A b (seqTagAt A b u₀))

lemma seqGmiCutLeSubst_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqGmiCutLeSubst A b u₀ = packCutPolys (seqGmiCellPolys A b (seqTagAt A b u₀)) := rfl

private lemma totalDegree_seqLinPoly_le {m K : ℕ} (k : Fin K) (v : Fin m → ℝ)
    (prev : Fin k.1 → MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (hprev : ∀ j : Fin k.1, (prev j).totalDegree ≤ 2 ^ (j.1 + 2) - 2) :
    ((∑ r : Fin m, MvPolynomial.X (seqCoordVar k (Fin.castAdd k.1 r)) * MvPolynomial.C (v r)) +
      ∑ j : Fin k.1, MvPolynomial.X (seqCoordVar k (Fin.natAdd m j)) * prev j).totalDegree ≤
      2 ^ (k.1 + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ (k.1 + 1) - 1 := by
    have hp : 2 ≤ 2 ^ (k.1 + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k.1)
    omega
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, add_zero]
    exact (MvPolynomial.totalDegree_X _).le.trans h1
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX : (MvPolynomial.X (R := ℝ) (seqCoordVar k (Fin.natAdd m j))).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X _).le
    have hj := hprev j
    have hp2 : 2 ^ (j.1 + 2) ≤ 2 ^ (k.1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 2 ≤ 2 ^ (j.1 + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ j.1 + 2)
    omega

lemma totalDegree_seqLPoly_le {m n K : ℕ} (b : Fin m → ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (hprev : ∀ j : Fin k.1, ((prev j).2).totalDegree ≤ 2 ^ (j.1 + 2) - 2) :
    (seqLPoly b k prev).totalDegree ≤ 2 ^ (k.1 + 1) - 1 :=
  totalDegree_seqLinPoly_le k b (fun j ↦ (prev j).2) hprev

lemma totalDegree_seqRPoly_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (hprev : ∀ j : Fin k.1, ∀ i : Fin n, ((prev j).1 i).totalDegree ≤ 2 ^ (j.1 + 2) - 2)
    (i : Fin n) :
    (seqRPoly A k prev i).totalDegree ≤ 2 ^ (k.1 + 1) - 1 :=
  totalDegree_seqLinPoly_le k (A.col i) (fun j ↦ (prev j).1 i) (fun j ↦ hprev j i)

/-- Total degree bound `2 ^ (k.1 + 2) - 2` for `seqGmiCellPolys` at round `k`. -/
theorem totalDegree_seqGmiCellPolys_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (tags : ∀ k : Fin K, SeqStepTag n k.1) :
    ∀ k : Fin K,
      (∀ i : Fin n, ((seqGmiCellPolys A b tags k).1 i).totalDegree ≤ 2 ^ (k.1 + 2) - 2) ∧
        ((seqGmiCellPolys A b tags k).2).totalDegree ≤ 2 ^ (k.1 + 2) - 2 := by
  have hstrong : ∀ k' : ℕ, ∀ hk' : k' < K,
      (∀ i : Fin n,
          ((seqGmiCellPolys A b tags ⟨k', hk'⟩).1 i).totalDegree ≤ 2 ^ (k' + 2) - 2) ∧
        ((seqGmiCellPolys A b tags ⟨k', hk'⟩).2).totalDegree ≤ 2 ^ (k' + 2) - 2 := by
    intro k'; induction k' using Nat.strong_induction_on with
    | _ k' ih =>
      intro hk'; rw [seqGmiCellPolys_eq_step, seqStepCellPolys_def]; dsimp only
      have hL : (seqLPoly b ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩)).totalDegree ≤
          2 ^ (k' + 1) - 1 :=
        totalDegree_seqLPoly_le b ⟨k', hk'⟩ _ fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).2
      have hR (i : Fin n) :
          (seqRPoly A ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) i).totalDegree ≤
            2 ^ (k' + 1) - 1 :=
        totalDegree_seqRPoly_le A ⟨k', hk'⟩ _ (fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).1) i
      have hf0 :
          (seqLPoly b ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) -
            MvPolynomial.C ((tags ⟨k', hk'⟩).k0 : ℝ)).totalDegree ≤ 2 ^ (k' + 1) - 1 :=
        (totalDegree_sub_le'' _ _).trans
          (max_le hL ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))
      have h1f0 :
          (1 - (seqLPoly b ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) -
            MvPolynomial.C ((tags ⟨k', hk'⟩).k0 : ℝ))).totalDegree ≤ 2 ^ (k' + 1) - 1 :=
        (totalDegree_one_sub_le' _).trans (max_le (Nat.zero_le _) hf0)
      have hγ (j : Fin k') :
          (if (tags ⟨k', hk'⟩).slackNonneg j then
            (1 - (seqLPoly b ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) -
              MvPolynomial.C ((tags ⟨k', hk'⟩).k0 : ℝ))) *
              MvPolynomial.X (seqCoordVar ⟨k', hk'⟩ (Fin.natAdd m j))
          else
            -(seqLPoly b ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) -
              MvPolynomial.C ((tags ⟨k', hk'⟩).k0 : ℝ)) *
              MvPolynomial.X (seqCoordVar ⟨k', hk'⟩ (Fin.natAdd m j))).totalDegree ≤
            2 ^ (k' + 1) := by
        have hX : (MvPolynomial.X (R := ℝ) (seqCoordVar ⟨k', hk'⟩ (Fin.natAdd m j))).totalDegree ≤
            1 := (MvPolynomial.totalDegree_X _).le
        have hpos : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ 2 (by decide)
        split_ifs
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_neg]
          omega
      have harith (j : Fin k') : 2 ^ (k' + 1) + (2 ^ (j.1 + 2) - 2) ≤ 2 ^ (k' + 2) - 2 := by
        have hj : 2 ^ (j.1 + 2) ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
        have hp : 2 ≤ 2 ^ (j.1 + 2) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ j.1 + 2)
        omega
      have harith2 : (2 ^ (k' + 1) - 1) + (2 ^ (k' + 1) - 1) ≤ 2 ^ (k' + 2) - 2 := by
        have hpow : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
        have hp : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ 2 (by decide)
        omega
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hfi :
            (seqRPoly A ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) i -
              MvPolynomial.C ((tags ⟨k', hk'⟩).ki i : ℝ)).totalDegree ≤ 2 ^ (k' + 1) - 1 :=
          (totalDegree_sub_le'' _ _).trans
            (max_le (hR i) ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))
        have h1fi :
            (1 - (seqRPoly A ⟨k', hk'⟩ (seqPrevCellPolys A b tags ⟨k', hk'⟩) i -
              MvPolynomial.C ((tags ⟨k', hk'⟩).ki i : ℝ))).totalDegree ≤ 2 ^ (k' + 1) - 1 :=
          (totalDegree_one_sub_le' _).trans (max_le (Nat.zero_le _) hfi)
        refine (totalDegree_sub_le'' _ _).trans (max_le ?_ ?_)
        · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
            (MvPolynomial.totalDegree_mul _ _).trans ?_
          exact (add_le_add (hγ j) ((ih j.1 j.2 (lt_trans j.2 hk')).1 i)).trans (harith j)
        · split_ifs
          · exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hfi h1f0).trans harith2)
          · exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hf0 h1fi).trans harith2)
      · refine (totalDegree_sub_le'' _ _).trans (max_le ?_ ?_)
        · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
            (MvPolynomial.totalDegree_mul _ _).trans ?_
          exact (add_le_add (hγ j) (ih j.1 j.2 (lt_trans j.2 hk')).2).trans (harith j)
        · exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hf0 h1f0).trans harith2)
  intro k; exact hstrong k.1 k.2

/-- Uniform total degree bound `2 ^ (K + 1) - 2` across all entries of `seqGmiCutLeSubst`. -/
theorem totalDegree_seqGmiCutLeSubst_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) (idx : Fin (K * (n + 1))) :
    (seqGmiCutLeSubst A b u₀ idx).totalDegree ≤ 2 ^ (K + 1) - 2 := by
  rw [seqGmiCutLeSubst_def]
  refine totalDegree_packCutPolys_le _ (fun k i ↦ ?_) (fun k ↦ ?_) idx
  · have hpow : 2 ^ (k.1 + 2) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ((totalDegree_seqGmiCellPolys_le A b (seqTagAt A b u₀) k).1 i).trans (by omega)
  · have hpow : 2 ^ (k.1 + 2) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ((totalDegree_seqGmiCellPolys_le A b (seqTagAt A b u₀) k).2).trans (by omega)

/-- Degree pullback bound for any sensitivity polynomial `p` under `seqGmiCutLeSubst`. -/
theorem totalDegree_bind₁_seqGmi_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ)
    (p : MvPolynomial (Fin (K * (n + 1))) ℝ) :
    (MvPolynomial.bind₁ (seqGmiCutLeSubst A b u₀) p).totalDegree ≤
      (2 ^ (K + 1) - 2) * p.totalDegree :=
  (MvPolynomial.totalDegree_bind₁_le (totalDegree_seqGmiCutLeSubst_le A b u₀) p).trans_eq
    (Nat.mul_comm _ _)

private lemma seqLPoly_eval_eq {m n K : ℕ} (b : Fin m → ℝ) (k : Fin K)
    (u : ∀ j : Fin K, Fin (m + j.1) → ℝ)
    (prevP : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (prevC : Fin k.1 → (Fin n → ℝ) × ℝ)
    (hprev : ∀ j : Fin k.1, MvPolynomial.eval (seqPack u) (prevP j).2 = (prevC j).2) :
    MvPolynomial.eval (seqPack u) (seqLPoly b k prevP) = seqStepL b prevC (u k) := by
  rw [seqLPoly_def, seqStepL_def, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, seqPack_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_X, seqPack_apply, hprev j]

private lemma seqRPoly_eval_eq {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin K)
    (u : ∀ j : Fin K, Fin (m + j.1) → ℝ)
    (prevP : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (prevC : Fin k.1 → (Fin n → ℝ) × ℝ)
    (hprev : ∀ j : Fin k.1, ∀ i : Fin n, MvPolynomial.eval (seqPack u) ((prevP j).1 i) =
      (prevC j).1 i)
    (i : Fin n) :
    MvPolynomial.eval (seqPack u) (seqRPoly A k prevP i) = seqStepR A prevC (u k) i := by
  rw [seqRPoly_def, seqStepR_def, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, seqPack_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_X, seqPack_apply, hprev j i]

private lemma seqStepCellPolys_eval_eq {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : Fin K) (u : ∀ j : Fin K, Fin (m + j.1) → ℝ) (tag : SeqStepTag n k.1)
    (prevP : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (prevC : Fin k.1 → (Fin n → ℝ) × ℝ)
    (hprev1 : ∀ j : Fin k.1, ∀ i : Fin n,
      MvPolynomial.eval (seqPack u) ((prevP j).1 i) = (prevC j).1 i)
    (hprev2 : ∀ j : Fin k.1, MvPolynomial.eval (seqPack u) (prevP j).2 = (prevC j).2)
    (hk0 : tag.k0 = ⌊seqStepL b prevC (u k)⌋)
    (hki : ∀ i : Fin n, tag.ki i = ⌊seqStepR A prevC (u k) i⌋)
    (hcmp : ∀ i : Fin n, tag.cmp i =
      decide (Int.fract (seqStepR A prevC (u k) i) ≤ Int.fract (seqStepL b prevC (u k))))
    (hsn : ∀ j : Fin k.1, tag.slackNonneg j = decide (0 ≤ u k (Fin.natAdd m j))) :
    (fun i ↦ MvPolynomial.eval (seqPack u) ((seqStepCellPolys A b k tag prevP).1 i)) =
        (seqGmiStep A b prevC (u k)).1 ∧
      MvPolynomial.eval (seqPack u) (seqStepCellPolys A b k tag prevP).2 =
        (seqGmiStep A b prevC (u k)).2 := by
  have hevL := seqLPoly_eval_eq b k u prevP prevC hprev2
  have hevR := seqRPoly_eval_eq A k u prevP prevC hprev1
  have hf0 : MvPolynomial.eval (seqPack u) (seqLPoly b k prevP - MvPolynomial.C (tag.k0 : ℝ)) =
      Int.fract (seqStepL b prevC (u k)) := by
    rw [map_sub, MvPolynomial.eval_C, hevL, hk0]; exact (Int.self_sub_floor _).symm
  have hfi (i : Fin n) :
      MvPolynomial.eval (seqPack u) (seqRPoly A k prevP i - MvPolynomial.C (tag.ki i : ℝ)) =
        Int.fract (seqStepR A prevC (u k) i) := by
    rw [map_sub, MvPolynomial.eval_C, hevR i, hki i]; exact (Int.self_sub_floor _).symm
  have hγ (j : Fin k.1) :
      MvPolynomial.eval (seqPack u) (if tag.slackNonneg j then
        (1 - (seqLPoly b k prevP - MvPolynomial.C (tag.k0 : ℝ))) *
          MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))
      else -(seqLPoly b k prevP - MvPolynomial.C (tag.k0 : ℝ)) *
        MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))) =
      gmiMixedClearedContCoeff (Int.fract (seqStepL b prevC (u k))) (u k (Fin.natAdd m j)) := by
    by_cases h0 : 0 ≤ u k (Fin.natAdd m j)
    · have ht : tag.slackNonneg j = true := by rw [hsn j]; simp [h0]
      rw [ite_eq_left ht]
      simp only [map_mul, map_sub, map_one, hf0, MvPolynomial.eval_X, seqPack_apply,
        gmiMixedClearedContCoeff_of_nonneg h0]
    · have ht : tag.slackNonneg j ≠ true := by rw [hsn j]; simp [h0]
      rw [ite_eq_right ht]
      simp only [map_mul, map_neg, hf0, MvPolynomial.eval_X, seqPack_apply,
        gmiMixedClearedContCoeff_of_neg (lt_of_not_ge h0)]
  rw [seqStepCellPolys_def, seqGmiStep_def]; dsimp only
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · rw [map_sub, map_sum]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_mul, hγ j, hprev1 j i]
    · by_cases hle : Int.fract (seqStepR A prevC (u k) i) ≤ Int.fract (seqStepL b prevC (u k))
      · have ht : tag.cmp i = true := by rw [hcmp i]; simp [hle]
        rw [ite_eq_left ht]
        simp only [map_mul, map_sub, map_one, hfi i, hf0, gmiClearedCoeff_of_le hle]
      · have ht : tag.cmp i ≠ true := by rw [hcmp i]; simp [hle]
        rw [ite_eq_right ht]
        simp only [map_mul, map_sub, map_one, hf0, hfi i,
          gmiClearedCoeff_of_gt (lt_of_not_ge hle)]
  · rw [map_sub, map_sum]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_mul, hγ j, hprev2 j]
    · simp only [map_mul, map_sub, map_one, hf0, gmiClearedRhs_def]

/-- Self-evaluation identity: at `seqPack u₀`, `seqGmiCellPolys A b (seqTagAt A b u₀)` evaluates
identically to `seqGmiCuts A b u₀`. -/
theorem seqGmiCellPolys_eval_self {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    ∀ k : Fin K,
      (fun i ↦ MvPolynomial.eval (seqPack u₀)
        ((seqGmiCellPolys A b (seqTagAt A b u₀) k).1 i)) = (seqGmiCuts A b u₀ k).1 ∧
      MvPolynomial.eval (seqPack u₀) ((seqGmiCellPolys A b (seqTagAt A b u₀) k).2) =
        (seqGmiCuts A b u₀ k).2 := by
  have hstrong : ∀ k' : ℕ, ∀ hk' : k' < K,
      (fun i ↦ MvPolynomial.eval (seqPack u₀)
        ((seqGmiCellPolys A b (seqTagAt A b u₀) ⟨k', hk'⟩).1 i)) =
          (seqGmiCuts A b u₀ ⟨k', hk'⟩).1 ∧
      MvPolynomial.eval (seqPack u₀) ((seqGmiCellPolys A b (seqTagAt A b u₀) ⟨k', hk'⟩).2) =
        (seqGmiCuts A b u₀ ⟨k', hk'⟩).2 := by
    intro k'; induction k' using Nat.strong_induction_on with
    | _ k' ih =>
      intro hk'; rw [seqGmiCellPolys_eq_step, seqGmiCuts_eq_step]
      exact seqStepCellPolys_eval_eq A b ⟨k', hk'⟩ u₀ (seqTagAt A b u₀ ⟨k', hk'⟩)
        (seqPrevCellPolys A b (seqTagAt A b u₀) ⟨k', hk'⟩)
        (fun j ↦ seqGmiCuts A b u₀ ⟨j.1, lt_trans j.2 hk'⟩)
        (fun j i ↦ congrFun (ih j.1 j.2 (lt_trans j.2 hk')).1 i)
        (fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).2)
        rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro k; exact hstrong k.1 k.2

/-- Self-evaluation corollary for `seqGmiCutLeSubst`. -/
theorem seqGmiCutLeSubst_eval_self {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    (fun idx ↦ MvPolynomial.eval (seqPack u₀) (seqGmiCutLeSubst A b u₀ idx)) =
      packCuts (seqGmiCuts A b u₀) := by
  rw [seqGmiCutLeSubst_def, eval_packCutPolys]; congr 1; funext k
  exact Prod.ext (seqGmiCellPolys_eval_self A b u₀ k).1 (seqGmiCellPolys_eval_self A b u₀ k).2

end SeqGmiPolys

/-! ### Stage-1 Sequential Arrangements and Stage-2 Sensitivity Pullback -/

section SeqGmiArrangement

private lemma length_flatMap_le' {α β : Type*} (l : List α) (f : α → List β) (C : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hf a List.mem_cons_self
    have ht := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    omega

private lemma card_Icc_neg_add_one' (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) ((B : ℤ) + 1)).card = 2 * B + 2 := by
  rw [Int.card_Icc]
  have h : (B : ℤ) + 1 + 1 - -(B : ℤ) = ((2 * B + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private lemma card_Icc_neg_self' (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private lemma floor_mem_Icc_of_abs_le' {x : ℝ} {B : ℕ} (hx : |x| ≤ (B : ℝ)) :
    ⌊x⌋ ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; exact hx1),
    Int.cast_le.mp ((Int.floor_le x).trans (by push_cast; exact hx2))⟩

private lemma floor_eq_of_sign_poly {σ : Type*} {p : MvPolynomial σ ℝ} {u₁ u₂ : σ → ℝ}
    {val₁ val₂ : ℝ} {B : ℕ} (hv : |val₁| ≤ (B : ℝ))
    (hev₁ : MvPolynomial.eval u₁ p = val₁) (hev₂ : MvPolynomial.eval u₂ p = val₂)
    (hsign : ∀ k : ℤ, k ∈ Finset.Icc (-(B : ℤ)) ((B : ℤ) + 1) →
      SignType.sign (MvPolynomial.eval u₂ (p - MvPolynomial.C (k : ℝ))) =
        SignType.sign (MvPolynomial.eval u₁ (p - MvPolynomial.C (k : ℝ)))) :
    ⌊val₂⌋ = ⌊val₁⌋ := by
  set k : ℤ := ⌊val₁⌋
  have hk_icc := Finset.mem_Icc.mp (floor_mem_Icc_of_abs_le' hv)
  have hlow2 : (k : ℝ) ≤ val₂ := by
    have hs := hsign k (Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩)
    have hlow : 0 ≤ MvPolynomial.eval u₂ (p - MvPolynomial.C (k : ℝ)) := by
      rw [← sign_nonneg_iff (α := ℝ), hs, sign_nonneg_iff, map_sub, MvPolynomial.eval_C,
        hev₁, sub_nonneg]
      exact Int.floor_le val₁
    rwa [map_sub, MvPolynomial.eval_C, hev₂, sub_nonneg] at hlow
  have hhi2 : val₂ < (k : ℝ) + 1 := by
    have hs := hsign (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hhi : MvPolynomial.eval u₂ (p - MvPolynomial.C ((k + 1 : ℤ) : ℝ)) < 0 := by
      rw [← sign_eq_neg_one_iff (α := ℝ), hs, sign_eq_neg_one_iff, map_sub, MvPolynomial.eval_C,
        hev₁, sub_neg, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one val₁
    rwa [map_sub, MvPolynomial.eval_C, hev₂, sub_neg, Int.cast_add, Int.cast_one] at hhi
  exact Int.floor_eq_iff.mpr ⟨hlow2, hhi2⟩

/-- Explicit round-`k` list of Stage-1 boundary polynomials (slack signs, `L_k` floors,
`R_{k,i}` floors, and fractional-part comparisons) on `Fin (seqDualDim m K) → ℝ`. -/
noncomputable def seqRoundPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) :
    List (MvPolynomial (Fin (seqDualDim m K)) ℝ) :=
  let B₀ : ℕ := ⌈U * vecL1Norm b + (1 + U) ^ k.1⌉₊
  let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i + (1 + U) ^ k.1⌉₊
  let L := seqLPoly b k prev
  let R := seqRPoly A k prev
  ((List.finRange k.1).map fun j ↦ MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))) ++
  ((Finset.Icc (-(B₀ : ℤ)) ((B₀ : ℤ) + 1)).toList.map fun (ℓ₀ : ℤ) ↦
    L - MvPolynomial.C (ℓ₀ : ℝ)) ++
  ((List.finRange n).flatMap fun i ↦
    (Finset.Icc (-(Bᵢ i : ℤ)) ((Bᵢ i : ℤ) + 1)).toList.map fun (ℓᵢ : ℤ) ↦
      R i - MvPolynomial.C (ℓᵢ : ℝ)) ++
  ((List.finRange n).flatMap fun i ↦
    (Finset.Icc (-(Bᵢ i : ℤ)) (Bᵢ i : ℤ)).toList.flatMap fun (ℓᵢ : ℤ) ↦
      (Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)).toList.map fun (ℓ₀ : ℤ) ↦
        (R i - MvPolynomial.C (ℓᵢ : ℝ)) - (L - MvPolynomial.C (ℓ₀ : ℝ)))

lemma seqRoundPolys_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) :
    seqRoundPolys A b U k prev =
      let B₀ : ℕ := ⌈U * vecL1Norm b + (1 + U) ^ k.1⌉₊
      let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i + (1 + U) ^ k.1⌉₊
      let L := seqLPoly b k prev
      let R := seqRPoly A k prev
      ((List.finRange k.1).map fun j ↦ MvPolynomial.X (seqCoordVar k (Fin.natAdd m j))) ++
      ((Finset.Icc (-(B₀ : ℤ)) ((B₀ : ℤ) + 1)).toList.map fun (ℓ₀ : ℤ) ↦
        L - MvPolynomial.C (ℓ₀ : ℝ)) ++
      ((List.finRange n).flatMap fun i ↦
        (Finset.Icc (-(Bᵢ i : ℤ)) ((Bᵢ i : ℤ) + 1)).toList.map fun (ℓᵢ : ℤ) ↦
          R i - MvPolynomial.C (ℓᵢ : ℝ)) ++
      ((List.finRange n).flatMap fun i ↦
        (Finset.Icc (-(Bᵢ i : ℤ)) (Bᵢ i : ℤ)).toList.flatMap fun (ℓᵢ : ℤ) ↦
          (Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)).toList.map fun (ℓ₀ : ℤ) ↦
            (R i - MvPolynomial.C (ℓᵢ : ℝ)) - (L - MvPolynomial.C (ℓ₀ : ℝ))) := rfl

/-- Total degree bound `2 ^ (k.1 + 1) - 1` for every polynomial in `seqRoundPolys`. -/
theorem seqRoundPolys_totalDegree_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ)
    (hprev1 : ∀ j : Fin k.1, ∀ i : Fin n, ((prev j).1 i).totalDegree ≤ 2 ^ (j.1 + 2) - 2)
    (hprev2 : ∀ j : Fin k.1, ((prev j).2).totalDegree ≤ 2 ^ (j.1 + 2) - 2)
    {p : MvPolynomial (Fin (seqDualDim m K)) ℝ} (hp : p ∈ seqRoundPolys A b U k prev) :
    p.totalDegree ≤ 2 ^ (k.1 + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ (k.1 + 1) - 1 := by
    have h2 : 2 ≤ 2 ^ (k.1 + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k.1)
    omega
  have hL := totalDegree_seqLPoly_le b k prev hprev2
  have hR := totalDegree_seqRPoly_le A k prev hprev1
  rw [seqRoundPolys_def] at hp
  rcases List.mem_append.mp hp with hp01 | hp2
  · rcases List.mem_append.mp hp01 with hp0s | hp1
    · rcases List.mem_append.mp hp0s with hps | hp0
      · rcases List.mem_map.mp hps with ⟨j, _, rfl⟩
        exact (MvPolynomial.totalDegree_X _).le.trans h1
      · rcases List.mem_map.mp hp0 with ⟨ℓ₀, _, rfl⟩
        exact (totalDegree_sub_le'' _ _).trans
          (max_le hL ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))
    · rcases List.mem_flatMap.mp hp1 with ⟨i, _, hi⟩
      rcases List.mem_map.mp hi with ⟨ℓᵢ, _, rfl⟩
      exact (totalDegree_sub_le'' _ _).trans
        (max_le (hR i) ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))
  · rcases List.mem_flatMap.mp hp2 with ⟨i, _, hi⟩
    rcases List.mem_flatMap.mp hi with ⟨ℓᵢ, _, hℓᵢ⟩
    rcases List.mem_map.mp hℓᵢ with ⟨ℓ₀, _, rfl⟩
    exact (totalDegree_sub_le'' _ _).trans (max_le
      ((totalDegree_sub_le'' _ _).trans
        (max_le (hR i) ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _))))
      ((totalDegree_sub_le'' _ _).trans
        (max_le hL ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))))

private lemma ceil_add_pow_add_one_le {U x : ℝ} {k : ℕ} (hU : 0 ≤ U) (hx : 0 ≤ x) :
    ⌈U * x + (1 + U) ^ k⌉₊ + 1 ≤ (⌈(1 + U) ^ (k + 1)⌉₊ + 1) * (⌈x⌉₊ + 1) := by
  have h1U : 1 ≤ 1 + U := by linarith
  have hpow : (1 + U) ^ k ≤ (1 + U) ^ (k + 1) := pow_le_pow_right₀ h1U (Nat.le_succ _)
  have hU_pow : U ≤ (1 + U) ^ (k + 1) := by
    have h1 : 1 + U ≤ (1 + U) ^ (k + 1) := by simpa using pow_le_pow_right₀ h1U (Nat.succ_pos k)
    linarith
  have hle : U * x + (1 + U) ^ k ≤ (1 + U) ^ (k + 1) * (x + 1) := by
    have hmul : U * x ≤ (1 + U) ^ (k + 1) * x := mul_le_mul_of_nonneg_right hU_pow hx
    linarith
  have hc : ⌈U * x + (1 + U) ^ k⌉₊ ≤ ⌈(1 + U) ^ (k + 1)⌉₊ * (⌈x⌉₊ + 1) := Nat.ceil_le.mpr (by
    push_cast
    refine hle.trans (mul_le_mul (Nat.le_ceil _) ?_ (by linarith) (Nat.cast_nonneg _))
    linarith [Nat.le_ceil x])
  nlinarith

/-- Explicit polynomial count bound for `seqRoundPolys` at round `k`. -/
theorem seqRoundPolys_length_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {U : ℝ} (hU : 0 ≤ U) (k : Fin K)
    (prev : Fin k.1 → (Fin n → MvPolynomial (Fin (seqDualDim m K)) ℝ) ×
      MvPolynomial (Fin (seqDualDim m K)) ℝ) :
    (seqRoundPolys A b U k prev).length ≤
      k.1 + 8 * (n + 1) * (⌈(1 + U) ^ (k.1 + 1)⌉₊ + 1) ^ 2 *
        (⌈Matrix.maxColL1Norm A⌉₊ + 1) * (⌈vecL1Norm b⌉₊ + 1) := by
  let B₀ : ℕ := ⌈U * vecL1Norm b + (1 + U) ^ k.1⌉₊
  let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i + (1 + U) ^ k.1⌉₊
  let B_A : ℕ := ⌈U * Matrix.maxColL1Norm A + (1 + U) ^ k.1⌉₊
  have hBi_le (i : Fin n) : Bᵢ i ≤ B_A :=
    Nat.ceil_mono (by gcongr; exact Matrix.colL1Norm_le_maxColL1Norm A i)
  have hB0 : B₀ + 1 ≤ (⌈(1 + U) ^ (k.1 + 1)⌉₊ + 1) * (⌈vecL1Norm b⌉₊ + 1) :=
    ceil_add_pow_add_one_le hU (vecL1Norm_nonneg b)
  have hBA : B_A + 1 ≤ (⌈(1 + U) ^ (k.1 + 1)⌉₊ + 1) * (⌈Matrix.maxColL1Norm A⌉₊ + 1) :=
    ceil_add_pow_add_one_le hU (Matrix.maxColL1Norm_nonneg A)
  rw [seqRoundPolys_def]; simp only [List.length_append]
  have hl_s : ((List.finRange k.1).map fun j ↦
      MvPolynomial.X (R := ℝ) (seqCoordVar k (Fin.natAdd m j))).length = k.1 := by
    rw [List.length_map, List.length_finRange]
  have hl0 : ((Finset.Icc (-(B₀ : ℤ)) ((B₀ : ℤ) + 1)).toList.map fun (ℓ₀ : ℤ) ↦
      seqLPoly b k prev - MvPolynomial.C (ℓ₀ : ℝ)).length = 2 * B₀ + 2 := by
    rw [List.length_map, Finset.length_toList, card_Icc_neg_add_one']
  have hl1 : ((List.finRange n).flatMap fun i ↦
      (Finset.Icc (-(Bᵢ i : ℤ)) ((Bᵢ i : ℤ) + 1)).toList.map fun (ℓᵢ : ℤ) ↦
        seqRPoly A k prev i - MvPolynomial.C (ℓᵢ : ℝ)).length ≤ n * (2 * B_A + 2) := by
    refine (length_flatMap_le' _ _ (2 * B_A + 2) fun i _ ↦ ?_).trans_eq
      (by rw [List.length_finRange])
    rw [List.length_map, Finset.length_toList, card_Icc_neg_add_one']; have hi := hBi_le i; omega
  have hl2 : ((List.finRange n).flatMap fun i ↦
      (Finset.Icc (-(Bᵢ i : ℤ)) (Bᵢ i : ℤ)).toList.flatMap fun (ℓᵢ : ℤ) ↦
        (Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)).toList.map fun (ℓ₀ : ℤ) ↦
          (seqRPoly A k prev i - MvPolynomial.C (ℓᵢ : ℝ)) -
            (seqLPoly b k prev - MvPolynomial.C (ℓ₀ : ℝ))).length ≤
      n * ((2 * B_A + 1) * (2 * B₀ + 1)) := by
    refine (length_flatMap_le' _ _ ((2 * B_A + 1) * (2 * B₀ + 1)) fun i _ ↦ ?_).trans_eq
      (by rw [List.length_finRange])
    refine (length_flatMap_le' _ _ (2 * B₀ + 1) fun _ _ ↦ ?_).trans ?_
    · rw [List.length_map, Finset.length_toList, card_Icc_neg_self']
    · rw [Finset.length_toList, card_Icc_neg_self']
      exact Nat.mul_le_mul_right _ (by have hi := hBi_le i; omega)
  set Mᵤ : ℕ := ⌈(1 + U) ^ (k.1 + 1)⌉₊ + 1
  set M_A : ℕ := ⌈Matrix.maxColL1Norm A⌉₊ + 1
  set M_b : ℕ := ⌈vecL1Norm b⌉₊ + 1
  have hMᵤ : 1 ≤ Mᵤ := Nat.succ_le_succ (Nat.zero_le _)
  have hMA : 1 ≤ M_A := Nat.succ_le_succ (Nat.zero_le _)
  have hMb : 1 ≤ M_b := Nat.succ_le_succ (Nat.zero_le _)
  have h0 : 2 * B₀ + 2 ≤ 2 * Mᵤ ^ 2 * M_A * M_b := by nlinarith
  have h1 : n * (2 * B_A + 2) ≤ 2 * n * Mᵤ ^ 2 * M_A * M_b :=
    (Nat.mul_le_mul_left n (by nlinarith : 2 * B_A + 2 ≤ 2 * Mᵤ ^ 2 * M_A * M_b)).trans_eq
      (by ring)
  have h2 : n * ((2 * B_A + 1) * (2 * B₀ + 1)) ≤ 4 * n * Mᵤ ^ 2 * M_A * M_b :=
    (Nat.mul_le_mul_left n
      (by nlinarith : (2 * B_A + 1) * (2 * B₀ + 1) ≤ 4 * Mᵤ ^ 2 * M_A * M_b)).trans_eq (by ring)
  calc _ ≤ k.1 + (2 * B₀ + 2) + n * (2 * B_A + 2) + n * ((2 * B_A + 1) * (2 * B₀ + 1)) := by
          rw [hl_s, hl0]; exact Nat.add_le_add (Nat.add_le_add_left hl1 _) hl2
    _ ≤ k.1 + 8 * (n + 1) * Mᵤ ^ 2 * M_A * M_b := by nlinarith

/-- Full `K`-round list of Stage-1 boundary polynomials anchored at cell tags of `u₀`. -/
noncomputable def seqFullRoundList {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    List (MvPolynomial (Fin (seqDualDim m K)) ℝ) :=
  (List.finRange K).flatMap fun k ↦
    seqRoundPolys A b U k (seqPrevCellPolys A b (seqTagAt A b u₀) k)

lemma seqFullRoundList_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqFullRoundList A b U u₀ = (List.finRange K).flatMap fun k ↦
      seqRoundPolys A b U k (seqPrevCellPolys A b (seqTagAt A b u₀) k) := rfl

/-- Indexed Stage-1 polynomial family for `K` sequential GMI rounds around `u₀`. -/
noncomputable def seqFullRoundPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    Fin (seqFullRoundList A b U u₀).length → MvPolynomial (Fin (seqDualDim m K)) ℝ :=
  fun idx ↦ (seqFullRoundList A b U u₀).get idx

lemma seqFullRoundPolys_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    seqFullRoundPolys A b U u₀ = fun idx ↦ (seqFullRoundList A b U u₀).get idx := rfl

@[simp, grind =] lemma seqFullRoundPolys_apply {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ)
    (idx : Fin (seqFullRoundList A b U u₀).length) :
    seqFullRoundPolys A b U u₀ idx = (seqFullRoundList A b U u₀).get idx := rfl

/-- Total degree bound `2 ^ K - 1` across `seqFullRoundPolys`. -/
theorem seqFullRoundPolys_totalDegree_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ)
    (idx : Fin (seqFullRoundList A b U u₀).length) :
    (seqFullRoundPolys A b U u₀ idx).totalDegree ≤ 2 ^ K - 1 := by
  have hmem : seqFullRoundPolys A b U u₀ idx ∈ seqFullRoundList A b U u₀ := List.get_mem _ idx
  rw [seqFullRoundList_def] at hmem
  rcases List.mem_flatMap.mp hmem with ⟨k, _, hk⟩
  have hdeg := seqRoundPolys_totalDegree_le A b U k _
    (fun j i ↦ (totalDegree_seqGmiCellPolys_le A b (seqTagAt A b u₀)
      ⟨j.1, lt_trans j.2 k.2⟩).1 i)
    (fun j ↦ (totalDegree_seqGmiCellPolys_le A b (seqTagAt A b u₀)
      ⟨j.1, lt_trans j.2 k.2⟩).2) hk
  have hpow : 2 ^ (k.1 + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) k.2
  omega

/-- Polynomial count bound for `seqFullRoundList`. -/
theorem seqFullRoundList_length_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {U : ℝ} (hU : 0 ≤ U) (u₀ : ∀ k : Fin K, Fin (m + k.1) → ℝ) :
    (seqFullRoundList A b U u₀).length ≤
      K * (K + 8 * (n + 1) * (⌈(1 + U) ^ K⌉₊ + 1) ^ 2 *
        (⌈Matrix.maxColL1Norm A⌉₊ + 1) * (⌈vecL1Norm b⌉₊ + 1)) := by
  rw [seqFullRoundList_def]
  refine (length_flatMap_le' _ _ _ fun k _ ↦ ?_).trans_eq (by rw [List.length_finRange])
  refine (seqRoundPolys_length_le A b hU k _).trans ?_
  have hk_le : k.1 ≤ K := k.2.le
  have hceil : ⌈(1 + U) ^ (k.1 + 1)⌉₊ ≤ ⌈(1 + U) ^ K⌉₊ :=
    Nat.ceil_mono (pow_le_pow_right₀ (by linarith) k.2)
  gcongr

/-- **Main Stage-1 sequential invariance and Stage-2 cell evaluation theorem.** Whenever
`u₀` lies in the box `|u₀ k q| ≤ U` (`0 ≤ U`) and `seqPack u` agrees in sign vector with
`seqPack u₀` across `seqFullRoundPolys A b U u₀`, `u` shares all `K` discrete round tags with `u₀`
and `seqGmiCutLeSubst A b u₀` evaluates at `seqPack u` to `packCuts (seqGmiCuts A b u)`. -/
theorem seqGmiCutLeSubst_eval_eq_of_sign_eq {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U)
    {u₀ u : ∀ k : Fin K, Fin (m + k.1) → ℝ}
    (hu₀ : ∀ k : Fin K, ∀ q : Fin (m + k.1), |u₀ k q| ≤ U)
    (hsign : MvPolynomial.signVector (seqFullRoundPolys A b U u₀) (seqPack u) =
      MvPolynomial.signVector (seqFullRoundPolys A b U u₀) (seqPack u₀)) :
    (∀ k : Fin K, seqTagAt A b u k = seqTagAt A b u₀ k) ∧
      (fun idx ↦ MvPolynomial.eval (seqPack u) (seqGmiCutLeSubst A b u₀ idx)) =
        packCuts (seqGmiCuts A b u) := by
  have hround_sign (k : Fin K) : ∀ p ∈ seqRoundPolys A b U k
      (seqPrevCellPolys A b (seqTagAt A b u₀) k),
      SignType.sign (MvPolynomial.eval (seqPack u) p) =
        SignType.sign (MvPolynomial.eval (seqPack u₀) p) := fun p hp ↦ by
    have hmem : p ∈ seqFullRoundList A b U u₀ := by
      rw [seqFullRoundList_def]; exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    have hidx' : SignType.sign (MvPolynomial.eval (seqPack u) (seqFullRoundPolys A b U u₀ idx)) =
        SignType.sign (MvPolynomial.eval (seqPack u₀) (seqFullRoundPolys A b U u₀ idx)) :=
      congrFun hsign idx
    rwa [seqFullRoundPolys_apply, hidx] at hidx'
  have hstrong : ∀ k' : ℕ, ∀ hk' : k' < K,
      seqTagAt A b u ⟨k', hk'⟩ = seqTagAt A b u₀ ⟨k', hk'⟩ ∧
        (fun i ↦ MvPolynomial.eval (seqPack u)
          ((seqGmiCellPolys A b (seqTagAt A b u₀) ⟨k', hk'⟩).1 i)) =
            (seqGmiCuts A b u ⟨k', hk'⟩).1 ∧
        MvPolynomial.eval (seqPack u) ((seqGmiCellPolys A b (seqTagAt A b u₀) ⟨k', hk'⟩).2) =
          (seqGmiCuts A b u ⟨k', hk'⟩).2 := by
    intro k'; induction k' using Nat.strong_induction_on with
    | _ k' ih =>
      intro hk'
      let prevC_u : Fin k' → (Fin n → ℝ) × ℝ := fun j ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 hk'⟩
      let prevC_u₀ : Fin k' → (Fin n → ℝ) × ℝ :=
        fun j ↦ seqGmiCuts A b u₀ ⟨j.1, lt_trans j.2 hk'⟩
      let prevP := seqPrevCellPolys A b (seqTagAt A b u₀) ⟨k', hk'⟩
      have hevLu : MvPolynomial.eval (seqPack u) (seqLPoly b ⟨k', hk'⟩ prevP) =
          seqStepL b prevC_u (u ⟨k', hk'⟩) :=
        seqLPoly_eval_eq b ⟨k', hk'⟩ u prevP prevC_u fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).2.2
      have hevLu₀ : MvPolynomial.eval (seqPack u₀) (seqLPoly b ⟨k', hk'⟩ prevP) =
          seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩) :=
        seqLPoly_eval_eq b ⟨k', hk'⟩ u₀ prevP prevC_u₀ fun j ↦
          (seqGmiCellPolys_eval_self A b u₀ ⟨j.1, lt_trans j.2 hk'⟩).2
      have hevRu (i : Fin n) : MvPolynomial.eval (seqPack u) (seqRPoly A ⟨k', hk'⟩ prevP i) =
          seqStepR A prevC_u (u ⟨k', hk'⟩) i :=
        seqRPoly_eval_eq A ⟨k', hk'⟩ u prevP prevC_u
          (fun j i' ↦ congrFun (ih j.1 j.2 (lt_trans j.2 hk')).2.1 i') i
      have hevRu₀ (i : Fin n) : MvPolynomial.eval (seqPack u₀) (seqRPoly A ⟨k', hk'⟩ prevP i) =
          seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i :=
        seqRPoly_eval_eq A ⟨k', hk'⟩ u₀ prevP prevC_u₀
          (fun j i' ↦ congrFun (seqGmiCellPolys_eval_self A b u₀ ⟨j.1, lt_trans j.2 hk'⟩).1 i') i
      let B₀ : ℕ := ⌈U * vecL1Norm b + (1 + U) ^ k'⌉₊
      let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i + (1 + U) ^ k'⌉₊
      have hL_bound : |seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩)| ≤ (B₀ : ℝ) :=
        (seqStepL_abs_le A b hU hu₀ ⟨k', hk'⟩).trans (Nat.le_ceil _)
      have hR_bound (i : Fin n) : |seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i| ≤ (Bᵢ i : ℝ) :=
        (seqStepR_abs_le A b hU hu₀ ⟨k', hk'⟩ i).trans (Nat.le_ceil _)
      have hk0 : ⌊seqStepL b prevC_u (u ⟨k', hk'⟩)⌋ = ⌊seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩)⌋ := by
        refine floor_eq_of_sign_poly hL_bound hevLu₀ hevLu fun ℓ₀ hℓ₀ ↦ hround_sign ⟨k', hk'⟩ _ ?_
        rw [seqRoundPolys_def]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inr (List.mem_map.mpr ⟨ℓ₀, Finset.mem_toList.mpr hℓ₀, rfl⟩))))))
      have hki (i : Fin n) :
          ⌊seqStepR A prevC_u (u ⟨k', hk'⟩) i⌋ = ⌊seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i⌋ := by
        refine floor_eq_of_sign_poly (hR_bound i) (hevRu₀ i) (hevRu i) fun ℓᵢ hℓᵢ ↦
          hround_sign ⟨k', hk'⟩ _ ?_
        rw [seqRoundPolys_def]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨ℓᵢ, Finset.mem_toList.mpr hℓᵢ, rfl⟩⟩))))
      have hcmp (i : Fin n) :
          (Int.fract (seqStepR A prevC_u (u ⟨k', hk'⟩) i) ≤
              Int.fract (seqStepL b prevC_u (u ⟨k', hk'⟩))) ↔
            (Int.fract (seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i) ≤
              Int.fract (seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩))) := by
        let p := (seqRPoly A ⟨k', hk'⟩ prevP i -
            MvPolynomial.C (⌊seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i⌋ : ℝ)) -
          (seqLPoly b ⟨k', hk'⟩ prevP - MvPolynomial.C (⌊seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩)⌋ : ℝ))
        have hp_mem : p ∈ seqRoundPolys A b U ⟨k', hk'⟩ prevP := by
          rw [seqRoundPolys_def]
          exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_flatMap.mpr ⟨⌊seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i⌋,
              Finset.mem_toList.mpr (floor_mem_Icc_of_abs_le' (hR_bound i)),
              List.mem_map.mpr ⟨⌊seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩)⌋,
                Finset.mem_toList.mpr (floor_mem_Icc_of_abs_le' hL_bound), rfl⟩⟩⟩))
        have hp_le : MvPolynomial.eval (seqPack u) p ≤ 0 ↔
            MvPolynomial.eval (seqPack u₀) p ≤ 0 := by
          rw [← sign_nonpos_iff (α := ℝ), hround_sign ⟨k', hk'⟩ p hp_mem, sign_nonpos_iff]
        have hfr (x : ℝ) : Int.fract x = x - (⌊x⌋ : ℝ) := (Int.self_sub_floor x).symm
        have he1 : MvPolynomial.eval (seqPack u₀) p =
            Int.fract (seqStepR A prevC_u₀ (u₀ ⟨k', hk'⟩) i) -
              Int.fract (seqStepL b prevC_u₀ (u₀ ⟨k', hk'⟩)) := by
          simp only [p, map_sub, MvPolynomial.eval_C, hevRu₀ i, hevLu₀, hfr]
        have he2 : MvPolynomial.eval (seqPack u) p =
            Int.fract (seqStepR A prevC_u (u ⟨k', hk'⟩) i) -
              Int.fract (seqStepL b prevC_u (u ⟨k', hk'⟩)) := by
          simp only [p, map_sub, MvPolynomial.eval_C, hevRu i, hevLu, hfr, hk0, hki i]
        rw [he2, he1, sub_nonpos, sub_nonpos] at hp_le; exact hp_le
      have hslack (j : Fin k') :
          (0 ≤ u ⟨k', hk'⟩ (Fin.natAdd m j)) ↔ (0 ≤ u₀ ⟨k', hk'⟩ (Fin.natAdd m j)) := by
        have hp_mem : MvPolynomial.X (R := ℝ) (seqCoordVar ⟨k', hk'⟩ (Fin.natAdd m j)) ∈
            seqRoundPolys A b U ⟨k', hk'⟩ prevP := by
          rw [seqRoundPolys_def]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))))
        have hs := hround_sign ⟨k', hk'⟩ _ hp_mem
        simp only [MvPolynomial.eval_X, seqPack_apply] at hs
        rw [← sign_nonneg_iff (α := ℝ), hs, sign_nonneg_iff]
      have htag_eq : seqTagAt A b u ⟨k', hk'⟩ = seqTagAt A b u₀ ⟨k', hk'⟩ := by
        rw [seqTagAt_def, seqTagAt_def]; dsimp only; rw [SeqStepTag.mk.injEq]
        refine ⟨hk0, funext hki, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
        · simp only [decide_eq_decide]; exact hcmp i
        · simp only [decide_eq_decide]; exact hslack j
      refine ⟨htag_eq, ?_⟩
      rw [seqGmiCellPolys_eq_step, seqGmiCuts_eq_step]
      exact seqStepCellPolys_eval_eq A b ⟨k', hk'⟩ u (seqTagAt A b u₀ ⟨k', hk'⟩) prevP prevC_u
        (fun j i ↦ congrFun (ih j.1 j.2 (lt_trans j.2 hk')).2.1 i)
        (fun j ↦ (ih j.1 j.2 (lt_trans j.2 hk')).2.2)
        (by rw [← htag_eq]; rfl) (fun i ↦ by rw [← htag_eq]; rfl)
        (fun i ↦ by rw [← htag_eq]; rfl) (fun j ↦ by rw [← htag_eq]; rfl)
  refine ⟨fun k ↦ (hstrong k.1 k.2).1, ?_⟩
  rw [seqGmiCutLeSubst_def, eval_packCutPolys]; congr 1; funext k
  exact Prod.ext (hstrong k.1 k.2).2.1 (hstrong k.1 k.2).2.2

/-- Sign-cell corollary of `seqGmiCutLeSubst_eval_eq_of_sign_eq`. -/
theorem seqGmiCutLeSubst_eval_eq_of_mem_signCell {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U)
    {u₀ u : ∀ k : Fin K, Fin (m + k.1) → ℝ}
    (hu₀ : ∀ k : Fin K, ∀ q : Fin (m + k.1), |u₀ k q| ≤ U)
    (hu : seqPack u ∈ MvPolynomial.signCell (seqFullRoundPolys A b U u₀) (seqPack u₀)) :
    (fun idx ↦ MvPolynomial.eval (seqPack u) (seqGmiCutLeSubst A b u₀ idx)) =
      packCuts (seqGmiCuts A b u) :=
  (seqGmiCutLeSubst_eval_eq_of_sign_eq hU hu₀ (MvPolynomial.signVector_eq_of_mem_signCell hu)).2

/-- **Stage-1 + Stage-2 sequential GMI sensitivity overlay pullback.** Let `P` be any
family of cut-sensitivity polynomials on `Fin (K * (n + 1)) → ℝ`. Over any sign cell `C` of the
overlay of `seqFullRoundPolys A b U u₀` (degree `≤ 2^K - 1`) with the pulled-back family
`MvPolynomial.bind₁ (seqGmiCutLeSubst A b u₀) ∘ P` centered at `seqPack u₀` (with
`|u₀ k q| ≤ U`), the sequential GMI cut map `u ↦ packCuts (seqGmiCuts A b u)` maps every
`u` with `seqPack u ∈ C` into `MvPolynomial.signCell P (packCuts (seqGmiCuts A b u₀))`. -/
theorem image_signCell_seqGmi_overlay_subset {m n K : ℕ} {ι : Type*}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (P : ι → MvPolynomial (Fin (K * (n + 1))) ℝ)
    {u₀ u : ∀ k : Fin K, Fin (m + k.1) → ℝ}
    (hu₀ : ∀ k : Fin K, ∀ q : Fin (m + k.1), |u₀ k q| ≤ U)
    (hu : seqPack u ∈ MvPolynomial.signCell
      (Sum.elim (seqFullRoundPolys A b U u₀)
        (fun i ↦ MvPolynomial.bind₁ (seqGmiCutLeSubst A b u₀) (P i)))
      (seqPack u₀)) :
    packCuts (seqGmiCuts A b u) ∈ MvPolynomial.signCell P (packCuts (seqGmiCuts A b u₀)) := by
  have hu1 := MvPolynomial.signCell_sumElim_subset_left _ _ _ hu
  have hu2 := MvPolynomial.signCell_sumElim_subset_right _ _ _ hu
  have himg := MvPolynomial.image_signCell_bind₁_subset P (seqGmiCutLeSubst A b u₀)
    (seqPack u₀) ⟨seqPack u, hu2, rfl⟩
  dsimp only at himg
  rwa [seqGmiCutLeSubst_eval_eq_of_mem_signCell hU hu₀ hu1, seqGmiCutLeSubst_eval_self] at himg

end SeqGmiArrangement

/-! ### Concrete `K = 2` Sequential GMI Witness on `Fin 2` -/

section Witnesses

/-- Concrete `K = 2` sequential GMI witness on `2 x₀ + x₁ = 3` (`x ≥ 0`) with `u₀ = ![1 / 2]`
and `u₁ = ![1 / 4, -2]` (exercising a negative continuous slack multiplier `w_{1,0} = -2 < 0`):
- Round 0 produces `-(1/4) x₁ ≤ -1/4` (`x₁ ≥ 1`);
- Round 1 eliminates the continuous slack `s₀ = (x₁ - 1) / 4 ≥ 0` via `gmiMixedCut_valid_of_eq`
  to produce `-(1/8) x₀ - (3/16) x₁ ≤ -5/16` (`2 x₀ + 3 x₁ ≥ 5`);
- Both sequential cuts strictly separate the fractional LP vertex `x_lp = ![3 / 2, 0]`, hold for
  every nonnegative integer solution `x` (including `![0, 3]` and `![1, 1]`), and agree with
  `seqGmiCutLeSubst` evaluated at `seqPack u`. -/
theorem seqGmi_separates_fin_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := ![![2, 1]]
    let b : Fin 1 → ℝ := ![3]
    let u : ∀ k : Fin 2, Fin (1 + k.1) → ℝ := fun
      | ⟨0, _⟩ => ![1 / 2]
      | ⟨1, _⟩ => ![1 / 4, -2]
    let x_lp : Fin 2 → ℝ := ![3 / 2, 0]
    (A *ᵥ x_lp = b ∧ 0 ≤ x_lp) ∧ x_lp ∉ intPoints (Fin 2) ∧
      (seqGmiCuts A b u 0).2 < (seqGmiCuts A b u 0).1 ⬝ᵥ x_lp ∧
      (seqGmiCuts A b u 1).2 < (seqGmiCuts A b u 1).1 ⬝ᵥ x_lp ∧
      (∀ x : Fin 2 → ℝ, A *ᵥ x = b → 0 ≤ x → x ∈ intPoints (Fin 2) →
        ∀ k : Fin 2, (seqGmiCuts A b u k).1 ⬝ᵥ x ≤ (seqGmiCuts A b u k).2) ∧
      (∀ idx : Fin (2 * (2 + 1)),
        MvPolynomial.eval (seqPack u) (seqGmiCutLeSubst A b u idx) =
          packCuts (seqGmiCuts A b u) idx ∧
        (seqGmiCutLeSubst A b u idx).totalDegree ≤ 6) ∧
      (A *ᵥ ![0, 3] = b ∧ (0 : Fin 2 → ℝ) ≤ ![0, 3] ∧
        (![0, 3] : Fin 2 → ℝ) ∈ intPoints (Fin 2)) ∧
      (A *ᵥ ![1, 1] = b ∧ (0 : Fin 2 → ℝ) ≤ ![1, 1] ∧
        (![1, 1] : Fin 2 → ℝ) ∈ intPoints (Fin 2)) := by
  intro A b u x_lp
  have hAx_lp : A *ᵥ x_lp = b := by
    ext i; fin_cases i; simp [A, b, x_lp, Matrix.mulVec, dotProduct]; norm_num
  have hx0_lp : 0 ≤ x_lp := fun i ↦ by fin_cases i <;> simp [x_lp]; norm_num
  have hx_nonint : x_lp ∉ intPoints (Fin 2) := by
    intro hx; obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hx) 0
    have hz' : (z : ℝ) = 3 / 2 := by simpa [x_lp] using hz
    have h1 : (1 : ℤ) < z := Int.cast_lt.mp (by rw [hz']; norm_num)
    have h2 : z < (2 : ℤ) := Int.cast_lt.mp (by rw [hz']; norm_num)
    omega
  have hc0 : seqGmiCuts A b u 0 = (![0, -(1 / 4 : ℝ)], -(1 / 4 : ℝ)) := by
    change seqGmiCuts A b u ⟨0, Nat.zero_lt_two⟩ = _
    rw [seqGmiCuts_zero Nat.zero_lt_two A b u]
    have hub : u 0 ⬝ᵥ b = 3 / 2 := by simp [u, b, dotProduct]; norm_num
    have huA0 : u 0 ⬝ᵥ A.col 0 = 1 := by change ∑ r : Fin 1, u 0 r * A r 0 = 1; simp [u, A]
    have huA1 : u 0 ⬝ᵥ A.col 1 = 1 / 2 := by
      change ∑ r : Fin 1, u 0 r * A r 1 = 1 / 2; simp [u, A]
    have hfl32 : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have hfr32 : Int.fract (3 / 2 : ℝ) = 1 / 2 := by rw [← Int.self_sub_floor, hfl32]; norm_num
    have hfr12 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · fin_cases i
      · simp [gmiCutLeCoeffs_apply, gmiCutCoeffs_apply, hub, huA0, hfr32]
      · dsimp only; rw [gmiCutLeCoeffs_apply, gmiCutCoeffs_apply]
        change -gmiClearedCoeff (Int.fract (u 0 ⬝ᵥ b)) (Int.fract (u 0 ⬝ᵥ A.col 1)) = -(1 / 4)
        rw [hub, huA1, hfr32, hfr12, gmiClearedCoeff_of_le le_rfl]; norm_num
    · simp [gmiCutLeRhs_def, gmiCutRhs_def, gmiClearedRhs_def, hub, hfr32]; norm_num
  have hc1 : seqGmiCuts A b u 1 = (![-(1 / 8 : ℝ), -(3 / 16 : ℝ)], -(5 / 16 : ℝ)) := by
    change seqGmiCuts A b u ⟨1, Nat.one_lt_two⟩ = _
    rw [seqGmiCuts_eq_step]
    have hprev : (fun j : Fin 1 ↦ seqGmiCuts A b u ⟨j.1, lt_trans j.2 Nat.one_lt_two⟩) =
        fun _ ↦ (![0, -(1 / 4 : ℝ)], -(1 / 4 : ℝ)) := by funext j; fin_cases j; exact hc0
    rw [hprev, seqGmiStep_def]
    have hL : seqStepL b (fun _ : Fin 1 ↦ (![0, -(1 / 4 : ℝ)], -(1 / 4 : ℝ))) (u 1) = 5 / 4 := by
      simp [seqStepL_def, b, u]; norm_num
    have hR0 : seqStepR A (fun _ : Fin 1 ↦ (![0, -(1 / 4 : ℝ)], -(1 / 4 : ℝ))) (u 1) 0 =
        1 / 2 := by rw [seqStepR_def]; simp [A, u]; norm_num
    have hR1 : seqStepR A (fun _ : Fin 1 ↦ (![0, -(1 / 4 : ℝ)], -(1 / 4 : ℝ))) (u 1) 1 =
        3 / 4 := by rw [seqStepR_def]; simp [A, u]; norm_num
    have hfl54 : ⌊(5 / 4 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have hfr54 : Int.fract (5 / 4 : ℝ) = 1 / 4 := by rw [← Int.self_sub_floor, hfl54]; norm_num
    have hfr12 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    have hfr34 : Int.fract (3 / 4 : ℝ) = 3 / 4 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    have hu1_neg : u 1 (Fin.natAdd 1 (0 : Fin 1)) = -2 := by simp [u]
    dsimp only; change _ = _
    rw [show u ⟨1, Nat.one_lt_two⟩ = u 1 from rfl, hL, hfr54]
    simp only [Fin.sum_univ_one]
    rw [hu1_neg, gmiMixedClearedContCoeff_of_neg (by norm_num)]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_zero, zero_sub]
        rw [hR0, hfr12, gmiClearedCoeff_of_gt (by norm_num : (1 / 4 : ℝ) < 1 / 2)]; norm_num
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hR1, hfr34, gmiClearedCoeff_of_gt (by norm_num : (1 / 4 : ℝ) < 3 / 4)]; norm_num
    · simp [gmiClearedRhs_def]; norm_num
  have hsep0 : (seqGmiCuts A b u 0).2 < (seqGmiCuts A b u 0).1 ⬝ᵥ x_lp := by
    rw [hc0]; simp [dotProduct, x_lp]
  have hsep1 : (seqGmiCuts A b u 1).2 < (seqGmiCuts A b u 1).1 ⬝ᵥ x_lp := by
    rw [hc1]; simp [dotProduct, x_lp]; norm_num
  refine ⟨⟨hAx_lp, hx0_lp⟩, hx_nonint, hsep0, hsep1,
    fun x hAx hx0 hxint ↦ seqGmiCuts_valid A b u hAx hx0 hxint,
    fun idx ↦ ⟨congrFun (seqGmiCutLeSubst_eval_self A b u) idx,
      (totalDegree_seqGmiCutLeSubst_le A b u idx).trans (by decide)⟩,
    ⟨by ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct],
      fun i ↦ by fin_cases i <;> norm_num, mem_intPoints_iff.mpr fun i ↦ by
        fin_cases i <;> [exact ⟨0, by norm_num⟩; exact ⟨3, by norm_num⟩]⟩,
    ⟨by ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num, mem_intPoints_iff.mpr fun i ↦ by
        fin_cases i <;> [exact ⟨1, by norm_num⟩; exact ⟨1, by norm_num⟩]⟩⟩

end Witnesses

end Optimization
