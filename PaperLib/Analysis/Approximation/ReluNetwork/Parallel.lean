module

public import PaperLib.Analysis.Approximation.ReluNetwork.Combinators

/-!
# Deep ReLU Neural Networks: Parallel Concatenation, Sums, and Witnesses

Builds parallel concatenation, same-depth sum combinators, finite-family folds, and concrete
positive and sharpness witnesses on top of
`PaperLib.Analysis.Approximation.ReluNetwork.Combinators`:

1. **Parallel concatenation (`parallelArch`, `parallelParams`)**: combines equal-depth networks
   sharing the same input dimension into a concatenated output vector with exact weight bounds
   and additive sparsity.
2. **Same-depth addition (`sumArch`, `sumParams`)**: adds two equal-depth (`L + 1 ≥ 1`) networks
   with matching input and output dimensions at unchanged depth `L + 1` with additive hidden and
   total sparsity.
3. **Finite-family parallel sum (`sumFinArch`, `sumFinParams`)**: folds a `Fin k`-indexed family
   of depth-`(L + 1)` networks into a single depth-`(L + 1)` network realizing their pointwise sum.
4. **Finite-family parallel concatenation (`parallelFinArch`, `parallelFinParams`)**: stacks a
   `Fin k`-indexed family of depth-`L` networks with shared input dimension `d` into a single
   depth-`L` network.
5. **Concrete witnesses (`absParams`, `clipParams`, `not_exists_linear_eval_const_one`,
   `rowZeroing_sharp_witness`)**: concrete realizations, boundedness separation, and sharpness
   for `0`-layer constant failure and the `(p₀ + 1) * s` row-zeroing bound.

## Main declarations

* `ReluNetwork.parallelArch`, `ReluNetwork.parallelParams`, `ReluNetwork.eval_parallelParams`,
  `ReluNetwork.isWeightBounded_parallelParams`, `ReluNetwork.hiddenSparsity_parallelParams`,
  `ReluNetwork.totalSparsity_parallelParams`.
* `ReluNetwork.sumArch`, `ReluNetwork.sumParams`, `ReluNetwork.eval_sumParams`,
  `ReluNetwork.eval_sumParams_apply`, `ReluNetwork.isWeightBounded_sumParams`,
  `ReluNetwork.hiddenSparsity_sumParams`, `ReluNetwork.totalSparsity_sumParams`.
* `ReluNetwork.sumFinArch`, `ReluNetwork.sumFinParams`, `ReluNetwork.eval_sumFinParams_apply`,
  `ReluNetwork.isWeightBounded_sumFinParams`, `ReluNetwork.hiddenSparsity_sumFinParams_le`,
  `ReluNetwork.totalSparsity_sumFinParams_le`.
* `ReluNetwork.parallelFinArch`, `ReluNetwork.parallelFinParams`,
  `ReluNetwork.eval_parallelFinParams_apply`, `ReluNetwork.isWeightBounded_parallelFinParams`,
  `ReluNetwork.hiddenSparsity_parallelFinParams_le`,
  `ReluNetwork.totalSparsity_parallelFinParams_le`.
* `ReluNetwork.absParams`, `ReluNetwork.eval_absParams`,
  `ReluNetwork.absParams_mem_unboundedNetworkClass`,
  `ReluNetwork.absParams_not_mem_networkClass`, `ReluNetwork.clipParams`,
  `ReluNetwork.eval_clipParams`, `ReluNetwork.clipParams_mem_networkClass`,
  `ReluNetwork.not_exists_linear_eval_const_one`, `ReluNetwork.rowZeroing_sharp_witness`.
-/

public section

noncomputable section

namespace ReluNetwork

private theorem fin_last_succ {n : ℕ} : (Fin.last n).succ = Fin.last (n + 1) := rfl

/-! ### 1. Parallel Concatenation -/

section Parallel

/-- Architecture profile for parallel concatenation of two equal-depth architectures `p₁` and `p₂`:
shared input dimension `p₁ 0` and summed hidden/output dimensions `p₁ j.succ + p₂ j.succ`. -/
@[expose] def parallelArch {L : ℕ} (p₁ p₂ : Fin (L + 2) → ℕ) : Fin (L + 2) → ℕ :=
  Fin.cases (p₁ 0) fun j ↦ p₁ j.succ + p₂ j.succ

@[simp, grind =] theorem parallelArch_zero {L : ℕ} (p₁ p₂ : Fin (L + 2) → ℕ) :
    parallelArch p₁ p₂ 0 = p₁ 0 := rfl

@[simp, grind =] theorem parallelArch_succ {L : ℕ} (p₁ p₂ : Fin (L + 2) → ℕ)
    (j : Fin (L + 1)) :
    parallelArch p₁ p₂ j.succ = p₁ j.succ + p₂ j.succ := rfl

/-- Parallel composition of two equal-depth networks `θ₁ : Params L p₁` and `θ₂ : Params L p₂`
sharing the same input dimension `h0 : p₁ 0 = p₂ 0`: `z ↦ Fin.append (eval θ₁ z) (eval θ₂ z)`. -/
def parallelParams {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) :
    Params L (parallelArch p₁ p₂) where
  weights := Fin.cases (motive := fun j : Fin (L + 1) ↦
      Matrix (Fin (parallelArch p₁ p₂ j.succ)) (Fin (parallelArch p₁ p₂ j.castSucc)) ℝ)
    (castMatrix (parallelArch_succ p₁ p₂ 0).symm
      ((congrArg (parallelArch p₁ p₂) Fin.castSucc_zero).trans (parallelArch_zero p₁ p₂)).symm
      (stackMatrix
        (castMatrix rfl (congrArg p₁ Fin.castSucc_zero) (θ₁.weights 0))
        (castMatrix rfl ((congrArg p₂ Fin.castSucc_zero).trans h0.symm) (θ₂.weights 0))))
    (fun j ↦ castMatrix (parallelArch_succ p₁ p₂ j.succ).symm
      (parallelArch_succ p₁ p₂ j.castSucc).symm
      (blockDiagMatrix (θ₁.weights j.succ) (θ₂.weights j.succ)))
  shifts j := castVec (parallelArch_succ p₁ p₂ j.castSucc).symm
    (Fin.append (θ₁.shifts j) (θ₂.shifts j))

@[simp, grind =] theorem parallelParams_weights_zero {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) :
    (parallelParams θ₁ θ₂ h0).weights 0 =
      castMatrix (parallelArch_succ p₁ p₂ 0).symm
        ((congrArg (parallelArch p₁ p₂) Fin.castSucc_zero).trans (parallelArch_zero p₁ p₂)).symm
        (stackMatrix
          (castMatrix rfl (congrArg p₁ Fin.castSucc_zero) (θ₁.weights 0))
          (castMatrix rfl ((congrArg p₂ Fin.castSucc_zero).trans h0.symm) (θ₂.weights 0))) := by
  rfl

@[simp, grind =] theorem parallelParams_weights_succ {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) (j : Fin L) :
    (parallelParams θ₁ θ₂ h0).weights j.succ =
      castMatrix (parallelArch_succ p₁ p₂ j.succ).symm
        (parallelArch_succ p₁ p₂ j.castSucc).symm
        (blockDiagMatrix (θ₁.weights j.succ) (θ₂.weights j.succ)) := by rfl

@[simp, grind =] theorem parallelParams_shifts {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) (j : Fin L) :
    (parallelParams θ₁ θ₂ h0).shifts j =
      castVec (parallelArch_succ p₁ p₂ j.castSucc).symm
        (Fin.append (θ₁.shifts j) (θ₂.shifts j)) := by rfl

/-- `eval (parallelParams θ₁ θ₂ h0) z` concatenates `eval θ₁ z` and `eval θ₂ z`. -/
theorem eval_parallelParams {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) (z : Fin (p₁ 0) → ℝ) :
    eval (parallelParams θ₁ θ₂ h0) z =
      castVec (parallelArch_succ p₁ p₂ (Fin.last L)).symm
        (Fin.append (eval θ₁ z) (eval θ₂ (castVec h0 z))) := by
  let z' : Fin (parallelArch p₁ p₂ 0) → ℝ := z
  change eval (parallelParams θ₁ θ₂ h0) z' = _
  rw [eval_def, eval_def, eval_def]
  suffices h : ∀ j : Fin (L + 1), layerEval (parallelParams θ₁ θ₂ h0) j z' =
      castVec (parallelArch_succ p₁ p₂ j).symm
        (Fin.append (layerEval θ₁ j z) (layerEval θ₂ j (castVec h0 z))) from
    h (Fin.last L)
  refine Fin.induction ?_ ?_
  · let z'' : Fin (parallelArch p₁ p₂ (0 : Fin (L + 1)).castSucc) → ℝ := z
    have hz0 : layerEval (parallelParams θ₁ θ₂ h0) 0 z' =
        ((parallelParams θ₁ θ₂ h0).weights 0).mulVec z'' :=
      layerEval_zero (parallelParams θ₁ θ₂ h0) z'
    rw [hz0, layerEval_zero, layerEval_zero, parallelParams_weights_zero, castMatrix_mulVec,
      stackMatrix_mulVec]
    have h1 : (castMatrix rfl (congrArg p₁ Fin.castSucc_zero) (θ₁.weights 0)).mulVec
        (castVec ((congrArg (parallelArch p₁ p₂) Fin.castSucc_zero).trans
          (parallelArch_zero p₁ p₂)) z'') = (θ₁.weights 0).mulVec z := by
      rw [castMatrix_mulVec]; rfl
    have h2 : (castMatrix rfl ((congrArg p₂ Fin.castSucc_zero).trans h0.symm)
        (θ₂.weights 0)).mulVec
        (castVec ((congrArg (parallelArch p₁ p₂) Fin.castSucc_zero).trans
          (parallelArch_zero p₁ p₂)) z'') = (θ₂.weights 0).mulVec (castVec h0 z) := by
      rw [castMatrix_mulVec]; rfl
    rw [h1, h2]; rfl
  · intro j ih
    rw [layerEval_succ, layerEval_succ, layerEval_succ, ih, parallelParams_weights_succ,
      parallelParams_shifts, reluVec_castVec, castMatrix_mulVec_castVec, reluVec_append,
      blockDiagMatrix_mulVec]

/-- Weight boundedness for `parallelParams`: preserved for every `B ≥ 0`. -/
theorem isWeightBounded_parallelParams {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    {θ₁ : Params L p₁} {θ₂ : Params L p₂} (h0 : p₁ 0 = p₂ 0) {B : ℝ}
    (hB : 0 ≤ B) (hθ₁ : IsWeightBounded θ₁ B) (hθ₂ : IsWeightBounded θ₂ B) :
    IsWeightBounded (parallelParams θ₁ θ₂ h0) B := by
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · refine Fin.cases (fun i' k' ↦ ?_) (fun j' i' k' ↦ ?_) j i k
    · rw [parallelParams_weights_zero, castMatrix_apply]
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) (Fin.cast _ i')
      · rw [stackMatrix_apply_left, castMatrix_apply]; exact hθ₁.1 0 r _
      · rw [stackMatrix_apply_right, castMatrix_apply]; exact hθ₂.1 0 r _
    · rw [parallelParams_weights_succ, castMatrix_apply]
      refine Fin.addCases (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) (Fin.cast _ k'))
        (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) (Fin.cast _ k')) (Fin.cast _ i')
      · rw [blockDiagMatrix_apply_castAdd_castAdd]; exact hθ₁.1 j'.succ r c
      · rw [blockDiagMatrix_apply_castAdd_natAdd, abs_zero]; exact hB
      · rw [blockDiagMatrix_apply_natAdd_castAdd, abs_zero]; exact hB
      · rw [blockDiagMatrix_apply_natAdd_natAdd]; exact hθ₂.1 j'.succ r c
  · rw [parallelParams_shifts, castVec_apply]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) (Fin.cast _ i)
    · rw [Fin.append_left]; exact hθ₁.2 j i₁
    · rw [Fin.append_right]; exact hθ₂.2 j i₂

/-- Exact hidden sparsity of `parallelParams`:
`hiddenSparsity (parallelParams θ₁ θ₂ h0) = hiddenSparsity θ₁ + hiddenSparsity θ₂`. -/
@[simp, grind =] theorem hiddenSparsity_parallelParams {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) :
    hiddenSparsity (parallelParams θ₁ θ₂ h0) = hiddenSparsity θ₁ + hiddenSparsity θ₂ := by
  simp only [hiddenSparsity_def, parallelParams_weights_succ, parallelParams_shifts,
    matrixSparsity_castMatrix, vecSparsity_castVec, matrixSparsity_blockDiagMatrix,
    vecSparsity_append]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact total sparsity of `parallelParams`:
`totalSparsity (parallelParams θ₁ θ₂ h0) = totalSparsity θ₁ + totalSparsity θ₂`. -/
@[simp, grind =] theorem totalSparsity_parallelParams {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0) :
    totalSparsity (parallelParams θ₁ θ₂ h0) = totalSparsity θ₁ + totalSparsity θ₂ := by
  rw [totalSparsity_def, totalSparsity_def, totalSparsity_def, hiddenSparsity_parallelParams,
    parallelParams_weights_zero, matrixSparsity_castMatrix, matrixSparsity_stackMatrix,
    matrixSparsity_castMatrix, matrixSparsity_castMatrix]
  ring

end Parallel

/-! ### 2. Same-Depth Addition -/

section Sum

/-- Architecture profile for summing two networks of depth `L + 1` with matching input and output
dimensions: `p₁ 0` at input, `p₁ j + p₂ j` at hidden layers, and `p₁ (Fin.last (L + 2))` at
output. -/
@[expose] def sumArch {L : ℕ} (p₁ p₂ : Fin (L + 3) → ℕ) : Fin (L + 3) → ℕ :=
  Fin.cases (p₁ 0)
    (Fin.lastCases (p₁ (Fin.last (L + 2)))
      fun j : Fin (L + 1) ↦ p₁ j.castSucc.succ + p₂ j.castSucc.succ)

@[simp, grind =] theorem sumArch_zero {L : ℕ} (p₁ p₂ : Fin (L + 3) → ℕ) :
    sumArch p₁ p₂ 0 = p₁ 0 := rfl

@[simp, grind =] theorem sumArch_last {L : ℕ} (p₁ p₂ : Fin (L + 3) → ℕ) :
    sumArch p₁ p₂ (Fin.last (L + 2)) = p₁ (Fin.last (L + 2)) := by
  rw [sumArch, show (Fin.last (L + 2) : Fin (L + 3)) = (Fin.last (L + 1)).succ from rfl,
    Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =] theorem sumArch_castSucc_succ {L : ℕ} (p₁ p₂ : Fin (L + 3) → ℕ)
    (j : Fin (L + 1)) :
    sumArch p₁ p₂ j.castSucc.succ = p₁ j.castSucc.succ + p₂ j.castSucc.succ := by
  rw [sumArch, Fin.cases_succ, Fin.lastCases_castSucc]

theorem sumArch_succ_castSucc {L : ℕ} (p₁ p₂ : Fin (L + 3) → ℕ)
    (j : Fin (L + 1)) :
    sumArch p₁ p₂ j.succ.castSucc = p₁ j.succ.castSucc + p₂ j.succ.castSucc :=
  sumArch_castSucc_succ p₁ p₂ j

private lemma sumArch_hidden_val {L : ℕ} (p₁ p₂ : Fin (L + 3) → ℕ)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ L + 1) :
    sumArch p₁ p₂ ⟨k, by omega⟩ = p₁ ⟨k, by omega⟩ + p₂ ⟨k, by omega⟩ := by
  have heq : (⟨k, by omega⟩ : Fin (L + 3)) = (⟨k - 1, by omega⟩ : Fin (L + 1)).castSucc.succ :=
    Fin.ext (by simp; omega)
  rw [heq, sumArch_castSucc_succ]

/-- Parallel sum of two depth-`(L + 1)` networks `θ₁ : Params (L + 1) p₁` and
`θ₂ : Params (L + 1) p₂` with matching input (`h0 : p₁ 0 = p₂ 0`) and output
(`hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2))`) dimensions, realizing
`z ↦ eval θ₁ z + eval θ₂ z` at the same depth `L + 1` and preserving `IsWeightBounded _ B`. -/
def sumParams {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2))) :
    Params (L + 1) (sumArch p₁ p₂) where
  weights j :=
    if hj0 : j.val = 0 then
      castMatrix
        (show p₁ (0 : Fin (L + 2)).succ + p₂ (0 : Fin (L + 2)).succ = sumArch p₁ p₂ j.succ from
          (congrArg (sumArch p₁ p₂) (Fin.ext (by simp [hj0]))).trans
            (sumArch_hidden_val p₁ p₂ 1 le_rfl (by omega)) |>.symm)
        (show p₁ 0 = sumArch p₁ p₂ j.castSucc from
          (congrArg (sumArch p₁ p₂) (Fin.ext (by simp [hj0]))).trans
            (sumArch_zero p₁ p₂) |>.symm)
        (stackMatrix
          (castMatrix rfl (congrArg p₁ Fin.castSucc_zero) (θ₁.weights 0))
          (castMatrix rfl ((congrArg p₂ Fin.castSucc_zero).trans h0.symm) (θ₂.weights 0)))
    else if hjL : j.val = L + 1 then
      castMatrix
        (show p₁ (Fin.last (L + 2)) = sumArch p₁ p₂ j.succ from
          (congrArg (sumArch p₁ p₂) (Fin.ext (by simp [hjL]))).trans
            (sumArch_last p₁ p₂) |>.symm)
        (show p₁ (Fin.last (L + 1)).castSucc + p₂ (Fin.last (L + 1)).castSucc =
            sumArch p₁ p₂ j.castSucc from
          (congrArg (sumArch p₁ p₂) (Fin.ext (by simp [hjL]))).trans
            (sumArch_hidden_val p₁ p₂ (L + 1) (by omega) le_rfl) |>.symm)
        (rowConcatMatrix
          (θ₁.weights (Fin.last (L + 1)))
          (castMatrix hlast.symm rfl (θ₂.weights (Fin.last (L + 1)))))
    else
      have hk1 : 1 ≤ j.val := by omega
      have hk2 : j.val ≤ L := by omega
      castMatrix
        (show p₁ j.succ + p₂ j.succ = sumArch p₁ p₂ j.succ from
          (sumArch_hidden_val p₁ p₂ (j.val + 1) (by omega) (by omega)).symm)
        (show p₁ j.castSucc + p₂ j.castSucc = sumArch p₁ p₂ j.castSucc from
          (sumArch_hidden_val p₁ p₂ j.val hk1 (by omega)).symm)
        (blockDiagMatrix (θ₁.weights j) (θ₂.weights j))
  shifts j :=
    castVec (sumArch_succ_castSucc p₁ p₂ j).symm (Fin.append (θ₁.shifts j) (θ₂.shifts j))

private lemma sumParams_weights_zero {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2))) :
    ∃ (h1 : p₁ (0 : Fin (L + 2)).succ + p₂ (0 : Fin (L + 2)).succ =
        sumArch p₁ p₂ (0 : Fin (L + 2)).succ)
      (h2 : p₁ 0 = sumArch p₁ p₂ (0 : Fin (L + 2)).castSucc),
      (sumParams θ₁ θ₂ h0 hlast).weights 0 =
        castMatrix h1 h2
          (stackMatrix
            (castMatrix rfl (congrArg p₁ Fin.castSucc_zero) (θ₁.weights 0))
            (castMatrix rfl ((congrArg p₂ Fin.castSucc_zero).trans h0.symm) (θ₂.weights 0))) := by
  refine ⟨(by rw [show (0 : Fin (L + 2)).succ = (0 : Fin (L + 1)).castSucc.succ from rfl,
      sumArch_castSucc_succ] :
      sumArch p₁ p₂ (0 : Fin (L + 2)).succ =
        p₁ (0 : Fin (L + 2)).succ + p₂ (0 : Fin (L + 2)).succ).symm,
    (by rw [Fin.castSucc_zero, sumArch_zero] :
      sumArch p₁ p₂ (0 : Fin (L + 2)).castSucc = p₁ 0).symm, ?_⟩
  dsimp only [sumParams]
  rw [dite_eq_left (Fin.val_zero _)]

private lemma sumParams_weights_last {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2))) :
    ∃ (h1 : p₁ (Fin.last (L + 2)) = sumArch p₁ p₂ (Fin.last (L + 1)).succ)
      (h2 : p₁ (Fin.last (L + 1)).castSucc + p₂ (Fin.last (L + 1)).castSucc =
        sumArch p₁ p₂ (Fin.last (L + 1)).castSucc),
      (sumParams θ₁ θ₂ h0 hlast).weights (Fin.last (L + 1)) =
        castMatrix h1 h2
          (rowConcatMatrix
            (θ₁.weights (Fin.last (L + 1)))
            (castMatrix hlast.symm rfl (θ₂.weights (Fin.last (L + 1))))) := by
  refine ⟨(by rw [fin_last_succ, sumArch_last] :
      p₁ (Fin.last (L + 2)) = sumArch p₁ p₂ (Fin.last (L + 1)).succ),
    (sumArch_hidden_val p₁ p₂ (L + 1) (by omega) le_rfl).symm, ?_⟩
  dsimp only [sumParams]
  rw [dite_eq_right (by simp [Fin.val_last]), dite_eq_left (Fin.val_last _)]

private lemma sumParams_weights_mid {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2)))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ L) :
    ∃ (h1 : p₁ (⟨k, by omega⟩ : Fin (L + 2)).succ + p₂ (⟨k, by omega⟩ : Fin (L + 2)).succ =
        sumArch p₁ p₂ (⟨k, by omega⟩ : Fin (L + 2)).succ)
      (h2 : p₁ (⟨k, by omega⟩ : Fin (L + 2)).castSucc +
          p₂ (⟨k, by omega⟩ : Fin (L + 2)).castSucc =
        sumArch p₁ p₂ (⟨k, by omega⟩ : Fin (L + 2)).castSucc),
      (sumParams θ₁ θ₂ h0 hlast).weights ⟨k, by omega⟩ =
        castMatrix h1 h2
          (blockDiagMatrix (θ₁.weights ⟨k, by omega⟩) (θ₂.weights ⟨k, by omega⟩)) := by
  refine ⟨(sumArch_hidden_val p₁ p₂ (k + 1) (by omega) (by omega)).symm,
    (sumArch_hidden_val p₁ p₂ k hk1 (by omega)).symm, ?_⟩
  dsimp only [sumParams]
  rw [dite_eq_right_of_eq_false (eq_false (by change k ≠ 0; omega)),
    dite_eq_right_of_eq_false (eq_false (by change k ≠ L + 1; omega))]

@[simp, grind =] theorem sumParams_shifts {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2)))
    (j : Fin (L + 1)) :
    (sumParams θ₁ θ₂ h0 hlast).shifts j =
      castVec (sumArch_succ_castSucc p₁ p₂ j).symm (Fin.append (θ₁.shifts j) (θ₂.shifts j)) := by
  rfl

private lemma layerEval_sumParams {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2)))
    (z : Fin (p₁ 0) → ℝ) :
    ∀ k (hk : k ≤ L), layerEval (sumParams θ₁ θ₂ h0 hlast) ⟨k, by omega⟩ z =
      castVec (sumArch_hidden_val p₁ p₂ (k + 1) (by omega) (by omega)).symm
        (Fin.append (layerEval θ₁ ⟨k, by omega⟩ z)
          (layerEval θ₂ ⟨k, by omega⟩ (castVec h0 z))) := by
  let z' : Fin (sumArch p₁ p₂ 0) → ℝ := z
  change ∀ k (hk : k ≤ L), layerEval (sumParams θ₁ θ₂ h0 hlast) ⟨k, by omega⟩ z' = _
  intro k; induction k with
  | zero =>
    intro _
    change layerEval (sumParams θ₁ θ₂ h0 hlast) 0 z' =
      castVec _ (Fin.append (layerEval θ₁ 0 z) (layerEval θ₂ 0 (castVec h0 z)))
    obtain ⟨h1', h2', hw0⟩ := sumParams_weights_zero θ₁ θ₂ h0 hlast
    rw [layerEval_zero, layerEval_zero, layerEval_zero, hw0]
    have hz_eq : z' = castVec h2' (castVec h2'.symm z') := rfl
    rw [hz_eq, castMatrix_mulVec_castVec, stackMatrix_mulVec]
    have h1 : (castMatrix rfl (congrArg p₁ Fin.castSucc_zero) (θ₁.weights 0)).mulVec
        (castVec h2'.symm z') = (θ₁.weights 0).mulVec z := by
      rw [castMatrix_mulVec]; rfl
    have h2 : (castMatrix rfl ((congrArg p₂ Fin.castSucc_zero).trans h0.symm)
        (θ₂.weights 0)).mulVec (castVec h2'.symm z') = (θ₂.weights 0).mulVec (castVec h0 z) := by
      rw [castMatrix_mulVec]; rfl
    rw [h1, h2]; rfl
  | succ k ih =>
    intro hk
    have hk' : k ≤ L := by omega
    change layerEval (sumParams θ₁ θ₂ h0 hlast) (Fin.succ ⟨k, by omega⟩) z' =
      castVec _ (Fin.append (layerEval θ₁ (Fin.succ ⟨k, by omega⟩) z)
        (layerEval θ₂ (Fin.succ ⟨k, by omega⟩) (castVec h0 z)))
    rw [layerEval_succ, layerEval_succ, layerEval_succ]
    have ihk : layerEval (sumParams θ₁ θ₂ h0 hlast)
        (⟨k, by omega⟩ : Fin (L + 1)).castSucc z' =
        castVec (sumArch_hidden_val p₁ p₂ (k + 1) (by omega) (by omega)).symm
          (Fin.append (layerEval θ₁ (⟨k, by omega⟩ : Fin (L + 1)).castSucc z)
            (layerEval θ₂ (⟨k, by omega⟩ : Fin (L + 1)).castSucc (castVec h0 z))) := ih hk'
    rw [ihk]
    obtain ⟨h1', h2', hwk⟩ := sumParams_weights_mid θ₁ θ₂ h0 hlast (k + 1) (by omega) hk
    change ((sumParams θ₁ θ₂ h0 hlast).weights ⟨k + 1, by omega⟩).mulVec
      (reluVec ((sumParams θ₁ θ₂ h0 hlast).shifts ⟨k, by omega⟩) _) = _
    have hrel :
        reluVec ((sumParams θ₁ θ₂ h0 hlast).shifts ⟨k, by omega⟩)
          (castVec (sumArch_hidden_val p₁ p₂ (k + 1) (by omega) (by omega)).symm
            (Fin.append (layerEval θ₁ (⟨k, by omega⟩ : Fin (L + 1)).castSucc z)
              (layerEval θ₂ (⟨k, by omega⟩ : Fin (L + 1)).castSucc (castVec h0 z)))) =
        castVec h2'
          (Fin.append
            (reluVec (θ₁.shifts ⟨k, by omega⟩)
              (layerEval θ₁ (⟨k, by omega⟩ : Fin (L + 1)).castSucc z))
            (reluVec (θ₂.shifts ⟨k, by omega⟩)
              (layerEval θ₂ (⟨k, by omega⟩ : Fin (L + 1)).castSucc (castVec h0 z)))) := by
      rw [sumParams_shifts, ← reluVec_append]
      ext i; simp only [reluVec_apply, castVec_apply]
    rw [hwk, hrel, castMatrix_mulVec_castVec, blockDiagMatrix_mulVec]
    ext i; simp only [castVec_apply]; rfl

/-- `eval (sumParams θ₁ θ₂ h0 hlast) z` equals `eval θ₁ z + eval θ₂ (castVec h0 z)` up to the
output cast `sumArch_last`. -/
theorem eval_sumParams {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2)))
    (z : Fin (p₁ 0) → ℝ) :
    eval (sumParams θ₁ θ₂ h0 hlast) z =
      castVec (sumArch_last p₁ p₂).symm
        (eval θ₁ z + castVec hlast.symm (eval θ₂ (castVec h0 z))) := by
  let z' : Fin (sumArch p₁ p₂ 0) → ℝ := z
  have hs : eval (sumParams θ₁ θ₂ h0 hlast) z' =
      ((sumParams θ₁ θ₂ h0 hlast).weights (Fin.last (L + 1))).mulVec
        (reluVec ((sumParams θ₁ θ₂ h0 hlast).shifts (Fin.last L))
          (layerEval (sumParams θ₁ θ₂ h0 hlast) (Fin.last L).castSucc z')) := by
    rw [eval_def]; change layerEval (sumParams θ₁ θ₂ h0 hlast) (Fin.last L).succ z' = _
    exact layerEval_succ (sumParams θ₁ θ₂ h0 hlast) (Fin.last L) z'
  have he1 : eval θ₁ z = (θ₁.weights (Fin.last (L + 1))).mulVec
      (reluVec (θ₁.shifts (Fin.last L)) (layerEval θ₁ (Fin.last L).castSucc z)) := by
    rw [eval_def]; change layerEval θ₁ (Fin.last L).succ z = _
    exact layerEval_succ θ₁ (Fin.last L) z
  have he2 : eval θ₂ (castVec h0 z) = (θ₂.weights (Fin.last (L + 1))).mulVec
      (reluVec (θ₂.shifts (Fin.last L))
        (layerEval θ₂ (Fin.last L).castSucc (castVec h0 z))) := by
    rw [eval_def]; change layerEval θ₂ (Fin.last L).succ (castVec h0 z) = _
    exact layerEval_succ θ₂ (Fin.last L) (castVec h0 z)
  have ihL : layerEval (sumParams θ₁ θ₂ h0 hlast) (Fin.last L).castSucc z' =
      castVec (sumArch_hidden_val p₁ p₂ (L + 1) (by omega) le_rfl).symm
        (Fin.append (layerEval θ₁ (Fin.last L).castSucc z)
          (layerEval θ₂ (Fin.last L).castSucc (castVec h0 z))) :=
    layerEval_sumParams θ₁ θ₂ h0 hlast z L le_rfl
  obtain ⟨h1', h2', hwlast⟩ := sumParams_weights_last θ₁ θ₂ h0 hlast
  have hrel : reluVec ((sumParams θ₁ θ₂ h0 hlast).shifts (Fin.last L))
      (layerEval (sumParams θ₁ θ₂ h0 hlast) (Fin.last L).castSucc z') =
      castVec h2' (Fin.append (reluVec (θ₁.shifts (Fin.last L))
          (layerEval θ₁ (Fin.last L).castSucc z))
        (reluVec (θ₂.shifts (Fin.last L))
          (layerEval θ₂ (Fin.last L).castSucc (castVec h0 z)))) := by
    rw [ihL, sumParams_shifts, ← reluVec_append]
    ext i; simp only [reluVec_apply, castVec_apply]
  change eval (sumParams θ₁ θ₂ h0 hlast) z' = _
  rw [hs, hwlast, hrel, castMatrix_mulVec_castVec, rowConcatMatrix_mulVec,
    castMatrix_mulVec hlast.symm rfl, castVec_rfl, he1, he2]

/-- Coordinatewise form of `eval_sumParams`:
`eval (sumParams θ₁ θ₂ h0 hlast) z i = eval θ₁ z i' + eval θ₂ (castVec h0 z) i''`. -/
@[simp, grind =] theorem eval_sumParams_apply {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2)))
    (z : Fin (p₁ 0) → ℝ) (i : Fin (sumArch p₁ p₂ (Fin.last (L + 2)))) :
    eval (sumParams θ₁ θ₂ h0 hlast) z i =
      eval θ₁ z (Fin.cast (sumArch_last p₁ p₂) i) +
      eval θ₂ (castVec h0 z) (Fin.cast ((sumArch_last p₁ p₂).trans hlast) i) := by
  rw [eval_sumParams]
  simp [castVec_apply]

/-- Weight boundedness for `sumParams`: preserved for every `B ≥ 0`. -/
theorem isWeightBounded_sumParams {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    {θ₁ : Params (L + 1) p₁} {θ₂ : Params (L + 1) p₂}
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2)))
    {B : ℝ} (hB : 0 ≤ B) (hθ₁ : IsWeightBounded θ₁ B) (hθ₂ : IsWeightBounded θ₂ B) :
    IsWeightBounded (sumParams θ₁ θ₂ h0 hlast) B := by
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · dsimp only [sumParams]; split_ifs
    · rw [castMatrix_apply]
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) (Fin.cast _ i)
      · rw [stackMatrix_apply_left, castMatrix_apply]; exact hθ₁.1 0 r _
      · rw [stackMatrix_apply_right, castMatrix_apply]; exact hθ₂.1 0 r _
    · rw [castMatrix_apply]
      refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) (Fin.cast _ k)
      · rw [rowConcatMatrix_apply_left]; exact hθ₁.1 (Fin.last (L + 1)) _ c
      · rw [rowConcatMatrix_apply_right, castMatrix_apply]; exact hθ₂.1 (Fin.last (L + 1)) _ c
    · rw [castMatrix_apply]
      refine Fin.addCases (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) (Fin.cast _ k))
        (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) (Fin.cast _ k)) (Fin.cast _ i)
      · rw [blockDiagMatrix_apply_castAdd_castAdd]; exact hθ₁.1 j r c
      · rw [blockDiagMatrix_apply_castAdd_natAdd, abs_zero]; exact hB
      · rw [blockDiagMatrix_apply_natAdd_castAdd, abs_zero]; exact hB
      · rw [blockDiagMatrix_apply_natAdd_natAdd]; exact hθ₂.1 j r c
  · rw [sumParams_shifts, castVec_apply]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) (Fin.cast _ i)
    · rw [Fin.append_left]; exact hθ₁.2 j i₁
    · rw [Fin.append_right]; exact hθ₂.2 j i₂

/-- Exact hidden sparsity of `sumParams`:
`hiddenSparsity (sumParams θ₁ θ₂ h0 hlast) = hiddenSparsity θ₁ + hiddenSparsity θ₂`. -/
@[simp, grind =] theorem hiddenSparsity_sumParams {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2))) :
    hiddenSparsity (sumParams θ₁ θ₂ h0 hlast) = hiddenSparsity θ₁ + hiddenSparsity θ₂ := by
  rw [hiddenSparsity_def, hiddenSparsity_def, hiddenSparsity_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : vecSparsity ((sumParams θ₁ θ₂ h0 hlast).shifts j) =
      vecSparsity (θ₁.shifts j) + vecSparsity (θ₂.shifts j) := by
    rw [sumParams_shifts, vecSparsity_castVec, vecSparsity_append]
  have hw : matrixSparsity ((sumParams θ₁ θ₂ h0 hlast).weights j.succ) =
      matrixSparsity (θ₁.weights j.succ) + matrixSparsity (θ₂.weights j.succ) := by
    by_cases hjL : j.val = L
    · have hjl : j.succ = Fin.last (L + 1) := Fin.ext (by simp [hjL])
      obtain ⟨_, _, hwlast⟩ := sumParams_weights_last θ₁ θ₂ h0 hlast
      rw [hjl, hwlast, matrixSparsity_castMatrix, matrixSparsity_rowConcatMatrix,
        matrixSparsity_castMatrix]
    · have hjk : j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
      obtain ⟨_, _, hwmid⟩ := sumParams_weights_mid θ₁ θ₂ h0 hlast (j.val + 1) (by omega) (by omega)
      rw [hjk, hwmid, matrixSparsity_castMatrix, matrixSparsity_blockDiagMatrix]
  rw [hv, hw]; ring

/-- Exact total sparsity of `sumParams`:
`totalSparsity (sumParams θ₁ θ₂ h0 hlast) = totalSparsity θ₁ + totalSparsity θ₂`. -/
@[simp, grind =] theorem totalSparsity_sumParams {L : ℕ} {p₁ p₂ : Fin (L + 3) → ℕ}
    (θ₁ : Params (L + 1) p₁) (θ₂ : Params (L + 1) p₂)
    (h0 : p₁ 0 = p₂ 0) (hlast : p₁ (Fin.last (L + 2)) = p₂ (Fin.last (L + 2))) :
    totalSparsity (sumParams θ₁ θ₂ h0 hlast) = totalSparsity θ₁ + totalSparsity θ₂ := by
  obtain ⟨_, _, hw0⟩ := sumParams_weights_zero θ₁ θ₂ h0 hlast
  rw [totalSparsity_def, totalSparsity_def, totalSparsity_def, hiddenSparsity_sumParams,
    hw0, matrixSparsity_castMatrix, matrixSparsity_stackMatrix,
    matrixSparsity_castMatrix, matrixSparsity_castMatrix]
  ring

end Sum

/-! ### 3. Finite-Family Sum and Parallel Concatenation -/

section FamilyCombinators

/-- Base architecture of depth `L + 1` with input width `d`, hidden width `0`, and output width
`m`. -/
@[expose] def zeroHiddenArch (L d m : ℕ) : Fin (L + 3) → ℕ :=
  Fin.cases d (Fin.lastCases m fun _ : Fin (L + 1) ↦ 0)

@[simp, grind =] theorem zeroHiddenArch_zero (L d m : ℕ) : zeroHiddenArch L d m 0 = d := rfl

@[simp, grind =] theorem zeroHiddenArch_last (L d m : ℕ) :
    zeroHiddenArch L d m (Fin.last (L + 2)) = m := by
  rw [zeroHiddenArch, show (Fin.last (L + 2) : Fin (L + 3)) = (Fin.last (L + 1)).succ from rfl,
    Fin.cases_succ, Fin.lastCases_last]

/-- Architecture of the `k`-fold same-depth sum of `p : Fin k → Fin (L + 3) → ℕ`. -/
@[expose] def sumFinArch {L : ℕ} (d m : ℕ) : {k : ℕ} → (Fin k → Fin (L + 3) → ℕ) → Fin (L + 3) → ℕ
  | 0, _ => zeroHiddenArch L d m
  | k + 1, p => sumArch (sumFinArch d m fun i : Fin k ↦ p i.castSucc) (p (Fin.last k))

theorem sumFinArch_zero {L d m : ℕ} :
    ∀ {k : ℕ} (p : Fin k → Fin (L + 3) → ℕ), sumFinArch d m p 0 = d
  | 0, _ => rfl
  | k + 1, p => by
    rw [sumFinArch, sumArch_zero]; exact sumFinArch_zero fun i : Fin k ↦ p i.castSucc

theorem sumFinArch_last {L d m : ℕ} :
    ∀ {k : ℕ} (p : Fin k → Fin (L + 3) → ℕ),
      (∀ i, p i (Fin.last (L + 2)) = m) → sumFinArch d m p (Fin.last (L + 2)) = m
  | 0, _, _ => zeroHiddenArch_last L d m
  | k + 1, p, hlast => by
    rw [sumFinArch, sumArch_last]
    exact sumFinArch_last (fun i : Fin k ↦ p i.castSucc) fun i ↦ hlast i.castSucc

/-- Pointwise hidden-layer width equality: `sumFinArch d m p j.castSucc.succ = ∑ i, p i ...`. -/
theorem sumFinArch_hidden_eq {L d m : ℕ} :
    ∀ {k : ℕ} (p : Fin k → Fin (L + 3) → ℕ) (j : Fin (L + 1)),
      sumFinArch d m p j.castSucc.succ = ∑ i : Fin k, p i j.castSucc.succ
  | 0, _, j => by
    change zeroHiddenArch L d m j.castSucc.succ = _
    rw [zeroHiddenArch, Fin.cases_succ, Fin.lastCases_castSucc, Fintype.sum_empty]
  | k + 1, p, j => by
    rw [sumFinArch, sumArch_castSucc_succ, Fin.sum_univ_castSucc,
      sumFinArch_hidden_eq (fun i : Fin k ↦ p i.castSucc) j]

/-- `k`-fold same-depth sum network realizing `z ↦ ∑ i : Fin k, eval (θ i) z`. -/
def sumFinParams {L d m : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 3) → ℕ},
      ((i : Fin k) → Params (L + 1) (p i)) →
      (∀ i, p i 0 = d) → (∀ i, p i (Fin.last (L + 2)) = m) →
      Params (L + 1) (sumFinArch d m p)
  | 0, _, _, _, _ => zeroParams (L + 1) (zeroHiddenArch L d m)
  | k + 1, p, θ, h0, hlast =>
    sumParams
      (sumFinParams (fun i : Fin k ↦ θ i.castSucc) (fun i ↦ h0 i.castSucc)
        (fun i ↦ hlast i.castSucc))
      (θ (Fin.last k))
      ((sumFinArch_zero fun i : Fin k ↦ p i.castSucc).trans (h0 (Fin.last k)).symm)
      ((sumFinArch_last (fun i : Fin k ↦ p i.castSucc) fun i ↦ hlast i.castSucc).trans
        (hlast (Fin.last k)).symm)

theorem eval_sumFinParams_apply {L d m : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 3) → ℕ}
      (θ : (i : Fin k) → Params (L + 1) (p i))
      (h0 : ∀ i, p i 0 = d) (hlast : ∀ i, p i (Fin.last (L + 2)) = m)
      (z : Fin (sumFinArch d m p 0) → ℝ)
      (r : Fin (sumFinArch d m p (Fin.last (L + 2)))),
      eval (sumFinParams θ h0 hlast) z r =
        ∑ i : Fin k, eval (θ i) (castVec ((sumFinArch_zero p).trans (h0 i).symm) z)
          (Fin.cast ((sumFinArch_last p hlast).trans (hlast i).symm) r)
  | 0, _, _, _, _, z, r => by
    let z' : Fin (zeroHiddenArch L d m 0) → ℝ := z
    let r' : Fin (zeroHiddenArch L d m (Fin.last (L + 2))) := r
    change eval (zeroParams (L + 1) (zeroHiddenArch L d m)) z' r' = _
    rw [eval_zeroParams, Pi.zero_apply, Fintype.sum_empty]
  | k + 1, p, θ, h0, hlast, z, r => by
    let z' : Fin ((sumFinArch d m fun i : Fin k ↦ p i.castSucc) 0) → ℝ := z
    let r' : Fin (sumArch (sumFinArch d m fun i : Fin k ↦ p i.castSucc) (p (Fin.last k))
      (Fin.last (L + 2))) := r
    change eval (sumParams _ (θ (Fin.last k)) _ _) z' r' = _
    rw [eval_sumParams_apply, Fin.sum_univ_castSucc]
    congr 1
    exact eval_sumFinParams_apply (fun i : Fin k ↦ θ i.castSucc) (fun i ↦ h0 i.castSucc)
      (fun i ↦ hlast i.castSucc) z _

theorem isWeightBounded_sumFinParams {L d m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 3) → ℕ}
      {θ : (i : Fin k) → Params (L + 1) (p i)}
      (h0 : ∀ i, p i 0 = d) (hlast : ∀ i, p i (Fin.last (L + 2)) = m),
      (∀ i, IsWeightBounded (θ i) B) →
      IsWeightBounded (sumFinParams θ h0 hlast) B
  | 0, _, _, _, _, _ => by
    dsimp only [sumFinArch, sumFinParams]
    exact isWeightBounded_zeroParams hB
  | k + 1, _, _, h0, hlast, hbd =>
    isWeightBounded_sumParams _ _ hB
      (isWeightBounded_sumFinParams hB (fun i ↦ h0 i.castSucc) (fun i ↦ hlast i.castSucc)
        fun i ↦ hbd i.castSucc)
      (hbd (Fin.last k))

theorem hiddenSparsity_sumFinParams_eq {L d m : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 3) → ℕ}
      (θ : (i : Fin k) → Params (L + 1) (p i))
      (h0 : ∀ i, p i 0 = d) (hlast : ∀ i, p i (Fin.last (L + 2)) = m),
      hiddenSparsity (sumFinParams θ h0 hlast) = ∑ i : Fin k, hiddenSparsity (θ i)
  | 0, _, _, _, _ => by
    dsimp only [sumFinArch, sumFinParams]
    rw [hiddenSparsity_zeroParams, Fintype.sum_empty]
  | k + 1, _, θ, h0, hlast => by
    dsimp only [sumFinArch, sumFinParams]
    rw [hiddenSparsity_sumParams, Fin.sum_univ_castSucc,
      hiddenSparsity_sumFinParams_eq (fun i : Fin k ↦ θ i.castSucc)
        (fun i ↦ h0 i.castSucc) (fun i ↦ hlast i.castSucc)]

theorem totalSparsity_sumFinParams_eq {L d m : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 3) → ℕ}
      (θ : (i : Fin k) → Params (L + 1) (p i))
      (h0 : ∀ i, p i 0 = d) (hlast : ∀ i, p i (Fin.last (L + 2)) = m),
      totalSparsity (sumFinParams θ h0 hlast) = ∑ i : Fin k, totalSparsity (θ i)
  | 0, _, _, _, _ => by
    dsimp only [sumFinArch, sumFinParams]
    rw [totalSparsity_zeroParams, Fintype.sum_empty]
  | k + 1, _, θ, h0, hlast => by
    dsimp only [sumFinArch, sumFinParams]
    rw [totalSparsity_sumParams, Fin.sum_univ_castSucc,
      totalSparsity_sumFinParams_eq (fun i : Fin k ↦ θ i.castSucc)
        (fun i ↦ h0 i.castSucc) (fun i ↦ hlast i.castSucc)]

/-- Base zero-output architecture of depth `L` and input dimension `d`. -/
@[expose] def zeroParallelArch (L d : ℕ) : Fin (L + 2) → ℕ :=
  Fin.cases d fun _ ↦ 0

@[simp, grind =] theorem zeroParallelArch_zero (L d : ℕ) : zeroParallelArch L d 0 = d := rfl

@[simp, grind =] theorem zeroParallelArch_succ (L d : ℕ) (j : Fin (L + 1)) :
    zeroParallelArch L d j.succ = 0 := rfl

/-- Architecture of the `k`-fold parallel concatenation of `p : Fin k → Fin (L + 2) → ℕ` with
shared input dimension `d`. -/
@[expose] def parallelFinArch {L : ℕ} (d : ℕ) :
    {k : ℕ} → (Fin k → Fin (L + 2) → ℕ) → Fin (L + 2) → ℕ
  | 0, _ => zeroParallelArch L d
  | k + 1, p => parallelArch (parallelFinArch d fun i : Fin k ↦ p i.castSucc) (p (Fin.last k))

theorem parallelFinArch_zero {L d : ℕ} :
    ∀ {k : ℕ} (p : Fin k → Fin (L + 2) → ℕ), parallelFinArch d p 0 = d
  | 0, _ => rfl
  | k + 1, p => by
    rw [parallelFinArch, parallelArch_zero]; exact parallelFinArch_zero fun i : Fin k ↦ p i.castSucc

theorem parallelFinArch_succ {L d : ℕ} :
    ∀ {k : ℕ} (p : Fin k → Fin (L + 2) → ℕ) (j : Fin (L + 1)),
      parallelFinArch d p j.succ = ∑ i : Fin k, p i j.succ
  | 0, _, _ => by simp [parallelFinArch]
  | k + 1, p, j => by
    rw [parallelFinArch, parallelArch_succ, Fin.sum_univ_castSucc,
      parallelFinArch_succ (fun i : Fin k ↦ p i.castSucc) j]

/-- `k`-fold parallel concatenation of networks `θ i : Params L (p i)` sharing input `d`. -/
def parallelFinParams {L d : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 2) → ℕ},
      ((i : Fin k) → Params L (p i)) → (∀ i, p i 0 = d) →
      Params L (parallelFinArch d p)
  | 0, _, _, _ => zeroParams L (zeroParallelArch L d)
  | k + 1, p, θ, h0 =>
    parallelParams
      (parallelFinParams (fun i : Fin k ↦ θ i.castSucc) fun i ↦ h0 i.castSucc)
      (θ (Fin.last k))
      ((parallelFinArch_zero fun i : Fin k ↦ p i.castSucc).trans (h0 (Fin.last k)).symm)

private lemma eval_parallelParams_apply {L : ℕ} {p₁ p₂ : Fin (L + 2) → ℕ}
    (θ₁ : Params L p₁) (θ₂ : Params L p₂) (h0 : p₁ 0 = p₂ 0)
    (z : Fin (parallelArch p₁ p₂ 0) → ℝ)
    (r : Fin (parallelArch p₁ p₂ (Fin.last (L + 1)))) :
    eval (parallelParams θ₁ θ₂ h0) z r =
      Fin.append (eval θ₁ (castVec (parallelArch_zero p₁ p₂) z))
        (eval θ₂ (castVec ((parallelArch_zero p₁ p₂).trans h0) z))
        (Fin.cast (by rw [← fin_last_succ, parallelArch_succ] :
          parallelArch p₁ p₂ (Fin.last (L + 1)) =
            p₁ (Fin.last (L + 1)) + p₂ (Fin.last (L + 1))) r) := by
  have h := congrFun (eval_parallelParams θ₁ θ₂ h0 (castVec (parallelArch_zero p₁ p₂) z)) r
  exact h.trans rfl

theorem eval_parallelFinParams_unit {L d : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 2) → ℕ}
      (θ : (i : Fin k) → Params L (p i))
      (h0 : ∀ i, p i 0 = d) (h1 : ∀ i, p i (Fin.last (L + 1)) = 1)
      (z : Fin (parallelFinArch d p 0) → ℝ) (i : Fin k),
      eval (parallelFinParams θ h0) z
        (Fin.cast
          ((parallelFinArch_succ p (Fin.last L)).trans
            (by simp_rw [show (Fin.last L).succ = (Fin.last (L + 1) : Fin (L + 2)) from rfl,
              h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one])).symm
          i) =
        eval (θ i) (castVec ((parallelFinArch_zero p).trans (h0 i).symm) z)
          (Fin.cast (h1 i).symm (0 : Fin 1))
  | 0, _, _, _, _, _, i => i.elim0
  | k + 1, p, θ, h0, h1, z, i => by
    let z' : Fin (parallelArch (parallelFinArch d fun l : Fin k ↦ p l.castSucc)
        (p (Fin.last k)) 0) → ℝ := z
    let r' : Fin (parallelArch (parallelFinArch d fun l : Fin k ↦ p l.castSucc)
        (p (Fin.last k)) (Fin.last (L + 1))) :=
      Fin.cast
        ((parallelFinArch_succ p (Fin.last L)).trans
          (by simp_rw [show (Fin.last L).succ = (Fin.last (L + 1) : Fin (L + 2)) from rfl,
            h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one])).symm
        i
    change eval (parallelParams _ (θ (Fin.last k)) _) z' r' = _
    rw [eval_parallelParams_apply]
    dsimp only [r']
    let harch : parallelArch (parallelFinArch d fun l : Fin k ↦ p l.castSucc)
        (p (Fin.last k)) (Fin.last (L + 1)) =
        parallelFinArch d (fun l : Fin k ↦ p l.castSucc) (Fin.last (L + 1)) +
          p (Fin.last k) (Fin.last (L + 1)) := by
      rw [← fin_last_succ, parallelArch_succ]
    refine Fin.lastCases ?_ ?_ i
    · have hsucc : parallelFinArch d (fun l : Fin k ↦ p l.castSucc) (Fin.last (L + 1)) = k := by
        rw [← fin_last_succ, parallelFinArch_succ]
        simp [fun j : Fin k ↦ h1 j.castSucc]
      have hcast : Fin.cast harch
          (Fin.cast
            ((parallelFinArch_succ p (Fin.last L)).trans
              (by simp_rw [show (Fin.last L).succ = (Fin.last (L + 1) : Fin (L + 2)) from rfl,
                h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                mul_one])).symm
            (Fin.last k)) =
          Fin.natAdd (parallelFinArch d (fun l : Fin k ↦ p l.castSucc) (Fin.last (L + 1)))
            (Fin.cast (h1 (Fin.last k)).symm 0) := by
        ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_zero, add_zero, hsucc]
        rfl
      rw [hcast, Fin.append_right]
      congr 1
    · intro j
      have hcast : Fin.cast harch
          (Fin.cast
            ((parallelFinArch_succ p (Fin.last L)).trans
              (by simp_rw [show (Fin.last L).succ = (Fin.last (L + 1) : Fin (L + 2)) from rfl,
                h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                mul_one])).symm
            j.castSucc) =
          Fin.castAdd (p (Fin.last k) (Fin.last (L + 1)))
            (Fin.cast
              ((parallelFinArch_succ (fun l : Fin k ↦ p l.castSucc) (Fin.last L)).trans (by
                simp_rw [show (Fin.last L).succ = (Fin.last (L + 1) : Fin (L + 2)) from rfl,
                  fun l : Fin k ↦ h1 l.castSucc, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one])).symm j) := by
        ext; simp only [Fin.val_cast, Fin.val_castAdd]; rfl
      rw [hcast, Fin.append_left]
      exact eval_parallelFinParams_unit (fun l : Fin k ↦ θ l.castSucc) (fun l ↦ h0 l.castSucc)
        (fun l ↦ h1 l.castSucc) z j

theorem isWeightBounded_parallelFinParams {L d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 2) → ℕ}
      {θ : (i : Fin k) → Params L (p i)} (h0 : ∀ i, p i 0 = d),
      (∀ i, IsWeightBounded (θ i) B) →
      IsWeightBounded (parallelFinParams θ h0) B
  | 0, _, _, _, _ => by
    dsimp only [parallelFinArch, parallelFinParams]
    exact isWeightBounded_zeroParams hB
  | k + 1, _, _, h0, hbd =>
    isWeightBounded_parallelParams _ hB
      (isWeightBounded_parallelFinParams hB (fun i ↦ h0 i.castSucc) fun i ↦ hbd i.castSucc)
      (hbd (Fin.last k))

theorem hiddenSparsity_parallelFinParams_eq {L d : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 2) → ℕ}
      (θ : (i : Fin k) → Params L (p i)) (h0 : ∀ i, p i 0 = d),
      hiddenSparsity (parallelFinParams θ h0) = ∑ i : Fin k, hiddenSparsity (θ i)
  | 0, _, _, _ => by
    dsimp only [parallelFinArch, parallelFinParams]
    rw [hiddenSparsity_zeroParams, Fintype.sum_empty]
  | k + 1, _, θ, h0 => by
    dsimp only [parallelFinArch, parallelFinParams]
    rw [hiddenSparsity_parallelParams, Fin.sum_univ_castSucc,
      hiddenSparsity_parallelFinParams_eq (fun i : Fin k ↦ θ i.castSucc) fun i ↦ h0 i.castSucc]

theorem totalSparsity_parallelFinParams_eq {L d : ℕ} :
    ∀ {k : ℕ} {p : Fin k → Fin (L + 2) → ℕ}
      (θ : (i : Fin k) → Params L (p i)) (h0 : ∀ i, p i 0 = d),
      totalSparsity (parallelFinParams θ h0) = ∑ i : Fin k, totalSparsity (θ i)
  | 0, _, _, _ => by
    dsimp only [parallelFinArch, parallelFinParams]
    rw [totalSparsity_zeroParams, Fintype.sum_empty]
  | k + 1, _, θ, h0 => by
    dsimp only [parallelFinArch, parallelFinParams]
    rw [totalSparsity_parallelParams, Fin.sum_univ_castSucc,
      totalSparsity_parallelFinParams_eq (fun i : Fin k ↦ θ i.castSucc) fun i ↦ h0 i.castSucc]

end FamilyCombinators

/-! ### 4. Nontrivial Concrete Witnesses and Sharpness -/

section Witnesses

private theorem arch121_zero : 1 = ![1, 2, 1] (0 : Fin 2).castSucc := rfl

private theorem arch121_one : 2 = ![1, 2, 1] (0 : Fin 2).succ := rfl

private theorem arch121_one_mid : 2 = ![1, 2, 1] (Fin.last 1).castSucc := rfl

private theorem arch121_one_succ : 2 = ![1, 2, 1] (Fin.last 0).succ.castSucc := rfl

private theorem arch121_last : 1 = ![1, 2, 1] (Fin.last 2) := rfl

private theorem arch121_last_succ : 1 = ![1, 2, 1] (Fin.last 1).succ := rfl

private lemma matrixSparsity_eq_prod_of_ne_zero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (hW : ∀ i k, W i k ≠ 0) : matrixSparsity W = m * n := by
  have hset : {idx : Fin m × Fin n | W idx.1 idx.2 ≠ 0} = Set.univ := by
    ext ⟨i, k⟩; simp [hW i k]
  rw [matrixSparsity_def, hset, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Depth-`1` ReLU network on `ℝ` realizing the absolute value
`z ↦ |z 0| = relu (z 0) + relu (-z 0)`. -/
def absParams : Params 1 ![1, 2, 1] where
  weights := Fin.cases (motive := fun j : Fin 2 ↦
      Matrix (Fin (![1, 2, 1] j.succ)) (Fin (![1, 2, 1] j.castSucc)) ℝ)
    (castMatrix (show 2 = ![1, 2, 1] (0 : Fin 2).succ from rfl)
      (show 1 = ![1, 2, 1] (0 : Fin 2).castSucc from rfl)
      (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.val = 0 then (1 : ℝ) else -1))
    (Fin.cases (motive := fun j : Fin 1 ↦
      Matrix (Fin (![1, 2, 1] j.succ.succ)) (Fin (![1, 2, 1] j.succ.castSucc)) ℝ)
      (castMatrix (show 1 = ![1, 2, 1] (0 : Fin 1).succ.succ from rfl)
        (show 2 = ![1, 2, 1] (0 : Fin 1).succ.castSucc from rfl)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)))
      (fun j ↦ j.elim0))
  shifts _ := 0

@[simp] private lemma absParams_weights_zero :
    absParams.weights 0 =
      castMatrix (show 2 = ![1, 2, 1] (0 : Fin 2).succ from rfl)
        (show 1 = ![1, 2, 1] (0 : Fin 2).castSucc from rfl)
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.val = 0 then (1 : ℝ) else -1) :=
  rfl

@[simp] private lemma absParams_weights_one :
    absParams.weights 1 =
      castMatrix (show 1 = ![1, 2, 1] (1 : Fin 2).succ from rfl)
        (show 2 = ![1, 2, 1] (1 : Fin 2).castSucc from rfl)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) :=
  rfl

@[simp] private lemma absParams_shifts_zero : absParams.shifts 0 = 0 := rfl

private lemma absParams_weights_zero_apply
    (i : Fin (![1, 2, 1] (0 : Fin 2).succ)) (k : Fin (![1, 2, 1] (0 : Fin 2).castSucc)) :
    absParams.weights 0 i k = if i.val = 0 then 1 else -1 := by
  change (castMatrix (show 2 = ![1, 2, 1] (0 : Fin 2).succ from rfl)
    (show 1 = ![1, 2, 1] (0 : Fin 2).castSucc from rfl)
    (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.val = 0 then (1 : ℝ) else -1)) i k = _
  rw [castMatrix_apply]; rfl

private lemma absParams_weights_one_apply
    (i : Fin (![1, 2, 1] (Fin.last 1).succ)) (k : Fin (![1, 2, 1] (Fin.last 1).castSucc)) :
    absParams.weights (Fin.last 1) i k = 1 := by
  change (castMatrix (show 1 = ![1, 2, 1] (1 : Fin 2).succ from rfl)
    (show 2 = ![1, 2, 1] (1 : Fin 2).castSucc from rfl)
    (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))) i k = _
  rw [castMatrix_apply]; rfl

private lemma absParams_shifts_zero_apply (k : Fin (![1, 2, 1] (Fin.last 0).succ.castSucc)) :
    absParams.shifts (Fin.last 0) k = 0 := rfl

/-- `eval absParams z 0 = |z 0|` for every `z : Fin 1 → ℝ`. -/
@[simp, grind =] theorem eval_absParams (z : Fin 1 → ℝ) (i : Fin 1) :
    eval absParams z i = |z 0| := by
  let z' : Fin (![1, 2, 1] 0) → ℝ := z
  have hev : eval absParams z' =
      (absParams.weights (Fin.last 1)).mulVec
        (reluVec (absParams.shifts (Fin.last 0)) (layerEval absParams (Fin.last 0).castSucc z')) :=
    eval_succ absParams z'
  have h0 : layerEval absParams (Fin.last 0).castSucc z' = (absParams.weights 0).mulVec z' := by
    change layerEval absParams 0 z' = _; exact layerEval_zero absParams z'
  have hmid : ∀ k : Fin 2,
      layerEval absParams (Fin.last 0).castSucc z' (Fin.cast arch121_one k) =
      (if k.val = 0 then 1 else -1) * z 0 := by
    intro k
    rw [h0, Matrix.mulVec_apply_eq_sum]
    refine (Fintype.sum_equiv (Fin.castOrderIso arch121_zero).symm.toEquiv _ _
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_one]
    have hw0 := absParams_weights_zero_apply (Fin.cast arch121_one k) (Fin.cast arch121_zero 0)
    change absParams.weights 0 (Fin.cast arch121_one k) (Fin.cast arch121_zero 0) *
      z' (Fin.cast arch121_zero 0) = _
    rw [hw0]
    rfl
  have hcon := congrFun hev (Fin.cast arch121_last_succ i)
  change eval absParams z i = _ at hcon
  rw [hcon, Matrix.mulVec_apply_eq_sum]
  refine (Fintype.sum_equiv (Fin.castOrderIso arch121_one_mid).symm.toEquiv _ _
    fun _ ↦ rfl).trans ?_
  have hterm : ∀ k : Fin 2,
      absParams.weights (Fin.last 1) (Fin.cast arch121_last_succ i)
          (Fin.cast arch121_one_mid k) *
        reluVec (absParams.shifts (Fin.last 0)) (layerEval absParams (Fin.last 0).castSucc z')
          (Fin.cast arch121_one_mid k) =
      Real.relu ((if k.val = 0 then 1 else -1) * z 0) := fun k ↦ by
    rw [absParams_weights_one_apply, one_mul, reluVec_apply, absParams_shifts_zero_apply, sub_zero]
    exact congrArg Real.relu (hmid k)
  refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
  rw [Fin.sum_univ_two]
  simp [Real.relu_add_relu_neg]

/-- `absParams` is `1`-weight-bounded and has `hiddenSparsity = 2` and `totalSparsity = 4`. -/
theorem absParams_mem_unboundedNetworkClass :
    eval absParams ∈ unboundedNetworkClass 1 ![1, 2, 1] 2 := by
  refine ⟨absParams, rfl, ⟨fun j i k ↦ ?_, fun j i ↦ by simp [absParams]⟩, ?_⟩
  · fin_cases j
    · change |absParams.weights 0 i k| ≤ 1
      rw [absParams_weights_zero, castMatrix_apply]
      fin_cases i <;> simp
    · change |absParams.weights 1 i k| ≤ 1
      rw [absParams_weights_one, castMatrix_apply]
      simp
  · rw [hiddenSparsity_def, Fin.sum_univ_one]
    have hv : vecSparsity (absParams.shifts 0) = 0 := by
      rw [absParams_shifts_zero]; exact vecSparsity_zero _
    have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hw : matrixSparsity (absParams.weights (0 : Fin 1).succ) = 1 * 2 := by
      rw [h1, absParams_weights_one, matrixSparsity_castMatrix]
      exact matrixSparsity_eq_prod_of_ne_zero _ fun _ _ ↦ by simp
    rw [hv, hw]

/-- `absParams` is unbounded on `ℝ`, so `eval absParams ∉ networkClass 1 ![1, 2, 1] 2 F` for every
`F : ℝ`. -/
theorem absParams_not_mem_networkClass (F : ℝ) :
    eval absParams ∉ networkClass 1 ![1, 2, 1] 2 F := by
  rintro ⟨w, _, _, _, hbd⟩
  have hF := hbd (fun _ ↦ |F| + 1) (Fin.cast arch121_last 0)
  have hval : eval absParams (fun _ ↦ |F| + 1) (Fin.cast arch121_last 0) = |(|F| + 1)| :=
    eval_absParams (fun _ : Fin 1 ↦ |F| + 1) 0
  rw [hval, abs_of_pos (by positivity), abs_of_pos (by positivity)] at hF
  linarith [le_abs_self F]

/-- Depth-`1` ReLU network realizing the `[0, 1]`-clipped ramp `z ↦ relu (z 0) - relu (z 0 - 1)`,
which belongs to `networkClass 1 ![1, 2, 1] 3 1`. -/
def clipParams : Params 1 ![1, 2, 1] where
  weights := Fin.cases (motive := fun j : Fin 2 ↦
      Matrix (Fin (![1, 2, 1] j.succ)) (Fin (![1, 2, 1] j.castSucc)) ℝ)
    (castMatrix (show 2 = ![1, 2, 1] (0 : Fin 2).succ from rfl)
      (show 1 = ![1, 2, 1] (0 : Fin 2).castSucc from rfl)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)))
    (Fin.cases (motive := fun j : Fin 1 ↦
      Matrix (Fin (![1, 2, 1] j.succ.succ)) (Fin (![1, 2, 1] j.succ.castSucc)) ℝ)
      (castMatrix (show 1 = ![1, 2, 1] (0 : Fin 1).succ.succ from rfl)
        (show 2 = ![1, 2, 1] (0 : Fin 1).succ.castSucc from rfl)
        (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1))
      (fun j ↦ j.elim0))
  shifts j := castVec (by obtain rfl : j = 0 := Fin.eq_zero j; rfl) (![0, 1] : Fin 2 → ℝ)

@[simp] private lemma clipParams_weights_zero :
    clipParams.weights 0 =
      castMatrix (show 2 = ![1, 2, 1] (0 : Fin 2).succ from rfl)
        (show 1 = ![1, 2, 1] (0 : Fin 2).castSucc from rfl)
        (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) :=
  rfl

@[simp] private lemma clipParams_weights_one :
    clipParams.weights 1 =
      castMatrix (show 1 = ![1, 2, 1] (1 : Fin 2).succ from rfl)
        (show 2 = ![1, 2, 1] (1 : Fin 2).castSucc from rfl)
        (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1) :=
  rfl

@[simp] private lemma clipParams_shifts_zero :
    clipParams.shifts 0 =
      castVec (show 2 = ![1, 2, 1] (0 : Fin 1).succ.castSucc from rfl) (![0, 1] : Fin 2 → ℝ) :=
  rfl

private lemma clipParams_weights_zero_apply
    (i : Fin (![1, 2, 1] (0 : Fin 2).succ)) (k : Fin (![1, 2, 1] (0 : Fin 2).castSucc)) :
    clipParams.weights 0 i k = 1 := by
  change (castMatrix (show 2 = ![1, 2, 1] (0 : Fin 2).succ from rfl)
    (show 1 = ![1, 2, 1] (0 : Fin 2).castSucc from rfl)
    (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))) i k = _
  rw [castMatrix_apply]; rfl

private lemma clipParams_weights_one_apply
    (i : Fin (![1, 2, 1] (Fin.last 1).succ)) (k : Fin (![1, 2, 1] (Fin.last 1).castSucc)) :
    clipParams.weights (Fin.last 1) i k = if k.val = 0 then 1 else -1 := by
  change (castMatrix (show 1 = ![1, 2, 1] (1 : Fin 2).succ from rfl)
    (show 2 = ![1, 2, 1] (1 : Fin 2).castSucc from rfl)
    (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k.val = 0 then (1 : ℝ) else -1)) i k = _
  rw [castMatrix_apply]; rfl

private lemma clipParams_shifts_zero_apply (k : Fin 2) :
    clipParams.shifts (Fin.last 0) (Fin.cast arch121_one_mid k) = if k.val = 0 then 0 else 1 := by
  change (![0, 1] : Fin 2 → ℝ) k = _
  fin_cases k <;> rfl

/-- `eval clipParams z 0 = Real.relu (z 0) - Real.relu (z 0 - 1)` lies in `[0, 1]`. -/
theorem eval_clipParams (z : Fin 1 → ℝ) (i : Fin 1) :
    eval clipParams z i = Real.relu (z 0) - Real.relu (z 0 - 1) := by
  let z' : Fin (![1, 2, 1] 0) → ℝ := z
  have hev : eval clipParams z' =
      (clipParams.weights (Fin.last 1)).mulVec
        (reluVec (clipParams.shifts (Fin.last 0))
          (layerEval clipParams (Fin.last 0).castSucc z')) :=
    eval_succ clipParams z'
  have h0 : layerEval clipParams (Fin.last 0).castSucc z' = (clipParams.weights 0).mulVec z' := by
    change layerEval clipParams 0 z' = _; exact layerEval_zero clipParams z'
  have hmid : ∀ k : Fin 2,
      layerEval clipParams (Fin.last 0).castSucc z' (Fin.cast arch121_one k) = z 0 := by
    intro k
    rw [h0, Matrix.mulVec_apply_eq_sum]
    refine (Fintype.sum_equiv (Fin.castOrderIso arch121_zero).symm.toEquiv _ _
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_one]
    have hw0 := clipParams_weights_zero_apply (Fin.cast arch121_one k) (Fin.cast arch121_zero 0)
    change clipParams.weights 0 (Fin.cast arch121_one k) (Fin.cast arch121_zero 0) *
      z' (Fin.cast arch121_zero 0) = _
    rw [hw0, one_mul]
    rfl
  have hcon := congrFun hev (Fin.cast arch121_last_succ i)
  change eval clipParams z i = _ at hcon
  rw [hcon, Matrix.mulVec_apply_eq_sum]
  refine (Fintype.sum_equiv (Fin.castOrderIso arch121_one_mid).symm.toEquiv _ _
    fun _ ↦ rfl).trans ?_
  have hterm : ∀ k : Fin 2,
      clipParams.weights (Fin.last 1) (Fin.cast arch121_last_succ i)
          (Fin.cast arch121_one_mid k) *
        reluVec (clipParams.shifts (Fin.last 0)) (layerEval clipParams (Fin.last 0).castSucc z')
          (Fin.cast arch121_one_mid k) =
      (if k.val = 0 then 1 else -1) *
        Real.relu (z 0 - (if k.val = 0 then 0 else 1)) := fun k ↦ by
    rw [clipParams_weights_one_apply, reluVec_apply, clipParams_shifts_zero_apply]
    have hm : layerEval clipParams (Fin.last 0).castSucc z' (Fin.cast arch121_one_mid k) =
        z 0 := hmid k
    rw [hm]
    rfl
  refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
  rw [Fin.sum_univ_two]
  norm_num [sub_zero, sub_eq_add_neg]

/-- Positive bounded membership witness: `eval clipParams ∈ networkClass 1 ![1, 2, 1] 3 1`. -/
theorem clipParams_mem_networkClass :
    eval clipParams ∈ networkClass 1 ![1, 2, 1] 3 1 := by
  refine ⟨clipParams, rfl, ?_, ?_, ?_⟩
  · refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
    · fin_cases j
      · change |clipParams.weights 0 i k| ≤ 1
        rw [clipParams_weights_zero, castMatrix_apply]; simp
      · change |clipParams.weights 1 i k| ≤ 1
        rw [clipParams_weights_one, castMatrix_apply]
        fin_cases k <;> simp
    · obtain rfl : j = 0 := Fin.eq_zero j
      rw [clipParams_shifts_zero, castVec_apply]
      fin_cases i <;> simp
  · rw [hiddenSparsity_def, Fin.sum_univ_one]
    have hv : vecSparsity (clipParams.shifts 0) = 1 := by
      rw [clipParams_shifts_zero, vecSparsity_castVec]
      have hset : {k : Fin 2 | (![0, 1] : Fin 2 → ℝ) k ≠ 0} = {1} := by
        ext k; fin_cases k <;> simp
      rw [vecSparsity_def, hset, Set.ncard_singleton]
    have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hw : matrixSparsity (clipParams.weights (0 : Fin 1).succ) = 1 * 2 := by
      rw [h1, clipParams_weights_one, matrixSparsity_castMatrix]
      exact matrixSparsity_eq_prod_of_ne_zero _ fun _ k ↦ by fin_cases k <;> simp
    rw [hw, hv]
  · intro z i
    let z' : Fin 1 → ℝ := z
    have hval : eval clipParams z' (Fin.cast arch121_last.symm i) =
        Real.relu (z' 0) - Real.relu (z' 0 - 1) :=
      eval_clipParams z' (Fin.cast arch121_last.symm i)
    change |eval clipParams z' (Fin.cast arch121_last.symm i)| ≤ 1
    rw [hval, Real.relu_def, Real.relu_def]
    have h1 : max 0 (z' 0) - max 0 (z' 0 - 1) ∈ Set.Icc (0 : ℝ) 1 := by
      rcases le_total (z' 0) 0 with hz0 | hz0
      · rw [max_eq_left hz0, max_eq_left (by linarith), sub_zero]; exact ⟨le_rfl, zero_le_one⟩
      · rcases le_total (z' 0) 1 with hz1 | hz1
        · rw [max_eq_right hz0, max_eq_left (by linarith), sub_zero]; exact ⟨hz0, hz1⟩
        · rw [max_eq_right hz0, max_eq_right (by linarith)]; norm_num
    rw [abs_le]; exact ⟨by linarith [h1.1], h1.2⟩

/-- Depth-`0` linear networks vanish at `0`, so the constant function `z ↦ 1` cannot be realized at
depth `L = 0` (`constParams` requires `L ≥ 1`). -/
theorem not_exists_linear_eval_const_one (d m : ℕ) [NeZero m] :
    ¬ ∃ θ : Params 0 ![d, m], ∀ z : Fin d → ℝ, eval θ z = fun _ ↦ 1 := by
  rintro ⟨θ, hθ⟩
  have hev : eval θ (0 : Fin d → ℝ) = 0 := (eval_zero θ 0).trans (Matrix.mulVec_zero _)
  have h1 := hθ 0
  have h0 := congrFun (hev.symm.trans h1) ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  norm_num at h0

/-- Sharpness witness for the `(p 0 + 1) * s` bound in `exists_params_eq_eval_totalSparsity_le`:
a depth-`1` parameter tuple with `p 0 = 2`, `p 1 = 1`, `p 2 = 1`, `hiddenSparsity θ = 1`
(one nonzero entry in `W₁`, zero shift), and a dense input matrix `W₀` has `totalSparsity θ = 3 =
(2 + 1) * 1`. -/
theorem rowZeroing_sharp_witness :
    ∃ θ : Params 1 ![2, 1, 1],
      IsWeightBounded θ 1 ∧ hiddenSparsity θ = 1 ∧ totalSparsity θ = (2 + 1) * 1 := by
  let θ : Params 1 ![2, 1, 1] :=
    { weights := Fin.cases (motive := fun j : Fin 2 ↦
          Matrix (Fin (![2, 1, 1] j.succ)) (Fin (![2, 1, 1] j.castSucc)) ℝ)
        (castMatrix (show 1 = ![2, 1, 1] (0 : Fin 2).succ from rfl)
          (show 2 = ![2, 1, 1] (0 : Fin 2).castSucc from rfl)
          (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)))
        (Fin.cases (motive := fun j : Fin 1 ↦
          Matrix (Fin (![2, 1, 1] j.succ.succ)) (Fin (![2, 1, 1] j.succ.castSucc)) ℝ)
          (castMatrix (show 1 = ![2, 1, 1] (0 : Fin 1).succ.succ from rfl)
            (show 1 = ![2, 1, 1] (0 : Fin 1).succ.castSucc from rfl)
            (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)))
          (fun j ↦ j.elim0))
      shifts _ := 0 }
  have hw0_eq : θ.weights 0 =
      castMatrix (show 1 = ![2, 1, 1] (0 : Fin 2).succ from rfl)
        (show 2 = ![2, 1, 1] (0 : Fin 2).castSucc from rfl)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) :=
    rfl
  have hw1_eq : θ.weights 1 =
      castMatrix (show 1 = ![2, 1, 1] (1 : Fin 2).succ from rfl)
        (show 1 = ![2, 1, 1] (1 : Fin 2).castSucc from rfl)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) :=
    rfl
  have hhid : hiddenSparsity θ = 1 := by
    rw [hiddenSparsity_def, Fin.sum_univ_one]
    have hv : vecSparsity (θ.shifts 0) = 0 := vecSparsity_zero _
    have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hw : matrixSparsity (θ.weights (0 : Fin 1).succ) = 1 * 1 := by
      rw [h1, hw1_eq, matrixSparsity_castMatrix]
      exact matrixSparsity_eq_prod_of_ne_zero _ fun _ _ ↦ by simp
    rw [hv, hw]
  refine ⟨θ, ⟨fun j i k ↦ ?_, fun j i ↦ by simp [θ]⟩, hhid, ?_⟩
  · fin_cases j
    · change |θ.weights 0 i k| ≤ 1; rw [hw0_eq, castMatrix_apply]; simp
    · change |θ.weights 1 i k| ≤ 1; rw [hw1_eq, castMatrix_apply]; simp
  · have hw0 : matrixSparsity (θ.weights 0) = 1 * 2 := by
      rw [hw0_eq, matrixSparsity_castMatrix]
      exact matrixSparsity_eq_prod_of_ne_zero _ fun _ _ ↦ by simp
    rw [totalSparsity_def, hw0, hhid]

end Witnesses

end ReluNetwork
