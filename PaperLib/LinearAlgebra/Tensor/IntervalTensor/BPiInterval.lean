module

public import PaperLib.LinearAlgebra.Tensor.IntervalTensor.BPiTensor

/-!
# Interval $B_{\pi}^{R^I}$-Tensors and Their Structural Properties

Reusable foundations for interval $B_{\pi}^{R^I}$-tensors on real interval cubic tensors
`PaperLib.IntervalTensor m n ℝ`, extending deterministic `PaperLib.CubicTensor.IsBPiRTensor` to
closed tensor intervals with a shared weight vector `π : Fin n → ℝ`.

## Main definitions

* `PaperLib.IntervalTensor.IsIntervalBPiRTensor`: predicate for interval
  $B_{\pi}^{R^I}$-tensors (`_def`, `@[grind =]` `_iff`).
* `PaperLib.IntervalTensor.bPiIntervalNonZWitness`: symmetric order-2, dimension-2 interval
  $B_{\pi}^{R^I}$-tensor that is not an interval $Z$-tensor.

## Main results

* **Basic properties**: `PaperLib.IntervalTensor.IsIntervalBPiRTensor.pos_order`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.bpiWeight`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.mono_weight`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.permModes`.
* **Interval $P$-tensor and positive definiteness consequences**:
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.isIntervalPowPTensor_of_odd`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.isIntervalPosDef_of_even_symmetric`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.isIntervalPTensor_of_even_symmetric`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.isIntervalPowPTensor_of_even_symmetric`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.isIntervalPowPTensor`.
* **Endpoint entry bounds**:
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.lower_diag_gt_max_rowSum`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.lower_diag_gt_upper_offDiag_of_piProd_le`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.lower_diag_gt_upper_offDiag_of_argmax`,
  `PaperLib.IntervalTensor.IsIntervalBPiRTensor.upper_offDiag_neg_of_piProd_eq_zero`.
* **Non-vacuity and separation witnesses**:
  `PaperLib.IntervalTensor.isSymmetric_bPiIntervalNonZWitness`,
  `PaperLib.IntervalTensor.not_isIntervalZTensor_bPiIntervalNonZWitness`,
  `PaperLib.IntervalTensor.isIntervalBPiRTensor_bPiIntervalNonZWitness`,
  `PaperLib.IntervalTensor.exists_isIntervalBPiRTensor_not_isIntervalZTensor`.

## References

* H. Orera and J. M. Peña, *$B_\pi^R$-tensors*, Linear Algebra Appl. 582 (2019), 159–174.
  doi:10.1016/j.laa.2019.07.015
* L. Qi and Y. Song, *An even order symmetric $B$ tensor is positive definite*,
  Linear Algebra Appl. 457 (2014), 303–312. doi:10.1016/j.laa.2014.05.026
* J. Rohn, *Positive definiteness and stability of interval matrices*,
  SIAM J. Matrix Anal. Appl. 15 (1994), 175–184. doi:10.1137/s0895479891219216
* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
  doi:10.1137/1.9781611974751
-/

public section

open scoped Matrix

namespace PaperLib.IntervalTensor

/-! ### Section 1: Interval `B_π^{R^I}`-tensors and their structural properties -/

section IntervalBPiR
variable {m n : ℕ}

/-- An interval tensor `AI : IntervalTensor m n ℝ` is an **interval $B_{\pi}^{R^I}$-tensor** if
every member `A ∈ AI` is a deterministic `B_π^R`-tensor with the same weight vector
`π : Fin n → ℝ`. -/
@[expose] def IsIntervalBPiRTensor (AI : IntervalTensor m n ℝ) (π : Fin n → ℝ) : Prop :=
  ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → CubicTensor.IsBPiRTensor A π

theorem isIntervalBPiRTensor_def (AI : IntervalTensor m n ℝ) (π : Fin n → ℝ) :
    AI.IsIntervalBPiRTensor π =
      (∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → CubicTensor.IsBPiRTensor A π) := rfl

@[grind =] theorem isIntervalBPiRTensor_iff (AI : IntervalTensor m n ℝ) (π : Fin n → ℝ) :
    AI.IsIntervalBPiRTensor π ↔
      ∀ A : _root_.CubicTensor m n ℝ, A ∈ AI → CubicTensor.IsBPiRTensor A π := Iff.rfl

/-- Every interval $B_{\pi}^{R^I}$-tensor has positive order `0 < m` and valid weight `π`. -/
theorem IsIntervalBPiRTensor.pos_order {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ}
    (hAI : AI.IsIntervalBPiRTensor π) : 0 < m :=
  (hAI AI.lower AI.lower_mem).pos_order

theorem IsIntervalBPiRTensor.bpiWeight {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ}
    (hAI : AI.IsIntervalBPiRTensor π) : CubicTensor.IsBPiWeight m π :=
  (hAI AI.lower AI.lower_mem).bpiWeight

/-- Weight monotonicity for interval $B_{\pi}^{R^I}$-tensors. -/
theorem IsIntervalBPiRTensor.mono_weight {AI : IntervalTensor m n ℝ} {π α : Fin n → ℝ}
    (hAI : AI.IsIntervalBPiRTensor π) (hα : CubicTensor.IsBPiWeight m α)
    (hle : ∀ j, π j ≤ α j) : AI.IsIntervalBPiRTensor α :=
  fun A hA ↦ (hAI A hA).mono_weight hα hle

/-- Mode permutation fixing mode `0` preserves interval $B_{\pi}^{R^I}$-tensors. -/
theorem IsIntervalBPiRTensor.permModes {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ}
    (hAI : AI.IsIntervalBPiRTensor π) (hm : 0 < m) {σ : Equiv.Perm (Fin m)}
    (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) : (AI.permModes σ).IsIntervalBPiRTensor π := by
  intro B hB
  rw [mem_permModes_iff] at hB
  have hσ' : σ ⟨0, hm⟩ = ⟨0, hm⟩ := hσ
  have hB' := (hAI (CubicTensor.permModes B σ.symm) hB).permModes hm hσ'
  have h1 : σ * Equiv.symm σ = 1 := Equiv.Perm.ext fun x ↦ Equiv.apply_symm_apply σ x
  rwa [CubicTensor.permModes_permModes, h1, CubicTensor.permModes_one] at hB'

/-- Every odd-order interval $B_{\pi}^{R^I}$-tensor is an interval power `P`-tensor (proved
directly memberwise without relying on odd-order Rohn corner equivalence). -/
theorem IsIntervalBPiRTensor.isIntervalPowPTensor_of_odd (ho : Odd m) {AI : IntervalTensor m n ℝ}
    {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π) : AI.IsIntervalPowPTensor :=
  fun A hA ↦ (hAI A hA).isPowPTensor_of_odd ho

/-- Every even-order symmetric interval $B_{\pi}^{R^I}$-tensor is positive definite (via its Rohn
corners), hence an interval `P`-tensor and interval power `P`-tensor. -/
theorem IsIntervalBPiRTensor.isIntervalPosDef_of_even_symmetric (he : Even m)
    {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π)
    (hSymm : AI.IsSymmetric) : AI.IsIntervalPosDef := by
  rw [isIntervalPosDef_iff_forall_corner]
  intro z hz
  exact (hAI (AI.corner z) (AI.corner_mem hz)).isPosDef_of_isSymmetric he (hSymm.corner z)

theorem IsIntervalBPiRTensor.isIntervalPTensor_of_even_symmetric (he : Even m)
    {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π)
    (hSymm : AI.IsSymmetric) : AI.IsIntervalPTensor :=
  fun A hA ↦ (hAI.isIntervalPosDef_of_even_symmetric he hSymm A hA).isPTensor hAI.pos_order

theorem IsIntervalBPiRTensor.isIntervalPowPTensor_of_even_symmetric (he : Even m)
    {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π)
    (hSymm : AI.IsSymmetric) : AI.IsIntervalPowPTensor :=
  (isIntervalPowPTensor_iff_isIntervalPTensor_of_even he hAI.pos_order AI).mpr
    (hAI.isIntervalPTensor_of_even_symmetric he hSymm)

/-- Unified interval power `P`-tensor theorem for interval $B_{\pi}^{R^I}$-tensors (covering both
odd `m` and even symmetric `AI`). -/
theorem IsIntervalBPiRTensor.isIntervalPowPTensor {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ}
    (hAI : AI.IsIntervalBPiRTensor π) (hParity : Odd m ∨ (Even m ∧ AI.IsSymmetric)) :
    AI.IsIntervalPowPTensor := by
  rcases hParity with ho | ⟨he, hSymm⟩
  · exact hAI.isIntervalPowPTensor_of_odd ho
  · exact hAI.isIntervalPowPTensor_of_even_symmetric he hSymm

private noncomputable def upperOffDiagTensor {m n : ℕ} (hm : 0 < m)
    (AI : IntervalTensor m n ℝ) : _root_.CubicTensor m n ℝ :=
  fun idx ↦ if idx = fun _ ↦ idx ⟨0, hm⟩ then AI.lower idx else AI.upper idx

private lemma upperOffDiagTensor_mem {m n : ℕ} (hm : 0 < m) (AI : IntervalTensor m n ℝ) :
    upperOffDiagTensor hm AI ∈ AI := by
  rw [mem_iff]; refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
  · dsimp [upperOffDiagTensor]; split_ifs
    · exact le_rfl
    · exact AI.lower_le_upper idx
  · dsimp [upperOffDiagTensor]; split_ifs
    · exact AI.lower_le_upper idx
    · exact le_rfl

/-- Endpoint entry inequalities for an interval $B_{\pi}^{R^I}$-tensor (`m ≥ 2`, `n ≥ 2` for part
`(a)`): lower diagonal exceeds both `π_i^{m-1} R_i(AI.lower)` and `π_i^{m-1} (AI.lower_{i...i} +
∑_{J ≠ (i,...,i)} AI.upper_{i J})`. -/
theorem IsIntervalBPiRTensor.lower_diag_gt_max_rowSum (hm : 2 ≤ m) (hn : 2 ≤ n)
    {AI : IntervalTensor m n ℝ} {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π) (i : Fin n) :
    max
      (π i ^ (m - 1) * AI.lower.rowSum i)
      (π i ^ (m - 1) *
        (AI.lower (fun _ ↦ i) +
          ∑ J ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i),
            AI.upper (CubicTensor.rowTailIdx hAI.pos_order i J)))
      < AI.lower (fun _ ↦ i) := by
  have hm0 := hAI.pos_order
  have h1 := (hAI AI.lower AI.lower_mem).diag_gt_piProd_mul_rowSum hm hn i
  rw [CubicTensor.piProd_const] at h1
  let A1 := upperOffDiagTensor hm0 AI
  have hA1_mem : A1 ∈ AI := upperOffDiagTensor_mem hm0 AI
  have h2 := (hAI A1 hA1_mem).diag_gt_piProd_mul_rowSum hm hn i
  have hA1_diag : A1 (fun _ ↦ i) = AI.lower (fun _ ↦ i) := by
    simp [A1, upperOffDiagTensor]
  have hA1_row : A1.rowSum i =
      AI.lower (fun _ ↦ i) +
        ∑ J ∈ Finset.univ.erase (fun _ : Fin (m - 1) ↦ i),
          AI.upper (CubicTensor.rowTailIdx hm0 i J) := by
    rw [CubicTensor.rowSum_eq_sum_rowTailIdx hm0,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m - 1) ↦ i))]
    have hdiag_t : A1 (CubicTensor.rowTailIdx hm0 i (fun _ ↦ i)) = AI.lower (fun _ ↦ i) := by
      have : CubicTensor.rowTailIdx hm0 i (fun _ ↦ i) = fun _ ↦ i := by
        rw [CubicTensor.rowTailIdx_eq_const_iff]
      rw [this]; exact hA1_diag
    rw [hdiag_t]
    congr 1
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hne : CubicTensor.rowTailIdx hm0 i J ≠
        fun _ ↦ (CubicTensor.rowTailIdx hm0 i J) ⟨0, hm0⟩ := by
      rw [CubicTensor.rowTailIdx_head, CubicTensor.rowTailIdx_ne_const_iff]
      exact Finset.ne_of_mem_erase hJ
    dsimp [A1, upperOffDiagTensor]; split_ifs with h
    · exact absurd h hne
    · rfl
  rw [CubicTensor.piProd_const, hA1_diag, hA1_row] at h2
  exact max_lt h1 h2

/-- When `piProd π J ≤ π i ^ (m - 1)` (`J ≠ fun _ ↦ i`), lower diagonal strictly exceeds upper
off-diagonal entry: `AI.upper (rowTailIdx hm i J) < AI.lower (fun _ ↦ i)`. -/
theorem IsIntervalBPiRTensor.lower_diag_gt_upper_offDiag_of_piProd_le {AI : IntervalTensor m n ℝ}
    {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π) (hm : 0 < m) {i : Fin n}
    {J : Fin (m - 1) → Fin n} (hJ : J ≠ fun _ ↦ i)
    (hle : CubicTensor.piProd π J ≤ π i ^ (m - 1)) :
    AI.upper (CubicTensor.rowTailIdx hm i J) < AI.lower (fun _ ↦ i) := by
  let A1 := upperOffDiagTensor hm AI
  have h1 := (hAI A1 (upperOffDiagTensor_mem hm AI)).diag_gt_offDiag_of_piProd_ge hm hJ
    (by simpa [CubicTensor.piProd_const] using hle)
  have hdiag : A1 (fun _ ↦ i) = AI.lower (fun _ ↦ i) := by simp [A1, upperOffDiagTensor]
  have hoff : A1 (CubicTensor.rowTailIdx hm i J) = AI.upper (CubicTensor.rowTailIdx hm i J) := by
    have hne : CubicTensor.rowTailIdx hm i J ≠
        fun _ ↦ (CubicTensor.rowTailIdx hm i J) ⟨0, hm⟩ := by
      rw [CubicTensor.rowTailIdx_head, CubicTensor.rowTailIdx_ne_const_iff]; exact hJ
    dsimp [A1, upperOffDiagTensor]; split_ifs with h
    · exact absurd h hne
    · rfl
  rwa [hdiag, hoff] at h1

theorem IsIntervalBPiRTensor.lower_diag_gt_upper_offDiag_of_argmax {AI : IntervalTensor m n ℝ}
    {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π) (hm : 0 < m) {k : Fin n}
    (hk : ∀ j : Fin n, π j ≤ π k) {J : Fin (m - 1) → Fin n} (hJ : J ≠ fun _ ↦ k) :
    AI.upper (CubicTensor.rowTailIdx hm k J) < AI.lower (fun _ ↦ k) := by
  apply hAI.lower_diag_gt_upper_offDiag_of_piProd_le hm hJ
  rw [← CubicTensor.piProd_const]
  have hπ0 : ∀ j : Fin n, 0 ≤ π j := ((CubicTensor.isBPiWeight_iff m π).mp hAI.bpiWeight).1
  exact Finset.prod_le_prod₀ (fun l _ ↦ hπ0 (J l)) (fun l _ ↦ hk (J l))

/-- When `piProd π J = 0`, the upper off-diagonal entry is strictly negative. -/
theorem IsIntervalBPiRTensor.upper_offDiag_neg_of_piProd_eq_zero {AI : IntervalTensor m n ℝ}
    {π : Fin n → ℝ} (hAI : AI.IsIntervalBPiRTensor π) (hm : 0 < m) {i : Fin n}
    {J : Fin (m - 1) → Fin n} (hJ : J ≠ fun _ ↦ i) (h0 : CubicTensor.piProd π J = 0) :
    AI.upper (CubicTensor.rowTailIdx hm i J) < 0 :=
  (hAI AI.upper AI.upper_mem).offDiag_neg_of_piProd_eq_zero hm hJ h0

end IntervalBPiR

/-! ### Section 2: Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-degenerate symmetric order-2, dimension-2 interval tensor with diagonal `[2, 2]` and
off-diagonal `[0, 1/2]`: an interval `B_π^{R^I}`-tensor for `π = ![1/2, 1/2]` that is NOT an
interval `Z`-tensor. -/
noncomputable def bPiIntervalNonZWitness : IntervalTensor 2 2 ℝ :=
  ofBounds
    (_root_.CubicTensor.ofMatrix (Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0))
    (_root_.CubicTensor.ofMatrix (Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1 / 2))
    (fun idx ↦ by
      simp only [_root_.CubicTensor.ofMatrix_apply, Matrix.of_apply]
      split_ifs <;> norm_num)

theorem isSymmetric_bPiIntervalNonZWitness : bPiIntervalNonZWitness.IsSymmetric := by
  rw [isSymmetric_iff_bounds]; refine ⟨?_, ?_⟩
  · rw [bPiIntervalNonZWitness, lower_ofBounds, _root_.CubicTensor.isSymmetric_ofMatrix_iff]
    ext i j; simp [Matrix.transpose_apply, eq_comm]
  · rw [bPiIntervalNonZWitness, upper_ofBounds, _root_.CubicTensor.isSymmetric_ofMatrix_iff]
    ext i j; simp [Matrix.transpose_apply, eq_comm]

theorem not_isIntervalZTensor_bPiIntervalNonZWitness :
    ¬ bPiIntervalNonZWitness.IsIntervalZTensor := by
  rw [isIntervalZTensor_iff_upper]
  intro hu
  have h01 := hu ![0, 1] ⟨0, 1, by decide⟩
  simp only [bPiIntervalNonZWitness, upper_ofBounds, _root_.CubicTensor.ofMatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

theorem isIntervalBPiRTensor_bPiIntervalNonZWitness :
    bPiIntervalNonZWitness.IsIntervalBPiRTensor ![1 / 2, 1 / 2] := by
  intro A hA
  rw [CubicTensor.isBPiRTensor_iff]
  refine ⟨by decide, ?_, fun i ↦ ?_⟩
  · apply CubicTensor.isBPiWeight_of_pos_sum_le_one (by decide : 0 < 2)
    · intro j; fin_cases j <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  · have hrow : A.rowSum i = A ![i, 0] + A ![i, 1] := by
      rw [_root_.CubicTensor.rowSum_two_eq_sum, Fin.sum_univ_two]
    have hl00 : bPiIntervalNonZWitness.lower ![0, 0] = 2 := by
      rw [bPiIntervalNonZWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
    have hl11 : bPiIntervalNonZWitness.lower ![1, 1] = 2 := by
      rw [bPiIntervalNonZWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
    have hl01 : bPiIntervalNonZWitness.lower ![0, 1] = 0 := by
      rw [bPiIntervalNonZWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
    have hu01 : bPiIntervalNonZWitness.upper ![0, 1] = 1 / 2 := by
      rw [bPiIntervalNonZWitness, upper_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
    have hl10 : bPiIntervalNonZWitness.lower ![1, 0] = 0 := by
      rw [bPiIntervalNonZWitness, lower_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
    have hu10 : bPiIntervalNonZWitness.upper ![1, 0] = 1 / 2 := by
      rw [bPiIntervalNonZWitness, upper_ofBounds, _root_.CubicTensor.ofMatrix_apply]; simp
    have h00 : (2 : ℝ) ≤ A ![0, 0] := hl00 ▸ hA.1 ![0, 0]
    have h11 : (2 : ℝ) ≤ A ![1, 1] := hl11 ▸ hA.1 ![1, 1]
    have h01l : (0 : ℝ) ≤ A ![0, 1] := hl01 ▸ hA.1 ![0, 1]
    have h01u : A ![0, 1] ≤ 1 / 2 := hu01 ▸ hA.2 ![0, 1]
    have h10l : (0 : ℝ) ≤ A ![1, 0] := hl10 ▸ hA.1 ![1, 0]
    have h10u : A ![1, 0] ≤ 1 / 2 := hu10 ▸ hA.2 ![1, 0]
    fin_cases i
    · refine ⟨by rw [hrow]; change 0 < A ![0, 0] + A ![0, 1]; linarith, fun hm' J hJne ↦ ?_⟩
      have hJ : J = ![1] := funext fun k ↦ by
        fin_cases k; by_contra hk
        have hlt2 := (J 0).isLt
        have hne1 : (J 0).val ≠ 1 := fun hv ↦ hk (Fin.ext hv)
        exact hJne (funext fun l ↦ by fin_cases l; exact Fin.ext (by dsimp; omega))
      subst hJ
      have hidx : CubicTensor.rowTailIdx hm' 0 ![1] = ![(0 : Fin 2), 1] := by
        funext k; fin_cases k
        · exact CubicTensor.rowTailIdx_head hm' 0 ![1]
        · exact CubicTensor.rowTailIdx_tail hm' 0 ![1] 0
      have hpi : CubicTensor.piProd (m := 2) (![(1 / 2 : ℝ), 1 / 2]) ![(1 : Fin 2)] = 1 / 2 := by
        simp [CubicTensor.piProd_apply]
      dsimp only at hrow ⊢; simp only [Fin.zero_eta] at hrow ⊢; rw [hidx, hpi, hrow]
      change A ![(0 : Fin 2), 1] < 1 / 2 * (A ![0, 0] + A ![0, 1]); linarith
    · refine ⟨by rw [hrow]; change 0 < A ![1, 0] + A ![1, 1]; linarith, fun hm' J hJne ↦ ?_⟩
      have hJ : J = ![0] := funext fun k ↦ by
        fin_cases k; by_contra hk
        have hlt2 := (J 0).isLt
        have hne0 : (J 0).val ≠ 0 := fun hv ↦ hk (Fin.ext hv)
        exact hJne (funext fun l ↦ by fin_cases l; exact Fin.ext (by dsimp; omega))
      subst hJ
      have hidx : CubicTensor.rowTailIdx hm' 1 ![0] = ![(1 : Fin 2), 0] := by
        funext k; fin_cases k
        · exact CubicTensor.rowTailIdx_head hm' 1 ![0]
        · exact CubicTensor.rowTailIdx_tail hm' 1 ![0] 0
      have hpi : CubicTensor.piProd (m := 2) (![(1 / 2 : ℝ), 1 / 2]) ![(0 : Fin 2)] = 1 / 2 := by
        simp [CubicTensor.piProd_apply]
      dsimp only at hrow ⊢; simp only [Fin.mk_one] at hrow ⊢; rw [hidx, hpi, hrow]
      change A ![(1 : Fin 2), 0] < 1 / 2 * (A ![1, 0] + A ![1, 1]); linarith

/-- Non-vacuity and separation witness: symmetric interval `B_π^{R^I}`-tensor that is not an
interval `Z`-tensor. -/
theorem exists_isIntervalBPiRTensor_not_isIntervalZTensor :
    ∃ (AI : IntervalTensor 2 2 ℝ) (π : Fin 2 → ℝ),
      AI.IsSymmetric ∧ AI.IsIntervalBPiRTensor π ∧ ¬ AI.IsIntervalZTensor :=
  ⟨bPiIntervalNonZWitness, ![1 / 2, 1 / 2], isSymmetric_bPiIntervalNonZWitness,
    isIntervalBPiRTensor_bPiIntervalNonZWitness, not_isIntervalZTensor_bPiIntervalNonZWitness⟩

end Witnesses

end PaperLib.IntervalTensor
