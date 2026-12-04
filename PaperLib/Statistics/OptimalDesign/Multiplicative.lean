module

public import PaperLib.Statistics.OptimalDesign.Basic

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Multiplicative $D$-Optimality Algorithm, Pukelsheim Bound, and Weighted PSD `log det` Inequality

Theory for the Silvey–Titterington–Torsney multiplicative $D$-optimality algorithm, Pukelsheim's
$D$-efficiency lower bound, and supporting matrix and information-theoretic inequalities.

## Main declarations

* `Matrix.log_det_sub_log_det_ge_sum_trace_inv_mul_log`,
  `Matrix.not_log_det_sub_log_det_ge_of_zero_weight`: weighted PSD `log det` inequality and
  zero-weight sharpness witness.
* `InformationTheory.sum_abs_le_sqrt_two_mul_sum_mul_log`: finite-alphabet real-sum Pinsker bound.
* `ProbabilityTheory.dEfficiency`, `ProbabilityTheory.dEfficiency_def`,
  `ProbabilityTheory.dEfficiency_nonneg`, `ProbabilityTheory.dEfficiency_self`,
  `ProbabilityTheory.pukelsheim_dEfficiency_ge_div`: Pukelsheim's $D$-efficiency lower bound.
* `ProbabilityTheory.dOptimalStep`, `ProbabilityTheory.dOptimalStep_of_not`,
  `ProbabilityTheory.dOptimalStep_apply`, `ProbabilityTheory.dOptimalStep_support_subset`,
  `ProbabilityTheory.infoMatrix_dOptimalStep_posDef`, `ProbabilityTheory.dOptimalIter`,
  `ProbabilityTheory.dOptimalIter_zero`, `ProbabilityTheory.dOptimalIter_succ`,
  `ProbabilityTheory.dOptimalIter_support_subset`,
  `ProbabilityTheory.infoMatrix_dOptimalIter_posDef`,
  `ProbabilityTheory.card_mul_sum_dOptimalStep_mul_log_le_sub`,
  `ProbabilityTheory.log_det_infoMatrix_le_dOptimalStep`,
  `ProbabilityTheory.monotone_log_det_infoMatrix_dOptimalIter`,
  `ProbabilityTheory.log_det_infoMatrix_dOptimalIter_le`,
  `ProbabilityTheory.tendsto_dOptimalIter_l1_diff_zero`,
  `ProbabilityTheory.dOptimalIter_finTwo_witness`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Weighted PSD `log det` Inequality -/

namespace Matrix

private lemma trace_eq_sum_eigenbasis_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (M : Matrix ι ι ℝ) :
    ∑ k : ι, (hS.isHermitian.eigenvectorBasis k : ι → ℝ) ⬝ᵥ
        (M *ᵥ (hS.isHermitian.eigenvectorBasis k : ι → ℝ)) =
      M.trace := by
  set b := hS.isHermitian.eigenvectorBasis
  have hterm (k : ι) :
      (b k : ι → ℝ) ⬝ᵥ (M *ᵥ (b k : ι → ℝ)) =
        ∑ j : ι, ∑ l : ι, M j l * (b k j * b k l) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : (∑ j : ι, ∑ k : ι, ∑ l : ι, M j l * (b k j * b k l)) =
      ∑ j : ι, ∑ l : ι, M j l * (∑ k : ι, b k j * b k l) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hparseval (j l : ι) : ∑ k : ι, b k j * b k l = if j = l then 1 else 0 := by
    have h1 : ∀ k : ι, b k j * b k l =
        ⟪EuclideanSpace.single j (1 : ℝ), b k⟫_ℝ * ⟪b k, EuclideanSpace.single l (1 : ℝ)⟫_ℝ :=
      fun k ↦ by simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp_rw [h1, b.sum_inner_mul_inner, EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hjl : j = l <;> simp [hjl]
  simp only [hparseval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- **Weighted PSD `log det` inequality**: if `A i` are positive semidefinite matrices, `w, wtilde`
are nonnegative weights on `α` with `M = ∑ i, w i • A i` and `M̃ = ∑ i, wtilde i • A i` positive
definite, and `0 < wtilde i → A i ≠ 0 → 0 < w i` for all `i`, then
`∑ i, wtilde i * (A i * M̃⁻¹).trace * Real.log (w i / wtilde i) ≤ Real.log M.det - Real.log M̃.det`.
(By scale invariance, unit-sum constraints `∑ i, w i = 1` and `∑ i, wtilde i = 1` are not needed.)
-/
theorem log_det_sub_log_det_ge_sum_trace_inv_mul_log {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] {A : α → Matrix ι ι ℝ} (hA : ∀ i, (A i).PosSemidef) {w wtilde : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwtilde0 : ∀ i, 0 ≤ wtilde i) (hM : (∑ i, w i • A i).PosDef)
    (hMtilde : (∑ i, wtilde i • A i).PosDef)
    (hpos : ∀ i, 0 < wtilde i → A i ≠ 0 → 0 < w i) :
    ∑ i : α, wtilde i * (A i * (∑ j, wtilde j • A j)⁻¹).trace * Real.log (w i / wtilde i) ≤
      Real.log (∑ i, w i • A i).det - Real.log (∑ i, wtilde i • A i).det := by
  set M := ∑ i, w i • A i
  set Mtilde := ∑ i, wtilde i • A i
  obtain ⟨C, hC⟩ := hMtilde.exists_generalLinearGroup_mul_transpose_eq
  set D : Matrix ι ι ℝ := ((C⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
  have hCD : (C : Matrix ι ι ℝ) * D = 1 := by simp [D]
  have hDC : D * (C : Matrix ι ι ℝ) = 1 := by simp [D]
  have hD_inj : Function.Injective (fun v ↦ v ᵥ* D) := by
    intro x y hxy; dsimp only at hxy
    calc x = x ᵥ* (D * (C : Matrix ι ι ℝ)) := by rw [hDC, vecMul_one]
      _ = (x ᵥ* D) ᵥ* (C : Matrix ι ι ℝ) := by rw [vecMul_vecMul]
      _ = (y ᵥ* D) ᵥ* (C : Matrix ι ι ℝ) := by rw [hxy]
      _ = y ᵥ* (D * (C : Matrix ι ι ℝ)) := by rw [← vecMul_vecMul]
      _ = y := by rw [hDC, vecMul_one]
  set B : α → Matrix ι ι ℝ := fun i ↦ D * A i * Dᵀ
  have hB : ∀ i, (B i).PosSemidef := fun i ↦ by
    simpa [B, conjTranspose_eq_transpose_of_trivial] using (hA i).mul_mul_conjTranspose_same D
  have hMtildeInv : Mtilde⁻¹ = Dᵀ * D := by
    refine inv_eq_right_inv ?_
    calc Mtilde * (Dᵀ * D)
        = (C : Matrix ι ι ℝ) * ((C : Matrix ι ι ℝ)ᵀ * Dᵀ) * D := by simp only [← hC, mul_assoc]
      _ = (C : Matrix ι ι ℝ) * (D * (C : Matrix ι ι ℝ))ᵀ * D := by rw [transpose_mul]
      _ = 1 := by rw [hDC, transpose_one, mul_one, hCD]
  have htr_eq (i : α) : (A i * Mtilde⁻¹).trace = (B i).trace := by
    rw [hMtildeInv, ← mul_assoc, Matrix.trace_mul_comm (A i * Dᵀ) D]
    simp only [B, mul_assoc]
  have hsum_wtildeB : ∑ i : α, wtilde i • B i = 1 := by
    calc ∑ i : α, wtilde i • B i
        = D * Mtilde * Dᵀ := by
          simp only [B, Mtilde, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (D * (C : Matrix ι ι ℝ)) * (D * (C : Matrix ι ι ℝ))ᵀ := by
          rw [← hC]; simp only [transpose_mul, mul_assoc]
      _ = 1 := by rw [hDC, transpose_one, one_mul]
  set S : Matrix ι ι ℝ := ∑ i : α, w i • B i
  have hS_eq : S = D * M * Dᵀ := by
    simp only [S, B, M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hS : S.PosDef := by
    rw [hS_eq]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hM.mul_mul_conjTranspose_same (B := D) hD_inj
  have hMS : M = (C : Matrix ι ι ℝ) * S * (C : Matrix ι ι ℝ)ᵀ := by
    rw [hS_eq]
    calc M = ((C : Matrix ι ι ℝ) * D) * M * ((C : Matrix ι ι ℝ) * D)ᵀ := by
          rw [hCD, transpose_one, one_mul, mul_one]
      _ = (C : Matrix ι ι ℝ) * (D * M * Dᵀ) * (C : Matrix ι ι ℝ)ᵀ := by
          simp only [transpose_mul, mul_assoc]
  have hdet_eq : Real.log M.det - Real.log Mtilde.det = Real.log S.det := by
    have hdetM : M.det = Mtilde.det * S.det := by rw [hMS, ← hC]; simp only [det_mul]; ring
    rw [hdetM, Real.log_mul hMtilde.det_pos.ne' hS.det_pos.ne']; ring
  set b := hS.isHermitian.eigenvectorBasis
  set μ := hS.isHermitian.eigenvalues
  have hlogS : Real.log S.det = ∑ k : ι, Real.log (μ k) := by
    have hdetS : S.det = ∏ k : ι, μ k := by simpa using hS.isHermitian.det_eq_prod_eigenvalues
    rw [hdetS, Real.log_prod fun k _ ↦ (hS.eigenvalues_pos k).ne']
  have hstep (k : ι) :
      ∑ i : α, wtilde i * ((b k : ι → ℝ) ⬝ᵥ (B i *ᵥ (b k : ι → ℝ))) * Real.log (w i / wtilde i) ≤
        Real.log (μ k) := by
    set u : ι → ℝ := (b k : ι → ℝ)
    have huu : u ⬝ᵥ u = 1 := by
      have h1 := b.inner_eq_one k
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [u] using h1
    have hμk : μ k = ∑ i : α, w i * (u ⬝ᵥ (B i *ᵥ u)) := by
      have hquad : u ⬝ᵥ (S *ᵥ u) = μ k := by
        rw [hS.isHermitian.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, huu, mul_one]
      rw [← hquad]
      simp only [S, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
    let c : α → ℝ := fun i ↦ wtilde i * (u ⬝ᵥ (B i *ᵥ u))
    have hc0 : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (hwtilde0 i)
      (by simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB i)).2 u)
    have hc1 : ∑ i : α, c i = 1 := by
      calc ∑ i : α, c i
          = u ⬝ᵥ ((∑ i : α, wtilde i • B i) *ᵥ u) := by
            simp only [c, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
              smul_eq_mul]
        _ = 1 := by rw [hsum_wtildeB, Matrix.one_mulVec, huu]
    let s : Finset α := Finset.univ.filter fun i ↦ c i ≠ 0
    have hs1 : ∑ i ∈ s, c i = 1 := by
      rw [← hc1, Finset.sum_filter_of_ne]; intro i _ hci; exact hci
    have hs_wtilde : ∀ i ∈ s, 0 < wtilde i := fun i hi ↦ by
      have hci_pos : 0 < c i := lt_of_le_of_ne (hc0 i) ((Finset.mem_filter.mp hi).2.symm)
      by_contra hle; push Not at hle
      have h0 : wtilde i = 0 := le_antisymm hle (hwtilde0 i); simp [c, h0] at hci_pos
    have hs_pos : ∀ i ∈ s, 0 < w i / wtilde i := fun i hi ↦ by
      have hci_pos : 0 < c i := lt_of_le_of_ne (hc0 i) ((Finset.mem_filter.mp hi).2.symm)
      have hB_ne : B i ≠ 0 := fun h0 ↦ by simp [c, h0] at hci_pos
      exact div_pos (hpos i (hs_wtilde i hi) fun hA0 ↦ hB_ne (by simp [B, hA0])) (hs_wtilde i hi)
    have hjensen := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn (t := s)
      (w := c) (p := fun i ↦ w i / wtilde i) (fun i _ ↦ hc0 i) hs1 hs_pos
    have hs_ne : s.Nonempty := by
      by_contra hsemp; rw [Finset.not_nonempty_iff_eq_empty] at hsemp
      rw [hsemp, Finset.sum_empty] at hs1; norm_num at hs1
    have hsum_pos : 0 < ∑ i ∈ s, c i • (w i / wtilde i) := by
      obtain ⟨i₀, hi₀⟩ := hs_ne
      have hci₀ : 0 < c i₀ := lt_of_le_of_ne (hc0 i₀) ((Finset.mem_filter.mp hi₀).2.symm)
      exact lt_of_lt_of_le (mul_pos hci₀ (hs_pos i₀ hi₀))
        (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hc0 i) (hs_pos i hi).le) hi₀)
    have hsum_le_μk : ∑ i ∈ s, c i • (w i / wtilde i) ≤ μ k := by
      rw [hμk, show ∑ i ∈ s, c i • (w i / wtilde i) = ∑ i ∈ s, w i * (u ⬝ᵥ (B i *ᵥ u)) from
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [c]; rw [smul_eq_mul]; field_simp [(hs_wtilde i hi).ne']]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw0 i)
        (by simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB i)).2 u)
    have hlhs_eq :
        ∑ i : α, c i * Real.log (w i / wtilde i) = ∑ i ∈ s, c i • Real.log (w i / wtilde i) := by
      symm; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hci : c i = 0 <;> simp [hci, smul_eq_mul]
    rw [← hlhs_eq] at hjensen; exact hjensen.trans (Real.log_le_log hsum_pos hsum_le_μk)
  rw [hdet_eq, hlogS]
  calc ∑ i : α, wtilde i * (A i * Mtilde⁻¹).trace * Real.log (w i / wtilde i)
      = ∑ i : α, wtilde i * (B i).trace * Real.log (w i / wtilde i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [htr_eq i]
    _ = ∑ i : α, ∑ k : ι,
          wtilde i * ((b k : ι → ℝ) ⬝ᵥ (B i *ᵥ (b k : ι → ℝ))) * Real.log (w i / wtilde i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← trace_eq_sum_eigenbasis_quadForm hS (B i), Finset.mul_sum, Finset.sum_mul]
    _ = ∑ k : ι, ∑ i : α,
          wtilde i * ((b k : ι → ℝ) ⬝ᵥ (B i *ᵥ (b k : ι → ℝ))) * Real.log (w i / wtilde i) :=
        Finset.sum_comm
    _ ≤ ∑ k : ι, Real.log (μ k) := Finset.sum_le_sum fun k _ ↦ hstep k

/-- Sharpness witness for `hpos` in `log_det_sub_log_det_ge_sum_trace_inv_mul_log`:
when `w 0 = 0 < wtilde 0` and `A 0 ≠ 0`, totalized `Real.log 0 = 0` causes the trace-log sum to
exceed `Real.log (∑ i, w i • A i).det - Real.log (∑ i, wtilde i • A i).det`. -/
theorem not_log_det_sub_log_det_ge_of_zero_weight :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let w : Fin 2 → ℝ := ![0, 1]
    let wtilde : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ i, (A i).PosSemidef) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ wtilde i) ∧
      (∑ i, w i = 1) ∧ (∑ i, wtilde i = 1) ∧
      (∑ i, w i • A i).PosDef ∧ (∑ i, wtilde i • A i).PosDef ∧
      (0 < wtilde 0 ∧ A 0 ≠ 0 ∧ w 0 = 0) ∧
      ¬ (∑ i : Fin 2, wtilde i * (A i * (∑ j, wtilde j • A j)⁻¹).trace *
            Real.log (w i / wtilde i) ≤
          Real.log (∑ i, w i • A i).det - Real.log (∑ i, wtilde i • A i).det) := by
  intro A w wtilde
  have hMw : ∑ i : Fin 2, w i • A i = 1 := by simp [A, w, Fin.sum_univ_two]
  have hMwtilde : ∑ i : Fin 2, wtilde i • A i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [A, wtilde, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_smul]; norm_num
  have hA0_ne : A 0 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; norm_num [A] at h00
  refine ⟨fun _ ↦ PosSemidef.one, fun i ↦ ?_, fun i ↦ ?_, by simp [w, Fin.sum_univ_two],
    by norm_num [wtilde, Fin.sum_univ_two], hMw ▸ PosDef.one, hMwtilde ▸ PosDef.one,
    ⟨by norm_num [wtilde], hA0_ne, rfl⟩, ?_⟩
  · fin_cases i <;> norm_num [w]
  · fin_cases i <;> norm_num [wtilde]
  · rw [hMw, hMwtilde, inv_one, det_one, Real.log_one, sub_self, Fin.sum_univ_two]
    simp only [A, w, wtilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_one,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
    norm_num; exact Real.log_pos one_lt_two

end Matrix

/-! ### 2. Finite-Alphabet Real-Sum Pinsker Inequality -/

namespace InformationTheory

private lemma sum_mul_log_div_nonneg {α : Type*} [Fintype α] {w wtilde : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwtilde0 : ∀ i, 0 ≤ wtilde i) (hw1 : ∑ i, w i = 1)
    (hwtilde1 : ∑ i, wtilde i = 1) (hac : ∀ i, w i ≠ 0 → 0 < wtilde i) :
    0 ≤ ∑ i : α, w i * Real.log (w i / wtilde i) := by
  have hpt (i : α) : w i - wtilde i ≤ w i * Real.log (w i / wtilde i) := by
    by_cases hwi : w i = 0
    · simp [hwi, hwtilde0 i]
    · have hwtildei : 0 < wtilde i := hac i hwi
      have hk := Real.sub_le_mul_log_sub_mul_log (hw0 i) (hwtilde0 i)
        (fun h0 ↦ by_contra fun _ ↦ hwtildei.ne' h0)
      rw [← mul_sub, ← Real.log_div hwi hwtildei.ne'] at hk
      exact hk
  calc (0 : ℝ) = ∑ i : α, (w i - wtilde i) := by
        rw [Finset.sum_sub_distrib, hw1, hwtilde1, sub_self]
    _ ≤ ∑ i : α, w i * Real.log (w i / wtilde i) := Finset.sum_le_sum fun i _ ↦ hpt i

private def finProbMeasure {α : Type*} [MeasurableSpace α] (p : α → ℝ) :
    MeasureTheory.Measure α :=
  MeasureTheory.Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • MeasureTheory.Measure.dirac a

private lemma finProbMeasure_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : α → ℝ) (x : α) :
    finProbMeasure p {x} = ENNReal.ofReal (p x) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [finProbMeasure, MeasureTheory.Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype,
    Finset.sum_eq_single x]
  · rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
  · intro a _ hax
    rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hax), mul_zero]
  · simp

private lemma isProbabilityMeasure_finProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1) :
    MeasureTheory.IsProbabilityMeasure (finProbMeasure p) := by
  refine ⟨?_⟩
  rw [finProbMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul,
    MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp0 a), hp1, ENNReal.ofReal_one]

/-- **Finite-alphabet real-sum Pinsker inequality**: for probability weight vectors
`w, wtilde : α → ℝ` with absolute continuity `w i ≠ 0 → 0 < wtilde i`,
`∑ i, |w i - wtilde i| ≤ √(2 * ∑ i, w i * Real.log (w i / wtilde i))`. -/
theorem sum_abs_le_sqrt_two_mul_sum_mul_log {α : Type*} [Fintype α] {w wtilde : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwtilde0 : ∀ i, 0 ≤ wtilde i) (hw1 : ∑ i, w i = 1)
    (hwtilde1 : ∑ i, wtilde i = 1) (hac : ∀ i, w i ≠ 0 → 0 < wtilde i) :
    ∑ i : α, |w i - wtilde i| ≤ √(2 * ∑ i : α, w i * Real.log (w i / wtilde i)) := by
  let mα : MeasurableSpace α := ⊤
  let hms : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hreal {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (x : α) : (finProbMeasure p).real {x} = p x := by
    rw [MeasureTheory.measureReal_def, finProbMeasure_singleton, ENNReal.toReal_ofReal (hp0 x)]
  set μ : MeasureTheory.Measure α := finProbMeasure w
  set ν : MeasureTheory.Measure α := finProbMeasure wtilde
  have hprobμ : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_finProbMeasure hw0 hw1
  have hprobν := isProbabilityMeasure_finProbMeasure hwtilde0 hwtilde1
  have hac_meas : MeasureTheory.Measure.AbsolutelyContinuous μ ν := by
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    dsimp only [μ, finProbMeasure]
    rw [MeasureTheory.Measure.sum_apply _ (by trivial), tsum_fintype]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ (by trivial)]
    by_cases has : a ∈ s
    · have hνa : ν {a} = 0 :=
        le_antisymm ((MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr has)).trans hs.le)
          bot_le
      have hwtildea : wtilde a = 0 := by
        rw [← hreal hwtilde0 a, MeasureTheory.measureReal_def, hνa]; simp
      have hwa : w a = 0 := by by_contra hne; exact (hac a hne).ne' hwtildea
      simp [hwa]
    · rw [Set.indicator_of_notMem has, mul_zero]
  have hkl_eq : klDiv μ ν = ENNReal.ofReal (∑ i : α, w i * Real.log (w i / wtilde i)) := by
    rw [klDiv_of_ac_of_integrable hac_meas MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_fintype (f := MeasureTheory.llr μ ν) (μ := μ)
        MeasureTheory.Integrable.of_finite,
      MeasureTheory.probReal_univ, MeasureTheory.probReal_univ, add_sub_cancel_right]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, hreal hw0 i]
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hwtildei : 0 < wtilde i := hac i hwi
      have hνne : ν {i} ≠ 0 := by
        rw [finProbMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero]; linarith
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton μ ν i hνne
        (MeasureTheory.measure_ne_top ν {i}), hreal hw0 i, hreal hwtilde0 i]
  have hkl_toReal : (klDiv μ ν).toReal = ∑ i : α, w i * Real.log (w i / wtilde i) := by
    rw [hkl_eq, ENNReal.toReal_ofReal (sum_mul_log_div_nonneg hw0 hwtilde0 hw1 hwtilde1 hac)]
  have htv := probTvDist_le_sqrt_half_klDiv (by rw [hkl_eq]; exact ENNReal.ofReal_ne_top)
  rw [probTvDist_eq_half_sum_abs, hkl_toReal] at htv
  dsimp only [μ, ν] at htv; simp_rw [hreal hw0, hreal hwtilde0] at htv
  have hmul := mul_le_mul_of_nonneg_left htv (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : (2 : ℝ) * √((∑ i : α, w i * Real.log (w i / wtilde i)) / 2) =
      √(2 * ∑ i : α, w i * Real.log (w i / wtilde i)) := by
    nth_rw 1 [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm]
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  linarith

end InformationTheory

/-! ### 3. Pukelsheim's $D$-Efficiency Lower Bound -/

namespace ProbabilityTheory

section DEfficiency

variable {X ι : Type*}

/-- The $D$-efficiency of a discrete design `ξ` relative to a reference design `ξ_star` for
regression map `f : X → ι → ℝ`: `(det M(ξ) / det M(ξ_star)) ^ (|ι|⁻¹)`. -/
def dEfficiency [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ ξ_star : DiscreteDesign X) : ℝ :=
  ((infoMatrix f ξ).det / (infoMatrix f ξ_star).det) ^ (Fintype.card ι : ℝ)⁻¹

/-- Definitional unfolding of `dEfficiency`. -/
theorem dEfficiency_def [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ ξ_star : DiscreteDesign X) :
    dEfficiency f ξ ξ_star =
      ((infoMatrix f ξ).det / (infoMatrix f ξ_star).det) ^ (Fintype.card ι : ℝ)⁻¹ := by
  rfl

/-- `dEfficiency` is always nonnegative. -/
theorem dEfficiency_nonneg [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ ξ_star : DiscreteDesign X) : 0 ≤ dEfficiency f ξ ξ_star := by
  rw [dEfficiency_def]
  exact Real.rpow_nonneg
    (div_nonneg (infoMatrix_posSemidef f ξ).det_nonneg (infoMatrix_posSemidef f ξ_star).det_nonneg)
    _

/-- A design with positive-definite information matrix has $D$-efficiency `1` relative to itself. -/
theorem dEfficiency_self [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) {ξ : DiscreteDesign X}
    (hpos : (infoMatrix f ξ).PosDef) : dEfficiency f ξ ξ = 1 := by
  rw [dEfficiency_def, div_self hpos.det_pos.ne', Real.one_rpow]

/-- **Pukelsheim's $D$-efficiency lower bound**: if `M(ξ) ≻ 0`, `M(ξ_star) ≻ 0`, `B > 0`, and
`f x ⬝ᵥ (M(ξ)⁻¹ *ᵥ f x) ≤ B` for every `x ∈ ξ_star.support`, then
`|ι| / B ≤ dEfficiency f ξ ξ_star`. -/
theorem pukelsheim_dEfficiency_ge_div [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : X → ι → ℝ) {ξ ξ_star : DiscreteDesign X}
    (hpos : (infoMatrix f ξ).PosDef) (hpos_star : (infoMatrix f ξ_star).PosDef)
    {B : ℝ} (hB : 0 < B)
    (hbound : ∀ x ∈ ξ_star.support, f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) ≤ B) :
    (Fintype.card ι : ℝ) / B ≤ dEfficiency f ξ ξ_star := by
  set M := infoMatrix f ξ
  set M_star := infoMatrix f ξ_star
  set p : ℕ := Fintype.card ι
  have hp_ne : p ≠ 0 := Fintype.card_ne_zero
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr Fintype.card_pos
  have htr_nn : 0 ≤ (M⁻¹ * M_star).trace := by
    rw [trace_mul_infoMatrix]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (ξ_star.apply_nonneg x) ?_
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos.inv.posSemidef).2 (f x)
  have htr_le : (M⁻¹ * M_star).trace ≤ B := by
    rw [trace_mul_infoMatrix]
    calc ∑ x ∈ ξ_star.support, ξ_star x * (f x ⬝ᵥ (M⁻¹ *ᵥ f x))
        ≤ ∑ x ∈ ξ_star.support, ξ_star x * B :=
          Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (hbound x hx) (ξ_star.apply_nonneg x)
      _ = B := by rw [← Finset.sum_mul, ξ_star.sum_support_eq_one, one_mul]
  have hmixed := hpos.inv.posSemidef.det_mul_det_le_trace_mul_div_card_pow hpos_star.posSemidef
  have hinv_det : M⁻¹.det = (M.det)⁻¹ := by
    have hmul : M.det * M⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'),
        Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hratio_le : M_star.det / M.det ≤ (B / p) ^ p := by
    rw [hinv_det, ← div_eq_inv_mul] at hmixed
    exact hmixed.trans (pow_le_pow_left₀ (div_nonneg htr_nn hp_pos.le)
      (div_le_div_of_nonneg_right htr_le hp_pos.le) p)
  have hpow_le : ((p : ℝ) / B) ^ p ≤ M.det / M_star.det := by
    have hratio_pos : 0 < M_star.det / M.det := div_pos hpos_star.det_pos hpos.det_pos
    have hinv_le : ((B / p) ^ p)⁻¹ ≤ (M_star.det / M.det)⁻¹ :=
      (inv_le_inv₀ (pow_pos (div_pos hB hp_pos) p) hratio_pos).mpr hratio_le
    rwa [← inv_pow, inv_div, inv_div] at hinv_le
  rw [dEfficiency_def]
  have hrpow := Real.rpow_le_rpow (pow_nonneg (div_nonneg hp_pos.le hB.le) p) hpow_le
    (inv_nonneg.mpr hp_pos.le)
  rwa [Real.pow_rpow_inv_natCast (div_nonneg hp_pos.le hB.le) hp_ne] at hrpow

end DEfficiency

/-! ### 4. Silvey–Titterington–Torsney Multiplicative $D$-Optimality Algorithm -/

section MultiplicativeD

variable {X ι : Type*}

private def dOptimalStepDesign [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) (hpos : (infoMatrix f ξ).PosDef) (hne : Nonempty ι) :
    DiscreteDesign X where
  weights := Finsupp.onFinset ξ.support
    (fun x ↦ ξ x * (f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)) / (Fintype.card ι : ℝ)) fun x hx ↦ by
      by_contra hmem
      exact hx (by simp [show ξ x = 0 by simpa [DiscreteDesign.mem_support_iff] using hmem])
  nonneg := fun x ↦ by
    rw [Finsupp.onFinset_apply]
    have hq : 0 ≤ f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) := by
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos.inv.posSemidef).2 (f x)
    exact div_nonneg (mul_nonneg (ξ.apply_nonneg x) hq) (Nat.cast_nonneg _)
  sum_weights := by
    let g : X → ℝ := fun x ↦ ξ x * (f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)) / (Fintype.card ι : ℝ)
    let w : X →₀ ℝ := Finsupp.onFinset ξ.support g fun x hx ↦ by
      by_contra hmem
      exact hx (by simp [g, show ξ x = 0 by simpa [DiscreteDesign.mem_support_iff] using hmem])
    let hsupp : w.support ⊆ ξ.support := Finsupp.support_onFinset_subset
    rw [Finsupp.sum, Finset.sum_subset hsupp fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx,
      Finset.sum_congr rfl fun x _ ↦ (Finsupp.onFinset_apply : w x = g x)]
    simp only [g, ← Finset.sum_div]
    rw [sum_quadForm_inv_infoMatrix_eq_card f ξ hpos]
    exact div_self (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne')

/-- One step of the Silvey–Titterington–Torsney multiplicative $D$-optimality update:
returns `ξ` if `¬ ((infoMatrix f ξ).PosDef ∧ Nonempty ι)` and otherwise assigns weight
`ξ x * (f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)) / Fintype.card ι`. -/
def dOptimalStep [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    DiscreteDesign X := by
  classical
  exact if h : (infoMatrix f ξ).PosDef ∧ Nonempty ι then dOptimalStepDesign f ξ h.1 h.2 else ξ

/-- Degenerate fallback of `dOptimalStep`: returns `ξ` unchanged when `infoMatrix f ξ` is not
positive definite or `ι` is empty. -/
theorem dOptimalStep_of_not [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) {ξ : DiscreteDesign X}
    (h : ¬ ((infoMatrix f ξ).PosDef ∧ Nonempty ι)) : dOptimalStep f ξ = ξ := by
  classical rw [dOptimalStep]; exact dite_eq_right fun h' ↦ absurd h' h

/-- Pointwise weight evaluation of `dOptimalStep` when `infoMatrix f ξ` is positive definite and
`ι` is nonempty. -/
theorem dOptimalStep_apply [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : X → ι → ℝ)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef) (x : X) :
    dOptimalStep f ξ x =
      ξ x * (f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)) / (Fintype.card ι : ℝ) := by
  classical
  have hstep : dOptimalStep f ξ = dOptimalStepDesign f ξ hpos inferInstance := by
    rw [dOptimalStep]
    exact dite_eq_left (⟨hpos, inferInstance⟩ : (infoMatrix f ξ).PosDef ∧ Nonempty ι)
  rw [DiscreteDesign.apply_eq, hstep]; dsimp only [dOptimalStepDesign]; exact Finsupp.onFinset_apply

/-- Every step of `dOptimalStep` keeps its support inside `ξ.support`. -/
theorem dOptimalStep_support_subset [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) : (dOptimalStep f ξ).support ⊆ ξ.support := by
  intro x hx; rw [DiscreteDesign.mem_support_iff] at hx ⊢
  by_cases h : (infoMatrix f ξ).PosDef ∧ Nonempty ι
  · let _ : Nonempty ι := h.2
    rw [dOptimalStep_apply f h.1 x] at hx; intro hx0; apply hx; simp [hx0]
  · rw [dOptimalStep_of_not f h] at hx; exact hx

/-- `dOptimalStep` preserves positive definiteness of the Fisher information matrix. -/
theorem infoMatrix_dOptimalStep_posDef [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef) :
    (infoMatrix f (dOptimalStep f ξ)).PosDef := by
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨infoMatrix_isHermitian f _, fun {w} hw ↦ ?_⟩
    simp only [star_trivial, dotProduct_infoMatrix_mulVec]
    have hw_pos : 0 < w ⬝ᵥ (infoMatrix f ξ *ᵥ w) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hw
    rw [dotProduct_infoMatrix_mulVec] at hw_pos
    have hex : ∃ x ∈ ξ.support, 0 < ξ x * (w ⬝ᵥ f x) ^ 2 := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonpos fun x hx ↦ hall x hx]
    obtain ⟨x₀, hx₀, hx₀_pos⟩ := hex
    have hfx₀_ne : f x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_pos
    have hq_pos : 0 < f x₀ ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x₀) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpos.inv).2 hfx₀_ne
    have hstep_pos : 0 < dOptimalStep f ξ x₀ := by
      rw [dOptimalStep_apply f hpos x₀]
      exact div_pos (mul_pos (ξ.apply_pos_of_mem_support hx₀) hq_pos)
        (Nat.cast_pos.mpr Fintype.card_pos)
    have hwf_pos : 0 < (w ⬝ᵥ f x₀) ^ 2 := by
      by_contra hle; push Not at hle
      simp [le_antisymm hle (sq_nonneg _)] at hx₀_pos
    exact lt_of_lt_of_le (mul_pos hstep_pos hwf_pos)
      (Finset.single_le_sum (f := fun x ↦ dOptimalStep f ξ x * (w ⬝ᵥ f x) ^ 2)
        (fun x _ ↦ mul_nonneg ((dOptimalStep f ξ).apply_nonneg x) (sq_nonneg _))
        ((dOptimalStep f ξ).mem_support_iff.mpr hstep_pos.ne'))
  · rw [dOptimalStep_of_not f fun h ↦ hne h.2]; exact hpos

/-- The iterated Silvey–Titterington–Torsney multiplicative $D$-optimality sequence starting at
`ξ₀`. -/
def dOptimalIter [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) (ξ₀ : DiscreteDesign X) :
    ℕ → DiscreteDesign X
  | 0 => ξ₀ | n + 1 => dOptimalStep f (dOptimalIter f ξ₀ n)

@[simp, grind =] theorem dOptimalIter_zero [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ₀ : DiscreteDesign X) : dOptimalIter f ξ₀ 0 = ξ₀ := by rfl

@[simp, grind =] theorem dOptimalIter_succ [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ₀ : DiscreteDesign X) (n : ℕ) :
    dOptimalIter f ξ₀ (n + 1) = dOptimalStep f (dOptimalIter f ξ₀ n) := by rfl

/-- Every iterate `dOptimalIter f ξ₀ n` has support contained in `ξ₀.support`. -/
theorem dOptimalIter_support_subset [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ₀ : DiscreteDesign X) (n : ℕ) : (dOptimalIter f ξ₀ n).support ⊆ ξ₀.support := by
  induction n with | zero => exact Finset.Subset.rfl | succ _ ih =>
    exact (dOptimalStep_support_subset f _).trans ih

/-- Positive definiteness of `infoMatrix` is preserved along all iterates `dOptimalIter f ξ₀ n`. -/
theorem infoMatrix_dOptimalIter_posDef [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ₀ : DiscreteDesign X} (hpos : (infoMatrix f ξ₀).PosDef) (n : ℕ) :
    (infoMatrix f (dOptimalIter f ξ₀ n)).PosDef := by
  induction n with | zero => exact hpos | succ _ ih => exact infoMatrix_dOptimalStep_posDef f ih

private lemma sum_coe_sort_eq_one_of_support_subset {ξ η : DiscreteDesign X}
    (hsub : η.support ⊆ ξ.support) : ∑ x : ξ.support, η x.1 = 1 := by
  rw [Finset.sum_coe_sort ξ.support (fun x ↦ η x),
    ← Finset.sum_subset hsub fun x _ hx ↦ by simpa [DiscreteDesign.mem_support_iff] using hx,
    η.sum_support_eq_one]

/-- **Per-step KL lower bound for `dOptimalStep`**: for `(infoMatrix f ξ).PosDef`,
`|ι| * ∑ x ∈ ξ.support, dOptimalStep f ξ x * log (dOptimalStep f ξ x / ξ x)` is bounded above
by `log det M(dOptimalStep f ξ) - log det M(ξ)`. -/
theorem card_mul_sum_dOptimalStep_mul_log_le_sub [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef) :
    (Fintype.card ι : ℝ) *
        ∑ x ∈ ξ.support, dOptimalStep f ξ x * Real.log (dOptimalStep f ξ x / ξ x) ≤
      Real.log (infoMatrix f (dOptimalStep f ξ)).det - Real.log (infoMatrix f ξ).det := by
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let A : ξ.support → Matrix ι ι ℝ := fun x ↦ elemInfoMatrix (f x.1)
    let w : ξ.support → ℝ := fun x ↦ dOptimalStep f ξ x.1
    let wtilde : ξ.support → ℝ := fun x ↦ ξ x.1
    have hMw : ∑ x : ξ.support, w x • A x = infoMatrix f (dOptimalStep f ξ) := by
      rw [Finset.sum_coe_sort ξ.support (fun x ↦ dOptimalStep f ξ x • elemInfoMatrix (f x)),
        ← infoMatrix_eq_sum_of_support_subset f _ (dOptimalStep_support_subset f ξ)]
    have hMwtilde : ∑ x : ξ.support, wtilde x • A x = infoMatrix f ξ := by
      rw [Finset.sum_coe_sort ξ.support (fun x ↦ ξ x • elemInfoMatrix (f x)), ← infoMatrix_def]
    have hpos_wt : ∀ x : ξ.support, 0 < wtilde x → A x ≠ 0 → 0 < w x := fun x hx_pos hAx ↦ by
      have hfx_ne : f x.1 ≠ 0 := fun h0 ↦ hAx (by simp [A, h0])
      have hq_pos : 0 < f x.1 ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x.1) := by
        simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpos.inv).2 hfx_ne
      change 0 < dOptimalStep f ξ x.1; rw [dOptimalStep_apply f hpos x.1]
      exact div_pos (mul_pos hx_pos hq_pos) hcard_pos
    have hineq := @Matrix.log_det_sub_log_det_ge_sum_trace_inv_mul_log _ _ _ _ _ A
      (fun x ↦ elemInfoMatrix_posSemidef (f x.1)) w wtilde
      (fun x ↦ (dOptimalStep f ξ).apply_nonneg x.1) (fun x ↦ ξ.apply_nonneg x.1)
      (hMw ▸ infoMatrix_dOptimalStep_posDef f hpos) (hMwtilde ▸ hpos) hpos_wt
    rw [hMw, hMwtilde] at hineq
    have hterm : (Fintype.card ι : ℝ) *
          ∑ x ∈ ξ.support, dOptimalStep f ξ x * Real.log (dOptimalStep f ξ x / ξ x) =
        ∑ x : ξ.support,
          wtilde x * (A x * (infoMatrix f ξ)⁻¹).trace * Real.log (w x / wtilde x) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort ξ.support (fun x ↦
        (Fintype.card ι : ℝ) * (dOptimalStep f ξ x * Real.log (dOptimalStep f ξ x / ξ x)))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.trace_mul_comm, trace_mul_elemInfoMatrix]; dsimp only [w, wtilde]
      rw [dOptimalStep_apply f hpos x.1]; field_simp [hcard_pos.ne']
    rwa [← hterm] at hineq
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, dOptimalStep_of_not f fun h ↦ hne h.2,
      sub_self]

/-- **Monotonicity of `log det` under `dOptimalStep`**:
`Real.log (infoMatrix f ξ).det ≤ Real.log (infoMatrix f (dOptimalStep f ξ)).det` whenever
`(infoMatrix f ξ).PosDef`. -/
theorem log_det_infoMatrix_le_dOptimalStep [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef) :
    Real.log (infoMatrix f ξ).det ≤ Real.log (infoMatrix f (dOptimalStep f ξ)).det := by
  have hkl_bound := card_mul_sum_dOptimalStep_mul_log_le_sub f hpos
  have hkl_nn : 0 ≤ ∑ x ∈ ξ.support, dOptimalStep f ξ x * Real.log (dOptimalStep f ξ x / ξ x) := by
    rw [← Finset.sum_coe_sort ξ.support
      (fun x ↦ dOptimalStep f ξ x * Real.log (dOptimalStep f ξ x / ξ x))]
    exact InformationTheory.sum_mul_log_div_nonneg
      (fun x ↦ (dOptimalStep f ξ).apply_nonneg x.1) (fun x ↦ ξ.apply_nonneg x.1)
      (sum_coe_sort_eq_one_of_support_subset (dOptimalStep_support_subset f ξ))
      (sum_coe_sort_eq_one_of_support_subset Finset.Subset.rfl)
      (fun x _ ↦ ξ.apply_pos_of_mem_support x.2)
  linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hkl_nn]

/-- Monotonicity of `n ↦ Real.log (infoMatrix f (dOptimalIter f ξ₀ n)).det` when `M(ξ₀) ≻ 0`. -/
theorem monotone_log_det_infoMatrix_dOptimalIter [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ₀ : DiscreteDesign X} (hpos : (infoMatrix f ξ₀).PosDef) :
    Monotone (fun n : ℕ ↦ Real.log (infoMatrix f (dOptimalIter f ξ₀ n)).det) :=
  monotone_nat_of_le_succ fun n ↦
    log_det_infoMatrix_le_dOptimalStep f (infoMatrix_dOptimalIter_posDef f hpos n)

/-- Uniform upper bound along `dOptimalIter`: for every `n`,
`Real.log (infoMatrix f (dOptimalIter f ξ₀ n)).det` is at most
`Real.log (∑ x ∈ ξ₀.support, elemInfoMatrix (f x)).det`. -/
theorem log_det_infoMatrix_dOptimalIter_le [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ₀ : DiscreteDesign X} (hpos : (infoMatrix f ξ₀).PosDef) (n : ℕ) :
    Real.log (infoMatrix f (dOptimalIter f ξ₀ n)).det ≤
      Real.log (∑ x ∈ ξ₀.support, elemInfoMatrix (f x)).det := by
  set M_n := infoMatrix f (dOptimalIter f ξ₀ n); set M_tot := ∑ x ∈ ξ₀.support, elemInfoMatrix (f x)
  have hM_n_pos : M_n.PosDef := infoMatrix_dOptimalIter_posDef f hpos n
  have hdiff_psd : (M_tot - M_n).PosSemidef := by
    rw [show M_tot - M_n = ∑ x ∈ ξ₀.support, (1 - dOptimalIter f ξ₀ n x) • elemInfoMatrix (f x) by
      dsimp only [M_n]; rw [infoMatrix_eq_sum_of_support_subset f _ (dOptimalIter_support_subset
        f ξ₀ n)]; simp only [M_tot, ← Finset.sum_sub_distrib, sub_smul, one_smul]]
    exact Matrix.posSemidef_sum ξ₀.support fun x _ ↦
      (elemInfoMatrix_posSemidef (f x)).smul (sub_nonneg.mpr ((dOptimalIter f ξ₀ n).apply_le_one x))
  exact Real.log_le_log hM_n_pos.det_pos
    (hM_n_pos.posSemidef.det_le_det (Matrix.le_iff.mpr hdiff_psd))

/-- **Stepwise $\ell^1$-difference convergence of the multiplicative $D$-optimality algorithm**:
whenever `(infoMatrix f ξ₀).PosDef`,
`∑ x ∈ ξ₀.support, |dOptimalIter f ξ₀ (n + 1) x - dOptimalIter f ξ₀ n x| → 0` as `n → ∞`. -/
theorem tendsto_dOptimalIter_l1_diff_zero [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    {ξ₀ : DiscreteDesign X} (hpos : (infoMatrix f ξ₀).PosDef) :
    Tendsto
      (fun n ↦ ∑ x ∈ ξ₀.support, |dOptimalIter f ξ₀ (n + 1) x - dOptimalIter f ξ₀ n x|)
      atTop (𝓝 0) := by
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let L : ℕ → ℝ := fun n ↦ Real.log (infoMatrix f (dOptimalIter f ξ₀ n)).det
    have hL_tend : Tendsto L atTop (𝓝 (⨆ n, L n)) :=
      tendsto_atTop_ciSup (monotone_log_det_infoMatrix_dOptimalIter f hpos)
        ⟨Real.log (∑ x ∈ ξ₀.support, elemInfoMatrix (f x)).det, by
          rintro _ ⟨n, rfl⟩; exact log_det_infoMatrix_dOptimalIter_le f hpos n⟩
    have hdiff_tend : Tendsto (fun n ↦ L (n + 1) - L n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        (hL_tend.comp (tendsto_add_atTop_nat 1)).sub hL_tend
    have hrhs_tend :
        Tendsto (fun n ↦ √((2 / (Fintype.card ι : ℝ)) * (L (n + 1) - L n))) atTop (𝓝 0) := by
      have hsc : Tendsto (fun n ↦ (2 / (Fintype.card ι : ℝ)) * (L (n + 1) - L n)) atTop (𝓝 0) :=
        by simpa only [mul_zero] using hdiff_tend.const_mul (2 / (Fintype.card ι : ℝ))
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun n ↦ ?_
    set ξn := dOptimalIter f ξ₀ n; set ξn1 := dOptimalIter f ξ₀ (n + 1)
    have hξn_pos : (infoMatrix f ξn).PosDef := infoMatrix_dOptimalIter_posDef f hpos n
    have hac : ∀ x : ξ₀.support, ξn1 x.1 ≠ 0 → 0 < ξn x.1 := fun x hx_ne ↦
      lt_of_le_of_ne (ξn.apply_nonneg x.1) (Ne.symm fun hx0 ↦ hx_ne <| by
        dsimp only [ξn1]; rw [dOptimalIter_succ, dOptimalStep_apply f hξn_pos x.1, hx0]; simp)
    have hpinsker := InformationTheory.sum_abs_le_sqrt_two_mul_sum_mul_log
      (fun x : ξ₀.support ↦ ξn1.apply_nonneg x.1) (fun x : ξ₀.support ↦ ξn.apply_nonneg x.1)
      (sum_coe_sort_eq_one_of_support_subset (dOptimalIter_support_subset f ξ₀ (n + 1)))
      (sum_coe_sort_eq_one_of_support_subset (dOptimalIter_support_subset f ξ₀ n)) hac
    rw [Finset.sum_coe_sort ξ₀.support (fun x ↦ |ξn1 x - ξn x|),
      Finset.sum_coe_sort ξ₀.support (fun x ↦ ξn1 x * Real.log (ξn1 x / ξn x))] at hpinsker
    have hkl_sum_eq : ∑ x ∈ ξ₀.support, ξn1 x * Real.log (ξn1 x / ξn x) =
        ∑ x ∈ ξn.support, dOptimalStep f ξn x * Real.log (dOptimalStep f ξn x / ξn x) := by
      rw [← Finset.sum_subset (dOptimalIter_support_subset f ξ₀ n) fun x _ hx ↦ ?_]
      · exact Finset.sum_congr rfl fun _ _ ↦ rfl
      · have hx0 : ξn x = 0 := by simpa [DiscreteDesign.mem_support_iff] using hx
        have hx1 : ξn1 x = 0 := by
          dsimp only [ξn1]; rw [dOptimalIter_succ, dOptimalStep_apply f hξn_pos x, hx0]; simp
        simp [hx1]
    have hkl_le : ∑ x ∈ ξn.support, dOptimalStep f ξn x * Real.log (dOptimalStep f ξn x / ξn x) ≤
        (L (n + 1) - L n) / (Fintype.card ι : ℝ) := by
      rw [le_div_iff₀ hcard_pos, mul_comm]; exact card_mul_sum_dOptimalStep_mul_log_le_sub f hξn_pos
    rw [hkl_sum_eq] at hpinsker; refine hpinsker.trans (Real.sqrt_le_sqrt ?_)
    have h2_le := mul_le_mul_of_nonneg_left hkl_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * ((L (n + 1) - L n) / (Fintype.card ι : ℝ)) =
      (2 / (Fintype.card ι : ℝ)) * (L (n + 1) - L n) by ring]
  · have hconst : ∀ n, dOptimalIter f ξ₀ n = ξ₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ _ ih => rw [dOptimalIter_succ, ih, dOptimalStep_of_not f fun h ↦ hne h.2]
    simp only [hconst, sub_self, abs_zero, Finset.sum_const_zero]; exact tendsto_const_nhds

/-- Concrete `Fin 2` non-vacuity and convergence witness: for standard basis regression vectors on
`Fin 2` and initial weights `(1/4, 3/4)`, one multiplicative step moves to the $D$-optimal design
`(1/2, 1/2)` with strict `log det` increase, satisfies Pukelsheim's bound `1/2 ≤ dEfficiency`, and
the $\ell^1$ step differences converge to `0`. -/
theorem dOptimalIter_finTwo_witness :
    let f : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let ξ₀ : DiscreteDesign (Fin 2) :=
      DiscreteDesign.mix (DiscreteDesign.dirac 0) (DiscreteDesign.dirac 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    (infoMatrix f ξ₀).PosDef ∧
      dOptimalIter f ξ₀ 1 0 = 1 / 2 ∧ dOptimalIter f ξ₀ 1 1 = 1 / 2 ∧
      Real.log (infoMatrix f (dOptimalIter f ξ₀ 0)).det <
        Real.log (infoMatrix f (dOptimalIter f ξ₀ 1)).det ∧
      (1 / 2 : ℝ) ≤ dEfficiency f ξ₀ (dOptimalIter f ξ₀ 1) ∧
      dEfficiency f ξ₀ (dOptimalIter f ξ₀ 1) < 1 ∧
      Tendsto (fun n ↦ ∑ x ∈ ξ₀.support,
        |dOptimalIter f ξ₀ (n + 1) x - dOptimalIter f ξ₀ n x|) atTop (𝓝 0) := by
  intro f ξ₀
  have hξ₀_0 : ξ₀ 0 = 1 / 4 := by
    rw [DiscreteDesign.mix_apply, DiscreteDesign.dirac_apply_self,
      DiscreteDesign.dirac_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; norm_num
  have hξ₀_1 : ξ₀ 1 = 3 / 4 := by
    rw [DiscreteDesign.mix_apply, DiscreteDesign.dirac_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      DiscreteDesign.dirac_apply_self]; norm_num
  have hM₀_eq : infoMatrix f ξ₀ = Matrix.diagonal ![1 / 4, 3 / 4] := by
    rw [infoMatrix_mix, infoMatrix_dirac, infoMatrix_dirac]
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, elemInfoMatrix_apply]; norm_num
  have hM₀_pos : (infoMatrix f ξ₀).PosDef := by
    rw [hM₀_eq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hM₀_inv : (infoMatrix f ξ₀)⁻¹ = Matrix.diagonal ![4, 4 / 3] := Matrix.inv_eq_right_inv <| by
    rw [hM₀_eq, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hq0 : f 0 ⬝ᵥ ((infoMatrix f ξ₀)⁻¹ *ᵥ f 0) = 4 := by
    rw [hM₀_inv]; simp [f, dotProduct, Matrix.mulVec_diagonal]
  have hq1 : f 1 ⬝ᵥ ((infoMatrix f ξ₀)⁻¹ *ᵥ f 1) = 4 / 3 := by
    rw [hM₀_inv]; simp [f, dotProduct, Matrix.mulVec_diagonal]
  have hξ₁_0 : dOptimalIter f ξ₀ 1 0 = 1 / 2 := by
    rw [dOptimalIter_succ, dOptimalIter_zero, dOptimalStep_apply f hM₀_pos 0, hξ₀_0, hq0]; norm_num
  have hξ₁_1 : dOptimalIter f ξ₀ 1 1 = 1 / 2 := by
    rw [dOptimalIter_succ, dOptimalIter_zero, dOptimalStep_apply f hM₀_pos 1, hξ₀_1, hq1]; norm_num
  have hξ₁_supp : (dOptimalIter f ξ₀ 1).support = Finset.univ := by
    ext x; fin_cases x <;> simp only [Finset.mem_univ, iff_true, DiscreteDesign.mem_support_iff]
    · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, hξ₁_0]; norm_num
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, hξ₁_1]; norm_num
  have hM₁_eq : infoMatrix f (dOptimalIter f ξ₀ 1) = Matrix.diagonal ![1 / 2, 1 / 2] := by
    rw [infoMatrix_def, hξ₁_supp]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        hξ₁_0, hξ₁_1, elemInfoMatrix_apply, Matrix.diagonal_apply] <;>
      norm_num [f]
  have hM₁_pos : (infoMatrix f (dOptimalIter f ξ₀ 1)).PosDef := by
    rw [hM₁_eq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hdet₀ : (infoMatrix f ξ₀).det = 3 / 16 := by
    rw [hM₀_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hdet₁ : (infoMatrix f (dOptimalIter f ξ₀ 1)).det = 1 / 4 := by
    rw [hM₁_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hlog_lt : Real.log (infoMatrix f (dOptimalIter f ξ₀ 0)).det <
      Real.log (infoMatrix f (dOptimalIter f ξ₀ 1)).det := by
    rw [dOptimalIter_zero, hdet₀, hdet₁]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hpuk : (1 / 2 : ℝ) ≤ dEfficiency f ξ₀ (dOptimalIter f ξ₀ 1) := by
    have h := pukelsheim_dEfficiency_ge_div f hM₀_pos hM₁_pos (by norm_num : (0 : ℝ) < 4)
      fun x _ ↦ by fin_cases x <;> [ (dsimp; rw [hq0]); (dsimp; rw [hq1]; norm_num) ]
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h; linarith
  have heff_lt : dEfficiency f ξ₀ (dOptimalIter f ξ₀ 1) < 1 := by
    rw [dEfficiency_def, hdet₀, hdet₁]; norm_num
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hM₀_pos, hξ₁_0, hξ₁_1, hlog_lt, hpuk, heff_lt,
    tendsto_dOptimalIter_l1_diff_zero f hM₀_pos⟩

end MultiplicativeD

end ProbabilityTheory
