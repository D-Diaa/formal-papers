module

public import PaperLib.Optimization.Conic.MatrixSLemma.QuadraticMatrixForm

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import PaperLib.Optimization.Conic.MatrixSLemma.Nonstrict

/-!
# Strict Matrix $\mathcal{S}$-Lemmas (Bounded, Full-Block Nonsingular, and Unbounded)

This module establishes exact necessary and sufficient linear matrix inequality characterizations
for strict quadratic matrix implications `(qmiEval M Z).PosDef` over non-strict quadratic matrix
inequality sets `Z ∈ qmiSet N`.

## Main results

* `PaperLib.Optimization.MatrixSLemma.PosSemidef.mulVec_eq_zero_of_dotProduct_eq_zero`: kernel
  characterization of vanishing quadratic forms for real positive semidefinite matrices.
* `PaperLib.Optimization.MatrixSLemma.strictMatrixSLemma_isCompact_iff`,
  `PaperLib.Optimization.MatrixSLemma.strictMatrixSLemma_bounded_iff`: bounded strict matrix
  $\mathcal{S}$-lemma over compact (equivalently entrywise bounded) QMI sets under generalized
  Slater `∃ Z₀, Z₀ ∈ strictQmiSet N`.
* `PaperLib.Optimization.MatrixSLemma.strictMatrixSLemma_scherer_iff`: full-block nonsingular
  strict matrix $\mathcal{S}$-lemma when `IsUnit N`, `N.toBlocks₁₁.PosSemidef`, and
  `(-N.toBlocks₂₂).PosDef`.
* `PaperLib.Optimization.MatrixSLemma.strictMatrixSLemma_ker_le`,
  `PaperLib.Optimization.MatrixSLemma.strictMatrixSLemma_unbounded_iff`: kernel inclusion and
  unbounded strict matrix $\mathcal{S}$-lemma yielding `α ≥ 0` and `β > 0`.
* `PaperLib.Optimization.MatrixSLemma.posDef_qmiEval_of_sum_smul_sub`: multi-multiplier matrix
  $\mathcal{S}$-procedure for finite intersections of QMI sets.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
* H. J. van Waarde, M. K. Camlibel, J. Eising, and H. L. Trentelman, *Quadratic Matrix
  Inequalities with Applications to Data-Based Control*, SIAM J. Control Optim. **61** (2023),
  no. 4, 2251–2281, doi:10.1137/22m1486807.
-/

public section

open Set Matrix
open scoped Matrix

namespace PaperLib.Optimization.MatrixSLemma

/-! ### Positive-Semidefinite Zero-Quadratic-Form Lemma -/

section PsdZeroHelpers

variable {n : Type*}

private lemma isHermitian_of_isSymm_real₂ {l : Type*} {A : Matrix l l ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hA.eq

private lemma isSymm_of_posSemidef_real {l : Type*} {A : Matrix l l ℝ} (hA : A.PosSemidef) :
    A.IsSymm := by
  have h := hA.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

/-- For a real positive semidefinite matrix `Q`, vanishing of `v ⬝ᵥ Q *ᵥ v = 0` implies
`Q *ᵥ v = 0`. -/
theorem PosSemidef.mulVec_eq_zero_of_dotProduct_eq_zero [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {v : n → ℝ} (hv : v ⬝ᵥ Q *ᵥ v = 0) :
    Q *ᵥ v = 0 := by
  have hQ_symm : Q.IsSymm := isSymm_of_posSemidef_real hQ
  let u : n → ℝ := Q *ᵥ v
  by_contra hu_ne
  have huu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (fun h0 ↦ hu_ne (dotProduct_self_eq_zero.mp h0.symm))
  let D : ℝ := |u ⬝ᵥ Q *ᵥ u| + 1
  have hD_pos : 0 < D := by positivity
  let t : ℝ := -(u ⬝ᵥ u) / (2 * D)
  have hnonneg : 0 ≤ (v + t • u) ⬝ᵥ Q *ᵥ (v + t • u) := hQ.dotProduct_mulVec_nonneg (v + t • u)
  have hcomm : u ⬝ᵥ Q *ᵥ v = u ⬝ᵥ u := rfl
  have hcomm2 : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ_symm.eq]
  have hexp : (v + t • u) ⬝ᵥ Q *ᵥ (v + t • u) =
      2 * t * (u ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ Q *ᵥ u) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hv, hcomm, hcomm2, zero_add]
    ring
  rw [hexp] at hnonneg
  have ht_le : t ^ 2 * (u ⬝ᵥ Q *ᵥ u) ≤ t ^ 2 * D := by
    have h1 : u ⬝ᵥ Q *ᵥ u ≤ D := by dsimp [D]; linarith [le_abs_self (u ⬝ᵥ Q *ᵥ u)]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  have hcalc : 2 * t * (u ⬝ᵥ u) + t ^ 2 * D = -(3 * (u ⬝ᵥ u) ^ 2 / (4 * D)) := by
    dsimp [t]
    field_simp [hD_pos.ne']
    ring
  have hpos : 0 < 3 * (u ⬝ᵥ u) ^ 2 / (4 * D) := by positivity
  linarith

end PsdZeroHelpers

/-! ### Bounded Strict Matrix S-Lemma and Scherer Full-Block Corollary -/

section BoundedStrictSLemma

variable {k n : Type*}

/-- **Bounded Strict Matrix $\mathcal{S}$-lemma (compact form)**: for symmetric matrices
`M, N : Matrix (k ⊕ n) (k ⊕ n) ℝ` (`[Nonempty k]`), if `qmiSet N` is compact and generalized
Slater `∃ Z₀, Z₀ ∈ strictQmiSet N` holds, then `∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef` holds if and
only if there exists `α ≥ 0` such that `(M - α • N).PosDef`. -/
theorem strictMatrixSLemma_isCompact_iff [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hComp : IsCompact (qmiSet N)) (hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N) :
    (∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosDef := by
  classical
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, hpd⟩ Z hZN ↦ ?_⟩
  · obtain ⟨Z₀, hZ₀⟩ := hSlater
    let S : Set (EuclideanSpace ℝ k) := Metric.sphere 0 1
    have hKS_comp : IsCompact (qmiSet N ×ˢ S) := hComp.prod (isCompact_sphere 0 1)
    let i₀ : k := Classical.arbitrary k
    have hKS_ne : (qmiSet N ×ˢ S).Nonempty :=
      ⟨(Z₀, EuclideanSpace.single i₀ 1), strictQmiSet_subset_qmiSet N hZ₀, by simp [S]⟩
    let e := EuclideanSpace.equiv k ℝ
    let Ikn : Matrix (k ⊕ n) (k ⊕ n) ℝ := 1
    let num : Matrix n k ℝ × EuclideanSpace ℝ k → ℝ :=
      fun p ↦ (e p.2) ⬝ᵥ qmiEval M p.1 *ᵥ (e p.2)
    let den : Matrix n k ℝ × EuclideanSpace ℝ k → ℝ :=
      fun p ↦ (e p.2) ⬝ᵥ qmiEval Ikn p.1 *ᵥ (e p.2)
    have hnum_cont : Continuous num :=
      (e.continuous.comp continuous_snd).dotProduct
        (((continuous_qmiEval M).comp continuous_fst).matrix_mulVec
          (e.continuous.comp continuous_snd))
    have hden_cont : Continuous den :=
      (e.continuous.comp continuous_snd).dotProduct
        (((continuous_qmiEval Ikn).comp continuous_fst).matrix_mulVec
          (e.continuous.comp continuous_snd))
    have hden_pos_on : ∀ p ∈ qmiSet N ×ˢ S, 0 < den p := by
      rintro ⟨Z, u⟩ ⟨_, huS⟩
      have hu_ne : e u ≠ 0 := fun h0 ↦ by
        have hn : ‖u‖ = 1 := by simpa [S] using huS
        have h0' : u = 0 := e.injective (by simpa using h0)
        simp [h0'] at hn
      exact (PosDef.qmiEval (PosDef.one (n := k ⊕ n) (R := ℝ)) Z).dotProduct_mulVec_pos hu_ne
    have hφ_contOn : ContinuousOn (fun p ↦ num p / den p) (qmiSet N ×ˢ S) :=
      hnum_cont.continuousOn.div hden_cont.continuousOn fun p hp ↦ (hden_pos_on p hp).ne'
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hKS_comp.exists_isMinOn hKS_ne hφ_contOn
    have hp₀_num_pos : 0 < num p₀ := by
      have hu_ne : e p₀.2 ≠ 0 := fun h0 ↦ by
        have hn : ‖p₀.2‖ = 1 := by simpa [S] using hp₀.2
        have h0' : p₀.2 = 0 := e.injective (by simpa using h0)
        simp [h0'] at hn
      exact (himp p₀.1 hp₀.1).dotProduct_mulVec_pos hu_ne
    let ε : ℝ := (num p₀ / den p₀) / 2
    have hε_pos : 0 < ε := half_pos (div_pos hp₀_num_pos (hden_pos_on p₀ hp₀))
    have hMε_symm : (M - ε • Ikn).IsSymm := hM.sub (isSymm_one.smul ε)
    have hMε_psd : ∀ Z ∈ qmiSet N, (qmiEval (M - ε • Ikn) Z).PosSemidef := by
      intro Z hZ
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm_real₂ (IsSymm.qmiEval hMε_symm Z), fun y ↦ ?_⟩
      have hstar : star y = y := rfl
      rw [hstar, qmiEval_sub_left, qmiEval_smul_left, sub_mulVec, smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      by_cases hy : y = 0
      · simp [hy]
      · let yE : EuclideanSpace ℝ k := e.symm y
        have hy_norm : 0 < ‖yE‖ := norm_pos_iff.mpr fun h0 ↦
          hy (by simpa [yE] using congrArg e h0)
        let u : EuclideanSpace ℝ k := ‖yE‖⁻¹ • yE
        have hu_eq : e u = ‖yE‖⁻¹ • y := by
          dsimp [u, yE]
          rw [map_smul, e.apply_symm_apply]
        have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hy_norm.ne']
        have hmem_prod : (Z, u) ∈ qmiSet N ×ˢ S := ⟨hZ, huS⟩
        have hmin : 2 * ε ≤ num (Z, u) / den (Z, u) := by
          have hle_p₀ : num p₀ / den p₀ ≤ num (Z, u) / den (Z, u) :=
            isMinOn_iff.mp hp₀_min (Z, u) hmem_prod
          dsimp [ε]; linarith
        have hden_pos : 0 < den (Z, u) := hden_pos_on (Z, u) hmem_prod
        have hle_u : ε * den (Z, u) ≤ num (Z, u) := by
          have h2 : 2 * ε * den (Z, u) ≤ num (Z, u) := (le_div_iff₀ hden_pos).mp hmin
          nlinarith [mul_pos hε_pos hden_pos]
        have hnum_scale : num (Z, u) = (‖yE‖ ^ 2)⁻¹ * (y ⬝ᵥ qmiEval M Z *ᵥ y) := by
          dsimp [num]
          rw [hu_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        have hden_scale : den (Z, u) = (‖yE‖ ^ 2)⁻¹ * (y ⬝ᵥ qmiEval Ikn Z *ᵥ y) := by
          dsimp [den]
          rw [hu_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        rw [hnum_scale, hden_scale] at hle_u
        have hsq_pos : 0 < ‖yE‖ ^ 2 := sq_pos_of_pos hy_norm
        have hmul := mul_le_mul_of_nonneg_left hle_u hsq_pos.le
        have h1 : ‖yE‖ ^ 2 * (ε * ((‖yE‖ ^ 2)⁻¹ * (y ⬝ᵥ qmiEval Ikn Z *ᵥ y))) =
            ε * (y ⬝ᵥ qmiEval Ikn Z *ᵥ y) := by field_simp [hsq_pos.ne']
        have h2 : ‖yE‖ ^ 2 * ((‖yE‖ ^ 2)⁻¹ * (y ⬝ᵥ qmiEval M Z *ᵥ y)) =
            y ⬝ᵥ qmiEval M Z *ᵥ y := by field_simp [hsq_pos.ne']
        linarith
    obtain ⟨α, hα, hpsd⟩ := (matrixSLemma_iff hMε_symm hN ⟨Z₀, hZ₀⟩).mp hMε_psd
    refine ⟨α, hα, ?_⟩
    have heq : M - α • N = ε • Ikn + (M - ε • Ikn - α • N) := by abel
    rw [heq]
    exact ((PosDef.one (n := k ⊕ n) (R := ℝ)).smul hε_pos).add_posSemidef hpsd
  · rw [mem_qmiSet_iff] at hZN
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real₂ (IsSymm.qmiEval hM Z), fun y hy ↦ ?_⟩
    have hstar : star y = y := rfl
    rw [hstar]
    have h1 : 0 < y ⬝ᵥ qmiEval (M - α • N) Z *ᵥ y := (PosDef.qmiEval hpd Z).dotProduct_mulVec_pos hy
    rw [qmiEval_sub_left, qmiEval_smul_left, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 ≤ y ⬝ᵥ qmiEval N Z *ᵥ y := hZN.dotProduct_mulVec_nonneg y
    nlinarith [mul_nonneg hα h2]

/-- **Bounded Strict Matrix $\mathcal{S}$-lemma**: for symmetric matrices
`M, N : Matrix (k ⊕ n) (k ⊕ n) ℝ` (`[Nonempty k]`), if `qmiSet N` is entrywise bounded and
generalized Slater `∃ Z₀, Z₀ ∈ strictQmiSet N` holds, then
`(∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef) ↔ ∃ α ≥ 0, (M - α • N).PosDef`. -/
theorem strictMatrixSLemma_bounded_iff [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hBdd : IsEntrywiseBounded (qmiSet N)) (hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N) :
    (∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosDef :=
  strictMatrixSLemma_isCompact_iff hM hN (hBdd.isCompact (isClosed_qmiSet hN)) hSlater

/-- **Full-block nonsingular Strict Matrix $\mathcal{S}$-lemma**: for symmetric matrices
`M, N : Matrix (k ⊕ n) (k ⊕ n) ℝ` (`[Nonempty k]`), if `IsUnit N`, `N.toBlocks₁₁.PosSemidef`,
and `(-N.toBlocks₂₂).PosDef`, then `(∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef)` holds if and only if
`∃ α ≥ 0, (M - α • N).PosDef`. -/
theorem strictMatrixSLemma_scherer_iff [Fintype k] [DecidableEq k] [Nonempty k]
    [Fintype n] [DecidableEq n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hN_unit : IsUnit N) (hN₁₁ : N.toBlocks₁₁.PosSemidef) (hN₂₂ : (-N.toBlocks₂₂).PosDef) :
    (∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosDef := by
  have hBdd : IsEntrywiseBounded (qmiSet N) :=
    isEntrywiseBounded_qmiSet_of_neg_toBlocks₂₂_posDef hN hN₂₂
  refine strictMatrixSLemma_bounded_iff hM hN hBdd ?_
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hN.eq (Sum.inl j)) (Sum.inr i)
  have h22_symm : N.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using (congrFun (congrFun hN.eq (Sum.inr i)) (Sum.inr j))
  have hN₂₂_unit : IsUnit N.toBlocks₂₂ := by
    rw [← neg_neg N.toBlocks₂₂]
    exact hN₂₂.isUnit.neg
  have hN₂₂_det : IsUnit N.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).mp hN₂₂_unit
  let Z₀ : Matrix n k ℝ := -N.toBlocks₂₂⁻¹ * N.toBlocks₁₂ᵀ
  refine ⟨Z₀, ?_⟩
  rw [mem_strictQmiSet_iff]
  have hZ₀_eval : qmiEval N Z₀ =
      N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ := by
    have hneg_inv : -N.toBlocks₂₂⁻¹ = (-N.toBlocks₂₂)⁻¹ :=
      (inv_eq_right_inv (by rw [neg_mul_neg]; exact mul_nonsing_inv _ hN₂₂_det)).symm
    have hZ₀_t : Z₀ᵀ = -N.toBlocks₁₂ * (N.toBlocks₂₂⁻¹) := by
      dsimp [Z₀]
      rw [transpose_mul, transpose_transpose, transpose_neg, transpose_nonsing_inv, h22_symm.eq,
        Matrix.mul_neg, Matrix.neg_mul]
    rw [qmiEval_eq_toBlocks, h21, hZ₀_t]
    dsimp [Z₀]
    have hmid : N.toBlocks₁₂ * N.toBlocks₂₂⁻¹ * N.toBlocks₂₂ = N.toBlocks₁₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hN₂₂_det, Matrix.mul_one]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hmid, ← hneg_inv]
    abel_nf
  have hpsd : (qmiEval N Z₀).PosSemidef := by
    rw [hZ₀_eval]
    have hterm2 : (N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hN₂₂.inv.posSemidef.mul_mul_conjTranspose_same N.toBlocks₁₂
    exact hN₁₁.add hterm2
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real₂ (IsSymm.qmiEval hN Z₀), fun y hy ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar]
  have hnn : 0 ≤ y ⬝ᵥ qmiEval N Z₀ *ᵥ y := hpsd.dotProduct_mulVec_nonneg y
  refine lt_of_le_of_ne hnn fun h0 ↦ hy ?_
  have hSy : qmiEval N Z₀ *ᵥ y = 0 :=
    PosSemidef.mulVec_eq_zero_of_dotProduct_eq_zero hpsd h0.symm
  let w : k ⊕ n → ℝ := fromRows (1 : Matrix k k ℝ) Z₀ *ᵥ y
  have hNw : N *ᵥ w = 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks N]
    dsimp [w]
    rw [fromRows_mulVec, one_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hbot : N.toBlocks₂₁ *ᵥ y + N.toBlocks₂₂ *ᵥ (Z₀ *ᵥ y) = 0 := by
      rw [h21]
      dsimp [Z₀]
      rw [mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hN₂₂_det, Matrix.one_mul, neg_mulVec, add_neg_cancel]
    have htop : N.toBlocks₁₁ *ᵥ y + N.toBlocks₁₂ *ᵥ (Z₀ *ᵥ y) = 0 := by
      have hq : qmiEval N Z₀ *ᵥ y =
          (N.toBlocks₁₁ *ᵥ y + N.toBlocks₁₂ *ᵥ (Z₀ *ᵥ y)) +
            Z₀ᵀ *ᵥ (N.toBlocks₂₁ *ᵥ y + N.toBlocks₂₂ *ᵥ (Z₀ *ᵥ y)) := by
        rw [qmiEval_eq_toBlocks]
        simp only [add_mulVec, mulVec_add, Matrix.mul_assoc, mulVec_mulVec]
        abel_nf
      rw [hbot, mulVec_zero, add_zero] at hq
      exact hq.symm.trans hSy
    rw [htop, hbot]
    ext (i | r) <;> rfl
  have hN_det : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN_unit
  have hw0 : w = 0 := by
    calc w = (N⁻¹ * N) *ᵥ w := by rw [nonsing_inv_mul N hN_det, one_mulVec]
      _ = N⁻¹ *ᵥ (N *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hNw, mulVec_zero]
  ext j
  simpa [w, fromRows_mulVec, one_mulVec] using congrFun hw0 (Sum.inl j)

end BoundedStrictSLemma

/-! ### Unbounded Strict Matrix S-Lemma and Multi-Multiplier S-Procedure -/

section UnboundedStrictSLemma

variable {k n : Type*}

private lemma qmiEval_add_smul_vecMulVec_ker [Fintype k] [DecidableEq k] [Fintype n]
    {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm)
    {v : n → ℝ} (hv22 : N.toBlocks₂₂ *ᵥ v = 0) (hv12 : N.toBlocks₁₂ *ᵥ v = 0)
    (Z₀ : Matrix n k ℝ) (w : k → ℝ) (γ : ℝ) :
    qmiEval N (Z₀ + γ • vecMulVec v w) = qmiEval N Z₀ := by
  have hN21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hN.eq (Sum.inl j)) (Sum.inr i)
  have hN22_symm : N.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using congrFun (congrFun hN.eq (Sum.inr i)) (Sum.inr j)
  let Zv : Matrix n k ℝ := vecMulVec v w
  have hN22_Zv : N.toBlocks₂₂ * Zv = 0 := by
    ext i j
    have hi : (N.toBlocks₂₂ *ᵥ v) i = 0 := congrFun hv22 i
    calc ∑ r, N.toBlocks₂₂ i r * (v r * w j)
        = (N.toBlocks₂₂ *ᵥ v) i * w j := by simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hi, zero_mul]
  have hN12_Zv : N.toBlocks₁₂ * Zv = 0 := by
    ext i j
    have hi : (N.toBlocks₁₂ *ᵥ v) i = 0 := congrFun hv12 i
    calc ∑ r, N.toBlocks₁₂ i r * (v r * w j)
        = (N.toBlocks₁₂ *ᵥ v) i * w j := by simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hi, zero_mul]
  have hZv_t_N22 : Zvᵀ * N.toBlocks₂₂ = 0 := by
    rw [← transpose_zero, ← hN22_Zv, transpose_mul, hN22_symm.eq]
  have hZv_t_N21 : Zvᵀ * N.toBlocks₂₁ = 0 := by
    rw [hN21, ← transpose_zero, ← hN12_Zv, transpose_mul]
  rw [qmiEval_eq_toBlocks, qmiEval_eq_toBlocks]
  change N.toBlocks₁₁ + N.toBlocks₁₂ * (Z₀ + γ • Zv) + (Z₀ + γ • Zv)ᵀ * N.toBlocks₂₁ +
      (Z₀ + γ • Zv)ᵀ * N.toBlocks₂₂ * (Z₀ + γ • Zv) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    transpose_add, transpose_smul, Matrix.mul_assoc, hN12_Zv, hN22_Zv, hZv_t_N21,
    Matrix.mul_zero, smul_zero, add_zero]
  rw [← Matrix.mul_assoc Zvᵀ, hZv_t_N22, Matrix.zero_mul, smul_zero, add_zero]

private lemma ker_le_toBlocks₂₂ [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hM₂₂ : (-M.toBlocks₂₂).PosSemidef)
    (hker : ∀ v : n → ℝ, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0)
    {Z₀ : Matrix n k ℝ} (hZ₀ : Z₀ ∈ qmiSet N)
    (himp : ∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef)
    {v : n → ℝ} (hv : N.toBlocks₂₂ *ᵥ v = 0) :
    M.toBlocks₂₂ *ᵥ v = 0 := by
  rw [mem_qmiSet_iff] at hZ₀
  have hM21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hM.eq (Sum.inl j)) (Sum.inr i)
  have hM22_symm : M.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using congrFun (congrFun hM.eq (Sum.inr i)) (Sum.inr j)
  let i₀ : k := Classical.arbitrary k
  let e₀ : k → ℝ := Pi.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 i₀
  have hvv_zero : v ⬝ᵥ (-M.toBlocks₂₂) *ᵥ v = 0 := by
    have hnn : 0 ≤ v ⬝ᵥ (-M.toBlocks₂₂) *ᵥ v := hM₂₂.dotProduct_mulVec_nonneg v
    refine le_antisymm ?_ hnn
    by_contra! hpos_c
    let c₀ : ℝ := e₀ ⬝ᵥ qmiEval M Z₀ *ᵥ e₀
    let b₀ : ℝ := 2 * (e₀ ⬝ᵥ (M.toBlocks₁₂ *ᵥ v) + (Z₀ *ᵥ e₀) ⬝ᵥ (M.toBlocks₂₂ *ᵥ v))
    let a₀ : ℝ := v ⬝ᵥ (-M.toBlocks₂₂) *ᵥ v
    let D : ℝ := |c₀| + |b₀| + 1
    let γ : ℝ := D / a₀ + 1
    have hγ_gt : 1 < γ := by dsimp [γ]; linarith [div_pos (by positivity : 0 < D) hpos_c]
    have hZ_mem : Z₀ + γ • vecMulVec v e₀ ∈ qmiSet N := by
      rw [mem_qmiSet_iff, qmiEval_add_smul_vecMulVec_ker hN hv (hker v hv)]
      exact hZ₀
    have hpd_γ : 0 < e₀ ⬝ᵥ qmiEval M (Z₀ + γ • vecMulVec v e₀) *ᵥ e₀ :=
      (himp _ hZ_mem).dotProduct_mulVec_pos he₀_ne
    have hZhe₀ : vecMulVec v e₀ *ᵥ e₀ = v := by
      ext r
      simp [vecMulVec_apply, mulVec, dotProduct, e₀, Pi.single_apply]
    have hexp : e₀ ⬝ᵥ qmiEval M (Z₀ + γ • vecMulVec v e₀) *ᵥ e₀ = c₀ + γ * b₀ - γ ^ 2 * a₀ := by
      rw [dotProduct_qmiEval_mulVec]
      have hfr : fromRows (1 : Matrix k k ℝ) (Z₀ + γ • vecMulVec v e₀) *ᵥ e₀ =
          Sum.elim e₀ (Z₀ *ᵥ e₀ + γ • v) := by
        rw [fromRows_mulVec, one_mulVec, add_mulVec, smul_mulVec, hZhe₀]
      rw [hfr]
      conv_lhs => rw [← fromBlocks_toBlocks M]
      rw [hM21, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        sumElim_dotProduct_sumElim]
      have hc₀_eq : c₀ = e₀ ⬝ᵥ (M.toBlocks₁₁ *ᵥ e₀ + M.toBlocks₁₂ *ᵥ (Z₀ *ᵥ e₀)) +
          (Z₀ *ᵥ e₀) ⬝ᵥ (M.toBlocks₁₂ᵀ *ᵥ e₀ + M.toBlocks₂₂ *ᵥ (Z₀ *ᵥ e₀)) := by
        dsimp [c₀]
        rw [dotProduct_qmiEval_mulVec]
        have hfr0 : fromRows (1 : Matrix k k ℝ) Z₀ *ᵥ e₀ = Sum.elim e₀ (Z₀ *ᵥ e₀) := by
          rw [fromRows_mulVec, one_mulVec]
        rw [hfr0]
        conv_lhs => rw [← fromBlocks_toBlocks M]
        rw [hM21, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
          sumElim_dotProduct_sumElim]
      have hsym12 : v ⬝ᵥ (M.toBlocks₁₂ᵀ *ᵥ e₀) = e₀ ⬝ᵥ (M.toBlocks₁₂ *ᵥ v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      have hsym22 : v ⬝ᵥ (M.toBlocks₂₂ *ᵥ (Z₀ *ᵥ e₀)) = (Z₀ *ᵥ e₀) ⬝ᵥ (M.toBlocks₂₂ *ᵥ v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM22_symm.eq, dotProduct_comm]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_smul, smul_eq_mul, neg_mulVec, dotProduct_neg, b₀, a₀] at hc₀_eq ⊢
      rw [← hsym12, ← hsym22] at *
      linarith
    rw [hexp] at hpd_γ
    have hγa : D + a₀ = γ * a₀ := by
      have ha₀_ne : a₀ ≠ 0 := hpos_c.ne'
      dsimp [γ]
      field_simp [ha₀_ne]
    have hγ2a : γ * D < γ ^ 2 * a₀ := by nlinarith
    have hcb : c₀ + γ * b₀ ≤ γ * D := by
      have hc_le : c₀ ≤ |c₀| := le_abs_self c₀
      have hb_le : b₀ ≤ |b₀| := le_abs_self b₀
      dsimp [D]
      nlinarith [abs_nonneg c₀, abs_nonneg b₀]
    linarith
  have hneg := PosSemidef.mulVec_eq_zero_of_dotProduct_eq_zero hM₂₂ hvv_zero
  simpa [neg_mulVec] using hneg

/-- **Kernel inclusion lemma for the unbounded Strict Matrix $\mathcal{S}$-lemma**: if `M` and `N`
are symmetric, `(-M.toBlocks₂₂).PosSemidef`, `∀ v, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0`,
`∃ Z₀, Z₀ ∈ qmiSet N`, and `∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef` (`[Nonempty k]`), then every
`v ∈ ker N.toBlocks₂₂` satisfies `M.toBlocks₂₂ *ᵥ v = 0` and `M.toBlocks₁₂ *ᵥ v = 0`. -/
theorem strictMatrixSLemma_ker_le [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hM₂₂ : (-M.toBlocks₂₂).PosSemidef)
    (hker : ∀ v : n → ℝ, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0)
    (hFeas : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ qmiSet N)
    (himp : ∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef)
    {v : n → ℝ} (hv : N.toBlocks₂₂ *ᵥ v = 0) :
    M.toBlocks₂₂ *ᵥ v = 0 ∧ M.toBlocks₁₂ *ᵥ v = 0 := by
  obtain ⟨Z₀, hZ₀⟩ := hFeas
  have hM22_v : M.toBlocks₂₂ *ᵥ v = 0 := ker_le_toBlocks₂₂ hM hN hM₂₂ hker hZ₀ himp hv
  refine ⟨hM22_v, ?_⟩
  rw [mem_qmiSet_iff] at hZ₀
  have hM21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hM.eq (Sum.inl j)) (Sum.inr i)
  have hM22_symm : M.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using congrFun (congrFun hM.eq (Sum.inr i)) (Sum.inr j)
  let w : k → ℝ := M.toBlocks₁₂ *ᵥ v
  by_contra hw_ne
  have hww_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne
    (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
    (fun h0 ↦ hw_ne (dotProduct_self_eq_zero.mp h0.symm))
  let Zw : Matrix n k ℝ := vecMulVec v w
  let c₁ : ℝ := w ⬝ᵥ qmiEval M Z₀ *ᵥ w
  let γ : ℝ := -(|c₁| + 1) / (2 * (w ⬝ᵥ w) ^ 2)
  have hZw_mem : Z₀ + γ • Zw ∈ qmiSet N := by
    rw [mem_qmiSet_iff, qmiEval_add_smul_vecMulVec_ker hN hv (hker v hv)]
    exact hZ₀
  have hpd_w : 0 < w ⬝ᵥ qmiEval M (Z₀ + γ • Zw) *ᵥ w :=
    (himp _ hZw_mem).dotProduct_mulVec_pos hw_ne
  have hM22_Zw : M.toBlocks₂₂ * Zw = 0 := by
    ext i j
    have hi : (M.toBlocks₂₂ *ᵥ v) i = 0 := congrFun hM22_v i
    calc ∑ r, M.toBlocks₂₂ i r * (v r * w j)
        = (M.toBlocks₂₂ *ᵥ v) i * w j := by simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hi, zero_mul]
  have hZw_t_M22 : Zwᵀ * M.toBlocks₂₂ = 0 := by
    rw [← transpose_zero, ← hM22_Zw, transpose_mul, hM22_symm.eq]
  have hZww : Zw *ᵥ w = (w ⬝ᵥ w) • v := by
    ext r
    simp only [Zw, vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hexp_w : w ⬝ᵥ qmiEval M (Z₀ + γ • Zw) *ᵥ w = c₁ + 2 * γ * (w ⬝ᵥ w) ^ 2 := by
    have hmat : qmiEval M (Z₀ + γ • Zw) =
        qmiEval M Z₀ + γ • (M.toBlocks₁₂ * Zw + Zwᵀ * M.toBlocks₁₂ᵀ) := by
      rw [qmiEval_eq_toBlocks, qmiEval_eq_toBlocks, hM21]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        transpose_add, transpose_smul, Matrix.mul_assoc, hM22_Zw, Matrix.mul_zero, smul_zero,
        add_zero, smul_add]
      rw [← Matrix.mul_assoc Zwᵀ, hZw_t_M22, Matrix.zero_mul, smul_zero, add_zero]
      abel_nf
    rw [hmat, add_mulVec, smul_mulVec, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_add, smul_eq_mul]
    have ht1 : w ⬝ᵥ (M.toBlocks₁₂ * Zw) *ᵥ w = (w ⬝ᵥ w) ^ 2 := by
      rw [← mulVec_mulVec, hZww, mulVec_smul, dotProduct_smul, smul_eq_mul]
      change w ⬝ᵥ w * (w ⬝ᵥ w) = (w ⬝ᵥ w) ^ 2
      ring
    have ht2 : w ⬝ᵥ (Zwᵀ * M.toBlocks₁₂ᵀ) *ᵥ w = (w ⬝ᵥ w) ^ 2 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose,
        transpose_transpose, dotProduct_comm]
      exact ht1
    rw [ht1, ht2]
    ring
  rw [hexp_w] at hpd_w
  have hval : 2 * γ * (w ⬝ᵥ w) ^ 2 = -(|c₁| + 1) := by
    dsimp [γ]
    have hsq_ne : (w ⬝ᵥ w) ^ 2 ≠ 0 := (sq_pos_of_pos hww_pos).ne'
    field_simp [hsq_ne]
  linarith [le_abs_self c₁]

private lemma exists_pos_coercive_on_ker_orth [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (V : Submodule ℝ (EuclideanSpace ℝ n))
    (hV : ∀ u : EuclideanSpace ℝ n, u ∈ V ↔ Q *ᵥ (EuclideanSpace.equiv n ℝ u) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Vᗮ,
      c * ((EuclideanSpace.equiv n ℝ u) ⬝ᵥ (EuclideanSpace.equiv n ℝ u)) ≤
        (EuclideanSpace.equiv n ℝ u) ⬝ᵥ Q *ᵥ (EuclideanSpace.equiv n ℝ u) := by
  let e := EuclideanSpace.equiv n ℝ
  let S_V : Set (EuclideanSpace ℝ n) := (Vᗮ : Set (EuclideanSpace ℝ n)) ∩ Metric.sphere 0 1
  have hSV_comp : IsCompact S_V :=
    (isCompact_sphere 0 1).inter_left Vᗮ.isClosed_of_finiteDimensional
  by_cases hne : S_V.Nonempty
  · let φ : EuclideanSpace ℝ n → ℝ := fun u ↦ (e u) ⬝ᵥ Q *ᵥ (e u)
    have hφ_cont : Continuous φ :=
      e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
    obtain ⟨u₀, ⟨hu₀_orth, hu₀_sph⟩, hu₀_min⟩ := hSV_comp.exists_isMinOn hne hφ_cont.continuousOn
    have hu₀_pos : 0 < φ u₀ := by
      have hnn : 0 ≤ φ u₀ := hQ.dotProduct_mulVec_nonneg (e u₀)
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hQu₀ : Q *ᵥ (e u₀) = 0 :=
        PosSemidef.mulVec_eq_zero_of_dotProduct_eq_zero hQ h0.symm
      have hu₀_V : u₀ ∈ V := (hV u₀).mpr hQu₀
      have hu₀_zero : u₀ = 0 := Submodule.mem_bot ℝ |>.mp
        (by rw [← V.inf_orthogonal_eq_bot]; exact ⟨hu₀_V, hu₀_orth⟩)
      have hn : ‖u₀‖ = 1 := by simpa using hu₀_sph
      simp [hu₀_zero] at hn
    refine ⟨φ u₀, hu₀_pos, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hu_sq : ‖u‖ ^ 2 = (e u) ⬝ᵥ (e u) := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        simp [e, dotProduct, sq]
      let u_hat : EuclideanSpace ℝ n := ‖u‖⁻¹ • u
      have hu_hat_SV : u_hat ∈ S_V :=
        ⟨Vᗮ.smul_mem _ hu, by simp [u_hat, norm_smul, inv_mul_cancel₀ hu_norm.ne']⟩
      have hle : φ u₀ ≤ φ u_hat := hu₀_min hu_hat_SV
      have hscale : φ u_hat = (‖u‖ ^ 2)⁻¹ * ((e u) ⬝ᵥ Q *ᵥ (e u)) := by
        dsimp [φ, u_hat]
        rw [map_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale, hu_sq] at hle
      have hpos_sq : 0 < (e u) ⬝ᵥ (e u) := by linarith [hu_sq, sq_pos_of_pos hu_norm]
      exact (le_inv_mul_iff₀' hpos_sq).mp hle
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := by
      by_contra h0
      have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr h0
      exact hne ⟨‖u‖⁻¹ • u, Vᗮ.smul_mem _ hu,
        by simp [norm_smul, inv_mul_cancel₀ hu_norm.ne']⟩
    simp [hu0]

private lemma qmiEval_eq_of_col_diff_ker [Fintype k] [DecidableEq k] [Fintype n]
    {L : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hL : L.IsSymm)
    {Z₁ Z₂ : Matrix n k ℝ}
    (h22 : ∀ j : k, L.toBlocks₂₂ *ᵥ (fun r ↦ Z₁ r j - Z₂ r j) = 0)
    (h12 : ∀ j : k, L.toBlocks₁₂ *ᵥ (fun r ↦ Z₁ r j - Z₂ r j) = 0) :
    qmiEval L Z₁ = qmiEval L Z₂ := by
  have hL21 : L.toBlocks₂₁ = L.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hL.eq (Sum.inl j)) (Sum.inr i)
  have hL22_symm : L.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using congrFun (congrFun hL.eq (Sum.inr i)) (Sum.inr j)
  let D : Matrix n k ℝ := Z₁ - Z₂
  have hZ1 : Z₁ = Z₂ + D := by simp [D]
  have hL22_D : L.toBlocks₂₂ * D = 0 := by
    ext i j
    exact congrFun (h22 j) i
  have hL12_D : L.toBlocks₁₂ * D = 0 := by
    ext i j
    exact congrFun (h12 j) i
  have hDt_22 : Dᵀ * L.toBlocks₂₂ = 0 := by
    rw [← transpose_zero, ← hL22_D, transpose_mul, hL22_symm.eq]
  have hDt_21 : Dᵀ * L.toBlocks₂₁ = 0 := by
    rw [hL21, ← transpose_zero, ← hL12_D, transpose_mul]
  rw [hZ1, qmiEval_eq_toBlocks, qmiEval_eq_toBlocks]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_add, Matrix.mul_assoc,
    hL12_D, hL22_D, hDt_21, Matrix.mul_zero, add_zero]
  rw [← Matrix.mul_assoc Dᵀ, hDt_22, Matrix.zero_mul, add_zero]

private lemma isCompact_orth_qmiSet [Fintype k] [DecidableEq k] [Fintype n]
    {N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hN : N.IsSymm) (hN₂₂ : (-N.toBlocks₂₂).PosSemidef)
    (V : Submodule ℝ (EuclideanSpace ℝ n))
    (hV : ∀ u : EuclideanSpace ℝ n, u ∈ V ↔ (-N.toBlocks₂₂) *ᵥ (EuclideanSpace.equiv n ℝ u) = 0) :
    IsCompact {Z : Matrix n k ℝ |
      (∀ j : k, (EuclideanSpace.equiv n ℝ).symm (fun r ↦ Z r j) ∈ Vᗮ) ∧ Z ∈ qmiSet N} := by
  let e := EuclideanSpace.equiv n ℝ
  let K₁ : Set (Matrix n k ℝ) :=
    {Z | (∀ j : k, e.symm (fun r ↦ Z r j) ∈ Vᗮ) ∧ Z ∈ qmiSet N}
  have hclosed_orth : IsClosed {Z : Matrix n k ℝ | ∀ j : k, e.symm (fun r ↦ Z r j) ∈ Vᗮ} := by
    have heq : {Z : Matrix n k ℝ | ∀ j : k, e.symm (fun r ↦ Z r j) ∈ Vᗮ} =
        ⋂ j : k, (fun Z : Matrix n k ℝ ↦ e.symm (fun r ↦ Z r j)) ⁻¹'
          (Vᗮ : Set (EuclideanSpace ℝ n)) := by
      ext Z; simp
    rw [heq]
    refine isClosed_iInter fun j ↦ Vᗮ.isClosed_of_finiteDimensional.preimage ?_
    refine e.symm.continuous.comp (continuous_pi fun r ↦ ?_)
    exact (continuous_apply j).comp (continuous_apply r)
  have hK₁_closed : IsClosed K₁ := hclosed_orth.inter (isClosed_qmiSet hN)
  obtain ⟨c, hc_pos, hcoer⟩ := exists_pos_coercive_on_ker_orth hN₂₂ V hV
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using congrFun (congrFun hN.eq (Sum.inl j)) (Sum.inr i)
  let A : ℝ := ∑ j : k, |N.toBlocks₁₁ j j|
  let B : ℝ := 2 * ∑ j : k, ∑ i : n, |N.toBlocks₁₂ j i|
  let R : ℝ := (B + Real.sqrt (B ^ 2 + 4 * c * A)) / c + 1
  refine IsEntrywiseBounded.isCompact hK₁_closed (isEntrywiseBounded_def _ |>.mpr
    ⟨R, fun Z ⟨hZ_orth, hZ_qmi⟩ i j₀ ↦ ?_⟩)
  rw [mem_qmiSet_iff] at hZ_qmi
  let u : n → ℝ := fun r ↦ Z r j₀
  have hu_mulVec : Z *ᵥ Pi.single j₀ 1 = u := by
    ext r; simp [u, mulVec, dotProduct, Pi.single_apply]
  have hdiag : 0 ≤ (Pi.single j₀ 1) ⬝ᵥ qmiEval N Z *ᵥ (Pi.single j₀ 1) :=
    hZ_qmi.dotProduct_mulVec_nonneg (Pi.single j₀ 1)
  have hexp : (Pi.single j₀ 1) ⬝ᵥ qmiEval N Z *ᵥ (Pi.single j₀ 1) =
      N.toBlocks₁₁ j₀ j₀ + 2 * (∑ r : n, N.toBlocks₁₂ j₀ r * u r) -
        u ⬝ᵥ (-N.toBlocks₂₂) *ᵥ u := by
    rw [dotProduct_qmiEval_mulVec]
    have hfr : fromRows (1 : Matrix k k ℝ) Z *ᵥ Pi.single j₀ 1 =
        Sum.elim (Pi.single j₀ (1 : ℝ)) u := by
      rw [fromRows_mulVec, one_mulVec, hu_mulVec]
    rw [hfr]
    conv_lhs => rw [← fromBlocks_toBlocks N]
    rw [h21, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
    have h11 : (Pi.single j₀ (1 : ℝ)) ⬝ᵥ N.toBlocks₁₁ *ᵥ (Pi.single j₀ 1) =
        N.toBlocks₁₁ j₀ j₀ := by simp [dotProduct, mulVec, Pi.single_apply]
    have h12 : (Pi.single j₀ (1 : ℝ)) ⬝ᵥ N.toBlocks₁₂ *ᵥ u =
        ∑ r : n, N.toBlocks₁₂ j₀ r * u r := by simp [dotProduct, mulVec, Pi.single_apply]
    have h21_eq : u ⬝ᵥ N.toBlocks₁₂ᵀ *ᵥ (Pi.single j₀ (1 : ℝ)) =
        ∑ r : n, N.toBlocks₁₂ j₀ r * u r := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      exact h12
    have h22 : u ⬝ᵥ N.toBlocks₂₂ *ᵥ u = -(u ⬝ᵥ (-N.toBlocks₂₂) *ᵥ u) := by
      rw [neg_mulVec, dotProduct_neg, neg_neg]
    linarith
  have hcoer_u : c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (-N.toBlocks₂₂) *ᵥ u := by
    have hc := hcoer (e.symm u) (hZ_orth j₀)
    rwa [e.apply_symm_apply] at hc
  have hcol : c * (u ⬝ᵥ u) ≤ N.toBlocks₁₁ j₀ j₀ + 2 * ∑ r : n, N.toBlocks₁₂ j₀ r * u r := by
    linarith
  let S_j : ℝ := Real.sqrt (u ⬝ᵥ u)
  have hvv_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _
  have hZij_le : |Z i j₀| ≤ S_j := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hmem : u i * u i ≤ ∑ r : n, u r * u r :=
      Finset.single_le_sum (f := fun r : n ↦ u r * u r)
        (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    simpa [u, sq, dotProduct] using hmem
  have hSj_sq : S_j ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hvv_nonneg
  have hlin_bound : 2 * ∑ r : n, N.toBlocks₁₂ j₀ r * u r ≤ B * S_j := by
    have h1 : ∑ r : n, N.toBlocks₁₂ j₀ r * u r ≤
        (∑ r : n, |N.toBlocks₁₂ j₀ r|) * S_j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc N.toBlocks₁₂ j₀ r * u r ≤ |N.toBlocks₁₂ j₀ r * u r| := le_abs_self _
        _ = |N.toBlocks₁₂ j₀ r| * |u r| := abs_mul _ _
        _ ≤ |N.toBlocks₁₂ j₀ r| * S_j := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          have hmem : u r * u r ≤ ∑ r' : n, u r' * u r' :=
            Finset.single_le_sum (f := fun r' : n ↦ u r' * u r')
              (fun r' _ ↦ mul_self_nonneg _) (Finset.mem_univ r)
          simpa [sq, dotProduct] using hmem
    have h2 : ∑ r : n, |N.toBlocks₁₂ j₀ r| ≤ ∑ j : k, ∑ r : n, |N.toBlocks₁₂ j r| :=
      Finset.single_le_sum (f := fun j : k ↦ ∑ r : n, |N.toBlocks₁₂ j r|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
    dsimp [B]
    nlinarith [Real.sqrt_nonneg (u ⬝ᵥ u)]
  have hA_bound : N.toBlocks₁₁ j₀ j₀ ≤ A := by
    calc N.toBlocks₁₁ j₀ j₀ ≤ |N.toBlocks₁₁ j₀ j₀| := le_abs_self _
      _ ≤ A := Finset.single_le_sum (f := fun j : k ↦ |N.toBlocks₁₁ j j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
  have hquad : c * S_j ^ 2 ≤ A + B * S_j := by nlinarith [hcol]
  have hSj_le_R : S_j ≤ R := by
    have hcomp : (2 * c * S_j - B) ^ 2 ≤ B ^ 2 + 4 * c * A := by nlinarith
    have hsqrt : 2 * c * S_j - B ≤ Real.sqrt (B ^ 2 + 4 * c * A) := by
      calc 2 * c * S_j - B ≤ |2 * c * S_j - B| := le_abs_self _
        _ = Real.sqrt ((2 * c * S_j - B) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (B ^ 2 + 4 * c * A) := Real.sqrt_le_sqrt hcomp
    have hdiv : S_j ≤ (B + Real.sqrt (B ^ 2 + 4 * c * A)) / c := by
      rw [le_div_iff₀ hc_pos]
      have hSj_nn : 0 ≤ S_j := Real.sqrt_nonneg (u ⬝ᵥ u)
      nlinarith
    dsimp [R]; linarith
  exact hZij_le.trans hSj_le_R

/-- **Unbounded Strict Matrix $\mathcal{S}$-lemma**: for symmetric partitioned matrices
`M, N : Matrix (k ⊕ n) (k ⊕ n) ℝ` (`[Nonempty k]`), if `(-M.toBlocks₂₂).PosSemidef`,
`(-N.toBlocks₂₂).PosSemidef`, `∀ v, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0`, and
generalized Slater `∃ Z₀, Z₀ ∈ strictQmiSet N` holds, then
`∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef` holds if and only if there exist `α ≥ 0` and `β > 0`
such that `(M - α • N - fromBlocks (β • (1 : Matrix k k ℝ)) 0 0 0).PosSemidef`. -/
theorem strictMatrixSLemma_unbounded_iff [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hM₂₂ : (-M.toBlocks₂₂).PosSemidef) (hN₂₂ : (-N.toBlocks₂₂).PosSemidef)
    (hker : ∀ v : n → ℝ, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0)
    (hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N) :
    (∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ ∃ β : ℝ, 0 < β ∧
        (M - α • N - fromBlocks (β • (1 : Matrix k k ℝ)) 0 0 0).PosSemidef := by
  classical
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, β, hβ, hpsd⟩ Z hZN ↦ ?_⟩
  · obtain ⟨Z₀, hZ₀⟩ := hSlater
    have hFeas : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ qmiSet N :=
      ⟨Z₀, strictQmiSet_subset_qmiSet N hZ₀⟩
    have hkerM : ∀ v : n → ℝ, N.toBlocks₂₂ *ᵥ v = 0 →
        M.toBlocks₂₂ *ᵥ v = 0 ∧ M.toBlocks₁₂ *ᵥ v = 0 :=
      fun v hv ↦ strictMatrixSLemma_ker_le hM hN hM₂₂ hker hFeas himp hv
    let en := EuclideanSpace.equiv n ℝ
    let ek := EuclideanSpace.equiv k ℝ
    let V : Submodule ℝ (EuclideanSpace ℝ n) :=
      LinearMap.ker ((-N.toBlocks₂₂).mulVecLin.comp en.toLinearMap)
    have hV : ∀ u : EuclideanSpace ℝ n, u ∈ V ↔ (-N.toBlocks₂₂) *ᵥ (en u) = 0 := fun _ ↦ Iff.rfl
    have hV_pos : ∀ u : EuclideanSpace ℝ n, u ∈ V ↔ N.toBlocks₂₂ *ᵥ (en u) = 0 := fun u ↦ by
      rw [hV u, neg_mulVec, neg_eq_zero]
    have hV_orth : V.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace V
    let projMat : Matrix n k ℝ → Matrix n k ℝ := fun Z i j ↦
      en (en.symm (fun r ↦ Z r j) - V.starProjection (en.symm (fun r ↦ Z r j))) i
    have hproj_orth : ∀ Z : Matrix n k ℝ, ∀ j : k, en.symm (fun r ↦ projMat Z r j) ∈ Vᗮ := by
      intro Z j
      have hcol : (fun r ↦ projMat Z r j) =
          en (en.symm (fun r ↦ Z r j) - V.starProjection (en.symm (fun r ↦ Z r j))) := rfl
      rw [hcol, en.symm_apply_apply]
      exact V.sub_starProjection_mem_orthogonal (en.symm (fun r ↦ Z r j))
    have hproj_diff_ker : ∀ Z : Matrix n k ℝ, ∀ j : k,
        N.toBlocks₂₂ *ᵥ (fun r ↦ Z r j - projMat Z r j) = 0 := by
      intro Z j
      have hdiff : (fun r ↦ Z r j - projMat Z r j) =
          en (V.starProjection (en.symm (fun r ↦ Z r j))) := by
        ext r; simp [projMat]
      rw [hdiff]
      exact (hV_pos _).mp (V.starProjection_apply_mem _)
    have hqmiN_proj : ∀ Z : Matrix n k ℝ, qmiEval N (projMat Z) = qmiEval N Z := fun Z ↦
      (qmiEval_eq_of_col_diff_ker hN (hproj_diff_ker Z)
        (fun j ↦ hker _ (hproj_diff_ker Z j))).symm
    have hqmiM_proj : ∀ Z : Matrix n k ℝ, qmiEval M (projMat Z) = qmiEval M Z := fun Z ↦
      (qmiEval_eq_of_col_diff_ker hM (fun j ↦ (hkerM _ (hproj_diff_ker Z j)).1)
        (fun j ↦ (hkerM _ (hproj_diff_ker Z j)).2)).symm
    let K₁ : Set (Matrix n k ℝ) := {Z | (∀ j : k, en.symm (fun r ↦ Z r j) ∈ Vᗮ) ∧ Z ∈ qmiSet N}
    have hK₁_comp : IsCompact K₁ := isCompact_orth_qmiSet hN hN₂₂ V hV
    have hZ₀_proj_mem : projMat Z₀ ∈ K₁ :=
      ⟨hproj_orth Z₀, by
        rw [mem_qmiSet_iff, hqmiN_proj]
        exact mem_qmiSet_iff.mp (strictQmiSet_subset_qmiSet N hZ₀)⟩
    let S : Set (EuclideanSpace ℝ k) := Metric.sphere 0 1
    let i₀ : k := Classical.arbitrary k
    have hKS_comp : IsCompact (K₁ ×ˢ S) := hK₁_comp.prod (isCompact_sphere 0 1)
    have hKS_ne : (K₁ ×ˢ S).Nonempty := ⟨(projMat Z₀, EuclideanSpace.single i₀ 1),
      hZ₀_proj_mem, by simp [S]⟩
    let φ : Matrix n k ℝ × EuclideanSpace ℝ k → ℝ :=
      fun p ↦ (ek p.2) ⬝ᵥ qmiEval M p.1 *ᵥ (ek p.2)
    have hφ_cont : Continuous φ :=
      (ek.continuous.comp continuous_snd).dotProduct
        (((continuous_qmiEval M).comp continuous_fst).matrix_mulVec
          (ek.continuous.comp continuous_snd))
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hKS_comp.exists_isMinOn hKS_ne hφ_cont.continuousOn
    have hp₀_pos : 0 < φ p₀ := by
      have hu_ne : ek p₀.2 ≠ 0 := fun h0 ↦ by
        have hn : ‖p₀.2‖ = 1 := by simpa [S] using hp₀.2
        have h0' : p₀.2 = 0 := ek.injective (by simpa using h0)
        simp [h0'] at hn
      exact (himp p₀.1 hp₀.1.2).dotProduct_mulVec_pos hu_ne
    let β : ℝ := φ p₀ / 2
    have hβ_pos : 0 < β := half_pos hp₀_pos
    let Bβ : Matrix (k ⊕ n) (k ⊕ n) ℝ := fromBlocks (β • (1 : Matrix k k ℝ)) 0 0 0
    have hBβ_symm : Bβ.IsSymm := by
      dsimp [Bβ]
      rw [Matrix.IsSymm, fromBlocks_transpose, transpose_smul, transpose_one, transpose_zero,
        transpose_zero, transpose_zero]
    have hMβ_psd : ∀ Z ∈ qmiSet N, (qmiEval (M - Bβ) Z).PosSemidef := by
      intro Z hZ
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm_real₂ (IsSymm.qmiEval (hM.sub hBβ_symm) Z), fun y ↦ ?_⟩
      have hstar : star y = y := rfl
      have hBβ_eval : qmiEval Bβ Z = β • 1 := by simp [Bβ, qmiEval_fromBlocks]
      rw [hstar, qmiEval_sub_left, hBβ_eval, sub_mulVec, smul_mulVec, one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, ← hqmiM_proj Z]
      by_cases hy : y = 0
      · simp [hy]
      · let yE : EuclideanSpace ℝ k := ek.symm y
        have hy_norm : 0 < ‖yE‖ := norm_pos_iff.mpr fun h0 ↦
          hy (by simpa [yE] using congrArg ek h0)
        have hy_sq : ‖yE‖ ^ 2 = y ⬝ᵥ y := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
          simp [yE, ek, dotProduct, sq]
        let u : EuclideanSpace ℝ k := ‖yE‖⁻¹ • yE
        have hu_eq : ek u = ‖yE‖⁻¹ • y := by
          dsimp [u, yE]
          rw [map_smul, ek.apply_symm_apply]
        have hZp_K₁ : projMat Z ∈ K₁ :=
          ⟨hproj_orth Z, by rw [mem_qmiSet_iff, hqmiN_proj]; exact mem_qmiSet_iff.mp hZ⟩
        have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hy_norm.ne']
        have hmem_prod : (projMat Z, u) ∈ K₁ ×ˢ S := ⟨hZp_K₁, huS⟩
        have hmin : 2 * β ≤ φ (projMat Z, u) := by
          have hle_p₀ : φ p₀ ≤ φ (projMat Z, u) :=
            isMinOn_iff.mp hp₀_min (projMat Z, u) hmem_prod
          dsimp [β]; linarith
        have hscale : φ (projMat Z, u) = (‖yE‖ ^ 2)⁻¹ * (y ⬝ᵥ qmiEval M (projMat Z) *ᵥ y) := by
          dsimp [φ]
          rw [hu_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        rw [hscale, hy_sq] at hmin
        have hyy_pos : 0 < y ⬝ᵥ y := by linarith [hy_sq, sq_pos_of_pos hy_norm]
        have hmul : 2 * β * (y ⬝ᵥ y) ≤ y ⬝ᵥ qmiEval M (projMat Z) *ᵥ y :=
          (le_inv_mul_iff₀' hyy_pos).mp hmin
        nlinarith [mul_pos hβ_pos hyy_pos]
    obtain ⟨α, hα, hpsd⟩ := (matrixSLemma_iff (hM.sub hBβ_symm) hN ⟨Z₀, hZ₀⟩).mp hMβ_psd
    refine ⟨α, hα, β, hβ_pos, ?_⟩
    have heq : M - α • N - Bβ = M - Bβ - α • N := by abel
    rwa [heq]
  · rw [mem_qmiSet_iff] at hZN
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real₂ (IsSymm.qmiEval hM Z), fun y hy ↦ ?_⟩
    have hstar : star y = y := rfl
    rw [hstar]
    have h1 : 0 ≤ y ⬝ᵥ qmiEval (M - α • N - fromBlocks (β • 1) 0 0 0) Z *ᵥ y :=
      (PosSemidef.qmiEval hpsd Z).dotProduct_mulVec_nonneg y
    have hfb : qmiEval (fromBlocks (β • (1 : Matrix k k ℝ)) (0 : Matrix k n ℝ) 0 0) Z = β • 1 := by
      simp [qmiEval_fromBlocks]
    rw [qmiEval_sub_left, qmiEval_sub_left, qmiEval_smul_left, hfb, sub_mulVec, sub_mulVec,
      smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : 0 ≤ y ⬝ᵥ qmiEval N Z *ᵥ y := hZN.dotProduct_mulVec_nonneg y
    have hyy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
      (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      (fun h0 ↦ hy (dotProduct_self_eq_zero.mp h0.symm))
    nlinarith [mul_nonneg hα h2, mul_pos hβ hyy_pos]

private lemma qmiEval_finset_sum {ι : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    (s : Finset ι) (α : ι → ℝ) (N : ι → Matrix (k ⊕ n) (k ⊕ n) ℝ) (Z : Matrix n k ℝ) :
    qmiEval (∑ i ∈ s, α i • N i) Z = ∑ i ∈ s, α i • qmiEval (N i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, qmiEval_add_left, qmiEval_smul_left, ih, Finset.sum_insert hat]

/-- **Multi-multiplier Matrix $\mathcal{S}$-procedure**: if `M` is symmetric, `α i ≥ 0` on `s`, and
`(M - ∑ i ∈ s, α i • N i).PosDef`, then `(qmiEval M Z).PosDef` holds for every `Z` satisfying
`∀ i ∈ s, Z ∈ qmiSet (N i)`. -/
theorem posDef_qmiEval_of_sum_smul_sub {ι : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    (s : Finset ι) {M : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm)
    (N : ι → Matrix (k ⊕ n) (k ⊕ n) ℝ) {α : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hpd : (M - ∑ i ∈ s, α i • N i).PosDef)
    {Z : Matrix n k ℝ} (hZ : ∀ i ∈ s, Z ∈ qmiSet (N i)) :
    (qmiEval M Z).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real₂ (IsSymm.qmiEval hM Z), fun y hy ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar]
  have h1 : 0 < y ⬝ᵥ qmiEval (M - ∑ i ∈ s, α i • N i) Z *ᵥ y :=
    (PosDef.qmiEval hpd Z).dotProduct_mulVec_pos hy
  have hsum_nonneg : 0 ≤ y ⬝ᵥ (∑ i ∈ s, α i • qmiEval (N i) Z) *ᵥ y := by
    classical
    have hrec : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ α i ∧ Z ∈ qmiSet (N i)) →
        0 ≤ y ⬝ᵥ (∑ i ∈ t, α i • qmiEval (N i) Z) *ᵥ y := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert a u hau ih =>
        intro ht
        obtain ⟨ha_nn, haZ⟩ := ht a (Finset.mem_insert_self a u)
        rw [mem_qmiSet_iff] at haZ
        have hu := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        rw [Finset.sum_insert hau, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        have ha_q : 0 ≤ y ⬝ᵥ qmiEval (N a) Z *ᵥ y := haZ.dotProduct_mulVec_nonneg y
        nlinarith [mul_nonneg ha_nn ha_q]
    exact hrec s fun i hi ↦ ⟨hα i hi, hZ i hi⟩
  rw [qmiEval_sub_left, qmiEval_finset_sum, sub_mulVec, dotProduct_sub] at h1
  linarith

/-- Concrete non-vacuity witness on `Unit ⊕ Fin 2` for the unbounded Strict Matrix
$\mathcal{S}$-lemma (`strictMatrixSLemma_unbounded_iff`) where `N.toBlocks₂₂` is singular
(`qmiSet N` is unbounded along `ker N.toBlocks₂₂`). -/
private theorem exists_strictMatrixSLemma_unbounded_witness :
    ∃ (M N : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧
      (-M.toBlocks₂₂).PosSemidef ∧ (-N.toBlocks₂₂).PosSemidef ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ N.toBlocks₂₂ *ᵥ v = 0) ∧
      (∀ v : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0) ∧
      (∃ Z₀ : Matrix (Fin 2) Unit ℝ, Z₀ ∈ strictQmiSet N) ∧
      (∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef) ∧
      ∃ α : ℝ, 0 ≤ α ∧ ∃ β : ℝ, 0 < β ∧
        (M - α • N - fromBlocks (β • (1 : Matrix Unit Unit ℝ)) 0 0 0).PosSemidef := by
  let M : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
    fromBlocks ((2 : ℝ) • 1) 0 0 (diagonal ![-1, 0])
  let N : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
    fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (diagonal ![-1, 0])
  have hM : M.IsSymm := by
    dsimp [M]
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_smul, transpose_one, transpose_zero,
      transpose_zero, (isSymm_diagonal _).eq]
  have hN : N.IsSymm := by
    dsimp [N]
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero,
      (isSymm_diagonal _).eq]
  have hdiag_psd : (-diagonal ![-1, (0 : ℝ)]).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real₂ (isSymm_diagonal _).neg, fun x ↦ ?_⟩
    have hstar : star x = x := rfl
    rw [hstar, neg_mulVec, dotProduct_neg]
    simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0)]
  have hM₂₂ : (-M.toBlocks₂₂).PosSemidef := hdiag_psd
  have hN₂₂ : (-N.toBlocks₂₂).PosSemidef := hdiag_psd
  have hker_ne : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ N.toBlocks₂₂ *ᵥ v = 0 := by
    refine ⟨![0, 1], fun h0 ↦ by have := congrFun h0 1; norm_num at this, ?_⟩
    ext i; fin_cases i <;> simp [N, mulVec, dotProduct, Fin.sum_univ_two]
  have hker : ∀ v : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ v = 0 → N.toBlocks₁₂ *ᵥ v = 0 := by
    intro v _; simp [N]
  have hSlater : ∃ Z₀ : Matrix (Fin 2) Unit ℝ, Z₀ ∈ strictQmiSet N := by
    refine ⟨0, ?_⟩
    rw [mem_strictQmiSet_iff, qmiEval_zero_right]
    simpa [N] using (PosDef.one (n := Unit) (R := ℝ))
  have hpsd_cert : (M - (1 : ℝ) • N -
      fromBlocks ((1 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0 0).PosSemidef := by
    have heq : M - (1 : ℝ) • N - fromBlocks ((1 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0 0 = 0 := by
      ext (i | i) (j | j) <;> simp [M, N]
      ring
    rw [heq]
    exact PosSemidef.zero
  have himp : ∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef :=
    (strictMatrixSLemma_unbounded_iff hM hN hM₂₂ hN₂₂ hker hSlater).mpr
      ⟨1, zero_le_one, 1, zero_lt_one, hpsd_cert⟩
  exact ⟨M, N, hM, hN, hM₂₂, hN₂₂, hker_ne, hker, hSlater, himp,
    1, zero_le_one, 1, zero_lt_one, hpsd_cert⟩

end UnboundedStrictSLemma

end PaperLib.Optimization.MatrixSLemma
