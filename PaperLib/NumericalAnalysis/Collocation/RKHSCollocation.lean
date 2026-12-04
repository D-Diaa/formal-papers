module

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Data.Rat.Denumerable
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Reproducing Kernel Hilbert Space Collocation Methods

Collocation test atoms, explicit rank-adaptive lower-triangular Gram–Schmidt coefficients,
Hilbert-basis completeness, unconditional exact series representations with monotone remainder
decay, diagonal evaluation continuity versus pointwise-only unboundedness, and rank-adaptive
iterative nonlinear collocation convergence (together with sharpness counterexamples) for operator
equations `(L u) x = M x (u x)` between real scalar reproducing kernel Hilbert spaces.

## Main declarations

- Test atoms: `RKHSCollocation.collocAtom`, `RKHSCollocation.inner_collocAtom_right`,
  `RKHSCollocation.inner_collocAtom_left`, `RKHSCollocation.collocAtom_apply`.
- Rank-adaptive triangular Gram–Schmidt & Hilbert basis: `RKHSCollocation.collocProjCoeff`,
  `RKHSCollocation.collocNormFactor`, `RKHSCollocation.collocTriCoeff`,
  `RKHSCollocation.collocTriCoeff_eq_zero_of_normFactor_left`,
  `RKHSCollocation.collocTriCoeff_eq_zero_of_normFactor_right`,
  `RKHSCollocation.collocNormFactor_eq_norm_gramSchmidt`,
  `RKHSCollocation.collocNormFactor_sq_eq`, `RKHSCollocation.collocNormFactor_pos`,
  `RKHSCollocation.gramSchmidtNormed_eq_sum_collocTriCoeff`, `RKHSCollocation.collocBasis`,
  `RKHSCollocation.collocBasis_eq_zero_iff`, `RKHSCollocation.orthonormal_collocBasis`,
  `RKHSCollocation.orthogonal_span_collocAtom_eq_bot`, `RKHSCollocation.collocHilbertBasis`,
  `RKHSCollocation.inner_collocBasis_eq_sum_collocTriCoeff`.
- Unconditional exact series & tail decay: `RKHSCollocation.collocTrunc`,
  `RKHSCollocation.hasSum_colloc_series`, `RKHSCollocation.tendsto_collocTrunc`,
  `RKHSCollocation.tendstoUniformly_collocTrunc`,
  `RKHSCollocation.tendstoUniformly_collocTrunc_of_compactSpace`,
  `RKHSCollocation.norm_sq_sub_collocTrunc_succ`,
  `RKHSCollocation.hasSum_sq_colloc_series_tail`,
  `RKHSCollocation.norm_sq_sub_collocTrunc_eq_tsum`, `RKHSCollocation.collocTailError`,
  `RKHSCollocation.norm_sq_collocTailError_eq_tsum`,
  `RKHSCollocation.norm_collocTailError_succ_le`,
  `RKHSCollocation.antitone_norm_collocTailError`,
  `RKHSCollocation.tendsto_norm_collocTailError`.
- Diagonal continuity & counterexample: `RKHSCollocation.tendsto_apply_comp_of_tendsto_norm`,
  `RKHSCollocation.tendsto_comp_apply_of_tendsto_norm`,
  `RKHSCollocation.tendsto_comp_apply_pred_of_tendsto_norm`, `RKHSCollocation.diagUnitKernel`,
  `RKHSCollocation.exists_tendsto_pointwise_unbounded_norm`.
- Rank-adaptive iterative scheme, convergence, sharpness & witness: `RKHSCollocation.iterApprox`,
  `RKHSCollocation.iterSeed`, `RKHSCollocation.iterCoeff`,
  `RKHSCollocation.norm_sq_iterApprox_succ`, `RKHSCollocation.monotone_norm_iterApprox`,
  `RKHSCollocation.exists_strictMono_tendsto_of_denseRange`,
  `RKHSCollocation.tendsto_iterApprox_of_norm_bounded_of_pivot_subseq`,
  `RKHSCollocation.tendsto_iterApprox_eq_unique_of_pivot_subseq`,
  `RKHSCollocation.tendstoUniformly_iterApprox_eq_unique_of_pivot_subseq`,
  `RKHSCollocation.tendstoUniformly_iterApprox_eq_unique_of_compactSpace_of_pivot_subseq`,
  `RKHSCollocation.tendsto_iterApprox_of_norm_bounded`,
  `RKHSCollocation.tendsto_iterApprox_eq_unique`,
  `RKHSCollocation.tendstoUniformly_iterApprox_eq_unique`,
  `RKHSCollocation.tendstoUniformly_iterApprox_eq_unique_of_compactSpace`,
  `RKHSCollocation.constUnitKernel`,
  `RKHSCollocation.exists_constKernel_iterApprox_not_tendsto_solution`,
  `RKHSCollocation.szegoRealKernel`, `RKHSCollocation.exists_rkhs_collocation_witness`.
-/

public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace RKHSCollocation

/-! ### Collocation Test Family and Adjoint-Reproducing Identity -/

section CollocAtom

variable {Ω H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- Collocation test atom `L* k_{pts i}` in `H₁` representing point evaluation of `L u` at
`pts i` via the reproducing property of `H₂`. -/
def collocAtom (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (i : ℕ) : H₁ :=
  L.adjoint (RKHS.scalarKer H₂ (pts i))

theorem collocAtom_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (i : ℕ) :
    collocAtom L pts i = L.adjoint (RKHS.scalarKer H₂ (pts i)) := by rfl

/-- Adjoint-reproducing identity `⟪u, collocAtom L pts i⟫_ℝ = (L u) (pts i)`. -/
@[simp, grind =]
theorem inner_collocAtom_right (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (u : H₁) (i : ℕ) :
    ⟪u, collocAtom L pts i⟫_ℝ = (L u) (pts i) := by
  rw [collocAtom, ContinuousLinearMap.adjoint_inner_right, RKHS.inner_scalarKer_right]; simp

/-- Symmetric adjoint-reproducing identity `⟪collocAtom L pts i, u⟫_ℝ = (L u) (pts i)`. -/
@[simp, grind =]
theorem inner_collocAtom_left (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (i : ℕ) (u : H₁) :
    ⟪collocAtom L pts i, u⟫_ℝ = (L u) (pts i) := by
  rw [real_inner_comm, inner_collocAtom_right]

/-- Pointwise evaluation `collocAtom L pts i x = (L (RKHS.scalarKer H₁ x)) (pts i)`. -/
@[simp, grind =]
theorem collocAtom_apply [RKHS ℝ H₁ Ω ℝ] (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (i : ℕ) (x : Ω) :
    collocAtom L pts i x = (L (RKHS.scalarKer H₁ x)) (pts i) := by
  rw [← RKHS.inner_scalarKer_left x (collocAtom L pts i), inner_collocAtom_right]

end CollocAtom

/-! ### Explicit Rank-Adaptive Lower-Triangular Gram–Schmidt Coefficients -/

section TriangularGramSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projection coefficient `⟪ψ i, gramSchmidtNormed ℝ ψ k⟫_ℝ` onto the `k`-th normalized
Gram–Schmidt vector. -/
def collocProjCoeff (ψ : ℕ → H) (i k : ℕ) : ℝ :=
  ⟪ψ i, InnerProductSpace.gramSchmidtNormed ℝ ψ k⟫_ℝ

theorem collocProjCoeff_def (ψ : ℕ → H) (i k : ℕ) :
    collocProjCoeff ψ i k = ⟪ψ i, InnerProductSpace.gramSchmidtNormed ℝ ψ k⟫_ℝ := by rfl

/-- Pythagorean residual norm factor `√(‖ψ i‖ ^ 2 - ∑ k < i, (collocProjCoeff ψ i k) ^ 2)`. -/
def collocNormFactor (ψ : ℕ → H) (i : ℕ) : ℝ :=
  √(‖ψ i‖ ^ 2 - ∑ k ∈ Finset.range i, (collocProjCoeff ψ i k) ^ 2)

theorem collocNormFactor_def (ψ : ℕ → H) (i : ℕ) :
    collocNormFactor ψ i =
      √(‖ψ i‖ ^ 2 - ∑ k ∈ Finset.range i, (collocProjCoeff ψ i k) ^ 2) := by rfl

/-- Rank-adaptive lower-triangular coefficient `β_{i, j}` expressing `gramSchmidtNormed ℝ ψ i` as a
linear combination of `ψ 0, …, ψ i`, vanishing whenever `i < j` or `collocNormFactor ψ i = 0`. -/
def collocTriCoeff (ψ : ℕ → H) (i j : ℕ) : ℝ :=
  if i < j then 0
  else if collocNormFactor ψ i = 0 then 0
  else if i = j then (collocNormFactor ψ i)⁻¹
  else -(collocNormFactor ψ i)⁻¹ *
    ∑ k ∈ (Finset.Ico j i).attach, collocProjCoeff ψ i k.1 * collocTriCoeff ψ k.1 j
termination_by i
decreasing_by exact (Finset.mem_Ico.mp k.2).2

@[simp, grind =]
theorem collocTriCoeff_of_lt (ψ : ℕ → H) {i j : ℕ} (h : i < j) : collocTriCoeff ψ i j = 0 := by
  rw [collocTriCoeff]; exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

/-- At any non-pivot row `i` with `collocNormFactor ψ i = 0`, all triangular coefficients
`collocTriCoeff ψ i j` vanish. -/
@[simp, grind =]
theorem collocTriCoeff_eq_zero_of_normFactor_left {ψ : ℕ → H} {i : ℕ}
    (hi : collocNormFactor ψ i = 0) (j : ℕ) : collocTriCoeff ψ i j = 0 := by
  rw [collocTriCoeff]
  split_ifs <;> rfl

/-- Diagonal orthogonalization coefficient `(collocNormFactor ψ i)⁻¹` at any pivot index `i` with
`collocNormFactor ψ i ≠ 0`. -/
theorem collocTriCoeff_diag {ψ : ℕ → H} {i : ℕ} (hi : collocNormFactor ψ i ≠ 0) :
    collocTriCoeff ψ i i = (collocNormFactor ψ i)⁻¹ := by
  rw [collocTriCoeff]; simp [hi]

/-- Strictly lower-triangular recurrence for `collocTriCoeff ψ i j` when `j < i` and
`collocNormFactor ψ i ≠ 0`. -/
theorem collocTriCoeff_of_gt {ψ : ℕ → H} {i j : ℕ} (h : j < i) (hi : collocNormFactor ψ i ≠ 0) :
    collocTriCoeff ψ i j =
      -(collocNormFactor ψ i)⁻¹ *
        ∑ k ∈ Finset.Ico j i, collocProjCoeff ψ i k * collocTriCoeff ψ k j := by
  rw [collocTriCoeff]
  simp only [not_lt_of_gt h, ↓reduceIte, hi, ne_of_gt h]
  congr 1
  exact Finset.sum_attach (Finset.Ico j i) (fun k ↦ collocProjCoeff ψ i k * collocTriCoeff ψ k j)

/-- At any non-pivot column `j` with `collocNormFactor ψ j = 0`, all triangular coefficients
`collocTriCoeff ψ i j` vanish. -/
theorem collocTriCoeff_eq_zero_of_normFactor_right {ψ : ℕ → H} {j : ℕ}
    (hj : collocNormFactor ψ j = 0) (i : ℕ) : collocTriCoeff ψ i j = 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact collocTriCoeff_of_lt ψ hij
    · exact collocTriCoeff_eq_zero_of_normFactor_left hj i
    · by_cases hi : collocNormFactor ψ i = 0
      · exact collocTriCoeff_eq_zero_of_normFactor_left hi j
      · rw [collocTriCoeff_of_gt hji hi, Finset.sum_eq_zero fun k hk ↦ ?_, mul_zero]
        rw [ih k (Finset.mem_Ico.mp hk).2, mul_zero]

private lemma gramSchmidt_eq_sub_sum_collocProjCoeff (ψ : ℕ → H) (i : ℕ) :
    InnerProductSpace.gramSchmidt ℝ ψ i =
      ψ i - ∑ k ∈ Finset.range i,
        collocProjCoeff ψ i k • InnerProductSpace.gramSchmidtNormed ℝ ψ k := by
  have hsum := InnerProductSpace.gramSchmidt_sum_Iic_eq (𝕜 := ℝ) ψ i
  have hIic : insert i (Finset.Iio i) = Finset.Iic i := by ext k; simp [le_iff_eq_or_lt]
  rw [← hIic, Finset.sum_insert Finset.notMem_Iio_self] at hsum
  have hdiag :
      ⟪InnerProductSpace.gramSchmidtNormed ℝ ψ i, ψ i⟫_ℝ •
        InnerProductSpace.gramSchmidtNormed ℝ ψ i = InnerProductSpace.gramSchmidt ℝ ψ i := by
    by_cases h0 : InnerProductSpace.gramSchmidt ℝ ψ i = 0
    · simp [InnerProductSpace.gramSchmidtNormed, h0]
    · have hne := norm_ne_zero_iff.mpr h0
      rw [InnerProductSpace.inner_gramSchmidtNormed_eq_norm, InnerProductSpace.gramSchmidtNormed]
      simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hdiag, show Finset.Iio i = Finset.range i by ext k; simp] at hsum
  rw [show (∑ k ∈ Finset.range i, ⟪InnerProductSpace.gramSchmidtNormed ℝ ψ k, ψ i⟫_ℝ •
      InnerProductSpace.gramSchmidtNormed ℝ ψ k) = ∑ k ∈ Finset.range i,
      collocProjCoeff ψ i k • InnerProductSpace.gramSchmidtNormed ℝ ψ k from
    Finset.sum_congr rfl fun k _ ↦ by rw [collocProjCoeff, real_inner_comm]] at hsum
  exact eq_sub_of_add_eq hsum

private lemma norm_sum_orthonormal_sq {e : ℕ → H} (he : Orthonormal ℝ e) (s : Finset ℕ)
    (c : ℕ → ℝ) :
    ‖∑ k ∈ s, c k • e k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he.1 k]; simp [sq]
  · intro j _ hjk; rw [inner_smul_left, inner_smul_right, he.2 (Ne.symm hjk)]; simp
  · intro hk'; exact (hk' hk).elim

private lemma norm_sum_gramSchmidtNormed_sq (ψ : ℕ → H) (s : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ k ∈ s, InnerProductSpace.gramSchmidtNormed ℝ ψ k = 0 → c k = 0) :
    ‖∑ k ∈ s, c k • InnerProductSpace.gramSchmidtNormed ℝ ψ k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · by_cases hk0 : InnerProductSpace.gramSchmidtNormed ℝ ψ k = 0
    · simp [hk0, hc k hk hk0]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        InnerProductSpace.gramSchmidtNormed_unit_length' hk0]
      simp [sq]
  · intro j _ hjk
    rw [inner_smul_left, inner_smul_right]
    simp [InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ ψ (Ne.symm hjk)]
  · intro hk'; exact (hk' hk).elim

/-- For every sequence `ψ : ℕ → H`, `collocNormFactor ψ i` equals `‖gramSchmidt ℝ ψ i‖`. -/
theorem collocNormFactor_eq_norm_gramSchmidt (ψ : ℕ → H) (i : ℕ) :
    collocNormFactor ψ i = ‖InnerProductSpace.gramSchmidt ℝ ψ i‖ := by
  set g := InnerProductSpace.gramSchmidt ℝ ψ i
  set s := ∑ k ∈ Finset.range i,
    collocProjCoeff ψ i k • InnerProductSpace.gramSchmidtNormed ℝ ψ k
  have horth : ⟪g, s⟫_ℝ = 0 := by
    simp only [s, inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [InnerProductSpace.gramSchmidtNormed, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ ψ (ne_of_gt (Finset.mem_range.mp hk)),
      mul_zero, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g s horth
  have hgs : g + s = ψ i := by
    rw [show g = ψ i - s from gramSchmidt_eq_sub_sum_collocProjCoeff ψ i, sub_add_cancel]
  rw [hgs, ← sq, ← sq, ← sq] at hpyth
  have hs_sq : ‖s‖ ^ 2 = ∑ k ∈ Finset.range i, (collocProjCoeff ψ i k) ^ 2 :=
    norm_sum_gramSchmidtNormed_sq ψ (Finset.range i) (collocProjCoeff ψ i)
      fun k _ hk0 ↦ by simp [collocProjCoeff, hk0]
  rw [collocNormFactor, ← hs_sq, show ‖ψ i‖ ^ 2 - ‖s‖ ^ 2 = ‖g‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg g)]

/-- Unconditional Pythagorean identity
`collocNormFactor ψ i ^ 2 = ‖ψ i‖ ^ 2 - ∑ k < i, (collocProjCoeff ψ i k) ^ 2`, showing in
particular that the radicand of `collocNormFactor` is always nonnegative. -/
theorem collocNormFactor_sq_eq (ψ : ℕ → H) (i : ℕ) :
    collocNormFactor ψ i ^ 2 =
      ‖ψ i‖ ^ 2 - ∑ k ∈ Finset.range i, (collocProjCoeff ψ i k) ^ 2 := by
  have hnorm := collocNormFactor_eq_norm_gramSchmidt ψ i
  have hnonneg : 0 ≤ ‖ψ i‖ ^ 2 - ∑ k ∈ Finset.range i, (collocProjCoeff ψ i k) ^ 2 := by
    set g := InnerProductSpace.gramSchmidt ℝ ψ i
    set s := ∑ k ∈ Finset.range i,
      collocProjCoeff ψ i k • InnerProductSpace.gramSchmidtNormed ℝ ψ k
    have horth : ⟪g, s⟫_ℝ = 0 := by
      simp only [s, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [InnerProductSpace.gramSchmidtNormed, inner_smul_right,
        InnerProductSpace.gramSchmidt_orthogonal ℝ ψ (ne_of_gt (Finset.mem_range.mp hk)),
        mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g s horth
    have hgs : g + s = ψ i := by
      rw [show g = ψ i - s from gramSchmidt_eq_sub_sum_collocProjCoeff ψ i, sub_add_cancel]
    have hs_sq : ‖s‖ ^ 2 = ∑ k ∈ Finset.range i, (collocProjCoeff ψ i k) ^ 2 :=
      norm_sum_gramSchmidtNormed_sq ψ (Finset.range i) (collocProjCoeff ψ i)
        fun k _ hk0 ↦ by simp [collocProjCoeff, hk0]
    rw [hgs, ← sq, ← sq, ← sq, hs_sq] at hpyth
    linarith [sq_nonneg ‖g‖]
  rw [collocNormFactor, Real.sq_sqrt hnonneg]

/-- For any linearly independent sequence `ψ : ℕ → H`, `collocNormFactor ψ i` is strictly
positive. -/
theorem collocNormFactor_pos {ψ : ℕ → H} (hψ : LinearIndependent ℝ ψ) (i : ℕ) :
    0 < collocNormFactor ψ i := by
  rw [collocNormFactor_eq_norm_gramSchmidt ψ i]
  exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hψ)

/-- Explicit rank-adaptive lower-triangular expansion of `gramSchmidtNormed ℝ ψ i` in terms of
`ψ 0, …, ψ i` for an arbitrary sequence `ψ : ℕ → H`. -/
theorem gramSchmidtNormed_eq_sum_collocTriCoeff (ψ : ℕ → H) (i : ℕ) :
    InnerProductSpace.gramSchmidtNormed ℝ ψ i =
      ∑ j ∈ Finset.range (i + 1), collocTriCoeff ψ i j • ψ j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : collocNormFactor ψ i = 0
    · have hg0 : InnerProductSpace.gramSchmidt ℝ ψ i = 0 :=
        norm_eq_zero.mp ((collocNormFactor_eq_norm_gramSchmidt ψ i).symm.trans hi)
      rw [InnerProductSpace.gramSchmidtNormed, hg0, smul_zero, eq_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [collocTriCoeff_eq_zero_of_normFactor_left hi j, zero_smul]
    · have hsub :
          ∑ k ∈ Finset.range i,
              collocProjCoeff ψ i k • InnerProductSpace.gramSchmidtNormed ℝ ψ k =
            ∑ j ∈ Finset.range i,
              (∑ k ∈ Finset.Ico j i, collocProjCoeff ψ i k * collocTriCoeff ψ k j) • ψ j := by
        have h1 :
            ∑ k ∈ Finset.range i,
                collocProjCoeff ψ i k • InnerProductSpace.gramSchmidtNormed ℝ ψ k =
              ∑ k ∈ Finset.range i, ∑ j ∈ Finset.range i,
                if j ≤ k then (collocProjCoeff ψ i k * collocTriCoeff ψ k j) • ψ j else 0 :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hki : k < i := Finset.mem_range.mp hk
            rw [ih k hki, Finset.smul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr
              (by ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega)
              fun j _ ↦ smul_smul _ _ _
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul, ← Finset.sum_filter]
        exact Finset.sum_congr
          (by ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega)
          fun _ _ ↦ rfl
      rw [InnerProductSpace.gramSchmidtNormed, ← collocNormFactor_eq_norm_gramSchmidt ψ i,
        gramSchmidt_eq_sub_sum_collocProjCoeff ψ i, hsub]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [smul_sub, Finset.smul_sum, Finset.sum_range_succ, collocTriCoeff_diag hi, sub_eq_add_neg,
        add_comm, ← Finset.sum_neg_distrib]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by
        rw [collocTriCoeff_of_gt (Finset.mem_range.mp hj) hi, smul_smul, neg_mul, neg_smul])

end TriangularGramSchmidt

/-! ### Collocation Orthonormal Basis and Completeness -/

section CollocBasis

variable {Ω H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- Orthonormalized collocation basis `gramSchmidtNormed ℝ (collocAtom L pts)` in `H₁`. -/
def collocBasis (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) : ℕ → H₁ :=
  InnerProductSpace.gramSchmidtNormed ℝ (collocAtom L pts)

theorem collocBasis_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) :
    collocBasis L pts = InnerProductSpace.gramSchmidtNormed ℝ (collocAtom L pts) := by rfl

/-- Characterization of vanishing Gram–Schmidt collocation vectors: `collocBasis L pts i = 0` iff
`collocNormFactor (collocAtom L pts) i = 0`. -/
theorem collocBasis_eq_zero_iff (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (i : ℕ) :
    collocBasis L pts i = 0 ↔ collocNormFactor (collocAtom L pts) i = 0 := by
  rw [collocBasis, InnerProductSpace.gramSchmidtNormed,
    collocNormFactor_eq_norm_gramSchmidt (collocAtom L pts) i]
  simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_zero, inv_eq_zero, norm_eq_zero, or_self]

/-- When the collocation atoms are linearly independent, `collocBasis L pts` is orthonormal. -/
theorem orthonormal_collocBasis {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω}
    (hli : LinearIndependent ℝ (collocAtom L pts)) : Orthonormal ℝ (collocBasis L pts) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal hli

/-- Unconditional inner-product expansion `⟪u, collocBasis L pts i⟫_ℝ` via `collocTriCoeff` and
point evaluations `(L u) (pts k)`. -/
theorem inner_collocBasis_eq_sum_collocTriCoeff (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω)
    (u : H₁) (i : ℕ) :
    ⟪u, collocBasis L pts i⟫_ℝ =
      ∑ k ∈ Finset.range (i + 1), collocTriCoeff (collocAtom L pts) i k * (L u) (pts k) := by
  rw [collocBasis, gramSchmidtNormed_eq_sum_collocTriCoeff (collocAtom L pts) i, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, inner_collocAtom_right]

section TopologicalCompleteness

variable [TopologicalSpace Ω]

/-- If `L : H₁ →L[ℝ] H₂` is injective, `pts : ℕ → Ω` has dense range, and every element of `H₂` is
continuous on `Ω`, then the span of the collocation atoms has trivial orthogonal complement. -/
theorem orthogonal_span_collocAtom_eq_bot {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω}
    (hL : Function.Injective L) (hpts : DenseRange pts)
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ)) :
    (Submodule.span ℝ (Set.range (collocAtom L pts)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_
  have hzero_pts : ∀ i : ℕ, (L u) (pts i) = (0 : H₂) (pts i) := fun i ↦ by
    have h0 := (Submodule.mem_orthogonal _ u).mp hu (collocAtom L pts i)
      (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_collocAtom_left] at h0; simpa using h0
  have hfun : (⇑(L u) : Ω → ℝ) = ⇑(0 : H₂) :=
    hpts.equalizer (hcont (L u)) (hcont 0) (funext hzero_pts)
  exact hL (by rw [map_zero]; exact RKHS.ext fun x ↦ congrFun hfun x)

/-- Under the completeness hypotheses, the span of `collocBasis L pts` also has trivial orthogonal
complement. -/
theorem orthogonal_span_collocBasis_eq_bot {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω}
    (hL : Function.Injective L) (hpts : DenseRange pts)
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ)) :
    (Submodule.span ℝ (Set.range (collocBasis L pts)))ᗮ = ⊥ := by
  rw [collocBasis, InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt]
  exact orthogonal_span_collocAtom_eq_bot hL hpts hcont

/-- The orthonormal Hilbert basis of `H₁` obtained by Gram–Schmidt orthonormalization of linearly
independent `collocAtom L pts`. -/
def collocHilbertBasis (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω)
    (hL : Function.Injective L) (hpts : DenseRange pts)
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hli : LinearIndependent ℝ (collocAtom L pts)) : HilbertBasis ℕ ℝ H₁ :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_collocBasis hli)
    (orthogonal_span_collocBasis_eq_bot hL hpts hcont)

theorem collocHilbertBasis_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω)
    (hL : Function.Injective L) (hpts : DenseRange pts)
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hli : LinearIndependent ℝ (collocAtom L pts)) :
    collocHilbertBasis L pts hL hpts hcont hli =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_collocBasis hli)
        (orthogonal_span_collocBasis_eq_bot hL hpts hcont) := by rfl

@[simp, grind =]
theorem coe_collocHilbertBasis (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω)
    (hL : Function.Injective L) (hpts : DenseRange pts)
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hli : LinearIndependent ℝ (collocAtom L pts)) :
    ⇑(collocHilbertBasis L pts hL hpts hcont hli) = collocBasis L pts :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end TopologicalCompleteness

end CollocBasis

/-! ### Exact Series Representation, Truncation, Uniform Convergence, and Tail Decay -/

section CollocTruncDef

variable {Ω H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- The `n`-th partial sum of the exact collocation series for `(L u) x = M x (u x)`. -/
def collocTrunc (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (u : H₁) (n : ℕ) : H₁ :=
  ∑ i ∈ Finset.range n,
    (∑ k ∈ Finset.range (i + 1),
      collocTriCoeff (collocAtom L pts) i k * M (pts k) (u (pts k))) • collocBasis L pts i

theorem collocTrunc_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (u : H₁) (n : ℕ) :
    collocTrunc L pts M u n =
      ∑ i ∈ Finset.range n,
        (∑ k ∈ Finset.range (i + 1),
          collocTriCoeff (collocAtom L pts) i k * M (pts k) (u (pts k))) •
            collocBasis L pts i := by rfl

@[simp, grind =]
theorem collocTrunc_zero (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (u : H₁) :
    collocTrunc L pts M u 0 = 0 := by simp [collocTrunc]

/-- One-step recurrence adding the rank-adaptive Gram--Schmidt term `n` to `collocTrunc`. -/
theorem collocTrunc_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (u : H₁) (n : ℕ) :
    collocTrunc L pts M u (n + 1) = collocTrunc L pts M u n +
      (∑ k ∈ Finset.range (n + 1),
        collocTriCoeff (collocAtom L pts) n k * M (pts k) (u (pts k))) • collocBasis L pts n :=
  Finset.sum_range_succ _ n

/-- Unconditional one-step Pythagorean remainder identity for `collocTrunc`, requiring no linear
independence of `collocAtom L pts`. -/
theorem norm_sq_sub_collocTrunc_succ {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {M : Ω → ℝ → ℝ} {u : H₁}
    (hu : ∀ x : Ω, (L u) x = M x (u x)) (n : ℕ) :
    ‖u - collocTrunc L pts M u (n + 1)‖ ^ 2 +
        (∑ k ∈ Finset.range (n + 1),
          collocTriCoeff (collocAtom L pts) n k * M (pts k) (u (pts k))) ^ 2 =
      ‖u - collocTrunc L pts M u n‖ ^ 2 := by
  set A : ℕ → ℝ := fun i ↦
    ∑ k ∈ Finset.range (i + 1), collocTriCoeff (collocAtom L pts) i k * M (pts k) (u (pts k))
  have hA_inner : ∀ i : ℕ, A i = ⟪u, collocBasis L pts i⟫_ℝ := fun i ↦ by
    rw [inner_collocBasis_eq_sum_collocTriCoeff L pts u i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hu (pts k)]
  by_cases hn0 : collocBasis L pts n = 0
  · have hAn : A n = 0 := by rw [hA_inner n, hn0, inner_zero_right]
    rw [collocTrunc_succ, show (∑ k ∈ Finset.range (n + 1),
        collocTriCoeff (collocAtom L pts) n k * M (pts k) (u (pts k))) = A n from rfl,
      hAn, zero_smul, add_zero, zero_pow two_ne_zero, add_zero]
  · have hunit : ‖collocBasis L pts n‖ = 1 :=
      InnerProductSpace.gramSchmidtNormed_unit_length' hn0
    have horth : ⟪u - collocTrunc L pts M u (n + 1), A n • collocBasis L pts n⟫_ℝ = 0 := by
      rw [collocTrunc_def, inner_sub_left, inner_smul_right, inner_smul_right, sum_inner,
        Finset.sum_eq_single n]
      · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one,
          ← hA_inner n, sub_self]
      · intro i _ hin
        rw [inner_smul_left, collocBasis, InnerProductSpace.gramSchmidtNormed,
          InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
          InnerProductSpace.gramSchmidt_orthogonal ℝ (collocAtom L pts) hin,
          mul_zero, mul_zero, mul_zero]
      · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (u - collocTrunc L pts M u (n + 1)) (A n • collocBasis L pts n) horth
    have hadd : u - collocTrunc L pts M u (n + 1) + A n • collocBasis L pts n =
        u - collocTrunc L pts M u n := by
      rw [collocTrunc_succ, show (∑ k ∈ Finset.range (n + 1),
          collocTriCoeff (collocAtom L pts) n k * M (pts k) (u (pts k))) = A n from rfl]
      abel
    have hterm : ‖A n • collocBasis L pts n‖ ^ 2 = (A n) ^ 2 := by
      rw [norm_smul, hunit, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hadd, ← sq, ← sq, ← sq, hterm] at hpyth
    exact hpyth.symm

end CollocTruncDef

section ExactSeries

variable {Ω H₁ H₂ : Type*} [TopologicalSpace Ω]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]
variable {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {M : Ω → ℝ → ℝ} {u : H₁}
variable (hL : Function.Injective L) (hpts : DenseRange pts)
variable (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
variable (hu : ∀ x : Ω, (L u) x = M x (u x))
include hL hpts hcont hu

/-- **Rank-adaptive exact collocation series representation**: for any injective `L`, dense `pts`,
and continuous-valued `H₂` (with no linear-independence assumption on `collocAtom L pts`), any
solution `u : H₁` of `(L u) x = M x (u x)` expands unconditionally in `H₁` along
`collocBasis L pts`. -/
theorem hasSum_colloc_series :
    HasSum (fun i ↦
      (∑ k ∈ Finset.range (i + 1),
        collocTriCoeff (collocAtom L pts) i k * M (pts k) (u (pts k))) •
        collocBasis L pts i) u := by
  let S : Set ℕ := { i | collocBasis L pts i ≠ 0 }
  have hv_ortho : Orthonormal ℝ (fun s : S ↦ collocBasis L pts s.1) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal' (collocAtom L pts)
  have hspan : Submodule.span ℝ (Set.range (fun s : S ↦ collocBasis L pts s.1)) =
      Submodule.span ℝ (Set.range (collocBasis L pts)) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : collocBasis L pts i = 0
      · simpa only [SetLike.mem_coe, hi] using Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  let bS : HilbertBasis S ℝ H₁ := HilbertBasis.mkOfOrthogonalEqBot hv_ortho
    (by rw [hspan]; exact orthogonal_span_collocBasis_eq_bot hL hpts hcont)
  have hbS : ∀ s : S, bS s = collocBasis L pts s.1 :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho _)
  set term : ℕ → H₁ := fun i ↦
    (∑ k ∈ Finset.range (i + 1),
      collocTriCoeff (collocAtom L pts) i k * M (pts k) (u (pts k))) • collocBasis L pts i
  have hsupp : Function.support term ⊆ S := fun i hi hnotin ↦ by
    have hzero : collocBasis L pts i = 0 := by simpa [S] using hnotin
    exact hi (by simp [term, hzero])
  refine (hasSum_subtype_iff_of_support_subset hsupp).mp ?_
  convert bS.hasSum_repr u using 1
  funext s
  rw [bS.repr_apply_apply, hbS s, real_inner_comm,
    inner_collocBasis_eq_sum_collocTriCoeff L pts u s.1]
  exact congrArg (· • collocBasis L pts s.1)
    (Finset.sum_congr rfl fun k _ ↦ by rw [hu (pts k)])

/-- The truncated collocation sums `collocTrunc L pts M u n` converge to `u` in `H₁`-norm without
requiring linear independence of `collocAtom L pts`. -/
theorem tendsto_collocTrunc : Tendsto (collocTrunc L pts M u) atTop (𝓝 u) :=
  (hasSum_colloc_series hL hpts hcont hu).tendsto_sum_nat

/-- Under a uniform bound on `‖RKHS.kerFun H₁ x‖`, the truncated collocation approximations
converge uniformly on `Ω` to `u`. -/
theorem tendstoUniformly_collocTrunc (hC : ∃ C : ℝ, ∀ x : Ω, ‖RKHS.kerFun H₁ x‖ ≤ C) :
    TendstoUniformly (fun n ↦ ⇑(collocTrunc L pts M u n)) (⇑u) atTop :=
  let ⟨_, hbound⟩ := hC
  RKHS.tendstoUniformly_of_norm_kerFun_le hbound (tendsto_collocTrunc hL hpts hcont hu)

/-- On a compact domain `Ω` with continuous kernel map `RKHS.kerFun H₁`, the truncated collocation
approximations converge uniformly on `Ω` to `u`. -/
theorem tendstoUniformly_collocTrunc_of_compactSpace [CompactSpace Ω]
    (hker : Continuous (RKHS.kerFun H₁)) :
    TendstoUniformly (fun n ↦ ⇑(collocTrunc L pts M u n)) (⇑u) atTop := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
  exact tendstoUniformly_collocTrunc hL hpts hcont hu ⟨C, fun x ↦ hC x (Set.mem_univ x)⟩

/-- Unconditional `HasSum` Parseval tail identity for `u - collocTrunc L pts M u n`. -/
theorem hasSum_sq_colloc_series_tail (n : ℕ) :
    HasSum (fun i : ℕ ↦
      (∑ k ∈ Finset.range (i + n + 1),
        collocTriCoeff (collocAtom L pts) (i + n) k * M (pts k) (u (pts k))) ^ 2)
      (‖u - collocTrunc L pts M u n‖ ^ 2) := by
  set A : ℕ → ℝ := fun j ↦
    ∑ k ∈ Finset.range (j + 1), collocTriCoeff (collocAtom L pts) j k * M (pts k) (u (pts k))
  have htel : ∀ m : ℕ, ∑ i ∈ Finset.range m, (A (i + n)) ^ 2 =
      ‖u - collocTrunc L pts M u n‖ ^ 2 - ‖u - collocTrunc L pts M u (n + m)‖ ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show n + (m + 1) = (n + m) + 1 by omega]
      have hstep := norm_sq_sub_collocTrunc_succ (pts := pts) hu (n + m)
      have hAm : (∑ k ∈ Finset.range (n + m + 1),
          collocTriCoeff (collocAtom L pts) (n + m) k * M (pts k) (u (pts k))) = A (m + n) := by
        simp only [A, add_comm m n]
      rw [hAm] at hstep; linarith
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ sq_nonneg (A (i + n))) _).mpr ?_
  simp_rw [htel]
  have hshift : Tendsto (fun m ↦ collocTrunc L pts M u (n + m)) atTop (𝓝 u) := by
    simpa only [Function.comp_def, id_eq, add_comm _ n] using
      (tendsto_collocTrunc hL hpts hcont hu).comp ((tendsto_add_atTop_iff_nat n).mpr tendsto_id)
  have hrem : Tendsto (fun m ↦ ‖u - collocTrunc L pts M u (n + m)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := u)).sub hshift).norm.pow 2)
  simpa using (tendsto_const_nhds (x := ‖u - collocTrunc L pts M u n‖ ^ 2)).sub hrem

/-- Unconditional Parseval tail formula for `‖u - collocTrunc L pts M u n‖ ^ 2`. -/
theorem norm_sq_sub_collocTrunc_eq_tsum (n : ℕ) :
    ‖u - collocTrunc L pts M u n‖ ^ 2 =
      ∑' i : ℕ,
        (∑ k ∈ Finset.range (i + n + 1),
          collocTriCoeff (collocAtom L pts) (i + n) k * M (pts k) (u (pts k))) ^ 2 :=
  (hasSum_sq_colloc_series_tail hL hpts hcont hu n).tsum_eq.symm

end ExactSeries

section TailError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Remainder `u - ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ • b i` after truncating the Hilbert-basis
expansion of `u` at index `n`. -/
def collocTailError (b : HilbertBasis ℕ ℝ H) (u : H) (n : ℕ) : H :=
  u - ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ • b i

theorem collocTailError_def (b : HilbertBasis ℕ ℝ H) (u : H) (n : ℕ) :
    collocTailError b u n = u - ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ • b i := by rfl

@[simp, grind =]
theorem collocTailError_zero (b : HilbertBasis ℕ ℝ H) (u : H) : collocTailError b u 0 = u := by
  simp [collocTailError]

/-- One-step recurrence removing the `n`-th orthonormal basis component from `collocTailError`. -/
theorem collocTailError_succ (b : HilbertBasis ℕ ℝ H) (u : H) (n : ℕ) :
    collocTailError b u (n + 1) = collocTailError b u n - ⟪b n, u⟫_ℝ • b n := by
  rw [collocTailError, collocTailError, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- Parseval identity `‖collocTailError b u n‖ ^ 2 = ∑' i, ⟪b (i + n), u⟫_ℝ ^ 2`. -/
theorem norm_sq_collocTailError_eq_tsum (b : HilbertBasis ℕ ℝ H) (u : H) (n : ℕ) :
    ‖collocTailError b u n‖ ^ 2 = ∑' i : ℕ, ⟪b (i + n), u⟫_ℝ ^ 2 := by
  have hparseval : HasSum (fun i : ℕ ↦ ⟪b i, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
    simpa only [real_inner_comm u (b _), sq, real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner u u
  set s := ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ • b i
  have horth : ⟪collocTailError b u n, s⟫_ℝ = 0 := by
    simp only [s, collocTailError, inner_sum, inner_sub_left, inner_smul_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hinner : ⟪∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ • b i, b k⟫_ℝ = ⟪b k, u⟫_ℝ := by
      rw [sum_inner, Finset.sum_eq_single k]
      · rw [inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k]; simp
      · intro i _ hik; rw [inner_smul_left, b.orthonormal.2 hik]; simp
      · intro hk'; exact (hk' hk).elim
    rw [hinner, real_inner_comm u (b k), sub_self, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (collocTailError b u n) s horth
  have hadd : collocTailError b u n + s = u := sub_add_cancel u s
  have hs_sq : ‖s‖ ^ 2 = ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ ^ 2 :=
    norm_sum_orthonormal_sq b.orthonormal (Finset.range n) (fun i ↦ ⟪b i, u⟫_ℝ)
  rw [hadd, ← sq, ← sq, ← sq, hs_sq] at hpyth
  have hshift := (hasSum_nat_add_iff' (f := fun i : ℕ ↦ ⟪b i, u⟫_ℝ ^ 2) n).mpr hparseval
  rw [show ‖collocTailError b u n‖ ^ 2 = ‖u‖ ^ 2 - ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ ^ 2 by linarith,
    hshift.tsum_eq]

/-- Monotone one-step remainder decay `‖collocTailError b u (n + 1)‖ ≤ ‖collocTailError b u n‖`. -/
theorem norm_collocTailError_succ_le (b : HilbertBasis ℕ ℝ H) (u : H) (n : ℕ) :
    ‖collocTailError b u (n + 1)‖ ≤ ‖collocTailError b u n‖ := by
  have horth : ⟪collocTailError b u (n + 1), ⟪b n, u⟫_ℝ • b n⟫_ℝ = 0 := by
    rw [collocTailError, inner_sub_left, inner_smul_right, inner_smul_right, sum_inner,
      Finset.sum_eq_single n]
    · rw [inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 n]; simp [real_inner_comm]
    · intro i _ hin; rw [inner_smul_left, b.orthonormal.2 hin]; simp
    · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (collocTailError b u (n + 1)) (⟪b n, u⟫_ℝ • b n) horth
  have hadd : collocTailError b u (n + 1) + ⟪b n, u⟫_ℝ • b n = collocTailError b u n := by
    rw [collocTailError_succ, sub_add_cancel]
  rw [hadd, ← sq, ← sq, ← sq] at hpyth
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖⟪b n, u⟫_ℝ • b n‖])

/-- The truncation remainder norms `n ↦ ‖collocTailError b u n‖` are monotonically decreasing. -/
theorem antitone_norm_collocTailError (b : HilbertBasis ℕ ℝ H) (u : H) :
    Antitone (fun n ↦ ‖collocTailError b u n‖) :=
  antitone_nat_of_succ_le (norm_collocTailError_succ_le b u)

/-- The truncation remainder norms converge to `0` as `n → ∞`. -/
theorem tendsto_norm_collocTailError (b : HilbertBasis ℕ ℝ H) (u : H) :
    Tendsto (fun n ↦ ‖collocTailError b u n‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ⟪b i, u⟫_ℝ • b i) atTop (𝓝 u) := by
    simpa only [b.repr_apply_apply] using (b.hasSum_repr u).tendsto_sum_nat
  have hsub : Tendsto (collocTailError b u) atTop (𝓝 (u - u)) := tendsto_const_nhds.sub hsum
  simpa only [sub_self, norm_zero] using hsub.norm

end TailError

/-! ### Diagonal Evaluation Continuity and Pointwise-Only Unboundedness Counterexample -/

section DiagonalContinuity

variable {Ω H₁ : Type*} [TopologicalSpace Ω]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]

/-- **Diagonal evaluation continuity**: if `RKHS.kerFun H₁` is continuous, `w → w_lim` in `H₁`,
and `x → x_lim` in `Ω`, then `w n (x n) → w_lim x_lim`. -/
theorem tendsto_apply_comp_of_tendsto_norm {ι : Type*} {l : Filter ι}
    {w : ι → H₁} {w_lim : H₁} {x : ι → Ω} {x_lim : Ω}
    (hker : Continuous (RKHS.kerFun H₁))
    (hw : Tendsto w l (𝓝 w_lim)) (hx : Tendsto x l (𝓝 x_lim)) :
    Tendsto (fun n ↦ w n (x n)) l (𝓝 (w_lim x_lim)) := by
  have heval : Continuous (fun p : Ω ↦ RKHS.eval H₁ p) :=
    (RKHS.continuous_eval_iff_continuous_kerFun H₁).mpr hker
  simpa only [Function.comp_def, RKHS.eval_apply] using
    isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
      ((heval.continuousAt.tendsto.comp hx).prodMk_nhds hw)

/-- Composition of diagonal RKHS evaluation with a jointly continuous `M : Ω × ℝ → ℝ`. -/
theorem tendsto_comp_apply_of_tendsto_norm {ι : Type*} {l : Filter ι}
    {w : ι → H₁} {w_lim : H₁} {x : ι → Ω} {x_lim : Ω} {M : Ω × ℝ → ℝ}
    (hker : Continuous (RKHS.kerFun H₁)) (hM : Continuous M)
    (hw : Tendsto w l (𝓝 w_lim)) (hx : Tendsto x l (𝓝 x_lim)) :
    Tendsto (fun n ↦ M (x n, w n (x n))) l (𝓝 (M (x_lim, w_lim x_lim))) :=
  hM.continuousAt.tendsto.comp (hx.prodMk_nhds (tendsto_apply_comp_of_tendsto_norm hker hw hx))

/-- Predecessor-shifted diagonal evaluation continuity `M (x n, w (n - 1) (x n))` along `atTop`. -/
theorem tendsto_comp_apply_pred_of_tendsto_norm
    {w : ℕ → H₁} {w_lim : H₁} {x : ℕ → Ω} {x_lim : Ω} {M : Ω × ℝ → ℝ}
    (hker : Continuous (RKHS.kerFun H₁)) (hM : Continuous M)
    (hw : Tendsto w atTop (𝓝 w_lim)) (hx : Tendsto x atTop (𝓝 x_lim)) :
    Tendsto (fun n : ℕ ↦ M (x n, w (n - 1) (x n))) atTop (𝓝 (M (x_lim, w_lim x_lim))) :=
  tendsto_comp_apply_of_tendsto_norm hker hM (hw.comp (tendsto_sub_atTop_nat 1)) hx

end DiagonalContinuity

section PointwiseCounterexample

/-- Diagonal unit kernel `K(i, j) = δ_{i j} · id_ℝ` on `ℕ`, generating `ℓ²(ℕ, ℝ)` as an RKHS. -/
def diagUnitKernel : Matrix ℕ ℕ (ℝ →L[ℝ] ℝ) := Matrix.diagonal fun _ ↦ 1

theorem diagUnitKernel_def : diagUnitKernel = Matrix.diagonal fun _ ↦ (1 : ℝ →L[ℝ] ℝ) := by rfl

/-- The diagonal unit kernel `diagUnitKernel` is positive semidefinite. -/
theorem posSemidef_diagUnitKernel : diagUnitKernel.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext i j
    by_cases hij : i = j <;> simp [diagUnitKernel, hij, eq_comm]
  · simp only [RCLike.re_to_real]
    refine Finsupp.sum_nonneg fun x _ ↦ ?_
    rw [Finsupp.sum_eq_single x]
    · simp only [diagUnitKernel, Matrix.diagonal_apply_eq, one_apply_eq_self,
        real_inner_self_eq_norm_sq]; exact sq_nonneg _
    · intro y _ hyx; simp [diagUnitKernel, Matrix.diagonal_apply_ne _ hyx]
    · intro _; simp

/-- `Fact` instance witnessing that `diagUnitKernel` is positive semidefinite. -/
instance instFactPosSemidefDiagUnitKernel : Fact diagUnitKernel.PosSemidef :=
  ⟨posSemidef_diagUnitKernel⟩

/-- **Pointwise convergence does not imply norm boundedness in an RKHS**: on the nontrivial RKHS
`H := RKHS.OfKernel diagUnitKernel`, there exists `w : ℕ → H` converging pointwise to `0` at every
`k : ℕ` while `‖w n‖` is unbounded. -/
theorem exists_tendsto_pointwise_unbounded_norm :
    let H := RKHS.OfKernel diagUnitKernel
    Nontrivial H ∧ Continuous (RKHS.kerFun H) ∧
      ∃ w : ℕ → H,
        (∀ k : ℕ, Tendsto (fun n ↦ w n k) atTop (𝓝 0)) ∧
        (∀ B : ℝ, ∃ n : ℕ, B < ‖w n‖) := by
  intro H
  have hker_apply : ∀ n k : ℕ, RKHS.scalarKer H n k = if k = n then 1 else 0 := fun n k ↦ by
    rw [RKHS.scalarKer_apply, RKHS.OfKernel.kernel_ofKernel]
    by_cases hkn : k = n <;> simp [diagUnitKernel, hkn]
  have hker_norm : ∀ n : ℕ, ‖RKHS.scalarKer H n‖ = 1 := fun n ↦ by
    have hsq : ‖RKHS.scalarKer H n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, RKHS.inner_scalarKer_left, hker_apply]; simp
    nlinarith [norm_nonneg (RKHS.scalarKer H n)]
  have hne0 : RKHS.scalarKer H 0 ≠ 0 := fun h0 ↦ by have := hker_norm 0; simp [h0] at this
  refine ⟨⟨⟨RKHS.scalarKer H 0, 0, hne0⟩⟩, continuous_of_discreteTopology,
    fun n ↦ ((n : ℝ) + 1) • RKHS.scalarKer H n, fun k ↦ ?_, fun B ↦ ?_⟩
  · refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ ?_
    have hkn : k ≠ n := by omega
    simp [RKHS.coe_smul, hker_apply, hkn]
  · refine ⟨⌈max B 0⌉₊, ?_⟩
    rw [norm_smul, hker_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [(le_max_left B 0).trans (Nat.le_ceil (max B 0))]

end PointwiseCounterexample

/-! ### Iterative Nonlinear Collocation Scheme and Convergence Theorem -/

section IterativeScheme

variable {Ω H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- The `n`-th nonlinear collocation iterate generated from initial guess `w₀ : H₁`, operator
`L : H₁ →L[ℝ] H₂`, collocation points `pts : ℕ → Ω`, and nonlinearity `M : Ω → ℝ → ℝ`. -/
def iterApprox (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) : ℕ → H₁
  | 0 => 0
  | n + 1 =>
    iterApprox L pts M w₀ n +
      (∑ k ∈ (Finset.range (n + 1)).attach,
        collocTriCoeff (collocAtom L pts) n k.1 *
          M (pts k.1) ((if k.1 = 0 then w₀ else iterApprox L pts M w₀ k.1) (pts k.1))) •
        collocBasis L pts n
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Finset.mem_range.mp k.2

/-- Seed iterate fed into `M` at collocation index `k`: `w₀` at `k = 0`, and `iterApprox` for
`k ≥ 1`. -/
def iterSeed (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (k : ℕ) : H₁ :=
  if k = 0 then w₀ else iterApprox L pts M w₀ k

theorem iterSeed_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (k : ℕ) :
    iterSeed L pts M w₀ k = if k = 0 then w₀ else iterApprox L pts M w₀ k := by rfl

@[simp, grind =]
theorem iterSeed_zero (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) :
    iterSeed L pts M w₀ 0 = w₀ := by simp [iterSeed]

@[simp, grind =]
theorem iterSeed_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (k : ℕ) :
    iterSeed L pts M w₀ (k + 1) = iterApprox L pts M w₀ (k + 1) := by simp [iterSeed]

/-- The `i`-th iterative collocation expansion coefficient along `collocBasis L pts i`. -/
def iterCoeff (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1),
    collocTriCoeff (collocAtom L pts) i k * M (pts k) (iterSeed L pts M w₀ k (pts k))

theorem iterCoeff_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (i : ℕ) :
    iterCoeff L pts M w₀ i =
      ∑ k ∈ Finset.range (i + 1),
        collocTriCoeff (collocAtom L pts) i k * M (pts k) (iterSeed L pts M w₀ k (pts k)) := by rfl

@[simp, grind =]
theorem iterApprox_zero (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) :
    iterApprox L pts M w₀ 0 = 0 := by rw [iterApprox]

/-- Step recurrence `iterApprox (n + 1) = iterApprox n + iterCoeff n • collocBasis n`. -/
theorem iterApprox_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (n : ℕ) :
    iterApprox L pts M w₀ (n + 1) =
      iterApprox L pts M w₀ n + iterCoeff L pts M w₀ n • collocBasis L pts n := by
  rw [iterApprox, iterCoeff]
  congr 2
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k ↦ collocTriCoeff (collocAtom L pts) n k * M (pts k) (iterSeed L pts M w₀ k (pts k)))

/-- Explicit partial-sum representation `iterApprox n = ∑ i < n, iterCoeff i • collocBasis i`. -/
theorem iterApprox_eq_sum (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) (n : ℕ) :
    iterApprox L pts M w₀ n =
      ∑ i ∈ Finset.range n, iterCoeff L pts M w₀ i • collocBasis L pts i := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterApprox_succ, ih, Finset.sum_range_succ]

/-- At any non-pivot index `i` with `collocNormFactor (collocAtom L pts) i = 0`, the iterative
coefficient `iterCoeff L pts M w₀ i` vanishes. -/
theorem iterCoeff_eq_zero_of_normFactor_eq_zero {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω}
    (M : Ω → ℝ → ℝ) (w₀ : H₁) {i : ℕ} (hi : collocNormFactor (collocAtom L pts) i = 0) :
    iterCoeff L pts M w₀ i = 0 := by
  rw [iterCoeff_def]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [collocTriCoeff_eq_zero_of_normFactor_left hi k, zero_mul]

/-- Unconditional Parseval identity for the `n`-th iterate: `‖iterApprox L pts M w₀ n‖ ^ 2` equals
the partial sum of squared iterative coefficients without requiring linear independence. -/
theorem norm_sq_iterApprox_eq_sum (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁)
    (n : ℕ) :
    ‖iterApprox L pts M w₀ n‖ ^ 2 = ∑ i ∈ Finset.range n, (iterCoeff L pts M w₀ i) ^ 2 := by
  rw [iterApprox_eq_sum]
  exact norm_sum_gramSchmidtNormed_sq (collocAtom L pts) (Finset.range n)
    (iterCoeff L pts M w₀) fun k _ hk0 ↦
      iterCoeff_eq_zero_of_normFactor_eq_zero M w₀ ((collocBasis_eq_zero_iff L pts k).mp hk0)

/-- Unconditional Pythagorean squared-norm recurrence for `iterApprox`. -/
theorem norm_sq_iterApprox_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁)
    (n : ℕ) :
    ‖iterApprox L pts M w₀ (n + 1)‖ ^ 2 =
      ‖iterApprox L pts M w₀ n‖ ^ 2 + (iterCoeff L pts M w₀ n) ^ 2 := by
  rw [norm_sq_iterApprox_eq_sum, norm_sq_iterApprox_eq_sum, Finset.sum_range_succ]

/-- The iterate norms `n ↦ ‖iterApprox L pts M w₀ n‖` are unconditionally monotonically
nondecreasing. -/
theorem monotone_norm_iterApprox (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (M : Ω → ℝ → ℝ) (w₀ : H₁) :
    Monotone (fun n ↦ ‖iterApprox L pts M w₀ n‖) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hsq : ‖iterApprox L pts M w₀ n‖ ^ 2 ≤ ‖iterApprox L pts M w₀ (n + 1)‖ ^ 2 := by
    rw [norm_sq_iterApprox_succ L pts M w₀ n]; linarith [sq_nonneg (iterCoeff L pts M w₀ n)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end IterativeScheme

section DenseSubsequence

/-- On any first-countable `T₁` space (in particular any metric space) without isolated points,
every dense sequence `pts : ℕ → Ω` admits a strictly increasing subsequence converging to each
point `x : Ω`. -/
theorem exists_strictMono_tendsto_of_denseRange {Ω : Type*} [TopologicalSpace Ω]
    [FirstCountableTopology Ω] [T1Space Ω] {pts : ℕ → Ω}
    (hpts : DenseRange pts) (hacc : ∀ x : Ω, (𝓝[≠] x).NeBot) (x : Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (pts ∘ φ) atTop (𝓝 x) := by
  obtain ⟨U, hU_basis, hU_anti⟩ := exists_antitone_basis (𝓝 x)
  have hstep : ∀ (n N : ℕ), ∃ k : ℕ, N ≤ k ∧ pts k ∈ U n := fun n N ↦ by
    let F : Set Ω := pts '' (Finset.range N : Set ℕ)
    have hF_fin : F.Finite := (Finset.finite_toSet (Finset.range N)).image pts
    obtain ⟨V, hVU, hVopen, hxV⟩ :=
      mem_nhds_iff.mp (hU_basis.mem_iff.mpr ⟨n, trivial, Set.Subset.rfl⟩)
    have hV'_nhds : V \ (F \ {x}) ∈ 𝓝 x :=
      (hVopen.sdiff hF_fin.sdiff.isClosed).mem_nhds ⟨hxV, fun h ↦ h.2 rfl⟩
    obtain ⟨y, hyx, hyV, hyF⟩ :=
      (hacc x).nonempty_of_mem (inter_mem_nhdsWithin ({x}ᶜ) hV'_nhds)
    have hW_ne : (V \ insert x F).Nonempty :=
      ⟨y, hyV, fun hy ↦ (Set.mem_insert_iff.mp hy).elim (fun h ↦ hyx h) (fun h ↦ hyF ⟨h, hyx⟩)⟩
    obtain ⟨_, hkW, ⟨k, rfl⟩⟩ :=
      hpts.inter_open_nonempty _ (hVopen.sdiff (hF_fin.insert x).isClosed) hW_ne
    have hNk : N ≤ k := by
      by_contra hlt
      exact hkW.2 (Set.mem_insert_of_mem x ⟨k, Finset.mem_range.mpr (lt_of_not_ge hlt), rfl⟩)
    exact ⟨k, hNk, hVU hkW.1⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun n prev ↦ (hstep (n + 1) (prev + 1)).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hstep (n + 1) (φ n + 1)).choose_spec.1
  have hφ_mem : ∀ n : ℕ, pts (φ n) ∈ U n := fun n ↦ by
    cases n with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ n => exact (hstep (n + 1) (φ n + 1)).choose_spec.2
  exact ⟨φ, hφ_mono, hU_basis.tendsto_right_iff.mpr fun n _ ↦
    eventually_atTop.mpr ⟨n, fun m hm ↦ hU_anti hm (hφ_mem m)⟩⟩

end DenseSubsequence

section PivotIterativeConvergence

variable {Ω H₁ H₂ : Type*} [TopologicalSpace Ω]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]
variable {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {M : Ω → ℝ → ℝ} {w₀ : H₁}
variable (hker : Continuous (RKHS.kerFun H₁)) (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
variable (hM : Continuous (Function.uncurry M))
variable (hpivot : ∀ x : Ω, ∃ φ : ℕ → ℕ,
  StrictMono φ ∧ (∀ n : ℕ, collocNormFactor (collocAtom L pts) (φ n) ≠ 0) ∧
    Tendsto (pts ∘ φ) atTop (𝓝 x))
variable (hbd : ∃ C : ℝ, ∀ n : ℕ, ‖iterApprox L pts M w₀ n‖ ≤ C)
include hker hcont hM hpivot hbd

/-- **Rank-adaptive iterative RKHS collocation convergence**: when every `x : Ω` is a limit of a
strictly increasing subsequence of Gram–Schmidt pivot nodes (`collocNormFactor ≠ 0`) and the
iterates `iterApprox L pts M w₀` are norm-bounded, they converge in `H₁` to an element `w` with
`HasSum` expansion along `collocBasis L pts` satisfying `(L w) x = M x (w x)` everywhere on `Ω`,
even if non-pivot nodes (`collocNormFactor = 0`) are present in `pts`. -/
theorem tendsto_iterApprox_of_norm_bounded_of_pivot_subseq :
    ∃ w : H₁,
      Tendsto (iterApprox L pts M w₀) atTop (𝓝 w) ∧
      HasSum (fun i ↦ iterCoeff L pts M w₀ i • collocBasis L pts i) w ∧
      ∀ x : Ω, (L w) x = M x (w x) := by
  let S : Set ℕ := { i | collocBasis L pts i ≠ 0 }
  have hv : Orthonormal ℝ (fun s : S ↦ collocBasis L pts s.1) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal' (collocAtom L pts)
  obtain ⟨C, hC⟩ := hbd
  have hsum_sq : Summable (fun i : ℕ ↦ (iterCoeff L pts M w₀ i) ^ 2) := by
    refine summable_of_sum_range_le (c := C ^ 2) (fun i ↦ sq_nonneg _) fun n ↦ ?_
    rw [← norm_sq_iterApprox_eq_sum L pts M w₀ n]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
  have hnorm_sq : Summable (fun s : S ↦ ‖iterCoeff L pts M w₀ s.1‖ ^ 2) := by
    have hcomp : Summable ((fun i : ℕ ↦ (iterCoeff L pts M w₀ i) ^ 2) ∘ (Subtype.val : S → ℕ)) :=
      hsum_sq.comp_injective (Subtype.val_injective (p := (· ∈ S)))
    exact hcomp.congr fun s ↦ by simp [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  have hsum_S : Summable (fun s : S ↦ iterCoeff L pts M w₀ s.1 • collocBasis L pts s.1) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hv.orthogonalFamily.summable_iff_norm_sq_summable
        (fun s : S ↦ iterCoeff L pts M w₀ s.1)).mpr hnorm_sq
  let w : H₁ := ∑' s : S, iterCoeff L pts M w₀ s.1 • collocBasis L pts s.1
  have hhasSum_S : HasSum (fun s : S ↦ iterCoeff L pts M w₀ s.1 • collocBasis L pts s.1) w :=
    hsum_S.hasSum
  have hsupp : Function.support (fun i : ℕ ↦ iterCoeff L pts M w₀ i • collocBasis L pts i) ⊆ S :=
    fun i hi hnotin ↦ by
      have hzero : collocBasis L pts i = 0 := by simpa [S] using hnotin
      exact hi (by simp [hzero])
  have hhasSum : HasSum (fun i ↦ iterCoeff L pts M w₀ i • collocBasis L pts i) w :=
    (hasSum_subtype_iff_of_support_subset hsupp).mp hhasSum_S
  have htendsto : Tendsto (iterApprox L pts M w₀) atTop (𝓝 w) := by
    simpa only [← iterApprox_eq_sum L pts M w₀] using hhasSum.tendsto_sum_nat
  have hinner_w : ∀ i : ℕ, ⟪w, collocBasis L pts i⟫_ℝ = iterCoeff L pts M w₀ i := fun i ↦ by
    by_cases hi0 : collocBasis L pts i = 0
    · rw [hi0, inner_zero_right,
        iterCoeff_eq_zero_of_normFactor_eq_zero M w₀ ((collocBasis_eq_zero_iff L pts i).mp hi0)]
    · let s : S := ⟨i, hi0⟩
      have hmap := hhasSum_S.mapL (innerSL ℝ (collocBasis L pts s.1))
      have hite : (fun t : S ↦
          innerSL ℝ (collocBasis L pts s.1) (iterCoeff L pts M w₀ t.1 • collocBasis L pts t.1)) =
            fun t : S ↦ if t = s then iterCoeff L pts M w₀ s.1 else 0 := by
        ext t
        rw [innerSL_apply_apply, inner_smul_right]
        by_cases hts : t = s
        · subst hts; rw [real_inner_self_eq_norm_sq, hv.1 s]; simp
        · rw [hv.2 (Ne.symm hts), mul_zero]; simp [hts]
      rw [hite] at hmap
      rw [real_inner_comm]
      exact hmap.unique (hasSum_ite_eq s (iterCoeff L pts M w₀ s.1))
  have hnode : ∀ i : ℕ, collocNormFactor (collocAtom L pts) i ≠ 0 →
      (L w) (pts i) = M (pts i) (iterSeed L pts M w₀ i (pts i)) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have heq := (inner_collocBasis_eq_sum_collocTriCoeff L pts w i).symm.trans (hinner_w i)
      rw [iterCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ] at heq
      have hpre :
          ∑ k ∈ Finset.range i, collocTriCoeff (collocAtom L pts) i k * (L w) (pts k) =
            ∑ k ∈ Finset.range i,
              collocTriCoeff (collocAtom L pts) i k * M (pts k) (iterSeed L pts M w₀ k (pts k)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          by_cases hk0 : collocNormFactor (collocAtom L pts) k = 0
          · rw [collocTriCoeff_eq_zero_of_normFactor_right hk0 i, zero_mul, zero_mul]
          · rw [ih k (Finset.mem_range.mp hk) hk0]
      rw [hpre] at heq
      have hdiag_eq := add_left_cancel heq
      rw [collocTriCoeff_diag hi] at hdiag_eq
      exact mul_left_cancel₀ (inv_ne_zero hi) hdiag_eq
  refine ⟨w, htendsto, hhasSum, fun x ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_piv, hφ_tend⟩ := hpivot x
  have hL_tend : Tendsto (fun n ↦ (L w) (pts (φ n))) atTop (𝓝 ((L w) x)) :=
    (hcont (L w)).continuousAt.tendsto.comp hφ_tend
  have hseed_tend : Tendsto (fun n ↦ iterSeed L pts M w₀ (φ n)) atTop (𝓝 w) := by
    refine (htendsto.comp hφ_mono.tendsto_atTop).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    simp [iterSeed, Nat.ne_of_gt (lt_of_lt_of_le hn (hφ_mono.id_le n))]
  have hM_tend := tendsto_comp_apply_of_tendsto_norm hker hM hseed_tend hφ_tend
  have hL_eq_M : (fun n ↦ (L w) (pts (φ n))) =
      fun n ↦ M (pts (φ n)) (iterSeed L pts M w₀ (φ n) (pts (φ n))) :=
    funext fun n ↦ hnode (φ n) (hφ_piv n)
  exact tendsto_nhds_unique hL_tend (hL_eq_M ▸ hM_tend)

/-- Under pivot accumulation, if `u : H₁` is the unique solution of `(L v) x = M x (v x)`, then
`iterApprox L pts M w₀` converges to `u` in `H₁`. -/
theorem tendsto_iterApprox_eq_unique_of_pivot_subseq {u : H₁}
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = M x (v x)) → v = u) :
    Tendsto (iterApprox L pts M w₀) atTop (𝓝 u) := by
  obtain ⟨w, htend, _, hsol⟩ :=
    tendsto_iterApprox_of_norm_bounded_of_pivot_subseq hker hcont hM hpivot hbd
  rwa [hu_uniq w hsol] at htend

/-- Under pivot accumulation and a uniform bound on `‖RKHS.kerFun H₁ x‖`, the iterative collocation
approximations converge uniformly on `Ω` to the unique solution `u`. -/
theorem tendstoUniformly_iterApprox_eq_unique_of_pivot_subseq {u : H₁}
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = M x (v x)) → v = u)
    (hC : ∃ C : ℝ, ∀ x : Ω, ‖RKHS.kerFun H₁ x‖ ≤ C) :
    TendstoUniformly (fun n ↦ ⇑(iterApprox L pts M w₀ n)) (⇑u) atTop :=
  let ⟨_, hbound⟩ := hC
  RKHS.tendstoUniformly_of_norm_kerFun_le hbound
    (tendsto_iterApprox_eq_unique_of_pivot_subseq hker hcont hM hpivot hbd hu_uniq)

/-- On a compact domain `Ω` under pivot accumulation, the iterative collocation approximations
converge uniformly on `Ω` to the unique solution `u`. -/
theorem tendstoUniformly_iterApprox_eq_unique_of_compactSpace_of_pivot_subseq [CompactSpace Ω]
    {u : H₁} (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = M x (v x)) → v = u) :
    TendstoUniformly (fun n ↦ ⇑(iterApprox L pts M w₀ n)) (⇑u) atTop := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
  exact tendstoUniformly_iterApprox_eq_unique_of_pivot_subseq hker hcont hM hpivot hbd hu_uniq
    ⟨C, fun x ↦ hC x (Set.mem_univ x)⟩

end PivotIterativeConvergence

section IterativeConvergence

variable {Ω H₁ H₂ : Type*} [TopologicalSpace Ω]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]
variable {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {M : Ω → ℝ → ℝ} {w₀ : H₁}
variable (hli : LinearIndependent ℝ (collocAtom L pts))
variable (hker : Continuous (RKHS.kerFun H₁)) (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
variable (hM : Continuous (Function.uncurry M))
variable (hsubseq : ∀ x : Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (pts ∘ φ) atTop (𝓝 x))
variable (hbd : ∃ C : ℝ, ∀ n : ℕ, ‖iterApprox L pts M w₀ n‖ ≤ C)
include hli hker hcont hM hsubseq hbd

/-- **Iterative RKHS collocation convergence theorem** for linearly independent collocation atoms:
if `iterApprox L pts M w₀` remains norm-bounded, it converges in `H₁` to an element `w` with
`HasSum` expansion along `collocBasis L pts` satisfying `(L w) x = M x (w x)` everywhere on `Ω`. -/
theorem tendsto_iterApprox_of_norm_bounded :
    ∃ w : H₁,
      Tendsto (iterApprox L pts M w₀) atTop (𝓝 w) ∧
      HasSum (fun i ↦ iterCoeff L pts M w₀ i • collocBasis L pts i) w ∧
      ∀ x : Ω, (L w) x = M x (w x) :=
  tendsto_iterApprox_of_norm_bounded_of_pivot_subseq hker hcont hM
    (fun x ↦ let ⟨φ, hmono, htend⟩ := hsubseq x
      ⟨φ, hmono, fun n ↦ ne_of_gt (collocNormFactor_pos hli (φ n)), htend⟩) hbd

/-- If `u : H₁` is the unique solution of `(L v) x = M x (v x)`, then `iterApprox L pts M w₀`
converges to `u` in `H₁`. -/
theorem tendsto_iterApprox_eq_unique {u : H₁}
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = M x (v x)) → v = u) :
    Tendsto (iterApprox L pts M w₀) atTop (𝓝 u) := by
  obtain ⟨w, htend, _, hsol⟩ := tendsto_iterApprox_of_norm_bounded hli hker hcont hM hsubseq hbd
  rwa [hu_uniq w hsol] at htend

/-- Under an additional uniform bound on `‖RKHS.kerFun H₁ x‖`, the iterative collocation
approximations converge uniformly on `Ω` to the unique solution `u`. -/
theorem tendstoUniformly_iterApprox_eq_unique {u : H₁}
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = M x (v x)) → v = u)
    (hC : ∃ C : ℝ, ∀ x : Ω, ‖RKHS.kerFun H₁ x‖ ≤ C) :
    TendstoUniformly (fun n ↦ ⇑(iterApprox L pts M w₀ n)) (⇑u) atTop :=
  let ⟨_, hbound⟩ := hC
  RKHS.tendstoUniformly_of_norm_kerFun_le hbound
    (tendsto_iterApprox_eq_unique hli hker hcont hM hsubseq hbd hu_uniq)

/-- On a compact domain `Ω`, the iterative collocation approximations converge uniformly on `Ω` to
the unique solution `u`. -/
theorem tendstoUniformly_iterApprox_eq_unique_of_compactSpace [CompactSpace Ω] {u : H₁}
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = M x (v x)) → v = u) :
    TendstoUniformly (fun n ↦ ⇑(iterApprox L pts M w₀ n)) (⇑u) atTop := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
  exact tendstoUniformly_iterApprox_eq_unique hli hker hcont hM hsubseq hbd hu_uniq
    ⟨C, fun x ↦ hC x (Set.mem_univ x)⟩

end IterativeConvergence

/-! ### Non-Vacuity Witness on the Scaled Szegő RKHS over `ℝ` -/

section NonVacuityWitness

private def squishReal (x : ℝ) : ℝ := x / (1 + |x|)

private lemma abs_squishReal_lt_one (x : ℝ) : |squishReal x| < 1 := by
  rw [squishReal, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |x|),
    div_lt_one (by positivity)]
  linarith

private lemma squishReal_injective : Function.Injective squishReal := fun x y h ↦ by
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  have habs : |x| / (1 + |x|) = |y| / (1 + |y|) := by
    have := congrArg abs h
    simpa only [squishReal, abs_div, abs_of_pos hx, abs_of_pos hy] using this
  have hxy_abs : |x| = |y| := by
    have hmul := (div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)).mp habs
    nlinarith
  exact (div_left_inj₀ (ne_of_gt hx)).mp (by simpa only [squishReal, hxy_abs] using h)

/-- Scaled Szegő reproducing kernel `K(x, y) = (1 - (x / (1 + |x|)) * (y / (1 + |y|)) / 4)⁻¹ · id_ℝ`
on `ℝ`. -/
def szegoRealKernel : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ (1 - (x / (1 + |x|)) * (y / (1 + |y|)) / 4)⁻¹ • (1 : ℝ →L[ℝ] ℝ)

theorem szegoRealKernel_def :
    szegoRealKernel = Matrix.of fun (x y : ℝ) ↦
      (1 - (x / (1 + |x|)) * (y / (1 + |y|)) / 4)⁻¹ • (1 : ℝ →L[ℝ] ℝ) := by rfl

private lemma szego_geom_hasSum (x y : ℝ) :
    HasSum (fun m : ℕ ↦ (squishReal x / 2) ^ m * (squishReal y / 2) ^ m)
      (1 - squishReal x * squishReal y / 4)⁻¹ := by
  have hlt : |squishReal x * squishReal y / 4| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    have hmul : |squishReal x| * |squishReal y| < 1 * 1 :=
      mul_lt_mul'' (abs_squishReal_lt_one x) (abs_squishReal_lt_one y) (abs_nonneg _) (abs_nonneg _)
    linarith
  convert hasSum_geometric_of_abs_lt_one hlt using 1
  ext m; rw [← mul_pow]; congr 1; ring

private lemma szego_quad_hasSum {ι : Type*} (s : Finset ι) (p : ι → ℝ) (c : ι → ℝ) :
    HasSum (fun m : ℕ ↦ (∑ i ∈ s, c i * (squishReal (p i) / 2) ^ m) ^ 2)
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * (1 - squishReal (p i) * squishReal (p j) / 4)⁻¹) := by
  have hterm :
      ∀ m : ℕ, (∑ i ∈ s, c i * (squishReal (p i) / 2) ^ m) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, c i * c j *
          ((squishReal (p i) / 2) ^ m * (squishReal (p j) / 2) ^ m) := fun m ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ (szego_geom_hasSum (p i) (p j)).mul_left _

/-- The scaled Szegő kernel `szegoRealKernel` is positive semidefinite on `ℝ`. -/
theorem posSemidef_szegoRealKernel : szegoRealKernel.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, szegoRealKernel, Matrix.of_apply, star_smul,
      star_trivial, star_one, mul_comm (x / (1 + |x|)) (y / (1 + |y|))]
  · simp only [RCLike.re_to_real]
    have hsum_eq :
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪szegoRealKernel x' x w, w'⟫_ℝ) =
          ∑ x ∈ vv.support, ∑ y ∈ vv.support,
            vv x * vv y * (1 - squishReal x * squishReal y / 4)⁻¹ := by
      simp only [Finsupp.sum, szegoRealKernel, squishReal, Matrix.of_apply, smul_apply,
        one_apply_eq_self, RCLike.inner_apply, RCLike.conj_to_real]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsum_eq, ← (szego_quad_hasSum vv.support (fun x ↦ x) vv).tsum_eq]
    exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- `Fact` instance witnessing that `szegoRealKernel` is positive semidefinite. -/
instance instFactPosSemidefSzegoRealKernel : Fact szegoRealKernel.PosSemidef :=
  ⟨posSemidef_szegoRealKernel⟩

/-- **Non-vacuity witness**: on the nontrivial scaled Szegő RKHS
`H := RKHS.OfKernel szegoRealKernel` over `ℝ`, there exist `pts`, `M`, `w₀`, and nonzero unique
solution `u` simultaneously satisfying all hypotheses of `collocHilbertBasis` and
`tendsto_iterApprox_of_norm_bounded`. -/
theorem exists_rkhs_collocation_witness :
    let H := RKHS.OfKernel szegoRealKernel
    Nontrivial H ∧
    ∃ (pts : ℕ → ℝ) (M : ℝ → ℝ → ℝ) (w₀ u : H),
      u ≠ 0 ∧
      Function.Injective (ContinuousLinearMap.id ℝ H) ∧
      LinearIndependent ℝ (collocAtom (ContinuousLinearMap.id ℝ H) pts) ∧
      Continuous (RKHS.kerFun H) ∧
      (∀ v : H, Continuous (v : ℝ → ℝ)) ∧
      Continuous (Function.uncurry M) ∧
      (∀ x : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (pts ∘ φ) atTop (𝓝 x)) ∧
      (∃ C : ℝ, ∀ n : ℕ, ‖iterApprox (ContinuousLinearMap.id ℝ H) pts M w₀ n‖ ≤ C) ∧
      (∀ v : H, (∀ x : ℝ, (ContinuousLinearMap.id ℝ H v) x = M x (v x)) → v = u) := by
  intro H
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let pts : ℕ → ℝ := fun n ↦ ((e n : ℚ) : ℝ)
  have hpts_inj : Function.Injective pts := Rat.cast_injective.comp e.injective
  have hpts_dense : DenseRange pts := by
    have hrange : Set.range pts = Set.range ((↑) : ℚ → ℝ) := by
      change Set.range (((↑) : ℚ → ℝ) ∘ e) = _
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    rw [DenseRange, hrange]
    exact Rat.denseRange_cast
  let L : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hsq_cont : Continuous squishReal :=
    continuous_id.div (continuous_const.add continuous_abs) fun x ↦ by positivity
  have hker_cont : Continuous (fun p : ℝ × ℝ ↦ RKHS.kernel H p.1 p.2) := by
    have hkeq : RKHS.kernel H = szegoRealKernel := RKHS.OfKernel.kernel_ofKernel
    rw [hkeq]
    have hcont_num : Continuous (fun p : ℝ × ℝ ↦ 1 - squishReal p.1 * squishReal p.2 / 4) :=
      continuous_const.sub
        (((hsq_cont.comp continuous_fst).mul (hsq_cont.comp continuous_snd)).div_const 4)
    refine Continuous.smul (hcont_num.inv₀ fun p ↦ ?_) continuous_const
    have hmul : |squishReal p.1 * squishReal p.2| < 1 := by
      rw [abs_mul]
      simpa using mul_lt_mul'' (abs_squishReal_lt_one p.1) (abs_squishReal_lt_one p.2)
        (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_lt.mp hmul).2]
  have hkerFun_cont : Continuous (RKHS.kerFun H) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hker_cont
  have hcontH : ∀ v : H, Continuous (v : ℝ → ℝ) := RKHS.continuous_of_continuous_kernel hker_cont
  have hli : LinearIndependent ℝ (collocAtom L pts) := by
    rw [linearIndependent_iff']
    intro s c hsum i₀ hi₀
    have hkeq : RKHS.kernel H = szegoRealKernel := RKHS.OfKernel.kernel_ofKernel
    have hinner_eq :
        ‖∑ i ∈ s, c i • collocAtom L pts i‖ ^ 2 =
          ∑ i ∈ s, ∑ j ∈ s, c i * c j * (1 - squishReal (pts i) * squishReal (pts j) / 4)⁻¹ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_collocAtom_right,
        ContinuousLinearMap.id_apply, collocAtom_apply, ContinuousLinearMap.id_apply,
        RKHS.scalarKer_apply, hkeq]
      simp only [szegoRealKernel, squishReal, Matrix.of_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, RCLike.conj_to_real]
      ring
    have hquad_hasSum :
        HasSum (fun m : ℕ ↦ (∑ i ∈ s, c i * (squishReal (pts i) / 2) ^ m) ^ 2) 0 := by
      convert szego_quad_hasSum s pts c using 1
      rw [← hinner_eq, hsum, norm_zero, zero_pow two_ne_zero]
    have hmoment : ∀ m : ℕ, ∑ i ∈ s, c i * (squishReal (pts i) / 2) ^ m = 0 := fun m ↦ by
      have hle := hquad_hasSum.summable.le_tsum m (fun _ _ ↦ sq_nonneg _)
      rw [hquad_hasSum.tsum_eq] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hpoly : ∀ P : Polynomial ℝ,
        ∑ i ∈ s, c i * P.eval (squishReal (pts i) / 2) = 0 := fun P ↦ by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hmul : ∑ i ∈ s, c i * (P.coeff m * (squishReal (pts i) / 2) ^ m) =
          P.coeff m * ∑ i ∈ s, c i * (squishReal (pts i) / 2) ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, hmoment m, mul_zero]
    let P : Polynomial ℝ :=
      ∏ j ∈ s.erase i₀, (Polynomial.X - Polynomial.C (squishReal (pts j) / 2))
    have hP0 := hpoly P
    rw [Finset.sum_eq_single i₀] at hP0
    · have hPne : P.eval (squishReal (pts i₀) / 2) ≠ 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        refine Finset.prod_ne_zero_iff.mpr fun j hj hzero ↦
          Finset.ne_of_mem_erase hj (hpts_inj (squishReal_injective (by linarith)))
      exact (mul_eq_zero.mp hP0).resolve_right hPne
    · intro j hj hji
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩) (sub_self _), mul_zero]
    · intro hni; exact (hni hi₀).elim
  let u : H := RKHS.scalarKer H (pts 0)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hkeq : RKHS.kernel H = szegoRealKernel := RKHS.OfKernel.kernel_ofKernel
    have hval : u (pts 0) = (1 - squishReal (pts 0) * squishReal (pts 0) / 4)⁻¹ := by
      rw [show u = RKHS.scalarKer H (pts 0) from rfl, RKHS.scalarKer_apply, hkeq]
      simp only [szegoRealKernel, squishReal, Matrix.of_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < (1 - squishReal (pts 0) * squishReal (pts 0) / 4)⁻¹ := by
      have hx := abs_squishReal_lt_one (pts 0)
      have hsq : squishReal (pts 0) * squishReal (pts 0) < 1 := by
        nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
      exact inv_pos.mpr (by linarith)
    rw [hu0, RKHS.coe_zero, Pi.zero_apply] at hval; linarith
  let M : ℝ → ℝ → ℝ := fun x _ ↦ u x
  have hiter_bd : ∃ C : ℝ, ∀ n : ℕ, ‖iterApprox L pts M 0 n‖ ≤ C := by
    refine ⟨‖u‖, fun n ↦ ?_⟩
    have hcoeff : ∀ i : ℕ, iterCoeff L pts M 0 i = ⟪u, collocBasis L pts i⟫_ℝ := fun i ↦ by
      rw [iterCoeff_def, inner_collocBasis_eq_sum_collocTriCoeff L pts u i]; rfl
    let b := collocHilbertBasis L pts Function.injective_id hpts_dense hcontH hli
    have hb_eq : ∀ i, b i = collocBasis L pts i :=
      congrFun (coe_collocHilbertBasis L pts Function.injective_id hpts_dense hcontH hli)
    have hparseval : HasSum (fun i : ℕ ↦ ⟪u, collocBasis L pts i⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
      simpa only [hb_eq, real_inner_comm (collocBasis L pts _) u, sq,
        real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner u u
    have hsq_le : ‖iterApprox L pts M 0 n‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_iterApprox_eq_sum L pts M 0 n]
      simp_rw [hcoeff]
      exact (hparseval.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)).trans_eq
        hparseval.tsum_eq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  refine ⟨⟨⟨u, 0, hu_ne⟩⟩, pts, M, 0, u, hu_ne, Function.injective_id, hli, hkerFun_cont,
    hcontH, (hcontH u).comp continuous_fst,
    exists_strictMono_tendsto_of_denseRange hpts_dense (fun _ ↦ inferInstance),
    hiter_bd, fun v hv ↦ RKHS.ext fun x ↦ hv x⟩

/-- Constant unit reproducing kernel `K(x, y) = 1 · id_ℝ` on `ℝ`, generating the one-dimensional
RKHS of constant real-valued functions. -/
def constUnitKernel : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) := Matrix.of fun _ _ ↦ 1

theorem constUnitKernel_def :
    constUnitKernel = Matrix.of fun (_ _ : ℝ) ↦ (1 : ℝ →L[ℝ] ℝ) := by rfl

/-- The constant unit kernel `constUnitKernel` is positive semidefinite on `ℝ`. -/
theorem posSemidef_constUnitKernel : constUnitKernel.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨by ext; simp [constUnitKernel], fun vv ↦ ?_⟩
  simp only [RCLike.re_to_real, Finsupp.sum, constUnitKernel, Matrix.of_apply, one_apply_eq_self,
    RCLike.inner_apply, RCLike.conj_to_real]
  have hsq : ∑ x ∈ vv.support, ∑ y ∈ vv.support, vv y * vv x = (∑ x ∈ vv.support, vv x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  rw [hsq]; exact sq_nonneg _

/-- `Fact` instance witnessing that `constUnitKernel` is positive semidefinite. -/
instance instFactPosSemidefConstUnitKernel : Fact constUnitKernel.PosSemidef :=
  ⟨posSemidef_constUnitKernel⟩

/-- **Sharpness of pivot accumulation in iterative collocation**: on the constant-function RKHS
`H := RKHS.OfKernel constUnitKernel` over `ℝ`, there exist an injective dense sequence `pts`,
a jointly continuous `M` for which `0 : H` is the unique solution of `v x = M x (v x)`, and a
nonzero seed `w₀ : H` such that `L = id` is injective and `‖iterApprox id pts M w₀ n‖ ≤ 1` for all
`n`, yet `iterApprox id pts M w₀` converges to `-w₀ ≠ 0` because `i = 0` is the sole Gram–Schmidt
pivot (`collocNormFactor = 0` for all `i ≥ 1`). -/
theorem exists_constKernel_iterApprox_not_tendsto_solution :
    let H := RKHS.OfKernel constUnitKernel
    Nontrivial H ∧
    ∃ (pts : ℕ → ℝ) (M : ℝ → ℝ → ℝ) (w₀ : H),
      Function.Injective pts ∧
      DenseRange pts ∧
      Function.Injective (ContinuousLinearMap.id ℝ H) ∧
      Continuous (RKHS.kerFun H) ∧
      (∀ v : H, Continuous (v : ℝ → ℝ)) ∧
      Continuous (Function.uncurry M) ∧
      (∀ v : H, (∀ x : ℝ, (ContinuousLinearMap.id ℝ H v) x = M x (v x)) → v = 0) ∧
      (∀ i : ℕ, 0 < i → collocNormFactor (collocAtom (ContinuousLinearMap.id ℝ H) pts) i = 0) ∧
      (∃ C : ℝ, ∀ n : ℕ, ‖iterApprox (ContinuousLinearMap.id ℝ H) pts M w₀ n‖ ≤ C) ∧
      Tendsto (iterApprox (ContinuousLinearMap.id ℝ H) pts M w₀) atTop (𝓝 (-w₀)) ∧
      ¬ Tendsto (iterApprox (ContinuousLinearMap.id ℝ H) pts M w₀) atTop (𝓝 0) := by
  intro H
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let pts : ℕ → ℝ := fun n ↦ ((e n : ℚ) : ℝ)
  have hpts_inj : Function.Injective pts := Rat.cast_injective.comp e.injective
  have hpts_dense : DenseRange pts := by
    have hrange : Set.range pts = Set.range ((↑) : ℚ → ℝ) := by
      change Set.range (((↑) : ℚ → ℝ) ∘ e) = _
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    rw [DenseRange, hrange]; exact Rat.denseRange_cast
  let L : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hkeq : RKHS.kernel H = constUnitKernel := RKHS.OfKernel.kernel_ofKernel
  have hker_cont : Continuous (fun p : ℝ × ℝ ↦ RKHS.kernel H p.1 p.2) := by
    rw [hkeq]; exact continuous_const
  have hker_apply : ∀ x y : ℝ, RKHS.scalarKer H x y = 1 := fun x y ↦ by
    rw [RKHS.scalarKer_apply, hkeq]; simp [constUnitKernel]
  let e₀ : H := RKHS.scalarKer H 0
  have hker_eq : ∀ x : ℝ, RKHS.scalarKer H x = e₀ := fun x ↦
    RKHS.ext fun y ↦ by rw [hker_apply x y, hker_apply 0 y]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, show e₀ = RKHS.scalarKer H 0 from rfl,
        RKHS.inner_scalarKer_left, hker_apply 0 0]
    nlinarith [norm_nonneg e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hatom : collocAtom L pts = fun _ ↦ e₀ := funext fun i ↦
    RKHS.ext fun y ↦ by
      rw [collocAtom_apply, ContinuousLinearMap.id_apply, hker_eq y,
        show e₀ = RKHS.scalarKer H 0 from rfl, hker_apply, hker_apply]
  have hgs0 : InnerProductSpace.gramSchmidt ℝ (fun _ : ℕ ↦ e₀) 0 = e₀ :=
    InnerProductSpace.gramSchmidt_bot ℝ (fun _ : ℕ ↦ e₀) (ι := ℕ)
  have hd0 : collocNormFactor (collocAtom L pts) 0 = 1 := by
    rw [collocNormFactor_eq_norm_gramSchmidt, hatom, hgs0, he₀_norm]
  have hbasis0 : collocBasis L pts 0 = e₀ := by
    rw [collocBasis, hatom, InnerProductSpace.gramSchmidtNormed, hgs0, he₀_norm]; simp
  have hd_pos : ∀ i : ℕ, 0 < i → collocNormFactor (collocAtom L pts) i = 0 := fun i hi ↦ by
    rw [collocNormFactor_eq_norm_gramSchmidt, hatom]
    set g := InnerProductSpace.gramSchmidt ℝ (fun _ : ℕ ↦ e₀) i
    have hg_mem : g ∈ Submodule.span ℝ (Set.range fun _ : ℕ ↦ e₀) :=
      Submodule.span_mono (Set.image_subset_range _ _)
        (InnerProductSpace.gramSchmidt_mem_span ℝ (fun _ : ℕ ↦ e₀) le_rfl)
    have hrange_e0 : Set.range (fun _ : ℕ ↦ e₀) = {e₀} := by ext z; simp
    rw [hrange_e0, Submodule.mem_span_singleton] at hg_mem
    obtain ⟨c, hcg⟩ := hg_mem
    have horth := InnerProductSpace.gramSchmidt_orthogonal ℝ (fun _ : ℕ ↦ e₀) (ne_of_lt hi)
    rw [hgs0] at horth
    change ⟪e₀, g⟫_ℝ = 0 at horth
    rw [← hcg, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one] at horth
    rw [← hcg, horth, zero_smul, norm_zero]
  let M : ℝ → ℝ → ℝ := fun _ y ↦ -y
  have hiter_succ : ∀ n : ℕ, iterApprox L pts M e₀ (n + 1) = -e₀ := fun n ↦ by
    induction n with
    | zero =>
      have he0_pts : e₀ (pts 0) = 1 := hker_apply 0 (pts 0)
      rw [iterApprox_succ, iterApprox_zero, zero_add, iterCoeff_def, Finset.sum_range_one,
        collocTriCoeff_diag (by rw [hd0]; exact one_ne_zero), hd0, inv_one, one_mul,
        iterSeed_zero, he0_pts, hbasis0]
      simp [M]
    | succ m ih =>
      rw [iterApprox_succ, ih, iterCoeff_eq_zero_of_normFactor_eq_zero M e₀
        (hd_pos (m + 1) (Nat.succ_pos m)), zero_smul, add_zero]
  have htend_neg : Tendsto (iterApprox L pts M e₀) atTop (𝓝 (-e₀)) :=
    tendsto_atTop_of_eventually_const (i₀ := (1 : ℕ)) fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      exact hiter_succ k
  have hnot_tend0 : ¬ Tendsto (iterApprox L pts M e₀) atTop (𝓝 0) := fun h0 ↦
    he₀_ne (neg_eq_zero.mp (tendsto_nhds_unique htend_neg h0))
  refine ⟨⟨⟨e₀, 0, he₀_ne⟩⟩, pts, M, e₀, hpts_inj, hpts_dense, Function.injective_id,
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hker_cont,
    RKHS.continuous_of_continuous_kernel hker_cont, continuous_snd.neg,
    fun v hv ↦ RKHS.ext fun x ↦ by
      have hx := hv x
      simp only [ContinuousLinearMap.id_apply, M] at hx
      have hvx : v x = 0 := by linarith
      simpa using hvx,
    hd_pos, ⟨1, fun n ↦ ?_⟩, htend_neg, hnot_tend0⟩
  cases n with
  | zero => simp
  | succ m => rw [hiter_succ m, norm_neg, he₀_norm]

end NonVacuityWitness

end RKHSCollocation
