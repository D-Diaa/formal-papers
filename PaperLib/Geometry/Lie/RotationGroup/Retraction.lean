/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Gram–Schmidt Smooth Retraction onto $\mathrm{SO}(3)$

This module constructs and analyzes the smooth Gram–Schmidt retraction `Matrix.gsSO3` from real
$3 \times 3$ matrices with linearly independent first two columns—and in particular from the
open positive-determinant domain $\{M \in \mathbb{R}^{3 \times 3} \mid \det M > 0\}$ and the
nonsingular locus $\{M \in \mathbb{R}^{3 \times 3} \mid \det M \neq 0\}$—onto the special
orthogonal group $\mathrm{SO}(3)$ (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`).

Given $M \in \mathbb{R}^{3 \times 3}$, `Matrix.gsSO3 M` applies two-step normalized Gram–Schmidt
orthonormalization (`InnerProductSpace.gramSchmidtNormed`) to the first two columns of $M$ in
`EuclideanSpace ℝ (Fin 3)` and completes the resulting orthonormal pair to a positively oriented
orthonormal frame `(q₀, q₁, q₀ × q₁)` via `TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`. Because
the third column is forced to be `q₀ × q₁`, the map automatically lands in $\mathrm{SO}(3)$
whenever the first two columns are linearly independent, fixes $\mathrm{SO}(3)$ pointwise, is
left $\mathrm{SO}(3)$-equivariant, is $C^\omega$ smooth (hence $C^\infty$ and locally Lipschitz
with respect to the Frobenius norm `Matrix.Norms.Frobenius`), and maps negative-determinant
orthogonal matrices into $\mathrm{SO}(3)$ without fixing them.

## Main declarations

* `Matrix.gsSO3`, `Matrix.gsSO3_def`, `Matrix.gsSO3_col_two`:
  the Gram–Schmidt $\mathrm{SO}(3)$ retraction and its column/frame API.
* `Matrix.gsSO3_mem_specialOrthogonalGroup_of_linearIndependent`,
  `Matrix.gsSO3_mem_specialOrthogonalGroup_of_det_ne_zero`,
  `Matrix.gsSO3_mem_specialOrthogonalGroup`, `Matrix.det_gsSO3`,
  `Matrix.transpose_gsSO3_mul_self`, `Matrix.gsSO3_mul_transpose_self`:
  $\mathrm{SO}(3)$ membership on the linearly independent, nonsingular, and positive-determinant
  domains.
* `Matrix.gsSO3_eq_self`, `Matrix.gsSO3_one`, `Matrix.gsSO3_gsSO3_of_linearIndependent`,
  `Matrix.gsSO3_gsSO3`, `Matrix.gsSO3_mul_of_mem_specialOrthogonalGroup`,
  `Matrix.gsSO3_smul_pos`:
  pointwise retraction on $\mathrm{SO}(3)$, idempotence, unconditional left
  $\mathrm{SO}(3)$-equivariance, and positive-scaling invariance.
* `Matrix.isOpen_det_pos`, `Matrix.isOpen_det_ne_zero`,
  `Matrix.specialOrthogonalGroup_subset_det_pos`:
  topological openness of the positive-determinant and nonsingular domains.
* `Matrix.contDiffAt_gsSO3_of_linearIndependent`, `Matrix.contDiffAt_gsSO3_of_det_ne_zero`,
  `Matrix.contDiffAt_gsSO3`, `Matrix.contDiffOn_gsSO3_of_det_ne_zero`,
  `Matrix.contDiffOn_gsSO3`, `Matrix.differentiableAt_gsSO3`, `Matrix.differentiableOn_gsSO3`,
  `Matrix.continuousAt_gsSO3_of_linearIndependent`, `Matrix.continuousAt_gsSO3`,
  `Matrix.continuousOn_gsSO3_of_det_ne_zero`, `Matrix.continuousOn_gsSO3`,
  `Matrix.locallyLipschitzOn_gsSO3_of_linearIndependent`,
  `Matrix.locallyLipschitzOn_gsSO3_of_det_ne_zero`, `Matrix.locallyLipschitzOn_gsSO3`:
  $C^r$ smoothness ($r : \mathbb{N}\infty\omega$), continuity, differentiability, and local
  Lipschitz continuity under `Matrix.Norms.Frobenius`.
* `Matrix.det_eq_zero_of_not_linearIndependent`,
  `Matrix.not_tendsto_gsSO3_det_pos_of_not_linearIndependent`,
  `Matrix.not_exists_continuousAt_ext_gsSO3_of_not_linearIndependent`:
  boundary singularity (`det M₀ = 0`) and non-existence of continuous extensions to matrices
  with linearly dependent first two columns.
* `Matrix.gsSO3_coordinateRotation_witness`, `Matrix.gsSO3_shear_witness`,
  `Matrix.gsSO3_reflection_neg_witness`, `Matrix.gsSO3_singular_neg_witness`:
  nontrivial positive and negative witnesses.
-/

@[expose] public section

open scoped RealInnerProductSpace ContDiff Topology

namespace Matrix

/-! ### 1. Definition and frame API -/

section Definition

private noncomputable def gsSO3Frame (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  InnerProductSpace.gramSchmidtNormed ℝ (fun i : Fin 2 ↦ WithLp.toLp 2 (M.col i.castSucc))

/-- The **Gram–Schmidt $\mathrm{SO}(3)$ retraction** `Matrix.gsSO3 M`: apply two-step normalized
Gram–Schmidt orthonormalization in `EuclideanSpace ℝ (Fin 3)` to the first two columns of `M`
and complete the resulting pair `(q₀, q₁)` to the right-handed orthonormal frame matrix
`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame q₀ q₁` with third column `q₀ × q₁`. -/
noncomputable def gsSO3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let q := InnerProductSpace.gramSchmidtNormed ℝ (fun i : Fin 2 ↦ WithLp.toLp 2 (M.col i.castSucc))
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (q 0).ofLp (q 1).ofLp

/-- Definitional expansion of `Matrix.gsSO3`. -/
theorem gsSO3_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    gsSO3 M =
      let q := InnerProductSpace.gramSchmidtNormed ℝ
        (fun i : Fin 2 ↦ WithLp.toLp 2 (M.col i.castSucc))
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (q 0).ofLp (q 1).ofLp := rfl

private theorem gsSO3_eq_ofFrame (M : Matrix (Fin 3) (Fin 3) ℝ) :
    gsSO3 M =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (gsSO3Frame M 0).ofLp (gsSO3Frame M 1).ofLp :=
  rfl

/-- The third column of `Matrix.gsSO3 M` is the cross product of its first two columns. -/
theorem gsSO3_col_two (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (gsSO3 M).col 2 = (gsSO3 M).col 0 ⨯₃ (gsSO3 M).col 1 := by
  rw [gsSO3_eq_ofFrame, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two,
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero,
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one]

end Definition

/-! ### 2. $\mathrm{SO}(3)$ Membership, Retraction, Idempotence, and Equivariance -/

section RetractionProperties

private lemma dotProduct_ofLp_eq_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma linearIndependent_toLp_col_castSucc {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ WithLp.toLp 2 (M.col i.castSucc)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  exact hM.map' e.toLinearMap e.ker

private lemma linearIndependent_col_castSucc_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.det ≠ 0) : LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc) :=
  (linearIndependent_cols_of_det_ne_zero hM).comp Fin.castSucc (Fin.castSucc_injective 2)

/-- If the first two columns of `M` are linearly independent, then `Matrix.gsSO3 M` lies in
$\mathrm{SO}(3)$. -/
theorem gsSO3_mem_specialOrthogonalGroup_of_linearIndependent {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)) :
    gsSO3 M ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have horth : Orthonormal ℝ (gsSO3Frame M) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (linearIndependent_toLp_col_castSucc hM)
  rw [gsSO3_eq_ofFrame, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq, horth.1 0, one_pow]
  · rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq, horth.1 1, one_pow]
  · rw [dotProduct_ofLp_eq_inner, horth.2 (by decide : (0 : Fin 2) ≠ 1)]

/-- Every nonsingular real $3 \times 3$ matrix is mapped into $\mathrm{SO}(3)$ by `Matrix.gsSO3`. -/
theorem gsSO3_mem_specialOrthogonalGroup_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.det ≠ 0) : gsSO3 M ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  gsSO3_mem_specialOrthogonalGroup_of_linearIndependent
    (linearIndependent_col_castSucc_of_det_ne_zero hM)

/-- Every real $3 \times 3$ matrix with strictly positive determinant is mapped into
$\mathrm{SO}(3)$ by `Matrix.gsSO3`. -/
theorem gsSO3_mem_specialOrthogonalGroup {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    gsSO3 M ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  gsSO3_mem_specialOrthogonalGroup_of_det_ne_zero hM.ne'

/-- On `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`, `Matrix.gsSO3 M` has determinant `1`. -/
theorem det_gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) : (gsSO3 M).det = 1 :=
  (mem_specialOrthogonalGroup_iff.mp (gsSO3_mem_specialOrthogonalGroup hM)).2

/-- On `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`, `Matrix.gsSO3 M` is orthogonal:
`(gsSO3 M)ᵀ * gsSO3 M = 1`. -/
theorem transpose_gsSO3_mul_self {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    (gsSO3 M)ᵀ * gsSO3 M = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (gsSO3_mem_specialOrthogonalGroup hM).1

/-- On `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`, `gsSO3 M * (gsSO3 M)ᵀ = 1`. -/
theorem gsSO3_mul_transpose_self {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    gsSO3 M * (gsSO3 M)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (gsSO3_mem_specialOrthogonalGroup hM).1

/-- `Matrix.gsSO3` restricts to the identity on $\mathrm{SO}(3)$. -/
theorem gsSO3_eq_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : gsSO3 R = R := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 (R.col i.castSucc)
  have hcol_dot (i j : Fin 3) : R.col i ⬝ᵥ R.col j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    col_dotProduct_col_of_mem_orthogonalGroup hR.1 i j
  have hinner (i j : Fin 2) :
      ⟪f i, f j⟫ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i.castSucc j.castSucc := by
    dsimp [f]
    rw [← dotProduct_ofLp_eq_inner]
    exact hcol_dot i.castSucc j.castSucc
  have hnorm (i : Fin 2) : ‖f i‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, hinner i i, Matrix.one_apply_eq, one_pow]
  have hgs_eq (i : Fin 2) : gsSO3Frame R i = f i := by
    refine InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero (𝕜 := ℝ) (f := f)
      (fun j hj ↦ ?_) (hnorm i)
    rw [hinner j i, Matrix.one_apply_ne ((Fin.castSucc_injective 2).ne hj.ne)]
  rw [gsSO3_eq_ofFrame, hgs_eq 0, hgs_eq 1]
  exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one hR

/-- `Matrix.gsSO3` fixes the identity matrix. -/
@[simp]
theorem gsSO3_one : gsSO3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
  gsSO3_eq_self (Submonoid.one_mem _)

/-- `Matrix.gsSO3` is idempotent on matrices with linearly independent first two columns. -/
theorem gsSO3_gsSO3_of_linearIndependent {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)) :
    gsSO3 (gsSO3 M) = gsSO3 M :=
  gsSO3_eq_self (gsSO3_mem_specialOrthogonalGroup_of_linearIndependent hM)

/-- `Matrix.gsSO3` is idempotent on `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`. -/
theorem gsSO3_gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    gsSO3 (gsSO3 M) = gsSO3 M :=
  gsSO3_eq_self (gsSO3_mem_specialOrthogonalGroup hM)

private lemma gramSchmidt_linearIsometry_comp {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (U : E →ₗᵢ[ℝ] F) (f : ι → E) (n : ι) :
    InnerProductSpace.gramSchmidt ℝ (fun i ↦ U (f i)) n =
      U (InnerProductSpace.gramSchmidt ℝ f n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    have hL :
        InnerProductSpace.gramSchmidt ℝ (fun i ↦ U (f i)) n =
          U (f n) - ∑ i ∈ Finset.Iio n,
            (⟪InnerProductSpace.gramSchmidt ℝ (fun k ↦ U (f k)) i, U (f n)⟫ /
              ‖InnerProductSpace.gramSchmidt ℝ (fun k ↦ U (f k)) i‖ ^ 2) •
                InnerProductSpace.gramSchmidt ℝ (fun k ↦ U (f k)) i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ (fun i ↦ U (f i)) n).symm
    have hR :
        InnerProductSpace.gramSchmidt ℝ f n =
          f n - ∑ i ∈ Finset.Iio n,
            (⟪InnerProductSpace.gramSchmidt ℝ f i, f n⟫ /
              ‖InnerProductSpace.gramSchmidt ℝ f i‖ ^ 2) •
                InnerProductSpace.gramSchmidt ℝ f i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ f n).symm
    rw [hL, hR, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih i (Finset.mem_Iio.mp hi), U.inner_map_map, U.norm_map, map_smul]

private lemma gramSchmidtNormed_linearIsometry_comp {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (U : E →ₗᵢ[ℝ] F) (f : ι → E) (n : ι) :
    InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ U (f i)) n =
      U (InnerProductSpace.gramSchmidtNormed ℝ f n) := by
  simp only [InnerProductSpace.gramSchmidtNormed, gramSchmidt_linearIsometry_comp, U.norm_map,
    map_smul]

/-- **Left $\mathrm{SO}(3)$-equivariance**: for every `R ∈ specialOrthogonalGroup (Fin 3) ℝ` and
every matrix `M : Matrix (Fin 3) (Fin 3) ℝ`, `gsSO3 (R * M) = R * gsSO3 M`. -/
theorem gsSO3_mul_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    gsSO3 (R * M) = R * gsSO3 M := by
  let U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap :=
        { toFun := fun x ↦ WithLp.toLp 2 (R *ᵥ x.ofLp)
          map_add' := fun x y ↦ by apply WithLp.ofLp_injective; simp [mulVec_add]
          map_smul' := fun c x ↦ by apply WithLp.ofLp_injective; simp [mulVec_smul] }
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← dotProduct_ofLp_eq_inner, ← dotProduct_ofLp_eq_inner]
        exact (mem_orthogonalGroup_iff_dotProduct_mulVec.mp hR.1) x.ofLp x.ofLp }
  have hcol : (fun i : Fin 2 ↦ WithLp.toLp 2 ((R * M).col i.castSucc)) =
      fun i : Fin 2 ↦ U (WithLp.toLp 2 (M.col i.castSucc)) := by
    ext i k
    simp [U, Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply]
  have hgs (i : Fin 2) : gsSO3Frame (R * M) i = U (gsSO3Frame M i) := by
    dsimp [gsSO3Frame]
    rw [hcol, gramSchmidtNormed_linearIsometry_comp]
  rw [gsSO3_eq_ofFrame, hgs 0, hgs 1, gsSO3_eq_ofFrame]
  exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mulVec_mulVec hR _ _

private lemma gramSchmidt_smul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (c : ℝ) (f : ι → E) (n : ι) :
    InnerProductSpace.gramSchmidt ℝ (fun i ↦ c • f i) n =
      c • InnerProductSpace.gramSchmidt ℝ f n := by
  by_cases hc : c = 0
  · subst hc
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ (fun i ↦ (0 : ℝ) • f i) n).symm,
        zero_smul, zero_smul, Finset.sum_eq_zero fun i hi ↦ ?_, sub_zero]
      rw [ih i (Finset.mem_Iio.mp hi), zero_smul, inner_zero_left, zero_div, zero_smul]
  · induction n using WellFoundedLT.induction with
    | ind n ih =>
      have hL :
          InnerProductSpace.gramSchmidt ℝ (fun i ↦ c • f i) n =
            c • f n - ∑ i ∈ Finset.Iio n,
              (⟪InnerProductSpace.gramSchmidt ℝ (fun k ↦ c • f k) i, c • f n⟫ /
                ‖InnerProductSpace.gramSchmidt ℝ (fun k ↦ c • f k) i‖ ^ 2) •
                  InnerProductSpace.gramSchmidt ℝ (fun k ↦ c • f k) i :=
        eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ (fun i ↦ c • f i) n).symm
      have hR :
          InnerProductSpace.gramSchmidt ℝ f n =
            f n - ∑ i ∈ Finset.Iio n,
              (⟪InnerProductSpace.gramSchmidt ℝ f i, f n⟫ /
                ‖InnerProductSpace.gramSchmidt ℝ f i‖ ^ 2) •
                  InnerProductSpace.gramSchmidt ℝ f i :=
        eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ f n).symm
      rw [hL, hR, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ih i (Finset.mem_Iio.mp hi), inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul, smul_smul]
      congr 1
      by_cases h0 : ‖InnerProductSpace.gramSchmidt ℝ f i‖ = 0 <;> field_simp [hc, h0]

/-- **Positive-scaling invariance**: for every `c > 0` and every matrix
`M : Matrix (Fin 3) (Fin 3) ℝ`, `gsSO3 (c • M) = gsSO3 M`. -/
theorem gsSO3_smul_pos {c : ℝ} (hc : 0 < c) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    gsSO3 (c • M) = gsSO3 M := by
  have hgs (i : Fin 2) : gsSO3Frame (c • M) i = gsSO3Frame M i := by
    dsimp [gsSO3Frame]
    rw [InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidtNormed,
      gramSchmidt_smul, norm_smul_of_nonneg hc.le]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [smul_smul]
    congr 1
    by_cases hn :
        ‖InnerProductSpace.gramSchmidt ℝ (fun j : Fin 2 ↦ WithLp.toLp 2 (M.col j.castSucc)) i‖ =
          0 <;>
      field_simp [hc.ne', hn]
  rw [gsSO3_eq_ofFrame, hgs 0, hgs 1, ← gsSO3_eq_ofFrame]

end RetractionProperties

/-! ### 3. Openness, Smoothness, Continuity, and Local Lipschitzness -/

section SmoothnessAndLipschitz

/-- The positive-determinant locus `{M : Matrix n n ℝ | 0 < M.det}` is open. -/
theorem isOpen_det_pos {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {M : Matrix n n ℝ | 0 < M.det} :=
  isOpen_lt continuous_const continuous_id.matrix_det

/-- The nonsingular locus `{M : Matrix n n ℝ | M.det ≠ 0}` is open. -/
theorem isOpen_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {M : Matrix n n ℝ | M.det ≠ 0} :=
  (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage continuous_id.matrix_det

/-- $\mathrm{SO}(3)$ is contained in `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`. -/
theorem specialOrthogonalGroup_subset_det_pos :
    (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆
      {M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det} := fun _ hR ↦ by
  simp only [Set.mem_ofPred_eq, (mem_specialOrthogonalGroup_iff.mp hR).2, zero_lt_one]

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

private noncomputable def colEuclideanCLM (j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ WithLp.toLp 2 (M.col j)
      map_add' := fun M N ↦ by apply WithLp.ofLp_injective; ext i; simp [Matrix.col_apply]
      map_smul' := fun c M ↦ by apply WithLp.ofLp_injective; ext i; simp [Matrix.col_apply] }
    1
    (fun M ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← dotProduct_ofLp_eq_inner, dotProduct]
      have hM_sq : ‖M‖ ^ 2 = ∑ i : Fin 3, ∑ k : Fin 3, ‖M i k‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp
      rw [hM_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change M.col j i * M.col j i ≤ ∑ k : Fin 3, ‖M i k‖ ^ 2
      rw [Matrix.col_apply, ← sq, ← sq_abs (M i j), ← Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun k ↦ ‖M i k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ j))

private lemma contDiff_ofFrame_euclideanSpace {r : ℕ∞ω} :
    ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp) =
      fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i j) •
          Matrix.single i j (1 : ℝ) := funext fun p ↦ by
    conv_lhs =>
      rw [Matrix.matrix_eq_sum_single
        (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [heq]
  have hcoord₁ (a : Fin 3) :
      ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1.ofLp a) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))))).contDiff
  have hcoord₂ (a : Fin 3) :
      ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2.ofLp a) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))))).contDiff
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hentry :
      ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i j) := by
    fin_cases j
    · have hf :
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i 0) =
          fun p ↦ p.1.ofLp i := funext fun p ↦
        congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero p.1.ofLp p.2.ofLp) i
      change ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i 0)
      rw [hf]; exact hcoord₁ i
    · have hf :
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i 1) =
          fun p ↦ p.2.ofLp i := funext fun p ↦
        congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one p.1.ofLp p.2.ofLp) i
      change ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i 1)
      rw [hf]; exact hcoord₂ i
    · have h2 (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
          TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i 2 =
            (p.1.ofLp ⨯₃ p.2.ofLp) i :=
        congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two p.1.ofLp p.2.ofLp) i
      change ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp i 2)
      simp_rw [h2, cross_apply]
      fin_cases i
      · exact ((hcoord₁ 1).mul (hcoord₂ 2)).sub ((hcoord₁ 2).mul (hcoord₂ 1))
      · exact ((hcoord₁ 2).mul (hcoord₂ 0)).sub ((hcoord₁ 0).mul (hcoord₂ 2))
      · exact ((hcoord₁ 0).mul (hcoord₂ 1)).sub ((hcoord₁ 1).mul (hcoord₂ 0))
  exact hentry.smul contDiff_const

/-- `Matrix.gsSO3` is `C^r` smooth (including `r = ∞` and `r = ω`) with respect to
`Matrix.Norms.Frobenius` at every matrix whose first two columns are linearly independent. -/
theorem contDiffAt_gsSO3_of_linearIndependent {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)) (r : ℕ∞ω) :
    ContDiffAt ℝ r gsSO3 M := by
  have hcol_eq (N : Matrix (Fin 3) (Fin 3) ℝ) :
      (fun i : Fin 2 ↦ WithLp.toLp 2 (N.col i.castSucc)) =
        fun i : Fin 2 ↦ colEuclideanCLM i.castSucc N := rfl
  have hcol (i : Fin 2) :
      ContDiffAt ℝ r (fun N : Matrix (Fin 3) (Fin 3) ℝ ↦ colEuclideanCLM i.castSucc N) M :=
    (colEuclideanCLM i.castSucc).contDiff.contDiffAt
  have hli : LinearIndependent ℝ (fun i : Fin 2 ↦ colEuclideanCLM i.castSucc M) :=
    linearIndependent_toLp_col_castSucc hM
  have hgs (j : Fin 2) : ContDiffAt ℝ r (fun N ↦ gsSO3Frame N j) M := by
    simpa only [gsSO3Frame, hcol_eq] using
      ContDiffAt.gramSchmidtNormed j (fun i _ ↦ hcol i) (hli.linearIndepOn _)
  have hcomp : gsSO3 = (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame p.1.ofLp p.2.ofLp) ∘
      (fun N ↦ (gsSO3Frame N 0, gsSO3Frame N 1)) := funext gsSO3_eq_ofFrame
  rw [hcomp]
  exact contDiff_ofFrame_euclideanSpace.contDiffAt.comp M ((hgs 0).prodMk (hgs 1))

/-- `Matrix.gsSO3` is `C^r` smooth (with respect to `Matrix.Norms.Frobenius`) at every matrix
with nonzero determinant. -/
theorem contDiffAt_gsSO3_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    (r : ℕ∞ω) : ContDiffAt ℝ r gsSO3 M :=
  contDiffAt_gsSO3_of_linearIndependent (linearIndependent_col_castSucc_of_det_ne_zero hM) r

/-- `Matrix.gsSO3` is `C^r` smooth (with respect to `Matrix.Norms.Frobenius`) at every matrix
with strictly positive determinant. -/
theorem contDiffAt_gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) (r : ℕ∞ω) :
    ContDiffAt ℝ r gsSO3 M :=
  contDiffAt_gsSO3_of_det_ne_zero hM.ne' r

/-- `Matrix.gsSO3` is `C^r` smooth (with respect to `Matrix.Norms.Frobenius`) on the
nonsingular locus `{M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0}`. -/
theorem contDiffOn_gsSO3_of_det_ne_zero (r : ℕ∞ω) :
    ContDiffOn ℝ r gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} := fun _ hM ↦
  (contDiffAt_gsSO3_of_det_ne_zero hM r).contDiffWithinAt

/-- `Matrix.gsSO3` is `C^r` smooth (with respect to `Matrix.Norms.Frobenius`) on the
positive-determinant domain `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`. -/
theorem contDiffOn_gsSO3 (r : ℕ∞ω) :
    ContDiffOn ℝ r gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det} := fun _ hM ↦
  (contDiffAt_gsSO3 hM r).contDiffWithinAt

/-- `Matrix.gsSO3` is Fréchet differentiable (with respect to `Matrix.Norms.Frobenius`) at every
matrix with strictly positive determinant. -/
theorem differentiableAt_gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    DifferentiableAt ℝ gsSO3 M :=
  (contDiffAt_gsSO3 hM 1).differentiableAt one_ne_zero

/-- `Matrix.gsSO3` is Fréchet differentiable (with respect to `Matrix.Norms.Frobenius`) on
`{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`. -/
theorem differentiableOn_gsSO3 :
    DifferentiableOn ℝ gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det} :=
  (contDiffOn_gsSO3 1).differentiableOn one_ne_zero

/-- `Matrix.gsSO3` is locally Lipschitz (with respect to `Matrix.Norms.Frobenius`) on the set
of matrices with linearly independent first two columns. -/
theorem locallyLipschitzOn_gsSO3_of_linearIndependent :
    LocallyLipschitzOn
      {M : Matrix (Fin 3) (Fin 3) ℝ | LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)}
      gsSO3 := by
  intro M hM
  obtain ⟨K, t, ht, hlip⟩ := (contDiffAt_gsSO3_of_linearIndependent hM 1).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

/-- `Matrix.gsSO3` is locally Lipschitz (with respect to `Matrix.Norms.Frobenius`) on the
nonsingular locus `{M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0}`. -/
theorem locallyLipschitzOn_gsSO3_of_det_ne_zero :
    LocallyLipschitzOn {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} gsSO3 :=
  locallyLipschitzOn_gsSO3_of_linearIndependent.mono fun _ hM ↦
    linearIndependent_col_castSucc_of_det_ne_zero hM

/-- `Matrix.gsSO3` is locally Lipschitz (with respect to `Matrix.Norms.Frobenius`) on
`{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`. -/
theorem locallyLipschitzOn_gsSO3 :
    LocallyLipschitzOn {M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det} gsSO3 :=
  locallyLipschitzOn_gsSO3_of_det_ne_zero.mono fun _ hM ↦ hM.ne'

end FrobeniusNorm

/-- `Matrix.gsSO3` is continuous at every matrix whose first two columns are linearly
independent (with respect to the canonical matrix topology). -/
theorem continuousAt_gsSO3_of_linearIndependent {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)) :
    ContinuousAt gsSO3 M := by
  open scoped Matrix.Norms.Frobenius in
  exact (contDiffAt_gsSO3_of_linearIndependent hM 0).continuousAt

/-- `Matrix.gsSO3` is continuous at every matrix with strictly positive determinant. -/
theorem continuousAt_gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    ContinuousAt gsSO3 M :=
  continuousAt_gsSO3_of_linearIndependent (linearIndependent_col_castSucc_of_det_ne_zero hM.ne')

/-- `Matrix.gsSO3` is continuous on `{M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0}`. -/
theorem continuousOn_gsSO3_of_det_ne_zero :
    ContinuousOn gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} := fun _ hM ↦
  (continuousAt_gsSO3_of_linearIndependent
    (linearIndependent_col_castSucc_of_det_ne_zero hM)).continuousWithinAt

/-- `Matrix.gsSO3` is continuous on `{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}`. -/
theorem continuousOn_gsSO3 :
    ContinuousOn gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det} := fun _ hM ↦
  (continuousAt_gsSO3 hM).continuousWithinAt

end SmoothnessAndLipschitz

/-! ### 4. Boundary Singularity and Non-Extendability -/

section NonExtendability

private lemma det_eq_cross_dot (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.det = (M.col 0 ⨯₃ M.col 1) ⬝ᵥ M.col 2 := by
  rw [Matrix.det_fin_three, dotProduct, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.col_apply]
  change _ =
    (M 1 0 * M 2 1 - M 2 0 * M 1 1) * M 0 2 +
      (M 2 0 * M 0 1 - M 0 0 * M 2 1) * M 1 2 +
      (M 0 0 * M 1 1 - M 1 0 * M 0 1) * M 2 2
  ring

private noncomputable def matrixOfCols (c₀ c₁ c₂ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![c₀, c₁, c₂])ᵀ

private lemma matrixOfCols_col_zero (c₀ c₁ c₂ : Fin 3 → ℝ) :
    (matrixOfCols c₀ c₁ c₂).col 0 = c₀ := rfl

private lemma matrixOfCols_col_one (c₀ c₁ c₂ : Fin 3 → ℝ) :
    (matrixOfCols c₀ c₁ c₂).col 1 = c₁ := rfl

private lemma matrixOfCols_col_two (c₀ c₁ c₂ : Fin 3 → ℝ) :
    (matrixOfCols c₀ c₁ c₂).col 2 = c₂ := rfl

private lemma matrixOfCols_cols (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixOfCols (M.col 0) (M.col 1) (M.col 2) = M := by
  ext i j
  fin_cases j <;> rfl

private lemma det_matrixOfCols (c₀ c₁ c₂ : Fin 3 → ℝ) :
    (matrixOfCols c₀ c₁ c₂).det = (c₀ ⨯₃ c₁) ⬝ᵥ c₂ := by
  rw [det_eq_cross_dot, matrixOfCols_col_zero, matrixOfCols_col_one, matrixOfCols_col_two]

private lemma continuous_matrixOfCols {c₀ c₁ c₂ : ℝ → Fin 3 → ℝ}
    (h₀ : Continuous c₀) (h₁ : Continuous c₁) (h₂ : Continuous c₂) :
    Continuous fun t ↦ matrixOfCols (c₀ t) (c₁ t) (c₂ t) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases j
  · exact (continuous_apply i).comp h₀
  · exact (continuous_apply i).comp h₁
  · exact (continuous_apply i).comp h₂

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  change 0 < (WithLp.toLp 2 v).ofLp ⬝ᵥ (WithLp.toLp 2 v).ofLp
  rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h))

private lemma unitSmul_smul_pos {t : ℝ} (ht : 0 < t) (v : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (t • v)‖⁻¹ • (t • v) = ‖WithLp.toLp 2 v‖⁻¹ • v := by
  have hnorm_t : ‖WithLp.toLp 2 (t • v)‖ = t * ‖WithLp.toLp 2 v‖ := by
    change ‖t • WithLp.toLp 2 v‖ = _
    rw [norm_smul_of_nonneg ht.le]
  rw [hnorm_t, smul_smul]
  congr 1
  by_cases hn : ‖WithLp.toLp 2 v‖ = 0 <;> field_simp [ht.ne', hn]

private lemma gsSO3_col_zero (c₀ c₁ c₂ : Fin 3 → ℝ) :
    (gsSO3 (matrixOfCols c₀ c₁ c₂)).col 0 = ‖WithLp.toLp 2 c₀‖⁻¹ • c₀ := by
  have hf0 : InnerProductSpace.gramSchmidt ℝ
      (fun i : Fin 2 ↦ WithLp.toLp 2 ((matrixOfCols c₀ c₁ c₂).col i.castSucc)) 0 =
      WithLp.toLp 2 c₀ := by
    rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ
      (fun i : Fin 2 ↦ WithLp.toLp 2 ((matrixOfCols c₀ c₁ c₂).col i.castSucc)) 0).symm]
    simp [show Finset.Iio (0 : Fin 2) = ∅ from by decide, matrixOfCols_col_zero]
  have hcol0 : (gsSO3 (matrixOfCols c₀ c₁ c₂)).col 0 =
      (gsSO3Frame (matrixOfCols c₀ c₁ c₂) 0).ofLp := by
    rw [gsSO3_eq_ofFrame, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero]
  rw [hcol0]
  dsimp [gsSO3Frame]
  rw [InnerProductSpace.gramSchmidtNormed, hf0]
  rfl

private lemma gsSO3_col_one_of_orth {c₀ w c₂ : Fin 3 → ℝ} (α : ℝ)
    (hc₀ : c₀ ≠ 0) (horth : c₀ ⬝ᵥ w = 0) :
    (gsSO3 (matrixOfCols c₀ (α • c₀ + w) c₂)).col 1 = ‖WithLp.toLp 2 w‖⁻¹ • w := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ WithLp.toLp 2 ((matrixOfCols c₀ (α • c₀ + w) c₂).col i.castSucc)
  have hf0_raw : InnerProductSpace.gramSchmidt ℝ f 0 = WithLp.toLp 2 c₀ := by
    rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ f 0).symm]
    simp [f, show Finset.Iio (0 : Fin 2) = ∅ from by decide, matrixOfCols_col_zero]
  have hf1_val : f 1 = α • WithLp.toLp 2 c₀ + WithLp.toLp 2 w := by
    apply WithLp.ofLp_injective; simp [f, matrixOfCols_col_one]
  have hne : ‖WithLp.toLp 2 c₀‖ ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hc₀ (congrArg WithLp.ofLp h))
  have hinner_w : ⟪WithLp.toLp 2 c₀, WithLp.toLp 2 w⟫ = 0 := by
    rw [← dotProduct_ofLp_eq_inner]
    exact horth
  have hf1_raw : InnerProductSpace.gramSchmidt ℝ f 1 = WithLp.toLp 2 w := by
    have hformula := eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ f 1).symm
    have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [hIio, Finset.sum_singleton, hf0_raw, hf1_val, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hinner_w, add_zero] at hformula
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hformula
    rw [mul_div_cancel_right₀ _ hne, add_sub_cancel_left] at hformula
    exact hformula
  have hcol1 : (gsSO3 (matrixOfCols c₀ (α • c₀ + w) c₂)).col 1 =
      (gsSO3Frame (matrixOfCols c₀ (α • c₀ + w) c₂) 1).ofLp := by
    rw [gsSO3_eq_ofFrame, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one]
  rw [hcol1]
  dsimp [gsSO3Frame]
  change (InnerProductSpace.gramSchmidtNormed ℝ f 1).ofLp = _
  rw [InnerProductSpace.gramSchmidtNormed, hf1_raw]
  rfl

private lemma exists_cross_ne_zero_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ∃ e : Fin 3 → ℝ, v ⨯₃ e ≠ 0 := by
  by_contra! hall
  have h0 : (v ⨯₃ Pi.single 0 1) 1 = 0 := congrFun (hall _) 1
  have h1 : (v ⨯₃ Pi.single 1 1) 2 = 0 := congrFun (hall _) 2
  have h2 : (v ⨯₃ Pi.single 2 1) 0 = 0 := congrFun (hall _) 0
  have hv0 : v 0 = 0 := by simpa [cross_apply] using h1
  have hv1 : v 1 = 0 := by simpa [cross_apply] using h2
  have hv2 : v 2 = 0 := by simpa [cross_apply] using h0
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

private lemma unit_smul_ne_of_dot_zero {u v : Fin 3 → ℝ} (hu : u ≠ 0) (huv : u ⬝ᵥ v = 0) :
    ‖WithLp.toLp 2 u‖⁻¹ • u ≠ ‖WithLp.toLp 2 v‖⁻¹ • v := by
  intro h
  have hdot := congrArg (fun x ↦ u ⬝ᵥ x) h
  rw [dotProduct_smul, dotProduct_smul, huv, smul_zero, smul_eq_mul] at hdot
  have hu_norm : 0 < ‖WithLp.toLp 2 u‖ :=
    norm_pos_iff.mpr fun hz ↦ hu (congrArg WithLp.ofLp hz)
  have hpos : 0 < ‖WithLp.toLp 2 u‖⁻¹ * (u ⬝ᵥ u) :=
    mul_pos (inv_pos.mpr hu_norm) (dotProduct_self_pos_of_ne_zero hu)
  linarith

private lemma not_tendsto_of_two_families {M₀ L : Matrix (Fin 3) (Fin 3) ℝ}
    (A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hA_cont : Continuous A) (hA0 : A 0 = M₀) (hA_pos : ∀ t > 0, 0 < (A t).det)
    (hB_cont : Continuous B) (hB0 : B 0 = M₀) (hB_pos : ∀ t > 0, 0 < (B t).det)
    (j : Fin 3) {c₁ c₂ : Fin 3 → ℝ} (hne : c₁ ≠ c₂)
    (hc₁ : ∀ t > 0, (gsSO3 (A t)).col j = c₁)
    (hc₂ : ∀ t > 0, (gsSO3 (B t)).col j = c₂) :
    ¬ Filter.Tendsto gsSO3 (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) (𝓝 L) := by
  intro hL
  have hproj : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.col j) :=
    continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i)
  have htendA : Filter.Tendsto A (𝓝[>] (0 : ℝ))
      (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) :=
    Filter.tendsto_inf.mpr
      ⟨(hA0 ▸ (hA_cont.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
       Filter.tendsto_principal.mpr (Filter.Eventually.mono self_mem_nhdsWithin hA_pos)⟩
  have htendB : Filter.Tendsto B (𝓝[>] (0 : ℝ))
      (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) :=
    Filter.tendsto_inf.mpr
      ⟨(hB0 ▸ (hB_cont.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
       Filter.tendsto_principal.mpr (Filter.Eventually.mono self_mem_nhdsWithin hB_pos)⟩
  have hlimA : Filter.Tendsto (fun t ↦ (gsSO3 (A t)).col j) (𝓝[>] (0 : ℝ)) (𝓝 (L.col j)) :=
    (hproj.continuousAt.tendsto.comp hL).comp htendA
  have hlimB : Filter.Tendsto (fun t ↦ (gsSO3 (B t)).col j) (𝓝[>] (0 : ℝ)) (𝓝 (L.col j)) :=
    (hproj.continuousAt.tendsto.comp hL).comp htendB
  have hconstA : Filter.Tendsto (fun t ↦ (gsSO3 (A t)).col j) (𝓝[>] (0 : ℝ)) (𝓝 c₁) :=
    tendsto_const_nhds.congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hc₁ t ht).symm)
  have hconstB : Filter.Tendsto (fun t ↦ (gsSO3 (B t)).col j) (𝓝[>] (0 : ℝ)) (𝓝 c₂) :=
    tendsto_const_nhds.congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hc₂ t ht).symm)
  exact hne
    ((tendsto_nhds_unique hlimA hconstA).symm.trans (tendsto_nhds_unique hlimB hconstB))

private lemma exists_orth_pair_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ∃ p q : Fin 3 → ℝ, p ≠ 0 ∧ q ≠ 0 ∧ p ⬝ᵥ q = 0 ∧ p ⬝ᵥ v = 0 ∧ q ⬝ᵥ v = 0 ∧
      p ⨯₃ q = (p ⬝ᵥ p) • v := by
  obtain ⟨e, he⟩ := exists_cross_ne_zero_of_ne_zero hv
  let p := v ⨯₃ e
  let q := v ⨯₃ p
  have hpv : p ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_self_cross v e
  have hqv : q ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_self_cross v p
  have hpq : p ⬝ᵥ q = 0 := dot_cross_self v p
  have hp_pos : 0 < p ⬝ᵥ p := dotProduct_self_pos_of_ne_zero he
  have hcross_pq : p ⨯₃ q = (p ⬝ᵥ p) • v := by
    dsimp [q]
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm v p, hpv, zero_smul, sub_zero]
  have hq : q ≠ 0 := fun hq0 ↦ by
    have h0 : p ⨯₃ q = 0 := by simp [hq0]
    rw [hcross_pq, smul_eq_zero] at h0
    exact hp_pos.ne' (h0.resolve_right hv)
  exact ⟨p, q, he, hq, hpq, hpv, hqv, hcross_pq⟩

private lemma not_tendsto_gsSO3_case_A2 {M₀ L : Matrix (Fin 3) (Fin 3) ℝ}
    (hu₀ : M₀.col 0 = 0) (hcross : M₀.col 1 ⨯₃ M₀.col 2 = 0) :
    ¬ Filter.Tendsto gsSO3 (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) (𝓝 L) := by
  let u₁ := M₀.col 1
  let u₂ := M₀.col 2
  have hex : ∃ p q : Fin 3 → ℝ, p ≠ 0 ∧ q ≠ 0 ∧ p ⬝ᵥ q = 0 ∧
      u₁ ⨯₃ (p ⨯₃ q) = 0 ∧ 0 ≤ u₂ ⬝ᵥ (p ⨯₃ q) := by
    by_cases hu₁₂ : u₁ = 0 ∧ u₂ = 0
    · refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hu₁₂.1, hu₁₂.2, dotProduct, Fin.sum_univ_three]
    · by_cases h1 : u₁ ≠ 0
      · obtain ⟨p₀, q₀, hp₀_ne, hq₀_ne, hpq_dot, _, _, hcross_pq⟩ :=
          exists_orth_pair_of_ne_zero h1
        have hu₁_pq : u₁ ⨯₃ (p₀ ⨯₃ q₀) = 0 := by
          rw [hcross_pq, map_smul, cross_self, smul_zero]
        let s : ℝ := if 0 ≤ u₂ ⬝ᵥ (p₀ ⨯₃ q₀) then 1 else -1
        refine ⟨s • p₀, q₀, ?_, hq₀_ne, ?_, ?_, ?_⟩
        · intro h
          rcases smul_eq_zero.mp h with hs | hp
          · dsimp [s] at hs; split_ifs at hs <;> norm_num at hs
          · exact hp₀_ne hp
        · rw [smul_dotProduct, hpq_dot, smul_zero]
        · simp only [map_smul, LinearMap.smul_apply, hu₁_pq, smul_zero]
        · simp only [map_smul, LinearMap.smul_apply, dotProduct_smul]
          dsimp [s]; split_ifs with h
          · simpa using h
          · simpa using neg_nonneg.mpr (le_of_not_ge h)
      · have hu₁_0 : u₁ = 0 := not_ne_iff.mp h1
        have hu₂_ne : u₂ ≠ 0 := (not_and_or.mp hu₁₂).resolve_left h1
        obtain ⟨p₀, q₀, hp₀_ne, hq₀_ne, hpq_dot, _, _, _⟩ :=
          exists_orth_pair_of_ne_zero hu₂_ne
        let s : ℝ := if 0 ≤ u₂ ⬝ᵥ (p₀ ⨯₃ q₀) then 1 else -1
        refine ⟨s • p₀, q₀, ?_, hq₀_ne, ?_, ?_, ?_⟩
        · intro h
          rcases smul_eq_zero.mp h with hs | hp
          · dsimp [s] at hs; split_ifs at hs <;> norm_num at hs
          · exact hp₀_ne hp
        · rw [smul_dotProduct, hpq_dot, smul_zero]
        · simp [hu₁_0]
        · simp only [map_smul, LinearMap.smul_apply, dotProduct_smul]
          dsimp [s]; split_ifs with h
          · simpa using h
          · simpa using neg_nonneg.mpr (le_of_not_ge h)
  obtain ⟨p, q, hp_ne, hq_ne, hpq, hu₁_pq, hnonneg⟩ := hex
  let r := p ⨯₃ q
  have hr_ne : r ≠ 0 := by
    refine crossProduct_ne_zero_iff_linearIndependent.mpr ?_
    rw [LinearIndependent.pair_iff' hp_ne]
    intro a ha
    have hdot := congrArg (fun z ↦ p ⬝ᵥ z) ha
    rw [dotProduct_smul, hpq, smul_eq_mul, mul_eq_zero] at hdot
    have ha0 : a = 0 := hdot.resolve_right (dotProduct_self_pos_of_ne_zero hp_ne).ne'
    rw [ha0, zero_smul] at ha
    exact absurd ha.symm hq_ne
  have hr_pos : 0 < r ⬝ᵥ r := dotProduct_self_pos_of_ne_zero hr_ne
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ matrixOfCols (t • p) (u₁ + t • q) (u₂ + t • r)
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ matrixOfCols (t • q) (u₁ + t • (-p)) (u₂ + t • r)
  have hpu1u2 : (p ⨯₃ u₁) ⬝ᵥ u₂ = 0 := by
    rw [dotProduct_comm, triple_product_permutation, hcross, dotProduct_zero]
  have hpu1r : (p ⨯₃ u₁) ⬝ᵥ r = 0 := by
    rw [dotProduct_comm, triple_product_permutation, hu₁_pq, dotProduct_zero]
  have hqu1u2 : (q ⨯₃ u₁) ⬝ᵥ u₂ = 0 := by
    rw [dotProduct_comm, triple_product_permutation, hcross, dotProduct_zero]
  have hqu1r : (q ⨯₃ u₁) ⬝ᵥ r = 0 := by
    rw [dotProduct_comm, triple_product_permutation, hu₁_pq, dotProduct_zero]
  refine not_tendsto_of_two_families A B
    (continuous_matrixOfCols (continuous_id.smul continuous_const)
      (continuous_const.add (continuous_id.smul continuous_const))
      (continuous_const.add (continuous_id.smul continuous_const)))
    (by dsimp [A]; simp only [zero_smul, add_zero]; rw [← hu₀]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [A]
      rw [det_matrixOfCols, map_smul, LinearMap.smul_apply, map_add, map_smul, smul_dotProduct,
        add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, hpu1u2, hpu1r, dotProduct_comm r u₂]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
      have h1 : 0 < t ^ 2 * (u₂ ⬝ᵥ r + t * (r ⬝ᵥ r)) :=
        mul_pos (sq_pos_of_pos ht) (add_pos_of_nonneg_of_pos hnonneg (mul_pos ht hr_pos))
      dsimp [r] at h1
      nlinarith)
    (continuous_matrixOfCols (continuous_id.smul continuous_const)
      (continuous_const.add (continuous_id.smul continuous_const))
      (continuous_const.add (continuous_id.smul continuous_const)))
    (by dsimp [B]; simp only [zero_smul, add_zero]; rw [← hu₀]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [B]
      rw [det_matrixOfCols, map_smul, LinearMap.smul_apply, map_add, map_smul, map_neg,
        cross_anticomm q p, smul_dotProduct, add_dotProduct, dotProduct_add,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        hqu1u2, hqu1r, dotProduct_comm r u₂]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
      have h1 : 0 < t ^ 2 * (u₂ ⬝ᵥ r + t * (r ⬝ᵥ r)) :=
        mul_pos (sq_pos_of_pos ht) (add_pos_of_nonneg_of_pos hnonneg (mul_pos ht hr_pos))
      dsimp [r] at h1
      nlinarith)
    0 (unit_smul_ne_of_dot_zero hp_ne hpq)
    (fun t ht ↦ by dsimp [A]; rw [gsSO3_col_zero, unitSmul_smul_pos ht])
    (fun t ht ↦ by dsimp [B]; rw [gsSO3_col_zero, unitSmul_smul_pos ht])

private lemma not_tendsto_gsSO3_case_A1 {M₀ L : Matrix (Fin 3) (Fin 3) ℝ}
    (hu₀ : M₀.col 0 = 0) (hcross : M₀.col 1 ⨯₃ M₀.col 2 ≠ 0) :
    ¬ Filter.Tendsto gsSO3 (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) (𝓝 L) := by
  let u₁ := M₀.col 1
  let u₂ := M₀.col 2
  let w₀ := u₁ ⨯₃ u₂
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ hcross (by simp [u₁, h])
  have hdot0 : w₀ ⬝ᵥ u₁ = 0 := by simp [w₀, dotProduct_comm]
  have hw₀_pos : 0 < w₀ ⬝ᵥ w₀ := dotProduct_self_pos_of_ne_zero hcross
  have hw₁_ne : w₀ + u₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun z ↦ w₀ ⬝ᵥ z) h
    rw [dotProduct_add, hdot0, add_zero, dotProduct_zero] at this
    linarith
  have hne_cols : ‖WithLp.toLp 2 w₀‖⁻¹ • w₀ ≠ ‖WithLp.toLp 2 (w₀ + u₁)‖⁻¹ • (w₀ + u₁) := by
    intro h
    have hdot := congrArg (fun z ↦ u₁ ⬝ᵥ z) h
    rw [dotProduct_smul, dotProduct_smul, dotProduct_comm u₁ w₀, hdot0, smul_zero,
      dotProduct_add, dotProduct_comm u₁ w₀, hdot0, zero_add, smul_eq_mul] at hdot
    have hu₁_pos : 0 < u₁ ⬝ᵥ u₁ := dotProduct_self_pos_of_ne_zero hu₁_ne
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (w₀ + u₁)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr fun h ↦ hw₁_ne (congrArg WithLp.ofLp h))
    nlinarith
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ matrixOfCols (t • w₀) u₁ u₂
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ matrixOfCols (t • (w₀ + u₁)) u₁ u₂
  refine not_tendsto_of_two_families A B
    (continuous_matrixOfCols (continuous_id.smul continuous_const)
      continuous_const continuous_const)
    (by dsimp [A]; rw [zero_smul, ← hu₀]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [A]
      rw [det_matrixOfCols, map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_comm _ u₂,
        triple_product_permutation, smul_eq_mul]
      exact mul_pos ht hw₀_pos)
    (continuous_matrixOfCols (continuous_id.smul continuous_const)
      continuous_const continuous_const)
    (by dsimp [B]; rw [zero_smul, ← hu₀]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [B]
      rw [det_matrixOfCols, map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_comm _ u₂,
        triple_product_permutation, add_dotProduct, dotProduct_comm u₁ w₀,
        show (u₁ ⨯₃ u₂) ⬝ᵥ u₁ = 0 from dotProduct_comm (u₁ ⨯₃ u₂) u₁ ▸ dot_self_cross u₁ u₂,
        add_zero, smul_eq_mul]
      exact mul_pos ht hw₀_pos)
    0 hne_cols
    (fun t ht ↦ by dsimp [A]; rw [gsSO3_col_zero, unitSmul_smul_pos ht])
    (fun t ht ↦ by dsimp [B]; rw [gsSO3_col_zero, unitSmul_smul_pos ht]; rfl)

private lemma not_tendsto_gsSO3_case_B2 {M₀ L : Matrix (Fin 3) (Fin 3) ℝ}
    (hu₀ : M₀.col 0 ≠ 0) {α : ℝ} (hu₁_eq : M₀.col 1 = α • M₀.col 0)
    (hcross : M₀.col 0 ⨯₃ M₀.col 2 = 0) :
    ¬ Filter.Tendsto gsSO3 (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) (𝓝 L) := by
  let u₀ := M₀.col 0
  let u₁ := M₀.col 1
  let u₂ := M₀.col 2
  have hu₁' : u₁ = α • u₀ := hu₁_eq
  obtain ⟨p, q, hp_ne, _, hpq, hpu₀, hqu₀, hcross_pq⟩ := exists_orth_pair_of_ne_zero hu₀
  have hup : u₀ ⬝ᵥ p = 0 := dotProduct_comm u₀ p ▸ hpu₀
  have huq : u₀ ⬝ᵥ q = 0 := dotProduct_comm u₀ q ▸ hqu₀
  have hp_pos : 0 < p ⬝ᵥ p := dotProduct_self_pos_of_ne_zero hp_ne
  have hu₀_pos : 0 < u₀ ⬝ᵥ u₀ := dotProduct_self_pos_of_ne_zero hu₀
  have hpu2 : (u₀ ⨯₃ p) ⬝ᵥ u₂ = 0 := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm u₀ u₂, hcross, neg_zero, dotProduct_zero]
  have hqu2 : (u₀ ⨯₃ q) ⬝ᵥ u₂ = 0 := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm u₀ u₂, hcross, neg_zero, dotProduct_zero]
  have hu₀pq : (u₀ ⨯₃ p) ⬝ᵥ q = (p ⬝ᵥ p) * (u₀ ⬝ᵥ u₀) := by
    rw [dotProduct_comm, triple_product_permutation, hcross_pq, dotProduct_smul, smul_eq_mul,
      mul_comm]
  have hu₀qp : (u₀ ⨯₃ q) ⬝ᵥ (-p) = (p ⬝ᵥ p) * (u₀ ⬝ᵥ u₀) := by
    rw [dotProduct_neg, dotProduct_comm, triple_product_permutation, ← cross_anticomm p q,
      dotProduct_neg, neg_neg, hcross_pq, dotProduct_smul, smul_eq_mul, mul_comm]
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ matrixOfCols u₀ (u₁ + t • p) (u₂ + t • q)
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ matrixOfCols u₀ (u₁ + t • q) (u₂ + t • (-p))
  refine not_tendsto_of_two_families A B
    (continuous_matrixOfCols continuous_const
      (continuous_const.add (continuous_id.smul continuous_const))
      (continuous_const.add (continuous_id.smul continuous_const)))
    (by dsimp [A]; simp only [zero_smul, add_zero]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [A]
      rw [det_matrixOfCols, hu₁', map_add, map_smul, cross_self, smul_zero, zero_add,
        map_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, hpu2, zero_add, hu₀pq,
        smul_eq_mul, smul_eq_mul]
      exact mul_pos ht (mul_pos ht (mul_pos hp_pos hu₀_pos)))
    (continuous_matrixOfCols continuous_const
      (continuous_const.add (continuous_id.smul continuous_const))
      (continuous_const.add (continuous_id.smul continuous_const)))
    (by dsimp [B]; simp only [zero_smul, add_zero]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [B]
      rw [det_matrixOfCols, hu₁', map_add, map_smul, cross_self, smul_zero, zero_add,
        map_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, hqu2, zero_add, hu₀qp,
        smul_eq_mul, smul_eq_mul]
      exact mul_pos ht (mul_pos ht (mul_pos hp_pos hu₀_pos)))
    1 (unit_smul_ne_of_dot_zero hp_ne hpq)
    (fun t ht ↦ by
      dsimp [A]
      rw [hu₁', gsSO3_col_one_of_orth α hu₀ (by rw [dotProduct_smul, hup, smul_zero]),
        unitSmul_smul_pos ht])
    (fun t ht ↦ by
      dsimp [B]
      rw [hu₁', gsSO3_col_one_of_orth α hu₀ (by rw [dotProduct_smul, huq, smul_zero]),
        unitSmul_smul_pos ht])

private lemma not_tendsto_gsSO3_case_B1 {M₀ L : Matrix (Fin 3) (Fin 3) ℝ}
    (hu₀ : M₀.col 0 ≠ 0) {α : ℝ} (hu₁_eq : M₀.col 1 = α • M₀.col 0)
    (hcross : M₀.col 0 ⨯₃ M₀.col 2 ≠ 0) :
    ¬ Filter.Tendsto gsSO3 (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) (𝓝 L) := by
  let u₀ := M₀.col 0
  let u₁ := M₀.col 1
  let u₂ := M₀.col 2
  have hu₁' : u₁ = α • u₀ := hu₁_eq
  let z := u₀ ⨯₃ u₂
  let wA := -z
  let wB := -z + u₀ ⨯₃ z
  have huz : u₀ ⬝ᵥ z = 0 := dot_self_cross u₀ u₂
  have hu_wA : u₀ ⬝ᵥ wA = 0 := by simp [wA, huz]
  have hu_wB : u₀ ⬝ᵥ wB = 0 := by simp [wB, huz]
  have hz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hcross
  have hwB_ne : wB ≠ 0 := fun h ↦ by
    have hz0 := congrArg (fun x ↦ z ⬝ᵥ x) h
    rw [dotProduct_zero, dotProduct_add, dotProduct_neg, dot_cross_self, add_zero, neg_eq_zero]
      at hz0
    exact hz_pos.ne' hz0
  have huxz_ne : u₀ ⨯₃ z ≠ 0 := fun h ↦ by
    have h1 : z ⨯₃ (u₀ ⨯₃ z) = 0 := by rw [h, map_zero]
    rw [cross_cross_eq_smul_sub_smul', huz, zero_smul, sub_zero, smul_eq_zero] at h1
    exact hz_pos.ne' (h1.resolve_right hu₀)
  have huxz_pos : 0 < (u₀ ⨯₃ z) ⬝ᵥ (u₀ ⨯₃ z) := dotProduct_self_pos_of_ne_zero huxz_ne
  have hne_cols : ‖WithLp.toLp 2 wA‖⁻¹ • wA ≠ ‖WithLp.toLp 2 wB‖⁻¹ • wB := by
    intro h
    have hdot := congrArg (fun x ↦ (u₀ ⨯₃ z) ⬝ᵥ x) h
    rw [dotProduct_smul, dotProduct_smul, dotProduct_neg, dotProduct_comm (u₀ ⨯₃ z) z,
      dot_cross_self, neg_zero, smul_zero, dotProduct_add, dotProduct_neg,
      dotProduct_comm (u₀ ⨯₃ z) z, dot_cross_self, neg_zero, zero_add, smul_eq_mul] at hdot
    have hnorm_pos : 0 < ‖WithLp.toLp 2 wB‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr fun h ↦ hwB_ne (congrArg WithLp.ofLp h))
    nlinarith
  have hzu2 : (u₀ ⨯₃ (-z)) ⬝ᵥ u₂ = z ⬝ᵥ z := by
    rw [map_neg, neg_dotProduct, dotProduct_comm, triple_product_permutation,
      triple_product_permutation, ← cross_anticomm u₀ u₂, dotProduct_neg, neg_neg]
  have huxzu2 : (u₀ ⨯₃ (u₀ ⨯₃ z)) ⬝ᵥ u₂ = 0 := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm u₀ u₂, dotProduct_neg, dotProduct_comm,
      show u₀ ⨯₃ u₂ = z from rfl, dot_cross_self, neg_zero]
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ matrixOfCols u₀ (u₁ + t • wA) u₂
  let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ matrixOfCols u₀ (u₁ + t • wB) u₂
  refine not_tendsto_of_two_families A B
    (continuous_matrixOfCols continuous_const
      (continuous_const.add (continuous_id.smul continuous_const)) continuous_const)
    (by dsimp [A]; rw [zero_smul, add_zero]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [A]
      rw [det_matrixOfCols, hu₁', map_add, map_smul, cross_self, smul_zero, zero_add,
        map_smul, smul_dotProduct, hzu2, smul_eq_mul]
      exact mul_pos ht hz_pos)
    (continuous_matrixOfCols continuous_const
      (continuous_const.add (continuous_id.smul continuous_const)) continuous_const)
    (by dsimp [B]; rw [zero_smul, add_zero]; exact matrixOfCols_cols M₀)
    (fun t ht ↦ by
      dsimp [B]
      rw [det_matrixOfCols, hu₁', map_add, map_smul, cross_self, smul_zero, zero_add,
        map_smul, smul_dotProduct, show wB = -z + u₀ ⨯₃ z from rfl, map_add, add_dotProduct,
        hzu2, huxzu2, add_zero, smul_eq_mul]
      exact mul_pos ht hz_pos)
    1 hne_cols
    (fun t ht ↦ by
      dsimp [A]
      rw [hu₁', gsSO3_col_one_of_orth α hu₀ (by rw [dotProduct_smul, hu_wA, smul_zero]),
        unitSmul_smul_pos ht])
    (fun t ht ↦ by
      dsimp [B]
      rw [hu₁', gsSO3_col_one_of_orth α hu₀ (by rw [dotProduct_smul, hu_wB, smul_zero]),
        unitSmul_smul_pos ht])

/-- If the first two columns of `M : Matrix (Fin 3) (Fin 3) ℝ` are not linearly independent,
then `M.det = 0`. -/
theorem det_eq_zero_of_not_linearIndependent {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ¬ LinearIndependent ℝ (fun i : Fin 2 ↦ M.col i.castSucc)) : M.det = 0 :=
  not_ne_iff.mp fun hne ↦ hM (linearIndependent_col_castSucc_of_det_ne_zero hne)

/-- At any matrix `M₀` whose first two columns are linearly dependent, `Matrix.gsSO3` has no
limit along `𝓝[{M | 0 < M.det}] M₀`. -/
theorem not_tendsto_gsSO3_det_pos_of_not_linearIndependent {M₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₀ : ¬ LinearIndependent ℝ (fun i : Fin 2 ↦ M₀.col i.castSucc))
    (L : Matrix (Fin 3) (Fin 3) ℝ) :
    ¬ Filter.Tendsto gsSO3 (𝓝[{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}] M₀) (𝓝 L) := by
  by_cases hu₀ : M₀.col 0 = 0
  · by_cases hcross : M₀.col 1 ⨯₃ M₀.col 2 = 0
    · exact not_tendsto_gsSO3_case_A2 hu₀ hcross
    · exact not_tendsto_gsSO3_case_A1 hu₀ hcross
  · have hpair : ![M₀.col 0, M₀.col 1] = fun i : Fin 2 ↦ M₀.col i.castSucc := by
      ext i k; fin_cases i <;> rfl
    have hli_pair : ¬ LinearIndependent ℝ ![M₀.col 0, M₀.col 1] := by rwa [hpair]
    obtain ⟨α, hα⟩ := not_forall_not.mp ((LinearIndependent.pair_iff' hu₀).not.mp hli_pair)
    by_cases hcross : M₀.col 0 ⨯₃ M₀.col 2 = 0
    · exact not_tendsto_gsSO3_case_B2 hu₀ hα.symm hcross
    · exact not_tendsto_gsSO3_case_B1 hu₀ hα.symm hcross

/-- `Matrix.gsSO3` admits no continuous extension from
`{M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det}` to any matrix `M₀` whose first two columns are
linearly dependent. -/
theorem not_exists_continuousAt_ext_gsSO3_of_not_linearIndependent {M₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₀ : ¬ LinearIndependent ℝ (fun i : Fin 2 ↦ M₀.col i.castSucc)) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Set.EqOn g gsSO3 {M : Matrix (Fin 3) (Fin 3) ℝ | 0 < M.det} ∧ ContinuousAt g M₀ := by
  rintro ⟨g, hEq, hg⟩
  exact not_tendsto_gsSO3_det_pos_of_not_linearIndependent hM₀ (g M₀)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hM ↦ hEq hM))

end NonExtendability

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Positive retraction witness**: the $90^\circ$ rotation about the third axis is a
non-identity element of $\mathrm{SO}(3)$ with strictly positive determinant fixed by
`Matrix.gsSO3`. -/
theorem gsSO3_coordinateRotation_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame ![0, 1, 0] ![-1, 0, 0]
    R ≠ 1 ∧ R ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ 0 < R.det ∧ gsSO3 R = R := by
  intro R
  have hR_ne : R ≠ 1 := fun h1 ↦ by
    have h00 := congrFun (congrFun h1 0) 0
    simp [R, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply] at h00
  have hR_mem : R ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_three]
  exact ⟨hR_ne, hR_mem, by rw [(mem_specialOrthogonalGroup_iff.mp hR_mem).2]; exact zero_lt_one,
    gsSO3_eq_self hR_mem⟩

/-- **Positive off-manifold retraction witness**: an upper-triangular shear-and-scale matrix with
positive determinant `4` does not belong to $\mathrm{SO}(3)$, yet `Matrix.gsSO3` maps it onto the
identity rotation in $\mathrm{SO}(3)$. -/
theorem gsSO3_shear_witness :
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 2 then 1 else 2) else if i = 0 ∧ j = 1 then 1 else 0
    0 < S.det ∧ S ∉ specialOrthogonalGroup (Fin 3) ℝ ∧ gsSO3 S = 1 ∧
      gsSO3 S ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  intro S
  have hdet : S.det = 4 := by
    rw [Matrix.det_fin_three]
    norm_num [S]
  have hnot : S ∉ specialOrthogonalGroup (Fin 3) ℝ := fun hS ↦ by
    have hdet1 := (mem_specialOrthogonalGroup_iff.mp hS).2
    linarith
  have hS_cols :
      S = matrixOfCols ![2, 0, 0] ((1 / 2 : ℝ) • ![2, 0, 0] + ![0, 2, 0]) ![0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, matrixOfCols]
  have hcol0 : (gsSO3 S).col 0 = ![1, 0, 0] := by
    rw [hS_cols, gsSO3_col_zero]
    have hn : ‖WithLp.toLp 2 (![2, 0, 0] : Fin 3 → ℝ)‖ = 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← dotProduct_ofLp_eq_inner]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    rw [hn]
    ext i; fin_cases i <;> simp
  have hcol1 : (gsSO3 S).col 1 = ![0, 1, 0] := by
    have hne : (![2, 0, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
    have horth : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 2, 0] = 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hS_cols, gsSO3_col_one_of_orth (1 / 2) hne horth]
    have hn : ‖WithLp.toLp 2 (![0, 2, 0] : Fin 3 → ℝ)‖ = 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← dotProduct_ofLp_eq_inner]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    rw [hn]
    ext i; fin_cases i <;> simp
  have hf0 : (gsSO3Frame S 0).ofLp = ![1, 0, 0] := by
    simpa [gsSO3_eq_ofFrame] using hcol0
  have hf1 : (gsSO3Frame S 1).ofLp = ![0, 1, 0] := by
    simpa [gsSO3_eq_ofFrame] using hcol1
  have h10 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have h11 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 1 = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have hgs_id : gsSO3 S = 1 := by
    rw [gsSO3_eq_ofFrame, hf0, hf1, ← h10, ← h11]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one
      (A := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (Submonoid.one_mem _)
  exact ⟨by linarith, hnot, hgs_id, hgs_id.symm ▸ Submonoid.one_mem _⟩

/-- **Negative retraction witness (`O(3) \ SO(3)`)**: the orthogonal reflection negating the
third coordinate has determinant `-1`, lies in `O(3) \ SO(3)` (outside `{M | 0 < M.det}`),
and is mapped by `Matrix.gsSO3` to `1 ≠ D` (so the fixed-point property requires `det > 0`). -/
theorem gsSO3_reflection_neg_witness :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    D ∈ orthogonalGroup (Fin 3) ℝ ∧ D.det = -1 ∧ ¬ (0 < D.det) ∧
      D ∉ specialOrthogonalGroup (Fin 3) ℝ ∧ gsSO3 D = 1 ∧ gsSO3 D ≠ D := by
  intro D
  have hD_orth : D ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    dsimp [D]
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hD_det : D.det = -1 := by
    dsimp [D]; rw [det_diagonal, Fin.prod_univ_three]; norm_num
  have hD_not_so : D ∉ specialOrthogonalGroup (Fin 3) ℝ := fun hD ↦ by
    have h1 := (mem_specialOrthogonalGroup_iff.mp hD).2; linarith
  have hcol_eq : (fun i : Fin 2 ↦ WithLp.toLp 2 (D.col i.castSucc)) =
      fun i : Fin 2 ↦ WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ).col i.castSucc) := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [D]
  have hgs_eq : gsSO3 D = 1 := by
    have hframe : gsSO3Frame D = gsSO3Frame 1 := by dsimp [gsSO3Frame]; rw [hcol_eq]
    rw [gsSO3_eq_ofFrame, hframe, ← gsSO3_eq_ofFrame, gsSO3_one]
  have hne : gsSO3 D ≠ D := fun h ↦ by
    have h22 := congrFun (congrFun (hgs_eq ▸ h) 2) 2
    simp [D] at h22; norm_num at h22
  exact ⟨hD_orth, hD_det, by linarith, hD_not_so, hgs_eq, hne⟩

/-- **Singular boundary negative witness**: the zero matrix has determinant `0` and is sent by
`Matrix.gsSO3` to `0 ∉ specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem gsSO3_singular_neg_witness :
    (0 : Matrix (Fin 3) (Fin 3) ℝ).det = 0 ∧
      gsSO3 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ∧
      gsSO3 (0 : Matrix (Fin 3) (Fin 3) ℝ) ∉ specialOrthogonalGroup (Fin 3) ℝ := by
  have h0_gs : gsSO3 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    have hnorm0 (i : Fin 2) : gsSO3Frame (0 : Matrix (Fin 3) (Fin 3) ℝ) i = 0 := by
      dsimp [gsSO3Frame]
      change InnerProductSpace.gramSchmidtNormed ℝ (0 : Fin 2 → EuclideanSpace ℝ (Fin 3)) i = 0
      have hraw : InnerProductSpace.gramSchmidt ℝ
          (0 : Fin 2 → EuclideanSpace ℝ (Fin 3)) i = 0 := by
        induction i using WellFoundedLT.induction with
        | ind n _ =>
          rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ
            (0 : Fin 2 → EuclideanSpace ℝ (Fin 3)) n).symm]
          simp
      simp [InnerProductSpace.gramSchmidtNormed, hraw]
    rw [gsSO3_eq_ofFrame, hnorm0 0, hnorm0 1]
    ext i j
    fin_cases j <;> simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]
  refine ⟨Matrix.det_zero, h0_gs, fun hmem ↦ ?_⟩
  have h1 := (mem_specialOrthogonalGroup_iff.mp hmem).2
  rw [h0_gs, Matrix.det_zero] at h1; norm_num at h1

end Witnesses

end Matrix
