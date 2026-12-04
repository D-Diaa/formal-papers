module

public import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.DiscreteSobolev
public import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.Gradient

/-!
# Gradient Stability, Diffusive Coercivity, and Discrete Poincaré Inequalities

Establishes the mesh-dependent and mesh-uniform functional estimates for Hybrid Mimetic Mixed
(HMM) discretizations on general $d$-dimensional polytopal meshes (`PolytopalMesh`, $d \ge 1$):

1. Unconditional $L^2(\Omega)$ stability of the consistent discrete gradient
   $\|\overline{\nabla}_{\mathcal{D}} q\|_{L^2(\Omega)}^2 \le d\,\|q\|_{1,\mathcal{D}}^2$, and
   stability of the stabilized gradient $\nabla_{\mathcal{D}} q$ under full mesh regularity
   $\mathrm{reg}_{\mathrm{full}}(\mathcal{T}) \le \theta$.
2. Discrete coercivity of $\|\nabla_{\mathcal{D}} q\|_{L^2(\Omega)}^2$ and of symmetric
   uniformly coercive cellwise diffusion forms $\sum_K \int_K \langle \Lambda_K
   \nabla_{\mathcal{D}} q, \nabla_{\mathcal{D}} q\rangle\,dx$ under full regularity.
3. Mesh-uniform discrete Poincaré inequalities for $q \in X_{\mathcal{D},0}$ in every dimension
   $d \ge 1$ (combining `DiscreteSobolev` with $r = 2$ and Hölder's inequality for $d \ge 3$),
   and the stabilized-gradient Poincaré bound under full regularity.

## Main declarations

* `PolytopalMesh.cellMeasure_mul_norm_sq_cellConsistentGrad_le`,
  `PolytopalMesh.consistentGrad_norm_sq_le`, `PolytopalMesh.consistentGrad_norm_le`,
  `PolytopalMesh.stabGrad_norm_sq_le`, `PolytopalMesh.stabGrad_norm_le`.
* `PolytopalMesh.discreteH1NormSq_le_stabGrad`, `PolytopalMesh.discreteH1Norm_le_stabGrad`,
  `PolytopalMesh.discreteH1NormSq_le_symm_stabGrad`.
* `poincareConst`, `poincareConst_pos`, `PolytopalMesh.discreteL2Norm_le_of_intFaceRatio`,
  `exists_uniform_discretePoincare`, `PolytopalMesh.discreteL2Norm_le_stabGrad`,
  `PolytopalMesh.discreteL2NormSq_le_stabGrad`, `exists_uniform_discretePoincare_stabGrad`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti
open scoped ENNReal RealInnerProductSpace


namespace PaperLib.NumericalAnalysis.HybridMimetic

namespace PolytopalMesh

/-! ### 1. Gradient Stability Bounds -/

section GradientStability

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

private lemma cell_face_sum_nonneg (q : M.DiscreteSpace) (K : M.Cell) :
    0 ≤ ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2 :=
  Finset.sum_nonneg fun σ hσ ↦
    mul_nonneg (div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le) (sq_nonneg _)

/-- Cellwise stability bound for the consistent discrete gradient:
$m_K |\overline{\nabla}_K q|^2 \le d \sum_{\sigma \in \mathcal{E}_K}
\frac{m_\sigma}{d_{K\sigma}} (q_K - q_\sigma)^2$. -/
theorem cellMeasure_mul_norm_sq_cellConsistentGrad_le (q : M.DiscreteSpace) (K : M.Cell) :
    M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2 ≤
      (d : ℝ) * ∑ σ ∈ M.cellFaces K,
        (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2 := by
  let H_K : ℝ := ∑ σ ∈ M.cellFaces K,
    (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2
  have hH_nn : 0 ≤ H_K := cell_face_sum_nonneg M q K
  by_cases hzero : M.cellConsistentGrad q K = 0
  · rw [hzero, norm_zero, sq, mul_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg d) hH_nn
  · let g := M.cellConsistentGrad q K
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hzero
    have hlhs_pos : 0 < M.cellMeasure K * ‖g‖ ^ 2 :=
      mul_pos (M.cellMeasure_pos K) (sq_pos_of_pos hg_pos)
    have hinner : M.cellMeasure K * ‖g‖ ^ 2 =
        ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * (q.2 σ - q.1 K) * ⟪M.outNormal K σ, g⟫ := by
      simpa only [g, real_inner_self_eq_norm_sq] using M.inner_cellConsistentGrad q K g
    have hle_sum : M.cellMeasure K * ‖g‖ ^ 2 ≤
        (∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |q.1 K - q.2 σ|) * ‖g‖ := by
      rw [hinner, Finset.sum_mul]
      refine Finset.sum_le_sum fun σ hσ ↦ ?_
      have h1 : M.faceMeasure σ * (q.2 σ - q.1 K) * ⟪M.outNormal K σ, g⟫ ≤
          |M.faceMeasure σ * (q.2 σ - q.1 K) * ⟪M.outNormal K σ, g⟫| := le_abs_self _
      have h2 : |⟪M.outNormal K σ, g⟫| ≤ ‖g‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [M.outNormal_norm K σ hσ, one_mul])
      refine h1.trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (M.faceMeasure_pos σ), abs_sub_comm (q.2 σ) (q.1 K)]
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (M.faceMeasure_pos σ).le (abs_nonneg _))
    let a : M.Face → ℝ := fun σ ↦
      Real.sqrt (M.faceMeasure σ / M.distCellFace K σ) * |q.1 K - q.2 σ|
    let b : M.Face → ℝ := fun σ ↦ Real.sqrt (M.faceMeasure σ * M.distCellFace K σ)
    have hsum_ab : ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |q.1 K - q.2 σ| =
        ∑ σ ∈ M.cellFaces K, a σ * b σ := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hm := (M.faceMeasure_pos σ).le
      have hd := M.distCellFace_pos hσ
      dsimp only [a, b]
      rw [mul_right_comm, ← Real.sqrt_mul (div_nonneg hm hd.le),
        show (M.faceMeasure σ / M.distCellFace K σ) * (M.faceMeasure σ * M.distCellFace K σ) =
          M.faceMeasure σ ^ 2 by have := hd.ne'; field_simp,
        Real.sqrt_sq hm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (M.cellFaces K) a b
    have ha_sq : ∑ σ ∈ M.cellFaces K, a σ ^ 2 = H_K := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le),
        sq_abs]
    have hb_sq : ∑ σ ∈ M.cellFaces K, b σ ^ 2 = (d : ℝ) * M.cellMeasure K := by
      calc ∑ σ ∈ M.cellFaces K, b σ ^ 2
          = ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * M.distCellFace K σ :=
            Finset.sum_congr rfl fun σ hσ ↦
              Real.sq_sqrt (mul_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le)
        _ = (d : ℝ) * M.cellMeasure K := M.sum_faceMeasure_mul_distCellFace_eq K
    rw [← hsum_ab, ha_sq, hb_sq] at hcs
    have hsq_le : (M.cellMeasure K * ‖g‖ ^ 2) ^ 2 ≤
        ((d : ℝ) * H_K) * (M.cellMeasure K * ‖g‖ ^ 2) := by
      calc (M.cellMeasure K * ‖g‖ ^ 2) ^ 2
          ≤ ((∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |q.1 K - q.2 σ|) * ‖g‖) ^ 2 :=
            pow_le_pow_left₀ hlhs_pos.le hle_sum 2
        _ = (∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |q.1 K - q.2 σ|) ^ 2 * ‖g‖ ^ 2 := by ring
        _ ≤ (H_K * ((d : ℝ) * M.cellMeasure K)) * ‖g‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
        _ = ((d : ℝ) * H_K) * (M.cellMeasure K * ‖g‖ ^ 2) := by ring
    exact le_of_mul_le_mul_right
      (by dsimp only [g, H_K] at hsq_le; simpa only [sq] using hsq_le) hlhs_pos

/-- **Unconditional $L^2(\Omega)$ stability of the consistent discrete gradient**:
$\int_\Omega |\overline{\nabla}_{\mathcal{D}} q(x)|^2\,dx \le d\,\|q\|_{1,\mathcal{D}}^2$,
requiring no mesh regularity assumption. -/
theorem consistentGrad_norm_sq_le (q : M.DiscreteSpace) :
    ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 ≤ (d : ℝ) * M.discreteH1NormSq q.1 q.2 := by
  rw [M.setIntegral_domain_norm_sq_consistentGrad q, M.discreteH1NormSq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun K _ ↦ M.cellMeasure_mul_norm_sq_cellConsistentGrad_le q K

/-- Square-root $L^2(\Omega)$ stability of the consistent discrete gradient:
$\|\overline{\nabla}_{\mathcal{D}} q\|_{L^2(\Omega)} \le \sqrt{d}\,\|q\|_{1,\mathcal{D}}$. -/
theorem consistentGrad_norm_le (q : M.DiscreteSpace) :
    Real.sqrt (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) ≤
      Real.sqrt (d : ℝ) * M.discreteH1Norm q.1 q.2 := by
  calc Real.sqrt (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * M.discreteH1NormSq q.1 q.2) :=
        Real.sqrt_le_sqrt (M.consistentGrad_norm_sq_le q)
    _ = Real.sqrt (d : ℝ) * M.discreteH1Norm q.1 q.2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), M.discreteH1Norm_def]

private lemma cell_sum_inner_consistentGrad_sq_le {θ : ℝ} (hreg : M.IsRegular θ)
    (q : M.DiscreteSpace) (K : M.Cell) :
    ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
        ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 ≤
      (d : ℝ) * θ ^ 2 * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) := by
  calc ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
          ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2
      ≤ ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
          (‖M.cellConsistentGrad q K‖ ^ 2 * (θ * M.distCellFace K σ) ^ 2) := by
        refine Finset.sum_le_sum fun σ hσ ↦ ?_
        have hw := div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le
        refine mul_le_mul_of_nonneg_left ?_ hw
        have hcs : |⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫| ≤
            ‖M.cellConsistentGrad q K‖ * (θ * M.distCellFace K σ) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hreg.norm_faceCenter_sub_center_le hσ) (norm_nonneg _))
        simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = θ ^ 2 * ‖M.cellConsistentGrad q K‖ ^ 2 *
          ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * M.distCellFace K σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hdist : M.distCellFace K σ ≠ 0 := (M.distCellFace_pos hσ).ne'
        field_simp
    _ = (d : ℝ) * θ ^ 2 * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) := by
        rw [M.sum_faceMeasure_mul_distCellFace_eq K]; ring

private lemma sum_cell_norm_sq_cellStab_le {θ : ℝ} (hreg : M.IsRegular θ) (q : M.DiscreteSpace) :
    ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 ≤
      2 * M.discreteH1NormSq q.1 q.2 +
        2 * (d : ℝ) * θ ^ 2 * ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 := by
  have hcell : ∀ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 ≤
      2 * (∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2) +
        2 * (d : ℝ) * θ ^ 2 * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) := fun K ↦ by
    rw [M.setIntegral_cell_norm_sq_cellStab q K]
    calc ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
            (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) ^ 2
        ≤ ∑ σ ∈ M.cellFaces K, (2 * ((M.faceMeasure σ / M.distCellFace K σ) *
              (q.1 K - q.2 σ) ^ 2) +
            2 * ((M.faceMeasure σ / M.distCellFace K σ) *
              ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2)) := by
          refine Finset.sum_le_sum fun σ hσ ↦ ?_
          have hw := div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le
          have hsq : (q.2 σ - q.1 K -
                ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) ^ 2 ≤
              2 * (q.1 K - q.2 σ) ^ 2 +
                2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 := by
            nlinarith [sq_nonneg (q.2 σ - q.1 K +
              ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫)]
          calc (M.faceMeasure σ / M.distCellFace K σ) *
                (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) ^ 2
              ≤ (M.faceMeasure σ / M.distCellFace K σ) *
                  (2 * (q.1 K - q.2 σ) ^ 2 +
                    2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2) :=
                mul_le_mul_of_nonneg_left hsq hw
            _ = _ := by ring
      _ = 2 * (∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
              (q.1 K - q.2 σ) ^ 2) +
            2 * ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
              ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          have := M.cell_sum_inner_consistentGrad_sq_le hreg q K
          nlinarith
  calc ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2
      ≤ ∑ K : M.Cell, (2 * (∑ σ ∈ M.cellFaces K,
            (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2) +
          2 * (d : ℝ) * θ ^ 2 * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2)) :=
        Finset.sum_le_sum fun K _ ↦ hcell K
    _ = 2 * M.discreteH1NormSq q.1 q.2 +
          2 * (d : ℝ) * θ ^ 2 * ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← M.discreteH1NormSq_def, ← M.setIntegral_domain_norm_sq_consistentGrad q]

/-- **Stability of the stabilized discrete gradient** under full mesh regularity `M.IsRegular θ`:
$\int_\Omega |\nabla_{\mathcal{D}} q(x)|^2\,dx \le
(2 + (1 + 2 d \theta^2)\, d)\, \|q\|_{1,\mathcal{D}}^2$. -/
theorem stabGrad_norm_sq_le {θ : ℝ} (hreg : M.IsRegular θ) (q : M.DiscreteSpace) :
    ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 ≤
      (2 + (1 + 2 * (d : ℝ) * θ ^ 2) * (d : ℝ)) * M.discreteH1NormSq q.1 q.2 := by
  have horth := M.setIntegral_domain_norm_sq_stabGrad q
  have hstab := M.sum_cell_norm_sq_cellStab_le hreg q
  have hcg := M.consistentGrad_norm_sq_le q
  calc ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2
      = (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) +
          ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 := horth
    _ ≤ 2 * M.discreteH1NormSq q.1 q.2 +
          (1 + 2 * (d : ℝ) * θ ^ 2) * ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 := by linarith
    _ ≤ 2 * M.discreteH1NormSq q.1 q.2 +
          (1 + 2 * (d : ℝ) * θ ^ 2) * ((d : ℝ) * M.discreteH1NormSq q.1 q.2) := by
        gcongr
    _ = (2 + (1 + 2 * (d : ℝ) * θ ^ 2) * (d : ℝ)) * M.discreteH1NormSq q.1 q.2 := by ring

/-- Square-root $L^2(\Omega)$ stability of the stabilized discrete gradient under full mesh
regularity `M.IsRegular θ`. -/
theorem stabGrad_norm_le {θ : ℝ} (hreg : M.IsRegular θ) (q : M.DiscreteSpace) :
    Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) ≤
      Real.sqrt (2 + (1 + 2 * (d : ℝ) * θ ^ 2) * (d : ℝ)) * M.discreteH1Norm q.1 q.2 := by
  calc Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2)
      ≤ Real.sqrt ((2 + (1 + 2 * (d : ℝ) * θ ^ 2) * (d : ℝ)) * M.discreteH1NormSq q.1 q.2) :=
        Real.sqrt_le_sqrt (M.stabGrad_norm_sq_le hreg q)
    _ = Real.sqrt (2 + (1 + 2 * (d : ℝ) * θ ^ 2) * (d : ℝ)) * M.discreteH1Norm q.1 q.2 := by
        rw [Real.sqrt_mul (by positivity), M.discreteH1Norm_def]

end GradientStability

/-! ### 2. Discrete Coercivity -/

section DiscreteCoercivity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- **Discrete coercivity of the stabilized gradient** under full mesh regularity
`M.IsRegular θ`:
$\|q\|_{1,\mathcal{D}}^2 \le \max(2 d \theta^2, 2)\,
\int_\Omega |\nabla_{\mathcal{D}} q(x)|^2\,dx$. -/
theorem discreteH1NormSq_le_stabGrad {θ : ℝ} (hreg : M.IsRegular θ) (q : M.DiscreteSpace) :
    M.discreteH1NormSq q.1 q.2 ≤
      max (2 * (d : ℝ) * θ ^ 2) 2 * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 := by
  have hcell : ∀ K : M.Cell,
      ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2 ≤
        (2 * (d : ℝ) * θ ^ 2) * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) +
          2 * ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 := fun K ↦ by
    have hsplit : ∀ σ ∈ M.cellFaces K, (q.1 K - q.2 σ) ^ 2 ≤
        2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 +
          2 * (M.distCellFace K σ ^ 2 / (d : ℝ)) * ‖M.faceStab q K σ‖ ^ 2 := fun σ hσ ↦ by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 M.dim_pos
      have hsqd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
      have hdist_ne : M.distCellFace K σ ≠ 0 := (M.distCellFace_pos hσ).ne'
      have hid : q.2 σ - q.1 K =
          ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ +
            (M.distCellFace K σ / Real.sqrt (d : ℝ)) * ⟪M.faceStab q K σ, M.outNormal K σ⟫ := by
        rw [M.inner_faceStab_outNormal q hσ]
        field_simp
        ring
      have hinner_sq : ⟪M.faceStab q K σ, M.outNormal K σ⟫ ^ 2 ≤ ‖M.faceStab q K σ‖ ^ 2 := by
        have h := abs_real_inner_le_norm (M.faceStab q K σ) (M.outNormal K σ)
        rw [M.outNormal_norm K σ hσ, mul_one] at h
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      have hsq : (q.1 K - q.2 σ) ^ 2 ≤
          2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 +
            2 * ((M.distCellFace K σ / Real.sqrt (d : ℝ)) *
              ⟪M.faceStab q K σ, M.outNormal K σ⟫) ^ 2 := by
        have h1 : q.1 K - q.2 σ = -(q.2 σ - q.1 K) := by ring
        rw [h1, neg_sq, hid]
        nlinarith [sq_nonneg (⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ -
          (M.distCellFace K σ / Real.sqrt (d : ℝ)) * ⟪M.faceStab q K σ, M.outNormal K σ⟫)]
      refine hsq.trans ?_
      rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le]
      have hcoeff : 0 ≤ 2 * (M.distCellFace K σ ^ 2 / (d : ℝ)) := by positivity
      calc 2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 +
            2 * (M.distCellFace K σ ^ 2 / (d : ℝ) * ⟪M.faceStab q K σ, M.outNormal K σ⟫ ^ 2)
          = 2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 +
              2 * (M.distCellFace K σ ^ 2 / (d : ℝ)) *
                ⟪M.faceStab q K σ, M.outNormal K σ⟫ ^ 2 := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hinner_sq hcoeff) _
    calc ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2
        ≤ ∑ σ ∈ M.cellFaces K,
            (2 * ((M.faceMeasure σ / M.distCellFace K σ) *
                ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2) +
              2 * (volume.real (M.halfDiamond K σ) * ‖M.faceStab q K σ‖ ^ 2)) := by
          refine Finset.sum_le_sum fun σ hσ ↦ ?_
          have hw := div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
          have hdist_ne : M.distCellFace K σ ≠ 0 := (M.distCellFace_pos hσ).ne'
          calc (M.faceMeasure σ / M.distCellFace K σ) * (q.1 K - q.2 σ) ^ 2
              ≤ (M.faceMeasure σ / M.distCellFace K σ) *
                  (2 * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2 +
                    2 * (M.distCellFace K σ ^ 2 / (d : ℝ)) * ‖M.faceStab q K σ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hsplit σ hσ) hw
            _ = _ := by rw [M.volume_real_halfDiamond hσ]; field_simp
      _ = 2 * (∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
              ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ ^ 2) +
            2 * ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) * ‖M.faceStab q K σ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 * (d : ℝ) * θ ^ 2) * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) +
            2 * ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 := by
          rw [← M.setIntegral_cell_norm_sq_cellStab_halfDiamond q K]
          have := M.cell_sum_inner_consistentGrad_sq_le hreg q K
          nlinarith
  calc M.discreteH1NormSq q.1 q.2
      ≤ ∑ K : M.Cell, ((2 * (d : ℝ) * θ ^ 2) * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) +
          2 * ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2) :=
        Finset.sum_le_sum fun K _ ↦ hcell K
    _ = (2 * (d : ℝ) * θ ^ 2) * (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) +
          2 * ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← M.setIntegral_domain_norm_sq_consistentGrad q]
    _ ≤ max (2 * (d : ℝ) * θ ^ 2) 2 * (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) +
          max (2 * (d : ℝ) * θ ^ 2) 2 * ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ ↦ sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    _ = max (2 * (d : ℝ) * θ ^ 2) 2 * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 := by
        rw [← mul_add, ← M.setIntegral_domain_norm_sq_stabGrad q]

/-- Square-root discrete coercivity of the stabilized gradient under full mesh regularity
`M.IsRegular θ`. -/
theorem discreteH1Norm_le_stabGrad {θ : ℝ} (hreg : M.IsRegular θ) (q : M.DiscreteSpace) :
    M.discreteH1Norm q.1 q.2 ≤
      Real.sqrt (max (2 * (d : ℝ) * θ ^ 2) 2) *
        Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) := by
  calc M.discreteH1Norm q.1 q.2
      ≤ Real.sqrt (max (2 * (d : ℝ) * θ ^ 2) 2 * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) := by
        rw [M.discreteH1Norm_def]; exact Real.sqrt_le_sqrt (M.discreteH1NormSq_le_stabGrad hreg q)
    _ = Real.sqrt (max (2 * (d : ℝ) * θ ^ 2) 2) * Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) :=
        Real.sqrt_mul (le_trans (by norm_num) (le_max_right _ _)) _

/-- **Discrete coercivity for symmetric uniformly coercive cellwise diffusion tensors**:
if each `Λ K` is symmetric and satisfies $\langle \Lambda_K \xi, \xi \rangle \ge \lambda |\xi|^2$
with $\lambda > 0$, then under `M.IsRegular θ`,
$\|q\|_{1,\mathcal{D}}^2 \le \frac{\max(2 d \theta^2, 2)}{\lambda}
\sum_{K \in \mathcal{M}} \int_K \langle \Lambda_K \nabla_{\mathcal{D}} q,
\nabla_{\mathcal{D}} q \rangle\,dx$. -/
theorem discreteH1NormSq_le_symm_stabGrad {θ : ℝ} (hreg : M.IsRegular θ)
    (q : M.DiscreteSpace)
    {Λ : M.Cell → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hsymm : ∀ K : M.Cell, (Λ K).IsSymmetric) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ K : M.Cell, ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ ⟪Λ K ξ, ξ⟫) :
    M.discreteH1NormSq q.1 q.2 ≤
      (max (2 * (d : ℝ) * θ ^ 2) 2 / lam) *
        ∑ K : M.Cell, ∫ x in M.cell K, ⟪Λ K (M.stabGrad q x), M.stabGrad q x⟫ := by
  have hcell : ∀ K : M.Cell,
      lam * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2 +
          ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2) ≤
        ∫ x in M.cell K, ⟪Λ K (M.stabGrad q x), M.stabGrad q x⟫ := fun K ↦ by
    rw [M.integral_cell_symm_stabGrad_inner q q K (hsymm K),
      M.setIntegral_cell_comp_cellStab q K (fun w ↦ ⟪Λ K w, w⟫),
      M.setIntegral_cell_norm_sq_cellStab_halfDiamond q K]
    have h1 : lam * (M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2) ≤
        M.cellMeasure K * ⟪Λ K (M.cellConsistentGrad q K), M.cellConsistentGrad q K⟫ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hlam K (M.cellConsistentGrad q K)) (M.cellMeasure_pos K).le
    have h2 : lam * ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) * ‖M.faceStab q K σ‖ ^ 2 ≤
        ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) *
          ⟪Λ K (M.faceStab q K σ), M.faceStab q K σ⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hlam K (M.faceStab q K σ)) measureReal_nonneg
    simpa only [smul_eq_mul, mul_add] using add_le_add h1 h2
  have hsum : lam * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 ≤
      ∑ K : M.Cell, ∫ x in M.cell K, ⟪Λ K (M.stabGrad q x), M.stabGrad q x⟫ := by
    rw [M.setIntegral_domain_norm_sq_stabGrad q, M.setIntegral_domain_norm_sq_consistentGrad q,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun K _ ↦ hcell K
  calc M.discreteH1NormSq q.1 q.2
      ≤ max (2 * (d : ℝ) * θ ^ 2) 2 * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 :=
        M.discreteH1NormSq_le_stabGrad hreg q
    _ = (max (2 * (d : ℝ) * θ ^ 2) 2 / lam) * (lam * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) := by
        have := hlam_pos.ne'; field_simp
    _ ≤ (max (2 * (d : ℝ) * θ ^ 2) 2 / lam) *
          ∑ K : M.Cell, ∫ x in M.cell K, ⟪Λ K (M.stabGrad q x), M.stabGrad q x⟫ :=
        mul_le_mul_of_nonneg_left hsum
          (div_nonneg (le_trans (by norm_num) (le_max_right _ _)) hlam_pos.le)

end DiscreteCoercivity

end PolytopalMesh

/-! ### 3. Discrete Poincaré Inequalities -/

section DiscretePoincare

/-- Explicit mesh-independent discrete $L^2$-Poincaré constant across all spatial dimensions
`d ≥ 1` (`1D`, `2D`, and `d ≥ 3` via Sobolev + Hölder). -/
@[expose] def poincareConst (d : ℕ) (volΩ θ : ℝ) : ℝ :=
  if d ≤ 1 then sobolevConst1D volΩ 2
  else if d = 2 then sobolevConst2D volΩ θ 2
  else sobolevConstHigh d θ * volΩ ^ (1 / (d : ℝ))

theorem poincareConst_def (d : ℕ) (volΩ θ : ℝ) :
    poincareConst d volΩ θ =
      if d ≤ 1 then sobolevConst1D volΩ 2
      else if d = 2 then sobolevConst2D volΩ θ 2
      else sobolevConstHigh d θ * volΩ ^ (1 / (d : ℝ)) := rfl

theorem poincareConst_pos {d : ℕ} {volΩ θ : ℝ} (hvol : 0 < volΩ) (hθ : 0 < θ) :
    0 < poincareConst d volΩ θ := by
  rw [poincareConst_def]
  split_ifs with h1 h2
  · exact sobolevConst1D_pos hvol
  · exact sobolevConst2D_pos hvol hθ
  · exact mul_pos (sobolevConstHigh_pos (by omega) hθ) (Real.rpow_pos_of_pos hvol _)

private lemma discreteL2Norm_eq_rpow_two {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolytopalMesh d Ω) (u : M.Cell → ℝ) :
    M.discreteL2Norm u = (∫ x in Ω, |M.cellInterp u x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [M.discreteL2Norm_def, M.discreteL2NormSq_eq_setIntegral_sq u, Real.sqrt_eq_rpow]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by norm_num)

/-- **Discrete $L^2(\Omega)$ Poincaré inequality** under interior face-ratio regularity
`∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ` and homogeneous Dirichlet boundary conditions
`M.IsDiscreteZeroDir q`. -/
theorem PolytopalMesh.discreteL2Norm_le_of_intFaceRatio {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ)
    {q : M.DiscreteSpace} (hq : M.IsDiscreteZeroDir q) :
    M.discreteL2Norm q.1 ≤ poincareConst d (volume.real Ω) θ * M.discreteH1Norm q.1 q.2 := by
  rw [poincareConst_def]
  split_ifs with h1 h2
  · have hd1 : d = 1 := by have := M.dim_pos; omega
    subst hd1
    rw [discreteL2Norm_eq_rpow_two M q.1]
    exact rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_one M (by norm_num : (1 : ℝ) ≤ 2)
      q.1 q.2 hq
  · subst h2
    rw [discreteL2Norm_eq_rpow_two M q.1]
    exact rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two M hθ0 hθ
      (by norm_num : (1 : ℝ) ≤ 2) q.1 q.2 hq
  · have hd3 : 3 ≤ d := by have := M.dim_pos; omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 M.dim_pos
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd3; linarith
    let r : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
    have hr_ge : (2 : ℝ) ≤ r := (le_div_iff₀ hd2_pos).2 (by linarith)
    have hr_pos : 0 < r := by linarith
    have hr_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r :=
      (ENNReal.ofReal_le_ofReal hr_ge).trans_eq' (by simp)
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict Ω) (f := M.cellInterp q.1) (q := ENNReal.ofReal r)
      hr_enn (M.aestronglyMeasurable_cellInterp q.1 _)
    have hsob := eLpNorm_cellInterp_le_of_dim_ge_three M hd3 hθ0 hθ q.1 q.2 hq
    dsimp only at hsob
    have hvol_nn : 0 ≤ volume.real Ω := measureReal_nonneg
    have hexp : 1 / (2 : ℝ) - 1 / r = 1 / (d : ℝ) := by
      dsimp [r]; have := hd_pos.ne'; have := hd2_pos.ne'; field_simp; ring
    rw [show (2 : ℝ≥0∞).toReal = 2 by simp, ENNReal.toReal_ofReal hr_pos.le, hexp,
      Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal M.domain_measure_lt_top.ne,
      ← Measure.real_def, M.eLpNorm_cellInterp_two_eq q.1] at hcomp
    have hbound : ENNReal.ofReal (M.discreteL2Norm q.1) ≤
        ENNReal.ofReal (sobolevConstHigh d θ * (volume.real Ω) ^ (1 / (d : ℝ)) *
          M.discreteH1Norm q.1 q.2) := by
      refine hcomp.trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hvol_nn (by positivity)]
      calc eLpNorm (M.cellInterp q.1) (ENNReal.ofReal r) (volume.restrict Ω) *
            ENNReal.ofReal ((volume.real Ω) ^ (1 / (d : ℝ)))
          ≤ ENNReal.ofReal (sobolevConstHigh d θ * M.discreteH1Norm q.1 q.2) *
              ENNReal.ofReal ((volume.real Ω) ^ (1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hsob zero_le
        _ = ENNReal.ofReal ((sobolevConstHigh d θ * M.discreteH1Norm q.1 q.2) *
              (volume.real Ω) ^ (1 / (d : ℝ))) :=
            (ENNReal.ofReal_mul (mul_nonneg (sobolevConstHigh_pos hd3 hθ0).le
              (M.discreteH1Norm_nonneg q.1 q.2))).symm
        _ = ENNReal.ofReal (sobolevConstHigh d θ * (volume.real Ω) ^ (1 / (d : ℝ)) *
              M.discreteH1Norm q.1 q.2) := by ring_nf
    rwa [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (sobolevConstHigh_pos hd3 hθ0).le
      (Real.rpow_nonneg hvol_nn _)) (M.discreteH1Norm_nonneg q.1 q.2))] at hbound

/-- **Mesh-uniform discrete $L^2(\Omega)$ Poincaré inequality**: for fixed dimension `d ≥ 1`,
bounded open domain `Ω`, and interior regularity bound `θ > 0`, there exists `C > 0`
independent of the mesh `M` and discrete function `q` such that `M.IsDiscreteZeroDir q` implies
`M.discreteL2Norm q.1 ≤ C * M.discreteH1Norm q.1 q.2`. -/
theorem exists_uniform_discretePoincare (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {θ : ℝ} (hθ0 : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh d Ω),
      (∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) →
      ∀ q : M.DiscreteSpace, M.IsDiscreteZeroDir q →
        M.discreteL2Norm q.1 ≤ C * M.discreteH1Norm q.1 q.2 := by
  by_cases hvol : 0 < volume.real Ω
  · exact ⟨poincareConst d (volume.real Ω) θ, poincareConst_pos hvol hθ0,
      fun M hθ q hq ↦ M.discreteL2Norm_le_of_intFaceRatio hθ0 hθ hq⟩
  · exact ⟨1, zero_lt_one, fun M _ _ _ ↦ absurd M.volume_real_domain_pos hvol⟩

/-- **Discrete Poincaré inequality in terms of the stabilized gradient** under full mesh
regularity `M.IsRegular θ`. -/
theorem PolytopalMesh.discreteL2Norm_le_stabGrad {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) {θ : ℝ} (hreg : M.IsRegular θ)
    {q : M.DiscreteSpace} (hq : M.IsDiscreteZeroDir q) :
    M.discreteL2Norm q.1 ≤
      poincareConst d (volume.real Ω) θ * Real.sqrt (max (2 * (d : ℝ) * θ ^ 2) 2) *
        Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) := by
  have hθ_int : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ := fun σ _ ↦
    M.intFaceRatio_le_iff.2 fun K L hK hL ↦ hreg.distCellFace_div_le hK hL
  have hpoinc := M.discreteL2Norm_le_of_intFaceRatio hreg.pos hθ_int hq
  have hcoerc := M.discreteH1Norm_le_stabGrad hreg q
  calc M.discreteL2Norm q.1
      ≤ poincareConst d (volume.real Ω) θ * M.discreteH1Norm q.1 q.2 := hpoinc
    _ ≤ poincareConst d (volume.real Ω) θ *
          (Real.sqrt (max (2 * (d : ℝ) * θ ^ 2) 2) *
            Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcoerc
          (poincareConst_pos M.volume_real_domain_pos hreg.pos).le
    _ = _ := by ring

/-- Squared discrete $L^2(\Omega)$ Poincaré inequality in terms of the stabilized gradient under
full mesh regularity `M.IsRegular θ`. -/
theorem PolytopalMesh.discreteL2NormSq_le_stabGrad {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) {θ : ℝ} (hreg : M.IsRegular θ)
    {q : M.DiscreteSpace} (hq : M.IsDiscreteZeroDir q) :
    M.discreteL2NormSq q.1 ≤
      (poincareConst d (volume.real Ω) θ) ^ 2 * max (2 * (d : ℝ) * θ ^ 2) 2 *
        ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 := by
  have h := M.discreteL2Norm_le_stabGrad hreg hq
  have hsq := pow_le_pow_left₀ (M.discreteL2Norm_nonneg q.1) h 2
  rw [M.discreteL2Norm_def, Real.sq_sqrt (M.discreteL2NormSq_nonneg q.1), mul_pow, mul_pow,
    Real.sq_sqrt (le_trans (by norm_num) (le_max_right _ _)),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  exact hsq

/-- Mesh-uniform stabilized-gradient discrete $L^2(\Omega)$ Poincaré inequality for meshes
satisfying `M.IsRegular θ`. -/
theorem exists_uniform_discretePoincare_stabGrad (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {θ : ℝ} (hθ0 : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh d Ω), M.IsRegular θ →
      ∀ q : M.DiscreteSpace, M.IsDiscreteZeroDir q →
        M.discreteL2Norm q.1 ≤ C * Real.sqrt (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) := by
  by_cases hvol : 0 < volume.real Ω
  · refine ⟨poincareConst d (volume.real Ω) θ * Real.sqrt (max (2 * (d : ℝ) * θ ^ 2) 2),
      mul_pos (poincareConst_pos hvol hθ0)
        (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))),
      fun M hreg q hq ↦ M.discreteL2Norm_le_stabGrad hreg hq⟩
  · exact ⟨1, zero_lt_one, fun M _ _ _ ↦ absurd M.volume_real_domain_pos hvol⟩

end DiscretePoincare

/-! ### 4. Concrete Positive Witnesses on `cartesianWitness2D` -/

section Witness

private def cartesianWitness2D : PolytopalMesh.{0, 0} 2 TPFA.cartesianWitness2D.domain :=
  toHybridPolytopalMesh TPFA.cartesianWitness2D

private lemma cartesianWitness2D_width_bounds (k j : Fin 2) :
    (1 : ℝ) / 10 ≤ TPFA.cartesianWitness2D.width k j ∧ TPFA.cartesianWitness2D.width k j ≤ 1 := by
  change (1 : ℝ) / 10 ≤ (if j.1 = 0 then (1 : ℝ) else 1 / 10) ∧
    (if j.1 = 0 then (1 : ℝ) else 1 / 10) ≤ 1
  split_ifs <;> norm_num

/-- `cartesianWitness2D` satisfies full mesh regularity `IsRegular 100`. -/
private theorem cartesianWitness2D_isRegular : cartesianWitness2D.IsRegular 100 := by
  let G := TPFA.cartesianWitness2D
  rw [PolytopalMesh.isRegular_iff, PolytopalMesh.fullRegularity_le_iff]
  have hdb : ∀ (K : G.CellIdx) (σ : G.FaceIdx), σ ∈ (toHybridPolytopalMesh G).cellFaces K →
      (1 : ℝ) / 20 ≤ (toHybridPolytopalMesh G).distCellFace K σ ∧
        (toHybridPolytopalMesh G).distCellFace K σ ≤ 1 / 2 := fun K σ hK ↦ by
    rw [toHybridPolytopalMesh_distCellFace G hK]
    have := cartesianWitness2D_width_bounds σ.axis (K σ.axis)
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun σ _ K L hK hL ↦ (div_le_div₀ (by positivity) (hdb K σ hK).2 (by positivity)
      (hdb L σ hL).1).trans (by norm_num), fun K σ hσ ↦ ?_, fun K ↦ ?_⟩
  · have hdiam : Metric.diam ((toHybridPolytopalMesh G).cell K) ≤ 2 :=
      (toHybridPolytopalMesh_diam_cell_le G K).trans <| by
        have hb0 := cartesianWitness2D_width_bounds 0 (K 0)
        have hb1 := cartesianWitness2D_width_bounds 1 (K 1)
        exact (Real.sqrt_le_sqrt (by rw [Fin.sum_univ_two]; nlinarith [hb0.1, hb0.2, hb1.1,
          hb1.2] : ∑ k : Fin 2, G.width k (K k) ^ 2 ≤ 4)).trans <| by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (div_le_div₀ (by positivity) hdiam (by positivity) (hdb K σ hσ).1).trans (by norm_num)
  · have hcard : (cartesianWitness2D.cellFaces K).card ≤ 4 := by
      change ((Finset.univ : Finset (Fin 2 × Bool)).image
        (fun p ↦ G.cellSideFace K p.1 p.2)).card ≤ 4
      exact Finset.card_image_le.trans (by decide)
    exact_mod_cast hcard.trans (by decide)

private def witnessK₀ : cartesianWitness2D.Cell := fun _ ↦ (0 : Fin 2)

private def witnessFace (k : Fin 2) (s : Bool) : cartesianWitness2D.Face :=
  TPFA.cartesianWitness2D.cellSideFace witnessK₀ k s

private lemma cartesianWitness2D_sum_cellFaces_K₀ (f : cartesianWitness2D.Face → ℝ) :
    ∑ σ ∈ cartesianWitness2D.cellFaces witnessK₀, f σ =
      f (witnessFace 0 false) + f (witnessFace 0 true) +
        (f (witnessFace 1 false) + f (witnessFace 1 true)) := by
  let g : Fin 2 × Bool → TPFA.cartesianWitness2D.FaceIdx := fun p ↦ witnessFace p.1 p.2
  let f' : TPFA.cartesianWitness2D.FaceIdx → ℝ := f
  have hinj : Function.Injective g := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h
    have hax : k₁ = k₂ := congrArg (fun σ : TPFA.cartesianWitness2D.FaceIdx ↦ σ.axis) h
    subst hax
    have hsl := congrArg (fun σ : TPFA.cartesianWitness2D.FaceIdx ↦ σ.slice.1) h
    cases s₁ <;> cases s₂
    · rfl
    · fin_cases k₁ <;> exact absurd hsl (by decide)
    · fin_cases k₁ <;> exact absurd hsl (by decide)
    · rfl
  have hsum : ∑ σ ∈ (Finset.univ : Finset (Fin 2 × Bool)).image g, f' σ =
      f' (g (0, false)) + f' (g (0, true)) + (f' (g (1, false)) + f' (g (1, true))) := by
    rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_bool, Fintype.sum_bool]
    ring
  exact hsum

private def witnessQ : cartesianWitness2D.DiscreteSpace :=
  (fun K : cartesianWitness2D.Cell ↦
    if ((K : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 then 1 else 2,
   fun σ : cartesianWitness2D.Face ↦ @ite ℝ (σ ∈ cartesianWitness2D.extFaces) (Classical.dec _) 0 1)

private lemma witnessQ_consistentGrad_pos :
    0 < ∫ x in TPFA.cartesianWitness2D.domain,
      ‖cartesianWitness2D.consistentGrad witnessQ x‖ ^ 2 := by
  have hcg_ne : cartesianWitness2D.cellConsistentGrad witnessQ witnessK₀ ≠ 0 := fun hzero ↦ by
    have hinner := cartesianWitness2D.inner_cellConsistentGrad witnessQ witnessK₀
      (TPFA.CartesianGrid.basisVec 0)
    rw [hzero, inner_zero_left, mul_zero] at hinner
    let K₀' : TPFA.cartesianWitness2D.CellIdx := witnessK₀
    let σL' : TPFA.cartesianWitness2D.FaceIdx := witnessFace 0 false
    let σR' : TPFA.cartesianWitness2D.FaceIdx := witnessFace 0 true
    let σB' : TPFA.cartesianWitness2D.FaceIdx := witnessFace 1 false
    let σT' : TPFA.cartesianWitness2D.FaceIdx := witnessFace 1 true
    let σL : cartesianWitness2D.Face := σL'
    let σR : cartesianWitness2D.Face := σR'
    have hσL_ext' : σL' ∈ TPFA.cartesianWitness2D.dirFacesFinset ∪
        TPFA.cartesianWitness2D.neuFacesFinset := by
      rw [Finset.mem_union]
      cases hb : TPFA.cartesianWitness2D.isDirichlet 0 false
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨rfl, hb⟩⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨rfl, hb⟩⟩)
    have hσL_ext : σL ∈ cartesianWitness2D.extFaces := hσL_ext'
    have hσR_int' : σR' ∈ TPFA.cartesianWitness2D.intFacesFinset := by
      change σR' ∈ Finset.univ.filter TPFA.cartesianWitness2D.isInternalFace
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by decide, by decide⟩
    have hσR_int : σR ∈ cartesianWitness2D.intFaces := hσR_int'
    have hσR_not_ext : σR ∉ cartesianWitness2D.extFaces :=
      cartesianWitness2D.not_mem_extFaces_of_int hσR_int
    have htermL : cartesianWitness2D.faceMeasure σL * (witnessQ.2 σL - witnessQ.1 witnessK₀) *
          ⟪cartesianWitness2D.outNormal witnessK₀ σL, TPFA.CartesianGrid.basisVec 0⟫ =
        cartesianWitness2D.faceMeasure σL := by
      have hqL : witnessQ.2 σL - witnessQ.1 witnessK₀ = -1 := by
        change (@ite ℝ (σL ∈ cartesianWitness2D.extFaces) (Classical.dec _) 0 1) -
          (if (K₀' 0).1 = 0 then (1 : ℝ) else 2) = -1
        rw [ite_eq_left hσL_ext]
        have h0 : (K₀' 0).1 = 0 := rfl
        rw [h0, ite_eq_left rfl]
        ring
      have houtL : cartesianWitness2D.outNormal witnessK₀ σL = -TPFA.CartesianGrid.basisVec 0 := by
        change @ite (EuclideanSpace ℝ (Fin 2)) (σL'.slice = (K₀' σL'.axis).succ) (inferInstance)
          (TPFA.CartesianGrid.basisVec σL'.axis) (-TPFA.CartesianGrid.basisVec σL'.axis) =
          -TPFA.CartesianGrid.basisVec 0
        exact ite_eq_right (by decide)
      rw [hqL, houtL, inner_neg_left,
        show ⟪TPFA.CartesianGrid.basisVec (d := 2) 0, TPFA.CartesianGrid.basisVec 0⟫ = 1 by
          rw [TPFA.CartesianGrid.inner_basisVec, TPFA.CartesianGrid.basisVec_apply]; simp]
      ring
    have htermR : cartesianWitness2D.faceMeasure σR * (witnessQ.2 σR - witnessQ.1 witnessK₀) *
          ⟪cartesianWitness2D.outNormal witnessK₀ σR, TPFA.CartesianGrid.basisVec 0⟫ = 0 := by
      have hqR : witnessQ.2 σR - witnessQ.1 witnessK₀ = 0 := by
        change (@ite ℝ (σR ∈ cartesianWitness2D.extFaces) (Classical.dec _) 0 1) -
          (if (K₀' 0).1 = 0 then (1 : ℝ) else 2) = 0
        rw [ite_eq_right hσR_not_ext]
        have h0 : (K₀' 0).1 = 0 := rfl
        rw [h0, ite_eq_left rfl]
        ring
      rw [hqR, mul_zero, zero_mul]
    have hB : ⟪cartesianWitness2D.outNormal witnessK₀ (witnessFace 1 false),
        TPFA.CartesianGrid.basisVec 0⟫ = 0 := by
      have houtB : cartesianWitness2D.outNormal witnessK₀ (witnessFace 1 false) =
          -TPFA.CartesianGrid.basisVec 1 := by
        change @ite (EuclideanSpace ℝ (Fin 2)) (σB'.slice = (K₀' σB'.axis).succ) (inferInstance)
          (TPFA.CartesianGrid.basisVec σB'.axis) (-TPFA.CartesianGrid.basisVec σB'.axis) =
          -TPFA.CartesianGrid.basisVec 1
        exact ite_eq_right (by decide)
      rw [houtB, inner_neg_left, TPFA.CartesianGrid.inner_basisVec,
        TPFA.CartesianGrid.basisVec_apply]
      simp
    have hT : ⟪cartesianWitness2D.outNormal witnessK₀ (witnessFace 1 true),
        TPFA.CartesianGrid.basisVec 0⟫ = 0 := by
      have houtT : cartesianWitness2D.outNormal witnessK₀ (witnessFace 1 true) =
          TPFA.CartesianGrid.basisVec 1 := by
        change @ite (EuclideanSpace ℝ (Fin 2)) (σT'.slice = (K₀' σT'.axis).succ) (inferInstance)
          (TPFA.CartesianGrid.basisVec σT'.axis) (-TPFA.CartesianGrid.basisVec σT'.axis) =
          TPFA.CartesianGrid.basisVec 1
        exact ite_eq_left (by decide)
      rw [houtT, TPFA.CartesianGrid.inner_basisVec, TPFA.CartesianGrid.basisVec_apply]
      simp
    have hsum_eq : ∑ σ ∈ cartesianWitness2D.cellFaces witnessK₀,
          cartesianWitness2D.faceMeasure σ * (witnessQ.2 σ - witnessQ.1 witnessK₀) *
            ⟪cartesianWitness2D.outNormal witnessK₀ σ, TPFA.CartesianGrid.basisVec 0⟫ =
        cartesianWitness2D.faceMeasure σL := by
      rw [cartesianWitness2D_sum_cellFaces_K₀]
      change cartesianWitness2D.faceMeasure σL * (witnessQ.2 σL - witnessQ.1 witnessK₀) *
            ⟪cartesianWitness2D.outNormal witnessK₀ σL, TPFA.CartesianGrid.basisVec 0⟫ +
          cartesianWitness2D.faceMeasure σR * (witnessQ.2 σR - witnessQ.1 witnessK₀) *
            ⟪cartesianWitness2D.outNormal witnessK₀ σR, TPFA.CartesianGrid.basisVec 0⟫ +
          (cartesianWitness2D.faceMeasure (witnessFace 1 false) *
              (witnessQ.2 (witnessFace 1 false) - witnessQ.1 witnessK₀) *
              ⟪cartesianWitness2D.outNormal witnessK₀ (witnessFace 1 false),
                TPFA.CartesianGrid.basisVec 0⟫ +
            cartesianWitness2D.faceMeasure (witnessFace 1 true) *
              (witnessQ.2 (witnessFace 1 true) - witnessQ.1 witnessK₀) *
              ⟪cartesianWitness2D.outNormal witnessK₀ (witnessFace 1 true),
                TPFA.CartesianGrid.basisVec 0⟫) =
        cartesianWitness2D.faceMeasure σL
      rw [htermL, htermR, hB, hT]
      ring
    have hfm : 0 < cartesianWitness2D.faceMeasure σL := cartesianWitness2D.faceMeasure_pos σL
    linarith
  rw [cartesianWitness2D.setIntegral_domain_norm_sq_consistentGrad witnessQ]
  have hterm : 0 < cartesianWitness2D.cellMeasure witnessK₀ *
      ‖cartesianWitness2D.cellConsistentGrad witnessQ witnessK₀‖ ^ 2 :=
    mul_pos (cartesianWitness2D.cellMeasure_pos witnessK₀) (sq_pos_of_pos (norm_pos_iff.2 hcg_ne))
  exact hterm.trans_le (Finset.single_le_sum
    (f := fun K : cartesianWitness2D.Cell ↦
      cartesianWitness2D.cellMeasure K * ‖cartesianWitness2D.cellConsistentGrad witnessQ K‖ ^ 2)
    (fun K _ ↦ mul_nonneg (cartesianWitness2D.cellMeasure_pos K).le (sq_nonneg _))
    (Finset.mem_univ witnessK₀))

/-- Concrete positive witness on `cartesianWitness2D` checking `consistentGrad_norm_sq_le`,
`stabGrad_norm_sq_le`, `discreteH1NormSq_le_stabGrad`, and `discreteL2Norm_le_of_intFaceRatio`
on a nontrivial homogeneous Dirichlet field `q` with strictly positive cell/face/gradient norms. -/
private theorem exists_nontrivial_estimates_witness_2D :
    let Ω := TPFA.cartesianWitness2D.domain
    let M : PolytopalMesh.{0, 0} 2 Ω := cartesianWitness2D
    ∃ q : M.DiscreteSpace,
      q ≠ 0 ∧ (∃ K₁ K₂ : M.Cell, q.1 K₁ ≠ q.1 K₂) ∧ M.IsDiscreteZeroDir q ∧
      0 < M.discreteL2Norm q.1 ∧ 0 < M.discreteH1NormSq q.1 q.2 ∧
      (0 < ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) ∧
      (0 < ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) ∧
      (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 ≤ (2 : ℝ) * M.discreteH1NormSq q.1 q.2) ∧
      (∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 ≤
        (2 + (1 + 2 * (2 : ℝ) * (100 : ℝ) ^ 2) * (2 : ℝ)) * M.discreteH1NormSq q.1 q.2) ∧
      (M.discreteH1NormSq q.1 q.2 ≤
        max (2 * (2 : ℝ) * (100 : ℝ) ^ 2) 2 * ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2) ∧
      (M.discreteL2Norm q.1 ≤
        poincareConst 2 (volume.real Ω) 100 * M.discreteH1Norm q.1 q.2) := by
  let K₁ : cartesianWitness2D.Cell := fun _ ↦ (1 : Fin 2)
  have hq_ne : witnessQ ≠ 0 := fun h ↦ by
    have hv : witnessQ.1 witnessK₀ = (0 : cartesianWitness2D.Cell → ℝ) witnessK₀ :=
      congrFun (congrArg Prod.fst h) witnessK₀
    change (if ((witnessK₀ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 then (1 : ℝ) else 2) = 0
      at hv
    have h0 : ((witnessK₀ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 := rfl
    rw [h0, ite_eq_left rfl] at hv
    norm_num at hv
  have hq_diff : witnessQ.1 witnessK₀ ≠ witnessQ.1 K₁ := by
    change (if ((witnessK₀ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 then (1 : ℝ) else 2) ≠
      (if ((K₁ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 then (1 : ℝ) else 2)
    have h0 : ((witnessK₀ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 := rfl
    have h1 : ((K₁ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 1 := rfl
    rw [h0, h1, ite_eq_left rfl, ite_eq_right (by decide)]
    norm_num
  have hq_dir : cartesianWitness2D.IsDiscreteZeroDir witnessQ := fun σ hσ ↦ by
    change @ite ℝ (σ ∈ cartesianWitness2D.extFaces) (Classical.dec _) 0 1 = 0
    exact ite_eq_left hσ
  have hl2_pos : 0 < cartesianWitness2D.discreteL2Norm witnessQ.1 := by
    rw [cartesianWitness2D.discreteL2Norm_def, Real.sqrt_pos,
      cartesianWitness2D.discreteL2NormSq_def]
    have hterm : 0 < cartesianWitness2D.cellMeasure witnessK₀ * (witnessQ.1 witnessK₀) ^ 2 :=
      mul_pos (cartesianWitness2D.cellMeasure_pos witnessK₀) (by
        change 0 < (if ((witnessK₀ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0
          then (1 : ℝ) else 2) ^ 2
        have h0 : ((witnessK₀ : TPFA.cartesianWitness2D.CellIdx) 0).1 = 0 := rfl
        rw [h0, ite_eq_left rfl]
        norm_num)
    exact hterm.trans_le (Finset.single_le_sum
      (f := fun K : cartesianWitness2D.Cell ↦
        cartesianWitness2D.cellMeasure K * (witnessQ.1 K) ^ 2)
      (fun K _ ↦ mul_nonneg (cartesianWitness2D.cellMeasure_pos K).le (sq_nonneg _))
      (Finset.mem_univ witnessK₀))
  have hh1_pos : 0 < cartesianWitness2D.discreteH1NormSq witnessQ.1 witnessQ.2 := by
    have hbd := cartesianWitness2D.consistentGrad_norm_sq_le witnessQ
    have hcg := witnessQ_consistentGrad_pos
    norm_num at hbd
    linarith
  have hstab_pos : 0 < ∫ x in TPFA.cartesianWitness2D.domain,
      ‖cartesianWitness2D.stabGrad witnessQ x‖ ^ 2 := by
    rw [cartesianWitness2D.setIntegral_domain_norm_sq_stabGrad witnessQ]
    exact add_pos_of_pos_of_nonneg witnessQ_consistentGrad_pos
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hθ_int : ∀ σ ∈ cartesianWitness2D.intFaces, cartesianWitness2D.intFaceRatio σ ≤ 100 :=
    fun σ _ ↦ cartesianWitness2D.intFaceRatio_le_iff.2 fun K L hK hL ↦
      cartesianWitness2D_isRegular.distCellFace_div_le hK hL
  exact ⟨witnessQ, hq_ne, ⟨witnessK₀, K₁, hq_diff⟩, hq_dir, hl2_pos, hh1_pos,
    witnessQ_consistentGrad_pos, hstab_pos,
    cartesianWitness2D.consistentGrad_norm_sq_le witnessQ,
    cartesianWitness2D.stabGrad_norm_sq_le cartesianWitness2D_isRegular witnessQ,
    cartesianWitness2D.discreteH1NormSq_le_stabGrad cartesianWitness2D_isRegular witnessQ,
    cartesianWitness2D.discreteL2Norm_le_of_intFaceRatio (by norm_num) hθ_int hq_dir⟩

end Witness

end PaperLib.NumericalAnalysis.HybridMimetic
