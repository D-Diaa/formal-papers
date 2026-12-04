module

public import PaperLib.NumericalAnalysis.FiniteElement.TwoScaleLOD
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Petrov–Galerkin Localized Orthogonal Decomposition (PG–LOD)

This module develops the Petrov–Galerkin formulation of Localized Orthogonal Decomposition (LOD)
on real inner product spaces, building on `FiniteElement.TwoScaleLOD`, `SaddlePoint.PetrovGalerkin`,
and `Matrix.galerkinStiffness`:

1. **PG–LOD bilinear form and matrix assembly**: `FiniteElement.pgLodForm`,
   `FiniteElement.pgLodLocalMatrix`, and `FiniteElement.pgLodMatrix`, together with
   element-wise additive assembly (`FiniteElement.pgLodMatrix_eq_sum`), matrix-vector
   action, and invertibility (`FiniteElement.isUnit_pgLodMatrix`).
2. **Coercivity and inf-sup stability**: ideal symmetry collapse
   (`FiniteElement.pgLodForm_ideal_eq`), ideal PG–LOD coercivity and inf-sup stability
   (`FiniteElement.pgLodForm_ideal_isCoercive`), and perturbation stability under localized
   correctors (`FiniteElement.pgLodForm_isCoercive_of_perturbation`,
   `FiniteElement.pgLodForm_energy_infSup_of_perturbation`).
3. **PG–LOD solutions and a priori error estimates**: `FiniteElement.pgLodCoarseSol`,
   `FiniteElement.pgLodMultiscaleSol`, perturbation error against ideal PG–LOD, comparison with
   Galerkin LOD (`FiniteElement.energyNorm_galerkin_sub_pgLodIdeal_le`), and the full
   `O(H + ε) ‖f‖` convergence estimate (`FiniteElement.pgLod_convergence_of_perturbation`).
4. **Non-vacuity witness**: `FiniteElement.exists_petrovGalerkinLOD_witness`.

## References

* D. Elfverson, E. H. Georgoulis, A. Målqvist, and D. Peterseim, *Convergence of a
  discontinuous Galerkin multiscale method*, SIAM J. Numer. Anal. 51(6):3351–3372, 2013.
* F. Hellman and A. Målqvist, *Contrast independent localization of multiscale problems*,
  SIAM J. Multiscale Model. Simul. 15(4):1325–1355, 2017.
* P. Henning and A. Målqvist, *Localized orthogonal decomposition techniques for boundary
  value problems*, SIAM J. Sci. Comput. 36(4):A1609–A1634, 2014.
-/

public section

noncomputable section

namespace FiniteElement

open scoped InnerProductSpace BigOperators

universe u v w

section PGLODFormAndMatrix

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Petrov–Galerkin LOD bilinear form on a coarse subspace `V_H ≤ V` associated with
continuous bilinear form `a` and corrector map `Q : V →L[ℝ] V`:
`pgLodForm a Q V_H u_H v_H = a (u_H - Q u_H) v_H`. -/
def pgLodForm (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (V_H : Submodule ℝ V) :
    V_H →L[ℝ] V_H →L[ℝ] ℝ :=
  a.bilinearComp ((ContinuousLinearMap.id ℝ V - Q).comp V_H.subtypeL) V_H.subtypeL

/-- Definitional unfolding of `FiniteElement.pgLodForm`. -/
theorem pgLodForm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (V_H : Submodule ℝ V) :
    pgLodForm a Q V_H =
      a.bilinearComp ((ContinuousLinearMap.id ℝ V - Q).comp V_H.subtypeL) V_H.subtypeL := by
  rfl

/-- Pointwise evaluation of `FiniteElement.pgLodForm`. -/
@[simp]
theorem pgLodForm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (V_H : Submodule ℝ V)
    (u_H v_H : V_H) :
    pgLodForm a Q V_H u_H v_H = a ((u_H : V) - Q (u_H : V)) (v_H : V) := by
  rfl

/-- Local element contribution matrix `(K_{T,μ})_{j i} = a_loc (Φ i) (Φ j) - a (Q_loc (Φ i)) (Φ j)`
for PG–LOD multiscale stiffness matrix assembly. -/
def pgLodLocalMatrix {I : Type w} (a a_loc : V →L[ℝ] V →L[ℝ] ℝ) (Q_loc : V →L[ℝ] V)
    (Φ : I → V) : Matrix I I ℝ :=
  Matrix.of fun j i ↦ a_loc (Φ i) (Φ j) - a (Q_loc (Φ i)) (Φ j)

/-- Definitional unfolding of `FiniteElement.pgLodLocalMatrix`. -/
theorem pgLodLocalMatrix_def {I : Type w} (a a_loc : V →L[ℝ] V →L[ℝ] ℝ) (Q_loc : V →L[ℝ] V)
    (Φ : I → V) :
    pgLodLocalMatrix a a_loc Q_loc Φ =
      Matrix.of fun j i ↦ a_loc (Φ i) (Φ j) - a (Q_loc (Φ i)) (Φ j) := by
  rfl

/-- Entry evaluation of `FiniteElement.pgLodLocalMatrix`. -/
@[simp]
theorem pgLodLocalMatrix_apply {I : Type w} (a a_loc : V →L[ℝ] V →L[ℝ] ℝ) (Q_loc : V →L[ℝ] V)
    (Φ : I → V) (j i : I) :
    pgLodLocalMatrix a a_loc Q_loc Φ j i = a_loc (Φ i) (Φ j) - a (Q_loc (Φ i)) (Φ j) := by
  rfl

/-- Global PG–LOD multiscale stiffness matrix `(K_μ)_{j i} = a (Φ i - Q (Φ i)) (Φ j)`. -/
def pgLodMatrix {I : Type w} (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (Φ : I → V) :
    Matrix I I ℝ :=
  Matrix.of fun j i ↦ a (Φ i - Q (Φ i)) (Φ j)

/-- Definitional unfolding of `FiniteElement.pgLodMatrix`. -/
theorem pgLodMatrix_def {I : Type w} (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (Φ : I → V) :
    pgLodMatrix a Q Φ = Matrix.of fun j i ↦ a (Φ i - Q (Φ i)) (Φ j) := by
  rfl

/-- Entry evaluation of `FiniteElement.pgLodMatrix`. -/
@[simp]
theorem pgLodMatrix_apply {I : Type w} (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (Φ : I → V)
    (j i : I) :
    pgLodMatrix a Q Φ j i = a (Φ i - Q (Φ i)) (Φ j) := by
  rfl

/-- Additive assembly of `FiniteElement.pgLodMatrix` from element-wise contributions
`FiniteElement.pgLodLocalMatrix`. -/
theorem pgLodMatrix_eq_sum {I : Type w} {ι_T : Type v} [Fintype ι_T]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (Q : V →L[ℝ] V) (Q_loc : ι_T → V →L[ℝ] V) (Φ : I → V)
    (hsum_a : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsum_Q : ∀ w : V, ∑ t : ι_T, Q_loc t w = Q w) :
    pgLodMatrix a Q Φ = ∑ t : ι_T, pgLodLocalMatrix a (a_loc t) (Q_loc t) Φ := by
  ext j i
  simp only [pgLodMatrix_apply, Matrix.sum_apply, pgLodLocalMatrix_apply, Finset.sum_sub_distrib,
    hsum_a, map_sub, sub_apply]
  congr 1
  rw [← hsum_Q (Φ i), map_sum, sum_apply]

/-- Matrix-vector product identity for `FiniteElement.pgLodMatrix`. -/
theorem pgLodMatrix_mulVec_apply {I : Type w} [Fintype I]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (Φ : I → V) (c : I → ℝ) (j : I) :
    Matrix.mulVec (pgLodMatrix a Q Φ) c j =
      a ((∑ i : I, c i • Φ i) - Q (∑ i : I, c i • Φ i)) (Φ j) := by
  simp only [Matrix.mulVec, dotProduct, pgLodMatrix_apply, map_sub, sub_apply,
    sub_mul, Finset.sum_sub_distrib, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  have h1 : (∑ i : I, a (Φ i) (Φ j) * c i) = ∑ i : I, c i * a (Φ i) (Φ j) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : (∑ i : I, a (Q (Φ i)) (Φ j) * c i) = ∑ i : I, c i * a (Q (Φ i)) (Φ j) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2]

/-- Quadratic pairing identity for `FiniteElement.pgLodMatrix`. -/
theorem dotProduct_pgLodMatrix_mulVec {I : Type w} [Fintype I]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (Φ : I → V) (c d : I → ℝ) :
    dotProduct c (Matrix.mulVec (pgLodMatrix a Q Φ) d) =
      a ((∑ i : I, d i • Φ i) - Q (∑ i : I, d i • Φ i)) (∑ j : I, c j • Φ j) := by
  simp only [dotProduct, pgLodMatrix_mulVec_apply, map_sum, map_smul, smul_eq_mul]

private def pgLodBilinLinear (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ a (u - Q u) v)
    (fun u₁ u₂ v ↦ by simp only [map_add, add_sub_add_comm, add_apply])
    (fun c u v ↦ by simp only [map_smul, ← smul_sub, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun c u v ↦ by simp only [map_smul, smul_eq_mul])

/-- Invertibility of `FiniteElement.pgLodMatrix` on a linearly independent coarse basis
when `pgLodForm` is coercive on the coarse span. -/
theorem isUnit_pgLodMatrix {I : Type w} [Fintype I] [DecidableEq I]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (Q : V →L[ℝ] V) (Φ : I → V) (hli : LinearIndependent ℝ Φ)
    {α_pg : ℝ} (hα : 0 < α_pg)
    (hcoer : ∀ u_H : Submodule.span ℝ (Set.range Φ),
      α_pg * ‖(u_H : V)‖ ^ 2 ≤ pgLodForm a Q (Submodule.span ℝ (Set.range Φ)) u_H u_H) :
    IsUnit (pgLodMatrix a Q Φ) := by
  have heq : pgLodMatrix a Q Φ = Matrix.galerkinStiffness (pgLodBilinLinear a Q) Φ := by
    ext j i
    rfl
  rw [heq]
  exact Matrix.isUnit_galerkinStiffness hli hα fun w hw ↦ hcoer ⟨w, hw⟩

end PGLODFormAndMatrix

section CoercivityAndInfSup

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Ideal PG–LOD symmetry identity**: testing `(I - Q_ideal) u_H` against coarse `v_H`
equals testing `(I - Q_ideal) u_H` against `(I - Q_ideal) v_H`. -/
theorem pgLodForm_ideal_eq {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_H V_f : Submodule ℝ V) [CompleteSpace V_f] (u_H v_H : V_H) :
    pgLodForm a (V_f.subtypeL.comp (idealCorrector h_a V_f)) V_H u_H v_H =
      a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V))
        ((v_H : V) - (idealCorrector h_a V_f (v_H : V) : V)) := by
  rw [pgLodForm_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have horth : a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V))
      (idealCorrector h_a V_f (v_H : V) : V) = 0 :=
    apply_sub_idealCorrector_eq_zero h_a V_f (u_H : V) (idealCorrector h_a V_f (v_H : V)).2
  have hrhs : a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V))
        ((v_H : V) - (idealCorrector h_a V_f (v_H : V) : V)) =
      a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)) (v_H : V) := by
    rw [map_sub (a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V))), horth, sub_zero]
  exact hrhs.symm

/-- Coarse projection norm stability deduced from a bounded projector `I_H` onto `V_H`
vanishing on `V_f`. -/
theorem coarse_norm_le_of_projector (V_H V_f : Submodule ℝ V) (I_H : V →L[ℝ] V)
    (hproj : ∀ u_H ∈ V_H, I_H u_H = u_H) (hker : ∀ z ∈ V_f, I_H z = 0)
    {C_I : ℝ} (hbdd : ∀ v : V, ‖I_H v‖ ≤ C_I * ‖v‖)
    {u_H : V} (hu : u_H ∈ V_H) {z : V} (hz : z ∈ V_f) :
    ‖u_H‖ ≤ C_I * ‖u_H - z‖ := by
  have heq : I_H (u_H - z) = u_H := by
    rw [map_sub, hproj u_H hu, hker z hz, sub_zero]
  simpa only [heq] using hbdd (u_H - z)

/-- Coercivity lower bound for the ideal PG–LOD bilinear form under coercivity of `a` and
coarse projection stability `‖u_H‖ ≤ C_I * ‖u_H - Q_ideal u_H‖`. -/
theorem pgLodForm_ideal_coercive {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_H V_f : Submodule ℝ V) [CompleteSpace V_f] {α C_I : ℝ} (hα : 0 < α) (hCI : 0 < C_I)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hstab : ∀ u_H : V_H,
      ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖)
    (u_H : V_H) :
    (α / C_I ^ 2) * ‖u_H‖ ^ 2 ≤
      pgLodForm a (V_f.subtypeL.comp (idealCorrector h_a V_f)) V_H u_H u_H := by
  rw [pgLodForm_ideal_eq h_a V_H V_f u_H u_H]
  have h1 : α * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖ ^ 2 ≤
      a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V))
        ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)) :=
    hcoer _
  have h2 : ‖u_H‖ / C_I ≤ ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖ := by
    rw [div_le_iff₀ hCI]
    simpa only [mul_comm C_I, Submodule.norm_coe] using hstab u_H
  have h3 : (‖u_H‖ / C_I) ^ 2 ≤ ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖ ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg u_H) hCI.le) h2 2
  have h4 : α * (‖u_H‖ / C_I) ^ 2 ≤
      α * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h3 hα.le
  calc (α / C_I ^ 2) * ‖u_H‖ ^ 2
      = α * (‖u_H‖ / C_I) ^ 2 := by ring
    _ ≤ a ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V))
          ((u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)) := h4.trans h1

/-- `IsCoercive` witness for the ideal PG–LOD bilinear form on `V_H`. -/
theorem pgLodForm_ideal_isCoercive {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_H V_f : Submodule ℝ V) [CompleteSpace V_f] {α C_I : ℝ} (hα : 0 < α) (hCI : 0 < C_I)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hstab : ∀ u_H : V_H,
      ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖) :
    IsCoercive (pgLodForm a (V_f.subtypeL.comp (idealCorrector h_a V_f)) V_H) := by
  refine ⟨α / C_I ^ 2, by positivity, fun u_H ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact pgLodForm_ideal_coercive h_a V_H V_f hα hCI hcoer hstab u_H

/-- Perturbation coercivity lower bound for PG–LOD when `Q` approximates `idealCorrector h_a V_f`
within tolerance `ε * Real.sqrt β < α / C_I ^ 2`. -/
theorem pgLodForm_coercive_of_perturbation {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x) (V_H V_f : Submodule ℝ V) [CompleteSpace V_f]
    (Q : V →L[ℝ] V) {α β C_I ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hCI : 0 < C_I) (hε : 0 ≤ ε)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hstab : ∀ u_H : V_H,
      ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖)
    (hpert : ∀ u_H : V_H,
      energyNorm a ((idealCorrector h_a V_f (u_H : V) : V) - Q (u_H : V)) ≤ ε * ‖(u_H : V)‖)
    (u_H : V_H) :
    (α / C_I ^ 2 - ε * Real.sqrt β) * ‖u_H‖ ^ 2 ≤ pgLodForm a Q V_H u_H u_H := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set qid := (idealCorrector h_a V_f (u_H : V) : V)
  have hsplit : pgLodForm a Q V_H u_H u_H =
      pgLodForm a (V_f.subtypeL.comp (idealCorrector h_a V_f)) V_H u_H u_H +
        a (qid - Q (u_H : V)) (u_H : V) := by
    simp only [pgLodForm_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hvec : (u_H : V) - Q (u_H : V) = ((u_H : V) - qid) + (qid - Q (u_H : V)) := by abel
    rw [hvec, map_add, add_apply]
  have hid := pgLodForm_ideal_coercive h_a V_H V_f hα hCI hcoer hstab u_H
  have hcs : |a (qid - Q (u_H : V)) (u_H : V)| ≤
      energyNorm a (qid - Q (u_H : V)) * energyNorm a (u_H : V) :=
    abs_apply_le_energyNorm_mul hsym hapsd _ _
  have hE_u : energyNorm a (u_H : V) ≤ Real.sqrt β * ‖u_H‖ := by
    simpa only [Submodule.norm_coe] using energyNorm_le_sqrt_mul_norm hβ.le hbdd (u_H : V)
  have hpert_u : energyNorm a (qid - Q (u_H : V)) ≤ ε * ‖u_H‖ := by
    simpa only [Submodule.norm_coe] using hpert u_H
  have hneg : -((ε * Real.sqrt β) * ‖u_H‖ ^ 2) ≤ a (qid - Q (u_H : V)) (u_H : V) := by
    have hprod : energyNorm a (qid - Q (u_H : V)) * energyNorm a (u_H : V) ≤
        (ε * Real.sqrt β) * ‖u_H‖ ^ 2 := by
      calc energyNorm a (qid - Q (u_H : V)) * energyNorm a (u_H : V)
          ≤ (ε * ‖u_H‖) * (Real.sqrt β * ‖u_H‖) :=
            mul_le_mul hpert_u hE_u (energyNorm_nonneg _ _) (mul_nonneg hε (norm_nonneg _))
        _ = (ε * Real.sqrt β) * ‖u_H‖ ^ 2 := by ring
    have hle_abs := neg_le_of_abs_le (hcs.trans hprod)
    simpa only [neg_mul] using hle_abs
  linarith

/-- Perturbation `IsCoercive` witness for PG–LOD on `V_H`. -/
theorem pgLodForm_isCoercive_of_perturbation {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x) (V_H V_f : Submodule ℝ V) [CompleteSpace V_f]
    (Q : V →L[ℝ] V) {α β C_I ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hCI : 0 < C_I) (hε : 0 ≤ ε)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hstab : ∀ u_H : V_H,
      ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖)
    (hpert : ∀ u_H : V_H,
      energyNorm a ((idealCorrector h_a V_f (u_H : V) : V) - Q (u_H : V)) ≤ ε * ‖(u_H : V)‖)
    (hsmall : ε * Real.sqrt β < α / C_I ^ 2) :
    IsCoercive (pgLodForm a Q V_H) := by
  refine ⟨α / C_I ^ 2 - ε * Real.sqrt β, sub_pos.mpr hsmall, fun u_H ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact pgLodForm_coercive_of_perturbation h_a hsym V_H V_f Q hα hβ hCI hε hcoer hbdd hstab
    hpert u_H

/-- Perturbation `SatisfiesInfSupWith` for PG–LOD on `V_H`, together with the energy-norm
trial inf-sup inequality `γ_pg * energyNorm a (u_H - Q u_H) * ‖u_H‖ ≤ pgLodForm a Q V_H u_H u_H`. -/
theorem pgLodForm_energy_infSup_of_perturbation {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x) (V_H V_f : Submodule ℝ V) [CompleteSpace V_f]
    (Q : V →L[ℝ] V) {α β C_I ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hCI : 0 < C_I) (hε : 0 ≤ ε)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hstab : ∀ u_H : V_H,
      ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - (idealCorrector h_a V_f (u_H : V) : V)‖)
    (hpert : ∀ u_H : V_H,
      energyNorm a ((idealCorrector h_a V_f (u_H : V) : V) - Q (u_H : V)) ≤ ε * ‖(u_H : V)‖)
    (hsmall : ε * Real.sqrt β < α / C_I ^ 2) (u_H : V_H) :
    ((α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε)) *
        energyNorm a ((u_H : V) - Q (u_H : V)) * ‖u_H‖ ≤
      pgLodForm a Q V_H u_H u_H := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set qid := (idealCorrector h_a V_f (u_H : V) : V)
  have htri : energyNorm a ((u_H : V) - Q (u_H : V)) ≤
      energyNorm a ((u_H : V) - qid) + energyNorm a (qid - Q (u_H : V)) := by
    have hvec : (u_H : V) - Q (u_H : V) = ((u_H : V) - qid) + (qid - Q (u_H : V)) := by abel
    rw [hvec]
    exact energyNorm_add_le hsym hapsd _ _
  have hid_le : energyNorm a ((u_H : V) - qid) ≤ Real.sqrt β * ‖u_H‖ := by
    have hsq : energyNorm a ((u_H : V) - qid) ^ 2 ≤ energyNorm a (u_H : V) ^ 2 := by
      rw [sq_energyNorm_eq_sub_add_idealCorrector h_a hsym V_f (u_H : V)]
      linarith [sq_nonneg (energyNorm a qid)]
    have h3 : energyNorm a ((u_H : V) - qid) ≤ energyNorm a (u_H : V) := by
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (energyNorm_nonneg _ _), Real.sqrt_sq (energyNorm_nonneg _ _)] at hs
    have h4 : energyNorm a (u_H : V) ≤ Real.sqrt β * ‖u_H‖ := by
      simpa only [Submodule.norm_coe] using energyNorm_le_sqrt_mul_norm hβ.le hbdd (u_H : V)
    exact h3.trans h4
  have hpert_u : energyNorm a (qid - Q (u_H : V)) ≤ ε * ‖u_H‖ := by
    simpa only [Submodule.norm_coe] using hpert u_H
  have hE_le : energyNorm a ((u_H : V) - Q (u_H : V)) ≤ (Real.sqrt β + ε) * ‖u_H‖ := by
    calc energyNorm a ((u_H : V) - Q (u_H : V))
        ≤ energyNorm a ((u_H : V) - qid) + energyNorm a (qid - Q (u_H : V)) := htri
      _ ≤ Real.sqrt β * ‖u_H‖ + ε * ‖u_H‖ := add_le_add hid_le hpert_u
      _ = (Real.sqrt β + ε) * ‖u_H‖ := by ring
  have hden : 0 < Real.sqrt β + ε := by positivity
  have hcoef : 0 < (α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε) :=
    div_pos (sub_pos.mpr hsmall) hden
  have hcoer_u := pgLodForm_coercive_of_perturbation h_a hsym V_H V_f Q hα hβ hCI hε hcoer hbdd
    hstab hpert u_H
  have hmul : ((α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε)) *
      energyNorm a ((u_H : V) - Q (u_H : V)) * ‖u_H‖ ≤
      ((α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε)) *
        ((Real.sqrt β + ε) * ‖u_H‖) * ‖u_H‖ := by
    have h1 : ((α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε)) *
        energyNorm a ((u_H : V) - Q (u_H : V)) ≤
        ((α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε)) * ((Real.sqrt β + ε) * ‖u_H‖) :=
      mul_le_mul_of_nonneg_left hE_le hcoef.le
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg u_H)
  have heq : ((α / C_I ^ 2 - ε * Real.sqrt β) / (Real.sqrt β + ε)) *
      ((Real.sqrt β + ε) * ‖u_H‖) * ‖u_H‖ = (α / C_I ^ 2 - ε * Real.sqrt β) * ‖u_H‖ ^ 2 := by
    field_simp [hden.ne']
  rw [heq] at hmul
  exact hmul.trans hcoer_u

end CoercivityAndInfSup

section PGLODSolutionsAndError

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coarse PG–LOD solution `u_{H,Q} ∈ V_H`, solving `pgLodForm a Q V_H u_H v_H = ℓ v_H`
for all `v_H ∈ V_H`. -/
def pgLodCoarseSol {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) (ℓ : StrongDual ℝ V) : V_H :=
  h_pg.solutionOfFunctional (ℓ.comp V_H.subtypeL)

/-- Definitional unfolding of `FiniteElement.pgLodCoarseSol`. -/
theorem pgLodCoarseSol_def {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) (ℓ : StrongDual ℝ V) :
    pgLodCoarseSol h_pg ℓ = h_pg.solutionOfFunctional (ℓ.comp V_H.subtypeL) := by
  rfl

/-- Variational characterization of `FiniteElement.pgLodCoarseSol`. -/
theorem apply_pgLodCoarseSol_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) (ℓ : StrongDual ℝ V)
    (v_H : V_H) :
    a ((pgLodCoarseSol h_pg ℓ : V) - Q (pgLodCoarseSol h_pg ℓ : V)) (v_H : V) = ℓ (v_H : V) := by
  rw [pgLodCoarseSol_def, ← pgLodForm_apply a Q V_H]
  exact h_pg.apply_solutionOfFunctional_eq (ℓ.comp V_H.subtypeL) v_H

/-- Uniqueness of `FiniteElement.pgLodCoarseSol`. -/
theorem eq_pgLodCoarseSol {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) {ℓ : StrongDual ℝ V}
    {u_H : V_H} (hu : ∀ v_H : V_H, a ((u_H : V) - Q (u_H : V)) (v_H : V) = ℓ (v_H : V)) :
    u_H = pgLodCoarseSol h_pg ℓ := by
  rw [pgLodCoarseSol_def]
  exact h_pg.eq_solutionOfFunctional fun v_H ↦ hu v_H

/-- The multiscale PG–LOD solution `(I - Q) u_{H,Q} ∈ V`. -/
def pgLodMultiscaleSol {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) (ℓ : StrongDual ℝ V) : V :=
  (pgLodCoarseSol h_pg ℓ : V) - Q (pgLodCoarseSol h_pg ℓ : V)

/-- Definitional unfolding of `FiniteElement.pgLodMultiscaleSol`. -/
theorem pgLodMultiscaleSol_def {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) (ℓ : StrongDual ℝ V) :
    pgLodMultiscaleSol h_pg ℓ =
      (pgLodCoarseSol h_pg ℓ : V) - Q (pgLodCoarseSol h_pg ℓ : V) := by
  rfl

/-- Norm bound on the coarse PG–LOD solution `‖u_{H,Q}‖ ≤ ‖ℓ‖ / α_pg`. -/
theorem norm_pgLodCoarseSol_le {a : V →L[ℝ] V →L[ℝ] ℝ} {Q : V →L[ℝ] V} {V_H : Submodule ℝ V}
    [CompleteSpace V_H] (h_pg : IsCoercive (pgLodForm a Q V_H)) {α_pg : ℝ} (hα : 0 < α_pg)
    (hcoer : ∀ u_H : V_H, α_pg * ‖u_H‖ ^ 2 ≤ pgLodForm a Q V_H u_H u_H) (ℓ : StrongDual ℝ V) :
    ‖(pgLodCoarseSol h_pg ℓ : V)‖ ≤ ‖ℓ‖ / α_pg := by
  have h1 : ‖pgLodCoarseSol h_pg ℓ‖ ≤ ‖ℓ.comp V_H.subtypeL‖ / α_pg := by
    rw [pgLodCoarseSol_def]
    exact h_pg.norm_solutionOfFunctional_le hα (fun u_H ↦ by simpa only [sq] using hcoer u_H)
      (ℓ.comp V_H.subtypeL)
  have hsub_le : ‖V_H.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have h2 : ‖ℓ.comp V_H.subtypeL‖ ≤ ‖ℓ‖ := by
    calc ‖ℓ.comp V_H.subtypeL‖
        ≤ ‖ℓ‖ * ‖V_H.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ℓ‖ * 1 := mul_le_mul_of_nonneg_left hsub_le (norm_nonneg ℓ)
      _ = ‖ℓ‖ := mul_one _
  exact h1.trans (div_le_div_of_nonneg_right h2 hα.le)

/-- **Perturbation error bound for PG–LOD**: comparing the perturbed PG–LOD multiscale
solution against the ideal PG–LOD multiscale solution via the corrector error at `u_H^{ideal}`. -/
theorem energyNorm_pgLodMultiscaleSol_ideal_sub_le
    {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a) (hsym : ∀ x y : V, a x y = a y x)
    (V_H V_f : Submodule ℝ V) [CompleteSpace V_H] [CompleteSpace V_f]
    (Q : V →L[ℝ] V)
    (h_ideal : IsCoercive (pgLodForm a (V_f.subtypeL.comp (idealCorrector h_a V_f)) V_H))
    (h_pg : IsCoercive (pgLodForm a Q V_H))
    {α_pg β ε : ℝ} (hα : 0 < α_pg) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hcoer_pg : ∀ u_H : V_H, α_pg * ‖u_H‖ ^ 2 ≤ pgLodForm a Q V_H u_H u_H)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hpert : ∀ u_H : V_H,
      energyNorm a ((idealCorrector h_a V_f (u_H : V) : V) - Q (u_H : V)) ≤ ε * ‖(u_H : V)‖)
    (ℓ : StrongDual ℝ V) :
    let u_H_id := pgLodCoarseSol h_ideal ℓ
    let δ_id := energyNorm a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V))
    energyNorm a (pgLodMultiscaleSol h_ideal ℓ - pgLodMultiscaleSol h_pg ℓ) ≤
      (((Real.sqrt β + ε) * Real.sqrt β) / α_pg + 1) * δ_id := by
  intro u_H_id δ_id
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set u_H := pgLodCoarseSol h_pg ℓ
  set e_H : V_H := u_H_id - u_H
  have hvar : ∀ v_H : V_H,
      pgLodForm a Q V_H e_H v_H =
        a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) (v_H : V) := by
    intro v_H
    rw [pgLodForm_apply]
    have h1 := apply_pgLodCoarseSol_eq h_ideal ℓ v_H
    have h2 := apply_pgLodCoarseSol_eq h_pg ℓ v_H
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at h1
    have hvec : (e_H : V) - Q (e_H : V) =
        ((u_H_id : V) - (idealCorrector h_a V_f (u_H_id : V) : V)) -
        ((u_H : V) - Q (u_H : V)) +
        ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) := by
      simp only [e_H, Submodule.coe_sub, map_sub]
      abel
    rw [hvec, map_add, add_apply, map_sub, sub_apply, h1, h2, sub_self, zero_add]
  have he_norm : ‖e_H‖ ≤ (Real.sqrt β / α_pg) * δ_id := by
    have h1 : α_pg * ‖e_H‖ ^ 2 ≤ pgLodForm a Q V_H e_H e_H := hcoer_pg e_H
    rw [hvar e_H] at h1
    have hcs : |a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) (e_H : V)| ≤
        δ_id * energyNorm a (e_H : V) :=
      abs_apply_le_energyNorm_mul hsym hapsd _ _
    have hE : energyNorm a (e_H : V) ≤ Real.sqrt β * ‖e_H‖ := by
      simpa only [Submodule.norm_coe] using energyNorm_le_sqrt_mul_norm hβ.le hbdd (e_H : V)
    have h2 : α_pg * ‖e_H‖ ^ 2 ≤ (δ_id * Real.sqrt β) * ‖e_H‖ := by
      calc α_pg * ‖e_H‖ ^ 2
          ≤ a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) (e_H : V) := h1
        _ ≤ |a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) (e_H : V)| :=
            le_abs_self _
        _ ≤ δ_id * energyNorm a (e_H : V) := hcs
        _ ≤ δ_id * (Real.sqrt β * ‖e_H‖) := mul_le_mul_of_nonneg_left hE (energyNorm_nonneg _ _)
        _ = (δ_id * Real.sqrt β) * ‖e_H‖ := by ring
    rcases eq_or_lt_of_le (norm_nonneg e_H) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg β) hα.le) (energyNorm_nonneg _ _)
    · have h3 : α_pg * ‖e_H‖ ≤ δ_id * Real.sqrt β := by
        have h2' : (α_pg * ‖e_H‖) * ‖e_H‖ ≤ (δ_id * Real.sqrt β) * ‖e_H‖ := by
          nlinarith [sq ‖e_H‖]
        exact le_of_mul_le_mul_right h2' hpos
      have hdiv : ‖e_H‖ ≤ (δ_id * Real.sqrt β) / α_pg := (le_div_iff₀' hα).mpr h3
      calc ‖e_H‖ ≤ (δ_id * Real.sqrt β) / α_pg := hdiv
        _ = (Real.sqrt β / α_pg) * δ_id := by ring
  have hdiff : pgLodMultiscaleSol h_ideal ℓ - pgLodMultiscaleSol h_pg ℓ =
      ((e_H : V) - Q (e_H : V)) - ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) := by
    simp only [pgLodMultiscaleSol_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      e_H, Submodule.coe_sub, map_sub]
    abel
  have hQ_eH : energyNorm a ((e_H : V) - Q (e_H : V)) ≤ (Real.sqrt β + ε) * ‖e_H‖ := by
    set qid := (idealCorrector h_a V_f (e_H : V) : V)
    have hsplit : (e_H : V) - Q (e_H : V) = ((e_H : V) - qid) + (qid - Q (e_H : V)) := by abel
    rw [hsplit]
    have htri := energyNorm_add_le hsym hapsd ((e_H : V) - qid) (qid - Q (e_H : V))
    have hid_le : energyNorm a ((e_H : V) - qid) ≤ Real.sqrt β * ‖e_H‖ := by
      have hsq : energyNorm a ((e_H : V) - qid) ^ 2 ≤ energyNorm a (e_H : V) ^ 2 := by
        rw [sq_energyNorm_eq_sub_add_idealCorrector h_a hsym V_f (e_H : V)]
        linarith [sq_nonneg (energyNorm a qid)]
      have hsq2 : energyNorm a ((e_H : V) - qid) ≤ energyNorm a (e_H : V) := by
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (energyNorm_nonneg _ _), Real.sqrt_sq (energyNorm_nonneg _ _)] at hs
      have hE : energyNorm a (e_H : V) ≤ Real.sqrt β * ‖e_H‖ := by
        simpa only [Submodule.norm_coe] using energyNorm_le_sqrt_mul_norm hβ.le hbdd (e_H : V)
      exact hsq2.trans hE
    have hpert_e : energyNorm a (qid - Q (e_H : V)) ≤ ε * ‖e_H‖ := by
      simpa only [Submodule.norm_coe] using hpert e_H
    calc energyNorm a (((e_H : V) - qid) + (qid - Q (e_H : V)))
        ≤ energyNorm a ((e_H : V) - qid) + energyNorm a (qid - Q (e_H : V)) := htri
      _ ≤ Real.sqrt β * ‖e_H‖ + ε * ‖e_H‖ := add_le_add hid_le hpert_e
      _ = (Real.sqrt β + ε) * ‖e_H‖ := by ring
  rw [hdiff]
  have htri_fin := energyNorm_sub_le hsym hapsd ((e_H : V) - Q (e_H : V))
    ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V))
  calc energyNorm a (((e_H : V) - Q (e_H : V)) -
          ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)))
      ≤ energyNorm a ((e_H : V) - Q (e_H : V)) + δ_id := htri_fin
    _ ≤ (Real.sqrt β + ε) * ‖e_H‖ + δ_id := add_le_add hQ_eH le_rfl
    _ ≤ (Real.sqrt β + ε) * ((Real.sqrt β / α_pg) * δ_id) + δ_id := by
        have hpos : 0 ≤ Real.sqrt β + ε := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left he_norm hpos) le_rfl
    _ = (((Real.sqrt β + ε) * Real.sqrt β) / α_pg + 1) * δ_id := by ring

/-- Energy-norm discrepancy between the ideal Galerkin LOD solution and the ideal Petrov–Galerkin
LOD solution due to the un-corrected right-hand side `ℓ (Q_ideal e_H)`. -/
theorem energyNorm_galerkin_sub_pgLodIdeal_le [CompleteSpace V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a) (_hsym : ∀ x y : V, a x y = a y x)
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_H : Submodule ℝ V) [CompleteSpace V_H] [CompleteSpace (V_H.map ι.toLinearMap)]
    (h_ideal : IsCoercive (pgLodForm a
      ((fineScaleSubmodule ι hι V_H).subtypeL.comp
        (idealCorrector h_a (fineScaleSubmodule ι hι V_H))) V_H))
    {α C_I C_f H_h : ℝ} (hα : 0 < α) (hCI : 0 ≤ C_I) (hCf : 0 ≤ C_f) (hHh : 0 ≤ H_h)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hstab : ∀ u_H : V_H, ‖(u_H : V)‖ ≤
      C_I * ‖(u_H : V) - (idealCorrector h_a (fineScaleSubmodule ι hι V_H) (u_H : V) : V)‖)
    (hfine : ∀ w ∈ fineScaleSubmodule ι hι V_H, ‖ι w‖ ≤ C_f * H_h * ‖w‖)
    (f : H) :
    let u_gal :=
      (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_H) (ι.gelfandDual f) : V)
    let u_pg := pgLodMultiscaleSol h_ideal (ι.gelfandDual f)
    energyNorm a (u_gal - u_pg) ≤ (C_f * (C_I + 1) / Real.sqrt α) * H_h * ‖f‖ := by
  intro u_gal u_pg
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set V_f := fineScaleSubmodule ι hι V_H
  set Q_id := idealCorrector h_a V_f
  have hu_mem : u_gal ∈ idealMultiscaleSpace h_a ι hι V_H :=
    (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_H) (ι.gelfandDual f)).2
  rw [idealMultiscaleSpace_def, LinearMap.mem_range] at hu_mem
  rcases hu_mem with ⟨u_H_gal, hu_gal_eq⟩
  have hlod_eq : ∀ v_H : V_H,
      lodReconstruct h_a ι hι V_H v_H = (v_H : V) - (Q_id (v_H : V) : V) := by
    intro v_H
    have heq := idealCorrector_fineScaleSubmodule_eq_neg h_a ι hι V_H (v_H : V)
    have heq' : (fineScaleCorrector h_a ι hι V_H (v_H : V) : V) = -(Q_id (v_H : V) : V) := by
      have hsub := congrArg (fun x : fineScaleSubmodule ι hι V_H ↦ -(x : V)) heq
      simpa only [Submodule.coe_neg, neg_neg] using hsub.symm
    rw [lodReconstruct_def, heq', sub_eq_add_neg]
  set u_H_pg : V_H := pgLodCoarseSol h_ideal (ι.gelfandDual f)
  set e_H : V_H := u_H_gal - u_H_pg
  set diff : V := (e_H : V) - (Q_id (e_H : V) : V)
  have hdiff_eq : u_gal - u_pg = diff := by
    have hgal_eq' : u_gal = (u_H_gal : V) - (Q_id (u_H_gal : V) : V) := by
      rw [← hu_gal_eq]
      exact hlod_eq u_H_gal
    have hpg_eq' : u_pg = (u_H_pg : V) - (Q_id (u_H_pg : V) : V) := rfl
    simp only [diff, e_H, Submodule.coe_sub, map_sub, hgal_eq', hpg_eq']
    abel
  rw [hdiff_eq]
  have hsq : energyNorm a diff ^ 2 = -⟪f, ι (Q_id (e_H : V) : V)⟫_ℝ := by
    rw [sq_energyNorm hapsd]
    have horth1 : a diff (Q_id (e_H : V) : V) = 0 :=
      apply_sub_idealCorrector_eq_zero h_a V_f (e_H : V) (Q_id (e_H : V)).2
    have ha_diff : a diff diff = a diff (e_H : V) := by
      conv_lhs => arg 2; rw [show diff = (e_H : V) - (Q_id (e_H : V) : V) from rfl]
      rw [map_sub (a diff), horth1, sub_zero]
    have ha_gal : a u_gal (e_H : V) = ι.gelfandDual f diff := by
      have horth_gal : a u_gal (Q_id (e_H : V) : V) = 0 := by
        rw [← hu_gal_eq]
        exact apply_lodReconstruct_eq_zero h_a ι hι V_H u_H_gal (Q_id (e_H : V)).2
      have hmem_diff : diff ∈ idealMultiscaleSpace h_a ι hι V_H := by
        rw [idealMultiscaleSpace_def, LinearMap.mem_range]
        exact ⟨e_H, hlod_eq e_H⟩
      have hgal_sol := h_a.apply_galerkinSolution_eq (idealMultiscaleSpace h_a ι hι V_H)
        (ι.gelfandDual f) hmem_diff
      change a u_gal diff = ι.gelfandDual f diff at hgal_sol
      rw [← hgal_sol]
      conv_rhs => arg 2; rw [show diff = (e_H : V) - (Q_id (e_H : V) : V) from rfl]
      rw [map_sub (a u_gal), horth_gal, sub_zero]
    have ha_pg : a u_pg (e_H : V) = ι.gelfandDual f (e_H : V) := by
      have hpg := apply_pgLodCoarseSol_eq h_ideal (ι.gelfandDual f) e_H
      simpa only [pgLodMultiscaleSol_def, u_pg, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply] using hpg
    rw [ha_diff, ← hdiff_eq, map_sub, sub_apply, ha_gal, ha_pg]
    have hlin : ι.gelfandDual f diff - ι.gelfandDual f (e_H : V) =
        -ι.gelfandDual f (Q_id (e_H : V) : V) := by
      dsimp only [diff]
      rw [map_sub]
      ring
    rw [hlin, ContinuousLinearMap.gelfandDual_apply]
  have hnorm_e : ‖(e_H : V)‖ ≤ C_I * ‖diff‖ := hstab e_H
  have hnorm_Q : ‖(Q_id (e_H : V) : V)‖ ≤ (C_I + 1) * ‖diff‖ := by
    have heq : (Q_id (e_H : V) : V) = (e_H : V) - diff := by
      dsimp only [diff]
      abel
    rw [heq]
    calc ‖(e_H : V) - diff‖
        ≤ ‖(e_H : V)‖ + ‖diff‖ := norm_sub_le _ _
      _ ≤ C_I * ‖diff‖ + ‖diff‖ := add_le_add hnorm_e le_rfl
      _ = (C_I + 1) * ‖diff‖ := by ring
  have hnorm_diff : ‖diff‖ ≤ energyNorm a diff / Real.sqrt α := by
    have h1 := sqrt_mul_norm_le_energyNorm hα.le hcoer diff
    exact (le_div_iff₀' (Real.sqrt_pos.mpr hα)).mpr h1
  have hfine_Q : ‖ι (Q_id (e_H : V) : V)‖ ≤ C_f * H_h * ‖(Q_id (e_H : V) : V)‖ :=
    hfine _ (Q_id (e_H : V)).2
  rcases eq_or_lt_of_le (energyNorm_nonneg a diff) with h0 | hpos
  · rw [← h0]
    positivity
  · have hbound : energyNorm a diff * energyNorm a diff ≤
        ((C_f * (C_I + 1) / Real.sqrt α) * H_h * ‖f‖) * energyNorm a diff := by
      calc energyNorm a diff * energyNorm a diff
          = energyNorm a diff ^ 2 := (sq _).symm
        _ = -⟪f, ι (Q_id (e_H : V) : V)⟫_ℝ := hsq
        _ ≤ |⟪f, ι (Q_id (e_H : V) : V)⟫_ℝ| := neg_le_abs _
        _ ≤ ‖f‖ * ‖ι (Q_id (e_H : V) : V)‖ := abs_real_inner_le_norm f _
        _ ≤ ‖f‖ * (C_f * H_h * ‖(Q_id (e_H : V) : V)‖) :=
            mul_le_mul_of_nonneg_left hfine_Q (norm_nonneg f)
        _ ≤ ‖f‖ * (C_f * H_h * ((C_I + 1) * ‖diff‖)) := by
            have hnn : 0 ≤ C_f * H_h := mul_nonneg hCf hHh
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_Q hnn) (norm_nonneg f)
        _ ≤ ‖f‖ * (C_f * H_h * ((C_I + 1) * (energyNorm a diff / Real.sqrt α))) := by
            have hnn1 : 0 ≤ C_f * H_h := mul_nonneg hCf hHh
            have hnn2 : 0 ≤ C_I + 1 := by linarith
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_diff hnn2) hnn1)
              (norm_nonneg f)
        _ = ((C_f * (C_I + 1) / Real.sqrt α) * H_h * ‖f‖) * energyNorm a diff := by ring
    exact le_of_mul_le_mul_right hbound hpos

/-- **PG–LOD convergence estimate (`O(H + ε) ‖f‖`)**: combines the ideal Galerkin LOD error,
the ideal PG–LOD right-hand side discrepancy, and the localized perturbation error into both
a multiscale energy-norm bound and a coarse `H`-norm bound. -/
theorem pgLod_convergence_of_perturbation [CompleteSpace V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a) (hsym : ∀ x y : V, a x y = a y x)
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_H : Submodule ℝ V) [CompleteSpace V_H] [CompleteSpace (V_H.map ι.toLinearMap)]
    (Q : V →L[ℝ] V)
    (h_ideal : IsCoercive (pgLodForm a
      ((fineScaleSubmodule ι hι V_H).subtypeL.comp
        (idealCorrector h_a (fineScaleSubmodule ι hι V_H))) V_H))
    (h_pg : IsCoercive (pgLodForm a Q V_H))
    {α β α_pg_id α_pg C_I C_f H_h ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα_id : 0 < α_pg_id) (hα_pg : 0 < α_pg)
    (hCI : 0 ≤ C_I) (hCf : 0 ≤ C_f) (hHh : 0 ≤ H_h) (hε : 0 ≤ ε)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hcoer_id : ∀ u_H : V_H, α_pg_id * ‖u_H‖ ^ 2 ≤
      pgLodForm a ((fineScaleSubmodule ι hι V_H).subtypeL.comp
        (idealCorrector h_a (fineScaleSubmodule ι hι V_H))) V_H u_H u_H)
    (hcoer_pg : ∀ u_H : V_H, α_pg * ‖u_H‖ ^ 2 ≤ pgLodForm a Q V_H u_H u_H)
    (hstab : ∀ u_H : V_H, ‖(u_H : V)‖ ≤
      C_I * ‖(u_H : V) - (idealCorrector h_a (fineScaleSubmodule ι hι V_H) (u_H : V) : V)‖)
    (hfine : ∀ w ∈ fineScaleSubmodule ι hι V_H, ‖ι w‖ ≤ C_f * H_h * ‖w‖)
    (hpert : ∀ u_H : V_H, energyNorm a
      ((idealCorrector h_a (fineScaleSubmodule ι hι V_H) (u_H : V) : V) - Q (u_H : V)) ≤
        ε * ‖(u_H : V)‖)
    (hQ_fine : ∀ u_H : V_H, Q (u_H : V) ∈ fineScaleSubmodule ι hι V_H)
    (f : H) :
    let u := h_a.solutionOfFunctional (ι.gelfandDual f)
    let u_H_pg := (pgLodCoarseSol h_pg (ι.gelfandDual f) : V)
    let u_pg_ms := pgLodMultiscaleSol h_pg (ι.gelfandDual f)
    let C_H_ms := C_f * (C_I + 2) / Real.sqrt α
    let C_eps_ms := (((Real.sqrt β + ε) * Real.sqrt β) / α_pg + 1) * (‖ι‖ / α_pg_id)
    let C_H_tot := (‖ι‖ / Real.sqrt α + 1) * C_H_ms +
      C_f * ((Real.sqrt β + ε) / Real.sqrt α) * (‖ι‖ / α_pg)
    let C_eps_tot := (‖ι‖ / Real.sqrt α + 1) * C_eps_ms
    energyNorm a (u - u_pg_ms) ≤ (C_H_ms * H_h + C_eps_ms * ε) * ‖f‖ ∧
    ‖ι (u - u_H_pg)‖ + energyNorm a (u - u_pg_ms) ≤ (C_H_tot * H_h + C_eps_tot * ε) * ‖f‖ := by
  intro u u_H_pg u_pg_ms C_H_ms C_eps_ms C_H_tot C_eps_tot
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set V_f := fineScaleSubmodule ι hι V_H
  set u_gal :=
    (h_a.galerkinSolution (idealMultiscaleSpace h_a ι hι V_H) (ι.gelfandDual f) : V)
  set u_id := pgLodMultiscaleSol h_ideal (ι.gelfandDual f)
  have h1 : energyNorm a (u - u_gal) ≤ C_f * (H_h / Real.sqrt α) * ‖f‖ := by
    rw [energyNorm_def]
    exact energyNorm_solutionOfFunctional_sub_galerkinSolution_le_of_fineScale_bound h_a hsym
      ι hι V_H hα hcoer hCf hHh hfine f
  have h2 : energyNorm a (u_gal - u_id) ≤ (C_f * (C_I + 1) / Real.sqrt α) * H_h * ‖f‖ :=
    energyNorm_galerkin_sub_pgLodIdeal_le h_a hsym ι hι V_H h_ideal hα hCI hCf hHh hcoer
      hstab hfine f
  have h3_pert := energyNorm_pgLodMultiscaleSol_ideal_sub_le h_a hsym V_H V_f Q h_ideal h_pg
    hα_pg hβ hε hcoer_pg hbdd hpert (ι.gelfandDual f)
  set u_H_id := pgLodCoarseSol h_ideal (ι.gelfandDual f)
  have hnorm_gelf : ‖ι.gelfandDual f‖ ≤ ‖ι‖ * ‖f‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg ι) (norm_nonneg f))]
    intro v
    rw [ContinuousLinearMap.gelfandDual_apply]
    calc |⟪f, ι v⟫_ℝ|
        ≤ ‖f‖ * ‖ι v‖ := abs_real_inner_le_norm f (ι v)
      _ ≤ ‖f‖ * (‖ι‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm v) (norm_nonneg f)
      _ = (‖ι‖ * ‖f‖) * ‖v‖ := by ring
  have hu_H_id_norm : ‖(u_H_id : V)‖ ≤ (‖ι‖ / α_pg_id) * ‖f‖ := by
    have hnorm := norm_pgLodCoarseSol_le h_ideal hα_id hcoer_id (ι.gelfandDual f)
    have hdiv := div_le_div_of_nonneg_right hnorm_gelf hα_id.le
    calc ‖(u_H_id : V)‖
        ≤ ‖ι.gelfandDual f‖ / α_pg_id := hnorm
      _ ≤ (‖ι‖ * ‖f‖) / α_pg_id := hdiv
      _ = (‖ι‖ / α_pg_id) * ‖f‖ := by ring
  have hδ_le : energyNorm a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) ≤
      ε * ((‖ι‖ / α_pg_id) * ‖f‖) :=
    (hpert u_H_id).trans (mul_le_mul_of_nonneg_left hu_H_id_norm hε)
  have h3 : energyNorm a (u_id - u_pg_ms) ≤ C_eps_ms * ε * ‖f‖ := by
    have hcoef_nn : 0 ≤ ((Real.sqrt β + ε) * Real.sqrt β) / α_pg + 1 := by positivity
    calc energyNorm a (u_id - u_pg_ms)
        ≤ (((Real.sqrt β + ε) * Real.sqrt β) / α_pg + 1) *
            energyNorm a ((idealCorrector h_a V_f (u_H_id : V) : V) - Q (u_H_id : V)) :=
          h3_pert
      _ ≤ (((Real.sqrt β + ε) * Real.sqrt β) / α_pg + 1) * (ε * ((‖ι‖ / α_pg_id) * ‖f‖)) :=
          mul_le_mul_of_nonneg_left hδ_le hcoef_nn
      _ = C_eps_ms * ε * ‖f‖ := by dsimp only [C_eps_ms]; ring
  have hms : energyNorm a (u - u_pg_ms) ≤ (C_H_ms * H_h + C_eps_ms * ε) * ‖f‖ := by
    have hsplit1 : u - u_pg_ms = (u - u_gal) + ((u_gal - u_id) + (u_id - u_pg_ms)) := by abel
    rw [hsplit1]
    have htri1 := energyNorm_add_le hsym hapsd (u - u_gal) ((u_gal - u_id) + (u_id - u_pg_ms))
    have htri2 := energyNorm_add_le hsym hapsd (u_gal - u_id) (u_id - u_pg_ms)
    calc energyNorm a ((u - u_gal) + ((u_gal - u_id) + (u_id - u_pg_ms)))
        ≤ energyNorm a (u - u_gal) +
            (energyNorm a (u_gal - u_id) + energyNorm a (u_id - u_pg_ms)) :=
          htri1.trans (add_le_add le_rfl htri2)
      _ ≤ C_f * (H_h / Real.sqrt α) * ‖f‖ +
            ((C_f * (C_I + 1) / Real.sqrt α) * H_h * ‖f‖ + C_eps_ms * ε * ‖f‖) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = (C_H_ms * H_h + C_eps_ms * ε) * ‖f‖ := by dsimp only [C_H_ms]; ring
  refine ⟨hms, ?_⟩
  set u_H_sub := pgLodCoarseSol h_pg (ι.gelfandDual f)
  have hu_H_norm : ‖(u_H_sub : V)‖ ≤ (‖ι‖ / α_pg) * ‖f‖ := by
    have hnorm := norm_pgLodCoarseSol_le h_pg hα_pg hcoer_pg (ι.gelfandDual f)
    have hdiv := div_le_div_of_nonneg_right hnorm_gelf hα_pg.le
    calc ‖(u_H_sub : V)‖
        ≤ ‖ι.gelfandDual f‖ / α_pg := hnorm
      _ ≤ (‖ι‖ * ‖f‖) / α_pg := hdiv
      _ = (‖ι‖ / α_pg) * ‖f‖ := by ring
  have hQ_norm : ‖Q u_H_pg‖ ≤ ((Real.sqrt β + ε) / Real.sqrt α) * ‖u_H_pg‖ := by
    set qid := (idealCorrector h_a V_f u_H_pg : V)
    have hE_qid : energyNorm a qid ≤ Real.sqrt β * ‖u_H_pg‖ :=
      (energyNorm_idealCorrector_le h_a hsym V_f u_H_pg).trans
        (energyNorm_le_sqrt_mul_norm hβ.le hbdd u_H_pg)
    have hE_diff : energyNorm a (qid - Q u_H_pg) ≤ ε * ‖u_H_pg‖ := hpert u_H_sub
    have hQ_split : Q u_H_pg = qid - (qid - Q u_H_pg) := by abel
    have hE_Q : energyNorm a (Q u_H_pg) ≤ (Real.sqrt β + ε) * ‖u_H_pg‖ := by
      rw [hQ_split]
      calc energyNorm a (qid - (qid - Q u_H_pg))
          ≤ energyNorm a qid + energyNorm a (qid - Q u_H_pg) :=
            energyNorm_sub_le hsym hapsd _ _
        _ ≤ Real.sqrt β * ‖u_H_pg‖ + ε * ‖u_H_pg‖ := add_le_add hE_qid hE_diff
        _ = (Real.sqrt β + ε) * ‖u_H_pg‖ := by ring
    have hlow := sqrt_mul_norm_le_energyNorm hα.le hcoer (Q u_H_pg)
    rw [← le_div_iff₀' (Real.sqrt_pos.mpr hα)] at hlow
    calc ‖Q u_H_pg‖
        ≤ energyNorm a (Q u_H_pg) / Real.sqrt α := hlow
      _ ≤ ((Real.sqrt β + ε) * ‖u_H_pg‖) / Real.sqrt α :=
          div_le_div_of_nonneg_right hE_Q (Real.sqrt_nonneg α)
      _ = ((Real.sqrt β + ε) / Real.sqrt α) * ‖u_H_pg‖ := by ring
  have hι_Q : ‖ι (Q u_H_pg)‖ ≤
      C_f * ((Real.sqrt β + ε) / Real.sqrt α) * (‖ι‖ / α_pg) * H_h * ‖f‖ := by
    have hf1 := hfine (Q u_H_pg) (hQ_fine u_H_sub)
    calc ‖ι (Q u_H_pg)‖
        ≤ C_f * H_h * ‖Q u_H_pg‖ := hf1
      _ ≤ C_f * H_h * (((Real.sqrt β + ε) / Real.sqrt α) * ‖u_H_pg‖) :=
          mul_le_mul_of_nonneg_left hQ_norm (mul_nonneg hCf hHh)
      _ ≤ C_f * H_h * (((Real.sqrt β + ε) / Real.sqrt α) * ((‖ι‖ / α_pg) * ‖f‖)) := by
          have hnn : 0 ≤ (Real.sqrt β + ε) / Real.sqrt α := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_H_norm hnn)
            (mul_nonneg hCf hHh)
      _ = C_f * ((Real.sqrt β + ε) / Real.sqrt α) * (‖ι‖ / α_pg) * H_h * ‖f‖ := by ring
  have hι_ms : ‖ι (u - u_pg_ms)‖ ≤ (‖ι‖ / Real.sqrt α) * energyNorm a (u - u_pg_ms) := by
    have hlow := sqrt_mul_norm_le_energyNorm hα.le hcoer (u - u_pg_ms)
    have hnorm_u : ‖u - u_pg_ms‖ ≤ energyNorm a (u - u_pg_ms) / Real.sqrt α :=
      (le_div_iff₀' (Real.sqrt_pos.mpr hα)).mpr hlow
    calc ‖ι (u - u_pg_ms)‖
        ≤ ‖ι‖ * ‖u - u_pg_ms‖ := ι.le_opNorm _
      _ ≤ ‖ι‖ * (energyNorm a (u - u_pg_ms) / Real.sqrt α) :=
          mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg ι)
      _ = (‖ι‖ / Real.sqrt α) * energyNorm a (u - u_pg_ms) := by ring
  have hsplit_u : u - u_H_pg = (u - u_pg_ms) - Q u_H_pg := by
    dsimp only [u_pg_ms, u_H_pg]
    rw [pgLodMultiscaleSol_def]
    abel
  have hι_coarse : ‖ι (u - u_H_pg)‖ ≤ ‖ι (u - u_pg_ms)‖ + ‖ι (Q u_H_pg)‖ := by
    rw [hsplit_u, map_sub]
    exact norm_sub_le _ _
  calc ‖ι (u - u_H_pg)‖ + energyNorm a (u - u_pg_ms)
      ≤ (‖ι (u - u_pg_ms)‖ + ‖ι (Q u_H_pg)‖) + energyNorm a (u - u_pg_ms) :=
        add_le_add hι_coarse le_rfl
    _ ≤ ((‖ι‖ / Real.sqrt α) * energyNorm a (u - u_pg_ms) +
          C_f * ((Real.sqrt β + ε) / Real.sqrt α) * (‖ι‖ / α_pg) * H_h * ‖f‖) +
          energyNorm a (u - u_pg_ms) :=
        add_le_add (add_le_add hι_ms hι_Q) le_rfl
    _ = (‖ι‖ / Real.sqrt α + 1) * energyNorm a (u - u_pg_ms) +
          C_f * ((Real.sqrt β + ε) / Real.sqrt α) * (‖ι‖ / α_pg) * H_h * ‖f‖ := by ring
    _ ≤ (‖ι‖ / Real.sqrt α + 1) * ((C_H_ms * H_h + C_eps_ms * ε) * ‖f‖) +
          C_f * ((Real.sqrt β + ε) / Real.sqrt α) * (‖ι‖ / α_pg) * H_h * ‖f‖ := by
        gcongr
    _ = (C_H_tot * H_h + C_eps_tot * ε) * ‖f‖ := by
        dsimp only [C_H_tot, C_eps_tot]
        ring

end PGLODSolutionsAndError

section NonVacuityWitness

private def pgWitnessProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 0

private def pgWitnessProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 1

private def pgWitnessBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  pgWitnessProj0.smulRight pgWitnessProj0 +
    (2 : ℝ) • pgWitnessProj1.smulRight pgWitnessProj1 +
    pgWitnessProj0.smulRight pgWitnessProj1 +
    pgWitnessProj1.smulRight pgWitnessProj0

private theorem pgWitnessBilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    pgWitnessBilin u v = u 0 * v 0 + 2 * (u 1 * v 1) + u 0 * v 1 + u 1 * v 0 := by
  simp only [pgWitnessBilin, pgWitnessProj0, pgWitnessProj1, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private theorem pgWitnessBilin_isCoercive : IsCoercive pgWitnessBilin := by
  refine ⟨1 / 3, by norm_num, fun u ↦ ?_⟩
  rw [pgWitnessBilin_apply, mul_assoc, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (2 * u 0 + 3 * u 1), sq_nonneg (u 1)]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: on coarse subspace `V_H = span{e₀}` and
fine subspace `V_f = span{e₁}`, the ideal PG–LOD form `pgLodForm` is coercive, its multiscale
stiffness matrix `pgLodMatrix` is invertible, and `pgLodCoarseSol` and `pgLodMultiscaleSol`
are nontrivial and satisfy `pgLodForm a Q V_H`. -/
theorem exists_petrovGalerkinLOD_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_a : IsCoercive a)
      (V_H V_f : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : CompleteSpace V_H)
      (_ : CompleteSpace V_f)
      (h_pg : IsCoercive (pgLodForm a (V_f.subtypeL.comp (idealCorrector h_a V_f)) V_H))
      (Φ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsUnit (pgLodMatrix a (V_f.subtypeL.comp (idealCorrector h_a V_f)) Φ) ∧
      (pgLodCoarseSol h_pg ℓ : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      pgLodMultiscaleSol h_pg ℓ ≠ (pgLodCoarseSol h_pg ℓ : EuclideanSpace ℝ (Fin 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
  have hrange : Set.range Φ = {e0} := by
    ext x
    simp [Φ]
  let V_H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ (Set.range Φ)
  let V_f : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e1}
  have hcomp_H : CompleteSpace V_H := by
    have : FiniteDimensional ℝ V_H := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
    exact FiniteDimensional.completeSpace ℝ _
  have hcomp_f : CompleteSpace V_f := by
    have : FiniteDimensional ℝ V_f := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e1)
    exact FiniteDimensional.completeSpace ℝ _
  let Q := V_f.subtypeL.comp (idealCorrector pgWitnessBilin_isCoercive V_f)
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [e0] at this
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simp only [Fin.sum_univ_one, Φ] at hg
    exact (smul_eq_zero.mp hg).resolve_right he0_ne
  have hstab : ∀ u_H : V_H,
      ‖(u_H : EuclideanSpace ℝ (Fin 2))‖ ≤
        1 * ‖(u_H : EuclideanSpace ℝ (Fin 2)) -
          (idealCorrector pgWitnessBilin_isCoercive V_f (u_H : EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2))‖ := by
    intro u_H
    rw [one_mul]
    have hu_mem := u_H.2
    change (u_H : EuclideanSpace ℝ (Fin 2)) ∈ Submodule.span ℝ (Set.range Φ) at hu_mem
    rw [hrange, Submodule.mem_span_singleton] at hu_mem
    rcases hu_mem with ⟨c, hc⟩
    have hq_mem := (idealCorrector pgWitnessBilin_isCoercive V_f (u_H : EuclideanSpace ℝ (Fin 2))).2
    rw [Submodule.mem_span_singleton] at hq_mem
    rcases hq_mem with ⟨d, hd⟩
    rw [← hd, ← hc]
    have hsq1 : ‖c • e0 - d • e1‖ ^ 2 = c ^ 2 + d ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e0, e1, sq]
    have hsq2 : ‖c • e0‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e0, sq]
    have hsq_le : ‖c • e0‖ ^ 2 ≤ ‖c • e0 - d • e1‖ ^ 2 := by
      rw [hsq1, hsq2]
      linarith [sq_nonneg d]
    have hs := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  have hcoer_v : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ pgWitnessBilin v v := by
    intro v
    rw [pgWitnessBilin_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * v 0 + 3 * v 1), sq_nonneg (v 1)]
  have h_pg := pgLodForm_ideal_isCoercive pgWitnessBilin_isCoercive V_H V_f
    (by norm_num) zero_lt_one hcoer_v hstab
  have hunit : IsUnit (pgLodMatrix pgWitnessBilin Q Φ) := by
    refine isUnit_pgLodMatrix pgWitnessBilin Q Φ hli (by norm_num : (0 : ℝ) < 1 / 3) fun u_H ↦ ?_
    have hc := pgLodForm_ideal_coercive pgWitnessBilin_isCoercive V_H V_f (by norm_num)
      zero_lt_one hcoer_v hstab u_H
    simpa only [one_pow, div_one, Submodule.norm_coe] using hc
  refine ⟨pgWitnessBilin, pgWitnessBilin_isCoercive, V_H, V_f, hcomp_H, hcomp_f, h_pg, Φ,
    pgWitnessProj0, hunit, ?_, ?_⟩
  · intro hsol0
    have h1 := apply_pgLodCoarseSol_eq h_pg pgWitnessProj0 ⟨e0, Submodule.subset_span ⟨0, rfl⟩⟩
    rw [hsol0, map_zero, zero_sub, map_neg, map_zero, neg_zero, zero_apply] at h1
    simp [pgWitnessProj0, e0] at h1
  · intro heq
    have hsub : Q (pgLodCoarseSol h_pg pgWitnessProj0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      sub_eq_self.mp heq
    have hsol_mem := (pgLodCoarseSol h_pg pgWitnessProj0).2
    change (pgLodCoarseSol h_pg pgWitnessProj0 : EuclideanSpace ℝ (Fin 2)) ∈
      Submodule.span ℝ (Set.range Φ) at hsol_mem
    rw [hrange, Submodule.mem_span_singleton] at hsol_mem
    rcases hsol_mem with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hsol0 : (pgLodCoarseSol h_pg pgWitnessProj0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
        rw [← hc, hc0, zero_smul]
      have h1 := apply_pgLodCoarseSol_eq h_pg pgWitnessProj0 ⟨e0, Submodule.subset_span ⟨0, rfl⟩⟩
      rw [hsol0, map_zero, zero_sub, map_neg, map_zero, neg_zero, zero_apply] at h1
      simp [pgWitnessProj0, e0] at h1
    have h2 := apply_idealCorrector_eq pgWitnessBilin_isCoercive V_f
      (pgLodCoarseSol h_pg pgWitnessProj0 : EuclideanSpace ℝ (Fin 2))
      (Submodule.subset_span (Set.mem_singleton e1))
    change pgWitnessBilin (Q (pgLodCoarseSol h_pg pgWitnessProj0 : EuclideanSpace ℝ (Fin 2))) e1 =
      pgWitnessBilin (pgLodCoarseSol h_pg pgWitnessProj0 : EuclideanSpace ℝ (Fin 2)) e1 at h2
    rw [hsub, map_zero, zero_apply, ← hc, map_smul, smul_apply, smul_eq_mul,
      pgWitnessBilin_apply] at h2
    have hvals : e0 0 * e1 0 + 2 * (e0 1 * e1 1) + e0 0 * e1 1 + e0 1 * e1 0 = 1 := by
      simp [e0, e1]
    rw [hvals, mul_one] at h2
    exact hc_ne h2.symm

end NonVacuityWitness

end FiniteElement

end

end
