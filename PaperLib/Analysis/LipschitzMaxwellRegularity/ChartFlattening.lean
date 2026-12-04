module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryPullback
public import PaperLib.Analysis.LipschitzMaxwellRegularity.FlatTransmission
public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceGeometry

import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceLift
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Local Chart Flattening and Piecewise $H^2$ Regularity Near a $C^{1,1}$ Interface

This module proves Pillar 3B of the McLean local anisotropic interface regularity shift: near any
interface point $z \in \Gamma_D = D \cap \partial U_1$ of a `LocalInterfacePartition`, flattening
a $C^{1,1}$ boundary graph chart converts a real weak transmission solution into a lifted flat
half-space transmission problem (`exists_flatTransmission_h2_shift`), and pushing the resulting
flat $H^2$ regularity back along the unflattening diffeomorphism yields uniform piecewise $H^2$
bounds on a neighborhood $V \ni z$ in both $V \cap D_1$ and $V \cap D_2$.

## Main declarations

* `MeasureTheory.IsLocalInterfacePartition.isOpen_ambientDomain`,
  `MeasureTheory.IsLocalInterfacePartition.isOpen_referenceSide`,
  `MeasureTheory.IsLocalInterfacePartition.isOpen_loc1`,
  `MeasureTheory.IsLocalInterfacePartition.isOpen_loc2`: openness of partition components.
* `MeasureTheory.uniformlyEllipticOn_of_isPiecewiseLipschitzEllipticMatrix`,
  `MeasureTheory.aestronglyMeasurable_of_isPiecewiseLipschitzEllipticMatrix`,
  `MeasureTheory.lipschitzOnWith_matrixBilinearForm_of_entry_lip`: translation of piecewise
  Lipschitz elliptic matrix fields into `TauCeti.PDE` hypotheses.
* `MeasureTheory.exists_interface_chart_h2_shift`: local piecewise $H^2$ regularity and uniform
  a priori bound near any interface point $z \in \Gamma_D$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

/-! ### Openness of local interface partition components -/

lemma IsLocalInterfacePartition.isOpen_ambientDomain {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P) : IsOpen P.ambientDomain :=
  (isLocalInterfacePartition_iff.mp hP).1.isOpen

lemma IsLocalInterfacePartition.isOpen_referenceSide {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P) : IsOpen P.referenceSide := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, hreg⟩, _⟩ := isLocalInterfacePartition_iff.mp hP
  rcases hreg with h11 | h20
  · exact h11.isOpen
  · exact h20.isOpen

lemma IsLocalInterfacePartition.isOpen_loc1 {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P) : IsOpen P.sub1 := by
  rw [(isLocalInterfacePartition_iff.mp hP).2.2.2.2.1]
  exact hP.isOpen_ambientDomain.inter hP.isOpen_referenceSide

lemma IsLocalInterfacePartition.isOpen_loc2 {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P) : IsOpen P.sub2 := by
  rw [(isLocalInterfacePartition_iff.mp hP).2.2.2.2.2.1]
  exact hP.isOpen_ambientDomain.sdiff isClosed_closure

/-! ### Translation of `IsPiecewiseLipschitzEllipticMatrix` to `TauCeti.PDE` -/

private lemma toQuadraticForm'_eq_double_sum (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Euclid3) :
    M.toQuadraticForm' ξ = ∑ i : Fin 3, ∑ j : Fin 3, M i j * ξ i * ξ j := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma abs_dotProduct_mulVec_le_of_symm_quad {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : M.IsSymm) {a_max : ℝ}
    (hquad : ∀ ξ : Euclid3, 0 ≤ M.toQuadraticForm' ξ ∧ M.toQuadraticForm' ξ ≤ a_max * ‖ξ‖ ^ 2)
    (η ξ : Euclid3) :
    |η ⬝ᵥ (M *ᵥ ξ)| ≤ a_max * ‖η‖ * ‖ξ‖ := by
  by_cases hη : η = 0
  · subst hη; simp
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hηp : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let η' : Euclid3 := ‖η‖⁻¹ • η
  let ξ' : Euclid3 := ‖ξ‖⁻¹ • ξ
  have hη'n : ‖η'‖ = 1 := by simp [η', norm_smul, inv_mul_cancel₀ hηp.ne']
  have hξ'n : ‖ξ'‖ = 1 := by simp [ξ', norm_smul, inv_mul_cancel₀ hξp.ne']
  have hsym_bil : ξ' ⬝ᵥ (M *ᵥ η') = η' ⬝ᵥ (M *ᵥ ξ') := by
    have h1 := TauCeti.PDE.matrixBilinearForm_transpose_apply M η' ξ'
    rw [hsym.eq, TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply] at h1
    exact h1.symm
  have hpol_add : M.toQuadraticForm' (η' + ξ') =
      M.toQuadraticForm' η' + 2 * (η' ⬝ᵥ (M *ᵥ ξ')) + M.toQuadraticForm' ξ' := by
    simp only [Matrix.toQuadraticForm'_apply]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_bil]
    ring
  have hpol_sub : M.toQuadraticForm' (η' - ξ') =
      M.toQuadraticForm' η' - 2 * (η' ⬝ᵥ (M *ᵥ ξ')) + M.toQuadraticForm' ξ' := by
    simp only [Matrix.toQuadraticForm'_apply]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_bil]
    ring
  have hq_add_nn : 0 ≤ M.toQuadraticForm' (η' + ξ') := (hquad (η' + ξ')).1
  have hq_sub_nn : 0 ≤ M.toQuadraticForm' (η' - ξ') := (hquad (η' - ξ')).1
  have hq_η' : M.toQuadraticForm' η' ≤ a_max := by
    simpa [hη'n] using (hquad η').2
  have hq_ξ' : M.toQuadraticForm' ξ' ≤ a_max := by
    simpa [hξ'n] using (hquad ξ').2
  have hunit : |η' ⬝ᵥ (M *ᵥ ξ')| ≤ a_max := by
    rw [abs_le]
    constructor <;> linarith
  have hscale : η ⬝ᵥ (M *ᵥ ξ) = ‖η‖ * ‖ξ‖ * (η' ⬝ᵥ (M *ᵥ ξ')) := by
    have hη_eq : η = ‖η‖ • η' := by simp [η', smul_smul, mul_inv_cancel₀ hηp.ne']
    have hξ_eq : ξ = ‖ξ‖ • ξ' := by simp [ξ', smul_smul, mul_inv_cancel₀ hξp.ne']
    conv_lhs => rw [hη_eq, hξ_eq]
    change (‖η‖ • (η' : Fin 3 → ℝ)) ⬝ᵥ (M *ᵥ (‖ξ‖ • (ξ' : Fin 3 → ℝ))) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hscale, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖η‖ * ‖ξ‖)]
  calc ‖η‖ * ‖ξ‖ * |η' ⬝ᵥ (M *ᵥ ξ')|
      ≤ ‖η‖ * ‖ξ‖ * a_max := mul_le_mul_of_nonneg_left hunit (by positivity)
    _ = a_max * ‖η‖ * ‖ξ‖ := by ring

/-- Extract `TauCeti.PDE.UniformlyEllipticOn` on `P.ambientDomain` from
`IsPiecewiseLipschitzEllipticMatrix`. -/
theorem uniformlyEllipticOn_of_isPiecewiseLipschitzEllipticMatrix
    {P : LocalInterfacePartition} {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsPiecewiseLipschitzEllipticMatrix P A) :
    ∃ a_min a_max L : ℝ, 0 < a_min ∧ a_min ≤ a_max ∧ 0 ≤ L ∧
      TauCeti.PDE.UniformlyEllipticOn P.ambientDomain A a_min a_max ∧
      (∀ i j : Fin 3,
        (∀ x ∈ P.sub1, ∀ y ∈ P.sub1, |A x i j - A y i j| ≤ L * ‖x - y‖) ∧
        (∀ x ∈ P.sub2, ∀ y ∈ P.sub2, |A x i j - A y i j| ≤ L * ‖x - y‖)) := by
  obtain ⟨_, a_min, a_max, L, ha_min, ha_le, hL, hell, hlip⟩ :=
    isPiecewiseLipschitzEllipticMatrix_iff.mp hA
  refine ⟨a_min, a_max, L, ha_min, ha_le, hL,
    TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨ha_min, ha_le, fun x hx ↦ ?_⟩, hlip⟩
  obtain ⟨hsym, hq⟩ := hell x hx
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [toQuadraticForm'_eq_double_sum]; exact (hq ξ).1
  · refine abs_dotProduct_mulVec_le_of_symm_quad hsym (fun ξ ↦ ?_) η ξ
    rw [toQuadraticForm'_eq_double_sum]
    exact ⟨(mul_nonneg ha_min.le (sq_nonneg _)).trans (hq ξ).1, (hq ξ).2⟩

/-- Measurability of matrix entries yields `AEStronglyMeasurable` for `A`. -/
theorem aestronglyMeasurable_of_isPiecewiseLipschitzEllipticMatrix
    {P : LocalInterfacePartition} {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsPiecewiseLipschitzEllipticMatrix P A) (μ : Measure Euclid3) :
    AEStronglyMeasurable A μ := by
  have hmeas := (isPiecewiseLipschitzEllipticMatrix_iff.mp hA).1
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  have hm : Measurable (fun x i j ↦ A x i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmeas i j
  exact hm.stronglyMeasurable.aestronglyMeasurable

/-- Entrywise Lipschitz continuity of a $3 \times 3$ matrix field on `S` implies operator-norm
Lipschitz continuity of `x ↦ matrixBilinearForm (A x)` on `S`. -/
theorem lipschitzOnWith_matrixBilinearForm_of_entry_lip
    {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {S : Set Euclid3} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i j : Fin 3, ∀ x ∈ S, ∀ y ∈ S, |A x i j - A y i j| ≤ L * ‖x - y‖) :
    LipschitzOnWith ⟨9 * L, by positivity⟩
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x)) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖TauCeti.PDE.matrixBilinearForm (A x) - TauCeti.PDE.matrixBilinearForm (A y)‖ ≤
    (9 * L) * ‖x - y‖
  have hsub : TauCeti.PDE.matrixBilinearForm (A x) - TauCeti.PDE.matrixBilinearForm (A y) =
      TauCeti.PDE.matrixBilinearForm (A x - A y) := by
    ext η ξ
    simp [TauCeti.PDE.matrixBilinearForm_apply]
  rw [hsub]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  rw [TauCeti.PDE.matrixBilinearForm_apply, Real.norm_eq_abs, dotProduct]
  have hsum_le : |∑ i : Fin 3, η i * ((A x - A y) *ᵥ ξ) i| ≤
      ∑ i : Fin 3, ∑ j : Fin 3, L * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by
    calc |∑ i : Fin 3, η i * ((A x - A y) *ᵥ ξ) i|
        ≤ ∑ i : Fin 3, |η i * ∑ j : Fin 3, (A x i j - A y i j) * ξ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |η i| * (|(A x i j - A y i j)| * |ξ j|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs (fun j ↦ (A x i j - A y i j) * ξ j) Finset.univ
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, L * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hηi : |η i| ≤ ‖η‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le η i
          have hξj : |ξ j| ≤ ‖ξ‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
          have hij := hlip i j x hx y hy
          calc |η i| * (|A x i j - A y i j| * |ξ j|)
              ≤ ‖η‖ * ((L * ‖x - y‖) * ‖ξ‖) := by gcongr
            _ = L * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum_le
  exact hsum_le.trans_eq (by ring)

/-! ### Derivative inverses and pullback coefficient regularity -/

private lemma fderiv_chartUnflattenMap_comp_chartFlattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (w : Euclid3) :
    (fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).comp
      (fderiv ℝ (chartFlattenMap C) w) = ContinuousLinearMap.id ℝ Euclid3 := by
  have h1 := ((contDiff_chartUnflattenMap hcd).differentiable one_ne_zero
    (chartFlattenMap C w)).hasFDerivAt.comp w
    ((contDiff_chartFlattenMap hcd).differentiable one_ne_zero w).hasFDerivAt
  have heq : chartUnflattenMap C ∘ chartFlattenMap C = id :=
    funext (chartUnflattenMap_chartFlattenMap C)
  rw [heq] at h1
  exact h1.unique (hasFDerivAt_id w)

private lemma fderiv_chartFlattenMap_comp_chartUnflattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (x : Euclid3) :
    (fderiv ℝ (chartFlattenMap C) (chartUnflattenMap C x)).comp
      (fderiv ℝ (chartUnflattenMap C) x) = ContinuousLinearMap.id ℝ Euclid3 := by
  have h1 := ((contDiff_chartFlattenMap hcd).differentiable one_ne_zero
    (chartUnflattenMap C x)).hasFDerivAt.comp x
    ((contDiff_chartUnflattenMap hcd).differentiable one_ne_zero x).hasFDerivAt
  have heq : chartFlattenMap C ∘ chartUnflattenMap C = id :=
    funext (chartFlattenMap_chartUnflattenMap C)
  rw [heq] at h1
  exact h1.unique (hasFDerivAt_id x)

private lemma norm_chartFlattenMap_sub_le {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile) (hfd : ∀ y' : Euclid2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (w₁ w₂ : Euclid3) :
    ‖chartFlattenMap C w₁ - chartFlattenMap C w₂‖ ≤ (1 + M) * ‖w₁ - w₂‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (contDiff_chartFlattenMap hcd).differentiable one_ne_zero w)
    (fun w _ ↦ norm_fderiv_chartFlattenMap_le hM hcd hfd w)
    convex_univ (mem_univ w₂) (mem_univ w₁)

private lemma norm_le_mul_fderiv_chartFlattenMap {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile) (hfd : ∀ y' : Euclid2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (w v : Euclid3) :
    ‖v‖ ≤ (1 + M) * ‖fderiv ℝ (chartFlattenMap C) w v‖ := by
  have hid : fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)
      (fderiv ℝ (chartFlattenMap C) w v) = v := by
    have h := congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L v)
      (fderiv_chartUnflattenMap_comp_chartFlattenMap hcd w)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  calc ‖v‖ = ‖fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)
          (fderiv ℝ (chartFlattenMap C) w v)‖ := by rw [hid]
    _ ≤ ‖fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)‖ *
          ‖fderiv ℝ (chartFlattenMap C) w v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 + M) * ‖fderiv ℝ (chartFlattenMap C) w v‖ :=
        mul_le_mul_of_nonneg_right
          (norm_fderiv_chartUnflattenMap_le hM hcd hfd _) (norm_nonneg _)

private lemma matrixBilinearForm_pullbackPrincipal_chartFlattenMap
    {C : BoundaryGraphChart 3} (hcd : ContDiff ℝ 1 C.profile)
    (A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (w η ξ : Euclid3) :
    TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A w) η ξ =
      TauCeti.PDE.matrixBilinearForm (A (chartFlattenMap C w))
        ((fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint η)
        ((fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint ξ) := by
  have hdet_abs : |(fderiv ℝ (chartFlattenMap C) w).det| = 1 :=
    abs_det_fderiv_chartFlattenMap hcd w
  have hdet0 : (fderiv ℝ (chartFlattenMap C) w).det ≠ 0 := by
    rw [← abs_ne_zero, hdet_abs]; exact one_ne_zero
  have hadj_comp : (fderiv ℝ (chartFlattenMap C) w).adjoint.comp
      (fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint =
      ContinuousLinearMap.id ℝ Euclid3 := by
    rw [← ContinuousLinearMap.adjoint_comp,
      fderiv_chartUnflattenMap_comp_chartFlattenMap hcd w, ContinuousLinearMap.adjoint_id]
  have hη : (fderiv ℝ (chartFlattenMap C) w).adjoint
      ((fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint η) = η := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L η) hadj_comp
  have hξ : (fderiv ℝ (chartFlattenMap C) w).adjoint
      ((fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint ξ) = ξ := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L ξ) hadj_comp
  have h := TauCeti.PDE.matrixBilinearForm_pullbackPrincipal (Φ := chartFlattenMap C) A hdet0
    ((fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint η)
    ((fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w)).adjoint ξ)
  rw [hη, hξ, hdet_abs, one_mul] at h
  exact h

private lemma lipschitzOnWith_pullbackPrincipal_side {C : BoundaryGraphChart 3} {M a_max L : ℝ}
    (hM : 0 ≤ M) (ha_max : 0 ≤ a_max) (hL : 0 ≤ L)
    (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : Euclid2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hfd_lip : ∀ a b : Euclid2, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {S_flat S_phys : Set Euclid3}
    (hmaps : MapsTo (chartFlattenMap C) S_flat S_phys)
    (hA_bd : ∀ x ∈ S_phys, ∀ η ξ : Euclid3,
      |TauCeti.PDE.matrixBilinearForm (A x) η ξ| ≤ a_max * ‖η‖ * ‖ξ‖)
    (hA_lip : LipschitzOnWith ⟨9 * L, by positivity⟩
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x)) S_phys) :
    LipschitzOnWith
      ⟨9 * L * (1 + M) ^ 3 + 2 * a_max * M * (1 + M) ^ 2, by positivity⟩
      (fun w ↦ TauCeti.PDE.matrixBilinearForm
        (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A w)) S_flat := by
  let Kpull : ℝ := 9 * L * (1 + M) ^ 3 + 2 * a_max * M * (1 + M) ^ 2
  have hKpull : 0 ≤ Kpull := by dsimp [Kpull]; positivity
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖TauCeti.PDE.matrixBilinearForm
      (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A w₁) -
      TauCeti.PDE.matrixBilinearForm
      (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A w₂)‖ ≤ Kpull * ‖w₁ - w₂‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  rw [sub_apply, sub_apply, Real.norm_eq_abs,
    matrixBilinearForm_pullbackPrincipal_chartFlattenMap hcd A w₁,
    matrixBilinearForm_pullbackPrincipal_chartFlattenMap hcd A w₂]
  set T₁ := (fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w₁)).adjoint
  set T₂ := (fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w₂)).adjoint
  set B₁ := TauCeti.PDE.matrixBilinearForm (A (chartFlattenMap C w₁))
  set B₂ := TauCeti.PDE.matrixBilinearForm (A (chartFlattenMap C w₂))
  have hT₁ : ‖T₁‖ ≤ 1 + M := by
    simpa [T₁, LinearIsometryEquiv.norm_map] using
      norm_fderiv_chartUnflattenMap_le hM hcd hfd (chartFlattenMap C w₁)
  have hT₂ : ‖T₂‖ ≤ 1 + M := by
    simpa [T₂, LinearIsometryEquiv.norm_map] using
      norm_fderiv_chartUnflattenMap_le hM hcd hfd (chartFlattenMap C w₂)
  have hΦ_sub : ‖chartFlattenMap C w₁ - chartFlattenMap C w₂‖ ≤ (1 + M) * ‖w₁ - w₂‖ :=
    norm_chartFlattenMap_sub_le hM hcd hfd w₁ w₂
  have hT_sub : ‖T₁ - T₂‖ ≤ M * (1 + M) * ‖w₁ - w₂‖ := by
    have h1 : ‖T₁ - T₂‖ =
        ‖fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w₁) -
          fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w₂)‖ := by
      simp only [T₁, T₂, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [h1]
    calc ‖fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w₁) -
            fderiv ℝ (chartUnflattenMap C) (chartFlattenMap C w₂)‖
        ≤ M * ‖chartFlattenMap C w₁ - chartFlattenMap C w₂‖ :=
          norm_fderiv_chartUnflattenMap_sub_le hM hcd hfd_lip _ _
      _ ≤ M * ((1 + M) * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hΦ_sub hM
      _ = M * (1 + M) * ‖w₁ - w₂‖ := by ring
  have hB_sub : ‖B₁ - B₂‖ ≤ 9 * L * (1 + M) * ‖w₁ - w₂‖ := by
    have h1 := hA_lip.norm_sub_le (hmaps hw₁) (hmaps hw₂)
    calc ‖B₁ - B₂‖ ≤ (9 * L) * ‖chartFlattenMap C w₁ - chartFlattenMap C w₂‖ := h1
      _ ≤ (9 * L) * ((1 + M) * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hΦ_sub (by positivity)
      _ = 9 * L * (1 + M) * ‖w₁ - w₂‖ := by ring
  have hsplit : B₁ (T₁ η) (T₁ ξ) - B₂ (T₂ η) (T₂ ξ) =
      (B₁ - B₂) (T₁ η) (T₁ ξ) + B₂ ((T₁ - T₂) η) (T₁ ξ) + B₂ (T₂ η) ((T₁ - T₂) ξ) := by
    simp only [sub_apply, map_sub]
    ring
  have hterm1 : |(B₁ - B₂) (T₁ η) (T₁ ξ)| ≤
      (9 * L * (1 + M) ^ 3) * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by
    have h1 : |(B₁ - B₂) (T₁ η) (T₁ ξ)| ≤ ‖B₁ - B₂‖ * ‖T₁ η‖ * ‖T₁ ξ‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm₂ (B₁ - B₂) (T₁ η) (T₁ ξ)
    have hη1 : ‖T₁ η‖ ≤ (1 + M) * ‖η‖ :=
      (T₁.le_opNorm η).trans (mul_le_mul_of_nonneg_right hT₁ (norm_nonneg _))
    have hξ1 : ‖T₁ ξ‖ ≤ (1 + M) * ‖ξ‖ :=
      (T₁.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hT₁ (norm_nonneg _))
    calc |(B₁ - B₂) (T₁ η) (T₁ ξ)|
        ≤ ‖B₁ - B₂‖ * ‖T₁ η‖ * ‖T₁ ξ‖ := h1
      _ ≤ (9 * L * (1 + M) * ‖w₁ - w₂‖) * ((1 + M) * ‖η‖) * ((1 + M) * ‖ξ‖) := by gcongr
      _ = 9 * L * (1 + M) ^ 3 * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by ring
  have hterm2 : |B₂ ((T₁ - T₂) η) (T₁ ξ)| ≤
      (a_max * M * (1 + M) ^ 2) * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by
    have h1 := hA_bd (chartFlattenMap C w₂) (hmaps hw₂) ((T₁ - T₂) η) (T₁ ξ)
    have hη2 : ‖(T₁ - T₂) η‖ ≤ (M * (1 + M) * ‖w₁ - w₂‖) * ‖η‖ :=
      ((T₁ - T₂).le_opNorm η).trans (mul_le_mul_of_nonneg_right hT_sub (norm_nonneg _))
    have hξ1 : ‖T₁ ξ‖ ≤ (1 + M) * ‖ξ‖ :=
      (T₁.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hT₁ (norm_nonneg _))
    calc |B₂ ((T₁ - T₂) η) (T₁ ξ)|
        ≤ a_max * ‖(T₁ - T₂) η‖ * ‖T₁ ξ‖ := h1
      _ ≤ a_max * ((M * (1 + M) * ‖w₁ - w₂‖) * ‖η‖) * ((1 + M) * ‖ξ‖) := by gcongr
      _ = a_max * M * (1 + M) ^ 2 * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by ring
  have hterm3 : |B₂ (T₂ η) ((T₁ - T₂) ξ)| ≤
      (a_max * M * (1 + M) ^ 2) * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by
    have h1 := hA_bd (chartFlattenMap C w₂) (hmaps hw₂) (T₂ η) ((T₁ - T₂) ξ)
    have hη2 : ‖T₂ η‖ ≤ (1 + M) * ‖η‖ :=
      (T₂.le_opNorm η).trans (mul_le_mul_of_nonneg_right hT₂ (norm_nonneg _))
    have hξ2 : ‖(T₁ - T₂) ξ‖ ≤ (M * (1 + M) * ‖w₁ - w₂‖) * ‖ξ‖ :=
      ((T₁ - T₂).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hT_sub (norm_nonneg _))
    calc |B₂ (T₂ η) ((T₁ - T₂) ξ)|
        ≤ a_max * ‖T₂ η‖ * ‖(T₁ - T₂) ξ‖ := h1
      _ ≤ a_max * ((1 + M) * ‖η‖) * ((M * (1 + M) * ‖w₁ - w₂‖) * ‖ξ‖) := by gcongr
      _ = a_max * M * (1 + M) ^ 2 * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by ring
  rw [hsplit]
  calc |(B₁ - B₂) (T₁ η) (T₁ ξ) + B₂ ((T₁ - T₂) η) (T₁ ξ) + B₂ (T₂ η) ((T₁ - T₂) ξ)|
      ≤ |(B₁ - B₂) (T₁ η) (T₁ ξ)| + |B₂ ((T₁ - T₂) η) (T₁ ξ)| +
          |B₂ (T₂ η) ((T₁ - T₂) ξ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (9 * L * (1 + M) ^ 3) * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ +
        (a_max * M * (1 + M) ^ 2) * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ +
        (a_max * M * (1 + M) ^ 2) * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by gcongr
    _ = Kpull * ‖w₁ - w₂‖ * ‖η‖ * ‖ξ‖ := by dsimp [Kpull]; ring

/-! ### Pushing flat $H^2$ regularity back along `chartUnflattenMap` -/

private lemma pushforward_side_h2 {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 < M)
    (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : Euclid2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hfd_lip : ∀ a b : Euclid2, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    {D_op B S_flat S_phys : Opens Euclid3}
    (hS_flat_B : S_flat ≤ B)
    (hmaps_Ψ : MapsTo (chartUnflattenMap C) (S_phys : Set Euclid3) (S_flat : Set Euclid3))
    {u : TauCeti.W1p volume D_op 2} {uFlat : TauCeti.W1p volume B 2}
    (hgrad_ae : TauCeti.W1p.gradient uFlat =ᵐ[volume.restrict B]
      fun w ↦ (fderiv ℝ (chartFlattenMap C) w).adjoint
        (TauCeti.W1p.gradient u (chartFlattenMap C w)))
    {E_bd : ℝ}
    (hflat : ∀ i k : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict S_flat),
      ‖H‖ ≤ E_bd ∧
      TauCeti.HasWeakLineDerivOn volume S_flat
        (fun w ↦ TauCeti.W1p.gradient uFlat w k) H (EuclideanSpace.single i 1)) :
    ∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict S_phys),
      ‖H‖ ≤ 9 * (1 + M) ^ 2 * E_bd + 3 * M * ‖TauCeti.W1p.gradient uFlat‖ ∧
      TauCeti.HasWeakLineDerivOn volume S_phys
        (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1) := by
  let Φ := chartFlattenMap C
  let Ψ := chartUnflattenMap C
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_chartUnflattenMap hcd
  have hΨ_diff : DifferentiableOn ℝ Ψ S_phys :=
    (hΨ_cd.differentiable one_ne_zero).differentiableOn
  have hΨ_inj : InjOn Ψ S_phys := (chartUnflattenMap_injective C).injOn
  have hΨ_det1 : ∀ x ∈ (S_phys : Set Euclid3), (1 : ℝ) ≤ |(fderiv ℝ Ψ x).det| := fun x _ ↦
    (abs_det_fderiv_chartUnflattenMap hcd x).ge
  have hΨ_det0 : ∀ x ∈ (S_phys : Set Euclid3), (fderiv ℝ Ψ x).det ≠ 0 := fun x _ ↦ by
    rw [← abs_ne_zero, abs_det_fderiv_chartUnflattenMap hcd x]; exact one_ne_zero
  have hmap_le : (volume.restrict (S_phys : Set Euclid3)).map Ψ ≤
      (1 : ℝ≥0∞) • volume.restrict (S_flat : Set Euclid3) := by
    have h1 := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume
      S_phys.isOpen hΨ_diff hΨ_inj hmaps_Ψ zero_lt_one hΨ_det1
    simpa only [ENNReal.ofReal_one, inv_one] using h1
  have hmap_B : (volume.restrict (S_phys : Set Euclid3)).map Ψ ≤
      (1 : ℝ≥0∞) • volume.restrict (B : Set Euclid3) := by
    rw [one_smul]
    exact (by simpa only [one_smul] using hmap_le :
      (volume.restrict (S_phys : Set Euclid3)).map Ψ ≤
        volume.restrict (S_flat : Set Euclid3)).trans
      (Measure.restrict_mono hS_flat_B le_rfl)
  have hΨ_aem : AEMeasurable Ψ (volume.restrict (S_phys : Set Euclid3)) :=
    hΨ_cd.continuous.aemeasurable
  have hgrad_phys : ∀ᵐ x ∂volume.restrict (S_phys : Set Euclid3),
      TauCeti.W1p.gradient u x =
        (fderiv ℝ Ψ x).adjoint (TauCeti.W1p.gradient uFlat (Ψ x)) := by
    have hpull := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΨ_aem
      (Measure.absolutelyContinuous_of_le_smul hmap_B) hgrad_ae
    filter_upwards [hpull] with x hx
    have hcomp : (fderiv ℝ Ψ x).adjoint.comp (fderiv ℝ Φ (Ψ x)).adjoint =
        ContinuousLinearMap.id ℝ Euclid3 := by
      rw [← ContinuousLinearMap.adjoint_comp,
        fderiv_chartFlattenMap_comp_chartUnflattenMap hcd x, ContinuousLinearMap.adjoint_id]
    have hx' : TauCeti.W1p.gradient uFlat (Ψ x) =
        (fderiv ℝ Φ (Ψ x)).adjoint (TauCeti.W1p.gradient u x) := by
      simpa only [Φ, Ψ, chartFlattenMap_chartUnflattenMap] using hx
    rw [hx']
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      (congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L (TauCeti.W1p.gradient u x)) hcomp).symm
  -- Choose `Hflat m k` for all `m k : Fin 3`.
  choose Hflat hHflat_norm hHflat_wd using hflat
  -- Assemble `HasWeakFDerivOn` of `fun w ↦ W1p.gradient uFlat w k` on `S_flat`.
  have huFlat_coord_mem : ∀ k : Fin 3,
      MemLp (fun w ↦ TauCeti.W1p.gradient uFlat w k) 2 (volume.restrict S_flat) := fun k ↦ by
    have hgB : MemLp (TauCeti.W1p.gradient uFlat) 2 (volume.restrict S_flat) :=
      (Lp.memLp (TauCeti.W1p.gradient uFlat)).mono_measure (Measure.restrict_mono hS_flat_B le_rfl)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hgB
  have hDflat : ∀ k : Fin 3, TauCeti.HasWeakFDerivOn volume S_flat
      (fun w ↦ TauCeti.W1p.gradient uFlat w k)
      (fun w ↦ ∑ m : Fin 3,
        (Hflat m k w) • innerSL ℝ (EuclideanSpace.single m (1 : ℝ) : Euclid3)) := fun k ↦ by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((huFlat_coord_mem k).locallyIntegrable one_le_two)) fun m ↦ ?_
    have heval : ∀ w : Euclid3,
        (∑ r : Fin 3, Hflat r k w • innerSL ℝ (EuclideanSpace.single r (1 : ℝ) : Euclid3))
          (EuclideanSpace.single m (1 : ℝ) : Euclid3) = Hflat m k w := fun w ↦ by
      simp [innerSL_apply_apply, PiLp.inner_apply, PiLp.single_apply]
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, heval] using
      hHflat_wd m k
  intro i j
  -- For each `k : Fin 3`, push `W1p.gradient uFlat · k` along `Ψ` and multiply by `(DΨ · e_j)_k`.
  have hterm : ∀ k : Fin 3, ∃ Hk : Lp ℝ 2 (volume.restrict S_phys),
      ‖Hk‖ ≤ 3 * (1 + M) ^ 2 * E_bd + M * ‖TauCeti.W1p.gradient uFlat‖ ∧
      TauCeti.HasWeakLineDerivOn volume S_phys
        (fun x ↦ (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) k *
          TauCeti.W1p.gradient uFlat (Ψ x) k) Hk (EuclideanSpace.single i 1) := fun k ↦ by
    have hcomp_wd := (hDflat k).comp_contDiffOn_diffeo hΨ_cd.contDiffOn hΨ_inj hΨ_det0 hmaps_Ψ
    have hline_wd := hcomp_wd.hasWeakLineDerivOn (EuclideanSpace.single i 1)
    let deriv_k : Euclid3 → ℝ := fun x ↦
      (∑ m : Fin 3, Hflat m k (Ψ x) • innerSL ℝ (EuclideanSpace.single m (1 : ℝ) : Euclid3))
        (fderiv ℝ Ψ x (EuclideanSpace.single i 1))
    have hderiv_eq : ∀ x : Euclid3,
        deriv_k x = ∑ m : Fin 3, Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m :=
      fun x ↦ by
        simp [deriv_k, innerSL_apply_apply, PiLp.inner_apply, PiLp.single_apply, mul_comm]
    have hcomp_lp : ∀ m : Fin 3,
        MemLp (fun x ↦ Hflat m k (Ψ x)) 2 (volume.restrict S_phys) ∧
        eLpNorm (fun x ↦ Hflat m k (Ψ x)) 2 (volume.restrict S_phys) ≤
          eLpNorm (Hflat m k) 2 (volume.restrict S_flat) := fun m ↦ by
      have hle := MeasureTheory.eLpNorm_comp_le_of_map_le_smul
        (g := (Hflat m k : Euclid3 → ℝ)) hΨ_aem hmap_le 2
      simp only [ENNReal.one_rpow, one_mul] at hle
      exact ⟨hle.trans_lt (Lp.memLp (Hflat m k)).eLpNorm_lt_top, hle⟩
    have hsummand_lp : ∀ m : Fin 3,
        MemLp (fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m)
          2 (volume.restrict S_phys) ∧
        eLpNorm (fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m)
          2 (volume.restrict S_phys) ≤
          ENNReal.ofReal (1 + M) * eLpNorm (Hflat m k) 2 (volume.restrict S_flat) := fun m ↦ by
      have hcoeff_cont : Continuous (fun x ↦ (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m) :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp
          ((hΨ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hcoeff_bd : ∀ x : Euclid3, ‖(fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m‖ ≤ 1 + M :=
        fun x ↦ by
          calc ‖(fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m‖
              ≤ ‖fderiv ℝ Ψ x (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ m
            _ ≤ ‖fderiv ℝ Ψ x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euclid3)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 + M) * 1 := by
                rw [PiLp.norm_single, norm_one]
                exact mul_le_mul_of_nonneg_right (norm_fderiv_chartUnflattenMap_le hM.le hcd hfd x)
                  zero_le_one
            _ = 1 + M := mul_one _
      have hmem : MemLp (fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m)
          2 (volume.restrict S_phys) :=
        (hcomp_lp m).1.of_le_mul (c := 1 + M)
          ((hcomp_lp m).1.aestronglyMeasurable.mul hcoeff_cont.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hcoeff_bd x) (norm_nonneg _))
      have hle : eLpNorm (fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m)
          2 (volume.restrict S_phys) ≤
          ENNReal.ofReal (1 + M) * eLpNorm (Hflat m k) 2 (volume.restrict S_flat) := by
        have h1 : eLpNorm (fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m)
            2 (volume.restrict S_phys) ≤
            eLpNorm ((1 + M) • fun x ↦ Hflat m k (Ψ x)) 2 (volume.restrict S_phys) :=
          eLpNorm_mono_ae hmem.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith : 0 ≤ 1 + M), mul_comm]
            exact mul_le_mul_of_nonneg_right (hcoeff_bd x) (abs_nonneg _))
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by linarith : 0 ≤ 1 + M)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hcomp_lp m).2 zero_le)
      exact ⟨hmem, hle⟩
    have hderiv_mem : MemLp deriv_k 2 (volume.restrict S_phys) := by
      have heq : deriv_k = ∑ m : Fin 3,
          fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m := by
        ext x; simp [hderiv_eq x]
      rw [heq, Fin.sum_univ_three]
      exact ((hsummand_lp 0).1.add (hsummand_lp 1).1).add (hsummand_lp 2).1
    have hderiv_norm : (eLpNorm deriv_k 2 (volume.restrict S_phys)).toReal ≤
        3 * (1 + M) * E_bd := by
      have hsum_e : eLpNorm deriv_k 2 (volume.restrict S_phys) ≤
          ∑ m : Fin 3, ENNReal.ofReal (1 + M) * eLpNorm (Hflat m k) 2 (volume.restrict S_flat) := by
        have heq : deriv_k = ∑ m : Fin 3,
            fun x ↦ Hflat m k (Ψ x) * (fderiv ℝ Ψ x (EuclideanSpace.single i 1)) m := by
          ext x; simp [hderiv_eq x]
        rw [heq]
        exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun m _ ↦ (hsummand_lp m).2)
      have hfin : ∑ m : Fin 3,
          ENNReal.ofReal (1 + M) * eLpNorm (Hflat m k) 2 (volume.restrict S_flat) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun m _ ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp (Hflat m k)).eLpNorm_lt_top).ne
      calc (eLpNorm deriv_k 2 (volume.restrict S_phys)).toReal
          ≤ (∑ m : Fin 3, ENNReal.ofReal (1 + M) *
              eLpNorm (Hflat m k) 2 (volume.restrict S_flat)).toReal :=
            ENNReal.toReal_mono hfin hsum_e
        _ = ∑ m : Fin 3, (1 + M) * ‖Hflat m k‖ := by
            rw [ENNReal.toReal_sum fun m _ ↦
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp (Hflat m k)).eLpNorm_lt_top).ne]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), Lp.norm_def]
        _ ≤ ∑ _m : Fin 3, (1 + M) * E_bd :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left (hHflat_norm m k) (by linarith)
        _ = 3 * (1 + M) * E_bd := by simp [mul_assoc]
    have hu_coord_aesm : AEStronglyMeasurable (fun w ↦ TauCeti.W1p.gradient uFlat w k)
        (volume.restrict B) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient uFlat))
    have hu_comp_le : eLpNorm (fun x ↦ TauCeti.W1p.gradient uFlat (Ψ x) k)
        2 (volume.restrict S_phys) ≤
        eLpNorm (TauCeti.W1p.gradient uFlat) 2 (volume.restrict B) := by
      have h1 := MeasureTheory.eLpNorm_comp_le_of_map_le_smul
        (g := fun w ↦ TauCeti.W1p.gradient uFlat w k) hΨ_aem hmap_B 2
      simp only [ENNReal.one_rpow, one_mul] at h1
      refine h1.trans (eLpNorm_mono_ae hu_coord_aesm (Eventually.of_forall fun w ↦ ?_))
      exact PiLp.norm_apply_le (TauCeti.W1p.gradient uFlat w) k
    have hu_comp_mem : MemLp (fun x ↦ TauCeti.W1p.gradient uFlat (Ψ x) k)
        2 (volume.restrict S_phys) :=
      hu_comp_le.trans_lt (Lp.memLp (TauCeti.W1p.gradient uFlat)).eLpNorm_lt_top
    have hu_comp_norm : (eLpNorm (fun x ↦ TauCeti.W1p.gradient uFlat (Ψ x) k)
        2 (volume.restrict S_phys)).toReal ≤ ‖TauCeti.W1p.gradient uFlat‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp (TauCeti.W1p.gradient uFlat)).eLpNorm_lt_top.ne hu_comp_le
    let ψjk : Euclid3 → ℝ := fun x ↦ (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) k
    have hψjk_bd : ∀ x ∈ (S_phys : Set Euclid3), |ψjk x| ≤ 1 + M := fun x _ ↦ by
      calc |ψjk x| = ‖(fderiv ℝ Ψ x (EuclideanSpace.single j 1)) k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ Ψ x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ k
        _ ≤ ‖fderiv ℝ Ψ x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Euclid3)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 + M) * 1 := by
            rw [PiLp.norm_single, norm_one]
            exact mul_le_mul_of_nonneg_right
              (norm_fderiv_chartUnflattenMap_le hM.le hcd hfd x) zero_le_one
        _ = 1 + M := mul_one _
    have hψjk_lip : LipschitzOnWith ⟨M, hM.le⟩ ψjk S_phys := by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      calc |ψjk x - ψjk y|
          = ‖((fderiv ℝ Ψ x - fderiv ℝ Ψ y) (EuclideanSpace.single j 1)) k‖ := by
            simp [ψjk, Real.norm_eq_abs]
        _ ≤ ‖(fderiv ℝ Ψ x - fderiv ℝ Ψ y) (EuclideanSpace.single j 1)‖ :=
            PiLp.norm_apply_le _ k
        _ ≤ ‖fderiv ℝ Ψ x - fderiv ℝ Ψ y‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Euclid3)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖x - y‖ * 1 := by
            rw [PiLp.norm_single, norm_one]
            exact mul_le_mul_of_nonneg_right
              (norm_fderiv_chartUnflattenMap_sub_le hM.le hcd hfd_lip x y) zero_le_one
        _ = (⟨M, hM.le⟩ : ℝ≥0) * ‖x - y‖ := by simp
    obtain ⟨Hk, hHk_norm, hHk_wd⟩ := exists_lp_norm_le_lipschitzOnWith_smul
      (by linarith : 0 ≤ 1 + M) hline_wd hψjk_lip hψjk_bd hu_comp_mem hderiv_mem
    refine ⟨Hk, ?_, hHk_wd⟩
    have hei : ‖(EuclideanSpace.single i (1 : ℝ) : Euclid3)‖ = 1 := by simp [PiLp.norm_single]
    rw [hei, mul_one] at hHk_norm
    have h1 : (1 + M) * (eLpNorm deriv_k 2 (volume.restrict S_phys)).toReal ≤
        3 * (1 + M) ^ 2 * E_bd := by
      calc (1 + M) * (eLpNorm deriv_k 2 (volume.restrict S_phys)).toReal
          ≤ (1 + M) * (3 * (1 + M) * E_bd) :=
            mul_le_mul_of_nonneg_left hderiv_norm (by linarith)
        _ = 3 * (1 + M) ^ 2 * E_bd := by ring
    have h2 : M * (eLpNorm (fun x ↦ TauCeti.W1p.gradient uFlat (Ψ x) k)
        2 (volume.restrict S_phys)).toReal ≤ M * ‖TauCeti.W1p.gradient uFlat‖ :=
      mul_le_mul_of_nonneg_left hu_comp_norm hM.le
    simpa only [NNReal.coe_mk] using hHk_norm.trans (add_le_add h1 h2)
  choose Hk hHk_norm hHk_wd using hterm
  refine ⟨∑ k : Fin 3, Hk k, ?_, ?_⟩
  · calc ‖∑ k : Fin 3, Hk k‖
        ≤ ∑ k : Fin 3, ‖Hk k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, (3 * (1 + M) ^ 2 * E_bd + M * ‖TauCeti.W1p.gradient uFlat‖) :=
          Finset.sum_le_sum fun k _ ↦ hHk_norm k
      _ = 9 * (1 + M) ^ 2 * E_bd + 3 * M * ‖TauCeti.W1p.gradient uFlat‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
  · have hsum_wd := TauCeti.HasWeakLineDerivOn.sum Finset.univ fun k _ ↦ hHk_wd k
    have hfn_ae : (fun x ↦ ∑ k : Fin 3,
        (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) k * TauCeti.W1p.gradient uFlat (Ψ x) k)
        =ᵐ[volume.restrict S_phys] fun x ↦ TauCeti.W1p.gradient u x j := by
      filter_upwards [hgrad_phys] with x hx
      have hinner : TauCeti.W1p.gradient u x j =
          ⟪TauCeti.W1p.gradient u x, EuclideanSpace.single j 1⟫_ℝ := by
        simp [PiLp.inner_apply, PiLp.single_apply]
      rw [hinner, hx, ContinuousLinearMap.adjoint_inner_left]
      simp [PiLp.inner_apply, mul_comm]
    have hderiv_ae : (fun x ↦ ∑ k : Fin 3, Hk k x) =ᵐ[volume.restrict S_phys]
        (∑ k : Fin 3, Hk k : Lp ℝ 2 (volume.restrict S_phys)) := by
      simp only [Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_add (Hk 0 + Hk 1) (Hk 2), Lp.coeFn_add (Hk 0) (Hk 1)] with x h1 h2
      simp only [Pi.add_apply] at h1 h2
      linarith
    exact (hsum_wd.congr_ae hfn_ae).congr_ae_deriv hderiv_ae

/-! ### Flat weak transmission equation via chart pullback -/

private lemma flat_transmission_eq_of_chart {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P) {C : BoundaryGraphChart 3} {r₀ rD M R a_max : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hR₁ : R ≤ r₀ / 2) (hR₂ : R ≤ rD / (2 * (M + 1)))
    (ha_max : 0 ≤ a_max)
    (hD_ball : ball C.center rD ⊆ P.ambientDomain)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : Euclid2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hlip : ∀ a b : Euclid2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M P.referenceSide)
    {θ : Euclid2 → ℝ} (hθ_one : ∀ y' ∈ ball (0 : Euclid2) R, θ y' = 1)
    {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA_bd : ∀ x ∈ P.ambientDomain, ∀ η ξ : Euclid3,
      |TauCeti.PDE.matrixBilinearForm (A x) η ξ| ≤ a_max * ‖η‖ * ‖ξ‖)
    (hA_meas : AEStronglyMeasurable A (volume.restrict P.ambientDomain))
    {B W : Opens Euclid3} (hB_eq : (B : Set Euclid3) = ball 0 R)
    (hW_image : chartFlattenMap C '' (B : Set Euclid3) = (W : Set Euclid3))
    (hWD : W ≤ ⟨P.ambientDomain, hP.isOpen_ambientDomain⟩)
    (hΦ_diff : DifferentiableOn ℝ (chartFlattenMap C) B)
    (hΦ_inj : InjOn (chartFlattenMap C) B)
    (hmaps_Φ : MapsTo (chartFlattenMap C) B W)
    (hΦL : ∀ w ∈ (B : Set Euclid3), ‖fderiv ℝ (chartFlattenMap C) w‖ ≤ 1 + M)
    (hΦdet : ∀ w ∈ (B : Set Euclid3), (1 : ℝ) ≤ |(fderiv ℝ (chartFlattenMap C) w).det|)
    {u : TauCeti.W1p volume ⟨P.ambientDomain, hP.isOpen_ambientDomain⟩ 2}
    {F g G : Euclid3 → ℝ} {DG : Euclid3 → Euclid3}
    (hF : MemLp F 2 (volume.restrict P.ambientDomain))
    (hg_int : IntegrableOn g P.interfaceSurface P.interfaceMeasure)
    (heq : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ P.ambientDomain →
      ∫ x in P.ambientDomain,
        TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (TauCeti.W1p.gradient u x) =
      (∫ x in P.ambientDomain, F x * φ x) +
        ∫ x in P.interfaceSurface, g x * φ x ∂P.interfaceMeasure)
    (hG_ibp : ∀ φ : Euclid3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x in (ifUpprHlf3 : Set Euclid3),
        (DG x 2 * φ x + G x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) =
      -∫ x' : Euclid2,
        (chartSurfaceWeight C θ x' * g (chartFlattenMap C (@euclideanSplitJoin 3 x' 0))) *
          φ (@euclideanSplitJoin 3 x' 0))
    (φ : 𝓓(B, ℝ)) :
    TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A) 0 0
      (TauCeti.W1p.compL (chartFlattenMap C) ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ hΦL
        zero_lt_one hΦdet (TauCeti.W1p.restrictL hWD u))
      (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
    (∫ w in (B : Set Euclid3), TauCeti.PDE.pullbackDensity (chartFlattenMap C) F w * φ w) -
      ∫ w in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        (DG w 2 * φ w + G w * fderiv ℝ (φ : Euclid3 → ℝ) w (EuclideanSpace.single 2 1)) := by
  obtain ⟨_, _, _, _, _, _, hΓ_eq, _, hσ_eq, _, _, _⟩ := isLocalInterfacePartition_iff.mp hP
  have hΦ_cd : ContDiff ℝ 1 (chartFlattenMap C) := contDiff_chartFlattenMap hcd
  have hΨ_cd : ContDiff ℝ 1 (chartUnflattenMap C) := contDiff_chartUnflattenMap hcd
  have hΨ_diff : DifferentiableOn ℝ (chartUnflattenMap C) W :=
    (hΨ_cd.differentiable one_ne_zero).differentiableOn
  have hΨ_inj : InjOn (chartUnflattenMap C) W := (chartUnflattenMap_injective C).injOn
  have hmaps_Ψ : MapsTo (chartUnflattenMap C) W B := by
    intro x hx
    rw [← hW_image] at hx
    rcases hx with ⟨w, hw, rfl⟩
    simpa only [chartUnflattenMap_chartFlattenMap] using hw
  have hΨL : ∀ x ∈ (W : Set Euclid3), ‖fderiv ℝ (chartUnflattenMap C) x‖ ≤ 1 + M := fun x _ ↦
    norm_fderiv_chartUnflattenMap_le hM.le hcd hfd x
  have hΨdet : ∀ x ∈ (W : Set Euclid3), (1 : ℝ) ≤ |(fderiv ℝ (chartUnflattenMap C) x).det| :=
    fun x _ ↦ (abs_det_fderiv_chartUnflattenMap hcd x).ge
  have hΨΦ : LeftInvOn (chartUnflattenMap C) (chartFlattenMap C) B :=
    fun w _ ↦ chartUnflattenMap_chartFlattenMap C w
  let uW : TauCeti.W1p volume W 2 := TauCeti.W1p.restrictL hWD u
  let φW : TauCeti.W1p volume W 2 :=
    TauCeti.W1p.compL (chartUnflattenMap C) ENNReal.ofNat_ne_top hΨ_diff hΨ_inj hmaps_Ψ hΨL
      zero_lt_one hΨdet (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)
  have hφ_eq : TauCeti.W1p.compL (chartFlattenMap C) ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ
      hΦL zero_lt_one hΦdet φW = TauCeti.W1p.ofTestFunctionₗ volume B 2 φ :=
    TauCeti.W1p.compL_compL_of_leftInvOn (chartFlattenMap C) ENNReal.ofNat_ne_top hΦ_diff hΦ_inj
      hmaps_Φ hΦL zero_lt_one hΦdet hΨ_diff hΨ_inj hmaps_Ψ hΨL zero_lt_one hΨdet hΨΦ _
  have hdrift0 : TauCeti.PDE.pullbackDrift (chartFlattenMap C) (0 : Euclid3 → Euclid3) = 0 := by
    ext w i; simp [TauCeti.PDE.pullbackDrift_apply]
  have hdens0 : TauCeti.PDE.pullbackDensity (chartFlattenMap C) (0 : Euclid3 → ℝ) = 0 := by
    ext w; simp [TauCeti.PDE.pullbackDensity_apply]
  have hLHS : TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A) 0 0
      (TauCeti.W1p.compL (chartFlattenMap C) ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ hΦL
        zero_lt_one hΦdet uW)
      (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
      TauCeti.PDE.energyFormH1 A 0 0 uW φW := by
    have hcov := TauCeti.PDE.energyFormH1_compL hΦ_diff hΦ_inj hmaps_Φ hΦL zero_lt_one hΦdet
      hW_image A 0 0 uW φW
    rwa [hdrift0, hdens0, hφ_eq] at hcov
  let χ : Euclid3 → ℝ := fun x ↦ (φ : Euclid3 → ℝ) (chartUnflattenMap C x)
  have hχ_cd : ContDiff ℝ 1 χ := (φ.contDiff.of_le (by simp)).comp hΨ_cd
  have hχ_supp_sub : Function.support χ ⊆ chartFlattenMap C '' tsupport (φ : Euclid3 → ℝ) := by
    intro x hx
    by_contra hnot
    have hnot_ts : chartUnflattenMap C x ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦
      hnot ⟨chartUnflattenMap C x, h, chartFlattenMap_chartUnflattenMap C x⟩
    exact hx (image_eq_zero_of_notMem_tsupport (f := (φ : Euclid3 → ℝ)) hnot_ts)
  have hKχ_cpt : IsCompact (chartFlattenMap C '' tsupport (φ : Euclid3 → ℝ)) :=
    φ.hasCompactSupport.isCompact.image hΦ_cd.continuous
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hKχ_cpt hχ_supp_sub
  have hχ_tsW : tsupport χ ⊆ (W : Set Euclid3) :=
    (closure_minimal hχ_supp_sub hKχ_cpt.isClosed).trans
      ((image_mono φ.tsupport_subset).trans hW_image.subset)
  have hχ_tsD : tsupport χ ⊆ P.ambientDomain := hχ_tsW.trans hWD
  have hmap_ΨW : (volume.restrict (W : Set Euclid3)).map (chartUnflattenMap C) ≤
      (1 : ℝ≥0∞) • volume.restrict (B : Set Euclid3) := by
    have h1 := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume
      W.isOpen hΨ_diff hΨ_inj hmaps_Ψ zero_lt_one hΨdet
    simpa only [ENNReal.ofReal_one, inv_one] using h1
  have hφW_val : TauCeti.W1p.value φW =ᵐ[volume.restrict W] χ := by
    have h1 := TauCeti.W1p.value_compL_ae (chartUnflattenMap C) ENNReal.ofNat_ne_top hΨ_diff
      hΨ_inj hmaps_Ψ hΨL zero_lt_one hΨdet (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)
    have h2 := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΨ_cd.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hmap_ΨW)
      (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hgrad_χ : ∀ x : Euclid3, ∇ χ x =
      (fderiv ℝ (chartUnflattenMap C) x).adjoint
        (∇ (φ : Euclid3 → ℝ) (chartUnflattenMap C x)) := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd : HasFDerivAt χ ((fderiv ℝ (φ : Euclid3 → ℝ) (chartUnflattenMap C x)).comp
        (fderiv ℝ (chartUnflattenMap C) x)) x :=
      ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero
        (chartUnflattenMap C x)).hasFDerivAt.comp x
        (hΨ_cd.differentiable one_ne_zero x).hasFDerivAt
    rw [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      gradient, InnerProductSpace.toDual_symm_apply]
  have hφW_grad : TauCeti.W1p.gradient φW =ᵐ[volume.restrict W] ∇ χ := by
    have h1 := TauCeti.W1p.gradient_compL_ae (chartUnflattenMap C) ENNReal.ofNat_ne_top hΨ_diff
      hΨ_inj hmaps_Ψ hΨL zero_lt_one hΨdet (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)
    have hgrad_φ : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[
        volume.restrict B] ∇ (φ : Euclid3 → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have h2 := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΨ_cd.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hmap_ΨW) hgrad_φ
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, ← hgrad_χ x]
  have hLHS_D : TauCeti.PDE.energyFormH1 A 0 0 uW φW =
      ∫ x in P.ambientDomain,
        TauCeti.PDE.matrixBilinearForm (A x) (∇ χ x) (TauCeti.W1p.gradient u x) := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    have hcongr : ∫ x in (W : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (A x)
          (TauCeti.W1p.gradient φW x) (TauCeti.W1p.gradient uW x) =
        ∫ x in (W : Set Euclid3),
          TauCeti.PDE.matrixBilinearForm (A x) (∇ χ x) (TauCeti.W1p.gradient u x) := by
      refine setIntegral_congr_ae W.isOpen.measurableSet ?_
      filter_upwards [ae_restrict_iff' W.isOpen.measurableSet |>.mp hφW_grad,
        ae_restrict_iff' W.isOpen.measurableSet |>.mp
          (TauCeti.W1p.gradient_restrictL_ae hWD u)] with x hx1 hx2 hxW
      rw [hx1 hxW, hx2 hxW]
    rw [hcongr]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hP.isOpen_ambientDomain.measurableSet.nullMeasurableSet hWD ?_).symm
    filter_upwards with x hx
    have hnot : x ∉ tsupport χ := fun h ↦ hx.2 (hχ_tsW h)
    rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, map_zero, zero_apply]
  have htrans_χ := real_transmission_eq_of_contDiff_one hP.isOpen_ambientDomain ha_max
    hA_bd hA_meas (Lp.memLp (TauCeti.W1p.gradient u)) hF hg_int heq hχ_cd hχ_cs hχ_tsD
  have hRHS1 : ∫ x in P.ambientDomain, F x * χ x =
      ∫ w in (B : Set Euclid3), TauCeti.PDE.pullbackDensity (chartFlattenMap C) F w * φ w := by
    have hDW : ∫ x in P.ambientDomain, F x * χ x = ∫ x in (W : Set Euclid3), F x * χ x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        hP.isOpen_ambientDomain.measurableSet.nullMeasurableSet hWD ?_
      filter_upwards with x hx
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hχ_tsW h), mul_zero]
    have hW_eq_int : ∫ x in (W : Set Euclid3), F x * χ x =
        ∫ x in (W : Set Euclid3), F x * TauCeti.W1p.value φW x := by
      refine setIntegral_congr_ae W.isOpen.measurableSet ?_
      filter_upwards [ae_restrict_iff' W.isOpen.measurableSet |>.mp hφW_val] with x hx hxW
      rw [hx hxW]
    have hcov := TauCeti.PDE.setIntegral_pullbackDensity_mul_value_compL
      ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ hΦL zero_lt_one hΦdet hW_image F φW
    rw [hφ_eq] at hcov
    rw [hDW, hW_eq_int, ← hcov]
    refine setIntegral_congr_ae B.isOpen.measurableSet ?_
    filter_upwards [ae_restrict_iff' B.isOpen.measurableSet |>.mp
      (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ)] with w hw hwB
    rw [hw hwB]
  have hRHS2 : ∫ x in P.interfaceSurface, g x * χ x ∂P.interfaceMeasure =
      - ∫ w in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        (DG w 2 * φ w + G w * fderiv ℝ (φ : Euclid3 → ℝ) w (EuclideanSpace.single 2 1)) := by
    have hσ_int : ∫ x in P.interfaceSurface, g x * χ x ∂P.interfaceMeasure =
        ∫ x in P.ambientDomain ∩ frontier P.referenceSide, g x * χ x ∂μH[(2 : ℕ)] := by
      rw [hσ_eq, Measure.restrict_restrict_of_subset Subset.rfl, hΓ_eq]
    have hφ_tsB : tsupport (φ : Euclid3 → ℝ) ⊆ ball (0 : Euclid3) R := hB_eq ▸ φ.tsupport_subset
    rw [hσ_int, integral_interface_comp_chartUnflattenMap_eq hP.isOpen_ambientDomain hD_ball
      hr₀ hM hR₁ hR₂ h0 hcd hlip hmatch hθ_one hφ_tsB]
    have hibp := hG_ibp φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    have hB_up : ∫ w in (ifUpprHlf3 : Set Euclid3),
        (DG w 2 * φ w + G w * fderiv ℝ (φ : Euclid3 → ℝ) w (EuclideanSpace.single 2 1)) =
        ∫ w in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG w 2 * φ w + G w * fderiv ℝ (φ : Euclid3 → ℝ) w (EuclideanSpace.single 2 1)) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        ifUpprHlf3.isOpen.measurableSet.nullMeasurableSet inter_subset_right ?_
      filter_upwards with w hw
      have hnot : w ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦ hw.2 ⟨φ.tsupport_subset h, hw.1⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot]
      simp
    rw [hB_up] at hibp
    linarith
  rw [hLHS, hLHS_D, htrans_χ, hRHS1, hRHS2, sub_eq_add_neg]

/-- Given the geometric chart setup around an interface point, pull a single real weak
transmission solution `(u, F, g)` back to the flat ball, apply the flat shift estimate, and push
the resulting second weak derivatives back to `V ⊓ D₁` and `V ⊓ D₂`. -/
private lemma interface_chart_h2_apply {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P)
    {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    {C : BoundaryGraphChart 3} {r₀ M rD R a_max C_bdry C_lift C_flat lamFlat LamFlat : ℝ}
    {Kpull : ℝ≥0} {θ : Euclid2 → ℝ} {B B' W V : Opens Euclid3}
    (hU₁ : HasCkHolderBoundary 1 1 r₀ M P.referenceSide)
    (hsub1_eq : P.sub1 = P.ambientDomain ∩ P.referenceSide)
    (hsub2_eq : P.sub2 = P.ambientDomain \ closure P.referenceSide)
    (hr₀ : 0 < r₀) (hM : 0 < M) (hR₁ : R ≤ r₀ / 2) (hR₂ : R ≤ rD / (2 * (M + 1)))
    (ha_max : 0 ≤ a_max) (hC_lift_pos : 0 < C_lift) (hC_flat_nn : 0 ≤ C_flat)
    (hD_ball : ball C.center rD ⊆ P.ambientDomain)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : Euclid2, ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hfd_lip : ∀ a b : Euclid2, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    (hlip : ∀ a b : Euclid2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M P.referenceSide)
    (hθ_one : ∀ y' ∈ ball (0 : Euclid2) R, θ y' = 1)
    (hA_bd : ∀ x ∈ P.ambientDomain, ∀ η ξ : Euclid3,
      |TauCeti.PDE.matrixBilinearForm (A x) η ξ| ≤ a_max * ‖η‖ * ‖ξ‖)
    (hA_meas : AEStronglyMeasurable A (volume.restrict P.ambientDomain))
    (hB_eq : (B : Set Euclid3) = ball (0 : Euclid3) R)
    (hB'B : B' ≤ B)
    (hW_eq : (W : Set Euclid3) = chartFlattenMap C '' (B : Set Euclid3))
    (hV_eq : (V : Set Euclid3) = chartUnflattenMap C ⁻¹' (B' : Set Euclid3))
    (hWD : W ≤ ⟨P.ambientDomain, hP.isOpen_ambientDomain⟩)
    (hmaps_Φ : MapsTo (chartFlattenMap C) B W)
    (haFlat_ell : TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3)
      (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A) lamFlat LamFlat)
    (haFlat_meas : AEStronglyMeasurable
      (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A) (volume.restrict B))
    (haFlat_lip_up : LipschitzOnWith Kpull
      (fun w ↦ TauCeti.PDE.matrixBilinearForm
        (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A w))
      ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)))
    (haFlat_lip_lo : LipschitzOnWith Kpull
      (fun w ↦ TauCeti.PDE.matrixBilinearForm
        (TauCeti.PDE.pullbackPrincipal (chartFlattenMap C) A w))
      ((B : Set Euclid3) ∩ (lowerHalf3 : Set Euclid3)))
    (hbdry : ∀ g : Euclid3 → ℝ, MemBoundarySlobodeckij (1 / 2) 2 P.referenceSide g →
      MemLp (fun y' ↦ chartSurfaceWeight C θ y' *
          g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))) 2 volume ∧
      gagliardoSeminorm 2 (1 / 2) 2 univ volume
        (fun y' ↦ chartSurfaceWeight C θ y' * g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)))
        ≠ ⊤ ∧
      (eLpNorm (fun y' ↦ chartSurfaceWeight C θ y' *
          g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))) 2 volume).toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ volume
          (fun y' ↦ chartSurfaceWeight C θ y' *
            g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)))).toReal ≤
        C_bdry * boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g)
    (hlift : ∀ gFlat : Euclid2 → ℝ, MemLp gFlat 2 volume →
      gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat ≠ ⊤ →
      ∃ (G : Euclid3 → ℝ) (DG : Euclid3 → Euclid3),
        MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ∧
        MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ∧
        eLpNorm G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) +
          eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
          ENNReal.ofReal C_lift *
            (eLpNorm gFlat 2 volume + gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat) ∧
        (∀ (k : Fin 2) (h : ℝ),
          eLpNorm (fun x ↦ G (x + h • EuclideanSpace.single k.castSucc 1) - G x)
            2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
            ENNReal.ofReal |h| * eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))) ∧
        (∀ φ : Euclid3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x in (ifUpprHlf3 : Set Euclid3),
            (DG x 2 * φ x + G x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) =
            -∫ x' : Euclid2, gFlat x' * φ (@euclideanSplitJoin 3 x' 0)))
    (hflat_shift : ∀ (a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (uFlat : TauCeti.W1p volume B 2)
      (fFlat : Euclid3 → ℝ) (G : Euclid3 → ℝ) (DG : Euclid3 → Euclid3),
      TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3) a lamFlat LamFlat →
      AEStronglyMeasurable a (volume.restrict B) →
      LipschitzOnWith Kpull (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))
        ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) →
      LipschitzOnWith Kpull (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))
        ((B : Set Euclid3) ∩ (lowerHalf3 : Set Euclid3)) →
      MemLp fFlat 2 (volume.restrict B) →
      MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) →
      MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) →
      (∀ (k : Fin 2) (h : ℝ),
        eLpNorm (fun x ↦ G (x + h • EuclideanSpace.single k.castSucc 1) - G x)
          2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
          ENNReal.ofReal |h| * eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))) →
      (∀ φ : Euclid3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ (ifUpprHlf3 : Set Euclid3) →
        ∫ x in (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * φ x + G x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) = 0) →
      (∀ φ : 𝓓(B, ℝ),
        TauCeti.PDE.energyFormH1 a 0 0 uFlat (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
          (∫ x in (B : Set Euclid3), fFlat x * φ x) -
          ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
            (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1))) →
      (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict (B' ⊓ ifUpprHlf3 : Opens Euclid3)),
        ‖H‖ ≤ C_flat * (‖TauCeti.W1p.value uFlat‖ + ‖TauCeti.W1p.gradient uFlat‖ +
          (eLpNorm fFlat 2 (volume.restrict B)).toReal +
          (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
        TauCeti.HasWeakLineDerivOn volume (B' ⊓ ifUpprHlf3)
          (fun x ↦ TauCeti.W1p.gradient uFlat x j) H (EuclideanSpace.single i 1)) ∧
      (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict (B' ⊓ lowerHalf3 : Opens Euclid3)),
        ‖H‖ ≤ C_flat * (‖TauCeti.W1p.value uFlat‖ + ‖TauCeti.W1p.gradient uFlat‖ +
          (eLpNorm fFlat 2 (volume.restrict B)).toReal +
          (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
        TauCeti.HasWeakLineDerivOn volume (B' ⊓ lowerHalf3)
          (fun x ↦ TauCeti.W1p.gradient uFlat x j) H (EuclideanSpace.single i 1)))
    (u : TauCeti.W1p volume ⟨P.ambientDomain, hP.isOpen_ambientDomain⟩ 2)
    (F g : Euclid3 → ℝ)
    (hF : MemLp F 2 (volume.restrict P.ambientDomain))
    (hg_slob : MemBoundarySlobodeckij (1 / 2) 2 P.referenceSide g)
    (hg_int : IntegrableOn g P.interfaceSurface P.interfaceMeasure)
    (heq : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P.ambientDomain →
      ∫ x in P.ambientDomain,
        TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (TauCeti.W1p.gradient u x) =
      (∫ x in P.ambientDomain, F x * φ x) +
        ∫ x in P.interfaceSurface, g x * φ x ∂P.interfaceMeasure) :
    let K_in : ℝ := max (2 * (1 + M)) (max 1 (C_lift * C_bdry))
    let C_z : ℝ := 9 * (1 + M) ^ 2 * (C_flat * K_in) + 3 * M * (2 * (1 + M))
    (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict (V ⊓ ⟨P.sub1, hP.isOpen_loc1⟩ : Opens Euclid3)),
      ‖H‖ ≤ C_z * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
        (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal +
        boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g) ∧
      TauCeti.HasWeakLineDerivOn volume (V ⊓ ⟨P.sub1, hP.isOpen_loc1⟩)
        (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1)) ∧
    (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict (V ⊓ ⟨P.sub2, hP.isOpen_loc2⟩ : Opens Euclid3)),
      ‖H‖ ≤ C_z * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
        (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal +
        boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g) ∧
      TauCeti.HasWeakLineDerivOn volume (V ⊓ ⟨P.sub2, hP.isOpen_loc2⟩)
        (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1)) := by
  intro K_in C_z
  let Φ := chartFlattenMap C
  let Ψ := chartUnflattenMap C
  let aFlat : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ := TauCeti.PDE.pullbackPrincipal Φ A
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_chartFlattenMap hcd
  have hΦ_diff : DifferentiableOn ℝ Φ B := (hΦ_cd.differentiable one_ne_zero).differentiableOn
  have hΦ_inj : InjOn Φ B := (chartFlattenMap_injective C).injOn
  let uW : TauCeti.W1p volume W 2 := TauCeti.W1p.restrictL hWD u
  have hΦL : ∀ w ∈ (B : Set Euclid3), ‖fderiv ℝ Φ w‖ ≤ 1 + M := fun w _ ↦
    norm_fderiv_chartFlattenMap_le hM.le hcd hfd w
  have hΦdet : ∀ w ∈ (B : Set Euclid3), (1 : ℝ) ≤ |(fderiv ℝ Φ w).det| := fun w _ ↦
    (abs_det_fderiv_chartFlattenMap hcd w).ge
  let uFlat : TauCeti.W1p volume B 2 :=
    TauCeti.W1p.compL Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ hΦL zero_lt_one hΦdet uW
  let fFlat : Euclid3 → ℝ := TauCeti.PDE.pullbackDensity Φ F
  have hfFlat_mem : MemLp fFlat 2 (volume.restrict B) :=
    TauCeti.PDE.memLp_pullbackDensity hΦ_diff hΦ_inj hmaps_Φ hΦL zero_lt_one hΦdet
      (hF.mono_measure (Measure.restrict_mono hWD le_rfl))
  have hmap_Φ : (volume.restrict (B : Set Euclid3)).map Φ ≤
      (1 : ℝ≥0∞) • volume.restrict P.ambientDomain := by
    have h1 := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume
      B.isOpen hΦ_diff hΦ_inj hmaps_Φ zero_lt_one hΦdet
    rw [ENNReal.ofReal_one, inv_one, one_smul] at h1
    rw [one_smul]
    exact h1.trans (Measure.restrict_mono hWD le_rfl)
  have hfFlat_norm : (eLpNorm fFlat 2 (volume.restrict B)).toReal ≤
      (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal := by
    have hfeq : fFlat = F ∘ Φ := by
      ext w
      simp [fFlat, Φ, TauCeti.PDE.pullbackDensity_apply, abs_det_fderiv_chartFlattenMap hcd w]
    rw [hfeq]
    have hle := MeasureTheory.eLpNorm_comp_le_of_map_le_smul
      (g := F) hΦ_cd.continuous.aemeasurable hmap_Φ 2
    simp only [ENNReal.one_rpow, one_mul] at hle
    exact ENNReal.toReal_mono hF.eLpNorm_lt_top.ne hle
  have huFlat_norm : ‖uFlat‖ ≤ (1 + M) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := by
    have h1 := TauCeti.W1p.norm_compL_le Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ
      hΦL zero_lt_one hΦdet uW
    have hmax : max (1 : ℝ) (1 + M) = 1 + M := max_eq_right (by linarith)
    rw [hmax, inv_one, Real.one_rpow, mul_one] at h1
    calc ‖uFlat‖ ≤ (1 + M) * ‖uW‖ := h1
      _ ≤ (1 + M) * ‖u‖ :=
          mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_restrictL_le hWD u) (by linarith)
      _ ≤ (1 + M) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) :=
          mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_le_norm_value_add_norm_gradient u)
            (by linarith)
  have huFlat_sum_le : ‖TauCeti.W1p.value uFlat‖ + ‖TauCeti.W1p.gradient uFlat‖ ≤
      2 * (1 + M) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := by
    have hv := TauCeti.W1p.norm_value_le uFlat
    have hg := TauCeti.W1p.norm_gradient_le uFlat
    linarith
  let gFlat : Euclid2 → ℝ := fun y' ↦
    chartSurfaceWeight C θ y' * g (Φ (@euclideanSplitJoin 3 y' 0))
  obtain ⟨hgFlat_lp, hgFlat_semi, hgFlat_bd⟩ := hbdry g hg_slob
  obtain ⟨G, DG, hG_mem, hDG_mem, hGDG_bd, hG_shift, hG_ibp⟩ :=
    hlift gFlat hgFlat_lp hgFlat_semi
  have hDG_norm : (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal ≤
      C_lift * C_bdry * boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g := by
    have hfin : ENNReal.ofReal C_lift *
        (eLpNorm gFlat 2 volume + gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat) ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hgFlat_lp.eLpNorm_lt_top, hgFlat_semi.lt_top⟩)).ne
    have h1 : (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal ≤
        C_lift * ((eLpNorm gFlat 2 volume).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat).toReal) := by
      have hle : eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
          ENNReal.ofReal C_lift *
            (eLpNorm gFlat 2 volume + gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat) :=
        le_add_self.trans hGDG_bd
      have hr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_lift_pos.le,
        ENNReal.toReal_add hgFlat_lp.eLpNorm_lt_top.ne hgFlat_semi] at hr
      exact hr
    calc (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal
        ≤ C_lift * (C_bdry * boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g) :=
          h1.trans (mul_le_mul_of_nonneg_left hgFlat_bd hC_lift_pos.le)
      _ = C_lift * C_bdry * boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g := by ring
  have hflat_eq : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 aFlat 0 0 uFlat (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        (∫ w in (B : Set Euclid3), fFlat w * φ w) -
        ∫ w in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG w 2 * φ w + G w * fderiv ℝ (φ : Euclid3 → ℝ) w (EuclideanSpace.single 2 1)) :=
    fun φ ↦ flat_transmission_eq_of_chart hP hr₀ hM hR₁ hR₂ ha_max hD_ball
      h0 hcd hfd hlip hmatch hθ_one hA_bd hA_meas hB_eq hW_eq.symm hWD hΦ_diff hΦ_inj hmaps_Φ
      hΦL hΦdet hF hg_int heq hG_ibp φ
  have hG_ibp_zero : ∀ φ : Euclid3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ (ifUpprHlf3 : Set Euclid3) →
      ∫ x in (ifUpprHlf3 : Set Euclid3),
        (DG x 2 * φ x + G x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) = 0 := by
    intro φ hφ hφ_cs hφ_ts
    rw [hG_ibp φ hφ hφ_cs, neg_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y' ↦ ?_)
    have hnot : @euclideanSplitJoin 3 y' 0 ∉ tsupport φ := fun h ↦ by
      have hpos : (0 : ℝ) < (@euclideanSplitJoin 3 y' 0) 2 := mem_ifUpprHlf3.mp (hφ_ts h)
      have hz0 : (@euclideanSplitJoin 3 y' 0) 2 = 0 := by
        have hv := verticalCoord_euclideanSplitJoin (by omega : 0 < 3) y' 0
        rw [verticalCoord_apply_of_pos (by omega : 0 < 3)] at hv
        exact hv
      linarith
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rfl
  obtain ⟨hflat_up, hflat_lo⟩ := hflat_shift aFlat uFlat fFlat G DG haFlat_ell haFlat_meas
    haFlat_lip_up haFlat_lip_lo hfFlat_mem hG_mem hDG_mem hG_shift hG_ibp_zero hflat_eq
  let N_in : ℝ := ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
    (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal +
    boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g
  have hflat_rhs_le : ‖TauCeti.W1p.value uFlat‖ + ‖TauCeti.W1p.gradient uFlat‖ +
      (eLpNorm fFlat 2 (volume.restrict B)).toReal +
      (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal ≤ K_in * N_in := by
    have hK1 : 2 * (1 + M) ≤ K_in := le_max_left _ _
    have hK2 : (1 : ℝ) ≤ K_in := (le_max_left _ _).trans (le_max_right _ _)
    have hK3 : C_lift * C_bdry ≤ K_in := (le_max_right _ _).trans (le_max_right _ _)
    have ht1 : ‖TauCeti.W1p.value uFlat‖ + ‖TauCeti.W1p.gradient uFlat‖ ≤
        K_in * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) :=
      huFlat_sum_le.trans (mul_le_mul_of_nonneg_right hK1 (by positivity))
    have ht2 : (eLpNorm fFlat 2 (volume.restrict B)).toReal ≤
        K_in * (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal :=
      hfFlat_norm.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hK2 ENNReal.toReal_nonneg)
    have ht3 : (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal ≤
        K_in * boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g :=
      hDG_norm.trans (mul_le_mul_of_nonneg_right hK3
        (boundarySlobodeckijNorm_nonneg (1 / 2) 2 P.referenceSide g))
    dsimp [N_in]
    linarith
  have hgrad_ae : TauCeti.W1p.gradient uFlat =ᵐ[volume.restrict B]
      fun w ↦ (fderiv ℝ Φ w).adjoint (TauCeti.W1p.gradient u (Φ w)) := by
    have h1 := TauCeti.W1p.gradient_compL_ae Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hmaps_Φ
      hΦL zero_lt_one hΦdet uW
    have hmap_ΦW : (volume.restrict (B : Set Euclid3)).map Φ ≤
        (1 : ℝ≥0∞) • volume.restrict (W : Set Euclid3) := by
      have h := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume
        B.isOpen hΦ_diff hΦ_inj hmaps_Φ zero_lt_one hΦdet
      simpa only [ENNReal.ofReal_one, inv_one] using h
    have h2 := MeasureTheory.ae_comp_of_map_absolutelyContinuous hΦ_cd.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hmap_ΦW)
      (TauCeti.W1p.gradient_restrictL_ae hWD u)
    filter_upwards [h1, h2] with w hw1 hw2
    rw [hw1, hw2]
  have hgradFlat_le : ‖TauCeti.W1p.gradient uFlat‖ ≤ 2 * (1 + M) * N_in := by
    have h1 := TauCeti.W1p.norm_gradient_le uFlat
    have h2 : ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ ≤ N_in := by
      dsimp [N_in]
      linarith [ENNReal.toReal_nonneg (a := eLpNorm F 2 (volume.restrict P.ambientDomain)),
        boundarySlobodeckijNorm_nonneg (1 / 2) 2 P.referenceSide g]
    calc ‖TauCeti.W1p.gradient uFlat‖
        ≤ (1 + M) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := h1.trans huFlat_norm
      _ ≤ 2 * (1 + M) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * (1 + M) * N_in := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmaps_phys1 : MapsTo Ψ ((V ⊓ ⟨P.sub1, hP.isOpen_loc1⟩ : Opens Euclid3) : Set Euclid3)
      ((B' ⊓ ifUpprHlf3 : Opens Euclid3) : Set Euclid3) := by
    rintro x ⟨hxV, hx1⟩
    have hxB' : Ψ x ∈ (B' : Set Euclid3) := by
      rw [hV_eq] at hxV; exact hxV
    refine ⟨hxB', ?_⟩
    have hx1' : x ∈ P.sub1 := hx1
    rw [hsub1_eq] at hx1'
    have hxB : Ψ x ∈ ball (0 : Euclid3) R := hB_eq ▸ hB'B hxB'
    exact (chartFlattenMap_mem_referenceSide_iff hr₀ hM hR₁ h0 hlip hmatch hxB).mp
      (by simpa only [Φ, Ψ, chartFlattenMap_chartUnflattenMap] using hx1'.2)
  have hmaps_phys2 : MapsTo Ψ ((V ⊓ ⟨P.sub2, hP.isOpen_loc2⟩ : Opens Euclid3) : Set Euclid3)
      ((B' ⊓ lowerHalf3 : Opens Euclid3) : Set Euclid3) := by
    rintro x ⟨hxV, hx2⟩
    have hxB' : Ψ x ∈ (B' : Set Euclid3) := by
      rw [hV_eq] at hxV; exact hxV
    refine ⟨hxB', ?_⟩
    have hx2' : x ∈ P.sub2 := hx2
    rw [hsub2_eq] at hx2'
    have hxB : Ψ x ∈ ball (0 : Euclid3) R := hB_eq ▸ hB'B hxB'
    exact (chartFlattenMap_mem_sub2_iff hU₁.isOpen hD_ball hr₀ hM hR₁ hR₂ h0 hlip hmatch hxB).mp
      (by simpa only [Φ, Ψ, chartFlattenMap_chartUnflattenMap] using hx2')
  have hpush1 := pushforward_side_h2 hM hcd hfd hfd_lip (inf_le_left.trans hB'B) hmaps_phys1
    hgrad_ae (E_bd := C_flat * (K_in * N_in)) fun i k ↦ by
      obtain ⟨H, hH_n, hH_wd⟩ := hflat_up i k
      exact ⟨H, hH_n.trans (mul_le_mul_of_nonneg_left hflat_rhs_le hC_flat_nn), hH_wd⟩
  have hpush2 := pushforward_side_h2 hM hcd hfd hfd_lip (inf_le_left.trans hB'B) hmaps_phys2
    hgrad_ae (E_bd := C_flat * (K_in * N_in)) fun i k ↦ by
      obtain ⟨H, hH_n, hH_wd⟩ := hflat_lo i k
      exact ⟨H, hH_n.trans (mul_le_mul_of_nonneg_left hflat_rhs_le hC_flat_nn), hH_wd⟩
  have hbd_alg :
      9 * (1 + M) ^ 2 * (C_flat * (K_in * N_in)) + 3 * M * ‖TauCeti.W1p.gradient uFlat‖ ≤
        C_z * N_in := by
    calc 9 * (1 + M) ^ 2 * (C_flat * (K_in * N_in)) + 3 * M * ‖TauCeti.W1p.gradient uFlat‖
        ≤ 9 * (1 + M) ^ 2 * (C_flat * (K_in * N_in)) + 3 * M * (2 * (1 + M) * N_in) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hgradFlat_le (by positivity : 0 ≤ 3 * M))
      _ = C_z * N_in := by dsimp [C_z]; ring
  exact ⟨fun i j ↦ by
      obtain ⟨H, hH_n, hH_wd⟩ := hpush1 i j
      exact ⟨H, hH_n.trans hbd_alg, hH_wd⟩,
    fun i j ↦ by
      obtain ⟨H, hH_n, hH_wd⟩ := hpush2 i j
      exact ⟨H, hH_n.trans hbd_alg, hH_wd⟩⟩

/-! ### Main local interface chart $H^2$ shift theorem -/

/-- **Local $C^{1,1}$ interface chart piecewise $H^2$ shift theorem.** For every local interface
partition `P`, piecewise-Lipschitz uniformly elliptic matrix field `A`, and interface point
$z \in \Gamma_D = D \cap \partial U_1$, there exist an open neighborhood $V \ni z$ contained in $D$
and a uniform constant $C_z \ge 0$ such that every real weak transmission solution $u \in H^1(D)$
with $F \in L^2(D)$ and $g \in H^{1/2}(\partial U_1)$ admits all second weak derivatives in $L^2$
on both $V \cap D_1$ and $V \cap D_2$, uniformly bounded by
$C_z (\|u\|_{L^2(D)} + \|\nabla u\|_{L^2(D)} + \|F\|_{L^2(D)} + \|g\|_{H^{1/2}(\partial U_1)})$. -/
theorem exists_interface_chart_h2_shift {P : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P)
    {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsPiecewiseLipschitzEllipticMatrix P A)
    {z : Euclid3} (hz : z ∈ P.interfaceSurface) :
    ∃ (V : Opens Euclid3) (C_z : ℝ),
      z ∈ (V : Set Euclid3) ∧ (V : Set Euclid3) ⊆ P.ambientDomain ∧ 0 ≤ C_z ∧
      ∀ (u : TauCeti.W1p volume ⟨P.ambientDomain, hP.isOpen_ambientDomain⟩ 2)
        (F g : Euclid3 → ℝ),
        MemLp F 2 (volume.restrict P.ambientDomain) →
        MemBoundarySlobodeckij (1 / 2) 2 P.referenceSide g →
        IntegrableOn g P.interfaceSurface P.interfaceMeasure →
        (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P.ambientDomain →
          ∫ x in P.ambientDomain,
            TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (TauCeti.W1p.gradient u x) =
          (∫ x in P.ambientDomain, F x * φ x) +
            ∫ x in P.interfaceSurface, g x * φ x ∂P.interfaceMeasure) →
        (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict
            (V ⊓ ⟨P.sub1, hP.isOpen_loc1⟩ : Opens Euclid3)),
          ‖H‖ ≤ C_z * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
            (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal +
            boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g) ∧
          TauCeti.HasWeakLineDerivOn volume (V ⊓ ⟨P.sub1, hP.isOpen_loc1⟩)
            (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1)) ∧
        (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict
            (V ⊓ ⟨P.sub2, hP.isOpen_loc2⟩ : Opens Euclid3)),
          ‖H‖ ≤ C_z * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
            (eLpNorm F 2 (volume.restrict P.ambientDomain)).toReal +
            boundarySlobodeckijNorm (1 / 2) 2 P.referenceSide g) ∧
          TauCeti.HasWeakLineDerivOn volume (V ⊓ ⟨P.sub2, hP.isOpen_loc2⟩)
            (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1)) := by
  -- Extract partition geometry and `C^{1,1}` chart centered at `z`.
  obtain ⟨_, _, _, _, hsub1_eq, hsub2_eq, hΓ_eq, ⟨r₀, M, hreg⟩, _, _, _, _⟩ :=
    isLocalInterfacePartition_iff.mp hP
  have hU₁ : HasCkHolderBoundary 1 1 r₀ M P.referenceSide := by
    rcases hreg with h11 | h20
    · exact h11
    · exact hasCkHolderBoundary_one_one_of_two_zero h20
  obtain ⟨_, _, _, _, hr₀, hM, _, _⟩ := hasCkHolderBoundary_iff.mp hU₁
  have hzD : z ∈ P.ambientDomain := (hΓ_eq ▸ hz).1
  have hzΓ : z ∈ frontier P.referenceSide := (hΓ_eq ▸ hz).2
  obtain ⟨C, hcenter, h0, hcd, hfd, hfd_lip, hlip, hmatch⟩ := hU₁.exists_c11_chart hzΓ
  obtain ⟨rD, hrD_pos, hD_ball⟩ := Metric.isOpen_iff.mp hP.isOpen_ambientDomain z hzD
  rw [← hcenter] at hD_ball
  let R : ℝ := min (r₀ / 2) (rD / (2 * (M + 1)))
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  have hR₁ : R ≤ r₀ / 2 := min_le_left _ _
  have hR₂ : R ≤ rD / (2 * (M + 1)) := min_le_right _ _
  let D_op : Opens Euclid3 := ⟨P.ambientDomain, hP.isOpen_ambientDomain⟩
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let B' : Opens Euclid3 := ⟨ball (0 : Euclid3) (R / 2), isOpen_ball⟩
  let Φ := chartFlattenMap C
  let Ψ := chartUnflattenMap C
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_chartUnflattenMap hcd
  have hW_eq : Φ '' (B : Set Euclid3) = Ψ ⁻¹' (B : Set Euclid3) := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; simpa only [mem_preimage, Φ, Ψ, chartUnflattenMap_chartFlattenMap]
    · intro hx; exact ⟨Ψ x, hx, chartFlattenMap_chartUnflattenMap C x⟩
  have hV_eq : Φ '' (B' : Set Euclid3) = Ψ ⁻¹' (B' : Set Euclid3) := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; simpa only [mem_preimage, Φ, Ψ, chartUnflattenMap_chartFlattenMap]
    · intro hx; exact ⟨Ψ x, hx, chartFlattenMap_chartUnflattenMap C x⟩
  let W : Opens Euclid3 := ⟨Φ '' (B : Set Euclid3), hW_eq ▸ B.isOpen.preimage hΨ_cd.continuous⟩
  let V : Opens Euclid3 := ⟨Φ '' (B' : Set Euclid3), hV_eq ▸ B'.isOpen.preimage hΨ_cd.continuous⟩
  have hWD : W ≤ D_op := by
    rintro _ ⟨w, hw, rfl⟩
    exact hD_ball (chartFlattenMap_mem_ball_of_mem_ball hM hR₂ h0 hlip hw)
  have hVW : V ≤ W := image_mono (ball_subset_ball (by linarith))
  have hzV : z ∈ (V : Set Euclid3) := by
    refine ⟨0, mem_ball_self (by positivity), ?_⟩
    dsimp only [Φ]
    rw [chartFlattenMap_zero C h0, hcenter]
  have hmaps_Φ : MapsTo Φ B W := fun w hw ↦ ⟨w, hw, rfl⟩
  -- Smooth 2D boundary cutoff `θ` equal to 1 on `closedBall 0 R` with support in `ball 0 (3r₀/4)`.
  have hcb_sub : closedBall (0 : Euclid2) R ⊆ ball (0 : Euclid2) (3 * r₀ / 4) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨θ, hθ_cd, hθ_range, hθ_one_int, hθ_cs, hθ_ts⟩ :=
    (isCompact_closedBall (0 : Euclid2) R).exists_contDiff_cutoff isOpen_ball hcb_sub
  have hθ_bd : ∀ y' : Euclid2, |θ y'| ≤ 1 := fun y' ↦ by
    have hm := hθ_range (mem_range_self y')
    rw [abs_of_nonneg hm.1]; exact hm.2
  have hθ_one : ∀ y' ∈ ball (0 : Euclid2) R, θ y' = 1 := fun y' hy' ↦
    interior_subset (hθ_one_int (ball_subset_closedBall hy'))
  -- Ellipticity, measurability, and piecewise Lipschitz bounds for `A` and `aFlat`.
  obtain ⟨a_min, a_max, L, ha_min, ha_le, hL, hA_ell, hA_lip⟩ :=
    uniformlyEllipticOn_of_isPiecewiseLipschitzEllipticMatrix hA
  have hA_meas : AEStronglyMeasurable A (volume.restrict P.ambientDomain) :=
    aestronglyMeasurable_of_isPiecewiseLipschitzEllipticMatrix hA _
  have hA_bd : ∀ x ∈ P.ambientDomain, ∀ η ξ : Euclid3,
      |TauCeti.PDE.matrixBilinearForm (A x) η ξ| ≤ a_max * ‖η‖ * ‖ξ‖ := fun x hx η ξ ↦ by
    rw [TauCeti.PDE.matrixBilinearForm_apply]; exact hA_ell.upper_bound hx η ξ
  let aFlat : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ := TauCeti.PDE.pullbackPrincipal Φ A
  let lamFlat : ℝ := 1 * a_min / (1 + M) ^ 2
  let LamFlat : ℝ := (1 + M) ^ Fintype.card (Fin 3) * (1 + M) ^ 2 * a_max
  have haFlat_ell : TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3) aFlat lamFlat LamFlat :=
    hA_ell.pullbackPrincipal (fun w hw ↦ hWD (hmaps_Φ hw))
      ⟨0, mem_ball_self hR_pos⟩
      (fun w _ ↦ norm_fderiv_chartFlattenMap_le hM.le hcd hfd w)
      (fun w _ v ↦ norm_le_mul_fderiv_chartFlattenMap hM.le hcd hfd w v)
      zero_lt_one (fun w _ ↦ (abs_det_fderiv_chartFlattenMap hcd w).ge)
  have hmaps_up : MapsTo Φ ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) P.sub1 := by
    rintro w ⟨hwB, hwUp⟩
    rw [hsub1_eq]
    exact ⟨hWD (hmaps_Φ hwB),
      (chartFlattenMap_mem_referenceSide_iff hr₀ hM hR₁ h0 hlip hmatch hwB).mpr hwUp⟩
  have hmaps_lo : MapsTo Φ ((B : Set Euclid3) ∩ (lowerHalf3 : Set Euclid3)) P.sub2 := by
    rintro w ⟨hwB, hwLo⟩
    rw [hsub2_eq]
    exact (chartFlattenMap_mem_sub2_iff hU₁.isOpen hD_ball hr₀ hM hR₁ hR₂ h0 hlip hmatch hwB).mpr
      hwLo
  let Kpull : ℝ≥0 := ⟨9 * L * (1 + M) ^ 3 + 2 * a_max * M * (1 + M) ^ 2, by
    have : 0 ≤ a_max := ha_min.le.trans ha_le; positivity⟩
  have haFlat_lip_up : LipschitzOnWith Kpull
      (fun w ↦ TauCeti.PDE.matrixBilinearForm (aFlat w))
      ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) :=
    lipschitzOnWith_pullbackPrincipal_side hM.le (ha_min.le.trans ha_le) hL hcd hfd hfd_lip
      hmaps_up (fun x hx ↦ hA_bd x (hsub1_eq ▸ hx).1)
      (lipschitzOnWith_matrixBilinearForm_of_entry_lip hL fun i j ↦ (hA_lip i j).1)
  have haFlat_lip_lo : LipschitzOnWith Kpull
      (fun w ↦ TauCeti.PDE.matrixBilinearForm (aFlat w))
      ((B : Set Euclid3) ∩ (lowerHalf3 : Set Euclid3)) :=
    lipschitzOnWith_pullbackPrincipal_side hM.le (ha_min.le.trans ha_le) hL hcd hfd hfd_lip
      hmaps_lo (fun x hx ↦ hA_bd x (hsub2_eq ▸ hx).1)
      (lipschitzOnWith_matrixBilinearForm_of_entry_lip hL fun i j ↦ (hA_lip i j).2)
  have haFlat_meas : AEStronglyMeasurable aFlat (volume.restrict B) := by
    let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
    let Bup : Set Euclid3 := (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)
    let Blo : Set Euclid3 := (B : Set Euclid3) ∩ (lowerHalf3 : Set Euclid3)
    have hcont_up : ContinuousOn aFlat Bup :=
      TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm haFlat_lip_up.continuousOn
    have hcont_lo : ContinuousOn aFlat Blo :=
      TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm haFlat_lip_lo.continuousOn
    have hopen_up : IsOpen Bup := B.isOpen.inter ifUpprHlf3.isOpen
    have hopen_lo : IsOpen Blo := B.isOpen.inter lowerHalf3.isOpen
    have hcont_union : ContinuousOn aFlat (Bup ∪ Blo) := by
      intro w hw
      rcases hw with h1 | h2
      · exact (hcont_up.continuousAt (hopen_up.mem_nhds h1)).continuousWithinAt
      · exact (hcont_lo.continuousAt (hopen_lo.mem_nhds h2)).continuousWithinAt
    have hae_eq : (Bup ∪ Blo : Set Euclid3) =ᵐ[volume] (B : Set Euclid3) := by
      have hae_ne : ∀ᵐ w : Euclid3 ∂volume, w 2 ≠ 0 := by
        rw [ae_iff]; simpa only [not_not] using volume_hyperplane_two_eq_zero
      filter_upwards [hae_ne] with w hw2
      refine ⟨fun (h : w ∈ Bup ∪ Blo) ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1), fun hwB ↦ ?_⟩
      rcases lt_or_gt_of_ne hw2 with hlt | hgt
      · exact Or.inr ⟨hwB, mem_lowerHalf3.mpr hlt⟩
      · exact Or.inl ⟨hwB, mem_ifUpprHlf3.mpr hgt⟩
    rw [← Measure.restrict_congr_set hae_eq]
    exact hcont_union.aestronglyMeasurable (hopen_up.union hopen_lo).measurableSet
  -- Obtain universal constants from boundary localization, half-space lift, and flat shift.
  obtain ⟨C_bdry, _, hbdry⟩ :=
    exists_localized_boundary_gagliardo_bound hU₁ hr₀ hM h0 hcd hfd hfd_lip hlip hmatch
      hθ_cd hθ_bd hθ_cs hθ_ts
  obtain ⟨C_lift, hC_lift_pos, hlift⟩ := exists_halfSpaceLift_of_gagliardo
  have hB'_cpt : IsCompact (closure (B' : Set Euclid3)) := by
    dsimp only [B', Opens.coe_mk]
    rw [closure_ball (0 : Euclid3) (by positivity)]
    exact isCompact_closedBall 0 _
  have hB'_sub : closure (B' : Set Euclid3) ⊆ B := by
    dsimp only [B', B, Opens.coe_mk]
    rw [closure_ball (0 : Euclid3) (by positivity)]
    exact closedBall_subset_ball (by linarith)
  obtain ⟨C_flat, hC_flat_nn, hflat_shift⟩ :=
    exists_flatTransmission_h2_shift hB'_cpt hB'_sub haFlat_ell.pos haFlat_ell.le Kpull
  let K_in : ℝ := max (2 * (1 + M)) (max 1 (C_lift * C_bdry))
  have hK_in_nn : 0 ≤ K_in := le_trans zero_le_one ((le_max_left _ _).trans (le_max_right _ _))
  let C_z : ℝ := 9 * (1 + M) ^ 2 * (C_flat * K_in) + 3 * M * (2 * (1 + M))
  refine ⟨V, C_z, hzV, hVW.trans hWD, by positivity, fun u F g hF hg_slob hg_int heq ↦
    interface_chart_h2_apply hP hU₁ hsub1_eq hsub2_eq hr₀ hM hR₁ hR₂ (ha_min.le.trans ha_le)
      hC_lift_pos hC_flat_nn hD_ball h0 hcd hfd hfd_lip hlip hmatch hθ_one hA_bd hA_meas rfl
      (ball_subset_ball (by linarith)) rfl hV_eq hWD hmaps_Φ haFlat_ell haFlat_meas haFlat_lip_up
      haFlat_lip_lo hbdry
      (fun gFlat hg1 hg2 ↦ by
        obtain ⟨G, DG, -, -, h1, h2, h3, h4, h5⟩ := hlift gFlat hg1 hg2
        exact ⟨G, DG, h1, h2, h3, h4, h5⟩)
      hflat_shift u F g hF hg_slob hg_int heq⟩

end MeasureTheory

end
