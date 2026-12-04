module

public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Geometry.IsotropicConvex.MeanNorm
import PaperLib.Probability.RandomMatrix.GordonEscape

/-!
# Gordon's Escape Through a Mesh for Convex Bodies

This module establishes Gordon's escape-through-a-mesh inequality for convex bodies containing `0`
in their interior under standard Lean axioms, deriving both the Gaussian matrix kernel estimate and
the invariant Haar measure bounds on the projection Grassmannian from
`ProbabilityTheory.gordon_escape_through_mesh_ker`:

1. **Gaussian matrix kernel escape bound**
   (`PaperLib.ProbabilityTheory.measureReal_stdGaussianMatrix_ker_convexBody_escape`): for
   `1 ≤ n`, `1 ≤ m`, and a convex body `K ⊆ EuclideanSpace ℝ (Fin m)` with
   `0 ∈ interior (K : Set _)`, a standard `n × m` Gaussian matrix `G ~ stdGaussianMatrix n m`
   satisfies `‖x‖ ≤ 2 * (a_m / a_n) * K.meanRadius` for all `x ∈ K ∩ ker G` with probability at
   least `1 - Real.exp (-a_n ^ 2 / 8)`.
2. **Grassmannian escape through a mesh and two-dimensional witness**
   (`PaperLib.MeasureTheory.measureReal_grassmannianMeasure_convexBody_escape_exp`,
   `PaperLib.MeasureTheory.measureReal_grassmannianMeasure_convexBody_escape`,
   `PaperLib.MeasureTheory.exists_grassmannian_convexBody_escape_fin_two`): pushing forward
   `stdGaussianMatrix n m` along `G ↦ (range Gᵀ)ᗮ` transfers both the sharp `exp (-a_n ^ 2 / 8)`
   bound and the `(7 / 2) * exp (-a_n ^ 2 / 72)` bound to `grassmannianMeasure m (m - n)` for
   `1 ≤ n < m`, with an explicit `(n = 1, m = 2)` unit-ball witness.

## Main results

* `PaperLib.ProbabilityTheory.measureReal_stdGaussianMatrix_ker_convexBody_escape`
* `PaperLib.MeasureTheory.measureReal_grassmannianMeasure_convexBody_escape_exp`
* `PaperLib.MeasureTheory.measureReal_grassmannianMeasure_convexBody_escape`
* `PaperLib.MeasureTheory.exists_grassmannian_convexBody_escape_fin_two`

## References

* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in
  $\mathbb{R}^n$*, Geometric Aspects of Functional Analysis (1986–87), Lecture Notes in Math.
  **1317**, Springer, Berlin, 1988, 84–106, `doi:10.1007/BFb0081737`.
* R. Vershynin, *High-Dimensional Probability*, Cambridge Series in Statistical and Probabilistic
  Mathematics, Cambridge Univ. Press, 2018, `doi:10.1017/9781108231596`.
* G. Pisier, *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge Tracts in
  Mathematics **94**, Cambridge Univ. Press, 1989, `doi:10.1017/CBO9780511662454`.
* S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis, Part I*,
  Math. Surveys Monogr. **202**, Amer. Math. Soc., Providence, RI, 2015, `doi:10.1090/surv/202`.
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace PaperLib

/-! ### 1. Gaussian matrix kernel escape for convex bodies -/

namespace ProbabilityTheory

section ConvexBodyMatrixEscape

private lemma integrable_innerSupportFun_stdGaussian {m : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin m))) :
    Integrable (fun g : EuclideanSpace ℝ (Fin m) ↦ K.innerSupportFun g)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have hlip : LipschitzWith ⟨K.circumradius, K.circumradius_nonneg⟩ K.innerSupportFun :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact K.abs_innerSupportFun_sub_le_circumradius_mul_norm u v
  refine ((integrable_norm_stdGaussian.const_mul K.circumradius).add
      (integrable_const |K.innerSupportFun 0|)).mono'
    hlip.continuous.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  have hsub := K.abs_innerSupportFun_sub_le_circumradius_mul_norm g 0
  rw [sub_zero] at hsub
  have htri : |K.innerSupportFun g| ≤
      |K.innerSupportFun g - K.innerSupportFun 0| + |K.innerSupportFun 0| := by
    conv_lhs => rw [← sub_add_cancel (K.innerSupportFun g) (K.innerSupportFun 0)]
    exact abs_add_le _ _
  simpa only [Real.norm_eq_abs, Pi.add_apply] using htri.trans (add_le_add hsub le_rfl)

private lemma smul_inv_norm_mem_sphere_and_smul_mem {m : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin m))}
    (hK : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (K : Set _))
    {r : ℝ} (hr_pos : 0 < r) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ K) (hx_gt : r < ‖x‖) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ∧
      r • (‖x‖⁻¹ • x) ∈ (K : Set _) := by
  have hx_pos : 0 < ‖x‖ := hr_pos.trans hx_gt
  have hu_sph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  have hu_K : r • (‖x‖⁻¹ • x) ∈ (K : Set _) := by
    have ht0 : 0 ≤ r / ‖x‖ := (div_pos hr_pos hx_pos).le
    have ht1 : r / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hx_gt.le
    have hconv := K.convex (interior_subset hK) hx (sub_nonneg.mpr ht1) ht0 (sub_add_cancel _ _)
    simpa [smul_smul, div_eq_mul_inv] using hconv
  exact ⟨hu_sph, hu_K⟩

private lemma measurableSet_forall_mem_convexBody_norm_le
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {m : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin m))) (r : ℝ)
    {P : Y → EuclideanSpace ℝ (Fin m) → Prop}
    (hP_closed : ∀ k : ℕ, IsClosed { p : Y × { x : EuclideanSpace ℝ (Fin m) //
      x ∈ (K : Set _) ∩ { x | r + ((k : ℝ) + 1)⁻¹ ≤ ‖x‖ } } | P p.1 p.2.1 }) :
    MeasurableSet { y : Y | ∀ x ∈ K, P y x → ‖x‖ ≤ r } := by
  let S : Set Y := { y | ∀ x ∈ K, P y x → ‖x‖ ≤ r }
  let C : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦
    (K : Set _) ∩ { x | r + ((k : ℝ) + 1)⁻¹ ≤ ‖x‖ }
  have hC_cpt (k : ℕ) : IsCompact (C k) :=
    K.isCompact.inter_right (isClosed_le continuous_const continuous_norm)
  have hbad_eq : Sᶜ = ⋃ k : ℕ, { y : Y | ∃ x ∈ C k, P y x } := by
    ext y
    simp only [Set.mem_compl_iff, S, Set.mem_ofPred_eq, not_forall, not_le,
      Set.mem_iUnion, C, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hxK, hPx, hx_gt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx_gt)
      refine ⟨k, x, ⟨hxK, ?_⟩, hPx⟩
      rw [one_div] at hk; linarith
    · rintro ⟨k, x, ⟨hxK, hxr⟩, hPx⟩
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact ⟨x, hxK, hPx, by linarith⟩
  have hpiece_closed (k : ℕ) : IsClosed { y : Y | ∃ x ∈ C k, P y x } := by
    have hcpt : CompactSpace (C k) := isCompact_iff_compactSpace.mp (hC_cpt k)
    rw [show { y : Y | ∃ x ∈ C k, P y x } = Prod.fst '' { p : Y × C k | P p.1 p.2.1 } by
      ext y; simp]
    exact isClosedMap_fst_of_compactSpace _ (hP_closed k)
  change MeasurableSet S
  rw [← compl_compl S, hbad_eq]
  exact (MeasurableSet.iUnion fun k ↦ (hpiece_closed k).measurableSet).compl

private lemma measureReal_stdGaussianMatrix_ker_escape_of_radius {n m : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin m)))
    (hK : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (K : Set _))
    {r aₙ : ℝ} (hr_pos : 0 < r) (haₙ_pos : 0 < aₙ)
    (haₙ_eq : aₙ = ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
    (hw_bound : r⁻¹ * ∫ g : EuclideanSpace ℝ (Fin m), K.innerSupportFun g
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ aₙ / 2) :
    1 - Real.exp (-aₙ ^ 2 / 8) ≤
      (TauCeti.Probability.stdGaussianMatrix n m).real
        { G : Matrix (Fin n) (Fin m) ℝ | ∀ x ∈ K, G.mulVec x.ofLp = 0 → ‖x‖ ≤ r } := by
  let T : Set (EuclideanSpace ℝ (Fin m)) := { u ∈ Metric.sphere 0 1 | r • u ∈ (K : Set _) }
  have hT_sub : T ⊆ Metric.sphere 0 1 := fun _ hu ↦ hu.1
  let E_good : Set (Matrix (Fin n) (Fin m) ℝ) :=
    { G | ∀ x ∈ K, G.mulVec x.ofLp = 0 → ‖x‖ ≤ r }
  change 1 - Real.exp (-aₙ ^ 2 / 8) ≤ (TauCeti.Probability.stdGaussianMatrix n m).real E_good
  by_cases hT_empty : T = ∅
  · have h_univ : E_good = Set.univ := by
      refine Set.eq_univ_of_forall fun G x hx _ ↦ ?_
      by_contra! hx_gt
      have huT : ‖x‖⁻¹ • x ∈ T := smul_inv_norm_mem_sphere_and_smul_mem hK hr_pos hx hx_gt
      rw [hT_empty] at huT
      exact huT
    rw [h_univ, probReal_univ]
    linarith [Real.exp_pos (-aₙ ^ 2 / 8)]
  have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_empty
  have hT_bdd : Bornology.IsBounded T := Metric.isBounded_sphere.subset hT_sub
  have hwT_le : gaussianWidthSet T ≤ aₙ / 2 := by
    rw [gaussianWidthSet_def]
    have hpt (g : EuclideanSpace ℝ (Fin m)) :
        sSup ((fun u ↦ ⟪g, u⟫_ℝ) '' T) ≤ r⁻¹ * K.innerSupportFun g := by
      refine csSup_le (hT_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hsupp : ⟪r • u, g⟫_ℝ ≤ K.innerSupportFun g := K.inner_le_innerSupportFun g hu.2
      rw [real_inner_smul_left, real_inner_comm] at hsupp
      calc ⟪g, u⟫_ℝ = r⁻¹ * (r * ⟪g, u⟫_ℝ) := by field_simp [hr_pos.ne']
        _ ≤ r⁻¹ * K.innerSupportFun g :=
            mul_le_mul_of_nonneg_left hsupp (inv_nonneg.mpr hr_pos.le)
    have hmono := integral_mono (integrable_sSup_inner_stdGaussian hT_bdd)
      ((integrable_innerSupportFun_stdGaussian K).const_mul r⁻¹) hpt
    rw [integral_const_mul] at hmono
    exact hmono.trans hw_bound
  have hω : gaussianWidthSet T ≤
      ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← haₙ_eq]
    exact hwT_le.trans (by linarith)
  have hesc := _root_.ProbabilityTheory.gordon_escape_through_mesh_ker
    (M := n) (N := m) hT_ne hT_sub hω
  have hexp_le :
      Real.exp (-((∫ h : EuclideanSpace ℝ (Fin n),
          ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))) - gaussianWidthSet T) ^ 2 / 2) ≤
        Real.exp (-aₙ ^ 2 / 8) := by
    refine Real.exp_le_exp.mpr ?_
    rw [← haₙ_eq]
    have hdiff : aₙ / 2 ≤ aₙ - gaussianWidthSet T := by linarith
    have hsq : (aₙ / 2) ^ 2 ≤ (aₙ - gaussianWidthSet T) ^ 2 :=
      sq_le_sq' (by linarith) hdiff
    linarith
  have hbad_sub :
      E_goodᶜ ⊆ { G : Matrix (Fin n) (Fin m) ℝ | ∃ u ∈ T, G.toEuclideanLin u = 0 } := by
    intro G hG
    simp only [Set.mem_compl_iff, E_good, Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨x, hxK, hxker, hx_gt⟩ := hG
    obtain ⟨hu_sph, hu_K⟩ := smul_inv_norm_mem_sphere_and_smul_mem hK hr_pos hxK hx_gt
    refine ⟨‖x‖⁻¹ • x, ⟨hu_sph, hu_K⟩, ?_⟩
    have hx_lin : G.toEuclideanLin x = 0 := by
      ext i
      change (G *ᵥ x.ofLp) i = 0
      exact congrFun hxker i
    rw [map_smul, hx_lin, smul_zero]
  have hmeas_E_good : MeasurableSet E_good := by
    refine measurableSet_forall_mem_convexBody_norm_le K r
      (P := fun (G : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) ↦ G.mulVec x.ofLp = 0)
      fun _ ↦ isClosed_eq (continuous_fst.matrix_mulVec
        ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp
          (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hcompl : (TauCeti.Probability.stdGaussianMatrix n m).real E_good +
      (TauCeti.Probability.stdGaussianMatrix n m).real E_goodᶜ = 1 := by
    rw [measureReal_compl hmeas_E_good, probReal_univ]; ring
  linarith [measureReal_mono (μ := TauCeti.Probability.stdGaussianMatrix n m) hbad_sub,
    hesc.trans hexp_le]

/-- **Gordon's Gaussian-matrix escape bound for convex bodies.** For `n ≥ 1`, `m ≥ 1`, and a
convex body `K` in `EuclideanSpace ℝ (Fin m)` containing `0` in its interior, a standard `n × m`
Gaussian matrix `G ~ stdGaussianMatrix n m` satisfies `‖x‖ ≤ 2 * (a_m / a_n) * K.meanRadius` for
all `x ∈ K ∩ ker G` with probability at least `1 - Real.exp (-a_n ^ 2 / 8)`. -/
theorem measureReal_stdGaussianMatrix_ker_convexBody_escape {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (K : ConvexBody (EuclideanSpace ℝ (Fin m)))
    (hK : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (K : Set _)) :
    let aₙ := ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))
    let aₘ := ∫ g : EuclideanSpace ℝ (Fin m), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m))
    1 - Real.exp (-aₙ ^ 2 / 8) ≤
      (TauCeti.Probability.stdGaussianMatrix n m).real
        { G : Matrix (Fin n) (Fin m) ℝ |
          ∀ x ∈ K, G.mulVec x.ofLp = 0 → ‖x‖ ≤ 2 * (aₘ / aₙ) * K.meanRadius } := by
  intro aₙ aₘ
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have haₙ_pos : 0 < aₙ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by
    simp only [finrank_euclideanSpace_fin]; exact div_pos (Nat.cast_pos.mpr hn) two_pos))
    ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian
  have haₘ_pos : 0 < aₘ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by
    simp only [finrank_euclideanSpace_fin]; exact div_pos (Nat.cast_pos.mpr hm) two_pos))
    ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hMstar_pos : 0 < K.meanRadius := by
    have hclosed : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (ρ / 2) ⊆ (K : Set _) :=
      Metric.closedBall_subset_ball (by linarith) |>.trans hρ_ball
    have hle : ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin m))
        _ (by linarith : 0 ≤ ρ / 2) ≤ K :=
      fun x hx ↦ hclosed (by simpa [ConvexBody.coe_closedBall] using hx)
    have hmr := ConvexBody.meanRadius_le_of_le hle
    rw [ConvexBody.meanRadius_closedBall (by linarith)] at hmr
    linarith
  have hr_pos : 0 < 2 * (aₘ / aₙ) * K.meanRadius := by positivity
  have hw_bound : (2 * (aₘ / aₙ) * K.meanRadius)⁻¹ *
      ∫ g : EuclideanSpace ℝ (Fin m), K.innerSupportFun g
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ aₙ / 2 := by
    rw [ConvexBody.integral_innerSupportFun_stdGaussian_eq K]
    change (2 * (aₘ / aₙ) * K.meanRadius)⁻¹ * (aₘ * K.meanRadius) ≤ aₙ / 2
    exact le_of_eq (by field_simp [haₙ_pos.ne', haₘ_pos.ne', hMstar_pos.ne'])
  exact measureReal_stdGaussianMatrix_ker_escape_of_radius K hK hr_pos haₙ_pos rfl hw_bound

end ConvexBodyMatrixEscape

end ProbabilityTheory

/-! ### 2. Grassmannian escape theorem and witness -/

namespace MeasureTheory

section GrassmannianEscape

private lemma stdGaussianMatrixMeasure_eq_stdGaussianMatrix (m n : ℕ) :
    stdGaussianMatrixMeasure m n = TauCeti.Probability.stdGaussianMatrix m n := by
  rw [stdGaussianMatrixMeasure_def,
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m n).map_eq]

private lemma inner_toLp_transpose_mulVec {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 (Gᵀ *ᵥ v), x⟫_ℝ = v ⬝ᵥ (G.mulVec x.ofLp) := by
  rw [PiLp.inner_apply]
  calc (∑ j : Fin m, ⟪(WithLp.toLp 2 (Gᵀ *ᵥ v)).ofLp j, x.ofLp j⟫_ℝ)
      = x.ofLp ⬝ᵥ (Gᵀ *ᵥ v) := by simp [dotProduct, RCLike.inner_apply]
    _ = (x.ofLp ᵥ* Gᵀ) ⬝ᵥ v := Matrix.dotProduct_mulVec x.ofLp Gᵀ v
    _ = (G *ᵥ x.ofLp) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (G.mulVec x.ofLp) := dotProduct_comm _ _

private lemma range_orthComplProjEquiv_rangeProjOrStd_transpose {m n : ℕ} (hn : n ≤ m)
    {G : Matrix (Fin n) (Fin m) ℝ}
    (hG : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ Gᵀ.mulVecLin)) = n) :
    (LinearMap.range ((orthComplProjEquiv m n hn (rangeProjOrStd m n hn Gᵀ) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).toLinearMap) :
      Set (EuclideanSpace ℝ (Fin m))) =
      { x | G.mulVec x.ofLp = 0 } := by
  rw [coe_orthComplProjEquiv, coe_rangeProjOrStd_of_finrank_eq hn hG,
    ContinuousLinearMap.starProjection_orthCompl, Submodule.range_starProjection]
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal, LinearMap.mem_range,
    LinearMap.comp_apply, Matrix.mulVecLin_apply, forall_exists_index, forall_apply_eq_imp_iff,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i (1 : ℝ))
    have hdot : (Pi.single i (1 : ℝ)) ⬝ᵥ (G.mulVec x.ofLp) = (G.mulVec x.ofLp) i := by
      simp [dotProduct, Pi.single_apply]
    change ⟪WithLp.toLp 2 (Gᵀ *ᵥ Pi.single i (1 : ℝ)), x⟫_ℝ = 0 at hi
    rw [inner_toLp_transpose_mulVec, hdot] at hi
    exact hi
  · intro hx v
    change ⟪WithLp.toLp 2 (Gᵀ *ᵥ v), x⟫_ℝ = 0
    rw [inner_toLp_transpose_mulVec, hx, dotProduct_zero]

/-- **Gordon's escape through a mesh (sharp Gaussian-concentration form).**
For `1 ≤ n < m` and any convex body `K` in `EuclideanSpace ℝ (Fin m)` containing `0` in its
interior, the set of codimension-`n` projections `P` satisfying
`∀ x ∈ K, x ∈ LinearMap.range P.1.toLinearMap → ‖x‖ ≤ 2 * (a_m / a_n) * K.meanRadius` is Borel
measurable and has invariant Haar measure at least `1 - Real.exp (-a_n ^ 2 / 8)`. -/
theorem measureReal_grassmannianMeasure_convexBody_escape_exp {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (K : ConvexBody (EuclideanSpace ℝ (Fin m)))
    (hK : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (K : Set _)) :
    let aₙ := ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))
    let aₘ := ∫ g : EuclideanSpace ℝ (Fin m), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m))
    let S : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n)) :=
      { P | ∀ x ∈ K, x ∈ LinearMap.range P.1.toLinearMap → ‖x‖ ≤ 2 * (aₘ / aₙ) * K.meanRadius }
    MeasurableSet S ∧
      1 - Real.exp (-aₙ ^ 2 / 8) ≤
        (grassmannianMeasure m (m - n) (Nat.sub_le m n)).real S := by
  intro aₙ aₘ S
  set r : ℝ := 2 * (aₘ / aₙ) * K.meanRadius
  have hS_meas : MeasurableSet S := by
    have hmem_iff (P : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n))
        (x : EuclideanSpace ℝ (Fin m)) :
        x ∈ LinearMap.range P.1.toLinearMap ↔ P.1 x = x := by
      rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian P.2,
        Submodule.range_starProjection]
      exact ⟨fun hx ↦ Submodule.starProjection_eq_self_iff.mpr hx, fun hx ↦ by
        rw [← hx]; exact Submodule.starProjection_apply_mem _ x⟩
    have hS_eq : S = { P : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n) |
        ∀ x ∈ K, P.1 x = x → ‖x‖ ≤ r } := by
      ext P
      simp only [S, Set.mem_ofPred_eq]
      exact forall₂_congr fun x _ ↦ imp_congr_left (hmem_iff P x)
    rw [hS_eq]
    refine PaperLib.ProbabilityTheory.measurableSet_forall_mem_convexBody_norm_le K r
      (P := fun (P : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n))
        (x : EuclideanSpace ℝ (Fin m)) ↦ P.1 x = x) fun k ↦ ?_
    have hcont_ev : Continuous (fun p :
        projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n) ×
          { x : EuclideanSpace ℝ (Fin m) //
            x ∈ (K : Set _) ∩ { x | r + ((k : ℝ) + 1)⁻¹ ≤ ‖x‖ } } ↦ p.1.1 p.2.1) :=
      Continuous.clm_apply (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
    exact isClosed_eq hcont_ev (continuous_subtype_val.comp continuous_snd)
  refine ⟨hS_meas, ?_⟩
  let Ψ : Matrix (Fin n) (Fin m) ℝ → projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n) :=
    fun G ↦ orthComplProjEquiv m n hnm.le (rangeProjOrStd m n hnm.le Gᵀ)
  have htr_cont : Continuous (Matrix.transpose : Matrix (Fin n) (Fin m) ℝ →
      Matrix (Fin m) (Fin n) ℝ) :=
    continuous_id.matrix_transpose
  have htr_meas : Measurable (Matrix.transpose : Matrix (Fin n) (Fin m) ℝ →
      Matrix (Fin m) (Fin n) ℝ) := htr_cont.measurable
  have hΨ_meas : Measurable Ψ :=
    (orthComplProjEquiv m n hnm.le).continuous.measurable.comp
      ((measurable_rangeProjOrStd m n hnm.le).comp htr_meas)
  have hΨ_map : (TauCeti.Probability.stdGaussianMatrix n m).map Ψ =
      grassmannianMeasure m (m - n) (Nat.sub_le m n) := by
    have hcomp : Ψ = (orthComplProjEquiv m n hnm.le) ∘ (rangeProjOrStd m n hnm.le) ∘
        Matrix.transpose := rfl
    rw [hcomp, ← Measure.map_map (orthComplProjEquiv m n hnm.le).continuous.measurable
        ((measurable_rangeProjOrStd m n hnm.le).comp htr_meas),
      ← Measure.map_map (measurable_rangeProjOrStd m n hnm.le) htr_meas,
      TauCeti.Probability.map_transpose_stdGaussianMatrix,
      ← stdGaussianMatrixMeasure_eq_stdGaussianMatrix,
      map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure m n hnm.le,
      (measurePreserving_orthComplProj m n hnm.le).map_eq]
  have hae_ran : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n m),
      (LinearMap.range ((Ψ G).1.toLinearMap) : Set (EuclideanSpace ℝ (Fin m))) =
        { x | G.mulVec x.ofLp = 0 } := by
    have hae_m := ae_finrank_range_stdGaussianMatrixMeasure m n hnm.le
    rw [stdGaussianMatrixMeasure_eq_stdGaussianMatrix,
      ← TauCeti.Probability.map_transpose_stdGaussianMatrix n m,
      ae_map_iff htr_meas.aemeasurable] at hae_m
    · filter_upwards [hae_m] with G hG
      exact range_orthComplProjEquiv_rangeProjOrStd_transpose hnm.le hG
    · have hset : { H : Matrix (Fin m) (Fin n) ℝ |
          Module.finrank ℝ (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
            H.mulVecLin)) = n } = { H : Matrix (Fin m) (Fin n) ℝ | (Hᵀ * H).det ≠ 0 } := by
        ext H; simp only [Set.mem_ofPred_eq]
        have hfin : Module.finrank ℝ (LinearMap.range
            ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ H.mulVecLin)) = H.rank := by
          rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]; rfl
        rw [hfin]
        constructor
        · intro hr
          have hinj : Function.Injective H.mulVecLin := by
            rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
            have h1 := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
            have h2 : Module.finrank ℝ (Fin n → ℝ) = n := by simp
            have h3 : Module.finrank ℝ (LinearMap.range H.mulVecLin) = n := hr
            omega
          have hHtinj : Function.Injective (Hᵀ * H).mulVec := by
            change Function.Injective (Hᵀ * H).mulVecLin
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
            have hdot : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = 0 := by
              calc (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = (v ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ v) := by rw [Matrix.vecMul_transpose]
                _ = v ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ v)) := (Matrix.dotProduct_mulVec v Hᵀ (H *ᵥ v)).symm
                _ = v ⬝ᵥ ((Hᵀ * H) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
                _ = 0 := by rw [hv, dotProduct_zero]
            exact hinj (by simpa using dotProduct_self_eq_zero.mp hdot)
          exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Hᵀ * H)).mp
            (Matrix.mulVec_injective_iff_isUnit.mp hHtinj))
        · intro hdet
          refine le_antisymm (by simpa [Fintype.card_fin] using H.rank_le_card_width) ?_
          have hr : (Hᵀ * H).rank = n := by
            simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
          exact hr.symm.trans_le (Matrix.rank_mul_le_right Hᵀ H)
      rw [hset]
      have htr_cont' : Continuous (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ →
          Matrix (Fin n) (Fin m) ℝ) :=
        continuous_id.matrix_transpose
      exact (isClosed_singleton.preimage
        ((htr_cont'.matrix_mul continuous_id).matrix_det)).measurableSet.compl
  have hS_pre : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n m),
      (∀ x ∈ K, G.mulVec x.ofLp = 0 → ‖x‖ ≤ r) → G ∈ Ψ ⁻¹' S := by
    filter_upwards [hae_ran] with G hG hE x hxK hxran
    have hxq : x ∈ (LinearMap.range ((Ψ G).1.toLinearMap) : Set (EuclideanSpace ℝ (Fin m))) :=
      hxran
    rw [hG] at hxq
    exact hE x hxK hxq
  have hmeas_G : (TauCeti.Probability.stdGaussianMatrix n m).real
      { G : Matrix (Fin n) (Fin m) ℝ | ∀ x ∈ K, G.mulVec x.ofLp = 0 → ‖x‖ ≤ r } ≤
      (TauCeti.Probability.stdGaussianMatrix n m).real (Ψ ⁻¹' S) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hS_pre)
  have hmap_real : (grassmannianMeasure m (m - n) (Nat.sub_le m n)).real S =
      (TauCeti.Probability.stdGaussianMatrix n m).real (Ψ ⁻¹' S) := by
    rw [Measure.real, Measure.real, ← hΨ_map, Measure.map_apply hΨ_meas hS_meas]
  rw [hmap_real]
  exact (PaperLib.ProbabilityTheory.measureReal_stdGaussianMatrix_ker_convexBody_escape
    hn (by omega) K hK).trans hmeas_G

/-- **Gordon's escape through a mesh (`(7 / 2) * exp (-a_n ^ 2 / 72)` form).**
For `1 ≤ n < m` and any convex body `K` in `EuclideanSpace ℝ (Fin m)` containing `0` in its
interior, the set of codimension-`n` projections `P` satisfying
`∀ x ∈ K, x ∈ LinearMap.range P.1.toLinearMap → ‖x‖ ≤ 2 * (a_m / a_n) * K.meanRadius` is Borel
measurable and has invariant Haar measure at least `1 - (7 / 2) * Real.exp (-(1 / 72) * a_n ^ 2)`.
-/
theorem measureReal_grassmannianMeasure_convexBody_escape {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (K : ConvexBody (EuclideanSpace ℝ (Fin m)))
    (hK : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (K : Set _)) :
    let aₙ := ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))
    let aₘ := ∫ g : EuclideanSpace ℝ (Fin m), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m))
    let S : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n)) :=
      { P | ∀ x ∈ K, x ∈ LinearMap.range P.1.toLinearMap → ‖x‖ ≤ 2 * (aₘ / aₙ) * K.meanRadius }
    MeasurableSet S ∧
      1 - (7 / 2 : ℝ) * Real.exp (-(1 / 72 : ℝ) * aₙ ^ 2) ≤
        (grassmannianMeasure m (m - n) (Nat.sub_le m n)).real S := by
  intro aₙ aₘ S
  obtain ⟨hmeas, hexp⟩ := measureReal_grassmannianMeasure_convexBody_escape_exp hn hnm K hK
  refine ⟨hmeas, ?_⟩
  have hcomp : Real.exp (-aₙ ^ 2 / 8) ≤ (7 / 2 : ℝ) * Real.exp (-(1 / 72 : ℝ) * aₙ ^ 2) := by
    have h1 : Real.exp (-aₙ ^ 2 / 8) ≤ Real.exp (-(1 / 72 : ℝ) * aₙ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg aₙ])
    linarith [Real.exp_pos (-(1 / 72 : ℝ) * aₙ ^ 2)]
  linarith

/-- **Nontrivial two-dimensional Grassmannian escape witness (`n = 1, m = 2`).** For the closed
unit ball `K = closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the good codimension-`1` projection
locus has positive Haar measure `≥ 1 - (7 / 2) * exp (-a₁ ^ 2 / 72)` and explicitly contains
`stdCoordProj 2 1`. -/
theorem exists_grassmannian_convexBody_escape_fin_two :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    let a₁ := ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1))
    let a₂ := ∫ g : EuclideanSpace ℝ (Fin 2), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 2))
    let S : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) :=
      { P | ∀ x ∈ K, x ∈ LinearMap.range P.1.toLinearMap → ‖x‖ ≤ 2 * (a₂ / a₁) * K.meanRadius }
    stdCoordProj 2 1 (by decide) ∈ S ∧
      1 - (7 / 2 : ℝ) * Real.exp (-(1 / 72 : ℝ) * a₁ ^ 2) ≤
        (grassmannianMeasure 2 1 (by decide)).real S := by
  have hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one : Set _) :=
    ConvexBody.zero_mem_interior_closedBall zero_lt_one
  have hesc := measureReal_grassmannianMeasure_convexBody_escape (n := 1) (m := 2)
    le_rfl (by decide) (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) hK
  refine ⟨fun x hx _ ↦ ?_, hesc.2⟩
  have ha₁ : 0 < ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by simp only [finrank_euclideanSpace_fin]; norm_num))
      ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian
  have ha₂ : ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤
      ∫ g : EuclideanSpace ℝ (Fin 2), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    have h1 :
        ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤ 1 := by
      simpa only [finrank_euclideanSpace_fin, Nat.cast_one, Real.sqrt_one] using
        ConvexBody.integral_norm_stdGaussian_le_sqrt_finrank (E := EuclideanSpace ℝ (Fin 1))
    have h2 :
        1 ≤ ∫ g : EuclideanSpace ℝ (Fin 2), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
      have hbd := ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian
        (E := EuclideanSpace ℝ (Fin 2))
      rwa [finrank_euclideanSpace_fin, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
        Real.sqrt_one] at hbd
    linarith
  have hx1 : ‖x‖ ≤ 1 := by simpa [ConvexBody.coe_closedBall, mem_closedBall_zero_iff] using hx
  have hmr : (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).meanRadius = 1 :=
    ConvexBody.meanRadius_closedBall zero_le_one
  have hratio : 1 ≤
      (∫ g : EuclideanSpace ℝ (Fin 2), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) /
        ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
    (one_le_div ha₁).mpr ha₂
  exact hx1.trans (by rw [hmr, mul_one]; linarith)

end GrassmannianEscape

end MeasureTheory

end PaperLib

end
