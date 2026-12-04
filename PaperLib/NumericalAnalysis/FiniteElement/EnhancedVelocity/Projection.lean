module

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.DiscreteOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Enhanced Velocity Raviart–Thomas Projection and Interpolation Estimates

This module formalizes the local normal-flux projection $\Pi^* : (C^1)^d \to V_h$ onto the
enhanced velocity space on non-matching hyperrectangular meshes in
`EuclideanSpace ℝ (Fin (n + 1))`, proves that its normal-flux degrees of freedom are conforming,
establishes discrete divergence commutativity
$(\nabla \cdot (\Pi^* \mathbf{q} - \mathbf{q}), w)_\Omega = 0$
for all $w \in W_h$, and proves the optimal $O(h)$ $L^2(\Omega)$ interpolation error bound.

## Main declarations

* `PaperLib.FiniteElement.IsVectorPiecewiseC1OnMesh`, `PaperLib.FiniteElement.strongDiv`:
  piecewise-$C^1$ regularity and strong divergence $\nabla \cdot \mathbf{q}$ for vector fields.
* `PaperLib.FiniteElement.piStarDof`, `PaperLib.FiniteElement.piStarDof_conforming`:
  sub-face normal-flux degrees of freedom
  $\alpha_{T, i, \pm, S}(\mathbf{q}) = |S|^{-1} \int_S q_i(\iota_i(x_{T, i}^\pm, y))\,dy$ and
  proof of normal-flux conformity across non-matching interfaces.
* `PaperLib.FiniteElement.piStar`, `PaperLib.FiniteElement.piStar_mem_enhancedVelocitySpace`,
  `PaperLib.FiniteElement.piStar_add`, `PaperLib.FiniteElement.piStar_smul`:
  the enhanced velocity projection $\Pi^* \mathbf{q} \in V_h$ and its linearity API.
* `PaperLib.FiniteElement.cell_integral_enhancedDiv_piStar_eq`,
  `PaperLib.FiniteElement.inner_enhancedDiv_piStar_sub_div_eq_zero`:
  cellwise divergence conservation and discrete divergence orthogonality
  $(\nabla \cdot (\Pi^* \mathbf{q} - \mathbf{q}), w)_\Omega = 0$ for all $w \in W_h$.
* `PaperLib.FiniteElement.piStar_sub_norm_sq_le`, `PaperLib.FiniteElement.piStar_sub_norm_le`:
  global $L^2(\Omega)$ interpolation error bounds
  $\|\mathbf{q} - \Pi^* \mathbf{q}\|_{L^2(\Omega)} \le 4 h \|\nabla \mathbf{q}\|_{L^2(\Omega)}$.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace PaperLib.FiniteElement

open _root_.FiniteElement

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Piecewise-C¹ Vector Fields and Strong Divergence -/

section VectorRegularity

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Predicate stating that every component `x ↦ q x i` of a vector field
`q : ℝ^{n+1} → ℝ^{n+1}` is continuously differentiable up to the boundary on each closed cell of
`mesh`. -/
def IsVectorPiecewiseC1OnMesh (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ i : Fin (n + 1), IsPiecewiseC1OnMesh mesh (fun x ↦ q x i)

/-- Definitional unfolding of `IsVectorPiecewiseC1OnMesh`. -/
@[grind =]
theorem isVectorPiecewiseC1OnMesh_iff (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    IsVectorPiecewiseC1OnMesh mesh q ↔
      ∀ i : Fin (n + 1), IsPiecewiseC1OnMesh mesh (fun x ↦ q x i) := by rfl

/-- Every globally `C^1` vector field satisfies `IsVectorPiecewiseC1OnMesh mesh q`. -/
theorem isVectorPiecewiseC1OnMesh_of_contDiff (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : ContDiff ℝ 1 q) : IsVectorPiecewiseC1OnMesh mesh q := fun i ↦
  isPiecewiseC1OnMesh_of_contDiff mesh
    (((ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (n + 1) ↦ ℝ)).toContinuousLinearMap).contDiff.comp hq)

private lemma finiteMeasure_domain (mesh : EnhancedMesh n Ω) :
    IsFiniteMeasure (volume.restrict (Ω : Set (Vec n))) :=
  ⟨by simpa using mesh.volume_ne_top.lt_top⟩

private lemma finiteMeasure_cell (T : RectCell n) :
    IsFiniteMeasure (volume.restrict (T.openSet : Set (Vec n))) :=
  ⟨by simpa using T.volume_openSet_ne_top.lt_top⟩

private lemma ae_eq_iUnion_cells_local (mesh : EnhancedMesh n Ω) :
    (Ω : Set (Vec n)) =ᵐ[volume] ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) :=
  ae_eq_set.mpr ⟨mesh.cover_ae, by
    rw [sdiff_eq_empty.mpr (Set.iUnion_subset fun T ↦
      SetLike.coe_subset_coe.mpr (mesh.cell_subset T)), measure_empty]⟩

/-- Every vector field satisfying `IsVectorPiecewiseC1OnMesh mesh q` belongs to `L^2(Ω; ℝ^{n+1})`.
-/
theorem IsVectorPiecewiseC1OnMesh.memLp {mesh : EnhancedMesh n Ω}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    MemLp q 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have := finiteMeasure_domain mesh
  have hcont : ∀ T : mesh.Elem, ContinuousOn q (mesh.cell T).closedSet := fun T ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (hq i).continuousOn_cell T)
  choose C hC using fun T : mesh.Elem ↦
    (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn (hcont T)
  have haesm : AEStronglyMeasurable q (volume.restrict (Ω : Set (Vec n))) := by
    rw [Measure.restrict_congr_set (ae_eq_iUnion_cells_local mesh), aestronglyMeasurable_iUnion_iff]
    exact fun T ↦ ((hcont T).mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
      (mesh.cell T).openSet.isOpen.measurableSet
  refine MemLp.of_bound haesm
    (Finset.univ.sup' Finset.univ_nonempty fun T ↦ max (C T) 0) ?_
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (by convert mesh.cover_ae using 2)] with x hx hΩ
  have hex : x ∈ ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) := by
    by_contra hnot; exact hx ⟨hΩ, hnot⟩
  rcases Set.mem_iUnion.mp hex with ⟨T, hxT⟩
  exact (hC T x ((mesh.cell T).openSet_subset_closedSet hxT)).trans
    ((le_max_left _ _).trans (Finset.le_sup' (fun K ↦ max (C K) 0) (Finset.mem_univ T)))

/-- Pointwise strong divergence `∇ · q = ∑_i ∂_i q_i` of a vector field `q : ℝ^{n+1} → ℝ^{n+1}`. -/
def strongDiv (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1), fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `strongDiv`. -/
theorem strongDiv_def (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    strongDiv q x = ∑ i : Fin (n + 1), fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1) := by
  rfl

/-- Every vector field satisfying `IsVectorPiecewiseC1OnMesh mesh q` has `strongDiv q ∈ L^2(Ω)`. -/
theorem IsVectorPiecewiseC1OnMesh.memLp_strongDiv {mesh : EnhancedMesh n Ω}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    MemLp (strongDiv q) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have := finiteMeasure_domain mesh
  have hcont : ∀ T : mesh.Elem, ContinuousOn (strongDiv q) (mesh.cell T).closedSet := fun T ↦ by
    have hterm : ∀ i : Fin (n + 1),
        ContinuousOn (fun x ↦ fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1))
          (mesh.cell T).closedSet := fun i ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
        ((hq i).continuousOn_fderiv_cell T)
    change ContinuousOn
      (fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1))
      (mesh.cell T).closedSet
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s,
          fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)) =
          (fun x ↦ fderiv ℝ (fun z ↦ q z a) x (EuclideanSpace.single a 1) +
            ∑ i ∈ s, fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)) := by
        ext x; exact Finset.sum_insert ha
      rw [heq]; exact (hterm a).add ih
  choose C hC using fun T : mesh.Elem ↦
    (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn (hcont T)
  have haesm : AEStronglyMeasurable (strongDiv q) (volume.restrict (Ω : Set (Vec n))) := by
    rw [Measure.restrict_congr_set (ae_eq_iUnion_cells_local mesh), aestronglyMeasurable_iUnion_iff]
    exact fun T ↦ ((hcont T).mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
      (mesh.cell T).openSet.isOpen.measurableSet
  refine MemLp.of_bound haesm
    (Finset.univ.sup' Finset.univ_nonempty fun T ↦ max (C T) 0) ?_
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [compl_mem_ae_iff.mpr (by convert mesh.cover_ae using 2)] with x hx hΩ
  have hex : x ∈ ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (Vec n)) := by
    by_contra hnot; exact hx ⟨hΩ, hnot⟩
  rcases Set.mem_iUnion.mp hex with ⟨T, hxT⟩
  exact (hC T x ((mesh.cell T).openSet_subset_closedSet hxT)).trans
    ((le_max_left _ _).trans (Finset.le_sup' (fun K ↦ max (C K) 0) (Finset.mem_univ T)))

/-- Each squared partial derivative `(∂_j q_i)^2` of a piecewise-`C^1` vector field is integrable
on `Ω`. -/
theorem IsVectorPiecewiseC1OnMesh.integrableOn_partial_sq {mesh : EnhancedMesh n Ω}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) (i j : Fin (n + 1)) :
    IntegrableOn (fun x ↦ (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
  (hq i).integrableOn_partial_sq j

end VectorRegularity

/-! ### 2. Enhanced Velocity Projection Operator Π* -/

section ProjectionDef

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Normal-flux degrees of freedom of the enhanced velocity projection `Π^* q`:
on each sub-face `(T, i, ±, k)`, the face-averaged normal component
`|S_k|^{-1} ∫_{S_k} q_i(ι_i(x^±_{T, i}, y)) dy`. -/
def piStarDof (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) : FluxDof mesh :=
  fun T i s k ↦ ((mesh.facePart T i s).sub k).measure⁻¹ *
    ∫ y in ((mesh.facePart T i s).sub k).set,
      q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i

/-- Definitional unfolding of `piStarDof`. -/
theorem piStarDof_def (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStarDof mesh q = fun T i s k ↦ ((mesh.facePart T i s).sub k).measure⁻¹ *
      ∫ y in ((mesh.facePart T i s).sub k).set,
        q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i := by rfl

/-- Pointwise evaluation of `piStarDof`. -/
@[simp, grind =]
theorem piStarDof_apply (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) (k : mesh.FaceIdx T i s) :
    piStarDof mesh q T i s k = ((mesh.facePart T i s).sub k).measure⁻¹ *
      ∫ y in ((mesh.facePart T i s).sub k).set,
        q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i := by rfl

/-- Normal-flux conformity of `piStarDof mesh q` across all shared interior sub-faces of `mesh`. -/
theorem piStarDof_conforming (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    IsNormalFluxConforming mesh (piStarDof mesh q) := by
  rw [isNormalFluxConforming_iff]
  intro T₁ T₂ i hhi k₁ k₂ hsub
  simp only [piStarDof_apply, ↓reduceIte, Bool.false_eq_true]
  rw [hhi, hsub]

/-- Enhanced velocity Raviart–Thomas projection `Π^* q ∈ V_h ⊂ L^2(Ω; ℝ^{n+1})` defined by
reconstructing the sub-face normal-flux averages `piStarDof mesh q`. -/
def piStar (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  reconstructVelocity mesh (piStarDof mesh q)

/-- Definitional unfolding of `piStar`. -/
theorem piStar_def (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStar mesh q = reconstructVelocity mesh (piStarDof mesh q) := by rfl

/-- `piStar mesh q` always lies in `enhancedVelocitySpace mesh`. -/
theorem piStar_mem_enhancedVelocitySpace (mesh : EnhancedMesh n Ω)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStar mesh q ∈ enhancedVelocitySpace mesh := by
  rw [mem_enhancedVelocitySpace_iff]
  exact ⟨piStarDof mesh q, piStarDof_conforming mesh q, rfl⟩

/-- Additivity of `piStarDof` for piecewise-`C^1` vector fields. -/
theorem piStarDof_add (mesh : EnhancedMesh n Ω)
    {q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq₁ : IsVectorPiecewiseC1OnMesh mesh q₁) (hq₂ : IsVectorPiecewiseC1OnMesh mesh q₂) :
    piStarDof mesh (q₁ + q₂) = piStarDof mesh q₁ + piStarDof mesh q₂ := by
  ext T i s k
  simp only [piStarDof_apply, Pi.add_apply, PiLp.add_apply]
  have hint : ∀ (q : Vec n → Vec n), IsVectorPiecewiseC1OnMesh mesh q →
      IntegrableOn
        (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
        (((mesh.facePart T i s).sub k).set) volume := fun q hq ↦ by
    let S := (mesh.facePart T i s).sub k
    have hc : ContinuousOn
        (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
        (closedBox S.lo S.hi) :=
      ((hq i).continuousOn_cell T).comp ((continuous_insertCoord i).comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy ↦ by
        rw [mem_closedBox_iff] at hy
        refine ((mesh.cell T).insertCoord_mem_closedSet_iff i _ y).mpr
          ⟨by cases s <;> simp [((mesh.cell T).lt i).le], ?_⟩
        rw [mem_closedBox_iff]
        intro j
        exact ⟨((mesh.facePart T i s).lo_ge k j).trans (hy j).1,
               (hy j).2.trans ((mesh.facePart T i s).hi_le k j)⟩
    have : IsFiniteMeasure (volume.restrict S.set) :=
      ⟨by rw [Measure.restrict_apply_univ, S.volume_set]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBox S.lo S.hi).exists_bound_of_continuousOn hc
    refine Integrable.of_bound
      ((hc.mono (by rw [S.set_def]; exact openBox_subset_closedBox _ _)).aestronglyMeasurable
        S.isOpen_set.measurableSet)
      C ((ae_restrict_mem S.isOpen_set.measurableSet).mono fun y hy ↦ by
        rw [S.set_def] at hy; exact hC y (openBox_subset_closedBox _ _ hy))
  rw [integral_add (hint q₁ hq₁) (hint q₂ hq₂), mul_add]

/-- Scalar homogeneity of `piStarDof`. -/
theorem piStarDof_smul (mesh : EnhancedMesh n Ω) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStarDof mesh (c • q) = c • piStarDof mesh q := by
  ext T i s k
  simp only [piStarDof_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Additivity of `piStar` for piecewise-`C^1` vector fields. -/
theorem piStar_add (mesh : EnhancedMesh n Ω)
    {q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq₁ : IsVectorPiecewiseC1OnMesh mesh q₁) (hq₂ : IsVectorPiecewiseC1OnMesh mesh q₂) :
    piStar mesh (q₁ + q₂) = piStar mesh q₁ + piStar mesh q₂ := by
  rw [piStar_def, piStarDof_add mesh hq₁ hq₂, reconstructVelocity_add]; rfl

/-- Scalar homogeneity of `piStar`. -/
theorem piStar_smul (mesh : EnhancedMesh n Ω) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    piStar mesh (c • q) = c • piStar mesh q := by
  rw [piStar_def, piStarDof_smul mesh c q, reconstructVelocity_smul]; rfl

end ProjectionDef

/-! ### 3. Discrete Divergence Commutativity (∇ · (Π* q - q), w) = 0 -/

section DivergenceCommutativity

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Cellwise divergence conservation of `Π^* q`:
`∫_T (∇ · Π^* q) dx = ∫_T (∇ · q) dx` for every cell `T ∈ T_h`. -/
theorem cell_integral_enhancedDiv_piStar_eq (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) (T : mesh.Elem) :
    ∫ x in ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        (enhancedDiv mesh (piStarDof mesh q)) x =
      ∫ x in ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        strongDiv q x := by
  have hsub : ((mesh.cell T).openSet : Set (Vec n)) ⊆ Ω :=
    SetLike.coe_subset_coe.mpr (mesh.cell_subset T)
  have hlhs_fun : ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      (enhancedDiv mesh (piStarDof mesh q)) x =
      ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        enhancedDivFun mesh (piStarDof mesh q) x :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
      (enhancedDiv_coeFn_ae mesh (piStarDof mesh q)))
  rw [hlhs_fun]
  -- Compute cell integral of `enhancedDivFun mesh (piStarDof mesh q)` via FTC on each coordinate
  have hint_cell : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x) -
        faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) / (mesh.cell T).side i)
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    have := finiteMeasure_cell (mesh.cell T)
    let B : ℝ := ((∑ kPlus : mesh.FaceIdx T i true, |piStarDof mesh q T i true kPlus|) +
      (∑ kMinus : mesh.FaceIdx T i false, |piStarDof mesh q T i false kMinus|)) /
        (mesh.cell T).side i
    have hff_meas : ∀ s : Bool, Measurable
        (fun x : Vec n ↦ faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) := fun s ↦ by
      classical
      conv => arg 1; ext x; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
        Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
          (continuous_dropCoord i)).measurableSet) measurable_const measurable_const
    refine Integrable.of_bound
      (((hff_meas true).sub (hff_meas false)).div_const _).aestronglyMeasurable
      B (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ((mesh.cell T).side_pos i)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_))
      ((mesh.cell T).side_pos i).le
    · classical rw [faceFluxAt_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    · classical rw [faceFluxAt_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  have hdiv_cell : ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      enhancedDivFun mesh (piStarDof mesh q) x =
      ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x) -
          faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) / (mesh.cell T).side i := by
    rw [setIntegral_congr_fun (mesh.cell T).openSet.isOpen.measurableSet
      (fun x hxT ↦ enhancedDivFun_apply_of_mem_cell mesh (piStarDof mesh q) T hxT),
      integral_finsetSum _ fun i _ ↦ hint_cell i]
  have hrhs_cell : ∫ x in ((mesh.cell T).openSet : Set (Vec n)), strongDiv q x =
      ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1) := by
    have hint_qi : ∀ i : Fin (n + 1), IntegrableOn
        (fun x ↦ fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1))
        ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
      have := finiteMeasure_cell (mesh.cell T)
      have hc := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn
        ((hq i).continuousOn_fderiv_cell T)
      obtain ⟨C, hC⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hc
      exact Integrable.of_bound
        ((hc.mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
          (mesh.cell T).openSet.isOpen.measurableSet) C
        ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hx ↦
          hC x ((mesh.cell T).openSet_subset_closedSet hx))
    simp_rw [strongDiv_def]
    exact integral_finsetSum _ fun i _ ↦ hint_qi i
  rw [hdiv_cell, hrhs_cell]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_qi : IntegrableOn (fun x ↦ fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1))
      ((mesh.cell T).openSet : Set (Vec n)) volume := by
    have := finiteMeasure_cell (mesh.cell T)
    have hc := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      ((hq i).continuousOn_fderiv_cell T)
    obtain ⟨C, hC⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hc
    exact Integrable.of_bound
      ((hc.mono (mesh.cell T).openSet_subset_closedSet).aestronglyMeasurable
        (mesh.cell T).openSet.isOpen.measurableSet) C
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hx ↦
        hC x ((mesh.cell T).openSet_subset_closedSet hx))
  rw [setIntegral_rectCell_eq_iterated (mesh.cell T) i (hint_cell i),
    setIntegral_rectCell_eq_iterated (mesh.cell T) i hint_qi]
  have hface_meas : MeasurableSet ((mesh.cell T).faceSet i) := by
    rw [RectCell.faceSet_def]; exact (openBox _ _).isOpen.measurableSet
  -- Evaluate inner interval integrals for each y ∈ faceSet i
  have hlhs_inner : ∀ y ∈ (mesh.cell T).faceSet i,
      (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
        (faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i (insertCoord i t y)) -
          faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i (insertCoord i t y))) /
            (mesh.cell T).side i) =
      faceFluxAt mesh (piStarDof mesh q) T i true y -
        faceFluxAt mesh (piStarDof mesh q) T i false y := fun y _ ↦ by
    simp_rw [dropCoord_insertCoord]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← RectCell.side_def,
      mul_div_cancel₀ _ ((mesh.cell T).side_pos i).ne']
  have hrhs_inner : ∀ y ∈ (mesh.cell T).faceSet i,
      (∫ t in ((mesh.cell T).lo i)..((mesh.cell T).hi i),
        fderiv ℝ (fun z ↦ q z i) (insertCoord i t y) (EuclideanSpace.single i 1)) =
      q (insertCoord i ((mesh.cell T).hi i) y) i -
        q (insertCoord i ((mesh.cell T).lo i) y) i := fun y hy ↦ by
    have hdf_cont := (hq i).continuousOn_fderiv_cell T
    have hq_deriv : ∀ x ∈ (mesh.cell T).closedSet,
        HasFDerivAt (fun z ↦ q z i) (fderiv ℝ (fun z ↦ q z i) x) x :=
      fun x hx ↦ (hq i).hasFDerivAt_cell T hx
    have hmaps : MapsTo (fun t ↦ insertCoord i t y)
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) (mesh.cell T).closedSet := fun t ht ↦
      ((mesh.cell T).insertCoord_mem_closedSet_iff i t y).mpr
        ⟨ht, openBox_subset_closedBox _ _ (RectCell.faceSet_def (mesh.cell T) i ▸ hy)⟩
    have hcont_t : ContinuousOn
        (fun t ↦ fderiv ℝ (fun z ↦ q z i) (insertCoord i t y) (EuclideanSpace.single i 1))
        (Icc ((mesh.cell T).lo i) ((mesh.cell T).hi i)) :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf_cont).comp
        ((continuous_insertCoord i).comp (continuous_id.prodMk continuous_const)).continuousOn
        hmaps
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [uIcc_of_le ((mesh.cell T).lt i).le] at ht
        exact (hq_deriv _ (hmaps ht)).comp_hasDerivAt t (hasDerivAt_insertCoord i y t))
      (hcont_t.intervalIntegrable_of_Icc ((mesh.cell T).lt i).le)
  rw [setIntegral_congr_fun hface_meas hlhs_inner, setIntegral_congr_fun hface_meas hrhs_inner]
  -- Integrate faceFluxAt over faceSet i using facePart
  have hint_face : ∀ s : Bool, IntegrableOn
      (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
      ((mesh.cell T).faceSet i) volume := fun s ↦ by
    have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
      ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
    have hc : ContinuousOn
        (fun y ↦ q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i)
        (closedBox ((mesh.cell T).faceLo i) ((mesh.cell T).faceHi i)) :=
      ((hq i).continuousOn_cell T).comp ((continuous_insertCoord i).comp
        (continuous_const.prodMk continuous_id)).continuousOn fun y hy ↦
        ((mesh.cell T).insertCoord_mem_closedSet_iff i _ y).mpr
          ⟨by cases s <;> simp [((mesh.cell T).lt i).le], hy⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBox _ _).exists_bound_of_continuousOn hc
    refine Integrable.of_bound
      (by rw [RectCell.faceSet_def] at hface_meas ⊢
          exact (hc.mono (openBox_subset_closedBox _ _)).aestronglyMeasurable hface_meas) C
      ((ae_restrict_mem hface_meas).mono fun y hy ↦ by
        rw [RectCell.faceSet_def] at hy; exact hC y (openBox_subset_closedBox _ _ hy))
  have hflux_int : ∀ s : Bool,
      (∫ y in (mesh.cell T).faceSet i, faceFluxAt mesh (piStarDof mesh q) T i s y) =
      ∫ y in (mesh.cell T).faceSet i,
        q (insertCoord i (if s then (mesh.cell T).hi i else (mesh.cell T).lo i) y) i := fun s ↦ by
    have hsplit_face := (mesh.facePart T i s).setIntegral_eq_sum ((mesh.cell T).face_lt i)
      (by rw [← RectCell.faceSet_def]; exact hint_face s)
    rw [← RectCell.faceSet_def] at hsplit_face
    rw [hsplit_face]
    have hsplit_flux :
        (∫ y in (mesh.cell T).faceSet i, faceFluxAt mesh (piStarDof mesh q) T i s y) =
        ∑ k : mesh.FaceIdx T i s,
          ∫ y in ((mesh.facePart T i s).sub k).set,
            faceFluxAt mesh (piStarDof mesh q) T i s y := by
      have hff_int : IntegrableOn (faceFluxAt mesh (piStarDof mesh q) T i s)
          ((mesh.cell T).faceSet i) volume := by
        have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
          ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
        classical
        refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
          conv => arg 1; ext y; rw [faceFluxAt_def]
          exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
            Measurable.ite ((mesh.facePart T i s).sub k).isOpen_set.measurableSet
              measurable_const measurable_const))
          (∑ k : mesh.FaceIdx T i s, |piStarDof mesh q T i s k|) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, faceFluxAt_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      have hsf := (mesh.facePart T i s).setIntegral_eq_sum ((mesh.cell T).face_lt i)
        (by rw [← RectCell.faceSet_def]; exact hff_int)
      rw [← RectCell.faceSet_def] at hsf; exact hsf
    rw [hsplit_flux]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let S := (mesh.facePart T i s).sub k
    have hcongr_k : ∀ y ∈ S.set,
        faceFluxAt mesh (piStarDof mesh q) T i s y = piStarDof mesh q T i s k := fun y hy ↦ by
      classical rw [faceFluxAt_def]; dsimp only [S] at hy; rw [Finset.sum_eq_single k]
      · simp only [hy, ↓reduceIte]
      · intro m _ hne
        simp only [Set.disjoint_left.mp ((mesh.facePart T i s).pairwise_disjoint hne.symm) hy,
          ↓reduceIte]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [setIntegral_congr_fun S.isOpen_set.measurableSet hcongr_k, setIntegral_const, smul_eq_mul,
      S.measureReal_set, piStarDof_apply, ← mul_assoc, mul_inv_cancel₀ S.measure_pos.ne', one_mul]
  have hint_ff_true : IntegrableOn (faceFluxAt mesh (piStarDof mesh q) T i true)
      ((mesh.cell T).faceSet i) volume := by
    have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
      ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
    classical
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
      conv => arg 1; ext y; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i true)) fun k _ ↦
        Measurable.ite ((mesh.facePart T i true).sub k).isOpen_set.measurableSet
          measurable_const measurable_const))
      (∑ k : mesh.FaceIdx T i true, |piStarDof mesh q T i true k|) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, faceFluxAt_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hint_ff_false : IntegrableOn (faceFluxAt mesh (piStarDof mesh q) T i false)
      ((mesh.cell T).faceSet i) volume := by
    have : IsFiniteMeasure (volume.restrict ((mesh.cell T).faceSet i)) :=
      ⟨by simpa using ((mesh.cell T).volume_faceSet_ne_top i).lt_top⟩
    classical
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
      conv => arg 1; ext y; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i false)) fun k _ ↦
        Measurable.ite ((mesh.facePart T i false).sub k).isOpen_set.measurableSet
          measurable_const measurable_const))
      (∑ k : mesh.FaceIdx T i false, |piStarDof mesh q T i false k|) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, faceFluxAt_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have h1 := hflux_int true; have h2 := hflux_int false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have hf1 := hint_face true; have hf2 := hint_face false
  simp only [↓reduceIte, Bool.false_eq_true] at hf1 hf2
  rw [integral_sub hint_ff_true hint_ff_false, integral_sub hf1 hf2, h1, h2]

/-- Discrete divergence commutativity `(∇ · (Π^* q - q), w)_Ω = 0` for all `w ∈ W_h`. -/
theorem inner_enhancedDiv_piStar_sub_div_eq_zero (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪enhancedDiv mesh (piStarDof mesh q) - hq.memLp_strongDiv.toLp (strongDiv q), w⟫_ℝ = 0 := by
  rw [piecewiseConstantSpace_def] at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨T, rfl⟩
    rw [inner_sub_left,
      real_inner_comm (cellIndicator mesh T) (enhancedDiv mesh (piStarDof mesh q)),
      real_inner_comm (cellIndicator mesh T) (hq.memLp_strongDiv.toLp (strongDiv q)),
      cellIndicator_def,
      L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one,
      Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)),
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) hq.memLp_strongDiv.coeFn_toLp),
      cell_integral_enhancedDiv_piStar_eq mesh hq T, sub_self]
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

end DivergenceCommutativity

/-! ### 4. Global L²(Ω) Interpolation Error Estimate for Π* -/

section ProjectionApprox

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

private lemma sum_coord_deriv_sq_le_opNorm_sq_local {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 ≤ ‖L‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ L (EuclideanSpace.single j 1))
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
  have hLv : L v = ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 := by
    have hv_sum : v = ∑ j : Fin m, (L (EuclideanSpace.single j 1)) • EuclideanSpace.single j 1 := by
      simpa [v, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v).symm
    rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, sq]
  have hbound : ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 ≤ ‖L‖ * ‖v‖ :=
    hLv.symm.le.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (L.le_opNorm v)))
  by_cases hv0 : ‖v‖ = 0
  · rw [← hv_sq, hv0, zero_pow two_ne_zero]; exact sq_nonneg _
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hle : ‖v‖ ≤ ‖L‖ := by rw [← hv_sq, sq] at hbound; nlinarith
    rw [← hv_sq]; exact pow_le_pow_left₀ (norm_nonneg v) hle 2

private lemma opNorm_fderiv_sq_le_sum_partial_sq {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ ∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2 := by
  have hop : ‖L‖ ≤ Real.sqrt (∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun x ↦ ?_
    have hx_sum : x = ∑ j : Fin m, (x j) • EuclideanSpace.single j 1 := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x).symm
    have hLx : |L x| ≤
        Real.sqrt (∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2) *
          Real.sqrt (∑ j : Fin m, (x j) ^ 2) := by
      conv_lhs => rw [hx_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      calc |∑ j : Fin m, x j * L (EuclideanSpace.single j 1)|
          ≤ ∑ j : Fin m, |L (EuclideanSpace.single j 1)| * |x j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul, mul_comm])
        _ ≤ Real.sqrt (∑ j : Fin m, |L (EuclideanSpace.single j 1)| ^ 2) *
              Real.sqrt (∑ j : Fin m, |x j| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = Real.sqrt (∑ j : Fin m, (L (EuclideanSpace.single j 1)) ^ 2) *
              Real.sqrt (∑ j : Fin m, (x j) ^ 2) := by simp only [sq_abs]
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using hLx
  exact ((sq_le_sq₀ (norm_nonneg L) (Real.sqrt_nonneg _)).mpr hop).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma side_face_err_sq_le (mesh : EnhancedMesh n Ω)
    {q : Vec n → Vec n} (hq : IsVectorPiecewiseC1OnMesh mesh q)
    (T : mesh.Elem) (i : Fin (n + 1)) (s : Bool) :
    ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2 ≤
      4 * mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
  have := finiteMeasure_cell (mesh.cell T)
  have hq_cont := (hq i).continuousOn_cell T
  have hdf_cont := (hq i).continuousOn_fderiv_cell T
  have hq_deriv : ∀ x ∈ (mesh.cell T).closedSet,
      HasFDerivAt (fun z ↦ q z i) (fderiv ℝ (fun z ↦ q z i) x) x :=
    fun x hx ↦ (hq i).hasFDerivAt_cell T hx
  have hint_err : IntegrableOn
      (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
      ((mesh.cell T).openSet : Set (Vec n)) volume := by
    obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
    let Bf : ℝ := ∑ k : mesh.FaceIdx T i s, |piStarDof mesh q T i s k|
    have hBf_nn : 0 ≤ Bf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hff_meas : Measurable
        (fun x ↦ faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) := by
      classical
      conv => arg 1; ext x; rw [faceFluxAt_def]
      exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
        Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
          (continuous_dropCoord i)).measurableSet) measurable_const measurable_const
    have haesm : AEStronglyMeasurable
        (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
      (continuous_pow 2).comp_aestronglyMeasurable
        (((hq i).memLp.mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))
            le_rfl)).aestronglyMeasurable.sub hff_meas.aestronglyMeasurable)
    refine Integrable.of_bound haesm ((max Cq 0 + Bf) ^ 2)
      ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hxT ↦ ?_)
    have hCq_nn : 0 ≤ Cq :=
      (norm_nonneg _).trans (hCq x ((mesh.cell T).openSet_subset_closedSet hxT))
    rw [Real.norm_eq_abs, abs_pow,
      sq_le_sq₀ (abs_nonneg _) (add_nonneg (le_max_of_le_left hCq_nn) hBf_nn)]
    have hq_le : |q x i| ≤ max Cq 0 :=
      (hCq x ((mesh.cell T).openSet_subset_closedSet hxT)).trans (le_max_left _ _)
    have hf_le : |faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)| ≤ Bf := by
      classical rw [faceFluxAt_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    exact (abs_sub _ _).trans (add_le_add hq_le hf_le)
  rw [setIntegral_rectCell_eq_sum_prismSet (mesh.cell T) i (mesh.facePart T i s) hint_err]
  have hprism_le : ∀ k : mesh.FaceIdx T i s,
      ∫ x in prismSet (mesh.cell T) i ((mesh.facePart T i s).sub k),
        (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2 ≤
      4 * mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in prismSet (mesh.cell T) i ((mesh.facePart T i s).sub k),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := fun k ↦ by
    let S := (mesh.facePart T i s).sub k
    let P := prismSet (mesh.cell T) i S
    let cFace : ℝ := piStarDof mesh q T i s k
    let cPrism : ℝ := (prismMeasure (mesh.cell T) i S)⁻¹ * ∫ z in P, q z i
    have hS_bounds : ∀ j : Fin n,
        (mesh.cell T).faceLo i j ≤ S.lo j ∧ S.hi j ≤ (mesh.cell T).faceHi i j :=
      fun j ↦ ⟨(mesh.facePart T i s).lo_ge k j, (mesh.facePart T i s).hi_le k j⟩
    have hSsub : S.set ⊆ (mesh.cell T).faceSet i := by
      rw [RectCell.faceSet_def]; exact (mesh.facePart T i s).sub_subset k
    have hPsub : P ⊆ ((mesh.cell T).openSet : Set (Vec n)) :=
      prismSet_subset_openSet (mesh.cell T) i S hSsub
    have hPmeas : MeasurableSet P := prismSet_measurableSet (mesh.cell T) i S
    have hcongr_face : ∀ x ∈ P,
        (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2 =
        (q x i - cFace) ^ 2 := fun x hx ↦ by
      have hy : dropCoord i x ∈ S.set := ((mem_prismSet_iff (mesh.cell T) i S).mp hx).2.2
      dsimp only [S] at hy
      have hff : faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x) = cFace := by
        classical rw [faceFluxAt_def]; dsimp only [cFace]; rw [Finset.sum_eq_single k]
        · simp only [hy, ↓reduceIte]
        · intro m _ hne
          simp only [Set.disjoint_left.mp ((mesh.facePart T i s).pairwise_disjoint hne.symm) hy,
            ↓reduceIte]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hff]
    rw [setIntegral_congr_fun hPmeas hcongr_face]
    have hq_P_int : IntegrableOn (fun x ↦ q x i) P volume := by
      obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
      have : IsFiniteMeasure (volume.restrict P) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_prismSet]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound
        ((hq_cont.mono fun x hx ↦
          (mesh.cell T).openSet_subset_closedSet (hPsub hx)).aestronglyMeasurable hPmeas)
        Cq ((ae_restrict_mem hPmeas).mono fun x hx ↦
          hCq x ((mesh.cell T).openSet_subset_closedSet (hPsub hx)))
    have hq_sq_P_int : IntegrableOn (fun x ↦ (q x i - cPrism) ^ 2) P volume := by
      obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
      have : IsFiniteMeasure (volume.restrict P) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_prismSet]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound
        (((hq_cont.sub continuousOn_const).pow 2 |>.mono fun x hx ↦
          (mesh.cell T).openSet_subset_closedSet (hPsub hx)).aestronglyMeasurable hPmeas)
        ((Cq + |cPrism|) ^ 2) ((ae_restrict_mem hPmeas).mono fun x hx ↦ ?_)
      have hCq_nn : 0 ≤ Cq :=
        (norm_nonneg _).trans (hCq x ((mesh.cell T).openSet_subset_closedSet (hPsub hx)))
      rw [Real.norm_eq_abs, abs_pow, sq_le_sq₀ (abs_nonneg _) (add_nonneg hCq_nn (abs_nonneg _))]
      exact (abs_sub _ _).trans (add_le_add
        (hCq x ((mesh.cell T).openSet_subset_closedSet (hPsub hx))) le_rfl)
    have hsplit_sq : ∫ x in P, (q x i - cFace) ^ 2 ≤
        (2 * ∫ x in P, (q x i - cPrism) ^ 2) + 2 * ∫ _ in P, (cPrism - cFace) ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : Vec n ↦ (cPrism - cFace) ^ 2) P volume :=
        integrableOn_const (volume_prismSet_ne_top (mesh.cell T) i S)
      calc ∫ x in P, (q x i - cFace) ^ 2
          ≤ ∫ x in P, (2 * (q x i - cPrism) ^ 2 + 2 * (cPrism - cFace) ^ 2) := by
            refine setIntegral_mono_on
              ((hint_err.mono_set hPsub).congr_fun hcongr_face hPmeas)
              ((hq_sq_P_int.const_mul 2).add (hconst_int.const_mul 2))
              hPmeas fun x _ ↦ ?_
            have hdecomp : q x i - cFace = (q x i - cPrism) + (cPrism - cFace) := by ring
            rw [hdecomp]; nlinarith [sq_nonneg ((q x i - cPrism) - (cPrism - cFace))]
        _ = (2 * ∫ x in P, (q x i - cPrism) ^ 2) + 2 * ∫ _ in P, (cPrism - cFace) ^ 2 := by
            rw [integral_add (hq_sq_P_int.const_mul 2) (hconst_int.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hterm1 : ∫ x in P, (q x i - cPrism) ^ 2 ≤
        mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
          ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
      have hp1 := prism_integral_sub_avg_sq_le (mesh.cell T) i S hS_bounds hq_cont hdf_cont hq_deriv
      have hT_le : (mesh.cell T).meshSize ^ 2 ≤ mesh.meshSize ^ 2 :=
        pow_le_pow_left₀ (mesh.cell T).meshSize_pos.le (mesh.cell_meshSize_le T) 2
      have hnorm_le : ∫ x in P, ‖fderiv ℝ (fun z ↦ q z i) x‖ ^ 2 ≤
          ∑ j : Fin (n + 1),
            ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
        have hint_j : ∀ j : Fin (n + 1), IntegrableOn
            (fun x ↦ (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2) P volume :=
          fun j ↦ ((hq.integrableOn_partial_sq i j).mono_set
            (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))).mono_set hPsub
        have hint_op : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun z ↦ q z i) x‖ ^ 2) P volume := by
          have : IsFiniteMeasure (volume.restrict P) :=
            ⟨by rw [Measure.restrict_apply_univ, volume_prismSet]; exact ENNReal.ofReal_lt_top⟩
          obtain ⟨Cd, hCd⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn
            (hdf_cont.norm.pow 2)
          refine Integrable.of_bound
            ((hdf_cont.norm.pow 2 |>.mono fun x hx ↦
              (mesh.cell T).openSet_subset_closedSet (hPsub hx)).aestronglyMeasurable hPmeas)
            Cd ((ae_restrict_mem hPmeas).mono fun x hx ↦
              hCd x ((mesh.cell T).openSet_subset_closedSet (hPsub hx)))
        rw [← integral_finsetSum _ fun j _ ↦ hint_j j]
        exact setIntegral_mono_on hint_op (integrable_finsetSum _ fun j _ ↦ hint_j j)
          hPmeas fun x _ ↦ opNorm_fderiv_sq_le_sum_partial_sq _
      calc ∫ x in P, (q x i - cPrism) ^ 2
          ≤ (mesh.cell T).meshSize ^ 2 * ∫ x in P, ‖fderiv ℝ (fun z ↦ q z i) x‖ ^ 2 := hp1
        _ ≤ mesh.meshSize ^ 2 * ∫ x in P, ‖fderiv ℝ (fun z ↦ q z i) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hT_le (integral_nonneg fun _ ↦ sq_nonneg _)
        _ ≤ mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
              ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _)
    have hterm2 : ∫ _ in P, (cPrism - cFace) ^ 2 ≤
        mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
          ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_prismSet, prismMeasure_def]
      have hsq_symm : (cPrism - cFace) ^ 2 = (cFace - cPrism) ^ 2 := by ring
      rw [hsq_symm]
      have hface_est : ((mesh.cell T).side i * S.measure) * (cFace - cPrism) ^ 2 ≤
          ((mesh.cell T).side i) ^ 2 *
            ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)) ^ 2 := by
        dsimp only [cFace, cPrism, S]
        rw [prismMeasure_def]
        cases s
        · simp only [piStarDof_apply, Bool.false_eq_true, ↓reduceIte]
          exact prism_faceAvg_sub_cellAvg_sq_le_lo (mesh.cell T) i S hS_bounds
            hq_cont hdf_cont hq_deriv
        · simp only [piStarDof_apply, ↓reduceIte]
          exact prism_faceAvg_sub_cellAvg_sq_le_hi (mesh.cell T) i S hS_bounds
            hq_cont hdf_cont hq_deriv
      have hside_le : ((mesh.cell T).side i) ^ 2 ≤ mesh.meshSize ^ 2 :=
        pow_le_pow_left₀ ((mesh.cell T).side_pos i).le
          (((mesh.cell T).side_le_meshSize i).trans (mesh.cell_meshSize_le T)) 2
      have hsingle : ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single i 1)) ^ 2 ≤
          ∑ j : Fin (n + 1),
            ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ ∫ x in P, (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hface_est.trans ((mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hside_le
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
    linarith
  refine (Finset.sum_le_sum fun k _ ↦ hprism_le k).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (setIntegral_rectCell_eq_sum_prismSet (mesh.cell T) i (mesh.facePart T i s)
    ((hq.integrableOn_partial_sq i j).mono_set
      (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)))).symm

private lemma cell_piStar_err_sq_le (mesh : EnhancedMesh n Ω)
    {q : Vec n → Vec n} (hq : IsVectorPiecewiseC1OnMesh mesh q) (T : mesh.Elem) :
    ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2 ≤
      16 * mesh.meshSize ^ 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
  have := finiteMeasure_cell (mesh.cell T)
  have hint_comp : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2)
      ((mesh.cell T).openSet : Set (Vec n)) volume := fun i ↦ by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      ((memLp_restrict_cell_coord hq T i).sub
        (memLp_reconstructVelocity_cell_coord mesh (piStarDof mesh q) T i)).norm.integrable_sq
  have hnorm_sum : ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
      ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2 =
      ∑ i : Fin (n + 1), ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_comp i]
    refine setIntegral_congr_fun (mesh.cell T).openSet.isOpen.measurableSet fun x _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum]
  have hcomp_bound : ∀ i : Fin (n + 1),
      ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2 ≤
      16 * mesh.meshSize ^ 2 * ∑ j : Fin (n + 1),
        ∫ x in ((mesh.cell T).openSet : Set (Vec n)),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := fun i ↦ by
    have hint_side : ∀ s : Bool, IntegrableOn
        (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
        ((mesh.cell T).openSet : Set (Vec n)) volume := fun s ↦ by
      have hq_cont := (hq i).continuousOn_cell T
      obtain ⟨Cq, hCq⟩ := (mesh.cell T).isCompact_closedSet.exists_bound_of_continuousOn hq_cont
      let Bf : ℝ := ∑ k : mesh.FaceIdx T i s, |piStarDof mesh q T i s k|
      have hBf_nn : 0 ≤ Bf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hff_meas : Measurable
          (fun x ↦ faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) := by
        classical
        conv => arg 1; ext x; rw [faceFluxAt_def]
        exact Finset.measurable_sum (Finset.univ : Finset (mesh.FaceIdx T i s)) fun k _ ↦
          Measurable.ite ((((mesh.facePart T i s).sub k).isOpen_set.preimage
            (continuous_dropCoord i)).measurableSet) measurable_const measurable_const
      have haesm : AEStronglyMeasurable
          (fun x ↦ (q x i - faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)) ^ 2)
          (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
        (continuous_pow 2).comp_aestronglyMeasurable
          (((hq i).memLp.mono_measure
            (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))
              le_rfl)).aestronglyMeasurable.sub hff_meas.aestronglyMeasurable)
      refine Integrable.of_bound haesm ((max Cq 0 + Bf) ^ 2)
        ((ae_restrict_mem (mesh.cell T).openSet.isOpen.measurableSet).mono fun x hxT ↦ ?_)
      have hCq_nn : 0 ≤ Cq :=
        (norm_nonneg _).trans (hCq x ((mesh.cell T).openSet_subset_closedSet hxT))
      rw [Real.norm_eq_abs, abs_pow,
        sq_le_sq₀ (abs_nonneg _) (add_nonneg (le_max_of_le_left hCq_nn) hBf_nn)]
      have hq_le : |q x i| ≤ max Cq 0 :=
        (hCq x ((mesh.cell T).openSet_subset_closedSet hxT)).trans (le_max_left _ _)
      have hf_le : |faceFluxAt mesh (piStarDof mesh q) T i s (dropCoord i x)| ≤ Bf := by
        classical rw [faceFluxAt_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      exact (abs_sub _ _).trans (add_le_add hq_le hf_le)
    have hpt : ∀ x ∈ ((mesh.cell T).openSet : Set (Vec n)),
        (q x i - reconstructVelocityFun mesh (piStarDof mesh q) x i) ^ 2 ≤
          2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) ^ 2 +
          2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)) ^ 2 := by
      intro x hxT
      rw [reconstructVelocityFun_apply_of_mem_cell mesh (piStarDof mesh q) T i hxT]
      have hh := (mesh.cell T).side_pos i
      have hxb := (mesh.cell T).mem_openSet_iff.mp hxT i
      let w0 : ℝ := ((mesh.cell T).hi i - x i) / (mesh.cell T).side i
      let w1 : ℝ := (x i - (mesh.cell T).lo i) / (mesh.cell T).side i
      have hw0_pos : 0 < w0 := div_pos (sub_pos.mpr hxb.2) hh
      have hw1_pos : 0 < w1 := div_pos (sub_pos.mpr hxb.1) hh
      have hw_sum : w0 + w1 = 1 := by
        dsimp only [w0, w1]; rw [RectCell.side_def]
        field_simp [(sub_pos.mpr ((mesh.cell T).lt i)).ne']
        ring
      have _hw0_le : w0 ≤ 1 := by linarith
      have _hw1_le : w1 ≤ 1 := by linarith
      set d0 : ℝ := q x i - faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)
      set d1 : ℝ := q x i - faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)
      have hid : q x i - (w0 * faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x) +
          w1 * faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)) =
          w0 * d0 + w1 * d1 := by
        dsimp only [d0, d1]
        calc q x i - (w0 * _ + w1 * _)
            = (w0 + w1) * q x i - (w0 * _ + w1 * _) := by rw [hw_sum, one_mul]
          _ = w0 * (q x i - _) + w1 * (q x i - _) := by ring
      rw [hid]
      have h1 : (w0 * d0 + w1 * d1) ^ 2 ≤ 2 * (w0 * d0) ^ 2 + 2 * (w1 * d1) ^ 2 := by
        nlinarith [sq_nonneg (w0 * d0 - w1 * d1)]
      have h2 : (w0 * d0) ^ 2 ≤ d0 ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      have h3 : (w1 * d1) ^ 2 ≤ d1 ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      linarith
    have hint_rhs : IntegrableOn
        (fun x ↦ 2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i false (dropCoord i x)) ^ 2 +
          2 * (q x i - faceFluxAt mesh (piStarDof mesh q) T i true (dropCoord i x)) ^ 2)
        ((mesh.cell T).openSet : Set (Vec n)) volume :=
      ((hint_side false).const_mul 2).add ((hint_side true).const_mul 2)
    have hint_bound := setIntegral_mono_on (hint_comp i) hint_rhs
      (mesh.cell T).openSet.isOpen.measurableSet hpt
    rw [integral_add ((hint_side false).const_mul 2) ((hint_side true).const_mul 2),
      integral_const_mul, integral_const_mul] at hint_bound
    have hs0 := side_face_err_sq_le mesh hq T i false
    have hs1 := side_face_err_sq_le mesh hq T i true
    linarith
  exact (Finset.sum_le_sum fun i _ ↦ hcomp_bound i).trans_eq (Finset.mul_sum _ _ _).symm
where
  memLp_restrict_cell_coord {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
      {q : Vec n → Vec n} (hq : IsVectorPiecewiseC1OnMesh mesh q) (T : mesh.Elem)
      (i : Fin (n + 1)) :
      MemLp (fun x ↦ q x i) 2 (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
    (hq i).memLp.mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) le_rfl)
  memLp_reconstructVelocity_cell_coord {n : ℕ} {Ω : Opens (Vec n)} (mesh : EnhancedMesh n Ω)
      (α : FluxDof mesh) (T : mesh.Elem) (i : Fin (n + 1)) :
      MemLp (fun x ↦ reconstructVelocityFun mesh α x i) 2
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) := by
    have hrec : MemLp (reconstructVelocityFun mesh α) 2
        (volume.restrict ((mesh.cell T).openSet : Set (Vec n))) :=
      (memLp_reconstructVelocityFun mesh α).mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (mesh.cell_subset T)) le_rfl)
    exact hrec.norm.mono'
      (((ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (n + 1) ↦ ℝ)).toContinuousLinearMap).continuous.comp_aestronglyMeasurable
        hrec.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (reconstructVelocityFun mesh α x) i)

/-- Global squared `L^2(Ω; ℝ^{n+1})` interpolation error bound for `Π^*`:
`‖q - Π^* q‖_{L^2(Ω)}^2 ≤ 16 h^2 ∑_{i, j} ∫_Ω (∂_j q_i)^2`. -/
theorem piStar_sub_norm_sq_le (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    ‖hq.memLp.toLp q - piStar mesh q‖ ^ 2 ≤
      16 * mesh.meshSize ^ 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2 := by
  let qLp := hq.memLp.toLp q
  have hnorm : ‖qLp - piStar mesh q‖ ^ 2 =
      ∫ x in (Ω : Set (Vec n)),
        ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub qLp (piStar mesh q), hq.memLp.coeFn_toLp,
      reconstructVelocity_coeFn_ae mesh (piStarDof mesh q)] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, piStar_def, hx3, real_inner_self_eq_norm_sq]
  have hint_err : IntegrableOn
      (fun x ↦ ‖q x - reconstructVelocityFun mesh (piStarDof mesh q) x‖ ^ 2)
      (Ω : Set (Vec n)) volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) (qLp - piStar mesh q) (qLp - piStar mesh q)).congr ?_
    filter_upwards [Lp.coeFn_sub qLp (piStar mesh q), hq.memLp.coeFn_toLp,
      reconstructVelocity_coeFn_ae mesh (piStarDof mesh q)] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, piStar_def, hx3, real_inner_self_eq_norm_sq]
  rw [hnorm, mesh.setIntegral_eq_sum_cells hint_err]
  refine (Finset.sum_le_sum fun T _ ↦ cell_piStar_err_sq_le mesh hq T).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mesh.setIntegral_eq_sum_cells (hq.integrableOn_partial_sq i j)).symm

/-- Global `L^2(Ω; ℝ^{n+1})` interpolation error bound for `Π^*`:
`‖q - Π^* q‖_{L^2(Ω)} ≤ 4 h (∑_{i, j} ∫_Ω (∂_j q_i)^2)^{1/2}`. -/
theorem piStar_sub_norm_le (mesh : EnhancedMesh n Ω)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : IsVectorPiecewiseC1OnMesh mesh q) :
    ‖hq.memLp.toLp q - piStar mesh q‖ ≤
      4 * mesh.meshSize * Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (fderiv ℝ (fun z ↦ q z i) x (EuclideanSpace.single j 1)) ^ 2) := by
  have h16 : (16 : ℝ) * mesh.meshSize ^ 2 = (4 * mesh.meshSize) ^ 2 := by ring
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (by norm_num) mesh.meshSize_pos.le),
    ← Real.sqrt_mul (sq_nonneg _), ← h16]
  exact Real.sqrt_le_sqrt (piStar_sub_norm_sq_le mesh hq)

end ProjectionApprox

end PaperLib.FiniteElement
