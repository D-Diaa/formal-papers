module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import PaperLib.Geometry.MeanCurvatureBernstein.Jorgens

import PaperLib.Geometry.MeanCurvatureBernstein.ConstantMeanCurvature

/-!
# Classical Bernstein Minimal Surface Theorem on `ℝ²` and Cylindrical Lifting

Nitsche's unit-determinant curl-free minimal-graph metric on `ℝ²`, Bernstein's 1915 minimal surface
theorem at sharp `C²` regularity, orthogonal-frame tilted minimal graphs and Heinz–Chern entire
constant-mean-curvature rigidity in `ℝ³`, low-dimensional base cases (`n = 0, 1`), and cylindrical
minimal-graph lifting (`m ≤ n`) (`namespace TauCeti`).

Following Nitsche (1957), any `u ∈ C²(ℝ²)` defines a `C¹` positive-definite unit-determinant planar
field `(a_u, b_u, c_u) = W⁻¹ (1 + p², p q, 1 + q²)` whose curl defects equal `-q H_u` and `-p H_u`.
When `H_u ≡ 0`, the Lewy–Heinz–Nitsche constancy theorem
(`TauCeti.IsCurlFreeUnitDetMetric.eq_origin`) forces `(a_u, b_u, c_u)`, hence `W` and `∇ u`, to be
constant on connected `ℝ²`, proving that `u` is globally affine.

## Main declarations
- `TauCeti.nitscheMetricA`, `TauCeti.nitscheMetricB`, `TauCeti.nitscheMetricC`,
  `TauCeti.nitscheMetricA_pos`, `TauCeti.nitscheMetricA_mul_c_sub_sq_b`,
  `TauCeti.nitscheMetricA_add_c`, `TauCeti.contDiff_nitscheMetricA`,
  `TauCeti.contDiff_nitscheMetricB`, `TauCeti.contDiff_nitscheMetricC`,
  `TauCeti.fderiv_nitscheMetricA_sub_fderiv_nitscheMetricB`,
  `TauCeti.fderiv_nitscheMetricC_sub_fderiv_nitscheMetricB`,
  `TauCeti.isCurlFreeUnitDetMetric_nitsche`.
- `TauCeti.isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two`,
  `TauCeti.bernstein_minimal_graph_tfae_fin_two`,
  `TauCeti.graphMeanCurvature_eq_zero_iff_isAffineGraphFun_fin_two`,
  `TauCeti.isMinimalAt_graphImmersion_iff_isAffineGraphFun_fin_two`,
  `TauCeti.range_graphImmersion_eq_affineHyperplane_of_graphMeanCurvature_eq_zero_fin_two`.
- `TauCeti.isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_fin_two`,
  `TauCeti.tiltedGraphUpwardNormal_eq_origin_of_isMinimalAt_fin_two`,
  `TauCeti.range_tiltedGraphImmersion_eq_affineHyperplane_of_isMinimalAt_fin_two`,
  `TauCeti.exists_plane_range_tiltedGraphImmersion_of_isMinimalAt_fin_two`,
  `TauCeti.isAffineGraphFun_of_graphMeanCurvature_eq_const_fin_two`,
  `TauCeti.eq_zero_and_isAffineGraphFun_of_graphMeanCurvature_eq_const_fin_two`.
- `TauCeti.isAffineGraphFun_fin_zero`,
  `TauCeti.isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_one`,
  `TauCeti.cylindricalCoordProj`, `TauCeti.cylindricalGraphLift`,
  `TauCeti.contDiff_cylindricalGraphLift`, `TauCeti.gradient_cylindricalGraphLift`,
  `TauCeti.graphAreaElement_cylindricalGraphLift`,
  `TauCeti.graphMeanCurvature_cylindricalGraphLift`,
  `TauCeti.isAffineGraphFun_cylindricalGraphLift_iff`.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti
/-! ### Part 1: Nitsche's unit-determinant minimal-graph field -/

section NitscheMetric

section NitscheDefs
variable (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))

/-- First diagonal entry `a_u(x) = (1 + (∂₀ u(x))²) / v_u(x)` of Nitsche's unit-determinant
minimal-graph metric field on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nitscheMetricA : ℝ := (1 + (∇ u x 0) ^ 2) / graphAreaElement u x

/-- Unfolding identity for `TauCeti.nitscheMetricA` as a function of `x : ℝ²`. -/
theorem nitscheMetricA_def :
    nitscheMetricA u = fun x ↦ (1 + (∇ u x 0) ^ 2) / graphAreaElement u x := by rfl

/-- Pointwise evaluation formula for `TauCeti.nitscheMetricA`. -/
@[simp, grind =] theorem nitscheMetricA_apply :
    nitscheMetricA u x = (1 + (∇ u x 0) ^ 2) / graphAreaElement u x := by rfl

/-- Off-diagonal entry `b_u(x) = (∂₀ u(x) ∂₁ u(x)) / v_u(x)` of Nitsche's unit-determinant
minimal-graph metric field on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nitscheMetricB : ℝ := (∇ u x 0 * ∇ u x 1) / graphAreaElement u x

/-- Unfolding identity for `TauCeti.nitscheMetricB` as a function of `x : ℝ²`. -/
theorem nitscheMetricB_def :
    nitscheMetricB u = fun x ↦ (∇ u x 0 * ∇ u x 1) / graphAreaElement u x := by rfl

/-- Pointwise evaluation formula for `TauCeti.nitscheMetricB`. -/
@[simp, grind =] theorem nitscheMetricB_apply :
    nitscheMetricB u x = (∇ u x 0 * ∇ u x 1) / graphAreaElement u x := by rfl

/-- Second diagonal entry `c_u(x) = (1 + (∂₁ u(x))²) / v_u(x)` of Nitsche's unit-determinant
minimal-graph metric field on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nitscheMetricC : ℝ := (1 + (∇ u x 1) ^ 2) / graphAreaElement u x

/-- Unfolding identity for `TauCeti.nitscheMetricC` as a function of `x : ℝ²`. -/
theorem nitscheMetricC_def :
    nitscheMetricC u = fun x ↦ (1 + (∇ u x 1) ^ 2) / graphAreaElement u x := by rfl

/-- Pointwise evaluation formula for `TauCeti.nitscheMetricC`. -/
@[simp, grind =] theorem nitscheMetricC_apply :
    nitscheMetricC u x = (1 + (∇ u x 1) ^ 2) / graphAreaElement u x := by rfl

private theorem sq_graphAreaElement_fin_two :
    graphAreaElement u x ^ 2 = 1 + (∇ u x 0) ^ 2 + (∇ u x 1) ^ 2 := by
  rw [sq_graphAreaElement, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

/-- Strict positivity `0 < a_u(x)` of Nitsche's first metric coefficient. -/
theorem nitscheMetricA_pos : 0 < nitscheMetricA u x :=
  div_pos (by positivity) (graphAreaElement_pos u x)

/-- Unit-determinant identity `a_u(x) c_u(x) - b_u(x)² = 1` of Nitsche's planar metric field. -/
theorem nitscheMetricA_mul_c_sub_sq_b :
    nitscheMetricA u x * nitscheMetricC u x - nitscheMetricB u x ^ 2 = 1 := by
  have hW := graphAreaElement_ne_zero u x
  have hW2 := sq_graphAreaElement_fin_two u x
  rw [nitscheMetricA_apply, nitscheMetricB_apply, nitscheMetricC_apply]
  field_simp [hW]; linear_combination -hW2

/-- Trace identity `a_u(x) + c_u(x) = v_u(x) + v_u(x)⁻¹` of Nitsche's planar metric field. -/
theorem nitscheMetricA_add_c :
    nitscheMetricA u x + nitscheMetricC u x = graphAreaElement u x + (graphAreaElement u x)⁻¹ := by
  have hW := graphAreaElement_ne_zero u x
  have hW2 := sq_graphAreaElement_fin_two u x
  rw [nitscheMetricA_apply, nitscheMetricC_apply]
  field_simp [hW]; linear_combination -hW2
end NitscheDefs

private theorem contDiffAt_gradient_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y ↦ (∇ u y) i) x := by
  rw [funext fun y ↦ gradient_euclidean_apply u y i]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x
    (hu.fderiv_right (m := 1) le_rfl)

private theorem contDiffAt_graphAreaElement {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (graphAreaElement u) x := by
  have hnorm : ContDiffAt ℝ 1 (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x := by
    rw [show (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ j : Fin n, ((∇ u y) j) ^ 2 from
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]]
    exact contDiffAt_const.add (ContDiffAt.sum fun j _ ↦ (contDiffAt_gradient_apply hu j).pow 2)
  rw [graphAreaElement_def]; exact hnorm.sqrt (by positivity)

private theorem contDiffAt_gradient_div_graphAreaElement {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y ↦ (∇ u y) i / graphAreaElement u y) x :=
  (contDiffAt_gradient_apply hu i).div (contDiffAt_graphAreaElement hu)
    (graphAreaElement_ne_zero u x)

/-- `C¹` regularity of `TauCeti.nitscheMetricA u` for `C²` height functions `u : ℝ² → ℝ`. -/
theorem contDiff_nitscheMetricA {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (nitscheMetricA u) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    rw [nitscheMetricA_def]
    exact (contDiffAt_const.add ((contDiffAt_gradient_apply hu.contDiffAt 0).pow 2)).div
      (contDiffAt_graphAreaElement hu.contDiffAt) (graphAreaElement_ne_zero u x)

/-- `C¹` regularity of `TauCeti.nitscheMetricB u` for `C²` height functions `u : ℝ² → ℝ`. -/
theorem contDiff_nitscheMetricB {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (nitscheMetricB u) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    rw [nitscheMetricB_def]
    exact ((contDiffAt_gradient_apply hu.contDiffAt 0).mul
      (contDiffAt_gradient_apply hu.contDiffAt 1)).div
      (contDiffAt_graphAreaElement hu.contDiffAt) (graphAreaElement_ne_zero u x)

/-- `C¹` regularity of `TauCeti.nitscheMetricC u` for `C²` height functions `u : ℝ² → ℝ`. -/
theorem contDiff_nitscheMetricC {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (nitscheMetricC u) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    rw [nitscheMetricC_def]
    exact (contDiffAt_const.add ((contDiffAt_gradient_apply hu.contDiffAt 1).pow 2)).div
      (contDiffAt_graphAreaElement hu.contDiffAt) (graphAreaElement_ne_zero u x)

private theorem hasFDerivAt_graphAreaElement_fin_two {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (graphAreaElement u)
      ((graphAreaElement u x)⁻¹ •
        ((∇ u x 0) • (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single 0 1) +
         (∇ u x 1) • (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single 1 1))) x := by
  let L (j : Fin 2) := (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)
  have hgrad (j : Fin 2) : HasFDerivAt (fun y ↦ ∇ u y j) (L j) x := by
    rw [funext fun y ↦ gradient_euclidean_apply u y j]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hsq (j : Fin 2) : HasFDerivAt (fun y ↦ (∇ u y j) ^ 2) ((2 * ∇ u x j) • L j) x := by
    simpa [sq, two_mul, add_smul] using (hgrad j).fun_mul (hgrad j)
  have hnorm : HasFDerivAt (fun y ↦ 1 + ‖∇ u y‖ ^ 2)
      ((2 * ∇ u x 0) • L 0 + (2 * ∇ u x 1) • L 1) x := by
    rw [show (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ((∇ u y 0) ^ 2 + (∇ u y 1) ^ 2) from
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]]
    exact ((hasFDerivAt_const (1 : ℝ) x).fun_add ((hsq 0).fun_add (hsq 1))).congr_fderiv
      (zero_add _)
  have hW_ne := graphAreaElement_ne_zero u x
  rw [graphAreaElement_def]
  refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt x hnorm).congr_fderiv ?_
  ext v; simp only [L, smul_apply, add_apply, smul_eq_mul, ← graphAreaElement_apply]
  field_simp [hW_ne]

private theorem nitsche_curl_defect_aux {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) {i j : Fin 2} (hij : i ≠ j) :
    fderiv ℝ (fun y ↦ (1 + (∇ u y i) ^ 2) / graphAreaElement u y) x (EuclideanSpace.single j 1) -
        fderiv ℝ (nitscheMetricB u) x (EuclideanSpace.single i 1) =
      -(∇ u x j) * graphMeanCurvature u x := by
  let F (k : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∇ u y k / graphAreaElement u y
  have hgj : HasFDerivAt (fun y ↦ ∇ u y j)
      ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply u y j]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hF (k : Fin 2) : HasFDerivAt (F k) (fderiv ℝ (F k) x) x :=
    ((contDiffAt_gradient_div_graphAreaElement hu k).differentiableAt one_ne_zero).hasFDerivAt
  have hdiag_eq : (fun y ↦ (1 + (∇ u y i) ^ 2) / graphAreaElement u y) =
      fun y ↦ graphAreaElement u y - ∇ u y j * F j y := by
    funext y; have hW := graphAreaElement_ne_zero u y; have hW2 := sq_graphAreaElement_fin_two u y
    dsimp only [F]; field_simp [hW]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢ <;>
      first | exact absurd rfl hij | linear_combination -hW2
  have hb_eq : nitscheMetricB u = fun y ↦ ∇ u y j * F i y := by
    funext y; rw [nitscheMetricB_apply]; dsimp only [F]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢ <;>
      first | exact absurd rfl hij | ring
  have hdiag := hdiag_eq ▸ (hasFDerivAt_graphAreaElement_fin_two hu).fun_sub (hgj.fun_mul (hF j))
  have hb := hb_eq ▸ hgj.fun_mul (hF i)
  have hH : graphMeanCurvature u x =
      fderiv ℝ (F i) x (EuclideanSpace.single i 1) +
        fderiv ℝ (F j) x (EuclideanSpace.single j 1) := by
    rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl | exact add_comm _ _
  have hsymm : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    (hu.isSymmSndFDerivAt (by simp)).eq _ _
  rw [hdiag.fderiv, hb.fderiv, hH]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, F, hsymm] at hij ⊢ <;>
    first | exact absurd rfl hij | ring

/-- **First Nitsche curl–mean-curvature identity**:
`∂₁ a_u(x) - ∂₀ b_u(x) = -∂₁ u(x) H_u(x)`. -/
theorem fderiv_nitscheMetricA_sub_fderiv_nitscheMetricB {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (nitscheMetricA u) x (EuclideanSpace.single 1 1) -
        fderiv ℝ (nitscheMetricB u) x (EuclideanSpace.single 0 1) =
      -(∇ u x 1) * graphMeanCurvature u x :=
  nitsche_curl_defect_aux hu (by decide : (0 : Fin 2) ≠ 1)

/-- **Second Nitsche curl–mean-curvature identity**:
`∂₀ c_u(x) - ∂₁ b_u(x) = -∂₀ u(x) H_u(x)`. -/
theorem fderiv_nitscheMetricC_sub_fderiv_nitscheMetricB {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (nitscheMetricC u) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (nitscheMetricB u) x (EuclideanSpace.single 1 1) =
      -(∇ u x 0) * graphMeanCurvature u x :=
  nitsche_curl_defect_aux hu (by decide : (1 : Fin 2) ≠ 0)

/-- For every entire `C²` minimal graph `u : ℝ² → ℝ` (`H_u ≡ 0`), Nitsche's triple
`(nitscheMetricA u, nitscheMetricB u, nitscheMetricC u)` is a `C¹` curl-free unit-determinant
positive-definite planar metric (`TauCeti.IsCurlFreeUnitDetMetric`). -/
theorem isCurlFreeUnitDetMetric_nitsche {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hH : ∀ x, graphMeanCurvature u x = 0) :
    IsCurlFreeUnitDetMetric (nitscheMetricA u) (nitscheMetricB u) (nitscheMetricC u) := by
  rw [isCurlFreeUnitDetMetric_iff]
  refine ⟨contDiff_nitscheMetricA hu, contDiff_nitscheMetricB hu, contDiff_nitscheMetricC hu,
    nitscheMetricA_pos u, nitscheMetricA_mul_c_sub_sq_b u, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hsub := fderiv_nitscheMetricA_sub_fderiv_nitscheMetricB (x := x) hu.contDiffAt
    rw [hH x, mul_zero] at hsub; exact sub_eq_zero.mp hsub
  · have hsub := fderiv_nitscheMetricC_sub_fderiv_nitscheMetricB (x := x) hu.contDiffAt
    rw [hH x, mul_zero] at hsub; exact (sub_eq_zero.mp hsub).symm
end NitscheMetric

/-! ### Part 2: Classical Bernstein's Minimal Surface Theorem on `ℝ²` -/

section ClassicalBernsteinR2
private theorem eq_origin_of_continuous_sq_eq {E : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] [Zero E] {f : E → ℝ} (hf : Continuous f)
    (hsq : ∀ x : E, f x ^ 2 = f 0 ^ 2) (x : E) : f x = f 0 := by
  by_cases h0 : f 0 = 0
  · exact (sq_eq_zero_iff.mp (by simpa [h0] using hsq x)).trans h0.symm
  · have hclosed : IsClosed {y : E | f y = f 0} := isClosed_eq hf continuous_const
    have hcompl : ({y : E | f y = f 0} : Set E)ᶜ = {y : E | f y = -(f 0)} := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq y) with h1 | h2
      · exact ⟨fun h ↦ absurd h1 h, fun h ↦ absurd (by linarith : f 0 = 0) h0⟩
      · exact ⟨fun _ ↦ h2, fun _ h ↦ h0 (by linarith)⟩
    have hopen : IsOpen {y : E | f y = f 0} :=
      isClosed_compl_iff.mp (hcompl ▸ isClosed_eq hf continuous_const)
    have huniv : ({y : E | f y = f 0} : Set E) = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, rfl⟩
    have hx : x ∈ ({y : E | f y = f 0} : Set E) := huniv ▸ Set.mem_univ x
    exact hx

private theorem inner_graphUpwardNormal_origin_graphImmersion {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪graphUpwardNormal u 0, graphImmersion u x⟫_ℝ =
      (graphAreaElement u 0)⁻¹ * (u x - ⟪∇ u 0, x⟫_ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, graphUpwardNormal_castSucc, graphUpwardNormal_last,
    graphImmersion_castSucc, graphImmersion_last]
  rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, mul_comm (u x)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

variable {u : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **Classical Bernstein Minimal Surface Theorem on `ℝ²` (1915).** Every entire `C²` height
function `u : EuclideanSpace ℝ (Fin 2) → ℝ` with identically vanishing scalar mean curvature is
globally affine. -/
theorem isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two (hu : ContDiff ℝ 2 u)
    (hH : ∀ x, graphMeanCurvature u x = 0) : IsAffineGraphFun u := by
  have hmetric := isCurlFreeUnitDetMetric_nitsche hu hH
  have hW_eq (x : EuclideanSpace ℝ (Fin 2)) : graphAreaElement u x = graphAreaElement u 0 := by
    obtain ⟨ha, _, hc⟩ := hmetric.eq_origin x
    have hsum : graphAreaElement u x + (graphAreaElement u x)⁻¹ =
        graphAreaElement u 0 + (graphAreaElement u 0)⁻¹ := by
      rw [← nitscheMetricA_add_c u x, ← nitscheMetricA_add_c u 0, ha, hc]
    have hWx := graphAreaElement_ne_zero u x; have hW0 := graphAreaElement_ne_zero u 0
    have hmul : (graphAreaElement u x - graphAreaElement u 0) *
        (graphAreaElement u x * graphAreaElement u 0 - 1) = 0 := by
      field_simp [hWx, hW0] at hsum; linear_combination hsum
    rcases mul_eq_zero.mp hmul with hsub | hprod
    · linarith
    · nlinarith [one_le_graphAreaElement u x, one_le_graphAreaElement u 0]
  have hsq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : (∇ u x i) ^ 2 = (∇ u 0 i) ^ 2 := by
    obtain ⟨ha, _, hc⟩ := hmetric.eq_origin x; have hW0 := graphAreaElement_ne_zero u 0
    fin_cases i
    · rw [nitscheMetricA_apply, nitscheMetricA_apply, hW_eq x, div_left_inj₀ hW0] at ha
      simp only [Fin.zero_eta]; linarith
    · rw [nitscheMetricC_apply, nitscheMetricC_apply, hW_eq x, div_left_inj₀ hW0] at hc
      simp only [Fin.mk_one]; linarith
  have hgrad_cont (i : Fin 2) : Continuous (fun x ↦ ∇ u x i) :=
    continuous_iff_continuousAt.mpr fun x ↦ (contDiffAt_gradient_apply hu.contDiffAt i).continuousAt
  refine (isAffineGraphFun_iff_gradient_eq_origin (hu.differentiable (by norm_num))).mpr fun x ↦ ?_
  ext i; exact eq_origin_of_continuous_sq_eq (hgrad_cont i) (hsq i) x

/-- Five-way `List.TFAE` equivalence for `C²` height functions on `ℝ²` uniting minimality,
vanishing graphical mean curvature, the non-divergence minimal surface PDE, global affineness,
and affine-plane graphical image. -/
theorem bernstein_minimal_graph_tfae_fin_two (hu : ContDiff ℝ 2 u) :
    List.TFAE [
      ∀ x, IsMinimalAt (graphImmersion u) x,
      ∀ x, graphMeanCurvature u x = 0,
      ∀ x, PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) 0 0 u x = 0,
      IsAffineGraphFun u,
      Set.range (graphImmersion u) =
        affineHyperplane (graphUpwardNormal u 0)
          ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ] := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  tfae_have 1 ↔ 2 := forall_congr' fun x ↦ isMinimalAt_graphImmersion_iff (hdiff x)
  tfae_have 2 ↔ 3 := forall_congr' fun x ↦ by
    rw [graphMeanCurvature_eq_nonDivergenceOp hu.contDiffAt, mul_eq_zero,
      or_iff_right (inv_ne_zero (graphAreaElement_ne_zero u x))]
  tfae_have 2 → 4 := isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two hu
  tfae_have 4 → 2 := fun h x ↦ h.graphMeanCurvature_eq_zero x
  tfae_have 4 → 5 := range_graphImmersion_eq_affineHyperplane
  tfae_have 5 → 4 := by
    intro hrange; rw [isAffineGraphFun_iff_eq_origin_add_inner_gradient]; intro x
    have hmem : graphImmersion u x ∈ affineHyperplane (graphUpwardNormal u 0)
        ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ := hrange ▸ Set.mem_range_self x
    rw [mem_affineHyperplane_iff, inner_graphUpwardNormal_origin_graphImmersion,
      inner_graphUpwardNormal_origin_graphImmersion, inner_zero_right, sub_zero] at hmem
    linarith [mul_left_cancel₀ (inv_ne_zero (graphAreaElement_ne_zero u 0)) hmem]
  tfae_finish

/-- For `C²` height functions on `ℝ²`, `graphMeanCurvature u ≡ 0` iff `IsAffineGraphFun u`. -/
theorem graphMeanCurvature_eq_zero_iff_isAffineGraphFun_fin_two (hu : ContDiff ℝ 2 u) :
    (∀ x, graphMeanCurvature u x = 0) ↔ IsAffineGraphFun u :=
  (bernstein_minimal_graph_tfae_fin_two hu).out 2 4

/-- For `C²` height functions on `ℝ²`, `graphImmersion u` is minimal everywhere iff
`IsAffineGraphFun u`. -/
theorem isMinimalAt_graphImmersion_iff_isAffineGraphFun_fin_two (hu : ContDiff ℝ 2 u) :
    (∀ x, IsMinimalAt (graphImmersion u) x) ↔ IsAffineGraphFun u :=
  (bernstein_minimal_graph_tfae_fin_two hu).out 1 4

/-- Every entire `C²` minimal graph over `ℝ²` has image equal to the affine plane through
`graphImmersion u 0` orthogonal to `graphUpwardNormal u 0`. -/
theorem range_graphImmersion_eq_affineHyperplane_of_graphMeanCurvature_eq_zero_fin_two
    (hu : ContDiff ℝ 2 u) (hH : ∀ x, graphMeanCurvature u x = 0) :
    Set.range (graphImmersion u) =
      affineHyperplane (graphUpwardNormal u 0) ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ :=
  ((bernstein_minimal_graph_tfae_fin_two hu).out 2 5).mp hH
end ClassicalBernsteinR2

/-! ### Part 3: Tilted orthogonal-frame minimal graphs and entire CMC graphs in `ℝ³` -/

section TiltedAndCMCBernsteinR3
variable {M : Matrix (Fin 3) (Fin 3) ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Every entire `C²` orthogonal-frame tilted minimal graph `ψ_{M, u}` in `ℝ³` (`M ∈ O(3)`) has
globally affine height function `u`. -/
theorem isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_fin_two
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) : IsAffineGraphFun u :=
  isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two hu fun x ↦
    (isMinimalAt_tiltedGraphImmersion_iff hM (hu.differentiable (by norm_num) x)).mp (hmin x)

/-- Every entire `C²` orthogonal-frame tilted minimal graph in `ℝ³` has constant tilted upward
unit normal. -/
theorem tiltedGraphUpwardNormal_eq_origin_of_isMinimalAt_fin_two
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) (x : EuclideanSpace ℝ (Fin 2)) :
    tiltedGraphUpwardNormal M u x = tiltedGraphUpwardNormal M u 0 := by
  have haff := isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_fin_two hM hu hmin
  rw [tiltedGraphUpwardNormal_apply, tiltedGraphUpwardNormal_apply,
    haff.graphUpwardNormal_eq_origin x]

/-- Every entire `C²` orthogonal-frame tilted minimal graph `ψ_{M, u}` in `ℝ³` has image equal to
the affine plane orthogonal to `tiltedGraphUpwardNormal M u 0` through
`tiltedGraphImmersion M u 0`. -/
theorem range_tiltedGraphImmersion_eq_affineHyperplane_of_isMinimalAt_fin_two
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) :
    Set.range (tiltedGraphImmersion M u) =
      affineHyperplane (tiltedGraphUpwardNormal M u 0)
        ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ :=
  range_tiltedGraphImmersion_eq_affineHyperplane hM
    (isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_fin_two hM hu hmin)

/-- Existential planar-image form of Bernstein's theorem for orthogonal-frame tilted minimal
graphs in `ℝ³`. -/
theorem exists_plane_range_tiltedGraphImmersion_of_isMinimalAt_fin_two
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) :
    ∃ (n₀ : EuclideanSpace ℝ (Fin 3)) (d₀ : ℝ),
      ‖n₀‖ = 1 ∧ Set.range (tiltedGraphImmersion M u) = affineHyperplane n₀ d₀ :=
  ⟨tiltedGraphUpwardNormal M u 0,
    ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ,
    norm_tiltedGraphUpwardNormal_eq_one hM u 0,
    range_tiltedGraphImmersion_eq_affineHyperplane_of_isMinimalAt_fin_two hM hu hmin⟩

/-- **Heinz–Chern + Bernstein theorem on `ℝ²`**: every entire `C²` graph of constant mean
curvature over `ℝ²` is globally affine. -/
theorem isAffineGraphFun_of_graphMeanCurvature_eq_const_fin_two {H₀ : ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x, graphMeanCurvature u x = H₀) : IsAffineGraphFun u :=
  isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two hu fun x ↦
    (hH x).trans (eq_zero_of_graphMeanCurvature_eq_const hu hH)

/-- Combined Heinz–Chern + Bernstein rigidity for entire `C²` constant-mean-curvature graphs over
`ℝ²`: the constant mean curvature vanishes, `u` is globally affine, and `graphImmersion u` sweeps
out an affine plane in `ℝ³`. -/
theorem eq_zero_and_isAffineGraphFun_of_graphMeanCurvature_eq_const_fin_two {H₀ : ℝ}
    (hu : ContDiff ℝ 2 u) (hH : ∀ x, graphMeanCurvature u x = H₀) :
    H₀ = 0 ∧ IsAffineGraphFun u ∧
      Set.range (graphImmersion u) =
        affineHyperplane (graphUpwardNormal u 0)
          ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ := by
  have hzero := eq_zero_of_graphMeanCurvature_eq_const hu hH
  have haff := isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two hu fun x ↦
    (hH x).trans hzero
  exact ⟨hzero, haff, range_graphImmersion_eq_affineHyperplane haff⟩
end TiltedAndCMCBernsteinR3

/-! ### Part 4: standard Lean axioms `n = 0, 1` base cases and cylindrical minimal-graph
lifting -/

section BaseCasesAndCylindricalLift

/-- Dimension-zero base case: every height function on `EuclideanSpace ℝ (Fin 0)` is affine. -/
theorem isAffineGraphFun_fin_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ) : IsAffineGraphFun u :=
  isAffineGraphFun_iff.mpr ⟨u 0, 0, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩

/-- Dimension-one base case: every entire `C²` minimal graph over `ℝ¹` is globally affine. -/
theorem isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_one
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x, graphMeanCurvature u x = 0) : IsAffineGraphFun u := by
  rw [isAffineGraphFun_iff_fderiv_fderiv_eq_zero hu]
  intro x
  have h00 :
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := by
    have hsum := hH x
    rw [graphMeanCurvature_eq_sum hu.contDiffAt, Fin.sum_univ_one, Fin.sum_univ_one,
      invGraphMetricMatrix_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at hsum
    simp only [↓reduceIte] at hsum
    have hden : 0 < 1 + (∇ u x 0) ^ 2 := by positivity
    have hcoeff : 1 - ∇ u x 0 * ∇ u x 0 / (1 + (∇ u x 0) ^ 2) = (1 + (∇ u x 0) ^ 2)⁻¹ := by
      field_simp [hden.ne']; ring
    rw [hcoeff, ← mul_assoc] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left
      (mul_ne_zero (inv_ne_zero (graphAreaElement_ne_zero u x)) (inv_ne_zero hden.ne'))
  have hdecomp (v : EuclideanSpace ℝ (Fin 1)) : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i; simp
  ext v w; rw [hdecomp v, hdecomp w]; simp [h00]

section CylindricalLift
variable {m n : ℕ} (hmn : m ≤ n)

/-- Continuous linear projection `π : ℝⁿ →L[ℝ] ℝᵐ` (`m ≤ n`) onto the first `m` coordinates. -/
def cylindricalCoordProj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castLE hmn i)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (Fin.castLE hmn i)).continuous)

/-- Unfolding identity for `TauCeti.cylindricalCoordProj` applied to `x : ℝⁿ`. -/
theorem cylindricalCoordProj_def (x : EuclideanSpace ℝ (Fin n)) :
    cylindricalCoordProj hmn x = WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castLE hmn i) := by rfl

/-- Coordinate evaluation formula for `TauCeti.cylindricalCoordProj`. -/
@[simp, grind =] theorem cylindricalCoordProj_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    cylindricalCoordProj hmn x i = x (Fin.castLE hmn i) := by rfl

/-- Cylindrical lift `u ∘ π : ℝⁿ → ℝ` of a height function `u : ℝᵐ → ℝ` along
`TauCeti.cylindricalCoordProj hmn` (`m ≤ n`). -/
def cylindricalGraphLift (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u (cylindricalCoordProj hmn x)

/-- Unfolding identity for `TauCeti.cylindricalGraphLift` as a function on `ℝⁿ`. -/
theorem cylindricalGraphLift_def (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    cylindricalGraphLift hmn u = fun x ↦ u (cylindricalCoordProj hmn x) := by rfl

/-- Pointwise evaluation formula for `TauCeti.cylindricalGraphLift`. -/
@[simp, grind =] theorem cylindricalGraphLift_apply (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cylindricalGraphLift hmn u x = u (cylindricalCoordProj hmn x) := by rfl

private theorem cylindricalCoordProj_single_of_lt {j : Fin n} (hj : j.val < m) :
    cylindricalCoordProj hmn (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single ⟨j.val, hj⟩ (1 : ℝ) := by
  ext i; simp only [cylindricalCoordProj_apply, PiLp.single_apply]
  by_cases h : Fin.castLE hmn i = j
  · have hi : i = ⟨j.val, hj⟩ := Fin.ext (by simpa using congrArg Fin.val h); simp [hi]
  · have hi : i ≠ ⟨j.val, hj⟩ := fun heq ↦ h (Fin.ext (by simpa using congrArg Fin.val heq))
    simp [h, hi]

private theorem cylindricalCoordProj_single_of_not_lt {j : Fin n} (hj : ¬ j.val < m) :
    cylindricalCoordProj hmn (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  ext i; have hne : Fin.castLE hmn i ≠ j := fun h ↦ hj (h ▸ i.isLt); simp [hne]

private theorem sum_dite_lt_eq (hmn : m ≤ n) (f : Fin m → ℝ) :
    (∑ j : Fin n, if hj : j.val < m then f ⟨j.val, hj⟩ else 0) = ∑ i : Fin m, f i := by
  rw [(Finset.sum_subset (Finset.filter_subset (fun j : Fin n ↦ j.val < m) Finset.univ)
    fun j _ hj ↦ by simp [by simpa using hj]).symm]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])

/-- Cylindrical lifting preserves `C^k` regularity for every smoothness order `k`. -/
theorem contDiff_cylindricalGraphLift {k : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ k u) : ContDiff ℝ k (cylindricalGraphLift hmn u) :=
  hu.comp (cylindricalCoordProj hmn).contDiff

/-- Coordinate formula for the gradient of `TauCeti.cylindricalGraphLift hmn u`. -/
theorem gradient_cylindricalGraphLift {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u (cylindricalCoordProj hmn x))
    (j : Fin n) :
    (∇ (cylindricalGraphLift hmn u) x) j =
      if hj : j.val < m then (∇ u (cylindricalCoordProj hmn x)) ⟨j.val, hj⟩ else 0 := by
  rw [gradient_euclidean_apply,
    show cylindricalGraphLift hmn u = u ∘ cylindricalCoordProj hmn from rfl,
    (hu.hasFDerivAt.comp x (cylindricalCoordProj hmn).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  by_cases hj : j.val < m
  · simp only [hj, ↓reduceDIte, cylindricalCoordProj_single_of_lt hmn hj,
      ← gradient_euclidean_apply]
  · simp only [hj, ↓reduceDIte, cylindricalCoordProj_single_of_not_lt hmn hj, map_zero]

/-- Cylindrical lifting preserves `TauCeti.graphAreaElement`. -/
theorem graphAreaElement_cylindricalGraphLift {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u (cylindricalCoordProj hmn x)) :
    graphAreaElement (cylindricalGraphLift hmn u) x =
      graphAreaElement u (cylindricalCoordProj hmn x) := by
  rw [graphAreaElement_apply, graphAreaElement_apply]; congr 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hterm (j : Fin n) : ((∇ (cylindricalGraphLift hmn u) x) j) ^ 2 =
      if hj : j.val < m then ((∇ u (cylindricalCoordProj hmn x)) ⟨j.val, hj⟩) ^ 2 else 0 := by
    rw [gradient_cylindricalGraphLift hmn hu j]; split_ifs <;> simp
  simp_rw [hterm]
  exact sum_dite_lt_eq hmn fun i ↦ ((∇ u (cylindricalCoordProj hmn x)) i) ^ 2

/-- Cylindrical lifting preserves `TauCeti.graphMeanCurvature` at every `C²` base point. -/
theorem graphMeanCurvature_cylindricalGraphLift {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u (cylindricalCoordProj hmn x)) :
    graphMeanCurvature (cylindricalGraphLift hmn u) x =
      graphMeanCurvature u (cylindricalCoordProj hmn x) := by
  let π := cylindricalCoordProj hmn
  have hu_lift : ContDiffAt ℝ 2 (cylindricalGraphLift hmn u) x := hu.comp x π.contDiff.contDiffAt
  have hev_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ u (π y) := by
    filter_upwards [π.continuous.continuousAt.preimage_mem_nhds (hu.eventually (by simp))] with y hy
    have hy' : ContDiffAt ℝ 2 u (π y) := hy
    exact hy'.differentiableAt (by norm_num)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu_lift,
    graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu]
  have hterm (j : Fin n) :
      fderiv ℝ (fun y ↦ (∇ (cylindricalGraphLift hmn u) y) j /
          graphAreaElement (cylindricalGraphLift hmn u) y) x (EuclideanSpace.single j 1) =
        if hj : j.val < m then
          fderiv ℝ (fun z ↦ (∇ u z) ⟨j.val, hj⟩ / graphAreaElement u z) (π x)
            (EuclideanSpace.single ⟨j.val, hj⟩ 1)
        else 0 := by
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      let i : Fin m := ⟨j.val, hj⟩
      let F : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (∇ u z) i / graphAreaElement u z
      have hF_diff : DifferentiableAt ℝ F (π x) :=
        (contDiffAt_gradient_div_graphAreaElement hu i).differentiableAt one_ne_zero
      have hev : (fun y ↦ (∇ (cylindricalGraphLift hmn u) y) j /
            graphAreaElement (cylindricalGraphLift hmn u) y) =ᶠ[nhds x] fun y ↦ F (π y) := by
        filter_upwards [hev_diff] with y hy
        rw [gradient_cylindricalGraphLift hmn hy j, graphAreaElement_cylindricalGraphLift hmn hy]
        simp [F, i, hj, π]
      rw [(hev.hasFDerivAt_iff.mpr (hF_diff.hasFDerivAt.comp x π.hasFDerivAt)).fderiv,
        ContinuousLinearMap.comp_apply, cylindricalCoordProj_single_of_lt hmn hj]
    · simp only [hj, ↓reduceDIte]
      have hev : (fun y ↦ (∇ (cylindricalGraphLift hmn u) y) j /
            graphAreaElement (cylindricalGraphLift hmn u) y) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev_diff] with y hy
        simp [gradient_cylindricalGraphLift hmn hy j, hj]
      rw [(hev.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) x)).fderiv]; simp
  simp_rw [hterm]
  exact sum_dite_lt_eq hmn fun i ↦
    fderiv ℝ (fun z ↦ (∇ u z) i / graphAreaElement u z) (π x) (EuclideanSpace.single i 1)

private def cylindricalCoordEmbed (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ if hj : j.val < m then y ⟨j.val, hj⟩ else 0

private theorem cylindricalCoordProj_embed (y : EuclideanSpace ℝ (Fin m)) :
    cylindricalCoordProj hmn (cylindricalCoordEmbed (n := n) y) = y := by
  ext i; simp [cylindricalCoordEmbed, i.isLt]

private theorem inner_cylindricalCoordEmbed_right (c : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ⟪c, cylindricalCoordEmbed (n := n) y⟫_ℝ = ⟪cylindricalCoordProj hmn c, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hterm (j : Fin n) : ⟪c j, cylindricalCoordEmbed (n := n) y j⟫_ℝ =
      if hj : j.val < m then ⟪c (Fin.castLE hmn ⟨j.val, hj⟩), y ⟨j.val, hj⟩⟫_ℝ else 0 := by
    by_cases hj : j.val < m <;> simp [cylindricalCoordEmbed, hj]
  simp_rw [hterm]
  exact sum_dite_lt_eq hmn fun i ↦ ⟪c (Fin.castLE hmn i), y i⟫_ℝ

/-- A cylindrically lifted height function `u ∘ π` on `ℝⁿ` (`m ≤ n`) is globally affine iff the
base height function `u` on `ℝᵐ` is globally affine. -/
theorem isAffineGraphFun_cylindricalGraphLift_iff (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsAffineGraphFun (cylindricalGraphLift hmn u) ↔ IsAffineGraphFun u := by
  rw [isAffineGraphFun_iff, isAffineGraphFun_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, c, h⟩
    refine ⟨a, cylindricalCoordProj hmn c, fun y ↦ ?_⟩
    have hy := h (cylindricalCoordEmbed (n := n) y)
    rwa [cylindricalGraphLift_apply, cylindricalCoordProj_embed,
      inner_cylindricalCoordEmbed_right] at hy
  · rintro ⟨a, c, h⟩
    refine ⟨a, cylindricalCoordEmbed (n := n) c, fun x ↦ ?_⟩
    rw [cylindricalGraphLift_apply, real_inner_comm, inner_cylindricalCoordEmbed_right,
      real_inner_comm]
    exact h (cylindricalCoordProj hmn x)
end CylindricalLift
end BaseCasesAndCylindricalLift
end TauCeti
