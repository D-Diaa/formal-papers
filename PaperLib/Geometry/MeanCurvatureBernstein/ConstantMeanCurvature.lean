module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Heinz–Chern Constant Mean Curvature Bounds in Arbitrary Dimension

Flux bounds, divergence-theorem cube mean-curvature estimates, side-length radius bounds, entire
constant-mean-curvature vanishing, and bounded lower-hemisphere witnesses for Euclidean graphical
hypersurfaces `X_u(x) = (x, u(x))` in `ℝ^{n+1}` (`namespace TauCeti`).

Because the normalized gradient flux `w_i = v_u⁻¹ ∂_i u` satisfies `|w_i(x)| < 1` pointwise
regardless of gradient steepness, integrating `H_u = ∑_i ∂_i w_i` over any coordinate cube
`Q_R = [-R, R]^n` bounds `|∫_{Q_R} H_u|` strictly by the boundary surface perimeter
`2 n (2 R)^{n-1}`. Consequently, any `C²` graph with `H_u ≥ H₀ > 0` or `H_u ≤ -H₀ < 0` on `Q_R`
satisfies `R < n / H₀`, and every entire `C²` graph of constant mean curvature on `ℝⁿ` (`n ≥ 1`)
has vanishing mean curvature and is minimal everywhere. By contrast, on the open unit ball
`B(0, 1) ⊂ ℝⁿ`, the smooth lower unit-hemisphere cap `u_hem(x) = -√(1 - ‖x‖²)` has constant
positive mean curvature `H_{u_hem}(x) = n`.

## Main declarations
- `TauCeti.euclideanCube`, `TauCeti.isCompact_euclideanCube`, `TauCeti.volume_real_euclideanCube`.
- `TauCeti.graphFluxCoord`, `TauCeti.abs_graphFluxCoord_lt_one`,
  `TauCeti.abs_graphFluxCoord_le_one`, `TauCeti.graphMeanCurvature_eq_sum_fderiv_graphFluxCoord`.
- `TauCeti.abs_setIntegral_graphMeanCurvature_euclideanCube_lt`,
  `TauCeti.abs_setIntegral_graphMeanCurvature_euclideanCube_le`,
  `TauCeti.radius_lt_of_le_graphMeanCurvature_on_euclideanCube`,
  `TauCeti.radius_le_of_le_graphMeanCurvature_on_euclideanCube`,
  `TauCeti.radius_lt_of_graphMeanCurvature_le_neg_on_euclideanCube`,
  `TauCeti.radius_le_of_graphMeanCurvature_le_neg_on_euclideanCube`.
- `TauCeti.not_exists_pos_le_graphMeanCurvature`,
  `TauCeti.not_exists_pos_graphMeanCurvature_le_neg`,
  `TauCeti.eq_zero_of_graphMeanCurvature_eq_const`,
  `TauCeti.isMinimalAt_of_graphMeanCurvature_eq_const`.
- `TauCeti.lowerHemisphereCapFun`, `TauCeti.contDiffOn_lowerHemisphereCapFun`,
  `TauCeti.graphFluxCoord_lowerHemisphereCapFun`,
  `TauCeti.graphMeanCurvature_lowerHemisphereCapFun`,
  `TauCeti.exists_contDiffOn_ball_const_pos_graphMeanCurvature`.
-/

public section

open InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace TauCeti
/-! ### Part 1: Coordinate cubes and normalized graphical gradient flux -/

section CubeAndFlux
variable {n : ℕ}

/-- The closed coordinate cube `Q_R = [-R, R]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def euclideanCube (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-R) R}

/-- Unfolding identity for `TauCeti.euclideanCube`. -/
theorem euclideanCube_def (R : ℝ) :
    euclideanCube (n := n) R = {x | ∀ i : Fin n, x i ∈ Set.Icc (-R) R} := by rfl

/-- Membership characterization for `TauCeti.euclideanCube R`. -/
@[simp, grind =] theorem mem_euclideanCube_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanCube R ↔ ∀ i : Fin n, x i ∈ Set.Icc (-R) R := by rfl

/-- Compactness of `TauCeti.euclideanCube R` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_euclideanCube (R : ℝ) : IsCompact (euclideanCube (n := n) R) := by
  have heq : euclideanCube (n := n) R =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
        Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R) := by
    ext x
    change (∀ i, -R ≤ x i ∧ x i ≤ R) ↔ (∀ i, -R ≤ x i) ∧ (∀ i, x i ≤ R)
    exact forall_and
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- Measurability of `TauCeti.euclideanCube R` in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_euclideanCube (R : ℝ) : MeasurableSet (euclideanCube (n := n) R) :=
  (isCompact_euclideanCube R).isClosed.measurableSet

/-- For `0 ≤ R`, the origin belongs to `TauCeti.euclideanCube R`. -/
theorem zero_mem_euclideanCube {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ euclideanCube R :=
  fun _ ↦ ⟨by simp [hR], by simpa using hR⟩

/-- Exact real Lebesgue volume `(2 R)^n` of `TauCeti.euclideanCube R` for `0 ≤ R`. -/
theorem volume_real_euclideanCube {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume.real (euclideanCube (n := n) R) = (2 * R) ^ n := by
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' euclideanCube R =
      Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R) := by
    ext x
    change (∀ i, -R ≤ x i ∧ x i ≤ R) ↔ (∀ i, -R ≤ x i) ∧ (∀ i, x i ≤ R)
    exact forall_and
  rw [Measure.real_def, ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (measurableSet_euclideanCube R).nullMeasurableSet, hpre,
    Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]
  simp [sub_neg_eq_add, ← two_mul]

/-- The `i`-th coordinate `w_i(x) = ∂_i u(x) / v_u(x)` of the normalized graphical gradient flux
`v_u(x)⁻¹ ∇ u(x)`. -/
noncomputable def graphFluxCoord (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∇ u x) i / graphAreaElement u x

/-- Unfolding identity for `TauCeti.graphFluxCoord` as a function of `x : ℝⁿ`. -/
theorem graphFluxCoord_def (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    graphFluxCoord u i = fun x ↦ (∇ u x) i / graphAreaElement u x := by rfl

/-- Pointwise evaluation formula for `TauCeti.graphFluxCoord`. -/
@[simp, grind =] theorem graphFluxCoord_apply (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphFluxCoord u i x = (∇ u x) i / graphAreaElement u x := by rfl

/-- Pointwise strict unit bound `|w_i(x)| < 1` on `TauCeti.graphFluxCoord` regardless of gradient
steepness. -/
theorem abs_graphFluxCoord_lt_one (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : |graphFluxCoord u i x| < 1 := by
  rw [graphFluxCoord_apply, abs_div, abs_of_pos (graphAreaElement_pos u x),
    div_lt_one (graphAreaElement_pos u x)]
  refine (sq_lt_sq₀ (abs_nonneg _) (graphAreaElement_pos u x).le).mp ?_
  rw [sq_abs, sq_graphAreaElement, EuclideanSpace.real_norm_sq_eq]
  have hi : ((∇ u x) i) ^ 2 ≤ ∑ j : Fin n, ((∇ u x) j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- Non-strict pointwise bound `|w_i(x)| ≤ 1` on `TauCeti.graphFluxCoord`. -/
theorem abs_graphFluxCoord_le_one (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : |graphFluxCoord u i x| ≤ 1 :=
  (abs_graphFluxCoord_lt_one u i x).le

/-- Divergence-form expression of `TauCeti.graphMeanCurvature` in terms of
`TauCeti.graphFluxCoord`: `H_u(x) = ∑_i ∂_i (graphFluxCoord u i)(x)`. -/
theorem graphMeanCurvature_eq_sum_fderiv_graphFluxCoord {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    graphMeanCurvature u x =
      ∑ i : Fin n, fderiv ℝ (graphFluxCoord u i) x (EuclideanSpace.single i 1) :=
  graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu

private theorem contDiffAt_graphFluxCoord {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ContDiffAt ℝ 1 (graphFluxCoord u i) x := by
  have hcd_grad : ∀ j : Fin n, ContDiffAt ℝ 1 (fun y ↦ (∇ u y) j) x := fun j ↦ by
    rw [funext fun y ↦ gradient_euclidean_apply u y j]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) le_rfl)
  have hcd_norm : ContDiffAt ℝ 1 (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x := by
    have hns : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ j : Fin n, ((∇ u y) j) ^ 2 := by
      ext y; simp [EuclideanSpace.real_norm_sq_eq]
    rw [hns]
    exact contDiffAt_const.add (ContDiffAt.sum fun j _ ↦ (hcd_grad j).pow 2)
  have hcd_area : ContDiffAt ℝ 1 (graphAreaElement u) x := by
    rw [graphAreaElement_def]
    exact hcd_norm.sqrt (by positivity)
  rw [graphFluxCoord_def]
  exact (hcd_grad i).div hcd_area (graphAreaElement_ne_zero u x)

private theorem continuousAt_sum_fderiv_graphFluxCoord {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt
      (fun y ↦ ∑ i : Fin n, fderiv ℝ (graphFluxCoord u i) y (EuclideanSpace.single i 1)) x := by
  have hfn : (fun y ↦ ∑ i : Fin n, fderiv ℝ (graphFluxCoord u i) y (EuclideanSpace.single i 1)) =
      ∑ i ∈ Finset.univ,
        fun y ↦ fderiv ℝ (graphFluxCoord u i) y (EuclideanSpace.single i 1) := by
    ext y; simp
  rw [hfn]
  exact Finset.sum_induction _ (fun g ↦ ContinuousAt g x) (fun _ _ hf hg ↦ hf.add hg)
    continuousAt_const fun i _ ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
        ((contDiffAt_graphFluxCoord hu i).continuousAt_fderiv one_ne_zero)

private theorem continuousAt_graphMeanCurvature {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (graphMeanCurvature u) x := by
  have hev : graphMeanCurvature u =ᶠ[nhds x]
      fun y ↦ ∑ i : Fin n, fderiv ℝ (graphFluxCoord u i) y (EuclideanSpace.single i 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact graphMeanCurvature_eq_sum_fderiv_graphFluxCoord hy
  exact (continuousAt_sum_fderiv_graphFluxCoord hu).congr hev.symm

private theorem integrableOn_graphMeanCurvature_euclideanCube
    {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hsub : euclideanCube R ⊆ U) (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (graphMeanCurvature u) (euclideanCube R) := by
  have hcont : ContinuousOn (graphMeanCurvature u) (euclideanCube R) := fun x hx ↦
    (continuousAt_graphMeanCurvature (hu.contDiffAt (hU.mem_nhds (hsub hx)))).continuousWithinAt
  exact hcont.integrableOn_compact (isCompact_euclideanCube R)
end CubeAndFlux
/-! ### Part 2: Heinz–Chern cube integral and side-length bounds -/

section HeinzChernCubeBounds
private theorem setIntegral_graphMeanCurvature_euclideanCube_succ
    {m : ℕ} {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hR : 0 ≤ R) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U) (hu : ContDiffOn ℝ 2 u U) :
    (∫ x in euclideanCube R, graphMeanCurvature u x) =
      ∑ i : Fin (m + 1),
        ((∫ y in Set.Icc (fun _ : Fin m ↦ -R) (fun _ : Fin m ↦ R),
            graphFluxCoord u i (WithLp.toLp 2 (i.insertNth R y))) -
          ∫ y in Set.Icc (fun _ : Fin m ↦ -R) (fun _ : Fin m ↦ R),
            graphFluxCoord u i (WithLp.toLp 2 (i.insertNth (-R) y))) := by
  let eL : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  let a : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ ↦ -R)
  let b : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ ↦ R)
  have hcube_eq : euclideanCube R = Set.Icc a b := by
    ext x
    change (∀ i, -R ≤ x i ∧ x i ≤ R) ↔ (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ b i)
    simp [a, b, forall_and]
  have hle : a ≤ b := fun _ ↦ by simp [a, b]; linarith
  have he_ord : ∀ x y : EuclideanSpace ℝ (Fin (m + 1)), eL x ≤ eL y ↔ x ≤ y := fun _ _ ↦ Iff.rfl
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (m + 1))
  have hc_flux : ∀ i : Fin (m + 1), ContinuousOn (graphFluxCoord u i) (Set.Icc a b) :=
    fun i x hx ↦ by
      rw [← hcube_eq] at hx
      exact (contDiffAt_graphFluxCoord (hu.contDiffAt (hU.mem_nhds (hsub hx)))
        i).continuousAt.continuousWithinAt
  have hd_flux : ∀ x ∈ interior (Set.Icc a b) \ (∅ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∀ i : Fin (m + 1), HasFDerivAt (graphFluxCoord u i) (fderiv ℝ (graphFluxCoord u i) x) x := by
    intro x hx i
    have hx_cube : x ∈ euclideanCube R := hcube_eq ▸ interior_subset hx.1
    exact ((contDiffAt_graphFluxCoord (hu.contDiffAt (hU.mem_nhds (hsub hx_cube)))
      i).differentiableAt one_ne_zero).hasFDerivAt
  have hcont_div : ContinuousOn
      (fun x ↦ ∑ i : Fin (m + 1), fderiv ℝ (graphFluxCoord u i) x (EuclideanSpace.single i 1))
      (Set.Icc a b) := fun x hx ↦ by
    rw [← hcube_eq] at hx
    exact (continuousAt_sum_fderiv_graphFluxCoord
      (hu.contDiffAt (hU.mem_nhds (hsub hx)))).continuousWithinAt
  have hH_eq : EqOn (graphMeanCurvature u)
      (fun x ↦ ∑ i : Fin (m + 1), fderiv ℝ (graphFluxCoord u i) x (EuclideanSpace.single i 1))
      (Set.Icc a b) := by
    intro x hx
    rw [← hcube_eq] at hx
    exact graphMeanCurvature_eq_sum_fderiv_graphFluxCoord (hu.contDiffAt (hU.mem_nhds (hsub hx)))
  have hcpct : IsCompact (Set.Icc a b) := hcube_eq ▸ isCompact_euclideanCube R
  rw [hcube_eq, setIntegral_congr_fun hcpct.isClosed.measurableSet hH_eq]
  exact integral_divergence_of_hasFDerivAt_off_countable_of_equiv eL he_ord he_vol
    (fun i ↦ graphFluxCoord u i) (fun i x ↦ fderiv ℝ (graphFluxCoord u i) x) ∅ countable_empty
    a b hle hc_flux hd_flux
    (fun x ↦ ∑ i : Fin (m + 1), fderiv ℝ (graphFluxCoord u i) x (EuclideanSpace.single i 1))
    (fun _ ↦ rfl) (hcont_div.integrableOn_compact hcpct)

private theorem abs_face_flux_diff_integral_lt
    {m : ℕ} {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (i : Fin (m + 1)) :
    |(∫ y in Set.Icc (fun _ : Fin m ↦ -R) (fun _ : Fin m ↦ R),
          graphFluxCoord u i (WithLp.toLp 2 (i.insertNth R y))) -
        ∫ y in Set.Icc (fun _ : Fin m ↦ -R) (fun _ : Fin m ↦ R),
          graphFluxCoord u i (WithLp.toLp 2 (i.insertNth (-R) y))| < 2 * (2 * R) ^ m := by
  let a' : Fin m → ℝ := fun _ ↦ -R
  let b' : Fin m → ℝ := fun _ ↦ R
  let fPos : (Fin m → ℝ) → ℝ := fun y ↦ graphFluxCoord u i (WithLp.toLp 2 (i.insertNth R y))
  let fNeg : (Fin m → ℝ) → ℝ := fun y ↦ graphFluxCoord u i (WithLp.toLp 2 (i.insertNth (-R) y))
  have hc_face (c : ℝ) (hc : c ∈ Set.Icc (-R) R) :
      ContinuousOn (fun y : Fin m → ℝ ↦ graphFluxCoord u i (WithLp.toLp 2 (i.insertNth c y)))
        (Set.Icc a' b') := by
    have hc_ins : Continuous (fun y : Fin m → ℝ ↦
        WithLp.toLp 2 (@Fin.insertNth m (fun _ ↦ ℝ) i c y)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      rcases eq_or_ne j i with rfl | hji
      · simpa using continuous_const
      · rcases Fin.exists_succAbove_eq hji with ⟨k, rfl⟩
        simpa using continuous_apply k
    have hmem_ins : ∀ y ∈ Set.Icc a' b', WithLp.toLp 2 (i.insertNth c y) ∈ U := by
      intro y hy; refine hsub (mem_euclideanCube_iff.mpr fun j ↦ ?_)
      rcases eq_or_ne j i with rfl | hji
      · simpa using hc
      · rcases Fin.exists_succAbove_eq hji with ⟨k, rfl⟩
        simpa using ⟨hy.1 k, hy.2 k⟩
    have hcont_w : ContinuousOn (graphFluxCoord u i) U := fun x hx ↦
      (contDiffAt_graphFluxCoord (hu.contDiffAt (hU.mem_nhds hx))
        i).continuousAt.continuousWithinAt
    exact hcont_w.comp hc_ins.continuousOn hmem_ins
  have hcPos : ContinuousOn fPos (Set.Icc a' b') := hc_face R ⟨by linarith, le_rfl⟩
  have hcNeg : ContinuousOn fNeg (Set.Icc a' b') := hc_face (-R) ⟨le_rfl, by linarith⟩
  rw [← integral_sub (hcPos.integrableOn_compact isCompact_Icc)
    (hcNeg.integrableOn_compact isCompact_Icc)]
  let g : (Fin m → ℝ) → ℝ := fun y ↦ fPos y - fNeg y
  have hg_cont : ContinuousOn g (Set.Icc a' b') := hcPos.sub hcNeg
  have hg_lt : ∀ y ∈ Set.Icc a' b', ‖g y‖ < 2 := by
    intro y _
    rw [Real.norm_eq_abs]
    calc |fPos y - fNeg y| ≤ |fPos y| + |fNeg y| := abs_sub _ _
      _ < 1 + 1 := add_lt_add (abs_graphFluxCoord_lt_one u i _) (abs_graphFluxCoord_lt_one u i _)
      _ = 2 := one_add_one_eq_two
  have hne : (Set.Icc a' b').Nonempty := Set.nonempty_Icc.mpr fun _ ↦ by linarith
  obtain ⟨y₀, hy₀, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.norm
  have hvol_face : (volume (Set.Icc a' b')).toReal = (2 * R) ^ m := by
    rw [Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]
    simp [a', b', sub_neg_eq_add, ← two_mul]
  have hcpct_face : IsCompact (Set.Icc a' b') := isCompact_Icc
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc a' b')
    hcpct_face.measure_lt_top (f := g) (C := ‖g y₀‖) (fun y hy ↦ hy₀_max hy)
  rw [Real.norm_eq_abs, Measure.real_def, hvol_face] at hbound
  exact lt_of_le_of_lt hbound (mul_lt_mul_of_pos_right (hg_lt y₀ hy₀) (pow_pos (by linarith) m))

variable {n : ℕ} [NeZero n]

/-- **Heinz–Chern strict cube integral bound for graphical mean curvature**: if `u` is `C²` on an
open neighborhood `U` of `Q_R = [-R, R]^n` (`n ≥ 1`, `R > 0`), then
`|∫_{Q_R} H_u(x) dx| < 2 n (2 R)^{n-1}`. -/
theorem abs_setIntegral_graphMeanCurvature_euclideanCube_lt
    {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U) (hu : ContDiffOn ℝ 2 u U) :
    |∫ x in euclideanCube R, graphMeanCurvature u x| < 2 * (n : ℝ) * (2 * R) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [setIntegral_graphMeanCurvature_euclideanCube_succ hR.le hU hsub hu]
  have hsum_lt : ∑ i : Fin (m + 1),
      |(∫ y in Set.Icc (fun _ : Fin m ↦ -R) (fun _ : Fin m ↦ R),
          graphFluxCoord u i (WithLp.toLp 2 (i.insertNth R y))) -
        ∫ y in Set.Icc (fun _ : Fin m ↦ -R) (fun _ : Fin m ↦ R),
          graphFluxCoord u i (WithLp.toLp 2 (i.insertNth (-R) y))| <
      ∑ _ : Fin (m + 1), (2 * (2 * R) ^ m) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      abs_face_flux_diff_integral_lt hR hU hsub hu i
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (hsum_lt.trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.succ_sub_one, Nat.cast_succ]
  ring

/-- **Heinz–Chern cube integral bound for graphical mean curvature**: if `u` is `C²` on an open
neighborhood `U` of `Q_R = [-R, R]^n` (`n ≥ 1`, `R > 0`), then
`|∫_{Q_R} H_u(x) dx| ≤ 2 n (2 R)^{n-1}`. -/
theorem abs_setIntegral_graphMeanCurvature_euclideanCube_le
    {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U) (hu : ContDiffOn ℝ 2 u U) :
    |∫ x in euclideanCube R, graphMeanCurvature u x| ≤ 2 * (n : ℝ) * (2 * R) ^ (n - 1) :=
  (abs_setIntegral_graphMeanCurvature_euclideanCube_lt hR hU hsub hu).le

/-- Whole-space `C²` specialization of
`TauCeti.abs_setIntegral_graphMeanCurvature_euclideanCube_lt`. -/
theorem abs_setIntegral_graphMeanCurvature_euclideanCube_lt_of_contDiff
    {R : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hR : 0 < R) (hu : ContDiff ℝ 2 u) :
    |∫ x in euclideanCube R, graphMeanCurvature u x| < 2 * (n : ℝ) * (2 * R) ^ (n - 1) :=
  abs_setIntegral_graphMeanCurvature_euclideanCube_lt hR isOpen_univ (subset_univ _) hu.contDiffOn

/-- Whole-space `C²` specialization of
`TauCeti.abs_setIntegral_graphMeanCurvature_euclideanCube_le`. -/
theorem abs_setIntegral_graphMeanCurvature_euclideanCube_le_of_contDiff
    {R : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hR : 0 < R) (hu : ContDiff ℝ 2 u) :
    |∫ x in euclideanCube R, graphMeanCurvature u x| ≤ 2 * (n : ℝ) * (2 * R) ^ (n - 1) :=
  (abs_setIntegral_graphMeanCurvature_euclideanCube_lt_of_contDiff hR hu).le

private theorem radius_lt_of_volume_mul_le_bound {R H₀ : ℝ} (hR : 0 < R) (hH₀ : 0 < H₀)
    (hbound : H₀ * (2 * R) ^ n < 2 * (n : ℝ) * (2 * R) ^ (n - 1)) :
    R < (n : ℝ) / H₀ := by
  have hpow_eq : (2 * R) ^ n = 2 * R * (2 * R) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp [pow_succ']
  rw [hpow_eq] at hbound
  have hfac_pos : 0 < 2 * (2 * R) ^ (n - 1) := by positivity
  have hHR : H₀ * R < (n : ℝ) := by
    have h1 : H₀ * R * (2 * (2 * R) ^ (n - 1)) < (n : ℝ) * (2 * (2 * R) ^ (n - 1)) := by
      linarith
    exact lt_of_mul_lt_mul_right h1 hfac_pos.le
  rwa [lt_div_iff₀ hH₀, mul_comm]

/-- **Heinz–Chern strict cube radius bound (positive mean curvature)**: if `u` is `C²` on an open
neighborhood `U` of `Q_R = [-R, R]^n` (`n ≥ 1`, `R > 0`) and `H_u(x) ≥ H₀ > 0` on `Q_R`, then
`R < n / H₀`. -/
theorem radius_lt_of_le_graphMeanCurvature_on_euclideanCube
    {R H₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : 0 < R) (hH₀ : 0 < H₀) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hH : ∀ x ∈ euclideanCube R, H₀ ≤ graphMeanCurvature u x) :
    R < (n : ℝ) / H₀ := by
  have hint := integrableOn_graphMeanCurvature_euclideanCube hU hsub hu
  have hlow := setIntegral_ge_of_const_le_real (measurableSet_euclideanCube R)
    (isCompact_euclideanCube R).measure_lt_top.ne hH hint
  rw [volume_real_euclideanCube hR.le] at hlow
  have habs : H₀ * (2 * R) ^ n ≤ |∫ x in euclideanCube R, graphMeanCurvature u x| :=
    hlow.trans (le_abs_self _)
  exact radius_lt_of_volume_mul_le_bound hR hH₀
    (lt_of_le_of_lt habs (abs_setIntegral_graphMeanCurvature_euclideanCube_lt hR hU hsub hu))

/-- **Heinz–Chern cube radius bound (positive mean curvature)**: if `u` is `C²` on an open
neighborhood `U` of `Q_R = [-R, R]^n` (`n ≥ 1`, `R > 0`) and `H_u(x) ≥ H₀ > 0` on `Q_R`, then
`R ≤ n / H₀`. -/
theorem radius_le_of_le_graphMeanCurvature_on_euclideanCube
    {R H₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : 0 < R) (hH₀ : 0 < H₀) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hH : ∀ x ∈ euclideanCube R, H₀ ≤ graphMeanCurvature u x) :
    R ≤ (n : ℝ) / H₀ :=
  (radius_lt_of_le_graphMeanCurvature_on_euclideanCube hR hH₀ hU hsub hu hH).le

/-- **Heinz–Chern strict cube radius bound (negative mean curvature)**: if `u` is `C²` on an open
neighborhood `U` of `Q_R = [-R, R]^n` (`n ≥ 1`, `R > 0`) and `H_u(x) ≤ -H₀` (`H₀ > 0`) on `Q_R`,
then `R < n / H₀`. -/
theorem radius_lt_of_graphMeanCurvature_le_neg_on_euclideanCube
    {R H₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : 0 < R) (hH₀ : 0 < H₀) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hH : ∀ x ∈ euclideanCube R, graphMeanCurvature u x ≤ -H₀) :
    R < (n : ℝ) / H₀ := by
  have hint := integrableOn_graphMeanCurvature_euclideanCube hU hsub hu
  have hupp : (∫ x in euclideanCube R, graphMeanCurvature u x) ≤
      ∫ _ in euclideanCube R, (-H₀) :=
    setIntegral_mono_on hint (integrableOn_const (isCompact_euclideanCube R).measure_lt_top.ne)
      (measurableSet_euclideanCube R) hH
  rw [setIntegral_const, smul_eq_mul, volume_real_euclideanCube hR.le] at hupp
  have habs : H₀ * (2 * R) ^ n ≤ |∫ x in euclideanCube R, graphMeanCurvature u x| := by
    have hneg : H₀ * (2 * R) ^ n ≤ -(∫ x in euclideanCube R, graphMeanCurvature u x) := by
      linarith
    exact hneg.trans (neg_le_abs _)
  exact radius_lt_of_volume_mul_le_bound hR hH₀
    (lt_of_le_of_lt habs (abs_setIntegral_graphMeanCurvature_euclideanCube_lt hR hU hsub hu))

/-- **Heinz–Chern cube radius bound (negative mean curvature)**: if `u` is `C²` on an open
neighborhood `U` of `Q_R = [-R, R]^n` (`n ≥ 1`, `R > 0`) and `H_u(x) ≤ -H₀` (`H₀ > 0`) on `Q_R`,
then `R ≤ n / H₀`. -/
theorem radius_le_of_graphMeanCurvature_le_neg_on_euclideanCube
    {R H₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : 0 < R) (hH₀ : 0 < H₀) (hU : IsOpen U) (hsub : euclideanCube R ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hH : ∀ x ∈ euclideanCube R, graphMeanCurvature u x ≤ -H₀) :
    R ≤ (n : ℝ) / H₀ :=
  (radius_lt_of_graphMeanCurvature_le_neg_on_euclideanCube hR hH₀ hU hsub hu hH).le

/-- Whole-space `C²` specialization of
`TauCeti.radius_lt_of_le_graphMeanCurvature_on_euclideanCube`. -/
theorem radius_lt_of_le_graphMeanCurvature_of_contDiff
    {R H₀ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hR : 0 < R) (hH₀ : 0 < H₀)
    (hu : ContDiff ℝ 2 u) (hH : ∀ x ∈ euclideanCube R, H₀ ≤ graphMeanCurvature u x) :
    R < (n : ℝ) / H₀ :=
  radius_lt_of_le_graphMeanCurvature_on_euclideanCube hR hH₀ isOpen_univ (subset_univ _)
    hu.contDiffOn hH

/-- Whole-space `C²` specialization of
`TauCeti.radius_le_of_le_graphMeanCurvature_on_euclideanCube`. -/
theorem radius_le_of_le_graphMeanCurvature_of_contDiff
    {R H₀ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hR : 0 < R) (hH₀ : 0 < H₀)
    (hu : ContDiff ℝ 2 u) (hH : ∀ x ∈ euclideanCube R, H₀ ≤ graphMeanCurvature u x) :
    R ≤ (n : ℝ) / H₀ :=
  (radius_lt_of_le_graphMeanCurvature_of_contDiff hR hH₀ hu hH).le

/-- Whole-space `C²` specialization of
`TauCeti.radius_lt_of_graphMeanCurvature_le_neg_on_euclideanCube`. -/
theorem radius_lt_of_graphMeanCurvature_le_neg_of_contDiff
    {R H₀ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hR : 0 < R) (hH₀ : 0 < H₀)
    (hu : ContDiff ℝ 2 u) (hH : ∀ x ∈ euclideanCube R, graphMeanCurvature u x ≤ -H₀) :
    R < (n : ℝ) / H₀ :=
  radius_lt_of_graphMeanCurvature_le_neg_on_euclideanCube hR hH₀ isOpen_univ (subset_univ _)
    hu.contDiffOn hH

/-- Whole-space `C²` specialization of
`TauCeti.radius_le_of_graphMeanCurvature_le_neg_on_euclideanCube`. -/
theorem radius_le_of_graphMeanCurvature_le_neg_of_contDiff
    {R H₀ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hR : 0 < R) (hH₀ : 0 < H₀)
    (hu : ContDiff ℝ 2 u) (hH : ∀ x ∈ euclideanCube R, graphMeanCurvature u x ≤ -H₀) :
    R ≤ (n : ℝ) / H₀ :=
  (radius_lt_of_graphMeanCurvature_le_neg_of_contDiff hR hH₀ hu hH).le
end HeinzChernCubeBounds
/-! ### Part 3: Entire CMC vanishing and bounded lower-hemisphere contrast -/

section EntireCMCVanishing
variable {n : ℕ} [NeZero n]

/-- No entire `C²` graph `u : ℝⁿ → ℝ` (`n ≥ 1`) has uniformly positive mean curvature
`H_u(x) ≥ H₀ > 0` for all `x ∈ ℝⁿ`. -/
theorem not_exists_pos_le_graphMeanCurvature {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    ¬ ∃ H₀ > 0, ∀ x : EuclideanSpace ℝ (Fin n), H₀ ≤ graphMeanCurvature u x := by
  rintro ⟨H₀, hH₀, hH⟩
  have hR : 0 < (n : ℝ) / H₀ + 1 := by positivity
  have hlt := radius_lt_of_le_graphMeanCurvature_of_contDiff hR hH₀ hu fun x _ ↦ hH x
  linarith

/-- No entire `C²` graph `u : ℝⁿ → ℝ` (`n ≥ 1`) has uniformly negative mean curvature
`H_u(x) ≤ -H₀ < 0` for all `x ∈ ℝⁿ`. -/
theorem not_exists_pos_graphMeanCurvature_le_neg {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    ¬ ∃ H₀ > 0, ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x ≤ -H₀ := by
  rintro ⟨H₀, hH₀, hH⟩
  have hR : 0 < (n : ℝ) / H₀ + 1 := by positivity
  have hlt := radius_lt_of_graphMeanCurvature_le_neg_of_contDiff hR hH₀ hu fun x _ ↦ hH x
  linarith

/-- **Heinz–Chern entire CMC vanishing theorem**: every entire `C²` graph `u : ℝⁿ → ℝ` (`n ≥ 1`) of
constant mean curvature `H_u ≡ H₀` satisfies `H₀ = 0`. -/
theorem eq_zero_of_graphMeanCurvature_eq_const {u : EuclideanSpace ℝ (Fin n) → ℝ} {H₀ : ℝ}
    (hu : ContDiff ℝ 2 u) (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = H₀) :
    H₀ = 0 := by
  rcases lt_trichotomy H₀ 0 with hneg | rfl | hpos
  · exfalso
    exact not_exists_pos_graphMeanCurvature_le_neg hu
      ⟨-H₀, neg_pos.mpr hneg, fun x ↦ by simp [hH x]⟩
  · rfl
  · exfalso
    exact not_exists_pos_le_graphMeanCurvature hu ⟨H₀, hpos, fun x ↦ (hH x).ge⟩

/-- Every entire `C²` graph `u : ℝⁿ → ℝ` (`n ≥ 1`) of constant mean curvature `H_u ≡ H₀` is
minimal at every point `x ∈ ℝⁿ`. -/
theorem isMinimalAt_of_graphMeanCurvature_eq_const {u : EuclideanSpace ℝ (Fin n) → ℝ} {H₀ : ℝ}
    (hu : ContDiff ℝ 2 u) (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = H₀)
    (x : EuclideanSpace ℝ (Fin n)) : IsMinimalAt (graphImmersion u) x := by
  have hzero : H₀ = 0 := eq_zero_of_graphMeanCurvature_eq_const hu hH
  exact (isMinimalAt_graphImmersion_iff (hu.differentiable (by norm_num) x)).mpr
    ((hH x).trans hzero)
end EntireCMCVanishing

section LowerHemisphereCap
variable {n : ℕ}

/-- The lower unit-hemisphere height function `u_hem(x) = -√(1 - ‖x‖²)` on `ℝⁿ`. -/
noncomputable def lowerHemisphereCapFun (x : EuclideanSpace ℝ (Fin n)) : ℝ := -√(1 - ‖x‖ ^ 2)

/-- Unfolding identity for `TauCeti.lowerHemisphereCapFun` as a function on `ℝⁿ`. -/
theorem lowerHemisphereCapFun_def :
    lowerHemisphereCapFun (n := n) = fun x ↦ -√(1 - ‖x‖ ^ 2) := by rfl

/-- Pointwise evaluation formula for `TauCeti.lowerHemisphereCapFun`. -/
@[simp, grind =] theorem lowerHemisphereCapFun_apply (x : EuclideanSpace ℝ (Fin n)) :
    lowerHemisphereCapFun x = -√(1 - ‖x‖ ^ 2) := by rfl

private theorem one_sub_norm_sq_pos_of_mem_ball {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) : 0 < 1 - ‖x‖ ^ 2 := by
  have hx_lt : ‖x‖ < 1 := by simpa using hx
  nlinarith [norm_nonneg x]

/-- Smoothness `C^∞` of `TauCeti.lowerHemisphereCapFun` on the open unit ball `B(0, 1) ⊂ ℝⁿ`. -/
theorem contDiffOn_lowerHemisphereCapFun :
    ContDiffOn ℝ ∞ (lowerHemisphereCapFun (n := n)) (Metric.ball 0 1) := by
  rw [lowerHemisphereCapFun_def]
  exact ((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt
    fun _ hx ↦ (one_sub_norm_sq_pos_of_mem_ball hx).ne').neg

/-- On `B(0, 1)`, the Euclidean gradient of `TauCeti.lowerHemisphereCapFun` equals
`(√(1 - ‖x‖²))⁻¹ • x`. -/
theorem gradient_lowerHemisphereCapFun {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∇ lowerHemisphereCapFun x = (√(1 - ‖x‖ ^ 2))⁻¹ • x := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ x)) x := by
    simpa [two_smul] using
      (hasFDerivAt_const (1 : ℝ) x).fun_sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ √(1 - ‖y‖ ^ 2))
      ((1 / (2 * √(1 - ‖x‖ ^ 2))) • -((2 : ℝ) • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1
  have h3 : HasFDerivAt (lowerHemisphereCapFun (n := n))
      (-((1 / (2 * √(1 - ‖x‖ ^ 2))) • -((2 : ℝ) • innerSL ℝ x))) x := by
    rw [lowerHemisphereCapFun_def]; exact h2.neg
  have hsqrt_ne : √(1 - ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, h3.fderiv, real_inner_smul_left]
  simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hsqrt_ne]

/-- On `B(0, 1)`, the graphical area element of `TauCeti.lowerHemisphereCapFun` equals
`(√(1 - ‖x‖²))⁻¹`. -/
theorem graphAreaElement_lowerHemisphereCapFun {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    graphAreaElement lowerHemisphereCapFun x = (√(1 - ‖x‖ ^ 2))⁻¹ := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have hsqrt_pos : 0 < √(1 - ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [graphAreaElement_apply, gradient_lowerHemisphereCapFun hx, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hsqrt_pos, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  have hcalc : 1 + (1 - ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 = (1 - ‖x‖ ^ 2)⁻¹ := by
    field_simp [hpos.ne']; ring
  rw [hcalc, Real.sqrt_inv]

/-- On `B(0, 1)`, the normalized flux coordinate `graphFluxCoord lowerHemisphereCapFun i x` equals
the linear coordinate `x i`. -/
theorem graphFluxCoord_lowerHemisphereCapFun {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) :
    graphFluxCoord lowerHemisphereCapFun i x = x i := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have hsqrt_ne : √(1 - ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [graphFluxCoord_apply, gradient_lowerHemisphereCapFun hx,
    graphAreaElement_lowerHemisphereCapFun hx]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hsqrt_ne]

/-- On `B(0, 1) ⊂ ℝⁿ`, the lower unit-hemisphere cap `TauCeti.lowerHemisphereCapFun` has constant
scalar graphical mean curvature `n`. -/
theorem graphMeanCurvature_lowerHemisphereCapFun {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    graphMeanCurvature lowerHemisphereCapFun x = (n : ℝ) := by
  have hcd : ContDiffAt ℝ 2 lowerHemisphereCapFun x :=
    (contDiffOn_lowerHemisphereCapFun.of_le (by simp)).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  rw [graphMeanCurvature_eq_sum_fderiv_graphFluxCoord hcd]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (graphFluxCoord lowerHemisphereCapFun i) x (EuclideanSpace.single i 1) = 1 := by
    intro i
    let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hev : graphFluxCoord lowerHemisphereCapFun i =ᶠ[nhds x] (proj_i : _ → ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact graphFluxCoord_lowerHemisphereCapFun hy i
    rw [(hev.hasFDerivAt_iff.mpr proj_i.hasFDerivAt).fderiv]
    simp [proj_i]
  simp [hterm]

/-- Bounded-domain contrast to Heinz–Chern entire CMC vanishing: for `n ≥ 1`, there exists a `C^∞`
height function on the open unit ball `B(0, 1) ⊂ ℝⁿ` with strictly positive constant mean curvature
`n > 0`. -/
theorem exists_contDiffOn_ball_const_pos_graphMeanCurvature [NeZero n] :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (H₀ : ℝ),
      0 < H₀ ∧ ContDiffOn ℝ ∞ u (Metric.ball 0 1) ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, graphMeanCurvature u x = H₀ :=
  ⟨lowerHemisphereCapFun, (n : ℝ), Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)),
    contDiffOn_lowerHemisphereCapFun, fun _ hx ↦ graphMeanCurvature_lowerHemisphereCapFun hx⟩
end LowerHemisphereCap
end TauCeti
