module

public import PaperLib.Analysis.Sobolev.StarShapedSobolev.Trace
public import PaperLib.Analysis.Sobolev.StarShapedSobolev.SliceConvex

/-!
# Star-Shaped and Orthogonal Slice-Convex Sobolev Interpolation

Combined two-dimensional $L^3$ Sobolev--trace interpolation theorem coupling `IsStarShapedSupport`
(from `PaperLib.Analysis.Sobolev.StarShapedSobolev.Trace`) and `IsOrthogonalSliceConvex` (from
`PaperLib.Analysis.Sobolev.StarShapedSobolev.SliceConvex`).

## Main declarations

* `TauCeti.PDE.integral_abs_pow_three_le_intermediate`: intermediate planar trace--gradient
  $L^3(\Omega)$ bound combining Rellich--Payne boundary trace control with Payne--Schaefer $L^4$
  slice interpolation.
* `TauCeti.PDE.integral_abs_pow_three_le_interpolation`: Young-parameterized $L^3(\Omega)$
  interpolation for `|V|^3` (valid for all $c_1 > 0$) on any planar Gauss--Green domain satisfying
  `IsStarShapedSupport` and `IsOrthogonalSliceConvex`.
* `TauCeti.PDE.integral_pow_three_le_interpolation`: signed variant of
  `integral_abs_pow_three_le_interpolation` for `V^3`.
* `TauCeti.PDE.starShapedSliceConvex_unitBall_witness`: positive non-vacuity witness on
  `unitBallNeumannDomain 2`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace TauCeti.PDE

open PaperLib.StarShapedSobolev

/-! ### Combined Planar $L^3$ Sobolev--Trace Interpolation -/

section CombinedPlanarL3

private lemma setIntegral_abs_mul_norm_grad_le_of_isStarShaped {D : GaussGreenBundle 2}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ₀ d : ℝ} (hD : IsStarShapedSupport D x₀ ρ₀ d)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure ≤
      Real.sqrt (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) *
        Real.sqrt (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure) := by
  rw [hD.interiorMeasure_eq]
  simpa only [sq_abs] using setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn hD.isOpen hD.isBounded
    hV.continuous.abs.continuousOn (contDiff_gradient (k := 0) hV).continuous.norm.continuousOn
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ norm_nonneg _)

/-- **Combined planar $L^3$ Sobolev--trace interpolation (intermediate form)**: on any
two-dimensional `GaussGreenBundle` satisfying `IsStarShapedSupport D x₀ ρ₀ d` and
`IsOrthogonalSliceConvex D b`, every $V \in C^1(\mathbb{R}^2)$ satisfies
$$
\int_\Omega |V|^3\,dx \le \frac{\sqrt{2}\,m_1}{3}\Bigl(\int_\Omega V^2\,dx\Bigr)^{3/2}
+ \frac{\sqrt{2}\,(m_2 - 1)}{2}\Bigl(\int_\Omega V^2\,dx\Bigr)^{1/2}
\int_\Omega |V|\,\|\nabla V\|\,dx
+ \frac{\sqrt{2}}{2}\Bigl(\int_\Omega V^2\,dx\Bigr)
\Bigl(\int_\Omega \|\nabla V\|^2\,dx\Bigr)^{1/2}.
$$ -/
theorem integral_abs_pow_three_le_intermediate {D : GaussGreenBundle 2}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ₀ d : ℝ} (hstar : IsStarShapedSupport D x₀ ρ₀ d)
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hslice : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    ∫ x in D.interiorSet, |V x| ^ 3 ∂D.interiorMeasure ≤
      (Real.sqrt 2 * starShapedM1 ρ₀ / 3) *
          (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) ^ (3 / 2 : ℝ) +
        (Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2) *
          Real.sqrt (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) *
          (∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure) +
        (Real.sqrt 2 / 2) * (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) *
          Real.sqrt (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure) := by
  let L2 := ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure
  let G2 := ∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure
  let VG := ∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure
  have hL2_nn : 0 ≤ L2 := by
    dsimp [L2]; rw [hstar.interiorMeasure_eq]
    exact setIntegral_nonneg hstar.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hsqrt_nn : 0 ≤ Real.sqrt L2 := Real.sqrt_nonneg L2
  have h_l3 := hslice.integral_abs_pow_three_le_sqrt_mul hV
  have h_l4 := hslice.sqrt_integral_pow_four_le_trace_add_grad hV
  have h_tr := integral_boundary_sq_le_m1_m2_abs hstar hV
  have h1 : Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) ≤
      (Real.sqrt 2 * starShapedM1 ρ₀ / 3) * L2 +
        (Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2) * VG +
        (Real.sqrt 2 / 2) * (Real.sqrt L2 * Real.sqrt G2) := by
    have htr_mul := mul_le_mul_of_nonneg_left h_tr (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 4)
    have hcomb := h_l4.trans (add_le_add_left htr_mul _)
    exact hcomb.trans_eq (by dsimp [L2, G2, VG]; ring)
  have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_nn
  have hpow : L2 * Real.sqrt L2 = L2 ^ (3 / 2 : ℝ) := by
    calc L2 * Real.sqrt L2
      _ = L2 ^ (1 : ℝ) * L2 ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = L2 ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hL2_nn (by norm_num)).symm
      _ = L2 ^ (3 / 2 : ℝ) := by norm_num
  have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2_nn
  refine h_l3.trans (h2.trans_eq ?_)
  calc ((Real.sqrt 2 * starShapedM1 ρ₀ / 3) * L2 +
          (Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2) * VG +
          (Real.sqrt 2 / 2) * (Real.sqrt L2 * Real.sqrt G2)) * Real.sqrt L2
    _ = (Real.sqrt 2 * starShapedM1 ρ₀ / 3) * (L2 * Real.sqrt L2) +
          (Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2) * Real.sqrt L2 * VG +
          (Real.sqrt 2 / 2) * (Real.sqrt L2 * Real.sqrt L2) * Real.sqrt G2 := by ring
    _ = (Real.sqrt 2 * starShapedM1 ρ₀ / 3) * L2 ^ (3 / 2 : ℝ) +
          (Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2) * Real.sqrt L2 * VG +
          (Real.sqrt 2 / 2) * L2 * Real.sqrt G2 := by rw [hpow, hsq]

/-- **Combined planar $L^3$ Sobolev--trace interpolation (Young-parameterized form for `|V|^3`)**:
on any two-dimensional `GaussGreenBundle` satisfying `IsStarShapedSupport D x₀ ρ₀ d` and
`IsOrthogonalSliceConvex D b`, for every $V \in C^1(\mathbb{R}^2)$ and every $c_1 > 0$,
$$
\int_\Omega |V|^3\,dx \le \frac{\sqrt{2}\,m_1}{3}\Bigl(\int_\Omega V^2\,dx\Bigr)^{3/2}
+ \frac{m_2^2 c_1}{16}\Bigl(\int_\Omega V^2\,dx\Bigr)^2
+ \frac{2}{c_1}\int_\Omega \|\nabla V\|^2\,dx.
$$ -/
theorem integral_abs_pow_three_le_interpolation {D : GaussGreenBundle 2}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ₀ d : ℝ} (hstar : IsStarShapedSupport D x₀ ρ₀ d)
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hslice : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∫ x in D.interiorSet, |V x| ^ 3 ∂D.interiorMeasure ≤
      (Real.sqrt 2 * starShapedM1 ρ₀ / 3) *
          (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) ^ (3 / 2 : ℝ) +
        (starShapedM2 ρ₀ d ^ 2 * c₁ / 16) *
          (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) ^ 2 +
        (2 / c₁) * ∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure := by
  let L2 := ∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure
  let G2 := ∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure
  have hL2_nn : 0 ≤ L2 := by
    dsimp [L2]; rw [hstar.interiorMeasure_eq]
    exact setIntegral_nonneg hstar.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hG2_nn : 0 ≤ G2 := by
    dsimp [G2]; rw [hstar.interiorMeasure_eq]
    exact setIntegral_nonneg hstar.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hm2_sub_nn : 0 ≤ starShapedM2 ρ₀ d - 1 := by
    have := one_le_starShapedM2 hstar.rho0_pos hstar.diamBound_nonneg
    linarith
  have hinterm := integral_abs_pow_three_le_intermediate hstar hslice hV
  have hcs := setIntegral_abs_mul_norm_grad_le_of_isStarShaped hstar hV
  have hVG_mul : Real.sqrt L2 *
        (∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure) ≤
      L2 * Real.sqrt G2 := by
    have h1 := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg L2)
    refine h1.trans_eq ?_
    dsimp only [L2, G2]
    rw [← mul_assoc, Real.mul_self_sqrt hL2_nn]
  have hcomb :
      (Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2) * Real.sqrt L2 *
          (∫ x in D.interiorSet, |V x| * ‖gradient V x‖ ∂D.interiorMeasure) +
        (Real.sqrt 2 / 2) * L2 * Real.sqrt G2 ≤
      (Real.sqrt 2 * starShapedM2 ρ₀ d / 2) * (L2 * Real.sqrt G2) := by
    have hcoeff : 0 ≤ Real.sqrt 2 * (starShapedM2 ρ₀ d - 1) / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hVG_mul hcoeff
    linarith [hm2_sub_nn]
  have hyoung : (Real.sqrt 2 * starShapedM2 ρ₀ d / 2) * (L2 * Real.sqrt G2) ≤
      (starShapedM2 ρ₀ d ^ 2 * c₁ / 16) * L2 ^ 2 + (2 / c₁) * G2 := by
    have hsq : 0 ≤ (starShapedM2 ρ₀ d * Real.sqrt c₁ / 4 * L2 -
        Real.sqrt (2 / c₁) * Real.sqrt G2) ^ 2 := sq_nonneg _
    have hc1_sq : Real.sqrt c₁ ^ 2 = c₁ := Real.sq_sqrt hc₁.le
    have h2c_sq : Real.sqrt (2 / c₁) ^ 2 = 2 / c₁ := Real.sq_sqrt (by positivity)
    have hG2_sq : Real.sqrt G2 ^ 2 = G2 := Real.sq_sqrt hG2_nn
    have hprod_rt : Real.sqrt c₁ * Real.sqrt (2 / c₁) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul hc₁.le, mul_div_cancel₀ _ hc₁.ne']
    have hexpand : (starShapedM2 ρ₀ d * Real.sqrt c₁ / 4 * L2 -
          Real.sqrt (2 / c₁) * Real.sqrt G2) ^ 2 =
        (starShapedM2 ρ₀ d ^ 2 * c₁ / 16) * L2 ^ 2 + (2 / c₁) * G2 -
          (Real.sqrt 2 * starShapedM2 ρ₀ d / 2) * (L2 * Real.sqrt G2) := by
      calc (starShapedM2 ρ₀ d * Real.sqrt c₁ / 4 * L2 -
            Real.sqrt (2 / c₁) * Real.sqrt G2) ^ 2
        _ = starShapedM2 ρ₀ d ^ 2 * (Real.sqrt c₁ ^ 2) / 16 * L2 ^ 2 +
              (Real.sqrt (2 / c₁) ^ 2) * (Real.sqrt G2 ^ 2) -
              (Real.sqrt c₁ * Real.sqrt (2 / c₁)) * starShapedM2 ρ₀ d / 2 *
                (L2 * Real.sqrt G2) := by ring
        _ = (starShapedM2 ρ₀ d ^ 2 * c₁ / 16) * L2 ^ 2 + (2 / c₁) * G2 -
              (Real.sqrt 2 * starShapedM2 ρ₀ d / 2) * (L2 * Real.sqrt G2) := by
            rw [hc1_sq, h2c_sq, hG2_sq, hprod_rt]
    linarith
  dsimp only [L2, G2] at hcomb hyoung ⊢
  linarith

/-- **Combined planar $L^3$ Sobolev--trace interpolation (signed `V^3` form)**:
for every $V \in C^1(\mathbb{R}^2)$ and $c_1 > 0$,
$\int_\Omega V^3\,dx \le \frac{\sqrt{2}\,m_1}{3}\bigl(\int_\Omega V^2\,dx\bigr)^{3/2}
+ \frac{m_2^2 c_1}{16}\bigl(\int_\Omega V^2\,dx\bigr)^2 + \frac{2}{c_1}\int_\Omega \|\nabla
V\|^2\,dx$. -/
theorem integral_pow_three_le_interpolation {D : GaussGreenBundle 2}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ₀ d : ℝ} (hstar : IsStarShapedSupport D x₀ ρ₀ d)
    {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hslice : IsOrthogonalSliceConvex D b)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∫ x in D.interiorSet, V x ^ 3 ∂D.interiorMeasure ≤
      (Real.sqrt 2 * starShapedM1 ρ₀ / 3) *
          (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) ^ (3 / 2 : ℝ) +
        (starShapedM2 ρ₀ d ^ 2 * c₁ / 16) *
          (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) ^ 2 +
        (2 / c₁) * ∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure := by
  have hle : ∫ x in D.interiorSet, V x ^ 3 ∂D.interiorMeasure ≤
      ∫ x in D.interiorSet, |V x| ^ 3 ∂D.interiorMeasure := by
    rw [hstar.interiorMeasure_eq]
    refine setIntegral_mono_on
      (hstar.integrableOn_interior_of_continuousOn (hV.continuous.pow 3).continuousOn)
      (hstar.integrableOn_interior_of_continuousOn (hV.continuous.abs.pow 3).continuousOn)
      hstar.isOpen.measurableSet fun x _ ↦ (le_abs_self _).trans (by rw [abs_pow])
  exact hle.trans (integral_abs_pow_three_le_interpolation hstar hslice hV hc₁)

/-- Positive witness on `unitBallNeumannDomain 2`: the planar unit disk satisfies both
`IsStarShapedSupport (unitBallNeumannDomain 2) 0 1 1` and `IsOrthogonalSliceConvex` along the
standard orthonormal basis, with `starShapedM1 1 = 3 / 2` and `starShapedM2 1 1 = 2`. -/
theorem starShapedSliceConvex_unitBall_witness :
    IsStarShapedSupport (unitBallNeumannDomain 2) 0 1 1 ∧
      IsOrthogonalSliceConvex (unitBallNeumannDomain 2) (EuclideanSpace.basisFun (Fin 2) ℝ) ∧
      starShapedM1 1 = 3 / 2 ∧ starShapedM2 1 1 = 2 := by
  refine ⟨isStarShapedSupport_unitBall (by norm_num),
    isOrthogonalSliceConvex_unitBall _, ?_, ?_⟩
  · rw [starShapedM1_apply]; norm_num
  · rw [starShapedM2_apply]; norm_num

end CombinedPlanarL3

end TauCeti.PDE

end
