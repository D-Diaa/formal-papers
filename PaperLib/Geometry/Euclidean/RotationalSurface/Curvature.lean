module

public import PaperLib.Geometry.Euclidean.RotationalSurface.Basic
public import Mathlib.Basic.Real.Sign

/-!
# Curvature Prescription and Mean–Gaussian Constraint for Rotational Surfaces

This module develops curvature prescription and the mean–Gaussian curvature constraint for
rotational surfaces $\sigma_\alpha : \mathbb{R}^2 \to \mathbb{R}^3$
(`PaperLib.RotationalSurface.rotationalSurface`,
`PaperLib.RotationalSurface.rotationalGraphSurface`), building on
`PaperLib.RotationalSurface.linearMomentum`
(`PaperLib.Geometry.Euclidean.RotationalSurface.Momentum`) and the extrinsic curvature formulas in
`PaperLib.Geometry.Euclidean.RotationalSurface.Basic`.

## Main declarations

* `PaperLib.RotationalSurface.eq_add_const_of_parallelCurvature_graph`,
  `PaperLib.RotationalSurface.eq_add_z_of_parallelCurvature_graph`,
  `PaperLib.RotationalSurface.prescribe_parallelCurvature`,
  `PaperLib.RotationalSurface.eq_const_of_abs_mul_parallelCurvature_eq_one`,
  `PaperLib.RotationalSurface.eq_const_of_abs_mul_parallelCurvature_eq_one_Ioo`: global quadrature
  reconstruction and uniqueness modulo vertical translations from prescribed parallel principal
  curvature $p(x)$ when $|x\,p(x)| < 1$, together with the horizontal-constancy obstruction when
  $|x\,p(x)| = 1$.
* `PaperLib.RotationalSurface.contDiffOn_linearMomentum_graph`,
  `PaperLib.RotationalSurface.linearMomentum_graph_eq_add_intervalIntegral_iff_meridianCurvature`,
  `PaperLib.RotationalSurface.exists_graph_meridianCurvature`: integral characterization and local
  $C^2$ graph existence for prescribed meridian principal curvature $k_{\mathrm{m}} = f(x)$.
* `PaperLib.RotationalSurface.mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature`
  (and its positive-$x$ specialization
  `mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature_of_pos`),
  `PaperLib.RotationalSurface.exists_graph_meanCurvature`: integral characterization and local $C^2$
  rotational graph existence for prescribed scalar mean curvature $H = f(x)$.
* `PaperLib.RotationalSurface.linearMomentum_graph_sq_eq_add_intervalIntegral_iff_gaussCurvature`,
  `PaperLib.RotationalSurface.exists_graph_gaussCurvature`: integral characterization and local
  $C^2$ rotational graph existence for prescribed Gaussian curvature $K_{\mathrm{G}} = f(x)$.
* `PaperLib.RotationalSurface.meanCurvaturePotential`,
  `PaperLib.RotationalSurface.gaussCurvaturePotential`,
  `PaperLib.RotationalSurface.meanCurvaturePotential_eq_half_mul_linearMomentum`,
  `PaperLib.RotationalSurface.gaussCurvaturePotential_eq_half_linearMomentum_sq`,
  `PaperLib.RotationalSurface.meanCurvaturePotential_sq_eq`,
  `PaperLib.RotationalSurface.hasDerivAt_meanCurvaturePotential_div_sq`,
  `PaperLib.RotationalSurface.gaussCurvature_eq_two_div_x_mul_deriv`,
  `PaperLib.RotationalSurface.mean_gauss_constraint`: potential functions $F(x)$ and $G(x)$ and the
  algebraic and differential constraint $F(x)^2 = \frac{x^2}{2} G(x)$,
  $K_{\mathrm{G}}(x) = \frac{2}{x}\frac{d}{dx}(F(x)^2 / x^2)$.

## References

* K. Kenmotsu, *Surfaces of revolution with prescribed mean curvature*, Tohoku Math. J. **32**
  (1980), 147–153, doi:10.2748/tmj/1178229688.
* W.-y. Hsiang, *Generalized rotational hypersurfaces of constant mean curvature in the Euclidean
  spaces. I*, J. Differential Geom. **17** (1982), 337–356, doi:10.4310/jdg/1214436924.
* M. L. Leite, *Rotational hypersurfaces of space forms with constant scalar curvature*,
  Manuscripta Math. **67** (1990), 285–304, doi:10.1007/bf02568434.
* A. Pressley, *Elementary Differential Geometry*, 2nd ed., Springer, 2010,
  doi:10.1007/978-1-84882-891-9.
* T. F. Banchoff and S. Lovett, *Differential Geometry of Curves and Surfaces*, 2nd ed., CRC
  Press, 2016, doi:10.1201/b18913.
-/

public section

open EuclideanGeometry Filter MeasureTheory ParametricSurface Set Topology WithLp
open scoped ContDiff

namespace PaperLib.RotationalSurface

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus and interval helpers -/

private lemma hasDerivAt_coord_zero {α : ℝ → ℝ²} {t : ℝ} (hα : DifferentiableAt ℝ α t) :
    HasDerivAt (fun u ↦ α u 0) (deriv α t 0) t :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
    hα.hasDerivAt

private lemma ne_zero_of_mem_Ioo_not_mem {a b x : ℝ} (h0 : (0 : ℝ) ∉ Ioo a b) (hx : x ∈ Ioo a b) :
    x ≠ 0 :=
  fun h ↦ h0 (h ▸ hx)

private lemma sign_sq_eq_one {x : ℝ} (hx : x ≠ 0) : Real.sign x * Real.sign x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private lemma sign_eq_sign_of_mem_Ioo {a b x₀ x : ℝ} (h0 : (0 : ℝ) ∉ Ioo a b)
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    (0 < x₀ ∧ 0 < x) ∨ (x₀ < 0 ∧ x < 0) := by
  rcases lt_or_gt_of_ne (ne_zero_of_mem_Ioo_not_mem h0 hx₀) with hx₀_neg | hx₀_pos
  · rcases lt_or_gt_of_ne (ne_zero_of_mem_Ioo_not_mem h0 hx) with hx_neg | hx_pos
    · exact Or.inr ⟨hx₀_neg, hx_neg⟩
    · exact absurd (ordConnected_Ioo.out hx₀ hx ⟨hx₀_neg.le, hx_pos.le⟩) h0
  · rcases lt_or_gt_of_ne (ne_zero_of_mem_Ioo_not_mem h0 hx) with hx_neg | hx_pos
    · exact absurd (ordConnected_Ioo.out hx hx₀ ⟨hx_neg.le, hx₀_pos.le⟩) h0
    · exact Or.inl ⟨hx₀_pos, hx_pos⟩

private lemma exists_subinterval_mem_Ioo {g : ℝ → ℝ} {U : Set ℝ} {a b x₀ : ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ Ioo a b) (hg : ContinuousOn g (Ioo a b)) (hg₀ : g x₀ ∈ U) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < x₀ ∧ x₀ < b' ∧ b' ≤ b ∧ ∀ x ∈ Ioo a' b', g x ∈ U := by
  have hnhds : Ioo a b ∩ g ⁻¹' U ∈ 𝓝 x₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hx₀)
      ((hg.continuousAt (isOpen_Ioo.mem_nhds hx₀)).preimage_mem_nhds (hU.mem_nhds hg₀))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨x₀ - ε / 2, x₀ + ε / 2, ?_, by linarith, by linarith, ?_, fun x hx ↦ ?_⟩
  · have ha' : x₀ - ε / 2 ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    exact (hball ha').1.1.le
  · have hb' : x₀ + ε / 2 ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    exact (hball hb').1.2.le
  · have hx_ball : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hball hx_ball).2

private lemma exists_subinterval_abs_lt_one {g : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hg : ContinuousOn g (Ioo a b)) (hg₀ : |g x₀| < 1) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < x₀ ∧ x₀ < b' ∧ b' ≤ b ∧ ∀ x ∈ Ioo a' b', |g x| < 1 := by
  simpa only [mem_Ioo, abs_lt] using
    exists_subinterval_mem_Ioo isOpen_Ioo hx₀ hg (abs_lt.mp hg₀)

private lemma intervalIntegral_hasDerivAt_right_of_continuousOn {f : ℝ → ℝ} {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) :
    HasDerivAt (fun t ↦ ∫ u in x₀..t, f u) (f x) x := by
  have hint : IntervalIntegrable f volume x₀ x :=
    (hf.mono (ordConnected_Ioo.uIcc_subset hx₀ hx)).intervalIntegrable
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf (μ := volume) x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hf.continuousAt (isOpen_Ioo.mem_nhds hx))

private lemma contDiffOn_one_const_add_intervalIntegral {f : ℝ → ℝ} {a b x₀ c : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) :
    ContDiffOn ℝ 1 (fun x ↦ c + ∫ u in x₀..x, f u) (Ioo a b) := by
  have hhas : ∀ x ∈ Ioo a b, HasDerivAt (fun t ↦ c + ∫ u in x₀..t, f u) (f x) x :=
    fun x hx ↦ by
      simpa using (intervalIntegral_hasDerivAt_right_of_continuousOn hx₀ hx hf).const_add c
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt,
    fun hω ↦ absurd hω (WithTop.coe_ne_top), ?_⟩
  exact contDiffOn_zero.mpr (hf.congr fun x hx ↦ (hhas x hx).deriv)

private lemma deriv_eq_iff_eq_add_intervalIntegral {g f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hg : DifferentiableOn ℝ g (Ioo a b)) (hf : ContinuousOn f (Ioo a b)) :
    (∀ x ∈ Ioo a b, deriv g x = f x) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo a b, g x = c + ∫ u in x₀..x, f u := by
  constructor
  · intro hderiv
    refine ⟨g x₀, fun x hx ↦ ?_⟩
    let G : ℝ → ℝ := fun t ↦ g x₀ + ∫ u in x₀..t, f u
    have hG_has : ∀ t ∈ Ioo a b, HasDerivAt G (f t) t := fun t ht ↦
      (intervalIntegral_hasDerivAt_right_of_continuousOn hx₀ ht hf).const_add (g x₀)
    have hconst : (g - G) x = (g - G) x₀ := by
      refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
        (hg.sub fun t ht ↦ (hG_has t ht).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ?_) hx hx₀
      rw [fderivWithin_of_isOpen isOpen_Ioo hy]
      ext
      have hgy := (hg.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
      simp [(hgy.sub (hG_has y hy)).deriv, hderiv y hy]
    simp only [Pi.sub_apply, G, intervalIntegral.integral_same, add_zero, sub_self] at hconst
    linarith
  · rintro ⟨c, hc⟩ x hx
    have hhas : HasDerivAt (fun t ↦ c + ∫ u in x₀..t, f u) (f x) x := by
      simpa using (intervalIntegral_hasDerivAt_right_of_continuousOn hx₀ hx hf).const_add c
    have hev : g =ᶠ[𝓝 x] fun t ↦ c + ∫ u in x₀..t, f u := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hc t ht
    exact (hhas.congr_of_eventuallyEq hev).deriv

private lemma contDiffAt_planarGraphCurve {n : WithTop ℕ∞} {z : ℝ → ℝ} {x : ℝ}
    (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (planarGraphCurve z) x := by
  have hfun : planarGraphCurve z = fun u ↦
      u • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        z u • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext u i
    fin_cases i <;> simp [planarGraphCurve_apply_zero, planarGraphCurve_apply_one,
      EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact (contDiff_id.contDiffAt.smul contDiffAt_const).add (hz.smul contDiffAt_const)

private lemma contDiffAt_and_reg_planarGraphCurve {z : ℝ → ℝ} {a b x : ℝ}
    (hz : ContDiffOn ℝ 2 z (Ioo a b)) (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 (planarGraphCurve z) x ∧ deriv (planarGraphCurve z) x ≠ 0 :=
  ⟨contDiffAt_planarGraphCurve (hz.contDiffAt (isOpen_Ioo.mem_nhds hx)),
    isRegularCurveOn_iff.mp (isRegularCurveOn_graph
      (fun u hu ↦ (hz.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hu)))
      x hx⟩

private lemma meanCurvature_graph_of_mem_Ioo {z : ℝ → ℝ} {a b x₀ : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    {p : ℝ²} (hp : p 0 ∈ Ioo a b) :
    meanCurvature (rotationalGraphSurface z) p =
      Real.sign x₀ *
        ((meridianCurvature (planarGraphCurve z) (p 0) +
          parallelCurvature (planarGraphCurve z) (p 0)) / 2) := by
  obtain ⟨hcd, hreg⟩ := contDiffAt_and_reg_planarGraphCurve hz hp
  rw [rotationalGraphSurface_eq_rotationalSurface]
  rcases sign_eq_sign_of_mem_Ioo h0 hx₀ hp with ⟨hx₀_pos, hx_pos⟩ | ⟨hx₀_neg, hx_neg⟩
  · rw [meanCurvature_rotationalSurface_of_pos hcd (by simpa using hx_pos) hreg,
      Real.sign_of_pos hx₀_pos, one_mul]
  · rw [meanCurvature_rotationalSurface_of_neg hcd (by simpa using hx_neg) hreg,
      Real.sign_of_neg hx₀_neg, neg_one_mul]

private lemma gaussCurvature_graph_of_mem_Ioo {z : ℝ → ℝ} {a b : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    {p : ℝ²} (hp : p 0 ∈ Ioo a b) :
    gaussCurvature (rotationalGraphSurface z) p =
      meridianCurvature (planarGraphCurve z) (p 0) *
        parallelCurvature (planarGraphCurve z) (p 0) := by
  obtain ⟨hcd, hreg⟩ := contDiffAt_and_reg_planarGraphCurve hz hp
  have hx_ne : planarGraphCurve z (p 0) 0 ≠ 0 := by simpa using ne_zero_of_mem_Ioo_not_mem h0 hp
  rw [rotationalGraphSurface_eq_rotationalSurface, gaussCurvature_rotationalSurface hcd hx_ne hreg]

/-! ### Section 1: Prescribing Parallel Curvature -/

/-- **Uniqueness for prescribed parallel curvature (height curves)**: if $0 \notin (a, b)$ and
$z_1, z_2$ are differentiable on $(a, b)$ with equal parallel principal curvature $p(x)$ on
$(a, b)$, then $z_2(x) = z_1(x) + z_0$ on $(a, b)$ for some constant $z_0 \in \mathbb{R}$. -/
theorem eq_add_const_of_parallelCurvature_graph {z₁ z₂ p : ℝ → ℝ} {a b : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b)
    (hz₁ : DifferentiableOn ℝ z₁ (Ioo a b)) (hz₂ : DifferentiableOn ℝ z₂ (Ioo a b))
    (hp₁ : ∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z₁) x = p x)
    (hp₂ : ∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z₂) x = p x) :
    ∃ z₀ : ℝ, ∀ x ∈ Ioo a b, z₂ x = z₁ x + z₀ := by
  refine eq_add_const_of_linearMomentum_graph hz₁ hz₂ fun x hx ↦ ?_
  have hx_ne : x ≠ 0 := ne_zero_of_mem_Ioo_not_mem h0 hx
  rw [linearMomentum_eq_mul_parallelCurvature (by simpa using hx_ne),
    linearMomentum_eq_mul_parallelCurvature (by simpa using hx_ne),
    planarGraphCurve_apply_zero, planarGraphCurve_apply_zero, hp₁ x hx, hp₂ x hx]

/-- **Uniqueness for prescribed parallel curvature (rotational surfaces)**: if $0 \notin (a, b)$
and $z_1, z_2$ are differentiable on $(a, b)$ with equal parallel principal curvature $p(x)$ on
$(a, b)$, then their rotational graph surfaces differ by a constant vertical translation
$(0, 0, z_0)$. -/
theorem eq_add_z_of_parallelCurvature_graph {z₁ z₂ p : ℝ → ℝ} {a b : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b)
    (hz₁ : DifferentiableOn ℝ z₁ (Ioo a b)) (hz₂ : DifferentiableOn ℝ z₂ (Ioo a b))
    (hp₁ : ∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z₁) x = p x)
    (hp₂ : ∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z₂) x = p x) :
    ∃ z₀ : ℝ, ∀ q : ℝ², q 0 ∈ Ioo a b →
      rotationalGraphSurface z₂ q =
        rotationalGraphSurface z₁ q + EuclideanSpace.single 2 z₀ := by
  obtain ⟨z₀, hz₀⟩ := eq_add_const_of_parallelCurvature_graph h0 hz₁ hz₂ hp₁ hp₂
  exact ⟨z₀, fun q hq ↦ by ext k; fin_cases k <;> simp [hz₀ (q 0) hq]⟩

/-- **Prescribing parallel curvature (existence and uniqueness)**: let $0 \notin (a, b)$,
$x_0 \in (a, b)$, and let $p$ be continuous on $(a, b)$ with $|x\,p(x)| < 1$ on $(a, b)$. Setting
$\mathcal{K}(x) := x\,p(x)$ and $z := \mathrm{quadratureHeight}\;\mathcal{K}\;x_0$, $z$ is $C^1$
(and differentiable) on $(a, b)$, has momentum $x\,p(x)$ and parallel curvature $p(x)$ on
$(a, b)$, and every other differentiable graph curve with parallel curvature $p$ on $(a, b)$
differs from $z$ (and its rotational graph surface) by a constant vertical translation. -/
theorem prescribe_parallelCurvature {p : ℝ → ℝ} {a b x₀ : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_lt : ∀ x ∈ Ioo a b, |x * p x| < 1) :
    let K : ℝ → ℝ := fun x ↦ x * p x
    let z : ℝ → ℝ := quadratureHeight K x₀
    ContDiffOn ℝ 1 z (Ioo a b) ∧
      DifferentiableOn ℝ z (Ioo a b) ∧
      (∀ x ∈ Ioo a b, linearMomentum (planarGraphCurve z) x = x * p x) ∧
      (∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z) x = p x) ∧
      ∀ z' : ℝ → ℝ, DifferentiableOn ℝ z' (Ioo a b) →
        (∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z') x = p x) →
        ∃ z₀ : ℝ, (∀ x ∈ Ioo a b, z' x = z x + z₀) ∧
          ∀ q : ℝ², q 0 ∈ Ioo a b →
            rotationalGraphSurface z' q =
              rotationalGraphSurface z q + EuclideanSpace.single 2 z₀ := by
  intro K z
  have hK_cont : ContinuousOn K (Ioo a b) := continuousOn_id.mul hp_cont
  have hK_cd : ContDiffOn ℝ ((0 : ℕ∞) : WithTop ℕ∞) K (Ioo a b) := contDiffOn_zero.mpr hK_cont
  have hz_cd : ContDiffOn ℝ 1 z (Ioo a b) := by
    simpa using contDiffOn_quadratureHeight hx₀ hK_cd hp_lt
  have hz_diff : DifferentiableOn ℝ z (Ioo a b) := hz_cd.differentiableOn one_ne_zero
  have hmom : ∀ x ∈ Ioo a b, linearMomentum (planarGraphCurve z) x = x * p x := fun x hx ↦
    linearMomentum_quadratureGraph hx₀ hx hK_cont hp_lt
  have hpar : ∀ x ∈ Ioo a b, parallelCurvature (planarGraphCurve z) x = p x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := ne_zero_of_mem_Ioo_not_mem h0 hx
    rw [parallelCurvature_def, hmom x hx, planarGraphCurve_apply_zero,
      mul_div_cancel_left₀ _ hx_ne]
  refine ⟨hz_cd, hz_diff, hmom, hpar, fun z' hz' hp' ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := eq_add_const_of_parallelCurvature_graph h0 hz_diff hz' hpar hp'
  exact ⟨z₀, hz₀, fun q hq ↦ by ext k; fin_cases k <;> simp [hz₀ (q 0) hq]⟩

/-- **Parallel-curvature obstruction ($|x\,p(x)| = 1$)**: on any convex set
$I \subseteq \mathbb{R}$, every regular differentiable generatrix curve $\alpha(t) = (x(t), z(t))$
satisfying $|x(t)\,p(x(t))| = 1$ and $k_{\mathrm{p}}(\alpha, t) = p(x(t))$ on $I$ has $x'(t) = 0$
on $I$, so $x$ is constant on $I$. -/
theorem eq_const_of_abs_mul_parallelCurvature_eq_one {I : Set ℝ} {α : ℝ → ℝ²} {p : ℝ → ℝ}
    (hI : Convex ℝ I) (hα : ∀ t ∈ I, DifferentiableAt ℝ α t) (hreg : isRegularCurveOn α I)
    (hp_eq : ∀ t ∈ I, |α t 0 * p (α t 0)| = 1)
    (hkp : ∀ t ∈ I, parallelCurvature α t = p (α t 0)) :
    (∀ t ∈ I, deriv (fun u ↦ α u 0) t = 0) ∧ ∀ t₁ ∈ I, ∀ t₂ ∈ I, α t₁ 0 = α t₂ 0 := by
  have hx' : ∀ t ∈ I, deriv (fun u ↦ α u 0) t = 0 := fun t ht ↦ by
    have hx_ne : α t 0 ≠ 0 := fun hx0 ↦ by
      have h1 := hp_eq t ht
      rw [hx0, zero_mul, abs_zero] at h1
      exact zero_ne_one h1
    have hmom_abs : |linearMomentum α t| = 1 := by
      rw [linearMomentum_eq_mul_parallelCurvature hx_ne, hkp t ht]
      exact hp_eq t ht
    have hcoord : deriv α t 0 = 0 :=
      (abs_linearMomentum_eq_one_iff (isRegularCurveOn_iff.mp hreg t ht)).mp hmom_abs
    rw [(hasDerivAt_coord_zero (hα t ht)).deriv, hcoord]
  have hconst_lt : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ → α t₁ 0 = α t₂ 0 := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    have hmem : ∀ u ∈ Icc t₁ t₂, u ∈ I := fun u hu ↦ hI.ordConnected.out ht₁ ht₂ hu
    have hcont : ContinuousOn (fun u ↦ α u 0) (Icc t₁ t₂) := fun u hu ↦
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.continuousAt.comp
        (hα u (hmem u hu)).continuousAt).continuousWithinAt
    have hderiv : ∀ u ∈ Ioo t₁ t₂, HasDerivAt (fun s ↦ α s 0) 0 u := fun u hu ↦ by
      have huI := hmem u (Ioo_subset_Icc_self hu)
      have hproj := hasDerivAt_coord_zero (hα u huI)
      have hz0 : deriv α u 0 = 0 := by rw [← hproj.deriv]; exact hx' u huI
      exact hz0 ▸ hproj
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u ↦ α u 0) (fun _ ↦ (0 : ℝ)) hlt
      hcont hderiv
    have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hnum : α t₂ 0 - α t₁ 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hsub
    linarith
  refine ⟨hx', fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hconst_lt t₁ ht₁ t₂ ht₂ hlt
  · rfl
  · exact (hconst_lt t₂ ht₂ t₁ ht₁ hgt).symm

/-- Open-interval variant of `eq_const_of_abs_mul_parallelCurvature_eq_one` matching the target
interval hypothesis $|x\,p(x)| = 1$ on $(a, b)$ and $x(I) \subseteq (a, b)$ on $I = (s, s')$. -/
theorem eq_const_of_abs_mul_parallelCurvature_eq_one_Ioo {α : ℝ → ℝ²} {p : ℝ → ℝ}
    {s s' a b : ℝ} (hα : DifferentiableOn ℝ α (Ioo s s')) (hreg : isRegularCurveOn α (Ioo s s'))
    (him : ∀ t ∈ Ioo s s', α t 0 ∈ Ioo a b) (hp_eq : ∀ x ∈ Ioo a b, |x * p x| = 1)
    (hkp : ∀ t ∈ Ioo s s', parallelCurvature α t = p (α t 0)) :
    (∀ t ∈ Ioo s s', deriv (fun u ↦ α u 0) t = 0) ∧
      ∀ t₁ ∈ Ioo s s', ∀ t₂ ∈ Ioo s s', α t₁ 0 = α t₂ 0 :=
  eq_const_of_abs_mul_parallelCurvature_eq_one (convex_Ioo s s')
    (fun _ ht ↦ hα.differentiableAt (isOpen_Ioo.mem_nhds ht)) hreg
    (fun t ht ↦ hp_eq (α t 0) (him t ht)) hkp

/-! ### Section 2: Prescribing Meridian, Mean, or Gaussian Curvature -/

/-- **Graph momentum regularity and derivative identity**: if $z$ is $C^2$ on $(a, b)$, then the
geometric linear momentum $K_\gamma(x) = \mathcal{K}_\gamma(x)$ of `planarGraphCurve z` is $C^1$
on $(a, b)$ and satisfies $K_\gamma'(x) = k_{\mathrm{m}}(\gamma, x)$ at every $x \in (a, b)$. -/
theorem contDiffOn_linearMomentum_graph {z : ℝ → ℝ} {a b : ℝ}
    (hz : ContDiffOn ℝ 2 z (Ioo a b)) :
    ContDiffOn ℝ 1 (linearMomentum (planarGraphCurve z)) (Ioo a b) ∧
      (∀ x ∈ Ioo a b,
        HasDerivAt (linearMomentum (planarGraphCurve z))
          (meridianCurvature (planarGraphCurve z) x) x) ∧
      (∀ x ∈ Ioo a b,
        deriv (linearMomentum (planarGraphCurve z)) x =
          meridianCurvature (planarGraphCurve z) x) := by
  have hz' : ContDiffOn ℝ 1 (deriv z) (Ioo a b) := by
    have hz_succ : ContDiffOn ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) z (Ioo a b) := hz
    exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hz_succ).2.2
  have heq : EqOn (linearMomentum (planarGraphCurve z))
      (fun x ↦ deriv z x / √(1 + deriv z x ^ 2)) (Ioo a b) := fun x hx ↦
    linearMomentum_graph ((hz.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hx))
  have hden_pos : ∀ x ∈ Ioo a b, 0 < 1 + deriv z x ^ 2 := fun _ _ ↦ by positivity
  have hsqrt : ContDiffOn ℝ 1 (fun x ↦ √(1 + deriv z x ^ 2)) (Ioo a b) :=
    (contDiffOn_const.add (hz'.pow 2)).sqrt fun x hx ↦ (hden_pos x hx).ne'
  have hK_cd : ContDiffOn ℝ 1 (linearMomentum (planarGraphCurve z)) (Ioo a b) :=
    (hz'.div hsqrt fun x hx ↦ (Real.sqrt_pos.mpr (hden_pos x hx)).ne').congr heq
  have hhas : ∀ x ∈ Ioo a b,
      HasDerivAt (linearMomentum (planarGraphCurve z))
        (meridianCurvature (planarGraphCurve z) x) x := fun x hx ↦ by
    obtain ⟨hcd, hreg⟩ := contDiffAt_and_reg_planarGraphCurve hz hx
    have hdz : DifferentiableAt ℝ z x :=
      (hz.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
    simpa [deriv_planarGraphCurve hdz, ← meridianCurvature_def] using
      hasDerivAt_linearMomentum hcd hreg
  exact ⟨hK_cd, hhas, fun x hx ↦ (hhas x hx).deriv⟩

private lemma continuousOn_meridianCurvature_graph {z : ℝ → ℝ} {a b : ℝ}
    (hz : ContDiffOn ℝ 2 z (Ioo a b)) :
    ContinuousOn (meridianCurvature (planarGraphCurve z)) (Ioo a b) := by
  obtain ⟨hK_cd, _, hK_deriv⟩ := contDiffOn_linearMomentum_graph hz
  have hK_succ : ContDiffOn ℝ ((0 : ℕ∞) + 1 : WithTop ℕ∞)
      (linearMomentum (planarGraphCurve z)) (Ioo a b) := hK_cd
  have hd_cont : ContinuousOn (deriv (linearMomentum (planarGraphCurve z))) (Ioo a b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hK_succ).2.2.continuousOn
  exact hd_cont.congr fun x hx ↦ (hK_deriv x hx).symm

/-- **Integral characterization of prescribed meridian curvature**: for $x_0 \in (a, b)$,
continuous $f$ on $(a, b)$, and $C^2$ graph height $z$ on $(a, b)$, `planarGraphCurve z` has
meridian curvature $f$ on $(a, b)$ if and only if
$\mathcal{K}_\gamma(x) = c + \int_{x_0}^x f(u)\,du$ on $(a, b)$ for some constant
$c \in \mathbb{R}$. -/
theorem linearMomentum_graph_eq_add_intervalIntegral_iff_meridianCurvature
    {z f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) (hz : ContDiffOn ℝ 2 z (Ioo a b)) :
    (∀ x ∈ Ioo a b, meridianCurvature (planarGraphCurve z) x = f x) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo a b, linearMomentum (planarGraphCurve z) x = c + ∫ u in x₀..x, f u := by
  obtain ⟨hK_cd, _, hK_deriv⟩ := contDiffOn_linearMomentum_graph hz
  rw [← deriv_eq_iff_eq_add_intervalIntegral hx₀ (hK_cd.differentiableOn one_ne_zero) hf]
  exact ⟨fun h x hx ↦ (hK_deriv x hx).trans (h x hx),
    fun h x hx ↦ (hK_deriv x hx).symm.trans (h x hx)⟩

/-- **Local existence for prescribed meridian curvature**: for $x_0 \in (a, b)$, continuous $f$ on
$(a, b)$, and $|c| < 1$, there exists an open subinterval $(a', b') \subseteq (a, b)$ containing
$x_0$ and a $C^2$ graph height $z$ on $(a', b')$ with geometric linear momentum
$c + \int_{x_0}^x f(u)\,du$ and meridian curvature $f(x)$ on $(a', b')$. -/
theorem exists_graph_meridianCurvature {f : ℝ → ℝ} {a b x₀ c : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) (hc : |c| < 1) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < x₀ ∧ x₀ < b' ∧ b' ≤ b ∧
      ∃ z : ℝ → ℝ, ContDiffOn ℝ 2 z (Ioo a' b') ∧
        (∀ x ∈ Ioo a' b', linearMomentum (planarGraphCurve z) x = c + ∫ u in x₀..x, f u) ∧
        ∀ x ∈ Ioo a' b', meridianCurvature (planarGraphCurve z) x = f x := by
  let K : ℝ → ℝ := fun x ↦ c + ∫ u in x₀..x, f u
  have hK_cd : ContDiffOn ℝ 1 K (Ioo a b) := contDiffOn_one_const_add_intervalIntegral hx₀ hf
  have hK0 : |K x₀| < 1 := by simpa [K] using hc
  obtain ⟨a', b', ha', hax₀, hx₀b, hb', hK_lt⟩ :=
    exists_subinterval_abs_lt_one hx₀ hK_cd.continuousOn hK0
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha' hb'
  have hx₀' : x₀ ∈ Ioo a' b' := ⟨hax₀, hx₀b⟩
  let z : ℝ → ℝ := quadratureHeight K x₀
  have hz_cd : ContDiffOn ℝ 2 z (Ioo a' b') :=
    contDiffOn_quadratureHeight hx₀' (hK_cd.mono hsub) hK_lt
  have hmom : ∀ x ∈ Ioo a' b', linearMomentum (planarGraphCurve z) x = c + ∫ u in x₀..x, f u :=
    fun x hx ↦ linearMomentum_quadratureGraph hx₀' hx (hK_cd.mono hsub).continuousOn hK_lt
  have hkm : ∀ x ∈ Ioo a' b', meridianCurvature (planarGraphCurve z) x = f x :=
    (linearMomentum_graph_eq_add_intervalIntegral_iff_meridianCurvature hx₀' (hf.mono hsub)
      hz_cd).mpr ⟨c, hmom⟩
  exact ⟨a', b', ha', hax₀, hx₀b, hb', z, hz_cd, hmom, hkm⟩

/-- **Integral characterization of prescribed scalar mean curvature**: for $0 \notin (a, b)$,
$x_0 \in (a, b)$, continuous $f$ on $(a, b)$, and $C^2$ graph height $z$ on $(a, b)$,
`rotationalGraphSurface z` has scalar mean curvature $H(p) = f(p_0)$ whenever $p_0 \in (a, b)$
if and only if $x\,\mathcal{K}_\gamma(x) = c + 2\,\mathrm{sgn}(x_0) \int_{x_0}^x u\,f(u)\,du$
on $(a, b)$ for some constant $c \in \mathbb{R}$. -/
theorem mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature
    {z f : ℝ → ℝ} {a b x₀ : ℝ} (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) (hz : ContDiffOn ℝ 2 z (Ioo a b)) :
    (∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = f (p 0)) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo a b,
        x * linearMomentum (planarGraphCurve z) x =
          c + 2 * Real.sign x₀ * ∫ u in x₀..x, u * f u := by
  obtain ⟨hK_cd, hK_has, _⟩ := contDiffOn_linearMomentum_graph hz
  let K : ℝ → ℝ := linearMomentum (planarGraphCurve z)
  let M : ℝ → ℝ := fun x ↦ x * K x
  have hM_diff : DifferentiableOn ℝ M (Ioo a b) :=
    differentiableOn_id.mul (hK_cd.differentiableOn one_ne_zero)
  have hM_deriv : ∀ x ∈ Ioo a b,
      deriv M x =
        2 * Real.sign x₀ * (x * meanCurvature (rotationalGraphSurface z) (toLp 2 ![x, 0])) :=
    fun x hx ↦ by
      have hx_ne : x ≠ 0 := ne_zero_of_mem_Ioo_not_mem h0 hx
      have hmul : HasDerivAt M (1 * K x + x * meridianCurvature (planarGraphCurve z) x) x :=
        (hasDerivAt_id x).mul (hK_has x hx)
      have hH := meanCurvature_graph_of_mem_Ioo h0 hx₀ hz (p := toLp 2 ![x, 0]) (by simpa using hx)
      have hsign_sq := sign_sq_eq_one (ne_zero_of_mem_Ioo_not_mem h0 hx₀)
      rw [hmul.deriv]
      simp only [Matrix.cons_val_zero] at hH
      rw [hH, parallelCurvature_def, planarGraphCurve_apply_zero]
      have hcalc : 1 * K x + x * meridianCurvature (planarGraphCurve z) x =
          x * (meridianCurvature (planarGraphCurve z) x + K x / x) := by
        field_simp [hx_ne]; ring
      rw [hcalc]
      linear_combination -(x * (meridianCurvature (planarGraphCurve z) x + K x / x)) * hsign_sq
  have huf_cont : ContinuousOn (fun u ↦ 2 * Real.sign x₀ * (u * f u)) (Ioo a b) :=
    continuousOn_const.mul (continuousOn_id.mul hf)
  have hiff := deriv_eq_iff_eq_add_intervalIntegral hx₀ hM_diff huf_cont
  have hint_eq : ∀ c : ℝ,
      (∀ x ∈ Ioo a b, M x = c + ∫ u in x₀..x, 2 * Real.sign x₀ * (u * f u)) ↔
        (∀ x ∈ Ioo a b, x * K x = c + 2 * Real.sign x₀ * ∫ u in x₀..x, u * f u) := fun c ↦
    forall₂_congr fun x _ ↦ by rw [intervalIntegral.integral_const_mul]
  constructor
  · intro hH
    refine (exists_congr hint_eq).mp (hiff.mp fun x hx ↦ ?_)
    have hH_x := hH (toLp 2 ![x, 0]) (by simpa using hx)
    simp only [Matrix.cons_val_zero] at hH_x
    rw [hM_deriv x hx, hH_x]
  · rintro ⟨c, hc⟩ p hp
    have hder := hiff.mpr ⟨c, (hint_eq c).mpr hc⟩ (p 0) hp
    have hH_p : meanCurvature (rotationalGraphSurface z) p =
        meanCurvature (rotationalGraphSurface z) (toLp 2 ![p 0, 0]) := by
      rw [meanCurvature_graph_of_mem_Ioo h0 hx₀ hz hp,
        meanCurvature_graph_of_mem_Ioo h0 hx₀ hz (by simpa using hp)]
      simp
    rw [hM_deriv (p 0) hp, ← hH_p] at hder
    have hx₀_ne : Real.sign x₀ ≠ 0 := left_ne_zero_of_mul_eq_one
      (sign_sq_eq_one (ne_zero_of_mem_Ioo_not_mem h0 hx₀))
    have hcoeff : 2 * Real.sign x₀ * p 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hx₀_ne) (ne_zero_of_mem_Ioo_not_mem h0 hp)
    exact mul_left_cancel₀ hcoeff (by linarith)

/-- Positive-half-plane convenience variant of
`mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature` for $0 \le a$ (so
$\mathrm{sgn}(x_0) = 1$). -/
theorem mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature_of_pos
    {z f : ℝ → ℝ} {a b x₀ : ℝ} (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) (hz : ContDiffOn ℝ 2 z (Ioo a b)) :
    (∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = f (p 0)) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo a b,
        x * linearMomentum (planarGraphCurve z) x = c + 2 * ∫ u in x₀..x, u * f u := by
  have h0 : (0 : ℝ) ∉ Ioo a b := fun h ↦ lt_irrefl 0 (ha.trans_lt h.1)
  have hsign : Real.sign x₀ = 1 := Real.sign_of_pos (ha.trans_lt hx₀.1)
  simpa [hsign] using
    mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature h0 hx₀ hf hz

/-- **Local existence for prescribed scalar mean curvature**: for $0 \notin (a, b)$,
$x_0 \in (a, b)$, continuous $f$ on $(a, b)$, and $|c / x_0| < 1$, there exists an open subinterval
$(a', b') \subseteq (a, b)$ containing $x_0$ and a $C^2$ graph height $z$ on $(a', b')$ with
$x\,\mathcal{K}_\gamma(x) = c + 2\,\mathrm{sgn}(x_0) \int_{x_0}^x u\,f(u)\,du$ and scalar mean
curvature $f(p_0)$ whenever $p_0 \in (a', b')$. -/
theorem exists_graph_meanCurvature {f : ℝ → ℝ} {a b x₀ c : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b))
    (hc : |c / x₀| < 1) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < x₀ ∧ x₀ < b' ∧ b' ≤ b ∧
      ∃ z : ℝ → ℝ, ContDiffOn ℝ 2 z (Ioo a' b') ∧
        (∀ x ∈ Ioo a' b',
          x * linearMomentum (planarGraphCurve z) x =
            c + 2 * Real.sign x₀ * ∫ u in x₀..x, u * f u) ∧
        ∀ p : ℝ², p 0 ∈ Ioo a' b' → meanCurvature (rotationalGraphSurface z) p = f (p 0) := by
  let N : ℝ → ℝ := fun x ↦ c + ∫ u in x₀..x, 2 * Real.sign x₀ * (u * f u)
  let K : ℝ → ℝ := fun x ↦ N x / x
  have huf_cont : ContinuousOn (fun u ↦ 2 * Real.sign x₀ * (u * f u)) (Ioo a b) :=
    continuousOn_const.mul (continuousOn_id.mul hf)
  have hN_cd : ContDiffOn ℝ 1 N (Ioo a b) := contDiffOn_one_const_add_intervalIntegral hx₀ huf_cont
  have hK_cd : ContDiffOn ℝ 1 K (Ioo a b) :=
    hN_cd.div contDiff_id.contDiffOn fun x hx ↦ ne_zero_of_mem_Ioo_not_mem h0 hx
  have hK0 : |K x₀| < 1 := by simpa [K, N] using hc
  obtain ⟨a', b', ha', hax₀, hx₀b, hb', hK_lt⟩ :=
    exists_subinterval_abs_lt_one hx₀ hK_cd.continuousOn hK0
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha' hb'
  have hx₀' : x₀ ∈ Ioo a' b' := ⟨hax₀, hx₀b⟩
  have h0' : (0 : ℝ) ∉ Ioo a' b' := fun h ↦ h0 (hsub h)
  let z : ℝ → ℝ := quadratureHeight K x₀
  have hz_cd : ContDiffOn ℝ 2 z (Ioo a' b') :=
    contDiffOn_quadratureHeight hx₀' (hK_cd.mono hsub) hK_lt
  have hmom : ∀ x ∈ Ioo a' b',
      x * linearMomentum (planarGraphCurve z) x =
        c + 2 * Real.sign x₀ * ∫ u in x₀..x, u * f u := fun x hx ↦ by
    rw [linearMomentum_quadratureGraph hx₀' hx (hK_cd.mono hsub).continuousOn hK_lt]
    have hx_ne : x ≠ 0 := ne_zero_of_mem_Ioo_not_mem h0' hx
    dsimp [K, N]
    rw [mul_div_cancel₀ _ hx_ne, intervalIntegral.integral_const_mul]
  have hH : ∀ p : ℝ², p 0 ∈ Ioo a' b' → meanCurvature (rotationalGraphSurface z) p = f (p 0) :=
    (mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature h0' hx₀' (hf.mono hsub)
      hz_cd).mpr ⟨c, hmom⟩
  exact ⟨a', b', ha', hax₀, hx₀b, hb', z, hz_cd, hmom, hH⟩

/-- **Integral characterization of prescribed Gaussian curvature**: for $0 \notin (a, b)$,
$x_0 \in (a, b)$, continuous $f$ on $(a, b)$, and $C^2$ graph height $z$ on $(a, b)$,
`rotationalGraphSurface z` has Gaussian curvature $K_{\mathrm{G}}(p) = f(p_0)$ whenever
$p_0 \in (a, b)$ if and only if $\mathcal{K}_\gamma(x)^2 = c + 2 \int_{x_0}^x u\,f(u)\,du$ on
$(a, b)$ for some constant $c \in \mathbb{R}$. -/
theorem linearMomentum_graph_sq_eq_add_intervalIntegral_iff_gaussCurvature
    {z f : ℝ → ℝ} {a b x₀ : ℝ} (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) (hz : ContDiffOn ℝ 2 z (Ioo a b)) :
    (∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = f (p 0)) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo a b,
        linearMomentum (planarGraphCurve z) x ^ 2 = c + 2 * ∫ u in x₀..x, u * f u := by
  obtain ⟨hK_cd, hK_has, _⟩ := contDiffOn_linearMomentum_graph hz
  let K : ℝ → ℝ := linearMomentum (planarGraphCurve z)
  let M : ℝ → ℝ := fun x ↦ K x ^ 2
  have hM_diff : DifferentiableOn ℝ M (Ioo a b) := (hK_cd.differentiableOn one_ne_zero).pow 2
  have hM_deriv : ∀ x ∈ Ioo a b,
      deriv M x = 2 * (x * gaussCurvature (rotationalGraphSurface z) (toLp 2 ![x, 0])) :=
    fun x hx ↦ by
      have hx_ne : x ≠ 0 := ne_zero_of_mem_Ioo_not_mem h0 hx
      have hsq : HasDerivAt M (2 * K x ^ (2 - 1) * meridianCurvature (planarGraphCurve z) x) x :=
        (hK_has x hx).pow 2
      have hKG := gaussCurvature_graph_of_mem_Ioo h0 hz (p := toLp 2 ![x, 0]) (by simpa using hx)
      simp only [Matrix.cons_val_zero, parallelCurvature_def, planarGraphCurve_apply_zero] at hKG
      rw [hsq.deriv, hKG]
      simp only [Nat.reduceSub, pow_one]
      field_simp [hx_ne]
      dsimp [K]
      ring
  have huf_cont : ContinuousOn (fun u ↦ 2 * (u * f u)) (Ioo a b) :=
    continuousOn_const.mul (continuousOn_id.mul hf)
  have hiff := deriv_eq_iff_eq_add_intervalIntegral hx₀ hM_diff huf_cont
  have hint_eq : ∀ c : ℝ,
      (∀ x ∈ Ioo a b, M x = c + ∫ u in x₀..x, 2 * (u * f u)) ↔
        (∀ x ∈ Ioo a b, K x ^ 2 = c + 2 * ∫ u in x₀..x, u * f u) := fun c ↦
    forall₂_congr fun x _ ↦ by rw [intervalIntegral.integral_const_mul]
  constructor
  · intro hKG
    refine (exists_congr hint_eq).mp (hiff.mp fun x hx ↦ ?_)
    have hKG_x := hKG (toLp 2 ![x, 0]) (by simpa using hx)
    simp only [Matrix.cons_val_zero] at hKG_x
    rw [hM_deriv x hx, hKG_x]
  · rintro ⟨c, hc⟩ p hp
    have hder := hiff.mpr ⟨c, (hint_eq c).mpr hc⟩ (p 0) hp
    have hKG_p : gaussCurvature (rotationalGraphSurface z) p =
        gaussCurvature (rotationalGraphSurface z) (toLp 2 ![p 0, 0]) := by
      rw [gaussCurvature_graph_of_mem_Ioo h0 hz hp,
        gaussCurvature_graph_of_mem_Ioo h0 hz (by simpa using hp)]
      simp
    rw [hM_deriv (p 0) hp, ← hKG_p] at hder
    have hcoeff : 2 * p 0 ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_mem_Ioo_not_mem h0 hp)
    exact mul_left_cancel₀ hcoeff (by linarith)

/-- **Local existence for prescribed Gaussian curvature**: for $0 \notin (a, b)$,
$x_0 \in (a, b)$, continuous $f$ on $(a, b)$, and $c \in (0, 1)$, there exists an open subinterval
$(a', b') \subseteq (a, b)$ containing $x_0$ and a $C^2$ graph height $z$ on $(a', b')$ with
$\mathcal{K}_\gamma(x)^2 = c + 2 \int_{x_0}^x u\,f(u)\,du$ and Gaussian curvature $f(p_0)$
whenever $p_0 \in (a', b')$. -/
theorem exists_graph_gaussCurvature {f : ℝ → ℝ} {a b x₀ c : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b))
    (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < x₀ ∧ x₀ < b' ∧ b' ≤ b ∧
      ∃ z : ℝ → ℝ, ContDiffOn ℝ 2 z (Ioo a' b') ∧
        (∀ x ∈ Ioo a' b',
          linearMomentum (planarGraphCurve z) x ^ 2 = c + 2 * ∫ u in x₀..x, u * f u) ∧
        ∀ p : ℝ², p 0 ∈ Ioo a' b' → gaussCurvature (rotationalGraphSurface z) p = f (p 0) := by
  let Φ : ℝ → ℝ := fun x ↦ c + ∫ u in x₀..x, 2 * (u * f u)
  let K : ℝ → ℝ := fun x ↦ √(Φ x)
  have huf_cont : ContinuousOn (fun u ↦ 2 * (u * f u)) (Ioo a b) :=
    continuousOn_const.mul (continuousOn_id.mul hf)
  have hΦ_cd : ContDiffOn ℝ 1 Φ (Ioo a b) := contDiffOn_one_const_add_intervalIntegral hx₀ huf_cont
  have hΦ0 : Φ x₀ ∈ Ioo (0 : ℝ) 1 := by simpa [Φ] using ⟨hc₀, hc₁⟩
  obtain ⟨a', b', ha', hax₀, hx₀b, hb', hΦ_mem⟩ :=
    exists_subinterval_mem_Ioo isOpen_Ioo hx₀ hΦ_cd.continuousOn hΦ0
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha' hb'
  have hx₀' : x₀ ∈ Ioo a' b' := ⟨hax₀, hx₀b⟩
  have h0' : (0 : ℝ) ∉ Ioo a' b' := fun h ↦ h0 (hsub h)
  have hK_cd : ContDiffOn ℝ 1 K (Ioo a' b') :=
    (hΦ_cd.mono hsub).sqrt fun x hx ↦ (hΦ_mem x hx).1.ne'
  have hK_lt : ∀ x ∈ Ioo a' b', |K x| < 1 := fun x hx ↦ by
    have hnonneg : 0 ≤ K x := Real.sqrt_nonneg _
    have hsq : K x ^ 2 = Φ x := Real.sq_sqrt (hΦ_mem x hx).1.le
    have hlt1 : K x < 1 := by nlinarith [(hΦ_mem x hx).2]
    exact abs_lt.mpr ⟨by linarith, hlt1⟩
  let z : ℝ → ℝ := quadratureHeight K x₀
  have hz_cd : ContDiffOn ℝ 2 z (Ioo a' b') := contDiffOn_quadratureHeight hx₀' hK_cd hK_lt
  have hmom_sq : ∀ x ∈ Ioo a' b',
      linearMomentum (planarGraphCurve z) x ^ 2 = c + 2 * ∫ u in x₀..x, u * f u :=
    fun x hx ↦ by
      rw [linearMomentum_quadratureGraph hx₀' hx hK_cd.continuousOn hK_lt]
      dsimp [K]
      rw [Real.sq_sqrt (hΦ_mem x hx).1.le]
      dsimp [Φ]
      rw [intervalIntegral.integral_const_mul]
  have hKG : ∀ p : ℝ², p 0 ∈ Ioo a' b' → gaussCurvature (rotationalGraphSurface z) p = f (p 0) :=
    (linearMomentum_graph_sq_eq_add_intervalIntegral_iff_gaussCurvature h0' hx₀' (hf.mono hsub)
      hz_cd).mpr ⟨c, hmom_sq⟩
  exact ⟨a', b', ha', hax₀, hx₀b, hb', z, hz_cd, hmom_sq, hKG⟩

/-! ### Section 3: Mean–Gaussian Curvature Constraint -/

/-- The integrated mean-curvature potential
$F(x) = \frac{1}{2} x_0 \mathcal{K}_\gamma(x_0) + \int_{x_0}^x u\,H(u)\,du$. -/
def meanCurvaturePotential (z H : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x₀ * linearMomentum (planarGraphCurve z) x₀ + ∫ u in x₀..x, u * H u

/-- Definitional unfolding of `PaperLib.RotationalSurface.meanCurvaturePotential`. -/
lemma meanCurvaturePotential_def (z H : ℝ → ℝ) (x₀ x : ℝ) :
    meanCurvaturePotential z H x₀ x =
      (1 / 2 : ℝ) * x₀ * linearMomentum (planarGraphCurve z) x₀ + ∫ u in x₀..x, u * H u := by rfl

/-- Evaluation of `PaperLib.RotationalSurface.meanCurvaturePotential` at its base point $x_0$. -/
@[simp, grind =]
lemma meanCurvaturePotential_self (z H : ℝ → ℝ) (x₀ : ℝ) :
    meanCurvaturePotential z H x₀ x₀ =
      (1 / 2 : ℝ) * x₀ * linearMomentum (planarGraphCurve z) x₀ := by
  simp [meanCurvaturePotential_def]

/-- The integrated Gaussian-curvature potential
$G(x) = \frac{1}{2} \mathcal{K}_\gamma(x_0)^2 + \int_{x_0}^x u\,K_{\mathrm{G}}(u)\,du$. -/
def gaussCurvaturePotential (z K_G : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * linearMomentum (planarGraphCurve z) x₀ ^ 2 + ∫ u in x₀..x, u * K_G u

/-- Definitional unfolding of `PaperLib.RotationalSurface.gaussCurvaturePotential`. -/
lemma gaussCurvaturePotential_def (z K_G : ℝ → ℝ) (x₀ x : ℝ) :
    gaussCurvaturePotential z K_G x₀ x =
      (1 / 2 : ℝ) * linearMomentum (planarGraphCurve z) x₀ ^ 2 + ∫ u in x₀..x, u * K_G u := by rfl

/-- Evaluation of `PaperLib.RotationalSurface.gaussCurvaturePotential` at its base point $x_0$. -/
@[simp, grind =]
lemma gaussCurvaturePotential_self (z K_G : ℝ → ℝ) (x₀ : ℝ) :
    gaussCurvaturePotential z K_G x₀ x₀ =
      (1 / 2 : ℝ) * linearMomentum (planarGraphCurve z) x₀ ^ 2 := by
  simp [gaussCurvaturePotential_def]

private lemma continuousOn_meanCurvature_profile {z H : ℝ → ℝ} {a b x₀ : ℝ}
    (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hH : ∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = H (p 0)) :
    ContinuousOn H (Ioo a b) := by
  have h0 : (0 : ℝ) ∉ Ioo a b := fun h ↦ lt_irrefl 0 (ha.trans_lt h.1)
  obtain ⟨hK_cd, _, _⟩ := contDiffOn_linearMomentum_graph hz
  have hkm_cont := continuousOn_meridianCurvature_graph hz
  have hK_cont := hK_cd.continuousOn
  have heq : EqOn
      (fun x ↦ (meridianCurvature (planarGraphCurve z) x +
        linearMomentum (planarGraphCurve z) x / x) / 2)
      H (Ioo a b) := fun x hx ↦ by
    have hH_x := hH (toLp 2 ![x, 0]) (by simpa using hx)
    simp only [Matrix.cons_val_zero] at hH_x
    rw [← hH_x, meanCurvature_graph_of_mem_Ioo h0 hx₀ hz (p := toLp 2 ![x, 0]) (by simpa using hx),
      Real.sign_of_pos (ha.trans_lt hx₀.1), one_mul, parallelCurvature_def,
      planarGraphCurve_apply_zero]
    simp
  exact ((hkm_cont.add (hK_cont.div continuousOn_id
    fun x hx ↦ (ha.trans_lt hx.1).ne')).div_const 2).congr heq.symm

private lemma continuousOn_gaussCurvature_profile {z K_G : ℝ → ℝ} {a b : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hKG : ∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = K_G (p 0)) :
    ContinuousOn K_G (Ioo a b) := by
  obtain ⟨hK_cd, _, _⟩ := contDiffOn_linearMomentum_graph hz
  have hkm_cont := continuousOn_meridianCurvature_graph hz
  have hK_cont := hK_cd.continuousOn
  have heq : EqOn
      (fun x ↦ meridianCurvature (planarGraphCurve z) x *
        (linearMomentum (planarGraphCurve z) x / x))
      K_G (Ioo a b) := fun x hx ↦ by
    have hKG_x := hKG (toLp 2 ![x, 0]) (by simpa using hx)
    simp only [Matrix.cons_val_zero] at hKG_x
    rw [← hKG_x, gaussCurvature_graph_of_mem_Ioo h0 hz (p := toLp 2 ![x, 0]) (by simpa using hx),
      parallelCurvature_def, planarGraphCurve_apply_zero]
    simp
  exact (hkm_cont.mul (hK_cont.div continuousOn_id
    fun x hx ↦ ne_zero_of_mem_Ioo_not_mem h0 hx)).congr heq.symm

/-- **Mean-curvature potential identity**: for $0 \le a$, $x_0 \in (a, b)$, and a $C^2$ graph
curve $z$ on $(a, b)$ whose rotational surface has scalar mean curvature $H(p_0)$, the potential
$F(x) = \mathrm{meanCurvaturePotential}\;z\;H\;x_0\;x$ equals
$\frac{1}{2} x\,\mathcal{K}_\gamma(x)$ for every $x \in (a, b)$. -/
theorem meanCurvaturePotential_eq_half_mul_linearMomentum {z H : ℝ → ℝ} {a b x₀ : ℝ}
    (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hH : ∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = H (p 0)) :
    ∀ x ∈ Ioo a b,
      meanCurvaturePotential z H x₀ x =
        (1 / 2 : ℝ) * x * linearMomentum (planarGraphCurve z) x := by
  have hH_cont := continuousOn_meanCurvature_profile ha hx₀ hz hH
  obtain ⟨c, hc⟩ :=
    (mul_linearMomentum_graph_eq_add_intervalIntegral_iff_meanCurvature_of_pos ha hx₀ hH_cont
      hz).mp hH
  have hc₀ : x₀ * linearMomentum (planarGraphCurve z) x₀ = c := by
    simpa using hc x₀ hx₀
  intro x hx
  have hx_eq := hc x hx
  rw [← hc₀] at hx_eq
  rw [meanCurvaturePotential_def]
  linarith

/-- **Gaussian-curvature potential identity**: for $0 \notin (a, b)$, $x_0 \in (a, b)$, and a $C^2$
graph curve $z$ on $(a, b)$ whose rotational surface has Gaussian curvature $K_{\mathrm{G}}(p_0)$,
the potential $G(x) = \mathrm{gaussCurvaturePotential}\;z\;K_{\mathrm{G}}\;x_0\;x$ equals
$\frac{1}{2} \mathcal{K}_\gamma(x)^2$ for every $x \in (a, b)$. -/
theorem gaussCurvaturePotential_eq_half_linearMomentum_sq {z K_G : ℝ → ℝ} {a b x₀ : ℝ}
    (h0 : (0 : ℝ) ∉ Ioo a b) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hKG : ∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = K_G (p 0)) :
    ∀ x ∈ Ioo a b,
      gaussCurvaturePotential z K_G x₀ x =
        (1 / 2 : ℝ) * linearMomentum (planarGraphCurve z) x ^ 2 := by
  have hKG_cont := continuousOn_gaussCurvature_profile h0 hz hKG
  obtain ⟨c, hc⟩ :=
    (linearMomentum_graph_sq_eq_add_intervalIntegral_iff_gaussCurvature h0 hx₀ hKG_cont hz).mp hKG
  have hc₀ : linearMomentum (planarGraphCurve z) x₀ ^ 2 = c := by
    simpa using hc x₀ hx₀
  intro x hx
  have hx_eq := hc x hx
  rw [← hc₀] at hx_eq
  rw [gaussCurvaturePotential_def]
  linarith

/-- **Algebraic mean–Gaussian potential constraint**: for $0 \le a$, $x_0 \in (a, b)$, and a $C^2$
graph $z$ on $(a, b)$ with mean curvature $H(p_0)$ and Gaussian curvature $K_{\mathrm{G}}(p_0)$,
$F(x)^2 = \frac{x^2}{2} G(x)$ for every $x \in (a, b)$. -/
theorem meanCurvaturePotential_sq_eq {z H K_G : ℝ → ℝ} {a b x₀ : ℝ}
    (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hH : ∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = H (p 0))
    (hKG : ∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = K_G (p 0)) :
    ∀ x ∈ Ioo a b,
      meanCurvaturePotential z H x₀ x ^ 2 =
        (x ^ 2 / 2) * gaussCurvaturePotential z K_G x₀ x := fun x hx ↦ by
  have h0 : (0 : ℝ) ∉ Ioo a b := fun h ↦ lt_irrefl 0 (ha.trans_lt h.1)
  rw [meanCurvaturePotential_eq_half_mul_linearMomentum ha hx₀ hz hH x hx,
    gaussCurvaturePotential_eq_half_linearMomentum_sq h0 hx₀ hz hKG x hx]
  ring

/-- Derivative of $u \mapsto F(u)^2 / u^2$ on $(a, b)$:
$\frac{d}{dx}\bigl(F(x)^2 / x^2\bigr) = \frac{1}{2} x\,K_{\mathrm{G}}(x)$. -/
theorem hasDerivAt_meanCurvaturePotential_div_sq {z H K_G : ℝ → ℝ} {a b x₀ x : ℝ}
    (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hH : ∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = H (p 0))
    (hKG : ∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = K_G (p 0))
    (hx : x ∈ Ioo a b) :
    HasDerivAt (fun u ↦ meanCurvaturePotential z H x₀ u ^ 2 / u ^ 2)
      ((1 / 2 : ℝ) * x * K_G x) x := by
  have h0 : (0 : ℝ) ∉ Ioo a b := fun h ↦ lt_irrefl 0 (ha.trans_lt h.1)
  obtain ⟨_, hK_has, _⟩ := contDiffOn_linearMomentum_graph hz
  have hev : (fun u ↦ meanCurvaturePotential z H x₀ u ^ 2 / u ^ 2) =ᶠ[𝓝 x]
      fun u ↦ (1 / 4 : ℝ) * linearMomentum (planarGraphCurve z) u ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    have hu_ne : u ≠ 0 := (ha.trans_lt hu.1).ne'
    rw [meanCurvaturePotential_eq_half_mul_linearMomentum ha hx₀ hz hH u hu]
    field_simp [hu_ne]
    ring
  have hpow : HasDerivAt (fun u ↦ (1 / 4 : ℝ) * linearMomentum (planarGraphCurve z) u ^ 2)
      ((1 / 4 : ℝ) * (2 * linearMomentum (planarGraphCurve z) x ^ (2 - 1) *
        meridianCurvature (planarGraphCurve z) x)) x :=
    ((hK_has x hx).pow 2).const_mul (1 / 4 : ℝ)
  have hKG_x : K_G x =
      meridianCurvature (planarGraphCurve z) x *
        (linearMomentum (planarGraphCurve z) x / x) := by
    have hKG_p := hKG (toLp 2 ![x, 0]) (by simpa using hx)
    simp only [Matrix.cons_val_zero] at hKG_p
    rw [← hKG_p, gaussCurvature_graph_of_mem_Ioo h0 hz (p := toLp 2 ![x, 0]) (by simpa using hx),
      parallelCurvature_def, planarGraphCurve_apply_zero]
    simp
  refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
  have hx_ne : x ≠ 0 := (ha.trans_lt hx.1).ne'
  rw [hKG_x]
  simp only [Nat.reduceSub, pow_one]
  field_simp [hx_ne]
  ring

/-- **Differential mean–Gaussian curvature constraint**: for $0 \le a$, $x_0 \in (a, b)$, and a
$C^2$ graph $z$ on $(a, b)$ with mean curvature $H(p_0)$ and Gaussian curvature
$K_{\mathrm{G}}(p_0)$, every $x \in (a, b)$ satisfies
$K_{\mathrm{G}}(x) = \frac{2}{x} \frac{d}{dx}\bigl(F(x)^2 / x^2\bigr)$. -/
theorem gaussCurvature_eq_two_div_x_mul_deriv {z H K_G : ℝ → ℝ} {a b x₀ x : ℝ}
    (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hH : ∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = H (p 0))
    (hKG : ∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = K_G (p 0))
    (hx : x ∈ Ioo a b) :
    K_G x = (2 / x) * deriv (fun u ↦ meanCurvaturePotential z H x₀ u ^ 2 / u ^ 2) x := by
  have hx_ne : x ≠ 0 := (ha.trans_lt hx.1).ne'
  rw [(hasDerivAt_meanCurvaturePotential_div_sq ha hx₀ hz hH hKG hx).deriv]
  field_simp [hx_ne]

/-- **Mean–Gaussian curvature constraint**: unified statement collecting the algebraic identity
$F(x)^2 = \frac{x^2}{2} G(x)$ and the differential identity
$K_{\mathrm{G}}(x) = \frac{2}{x} \frac{d}{dx}\bigl(F(x)^2 / x^2\bigr)$ together with the
momentum representations of $F(x)$ and $G(x)$ on $(a, b)$ for $0 \le a$ and $x_0 \in (a, b)$. -/
theorem mean_gauss_constraint {z H K_G : ℝ → ℝ} {a b x₀ : ℝ}
    (ha : 0 ≤ a) (hx₀ : x₀ ∈ Ioo a b) (hz : ContDiffOn ℝ 2 z (Ioo a b))
    (hH : ∀ p : ℝ², p 0 ∈ Ioo a b → meanCurvature (rotationalGraphSurface z) p = H (p 0))
    (hKG : ∀ p : ℝ², p 0 ∈ Ioo a b → gaussCurvature (rotationalGraphSurface z) p = K_G (p 0)) :
    (∀ x ∈ Ioo a b,
      meanCurvaturePotential z H x₀ x =
        (1 / 2 : ℝ) * x * linearMomentum (planarGraphCurve z) x) ∧
    (∀ x ∈ Ioo a b,
      gaussCurvaturePotential z K_G x₀ x =
        (1 / 2 : ℝ) * linearMomentum (planarGraphCurve z) x ^ 2) ∧
    (∀ x ∈ Ioo a b,
      meanCurvaturePotential z H x₀ x ^ 2 =
        (x ^ 2 / 2) * gaussCurvaturePotential z K_G x₀ x) ∧
    (∀ x ∈ Ioo a b,
      K_G x = (2 / x) * deriv (fun u ↦ meanCurvaturePotential z H x₀ u ^ 2 / u ^ 2) x) :=
  ⟨meanCurvaturePotential_eq_half_mul_linearMomentum ha hx₀ hz hH,
    gaussCurvaturePotential_eq_half_linearMomentum_sq
      (fun h ↦ lt_irrefl 0 (ha.trans_lt h.1)) hx₀ hz hKG,
    meanCurvaturePotential_sq_eq ha hx₀ hz hH hKG,
    fun _ hx ↦ gaussCurvature_eq_two_div_x_mul_deriv ha hx₀ hz hH hKG hx⟩

/-! ### Section 4: Concrete Domain & Sharpness Witnesses -/

/-- **Round-sphere parallel-curvature prescription witness**: prescribing constant parallel
curvature $p(x) = 1 / R$ ($R > 0$) on $(0, R)$ via `quadratureHeight` yields a $C^2$ graph curve
with linear momentum $x / R$, parallel curvature $1 / R$, meridian curvature $1 / R$, mean
curvature $1 / R$, and Gaussian curvature $1 / R^2$. -/
private theorem witness_prescribe_parallelCurvature_sphere {R : ℝ} (hR : 0 < R) :
    let p : ℝ → ℝ := fun _ ↦ 1 / R
    let z : ℝ → ℝ := quadratureHeight (fun x ↦ x * p x) (R / 2)
    ContDiffOn ℝ 2 z (Ioo 0 R) ∧
      (∀ x ∈ Ioo 0 R, linearMomentum (planarGraphCurve z) x = x / R) ∧
      (∀ x ∈ Ioo 0 R, parallelCurvature (planarGraphCurve z) x = 1 / R) ∧
      (∀ x ∈ Ioo 0 R, meridianCurvature (planarGraphCurve z) x = 1 / R) ∧
      (∀ q : ℝ², q 0 ∈ Ioo 0 R → meanCurvature (rotationalGraphSurface z) q = 1 / R) ∧
      (∀ q : ℝ², q 0 ∈ Ioo 0 R → gaussCurvature (rotationalGraphSurface z) q = 1 / R ^ 2) := by
  intro p z
  have h0 : (0 : ℝ) ∉ Ioo 0 R := fun h ↦ lt_irrefl 0 h.1
  have hx₀ : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hp_cont : ContinuousOn p (Ioo 0 R) := continuousOn_const
  have hp_lt : ∀ x ∈ Ioo 0 R, |x * p x| < 1 := fun x hx ↦ by
    have hpos : 0 < x * p x := mul_pos hx.1 (one_div_pos.mpr hR)
    have hlt : x * p x < 1 := by
      rw [show x * p x = x / R by simp [p, div_eq_mul_inv]]
      exact (div_lt_one hR).mpr hx.2
    exact abs_lt.mpr ⟨by linarith, hlt⟩
  obtain ⟨_, _, hmom, hpar, _⟩ := prescribe_parallelCurvature h0 hx₀ hp_cont hp_lt
  have hK_cd : ContDiffOn ℝ 1 (fun x ↦ x * p x) (Ioo 0 R) :=
    contDiffOn_id.mul contDiffOn_const
  have hz_cd : ContDiffOn ℝ 2 z (Ioo 0 R) := contDiffOn_quadratureHeight hx₀ hK_cd hp_lt
  have hmom_div : ∀ x ∈ Ioo 0 R, linearMomentum (planarGraphCurve z) x = x / R := fun x hx ↦ by
    rw [hmom x hx]
    simp [p, div_eq_mul_inv]
  have hkm : ∀ x ∈ Ioo 0 R, meridianCurvature (planarGraphCurve z) x = 1 / R := fun x hx ↦ by
    obtain ⟨_, _, hK_deriv⟩ := contDiffOn_linearMomentum_graph hz_cd
    have hev : linearMomentum (planarGraphCurve z) =ᶠ[𝓝 x] fun u ↦ u / R := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      exact hmom_div u hu
    have hhas : HasDerivAt (fun u ↦ u / R) (1 / R) x := by
      simpa using (hasDerivAt_id x).div_const R
    rw [← hK_deriv x hx, (hhas.congr_of_eventuallyEq hev).deriv]
  refine ⟨hz_cd, hmom_div, hpar, hkm, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [meanCurvature_graph_of_mem_Ioo h0 hx₀ hz_cd hq, Real.sign_of_pos hx₀.1, one_mul,
      hkm (q 0) hq, hpar (q 0) hq]
    ring
  · rw [gaussCurvature_graph_of_mem_Ioo h0 hz_cd hq, hkm (q 0) hq, hpar (q 0) hq]
    ring

/-- **Cylinder parallel-curvature obstruction witness**: $p(x) = 1 / x$ satisfies $|x\,p(x)| = 1$
on $(0, 2)$, forcing $x'(t) = 0$ and constant $x$ for every regular differentiable generatrix
curve with $k_{\mathrm{p}}(\alpha, t) = p(x(t))$, realized by the unit cylinder `cylCurve 1`. -/
private theorem witness_prescribe_parallelCurvature_cylinder_obstruction :
    let p : ℝ → ℝ := fun x ↦ 1 / x
    (∀ x ∈ Ioo (0 : ℝ) 2, |x * p x| = 1) ∧
      (∀ {I : Set ℝ} {α : ℝ → ℝ²}, Convex ℝ I → (∀ t ∈ I, DifferentiableAt ℝ α t) →
        isRegularCurveOn α I → (∀ t ∈ I, α t 0 ∈ Ioo (0 : ℝ) 2) →
        (∀ t ∈ I, parallelCurvature α t = p (α t 0)) →
        (∀ t ∈ I, deriv (fun u ↦ α u 0) t = 0) ∧ ∀ t₁ ∈ I, ∀ t₂ ∈ I, α t₁ 0 = α t₂ 0) ∧
      (isRegularCurveOn (cylCurve 1) univ ∧
        (∀ t : ℝ, cylCurve 1 t 0 ∈ Ioo (0 : ℝ) 2) ∧
        ∀ t : ℝ, parallelCurvature (cylCurve 1) t = p (cylCurve 1 t 0)) := by
  intro p
  have hp_eq : ∀ x ∈ Ioo (0 : ℝ) 2, |x * p x| = 1 := fun x hx ↦ by
    have hx_ne : x ≠ 0 := hx.1.ne'
    simp [p, hx_ne]
  refine ⟨hp_eq, fun {I} {α} hI hα hreg him hkp ↦ ?_,
    isRegularCurveOn_iff.mpr fun t _ h0 ↦ by
      have hpar := parallelCurvature_cylCurve 1 t
      rw [parallelCurvature_of_deriv_eq_zero h0] at hpar
      norm_num at hpar,
    fun t ↦ by simp only [cylCurve_apply_zero, mem_Ioo]; norm_num,
    fun t ↦ by rw [parallelCurvature_cylCurve, cylCurve_apply_zero]⟩
  exact eq_const_of_abs_mul_parallelCurvature_eq_one hI hα hreg
    (fun t ht ↦ hp_eq (α t 0) (him t ht)) hkp

/-- **Circular-cone mean–Gaussian constraint witness**: on the cone generatrix
$z(x) = x \tan \theta_0$ ($0 < \theta_0 < \pi / 2$) over $(0, 2)$ with base point $x_0 = 1$,
$F(x) = \frac{1}{2} x \sin \theta_0$, $G(x) = \frac{1}{2} \sin^2 \theta_0$,
$F(x)^2 = \frac{x^2}{2} G(x)$, and $\frac{d}{dx}(F(x)^2 / x^2) = 0 = K_{\mathrm{G}}(x)$. -/
private theorem witness_mean_gauss_constraint_cone {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < Real.pi / 2) :
    let z : ℝ → ℝ := fun x ↦ Real.tan θ₀ * x
    let H : ℝ → ℝ := fun x ↦ Real.sin θ₀ / (2 * x)
    let K_G : ℝ → ℝ := fun _ ↦ 0
    ∀ x ∈ Ioo (0 : ℝ) 2,
      meanCurvaturePotential z H 1 x = (1 / 2 : ℝ) * x * Real.sin θ₀ ∧
      gaussCurvaturePotential z K_G 1 x = (1 / 2 : ℝ) * Real.sin θ₀ ^ 2 ∧
      meanCurvaturePotential z H 1 x ^ 2 = (x ^ 2 / 2) * gaussCurvaturePotential z K_G 1 x ∧
      deriv (fun u ↦ meanCurvaturePotential z H 1 u ^ 2 / u ^ 2) x = 0 ∧
      K_G x = (2 / x) * deriv (fun u ↦ meanCurvaturePotential z H 1 u ^ 2 / u ^ 2) x := by
  intro z H K_G
  have ha : (0 : ℝ) ≤ 0 := le_rfl
  have hx₀ : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hz_cd : ContDiffOn ℝ 2 z (Ioo (0 : ℝ) 2) := contDiffOn_const.mul contDiffOn_id
  have hH : ∀ p : ℝ², p 0 ∈ Ioo (0 : ℝ) 2 →
      meanCurvature (rotationalGraphSurface z) p = H (p 0) := fun p hp ↦ by
    have h2H := two_mul_meanCurvature_rotationalGraphSurface_cone hθ₀ hθ₁ hp.1
    dsimp [H]
    rw [eq_div_iff (mul_ne_zero two_ne_zero hp.1.ne'),
      show meanCurvature (rotationalGraphSurface z) p * (2 * p 0) =
        (2 * meanCurvature (rotationalGraphSurface z) p) * p 0 by ring,
      h2H, div_mul_cancel₀ _ hp.1.ne']
  have hKG : ∀ p : ℝ², p 0 ∈ Ioo (0 : ℝ) 2 →
      gaussCurvature (rotationalGraphSurface z) p = K_G (p 0) := fun p _ ↦
    gaussCurvature_rotationalGraphSurface_cone θ₀ p
  obtain ⟨hF, hG, hsq, hderiv⟩ := mean_gauss_constraint ha hx₀ hz_cd hH hKG
  intro x hx
  have hF_x := hF x hx
  have hG_x := hG x hx
  rw [linearMomentum_cone hθ₀ hθ₁ x] at hF_x hG_x
  have hderiv_x := hderiv x hx
  dsimp [K_G] at hderiv_x
  have hdx0 : deriv (fun u ↦ meanCurvaturePotential z H 1 u ^ 2 / u ^ 2) x = 0 :=
    (mul_eq_zero.mp hderiv_x.symm).resolve_left (div_ne_zero two_ne_zero hx.1.ne')
  exact ⟨hF_x, hG_x, hsq x hx, hdx0, hderiv_x⟩

end

end PaperLib.RotationalSurface
