module

public import PaperLib.Analysis.Spectral.OperatorZeta
public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conformal Conical Metrics, Friedrichs Laplacians, and Green Kernels

This module develops conformal Riemannian metrics with conical singularities on Riemann surfaces,
their canonical Borel `L²` spaces and Friedrichs Laplace--Beltrami operators, homothety scaling of
area and regularized spectral zeta invariants at `s = 1`, and Green kernels with pointwise Robin
mass.

## Main definitions

- `PaperLib.ConicalSurface.BorelCarrier`,
  `PaperLib.ConicalSurface.BorelCarrier.equiv`: canonical Borel measurable
  carrier wrapper and equivalence with `X`.
- `PaperLib.ConicalSurface.l2SmulMeasureIso`: canonical unitary equivalence
  `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (ENNReal.ofReal t • μ)` for `0 < t`.
- `PaperLib.ConicalSurface.planarLaplacian`,
  `PaperLib.ConicalSurface.IsSmoothCompactAwayFromCones`: positive
  planar Euclidean Laplacian and `C_c^∞(X \ coneSet)` test function predicate.
- `PaperLib.ConicalSurface.ConicalConformalMetric`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.L2Space`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.coneOrder`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.area`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.integral`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.IntegrableOnSurface`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.vertexDist`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.IsFlatMetric`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.IsFlatNearCones`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.IsSmoothConicalMetric`: conformal conical
  metrics with conical orders, Borel surface integrals, flatness predicates, and smooth conical
  regularity.
- `PaperLib.ConicalSurface.ConicalConformalMetric.friedrichsLaplacian`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.spectralZeta`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.spectralDet`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.HasRegZetaOne`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.regZetaOne`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.tildeRegZetaOne`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.scale`: Friedrichs Laplace--Beltrami operator,
  spectral zeta invariants at `s = 1`, and homothety rescaling `t g`.
- `PaperLib.ConicalSurface.IsGreenKernel`, `PaperLib.ConicalSurface.robinMassFrom`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.greenKernel`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.robinMass`: Green kernel axioms and canonical
  pointwise Robin mass.

## Main results

- `PaperLib.ConicalSurface.coeFn_l2SmulMeasureIso`,
  `PaperLib.ConicalSurface.coeFn_l2SmulMeasureIso_symm`:
  almost-everywhere pointwise action of `l2SmulMeasureIso` and its inverse.
- `PaperLib.ConicalSurface.planarLaplacian_add_const`,
  `PaperLib.ConicalSurface.planarLaplacian_congr_nhds`,
  `PaperLib.ConicalSurface.planarLaplacian_const_smul`: constant-shift invariance, locality, and
  complex linearity of `planarLaplacian`.
- `PaperLib.ConicalSurface.ConicalConformalMetric.sum_coneOrder_flux_eq`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.areaMeasure_coneSet_eq_zero`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.isSelfAdjoint_friedrichsLaplacian`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.nonneg_friedrichsLaplacian`: conical flux
  identity, zero surface measure of `coneSet`, and self-adjointness and nonnegativity of the
  Friedrichs Laplacian.
- `PaperLib.ConicalSurface.ConicalConformalMetric.minimalLaplacian_eq_of_data_eq`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.regZetaOne_eq_of_data_eq`: uniqueness of
  `minimalLaplacian`, `spectralZeta`, and `regZetaOne` from `(coneSet, chartRho, areaMeasure)`.
- `PaperLib.ConicalSurface.ConicalConformalMetric.area_scale`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.IsSmoothConicalMetric.scale`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.friedrichsLaplacian_scale`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.spectralZeta_scale`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.HasRegZetaOne.scale`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.regZetaOne_scale`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.tildeRegZetaOne_scale`: homothety scaling laws
  for area, smooth conical regularity, Friedrichs Laplacian, spectral zeta, and regularized zeta
  invariants.
- `PaperLib.ConicalSurface.IsGreenKernel.continuousOn`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.isGreenKernel_greenKernel_of_exists`,
  `PaperLib.ConicalSurface.ConicalConformalMetric.robinMass_eq_robinMassFrom`: off-diagonal
  continuity away from cones, Green kernel extraction, and Robin mass representation.

## References

- M. Troyanov, *Les surfaces euclidiennes à singularités coniques*, L'Enseignement Mathématique (2)
  **32** (1986), 79--94.
- E. A. Mooers, *Heat kernel asymptotics on manifolds with conic singularities*, J. Analyse Math.
  **78** (1999), 1--36.
- J. Steiner, *A geometrical mass and its extremal properties for metrics on `S²`*, Duke Math. J.
  **129** (2005), 63--86.
- A. Kokotov, *On the Spectral Theory of the Laplacian on Compact Polyhedral Surfaces of Arbitrary
  Genus*, in *Computational Approach to Riemann Surfaces*, Lecture Notes in Mathematics, Vol. 2013,
  Springer (2011), pp. 227--253, DOI `10.1007/978-3-642-17413-1_8`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Manifold

namespace PaperLib.ConicalSurface

/-! ### Borel Measure Carrier and Rescaled-Measure `L²` Unitary Equivalence -/

/-- Dedicated wrapper around `X` carrying the canonical `borel` measurable-space structure without
introducing orphan `MeasurableSpace X` instances on upstream topological manifolds. -/
@[ext]
structure BorelCarrier (X : Type*) where
  /-- Underlying point of `X`. -/
  val : X

namespace BorelCarrier

/-- Canonical equivalence `BorelCarrier X ≃ X`. -/
def equiv (X : Type*) : BorelCarrier X ≃ X where
  toFun := BorelCarrier.val
  invFun := BorelCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {X : Type*} (x : BorelCarrier X) : equiv X x = x.val := by rfl

@[simp, grind =]
theorem equiv_symm_apply {X : Type*} (x : X) : (equiv X).symm x = ⟨x⟩ := by rfl

instance instTopologicalSpace (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (BorelCarrier X) :=
  TopologicalSpace.induced BorelCarrier.val ‹_›

instance instMeasurableSpace (X : Type*) [TopologicalSpace X] :
    MeasurableSpace (BorelCarrier X) :=
  borel (BorelCarrier X)

instance instBorelSpace (X : Type*) [TopologicalSpace X] :
    BorelSpace (BorelCarrier X) :=
  ⟨rfl⟩

end BorelCarrier

private theorem eventuallyEq_smul_measure_iff {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) {f g : α → β} :
    f =ᵐ[c • μ] g ↔ f =ᵐ[μ] g := by
  simp only [Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul, _root_.mul_eq_zero, hc,
    false_or]

/-- Canonical unitary equivalence `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (ENNReal.ofReal t • μ)` for `0 < t`,
given by pointwise multiplication by `(Real.sqrt t)⁻¹`. -/
def l2SmulMeasureIso {α : Type*} [MeasurableSpace α] (μ : Measure α) {t : ℝ} (ht : 0 < t) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (ENNReal.ofReal t • μ) := by
  let c : ℝ≥0∞ := ENNReal.ofReal t
  have hc0 : c ≠ 0 := by simp [c, ht]
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmu_back : c⁻¹ • (c • μ) = μ := by
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
  have hfwd_mem : ∀ f : Lp ℂ 2 μ,
      MemLp (((Real.sqrt t)⁻¹ : ℂ) • (f : α → ℂ)) 2 (c • μ) := fun f ↦
    ((Lp.memLp f).smul_measure hctop).const_smul ((Real.sqrt t)⁻¹ : ℂ)
  have hinv_mem : ∀ g : Lp ℂ 2 (c • μ),
      MemLp ((Real.sqrt t : ℂ) • (g : α → ℂ)) 2 μ := by
    intro g
    have h1 : MemLp ((Real.sqrt t : ℂ) • (g : α → ℂ)) 2 (c⁻¹ • (c • μ)) :=
      ((Lp.memLp g).smul_measure (ENNReal.inv_ne_top.mpr hc0)).const_smul (Real.sqrt t : ℂ)
    rwa [hmu_back] at h1
  let fwd : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (c • μ) :=
    { toFun := fun f ↦ (hfwd_mem f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add (hfwd_mem f₁) (hfwd_mem f₂)]
        refine MemLp.toLp_congr _ _ ?_
        rw [eventuallyEq_smul_measure_iff hc0]
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
        rw [hx]
        ring
      map_smul' := fun z f ↦ by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul z (hfwd_mem f)]
        refine MemLp.toLp_congr _ _ ?_
        rw [eventuallyEq_smul_measure_iff hc0]
        filter_upwards [Lp.coeFn_smul z f] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [hx]
        ring }
  refine
    { toLinearEquiv :=
        { toLinearMap := fwd
          invFun := fun g ↦ (hinv_mem g).toLp _
          left_inv := fun f ↦ by
            refine Eq.trans (MemLp.toLp_congr _ (Lp.memLp f) ?_) (Lp.toLp_coeFn f (Lp.memLp f))
            have hcoe : (fwd f : α → ℂ) =ᵐ[μ] ((Real.sqrt t)⁻¹ : ℂ) • (f : α → ℂ) :=
              (eventuallyEq_smul_measure_iff hc0).mp (hfwd_mem f).coeFn_toLp
            filter_upwards [hcoe] with x hx
            have hst : (Real.sqrt t : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
            simp only [Pi.smul_apply, smul_eq_mul] at hx
            change (Real.sqrt t : ℂ) * (fwd f : α → ℂ) x = (f : α → ℂ) x
            rw [hx, mul_inv_cancel_left₀ hst]
          right_inv := fun g ↦ by
            refine Eq.trans
              (MemLp.toLp_congr (hfwd_mem ((hinv_mem g).toLp _)) (Lp.memLp g) ?_)
              (Lp.toLp_coeFn g (Lp.memLp g))
            have hcoe2 : (((hinv_mem g).toLp _ : Lp ℂ 2 μ) : α → ℂ) =ᵐ[c • μ]
                (Real.sqrt t : ℂ) • (g : α → ℂ) :=
              (eventuallyEq_smul_measure_iff hc0).mpr (hinv_mem g).coeFn_toLp
            filter_upwards [hcoe2] with x hx2
            have hst : (Real.sqrt t : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
            simp only [Pi.smul_apply, smul_eq_mul] at hx2 ⊢
            rw [hx2, inv_mul_cancel_left₀ hst] }
      norm_map' := fun f ↦ by
        change ‖(hfwd_mem f).toLp _‖ = ‖f‖
        rw [Lp.norm_toLp, Lp.norm_def,
          eLpNorm_const_smul (((Real.sqrt t)⁻¹ : ℂ)) (f : α → ℂ),
          eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_mul]
        have h1 : ‖((Real.sqrt t)⁻¹ : ℂ)‖ₑ.toReal = (Real.sqrt t)⁻¹ := by
          rw [toReal_eNorm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr ht)]
        have h2 : (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = Real.sqrt t := by
          have hexp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
          rw [hexp, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal ht.le, Real.sqrt_eq_rpow]
        rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_mul] }

/-- Almost-everywhere evaluation of `l2SmulMeasureIso`. -/
theorem coeFn_l2SmulMeasureIso {α : Type*} [MeasurableSpace α] (μ : Measure α) {t : ℝ}
    (ht : 0 < t) (f : Lp ℂ 2 μ) :
    (l2SmulMeasureIso μ ht f : α → ℂ) =ᵐ[μ] ((Real.sqrt t)⁻¹ : ℂ) • (f : α → ℂ) := by
  have hc0 : ENNReal.ofReal t ≠ 0 := by simp [ht]
  rw [← eventuallyEq_smul_measure_iff hc0]
  exact (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).const_smul
    ((Real.sqrt t)⁻¹ : ℂ)).coeFn_toLp

/-- Almost-everywhere evaluation of `(l2SmulMeasureIso μ ht).symm`. -/
theorem coeFn_l2SmulMeasureIso_symm {α : Type*} [MeasurableSpace α] (μ : Measure α) {t : ℝ}
    (ht : 0 < t) (g : Lp ℂ 2 (ENNReal.ofReal t • μ)) :
    ((l2SmulMeasureIso μ ht).symm g : α → ℂ) =ᵐ[μ] (Real.sqrt t : ℂ) • (g : α → ℂ) := by
  have h1 := coeFn_l2SmulMeasureIso μ ht ((l2SmulMeasureIso μ ht).symm g)
  rw [(l2SmulMeasureIso μ ht).apply_symm_apply g] at h1
  filter_upwards [h1] with x hx
  have hst : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hmul := congrArg ((Real.sqrt t : ℂ) * ·) hx.symm
  simpa [Pi.smul_apply, ← mul_assoc, mul_inv_cancel₀ hst] using hmul

/-! ### Planar Euclidean Laplacian and Smooth Compactly Supported Test Functions -/

/-- Positive planar Euclidean Laplacian `-(∂ₓ² + ∂ᵧ²) f` on `ℂ` written via real Fréchet
derivatives along `1` and `Complex.I`. -/
def planarLaplacian (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  -(fderiv ℝ (fun z : ℂ ↦ fderiv ℝ f z 1) w 1 +
    fderiv ℝ (fun z : ℂ ↦ fderiv ℝ f z Complex.I) w Complex.I)

/-- Unfolding identity for `planarLaplacian`. -/
theorem planarLaplacian_def (f : ℂ → ℂ) (w : ℂ) :
    planarLaplacian f w =
      -(fderiv ℝ (fun z : ℂ ↦ fderiv ℝ f z 1) w 1 +
        fderiv ℝ (fun z : ℂ ↦ fderiv ℝ f z Complex.I) w Complex.I) := by
  rfl

/-- `planarLaplacian` vanishes on constant functions. -/
@[simp]
theorem planarLaplacian_const (c w : ℂ) : planarLaplacian (fun _ ↦ c) w = 0 := by
  simp [planarLaplacian]

/-- Adding a complex constant leaves `planarLaplacian` invariant everywhere. -/
@[simp]
theorem planarLaplacian_add_const (f : ℂ → ℂ) (c w : ℂ) :
    planarLaplacian (fun z ↦ f z + c) w = planarLaplacian f w := by
  simp [planarLaplacian_def]

/-- `planarLaplacian` depends only on the germ of `f` in `𝓝 w`. -/
theorem planarLaplacian_congr_nhds {f₁ f₂ : ℂ → ℂ} {w : ℂ} (h : f₁ =ᶠ[𝓝 w] f₂) :
    planarLaplacian f₁ w = planarLaplacian f₂ w := by
  have h1 : (fun z : ℂ ↦ fderiv ℝ f₁ z 1) =ᶠ[𝓝 w] fun z : ℂ ↦ fderiv ℝ f₂ z 1 :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ hz ↦ congrArg (fun L ↦ L 1) hz
  have hI : (fun z : ℂ ↦ fderiv ℝ f₁ z Complex.I) =ᶠ[𝓝 w]
      fun z : ℂ ↦ fderiv ℝ f₂ z Complex.I :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ hz ↦ congrArg (fun L ↦ L Complex.I) hz
  rw [planarLaplacian_def, planarLaplacian_def, h1.fderiv_eq, hI.fderiv_eq]

/-- Complex scalar linearity of `planarLaplacian`. -/
theorem planarLaplacian_const_smul (c : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    planarLaplacian (c • f) w = c • planarLaplacian f w := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ c
  have hL_fderiv : ∀ (g : ℂ → ℂ) (z v : ℂ),
      fderiv ℝ (fun u : ℂ ↦ L (g u)) z v = L (fderiv ℝ g z v) := by
    intro g z v
    change fderiv ℝ (L ∘ g) z v = L (fderiv ℝ g z v)
    by_cases hdg : DifferentiableAt ℝ g z
    · rw [(L.hasFDerivAt.comp z hdg.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    · by_cases hc : c = 0
      · subst hc; simp [L]
      · have hnd : ¬ DifferentiableAt ℝ (L ∘ g) z := by
          intro h
          let Linv : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ c⁻¹
          have hgeq : g = Linv ∘ (L ∘ g) := by
            funext u; simp [L, Linv, inv_mul_cancel_left₀ hc]
          rw [hgeq] at hdg
          exact hdg (Linv.differentiableAt.comp z h)
        simp [fderiv_zero_of_not_differentiableAt hdg, fderiv_zero_of_not_differentiableAt hnd]
  have h1 : (fun z : ℂ ↦ fderiv ℝ (c • f) z 1) = fun z : ℂ ↦ L (fderiv ℝ f z 1) :=
    funext fun z ↦ hL_fderiv f z 1
  have h2 : (fun z : ℂ ↦ fderiv ℝ (c • f) z Complex.I) =
      fun z : ℂ ↦ L (fderiv ℝ f z Complex.I) :=
    funext fun z ↦ hL_fderiv f z Complex.I
  rw [planarLaplacian_def, planarLaplacian_def, h1, h2,
    hL_fderiv (fun z ↦ fderiv ℝ f z 1) w 1, hL_fderiv (fun z ↦ fderiv ℝ f z Complex.I) w Complex.I]
  simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ring

/-- Predicate on `u : X → ℂ` asserting real `C^∞` smoothness in all complex charts together with
compact topological support disjoint from `coneSet`. -/
def IsSmoothCompactAwayFromCones {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (coneSet : Finset X) (u : X → ℂ) : Prop :=
  (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ e.symm) e.target) ∧
    HasCompactSupport u ∧ Disjoint (tsupport u) (coneSet : Set X)

/-- Scalar multiples preserve `IsSmoothCompactAwayFromCones`. -/
theorem IsSmoothCompactAwayFromCones.const_smul {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {coneSet : Finset X} {u : X → ℂ}
    (hu : IsSmoothCompactAwayFromCones coneSet u) (c : ℂ) :
    IsSmoothCompactAwayFromCones coneSet (c • u) := by
  refine ⟨fun e he ↦ ?_, hu.2.1.smul_left,
    hu.2.2.mono_left (tsupport_smul_subset_right (fun _ : X ↦ c) u)⟩
  have hcomp : (c • u) ∘ e.symm = fun w ↦ c * (u ∘ e.symm) w := rfl
  rw [hcomp]
  exact contDiffOn_const.mul (hu.1 e he)

/-! ### Conformal Conical Metrics and Canonical Friedrichs Laplacians -/

/-- A **conformal Riemannian metric with conical singularities** `ρ(z)⁻² |dz|²` on a Riemann
surface `X`, bundling its finite cone set, positive cone angles, conformal metric factor `chartRho`,
Borel area measure, intrinsic geodesic distance, Gaussian curvature on `X \ coneSet`, and the
uniquely pinned minimal Laplace--Beltrami operator on `C_c^∞(X \ coneSet)`. -/
structure ConicalConformalMetric (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] where
  /-- Finite set of conical singularities on `X`. -/
  coneSet : Finset X
  /-- Closedness of the finite conical locus `(coneSet : Set X)` in `X`. -/
  isClosed_coneSet : IsClosed (coneSet : Set X)
  /-- Cone angle `β_p > 0` at each `p : X` (`2π` outside `coneSet`). -/
  coneAngle : X → ℝ
  /-- Strict positivity of every cone angle. -/
  coneAngle_pos : ∀ p, 0 < coneAngle p
  /-- Regular points outside `coneSet` have cone angle `2π`. -/
  coneAngle_eq_two_pi_of_not_mem : ∀ p, p ∉ coneSet → coneAngle p = 2 * Real.pi
  /-- Singular points in `coneSet` have cone angle distinct from `2π`. -/
  coneAngle_ne_two_pi_of_mem : ∀ p, p ∈ coneSet → coneAngle p ≠ 2 * Real.pi
  /-- Local conformal factor `ρ_e(z)` representing the metric `ρ_e(z)⁻² |dz|²` in chart `e`. -/
  chartRho : OpenPartialHomeomorph X ℂ → ℂ → ℝ
  /-- Positivity of `chartRho` outside `coneSet`. -/
  chartRho_pos : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
    x ∉ coneSet → 0 < chartRho e (e x)
  /-- Conformal weight `-1` transformation law of `chartRho` across holomorphic chart overlaps. -/
  chartRho_coord_change : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
    ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ e'.source,
    x ∉ coneSet → chartRho e' (e' x) = ‖deriv (e' ∘ e.symm) (e x)‖ * chartRho e (e x)
  /-- Conical asymptotic `‖z‖ ^ b_p * ρ_e(z) → c > 0` in centered holomorphic cone charts. -/
  hasConicalAsymptotic : ∀ p : X, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ) (c : ℝ),
    0 < r ∧ 0 < c ∧ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X ∧ p ∈ e.source ∧ e p = 0 ∧
    e.target = Metric.ball (0 : ℂ) r ∧ (∀ q ∈ e.source, q ∈ coneSet → q = p) ∧
    Tendsto (fun z : ℂ ↦ ‖z‖ ^ (coneAngle p / (2 * Real.pi) - 1) * chartRho e z)
      (𝓝[≠] (0 : ℂ)) (𝓝 c)
  /-- Borel Riemannian area measure on `BorelCarrier X`. -/
  areaMeasure : Measure (BorelCarrier X)
  /-- Nonzero total area. -/
  areaMeasure_univ_ne_zero : areaMeasure Set.univ ≠ 0
  /-- Finite total area. -/
  areaMeasure_univ_ne_top : areaMeasure Set.univ ≠ ⊤
  /-- Non-atomicity of the surface area measure. -/
  areaMeasure_singleton : ∀ x : BorelCarrier X, areaMeasure {x} = 0
  /-- Coordinate formula `∫ ρ_e(w)⁻² dA(w)` of `areaMeasure` on chart subsets off `coneSet`. -/
  areaMeasure_chart_eq : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ s : Set X,
    MeasurableSet (BorelCarrier.val ⁻¹' s) → MeasurableSet (e '' s) →
    s ⊆ e.source \ (coneSet : Set X) →
    areaMeasure (BorelCarrier.val ⁻¹' s) =
      ∫⁻ w in e '' s, ENNReal.ofReal ((chartRho e w)⁻¹ ^ 2) ∂MeasureTheory.volume
  /-- Intrinsic geodesic distance `d(x, y)` on `X`. -/
  geodesicDist : X → X → ℝ
  /-- Vanishing of `geodesicDist` on the diagonal. -/
  geodesicDist_self : ∀ x, geodesicDist x x = 0
  /-- Symmetry of `geodesicDist`. -/
  geodesicDist_comm : ∀ x y, geodesicDist x y = geodesicDist y x
  /-- Nonnegativity of `geodesicDist`. -/
  geodesicDist_nonneg : ∀ x y, 0 ≤ geodesicDist x y
  /-- Strict positivity of `geodesicDist` off the diagonal. -/
  geodesicDist_pos_of_ne : ∀ x y, x ≠ y → 0 < geodesicDist x y
  /-- Triangle inequality for `geodesicDist`. -/
  geodesicDist_triangle : ∀ x y z, geodesicDist x z ≤ geodesicDist x y + geodesicDist y z
  /-- Infinitesimal conformity of `geodesicDist` with `ρ_e(z)⁻¹ |dz|` at smooth points. -/
  geodesicDist_chart_asymp : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ p ∈ e.source,
    p ∉ coneSet →
    Tendsto (fun x : X ↦ geodesicDist x p / (‖e x - e p‖ / chartRho e (e p))) (𝓝[≠] p) (𝓝 1)
  /-- Asymptotic equivalence `d(x, p) ≍ ‖e x - e p‖ ^ (b_p + 1)` in holomorphic charts at each
  conical vertex `p ∈ coneSet`. -/
  geodesicDist_cone_asymp : ∀ p ∈ coneSet, ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
    p ∈ e.source → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ x in 𝓝[≠] p,
      C₁ * ‖e x - e p‖ ^ (coneAngle p / (2 * Real.pi)) ≤ geodesicDist x p ∧
        geodesicDist x p ≤ C₂ * ‖e x - e p‖ ^ (coneAngle p / (2 * Real.pi))
  /-- Exact infinitesimal radial asymptotic `d(x, p) / (‖e x‖^(b_p + 1) / (c (b_p + 1))) → 1`
  in every centered cone chart `(e, c)` obeying `‖z‖ ^ b_p * ρ_e(z) → c > 0`. -/
  geodesicDist_cone_chart_asymp : ∀ p ∈ coneSet, ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
    p ∈ e.source → e p = 0 → ∀ c : ℝ, 0 < c →
    Tendsto (fun z : ℂ ↦ ‖z‖ ^ (coneAngle p / (2 * Real.pi) - 1) * chartRho e z)
      (𝓝[≠] (0 : ℂ)) (𝓝 c) →
    Tendsto (fun x : X ↦ geodesicDist x p /
      (‖e x‖ ^ (coneAngle p / (2 * Real.pi)) / (c * (coneAngle p / (2 * Real.pi)))))
      (𝓝[≠] p) (𝓝 1)
  /-- Smooth Gaussian curvature `K` on `X \ coneSet` (extended by `0` on `coneSet`). -/
  gaussianCurvature : X → ℝ
  /-- Vanishing extension convention at conical vertices. -/
  gaussianCurvature_eq_zero_of_mem : ∀ p ∈ coneSet, gaussianCurvature p = 0
  /-- Liouville isothermal curvature formula `K(x) = -ρ_e(e x)² Δ_0(log ρ_e)(e x)` off `coneSet`. -/
  gaussianCurvature_chart_eq : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
    x ∉ coneSet →
    gaussianCurvature x =
      -chartRho e (e x) ^ 2 *
        (planarLaplacian (fun w : ℂ ↦ (Real.log (chartRho e w) : ℂ)) (e x)).re
  /-- Minimal Laplace--Beltrami operator on `Lp ℂ 2 areaMeasure` over `C_c^∞(X \ coneSet)`. -/
  minimalLaplacian : Lp ℂ 2 areaMeasure →ₗ.[ℂ] Lp ℂ 2 areaMeasure
  /-- Density of the minimal Laplacian domain in `L²`. -/
  dense_minimalLaplacian : Dense (minimalLaplacian.domain : Set (Lp ℂ 2 areaMeasure))
  /-- Symmetry of `minimalLaplacian` on `L²`. -/
  isFormalAdjoint_minimalLaplacian : minimalLaplacian.IsFormalAdjoint minimalLaplacian
  /-- Nonnegativity of `minimalLaplacian` on `L²`. -/
  nonneg_minimalLaplacian : minimalLaplacian.HasLowerBound 0
  /-- Characterization of `minimalLaplacian.domain` as a.e.-classes of `C_c^∞(X \ coneSet)`. -/
  minimalLaplacian_domain_iff : ∀ v : Lp ℂ 2 areaMeasure, v ∈ minimalLaplacian.domain ↔
    ∃ u : X → ℂ, IsSmoothCompactAwayFromCones coneSet u ∧
      (v : BorelCarrier X → ℂ) =ᵐ[areaMeasure] fun x ↦ u x.val
  /-- Pointwise coordinate formula `ρ_e(e x)² * planarLaplacian (u ∘ e⁻¹) (e x)` of
  `minimalLaplacian`. -/
  minimalLaplacian_apply_ae : ∀ (v : minimalLaplacian.domain) (u : X → ℂ),
    IsSmoothCompactAwayFromCones coneSet u →
    ((v : Lp ℂ 2 areaMeasure) : BorelCarrier X → ℂ) =ᵐ[areaMeasure] (fun x ↦ u x.val) →
    (minimalLaplacian v : BorelCarrier X → ℂ) =ᵐ[areaMeasure] fun x ↦ by
      classical
      exact if x.val ∈ coneSet then 0
      else (chartRho (chartAt ℂ x.val) (chartAt ℂ x.val x.val) ^ 2 : ℂ) *
        planarLaplacian (u ∘ (chartAt ℂ x.val).symm) (chartAt ℂ x.val x.val)

namespace ConicalConformalMetric

section GeneralSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- Canonical `L²` Hilbert space `Lp ℂ 2 g.areaMeasure` of `g`. -/
abbrev L2Space (g : ConicalConformalMetric X) : Type _ :=
  Lp ℂ 2 g.areaMeasure

/-- Conical divisor order `b_p = β_p / (2π) - 1 > -1` at `p : X`. -/
def coneOrder (g : ConicalConformalMetric X) (p : X) : ℝ :=
  g.coneAngle p / (2 * Real.pi) - 1

/-- Unfolding identity for `coneOrder`. -/
theorem coneOrder_def (g : ConicalConformalMetric X) (p : X) :
    g.coneOrder p = g.coneAngle p / (2 * Real.pi) - 1 := by
  rfl

/-- Every conical order exceeds `-1`. -/
theorem coneOrder_gt_neg_one (g : ConicalConformalMetric X) (p : X) :
    -1 < g.coneOrder p := by
  rw [coneOrder_def]
  have hpos : 0 < g.coneAngle p / (2 * Real.pi) :=
    div_pos (g.coneAngle_pos p) (mul_pos two_pos Real.pi_pos)
  linarith

/-- Regular points outside `g.coneSet` have cone order `0`. -/
@[simp, grind =]
theorem coneOrder_eq_zero_of_not_mem (g : ConicalConformalMetric X) {p : X}
    (hp : p ∉ g.coneSet) : g.coneOrder p = 0 := by
  rw [coneOrder_def, g.coneAngle_eq_two_pi_of_not_mem p hp,
    div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), sub_self]

/-- Cone angle expressed in terms of `coneOrder`: `β_p = 2π (b_p + 1)`. -/
theorem coneAngle_eq_two_pi_mul_coneOrder_add_one (g : ConicalConformalMetric X) (p : X) :
    g.coneAngle p = 2 * Real.pi * (g.coneOrder p + 1) := by
  rw [coneOrder_def]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [h2pi]
  ring

/-- **Green--Gauss conical flux identity**:
`∑_{p ∈ coneSet} (b_p / (4π(b_p + 1))) * β_p = (∑_{p ∈ coneSet} b_p) / 2`. -/
theorem sum_coneOrder_flux_eq (g : ConicalConformalMetric X) :
    ∑ p ∈ g.coneSet,
      (g.coneOrder p / (4 * Real.pi * (g.coneOrder p + 1))) * g.coneAngle p =
      (∑ p ∈ g.coneSet, g.coneOrder p) / 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hb1 : g.coneOrder p + 1 ≠ 0 := by linarith [g.coneOrder_gt_neg_one p]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [g.coneAngle_eq_two_pi_mul_coneOrder_add_one p]
  field_simp [hb1, hpi]
  ring

/-- Total area `A = (g.areaMeasure Set.univ).toReal` of `(X, g)`. -/
@[expose]
def area (g : ConicalConformalMetric X) : ℝ :=
  (g.areaMeasure Set.univ).toReal

/-- Unfolding identity for `area`. -/
theorem area_def (g : ConicalConformalMetric X) :
    g.area = (g.areaMeasure Set.univ).toReal := by
  rfl

/-- Total area of a `ConicalConformalMetric` is strictly positive. -/
theorem area_pos (g : ConicalConformalMetric X) : 0 < g.area :=
  ENNReal.toReal_pos g.areaMeasure_univ_ne_zero g.areaMeasure_univ_ne_top

/-- Bochner surface integral `∫ x, f x dS_g(x)` pulled back along `BorelCarrier X`. -/
@[expose]
def integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ConicalConformalMetric X) (f : X → E) : E :=
  ∫ x : BorelCarrier X, f x.val ∂g.areaMeasure

/-- Unfolding identity for `ConicalConformalMetric.integral`. -/
theorem integral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ConicalConformalMetric X) (f : X → E) :
    g.integral f = ∫ x : BorelCarrier X, f x.val ∂g.areaMeasure := by
  rfl

/-- Surface integrability predicate with respect to `g.areaMeasure`. -/
abbrev IntegrableOnSurface {E : Type*} [NormedAddCommGroup E]
    (g : ConicalConformalMetric X) (f : X → E) : Prop :=
  Integrable (fun x : BorelCarrier X ↦ f x.val) g.areaMeasure

/-- Integrating a constant real scalar `c` over `(X, g)` yields `c * g.area`. -/
@[simp]
theorem integral_const_real (g : ConicalConformalMetric X) (c : ℝ) :
    g.integral (fun _ ↦ c) = c * g.area := by
  have _ : IsFiniteMeasure g.areaMeasure := ⟨g.areaMeasure_univ_ne_top.lt_top⟩
  rw [integral_def, MeasureTheory.integral_const, MeasureTheory.measureReal_def, smul_eq_mul,
    mul_comm, area_def]

/-- Linearity of `ConicalConformalMetric.integral` on integrable real functions. -/
theorem integral_add {g : ConicalConformalMetric X} {f₁ f₂ : X → ℝ}
    (hf₁ : g.IntegrableOnSurface f₁) (hf₂ : g.IntegrableOnSurface f₂) :
    g.integral (fun x ↦ f₁ x + f₂ x) = g.integral f₁ + g.integral f₂ :=
  MeasureTheory.integral_add hf₁ hf₂

/-- Subtraction linearity of `ConicalConformalMetric.integral` on integrable real functions. -/
theorem integral_sub {g : ConicalConformalMetric X} {f₁ f₂ : X → ℝ}
    (hf₁ : g.IntegrableOnSurface f₁) (hf₂ : g.IntegrableOnSurface f₂) :
    g.integral (fun x ↦ f₁ x - f₂ x) = g.integral f₁ - g.integral f₂ :=
  MeasureTheory.integral_sub hf₁ hf₂

/-- Scalar multiplication law for `ConicalConformalMetric.integral`. -/
theorem integral_const_mul (g : ConicalConformalMetric X) (c : ℝ) (f : X → ℝ) :
    g.integral (fun x ↦ c * f x) = c * g.integral f :=
  MeasureTheory.integral_const_mul c _

/-- Constant functions are integrable on `(X, g)`. -/
theorem integrableOnSurface_const (g : ConicalConformalMetric X) (c : ℝ) :
    g.IntegrableOnSurface (fun _ ↦ c) := by
  have _ : IsFiniteMeasure g.areaMeasure := ⟨g.areaMeasure_univ_ne_top.lt_top⟩
  exact integrable_const c

/-- The finite conical vertex set has surface measure zero. -/
theorem areaMeasure_coneSet_eq_zero (g : ConicalConformalMetric X) :
    g.areaMeasure (BorelCarrier.val ⁻¹' (g.coneSet : Set X)) = 0 := by
  have hnull : NullSingletonClass g.areaMeasure := ⟨g.areaMeasure_singleton⟩
  have hfin : (BorelCarrier.val ⁻¹' (g.coneSet : Set X)).Finite :=
    g.coneSet.finite_toSet.preimage (BorelCarrier.equiv X).injective.injOn
  exact @Set.Countable.measure_zero _ _ _ hfin.countable g.areaMeasure hnull

/-- Geodesic distance `d_ver(x)` from `x` to `g.coneSet` (`1` if `g.coneSet = ∅`). -/
def vertexDist (g : ConicalConformalMetric X) (x : X) : ℝ :=
  if h : g.coneSet.Nonempty then g.coneSet.inf' h (g.geodesicDist x) else 1

/-- Nonnegativity of `vertexDist`. -/
theorem vertexDist_nonneg (g : ConicalConformalMetric X) (x : X) :
    0 ≤ g.vertexDist x := by
  unfold vertexDist
  split_ifs with h
  · obtain ⟨p, _, h_eq⟩ := Finset.exists_mem_eq_inf' h (g.geodesicDist x)
    rw [h_eq]
    exact g.geodesicDist_nonneg x p
  · positivity

/-- Strict positivity of `vertexDist` outside `g.coneSet`. -/
theorem vertexDist_pos_of_not_mem (g : ConicalConformalMetric X) {x : X}
    (hx : x ∉ g.coneSet) : 0 < g.vertexDist x := by
  unfold vertexDist
  split_ifs with h
  · obtain ⟨p, hp, h_eq⟩ := Finset.exists_mem_eq_inf' h (g.geodesicDist x)
    rw [h_eq]
    exact g.geodesicDist_pos_of_ne x p (fun hxp ↦ hx (hxp ▸ hp))
  · exact zero_lt_one

/-- `g` is globally flat (`K ≡ 0` everywhere on `X`). -/
@[expose]
def IsFlatMetric (g : ConicalConformalMetric X) : Prop :=
  ∀ x : X, g.gaussianCurvature x = 0

/-- `g` is flat in punctured neighborhoods of all conical singularities. -/
@[expose]
def IsFlatNearCones (g : ConicalConformalMetric X) : Prop :=
  ∀ p ∈ g.coneSet, ∀ᶠ x in 𝓝 p, g.gaussianCurvature x = 0

/-- Every globally flat metric is flat near its conical singularities. -/
theorem IsFlatMetric.isFlatNearCones {g : ConicalConformalMetric X} (hg : g.IsFlatMetric) :
    g.IsFlatNearCones := fun _ _ ↦ Eventually.of_forall hg

/-- Smoothness of the conical metric factor `z ↦ ‖z‖ ^ b_p * ρ_e(z)` at every point `p : X`
(including smooth conformal metrics when `coneSet = ∅` and Troyanov polyhedral metrics). -/
def IsSmoothConicalMetric (g : ConicalConformalMetric X) : Prop :=
  ∀ p : X, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ) (φ : ℂ → ℝ),
    0 < r ∧ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X ∧ p ∈ e.source ∧ e p = 0 ∧
    e.target = Metric.ball (0 : ℂ) r ∧ (∀ q ∈ e.source, q ∈ g.coneSet → q = p) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φ (Metric.ball (0 : ℂ) r) ∧ 0 < φ 0 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → ‖z‖ ^ g.coneOrder p * g.chartRho e z = φ z) ∧
    (p ∉ g.coneSet → g.chartRho e 0 = φ 0)

/-- Canonical self-adjoint nonnegative **Friedrichs Laplace--Beltrami operator** of `g`. -/
def friedrichsLaplacian (g : ConicalConformalMetric X) : g.L2Space →ₗ.[ℂ] g.L2Space :=
  LinearPMap.friedrichsExtension g.minimalLaplacian
    g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian

/-- Unfolding identity for `friedrichsLaplacian`. -/
theorem friedrichsLaplacian_def (g : ConicalConformalMetric X) :
    g.friedrichsLaplacian =
      LinearPMap.friedrichsExtension g.minimalLaplacian
        g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian := by
  rfl

/-- Self-adjointness of `g.friedrichsLaplacian`. -/
theorem isSelfAdjoint_friedrichsLaplacian (g : ConicalConformalMetric X) :
    IsSelfAdjoint g.friedrichsLaplacian :=
  LinearPMap.isSelfAdjoint_friedrichsExtension g.minimalLaplacian
    g.dense_minimalLaplacian g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian

/-- Nonnegativity (`HasLowerBound 0`) of `g.friedrichsLaplacian`. -/
theorem nonneg_friedrichsLaplacian (g : ConicalConformalMetric X) :
    g.friedrichsLaplacian.HasLowerBound 0 :=
  LinearPMap.hasLowerBound_friedrichsExtension g.minimalLaplacian
    g.dense_minimalLaplacian g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian

/-- Operator spectral zeta function `ζ_Δ(s)` of `g.friedrichsLaplacian`. -/
@[expose]
def spectralZeta (g : ConicalConformalMetric X) : ℂ → ℂ :=
  g.friedrichsLaplacian.spectralZeta

/-- Zeta-regularized determinant `det Δ = exp(-Re ζ_Δ'(0))` of `g.friedrichsLaplacian`. -/
@[expose]
def spectralDet (g : ConicalConformalMetric X) : ℝ :=
  g.friedrichsLaplacian.spectralDet

/-- Predicate asserting meromorphic spectral zeta continuation with regularized limit `val` at
`s = 1`. -/
@[expose]
def HasRegZetaOne (g : ConicalConformalMetric X) (val : ℝ) : Prop :=
  g.friedrichsLaplacian.HasRegZetaOne g.area val

/-- Regularized value `reg ζ_Δ(1)` of `g.friedrichsLaplacian` at `s = 1`. -/
@[expose]
def regZetaOne (g : ConicalConformalMetric X) : ℝ :=
  g.friedrichsLaplacian.regZetaOne g.area

/-- Scale-homogeneous regularized spectral zeta value `reg ζ_Δ(1) - A log A / (4π)`. -/
@[expose]
def tildeRegZetaOne (g : ConicalConformalMetric X) : ℝ :=
  g.friedrichsLaplacian.tildeRegZetaOne g.area

/-- Unfolding identity for `tildeRegZetaOne`. -/
theorem tildeRegZetaOne_def (g : ConicalConformalMetric X) :
    g.tildeRegZetaOne = g.regZetaOne - g.area * Real.log g.area / (4 * Real.pi) := by
  rw [tildeRegZetaOne, regZetaOne, LinearPMap.tildeRegZetaOne_def]

/-- **Uniqueness of `minimalLaplacian` from `(coneSet, chartRho, areaMeasure)`**: two conical
conformal metrics sharing the same cone set, area measure, and conformal factor outside `coneSet`
carry identical minimal Laplacians. -/
theorem minimalLaplacian_eq_of_data_eq {g₁ g₂ : ConicalConformalMetric X}
    (hcone : g₁.coneSet = g₂.coneSet) (hmeas : g₁.areaMeasure = g₂.areaMeasure)
    (hrho : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
      x ∉ g₁.coneSet → g₁.chartRho e (e x) = g₂.chartRho e (e x)) :
    g₁.minimalLaplacian =
      LinearPMap.unitaryConj
        (@Eq.rec _ g₁.areaMeasure (fun μ _ ↦ Lp ℂ 2 g₁.areaMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
          (LinearIsometryEquiv.refl ℂ g₁.L2Space) g₂.areaMeasure hmeas).symm
        g₂.minimalLaplacian := by
  cases g₁ with
  | mk cs₁ _ ca₁ p₁ eq₁ ne₁ cr₁ rp₁ rc₁ ha₁ am₁ nz₁ nt₁ sg₁ ce₁ gd₁ gs₁ gc₁ gn₁ gp₁ gt₁ _ _ _
      gk₁ kz₁ _ ml₁ dm₁ fm₁ nm₁ di₁ aa₁ =>
  cases g₂ with
  | mk cs₂ _ ca₂ p₂ eq₂ ne₂ cr₂ rp₂ rc₂ ha₂ am₂ nz₂ nt₂ sg₂ ce₂ gd₂ gs₂ gc₂ gn₂ gp₂ gt₂ _ _ _
      gk₂ kz₂ _ ml₂ dm₂ fm₂ nm₂ di₂ aa₂ =>
  dsimp only at hcone hmeas hrho ⊢
  subst hcone hmeas
  have hid : (@Eq.rec _ am₁ (fun μ _ ↦ Lp ℂ 2 am₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
      (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 am₁)) am₁ rfl).symm =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 am₁) := rfl
  rw [hid]
  have hrefl : LinearPMap.unitaryConj (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 am₁)) ml₂ = ml₂ :=
    LinearPMap.ext (by ext x; rw [LinearPMap.mem_unitaryConj_domain_iff]; rfl) fun _ _ _ ↦ by
      rw [LinearPMap.unitaryConj_apply]; rfl
  rw [hrefl]
  have hdom : ml₁.domain = ml₂.domain := by
    ext v
    rw [di₁ v, di₂ v]
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  obtain ⟨u, hu, huv⟩ := (di₁ x).mp hx₁
  have hae₁ := aa₁ ⟨x, hx₁⟩ u hu huv
  have hae₂ := aa₂ ⟨x, hx₂⟩ u hu huv
  apply Lp.ext
  refine hae₁.trans (EventuallyEq.trans ?_ hae₂.symm)
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  split_ifs with hy
  · rfl
  · have hchart : chartAt ℂ y.val ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
      IsManifold.chart_mem_maximalAtlas y.val
    rw [hrho (chartAt ℂ y.val) hchart y.val (mem_chart_source ℂ y.val) hy]

/-- Equality of `(coneSet, chartRho, areaMeasure)` implies equality of `spectralZeta` and
`regZetaOne`. -/
theorem regZetaOne_eq_of_data_eq {g₁ g₂ : ConicalConformalMetric X}
    (hcone : g₁.coneSet = g₂.coneSet) (hmeas : g₁.areaMeasure = g₂.areaMeasure)
    (hrho : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source,
      x ∉ g₁.coneSet → g₁.chartRho e (e x) = g₂.chartRho e (e x)) :
    g₁.spectralZeta = g₂.spectralZeta ∧ g₁.regZetaOne = g₂.regZetaOne := by
  have hml := minimalLaplacian_eq_of_data_eq hcone hmeas hrho
  let U : g₂.L2Space ≃ₗᵢ[ℂ] g₁.L2Space :=
    (@Eq.rec _ g₁.areaMeasure (fun μ _ ↦ Lp ℂ 2 g₁.areaMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
      (LinearIsometryEquiv.refl ℂ g₁.L2Space) g₂.areaMeasure hmeas).symm
  have hfl : g₁.friedrichsLaplacian = LinearPMap.unitaryConj U g₂.friedrichsLaplacian := by
    rw [friedrichsLaplacian_def, friedrichsLaplacian_def,
      ← LinearPMap.friedrichsExtension_unitaryConj U g₂.dense_minimalLaplacian
        g₂.isFormalAdjoint_minimalLaplacian g₂.nonneg_minimalLaplacian]
    congr 1
  have harea : g₁.area = g₂.area := by simp [area_def, hmeas]
  refine ⟨?_, ?_⟩
  · rw [spectralZeta, spectralZeta, hfl, LinearPMap.spectralZeta_unitaryConj]
  · rw [regZetaOne, regZetaOne, hfl, harea, LinearPMap.regZetaOne_unitaryConj]

/-! ### Homothety Rescaling `t g` (`0 < t`) -/

/-- Homothety rescaling `t g` (`0 < t`) multiplying metric lengths squared and areas by `t`,
scaling `chartRho` by `(√t)⁻¹` and conjugating `t⁻¹ • minimalLaplacian` via `l2SmulMeasureIso`. -/
@[expose]
def scale (g : ConicalConformalMetric X) (t : ℝ) (ht : 0 < t) : ConicalConformalMetric X where
  coneSet := g.coneSet
  isClosed_coneSet := g.isClosed_coneSet
  coneAngle := g.coneAngle
  coneAngle_pos := g.coneAngle_pos
  coneAngle_eq_two_pi_of_not_mem := g.coneAngle_eq_two_pi_of_not_mem
  coneAngle_ne_two_pi_of_mem := g.coneAngle_ne_two_pi_of_mem
  chartRho e z := (Real.sqrt t)⁻¹ * g.chartRho e z
  chartRho_pos e he x hx hnot :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)) (g.chartRho_pos e he x hx hnot)
  chartRho_coord_change e he e' he' x hx hnot := by
    rw [g.chartRho_coord_change e he e' he' x hx hnot]
    ring
  hasConicalAsymptotic p := by
    obtain ⟨r, e, c, hr, hc, he, hp, hep, htg, hiso, hlim⟩ := g.hasConicalAsymptotic p
    refine ⟨r, e, (Real.sqrt t)⁻¹ * c, hr,
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)) hc, he, hp, hep, htg, hiso, ?_⟩
    exact (hlim.const_mul (Real.sqrt t)⁻¹).congr fun z ↦ by ring
  areaMeasure := ENNReal.ofReal t • g.areaMeasure
  areaMeasure_univ_ne_zero := by
    simp [_root_.mul_eq_zero, ht.not_ge, g.areaMeasure_univ_ne_zero]
  areaMeasure_univ_ne_top :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top g.areaMeasure_univ_ne_top
  areaMeasure_singleton x := by simp [g.areaMeasure_singleton x]
  areaMeasure_chart_eq e he s hs hms hsub := by
    simp only [smul_apply, smul_eq_mul, g.areaMeasure_chart_eq e he s hs hms hsub,
      ← lintegral_const_mul' (ENNReal.ofReal t) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w ↦ ?_
    rw [← ENNReal.ofReal_mul ht.le]
    congr 1
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    rw [mul_inv, inv_inv, mul_pow, hsq]
  geodesicDist x y := Real.sqrt t * g.geodesicDist x y
  geodesicDist_self x := by simp [g.geodesicDist_self x]
  geodesicDist_comm x y := by rw [g.geodesicDist_comm x y]
  geodesicDist_nonneg x y := mul_nonneg (Real.sqrt_nonneg t) (g.geodesicDist_nonneg x y)
  geodesicDist_pos_of_ne x y hne :=
    mul_pos (Real.sqrt_pos.mpr ht) (g.geodesicDist_pos_of_ne x y hne)
  geodesicDist_triangle x y z := by
    have htri := g.geodesicDist_triangle x y z
    calc Real.sqrt t * g.geodesicDist x z
        ≤ Real.sqrt t * (g.geodesicDist x y + g.geodesicDist y z) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg t)
      _ = Real.sqrt t * g.geodesicDist x y + Real.sqrt t * g.geodesicDist y z := mul_add _ _ _
  geodesicDist_chart_asymp e he p hp hnot := by
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    refine (g.geodesicDist_chart_asymp e he p hp hnot).congr fun x ↦ ?_
    have hden : ‖e x - e p‖ / ((Real.sqrt t)⁻¹ * g.chartRho e (e p)) =
        Real.sqrt t * (‖e x - e p‖ / g.chartRho e (e p)) := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
      ring
    rw [hden, mul_div_mul_left _ _ hst]
  geodesicDist_cone_asymp p hp e he hsrc := by
    obtain ⟨C₁, C₂, hC₁, hC₂, hev⟩ := g.geodesicDist_cone_asymp p hp e he hsrc
    refine ⟨Real.sqrt t * C₁, Real.sqrt t * C₂,
      mul_pos (Real.sqrt_pos.mpr ht) hC₁, mul_pos (Real.sqrt_pos.mpr ht) hC₂,
      hev.mono fun x hx ↦ ⟨?_, ?_⟩⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hx.1 (Real.sqrt_nonneg t)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg t)
  geodesicDist_cone_chart_asymp p hp e he hsrc hep c hc hlim := by
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hlim' : Tendsto (fun z : ℂ ↦
        ‖z‖ ^ (g.coneAngle p / (2 * Real.pi) - 1) * g.chartRho e z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Real.sqrt t * c)) := by
      refine (hlim.const_mul (Real.sqrt t)).congr fun z ↦ ?_
      field_simp [hst]
    have hbase := g.geodesicDist_cone_chart_asymp p hp e he hsrc hep (Real.sqrt t * c)
      (mul_pos (Real.sqrt_pos.mpr ht) hc) hlim'
    refine hbase.congr fun x ↦ ?_
    field_simp [hst]
  gaussianCurvature x := t⁻¹ * g.gaussianCurvature x
  gaussianCurvature_eq_zero_of_mem p hp := by simp [g.gaussianCurvature_eq_zero_of_mem p hp]
  gaussianCurvature_chart_eq e he x hx hnot := by
    have hst_inv_pos : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
    have hcont_symm : ContinuousAt e.symm (e x) :=
      (e.continuousOn_symm (e x) (e.map_source hx)).continuousAt
        (e.open_target.mem_nhds (e.map_source hx))
    have hx_compl : e.symm (e x) ∈ (g.coneSet : Set X)ᶜ := by
      rw [e.left_inv hx]
      exact hnot
    have hev : (fun w : ℂ ↦ (Real.log ((Real.sqrt t)⁻¹ * g.chartRho e w) : ℂ)) =ᶠ[𝓝 (e x)]
        fun w : ℂ ↦ (Real.log (g.chartRho e w) : ℂ) + (Real.log ((Real.sqrt t)⁻¹) : ℂ) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx),
        hcont_symm.tendsto (g.isClosed_coneSet.isOpen_compl.mem_nhds hx_compl)]
        with w hw_tgt hw_cone
      have hrho_pos : 0 < g.chartRho e w := by
        simpa only [e.right_inv hw_tgt] using
          g.chartRho_pos e he (e.symm w) (e.map_target hw_tgt) hw_cone
      rw [mul_comm, Real.log_mul hrho_pos.ne' hst_inv_pos.ne', Complex.ofReal_add]
    rw [planarLaplacian_congr_nhds hev, planarLaplacian_add_const,
      g.gaussianCurvature_chart_eq e he x hx hnot, mul_pow, inv_pow, Real.sq_sqrt ht.le]
    ring
  minimalLaplacian := LinearPMap.unitaryConj (l2SmulMeasureIso g.areaMeasure ht)
    (g.minimalLaplacian.scaleInv t)
  dense_minimalLaplacian :=
    LinearPMap.dense_unitaryConj_domain _ _ g.dense_minimalLaplacian
  isFormalAdjoint_minimalLaplacian := by
    refine LinearPMap.IsFormalAdjoint.unitaryConj fun x y ↦ ?_
    change ⟪((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian x, (y : g.L2Space)⟫_ℂ =
      ⟪(x : g.L2Space), ((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      g.isFormalAdjoint_minimalLaplacian x y]
  nonneg_minimalLaplacian := by
    rw [LinearPMap.hasLowerBound_unitaryConj_iff]
    intro x
    change (0 : ℝ) * ‖(x : g.L2Space)‖ ^ 2 ≤
      RCLike.re ⟪(x : g.L2Space), ((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian x⟫_ℂ
    rw [zero_mul, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hb := g.nonneg_minimalLaplacian x
    rw [zero_mul, RCLike.re_to_complex] at hb
    exact mul_nonneg (inv_nonneg.mpr ht.le) hb
  minimalLaplacian_domain_iff v := by
    have hc0 : ENNReal.ofReal t ≠ 0 := by simp [ht]
    have hst : (Real.sqrt t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.scaleInv_domain,
      g.minimalLaplacian_domain_iff]
    constructor
    · rintro ⟨u₀, hu₀, hae₀⟩
      refine ⟨((Real.sqrt t)⁻¹ : ℂ) • u₀, hu₀.const_smul _, ?_⟩
      rw [eventuallyEq_smul_measure_iff hc0]
      filter_upwards [coeFn_l2SmulMeasureIso_symm g.areaMeasure ht v, hae₀] with x hsymm hx₀
      have hmul := congrArg (((Real.sqrt t)⁻¹ : ℂ) * ·) (hsymm.symm.trans hx₀)
      simpa [Pi.smul_apply, ← mul_assoc, inv_mul_cancel₀ hst] using hmul
    · rintro ⟨u, hu, hae⟩
      rw [eventuallyEq_smul_measure_iff hc0] at hae
      refine ⟨(Real.sqrt t : ℂ) • u, hu.const_smul _, ?_⟩
      filter_upwards [coeFn_l2SmulMeasureIso_symm g.areaMeasure ht v, hae] with x hsymm hx
      simp [Pi.smul_apply, hsymm, hx]
  minimalLaplacian_apply_ae v u hu huv := by
    let U := l2SmulMeasureIso g.areaMeasure ht
    have hc0 : ENNReal.ofReal t ≠ 0 := by simp [ht]
    rw [eventuallyEq_smul_measure_iff hc0] at huv ⊢
    have hv_dom : U.symm (v : Lp ℂ 2 (ENNReal.ofReal t • g.areaMeasure)) ∈
        g.minimalLaplacian.domain :=
      (LinearPMap.mem_unitaryConj_domain_iff (U := U)
        (A := g.minimalLaplacian.scaleInv t)).mp v.2
    let w : g.minimalLaplacian.domain := ⟨U.symm v.1, hv_dom⟩
    have hw_u : ((w : g.L2Space) : BorelCarrier X → ℂ) =ᵐ[g.areaMeasure]
        fun x ↦ ((Real.sqrt t : ℂ) • u) x.val := by
      filter_upwards [coeFn_l2SmulMeasureIso_symm g.areaMeasure ht v.1, huv] with x hsymm hx
      simp only [w, U, Pi.smul_apply, smul_eq_mul] at hsymm ⊢
      rw [hsymm, hx]
    have hml := g.minimalLaplacian_apply_ae w ((Real.sqrt t : ℂ) • u) (hu.const_smul _) hw_u
    have hun : LinearPMap.unitaryConj U (g.minimalLaplacian.scaleInv t) v =
        U (((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian w) := by
      rw [LinearPMap.unitaryConj_apply]
      rfl
    rw [hun]
    filter_upwards [coeFn_l2SmulMeasureIso g.areaMeasure ht
      (((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian w),
      Lp.coeFn_smul ((t⁻¹ : ℝ) : ℂ) (g.minimalLaplacian w), hml] with x hU hsm hwx
    simp only [Pi.smul_apply] at hU hsm
    rw [hU, hsm, hwx]
    split_ifs with hx_cone
    · simp
    · have hcomp : (((Real.sqrt t : ℂ) • u) ∘ (chartAt ℂ x.val).symm) =
          (Real.sqrt t : ℂ) • (u ∘ (chartAt ℂ x.val).symm) := rfl
      rw [hcomp, planarLaplacian_const_smul]
      have hsqc : ((Real.sqrt t : ℂ)⁻¹) ^ 2 = (t : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt ht.le,
          Complex.ofReal_inv]
      have hst : (Real.sqrt t : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      simp only [smul_eq_mul, mul_pow, hsqc, Complex.ofReal_mul, Complex.ofReal_inv]
      calc (Real.sqrt t : ℂ)⁻¹ * ((t : ℂ)⁻¹ *
            ((g.chartRho (chartAt ℂ x.val) (chartAt ℂ x.val x.val) ^ 2 : ℂ) *
              ((Real.sqrt t : ℂ) *
                planarLaplacian (u ∘ (chartAt ℂ x.val).symm) (chartAt ℂ x.val x.val))))
          = ((Real.sqrt t : ℂ)⁻¹ * (Real.sqrt t : ℂ)) * ((t : ℂ)⁻¹ *
              (g.chartRho (chartAt ℂ x.val) (chartAt ℂ x.val x.val) ^ 2 : ℂ) *
                planarLaplacian (u ∘ (chartAt ℂ x.val).symm) (chartAt ℂ x.val x.val)) := by ring
        _ = (t : ℂ)⁻¹ * (g.chartRho (chartAt ℂ x.val) (chartAt ℂ x.val x.val) ^ 2 : ℂ) *
              planarLaplacian (u ∘ (chartAt ℂ x.val).symm) (chartAt ℂ x.val x.val) := by
            rw [inv_mul_cancel₀ hst, one_mul]

/-- Area scales linearly under `g.scale t ht`. -/
@[simp, grind =]
theorem area_scale (g : ConicalConformalMetric X) {t : ℝ} (ht : 0 < t) :
    (g.scale t ht).area = t * g.area := by
  simp [area_def, scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]

/-- `IsSmoothConicalMetric` is preserved under `g.scale t ht`. -/
theorem IsSmoothConicalMetric.scale {g : ConicalConformalMetric X} (hg : g.IsSmoothConicalMetric)
    {t : ℝ} (ht : 0 < t) : (g.scale t ht).IsSmoothConicalMetric := by
  intro p
  obtain ⟨r, e, φ, hr, he, hp, hep, htg, hiso, hcont, hpos, heq, h0⟩ := hg p
  refine ⟨r, e, fun z ↦ (Real.sqrt t)⁻¹ * φ z, hr, he, hp, hep, htg, hiso,
    contDiffOn_const.mul hcont, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)) hpos,
    fun z hz hz0 ↦ ?_, fun hp_not ↦ ?_⟩
  · change ‖z‖ ^ g.coneOrder p * ((Real.sqrt t)⁻¹ * g.chartRho e z) = (Real.sqrt t)⁻¹ * φ z
    rw [← heq z hz hz0]
    ring
  · change (Real.sqrt t)⁻¹ * g.chartRho e 0 = (Real.sqrt t)⁻¹ * φ 0
    rw [h0 hp_not]

/-- The Friedrichs Laplacian of `g.scale t ht` equals `U (t⁻¹ • g.friedrichsLaplacian) U⁻¹`. -/
theorem friedrichsLaplacian_scale (g : ConicalConformalMetric X) {t : ℝ} (ht : 0 < t) :
    (g.scale t ht).friedrichsLaplacian =
      LinearPMap.unitaryConj (l2SmulMeasureIso g.areaMeasure ht)
        (g.friedrichsLaplacian.scaleInv t) := by
  let U := l2SmulMeasureIso g.areaMeasure ht
  have h1 := LinearPMap.friedrichsExtension_unitaryConj U
    (T := g.minimalLaplacian.scaleInv t) g.dense_minimalLaplacian
    (fun x y ↦ by
      change ⟪((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian x, (y : g.L2Space)⟫_ℂ =
        ⟪(x : g.L2Space), ((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian y⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        g.isFormalAdjoint_minimalLaplacian x y])
    (fun x ↦ by
      change (0 : ℝ) * ‖(x : g.L2Space)‖ ^ 2 ≤
        RCLike.re ⟪(x : g.L2Space), ((t⁻¹ : ℝ) : ℂ) • g.minimalLaplacian x⟫_ℂ
      rw [zero_mul, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
      have hb := g.nonneg_minimalLaplacian x
      rw [zero_mul, RCLike.re_to_complex] at hb
      exact mul_nonneg (inv_nonneg.mpr ht.le) hb)
  have h2 := LinearPMap.friedrichsExtension_scaleInv g.dense_minimalLaplacian
    g.isFormalAdjoint_minimalLaplacian g.nonneg_minimalLaplacian ht
  rw [friedrichsLaplacian_def, friedrichsLaplacian_def]
  change LinearPMap.friedrichsExtension
      (LinearPMap.unitaryConj U (g.minimalLaplacian.scaleInv t)) _ _ = _
  rw [h1, h2]

/-- Spectral zeta rescaling under `g.scale t ht` (`s ≠ 1`). -/
theorem spectralZeta_scale {g : ConicalConformalMetric X} {t : ℝ} (ht : 0 < t)
    (hex : ∃ ζ, g.friedrichsLaplacian.IsSpectralZetaContinuation ζ) {s : ℂ} (hs : s ≠ 1) :
    (g.scale t ht).spectralZeta s = (t : ℂ) ^ s * g.spectralZeta s := by
  have heq : (g.scale t ht).spectralZeta s =
      (LinearPMap.unitaryConj (l2SmulMeasureIso g.areaMeasure ht)
        (g.friedrichsLaplacian.scaleInv t)).spectralZeta s :=
    congrFun (congrArg LinearPMap.spectralZeta (friedrichsLaplacian_scale g ht)) s
  rw [heq, LinearPMap.spectralZeta_unitaryConj, spectralZeta]
  exact LinearPMap.spectralZeta_scaleInv ht hex hs

/-- Homothety transformation of `HasRegZetaOne` under `g.scale t ht`. -/
theorem HasRegZetaOne.scale {g : ConicalConformalMetric X} {val t : ℝ}
    (h : g.HasRegZetaOne val) (ht : 0 < t) :
    (g.scale t ht).HasRegZetaOne (t * val + t * g.area * Real.log t / (4 * Real.pi)) := by
  have heq : (g.scale t ht).HasRegZetaOne (t * val + t * g.area * Real.log t / (4 * Real.pi)) ↔
      (LinearPMap.unitaryConj (l2SmulMeasureIso g.areaMeasure ht)
        (g.friedrichsLaplacian.scaleInv t)).HasRegZetaOne (t * g.area)
        (t * val + t * g.area * Real.log t / (4 * Real.pi)) := by
    unfold HasRegZetaOne
    rw [area_scale g ht]
    exact Eq.to_iff (congrFun (congrFun (congrArg LinearPMap.HasRegZetaOne
      (friedrichsLaplacian_scale g ht)) (t * g.area)) _)
  exact heq.mpr ((LinearPMap.HasRegZetaOne.scaleInv h ht).unitaryConj _)

/-- Homothety transformation of `regZetaOne` under `g.scale t ht`. -/
theorem regZetaOne_scale {g : ConicalConformalMetric X} {val t : ℝ}
    (h : g.HasRegZetaOne val) (ht : 0 < t) :
    (g.scale t ht).regZetaOne =
      t * g.regZetaOne + t * g.area * Real.log t / (4 * Real.pi) := by
  have heq : (g.scale t ht).regZetaOne =
      (LinearPMap.unitaryConj (l2SmulMeasureIso g.areaMeasure ht)
        (g.friedrichsLaplacian.scaleInv t)).regZetaOne (t * g.area) := by
    rw [regZetaOne, area_scale g ht]
    exact congrFun (congrArg LinearPMap.regZetaOne (friedrichsLaplacian_scale g ht)) (t * g.area)
  rw [heq, LinearPMap.regZetaOne_unitaryConj, regZetaOne]
  exact LinearPMap.regZetaOne_scaleInv h ht

/-- Exact scale-homogeneity `(t g).tildeRegZetaOne = t * g.tildeRegZetaOne` of the normalized
spectral zeta invariant. -/
theorem tildeRegZetaOne_scale {g : ConicalConformalMetric X} {val t : ℝ}
    (h : g.HasRegZetaOne val) (ht : 0 < t) :
    (g.scale t ht).tildeRegZetaOne = t * g.tildeRegZetaOne := by
  have heq : (g.scale t ht).tildeRegZetaOne =
      (LinearPMap.unitaryConj (l2SmulMeasureIso g.areaMeasure ht)
        (g.friedrichsLaplacian.scaleInv t)).tildeRegZetaOne (t * g.area) := by
    rw [tildeRegZetaOne, area_scale g ht]
    exact congrFun (congrArg LinearPMap.tildeRegZetaOne (friedrichsLaplacian_scale g ht))
      (t * g.area)
  rw [heq, LinearPMap.tildeRegZetaOne_unitaryConj, tildeRegZetaOne]
  exact LinearPMap.tildeRegZetaOne_scaleInv h g.area_pos ht

end GeneralSurface

end ConicalConformalMetric

/-! ### Green Kernels, Robin Mass, and Marked Riemann Surface Verlinde Potentials -/

/-- Axiomatic characterization of the Green kernel `G(x, y)` of the Friedrichs Laplacian on
`(X, g)`: symmetry, diagonal normalization `G(x, x) = 0`, integrability with zero mean in `x`,
logarithmic singularities `-log d(x, y) / β_y` at regular and conical points, boundedness near
conical vertices, global off-diagonal continuity on `X \ {y}`, and the distributional Green PDE. -/
structure IsGreenKernel {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X) (G : X → X → ℝ) : Prop where
  /-- Symmetry `G(x, y) = G(y, x)`. -/
  symm : ∀ x y : X, G x y = G y x
  /-- Canonical diagonal zeroing convention `G(x, x) = 0`. -/
  diag_eq_zero : ∀ x : X, G x x = 0
  /-- Surface integrability in the first argument. -/
  integrable : ∀ y : X, g.IntegrableOnSurface (fun x ↦ G x y)
  /-- Orthogonality to constants: `∫_X G(x, y) dS(x) = 0`. -/
  integral_eq_zero : ∀ y : X, g.integral (fun x ↦ G x y) = 0
  /-- Existence of the Robin mass limit at every smooth point `y ∉ g.coneSet`. -/
  robin_tendsto : ∀ y ∉ g.coneSet, ∃ m : ℝ,
    Tendsto (fun x : X ↦ G x y + Real.log (g.geodesicDist x y) / (2 * Real.pi))
      (𝓝[≠] y) (𝓝 m)
  /-- Existence of the conical Robin mass limit `G(x, y) + log d(x, y) / β_y` at every conical
  vertex `y ∈ g.coneSet`. -/
  cone_robin_tendsto : ∀ y ∈ g.coneSet, ∃ m : ℝ,
    Tendsto (fun x : X ↦ G x y + Real.log (g.geodesicDist x y) / g.coneAngle y)
      (𝓝[≠] y) (𝓝 m)
  /-- Boundedness of `x ↦ G(x, y)` near every conical vertex when `y ∉ g.coneSet`. -/
  bounded_near_cones : ∀ y ∉ g.coneSet, ∀ p ∈ g.coneSet,
    ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] p, |G x y| ≤ C
  /-- Distributional Green PDE `∫_X G(x, y) (Δ u)(x) dS(x) = u(y) - A⁻¹ ∫_X u dS` for smooth test
  functions `u` compactly supported away from `g.coneSet` and `y ∉ g.coneSet`. -/
  green_pde : ∀ y ∉ g.coneSet, ∀ u : X → ℂ, IsSmoothCompactAwayFromCones g.coneSet u →
    g.integral (fun x : X ↦
      (G x y : ℂ) *
        (by
          classical
          exact if x ∈ g.coneSet then 0
          else (g.chartRho (chartAt ℂ x) (chartAt ℂ x x) ^ 2 : ℂ) *
            planarLaplacian (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))) =
      u y - ((g.area : ℂ)⁻¹) * g.integral u
  /-- Full off-diagonal continuity of `x ↦ G(x, y)` on `{y}ᶜ` for every `y : X` (including
  across conical singularities). -/
  continuousOn_compl_singleton : ∀ y : X, ContinuousOn (fun x ↦ G x y) {y}ᶜ

/-- Continuity of `x ↦ G(x, y)` on `X \ (g.coneSet ∪ {y})` for every `y ∉ g.coneSet`. -/
theorem IsGreenKernel.continuousOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {g : ConicalConformalMetric X} {G : X → X → ℝ}
    (hG : IsGreenKernel g G) (y : X) (_hy : y ∉ g.coneSet) :
    ContinuousOn (fun x ↦ G x y) ((g.coneSet : Set X) ∪ {y})ᶜ :=
  (hG.continuousOn_compl_singleton y).mono fun _ hx hm ↦ hx (Or.inr hm)

/-- Canonical Robin mass `m(y) = lim_{x → y, x ≠ y} (G(x, y) + log d(x, y) / (2π))`. -/
@[expose]
def robinMassFrom {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (g : ConicalConformalMetric X) (G : X → X → ℝ) (y : X) : ℝ :=
  limUnder (𝓝[≠] y) (fun x : X ↦ G x y + Real.log (g.geodesicDist x y) / (2 * Real.pi))

/-- Canonical Green kernel `G(x, y)` of `(X, g)` when a Green kernel exists (`0` otherwise). -/
def ConicalConformalMetric.greenKernel {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X) : X → X → ℝ := by
  classical
  exact if h : ∃ G : X → X → ℝ, IsGreenKernel g G then Classical.choose h else fun _ _ ↦ 0

/-- `g.greenKernel` satisfies `IsGreenKernel g` whenever a Green kernel exists on `(X, g)`. -/
theorem ConicalConformalMetric.isGreenKernel_greenKernel_of_exists {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X)
    (hex : ∃ G : X → X → ℝ, IsGreenKernel g G) : IsGreenKernel g g.greenKernel := by
  classical
  rw [greenKernel, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Canonical pointwise Robin mass `m(y)` of `(X, g)` induced by `g.greenKernel`. -/
@[expose]
def ConicalConformalMetric.robinMass {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X) : X → ℝ :=
  robinMassFrom g g.greenKernel

/-- Pointwise relation expressing `g.robinMass y` in terms of `robinMassFrom g g.greenKernel`. -/
theorem ConicalConformalMetric.robinMass_eq_robinMassFrom {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X) (y : X) :
    g.robinMass y = robinMassFrom g g.greenKernel y :=
  rfl

end PaperLib.ConicalSurface
