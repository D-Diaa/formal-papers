module

public import PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicityCore1
public import PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic
public import PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonicCore1

/-!
# Tilt-Excess Inequality, Lipschitz Approximation, and Harmonic Blow-Up

Core regularity estimates for rectifiable varifolds with bounded generalized mean curvature:
1. The Caccioppoli / tilt-excess inequality bounding the tilt excess on a half-ball by the
   height excess and a mean-curvature term.
2. Lipschitz graph approximation of cone-bounded good sets via McShane extension, together
   with a Vitali covering measure estimate for the bad tilt-excess set.
3. Harmonic blow-up convergence for minimal surface graphs, quadratic excess decay from
   second-order Taylor bounds, and geometric excess-decay iteration.
-/

@[expose] public section

namespace PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonic

open scoped BigOperators NNReal
open MeasureTheory Filter Topology
open PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity

/-! ### Section 1: Projections, Hilbert–Schmidt Norm, and Tilt/Height Excess -/

/-- **Bad-Set Measure Estimate**: the varifold weight of any finite union of bad balls
covering points where `tiltExcess > δ` is bounded by `5^k M δ⁻¹ r^k tiltExcess(x₀, r)`. -/
theorem badTiltSet_measure_le {n k : ℕ} {V : RectifiableVarifold n k}
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) {r δ M : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hM : 0 ≤ M)
    {ι : Type*} (s : Finset ι) (c : ι → Euc n) (ρ : ι → ℝ)
    (hc : ∀ i ∈ s, c i ∈ Metric.ball x₀ (r / 2))
    (hρ : ∀ i ∈ s, ρ i ∈ Set.Ioc 0 (r / 2))
    (hbad : ∀ i ∈ s, δ < tiltExcess V P (c i) (ρ i))
    (hmass : ∀ i ∈ s, massRatio V.weight k (c i) (5 * ρ i) ≤ M) :
    (V.weight (⋃ i ∈ s, Metric.ball (c i) (ρ i))).toReal ≤
      5 ^ k * M * δ⁻¹ * r ^ k * tiltExcess V P x₀ r := by
  have : IsFiniteMeasureOnCompacts V.weight := V.locallyFinite
  have hball_lt_top : ∀ x R, V.weight (Metric.ball x R) < ⊤ := fun x R =>
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall x R).measure_lt_top
  obtain ⟨t, hts, hdisj, hcover⟩ :=
    finite_vitali_five_covering s c ρ (fun i hi => (hρ i hi).1)
  have hmeas_le : V.weight (⋃ i ∈ s, Metric.ball (c i) (ρ i)) ≤
      ∑ j ∈ t, V.weight (Metric.ball (c j) (5 * ρ j)) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le t _)
  have hsum_ne_top : ∑ j ∈ t, V.weight (Metric.ball (c j) (5 * ρ j)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun j _ => hball_lt_top (c j) (5 * ρ j)).ne
  have htoReal_le : (V.weight (⋃ i ∈ s, Metric.ball (c i) (ρ i))).toReal ≤
      ∑ j ∈ t, (V.weight (Metric.ball (c j) (5 * ρ j))).toReal := by
    rw [← ENNReal.toReal_sum fun j _ => (hball_lt_top (c j) (5 * ρ j)).ne]
    exact ENNReal.toReal_mono hsum_ne_top hmeas_le
  let f : Euc n → ℝ := fun y => hsNormSq (planeProj (V.tangentPlane y) - planeProj P)
  have hf_meas : Measurable f := by
    have hf_eq : f = fun y => ∑ i : Fin n, ∑ j : Fin n,
        (inner ℝ (planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ)))
            (EuclideanSpace.single j (1 : ℝ)) -
          inner ℝ (planeProj P (EuclideanSpace.single i (1 : ℝ)))
            (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
      funext y
      simp only [f, hsNormSq, sub_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_sub_left, EuclideanSpace.inner_single_right]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hf_eq]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((V.measurable_proj i j).sub measurable_const).pow_const 2
  have hproj_norm : ∀ (S : Submodule ℝ (Euc n)) (v : Euc n), ‖planeProj S v‖ ≤ ‖v‖ := by
    intro S v
    simpa [planeProj] using S.norm_orthogonalProjectionOnto_apply_le v
  have hf_bdd : ∀ y, ‖f y‖ ≤ 4 * (n : ℝ) := by
    intro y
    rw [Real.norm_of_nonneg (hsNormSq_nonneg _)]
    have hterm : ∀ i : Fin n,
        ‖(planeProj (V.tangentPlane y) - planeProj P) (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 ≤
          (4 : ℝ) := by
      intro i
      have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      have h1 : ‖(planeProj (V.tangentPlane y) - planeProj P) (EuclideanSpace.single i (1 : ℝ))‖ ≤
          2 := by
        calc ‖planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ)) -
                planeProj P (EuclideanSpace.single i (1 : ℝ))‖
            ≤ ‖planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ))‖ +
                ‖planeProj P (EuclideanSpace.single i (1 : ℝ))‖ := norm_sub_le _ _
          _ ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ + ‖EuclideanSpace.single i (1 : ℝ)‖ :=
              add_le_add (hproj_norm _ _) (hproj_norm _ _)
          _ = 2 := by rw [he]; norm_num
      nlinarith [norm_nonneg ((planeProj (V.tangentPlane y) - planeProj P)
        (EuclideanSpace.single i (1 : ℝ)))]
    calc f y = ∑ i : Fin n,
            ‖(planeProj (V.tangentPlane y) - planeProj P) (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 :=
          rfl
      _ ≤ ∑ _ : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * (n : ℝ) := by simp [mul_comm]
  have hf_int : IntegrableOn f (Metric.ball x₀ r) V.weight :=
    IntegrableOn.of_bound (hball_lt_top x₀ r) hf_meas.aestronglyMeasurable (4 * (n : ℝ))
      (Eventually.of_forall hf_bdd)
  have hball_sub : ∀ j ∈ t, Metric.ball (c j) (ρ j) ⊆ Metric.ball x₀ r := by
    intro j hjt y hy
    have hjs : j ∈ s := hts hjt
    rw [Metric.mem_ball] at hy ⊢
    have hcd : dist (c j) x₀ < r / 2 := Metric.mem_ball.mp (hc j hjs)
    have hρle : ρ j ≤ r / 2 := (hρ j hjs).2
    calc dist y x₀ ≤ dist y (c j) + dist (c j) x₀ := dist_triangle y (c j) x₀
      _ < ρ j + r / 2 := add_lt_add hy hcd
      _ ≤ r / 2 + r / 2 := by linarith
      _ = r := by ring
  have hterm_le : ∀ j ∈ t, (V.weight (Metric.ball (c j) (5 * ρ j))).toReal ≤
      5 ^ k * M * δ⁻¹ * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by
    intro j hjt
    have hjs : j ∈ s := hts hjt
    have hρpos : 0 < ρ j := (hρ j hjs).1
    have h5ρpos : 0 < 5 * ρ j := by positivity
    have hm : (5 * ρ j)⁻¹ ^ k * (V.weight (Metric.ball (c j) (5 * ρ j))).toReal ≤ M := by
      simpa [massRatio] using hmass j hjs
    have hm_mul : (V.weight (Metric.ball (c j) (5 * ρ j))).toReal ≤ (5 * ρ j) ^ k * M := by
      have h1 := mul_le_mul_of_nonneg_left hm (pow_nonneg h5ρpos.le k)
      have h2 : (5 * ρ j) ^ k * ((5 * ρ j)⁻¹ ^ k *
          (V.weight (Metric.ball (c j) (5 * ρ j))).toReal) =
          (V.weight (Metric.ball (c j) (5 * ρ j))).toReal := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h5ρpos.ne', one_pow, one_mul]
      linarith
    have hb : δ < (ρ j)⁻¹ ^ k * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by
      simpa [tiltExcess, f] using hbad j hjs
    have hρk_le : (ρ j) ^ k ≤ δ⁻¹ * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by
      have h1 := mul_le_mul_of_nonneg_left hb.le (pow_nonneg hρpos.le k)
      have h2 : (ρ j) ^ k * ((ρ j)⁻¹ ^ k * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight) =
          ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρpos.ne', one_pow, one_mul]
      have h3 : (ρ j) ^ k * δ ≤ ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
      have h5 : δ⁻¹ * ((ρ j) ^ k * δ) = (ρ j) ^ k := by
        rw [← mul_assoc, mul_comm δ⁻¹, mul_assoc, inv_mul_cancel₀ hδ.ne', mul_one]
      linarith
    calc (V.weight (Metric.ball (c j) (5 * ρ j))).toReal
        ≤ (5 * ρ j) ^ k * M := hm_mul
      _ = 5 ^ k * M * (ρ j) ^ k := by rw [mul_pow]; ring
      _ ≤ 5 ^ k * M * (δ⁻¹ * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight) :=
          mul_le_mul_of_nonneg_left hρk_le (by positivity)
      _ = 5 ^ k * M * δ⁻¹ * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by ring
  have hbiUnion_eq : ∑ j ∈ t, ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight =
      ∫ y in ⋃ j ∈ t, Metric.ball (c j) (ρ j), f y ∂V.weight := by
    symm
    refine integral_biUnion_finset t (fun j _ => Metric.isOpen_ball.measurableSet) ?_ ?_
    · intro i hi j hj hij
      exact hdisj i hi j hj hij
    · intro j hj
      exact hf_int.mono_set (hball_sub j hj)
  have hbiUnion_sub : (⋃ j ∈ t, Metric.ball (c j) (ρ j)) ⊆ Metric.ball x₀ r :=
    Set.iUnion₂_subset hball_sub
  have hint_le : ∫ y in ⋃ j ∈ t, Metric.ball (c j) (ρ j), f y ∂V.weight ≤
      ∫ y in Metric.ball x₀ r, f y ∂V.weight :=
    setIntegral_mono_set hf_int
      (Eventually.of_forall fun y => hsNormSq_nonneg _)
      (Eventually.of_forall fun y hy => hbiUnion_sub hy)
  have hr_eq : r ^ k * tiltExcess V P x₀ r = ∫ y in Metric.ball x₀ r, f y ∂V.weight := by
    rw [tiltExcess, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  calc (V.weight (⋃ i ∈ s, Metric.ball (c i) (ρ i))).toReal
      ≤ ∑ j ∈ t, (V.weight (Metric.ball (c j) (5 * ρ j))).toReal := htoReal_le
    _ ≤ ∑ j ∈ t, (5 ^ k * M * δ⁻¹ * ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight) :=
        Finset.sum_le_sum hterm_le
    _ = 5 ^ k * M * δ⁻¹ * ∑ j ∈ t, ∫ y in Metric.ball (c j) (ρ j), f y ∂V.weight := by
        rw [← Finset.mul_sum]
    _ = 5 ^ k * M * δ⁻¹ * ∫ y in ⋃ j ∈ t, Metric.ball (c j) (ρ j), f y ∂V.weight := by
        rw [hbiUnion_eq]
    _ ≤ 5 ^ k * M * δ⁻¹ * ∫ y in Metric.ball x₀ r, f y ∂V.weight :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 5 ^ k * M * δ⁻¹ * (r ^ k * tiltExcess V P x₀ r) := by rw [hr_eq]
    _ = 5 ^ k * M * δ⁻¹ * r ^ k * tiltExcess V P x₀ r := by ring

/-! ### Section 3: Harmonic Blow-Up and Excess Decay -/

/-- Pointwise Dirichlet inner product `⟨∇u(x), ∇φ(x)⟩` on `ℝᵏ`. -/
noncomputable def dirichletInner {k : ℕ} (u φ : Euc k → ℝ) (x : Euc k) : ℝ :=
  ∑ i : Fin k,
    fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) *
    fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- A function `u : ℝᵏ → ℝ` is weakly harmonic on `B(0, r)` if `∫ ⟨∇u, ∇φ⟩ = 0` for all
`C¹` test functions `φ` compactly supported inside `B(0, r)`. -/
def IsWeaklyHarmonicOn {k : ℕ} (u : Euc k → ℝ) (r : ℝ) : Prop :=
  ∀ φ : Euc k → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Metric.ball (0 : Euc k) r →
    ∫ x in Metric.ball (0 : Euc k) r, dirichletInner u φ x = 0

/-- Normalized `L²` height excess of a function `w : ℝᵏ → ℝ` relative to its first-order
Taylor approximation at `0` on `B(0, r)`. -/
noncomputable def fnHeightExcess {k : ℕ} (w : Euc k → ℝ) (r : ℝ) : ℝ :=
  r⁻¹ ^ (k + 2) * ∫ x in Metric.ball (0 : Euc k) r, (w x - w 0 - fderiv ℝ w 0 x) ^ 2

/-- Elementary linearization error for the minimal surface operator:
`|(1 + t^2)^(-1/2) - 1| ≤ t^2` for all `t : ℝ`. -/
lemma minimalSurface_weight_error (t : ℝ) :
    |(1 + t ^ 2) ^ (-(1 / 2 : ℝ)) - 1| ≤ t ^ 2 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hpow : (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + t ^ 2))⁻¹ := by
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have hsq1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := by linarith
  have hsq_le : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hinv : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
  rw [hpow, abs_of_nonpos (by linarith)]
  have hsub :
      1 - (Real.sqrt (1 + t ^ 2))⁻¹ =
        (Real.sqrt (1 + t ^ 2) - 1) * (Real.sqrt (1 + t ^ 2))⁻¹ := by
    field_simp
  nlinarith

/-- Pointwise comparison between the scaled minimal surface integrand and the Dirichlet
inner product. -/
lemma scaled_minimalSurface_integrand_sub_le {k : ℕ} (u φ : Euc k → ℝ) (ε : ℝ) (hε : 0 < ε)
    (x : Euc k) :
    |ε⁻¹ * ((1 + ‖fderiv ℝ u x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * dirichletInner u φ x) -
      dirichletInner (fun y => ε⁻¹ * u y) φ x| ≤
      ε ^ 2 * ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ ^ 3 * ‖fderiv ℝ φ x‖ * (k : ℝ) := by
  by_cases hu : DifferentiableAt ℝ u x
  · have hfv : fderiv ℝ (fun y => ε⁻¹ * u y) x = ε⁻¹ • fderiv ℝ u x :=
      (hu.hasFDerivAt.const_mul ε⁻¹).fderiv
    have hdir : dirichletInner (fun y => ε⁻¹ * u y) φ x = ε⁻¹ * dirichletInner u φ x := by
      simp only [dirichletInner, hfv, smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    have hnorm : ‖fderiv ℝ u x‖ = ε * ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ := by
      rw [hfv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      field_simp [hε.ne']
    have hinner : |dirichletInner (fun y => ε⁻¹ * u y) φ x| ≤
        ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ * ‖fderiv ℝ φ x‖ * (k : ℝ) := by
      unfold dirichletInner
      calc
        |∑ i : Fin k, fderiv ℝ (fun y => ε⁻¹ * u y) x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))|
          ≤ ∑ i : Fin k, |fderiv ℝ (fun y => ε⁻¹ * u y) x (EuclideanSpace.single i (1 : ℝ)) *
              fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ * ‖fderiv ℝ φ x‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have h1 : |fderiv ℝ (fun y => ε⁻¹ * u y) x (EuclideanSpace.single i (1 : ℝ))| ≤
                ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ := by
              simpa [Real.norm_eq_abs, PiLp.norm_single] using
                (fderiv ℝ (fun y => ε⁻¹ * u y) x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            have h2 : |fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))| ≤ ‖fderiv ℝ φ x‖ := by
              simpa [Real.norm_eq_abs, PiLp.norm_single] using
                (fderiv ℝ φ x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ * ‖fderiv ℝ φ x‖ * (k : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    calc
      |ε⁻¹ * ((1 + ‖fderiv ℝ u x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * dirichletInner u φ x) -
          dirichletInner (fun y => ε⁻¹ * u y) φ x|
        = |(1 + ‖fderiv ℝ u x‖ ^ 2) ^ (-(1 / 2 : ℝ)) - 1| *
            |dirichletInner (fun y => ε⁻¹ * u y) φ x| := by
          rw [← abs_mul]
          congr 1
          rw [hdir]
          ring
      _ ≤ ‖fderiv ℝ u x‖ ^ 2 *
            (‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ * ‖fderiv ℝ φ x‖ * (k : ℝ)) :=
          mul_le_mul (minimalSurface_weight_error ‖fderiv ℝ u x‖) hinner
            (abs_nonneg _) (sq_nonneg _)
      _ = ε ^ 2 * ‖fderiv ℝ (fun y => ε⁻¹ * u y) x‖ ^ 3 * ‖fderiv ℝ φ x‖ * (k : ℝ) := by
          rw [hnorm]
          ring
  · have hnot : ¬ DifferentiableAt ℝ (fun y => ε⁻¹ * u y) x := by
      intro h
      apply hu
      have h' := h.const_mul ε
      have heq : (fun y => ε * (ε⁻¹ * u y)) = u := by
        ext y
        field_simp [hε.ne']
      rwa [heq] at h'
    simp only [dirichletInner, fderiv_zero_of_not_differentiableAt hu,
      fderiv_zero_of_not_differentiableAt hnot, zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, sub_self, abs_zero]
    positivity

/-- **Harmonic Blow-Up Theorem**: if scaled `C¹` minimal surface graphs `ε_m⁻¹ u_m` converge
in `C¹` on compact subsets of `B(0, 1)` to `w` as `ε_m → 0`, and their scaled weak minimal
surface residuals vanish, then the blow-up limit `w` is weakly harmonic on `B(0, 1)`. -/
theorem blowup_isWeaklyHarmonic {k : ℕ} (ε : ℕ → ℝ) (u : ℕ → Euc k → ℝ) (w : Euc k → ℝ)
    (hε_pos : ∀ m, 0 < ε m) (hε_zero : Tendsto ε atTop (nhds 0))
    (hu_c1 : ∀ m, ContDiffOn ℝ 1 (u m) (Metric.ball (0 : Euc k) 1))
    (hw_cont : ContinuousOn (fderiv ℝ w) (Metric.ball (0 : Euc k) 1))
    (hconv : ∀ K ⊆ Metric.ball (0 : Euc k) 1, IsCompact K →
      TendstoUniformlyOn (fun m x => fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x)
        (fderiv ℝ w) atTop K)
    (hres : ∀ φ : Euc k → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Metric.ball (0 : Euc k) 1 →
      Tendsto (fun m => (ε m)⁻¹ * ∫ x in Metric.ball (0 : Euc k) 1,
        (1 + ‖fderiv ℝ (u m) x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * dirichletInner (u m) φ x)
        atTop (nhds 0)) :
    IsWeaklyHarmonicOn w 1 := by
  intro φ hφ hsupp
  set K : Set (Euc k) := tsupport φ
  have hK_closed : IsClosed K := isClosed_tsupport φ
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Euc k) 1).of_isClosed_subset hK_closed
      (hsupp.trans Metric.ball_subset_closedBall)
  have hK_fin : volume K < ⊤ := hK_compact.measure_lt_top
  have hφ_zero : ∀ x ∉ K, fderiv ℝ φ x = 0 := by
    intro x hx
    have h0 : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with y hy
      by_contra h
      exact hy (subset_tsupport φ h)
    rw [h0.fderiv_eq]
    simp
  have hdir_zero : ∀ (g : Euc k → ℝ) (x : Euc k), x ∉ K → dirichletInner g φ x = 0 := by
    intro g x hx
    simp [dirichletInner, hφ_zero x hx]
  have hint_eq : ∀ f : Euc k → ℝ, (∀ x ∉ K, f x = 0) →
      ∫ x in Metric.ball (0 : Euc k) 1, f x = ∫ x in K, f x := by
    intro f hf
    rw [← integral_indicator measurableSet_ball, ← integral_indicator hK_meas]
    congr 1
    ext x
    by_cases hx : x ∈ K
    · simp [hx, hsupp hx]
    · simp [hx, hf x hx]
  have hφ_cont : ContinuousOn (fderiv ℝ φ) K :=
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  have hw_contK : ContinuousOn (fderiv ℝ w) K := hw_cont.mono hsupp
  have hu_contK : ∀ m, ContinuousOn (fderiv ℝ (u m)) K := by
    intro m
    have h1 := (hu_c1 m).continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn le_rfl
    have h2 : ContinuousOn (fderiv ℝ (u m)) (Metric.ball (0 : Euc k) 1) :=
      h1.congr fun x hx => (fderivWithin_of_isOpen Metric.isOpen_ball hx).symm
    exact h2.mono hsupp
  have hv_contK : ∀ m, ContinuousOn (fderiv ℝ (fun y => (ε m)⁻¹ * u m y)) K := by
    intro m
    have hv_c1 : ContDiffOn ℝ 1 (fun y => (ε m)⁻¹ * u m y) (Metric.ball (0 : Euc k) 1) :=
      contDiffOn_const.mul (hu_c1 m)
    have h1 := hv_c1.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn le_rfl
    have h2 : ContinuousOn (fderiv ℝ (fun y => (ε m)⁻¹ * u m y)) (Metric.ball (0 : Euc k) 1) :=
      h1.congr fun x hx => (fderivWithin_of_isOpen Metric.isOpen_ball hx).symm
    exact h2.mono hsupp
  have hdir_cont : ∀ g : Euc k → ℝ, ContinuousOn (fderiv ℝ g) K →
      ContinuousOn (dirichletInner g φ) K := by
    intro g hg
    have hsum : ∀ s : Finset (Fin k), ContinuousOn (fun x => ∑ i ∈ s,
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) K := by
      intro s
      refine Finset.induction_on s (by simp [continuousOn_const]) fun i t hit ih => ?_
      have hi : ContinuousOn (fun x =>
          fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) K := by
        have hev := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous
        exact (hev.comp_continuousOn hg).mul (hev.comp_continuousOn hφ_cont)
      simpa [Finset.sum_insert hit, Pi.add_def] using hi.add ih
    exact hsum Finset.univ
  obtain ⟨Cφ, hCφ⟩ := hK_compact.exists_bound_of_continuousOn hφ_cont
  set Mφ : ℝ := max Cφ 0
  have hMφ_nonneg : 0 ≤ Mφ := le_max_right _ _
  have hMφ_bound : ∀ x ∈ K, ‖fderiv ℝ φ x‖ ≤ Mφ := fun x hx => (hCφ x hx).trans (le_max_left _ _)
  obtain ⟨Cw, hCw⟩ := hK_compact.exists_bound_of_continuousOn hw_contK
  set Mw : ℝ := max Cw 0
  have hMw_nonneg : 0 ≤ Mw := le_max_right _ _
  have hMw_bound : ∀ x ∈ K, ‖fderiv ℝ w x‖ ≤ Mw := fun x hx => (hCw x hx).trans (le_max_left _ _)
  set fA : ℕ → Euc k → ℝ := fun m x =>
    (ε m)⁻¹ * ((1 + ‖fderiv ℝ (u m) x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * dirichletInner (u m) φ x)
  set fB : ℕ → Euc k → ℝ := fun m x => dirichletInner (fun y => (ε m)⁻¹ * u m y) φ x
  set A : ℕ → ℝ := fun m => ∫ x in K, fA m x
  set B : ℕ → ℝ := fun m => ∫ x in K, fB m x
  set L : ℝ := ∫ x in K, dirichletInner w φ x
  have hfA_cont : ∀ m, ContinuousOn (fA m) K := by
    intro m
    refine continuousOn_const.mul (ContinuousOn.mul ?_ (hdir_cont (u m) (hu_contK m)))
    refine (continuousOn_const.add ((hu_contK m).norm.pow 2)).rpow_const fun x _ => Or.inl ?_
    have hpos : 0 < 1 + ‖fderiv ℝ (u m) x‖ ^ 2 := by positivity
    exact hpos.ne'
  have hfA_int : ∀ m, IntegrableOn (fA m) K := fun m =>
    (hfA_cont m).integrableOn_compact hK_compact
  have hfB_int : ∀ m, IntegrableOn (fB m) K := fun m =>
    (hdir_cont _ (hv_contK m)).integrableOn_compact hK_compact
  have hL_int : IntegrableOn (dirichletInner w φ) K :=
    (hdir_cont w hw_contK).integrableOn_compact hK_compact
  have hA_tendsto : Tendsto A atTop (𝓝 0) := by
    have hA_eq : A = fun m => (ε m)⁻¹ * ∫ x in Metric.ball (0 : Euc k) 1,
        (1 + ‖fderiv ℝ (u m) x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * dirichletInner (u m) φ x := by
      ext m
      change ∫ x in K, (ε m)⁻¹ * ((1 + ‖fderiv ℝ (u m) x‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
        dirichletInner (u m) φ x) = _
      rw [integral_const_mul, hint_eq]
      intro x hx
      simp [hdir_zero (u m) x hx]
    rw [hA_eq]
    exact hres φ hφ hsupp
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hconv K hsupp hK_compact)
  have hAB_tendsto : Tendsto (fun m => A m - B m) atTop (𝓝 0) := by
    have hbound : ∀ᶠ m in atTop,
        ‖A m - B m‖ ≤ (ε m) ^ 2 * ((Mw + 1) ^ 3 * Mφ * (k : ℝ) * (volume K).toReal) := by
      filter_upwards [hunif 1 one_pos] with m hm
      have hpt : ∀ x ∈ K,
          ‖fA m x - fB m x‖ ≤ (ε m) ^ 2 * (Mw + 1) ^ 3 * Mφ * (k : ℝ) := by
        intro x hx
        have hv_norm : ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x‖ ≤ Mw + 1 := by
          have hdist : ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x‖ < 1 := by
            simpa [dist_eq_norm, norm_sub_rev] using hm x hx
          calc ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x‖
              = ‖(fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x) + fderiv ℝ w x‖ := by
                simp
            _ ≤ ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x‖ + ‖fderiv ℝ w x‖ :=
                norm_add_le _ _
            _ ≤ 1 + Mw := add_le_add hdist.le (hMw_bound x hx)
            _ = Mw + 1 := add_comm _ _
        have hstep := scaled_minimalSurface_integrand_sub_le (u m) φ (ε m) (hε_pos m) x
        rw [Real.norm_eq_abs]
        refine hstep.trans ?_
        have h3 : ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x‖ ^ 3 ≤ (Mw + 1) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hv_norm 3
        have h4 : (ε m) ^ 2 * ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x‖ ^ 3 * ‖fderiv ℝ φ x‖ ≤
            (ε m) ^ 2 * (Mw + 1) ^ 3 * Mφ := by
          refine mul_le_mul ?_ (hMφ_bound x hx) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg k)
      have hsub : A m - B m = ∫ x in K, (fA m x - fB m x) :=
        (integral_sub (hfA_int m) (hfB_int m)).symm
      rw [hsub]
      calc ‖∫ x in K, (fA m x - fB m x)‖
          ≤ ∫ x in K, ‖fA m x - fB m x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in K, ((ε m) ^ 2 * (Mw + 1) ^ 3 * Mφ * (k : ℝ)) := by
            refine setIntegral_mono_on ((hfA_int m).sub (hfB_int m)).norm
              (integrableOn_const hK_fin.ne) hK_meas hpt
        _ = (volume K).toReal * ((ε m) ^ 2 * (Mw + 1) ^ 3 * Mφ * (k : ℝ)) := by
            simp [Measure.real_def, smul_eq_mul]
        _ = (ε m) ^ 2 * ((Mw + 1) ^ 3 * Mφ * (k : ℝ) * (volume K).toReal) := by ring
    have hrhs : Tendsto (fun m => (ε m) ^ 2 * ((Mw + 1) ^ 3 * Mφ * (k : ℝ) * (volume K).toReal))
        atTop (𝓝 0) := by
      simpa using (hε_zero.pow 2).mul_const ((Mw + 1) ^ 3 * Mφ * (k : ℝ) * (volume K).toReal)
    exact squeeze_zero_norm' hbound hrhs
  have hB_tendsto_L : Tendsto B atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set C : ℝ := (k : ℝ) * Mφ * (volume K).toReal + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (δ / C) (div_pos hδ hC_pos))
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hsub : B m - L = ∫ x in K, (fB m x - dirichletInner w φ x) :=
      (integral_sub (hfB_int m) hL_int).symm
    rw [hsub]
    have hpt : ∀ x ∈ K, ‖fB m x - dirichletInner w φ x‖ ≤ (k : ℝ) * Mφ * (δ / C) := by
      intro x hx
      have hdist : ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x‖ < δ / C := by
        simpa [dist_eq_norm, norm_sub_rev] using hN m hm x hx
      have hdiff : fB m x - dirichletInner w φ x =
          ∑ i : Fin k, (fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x)
            (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by
        simp [fB, dirichletInner, ← Finset.sum_sub_distrib, sub_mul]
      rw [hdiff]
      calc ‖∑ i : Fin k, (fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x)
              (EuclideanSpace.single i (1 : ℝ)) *
              fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))‖
          ≤ ∑ i : Fin k, ‖(fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x)
              (EuclideanSpace.single i (1 : ℝ)) *
              fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin k, (δ / C) * Mφ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
              simp [PiLp.norm_single]
            have h1 : ‖(fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x)
                (EuclideanSpace.single i (1 : ℝ))‖ ≤ δ / C := by
              calc ‖(fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x)
                    (EuclideanSpace.single i (1 : ℝ))‖
                  ≤ ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x‖ *
                      ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ (fun y => (ε m)⁻¹ * u m y) x - fderiv ℝ w x‖ := by rw [he, mul_one]
                _ ≤ δ / C := hdist.le
            have h2 : ‖fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))‖ ≤ Mφ := by
              calc ‖fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))‖
                  ≤ ‖fderiv ℝ φ x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ φ x‖ := by rw [he, mul_one]
                _ ≤ Mφ := hMφ_bound x hx
            exact mul_le_mul h1 h2 (norm_nonneg _) (div_pos hδ hC_pos).le
        _ = (k : ℝ) * Mφ * (δ / C) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc ‖∫ x in K, (fB m x - dirichletInner w φ x)‖
        ≤ ∫ x in K, ‖fB m x - dirichletInner w φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, ((k : ℝ) * Mφ * (δ / C)) :=
          setIntegral_mono_on ((hfB_int m).sub hL_int).norm
            (integrableOn_const hK_fin.ne) hK_meas hpt
      _ = (volume K).toReal * ((k : ℝ) * Mφ * (δ / C)) := by
          simp [Measure.real_def, smul_eq_mul]
      _ = ((k : ℝ) * Mφ * (volume K).toReal) * (δ / C) := by ring
      _ < C * (δ / C) := by
          refine mul_lt_mul_of_pos_right ?_ (div_pos hδ hC_pos)
          linarith
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'
  have hB_tendsto_0 : Tendsto B atTop (𝓝 0) := by
    have h := hA_tendsto.sub hAB_tendsto
    simpa [sub_sub_cancel] using h
  have hL_zero : L = 0 := tendsto_nhds_unique hB_tendsto_L hB_tendsto_0
  rw [hint_eq (dirichletInner w φ) (hdir_zero w)]
  exact hL_zero

/-- Scaling of Lebesgue volume of balls in `ℝᵏ`. -/
lemma volume_ball_scale {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    (volume (Metric.ball (0 : Euc k) θ)).toReal =
      θ ^ k * (volume (Metric.ball (0 : Euc k) 1)).toReal := by
  cases k with
  | zero =>
    have hball : Metric.ball (0 : Euc 0) θ = Metric.ball (0 : Euc 0) 1 := by
      ext x
      simp [Metric.mem_ball, Subsingleton.elim x 0, hθ]
    simp [hball]
  | succ k =>
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, one_pow, ENNReal.ofReal_one, one_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hθ.le]

/-- **Harmonic Excess Decay**: a function `w` satisfying a second-order Taylor estimate
`|w(x) - w(0) - Dw(0)x| ≤ M ‖x‖²` on `B(0, 1)` exhibits quadratic height-excess decay
`fnHeightExcess w θ ≤ M² · |B₁| · θ²` for all `θ ∈ (0, 1]`. -/
theorem harmonic_heightExcess_decay {k : ℕ} (w : Euc k → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hTaylor : ∀ x ∈ Metric.ball (0 : Euc k) 1, |w x - w 0 - fderiv ℝ w 0 x| ≤ M * ‖x‖ ^ 2)
    (hmeas : AEStronglyMeasurable (fun x => (w x - w 0 - fderiv ℝ w 0 x) ^ 2)
      (volume.restrict (Metric.ball (0 : Euc k) 1)))
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    fnHeightExcess w θ ≤ M ^ 2 * (volume (Metric.ball (0 : Euc k) 1)).toReal * θ ^ 2 := by
  rcases hθ with ⟨hθ_pos, hθ_le⟩
  have hsub : Metric.ball (0 : Euc k) θ ⊆ Metric.ball (0 : Euc k) 1 :=
    Metric.ball_subset_ball hθ_le
  have hpt : ∀ x ∈ Metric.ball (0 : Euc k) θ,
      (w x - w 0 - fderiv ℝ w 0 x) ^ 2 ≤ M ^ 2 * θ ^ 4 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ θ := le_of_lt (mem_ball_zero_iff.mp hx)
    have h1 : |w x - w 0 - fderiv ℝ w 0 x| ≤ M * θ ^ 2 :=
      (hTaylor x (hsub hx)).trans (by gcongr)
    calc (w x - w 0 - fderiv ℝ w 0 x) ^ 2
        = |w x - w 0 - fderiv ℝ w 0 x| ^ 2 := (sq_abs _).symm
      _ ≤ (M * θ ^ 2) ^ 2 := by gcongr
      _ = M ^ 2 * θ ^ 4 := by ring
  have hconst_int : IntegrableOn (fun _ : Euc k => M ^ 2 * θ ^ 4)
      (Metric.ball (0 : Euc k) θ) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hf_int : IntegrableOn (fun x => (w x - w 0 - fderiv ℝ w 0 x) ^ 2)
      (Metric.ball (0 : Euc k) θ) volume := by
    refine hconst_int.mono' (hmeas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x hx
  have hint_le : ∫ x in Metric.ball (0 : Euc k) θ, (w x - w 0 - fderiv ℝ w 0 x) ^ 2 ≤
      ∫ _x in Metric.ball (0 : Euc k) θ, (M ^ 2 * θ ^ 4) :=
    setIntegral_mono_on hf_int hconst_int measurableSet_ball hpt
  unfold fnHeightExcess
  calc θ⁻¹ ^ (k + 2) * ∫ x in Metric.ball (0 : Euc k) θ, (w x - w 0 - fderiv ℝ w 0 x) ^ 2
      ≤ θ⁻¹ ^ (k + 2) * ∫ _x in Metric.ball (0 : Euc k) θ, (M ^ 2 * θ ^ 4) := by
        gcongr
    _ = θ⁻¹ ^ (k + 2) * ((volume (Metric.ball (0 : Euc k) θ)).toReal * (M ^ 2 * θ ^ 4)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ = θ⁻¹ ^ (k + 2) *
          (θ ^ k * (volume (Metric.ball (0 : Euc k) 1)).toReal * (M ^ 2 * θ ^ 4)) := by
        rw [volume_ball_scale hθ_pos]
    _ = M ^ 2 * (volume (Metric.ball (0 : Euc k) 1)).toReal * θ ^ 2 := by
        have hθ_ne : θ ≠ 0 := hθ_pos.ne'
        rw [inv_pow, pow_add]
        field_simp

/-- **Geometric Excess-Decay Iteration**: if a sequence `E(m)` satisfies
`E(m+1) ≤ (1/2) E(m) + C q^m` with `0 ≤ q < 1/2`, then `E(m)` decays geometrically
at rate `(1/2)^m`. -/
theorem excess_decay_iteration (E : ℕ → ℝ) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq : q < 1 / 2)
    (hstep : ∀ m, E (m + 1) ≤ (1 / 2 : ℝ) * E m + C * q ^ m) :
    ∀ m : ℕ, E m ≤ (E 0 + C / (1 / 2 - q)) * (1 / 2 : ℝ) ^ m := by
  have hd : (0 : ℝ) < 1 / 2 - q := by linarith
  have h_ind : ∀ m : ℕ,
      E m ≤ E 0 * (1 / 2 : ℝ) ^ m + C * ((1 / 2 : ℝ) ^ m - q ^ m) / (1 / 2 - q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        E (m + 1) ≤ (1 / 2 : ℝ) * E m + C * q ^ m := hstep m
        _ ≤ (1 / 2 : ℝ) * (E 0 * (1 / 2 : ℝ) ^ m +
              C * ((1 / 2 : ℝ) ^ m - q ^ m) / (1 / 2 - q)) + C * q ^ m := by linarith
        _ = E 0 * (1 / 2 : ℝ) ^ (m + 1) +
              C * ((1 / 2 : ℝ) ^ (m + 1) - q ^ (m + 1)) / (1 / 2 - q) := by
          apply mul_right_cancel₀ hd.ne'
          simp only [add_mul, mul_add, mul_assoc, div_mul_cancel₀ _ hd.ne']
          ring
  intro m
  have hnonneg : (0 : ℝ) ≤ C * q ^ m / (1 / 2 - q) := by positivity
  have hEq : E 0 * (1 / 2 : ℝ) ^ m + C * ((1 / 2 : ℝ) ^ m - q ^ m) / (1 / 2 - q) =
      (E 0 + C / (1 / 2 - q)) * (1 / 2 : ℝ) ^ m - C * q ^ m / (1 / 2 - q) := by
    ring
  linarith [h_ind m]

end PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonic
