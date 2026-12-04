module

public import PaperLib.Probability.ParabolicSPDE.MartingaleBounds
public import PaperLib.Probability.ParabolicSPDE.MeasureApproximation
public import PaperLib.Probability.ParabolicSPDE.MeasureContinuity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Space-Time $C^{1,2}_b$ Regularity and Superprocess Environment Bounds

This module provides the shared definitions and analytic/probabilistic foundation used across all
three parts of the Perkins–Walsh superprocess martingale calculus:

* `SpaceTimeC12`: bundled $C^{1,2}_b(\mathbb{R} \times \mathbb{R}^d)$ test functions together with
  joint continuity of $\partial_t \varphi$, $\Delta_x \varphi$, and the temporal fundamental theorem
  of calculus over `TauCeti.nnvolume`.
* `SuperprocessEnv`: bundled covariance-kernel and time-independent martingale-problem hypotheses
  definitionally matching `IsEnvironmentCovariance` and `IsSuperprocessMartingaleSolution`.
* `totalMass` and `supMass`: total-mass martingale and its running supremum with continuous-time
  Doob $L^2$ integrability.
* `fixedTestMart`, `fixedQuadVar`, `timeTestMart`, `timeQuadVar`: raw functionals together with
  sample-path continuity, adaptedness, $L^2$ membership, and `supMass` domination.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Space-Time $C^{1,2}_b$ Regularity and Fundamental Theorem of Calculus -/

section SpaceTimeCalculus

/-- Bundled $C^{1,2}_b(\mathbb{R} \times \mathbb{R}^d)$ hypotheses for a space-time test function,
definitionally matching `IsSpaceTimeBoundedC12`. -/
structure SpaceTimeC12 {d : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Joint $C^2$ regularity on $\mathbb{R} \times \mathbb{R}^d$. -/
  hcd : ContDiff ℝ 2 (Function.uncurry φ)
  /-- Uniform bound on $|\varphi(t, x)|$. -/
  hbdd : ∃ C, ∀ t x, |φ t x| ≤ C
  /-- Uniform bound on $|\partial_t \varphi(t, x)|$. -/
  hdt : ∃ C, ∀ t x, |deriv (fun r ↦ φ r x) t| ≤ C
  /-- Uniform bound on $\|\nabla_x \varphi(t, x)\|$. -/
  hgrad : ∃ C, ∀ t x, ‖fderiv ℝ (φ t) x‖ ≤ C
  /-- Uniform bound on $|\Delta_x \varphi(t, x)|$. -/
  hlap : ∃ C, ∀ t x, |Δ (φ t) x| ≤ C

/-- Each fixed-time spatial slice of a `SpaceTimeC12` function is $C^2$. -/
theorem SpaceTimeC12.contDiff_slice {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) : ContDiff ℝ 2 (φ r) :=
  hφ.hcd.comp (contDiff_const.prodMk contDiff_id)

/-- Joint continuity of `Function.uncurry φ` for `SpaceTimeC12 φ`. -/
theorem SpaceTimeC12.continuous_uncurry {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) : Continuous (Function.uncurry φ) :=
  hφ.hcd.continuous

/-- Partial time derivative of a `SpaceTimeC12` function equals the directional Fréchet derivative
along `(1, 0)`. -/
theorem SpaceTimeC12.hasDerivAt_time {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ φ u x) (fderiv ℝ (Function.uncurry φ) (r, x) (1, 0)) r := by
  have hF_diff : Differentiable ℝ (Function.uncurry φ) := hφ.hcd.differentiable (by norm_num)
  have hpair : HasDerivAt (fun u : ℝ ↦ (u, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  exact (hF_diff (r, x)).hasFDerivAt.comp_hasDerivAt r hpair

/-- Explicit formula for the partial time derivative of a `SpaceTimeC12` function. -/
theorem SpaceTimeC12.deriv_time_eq {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun u ↦ φ u x) r = fderiv ℝ (Function.uncurry φ) (r, x) (1, 0) :=
  (hφ.hasDerivAt_time r x).deriv

/-- Joint continuity of `(r, x) ↦ ∂_r φ(r, x)` for `SpaceTimeC12 φ`. -/
theorem SpaceTimeC12.continuous_uncurry_dt {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) :
    Continuous (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦
      deriv (fun u ↦ φ u x) r) := by
  have heq : (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦ deriv (fun u ↦ φ u x) r) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := by
    ext ⟨r, x⟩; exact hφ.deriv_time_eq r x
  rw [heq]
  exact (hφ.hcd.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Explicit formula for the spatial Laplacian of a `SpaceTimeC12` slice in terms of the joint
second Fréchet derivative. -/
theorem SpaceTimeC12.laplacian_slice_eq {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (φ r) x = ∑ i,
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (r, x)
        (0, stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i)
        (0, stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := Function.uncurry φ
  have h1 : ∀ z : E, HasFDerivAt (fun w : E ↦ (r, w)) (ContinuousLinearMap.inr ℝ ℝ E) z := by
    intro z
    have h := (hasFDerivAt_const (𝕜 := ℝ) r z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have heq : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) =
        ContinuousLinearMap.inr ℝ ℝ E := by
      ext v <;> simp
    rwa [heq] at h
  have hF_diff : Differentiable ℝ F := hφ.hcd.differentiable (by norm_num)
  have hfderiv : fderiv ℝ (φ r) =
      fun z : E ↦ (fderiv ℝ F (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    ext z v
    have hcomp : HasFDerivAt (φ r) ((fderiv ℝ F (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
      (hF_diff (r, z)).hasFDerivAt.comp z (h1 z)
    rw [hcomp.fderiv]
  let L : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hfeq : fderiv ℝ (φ r) = fun z : E ↦ L (fderiv ℝ F (r, z)) := by
    ext z v; exact congrArg (fun T ↦ T v) (congrFun hfderiv z)
  have hdf_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hφ.hcd.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hcomp2 : HasFDerivAt (fun z : E ↦ L (fderiv ℝ F (r, z)))
      (L.comp ((fderiv ℝ (fderiv ℝ F) (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
    L.hasFDerivAt.comp x ((hdf_diff (r, x)).hasFDerivAt.comp x (h1 x))
  have hf2 : fderiv ℝ (fderiv ℝ (φ r)) x =
      L.comp ((fderiv ℝ (fderiv ℝ F) (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    rw [hfeq, hcomp2.fderiv]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, hf2]
  simp [L, F]; rfl

/-- Joint continuity of `(r, x) ↦ Δ (φ r) x` for `SpaceTimeC12 φ`. -/
theorem SpaceTimeC12.continuous_uncurry_lap {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) :
    Continuous (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦ Δ (φ r) x) := by
  have heq : (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦ Δ (φ r) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∑ i,
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) p
          (0, stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i)
          (0, stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i) := by
    ext ⟨r, x⟩; exact hφ.laplacian_slice_eq r x
  rw [heq]
  have hdf2_cont : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (hφ.hcd.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  exact continuous_finsetSum _ fun i _ ↦
    (hdf2_cont.clm_apply continuous_const).clm_apply continuous_const

/-- Joint continuity of `(r, x) ↦ ∂_r φ(r, x) + Δ φ(r, x)` for `SpaceTimeC12 φ`. -/
theorem SpaceTimeC12.continuous_uncurry_dt_add_lap {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) :
    Continuous (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦
      deriv (fun u ↦ φ u x) r + Δ (φ r) x) :=
  hφ.continuous_uncurry_dt.add hφ.continuous_uncurry_lap

/-- Spatial continuity of `x ↦ ∂_r φ(r, x)` at a fixed time `r`. -/
theorem SpaceTimeC12.continuous_dt_slice {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ φ u x) r) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (r, x)) :=
    continuous_const.prodMk continuous_id
  exact hφ.continuous_uncurry_dt.comp h1

/-- Spatial continuity of `Δ (φ r)` at a fixed time `r`. -/
theorem SpaceTimeC12.continuous_lap_slice {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) :
    Continuous (Δ (φ r)) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (r, x)) :=
    continuous_const.prodMk continuous_id
  have h2 := hφ.continuous_uncurry_lap.comp h1
  have heq : (Function.uncurry (fun r (x : EuclideanSpace ℝ (Fin d)) ↦ Δ (φ r) x) ∘
      fun x ↦ (r, x)) = Δ (φ r) := by
    ext x; rfl
  rwa [heq] at h2

/-- Spatial continuity of `x ↦ ∂_r φ(r, x) + Δ φ(r, x)` at a fixed time `r`. -/
theorem SpaceTimeC12.continuous_dt_add_lap_slice {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (r : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ φ u x) r + Δ (φ r) x) :=
  (hφ.continuous_dt_slice r).add (hφ.continuous_lap_slice r)

/-- Bridge between `nnvolume` integrals over `Ioc a b` and real interval integrals `a..b`. -/
theorem integral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (F : ℝ → ℝ) :
    ∫ r in Ioc a b, F (r : ℝ) ∂nnvolume = ∫ u in (a : ℝ)..(b : ℝ), F u := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext r; simp
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun x hx ↦ le_trans a.coe_nonneg hx.1.le
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), ← hpre, ← he.setIntegral_map,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub]

/-- Splitting `∫ in Ioc 0 v - ∫ in Ioc 0 u = ∫ in Ioc u v` for `u ≤ v`. -/
theorem setIntegral_Ioc_sub_eq_Ioc {F : ℝ≥0 → ℝ} {u v : ℝ≥0} (huv : u ≤ v)
    (hF : IntegrableOn F (Ioc (0 : ℝ≥0) v) nnvolume) :
    ∫ r in Ioc (0 : ℝ≥0) v, F r ∂nnvolume - ∫ r in Ioc (0 : ℝ≥0) u, F r ∂nnvolume =
      ∫ r in Ioc u v, F r ∂nnvolume := by
  have hsub1 : Ioc (0 : ℝ≥0) u ⊆ Ioc 0 v := Ioc_subset_Ioc le_rfl huv
  have hsub2 : Ioc u v ⊆ Ioc 0 v := Ioc_subset_Ioc zero_le le_rfl
  have hunion : Ioc (0 : ℝ≥0) u ∪ Ioc u v = Ioc 0 v := Ioc_union_Ioc_eq_Ioc zero_le huv
  rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hF.mono_set hsub1) (hF.mono_set hsub2)]
  ring

/-- Fundamental theorem of calculus in time for a `SpaceTimeC12` function over `Ioc u v`. -/
theorem SpaceTimeC12.sub_eq_integral_dt {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) {u v : ℝ≥0} (huv : u ≤ v) (x : EuclideanSpace ℝ (Fin d)) :
    φ (v : ℝ) x - φ (u : ℝ) x =
      ∫ r in Ioc u v, deriv (fun s ↦ φ s x) (r : ℝ) ∂nnvolume := by
  rw [integral_Ioc_nnvolume_eq_intervalIntegral huv]
  have hcont : Continuous (fun r : ℝ ↦ deriv (fun s ↦ φ s x) r) :=
    hφ.continuous_uncurry_dt.comp (continuous_id.prodMk continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ φ s x) (f' := fun r ↦ deriv (fun s ↦ φ s x) r)
    (fun r _ ↦ by
      rw [hφ.deriv_time_eq r x]
      exact hφ.hasDerivAt_time r x)
    (hcont.intervalIntegrable (u : ℝ) (v : ℝ))
  exact hftc.symm

/-- Lipschitz estimate in time for a `SpaceTimeC12` function on `u ≤ v`. -/
theorem SpaceTimeC12.abs_sub_le_dt {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) {Ct : ℝ} (hCt : ∀ r x, |deriv (fun s ↦ φ s x) r| ≤ Ct)
    {u v : ℝ≥0} (huv : u ≤ v) (x : EuclideanSpace ℝ (Fin d)) :
    |φ (v : ℝ) x - φ (u : ℝ) x| ≤ Ct * ((v : ℝ) - (u : ℝ)) := by
  rw [hφ.sub_eq_integral_dt huv x]
  have hcont : Continuous (fun r : ℝ≥0 ↦ deriv (fun s ↦ φ s x) (r : ℝ)) :=
    hφ.continuous_uncurry_dt.comp ((NNReal.continuous_coe).prodMk continuous_const)
  have hint : IntegrableOn (fun r : ℝ≥0 ↦ deriv (fun s ↦ φ s x) (r : ℝ)) (Ioc u v) nnvolume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlen : (nnvolume (Ioc u v)).toReal = (v : ℝ) - (u : ℝ) := by
    rw [TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv]
  calc |∫ r in Ioc u v, deriv (fun s ↦ φ s x) (r : ℝ) ∂nnvolume|
      ≤ ∫ r in Ioc u v, |deriv (fun s ↦ φ s x) (r : ℝ)| ∂nnvolume := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc u v, Ct ∂nnvolume :=
        setIntegral_mono_on hint.abs
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
          measurableSet_Ioc fun r _ ↦ hCt (r : ℝ) x
    _ = Ct * ((v : ℝ) - (u : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hlen, mul_comm]

end SpaceTimeCalculus

/-! ### 2. Bundled Superprocess Hypotheses, Total Mass, and Running Supremum -/

section SuperprocessEnvSection

/-- Bundled covariance-kernel and martingale-problem hypotheses for a superprocess `X`,
definitionally matching `IsEnvironmentCovariance` and `IsSuperprocessMartingaleSolution`. -/
structure SuperprocessEnv {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Continuity of the environment covariance kernel $g$. -/
  hg_cont : Continuous g
  /-- Uniform boundedness of $g$. -/
  hg_bdd : ∃ C, ∀ p, |g p| ≤ C
  /-- Symmetry $g(x, y) = g(y, x)$. -/
  hg_symm : ∀ x y, g (x, y) = g (y, x)
  /-- $P$ is a probability measure. -/
  hP_prob : IsProbabilityMeasure P
  /-- The initial measure $\mu$ is finite. -/
  hμ_fin : IsFiniteMeasure μ
  /-- Each random measure $X_t(\omega)$ is finite. -/
  hX_fin : ∀ t ω, IsFiniteMeasure (X t ω)
  /-- Almost-sure initial condition $X_0 = \mu$. -/
  hX0 : ∀ᵐ ω ∂P, X 0 ω = μ
  /-- Adaptedness and $L^2$ membership of bounded Borel pairings. -/
  hX_meas_L2 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    Adapted ℱ (fun t ω ↦ ∫ x, f x ∂(X t ω)) ∧
    ∀ t : ℝ≥0, MemLp (fun ω ↦ ∫ x, f x ∂(X t ω)) 2 P
  /-- Pathwise weak continuity of bounded continuous pairings. -/
  hX_cont : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
    ∀ ω, Continuous (fun t : ℝ≥0 ↦ ∫ x, f x ∂(X t ω))
  /-- Time-independent $C^2_b$ martingale problem and quadratic variation. -/
  hMP : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 2 f → (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C) →
    (∃ C, ∀ x, |Δ f x| ≤ C) →
    Martingale (fun t ω ↦ ∫ x, f x ∂(X t ω) - ∫ x, f x ∂(X 0 ω) -
      ∫ s in Ioc (0 : ℝ≥0) t, (∫ x, Δ f x ∂(X s ω)) ∂nnvolume) ℱ P ∧
    (∀ t : ℝ≥0,
      MemLp (fun ω ↦ ∫ x, f x ∂(X t ω) - ∫ x, f x ∂(X 0 ω) -
        ∫ s in Ioc (0 : ℝ≥0) t, (∫ x, Δ f x ∂(X s ω)) ∂nnvolume) 2 P ∧
      Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (f x) ^ 2 ∂(X s ω)) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) ∂nnvolume) P) ∧
    Martingale (fun t ω ↦ (∫ x, f x ∂(X t ω) - ∫ x, f x ∂(X 0 ω) -
        ∫ s in Ioc (0 : ℝ≥0) t, (∫ x, Δ f x ∂(X s ω)) ∂nnvolume) ^ 2 -
      ∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (f x) ^ 2 ∂(X s ω)) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) ∂nnvolume) ℱ P

/-- Raw time-independent test martingale `M^f_t(ω)`. -/
noncomputable def fixedTestMart {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ x, f x ∂(X t ω) - ∫ x, f x ∂(X 0 ω) -
    ∫ s in Ioc (0 : ℝ≥0) t, (∫ x, Δ f x ∂(X s ω)) ∂nnvolume

/-- Raw time-independent quadratic variation `Q^f_t(ω)`. -/
noncomputable def fixedQuadVar {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (f x) ^ 2 ∂(X s ω)) +
    ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) ∂nnvolume

/-- Raw time-dependent test martingale `M^φ_t(ω)`, definitionally equal to
`superprocessTimeTestMartingale`. -/
noncomputable def timeTestMart {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ x, φ (t : ℝ) x ∂(X t ω) - ∫ x, φ 0 x ∂(X 0 ω) -
    ∫ s in Ioc (0 : ℝ≥0) t,
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) ∂nnvolume

/-- Raw time-dependent quadratic variation `Q^φ_t(ω)`, definitionally equal to
`superprocessTimeQuadVar`. -/
noncomputable def timeQuadVar {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)) +
    ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume

/-- Total-mass process `Z_s(ω) = X_s(ω)(ℝ^d)`. -/
noncomputable def totalMass {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (X s ω).real Set.univ

/-- Running supremum `sup_{s ∈ [0, t]} X_s(ω)(ℝ^d)` of the total mass. -/
noncomputable def supMass {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (ω : Ω) : ℝ :=
  runningSup (totalMass X) t ω

@[simp]
lemma fixedTestMart_zero {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    fixedTestMart X f 0 ω = 0 := by
  simp [fixedTestMart]

@[simp]
lemma fixedQuadVar_zero {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    fixedQuadVar g X f 0 ω = 0 := by
  simp [fixedQuadVar]

@[simp]
lemma timeTestMart_zero {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    timeTestMart X φ 0 ω = 0 := by
  simp [timeTestMart]

@[simp]
lemma timeQuadVar_zero {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    timeQuadVar g X φ 0 ω = 0 := by
  simp [timeQuadVar]

lemma totalMass_def {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ≥0) (ω : Ω) :
    totalMass X s ω = (X s ω).real Set.univ := rfl

lemma fixedQuadVar_def {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) :
    fixedQuadVar g X f t ω =
      ∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (f x) ^ 2 ∂(X s ω)) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) ∂nnvolume := rfl

lemma timeTestMart_def {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeTestMart X φ t ω =
      ∫ x, φ (t : ℝ) x ∂(X t ω) - ∫ x, φ 0 x ∂(X 0 ω) -
        ∫ s in Ioc (0 : ℝ≥0) t,
          (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) ∂nnvolume := rfl

lemma timeQuadVar_def {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeQuadVar g X φ t ω =
      ∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)) +
        ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume := rfl

/-- Pointwise bound `|∫ f dν| ≤ C * ν.real univ` for a bounded measurable function `f`. -/
theorem abs_integral_le_mul_totalMass {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂ν| ≤ C * ν.real Set.univ := by
  have hint : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  calc |∫ x, f x ∂ν| ≤ ∫ x, |f x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), C ∂ν :=
        integral_mono hint.abs (integrable_const C) hC
    _ = C * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Pointwise bound on a double integral against `ν × ν` in terms of `(ν.real univ)^2`. -/
theorem abs_double_integral_le_mul_sq_totalMass {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} {Cg Cf Ch : ℝ}
    (hg_m : Measurable g) (hf_m : Measurable f) (hh_m : Measurable h)
    (hCg : ∀ p, |g p| ≤ Cg) (hCf : ∀ x, |f x| ≤ Cf) (hCh : ∀ x, |h x| ≤ Ch)
    (hCg0 : 0 ≤ Cg) (hCf0 : 0 ≤ Cf) :
    |∫ x, (∫ y, g (x, y) * f x * h y ∂ν) ∂ν| ≤ Cg * Cf * Ch * (ν.real Set.univ) ^ 2 := by
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p * f p.1 * h p.2) (ν.prod ν) :=
    Integrable.of_bound
      (((hg_m.mul (hf_m.comp measurable_fst)).mul (hh_m.comp measurable_snd)).aestronglyMeasurable)
      (Cg * Cf * Ch) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hCg p) (hCf p.1) (abs_nonneg _) hCg0) (hCh p.2)
          (abs_nonneg _) (mul_nonneg hCg0 hCf0))
  rw [← integral_prod _ hprod]
  calc |∫ p, g p * f p.1 * h p.2 ∂(ν.prod ν)|
      ≤ ∫ p, |g p * f p.1 * h p.2| ∂(ν.prod ν) := abs_integral_le_integral_abs
    _ ≤ ∫ _, (Cg * Cf * Ch) ∂(ν.prod ν) :=
        integral_mono hprod.abs (integrable_const _) fun p ↦ by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hCg p) (hCf p.1) (abs_nonneg _) hCg0) (hCh p.2)
            (abs_nonneg _) (mul_nonneg hCg0 hCf0)
    _ = Cg * Cf * Ch * (ν.real Set.univ) ^ 2 := by
        rw [integral_const, smul_eq_mul, mul_comm, measureReal_def,
          ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]

section TotalMassAndSupMass

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Strong adaptedness of bounded Borel pairings. -/
theorem SuperprocessEnv.stronglyAdapted_pairing (hE : SuperprocessEnv ℱ P μ g X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ x, f x ∂(X t ω)) :=
  fun t ↦ ((hE.hX_meas_L2 f hf hfb).1 t).stronglyMeasurable

/-- The total-mass process is strongly adapted to `ℱ`. -/
theorem SuperprocessEnv.stronglyAdapted_totalMass (hE : SuperprocessEnv ℱ P μ g X) :
    StronglyAdapted ℱ (totalMass X) := by
  have h := hE.stronglyAdapted_pairing (f := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by simp⟩
  intro t
  change StronglyMeasurable[ℱ t] (fun ω ↦ (X t ω).real Set.univ)
  simpa only [integral_const, smul_eq_mul, mul_one] using h t

/-- The total-mass process has continuous sample paths. -/
theorem SuperprocessEnv.continuous_totalMass (hE : SuperprocessEnv ℱ P μ g X) (ω : Ω) :
    Continuous (fun s : ℝ≥0 ↦ totalMass X s ω) := by
  have h := hE.hX_cont (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by simp⟩ ω
  simpa only [totalMass, integral_const, smul_eq_mul, mul_one] using h

/-- The total-mass process lies in `L^2(P)` at every time `t`. -/
theorem SuperprocessEnv.memLp_totalMass (hE : SuperprocessEnv ℱ P μ g X) (t : ℝ≥0) :
    MemLp (totalMass X t) 2 P := by
  have h := (hE.hX_meas_L2 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by simp⟩).2 t
  change MemLp (fun ω ↦ (X t ω).real Set.univ) 2 P
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- The total-mass process is an `ℱ`-martingale. -/
theorem SuperprocessEnv.martingale_totalMass (hE : SuperprocessEnv ℱ P μ g X) :
    Martingale (totalMass X) ℱ P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  have hM1 := (hE.hMP (fun _ ↦ (1 : ℝ)) contDiff_const ⟨1, fun _ ↦ by simp⟩
    ⟨0, fun _ ↦ by simp⟩ ⟨0, fun _ ↦ by simp⟩).1
  have hconst : Martingale (fun (_ : ℝ≥0) ω ↦ totalMass X 0 ω) ℱ P := by
    refine ⟨fun t ↦ (hE.stronglyAdapted_totalMass 0).mono (ℱ.mono zero_le),
      fun s t _ ↦ ?_⟩
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hE.stronglyAdapted_totalMass 0).mono (ℱ.mono zero_le))
      ((hE.memLp_totalMass 0).integrable one_le_two))
  have hEq : totalMass X =
      (fun t ω ↦ ∫ x, (1 : ℝ) ∂(X t ω) - ∫ x, (1 : ℝ) ∂(X 0 ω) -
        ∫ s in Ioc (0 : ℝ≥0) t, (∫ x, Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x ∂(X s ω))
          ∂nnvolume) +
      (fun (_ : ℝ≥0) ω ↦ totalMass X 0 ω) := by
    ext t ω
    simp [totalMass, Pi.add_apply]
  rw [hEq]
  exact hM1.add hconst

/-- Every total mass `totalMass X s ω` for `s ≤ t` is bounded by `supMass X t ω`. -/
theorem SuperprocessEnv.le_supMass (hE : SuperprocessEnv ℱ P μ g X) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) : totalMass X s ω ≤ supMass X t ω :=
  le_runningSup hE.continuous_totalMass hst ω

/-- `supMass X t ω` is everywhere nonnegative. -/
theorem SuperprocessEnv.supMass_nonneg (hE : SuperprocessEnv ℱ P μ g X) (t : ℝ≥0) (ω : Ω) :
    0 ≤ supMass X t ω :=
  runningSup_nonneg (fun _ _ ↦ measureReal_nonneg) hE.continuous_totalMass t ω

/-- `supMass X t` is `ℱ t`-strongly measurable. -/
theorem SuperprocessEnv.stronglyMeasurable_supMass (hE : SuperprocessEnv ℱ P μ g X) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (supMass X t) :=
  stronglyMeasurable_runningSup hE.stronglyAdapted_totalMass hE.continuous_totalMass t

/-- `(supMass X t)^2` is `P`-integrable via continuous-time Doob's $L^2$ maximal inequality. -/
theorem SuperprocessEnv.integrable_sq_supMass (hE : SuperprocessEnv ℱ P μ g X) (t : ℝ≥0) :
    Integrable (fun ω ↦ (supMass X t ω) ^ 2) P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  exact integrable_sq_runningSup hE.martingale_totalMass (fun _ _ ↦ measureReal_nonneg)
    hE.continuous_totalMass (hE.memLp_totalMass t)

/-- `supMass X t` belongs to `L^2(P)`. -/
theorem SuperprocessEnv.memLp_supMass (hE : SuperprocessEnv ℱ P μ g X) (t : ℝ≥0) :
    MemLp (supMass X t) 2 P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  exact memLp_runningSup hE.martingale_totalMass (fun _ _ ↦ measureReal_nonneg)
    hE.continuous_totalMass (hE.memLp_totalMass t)

/-- `supMass X t` is `P`-integrable. -/
theorem SuperprocessEnv.integrable_supMass (hE : SuperprocessEnv ℱ P μ g X) (t : ℝ≥0) :
    Integrable (supMass X t) P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  exact (hE.memLp_supMass t).integrable one_le_two

end TotalMassAndSupMass

end SuperprocessEnvSection

/-! ### 3. Continuity, Adaptedness, and $L^2$ Bounds for Time-Dependent Functionals -/

section TimeDependentProperties

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Sample-path continuity of `s ↦ ∫ ψ(s, x) d(X s ω)` for bounded jointly continuous `ψ`. -/
theorem SuperprocessEnv.continuous_pairing_diag (hE : SuperprocessEnv ℱ P μ g X)
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) (hψ_bdd : ∃ C, ∀ r x, |ψ r x| ≤ C) (ω : Ω) :
    Continuous (fun s : ℝ≥0 ↦ ∫ x, ψ (s : ℝ) x ∂(X s ω)) :=
  (continuous_integral_time_dep (fun s ↦ hE.hX_fin s ω)
    (fun f hf hfb ↦ hE.hX_cont f hf hfb ω) hψ_cont hψ_bdd).comp (continuous_id.prodMk continuous_id)

/-- Continuity of `r ↦ ∫ ψ(r, x) d(X v ω)` against a fixed measure `X v ω`. -/
theorem SuperprocessEnv.continuous_pairing_fixed_measure (hE : SuperprocessEnv ℱ P μ g X)
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) (hψ_bdd : ∃ C, ∀ r x, |ψ r x| ≤ C)
    (v : ℝ≥0) (ω : Ω) :
    Continuous (fun r : ℝ≥0 ↦ ∫ x, ψ (r : ℝ) x ∂(X v ω)) :=
  (continuous_integral_time_dep (fun s ↦ hE.hX_fin s ω)
    (fun f hf hfb ↦ hE.hX_cont f hf hfb ω) hψ_cont hψ_bdd).comp
    (continuous_id.prodMk (continuous_const (y := v)))

/-- Continuity of `r ↦ ∫ f(x)^2 d(X r ω) + ∫∫ g(x, y) f(x) f(y) d(X r ω) d(X r ω)` for bounded
continuous `f`. -/
theorem SuperprocessEnv.continuous_quadVar_fixed (hE : SuperprocessEnv ℱ P μ g X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (ω : Ω) :
    Continuous (fun r : ℝ≥0 ↦ (∫ x, (f x) ^ 2 ∂(X r ω)) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) := by
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  rcases hf_bdd with ⟨Cf, hCf⟩
  let Cg' : ℝ := max Cg 0
  let Cf' : ℝ := max Cf 0
  have hc1 : Continuous (fun r : ℝ≥0 ↦ ∫ x, (f x) ^ 2 ∂(X r ω)) :=
    hE.hX_cont (fun x ↦ (f x) ^ 2) (hf_cont.pow 2)
      ⟨Cf' ^ 2, fun x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hCf x).trans (le_max_left _ _)) 2⟩ ω
  have hc2 : Continuous (fun r : ℝ≥0 ↦
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) :=
    continuous_double_integral_fixed (fun r ↦ hE.hX_fin r ω)
      (fun h hh hhb ↦ hE.hX_cont h hh hhb ω)
      (G := fun p ↦ g p * f p.1 * f p.2)
      ((hE.hg_cont.mul (hf_cont.comp continuous_fst)).mul (hf_cont.comp continuous_snd))
      ⟨Cg' * Cf' * Cf', fun p ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ((hCg p).trans (le_max_left _ _))
          ((hCf p.1).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
          ((hCf p.2).trans (le_max_left _ _)) (abs_nonneg _)
          (mul_nonneg (le_max_right _ _) (le_max_right _ _))⟩
  exact hc1.add hc2

/-- Continuity on `Icc 0 a` of the quadratic-variation integrand for `SpaceTimeC12 φ`. -/
theorem SuperprocessEnv.continuousOn_quadVar_time (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (a : ℝ≥0) (ω : Ω) :
    ContinuousOn (fun r : ℝ≥0 ↦ (∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
      ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω)) (Icc 0 a) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  let C₀' : ℝ := max C₀ 0
  have hsq_u : Continuous (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦ (φ r x) ^ 2) :=
    (continuous_pow 2).comp hφ.continuous_uncurry
  have hc1 : Continuous (fun r : ℝ≥0 ↦ ∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) :=
    hE.continuous_pairing_diag hsq_u
      ⟨C₀' ^ 2, fun r x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hC₀ r x).trans (le_max_left _ _)) 2⟩ ω
  have hc2 := continuousOn_double_integral_time_dep (fun r ↦ hE.hX_fin r ω)
    (fun f hf hfb ↦ hE.hX_cont f hf hfb ω) hE.hg_cont hE.hg_bdd (a := a)
    hφ.continuous_uncurry.continuousOn ⟨C₀', fun r _ x ↦ (hC₀ r x).trans (le_max_left _ _)⟩
    hφ.continuous_uncurry.continuousOn ⟨C₀', fun r _ x ↦ (hC₀ r x).trans (le_max_left _ _)⟩
  exact hc1.continuousOn.add hc2

/-- Adaptedness of `timeTestMart X φ` for any `SpaceTimeC12 φ`. -/
theorem SuperprocessEnv.stronglyAdapted_timeTestMart (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) :
    StronglyAdapted ℱ (timeTestMart X φ) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  intro t
  have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, φ (t : ℝ) x ∂(X t ω)) :=
    hE.stronglyAdapted_pairing (hφ.contDiff_slice (t : ℝ)).continuous.measurable
      ⟨C₀, fun x ↦ hC₀ _ x⟩ t
  have h2 : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, φ 0 x ∂(X 0 ω)) :=
    (hE.stronglyAdapted_pairing (hφ.contDiff_slice 0).continuous.measurable
      ⟨C₀, fun x ↦ hC₀ 0 x⟩ 0).mono (ℱ.mono zero_le)
  have hdrift : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t,
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) ∂nnvolume) := by
    refine stronglyMeasurable_integral_Ioc_nnvolume zero_le (fun s hs ↦ ?_) (fun ω ↦ ?_)
    · have hmeas_x : Measurable (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) :=
        (hφ.continuous_uncurry_dt_add_lap.comp
          (continuous_const.prodMk continuous_id)).measurable
      have hbdd_x : ∃ C, ∀ x, |deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x| ≤ C :=
        ⟨Ct + CΔ, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCt _ x) (hCΔ _ x))⟩
      exact (hE.stronglyAdapted_pairing hmeas_x hbdd_x s).mono (ℱ.mono hs.2)
    · exact (hE.continuous_pairing_diag hφ.continuous_uncurry_dt_add_lap
        ⟨Ct + CΔ, fun r x ↦ (abs_add_le _ _).trans (add_le_add (hCt r x) (hCΔ r x))⟩ ω).continuousOn
  exact (h1.sub h2).sub hdrift

/-- Adaptedness of `timeQuadVar g X φ` for any `SpaceTimeC12 φ`. -/
theorem SuperprocessEnv.stronglyAdapted_timeQuadVar (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) :
    StronglyAdapted ℱ (timeQuadVar g X φ) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  let C₀' : ℝ := max C₀ 0
  have hC₀' : ∀ r x, |φ r x| ≤ C₀' := fun r x ↦ (hC₀ r x).trans (le_max_left _ _)
  intro t
  refine stronglyMeasurable_integral_Ioc_nnvolume zero_le (fun s hs ↦ ?_)
    (fun ω ↦ hE.continuousOn_quadVar_time hφ t ω)
  have hmeas_s : Measurable (φ (s : ℝ)) := (hφ.contDiff_slice (s : ℝ)).continuous.measurable
  have hsq : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)) :=
    (hE.stronglyAdapted_pairing (f := fun x ↦ (φ (s : ℝ) x) ^ 2) (hmeas_s.pow_const 2)
      ⟨C₀' ^ 2, fun x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC₀' _ x) 2⟩ s).mono (ℱ.mono hs.2)
  have hdbl : StronglyMeasurable[ℱ t] (fun ω ↦
      ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) :=
    (stronglyMeasurable_double_integral (fun ω ↦ hE.hX_fin s ω)
      (fun f hf hfb ↦ hE.stronglyAdapted_pairing hf hfb s) hE.hg_cont hE.hg_bdd
      hmeas_s ⟨C₀', fun x ↦ hC₀' _ x⟩ hmeas_s ⟨C₀', fun x ↦ hC₀' _ x⟩).mono (ℱ.mono hs.2)
  exact hsq.add hdbl

/-- Pointwise bound on `|timeTestMart X φ t ω|` in terms of `supMass X t ω`. -/
theorem SuperprocessEnv.abs_timeTestMart_le (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (t : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, |timeTestMart X φ t ω| ≤ K * supMass X t ω := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  let C₀' : ℝ := max C₀ 0
  let Cd : ℝ := max Ct 0 + max CΔ 0
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  have hCd_nn : 0 ≤ Cd := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨2 * C₀' + Cd * (t : ℝ), by positivity, fun ω ↦ ?_⟩
  have : IsFiniteMeasure (X t ω) := hE.hX_fin t ω
  have : IsFiniteMeasure (X 0 ω) := hE.hX_fin 0 ω
  have h1 : |∫ x, φ (t : ℝ) x ∂(X t ω)| ≤ C₀' * supMass X t ω :=
    (abs_integral_le_mul_totalMass (hφ.contDiff_slice _).continuous.measurable
      (fun x ↦ (hC₀ _ x).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass le_rfl ω) hC₀'_nn)
  have h2 : |∫ x, φ 0 x ∂(X 0 ω)| ≤ C₀' * supMass X t ω :=
    (abs_integral_le_mul_totalMass (hφ.contDiff_slice 0).continuous.measurable
      (fun x ↦ (hC₀ 0 x).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass zero_le ω) hC₀'_nn)
  have hdrift_cont : Continuous (fun s : ℝ≥0 ↦
      ∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) :=
    hE.continuous_pairing_diag hφ.continuous_uncurry_dt_add_lap
      ⟨Cd, fun r x ↦ (abs_add_le _ _).trans
        (add_le_add ((hCt r x).trans (le_max_left _ _)) ((hCΔ r x).trans (le_max_left _ _)))⟩ ω
  have hdrift_int : IntegrableOn (fun s : ℝ≥0 ↦
      ∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω))
      (Ioc (0 : ℝ≥0) t) nnvolume :=
    (hdrift_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h3 : |∫ s in Ioc (0 : ℝ≥0) t,
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) ∂nnvolume| ≤
      Cd * (t : ℝ) * supMass X t ω := by
    calc |∫ s in Ioc (0 : ℝ≥0) t,
            (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) ∂nnvolume|
        ≤ ∫ s in Ioc (0 : ℝ≥0) t,
            |∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (0 : ℝ≥0) t, (Cd * supMass X t ω) ∂nnvolume := by
          refine setIntegral_mono_on hdrift_int.abs
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
            measurableSet_Ioc fun s hs ↦ ?_
          have : IsFiniteMeasure (X s ω) := hE.hX_fin s ω
          have hmeas_x : Measurable (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) :=
            (hφ.continuous_uncurry_dt_add_lap.comp
              (continuous_const.prodMk continuous_id)).measurable
          exact (abs_integral_le_mul_totalMass hmeas_x (fun x ↦ (abs_add_le _ _).trans
            (add_le_add ((hCt _ x).trans (le_max_left _ _))
              ((hCΔ _ x).trans (le_max_left _ _))))).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass hs.2 ω) hCd_nn)
      _ = Cd * (t : ℝ) * supMass X t ω := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal]
          ring
  rw [timeTestMart]
  have htri1 := abs_sub (∫ x, φ (t : ℝ) x ∂(X t ω) - ∫ x, φ 0 x ∂(X 0 ω))
    (∫ s in Ioc (0 : ℝ≥0) t,
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) ∂nnvolume)
  have htri2 := abs_sub (∫ x, φ (t : ℝ) x ∂(X t ω)) (∫ x, φ 0 x ∂(X 0 ω))
  linarith

/-- `timeTestMart X φ t` belongs to `L^2(P)` for every `t`. -/
theorem SuperprocessEnv.memLp_timeTestMart (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (t : ℝ≥0) :
    MemLp (timeTestMart X φ t) 2 P := by
  obtain ⟨K, _, hK⟩ := hE.abs_timeTestMart_le hφ t
  refine ((hE.memLp_supMass t).const_mul K).mono'
    (((hE.stronglyAdapted_timeTestMart hφ t).mono (ℱ.le t)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using hK ω

/-- Pointwise bound on `|timeQuadVar g X φ t ω|` in terms of `supMass X t ω` and its square. -/
theorem SuperprocessEnv.abs_timeQuadVar_le (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (t : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω,
      |timeQuadVar g X φ t ω| ≤ K * (supMass X t ω + (supMass X t ω) ^ 2) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let C₀' : ℝ := max C₀ 0
  let Cg' : ℝ := max Cg 0
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  have hCg'_nn : 0 ≤ Cg' := le_max_right _ _
  refine ⟨(t : ℝ) * (C₀' ^ 2 + Cg' * C₀' ^ 2), by positivity, fun ω ↦ ?_⟩
  have hint : IntegrableOn (fun s : ℝ≥0 ↦ (∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)) +
      ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω))
      (Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hE.continuousOn_quadVar_time hφ t ω).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  rw [timeQuadVar]
  calc |∫ s in Ioc (0 : ℝ≥0) t, ((∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)) +
          ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume|
      ≤ ∫ s in Ioc (0 : ℝ≥0) t, |(∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)) +
          ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)| ∂nnvolume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ≥0) t,
          ((C₀' ^ 2 + Cg' * C₀' ^ 2) * (supMass X t ω + (supMass X t ω) ^ 2)) ∂nnvolume := by
        refine setIntegral_mono_on hint.abs
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
          measurableSet_Ioc fun s hs ↦ ?_
        have : IsFiniteMeasure (X s ω) := hE.hX_fin s ω
        have hm := (hφ.contDiff_slice (s : ℝ)).continuous.measurable
        have hb1 : |∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω)| ≤ C₀' ^ 2 * supMass X t ω :=
          (abs_integral_le_mul_totalMass (hm.pow_const 2) (fun x ↦ by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hC₀ _ x).trans (le_max_left _ _)) 2)).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass hs.2 ω) (sq_nonneg _))
        have hb2 : |∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)| ≤
            Cg' * C₀' ^ 2 * (supMass X t ω) ^ 2 := by
          have h := abs_double_integral_le_mul_sq_totalMass (ν := X s ω)
            (Cg := Cg') (Cf := C₀') (Ch := C₀') hE.hg_cont.measurable hm hm
            (fun p ↦ (hCg p).trans (le_max_left Cg 0))
            (fun x ↦ (hC₀ _ x).trans (le_max_left C₀ 0))
            (fun x ↦ (hC₀ _ x).trans (le_max_left C₀ 0)) hCg'_nn hC₀'_nn
          have hsq_le : (totalMass X s ω) ^ 2 ≤ (supMass X t ω) ^ 2 :=
            pow_le_pow_left₀ measureReal_nonneg (hE.le_supMass hs.2 ω) 2
          calc |∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)|
              ≤ Cg' * C₀' * C₀' * (totalMass X s ω) ^ 2 := h
            _ = Cg' * C₀' ^ 2 * (totalMass X s ω) ^ 2 := by ring
            _ ≤ Cg' * C₀' ^ 2 * (supMass X t ω) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
        have htri := abs_add_le (∫ x, (φ (s : ℝ) x) ^ 2 ∂(X s ω))
          (∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω))
        have hsm_nn := hE.supMass_nonneg t ω
        have hcross1 : 0 ≤ C₀' ^ 2 * (supMass X t ω) ^ 2 := by positivity
        have hcross2 : 0 ≤ Cg' * C₀' ^ 2 * supMass X t ω := by positivity
        linarith
    _ = (t : ℝ) * (C₀' ^ 2 + Cg' * C₀' ^ 2) * (supMass X t ω + (supMass X t ω) ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
        ring

/-- `timeQuadVar g X φ t` is `P`-integrable for every `t`. -/
theorem SuperprocessEnv.integrable_timeQuadVar (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (t : ℝ≥0) :
    Integrable (timeQuadVar g X φ t) P := by
  obtain ⟨K, _, hK⟩ := hE.abs_timeQuadVar_le hφ t
  refine (((hE.integrable_supMass t).add (hE.integrable_sq_supMass t)).const_mul K).mono'
    (((hE.stronglyAdapted_timeQuadVar hφ t).mono (ℱ.le t)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply] using hK ω

end TimeDependentProperties

end ProbabilityTheory
