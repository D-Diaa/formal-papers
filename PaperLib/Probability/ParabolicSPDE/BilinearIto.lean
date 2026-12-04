module

public import PaperLib.Probability.ParabolicSPDE.TimeMartingale

/-!
# Bilinear Semimartingale Itô Product Expectation Formula

This module proves Part 3 of the Perkins–Walsh martingale-measure calculus
(`bilinearItoProduct_of_superprocessEnv`): for every `SuperprocessEnv` and every pair of space-time
test functions $\varphi, \psi \in C^{1,2}_b$, the product pairing expectation satisfies the
bilinear Itô product identity.

## Proof outline

1. Show `SpaceTimeC12` is closed under addition and subtraction.
2. Prove measurability and integrability of `rawBilinearItoIntegrand` via `supMass` domination.
3. Establish the diagonal case $\psi = \varphi$ by telescoping $Y_t^2 - Y_0^2$ along
   `uniformGrid 0 t n`, using increment orthogonality (`setIntegral_mul_sub_eq_zero`), the
   quadratic-variation identity (`setIntegral_sq_sub_eq_setIntegral_sub_of_quadVar`) from Part 1,
   weighted cross-term elimination (`tendsto_zero_of_abs_le_weighted`), and dominated convergence.
4. Polarize via $\varphi \pm \psi$ together with `double_integral_symm`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Linear Closure of `SpaceTimeC12` -/

section SpaceTimeLinear

variable {d : ℕ}

/-- Pointwise sum of two `SpaceTimeC12` functions has time derivative equal to the sum of time
derivatives. -/
theorem SpaceTimeC12.deriv_add_time {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun r ↦ φ r x + ψ r x) t =
      deriv (fun r ↦ φ r x) t + deriv (fun r ↦ ψ r x) t := by
  have h := ((hφ.hasDerivAt_time t x).add (hψ.hasDerivAt_time t x)).deriv
  rwa [← hφ.deriv_time_eq t x, ← hψ.deriv_time_eq t x] at h

/-- Pointwise difference of two `SpaceTimeC12` functions has time derivative equal to the
difference of time derivatives. -/
theorem SpaceTimeC12.deriv_sub_time {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun r ↦ φ r x - ψ r x) t =
      deriv (fun r ↦ φ r x) t - deriv (fun r ↦ ψ r x) t := by
  have h := ((hφ.hasDerivAt_time t x).sub (hψ.hasDerivAt_time t x)).deriv
  rwa [← hφ.deriv_time_eq t x, ← hψ.deriv_time_eq t x] at h

/-- Spatial Laplacian of the sum of two `SpaceTimeC12` slices. -/
theorem SpaceTimeC12.laplacian_add_slice {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z ↦ φ t z + ψ t z) x = Δ (φ t) x + Δ (ψ t) x :=
  (hφ.contDiff_slice t).contDiffAt.laplacian_add (hψ.contDiff_slice t).contDiffAt

/-- Spatial Laplacian of the difference of two `SpaceTimeC12` slices. -/
theorem SpaceTimeC12.laplacian_sub_slice {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z ↦ φ t z - ψ t z) x = Δ (φ t) x - Δ (ψ t) x :=
  (hφ.contDiff_slice t).contDiffAt.laplacian_sub (hψ.contDiff_slice t).contDiffAt

/-- `SpaceTimeC12` is closed under pointwise addition. -/
theorem SpaceTimeC12.add {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) :
    SpaceTimeC12 (fun t x ↦ φ t x + ψ t x) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩; rcases hψ.hdt with ⟨Dt, hDt⟩
  rcases hφ.hgrad with ⟨Cg, hCg⟩; rcases hψ.hgrad with ⟨Dg, hDg⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩; rcases hψ.hlap with ⟨DΔ, hDΔ⟩
  refine ⟨?_, ⟨C₀ + D₀, fun t x ↦ (abs_add_le _ _).trans (add_le_add (hC₀ t x) (hD₀ t x))⟩,
    ⟨Ct + Dt, fun t x ↦ by
      rw [hφ.deriv_add_time hψ t x]
      exact (abs_add_le _ _).trans (add_le_add (hCt t x) (hDt t x))⟩,
    ⟨Cg + Dg, fun t x ↦ ?_⟩,
    ⟨CΔ + DΔ, fun t x ↦ by
      rw [hφ.laplacian_add_slice hψ t x]
      exact (abs_add_le _ _).trans (add_le_add (hCΔ t x) (hDΔ t x))⟩⟩
  · have heq : Function.uncurry (fun t x ↦ φ t x + ψ t x) =
        fun p ↦ Function.uncurry φ p + Function.uncurry ψ p := rfl
    rw [heq]; exact hφ.hcd.add hψ.hcd
  · have h1 := (hφ.contDiff_slice t).differentiable (by norm_num) x
    have h2 := (hψ.contDiff_slice t).differentiable (by norm_num) x
    rw [fderiv_fun_add h1 h2]
    exact (norm_add_le _ _).trans (add_le_add (hCg t x) (hDg t x))

/-- `SpaceTimeC12` is closed under pointwise subtraction. -/
theorem SpaceTimeC12.sub {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) :
    SpaceTimeC12 (fun t x ↦ φ t x - ψ t x) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩; rcases hψ.hdt with ⟨Dt, hDt⟩
  rcases hφ.hgrad with ⟨Cg, hCg⟩; rcases hψ.hgrad with ⟨Dg, hDg⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩; rcases hψ.hlap with ⟨DΔ, hDΔ⟩
  refine ⟨?_, ⟨C₀ + D₀, fun t x ↦ (abs_sub _ _).trans (add_le_add (hC₀ t x) (hD₀ t x))⟩,
    ⟨Ct + Dt, fun t x ↦ by
      rw [hφ.deriv_sub_time hψ t x]
      exact (abs_sub _ _).trans (add_le_add (hCt t x) (hDt t x))⟩,
    ⟨Cg + Dg, fun t x ↦ ?_⟩,
    ⟨CΔ + DΔ, fun t x ↦ by
      rw [hφ.laplacian_sub_slice hψ t x]
      exact (abs_sub _ _).trans (add_le_add (hCΔ t x) (hDΔ t x))⟩⟩
  · have heq : Function.uncurry (fun t x ↦ φ t x - ψ t x) =
        fun p ↦ Function.uncurry φ p - Function.uncurry ψ p := rfl
    rw [heq]; exact hφ.hcd.sub hψ.hcd
  · have h1 := (hφ.contDiff_slice t).differentiable (by norm_num) x
    have h2 := (hψ.contDiff_slice t).differentiable (by norm_num) x
    rw [fderiv_fun_sub h1 h2]
    exact (norm_sub_le _ _).trans (add_le_add (hCg t x) (hDg t x))

end SpaceTimeLinear

/-! ### 2. Bilinear Itô Integrand Regularity and Integrability -/

section BilinearIntegrand

/-- Raw drift-plus-covariation integrand for the bilinear Itô product formula, definitionally
equal to `bilinearItoIntegrand`. -/
noncomputable def rawBilinearItoIntegrand {d : ℕ} {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ x, φ (s : ℝ) x ∂(X s ω)) *
      (∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω)) +
    (∫ x, ψ (s : ℝ) x ∂(X s ω)) *
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) +
    (∫ x, φ (s : ℝ) x * ψ (s : ℝ) x ∂(X s ω)) +
    ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(X s ω)) ∂(X s ω)

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Product of two time-slice pairings is `P`-integrable. -/
theorem SuperprocessEnv.integrable_pairing_mul (hE : SuperprocessEnv ℱ P μ g X)
    {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ (∫ x, φ (t : ℝ) x ∂(X t ω)) * (∫ x, ψ (t : ℝ) x ∂(X t ω))) P := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hψ.hbdd with ⟨D₀, hD₀⟩
  have h1 : MemLp (fun ω ↦ ∫ x, φ (t : ℝ) x ∂(X t ω)) 2 P :=
    (hE.hX_meas_L2 (φ (t : ℝ)) (hφ.contDiff_slice _).continuous.measurable
      ⟨C₀, fun x ↦ hC₀ _ x⟩).2 t
  have h2 : MemLp (fun ω ↦ ∫ x, ψ (t : ℝ) x ∂(X t ω)) 2 P :=
    (hE.hX_meas_L2 (ψ (t : ℝ)) (hψ.contDiff_slice _).continuous.measurable
      ⟨D₀, fun x ↦ hD₀ _ x⟩).2 t
  simpa only [Pi.mul_def] using h1.integrable_mul h2

/-- Continuity on `Icc 0 t` of `s ↦ rawBilinearItoIntegrand g X φ ψ s ω`. -/
theorem SuperprocessEnv.continuousOn_bilinearItoIntegrand (hE : SuperprocessEnv ℱ P μ g X)
    {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ)
    (t : ℝ≥0) (ω : Ω) :
    ContinuousOn (fun s : ℝ≥0 ↦ rawBilinearItoIntegrand g X φ ψ s ω) (Icc 0 t) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩; rcases hψ.hdt with ⟨Dt, hDt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩; rcases hψ.hlap with ⟨DΔ, hDΔ⟩
  let C₀' : ℝ := max C₀ 0
  let D₀' : ℝ := max D₀ 0
  have hc_φ := hE.continuous_pairing_diag hφ.continuous_uncurry hφ.hbdd ω
  have hc_ψ := hE.continuous_pairing_diag hψ.continuous_uncurry hψ.hbdd ω
  have hc_Lφ := hE.continuous_pairing_diag hφ.continuous_uncurry_dt_add_lap
    ⟨Ct + CΔ, fun r x ↦ (abs_add_le _ _).trans (add_le_add (hCt r x) (hCΔ r x))⟩ ω
  have hc_Lψ := hE.continuous_pairing_diag hψ.continuous_uncurry_dt_add_lap
    ⟨Dt + DΔ, fun r x ↦ (abs_add_le _ _).trans (add_le_add (hDt r x) (hDΔ r x))⟩ ω
  have hmul_u : Continuous (Function.uncurry fun r (x : EuclideanSpace ℝ (Fin d)) ↦
      φ r x * ψ r x) := hφ.continuous_uncurry.mul hψ.continuous_uncurry
  have hc_φψ := hE.continuous_pairing_diag hmul_u
    ⟨C₀' * D₀', fun r x ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hC₀ r x).trans (le_max_left _ _))
        ((hD₀ r x).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩ ω
  have hc_dbl := continuousOn_double_integral_time_dep (fun s ↦ hE.hX_fin s ω)
    (fun f hf hfb ↦ hE.hX_cont f hf hfb ω) hE.hg_cont hE.hg_bdd (a := t)
    hφ.continuous_uncurry.continuousOn ⟨C₀', fun r _ x ↦ (hC₀ r x).trans (le_max_left _ _)⟩
    hψ.continuous_uncurry.continuousOn ⟨D₀', fun r _ x ↦ (hD₀ r x).trans (le_max_left _ _)⟩
  exact (((hc_φ.mul hc_Lψ).add (hc_ψ.mul hc_Lφ)).add hc_φψ).continuousOn.add hc_dbl

/-- Strong measurability of `ω ↦ ∫ s in Ioc 0 t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume`. -/
theorem SuperprocessEnv.stronglyMeasurable_integral_bilinearItoIntegrand
    (hE : SuperprocessEnv ℱ P μ g X) {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩; rcases hψ.hdt with ⟨Dt, hDt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩; rcases hψ.hlap with ⟨DΔ, hDΔ⟩
  let C₀' : ℝ := max C₀ 0
  let D₀' : ℝ := max D₀ 0
  refine stronglyMeasurable_integral_Ioc_nnvolume zero_le (fun s hs ↦ ?_)
    (fun ω ↦ hE.continuousOn_bilinearItoIntegrand hφ hψ t ω)
  have hs_φ := (hE.stronglyAdapted_pairing (hφ.contDiff_slice (s : ℝ)).continuous.measurable
    ⟨C₀, fun x ↦ hC₀ (s : ℝ) x⟩ s).mono (ℱ.mono hs.2)
  have hs_ψ := (hE.stronglyAdapted_pairing (hψ.contDiff_slice (s : ℝ)).continuous.measurable
    ⟨D₀, fun x ↦ hD₀ (s : ℝ) x⟩ s).mono (ℱ.mono hs.2)
  have hs_Lφ := (hE.stronglyAdapted_pairing (hφ.continuous_dt_add_lap_slice (s : ℝ)).measurable
    ⟨Ct + CΔ, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCt (s : ℝ) x) (hCΔ (s : ℝ) x))⟩ s).mono
    (ℱ.mono hs.2)
  have hs_Lψ := (hE.stronglyAdapted_pairing (hψ.continuous_dt_add_lap_slice (s : ℝ)).measurable
    ⟨Dt + DΔ, fun x ↦ (abs_add_le _ _).trans (add_le_add (hDt (s : ℝ) x) (hDΔ (s : ℝ) x))⟩ s).mono
    (ℱ.mono hs.2)
  have hs_φψ := (hE.stronglyAdapted_pairing
    ((hφ.contDiff_slice (s : ℝ)).continuous.measurable.mul
      (hψ.contDiff_slice (s : ℝ)).continuous.measurable)
    ⟨C₀' * D₀', fun x ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul]
      exact mul_le_mul ((hC₀ (s : ℝ) x).trans (le_max_left _ _))
        ((hD₀ (s : ℝ) x).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩ s).mono
    (ℱ.mono hs.2)
  have hs_dbl := (stronglyMeasurable_double_integral (fun ω ↦ hE.hX_fin s ω)
    (fun f hf hfb ↦ hE.stronglyAdapted_pairing hf hfb s) hE.hg_cont hE.hg_bdd
    (hφ.contDiff_slice (s : ℝ)).continuous.measurable ⟨C₀, fun x ↦ hC₀ (s : ℝ) x⟩
    (hψ.contDiff_slice (s : ℝ)).continuous.measurable ⟨D₀, fun x ↦ hD₀ (s : ℝ) x⟩).mono
    (ℱ.mono hs.2)
  exact (((hs_φ.mul hs_Lψ).add (hs_ψ.mul hs_Lφ)).add hs_φψ).add hs_dbl

/-- Integrability of `ω ↦ ∫ s in Ioc 0 t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume`. -/
theorem SuperprocessEnv.integrable_integral_bilinearItoIntegrand
    (hE : SuperprocessEnv ℱ P μ g X) {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ) (t : ℝ≥0) :
    Integrable
      (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume) P := by
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩; rcases hψ.hdt with ⟨Dt, hDt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩; rcases hψ.hlap with ⟨DΔ, hDΔ⟩
  let Cg' : ℝ := max Cg 0
  let C₀' : ℝ := max C₀ 0; let D₀' : ℝ := max D₀ 0
  let CLφ : ℝ := max Ct 0 + max CΔ 0
  let CLψ : ℝ := max Dt 0 + max DΔ 0
  let K : ℝ := C₀' * CLψ + D₀' * CLφ + C₀' * D₀' + Cg' * C₀' * D₀'
  have hK_nn : 0 ≤ K := by positivity
  have hdom : Integrable (fun ω ↦ (t : ℝ) * K * (supMass X t ω + (supMass X t ω) ^ 2)) P :=
    ((hE.integrable_supMass t).add (hE.integrable_sq_supMass t)).const_mul _
  refine hdom.mono'
    (((hE.stronglyMeasurable_integral_bilinearItoIntegrand hφ hψ t).mono
      (ℱ.le t)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint : IntegrableOn (fun s : ℝ≥0 ↦ rawBilinearItoIntegrand g X φ ψ s ω)
      (Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hE.continuousOn_bilinearItoIntegrand hφ hψ t ω).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  calc |∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume|
      ≤ ∫ s in Ioc (0 : ℝ≥0) t, |rawBilinearItoIntegrand g X φ ψ s ω| ∂nnvolume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ≥0) t, (K * (supMass X t ω + (supMass X t ω) ^ 2)) ∂nnvolume := by
        refine setIntegral_mono_on hint.abs
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
          measurableSet_Ioc fun s hs ↦ ?_
        have : IsFiniteMeasure (X s ω) := hE.hX_fin s ω
        have hmφ : Measurable (φ (s : ℝ)) := (hφ.contDiff_slice _).continuous.measurable
        have hmψ : Measurable (ψ (s : ℝ)) := (hψ.contDiff_slice _).continuous.measurable
        have hmLφ := (hφ.continuous_dt_add_lap_slice (s : ℝ)).measurable
        have hmLψ := (hψ.continuous_dt_add_lap_slice (s : ℝ)).measurable
        have hM := hE.le_supMass hs.2 ω
        have hM_nn := hE.supMass_nonneg t ω
        have bφ : |∫ x, φ (s : ℝ) x ∂(X s ω)| ≤ C₀' * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmφ (fun x ↦ (hC₀ _ x).trans (le_max_left _ _))).trans
            (mul_le_mul_of_nonneg_left hM (le_max_right _ _))
        have bψ : |∫ x, ψ (s : ℝ) x ∂(X s ω)| ≤ D₀' * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmψ (fun x ↦ (hD₀ _ x).trans (le_max_left _ _))).trans
            (mul_le_mul_of_nonneg_left hM (le_max_right _ _))
        have bLφ : |∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)| ≤
            CLφ * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmLφ (fun x ↦ (abs_add_le _ _).trans
            (add_le_add ((hCt _ x).trans (le_max_left _ _))
              ((hCΔ _ x).trans (le_max_left _ _))))).trans
            (mul_le_mul_of_nonneg_left hM (by positivity))
        have bLψ : |∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω)| ≤
            CLψ * supMass X t ω :=
          (abs_integral_le_mul_totalMass hmLψ (fun x ↦ (abs_add_le _ _).trans
            (add_le_add ((hDt _ x).trans (le_max_left _ _))
              ((hDΔ _ x).trans (le_max_left _ _))))).trans
            (mul_le_mul_of_nonneg_left hM (by positivity))
        have b1 : |(∫ x, φ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω))| ≤
            C₀' * CLψ * (supMass X t ω) ^ 2 := by
          rw [abs_mul]
          calc |∫ x, φ (s : ℝ) x ∂(X s ω)| *
                  |∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω)|
              ≤ (C₀' * supMass X t ω) * (CLψ * supMass X t ω) :=
                mul_le_mul bφ bLψ (abs_nonneg _) (by positivity)
            _ = C₀' * CLψ * (supMass X t ω) ^ 2 := by ring
        have b2 : |(∫ x, ψ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω))| ≤
            D₀' * CLφ * (supMass X t ω) ^ 2 := by
          rw [abs_mul]
          calc |∫ x, ψ (s : ℝ) x ∂(X s ω)| *
                  |∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)|
              ≤ (D₀' * supMass X t ω) * (CLφ * supMass X t ω) :=
                mul_le_mul bψ bLφ (abs_nonneg _) (by positivity)
            _ = D₀' * CLφ * (supMass X t ω) ^ 2 := by ring
        have b3 : |∫ x, φ (s : ℝ) x * ψ (s : ℝ) x ∂(X s ω)| ≤ C₀' * D₀' * supMass X t ω :=
          (abs_integral_le_mul_totalMass (hmφ.mul hmψ) (fun x ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            exact mul_le_mul ((hC₀ _ x).trans (le_max_left _ _))
              ((hD₀ _ x).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))).trans
            (mul_le_mul_of_nonneg_left hM (by positivity))
        have b4 : |∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(X s ω)) ∂(X s ω)| ≤
            Cg' * C₀' * D₀' * (supMass X t ω) ^ 2 := by
          have h := abs_double_integral_le_mul_sq_totalMass (ν := X s ω)
            (Cg := Cg') (Cf := C₀') (Ch := D₀')
            hE.hg_cont.measurable hmφ hmψ
            (fun p ↦ (hCg p).trans (le_max_left _ _))
            (fun x ↦ (hC₀ _ x).trans (le_max_left _ _))
            (fun x ↦ (hD₀ _ x).trans (le_max_left _ _)) (le_max_right _ _) (le_max_right _ _)
          have hsq : (totalMass X s ω) ^ 2 ≤ (supMass X t ω) ^ 2 :=
            pow_le_pow_left₀ measureReal_nonneg hM 2
          exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        rw [rawBilinearItoIntegrand]
        have t1 := abs_add_le ((∫ x, φ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω)) +
          (∫ x, ψ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) +
          (∫ x, φ (s : ℝ) x * ψ (s : ℝ) x ∂(X s ω)))
          (∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(X s ω)) ∂(X s ω))
        have t2 := abs_add_le ((∫ x, φ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω)) +
          (∫ x, ψ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)))
          (∫ x, φ (s : ℝ) x * ψ (s : ℝ) x ∂(X s ω))
        have t3 := abs_add_le ((∫ x, φ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω)))
          ((∫ x, ψ (s : ℝ) x ∂(X s ω)) *
            (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)))
        have hc1 : 0 ≤ (C₀' * CLψ + D₀' * CLφ + Cg' * C₀' * D₀') * supMass X t ω := by positivity
        have hc2 : 0 ≤ C₀' * D₀' * (supMass X t ω) ^ 2 := by positivity
        dsimp [K]
        linarith
    _ = (t : ℝ) * K * (supMass X t ω + (supMass X t ω) ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
        ring

end BilinearIntegrand

/-! ### 3. Diagonal Identity and Polarization -/

section BilinearProof

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Drift Riemann-sum convergence for the diagonal Itô product identity. -/
private lemma tendsto_drift_sum_diag (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ∫ ω, 2 * (∫ x, φ (uniformGrid 0 t n k : ℝ) x ∂(X (uniformGrid 0 t n k) ω)) *
          (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)),
            (∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω)) ∂nnvolume) ∂P)
      atTop (𝓝 (∫ ω, (∫ r in Ioc (0 : ℝ≥0) t,
        2 * (∫ x, φ (r : ℝ) x ∂(X r ω)) *
          (∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω)) ∂nnvolume) ∂P)) := by
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  let C₀' : ℝ := max C₀ 0
  let Cd : ℝ := max Ct 0 + max CΔ 0
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ ∫ x, φ (r : ℝ) x ∂(X r ω)
  let D : ℝ≥0 → Ω → ℝ := fun r ω ↦
    ∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω)
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    2 * Y (uniformGrid 0 t n k) ω *
      (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume)
  have hY_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ Y r ω) :=
    fun ω ↦ hE.continuous_pairing_diag hφ.continuous_uncurry hφ.hbdd ω
  have hD_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ D r ω) := fun ω ↦
    hE.continuous_pairing_diag hφ.continuous_uncurry_dt_add_lap
      ⟨Cd, fun r x ↦ (abs_add_le _ _).trans
        (add_le_add ((hCt r x).trans (le_max_left _ _)) ((hCΔ r x).trans (le_max_left _ _)))⟩ ω
  have hD_bdd : ∀ ω (r : ℝ≥0), r ≤ t → |D r ω| ≤ Cd * supMass X t ω := by
    intro ω r hrt
    have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
    have hmeas := (hφ.continuous_dt_add_lap_slice (r : ℝ)).measurable
    exact (abs_integral_le_mul_totalMass hmeas (fun x ↦ (abs_add_le _ _).trans
      (add_le_add ((hCt _ x).trans (le_max_left _ _))
        ((hCΔ _ x).trans (le_max_left _ _))))).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) (by positivity))
  have hY_bdd : ∀ ω (r : ℝ≥0), r ≤ t → |Y r ω| ≤ C₀' * supMass X t ω := by
    intro ω r hrt
    have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
    exact (abs_integral_le_mul_totalMass (hφ.contDiff_slice _).continuous.measurable
      (fun x ↦ (hC₀ _ x).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) (le_max_right _ _))
  have hS_sm : ∀ n k (hk : k ∈ Finset.range (n + 1)),
      StronglyMeasurable (fun ω ↦ 2 * Y (uniformGrid 0 t n k) ω *
        (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume)) := by
    intro n k hk
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let u := uniformGrid 0 t n k
    let v := uniformGrid 0 t n (k + 1)
    have hY_sm : StronglyMeasurable (Y u) :=
      ((hE.stronglyAdapted_pairing (hφ.contDiff_slice _).continuous.measurable
        ⟨C₀, fun x ↦ hC₀ _ x⟩ u).mono (ℱ.le u))
    have hI_sm : StronglyMeasurable (fun ω ↦ ∫ r in Ioc u v, D r ω ∂nnvolume) := by
      refine (stronglyMeasurable_integral_Ioc_nnvolume (uniformGrid_mono 0 t n (Nat.le_succ k))
        (fun r hr ↦ ?_) (fun ω ↦ (hD_cont ω).continuousOn)).mono (ℱ.le v)
      exact (hE.stronglyAdapted_pairing (hφ.continuous_dt_add_lap_slice (r : ℝ)).measurable
        ⟨Cd, fun x ↦ (abs_add_le _ _).trans
          (add_le_add ((hCt _ x).trans (le_max_left _ _))
            ((hCΔ _ x).trans (le_max_left _ _)))⟩ r).mono (ℱ.mono hr.2)
    exact (stronglyMeasurable_const.mul hY_sm).mul hI_sm
  have hterm_bound : ∀ n k (hk : k ∈ Finset.range (n + 1)) (ω : Ω),
      |2 * Y (uniformGrid 0 t n k) ω *
          (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume)| ≤
        2 * C₀' * Cd * ((t : ℝ) / ((n : ℝ) + 1)) * (supMass X t ω) ^ 2 := by
    intro n k hk ω
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let u := uniformGrid 0 t n k
    let v := uniformGrid 0 t n (k + 1)
    have huv : u ≤ v := uniformGrid_mono 0 t n (Nat.le_succ k)
    have hvt : v ≤ t := uniformGrid_le zero_le n hk_le
    have hvu : (v : ℝ) - (u : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by
      have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := (0 : ℝ≥0)) (b := t) n k)
      rw [NNReal.coe_sub huv, NNReal.coe_div, tsub_zero] at hsub
      simpa [u, v] using hsub
    have hD_int : IntegrableOn (fun r ↦ D r ω) (Ioc u v) nnvolume :=
      ((hD_cont ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hI_le : |∫ r in Ioc u v, D r ω ∂nnvolume| ≤
        Cd * ((t : ℝ) / ((n : ℝ) + 1)) * supMass X t ω := by
      calc |∫ r in Ioc u v, D r ω ∂nnvolume|
          ≤ ∫ r in Ioc u v, |D r ω| ∂nnvolume := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc u v, (Cd * supMass X t ω) ∂nnvolume :=
            setIntegral_mono_on hD_int.abs
              (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
              measurableSet_Ioc fun r hr ↦ hD_bdd ω r (hr.2.trans hvt)
        _ = Cd * ((t : ℝ) / ((n : ℝ) + 1)) * supMass X t ω := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub huv, hvu]; ring
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc 2 * |Y u ω| * |∫ r in Ioc u v, D r ω ∂nnvolume|
        ≤ 2 * (C₀' * supMass X t ω) * (Cd * ((t : ℝ) / ((n : ℝ) + 1)) * supMass X t ω) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hY_bdd ω u (huv.trans hvt)) zero_le_two)
            hI_le (abs_nonneg _) (mul_nonneg zero_le_two (mul_nonneg (le_max_right _ _)
              (hE.supMass_nonneg t ω)))
      _ = 2 * C₀' * Cd * ((t : ℝ) / ((n : ℝ) + 1)) * (supMass X t ω) ^ 2 := by ring
  have hsum_eq : ∀ n, ∑ k ∈ Finset.range (n + 1),
      ∫ ω, 2 * Y (uniformGrid 0 t n k) ω *
        (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume) ∂P =
      ∫ ω, S n ω ∂P := fun n ↦ by
    dsimp only [S]
    rw [integral_finsetSum]
    intro k hk
    exact ((hE.integrable_sq_supMass t).const_mul _).mono'
      (hS_sm n k hk).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hterm_bound n k hk ω)
  change Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      ∫ ω, 2 * Y (uniformGrid 0 t n k) ω *
        (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume) ∂P)
      atTop (𝓝 (∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) ∂P))
  simp_rw [hsum_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ 2 * C₀' * Cd * (t : ℝ) * (supMass X t ω) ^ 2)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ (hS_sm n k hk).aestronglyMeasurable)
    ((hE.integrable_sq_supMass t).const_mul _)
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      calc |S n ω|
          ≤ ∑ k ∈ Finset.range (n + 1), |2 * Y (uniformGrid 0 t n k) ω *
              (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (n + 1),
              (2 * C₀' * Cd * ((t : ℝ) / ((n : ℝ) + 1)) * (supMass X t ω) ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ hterm_bound n k hk ω
        _ = 2 * C₀' * Cd * (t : ℝ) * (supMass X t ω) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            rw [hcast]; field_simp [hne])
    (Eventually.of_forall fun ω ↦ ?_)
  by_cases ht0 : t = 0
  · subst ht0
    have hS0 : ∀ n, S n ω = 0 := fun n ↦ Finset.sum_eq_zero fun k hk ↦ by
      have hk1 : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hk2 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have h1 : uniformGrid (0 : ℝ≥0) 0 n k = 0 :=
        le_antisymm (uniformGrid_le le_rfl n hk1) zero_le
      have h2 : uniformGrid (0 : ℝ≥0) 0 n (k + 1) = 0 :=
        le_antisymm (uniformGrid_le le_rfl n hk2) zero_le
      rw [h1, h2]; simp
    simp_rw [hS0]; simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have hYD_int : IntegrableOn (fun r : ℝ≥0 ↦ 2 * Y r ω * D r ω) (Ioc (0 : ℝ≥0) t) nnvolume :=
    (((continuous_const.mul (hY_cont ω)).mul (hD_cont ω)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hU := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
      (hY_cont ω).continuousOn)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := Cd * supMass X t ω + 1
  have hM : 0 < M := by have := hE.supMass_nonneg t ω; positivity
  let η : ℝ := ε / (4 * M * (t : ℝ))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := hU η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hδ).mp h1; linarith)
  rw [Real.dist_eq,
    setIntegral_Ioc_eq_sum_grid hYD_int (uniformGrid_mono 0 t n)
      (uniformGrid_zero 0 t n) (uniformGrid_end zero_le n)]
  dsimp only [S]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |2 * Y (uniformGrid 0 t n k) ω *
            (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume) -
          ∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)),
            2 * Y r ω * D r ω ∂nnvolume| ≤
        2 * η * M * ((t : ℝ) / ((n : ℝ) + 1)) := by
    intro k hk
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let u := uniformGrid 0 t n k
    let v := uniformGrid 0 t n (k + 1)
    have huv : u ≤ v := uniformGrid_mono 0 t n (Nat.le_succ k)
    have hvt : v ≤ t := uniformGrid_le zero_le n hk_le
    have hvu : (v : ℝ) - (u : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by
      have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := (0 : ℝ≥0)) (b := t) n k)
      rw [NNReal.coe_sub huv, NNReal.coe_div, tsub_zero] at hsub
      simpa [u, v] using hsub
    have hD_int : IntegrableOn (fun r ↦ D r ω) (Ioc u v) nnvolume :=
      ((hD_cont ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hsub_uv : Ioc u v ⊆ Ioc (0 : ℝ≥0) t :=
      Ioc_subset_Ioc zero_le hvt
    rw [← integral_const_mul,
      ← integral_sub (hD_int.const_mul (2 * Y u ω)) (hYD_int.mono_set hsub_uv)]
    calc |∫ r in Ioc u v, (2 * Y u ω * D r ω - 2 * Y r ω * D r ω) ∂nnvolume|
        ≤ ∫ r in Ioc u v, |2 * Y u ω * D r ω - 2 * Y r ω * D r ω| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc u v, (2 * η * M) ∂nnvolume := by
          refine setIntegral_mono_on
            ((hD_int.const_mul (2 * Y u ω)).sub (hYD_int.mono_set hsub_uv)).abs
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
            measurableSet_Ioc fun r hr ↦ ?_
          have hu_mem : u ∈ Icc 0 t := uniformGrid_mem_Icc zero_le n (Nat.le_of_succ_le hk_le)
          have hr_mem : r ∈ Icc 0 t := ⟨zero_le, hr.2.trans hvt⟩
          have hdr : dist u r < δ := by
            have h1 : (u : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hr.1.le
            have h2 : (r : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hr.2
            change |(u : ℝ) - (r : ℝ)| < δ
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
            linarith
          have hYr : |Y u ω - Y r ω| < η := by
            simpa [Real.dist_eq] using hδ_spec u hu_mem r hr_mem hdr
          have hfac : 2 * Y u ω * D r ω - 2 * Y r ω * D r ω = 2 * (Y u ω - Y r ω) * D r ω := by
            ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hYr.le zero_le_two)
            ((hD_bdd ω r (hr.2.trans hvt)).trans (by dsimp [M]; linarith))
            (abs_nonneg _) (by positivity)
      _ = 2 * η * M * ((t : ℝ) / ((n : ℝ) + 1)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub huv, hvu, mul_comm]
  calc |∑ k ∈ Finset.range (n + 1),
          (2 * Y (uniformGrid 0 t n k) ω *
              (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume) -
            ∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)),
              2 * Y r ω * D r ω ∂nnvolume)|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |2 * Y (uniformGrid 0 t n k) ω *
              (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume) -
            ∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)),
              2 * Y r ω * D r ω ∂nnvolume| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (n + 1), (2 * η * M * ((t : ℝ) / ((n : ℝ) + 1))) :=
        Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [hcast]; dsimp [η]; field_simp [hne]; ring
    _ < ε := half_lt_self hε

/-- Diagonal Itô product expectation identity ($\psi = \varphi$). -/
theorem SuperprocessEnv.diagonal_itoProduct (hE : SuperprocessEnv ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (t : ℝ≥0) :
    ∫ ω, (∫ x, φ (t : ℝ) x ∂(X t ω)) ^ 2 ∂P =
      ∫ ω, (∫ x, φ 0 x ∂(X 0 ω)) ^ 2 ∂P +
        ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ φ s ω ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  obtain ⟨hM, hML2, hbr⟩ := timeDependentMP_of_superprocessEnv hE hφ
  rcases hφ.hbdd with ⟨C₀, hC₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩
  let Cd : ℝ := max Ct 0 + max CΔ 0
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ ∫ x, φ (r : ℝ) x ∂(X r ω)
  let D : ℝ≥0 → Ω → ℝ := fun r ω ↦
    ∫ x, (deriv (fun s ↦ φ s x) (r : ℝ) + Δ (φ (r : ℝ)) x) ∂(X r ω)
  let A : ℝ≥0 → Ω → ℝ := fun r ω ↦ ∫ s in Ioc (0 : ℝ≥0) r, D s ω ∂nnvolume
  let M : ℝ≥0 → Ω → ℝ := timeTestMart X φ
  let Q : ℝ≥0 → Ω → ℝ := timeQuadVar g X φ
  have hY_L2 : ∀ r, MemLp (Y r) 2 P := fun r ↦
    (hE.hX_meas_L2 (φ (r : ℝ)) (hφ.contDiff_slice _).continuous.measurable
      ⟨C₀, fun x ↦ hC₀ _ x⟩).2 r
  have hY_sm : ∀ r, StronglyMeasurable[ℱ r] (Y r) := fun r ↦
    hE.stronglyAdapted_pairing (hφ.contDiff_slice _).continuous.measurable
      ⟨C₀, fun x ↦ hC₀ _ x⟩ r
  have hD_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ D r ω) := fun ω ↦
    hE.continuous_pairing_diag hφ.continuous_uncurry_dt_add_lap
      ⟨Cd, fun r x ↦ (abs_add_le _ _).trans
        (add_le_add ((hCt r x).trans (le_max_left _ _)) ((hCΔ r x).trans (le_max_left _ _)))⟩ ω
  have hA_L2 : ∀ r, MemLp (A r) 2 P := fun r ↦ by
    have heq : A r = fun ω ↦ (Y r ω - Y 0 ω) - M r ω := by
      ext ω; simp only [A, Y, D, M, timeTestMart_def, NNReal.coe_zero]; ring
    rw [heq]; exact ((hY_L2 r).sub (hY_L2 0)).sub (hML2 r).1
  have hA_sub_eq : ∀ {u v : ℝ≥0}, u ≤ v → ∀ ω,
      A v ω - A u ω = ∫ r in Ioc u v, D r ω ∂nnvolume := fun {u v} huv ω ↦
    setIntegral_Ioc_sub_eq_Ioc huv
      (((hD_cont ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hA_sub_le : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ t → ∀ ω,
      |A v ω - A u ω| ≤ Cd * ((v : ℝ) - (u : ℝ)) * supMass X t ω := by
    intro u v huv hvt ω
    rw [hA_sub_eq huv ω]
    have hD_int : IntegrableOn (fun r ↦ D r ω) (Ioc u v) nnvolume :=
      ((hD_cont ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    calc |∫ r in Ioc u v, D r ω ∂nnvolume|
        ≤ ∫ r in Ioc u v, |D r ω| ∂nnvolume := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc u v, (Cd * supMass X t ω) ∂nnvolume := by
          refine setIntegral_mono_on hD_int.abs
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; simp))
            measurableSet_Ioc fun r hr ↦ ?_
          have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
          have hmeas := (hφ.continuous_dt_add_lap_slice (r : ℝ)).measurable
          exact (abs_integral_le_mul_totalMass hmeas (fun x ↦ (abs_add_le _ _).trans
            (add_le_add ((hCt _ x).trans (le_max_left _ _))
              ((hCΔ _ x).trans (le_max_left _ _))))).trans
            (mul_le_mul_of_nonneg_left (hE.le_supMass (hr.2.trans hvt) ω) (by positivity))
      _ = Cd * ((v : ℝ) - (u : ℝ)) * supMass X t ω := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub huv]; ring
  have hQ_eq : ∀ n, ∑ k ∈ Finset.range (n + 1),
      ∫ ω, (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ^ 2 ∂P =
      ∫ ω, Q t ω ∂P := by
    intro n
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫ ω, (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ^ 2 ∂P =
        ∫ ω, Q (uniformGrid 0 t n (k + 1)) ω ∂P - ∫ ω, Q (uniformGrid 0 t n k) ω ∂P := by
      intro k _
      have h := setIntegral_sq_sub_eq_setIntegral_sub_of_quadVar hM hbr
        (uniformGrid_mono 0 t n (Nat.le_succ k)) (hML2 _).1 (hML2 _).1 (hML2 _).2 (hML2 _).2
        (@MeasurableSet.univ Ω (ℱ (uniformGrid 0 t n k)))
      rw [setIntegral_univ, setIntegral_univ, integral_sub (hML2 _).2 (hML2 _).2] at h
      exact h
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub (fun k ↦ ∫ ω, Q (uniformGrid 0 t n k) ω ∂P) (n + 1),
      uniformGrid_zero, uniformGrid_end zero_le]
    have hQ0 : Q 0 = 0 := by ext ω; simp [Q, timeQuadVar_zero]
    simp [hQ0]
  let a : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ∫ ω, (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ^ 2 ∂P
  let c : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ∫ ω, 2 * (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) *
      (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ∂P
  let dsum : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ∫ ω, 2 * Y (uniformGrid 0 t n k) ω *
      (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ∂P
  have htelescope : ∀ n, ∫ ω, (Y t ω) ^ 2 ∂P - ∫ ω, (Y 0 ω) ^ 2 ∂P =
      dsum n + a n + c n + ∫ ω, Q t ω ∂P := by
    intro n
    have hstep : ∀ k ∈ Finset.range (n + 1),
        ∫ ω, (Y (uniformGrid 0 t n (k + 1)) ω) ^ 2 ∂P -
          ∫ ω, (Y (uniformGrid 0 t n k) ω) ^ 2 ∂P =
        ∫ ω, 2 * Y (uniformGrid 0 t n k) ω *
            (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ∂P +
          ∫ ω, (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ^ 2 ∂P +
          ∫ ω, 2 * (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) *
            (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ∂P +
          ∫ ω, (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ^ 2 ∂P := by
      intro k _
      let u := uniformGrid 0 t n k
      let v := uniformGrid 0 t n (k + 1)
      have huv : u ≤ v := uniformGrid_mono 0 t n (Nat.le_succ k)
      have hYM_zero : ∫ ω, 2 * Y u ω * (M v ω - M u ω) ∂P = 0 := by
        have horth := setIntegral_mul_sub_eq_zero hM huv (hY_sm u)
          (by simpa only [Pi.mul_def] using (hY_L2 u).integrable_mul (hML2 u).1)
          (by simpa only [Pi.mul_def] using (hY_L2 u).integrable_mul (hML2 v).1)
          (@MeasurableSet.univ Ω (ℱ u))
        rw [setIntegral_univ] at horth
        have hEq : (fun ω ↦ 2 * Y u ω * (M v ω - M u ω)) =
            fun ω ↦ 2 * (Y u ω * (M v ω - M u ω)) := by ext ω; ring
        rw [hEq, integral_const_mul, horth, mul_zero]
      have halg : (fun ω ↦ (Y v ω) ^ 2 - (Y u ω) ^ 2) = fun ω ↦
          (((2 * Y u ω * (A v ω - A u ω) + 2 * Y u ω * (M v ω - M u ω)) +
            (A v ω - A u ω) ^ 2) + 2 * (A v ω - A u ω) * (M v ω - M u ω)) +
          (M v ω - M u ω) ^ 2 := by
        ext ω
        have hYv : Y v ω - Y u ω = (A v ω - A u ω) + (M v ω - M u ω) := by
          simp only [Y, A, D, M, timeTestMart_def]; ring
        have hsq : (Y v ω) ^ 2 - (Y u ω) ^ 2 =
            2 * Y u ω * (Y v ω - Y u ω) + (Y v ω - Y u ω) ^ 2 := by ring
        rw [hsq, hYv]; ring
      have h1 : Integrable (fun ω ↦ 2 * Y u ω * (A v ω - A u ω)) P := by
        have h := (hY_L2 u).integrable_mul ((hA_L2 v).sub (hA_L2 u))
        simpa only [Pi.mul_def, Pi.sub_apply, mul_assoc] using h.const_mul 2
      have h2 : Integrable (fun ω ↦ 2 * Y u ω * (M v ω - M u ω)) P := by
        have h := (hY_L2 u).integrable_mul ((hML2 v).1.sub (hML2 u).1)
        simpa only [Pi.mul_def, Pi.sub_apply, mul_assoc] using h.const_mul 2
      have h3 : Integrable (fun ω ↦ (A v ω - A u ω) ^ 2) P :=
        ((hA_L2 v).sub (hA_L2 u)).integrable_sq
      have h4 : Integrable (fun ω ↦ 2 * (A v ω - A u ω) * (M v ω - M u ω)) P := by
        have h := ((hA_L2 v).sub (hA_L2 u)).integrable_mul ((hML2 v).1.sub (hML2 u).1)
        simpa only [Pi.mul_def, Pi.sub_apply, mul_assoc] using h.const_mul 2
      have h5 : Integrable (fun ω ↦ (M v ω - M u ω) ^ 2) P :=
        ((hML2 v).1.sub (hML2 u).1).integrable_sq
      have h12 : Integrable (fun ω ↦ 2 * Y u ω * (A v ω - A u ω) +
          2 * Y u ω * (M v ω - M u ω)) P := h1.add h2
      have h123 : Integrable (fun ω ↦ (2 * Y u ω * (A v ω - A u ω) +
          2 * Y u ω * (M v ω - M u ω)) + (A v ω - A u ω) ^ 2) P := h12.add h3
      have h1234 : Integrable (fun ω ↦ ((2 * Y u ω * (A v ω - A u ω) +
          2 * Y u ω * (M v ω - M u ω)) + (A v ω - A u ω) ^ 2) +
          2 * (A v ω - A u ω) * (M v ω - M u ω)) P := h123.add h4
      rw [← integral_sub (hY_L2 v).integrable_sq (hY_L2 u).integrable_sq, halg,
        integral_add h1234 h5, integral_add h123 h4,
        integral_add h12 h3, integral_add h1 h2, hYM_zero, add_zero]
    have hsum := Finset.sum_congr rfl hstep
    rw [Finset.sum_range_sub (fun k ↦ ∫ ω, (Y (uniformGrid 0 t n k) ω) ^ 2 ∂P) (n + 1),
      uniformGrid_zero, uniformGrid_end zero_le,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hQ_eq n] at hsum
    exact hsum
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    let I₁ : ℝ := ∫ ω, (supMass X t ω) ^ 2 ∂P
    let B : ℝ := Cd ^ 2 * (t : ℝ) ^ 2 * I₁
    have hlim : Tendsto (fun n : ℕ ↦ B / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) hlim
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫ ω, (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ^ 2 ∂P ≤
        (Cd ^ 2 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2) * I₁ := by
      intro k hk
      have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have huv := uniformGrid_mono 0 t n (Nat.le_succ k)
      have hvt : uniformGrid 0 t n (k + 1) ≤ t := uniformGrid_le zero_le n hk_le
      have hvu : (uniformGrid 0 t n (k + 1) : ℝ) - (uniformGrid 0 t n k : ℝ) =
          (t : ℝ) / ((n : ℝ) + 1) := by
        have hsub := congrArg NNReal.toReal (uniformGrid_sub (a := (0 : ℝ≥0)) (b := t) n k)
        rw [NNReal.coe_sub huv, NNReal.coe_div, tsub_zero] at hsub
        simpa using hsub
      calc ∫ ω, (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ^ 2 ∂P
          ≤ ∫ ω, ((Cd ^ 2 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2) * (supMass X t ω) ^ 2) ∂P :=
            integral_mono ((hA_L2 _).sub (hA_L2 _)).integrable_sq
              ((hE.integrable_sq_supMass t).const_mul _) fun ω ↦ by
                have h1 := hA_sub_le huv hvt ω
                rw [hvu] at h1
                have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
                rw [sq_abs] at hsq
                linarith
        _ = (Cd ^ 2 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2) * I₁ := integral_const_mul _ _
    calc a n ≤ ∑ _ ∈ Finset.range (n + 1), ((Cd ^ 2 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2) * I₁) :=
          Finset.sum_le_sum hterm
      _ = B / ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [hcast]; dsimp [B]; field_simp [hne]
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hQ_nn : 0 ≤ ∫ ω, Q t ω ∂P := by
      rw [← hQ_eq 0]
      exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    refine tendsto_zero_of_abs_le_weighted (b := fun _ ↦ ∫ ω, Q t ω ∂P) (B := ∫ ω, Q t ω ∂P)
      ha_tendsto (fun _ ↦ ⟨hQ_nn, le_rfl⟩) fun ε hε n ↦ ?_
    rw [← hQ_eq n]
    dsimp only [c, a]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hA_sq : Integrable (fun ω ↦
        (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ^ 2) P :=
      ((hA_L2 _).sub (hA_L2 _)).integrable_sq
    have hM_sq : Integrable (fun ω ↦
        (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ^ 2) P :=
      ((hML2 _).1.sub (hML2 _).1).integrable_sq
    have hAM : Integrable (fun ω ↦
        2 * (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) *
          (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω)) P := by
      have h :=
        ((hA_L2 (uniformGrid 0 t n (k + 1))).sub (hA_L2 (uniformGrid 0 t n k))).integrable_mul
          ((hML2 (uniformGrid 0 t n (k + 1))).1.sub (hML2 (uniformGrid 0 t n k)).1)
      simpa only [Pi.mul_def, Pi.sub_apply, mul_assoc] using h.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hA_sq.const_mul _) (hM_sq.const_mul _)]
    calc |∫ ω, 2 * (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) *
            (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ∂P|
        ≤ ∫ ω, |2 * (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) *
            (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ε⁻¹ * (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω) ^ 2 +
            ε * (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω) ^ 2) ∂P :=
          integral_mono hAM.abs ((hA_sq.const_mul _).add (hM_sq.const_mul _)) fun ω ↦ by
            simpa only [mul_assoc] using abs_two_mul_le_weighted hε
              (A (uniformGrid 0 t n (k + 1)) ω - A (uniformGrid 0 t n k) ω)
              (M (uniformGrid 0 t n (k + 1)) ω - M (uniformGrid 0 t n k) ω)
  have hd_tendsto : Tendsto dsum atTop
      (𝓝 (∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) ∂P)) := by
    have heq : dsum = fun n ↦ ∑ k ∈ Finset.range (n + 1),
        ∫ ω, 2 * Y (uniformGrid 0 t n k) ω *
          (∫ r in Ioc (uniformGrid 0 t n k) (uniformGrid 0 t n (k + 1)), D r ω ∂nnvolume) ∂P := by
      ext n
      refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hA_sub_eq (uniformGrid_mono 0 t n (Nat.le_succ k)) ω]
    rw [heq]; exact tendsto_drift_sum_diag hE hφ t
  have hcomb : Tendsto (fun n ↦ dsum n + a n + c n + ∫ ω, Q t ω ∂P) atTop
      (𝓝 ((∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) ∂P) +
        0 + 0 + ∫ ω, Q t ω ∂P)) :=
    ((hd_tendsto.add ha_tendsto).add hc_tendsto).add tendsto_const_nhds
  have hfun : (fun n ↦ dsum n + a n + c n + ∫ ω, Q t ω ∂P) =
      fun _ ↦ ∫ ω, (Y t ω) ^ 2 ∂P - ∫ ω, (Y 0 ω) ^ 2 ∂P := by
    ext n; exact (htelescope n).symm
  have hconst_tendsto : Tendsto (fun _ : ℕ ↦ ∫ ω, (Y t ω) ^ 2 ∂P - ∫ ω, (Y 0 ω) ^ 2 ∂P) atTop
      (𝓝 ((∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) ∂P) +
        ∫ ω, Q t ω ∂P)) := by
    simpa only [hfun, add_zero] using hcomb
  have hdiff_eq : ∫ ω, (Y t ω) ^ 2 ∂P - ∫ ω, (Y 0 ω) ^ 2 ∂P =
      (∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) ∂P) + ∫ ω, Q t ω ∂P :=
    tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  have hsum_integrand :
      (∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) ∂P) + ∫ ω, Q t ω ∂P =
      ∫ ω, (∫ r in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ φ r ω ∂nnvolume) ∂P := by
    have hYD_P_int : Integrable
        (fun ω ↦ ∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) P := by
      have heq : (fun ω ↦ ∫ r in Ioc (0 : ℝ≥0) t, 2 * Y r ω * D r ω ∂nnvolume) =
          fun ω ↦ (∫ r in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ φ r ω ∂nnvolume) -
            Q t ω := by
        ext ω
        have h1 : IntegrableOn (fun r : ℝ≥0 ↦ 2 * Y r ω * D r ω) (Ioc (0 : ℝ≥0) t) nnvolume :=
          (((continuous_const.mul (hE.continuous_pairing_diag hφ.continuous_uncurry hφ.hbdd ω)).mul
            (hD_cont ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        have h2 : IntegrableOn (fun r : ℝ≥0 ↦ (∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
            ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))
            (Ioc (0 : ℝ≥0) t) nnvolume :=
          ((hE.continuousOn_quadVar_time hφ t ω).integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        have hpt : ∀ r : ℝ≥0, rawBilinearItoIntegrand g X φ φ r ω =
            2 * Y r ω * D r ω + ((∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
              ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω)) := by
          intro r
          rw [rawBilinearItoIntegrand]
          have hsq : ∫ x, φ (r : ℝ) x * φ (r : ℝ) x ∂(X r ω) =
              ∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω) := by simp only [sq]
          rw [hsq]; dsimp only [Y, D]; ring
        simp_rw [hpt]
        rw [integral_add h1 h2]; simp only [Q, timeQuadVar_def]; ring
      rw [heq]
      exact (hE.integrable_integral_bilinearItoIntegrand hφ hφ t).sub (hML2 t).2
    rw [← integral_add hYD_P_int (hML2 t).2]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have h1 : IntegrableOn (fun r : ℝ≥0 ↦ 2 * Y r ω * D r ω) (Ioc (0 : ℝ≥0) t) nnvolume :=
      (((continuous_const.mul (hE.continuous_pairing_diag hφ.continuous_uncurry hφ.hbdd ω)).mul
        (hD_cont ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun r : ℝ≥0 ↦ (∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω)) +
        ∫ x, (∫ y, g (x, y) * φ (r : ℝ) x * φ (r : ℝ) y ∂(X r ω)) ∂(X r ω))
        (Ioc (0 : ℝ≥0) t) nnvolume :=
      ((hE.continuousOn_quadVar_time hφ t ω).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    dsimp only
    rw [timeQuadVar_def, ← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [rawBilinearItoIntegrand]
    have hsq : ∫ x, φ (r : ℝ) x * φ (r : ℝ) x ∂(X r ω) =
        ∫ x, (φ (r : ℝ) x) ^ 2 ∂(X r ω) := by simp only [sq]
    rw [hsq]; dsimp only [Y, D]; ring
  dsimp only [Y] at hdiff_eq
  simp only [NNReal.coe_zero] at hdiff_eq
  linarith

/-- Polarization identity for `rawBilinearItoIntegrand` via symmetry of `g`. -/
private lemma rawBilinearItoIntegrand_polarize (hE : SuperprocessEnv ℱ P μ g X)
    {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ)
    (s : ℝ≥0) (ω : Ω) :
    4 * rawBilinearItoIntegrand g X φ ψ s ω =
      rawBilinearItoIntegrand g X (fun r x ↦ φ r x + ψ r x) (fun r x ↦ φ r x + ψ r x) s ω -
        rawBilinearItoIntegrand g X (fun r x ↦ φ r x - ψ r x) (fun r x ↦ φ r x - ψ r x) s ω := by
  have : IsFiniteMeasure (X s ω) := hE.hX_fin s ω
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
  rcases hφ.hdt with ⟨Ct, hCt⟩; rcases hψ.hdt with ⟨Dt, hDt⟩
  rcases hφ.hlap with ⟨CΔ, hCΔ⟩; rcases hψ.hlap with ⟨DΔ, hDΔ⟩
  have hmφ : Measurable (φ (s : ℝ)) := (hφ.contDiff_slice _).continuous.measurable
  have hmψ : Measurable (ψ (s : ℝ)) := (hψ.contDiff_slice _).continuous.measurable
  have hmLφ := (hφ.continuous_dt_add_lap_slice (s : ℝ)).measurable
  have hmLψ := (hψ.continuous_dt_add_lap_slice (s : ℝ)).measurable
  have hiφ : Integrable (φ (s : ℝ)) (X s ω) :=
    Integrable.of_bound hmφ.aestronglyMeasurable (max C₀ 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hC₀ _ x).trans (le_max_left _ _))
  have hiψ : Integrable (ψ (s : ℝ)) (X s ω) :=
    Integrable.of_bound hmψ.aestronglyMeasurable (max D₀ 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hD₀ _ x).trans (le_max_left _ _))
  have hiLφ : Integrable (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) (X s ω) :=
    Integrable.of_bound hmLφ.aestronglyMeasurable (max Ct 0 + max CΔ 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans
          (add_le_add ((hCt _ x).trans (le_max_left _ _)) ((hCΔ _ x).trans (le_max_left _ _))))
  have hiLψ : Integrable (fun x ↦ deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) (X s ω) :=
    Integrable.of_bound hmLψ.aestronglyMeasurable (max Dt 0 + max DΔ 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans
          (add_le_add ((hDt _ x).trans (le_max_left _ _)) ((hDΔ _ x).trans (le_max_left _ _))))
  have h1 : ∫ x, (φ (s : ℝ) x + ψ (s : ℝ) x) ∂(X s ω) =
      (∫ x, φ (s : ℝ) x ∂(X s ω)) + ∫ x, ψ (s : ℝ) x ∂(X s ω) := integral_add hiφ hiψ
  have h2 : ∫ x, (φ (s : ℝ) x - ψ (s : ℝ) x) ∂(X s ω) =
      (∫ x, φ (s : ℝ) x ∂(X s ω)) - ∫ x, ψ (s : ℝ) x ∂(X s ω) := integral_sub hiφ hiψ
  have h3 : ∫ x, (deriv (fun r ↦ φ r x + ψ r x) (s : ℝ) +
        Δ (fun z ↦ φ (s : ℝ) z + ψ (s : ℝ) z) x) ∂(X s ω) =
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) +
        ∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω) := by
    have heq : (fun x ↦ deriv (fun r ↦ φ r x + ψ r x) (s : ℝ) +
          Δ (fun z ↦ φ (s : ℝ) z + ψ (s : ℝ) z) x) =
        fun x ↦ (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) +
          (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) := by
      ext x; rw [hφ.deriv_add_time hψ, hφ.laplacian_add_slice hψ]; ring
    rw [heq, integral_add hiLφ hiLψ]
  have h4 : ∫ x, (deriv (fun r ↦ φ r x - ψ r x) (s : ℝ) +
        Δ (fun z ↦ φ (s : ℝ) z - ψ (s : ℝ) z) x) ∂(X s ω) =
      (∫ x, (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) ∂(X s ω)) -
        ∫ x, (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) ∂(X s ω) := by
    have heq : (fun x ↦ deriv (fun r ↦ φ r x - ψ r x) (s : ℝ) +
          Δ (fun z ↦ φ (s : ℝ) z - ψ (s : ℝ) z) x) =
        fun x ↦ (deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) -
          (deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) := by
      ext x; rw [hφ.deriv_sub_time hψ, hφ.laplacian_sub_slice hψ]; ring
    rw [heq, integral_sub hiLφ hiLψ]
  have hi_add_sq : Integrable (fun x ↦ (φ (s : ℝ) x + ψ (s : ℝ) x) *
      (φ (s : ℝ) x + ψ (s : ℝ) x)) (X s ω) :=
    Integrable.of_bound ((hmφ.add hmψ).mul (hmφ.add hmψ)).aestronglyMeasurable
      ((max C₀ 0 + max D₀ 0) * (max C₀ 0 + max D₀ 0)) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hb : |φ (s : ℝ) x + ψ (s : ℝ) x| ≤ max C₀ 0 + max D₀ 0 :=
          (abs_add_le _ _).trans (add_le_add ((hC₀ _ x).trans (le_max_left _ _))
            ((hD₀ _ x).trans (le_max_left _ _)))
        exact mul_le_mul hb hb (abs_nonneg _) (by positivity))
  have hi_sub_sq : Integrable (fun x ↦ (φ (s : ℝ) x - ψ (s : ℝ) x) *
      (φ (s : ℝ) x - ψ (s : ℝ) x)) (X s ω) :=
    Integrable.of_bound ((hmφ.sub hmψ).mul (hmφ.sub hmψ)).aestronglyMeasurable
      ((max C₀ 0 + max D₀ 0) * (max C₀ 0 + max D₀ 0)) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hb : |φ (s : ℝ) x - ψ (s : ℝ) x| ≤ max C₀ 0 + max D₀ 0 :=
          (abs_sub _ _).trans (add_le_add ((hC₀ _ x).trans (le_max_left _ _))
            ((hD₀ _ x).trans (le_max_left _ _)))
        exact mul_le_mul hb hb (abs_nonneg _) (by positivity))
  have h5 : (∫ x, (φ (s : ℝ) x + ψ (s : ℝ) x) * (φ (s : ℝ) x + ψ (s : ℝ) x) ∂(X s ω)) -
      (∫ x, (φ (s : ℝ) x - ψ (s : ℝ) x) * (φ (s : ℝ) x - ψ (s : ℝ) x) ∂(X s ω)) =
      4 * ∫ x, φ (s : ℝ) x * ψ (s : ℝ) x ∂(X s ω) := by
    rw [← integral_sub hi_add_sq hi_sub_sq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h6 : (∫ x, (∫ y, g (x, y) * (φ (s : ℝ) x + ψ (s : ℝ) x) *
        (φ (s : ℝ) y + ψ (s : ℝ) y) ∂(X s ω)) ∂(X s ω)) -
      (∫ x, (∫ y, g (x, y) * (φ (s : ℝ) x - ψ (s : ℝ) x) *
        (φ (s : ℝ) y - ψ (s : ℝ) y) ∂(X s ω)) ∂(X s ω)) =
      4 * ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(X s ω)) ∂(X s ω) := by
    have hprod_int : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ) (B₁ B₂ : ℝ),
        Measurable f₁ → Measurable f₂ → (∀ x, |f₁ x| ≤ B₁) → (∀ x, |f₂ x| ≤ B₂) →
        0 ≤ B₁ → 0 ≤ B₂ →
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          g p * f₁ p.1 * f₂ p.2) ((X s ω).prod (X s ω)) := by
      intro f₁ f₂ B₁ B₂ hf₁ hf₂ hB₁ hB₂ hB₁0 _
      refine Integrable.of_bound
        (((hE.hg_cont.measurable.mul (hf₁.comp measurable_fst)).mul
          (hf₂.comp measurable_snd)).aestronglyMeasurable) (max Cg 0 * B₁ * B₂)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul ((hCg p).trans (le_max_left _ _)) (hB₁ p.1) (abs_nonneg _)
            (le_max_right _ _)) (hB₂ p.2) (abs_nonneg _) (mul_nonneg (le_max_right _ _) hB₁0))
    have hp1 := hprod_int (fun x ↦ φ (s : ℝ) x + ψ (s : ℝ) x) (fun x ↦ φ (s : ℝ) x + ψ (s : ℝ) x)
      (max C₀ 0 + max D₀ 0) (max C₀ 0 + max D₀ 0) (hmφ.add hmψ) (hmφ.add hmψ)
      (fun x ↦ (abs_add_le _ _).trans (add_le_add ((hC₀ _ x).trans (le_max_left _ _))
        ((hD₀ _ x).trans (le_max_left _ _))))
      (fun x ↦ (abs_add_le _ _).trans (add_le_add ((hC₀ _ x).trans (le_max_left _ _))
        ((hD₀ _ x).trans (le_max_left _ _)))) (by positivity) (by positivity)
    have hp2 := hprod_int (fun x ↦ φ (s : ℝ) x - ψ (s : ℝ) x) (fun x ↦ φ (s : ℝ) x - ψ (s : ℝ) x)
      (max C₀ 0 + max D₀ 0) (max C₀ 0 + max D₀ 0) (hmφ.sub hmψ) (hmφ.sub hmψ)
      (fun x ↦ (abs_sub _ _).trans (add_le_add ((hC₀ _ x).trans (le_max_left _ _))
        ((hD₀ _ x).trans (le_max_left _ _))))
      (fun x ↦ (abs_sub _ _).trans (add_le_add ((hC₀ _ x).trans (le_max_left _ _))
        ((hD₀ _ x).trans (le_max_left _ _)))) (by positivity) (by positivity)
    have hp3 := hprod_int (φ (s : ℝ)) (ψ (s : ℝ)) (max C₀ 0) (max D₀ 0) hmφ hmψ
      (fun x ↦ (hC₀ _ x).trans (le_max_left _ _)) (fun x ↦ (hD₀ _ x).trans (le_max_left _ _))
      (le_max_right _ _) (le_max_right _ _)
    have hp4 := hprod_int (ψ (s : ℝ)) (φ (s : ℝ)) (max D₀ 0) (max C₀ 0) hmψ hmφ
      (fun x ↦ (hD₀ _ x).trans (le_max_left _ _)) (fun x ↦ (hC₀ _ x).trans (le_max_left _ _))
      (le_max_right _ _) (le_max_right _ _)
    have hsymm := double_integral_symm (ν := X s ω) hE.hg_cont hE.hg_bdd hE.hg_symm
      hmφ ⟨C₀, fun x ↦ hC₀ _ x⟩ hmψ ⟨D₀, fun x ↦ hD₀ _ x⟩
    rw [← integral_prod _ hp1, ← integral_prod _ hp2, ← integral_sub hp1 hp2]
    have hlin : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          g p * (φ (s : ℝ) p.1 + ψ (s : ℝ) p.1) * (φ (s : ℝ) p.2 + ψ (s : ℝ) p.2) -
          g p * (φ (s : ℝ) p.1 - ψ (s : ℝ) p.1) * (φ (s : ℝ) p.2 - ψ (s : ℝ) p.2)) =
        fun p ↦ 2 * (g p * φ (s : ℝ) p.1 * ψ (s : ℝ) p.2) +
          2 * (g p * ψ (s : ℝ) p.1 * φ (s : ℝ) p.2) := by
      ext p; ring
    rw [hlin, integral_add (hp3.const_mul 2) (hp4.const_mul 2),
      integral_const_mul, integral_const_mul, integral_prod _ hp3, integral_prod _ hp4, ← hsymm]
    ring
  rw [rawBilinearItoIntegrand, rawBilinearItoIntegrand, rawBilinearItoIntegrand, h1, h2, h3, h4]
  linarith

/-- **Part 3 of Perkins–Walsh Calculus**: bilinear semimartingale Itô product expectation identity
for every pair of space-time $C^{1,2}_b$ test functions. -/
theorem bilinearItoProduct_of_superprocessEnv (hE : SuperprocessEnv ℱ P μ g X)
    {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : SpaceTimeC12 φ) (hψ : SpaceTimeC12 ψ)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ (∫ x, φ (t : ℝ) x ∂(X t ω)) * (∫ x, ψ (t : ℝ) x ∂(X t ω))) P ∧
      Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume) P ∧
      ∫ ω, (∫ x, φ (t : ℝ) x ∂(X t ω)) * (∫ x, ψ (t : ℝ) x ∂(X t ω)) ∂P =
        ∫ ω, (∫ x, φ 0 x ∂(X 0 ω)) * (∫ x, ψ 0 x ∂(X 0 ω)) ∂P +
          ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume) ∂P := by
  refine ⟨hE.integrable_pairing_mul hφ hψ t,
    hE.integrable_integral_bilinearItoIntegrand hφ hψ t, ?_⟩
  have hadd := hE.diagonal_itoProduct (hφ.add hψ) t
  have hsub := hE.diagonal_itoProduct (hφ.sub hψ) t
  have hpol_pair : ∀ r : ℝ≥0,
      4 * ∫ ω, (∫ x, φ (r : ℝ) x ∂(X r ω)) * (∫ x, ψ (r : ℝ) x ∂(X r ω)) ∂P =
        ∫ ω, (∫ x, (φ (r : ℝ) x + ψ (r : ℝ) x) ∂(X r ω)) ^ 2 ∂P -
          ∫ ω, (∫ x, (φ (r : ℝ) x - ψ (r : ℝ) x) ∂(X r ω)) ^ 2 ∂P := by
    intro r
    have h1 := hE.integrable_pairing_mul (hφ.add hψ) (hφ.add hψ) r
    have h2 := hE.integrable_pairing_mul (hφ.sub hψ) (hφ.sub hψ) r
    simp only [← sq] at h1 h2
    rw [← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
    rcases hφ.hbdd with ⟨C₀, hC₀⟩; rcases hψ.hbdd with ⟨D₀, hD₀⟩
    have hiφ : Integrable (φ (r : ℝ)) (X r ω) :=
      Integrable.of_bound (hφ.contDiff_slice _).continuous.measurable.aestronglyMeasurable
        (max C₀ 0) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hC₀ _ x).trans (le_max_left _ _))
    have hiψ : Integrable (ψ (r : ℝ)) (X r ω) :=
      Integrable.of_bound (hψ.contDiff_slice _).continuous.measurable.aestronglyMeasurable
        (max D₀ 0) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hD₀ _ x).trans (le_max_left _ _))
    dsimp only
    rw [integral_add hiφ hiψ, integral_sub hiφ hiψ]; ring
  have hpol_int :
      4 * ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X φ ψ s ω ∂nnvolume) ∂P =
        ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X
            (fun r x ↦ φ r x + ψ r x) (fun r x ↦ φ r x + ψ r x) s ω ∂nnvolume) ∂P -
          ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, rawBilinearItoIntegrand g X
            (fun r x ↦ φ r x - ψ r x) (fun r x ↦ φ r x - ψ r x) s ω ∂nnvolume) ∂P := by
    rw [← integral_sub
        (hE.integrable_integral_bilinearItoIntegrand (hφ.add hψ) (hφ.add hψ) t)
        (hE.integrable_integral_bilinearItoIntegrand (hφ.sub hψ) (hφ.sub hψ) t),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hi1 : IntegrableOn (fun s ↦ rawBilinearItoIntegrand g X
        (fun r x ↦ φ r x + ψ r x) (fun r x ↦ φ r x + ψ r x) s ω) (Ioc (0 : ℝ≥0) t) nnvolume :=
      ((hE.continuousOn_bilinearItoIntegrand (hφ.add hψ) (hφ.add hψ) t ω).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s ↦ rawBilinearItoIntegrand g X
        (fun r x ↦ φ r x - ψ r x) (fun r x ↦ φ r x - ψ r x) s ω) (Ioc (0 : ℝ≥0) t) nnvolume :=
      ((hE.continuousOn_bilinearItoIntegrand (hφ.sub hψ) (hφ.sub hψ) t ω).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    dsimp only
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      rawBilinearItoIntegrand_polarize hE hφ hψ s ω
  have hpt := hpol_pair t
  have hp0 := hpol_pair 0
  simp only [NNReal.coe_zero] at hp0
  linarith

end BilinearProof

end ProbabilityTheory
