module

public import PaperLib.Probability.ParabolicSPDE.PathSpaceLimit
public import PaperLib.Probability.ParabolicSPDE.SuperprocessCalculus

/-!
# Continuous Integral Functionals, Past Cylinders, and Piecewise-Linear Bounds

This module defines continuous horizon-slice integral functionals (`sliceIntegral`,
`sliceSqIntegral`), approximate martingale and quadratic-variation observables (`pathApproxMart`,
`pathApproxQV`), and bounded continuous past-cylinder functionals (`PastCylinder`) on
`PathSpace d`, together with elementary Cauchy–Schwarz and piecewise-linear Riemann-sum bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology Laplacian TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Horizon-Slice Integrals and Past Cylinder Functionals -/

section SliceFunctionals

/-- Clamp a real time `u` into the compact horizon interval `[0, T + 1]`. -/
def clampIcc (T : ℕ) (u : ℝ) : Set.Icc (0 : ℝ) ((T : ℝ) + 1) :=
  ⟨max 0 (min ((T : ℝ) + 1) u), le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩

@[simp]
lemma clampIcc_val (T : ℕ) (u : ℝ) :
    (clampIcc T u).1 = max 0 (min ((T : ℝ) + 1) u) := rfl

lemma clampIcc_of_mem {T : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1)) :
    clampIcc T u = ⟨u, hu⟩ := by
  ext
  simp [clampIcc, min_eq_right hu.2, max_eq_right hu.1]

lemma continuous_clampIcc (T : ℕ) : Continuous (clampIcc T) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Time integral of a continuous slice `γ ∈ C([0, T + 1], ℝ)` over `[a, b]`. -/
noncomputable def sliceIntegral (T : ℕ) (a b : ℝ)
    (γ : C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ)) : ℝ :=
  ∫ u in a..b, γ (clampIcc T u)

/-- Time integral of the square of a continuous slice `γ ∈ C([0, T + 1], ℝ)` over `[a, b]`. -/
noncomputable def sliceSqIntegral (T : ℕ) (a b : ℝ)
    (γ : C(Set.Icc (0 : ℝ) ((T : ℝ) + 1), ℝ)) : ℝ :=
  ∫ u in a..b, (γ (clampIcc T u)) ^ 2

lemma continuous_sliceIntegral (T : ℕ) (a b : ℝ) : Continuous (sliceIntegral T a b) := by
  rw [Metric.continuous_iff]
  intro γ₀ ε hε
  refine ⟨ε / (|b - a| + 1), div_pos hε (by positivity), fun γ hγ ↦ ?_⟩
  rw [Real.dist_eq, sliceIntegral, sliceIntegral]
  have hc1 : Continuous (fun u : ℝ ↦ γ (clampIcc T u)) := γ.continuous.comp (continuous_clampIcc T)
  have hc2 : Continuous (fun u : ℝ ↦ γ₀ (clampIcc T u)) :=
    γ₀.continuous.comp (continuous_clampIcc T)
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
  have hbd : ∀ u : ℝ, ‖γ (clampIcc T u) - γ₀ (clampIcc T u)‖ ≤ ‖γ - γ₀‖ := fun u ↦ by
    simpa [ContinuousMap.coe_sub] using ContinuousMap.norm_coe_le_norm (γ - γ₀) (clampIcc T u)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ‖γ - γ₀‖) (fun u _ ↦ hbd u)
  rw [Real.norm_eq_abs] at hle
  have hdist : ‖γ - γ₀‖ < ε / (|b - a| + 1) := by simpa [dist_eq_norm] using hγ
  have hmul : ‖γ - γ₀‖ * |b - a| ≤ ‖γ - γ₀‖ * (|b - a| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hlt : ‖γ - γ₀‖ * (|b - a| + 1) < ε := (lt_div_iff₀ (by positivity)).mp hdist
  linarith

lemma continuous_sliceSqIntegral (T : ℕ) (a b : ℝ) : Continuous (sliceSqIntegral T a b) := by
  rw [Metric.continuous_iff]
  intro γ₀ ε hε
  set M := (|b - a| + 1) * (2 * ‖γ₀‖ + 2)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun γ hγ ↦ ?_⟩
  have hγ1 : ‖γ - γ₀‖ < 1 := by
    have := lt_of_lt_of_le hγ (min_le_left _ _); rwa [dist_eq_norm] at this
  have hγ2 : ‖γ - γ₀‖ < ε / M := by
    have := lt_of_lt_of_le hγ (min_le_right _ _); rwa [dist_eq_norm] at this
  have hγ_norm : ‖γ‖ ≤ ‖γ₀‖ + 1 := by
    have := norm_sub_norm_le γ γ₀; linarith
  rw [Real.dist_eq, sliceSqIntegral, sliceSqIntegral]
  have hc1 : Continuous (fun u : ℝ ↦ (γ (clampIcc T u)) ^ 2) :=
    (γ.continuous.comp (continuous_clampIcc T)).pow 2
  have hc2 : Continuous (fun u : ℝ ↦ (γ₀ (clampIcc T u)) ^ 2) :=
    (γ₀.continuous.comp (continuous_clampIcc T)).pow 2
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
  have hbd : ∀ u : ℝ, ‖(γ (clampIcc T u)) ^ 2 - (γ₀ (clampIcc T u)) ^ 2‖ ≤
      (2 * ‖γ₀‖ + 1) * ‖γ - γ₀‖ := fun u ↦ by
    rw [Real.norm_eq_abs, show (γ (clampIcc T u)) ^ 2 - (γ₀ (clampIcc T u)) ^ 2 =
      (γ (clampIcc T u) + γ₀ (clampIcc T u)) * (γ (clampIcc T u) - γ₀ (clampIcc T u)) by ring,
      abs_mul]
    have h1 : |γ (clampIcc T u)| ≤ ‖γ‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm γ (clampIcc T u)
    have h2 : |γ₀ (clampIcc T u)| ≤ ‖γ₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm γ₀ (clampIcc T u)
    have h3 : |γ (clampIcc T u) - γ₀ (clampIcc T u)| ≤ ‖γ - γ₀‖ := by
      simpa [Real.norm_eq_abs, ContinuousMap.coe_sub] using
        ContinuousMap.norm_coe_le_norm (γ - γ₀) (clampIcc T u)
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) h3 (abs_nonneg _) (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := (2 * ‖γ₀‖ + 1) * ‖γ - γ₀‖) (fun u _ ↦ hbd u)
  rw [Real.norm_eq_abs] at hle
  have hlt : ‖γ - γ₀‖ * M < ε := (lt_div_iff₀ hM).mp hγ2
  have hle2 : (2 * ‖γ₀‖ + 1) * ‖γ - γ₀‖ * |b - a| ≤ ‖γ - γ₀‖ * M := by
    have hnn1 : 0 ≤ ‖γ - γ₀‖ := norm_nonneg _
    have hnn2 : 0 ≤ |b - a| := abs_nonneg _
    have hnn3 : 0 ≤ ‖γ₀‖ := norm_nonneg _
    dsimp only [M]
    nlinarith
  linarith

lemma sliceIntegral_chainPathSlice {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (T : ℝ) + 1) (ω : ChainΩ d n) :
    sliceIntegral T a b (chainPathSlice d n μ C_g h f T ω) =
      ∫ u in a..b, chainInterp d n μ C_g h f u ω := by
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hab] at hu
  have hmem : u ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
  simp [chainPathSlice_apply, clampIcc_of_mem hmem]

lemma sliceSqIntegral_chainPathSlice {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (T : ℝ) + 1) (ω : ChainΩ d n) :
    sliceSqIntegral T a b (chainPathSlice d n μ C_g h f T ω) =
      ∫ u in a..b, (chainInterp d n μ C_g h f u ω) ^ 2 := by
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hab] at hu
  have hmem : u ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
  simp [chainPathSlice_apply, clampIcc_of_mem hmem]

/-- Approximate martingale functional on `PathSpace d` for test code `c_f` and Laplacian code `c_Δ`.
-/
noncomputable def pathApproxMart {d : ℕ} (c_f c_Δ : TestFnCode d) (t : ℝ≥0)
    (ω : PathSpace d) : ℝ :=
  evalTest c_f t ω - evalTest c_f 0 ω -
    sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ) (ω (c_Δ, Nat.floor (t : ℝ)))

/-- Approximate quadratic-variation functional on `PathSpace d` for square code `c_sq` and finitely
many mode-product codes `c_m : Fin N → TestFnCode d`. -/
noncomputable def pathApproxQV {d : ℕ} (c_sq : TestFnCode d) {N : ℕ}
    (c_m : Fin N → TestFnCode d) (t : ℝ≥0) (ω : PathSpace d) : ℝ :=
  sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ) (ω (c_sq, Nat.floor (t : ℝ))) +
    ∑ m : Fin N, sliceSqIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ) (ω (c_m m, Nat.floor (t : ℝ)))

lemma continuous_pathApproxMart {d : ℕ} (c_f c_Δ : TestFnCode d) (t : ℝ≥0) :
    Continuous (pathApproxMart c_f c_Δ t) :=
  ((continuous_evalTest c_f t).sub (continuous_evalTest c_f 0)).sub
    ((continuous_sliceIntegral _ 0 (t : ℝ)).comp (continuous_apply (c_Δ, Nat.floor (t : ℝ))))

lemma continuous_pathApproxQV {d : ℕ} (c_sq : TestFnCode d) {N : ℕ}
    (c_m : Fin N → TestFnCode d) (t : ℝ≥0) :
    Continuous (pathApproxQV c_sq c_m t) := by
  have hsum : Continuous (fun ω : PathSpace d ↦
      ∑ m : Fin N,
        sliceSqIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ) (ω (c_m m, Nat.floor (t : ℝ)))) := by
    have hgen : ∀ s : Finset (Fin N), Continuous (fun ω : PathSpace d ↦
        ∑ m ∈ s,
          sliceSqIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ) (ω (c_m m, Nat.floor (t : ℝ)))) := by
      intro s
      refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_sliceSqIntegral _ 0 (t : ℝ)).comp
        (continuous_apply (c_m a, Nat.floor (t : ℝ)))).add ih
    exact hgen Finset.univ
  exact ((continuous_sliceIntegral _ 0 (t : ℝ)).comp
    (continuous_apply (c_sq, Nat.floor (t : ℝ)))).add hsum

lemma pathApproxMart_chainToPath {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (c_f c_Δ : TestFnCode d)
    (t : ℝ≥0) (ω : ChainΩ d n) :
    pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) =
      chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω -
        chainPair d n μ C_g h (testFnEval c_f) 0 ω -
        ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω := by
  unfold pathApproxMart
  rw [evalTest_chainToPath, evalTest_chainToPath, NNReal.coe_zero, chainInterp_zero,
    chainToPath_apply]
  dsimp only
  rw [sliceIntegral_chainPathSlice le_rfl (NNReal.coe_nonneg t) (Nat.lt_floor_add_one (t : ℝ)).le]

lemma pathApproxQV_chainToPath {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (c_sq : TestFnCode d)
    {N : ℕ} (c_m : Fin N → TestFnCode d) (t : ℝ≥0) (ω : ChainΩ d n) :
    pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω) =
      (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) +
        ∑ m : Fin N, ∫ u in (0 : ℝ)..(t : ℝ),
          (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2 := by
  unfold pathApproxQV
  rw [chainToPath_apply]
  dsimp only
  rw [sliceIntegral_chainPathSlice le_rfl (NNReal.coe_nonneg t) (Nat.lt_floor_add_one (t : ℝ)).le]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [chainToPath_apply]
  dsimp only
  rw [sliceSqIntegral_chainPathSlice le_rfl (NNReal.coe_nonneg t)
    (Nat.lt_floor_add_one (t : ℝ)).le]

/-- Almost-sure identification of `pathApproxMart` with a `nnvolume` time integral on `PathSpace d`.
-/
theorem ae_pathApproxMart_eq_nnvolume {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) (c_f c_Δ : TestFnCode d) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, pathApproxMart c_f c_Δ t ω =
      evalTest c_f t ω - evalTest c_f 0 ω -
        ∫ u in Set.Ioc (0 : ℝ≥0) t, evalTest c_Δ u ω ∂nnvolume := by
  filter_upwards [ae_evalTest_eq_slice hlim] with ω hslice
  unfold pathApproxMart
  congr 1
  set T := Nat.floor (t : ℝ)
  have htT : (t : ℝ) ≤ (T : ℝ) + 1 := (Nat.lt_floor_add_one (t : ℝ)).le
  have hfun : ∀ u ∈ Set.Ioc (0 : ℝ≥0) t,
      evalTest c_Δ u ω = ω (c_Δ, T) (clampIcc T (u : ℝ)) := fun u hu ↦ by
    have huT : (u : ℝ) ≤ (T : ℝ) + 1 := le_trans (NNReal.coe_le_coe.mpr hu.2) htT
    rw [hslice c_Δ T u huT, clampIcc_of_mem ⟨NNReal.coe_nonneg u, huT⟩]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun,
    setIntegral_Ioc_nnvolume_eq_intervalIntegral (show (0 : ℝ≥0) ≤ t from bot_le)
      (fun r ↦ ω (c_Δ, T) (clampIcc T r))]
  rfl

/-- Almost-sure identification of `pathApproxQV` with `nnvolume` time integrals on `PathSpace d`.
-/
theorem ae_pathApproxQV_eq_nnvolume {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) (c_sq : TestFnCode d) {N : ℕ}
    (c_m : Fin N → TestFnCode d) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, pathApproxQV c_sq c_m t ω =
      (∫ u in Set.Ioc (0 : ℝ≥0) t, evalTest c_sq u ω ∂nnvolume) +
        ∑ m : Fin N, ∫ u in Set.Ioc (0 : ℝ≥0) t, (evalTest (c_m m) u ω) ^ 2 ∂nnvolume := by
  filter_upwards [ae_evalTest_eq_slice hlim] with ω hslice
  unfold pathApproxQV
  set T := Nat.floor (t : ℝ)
  have htT : (t : ℝ) ≤ (T : ℝ) + 1 := (Nat.lt_floor_add_one (t : ℝ)).le
  have h1 : sliceIntegral T 0 (t : ℝ) (ω (c_sq, T)) =
      ∫ u in Set.Ioc (0 : ℝ≥0) t, evalTest c_sq u ω ∂nnvolume := by
    have hfun : ∀ u ∈ Set.Ioc (0 : ℝ≥0) t,
        evalTest c_sq u ω = ω (c_sq, T) (clampIcc T (u : ℝ)) := fun u hu ↦ by
      have huT : (u : ℝ) ≤ (T : ℝ) + 1 := le_trans (NNReal.coe_le_coe.mpr hu.2) htT
      rw [hslice c_sq T u huT, clampIcc_of_mem ⟨NNReal.coe_nonneg u, huT⟩]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral (show (0 : ℝ≥0) ≤ t from bot_le)
        (fun r ↦ ω (c_sq, T) (clampIcc T r))]
    rfl
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfun : ∀ u ∈ Set.Ioc (0 : ℝ≥0) t,
      (evalTest (c_m m) u ω) ^ 2 = (ω (c_m m, T) (clampIcc T (u : ℝ))) ^ 2 := fun u hu ↦ by
    have huT : (u : ℝ) ≤ (T : ℝ) + 1 := le_trans (NNReal.coe_le_coe.mpr hu.2) htT
    rw [hslice (c_m m) T u huT, clampIcc_of_mem ⟨NNReal.coe_nonneg u, huT⟩]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun,
    setIntegral_Ioc_nnvolume_eq_intervalIntegral (show (0 : ℝ≥0) ≤ t from bot_le)
      (fun r ↦ (ω (c_m m, T) (clampIcc T r)) ^ 2)]
  rfl

/-- Bounded continuous finite-dimensional cylinder functional depending only on times `≤ s`. -/
structure PastCylinder (d : ℕ) (s : ℝ≥0) where
  /-- Number of coordinate evaluations. -/
  m : ℕ
  /-- Test-function codes evaluated by the cylinder. -/
  codes : Fin m → TestFnCode d
  /-- Evaluation times, all bounded by `s`. -/
  times : Fin m → ℝ≥0
  /-- Witness that every evaluation time is at most `s`. -/
  htimes : ∀ i, times i ≤ s
  /-- Bounded continuous outer function applied to the finite coordinate vector. -/
  ψ : BoundedContinuousFunction (Fin m → ℝ) ℝ

/-- Evaluation of a past cylinder functional on `ω : PathSpace d`. -/
noncomputable def PastCylinder.eval {d : ℕ} {s : ℝ≥0} (Φ : PastCylinder d s)
    (ω : PathSpace d) : ℝ :=
  Φ.ψ (fun i ↦ evalTest (Φ.codes i) (Φ.times i) ω)

@[simp]
lemma PastCylinder.eval_apply {d : ℕ} {s : ℝ≥0} (Φ : PastCylinder d s) (ω : PathSpace d) :
    Φ.eval ω = Φ.ψ (fun i ↦ evalTest (Φ.codes i) (Φ.times i) ω) := rfl

lemma PastCylinder.continuous {d : ℕ} {s : ℝ≥0} (Φ : PastCylinder d s) :
    Continuous Φ.eval :=
  Φ.ψ.continuous.comp (continuous_pi fun i ↦ continuous_evalTest (Φ.codes i) (Φ.times i))

lemma PastCylinder.abs_le {d : ℕ} {s : ℝ≥0} (Φ : PastCylinder d s) (ω : PathSpace d) :
    |Φ.eval ω| ≤ ‖Φ.ψ‖ := by
  simpa [Real.norm_eq_abs] using Φ.ψ.norm_coe_le_norm (fun i ↦ evalTest (Φ.codes i) (Φ.times i) ω)

lemma PastCylinder.depends_on_past {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) {s : ℝ≥0} (Φ : PastCylinder d s)
    {k : ℕ} (hk : (s : ℝ) ≤ (k : ℝ) * timeStep d n C_g)
    {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < k, ω₁ i = ω₂ i) :
    Φ.eval (chainToPath d n μ C_g h ω₁) = Φ.eval (chainToPath d n μ C_g h ω₂) := by
  simp only [PastCylinder.eval_apply, evalTest_chainToPath]
  congr 1
  ext i
  exact chainInterp_depends_on_past d n μ C_g h (testFnEval (Φ.codes i))
    (le_trans (NNReal.coe_le_coe.mpr (Φ.htimes i)) hk) heq

end SliceFunctionals


/-! ### 2. Elementary Cauchy–Schwarz, Riemann-Sum, and Uniform Moment Bounds -/

section DiscreteRiemannBounds

lemma abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f ν) (hg_m : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) ν) (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) ν) :
    Integrable (fun ω ↦ f ω * g ω) ν ∧
      |∫ ω, f ω * g ω ∂ν| ≤
        Real.sqrt (∫ ω, (f ω) ^ 2 ∂ν) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂ν) := by
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) ν := by
    refine (hf2.add hg2).mono' (hf_m.mul hg_m) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |f ω * g ω| ≤ (f ω) ^ 2 + (g ω) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    exact h1
  refine ⟨hfg_int, ?_⟩
  set I := ∫ ω, |f ω * g ω| ∂ν
  set A := ∫ ω, (f ω) ^ 2 ∂ν
  set B := ∫ ω, (g ω) ^ 2 ∂ν
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * I + c ^ 2 * B := fun c ↦ by
    have h0 : 0 ≤ ∫ ω, (|f ω| - c * |g ω|) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (|f ω| - c * |g ω|) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 - (2 * c) * |f ω * g ω|) + (c ^ 2) * (g ω) ^ 2 := by
      ext ω
      rw [abs_mul]
      nlinarith [sq_abs (f ω), sq_abs (g ω)]
    have h12 : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * c) * |f ω * g ω|) ν :=
      hf2.sub (hfg_int.abs.const_mul (2 * c))
    rw [hexp, integral_add h12 (hg2.const_mul (c ^ 2)),
      integral_sub hf2 (hfg_int.abs.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hI_le : I ≤ Real.sqrt A * Real.sqrt B := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · have hI0 : I = 0 := by
        by_contra hne
        have hIpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
        have hq := hquad (A / I + 1)
        rw [← hB0, mul_zero, add_zero] at hq
        have hmul : (A / I + 1) * I = A + I := by
          rw [add_mul, div_mul_cancel₀ _ hIpos.ne', one_mul]
        nlinarith
      rw [hI0]
      positivity
    · have hq := hquad (I / B)
      have hsq : I ^ 2 ≤ A * B := by
        have h1 : (I / B) ^ 2 * B = I ^ 2 / B := by field_simp [hBpos.ne']
        have h2 : 2 * (I / B) * I = 2 * (I ^ 2 / B) := by ring
        rw [h1, h2] at hq
        have h3 : I ^ 2 / B ≤ A := by linarith
        exact (div_le_iff₀ hBpos).mp h3
      rw [← Real.sqrt_mul hA_nn]
      exact Real.le_sqrt_of_sq_le hsq
  exact abs_integral_le_integral_abs.trans hI_le

lemma integral_abs_le_sqrt_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf_m : AEStronglyMeasurable f ν)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) ν) :
    ∫ ω, |f ω| ∂ν ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂ν) := by
  have habs_m : AEStronglyMeasurable (fun ω ↦ |f ω|) ν :=
    continuous_abs.comp_aestronglyMeasurable hf_m
  have hcs := (abs_integral_mul_le_sqrt (g := fun _ ↦ (1 : ℝ)) habs_m aestronglyMeasurable_const
    (by simpa only [sq_abs] using hf2)
    (by simpa only [one_pow] using integrable_const (1 : ℝ))).2
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one,
    sq_abs] at hcs
  rwa [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hcs

lemma integral_sq_le_sqrt_pow_four {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf_m : AEStronglyMeasurable f ν)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) ν) :
    ∫ ω, (f ω) ^ 2 ∂ν ≤ Real.sqrt (∫ ω, (f ω) ^ 4 ∂ν) := by
  have hsq_m : AEStronglyMeasurable (fun ω ↦ (f ω) ^ 2) ν :=
    (continuous_pow 2).comp_aestronglyMeasurable hf_m
  have h := integral_abs_le_sqrt_sq hsq_m
    (by simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using hf4)
  simpa only [show ∀ ω : α, |(f ω) ^ 2| = (f ω) ^ 2 from fun ω ↦ abs_of_nonneg (sq_nonneg _),
    show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using h

lemma finset_sum_mul_sq_le {ι : Type*} (s : Finset ι) {δ : ℝ} (_hδ : 0 ≤ δ) (x : ι → ℝ) :
    (∑ j ∈ s, δ * x j) ^ 2 ≤ (s.card : ℝ) * δ * ∑ j ∈ s, δ * (x j) ^ 2 := by
  rw [← Finset.mul_sum, mul_pow, ← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  calc δ ^ 2 * (∑ j ∈ s, x j) ^ 2
      ≤ δ ^ 2 * ((s.card : ℝ) * ∑ j ∈ s, (x j) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
    _ = (s.card : ℝ) * δ * (δ * ∑ j ∈ s, (x j) ^ 2) := by ring

lemma finset_sum_mul_pow_four_le {ι : Type*} (s : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : ι → ℝ) :
    (∑ j ∈ s, δ * x j) ^ 4 ≤ ((s.card : ℝ) * δ) ^ 3 * ∑ j ∈ s, δ * (x j) ^ 4 := by
  have h1 := finset_sum_mul_sq_le s hδ x
  have h2 := finset_sum_mul_sq_le s hδ (fun j ↦ (x j) ^ 2)
  have hpow : ∀ y : ℝ, y ^ 4 = (y ^ 2) ^ 2 := fun _ ↦ by ring
  rw [hpow]
  calc ((∑ j ∈ s, δ * x j) ^ 2) ^ 2
      ≤ ((s.card : ℝ) * δ * ∑ j ∈ s, δ * (x j) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = ((s.card : ℝ) * δ) ^ 2 * (∑ j ∈ s, δ * (x j) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * δ) ^ 2 * ((s.card : ℝ) * δ * ∑ j ∈ s, δ * ((x j) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = ((s.card : ℝ) * δ) ^ 3 * ∑ j ∈ s, δ * (x j) ^ 4 := by
        simp_rw [← hpow]; ring

lemma abs_piecewiseLinear_div_sub_left (a : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ)
    {u : ℝ} (hu1 : (j : ℝ) * δ ≤ u) (hu2 : u ≤ ((j + 1 : ℕ) : ℝ) * δ) :
    |piecewiseLinear a (u / δ) - a j| ≤ |a (j + 1) - a j| := by
  have h1 : (j : ℝ) ≤ u / δ := (le_div_iff₀ hδ).mpr hu1
  have h2 : u / δ ≤ (j : ℝ) + 1 := (div_le_iff₀ hδ).mpr (by push_cast at hu2; exact hu2)
  rw [piecewiseLinear_eq_on_Icc a j h1 h2,
    show (1 - (u / δ - (j : ℝ))) * a j + (u / δ - (j : ℝ)) * a (j + 1) - a j =
      (u / δ - (j : ℝ)) * (a (j + 1) - a j) by ring, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

lemma abs_piecewiseLinear_div_le_add (a : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ)
    {u : ℝ} (hu1 : (j : ℝ) * δ ≤ u) (hu2 : u ≤ ((j + 1 : ℕ) : ℝ) * δ) :
    |piecewiseLinear a (u / δ)| ≤ |a j| + |a (j + 1)| := by
  have h1 : (j : ℝ) ≤ u / δ := (le_div_iff₀ hδ).mpr hu1
  have h2 : u / δ ≤ (j : ℝ) + 1 := (div_le_iff₀ hδ).mpr (by push_cast at hu2; exact hu2)
  rw [piecewiseLinear_eq_on_Icc a j h1 h2]
  have hθ0 : 0 ≤ u / δ - (j : ℝ) := by linarith
  have hθ1 : 0 ≤ 1 - (u / δ - (j : ℝ)) := by linarith
  calc |(1 - (u / δ - (j : ℝ))) * a j + (u / δ - (j : ℝ)) * a (j + 1)|
      ≤ |(1 - (u / δ - (j : ℝ))) * a j| + |(u / δ - (j : ℝ)) * a (j + 1)| := abs_add_le _ _
    _ = (1 - (u / δ - (j : ℝ))) * |a j| + (u / δ - (j : ℝ)) * |a (j + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
    _ ≤ 1 * |a j| + 1 * |a (j + 1)| :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ = |a j| + |a (j + 1)| := by ring

lemma piecewiseLinear_div_sq_le_add_sq (a : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ)
    {u : ℝ} (hu1 : (j : ℝ) * δ ≤ u) (hu2 : u ≤ ((j + 1 : ℕ) : ℝ) * δ) :
    (piecewiseLinear a (u / δ)) ^ 2 ≤ (a j) ^ 2 + (a (j + 1)) ^ 2 := by
  have h1 : (j : ℝ) ≤ u / δ := (le_div_iff₀ hδ).mpr hu1
  have h2 : u / δ ≤ (j : ℝ) + 1 := (div_le_iff₀ hδ).mpr (by push_cast at hu2; exact hu2)
  rw [piecewiseLinear_eq_on_Icc a j h1 h2]
  set θ := u / δ - (j : ℝ)
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : 0 ≤ 1 - θ := by linarith
  have hconv : ((1 - θ) * a j + θ * a (j + 1)) ^ 2 ≤
      (1 - θ) * (a j) ^ 2 + θ * (a (j + 1)) ^ 2 := by
    have hdiff : (1 - θ) * (a j) ^ 2 + θ * (a (j + 1)) ^ 2 -
        ((1 - θ) * a j + θ * a (j + 1)) ^ 2 = θ * (1 - θ) * (a j - a (j + 1)) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hθ0 hθ1) (sq_nonneg (a j - a (j + 1)))]
  nlinarith [sq_nonneg (a j), sq_nonneg (a (j + 1))]

lemma intervalIntegral_grid_eq_sum {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} (m : ℕ) :
    ∫ u in (0 : ℝ)..((m : ℝ) * δ), g u =
      ∑ j ∈ Finset.range m, ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), g u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

lemma abs_intervalIntegral_piecewiseLinear_le_sum (a : ℕ → ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    |∫ u in (0 : ℝ)..t, piecewiseLinear a (u / δ)| ≤
      ∑ j ∈ Finset.range (Nat.ceil (t / δ)), δ * (|a j| + |a (j + 1)|) := by
  rcases Nat.eq_zero_or_pos (Nat.ceil (t / δ)) with hk0 | hkpos
  · have ht0 : t = 0 := le_antisymm ((div_nonpos_iff.mp (by
        have hle := Nat.le_ceil (t / δ); rw [hk0, Nat.cast_zero] at hle; exact hle)).resolve_left
      (fun h ↦ not_lt.mpr h.2 hδ) |>.1) ht
    simp [ht0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hm_lt : (m : ℝ) < t / δ := Nat.lt_ceil.mp (hm ▸ Nat.lt_succ_self m)
    have hmt : (m : ℝ) * δ ≤ t := ((lt_div_iff₀ hδ).mp hm_lt).le
    have htm1 : t ≤ ((m + 1 : ℕ) : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (by simpa [hm] using Nat.le_ceil (t / δ))
    have hc : Continuous (fun u : ℝ ↦ piecewiseLinear a (u / δ)) :=
      (continuous_piecewiseLinear a).comp (continuous_id.div_const δ)
    rw [hm, ← intervalIntegral.integral_add_adjacent_intervals (b := (m : ℝ) * δ)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral_grid_eq_sum hc m, Finset.sum_range_succ]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) ?_)
    · have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ piecewiseLinear a (u / δ)) (a := (j : ℝ) * δ)
        (b := ((j + 1 : ℕ) : ℝ) * δ) (C := |a j| + |a (j + 1)|) fun u hu ↦ by
          rw [Set.uIoc_of_le (by push_cast; linarith)] at hu
          simpa [Real.norm_eq_abs] using abs_piecewiseLinear_div_le_add a hδ j hu.1.le hu.2
      rw [Real.norm_eq_abs, show ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ by push_cast; ring,
        abs_of_pos hδ] at hle
      linarith
    · have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ piecewiseLinear a (u / δ)) (a := (m : ℝ) * δ) (b := t)
        (C := |a m| + |a (m + 1)|) fun u hu ↦ by
          rw [Set.uIoc_of_le hmt] at hu
          simpa [Real.norm_eq_abs] using
            abs_piecewiseLinear_div_le_add a hδ m hu.1.le (hu.2.trans htm1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmt)] at hle
      have htm_le : t - (m : ℝ) * δ ≤ δ := by push_cast at htm1; linarith
      have hmul := mul_le_mul_of_nonneg_left htm_le
        (add_nonneg (abs_nonneg (a m)) (abs_nonneg (a (m + 1))))
      linarith

lemma intervalIntegral_piecewiseLinear_sq_le_sum (a : ℕ → ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, (piecewiseLinear a (u / δ)) ^ 2 ≤
      ∑ j ∈ Finset.range (Nat.ceil (t / δ)), δ * ((a j) ^ 2 + (a (j + 1)) ^ 2) := by
  rcases Nat.eq_zero_or_pos (Nat.ceil (t / δ)) with hk0 | hkpos
  · have ht0 : t = 0 := le_antisymm ((div_nonpos_iff.mp (by
        have hle := Nat.le_ceil (t / δ); rw [hk0, Nat.cast_zero] at hle; exact hle)).resolve_left
      (fun h ↦ not_lt.mpr h.2 hδ) |>.1) ht
    simp [ht0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hm_lt : (m : ℝ) < t / δ := Nat.lt_ceil.mp (hm ▸ Nat.lt_succ_self m)
    have hmt : (m : ℝ) * δ ≤ t := ((lt_div_iff₀ hδ).mp hm_lt).le
    have htm1 : t ≤ ((m + 1 : ℕ) : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (by simpa [hm] using Nat.le_ceil (t / δ))
    have hc : Continuous (fun u : ℝ ↦ (piecewiseLinear a (u / δ)) ^ 2) :=
      ((continuous_piecewiseLinear a).comp (continuous_id.div_const δ)).pow 2
    rw [hm, ← intervalIntegral.integral_add_adjacent_intervals (b := (m : ℝ) * δ)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral_grid_eq_sum hc m, Finset.sum_range_succ]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
    · have hle := intervalIntegral.integral_mono_on (μ := volume) (a := (j : ℝ) * δ)
        (b := ((j + 1 : ℕ) : ℝ) * δ) (by push_cast; linarith)
        (hc.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦
          piecewiseLinear_div_sq_le_add_sq a hδ j hu.1 hu.2
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ by push_cast; ring] at hle
      exact hle
    · have hle := intervalIntegral.integral_mono_on (μ := volume) (a := (m : ℝ) * δ) (b := t) hmt
        (hc.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦
          piecewiseLinear_div_sq_le_add_sq a hδ m hu.1 (hu.2.trans htm1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      push_cast at htm1; linarith

lemma abs_intervalIntegral_piecewiseLinear_sub_riemann (a : ℕ → ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    |(∫ u in (0 : ℝ)..t, piecewiseLinear a (u / δ)) -
        ∑ j ∈ Finset.range (Nat.ceil (t / δ)), δ * a j| ≤
      (∑ j ∈ Finset.range (Nat.ceil (t / δ)), δ * |a (j + 1) - a j|) +
        δ * |a (Nat.ceil (t / δ) - 1)| := by
  rcases Nat.eq_zero_or_pos (Nat.ceil (t / δ)) with hk0 | hkpos
  · have ht0 : t = 0 := le_antisymm ((div_nonpos_iff.mp (by
        have hle := Nat.le_ceil (t / δ); rw [hk0, Nat.cast_zero] at hle; exact hle)).resolve_left
      (fun h ↦ not_lt.mpr h.2 hδ) |>.1) ht
    simp only [ht0, zero_div, Nat.ceil_zero, Finset.range_zero, Finset.sum_empty,
      intervalIntegral.integral_same, sub_self, abs_zero, zero_add]
    positivity
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hm_lt : (m : ℝ) < t / δ := Nat.lt_ceil.mp (hm ▸ Nat.lt_succ_self m)
    have hmt : (m : ℝ) * δ ≤ t := ((lt_div_iff₀ hδ).mp hm_lt).le
    have htm1 : t ≤ ((m + 1 : ℕ) : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (by simpa [hm] using Nat.le_ceil (t / δ))
    have htm_le : t - (m : ℝ) * δ ≤ δ := by push_cast at htm1; linarith
    have hrem_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * δ - t := sub_nonneg.mpr htm1
    have hrem_le : ((m + 1 : ℕ) : ℝ) * δ - t ≤ δ := by push_cast; linarith
    have hc : Continuous (fun u : ℝ ↦ piecewiseLinear a (u / δ)) :=
      (continuous_piecewiseLinear a).comp (continuous_id.div_const δ)
    have hsplit : (∫ u in (0 : ℝ)..t, piecewiseLinear a (u / δ)) -
          ∑ j ∈ Finset.range (m + 1), δ * a j =
        (∑ j ∈ Finset.range m,
          ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), (piecewiseLinear a (u / δ) - a j)) +
        ((∫ u in ((m : ℝ) * δ)..t, (piecewiseLinear a (u / δ) - a m)) -
          (((m + 1 : ℕ) : ℝ) * δ - t) * a m) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (m : ℝ) * δ)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral_grid_eq_sum hc m, Finset.sum_range_succ,
        intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hsum_sub : ∑ j ∈ Finset.range m,
            ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), (piecewiseLinear a (u / δ) - a j) =
          (∑ j ∈ Finset.range m,
            ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), piecewiseLinear a (u / δ)) -
          ∑ j ∈ Finset.range m, δ * a j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul,
          show ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ by push_cast; ring]
      rw [hsum_sub]; push_cast; ring
    rw [hm, hsplit, Nat.succ_sub_one, Finset.sum_range_succ]
    have hsum_bd : |∑ j ∈ Finset.range m,
          ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), (piecewiseLinear a (u / δ) - a j)| ≤
        ∑ j ∈ Finset.range m, δ * |a (j + 1) - a j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ piecewiseLinear a (u / δ) - a j) (a := (j : ℝ) * δ)
        (b := ((j + 1 : ℕ) : ℝ) * δ) (C := |a (j + 1) - a j|) fun u hu ↦ by
          rw [Set.uIoc_of_le (by push_cast; linarith)] at hu
          simpa [Real.norm_eq_abs] using abs_piecewiseLinear_div_sub_left a hδ j hu.1.le hu.2
      rw [Real.norm_eq_abs, show ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ by push_cast; ring,
        abs_of_pos hδ] at hle
      linarith
    have htail1 : |∫ u in ((m : ℝ) * δ)..t, (piecewiseLinear a (u / δ) - a m)| ≤
        δ * |a (m + 1) - a m| := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ piecewiseLinear a (u / δ) - a m) (a := (m : ℝ) * δ) (b := t)
        (C := |a (m + 1) - a m|) fun u hu ↦ by
          rw [Set.uIoc_of_le hmt] at hu
          simpa [Real.norm_eq_abs] using
            abs_piecewiseLinear_div_sub_left a hδ m hu.1.le (hu.2.trans htm1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmt)] at hle
      have hmul := mul_le_mul_of_nonneg_left htm_le (abs_nonneg (a (m + 1) - a m))
      linarith
    have htail2 : |(((m + 1 : ℕ) : ℝ) * δ - t) * a m| ≤ δ * |a m| := by
      rw [abs_mul, abs_of_nonneg hrem_nn]
      exact mul_le_mul_of_nonneg_right hrem_le (abs_nonneg _)
    linarith [abs_add_le
      (∑ j ∈ Finset.range m,
        ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), (piecewiseLinear a (u / δ) - a j))
      ((∫ u in ((m : ℝ) * δ)..t, (piecewiseLinear a (u / δ) - a m)) -
        (((m + 1 : ℕ) : ℝ) * δ - t) * a m),
      abs_sub (∫ u in ((m : ℝ) * δ)..t, (piecewiseLinear a (u / δ) - a m))
        ((((m + 1 : ℕ) : ℝ) * δ - t) * a m)]

lemma abs_intervalIntegral_piecewiseLinear_sq_sub_riemann (a : ℕ → ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    |(∫ u in (0 : ℝ)..t, (piecewiseLinear a (u / δ)) ^ 2) -
        ∑ j ∈ Finset.range (Nat.ceil (t / δ)), δ * (a j) ^ 2| ≤
      (∑ j ∈ Finset.range (Nat.ceil (t / δ)),
        δ * |a (j + 1) - a j| * (2 * |a j| + |a (j + 1)|)) +
        δ * (a (Nat.ceil (t / δ) - 1)) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Nat.ceil (t / δ)) with hk0 | hkpos
  · have ht0 : t = 0 := le_antisymm ((div_nonpos_iff.mp (by
        have hle := Nat.le_ceil (t / δ); rw [hk0, Nat.cast_zero] at hle; exact hle)).resolve_left
      (fun h ↦ not_lt.mpr h.2 hδ) |>.1) ht
    simp only [ht0, zero_div, Nat.ceil_zero, Finset.range_zero, Finset.sum_empty,
      intervalIntegral.integral_same, sub_self, abs_zero, zero_add]
    positivity
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hm_lt : (m : ℝ) < t / δ := Nat.lt_ceil.mp (hm ▸ Nat.lt_succ_self m)
    have hmt : (m : ℝ) * δ ≤ t := ((lt_div_iff₀ hδ).mp hm_lt).le
    have htm1 : t ≤ ((m + 1 : ℕ) : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (by simpa [hm] using Nat.le_ceil (t / δ))
    have htm_le : t - (m : ℝ) * δ ≤ δ := by push_cast at htm1; linarith
    have hrem_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * δ - t := sub_nonneg.mpr htm1
    have hrem_le : ((m + 1 : ℕ) : ℝ) * δ - t ≤ δ := by push_cast; linarith
    have hc : Continuous (fun u : ℝ ↦ (piecewiseLinear a (u / δ)) ^ 2) :=
      ((continuous_piecewiseLinear a).comp (continuous_id.div_const δ)).pow 2
    have hpw : ∀ (j : ℕ) (u : ℝ), (j : ℝ) * δ ≤ u → u ≤ ((j + 1 : ℕ) : ℝ) * δ →
        |(piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2| ≤
          |a (j + 1) - a j| * (2 * |a j| + |a (j + 1)|) := fun j u hu1 hu2 ↦ by
      rw [show (piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2 =
        (piecewiseLinear a (u / δ) - a j) * (piecewiseLinear a (u / δ) + a j) by ring, abs_mul]
      have h1 := abs_piecewiseLinear_div_sub_left a hδ j hu1 hu2
      have h2 : |piecewiseLinear a (u / δ) + a j| ≤ 2 * |a j| + |a (j + 1)| := by
        linarith [abs_add_le (piecewiseLinear a (u / δ)) (a j),
          abs_piecewiseLinear_div_le_add a hδ j hu1 hu2]
      exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    have hsplit : (∫ u in (0 : ℝ)..t, (piecewiseLinear a (u / δ)) ^ 2) -
          ∑ j ∈ Finset.range (m + 1), δ * (a j) ^ 2 =
        (∑ j ∈ Finset.range m,
          ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ),
            ((piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2)) +
        ((∫ u in ((m : ℝ) * δ)..t, ((piecewiseLinear a (u / δ)) ^ 2 - (a m) ^ 2)) -
          (((m + 1 : ℕ) : ℝ) * δ - t) * (a m) ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (m : ℝ) * δ)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral_grid_eq_sum hc m, Finset.sum_range_succ,
        intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hsum_sub : ∑ j ∈ Finset.range m,
            ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ),
              ((piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2) =
          (∑ j ∈ Finset.range m,
            ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), (piecewiseLinear a (u / δ)) ^ 2) -
          ∑ j ∈ Finset.range m, δ * (a j) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul,
          show ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ by push_cast; ring]
      rw [hsum_sub]; push_cast; ring
    rw [hm, hsplit, Nat.succ_sub_one, Finset.sum_range_succ]
    have hsum_bd : |∑ j ∈ Finset.range m,
          ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ),
            ((piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2)| ≤
        ∑ j ∈ Finset.range m, δ * |a (j + 1) - a j| * (2 * |a j| + |a (j + 1)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ (piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2) (a := (j : ℝ) * δ)
        (b := ((j + 1 : ℕ) : ℝ) * δ) (C := |a (j + 1) - a j| * (2 * |a j| + |a (j + 1)|))
        fun u hu ↦ by
          rw [Set.uIoc_of_le (by push_cast; linarith)] at hu
          simpa [Real.norm_eq_abs] using hpw j u hu.1.le hu.2
      rw [Real.norm_eq_abs, show ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ by push_cast; ring,
        abs_of_pos hδ] at hle
      linarith
    have htail1 : |∫ u in ((m : ℝ) * δ)..t, ((piecewiseLinear a (u / δ)) ^ 2 - (a m) ^ 2)| ≤
        δ * |a (m + 1) - a m| * (2 * |a m| + |a (m + 1)|) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ (piecewiseLinear a (u / δ)) ^ 2 - (a m) ^ 2) (a := (m : ℝ) * δ) (b := t)
        (C := |a (m + 1) - a m| * (2 * |a m| + |a (m + 1)|)) fun u hu ↦ by
          rw [Set.uIoc_of_le hmt] at hu
          simpa [Real.norm_eq_abs] using hpw m u hu.1.le (hu.2.trans htm1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmt)] at hle
      have hmul := mul_le_mul_of_nonneg_left htm_le
        (mul_nonneg (abs_nonneg (a (m + 1) - a m)) (by positivity : 0 ≤ 2 * |a m| + |a (m + 1)|))
      linarith
    have htail2 : |(((m + 1 : ℕ) : ℝ) * δ - t) * (a m) ^ 2| ≤ δ * (a m) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hrem_nn, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hrem_le (sq_nonneg _)
    linarith [abs_add_le
      (∑ j ∈ Finset.range m,
        ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ),
          ((piecewiseLinear a (u / δ)) ^ 2 - (a j) ^ 2))
      ((∫ u in ((m : ℝ) * δ)..t, ((piecewiseLinear a (u / δ)) ^ 2 - (a m) ^ 2)) -
        (((m + 1 : ℕ) : ℝ) * δ - t) * (a m) ^ 2),
      abs_sub (∫ u in ((m : ℝ) * δ)..t, ((piecewiseLinear a (u / δ)) ^ 2 - (a m) ^ 2))
        ((((m + 1 : ℕ) : ℝ) * δ - t) * (a m) ^ 2)]


lemma ceil_timeStep_bounds {d n : ℕ} (C_g : ℝ) (t : ℝ≥0) :
    let δ := timeStep d n C_g
    let k := Nat.ceil ((t : ℝ) / δ)
    let T := Nat.floor (t : ℝ) + 1
    (t : ℝ) ≤ (k : ℝ) * δ ∧ (k : ℝ) * δ ≤ (t : ℝ) + δ ∧
      (k : ℝ) * δ ≤ (T : ℝ) + 1 ∧ ((k + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
  intro δ k T
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  have h1 : (t : ℝ) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil ((t : ℝ) / δ))
  have h2 : (k : ℝ) * δ ≤ (t : ℝ) + δ := by
    have hlt : (k : ℝ) < (t : ℝ) / δ + 1 := Nat.ceil_lt_add_one (div_nonneg t.2 hδ.le)
    have hmul : (k : ℝ) * δ < ((t : ℝ) / δ + 1) * δ := mul_lt_mul_of_pos_right hlt hδ
    have heq : ((t : ℝ) / δ + 1) * δ = (t : ℝ) + δ := by field_simp [hδ.ne']
    linarith
  have htT : (t : ℝ) ≤ (T : ℝ) := by
    dsimp only [T]; push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le
  refine ⟨h1, h2, by linarith, ?_⟩
  push_cast; linarith

lemma exists_abs_chainPair_range_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) :
    ∃ B ≥ 0, ∀ j < m, ∀ ω : ChainΩ d n, |chainPair d n μ C_g h f j ω| ≤ B := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨B₁, hB₁, h1⟩ := ih
    obtain ⟨B₂, hB₂, h2⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum f m
    refine ⟨max B₁ B₂, le_trans hB₁ (le_max_left _ _), fun j hj ω ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (h1 j hlt ω).trans (le_max_left _ _)
    · exact (h2 ω).trans (le_max_right _ _)

lemma integrable_one_add_chainMass_pow_four {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (k : ℕ) :
    Integrable (fun ω ↦ 1 + (chainMass d n μ C_g h k ω) ^ 4) (chainP d n) := by
  obtain ⟨B, hB, hb⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  exact Integrable.of_bound
    (measurable_const.add ((measurable_chainMass d n μ C_g h k).pow_const 4)).aestronglyMeasurable
    (1 + B ^ 4) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum k ω) (hb ω) 4))

lemma chainMass_le_one_add_pow_four {x : ℝ} (hx : 0 ≤ x) : x ≤ 1 + x ^ 4 := by
  rcases le_total x 1 with h1 | h1
  · linarith [pow_nonneg hx 4]
  · have hpow : x ≤ x ^ 4 := by
      have : x ^ 1 ≤ x ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      simpa using this
    linarith

end DiscreteRiemannBounds

end ProbabilityTheory
