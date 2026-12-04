module

public import PaperLib.Probability.ParabolicSPDE.PathFunctionals

/-!
# Riemann-Sum Convergence and Uniform Moment Bounds on `PathSpace d`

This module establishes `L²`/`L¹` Riemann-sum convergence for piecewise-linear chain interpolations
and uniform-in-`n` fourth-moment and second-moment bounds for `pathApproxMart` and `pathApproxQV`
along `chainToPath`.
-/

@[expose] public section

open MeasureTheory Filter Topology Laplacian
open scoped NNReal ENNReal

namespace ProbabilityTheory

section PathRiemannBounds

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]

private lemma step_time_bounds {j k T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hj : j ∈ Finset.range k)
    (hk : (k : ℝ) * δ ≤ (T : ℝ) + 1) :
    (j : ℝ) * δ ≤ (T : ℝ) + 2 ∧ ((j + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
  have hj1 : ((j + 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) hδ
  have hj0 : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hδ
  exact ⟨by linarith, by linarith⟩

lemma integral_chainPair_sq_le_bound {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f)
    {T k : ℕ} (hk : (k : ℝ) * timeStep d n C_g ≤ (T : ℝ) + 2) :
    Integrable (fun ω ↦ (chainPair d n μ C_g h f k ω) ^ 2) (chainP d n) ∧
      ∫ ω, (chainPair d n μ C_g h f k ω) ^ 2 ∂chainP d n ≤
        M_f ^ 2 * massMomentBound μ C_g T := by
  obtain ⟨B, _, hb⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum f k
  have hint : Integrable (fun ω ↦ (chainPair d n μ C_g h f k ω) ^ 2) (chainP d n) :=
    Integrable.of_bound ((measurable_chainPair d n μ C_g h f k).pow_const 2).aestronglyMeasurable
      (B ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
  refine ⟨hint, ?_⟩
  have hpw : ∀ ω : ChainΩ d n,
      (chainPair d n μ C_g h f k ω) ^ 2 ≤
        M_f ^ 2 * (1 + (chainMass d n μ C_g h k ω) ^ 4) := fun ω ↦ by
    have h1 := abs_chainPair_le (μ := μ) hsum hf k ω
    have h2 : (chainPair d n μ C_g h f k ω) ^ 2 ≤ M_f ^ 2 * (chainMass d n μ C_g h k ω) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h2.trans (mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four _) (sq_nonneg M_f))
  calc ∫ ω, (chainPair d n μ C_g h f k ω) ^ 2 ∂chainP d n
      ≤ ∫ ω, M_f ^ 2 * (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n :=
        integral_mono hint ((integrable_one_add_chainMass_pow_four μ hsum k).const_mul _) hpw
    _ = M_f ^ 2 * ∫ ω, (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n := integral_const_mul _ _
    _ ≤ M_f ^ 2 * massMomentBound μ C_g T :=
        mul_le_mul_of_nonneg_left
          (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hk) (sq_nonneg M_f)

lemma integral_chainPair_pow_four_le_bound {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f)
    {T k : ℕ} (hk : (k : ℝ) * timeStep d n C_g ≤ (T : ℝ) + 2) :
    Integrable (fun ω ↦ (chainPair d n μ C_g h f k ω) ^ 4) (chainP d n) ∧
      ∫ ω, (chainPair d n μ C_g h f k ω) ^ 4 ∂chainP d n ≤
        M_f ^ 4 * massMomentBound μ C_g T := by
  obtain ⟨B, _, hb⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum f k
  have hint : Integrable (fun ω ↦ (chainPair d n μ C_g h f k ω) ^ 4) (chainP d n) :=
    Integrable.of_bound ((measurable_chainPair d n μ C_g h f k).pow_const 4).aestronglyMeasurable
      (B ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 4)
  refine ⟨hint, ?_⟩
  have hpw : ∀ ω : ChainΩ d n,
      (chainPair d n μ C_g h f k ω) ^ 4 ≤
        M_f ^ 4 * (1 + (chainMass d n μ C_g h k ω) ^ 4) := fun ω ↦ by
    have h1 := abs_chainPair_le (μ := μ) hsum hf k ω
    have h2 : (chainPair d n μ C_g h f k ω) ^ 4 ≤ M_f ^ 4 * (chainMass d n μ C_g h k ω) ^ 4 := by
      rw [show (chainPair d n μ C_g h f k ω) ^ 4 = |chainPair d n μ C_g h f k ω| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs], ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 4
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc ∫ ω, (chainPair d n μ C_g h f k ω) ^ 4 ∂chainP d n
      ≤ ∫ ω, M_f ^ 4 * (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n :=
        integral_mono hint ((integrable_one_add_chainMass_pow_four μ hsum k).const_mul _) hpw
    _ = M_f ^ 4 * ∫ ω, (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n := integral_const_mul _ _
    _ ≤ M_f ^ 4 * massMomentBound μ C_g T :=
        mul_le_mul_of_nonneg_left
          (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hk) (by positivity)

lemma integral_chainInterp_sub_chainPair_ceil_sq_tendsto_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, (chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
        chainPair d n μ C_g h (testFnEval c) (Nat.ceil ((t : ℝ) / timeStep d n C_g)) ω) ^ 2
        ∂chainP d n) atTop (𝓝 0) := by
  set T := Nat.floor (t : ℝ) + 1
  obtain ⟨K, hK, h4⟩ := exists_uniform_chainInterp_sub_four_bound μ hsum htrunc c T
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_timeStep_zero d C_g).const_mul (Real.sqrt K))
  set δ := timeStep d n C_g
  set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  obtain ⟨ht_le, hk_le_td, hk_le_T1, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1) :=
    ⟨t.2, le_trans ht_le hk_le_T1⟩
  have hk_mem : (k : ℝ) * δ ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1) :=
    ⟨by positivity, hk_le_T1⟩
  have hgrid : ∀ ω, chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
      chainPair d n μ C_g h (testFnEval c) k ω =
      chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
        chainInterp d n μ C_g h (testFnEval c) ((k : ℝ) * δ) ω := fun ω ↦ by
    rw [chainInterp_grid]
  simp_rw [hgrid]
  obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c) (t : ℝ)
  obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c)
    ((k : ℝ) * δ)
  have hmeas : Measurable (fun ω ↦ chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
      chainInterp d n μ C_g h (testFnEval c) ((k : ℝ) * δ) ω) :=
    (measurable_chainInterp d n μ C_g h (testFnEval c) (t : ℝ)).sub
      (measurable_chainInterp d n μ C_g h (testFnEval c) ((k : ℝ) * δ))
  have hint4 : Integrable (fun ω ↦ (chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
      chainInterp d n μ C_g h (testFnEval c) ((k : ℝ) * δ) ω) ^ 4) (chainP d n) :=
    Integrable.of_bound (hmeas.pow_const 4).aestronglyMeasurable ((B₁ + B₂) ^ 4)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) 4)
  have hcs := integral_sq_le_sqrt_pow_four hmeas.aestronglyMeasurable hint4
  have h4n := h4 n ⟨(k : ℝ) * δ, hk_mem⟩ ⟨(t : ℝ), ht_mem⟩
  have hdiff_sq : ((t : ℝ) - (k : ℝ) * δ) ^ 2 ≤ δ ^ 2 := by
    have h1 : |(t : ℝ) - (k : ℝ) * δ| ≤ δ := by
      rw [abs_le]; constructor <;> linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∫ ω, (chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
        chainInterp d n μ C_g h (testFnEval c) ((k : ℝ) * δ) ω) ^ 2 ∂chainP d n
      ≤ Real.sqrt (∫ ω, (chainInterp d n μ C_g h (testFnEval c) (t : ℝ) ω -
          chainInterp d n μ C_g h (testFnEval c) ((k : ℝ) * δ) ω) ^ 4 ∂chainP d n) := hcs
    _ ≤ Real.sqrt (K * ((t : ℝ) - (k : ℝ) * δ) ^ 2) := Real.sqrt_le_sqrt h4n
    _ ≤ Real.sqrt (K * δ ^ 2) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiff_sq hK)
    _ = Real.sqrt K * δ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hδ.le]

lemma integral_intervalIntegral_chainInterp_sub_riemann_sq_tendsto_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, ((∫ u in (0 : ℝ)..(t : ℝ),
          chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range (Nat.ceil ((t : ℝ) / timeStep d n C_g)),
          timeStep d n C_g * chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n)
      atTop (𝓝 0) := by
  set T := Nat.floor (t : ℝ) + 1
  obtain ⟨K, hK, hpair4⟩ := exists_uniform_chainPair_sub_four_bound μ hsum htrunc c T
  obtain ⟨M_c, hMc⟩ := (isBoundedC2_testFnEval c).2.1
  set C₀ : ℝ := 2 * ((T : ℝ) + 1) ^ 2 * Real.sqrt K + 2 * M_c ^ 2 * massMomentBound μ C_g T
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_timeStep_zero d C_g).const_mul C₀)
  set δ := timeStep d n C_g
  set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  obtain ⟨_, _, hk_le_T1, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hstep_int : ∀ j ∈ Finset.range k,
      Integrable (fun ω ↦ δ * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
        chainPair d n μ C_g h (testFnEval c) j ω) ^ 2) (chainP d n) := fun j _ ↦ by
    obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) (j + 1)
    obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) j
    exact (Integrable.of_bound
      (((measurable_chainPair d n μ C_g h (testFnEval c) (j + 1)).sub
        (measurable_chainPair d n μ C_g h (testFnEval c) j)).pow_const 2).aestronglyMeasurable
      ((B₁ + B₂) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) 2)).const_mul δ
  have hstep_le : ∀ j ∈ Finset.range k,
      ∫ ω, δ * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
        chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n ≤
        δ * (Real.sqrt K * δ) := fun j hj ↦ by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) (j + 1)
    obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) j
    have hm := (measurable_chainPair d n μ C_g h (testFnEval c) (j + 1)).sub
      (measurable_chainPair d n μ C_g h (testFnEval c) j)
    have hint4 : Integrable (fun ω ↦ (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
        chainPair d n μ C_g h (testFnEval c) j ω) ^ 4) (chainP d n) :=
      Integrable.of_bound (hm.pow_const 4).aestronglyMeasurable ((B₁ + B₂) ^ 4)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) 4)
    have hj1_le : ((j + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
      have hj_le : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have : ((j + 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) hδ.le
      linarith
    have h4 := hpair4 n j (j + 1) (Nat.le_succ j) hj1_le
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at h4
    calc ∫ ω, (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n
        ≤ Real.sqrt (∫ ω, (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 ∂chainP d n) :=
          integral_sq_le_sqrt_pow_four hm.aestronglyMeasurable hint4
      _ ≤ Real.sqrt (K * δ ^ 2) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt K * δ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hδ.le]
  have hend_le_T2 : ((k - 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
    have : ((k - 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hδ.le
    linarith
  obtain ⟨hend_int, hend_le⟩ := integral_chainPair_sq_le_bound μ hsum htrunc hMc hend_le_T2
  have hlhs_meas : Measurable (fun ω : ChainΩ d n ↦
      ((∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c) j ω) ^ 2) := by
    have hint_eq : ∀ ω : ChainΩ d n,
        ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω =
        sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
          (chainPathSlice d n μ C_g h (testFnEval c) (Nat.floor (t : ℝ)) ω) := fun ω ↦
      (sliceIntegral_chainPathSlice le_rfl t.2 (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
    simp_rw [hint_eq]
    exact (((continuous_sliceIntegral _ 0 (t : ℝ)).measurable.comp
      (measurable_chainPathSlice d n μ C_g h (testFnEval c) _)).sub
      (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (measurable_chainPair d n μ C_g h (testFnEval c) j))).pow_const 2
  have hpw : ∀ ω : ChainΩ d n,
      ((∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ≤
      2 * ((k : ℝ) * δ) * (∑ j ∈ Finset.range k,
        δ * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω) ^ 2) +
      2 * δ ^ 2 * (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2 := fun ω ↦ by
    have habs : |(∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c) j ω| ≤
        (∑ j ∈ Finset.range k, δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω|) +
        δ * |chainPair d n μ C_g h (testFnEval c) (k - 1) ω| :=
      abs_intervalIntegral_piecewiseLinear_sub_riemann
        (fun j ↦ chainPair d n μ C_g h (testFnEval c) j ω) hδ t.2
    have hsq1 : ((∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ≤
        2 * (∑ j ∈ Finset.range k, δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω|) ^ 2 +
        2 * (δ * |chainPair d n μ C_g h (testFnEval c) (k - 1) ω|) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      set A := ∑ j ∈ Finset.range k, δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω|
      set B := δ * |chainPair d n μ C_g h (testFnEval c) (k - 1) ω|
      nlinarith [sq_nonneg (A - B)]
    have hcs := finset_sum_mul_sq_le (Finset.range k) hδ.le
      (fun j ↦ |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
        chainPair d n μ C_g h (testFnEval c) j ω|)
    simp only [Finset.card_range, sq_abs] at hcs
    have hterm2 : (δ * |chainPair d n μ C_g h (testFnEval c) (k - 1) ω|) ^ 2 =
        δ ^ 2 * (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hterm2] at hsq1
    linarith
  have hrhs_int : Integrable (fun ω ↦
      2 * ((k : ℝ) * δ) * (∑ j ∈ Finset.range k,
        δ * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω) ^ 2) +
      2 * δ ^ 2 * (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2) (chainP d n) :=
    ((integrable_finsetSum _ hstep_int).const_mul _).add (hend_int.const_mul _)
  have hlhs_int : Integrable (fun ω ↦
      ((∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c) j ω) ^ 2) (chainP d n) :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
  calc ∫ ω, ((∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n
      ≤ ∫ ω, (2 * ((k : ℝ) * δ) * (∑ j ∈ Finset.range k,
            δ * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
              chainPair d n μ C_g h (testFnEval c) j ω) ^ 2) +
          2 * δ ^ 2 * (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2) ∂chainP d n :=
        integral_mono hlhs_int hrhs_int hpw
    _ = 2 * ((k : ℝ) * δ) * (∑ j ∈ Finset.range k,
          ∫ ω, δ * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n) +
        2 * δ ^ 2 * ∫ ω, (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2 ∂chainP d n := by
        rw [integral_add ((integrable_finsetSum _ hstep_int).const_mul _) (hend_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_finsetSum _ hstep_int]
    _ ≤ 2 * ((k : ℝ) * δ) * (∑ _j ∈ Finset.range k, δ * (Real.sqrt K * δ)) +
        2 * δ ^ 2 * (M_c ^ 2 * massMomentBound μ C_g T) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_le) (by positivity))
          (mul_le_mul_of_nonneg_left hend_le (by positivity))
    _ = 2 * ((k : ℝ) * δ) ^ 2 * Real.sqrt K * δ +
        2 * M_c ^ 2 * massMomentBound μ C_g T * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * ((T : ℝ) + 1) ^ 2 * Real.sqrt K * δ +
        2 * M_c ^ 2 * massMomentBound μ C_g T * δ := by
        refine add_le_add ?_ ?_
        · have hsq : ((k : ℝ) * δ) ^ 2 ≤ ((T : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hk_le_T1 2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two)
              (Real.sqrt_nonneg K)) hδ.le
        · have hδsq : δ ^ 2 ≤ δ := by nlinarith
          have hB_nn : 0 ≤ massMomentBound μ C_g T := (massMomentBound_pos μ C_g T).le
          exact mul_le_mul_of_nonneg_left hδsq (by positivity)
    _ = C₀ * δ := by dsimp only [C₀]; ring

lemma integral_intervalIntegral_chainInterp_sq_sub_riemann_abs_tendsto_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, |(∫ u in (0 : ℝ)..(t : ℝ),
          (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) -
        ∑ j ∈ Finset.range (Nat.ceil ((t : ℝ) / timeStep d n C_g)),
          timeStep d n C_g * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2| ∂chainP d n)
      atTop (𝓝 0) := by
  set T := Nat.floor (t : ℝ) + 1
  obtain ⟨K, hK, hpair4⟩ := exists_uniform_chainPair_sub_four_bound μ hsum htrunc c T
  obtain ⟨M_c, hMc⟩ := (isBoundedC2_testFnEval c).2.1
  set B₄ := massMomentBound μ C_g T
  set C₀ : ℝ := ((T : ℝ) + 1) * (Real.sqrt (Real.sqrt K) * Real.sqrt (10 * M_c ^ 2 * B₄)) +
    M_c ^ 2 * B₄
  have htend : Tendsto (fun n ↦ C₀ * Real.sqrt (timeStep d n C_g)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      ((tendsto_timeStep_zero d C_g).sqrt).const_mul C₀
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) htend
  set δ := timeStep d n C_g
  set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨_, _, hk_le_T1, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hstep_int : ∀ j ∈ Finset.range k,
      Integrable (fun ω ↦ δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω| *
        (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
          |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)) (chainP d n) := fun j _ ↦ by
    obtain ⟨B₁, hB₁, hb₁⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) (j + 1)
    obtain ⟨B₂, hB₂, hb₂⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) j
    have hm1 := continuous_abs.measurable.comp
      ((measurable_chainPair d n μ C_g h (testFnEval c) (j + 1)).sub
        (measurable_chainPair d n μ C_g h (testFnEval c) j))
    have hm2 := ((measurable_const (a := (2 : ℝ))).mul (continuous_abs.measurable.comp
      (measurable_chainPair d n μ C_g h (testFnEval c) j))).add
      (continuous_abs.measurable.comp (measurable_chainPair d n μ C_g h (testFnEval c) (j + 1)))
    exact Integrable.of_bound ((measurable_const.mul hm1).mul hm2).aestronglyMeasurable
      (δ * (B₁ + B₂) * (2 * B₂ + B₁)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) hδ.le)
          (add_le_add (mul_le_mul_of_nonneg_left (hb₂ ω) zero_le_two) (hb₁ ω))
          (by positivity) (by positivity))
  have hstep_le : ∀ j ∈ Finset.range k,
      ∫ ω, δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω| *
        (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
          |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ∂chainP d n ≤
        δ * (Real.sqrt (Real.sqrt K) * Real.sqrt (10 * M_c ^ 2 * B₄) * Real.sqrt δ) :=
    fun j hj ↦ by
      obtain ⟨hj_le, hj1_le⟩ := step_time_bounds hδ.le hj hk_le_T1
      have hrew : (fun ω ↦ δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω| *
          (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)) =
          fun ω ↦ δ * (|chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω| *
          (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)) := by ext ω; ring
      rw [hrew, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) (j + 1)
      obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c) j
      have hm1 := (measurable_chainPair d n μ C_g h (testFnEval c) (j + 1)).sub
        (measurable_chainPair d n μ C_g h (testFnEval c) j)
      have hm1_abs := continuous_abs.measurable.comp hm1
      have hm2 := ((measurable_const (a := (2 : ℝ))).mul (continuous_abs.measurable.comp
        (measurable_chainPair d n μ C_g h (testFnEval c) j))).add
        (continuous_abs.measurable.comp (measurable_chainPair d n μ C_g h (testFnEval c) (j + 1)))
      have hint_d4 : Integrable (fun ω ↦ (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω) ^ 4) (chainP d n) :=
        Integrable.of_bound (hm1.pow_const 4).aestronglyMeasurable ((B₁ + B₂) ^ 4)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) 4)
      have hint_d2 : Integrable (fun ω ↦ |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω| ^ 2) (chainP d n) :=
        Integrable.of_bound (hm1_abs.pow_const 2).aestronglyMeasurable ((B₁ + B₂) ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) 2)
      obtain ⟨hint_j2, hle_j2⟩ := integral_chainPair_sq_le_bound μ hsum htrunc hMc hj_le
      obtain ⟨hint_j12, hle_j12⟩ := integral_chainPair_sq_le_bound μ hsum htrunc hMc hj1_le
      have hint_g2 : Integrable (fun ω ↦
          (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ^ 2) (chainP d n) :=
        Integrable.of_bound (hm2.pow_const 2).aestronglyMeasurable ((2 * B₂ + B₁) ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (by positivity)
              (add_le_add (mul_le_mul_of_nonneg_left (hb₂ ω) zero_le_two) (hb₁ ω)) 2)
      have hcs := (le_abs_self _).trans
        (abs_integral_mul_le_sqrt hm1_abs.aestronglyMeasurable hm2.aestronglyMeasurable
          hint_d2 hint_g2).2
      have hd2_le : ∫ ω, |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
          chainPair d n μ C_g h (testFnEval c) j ω| ^ 2 ∂chainP d n ≤ Real.sqrt K * δ := by
        simp_rw [sq_abs]
        have h4 := hpair4 n j (j + 1) (Nat.le_succ j) hj1_le
        simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at h4
        calc ∫ ω, (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
              chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n
            ≤ Real.sqrt (∫ ω, (chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
                chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 ∂chainP d n) :=
              integral_sq_le_sqrt_pow_four hm1.aestronglyMeasurable hint_d4
          _ ≤ Real.sqrt (K * δ ^ 2) := Real.sqrt_le_sqrt h4
          _ = Real.sqrt K * δ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hδ.le]
      have hg2_le : ∫ ω, (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
          |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ^ 2 ∂chainP d n ≤
          10 * M_c ^ 2 * B₄ := by
        have hpw2 : ∀ ω : ChainΩ d n,
            (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
              |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ^ 2 ≤
            8 * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 +
              2 * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 2 := fun ω ↦ by
          nlinarith [sq_nonneg (2 * |chainPair d n μ C_g h (testFnEval c) j ω| -
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|),
            sq_abs (chainPair d n μ C_g h (testFnEval c) j ω),
            sq_abs (chainPair d n μ C_g h (testFnEval c) (j + 1) ω)]
        calc ∫ ω, (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
              |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ^ 2 ∂chainP d n
            ≤ ∫ ω, (8 * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 +
                2 * (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 2) ∂chainP d n :=
              integral_mono hint_g2 ((hint_j2.const_mul 8).add (hint_j12.const_mul 2)) hpw2
          _ = 8 * (∫ ω, (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 ∂chainP d n) +
              2 * (∫ ω, (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 2 ∂chainP d n) := by
              rw [integral_add (hint_j2.const_mul 8) (hint_j12.const_mul 2),
                integral_const_mul, integral_const_mul]
          _ ≤ 8 * (M_c ^ 2 * B₄) + 2 * (M_c ^ 2 * B₄) :=
              add_le_add (mul_le_mul_of_nonneg_left hle_j2 (by norm_num))
                (mul_le_mul_of_nonneg_left hle_j12 (by norm_num))
          _ = 10 * M_c ^ 2 * B₄ := by ring
      calc ∫ ω, |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω| *
          (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ∂chainP d n
          ≤ Real.sqrt (Real.sqrt K * δ) * Real.sqrt (10 * M_c ^ 2 * B₄) :=
            hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hd2_le) (Real.sqrt_le_sqrt hg2_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = Real.sqrt (Real.sqrt K) * Real.sqrt (10 * M_c ^ 2 * B₄) * Real.sqrt δ := by
            rw [Real.sqrt_mul (Real.sqrt_nonneg K)]; ring
  have hend_le_T2 : ((k - 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
    have : ((k - 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hδ.le
    linarith
  obtain ⟨hend_int, hend_le⟩ := integral_chainPair_sq_le_bound μ hsum htrunc hMc hend_le_T2
  have hlhs_meas : Measurable (fun ω : ChainΩ d n ↦
      |(∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) -
        ∑ j ∈ Finset.range k, δ * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2|) := by
    have hint_eq : ∀ ω : ChainΩ d n,
        ∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2 =
        sliceSqIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
          (chainPathSlice d n μ C_g h (testFnEval c) (Nat.floor (t : ℝ)) ω) := fun ω ↦
      (sliceSqIntegral_chainPathSlice le_rfl t.2 (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
    simp_rw [hint_eq]
    exact continuous_abs.measurable.comp
      (((continuous_sliceSqIntegral _ 0 (t : ℝ)).measurable.comp
        (measurable_chainPathSlice d n μ C_g h (testFnEval c) _)).sub
        (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_chainPair d n μ C_g h (testFnEval c) j).pow_const 2)))
  have hpw : ∀ ω : ChainΩ d n,
      |(∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) -
        ∑ j ∈ Finset.range k, δ * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2| ≤
      (∑ j ∈ Finset.range k,
        δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω| *
          (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)) +
      δ * (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2 := fun ω ↦
    abs_intervalIntegral_piecewiseLinear_sq_sub_riemann
      (fun j ↦ chainPair d n μ C_g h (testFnEval c) j ω) hδ t.2
  have hrhs_int : Integrable (fun ω ↦
      (∑ j ∈ Finset.range k,
        δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
            chainPair d n μ C_g h (testFnEval c) j ω| *
          (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
            |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)) +
      δ * (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2) (chainP d n) :=
    (integrable_finsetSum _ hstep_int).add (hend_int.const_mul δ)
  have hlhs_int : Integrable (fun ω ↦
      |(∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) -
        ∑ j ∈ Finset.range k, δ * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2|)
      (chainP d n) :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hpw ω)
  calc ∫ ω, |(∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) -
        ∑ j ∈ Finset.range k, δ * (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2| ∂chainP d n
      ≤ (∑ j ∈ Finset.range k,
          ∫ ω, δ * |chainPair d n μ C_g h (testFnEval c) (j + 1) ω -
              chainPair d n μ C_g h (testFnEval c) j ω| *
            (2 * |chainPair d n μ C_g h (testFnEval c) j ω| +
              |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|) ∂chainP d n) +
        δ * ∫ ω, (chainPair d n μ C_g h (testFnEval c) (k - 1) ω) ^ 2 ∂chainP d n := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        rw [integral_add (integrable_finsetSum _ hstep_int) (hend_int.const_mul δ),
          integral_finsetSum _ hstep_int, integral_const_mul]
    _ ≤ (∑ _j ∈ Finset.range k,
          δ * (Real.sqrt (Real.sqrt K) * Real.sqrt (10 * M_c ^ 2 * B₄) * Real.sqrt δ)) +
        δ * (M_c ^ 2 * B₄) :=
        add_le_add (Finset.sum_le_sum hstep_le) (mul_le_mul_of_nonneg_left hend_le hδ.le)
    _ = ((k : ℝ) * δ) * (Real.sqrt (Real.sqrt K) * Real.sqrt (10 * M_c ^ 2 * B₄)) * Real.sqrt δ +
        M_c ^ 2 * B₄ * δ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((T : ℝ) + 1) * (Real.sqrt (Real.sqrt K) * Real.sqrt (10 * M_c ^ 2 * B₄)) * Real.sqrt δ +
        M_c ^ 2 * B₄ * Real.sqrt δ := by
        have hB₄_nn : 0 ≤ B₄ := (massMomentBound_pos μ C_g T).le
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk_le_T1 (by positivity)) (Real.sqrt_nonneg δ))
          (mul_le_mul_of_nonneg_left hδ_le_sqrt (by positivity))
    _ = C₀ * Real.sqrt δ := by dsimp only [C₀]; ring

lemma exists_uniform_intervalIntegral_pow_four_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (t : ℝ≥0) :
    ∃ B ≥ 0, ∀ n : ℕ,
      Integrable (fun ω ↦
        (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4) (chainP d n) ∧
      ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4
        ∂chainP d n ≤ B := by
  set T := Nat.floor (t : ℝ) + 1
  obtain ⟨M_c, hMc⟩ := (isBoundedC2_testFnEval c).2.1
  set B₄ := massMomentBound μ C_g T
  have hB₄_nn : 0 ≤ B₄ := (massMomentBound_pos μ C_g T).le
  refine ⟨16 * ((T : ℝ) + 1) ^ 4 * M_c ^ 4 * B₄, by positivity, fun n ↦ ?_⟩
  set δ := timeStep d n C_g
  set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  obtain ⟨_, _, hk_le_T1, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hterm_int : ∀ j ∈ Finset.range k,
      Integrable (fun ω ↦ δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
        (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4)) (chainP d n) := fun j hj ↦ by
    obtain ⟨hj_le, hj1_le⟩ := step_time_bounds hδ.le hj hk_le_T1
    exact ((integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj_le).1.add
      (integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj1_le).1).const_mul δ
  have hpw : ∀ ω : ChainΩ d n,
      (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4 ≤
        8 * ((k : ℝ) * δ) ^ 3 * ∑ j ∈ Finset.range k,
          δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4) := fun ω ↦ by
    have habs := abs_intervalIntegral_piecewiseLinear_le_sum
      (fun j ↦ chainPair d n μ C_g h (testFnEval c) j ω) hδ t.2
    have h4 : (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4 ≤
        (∑ j ∈ Finset.range k, δ * (|chainPair d n μ C_g h (testFnEval c) j ω| +
          |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)) ^ 4 := by
      rw [show (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4 =
        |∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    have hcs := finset_sum_mul_pow_four_le (Finset.range k) hδ.le
      (fun j ↦ |chainPair d n μ C_g h (testFnEval c) j ω| +
        |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|)
    simp only [Finset.card_range] at hcs
    refine h4.trans (hcs.trans ?_)
    rw [show 8 * ((k : ℝ) * δ) ^ 3 * ∑ j ∈ Finset.range k,
          δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4) =
        ((k : ℝ) * δ) ^ 3 * ∑ j ∈ Finset.range k,
          δ * (8 * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4)) by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ hδ.le) (by positivity)
    set a := |chainPair d n μ C_g h (testFnEval c) j ω|
    set b := |chainPair d n μ C_g h (testFnEval c) (j + 1) ω|
    have ha4 : a ^ 4 = (chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hb4 : b ^ 4 = (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← ha4, ← hb4]
    have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have hsq2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
      _ = 8 * (a ^ 4 + b ^ 4) := by ring
  have hmeas : Measurable (fun ω : ChainΩ d n ↦
      (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4) := by
    have heq : ∀ ω : ChainΩ d n,
        ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω =
        sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
          (chainPathSlice d n μ C_g h (testFnEval c) (Nat.floor (t : ℝ)) ω) := fun ω ↦
      (sliceIntegral_chainPathSlice le_rfl t.2 (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
    simp_rw [heq]
    exact ((continuous_sliceIntegral _ 0 (t : ℝ)).measurable.comp
      (measurable_chainPathSlice d n μ C_g h (testFnEval c) _)).pow_const 4
  have hrhs_int : Integrable (fun ω ↦
      8 * ((k : ℝ) * δ) ^ 3 * ∑ j ∈ Finset.range k,
        δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
          (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4)) (chainP d n) :=
    (integrable_finsetSum _ hterm_int).const_mul _
  have hlhs_int : Integrable (fun ω ↦
      (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4) (chainP d n) :=
    hrhs_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpw ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) ^ 4 ∂chainP d n
      ≤ 8 * ((k : ℝ) * δ) ^ 3 * ∑ j ∈ Finset.range k,
          ∫ ω, δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4) ∂chainP d n := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        rw [integral_const_mul, integral_finsetSum _ hterm_int]
    _ ≤ 8 * ((k : ℝ) * δ) ^ 3 * ∑ _j ∈ Finset.range k, δ * (2 * M_c ^ 4 * B₄) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
        obtain ⟨hj_le, hj1_le⟩ := step_time_bounds hδ.le hj hk_le_T1
        obtain ⟨hi1, hl1⟩ := integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj_le
        obtain ⟨hi2, hl2⟩ := integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj1_le
        rw [integral_const_mul, integral_add hi1 hi2]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = 16 * ((k : ℝ) * δ) ^ 4 * M_c ^ 4 * B₄ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 16 * ((T : ℝ) + 1) ^ 4 * M_c ^ 4 * B₄ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_le_T1 4) (by norm_num))
          (by positivity)) (massMomentBound_pos μ C_g T).le

lemma exists_uniform_intervalIntegral_sq_sq_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (t : ℝ≥0) :
    ∃ B ≥ 0, ∀ n : ℕ,
      Integrable (fun ω ↦
        (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2)
        (chainP d n) ∧
      ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2
        ∂chainP d n ≤ B := by
  set T := Nat.floor (t : ℝ) + 1
  obtain ⟨M_c, hMc⟩ := (isBoundedC2_testFnEval c).2.1
  set B₄ := massMomentBound μ C_g T
  have hB₄_nn : 0 ≤ B₄ := (massMomentBound_pos μ C_g T).le
  refine ⟨4 * ((T : ℝ) + 1) ^ 2 * M_c ^ 4 * B₄, by positivity, fun n ↦ ?_⟩
  set δ := timeStep d n C_g
  set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  obtain ⟨_, _, hk_le_T1, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hterm_int : ∀ j ∈ Finset.range k,
      Integrable (fun ω ↦ δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
        (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4)) (chainP d n) := fun j hj ↦ by
    obtain ⟨hj_le, hj1_le⟩ := step_time_bounds hδ.le hj hk_le_T1
    exact ((integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj_le).1.add
      (integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj1_le).1).const_mul δ
  have hpw : ∀ ω : ChainΩ d n,
      (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2 ≤
        2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
          δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4) := fun ω ↦ by
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2 :=
      intervalIntegral.integral_nonneg t.2 fun _ _ ↦ sq_nonneg _
    have hle := intervalIntegral_piecewiseLinear_sq_le_sum
      (fun j ↦ chainPair d n μ C_g h (testFnEval c) j ω) hδ t.2
    have h2 : (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2 ≤
        (∑ j ∈ Finset.range k, δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 +
          (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    have hcs := finset_sum_mul_sq_le (Finset.range k) hδ.le
      (fun j ↦ (chainPair d n μ C_g h (testFnEval c) j ω) ^ 2 +
        (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 2)
    simp only [Finset.card_range] at hcs
    refine h2.trans (hcs.trans ?_)
    rw [show 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
          δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4) =
        ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
          δ * (2 * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4)) by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ hδ.le) (by positivity)
    set a := chainPair d n μ C_g h (testFnEval c) j ω
    set b := chainPair d n μ C_g h (testFnEval c) (j + 1) ω
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have hmeas : Measurable (fun ω : ChainΩ d n ↦
      (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2) := by
    have heq : ∀ ω : ChainΩ d n,
        ∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2 =
        sliceSqIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
          (chainPathSlice d n μ C_g h (testFnEval c) (Nat.floor (t : ℝ)) ω) := fun ω ↦
      (sliceSqIntegral_chainPathSlice le_rfl t.2 (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
    simp_rw [heq]
    exact ((continuous_sliceSqIntegral _ 0 (t : ℝ)).measurable.comp
      (measurable_chainPathSlice d n μ C_g h (testFnEval c) _)).pow_const 2
  have hrhs_int : Integrable (fun ω ↦
      2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
        δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
          (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4)) (chainP d n) :=
    (integrable_finsetSum _ hterm_int).const_mul _
  have hlhs_int : Integrable (fun ω ↦
      (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2)
      (chainP d n) :=
    hrhs_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) ^ 2
        ∂chainP d n
      ≤ 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
          ∫ ω, δ * ((chainPair d n μ C_g h (testFnEval c) j ω) ^ 4 +
            (chainPair d n μ C_g h (testFnEval c) (j + 1) ω) ^ 4) ∂chainP d n := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        rw [integral_const_mul, integral_finsetSum _ hterm_int]
    _ ≤ 2 * ((k : ℝ) * δ) * ∑ _j ∈ Finset.range k, δ * (2 * M_c ^ 4 * B₄) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
        obtain ⟨hj_le, hj1_le⟩ := step_time_bounds hδ.le hj hk_le_T1
        obtain ⟨hi1, hl1⟩ := integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj_le
        obtain ⟨hi2, hl2⟩ := integral_chainPair_pow_four_le_bound μ hsum htrunc hMc hj1_le
        rw [integral_const_mul, integral_add hi1 hi2]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = 4 * ((k : ℝ) * δ) ^ 2 * M_c ^ 4 * B₄ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 4 * ((T : ℝ) + 1) ^ 2 * M_c ^ 4 * B₄ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_le_T1 2) (by norm_num))
          (by positivity)) (massMomentBound_pos μ C_g T).le

lemma exists_uniform_pathApproxMart_pow_four_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c_f c_Δ : TestFnCode d) (t : ℝ≥0) :
    ∃ B ≥ 0, ∀ n : ℕ,
      Integrable (fun ω ↦ (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 4)
        (chainP d n) ∧
      ∫ ω, (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 4 ∂chainP d n ≤ B := by
  set T := Nat.floor (t : ℝ) + 1
  obtain ⟨B₁, hB₁, h1⟩ := exists_uniform_chainInterp_pow_four_bound μ hsum htrunc c_f T
  obtain ⟨M_f, hMf⟩ := (isBoundedC2_testFnEval c_f).2.1
  obtain ⟨B₃, hB₃, h3⟩ := exists_uniform_intervalIntegral_pow_four_bound μ hsum htrunc c_Δ t
  set B₂ := M_f ^ 4 * massMomentBound μ C_g T
  have hB₂_nn : 0 ≤ B₂ := mul_nonneg (by positivity) (massMomentBound_pos μ C_g T).le
  refine ⟨27 * (B₁ + B₂ + B₃), by positivity, fun n ↦ ?_⟩
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1) :=
    ⟨t.2, by dsimp only [T]; push_cast; linarith [Nat.lt_floor_add_one (t : ℝ)]⟩
  obtain ⟨Bi, _, hbi⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum (testFnEval c_f) (t : ℝ)
  have hint1 : Integrable (fun ω ↦ (chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω) ^ 4)
      (chainP d n) :=
    Integrable.of_bound
      ((measurable_chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ)).pow_const
        4).aestronglyMeasurable
      (Bi ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbi ω) 4)
  obtain ⟨hint2, hle2⟩ := integral_chainPair_pow_four_le_bound (k := 0) μ hsum htrunc hMf
    (by simp only [CharP.cast_eq_zero, zero_mul]; positivity)
  obtain ⟨hint3, hle3⟩ := h3 n
  have hpw : ∀ ω : ChainΩ d n,
      (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 4 ≤
        27 * ((chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω) ^ 4 +
          (chainPair d n μ C_g h (testFnEval c_f) 0 ω) ^ 4 +
          (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) ^ 4) :=
    fun ω ↦ by
      rw [pathApproxMart_chainToPath]
      set a := chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω
      set b := chainPair d n μ C_g h (testFnEval c_f) 0 ω
      set c := ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω
      have hsq : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
      have hsq2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - c ^ 2)]
      calc (a - b - c) ^ 4 = ((a - b - c) ^ 2) ^ 2 := by ring
        _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
        _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by linarith
        _ = 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by ring
  have hmeas : Measurable (fun ω : ChainΩ d n ↦
      (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 4) :=
    (((continuous_pathApproxMart c_f c_Δ t).measurable.comp
      (measurable_chainToPath d n μ C_g h)).pow_const 4)
  have hrhs_int : Integrable (fun ω ↦
      27 * ((chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω) ^ 4 +
        (chainPair d n μ C_g h (testFnEval c_f) 0 ω) ^ 4 +
        (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) ^ 4))
      (chainP d n) :=
    ((hint1.add hint2).add hint3).const_mul 27
  have hlhs_int : Integrable (fun ω ↦
      (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 4) (chainP d n) :=
    hrhs_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpw ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 4 ∂chainP d n
      ≤ 27 * ((∫ ω, (chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω) ^ 4 ∂chainP d n) +
          (∫ ω, (chainPair d n μ C_g h (testFnEval c_f) 0 ω) ^ 4 ∂chainP d n) +
          (∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) ^ 4
            ∂chainP d n)) := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        have h12 : Integrable (fun ω ↦
            (chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω) ^ 4 +
              (chainPair d n μ C_g h (testFnEval c_f) 0 ω) ^ 4) (chainP d n) :=
          hint1.add hint2
        rw [integral_const_mul, integral_add h12 hint3, integral_add hint1 hint2]
    _ ≤ 27 * (B₁ + B₂ + B₃) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h1 n ⟨(t : ℝ), ht_mem⟩) hle2) hle3)
          (by norm_num)

lemma exists_uniform_pathApproxQV_sq_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c_sq : TestFnCode d) {N : ℕ} (c_m : Fin N → TestFnCode d) (t : ℝ≥0) :
    ∃ B ≥ 0, ∀ n : ℕ,
      Integrable (fun ω ↦ (pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)) ^ 2)
        (chainP d n) ∧
      ∫ ω, (pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n ≤ B := by
  obtain ⟨B₀, hB₀, h0⟩ := exists_uniform_intervalIntegral_pow_four_bound μ hsum htrunc c_sq t
  have hex : ∀ m : Fin N, ∃ Bm ≥ 0, ∀ n : ℕ,
      Integrable (fun ω ↦
        (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) ^ 2)
        (chainP d n) ∧
      ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) ^ 2
        ∂chainP d n ≤ Bm := fun m ↦
    exists_uniform_intervalIntegral_sq_sq_bound μ hsum htrunc (c_m m) t
  choose Bm hBm_nn hBm using hex
  refine ⟨2 * Real.sqrt B₀ + 2 * (N : ℝ) * ∑ m : Fin N, Bm m,
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ hBm_nn m)),
    fun n ↦ ?_⟩
  obtain ⟨h0_int4, h0_le4⟩ := h0 n
  have h0_meas : Measurable (fun ω : ChainΩ d n ↦
      ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) := by
    have heq : (fun ω : ChainΩ d n ↦
        ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) =
        fun ω ↦ sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
          (chainPathSlice d n μ C_g h (testFnEval c_sq) (Nat.floor (t : ℝ)) ω) := by
      ext ω
      exact (sliceIntegral_chainPathSlice le_rfl t.2 (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
    rw [heq]
    exact (continuous_sliceIntegral _ 0 (t : ℝ)).measurable.comp
      (measurable_chainPathSlice d n μ C_g h (testFnEval c_sq) _)
  have h0_int2 : Integrable (fun ω ↦
      (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) ^ 2) (chainP d n) :=
    ((integrable_const (1 : ℝ)).add h0_int4).mono' (h0_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_one_add_pow_four _)
  have h0_le2 : ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) ^ 2
      ∂chainP d n ≤ Real.sqrt B₀ :=
    (integral_sq_le_sqrt_pow_four h0_meas.aestronglyMeasurable h0_int4).trans
      (Real.sqrt_le_sqrt h0_le4)
  have hpw : ∀ ω : ChainΩ d n,
      (pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)) ^ 2 ≤
        2 * (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) ^ 2 +
        2 * (N : ℝ) * ∑ m : Fin N,
          (∫ u in (0 : ℝ)..(t : ℝ),
            (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) ^ 2 := fun ω ↦ by
    rw [pathApproxQV_chainToPath]
    set a := ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω
    set S := ∑ m : Fin N, ∫ u in (0 : ℝ)..(t : ℝ),
      (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2
    have hsq : (a + S) ^ 2 ≤ 2 * a ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (a - S)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ))
      (fun m ↦ ∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    linarith
  have hmeas : Measurable (fun ω : ChainΩ d n ↦
      (pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)) ^ 2) :=
    ((continuous_pathApproxQV c_sq c_m t).measurable.comp
      (measurable_chainToPath d n μ C_g h)).pow_const 2
  have hsum_int : Integrable (fun ω ↦ ∑ m : Fin N,
      (∫ u in (0 : ℝ)..(t : ℝ),
        (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) ^ 2) (chainP d n) :=
    integrable_finsetSum _ fun m _ ↦ (hBm m n).1
  have hrhs_int : Integrable (fun ω ↦
      2 * (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) ^ 2 +
      2 * (N : ℝ) * ∑ m : Fin N,
        (∫ u in (0 : ℝ)..(t : ℝ),
          (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) ^ 2) (chainP d n) :=
    (h0_int2.const_mul 2).add (hsum_int.const_mul _)
  have hlhs_int : Integrable (fun ω ↦
      (pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)) ^ 2) (chainP d n) :=
    hrhs_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n
      ≤ 2 * (∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω) ^ 2
          ∂chainP d n) +
        2 * (N : ℝ) * ∑ m : Fin N, ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ),
          (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) ^ 2 ∂chainP d n := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        rw [integral_add (h0_int2.const_mul 2) (hsum_int.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun m _ ↦ (hBm m n).1]
    _ ≤ 2 * Real.sqrt B₀ + 2 * (N : ℝ) * ∑ m : Fin N, Bm m :=
        add_le_add (mul_le_mul_of_nonneg_left h0_le2 zero_le_two)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ (hBm m n).2) (by positivity))


end PathRiemannBounds

end ProbabilityTheory
