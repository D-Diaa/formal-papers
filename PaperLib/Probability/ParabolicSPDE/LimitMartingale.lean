module

public import PaperLib.Probability.ParabolicSPDE.PathRiemann

/-!
# Martingale and Quadratic-Variation Limit Estimates on `PathSpace d`

This module transfers the discrete martingale and predictable quadratic-variation identities of the
approximating lattice branching chains (`LatticeMartingale.lean`) along any weak-limit probability
measure `P` on `PathSpace d` (`PathSpaceLimit.lean`):

* **Uniform `L²` martingale discrepancy bound**: `exists_approxMart_sub_bound` bounds
  `|∫ Φ * (pathApproxMart c_f c_Δ t - pathApproxMart c_f c_Δ s) ∂P|` linearly in the uniform
  Laplacian approximation error `ε`.
* **Uniform quadratic-variation martingale discrepancy bound**: `exists_approxMart_sq_sub_qv_bound`
  bounds `|∫ Φ * (((M_t)^2 - Q_t) - ((M_s)^2 - Q_s)) ∂P|` linearly in the uniform approximation
  tolerance `ε`, with a constant independent of the mode cutoff `N` and approximating codes.
* **Global covariance mode tail bound**: `exists_cov_mode_tail_bound` upgrades compact uniform
  convergence of covariance modes `∑ h_m(x) h_m(y) → g(x, y)` to a global weighted bound against
  any rational Gaussian combination `gaussianCombEval l`.
-/

@[expose] public section

open MeasureTheory Filter Topology Laplacian
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 3. Martingale Discrepancy Limit Bound -/

section MartingaleLimit

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]

lemma integral_approxMart_sub_chainMart_sq_lim {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c_f c_Δ : TestFnCode d) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hΔ : ∀ x, |Δ (testFnEval c_f) x - testFnEval c_Δ x| ≤ ε) :
    ∀ᶠ n in atTop,
      Integrable (fun ω ↦ (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) (Nat.ceil ((t : ℝ) / timeStep d n C_g)) ω) ^ 2)
        (chainP d n) ∧
      ∫ ω, (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) (Nat.ceil ((t : ℝ) / timeStep d n C_g)) ω) ^ 2
        ∂chainP d n ≤
        14 * ((t : ℝ) + 1) ^ 2 * massMomentBound μ C_g (Nat.floor (t : ℝ) + 1) * ε ^ 2 := by
  set T := Nat.floor (t : ℝ) + 1
  set B₄ := massMomentBound μ C_g T
  have hB₄ : 0 < B₄ := massMomentBound_pos μ C_g T
  set η : ℝ := ((t : ℝ) + 1) ^ 2 * B₄ * ε ^ 2 / 3
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := rwOp_sub_laplacian_tendsto_zero C_g c_f ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (integral_chainInterp_sub_chainPair_ceil_sq_tendsto_zero μ hsum htrunc c_f t) η hη
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp
    (integral_intervalIntegral_chainInterp_sub_riemann_sq_tendsto_zero μ hsum htrunc c_Δ t) η hη
  rw [Filter.eventually_atTop]
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set δ := timeStep d n C_g
  set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  obtain ⟨_, hk_le_td, hk_le_T1, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hk_le_t1 : (k : ℝ) * δ ≤ (t : ℝ) + 1 := by linarith
  let A : ChainΩ d n → ℝ := fun ω ↦
    chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ) ω -
      chainPair d n μ C_g h (testFnEval c_f) k ω
  let B : ChainΩ d n → ℝ := fun ω ↦
    ∑ j ∈ Finset.range k, (chainDriftInc d n μ C_g h (testFnEval c_f) j ω -
      δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω)
  let C : ChainΩ d n → ℝ := fun ω ↦
    (∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω) -
      ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω
  have hdecomp : ∀ ω : ChainΩ d n,
      pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) k ω = A ω + B ω + C ω := fun ω ↦ by
    rw [pathApproxMart_chainToPath]
    have hsub := chainPair_sub_init_eq d n μ C_g h (testFnEval c_f) k ω
    dsimp only [A, B, C]
    rw [Finset.sum_sub_distrib]
    linarith
  have hA_int : Integrable (fun ω ↦ (A ω) ^ 2) (chainP d n) := by
    obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainInterp_le (d := d) (n := n) μ hsum
      (testFnEval c_f) (t : ℝ)
    obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum (testFnEval c_f) k
    exact Integrable.of_bound
      (((measurable_chainInterp d n μ C_g h (testFnEval c_f) (t : ℝ)).sub
        (measurable_chainPair d n μ C_g h (testFnEval c_f) k)).pow_const 2).aestronglyMeasurable
      ((B₁ + B₂) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))) 2)
  have hA_le : ∫ ω, (A ω) ^ 2 ∂chainP d n ≤ η := by
    have h := hN₂ n hn2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
    exact h.le
  have hB_pw : ∀ ω : ChainΩ d n,
      (B ω) ^ 2 ≤ 4 * ε ^ 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
        δ * (1 + (chainMass d n μ C_g h j ω) ^ 4) := fun ω ↦ by
    have hstep : ∀ j ∈ Finset.range k,
        |chainDriftInc d n μ C_g h (testFnEval c_f) j ω -
          δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω| ≤
          δ * (2 * ε * chainMass d n μ C_g h j ω) := fun j _ ↦ by
      rw [chainDriftInc_def]
      have hcp : δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω =
          ∑ z : Lat d n, chainState d n μ C_g h j ω z * (δ * testFnEval c_Δ (gridPt d n z)) := by
        change δ * (∑ z : Lat d n, chainState d n μ C_g h j ω z * testFnEval c_Δ (gridPt d n z)) = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hcp, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ z : Lat d n,
          |chainState d n μ C_g h j ω z *
              (rwOp d n C_g (testFnEval c_f) z - testFnEval c_f (gridPt d n z)) -
            chainState d n μ C_g h j ω z * (δ * testFnEval c_Δ (gridPt d n z))| ≤
          chainState d n μ C_g h j ω z * (δ * (2 * ε)) := fun z ↦ by
        rw [show chainState d n μ C_g h j ω z *
              (rwOp d n C_g (testFnEval c_f) z - testFnEval c_f (gridPt d n z)) -
            chainState d n μ C_g h j ω z * (δ * testFnEval c_Δ (gridPt d n z)) =
            chainState d n μ C_g h j ω z * (δ *
              ((rwOp d n C_g (testFnEval c_f) z - testFnEval c_f (gridPt d n z)) / δ -
                testFnEval c_Δ (gridPt d n z))) by field_simp [hδ.ne'],
          abs_mul, abs_of_nonneg (chainState_nonneg hsum j ω z), abs_mul, abs_of_pos hδ]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le)
          (chainState_nonneg hsum j ω z)
        have h1 := hN₁ n hn1 z
        have h2 := hΔ (gridPt d n z)
        have htri := abs_add_le
          ((rwOp d n C_g (testFnEval c_f) z - testFnEval c_f (gridPt d n z)) / δ -
            Δ (testFnEval c_f) (gridPt d n z))
          (Δ (testFnEval c_f) (gridPt d n z) - testFnEval c_Δ (gridPt d n z))
        rw [sub_add_sub_cancel] at htri
        linarith
      refine (Finset.sum_le_sum fun z _ ↦ hterm z).trans_eq ?_
      rw [← Finset.sum_mul]
      change chainMass d n μ C_g h j ω * (δ * (2 * ε)) = _
      ring
    have hB_abs : |B ω| ≤ 2 * ε * ∑ j ∈ Finset.range k, δ * chainMass d n μ C_g h j ω := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hB_abs 2
    rw [sq_abs, mul_pow] at hsq
    have hcs := finset_sum_mul_sq_le (Finset.range k) hδ.le (fun j ↦ chainMass d n μ C_g h j ω)
    simp only [Finset.card_range] at hcs
    calc (B ω) ^ 2
        ≤ (2 * ε) ^ 2 * ((k : ℝ) * δ * ∑ j ∈ Finset.range k,
            δ * (chainMass d n μ C_g h j ω) ^ 2) :=
          hsq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = 4 * ε ^ 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
            δ * (chainMass d n μ C_g h j ω) ^ 2 := by ring
      _ ≤ 4 * ε ^ 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
            δ * (1 + (chainMass d n μ C_g h j ω) ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four _) hδ.le) (by positivity)
  have hB_meas : Measurable (fun ω : ChainΩ d n ↦ (B ω) ^ 2) :=
    (Finset.measurable_sum _ fun j _ ↦
      (measurable_chainDriftInc d n μ C_g h (testFnEval c_f) j).sub
        (measurable_const.mul (measurable_chainPair d n μ C_g h (testFnEval c_Δ) j))).pow_const 2
  have hB_rhs_int : Integrable (fun ω ↦
      4 * ε ^ 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
        δ * (1 + (chainMass d n μ C_g h j ω) ^ 4)) (chainP d n) :=
    (integrable_finsetSum _ fun j _ ↦
      (integrable_one_add_chainMass_pow_four μ hsum j).const_mul δ).const_mul _
  have hB_int : Integrable (fun ω ↦ (B ω) ^ 2) (chainP d n) :=
    hB_rhs_int.mono' hB_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB_pw ω)
  have hB_le : ∫ ω, (B ω) ^ 2 ∂chainP d n ≤ 4 * ((t : ℝ) + 1) ^ 2 * B₄ * ε ^ 2 := by
    calc ∫ ω, (B ω) ^ 2 ∂chainP d n
        ≤ 4 * ε ^ 2 * ((k : ℝ) * δ) * ∑ j ∈ Finset.range k,
            δ * ∫ ω, (1 + (chainMass d n μ C_g h j ω) ^ 4) ∂chainP d n := by
          refine (integral_mono hB_int hB_rhs_int hB_pw).trans_eq ?_
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
            (integrable_one_add_chainMass_pow_four μ hsum j).const_mul δ]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ ≤ 4 * ε ^ 2 * ((k : ℝ) * δ) * ∑ _j ∈ Finset.range k, δ * B₄ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ?_ hδ.le) (by positivity)
          have hj_le : (j : ℝ) * δ ≤ (T : ℝ) + 2 := by
            have : (j : ℝ) * δ ≤ (k : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) hδ.le
            linarith
          exact integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hj_le
      _ = 4 * ((k : ℝ) * δ) ^ 2 * B₄ * ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 4 * ((t : ℝ) + 1) ^ 2 * B₄ * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_le_t1 2) (by norm_num))
            hB₄.le) (sq_nonneg ε)
  have hC_eq : (fun ω ↦ (C ω) ^ 2) = fun ω ↦
      ((∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) -
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω) ^ 2 := by
    ext ω; dsimp only [C]; ring
  have hC_int : Integrable (fun ω ↦ (C ω) ^ 2) (chainP d n) := by
    rw [hC_eq]
    obtain ⟨B_I, _, hBI⟩ := exists_uniform_intervalIntegral_pow_four_bound μ hsum htrunc c_Δ t
    have hint_I4 := (hBI n).1
    have hI_meas : Measurable (fun ω : ChainΩ d n ↦
        ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) := by
      have heq : (fun ω : ChainΩ d n ↦
          ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) =
          fun ω ↦ sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
            (chainPathSlice d n μ C_g h (testFnEval c_Δ) (Nat.floor (t : ℝ)) ω) := by
        ext ω
        exact (sliceIntegral_chainPathSlice le_rfl t.2 (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
      rw [heq]
      exact (continuous_sliceIntegral _ 0 (t : ℝ)).measurable.comp
        (measurable_chainPathSlice d n μ C_g h (testFnEval c_Δ) _)
    have hint_I2 : Integrable (fun ω ↦
        (∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_Δ) u ω) ^ 2) (chainP d n) :=
      ((integrable_const (1 : ℝ)).add hint_I4).mono' (hI_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_one_add_pow_four _)
    obtain ⟨B_r, _, hBr⟩ := exists_abs_chainPair_range_le (d := d) (n := n) μ hsum
      (testFnEval c_Δ) k
    have hS_meas : Measurable (fun ω : ChainΩ d n ↦
        ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω) :=
      Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (measurable_chainPair d n μ C_g h (testFnEval c_Δ) j)
    have hint_S2 : Integrable (fun ω ↦
        (∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω) ^ 2) (chainP d n) :=
      Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable (((k : ℝ) * δ * B_r) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
          calc ∑ j ∈ Finset.range k, |δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω|
              ≤ ∑ _j ∈ Finset.range k, δ * B_r := Finset.sum_le_sum fun j hj ↦ by
                rw [abs_mul, abs_of_pos hδ]
                exact mul_le_mul_of_nonneg_left (hBr j (Finset.mem_range.mp hj) ω) hδ.le
            _ = (k : ℝ) * δ * B_r := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    exact ((hint_I2.const_mul 2).add (hint_S2.const_mul 2)).mono'
      ((hI_meas.sub hS_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg ((∫ u in (0 : ℝ)..(t : ℝ),
            chainInterp d n μ C_g h (testFnEval c_Δ) u ω) +
          ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c_Δ) j ω)])
  have hC_le : ∫ ω, (C ω) ^ 2 ∂chainP d n ≤ η := by
    rw [hC_eq]
    have h := hN₃ n hn3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
    exact h.le
  have hpw : ∀ ω : ChainΩ d n,
      (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2 ≤
      3 * ((A ω) ^ 2 + (B ω) ^ 2 + (C ω) ^ 2) := fun ω ↦ by
    rw [hdecomp ω]
    nlinarith [sq_nonneg (A ω - B ω), sq_nonneg (A ω - C ω), sq_nonneg (B ω - C ω)]
  have hlhs_meas : Measurable (fun ω : ChainΩ d n ↦
      (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2) :=
    ((((continuous_pathApproxMart c_f c_Δ t).measurable.comp
      (measurable_chainToPath d n μ C_g h)).sub
      (measurable_chainMart d n μ C_g h (testFnEval c_f) k)).pow_const 2)
  have hrhs_int : Integrable (fun ω ↦ 3 * ((A ω) ^ 2 + (B ω) ^ 2 + (C ω) ^ 2)) (chainP d n) :=
    ((hA_int.add hB_int).add hC_int).const_mul 3
  have hlhs_int : Integrable (fun ω ↦
      (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2) (chainP d n) :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
        chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2 ∂chainP d n
      ≤ 3 * ((∫ ω, (A ω) ^ 2 ∂chainP d n) + (∫ ω, (B ω) ^ 2 ∂chainP d n) +
          (∫ ω, (C ω) ^ 2 ∂chainP d n)) := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        have hAB : Integrable (fun ω ↦ (A ω) ^ 2 + (B ω) ^ 2) (chainP d n) := hA_int.add hB_int
        rw [integral_const_mul, integral_add hAB hC_int, integral_add hA_int hB_int]
    _ ≤ 3 * (η + 4 * ((t : ℝ) + 1) ^ 2 * B₄ * ε ^ 2 + η) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA_le hB_le) hC_le) (by norm_num)
    _ = 14 * ((t : ℝ) + 1) ^ 2 * B₄ * ε ^ 2 := by dsimp only [η]; ring

/-- Uniform martingale-orthogonality bound on `PathSpace d`: for fixed `c_f` and `s ≤ t`, the
past-cylinder covariance `|∫ Φ * (pathApproxMart c_f c_Δ t - pathApproxMart c_f c_Δ s) ∂P|` is
bounded linearly in the uniform Laplacian approximation error `ε` with a constant independent of
`Φ`, `c_Δ`, and `ε`. -/
theorem exists_approxMart_sub_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    (c_f : TestFnCode d) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ C ≥ 0, ∀ (Φ : PastCylinder d s) (c_Δ : TestFnCode d) {ε : ℝ}, 0 < ε →
      (∀ x, |Δ (testFnEval c_f) x - testFnEval c_Δ x| ≤ ε) →
      |∫ ω, Φ.eval ω * (pathApproxMart c_f c_Δ t ω - pathApproxMart c_f c_Δ s ω) ∂P| ≤
        C * ‖Φ.ψ‖ * ε := by
  set C_t := Real.sqrt (14 * ((t : ℝ) + 1) ^ 2 * massMomentBound μ C_g (Nat.floor (t : ℝ) + 1))
  set C_s := Real.sqrt (14 * ((s : ℝ) + 1) ^ 2 * massMomentBound μ C_g (Nat.floor (s : ℝ) + 1))
  refine ⟨C_t + C_s, by positivity, fun Φ c_Δ {ε} hε hΔ ↦ ?_⟩
  let F : PathSpace d → ℝ := fun ω ↦
    Φ.eval ω * (pathApproxMart c_f c_Δ t ω - pathApproxMart c_f c_Δ s ω)
  have hF_cont : Continuous F :=
    Φ.continuous.mul
      ((continuous_pathApproxMart c_f c_Δ t).sub (continuous_pathApproxMart c_f c_Δ s))
  obtain ⟨Bt, hBt, hMt⟩ := exists_uniform_pathApproxMart_pow_four_bound μ hsum htrunc c_f c_Δ t
  obtain ⟨Bs, hBs, hMs⟩ := exists_uniform_pathApproxMart_pow_four_bound μ hsum htrunc c_f c_Δ s
  have hsq_bd : ∀ k, Integrable (fun ω ↦ (F (chainToPath d (φ k) μ C_g h ω)) ^ 2) (chainP d (φ k)) ∧
      ∫ ω, (F (chainToPath d (φ k) μ C_g h ω)) ^ 2 ∂chainP d (φ k) ≤
        2 * ‖Φ.ψ‖ ^ 2 * (Real.sqrt Bt + Real.sqrt Bs) := fun m ↦ by
    set n := φ m
    obtain ⟨hit4, hlt4⟩ := hMt n
    obtain ⟨his4, hls4⟩ := hMs n
    have hmt : Measurable (fun ω : ChainΩ d n ↦
        pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) :=
      (continuous_pathApproxMart c_f c_Δ t).measurable.comp (measurable_chainToPath d n μ C_g h)
    have hms : Measurable (fun ω : ChainΩ d n ↦
        pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) :=
      (continuous_pathApproxMart c_f c_Δ s).measurable.comp (measurable_chainToPath d n μ C_g h)
    have hit2 : Integrable (fun ω ↦ (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2)
        (chainP d n) :=
      ((integrable_const (1 : ℝ)).add hit4).mono' (hmt.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_one_add_pow_four _)
    have his2 : Integrable (fun ω ↦ (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2)
        (chainP d n) :=
      ((integrable_const (1 : ℝ)).add his4).mono' (hms.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_one_add_pow_four _)
    have hpw : ∀ ω : ChainΩ d n,
        (F (chainToPath d n μ C_g h ω)) ^ 2 ≤
          2 * ‖Φ.ψ‖ ^ 2 * ((pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2 +
            (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2) := fun ω ↦ by
      dsimp only [F]
      rw [mul_pow]
      have hΦ2 : (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2 ≤ ‖Φ.ψ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Φ.abs_le _) 2
      have hdiff2 : (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
            pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2 ≤
          2 * ((pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2 +
            (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2) := by
        nlinarith [sq_nonneg (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) +
          pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω))]
      calc (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2 *
            (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
              pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2
          ≤ ‖Φ.ψ‖ ^ 2 * (2 * ((pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2 +
              (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2)) :=
            mul_le_mul hΦ2 hdiff2 (sq_nonneg _) (sq_nonneg _)
        _ = 2 * ‖Φ.ψ‖ ^ 2 * ((pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2 +
              (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2) := by ring
    have hrhs_int : Integrable (fun ω ↦ 2 * ‖Φ.ψ‖ ^ 2 *
        ((pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2 +
          (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2)) (chainP d n) :=
      (hit2.add his2).const_mul (2 * ‖Φ.ψ‖ ^ 2)
    have hlhs_int : Integrable (fun ω ↦ (F (chainToPath d n μ C_g h ω)) ^ 2) (chainP d n) :=
      hrhs_int.mono' ((hF_cont.measurable.comp (measurable_chainToPath d n μ C_g h)).pow_const 2
        ).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
    refine ⟨hlhs_int, ?_⟩
    calc ∫ ω, (F (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n
        ≤ 2 * ‖Φ.ψ‖ ^ 2 * ((∫ ω, (pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω)) ^ 2
            ∂chainP d n) +
          (∫ ω, (pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n)) := by
          refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
          rw [integral_const_mul, integral_add hit2 his2]
      _ ≤ 2 * ‖Φ.ψ‖ ^ 2 * (Real.sqrt Bt + Real.sqrt Bs) :=
          mul_le_mul_of_nonneg_left (add_le_add
            ((integral_sq_le_sqrt_pow_four hmt.aestronglyMeasurable hit4).trans
              (Real.sqrt_le_sqrt hlt4))
            ((integral_sq_le_sqrt_pow_four hms.aestronglyMeasurable his4).trans
              (Real.sqrt_le_sqrt hls4))) (by positivity)
  have htend := (tendsto_integral_of_weak_tendsto_of_sq_bound hlim hF_cont
    (fun m ↦ (hsq_bd m).1) (fun m ↦ (hsq_bd m).2)).2.2.2
  have hev_t := hlim.2.1.tendsto_atTop.eventually
    (integral_approxMart_sub_chainMart_sq_lim μ hsum htrunc c_f c_Δ t hε hΔ)
  have hev_s := hlim.2.1.tendsto_atTop.eventually
    (integral_approxMart_sub_chainMart_sq_lim μ hsum htrunc c_f c_Δ s hε hΔ)
  refine le_of_tendsto htend.abs ?_
  filter_upwards [hev_t, hev_s] with m ⟨hDt_int, hDt_le⟩ ⟨hDs_int, hDs_le⟩
  set n := φ m
  set δ := timeStep d n C_g
  set k₁ := Nat.ceil ((s : ℝ) / δ)
  set k₂ := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hk12 : k₁ ≤ k₂ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst) hδ.le)
  have hk1_ge : (s : ℝ) ≤ (k₁ : ℝ) * δ := (ceil_timeStep_bounds (d := d) (n := n) C_g s).1
  have hΦ_meas : Measurable (fun ω : ChainΩ d n ↦ Φ.eval (chainToPath d n μ C_g h ω)) :=
    Φ.continuous.measurable.comp (measurable_chainToPath d n μ C_g h)
  have hmart0 : ∫ ω, Φ.eval (chainToPath d n μ C_g h ω) *
      (chainMart d n μ C_g h (testFnEval c_f) k₂ ω -
        chainMart d n μ C_g h (testFnEval c_f) k₁ ω) ∂chainP d n = 0 :=
    integral_past_mul_chainMart_sub μ hsum (testFnEval c_f) hk12
      (fun ω ↦ Φ.eval (chainToPath d n μ C_g h ω)) hΦ_meas ⟨‖Φ.ψ‖, fun ω ↦ Φ.abs_le _⟩
      (fun ω₁ ω₂ heq ↦ Φ.depends_on_past μ C_g h hk1_ge heq)
  let Dt : ChainΩ d n → ℝ := fun ω ↦
    pathApproxMart c_f c_Δ t (chainToPath d n μ C_g h ω) -
      chainMart d n μ C_g h (testFnEval c_f) k₂ ω
  let Ds : ChainΩ d n → ℝ := fun ω ↦
    pathApproxMart c_f c_Δ s (chainToPath d n μ C_g h ω) -
      chainMart d n μ C_g h (testFnEval c_f) k₁ ω
  have hDt_m : Measurable Dt :=
    ((continuous_pathApproxMart c_f c_Δ t).measurable.comp (measurable_chainToPath d n μ C_g h)).sub
      (measurable_chainMart d n μ C_g h (testFnEval c_f) k₂)
  have hDs_m : Measurable Ds :=
    ((continuous_pathApproxMart c_f c_Δ s).measurable.comp (measurable_chainToPath d n μ C_g h)).sub
      (measurable_chainMart d n μ C_g h (testFnEval c_f) k₁)
  have hΦ2_int : Integrable (fun ω ↦ (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2) (chainP d n) :=
    Integrable.of_bound (hΦ_meas.pow_const 2).aestronglyMeasurable (‖Φ.ψ‖ ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Φ.abs_le _) 2)
  have hΦDt_int := (abs_integral_mul_le_sqrt hΦ_meas.aestronglyMeasurable hDt_m.aestronglyMeasurable
    hΦ2_int hDt_int).1
  have hΦDs_int := (abs_integral_mul_le_sqrt hΦ_meas.aestronglyMeasurable hDs_m.aestronglyMeasurable
    hΦ2_int hDs_int).1
  have hΦM_int : Integrable (fun ω ↦ Φ.eval (chainToPath d n μ C_g h ω) *
      (chainMart d n μ C_g h (testFnEval c_f) k₂ ω -
        chainMart d n μ C_g h (testFnEval c_f) k₁ ω)) (chainP d n) := by
    obtain ⟨B₂, _, hb₂⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum (testFnEval c_f) k₂
    obtain ⟨B₁, _, hb₁⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum (testFnEval c_f) k₁
    exact Integrable.of_bound
      (hΦ_meas.mul ((measurable_chainMart d n μ C_g h (testFnEval c_f) k₂).sub
        (measurable_chainMart d n μ C_g h (testFnEval c_f) k₁))).aestronglyMeasurable
      (‖Φ.ψ‖ * (B₂ + B₁)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (Φ.abs_le _) ((abs_sub _ _).trans (add_le_add (hb₂ ω) (hb₁ ω)))
          (abs_nonneg _) (norm_nonneg _))
  have hrewrite : (fun ω ↦ F (chainToPath d n μ C_g h ω)) = fun ω ↦
      (Φ.eval (chainToPath d n μ C_g h ω) *
        (chainMart d n μ C_g h (testFnEval c_f) k₂ ω -
          chainMart d n μ C_g h (testFnEval c_f) k₁ ω)) +
      (Φ.eval (chainToPath d n μ C_g h ω) * Dt ω - Φ.eval (chainToPath d n μ C_g h ω) * Ds ω) := by
    ext ω; dsimp only [F, Dt, Ds]; ring
  have hint_eq : ∫ ω, F (chainToPath d n μ C_g h ω) ∂chainP d n =
      (∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Dt ω ∂chainP d n) -
        ∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Ds ω ∂chainP d n := by
    have hsub_int : Integrable (fun ω ↦ Φ.eval (chainToPath d n μ C_g h ω) * Dt ω -
        Φ.eval (chainToPath d n μ C_g h ω) * Ds ω) (chainP d n) :=
      hΦDt_int.sub hΦDs_int
    rw [hrewrite, integral_add hΦM_int hsub_int, hmart0, zero_add,
      integral_sub hΦDt_int hΦDs_int]
  have hΦ2_le : ∫ ω, (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n ≤ ‖Φ.ψ‖ ^ 2 := by
    calc ∫ ω, (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n
        ≤ ∫ _ω, ‖Φ.ψ‖ ^ 2 ∂chainP d n :=
          integral_mono hΦ2_int (integrable_const _) fun ω ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Φ.abs_le _) 2
      _ = ‖Φ.ψ‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have h1 : |∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Dt ω ∂chainP d n| ≤ C_t * ‖Φ.ψ‖ * ε := by
    have hBt_nn : 0 ≤ massMomentBound μ C_g (Nat.floor (t : ℝ) + 1) :=
      (massMomentBound_pos μ C_g (Nat.floor (t : ℝ) + 1)).le
    have hcs := (abs_integral_mul_le_sqrt hΦ_meas.aestronglyMeasurable hDt_m.aestronglyMeasurable
      hΦ2_int hDt_int).2
    refine hcs.trans ?_
    calc Real.sqrt (∫ ω, (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n) *
          Real.sqrt (∫ ω, (Dt ω) ^ 2 ∂chainP d n)
        ≤ Real.sqrt (‖Φ.ψ‖ ^ 2) *
          Real.sqrt (14 * ((t : ℝ) + 1) ^ 2 * massMomentBound μ C_g (Nat.floor (t : ℝ) + 1) *
            ε ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hΦ2_le) (Real.sqrt_le_sqrt hDt_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = C_t * ‖Φ.ψ‖ * ε := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
          dsimp only [C_t]; ring
  have h2 : |∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Ds ω ∂chainP d n| ≤ C_s * ‖Φ.ψ‖ * ε := by
    have hBs_nn : 0 ≤ massMomentBound μ C_g (Nat.floor (s : ℝ) + 1) :=
      (massMomentBound_pos μ C_g (Nat.floor (s : ℝ) + 1)).le
    have hcs := (abs_integral_mul_le_sqrt hΦ_meas.aestronglyMeasurable hDs_m.aestronglyMeasurable
      hΦ2_int hDs_int).2
    refine hcs.trans ?_
    calc Real.sqrt (∫ ω, (Φ.eval (chainToPath d n μ C_g h ω)) ^ 2 ∂chainP d n) *
          Real.sqrt (∫ ω, (Ds ω) ^ 2 ∂chainP d n)
        ≤ Real.sqrt (‖Φ.ψ‖ ^ 2) *
          Real.sqrt (14 * ((s : ℝ) + 1) ^ 2 * massMomentBound μ C_g (Nat.floor (s : ℝ) + 1) *
            ε ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hΦ2_le) (Real.sqrt_le_sqrt hDs_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = C_s * ‖Φ.ψ‖ * ε := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
          dsimp only [C_s]; ring
  rw [hint_eq]
  calc |(∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Dt ω ∂chainP d n) -
        ∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Ds ω ∂chainP d n|
      ≤ |∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Dt ω ∂chainP d n| +
        |∫ ω, Φ.eval (chainToPath d n μ C_g h ω) * Ds ω ∂chainP d n| := abs_sub _ _
    _ ≤ C_t * ‖Φ.ψ‖ * ε + C_s * ‖Φ.ψ‖ * ε := add_le_add h1 h2
    _ = (C_t + C_s) * ‖Φ.ψ‖ * ε := by ring

end MartingaleLimit

end ProbabilityTheory
