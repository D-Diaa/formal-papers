module

public import PaperLib.Probability.LargeDeviations.Variational.LowerBound
public import PaperLib.Probability.LargeDeviations.Variational.CylindricalUpperBound
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.Compact

/-!
# Approximation Pipeline and Proof of the Budhiraja–Dupuis Variational Representation

This module completes the direct proof of the Boué–Dupuis / Budhiraja–Dupuis variational
representation for arbitrary bounded Borel measurable functionals on `C([0, T], ℝ^m)` under
standard Lean axioms:

1. **Continuous bounded `L^1` approximation** (`PaperLib.exists_continuous_bounded_L1_approx`):
   approximates any bounded measurable functional `F` by a bounded continuous functional `F₁`
   with the same uniform bound `C` in `L^1` under Wiener measure.
2. **Piecewise-linear path interpolation** (`PaperLib.piecewiseLinearPath`,
   `PaperLib.tendsto_piecewiseLinearPath_pathIncrements`): approximates any continuous path `w`
   with `w(0) = 0` uniformly by piecewise-linear interpolation of its uniform-grid increments.
3. **Vanishing heat-mollification limit** (`PaperLib.tendsto_mollifyPrefix_zero`): proves
   pointwise convergence of the coordinate-wise heat mollifier as `δ → 0⁺` for bounded continuous
   cylindrical functionals.
4. **Full Budhiraja–Dupuis variational representation**
   (`PaperLib.budhiraja_dupuis_variational_representation_proof`): combines the Girsanov lower
   bound, Gibbs entropy transfer, exact mollified cylindrical upper bound, and the three
   approximation steps above (together with the degenerate cases `T = 0` and `C ≤ 0`).

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
* P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley, New York, 1997.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped BoundedContinuousFunction NNReal ENNReal

namespace PaperLib

/-! ### 1. Elementary Bounds on `exp` and `log` and Clamping -/

private lemma abs_exp_neg_sub_exp_neg_le {C a b : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp C * |a - b| := by
  have h1 (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ C) :
      Real.exp y - Real.exp x ≤ Real.exp C * (y - x) := by
    have hdiff : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    have hexp : 1 - Real.exp (x - y) ≤ y - x := by
      have h := Real.add_one_le_exp (x - y); linarith
    rw [hdiff]
    calc Real.exp y * (1 - Real.exp (x - y))
        ≤ Real.exp y * (y - x) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ Real.exp C * (y - x) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (sub_nonneg.mpr hxy)
  rcases le_total (-a) (-b) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), neg_sub]
    have h := h1 (-a) (-b) hle (by linarith [(abs_le.mp hb).1])
    have hab : -b - -a = a - b := by ring
    rw [hab] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
    have h := h1 (-b) (-a) hle (by linarith [(abs_le.mp ha).1])
    have hab : -a - -b = -(a - b) := by ring
    rw [hab] at h
    exact h.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le)

private lemma abs_log_sub_log_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ c⁻¹ * |x - y| := by
  have h1 (u v : ℝ) (hu : c ≤ u) (huv : u ≤ v) :
      Real.log v - Real.log u ≤ c⁻¹ * (v - u) := by
    have hu_pos : 0 < u := hc.trans_le hu
    have hv_pos : 0 < v := hu_pos.trans_le huv
    rw [← Real.log_div hv_pos.ne' hu_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hsub : v / u - 1 = u⁻¹ * (v - u) := by field_simp [hu_pos.ne']
    rw [hsub] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ hc hu) (sub_nonneg.mpr huv))
  rcases le_total x y with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hc.trans_le hx) hle)), neg_sub]
    have h := h1 x y hx hle
    have : y - x = -(x - y) := by ring
    rw [this] at h
    exact h.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_pos.mpr hc).le)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hc.trans_le hy) hle))]
    exact (h1 y x hy hle).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr hc).le)

/-! ### 2. Continuous Bounded `L^1` Approximation -/

/-- Any bounded Borel measurable functional on `C([0, T], ℝ^m)` can be approximated in `L^1`
under Wiener measure by a continuous functional with the same uniform bound `C`. -/
theorem exists_continuous_bounded_L1_approx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} {F : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hF_bdd : ∀ w, |F w| ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ F₁ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ,
      Continuous F₁ ∧
      (∀ w, |F₁ w| ≤ C) ∧
      ∫ ω, |F (continuousPathOnIcc T B ω) - F₁ (continuousPathOnIcc T B ω)| ∂P ≤ η := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hB_meas : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (hB.coord_isFilteredPreBrownianReal k).adapted) hB_cont
  let μW : Measure C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) :=
    P.map (continuousPathOnIcc T B)
  let _ : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff hB_meas.aemeasurable).mpr hB.isProbabilityMeasure
  have hF_int : Integrable F μW :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C
      (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hF_bdd w)
  obtain ⟨F₀, hF₀_int_le, _⟩ := hF_int.exists_boundedContinuous_integral_sub_le hη
  let F₁ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun w ↦ max (-C) (min C (F₀ w))
  have hF₁_cont : Continuous F₁ :=
    continuous_const.max (continuous_const.min F₀.continuous)
  have hF₁_bdd (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) : |F₁ w| ≤ C := by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) :
      |F w - F₁ w| ≤ |F w - F₀ w| := by
    have ⟨hlo, hhi⟩ := abs_le.mp (hF_bdd w)
    dsimp only [F₁]
    by_cases h1 : F₀ w < -C
    · rw [min_eq_right (by linarith), max_eq_left h1.le,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at h1
      by_cases h2 : C < F₀ w
      · rw [min_eq_left h2.le, max_eq_right (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · push Not at h2
        rw [min_eq_right h2, max_eq_right h1]
  have hdiff_m : Measurable (fun w ↦ |F w - F₁ w|) :=
    continuous_abs.measurable.comp (hF_meas.sub hF₁_cont.measurable)
  have hdiff0_m : Measurable (fun w ↦ ‖F w - F₀ w‖) :=
    continuous_norm.measurable.comp (hF_meas.sub F₀.continuous.measurable)
  have hmap_eq : ∫ ω, |F (continuousPathOnIcc T B ω) - F₁ (continuousPathOnIcc T B ω)| ∂P =
      ∫ w, |F w - F₁ w| ∂μW :=
    (integral_map hB_meas.aemeasurable hdiff_m.aestronglyMeasurable).symm
  refine ⟨F₁, hF₁_cont, hF₁_bdd, ?_⟩
  rw [hmap_eq]
  have hF₀_int : Integrable (fun w ↦ ‖F w - F₀ w‖) μW := by
    refine Integrable.of_bound hdiff0_m.aestronglyMeasurable (C + ‖F₀‖) (.of_forall fun w ↦ ?_)
    rw [norm_norm]
    calc ‖F w - F₀ w‖ ≤ ‖F w‖ + ‖F₀ w‖ := norm_sub_le _ _
      _ ≤ C + ‖F₀‖ := add_le_add (by rw [Real.norm_eq_abs]; exact hF_bdd w) (F₀.norm_coe_le_norm w)
  have hF₁_int : Integrable (fun w ↦ |F w - F₁ w|) μW :=
    Integrable.of_bound hdiff_m.aestronglyMeasurable (2 * C) (.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      calc |F w - F₁ w| ≤ |F w| + |F₁ w| := abs_sub _ _
        _ ≤ C + C := add_le_add (hF_bdd w) (hF₁_bdd w)
        _ = 2 * C := by ring)
  calc ∫ w, |F w - F₁ w| ∂μW
      ≤ ∫ w, ‖F w - F₀ w‖ ∂μW :=
        integral_mono hF₁_int hF₀_int fun w ↦ by rw [Real.norm_eq_abs]; exact hclamp w
    _ ≤ η := hF₀_int_le

/-! ### 3. Piecewise-Linear Path Interpolation and Uniform Convergence -/

/-- Piecewise-linear ramp basis function on the `j`-th subinterval `[t_j, t_{j+1}]` of `[0, T]`. -/
noncomputable def gridRamp (T : ℝ≥0) (n : ℕ) (j : Fin n) (t : Set.Icc (0 : ℝ≥0) T) : ℝ :=
  max 0 (min 1 (((t.1 : ℝ) - (uniformGridPt T n j.1 : ℝ)) / ((T : ℝ) / (n : ℝ))))

lemma continuous_gridRamp (T : ℝ≥0) (n : ℕ) (j : Fin n) : Continuous (gridRamp T n j) :=
  continuous_const.max (continuous_const.min
    (((NNReal.continuous_coe.comp continuous_subtype_val).sub continuous_const).div_const _))

lemma gridRamp_mem_Icc (T : ℝ≥0) (n : ℕ) (j : Fin n) (t : Set.Icc (0 : ℝ≥0) T) :
    0 ≤ gridRamp T n j t ∧ gridRamp T n j t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma gridRamp_eq_zero {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (j : Fin n)
    {t : Set.Icc (0 : ℝ≥0) T} (ht : t.1 ≤ uniformGridPt T n j.1) :
    gridRamp T n j t = 0 := by
  have hh : (0 : ℝ) < (T : ℝ) / (n : ℝ) :=
    div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hn)
  have hle : ((t.1 : ℝ) - (uniformGridPt T n j.1 : ℝ)) / ((T : ℝ) / (n : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast ht)) hh.le
  dsimp only [gridRamp]
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

lemma gridRamp_eq_one {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (j : Fin n)
    {t : Set.Icc (0 : ℝ≥0) T} (ht : uniformGridPt T n (j.1 + 1) ≤ t.1) :
    gridRamp T n j t = 1 := by
  have hh : (0 : ℝ) < (T : ℝ) / (n : ℝ) :=
    div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hn)
  have hge : 1 ≤ ((t.1 : ℝ) - (uniformGridPt T n j.1 : ℝ)) / ((T : ℝ) / (n : ℝ)) := by
    rw [one_le_div hh]
    have h1 : (uniformGridPt T n (j.1 + 1) : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast ht
    linarith [uniformGridPt_sub_coe T n j.1]
  dsimp only [gridRamp]
  rw [min_eq_left hge, max_eq_right zero_le_one]

/-- Piecewise-linear path on `[0, T]` starting at `0` with increments `y : Fin n → Fin m → ℝ`. -/
noncomputable def piecewiseLinearPath {m : ℕ} (T : ℝ≥0) (n : ℕ) (y : Fin n → Fin m → ℝ) :
    C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) :=
  ⟨fun t ↦ WithLp.toLp 2 fun k ↦ ∑ j : Fin n, gridRamp T n j t * y j k,
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_gridRamp T n j).mul continuous_const)⟩

lemma continuous_piecewiseLinearPath {m : ℕ} (T : ℝ≥0) (n : ℕ) :
    Continuous (piecewiseLinearPath (m := m) T n) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  have hbd (y' : Fin n → Fin m → ℝ) (t : Set.Icc (0 : ℝ≥0) T) :
      dist (piecewiseLinearPath T n y' t) (piecewiseLinearPath T n y t) ≤
        Real.sqrt (m : ℝ) * (n : ℝ) * dist y' y := by
    rw [EuclideanSpace.dist_eq]
    have hcoord (k : Fin m) :
        |(piecewiseLinearPath T n y' t).ofLp k - (piecewiseLinearPath T n y t).ofLp k| ≤
          (n : ℝ) * dist y' y := by
      change |∑ j : Fin n, gridRamp T n j t * y' j k -
          ∑ j : Fin n, gridRamp T n j t * y j k| ≤ _
      rw [← Finset.sum_sub_distrib]
      calc |∑ j : Fin n, (gridRamp T n j t * y' j k - gridRamp T n j t * y j k)|
          ≤ ∑ j : Fin n, |gridRamp T n j t * (y' j k - y j k)| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, dist y' y := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (gridRamp_mem_Icc T n j t).1]
            calc gridRamp T n j t * |y' j k - y j k|
                ≤ 1 * |y' j k - y j k| :=
                  mul_le_mul_of_nonneg_right (gridRamp_mem_Icc T n j t).2 (abs_nonneg _)
              _ = dist (y' j k) (y j k) := by rw [one_mul, Real.dist_eq]
              _ ≤ dist (y' j) (y j) := dist_le_pi_dist (y' j) (y j) k
              _ ≤ dist y' y := dist_le_pi_dist y' y j
        _ = (n : ℝ) * dist y' y := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : ∑ k : Fin m,
        dist ((piecewiseLinearPath T n y' t).ofLp k) ((piecewiseLinearPath T n y t).ofLp k) ^ 2 ≤
        (m : ℝ) * ((n : ℝ) * dist y' y) ^ 2 := by
      calc _ ≤ ∑ _k : Fin m, ((n : ℝ) * dist y' y) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
        _ = (m : ℝ) * ((n : ℝ) * dist y' y) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.sqrt (∑ k : Fin m,
            dist ((piecewiseLinearPath T n y' t).ofLp k)
              ((piecewiseLinearPath T n y t).ofLp k) ^ 2)
        ≤ Real.sqrt ((m : ℝ) * ((n : ℝ) * dist y' y) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (m : ℝ) * ((n : ℝ) * dist y' y) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (m : ℝ) * (n : ℝ) * dist y' y := by ring
  let D : ℝ := Real.sqrt (m : ℝ) * (n : ℝ) + 1
  have hD : 0 < D := by positivity
  refine ⟨ε / D, div_pos hε hD, fun y' hy' ↦ ?_⟩
  have _hne : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, bot_le, bot_le⟩⟩
  rw [ContinuousMap.dist_lt_iff_of_nonempty]
  intro t
  calc dist (piecewiseLinearPath T n y' t) (piecewiseLinearPath T n y t)
      ≤ Real.sqrt (m : ℝ) * (n : ℝ) * dist y' y := hbd y' t
    _ ≤ D * dist y' y := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) dist_nonneg
    _ < D * (ε / D) := mul_lt_mul_of_pos_left hy' hD
    _ = ε := mul_div_cancel₀ ε hD.ne'

/-- For every continuous path `w ∈ C([0, T], ℝ^m)` with `w(0) = 0`, piecewise-linear
interpolation of its uniform-grid increments converges uniformly to `w`. -/
theorem tendsto_piecewiseLinearPath_pathIncrements {m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)))
    (hw0 : w ⟨0, bot_le, bot_le⟩ = 0) :
    Tendsto (fun n : ℕ ↦
      piecewiseLinearPath T (n + 1) (pathIncrements T (n + 1) (Nat.succ_pos n) w))
      atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuous w := CompactSpace.uniformContinuous_of_continuous w.continuous
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((T : ℝ) / δ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  have hstep_lt : (T : ℝ) / ((n + 1 : ℕ) : ℝ) < δ := by
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hnpos]
    have h1 : (T : ℝ) / δ < ((n + 1 : ℕ) : ℝ) := by
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast; linarith
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  have _hne : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, bot_le, bot_le⟩⟩
  rw [ContinuousMap.dist_lt_iff_of_nonempty]
  intro t
  -- Find `j₀ : Fin (n + 1)` with `t_{j₀} ≤ t.1 ≤ t_{j₀+1}`.
  have hmono {a b : ℕ} (hab : a ≤ b) :
      uniformGridPt T (n + 1) a ≤ uniformGridPt T (n + 1) b := by
    rw [← NNReal.coe_le_coe, uniformGridPt_coe, uniformGridPt_coe]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  have hex : ∃ j₀ : Fin (n + 1),
      uniformGridPt T (n + 1) j₀.1 ≤ t.1 ∧ t.1 ≤ uniformGridPt T (n + 1) (j₀.1 + 1) := by
    by_cases htT : t.1 = T
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
      · rw [htT]; exact uniformGridPt_le hn_pos (Nat.le_succ n)
      · rw [htT]; exact (uniformGridPt_n T hn_pos).ge
    · have ht_lt : t.1 < uniformGridPt T (n + 1) (n + 1) := by
        rw [uniformGridPt_n T hn_pos]; exact lt_of_le_of_ne t.2.2 htT
      by_contra hno
      push Not at hno
      have hdown : ∀ r ≤ n + 1, t.1 < uniformGridPt T (n + 1) (n + 1 - r) := by
        intro r hr
        induction r with
        | zero => simpa only [Nat.sub_zero] using ht_lt
        | succ r ih =>
            have hr' : n + 1 - (r + 1) < n + 1 := by omega
            have hlt_prev := ih (Nat.le_of_succ_le hr)
            have hsucc : n + 1 - (r + 1) + 1 = n + 1 - r := by omega
            by_contra hle
            have hgt := hno ⟨n + 1 - (r + 1), hr'⟩ (not_lt.mp hle)
            rw [hsucc] at hgt
            exact not_lt.mpr hgt.le hlt_prev
      have h0 := hdown (n + 1) le_rfl
      rw [Nat.sub_self, uniformGridPt_zero] at h0
      exact not_lt.mpr (bot_le : (0 : ℝ≥0) ≤ t.1) h0
  obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := hex
  let θ : ℝ := gridRamp T (n + 1) j₀ t
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := gridRamp_mem_Icc T (n + 1) j₀ t
  let tL : Set.Icc (0 : ℝ≥0) T :=
    ⟨uniformGridPt T (n + 1) j₀.1, bot_le, uniformGridPt_le hn_pos j₀.isLt.le⟩
  let tR : Set.Icc (0 : ℝ≥0) T :=
    ⟨uniformGridPt T (n + 1) (j₀.1 + 1), bot_le, uniformGridPt_le hn_pos j₀.isLt⟩
  have hval : piecewiseLinearPath T (n + 1) (pathIncrements T (n + 1) hn_pos w) t =
      (1 - θ) • w tL + θ • w tR := by
    ext k
    change (∑ j : Fin (n + 1), gridRamp T (n + 1) j t *
        pathIncrements T (n + 1) hn_pos w j k) = (1 - θ) * (w tL).ofLp k + θ * (w tR).ofLp k
    have hsplit : ∑ j : Fin (n + 1), gridRamp T (n + 1) j t *
          pathIncrements T (n + 1) hn_pos w j k =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < j₀.1),
          pathIncrements T (n + 1) hn_pos w j k) +
        θ * pathIncrements T (n + 1) hn_pos w j₀ k := by
      have hterm (j : Fin (n + 1)) :
          gridRamp T (n + 1) j t * pathIncrements T (n + 1) hn_pos w j k =
            if j.1 < j₀.1 then pathIncrements T (n + 1) hn_pos w j k
            else if j = j₀ then θ * pathIncrements T (n + 1) hn_pos w j₀ k
            else 0 := by
        by_cases hlt : j.1 < j₀.1
        · rw [ite_eq_left hlt]
          have hge : uniformGridPt T (n + 1) (j.1 + 1) ≤ t.1 := (hmono hlt).trans hj₀_lo
          rw [gridRamp_eq_one hT hn_pos j hge, one_mul]
        · rw [ite_eq_right hlt]
          by_cases heq : j = j₀
          · subst heq; rw [ite_eq_left rfl]
          · rw [ite_eq_right heq]
            have hgt : j₀.1 + 1 ≤ j.1 := by
              have hne : j.1 ≠ j₀.1 := fun h' ↦ heq (Fin.ext h')
              omega
            have hle : t.1 ≤ uniformGridPt T (n + 1) j.1 := hj₀_hi.trans (hmono hgt)
            rw [gridRamp_eq_zero hT hn_pos j hle, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_ite]
      have hfilt : (Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ j.1 < j₀.1)).filter
          (fun j ↦ j = j₀) = {j₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩
      rw [hfilt, Finset.sum_singleton, Finset.sum_const_zero, add_zero]
    have htele : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < j₀.1),
        pathIncrements T (n + 1) hn_pos w j k = (w tL).ofLp k := by
      let f : ℕ → ℝ := fun r ↦
        if hr : r ≤ n + 1 then (w ⟨uniformGridPt T (n + 1) r, bot_le,
          uniformGridPt_le hn_pos hr⟩).ofLp k else 0
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < j₀.1),
            pathIncrements T (n + 1) hn_pos w j k =
          ∑ r ∈ Finset.range j₀.1, (f (r + 1) - f r) := by
        refine Finset.sum_nbij (fun j ↦ j.1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro r hr
          have hr_lt : r < j₀.1 := Finset.mem_range.mp (Finset.mem_coe.mp hr)
          refine ⟨⟨r, hr_lt.trans j₀.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hr_lt
        · intro j _
          rw [pathIncrements_apply]
          dsimp only [f]
          rw [dite_eq_left (Nat.succ_le_of_lt j.isLt), dite_eq_left j.isLt.le]
      rw [hsum_eq, Finset.sum_range_sub]
      dsimp only [f]
      rw [dite_eq_left j₀.isLt.le, dite_eq_left (Nat.zero_le _)]
      have h0 : (⟨uniformGridPt T (n + 1) 0, bot_le,
          uniformGridPt_le hn_pos (Nat.zero_le _)⟩ : Set.Icc (0 : ℝ≥0) T) =
          ⟨0, bot_le, bot_le⟩ := by
        apply Subtype.ext; exact uniformGridPt_zero T (n + 1)
      rw [h0, hw0]; simp [tL]
    rw [hsplit, htele, pathIncrements_apply]
    dsimp only [tL, tR]
    ring
  rw [hval, dist_eq_norm]
  have hdiff : (1 - θ) • w tL + θ • w tR - w t =
      (1 - θ) • (w tL - w t) + θ • (w tR - w t) := by
    rw [smul_sub, smul_sub]; module
  rw [hdiff]
  have hdL : dist tL t < δ := by
    rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (by exact_mod_cast hj₀_lo)), neg_sub]
    have hle : (t.1 : ℝ) ≤ (uniformGridPt T (n + 1) (j₀.1 + 1) : ℝ) := by exact_mod_cast hj₀_hi
    have hsub : (t.1 : ℝ) - (uniformGridPt T (n + 1) j₀.1 : ℝ) ≤ (T : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      linarith [uniformGridPt_sub_coe T (n + 1) j₀.1]
    exact hsub.trans_lt hstep_lt
  have hdR : dist tR t < δ := by
    rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast hj₀_hi))]
    have hle : (uniformGridPt T (n + 1) j₀.1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hj₀_lo
    have hsub : (uniformGridPt T (n + 1) (j₀.1 + 1) : ℝ) - (t.1 : ℝ) ≤
        (T : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      linarith [uniformGridPt_sub_coe T (n + 1) j₀.1]
    exact hsub.trans_lt hstep_lt
  have hwL : ‖w tL - w t‖ < ε / 2 := by simpa only [dist_eq_norm] using hmod hdL
  have hwR : ‖w tR - w t‖ < ε / 2 := by simpa only [dist_eq_norm] using hmod hdR
  calc ‖(1 - θ) • (w tL - w t) + θ • (w tR - w t)‖
      ≤ ‖(1 - θ) • (w tL - w t)‖ + ‖θ • (w tR - w t)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖w tL - w t‖ + θ * ‖w tR - w t‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * (ε / 2) + θ * (ε / 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hwL.le (by linarith [hθ.2]))
          (mul_le_mul_of_nonneg_left hwR.le hθ.1)
    _ = ε / 2 := by ring
    _ < ε := half_lt_self hε

/-! ### 4. Vanishing Heat-Mollification Limit -/

/-- For any bounded continuous cylindrical function `φ`, the coordinate-wise heat mollification
`mollifyPrefix m n δ k φ` converges to `φ` along convergent sequences as `δ → 0⁺`. -/
theorem tendsto_mollifyPrefix_zero {m n : ℕ} {φ : (Fin n → Fin m → ℝ) → ℝ}
    (hφ_cont : Continuous φ) {B : ℝ} (hφ_bdd : ∀ y, |φ y| ≤ B) :
    ∀ k (yseq : ℕ → Fin n → Fin m → ℝ) (y : Fin n → Fin m → ℝ),
      Tendsto yseq atTop (𝓝 y) →
      Tendsto (fun r : ℕ ↦ mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ (yseq r))
        atTop (𝓝 (φ y))
  | 0, _, _, hy => by
      simp_rw [mollifyPrefix_zero]
      exact hφ_cont.continuousAt.tendsto.comp hy
  | k + 1, yseq, y, hy => by
      simp_rw [mollifyPrefix_succ]
      split_ifs with hk
      · let μ₁ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
        let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 (1 : ℝ≥0)) :=
          fun _ ↦ instIsProbabilityMeasureGaussianReal 0 1
        let _ : IsProbabilityMeasure μ₁ := inferInstance
        have hstep_eq (r : ℕ) :
            coordHeat m n ⟨k, hk⟩ (((r + 1 : ℕ) : ℝ)⁻¹)
              (mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ) (yseq r) =
            ∫ z : Fin m → ℝ,
              mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ
                (Function.update (yseq r) ⟨k, hk⟩
                  (yseq r ⟨k, hk⟩ + Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹) • z)) ∂μ₁ := by
          have hs : (0 : ℝ) < (((r + 1 : ℕ) : ℝ)⁻¹) := by positivity
          rw [coordHeat_apply, heatSemigroup_eq_integral_gaussianPi hs]
          let c : ℝ := Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹)
          have hmap : (Measure.pi fun _ : Fin m ↦ gaussianReal 0 ⟨((r + 1 : ℕ) : ℝ)⁻¹, hs.le⟩) =
              μ₁.map (fun z : Fin m → ℝ ↦ c • z) := by
            have h1d (i : Fin m) :
                gaussianReal 0 ⟨((r + 1 : ℕ) : ℝ)⁻¹, hs.le⟩ =
                  (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) := by
              rw [gaussianReal_map_const_mul]
              congr 1
              · simp
              · apply NNReal.eq
                simp only [mul_one, c, NNReal.coe_mk, Real.sq_sqrt hs.le]
                rfl
            have hpi : (Measure.pi fun _ : Fin m ↦ gaussianReal 0 ⟨((r + 1 : ℕ) : ℝ)⁻¹, hs.le⟩) =
                Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) := by
              congr 1; funext i; exact h1d i
            rw [hpi, ← Measure.pi_map_pi fun _ ↦ (measurable_const_mul c).aemeasurable]
            rfl
          rw [hmap]
          have hfm : Measurable (fun u : Fin m → ℝ ↦
              mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ
                (Function.update (yseq r) ⟨k, hk⟩ (yseq r ⟨k, hk⟩ + u))) := by
            refine (measurable_mollifyPrefix hs hφ_cont.measurable k).comp ?_
            refine Measurable.of_eval fun j ↦ ?_
            by_cases hji : j = ⟨k, hk⟩
            · subst hji
              simp only [Function.update_self]
              exact measurable_const.add measurable_id
            · simp only [Function.update_of_ne hji]
              exact measurable_const
          exact integral_map (measurable_const_smul c).aemeasurable hfm.aestronglyMeasurable
        simp_rw [hstep_eq]
        have h_aesm (r : ℕ) : AEStronglyMeasurable (fun z : Fin m → ℝ ↦
            mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ
              (Function.update (yseq r) ⟨k, hk⟩
                (yseq r ⟨k, hk⟩ + Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹) • z))) μ₁ := by
          have hs : (0 : ℝ) < (((r + 1 : ℕ) : ℝ)⁻¹) := by positivity
          refine ((measurable_mollifyPrefix hs hφ_cont.measurable k).comp ?_).aestronglyMeasurable
          refine Measurable.of_eval fun j ↦ ?_
          by_cases hji : j = ⟨k, hk⟩
          · subst hji
            simp only [Function.update_self]
            exact measurable_const.add (measurable_const_smul _)
          · simp only [Function.update_of_ne hji]
            exact measurable_const
        have h_dom (r : ℕ) : ∀ᵐ z ∂μ₁,
            ‖mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ
              (Function.update (yseq r) ⟨k, hk⟩
                (yseq r ⟨k, hk⟩ + Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹) • z))‖ ≤ B := by
          have hs : (0 : ℝ) < (((r + 1 : ℕ) : ℝ)⁻¹) := by positivity
          refine .of_forall fun z ↦ ?_
          rw [Real.norm_eq_abs]
          exact abs_le.mpr (mollifyPrefix_bounds hs hφ_cont.measurable
            (fun u ↦ abs_le.mp (hφ_bdd u)) k _)
        have h_pt (z : Fin m → ℝ) :
            Tendsto (fun r : ℕ ↦ mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) k φ
              (Function.update (yseq r) ⟨k, hk⟩
                (yseq r ⟨k, hk⟩ + Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹) • z)))
              atTop (𝓝 (φ y)) := by
          refine tendsto_mollifyPrefix_zero hφ_cont hφ_bdd k _ y ?_
          rw [tendsto_pi_nhds]
          intro j
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk
            simp only [Function.update_self]
            have hinv : Tendsto (fun r : ℕ ↦ (((r + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
                (tendsto_add_atTop_nat 1))
            have hsq : Tendsto (fun r : ℕ ↦ Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
              simpa only [Function.comp_def, Real.sqrt_zero] using
                (Real.continuous_sqrt.tendsto 0).comp hinv
            have hsmul : Tendsto (fun r : ℕ ↦ Real.sqrt (((r + 1 : ℕ) : ℝ)⁻¹) • z)
                atTop (𝓝 0) := by
              simpa only [zero_smul] using hsq.smul_const z
            simpa only [add_zero] using ((tendsto_pi_nhds.mp hy) ⟨k, hk⟩).add hsmul
          · simp only [Function.update_of_ne hjk]
            exact (tendsto_pi_nhds.mp hy) j
        have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ B) h_aesm
          (integrable_const B) h_dom (.of_forall h_pt)
        simpa only [integral_const, probReal_univ, one_smul] using hdct
      · exact tendsto_mollifyPrefix_zero hφ_cont hφ_bdd k yseq y hy

/-! ### 5. Proof of the Budhiraja–Dupuis Variational Representation -/

/-- **Budhiraja–Dupuis Variational Representation** (proved directly under standard Lean axioms):
for every bounded Borel measurable functional `F` on `C([0, T], ℝ^m)`,
`-log E[exp(-F(B))] = sInf { E[(1/2) ∫_0^T ‖v(s)‖^2 ds + F(B^v)] | v ∈ A_b }`. -/
theorem budhiraja_dupuis_variational_representation_proof
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hℱ : SatisfiesUsualConditions ℱ P)
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (_hP_prob : IsProbabilityMeasure P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ≥0)
    {F : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F)
    (hF_bdd : ∃ C : ℝ, ∀ w, |F w| ≤ C) :
    -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) =
      sInf ((fun v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) ↦
        ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          F (continuousPathOnIcc T
            (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω)) ∂P) ''
        {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨C₀, hF_bdd0⟩ := hF_bdd
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hF_bddC (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) : |F w| ≤ C :=
    (hF_bdd0 w).trans (le_max_left _ _)
  let J : (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) → ℝ := fun v ↦
    ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
      F (continuousPathOnIcc T
        (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω)) ∂P
  let adm : Set (ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :=
    {v | ∃ N : ℝ, 0 ≤ N ∧ IsBoundedPredictableControl ℱ P m T N v}
  have h0_adm : (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) ∈ adm := by
    refine ⟨0, le_rfl, fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ MemLp.zero,
      .of_forall fun _ ↦ by simp⟩
  have hS_ne : (J '' adm).Nonempty := ⟨J 0, 0, h0_adm, rfl⟩
  have hlb : ∀ x ∈ J '' adm,
      -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) ≤ x := by
    rintro _ ⟨v, ⟨N, _, hv⟩, rfl⟩
    exact budhiraja_dupuis_lower_bound hℱ hB hB_cont hF_meas hF_bddC hv
  have hS_bdd : BddBelow (J '' adm) := ⟨_, hlb⟩
  refine le_antisymm (le_csInf hS_ne hlb) ?_
  -- Upper bound: check `T = 0`, `C = 0`, and the main case `0 < T ∧ 0 < C`.
  have hB0_ae : ∀ᵐ ω ∂P, ∀ k : Fin m, B k 0 ω = 0 := by
    rw [ae_all_iff]
    intro k
    have hlaw : HasLaw (B k 0) (Measure.dirac (0 : ℝ)) P := by
      simpa only [gaussianReal_zero_var] using (hB.2.1 k).hasLaw_eval 0
    have hprob : P {ω | B k 0 ω ≠ 0} = 0 := by
      have h1 : P (B k 0 ⁻¹' {(0 : ℝ)}ᶜ) = (P.map (B k 0)) {(0 : ℝ)}ᶜ :=
        (Measure.map_apply (((hB.coord_isFilteredPreBrownianReal k).adapted 0).mono (ℱ.le 0) le_rfl)
          (measurableSet_singleton (0 : ℝ)).compl).symm
      rw [show {ω | B k 0 ω ≠ 0} = B k 0 ⁻¹' {(0 : ℝ)}ᶜ from rfl, h1, hlaw.map_eq,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
      simp
    exact ae_iff.mpr hprob
  by_cases hT0 : T = 0
  · subst hT0
    have hpath0 : ∀ᵐ ω ∂P, continuousPathOnIcc 0 B ω = 0 := by
      filter_upwards [ae_all_iff.mpr hB_cont, hB0_ae] with ω hωc hω0
      ext t k
      have ht0 : t.1 = 0 := le_antisymm t.2.2 bot_le
      rw [continuousPathOnIcc_apply_of_continuous 0 hωc]
      simp [ht0, hω0 k]
    have hJ0_eq : J 0 = F 0 := by
      have h0drift : (fun k : Fin m ↦ girsanovDrift (B k)
          (fun s ω' ↦ if s ≤ (0 : ℝ≥0) then
            -((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) s ω') k else 0) 0) = B := by
        ext k t ω'
        rw [show (fun s (ω'' : Ω) ↦ if s ≤ (0 : ℝ≥0) then
            -((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) s ω'') k else 0) = 0 from by ext s _; simp,
          girsanovDrift_zero_drift]
      dsimp only [J]
      rw [h0drift]
      have hcongr : ∫ ω, ((1 / 2 : ℝ) *
            (∫ s in Set.Icc (0 : ℝ≥0) 0,
              ‖(0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) s ω‖ ^ 2 ∂nnvolume) +
            F (continuousPathOnIcc 0 B ω)) ∂P = ∫ _ω, F 0 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpath0] with ω hω
        simp [hω]
      rw [hcongr, integral_const, probReal_univ, one_smul]
    have hLHS_eq : -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc 0 B ω)) ∂P) = F 0 := by
      have hcongr : ∫ ω, Real.exp (-F (continuousPathOnIcc 0 B ω)) ∂P =
          ∫ _ω, Real.exp (-F 0) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpath0] with ω hω
        rw [hω]
      rw [hcongr, integral_const, probReal_univ, one_smul, Real.log_exp, neg_neg]
    rw [hLHS_eq, ← hJ0_eq]
    exact csInf_le hS_bdd ⟨0, h0_adm, rfl⟩
  have hT : 0 < T := pos_iff_ne_zero.mpr hT0
  by_cases hC0 : C = 0
  · have hF0 (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) : F w = 0 := by
      have h := hF_bddC w; rw [hC0] at h; exact abs_nonpos_iff.mp h
    have hJ0 : J 0 = 0 := by simp [J, hF0]
    have hLHS : -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) = 0 := by
      simp [hF0]
    calc sInf (J '' adm)
        ≤ J 0 := csInf_le hS_bdd ⟨0, h0_adm, rfl⟩
      _ = 0 := hJ0
      _ = -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) := hLHS.symm
  have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  -- Main case: `0 < T` and `0 < C`. Prove `sInf (J '' adm) ≤ LHS + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let α : ℝ := 8 * C / ε
  have hα : 0 < α := by positivity
  let M_scale : ℝ := max (Real.exp (2 * C * α)) (Real.exp (2 * C))
  have hM_pos : 0 < M_scale := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  let η : ℝ := ε / (12 * M_scale)
  have hη : 0 < η := by positivity
  have hB_meas : Measurable (continuousPathOnIcc T B) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (hB.coord_isFilteredPreBrownianReal k).adapted) hB_cont
  -- Step 1: continuous bounded approximation `F₁`.
  obtain ⟨F₁, hF₁_cont, hF₁_bdd, hstep1⟩ :=
    exists_continuous_bounded_L1_approx hℱ hB hB_cont hF_meas hC hF_bddC hη
  -- Step 2: piecewise-linear cylindrical approximation `F₂ = F₁ ∘ interp_n ∘ Δ`.
  have hstep2_tend : Tendsto (fun n : ℕ ↦
      ∫ ω, |F₁ (continuousPathOnIcc T B ω) -
        F₁ (piecewiseLinearPath T (n + 1)
          (pathIncrements T (n + 1) (Nat.succ_pos n) (continuousPathOnIcc T B ω)))| ∂P)
      atTop (𝓝 0) := by
    have haesm (n : ℕ) : AEStronglyMeasurable (fun ω ↦
        |F₁ (continuousPathOnIcc T B ω) -
          F₁ (piecewiseLinearPath T (n + 1)
            (pathIncrements T (n + 1) (Nat.succ_pos n) (continuousPathOnIcc T B ω)))|) P :=
      (continuous_abs.measurable.comp ((hF₁_cont.measurable.comp hB_meas).sub
        ((hF₁_cont.comp ((continuous_piecewiseLinearPath T (n + 1)).comp
          (continuous_pathIncrements T (n + 1) (Nat.succ_pos n)))).measurable.comp
          hB_meas))).aestronglyMeasurable
    have hdom (n : ℕ) : ∀ᵐ ω ∂P,
        ‖|F₁ (continuousPathOnIcc T B ω) -
          F₁ (piecewiseLinearPath T (n + 1)
            (pathIncrements T (n + 1) (Nat.succ_pos n) (continuousPathOnIcc T B ω)))|‖ ≤
          2 * C := .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      calc _ ≤ |F₁ _| + |F₁ _| := abs_sub _ _
        _ ≤ C + C := add_le_add (hF₁_bdd _) (hF₁_bdd _)
        _ = 2 * C := by ring
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        |F₁ (continuousPathOnIcc T B ω) -
          F₁ (piecewiseLinearPath T (n + 1)
            (pathIncrements T (n + 1) (Nat.succ_pos n) (continuousPathOnIcc T B ω)))|)
        atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr hB_cont, hB0_ae] with ω hωc hω0
      have hw0 : continuousPathOnIcc T B ω ⟨0, bot_le, bot_le⟩ = 0 := by
        ext k; rw [continuousPathOnIcc_apply_of_continuous T hωc]; exact hω0 k
      have htw := tendsto_piecewiseLinearPath_pathIncrements hT (continuousPathOnIcc T B ω) hw0
      have htF := (hF₁_cont.continuousAt.tendsto.comp htw)
      have hsub : Tendsto (fun n : ℕ ↦ F₁ (continuousPathOnIcc T B ω) -
          F₁ (piecewiseLinearPath T (n + 1)
            (pathIncrements T (n + 1) (Nat.succ_pos n) (continuousPathOnIcc T B ω))))
          atTop (𝓝 0) := by
        simpa only [Function.comp_apply, sub_self] using
          (tendsto_const_nhds (x := F₁ (continuousPathOnIcc T B ω))).sub htF
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hsub
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C) haesm (integrable_const _) hdom hpt
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hstep2_tend) η hη
  let n : ℕ := n₀ + 1
  have hn : 0 < n := Nat.succ_pos n₀
  have hstep2 : ∫ ω, |F₁ (continuousPathOnIcc T B ω) -
      F₁ (piecewiseLinearPath T n (pathIncrements T n hn (continuousPathOnIcc T B ω)))| ∂P ≤ η := by
    have h := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    exact h.le
  -- Step 3: vanishing heat mollification of `g := F₁ ∘ piecewiseLinearPath T n`.
  let g : (Fin n → Fin m → ℝ) → ℝ := fun y ↦ F₁ (piecewiseLinearPath T n y)
  have hg_cont : Continuous g := hF₁_cont.comp (continuous_piecewiseLinearPath T n)
  have hg_bdd (y : Fin n → Fin m → ℝ) : |g y| ≤ C := hF₁_bdd _
  let φ : (Fin n → Fin m → ℝ) → ℝ := fun y ↦ Real.exp (-g y)
  have hφ_cont : Continuous φ := Real.continuous_exp.comp hg_cont.neg
  have hφ_b (y : Fin n → Fin m → ℝ) : Real.exp (-C) ≤ φ y ∧ φ y ≤ Real.exp C := by
    have ⟨h1, h2⟩ := abs_le.mp (hg_bdd y)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hφ_abs (y : Fin n → Fin m → ℝ) : |φ y| ≤ Real.exp C := by
    rw [abs_of_pos (Real.exp_pos _)]; exact (hφ_b y).2
  let h : ℝ := (T : ℝ) / (n : ℝ)
  have hh : 0 < h := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hn)
  let gr (r : ℕ) (y : Fin n → Fin m → ℝ) : ℝ :=
    -Real.log (cylPhi m n h (((r + 1 : ℕ) : ℝ)⁻¹) φ n y)
  have hgr_m (r : ℕ) : Measurable (gr r) :=
    (Real.measurable_log.comp (cylPhi_measurable hh (by positivity) hφ_cont.measurable n)).neg
  have hgr_b (r : ℕ) (y : Fin n → Fin m → ℝ) : |gr r y| ≤ C := by
    have hδr : (0 : ℝ) < (((r + 1 : ℕ) : ℝ)⁻¹) := by positivity
    have ⟨hlo, hhi⟩ := cylPhi_bounds hh hδr hφ_cont.measurable hφ_b n y
    have hpos : 0 < cylPhi m n h (((r + 1 : ℕ) : ℝ)⁻¹) φ n y := (Real.exp_pos _).trans_le hlo
    have h1 : -C ≤ Real.log (cylPhi m n h (((r + 1 : ℕ) : ℝ)⁻¹) φ n y) := by
      rw [← Real.log_exp (-C)]; exact Real.log_le_log (Real.exp_pos _) hlo
    have h2 : Real.log (cylPhi m n h (((r + 1 : ℕ) : ℝ)⁻¹) φ n y) ≤ C := by
      rw [← Real.log_exp C]; exact Real.log_le_log hpos hhi
    rw [abs_le]; exact ⟨by dsimp only [gr]; linarith, by dsimp only [gr]; linarith⟩
  have hstep3_tend : Tendsto (fun r : ℕ ↦
      ∫ ω, |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
        gr r (pathIncrements T n hn (continuousPathOnIcc T B ω))| ∂P)
      atTop (𝓝 0) := by
    have hΔ_meas : Measurable (fun ω ↦ pathIncrements T n hn (continuousPathOnIcc T B ω)) :=
      (continuous_pathIncrements T n hn).measurable.comp hB_meas
    have haesm (r : ℕ) : AEStronglyMeasurable (fun ω ↦
        |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
          gr r (pathIncrements T n hn (continuousPathOnIcc T B ω))|) P :=
      (continuous_abs.measurable.comp ((hg_cont.measurable.comp hΔ_meas).sub
        ((hgr_m r).comp hΔ_meas))).aestronglyMeasurable
    have hdom (r : ℕ) : ∀ᵐ ω ∂P,
        ‖|g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
          gr r (pathIncrements T n hn (continuousPathOnIcc T B ω))|‖ ≤ 2 * C :=
      .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        calc _ ≤ |g _| + |gr r _| := abs_sub _ _
          _ ≤ C + C := add_le_add (hg_bdd _) (hgr_b r _)
          _ = 2 * C := by ring
    have hpt (ω : Ω) : Tendsto (fun r : ℕ ↦
        |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
          gr r (pathIncrements T n hn (continuousPathOnIcc T B ω))|) atTop (𝓝 0) := by
      let y := pathIncrements T n hn (continuousPathOnIcc T B ω)
      have hφ_t : Tendsto (fun r : ℕ ↦ cylPhi m n h (((r + 1 : ℕ) : ℝ)⁻¹) φ n y)
          atTop (𝓝 (φ y)) := by
        have heq (r : ℕ) : cylPhi m n h (((r + 1 : ℕ) : ℝ)⁻¹) φ n y =
            mollifyPrefix m n (((r + 1 : ℕ) : ℝ)⁻¹) n φ y := by
          rw [cylPhi_n]
        simp_rw [heq]
        exact tendsto_mollifyPrefix_zero hφ_cont hφ_abs n (fun _ ↦ y) y tendsto_const_nhds
      have hgr_t : Tendsto (fun r : ℕ ↦ gr r y) atTop (𝓝 (g y)) := by
        have hlog := ((Real.continuousAt_log (Real.exp_pos (-g y)).ne').tendsto.comp hφ_t).neg
        simpa only [Function.comp_apply, φ, Real.log_exp, neg_neg] using hlog
      have hsub : Tendsto (fun r : ℕ ↦ g y - gr r y) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := g y)).sub hgr_t
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hsub
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C) haesm (integrable_const _) hdom
        (.of_forall hpt)
  obtain ⟨r₀, hr₀⟩ := (Metric.tendsto_atTop.mp hstep3_tend) η hη
  let δ : ℝ := (((r₀ + 1 : ℕ) : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hstep3 : ∫ ω, |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
      gr r₀ (pathIncrements T n hn (continuousPathOnIcc T B ω))| ∂P ≤ η := by
    have h := hr₀ r₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    exact h.le
  -- Step 4: invoke `exists_control_for_mollified_cylindrical` and transfer via Gibbs inequality.
  obtain ⟨hgδ_m, hgδ_b, N, v, hN_nn, hv_ctrl, henergy_bd, hexact⟩ :=
    exists_control_for_mollified_cylindrical hℱ hn hT hB hB_cont hδ hC hg_cont.measurable hg_bdd
  let G : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun w ↦ gr r₀ (pathIncrements T n hn w)
  have hG_meas : Measurable G := hgδ_m.comp (continuous_pathIncrements T n hn).measurable
  have hG_bdd (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) : |G w| ≤ C := hgδ_b _
  have hint_FG : Integrable (fun ω ↦
      |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp
      ((hF_meas.comp hB_meas).sub (hG_meas.comp hB_meas))).aestronglyMeasurable
      (2 * C) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (F (continuousPathOnIcc T B ω)) (G (continuousPathOnIcc T B ω)),
          hF_bddC (continuousPathOnIcc T B ω), hG_bdd (continuousPathOnIcc T B ω)])
  have hL1_FG : ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P ≤
      3 * η := by
    have hΔ_meas : Measurable (fun ω ↦ pathIncrements T n hn (continuousPathOnIcc T B ω)) :=
      (continuous_pathIncrements T n hn).measurable.comp hB_meas
    have hint1 : Integrable (fun ω ↦
        |F (continuousPathOnIcc T B ω) - F₁ (continuousPathOnIcc T B ω)|) P :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hF_meas.comp hB_meas).sub (hF₁_cont.measurable.comp hB_meas))).aestronglyMeasurable
        (2 * C) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (F (continuousPathOnIcc T B ω)) (F₁ (continuousPathOnIcc T B ω)),
            hF_bddC (continuousPathOnIcc T B ω), hF₁_bdd (continuousPathOnIcc T B ω)])
    have hint2 : Integrable (fun ω ↦
        |F₁ (continuousPathOnIcc T B ω) -
          g (pathIncrements T n hn (continuousPathOnIcc T B ω))|) P :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hF₁_cont.measurable.comp hB_meas).sub
          (hg_cont.measurable.comp hΔ_meas))).aestronglyMeasurable
        (2 * C) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (F₁ (continuousPathOnIcc T B ω))
              (g (pathIncrements T n hn (continuousPathOnIcc T B ω))),
            hF₁_bdd (continuousPathOnIcc T B ω),
            hg_bdd (pathIncrements T n hn (continuousPathOnIcc T B ω))])
    have hint3 : Integrable (fun ω ↦
        |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
          G (continuousPathOnIcc T B ω)|) P :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hg_cont.measurable.comp hΔ_meas).sub (hG_meas.comp hB_meas))).aestronglyMeasurable
        (2 * C) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (g (pathIncrements T n hn (continuousPathOnIcc T B ω)))
              (G (continuousPathOnIcc T B ω)),
            hg_bdd (pathIncrements T n hn (continuousPathOnIcc T B ω)),
            hG_bdd (continuousPathOnIcc T B ω)])
    have hint12 : Integrable (fun ω ↦
        |F (continuousPathOnIcc T B ω) - F₁ (continuousPathOnIcc T B ω)| +
          |F₁ (continuousPathOnIcc T B ω) -
            g (pathIncrements T n hn (continuousPathOnIcc T B ω))|) P :=
      hint1.add hint2
    calc ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P
        ≤ ∫ ω, (|F (continuousPathOnIcc T B ω) - F₁ (continuousPathOnIcc T B ω)| +
            |F₁ (continuousPathOnIcc T B ω) -
              g (pathIncrements T n hn (continuousPathOnIcc T B ω))| +
            |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
              G (continuousPathOnIcc T B ω)|) ∂P := by
          refine integral_mono hint_FG (hint12.add hint3) fun ω ↦ ?_
          have h1 := abs_sub_le (F (continuousPathOnIcc T B ω))
            (F₁ (continuousPathOnIcc T B ω)) (G (continuousPathOnIcc T B ω))
          have h2 := abs_sub_le (F₁ (continuousPathOnIcc T B ω))
            (g (pathIncrements T n hn (continuousPathOnIcc T B ω)))
            (G (continuousPathOnIcc T B ω))
          linarith
      _ = (∫ ω, |F (continuousPathOnIcc T B ω) - F₁ (continuousPathOnIcc T B ω)| ∂P) +
          (∫ ω, |F₁ (continuousPathOnIcc T B ω) -
            g (pathIncrements T n hn (continuousPathOnIcc T B ω))| ∂P) +
          (∫ ω, |g (pathIncrements T n hn (continuousPathOnIcc T B ω)) -
            G (continuousPathOnIcc T B ω)| ∂P) := by
          rw [integral_add hint12 hint3, integral_add hint1 hint2]
      _ ≤ η + η + η := add_le_add (add_le_add hstep1 hstep2) hstep3
      _ = 3 * η := by ring
  -- Transfer the log-Laplace functional from `G` to `F`.
  have hlog_diff :
      -Real.log (∫ ω, Real.exp (-G (continuousPathOnIcc T B ω)) ∂P) ≤
        -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) + ε / 4 := by
    have hE_int (H : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ)
        (hH_m : Measurable H) (hH_b : ∀ w, |H w| ≤ C) :
        Integrable (fun ω ↦ Real.exp (-H (continuousPathOnIcc T B ω))) P :=
      Integrable.of_bound (Real.measurable_exp.comp (hH_m.comp hB_meas).neg).aestronglyMeasurable
        (Real.exp C) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr
            (by linarith [(abs_le.mp (hH_b (continuousPathOnIcc T B ω))).1]))
    have hE_lo (H : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) → ℝ)
        (hH_m : Measurable H) (hH_b : ∀ w, |H w| ≤ C) :
        Real.exp (-C) ≤ ∫ ω, Real.exp (-H (continuousPathOnIcc T B ω)) ∂P := by
      calc Real.exp (-C) = ∫ _ω, Real.exp (-C) ∂P := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ _ := integral_mono (integrable_const _) (hE_int H hH_m hH_b) fun ω ↦
            Real.exp_le_exp.mpr
              (by linarith [(abs_le.mp (hH_b (continuousPathOnIcc T B ω))).2])
    have habs_int :
        |(∫ ω, Real.exp (-G (continuousPathOnIcc T B ω)) ∂P) -
          (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P)| ≤
        Real.exp C * ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P := by
      rw [← integral_sub (hE_int G hG_meas hG_bdd) (hE_int F hF_meas hF_bddC),
        ← integral_const_mul]
      calc |∫ ω, (Real.exp (-G (continuousPathOnIcc T B ω)) -
              Real.exp (-F (continuousPathOnIcc T B ω))) ∂P|
          ≤ ∫ ω, |Real.exp (-G (continuousPathOnIcc T B ω)) -
              Real.exp (-F (continuousPathOnIcc T B ω))| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (Real.exp C *
              |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)|) ∂P := by
            refine integral_mono
              ((hE_int G hG_meas hG_bdd).sub (hE_int F hF_meas hF_bddC)).abs
              (hint_FG.const_mul (Real.exp C))
              fun ω ↦ by
                simpa only [abs_sub_comm (G _)] using
                  abs_exp_neg_sub_exp_neg_le (hG_bdd _) (hF_bddC _)
    have hlog_bd := abs_log_sub_log_le (Real.exp_pos (-C))
      (hE_lo G hG_meas hG_bdd) (hE_lo F hF_meas hF_bddC)
    have hinv_exp : (Real.exp (-C))⁻¹ = Real.exp C := by rw [Real.exp_neg, inv_inv]
    rw [hinv_exp] at hlog_bd
    have hbound : |Real.log (∫ ω, Real.exp (-G (continuousPathOnIcc T B ω)) ∂P) -
        Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P)| ≤ ε / 4 := by
      calc _ ≤ Real.exp C * |(∫ ω, Real.exp (-G (continuousPathOnIcc T B ω)) ∂P) -
              (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P)| := hlog_bd
        _ ≤ Real.exp C * (Real.exp C *
              ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P) :=
            mul_le_mul_of_nonneg_left habs_int (Real.exp_pos _).le
        _ = Real.exp (2 * C) *
              ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ M_scale * (3 * η) :=
            mul_le_mul (le_max_right _ _) hL1_FG
              (integral_nonneg fun _ ↦ abs_nonneg _) hM_pos.le
        _ = ε / 4 := by dsimp only [η]; field_simp [hM_pos.ne']; ring
    linarith [(abs_le.mp hbound).1]
  -- Transfer `F(B^v) - G(B^v)` using `gibbs_entropy_transfer`.
  have hgibbs := gibbs_entropy_transfer hℱ hB hB_cont hF_meas hG_meas hC hF_bddC hG_bdd hα hv_ctrl
  have hgibbs_le :
      ∫ ω, |F (continuousPathOnIcc T
          (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω) -
        G (continuousPathOnIcc T
          (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω)| ∂P ≤
      ε / 2 := by
    have hterm1 : (1 / α) *
        ((1 / 2 : ℝ) * ∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P) ≤ ε / 4 := by
      calc _ ≤ (1 / α) * (2 * C) :=
            mul_le_mul_of_nonneg_left henergy_bd (by positivity)
        _ = ε / 4 := by dsimp only [α]; field_simp [hC_pos.ne', hε.ne']; ring
    have hterm2 : Real.exp (2 * C * α) *
        ∫ ω, |F (continuousPathOnIcc T B ω) - G (continuousPathOnIcc T B ω)| ∂P ≤ ε / 4 := by
      calc _ ≤ M_scale * (3 * η) :=
            mul_le_mul (le_max_left _ _) hL1_FG
              (integral_nonneg fun _ ↦ abs_nonneg _) hM_pos.le
        _ = ε / 4 := by dsimp only [η]; field_simp [hM_pos.ne']; ring
    linarith
  -- Conclude `J v ≤ LHS + ε` and `sInf (J '' adm) ≤ J v`.
  let Btilde : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T
  have hBt_meas : Measurable (continuousPathOnIcc T Btilde) :=
    measurable_continuousPathOnIcc hℱ T
      (fun k ↦ (stronglyAdapted_girsanovDrift
        ((hB.coord_isFilteredPreBrownianReal k).adapted.stronglyAdapted)
        (brownianIntegrable_stoppedControl
          hv_ctrl k).locallyBrownianIntegrable.isStronglyPredictable T).adapted)
      (fun k ↦ ae_continuous_girsanovDrift (hB_cont k)
        (brownianIntegrable_stoppedControl hv_ctrl k).locallyBrownianIntegrable T)
  have hE_en_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume)) P := by
    have hQV_eq := multiItoQuadVar_stoppedControl_ae_eq hv_ctrl
    have hQV_sm : StronglyMeasurable (multiItoQuadVar
        (fun k s ω ↦ if s ≤ T then -v s ω k else 0) T) :=
      ((isStronglyPredictable_multiItoQuadVar fun k ↦
        (brownianIntegrable_stoppedControl
          hv_ctrl k).locallyBrownianIntegrable.isStronglyPredictable).stronglyAdapted T).mono
        (ℱ.le T)
    refine (Integrable.of_bound (hQV_sm.aestronglyMeasurable.congr hQV_eq) N ?_).const_mul _
    filter_upwards [hv_ctrl.ae_energy_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hω
  have hFBt_int : Integrable (fun ω ↦ F (continuousPathOnIcc T Btilde ω)) P :=
    Integrable.of_bound (hF_meas.comp hBt_meas).aestronglyMeasurable C
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bddC _)
  have hGBt_int : Integrable (fun ω ↦ G (continuousPathOnIcc T Btilde ω)) P :=
    Integrable.of_bound (hG_meas.comp hBt_meas).aestronglyMeasurable C
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hG_bdd _)
  have hJv_le : J v ≤ -Real.log (∫ ω, Real.exp (-F (continuousPathOnIcc T B ω)) ∂P) + ε := by
    have hsub_le : ∫ ω, F (continuousPathOnIcc T Btilde ω) ∂P -
        ∫ ω, G (continuousPathOnIcc T Btilde ω) ∂P ≤
        ∫ ω, |F (continuousPathOnIcc T Btilde ω) - G (continuousPathOnIcc T Btilde ω)| ∂P := by
      rw [← integral_sub hFBt_int hGBt_int]
      exact integral_mono (hFBt_int.sub hGBt_int) (hFBt_int.sub hGBt_int).abs
        fun ω ↦ le_abs_self _
    have hJv_eq : J v =
        (∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          G (continuousPathOnIcc T Btilde ω)) ∂P) +
        (∫ ω, F (continuousPathOnIcc T Btilde ω) ∂P -
          ∫ ω, G (continuousPathOnIcc T Btilde ω) ∂P) := by
      dsimp only [J]
      rw [integral_add hE_en_int hFBt_int, integral_add hE_en_int hGBt_int]
      ring
    rw [hJv_eq, hexact]
    linarith [hlog_diff, hgibbs_le, hsub_le]
  exact (csInf_le hS_bdd ⟨v, ⟨N, hN_nn, hv_ctrl⟩, rfl⟩).trans hJv_le

end PaperLib
