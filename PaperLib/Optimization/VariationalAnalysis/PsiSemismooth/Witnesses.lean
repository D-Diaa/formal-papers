module

public import PaperLib.Optimization.VariationalAnalysis.PsiSemismooth.Calculus

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Non-Vacuity and Sharpness Witnesses for $\Psi$-Semismoothness

Concrete one-dimensional positive and sharpness benchmarks for $\Psi$-semismoothness:

1. **Nonsmooth Lipschitz benchmark**: `absGenDeriv`, `isPsiSemismoothOn_abs` ($x \mapsto |x|$ is
   `absGenDeriv`-semismooth everywhere on $\mathbb{R}$), and `not_differentiableAt_abs_zero`.
2. **Discontinuous-oracle pointwise vs domain sharpness**: `piecewiseSqGenDeriv`,
   `isPsiSemismoothAt_sq_piecewise_zero` ($x \mapsto x^2$ is `piecewiseSqGenDeriv`-semismooth at
   $0$), and `not_isPsiSemismoothOn_sq_piecewise` (failing at $x = 1$).
3. **Frozen-Jacobian pointwise vs domain sharpness**: `frozenNewtonSq`,
   `isPsiSemismoothAt_sq_frozenNewton_zero` ($x \mapsto x^2$ is `frozenNewtonSq`-semismooth at $0$),
   and `not_isPsiSemismoothOn_sq_frozenNewton` (failing at $x = 1$).

## Main declarations

- `VariationalAnalysis.absGenDeriv`, `VariationalAnalysis.isPsiSemismoothOn_abs`,
  `VariationalAnalysis.not_differentiableAt_abs_zero`.
- `VariationalAnalysis.piecewiseSqGenDeriv`,
  `VariationalAnalysis.isPsiSemismoothAt_sq_piecewise_zero`,
  `VariationalAnalysis.not_isPsiSemismoothOn_sq_piecewise`.
- `VariationalAnalysis.frozenNewtonSq`,
  `VariationalAnalysis.isPsiSemismoothAt_sq_frozenNewton_zero`,
  `VariationalAnalysis.not_isPsiSemismoothOn_sq_frozenNewton`.
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap
open scoped Topology

namespace VariationalAnalysis

/-- Nonsmooth Clarke-subdifferential correspondence for `abs : ℝ → ℝ`. -/
noncomputable def absGenDeriv (u : ℝ) : Set (ℝ →L[ℝ] ℝ) :=
  if 0 < u then {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)}
  else if u < 0 then {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-1 : ℝ)}
  else {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c | c ∈ Set.Icc (-1 : ℝ) 1}

@[simp]
theorem absGenDeriv_of_pos {u : ℝ} (hu : 0 < u) :
    absGenDeriv u = {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)} := by
  simp [absGenDeriv, hu]

@[simp]
theorem absGenDeriv_of_neg {u : ℝ} (hu : u < 0) :
    absGenDeriv u = {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-1 : ℝ)} := by
  simp [absGenDeriv, hu, not_lt.2 hu.le]

@[simp]
theorem absGenDeriv_zero :
    absGenDeriv 0 =
      {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c | c ∈ Set.Icc (-1 : ℝ) 1} := by
  simp [absGenDeriv]

/-- Non-vacuity witness 1: `abs : ℝ → ℝ` is `absGenDeriv`-semismooth everywhere on `ℝ` while
failing classical differentiability at `0`. -/
theorem isPsiSemismoothOn_abs :
    IsPsiSemismoothOn (abs : ℝ → ℝ) absGenDeriv Set.univ := by
  intro x _
  refine ⟨mem_univ x, Filter.univ_mem' fun u ↦ ?_, ⟨univ, univ_mem, 1, fun u _ A hA ↦ ?_⟩,
    fun ε hε ↦ ?_⟩
  · dsimp [absGenDeriv]; split_ifs
    · exact singleton_nonempty _
    · exact singleton_nonempty _
    · exact ⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  · dsimp [absGenDeriv] at hA; split_ifs at hA
    · rcases hA with rfl; simp
    · rcases hA with rfl; simp
    · rcases hA with ⟨c, hc, rfl⟩
      rw [ContinuousLinearMap.norm_smulRight_apply]
      simpa [Real.norm_eq_abs, abs_le] using hc
  · by_cases hx0 : x = 0
    · subst hx0
      filter_upwards [self_mem_nhdsWithin] with u hu A hA
      have hu0 : u ≠ 0 := hu.2
      dsimp [absGenDeriv] at hA; split_ifs at hA with hpos hneg
      · rcases hA with rfl
        rw [abs_of_pos hpos, abs_zero, sub_zero]
        simp [mul_nonneg hε.le (abs_nonneg u)]
      · rcases hA with rfl
        rw [abs_of_neg hneg, abs_zero, sub_zero]
        simp [mul_nonneg hε.le (abs_nonneg u)]
      · exact False.elim (hu0 (le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)))
    · rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx_neg)] with u hu A hA
        dsimp [absGenDeriv] at hA; split_ifs at hA with hpos hneg
        · linarith [show u < 0 from hu]
        · rcases hA with rfl
          rw [abs_of_neg hu, abs_of_neg hx_neg]
          have h0 : -u - -x - (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-1)) (u - x) =
              0 := by
            simp; ring
          rw [h0, norm_zero]
          exact mul_nonneg hε.le (norm_nonneg (u - x))
        · exact False.elim (hneg hu)
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos)] with u hu A hA
        dsimp [absGenDeriv] at hA; split_ifs at hA with hpos hneg
        · rcases hA with rfl
          rw [abs_of_pos hu, abs_of_pos hx_pos]
          have h0 : u - x - (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 1) (u - x) = 0 := by
            simp
          rw [h0, norm_zero]
          exact mul_nonneg hε.le (norm_nonneg (u - x))
        · exact False.elim (hpos hu)
        · exact False.elim (hpos hu)

/-- Non-differentiability of `abs` at `0`. -/
theorem not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  _root_.not_differentiableAt_abs_zero

/-- Discontinuous generalized derivative for `x^2` that equals `0` at `0` and `-2x` away from
`0`. -/
noncomputable def piecewiseSqGenDeriv (u : ℝ) : Set (ℝ →L[ℝ] ℝ) :=
  if u = 0 then {0} else {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * u)}

@[simp]
theorem piecewiseSqGenDeriv_zero : piecewiseSqGenDeriv 0 = {0} := by
  simp [piecewiseSqGenDeriv]

@[simp]
theorem piecewiseSqGenDeriv_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    piecewiseSqGenDeriv u = {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * u)} := by
  simp [piecewiseSqGenDeriv, hu]

/-- Pointwise vs domain sharpness witness: `x ↦ x^2` is `piecewiseSqGenDeriv`-semismooth at `0`
but NOT `piecewiseSqGenDeriv`-semismooth on `ℝ` (failing at every `x ≠ 0`). -/
theorem isPsiSemismoothAt_sq_piecewise_zero :
    IsPsiSemismoothAt (fun x : ℝ ↦ x ^ 2) piecewiseSqGenDeriv Set.univ 0 := by
  refine ⟨mem_univ 0, Filter.univ_mem' fun u ↦ ?_,
    ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, 2, fun u hu A hA ↦ ?_⟩,
    fun ε hε ↦ ?_⟩
  · dsimp [piecewiseSqGenDeriv]; split_ifs <;> exact singleton_nonempty _
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    dsimp [piecewiseSqGenDeriv] at hA; split_ifs at hA
    · rcases hA with rfl; norm_num
    · rcases hA with rfl
      rw [ContinuousLinearMap.norm_smulRight_apply]
      simpa [Real.norm_eq_abs, abs_mul] using by linarith
  · have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε3),
      self_mem_nhdsWithin] with u hu hu_ne A hA
    have hu0 : u ≠ 0 := hu_ne.2
    dsimp [piecewiseSqGenDeriv] at hA; split_ifs at hA with h0
    · exact False.elim (hu0 h0)
    · rcases hA with rfl
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hid : u ^ 2 - (0 : ℝ) ^ 2 -
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * u)) (u - 0) = 3 * u ^ 2 := by
        simp; ring
      rw [hid, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num),
        abs_pow, sq]
      calc 3 * (|u| * |u|) ≤ 3 * ((ε / 3) * |u|) := by gcongr
        _ = ε * |u| := by ring

/-- Failure of `piecewiseSqGenDeriv`-semismoothness of `x ↦ x^2` on `Set.univ`. -/
theorem not_isPsiSemismoothOn_sq_piecewise :
    ¬ IsPsiSemismoothOn (fun x : ℝ ↦ x ^ 2) piecewiseSqGenDeriv Set.univ := by
  intro h
  obtain ⟨_, _, _, hrem⟩ := h 1 (mem_univ 1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hrem 1 zero_lt_one))
  set u : ℝ := 1 + min (r / 2) (1 / 4)
  have hu_pos : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
  have hu_ball : u ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hu_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hu_ne : u ∈ (Set.univ \ {(1 : ℝ)}) :=
    ⟨mem_univ u, fun hEq ↦ by
      have h1 : u = 1 := mem_singleton_iff.1 hEq
      dsimp [u] at h1; linarith⟩
  have hu0 : u ≠ 0 := by dsimp [u]; linarith
  have hmem : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * u) ∈ piecewiseSqGenDeriv u := by
    dsimp [piecewiseSqGenDeriv]; rw [ite_eq_right hu0]; exact mem_singleton _
  have hle := hball hu_ball hu_ne _ hmem
  have hid : u ^ 2 - (1 : ℝ) ^ 2 -
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * u)) (u - 1) =
      (u - 1) * (3 * u + 1) := by
    simp; ring
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hle
  have hu1_pos : 0 < u - 1 := by dsimp [u]; linarith
  have h3u1 : 4 ≤ |3 * u + 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  rw [abs_of_pos hu1_pos] at hle
  nlinarith

/-- Frozen-Jacobian correspondence `u ↦ {0}` (constant zero operator). -/
def frozenNewtonSq (_ : ℝ) : Set (ℝ →L[ℝ] ℝ) := {0}

@[simp]
theorem frozenNewtonSq_apply (u : ℝ) : frozenNewtonSq u = {0} := rfl

/-- Second sharpness witness: `x ↦ x^2` is `frozenNewtonSq`-semismooth at `0` (frozen Newton step
at a zero-derivative solution) while failing `frozenNewtonSq`-semismoothness on `Set.univ`. -/
theorem isPsiSemismoothAt_sq_frozenNewton_zero :
    IsPsiSemismoothAt (fun x : ℝ ↦ x ^ 2) frozenNewtonSq Set.univ 0 := by
  refine ⟨mem_univ 0, Filter.univ_mem' fun _ ↦ singleton_nonempty _,
    ⟨univ, univ_mem, 0, fun _ _ _ hA ↦ by rcases hA with rfl; simp⟩, fun ε hε ↦ ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)] with u hu A hA
  rcases hA with rfl
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_apply,
    Real.norm_eq_abs]
  rw [abs_pow, sq]
  exact mul_le_mul_of_nonneg_right hu.le (abs_nonneg u)

/-- Failure of `frozenNewtonSq`-semismoothness of `x ↦ x^2` on `Set.univ`. -/
theorem not_isPsiSemismoothOn_sq_frozenNewton :
    ¬ IsPsiSemismoothOn (fun x : ℝ ↦ x ^ 2) frozenNewtonSq Set.univ := by
  intro h
  obtain ⟨_, _, _, hrem⟩ := h 1 (mem_univ 1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hrem 1 zero_lt_one))
  set u : ℝ := 1 + min (r / 2) (1 / 4)
  have hu_pos : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
  have hu_ball : u ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hu_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hu_ne : u ∈ (Set.univ \ {(1 : ℝ)}) :=
    ⟨mem_univ u, fun hEq ↦ by
      have h1 : u = 1 := mem_singleton_iff.1 hEq
      dsimp [u] at h1; linarith⟩
  have hle := hball hu_ball hu_ne 0 rfl
  simp only [one_pow, zero_apply, sub_zero, Real.norm_eq_abs] at hle
  have hu1_pos : 0 < u - 1 := by dsimp [u]; linarith
  rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul, abs_of_pos hu1_pos,
    abs_of_pos (by linarith)] at hle
  nlinarith

end VariationalAnalysis
