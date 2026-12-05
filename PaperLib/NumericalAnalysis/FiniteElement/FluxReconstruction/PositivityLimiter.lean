module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zhang–Shu Positivity-Preserving Squeeze Limiter and 1D GLL Cell-Mean Maximum Principle

General finite-node theory of the Zhang–Shu conservative positivity-preserving squeeze limiter,
its uniform high-order accuracy guarantee, the one-dimensional Gauss–Lobatto–Legendre (GLL)
summation-by-parts divergence identity and upwind cell-mean maximum principle (recovering nodal
discontinuous Galerkin and Huynh $g_{\mathrm{DG}}$ flux reconstruction cell-mean evolution),
Bhatnagar–Gross–Krook (BGK) collision relaxation convexity, and strong-stability-preserving
third-order Runge–Kutta (SSP-RK3) positivity preservation.

## Main declarations

* **Weighted nodal mean, extrema, and Zhang–Shu squeeze limiter**: `nodalMean`, `nodalMin`,
  `nodalMax`, `squeezeFactor`, `squeezeLimiter`, with `nodalMin_le`, `le_nodalMax`,
  `exists_eq_nodalMin`, `exists_eq_nodalMax`, `nodalMin_le_nodalMean`, `nodalMean_le_nodalMax`,
  `nodalMean_eq_nodalMin_iff_forall_eq`, and `nodalMean_eq_nodalMax_iff_forall_eq`.
* **Conservation, positivity, and raw-ratio agreement**: `squeezeFactor_nonneg`,
  `squeezeFactor_le_one`, `squeezeFactor_mem_Icc`, `squeezeFactor_eq_one_of_nonneg`,
  `squeezeLimiter_eq_self_of_nonneg`, `squeezeFactor_eq_div_of_neg_min`,
  `nodalMean_squeezeLimiter`, `squeezeLimiter_nonneg`,
  `nodalMin_squeezeLimiter_eq_zero_of_neg_min`, `nodalMin_le_squeezeLimiter`,
  `squeezeLimiter_le_nodalMax`, `nodalMax_squeezeLimiter_le`, `squeezeLimiter_eq_rawRatio`.
* **Uniform high-order accuracy preservation**: `abs_squeezeLimiter_sub_self_le_of_neg_min`,
  `abs_squeezeLimiter_sub_self_le`, `abs_squeezeLimiter_sub_target_le`.
* **GLL symmetry, summation-by-parts, and 1D upwind cell-mean maximum principle**:
  `gaussLobattoUnitNodes_rev`, `gllPhysNodes_rev`, `gllRefWeights_rev`,
  `gllRefWeights_last_eq_zero`, `gllMeanWeights`, `sum_gllMeanWeights`, `gllMeanWeights_pos`,
  `gllMeanWeights_last_eq_zero`, `nodalMean_gllMeanWeights_poly_eq_integral_div`,
  `sum_gllMeanWeights_mul_diffMatrix1D`, `advectionCellMeanStep`,
  `advectionCellMeanStep_mem_Icc`, `advectionCellMeanStep_nonneg`,
  `advectionCellMeanStep_squeezeLimiter_nonneg`, `advectionCellMeanStep_nonneg_iff_cfl`.
* **BGK relaxation, coupled/split advection–relaxation, and SSP-RK3 positivity**:
  `relaxationStep`, `relaxationStep_eq_convex_comb`, `relaxationStep_eq_forwardEulerStep`,
  `relaxationStep_mem_Icc`, `relaxationStep_nonneg`, `relaxationStep_nonneg_iff`,
  `relaxationStep_advectionCellMeanStep_nonneg`, `bgkCellMeanStep`, `bgkCellMeanStep_mem_Icc`,
  `bgkCellMeanStep_nonneg`, `shuOsherRK3_nonneg_of_forwardEuler`, `shuOsherRK3_relaxation_nonneg`,
  `shuOsherRK3_mem_of_convex`, `periodicGllBgkOperator`,
  `nodalMean_forwardEuler_periodicGllBgkOperator`,
  `shuOsherRK3_periodicGllBgk_cellMean_nonneg`,
  `squeezeLimiter_shuOsherRK3_periodicGllBgk_nonneg`.
* **Explicit low-order GLL weights and CFL sharpness counterexample**:
  `gllMeanWeights_one`, `gaussLobattoUnitNodes_two`, `gllMeanWeights_two`,
  `advectionCellMeanStep_p2_cfl_violation_neg`.
-/

public section

open scoped Polynomial
open NumericalAnalysis

namespace PaperLib.NumericalAnalysis.FluxReconstruction

/-! ### Weighted nodal mean, nodal extrema, and Zhang–Shu squeeze limiter -/
section NodalMean
variable {ι : Type*} [Fintype ι]
/-- Weighted nodal mean `∑ i, m i * u i` of `u : ι → ℝ` with quadrature weights `m : ι → ℝ`. -/
def nodalMean (m u : ι → ℝ) : ℝ := ∑ i, m i * u i

theorem nodalMean_def (m : ι → ℝ) : nodalMean m = fun u ↦ ∑ i, m i * u i := by
  unfold nodalMean; rfl

@[grind =] theorem nodalMean_apply (m u : ι → ℝ) : nodalMean m u = ∑ i, m i * u i := by
  unfold nodalMean; rfl

/-- The weighted nodal mean of the zero vector vanishes. -/
@[simp, grind =] theorem nodalMean_zero (m : ι → ℝ) : nodalMean m 0 = 0 := by simp [nodalMean_apply]

/-- Additivity of `nodalMean` in the nodal values. -/
theorem nodalMean_add (m u v : ι → ℝ) : nodalMean m (u + v) = nodalMean m u + nodalMean m v := by
  simp only [nodalMean_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `nodalMean` in the nodal values. -/
theorem nodalMean_sub (m u v : ι → ℝ) : nodalMean m (u - v) = nodalMean m u - nodalMean m v := by
  simp only [nodalMean_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `nodalMean` in the nodal values. -/
theorem nodalMean_smul (m : ι → ℝ) (c : ℝ) (u : ι → ℝ) :
    nodalMean m (c • u) = c * nodalMean m u := by
  simp only [nodalMean_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The weighted nodal mean of a constant function `fun _ ↦ c` equals `(∑ i, m i) * c`. -/
theorem nodalMean_const (m : ι → ℝ) (c : ℝ) : nodalMean m (fun _ ↦ c) = (∑ i, m i) * c := by
  rw [nodalMean_apply, Finset.sum_mul]

/-- For unit-sum quadrature weights `∑ i, m i = 1`, `nodalMean m` reproduces constants. -/
theorem nodalMean_const_of_sum_eq_one {m : ι → ℝ} (hm : ∑ i, m i = 1) (c : ℝ) :
    nodalMean m (fun _ ↦ c) = c := by rw [nodalMean_const, hm, one_mul]

/-- Non-negative quadrature weights preserve pointwise non-negativity under `nodalMean`. -/
theorem nodalMean_nonneg {m u : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ nodalMean m u := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (hu i)
end NodalMean

section SqueezeLimiterDefs
variable {ι : Type*} [Fintype ι] [Nonempty ι]
/-- Nodal minimum `min_i u_i` over a nonempty finite node index type `ι`. -/
noncomputable def nodalMin (u : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty u

theorem nodalMin_def :
    (nodalMin (ι := ι)) = fun u ↦ Finset.univ.inf' Finset.univ_nonempty u := by
  unfold nodalMin; rfl

@[grind =] theorem nodalMin_apply (u : ι → ℝ) :
    nodalMin u = Finset.univ.inf' Finset.univ_nonempty u := by
  unfold nodalMin; rfl

/-- Nodal maximum `max_i u_i` over a nonempty finite node index type `ι`. -/
noncomputable def nodalMax (u : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty u

theorem nodalMax_def :
    (nodalMax (ι := ι)) = fun u ↦ Finset.univ.sup' Finset.univ_nonempty u := by
  unfold nodalMax; rfl

@[grind =] theorem nodalMax_apply (u : ι → ℝ) :
    nodalMax u = Finset.univ.sup' Finset.univ_nonempty u := by
  unfold nodalMax; rfl

/-- Zhang–Shu squeeze factor `θ ∈ [0, 1]`, equal to `1` when `nodalMean m u = nodalMin u` and
`min (|nodalMean m u / (nodalMean m u - nodalMin u)|) 1` otherwise. -/
noncomputable def squeezeFactor (m u : ι → ℝ) : ℝ :=
  if nodalMean m u = nodalMin u then 1
  else min (|nodalMean m u / (nodalMean m u - nodalMin u)|) 1

theorem squeezeFactor_def (m : ι → ℝ) :
    squeezeFactor m = fun u ↦ if nodalMean m u = nodalMin u then 1
      else min (|nodalMean m u / (nodalMean m u - nodalMin u)|) 1 := by
  unfold squeezeFactor; rfl

@[grind =] theorem squeezeFactor_apply (m u : ι → ℝ) :
    squeezeFactor m u = if nodalMean m u = nodalMin u then 1
      else min (|nodalMean m u / (nodalMean m u - nodalMin u)|) 1 := by
  unfold squeezeFactor; rfl

/-- Zhang–Shu positivity-preserving squeeze limiter `û_i = ū + θ * (u_i - ū)` where
`ū = nodalMean m u` and `θ = squeezeFactor m u`. -/
noncomputable def squeezeLimiter (m u : ι → ℝ) (i : ι) : ℝ :=
  nodalMean m u + squeezeFactor m u * (u i - nodalMean m u)

theorem squeezeLimiter_def (m u : ι → ℝ) :
    squeezeLimiter m u = fun i ↦ nodalMean m u + squeezeFactor m u * (u i - nodalMean m u) := by
  unfold squeezeLimiter; rfl

@[grind =] theorem squeezeLimiter_apply (m u : ι → ℝ) (i : ι) :
    squeezeLimiter m u i = nodalMean m u + squeezeFactor m u * (u i - nodalMean m u) := by
  unfold squeezeLimiter; rfl

/-- Every nodal value bounds `nodalMin u` from above. -/
theorem nodalMin_le (u : ι → ℝ) (i : ι) : nodalMin u ≤ u i :=
  Finset.inf'_le u (Finset.mem_univ i)

/-- Every nodal value is bounded above by `nodalMax u`. -/
theorem le_nodalMax (u : ι → ℝ) (i : ι) : u i ≤ nodalMax u :=
  Finset.le_sup' u (Finset.mem_univ i)

@[grind =] theorem le_nodalMin_iff {u : ι → ℝ} {c : ℝ} :
    c ≤ nodalMin u ↔ ∀ i, c ≤ u i := by simp [nodalMin_apply]

@[grind =] theorem nodalMax_le_iff {u : ι → ℝ} {c : ℝ} :
    nodalMax u ≤ c ↔ ∀ i, u i ≤ c := by simp [nodalMax_apply]

/-- The nodal minimum of a constant function equals that constant. -/
@[simp] theorem nodalMin_const (c : ℝ) : nodalMin (fun _ : ι ↦ c) = c :=
  le_antisymm (nodalMin_le (fun _ : ι ↦ c) (Classical.arbitrary ι))
    (le_nodalMin_iff.mpr fun _ ↦ le_rfl)

/-- The nodal maximum of a constant function equals that constant. -/
@[simp] theorem nodalMax_const (c : ℝ) : nodalMax (fun _ : ι ↦ c) = c :=
  le_antisymm (nodalMax_le_iff.mpr fun _ ↦ le_rfl)
    (le_nodalMax (fun _ : ι ↦ c) (Classical.arbitrary ι))

/-- For any nodal field `u`, `nodalMin u ≤ nodalMax u`. -/
theorem nodalMin_le_nodalMax (u : ι → ℝ) : nodalMin u ≤ nodalMax u :=
  let i := Classical.arbitrary ι
  (nodalMin_le u i).trans (le_nodalMax u i)

/-- Attainment of `nodalMin` at some node `i : ι`. -/
theorem exists_eq_nodalMin (u : ι → ℝ) : ∃ i : ι, u i = nodalMin u := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u; exact ⟨i, hi.symm⟩

/-- Attainment of `nodalMax` at some node `i : ι`. -/
theorem exists_eq_nodalMax (u : ι → ℝ) : ∃ i : ι, u i = nodalMax u := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u; exact ⟨i, hi.symm⟩

/-- For convex quadrature weights (`∀ i, 0 ≤ m i`, `∑ i, m i = 1`), `nodalMin u ≤ nodalMean m u`. -/
theorem nodalMin_le_nodalMean {m : ι → ℝ} (hm_nonneg : ∀ i, 0 ≤ m i)
    (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) : nodalMin u ≤ nodalMean m u := by
  calc nodalMin u = ∑ i, m i * nodalMin u := by rw [← Finset.sum_mul, hm_sum, one_mul]
    _ ≤ ∑ i, m i * u i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (nodalMin_le u i) (hm_nonneg i)
    _ = nodalMean m u := rfl

/-- For convex quadrature weights (`∀ i, 0 ≤ m i`, `∑ i, m i = 1`), `nodalMean m u ≤ nodalMax u`. -/
theorem nodalMean_le_nodalMax {m : ι → ℝ} (hm_nonneg : ∀ i, 0 ≤ m i)
    (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) : nodalMean m u ≤ nodalMax u := by
  calc nodalMean m u = ∑ i, m i * u i := rfl
    _ ≤ ∑ i, m i * nodalMax u :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_nodalMax u i) (hm_nonneg i)
    _ = nodalMax u := by rw [← Finset.sum_mul, hm_sum, one_mul]

/-- For strictly positive unit-sum quadrature weights, `nodalMean m u = nodalMin u` iff `u` is
constant (`∀ i, u i = nodalMin u`). -/
theorem nodalMean_eq_nodalMin_iff_forall_eq {m u : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) :
    nodalMean m u = nodalMin u ↔ ∀ i, u i = nodalMin u := by
  refine ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩
  · have hsum_zero : ∑ i, m i * (u i - nodalMin u) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum, one_mul, ← nodalMean_apply, heq,
        sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hm_pos i).le (sub_nonneg.mpr (nodalMin_le u i))).mp hsum_zero
    exact fun i ↦ sub_eq_zero.mp
      ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (hm_pos i).ne')
  · calc nodalMean m u = ∑ i, m i * nodalMin u := Finset.sum_congr rfl fun i _ ↦ by rw [hall i]
      _ = nodalMin u := by rw [← Finset.sum_mul, hm_sum, one_mul]

/-- For strictly positive unit-sum quadrature weights, `nodalMean m u = nodalMax u` iff `u` is
constant (`∀ i, u i = nodalMax u`). -/
theorem nodalMean_eq_nodalMax_iff_forall_eq {m u : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) :
    nodalMean m u = nodalMax u ↔ ∀ i, u i = nodalMax u := by
  refine ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩
  · have hsum_zero : ∑ i, m i * (nodalMax u - u i) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum, one_mul, ← nodalMean_apply, heq,
        sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hm_pos i).le (sub_nonneg.mpr (le_nodalMax u i))).mp hsum_zero
    exact fun i ↦ (sub_eq_zero.mp
      ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (hm_pos i).ne')).symm
  · calc nodalMean m u = ∑ i, m i * nodalMax u := Finset.sum_congr rfl fun i _ ↦ by rw [hall i]
      _ = nodalMax u := by rw [← Finset.sum_mul, hm_sum, one_mul]

/-! ### Conservation, positivity, and raw-ratio agreement -/
/-- The Zhang–Shu squeeze factor is always non-negative. -/
theorem squeezeFactor_nonneg (m u : ι → ℝ) : 0 ≤ squeezeFactor m u := by
  rw [squeezeFactor_apply]; split_ifs; · exact zero_le_one
  exact le_min (abs_nonneg _) zero_le_one

/-- The Zhang–Shu squeeze factor is always at most `1`. -/
theorem squeezeFactor_le_one (m u : ι → ℝ) : squeezeFactor m u ≤ 1 := by
  rw [squeezeFactor_apply]; split_ifs; · exact le_rfl
  exact min_le_right _ _

/-- The Zhang–Shu squeeze factor always lies in `[0, 1]`. -/
theorem squeezeFactor_mem_Icc (m u : ι → ℝ) : squeezeFactor m u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨squeezeFactor_nonneg m u, squeezeFactor_le_one m u⟩

/-- Convex-combination form `squeezeLimiter m u i = (1 - θ) * nodalMean m u + θ * u i`. -/
theorem squeezeLimiter_eq_convex_comb (m u : ι → ℝ) (i : ι) :
    squeezeLimiter m u i =
      (1 - squeezeFactor m u) * nodalMean m u + squeezeFactor m u * u i := by
  rw [squeezeLimiter_apply]; ring

/-- On a pointwise non-negative state `u` (`∀ i, 0 ≤ u i`) with convex weights,
`squeezeFactor m u = 1`. -/
theorem squeezeFactor_eq_one_of_nonneg {m u : ι → ℝ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1) (hu : ∀ i, 0 ≤ u i) :
    squeezeFactor m u = 1 := by
  have hmin_nonneg : 0 ≤ nodalMin u := le_nodalMin_iff.mpr hu
  have hmin_le_mean : nodalMin u ≤ nodalMean m u := nodalMin_le_nodalMean hm_nonneg hm_sum u
  rw [squeezeFactor_apply]
  split_ifs with heq
  · rfl
  · have hsub_pos : 0 < nodalMean m u - nodalMin u :=
      sub_pos.mpr (lt_of_le_of_ne hmin_le_mean (Ne.symm heq))
    have hone_le : 1 ≤ nodalMean m u / (nodalMean m u - nodalMin u) :=
      (one_le_div hsub_pos).mpr (by linarith)
    rw [abs_of_nonneg (zero_le_one.trans hone_le), min_eq_right hone_le]

/-- On a pointwise non-negative state `u` with convex weights, `squeezeLimiter` acts as identity. -/
theorem squeezeLimiter_eq_self_of_nonneg {m u : ι → ℝ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1) (hu : ∀ i, 0 ≤ u i) :
    squeezeLimiter m u = u := by
  ext i; rw [squeezeLimiter_apply, squeezeFactor_eq_one_of_nonneg hm_nonneg hm_sum hu]; ring

/-- When `nodalMin u < 0` and `0 ≤ nodalMean m u`, `squeezeFactor` equals
`nodalMean m u / (nodalMean m u - nodalMin u)`. -/
theorem squeezeFactor_eq_div_of_neg_min {m u : ι → ℝ}
    (hmin : nodalMin u < 0) (hmean : 0 ≤ nodalMean m u) :
    squeezeFactor m u = nodalMean m u / (nodalMean m u - nodalMin u) := by
  have hne : nodalMean m u ≠ nodalMin u := by linarith
  have hsub_pos : 0 < nodalMean m u - nodalMin u := by linarith
  rw [squeezeFactor_apply]
  split_ifs with heq
  · exact absurd heq hne
  · rw [abs_of_nonneg (div_nonneg hmean hsub_pos.le),
      min_eq_left ((div_le_one hsub_pos).mpr (by linarith))]

/-- **Exact cell-mean conservation**: if `∑ i, m i = 1`,
`nodalMean m (squeezeLimiter m u) = nodalMean m u`. -/
theorem nodalMean_squeezeLimiter {m : ι → ℝ} (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) :
    nodalMean m (squeezeLimiter m u) = nodalMean m u := by
  rw [nodalMean_apply]
  have hrew : ∀ i, m i * squeezeLimiter m u i =
      m i * nodalMean m u + squeezeFactor m u * (m i * u i - m i * nodalMean m u) := fun i ↦ by
    rw [squeezeLimiter_apply]; ring
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hm_sum, one_mul, ← nodalMean_apply, sub_self, mul_zero, add_zero]

/-- **Pointwise non-negativity of `squeezeLimiter`**: whenever `0 ≤ nodalMean m u` (including
`nodalMean m u = 0`, without any positivity floor), `0 ≤ squeezeLimiter m u i` for all `i`. -/
theorem squeezeLimiter_nonneg {m u : ι → ℝ} (hmean : 0 ≤ nodalMean m u) (i : ι) :
    0 ≤ squeezeLimiter m u i := by
  by_cases hui : 0 ≤ u i
  · rw [squeezeLimiter_eq_convex_comb]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (squeezeFactor_le_one m u)) hmean)
      (mul_nonneg (squeezeFactor_nonneg m u) hui)
  · have hmin_lt : nodalMin u < 0 := (nodalMin_le u i).trans_lt (lt_of_not_ge hui)
    have hsub_pos : 0 < nodalMean m u - nodalMin u := by linarith
    have hθ := squeezeFactor_eq_div_of_neg_min hmin_lt hmean
    have hθ_nonneg : 0 ≤ squeezeFactor m u := squeezeFactor_nonneg m u
    calc (0 : ℝ)
        = nodalMean m u + (nodalMean m u / (nodalMean m u - nodalMin u)) *
            (nodalMin u - nodalMean m u) := by field_simp [hsub_pos.ne']; ring
      _ = nodalMean m u + squeezeFactor m u * (nodalMin u - nodalMean m u) := by rw [← hθ]
      _ ≤ nodalMean m u + squeezeFactor m u * (u i - nodalMean m u) := by
          gcongr; exact nodalMin_le u i
      _ = squeezeLimiter m u i := rfl

/-- When `nodalMin u < 0` and `0 ≤ nodalMean m u`, `nodalMin (squeezeLimiter m u) = 0`. -/
theorem nodalMin_squeezeLimiter_eq_zero_of_neg_min {m u : ι → ℝ}
    (hmin : nodalMin u < 0) (hmean : 0 ≤ nodalMean m u) :
    nodalMin (squeezeLimiter m u) = 0 := by
  refine le_antisymm ?_ (le_nodalMin_iff.mpr (squeezeLimiter_nonneg hmean))
  obtain ⟨i₀, hi₀⟩ := exists_eq_nodalMin u
  have hsub_pos : 0 < nodalMean m u - nodalMin u := by linarith
  have hi₀_zero : squeezeLimiter m u i₀ = 0 := by
    rw [squeezeLimiter_apply, hi₀, squeezeFactor_eq_div_of_neg_min hmin hmean]
    field_simp [hsub_pos.ne']; ring
  exact (nodalMin_le (squeezeLimiter m u) i₀).trans_eq hi₀_zero

/-- For convex quadrature weights, `nodalMin u ≤ squeezeLimiter m u i`. -/
theorem nodalMin_le_squeezeLimiter {m : ι → ℝ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) (i : ι) :
    nodalMin u ≤ squeezeLimiter m u i := by
  rw [squeezeLimiter_eq_convex_comb]
  calc nodalMin u
      = (1 - squeezeFactor m u) * nodalMin u + squeezeFactor m u * nodalMin u := by ring
    _ ≤ (1 - squeezeFactor m u) * nodalMean m u + squeezeFactor m u * u i :=
        add_le_add
          (mul_le_mul_of_nonneg_left (nodalMin_le_nodalMean hm_nonneg hm_sum u)
            (sub_nonneg.mpr (squeezeFactor_le_one m u)))
          (mul_le_mul_of_nonneg_left (nodalMin_le u i) (squeezeFactor_nonneg m u))

/-- For convex quadrature weights, `squeezeLimiter m u i ≤ nodalMax u`. -/
theorem squeezeLimiter_le_nodalMax {m : ι → ℝ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) (i : ι) :
    squeezeLimiter m u i ≤ nodalMax u := by
  rw [squeezeLimiter_eq_convex_comb]
  calc (1 - squeezeFactor m u) * nodalMean m u + squeezeFactor m u * u i
      ≤ (1 - squeezeFactor m u) * nodalMax u + squeezeFactor m u * nodalMax u :=
        add_le_add
          (mul_le_mul_of_nonneg_left (nodalMean_le_nodalMax hm_nonneg hm_sum u)
            (sub_nonneg.mpr (squeezeFactor_le_one m u)))
          (mul_le_mul_of_nonneg_left (le_nodalMax u i) (squeezeFactor_nonneg m u))
    _ = nodalMax u := by ring

/-- Nodal maximum contraction of `squeezeLimiter` for convex quadrature weights. -/
theorem nodalMax_squeezeLimiter_le {m : ι → ℝ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) :
    nodalMax (squeezeLimiter m u) ≤ nodalMax u :=
  nodalMax_le_iff.mpr (squeezeLimiter_le_nodalMax hm_nonneg hm_sum u)

/-- **Agreement with the unguarded raw-ratio formula**: for strictly positive unit-sum weights,
`ū + min (|ū / (ū - u_min)|) 1 * (u_i - ū) = squeezeLimiter m u i` for all `u` and `i`. -/
theorem squeezeLimiter_eq_rawRatio {m : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) (u : ι → ℝ) (i : ι) :
    nodalMean m u + min (|nodalMean m u / (nodalMean m u - nodalMin u)|) 1 *
        (u i - nodalMean m u) =
      squeezeLimiter m u i := by
  rw [squeezeLimiter_apply, squeezeFactor_apply]
  split_ifs with heq
  · have hui : u i = nodalMean m u :=
      ((nodalMean_eq_nodalMin_iff_forall_eq hm_pos hm_sum).mp heq i).trans heq.symm
    simp [hui]
  · rfl

/-! ### Zhang–Shu uniform high-order accuracy theorem -/
/-- For strictly positive quadrature weights, `0 < nodalMin m`. -/
theorem nodalMin_pos_of_pos {m : ι → ℝ} (hm_pos : ∀ i, 0 < m i) : 0 < nodalMin m := by
  obtain ⟨i, hi⟩ := exists_eq_nodalMin m; exact hi ▸ hm_pos i

/-- For strictly positive unit-sum quadrature weights, `nodalMin m ≤ 1`. -/
theorem nodalMin_le_one_of_sum_eq_one {m : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1) : nodalMin m ≤ 1 := by
  let i₀ := Classical.arbitrary ι
  exact (nodalMin_le m i₀).trans
    ((Finset.single_le_sum (fun i _ ↦ (hm_pos i).le) (Finset.mem_univ i₀)).trans_eq hm_sum)

/-- Undershoot perturbation bound: when `∀ i, 0 < m i`, `∑ i, m i = 1`, `nodalMin u < 0`, and
`0 ≤ nodalMean m u`, `|squeezeLimiter m u i - u i| ≤ (nodalMin m)⁻¹ * (-nodalMin u)`. -/
theorem abs_squeezeLimiter_sub_self_le_of_neg_min {m u : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    (hmin : nodalMin u < 0) (hmean : 0 ≤ nodalMean m u) (i : ι) :
    |squeezeLimiter m u i - u i| ≤ (nodalMin m)⁻¹ * (-nodalMin u) := by
  have hm_min_pos : 0 < nodalMin m := nodalMin_pos_of_pos hm_pos
  have hm_min_le_one : nodalMin m ≤ 1 := nodalMin_le_one_of_sum_eq_one hm_pos hm_sum
  have hsub_pos : 0 < nodalMean m u - nodalMin u := by linarith
  have hdiff : squeezeLimiter m u i - u i =
      ((-nodalMin u) / (nodalMean m u - nodalMin u)) * (nodalMean m u - u i) := by
    rw [squeezeLimiter_apply, squeezeFactor_eq_div_of_neg_min hmin hmean]
    field_simp [hsub_pos.ne']; ring
  have hprod_le : nodalMin m * |nodalMean m u - u i| ≤ nodalMean m u - nodalMin u := by
    rcases le_or_gt (u i) (nodalMean m u) with hui | hui
    · rw [abs_of_nonneg (sub_nonneg.mpr hui)]
      calc nodalMin m * (nodalMean m u - u i)
          ≤ 1 * (nodalMean m u - u i) :=
            mul_le_mul_of_nonneg_right hm_min_le_one (sub_nonneg.mpr hui)
        _ ≤ nodalMean m u - nodalMin u := by linarith [nodalMin_le u i]
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hui)]
      have hdecomp : nodalMean m u - nodalMin u = ∑ j, m j * (u j - nodalMin u) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum, one_mul, nodalMean_apply]
      calc nodalMin m * (u i - nodalMean m u)
          ≤ m i * (u i - nodalMin u) :=
            mul_le_mul (nodalMin_le m i) (by linarith) (by linarith) (hm_pos i).le
        _ ≤ ∑ j, m j * (u j - nodalMin u) :=
            Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (hm_pos j).le (sub_nonneg.mpr (nodalMin_le u j)))
              (Finset.mem_univ i)
        _ = nodalMean m u - nodalMin u := hdecomp.symm
  have hratio_le : |nodalMean m u - u i| / (nodalMean m u - nodalMin u) ≤ (nodalMin m)⁻¹ := by
    rw [div_le_iff₀ hsub_pos, inv_mul_eq_div, le_div_iff₀ hm_min_pos, mul_comm]; exact hprod_le
  have hneg_min_pos : 0 < -nodalMin u := neg_pos.mpr hmin
  rw [hdiff, abs_mul, abs_div, abs_of_pos hneg_min_pos, abs_of_pos hsub_pos]
  calc (-nodalMin u) / (nodalMean m u - nodalMin u) * |nodalMean m u - u i|
      = (-nodalMin u) * (|nodalMean m u - u i| / (nodalMean m u - nodalMin u)) := by ring
    _ ≤ (-nodalMin u) * (nodalMin m)⁻¹ := mul_le_mul_of_nonneg_left hratio_le hneg_min_pos.le
    _ = (nodalMin m)⁻¹ * (-nodalMin u) := mul_comm _ _

/-- **Zhang–Shu uniform high-order accuracy bound (limiter perturbation)**: for strictly positive
unit-sum weights `m`, `0 ≤ nodalMean m u`, and any non-negative reference `U` (`∀ i, 0 ≤ U i`),
`|squeezeLimiter m u i - u i| ≤ (nodalMin m)⁻¹ * max_j |u_j - U_j|`. -/
theorem abs_squeezeLimiter_sub_self_le {m u U : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    (hmean : 0 ≤ nodalMean m u) (hU : ∀ i, 0 ≤ U i) (i : ι) :
    |squeezeLimiter m u i - u i| ≤
      (nodalMin m)⁻¹ * nodalMax (fun j ↦ |u j - U j|) := by
  have hm_min_pos : 0 < nodalMin m := nodalMin_pos_of_pos hm_pos
  have herr_nonneg : 0 ≤ nodalMax (fun j ↦ |u j - U j|) :=
    (abs_nonneg (u i - U i)).trans (le_nodalMax (fun j ↦ |u j - U j|) i)
  rcases lt_or_ge (nodalMin u) 0 with hmin_lt | hmin_nonneg
  · obtain ⟨j₀, hj₀⟩ := exists_eq_nodalMin u
    have hundershoot : -nodalMin u ≤ nodalMax (fun j ↦ |u j - U j|) := by
      have hj₀_bound : -u j₀ ≤ |u j₀ - U j₀| :=
        (show -u j₀ ≤ U j₀ - u j₀ by linarith [hU j₀]).trans
          (by rw [abs_sub_comm]; exact le_abs_self _)
      rw [← hj₀]; exact hj₀_bound.trans (le_nodalMax (fun j ↦ |u j - U j|) j₀)
    exact (abs_squeezeLimiter_sub_self_le_of_neg_min hm_pos hm_sum hmin_lt hmean i).trans
      (mul_le_mul_of_nonneg_left hundershoot (inv_nonneg.mpr hm_min_pos.le))
  · have hlim_eq : squeezeLimiter m u = u :=
      squeezeLimiter_eq_self_of_nonneg (fun j ↦ (hm_pos j).le) hm_sum
        (fun j ↦ hmin_nonneg.trans (nodalMin_le u j))
    rw [congrFun hlim_eq i, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hm_min_pos.le) herr_nonneg

/-- **Zhang–Shu uniform high-order accuracy theorem (error to non-negative target)**: for strictly
positive unit-sum weights `m`, `0 ≤ nodalMean m u`, and `∀ i, 0 ≤ U i`,
`|squeezeLimiter m u i - U i| ≤ (1 + (nodalMin m)⁻¹) * max_j |u_j - U_j|`. -/
theorem abs_squeezeLimiter_sub_target_le {m u U : ι → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_sum : ∑ i, m i = 1)
    (hmean : 0 ≤ nodalMean m u) (hU : ∀ i, 0 ≤ U i) (i : ι) :
    |squeezeLimiter m u i - U i| ≤
      (1 + (nodalMin m)⁻¹) * nodalMax (fun j ↦ |u j - U j|) := by
  calc |squeezeLimiter m u i - U i|
      = |(squeezeLimiter m u i - u i) + (u i - U i)| := by ring_nf
    _ ≤ |squeezeLimiter m u i - u i| + |u i - U i| := abs_add_le _ _
    _ ≤ (nodalMin m)⁻¹ * nodalMax (fun j ↦ |u j - U j|) +
          nodalMax (fun j ↦ |u j - U j|) :=
        add_le_add (abs_squeezeLimiter_sub_self_le hm_pos hm_sum hmean hU i)
          (le_nodalMax (fun j ↦ |u j - U j|) i)
    _ = (1 + (nodalMin m)⁻¹) * nodalMax (fun j ↦ |u j - U j|) := by ring
end SqueezeLimiterDefs

/-! ### GLL reflection symmetry, summation-by-parts, and normalized cell-mean weights -/
section GLLSymmetryAndWeights
private theorem comp_one_sub_iterate_derivative (B : ℝ[X]) :
    ∀ k : ℕ, (Polynomial.derivative^[k] B).comp (1 - Polynomial.X) =
      (-1 : ℝ[X]) ^ k * Polynomial.derivative^[k] (B.comp (1 - Polynomial.X))
  | 0 => by simp
  | k + 1 => by
    have ih := congrArg Polynomial.derivative (comp_one_sub_iterate_derivative B k)
    rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, Polynomial.derivative_mul,
      show Polynomial.derivative ((-1 : ℝ[X]) ^ k) = 0 by
        rw [show (-1 : ℝ[X]) ^ k = Polynomial.C ((-1 : ℝ) ^ k) by simp, Polynomial.derivative_C],
      zero_mul, zero_add] at ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    linear_combination -ih

private theorem eval_derivative_shiftedLegendreReal_one_sub (p : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal p).derivative.eval (1 - x) =
      (-1 : ℝ) ^ (p + 1) * (Quadrature.shiftedLegendreReal p).derivative.eval x := by
  let B : ℝ[X] := Polynomial.X ^ p * (1 - Polynomial.X) ^ p
  have hB_symm : B.comp (1 - Polynomial.X) = B := by
    simp only [B, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]; ring
  have hrod := congrArg Polynomial.derivative (Quadrature.factorial_mul_shiftedLegendreReal_eq p)
  rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative p B] at hrod
  have hcomp := comp_one_sub_iterate_derivative B (p + 1)
  rw [hB_symm, ← hrod] at hcomp
  have hev := congrArg (Polynomial.eval x) hcomp
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C] at hev
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p) : (p.factorial : ℝ) ≠ 0)
  linarith

private theorem unique_strictMono_roots_of_natDegree_local {n : ℕ} {P : ℝ[X]}
    (hP0 : P ≠ 0) (hdeg : P.natDegree = n) {ξ η : Fin n → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_root : ∀ j, P.eval (ξ j) = 0)
    (hη_mono : StrictMono η) (hη_root : ∀ j, P.eval (η j) = 0) : η = ξ := by
  classical
  set S : Finset ℝ := P.roots.toFinset
  have hmem : ∀ (f : Fin n → ℝ), (∀ j, P.eval (f j) = 0) → ∀ j, f j ∈ S := fun f hf j ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hf j))
  have hsub : Finset.univ.image ξ ⊆ S := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem ξ hξ_root j
  have hcard : S.card = n := le_antisymm
    ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg.le))
    (by
      calc n = (Finset.univ.image ξ).card := by
            rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
              Fintype.card_fin]
        _ ≤ S.card := Finset.card_le_card hsub)
  rw [Finset.orderEmbOfFin_unique hcard (hmem η hη_root) hη_mono,
    Finset.orderEmbOfFin_unique hcard (hmem ξ hξ_root) hξ_mono]

/-- **Reflection symmetry of unit GLL nodes** (`1 ≤ p`): `ξ_{i.rev} = 1 - ξ_i` on `[0, 1]`. -/
theorem gaussLobattoUnitNodes_rev {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) :
    Quadrature.gaussLobattoUnitNodes p i.rev = 1 - Quadrature.gaussLobattoUnitNodes p i := by
  by_cases hp1 : p = 1
  · subst hp1; fin_cases i
    · change Quadrature.gaussLobattoUnitNodes 1 (Fin.last 1) =
        1 - Quadrature.gaussLobattoUnitNodes 1 0
      rw [Quadrature.gaussLobattoUnitNodes_last le_rfl, Quadrature.gaussLobattoUnitNodes_zero,
        sub_zero]
    · change Quadrature.gaussLobattoUnitNodes 1 0 =
        1 - Quadrature.gaussLobattoUnitNodes 1 (Fin.last 1)
      rw [Quadrature.gaussLobattoUnitNodes_zero, Quadrature.gaussLobattoUnitNodes_last le_rfl,
        sub_self]
  · have hp2 : 2 ≤ p := by omega
    let ω : ℝ[X] :=
      Polynomial.X * (1 - Polynomial.X) * (Quadrature.shiftedLegendreReal p).derivative
    have hX1_ne : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval (1 / 2 : ℝ)) h0; norm_num at hv
    have hX1_deg : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree = 2 := by
      have h1X_ne : (1 - Polynomial.X : ℝ[X]) ≠ 0 := fun h0 ↦ by
        have hv := congrArg (Polynomial.eval (0 : ℝ)) h0; norm_num at hv
      have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree = 1 := by
        rw [show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
          simp; ring]
        exact Polynomial.natDegree_linear (by norm_num)
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h1X_ne, Polynomial.natDegree_X, h1X_deg]
    have hderiv_ne : (Quadrature.shiftedLegendreReal p).derivative ≠ 0 := fun h0 ↦ by
      have hdeg := Polynomial.natDegree_derivative (Quadrature.shiftedLegendreReal p)
      rw [h0, Polynomial.natDegree_zero, Quadrature.natDegree_shiftedLegendreReal] at hdeg; omega
    have hω_deg : ω.natDegree = p + 1 := by
      rw [Polynomial.natDegree_mul hX1_ne hderiv_ne, hX1_deg,
        Polynomial.natDegree_derivative, Quadrature.natDegree_shiftedLegendreReal]; omega
    let η : Fin (p + 1) → ℝ := fun j ↦ 1 - Quadrature.gaussLobattoUnitNodes p j.rev
    have hη_mono : StrictMono η := fun j k hjk ↦ by
      have hlt := Quadrature.strictMono_gaussLobattoUnitNodes hp (Fin.rev_lt_rev.mpr hjk)
      dsimp only [η]; linarith
    have hη_root : ∀ j : Fin (p + 1), ω.eval (η j) = 0 := fun j ↦ by
      have hr := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hp j.rev
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X] at hr
      dsimp only [ω, η]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        eval_derivative_shiftedLegendreReal_one_sub]
      rcases mul_eq_zero.mp hr with hx1 | hd
      · rw [(show (1 - Quadrature.gaussLobattoUnitNodes p j.rev) *
            (1 - (1 - Quadrature.gaussLobattoUnitNodes p j.rev)) = 0 by linear_combination hx1),
          zero_mul]
      · rw [hd, mul_zero, mul_zero]
    have hi := congrFun (unique_strictMono_roots_of_natDegree_local (mul_ne_zero hX1_ne hderiv_ne)
      hω_deg (Quadrature.strictMono_gaussLobattoUnitNodes hp)
      (Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hp) hη_mono hη_root) i.rev
    simp only [η, Fin.rev_rev] at hi; linarith

/-- **Reflection symmetry of physical GLL nodes** on `[a, b]` (`1 ≤ p`). -/
theorem gllPhysNodes_rev (a b : ℝ) {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) :
    DiscontinuousGalerkin.gllPhysNodes a b p i.rev =
      a + b - DiscontinuousGalerkin.gllPhysNodes a b p i := by
  rw [DiscontinuousGalerkin.gllPhysNodes_apply, DiscontinuousGalerkin.gllPhysNodes_apply,
    gaussLobattoUnitNodes_rev hp i, DiscontinuousGalerkin.affineFromUnit_apply,
    DiscontinuousGalerkin.affineFromUnit_apply]; ring

/-- **Reflection symmetry of unit GLL quadrature weights** (`1 ≤ p`): `w_{i.rev} = w_i`. -/
theorem gaussLobattoUnitRule_weights_rev {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) :
    (Quadrature.gaussLobattoUnitRule p).weights i.rev =
      (Quadrature.gaussLobattoUnitRule p).weights i := by
  let Qrev : Quadrature.UnitRule (p + 1) :=
    ⟨Quadrature.gaussLobattoUnitNodes p,
      fun j ↦ (Quadrature.gaussLobattoUnitRule p).weights j.rev⟩
  have hdeg_gll : (Quadrature.gaussLobattoUnitRule p).IsExactOfDegree p :=
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule hp).mono (by omega)
  have hQrev_exact : Qrev.IsExactOfDegree p := fun P hP ↦ by
    let Qpoly : ℝ[X] := P.comp (1 - Polynomial.X)
    have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hQpoly_deg : Qpoly.natDegree ≤ p :=
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ h1X_deg)).trans (by simpa using hP)
    have hsum : Qrev.eval (fun t ↦ P.eval t) =
        (Quadrature.gaussLobattoUnitRule p).eval (fun t ↦ Qpoly.eval t) := by
      rw [Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply]
      simp only [Qrev, Qpoly, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Quadrature.gaussLobattoUnitRule_nodes]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
      have h1 : 1 - Quadrature.gaussLobattoUnitNodes p j.rev =
          Quadrature.gaussLobattoUnitNodes p j := by linarith [gaussLobattoUnitNodes_rev hp j]
      simp [Fin.revPerm, h1]
    have hint : ∫ t in (0 : ℝ)..1, Qpoly.eval t = ∫ t in (0 : ℝ)..1, P.eval t := by
      simp only [Qpoly, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X]
      simpa [sub_zero] using
        (intervalIntegral.integral_comp_sub_left (fun t ↦ P.eval t) (1 : ℝ) (a := 0) (b := 1))
    rw [hsum, hdeg_gll Qpoly hQpoly_deg, hint]
  have hEq : Qrev = Quadrature.gaussLobattoUnitRule p := by
    rw [Quadrature.gaussLobattoUnitRule_def]
    exact Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_gaussLobattoUnitNodes p) hQrev_exact
  exact congrFun (congrArg Quadrature.UnitRule.weights hEq) i

/-- **Reflection symmetry of reference GLL quadrature weights** on `[-1, 1]` (`1 ≤ p`). -/
theorem gllRefWeights_rev {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) :
    DiscontinuousGalerkin.gllRefWeights p i.rev = DiscontinuousGalerkin.gllRefWeights p i := by
  rw [DiscontinuousGalerkin.gllRefWeights_apply, DiscontinuousGalerkin.gllRefWeights_apply,
    gaussLobattoUnitRule_weights_rev hp i]

/-- **Endpoint weight equality for reference GLL quadrature** (`1 ≤ p`):
`DiscontinuousGalerkin.gllRefWeights p (Fin.last p) = DiscontinuousGalerkin.gllRefWeights p 0`. -/
theorem gllRefWeights_last_eq_zero {p : ℕ} (hp : 1 ≤ p) :
    DiscontinuousGalerkin.gllRefWeights p (Fin.last p) =
      DiscontinuousGalerkin.gllRefWeights p 0 := by simpa using gllRefWeights_rev hp 0

/-- Normalized `(p + 1)`-point GLL cell-mean quadrature weights `gllRefWeights p i / 2` summing to
`1` on every physical cell. -/
noncomputable def gllMeanWeights (p : ℕ) (i : Fin (p + 1)) : ℝ :=
  DiscontinuousGalerkin.gllRefWeights p i / 2

theorem gllMeanWeights_def (p : ℕ) :
    gllMeanWeights p = fun i ↦ DiscontinuousGalerkin.gllRefWeights p i / 2 := by
  unfold gllMeanWeights; rfl

@[grind =] theorem gllMeanWeights_apply (p : ℕ) (i : Fin (p + 1)) :
    gllMeanWeights p i = DiscontinuousGalerkin.gllRefWeights p i / 2 := by
  unfold gllMeanWeights; rfl

/-- `gllMeanWeights p` coincides with `(Quadrature.gaussLobattoUnitRule p).weights`. -/
theorem gllMeanWeights_eq_unitWeights (p : ℕ) (i : Fin (p + 1)) :
    gllMeanWeights p i = (Quadrature.gaussLobattoUnitRule p).weights i := by
  rw [gllMeanWeights_apply, DiscontinuousGalerkin.gllRefWeights_apply]; ring

/-- For `1 ≤ p`, every normalized GLL cell-mean weight `gllMeanWeights p i` is strictly positive. -/
theorem gllMeanWeights_pos {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) : 0 < gllMeanWeights p i := by
  rw [gllMeanWeights_apply]; exact half_pos (DiscontinuousGalerkin.gllRefWeights_pos hp i)

/-- For `1 ≤ p`, every normalized GLL cell-mean weight `gllMeanWeights p i` is non-negative. -/
theorem gllMeanWeights_nonneg {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) :
    0 ≤ gllMeanWeights p i := (gllMeanWeights_pos hp i).le

/-- For `1 ≤ p`, the normalized GLL cell-mean weights sum to `1`. -/
theorem sum_gllMeanWeights {p : ℕ} (hp : 1 ≤ p) :
    ∑ i : Fin (p + 1), gllMeanWeights p i = 1 := by
  simp_rw [gllMeanWeights_apply, div_eq_mul_inv, ← Finset.sum_mul]
  rw [DiscontinuousGalerkin.sum_gllRefWeights hp]; norm_num

/-- Reflection symmetry of `gllMeanWeights` (`1 ≤ p`). -/
theorem gllMeanWeights_rev {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1)) :
    gllMeanWeights p i.rev = gllMeanWeights p i := by
  rw [gllMeanWeights_apply, gllMeanWeights_apply, gllRefWeights_rev hp i]

/-- Endpoint equality `gllMeanWeights p (Fin.last p) = gllMeanWeights p 0` (`1 ≤ p`). -/
theorem gllMeanWeights_last_eq_zero {p : ℕ} (hp : 1 ≤ p) :
    gllMeanWeights p (Fin.last p) = gllMeanWeights p 0 := by simpa using gllMeanWeights_rev hp 0

/-- **Exact cell-average quadrature identity on physical GLL elements**: for `1 ≤ p`, `dx ≠ 0`,
and any `P : ℝ[X]` of degree at most `2 * p - 1`, `nodalMean (gllMeanWeights p)` on
`gllPhysNodes a (a + dx) p` equals `(∫ x in a..(a + dx), P.eval x) / dx`. -/
theorem nodalMean_gllMeanWeights_poly_eq_integral_div {p : ℕ} (hp : 1 ≤ p)
    {a dx : ℝ} (hdx : dx ≠ 0) {P : ℝ[X]} (hP : P.degree ≤ (2 * p - 1 : ℕ)) :
    nodalMean (gllMeanWeights p)
        (fun i ↦ P.eval (DiscontinuousGalerkin.gllPhysNodes a (a + dx) p i)) =
      (∫ x in a..(a + dx), P.eval x) / dx := by
  have hP_nat : P.natDegree ≤ 2 * p - 1 := Polynomial.natDegree_le_iff_degree_le.mpr hP
  have hexact := (Quadrature.isExactOfDegree_gaussLobattoUnitRule hp).evalInterval_poly
    a dx hP_nat
  rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLobattoUnitRule_nodes] at hexact
  have hphys : ∀ i : Fin (p + 1),
      DiscontinuousGalerkin.gllPhysNodes a (a + dx) p i =
        a + dx * Quadrature.gaussLobattoUnitNodes p i := fun i ↦ by
    rw [DiscontinuousGalerkin.gllPhysNodes_apply, DiscontinuousGalerkin.affineFromUnit_apply]; ring
  rw [← hexact, smul_eq_mul, mul_div_cancel_left₀ _ hdx, nodalMean_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gllMeanWeights_eq_unitWeights, hphys i, smul_eq_mul]

/-- **1D GLL summation-by-parts (discrete divergence) identity**: for `1 ≤ p`, weighting column `j`
of `diffMatrix1D (gaussLobattoUnitNodes p)` by `gllMeanWeights p` gives `δ_{j, p} - δ_{j, 0}`. -/
theorem sum_gllMeanWeights_mul_diffMatrix1D {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    ∑ i : Fin (p + 1),
      gllMeanWeights p i *
        DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes p) i j =
      (if j = Fin.last p then 1 else 0) - (if j = 0 then 1 else 0) := by
  let ξ := Quadrature.gaussLobattoUnitNodes p
  let ℓ : ℝ[X] := Lagrange.basis Finset.univ ξ j
  have hξ_inj : Function.Injective ξ := Quadrature.injective_gaussLobattoUnitNodes p
  have hℓ_deg : ℓ.natDegree = p := by
    have hd := Lagrange.natDegree_basis hξ_inj.injOn (Finset.mem_univ j)
    simpa only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] using hd
  have hd_deg : ℓ.derivative.natDegree ≤ 2 * p - 1 := by
    have h1 := Polynomial.natDegree_derivative_le ℓ; omega
  have hquad := Quadrature.isExactOfDegree_gaussLobattoUnitRule hp ℓ.derivative hd_deg
  rw [Quadrature.UnitRule.eval_apply, Quadrature.gaussLobattoUnitRule_nodes] at hquad
  have hcont : Continuous fun x : ℝ ↦ ℓ.derivative.eval x :=
    continuous_iff_continuousAt.mpr fun x ↦ (ℓ.derivative.hasDerivAt x).continuousAt
  have hftc : ∫ t in (0 : ℝ)..1, ℓ.derivative.eval t = ℓ.eval 1 - ℓ.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ℓ.hasDerivAt x)
      (hcont.intervalIntegrable _ _)
  have heval_node : ∀ k : Fin (p + 1), ℓ.eval (ξ k) = if j = k then 1 else 0 := fun k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [ℓ, Lagrange.eval_basis_self hξ_inj.injOn (Finset.mem_univ j)]
    · simp [ℓ, hjk, Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)]
  have h_last : ℓ.eval 1 = if j = Fin.last p then 1 else 0 := by
    nth_rw 1 [← Quadrature.gaussLobattoUnitNodes_last hp]; exact heval_node (Fin.last p)
  have h_zero : ℓ.eval 0 = if j = 0 then 1 else 0 := by
    nth_rw 1 [← Quadrature.gaussLobattoUnitNodes_zero p]; exact heval_node 0
  calc ∑ i : Fin (p + 1), gllMeanWeights p i * DiscontinuousGalerkin.diffMatrix1D ξ i j
      = ∑ i : Fin (p + 1),
          (Quadrature.gaussLobattoUnitRule p).weights i • ℓ.derivative.eval (ξ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [gllMeanWeights_eq_unitWeights, DiscontinuousGalerkin.diffMatrix1D_apply, smul_eq_mul]
    _ = ∫ t in (0 : ℝ)..1, ℓ.derivative.eval t := hquad
    _ = ℓ.eval 1 - ℓ.eval 0 := hftc
    _ = (if j = Fin.last p then 1 else 0) - (if j = 0 then 1 else 0) := by rw [h_last, h_zero]
end GLLSymmetryAndWeights

/-! ### Zhang–Shu 1D GLL upwind cell-mean maximum principle -/
section AdvectionCellMean
/-- One-step forward-Euler cell-mean update on a 1D `(p + 1)`-node GLL flux reconstruction /
nodal DG cell of width `dx` under constant advection velocity `c` and exact upwind fluxes. -/
noncomputable def advectionCellMeanStep (p : ℕ) (dt dx c uLeft uRight : ℝ)
    (u : Fin (p + 1) → ℝ) : ℝ :=
  nodalMean (gllMeanWeights p) u -
    (dt / dx) * ((if 0 < c then c * u (Fin.last p) else c * uRight) -
      (if 0 < c then c * uLeft else c * u 0))

theorem advectionCellMeanStep_def (p : ℕ) (dt dx c uLeft uRight : ℝ) :
    advectionCellMeanStep p dt dx c uLeft uRight =
      fun u ↦ nodalMean (gllMeanWeights p) u -
        (dt / dx) * ((if 0 < c then c * u (Fin.last p) else c * uRight) -
          (if 0 < c then c * uLeft else c * u 0)) := by
  unfold advectionCellMeanStep; rfl

@[grind =] theorem advectionCellMeanStep_apply (p : ℕ) (dt dx c uLeft uRight : ℝ)
    (u : Fin (p + 1) → ℝ) :
    advectionCellMeanStep p dt dx c uLeft uRight u =
      nodalMean (gllMeanWeights p) u -
        (dt / dx) * ((if 0 < c then c * u (Fin.last p) else c * uRight) -
          (if 0 < c then c * uLeft else c * u 0)) := by
  unfold advectionCellMeanStep; rfl

/-- At `dt = 0`, `advectionCellMeanStep` reduces to the GLL cell mean. -/
@[simp, grind =] theorem advectionCellMeanStep_zero_dt (p : ℕ) (dx c uLeft uRight : ℝ)
    (u : Fin (p + 1) → ℝ) :
    advectionCellMeanStep p 0 dx c uLeft uRight u = nodalMean (gllMeanWeights p) u := by
  simp [advectionCellMeanStep_apply]

/-- Constant-state preservation of `advectionCellMeanStep` for `1 ≤ p`. -/
theorem advectionCellMeanStep_const {p : ℕ} (hp : 1 ≤ p) (dt dx c a : ℝ) :
    advectionCellMeanStep p dt dx c a a (fun _ ↦ a) = a := by
  rw [advectionCellMeanStep_apply, nodalMean_const_of_sum_eq_one (sum_gllMeanWeights hp)]
  split_ifs <;> ring

private theorem upwindRelaxedMean_mem_Icc {p : ℕ} {dt dx c ν uLeft uRight a b : ℝ}
    {u g : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hν : 0 ≤ ν)
    (hcfl : |c| * dt / dx ≤ (1 - ν) * gllMeanWeights p 0)
    (hu : ∀ i, u i ∈ Set.Icc a b) (hg : ∀ i, g i ∈ Set.Icc a b)
    (hL : uLeft ∈ Set.Icc a b) (hR : uRight ∈ Set.Icc a b) :
    advectionCellMeanStep p dt dx c uLeft uRight u +
      ν * (nodalMean (gllMeanWeights p) g - nodalMean (gllMeanWeights p) u) ∈ Set.Icc a b := by
  set idx : Fin (p + 1) := if 0 < c then Fin.last p else 0
  set uIn : ℝ := if 0 < c then uLeft else uRight
  set lam : ℝ := |c| * dt / dx
  have hlam_nonneg : 0 ≤ lam := div_nonneg (mul_nonneg (abs_nonneg c) hdt) hdx.le
  have h1ν_nonneg : 0 ≤ 1 - ν :=
    nonneg_of_mul_nonneg_left (hlam_nonneg.trans hcfl) (gllMeanWeights_pos hp 0)
  have hidx_wt : gllMeanWeights p idx = gllMeanWeights p 0 := by
    dsimp only [idx]; split_ifs; · exact gllMeanWeights_last_eq_zero hp
    · rfl
  have hcoef_nonneg : 0 ≤ (1 - ν) * gllMeanWeights p idx - lam := by
    rw [hidx_wt]; exact sub_nonneg.mpr hcfl
  have huIn_mem : uIn ∈ Set.Icc a b := by dsimp only [uIn]; split_ifs <;> assumption
  have hg_mean : nodalMean (gllMeanWeights p) g ∈ Set.Icc a b :=
    ⟨(le_nodalMin_iff.mpr fun i ↦ (hg i).1).trans
        (nodalMin_le_nodalMean (gllMeanWeights_nonneg hp) (sum_gllMeanWeights hp) g),
      (nodalMean_le_nodalMax (gllMeanWeights_nonneg hp) (sum_gllMeanWeights hp) g).trans
        (nodalMax_le_iff.mpr fun i ↦ (hg i).2)⟩
  have hdecomp : advectionCellMeanStep p dt dx c uLeft uRight u +
      ν * (nodalMean (gllMeanWeights p) g - nodalMean (gllMeanWeights p) u) =
      ((1 - ν) * gllMeanWeights p idx - lam) * u idx + lam * uIn +
        (∑ i ∈ Finset.univ.erase idx, ((1 - ν) * gllMeanWeights p i) * u i) +
        ν * nodalMean (gllMeanWeights p) g := by
    rw [advectionCellMeanStep_apply, nodalMean_apply (gllMeanWeights p) u,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    have hsum_scale : ∀ s : Finset (Fin (p + 1)),
        (∑ i ∈ s, gllMeanWeights p i * u i) - ν * (∑ i ∈ s, gllMeanWeights p i * u i) =
          ∑ i ∈ s, ((1 - ν) * gllMeanWeights p i) * u i := fun s ↦ by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [idx, uIn, lam]
    by_cases hc : 0 < c
    · simp only [hc, ↓reduceIte, abs_of_pos hc]
      linear_combination hsum_scale (Finset.univ.erase (Fin.last p))
    · simp only [hc, ↓reduceIte, abs_of_nonpos (le_of_not_gt hc)]
      linear_combination hsum_scale (Finset.univ.erase 0)
  have hsum_wt : ((1 - ν) * gllMeanWeights p idx - lam) + lam +
      (∑ i ∈ Finset.univ.erase idx, (1 - ν) * gllMeanWeights p i) + ν = 1 := by
    rw [sub_add_cancel, ← Finset.mul_sum, ← mul_add, add_comm (gllMeanWeights p idx),
      Finset.sum_erase_add _ _ (Finset.mem_univ idx), sum_gllMeanWeights hp, mul_one,
      sub_add_cancel]
  have hmul_const : ∀ z : ℝ,
      ((1 - ν) * gllMeanWeights p idx - lam) * z + lam * z +
        (∑ i ∈ Finset.univ.erase idx, ((1 - ν) * gllMeanWeights p i) * z) + ν * z = z := fun z ↦ by
    rw [← Finset.sum_mul, ← add_mul, ← add_mul, ← add_mul, hsum_wt, one_mul]
  rw [hdecomp]
  exact ⟨(hmul_const a).symm.trans_le (add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (hu idx).1 hcoef_nonneg)
        (mul_le_mul_of_nonneg_left huIn_mem.1 hlam_nonneg))
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hu i).1 (mul_nonneg h1ν_nonneg (gllMeanWeights_nonneg hp i))))
      (mul_le_mul_of_nonneg_left hg_mean.1 hν)),
    (add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (hu idx).2 hcoef_nonneg)
        (mul_le_mul_of_nonneg_left huIn_mem.2 hlam_nonneg))
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hu i).2 (mul_nonneg h1ν_nonneg (gllMeanWeights_nonneg hp i))))
      (mul_le_mul_of_nonneg_left hg_mean.2 hν)).trans_eq (hmul_const b)⟩

/-- **Zhang–Shu 1D GLL cell-mean maximum principle**: under `1 ≤ p`, `0 ≤ dt`, `0 < dx`, and
`|c| * dt / dx ≤ gllMeanWeights p 0`, if all `u i`, `uLeft`, and `uRight` lie in `[a, b]`, then
`advectionCellMeanStep p dt dx c uLeft uRight u ∈ Set.Icc a b`. -/
theorem advectionCellMeanStep_mem_Icc {p : ℕ} {dt dx c uLeft uRight a b : ℝ}
    {u : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : |c| * dt / dx ≤ gllMeanWeights p 0)
    (hu : ∀ i, u i ∈ Set.Icc a b) (hL : uLeft ∈ Set.Icc a b) (hR : uRight ∈ Set.Icc a b) :
    advectionCellMeanStep p dt dx c uLeft uRight u ∈ Set.Icc a b := by
  simpa using upwindRelaxedMean_mem_Icc (ν := 0) (g := u) hp hdt hdx le_rfl (by simpa using hcfl)
    hu hu hL hR

/-- **1D GLL cell-mean positivity preservation**: under `1 ≤ p`, `0 ≤ dt`, `0 < dx`, and
`|c| * dt / dx ≤ gllMeanWeights p 0`, non-negative nodal and inflow values yield
`0 ≤ advectionCellMeanStep p dt dx c uLeft uRight u`. -/
theorem advectionCellMeanStep_nonneg {p : ℕ} {dt dx c uLeft uRight : ℝ}
    {u : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : |c| * dt / dx ≤ gllMeanWeights p 0)
    (hu : ∀ i, 0 ≤ u i) (hL : 0 ≤ uLeft) (hR : 0 ≤ uRight) :
    0 ≤ advectionCellMeanStep p dt dx c uLeft uRight u := by
  let M : ℝ := max (nodalMax u) (max uLeft uRight)
  exact (advectionCellMeanStep_mem_Icc (a := 0) (b := M) hp hdt hdx hcfl
    (fun i ↦ ⟨hu i, (le_nodalMax u i).trans (le_max_left _ _)⟩)
    ⟨hL, (le_max_left uLeft uRight).trans (le_max_right _ _)⟩
    ⟨hR, (le_max_right uLeft uRight).trans (le_max_right _ _)⟩).1

/-- **Full single-cell Zhang–Shu limiter + advection cycle**: if
`0 ≤ nodalMean (gllMeanWeights p) u` and `0 ≤ uLeft`, `0 ≤ uRight`, applying `squeezeLimiter`
prior to `advectionCellMeanStep` preserves non-negativity under
`|c| * dt / dx ≤ gllMeanWeights p 0`. -/
theorem advectionCellMeanStep_squeezeLimiter_nonneg {p : ℕ} {dt dx c uLeft uRight : ℝ}
    {u : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : |c| * dt / dx ≤ gllMeanWeights p 0)
    (hmean : 0 ≤ nodalMean (gllMeanWeights p) u) (hL : 0 ≤ uLeft) (hR : 0 ≤ uRight) :
    0 ≤ advectionCellMeanStep p dt dx c uLeft uRight (squeezeLimiter (gllMeanWeights p) u) :=
  advectionCellMeanStep_nonneg hp hdt hdx hcfl (squeezeLimiter_nonneg hmean) hL hR

/-- **Sharp CFL characterization of 1D GLL cell-mean positivity**: for `1 ≤ p`, `0 ≤ dt`, and
`0 < dx`, `advectionCellMeanStep` preserves non-negativity across all non-negative inputs iff
`|c| * dt / dx ≤ gllMeanWeights p 0`. -/
theorem advectionCellMeanStep_nonneg_iff_cfl {p : ℕ} {dt dx c : ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) :
    (∀ (u : Fin (p + 1) → ℝ) (uLeft uRight : ℝ),
      (∀ i, 0 ≤ u i) → 0 ≤ uLeft → 0 ≤ uRight →
        0 ≤ advectionCellMeanStep p dt dx c uLeft uRight u) ↔
      |c| * dt / dx ≤ gllMeanWeights p 0 := by
  refine ⟨fun hall ↦ ?_, fun hcfl u uLeft uRight hu hL hR ↦
    advectionCellMeanStep_nonneg hp hdt hdx hcfl hu hL hR⟩
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · let u : Fin (p + 1) → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hval := hall u 0 0 (fun i ↦ by dsimp only [u]; split_ifs <;> norm_num) le_rfl le_rfl
    have heval : advectionCellMeanStep p dt dx c 0 0 u =
        gllMeanWeights p 0 - |c| * dt / dx := by
      have hc_not_pos : ¬ 0 < c := not_lt.mpr hc_neg.le
      rw [advectionCellMeanStep_apply, nodalMean_apply]
      simp only [u, hc_not_pos, ↓reduceIte, abs_of_neg hc_neg, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]; ring
    linarith
  · simp [gllMeanWeights_nonneg hp 0]
  · let u : Fin (p + 1) → ℝ := fun i ↦ if i = Fin.last p then 1 else 0
    have hval := hall u 0 0 (fun i ↦ by dsimp only [u]; split_ifs <;> norm_num) le_rfl le_rfl
    have heval : advectionCellMeanStep p dt dx c 0 0 u =
        gllMeanWeights p 0 - |c| * dt / dx := by
      rw [advectionCellMeanStep_apply, nodalMean_apply]
      simp only [u, hc_pos, ↓reduceIte, abs_of_pos hc_pos, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, gllMeanWeights_last_eq_zero hp]; ring
    linarith
end AdvectionCellMean

/-! ### BGK relaxation, coupled/split advection–relaxation, and SSP-RK3 positivity -/
section RelaxationAndSSPRK
/-- Forward-Euler BGK collision relaxation update `f + (dt / τ) * (g - f)` over timescale `τ`. -/
noncomputable def relaxationStep (dt τ f g : ℝ) : ℝ := f + (dt / τ) * (g - f)

theorem relaxationStep_def (dt τ : ℝ) :
    relaxationStep dt τ = fun f g ↦ f + (dt / τ) * (g - f) := by
  unfold relaxationStep; rfl

@[grind =] theorem relaxationStep_apply (dt τ f g : ℝ) :
    relaxationStep dt τ f g = f + (dt / τ) * (g - f) := by
  unfold relaxationStep; rfl

@[simp, grind =] theorem relaxationStep_zero_dt (τ f g : ℝ) : relaxationStep 0 τ f g = f := by
  simp [relaxationStep_apply]

@[simp, grind =] theorem relaxationStep_self (dt τ f : ℝ) : relaxationStep dt τ f f = f := by
  simp [relaxationStep_apply]

/-- Convex-combination identity `relaxationStep dt τ f g = (1 - dt / τ) * f + (dt / τ) * g`. -/
theorem relaxationStep_eq_convex_comb (dt τ f g : ℝ) :
    relaxationStep dt τ f g = (1 - dt / τ) * f + (dt / τ) * g := by
  rw [relaxationStep_apply]; ring

/-- Identification of `relaxationStep` with `forwardEulerStep` for `y ↦ (g - y) / τ`. -/
theorem relaxationStep_eq_forwardEulerStep (dt τ f g : ℝ) :
    relaxationStep dt τ f g = forwardEulerStep (fun y : ℝ ↦ (g - y) / τ) dt f := by
  rw [relaxationStep_apply, forwardEulerStep_apply, smul_eq_mul]; ring

/-- Interval maximum principle for `relaxationStep` under `0 ≤ dt ≤ τ` and `0 < τ`. -/
theorem relaxationStep_mem_Icc {dt τ f g a b : ℝ}
    (hdt : 0 ≤ dt) (hdt_le : dt ≤ τ) (hτ : 0 < τ)
    (hf : f ∈ Set.Icc a b) (hg : g ∈ Set.Icc a b) :
    relaxationStep dt τ f g ∈ Set.Icc a b := by
  have hα_nonneg : 0 ≤ dt / τ := div_nonneg hdt hτ.le
  have h1α_nonneg : 0 ≤ 1 - dt / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hdt_le)
  rw [relaxationStep_eq_convex_comb]
  exact ⟨(show a = (1 - dt / τ) * a + (dt / τ) * a by ring).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hf.1 h1α_nonneg)
        (mul_le_mul_of_nonneg_left hg.1 hα_nonneg)),
    (add_le_add (mul_le_mul_of_nonneg_left hf.2 h1α_nonneg)
      (mul_le_mul_of_nonneg_left hg.2 hα_nonneg)).trans_eq (by ring)⟩

/-- **Positivity preservation of `relaxationStep`** under `0 ≤ dt`, `dt ≤ τ`, `0 < τ`, `0 ≤ f`,
and `0 ≤ g`. -/
theorem relaxationStep_nonneg {dt τ f g : ℝ}
    (hdt : 0 ≤ dt) (hdt_le : dt ≤ τ) (hτ : 0 < τ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ relaxationStep dt τ f g :=
  (relaxationStep_mem_Icc (a := 0) (b := max f g) hdt hdt_le hτ
    ⟨hf, le_max_left f g⟩ ⟨hg, le_max_right f g⟩).1

/-- Sharp step-size characterization of `relaxationStep` positivity for `0 < τ`. -/
theorem relaxationStep_nonneg_iff {dt τ : ℝ} (hτ : 0 < τ) :
    (∀ f g : ℝ, 0 ≤ f → 0 ≤ g → 0 ≤ relaxationStep dt τ f g) ↔ 0 ≤ dt ∧ dt ≤ τ := by
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hdt, hdt_le⟩ f g hf hg ↦
    relaxationStep_nonneg hdt hdt_le hτ hf hg⟩
  · have h01 := hall 0 1 le_rfl zero_le_one; rw [relaxationStep_apply] at h01
    have hprod := mul_nonneg (show 0 ≤ dt / τ by linarith) hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at hprod
  · have h10 := hall 1 0 zero_le_one le_rfl; rw [relaxationStep_apply] at h10
    exact (div_le_one hτ).mp (by linarith)

/-- **Operator-split (Lie–Trotter) advection–relaxation cell-mean positivity** under
`|c| * dt / dx ≤ gllMeanWeights p 0` and `0 ≤ dt ≤ τ` (`0 < τ`). -/
theorem relaxationStep_advectionCellMeanStep_nonneg {p : ℕ}
    {dt dx τ c uLeft uRight gMean : ℝ} {u : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdt_le : dt ≤ τ) (hτ : 0 < τ) (hdx : 0 < dx)
    (hcfl : |c| * dt / dx ≤ gllMeanWeights p 0)
    (hu : ∀ i, 0 ≤ u i) (hL : 0 ≤ uLeft) (hR : 0 ≤ uRight) (hg : 0 ≤ gMean) :
    0 ≤ relaxationStep dt τ (advectionCellMeanStep p dt dx c uLeft uRight u) gMean :=
  relaxationStep_nonneg hdt hdt_le hτ
    (advectionCellMeanStep_nonneg hp hdt hdx hcfl hu hL hR) hg

/-- Un-split (coupled forward-Euler) 1D Boltzmann–BGK GLL cell-mean step combining upwind
transport and BGK collision relaxation `(dt / τ) * (ḡ - ū)` in a single Euler stage. -/
noncomputable def bgkCellMeanStep (p : ℕ) (dt dx τ c uLeft uRight : ℝ)
    (u g : Fin (p + 1) → ℝ) : ℝ :=
  advectionCellMeanStep p dt dx c uLeft uRight u +
    (dt / τ) * (nodalMean (gllMeanWeights p) g - nodalMean (gllMeanWeights p) u)

theorem bgkCellMeanStep_def (p : ℕ) (dt dx τ c uLeft uRight : ℝ) :
    bgkCellMeanStep p dt dx τ c uLeft uRight =
      fun u g ↦ advectionCellMeanStep p dt dx c uLeft uRight u +
        (dt / τ) * (nodalMean (gllMeanWeights p) g - nodalMean (gllMeanWeights p) u) := by
  unfold bgkCellMeanStep; rfl

@[grind =] theorem bgkCellMeanStep_apply (p : ℕ) (dt dx τ c uLeft uRight : ℝ)
    (u g : Fin (p + 1) → ℝ) :
    bgkCellMeanStep p dt dx τ c uLeft uRight u g =
      advectionCellMeanStep p dt dx c uLeft uRight u +
        (dt / τ) * (nodalMean (gllMeanWeights p) g - nodalMean (gllMeanWeights p) u) := by
  unfold bgkCellMeanStep; rfl

/-- **Interval maximum principle for the coupled 1D Boltzmann–BGK cell-mean step** under
`1 ≤ p`, `0 ≤ dt`, `0 < dx`, `0 < τ`, and `|c| * dt / dx ≤ (1 - dt / τ) * gllMeanWeights p 0`. -/
theorem bgkCellMeanStep_mem_Icc {p : ℕ} {dt dx τ c uLeft uRight a b : ℝ}
    {u g : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hτ : 0 < τ)
    (hcfl : |c| * dt / dx ≤ (1 - dt / τ) * gllMeanWeights p 0)
    (hu : ∀ i, u i ∈ Set.Icc a b) (hg : ∀ i, g i ∈ Set.Icc a b)
    (hL : uLeft ∈ Set.Icc a b) (hR : uRight ∈ Set.Icc a b) :
    bgkCellMeanStep p dt dx τ c uLeft uRight u g ∈ Set.Icc a b :=
  upwindRelaxedMean_mem_Icc hp hdt hdx (div_nonneg hdt hτ.le) hcfl hu hg hL hR

/-- **Coupled 1D Boltzmann–BGK GLL cell-mean positivity** under `1 ≤ p`, `0 ≤ dt`, `0 < dx`,
`0 < τ`, and `|c| * dt / dx ≤ (1 - dt / τ) * gllMeanWeights p 0`. -/
theorem bgkCellMeanStep_nonneg {p : ℕ} {dt dx τ c uLeft uRight : ℝ}
    {u g : Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hτ : 0 < τ)
    (hcfl : |c| * dt / dx ≤ (1 - dt / τ) * gllMeanWeights p 0)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ g i) (hL : 0 ≤ uLeft) (hR : 0 ≤ uRight) :
    0 ≤ bgkCellMeanStep p dt dx τ c uLeft uRight u g := by
  let M : ℝ := max (max (nodalMax u) (nodalMax g)) (max uLeft uRight)
  exact (bgkCellMeanStep_mem_Icc (a := 0) (b := M) hp hdt hdx hτ hcfl
    (fun i ↦ ⟨hu i, (le_nodalMax u i).trans ((le_max_left _ _).trans (le_max_left _ _))⟩)
    (fun i ↦ ⟨hg i, (le_nodalMax g i).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
    ⟨hL, (le_max_left uLeft uRight).trans (le_max_right _ _)⟩
    ⟨hR, (le_max_right uLeft uRight).trans (le_max_right _ _)⟩).1

private theorem convexOn_negPart_nodalMax {ι : Type*} [Fintype ι] [Nonempty ι] :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ nodalMax (fun e ↦ max (-y e) 0)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  rw [nodalMax_le_iff]; intro e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (max_le (by nlinarith [le_max_left (-x e) 0, le_max_left (-y e) 0])
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_nodalMax (fun k ↦ max (-x k) 0) e) ha)
      (mul_le_mul_of_nonneg_left (le_nodalMax (fun k ↦ max (-y k) 0) e) hb))

/-- **SSP-RK3 positivity transfer via `shuOsherRK3_strong_stability`**: if forward Euler contracts
`y ↦ nodalMax (fun e ↦ max (-y e) 0)` on `[0, τ_FE]`, then for `∀ e, 0 ≤ y₀ e` and `0 ≤ Δt ≤ τ_FE`,
all stages `0 ≤ k ≤ 3` of `shuOsherRK3` remain pointwise non-negative. -/
theorem shuOsherRK3_nonneg_of_forwardEuler {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : (ι → ℝ) → (ι → ℝ)} {τ_FE Δt : ℝ} {y₀ : ι → ℝ}
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ y : ι → ℝ,
      nodalMax (fun e ↦ max (-forwardEulerStep L τ y e) 0) ≤
        nodalMax (fun e ↦ max (-y e) 0))
    (hy₀ : ∀ e, 0 ≤ y₀ e) (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ k ≤ 3, ∀ e, 0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ k e) ∧
      ∀ e, 0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ 3 e := by
  have hy₀_J : nodalMax (fun e ↦ max (-y₀ e) 0) ≤ 0 :=
    nodalMax_le_iff.mpr fun e ↦ max_le (by linarith [hy₀ e]) le_rfl
  obtain ⟨hall, _⟩ := shuOsherRK3_strong_stability (J := fun y : ι → ℝ ↦
      nodalMax (fun e ↦ max (-y e) 0)) y₀ convexOn_negPart_nodalMax hFE hΔt_nonneg hΔt_le
  have hstage : ∀ k ≤ 3, ∀ e,
      0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ k e := fun k hk e ↦ by
    have hle := (le_nodalMax (fun j ↦ max (-shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      L Δt y₀ k j) 0) e).trans ((hall k hk).trans hy₀_J)
    linarith [(le_max_left _ _).trans hle]
  exact ⟨hstage, hstage 3 le_rfl⟩

/-- **SSP-RK3 positivity for BGK collision relaxation** via `shuOsherRK3_strong_stability`:
evolving `y' = (g - y) / τ` with `shuOsherRK3` preserves non-negativity across all stages
`0 ≤ k ≤ 3` whenever `0 < τ`, `0 ≤ Δt ≤ τ`, `0 ≤ y₀`, and `0 ≤ g`. -/
theorem shuOsherRK3_relaxation_nonneg {τ Δt y₀ g : ℝ}
    (hτ : 0 < τ) (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ) (hy₀ : 0 ≤ y₀) (hg : 0 ≤ g) :
    ∀ k ≤ 3,
      0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun y : ℝ ↦ (g - y) / τ) Δt y₀ k := by
  have hJ_conv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ max (-y) 0) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩; simp only [smul_eq_mul]
    exact max_le (by nlinarith [le_max_left (-x) 0, le_max_left (-y) 0])
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  obtain ⟨hall, _⟩ := shuOsherRK3_strong_stability (J := fun y : ℝ ↦ max (-y) 0)
    (L := fun y : ℝ ↦ (g - y) / τ) (τ_FE := τ) y₀ hJ_conv
    (fun dt hdt y ↦ by
      have hα_nonneg : 0 ≤ dt / τ := div_nonneg hdt.1 hτ.le
      have h1α_nonneg : 0 ≤ 1 - dt / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hdt.2)
      have hfe : forwardEulerStep (fun z : ℝ ↦ (g - z) / τ) dt y =
          (1 - dt / τ) * y + (dt / τ) * g := by rw [forwardEulerStep_apply, smul_eq_mul]; ring
      rw [hfe]; refine max_le ?_ (le_max_right _ _)
      have hneg : -((1 - dt / τ) * y + (dt / τ) * g) ≤ (1 - dt / τ) * max (-y) 0 := by
        nlinarith [le_max_left (-y) 0, mul_nonneg hα_nonneg hg]
      exact hneg.trans (mul_le_of_le_one_left (le_max_right _ _) (by linarith)))
    hΔt_nonneg hΔt_le
  intro k hk
  have h0 : max (-y₀) 0 ≤ 0 := max_le (by linarith) le_rfl
  linarith [(le_max_left _ _).trans ((hall k hk).trans h0)]

/-- **Convex-set invariance of the 3-stage, 3rd-order Shu–Osher scheme**: if `S` is a convex subset
of `V` preserved by `forwardEulerStep L τ` for all `τ ∈ [0, τ_FE]`, then for `u₀ ∈ S` and
`0 ≤ Δt ≤ τ_FE`, every stage `0 ≤ k ≤ 3` of `shuOsherRK3` lies in `S`. -/
theorem shuOsherRK3_mem_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {L : V → V} {τ_FE Δt : ℝ} {u₀ : V}
    (hS : Convex ℝ S) (hu₀ : u₀ ∈ S)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u ∈ S, forwardEulerStep L τ u ∈ S)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    ∀ k ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k ∈ S := by
  have hid := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L Δt u₀)
  have h10 := hid 1; rw [Fin.sum_univ_three] at h10
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide),
    one_smul, zero_smul, add_zero, shuOsherStages_zero] at h10
  have h20 := hid 2; rw [Fin.sum_univ_three] at h20
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
    zero_smul, add_zero, shuOsherStages_zero] at h20
  have hout := shuOsherStages_three_eq_stageOut L Δt u₀
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at hout
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, shuOsherStages_zero] at hout
  set u1 := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1
  set u2 := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2
  have hu1_mem : u1 ∈ S :=
    (show u1 = forwardEulerStep L Δt u₀ by simpa [forwardEulerStep_apply] using h10.symm) ▸
      hFE Δt ⟨hΔt_nonneg, hΔt_le⟩ u₀ hu₀
  have hu2_mem : u2 ∈ S := by
    have hfe1 := congrArg (· + Δt • L u1) h10.symm
    have hu2_eq : u2 = (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • forwardEulerStep L Δt u1 := by
      rw [← h20, forwardEulerStep_apply, hfe1]; module
    rw [hu2_eq]; exact hS hu₀ (hFE Δt ⟨hΔt_nonneg, hΔt_le⟩ u1 hu1_mem)
      (by norm_num) (by norm_num) (by norm_num)
  have hu3_mem : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 ∈ S := by
    have hfe2 := congrArg (· + Δt • L u2) h20.symm
    have hu3_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 =
        (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • forwardEulerStep L Δt u2 := by
      rw [hout, forwardEulerStep_apply, hfe2]; module
    rw [hu3_eq]; exact hS hu₀ (hFE Δt ⟨hΔt_nonneg, hΔt_le⟩ u2 hu2_mem)
      (by norm_num) (by norm_num) (by norm_num)
  intro k hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · simpa using hu₀
  · exact hu1_mem
  · exact hu2_mem
  · exact hu3_mem

/-- Semi-discrete 1D periodic strong-form GLL flux-reconstruction ($g_{\mathrm{DG}}$ / nodal DG)
operator with Zhang–Shu `squeezeLimiter`, upwind interface fluxes, and BGK collision relaxation
toward equilibrium `g` on a `(K + 1)`-cell mesh (`Fin (K + 1) → Fin (p + 1) → ℝ`). -/
noncomputable def periodicGllBgkOperator (K p : ℕ) (dx τ c : ℝ)
    (g u : Fin (K + 1) → Fin (p + 1) → ℝ) (e : Fin (K + 1)) (i : Fin (p + 1)) : ℝ :=
  let uLim : Fin (K + 1) → Fin (p + 1) → ℝ := fun k ↦ squeezeLimiter (gllMeanWeights p) (u k)
  let prevCell : Fin (K + 1) := ⟨(e.val + K) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  let nextCell : Fin (K + 1) := ⟨(e.val + 1) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  let fR : ℝ := if 0 < c then c * uLim e (Fin.last p) else c * uLim nextCell 0
  let fL : ℝ := if 0 < c then c * uLim prevCell (Fin.last p) else c * uLim e 0
  (g e i - uLim e i) / τ -
    (c / dx) * (∑ j : Fin (p + 1),
      DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes p) i j * uLim e j) -
    (if i = Fin.last p then
      (fR - c * uLim e (Fin.last p)) / (dx * gllMeanWeights p (Fin.last p)) else 0) +
    (if i = 0 then (fL - c * uLim e 0) / (dx * gllMeanWeights p 0) else 0)

theorem periodicGllBgkOperator_def (K p : ℕ) (dx τ c : ℝ)
    (g u : Fin (K + 1) → Fin (p + 1) → ℝ) :
    periodicGllBgkOperator K p dx τ c g u = fun e i ↦
      let uLim : Fin (K + 1) → Fin (p + 1) → ℝ := fun k ↦ squeezeLimiter (gllMeanWeights p) (u k)
      let prevCell : Fin (K + 1) := ⟨(e.val + K) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
      let nextCell : Fin (K + 1) := ⟨(e.val + 1) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
      let fR : ℝ := if 0 < c then c * uLim e (Fin.last p) else c * uLim nextCell 0
      let fL : ℝ := if 0 < c then c * uLim prevCell (Fin.last p) else c * uLim e 0
      (g e i - uLim e i) / τ -
        (c / dx) * (∑ j : Fin (p + 1),
          DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes p) i j * uLim e j) -
        (if i = Fin.last p then
          (fR - c * uLim e (Fin.last p)) / (dx * gllMeanWeights p (Fin.last p)) else 0) +
        (if i = 0 then (fL - c * uLim e 0) / (dx * gllMeanWeights p 0) else 0) := by
  unfold periodicGllBgkOperator; rfl

@[grind =] theorem periodicGllBgkOperator_apply (K p : ℕ) (dx τ c : ℝ)
    (g u : Fin (K + 1) → Fin (p + 1) → ℝ) (e : Fin (K + 1)) (i : Fin (p + 1)) :
    periodicGllBgkOperator K p dx τ c g u e i =
      let uLim : Fin (K + 1) → Fin (p + 1) → ℝ := fun k ↦ squeezeLimiter (gllMeanWeights p) (u k)
      let prevCell : Fin (K + 1) := ⟨(e.val + K) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
      let nextCell : Fin (K + 1) := ⟨(e.val + 1) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
      let fR : ℝ := if 0 < c then c * uLim e (Fin.last p) else c * uLim nextCell 0
      let fL : ℝ := if 0 < c then c * uLim prevCell (Fin.last p) else c * uLim e 0
      (g e i - uLim e i) / τ -
        (c / dx) * (∑ j : Fin (p + 1),
          DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes p) i j * uLim e j) -
        (if i = Fin.last p then
          (fR - c * uLim e (Fin.last p)) / (dx * gllMeanWeights p (Fin.last p)) else 0) +
        (if i = 0 then (fL - c * uLim e 0) / (dx * gllMeanWeights p 0) else 0) := by
  unfold periodicGllBgkOperator; rfl

/-- **Exact cell-mean reduction of the strong-form 1D GLL FR + BGK forward-Euler step**: by GLL
summation-by-parts and squeeze-limiter conservation, the GLL cell mean after `forwardEulerStep`
of `periodicGllBgkOperator` equals `bgkCellMeanStep` on the squeeze-limited nodal states. -/
theorem nodalMean_forwardEuler_periodicGllBgkOperator {K p : ℕ} (hp : 1 ≤ p)
    {dt dx τ c : ℝ} (hdx : dx ≠ 0)
    (g u : Fin (K + 1) → Fin (p + 1) → ℝ) (e : Fin (K + 1)) :
    let uLim := fun k ↦ squeezeLimiter (gllMeanWeights p) (u k)
    let prevCell : Fin (K + 1) := ⟨(e.val + K) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
    let nextCell : Fin (K + 1) := ⟨(e.val + 1) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
    nodalMean (gllMeanWeights p)
        (forwardEulerStep (periodicGllBgkOperator K p dx τ c g) dt u e) =
      bgkCellMeanStep p dt dx τ c (uLim prevCell (Fin.last p)) (uLim nextCell 0)
        (uLim e) (g e) := by
  dsimp only
  set uLim : Fin (K + 1) → Fin (p + 1) → ℝ := fun k ↦ squeezeLimiter (gllMeanWeights p) (u k)
  set prevCell : Fin (K + 1) := ⟨(e.val + K) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  set nextCell : Fin (K + 1) := ⟨(e.val + 1) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  set fR : ℝ := if 0 < c then c * uLim e (Fin.last p) else c * uLim nextCell 0
  set fL : ℝ := if 0 < c then c * uLim prevCell (Fin.last p) else c * uLim e 0
  have hm_pos_last : gllMeanWeights p (Fin.last p) ≠ 0 := (gllMeanWeights_pos hp (Fin.last p)).ne'
  have hm_pos_zero : gllMeanWeights p 0 ≠ 0 := (gllMeanWeights_pos hp 0).ne'
  have hmean_lim : nodalMean (gllMeanWeights p) (uLim e) = nodalMean (gllMeanWeights p) (u e) :=
    nodalMean_squeezeLimiter (sum_gllMeanWeights hp) (u e)
  have hvol : ∑ i : Fin (p + 1), gllMeanWeights p i *
      (∑ j : Fin (p + 1),
        DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes p) i j * uLim e j) =
      uLim e (Fin.last p) - uLim e 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_gllMeanWeights_mul_diffMatrix1D hp, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfaceR : ∑ i : Fin (p + 1), gllMeanWeights p i *
      (if i = Fin.last p then
        (fR - c * uLim e (Fin.last p)) / (dx * gllMeanWeights p (Fin.last p)) else 0) =
      (fR - c * uLim e (Fin.last p)) / dx := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hdx, hm_pos_last]
  have hfaceL : ∑ i : Fin (p + 1), gllMeanWeights p i *
      (if i = 0 then (fL - c * uLim e 0) / (dx * gllMeanWeights p 0) else 0) =
      (fL - c * uLim e 0) / dx := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hdx, hm_pos_zero]
  have hbgk : ∑ i : Fin (p + 1), gllMeanWeights p i * ((g e i - uLim e i) / τ) =
      (nodalMean (gllMeanWeights p) (g e) - nodalMean (gllMeanWeights p) (uLim e)) / τ := by
    rw [nodalMean_apply, nodalMean_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep : forwardEulerStep (periodicGllBgkOperator K p dx τ c g) dt u e =
      fun i ↦ u e i + dt * periodicGllBgkOperator K p dx τ c g u e i := by
    ext i; rw [forwardEulerStep_apply]; rfl
  rw [hstep, nodalMean_apply]
  have hlin : ∀ i : Fin (p + 1),
      gllMeanWeights p i * (u e i + dt * periodicGllBgkOperator K p dx τ c g u e i) =
        gllMeanWeights p i * u e i +
          dt * (gllMeanWeights p i * ((g e i - uLim e i) / τ) -
            (c / dx) * (gllMeanWeights p i * ∑ j, DiscontinuousGalerkin.diffMatrix1D
              (Quadrature.gaussLobattoUnitNodes p) i j * uLim e j) -
            gllMeanWeights p i * (if i = Fin.last p then
              (fR - c * uLim e (Fin.last p)) / (dx * gllMeanWeights p (Fin.last p)) else 0) +
            gllMeanWeights p i * (if i = 0 then
              (fL - c * uLim e 0) / (dx * gllMeanWeights p 0) else 0)) := fun i ↦ by
    rw [periodicGllBgkOperator_apply]; dsimp only; ring
  simp_rw [hlin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hvol, hfaceR, hfaceL, hbgk, ← nodalMean_apply,
    ← hmean_lim, bgkCellMeanStep_apply, advectionCellMeanStep_apply]
  dsimp only [fR, fL]; field_simp [hdx]; ring

/-- **SSP-RK3 cell-mean positivity for 1D periodic high-order GLL FR + squeeze limiter + BGK**:
under `1 ≤ p`, `0 < dx`, `0 < τ`, `∀ e i, 0 ≤ g e i`, and `0 ≤ Δt ≤ dtMax` with
`|c| * dtMax / dx ≤ (1 - dtMax / τ) * gllMeanWeights p 0`, all stages `0 ≤ k ≤ 3` of
`shuOsherRK3` preserve non-negative GLL cell means across every mesh cell. -/
theorem shuOsherRK3_periodicGllBgk_cellMean_nonneg {K p : ℕ}
    {dx τ c dtMax Δt : ℝ} {g u₀ : Fin (K + 1) → Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdx : 0 < dx) (hτ : 0 < τ)
    (hcfl : |c| * dtMax / dx ≤ (1 - dtMax / τ) * gllMeanWeights p 0)
    (hg : ∀ e i, 0 ≤ g e i) (hu₀ : ∀ e, 0 ≤ nodalMean (gllMeanWeights p) (u₀ e))
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ dtMax) :
    ∀ k ≤ 3, ∀ e,
      0 ≤ nodalMean (gllMeanWeights p)
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (periodicGllBgkOperator K p dx τ c g) Δt u₀ k e) := by
  let S : Set (Fin (K + 1) → Fin (p + 1) → ℝ) :=
    {u | ∀ e, 0 ≤ nodalMean (gllMeanWeights p) (u e)}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb _ e ↦ by
    change 0 ≤ nodalMean (gllMeanWeights p) (a • x e + b • y e)
    rw [nodalMean_add, nodalMean_smul, nodalMean_smul]
    exact add_nonneg (mul_nonneg ha (hx e)) (mul_nonneg hb (hy e))
  have hFE : ∀ dt ∈ Set.Icc 0 dtMax, ∀ u ∈ S,
      forwardEulerStep (periodicGllBgkOperator K p dx τ c g) dt u ∈ S := by
    intro dt hdt u hu e
    have hcfl_dt : |c| * dt / dx ≤ (1 - dt / τ) * gllMeanWeights p 0 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdt.2 (abs_nonneg c)) hdx.le).trans
        (hcfl.trans (mul_le_mul_of_nonneg_right
          (sub_le_sub_left (div_le_div_of_nonneg_right hdt.2 hτ.le) 1)
          (gllMeanWeights_nonneg hp 0)))
    rw [nodalMean_forwardEuler_periodicGllBgkOperator hp hdx.ne' g u e]
    exact bgkCellMeanStep_nonneg hp hdt.1 hdx hτ hcfl_dt
      (squeezeLimiter_nonneg (hu e)) (hg e)
      (squeezeLimiter_nonneg (hu _) _) (squeezeLimiter_nonneg (hu _) _)
  exact shuOsherRK3_mem_of_convex hS_conv hu₀ hFE hΔt_nonneg hΔt_le

/-- **Pointwise nodal positivity after full 3-stage SSP-RK3 + Zhang–Shu squeeze limiting**:
applying `squeezeLimiter` to the final RK3 stage `u^{(3)}` yields a conservative, globally
pointwise non-negative GLL nodal state on every cell. -/
theorem squeezeLimiter_shuOsherRK3_periodicGllBgk_nonneg {K p : ℕ}
    {dx τ c dtMax Δt : ℝ} {g u₀ : Fin (K + 1) → Fin (p + 1) → ℝ}
    (hp : 1 ≤ p) (hdx : 0 < dx) (hτ : 0 < τ)
    (hcfl : |c| * dtMax / dx ≤ (1 - dtMax / τ) * gllMeanWeights p 0)
    (hg : ∀ e i, 0 ≤ g e i) (hu₀ : ∀ e, 0 ≤ nodalMean (gllMeanWeights p) (u₀ e))
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ dtMax) (e : Fin (K + 1)) :
    let u3 := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (periodicGllBgkOperator K p dx τ c g) Δt u₀ 3
    (nodalMean (gllMeanWeights p) (squeezeLimiter (gllMeanWeights p) (u3 e)) =
        nodalMean (gllMeanWeights p) (u3 e)) ∧
      ∀ i : Fin (p + 1), 0 ≤ squeezeLimiter (gllMeanWeights p) (u3 e) i := by
  dsimp only
  have hmean := shuOsherRK3_periodicGllBgk_cellMean_nonneg hp hdx hτ hcfl hg hu₀
    hΔt_nonneg hΔt_le 3 le_rfl e
  exact ⟨nodalMean_squeezeLimiter (sum_gllMeanWeights hp) _, squeezeLimiter_nonneg hmean⟩
end RelaxationAndSSPRK

/-! ### Explicit low-order GLL weights, non-vacuity witnesses, and CFL sharpness counterexample -/
section ConcreteWitnesses
/-- Explicit normalized `2`-point (`p = 1`, linear $\mathbb{P}_1$) GLL cell-mean weights
`![1/2, 1/2]`. -/
theorem gllMeanWeights_one : gllMeanWeights 1 = ![(1 / 2 : ℝ), 1 / 2] := by
  ext i
  rw [gllMeanWeights_eq_unitWeights,
    Quadrature.gaussLobattoUnitRule_one_eq_closedNewtonCotesRule_one,
    Quadrature.closedNewtonCotesRule_one]

/-- Explicit `3`-point (`p = 2`, quadratic $\mathbb{P}_2$) unit GLL nodes `![0, 1/2, 1]`. -/
theorem gaussLobattoUnitNodes_two :
    Quadrature.gaussLobattoUnitNodes 2 = ![(0 : ℝ), 1 / 2, 1] := by
  ext i; fin_cases i
  · exact Quadrature.gaussLobattoUnitNodes_zero 2
  · have hsymm := gaussLobattoUnitNodes_rev (p := 2) (by decide) 1
    have hrev : (1 : Fin 3).rev = 1 := rfl
    rw [hrev] at hsymm; change Quadrature.gaussLobattoUnitNodes 2 1 = 1 / 2; linarith
  · exact Quadrature.gaussLobattoUnitNodes_last (M := 2) (by decide)

/-- Explicit normalized `3`-point (`p = 2`, quadratic $\mathbb{P}_2$, Simpson's rule) GLL
cell-mean weights `![1/6, 2/3, 1/6]`. -/
theorem gllMeanWeights_two : gllMeanWeights 2 = ![(1 / 6 : ℝ), 2 / 3, 1 / 6] := by
  let Q : Quadrature.UnitRule 3 :=
    ⟨Quadrature.gaussLobattoUnitNodes 2, ![(1 / 6 : ℝ), 2 / 3, 1 / 6]⟩
  have hQ_exact : Q.IsExactOfDegree 2 :=
    Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl <;>
        simp [Q, gaussLobattoUnitNodes_two, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three] <;>
        norm_num
  have hEq : Q = Quadrature.gaussLobattoUnitRule 2 := by
    rw [Quadrature.gaussLobattoUnitRule_def]
    exact Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_gaussLobattoUnitNodes 2) hQ_exact
  ext i; rw [gllMeanWeights_eq_unitWeights, ← hEq]

/-- **Concrete non-vacuity witness on quadratic $\mathbb{P}_2$ GLL nodes (`p = 2`)**: the genuinely
oscillatory state `u = ![-1, 1, -1/2]` has strictly negative minimum `-1 < 0`, strictly positive
GLL cell mean `5/12 > 0`, interior squeeze factor `squeezeFactor = 5/17 ∈ (0, 1)`, conserved mean
`5/12`, and exact post-limiter minimum `0`. -/
private theorem squeezeLimiter_p2_oscillatory_witness :
    let m := gllMeanWeights 2
    let u : Fin 3 → ℝ := ![-1, 1, -1 / 2]
    nodalMin u = -1 ∧ nodalMean m u = 5 / 12 ∧ squeezeFactor m u = 5 / 17 ∧
      nodalMean m (squeezeLimiter m u) = 5 / 12 ∧ nodalMin (squeezeLimiter m u) = 0 ∧
      ∀ i : Fin 3, 0 ≤ squeezeLimiter m u i := by
  dsimp only
  have hmin : nodalMin (![-1, 1, -1 / 2] : Fin 3 → ℝ) = -1 := by
    refine le_antisymm ?_ (le_nodalMin_iff.mpr fun i ↦ by fin_cases i <;> norm_num)
    exact (nodalMin_le (![-1, 1, -1 / 2] : Fin 3 → ℝ) 0).trans_eq (by norm_num)
  have hmean : nodalMean (gllMeanWeights 2) ![-1, 1, -1 / 2] = 5 / 12 := by
    rw [nodalMean_apply, gllMeanWeights_two, Fin.sum_univ_three]; norm_num
  have hθ : squeezeFactor (gllMeanWeights 2) ![-1, 1, -1 / 2] = 5 / 17 := by
    rw [squeezeFactor_eq_div_of_neg_min (by linarith) (by linarith), hmean, hmin]; norm_num
  refine ⟨hmin, hmean, hθ, ?_, ?_, squeezeLimiter_nonneg (by linarith)⟩
  · rw [nodalMean_squeezeLimiter (sum_gllMeanWeights (by decide)), hmean]
  · exact nodalMin_squeezeLimiter_eq_zero_of_neg_min (by linarith) (by linarith)

/-- **Concrete CFL-violation sharpness counterexample on quadratic $\mathbb{P}_2$ GLL nodes**:
at `p = 2`, `dx = 1`, `c = 1`, and `dt = 1 / 4`, the Courant ratio `|c| * dt / dx = 1 / 4` exceeds
`gllMeanWeights 2 0 = 1 / 6`, and the non-negative state `u = ![0, 0, 1]` with `uLeft = uRight = 0`
evolves to `-1 / 12 < 0`. -/
theorem advectionCellMeanStep_p2_cfl_violation_neg :
    let u : Fin 3 → ℝ := ![0, 0, 1]
    (∀ i : Fin 3, 0 ≤ u i) ∧ gllMeanWeights 2 0 < |(1 : ℝ)| * (1 / 4) / 1 ∧
      advectionCellMeanStep 2 (1 / 4) 1 1 0 0 u = -1 / 12 ∧
      advectionCellMeanStep 2 (1 / 4) 1 1 0 0 u < 0 := by
  dsimp only
  have hu : ∀ i : Fin 3, 0 ≤ (![0, 0, 1] : Fin 3 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hcfl_gt : gllMeanWeights 2 0 < |(1 : ℝ)| * (1 / 4) / 1 := by
    rw [gllMeanWeights_two]; norm_num
  have hstep : advectionCellMeanStep 2 (1 / 4) 1 1 0 0 ![0, 0, 1] = -1 / 12 := by
    rw [advectionCellMeanStep_apply, nodalMean_apply, gllMeanWeights_two, Fin.sum_univ_three]
    norm_num
  exact ⟨hu, hcfl_gt, hstep, by linarith⟩
end ConcreteWitnesses

end PaperLib.NumericalAnalysis.FluxReconstruction
