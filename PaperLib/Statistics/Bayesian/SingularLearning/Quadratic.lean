module

public import PaperLib.Statistics.Bayesian.SingularLearning.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Compactness.Compact

/-!
# Positive Definite Quadratic Forms and Local Learning Coefficients

This module formalizes Watanabe's regular/quadratic local learning coefficient results on finite
coordinate spaces `ι → ℝ`:

1. **Positive definite degree-2 homogeneous forms**: any continuous `Q : (ι → ℝ) → ℝ` satisfying
   `Q (t • z) = t ^ 2 * Q z` for all `t : ℝ` and `Q z > 0` for all `z ≠ 0` satisfies global
   two-sided bounds `c * ∑ i, (z i) ^ 2 ≤ Q z ≤ C * ∑ i, (z i) ^ 2` with `0 < c ≤ C`, hence
   `LocalAsympEquivAt Q (fun z ↦ ∑ i, (z i) ^ 2) 0`.
2. **Taylor remainder domination**: if `F = Q + R` with `Q` continuous, homogeneous of
   degree `2`, and positive definite, and `|R z| ≤ M * (∑ i, (z i) ^ 2) ^ (3 / 2)` (more
   generally, `R z = o(∑ i, (z i) ^ 2)`) near `0`, then
   `LocalAsympEquivAt F (fun z ↦ ∑ i, (z i) ^ 2) 0`.
   For any `C²`, `C³`, or analytic function `F ≥ 0` near `x₀` with `F x₀ = 0`, its Hessian
   quadratic part `hessianQuadraticPart F x₀ z = (1 / 2) * D²F(x₀)(z, z)` is extracted directly
   by Taylor's theorem (`o(‖z‖²)` for `C²`, `O(‖z‖³)` for `C³` and analytic).
3. **Standard quadratic form RLCT**: `K(z) = ∑ i : ι, (z i) ^ 2` on `ι → ℝ` has
   `HasLocalRLCTAt K 0 ((Fintype.card ι : ℝ) / 2) 1` by elementary box comparison against
   `Metric.ball 0 (Real.sqrt (ε / d)) ⊆ {∑ z_i^2 < ε} ⊆ Metric.ball 0 (Real.sqrt ε)`.
4. **Specialization to `Matrix.PosDef` and regular smooth/analytic germs**: if `A : Matrix ι ι ℝ`
   is positive definite, `z ↦ dotProduct z (A.mulVec z)` has local RLCT
   `((Fintype.card ι : ℝ) / 2, 1)` at `0`; likewise any `C²`/`C³`/analytic `F ≥ 0` near `x₀`
   with `F x₀ = 0` and positive-definite `hessianQuadraticPart F x₀` has local RLCT
   `((Fintype.card ι : ℝ) / 2, 1)` at `x₀`.

## Main declarations

- `PaperLib.ProbabilityTheory.exists_bounds_sum_sq_of_homogeneous_posDef`
- `PaperLib.ProbabilityTheory.localAsympEquivAt_sum_sq_of_homogeneous_posDef`
- `PaperLib.ProbabilityTheory.localAsympEquivAt_sum_sq_of_posDef_add_remainder`
- `PaperLib.ProbabilityTheory.localAsympEquivAt_sum_sq_of_posDef_cubic_remainder`
- `PaperLib.ProbabilityTheory.localAsympEquivAt_sum_sq_of_matrixPosDef`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_sum_sq`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_of_posDef_quadraticPart`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_of_matrixPosDef`
- `PaperLib.ProbabilityTheory.hessianQuadraticPart`
- `PaperLib.ProbabilityTheory.eventually_abs_sub_hessianQuadraticPart_le_of_contDiffAt_two`
- `PaperLib.ProbabilityTheory.eventually_abs_sub_hessianQuadraticPart_le_of_contDiffAt_three`
- `PaperLib.ProbabilityTheory.eventually_abs_sub_hessianQuadraticPart_le_of_analyticAt`
- `PaperLib.ProbabilityTheory.localAsympEquivAt_hessianQuadraticPart_of_contDiffAt_two`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_of_contDiffAt_two_hessianPosDef`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_of_contDiffAt_three_hessianPosDef`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_of_analyticAt_hessianPosDef`
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section QuadraticRLCT

variable {ι : Type*} [Fintype ι]

/-- Sum of squares `∑ i : ι, (z i) ^ 2` is bounded above by `card ι * ‖z‖ ^ 2`. -/
lemma sum_sq_le_card_mul_norm_sq (z : ι → ℝ) :
    ∑ i : ι, (z i) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖z‖ ^ 2 := by
  calc ∑ i : ι, (z i) ^ 2
      ≤ ∑ _i : ι, ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h : |z i| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
        nlinarith [sq_abs (z i), abs_nonneg (z i), norm_nonneg z]
    _ = (Fintype.card ι : ℝ) * ‖z‖ ^ 2 := by simp

/-- Each coordinate square is bounded above by `∑ i : ι, (z i) ^ 2`, hence
`‖z‖ ^ 2 ≤ ∑ i : ι, (z i) ^ 2`. -/
lemma norm_sq_le_sum_sq (z : ι → ℝ) :
    ‖z‖ ^ 2 ≤ ∑ i : ι, (z i) ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnorm_le : ‖z‖ ≤ Real.sqrt (∑ i : ι, (z i) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs]
      have h1 : (z i) ^ 2 ≤ ∑ j : ι, (z j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (z j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      calc |z i| = Real.sqrt ((z i) ^ 2) := (Real.sqrt_sq_eq_abs (z i)).symm
        _ ≤ Real.sqrt (∑ j : ι, (z j) ^ 2) := Real.sqrt_le_sqrt h1
    have hsum_nn : 0 ≤ ∑ i : ι, (z i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (∑ i : ι, (z i) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg z) hnorm_le 2
      _ = ∑ i : ι, (z i) ^ 2 := Real.sq_sqrt hsum_nn

/-- Global two-sided equivalence of any continuous, degree-2 homogeneous, positive-definite
function `Q : (ι → ℝ) → ℝ` with `∑ i, (z i) ^ 2`. -/
theorem exists_bounds_sum_sq_of_homogeneous_posDef {Q : (ι → ℝ) → ℝ}
    (hQ_cont : Continuous Q)
    (hQ_hom : ∀ (t : ℝ) (z : ι → ℝ), Q (t • z) = t ^ 2 * Q z)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < Q z) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ι → ℝ,
      c * (∑ i : ι, (z i) ^ 2) ≤ Q z ∧ Q z ≤ C * (∑ i : ι, (z i) ^ 2) := by
  by_cases hI : IsEmpty ι
  · refine ⟨1, 1, one_pos, one_pos, fun z ↦ ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    have hQ0 : Q 0 = 0 := by
      have h := hQ_hom 0 0
      simpa using h
    simp [hQ0]
  · rw [not_isEmpty_iff] at hI
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    set S : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : ι → ℝ) 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hI
      refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hle : ‖(fun _ : ι ↦ (1 : ℝ))‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
      have hge : (1 : ℝ) ≤ ‖(fun _ : ι ↦ (1 : ℝ))‖ := by
        simpa using norm_le_pi_norm (fun _ : ι ↦ (1 : ℝ)) i₀
      exact le_antisymm hle hge
    obtain ⟨u_min, hu_min_mem, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont.continuousOn
    obtain ⟨u_max, hu_max_mem, hu_max⟩ := hS_comp.exists_isMaxOn hS_ne hQ_cont.continuousOn
    have hu_min_ne : u_min ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hu_min_mem
      norm_num at hu_min_mem
    have hu_max_ne : u_max ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hu_max_mem
      norm_num at hu_max_mem
    have hm_pos : 0 < Q u_min := hQ_pos u_min hu_min_ne
    have hM_pos : 0 < Q u_max := hQ_pos u_max hu_max_ne
    refine ⟨Q u_min / (Fintype.card ι : ℝ), Q u_max, div_pos hm_pos hcard_pos, hM_pos, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz
      have hQ0 : Q 0 = 0 := by
        have h := hQ_hom 0 0
        simpa using h
      simp [hQ0]
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      set u : ι → ℝ := (‖z‖⁻¹) • z
      have hu_mem : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
      have hzu : z = ‖z‖ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hnz.ne', one_smul]
      have hQz : Q z = ‖z‖ ^ 2 * Q u := by
        conv_lhs => rw [hzu]
        exact hQ_hom ‖z‖ u
      have hQu_lo : Q u_min ≤ Q u := hu_min hu_mem
      have hQu_hi : Q u ≤ Q u_max := hu_max hu_mem
      constructor
      · calc Q u_min / (Fintype.card ι : ℝ) * ∑ i : ι, (z i) ^ 2
            ≤ Q u_min / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_sq_le_card_mul_norm_sq z) (by positivity)
          _ = ‖z‖ ^ 2 * Q u_min := by field_simp [hcard_pos.ne']
          _ ≤ ‖z‖ ^ 2 * Q u := mul_le_mul_of_nonneg_left hQu_lo (sq_nonneg _)
          _ = Q z := hQz.symm
      · calc Q z = ‖z‖ ^ 2 * Q u := hQz
          _ ≤ ‖z‖ ^ 2 * Q u_max := mul_le_mul_of_nonneg_left hQu_hi (sq_nonneg _)
          _ = Q u_max * ‖z‖ ^ 2 := mul_comm _ _
          _ ≤ Q u_max * ∑ i : ι, (z i) ^ 2 :=
              mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hM_pos.le

/-- Any continuous, degree-2 homogeneous, positive-definite function `Q : (ι → ℝ) → ℝ` is locally
asymptotically equivalent to `∑ i, (z i) ^ 2` at `0`. -/
theorem localAsympEquivAt_sum_sq_of_homogeneous_posDef {Q : (ι → ℝ) → ℝ}
    (hQ_cont : Continuous Q)
    (hQ_hom : ∀ (t : ℝ) (z : ι → ℝ), Q (t • z) = t ^ 2 * Q z)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < Q z) :
    LocalAsympEquivAt Q (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_bounds_sum_sq_of_homogeneous_posDef hQ_cont hQ_hom hQ_pos
  exact localAsympEquivAt_iff.mpr ⟨c, C, hc, hC, Eventually.of_forall h⟩

/-- Taylor remainder domination: if `F = Q + R` where `Q` is continuous, degree-2
homogeneous, and positive definite, and `|R z| = o(∑ i, (z i) ^ 2)` near `0` (in particular, if
`|R z| ≤ M * ‖z‖ ^ 3`), then `LocalAsympEquivAt F (fun z ↦ ∑ i, (z i) ^ 2) 0`. -/
theorem localAsympEquivAt_sum_sq_of_posDef_add_remainder {F Q : (ι → ℝ) → ℝ}
    (hQ_cont : Continuous Q)
    (hQ_hom : ∀ (t : ℝ) (z : ι → ℝ), Q (t • z) = t ^ 2 * Q z)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < Q z)
    (hrem : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : ι → ℝ), |F z - Q z| ≤ ε * ∑ i : ι, (z i) ^ 2) :
    LocalAsympEquivAt F (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 := by
  obtain ⟨c, C, hc, hC, hQ⟩ :=
    exists_bounds_sum_sq_of_homogeneous_posDef hQ_cont hQ_hom hQ_pos
  refine localAsympEquivAt_iff.mpr ⟨c / 2, C + c / 2, half_pos hc, by linarith, ?_⟩
  filter_upwards [hrem (c / 2) (half_pos hc)] with z hz
  have ⟨hlo, hhi⟩ := hQ z
  rcases abs_le.mp hz with ⟨h1, h2⟩
  constructor <;> linarith

/-- Cubic remainder specialization: if `|F z - Q z| ≤ M * ‖z‖ ^ 3` near `0`, then the remainder
is `o(∑ i, (z i) ^ 2)` and hence `LocalAsympEquivAt F (fun z ↦ ∑ i, (z i) ^ 2) 0`. -/
theorem localAsympEquivAt_sum_sq_of_posDef_cubic_remainder {F Q : (ι → ℝ) → ℝ}
    (hQ_cont : Continuous Q)
    (hQ_hom : ∀ (t : ℝ) (z : ι → ℝ), Q (t • z) = t ^ 2 * Q z)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < Q z)
    {M : ℝ} (hrem : ∀ᶠ z in 𝓝 (0 : ι → ℝ), |F z - Q z| ≤ M * ‖z‖ ^ 3) :
    LocalAsympEquivAt F (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 := by
  refine localAsympEquivAt_sum_sq_of_posDef_add_remainder hQ_cont hQ_hom hQ_pos fun ε hε ↦ ?_
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hball : ∀ᶠ z in 𝓝 (0 : ι → ℝ), ‖z‖ < ε / M' := by
    filter_upwards [Metric.ball_mem_nhds (0 : ι → ℝ) (div_pos hε hM'_pos)] with z hz
    rwa [Metric.mem_ball, dist_zero_right] at hz
  filter_upwards [hrem, hball] with z hrz hzb
  have hM_le : M ≤ M' := le_max_left M 1
  calc |F z - Q z| ≤ M * ‖z‖ ^ 3 := hrz
    _ ≤ M' * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_right hM_le (pow_nonneg (norm_nonneg z) 3)
    _ = (M' * ‖z‖) * ‖z‖ ^ 2 := by ring
    _ ≤ ε * ‖z‖ ^ 2 := by
        have h1 : M' * ‖z‖ ≤ ε := (le_div_iff₀' hM'_pos).mp hzb.le
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ ≤ ε * ∑ i : ι, (z i) ^ 2 := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hε.le

/-- Any positive definite matrix `A : Matrix ι ι ℝ` induces a quadratic form locally asymptotically
equivalent to `∑ i, (z i) ^ 2` at `0`. -/
theorem localAsympEquivAt_sum_sq_of_matrixPosDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    LocalAsympEquivAt (fun z : ι → ℝ ↦ dotProduct z (A.mulVec z))
      (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 := by
  refine localAsympEquivAt_sum_sq_of_homogeneous_posDef ?_ ?_ ?_
  · have hmul : Continuous (fun z : ι → ℝ ↦ A.mulVec z) :=
      (A.mulVecLin.toContinuousLinearMap).continuous
    have hdot : Continuous (fun z : ι → ℝ ↦ dotProduct z (A.mulVec z)) := by
      unfold dotProduct
      fun_prop
    exact hdot
  · intro t z
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  · intro z hz
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hz

/-- Standard sum of squares `K(z) = ∑ i : ι, (z i) ^ 2` on `ι → ℝ` has local learning coefficient
`(Fintype.card ι : ℝ) / 2` and multiplicity `1` at `0`. -/
theorem hasLocalRLCTAt_sum_sq :
    HasLocalRLCTAt (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 ((Fintype.card ι : ℝ) / 2) 1 := by
  by_cases hI : IsEmpty ι
  · have hzero : (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) = fun _ ↦ 0 := by
      funext z; simp
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hzero, hcard]
    simpa using hasLocalRLCTAt_const_zero (0 : ι → ℝ)
  · rw [not_isEmpty_iff] at hI
    set d : ℕ := Fintype.card ι
    have hd_pos : 0 < d := Fintype.card_pos
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    refine hasLocalRLCTAt_of_ball (by positivity) le_rfl one_pos fun r hr _ ↦ ?_
    have hball_vol : ∀ {ρ : ℝ}, 0 < ρ →
        volume (Metric.ball (0 : ι → ℝ) ρ) = ENNReal.ofReal ((2 * ρ) ^ d) := fun {ρ} hρ ↦ by
      have hset : Metric.ball (0 : ι → ℝ) ρ = Set.univ.pi (fun _ : ι ↦ Ioo (-ρ) ρ) := by
        ext z
        simp only [Metric.mem_ball, dist_pi_lt_iff hρ, Pi.zero_apply, Real.dist_eq, sub_zero,
          mem_univ_pi, mem_Ioo, abs_lt]
      rw [hset, volume_pi_pi]
      simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ]
      rw [← ENNReal.ofReal_pow (by positivity)]
    set c : ℝ := (2 / Real.sqrt d) ^ d
    set C : ℝ := (2 : ℝ) ^ d
    have hc_pos : 0 < c := by positivity
    have hC_pos : 0 < C := by positivity
    refine ⟨c, C, hc_pos, hC_pos, ?_⟩
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < r ^ 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sq_pos_of_pos hr))
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε0 : (0 : ℝ) < ε) hεr2
    set ρ₁ : ℝ := Real.sqrt (ε / d)
    set ρ₂ : ℝ := Real.sqrt ε
    have hρ₁_pos : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hε0 hd_rpos)
    have hρ₂_pos : 0 < ρ₂ := Real.sqrt_pos.mpr hε0
    have hρ₂_lt_r : ρ₂ < r := by
      have h1 : ρ₂ ^ 2 < r ^ 2 := by rw [Real.sq_sqrt hε0.le]; exact hεr2
      nlinarith [hr, hρ₂_pos]
    have hρ₁_le_ρ₂ : ρ₁ ≤ ρ₂ := by
      apply Real.sqrt_le_sqrt
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
      exact div_le_self hε0.le hd1
    have hρ₁_lt_r : ρ₁ < r := hρ₁_le_ρ₂.trans_lt hρ₂_lt_r
    have hsub_lo : Metric.ball (0 : ι → ℝ) ρ₁ ⊆
        {z ∈ Metric.ball (0 : ι → ℝ) r | ∑ i : ι, (z i) ^ 2 < ε} := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        exact hz.trans hρ₁_lt_r
      · calc ∑ i : ι, (z i) ^ 2 ≤ (d : ℝ) * ‖z‖ ^ 2 := sum_sq_le_card_mul_norm_sq z
          _ < (d : ℝ) * ρ₁ ^ 2 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num)) hd_rpos
          _ = (d : ℝ) * (ε / d) := by rw [Real.sq_sqrt (div_nonneg hε0.le hd_rpos.le)]
          _ = ε := mul_div_cancel₀ ε hd_rpos.ne'
    have hsub_hi : {z ∈ Metric.ball (0 : ι → ℝ) r | ∑ i : ι, (z i) ^ 2 < ε} ⊆
        Metric.ball (0 : ι → ℝ) ρ₂ := by
      intro z ⟨_, hzK⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hnsq : ‖z‖ ^ 2 < ρ₂ ^ 2 := by
        rw [Real.sq_sqrt hε0.le]
        exact (norm_sq_le_sum_sq z).trans_lt hzK
      nlinarith [norm_nonneg z, hρ₂_pos]
    have hpow_eps : ρ₂ ^ d = ε ^ ((d : ℝ) / 2) := by
      dsimp [ρ₂]
      rw [← Real.rpow_natCast (Real.sqrt ε) d, Real.sqrt_eq_rpow ε, ← Real.rpow_mul hε0.le]
      congr 1; ring
    have hpow_lo : (2 * ρ₁) ^ d = c * (ε ^ ((d : ℝ) / 2) * (-Real.log ε) ^ (1 - 1)) := by
      have hρ₁_eq : ρ₁ = ρ₂ / Real.sqrt d := Real.sqrt_div hε0.le d
      rw [hρ₁_eq, Nat.sub_self, pow_zero, mul_one, ← hpow_eps]
      dsimp [c]
      rw [← mul_pow]
      congr 1; ring
    have hpow_hi : (2 * ρ₂) ^ d = C * (ε ^ ((d : ℝ) / 2) * (-Real.log ε) ^ (1 - 1)) := by
      rw [Nat.sub_self, pow_zero, mul_one, ← hpow_eps]
      dsimp [C]
      rw [mul_pow]
    constructor
    · rw [← hpow_lo, ← hball_vol hρ₁_pos, sublevelVolume_def]
      exact measure_mono hsub_lo
    · rw [← hpow_hi, ← hball_vol hρ₂_pos, sublevelVolume_def]
      exact measure_mono hsub_hi

/-- Local RLCT of any function with positive-definite quadratic leading part and `o(∑ z_i^2)`
remainder. -/
theorem hasLocalRLCTAt_of_posDef_quadraticPart {F Q : (ι → ℝ) → ℝ}
    (hQ_cont : Continuous Q)
    (hQ_hom : ∀ (t : ℝ) (z : ι → ℝ), Q (t • z) = t ^ 2 * Q z)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < Q z)
    (hrem : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : ι → ℝ), |F z - Q z| ≤ ε * ∑ i : ι, (z i) ^ 2) :
    HasLocalRLCTAt F 0 ((Fintype.card ι : ℝ) / 2) 1 :=
  hasLocalRLCTAt_sum_sq.congr_asympEquiv
    (localAsympEquivAt_sum_sq_of_posDef_add_remainder hQ_cont hQ_hom hQ_pos hrem)

/-- Local RLCT of a positive-definite quadratic form `z ↦ dotProduct z (A.mulVec z)` at `0`. -/
theorem hasLocalRLCTAt_of_matrixPosDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    HasLocalRLCTAt (fun z : ι → ℝ ↦ dotProduct z (A.mulVec z)) 0 ((Fintype.card ι : ℝ) / 2) 1 :=
  hasLocalRLCTAt_sum_sq.congr_asympEquiv (localAsympEquivAt_sum_sq_of_matrixPosDef hA)

end QuadraticRLCT

/-! ### Hessian quadratic forms and Taylor extraction for smooth/analytic germs -/

section HessianQuadratic

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic Taylor part `(1 / 2) * D²F(x₀)(z, z)` of `F : E → ℝ` at `x₀`. -/
noncomputable def hessianQuadraticPart (F : E → ℝ) (x₀ z : E) : ℝ :=
  (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) x₀ z z

/-- Definitional unfolding of `hessianQuadraticPart`. -/
lemma hessianQuadraticPart_def (F : E → ℝ) (x₀ z : E) :
    hessianQuadraticPart F x₀ z = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) x₀ z z := by rfl

/-- Degree-2 homogeneity of the Hessian quadratic part. -/
@[simp, grind =]
theorem hessianQuadraticPart_smul (F : E → ℝ) (x₀ : E) (t : ℝ) (z : E) :
    hessianQuadraticPart F x₀ (t • z) = t ^ 2 * hessianQuadraticPart F x₀ z := by
  simp only [hessianQuadraticPart, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  ring

/-- Continuity of `z ↦ hessianQuadraticPart F x₀ z`. -/
@[fun_prop]
theorem continuous_hessianQuadraticPart (F : E → ℝ) (x₀ : E) :
    Continuous (hessianQuadraticPart F x₀) :=
  continuous_const.mul
    ((fderiv ℝ (fderiv ℝ F) x₀).continuous₂.comp₂ continuous_id continuous_id)

private lemma fderiv_eq_zero_of_eventually_nonneg_of_eq_zero
    {F : E → ℝ} {x₀ : E}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) :
    fderiv ℝ F x₀ = 0 :=
  IsLocalMin.fderiv_eq_zero (by filter_upwards [hnn] with x hx; exact hx₀.le.trans hx)

private lemma abs_sub_hessianQuadraticPart_le_of_deriv_bound
    {F : E → ℝ} {x₀ z : E} {C : ℝ}
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (x₀ + t • z))
    (hx₀ : F x₀ = 0)
    (hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ F (x₀ + t • z) - fderiv ℝ (fderiv ℝ F) x₀ (t • z)‖ ≤ C) :
    |F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ C * ‖z‖ := by
  set H := fderiv ℝ (fderiv ℝ F) x₀
  let r : ℝ → ℝ := fun t ↦ F (x₀ + t • z) - (1 / 2 : ℝ) * t ^ 2 * H z z
  have hr_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt r (fderiv ℝ F (x₀ + t • z) z - H (t • z) z) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x₀
    have hF_t : HasDerivAt (fun s : ℝ ↦ F (x₀ + s • z)) (fderiv ℝ F (x₀ + t • z) z) t :=
      (hdiff t ht).hasFDerivAt.comp_hasDerivAt t hline
    have hq_t : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * H z z) (H (t • z) z) t := by
      have hp := (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (H z z))
      convert hp using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ContinuousLinearMap.map_smul,
        smul_apply, smul_eq_mul]
      ring
    exact hF_t.sub hq_t
  have hnorm : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ F (x₀ + t • z) z - H (t • z) z‖ ≤ C * ‖z‖ := by
    intro t ht
    have hsub : fderiv ℝ F (x₀ + t • z) z - H (t • z) z =
        (fderiv ℝ F (x₀ + t • z) - H (t • z)) z := by simp
    rw [hsub]
    exact ((fderiv ℝ F (x₀ + t • z) - H (t • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg z))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hr_diff t ht).hasDerivWithinAt) hnorm
  have hr0 : r 0 = 0 := by simp [r, hx₀]
  have hr1 : r 1 = F (x₀ + z) - hessianQuadraticPart F x₀ z := by
    simp [r, hessianQuadraticPart, H]
  simpa [hr0, hr1, Real.norm_eq_abs] using hmvt

/-- Second-order Taylor remainder bound for a `C²` function at an interior minimum `F x₀ = 0`:
`F (x₀ + z) - hessianQuadraticPart F x₀ z = o(‖z‖²)`. -/
theorem eventually_abs_sub_hessianQuadraticPart_le_of_contDiffAt_two
    {F : E → ℝ} {x₀ : E}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : ContDiffAt ℝ 2 F x₀) :
    ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : E),
      |F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ ε * ‖z‖ ^ 2 := by
  intro ε hε
  have hfd0 : fderiv ℝ F x₀ = 0 := fderiv_eq_zero_of_eventually_nonneg_of_eq_zero hnn hx₀
  have hF_ev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 F y := hF.eventually (by simp)
  have hH_cont : ContinuousAt (fderiv ℝ (fderiv ℝ F)) x₀ :=
    (hF.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
  have hH_ball : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ F) x₀‖ ≤ ε :=
    (hH_cont.eventually (Metric.ball_mem_nhds _ hε)).mono fun y hy ↦ by
      change dist (fderiv ℝ (fderiv ℝ F) y) (fderiv ℝ (fderiv ℝ F) x₀) < ε at hy
      rw [dist_eq_norm] at hy
      exact hy.le
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hF_ev.and hH_ball)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hball_mem : ∀ {y : E}, ‖y - x₀‖ ≤ ‖z‖ → y ∈ Metric.ball x₀ δ := fun hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; exact hy.trans_lt hz
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (x₀ + t • z) := fun t ht ↦ by
    have hnorm : ‖x₀ + t • z - x₀‖ ≤ ‖z‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
        mul_le_of_le_one_left (norm_nonneg z) ht.2
    exact (hδ_sub (hball_mem hnorm)).1.differentiableAt (by simp)
  have hfd_diff : ∀ y ∈ Metric.ball x₀ δ, DifferentiableAt ℝ (fderiv ℝ F) y := fun y hy ↦
    ((hδ_sub hy).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hmvt : ∀ y ∈ Metric.ball x₀ δ,
      ‖fderiv ℝ F y - fderiv ℝ (fderiv ℝ F) x₀ (y - x₀)‖ ≤ ε * ‖y - x₀‖ := by
    intro y hy
    have h := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le' hfd_diff
      (fun w hw ↦ (hδ_sub hw).2) (Metric.mem_ball_self hδ) hy
    simpa [hfd0] using h
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ F (x₀ + t • z) - fderiv ℝ (fderiv ℝ F) x₀ (t • z)‖ ≤ ε * ‖z‖ := by
    intro t ht
    have hnorm : ‖x₀ + t • z - x₀‖ ≤ ‖z‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
        mul_le_of_le_one_left (norm_nonneg z) ht.2.le
    have h1 := hmvt (x₀ + t • z) (hball_mem hnorm)
    have h2 : ε * ‖x₀ + t • z - x₀‖ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_left hnorm hε.le
    have heq : x₀ + t • z - x₀ = t • z := add_sub_cancel_left x₀ (t • z)
    rw [heq] at h1 h2
    exact h1.trans h2
  calc |F (x₀ + z) - hessianQuadraticPart F x₀ z|
      ≤ (ε * ‖z‖) * ‖z‖ :=
        abs_sub_hessianQuadraticPart_le_of_deriv_bound hdiff hx₀ hbound
    _ = ε * ‖z‖ ^ 2 := by ring

/-- Third-order Taylor remainder bound for a `C³` function at an interior minimum `F x₀ = 0`:
there exists `M ≥ 0` such that `|F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ M * ‖z‖ ^ 3` near
`0`. -/
theorem eventually_abs_sub_hessianQuadraticPart_le_of_contDiffAt_three
    {F : E → ℝ} {x₀ : E}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : ContDiffAt ℝ 3 F x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0 : E),
      |F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ M * ‖z‖ ^ 3 := by
  have hfd0 : fderiv ℝ F x₀ = 0 := fderiv_eq_zero_of_eventually_nonneg_of_eq_zero hnn hx₀
  have hF_ev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 3 F y := hF.eventually (by simp)
  have hH2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) x₀ :=
    ((hF.fderiv_right (m := 2) le_rfl).fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
  set M : ℝ := ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  have hH2_ball : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) y‖ ≤ M := by
    have hlt : ∀ᶠ y in 𝓝 x₀,
        dist (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) y) (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀) < 1 :=
      hH2_cont.eventually (Metric.ball_mem_nhds _ one_pos)
    refine hlt.mono fun y hy ↦ ?_
    rw [dist_eq_norm] at hy
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) y‖
        = ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ F)) y - fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀) +
            fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀‖ := by simp
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) y - fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀‖ +
            ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x₀‖ := norm_add_le _ _
      _ ≤ M := by linarith
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hF_ev.and hH2_ball)
  refine ⟨M, hM_nn, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hball_sub : Metric.closedBall x₀ ‖z‖ ⊆ Metric.ball x₀ δ := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    exact hy.trans_lt hz
  have hH_diff : ∀ y ∈ Metric.closedBall x₀ ‖z‖, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) y :=
    fun y hy ↦ (((hδ_sub (hball_sub hy)).1.fderiv_right (m := 2) le_rfl).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  have hH_bound : ∀ y ∈ Metric.closedBall x₀ ‖z‖,
      ‖fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ F) x₀‖ ≤ M * ‖z‖ := fun y hy ↦ by
    have hmvt := (convex_closedBall x₀ ‖z‖).norm_image_sub_le_of_norm_fderiv_le hH_diff
      (fun w hw ↦ (hδ_sub (hball_sub hw)).2)
      (Metric.mem_closedBall_self (norm_nonneg z)) hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    exact hmvt.trans (mul_le_mul_of_nonneg_left hy hM_nn)
  have hfd_diff : ∀ y ∈ Metric.closedBall x₀ ‖z‖, DifferentiableAt ℝ (fderiv ℝ F) y :=
    fun y hy ↦ ((hδ_sub (hball_sub hy)).1.fderiv_right (m := 2) le_rfl).differentiableAt
      (by simp)
  have hmvt_fd : ∀ y ∈ Metric.closedBall x₀ ‖z‖,
      ‖fderiv ℝ F y - fderiv ℝ (fderiv ℝ F) x₀ (y - x₀)‖ ≤ (M * ‖z‖) * ‖y - x₀‖ :=
    fun y hy ↦ by
      have h := (convex_closedBall x₀ ‖z‖).norm_image_sub_le_of_norm_fderiv_le' hfd_diff
        hH_bound (Metric.mem_closedBall_self (norm_nonneg z)) hy
      simpa [hfd0] using h
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (x₀ + t • z) := fun t ht ↦ by
    have hmem : x₀ + t • z ∈ Metric.closedBall x₀ ‖z‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg z) ht.2
    exact (hδ_sub (hball_sub hmem)).1.differentiableAt (by simp)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ F (x₀ + t • z) - fderiv ℝ (fderiv ℝ F) x₀ (t • z)‖ ≤ M * ‖z‖ ^ 2 := by
    intro t ht
    have hnorm : ‖t • z‖ ≤ ‖z‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
        mul_le_of_le_one_left (norm_nonneg z) ht.2.le
    have hmem : x₀ + t • z ∈ Metric.closedBall x₀ ‖z‖ := by
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h1 := hmvt_fd (x₀ + t • z) hmem
    rw [add_sub_cancel_left] at h1
    calc ‖fderiv ℝ F (x₀ + t • z) - fderiv ℝ (fderiv ℝ F) x₀ (t • z)‖
        ≤ (M * ‖z‖) * ‖t • z‖ := h1
      _ ≤ (M * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg hM_nn (norm_nonneg z))
      _ = M * ‖z‖ ^ 2 := by ring
  calc |F (x₀ + z) - hessianQuadraticPart F x₀ z|
      ≤ (M * ‖z‖ ^ 2) * ‖z‖ :=
        abs_sub_hessianQuadraticPart_le_of_deriv_bound hdiff hx₀ hbound
    _ = M * ‖z‖ ^ 3 := by ring

/-- Third-order Taylor remainder bound for an analytic function at an interior minimum
`F x₀ = 0`: there exists `M ≥ 0` such that
`|F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ M * ‖z‖ ^ 3` near `0`. -/
theorem eventually_abs_sub_hessianQuadraticPart_le_of_analyticAt
    {F : E → ℝ} {x₀ : E}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : AnalyticAt ℝ F x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0 : E),
      |F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ M * ‖z‖ ^ 3 :=
  eventually_abs_sub_hessianQuadraticPart_le_of_contDiffAt_three hnn hx₀ hF.contDiffAt

end NormedSpace

variable {ι : Type*} [Fintype ι]

/-- Second-order Taylor remainder bound expressed relative to `∑ i, (z i) ^ 2`. -/
theorem eventually_abs_sub_hessianQuadraticPart_le_mul_sum_sq_of_contDiffAt_two
    {F : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : ContDiffAt ℝ 2 F x₀) :
    ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : ι → ℝ),
      |F (x₀ + z) - hessianQuadraticPart F x₀ z| ≤ ε * ∑ i : ι, (z i) ^ 2 := by
  intro ε hε
  filter_upwards [eventually_abs_sub_hessianQuadraticPart_le_of_contDiffAt_two
    hnn hx₀ hF ε hε] with z hz
  exact hz.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hε.le)

/-- If `F ≥ 0` near `x₀`, `F x₀ = 0`, `F` is `C²` at `x₀`, and `hessianQuadraticPart F x₀` is
positive definite, then `z ↦ F (x₀ + z)` is locally asymptotically equivalent at `0` to both
`hessianQuadraticPart F x₀` and `∑ i, (z i) ^ 2`. -/
theorem localAsympEquivAt_hessianQuadraticPart_of_contDiffAt_two
    {F : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : ContDiffAt ℝ 2 F x₀)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < hessianQuadraticPart F x₀ z) :
    LocalAsympEquivAt (fun z : ι → ℝ ↦ F (x₀ + z)) (hessianQuadraticPart F x₀) 0 ∧
      LocalAsympEquivAt (hessianQuadraticPart F x₀) (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 := by
  have hQ_cont : Continuous (hessianQuadraticPart F x₀) := continuous_hessianQuadraticPart F x₀
  have hQ_hom : ∀ (t : ℝ) (z : ι → ℝ),
      hessianQuadraticPart F x₀ (t • z) = t ^ 2 * hessianQuadraticPart F x₀ z :=
    hessianQuadraticPart_smul F x₀
  obtain ⟨c, C, hc, hC, hQ⟩ :=
    exists_bounds_sum_sq_of_homogeneous_posDef hQ_cont hQ_hom hQ_pos
  have hQ_sum : LocalAsympEquivAt (hessianQuadraticPart F x₀)
      (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 :=
    localAsympEquivAt_iff.mpr ⟨c, C, hc, hC, Eventually.of_forall hQ⟩
  refine ⟨?_, hQ_sum⟩
  refine localAsympEquivAt_iff.mpr ⟨1 / 2, 3 / 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_abs_sub_hessianQuadraticPart_le_mul_sum_sq_of_contDiffAt_two
    hnn hx₀ hF (c / 2) (half_pos hc)] with z hz
  have hcz : (c / 2) * ∑ i : ι, (z i) ^ 2 ≤ (1 / 2 : ℝ) * hessianQuadraticPart F x₀ z := by
    linarith [(hQ z).1]
  rcases abs_le.mp hz with ⟨hlo, hhi⟩
  constructor <;> linarith

/-- Any `C²` function nonnegative near `x₀` with `F x₀ = 0` and positive-definite Hessian
quadratic part at `x₀` has local RLCT `((Fintype.card ι : ℝ) / 2, 1)` at `x₀`. -/
theorem hasLocalRLCTAt_of_contDiffAt_two_hessianPosDef
    {F : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : ContDiffAt ℝ 2 F x₀)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < hessianQuadraticPart F x₀ z) :
    HasLocalRLCTAt F x₀ ((Fintype.card ι : ℝ) / 2) 1 := by
  obtain ⟨hFQ, hQS⟩ := localAsympEquivAt_hessianQuadraticPart_of_contDiffAt_two hnn hx₀ hF hQ_pos
  rw [← hasLocalRLCTAt_comp_add_right_iff (x₀ := x₀)]
  have hadd : LocalAsympEquivAt (fun z ↦ F (z + x₀)) (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) 0 := by
    simpa only [add_comm] using hFQ.trans hQS
  exact hasLocalRLCTAt_sum_sq.congr_asympEquiv hadd

/-- Any `C³` function nonnegative near `x₀` with `F x₀ = 0` and positive-definite Hessian
quadratic part at `x₀` has local RLCT `((Fintype.card ι : ℝ) / 2, 1)` at `x₀`. -/
theorem hasLocalRLCTAt_of_contDiffAt_three_hessianPosDef
    {F : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : ContDiffAt ℝ 3 F x₀)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < hessianQuadraticPart F x₀ z) :
    HasLocalRLCTAt F x₀ ((Fintype.card ι : ℝ) / 2) 1 :=
  hasLocalRLCTAt_of_contDiffAt_two_hessianPosDef hnn hx₀ (hF.of_le (by norm_cast)) hQ_pos

/-- Any real-analytic function nonnegative near `x₀` with `F x₀ = 0` and positive-definite Hessian
quadratic part at `x₀` has local RLCT `((Fintype.card ι : ℝ) / 2, 1)` at `x₀`. -/
theorem hasLocalRLCTAt_of_analyticAt_hessianPosDef
    {F : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hnn : ∀ᶠ x in 𝓝 x₀, 0 ≤ F x) (hx₀ : F x₀ = 0) (hF : AnalyticAt ℝ F x₀)
    (hQ_pos : ∀ z : ι → ℝ, z ≠ 0 → 0 < hessianQuadraticPart F x₀ z) :
    HasLocalRLCTAt F x₀ ((Fintype.card ι : ℝ) / 2) 1 :=
  hasLocalRLCTAt_of_contDiffAt_two_hessianPosDef hnn hx₀ hF.contDiffAt hQ_pos

end HessianQuadratic

end PaperLib.ProbabilityTheory
