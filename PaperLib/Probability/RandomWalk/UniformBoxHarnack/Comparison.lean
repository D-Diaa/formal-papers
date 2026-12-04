module

public import PaperLib.Probability.RandomWalk.BoxExitCoupling

import PaperLib.Probability.RandomWalk.UniformBoxHarnack.BoundaryLayer

/-!
# Discrete-to-Continuum Comparison and Uniform Box Harnack Inequality

This module completes the proof of the uniform box Harnack inequality for symmetric box-step
random walks (`IsSymmetricBoxStep d m μ`) on `ℤ^d` (`d ≥ 3`):

1. A discrete-to-continuum inner-box comparison between `𝔼_u[H(X_σ)]` (at the first exit time `σ`
   from the inner box `Λ_{R_n - s}`) and `H(u)` for any bounded harmonic function `H` on
   `openCube d R_n`, proved by dominating the third-order symmetric harmonic averaging remainder
   with a reciprocal-distance discrete supermartingale barrier
   `Φ(x) = ∑_i ((R - x_i)⁻¹ + (R + x_i)⁻¹)`.
2. Multiscale assembly combining the nested-box strong Markov decomposition, the discrete and
   continuous boundary-layer estimates from `BoundaryLayer`, the inner-box comparison, and the
   scale-invariant Euclidean cube Harnack inequality (`exists_harnack_openCube_scale_invariant`).
3. A concrete non-vacuity specialization to the three-dimensional simple symmetric lattice walk
   `latticeWalk 3` with margin `α = 1` and tolerance `η = 1 / 2`.

## Main declarations

- `ProbabilityTheory.exists_uniform_box_harnack`:
  uniform Harnack-type box-exit comparison for all `IsSymmetricBoxStep d m μ` random walks in
  dimension `d ≥ 3`, with multiplicative constant `C_RW(α, d)` independent of `η`, `n`, `m`, `μ`.
- `ProbabilityTheory.exists_uniform_box_harnack_latticeWalk_three`:
  concrete non-vacuity witness instantiating the estimate on `ℤ^3` with `latticeWalk 3`,
  `α = 1`, and `η = 1 / 2`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Combinatorics.Grid Metric Topology Function TauCeti.Probability
open InnerProductSpace PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

/-! ### Step D: Discrete-to-Continuum Comparison on the Inner Box via `1 / t` Barrier -/

section DiscreteToContinuumComparison

private lemma inv_barrier_step_lower {d m : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) (i : Fin d) {t : ℝ}
    (ht : 2 * (m : ℝ) ≤ t) (hm : 1 ≤ m) :
    coordSecondMoment μ / t ^ 3 ≤ ∫ y, ((t + (y i : ℝ))⁻¹ - t⁻¹) ∂μ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by linarith
  have hbd (y : Fin d → ℤ) (hy : intLInfNorm y = m) :
      |(y i : ℝ)| ≤ (m : ℝ) ∧ t / 2 ≤ t + (y i : ℝ) ∧ t / 2 ≤ t - (y i : ℝ) := by
    have habs : |(y i : ℝ)| ≤ (m : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (hy ▸ natAbs_le_intLInfNorm y i)
    exact ⟨habs, by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hint_pos : Integrable (fun y : Fin d → ℤ ↦ (t + (y i : ℝ))⁻¹ - t⁻¹) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((t / 2)⁻¹ + t⁻¹)
      (hμ.ae_intLInfNorm_eq.mono fun y hy ↦ by
        have h := hbd y hy; rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add
          (by rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_anti₀ (by linarith) h.2.1)
          (by rw [abs_of_pos (inv_pos.mpr ht_pos)])))
  have hflip_eq : ∫ y, ((t + (y i : ℝ))⁻¹ - t⁻¹) ∂μ = ∫ y, ((t - (y i : ℝ))⁻¹ - t⁻¹) ∂μ := by
    conv_lhs => rw [← hμ.map_flipCoords (fun _ ↦ true)]
    rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simp [flipCoords_apply, sub_eq_add_neg])
  have hint_neg : Integrable (fun y : Fin d → ℤ ↦ (t - (y i : ℝ))⁻¹ - t⁻¹) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((t / 2)⁻¹ + t⁻¹)
      (hμ.ae_intLInfNorm_eq.mono fun y hy ↦ by
        have h := hbd y hy; rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add
          (by rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_anti₀ (by linarith) h.2.2)
          (by rw [abs_of_pos (inv_pos.mpr ht_pos)])))
  have havg : 2 * ∫ y, ((t + (y i : ℝ))⁻¹ - t⁻¹) ∂μ =
      ∫ y, (((t + (y i : ℝ))⁻¹ - t⁻¹) + ((t - (y i : ℝ))⁻¹ - t⁻¹)) ∂μ := by
    rw [integral_add hint_pos hint_neg, ← hflip_eq]; ring
  have hmono : ∫ y, (2 * ((y i : ℝ) ^ 2 / t ^ 3)) ∂μ ≤
      ∫ y, (((t + (y i : ℝ))⁻¹ - t⁻¹) + ((t - (y i : ℝ))⁻¹ - t⁻¹)) ∂μ :=
    integral_mono_ae (((hμ.integrable_coord_sq i).div_const (t ^ 3)).const_mul 2)
      (hint_pos.add hint_neg) (hμ.ae_intLInfNorm_eq.mono fun y hy ↦ by
        dsimp only; have h := hbd y hy; have htp : 0 < t + (y i : ℝ) := by linarith
        have htm : 0 < t - (y i : ℝ) := by linarith
        rw [show ((t + (y i : ℝ))⁻¹ - t⁻¹) + ((t - (y i : ℝ))⁻¹ - t⁻¹) =
            2 * ((y i : ℝ) ^ 2 / (t * ((t + (y i : ℝ)) * (t - (y i : ℝ))))) by field_simp; ring]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
          (by positivity) ?_) (by norm_num)
        nlinarith [sq_nonneg (y i : ℝ)])
  rw [integral_const_mul, integral_div, integral_coord_sq_eq_coordSecondMoment hμ i] at hmono
  linarith

private lemma abs_integral_H_exit_inner_sub_le {d m R_n s : ℕ} [NeZero d] (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hsR : s < R_n) (hs_ge : 2 * Real.sqrt (d : ℝ) * (m : ℝ) ≤ (s : ℝ)) (h2m : 2 * m ≤ s)
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ)
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hH_harm : HarmonicOnNhd H (openCube d (R_n : ℝ)))
    (hH_bd : ∀ x ∈ openCube d (R_n : ℝ), |H x| ≤ M)
    {u : Fin d → ℤ} (hu : intLInfNorm u ≤ R_n - s) :
    let B_in : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_n - s}
    let P := markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)
    |∫ ω, H (toEuclid (ω (boxExitTime B_in ω).toNat)) ∂P - H (toEuclid u)| ≤
      4 * ((12 * (d : ℝ) * Real.sqrt (d : ℝ)) ^ 3 / 6) * (d : ℝ) ^ 2 *
        (Real.sqrt (d : ℝ)) ^ 3 * M * ((m : ℝ) / (s : ℝ)) := by
  classical
  let R : ℝ := (R_n : ℝ)
  let B_in : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_n - s}
  let P := markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmem_cube (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_n - s + m) :
      toEuclid x ∈ openCube d R :=
    mem_openCube_iff.mpr fun i ↦ by
      rw [toEuclid_apply, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      dsimp only [R]
      exact_mod_cast lt_of_le_of_lt ((natAbs_le_intLInfNorm x i).trans hx) (by omega)
  let C_T : ℝ := (12 * (d : ℝ) * Real.sqrt (d : ℝ)) ^ 3 / 6
  have hlocal (x : Fin d → ℤ) (hx : x ∈ B_in) :
      |∫ y, (H (toEuclid (x + y)) - H (toEuclid x)) ∂μ| ≤
        C_T * M * (Real.sqrt (d : ℝ) * (m : ℝ) / (R - (intLInfNorm x : ℝ))) ^ 3 := by
    let δ : ℝ := R - (intLInfNorm x : ℝ)
    have hδ_ge : (s : ℝ) ≤ δ := by
      have : ((R_n - s : ℕ) : ℝ) ≥ (intLInfNorm x : ℝ) := by exact_mod_cast hx
      rw [Nat.cast_sub hsR.le] at this; dsimp only [δ, R]; linarith
    have hδ_pos : 0 < δ := lt_of_lt_of_le hs_pos hδ_ge
    have hball_sub : ball (toEuclid x) δ ⊆ openCube d R := fun z hz ↦
      mem_openCube_iff.mpr fun i ↦ by
        have hcoord : |z i - (x i : ℝ)| < δ :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs, toEuclid_apply] using
            PiLp.norm_apply_le (z - toEuclid x) i) (by simpa [mem_ball, dist_eq_norm] using hz)
        have hxi : |(x i : ℝ)| ≤ (intLInfNorm x : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast natAbs_le_intLInfNorm x i
        calc |z i| = |(z i - (x i : ℝ)) + (x i : ℝ)| := by ring_nf
          _ ≤ |z i - (x i : ℝ)| + |(x i : ℝ)| := abs_add_le _ _
          _ < R := by dsimp only [δ]; linarith
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map toEuclid
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hν_supp : ∀ᵐ v ∂ν, ‖v‖ ≤ Real.sqrt (d : ℝ) * (m : ℝ) := by
      rw [ae_map_iff Measurable.of_discrete.aemeasurable
        (measurableSet_le continuous_norm.measurable measurable_const)]
      exact hμ.ae_intLInfNorm_eq.mono fun y hy ↦ (norm_toEuclid_le y).trans (by rw [hy])
    have hν_mean (i : Fin d) : ∫ v, v i ∂ν = 0 := by
      rw [integral_map Measurable.of_discrete.aemeasurable
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable]
      simpa [toEuclid_apply] using integral_coord_eq_zero hμ i
    have hν_cov (i j : Fin d) : ∫ v, v i * v j ∂ν = if i = j then coordSecondMoment μ else 0 := by
      have hm_ij : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
      rw [integral_map Measurable.of_discrete.aemeasurable hm_ij.aestronglyMeasurable]
      simp only [toEuclid_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, ← sq]; exact integral_coord_sq_eq_coordSecondMoment hμ i
      · simp only [hij, ↓reduceIte]; exact integral_coord_mul_eq_zero hμ hij
    have havg := abs_integral_sub_le_of_harmonicOnNhd_symmetric hδ_pos
      (by linarith : Real.sqrt (d : ℝ) * (m : ℝ) ≤ δ / 2)
      (hH_harm.mono hball_sub) (fun z hz ↦ hH_bd z (hball_sub hz)) ν hν_supp hν_mean hν_cov
    have h_ae : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
        H (toEuclid x + v) - H (toEuclid x)) ν := by
      have hcont : ContinuousOn (fun v ↦ H (toEuclid x + v) - H (toEuclid x))
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (d : ℝ) * (m : ℝ))) :=
        ((hH_harm.mono hball_sub).continuousOn.comp (continuousOn_const.add continuousOn_id)
          fun v hv ↦ by
            change dist (toEuclid x + v) (toEuclid x) < δ
            rw [dist_eq_norm, add_sub_cancel_left]
            rw [mem_closedBall_zero_iff] at hv; linarith).sub continuousOn_const
      exact (hcont.measurable_piecewise continuous_zero.continuousOn
        measurableSet_closedBall).aestronglyMeasurable.congr
        (hν_supp.mono fun v hv ↦
          Set.piecewise_eq_of_mem _ _ _ (by simpa [mem_closedBall_zero_iff] using hv))
    have heq : ∫ v, (H (toEuclid x + v) - H (toEuclid x)) ∂ν =
        ∫ y, (H (toEuclid (x + y)) - H (toEuclid x)) ∂μ := by
      rw [integral_map Measurable.of_discrete.aemeasurable h_ae]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [toEuclid_add])
    rw [heq] at havg
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, C_T] using havg
  let Φ (x : Fin d → ℤ) : ℝ := ∑ i : Fin d, ((R - (x i : ℝ))⁻¹ + (R + (x i : ℝ))⁻¹)
  have hΦ_bound (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_n - s + m) :
      0 ≤ Φ x ∧ Φ x ≤ 4 * (d : ℝ) / (s : ℝ) := by
    have hcoord (i : Fin d) : (s : ℝ) / 2 ≤ R - (x i : ℝ) ∧ (s : ℝ) / 2 ≤ R + (x i : ℝ) := by
      have h2 : |(x i : ℝ)| ≤ (R_n : ℝ) - (s : ℝ) + (m : ℝ) := by
        have hnat : ((x i).natAbs : ℝ) ≤ ((R_n - s + m : ℕ) : ℝ) := by
          exact_mod_cast (natAbs_le_intLInfNorm x i).trans hx
        rw [Nat.cast_add, Nat.cast_sub hsR.le] at hnat
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have h2m' : 2 * (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2m
      dsimp only [R]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
    refine ⟨Finset.sum_nonneg fun i _ ↦ add_nonneg (inv_nonneg.mpr (by linarith [(hcoord i).1]))
        (inv_nonneg.mpr (by linarith [(hcoord i).2])), ?_⟩
    calc Φ x ≤ ∑ _i : Fin d, (2 / (s : ℝ) + 2 / (s : ℝ)) := Finset.sum_le_sum fun i _ ↦
          add_le_add ((inv_anti₀ (by positivity) (hcoord i).1).trans_eq (by field_simp))
            ((inv_anti₀ (by positivity) (hcoord i).2).trans_eq (by field_simp))
      _ = 4 * (d : ℝ) / (s : ℝ) := by simp; ring
  have hΦ_abs (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_n - s + m) :
      |Φ x| ≤ 4 * (d : ℝ) / (s : ℝ) := by
    rw [abs_of_nonneg (hΦ_bound x hx).1]; exact (hΦ_bound x hx).2
  have hΦ_drift (x : Fin d → ℤ) (hx : x ∈ B_in) :
      ((m : ℝ) ^ 2 / (d : ℝ)) * (R - (intLInfNorm x : ℝ))⁻¹ ^ 3 ≤ ∫ y, (Φ (x + y) - Φ x) ∂μ := by
    have hcoord (i : Fin d) : 2 * (m : ℝ) ≤ R - (x i : ℝ) ∧ 2 * (m : ℝ) ≤ R + (x i : ℝ) := by
      have h1 : |(x i : ℝ)| ≤ (R_n : ℝ) - (s : ℝ) := by
        have hnat : ((x i).natAbs : ℝ) ≤ ((R_n - s : ℕ) : ℝ) := by
          exact_mod_cast (natAbs_le_intLInfNorm x i).trans hx
        rw [Nat.cast_sub hsR.le] at hnat
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have h2m' : 2 * (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2m
      dsimp only [R]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    have hterm_int (i : Fin d) (c : ℝ) (hc : |c| = 1) (t : ℝ) (ht : 2 * (m : ℝ) ≤ t) :
        Integrable (fun y : Fin d → ℤ ↦ (t + c * (y i : ℝ))⁻¹ - t⁻¹) μ :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((t / 2)⁻¹ + t⁻¹)
        (hμ.ae_intLInfNorm_eq.mono fun y hy ↦ by
          have habs : |c * (y i : ℝ)| ≤ (m : ℝ) := by
            rw [abs_mul, hc, one_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            exact_mod_cast (hy ▸ natAbs_le_intLInfNorm y i)
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add
            (by rw [abs_of_pos (inv_pos.mpr (by linarith [(abs_le.mp habs).1]))]
                exact inv_anti₀ (by linarith) (by linarith [(abs_le.mp habs).1]))
            (by rw [abs_of_pos (inv_pos.mpr (by linarith))])))
    have hrew : (fun y : Fin d → ℤ ↦ Φ (x + y) - Φ x) = fun y ↦
        ∑ i : Fin d, (((R - (x i : ℝ) + (-1 : ℝ) * (y i : ℝ))⁻¹ - (R - (x i : ℝ))⁻¹) +
          ((R + (x i : ℝ) + (1 : ℝ) * (y i : ℝ))⁻¹ - (R + (x i : ℝ))⁻¹)) := by
      funext y; dsimp only [Φ]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring_nf
    rw [hrew, integral_finsetSum Finset.univ (f := fun (i : Fin d) (y : Fin d → ℤ) ↦
        ((R - (x i : ℝ) + (-1 : ℝ) * (y i : ℝ))⁻¹ - (R - (x i : ℝ))⁻¹) +
          ((R + (x i : ℝ) + (1 : ℝ) * (y i : ℝ))⁻¹ - (R + (x i : ℝ))⁻¹))
      fun i _ ↦ (hterm_int i (-1) (by norm_num) _ (hcoord i).1).add
        (hterm_int i 1 (by norm_num) _ (hcoord i).2)]
    have hterm_ge (i : Fin d) :
        coordSecondMoment μ / (R - (x i : ℝ)) ^ 3 + coordSecondMoment μ / (R + (x i : ℝ)) ^ 3 ≤
          ∫ y, (((R - (x i : ℝ) + (-1 : ℝ) * (y i : ℝ))⁻¹ - (R - (x i : ℝ))⁻¹) +
            ((R + (x i : ℝ) + (1 : ℝ) * (y i : ℝ))⁻¹ - (R + (x i : ℝ))⁻¹)) ∂μ := by
      rw [integral_add (hterm_int i (-1) (by norm_num) _ (hcoord i).1)
        (hterm_int i 1 (by norm_num) _ (hcoord i).2)]
      have h1 : coordSecondMoment μ / (R - (x i : ℝ)) ^ 3 ≤
          ∫ y, ((R - (x i : ℝ) + (-1 : ℝ) * (y i : ℝ))⁻¹ - (R - (x i : ℝ))⁻¹) ∂μ := by
        have hflip : ∫ y, ((R - (x i : ℝ) + (y i : ℝ))⁻¹ - (R - (x i : ℝ))⁻¹) ∂μ =
            ∫ y, ((R - (x i : ℝ) + (-1 : ℝ) * (y i : ℝ))⁻¹ - (R - (x i : ℝ))⁻¹) ∂μ := by
          conv_lhs => rw [← hμ.map_flipCoords (fun _ ↦ true)]
          rw [integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [flipCoords_apply])
        rw [← hflip]; exact inv_barrier_step_lower hμ i (hcoord i).1 hm
      exact add_le_add h1
        (by simpa only [one_mul] using inv_barrier_step_lower hμ i (hcoord i).2 hm)
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_intLInfNorm (Nat.pos_of_ne_zero (NeZero.ne d)) x
    have hσ_lb := div_le_coordSecondMoment hμ
    have hσ_nn : 0 ≤ coordSecondMoment μ := le_trans (by positivity) hσ_lb
    have hsingle : ((m : ℝ) ^ 2 / (d : ℝ)) * (R - (intLInfNorm x : ℝ))⁻¹ ^ 3 ≤
        coordSecondMoment μ / (R - (x i₀ : ℝ)) ^ 3 +
          coordSecondMoment μ / (R + (x i₀ : ℝ)) ^ 3 := by
      have hpm : R - (x i₀ : ℝ) = R - (intLInfNorm x : ℝ) ∨
          R + (x i₀ : ℝ) = R - (intLInfNorm x : ℝ) := by
        have habs : |(x i₀ : ℝ)| = (intLInfNorm x : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, hi₀, Int.cast_natCast]
        rcases le_total 0 (x i₀ : ℝ) with hpos | hneg
        · left; rw [abs_of_nonneg hpos] at habs; linarith
        · right; rw [abs_of_nonpos hneg] at habs; linarith
      have hpos1 : 0 ≤ coordSecondMoment μ / (R - (x i₀ : ℝ)) ^ 3 :=
        div_nonneg hσ_nn (pow_nonneg (by linarith [(hcoord i₀).1]) 3)
      have hpos2 : 0 ≤ coordSecondMoment μ / (R + (x i₀ : ℝ)) ^ 3 :=
        div_nonneg hσ_nn (pow_nonneg (by linarith [(hcoord i₀).2]) 3)
      have hdiv_le : ((m : ℝ) ^ 2 / (d : ℝ)) * (R - (intLInfNorm x : ℝ))⁻¹ ^ 3 ≤
          coordSecondMoment μ / (R - (intLInfNorm x : ℝ)) ^ 3 := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hσ_lb (pow_nonneg (by
          rcases hpm with h | h <;> linarith [(hcoord i₀).1, (hcoord i₀).2]) 3)
      rcases hpm with h | h
      · rw [h] at hpos1 ⊢; linarith
      · rw [h] at hpos2 ⊢; linarith
    exact hsingle.trans ((Finset.single_le_sum (f := fun i : Fin d ↦
      coordSecondMoment μ / (R - (x i : ℝ)) ^ 3 + coordSecondMoment μ / (R + (x i : ℝ)) ^ 3)
      (fun i _ ↦ add_nonneg (div_nonneg hσ_nn (pow_nonneg (by linarith [(hcoord i).1]) 3))
        (div_nonneg hσ_nn (pow_nonneg (by linarith [(hcoord i).2]) 3)))
      (Finset.mem_univ i₀)).trans (Finset.sum_le_sum fun i _ ↦ hterm_ge i))
  have hH_abs (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_n - s + m) : |H (toEuclid x)| ≤ M :=
    hH_bd _ (hmem_cube x hx)
  have hN_bound (N : ℕ) :
      |∫ ω, H (toEuclid (stoppedPos B_in N ω)) ∂P - H (toEuclid u)| ≤
        4 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3 * M * ((m : ℝ) / (s : ℝ)) := by
    have hH0 : ∫ ω, H (toEuclid (stoppedPos B_in 0 ω)) ∂P = H (toEuclid u) := by
      simp only [stoppedPos_zero]
      rw [integral_congr_ae ((markovChainLaw_dirac_ae_apply_zero _ u).mono fun ω h0 ↦ by rw [h0]),
        integral_const]; simp [Measure.real]
    have htele_H : ∫ ω, H (toEuclid (stoppedPos B_in N ω)) ∂P - H (toEuclid u) =
        ∑ k ∈ Finset.range N,
          ∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B_in ω'}).indicator
            (fun ω' ↦ ∫ y, (H (toEuclid (ω' k + y)) - H (toEuclid (ω' k))) ∂μ) ω ∂P := by
      rw [← hH0, ← Finset.sum_range_sub (fun k ↦ ∫ ω, H (toEuclid (stoppedPos B_in k ω)) ∂P) N]
      exact Finset.sum_congr rfl fun k _ ↦ integral_stoppedPos_step hμ (fun _ h ↦ h) hu hH_abs k
    have htele_Φ : ∫ ω, Φ (stoppedPos B_in N ω) ∂P - ∫ ω, Φ (stoppedPos B_in 0 ω) ∂P =
        ∑ k ∈ Finset.range N,
          ∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B_in ω'}).indicator
            (fun ω' ↦ ∫ y, (Φ (ω' k + y) - Φ (ω' k)) ∂μ) ω ∂P := by
      rw [← Finset.sum_range_sub (fun k ↦ ∫ ω, Φ (stoppedPos B_in k ω) ∂P) N]
      exact Finset.sum_congr rfl fun k _ ↦ integral_stoppedPos_step hμ (fun _ h ↦ h) hu hΦ_abs k
    have hterm_le (k : ℕ) :
        |∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B_in ω'}).indicator
            (fun ω' ↦ ∫ y, (H (toEuclid (ω' k + y)) - H (toEuclid (ω' k))) ∂μ) ω ∂P| ≤
          (C_T * M * (d : ℝ) * (Real.sqrt (d : ℝ)) ^ 3 * (m : ℝ)) *
            ∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B_in ω'}).indicator
              (fun ω' ↦ ∫ y, (Φ (ω' k + y) - Φ (ω' k)) ∂μ) ω ∂P := by
      let S_k : Set (ℕ → Fin d → ℤ) := {ω' | (k : ℕ∞) < boxExitTime B_in ω'}
      have hSk_meas : MeasurableSet S_k := measurableSet_lt_boxExitTime MeasurableSet.of_discrete k
      have hint_ind (ψ : (Fin d → ℤ) → ℝ) (K : ℝ) (hK : 0 ≤ K)
          (hψ : ∀ x, intLInfNorm x ≤ R_n - s + m → |ψ x| ≤ K) :
          Integrable (S_k.indicator fun ω' ↦ ∫ y, (ψ (ω' k + y) - ψ (ω' k)) ∂μ) P :=
        Integrable.of_bound
          (((Measurable.of_discrete (f := fun x : Fin d → ℤ ↦ ∫ y, (ψ (x + y) - ψ x) ∂μ)).comp
            (measurable_pi_apply k)).indicator hSk_meas).aestronglyMeasurable (2 * K)
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases hk : ω ∈ S_k
            · rw [Set.indicator_of_mem hk, Real.norm_eq_abs]
              have hxk : ω k ∈ B_in := (lt_boxExitTime_iff B_in ω k).mp hk k le_rfl
              have h1 := norm_integral_le_of_norm_le_const (f := fun y : Fin d → ℤ ↦
                  ψ (ω k + y) - ψ (ω k)) (C := 2 * K)
                (hμ.ae_intLInfNorm_eq.mono fun y hy ↦ by
                  rw [Real.norm_eq_abs]
                  exact (abs_sub _ _).trans (by
                    have := hψ (ω k + y) ((intLInfNorm_add_le _ _).trans (Nat.add_le_add hxk hy.le))
                    have := hψ (ω k) (hxk.trans (Nat.le_add_right _ _)); linarith))
              rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h1
              exact h1
            · rw [Set.indicator_of_notMem hk, norm_zero]; positivity)
      calc |∫ ω, S_k.indicator (fun ω' ↦ ∫ y, (H (toEuclid (ω' k + y)) - H (toEuclid (ω' k))) ∂μ)
              ω ∂P|
          ≤ ∫ ω, |S_k.indicator (fun ω' ↦ ∫ y, (H (toEuclid (ω' k + y)) - H (toEuclid (ω' k))) ∂μ)
              ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (C_T * M * (d : ℝ) * (Real.sqrt (d : ℝ)) ^ 3 * (m : ℝ)) *
              S_k.indicator (fun ω' ↦ ∫ y, (Φ (ω' k + y) - Φ (ω' k)) ∂μ) ω ∂P :=
            integral_mono (hint_ind (fun x ↦ H (toEuclid x)) M hM hH_abs).abs
              ((hint_ind Φ (4 * (d : ℝ) / (s : ℝ)) (by positivity) hΦ_abs).const_mul _) fun ω ↦ by
              by_cases hk : ω ∈ S_k
              · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
                have hxk : ω k ∈ B_in := (lt_boxExitTime_iff B_in ω k).mp hk k le_rfl
                have hloc := hlocal (ω k) hxk
                rw [show C_T * M * (Real.sqrt (d : ℝ) * (m : ℝ) / (R - (intLInfNorm (ω k) : ℝ))) ^ 3
                    = (C_T * M * (d : ℝ) * (Real.sqrt (d : ℝ)) ^ 3 * (m : ℝ)) *
                        (((m : ℝ) ^ 2 / (d : ℝ)) * (R - (intLInfNorm (ω k) : ℝ))⁻¹ ^ 3) by
                  rw [div_pow, mul_pow, inv_pow]; field_simp] at hloc
                exact hloc.trans (mul_le_mul_of_nonneg_left (hΦ_drift (ω k) hxk) (by positivity))
              · simp [Set.indicator_of_notMem hk]
        _ = (C_T * M * (d : ℝ) * (Real.sqrt (d : ℝ)) ^ 3 * (m : ℝ)) *
              ∫ ω, S_k.indicator (fun ω' ↦ ∫ y, (Φ (ω' k + y) - Φ (ω' k)) ∂μ) ω ∂P :=
            integral_const_mul _ _
    have hΦ_N_le : ∫ ω, Φ (stoppedPos B_in N ω) ∂P - ∫ ω, Φ (stoppedPos B_in 0 ω) ∂P ≤
        4 * (d : ℝ) / (s : ℝ) := by
      have h1 : ∫ ω, Φ (stoppedPos B_in N ω) ∂P ≤ 4 * (d : ℝ) / (s : ℝ) :=
        (integral_mono_ae (integrable_comp_stoppedPos hμ (fun _ h ↦ h) hu hΦ_abs N)
          (integrable_const _) ((ae_stoppedPos_and_exit_norm_le hμ (fun _ h ↦ h) hu).mono
            fun _ hω ↦ (hΦ_bound _ (hω.1 N)).2)).trans_eq
              (by rw [integral_const]; simp [Measure.real])
      have h0 : 0 ≤ ∫ ω, Φ (stoppedPos B_in 0 ω) ∂P :=
        integral_nonneg_of_ae ((ae_stoppedPos_and_exit_norm_le hμ (fun _ h ↦ h) hu).mono
          fun _ hω ↦ (hΦ_bound _ (hω.1 0)).1)
      linarith
    calc |∫ ω, H (toEuclid (stoppedPos B_in N ω)) ∂P - H (toEuclid u)|
        ≤ ∑ k ∈ Finset.range N,
            |∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B_in ω'}).indicator
              (fun ω' ↦ ∫ y, (H (toEuclid (ω' k + y)) - H (toEuclid (ω' k))) ∂μ) ω ∂P| := by
          rw [htele_H]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (C_T * M * (d : ℝ) * (Real.sqrt (d : ℝ)) ^ 3 * (m : ℝ)) *
            ∑ k ∈ Finset.range N,
              ∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B_in ω'}).indicator
                (fun ω' ↦ ∫ y, (Φ (ω' k + y) - Φ (ω' k)) ∂μ) ω ∂P := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ ≤ (C_T * M * (d : ℝ) * (Real.sqrt (d : ℝ)) ^ 3 * (m : ℝ)) * (4 * (d : ℝ) / (s : ℝ)) := by
          rw [← htele_Φ]; exact mul_le_mul_of_nonneg_left hΦ_N_le (by positivity)
      _ = 4 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3 * M * ((m : ℝ) / (s : ℝ)) := by ring
  exact le_of_tendsto
    (((tendsto_integral_stoppedPos hm hμ (fun _ h ↦ h) hu hH_abs).sub tendsto_const_nhds).abs)
    (Filter.Eventually.of_forall hN_bound)

end DiscreteToContinuumComparison

/-! ### Step E: Main Uniform Box Harnack Theorem and Non-Vacuity Witness -/

section MainHarnack

private lemma abs_exit_sub_cubeDirichlet_le {d m n R_n s r L₁ : ℕ} [NeZero d] (hd : 3 ≤ d)
    (hm : 1 ≤ m) (hR1 : 1 ≤ R_n) (hr8 : 8 ≤ r) (hsL₁ : s ≤ L₁) (hL₁R : L₁ ≤ R_n)
    (h2m_s : 2 * m ≤ s) (hr_ge : 4 * (s + m) ≤ r) (hnsR : n + s + 2 * m ≤ R_n)
    {t : ℝ} (ht16 : 16 ≤ t) (hs_ge_sqrt : 2 * Real.sqrt (d : ℝ) * (m : ℝ) ≤ (s : ℝ))
    (hs_lb : (m : ℝ) * t ^ 2 / 2 ≤ (s : ℝ)) (hs_ub : (s : ℝ) ≤ (m : ℝ) * t ^ 2)
    (hr_lb : 2 * (m : ℝ) * t ^ 4 ≤ (r : ℝ))
    (hL₁_lb : (m : ℝ) * t ^ 3 / 2 ≤ (L₁ : ℝ)) (hL₁_ub : (L₁ : ℝ) ≤ 2 * (m : ℝ) * t ^ 3)
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ)
    {f : (Fin d → ℤ) → ℝ} {M osc : ℝ} (hM : 0 ≤ M) (hosc0 : 0 ≤ osc) (hf0 : ∀ w, 0 ≤ f w)
    (hfM : ∀ w, intLInfNorm w ≤ R_n + 2 * m → f w ≤ M)
    (hosc_hyp : ∀ z w w', intLInfNorm z = R_n → intLInfNorm (w - z) ≤ r →
      intLInfNorm (w' - z) ≤ r → |f w - f w'| ≤ osc)
    {w₀ : Fin d → ℤ} (hw₀ : intLInfNorm w₀ ≤ n) :
    let B : Set (Fin d → ℤ) := {y | intLInfNorm y ≤ R_n}
    let H := cubeDirichletSolution d (R_n : ℝ) (tentInterp d R_n f)
    let C_T : ℝ := (12 * (d : ℝ) * Real.sqrt (d : ℝ)) ^ 3 / 6
    let C_err : ℝ := 4 + 12 * (d : ℝ) + 16 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) +
      8 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3
    |∫ ω, f (ω (boxExitTime B ω).toNat)
        ∂(markovChainLaw (Measure.dirac w₀) (Measure.additiveWalk μ)) - H (toEuclid w₀)| ≤
      2 * osc + (C_err / t) * M := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by linarith
  have ht2 : (256 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : (4096 : ℝ) ≤ t ^ 3 := by
    have := mul_le_mul_of_nonneg_left ht2 ht_pos.le; linarith [show t * t ^ 2 = t ^ 3 by ring]
  have ht2_t4 : 16 * t ^ 2 ≤ t ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) ≤ t ^ 2) (sq_nonneg t)
    linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
  let R : ℝ := (R_n : ℝ)
  let B : Set (Fin d → ℤ) := {y | intLInfNorm y ≤ R_n}
  let B_in : Set (Fin d → ℤ) := {y | intLInfNorm y ≤ R_n - s}
  let P (x : Fin d → ℤ) := markovChainLaw (Measure.dirac x) (Measure.additiveWalk μ)
  let E (x : Fin d → ℤ) : ℝ := ∫ ω, f (ω (boxExitTime B ω).toNat) ∂(P x)
  let H := cubeDirichletSolution d R (tentInterp d R_n f)
  let C_T : ℝ := (12 * (d : ℝ) * Real.sqrt (d : ℝ)) ^ 3 / 6
  let C_AC : ℝ := 4 + 12 * (d : ℝ) + 16 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ)
  let C_err : ℝ := C_AC + 8 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3
  have hg_cont : ContinuousOn (tentInterp d R_n f) (frontier (openCube d R)) :=
    (continuous_tentInterp d R_n f).continuousOn
  have hfM2 : ∀ w, intLInfNorm w ≤ R_n + 2 → f w ≤ M := fun w hw ↦ hfM w (by omega)
  have hH_harm := harmonicOnNhd_cubeDirichletSolution hg_cont
  have hH_abs : ∀ x ∈ closure (openCube d R), |H x| ≤ M :=
    abs_cubeDirichletSolution_le (by omega) hg_cont fun x hx ↦ by
      have hb := tentInterp_bounds hR1 hf0 hfM2 (frontier_subset_closure hx)
      rw [abs_of_nonneg hb.1]; exact hb.2
  have hw₀_in : intLInfNorm w₀ ≤ R_n - s := by omega
  have hSM : E w₀ = ∫ ω, E (ω (boxExitTime B_in ω).toNat) ∂(P w₀) :=
    integral_exit_strong_markov_box hm (Nat.sub_le R_n s) hμ hf0
      (fun w hw ↦ hfM w (by omega)) hw₀_in
  have hD : |∫ ω, H (toEuclid (ω (boxExitTime B_in ω).toNat)) ∂(P w₀) - H (toEuclid w₀)| ≤
      (8 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3 / t) * M := by
    have hD_raw := abs_integral_H_exit_inner_sub_le (by omega) hm (by omega : s < R_n)
      hs_ge_sqrt h2m_s hμ hM hH_harm (fun x hx ↦ hH_abs x (subset_closure hx)) hw₀_in
    have hm_div_s : (m : ℝ) / (s : ℝ) ≤ 2 / t := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) ht_pos]
      have := mul_le_mul_of_nonneg_left (by nlinarith : t ≤ t ^ 2) hm_pos.le; linarith
    exact (hD_raw.trans (mul_le_mul_of_nonneg_left hm_div_s (by positivity))).trans_eq (by ring)
  have hAC_pt (z₀ : Fin d → ℤ) (hz₀_hi : intLInfNorm z₀ ≤ R_n - s + m)
      (hz₀_lo : R_n - s < intLInfNorm z₀) :
      |E z₀ - H (toEuclid z₀)| ≤ 2 * osc + (C_AC / t) * M := by
    have hz₀_le_R : intLInfNorm z₀ ≤ R_n := by omega
    obtain ⟨j, hj⟩ := exists_natAbs_eq_intLInfNorm (Nat.pos_of_ne_zero (NeZero.ne d)) z₀
    let z : Fin d → ℤ := Function.update z₀ j (if 0 ≤ z₀ j then (R_n : ℤ) else -(R_n : ℤ))
    have hz_j : (z j).natAbs = R_n := by dsimp only [z]; by_cases h : 0 ≤ z₀ j <;> simp [h]
    have hz_norm : intLInfNorm z = R_n := le_antisymm
      (intLInfNorm_le_iff.mpr fun k ↦ by
        by_cases hk : k = j
        · subst hk; exact hz_j.le
        · dsimp only [z]; rw [Function.update_of_ne hk]
          exact (natAbs_le_intLInfNorm z₀ k).trans hz₀_le_R)
      (by have := natAbs_le_intLInfNorm z j; omega)
    have hzz₀ : intLInfNorm (z₀ - z) ≤ s := intLInfNorm_le_iff.mpr fun k ↦ by
      by_cases hk : k = j
      · subst hk; dsimp only [z]; simp only [Pi.sub_apply, Function.update_self]
        by_cases h : 0 ≤ z₀ k <;> simp only [h, ↓reduceIte] <;> omega
      · dsimp only [z]; simp [Function.update_of_ne hk]
    have hosc_z (w : Fin d → ℤ) (hw : intLInfNorm (w - z) ≤ r) : |f w - f z| ≤ osc :=
      hosc_hyp z w z hz_norm hw (by simp)
    have hA_raw := abs_exit_expectation_sub_le_boundary (L₁ := L₁) (r := r) (s := s) hm hsL₁
      hL₁R (by omega) hμ hM hosc0 hf0 (fun w hw ↦ hfM w (by omega)) hz₀_le_R hz₀_lo hj rfl hosc_z
    have hC_raw := abs_cubeDirichletSolution_sub_le_boundary (s := s) (r := r) hd hR1 hr8 hM
      hosc0 hf0 hfM2 hz₀_le_R hz_norm hzz₀ hz_j hosc_z
    have hm_le_mt2 : (m : ℝ) ≤ (m : ℝ) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) hm_pos.le; linarith
    have hterm1 : ((s : ℝ) + (m : ℝ)) / ((L₁ : ℝ) + (m : ℝ)) ≤ 4 / t := by
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      have h1 : ((s : ℝ) + (m : ℝ)) * t ≤ 2 * (m : ℝ) * t ^ 3 :=
        (mul_le_mul_of_nonneg_right (by linarith : (s : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) * t ^ 2)
          ht_pos.le).trans_eq (by ring)
      linarith
    have hterm2 : (d : ℝ) * ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) /
        (((r - s - m : ℕ) : ℝ) ^ 2) ≤ 12 * (d : ℝ) / t := by
      have hr'_lb : (m : ℝ) * t ^ 4 ≤ ((r - s - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have := mul_le_mul_of_nonneg_left (by linarith : 2 * t ^ 2 ≤ t ^ 4) hm_pos.le; linarith
      have hnum : ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) ≤ 6 * (m : ℝ) ^ 2 * t ^ 5 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ t ^ 3) hm_pos.le
        exact (mul_le_mul (by linarith : (L₁ : ℝ) + 2 * (m : ℝ) ≤ 3 * (m : ℝ) * t ^ 3)
          (by linarith : (s : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) * t ^ 2) (by positivity)
          (by positivity)).trans_eq (by ring)
      have hden : ((m : ℝ) * t ^ 4) ^ 2 ≤ ((r - s - m : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr'_lb 2
      rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hr'_lb) 2) ht_pos]
      have ht68 : t ^ 6 ≤ 2 * t ^ 8 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (pow_nonneg ht_pos.le 6)
        have : 0 ≤ t ^ 8 := pow_nonneg ht_pos.le 8
        linarith [show t ^ 6 * t ^ 2 = t ^ 8 by ring]
      have hkey : (d : ℝ) * (6 * (m : ℝ) ^ 2 * t ^ 5) * t ≤
          12 * (d : ℝ) * ((m : ℝ) * t ^ 4) ^ 2 := by
        have := mul_le_mul_of_nonneg_left ht68 (by positivity : 0 ≤ 6 * (d : ℝ) * (m : ℝ) ^ 2)
        linarith [show 6 * (d : ℝ) * (m : ℝ) ^ 2 * t ^ 6 =
          (d : ℝ) * (6 * (m : ℝ) ^ 2 * t ^ 5) * t by ring,
          show 6 * (d : ℝ) * (m : ℝ) ^ 2 * (2 * t ^ 8) =
          12 * (d : ℝ) * ((m : ℝ) * t ^ 4) ^ 2 by ring]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hd_pos.le) ht_pos.le
      have h3 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 12 * (d : ℝ))
      linarith
    have hterm3 : (s : ℝ) / (r : ℝ) ≤ 1 / t := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) ht_pos]
      have hst : (s : ℝ) * t ≤ (m : ℝ) * t ^ 3 :=
        (mul_le_mul_of_nonneg_right hs_ub ht_pos.le).trans_eq (by ring)
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 2 * t)
        (by positivity : 0 ≤ (m : ℝ) * t ^ 3)
      linarith [show (m : ℝ) * t ^ 3 * (2 * t) = 2 * (m : ℝ) * t ^ 4 by ring]
    have htri : |E z₀ - H (toEuclid z₀)| ≤ |E z₀ - f z| + |H (toEuclid z₀) - f z| := by
      simpa [abs_sub_comm (f z) (H (toEuclid z₀))] using abs_sub_le (E z₀) (f z) (H (toEuclid z₀))
    have hC_bound : |H (toEuclid z₀) - f z| ≤
        osc + (16 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) / t) * M := by
      have h1 := mul_le_mul_of_nonneg_left hterm3
        (by positivity : 0 ≤ 12 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M)
      have hnn : 0 ≤ ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M / t := by positivity
      linarith [show 12 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M * (1 / t) =
        12 * (((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M / t) by ring,
        show (16 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) / t) * M =
        16 * (((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M / t) by ring]
    have hA_bound : |E z₀ - f z| ≤ osc + ((4 + 12 * (d : ℝ)) / t) * M := by
      have hsum : ((s : ℝ) + (m : ℝ)) / ((L₁ : ℝ) + (m : ℝ)) +
          (d : ℝ) * ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) /
            (((r - s - m : ℕ) : ℝ) ^ 2) ≤ (4 + 12 * (d : ℝ)) / t := by
        linarith [show (4 : ℝ) / t + 12 * (d : ℝ) / t = (4 + 12 * (d : ℝ)) / t from
          (add_div _ _ _).symm]
      have := mul_le_mul_of_nonneg_left hsum hM
      dsimp only [E, P, B] at hA_raw ⊢; linarith
    have hcomb : ((4 + 12 * (d : ℝ)) / t) * M +
        (16 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) / t) * M = (C_AC / t) * M := by
      dsimp only [C_AC]; ring
    linarith
  have hint_E : Integrable (fun ω ↦ E (ω (boxExitTime B_in ω).toNat)) (P w₀) :=
    integrable_comp_exit (K := M) hμ (fun _ h ↦ h) hw₀_in fun z hz ↦ by
      have hzR : intLInfNorm z ≤ R_n := by omega
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ hf0 _)]
      exact (integral_mono_ae (integrable_comp_exit hμ (fun _ h ↦ h) hzR fun w hw ↦ by
          rw [abs_of_nonneg (hf0 w)]; exact hfM w (by omega)) (integrable_const M)
        ((ae_stoppedPos_and_exit_norm_le hμ (fun _ h ↦ h) hzR).mono fun _ hω ↦
          hfM _ (by omega))).trans_eq (by rw [integral_const]; simp [Measure.real])
  have hint_H : Integrable (fun ω ↦ H (toEuclid (ω (boxExitTime B_in ω).toNat))) (P w₀) :=
    integrable_comp_exit hμ (fun _ h ↦ h) hw₀_in fun z hz ↦
      hH_abs _ (subset_closure (mem_openCube_iff.mpr fun i ↦ by
        rw [toEuclid_apply, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        dsimp only [R]
        exact_mod_cast lt_of_le_of_lt ((natAbs_le_intLInfNorm z i).trans hz) (by omega)))
  have hAC_int : |∫ ω, E (ω (boxExitTime B_in ω).toNat) ∂(P w₀) -
        ∫ ω, H (toEuclid (ω (boxExitTime B_in ω).toNat)) ∂(P w₀)| ≤
      2 * osc + (C_AC / t) * M :=
    calc |∫ ω, E (ω (boxExitTime B_in ω).toNat) ∂(P w₀) -
            ∫ ω, H (toEuclid (ω (boxExitTime B_in ω).toNat)) ∂(P w₀)|
        = |∫ ω, (E (ω (boxExitTime B_in ω).toNat) -
            H (toEuclid (ω (boxExitTime B_in ω).toNat))) ∂(P w₀)| := by
          rw [integral_sub hint_E hint_H]
      _ ≤ ∫ ω, |E (ω (boxExitTime B_in ω).toNat) -
            H (toEuclid (ω (boxExitTime B_in ω).toNat))| ∂(P w₀) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (2 * osc + (C_AC / t) * M) ∂(P w₀) :=
          integral_mono_ae (hint_E.sub hint_H).abs (integrable_const _) (by
            filter_upwards [ae_stoppedPos_and_exit_norm_le hμ (fun _ h ↦ h) hw₀_in,
              ae_boxExitTime_lt_top hm hμ hw₀_in] with ω hnorm hlt
            exact hAC_pt _ hnorm.2 (by simpa [B_in] using notMem_at_boxExitTime hlt))
      _ = 2 * osc + (C_AC / t) * M := by rw [integral_const]; simp [Measure.real]
  have htri := abs_sub_le (E w₀) (∫ ω, H (toEuclid (ω (boxExitTime B_in ω).toNat)) ∂(P w₀))
    (H (toEuclid w₀))
  have hsum_err : (C_AC / t) * M + (8 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3 / t) * M =
      (C_err / t) * M := by dsimp only [C_err]; ring
  change |E w₀ - H (toEuclid w₀)| ≤ 2 * osc + (C_err / t) * M
  rw [← hSM] at hAC_int; linarith

private lemma scale_bounds_of_rpow {d m n : ℕ} {α t : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hα : 0 < α) (ht16 : 16 ≤ t) (ht_sqrt : 4 * Real.sqrt (d : ℝ) ≤ t)
    (ht_alpha : 6 / α + 4 ≤ t) (ht40 : t ^ 40 = (n : ℝ) / (m : ℝ)) :
    let q : ℝ := (n : ℝ) / (m : ℝ)
    let R_n : ℕ := ⌊(1 + α) * (n : ℝ)⌋₊
    let s : ℕ := ⌊(m : ℝ) * q ^ ((1 : ℝ) / 20)⌋₊
    let r : ℕ := ⌊3 * (m : ℝ) * q ^ ((1 : ℝ) / 10)⌋₊
    let L₁ : ℕ := ⌊Real.sqrt ((s : ℝ) * (r : ℝ))⌋₊
    (1 ≤ R_n ∧ 8 ≤ r ∧ s ≤ L₁ ∧ L₁ ≤ R_n ∧ 2 * m ≤ s ∧ 4 * (s + m) ≤ r ∧ n + s + 2 * m ≤ R_n) ∧
    (2 * Real.sqrt (d : ℝ) * (m : ℝ) ≤ (s : ℝ) ∧ (m : ℝ) * t ^ 2 / 2 ≤ (s : ℝ) ∧
      (s : ℝ) ≤ (m : ℝ) * t ^ 2 ∧ 2 * (m : ℝ) * t ^ 4 ≤ (r : ℝ) ∧
      (m : ℝ) * t ^ 3 / 2 ≤ (L₁ : ℝ) ∧ (L₁ : ℝ) ≤ 2 * (m : ℝ) * t ^ 3 ∧
      (1 + α / 2) * (n : ℝ) ≤ (R_n : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht_pos : 0 < t := by linarith
  have ht2 : (256 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : (4096 : ℝ) ≤ t ^ 3 := by
    have := mul_le_mul_of_nonneg_left ht2 ht_pos.le; linarith [show t * t ^ 2 = t ^ 3 by ring]
  have ht4 : (256 : ℝ) ^ 2 ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) ht2 2; linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
  have ht2_t3 : 16 * t ^ 2 ≤ t ^ 3 := by
    have := mul_le_mul_of_nonneg_right ht16 (sq_nonneg t); linarith [show t * t ^ 2 = t ^ 3 by ring]
  have ht2_t4 : 16 * t ^ 2 ≤ t ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) ≤ t ^ 2) (sq_nonneg t)
    linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
  have ht2_eq : t ^ 2 = ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 20) := by
    rw [← ht40, ← Real.rpow_natCast t 40, ← Real.rpow_mul ht_pos.le]; norm_num
  have ht4_eq : t ^ 4 = ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10) := by
    rw [← ht40, ← Real.rpow_natCast t 40, ← Real.rpow_mul ht_pos.le]; norm_num
  set R_n : ℕ := ⌊(1 + α) * (n : ℝ)⌋₊
  set s : ℕ := ⌊(m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 20)⌋₊
  set r : ℕ := ⌊3 * (m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10)⌋₊
  set L₁ : ℕ := ⌊Real.sqrt ((s : ℝ) * (r : ℝ))⌋₊
  have hs_ub : (s : ℝ) ≤ (m : ℝ) * t ^ 2 := by rw [ht2_eq]; exact Nat.floor_le (by positivity)
  have hs_lb : (m : ℝ) * t ^ 2 / 2 ≤ (s : ℝ) := by
    have hlt : (m : ℝ) * t ^ 2 < (s : ℝ) + 1 := by rw [ht2_eq]; exact Nat.lt_floor_add_one _
    have := mul_le_mul hm1 ht2 (by norm_num) (by positivity); linarith
  have hs_ge_sqrt : 2 * Real.sqrt (d : ℝ) * (m : ℝ) ≤ (s : ℝ) := by
    have h1 : 2 * Real.sqrt (d : ℝ) ≤ t ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right ht_sqrt ht_pos.le
      have : 2 * Real.sqrt (d : ℝ) ≤ 4 * Real.sqrt (d : ℝ) * t / 2 := by
        nlinarith [Real.sqrt_nonneg (d : ℝ)]
      linarith [show t * t = t ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left h1 hm_pos.le; linarith
  have h2m_s : 2 * m ≤ s := by
    have := mul_le_mul_of_nonneg_left ht2 hm_pos.le
    exact_mod_cast (show 2 * (m : ℝ) ≤ (s : ℝ) by linarith)
  have hr_ub : (r : ℝ) ≤ 3 * (m : ℝ) * t ^ 4 := by rw [ht4_eq]; exact Nat.floor_le (by positivity)
  have hr_lb : 2 * (m : ℝ) * t ^ 4 ≤ (r : ℝ) := by
    have hlt : 3 * (m : ℝ) * t ^ 4 < (r : ℝ) + 1 := by rw [ht4_eq]; exact Nat.lt_floor_add_one _
    have := mul_le_mul hm1 ht4 (by norm_num) (by positivity); linarith
  have hr8 : 8 ≤ r := by
    have := mul_le_mul hm1 ht4 (by norm_num) (by positivity)
    exact_mod_cast (show (8 : ℝ) ≤ (r : ℝ) by linarith)
  have hr_ge : 4 * (s + m) ≤ r := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) hm_pos.le
    have := mul_le_mul_of_nonneg_left ht2_t4 hm_pos.le
    exact_mod_cast (show 4 * ((s : ℝ) + (m : ℝ)) ≤ (r : ℝ) by linarith)
  have hsr_lb : ((m : ℝ) * t ^ 3) ^ 2 ≤ (s : ℝ) * (r : ℝ) := by
    have : (m : ℝ) * t ^ 2 / 2 * (2 * (m : ℝ) * t ^ 4) = ((m : ℝ) * t ^ 3) ^ 2 := by ring
    rw [← this]; exact mul_le_mul hs_lb hr_lb (by positivity) (by positivity)
  have hsr_ub : (s : ℝ) * (r : ℝ) ≤ (2 * (m : ℝ) * t ^ 3) ^ 2 :=
    (mul_le_mul hs_ub hr_ub (Nat.cast_nonneg r) (by positivity)).trans (by
      have : 0 ≤ ((m : ℝ) * t ^ 3) ^ 2 := sq_nonneg _
      linarith [show (m : ℝ) * t ^ 2 * (3 * (m : ℝ) * t ^ 4) = 3 * ((m : ℝ) * t ^ 3) ^ 2 by ring,
        show (2 * (m : ℝ) * t ^ 3) ^ 2 = 4 * ((m : ℝ) * t ^ 3) ^ 2 by ring])
  have hL₁_lb : (m : ℝ) * t ^ 3 / 2 ≤ (L₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt ((s : ℝ) * (r : ℝ)))
    have hsq : (m : ℝ) * t ^ 3 ≤ Real.sqrt ((s : ℝ) * (r : ℝ)) := by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) * t ^ 3)] using Real.sqrt_le_sqrt hsr_lb
    have := mul_le_mul hm1 ht3 (by norm_num) (by positivity); linarith
  have hL₁_ub : (L₁ : ℝ) ≤ 2 * (m : ℝ) * t ^ 3 :=
    (Nat.floor_le (by positivity)).trans (by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * (m : ℝ) * t ^ 3)] using Real.sqrt_le_sqrt hsr_ub)
  have hsL₁ : s ≤ L₁ := by
    have := mul_le_mul_of_nonneg_left ht2_t3 hm_pos.le
    exact_mod_cast (show (s : ℝ) ≤ (L₁ : ℝ) by linarith)
  have hn_ge_t4 : (m : ℝ) * t ^ 4 ≤ (n : ℝ) := by
    have hq4 : t ^ 4 ≤ (n : ℝ) / (m : ℝ) := by
      rw [← ht40]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left hq4 hm_pos.le
    rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
  have hαn_ge : 6 * (m : ℝ) * t ^ 3 ≤ α * (n : ℝ) := by
    have hαt : 6 ≤ α * t := by have := (div_le_iff₀ hα).mp (by linarith : 6 / α ≤ t); linarith
    have := mul_le_mul_of_nonneg_right hαt (by positivity : 0 ≤ (m : ℝ) * t ^ 3)
    have := mul_le_mul_of_nonneg_left hn_ge_t4 hα.le
    linarith [show (α * t) * ((m : ℝ) * t ^ 3) = α * ((m : ℝ) * t ^ 4) by ring]
  have hR_lb : (1 + α / 2) * (n : ℝ) ≤ (R_n : ℝ) := by
    have hlt : (1 + α) * (n : ℝ) < (R_n : ℝ) + 1 := Nat.lt_floor_add_one _
    have := mul_le_mul hm1 ht3 (by norm_num) (by positivity); linarith
  have hR1 : 1 ≤ R_n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (show (1 : ℝ) ≤ (1 + α / 2) * (n : ℝ) by nlinarith).trans hR_lb
  have hnsR : n + s + 2 * m ≤ R_n := by
    have := mul_le_mul_of_nonneg_left ht2_t3 hm_pos.le
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 3) hm_pos.le
    exact Nat.cast_le.mp ((show ((n + s + 2 * m : ℕ) : ℝ) = (n : ℝ) + (s : ℝ) + 2 * (m : ℝ) by
      push_cast; ring).trans_le (by linarith))
  have hL₁R : L₁ ≤ R_n :=
    Nat.cast_le.mp (show (L₁ : ℝ) ≤ (R_n : ℝ) by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  exact ⟨⟨hR1, hr8, hsL₁, hL₁R, h2m_s, hr_ge, hnsR⟩,
    ⟨hs_ge_sqrt, hs_lb, hs_ub, hr_lb, hL₁_lb, hL₁_ub, hR_lb⟩⟩

/-- **Uniform box Harnack inequality for symmetric lattice random walks**:
for every dimension `d ≥ 3` and margin `α > 0`, there exists a constant `C_RW = C_RW(α, d) > 0`
(independent of `η`, `n`, `m`, and `μ`) such that for every `η > 0`, there exists `N₁ > 0` such
that for every `m, n ≥ 1` with `n / m ≥ N₁`, every symmetric box-step measure `μ` of radius `m`,
every nonnegative observable `f` bounded by `M` on `Λ_{⌊(1 + α) n⌋ + 2 m}` with boundary
oscillation at most `ω` at scale `⌊3 m (n / m)^(1 / 10)⌋`, and all `u, v ∈ Λ_n`,
`𝔼_u[f(X_τ)] ≤ C_RW * 𝔼_v[f(X_τ)] + η * M + 2 * C_RW * ω`,
where `τ` is the first exit time from `Λ_{⌊(1 + α) n⌋}`. -/
theorem exists_uniform_box_harnack (d : ℕ) [NeZero d] (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C_RW > 0, ∀ {η : ℝ}, 0 < η → ∃ N₁ > 0,
      ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → N₁ ≤ (n : ℝ) / (m : ℝ) →
      ∀ (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ], IsSymmetricBoxStep d m μ →
      ∀ (f : (Fin d → ℤ) → ℝ) (M ω : ℝ), 0 ≤ M → 0 ≤ ω →
        (∀ w, 0 ≤ f w) →
        (∀ w, intLInfNorm w ≤ ⌊(1 + α) * (n : ℝ)⌋₊ + 2 * m → f w ≤ M) →
        (∀ z w w', intLInfNorm z = ⌊(1 + α) * (n : ℝ)⌋₊ →
          intLInfNorm (w - z) ≤ ⌊3 * (m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ →
          intLInfNorm (w' - z) ≤ ⌊3 * (m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10)⌋₊ →
          |f w - f w'| ≤ ω) →
      ∀ (u v : Fin d → ℤ), intLInfNorm u ≤ n → intLInfNorm v ≤ n →
        ∫ x, f (x (boxExitTime {y : Fin d → ℤ | intLInfNorm y ≤ ⌊(1 + α) * (n : ℝ)⌋₊} x).toNat)
            ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) ≤
          C_RW *
            ∫ x, f (x (boxExitTime {y : Fin d → ℤ | intLInfNorm y ≤ ⌊(1 + α) * (n : ℝ)⌋₊} x).toNat)
              ∂(markovChainLaw (Measure.dirac v) (Measure.additiveWalk μ)) +
            η * M + 2 * C_RW * ω := by
  let ρ : ℝ := 1 / (1 + α / 2)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨C_H, _, hCH⟩ := exists_harnack_openCube_scale_invariant d hρ0 hρ1
  let C_H' : ℝ := max C_H 1; have hCH'_ge1 : 1 ≤ C_H' := le_max_right _ _
  have hCH_le : C_H ≤ C_H' := le_max_left _ _
  let C_RW : ℝ := 2 * C_H'
  refine ⟨C_RW, by positivity, fun {η} hη ↦ ?_⟩
  let C_T : ℝ := (12 * (d : ℝ) * Real.sqrt (d : ℝ)) ^ 3 / 6
  let C_err : ℝ := 4 + 12 * (d : ℝ) + 16 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) +
    8 * C_T * (d : ℝ) ^ 2 * (Real.sqrt (d : ℝ)) ^ 3
  let Q₀ : ℝ := max (max (max 16 (4 * Real.sqrt (d : ℝ))) (6 / α + 4))
    ((C_H' + 1) * C_err / η + 1)
  have hQ₀_ge16 : 16 ≤ Q₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hQ₀_pos : 0 < Q₀ := by linarith
  refine ⟨Q₀ ^ (40 : ℕ), by positivity,
    fun m n hm hn hq_ge μ _ hμ f M osc hM hosc0 hf0 hfM hosc_hyp u v hu hv ↦ ?_⟩
  set t : ℝ := ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 40)
  have ht_ge : Q₀ ≤ t := by
    have h1 : Q₀ = (Q₀ ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
      rw [← Real.rpow_natCast Q₀ 40, ← Real.rpow_mul hQ₀_pos.le]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hq_ge (by norm_num)
  have ht16 : 16 ≤ t := hQ₀_ge16.trans ht_ge
  have ht_pos : 0 < t := by linarith
  have ht40 : t ^ 40 = (n : ℝ) / (m : ℝ) := by
    dsimp only [t]; rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity)]; norm_num
  have ht_ge_sqrt : 4 * Real.sqrt (d : ℝ) ≤ t :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans ht_ge
  have ht_ge_alpha : 6 / α + 4 ≤ t := (le_trans (le_max_right _ _) (le_max_left _ _)).trans ht_ge
  have ht_ge_eta : (C_H' + 1) * C_err / η ≤ t := by
    have : (C_H' + 1) * C_err / η + 1 ≤ Q₀ := le_max_right _ _; linarith
  obtain ⟨⟨hR1, hr8, hsL₁, hL₁R, h2m_s, hr_ge, hnsR⟩,
      ⟨hs_ge_sqrt, hs_lb, hs_ub, hr_lb, hL₁_lb, hL₁_ub, hR_lb⟩⟩ :=
    scale_bounds_of_rpow hm hn hα ht16 ht_ge_sqrt ht_ge_alpha ht40
  set R_n : ℕ := ⌊(1 + α) * (n : ℝ)⌋₊
  have hRpos : (0 : ℝ) < R_n := Nat.cast_pos.mpr (by omega)
  let H := cubeDirichletSolution d (R_n : ℝ) (tentInterp d R_n f)
  have hg_cont : ContinuousOn (tentInterp d R_n f) (frontier (openCube d (R_n : ℝ))) :=
    (continuous_tentInterp d R_n f).continuousOn
  have hH_harm := harmonicOnNhd_cubeDirichletSolution hg_cont
  have hH_nn : ∀ x ∈ closure (openCube d (R_n : ℝ)), 0 ≤ H x :=
    cubeDirichletSolution_nonneg (by omega) hg_cont fun x hx ↦
      (tentInterp_bounds hR1 hf0 (fun w hw ↦ hfM w (by omega)) (frontier_subset_closure hx)).1
  have hmem_ρ (w₀ : Fin d → ℤ) (hw₀ : intLInfNorm w₀ ≤ n) :
      toEuclid w₀ ∈ closure (openCube d (ρ * (R_n : ℝ))) :=
    (mem_closure_openCube_iff (mul_pos hρ0 hRpos)).mpr fun i ↦ by
      rw [toEuclid_apply, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact (show ((w₀ i).natAbs : ℝ) ≤ (n : ℝ) by
        exact_mod_cast (natAbs_le_intLInfNorm w₀ i).trans hw₀).trans
        (by dsimp only [ρ]; rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith)
  have hH_harnack : H (toEuclid u) ≤ C_H' * H (toEuclid v) :=
    (hCH hRpos H hH_harm (fun z hz ↦ hH_nn z (subset_closure hz))
      _ (hmem_ρ u hu) _ (hmem_ρ v hv)).trans
      (mul_le_mul_of_nonneg_right hCH_le (hH_nn _ (subset_closure
        (closure_openCube_subset_openCube (mul_pos hρ0 hRpos)
          (by nlinarith) (hmem_ρ v hv)))))
  have hEu_app := abs_le.mp (abs_exit_sub_cubeDirichlet_le hd hm hR1 hr8 hsL₁ hL₁R h2m_s hr_ge hnsR
    ht16 hs_ge_sqrt hs_lb hs_ub hr_lb hL₁_lb hL₁_ub hμ hM hosc0 hf0 hfM hosc_hyp hu)
  have hEv_app := abs_le.mp (abs_exit_sub_cubeDirichlet_le hd hm hR1 hr8 hsL₁ hL₁R h2m_s hr_ge hnsR
    ht16 hs_ge_sqrt hs_lb hs_ub hr_lb hL₁_lb hL₁_ub hμ hM hosc0 hf0 hfM hosc_hyp hv)
  let Eu : ℝ := ∫ x, f (x (boxExitTime {y : Fin d → ℤ | intLInfNorm y ≤ R_n} x).toNat)
    ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ))
  let Ev : ℝ := ∫ x, f (x (boxExitTime {y : Fin d → ℤ | intLInfNorm y ≤ R_n} x).toNat)
    ∂(markovChainLaw (Measure.dirac v) (Measure.additiveWalk μ))
  have hEv_nn : 0 ≤ Ev := integral_nonneg fun _ ↦ hf0 _
  have hη_bound : (C_H' + 1) * (C_err / t) * M ≤ η * M := by
    have h1 : (C_H' + 1) * C_err / t ≤ η := by
      rw [div_le_iff₀ ht_pos]; linarith [(div_le_iff₀ hη).mp ht_ge_eta]
    rw [show (C_H' + 1) * (C_err / t) = (C_H' + 1) * C_err / t by ring]
    exact mul_le_mul_of_nonneg_right h1 hM
  have hosc_bound : (2 * C_H' + 2) * osc ≤ 2 * C_RW * osc := by dsimp only [C_RW]; nlinarith
  have h1 : Eu ≤ H (toEuclid u) + (2 * osc + (C_err / t) * M) := sub_le_iff_le_add'.mp hEu_app.2
  have h2 : H (toEuclid v) ≤ Ev + (2 * osc + (C_err / t) * M) := by linarith [hEv_app.1]
  have h3 : C_H' * H (toEuclid v) ≤ C_H' * (Ev + (2 * osc + (C_err / t) * M)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : C_H' * Ev ≤ C_RW * Ev :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_RW]; linarith) hEv_nn
  change Eu ≤ C_RW * Ev + η * M + 2 * C_RW * osc
  calc Eu ≤ H (toEuclid u) + (2 * osc + (C_err / t) * M) := h1
    _ ≤ C_H' * H (toEuclid v) + (2 * osc + (C_err / t) * M) := add_le_add_left hH_harnack _
    _ ≤ C_H' * (Ev + (2 * osc + (C_err / t) * M)) + (2 * osc + (C_err / t) * M) :=
        add_le_add_left h3 _
    _ = C_H' * Ev + (C_H' + 1) * (C_err / t) * M + (2 * C_H' + 2) * osc := by ring
    _ ≤ C_RW * Ev + η * M + 2 * C_RW * osc := add_le_add (add_le_add h4 hη_bound) hosc_bound

/-- Non-vacuity witness on `ℤ^3` with the simple symmetric lattice walk `latticeWalk 3`, margin
`α = 1`, and tolerance `η = 1 / 2`: there exist `C_RW > 0` and `N₁ > 0` such that the uniform box
Harnack inequality holds for all `n ≥ ⌈N₁⌉` and all bounded nonnegative observables with boundary
oscillation `ω`. -/
theorem exists_uniform_box_harnack_latticeWalk_three :
    ∃ C_RW > 0, ∃ N₁ > 0, ∀ (n : ℕ), 1 ≤ n → N₁ ≤ (n : ℝ) →
      ∀ (f : (Fin 3 → ℤ) → ℝ) (M ω : ℝ), 0 ≤ M → 0 ≤ ω →
        (∀ w, 0 ≤ f w) →
        (∀ w, intLInfNorm w ≤ 2 * n + 2 → f w ≤ M) →
        (∀ z w w', intLInfNorm z = 2 * n →
          intLInfNorm (w - z) ≤ ⌊3 * (n : ℝ) ^ ((1 : ℝ) / 10)⌋₊ →
          intLInfNorm (w' - z) ≤ ⌊3 * (n : ℝ) ^ ((1 : ℝ) / 10)⌋₊ →
          |f w - f w'| ≤ ω) →
      ∀ (u v : Fin 3 → ℤ), intLInfNorm u ≤ n → intLInfNorm v ≤ n →
        ∫ x, f (x (boxExitTime {y : Fin 3 → ℤ | intLInfNorm y ≤ 2 * n} x).toNat)
            ∂(markovChainLaw (Measure.dirac u) (latticeWalk 3)) ≤
          C_RW *
            ∫ x, f (x (boxExitTime {y : Fin 3 → ℤ | intLInfNorm y ≤ 2 * n} x).toNat)
              ∂(markovChainLaw (Measure.dirac v) (latticeWalk 3)) +
            (1 / 2 : ℝ) * M + 2 * C_RW * ω := by
  obtain ⟨C_RW, hCRW, hMain⟩ := exists_uniform_box_harnack 3 le_rfl (α := 1) zero_lt_one
  obtain ⟨N₁, hN₁, hN⟩ := hMain (η := 1 / 2) (by norm_num)
  refine ⟨C_RW, hCRW, N₁, hN₁, fun n hn hNn f M ω hM hω hf0 hfM hosc u v hu hv ↦ ?_⟩
  have h2n : ⌊(1 + (1 : ℝ)) * (n : ℝ)⌋₊ = 2 * n := by
    rw [show (1 + (1 : ℝ)) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hlaw (x : Fin 3 → ℤ) :
      markovChainLaw (Measure.dirac x) (latticeWalk 3) =
        markovChainLaw (Measure.dirac x) (Measure.additiveWalk (latticeStepMeasure 3)) := by
    have h : latticeWalk 3 = Measure.additiveWalk (latticeStepMeasure 3) := latticeWalk_def 3
    congr
  rw [hlaw u, hlaw v]
  simpa only [h2n, Nat.cast_one, div_one, mul_one] using
    hN 1 n le_rfl hn (by simpa using hNn) (latticeStepMeasure 3)
      (isSymmetricBoxStep_latticeStepMeasure 3) f M ω hM hω hf0
      (by simpa [h2n] using hfM) (by simpa [h2n] using hosc) u v hu hv

end MainHarnack

end ProbabilityTheory
