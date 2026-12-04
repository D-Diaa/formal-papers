/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuity and Damped Fubini Identities for the Dirichlet Heat Duhamel Kernel

This module establishes positive-time joint continuity of the 1D Dirichlet heat kernel and the
associated semigroup `rdHeatSemigroupMap r` on `RDStateSpace r`, continuity of bounded Duhamel
integrals on `[0, T]`, measurability helpers for `ContinuousOn (Ioi 0)` paths, and the 4D
Tonelli–Fubini exponentially damped Duhamel integration-by-parts identity.

## Main results

- `PaperLib.ProbabilityTheory.continuousOn_dirichletHeatKernel_Ioi`: joint continuity of
  `(t, ξ, η) ↦ dirichletHeatKernel t ξ η` on `(0, ∞) × [0, 1]²`.
- `PaperLib.ProbabilityTheory.continuousOn_rdHeatSemigroupMap_Ioi`: joint continuity of
  `(t, x) ↦ rdHeatSemigroupMap r t x` on `(0, ∞) × RDStateSpace r`.
- `PaperLib.ProbabilityTheory.continuousOn_rdDuhamel`: continuity of bounded Dirichlet Duhamel
  integrals on `[0, t_max]`.
- `PaperLib.ProbabilityTheory.sub_lam_exp_integral_duhamel`: 4D Tonelli–Fubini exponentially
  damped Duhamel identity for bounded measurable space-time kernels.

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probability Theory and Related Fields* 125(2), 271-304 (2003),
  DOI `10.1007/s00440-002-0230-6`.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 7, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

section DirichletDuhamelHelpers

/-- Symmetry of the 1D Dirichlet heat kernel:
`dirichletHeatKernel t ξ η = dirichletHeatKernel t η ξ`. -/
theorem dirichletHeatKernel_symm (t : ℝ) (ξ η : unitInterval) :
    dirichletHeatKernel t ξ η = dirichletHeatKernel t η ξ := by
  rw [dirichletHeatKernel_def, dirichletHeatKernel_def]
  exact tsum_congr fun k ↦ by ring

/-- Pointwise evaluation vector norm bound in `RDStateSpace r`. -/
theorem norm_rdEvalVec_le {r : ℕ} (x : RDStateSpace r) (ξ : unitInterval) :
    ‖WithLp.toLp 2 (fun j : Fin r ↦ x.ofLp j ξ)‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm (x.ofLp j) ξ) 2

/-- Componentwise `sup`-norm domination in `RDStateSpace r`. -/
theorem norm_rdStateSpace_le_of_component {r : ℕ} (x : RDStateSpace r) {c : Fin r → ℝ}
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i ξ, |x.ofLp i ξ| ≤ c i) :
    ‖x‖ ≤ ‖WithLp.toLp 2 c‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖x.ofLp i‖ ≤ c i := (ContinuousMap.norm_le _ (hc i)).mpr (h i)
  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hi 2

private lemma continuousOn_dirichletHeatKernel_Ici {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × unitInterval × unitInterval ↦ dirichletHeatKernel p.1 p.2.1 p.2.2)
      (Ici a ×ˢ univ) := by
  have hsum_maj : Summable (fun k : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * a))) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos Real.pi_pos) ha)))).mul_left
      2
  have hcont_sub : Continuous (fun q : Ici a × (unitInterval × unitInterval) ↦
      dirichletHeatKernel q.1.1 q.2.1 q.2.2) := by
    simp_rw [dirichletHeatKernel_def]
    refine continuous_tsum (fun k ↦ ?_) hsum_maj fun k q ↦ ?_
    · exact (((Real.continuous_exp.comp
          (continuous_const.mul continuous_subtype_val)).comp continuous_fst).mul
        ((continuous_dirichletSineMode k).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_dirichletSineMode k).comp (continuous_snd.comp continuous_snd))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmode : |dirichletSineMode k q.2.1| * |dirichletSineMode k q.2.2| ≤ 2 :=
        (mul_le_mul (abs_dirichletSineMode_le k q.2.1) (abs_dirichletSineMode_le k q.2.2)
          (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
      have hexp : Real.exp (-dirichletEigenvalue k * q.1.1) ≤
          (Real.exp (-(Real.pi ^ 2 * a))) ^ k := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
        have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have h1 : (k : ℝ) * (Real.pi ^ 2 * a) ≤ (((k : ℝ) + 1) * Real.pi) ^ 2 * a := by
          calc (k : ℝ) * (Real.pi ^ 2 * a) = ((k : ℝ) * Real.pi ^ 2) * a := by ring
            _ ≤ (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2) * a :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) ha.le
            _ = (((k : ℝ) + 1) * Real.pi) ^ 2 * a := by ring
        have h2 : (((k : ℝ) + 1) * Real.pi) ^ 2 * a ≤ (((k : ℝ) + 1) * Real.pi) ^ 2 * q.1.1 :=
          mul_le_mul_of_nonneg_left q.1.2 (sq_nonneg _)
        linarith
      exact (mul_assoc _ _ _).trans_le ((mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _)
        (abs_nonneg _)) (pow_nonneg (Real.exp_nonneg _) k)).trans_eq (mul_comm _ 2))
  rw [continuousOn_iff_continuous_domRestrict]
  let e : ↥(Ici a ×ˢ (univ : Set (unitInterval × unitInterval))) →
      Ici a × (unitInterval × unitInterval) := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
  have he : Continuous e := ((continuous_fst.comp continuous_subtype_val).subtype_mk
    _).prodMk (continuous_snd.comp continuous_subtype_val)
  exact hcont_sub.comp he

/-- Joint positive-time continuity of `(t, ξ, η) ↦ dirichletHeatKernel t ξ η` on
`(0, ∞) × [0, 1]²`. -/
theorem continuousOn_dirichletHeatKernel_Ioi :
    ContinuousOn (fun p : ℝ × unitInterval × unitInterval ↦ dirichletHeatKernel p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) := by
  intro p hp
  have ha : 0 < p.1 / 2 := half_pos hp.1
  have hnhds : Ici (p.1 / 2) ×ˢ (univ : Set (unitInterval × unitInterval)) ∈ 𝓝 p := by
    rw [show p = (p.1, p.2) from rfl, nhds_prod_eq]
    exact Filter.prod_mem_prod (Ici_mem_nhds (half_lt_self hp.1)) Filter.univ_mem
  exact ((continuousOn_dirichletHeatKernel_Ici ha p
    ⟨(half_lt_self hp.1).le, mem_univ _⟩).continuousAt hnhds).continuousWithinAt

/-- Borel measurability of `(t, ξ, η) ↦ if 0 < t then dirichletHeatKernel t ξ η else 0`. -/
theorem measurable_dirichletHeatKernel_pos :
    Measurable (fun p : ℝ × unitInterval × unitInterval ↦
      if 0 < p.1 then dirichletHeatKernel p.1 p.2.1 p.2.2 else 0) := by
  let S : ℕ → ℝ × unitInterval × unitInterval → ℝ := fun N p ↦
    if 0 < p.1 then ∑ k ∈ Finset.range N,
      Real.exp (-dirichletEigenvalue k * p.1) * dirichletSineMode k p.2.1 *
        dirichletSineMode k p.2.2
    else 0
  have hS_m : ∀ N, Measurable (S N) := fun N ↦ Measurable.ite
    (measurableSet_lt measurable_const measurable_fst)
    (Finset.measurable_sum _ fun k _ ↦
      ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        ((continuous_dirichletSineMode k).measurable.comp
          (measurable_fst.comp measurable_snd))).mul
        ((continuous_dirichletSineMode k).measurable.comp (measurable_snd.comp measurable_snd)))
    measurable_const
  refine measurable_of_tendsto_metrizable hS_m (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : 0 < p.1
  · simp only [S, hp, ↓reduceIte, dirichletHeatKernel_def]
    exact (summable_dirichletHeatKernel_series hp p.2.1 p.2.2).hasSum.tendsto_sum_nat
  · simp [S, hp]

/-- Joint positive-time continuity of `(t, x) ↦ rdHeatSemigroupMap r t x` on
`(0, ∞) × RDStateSpace r`. -/
theorem continuousOn_rdHeatSemigroupMap_Ioi (r : ℕ) :
    ContinuousOn (fun p : ℝ × RDStateSpace r ↦ rdHeatSemigroupMap r p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  have ha : 0 < t₀ / 2 := half_pos ht₀
  let K : Set (ℝ × unitInterval × unitInterval) := Icc (t₀ / 2) (t₀ + 1) ×ˢ univ
  have hK_uc : UniformContinuousOn
      (fun p : ℝ × unitInterval × unitInterval ↦ dirichletHeatKernel p.1 p.2.1 p.2.2) K :=
    IsCompact.uniformContinuousOn_of_continuous (isCompact_Icc.prod isCompact_univ)
      ((continuousOn_dirichletHeatKernel_Ici ha).mono
        (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
  let ε₁ : ℝ := ε / (2 * (‖x₀‖ + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hK_uc ε₁ hε₁
  let δ : ℝ := min δ₁ (min (t₀ / 2) (min 1 (ε / 2)))
  refine ⟨δ, by positivity, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  have hdt : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
  have hdx : dist x x₀ < δ := (le_max_right _ _).trans_lt hdist
  have ht_mem : t ∈ Icc (t₀ / 2) (t₀ + 1) := by
    rw [Real.dist_eq, abs_lt] at hdt
    exact ⟨by linarith [min_le_right δ₁ (min (t₀ / 2) (min 1 (ε / 2))),
      min_le_left (t₀ / 2) (min 1 (ε / 2))],
      by linarith [min_le_right δ₁ (min (t₀ / 2) (min 1 (ε / 2))),
        min_le_right (t₀ / 2) (min 1 (ε / 2)), min_le_left (1 : ℝ) (ε / 2)]⟩
  have ht₀_mem : t₀ ∈ Icc (t₀ / 2) (t₀ + 1) := ⟨(half_lt_self ht₀).le, by linarith⟩
  have hker_close : ∀ ξ η : unitInterval,
      |dirichletHeatKernel t ξ η - dirichletHeatKernel t₀ ξ η| < ε₁ := fun ξ η ↦ by
    have hp_dist : dist (t, (ξ, η)) (t₀, (ξ, η)) < δ₁ := by
      simpa [Prod.dist_eq, dist_self] using hdt.trans_le (min_le_left _ _)
    simpa [Real.dist_eq] using huc (t, (ξ, η)) ⟨ht_mem, mem_univ _⟩
      (t₀, (ξ, η)) ⟨ht₀_mem, mem_univ _⟩ hp_dist
  have hx₀_diff : ‖rdHeatSemigroupMap r t x₀ - rdHeatSemigroupMap r t₀ x₀‖ ≤ ε / 2 := by
    have hc : ∀ i : Fin r, 0 ≤ ε₁ * ‖x₀.ofLp i‖ := fun i ↦ mul_nonneg hε₁.le (norm_nonneg _)
    have hcomp : ∀ (i : Fin r) (ξ : unitInterval),
        |(rdHeatSemigroupMap r t x₀ - rdHeatSemigroupMap r t₀ x₀).ofLp i ξ| ≤
          ε₁ * ‖x₀.ofLp i‖ := fun i ξ ↦ by
      have ht_pos : 0 < t := ht
      have ht₀_pos : 0 < t₀ := ht₀
      rw [WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply,
        rdHeatSemigroupMap_apply, rdHeatSemigroupMap_apply,
        rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht_pos h),
        rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht₀_pos h)]
      let g₁ : ℝ → ℝ := fun η ↦ dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) *
        x₀.ofLp i (Set.projIcc 0 1 zero_le_one η)
      let g₂ : ℝ → ℝ := fun η ↦ dirichletHeatKernel t₀ ξ (Set.projIcc 0 1 zero_le_one η) *
        x₀.ofLp i (Set.projIcc 0 1 zero_le_one η)
      have hi₁ : IntegrableOn g₁ (Ioo 0 1) volume := integrableOn_projIcc_continuous
        (φ := fun y ↦ dirichletHeatKernel t ξ y * x₀.ofLp i y)
        (((continuous_dirichletHeatKernel_of_pos ht).comp
          (continuous_const.prodMk continuous_id)).mul (x₀.ofLp i).continuous)
      have hi₂ : IntegrableOn g₂ (Ioo 0 1) volume := integrableOn_projIcc_continuous
        (φ := fun y ↦ dirichletHeatKernel t₀ ξ y * x₀.ofLp i y)
        (((continuous_dirichletHeatKernel_of_pos ht₀).comp
          (continuous_const.prodMk continuous_id)).mul (x₀.ofLp i).continuous)
      rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
      have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
      have hint_c : Integrable (fun _ : ℝ ↦ ε₁ * ‖x₀.ofLp i‖) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        integrable_const _
      refine (norm_integral_le_of_norm_le hint_c
        (Eventually.of_forall fun η ↦ ?_)).trans_eq (by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.ofReal_one, ENNReal.toReal_one, one_mul])
      change |g₁ η - g₂ η| ≤ ε₁ * ‖x₀.ofLp i‖
      rw [show g₁ η - g₂ η = (dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) -
            dirichletHeatKernel t₀ ξ (Set.projIcc 0 1 zero_le_one η)) *
            x₀.ofLp i (Set.projIcc 0 1 zero_le_one η) by dsimp [g₁, g₂]; ring, abs_mul]
      exact mul_le_mul (hker_close ξ _).le (ContinuousMap.norm_coe_le_norm (x₀.ofLp i) _)
        (abs_nonneg _) hε₁.le
    have hnorm := norm_rdStateSpace_le_of_component _ hc hcomp
    have hsc : ‖WithLp.toLp 2 (fun i : Fin r ↦ ε₁ * ‖x₀.ofLp i‖)‖ = ε₁ * ‖x₀‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hε₁.le (norm_nonneg _))
        two_ne_zero).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε₁.le, abs_norm, mul_pow]
    refine (hnorm.trans_eq hsc).trans
      ((mul_le_mul_of_nonneg_left (show ‖x₀‖ ≤ ‖x₀‖ + 1 by linarith) hε₁.le).trans_eq ?_)
    dsimp [ε₁]; field_simp
  rw [dist_eq_norm] at hdx
  have hdx' : ‖x - x₀‖ < ε / 2 := hdx.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm, show rdHeatSemigroupMap r t x - rdHeatSemigroupMap r t₀ x₀ =
      rdHeatSemigroupMap r t (x - x₀) +
        (rdHeatSemigroupMap r t x₀ - rdHeatSemigroupMap r t₀ x₀) by simp [map_sub]]
  exact (norm_add_le _ _).trans_lt (by
    linarith [norm_rdHeatSemigroupMap_apply_le r t (x - x₀)])

/-- Borel measurability of `s ↦ if 0 < s then X s.toNNReal else 0` for any `RDStateSpace r`-valued
path continuous on `(0, ∞)`. -/
theorem measurable_pos_rdStateSpace {r : ℕ} [MeasurableSpace (RDStateSpace r)]
    [BorelSpace (RDStateSpace r)] {X : ℝ≥0 → RDStateSpace r} (hX : ContinuousOn X (Ioi 0)) :
    Measurable (fun s : ℝ ↦ if 0 < s then X s.toNNReal else 0) := by
  let Xn : ℕ → ℝ → RDStateSpace r := fun n s ↦
    if 0 < s then X (max s (1 / ((n : ℝ) + 1))).toNNReal else 0
  have hXn_m : ∀ n : ℕ, Measurable (Xn n) := fun n ↦ by
    have hcont : Continuous fun s : ℝ ↦ X (max s (1 / ((n : ℝ) + 1))).toNNReal :=
      hX.comp_continuous (continuous_real_toNNReal.comp (continuous_id.max continuous_const))
        fun s ↦ NNReal.coe_pos.mp (by
          rw [Real.coe_toNNReal _ ((by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).le.trans
            (le_max_right _ _))]
          exact lt_of_lt_of_le (by positivity) (le_max_right _ _))
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) hcont.measurable
      measurable_const
  refine measurable_of_tendsto_metrizable hXn_m (tendsto_pi_nhds.mpr fun s ↦ ?_)
  by_cases hs : 0 < s
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hs
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : 1 / ((n : ℝ) + 1) ≤ s :=
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    simp only [Xn, hs, ↓reduceIte, max_eq_left hle]
  · simp [Xn, hs]

/-- Integrability and `L^1`-contraction bound against `dirichletHeatKernel t ξ (projIcc η)`. -/
theorem integrableOn_projIcc_heatKernel_mul {t : ℝ} (ht : 0 < t) (ξ : unitInterval)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hφ_bd : ∀ η ∈ Ioo (0 : ℝ) 1, |φ η| ≤ M) :
    IntegrableOn (fun η : ℝ ↦
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * φ η)
      (Ioo (0 : ℝ) 1) volume ∧
    |∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * φ η| ≤ M := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let C_t : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k
  have hCt0 : 0 ≤ C_t := tsum_nonneg fun _ ↦ by positivity
  have hker_c : Continuous (fun η : ℝ ↦
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) :=
    (continuous_dirichletHeatKernel_of_pos ht).comp
      (continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
  have hint : IntegrableOn (fun η : ℝ ↦
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * φ η)
      (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_t * M)).mono'
      (hker_c.aestronglyMeasurable.mul hφ_m.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun η hη ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_dirichletHeatKernel_le_tsum ht ξ _) (hφ_bd η hη) (abs_nonneg _) hCt0
  have hker_int : IntegrableOn
      (fun η : ℝ ↦ dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * M)
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel t ξ y)
      ((continuous_dirichletHeatKernel_of_pos ht).comp
        (continuous_const.prodMk continuous_id))).mul_const M
  have hle_M : |∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * φ η| ≤ M := by
    have h1 := norm_integral_le_integral_norm (f := fun η : ℝ ↦
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * φ η)
      (μ := volume.restrict (Ioo (0 : ℝ) 1))
    have h2 : (∫ η in Ioo (0 : ℝ) 1, ‖dirichletHeatKernel t ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * φ η‖) ≤
        ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * M := by
      refine integral_mono_ae hint.norm hker_int ((ae_restrict_mem measurableSet_Ioo).mono
        fun η hη ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg ht ξ _)]
      exact mul_le_mul_of_nonneg_left (hφ_bd η hη) (dirichletHeatKernel_nonneg ht ξ _)
    have h3 : (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * M) ≤ M := by
      rw [integral_mul_const]
      exact mul_le_of_le_one_left hM (integral_dirichletHeatKernel_le_one ht ξ)
    exact h1.trans (h2.trans h3)
  exact ⟨hint, hle_M⟩

/-- Joint 2D Tonelli integrability of the Dirichlet heat Duhamel integrand on `(0, u) × (0, 1)`. -/
theorem integrable_duhamel_2d {u : ℝ} (a : unitInterval) {F : ℝ → ℝ → ℝ}
    (hF_m : Measurable (Function.uncurry F)) {M : ℝ} (hM : 0 ≤ M)
    (hF_bd : ∀ s ∈ Ioo (0 : ℝ) u, ∀ η ∈ Ioo (0 : ℝ) 1, |F s η| ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦
      (if 0 < u - p.1 then
        dirichletHeatKernel (u - p.1) a (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
      else 0) * F p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) u)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let μu := volume.restrict (Ioo (0 : ℝ) u)
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μu := ⟨by simp⟩
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  have hker_m : Measurable (fun p : ℝ × ℝ ↦
      if 0 < u - p.1 then
        dirichletHeatKernel (u - p.1) a (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
      else 0) :=
    measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_fst).prodMk
      ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
        (h := zero_le_one))).measurable.comp measurable_snd))
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    (if 0 < u - p.1 then
      dirichletHeatKernel (u - p.1) a (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
    else 0) * F p.1 p.2
  refine ⟨(hker_m.mul hF_m).aestronglyMeasurable, ?_⟩
  let B : ℝ × ℝ → ENNReal := fun p ↦ ENNReal.ofReal
    ((if 0 < u - p.1 then
      dirichletHeatKernel (u - p.1) a (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
    else 0) * M)
  have hB_m : Measurable B := ENNReal.measurable_ofReal.comp (hker_m.mul measurable_const)
  have hle_B : ∀ᵐ p ∂(μu.prod μ1), (‖Φ p‖₊ : ENNReal) ≤ B p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hp1 hp2
    change ‖Φ p‖ₑ ≤ B p
    rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp [Φ, B]; by_cases hup : 0 < u - p.1
    · simp only [hup, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg hup a _)]
      exact mul_le_mul_of_nonneg_left (hF_bd p.1 hp1 p.2 hp2) (dirichletHeatKernel_nonneg hup a _)
    · simp [hup]
  have hlint_B : ∫⁻ p, B p ∂(μu.prod μ1) ≤ ENNReal.ofReal M * μu univ := by
    rw [lintegral_prod B hB_m.aemeasurable]
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)).trans_eq
      (by rw [lintegral_const])
    have hus : 0 < u - s := sub_pos.mpr hs.2
    have hker_int : Integrable (fun η : ℝ ↦
        dirichletHeatKernel (u - s) a (Set.projIcc (0 : ℝ) 1 zero_le_one η) * M) μ1 :=
      (integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel (u - s) a y)
        ((continuous_dirichletHeatKernel_of_pos hus).comp
          (continuous_const.prodMk continuous_id))).mul_const M
    have hnn : 0 ≤ᵐ[μ1] fun η : ℝ ↦
        dirichletHeatKernel (u - s) a (Set.projIcc (0 : ℝ) 1 zero_le_one η) * M :=
      Eventually.of_forall fun _ ↦ mul_nonneg (dirichletHeatKernel_nonneg hus a _) hM
    have heq : (fun η : ℝ ↦ B (s, η)) = fun η : ℝ ↦ ENNReal.ofReal
        (dirichletHeatKernel (u - s) a (Set.projIcc (0 : ℝ) 1 zero_le_one η) * M) := by
      ext η; simp [B, hs.2]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hker_int hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_mul_const]
    exact mul_le_of_le_one_left hM (integral_dirichletHeatKernel_le_one hus a)
  exact lt_of_le_of_lt ((lintegral_mono_ae hle_B).trans hlint_B)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μu univ))

/-- Continuity on `[0, t_max]` of bounded measurable Dirichlet heat Duhamel integrals. -/
theorem continuousOn_rdDuhamel {t_max : ℝ} (ξ : unitInterval)
    {F : ℝ → ℝ → ℝ} (hF_m : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 ≤ M) (hF_bd : ∀ s ∈ Ioo (0 : ℝ) t_max, ∀ η ∈ Ioo (0 : ℝ) 1, |F s η| ≤ M) :
    ContinuousOn (fun u : ℝ ↦ ∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η)
      (Icc 0 t_max) := by
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  let g_pos : ℝ → ℝ → ℝ := fun u s ↦ ∫ η in Ioo (0 : ℝ) 1,
    (if 0 < u - s then
      dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    else 0) * F s η
  let I_fn : ℝ → ℝ := fun u ↦ ∫ s in Ioo (0 : ℝ) u, g_pos u s
  have hI_eq : ∀ u : ℝ, (∫ s in Ioo (0 : ℝ) u, ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η) = I_fn u :=
    fun u ↦ setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [g_pos, hs.2]
  simp_rw [hI_eq]
  have hg_sm : ∀ u : ℝ, StronglyMeasurable (g_pos u) := fun u ↦ by
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦
        (if 0 < u - p.1 then
          dirichletHeatKernel (u - p.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
        else 0) * F p.1 p.2) :=
      (measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_fst).prodMk
        ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
          (h := zero_le_one))).measurable.comp measurable_snd))).mul hF_m
    exact hm_prod.stronglyMeasurable.integral_prod_right' (ν := μ1)
  have hg_bd : ∀ {u s : ℝ}, s ∈ Ioo (0 : ℝ) t_max → |g_pos u s| ≤ M := fun {u s} hs ↦ by
    by_cases hus : 0 < u - s
    · have hsm : Measurable (fun η ↦ F s η) := hF_m.comp (measurable_const.prodMk measurable_id)
      simpa only [g_pos, hus, ↓reduceIte] using
        (integrableOn_projIcc_heatKernel_mul hus ξ hsm hM (hF_bd s hs)).2
    · dsimp only [g_pos]
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hus), zero_mul, integral_zero, abs_zero]
      exact hM
  have hg_int : ∀ {u a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t_max →
      IntegrableOn (g_pos u) (Ioo a b) volume ∧
        |∫ s in Ioo a b, g_pos u s| ≤ M * (b - a) := fun {u a b} ha hab hb ↦ by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    have hint_M : IntegrableOn (fun _ : ℝ ↦ M) (Ioo a b) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hint : IntegrableOn (g_pos u) (Ioo a b) volume :=
      hint_M.mono' (hg_sm u).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact hg_bd ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩)
    have hle_b := norm_integral_le_of_norm_le hint_M
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hg_bd (u := u) ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩)
    have hle : |∫ s in Ioo a b, g_pos u s| ≤ M * (b - a) := by
      refine hle_b.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
    exact ⟨hint, hle⟩
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  rcases eq_or_lt_of_le hu₀.1 with rfl | hu₀_pos
  · refine ⟨ε / (M + 1), by positivity, fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1] at hdist
    have hI0 : I_fn 0 = 0 := by simp [I_fn]
    rw [Real.dist_eq, hI0, sub_zero]
    have hle := (hg_int le_rfl hu.1 hu.2 (u := u)).2
    rw [sub_zero] at hle
    have hlt : M * u < ε := by
      calc M * u ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact hle.trans_lt hlt
  · let δ₀ : ℝ := min (u₀ / 4) (ε / (12 * (M + 1)))
    have hδ₀ : 0 < δ₀ := by positivity
    let a : ℝ := u₀ - 2 * δ₀
    have ha0 : 0 < a := by have : δ₀ ≤ u₀ / 4 := min_le_left _ _; linarith
    have hau₀ : a < u₀ := by linarith
    have hcont_a : ContinuousAt (fun u : ℝ ↦ ∫ s in Ioo (0 : ℝ) a, g_pos u s) u₀ := by
      have hnhds : Ioo (u₀ - δ₀) (u₀ + δ₀) ∈ 𝓝 u₀ := Ioo_mem_nhds (by linarith) (by linarith)
      refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ M) ?_ ?_
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)) ?_
      · exact Eventually.of_forall fun u ↦ (hg_sm u).aestronglyMeasurable
      · exact Eventually.of_forall fun _ ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hg_bd ⟨hs.1, hs.2.trans (hau₀.trans_le hu₀.2)⟩
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
        have hs_a : s < u₀ - 2 * δ₀ := hs.2
        have hus₀_pos : 0 < u₀ - s := by linarith
        let C_d := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * δ₀))) ^ k
        have hCd0 : 0 ≤ C_d := tsum_nonneg fun _ ↦ by positivity
        have hsm_F : Measurable (fun η : ℝ ↦ F s η) :=
          hF_m.comp (measurable_const.prodMk measurable_id)
        refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ C_d * M) ?_ ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_d * M)) ?_
        · refine Eventually.of_forall fun u ↦ ?_
          have hker_m : Measurable (fun η : ℝ ↦ if 0 < u - s then
              dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) else 0) :=
            measurable_dirichletHeatKernel_pos.comp (measurable_const.prodMk
              ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
                (h := zero_le_one))).measurable))
          exact (hker_m.mul hsm_F).aestronglyMeasurable
        · filter_upwards [hnhds] with u hu_ball
          have hus : δ₀ < u - s := by linarith [hu_ball.1, hs_a]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
          rw [Real.norm_eq_abs, ite_eq_left_iff.mpr (fun h ↦ absurd (hδ₀.trans hus) h), abs_mul]
          have hker_le : |dirichletHeatKernel (u - s) ξ
              (Set.projIcc (0 : ℝ) 1 zero_le_one η)| ≤ C_d :=
            (abs_dirichletHeatKernel_le_tsum (hδ₀.trans hus) ξ _).trans
              (Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by
                  nlinarith [sq_pos_of_pos Real.pi_pos])) k) zero_le_two)
                ((summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
                  (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos Real.pi_pos)
                    (hδ₀.trans hus))))).mul_left 2)
                ((summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
                  (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos Real.pi_pos) hδ₀)))).mul_left 2))
          exact mul_le_mul hker_le (hF_bd s ⟨hs.1, hs.2.trans (hau₀.trans_le hu₀.2)⟩ η hη)
            (abs_nonneg _) hCd0
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η _
          have hcont_k : ContinuousAt (fun u : ℝ ↦
              dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) u₀ := by
            let y₀ : unitInterval × unitInterval := (ξ, Set.projIcc (0 : ℝ) 1 zero_le_one η)
            have hnh : Ioi (0 : ℝ) ×ˢ (univ : Set (unitInterval × unitInterval)) ∈ 𝓝 (u₀ - s, y₀) :=
              (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hus₀_pos, mem_univ _⟩
            have hg : ContinuousAt (fun u : ℝ ↦ (u - s, y₀)) u₀ :=
              (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
            exact (continuousOn_dirichletHeatKernel_Ioi.continuousAt hnh).comp_of_eq hg rfl
          have hev_eq : (fun u : ℝ ↦
              (if 0 < u - s then
                dirichletHeatKernel (u - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η)
              else 0) * F s η) =ᶠ[𝓝 u₀]
              fun u ↦ dirichletHeatKernel (u - s) ξ
                (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η := by
            filter_upwards [hnhds] with u hu_ball
            have hus : 0 < u - s := by linarith [hu_ball.1, hs_a]
            simp [hus]
          exact ContinuousAt.congr (hcont_k.mul continuousAt_const) hev_eq.symm
    obtain ⟨δ₁, hδ₁, hδ₁_close⟩ := Metric.continuousAt_iff.mp hcont_a (ε / 2) (half_pos hε)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun u hu hdist ↦ ?_⟩
    have hdu0 : |u - u₀| < δ₀ := (Real.dist_eq u u₀ ▸ hdist).trans_le (min_le_left _ _)
    have hdu1 : dist u u₀ < δ₁ := hdist.trans_le (min_le_right _ _)
    have hau : a < u := by linarith [(abs_lt.mp hdu0).1]
    have hsplit : ∀ {w : ℝ}, a < w → w ≤ t_max →
        I_fn w = (∫ s in Ioo (0 : ℝ) a, g_pos w s) + ∫ s in Ioo a w, g_pos w s :=
      fun {w} haw hwT ↦ by
        have hU : Ioo (0 : ℝ) w = Ioo (0 : ℝ) a ∪ Ico a w :=
          (Ioo_union_Ico_eq_Ioo ha0 haw.le).symm
        have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ico a w) :=
          disjoint_iff_forall_ne.mpr fun _ h1 _ h2 h ↦ absurd (h ▸ h1.2) (not_lt.mpr h2.1)
        have hi1 := (hg_int le_rfl ha0.le (haw.le.trans hwT) (u := w)).1
        have hi2 : IntegrableOn (g_pos w) (Ico a w) volume := by
          have : IsFiniteMeasure (volume.restrict (Ico a w)) := ⟨by simp⟩
          refine (integrableOn_const (hs := by simp) (C := M)).mono'
            (hg_sm w).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ico).mono fun s hs ↦ by
              rw [Real.norm_eq_abs]
              exact hg_bd ⟨lt_of_lt_of_le ha0 hs.1, hs.2.trans_le hwT⟩)
        dsimp [I_fn]; rw [hU, setIntegral_union hdisj measurableSet_Ico hi1 hi2,
          integral_Ico_eq_integral_Ioo]
    rw [Real.dist_eq, hsplit hau hu.2, hsplit hau₀ hu₀.2,
      show ((∫ s in Ioo (0 : ℝ) a, g_pos u s) + ∫ s in Ioo a u, g_pos u s) -
          ((∫ s in Ioo (0 : ℝ) a, g_pos u₀ s) + ∫ s in Ioo a u₀, g_pos u₀ s) =
        ((∫ s in Ioo (0 : ℝ) a, g_pos u s) - ∫ s in Ioo (0 : ℝ) a, g_pos u₀ s) +
          ((∫ s in Ioo a u, g_pos u s) - ∫ s in Ioo a u₀, g_pos u₀ s) by ring]
    have h1 : |(∫ s in Ioo (0 : ℝ) a, g_pos u s) - ∫ s in Ioo (0 : ℝ) a, g_pos u₀ s| < ε / 2 :=
      Real.dist_eq _ _ ▸ hδ₁_close hdu1
    have h2 : |∫ s in Ioo a u, g_pos u s| ≤ M * (3 * δ₀) :=
      (hg_int ha0.le hau.le hu.2 (u := u)).2.trans
        (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hdu0).2]) hM)
    have h3 : |∫ s in Ioo a u₀, g_pos u₀ s| ≤ M * (2 * δ₀) := by
      refine (hg_int ha0.le hau₀.le hu₀.2 (u := u₀)).2.trans_eq ?_; dsimp [a]; ring_nf
    have h5M : M * (3 * δ₀) + M * (2 * δ₀) < ε / 2 := by
      have hle : δ₀ ≤ ε / (12 * (M + 1)) := min_le_right _ _
      nlinarith [div_mul_cancel₀ ε (by positivity : 12 * (M + 1) ≠ 0)]
    have h23 : |(∫ s in Ioo a u, g_pos u s) - ∫ s in Ioo a u₀, g_pos u₀ s| ≤
        |∫ s in Ioo a u, g_pos u s| + |∫ s in Ioo a u₀, g_pos u₀ s| := by
      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    calc |((∫ s in Ioo (0 : ℝ) a, g_pos u s) - ∫ s in Ioo (0 : ℝ) a, g_pos u₀ s) +
            ((∫ s in Ioo a u, g_pos u s) - ∫ s in Ioo a u₀, g_pos u₀ s)|
        ≤ |(∫ s in Ioo (0 : ℝ) a, g_pos u s) - ∫ s in Ioo (0 : ℝ) a, g_pos u₀ s| +
            |(∫ s in Ioo a u, g_pos u s) - ∫ s in Ioo a u₀, g_pos u₀ s| := abs_add_le _ _
      _ ≤ |(∫ s in Ioo (0 : ℝ) a, g_pos u s) - ∫ s in Ioo (0 : ℝ) a, g_pos u₀ s| +
            (|∫ s in Ioo a u, g_pos u s| + |∫ s in Ioo a u₀, g_pos u₀ s|) :=
          add_le_add (le_refl _) h23
      _ < ε / 2 + ε / 2 := add_lt_add h1 (lt_of_le_of_lt (add_le_add h2 h3) h5M)
      _ = ε := add_halves ε

/-- Integrability on `(0, t)` of the exponentially damped heat-semigroup Duhamel composition. -/
theorem integrableOn_w_mul_heat_duhamel {t lam M : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hM : 0 ≤ M) (ξ : unitInterval) {F : ℝ → ℝ → ℝ} (hF_m : Measurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Ioo (0 : ℝ) t, ∀ η ∈ Ioo (0 : ℝ) 1, |F s η| ≤ M) :
    IntegrableOn (fun r_t : ℝ ↦ (lam * Real.exp (-lam * (t - r_t))) *
      ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - r_t) ξ
        (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
            (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η) (Ioo (0 : ℝ) t) volume := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μt := ⟨by simp⟩
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  let g_duh : ℝ × ℝ → ℝ := fun p ↦ ∫ s in Ioo (0 : ℝ) p.1, ∫ η in Ioo (0 : ℝ) 1,
    (if 0 < p.1 - s then
      dirichletHeatKernel (p.1 - s) (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
        (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    else 0) * F s η
  have hg_duh_sm : StronglyMeasurable g_duh := by
    let Φ₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
      if q.2.1 ∈ Ioo (0 : ℝ) q.1.1 then
        (if 0 < q.1.1 - q.2.1 then
          dirichletHeatKernel (q.1.1 - q.2.1) (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
            (Set.projIcc (0 : ℝ) 1 zero_le_one q.2.2)
        else 0) * F q.2.1 q.2.2
      else 0
    have hΦ₁_m : Measurable Φ₁ := Measurable.ite
      ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst)))
      ((measurable_dirichletHeatKernel_pos.comp (((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd)).prodMk
        (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
          (measurable_snd.comp measurable_fst)).prodMk
          ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
            (measurable_snd.comp measurable_snd))))).mul
        (hF_m.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd))))
      measurable_const
    let Φ₁' : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q ↦ Φ₁ (q.1.1, (q.1.2, q.2))
    have hΦ₁'_m : Measurable Φ₁' := hΦ₁_m.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have heq_duh : g_duh = fun p : ℝ × ℝ ↦
        ∫ s : ℝ, ∫ η in Ioo (0 : ℝ) 1, Φ₁' ((p, s), η) := by
      ext p; dsimp only [g_duh]; rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo (0 : ℝ) p.1
      · rw [Set.indicator_of_mem hs]
        refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
        dsimp only [Φ₁', Φ₁]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (sub_pos.mpr hs.2) h)]
      · have hΦ₀ : ∀ η, Φ₁' ((p, s), η) = 0 := fun η ↦ by
          dsimp only [Φ₁', Φ₁]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hs)
        simp only [Set.indicator_of_notMem hs, hΦ₀, integral_zero]
    rw [heq_duh]
    exact (hΦ₁'_m.stronglyMeasurable.integral_prod_right' (ν := μ1)).integral_prod_right'
      (ν := volume)
  have houter_m : Measurable (fun p : ℝ × ℝ ↦ (lam * Real.exp (-lam * (t - p.1))) *
      (if 0 < t - p.1 then
        dirichletHeatKernel (t - p.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
      else 0)) :=
    (by fun_prop : Measurable fun r ↦ lam * Real.exp (-lam * (t - r))).comp measurable_fst |>.mul
      (measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_fst).prodMk
        ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
          (h := zero_le_one))).measurable.comp measurable_snd)))
  have hsm : StronglyMeasurable (fun r_t : ℝ ↦
      ∫ ζ in Ioo (0 : ℝ) 1, (lam * Real.exp (-lam * (t - r_t))) *
        (if 0 < t - r_t then
          dirichletHeatKernel (t - r_t) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
        else 0) * g_duh (r_t, ζ)) :=
    (houter_m.stronglyMeasurable.mul hg_duh_sm).integral_prod_right' (ν := μ1)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := lam * (M * t))).mono'
    (hsm.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r_t hr ↦ by
      have htr : 0 < t - r_t := sub_pos.mpr hr.2
      simp only [htr, ↓reduceIte, mul_assoc, integral_const_mul]
      congr 2; refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
      congr 1; dsimp only [g_duh]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (sub_pos.mpr hs.2) h)]))
    ((ae_restrict_mem measurableSet_Ioo).mono fun r_t hr ↦ ?_)
  have htr : 0 < t - r_t := sub_pos.mpr hr.2
  have hw_le : |lam * Real.exp (-lam * (t - r_t))| ≤ lam := by
    rw [abs_of_pos (mul_pos hlam (Real.exp_pos _))]
    exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hr.2]))
  let φ_ζ : ℝ → ℝ := fun ζ ↦ ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
    dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
      (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η
  have hφ_m : Measurable φ_ζ := by
    have hm_r : Measurable (fun ζ : ℝ ↦ (r_t, ζ)) := measurable_const.prodMk measurable_id
    have hsm' := hg_duh_sm.comp_measurable hm_r
    have heq_φ : φ_ζ = fun ζ ↦ g_duh (r_t, ζ) := by
      ext ζ; dsimp only [φ_ζ, g_duh, Function.comp_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (sub_pos.mpr hs.2) h)]
    rw [heq_φ]
    exact hsm'.measurable
  have hφ_bd : ∀ ζ ∈ Ioo (0 : ℝ) 1, |φ_ζ ζ| ≤ M * t := fun ζ _ ↦ by
    have h1 : ∀ s ∈ Ioo (0 : ℝ) r_t, |∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η| ≤ M := fun s hs ↦
      (integrableOn_projIcc_heatKernel_mul (sub_pos.mpr hs.2) _
        (hF_m.comp (measurable_const.prodMk measurable_id)) hM
        (fun η hη ↦ hF_bd s ⟨hs.1, hs.2.trans hr.2⟩ η hη)).2
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) r_t)) := ⟨by simp⟩
    have hint_M : IntegrableOn (fun _ : ℝ ↦ M) (Ioo (0 : ℝ) r_t) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hle_r := norm_integral_le_of_norm_le hint_M
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact h1 s hs)
    refine hle_r.trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hr.1.le, mul_comm]
    exact mul_le_mul_of_nonneg_left hr.2.le hM
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hw_le (integrableOn_projIcc_heatKernel_mul htr ξ hφ_m (mul_nonneg hM ht.le)
    hφ_bd).2 (abs_nonneg _) hlam.le

private lemma integral_lam_exp_Ioo_eq {lam a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioo a b, lam * Real.exp (-lam * (b - r)) = 1 - Real.exp (-lam * (b - a)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun r ↦ Real.exp (-lam * (b - r))) (lam * Real.exp (-lam * (b - x))) x :=
    fun x _ ↦ ((Real.hasDerivAt_exp _).comp x
      (by simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-lam))).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r : ℝ ↦ lam * Real.exp (-lam * (b - r))).intervalIntegrable a b)]
  simp

/-- Exponentially damped 4D Tonelli–Fubini Duhamel identity for the 1D Dirichlet heat kernel. -/
theorem sub_lam_exp_integral_duhamel {t lam M : ℝ} (hlam : 0 < lam)
    (hM : 0 ≤ M) (ξ : unitInterval) {F : ℝ → ℝ → ℝ} (hF_m : Measurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Ioo (0 : ℝ) t, ∀ η ∈ Ioo (0 : ℝ) 1, |F s η| ≤ M) :
    (∫ r_t in Ioo (0 : ℝ) t, (lam * Real.exp (-lam * (t - r_t))) *
      ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - r_t) ξ
        (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
            (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η) =
      ∫ s in Ioo (0 : ℝ) t, ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-lam * (t - s))) * dirichletHeatKernel (t - s) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μt := ⟨by simp⟩
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  let μP := μt.prod μ1
  let w : ℝ → ℝ := fun r ↦ lam * Real.exp (-lam * (t - r))
  have hm1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ if 0 < t - q.1.1 then
      dirichletHeatKernel (t - q.1.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2) else 0) :=
    measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub
      (measurable_fst.comp measurable_fst)).prodMk
      ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
        (h := zero_le_one))).measurable.comp (measurable_snd.comp measurable_fst)))
  have hm2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ if 0 < q.1.1 - q.2.1 then
      dirichletHeatKernel (q.1.1 - q.2.1) (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
        (Set.projIcc (0 : ℝ) 1 zero_le_one q.2.2) else 0) :=
    measurable_dirichletHeatKernel_pos.comp (((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)).prodMk
      (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
        (measurable_snd.comp measurable_fst)).prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
          (measurable_snd.comp measurable_snd))))
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    if q.2.1 < q.1.1 then
      w q.1.1 * (if 0 < t - q.1.1 then
          dirichletHeatKernel (t - q.1.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
        else 0) *
        (if 0 < q.1.1 - q.2.1 then
          dirichletHeatKernel (q.1.1 - q.2.1) (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
            (Set.projIcc (0 : ℝ) 1 zero_le_one q.2.2)
        else 0) * F q.2.1 q.2.2
    else 0
  have hlt_m : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2.1 < q.1.1} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  have hΨ_m : Measurable Ψ := Measurable.ite hlt_m
    ((((by fun_prop : Measurable fun r ↦ w r).comp
      (measurable_fst.comp measurable_fst)).mul hm1).mul hm2 |>.mul
      (hF_m.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))))
    measurable_const
  let B : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal := fun q ↦
    if q.2.1 < q.1.1 then
      ENNReal.ofReal (lam *
        (if 0 < t - q.1.1 then
          dirichletHeatKernel (t - q.1.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
        else 0) *
        (if 0 < q.1.1 - q.2.1 then
          dirichletHeatKernel (q.1.1 - q.2.1) (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
            (Set.projIcc (0 : ℝ) 1 zero_le_one q.2.2)
        else 0) * M)
    else 0
  have hB_m : Measurable B := Measurable.ite hlt_m
    (ENNReal.measurable_ofReal.comp (((measurable_const.mul hm1).mul hm2).mul measurable_const))
    measurable_const
  have hΨ_int : Integrable Ψ (μP.prod μP) := by
    refine ⟨hΨ_m.aestronglyMeasurable, ?_⟩
    have hle_B : ∀ᵐ q ∂(μP.prod μP), (‖Ψ q‖₊ : ENNReal) ≤ B q := by
      filter_upwards
        [(Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae
          (ae_restrict_mem measurableSet_Ioo),
         (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
          (ae_restrict_mem measurableSet_Ioo),
         (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
          (ae_restrict_mem measurableSet_Ioo)] with q hr hs hη
      change ‖Ψ q‖ₑ ≤ B q
      rw [Real.eNorm_eq_ofReal_abs]; dsimp [Ψ, B]
      by_cases hsr : q.2.1 < q.1.1
      · have htr : 0 < t - q.1.1 := sub_pos.mpr hr.2
        have hrs : 0 < q.1.1 - q.2.1 := sub_pos.mpr hsr
        simp only [hsr, htr, hrs, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have hw_le : |w q.1.1| ≤ lam := by
          rw [abs_of_pos (mul_pos hlam (Real.exp_pos _))]
          exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hr.2]))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg htr ξ _),
          abs_of_nonneg (dirichletHeatKernel_nonneg hrs _ _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le
          (dirichletHeatKernel_nonneg htr ξ _)) (dirichletHeatKernel_nonneg hrs _ _))
          (hF_bd q.2.1 hs q.2.2 hη) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hlam.le (dirichletHeatKernel_nonneg htr ξ _))
            (dirichletHeatKernel_nonneg hrs _ _))
      · simp [hsr]
    have hlint_B : ∫⁻ q, B q ∂(μP.prod μP) ≤ ENNReal.ofReal (lam * M) * μt univ * μt univ := by
      rw [lintegral_prod B hB_m.aemeasurable]
      have h_out : ∫⁻ p₁ : ℝ × ℝ, ∫⁻ p₂ : ℝ × ℝ, B (p₁, p₂) ∂μP ∂μP ≤
          ∫⁻ p₁ : ℝ × ℝ, ENNReal.ofReal (lam * M) * μt univ *
            ENNReal.ofReal (if 0 < t - p₁.1 then
              dirichletHeatKernel (t - p₁.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
            else 0) ∂μP := by
        refine lintegral_mono_ae
          ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
            fun p₁ hr ↦ ?_)
        have htr : 0 < t - p₁.1 := sub_pos.mpr hr.2
        rw [lintegral_prod (fun p₂ : ℝ × ℝ ↦ B (p₁, p₂))
          (hB_m.comp (measurable_const.prodMk measurable_id)).aemeasurable]
        have h_s : ∀ s ∈ Ioo (0 : ℝ) t, (∫⁻ η : ℝ, B (p₁, (s, η)) ∂μ1) ≤
            ENNReal.ofReal (lam * M) *
              ENNReal.ofReal (dirichletHeatKernel (t - p₁.1) ξ
                (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)) := fun s _ ↦ by
          by_cases hsr : s < p₁.1
          · have hrs : 0 < p₁.1 - s := sub_pos.mpr hsr
            let c := lam * M * dirichletHeatKernel (t - p₁.1) ξ
              (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
            have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hlam.le hM)
              (dirichletHeatKernel_nonneg htr ξ _)
            have hker_int : Integrable (fun η : ℝ ↦
                dirichletHeatKernel (p₁.1 - s) (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η) * c) μ1 :=
              (integrableOn_projIcc_continuous (φ := fun y ↦
                dirichletHeatKernel (p₁.1 - s) (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2) y)
                ((continuous_dirichletHeatKernel_of_pos hrs).comp
                  (continuous_const.prodMk continuous_id))).mul_const c
            have hnn : 0 ≤ᵐ[μ1] fun η : ℝ ↦
                dirichletHeatKernel (p₁.1 - s) (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η) * c :=
              Eventually.of_forall fun _ ↦ mul_nonneg (dirichletHeatKernel_nonneg hrs _ _) hc0
            have heq : (fun η : ℝ ↦ B (p₁, (s, η))) = fun η : ℝ ↦ ENNReal.ofReal
                (dirichletHeatKernel (p₁.1 - s) (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
                  (Set.projIcc (0 : ℝ) 1 zero_le_one η) * c) := by
              ext η; simp only [B, hsr, htr, hrs, ↓reduceIte, c]; ring_nf
            rw [heq, ← ofReal_integral_eq_lintegral_ofReal hker_int hnn]
            refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
              (ENNReal.ofReal_mul (mul_nonneg hlam.le hM))
            rw [integral_mul_const]
            exact mul_le_of_le_one_left hc0 (integral_dirichletHeatKernel_le_one hrs _)
          · simp [B, hsr]
        refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono h_s)).trans_eq ?_
        rw [lintegral_const, ite_eq_left_iff.mpr (fun h ↦ absurd htr h)]; ring
      refine h_out.trans ?_
      have h_in_m : Measurable (fun p₁ : ℝ × ℝ ↦ ENNReal.ofReal (lam * M) * μt univ *
          ENNReal.ofReal (if 0 < t - p₁.1 then
            dirichletHeatKernel (t - p₁.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
          else 0)) :=
        measurable_const.mul (ENNReal.measurable_ofReal.comp
          (measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_fst).prodMk
            ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
              (h := zero_le_one))).measurable.comp measurable_snd))))
      rw [lintegral_prod _ h_in_m.aemeasurable]
      refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)).trans
        (by rw [lintegral_const])
      have htr : 0 < t - r := sub_pos.mpr hr.2
      have hζ_m : Measurable (fun ζ : ℝ ↦ ENNReal.ofReal (if 0 < t - r then
          dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) else 0)) :=
        ENNReal.measurable_ofReal.comp (by
          simp only [htr, ↓reduceIte]
          exact ((continuous_dirichletHeatKernel_of_pos htr).comp (continuous_const.prodMk
            (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))).measurable)
      rw [lintegral_const_mul _ hζ_m]
      have hker_int : Integrable (fun ζ : ℝ ↦
          dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)) μ1 :=
        integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel (t - r) ξ y)
          ((continuous_dirichletHeatKernel_of_pos htr).comp
            (continuous_const.prodMk continuous_id))
      have hnn : 0 ≤ᵐ[μ1] fun ζ : ℝ ↦
          dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) :=
        Eventually.of_forall fun _ ↦ dirichletHeatKernel_nonneg htr ξ _
      have heq : (fun ζ : ℝ ↦ ENNReal.ofReal (if 0 < t - r then
            dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) else 0)) =
          fun ζ ↦ ENNReal.ofReal (dirichletHeatKernel (t - r) ξ
            (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)) := by ext ζ; simp [htr]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hker_int hnn]
      exact mul_le_of_le_one_right (by positivity)
        (ENNReal.ofReal_le_one.mpr (integral_dirichletHeatKernel_le_one htr ξ))
    exact lt_of_le_of_lt ((lintegral_mono_ae hle_B).trans hlint_B)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μt univ))
        (measure_lt_top μt univ))
  have hway1 : (∫ q, Ψ q ∂(μP.prod μP)) =
      ∫ r_t in Ioo (0 : ℝ) t, w r_t *
        ∫ ζ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - r_t) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
          ∫ s in Ioo (0 : ℝ) r_t, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (r_t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
              (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η := by
    rw [integral_prod Ψ hΨ_int, integral_prod _ hΨ_int.integral_prod_left]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
    have htr : 0 < t - r := sub_pos.mpr hr.2
    let aζ : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ζ
    have hint_2d := integrable_duhamel_2d (u := r) aζ hF_m hM
      fun s hs η hη ↦ hF_bd s ⟨hs.1, hs.2.trans hr.2⟩ η hη
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ (if 0 < r - p.1 then
        dirichletHeatKernel (r - p.1) aζ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
      else 0) * F p.1 p.2
    have hpt_eq : (fun p₂ : ℝ × ℝ ↦ Ψ ((r, ζ), p₂)) =ᵐ[μt.prod μ1]
        fun p₂ ↦ (w r * dirichletHeatKernel (t - r) ξ aζ) *
          (Ioo (0 : ℝ) r ×ˢ univ).indicator g₂ p₂ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with p₂ hp₂
      by_cases hsr : p₂.1 < r
      · have hrs : 0 < r - p₂.1 := sub_pos.mpr hsr
        simp only [Ψ, g₂, hsr, htr, hrs, hp₂.1, mem_prod, mem_Ioo, mem_univ, and_true,
          Set.indicator_of_mem, ↓reduceIte, aζ]
        ring
      · simp [Ψ, g₂, hsr, show ¬ (p₂.1 ∈ Ioo (0 : ℝ) r) from fun h ↦ hsr h.2]
    rw [integral_congr_ae hpt_eq, integral_const_mul,
      integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), Measure.prod_restrict,
      Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ), prod_inter_prod,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hr.2.le), univ_inter,
      ← Measure.prod_restrict, integral_prod _ hint_2d]
    have heq_in : (∫ s in Ioo (0 : ℝ) r, ∫ η in Ioo (0 : ℝ) 1, g₂ (s, η)) =
        ∫ s in Ioo (0 : ℝ) r, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (r - s) aζ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
      dsimp only [g₂]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (sub_pos.mpr hs.2) h)]
    rw [heq_in]; ring
  have hway2 : (∫ q, Ψ q ∂(μP.prod μP)) =
      ∫ s in Ioo (0 : ℝ) t, ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-lam * (t - s))) * dirichletHeatKernel (t - s) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * F s η := by
    rw [integral_prod_symm Ψ hΨ_int, integral_prod _ hΨ_int.integral_prod_right]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
    let aη : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one η
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hslice_int : Integrable (fun p₁ : ℝ × ℝ ↦ Ψ (p₁, (s, η))) μP := by
      refine ⟨(hΨ_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
      let Bs : ℝ × ℝ → ENNReal := fun p₁ ↦ ENNReal.ofReal (lam * M *
        (if s < p₁.1 then
          (if 0 < t - p₁.1 then
            dirichletHeatKernel (t - p₁.1) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2)
          else 0) *
          (if 0 < p₁.1 - s then
            dirichletHeatKernel (p₁.1 - s) (Set.projIcc (0 : ℝ) 1 zero_le_one p₁.2) aη
          else 0)
        else 0))
      have hBs_m : Measurable Bs := ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
          ((measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_fst).prodMk
            ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
              (h := zero_le_one))).measurable.comp measurable_snd))).mul
          (measurable_dirichletHeatKernel_pos.comp ((measurable_fst.sub measurable_const).prodMk
            (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
              measurable_snd).prodMk measurable_const)))) measurable_const))
      have hle_Bs : ∀ᵐ p₁ ∂μP, (‖Ψ (p₁, (s, η))‖₊ : ENNReal) ≤ Bs p₁ := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ioo)] with p₁ hr
        change ‖Ψ (p₁, (s, η))‖ₑ ≤ Bs p₁
        rw [Real.eNorm_eq_ofReal_abs]; dsimp [Ψ, Bs]
        by_cases hsr : s < p₁.1
        · refine ENNReal.ofReal_le_ofReal ?_
          have htr : 0 < t - p₁.1 := sub_pos.mpr hr.2
          have hrs : 0 < p₁.1 - s := sub_pos.mpr hsr
          simp only [hsr, htr, hrs, ↓reduceIte]
          have hw_le : |w p₁.1| ≤ lam := by
            rw [abs_of_pos (mul_pos hlam (Real.exp_pos _))]
            exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hr.2]))
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg htr ξ _),
            abs_of_nonneg (dirichletHeatKernel_nonneg hrs _ _)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le
            (dirichletHeatKernel_nonneg htr ξ _)) (dirichletHeatKernel_nonneg hrs _ _))
            (hF_bd s hs η hη) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hlam.le (dirichletHeatKernel_nonneg htr ξ _))
              (dirichletHeatKernel_nonneg hrs _ _))).trans_eq (by ring)
        · simp [hsr]
      have hlint_Bs : ∫⁻ p₁, Bs p₁ ∂μP ≤
          ENNReal.ofReal (lam * M * dirichletHeatKernel (t - s) ξ aη) * μt univ := by
        rw [lintegral_prod Bs hBs_m.aemeasurable]
        refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)).trans
          (by rw [lintegral_const])
        by_cases hsr : s < r
        · have htr : 0 < t - r := sub_pos.mpr hr.2
          have hrs : 0 < r - s := sub_pos.mpr hsr
          have hker_int : Integrable (fun ζ : ℝ ↦ lam * M *
              (dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
                dirichletHeatKernel (r - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) aη)) μ1 :=
            (integrableOn_projIcc_continuous (φ := fun y ↦
              dirichletHeatKernel (t - r) ξ y * dirichletHeatKernel (r - s) y aη)
              (((continuous_dirichletHeatKernel_of_pos htr).comp
                (continuous_const.prodMk continuous_id)).mul
                ((continuous_dirichletHeatKernel_of_pos hrs).comp
                  (continuous_id.prodMk continuous_const)))).const_mul (lam * M)
          have hnn : 0 ≤ᵐ[μ1] fun ζ : ℝ ↦ lam * M *
              (dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
                dirichletHeatKernel (r - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) aη) :=
            Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg hlam.le hM)
              (mul_nonneg (dirichletHeatKernel_nonneg htr ξ _) (dirichletHeatKernel_nonneg hrs _ _))
          have heq : (fun ζ : ℝ ↦ Bs (r, ζ)) = fun ζ ↦ ENNReal.ofReal (lam * M *
              (dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
                dirichletHeatKernel (r - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) aη)) := by
            ext ζ; dsimp [Bs]; simp [hsr, hr.2, hrs]
          rw [heq, ← ofReal_integral_eq_lintegral_ofReal hker_int hnn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_dirichletHeatKernel_mul_add htr hrs ξ aη,
            show (t - r) + (r - s) = t - s by ring]
        · simp [Bs, hsr]
      exact lt_of_le_of_lt ((lintegral_mono_ae hle_Bs).trans hlint_Bs)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μt univ))
    rw [integral_prod _ hslice_int]
    have hcongr_r : (∫ r in Ioo (0 : ℝ) t, ∫ ζ in Ioo (0 : ℝ) 1, Ψ ((r, ζ), (s, η))) =
        ∫ r in Ioo (0 : ℝ) t,
          (Ioo s t).indicator (fun r ↦ w r * (dirichletHeatKernel (t - s) ξ aη * F s η)) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hsr : s < r
      · have htr : 0 < t - r := sub_pos.mpr hr.2
        have hrs : 0 < r - s := sub_pos.mpr hsr
        rw [Set.indicator_of_mem (⟨hsr, hr.2⟩ : r ∈ Ioo s t)]
        have heq_ζ : (fun ζ : ℝ ↦ Ψ ((r, ζ), (s, η))) = fun ζ ↦ (w r * F s η) *
            (dirichletHeatKernel (t - r) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
              dirichletHeatKernel (r - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) aη) := by
          ext ζ; dsimp [Ψ]; simp [hsr, htr, hrs, aη]; ring
        rw [heq_ζ, integral_const_mul, integral_dirichletHeatKernel_mul_add htr hrs ξ aη,
          show (t - r) + (r - s) = t - s by ring]
        ring
      · rw [Set.indicator_of_notMem (fun (h : r ∈ Ioo s t) ↦ hsr h.1)]; simp [Ψ, hsr]
    rw [hcongr_r, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_left hs.1.le),
      integral_mul_const, integral_lam_exp_Ioo_eq hs.2.le]
    ring
  exact hway1.symm.trans hway2

end DirichletDuhamelHelpers

section Witness

private theorem witness_dirichletDuhamelFubini_l2 :
    ∃ (x₀ : RDStateSpace 1) (ξ : unitInterval), x₀ ≠ 0 ∧
      0 < ∫ s in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1,
        (1 - Real.exp (-((1 : ℝ) - s))) * dirichletHeatKernel (1 - s) ξ
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * 1 := by
  let x₀ : RDStateSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦
    ⟨dirichletSineMode 0, continuous_dirichletSineMode 0⟩
  let ξ₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  have hmode0 : dirichletSineMode 0 ξ₀ = Real.sqrt 2 := by
    rw [dirichletSineMode_apply,
      show ((↑(0 : ℕ) : ℝ) + 1) * Real.pi * (ξ₀ : ℝ) = Real.pi / 2 by simp [ξ₀]; ring,
      Real.sin_pi_div_two, mul_one]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : RDStateSpace 1 ↦ (z.ofLp 0) ξ₀) h
    have hlhs : x₀.ofLp 0 ξ₀ = Real.sqrt 2 := by simpa [x₀] using hmode0
    have hrhs : (0 : RDStateSpace 1).ofLp 0 ξ₀ = 0 := rfl
    rw [hlhs, hrhs] at h0; exact (Real.sqrt_pos.mpr zero_lt_two).ne' h0
  refine ⟨x₀, ξ₀, hx₀, ?_⟩
  let μ1 := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by simp⟩
  let g_pos : ℝ → ℝ := fun s ↦ ∫ η in Ioo (0 : ℝ) 1,
    (1 - Real.exp (-((1 : ℝ) - s))) * (if 0 < 1 - s then
      dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) else 0) * 1
  let g : ℝ → ℝ := fun s ↦ ∫ η in Ioo (0 : ℝ) 1,
    (1 - Real.exp (-((1 : ℝ) - s))) * dirichletHeatKernel (1 - s) ξ₀
      (Set.projIcc (0 : ℝ) 1 zero_le_one η) * 1
  have hg_pos_sm : StronglyMeasurable g_pos := by
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ (1 - Real.exp (-((1 : ℝ) - p.1))) *
        (if 0 < 1 - p.1 then
          dirichletHeatKernel (1 - p.1) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
        else 0) * 1) :=
      (((by fun_prop : Measurable fun s : ℝ ↦ 1 - Real.exp (-((1 : ℝ) - s))).comp
        measurable_fst).mul
        (measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_fst).prodMk
          ((continuous_const.prodMk (continuous_projIcc (a := (0 : ℝ)) (b := 1)
            (h := zero_le_one))).measurable.comp measurable_snd)))).mul measurable_const
    exact hm_prod.stronglyMeasurable.integral_prod_right' (ν := μ1)
  have hg_eq : ∀ s ∈ Ioo (0 : ℝ) 1, g s = g_pos s := fun s hs ↦ by
    have hts : 0 < 1 - s := sub_pos.mpr hs.2
    refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by simp [hts]
  have hg_bd : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s ∧ g s ≤ 1 := fun s hs ↦ by
    have hts : 0 < 1 - s := sub_pos.mpr hs.2
    have hker_int : IntegrableOn (fun η : ℝ ↦
        dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η))
        (Ioo (0 : ℝ) 1) volume :=
      integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel (1 - s) ξ₀ y)
        ((continuous_dirichletHeatKernel_of_pos hts).comp (continuous_const.prodMk continuous_id))
    have hw0 : 0 ≤ 1 - Real.exp (-((1 : ℝ) - s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hw1 : 1 - Real.exp (-((1 : ℝ) - s)) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    have hg_rw : g s = (1 - Real.exp (-((1 : ℝ) - s))) * ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
      dsimp only [g]; simp_rw [mul_one]; exact integral_const_mul _ _
    rw [hg_rw]
    have hI0 : 0 ≤ ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) :=
      setIntegral_nonneg measurableSet_Ioo fun η _ ↦ dirichletHeatKernel_nonneg hts ξ₀ _
    exact ⟨mul_nonneg hw0 hI0,
      (mul_le_of_le_one_left hI0 hw1).trans (integral_dirichletHeatKernel_le_one hts ξ₀)⟩
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      (hg_pos_sm.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        (hg_eq s hs).symm))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd s hs).1]
        exact (hg_bd s hs).2)
  let c : ℝ := (1 - Real.exp (-(1 / 2 : ℝ))) * Real.exp (-dirichletEigenvalue 0 * 1)
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    (Real.exp_pos _)
  have hg_lb : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), c ≤ g s := fun s hs ↦ by
    have hts : 0 < 1 - s := by linarith [hs.2]
    have hker_int : IntegrableOn (fun η : ℝ ↦
        dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η))
        (Ioo (0 : ℝ) 1) volume :=
      integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel (1 - s) ξ₀ y)
        ((continuous_dirichletHeatKernel_of_pos hts).comp (continuous_const.prodMk continuous_id))
    have hmode_int : IntegrableOn (fun η : ℝ ↦
        dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          dirichletSineMode 0 (Set.projIcc (0 : ℝ) 1 zero_le_one η))
        (Ioo (0 : ℝ) 1) volume :=
      integrableOn_projIcc_continuous (φ := fun y ↦
          dirichletHeatKernel (1 - s) ξ₀ y * dirichletSineMode 0 y)
        (((continuous_dirichletHeatKernel_of_pos hts).comp
          (continuous_const.prodMk continuous_id)).mul (continuous_dirichletSineMode 0))
    have heig : Real.exp (-dirichletEigenvalue 0 * (1 - s)) * Real.sqrt 2 =
        ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (1 - s) ξ₀
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            dirichletSineMode 0 (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
      rw [← hmode0, ← integral_dirichletSineMode_mul_heatKernel 0 hts ξ₀]
      exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by
        rw [mul_comm, dirichletHeatKernel_symm]
    have hle_sqrt : Real.exp (-dirichletEigenvalue 0 * (1 - s)) * Real.sqrt 2 ≤
        (∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (1 - s) ξ₀
          (Set.projIcc (0 : ℝ) 1 zero_le_one η)) * Real.sqrt 2 := by
      rw [heig, ← integral_mul_const]
      refine integral_mono hmode_int (hker_int.mul_const (Real.sqrt 2)) fun η ↦ ?_
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_dirichletSineMode_le 0 _))
        (dirichletHeatKernel_nonneg hts ξ₀ _)
    have hker_lb : Real.exp (-dirichletEigenvalue 0 * 1) ≤
        ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (1 - s) ξ₀
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
      refine le_trans ?_ (le_of_mul_le_mul_right hle_sqrt (by positivity))
      rw [Real.exp_le_exp]
      have heig0 : 0 ≤ dirichletEigenvalue 0 := by rw [dirichletEigenvalue_apply]; positivity
      exact mul_le_mul_of_nonpos_left (by linarith [hs.1]) (neg_nonpos.mpr heig0)
    have hw_lb : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 - Real.exp (-((1 : ℝ) - s)) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hs.2])) 1
    have hg_rw : g s = (1 - Real.exp (-((1 : ℝ) - s))) * ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (1 - s) ξ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
      dsimp only [g]; simp_rw [mul_one]; exact integral_const_mul _ _
    rw [hg_rw]
    exact mul_le_mul hw_lb hker_lb (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  let low : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 2)).indicator fun _ ↦ c
  have hlow_int : IntegrableOn low (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := c)).indicator measurableSet_Ioo
  have hlow_le : ∀ s ∈ Ioo (0 : ℝ) 1, low s ≤ g s := fun s hs ↦ by
    dsimp only [low]
    by_cases hs' : s ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hs']; exact hg_lb s hs'
    · rw [Set.indicator_of_notMem hs']; exact (hg_bd s hs).1
  have hlow_pos : 0 < ∫ s in Ioo (0 : ℝ) 1, low s := by
    dsimp [low]
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_right (by norm_num)),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num; positivity
  exact hlow_pos.trans_le (setIntegral_mono_on hlow_int hg_int measurableSet_Ioo hlow_le)

end Witness

end PaperLib.ProbabilityTheory

end
