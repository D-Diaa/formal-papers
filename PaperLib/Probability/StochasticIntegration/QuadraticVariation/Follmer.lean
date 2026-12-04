module

public import PaperLib.Probability.StochasticIntegration.QuadraticVariation.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.Moments.SampleMean

/-!
# Föllmer's Pathwise $C^2$ Itô Formula and Quadratic-Variation Witnesses

Föllmer's deterministic pathwise $C^2$ Itô formula and domain-authentic `[Nontrivial]` witnesses
for Brownian quadratic covariation and pathwise Itô calculus:

1. **Föllmer's deterministic pathwise $C^2$ Itô formula
   (`ProbabilityTheory.tendsto_sum_deriv_mul_sub_of_quadraticVariation`)**: pathwise convergence of
   left-endpoint Riemann–Itô sums `∑ i, f'(x(π_k(i))) (x(π_k(i + 1)) - x(π_k(i)))` to
   `f(x(b)) - f(x(a)) - (1 / 2) ∫_{[a, b]} f''(x(s)) dν(s)` for every `f : ℝ → ℝ` with
   `ContDiff ℝ 2 f` whenever `x` has discrete quadratic-variation measure `ν` along `(π_k)`, with
   specializations to `BoundedContinuousFunction ℝ≥0 ℝ`, `ContinuousOn · (Set.Icc a b)`, restricted
   Lebesgue measure, and bounded-variation trajectories (`ν = 0`).
2. **Domain-authentic `[Nontrivial]` witnesses**: two independent standard Brownian motions on the
   product Wiener path space `(ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))` separating
   unit diagonal quadratic variation (`1 ≠ 0`) from orthogonal cross-variation (`0`), together with
   an explicit continuous trajectory on `[0, 1]` satisfying Föllmer's hypothesis with nonzero
   Lebesgue correction (`(1 / 2) * 1 = 1 / 2 ≠ 0` for `f(y) = y ^ 2 / 2`).

## Main declarations

* `ProbabilityTheory.integrableOn_deriv_deriv_of_continuousOn`,
  `ProbabilityTheory.tendsto_sum_deriv_mul_sub_of_quadraticVariation`,
  `ProbabilityTheory.tendsto_sum_deriv_mul_sub_of_quadraticVariation_bcf`,
  `ProbabilityTheory.tendsto_sum_deriv_mul_sub_of_quadraticVariation_continuousOn`,
  `ProbabilityTheory.tendsto_sum_deriv_mul_sub_of_quadraticVariation_lebesgue`,
  `ProbabilityTheory.tendsto_weighted_sum_sq_sub_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.tendsto_sum_deriv_mul_sub_of_continuousOn_boundedVariationOn`.
* `ProbabilityTheory.exists_independent_brownian_quadraticCovariation_witness`,
  `ProbabilityTheory.exists_follmer_pathwise_ito_witness`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### 1. Föllmer's deterministic pathwise $C^2$ Itô formula -/

section FollmerPathwiseIto

private lemma setIntegral_comap_volume_restrict_Icc {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ≥0 → ℝ) :
    ∫ s in Set.Icc a b, g s ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc a b) =
      ∫ s in (a : ℝ)..(b : ℝ), g s.toNNReal := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (a : ℝ) (b : ℝ) = Set.Icc a b := rfl
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ)
      ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc a b)) =
      volume.restrict (Set.Icc (a : ℝ) (b : ℝ)) := by
    rw [← hpre, ← hemb.comap_restrict, hemb.map_comap,
      Measure.restrict_restrict hemb.measurableSet_range, Set.inter_eq_right.mpr]
    intro r hr; rw [NNReal.range_coe]; exact a.coe_nonneg.trans hr.1
  have hint := hemb.integral_map
    (μ := (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc a b))
    (fun r : ℝ ↦ g r.toNNReal)
  rw [hmap] at hint
  simp only [Real.toNNReal_coe] at hint
  rw [← hint, intervalIntegral.integral_of_le (by exact_mod_cast hab), integral_Icc_eq_integral_Ioc]

/-- For any `f : ℝ → ℝ` with `ContDiff ℝ 2 f`, any path `x : ℝ≥0 → ℝ` continuous on `Set.Icc a b`,
and any finite Borel measure `ν` on `ℝ≥0` (or more generally any measure locally finite on compact
intervals), `s ↦ deriv (deriv f) (x s)` is `ν`-integrable on `Set.Icc a b`, ensuring that the
Föllmer–Itô correction integral is genuine rather than a totalized default. -/
theorem integrableOn_deriv_deriv_of_continuousOn
    {a b : ℝ≥0} {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Set.Icc a b))
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    IntegrableOn (fun s ↦ deriv (deriv f) (x s)) (Set.Icc a b) ν := by
  have hf'' : Continuous (deriv (deriv f)) := by
    have hi := hf.continuous_iteratedDeriv 2 le_rfl
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hi
  exact (hf''.comp_continuousOn hx).integrableOn_compact isCompact_Icc

/-- **Föllmer's deterministic pathwise $C^2$ Itô formula.**
Let `x : ℝ≥0 → ℝ` be continuous on `Set.Icc a b` (`a ≤ b`), `ν` a Borel measure on `ℝ≥0` (not
even requiring global finiteness when `hν` holds), and `π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0` a
sequence of monotone grids on `[a, b]` with mesh `δ k → 0`. If the discrete weighted quadratic
variations of `x` converge to `∫ s in Set.Icc a b, h s ∂ν` for every bounded continuous test
function `h : ℝ≥0 → ℝ`, then for every `f : ℝ → ℝ` with `ContDiff ℝ 2 f`, the pathwise
left-endpoint Riemann–Itô sums converge to
`f (x b) - f (x a) - (1 / 2) * ∫ s in Set.Icc a b, deriv (deriv f) (x s) ∂ν`. -/
theorem tendsto_sum_deriv_mul_sub_of_quadraticVariation
    {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Set.Icc a b))
    {ν : Measure ℝ≥0} {N : ℕ → ℕ} {π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hπ_mono : ∀ k, Monotone (π k)) (hπ_zero : ∀ k, π k 0 = a)
    (hπ_last : ∀ k, π k (Fin.last (N k)) = b)
    {δ : ℕ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (π k i.succ : ℝ) - π k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hν : ∀ h : ℝ≥0 → ℝ, Continuous h → BddAbove (Set.range fun s ↦ |h s|) →
      Tendsto (fun k ↦ ∑ i : Fin (N k),
        h (π k i.castSucc) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2)
        atTop (𝓝 (∫ s in Set.Icc a b, h s ∂ν)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun k ↦ ∑ i : Fin (N k),
        deriv f (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc)))
      atTop
      (𝓝 (f (x b) - f (x a) - (1 / 2 : ℝ) * ∫ s in Set.Icc a b, deriv (deriv f) (x s) ∂ν)) := by
  have hπ_mem (k : ℕ) (j : Fin (N k + 1)) : π k j ∈ Set.Icc a b :=
    ⟨hπ_zero k ▸ hπ_mono k (Fin.zero_le j), hπ_last k ▸ hπ_mono k (Fin.le_last j)⟩
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx).isBounded.subset_closedBall 0
  have hx_mem_R {s : ℝ≥0} (hs : s ∈ Set.Icc a b) : x s ∈ Set.Icc (-|R|) |R| := by
    have h := hR (Set.mem_image_of_mem x hs)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    exact abs_le.mp (h.trans (le_abs_self R))
  let Q : ℕ → ℝ := fun k ↦ ∑ i : Fin (N k), (x (π k i.succ) - x (π k i.castSucc)) ^ 2
  have hQ_lim : Tendsto Q atTop (𝓝 (∫ _ in Set.Icc a b, (1 : ℝ) ∂ν)) := by
    simpa [Q] using hν (fun _ ↦ 1) continuous_const ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩
  let g : ℝ≥0 → ℝ := fun s ↦ deriv (deriv f) (x (Set.projIcc a b hab s))
  have hf'' : Continuous (deriv (deriv f)) := by
    have hi := hf.continuous_iteratedDeriv 2 le_rfl
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hi
  have hg_cont : Continuous g := hf''.comp
    (hx.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a b hab s).2)
  have hg_bdd : BddAbove (Set.range fun s ↦ |g s|) := by
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := -|R|) (b := |R|).image (hf''.abs.comp continuous_id)).bddAbove
    exact ⟨M, by rintro _ ⟨s, rfl⟩; exact hM ⟨_, hx_mem_R (Set.projIcc a b hab s).2, rfl⟩⟩
  have hg_eq {s : ℝ≥0} (hs : s ∈ Set.Icc a b) : g s = deriv (deriv f) (x s) := by
    dsimp [g]; rw [Set.coe_projIcc, min_eq_right hs.2, max_eq_right hs.1]
  let S₂ : ℕ → ℝ := fun k ↦
    ∑ i : Fin (N k),
      deriv (deriv f) (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2
  have hS₂_lim : Tendsto S₂ atTop (𝓝 (∫ s in Set.Icc a b, deriv (deriv f) (x s) ∂ν)) := by
    have hlim := hν g hg_cont hg_bdd
    rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hg_eq hs] at hlim
    exact hlim.congr fun k ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq (hπ_mem k i.castSucc)]
  let Rem : ℕ → ℝ := fun k ↦ ∑ i : Fin (N k),
    (f (x (π k i.succ)) - taylorWithinEval f 2 Set.univ (x (π k i.castSucc)) (x (π k i.succ)))
  have hRem_lim : Tendsto Rem atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M_Q, hM_Q⟩ := hQ_lim.isBoundedUnder_le
    let C := max M_Q 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M_Q 1)
    obtain ⟨η, hη, hTaylor⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le
      (a := -|R|) (b := |R|) (fun _ _ ↦ hf.contDiffAt) (div_pos hε (mul_pos two_pos hC_pos))
    obtain ⟨γ, hγ, hux_γ⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hx) η hη
    filter_upwards [hM_Q, hδ.eventually (gt_mem_nhds hγ)] with k hk_Q hk_δ
    rw [Real.dist_eq, sub_zero]
    calc |Rem k|
        ≤ ∑ i : Fin (N k), |f (x (π k i.succ)) -
            taylorWithinEval f 2 Set.univ (x (π k i.castSucc)) (x (π k i.succ))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (N k), (ε / (2 * C)) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ hTaylor _ (hx_mem_R (hπ_mem k i.castSucc))
            _ (hx_mem_R (hπ_mem k i.succ)) ?_
          have hle : (π k i.castSucc : ℝ) ≤ π k i.succ := by
            exact_mod_cast hπ_mono k (Fin.castSucc_le_succ i)
          have hdist : dist (π k i.succ) (π k i.castSucc) < γ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
            exact (hmesh k i).trans_lt hk_δ
          simpa [Real.dist_eq] using hux_γ _ (hπ_mem k i.succ) _ (hπ_mem k i.castSucc) hdist
      _ = (ε / (2 * C)) * Q k := by rw [← Finset.mul_sum]
      _ ≤ (ε / (2 * C)) * C := by gcongr; exact hk_Q.trans (le_max_left M_Q 1)
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  have htel (k : ℕ) :
      (∑ i : Fin (N k), deriv f (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc))) =
        (f (x b) - f (x a)) - (1 / 2 : ℝ) * S₂ k - Rem k := by
    have hftel : ∑ i : Fin (N k), (f (x (π k i.succ)) - f (x (π k i.castSucc))) =
        f (x b) - f (x a) := by
      simpa [hπ_zero k, hπ_last k] using Fin.sum_univ_succ_sub_castSucc (fun j ↦ f (x (π k j)))
    rw [← hftel]; dsimp [S₂, Rem]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [TauCeti.taylorWithinEval_univ_two]; ring
  simp_rw [htel]
  simpa using (tendsto_const_nhds.sub (hS₂_lim.const_mul (1 / 2 : ℝ))).sub hRem_lim

/-- Formulation of Föllmer's pathwise $C^2$ Itô formula taking the quadratic-variation hypothesis
on bundled bounded continuous test functions `BoundedContinuousFunction ℝ≥0 ℝ`. -/
theorem tendsto_sum_deriv_mul_sub_of_quadraticVariation_bcf
    {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Set.Icc a b))
    {ν : Measure ℝ≥0} {N : ℕ → ℕ} {π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hπ_mono : ∀ k, Monotone (π k)) (hπ_zero : ∀ k, π k 0 = a)
    (hπ_last : ∀ k, π k (Fin.last (N k)) = b)
    {δ : ℕ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (π k i.succ : ℝ) - π k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hν : ∀ h : ℝ≥0 →ᵇ ℝ,
      Tendsto (fun k ↦ ∑ i : Fin (N k),
        h (π k i.castSucc) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2)
        atTop (𝓝 (∫ s in Set.Icc a b, h s ∂ν)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun k ↦ ∑ i : Fin (N k),
        deriv f (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc)))
      atTop
      (𝓝 (f (x b) - f (x a) - (1 / 2 : ℝ) * ∫ s in Set.Icc a b, deriv (deriv f) (x s) ∂ν)) :=
  tendsto_sum_deriv_mul_sub_of_quadraticVariation hab hx hπ_mono hπ_zero hπ_last hmesh hδ
    (fun h hh ⟨C, hC⟩ ↦ hν (BoundedContinuousFunction.ofNormedAddCommGroup h hh C fun s ↦ by
      rw [Real.norm_eq_abs]; exact hC ⟨s, rfl⟩)) hf

/-- Formulation of Föllmer's pathwise $C^2$ Itô formula taking the quadratic-variation hypothesis
for functions continuous on `Set.Icc a b`. -/
theorem tendsto_sum_deriv_mul_sub_of_quadraticVariation_continuousOn
    {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Set.Icc a b))
    {ν : Measure ℝ≥0} {N : ℕ → ℕ} {π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hπ_mono : ∀ k, Monotone (π k)) (hπ_zero : ∀ k, π k 0 = a)
    (hπ_last : ∀ k, π k (Fin.last (N k)) = b)
    {δ : ℕ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (π k i.succ : ℝ) - π k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hν : ∀ h : ℝ≥0 → ℝ, ContinuousOn h (Set.Icc a b) →
      Tendsto (fun k ↦ ∑ i : Fin (N k),
        h (π k i.castSucc) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2)
        atTop (𝓝 (∫ s in Set.Icc a b, h s ∂ν)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun k ↦ ∑ i : Fin (N k),
        deriv f (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc)))
      atTop
      (𝓝 (f (x b) - f (x a) - (1 / 2 : ℝ) * ∫ s in Set.Icc a b, deriv (deriv f) (x s) ∂ν)) :=
  tendsto_sum_deriv_mul_sub_of_quadraticVariation hab hx hπ_mono hπ_zero hπ_last hmesh hδ
    (fun h hh _ ↦ hν h hh.continuousOn) hf

/-- **Lebesgue specialization of Föllmer's pathwise $C^2$ Itô formula.**
When the quadratic-variation measure is restricted Lebesgue measure
`(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc a b)`, the second-order Itô correction
equals `(1 / 2) * ∫ s in (a : ℝ)..(b : ℝ), deriv (deriv f) (x s.toNNReal)`. -/
theorem tendsto_sum_deriv_mul_sub_of_quadraticVariation_lebesgue
    {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ≥0 → ℝ} (hx : ContinuousOn x (Set.Icc a b))
    {N : ℕ → ℕ} {π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hπ_mono : ∀ k, Monotone (π k)) (hπ_zero : ∀ k, π k 0 = a)
    (hπ_last : ∀ k, π k (Fin.last (N k)) = b)
    {δ : ℕ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (π k i.succ : ℝ) - π k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hν : ∀ h : ℝ≥0 → ℝ, Continuous h → BddAbove (Set.range fun s ↦ |h s|) →
      Tendsto (fun k ↦ ∑ i : Fin (N k),
        h (π k i.castSucc) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2)
        atTop (𝓝 (∫ s in Set.Icc a b, h s
          ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc a b))))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun k ↦ ∑ i : Fin (N k),
        deriv f (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc)))
      atTop
      (𝓝 (f (x b) - f (x a) -
        (1 / 2 : ℝ) * ∫ s in (a : ℝ)..(b : ℝ), deriv (deriv f) (x s.toNNReal))) := by
  have hlim := tendsto_sum_deriv_mul_sub_of_quadraticVariation hab hx hπ_mono hπ_zero hπ_last
    hmesh hδ hν hf
  rwa [setIntegral_comap_volume_restrict_Icc hab (fun s ↦ deriv (deriv f) (x s))] at hlim

/-- For a continuous bounded-variation path `x` on `Set.Icc a b`, every bounded test function `h`
on `Set.Icc a b` has vanishing weighted discrete quadratic variation (`ν = 0`). -/
theorem tendsto_weighted_sum_sq_sub_of_continuousOn_boundedVariationOn
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {x h : ℝ≥0 → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc a b)) (hx_bv : BoundedVariationOn x (Set.Icc a b))
    {M : ℝ} (hh : ∀ s ∈ Set.Icc a b, |h s| ≤ M)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
      h (grid k i.castSucc) * (x (grid k i.succ) - x (grid k i.castSucc)) ^ 2) l (𝓝 0) := by
  have hqv := tendsto_sum_sq_sub_of_continuousOn_boundedVariationOn hx_cont hx_bv ht ha hb hmesh hδ
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hqv.const_mul (max M 0))
  rw [Real.norm_eq_abs, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hmem : grid k i.castSucc ∈ Set.Icc a b :=
    ⟨ha k ▸ ht k (Fin.zero_le _), hb k ▸ ht k (Fin.le_last _)⟩
  rw [abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right ((hh _ hmem).trans (le_max_left M 0)) (sq_nonneg _)

/-- **Classical chain-rule specialization of Föllmer's pathwise formula (`ν = 0`).**
When `x` is continuous and has bounded variation on `Set.Icc a b`, `ν = 0` satisfies Föllmer's
quadratic-variation hypothesis and the left-endpoint Riemann–Stieltjes sums converge to
`f (x b) - f (x a)`. -/
theorem tendsto_sum_deriv_mul_sub_of_continuousOn_boundedVariationOn
    {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ≥0 → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc a b)) (hx_bv : BoundedVariationOn x (Set.Icc a b))
    {N : ℕ → ℕ} {π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hπ_mono : ∀ k, Monotone (π k)) (hπ_zero : ∀ k, π k 0 = a)
    (hπ_last : ∀ k, π k (Fin.last (N k)) = b)
    {δ : ℕ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (π k i.succ : ℝ) - π k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun k ↦ ∑ i : Fin (N k),
        deriv f (x (π k i.castSucc)) * (x (π k i.succ) - x (π k i.castSucc)))
      atTop
      (𝓝 (f (x b) - f (x a))) := by
  have hlim := tendsto_sum_deriv_mul_sub_of_quadraticVariation (ν := 0) hab hx_cont hπ_mono
    hπ_zero hπ_last hmesh hδ (fun h _ ⟨M, hM⟩ ↦ ?_) hf
  · simpa using hlim
  · simpa using tendsto_weighted_sum_sq_sub_of_continuousOn_boundedVariationOn hx_cont hx_bv
      (M := M) (fun s _ ↦ hM ⟨s, rfl⟩) hπ_mono hπ_zero hπ_last hmesh hδ

end FollmerPathwiseIto

/-! ### 2. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

private def dyadicUnitGrid (k : ℕ) (j : Fin (2 ^ k + 1)) : ℝ≥0 :=
  ((j : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)

private lemma dyadicUnitGrid_mono (k : ℕ) : Monotone (dyadicUnitGrid k) := by
  intro i j hij; dsimp [dyadicUnitGrid]; gcongr; exact_mod_cast hij

private lemma dyadicUnitGrid_zero (k : ℕ) : dyadicUnitGrid k 0 = 0 := by
  simp [dyadicUnitGrid]

private lemma dyadicUnitGrid_last (k : ℕ) : dyadicUnitGrid k (Fin.last (2 ^ k)) = 1 := by
  dsimp [dyadicUnitGrid]; simp

private lemma dyadicUnitGrid_step (k : ℕ) (i : Fin (2 ^ k)) :
    (dyadicUnitGrid k i.succ : ℝ) - dyadicUnitGrid k i.castSucc = (2⁻¹ : ℝ) ^ k := by
  dsimp [dyadicUnitGrid]; push_cast
  calc ((i : ℝ) + 1) / (2 : ℝ) ^ k - (i : ℝ) / (2 : ℝ) ^ k
      = ((2 : ℝ) ^ k)⁻¹ := by ring
    _ = (2⁻¹ : ℝ) ^ k := (inv_pow 2 k).symm

private lemma ae_tendsto_zero_of_summable_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, MemLp (Z k) 2 P)
    {c : ℕ → ℝ} (hc_sum : Summable c) (hbound : ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P ≤ c k) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) := by
  have hmeas (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z k ω ^ 2)) P :=
    ((hZ k).integrable_sq.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hlint : ∫⁻ ω, ∑' k, ENNReal.ofReal (Z k ω ^ 2) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top hc_sum.tsum_ofReal_ne_top (tsum_le_tsum fun k ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ k).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint] with ω hω
  have hterm0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hsq0 : Tendsto (fun k ↦ Z k ω ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, sq_nonneg] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hterm0
  have habs0 : Tendsto (fun k ↦ |Z k ω|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs0)

private lemma integral_sq_weighted_dyadic_sub_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (h : ℝ≥0 → ℝ) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, |h s| ≤ M) (k : ℕ) :
    ∫ ω, (∑ i : Fin (2 ^ k),
      h (dyadicUnitGrid k i.castSucc) *
        ((B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 -
          (2⁻¹ : ℝ) ^ k)) ^ 2 ∂P
      ≤ 2 * M ^ 2 * (2⁻¹ : ℝ) ^ k := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let u (i : Fin (2 ^ k)) (ω : Ω) : ℝ :=
    h (dyadicUnitGrid k i.castSucc) *
      ((B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 - (2⁻¹ : ℝ) ^ k)
  have hu_L2 (i : Fin (2 ^ k)) : MemLp (u i) 2 P :=
    ((hB.memLp_sq_sub _ _).sub (memLp_const _)).const_mul _
  have hind := (hB.hasIndepIncrements (2 ^ k) (dyadicUnitGrid k) (dyadicUnitGrid_mono k)).comp
    (fun (i : Fin (2 ^ k)) (x : ℝ) ↦ h (dyadicUnitGrid k i.castSucc) * (x ^ 2 - (2⁻¹ : ℝ) ^ k))
    (by intro i; fun_prop)
  have hu_mean (i : Fin (2 ^ k)) : ∫ ω, u i ω ∂P = 0 := by
    dsimp [u]
    rw [integral_const_mul, integral_sub ((hB.memLp_sq_sub _ _).integrable one_le_two)
      (integrable_const _),
      hB.integral_sq_sub_of_le (dyadicUnitGrid_mono k (Fin.castSucc_le_succ i)),
      dyadicUnitGrid_step, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hb := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (s := Finset.univ)
    (fun i _ ↦ hu_L2 i) (fun i _ ↦ hu_mean i) (fun i _ j _ hij ↦ hind.indepFun hij)
  simp only [Real.norm_eq_abs, sq_abs] at hb
  change ∫ ω, (∑ i : Fin (2 ^ k), u i ω) ^ 2 ∂P ≤ _
  rw [hb]
  calc ∑ i : Fin (2 ^ k), ∫ ω, (u i ω) ^ 2 ∂P
      ≤ ∑ _i : Fin (2 ^ k), M ^ 2 * (2 * ((2⁻¹ : ℝ) ^ k) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsq_eq : (fun ω ↦ (u i ω) ^ 2) =
            fun ω ↦ h (dyadicUnitGrid k i.castSucc) ^ 2 *
              ((B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 -
                (2⁻¹ : ℝ) ^ k) ^ 2 := by ext ω; dsimp [u]; ring
        rw [hsq_eq, integral_const_mul]
        have hle := dyadicUnitGrid_mono k (Fin.castSucc_le_succ i)
        have hL := hB.memLp_sq_sub (dyadicUnitGrid k i.succ) (dyadicUnitGrid k i.castSucc)
        have hm := hB.integral_sq_sub_of_le hle
        rw [dyadicUnitGrid_step] at hm
        have hvar : ∫ ω, ((B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 -
            (2⁻¹ : ℝ) ^ k) ^ 2 ∂P = 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 := by
          rw [← hm, ← variance_eq_integral hL.aemeasurable, variance_eq_sub hL]
          simp only [Pi.pow_def, ← pow_mul, Nat.reduceMul]
          rw [hB.integral_pow_four_sub_of_le hle, hm, dyadicUnitGrid_step]; ring
        rw [hvar]
        have hmem_Icc : dyadicUnitGrid k i.castSucc ∈ Set.Icc (0 : ℝ≥0) 1 :=
          ⟨dyadicUnitGrid_zero k ▸ dyadicUnitGrid_mono k (Fin.zero_le _),
            dyadicUnitGrid_last k ▸ dyadicUnitGrid_mono k (Fin.le_last _)⟩
        have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nonneg] using hM _ hmem_Icc)) (by positivity)
    _ = 2 * M ^ 2 * (2⁻¹ : ℝ) ^ k := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
        have h2 : (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        calc (2 : ℝ) ^ k * (M ^ 2 * (2 * ((2⁻¹ : ℝ) ^ k) ^ 2))
            = 2 * M ^ 2 * ((2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) * (2⁻¹ : ℝ) ^ k := by ring
          _ = 2 * M ^ 2 * (2⁻¹ : ℝ) ^ k := by rw [h2, mul_one]

private lemma tendsto_dyadic_riemann_sum
    {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ≥0) 1)) :
    Tendsto (fun k ↦ ∑ i : Fin (2 ^ k), g (dyadicUnitGrid k i.castSucc) * (2⁻¹ : ℝ) ^ k)
      atTop (𝓝 (∫ s in Set.Icc (0 : ℝ≥0) 1, g s
        ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc 0 1))) := by
  rw [setIntegral_comap_volume_restrict_Icc zero_le_one g]
  simp only [NNReal.coe_zero, NNReal.coe_one]
  have hg_real : ContinuousOn (fun s : ℝ ↦ g s.toNNReal) (Set.Icc 0 1) :=
    hg.comp continuous_real_toNNReal.continuousOn fun s hs ↦
      ⟨by simp, Real.toNNReal_le_one.mpr hs.2⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hug_δ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_real) (ε / 2) (half_pos hε)
  have hpow0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  filter_upwards [hpow0.eventually (gt_mem_nhds hδ)] with k hk
  have h_int (a b : ℝ) (hab : 0 ≤ a) (hba : a ≤ b) (hb1 : b ≤ 1) :
      IntervalIntegrable (fun s : ℝ ↦ g s.toNNReal) volume a b :=
    (hg_real.mono (Set.uIcc_of_le hba ▸ Set.Icc_subset_Icc hab hb1)).intervalIntegrable
  let f_node (j : ℕ) : ℝ := (j : ℝ) * (2⁻¹ : ℝ) ^ k
  have hsplit : ∀ m ≤ 2 ^ k, ∫ s in (0 : ℝ)..(f_node m), g s.toNNReal =
      ∑ j ∈ Finset.range m, ∫ s in (f_node j)..(f_node (j + 1)), g s.toNNReal := by
    intro m hm
    induction m with
    | zero => simp [f_node]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have hm1 : f_node (m + 1) ≤ 1 := by
        dsimp [f_node]
        have hle_m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hm
        calc ((m + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ k ≤ (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k := by gcongr
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have hm0 : f_node m ≤ f_node (m + 1) := by dsimp [f_node]; gcongr; exact Nat.le_succ m
      exact (intervalIntegral.integral_add_adjacent_intervals
        (h_int 0 (f_node m) le_rfl (by dsimp [f_node]; positivity) (hm0.trans hm1))
        (h_int (f_node m) (f_node (m + 1)) (by dsimp [f_node]; positivity) hm0 hm1)).symm
  have hpart : ∫ s in (0 : ℝ)..1, g s.toNNReal =
      ∑ i : Fin (2 ^ k), ∫ s in (dyadicUnitGrid k i.castSucc : ℝ)..(dyadicUnitGrid k i.succ : ℝ),
        g s.toNNReal := by
    have h1 : f_node (2 ^ k) = 1 := by
      dsimp [f_node]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    rw [← h1, hsplit (2 ^ k) le_rfl, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : (dyadicUnitGrid k i.castSucc : ℝ) = f_node i := by
      dsimp [dyadicUnitGrid, f_node]; push_cast; rw [inv_pow, div_eq_mul_inv]
    have hs : (dyadicUnitGrid k i.succ : ℝ) = f_node (i + 1) := by
      dsimp [dyadicUnitGrid, f_node]; push_cast; rw [inv_pow, div_eq_mul_inv]
    rw [hc, hs]
  rw [Real.dist_eq, hpart]
  have hconst (i : Fin (2 ^ k)) :
      g (dyadicUnitGrid k i.castSucc) * (2⁻¹ : ℝ) ^ k =
        ∫ _s in (dyadicUnitGrid k i.castSucc : ℝ)..(dyadicUnitGrid k i.succ : ℝ),
          g (dyadicUnitGrid k i.castSucc) := by
    rw [intervalIntegral.integral_const, dyadicUnitGrid_step, smul_eq_mul, mul_comm]
  simp_rw [hconst, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (2 ^ k),
          ((∫ _s in (dyadicUnitGrid k i.castSucc : ℝ)..(dyadicUnitGrid k i.succ : ℝ),
              g (dyadicUnitGrid k i.castSucc)) -
            ∫ s in (dyadicUnitGrid k i.castSucc : ℝ)..(dyadicUnitGrid k i.succ : ℝ), g s.toNNReal)|
      ≤ ∑ _i : Fin (2 ^ k), (ε / 2) * (2⁻¹ : ℝ) ^ k := by
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have ha0 : (0 : ℝ) ≤ dyadicUnitGrid k i.castSucc := (dyadicUnitGrid k i.castSucc).coe_nonneg
        have hab : (dyadicUnitGrid k i.castSucc : ℝ) ≤ dyadicUnitGrid k i.succ := by
          exact_mod_cast dyadicUnitGrid_mono k (Fin.castSucc_le_succ i)
        have hb1 : (dyadicUnitGrid k i.succ : ℝ) ≤ 1 := by
          exact_mod_cast (dyadicUnitGrid_last k ▸ dyadicUnitGrid_mono k (Fin.le_last i.succ))
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (h_int _ _ ha0 hab hb1)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ ↦ g (dyadicUnitGrid k i.castSucc) - g s.toNNReal)
          (C := ε / 2) fun s hs ↦ by
            rw [Set.uIoc_of_le hab] at hs
            have hdist : dist (dyadicUnitGrid k i.castSucc : ℝ) s < δ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
              exact (sub_le_sub_right hs.2 _).trans_lt (by rwa [dyadicUnitGrid_step])
            have hlt := hug_δ _ ⟨ha0, hab.trans hb1⟩ _ ⟨ha0.trans hs.1.le, hs.2.trans hb1⟩ hdist
            rw [Real.toNNReal_coe] at hlt
            simpa [Real.dist_eq, Real.norm_eq_abs] using hlt.le
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), dyadicUnitGrid_step] using hle
    _ = ε / 2 := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
        calc (2 : ℝ) ^ k * (ε / 2 * (2⁻¹ : ℝ) ^ k)
            = (ε / 2) * ((2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by ring
          _ = ε / 2 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    _ < ε := half_lt_self hε

private lemma ae_tendsto_weighted_dyadic_single
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (g : C(Set.Icc (0 : ℝ≥0) 1, ℝ)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ∑ i : Fin (2 ^ k),
        g (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
          (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
      atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ≥0) 1, g (Set.projIcc 0 1 zero_le_one s)
        ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc 0 1))) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let h : ℝ≥0 → ℝ := fun s ↦ g (Set.projIcc 0 1 zero_le_one s)
  have hh_cont : Continuous h := g.continuous.comp continuous_projIcc
  let Z (k : ℕ) (ω : Ω) : ℝ := ∑ i : Fin (2 ^ k),
    h (dyadicUnitGrid k i.castSucc) *
      ((B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 - (2⁻¹ : ℝ) ^ k)
  have hZ_L2 (k : ℕ) : MemLp (Z k) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((hB.memLp_sq_sub _ _).sub (memLp_const _)).const_mul _
  have hZ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) :=
    ae_tendsto_zero_of_summable_integral_sq hZ_L2
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 * ‖g‖ ^ 2))
      fun k ↦ integral_sq_weighted_dyadic_sub_mean hB h
        (fun s _ ↦ by simpa [h, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g _) k
  have hriem := tendsto_dyadic_riemann_sum hh_cont.continuousOn
  filter_upwards [hZ_ae] with ω hω
  have hsum := hω.add hriem
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  dsimp [Z, h]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ae_forall_continuousOn_tendsto_weighted_dyadic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ h : ℝ≥0 → ℝ, ContinuousOn h (Set.Icc (0 : ℝ≥0) 1) →
      Tendsto (fun k ↦ ∑ i : Fin (2 ^ k),
        h (dyadicUnitGrid k i.castSucc) *
          (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
      atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ≥0) 1, h s
        ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc 0 1))) := by
  let d := denseSeq C(Set.Icc (0 : ℝ≥0) 1, ℝ)
  have hd_dense : DenseRange d := denseRange_denseSeq C(Set.Icc (0 : ℝ≥0) 1, ℝ)
  let ν : Measure ℝ≥0 := (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc (0 : ℝ≥0) 1)
  have hν_univ : ν.real (Set.Icc (0 : ℝ≥0) 1) = 1 := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
      NNReal.image_coe_Icc, Real.volume_Icc]
    norm_num
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
      NNReal.image_coe_Icc, Real.volume_Icc]
    finiteness⟩
  have hae_d : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun k ↦ ∑ i : Fin (2 ^ k),
        (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
          (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
      atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ≥0) 1, (d m) (Set.projIcc 0 1 zero_le_one s) ∂ν)) :=
    ae_all_iff.mpr fun m ↦ ae_tendsto_weighted_dyadic_single hB (d m)
  have hae_one := ae_tendsto_weighted_dyadic_single hB (ContinuousMap.const _ 1)
  filter_upwards [hae_d, hae_one] with ω hω_d hω_one h hh
  have hQ_lim : Tendsto (fun k ↦ ∑ i : Fin (2 ^ k),
      (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2) atTop (𝓝 1) := by
    change Tendsto (fun k ↦ ∑ i : Fin (2 ^ k),
      (ContinuousMap.const (Set.Icc (0 : ℝ≥0) 1) (1 : ℝ))
        (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
        (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
      atTop (𝓝 (∫ s in Set.Icc (0 : ℝ≥0) 1,
        (ContinuousMap.const (Set.Icc (0 : ℝ≥0) 1) (1 : ℝ))
          (Set.projIcc 0 1 zero_le_one s) ∂ν)) at hω_one
    have hint1 : ∫ s in Set.Icc (0 : ℝ≥0) 1,
        (ContinuousMap.const (Set.Icc (0 : ℝ≥0) 1) (1 : ℝ))
          (Set.projIcc 0 1 zero_le_one s) ∂ν = 1 := by
      simp only [ContinuousMap.const_apply, setIntegral_const, smul_eq_mul, mul_one, hν_univ]
    rw [hint1] at hω_one
    simpa using hω_one
  let h_cm : C(Set.Icc (0 : ℝ≥0) 1, ℝ) :=
    ⟨(Set.Icc (0 : ℝ≥0) 1).domRestrict h, hh.domRestrict⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hd_dense h_cm) (ε / 5) hε5
  rw [dist_eq_norm] at hm
  have hdiff_le (s : ℝ≥0) (hs : s ∈ Set.Icc (0 : ℝ≥0) 1) :
      |h s - (d m) (Set.projIcc 0 1 zero_le_one s)| ≤ ε / 5 := by
    rw [Set.projIcc_of_mem zero_le_one hs]
    simpa [h_cm, Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (h_cm - d m) ⟨s, hs⟩).trans hm.le
  have hint_dm : IntegrableOn (fun s ↦ (d m) (Set.projIcc 0 1 zero_le_one s))
      (Set.Icc 0 1) ν :=
    ((d m).continuous.comp continuous_projIcc).continuousOn.integrableOn_compact isCompact_Icc
  have hint_h : IntegrableOn h (Set.Icc 0 1) ν := hh.integrableOn_compact isCompact_Icc
  have hint_diff : |∫ s in Set.Icc (0 : ℝ≥0) 1, h s ∂ν -
      ∫ s in Set.Icc (0 : ℝ≥0) 1, (d m) (Set.projIcc 0 1 zero_le_one s) ∂ν| ≤ ε / 5 := by
    rw [← integral_sub hint_h hint_dm]
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (f := fun s : ℝ≥0 ↦ h s - (d m) (Set.projIcc 0 1 zero_le_one s))
      (s := Set.Icc (0 : ℝ≥0) 1) (μ := ν) (C := ε / 5) (measure_lt_top ν _) fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hdiff_le s hs
    simpa [Real.norm_eq_abs, hν_univ] using hnorm
  have hQ_lt2 : ∀ᶠ k in atTop,
      ∑ i : Fin (2 ^ k),
        (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 < 2 :=
    hQ_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hQ_lt2, (Metric.tendsto_nhds.mp (hω_d m)) (ε / 5) hε5] with k hkQ hkdm
  rw [Real.dist_eq] at hkdm ⊢
  have hnode_mem (i : Fin (2 ^ k)) : dyadicUnitGrid k i.castSucc ∈ Set.Icc (0 : ℝ≥0) 1 :=
    ⟨dyadicUnitGrid_zero k ▸ dyadicUnitGrid_mono k (Fin.zero_le _),
      dyadicUnitGrid_last k ▸ dyadicUnitGrid_mono k (Fin.le_last _)⟩
  have hsum_diff :
      |∑ i : Fin (2 ^ k), h (dyadicUnitGrid k i.castSucc) *
          (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 -
        ∑ i : Fin (2 ^ k), (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
          (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2|
      ≤ 2 * (ε / 5) := by
    have hrew_sub :
        (∑ i : Fin (2 ^ k), h (dyadicUnitGrid k i.castSucc) *
            (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 -
          ∑ i : Fin (2 ^ k), (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
            (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2) =
        ∑ i : Fin (2 ^ k), (h (dyadicUnitGrid k i.castSucc) -
          (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc))) *
          (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew_sub]
    calc |∑ i : Fin (2 ^ k), (h (dyadicUnitGrid k i.castSucc) -
            (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc))) *
            (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2|
        ≤ ∑ i : Fin (2 ^ k), (ε / 5) *
            (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, abs_sq]
          exact mul_le_mul_of_nonneg_right (hdiff_le _ (hnode_mem i)) (sq_nonneg _)
      _ = (ε / 5) * ∑ i : Fin (2 ^ k),
            (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (ε / 5) := by nlinarith
  linarith [abs_sub_le
    (∑ i : Fin (2 ^ k), h (dyadicUnitGrid k i.castSucc) *
      (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
    (∑ i : Fin (2 ^ k), (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
      (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
    (∫ s in Set.Icc (0 : ℝ≥0) 1, h s ∂ν),
    abs_sub_le
    (∑ i : Fin (2 ^ k), (d m) (Set.projIcc 0 1 zero_le_one (dyadicUnitGrid k i.castSucc)) *
      (B (dyadicUnitGrid k i.succ) ω - B (dyadicUnitGrid k i.castSucc) ω) ^ 2)
    (∫ s in Set.Icc (0 : ℝ≥0) 1, (d m) (Set.projIcc 0 1 zero_le_one s) ∂ν)
    (∫ s in Set.Icc (0 : ℝ≥0) 1, h s ∂ν),
    abs_sub_comm (∫ s in Set.Icc (0 : ℝ≥0) 1, h s ∂ν)
      (∫ s in Set.Icc (0 : ℝ≥0) 1, (d m) (Set.projIcc 0 1 zero_le_one s) ∂ν)]

/-- **Non-vacuity and non-tautology witness for Brownian quadratic covariation.**
There exist a `[Nontrivial]` probability space `(Ω, mΩ, P)` and two independent standard Brownian
motions `B₁, B₂ : ℝ≥0 → Ω → ℝ` such that along the dyadic partitions of `[0, 1]`, the diagonal
covariation `quadraticCovariationSum B₁ B₁` converges in measure to `(1 : ℝ) ≠ 0` whereas the
cross-covariation `quadraticCovariationSum B₁ B₂` converges in measure to `0`. -/
theorem exists_independent_brownian_quadraticCovariation_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (B₁ B₂ : ℝ≥0 → Ω → ℝ)
      (N : ℕ → ℕ) (grid : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0),
      @IsBrownianReal Ω mΩ B₁ P ∧
      @IsBrownianReal Ω mΩ B₂ P ∧
      @IndepFun Ω (ℝ≥0 → ℝ) (ℝ≥0 → ℝ) mΩ _ _
        (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P ∧
      (∀ k, Monotone (grid k) ∧ grid k 0 = 0 ∧ grid k (Fin.last (N k)) = 1) ∧
      @TendstoInMeasure Ω ℕ ℝ _ mΩ P
        (fun k ↦ quadraticCovariationSum B₁ B₁ (grid k)) atTop (fun _ ↦ (1 : ℝ)) ∧
      @TendstoInMeasure Ω ℕ ℝ _ mΩ P
        (fun k ↦ quadraticCovariationSum B₁ B₂ (grid k)) atTop 0 := by
  let Ω := (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))
  let P : Measure Ω := stdWienerInfinitePi.prod stdWienerInfinitePi
  have hNontriv : Nontrivial Ω :=
    ⟨(0, 0), (fun _ ↦ ContinuousMap.const unitInterval 1, 0), fun h ↦ by
      have h0 := congrArg (fun p : Ω ↦ p.1 0 0) h; norm_num at h0⟩
  let B₁ : ℝ≥0 → Ω → ℝ := fun t p ↦ gluedWienerProcess t p.1
  let B₂ : ℝ≥0 → Ω → ℝ := fun t p ↦ gluedWienerProcess t p.2
  have hB₁ : IsBrownianReal B₁ P :=
    { hasLaw := fun I ↦ (isBrownianReal_gluedWienerProcess.hasLaw I).comp
        (measurePreserving_fst (μ := stdWienerInfinitePi) (ν := stdWienerInfinitePi)).hasLaw
      cont := Eventually.of_forall fun p ↦ continuous_gluedWienerProcess p.1 }
  have hB₂ : IsBrownianReal B₂ P :=
    { hasLaw := fun I ↦ (isBrownianReal_gluedWienerProcess.hasLaw I).comp
        (measurePreserving_snd (μ := stdWienerInfinitePi) (ν := stdWienerInfinitePi)).hasLaw
      cont := Eventually.of_forall fun p ↦ continuous_gluedWienerProcess p.2 }
  have hind : IndepFun (fun p t ↦ B₁ t p) (fun p t ↦ B₂ t p) P := by
    have hm : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) t ↦ gluedWienerProcess t ω) :=
      Measurable.of_eval fun t ↦ measurable_gluedWienerProcess t
    exact indepFun_prod hm hm
  have hpow0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmesh (k : ℕ) (i : Fin (2 ^ k)) :
      (dyadicUnitGrid k i.succ : ℝ) - dyadicUnitGrid k i.castSucc ≤ (2⁻¹ : ℝ) ^ k :=
    (dyadicUnitGrid_step k i).le
  have hdiag : TendstoInMeasure P
      (fun k ↦ quadraticCovariationSum B₁ B₁ (dyadicUnitGrid k)) atTop (fun _ ↦ (1 : ℝ)) := by
    simpa only [quadraticCovariationSum_self, NNReal.coe_one, NNReal.coe_zero, sub_zero] using
      hB₁.toIsPreBrownianReal.tendstoInMeasure_quadraticSum dyadicUnitGrid_mono
        dyadicUnitGrid_zero dyadicUnitGrid_last hmesh hpow0
  have horth : TendstoInMeasure P
      (fun k ↦ quadraticCovariationSum B₁ B₂ (dyadicUnitGrid k)) atTop 0 :=
    hB₁.toIsPreBrownianReal.tendstoInMeasure_quadraticCovariationSum hB₂.toIsPreBrownianReal
      hind dyadicUnitGrid_mono (fun k ↦ (dyadicUnitGrid_last k).le) hmesh hpow0
  exact ⟨Ω, hNontriv, inferInstance, P, inferInstance, B₁, B₂, fun k ↦ 2 ^ k, dyadicUnitGrid,
    hB₁, hB₂, hind,
    fun k ↦ ⟨dyadicUnitGrid_mono k, dyadicUnitGrid_zero k, dyadicUnitGrid_last k⟩, hdiag, horth⟩

/-- **Active non-zero witness for Föllmer's deterministic pathwise $C^2$ Itô formula.**
There exists a deterministic continuous trajectory `x : ℝ≥0 → ℝ` with `x 0 = 0` that satisfies
Föllmer's quadratic-variation hypothesis on `[0, 1]` with restricted Lebesgue measure `ν` along the
dyadic partitions (so `ν (Set.Icc 0 1) = 1 ≠ 0`), and for which the left-endpoint Riemann–Itô sums
of `x` converge to `(x 1) ^ 2 / 2 - 1 / 2` (exhibiting the non-zero Itô correction `-1 / 2`). -/
theorem exists_follmer_pathwise_ito_witness :
    ∃ (x : ℝ≥0 → ℝ) (N : ℕ → ℕ) (π : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0) (δ : ℕ → ℝ),
      Continuous x ∧ x 0 = 0 ∧
      (∀ k, Monotone (π k) ∧ π k 0 = 0 ∧ π k (Fin.last (N k)) = 1) ∧
      (∀ k (i : Fin (N k)), (π k i.succ : ℝ) - π k i.castSucc ≤ δ k) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ h : ℝ≥0 → ℝ, ContinuousOn h (Set.Icc (0 : ℝ≥0) 1) →
        Tendsto (fun k ↦ ∑ i : Fin (N k),
          h (π k i.castSucc) * (x (π k i.succ) - x (π k i.castSucc)) ^ 2)
          atTop (𝓝 (∫ s in Set.Icc (0 : ℝ≥0) 1, h s
            ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc 0 1)))) ∧
      Tendsto (fun k ↦ ∑ i : Fin (N k), x (π k i.castSucc) * (x (π k i.succ) - x (π k i.castSucc)))
        atTop (𝓝 ((x 1) ^ 2 / 2 - 1 / 2)) := by
  obtain ⟨ω₀, hω₀⟩ :=
    (ae_forall_continuousOn_tendsto_weighted_dyadic isPreBrownianReal_gluedWienerProcess).exists
  let x : ℝ≥0 → ℝ := fun t ↦ gluedWienerProcess t ω₀
  have hx_cont : Continuous x := continuous_gluedWienerProcess ω₀
  have hx0 : x 0 = 0 := gluedWienerProcess_zero ω₀
  have hpow0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmesh (k : ℕ) (i : Fin (2 ^ k)) :
      (dyadicUnitGrid k i.succ : ℝ) - dyadicUnitGrid k i.castSucc ≤ (2⁻¹ : ℝ) ^ k :=
    (dyadicUnitGrid_step k i).le
  let f : ℝ → ℝ := fun y ↦ y ^ 2 / 2
  have hf_smooth : ContDiff ℝ 2 f := (contDiff_id.pow 2).div_const 2
  have hf' (y : ℝ) : deriv f y = y := by
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) (2 * y / 2) y := by
      simpa using (hasDerivAt_pow 2 y).div_const 2
    dsimp [f]; rw [hd.deriv]; ring
  have hf'' (y : ℝ) : deriv (deriv f) y = 1 := by simp [funext hf']
  have hito := tendsto_sum_deriv_mul_sub_of_quadraticVariation_lebesgue
    zero_le_one hx_cont.continuousOn dyadicUnitGrid_mono dyadicUnitGrid_zero dyadicUnitGrid_last
    hmesh hpow0 (fun h hh _ ↦ hω₀ h hh.continuousOn) hf_smooth
  simp only [hf', hf'', hx0, NNReal.coe_zero, NNReal.coe_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one] at hito
  have hrhs : f (x 1) - f 0 - 1 / 2 = (x 1) ^ 2 / 2 - 1 / 2 := by dsimp [f]; ring
  rw [hrhs] at hito
  exact ⟨x, fun k ↦ 2 ^ k, dyadicUnitGrid, fun k ↦ (2⁻¹ : ℝ) ^ k, hx_cont, hx0,
    fun k ↦ ⟨dyadicUnitGrid_mono k, dyadicUnitGrid_zero k, dyadicUnitGrid_last k⟩,
    hmesh, hpow0, hω₀, hito⟩

end Witnesses

end ProbabilityTheory
