module

public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.EmpiricalProcess.KieferDiscrepancy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Smirnov's Law of the Iterated Logarithm for Empirical Distributions and Risk Processes

This module establishes Smirnov's sharp one-dimensional law of the iterated logarithm (Smirnov 1944;
Chung 1949; Kiefer 1961) for the empirical cumulative distribution function of i.i.d. real random
variables with arbitrary Borel probability law `Q : Measure ℝ` (including discrete and mixed laws
with atoms) on general probability spaces, together with uniform discrepancy bounds over arbitrary
lower sets and order-connected intervals, the binary-marked subdistribution LIL, and the
two-variable risk-set empirical process LIL (Zhou & Yip 1999, Lemma 3.3).

## Main declarations

- `ProbabilityTheory.kolmogorovSmirnovDist_quantile_le_linfStarDiscrepancy`: deterministic quantile
  coupling bound $D_{\mathrm{KS}}(\hat{P}_{q_Q(u)}, Q) \le D_N^*(u) / N$ for $u \in (0, 1)^N$.
- `ProbabilityTheory.ae_eventually_kolmogorovSmirnovDist_infinitePi_le`,
  `ProbabilityTheory.ae_eventually_kolmogorovSmirnovDist_le`: Smirnov's upper law of the iterated
  logarithm for arbitrary Borel probability measures on `ℝ`.
- `ProbabilityTheory.abs_measureReal_isLowerSet_sub_le_kolmogorovSmirnovDist`,
  `ProbabilityTheory.abs_measureReal_ordConnected_sub_le_two_mul_kolmogorovSmirnovDist`: Borel
  measurability and uniform discrepancy bounds over all `IsLowerSet` and `Set.OrdConnected` subsets
  of `ℝ`.
- `ProbabilityTheory.ae_eventually_sup_markedSubdist_sub_le`: uniform LIL for binary-marked
  empirical subdistribution functions via the bounded monotone `arctan` embedding.
- `ProbabilityTheory.ae_eventually_sup_riskProcess_sub_le`: uniform LIL with constant $2$ for the
  two-variable at-risk empirical process $n^{-1} \sum_{k < n} \mathbf{1}_{\{T_k \le y \le Z_k\}}$.
- `ProbabilityTheory.exists_nontrivial_smirnov_lil_witness`,
  `ProbabilityTheory.not_ae_eventually_kolmogorovSmirnovDist_const_bernoulli`: joint non-vacuity
  witness on `uniformCubeSeqMeasure 2` and sharpness counterexample when mutual independence is
  omitted.
-/

public section

noncomputable section

open Filter MeasureTheory NumberTheory.Discrepancy Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Quantile Coupling to Star Discrepancy -/

section QuantileBridge

/-- Deterministic quantile-transform bridge from one-dimensional star discrepancy to
Kolmogorov–Smirnov distance: for any Borel probability measure $Q$ on $\mathbb{R}$, any $N \ge 1$,
and any points $u_0, \dots, u_{N - 1} \in (0, 1)$, pushing the sample through $Q.\mathrm{quantile}$
satisfies $D_{\mathrm{KS}}(\hat{P}_{q_Q(u)}, Q) \le D_N^*(u) / N$. -/
theorem kolmogorovSmirnovDist_quantile_le_linfStarDiscrepancy
    (Q : Measure ℝ) {N : ℕ} [NeZero N]
    {u : Fin N → ℝ} (hu : ∀ k : Fin N, 0 < u k ∧ u k < 1) :
    kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin N ↦ Q.quantile (u k)) :
        Measure ℝ) Q ≤
      NumberTheory.Discrepancy.linfStarDiscrepancy (fun k : Fin N ↦ fun _ : Fin 1 ↦ u k) /
        (N : ℝ) := by
  classical
  let P : Fin N → Fin 1 → ℝ := fun k _ ↦ u k
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  change |empiricalCdfOfFintype (fun k : Fin N ↦ Q.quantile (u k)) t - cdf Q t| ≤
    linfStarDiscrepancy P / (N : ℝ)
  set c : ℝ := cdf Q t
  have hc0 : 0 ≤ c := cdf_nonneg Q t
  have hc1 : c ≤ 1 := cdf_le_one Q t
  have hq_iff : ∀ k : Fin N, Q.quantile (u k) ≤ t ↔ u k ≤ c :=
    fun k ↦ Q.quantile_le_iff (hu k).1 (hu k).2
  have hemp_eq : empiricalCdfOfFintype (fun k : Fin N ↦ Q.quantile (u k)) t =
      (N : ℝ)⁻¹ * ∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0 := by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Set.indicator_apply, hq_iff k]
  rw [hemp_eq]
  rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
  · have hsum : (∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0) = (N : ℝ) := by
      have hall : ∀ k : Fin N, u k ≤ c := fun k ↦ (hu k).2.le.trans_eq hc_eq.symm
      simp [hall]
    rw [hsum, hc_eq, inv_mul_cancel₀ hN_ne, sub_self, abs_zero]
    exact div_nonneg (linfStarDiscrepancy_nonneg P) hN_pos.le
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ c < u k
    let ε₁ : ℝ := min δ ((1 - c) / 2)
    have hε₁_pos : 0 < ε₁ := lt_min hδ (by linarith)
    let ε : ℝ := if hS : S.Nonempty then min ε₁ (S.inf' hS (fun k ↦ u k - c) / 2) else ε₁
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hS
      · refine lt_min hε₁_pos (half_pos ?_)
        exact (Finset.lt_inf'_iff hS).mpr fun k hk ↦ sub_pos.mpr (Finset.mem_filter.mp hk).2
      · exact hε₁_pos
    have hε_le_ε₁ : ε ≤ ε₁ := by
      dsimp only [ε]
      split_ifs with hS
      · exact min_le_left _ _
      · exact le_rfl
    have hε_le_δ : ε ≤ δ := hε_le_ε₁.trans (min_le_left _ _)
    have hcε_le_one : c + ε ≤ 1 := by
      have : ε₁ ≤ (1 - c) / 2 := min_le_right _ _
      linarith
    have hcε_nonneg : 0 ≤ c + ε := by linarith
    let v : Fin 1 → ℝ := fun _ ↦ c + ε
    have hv_mem : v ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ hcε_nonneg, fun _ ↦ hcε_le_one⟩
    have hmem_box : ∀ k : Fin N, P k ∈ axisBox 0 v ↔ u k ≤ c := by
      intro k
      simp only [P, v, mem_axisBox, Set.mem_Ico, Pi.zero_apply, Unique.forall_iff]
      refine ⟨fun hk ↦ ?_, fun hk ↦ ⟨(hu k).1.le, by linarith⟩⟩
      by_contra hnot
      have hgt : c < u k := lt_of_not_ge hnot
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
      have hS_ne : S.Nonempty := ⟨k, hkS⟩
      have hinf_le : S.inf' hS_ne (fun j ↦ u j - c) ≤ u k - c :=
        Finset.inf'_le (fun j ↦ u j - c) hkS
      have hε_le_inf : ε ≤ S.inf' hS_ne (fun j ↦ u j - c) / 2 := by
        dsimp only [ε]
        rw [dite_eq_left hS_ne]
        exact min_le_right _ _
      linarith [hk.2]
    have hpc : (pointCount P (axisBox 0 v) : ℝ) =
        ∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0 := by
      rw [cast_pointCount_eq_sum_indicator]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : u k ≤ c
      · have hm : P k ∈ axisBox 0 v := (hmem_box k).mpr hk
        simp [hk, hm]
      · have hm : P k ∉ axisBox 0 v := fun h ↦ hk ((hmem_box k).mp h)
        simp [hk, hm]
    have hvol : volume.real (axisBox 0 v) = c + ε := by
      rw [volume_real_axisBox_zero (fun _ ↦ hcε_nonneg)]
      simp
    have hdisc : |(pointCount P (axisBox 0 v) : ℝ) - (N : ℝ) * (c + ε)| ≤
        linfStarDiscrepancy P := by
      have h := abs_localDiscrepancy_le_linfStarDiscrepancy P hv_mem
      rwa [localDiscrepancy_def, hvol] at h
    have hdiv : |((N : ℝ)⁻¹ * ∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0) - (c + ε)| ≤
        linfStarDiscrepancy P / (N : ℝ) := by
      rw [← hpc, le_div_iff₀ hN_pos]
      have hid : |((N : ℝ)⁻¹ * (pointCount P (axisBox 0 v) : ℝ)) - (c + ε)| * (N : ℝ) =
          |(pointCount P (axisBox 0 v) : ℝ) - (N : ℝ) * (c + ε)| := by
        calc
          |((N : ℝ)⁻¹ * (pointCount P (axisBox 0 v) : ℝ)) - (c + ε)| * (N : ℝ)
            = |((N : ℝ)⁻¹ * (pointCount P (axisBox 0 v) : ℝ)) - (c + ε)| * |(N : ℝ)| := by
                rw [abs_of_pos hN_pos]
          _ = |(((N : ℝ)⁻¹ * (pointCount P (axisBox 0 v) : ℝ)) - (c + ε)) * (N : ℝ)| :=
                (abs_mul _ _).symm
          _ = |(pointCount P (axisBox 0 v) : ℝ) - (N : ℝ) * (c + ε)| := by
                congr 1
                rw [sub_mul, mul_assoc, mul_comm (pointCount P (axisBox 0 v) : ℝ) (N : ℝ),
                  ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul, mul_comm (c + ε) (N : ℝ)]
      rwa [hid]
    calc
      |((N : ℝ)⁻¹ * ∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0) - c|
        = |(((N : ℝ)⁻¹ * ∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0) - (c + ε)) + ε| := by
            ring_nf
      _ ≤ |((N : ℝ)⁻¹ * ∑ k : Fin N, if u k ≤ c then (1 : ℝ) else 0) - (c + ε)| + |ε| :=
            abs_add_le _ _
      _ ≤ linfStarDiscrepancy P / (N : ℝ) + δ := by
            rw [abs_of_pos hε_pos]
            exact add_le_add hdiv hε_le_δ

end QuantileBridge

/-! ### 2. Smirnov's Law of the Iterated Logarithm for Arbitrary Borel Laws -/

section SmirnovLil

private lemma empiricalMeasure_coe_eq_fintype (x : ℕ → ℝ) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ x k) : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

private lemma measurable_kolmogorovSmirnovDist_empiricalMeasure (Q : Measure ℝ) (n : ℕ) :
    Measurable fun x : ℕ → ℝ ↦
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q := by
  simp_rw [empiricalMeasure_coe_eq_fintype]
  exact (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)

private lemma smirnov_lil_event_iff (Q : Measure ℝ) (x : ℕ → ℝ) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ)))) ↔
      ∀ m : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q ≤
          (1 + 1 / ((m : ℝ) + 1)) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
            (2 * ((n + 1 : ℕ) : ℝ))) := by
  constructor
  · intro h m
    exact eventually_atTop.mp (h (1 / ((m : ℝ) + 1)) (by positivity))
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN₀⟩ := h m
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ (hN₀ n hn).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

private lemma measurableSet_smirnov_lil_event (Q : Measure ℝ) :
    MeasurableSet {x : ℕ → ℝ | ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ)))} := by
  have heq : {x : ℕ → ℝ | ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q ≤
          (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
            (2 * ((n + 1 : ℕ) : ℝ)))} =
      ⋂ m : ℕ, ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n),
        {x : ℕ → ℝ |
          kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q ≤
            (1 + 1 / ((m : ℝ) + 1)) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
              (2 * ((n + 1 : ℕ) : ℝ)))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    exact smirnov_lil_event_iff Q x
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N₀ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_kolmogorovSmirnovDist_empiricalMeasure Q n) measurable_const

private lemma ae_forall_mem_Ioo_uniformCubeSeqMeasure_one :
    ∀ᵐ ω ∂uniformCubeSeqMeasure 1, ∀ j : ℕ, 0 < ω j 0 ∧ ω j 0 < 1 := by
  have h1 : ∀ᵐ u ∂uniformCubeMeasure 1, 0 < u 0 ∧ u 0 < 1 := by
    have heq : {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} =
        Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp [Unique.forall_iff]
    have hm : MeasurableSet (Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    rw [eventually_iff, heq, mem_ae_iff_prob_eq_one hm, uniformCubeMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Icc_self, Real.volume_Ioo]
    norm_num
  exact ae_all_iff.mpr fun j ↦
    (measurePreserving_eval_uniformCubeSeqMeasure 1 j).quasiMeasurePreserving.ae h1

private lemma map_quantile_uniformCubeMeasure_one (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (uniformCubeMeasure 1).map (fun v : Fin 1 → ℝ ↦ Q.quantile (v 0)) = Q := by
  have hIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hpi : (uniformCubeMeasure 1).map (fun v : Fin 1 → ℝ ↦ v 0) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [uniformCubeMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) 0).map_eq
  have hres : (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  change (uniformCubeMeasure 1).map (Q.quantile ∘ fun v : Fin 1 → ℝ ↦ v 0) = Q
  rw [← Measure.map_map Q.measurable_quantile (measurable_pi_apply 0), hpi, hres]
  exact Q.map_quantile_volume_Ioo

/-- **Smirnov's upper law of the iterated logarithm on `Measure.infinitePi`**: for any Borel
probability measure $Q$ on $\mathbb{R}$, under the infinite product measure $Q^{\otimes \mathbb{N}}$
almost every sample path $x : \mathbb{N} \to \mathbb{R}$ satisfies that for every $\varepsilon > 0$,
eventually
$D_{\mathrm{KS}}(\hat{P}_{x, n}, Q) \le (1 + \varepsilon)\sqrt{\frac{\log\log(n + 1)}{2(n + 1)}}$.
-/
theorem ae_eventually_kolmogorovSmirnovDist_infinitePi_le
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) Q ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ))) := by
  let φ : (Fin 1 → ℝ) → ℝ := fun v ↦ Q.quantile (v 0)
  have hφ_meas : Measurable φ := Q.measurable_quantile.comp (measurable_pi_apply 0)
  let Y : ℕ → (ℕ → Fin 1 → ℝ) → ℝ := fun k ω ↦ φ (ω (k + 1))
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ hφ_meas.comp (measurable_pi_apply (k + 1))
  have hY_ind : iIndepFun Y (uniformCubeSeqMeasure 1) :=
    ((iIndepFun_eval_uniformCubeSeqMeasure 1).precomp Nat.succ_injective).comp
      (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hY_map : ∀ k, (uniformCubeSeqMeasure 1).map (Y k) = Q := by
    intro k
    change (uniformCubeSeqMeasure 1).map (φ ∘ fun ω : ℕ → Fin 1 → ℝ ↦ ω (k + 1)) = Q
    rw [← Measure.map_map hφ_meas (measurable_pi_apply (k + 1)),
      (measurePreserving_eval_uniformCubeSeqMeasure 1 (k + 1)).map_eq]
    exact map_quantile_uniformCubeMeasure_one Q
  let Ψ : (ℕ → Fin 1 → ℝ) → (ℕ → ℝ) := fun ω k ↦ Y k ω
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr hY_meas
  have hΨ_map : (uniformCubeSeqMeasure 1).map Ψ = Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    simpa [Ψ, hY_map] using (iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas).mp hY_ind
  rw [← hΨ_map]
  refine (ae_map_iff hΨ_meas.aemeasurable (measurableSet_smirnov_lil_event Q)).mpr ?_
  filter_upwards [ae_forall_mem_Ioo_uniformCubeSeqMeasure_one,
    ae_eventually_linfStarDiscrepancy_div_le 1] with ω hω_Ioo hω_lil ε hε
  have hshift : ∀ᶠ n : ℕ in atTop,
      linfStarDiscrepancy (fun k : Fin (n + 1) ↦ ω (k.val + 1)) / ((n + 1 : ℕ) : ℝ) ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ))) :=
    (tendsto_add_atTop_nat 1).eventually (hω_lil ε hε)
  refine hshift.mono fun n hn ↦ ?_
  rw [empiricalMeasure_coe_eq_fintype]
  have hfun_eq : (fun k : Fin (n + 1) ↦ fun _ : Fin 1 ↦ ω (k.val + 1) 0) =
      fun k : Fin (n + 1) ↦ ω (k.val + 1) := by
    ext k i
    rw [Fin.eq_zero i]
  have hbridge := kolmogorovSmirnovDist_quantile_le_linfStarDiscrepancy Q
    (N := n + 1) (u := fun k : Fin (n + 1) ↦ ω (k.val + 1) 0)
    (fun k ↦ hω_Ioo (k.val + 1))
  rw [hfun_eq] at hbridge
  exact hbridge.trans hn

/-- **Smirnov's upper law of the iterated logarithm**: for mutually independent real random
variables $(X_i)_{i \in \mathbb{N}}$ on any probability space $(\Omega, \mu)$ sharing a common
marginal Borel probability law $Q$ on $\mathbb{R}$, almost surely for every $\varepsilon > 0$ and
all sufficiently large $n$,
$D_{\mathrm{KS}}(\hat{P}_{X(\omega), n}, Q) \le
(1 + \varepsilon)\sqrt{\frac{\log\log(n + 1)}{2(n + 1)}}$. -/
theorem ae_eventually_kolmogorovSmirnovDist_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ))) := by
  have hmp : MeasurePreserving (fun ω i ↦ X i ω) μ (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    ⟨measurable_pi_iff.mpr hX,
      by simpa [hmap] using (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mp hindep⟩
  exact hmp.quasiMeasurePreserving.ae (ae_eventually_kolmogorovSmirnovDist_infinitePi_le Q)

end SmirnovLil

/-! ### 3. Discrepancy Bounds Over Lower Sets and Order-Connected Sets -/

section OrdConnectedBounds

private lemma abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) :
    |μ.real (Set.Iio s) - ν.real (Set.Iio s)| ≤ kolmogorovSmirnovDist μ ν := by
  let A : ℕ → Set ℝ := fun m ↦ Set.Iic (s - 1 / ((m : ℝ) + 1))
  have hA_mono : Monotone A := by
    intro m₁ m₂ hm
    refine Set.Iic_subset_Iic.mpr ?_
    have hle : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    linarith
  have hA_union : (⋃ m : ℕ, A m) = Set.Iio s := by
    ext x
    simp only [A, Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨m, by linarith⟩
  have hlim : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
      Tendsto (fun m : ℕ ↦ ρ.real (A m)) atTop (𝓝 (ρ.real (Set.Iio s))) := by
    intro ρ _
    rw [← hA_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp (tendsto_measure_iUnion_atTop hA_mono)
  have hμ := hlim μ
  have hν := hlim ν
  refine le_of_tendsto (hμ.sub hν).abs (Eventually.of_forall fun m ↦ ?_)
  dsimp only [A]
  rw [← cdf_eq_real μ, ← cdf_eq_real ν]
  exact abs_cdf_sub_le_kolmogorovSmirnovDist μ ν _

/-- Every lower set $S \subseteq \mathbb{R}$ is Borel measurable, and for any two Borel probability
measures $\mu, \nu$ on $\mathbb{R}$ its probability discrepancy satisfies
$|\mu(S) - \nu(S)| \le D_{\mathrm{KS}}(\mu, \nu)$. -/
theorem abs_measureReal_isLowerSet_sub_le_kolmogorovSmirnovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set ℝ} (hS : IsLowerSet S) :
    MeasurableSet S ∧ |μ.real S - ν.real S| ≤ kolmogorovSmirnovDist μ ν := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [kolmogorovSmirnovDist_nonneg μ ν]
  · by_cases hBdd : BddAbove S
    · set s : ℝ := sSup S
      by_cases hs : s ∈ S
      · have hSeq : S = Set.Iic s := by
          ext x
          exact ⟨fun hx ↦ le_csSup hBdd hx, fun hx ↦ hS hx hs⟩
        rw [hSeq, ← cdf_eq_real μ, ← cdf_eq_real ν]
        exact ⟨measurableSet_Iic, abs_cdf_sub_le_kolmogorovSmirnovDist μ ν s⟩
      · have hSeq : S = Set.Iio s := by
          ext x
          refine ⟨fun hx ↦ lt_of_le_of_ne (le_csSup hBdd hx) (fun heq ↦ hs (heq ▸ hx)),
            fun hx ↦ ?_⟩
          obtain ⟨y, hyS, hxy⟩ := (lt_csSup_iff hBdd hSne).mp hx
          exact hS hxy.le hyS
        rw [hSeq]
        exact ⟨measurableSet_Iio, abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist μ ν s⟩
    · have hSeq : S = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        rw [not_bddAbove_iff] at hBdd
        obtain ⟨y, hyS, hxy⟩ := hBdd x
        exact hS hxy.le hyS
      rw [hSeq, probReal_univ, probReal_univ, sub_self, abs_zero]
      exact ⟨MeasurableSet.univ, kolmogorovSmirnovDist_nonneg μ ν⟩

/-- Every order-connected set $J \subseteq \mathbb{R}$ (arbitrary closed, open, half-open, or
unbounded interval) is Borel measurable, and for any two Borel probability measures $\mu, \nu$ on
$\mathbb{R}$ its mass discrepancy satisfies
$|\mu(J) - \nu(J)| \le 2 D_{\mathrm{KS}}(\mu, \nu)$. -/
theorem abs_measureReal_ordConnected_sub_le_two_mul_kolmogorovSmirnovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Set ℝ) [hJ : J.OrdConnected] :
    MeasurableSet J ∧ |μ.real J - ν.real J| ≤ 2 * kolmogorovSmirnovDist μ ν := by
  let A : Set ℝ := {x : ℝ | ∃ y ∈ J, x ≤ y}
  let B : Set ℝ := A \ J
  have hA_low : IsLowerSet A := fun x z hzx ⟨y, hyJ, hxy⟩ ↦ ⟨y, hyJ, hzx.trans hxy⟩
  have hB_low : IsLowerSet B := by
    intro x z hzx hxB
    obtain ⟨⟨y, hyJ, hxy⟩, hxnotJ⟩ := hxB
    refine ⟨⟨y, hyJ, hzx.trans hxy⟩, fun hzJ ↦ hxnotJ ?_⟩
    exact hJ.out hzJ hyJ ⟨hzx, hxy⟩
  have hJ_eq : J = A \ B := by
    ext x
    simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · intro hxJ
      exact ⟨⟨x, hxJ, le_rfl⟩, fun h ↦ h.2 hxJ⟩
    · rintro ⟨hxA, hnot⟩
      by_contra hxJ
      exact hnot ⟨hxA, hxJ⟩
  obtain ⟨hAm, hAb⟩ := abs_measureReal_isLowerSet_sub_le_kolmogorovSmirnovDist μ ν hA_low
  obtain ⟨hBm, hBb⟩ := abs_measureReal_isLowerSet_sub_le_kolmogorovSmirnovDist μ ν hB_low
  refine ⟨hJ_eq ▸ hAm.diff hBm, ?_⟩
  have hB_sub : B ⊆ A := Set.sdiff_subset
  rw [hJ_eq, measureReal_sdiff hB_sub hBm, measureReal_sdiff hB_sub hBm]
  have hsplit : (μ.real A - μ.real B) - (ν.real A - ν.real B) =
      (μ.real A - ν.real A) - (μ.real B - ν.real B) := by ring
  rw [hsplit]
  calc
    |(μ.real A - ν.real A) - (μ.real B - ν.real B)|
      ≤ |μ.real A - ν.real A| + |μ.real B - ν.real B| := abs_sub _ _
    _ ≤ kolmogorovSmirnovDist μ ν + kolmogorovSmirnovDist μ ν := add_le_add hAb hBb
    _ = 2 * kolmogorovSmirnovDist μ ν := by ring

end OrdConnectedBounds

/-! ### 4. Binary-Marked Subdistribution and Two-Variable Risk-Process LIL -/

section MarkedAndRiskLil

private def markedArctanEmbed (p : ℝ × ℝ) : ℝ :=
  if p.2 = 1 then Real.arctan p.1 else 2

private lemma measurable_markedArctanEmbed : Measurable markedArctanEmbed := by
  classical
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage measurable_snd
  exact Measurable.ite hset (Real.continuous_arctan.measurable.comp measurable_fst) measurable_const

private lemma markedArctanEmbed_le_arctan_iff (z d t : ℝ) :
    markedArctanEmbed (z, d) ≤ Real.arctan t ↔ d = 1 ∧ z ≤ t := by
  have harctan_lt_two : Real.arctan t < 2 := by
    linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_four]
  dsimp only [markedArctanEmbed]
  split_ifs with hd
  · simp [hd, Real.arctan_strictMono.le_iff_le]
  · simp [hd, not_le.mpr harctan_lt_two]

private lemma ae_forall_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {Y : ℕ → Ω → α} {P : α → Prop}
    (hY : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hP_meas : MeasurableSet {a : α | P a})
    (h0 : ∀ᵐ ω ∂μ, P (Y 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, P (Y k ω) := by
  refine ae_all_iff.mpr fun k ↦ ?_
  have hmap0 : ∀ᵐ a ∂μ.map (Y 0), P a :=
    (ae_map_iff (hY 0).aemeasurable hP_meas).mpr h0
  rw [← (hident k).map_eq] at hmap0
  exact (ae_map_iff (hY k).aemeasurable hP_meas).mp hmap0

/-- **Uniform law of the iterated logarithm for binary-marked empirical subdistributions**: if
$((Z_i, \delta_i))_{i \in \mathbb{N}}$ are mutually independent, identically distributed measurable
pairs on $(\Omega, \mu)$ with $\delta_0 \in \{0, 1\}$ almost surely, then almost surely for every
$\varepsilon > 0$ and all sufficiently large $n$,
$\sup_{t \in \mathbb{R}} |n^{-1} \sum_{k < n} \delta_k \mathbf{1}_{\{Z_k \le t\}} -
\mu(\{\delta_0 = 1 \wedge Z_0 \le t\})| \le (1 + \varepsilon)\sqrt{\frac{\log\log n}{2n}}$. -/
theorem ae_eventually_sup_markedSubdist_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z δ : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hδ : ∀ i, Measurable (δ i))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, δ i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, δ i ω)) (fun ω ↦ (Z 0 ω, δ 0 ω)) μ μ)
    (hδ01 : ∀ᵐ ω ∂μ, δ 0 ω = 0 ∨ δ 0 ω = 1) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          δ k ω * (if Z k ω ≤ t then (1 : ℝ) else 0)) -
        μ.real {ω' | δ 0 ω' = 1 ∧ Z 0 ω' ≤ t}| ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) := by
  let U : ℕ → Ω → ℝ := fun i ω ↦ markedArctanEmbed (Z i ω, δ i ω)
  have hU : ∀ i, Measurable (U i) :=
    fun i ↦ measurable_markedArctanEmbed.comp ((hZ i).prodMk (hδ i))
  have hU_ind : iIndepFun U μ :=
    hindep.comp (fun _ ↦ markedArctanEmbed) (fun _ ↦ measurable_markedArctanEmbed)
  let Q : Measure ℝ := μ.map (U 0)
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hU 0).aemeasurable).mpr inferInstance
  have hU_map : ∀ i, μ.map (U i) = Q :=
    fun i ↦ ((hident i).comp measurable_markedArctanEmbed).map_eq
  have hδ_ident : ∀ i, IdentDistrib (δ i) (δ 0) μ μ :=
    fun i ↦ (hident i).comp measurable_snd
  have h01_meas : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hδ_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, δ k ω = 0 ∨ δ k ω = 1 :=
    ae_forall_of_identDistrib hδ hδ_ident h01_meas hδ01
  have hcdf_Q : ∀ t : ℝ, cdf Q (Real.arctan t) = μ.real {ω' | δ 0 ω' = 1 ∧ Z 0 ω' ≤ t} := by
    intro t
    rw [cdf_eq_real, map_measureReal_apply (hU 0) measurableSet_Iic]
    congr 1
    ext ω'
    simp [U, markedArctanEmbed_le_arctan_iff]
  filter_upwards [hδ_all, ae_eventually_kolmogorovSmirnovDist_le hU hU_map hU_ind] with
    ω hω01 hω_lil
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hω_lil ε hε)
  rw [eventually_atTop]
  refine ⟨M₀ + 1, fun n hn t ↦ ?_⟩
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hemp : ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        δ k ω * (if Z k ω ≤ t then (1 : ℝ) else 0)) =
      cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ U i ω) (n - 1) : Measure ℝ)
        (Real.arctan t) := by
    change _ = empiricalCdf (fun i ↦ U i ω) (n - 1) (Real.arctan t)
    rw [empiricalCdf_apply, hn_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hω01 k with hk0 | hk1
    · have hnot : U k ω ∉ Set.Iic (Real.arctan t) := by
        intro hle
        have h1 := ((markedArctanEmbed_le_arctan_iff (Z k ω) (δ k ω) t).mp hle).1
        linarith
      rw [Set.indicator_of_notMem hnot, hk0, zero_mul]
    · have hiff : U k ω ∈ Set.Iic (Real.arctan t) ↔ Z k ω ≤ t := by
        change markedArctanEmbed (Z k ω, δ k ω) ≤ Real.arctan t ↔ Z k ω ≤ t
        rw [markedArctanEmbed_le_arctan_iff]
        simp [hk1]
      rw [hk1, one_mul]
      by_cases hZt : Z k ω ≤ t
      · rw [Set.indicator_of_mem (hiff.mpr hZt), Pi.one_apply]
        simp only [hZt, ↓reduceIte]
      · rw [Set.indicator_of_notMem (mt hiff.mp hZt)]
        simp only [hZt, ↓reduceIte]
  rw [hemp, ← hcdf_Q t]
  have hks := (abs_cdf_sub_le_kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasure (fun i ↦ U i ω) (n - 1) : Measure ℝ) Q
    (Real.arctan t)).trans (hM₀ (n - 1) (by omega))
  simpa [hn_eq] using hks

private lemma risk_indicator_eq_sub {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (if a ≤ y ∧ y ≤ b then (1 : ℝ) else 0) =
      (if a ≤ y then (1 : ℝ) else 0) - (if b < y then (1 : ℝ) else 0) := by
  by_cases hay : a ≤ y <;> by_cases hby : b < y
  · simp [hay, hby, not_le.mpr hby]
  · simp [hay, hby, not_lt.mp hby]
  · exfalso; linarith
  · simp [hay, hby]

/-- **Uniform law of the iterated logarithm for the two-variable at-risk empirical process**
(Zhou & Yip 1999, Lemma 3.3): if $((T_i, Z_i))_{i \in \mathbb{N}}$ are mutually independent,
identically distributed measurable pairs on $(\Omega, \mu)$ satisfying $T_0 \le Z_0$ almost surely,
then almost surely for every $\varepsilon > 0$ and all sufficiently large $n$,
$\sup_{y \in \mathbb{R}} |n^{-1} \sum_{k < n} \mathbf{1}_{\{T_k \le y \le Z_k\}} -
\mu(\{T_0 \le y \le Z_0\})| \le (2 + \varepsilon)\sqrt{\frac{\log\log n}{2n}}$. -/
theorem ae_eventually_sup_riskProcess_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T Z : ℕ → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (T 0 ω, Z 0 ω)) μ μ)
    (hTZ : ∀ᵐ ω ∂μ, T 0 ω ≤ Z 0 ω) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          if T k ω ≤ y ∧ y ≤ Z k ω then (1 : ℝ) else 0) -
        μ.real {ω' | T 0 ω' ≤ y ∧ y ≤ Z 0 ω'}| ≤
        (2 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) := by
  have hT_ind : iIndepFun T μ := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hZ_ind : iIndepFun Z μ := hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  let QT : Measure ℝ := μ.map (T 0)
  let QZ : Measure ℝ := μ.map (Z 0)
  have hQT_prob : IsProbabilityMeasure QT :=
    (Measure.isProbabilityMeasure_map_iff (hT 0).aemeasurable).mpr inferInstance
  have hQZ_prob : IsProbabilityMeasure QZ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).mpr inferInstance
  have hT_map : ∀ i, μ.map (T i) = QT := fun i ↦ ((hident i).comp measurable_fst).map_eq
  have hZ_map : ∀ i, μ.map (Z i) = QZ := fun i ↦ ((hident i).comp measurable_snd).map_eq
  have hTZ_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, T k ω ≤ Z k ω :=
    ae_forall_of_identDistrib (fun i ↦ (hT i).prodMk (hZ i)) hident
      (measurableSet_le measurable_fst measurable_snd) hTZ
  have hpop : ∀ y : ℝ,
      μ.real {ω' | T 0 ω' ≤ y ∧ y ≤ Z 0 ω'} = QT.real (Set.Iic y) - QZ.real (Set.Iio y) := by
    intro y
    have hm_risk : MeasurableSet {ω' : Ω | T 0 ω' ≤ y ∧ y ≤ Z 0 ω'} :=
      (hT 0 measurableSet_Iic).inter (hZ 0 measurableSet_Ici)
    have hm_T : MeasurableSet (T 0 ⁻¹' Set.Iic y) := hT 0 measurableSet_Iic
    have hm_Z : MeasurableSet (Z 0 ⁻¹' Set.Iio y) := hZ 0 measurableSet_Iio
    have hsub_int : ∫ ω', ((T 0 ⁻¹' Set.Iic y).indicator (1 : Ω → ℝ) ω' -
          (Z 0 ⁻¹' Set.Iio y).indicator (1 : Ω → ℝ) ω') ∂μ =
        QT.real (Set.Iic y) - QZ.real (Set.Iio y) := by
      have hiT : Integrable ((T 0 ⁻¹' Set.Iic y).indicator (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hm_T
      have hiZ : Integrable ((Z 0 ⁻¹' Set.Iio y).indicator (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hm_Z
      rw [integral_sub hiT hiZ, integral_indicator_one hm_T, integral_indicator_one hm_Z,
        ← map_measureReal_apply (hT 0) measurableSet_Iic,
        ← map_measureReal_apply (hZ 0) measurableSet_Iio]
    have hae_ind : ({ω' : Ω | T 0 ω' ≤ y ∧ y ≤ Z 0 ω'}).indicator (1 : Ω → ℝ) =ᵐ[μ]
        fun ω' ↦ (T 0 ⁻¹' Set.Iic y).indicator (1 : Ω → ℝ) ω' -
          (Z 0 ⁻¹' Set.Iio y).indicator (1 : Ω → ℝ) ω' := by
      filter_upwards [hTZ] with ω' hle
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      exact risk_indicator_eq_sub hle y
    rw [← integral_indicator_one hm_risk, integral_congr_ae hae_ind]
    exact hsub_int
  have hlow_Iic : ∀ y : ℝ, IsLowerSet (Set.Iic y) := fun y _ _ hab ha ↦ hab.trans ha
  have hlow_Iio : ∀ y : ℝ, IsLowerSet (Set.Iio y) := fun y _ _ hab ha ↦ lt_of_le_of_lt hab ha
  filter_upwards [hTZ_all, ae_eventually_kolmogorovSmirnovDist_le hT hT_map hT_ind,
    ae_eventually_kolmogorovSmirnovDist_le hZ hZ_map hZ_ind] with ω hω_le hT_lil hZ_lil
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hT_lil (ε / 2) (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hZ_lil (ε / 2) (half_pos hε))
  rw [eventually_atTop]
  refine ⟨max M₁ M₂ + 1, fun n hn y ↦ ?_⟩
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  let empT : Measure ℝ := TauCeti.Probability.empiricalMeasure (fun i ↦ T i ω) (n - 1)
  let empZ : Measure ℝ := TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) (n - 1)
  have hsum_eq : ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        if T k ω ≤ y ∧ y ≤ Z k ω then (1 : ℝ) else 0) =
      empT.real (Set.Iic y) - empZ.real (Set.Iio y) := by
    have hT_real : empT.real (Set.Iic y) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if T k ω ≤ y then (1 : ℝ) else 0 := by
      rw [measureReal_def, TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Iic,
        hn_eq]
      refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [Set.indicator_apply]
    have hZ_real : empZ.real (Set.Iio y) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if Z k ω < y then (1 : ℝ) else 0 := by
      rw [measureReal_def, TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Iio,
        hn_eq]
      refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [Set.indicator_apply]
    rw [hT_real, hZ_real, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact risk_indicator_eq_sub (hω_le k) y
  rw [hsum_eq, hpop y]
  have hsplit : (empT.real (Set.Iic y) - empZ.real (Set.Iio y)) -
        (QT.real (Set.Iic y) - QZ.real (Set.Iio y)) =
      (empT.real (Set.Iic y) - QT.real (Set.Iic y)) -
        (empZ.real (Set.Iio y) - QZ.real (Set.Iio y)) := by ring
  rw [hsplit]
  have hbT : |empT.real (Set.Iic y) - QT.real (Set.Iic y)| ≤ kolmogorovSmirnovDist empT QT :=
    (abs_measureReal_isLowerSet_sub_le_kolmogorovSmirnovDist empT QT (hlow_Iic y)).2
  have hbZ : |empZ.real (Set.Iio y) - QZ.real (Set.Iio y)| ≤ kolmogorovSmirnovDist empZ QZ :=
    (abs_measureReal_isLowerSet_sub_le_kolmogorovSmirnovDist empZ QZ (hlow_Iio y)).2
  have hT_n := hM₁ (n - 1) (by omega)
  have hZ_n := hM₂ (n - 1) (by omega)
  rw [hn_eq] at hT_n hZ_n
  calc
    |(empT.real (Set.Iic y) - QT.real (Set.Iic y)) -
        (empZ.real (Set.Iio y) - QZ.real (Set.Iio y))|
      ≤ |empT.real (Set.Iic y) - QT.real (Set.Iic y)| +
          |empZ.real (Set.Iio y) - QZ.real (Set.Iio y)| := abs_sub _ _
    _ ≤ kolmogorovSmirnovDist empT QT + kolmogorovSmirnovDist empZ QZ := add_le_add hbT hbZ
    _ ≤ (1 + ε / 2) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) +
          (1 + ε / 2) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) :=
        add_le_add hT_n hZ_n
    _ = (2 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) := by ring

end MarkedAndRiskLil

/-! ### 5. Joint Non-Vacuity Witness and Sharpness Without Independence -/

section WitnessesAndSharpness

/-- **Joint non-vacuity witness** on `uniformCubeSeqMeasure 2`: there exist non-degenerate processes
$(T_k, Z_k, \delta_k)_{k \in \mathbb{N}}$ on $\mathbb{N} \to \mathrm{Fin}\,2 \to \mathbb{R}$
satisfying all hypotheses of `ae_eventually_kolmogorovSmirnovDist_le`,
`ae_eventually_sup_markedSubdist_sub_le`, and `ae_eventually_sup_riskProcess_sub_le` jointly, with
nontrivial uncensored probability $\mu(\{\delta_0 = 1\}) = 1 / 2$, so all three uniform LIL bounds
hold simultaneously almost surely. -/
theorem exists_nontrivial_smirnov_lil_witness :
    ∃ (T Z δ : ℕ → (ℕ → Fin 2 → ℝ) → ℝ) (Q : Measure ℝ),
      Nontrivial ℝ ∧ Nontrivial (ℕ → Fin 2 → ℝ) ∧
        IsProbabilityMeasure (uniformCubeSeqMeasure 2) ∧ IsProbabilityMeasure Q ∧
        (∀ i, Measurable (T i)) ∧ (∀ i, (uniformCubeSeqMeasure 2).map (T i) = Q) ∧
        iIndepFun T (uniformCubeSeqMeasure 2) ∧
        (∀ i, Measurable (Z i)) ∧ (∀ i, Measurable (δ i)) ∧
        iIndepFun (fun i ω ↦ (Z i ω, δ i ω)) (uniformCubeSeqMeasure 2) ∧
        (∀ i, IdentDistrib (fun ω ↦ (Z i ω, δ i ω)) (fun ω ↦ (Z 0 ω, δ 0 ω))
          (uniformCubeSeqMeasure 2) (uniformCubeSeqMeasure 2)) ∧
        (∀ᵐ ω ∂uniformCubeSeqMeasure 2, δ 0 ω = 0 ∨ δ 0 ω = 1) ∧
        (uniformCubeSeqMeasure 2).real {ω | δ 0 ω = 1} = 1 / 2 ∧
        iIndepFun (fun i ω ↦ (T i ω, Z i ω)) (uniformCubeSeqMeasure 2) ∧
        (∀ i, IdentDistrib (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (T 0 ω, Z 0 ω))
          (uniformCubeSeqMeasure 2) (uniformCubeSeqMeasure 2)) ∧
        (∀ᵐ ω ∂uniformCubeSeqMeasure 2, T 0 ω ≤ Z 0 ω) ∧
        (∀ᵐ ω ∂uniformCubeSeqMeasure 2, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasure (fun i ↦ T i ω) n : Measure ℝ) Q ≤
            (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
              (2 * ((n + 1 : ℕ) : ℝ)))) ∧
        (∀ᵐ ω ∂uniformCubeSeqMeasure 2, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
          |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              δ k ω * (if Z k ω ≤ t then (1 : ℝ) else 0)) -
            (uniformCubeSeqMeasure 2).real {ω' | δ 0 ω' = 1 ∧ Z 0 ω' ≤ t}| ≤
            (1 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ)))) ∧
        (∀ᵐ ω ∂uniformCubeSeqMeasure 2, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
          |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              if T k ω ≤ y ∧ y ≤ Z k ω then (1 : ℝ) else 0) -
            (uniformCubeSeqMeasure 2).real {ω' | T 0 ω' ≤ y ∧ y ≤ Z 0 ω'}| ≤
            (2 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ)))) := by
  classical
  let μ := uniformCubeSeqMeasure 2
  let fT : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0 / 2
  let fZ : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0 / 2 + v 1 / 2
  let fδ : (Fin 2 → ℝ) → ℝ := fun v ↦ if v 1 ≤ 1 / 2 then 1 else 0
  have hfT : Measurable fT := (measurable_pi_apply 0).div_const 2
  have hfZ : Measurable fZ := hfT.add ((measurable_pi_apply 1).div_const 2)
  have hfδ : Measurable fδ :=
    Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply 1))
      measurable_const measurable_const
  let T : ℕ → (ℕ → Fin 2 → ℝ) → ℝ := fun k ω ↦ fT (ω k)
  let Z : ℕ → (ℕ → Fin 2 → ℝ) → ℝ := fun k ω ↦ fZ (ω k)
  let δ : ℕ → (ℕ → Fin 2 → ℝ) → ℝ := fun k ω ↦ fδ (ω k)
  have hT : ∀ i, Measurable (T i) := fun i ↦ hfT.comp (measurable_pi_apply i)
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ hfZ.comp (measurable_pi_apply i)
  have hδ : ∀ i, Measurable (δ i) := fun i ↦ hfδ.comp (measurable_pi_apply i)
  let Q : Measure ℝ := μ.map (T 0)
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hT 0).aemeasurable).mpr inferInstance
  have hident_comp : ∀ {α : Type} [MeasurableSpace α] {F : (Fin 2 → ℝ) → α}
      (hF : Measurable F) (i : ℕ),
      IdentDistrib (fun ω : ℕ → Fin 2 → ℝ ↦ F (ω i)) (fun ω ↦ F (ω 0)) μ μ := by
    intro α _ F hF i
    refine ⟨(hF.comp (measurable_pi_apply i)).aemeasurable,
      (hF.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change μ.map (F ∘ fun ω : ℕ → Fin 2 → ℝ ↦ ω i) = μ.map (F ∘ fun ω : ℕ → Fin 2 → ℝ ↦ ω 0)
    rw [← Measure.map_map hF (measurable_pi_apply i),
      ← Measure.map_map hF (measurable_pi_apply 0),
      (measurePreserving_eval_uniformCubeSeqMeasure 2 i).map_eq,
      (measurePreserving_eval_uniformCubeSeqMeasure 2 0).map_eq]
  have hT_map : ∀ i, μ.map (T i) = Q := fun i ↦ (hident_comp hfT i).map_eq
  have hT_ind : iIndepFun T μ :=
    (iIndepFun_eval_uniformCubeSeqMeasure 2).comp (fun _ ↦ fT) (fun _ ↦ hfT)
  have hZδ_ind : iIndepFun (fun i ω ↦ (Z i ω, δ i ω)) μ :=
    (iIndepFun_eval_uniformCubeSeqMeasure 2).comp (fun _ v ↦ (fZ v, fδ v))
      (fun _ ↦ hfZ.prodMk hfδ)
  have hZδ_ident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, δ i ω)) (fun ω ↦ (Z 0 ω, δ 0 ω)) μ μ :=
    fun i ↦ hident_comp (hfZ.prodMk hfδ) i
  have hTZ_ind : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) μ :=
    (iIndepFun_eval_uniformCubeSeqMeasure 2).comp (fun _ v ↦ (fT v, fZ v))
      (fun _ ↦ hfT.prodMk hfZ)
  have hTZ_ident : ∀ i, IdentDistrib (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (T 0 ω, Z 0 ω)) μ μ :=
    fun i ↦ hident_comp (hfT.prodMk hfZ) i
  have hδ01 : ∀ᵐ ω ∂μ, δ 0 ω = 0 ∨ δ 0 ω = 1 :=
    ae_of_all _ fun ω ↦ by
      dsimp only [δ, fδ]
      split_ifs <;> simp
  have hδ_half : μ.real {ω | δ 0 ω = 1} = 1 / 2 := by
    let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
      if i = 0 then Set.univ else Set.Iic (1 / 2 : ℝ)
    have hS₂_meas : MeasurableSet S₂ := MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> [exact MeasurableSet.univ; exact measurableSet_Iic]
    have hpre : {ω : ℕ → Fin 2 → ℝ | δ 0 ω = 1} = (fun ω ↦ ω 0) ⁻¹' S₂ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S₂, Set.mem_univ_pi, Fin.forall_fin_two,
        Fin.isValue, ↓reduceIte, Set.mem_univ, true_and, δ, fδ]
      by_cases h : ω 0 1 ≤ 1 / 2
      · simp [show (1 : Fin 2) ≠ 0 by decide]
      · simp [show (1 : Fin 2) ≠ 0 by decide]
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hS₂_meas,
      (measurePreserving_eval_uniformCubeSeqMeasure 2 0).map_eq,
      measureReal_def, uniformCubeMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc]
    norm_num
  have hTZ : ∀ᵐ ω ∂μ, T 0 ω ≤ Z 0 ω := by
    filter_upwards [ae_forall_mem_Icc_uniformCubeSeqMeasure 2] with ω hω
    have h01 : 0 ≤ ω 0 1 := (hω 0).1 1
    dsimp only [T, Z, fT, fZ]
    linarith
  exact ⟨T, Z, δ, Q, inferInstance, inferInstance, inferInstance, hQ_prob, hT, hT_map, hT_ind,
    hZ, hδ, hZδ_ind, hZδ_ident, hδ01, hδ_half, hTZ_ind, hTZ_ident, hTZ,
    ae_eventually_kolmogorovSmirnovDist_le hT hT_map hT_ind,
    ae_eventually_sup_markedSubdist_sub_le hZ hδ hZδ_ind hZδ_ident hδ01,
    ae_eventually_sup_riskProcess_sub_le hT hZ hTZ_ind hTZ_ident hTZ⟩

/-- **Sharpness of mutual independence in Smirnov's LIL**: omitting `iIndepFun` invalidates
`ae_eventually_kolmogorovSmirnovDist_le`: for identical copies $X_i(\omega) = \omega$ on the
symmetric two-point Bernoulli space $Q = \frac{1}{2}(\delta_0 + \delta_1)$, each $X_i$ is measurable
with marginal law $Q$, yet $D_{\mathrm{KS}}(\hat{P}_{X(\omega), n}, Q) \ge 1 / 2$ for $Q$-almost
every $\omega$ and every $n \in \mathbb{N}$, violating the Smirnov LIL upper bound. -/
theorem not_ae_eventually_kolmogorovSmirnovDist_const_bernoulli :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      ∃ X : ℕ → ℝ → ℝ, (∀ i, Measurable (X i)) ∧ (∀ i, Q.map (X i) = Q) ∧
        (∀ᵐ ω ∂Q, ∀ n : ℕ,
          (1 / 2 : ℝ) ≤
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q) ∧
        ¬ (∀ᵐ ω ∂Q, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q ≤
              (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
                (2 * ((n + 1 : ℕ) : ℝ)))) := by
  let Q : Measure ℝ :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  let X : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ measurable_id
  have hX_map : ∀ i, Q.map (X i) = Q := fun _ ↦ Measure.map_id
  have hcdf_Q : cdf Q 0 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def]
    simp only [Q, add_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, le_refl,
      ↓reduceIte, Pi.one_apply, show ¬ ((1 : ℝ) ≤ 0) by norm_num, smul_eq_mul, mul_one, mul_zero,
      add_zero]
    norm_num
  have hae_01 : ∀ᵐ ω ∂Q, ω = 0 ∨ ω = 1 := by
    rw [ae_iff]
    have hcompl : {ω : ℝ | ¬ (ω = 0 ∨ ω = 1)} = ({0, 1} : Set ℝ)ᶜ := by
      ext ω
      simp
    have hm : MeasurableSet (({0, 1} : Set ℝ)ᶜ) :=
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)).compl
    rw [hcompl]
    simp [Q, Measure.dirac_apply' _ hm]
  have hks_ge : ∀ᵐ ω ∂Q, ∀ n : ℕ,
      (1 / 2 : ℝ) ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q := by
    filter_upwards [hae_01] with ω hω n
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q 0
    have hemp : cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) 0 =
        if ω ≤ 0 then 1 else 0 := by
      change empiricalCdf (fun i ↦ X i ω) n 0 = _
      rw [empiricalCdf_apply]
      by_cases h0 : ω ≤ 0
      · have hterm : ∀ k ∈ Finset.range (n + 1),
            (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (X k ω) = 1 := by
          intro k _
          simp [X, h0]
        simp only [h0, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ hn_ne]
      · have hterm : ∀ k ∈ Finset.range (n + 1),
            (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (X k ω) = 0 := by
          intro k _
          simp [X, h0]
        simp only [h0, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero]
    rw [hemp, hcdf_Q] at hle
    rcases hω with rfl | rfl
    · have h1 : (1 / 2 : ℝ) ≤ |1 - 1 / 2| := by norm_num
      exact h1.trans (by simpa using hle)
    · have h1 : (1 / 2 : ℝ) ≤ |(if (1 : ℝ) ≤ 0 then (1 : ℝ) else 0) - 1 / 2| := by norm_num
      exact h1.trans (by simpa using hle)
  have hnot_lil : ¬ (∀ᵐ ω ∂Q, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ)))) := by
    intro hlil
    have hlim0 : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ)))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
        (tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one).const_mul (1 / 2 : ℝ)
    have hlim : Tendsto (fun n : ℕ ↦
        (1 + (1 : ℝ)) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have hsub := hlim0.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsub).const_mul (1 + (1 : ℝ))
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        (1 + (1 : ℝ)) * Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) /
          (2 * ((n + 1 : ℕ) : ℝ))) < 1 / 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hae_false : ∀ᵐ _ ∂Q, False := by
      filter_upwards [hks_ge, hlil] with ω hge hle
      obtain ⟨n, hn_le, hn_lt⟩ := ((hle 1 zero_lt_one).and hev_lt).exists
      linarith [hge n]
    have hQ0 : Q Set.univ = 0 := by
      simpa using ae_iff.mp hae_false
    exact one_ne_zero (hQ_prob.measure_univ.symm.trans hQ0)
  exact ⟨Q, hQ_prob, X, hX_meas, hX_map, hks_ge, hnot_lil⟩

end WitnessesAndSharpness

end ProbabilityTheory

end
