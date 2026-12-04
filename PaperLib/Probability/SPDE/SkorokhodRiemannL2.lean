/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Càdlàg Path-Integral Measurability and `L²` Riemann-Sum Approximation

Measurability and `L²` approximation tools for path-space integrals on compact intervals `[0, T]`,
used to construct continuous-path martingale-problem laws under standard Lean axioms:

- `PaperLib.ProbabilityTheory.SkorokhodRiemann.measurable_intervalIntegral_skorokhodIcc`: Borel
  measurability of `f ↦ ∫ r in 0..t, Set.IccExtend hT.le f r` on `SkorokhodIcc T ℝ`.
- `PaperLib.ProbabilityTheory.SkorokhodRiemann.measurable_continuousMap_of_dense_eval`: Borel
  measurability of a `C([0, T], E)`-valued random path from countably dense coordinate
  evaluations.
- `PaperLib.ProbabilityTheory.SkorokhodRiemann.tendsto_leftRiemannSum_continuousOn`: convergence of
  uniform left Riemann sums for continuous functions on `[a, b]`.
- `PaperLib.ProbabilityTheory.SkorokhodRiemann.tendsto_L2_leftRiemannSum_continuous`: `L²`
  convergence
  of left Riemann sums to the pathwise integral for continuous processes with linear variance
  increments.
- `PaperLib.ProbabilityTheory.SkorokhodRiemann.tendsto_integral_of_tendsto_L2` and
  `PaperLib.ProbabilityTheory.SkorokhodRiemann.tendsto_integral_mul_of_tendsto_L2`: continuity of
mean and
  `L²` inner product under `L²` convergence.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory.SkorokhodRiemann

private lemma integrable_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every real-valued càdlàg path on `[0, T]` is uniformly bounded. -/
theorem cadlag_bounded_on_Icc {T : ℝ} (f : SkorokhodIcc T ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Set.Icc (0 : ℝ) T, |f u| ≤ C := by
  have hloc : ∀ u : Set.Icc (0 : ℝ) T, ∃ U : Set (Set.Icc (0 : ℝ) T),
      IsOpen U ∧ u ∈ U ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ U, |f v| ≤ M := by
    intro u
    have hrc : Tendsto f (𝓝[>] u) (𝓝 (f u)) := f.isRightContinuous u
    have hmem_r : f ⁻¹' Metric.ball (f u) 1 ∈ 𝓝[>] u :=
      hrc (Metric.ball_mem_nhds (f u) zero_lt_one)
    rw [mem_nhdsWithin] at hmem_r
    obtain ⟨U₁, hU₁_open, hu₁, hU₁_sub⟩ := hmem_r
    obtain ⟨l, hl⟩ := f.isCadlag.2 u
    have hmem_l : f ⁻¹' Metric.ball l 1 ∈ 𝓝[<] u :=
      hl (Metric.ball_mem_nhds l zero_lt_one)
    rw [mem_nhdsWithin] at hmem_l
    obtain ⟨U₂, hU₂_open, hu₂, hU₂_sub⟩ := hmem_l
    refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hu₁, hu₂⟩,
      max (|f u| + 1) (|l| + 1), by positivity, fun v hv ↦ ?_⟩
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hdist : |f v - f u| < 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hU₁_sub ⟨hv.1, huv⟩
      have h1 : |f v| ≤ |f u| + 1 := by
        have := abs_sub_abs_le_abs_sub (f v) (f u)
        linarith
      exact h1.trans (le_max_left _ _)
    · exact (by linarith : |f u| ≤ |f u| + 1).trans (le_max_left _ _)
    · have hdist : |f v - l| < 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hU₂_sub ⟨hv.2, hvu⟩
      have h1 : |f v| ≤ |l| + 1 := by
        have := abs_sub_abs_le_abs_sub (f v) l
        linarith
      exact h1.trans (le_max_right _ _)
  choose U hU_open huU M hM_nn hM_bd using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huU u⟩)
  refine ⟨∑ u ∈ s, M u, Finset.sum_nonneg fun u _ ↦ hM_nn u, fun v ↦ ?_⟩
  have hv_mem : v ∈ ⋃ u ∈ s, U u := hs (Set.mem_univ v)
  simp only [Set.mem_iUnion, exists_prop] at hv_mem
  obtain ⟨u, hu_s, hvu⟩ := hv_mem
  exact (hM_bd u v hvu).trans (Finset.single_le_sum (fun w _ ↦ hM_nn w) hu_s)

/-- Borel measurability of `f ↦ ∫ r in 0..t, Set.IccExtend hT.le f r` on `SkorokhodIcc T ℝ`,
proved by pointwise convergence of right Riemann sums via dominated convergence. -/
theorem measurable_intervalIntegral_skorokhodIcc {T : ℝ} (hT : 0 < T)
    (t : Set.Icc (0 : ℝ) T) :
    Measurable (fun f : SkorokhodIcc T ℝ ↦
      ∫ r in (0 : ℝ)..(t : ℝ), Set.IccExtend hT.le f r) := by
  by_cases ht0 : (t : ℝ) = 0
  · simp_rw [ht0, intervalIntegral.integral_same]
    exact measurable_const
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  let pt : ∀ (n : ℕ) (k : Fin (n + 1)), Set.Icc (0 : ℝ) T := fun n k ↦
    ⟨(((k : ℕ) + 1 : ℕ) : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ),
      by positivity,
      (div_le_iff₀ (by positivity)).mpr <| by
        have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
        nlinarith [t.2.2]⟩
  let R : ℕ → SkorokhodIcc T ℝ → ℝ := fun n f ↦
    ((t : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), f (pt n k)
  have hR_meas : ∀ n : ℕ, Measurable (R n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      SkorokhodIcc.measurable_eval (pt n k))
  refine measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr fun f ↦ ?_)
  obtain ⟨C, _, hC_bd⟩ := cadlag_bounded_on_Icc f
  let a : ∀ (n : ℕ) (k : Fin (n + 1)), ℝ := fun n k ↦
    ((k : ℕ) : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ)
  let b : ∀ (n : ℕ) (k : Fin (n + 1)), ℝ := fun n k ↦
    (((k : ℕ) + 1 : ℕ) : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ)
  let s : ℕ → ℝ → ℝ := fun n r ↦
    ∑ k : Fin (n + 1), (Set.Ioc (a n k) (b n k)).indicator (fun _ ↦ f (pt n k)) r
  have ha_le_b : ∀ n k, a n k ≤ b n k := fun n k ↦ by
    dsimp only [a, b]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff_of_pos_right hpos]
    push_cast
    nlinarith [ht_pos]
  have hab_sub : ∀ n k, b n k - a n k = (t : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n k ↦ by
    dsimp only [a, b]; push_cast; ring
  have hIoc_sub : ∀ n k, Set.Ioc (a n k) (b n k) ⊆ Set.Ioc (0 : ℝ) (t : ℝ) := fun n k r hr ↦ by
    refine ⟨lt_of_le_of_lt (by positivity) hr.1, hr.2.trans ?_⟩
    dsimp only [b]
    rw [div_le_iff₀ (by positivity)]
    have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
    nlinarith [ht_pos]
  have hs_int : ∀ n : ℕ, ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), s n r = R n f := by
    intro n
    have hterm_int : ∀ k : Fin (n + 1), Integrable
        ((Set.Ioc (a n k) (b n k)).indicator (fun _ ↦ f (pt n k)))
        (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) := fun k ↦
      (integrable_const (f (pt n k))).indicator measurableSet_Ioc
    rw [integral_finset_sum_real Finset.univ fun k _ ↦ hterm_int k]
    have hterm_eq : ∀ k : Fin (n + 1),
        ∫ r in Set.Ioc (0 : ℝ) (t : ℝ),
          (Set.Ioc (a n k) (b n k)).indicator (fun _ ↦ f (pt n k)) r =
        ((t : ℝ) / ((n + 1 : ℕ) : ℝ)) * f (pt n k) := by
      intro k
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (hIoc_sub n k), setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_le_b n k)),
        hab_sub n k]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    rfl
  have hdisj : ∀ (n : ℕ) (k₁ k₂ : Fin (n + 1)), k₁ ≠ k₂ →
      Disjoint (Set.Ioc (a n k₁) (b n k₁)) (Set.Ioc (a n k₂) (b n k₂)) := by
    intro n k₁ k₂ hne
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : b n k₁ ≤ a n k₂ := by
        dsimp only [a, b]
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff_of_pos_right hpos]
        have hk : (((k₁ : ℕ) + 1 : ℕ) : ℝ) ≤ ((k₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith [ht_pos]
      linarith [hr₁.2, hr₂.1]
    · have hle : b n k₂ ≤ a n k₁ := by
        dsimp only [a, b]
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff_of_pos_right hpos]
        have hk : (((k₂ : ℕ) + 1 : ℕ) : ℝ) ≤ ((k₁ : ℕ) : ℝ) := by exact_mod_cast hgt
        nlinarith [ht_pos]
      linarith [hr₂.2, hr₁.1]
  have hs_val : ∀ (n : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) (t : ℝ) →
      ∃ k : Fin (n + 1), r ∈ Set.Ioc (a n k) (b n k) ∧ s n r = f (pt n k) := by
    intro n r hr
    let m : ℕ := ⌈r * ((n + 1 : ℕ) : ℝ) / (t : ℝ)⌉₊
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (mul_pos hr.1 (by positivity)) ht_pos)
    have hm_le : m ≤ n + 1 := Nat.ceil_le.mpr <| by
      rw [div_le_iff₀ ht_pos]; nlinarith [hr.2]
    let k : Fin (n + 1) := ⟨m - 1, by omega⟩
    have hk_succ : (k : ℕ) + 1 = m := by dsimp [k]; omega
    have hr_in : r ∈ Set.Ioc (a n k) (b n k) := by
      constructor
      · dsimp only [a]
        rw [div_lt_iff₀ (by positivity)]
        have hk_lt_m : (k : ℕ) < m := by omega
        have hlt : ((k : ℕ) : ℝ) < r * ((n + 1 : ℕ) : ℝ) / (t : ℝ) :=
          (Nat.lt_ceil (a := r * ((n + 1 : ℕ) : ℝ) / (t : ℝ)) (n := (k : ℕ))).mp hk_lt_m
        exact (lt_div_iff₀ ht_pos).mp hlt
      · dsimp only [b]
        rw [le_div_iff₀ (by positivity), hk_succ]
        exact (div_le_iff₀ ht_pos).mp (Nat.le_ceil _)
    refine ⟨k, hr_in, ?_⟩
    dsimp only [s]
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hr_in _
    · intro j _ hjk
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj n j k hjk) hr_in) _
    · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim
  have hmeas_s : ∀ n : ℕ, AEStronglyMeasurable (s n) (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
    fun n ↦ (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))), ‖s n r‖ ≤ C := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    obtain ⟨k, _, hsr⟩ := hs_val n r hr
    rw [hsr, Real.norm_eq_abs]
    exact hC_bd (pt n k)
  have hlim : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))),
      Tendsto (fun n ↦ s n r) atTop (𝓝 (Set.IccExtend hT.le f r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans t.2.2⟩
    have hext : Set.IccExtend hT.le f r = f ⟨r, hr_mem⟩ := Set.IccExtend_of_mem hT.le f hr_mem
    rw [hext]
    choose k hk_in hk_eq using fun n ↦ hs_val n r hr
    have hpt_tend : Tendsto (fun n ↦ pt n (k n)) atTop
        (𝓝[≥] (⟨r, hr_mem⟩ : Set.Icc (0 : ℝ) T)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hk_in n).2⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (t : ℝ) |>.comp (tendsto_add_atTop_nat 1)
      filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : r ≤ (pt n (k n) : ℝ) := (hk_in n).2
      have h2 : (pt n (k n) : ℝ) - r < (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        have hlt := (hk_in n).1
        have hsub := hab_sub n (k n)
        change b n (k n) - r < (t : ℝ) / ((n + 1 : ℕ) : ℝ)
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact h2.trans hn
    have hrc_Ici : ContinuousWithinAt f (Set.Ici ⟨r, hr_mem⟩) ⟨r, hr_mem⟩ :=
      continuousWithinAt_Ioi_iff_Ici.mp (f.isRightContinuous ⟨r, hr_mem⟩)
    exact (hrc_Ici.tendsto.comp hpt_tend).congr fun n ↦ (hk_eq n).symm
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hmeas_s
    (integrable_const C) hbound hlim
  rw [intervalIntegral.integral_of_le t.2.1]
  simpa only [hs_int] using htend

/-- Borel measurability of a `C([0, T], E)`-valued map from measurability of its evaluations
along a countable dense subset of `[0, T]`. -/
theorem measurable_continuousMap_of_dense_eval {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (d : ℕ → Set.Icc (0 : ℝ) T) (hdense : DenseRange d)
    (F : Ω → C(Set.Icc (0 : ℝ) T, E))
    (hF : ∀ n : ℕ, Measurable (fun ω ↦ F ω (d n))) :
    @Measurable Ω C(Set.Icc (0 : ℝ) T, E) mΩ (borel C(Set.Icc (0 : ℝ) T, E)) F := by
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ) T, E) := borel C(Set.Icc (0 : ℝ) T, E)
  have hcb : ∀ (g : C(Set.Icc (0 : ℝ) T, E)) (r : ℝ), 0 ≤ r →
      MeasurableSet (F ⁻¹' Metric.closedBall g r) := by
    intro g r hr
    have heq : F ⁻¹' Metric.closedBall g r =
        ⋂ n : ℕ, (fun ω ↦ dist (F ω (d n)) (g (d n))) ⁻¹' Set.Iic r := by
      ext ω
      simp only [Set.mem_preimage, Metric.mem_closedBall, Set.mem_iInter, Set.mem_Iic]
      rw [ContinuousMap.dist_le hr]
      constructor
      · intro h n; exact h _
      · intro h t
        have hcont : Continuous (fun u : Set.Icc (0 : ℝ) T ↦ dist (F ω u) (g u)) :=
          (F ω).continuous.dist g.continuous
        have hclosed : IsClosed {u : Set.Icc (0 : ℝ) T | dist (F ω u) (g u) ≤ r} :=
          isClosed_le hcont continuous_const
        have hsub : Set.range d ⊆ {u | dist (F ω u) (g u) ≤ r} := by
          rintro _ ⟨n, rfl⟩; exact h n
        exact (hclosed.closure_subset_iff.mpr hsub) (by rw [hdense.closure_eq]; trivial)
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ ?_
    exact (continuous_dist.measurable.comp ((hF n).prodMk measurable_const)) measurableSet_Iic
  have hball : ∀ (g : C(Set.Icc (0 : ℝ) T, E)) (r : ℝ), 0 < r →
      MeasurableSet (F ⁻¹' Metric.ball g r) := by
    intro g r hr
    have heq : Metric.ball g r =
        ⋃ n : ℕ, Metric.closedBall g (max 0 (r - 1 / ((n : ℝ) + 1))) := by
      ext f
      simp only [Metric.mem_ball, Metric.mem_closedBall, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨n, le_trans (by linarith) (le_max_right _ _)⟩
      · rintro ⟨n, hle⟩
        rcases max_cases (0 : ℝ) (r - 1 / ((n : ℝ) + 1)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1] at hle; linarith
        · rw [h1] at hle
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
    rw [heq, Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦ hcb g _ (le_max_left _ _)
  refine measurable_generateFrom fun U hU ↦ ?_
  by_cases hEne : Nonempty C(Set.Icc (0 : ℝ) T, E)
  · have hdenseC : DenseRange (TopologicalSpace.denseSeq C(Set.Icc (0 : ℝ) T, E)) :=
      TopologicalSpace.denseRange_denseSeq C(Set.Icc (0 : ℝ) T, E)
    let c := TopologicalSpace.denseSeq C(Set.Icc (0 : ℝ) T, E)
    have hU_eq : U = ⋃ (n : ℕ) (k : ℕ) (_ : Metric.ball (c n) (1 / ((k : ℝ) + 1)) ⊆ U),
        Metric.ball (c n) (1 / ((k : ℝ) + 1)) := by
      ext f
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hfU
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU f hfU
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
        have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdenseC f (1 / ((k : ℝ) + 1)) hpos_k
        have hn' : dist (c n) f < 1 / ((k : ℝ) + 1) := by simpa [c, dist_comm] using hn
        refine ⟨n, k, ?_, ?_⟩
        · intro x hx
          refine hsub ?_
          rw [Metric.mem_ball] at hx ⊢
          calc dist x f ≤ dist x (c n) + dist (c n) f := dist_triangle _ _ _
            _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add hx hn'
            _ < ε := by linarith
        · rwa [Metric.mem_ball, dist_comm]
      · rintro ⟨n, k, hsub, hf⟩
        exact hsub hf
    rw [hU_eq, Set.preimage_iUnion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    rw [Set.preimage_iUnion]
    refine MeasurableSet.iUnion fun k ↦ ?_
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun _ ↦ hball (c n) _ (by positivity)
  · have hU_empty : U = ∅ := Set.eq_empty_of_forall_notMem fun f _ ↦ hEne ⟨f⟩
    rw [hU_empty, Set.preimage_empty]
    exact MeasurableSet.empty

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ r in a..b, g r) ^ 2 ≤ (b - a) * ∫ r in a..b, g r ^ 2 := by
  by_cases hlt : a < b
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    let μ : ℝ := (∫ r in a..b, g r) / (b - a)
    have hnn : 0 ≤ ∫ r in a..b, (g r - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hint1 : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun r ↦ g r ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable_of_Icc hab
    have hexp : ∫ r in a..b, (g r - μ) ^ 2 =
        (∫ r in a..b, g r ^ 2) - 2 * μ * (∫ r in a..b, g r) + μ ^ 2 * (b - a) := by
      have hcongr : ∫ r in a..b, (g r - μ) ^ 2 =
          ∫ r in a..b, (g r ^ 2 - (2 * μ) * g r + μ ^ 2) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * μ)))
        intervalIntegrable_const, intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * μ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hexp] at hnn
    have hμ : 2 * μ * (∫ r in a..b, g r) - μ ^ 2 * (b - a) =
        (∫ r in a..b, g r) ^ 2 / (b - a) := by
      dsimp only [μ]; field_simp; ring
    have hdiv : (∫ r in a..b, g r) ^ 2 / (b - a) ≤ ∫ r in a..b, g r ^ 2 := by linarith
    exact (div_le_iff₀ hpos).mp hdiv |>.trans_eq (mul_comm _ _)
  · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
    subst heq; simp

/-- Convergence of uniform left Riemann sums for a continuous function on `[a, b]`. -/
theorem tendsto_leftRiemannSum_continuousOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun n : ℕ ↦ ((b - a) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k : Fin (n + 1), f (a + ((k : ℕ) : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (∫ r in a..b, f r)) := by
  by_cases hlt : a < b
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuousOn f (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδ, hδ_spec⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hpos)
    refine ⟨N, fun n hn ↦ ?_⟩
    let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)
    have hpt_mem : ∀ k ≤ n + 1, pt k ∈ Set.Icc a b := fun k hk ↦ by
      have hdiv_nn : 0 ≤ (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg k) hpos.le) (by positivity)
      refine ⟨by dsimp [pt]; linarith, ?_⟩
      dsimp only [pt]
      have hk' : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have hdiv : (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hpt_mono : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k ↦ by
      dsimp only [pt]
      have : (k : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        push_cast; nlinarith
      linarith
    have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = (b - a) / ((n + 1 : ℕ) : ℝ) := fun k ↦ by
      dsimp only [pt]; push_cast; ring
    have hpt_0 : pt 0 = a := by simp [pt]
    have hpt_end : pt (n + 1) = b := by dsimp only [pt]; field_simp; ring
    have hint_k : ∀ k : Fin (n + 1), IntervalIntegrable f volume (pt k) (pt (k + 1)) := fun k ↦
      (hf.mono (Set.Icc_subset_Icc (hpt_mem k (by omega)).1
        (hpt_mem (k + 1) (by omega)).2)).intervalIntegrable_of_Icc (hpt_mono k)
    have hsplit : ∫ r in a..b, f r = ∑ k : Fin (n + 1), ∫ r in pt k..pt (k + 1), f r := by
      rw [← hpt_0, ← hpt_end, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ r in pt k..pt (k + 1), f r)]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        hint_k ⟨k, hk⟩).symm
    have hstep_lt : (b - a) / ((n + 1 : ℕ) : ℝ) < δ := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : 1 / ((n : ℝ) + 1) < δ / (b - a) := h1.trans_lt hN
      have h3 := (lt_div_iff₀ hpos).mp h2
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, div_lt_iff₀ (by positivity)]
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at h3
      linarith
    rw [Real.dist_eq, hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ k : Fin (n + 1),
        |(b - a) / ((n + 1 : ℕ) : ℝ) * f (pt k) - ∫ r in pt k..pt (k + 1), f r| ≤
          (ε / (2 * (b - a))) * ((b - a) / ((n + 1 : ℕ) : ℝ)) := by
      intro k
      have hconst : (b - a) / ((n + 1 : ℕ) : ℝ) * f (pt k) =
          ∫ _ in pt k..pt (k + 1), f (pt k) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hpt_step k]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_k k)]
      refine (intervalIntegral.abs_integral_le_integral_abs (hpt_mono k)).trans ?_
      have hmono := intervalIntegral.integral_mono_on (hpt_mono k)
        (intervalIntegrable_const.sub (hint_k k) |>.abs) intervalIntegrable_const
        (fun r hr ↦ by
          have hr_ab : r ∈ Set.Icc a b :=
            ⟨(hpt_mem k (by omega)).1.trans hr.1, hr.2.trans (hpt_mem (k + 1) (by omega)).2⟩
          have hdist : dist (pt k) r < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1), neg_sub]
            exact (sub_le_sub_right hr.2 (pt k)).trans_lt (by rwa [hpt_step k])
          exact (hδ_spec (pt k) (hpt_mem k (by omega)) r hr_ab hdist).le)
      rw [intervalIntegral.integral_const, smul_eq_mul, hpt_step k] at hmono
      linarith
    calc |∑ k : Fin (n + 1), ((b - a) / ((n + 1 : ℕ) : ℝ) * f (pt k) -
            ∫ r in pt k..pt (k + 1), f r)|
        ≤ ∑ k : Fin (n + 1), |(b - a) / ((n + 1 : ℕ) : ℝ) * f (pt k) -
            ∫ r in pt k..pt (k + 1), f r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (n + 1), (ε / (2 * (b - a))) * ((b - a) / ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ < ε := half_lt_self hε
  · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
    subst heq
    simp

/-- Continuity of expectation under `L²` convergence on a probability space. -/
theorem tendsto_integral_of_tendsto_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 P) (hY : MemLp Y 2 P)
    (htend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω - Y ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend)
  have hsub : (∫ ω, X n ω ∂P) - (∫ ω, Y ω ∂P) = ∫ ω, (X n ω - Y ω) ∂P :=
    (integral_sub ((hX n).integrable one_le_two) (hY.integrable one_le_two)).symm
  rw [hsub]
  calc ‖∫ ω, (X n ω - Y ω) ∂P‖ ≤ ∫ ω, ‖X n ω - Y ω‖ ∂P := norm_integral_le_integral_norm _
    _ = (ENNReal.ofReal (∫ ω, ‖X n ω - Y ω‖ ∂P)).toReal :=
        (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).symm
    _ ≤ (eLpNorm (fun ω ↦ X n ω - Y ω) 2 P).toReal := by
        refine ENNReal.toReal_mono ((hX n).sub hY).ne ?_
        have hint : Integrable (fun ω ↦ X n ω - Y ω) P :=
          ((hX n).integrable one_le_two).sub (hY.integrable one_le_two)
        rw [ofReal_integral_norm_eq_lintegral_eNorm hint,
          ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
        exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two

/-- Continuity of the `L²` inner product under `L²` convergence. -/
theorem tendsto_integral_mul_of_tendsto_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X₁ X₂ : ℕ → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (hX₁ : ∀ n, MemLp (X₁ n) 2 P) (hX₂ : ∀ n, MemLp (X₂ n) 2 P)
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (ht₁ : Tendsto (fun n ↦ eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P) atTop (𝓝 0))
    (ht₂ : Tendsto (fun n ↦ eLpNorm (fun ω ↦ X₂ n ω - Y₂ ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, X₁ n ω * X₂ n ω ∂P) atTop (𝓝 (∫ ω, Y₁ ω * Y₂ ω ∂P)) := by
  have hcs : ∀ (f g : Ω → ℝ), MemLp f 2 P → MemLp g 2 P →
      ∫ ω, ‖f ω * g ω‖ ∂P ≤ (eLpNorm f 2 P).toReal * (eLpNorm g 2 P).toReal := by
    intro f g hf hg
    have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have h1 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (h2.symm ▸ hf) (h2.symm ▸ hg)
    have heq : ∀ (h : Ω → ℝ), MemLp h 2 P →
        (∫ ω, ‖h ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = (eLpNorm h 2 P).toReal := fun h hh ↦ by
      have h' := hh.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
      rw [h', ENNReal.toReal_ofReal (by positivity)]
      simp [one_div]
    simp_rw [norm_mul]
    rwa [heq f hf, heq g hg] at h1
  have hbd_X₁ : ∀ n, (eLpNorm (X₁ n) 2 P).toReal ≤
      (eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P).toReal + (eLpNorm Y₁ 2 P).toReal := by
    intro n
    have htri : eLpNorm (X₁ n) 2 P ≤ eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P + eLpNorm Y₁ 2 P := by
      simpa [Pi.add_def, sub_add_cancel] using
        eLpNorm_add_le (f := fun ω ↦ X₁ n ω - Y₁ ω) (g := Y₁) (p := 2) (μ := P) one_le_two
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨((hX₁ n).sub hY₁).ne, hY₁.ne⟩)
      htri).trans_eq (ENNReal.toReal_add ((hX₁ n).sub hY₁).ne hY₁.ne)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun n ↦
      ((eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P).toReal + (eLpNorm Y₁ 2 P).toReal) *
        (eLpNorm (fun ω ↦ X₂ n ω - Y₂ ω) 2 P).toReal +
      (eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P).toReal * (eLpNorm Y₂ 2 P).toReal) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht₁
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht₂
    simp only [ENNReal.toReal_zero] at h1 h2
    simpa using ((h1.add tendsto_const_nhds).mul h2).add (h1.mul tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hupper
  have hsub : (∫ ω, X₁ n ω * X₂ n ω ∂P) - (∫ ω, Y₁ ω * Y₂ ω ∂P) =
      ∫ ω, (X₁ n ω * (X₂ n ω - Y₂ ω) + (X₁ n ω - Y₁ ω) * Y₂ ω) ∂P := by
    have h1 : Integrable (fun ω ↦ X₁ n ω * X₂ n ω) P := (hX₁ n).integrable_mul (hX₂ n)
    have h2 : Integrable (fun ω ↦ Y₁ ω * Y₂ ω) P := hY₁.integrable_mul hY₂
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  rw [hsub]
  calc ‖∫ ω, (X₁ n ω * (X₂ n ω - Y₂ ω) + (X₁ n ω - Y₁ ω) * Y₂ ω) ∂P‖
      ≤ ∫ ω, ‖X₁ n ω * (X₂ n ω - Y₂ ω) + (X₁ n ω - Y₁ ω) * Y₂ ω‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (‖X₁ n ω * (X₂ n ω - Y₂ ω)‖ + ‖(X₁ n ω - Y₁ ω) * Y₂ ω‖) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hX₁ n).integrable_mul ((hX₂ n).sub hY₂)).norm.add
            ((((hX₁ n).sub hY₁).integrable_mul hY₂).norm))
          (Filter.Eventually.of_forall fun _ ↦ norm_add_le _ _)
    _ = (∫ ω, ‖X₁ n ω * (X₂ n ω - Y₂ ω)‖ ∂P) + (∫ ω, ‖(X₁ n ω - Y₁ ω) * Y₂ ω‖ ∂P) :=
        integral_add ((hX₁ n).integrable_mul ((hX₂ n).sub hY₂)).norm
          (((hX₁ n).sub hY₁).integrable_mul hY₂).norm
    _ ≤ (eLpNorm (X₁ n) 2 P).toReal * (eLpNorm (fun ω ↦ X₂ n ω - Y₂ ω) 2 P).toReal +
          (eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P).toReal * (eLpNorm Y₂ 2 P).toReal :=
        add_le_add (hcs _ _ (hX₁ n) ((hX₂ n).sub hY₂)) (hcs _ _ ((hX₁ n).sub hY₁) hY₂)
    _ ≤ ((eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P).toReal + (eLpNorm Y₁ 2 P).toReal) *
          (eLpNorm (fun ω ↦ X₂ n ω - Y₂ ω) 2 P).toReal +
        (eLpNorm (fun ω ↦ X₁ n ω - Y₁ ω) 2 P).toReal * (eLpNorm Y₂ 2 P).toReal := by
        gcongr
        exact hbd_X₁ n

/-- Coordinate-sum upper bound on the `L²` norm of a `Fin k → ℝ`-valued random vector. -/
theorem eLpNorm_pi_le_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : ℕ} {f : Ω → Fin k → ℝ} (hf : ∀ i, AEStronglyMeasurable (fun ω ↦ f ω i) P) :
    eLpNorm f 2 P ≤ ∑ i : Fin k, eLpNorm (fun ω ↦ f ω i) 2 P := by
  have hmeas : AEStronglyMeasurable f P :=
    (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aemeasurable).aestronglyMeasurable
  calc eLpNorm f 2 P
      ≤ eLpNorm (fun ω ↦ ∑ i : Fin k, |f ω i|) 2 P := by
        refine eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
          pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        intro i
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f ω j)) (Finset.mem_univ i)
    _ ≤ ∑ i : Fin k, eLpNorm (fun ω ↦ |f ω i|) 2 P := by
        have hsum_fn : (fun ω ↦ ∑ i : Fin k, |f ω i|) = ∑ i : Fin k, (fun ω ↦ |f ω i|) := by
          ext ω; simp
        rw [hsum_fn]
        exact eLpNorm_sum_le one_le_two
    _ = ∑ i : Fin k, eLpNorm (fun ω ↦ f ω i) 2 P :=
        Finset.sum_congr rfl fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using
            eLpNorm_norm (f := fun ω ↦ f ω i) (p := 2) (μ := P) (hf i)

/-- `L²` convergence of uniform left Riemann sums to the pathwise interval integral for any
jointly measurable continuous-path `L²` process with linear variance increments. -/
theorem tendsto_L2_leftRiemannSum_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T)
    (a b : Set.Icc (0 : ℝ) T) (hab : a ≤ b)
    (f : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hf_cont : ∀ ω, Continuous (fun t ↦ f t ω))
    (hf_joint : Measurable (Function.uncurry f))
    (hf_mem : ∀ t, MemLp (f t) 2 P)
    {C : ℝ} (hC : 0 ≤ C)
    (hf_inc : ∀ s t : Set.Icc (0 : ℝ) T, ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |(s : ℝ) - (t : ℝ)|) :
    let pt : ∀ (n : ℕ), Fin (n + 1) → Set.Icc (0 : ℝ) T := fun n k ↦
      ⟨(a : ℝ) + ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ),
        a.2.1.trans (by
          have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
          linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (k : ℕ)) hba)
            (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]),
        (by
          have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
          have hk : ((k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
          have hdiv : ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
              (b : ℝ) - (a : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith [b.2.2])⟩
    let J : Ω → ℝ := fun ω ↦ ∫ r in (a : ℝ)..(b : ℝ), Set.IccExtend hT.le (fun u ↦ f u ω) r
    let R : ℕ → Ω → ℝ := fun n ω ↦
      (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), f (pt n k) ω
    Measurable J ∧ MemLp J 2 P ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ R n ω - J ω) 2 P) atTop (𝓝 0) := by
  intro pt J R
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have hmeas_t : ∀ t : Set.Icc (0 : ℝ) T, Measurable (f t) := fun t ↦
    hf_joint.comp (measurable_const.prodMk measurable_id)
  have hR_meas : ∀ n, Measurable (R n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ hmeas_t (pt n k))
  have hR_mem : ∀ n, MemLp (R n) 2 P := fun n ↦
    (memLp_finset_sum_real Finset.univ fun k _ ↦ hf_mem (pt n k)).const_mul _
  have hJ_lim : ∀ ω, Tendsto (fun n ↦ R n ω) atTop (𝓝 (J ω)) := by
    intro ω
    have hcont : ContinuousOn (Set.IccExtend hT.le (fun u ↦ f u ω)) (Set.Icc (a : ℝ) (b : ℝ)) :=
      ((hf_cont ω).comp continuous_projIcc).continuousOn
    refine (tendsto_leftRiemannSum_continuousOn hab hcont).congr fun n ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Set.IccExtend_of_mem hT.le (fun u ↦ f u ω) (pt n k).2
  have hJ_meas : Measurable J :=
    measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr hJ_lim)
  have hbound_n : ∀ n : ℕ,
      eLpNorm (fun ω ↦ R n ω - J ω) 2 P ≤
        ENNReal.ofReal (((b : ℝ) - (a : ℝ)) ^ 2 * C *
          (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 2) := by
    intro n
    let q : ℕ → ℝ := fun k ↦ (a : ℝ) + (k : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)
    have hq_mem : ∀ k ≤ n + 1, q k ∈ Set.Icc (0 : ℝ) T := fun k hk ↦ by
      have hdiv_nn : 0 ≤ (k : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg k) hba) (by positivity)
      refine ⟨a.2.1.trans (by dsimp [q]; linarith), ?_⟩
      have hk' : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have hdiv : (k : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith [b.2.2]
    have hq_mono : ∀ k : ℕ, q k ≤ q (k + 1) := fun k ↦ by
      dsimp only [q]
      have : (k : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        push_cast; nlinarith
      linarith
    have hq_step : ∀ k : ℕ, q (k + 1) - q k = ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
      fun k ↦ by dsimp only [q]; push_cast; ring
    have hq_0 : q 0 = (a : ℝ) := by simp [q]
    have hq_end : q (n + 1) = (b : ℝ) := by dsimp only [q]; field_simp; ring
    have hpt_val : ∀ k : Fin (n + 1), (pt n k : ℝ) = q k := fun _ ↦ rfl
    have hpw : ∀ ω, (R n ω - J ω) ^ 2 ≤ ((b : ℝ) - (a : ℝ)) *
        ∑ k : Fin (n + 1), ∫ r in q k..q (k + 1),
          (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2 := by
      intro ω
      have hg_cont : Continuous (Set.IccExtend hT.le (fun u ↦ f u ω)) :=
        (hf_cont ω).comp continuous_projIcc
      have hsplit : J ω = ∑ k : Fin (n + 1),
          ∫ r in q k..q (k + 1), Set.IccExtend hT.le (fun u ↦ f u ω) r := by
        change ∫ r in (a : ℝ)..(b : ℝ), Set.IccExtend hT.le (fun u ↦ f u ω) r = _
        rw [← hq_0, ← hq_end,
          Fin.sum_univ_eq_sum_range
            (fun k ↦ ∫ r in q k..q (k + 1), Set.IccExtend hT.le (fun u ↦ f u ω) r)]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
          hg_cont.intervalIntegrable _ _).symm
      have hdiff_eq : R n ω - J ω = ∑ k : Fin (n + 1),
          ∫ r in q k..q (k + 1), (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) := by
        rw [hsplit]
        dsimp only [R]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconst : (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) * f (pt n k) ω =
            ∫ _ in q k..q (k + 1), f (pt n k) ω := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hq_step k]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _)]
      rw [hdiff_eq]
      have hcs1 : (∑ k : Fin (n + 1),
            ∫ r in q k..q (k + 1), (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r)) ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) * ∑ k : Fin (n + 1),
            (∫ r in q k..q (k + 1),
              (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r)) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
          (fun _ ↦ (1 : ℝ))
          (fun k ↦ ∫ r in q k..q (k + 1), (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r))
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
      have hcs2 : ∀ k : Fin (n + 1),
          (∫ r in q k..q (k + 1), (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r)) ^ 2 ≤
            (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
              ∫ r in q k..q (k + 1),
                (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2 := fun k ↦ by
        have h := sq_intervalIntegral_le (hq_mono k)
          (g := fun r ↦ f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r)
          (continuous_const.sub hg_cont).continuousOn
        rwa [hq_step k] at h
      calc (∑ k : Fin (n + 1), ∫ r in q k..q (k + 1),
              (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r)) ^ 2
          ≤ ((n + 1 : ℕ) : ℝ) * ∑ k : Fin (n + 1),
              (∫ r in q k..q (k + 1),
                (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r)) ^ 2 := hcs1
        _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ k : Fin (n + 1),
              ((((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
                ∫ r in q k..q (k + 1),
                  (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2) := by
              gcongr with k _
              exact hcs2 k
        _ = ((b : ℝ) - (a : ℝ)) * ∑ k : Fin (n + 1),
              ∫ r in q k..q (k + 1),
                (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2 := by
              rw [← Finset.mul_sum, ← mul_assoc]
              congr 1
              field_simp
    have hmeas_diff : AEStronglyMeasurable (fun ω ↦ R n ω - J ω) P :=
      ((hR_meas n).sub hJ_meas).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas_diff]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hjoint_k : ∀ k : Fin (n + 1), Measurable (Function.uncurry fun (ω : Ω) (r : ℝ) ↦
        ENNReal.ofReal ((f (pt n k) ω - f (Set.projIcc 0 T hT.le r) ω) ^ 2)) := fun k ↦ by
      refine ENNReal.measurable_ofReal.comp ?_
      have hm1 : Measurable (fun p : Ω × ℝ ↦ f (pt n k) p.1) :=
        (hmeas_t (pt n k)).comp measurable_fst
      have hproj_meas : Measurable (Set.projIcc (0 : ℝ) T hT.le) :=
        (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le)).measurable
      have hm2 : Measurable (fun p : Ω × ℝ ↦ f (Set.projIcc 0 T hT.le p.2) p.1) :=
        hf_joint.comp ((hproj_meas.comp measurable_snd).prodMk measurable_fst)
      exact (hm1.sub hm2).pow_const 2
    have hrew_ω : ∀ (k : Fin (n + 1)) (ω : Ω),
        ENNReal.ofReal (∫ r in q k..q (k + 1),
            (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2) =
          ∫⁻ r in Set.Ioc (q k) (q (k + 1)),
            ENNReal.ofReal ((f (pt n k) ω - f (Set.projIcc 0 T hT.le r) ω) ^ 2) := fun k ω ↦ by
      rw [intervalIntegral.integral_of_le (hq_mono k)]
      have hint : Integrable (fun r ↦ (f (pt n k) ω - f (Set.projIcc 0 T hT.le r) ω) ^ 2)
          (volume.restrict (Set.Ioc (q k) (q (k + 1)))) :=
        ((continuous_const.sub ((hf_cont ω).comp continuous_projIcc)).pow
          2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      exact ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hlint_term : ∀ k : Fin (n + 1),
        ∫⁻ ω, ENNReal.ofReal (∫ r in q k..q (k + 1),
            (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2) ∂P ≤
          ENNReal.ofReal (C * (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
      intro k
      simp_rw [hrew_ω k]
      rw [lintegral_lintegral_swap (hjoint_k k).aemeasurable]
      have hinner : ∀ r ∈ Set.Ioc (q k) (q (k + 1)),
          ∫⁻ ω, ENNReal.ofReal ((f (pt n k) ω - f (Set.projIcc 0 T hT.le r) ω) ^ 2) ∂P ≤
            ENNReal.ofReal (C * (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) := by
        intro r hr
        have hr_mem : r ∈ Set.Icc (0 : ℝ) T :=
          ⟨(hq_mem k (by omega)).1.trans hr.1.le, hr.2.trans (hq_mem (k + 1) (by omega)).2⟩
        rw [Set.projIcc_of_mem hT.le hr_mem]
        have hint_ω : Integrable (fun ω ↦ (f (pt n k) ω - f ⟨r, hr_mem⟩ ω) ^ 2) P :=
          ((hf_mem (pt n k)).sub (hf_mem ⟨r, hr_mem⟩)).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hint_ω
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((hf_inc (pt n k) ⟨r, hr_mem⟩).trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [hpt_val k, abs_of_nonpos (sub_nonpos.mpr hr.1.le), neg_sub]
        exact (sub_le_sub_right hr.2 (q k)).trans_eq (hq_step k)
      calc ∫⁻ r in Set.Ioc (q k) (q (k + 1)),
              ∫⁻ ω, ENNReal.ofReal ((f (pt n k) ω - f (Set.projIcc 0 T hT.le r) ω) ^ 2) ∂P
          ≤ ∫⁻ _ in Set.Ioc (q k) (q (k + 1)),
              ENNReal.ofReal (C * (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) :=
            setLIntegral_mono' measurableSet_Ioc hinner
        _ = ENNReal.ofReal (C * (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) *
              volume (Set.Ioc (q k) (q (k + 1))) := setLIntegral_const _ _
        _ = ENNReal.ofReal (C * (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
            rw [Real.volume_Ioc, hq_step k, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hstep_meas : ∀ k : Fin (n + 1), Measurable (fun ω ↦
        ENNReal.ofReal (∫ r in q k..q (k + 1),
          (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2)) := fun k ↦ by
      have hrew : (fun ω ↦ ENNReal.ofReal (∫ r in q k..q (k + 1),
            (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2)) =
          fun ω ↦ ∫⁻ r in Set.Ioc (q k) (q (k + 1)),
            ENNReal.ofReal ((f (pt n k) ω - f (Set.projIcc 0 T hT.le r) ω) ^ 2) :=
        funext (hrew_ω k)
      rw [hrew]
      exact (hjoint_k k).lintegral_prod_right'
    have hlint_sum : ∀ s : Finset (Fin (n + 1)),
        ∫⁻ ω, (∑ k ∈ s, ENNReal.ofReal (∫ r in q k..q (k + 1),
            (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2)) ∂P =
          ∑ k ∈ s, ∫⁻ ω, ENNReal.ofReal (∫ r in q k..q (k + 1),
            (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2) ∂P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k₀ s hk₀ ih =>
        simp_rw [Finset.sum_insert hk₀]
        rw [lintegral_add_left (hstep_meas k₀), ih]
    calc ∫⁻ ω, ‖R n ω - J ω‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((b : ℝ) - (a : ℝ)) *
            ∑ k : Fin (n + 1), ENNReal.ofReal (∫ r in q k..q (k + 1),
              (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
            show |R n ω - J ω| ^ (2 : ℝ) = (R n ω - J ω) ^ 2 by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]
          have hnn_k : ∀ k : Fin (n + 1), 0 ≤ ∫ r in q k..q (k + 1),
              (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2 := fun k ↦
            intervalIntegral.integral_nonneg (hq_mono k) fun _ _ ↦ sq_nonneg _
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnn_k k), ← ENNReal.ofReal_mul hba]
          exact ENNReal.ofReal_le_ofReal (hpw ω)
      _ = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) *
            ∑ k : Fin (n + 1), ∫⁻ ω, ENNReal.ofReal (∫ r in q k..q (k + 1),
              (f (pt n k) ω - Set.IccExtend hT.le (fun u ↦ f u ω) r) ^ 2) ∂P := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_sum Finset.univ]
      _ ≤ ENNReal.ofReal ((b : ℝ) - (a : ℝ)) *
            ∑ _k : Fin (n + 1),
              ENNReal.ofReal (C * (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
          gcongr with k _
          exact hlint_term k
      _ = ENNReal.ofReal (((b : ℝ) - (a : ℝ)) ^ 2 * C *
            (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast (n + 1),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hba]
          congr 1
          field_simp
  have hJ_mem : MemLp J 2 P := by
    have hdiff_mem : MemLp (fun ω ↦ R 0 ω - J ω) 2 P :=
      lt_of_le_of_lt (hbound_n 0)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    have hrew : J = fun ω ↦ R 0 ω - (R 0 ω - J ω) := by ext ω; ring
    rw [hrew]
    exact (hR_mem 0).sub hdiff_mem
  refine ⟨hJ_meas, hJ_mem, ?_⟩
  have hupper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((b : ℝ) - (a : ℝ)) ^ 2 * C *
      (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((b : ℝ) - (a : ℝ)) ^ 2 * C *
        (((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hdiv := (tendsto_const_div_atTop_nhds_zero_nat ((b : ℝ) - (a : ℝ))).comp
        (tendsto_add_atTop_nat 1)
      simpa using hdiv.const_mul (((b : ℝ) - (a : ℝ)) ^ 2 * C)
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simp only [ENNReal.ofReal_zero] at h1
    have h2 := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0 |>.comp h1
    rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h2
    exact h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
    hbound_n

end PaperLib.ProbabilityTheory.SkorokhodRiemann
