module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import PaperLib.Probability.JumpDirichletHeatKernel.BrownianBallMoments
import PaperLib.Probability.JumpDirichletHeatKernel.BrownianPathMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Brownian Euclidean Lévy Maximal Tail and Almost-Sure Path Continuity

Under standard Lean axioms, sample-path regularity for the Brownian ($\alpha = 2$) specialization
of
`ProbabilityTheory.IsIsotropicStableExitProcess` on $\mathbb{R}^d$ ($d \ge 1$):

* reflection-symmetry half-space bound and finite-grid coordinate-free Lévy maximal inequality,
* right-continuity exhaustion yielding the continuous-time Euclidean maximal tail bound
  $\mathbb{P}_x(\exists s \in [0, h],\, \|X_s - x\| > a) \le
  \mathrm{ofReal}(2 \cdot 2^{d/2} \exp(-a^2 / (4 h)))$,
* dyadic Gaussian increment Borel–Cantelli chaining proving almost-sure sample-path continuity
  on $[0, \infty)$.

## Main declarations

* `ProbabilityTheory.IsIsotropicStableExitProcess.prob_exists_norm_sub_gt_le`: Euclidean Lévy
  maximal tail bound on $[0, h]$.
* `ProbabilityTheory.IsIsotropicStableExitProcess.ae_continuousOn_Ici`: almost-sure sample-path
  continuity on $[0, \infty)$ for Brownian ($\alpha = 2$) exit-time processes.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 2. Euclidean Lévy Maximal Inequality and Almost-Sure Continuity -/

section MaximalAndContinuity

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private lemma reflection_half_prob
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) (x u : EuclideanSpace ℝ (Fin d)) :
    (2 : ℝ≥0∞)⁻¹ ≤ ∫⁻ y in {y | ‖u - x‖ ≤ ‖y - x‖}, ENNReal.ofReal (p dt u y) := by
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖u - x‖ ≤ ‖y - x‖}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  let T : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).trans
      (MeasurableEquiv.addRight ((2 : ℝ) • u))
  have hT_mp : MeasurePreserving T volume volume :=
    (measurePreserving_add_right volume ((2 : ℝ) • u)).comp
      (Measure.measurePreserving_neg volume)
  have hT_p : ∀ y : EuclideanSpace ℝ (Fin d), p dt u (T y) = p dt u y := fun y ↦ by
    change p dt u (-y + (2 : ℝ) • u) = p dt u y
    have h1 : p dt (-u + (2 : ℝ) • u) (-y + (2 : ℝ) • u) = p dt (-u) (-y) :=
      hsys.translate hdt (-u) (-y) ((2 : ℝ) • u)
    have h2 : -u + (2 : ℝ) • u = u := by module
    rw [h2] at h1
    rw [h1]
    exact hsys.linearIsometryEquiv hdt (LinearIsometryEquiv.neg ℝ) u y
  have hcov : S ∪ T ⁻¹' S = Set.univ := by
    ext y; simp only [mem_union, mem_preimage, mem_univ, iff_true, S, mem_ofPred_eq]
    by_contra h
    push Not at h
    have hsum : (y - x) + (T y - x) = (2 : ℝ) • (u - x) := by
      change (y - x) + ((-y + (2 : ℝ) • u) - x) = (2 : ℝ) • (u - x)
      module
    have htri : 2 * ‖u - x‖ ≤ ‖y - x‖ + ‖T y - x‖ := by
      calc 2 * ‖u - x‖ = ‖(2 : ℝ) • (u - x)‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = ‖(y - x) + (T y - x)‖ := by rw [hsum]
        _ ≤ ‖y - x‖ + ‖T y - x‖ := norm_add_le _ _
    linarith [h.1, h.2]
  have hT_eq : ∫⁻ y in T ⁻¹' S, ENNReal.ofReal (p dt u y) =
      ∫⁻ y in S, ENNReal.ofReal (p dt u y) := by
    calc ∫⁻ y in T ⁻¹' S, ENNReal.ofReal (p dt u y)
        = ∫⁻ y in T ⁻¹' S, ENNReal.ofReal (p dt u (T y)) :=
          lintegral_congr fun y ↦ by rw [hT_p y]
      _ = ∫⁻ y in S, ENNReal.ofReal (p dt u y) :=
          hT_mp.setLIntegral_comp_preimage_emb T.measurableEmbedding
            (fun y ↦ ENNReal.ofReal (p dt u y)) S
  have h1 : (1 : ℝ≥0∞) ≤ 2 * ∫⁻ y in S, ENNReal.ofReal (p dt u y) := by
    calc (1 : ℝ≥0∞) = ∫⁻ y, ENNReal.ofReal (p dt u y) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hp_amb.integrable hdt u)
            (ae_of_all _ fun y ↦ hp_amb.nonneg hdt u y), ← setIntegral_univ, ← survivalProb_apply,
            hsys.killedFamily.conservative hdt u, ENNReal.ofReal_one]
      _ = ∫⁻ y in S ∪ T ⁻¹' S, ENNReal.ofReal (p dt u y) := by rw [hcov, Measure.restrict_univ]
      _ ≤ (∫⁻ y in S, ENNReal.ofReal (p dt u y)) +
            (∫⁻ y in T ⁻¹' S, ENNReal.ofReal (p dt u y)) := lintegral_union_le _ _ _
      _ = 2 * ∫⁻ y in S, ENNReal.ofReal (p dt u y) := by rw [hT_eq, two_mul]
  calc (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ∫⁻ y in S, ENNReal.ofReal (p dt u y)) := mul_le_mul_right h1 _
    _ = ∫⁻ y in S, ENNReal.ofReal (p dt u y) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma levy_grid_max_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht_mono : StrictMono t)
    {a : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    (prob x) {ω | ∃ k : Fin (n + 1), a ≤ ‖X (t k) ω - x‖} ≤
      2 * (prob x) {ω | a ≤ ‖X (t (Fin.last n)) ω - x‖} := by
  let h : ℝ := t (Fin.last n)
  let B : Set (EuclideanSpace ℝ (Fin d)) := {y | a ≤ ‖y - x‖}
  have hB : MeasurableSet B :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  let E : Fin (n + 1) → Set Ω := fun k ↦
    {ω | (∀ j : Fin (n + 1), j < k → ‖X (t j) ω - x‖ < a) ∧ a ≤ ‖X (t k) ω - x‖}
  have ht_nonneg : ∀ k : Fin (n + 1), 0 ≤ t k := fun k ↦
    ht0.trans (ht_mono.monotone (Fin.zero_le k))
  have hE_past : ∀ k : Fin (n + 1), MeasurableSet[pathPastSigma X (t k)] (E k) := fun k ↦ by
    have h1 : MeasurableSet[pathPastSigma X (t k)]
        {ω | ∀ j : Fin (n + 1), j < k → ‖X (t j) ω - x‖ < a} := by
      have heq : {ω | ∀ j : Fin (n + 1), j < k → ‖X (t j) ω - x‖ < a} =
          ⋂ j : {j : Fin (n + 1) // j < k}, X (t j.1) ⁻¹' {y | ‖y - x‖ < a} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        measurable_X_pathPastSigma (ht_nonneg j.1) (ht_mono.monotone j.2.le)
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    exact h1.inter (measurable_X_pathPastSigma (ht_nonneg k) le_rfl hB)
  have hE_meas : ∀ k : Fin (n + 1), MeasurableSet (E k) := fun k ↦
    pathPastSigma_le hsys (t k) (E k) (hE_past k)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro ω hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact not_lt.mpr hj.2 (hk.1 j hlt)
    · exact not_lt.mpr hk.2 (hj.1 k hgt)
  have hE_union : (⋃ k : Fin (n + 1), E k) = {ω | ∃ k : Fin (n + 1), a ≤ ‖X (t k) ω - x‖} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
    · intro ⟨k, hk⟩
      classical
      let Sfin : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ a ≤ ‖X (t j) ω - x‖
      have hne : Sfin.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ := Sfin.min' hne
      have hk₀ : k₀ ∈ Sfin := Finset.min'_mem Sfin hne
      refine ⟨k₀, fun j hj ↦ ?_, (Finset.mem_filter.mp hk₀).2⟩
      by_contra hle
      push Not at hle
      have hj_mem : j ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      exact not_le.mpr hj (Finset.min'_le Sfin j hj_mem)
  have hstep : ∀ k : Fin (n + 1),
      (2 : ℝ≥0∞)⁻¹ * (prob x) (E k) ≤ (prob x) (E k ∩ {ω | a ≤ ‖X h ω - x‖}) := fun k ↦ by
    by_cases hlast : k = Fin.last n
    · subst hlast
      have hsub : E (Fin.last n) ⊆ E (Fin.last n) ∩ {ω | a ≤ ‖X h ω - x‖} :=
        fun ω hω ↦ ⟨hω, hω.2⟩
      calc (2 : ℝ≥0∞)⁻¹ * (prob x) (E (Fin.last n))
          ≤ 1 * (prob x) (E (Fin.last n)) :=
            mul_le_mul_left (ENNReal.inv_le_one.mpr (by norm_num)) _
        _ = (prob x) (E (Fin.last n)) := one_mul _
        _ ≤ (prob x) (E (Fin.last n) ∩ {ω | a ≤ ‖X h ω - x‖}) := measure_mono hsub
    · have hk_lt : k < Fin.last n := lt_of_le_of_ne (Fin.le_last k) hlast
      have hdt : 0 < h - t k := sub_pos.mpr (ht_mono hk_lt)
      let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        {q | ‖q.1 - x‖ ≤ ‖q.2 - x‖}
      have hS : MeasurableSet S :=
        (isClosed_le (continuous_fst.sub continuous_const).norm
          (continuous_snd.sub continuous_const).norm).measurableSet
      have hsub : E k ∩ {ω | (X (t k) ω, X (t k + (h - t k)) ω) ∈ S} ⊆
          E k ∩ {ω | a ≤ ‖X h ω - x‖} := fun ω ⟨hωE, hωS⟩ ↦ by
        refine ⟨hωE, hωE.2.trans ?_⟩
        simpa [S, add_sub_cancel] using hωS
      calc (2 : ℝ≥0∞)⁻¹ * (prob x) (E k)
          = ∫⁻ _ in E k, (2 : ℝ≥0∞)⁻¹ ∂(prob x) := (setLIntegral_const (E k) _).symm
        _ ≤ ∫⁻ ω in E k, (∫⁻ y in {y | (X (t k) ω, y) ∈ S},
              ENNReal.ofReal (p (h - t k) (X (t k) ω) y)) ∂(prob x) :=
            lintegral_mono fun ω ↦ reflection_half_prob hsys hdt x (X (t k) ω)
        _ = (prob x) (E k ∩ {ω | (X (t k) ω, X (t k + (h - t k)) ω) ∈ S}) :=
            (hsys.markov_pathPastSigma_pair (ht_nonneg k) hdt (hE_past k) hS x).symm
        _ ≤ (prob x) (E k ∩ {ω | a ≤ ‖X h ω - x‖}) := measure_mono hsub
  have hsum_le : (2 : ℝ≥0∞)⁻¹ * (prob x) (⋃ k : Fin (n + 1), E k) ≤
      (prob x) {ω | a ≤ ‖X h ω - x‖} := by
    rw [measure_iUnion hE_disj hE_meas, tsum_fintype, Finset.mul_sum]
    calc ∑ k : Fin (n + 1), (2 : ℝ≥0∞)⁻¹ * (prob x) (E k)
        ≤ ∑ k : Fin (n + 1), (prob x) (E k ∩ {ω | a ≤ ‖X h ω - x‖}) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (prob x) (⋃ k : Fin (n + 1), (E k ∩ {ω | a ≤ ‖X h ω - x‖})) := by
          have hdisj' : Pairwise (Function.onFun Disjoint fun k ↦
              E k ∩ {ω | a ≤ ‖X h ω - x‖}) :=
            hE_disj.mono fun _ _ hd ↦ hd.mono inter_subset_left inter_subset_left
          have hmeas' : ∀ k, MeasurableSet (E k ∩ {ω | a ≤ ‖X h ω - x‖}) :=
            fun k ↦ (hE_meas k).inter (hsys.measurable_X (ht_nonneg (Fin.last n)) hB)
          rw [measure_iUnion hdisj' hmeas', tsum_fintype]
      _ ≤ (prob x) {ω | a ≤ ‖X h ω - x‖} :=
          measure_mono (iUnion_subset fun _ ↦ inter_subset_right)
  rw [← hE_union]
  calc (prob x) (⋃ k : Fin (n + 1), E k)
      = 2 * ((2 : ℝ≥0∞)⁻¹ * (prob x) (⋃ k : Fin (n + 1), E k)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * (prob x) {ω | a ≤ ‖X h ω - x‖} := mul_le_mul_right hsum_le 2

/-- Coordinate-free Euclidean Lévy maximal tail inequality for Brownian ($\alpha = 2$) exit-time
processes: for all $h > 0$, $a \ge 0$, and $x \in \mathbb{R}^d$,
$\mathbb{P}_x(\exists s \in [0, h],\, \|X_s - x\| > a) \le
\mathrm{ofReal}(2 \cdot 2^{d / 2} \exp(-a^2 / (4 h)))$. -/
theorem IsIsotropicStableExitProcess.prob_exists_norm_sub_gt_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin d)) :
    (prob x) {ω | ∃ s ∈ Set.Icc (0 : ℝ) h, a < ‖X s ω - x‖} ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2 / (4 * h)))) := by
  have hp_eq : p = gaussianWholeSpaceKernel (d := d) := by
    rcases hsys.bochner_or_brownian with ⟨_, hp, _⟩ | ⟨hlt, _⟩
    · exact hp
    · linarith
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  let G : ℕ → Set Ω := fun m ↦
    {ω | ∃ k : Fin (2 ^ m + 1), a ≤ ‖X (((k : ℕ) : ℝ) * h / (2 : ℝ) ^ m) ω - x‖}
  have hG_mono : Monotone G := by
    intro m n hmn ω ⟨k, hk⟩
    have h2 : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
    let k' : Fin (2 ^ n + 1) := ⟨k.1 * 2 ^ (n - m), by
      have hk_le : k.1 ≤ 2 ^ m := Nat.lt_succ_iff.mp k.2
      have hmul : k.1 * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ hk_le
      omega⟩
    refine ⟨k', ?_⟩
    have htime : (((k' : ℕ) : ℝ) * h / (2 : ℝ) ^ n) = ((k : ℕ) : ℝ) * h / (2 : ℝ) ^ m := by
      have h2r : (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) = (2 : ℝ) ^ n := by exact_mod_cast h2
      have hpos : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
      have hposm : (2 : ℝ) ^ m ≠ 0 := by positivity
      simp only [k', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← h2r]
      field_simp [hpos, hposm]
    rwa [htime]
  have hsub_ae : ({ω | ∃ s ∈ Set.Icc (0 : ℝ) h, a < ‖X s ω - x‖} : Set Ω) ≤ᵐ[prob x]
      (⋃ m : ℕ, G m : Set Ω) := by
    filter_upwards [hsys.ae_start_rightCont x] with ω ⟨_, hrc⟩
    rintro ⟨s, ⟨hs0, hsh⟩, hsgt⟩
    rw [mem_iUnion]
    rcases eq_or_lt_of_le hsh with rfl | hslt
    · refine ⟨0, ⟨1, by omega⟩, ?_⟩
      simpa using hsgt.le
    · have hcont : ContinuousWithinAt (fun u ↦ ‖X u ω - x‖) (Ici s) s :=
        ((hrc s hs0).sub continuousWithinAt_const).norm
      have hnhds : {u | a < ‖X u ω - x‖} ∈ nhdsWithin s (Ici s) :=
        hcont.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hsgt)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      let ε : ℝ := min δ (h - s)
      have hε : 0 < ε := lt_min hδ_pos (sub_pos.mpr hslt)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, h / (2 : ℝ) ^ m < ε := by
        have htend : Tendsto (fun m : ℕ ↦ h * ((1 / 2 : ℝ) ^ m)) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul h
        obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
        refine ⟨m, ?_⟩
        simpa [div_eq_mul_inv, inv_pow] using hm
      let k : ℕ := ⌊(2 : ℝ) ^ m * s / h⌋₊ + 1
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hk_le : k ≤ 2 ^ m := by
        have hlt : (2 : ℝ) ^ m * s / h < (2 : ℝ) ^ m := by
          rw [div_lt_iff₀ hh]
          exact mul_lt_mul_of_pos_left hslt h2m_pos
        have hfl : ⌊(2 : ℝ) ^ m * s / h⌋₊ < 2 ^ m := by
          exact_mod_cast (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
        omega
      let u : ℝ := (k : ℝ) * h / (2 : ℝ) ^ m
      have hu_gt : s < u := by
        have hlt : (2 : ℝ) ^ m * s / h < (k : ℝ) := by
          simpa [k] using Nat.lt_floor_add_one ((2 : ℝ) ^ m * s / h)
        have h1 : (2 : ℝ) ^ m * s < (k : ℝ) * h := (div_lt_iff₀ hh).mp hlt
        exact (lt_div_iff₀ h2m_pos).mpr (by linarith)
      have hu_lt : u < s + δ := by
        have hfl : (⌊(2 : ℝ) ^ m * s / h⌋₊ : ℝ) ≤ (2 : ℝ) ^ m * s / h :=
          Nat.floor_le (by positivity)
        have h1 : u ≤ s + h / (2 : ℝ) ^ m := by
          have : u = (⌊(2 : ℝ) ^ m * s / h⌋₊ : ℝ) * h / (2 : ℝ) ^ m + h / (2 : ℝ) ^ m := by
            simp only [u, k, Nat.cast_add, Nat.cast_one]; ring
          rw [this]
          have h2 : (⌊(2 : ℝ) ^ m * s / h⌋₊ : ℝ) * h / (2 : ℝ) ^ m ≤ s := by
            rw [div_le_iff₀ h2m_pos]
            have := (mul_le_mul_of_nonneg_right hfl hh.le)
            rw [div_mul_cancel₀ _ hh.ne'] at this
            linarith
          linarith
        linarith [hm.trans_le (min_le_left δ (h - s))]
      have hu_mem : u ∈ Metric.ball s δ ∩ Ici s := by
        refine ⟨?_, hu_gt.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
        linarith
      exact ⟨m, ⟨k, Nat.lt_succ_of_le hk_le⟩, (hδ hu_mem).le⟩
  have htail : (prob x) {ω | a ≤ ‖X h ω - x‖} ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2 / (4 * h)))) := by
    have hB : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | a ≤ ‖y - x‖} :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    have hmk : (prob x) {ω | a ≤ ‖X h ω - x‖} =
        ∫⁻ ω, ENNReal.ofReal (∫ y in {y | a ≤ ‖y - x‖}, p h (X 0 ω) y) ∂(prob x) := by
      have h1 := hsys.markov_pathPastSigma le_rfl hh
        (MeasurableSet.univ : MeasurableSet[pathPastSigma X 0] Set.univ) hB x
      rw [univ_inter, zero_add, Measure.restrict_univ] at h1
      exact h1
    have hae : (fun ω ↦ ENNReal.ofReal (∫ y in {y | a ≤ ‖y - x‖}, p h (X 0 ω) y)) =ᵐ[prob x]
        fun _ ↦ ENNReal.ofReal (∫ y in {y | a ≤ ‖y - x‖}, p h x y) := by
      filter_upwards [hsys.ae_start_rightCont x] with ω hω
      rw [hω.1]
    rw [hmk, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, hp_eq]
    exact ENNReal.ofReal_le_ofReal (gaussianWholeSpaceKernel_tail_le hh ha x)
  calc (prob x) {ω | ∃ s ∈ Set.Icc (0 : ℝ) h, a < ‖X s ω - x‖}
      ≤ (prob x) (⋃ m : ℕ, G m) := measure_mono_ae hsub_ae
    _ = ⨆ m : ℕ, (prob x) (G m) := hG_mono.measure_iUnion
    _ ≤ 2 * (prob x) {ω | a ≤ ‖X h ω - x‖} := by
        refine iSup_le fun m ↦ ?_
        let t : Fin (2 ^ m + 1) → ℝ := fun k ↦ ((k : ℕ) : ℝ) * h / (2 : ℝ) ^ m
        have ht0 : 0 ≤ t 0 := by simp [t]
        have ht_mono : StrictMono t := fun i j hij ↦ by
          dsimp only [t]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh)
            (by positivity)
        have hlast : t (Fin.last (2 ^ m)) = h := by
          simp only [t, Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_div_cancel_left₀ h (by positivity)
        simpa [G, t, hlast] using levy_grid_max_le hsys t ht0 ht_mono (a := a) x
    _ ≤ 2 * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2 / (4 * h)))) :=
        mul_le_mul_right htail 2
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2 / (4 * h)))) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

private lemma dyadic_chain_bound {E : Type*} [SeminormedAddCommGroup E]
    (f : ℝ → E) {N M : ℕ}
    (hstep : ∀ m ≥ M, ∀ k < N * 2 ^ m,
      ‖f (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - f ((k : ℝ) / (2 : ℝ) ^ m)‖ ≤
        (2 : ℝ) ^ (-(m : ℝ) / 4)) :
    ∀ L : ℕ, ∀ m ≥ M, ∀ k < N * 2 ^ m, ∀ r ≤ 2 ^ L,
      ‖f (((k * 2 ^ L + r : ℕ) : ℝ) / (2 : ℝ) ^ (m + L)) - f ((k : ℝ) / (2 : ℝ) ^ m)‖ ≤
        ∑ i ∈ Finset.range (L + 1), (2 : ℝ) ^ (-((m + i : ℕ) : ℝ) / 4) := by
  intro L
  induction L with
  | zero =>
    intro m hm k hk r hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · simp only [pow_zero, mul_one, add_zero, sub_self, norm_zero]
      positivity
    · simpa using hstep m hm k hk
  | succ L ih =>
    intro m hm k hk r hr
    by_cases htop : r = 2 ^ (L + 1)
    · subst htop
      have htime : (((k * 2 ^ (L + 1) + 2 ^ (L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + (L + 1))) =
          ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
        push_cast
        rw [pow_add]
        have h1 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (L + 1) ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      rw [htime]
      calc ‖f (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - f ((k : ℝ) / (2 : ℝ) ^ m)‖
          ≤ (2 : ℝ) ^ (-(m : ℝ) / 4) := hstep m hm k hk
        _ ≤ ∑ i ∈ Finset.range (L + 2), (2 : ℝ) ^ (-((m + i : ℕ) : ℝ) / 4) := by
            have h0 : (0 : ℕ) ∈ Finset.range (L + 2) := Finset.mem_range.mpr (by omega)
            simpa using Finset.single_le_sum (f := fun i : ℕ ↦ (2 : ℝ) ^ (-((m + i : ℕ) : ℝ) / 4))
              (fun _ _ ↦ by positivity) h0
    · have hsum_split :
          ∑ i ∈ Finset.range (L + 2), (2 : ℝ) ^ (-((m + i : ℕ) : ℝ) / 4) =
            (2 : ℝ) ^ (-(m : ℝ) / 4) +
              ∑ i ∈ Finset.range (L + 1), (2 : ℝ) ^ (-(((m + 1) + i : ℕ) : ℝ) / 4) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, add_comm, add_left_comm]
      have hpow_eq : (2 : ℝ) ^ (m + (L + 1)) = (2 : ℝ) ^ ((m + 1) + L) := by
        congr 1; omega
      have hhalf_time : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (k : ℝ) / (2 : ℝ) ^ m := by
        push_cast; rw [pow_succ]; field_simp
      have hNpow : N * 2 ^ (m + 1) = 2 * (N * 2 ^ m) := by rw [pow_succ]; ring
      by_cases hlow : r ≤ 2 ^ L
      · have hk' : 2 * k < N * 2 ^ (m + 1) := by omega
        have hnum : k * 2 ^ (L + 1) + r = (2 * k) * 2 ^ L + r := by rw [pow_succ]; ring
        rw [hnum, hpow_eq, ← hhalf_time]
        have hle := ih (m + 1) (by omega) (2 * k) hk' r hlow
        rw [hsum_split]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / 4) by positivity]
      · push Not at hlow
        let r' : ℕ := r - 2 ^ L
        have hr' : r' ≤ 2 ^ L := by
          have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
          omega
        have hk' : 2 * k + 1 < N * 2 ^ (m + 1) := by omega
        have hk_even : 2 * k < N * 2 ^ (m + 1) := by omega
        have hnum : k * 2 ^ (L + 1) + r = (2 * k + 1) * 2 ^ L + r' := by
          have h1 : k * 2 ^ (L + 1) = (2 * k) * 2 ^ L := by rw [pow_succ]; ring
          have h2 : (2 * k + 1) * 2 ^ L = (2 * k) * 2 ^ L + 2 ^ L := by ring
          omega
        rw [hnum, hpow_eq, ← hhalf_time]
        have h1 := ih (m + 1) (by omega) (2 * k + 1) hk' r' hr'
        have h2 := hstep (m + 1) (by omega) (2 * k) hk_even
        have h2_le : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 4) ≤ (2 : ℝ) ^ (-(m : ℝ) / 4) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (f ((((2 * k + 1) * 2 ^ L + r' : ℕ) : ℝ) / (2 : ℝ) ^ ((m + 1) + L)))
          (f (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)))
          (f (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)))
        rw [hsum_split]
        linarith

private lemma continuousOn_Ico_of_dyadic_bound {E : Type*} [SeminormedAddCommGroup E]
    (f : ℝ → E) (hrc : ∀ t₀ ≥ 0, ContinuousWithinAt f (Ici t₀) t₀) {N M : ℕ}
    (hstep : ∀ m ≥ M, ∀ k < N * 2 ^ m,
      ‖f (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - f ((k : ℝ) / (2 : ℝ) ^ m)‖ ≤
        (2 : ℝ) ^ (-(m : ℝ) / 4)) :
    ContinuousOn f (Ico (0 : ℝ) (N : ℝ)) := by
  let ρ : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C₀ : ℝ := (1 - ρ)⁻¹
  have hC₀_ge1 : 1 ≤ C₀ := by
    rw [one_le_inv₀ (sub_pos.mpr hρ_lt1)]; linarith
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
  have hsum_le : ∀ m L : ℕ,
      ∑ i ∈ Finset.range (L + 1), (2 : ℝ) ^ (-((m + i : ℕ) : ℝ) / 4) ≤
        C₀ * (2 : ℝ) ^ (-(m : ℝ) / 4) := fun m L ↦ by
    have hterm : ∀ i : ℕ, (2 : ℝ) ^ (-((m + i : ℕ) : ℝ) / 4) =
        (2 : ℝ) ^ (-(m : ℝ) / 4) * ρ ^ i := fun i ↦ by
      simp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.range (L + 1), ρ ^ i ≤ C₀ := by
      rw [geom_sum_eq hρ_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      rw [div_le_iff₀ (sub_pos.mpr hρ_lt1)]
      have : C₀ * (1 - ρ) = 1 := inv_mul_cancel₀ (sub_pos.mpr hρ_lt1).ne'
      rw [this]; linarith [pow_nonneg hρ_pos.le (L + 1)]
    calc (2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ i ∈ Finset.range (L + 1), ρ ^ i
        ≤ (2 : ℝ) ^ (-(m : ℝ) / 4) * C₀ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C₀ * (2 : ℝ) ^ (-(m : ℝ) / 4) := mul_comm _ _
  have hcell : ∀ m ≥ M, ∀ k < N * 2 ^ m, ∀ u : ℝ,
      (k : ℝ) / (2 : ℝ) ^ m ≤ u → u < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m →
        ‖f u - f ((k : ℝ) / (2 : ℝ) ^ m)‖ ≤ C₀ * (2 : ℝ) ^ (-(m : ℝ) / 4) :=
    fun m hm k hk u hu_lo hu_hi ↦ by
      have hu0 : 0 ≤ u := le_trans (by positivity) hu_lo
      let tseq : ℕ → ℝ := fun L ↦
        (((⌊(2 : ℝ) ^ (m + L) * u⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + L))
      have htseq_ge : ∀ L, u ≤ tseq L := fun L ↦ by
        dsimp only [tseq]
        rw [le_div_iff₀ (by positivity)]
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (m + L) * u)
        push_cast
        linarith [mul_comm u ((2 : ℝ) ^ (m + L))]
      have htseq_le : ∀ L, tseq L ≤ u + ((2 : ℝ) ^ (m + L))⁻¹ := fun L ↦ by
        dsimp only [tseq]
        have hfl : (⌊(2 : ℝ) ^ (m + L) * u⌋₊ : ℝ) ≤ (2 : ℝ) ^ (m + L) * u :=
          Nat.floor_le (by positivity)
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + L) := by positivity
        rw [div_le_iff₀ h2pos]
        push_cast
        have hinv : ((2 : ℝ) ^ (m + L))⁻¹ * (2 : ℝ) ^ (m + L) = 1 := inv_mul_cancel₀ h2pos.ne'
        have hmul : (u + ((2 : ℝ) ^ (m + L))⁻¹) * (2 : ℝ) ^ (m + L) =
            (2 : ℝ) ^ (m + L) * u + 1 := by
          rw [add_mul, hinv, mul_comm u]
        linarith
      have htend_t : Tendsto tseq atTop (nhdsWithin u (Ici u)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall htseq_ge⟩
        have h0 : Tendsto (fun L : ℕ ↦ u + ((2 : ℝ) ^ m)⁻¹ * (1 / 2 : ℝ) ^ L)
            atTop (nhds (u + 0)) :=
          tendsto_const_nhds.add <| by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ m)⁻¹
        rw [add_zero] at h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 htseq_ge fun L ↦ ?_
        have hpow : ((2 : ℝ) ^ (m + L))⁻¹ = ((2 : ℝ) ^ m)⁻¹ * (1 / 2 : ℝ) ^ L := by
          rw [pow_add, mul_inv, one_div, inv_pow]
        rw [← hpow]; exact htseq_le L
      have htend_norm : Tendsto (fun L ↦ ‖f (tseq L) - f ((k : ℝ) / (2 : ℝ) ^ m)‖) atTop
          (nhds ‖f u - f ((k : ℝ) / (2 : ℝ) ^ m)‖) :=
        (((hrc u hu0).tendsto.comp htend_t).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend_norm (Eventually.of_forall fun L ↦ ?_)
      have hfl_ge : k * 2 ^ L ≤ ⌊(2 : ℝ) ^ (m + L) * u⌋₊ := by
        rw [Nat.le_floor_iff (by positivity)]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h1 : (k : ℝ) ≤ (2 : ℝ) ^ m * u := by
          have := (div_le_iff₀ h2pos).mp hu_lo; linarith
        push_cast; rw [pow_add]
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L)
        linarith
      have hfl_lt : ⌊(2 : ℝ) ^ (m + L) * u⌋₊ < (k + 1) * 2 ^ L := by
        rw [Nat.floor_lt (by positivity)]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h1 : (2 : ℝ) ^ m * u < ((k + 1 : ℕ) : ℝ) := by
          have := (lt_div_iff₀ h2pos).mp hu_hi; linarith
        push_cast; rw [pow_add]
        have hmul_lt := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
        push_cast at hmul_lt
        have heq : (2 : ℝ) ^ m * (2 : ℝ) ^ L * u = (2 : ℝ) ^ m * u * (2 : ℝ) ^ L := by ring
        linarith
      let r : ℕ := ⌊(2 : ℝ) ^ (m + L) * u⌋₊ + 1 - k * 2 ^ L
      have hr : r ≤ 2 ^ L := by
        have hmul : (k + 1) * 2 ^ L = k * 2 ^ L + 2 ^ L := by ring
        omega
      have hnum : k * 2 ^ L + r = ⌊(2 : ℝ) ^ (m + L) * u⌋₊ + 1 := by omega
      have hbd := dyadic_chain_bound f hstep L m hm k hk r hr
      rw [hnum] at hbd
      exact hbd.trans (hsum_le m L)
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htend_ρ : Tendsto (fun m : ℕ ↦ 2 * C₀ * ρ ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).const_mul (2 * C₀)
  obtain ⟨m, hmε, hmM⟩ :=
    ((htend_ρ.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop M)).exists
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hρm : ρ ^ m = (2 : ℝ) ^ (-(m : ℝ) / 4) := by
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hρm] at hmε
  let k : ℕ := ⌊(2 : ℝ) ^ m * u⌋₊
  have hk_lt : k < N * 2 ^ m := by
    rw [Nat.floor_lt (mul_nonneg h2m_pos.le hu.1)]
    push_cast
    have := mul_lt_mul_of_pos_left hu.2 h2m_pos
    linarith
  have hu_lo : (k : ℝ) / (2 : ℝ) ^ m ≤ u := by
    rw [div_le_iff₀ h2m_pos]
    have := Nat.floor_le (mul_nonneg h2m_pos.le hu.1)
    linarith
  have hu_hi : u < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    rw [lt_div_iff₀ h2m_pos]
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * u)
    push_cast; linarith
  by_cases hstrict : (k : ℝ) / (2 : ℝ) ^ m < u
  · let δ : ℝ := min (u - (k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - u)
    refine ⟨δ, lt_min (sub_pos.mpr hstrict) (sub_pos.mpr hu_hi), fun v _ hv ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hv
    have hv_lo : (k : ℝ) / (2 : ℝ) ^ m ≤ v := by
      linarith [hv.1, min_le_left (u - (k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - u)]
    have hv_hi : v < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      linarith [hv.2, min_le_right (u - (k : ℝ) / (2 : ℝ) ^ m)
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - u)]
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub (f v) (f ((k : ℝ) / (2 : ℝ) ^ m)) (f u)
    rw [norm_sub_rev (f ((k : ℝ) / (2 : ℝ) ^ m)) (f u)] at htri
    linarith [hcell m hmM k hk_lt v hv_lo hv_hi, hcell m hmM k hk_lt u hu_lo hu_hi]
  · have hu_eq : u = (k : ℝ) / (2 : ℝ) ^ m := le_antisymm (not_lt.mp hstrict) hu_lo
    refine ⟨((2 : ℝ) ^ m)⁻¹, by positivity, fun v hvI hv ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hv
    rw [dist_eq_norm, hu_eq]
    by_cases hvk : (k : ℝ) / (2 : ℝ) ^ m ≤ v
    · have hv_hi : v < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
        have : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m = (k : ℝ) / (2 : ℝ) ^ m + ((2 : ℝ) ^ m)⁻¹ := by
          push_cast; rw [add_div, one_div]
        linarith [hv.2]
      have h1 := hcell m hmM k hk_lt v hvk hv_hi
      linarith [show (0 : ℝ) ≤ C₀ * (2 : ℝ) ^ (-(m : ℝ) / 4) by positivity]
    · push Not at hvk
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero, zero_div] at hvk
        linarith [hvI.1]
      have hk1_lt : k - 1 < N * 2 ^ m := by omega
      have hprev_eq : ((k - 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m = (k : ℝ) / (2 : ℝ) ^ m := by
        congr 1; exact_mod_cast Nat.sub_add_cancel hk_pos
      have hv_lo : ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ v := by
        have : (k : ℝ) / (2 : ℝ) ^ m - ((2 : ℝ) ^ m)⁻¹ = ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_div, one_div]
        linarith [hv.1]
      have h1 := hcell m hmM (k - 1) hk1_lt v hv_lo (by rwa [hprev_eq])
      have h2 := hstep m hmM (k - 1) hk1_lt
      rw [hprev_eq] at h2
      have htri := norm_sub_le_norm_sub_add_norm_sub (f v) (f (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))
        (f ((k : ℝ) / (2 : ℝ) ^ m))
      rw [norm_sub_rev (f (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) (f ((k : ℝ) / (2 : ℝ) ^ m))] at htri
      have hstep_le : (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ C₀ * (2 : ℝ) ^ (-(m : ℝ) / 4) :=
        le_mul_of_one_le_left (by positivity) hC₀_ge1
      linarith

private lemma summable_dyadic_exp (d N : ℕ) :
    Summable (fun m : ℕ ↦ (N : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) / 2) *
      Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hgeom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr_nn hr_lt
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (hgeom.mul_left ((N : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) * 384))
  let u : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2) / 4
  have hu_pos : 0 < u := by positivity
  have hexp_ge : u ^ 3 / 6 ≤ Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu_pos.le 3
    simpa [Nat.factorial] using this
  have hexp_neg : Real.exp (-u) ≤ 6 / u ^ 3 := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 3), inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos u)]
    linarith [hexp_ge]
  have h2m : (2 : ℝ) ^ m = 16 * u ^ 2 := by
    have hsq : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
        show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
    simp only [u]; rw [div_pow, hsq]; ring
  have hrm : r ^ m = ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by
    simp only [r, inv_pow, Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hcore : (2 : ℝ) ^ m * Real.exp (-u) ≤ 384 * r ^ m := by
    rw [h2m, hrm]
    calc 16 * u ^ 2 * Real.exp (-u)
        ≤ 16 * u ^ 2 * (6 / u ^ 3) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = 96 / u := by field_simp [hu_pos.ne']; ring
      _ = 384 * ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by simp only [u]; field_simp; ring
  calc (N : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-u)
      = (N : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ m * Real.exp (-u)) := by ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) * (384 * r ^ m) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (N : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) * 384 * r ^ m := by ring

/-- Almost-sure sample-path continuity on $[0, \infty)$ for Brownian ($\alpha = 2$) exit-time
processes, proved via dyadic Gaussian increment Borel–Cantelli bounds and right-continuity. -/
theorem IsIsotropicStableExitProcess.ae_continuousOn_Ici
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(prob x), ContinuousOn (fun t ↦ X t ω) (Ici (0 : ℝ)) := by
  have hp_eq : p = gaussianWholeSpaceKernel (d := d) := by
    rcases hsys.bochner_or_brownian with ⟨_, hp, _⟩ | ⟨hlt, _⟩
    · exact hp
    · linarith
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂(prob x), ContinuousOn (fun t ↦ X t ω) (Ico (0 : ℝ) (N : ℝ)) := by
    intro N
    let Bad : ℕ → Set Ω := fun m ↦
      ⋃ k : Fin (N * 2 ^ m), {ω | (2 : ℝ) ^ (-(m : ℝ) / 4) ≤
        ‖X (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ω - X ((k.1 : ℝ) / (2 : ℝ) ^ m) ω‖}
    have hBad_le : ∀ m : ℕ, (prob x) (Bad m) ≤
        ENNReal.ofReal ((N : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) := fun m ↦ by
      let dt : ℝ := ((2 : ℝ) ^ m)⁻¹
      have hdt : 0 < dt := by positivity
      let a : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 4)
      have ha : 0 ≤ a := by positivity
      have hexp : a ^ 2 / (4 * dt) = (2 : ℝ) ^ ((m : ℝ) / 2) / 4 := by
        simp only [a, dt]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ) / 4)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show -(m : ℝ) / 4 * ((2 : ℕ) : ℝ) = -(m : ℝ) / 2 by push_cast; ring,
          div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, mul_comm _ ((4 : ℝ)⁻¹), mul_assoc,
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -(m : ℝ) / 2 + (m : ℝ) = (m : ℝ) / 2 by ring, ← div_eq_inv_mul]
      let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {q | a ≤ ‖q.2 - q.1‖}
      have hS : MeasurableSet S :=
        (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
      have hk_bound : ∀ k : Fin (N * 2 ^ m),
          (prob x) {ω | a ≤ ‖X (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ω -
              X ((k.1 : ℝ) / (2 : ℝ) ^ m) ω‖} ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) := fun k ↦ by
        let s : ℝ := (k.1 : ℝ) / (2 : ℝ) ^ m
        have hs : 0 ≤ s := by positivity
        have htime : s + dt = ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          simp only [s, dt]; push_cast; rw [add_div, one_div]
        have hev : {ω | a ≤ ‖X (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ω -
            X ((k.1 : ℝ) / (2 : ℝ) ^ m) ω‖} =
            Set.univ ∩ {ω | (X s ω, X (s + dt) ω) ∈ S} := by
          ext ω; simp [S, s, htime]
        rw [hev, hsys.markov_pathPastSigma_pair hs hdt
          (MeasurableSet.univ : MeasurableSet[pathPastSigma X s] Set.univ) hS x,
          Measure.restrict_univ]
        calc ∫⁻ ω, (∫⁻ y in {y | (X s ω, y) ∈ S}, ENNReal.ofReal (p dt (X s ω) y)) ∂(prob x)
            ≤ ∫⁻ _, ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
                Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) ∂(prob x) := by
              refine lintegral_mono fun ω ↦ ?_
              have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
              rw [← ofReal_integral_eq_lintegral_ofReal (hp_amb.integrableOn_set hdt (X s ω) _)
                (ae_of_all _ fun y ↦ hp_amb.nonneg hdt (X s ω) y), hp_eq]
              exact ENNReal.ofReal_le_ofReal (by
                simpa [S, hexp] using gaussianWholeSpaceKernel_tail_le hdt ha (X s ω))
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
                Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) := by
              rw [lintegral_const, measure_univ, mul_one]
      calc (prob x) (Bad m)
          ≤ ∑' k : Fin (N * 2 ^ m), (prob x) {ω | a ≤ ‖X (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ω -
              X ((k.1 : ℝ) / (2 : ℝ) ^ m) ω‖} := measure_iUnion_le _
        _ = ∑ k : Fin (N * 2 ^ m), (prob x) {ω | a ≤ ‖X (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ω -
              X ((k.1 : ℝ) / (2 : ℝ) ^ m) ω‖} := tsum_fintype _
        _ ≤ ∑ _ : Fin (N * 2 ^ m), ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) :=
            Finset.sum_le_sum fun k _ ↦ hk_bound k
        _ = ENNReal.ofReal ((N : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-((2 : ℝ) ^ ((m : ℝ) / 2) / 4))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              show ((N * 2 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) * (2 : ℝ) ^ m) by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; push_cast; rfl,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hsum_ne_top : ∑' m : ℕ, (prob x) (Bad m) ≠ ⊤ := by
      have hle := tsum_le_tsum hBad_le
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_dyadic_exp d N)] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hbc : ∀ᵐ ω ∂(prob x), ω ∉ limsup Bad atTop := by
      rw [ae_iff]
      simpa only [Classical.not_not, ofPred_mem_eq] using measure_limsup_atTop_eq_zero hsum_ne_top
    filter_upwards [hsys.ae_start_rightCont x, hbc] with ω ⟨_, hrc⟩ hnotlim
    rw [limsup_eq_iInf_iSup_of_nat] at hnotlim
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion,
      not_forall, not_exists] at hnotlim
    obtain ⟨M, hM⟩ := hnotlim
    refine continuousOn_Ico_of_dyadic_bound (fun t ↦ X t ω) hrc (M := M) fun m hm k hk ↦ ?_
    have hnot := hM m hm
    simp only [Bad, mem_iUnion, not_exists, mem_ofPred_eq, not_le] at hnot
    exact (hnot ⟨k, hk⟩).le
  filter_upwards [ae_all_iff.mpr hN] with ω hω
  intro t ht
  let N : ℕ := ⌊t⌋₊ + 1
  have htN : t < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
  have hcontN : ContinuousWithinAt (fun s ↦ X s ω) (Ico (0 : ℝ) (N : ℝ)) t :=
    hω N t ⟨ht, htN⟩
  have hmem : Ico (0 : ℝ) (N : ℝ) ∈ nhdsWithin t (Ici (0 : ℝ)) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (N : ℝ), isOpen_Iio.mem_nhds htN, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩
  exact hcontN.mono_of_mem_nhdsWithin hmem

end MaximalAndContinuity

end ProbabilityTheory
