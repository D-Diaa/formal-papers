module

public import PaperLib.Probability.ExtremeValue.ExtremalIndex
public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import PaperLib.Probability.MonteCarlo.HarrisMetropolis

import TauCeti.Probability.MarkovChain.Stationary

/-!
# Extremal Index Zero for Heavy-Tailed 1D Random-Walk Metropolis–Hastings Chains

Stationary one-dimensional Random-Walk Metropolis–Hastings (RWMH) Markov chains with a long-tailed
target density (equivalently, satisfying the single-step tail-ratio condition
`(1 - F (u + m)) / (1 - F u) → 1` for some `m > 0`) and a measurable normalized increment density
have Leadbetter extremal index `θ = 0` (Roberts–Rosenthal–Segers–Sousa, 2006).

## Main declarations

* `ProbabilityTheory.isLongTailed_of_exists_tendsto_tail_ratio`: single-step tail-ratio convergence
  `(1 - F (u + m)) / (1 - F u) → 1` for one `m > 0` implies `IsLongTailed F` (including
  `HasInfiniteRightEndpoint F` and `(1 - F (u + K)) / (1 - F u) → 1` for all `K > 0`).
* `ProbabilityTheory.isLongTailed_cdf_of_exists_tendsto_tail_ratio`: probability-measure corollary
  for `cdf π`.
* `ProbabilityTheory.measure_Ioo_proposal_le_rwmhKernel`: one-step displacement lower bound
  `μ_h (Ioo (-c) c) ≤ rwmhKernel f h x (Ioo (x - c) (x + c))` for `c > 0`.
* `ProbabilityTheory.pow_measureReal_Ioo_le_markovChainLaw_forall_gt`: `r`-step stay-above lower
  bound `(μ_h.real (Ioo (-(K / r)) (K / r))) ^ r ≤ (markovChainLaw (Measure.dirac x)
  (rwmhKernel f h)).real {ω | ∀ i ≤ r, u < ω i}` for `x > u + K`, `K > 0`, `r ≥ 1`.
* `ProbabilityTheory.hasExtremalIndex_zero_rwmhKernel`: extremal index `0` for stationary
  heavy-tailed 1D RWMH chains (`HasExtremalIndex (fun n ω ↦ ω n)
  (markovChainLaw π (rwmhKernel f h)) π 0`).
* `ProbabilityTheory.rwmhKernel_pareto_unif_harris_mixing_extremal_zero`: concrete heavy-tailed
  Pareto–Uniform witness simultaneously satisfying `rwmhKernel_harris_ergodic_mixing` and
  `hasExtremalIndex_zero_rwmhKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Single-Step Tail-Ratio Criterion for Long-Tailed Distributions -/

section TailRatioLongTailed

/-- If a cumulative distribution function `F` satisfies
`(1 - F (u + m)) / (1 - F u) → 1` as `u → +∞` for a single step `m > 0`, then `F` is long-tailed
(`IsLongTailed F`), in particular `HasInfiniteRightEndpoint F` and
`(1 - F (u + K)) / (1 - F u) → 1` for every `K > 0`. -/
theorem isLongTailed_of_exists_tendsto_tail_ratio {F : ℝ → ℝ} (hF : IsCdf F)
    (hm : ∃ m > (0 : ℝ), Tendsto (fun u : ℝ ↦ (1 - F (u + m)) / (1 - F u)) atTop (𝓝 1)) :
    IsLongTailed F := by
  obtain ⟨m, hm_pos, hlim⟩ := hm
  have hinf : HasInfiniteRightEndpoint F := by
    rw [hasInfiniteRightEndpoint_iff]
    intro x
    by_contra hx
    have hFx1 : F x = 1 := le_antisymm (hF.le_one x) (not_lt.mp hx)
    have hzero : (fun u : ℝ ↦ (1 - F (u + m)) / (1 - F u)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
      (eventually_ge_atTop x).mono fun u hu ↦ by
        have hFu1 : F u = 1 := le_antisymm (hF.le_one u) (hFx1 ▸ hF.monotone hu)
        simp [hFu1]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hzero.symm) hlim
    norm_num at h01
  have hnat : ∀ k : ℕ, Tendsto (fun u : ℝ ↦ (1 - F (u + (k : ℝ) * m)) / (1 - F u)) atTop (𝓝 1) := by
    intro k
    induction k with
    | zero =>
      exact tendsto_const_nhds.congr fun u ↦ by
        simp [div_self (hinf.one_sub_pos u).ne']
    | succ k ih =>
      have hshift : Tendsto (fun u : ℝ ↦ (1 - F (u + (k : ℝ) * m + m)) / (1 - F (u + (k : ℝ) * m)))
          atTop (𝓝 1) :=
        hlim.comp (tendsto_atTop_add_const_right atTop ((k : ℝ) * m) tendsto_id)
      have hprod := hshift.mul ih
      rw [mul_one] at hprod
      refine hprod.congr fun u ↦ ?_
      have h1 : 1 - F (u + (k : ℝ) * m) ≠ 0 := (hinf.one_sub_pos _).ne'
      have harg : u + ((k + 1 : ℕ) : ℝ) * m = u + (k : ℝ) * m + m := by push_cast; ring
      rw [harg, div_mul_div_cancel₀ h1]
  refine isLongTailed_iff_pos_add.mpr ⟨hF, hinf, fun K hK ↦ ?_⟩
  let k : ℕ := ⌈K / m⌉₊
  have hK_le : K ≤ (k : ℝ) * m := by
    have := Nat.le_ceil (K / m)
    exact (div_le_iff₀ hm_pos).mp this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hnat k) tendsto_const_nhds
    (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
  · exact div_le_div_of_nonneg_right
      (sub_le_sub_left (hF.monotone (by linarith)) 1) (hinf.one_sub_pos u).le
  · exact (div_le_one (hinf.one_sub_pos u)).mpr
      (sub_le_sub_left (hF.monotone (by linarith)) 1)

/-- Measure-level corollary of `ProbabilityTheory.isLongTailed_of_exists_tendsto_tail_ratio` for a
Borel measure `π` on `ℝ`. -/
theorem isLongTailed_cdf_of_exists_tendsto_tail_ratio {π : Measure ℝ}
    (hm : ∃ m > (0 : ℝ),
      Tendsto (fun u : ℝ ↦ (1 - cdf π (u + m)) / (1 - cdf π u)) atTop (𝓝 1)) :
    IsLongTailed (cdf π) :=
  isLongTailed_of_exists_tendsto_tail_ratio (isCdf_cdf π) hm

end TailRatioLongTailed

/-! ### 2. Displacement Lower Bounds for 1D RWMH Kernels and Chains -/

section RWMHDisplacement

/-- **One-step displacement lower bound for 1D RWMH**: for any measurable target density `f`,
measurable normalized proposal density `h` with proposal law
`μ_h = volume.withDensity (fun z ↦ ENNReal.ofReal (h z))`, every state `x : ℝ`, and every `c > 0`,
the probability that one RWMH step stays in `(x - c, x + c)` is at least `μ_h (-c, c)`. -/
theorem measure_Ioo_proposal_le_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    volume.withDensity (fun z ↦ ENNReal.ofReal (h z)) (Ioo (-c) c) ≤
      rwmhKernel f h x (Ioo (x - c) (x + c)) := by
  let p : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f t)
  let Q : ℝ → ℝ → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (rwmhProposalDensity h a b)
  let α : ℝ → ℝ → ℝ≥0∞ := mhAcceptProb p Q
  have hp_meas : Measurable p := hf.ennreal_ofReal
  have hQ_meas : Measurable (Function.uncurry Q) :=
    (measurable_uncurry_rwmhProposalDensity hh).ennreal_ofReal
  have hα_meas : Measurable (Function.uncurry α) := measurable_uncurry_mhAcceptProb hp_meas hQ_meas
  have := isMarkovKernel_proposalDensityKernel volume hQ_meas
    (lintegral_rwmhProposalDensity_eq_one hh_prob)
  have hx_mem : x ∈ Ioo (x - c) (x + c) := ⟨by linarith, by linarith⟩
  have hshift :
      volume.withDensity (fun z ↦ ENNReal.ofReal (h z)) (Ioo (-c) c) =
        proposalDensityKernel volume Q x (Ioo (x - c) (x + c)) := by
    rw [withDensity_apply _ measurableSet_Ioo,
      proposalDensityKernel_apply' volume hQ_meas x (Ioo (x - c) (x + c)),
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    calc ∫⁻ z : ℝ, (Ioo (-c) c).indicator (fun z ↦ ENNReal.ofReal (h z)) z ∂volume
      _ = ∫⁻ z : ℝ, (Ioo (x - c) (x + c)).indicator (Q x) (x + z) ∂volume :=
          lintegral_congr fun z ↦ by
            have hiff : z ∈ Ioo (-c) c ↔ x + z ∈ Ioo (x - c) (x + c) := by
              simp only [mem_Ioo]
              constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
            by_cases hz : z ∈ Ioo (-c) c
            · rw [indicator_of_mem hz, indicator_of_mem (hiff.mp hz)]
              simp [Q, rwmhProposalDensity_def]
            · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mpr hz)]
      _ = ∫⁻ y : ℝ, (Ioo (x - c) (x + c)).indicator (Q x) y ∂volume :=
          lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
            ((Ioo (x - c) (x + c)).indicator (Q x)) x
  rw [hshift, rwmhKernel_def, mhKernel_def,
    acceptRejectKernel_apply' _ hα_meas x measurableSet_Ioo, indicator_of_mem hx_mem,
    Pi.one_apply, one_mul]
  calc proposalDensityKernel volume Q x (Ioo (x - c) (x + c))
    _ = ∫⁻ _ in Ioo (x - c) (x + c), (1 : ℝ≥0∞) ∂(proposalDensityKernel volume Q x) := by
        simp
    _ = ∫⁻ y in Ioo (x - c) (x + c), (α x y + (1 - α x y)) ∂(proposalDensityKernel volume Q x) :=
        lintegral_congr fun y ↦ (add_tsub_cancel_of_le (mhAcceptProb_le_one p Q x y)).symm
    _ = (∫⁻ y in Ioo (x - c) (x + c), α x y ∂(proposalDensityKernel volume Q x)) +
          ∫⁻ y in Ioo (x - c) (x + c), (1 - α x y) ∂(proposalDensityKernel volume Q x) :=
        lintegral_add_left hα_meas.of_uncurry_left _
    _ ≤ (∫⁻ y in Ioo (x - c) (x + c), α x y ∂(proposalDensityKernel volume Q x)) +
          ∫⁻ y, (1 - α x y) ∂(proposalDensityKernel volume Q x) :=
        add_le_add_right (setLIntegral_le_lintegral _ _) _

private lemma measurableSet_forall_le_gt (r : ℕ) (u : ℝ) :
    MeasurableSet {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i} := by
  have heq : {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i} =
      ⋂ i ∈ Finset.range (r + 1), (fun ω : ℕ → ℝ ↦ ω i) ⁻¹' Ioi u := by
    ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)

private lemma measurableSet_piLE_forall_le_gt (r : ℕ) (u : ℝ) :
    MeasurableSet[Filtration.piLE r] {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i} := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{w : Fin (r + 1) → ℝ | ∀ i : Fin (r + 1), u < w i}, ?_, ?_⟩
  · have heq : {w : Fin (r + 1) → ℝ | ∀ i : Fin (r + 1), u < w i} =
        ⋂ i : Fin (r + 1), (fun w : Fin (r + 1) → ℝ ↦ w i) ⁻¹' Ioi u := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)
  · ext ω; simp only [mem_preimage, mem_ofPred_eq]
    exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩

private lemma pow_measure_Ioo_le_markovChainLaw_forall_gt_aux {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {q : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) (hstep : ∀ x : ℝ, q ≤ κ x (Ioo (x - δ) (x + δ)))
    (r : ℕ) : ∀ (u x : ℝ), u + (r : ℝ) * δ < x →
      q ^ r ≤ markovChainLaw (Measure.dirac x) κ {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i} := by
  induction r with
  | zero =>
    intro u x hx
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    rw [pow_zero]
    have hae : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) κ), ω 0 = x :=
      markovChainLaw_dirac_ae_apply_zero κ x
    have huniv : ({ω : ℕ → ℝ | ∀ i ≤ 0, u < ω i} : Set (ℕ → ℝ)) =ᵐ[
        markovChainLaw (Measure.dirac x) κ] univ :=
      hae.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ i hi ↦ by
        rw [Nat.eq_zero_of_le_zero hi, hω]; exact hx⟩
    rw [measure_congr huniv, measure_univ]
  | succ r ih =>
    intro u x hx
    let A : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ i ≤ r, u + δ < ω i}
    let B : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ i ≤ r + 1, u < ω i}
    have hA_pi : MeasurableSet[Filtration.piLE r] A := measurableSet_piLE_forall_le_gt r (u + δ)
    have hA_meas : MeasurableSet A := measurableSet_forall_le_gt r (u + δ)
    have hsub : A ∩ (fun ω : ℕ → ℝ ↦ ω (r + 1)) ⁻¹' Ioi u ⊆ B := by
      intro ω ⟨hωA, hωr1⟩ i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · linarith [hωA i (Nat.lt_succ_iff.mp hlt)]
      · exact hωr1
    have hstep_gt : ∀ ω ∈ A, q ≤ κ (ω r) (Ioi u) := fun ω hω ↦
      (hstep (ω r)).trans (measure_mono fun y hy ↦ by
        simp only [mem_Ioo, mem_Ioi] at hy ⊢; linarith [hy.1, hω r le_rfl])
    have hih : q ^ r ≤ markovChainLaw (Measure.dirac x) κ A :=
      ih (u + δ) x (by push_cast at hx; linarith)
    calc q ^ (r + 1)
      _ = q * q ^ r := by rw [pow_succ']
      _ ≤ q * markovChainLaw (Measure.dirac x) κ A := mul_le_mul_right hih q
      _ = ∫⁻ _ in A, q ∂(markovChainLaw (Measure.dirac x) κ) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in A, κ (ω r) (Ioi u) ∂(markovChainLaw (Measure.dirac x) κ) :=
          setLIntegral_mono' hA_meas hstep_gt
      _ = markovChainLaw (Measure.dirac x) κ (A ∩ (fun ω : ℕ → ℝ ↦ ω (r + 1)) ⁻¹' Ioi u) :=
          (Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ r hA_pi
            measurableSet_Ioi).symm
      _ ≤ markovChainLaw (Measure.dirac x) κ B := measure_mono hsub

/-- **Multi-step stay-above lower bound for 1D RWMH**: if the chain starts at `x > u + K` with
`K > 0` and `r ≥ 1`, then the probability that it stays strictly above `u` for the first `r`
transitions is at least `(μ_h.real (Ioo (-(K / r)) (K / r))) ^ r`, where
`μ_h = volume.withDensity (fun z ↦ ENNReal.ofReal (h z))`. -/
theorem pow_measureReal_Ioo_le_markovChainLaw_forall_gt {f h : ℝ → ℝ} (hf : Measurable f)
    (hh : Measurable h) (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    [IsMarkovKernel (rwmhKernel f h)] {u K x : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (hx : u + K < x) :
    ((volume.withDensity (fun z ↦ ENNReal.ofReal (h z))).real (Ioo (-(K / r)) (K / r))) ^ r ≤
      (markovChainLaw (Measure.dirac x) (rwmhKernel f h)).real {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i} := by
  let μh : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (h z))
  have hμh_prob : IsProbabilityMeasure μh :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hh_prob]⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < K / r := div_pos hK hr_pos
  have hmul : (r : ℝ) * (K / r) = K := mul_div_cancel₀ K hr_pos.ne'
  have henn := pow_measure_Ioo_le_markovChainLaw_forall_gt_aux (κ := rwmhKernel f h)
    (q := μh (Ioo (-(K / r)) (K / r))) hδ
    (fun y ↦ measure_Ioo_proposal_le_rwmhKernel hf hh hh_prob y hδ) r u x (hmul.symm ▸ hx)
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rwa [ENNReal.toReal_pow] at htoReal

end RWMHDisplacement

/-! ### 3. Extremal Index Zero for Heavy-Tailed 1D RWMH Chains -/

section RRSSEExtremalIndexZero

private lemma exists_K_pow_measureReal_Ioo_ge_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ K > (0 : ℝ), (1 / 2 : ℝ) ≤ (μ.real (Ioo (-(K / r)) (K / r))) ^ r := by
  have hUnion : (⋃ n : ℕ, Ioo (-(n : ℝ)) (n : ℝ)) = univ := by
    ext z; simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
    refine ⟨⌈|z|⌉₊ + 1, ?_, ?_⟩ <;>
      have h1 : |z| ≤ (⌈|z|⌉₊ : ℝ) := Nat.le_ceil |z| <;>
      have h2 := abs_le.mp h1 <;> push_cast <;> linarith
  have hmono : Monotone fun n : ℕ ↦ Ioo (-(n : ℝ)) (n : ℝ) := fun m n hmn z hz ↦
    ⟨by linarith [hz.1, (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)],
     by linarith [hz.2, (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)]⟩
  have htend_enn : Tendsto (fun n : ℕ ↦ μ (Ioo (-(n : ℝ)) (n : ℝ))) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hUnion, measure_univ] at h
  have htend_real : Tendsto (fun n : ℕ ↦ μ.real (Ioo (-(n : ℝ)) (n : ℝ))) atTop (𝓝 1) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend_enn
    simpa only [Function.comp_def, ENNReal.toReal_one, Measure.real] using h
  have htend_pow : Tendsto (fun n : ℕ ↦ (μ.real (Ioo (-(n : ℝ)) (n : ℝ))) ^ r) atTop (𝓝 1) := by
    simpa using htend_real.pow r
  obtain ⟨n, hn_ge, hn_half⟩ := ((eventually_ge_atTop 1).and
    (htend_pow.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  refine ⟨(n : ℝ) * (r : ℝ), mul_pos (Nat.cast_pos.mpr (by omega)) hr_pos, ?_⟩
  rw [mul_div_cancel_right₀ _ hr_pos.ne']
  exact hn_half.le

private lemma firstHitEvent_measurable_piLE (j : ℕ) (a : ℝ) :
    MeasurableSet[Filtration.piLE j]
      {ω : ℕ → ℝ | (∀ i < j, ω i ≤ a) ∧ a < ω j} := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{w : Fin (j + 1) → ℝ | ∀ i : Fin j, w i.castSucc ≤ a} ∩
      (fun w : Fin (j + 1) → ℝ ↦ w (Fin.last j)) ⁻¹' Ioi a, ?_, ?_⟩
  · refine MeasurableSet.inter ?_
      (measurableSet_Ioi.preimage (measurable_pi_apply (X := fun _ : Fin (j + 1) ↦ ℝ) (Fin.last j)))
    have heq : {w : Fin (j + 1) → ℝ | ∀ i : Fin j, w i.castSucc ≤ a} =
        ⋂ i : Fin j, (fun w : Fin (j + 1) → ℝ ↦ w i.castSucc) ⁻¹' Iic a := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Iic.preimage (measurable_pi_apply (X := fun _ : Fin (j + 1) ↦ ℝ) i.castSucc)
  · ext ω; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioi,
      Fin.val_castSucc, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, h2⟩⟩

private lemma occupation_count_markov_bound {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {π : Measure ℝ} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    {u K : ℝ} {r n : ℕ} (hn : r < n) {p : ℝ}
    (hstay : ∀ x : ℝ, u + K < x →
      p ≤ (markovChainLaw (Measure.dirac x) κ).real {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i}) :
    p * (markovChainLaw π κ).real {ω : ℕ → ℝ | ∃ j < n - r, u + K < ω j} ≤
      ((n : ℝ) / ((r : ℝ) + 1)) * (1 - cdf π u) := by
  set P := markovChainLaw π κ
  let H : ℕ → Set (ℕ → ℝ) := fun j ↦ {ω : ℕ → ℝ | (∀ i < j, ω i ≤ u + K) ∧ u + K < ω j}
  let G : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ i ≤ r, u < ω i}
  let E : ℕ → Set (ℕ → ℝ) := fun j ↦ H j ∩ (shift ℝ)^[j] ⁻¹' G
  have hG_meas : MeasurableSet G := measurableSet_forall_le_gt r u
  have hH_pi : ∀ j, MeasurableSet[Filtration.piLE j] (H j) := fun j ↦
    firstHitEvent_measurable_piLE j (u + K)
  have hH_meas : ∀ j, MeasurableSet (H j) := fun j ↦ Filtration.le _ j _ (hH_pi j)
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    (hH_meas j).inter (hG_meas.preimage (measurable_shift_iterate j))
  have hH_disj : PairwiseDisjoint (Finset.range (n - r) : Set ℕ) H := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge (h2.1 j₁ hlt) h1.2
    · exact not_lt_of_ge (h1.1 j₂ hgt) h2.2
  have hE_disj : PairwiseDisjoint (Finset.range (n - r) : Set ℕ) E :=
    hH_disj.mono fun j ↦ inter_subset_left
  have hH_union : {ω : ℕ → ℝ | ∃ j < n - r, u + K < ω j} =
      ⋃ j ∈ Finset.range (n - r), H j := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    refine ⟨fun hex ↦ ?_, fun ⟨j, hj, _, hωj⟩ ↦ ⟨j, hj, hωj⟩⟩
    classical
    have hspec := Nat.find_spec hex
    exact ⟨Nat.find hex, hspec.1, fun i hi ↦ not_lt.mp fun hlt ↦
      Nat.find_min hex hi ⟨hi.trans hspec.1, hlt⟩, hspec.2⟩
  have hE_ge : ∀ j, p * P.real (H j) ≤ P.real (E j) := fun j ↦ by
    have hPE : P.real (E j) = ∫ ω in H j, (markovChainLaw (Measure.dirac (ω j)) κ).real G ∂P := by
      have h1 : P.real (E j) =
          ∫ ω in H j, ((shift ℝ)^[j] ⁻¹' G).indicator (1 : (ℕ → ℝ) → ℝ) ω ∂P := by
        rw [← integral_indicator_one (hE_meas j), ← integral_indicator (hH_meas j)]
        congr 1; ext ω
        by_cases h1 : ω ∈ H j <;> by_cases h2 : ω ∈ (shift ℝ)^[j] ⁻¹' G <;> simp [E, h1, h2]
      have hce : ∫ ω in H j, P[((shift ℝ)^[j] ⁻¹' G).indicator (1 : (ℕ → ℝ) → ℝ) |
            Filtration.piLE j] ω ∂P =
          ∫ ω in H j, ((shift ℝ)^[j] ⁻¹' G).indicator (1 : (ℕ → ℝ) → ℝ) ω ∂P :=
        setIntegral_condExp (Filtration.le _ j)
          ((integrable_const (1 : ℝ)).indicator (hG_meas.preimage (measurable_shift_iterate j)))
          (hH_pi j)
      rw [h1, ← hce]
      exact setIntegral_congr_ae (hH_meas j)
        ((Measure.condExp_indicator_shift_iterate_markovChainLaw π κ j hG_meas).mono
          fun ω hω _ ↦ hω)
    have hmeas_g :
        Measurable (fun ω : ℕ → ℝ ↦ (markovChainLaw (Measure.dirac (ω j)) κ).real G) := by
      have h := (Kernel.measurable_coe κ.markovChainKernel hG_meas).ennreal_toReal.comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) j)
      simpa only [Function.comp_def, Kernel.markovChainKernel_apply, Measure.real] using h
    have hint_g : Integrable (fun ω : ℕ → ℝ ↦ (markovChainLaw (Measure.dirac (ω j)) κ).real G) P :=
      Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ G)).trans_eq probReal_univ)
    rw [hPE]
    calc p * P.real (H j)
      _ = ∫ _ in H j, p ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in H j, (markovChainLaw (Measure.dirac (ω j)) κ).real G ∂P :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_g.integrableOn
            (hH_meas j) fun ω hω ↦ hstay (ω j) hω.2
  -- Occupation count N(ω) = ∑_{k < n} 1_{ω k > u}
  let N : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ k ∈ Finset.range n,
    ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Ioi u).indicator (fun _ ↦ (1 : ℝ)) ω
  have hN_int : Integrable N P :=
    integrable_finsetSum _ fun k _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_Ioi.preimage (measurable_pi_apply k))
  have hN_nn : ∀ ω, 0 ≤ N ω := fun ω ↦
    Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hN_exp : ∫ ω, N ω ∂P = (n : ℝ) * (1 - cdf π u) := by
    dsimp only [N]
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_Ioi.preimage (measurable_pi_apply k))]
    have hterm : ∀ k : ℕ, ∫ ω, ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Ioi u).indicator
        (fun _ ↦ (1 : ℝ)) ω ∂P = 1 - cdf π u := fun k ↦ by
      rw [integral_indicator_const 1 (measurableSet_Ioi.preimage (measurable_pi_apply k)),
        smul_eq_mul, mul_one,
        ← map_measureReal_apply (measurable_pi_apply k) measurableSet_Ioi,
        Measure.markovChainLaw_map_eval, hinv.pow_comp k, Measure.measureReal_Ioi_eq_one_sub_cdf]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let U : Set (ℕ → ℝ) := ⋃ j ∈ Finset.range (n - r), E j
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ ↦ hE_meas j
  have hN_ge : ∀ ω ∈ U, ((r : ℝ) + 1) ≤ N ω := by
    intro ω hω
    simp only [U, mem_iUnion, Finset.mem_range] at hω
    obtain ⟨j, hj, _, hωG⟩ := hω
    let S : Finset ℕ := (Finset.range (r + 1)).image (fun i ↦ j + i)
    have hS_sub : S ⊆ Finset.range n := by
      intro k hk
      simp only [S, Finset.mem_image, Finset.mem_range] at hk ⊢
      obtain ⟨i, hi, rfl⟩ := hk
      omega
    have hS_card : S.card = r + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    have hsum_S : ∑ k ∈ S, ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Ioi u).indicator
        (fun _ ↦ (1 : ℝ)) ω = (r : ℝ) + 1 := by
      have h1 : ∀ k ∈ S, ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Ioi u).indicator
          (fun _ ↦ (1 : ℝ)) ω = 1 := fun k hk ↦ by
        simp only [S, Finset.mem_image, Finset.mem_range] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        have hgt : u < ω (j + i) := by
          have := hωG i (Nat.lt_succ_iff.mp hi)
          rwa [shift_iterate_apply, Nat.add_comm] at this
        exact indicator_of_mem hgt _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [← hsum_S]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hMarkov : ((r : ℝ) + 1) * P.real U ≤ (n : ℝ) * (1 - cdf π u) := by
    calc ((r : ℝ) + 1) * P.real U
      _ = ∫ _ in U, ((r : ℝ) + 1) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in U, N ω ∂P :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hN_int.integrableOn
            hU_meas hN_ge
      _ ≤ ∫ ω, N ω ∂P := setIntegral_le_integral hN_int (ae_of_all _ hN_nn)
      _ = (n : ℝ) * (1 - cdf π u) := hN_exp
  have hsum_bound : p * P.real {ω : ℕ → ℝ | ∃ j < n - r, u + K < ω j} ≤ P.real U := by
    rw [hH_union, measureReal_biUnion_finset hH_disj (fun j _ ↦ hH_meas j), Finset.mul_sum,
      measureReal_biUnion_finset hE_disj (fun j _ ↦ hE_meas j)]
    exact Finset.sum_le_sum fun j _ ↦ hE_ge j
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hr1_pos]
  calc p * P.real {ω : ℕ → ℝ | ∃ j < n - r, u + K < ω j} * ((r : ℝ) + 1)
    _ ≤ P.real U * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_right hsum_bound hr1_pos.le
    _ = ((r : ℝ) + 1) * P.real U := mul_comm _ _
    _ ≤ (n : ℝ) * (1 - cdf π u) := hMarkov

/-- **Extremal index zero for heavy-tailed 1D RWMH** (Roberts–Rosenthal–Segers–Sousa, 2006): let
`f, h : ℝ → ℝ` be measurable probability densities (`∫⁻ x, ENNReal.ofReal (f x) = 1`,
`∫⁻ z, ENNReal.ofReal (h z) = 1`), and let `π = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`.
If `cdf π` satisfies `(1 - cdf π (u + m)) / (1 - cdf π u) → 1` as `u → +∞` for some `m > 0`, then
the stationary 1D Random-Walk Metropolis–Hastings chain `markovChainLaw π (rwmhKernel f h)` has
Leadbetter extremal index `0`. -/
theorem hasExtremalIndex_zero_rwmhKernel {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hf_prob : ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂volume = 1)
    (hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1)
    (htail : ∃ m > (0 : ℝ),
      Tendsto (fun u : ℝ ↦ (1 - cdf (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (u + m)) /
        (1 - cdf (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) u)) atTop (𝓝 1)) :
    let π : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let _ : IsMarkovKernel (rwmhKernel f h) := isMarkovKernel_rwmhKernel hf hh hh_prob
    HasExtremalIndex (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) (markovChainLaw π (rwmhKernel f h)) π 0 := by
  intro π hM
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf_prob]⟩
  have hπ_eq_norm : normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)) = π := by
    rw [normalizedDensityMeasure_def, hf_prob, inv_one, one_smul]
  have hinv : (rwmhKernel f h).Invariant π := hπ_eq_norm ▸ invariant_rwmhKernel hf hh hh_prob
  let μh : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (h z))
  have hμh_prob : IsProbabilityMeasure μh :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hh_prob]⟩
  have hlong : IsLongTailed (cdf π) := isLongTailed_cdf_of_exists_tendsto_tail_ratio htail
  have hinf : HasInfiniteRightEndpoint (cdf π) := (isLongTailed_iff.mp hlong).2.1
  have hhlaw : ∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω i) π (markovChainLaw π (rwmhKernel f h)) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, by
      rw [Measure.markovChainLaw_map_eval, hinv.pow_comp i]⟩
  set P := markovChainLaw π (rwmhKernel f h)
  rw [hasExtremalIndex_iff_forall_lt]
  refine ⟨inferInstance, hhlaw, ⟨le_rfl, zero_le_one⟩, fun τ hτ u hu ↦ ?_⟩
  rw [neg_zero, zero_mul, Real.exp_zero]
  have hu_one_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf π (u n))) atTop (𝓝 τ) :=
    hu.congr fun n ↦ by rw [survivalFun_def]
  have hsurv_zero : Tendsto (fun n : ℕ ↦ 1 - cdf π (u n)) atTop (𝓝 0) := by
    have h0 := hu_one_sub.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [mul_zero] at h0
    exact h0.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  have hu_top : Tendsto u atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [hsurv_zero.eventually (Iio_mem_nhds (hinf.one_sub_pos M))] with n hn
    by_contra hlt
    have hle : cdf π (u n) ≤ cdf π M := monotone_cdf π (not_le.mp hlt).le
    linarith
  -- Show P.real {ω | ∀ i < n, ω i ≤ u n} → 1 via P.real {ω | ∃ i < n, u n < ω i} → 0
  suffices hex_zero : Tendsto (fun n : ℕ ↦ P.real {ω : ℕ → ℝ | ∃ i < n, u n < ω i}) atTop (𝓝 0) by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - P.real {ω : ℕ → ℝ | ∃ i < n, u n < ω i}) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hex_zero
    refine h1.congr fun n ↦ ?_
    have hcompl : {ω : ℕ → ℝ | ∀ i < n, ω i ≤ u n} = {ω : ℕ → ℝ | ∃ i < n, u n < ω i}ᶜ := by
      ext ω; simp [not_lt]
    have hmeas : MeasurableSet {ω : ℕ → ℝ | ∃ i < n, u n < ω i} := by
      have heq : {ω : ℕ → ℝ | ∃ i < n, u n < ω i} =
          ⋃ i ∈ Finset.range n, (fun ω : ℕ → ℝ ↦ ω i) ⁻¹' Ioi (u n) := by
        ext ω; simp
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun i _ ↦
        measurableSet_Ioi.preimage (measurable_pi_apply i)
    rw [hcompl, probReal_compl_eq_one_sub hmeas]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  -- Choose r ≥ 1 with 2 * τ / (r + 1) < ε / 2
  let r : ℕ := max 1 (⌈4 * τ / ε⌉₊ + 1)
  have hr : 1 ≤ r := le_max_left _ _
  have hr_bound : 2 * τ / ((r : ℝ) + 1) < ε / 2 := by
    have h1 : 4 * τ / ε < (r : ℝ) + 1 := by
      have hceil : (⌈4 * τ / ε⌉₊ : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast le_max_right 1 (⌈4 * τ / ε⌉₊ + 1)
      linarith [Nat.le_ceil (4 * τ / ε)]
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hr1]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  obtain ⟨K, hK_pos, hK_half⟩ := exists_K_pow_measureReal_Ioo_ge_half (μ := μh) hr
  have hlong_K : Tendsto (fun x : ℝ ↦ (1 - cdf π (x + K)) / (1 - cdf π x)) atTop (𝓝 1) :=
    (isLongTailed_iff_pos_add.mp hlong).2.2 K hK_pos
  -- Bound the gap term n * (cdf π (u n + K) - cdf π (u n)) → 0
  have hgap_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * (cdf π (u n + K) - cdf π (u n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 - cdf π (u n + K)) / (1 - cdf π (u n))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlong_K.comp hu_top)
    have hprod := hu_one_sub.mul h1
    rw [mul_zero] at hprod
    refine hprod.congr fun n ↦ ?_
    have hpos : 1 - cdf π (u n) ≠ 0 := (hinf.one_sub_pos _).ne'
    field_simp [hpos]; ring
  -- Bound the tail block r * (1 - cdf π (u n)) → 0
  have htail_zero : Tendsto (fun n : ℕ ↦ (r : ℝ) * (1 - cdf π (u n))) atTop (𝓝 0) := by
    simpa using hsurv_zero.const_mul (r : ℝ)
  -- Bound the main term 2 * (n / (r + 1)) * (1 - cdf π (u n)) → 2 * τ / (r + 1)
  have hmain_lim : Tendsto (fun n : ℕ ↦ 2 * (((n : ℝ) / ((r : ℝ) + 1)) * (1 - cdf π (u n))))
      atTop (𝓝 (2 * τ / ((r : ℝ) + 1))) := by
    have h := (hu_one_sub.div_const ((r : ℝ) + 1)).const_mul 2
    rw [← mul_div_assoc] at h
    exact h.congr fun n ↦ by ring
  have hsum_lim : Tendsto (fun n : ℕ ↦
      2 * (((n : ℝ) / ((r : ℝ) + 1)) * (1 - cdf π (u n))) +
        (n : ℝ) * (cdf π (u n + K) - cdf π (u n)) +
        (r : ℝ) * (1 - cdf π (u n))) atTop (𝓝 (2 * τ / ((r : ℝ) + 1))) := by
    simpa using (hmain_lim.add hgap_zero).add htail_zero
  filter_upwards [eventually_gt_atTop r,
    hsum_lim.eventually (Iio_mem_nhds (hr_bound.trans (half_lt_self hε)))] with n hn hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  -- Decompose {∃ i < n, ω i > u n} into three events
  let A₁ : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∃ j < n - r, u n + K < ω j}
  let A₂ : Set (ℕ → ℝ) := ⋃ j ∈ Finset.range (n - r), (fun ω : ℕ → ℝ ↦ ω j) ⁻¹' Ioc (u n) (u n + K)
  let A₃ : Set (ℕ → ℝ) := ⋃ j ∈ Finset.Ico (n - r) n, (fun ω : ℕ → ℝ ↦ ω j) ⁻¹' Ioi (u n)
  have hcov : {ω : ℕ → ℝ | ∃ i < n, u n < ω i} ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro ω ⟨i, hi, hωi⟩
    by_cases hir : i < n - r
    · by_cases hbig : u n + K < ω i
      · exact Or.inl (Or.inl ⟨i, hir, hbig⟩)
      · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr hir) ⟨hωi, not_lt.mp hbig⟩))
    · exact Or.inr (mem_biUnion (Finset.mem_Ico.mpr ⟨not_lt.mp hir, hi⟩) hωi)
  have hA₁_le : P.real A₁ ≤ 2 * (((n : ℝ) / ((r : ℝ) + 1)) * (1 - cdf π (u n))) := by
    have hocc := occupation_count_markov_bound (κ := rwmhKernel f h) (u := u n) (K := K) hinv hn
      (p := 1 / 2) fun x hx ↦ hK_half.trans
        (pow_measureReal_Ioo_le_markovChainLaw_forall_gt hf hh hh_prob (u := u n) hK_pos hr hx)
    linarith
  have hA₂_le : P.real A₂ ≤ (n : ℝ) * (cdf π (u n + K) - cdf π (u n)) := by
    calc P.real A₂
      _ ≤ ∑ j ∈ Finset.range (n - r), P.real ((fun ω : ℕ → ℝ ↦ ω j) ⁻¹' Ioc (u n) (u n + K)) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.range (n - r), (cdf π (u n + K) - cdf π (u n)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioc,
            Measure.markovChainLaw_map_eval, hinv.pow_comp j,
            Measure.measureReal_Ioc_eq_cdf_sub π (by linarith)]
      _ = ((n - r : ℕ) : ℝ) * (cdf π (u n + K) - cdf π (u n)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (cdf π (u n + K) - cdf π (u n)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n r))
            (sub_nonneg.mpr (monotone_cdf π (by linarith)))
  have hA₃_le : P.real A₃ ≤ (r : ℝ) * (1 - cdf π (u n)) := by
    calc P.real A₃
      _ ≤ ∑ j ∈ Finset.Ico (n - r) n, P.real ((fun ω : ℕ → ℝ ↦ ω j) ⁻¹' Ioi (u n)) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.Ico (n - r) n, (1 - cdf π (u n)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioi,
            Measure.markovChainLaw_map_eval, hinv.pow_comp j,
            Measure.measureReal_Ioi_eq_one_sub_cdf]
      _ = (r : ℝ) * (1 - cdf π (u n)) := by
          rw [Finset.sum_const, Nat.card_Ico, show n - (n - r) = r by omega, nsmul_eq_mul]
  have hunion_le : P.real {ω : ℕ → ℝ | ∃ i < n, u n < ω i} ≤ P.real A₁ + P.real A₂ + P.real A₃ :=
    (measureReal_mono hcov).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  linarith

end RRSSEExtremalIndexZero

/-! ### 4. Concrete Heavy-Tailed Witness: Pareto Target with Uniform Proposal -/

section ParetoUniformWitness

private lemma lintegral_pareto_density_Ioi (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (2 / (x + 1) ^ 3) ∂volume = ENNReal.ofReal (((a + 1) ^ 2)⁻¹) := by
  let F : ℝ → ℝ := fun t ↦ -(((t + 1) ^ 2)⁻¹)
  have hF_cont : ContinuousWithinAt F (Ici a) a := by
    have ha1 : (a + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    exact ((((continuousAt_id.add continuousAt_const).pow 2).inv₀ ha1).neg).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt F (2 / (x + 1) ^ 3) x := by
    intro x hx
    have hx1 : x + 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
    have hsq : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2) (2 * (x + 1) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).add_const (1 : ℝ)).pow 2
    have hinv := hsq.inv (pow_ne_zero 2 hx1)
    convert hinv.neg using 1
    field_simp [hx1]; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ ((t + 1) ^ 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1)
    simpa [F] using h2.neg
  have hint : IntegrableOn (fun x : ℝ ↦ 2 / (x + 1) ^ 3) (Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont hderiv
      (fun x hx ↦ by
        have hx1 : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
        positivity) hlim
  have hval : ∫ x in Ioi a, (2 / (x + 1) ^ 3) ∂volume = ((a + 1) ^ 2)⁻¹ := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hderiv hint hlim
    simpa [F] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      have : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
      positivity), hval]

/-- **Concrete heavy-tailed RWMH witness**: the Pareto density
`f(x) = if 0 ≤ x then 2 / (x + 1)^3 else 0` with uniform symmetric proposal
`h(z) = if |z| ≤ 1 then 1/2 else 0` simultaneously satisfies:
1. reversibility, stationarity, pointwise TV ergodicity on `[0, ∞)`, Harris recurrence on `[0, ∞)`,
   and uniform Rosenblatt `α`-mixing (`rwmhKernel_harris_ergodic_mixing`); and
2. Leadbetter extremal index `0` (`hasExtremalIndex_zero_rwmhKernel`). -/
theorem rwmhKernel_pareto_unif_harris_mixing_extremal_zero :
    let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then 2 / (x + 1) ^ 3 else 0
    let h : ℝ → ℝ := fun z ↦ if |z| ≤ 1 then (1 / 2 : ℝ) else 0
    let π : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
    ∃ (_ : IsMarkovKernel (rwmhKernel f h)),
      (rwmhKernel f h).IsReversible π ∧
      (rwmhKernel f h).Invariant π ∧
      (∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ ↦ tvDist ((rwmhKernel f h ^ n : Kernel ℝ ℝ) x) π)
        atTop (𝓝 0)) ∧
      (rwmhKernel f h).IsHarrisRecurrentOn π (Ici (0 : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ (k : ℕ) {A B : Set (ℕ → ℝ)},
        MeasurableSet[Filtration.piLE k] A →
        MeasurableSet[tailFamily (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (k + r)] B →
        |(markovChainLaw π (rwmhKernel f h)).real (A ∩ B) -
          (markovChainLaw π (rwmhKernel f h)).real A *
            (markovChainLaw π (rwmhKernel f h)).real B| ≤ ε) ∧
      HasExtremalIndex (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) (markovChainLaw π (rwmhKernel f h)) π 0 := by
  intro f h π
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ici
      (measurable_const.div ((measurable_id.add measurable_const).pow_const 3)) measurable_const
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp [f]; split_ifs with hx
    · have : 0 < x + 1 := by linarith
      positivity
    · exact le_rfl
  have hS_eq : {x : ℝ | 0 < f x} = Ici (0 : ℝ) := by
    ext x; simp only [mem_ofPred_eq, mem_Ici, f]
    split_ifs with hx
    · have : 0 < x + 1 := by linarith
      exact ⟨fun _ ↦ hx, fun _ ↦ by positivity⟩
    · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h0 ↦ absurd h0 hx⟩
  have hS_conn : IsConnected {x : ℝ | 0 < f x} := hS_eq ▸ isConnected_Ici
  have hf_prob : ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂volume = 1 := by
    have hIci : ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂volume =
        ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (2 / (x + 1) ^ 3) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 ≤ x <;> simp [f, hx]
    rw [hIci, setLIntegral_congr Ioi_ae_eq_Ici.symm, lintegral_pareto_density_Ioi 0 le_rfl]
    norm_num
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn), hf_prob]
    exact ENNReal.one_lt_top
  have hh_symm : ∀ z : ℝ, h (-z) = h z := fun z ↦ by simp [h, abs_neg]
  have hh_prob : ∫⁻ z : ℝ, ENNReal.ofReal (h z) ∂volume = 1 := by
    have hIcc : (fun z : ℝ ↦ ENNReal.ofReal (h z)) =
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) := by
      ext z
      have hiff : |z| ≤ 1 ↔ z ∈ Icc (-1 : ℝ) 1 := abs_le
      by_cases hz : |z| ≤ 1
      · simp [h, hz, hiff.mp hz]
      · simp [h, hz, mt hiff.mpr hz]
    rw [hIcc, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hh_lb : ∀ z : ℝ, |z| ≤ (1 : ℝ) → (1 / 2 : ℝ) ≤ h z := fun z hz ↦ by simp [h, hz]
  have hM : IsMarkovKernel (rwmhKernel f h) := isMarkovKernel_rwmhKernel hf_meas hh_meas hh_prob
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf_prob]⟩
  have hπ_norm : normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x)) = π := by
    rw [normalizedDensityMeasure_def, hf_prob, inv_one, one_smul]
  have htail_eq : ∀ u : ℝ, 0 ≤ u → 1 - cdf π u = ((u + 1) ^ 2)⁻¹ := fun u hu ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real,
      withDensity_apply _ measurableSet_Ioi]
    have hcongr : ∫⁻ x in Ioi u, ENNReal.ofReal (f x) ∂volume =
        ∫⁻ x in Ioi u, ENNReal.ofReal (2 / (x + 1) ^ 3) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        simp [f, show 0 ≤ x by linarith [mem_Ioi.mp hx]]
    rw [hcongr, lintegral_pareto_density_Ioi u hu, ENNReal.toReal_ofReal (by positivity)]
  have htail_lim : Tendsto (fun u : ℝ ↦ (1 - cdf π (u + 1)) / (1 - cdf π u)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun u : ℝ ↦ ((u + 1) / (u + 2)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ ↦ 1 - (u + 2)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id))
      have hsq : Tendsto (fun u : ℝ ↦ (1 - (u + 2)⁻¹) ^ 2) atTop (𝓝 1) := by
        simpa using h1.pow 2
      refine hsq.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      have hu2 : u + 2 ≠ 0 := by linarith
      congr 1; field_simp [hu2]; ring
    refine hrat.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only
    rw [htail_eq (u + 1) (by linarith), htail_eq u hu]
    have hu1 : u + 1 ≠ 0 := by linarith
    have hu2 : u + 2 ≠ 0 := by linarith
    rw [show u + 1 + 1 = u + 2 by ring]
    field_simp [hu1, hu2]
  have hharris := rwmhKernel_harris_ergodic_mixing hf_meas hf_nn hf_int hS_conn
    (a₀ := 0) (b₀ := 1) zero_lt_one (by dsimp [f]; norm_num) (by dsimp [f]; norm_num)
    hh_meas hh_symm hh_prob (η := 1) (k_h := 1 / 2) zero_lt_one (by norm_num) hh_lb
  rw [hπ_norm, hS_eq] at hharris
  refine ⟨hM, hharris.1, hharris.2.1, fun x hx ↦ hharris.2.2.1 x ?_,
    hharris.2.2.2.1, hharris.2.2.2.2,
    hasExtremalIndex_zero_rwmhKernel hf_meas hh_meas hf_prob hh_prob
      ⟨1, zero_lt_one, htail_lim⟩⟩
  have hmem : x ∈ {t : ℝ | 0 < f t} := hS_eq.symm ▸ hx
  exact hmem

end ParetoUniformWitness

end ProbabilityTheory

end
