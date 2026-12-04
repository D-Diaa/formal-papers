module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import PaperLib.Probability.JumpDirichletHeatKernel.BrownianPathContinuity
import PaperLib.Probability.JumpDirichletHeatKernel.BrownianPathMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Brownian Rational-Path Exit Times and Dyadic Stopping-Time Bounds

Under standard Lean axioms, stopping-time approximation inequalities for the Brownian ($\alpha =
2$) specialization
of `ProbabilityTheory.IsIsotropicStableExitProcess` on $\mathbb{R}^d$ ($d \ge 1$):

* measurable rational-time exit-time functionals on $\mathbb{Q}_{\ge 0} \to \mathbb{R}^d$ agreeing
  pathwise with the continuous-time first exit time along continuous paths,
* dyadic stopping-grid reduction of $L^q$ domain-perturbation moments
  $\int_\Omega |\tau_D - \tau_{D \cap G}|_\infty^q\,d\mathbb{P}_x$ to boundary-distance moment
  bounds on $D$,
* dyadic stopping-grid one-step concentric-shell survival contraction across
  $\partial B(Q, R) \to \partial B(Q, 2 R)$.

## Main declarations

* `IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_rpow_le_of_exitTime_bound`: reduction of
  $L^q$ exit-time perturbation moments to pointwise boundary-distance moment bounds.
* `ProbabilityTheory.IsIsotropicStableExitProcess.prob_exitTime_gt_ball_mul_le`: one-step
  concentric-shell survival contraction across $\partial B(Q, R) \to \partial B(Q, 2 R)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 3. Rational-Path Exit Times and Dyadic Stopping-Time Bounds -/

section DyadicStoppingBounds

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private def hitBySet (V : Set (EuclideanSpace ℝ (Fin d))) (q : NonnegRatTime) :
    Set (NonnegRatTime → EuclideanSpace ℝ (Fin d)) :=
  ⋂ m : ℕ, ⋃ r : {r : NonnegRatTime // r.1 ≤ q.1},
    {γ | boundaryDist V (γ r.1) < ((m : ℝ) + 1)⁻¹}

private noncomputable def ratExitTime (V : Set (EuclideanSpace ℝ (Fin d)))
    (γ : NonnegRatTime → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ (q : NonnegRatTime) (_ : γ ∈ hitBySet V q), ENNReal.ofReal (q.1 : ℝ)

private lemma measurableSet_hitBySet (V : Set (EuclideanSpace ℝ (Fin d))) (q : NonnegRatTime) :
    MeasurableSet (hitBySet V q) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun r ↦
    ((continuous_boundaryDist V).measurable.comp (measurable_pi_apply r.1))
      isOpen_Iio.measurableSet

omit [MeasurableSpace Ω] in
private lemma measurableSet_preimage_hitBySet_pathPastSigma
    (V : Set (EuclideanSpace ℝ (Fin d))) {q : NonnegRatTime} {s : ℝ} (hqs : (q.1 : ℝ) ≤ s) :
    MeasurableSet[pathPastSigma X s] (shiftedRationalPath X 0 ⁻¹' hitBySet V q) := by
  have heq : shiftedRationalPath X 0 ⁻¹' hitBySet V q =
      ⋂ m : ℕ, ⋃ r : {r : NonnegRatTime // r.1 ≤ q.1},
        X (r.1.1 : ℝ) ⁻¹' {y | boundaryDist V y < ((m : ℝ) + 1)⁻¹} := by
    ext ω; simp [hitBySet, shiftedRationalPath_apply]
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun r ↦
    measurable_X_pathPastSigma (Rat.cast_nonneg.mpr r.1.2)
      ((Rat.cast_le.mpr r.2).trans hqs)
      ((continuous_boundaryDist V).measurable isOpen_Iio.measurableSet)

private lemma measurable_ratExitTime (V : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (ratExitTime V) := by
  have heq : ratExitTime V = fun γ ↦
      ⨅ q : NonnegRatTime, (hitBySet V q).indicator (fun _ ↦ ENNReal.ofReal (q.1 : ℝ)) γ +
        (hitBySet V q)ᶜ.indicator (fun _ ↦ ⊤) γ := by
    ext γ
    simp only [ratExitTime]
    refine iInf_congr fun q ↦ ?_
    by_cases h : γ ∈ hitBySet V q <;> simp [h]
  rw [heq]
  exact Measurable.iInf fun q ↦
    (measurable_const.indicator (measurableSet_hitBySet V q)).add
      (measurable_const.indicator (measurableSet_hitBySet V q).compl)

private lemma compl_nonempty_of_isBounded (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin d) := ((max R 0 + 1) / ‖v‖) • v
  refine ⟨w, fun hwD ↦ ?_⟩
  have hle : dist w 0 ≤ R := hR hwD
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hvpos.ne'] at hle
  linarith [le_max_left R 0]

private lemma mem_hitBySet_iff_of_continuousOn {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Ici 0)) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hVc : Vᶜ.Nonempty) {s : ℝ} (hs : 0 ≤ s) (q : NonnegRatTime) :
    (fun r : NonnegRatTime ↦ f (s + (r.1 : ℝ))) ∈ hitBySet V q ↔
      ∃ u ∈ Icc (0 : ℝ) (q.1 : ℝ), f (s + u) ∉ V := by
  constructor
  · intro h
    have hex : ∀ m : ℕ, ∃ r : {r : NonnegRatTime // r.1 ≤ q.1},
        boundaryDist V (f (s + (r.1.1 : ℝ))) < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
      have hm := mem_iInter.mp h m
      simpa using hm
    choose r hr using hex
    have hmem_Icc : ∀ m : ℕ, ((r m).1.1 : ℝ) ∈ Icc (0 : ℝ) (q.1 : ℝ) := fun m ↦
      ⟨Rat.cast_nonneg.mpr (r m).1.2, Rat.cast_le.mpr (r m).2⟩
    obtain ⟨u, hu, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
    refine ⟨u, hu, ?_⟩
    have hf_sub : Tendsto (fun n ↦ boundaryDist V (f (s + ((r (φ n)).1.1 : ℝ)))) atTop
        (nhds (boundaryDist V (f (s + u)))) := by
      have hcomp : ContinuousOn (fun v : ℝ ↦ boundaryDist V (f (s + v))) (Ici 0) :=
        (continuous_boundaryDist V).comp_continuousOn <|
          hf.comp (continuous_const.add continuous_id).continuousOn fun v hv ↦
            add_nonneg hs hv
      have htw : Tendsto (fun n ↦ ((r (φ n)).1.1 : ℝ)) atTop (nhdsWithin u (Ici 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Eventually.of_forall fun n ↦ (hmem_Icc (φ n)).1)
      exact (hcomp u hu.1).tendsto.comp htw
    have hzero : Tendsto (fun n ↦ boundaryDist V (f (s + ((r (φ n)).1.1 : ℝ)))) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop |>.atTop_add tendsto_const_nhds))
        (fun n ↦ boundaryDist_nonneg V _) (fun n ↦ (hr (φ n)).le)
    have hbd0 : boundaryDist V (f (s + u)) = 0 := tendsto_nhds_unique hf_sub hzero
    intro hmemV
    exact (boundaryDist_pos_of_isOpen hV hVc hmemV).ne' hbd0
  · rintro ⟨u, ⟨hu0, huq⟩, hnotV⟩
    rw [hitBySet, mem_iInter]
    intro m
    rw [mem_iUnion]
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · refine ⟨⟨⟨0, le_rfl⟩, q.2⟩, ?_⟩
      simp only [mem_ofPred_eq, Rat.cast_zero, boundaryDist_eq_zero_of_notMem hnotV]
      positivity
    · have hcomp : ContinuousWithinAt (fun v : ℝ ↦ boundaryDist V (f (s + v))) (Ici 0) u :=
        ((continuous_boundaryDist V).continuousAt.comp_continuousWithinAt
          ((hf (s + u) (add_nonneg hs hu0)).comp
            (continuous_const.add continuous_id).continuousWithinAt
            (fun v hv ↦ add_nonneg hs hv)))
      have hnhds : {v | boundaryDist V (f (s + v)) < ((m : ℝ) + 1)⁻¹} ∈ nhdsWithin u (Ici 0) :=
        hcomp.preimage_mem_nhdsWithin <| isOpen_Iio.mem_nhds <| by
          change boundaryDist V (f (s + u)) < ((m : ℝ) + 1)⁻¹
          rw [boundaryDist_eq_zero_of_notMem hnotV]; positivity
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_rat_btwn (max_lt hupos (sub_lt_self u hδ_pos))
      have hr₀_nn : (0 : ℚ) ≤ r₀ :=
        Rat.cast_nonneg.mp (le_of_lt ((le_max_left _ _).trans_lt hr₀_lo))
      have hr₀_le : r₀ ≤ q.1 := Rat.cast_le.mp (hr₀_hi.le.trans huq)
      refine ⟨⟨⟨r₀, hr₀_nn⟩, hr₀_le⟩, hδ ⟨?_, Rat.cast_nonneg.mpr hr₀_nn⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr₀_hi)]
      linarith [(le_max_right _ _).trans_lt hr₀_lo]

private lemma exitTime_attained_of_continuousOn {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Ici 0)) {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    {s : ℝ} (hs : 0 ≤ s)
    (hfin : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V} < ⊤) :
    f (s + (sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V}).toReal) ∉
      V := by
  set τ := sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V}
  have hex : ∀ m : ℕ, ∃ u : ℝ, 0 ≤ u ∧ u < τ.toReal + ((m : ℝ) + 1)⁻¹ ∧ f (s + u) ∉ V := by
    intro m
    have hlt : τ < ENNReal.ofReal (τ.toReal + ((m : ℝ) + 1)⁻¹) := by
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      calc τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hfin.ne).symm
        _ < ENNReal.ofReal (τ.toReal + ((m : ℝ) + 1)⁻¹) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hpos)
    obtain ⟨r, ⟨u, hu0, rfl, huV⟩, hru⟩ := sInf_lt_iff.mp hlt
    exact ⟨u, hu0, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hru, huV⟩
  choose u hu0 hult huV using hex
  have hge : ∀ m : ℕ, τ.toReal ≤ u m := fun m ↦ by
    have hle : τ ≤ ENNReal.ofReal (u m) := sInf_le ⟨u m, hu0 m, rfl, huV m⟩
    exact (ENNReal.toReal_le_of_le_ofReal (hu0 m) hle)
  have htend : Tendsto u atTop (nhds τ.toReal) := by
    have htop : Tendsto (fun m : ℕ ↦ τ.toReal + ((m : ℝ) + 1)⁻¹) atTop (nhds (τ.toReal + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at htop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hge
      (fun m ↦ (hult m).le)
  have hf_lim : Tendsto (fun m ↦ f (s + u m)) atTop (nhds (f (s + τ.toReal))) := by
    have htw : Tendsto (fun m ↦ s + u m) atTop (nhdsWithin (s + τ.toReal) (Ici 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.add htend)
        (Eventually.of_forall fun m ↦ add_nonneg hs (hu0 m))
    exact (hf (s + τ.toReal) (add_nonneg hs ENNReal.toReal_nonneg)).tendsto.comp htw
  exact hV.isClosed_compl.mem_of_tendsto hf_lim (Eventually.of_forall huV)

private lemma mem_hitBySet_iff_sInf_le {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Ici 0)) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hVc : Vᶜ.Nonempty) {s : ℝ} (hs : 0 ≤ s) (q : NonnegRatTime) :
    (fun r : NonnegRatTime ↦ f (s + (r.1 : ℝ))) ∈ hitBySet V q ↔
      sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V} ≤
        ENNReal.ofReal (q.1 : ℝ) := by
  rw [mem_hitBySet_iff_of_continuousOn hf hV hVc hs q]
  constructor
  · rintro ⟨u, ⟨hu0, huq⟩, huV⟩
    have hle : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V} ≤
        ENNReal.ofReal u := sInf_le ⟨u, hu0, rfl, huV⟩
    exact hle.trans (ENNReal.ofReal_le_ofReal huq)
  · intro hle
    have hfin : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V} < ⊤ :=
      lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    exact ⟨_, ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.mpr q.2) hle⟩,
      exitTime_attained_of_continuousOn hf hV hs hfin⟩

private lemma ratExitTime_eq_sInf_of_continuousOn {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Ici 0)) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hVc : Vᶜ.Nonempty) {s : ℝ} (hs : 0 ≤ s) :
    ratExitTime V (fun r : NonnegRatTime ↦ f (s + (r.1 : ℝ))) =
      sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V} := by
  set τ := sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V}
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro r ⟨u, hu0, rfl, huV⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases htop : ε = ⊤
    · simp [htop]
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show u < u + ε.toReal by
      linarith [ENNReal.toReal_pos hε.ne' htop])
    have hq_nn : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (hu0.trans hq_lo.le)
    have hmem : (fun r : NonnegRatTime ↦ f (s + (r.1 : ℝ))) ∈ hitBySet V ⟨q, hq_nn⟩ :=
      (mem_hitBySet_iff_of_continuousOn hf hV hVc hs ⟨q, hq_nn⟩).mpr ⟨u, ⟨hu0, hq_lo.le⟩, huV⟩
    calc ratExitTime V (fun r : NonnegRatTime ↦ f (s + (r.1 : ℝ)))
        ≤ ENNReal.ofReal (q : ℝ) := iInf₂_le (⟨q, hq_nn⟩ : NonnegRatTime) hmem
      _ ≤ ENNReal.ofReal (u + ε.toReal) := ENNReal.ofReal_le_ofReal hq_hi.le
      _ = ENNReal.ofReal u + ε := by
          rw [ENNReal.ofReal_add hu0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  · refine le_iInf fun q ↦ le_iInf fun hq ↦ ?_
    exact (mem_hitBySet_iff_sInf_le hf hV hVc hs q).mp hq

private lemma sInf_exit_le_add_shift (f : ℝ → EuclideanSpace ℝ (Fin d))
    (V : Set (EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 ≤ s) :
    sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f u ∉ V} ≤
      ENNReal.ofReal s +
        sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ f (s + u) ∉ V} := by
  rw [← tsub_le_iff_left]
  refine le_sInf ?_
  rintro r ⟨u, hu0, rfl, huV⟩
  rw [tsub_le_iff_left, ← ENNReal.ofReal_add hs hu0]
  exact sInf_le ⟨s + u, add_nonneg hs hu0, rfl, huV⟩

/-- Perturbation-moment reduction for Brownian ($\alpha = 2$) exit-time processes: if
$\int_\Omega \tau_D^q\,d\mathbb{P}_y \le \mathrm{ofReal}(M\,\delta_D(y)^\beta)$ holds for all
$y \in D$, then for every open set $G \subseteq \mathbb{R}^d$ and every $x \in \mathbb{R}^d$,
$\int_\Omega |\tau_D - \tau_{D \cap G}|_\infty^q\,d\mathbb{P}_x \le
\mathrm{ofReal}(M\,\mathrm{boundaryDistSup}(D, D \setminus G)^\beta)$. -/
theorem IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_rpow_le_of_exitTime_bound
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {D G : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hG_open : IsOpen G)
    {M β q : ℝ} (hM : 0 ≤ M) (hβ : 0 < β) (hq : 1 ≤ q)
    (hbound : ∀ y ∈ D, ∫⁻ ω, exitTime D ω ^ q ∂(prob y) ≤
      ENNReal.ofReal (M * boundaryDist D y ^ β))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
      ENNReal.ofReal (M * boundaryDistSup D (D \ G) ^ β) := by
  have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
  let U := D ∩ G
  have hU_open : IsOpen U := hD_open.inter hG_open
  have hU_bdd : Bornology.IsBounded U := hD_bdd.subset inter_subset_left
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_isBounded hsys.one_le_dim hD_bdd
  have hUc : Uᶜ.Nonempty := hDc.mono (compl_subset_compl.mpr inter_subset_left)
  have hrat_bound : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω', ratExitTime D (shiftedRationalPath X 0 ω') ^ q ∂(prob y) ≤
        ENNReal.ofReal (M * boundaryDist D y ^ β) := fun y ↦ by
    have hae : (fun ω' ↦ ratExitTime D (shiftedRationalPath X 0 ω') ^ q) =ᵐ[prob y]
        fun ω' ↦ exitTime D ω' ^ q := by
      filter_upwards [hsys.ae_continuousOn_Ici hα y, hsys.ae_exitTime_eq_sInf hD_open y]
        with ω' hcont hτ
      have hrat := ratExitTime_eq_sInf_of_continuousOn hcont hD_open hDc le_rfl
      simp only [zero_add] at hrat
      change ratExitTime D (fun r ↦ X (0 + (r.1 : ℝ)) ω') ^ q = exitTime D ω' ^ q
      simp only [zero_add]
      rw [hrat, hτ]
    rw [lintegral_congr_ae hae]
    by_cases hy : y ∈ D
    · exact hbound y hy
    · have h0 : (fun ω' ↦ exitTime D ω' ^ q) =ᵐ[prob y] fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [hsys.exitTime_eq_zero_of_notMem_ae hD_open hy] with ω' hω'
        change exitTime D ω' = 0 at hω'
        rw [hω', ENNReal.zero_rpow_of_pos (by linarith)]
      rw [lintegral_congr_ae h0, lintegral_zero]
      exact bot_le
  let t : ℕ → ℕ → NonnegRatTime := fun n j ↦ ⟨(j : ℚ) / (2 : ℚ) ^ n, by positivity⟩
  have ht_coe : ∀ n j : ℕ, ((t n j).1 : ℝ) = (j : ℝ) / (2 : ℝ) ^ n := fun n j ↦ by
    simp [t]
  let H : ℕ → ℕ → Set Ω := fun n j ↦ shiftedRationalPath X 0 ⁻¹' hitBySet U (t n j)
  let A : ℕ → ℕ → Set Ω := fun n j ↦ match j with
    | 0 => H n 0
    | j + 1 => H n (j + 1) \ H n j
  have hH_past : ∀ n j : ℕ, MeasurableSet[pathPastSigma X ((t n j).1 : ℝ)] (H n j) := fun n j ↦
    measurableSet_preimage_hitBySet_pathPastSigma U le_rfl
  have hA_past : ∀ n j : ℕ, MeasurableSet[pathPastSigma X ((t n j).1 : ℝ)] (A n j) := fun n j ↦ by
    cases j with
    | zero => exact hH_past n 0
    | succ j =>
      have hle : ((t n j).1 : ℝ) ≤ ((t n (j + 1)).1 : ℝ) := by
        rw [ht_coe, ht_coe]; gcongr; exact_mod_cast Nat.le_succ j
      exact (hH_past n (j + 1)).diff (pathPastSigma_mono hle _ (hH_past n j))
  have hA_meas : ∀ n j : ℕ, MeasurableSet (A n j) := fun n j ↦
    pathPastSigma_le hsys _ _ (hA_past n j)
  have hH_mono : ∀ n, Monotone (H n) := fun n j₁ j₂ hle ω hω ↦ by
    simp only [H, mem_preimage, hitBySet, mem_iInter, mem_iUnion] at hω ⊢
    intro m
    obtain ⟨r, hr⟩ := hω m
    have hqle : (t n j₁).1 ≤ (t n j₂).1 := by
      dsimp only [t]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
    exact ⟨⟨r.1, r.2.trans hqle⟩, hr⟩
  have hA_disj : ∀ n, Pairwise (Function.onFun Disjoint (A n)) := fun n j₁ j₂ hne ↦ by
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this j₂ j₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₂ ≠ 0)
    have hsub1 : A n j₁ ⊆ H n j₁ := by cases j₁ <;> [exact Subset.rfl; exact sdiff_subset]
    exact h2.2 (hH_mono n (Nat.lt_succ_iff.mp hlt) (hsub1 h1))
  let F : (NonnegRatTime → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun γ ↦ ratExitTime D γ ^ q
  have hF_meas : Measurable F := (measurable_ratExitTime D).pow_const q
  let remQ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ∑' j : ℕ, (A n j).indicator (fun ω' ↦ F (shiftedRationalPath X ((t n j).1 : ℝ) ω')) ω
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ∑' j : ℕ, (A n j).indicator
      (fun ω' ↦ ENNReal.ofReal (M * boundaryDist D (X ((t n j).1 : ℝ) ω') ^ β)) ω
  have hremQ_meas : ∀ n, Measurable (remQ n) := fun n ↦
    Measurable.tsum fun j ↦
      (hF_meas.comp (hsys.measurable_shiftedRationalPath (Rat.cast_nonneg.mpr (t n j).2))).indicator
        (hA_meas n j)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    Measurable.tsum fun j ↦
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          (((continuous_boundaryDist D).measurable.comp
            (hsys.measurable_X (Rat.cast_nonneg.mpr (t n j).2))).pow_const β))).indicator
        (hA_meas n j)
  have hstep_int : ∀ n, ∫⁻ ω, remQ n ω ∂(prob x) ≤ ∫⁻ ω, g n ω ∂(prob x) := fun n ↦ by
    dsimp only [remQ, g]
    have hm1 : ∀ j, AEMeasurable
        ((A n j).indicator (fun ω' ↦ F (shiftedRationalPath X ((t n j).1 : ℝ) ω'))) (prob x) :=
      fun j ↦ ((hF_meas.comp
        (hsys.measurable_shiftedRationalPath (Rat.cast_nonneg.mpr (t n j).2))).indicator
        (hA_meas n j)).aemeasurable
    have hm2 : ∀ j, AEMeasurable ((A n j).indicator
        (fun ω' ↦ ENNReal.ofReal (M * boundaryDist D (X ((t n j).1 : ℝ) ω') ^ β))) (prob x) :=
      fun j ↦ ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (((continuous_boundaryDist D).measurable.comp
          (hsys.measurable_X (Rat.cast_nonneg.mpr (t n j).2))).pow_const β))).indicator
        (hA_meas n j)).aemeasurable
    rw [lintegral_tsum hm1, lintegral_tsum hm2]
    refine tsum_le_tsum fun j ↦ ?_
    rw [lintegral_indicator (hA_meas n j), lintegral_indicator (hA_meas n j),
      (hsys.markov_shiftedRationalPath_lintegral hF_meas).2
        (Rat.cast_nonneg.mpr (t n j).2) (hA_past n j) x]
    exact lintegral_mono fun ω ↦ hrat_bound (X ((t n j).1 : ℝ) ω)
  have ⟨w₀, hw₀⟩ := hDc
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_closedBall w₀
  let K₀ : ℝ := max R₀ 0
  have hbd_unif : ∀ z : EuclideanSpace ℝ (Fin d), boundaryDist D z ≤ K₀ := fun z ↦ by
    by_cases hz : z ∈ D
    · exact (boundaryDist_le_dist_of_notMem hw₀).trans ((hR₀ hz).trans (le_max_left _ _))
    · rw [boundaryDist_eq_zero_of_notMem hz]; exact le_max_right _ _
  have hg_bound : ∀ n, g n ≤ᵐ[prob x] fun _ ↦ ENNReal.ofReal (M * K₀ ^ β) := fun n ↦
    ae_of_all _ fun ω ↦ by
      by_cases hex : ∃ j : ℕ, ω ∈ A n j
      · rcases hex with ⟨j, hj⟩
        have htsum : g n ω =
            ENNReal.ofReal (M * boundaryDist D (X ((t n j).1 : ℝ) ω) ^ β) := by
          dsimp only [g]
          rw [tsum_eq_single j]
          · exact Set.indicator_of_mem hj _
          · intro k hkj
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj n hkj.symm) hj) _
        rw [htsum]
        exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boundaryDist_nonneg D _) (hbd_unif _) hβ.le) hM
      · push Not at hex
        have h0 : g n ω = 0 := by
          dsimp only [g]
          rw [tsum_eq_zero_iff]
          intro j; exact Set.indicator_of_notMem (hex j) _
        rw [h0]; exact bot_le
  let gLim : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (M * boundaryDist D (X (exitTime U ω).toReal ω) ^ β)
  have hΩ₀ : ∀ᵐ ω ∂(prob x),
      ennrealAbsDiff (exitTime D ω) (exitTime U ω) ^ q ≤ liminf (fun n ↦ remQ n ω) atTop ∧
      Tendsto (fun n ↦ g n ω) atTop (nhds (gLim ω)) ∧
      gLim ω ≤ ENNReal.ofReal (M * boundaryDistSup D (D \ G) ^ β) := by
    filter_upwards [hsys.ae_continuousOn_Ici hα x, hsys.ae_exitTime_eq_sInf hD_open x,
      hsys.ae_exitTime_eq_sInf hU_open x, hsys.ae_exitTime_lt_top hU_open hU_bdd x]
      with ω hcont hτD hτU hUfin
    have hpath0 : shiftedRationalPath X 0 ω = fun r ↦ X (r.1 : ℝ) ω := by
      ext r; simp [shiftedRationalPath_apply]
    let σ : ℝ := (exitTime U ω).toReal
    have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
    have hU_le_D : exitTime U ω ≤ exitTime D ω := by
      rw [hτU, hτD]
      exact sInf_le_sInf fun r ⟨s, hs, hr, hnot⟩ ↦ ⟨s, hs, hr, fun hmem ↦ hnot hmem.1⟩
    let jn : ℕ → ℕ := fun n ↦ ⌈σ * (2 : ℝ) ^ n⌉₊
    have hmem_A : ∀ n, ω ∈ A n (jn n) := fun n ↦ by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hge : σ ≤ ((t n (jn n)).1 : ℝ) := by
        rw [ht_coe, le_div_iff₀ h2pos]; exact Nat.le_ceil _
      have hmemH : ω ∈ H n (jn n) := by
        have h1 := (mem_hitBySet_iff_sInf_le hcont hU_open hUc le_rfl (t n (jn n))).mpr
        simp only [zero_add] at h1
        have hle : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X u ω ∉ U} ≤
            ENNReal.ofReal ((t n (jn n)).1 : ℝ) := by
          rw [← hτU, ← ENNReal.ofReal_toReal hUfin.ne]
          exact ENNReal.ofReal_le_ofReal hge
        change shiftedRationalPath X 0 ω ∈ hitBySet U (t n (jn n))
        rw [hpath0]
        exact h1 hle
      cases hj : jn n with
      | zero => simpa [A, hj] using hmemH
      | succ k =>
        refine ⟨by simpa [hj] using hmemH, fun hprev ↦ ?_⟩
        have h1 := (mem_hitBySet_iff_sInf_le hcont hU_open hUc le_rfl (t n k)).mp
        simp only [zero_add] at h1
        have hle : exitTime U ω ≤ ENNReal.ofReal ((t n k).1 : ℝ) := by
          rw [hτU]
          change shiftedRationalPath X 0 ω ∈ hitBySet U (t n k) at hprev
          rw [hpath0] at hprev
          exact h1 hprev
        have hle_real : σ ≤ ((t n k).1 : ℝ) :=
          ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.mpr (t n k).2) hle
        rw [ht_coe, le_div_iff₀ h2pos] at hle_real
        have hceil_le : jn n ≤ k := Nat.ceil_le.mpr hle_real
        omega
    have hsn_ge : ∀ n, σ ≤ ((t n (jn n)).1 : ℝ) := fun n ↦ by
      rw [ht_coe, le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
    have hsn_le : ∀ n, ((t n (jn n)).1 : ℝ) ≤ σ + ((2 : ℝ) ^ n)⁻¹ := fun n ↦ by
      rw [ht_coe, div_le_iff₀ (by positivity)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hceil_lt : (jn n : ℝ) < σ * (2 : ℝ) ^ n + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmul : (σ + ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n = σ * (2 : ℝ) ^ n + 1 := by
        rw [add_mul, inv_mul_cancel₀ h2pos.ne']
      linarith
    have hrem_eq : ∀ n, remQ n ω =
        ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω) ^ q := fun n ↦ by
      dsimp only [remQ]
      rw [tsum_eq_single (jn n)]
      · exact Set.indicator_of_mem (hmem_A n) _
      · intro k hk
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj n hk.symm) (hmem_A n)) _
    have hg_eq : ∀ n, g n ω =
        ENNReal.ofReal (M * boundaryDist D (X ((t n (jn n)).1 : ℝ) ω) ^ β) := fun n ↦ by
      dsimp only [g]
      rw [tsum_eq_single (jn n)]
      · exact Set.indicator_of_mem (hmem_A n) _
      · intro k hk
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj n hk.symm) (hmem_A n)) _
    refine ⟨?_, ?_, ?_⟩
    · have hdiff_le : ∀ n, ennrealAbsDiff (exitTime D ω) (exitTime U ω) ≤
          ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) +
            ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω) := fun n ↦ by
        rw [ennrealAbsDiff_of_ge hU_le_D, tsub_le_iff_left]
        have hs0 : 0 ≤ ((t n (jn n)).1 : ℝ) := Rat.cast_nonneg.mpr (t n (jn n)).2
        have hrat := ratExitTime_eq_sInf_of_continuousOn hcont hD_open hDc hs0
        have hshift : exitTime D ω ≤ ENNReal.ofReal ((t n (jn n)).1 : ℝ) +
            ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω) := by
          rw [hτD]; change _ ≤ _ + ratExitTime D (fun r ↦ X (((t n (jn n)).1 : ℝ) + (r.1 : ℝ)) ω)
          rw [hrat]
          exact sInf_exit_le_add_shift (fun u ↦ X u ω) D hs0
        have hU_add : ENNReal.ofReal ((t n (jn n)).1 : ℝ) ≤
            exitTime U ω + ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
          rw [← ENNReal.ofReal_toReal hUfin.ne, ← ENNReal.ofReal_add hσ0 (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hsn_le n)
        calc exitTime D ω
            ≤ ENNReal.ofReal ((t n (jn n)).1 : ℝ) +
                ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω) := hshift
          _ ≤ exitTime U ω + ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) +
                ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω) :=
              add_le_add_left hU_add _
          _ = exitTime U ω + (ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) +
                ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω)) := add_assoc _ _ _
      have hdiff_lim : ennrealAbsDiff (exitTime D ω) (exitTime U ω) ≤
          liminf (fun n ↦ ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω)) atTop := by
        have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹)) atTop (nhds 0) := by
          rw [← ENNReal.ofReal_zero]
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          simpa [one_div, inv_pow] using
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)
        calc ennrealAbsDiff (exitTime D ω) (exitTime U ω)
            ≤ liminf (fun n ↦ ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) +
                ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω)) atTop :=
              le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hdiff_le)
          _ = liminf (fun n ↦
                ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω)) atTop :=
              ENNReal.liminf_add_of_left_tendsto_zero h0 _
      calc ennrealAbsDiff (exitTime D ω) (exitTime U ω) ^ q
          ≤ (liminf (fun n ↦
              ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω)) atTop) ^ q :=
            ENNReal.rpow_le_rpow hdiff_lim (by linarith)
        _ = liminf (fun n ↦
              ratExitTime D (shiftedRationalPath X ((t n (jn n)).1 : ℝ) ω) ^ q) atTop :=
            (ENNReal.orderIsoRpow q (by linarith)).liminf_apply
        _ = liminf (fun n ↦ remQ n ω) atTop := by simp_rw [hrem_eq]
    · simp_rw [hg_eq]
      have htend_s : Tendsto (fun n ↦ ((t n (jn n)).1 : ℝ)) atTop (nhdsWithin σ (Ici 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ Rat.cast_nonneg.mpr (t n (jn n)).2)
        have htop : Tendsto (fun n : ℕ ↦ σ + ((2 : ℝ) ^ n)⁻¹) atTop (nhds (σ + 0)) :=
          tendsto_const_nhds.add <| by
            simpa [one_div, inv_pow] using
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) < 1)
        rw [add_zero] at htop
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hsn_ge hsn_le
      have hX_lim : Tendsto (fun n ↦ X ((t n (jn n)).1 : ℝ) ω) atTop (nhds (X σ ω)) :=
        (hcont σ hσ0).tendsto.comp htend_s
      have hbd_lim : Tendsto (fun n ↦ boundaryDist D (X ((t n (jn n)).1 : ℝ) ω)) atTop
          (nhds (boundaryDist D (X σ ω))) :=
        ((continuous_boundaryDist D).continuousAt.tendsto).comp hX_lim
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp <|
        (tendsto_const_nhds.mul <|
          (Real.continuous_rpow_const hβ.le).continuousAt.tendsto.comp hbd_lim)
    · have hnotU : X σ ω ∉ U := by
        have hfin' : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X (0 + u) ω ∉ U} <
            ⊤ := by simpa [← hτU] using hUfin
        have hatt := exitTime_attained_of_continuousOn hcont hU_open le_rfl hfin'
        simpa [σ, ← hτU] using hatt
      have hbd_le : boundaryDist D (X σ ω) ≤ boundaryDistSup D (D \ G) := by
        by_cases hDmem : X σ ω ∈ D
        · exact le_boundaryDistSup_of_isBounded D (hD_bdd.subset sdiff_subset)
            ⟨hDmem, fun hGmem ↦ hnotU ⟨hDmem, hGmem⟩⟩
        · rw [boundaryDist_eq_zero_of_notMem hDmem]; exact boundaryDistSup_nonneg D (D \ G)
      exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (boundaryDist_nonneg D _) hbd_le hβ.le) hM
  have hg_tend : Tendsto (fun n ↦ ∫⁻ ω, g n ω ∂(prob x)) atTop (nhds (∫⁻ ω, gLim ω ∂(prob x))) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (M * K₀ ^ β))
      hg_meas hg_bound (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
      (hΩ₀.mono fun _ h ↦ h.2.1)
  calc ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime U ω) ^ q ∂(prob x)
      ≤ ∫⁻ ω, liminf (fun n ↦ remQ n ω) atTop ∂(prob x) :=
        lintegral_mono_ae (hΩ₀.mono fun _ h ↦ h.1)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, remQ n ω ∂(prob x)) atTop := lintegral_liminf_le hremQ_meas
    _ ≤ liminf (fun n ↦ ∫⁻ ω, g n ω ∂(prob x)) atTop :=
        liminf_le_liminf (Eventually.of_forall hstep_int)
    _ = ∫⁻ ω, gLim ω ∂(prob x) := hg_tend.liminf_eq
    _ ≤ ∫⁻ _, ENNReal.ofReal (M * boundaryDistSup D (D \ G) ^ β) ∂(prob x) :=
        lintegral_mono_ae (hΩ₀.mono fun _ h ↦ h.2.2)
    _ = ENNReal.ofReal (M * boundaryDistSup D (D \ G) ^ β) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- One-step concentric-shell survival contraction across $\partial B(Q, R) \to \partial B(Q, 2 R)$
for Brownian ($\alpha = 2$) exit-time processes: if every starting point $z \in B(Q, \frac{5}{4} R)$
satisfies $\mathbb{P}_z(\tau_{B(Q, 2 R)} < \tau_D) \le \theta$, then for every
$y \in \overline{B}(Q, R)$,
$\mathbb{P}_y(\tau_{B(Q, 2 R)} < \tau_D) \le \theta\,\mathbb{P}_y(\tau_{B(Q, R)} < \tau_D)$. -/
theorem IsIsotropicStableExitProcess.prob_exitTime_gt_ball_mul_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    (Q : EuclideanSpace ℝ (Fin d)) {R θ : ℝ} (hR : 0 < R)
    (hstep : ∀ z ∈ Metric.ball Q ((5 / 4 : ℝ) * R),
      (prob z) {ω | exitTime (Metric.ball Q (2 * R)) ω < exitTime D ω} ≤ ENNReal.ofReal θ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall Q R) :
    (prob y) {ω | exitTime (Metric.ball Q (2 * R)) ω < exitTime D ω} ≤
      ENNReal.ofReal θ * (prob y) {ω | exitTime (Metric.ball Q R) ω < exitTime D ω} := by
  let U := Metric.ball Q R
  let W := Metric.ball Q (2 * R)
  let U' := Metric.ball Q ((5 / 4 : ℝ) * R)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hU'_open : IsOpen U' := Metric.isOpen_ball
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_isBounded hsys.one_le_dim hD_bdd
  have hUc : Uᶜ.Nonempty := compl_nonempty_of_isBounded hsys.one_le_dim Metric.isBounded_ball
  have hWc : Wᶜ.Nonempty := compl_nonempty_of_isBounded hsys.one_le_dim Metric.isBounded_ball
  let t : ℕ → ℕ → NonnegRatTime := fun n j ↦ ⟨(j : ℚ) / (2 : ℚ) ^ n, by positivity⟩
  have ht_coe : ∀ n j : ℕ, ((t n j).1 : ℝ) = (j : ℝ) / (2 : ℝ) ^ n := fun n j ↦ by simp [t]
  let H : ℕ → ℕ → Set Ω := fun n j ↦ shiftedRationalPath X 0 ⁻¹' hitBySet U (t n j)
  let A : ℕ → ℕ → Set Ω := fun n j ↦ match j with
    | 0 => H n 0
    | j + 1 => H n (j + 1) \ H n j
  let F : ℕ → ℕ → Set Ω := fun n j ↦
    A n j ∩ (shiftedRationalPath X 0 ⁻¹' hitBySet D (t n j))ᶜ ∩ {ω | X ((t n j).1 : ℝ) ω ∈ U'}
  have hH_past : ∀ n j : ℕ, MeasurableSet[pathPastSigma X ((t n j).1 : ℝ)] (H n j) := fun n j ↦
    measurableSet_preimage_hitBySet_pathPastSigma U le_rfl
  have hA_past : ∀ n j : ℕ, MeasurableSet[pathPastSigma X ((t n j).1 : ℝ)] (A n j) := fun n j ↦ by
    cases j with
    | zero => exact hH_past n 0
    | succ j =>
      have hle : ((t n j).1 : ℝ) ≤ ((t n (j + 1)).1 : ℝ) := by
        rw [ht_coe, ht_coe]; gcongr; exact_mod_cast Nat.le_succ j
      exact (hH_past n (j + 1)).diff (pathPastSigma_mono hle _ (hH_past n j))
  have hF_past : ∀ n j : ℕ, MeasurableSet[pathPastSigma X ((t n j).1 : ℝ)] (F n j) := fun n j ↦
    ((hA_past n j).inter (measurableSet_preimage_hitBySet_pathPastSigma D le_rfl).compl).inter
      (measurable_X_pathPastSigma (Rat.cast_nonneg.mpr (t n j).2) le_rfl hU'_open.measurableSet)
  have hF_meas : ∀ n j : ℕ, MeasurableSet (F n j) := fun n j ↦
    pathPastSigma_le hsys _ _ (hF_past n j)
  have hH_mono : ∀ n, Monotone (H n) := fun n j₁ j₂ hle ω hω ↦ by
    simp only [H, mem_preimage, hitBySet, mem_iInter, mem_iUnion] at hω ⊢
    intro m; obtain ⟨r, hr⟩ := hω m
    have hqle : (t n j₁).1 ≤ (t n j₂).1 := by
      dsimp only [t]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
    exact ⟨⟨r.1, r.2.trans hqle⟩, hr⟩
  have hA_disj : ∀ n, Pairwise (Function.onFun Disjoint (A n)) := fun n j₁ j₂ hne ↦ by
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this j₂ j₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₂ ≠ 0)
    have hsub1 : A n j₁ ⊆ H n j₁ := by cases j₁ <;> [exact Subset.rfl; exact sdiff_subset]
    exact h2.2 (hH_mono n (Nat.lt_succ_iff.mp hlt) (hsub1 h1))
  have hF_disj : ∀ n, Pairwise (Function.onFun Disjoint (F n)) := fun n j₁ j₂ hne ↦
    (hA_disj n hne).mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  let Esurv : Set (NonnegRatTime → EuclideanSpace ℝ (Fin d)) :=
    {γ | ratExitTime W γ < ratExitTime D γ}
  have hEsurv : MeasurableSet Esurv :=
    measurableSet_lt (measurable_ratExitTime W) (measurable_ratExitTime D)
  have hstep_rat : ∀ z ∈ U',
      (prob z) (shiftedRationalPath X 0 ⁻¹' Esurv) ≤ ENNReal.ofReal θ := fun z hz ↦ by
    have hae : (shiftedRationalPath X 0 ⁻¹' Esurv : Set Ω) =ᵐ[prob z]
        {ω | exitTime W ω < exitTime D ω} := by
      filter_upwards [hsys.ae_continuousOn_Ici hα z, hsys.ae_exitTime_eq_sInf hW_open z,
        hsys.ae_exitTime_eq_sInf hD_open z] with ω hcont hτW hτD
      have hrW := ratExitTime_eq_sInf_of_continuousOn hcont hW_open hWc le_rfl
      have hrD := ratExitTime_eq_sInf_of_continuousOn hcont hD_open hDc le_rfl
      simp only [zero_add] at hrW hrD
      change ratExitTime W (fun r ↦ X (0 + (r.1 : ℝ)) ω) <
          ratExitTime D (fun r ↦ X (0 + (r.1 : ℝ)) ω) ↔ exitTime W ω < exitTime D ω
      simp only [zero_add]; rw [hrW, hrD, hτW, hτD]
    rw [measure_congr hae]
    exact hstep z hz
  let G : ℕ → Set Ω := fun n ↦ ⋃ j : ℕ, (F n j ∩ shiftedRationalPath X ((t n j).1 : ℝ) ⁻¹' Esurv)
  have hG_le : ∀ n, (prob y) (G n) ≤
      ENNReal.ofReal θ * (prob y) {ω | exitTime U ω < exitTime D ω} := fun n ↦ by
    have hF_union_ae : (⋃ j : ℕ, F n j : Set Ω) ≤ᵐ[prob y]
        {ω | exitTime U ω < exitTime D ω} := by
      filter_upwards [hsys.ae_continuousOn_Ici hα y, hsys.ae_exitTime_eq_sInf hU_open y,
        hsys.ae_exitTime_eq_sInf hD_open y] with ω hcont hτU hτD
      have hpath0 : shiftedRationalPath X 0 ω = fun r ↦ X (r.1 : ℝ) ω := by
        ext r; simp [shiftedRationalPath_apply]
      rintro ⟨_, ⟨j, rfl⟩, ⟨⟨hA, hnotD⟩, _⟩⟩
      have hsub : A n j ⊆ H n j := by cases j <;> [exact Subset.rfl; exact sdiff_subset]
      have h1 := (mem_hitBySet_iff_sInf_le hcont hU_open hUc le_rfl (t n j)).mp
      have h2 := (mem_hitBySet_iff_sInf_le hcont hD_open hDc le_rfl (t n j)).not.mp
      simp only [zero_add] at h1 h2
      have hUle : exitTime U ω ≤ ENNReal.ofReal ((t n j).1 : ℝ) := by
        rw [hτU]
        have hmemU : shiftedRationalPath X 0 ω ∈ hitBySet U (t n j) := hsub hA
        rw [hpath0] at hmemU
        exact h1 hmemU
      have hDgt : ENNReal.ofReal ((t n j).1 : ℝ) < exitTime D ω := by
        rw [hτD]
        have hnotD' : shiftedRationalPath X 0 ω ∉ hitBySet D (t n j) := hnotD
        rw [hpath0] at hnotD'
        exact not_le.mp (h2 hnotD')
      exact lt_of_le_of_lt hUle hDgt
    calc (prob y) (G n)
        = ∑' j : ℕ, (prob y) (F n j ∩ shiftedRationalPath X ((t n j).1 : ℝ) ⁻¹' Esurv) :=
          measure_iUnion
            ((hF_disj n).mono fun _ _ hd ↦ hd.mono inter_subset_left inter_subset_left)
            (fun j ↦ (hF_meas n j).inter
              (hsys.measurable_shiftedRationalPath (Rat.cast_nonneg.mpr (t n j).2) hEsurv))
      _ = ∑' j : ℕ, ∫⁻ ω in F n j,
            (prob (X ((t n j).1 : ℝ) ω)) (shiftedRationalPath X 0 ⁻¹' Esurv) ∂(prob y) := by
          congr 1; ext j
          exact (hsys.markov_shiftedRationalPath_set hEsurv).2
            (Rat.cast_nonneg.mpr (t n j).2) (hF_past n j) y
      _ ≤ ∑' j : ℕ, ∫⁻ _ in F n j, ENNReal.ofReal θ ∂(prob y) := by
          refine tsum_le_tsum fun j ↦ ?_
          exact lintegral_mono_ae
            (ae_restrict_of_forall_mem (hF_meas n j) fun ω hω ↦ hstep_rat _ hω.2)
      _ = ENNReal.ofReal θ * ∑' j : ℕ, (prob y) (F n j) := by
          simp_rw [setLIntegral_const, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal θ * (prob y) (⋃ j : ℕ, F n j) := by
          rw [measure_iUnion (hF_disj n) (hF_meas n)]
      _ ≤ ENNReal.ofReal θ * (prob y) {ω | exitTime U ω < exitTime D ω} :=
          mul_le_mul_right (measure_mono_ae hF_union_ae) _
  have hsub_ae : ({ω | exitTime W ω < exitTime D ω} : Set Ω) ≤ᵐ[prob y]
      (⋃ N : ℕ, ⋂ n ≥ N, G n : Set Ω) := by
    filter_upwards [hsys.ae_start_rightCont y, hsys.ae_continuousOn_Ici hα y,
      hsys.ae_exitTime_eq_sInf hU_open y, hsys.ae_exitTime_eq_sInf hW_open y,
      hsys.ae_exitTime_eq_sInf hD_open y,
      hsys.ae_exitTime_lt_top hU_open Metric.isBounded_ball y,
      hsys.ae_exitTime_lt_top hW_open Metric.isBounded_ball y,
      hsys.ae_exitTime_lt_top hD_open hD_bdd y]
      with ω ⟨hX0, _⟩ hcont hτU hτW hτD hUfin hWfin hDfin
    intro hWD
    have hpath0 : shiftedRationalPath X 0 ω = fun r ↦ X (r.1 : ℝ) ω := by
      ext r; simp [shiftedRationalPath_apply]
    let σ : ℝ := (exitTime U ω).toReal
    let τW : ℝ := (exitTime W ω).toReal
    let τD : ℝ := (exitTime D ω).toReal
    have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
    have hU_le_W : exitTime U ω ≤ exitTime W ω := by
      rw [hτU, hτW]
      exact sInf_le_sInf fun r ⟨s, hs, hr, hnot⟩ ↦
        ⟨s, hs, hr, fun hmem ↦ hnot (Metric.ball_subset_ball (by linarith) hmem)⟩
    have hXσ_cl : X σ ω ∈ Metric.closedBall Q R := by
      rcases eq_or_lt_of_le hσ0 with h0 | hpos
      · rwa [← h0, hX0]
      · have hseq : ∀ m : ℕ, X (σ * (1 - ((m : ℝ) + 2)⁻¹)) ω ∈ U := fun m ↦ by
          have hlt : σ * (1 - ((m : ℝ) + 2)⁻¹) < σ := by
            have h1 : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
            nlinarith
          have hnn : 0 ≤ σ * (1 - ((m : ℝ) + 2)⁻¹) := by
            have h1 : ((m : ℝ) + 2)⁻¹ ≤ 1 := by
              rw [inv_le_one₀ (by positivity)]; linarith
            exact mul_nonneg hσ0 (sub_nonneg.mpr h1)
          by_contra hnot
          have hle : exitTime U ω ≤ ENNReal.ofReal (σ * (1 - ((m : ℝ) + 2)⁻¹)) := by
            rw [hτU]; exact sInf_le ⟨_, hnn, rfl, hnot⟩
          have := ENNReal.toReal_le_of_le_ofReal hnn hle
          linarith
        have htend_t : Tendsto (fun m : ℕ ↦ σ * (1 - ((m : ℝ) + 2)⁻¹)) atTop
            (nhdsWithin σ (Ici 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun m ↦ mul_nonneg hσ0 (sub_nonneg.mpr
              ((inv_le_one₀ (by positivity)).mpr (by linarith))))
          have h1 : Tendsto (fun m : ℕ ↦ σ * (1 - ((m : ℝ) + 2)⁻¹)) atTop (nhds (σ * (1 - 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          simpa using h1
        exact Metric.isClosed_closedBall.mem_of_tendsto ((hcont σ hσ0).tendsto.comp htend_t)
          (Eventually.of_forall fun m ↦ Metric.ball_subset_closedBall (hseq m))
    have hXτW_notW : X τW ω ∉ W := by
      have hfin' : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X (0 + u) ω ∉ W} <
          ⊤ := by simpa [← hτW] using hWfin
      simpa [τW, ← hτW] using exitTime_attained_of_continuousOn hcont hW_open le_rfl hfin'
    have hσ_lt_τW : σ < τW := by
      have hle : σ ≤ τW := (ENNReal.toReal_le_toReal hUfin.ne hWfin.ne).mpr hU_le_W
      refine lt_of_le_of_ne hle fun heq ↦ hXτW_notW ?_
      rw [← heq]
      exact Metric.closedBall_subset_ball (by linarith) hXσ_cl
    have hτW_lt_τD : τW < τD := (ENNReal.toReal_lt_toReal hWfin.ne hDfin.ne).mpr hWD
    have hXσ_U' : X σ ω ∈ U' := Metric.closedBall_subset_ball (by linarith) hXσ_cl
    have hnhds : {u | X u ω ∈ U'} ∈ nhdsWithin σ (Ici 0) :=
      (hcont σ hσ0).preimage_mem_nhdsWithin (hU'_open.mem_nhds hXσ_U')
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hnhds
    let δ : ℝ := min δ₁ (τW - σ)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (sub_pos.mpr hσ_lt_τW)
    have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨N, hN⟩ := (h0.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
    rw [mem_iUnion]
    refine ⟨N, ?_⟩
    rw [mem_iInter]
    intro n
    rw [mem_iInter]
    intro hn
    let j : ℕ := ⌈σ * (2 : ℝ) ^ n⌉₊
    let s : ℝ := ((t n j).1 : ℝ)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hs_ge : σ ≤ s := by
      dsimp only [s, j]; rw [ht_coe, le_div_iff₀ h2pos]; exact Nat.le_ceil _
    have hs_lt : s < σ + ((2 : ℝ) ^ n)⁻¹ := by
      dsimp only [s, j]; rw [ht_coe, div_lt_iff₀ h2pos]
      have hceil_lt : (j : ℝ) < σ * (2 : ℝ) ^ n + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmul : (σ + ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n = σ * (2 : ℝ) ^ n + 1 := by
        rw [add_mul, inv_mul_cancel₀ h2pos.ne']
      linarith
    have hs_lt_τW : s < τW := by linarith [hN n hn, min_le_right δ₁ (τW - σ)]
    have hs_lt_τD : s < τD := hs_lt_τW.trans hτW_lt_τD
    have hmemA : ω ∈ A n j := by
      have hmemH : ω ∈ H n j := by
        have h1 := (mem_hitBySet_iff_sInf_le hcont hU_open hUc le_rfl (t n j)).mpr
        simp only [zero_add] at h1
        have hle : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X u ω ∉ U} ≤
            ENNReal.ofReal s := by
          rw [← hτU, ← ENNReal.ofReal_toReal hUfin.ne]; exact ENNReal.ofReal_le_ofReal hs_ge
        change shiftedRationalPath X 0 ω ∈ hitBySet U (t n j)
        rw [hpath0]
        exact h1 hle
      cases hj : j with
      | zero => simpa [A, hj] using hmemH
      | succ k =>
        refine ⟨by simpa [hj] using hmemH, fun hprev ↦ ?_⟩
        have h1 := (mem_hitBySet_iff_sInf_le hcont hU_open hUc le_rfl (t n k)).mp
        simp only [zero_add] at h1
        have hle : exitTime U ω ≤ ENNReal.ofReal ((t n k).1 : ℝ) := by
          rw [hτU]
          change shiftedRationalPath X 0 ω ∈ hitBySet U (t n k) at hprev
          rw [hpath0] at hprev
          exact h1 hprev
        have hle_real : σ ≤ ((t n k).1 : ℝ) :=
          ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.mpr (t n k).2) hle
        rw [ht_coe, le_div_iff₀ h2pos] at hle_real
        have hceil_le : j ≤ k := Nat.ceil_le.mpr hle_real
        omega
    have hnotD : ω ∉ shiftedRationalPath X 0 ⁻¹' hitBySet D (t n j) := by
      intro hmemD
      have h1 := (mem_hitBySet_iff_sInf_le hcont hD_open hDc le_rfl (t n j)).mp
      simp only [zero_add] at h1
      have hle : exitTime D ω ≤ ENNReal.ofReal s := by
        rw [hτD]
        change shiftedRationalPath X 0 ω ∈ hitBySet D (t n j) at hmemD
        rw [hpath0] at hmemD
        exact h1 hmemD
      have := ENNReal.toReal_le_of_le_ofReal (hσ0.trans hs_ge) hle
      linarith
    have hXs_U' : X s ω ∈ U' := by
      refine hδ₁ ⟨?_, hσ0.trans hs_ge⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
      linarith [hN n hn, min_le_left δ₁ (τW - σ)]
    have hshift_eq : ∀ {V : Set (EuclideanSpace ℝ (Fin d))}, IsOpen V → Vᶜ.Nonempty →
        ENNReal.ofReal s ≤ sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X u ω ∉ V} →
        sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X u ω ∉ V} =
          ENNReal.ofReal s + ratExitTime V (shiftedRationalPath X s ω) := fun {V} hV hVc hsle ↦ by
      have hs0 : 0 ≤ s := hσ0.trans hs_ge
      have hrat := ratExitTime_eq_sInf_of_continuousOn hcont hV hVc hs0
      change _ = ENNReal.ofReal s + ratExitTime V (fun r ↦ X (s + (r.1 : ℝ)) ω)
      rw [hrat]
      refine le_antisymm (sInf_exit_le_add_shift (fun u ↦ X u ω) V hs0) ?_
      refine le_sInf ?_
      rintro r ⟨v, hv0, rfl, hvV⟩
      have hsv : s ≤ v := by
        by_contra hlt
        push Not at hlt
        have h1 : sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X u ω ∉ V} ≤
            ENNReal.ofReal v := sInf_le ⟨v, hv0, rfl, hvV⟩
        have h2 : ENNReal.ofReal s ≤ ENNReal.ofReal v := hsle.trans h1
        have := (ENNReal.ofReal_le_ofReal_iff hv0).mp h2
        linarith
      calc ENNReal.ofReal s +
            sInf {r : ℝ≥0∞ | ∃ u : ℝ, 0 ≤ u ∧ r = ENNReal.ofReal u ∧ X (s + u) ω ∉ V}
          ≤ ENNReal.ofReal s + ENNReal.ofReal (v - s) := by
            gcongr
            exact sInf_le ⟨v - s, sub_nonneg.mpr hsv, rfl, by simpa using hvV⟩
        _ = ENNReal.ofReal v := by
            rw [← ENNReal.ofReal_add hs0 (sub_nonneg.mpr hsv), add_sub_cancel]
    have hs_le_W : ENNReal.ofReal s ≤ exitTime W ω := by
      rw [← ENNReal.ofReal_toReal hWfin.ne]; exact ENNReal.ofReal_le_ofReal hs_lt_τW.le
    have hs_le_D : ENNReal.ofReal s ≤ exitTime D ω := by
      rw [← ENNReal.ofReal_toReal hDfin.ne]; exact ENNReal.ofReal_le_ofReal hs_lt_τD.le
    have hW_eq := hshift_eq hW_open hWc (hτW ▸ hs_le_W)
    have hD_eq := hshift_eq hD_open hDc (hτD ▸ hs_le_D)
    rw [← hτW] at hW_eq
    rw [← hτD] at hD_eq
    have hsurv_s :
        ratExitTime W (shiftedRationalPath X s ω) < ratExitTime D (shiftedRationalPath X s ω) := by
      have hlt_add : ENNReal.ofReal s + ratExitTime W (shiftedRationalPath X s ω) <
          ENNReal.ofReal s + ratExitTime D (shiftedRationalPath X s ω) := by
        rw [← hW_eq, ← hD_eq]; exact hWD
      exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt_add
    exact mem_iUnion.mpr ⟨j, ⟨⟨hmemA, hnotD⟩, hXs_U'⟩, hsurv_s⟩
  have hmono : Monotone (fun N : ℕ ↦ ⋂ n ≥ N, G n) := fun N₁ N₂ hN ω hω ↦ by
    simp only [mem_iInter] at hω ⊢
    intro n hn; exact hω n (hN.trans hn)
  calc (prob y) {ω | exitTime W ω < exitTime D ω}
      ≤ (prob y) (⋃ N : ℕ, ⋂ n ≥ N, G n) := measure_mono_ae hsub_ae
    _ = ⨆ N : ℕ, (prob y) (⋂ n ≥ N, G n) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal θ * (prob y) {ω | exitTime U ω < exitTime D ω} := by
        refine iSup_le fun N ↦ ?_
        have hsubN : (⋂ n ≥ N, G n) ⊆ G N := fun ω hω ↦ by
          simp only [mem_iInter] at hω; exact hω N le_rfl
        exact (measure_mono hsubN).trans (hG_le N)

end DyadicStoppingBounds

end ProbabilityTheory
