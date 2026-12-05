module

public import PaperLib.Probability.InteractingParticleSystem.ExclusionProcess
public import PaperLib.Probability.SkorokhodSpace.AldousModulus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.InteractingParticle.ExclusionKipnisVaradhan
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Stationary Symmetric Exclusion Realization, Configuration Filtration, and Path Lifts

Natural configuration filtration, càdlàg path lifts, stopping-time pullbacks, stationary
symmetric exclusion laws, finite-range stopping-time $L^2$ increment estimate, the unconditional
Liggett–Kipnis–Landim–Dittrich–Gärtner realization theorem under standard Lean axioms, and
zero-rate and negative-rate sharpness witnesses on `SkorokhodIcc T (S → Bool)`.

## Main definitions

* `ProbabilityTheory.configFiltration`: natural configuration filtration on
  `SkorokhodIcc T (S → Bool)`.
* `ProbabilityTheory.exclusionFieldPath`, `ProbabilityTheory.exclusionDriftIntegralPath`,
  `ProbabilityTheory.exclusionDynkinMartingalePath`: càdlàg path lifts.
* `ProbabilityTheory.IsStationaryExclusionLaw`: stationary symmetric exclusion law predicate.
* `ProbabilityTheory.stationaryExclusionLaw`: canonical stationary symmetric exclusion probability
  law on `SkorokhodIcc T (S → Bool)`.

## Main results

* `ProbabilityTheory.integral_exclusionDynkinMartingale_sub_sq_le_of_isFiniteStoppingTimeOn`:
  finite-range stopping-time $L^2$ increment estimate.
* `ProbabilityTheory.liggett_stationary_exclusion_process`: unconditional existence of a
  stationary symmetric exclusion law under standard Lean axioms.
* `ProbabilityTheory.isStationaryExclusionLaw_zero_rate` and
  `ProbabilityTheory.not_exists_isStationaryExclusionLaw_of_neg_rate`: zero-rate base case and
  negative-rate sharpness.

## References

* T. M. Liggett, *Interacting Particle Systems*, Grundlehren der mathematischen Wissenschaften 276,
  Springer-Verlag, New York, 1985, Chapters I and VIII. ISBN: `978-0-387-96069-2`.
* C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*, Grundlehren der
  mathematischen Wissenschaften 320, Springer-Verlag, Berlin, 1999, Appendices 1.5 and 1.6.
  ISBN: `978-3-540-64913-7`.
* P. Dittrich and J. Gärtner, *A central limit theorem for the weakly asymmetric simple exclusion
  process*, Math. Nachr. **151** (1991), 75–93, Lemma 3. DOI: `10.1002/mana.19911510107`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace ProbabilityTheory

/-! ### Part 1: Natural Configuration Filtration, Adaptedness, and Càdlàg Path Lifts -/

section ConfigFiltration

variable {S : Type*}

/-- Every site coordinate evaluation `X ↦ X t x` on `SkorokhodIcc T (S → Bool)` is measurable. -/
@[fun_prop]
theorem measurable_eval_site {T : ℝ} (t : Icc (0 : ℝ) T) (x : S) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t x) := by
  have hg : UniformContinuous (fun η : S → Bool ↦ occInd (η x)) :=
    CompactSpace.uniformContinuous_of_continuous
      ((continuous_of_discreteTopology (f := occInd)).comp (continuous_apply x))
  have hinj : Function.Injective occInd := fun a b h ↦ by cases a <;> cases b <;> simp at h ⊢
  intro A _
  rw [show (fun X : SkorokhodIcc T (S → Bool) ↦ X t x) ⁻¹' A =
      (fun X : SkorokhodIcc T (S → Bool) ↦ occInd (X t x)) ⁻¹' (occInd '' A) by
    ext X; simp [hinj.mem_set_image]]
  exact ((SkorokhodIcc.measurable_eval t).comp (SkorokhodIcc.measurable_map_of_uniformContinuous
    hg)) (Set.toFinite (occInd '' A)).measurableSet

/-- Every time evaluation `X ↦ X t` from `SkorokhodIcc T (S → Bool)` to `S → Bool` is measurable. -/
@[fun_prop]
theorem measurable_eval_config {T : ℝ} (t : Icc (0 : ℝ) T) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t) :=
  Measurable.of_eval fun x ↦ measurable_eval_site t x

/-- Natural configuration filtration $\mathcal{F}_t = \sigma(X_s : s \le t)$. -/
noncomputable def configFiltration (T : ℝ) (S : Type*) :
    Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool))) where
  seq t := ⨆ (s : Icc (0 : ℝ) T) (_ : s ≤ t),
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs ↦ hs.trans hst
  le' _ := iSup₂_le fun s _ ↦ (measurable_eval_config s).comap_le

@[simp, grind =]
theorem configFiltration_apply {T : ℝ} (t : Icc (0 : ℝ) T) :
    configFiltration T S t = ⨆ (s : Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance := rfl

/-- For $s \le t$ in $[0, T]$, `X ↦ X s` is measurable wrt `configFiltration T S t`. -/
theorem measurable_eval_configFiltration {T : ℝ} {s t : Icc (0 : ℝ) T} (hst : s ≤ t) :
    Measurable[configFiltration T S t] (fun X : SkorokhodIcc T (S → Bool) ↦ X s) :=
  Measurable.of_comap_le <| le_iSup₂_of_le s hst le_rfl

private lemma isCadlag_exists_bound {T : ℝ} {g : Icc (0 : ℝ) T → ℝ} (hg : IsCadlag g) :
    ∃ B : ℝ, ∀ u : Icc (0 : ℝ) T, ‖g u‖ ≤ B := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (isBounded_image_of_isCadlag_of_isCompact hg isCompact_univ) with ⟨B, hB⟩
  exact ⟨B, fun u ↦ by simpa [Real.norm_eq_abs, Real.dist_eq] using hB ⟨u, mem_univ u, rfl⟩⟩

private noncomputable def erPt (t : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * t / ((n : ℝ) + 1)

private lemma erPt_le_of_le {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hk : k ≤ n + 1) : erPt t n k ≤ t :=
  (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr <|
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ (n : ℝ) + 1) ht).trans_eq
      (mul_comm _ _)

private noncomputable def erGridPt {T : ℝ} (t : Icc (0 : ℝ) T) (n : ℕ) (j : Fin (n + 1)) :
    Icc (0 : ℝ) T :=
  ⟨erPt t n (j + 1), div_nonneg (mul_nonneg (Nat.cast_nonneg _) t.2.1) (by positivity),
    (erPt_le_of_le t.2.1 (Nat.succ_le_of_lt j.2)).trans t.2.2⟩

private lemma erGridPt_le {T : ℝ} (t : Icc (0 : ℝ) T) (n : ℕ) (j : Fin (n + 1)) :
    erGridPt t n j ≤ t := erPt_le_of_le t.2.1 (Nat.succ_le_of_lt j.2)

private noncomputable def erCell {T : ℝ} (t : Icc (0 : ℝ) T) (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Ico (erPt t n j) (erPt t n (j + 1))

private noncomputable def erStepFn {T : ℝ} (g : Icc (0 : ℝ) T → ℝ) (t : Icc (0 : ℝ) T)
    (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), (erCell t n j).indicator (fun _ ↦ g (erGridPt t n j)) s

private lemma erStepFn_eval {T : ℝ} {g : Icc (0 : ℝ) T → ℝ} {t : Icc (0 : ℝ) T}
    (ht : 0 < (t : ℝ)) (n : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (t : ℝ)) :
    ∃ j : Fin (n + 1), s ∈ erCell t n j ∧ erStepFn g t n s = g (erGridPt t n j) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let q : ℝ := ((n : ℝ) + 1) * s / (t : ℝ)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hn1.le hs.1) ht.le
  let j : Fin (n + 1) := ⟨⌊q⌋₊, by
    by_contra hge
    exact not_lt_of_ge ((by exact_mod_cast not_lt.mp hge : (n : ℝ) + 1 ≤ (⌊q⌋₊ : ℝ)).trans
      (Nat.floor_le hq0)) ((div_lt_iff₀ ht).mpr (mul_lt_mul_of_pos_left hs.2 hn1))⟩
  have hmem : s ∈ erCell t n j := ⟨(div_le_iff₀ hn1).mpr <| by
      have := (le_div_iff₀ ht).mp (Nat.floor_le hq0); dsimp [j] at *; linarith,
    (lt_div_iff₀ hn1).mpr <| by
      have := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one q); dsimp [j] at *; push_cast; linarith⟩
  have hdisj : ∀ {i k : Fin (n + 1)}, i ≠ k → Disjoint (erCell t n i) (erCell t n k) := by
    intro i k hik; wlog hlt : (i : ℕ) < (k : ℕ) generalizing i k
    · exact (this hik.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hik.symm))).symm
    exact Set.disjoint_left.mpr fun _ hsi hsk ↦ not_lt_of_ge (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) ht.le) hn1.le) hsk.1)
      hsi.2
  exact ⟨j, hmem, by
    rw [erStepFn, Finset.sum_eq_single j (fun i _ hij ↦
      indicator_of_notMem (Set.disjoint_left.mp (hdisj hij.symm) hmem) _)
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), indicator_of_mem hmem]⟩

private lemma tendsto_erStepFn {T : ℝ} (hT : 0 ≤ T) {g : Icc (0 : ℝ) T → ℝ} (hg : IsCadlag g)
    {t : Icc (0 : ℝ) T} (ht : 0 < (t : ℝ)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (t : ℝ)) :
    Tendsto (fun n ↦ erStepFn g t n s) atTop (𝓝 (g (clampTimeIcc hT s))) := by
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans t.2.2⟩
  rw [clampTimeIcc_of_mem hT hsIcc]
  choose j hj_mem hj_eq using fun n ↦ erStepFn_eval (g := g) ht n hs; simp_rw [hj_eq]
  refine (hg.isRightContinuous ⟨s, hsIcc⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_subtype_rng.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_),
      Eventually.of_forall fun n ↦ (hj_mem n).2⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / ε); refine ⟨M, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgt : s < (erGridPt t n (j n) : ℝ) := (hj_mem n).2
  have h2 : (erGridPt t n (j n) : ℝ) = erPt t n (j n) + (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [erGridPt, erPt, Nat.cast_add, Nat.cast_one]; ring
  change |(erGridPt t n (j n) : ℝ) - s| < ε; rw [abs_of_pos (sub_pos.mpr hgt)]
  have hM' := (div_lt_iff₀ hε).mp hM
  have hMn : (M : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
  exact (by linarith [(hj_mem n).1] : (erGridPt t n (j n) : ℝ) - s ≤ (t : ℝ) / ((n : ℝ) + 1))
    |>.trans_lt ((div_lt_iff₀ hn1).mpr (by nlinarith))

private lemma tendsto_rightRiemannSum_clampTimeIcc {T : ℝ} (hT : 0 ≤ T) {g : Icc (0 : ℝ) T → ℝ}
    (hg : IsCadlag g) (t : Icc (0 : ℝ) T) :
    Tendsto (fun n : ℕ ↦ ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), g (erGridPt t n j))
      atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), g (clampTimeIcc hT s))) := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · simp [show (t : ℝ) = 0 from ht0.symm]
  · obtain ⟨B, hB⟩ := isCadlag_exists_bound hg
    have hdct := tendsto_integral_of_dominated_convergence (F := erStepFn g t) (fun _ ↦ B)
      (fun _ ↦ (Finset.measurable_sum Finset.univ fun _ _ ↦
        measurable_const.indicator measurableSet_Ico).aestronglyMeasurable)
      (integrableOn_const (μ := volume) (by simp))
      (fun n ↦ (ae_restrict_mem measurableSet_Ico).mono fun s hs ↦ by
        rcases erStepFn_eval (g := g) ht_pos n hs with ⟨j, -, hj⟩; rw [hj]; exact hB _)
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hs ↦ tendsto_erStepFn hT hg ht_pos hs)
    have hint : ∀ n : ℕ, ∫ s in Ico (0 : ℝ) (t : ℝ), erStepFn g t n s =
        ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), g (erGridPt t n j) := fun n ↦ by
      simp_rw [erStepFn]
      have hfin (S : Finset (Fin (n + 1))) :
          Integrable (fun s ↦ ∑ j ∈ S, (erCell t n j).indicator (fun _ ↦ g (erGridPt t n j)) s)
            (volume.restrict (Ico (0 : ℝ) (t : ℝ))) ∧
          ∫ s in Ico (0 : ℝ) (t : ℝ),
            (∑ j ∈ S, (erCell t n j).indicator (fun _ ↦ g (erGridPt t n j)) s) =
          ∑ j ∈ S, ∫ s in Ico (0 : ℝ) (t : ℝ),
            (erCell t n j).indicator (fun _ ↦ g (erGridPt t n j)) s := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          have ha_int : Integrable ((erCell t n a).indicator (fun _ ↦ g (erGridPt t n a)))
              (volume.restrict (Ico (0 : ℝ) (t : ℝ))) :=
            (integrableOn_const (by simp)).indicator (measurableSet_Ico : MeasurableSet _)
          simp_rw [Finset.sum_insert ha]
          exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
      rw [(hfin Finset.univ).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : erCell t n j ⊆ Ico (0 : ℝ) (t : ℝ) := fun _ hs ↦
        ⟨(div_nonneg (mul_nonneg (Nat.cast_nonneg _) t.2.1) (by positivity)).trans hs.1,
          hs.2.trans_le (erGridPt_le t n j)⟩
      dsimp only [erCell] at hsub ⊢
      rw [integral_indicator measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_self_of_subset_left hsub,
        setIntegral_const, Measure.real_def, Real.volume_Ico,
        show erPt t n (j + 1) - erPt t n j = (t : ℝ) / ((n : ℝ) + 1) by
          simp only [erPt, Nat.cast_add, Nat.cast_one]; ring,
        ENNReal.toReal_ofReal (div_nonneg ht_pos.le (by positivity)), smul_eq_mul]
    simp_rw [hint] at hdct
    rwa [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]

private lemma intervalIntegrable_clampTimeIcc {T : ℝ} (hT : 0 ≤ T) {g : Icc (0 : ℝ) T → ℝ}
    (hg : IsCadlag g) (u v : Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s : ℝ ↦ g (clampTimeIcc hT s)) volume (u : ℝ) (v : ℝ) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [show (u : ℝ) = 0 from le_antisymm u.2.2 u.2.1,
      show (v : ℝ) = 0 from le_antisymm v.2.2 v.2.1]
  · obtain ⟨B, hB⟩ := isCadlag_exists_bound hg
    have hint : IntegrableOn (fun s ↦ g (clampTimeIcc hT s)) (Ioc (0 : ℝ) T) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
        (f := erStepFn g ⟨T, hT, le_rfl⟩)
        (fun _ ↦ (Finset.measurable_sum Finset.univ fun _ _ ↦
          measurable_const.indicator measurableSet_Ico).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ico).mono fun _ hs ↦ tendsto_erStepFn hT hg hT_pos hs))
        B (Eventually.of_forall fun _ ↦ hB _)
    exact ⟨hint.mono_set (Ioc_subset_Ioc u.2.1 v.2.2), hint.mono_set (Ioc_subset_Ioc v.2.1 u.2.2)⟩

/-- Continuity in `t ∈ [0, T]` of `t ↦ ∫ s in 0..t, f (X (clampTimeIcc hT s))`. -/
@[continuity, fun_prop]
theorem continuous_integral_config {T : ℝ} (hT : 0 ≤ T) {f : (S → Bool) → ℝ} (hf : Continuous f)
    (X : SkorokhodIcc T (S → Bool)) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ ∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT s))) := by
  have hg := X.isCadlag.continuous_comp hf; obtain ⟨B, hB⟩ := isCadlag_exists_bound hg
  have hpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine Metric.continuous_iff.mpr fun t ε hε ↦ ⟨ε / max B 1, div_pos hε hpos, fun u hu ↦ ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_clampTimeIcc hT hg ⟨0, le_rfl, hT⟩ t)
    (intervalIntegrable_clampTimeIcc hT hg t u)
  dsimp only [Function.comp_apply] at hadj
  rw [Real.dist_eq, show (∫ s in (0 : ℝ)..(u : ℝ), f (X (clampTimeIcc hT s))) -
      (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT s))) =
      ∫ s in (t : ℝ)..(u : ℝ), f (X (clampTimeIcc hT s)) by linarith, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
      (hB (clampTimeIcc hT s)).trans (le_max_left B 1)).trans_lt
    ((mul_lt_mul_of_pos_left (by simpa [Subtype.dist_eq, Real.dist_eq] using hu) hpos).trans_eq
      (mul_div_cancel₀ ε hpos.ne'))

/-- `configFiltration T S t`-strong measurability of
`X ↦ ∫ s in 0..t, f (X (clampTimeIcc hT s))`. -/
theorem stronglyMeasurable_integral_config [Countable S] {T : ℝ} (hT : 0 ≤ T)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (t : Icc (0 : ℝ) T) :
    StronglyMeasurable[configFiltration T S t]
      (fun X : SkorokhodIcc T (S → Bool) ↦ ∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT s))) :=
  stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) (X : SkorokhodIcc T (S → Bool)) ↦
      ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), f (X (erGridPt t n j)))
    (fun n ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hf.measurable.comp (measurable_eval_configFiltration (erGridPt_le t n j))).stronglyMeasurable
      ).const_mul _)
    (tendsto_pi_nhds.mpr fun X ↦
      tendsto_rightRiemannSum_clampTimeIcc hT (X.isCadlag.continuous_comp hf) t)

/-- The centered occupation field process is strongly adapted to `configFiltration T S`. -/
theorem stronglyAdapted_exclusionField [Countable S] {T : ℝ} (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    StronglyAdapted (configFiltration T S)
      (fun (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) ↦ exclusionField b w (X t)) :=
  fun _ ↦ ((measurable_exclusionField hw).comp
    (measurable_eval_configFiltration le_rfl)).stronglyMeasurable

/-- The Dynkin martingale functional `exclusionDynkinMartingale` is strongly adapted. -/
theorem stronglyAdapted_exclusionDynkinMartingale [Countable S] {T : ℝ} (hT : 0 ≤ T)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    StronglyAdapted (configFiltration T S) (exclusionDynkinMartingale hT c b w) := fun t ↦
  (((measurable_exclusionField hw).comp (measurable_eval_configFiltration le_rfl)).sub
    ((measurable_exclusionField hw).comp (measurable_eval_configFiltration
      (show (⟨0, le_rfl, hT⟩ : Icc 0 T) ≤ t from t.2.1)))).stronglyMeasurable.sub <|
    stronglyMeasurable_integral_config hT
      (continuous_exclusionField (summable_exclusionDriftWeight hc hw)) t

/-- The predictable quadratic variation `exclusionQuadVar` is strongly adapted. -/
theorem stronglyAdapted_exclusionQuadVar [Countable S] {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2)) :
    StronglyAdapted (configFiltration T S) (exclusionQuadVar hT c w) :=
  fun t ↦ stronglyMeasurable_integral_config hT (continuous_exclusionCarreDuChamp hc hw) t

/-- Deterministic pointwise increment bound on `exclusionQuadVar` for $t_1 \le t_2$. -/
theorem exclusionQuadVar_sub_le {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2))
    {t₁ t₂ : Icc (0 : ℝ) T} (h12 : t₁ ≤ t₂) (X : SkorokhodIcc T (S → Bool)) :
    exclusionQuadVar hT c w t₂ X - exclusionQuadVar hT c w t₁ X ≤
      ((t₂ : ℝ) - (t₁ : ℝ)) * ((1 / 2 : ℝ) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2) := by
  have hcad := X.isCadlag.continuous_comp (continuous_exclusionCarreDuChamp hc hw)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_clampTimeIcc hT hcad ⟨0, le_rfl, hT⟩ t₁)
    (intervalIntegrable_clampTimeIcc hT hcad t₁ t₂)
  dsimp only [Function.comp_apply] at hadj
  rw [show exclusionQuadVar hT c w t₂ X - exclusionQuadVar hT c w t₁ X =
      ∫ s in (t₁ : ℝ)..(t₂ : ℝ), exclusionCarreDuChamp c w (X (clampTimeIcc hT s)) by
        simp only [exclusionQuadVar_def]; linarith]
  exact (intervalIntegral.integral_mono_on h12 (intervalIntegrable_clampTimeIcc hT hcad t₁ t₂)
    intervalIntegrable_const fun _ _ ↦ exclusionCarreDuChamp_le hc hw _).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul])

/-- Deterministic pointwise upper bound on `exclusionQuadVar hT c w t X`. -/
theorem exclusionQuadVar_le {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2))
    (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    exclusionQuadVar hT c w t X ≤
      (t : ℝ) * ((1 / 2 : ℝ) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2) := by
  simpa using exclusionQuadVar_sub_le hT hc hw (t₁ := ⟨0, le_rfl, hT⟩) (t₂ := t) t.2.1 X

/-- Uniform pointwise upper bound on `|exclusionDynkinMartingale hT c b w t X|`. -/
theorem abs_exclusionDynkinMartingale_le {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w) (t : Icc (0 : ℝ) T)
    (X : SkorokhodIcc T (S → Bool)) :
    |exclusionDynkinMartingale hT c b w t X| ≤
      2 * ((1 + |b|) * ∑' x, |w x|) +
        (t : ℝ) * ((1 + |b|) * ∑' x, |exclusionDriftWeight c w x|) := by
  have h1 : |exclusionField b w (X t) - exclusionField b w (X ⟨0, le_rfl, hT⟩)| ≤
      2 * ((1 + |b|) * ∑' x, |w x|) := by
    have ha := abs_exclusionField_le (b := b) hw (X t)
    have hb := abs_exclusionField_le (b := b) hw (X ⟨0, le_rfl, hT⟩)
    exact (abs_sub _ _).trans (by linarith)
  have h2 : |∫ s in (0 : ℝ)..(t : ℝ),
        exclusionField b (exclusionDriftWeight c w) (X (clampTimeIcc hT s))| ≤
      (t : ℝ) * ((1 + |b|) * ∑' x, |exclusionDriftWeight c w x|) := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 + |b|) * ∑' x, |exclusionDriftWeight c w x|) fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_exclusionField_le (summable_exclusionDriftWeight hc hw) _)
      |>.trans_eq (by rw [sub_zero, abs_of_nonneg t.2.1, mul_comm])
  rw [exclusionDynkinMartingale_def]; exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Lift of the centered occupation field to `SkorokhodIcc T ℝ`. -/
noncomputable def exclusionFieldPath {T : ℝ} (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (X : SkorokhodIcc T (S → Bool)) : SkorokhodIcc T ℝ :=
  X.map (exclusionField b w) (continuous_exclusionField hw)

@[simp, grind =]
theorem exclusionFieldPath_apply {T : ℝ} (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (X : SkorokhodIcc T (S → Bool)) (t : Icc (0 : ℝ) T) :
    exclusionFieldPath b hw X t = exclusionField b w (X t) := rfl

/-- Continuity of `exclusionFieldPath b hw`. -/
@[continuity, fun_prop]
theorem continuous_exclusionFieldPath {T : ℝ} (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    Continuous (exclusionFieldPath (T := T) b hw) :=
  (SkorokhodIcc.uniformContinuous_map
    (CompactSpace.uniformContinuous_of_continuous (continuous_exclusionField hw))).continuous

/-- Borel measurability of `exclusionFieldPath b hw`. -/
@[fun_prop]
theorem measurable_exclusionFieldPath {T : ℝ} (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    Measurable (exclusionFieldPath (T := T) b hw) := (continuous_exclusionFieldPath b hw).measurable

/-- Integrated drift path $t \mapsto \int_0^t \mathcal{Y}_b(\Delta_c w)(X_s)\,\mathrm{d}s$. -/
noncomputable def exclusionDriftIntegralPath {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (X : SkorokhodIcc T (S → Bool)) : SkorokhodIcc T ℝ :=
  SkorokhodIcc.ofContinuous ⟨fun t : Icc (0 : ℝ) T ↦
      ∫ s in (0 : ℝ)..(t : ℝ), exclusionField b (exclusionDriftWeight c w) (X (clampTimeIcc hT s)),
    continuous_integral_config hT
      (continuous_exclusionField (summable_exclusionDriftWeight hc hw)) X⟩

@[simp, grind =]
theorem exclusionDriftIntegralPath_apply {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (X : SkorokhodIcc T (S → Bool)) (t : Icc (0 : ℝ) T) :
    exclusionDriftIntegralPath hT hc b hw X t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        exclusionField b (exclusionDriftWeight c w) (X (clampTimeIcc hT s)) :=
  rfl

private lemma measurable_skorokhodIcc_of_eval {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (hT : 0 < T) {Φ : Ω → SkorokhodIcc T ℝ}
    (hΦ : ∀ t : Icc (0 : ℝ) T, Measurable (fun ω ↦ Φ ω t)) : Measurable Φ := by
  rw [measurable_iff_comap_le]; change MeasurableSpace.comap Φ inferInstance ≤ _
  rw [SkorokhodIcc.instMeasurableSpace_eq_cylindricalMeasurableSpace hT,
    SkorokhodIcc.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by rw [MeasurableSpace.comap_comp]; exact (hΦ t).comap_le

/-- Borel measurability of `exclusionDriftIntegralPath` on countable site spaces. -/
@[fun_prop]
theorem measurable_exclusionDriftIntegralPath [Countable S] {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    Measurable (exclusionDriftIntegralPath hT hc b hw) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [show exclusionDriftIntegralPath le_rfl hc b hw = fun _ ↦ (0 : SkorokhodIcc 0 ℝ) by
      ext X t; simp [show (t : ℝ) = 0 from le_antisymm t.2.2 t.2.1]]; exact measurable_const
  · exact measurable_skorokhodIcc_of_eval hT_pos fun t ↦
      (stronglyMeasurable_integral_config hT
        (continuous_exclusionField (summable_exclusionDriftWeight hc hw)) t).measurable.mono
        ((configFiltration T S).le t) le_rfl

/-- Càdlàg Dynkin martingale path lift `SkorokhodIcc T (S → Bool) → SkorokhodIcc T ℝ`. -/
noncomputable def exclusionDynkinMartingalePath {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (X : SkorokhodIcc T (S → Bool)) : SkorokhodIcc T ℝ :=
  exclusionFieldPath b hw X - SkorokhodIcc.const (exclusionField b w (X ⟨0, le_rfl, hT⟩)) -
    exclusionDriftIntegralPath hT hc b hw X

@[simp, grind =]
theorem exclusionDynkinMartingalePath_apply {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (X : SkorokhodIcc T (S → Bool)) (t : Icc (0 : ℝ) T) :
    exclusionDynkinMartingalePath hT hc b hw X t = exclusionDynkinMartingale hT c b w t X := rfl

/-- Borel measurability of `exclusionDynkinMartingalePath` on countable site spaces. -/
@[fun_prop]
theorem measurable_exclusionDynkinMartingalePath [Countable S] {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    Measurable (exclusionDynkinMartingalePath hT hc b hw) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [show exclusionDynkinMartingalePath le_rfl hc b hw = fun _ ↦ (0 : SkorokhodIcc 0 ℝ) by
      ext X t; simp [show t = ⟨0, le_rfl, le_rfl⟩ from Subtype.ext (le_antisymm t.2.2 t.2.1)]]
    exact measurable_const
  · exact measurable_skorokhodIcc_of_eval hT_pos fun t ↦
      (stronglyAdapted_exclusionDynkinMartingale hT hc b hw t).measurable.mono
        ((configFiltration T S).le t) le_rfl

/-- Pulling back a `naturalFiltrationIcc id`-stopping time along `exclusionDynkinMartingalePath`
yields a `configFiltration T S`-stopping time. -/
theorem isStoppingTime_comp_exclusionDynkinMartingalePath [Countable S] {T : ℝ} (hT : 0 ≤ T)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    {τ : SkorokhodIcc T ℝ → WithTop (Icc (0 : ℝ) T)}
    (hτ : IsStoppingTime (naturalFiltrationIcc (id : SkorokhodIcc T ℝ → _) measurable_id) τ) :
    IsStoppingTime (configFiltration T S) (τ ∘ exclusionDynkinMartingalePath hT hc b hw) := by
  intro t
  have hle : MeasurableSpace.comap (exclusionDynkinMartingalePath hT hc b hw)
      (naturalFiltrationIcc (id : SkorokhodIcc T ℝ → _) measurable_id t) ≤
      configFiltration T S t := by
    rw [naturalFiltrationIcc_apply, MeasurableSpace.comap_iSup]
    exact iSup_le fun s ↦ by
      rw [MeasurableSpace.comap_iSup]; exact iSup_le fun hst ↦ by
        rw [MeasurableSpace.comap_comp]
        exact (stronglyAdapted_exclusionDynkinMartingale hT hc b hw s).measurable.comap_le.trans
          ((configFiltration T S).mono hst)
  exact hle _ ⟨{Y | τ Y ≤ t}, hτ t, rfl⟩

/-- Pulling back a finite-range `naturalFiltrationIcc id`-stopping time along
`exclusionDynkinMartingalePath` yields a finite-range `configFiltration T S`-stopping time. -/
theorem isFiniteStoppingTimeOn_comp_exclusionDynkinMartingalePath [Countable S] {T : ℝ}
    (hT : 0 ≤ T) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ}
    (hw : Summable w) {τ : SkorokhodIcc T ℝ → Icc (0 : ℝ) T}
    (hτ : IsFiniteStoppingTimeOn (naturalFiltrationIcc (id : SkorokhodIcc T ℝ → _) measurable_id)
      τ) :
    IsFiniteStoppingTimeOn (configFiltration T S) (τ ∘ exclusionDynkinMartingalePath hT hc b hw) :=
  ⟨hτ.finite_range.subset (Set.range_comp_subset_range _ τ),
    isStoppingTime_comp_exclusionDynkinMartingalePath hT hc b hw hτ.2⟩

end ConfigFiltration

/-! ### Part 2: Stationary Exclusion Laws and Unmarked Martingale Estimates -/

section StationaryLaw

variable {S : Type*}

/-- A Borel probability measure $P$ on `SkorokhodIcc T (S → Bool)` ($T > 0$, countable `S`) is a
**stationary symmetric exclusion law** at density `b` and rate kernel `c` if it has Bernoulli
one-time marginals, satisfies the linear and quadratic Dynkin martingale properties, obeys the
Dittrich–Gärtner pure-jump $L^4$ BDG bound, and obeys the Kipnis–Varadhan $H_{-1}$ inequality. -/
structure IsStationaryExclusionLaw [Countable S] (T : ℝ) (hT : 0 < T) (b : unitInterval)
    (c : S → S → ℝ) (P : ProbabilityMeasure (SkorokhodIcc T (S → Bool))) : Prop where
  /-- One-time stationarity marginal: `X t` has law `bernoulliHomMeasure S b`. -/
  map_eval : ∀ t : Icc (0 : ℝ) T, P.toMeasure.map (fun X ↦ X t) = bernoulliHomMeasure S b
  /-- Linear Dynkin martingale property. -/
  martingale_exclusionDynkinMartingale : ∀ {w : S → ℝ}, Summable w →
    Martingale (exclusionDynkinMartingale hT.le c (b : ℝ) w) (configFiltration T S) P.toMeasure
  /-- Compensated quadratic Dynkin martingale property. -/
  martingale_exclusionDynkinMartingale_sq_sub_quadVar : ∀ {w : S → ℝ}, Summable w →
    Martingale (fun t X ↦ (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 2 -
      exclusionQuadVar hT.le c w t X) (configFiltration T S) P.toMeasure
  /-- $L^4$-integrability of `exclusionDynkinMartingale`. -/
  memLp_four_exclusionDynkinMartingale : ∀ {w : S → ℝ}, Summable w → ∀ {B : ℝ}, 0 ≤ B →
    (∀ x, |w x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
    MemLp (exclusionDynkinMartingale hT.le c (b : ℝ) w t) 4 P.toMeasure
  /-- Pure-jump $L^4$ Burkholder–Davis–Gundy inequality. -/
  integral_exclusionDynkinMartingale_pow_four_le : ∀ {w : S → ℝ}, Summable w → ∀ {B : ℝ}, 0 ≤ B →
    (∀ x, |w x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
    ∫ X, (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 4 ∂P.toMeasure ≤
      256 * ∫ X, (exclusionQuadVar hT.le c w t X) ^ 2 ∂P.toMeasure +
        32 * B ^ 2 * ∫ X, exclusionQuadVar hT.le c w t X ∂P.toMeasure
  /-- Kipnis–Varadhan additive-functional $H_{-1}$ maximal inequality. -/
  integral_iSup_sq_le : ∀ {f : (S → Bool) → ℝ}, Continuous f → (∃ M : ℝ, ∀ η, |f η| ≤ M) →
    ∫ η, f η ∂bernoulliHomMeasure S b = 0 → ∀ {B : ℝ}, 0 ≤ B →
    (∀ g : (S → Bool) → ℝ, MemLp g 2 (bernoulliHomMeasure S b) →
      Summable (fun p : S × S ↦ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g) →
      ∫ η, f η * g η ∂bernoulliHomMeasure S b - exclusionDirichletForm c b g ≤ B) →
    ∫ X, (⨆ t : Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)
      ∂P.toMeasure ≤ 80 * T * B
  /-- Single-bond jump structure: almost surely, at every time $t \in (0, T]$ with left limit
  $\eta_- \in \{0, 1\}^S$, either $X_t = \eta_-$ or $X_t$ arises from $\eta_-$ by swapping a
  single pair of sites. -/
  ae_jump_swapCoord : ∀ᵐ X ∂P.toMeasure, ∀ (t : Icc (0 : ℝ) T) (η_minus : S → Bool),
    (0 : ℝ) < (t : ℝ) → Tendsto (fun s ↦ X s) (𝓝[<] t) (𝓝 η_minus) →
    X t = η_minus ∨ ∃ u v : S, X t = swapCoord u v η_minus

namespace IsStationaryExclusionLaw

variable [Countable S] {T : ℝ} {hT : 0 < T} {b : unitInterval} {c : S → S → ℝ}
  {P : ProbabilityMeasure (SkorokhodIcc T (S → Bool))}

private lemma integrable_exclusionQuadVar (hc : IsSymmetricExclusionRate c) {w : S → ℝ}
    (hw : Summable (fun x ↦ (w x) ^ 2)) (t : Icc (0 : ℝ) T) :
    Integrable (exclusionQuadVar hT.le c w t) P.toMeasure :=
  Integrable.of_bound ((stronglyAdapted_exclusionQuadVar hT.le hc hw t).mono
      ((configFiltration T S).le t)).aestronglyMeasurable
    ((t : ℝ) * ((1 / 2 : ℝ) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2)) (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (exclusionQuadVar_nonneg hT.le hc.nonneg w t X)]
      exact exclusionQuadVar_le hT.le hc hw t X)

private lemma integrable_exclusionDynkinMartingale_sq (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) (t : Icc (0 : ℝ) T) :
    Integrable (fun X ↦ (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 2) P.toMeasure :=
  Integrable.of_bound (((stronglyAdapted_exclusionDynkinMartingale hT.le hc (b : ℝ) hw t).pow
      2).mono ((configFiltration T S).le t)).aestronglyMeasurable
    ((2 * ((1 + |(b : ℝ)|) * ∑' x, |w x|) +
      (t : ℝ) * ((1 + |(b : ℝ)|) * ∑' x, |exclusionDriftWeight c w x|)) ^ 2)
    (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_exclusionDynkinMartingale_le hT.le hc (b : ℝ) hw t X) 2)

/-- Expectation of the time integral of a continuous observable equals $t$ times its equilibrium
expectation. -/
theorem integral_timeIntegral_eq (hP : IsStationaryExclusionLaw T hT b c P) {f : (S → Bool) → ℝ}
    (hf : Continuous f) (t : Icc (0 : ℝ) T) :
    ∫ X, (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ∂P.toMeasure =
      (t : ℝ) * ∫ η, f η ∂bernoulliHomMeasure S b := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM_abs : ∀ η, |f η| ≤ max M 0 := fun η ↦
    (show |f η| ≤ M by simpa [Real.norm_eq_abs] using hM η (mem_univ η)).trans (le_max_left M 0)
  let R : ℕ → SkorokhodIcc T (S → Bool) → ℝ := fun n X ↦
    ((t : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), f (X (erGridPt t n j))
  have hR_lim := tendsto_integral_of_dominated_convergence (F := R) (fun _ ↦ (t : ℝ) * max M 0)
    (fun n ↦ (measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      hf.measurable.comp (measurable_eval_config (erGridPt t n j))).aestronglyMeasurable)
    (integrable_const (μ := P.toMeasure) _) (fun n ↦ Eventually.of_forall fun X ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      dsimp only [R]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg t.2.1 hn1.le)]
      have hsum : |∑ j : Fin (n + 1), f (X (erGridPt t n j))| ≤ ((n : ℝ) + 1) * max M 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun _ _ ↦ hM_abs _).trans_eq (by simp [Finset.sum_const])
      exact (mul_le_mul_of_nonneg_left hsum (div_nonneg t.2.1 hn1.le)).trans_eq
        (by field_simp [hn1.ne']))
    (Eventually.of_forall fun X ↦
      tendsto_rightRiemannSum_clampTimeIcc hT.le (X.isCadlag.continuous_comp hf) t)
  have hR_int : ∀ n : ℕ, ∫ X, R n X ∂P.toMeasure = (t : ℝ) * ∫ η, f η ∂bernoulliHomMeasure S b :=
    fun n ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfi : ∀ j : Fin (n + 1),
          Integrable (fun X : SkorokhodIcc T (S → Bool) ↦ f (X (erGridPt t n j))) P.toMeasure :=
        fun j ↦ Integrable.of_bound
          (hf.measurable.comp (measurable_eval_config (erGridPt t n j))).aestronglyMeasurable
          (max M 0) (Eventually.of_forall fun X ↦ by simpa [Real.norm_eq_abs] using hM_abs _)
      dsimp only [R]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hfi j]
      simp_rw [show ∀ j : Fin (n + 1), ∫ X, f (X (erGridPt t n j)) ∂P.toMeasure =
          ∫ η, f η ∂bernoulliHomMeasure S b from fun j ↦ by
        rw [← hP.map_eval (erGridPt t n j),
          integral_map (measurable_eval_config _).aemeasurable hf.aestronglyMeasurable],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hn1.ne']
  simp_rw [hR_int] at hR_lim
  simpa only [Function.comp_apply] using tendsto_nhds_unique hR_lim tendsto_const_nhds

/-- Expectation of `exclusionQuadVar` under a stationary symmetric exclusion law. -/
theorem integral_exclusionQuadVar_eq (hP : IsStationaryExclusionLaw T hT b c P)
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable (fun x ↦ (w x) ^ 2))
    (t : Icc (0 : ℝ) T) :
    ∫ X, exclusionQuadVar hT.le c w t X ∂P.toMeasure =
      (t : ℝ) * (b : ℝ) * (1 - (b : ℝ)) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 := by
  rw [show exclusionQuadVar hT.le c w t = fun X ↦
      ∫ s in (0 : ℝ)..(t : ℝ), exclusionCarreDuChamp c w (X (clampTimeIcc hT.le s)) from rfl,
    hP.integral_timeIntegral_eq (continuous_exclusionCarreDuChamp hc hw) t,
    integral_exclusionCarreDuChamp_bernoulliHomMeasure b hc hw]; ring

/-- Second-moment identity for `exclusionDynkinMartingale` under a stationary exclusion law. -/
theorem integral_exclusionDynkinMartingale_sq_eq (hP : IsStationaryExclusionLaw T hT b c P)
    (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable w) (t : Icc (0 : ℝ) T) :
    ∫ X, (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 2 ∂P.toMeasure =
      (t : ℝ) * (b : ℝ) * (1 - (b : ℝ)) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 := by
  have hw2 := summable_sq_of_summable hw; let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have heq := (hP.martingale_exclusionDynkinMartingale_sq_sub_quadVar hw).setIntegral_eq
    (i := z0) (j := t) t.2.1 MeasurableSet.univ
  rw [Measure.restrict_univ, show ∫ X, ((exclusionDynkinMartingale hT.le c (b : ℝ) w z0 X) ^ 2 -
      exclusionQuadVar hT.le c w z0 X) ∂P.toMeasure = 0 by simp [z0],
    integral_sub (integrable_exclusionDynkinMartingale_sq (P := P) (hT := hT) hc hw t)
      (integrable_exclusionQuadVar (P := P) (hT := hT) hc hw2 t)] at heq
  linarith [hP.integral_exclusionQuadVar_eq hc hw2 t]

/-- Almost-sure uniform jump bound $|\Delta \mathcal{Y}_b(w)(X)_t| \le 2 B$ for any `w ∈ ℓ¹(S)`
bounded pointwise by `B ≥ 0`. -/
theorem ae_abs_jump_exclusionFieldPath_le (hP : IsStationaryExclusionLaw T hT b c P)
    {w : S → ℝ} (hw : Summable w) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |w x| ≤ B) :
    ∀ᵐ X ∂P.toMeasure, ∀ (t : Icc (0 : ℝ) T) (l : ℝ),
      (0 : ℝ) < (t : ℝ) →
      Tendsto (fun s ↦ exclusionFieldPath (b : ℝ) hw X s) (𝓝[<] t) (𝓝 l) →
      |exclusionFieldPath (b : ℝ) hw X t - l| ≤ 2 * B := by
  filter_upwards [hP.ae_jump_swapCoord] with X hX t l ht hl
  obtain ⟨η_minus, hη⟩ := X.isCadlag.tendsto_nhdsLT t
  let sSeq : ℕ → Icc (0 : ℝ) T := fun k ↦
    ⟨max (0 : ℝ) ((t : ℝ) - ((k : ℝ) + 1)⁻¹), le_max_left _ _,
      max_le hT.le ((sub_le_self _ (by positivity)).trans t.2.2)⟩
  have hs_lim : Tendsto sSeq atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
      Eventually.of_forall fun k ↦ show max (0 : ℝ) ((t : ℝ) - ((k : ℝ) + 1)⁻¹) < (t : ℝ) from
        max_lt ht (sub_lt_self _ (by positivity))⟩
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sSeq, sub_zero, max_eq_right ht.le] using
      (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (t : ℝ))).sub hinv)
  have hfl : Tendsto (fun s ↦ exclusionFieldPath (b : ℝ) hw X s) (𝓝[<] t)
      (𝓝 (exclusionField (b : ℝ) w η_minus)) :=
    ((continuous_exclusionField hw).tendsto η_minus).comp hη
  have hl_eq : l = exclusionField (b : ℝ) w η_minus :=
    tendsto_nhds_unique (hl.comp hs_lim) (hfl.comp hs_lim)
  rw [hl_eq, exclusionFieldPath_apply]
  rcases hX t η_minus ht hη with h_eq | ⟨u, v, h_sw⟩
  · rw [h_eq, sub_self, abs_zero]; positivity
  · rw [h_sw, exclusionField_swapCoord (b : ℝ) hw u v η_minus, neg_mul, abs_neg, abs_mul]
    have hocc : |occInd (η_minus v) - occInd (η_minus u)| ≤ 1 := by
      cases η_minus v <;> cases η_minus u <;> norm_num
    have hw_uv : |w v - w u| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB v, hB u])
    exact (mul_le_mul hw_uv hocc (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

end IsStationaryExclusionLaw

/-- **Finite-range stopping-time $L^2$ increment bound**: for every finite-range stopping time
$\tau$ of `configFiltration T S` and lag $\theta \ge 0$, the squared Dynkin martingale increment
over $[\tau, \min(T, \tau + \theta)]$ has expectation at most
$(\theta / 2) \sum_{x, y} c(x, y) (w(y) - w(x))^2$. -/
theorem integral_exclusionDynkinMartingale_sub_sq_le_of_isFiniteStoppingTimeOn [Countable S]
    {T : ℝ} {hT : 0 < T} {b : unitInterval} {c : S → S → ℝ}
    {P : ProbabilityMeasure (SkorokhodIcc T (S → Bool))}
    (hP : IsStationaryExclusionLaw T hT b c P) (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) {τ : SkorokhodIcc T (S → Bool) → Icc (0 : ℝ) T}
    (hτ : IsFiniteStoppingTimeOn (configFiltration T S) τ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ X, (exclusionDynkinMartingale hT.le c (b : ℝ) w (clampTimeIcc hT.le ((τ X : ℝ) + θ)) X -
        exclusionDynkinMartingale hT.le c (b : ℝ) w (τ X) X) ^ 2 ∂P.toMeasure ≤
      (θ / 2) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 := by
  classical
  let M := exclusionDynkinMartingale hT.le c (b : ℝ) w; let Q := exclusionQuadVar hT.le c w
  let μ := P.toMeasure; let ℱ := configFiltration T S; have hw2 := summable_sq_of_summable hw
  let C : ℝ := (1 / 2 : ℝ) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num) <|
    tsum_nonneg fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (hc.nonneg x y) (sq_nonneg _)
  let F := hτ.finite_range.toFinset; let A : Icc (0 : ℝ) T → Set _ := fun r ↦ {X | τ X = r}
  have hmemF : ∀ X, τ X ∈ F := fun X ↦ hτ.finite_range.mem_toFinset.mpr ⟨X, rfl⟩
  have hA_meas : ∀ r : Icc (0 : ℝ) T, MeasurableSet[ℱ r] (A r) := fun r ↦ by
    rw [show A r = {X | τ X ≤ r} \ ⋃ s ∈ F.filter (· < r), {X | τ X ≤ s} by
      ext X; simp only [A, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, Finset.mem_filter, not_exists]
      exact ⟨fun h ↦ ⟨h.le, fun s ⟨_, hsr⟩ hle ↦ hsr.not_ge (h ▸ hle)⟩, fun ⟨h1, h2⟩ ↦
        (lt_or_eq_of_le h1).resolve_left fun hlt ↦ h2 (τ X) ⟨hmemF X, hlt⟩ le_rfl⟩]
    exact (hτ.measurableSet_le r).diff <| Finset.measurableSet_biUnion _ fun s hs ↦
      ℱ.mono (Finset.mem_filter.mp hs).2.le _ (hτ.measurableSet_le s)
  have hdw_nn : 0 ≤ (1 + |(b : ℝ)|) * ∑' x, |exclusionDriftWeight c w x| :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _)
  let Bnd : ℝ := 2 * ((1 + |(b : ℝ)|) * ∑' x, |w x|) +
    T * ((1 + |(b : ℝ)|) * ∑' x, |exclusionDriftWeight c w x|)
  have hBnd0 : 0 ≤ Bnd := add_nonneg (mul_nonneg (by norm_num) <| mul_nonneg (by positivity) <|
    tsum_nonneg fun _ ↦ abs_nonneg _) (mul_nonneg hT.le hdw_nn)
  have hM_bdd : ∀ (t : Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)), |M t X| ≤ Bnd := fun t X ↦
    (abs_exclusionDynkinMartingale_le hT.le hc (b : ℝ) hw t X).trans
      (by linarith [mul_le_mul_of_nonneg_right t.2.2 hdw_nn])
  have hM := hP.martingale_exclusionDynkinMartingale hw
  have hN := hP.martingale_exclusionDynkinMartingale_sq_sub_quadVar hw
  have hatom : ∀ r : Icc (0 : ℝ) T,
      ∫ X in A r, (M (clampTimeIcc hT.le ((r : ℝ) + θ)) X - M r X) ^ 2 ∂μ ≤
        ∫ _ in A r, (θ * C) ∂μ :=
    fun r ↦ by
      let r' : Icc (0 : ℝ) T := clampTimeIcc hT.le ((r : ℝ) + θ)
      have hrr' : r ≤ r' :=
        (le_min r.2.2 (by linarith)).trans (le_max_right (0 : ℝ) (min T ((r : ℝ) + θ)))
      have hdiff_le : (r' : ℝ) - (r : ℝ) ≤ θ := by
        have : (r' : ℝ) = min T ((r : ℝ) + θ) := max_eq_right (le_min hT.le (by linarith [r.2.1]))
        linarith [min_le_right T ((r : ℝ) + θ)]
      let Φ : SkorokhodIcc T (S → Bool) → ℝ := (A r).indicator (M r)
      have hΦ_m : StronglyMeasurable[ℱ r] Φ := (hM.stronglyAdapted r).indicator (hA_meas r)
      have hΦ_ae : AEStronglyMeasurable Φ μ := (hΦ_m.mono (ℱ.le r)).aestronglyMeasurable
      have hΦ_b : ∀ᵐ X ∂μ, ‖Φ X‖ ≤ Bnd := Eventually.of_forall fun X ↦ by
        dsimp only [Φ]; by_cases hX : X ∈ A r
        · rw [indicator_of_mem hX, Real.norm_eq_abs]; exact hM_bdd r X
        · rw [indicator_of_notMem hX, norm_zero]; exact hBnd0
      have hr'_int := (hM.integrable r').bdd_mul hΦ_ae hΦ_b
      have hcross : ∫ X in A r, M r X * (M r' X - M r X) ∂μ = 0 := by
        rw [show ∫ X in A r, M r X * (M r' X - M r X) ∂μ = ∫ X, (Φ X * M r' X - Φ X * M r X) ∂μ by
            rw [← integral_indicator (ℱ.le r _ (hA_meas r))]
            congr 1 with X; dsimp only [Φ]; by_cases hX : X ∈ A r <;> simp [hX, mul_sub],
          integral_sub hr'_int ((hM.integrable r).bdd_mul hΦ_ae hΦ_b), sub_eq_zero,
          ← integral_condExp (ℱ.le r) (f := fun X ↦ Φ X * M r' X)]
        refine integral_congr_ae ?_
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hΦ_m hr'_int (hM.integrable r'),
          hM.condExp_ae_eq hrr'] with X h1 h2
        exact h1.trans (by dsimp only [Pi.mul_apply]; rw [h2])
      have hcr_int : IntegrableOn (fun X ↦ M r X * (M r' X - M r X)) (A r) μ :=
        (((hM.integrable r').sub (hM.integrable r)).bdd_mul ((hM.stronglyAdapted r).mono
          (ℱ.le r)).aestronglyMeasurable (Eventually.of_forall fun X ↦ by
            rw [Real.norm_eq_abs]; exact hM_bdd r X)).integrableOn
      have hMsqI : ∀ t, IntegrableOn (fun X ↦ M t X ^ 2) (A r) μ := fun t ↦
        (IsStationaryExclusionLaw.integrable_exclusionDynkinMartingale_sq
          (b := b) (P := P) (hT := hT) hc hw t).integrableOn
      have hQI : ∀ t, IntegrableOn (Q t) (A r) μ := fun t ↦
        (IsStationaryExclusionLaw.integrable_exclusionQuadVar (P := P) (hT := hT) hc hw2 t
          ).integrableOn
      have hMsq_sub : IntegrableOn (fun X ↦ M r' X ^ 2 - M r X ^ 2) (A r) μ :=
        (hMsqI r').sub (hMsqI r)
      have hN_eq := hN.setIntegral_eq hrr' (hA_meas r)
      rw [integral_sub (hMsqI r') (hQI r'), integral_sub (hMsqI r) (hQI r)] at hN_eq
      rw [show ∫ X in A r, (M r' X - M r X) ^ 2 ∂μ = ∫ X in A r, (Q r' X - Q r X) ∂μ by
          rw [show (fun X ↦ (M r' X - M r X) ^ 2) =
              fun X ↦ (M r' X ^ 2 - M r X ^ 2) - 2 * (M r X * (M r' X - M r X)) by ext; ring,
            integral_sub hMsq_sub (hcr_int.const_mul 2), integral_const_mul, hcross, mul_zero,
            sub_zero, integral_sub (hMsqI r') (hMsqI r), integral_sub (hQI r') (hQI r)]; linarith]
      exact setIntegral_mono_on ((hQI r').sub (hQI r)) (integrableOn_const (by simp))
        (ℱ.le r _ (hA_meas r)) fun X _ ↦ (exclusionQuadVar_sub_le hT.le hc hw2 hrr' X).trans
          (mul_le_mul_of_nonneg_right hdiff_le hC0)
  have hdec : ∀ (g : Icc (0 : ℝ) T → SkorokhodIcc T (S → Bool) → ℝ),
      (fun X ↦ g (τ X) X) = fun X ↦ ∑ r ∈ F, (A r).indicator (g r) X := fun g ↦ funext fun X ↦ by
    rw [Finset.sum_eq_single (τ X) (fun r _ hr ↦ indicator_of_notMem (Ne.symm hr) _)
      (fun h ↦ (h (hmemF X)).elim), indicator_of_mem rfl]
  have hterm_int : ∀ r ∈ F, Integrable ((A r).indicator
      (fun X ↦ (M (clampTimeIcc hT.le ((r : ℝ) + θ)) X - M r X) ^ 2)) μ := fun r _ ↦ by
    let r' := clampTimeIcc hT.le ((r : ℝ) + θ)
    have hsm : StronglyMeasurable (fun X ↦ (M r' X - M r X) ^ 2) :=
      (((hM.stronglyAdapted r').mono (ℱ.le r')).sub ((hM.stronglyAdapted r).mono (ℱ.le r))).pow 2
    exact (Integrable.of_bound hsm.aestronglyMeasurable ((2 * Bnd) ^ 2)
      (Eventually.of_forall fun X ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith [hM_bdd r' X, hM_bdd r X])) 2)).indicator
      (ℱ.le r _ (hA_meas r))
  calc ∫ X, (M (clampTimeIcc hT.le ((τ X : ℝ) + θ)) X - M (τ X) X) ^ 2 ∂μ
      = ∑ r ∈ F, ∫ X in A r, (M (clampTimeIcc hT.le ((r : ℝ) + θ)) X - M r X) ^ 2 ∂μ := by
        rw [hdec fun r X ↦ (M (clampTimeIcc hT.le ((r : ℝ) + θ)) X - M r X) ^ 2,
          MeasureTheory.integral_finsetSum F hterm_int]
        exact Finset.sum_congr rfl fun r _ ↦ integral_indicator (ℱ.le r _ (hA_meas r))
    _ ≤ ∑ r ∈ F, ∫ _ in A r, (θ * C) ∂μ := Finset.sum_le_sum fun r _ ↦ hatom r
    _ = (θ / 2) * ∑' x, ∑' y, c x y * (w y - w x) ^ 2 := by
        rw [show ∑ r ∈ F, ∫ _ in A r, (θ * C) ∂μ = ∫ _, (θ * C) ∂μ by
          conv_rhs => rw [hdec fun _ _ ↦ θ * C]
          rw [MeasureTheory.integral_finsetSum F fun r _ ↦
            (integrable_const _).indicator (ℱ.le r _ (hA_meas r))]
          exact Finset.sum_congr rfl fun r _ ↦ (integral_indicator (ℱ.le r _ (hA_meas r))).symm,
          integral_const, probReal_univ, smul_eq_mul, one_mul]; dsimp only [C]; ring

end StationaryLaw

/-! ### Part 3: Canonical Stationary Exclusion Realization Theorem and Corollaries -/

section LiggettRealization

open PaperLib.ProbabilityTheory

/-- **Liggett–Kipnis–Landim–Dittrich–Gärtner stationary symmetric exclusion realization**:
for any countable site space `S`, horizon `T > 0`, density `b ∈ [0, 1]`, and symmetric exclusion
jump rate kernel `c` (`IsSymmetricExclusionRate c`), there exists a Borel probability measure `P`
on `SkorokhodIcc T (S → Bool)` satisfying `IsStationaryExclusionLaw T hT b c P` (Liggett 1985,
Chs. I & VIII; Kipnis–Landim 1999, App. 1.5–1.6; Dittrich–Gärtner, *Math. Nachr.* **151** (1991),
75–93, Lemma 3). Proved unconditionally under standard Lean axioms via the Harris graphical
stirring construction `exclusionGraphicalLaw`. -/
theorem liggett_stationary_exclusion_process {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) :
    ∃ P : ProbabilityMeasure (SkorokhodIcc T (S → Bool)),
      IsStationaryExclusionLaw T hT b c P :=
  ⟨exclusionGraphicalLaw hT b c,
    { map_eval := map_eval_exclusionGraphicalLaw hT b c
      martingale_exclusionDynkinMartingale := fun hw ↦
        martingale_exclusionDynkinMartingale_exclusionGraphicalLaw hT b hc
          (configFiltration_apply (T := T) (S := S)) hw
      martingale_exclusionDynkinMartingale_sq_sub_quadVar := fun hw ↦
        martingale_exclusionDynkinMartingale_sq_sub_quadVar_exclusionGraphicalLaw hT b hc
          (configFiltration_apply (T := T) (S := S)) hw
      memLp_four_exclusionDynkinMartingale := fun {_} hw {_} _ _ t ↦
        memLp_four_exclusionDynkinMartingale_exclusionGraphicalLaw hT b hc hw t
      integral_exclusionDynkinMartingale_pow_four_le := fun {_} hw {_} hB0 hB t ↦
        integral_exclusionDynkinMartingale_pow_four_le_exclusionGraphicalLaw hT b hc hw hB0 hB t
      integral_iSup_sq_le := fun {_} hf _ _ {_} hB hvar ↦
        integral_iSup_sq_le_exclusionGraphicalLaw hT b hc hf hB hvar
      ae_jump_swapCoord := ae_jump_swapCoord_exclusionGraphicalLaw hT b hc }⟩

/-- The canonical stationary symmetric exclusion probability law on `SkorokhodIcc T (S → Bool)`. -/
noncomputable def stationaryExclusionLaw {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) :
    ProbabilityMeasure (SkorokhodIcc T (S → Bool)) :=
  (liggett_stationary_exclusion_process hT b hc).choose

/-- `stationaryExclusionLaw hT b hc` satisfies `IsStationaryExclusionLaw T hT b c`. -/
theorem isStationaryExclusionLaw_stationaryExclusionLaw {S : Type*} [Countable S] {T : ℝ}
    (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) :
    IsStationaryExclusionLaw T hT b c (stationaryExclusionLaw hT b hc) :=
  (liggett_stationary_exclusion_process hT b hc).choose_spec

end LiggettRealization

/-! ### Part 4: Unconditional Zero-Rate Base Case and Negative-Rate Sharpness -/

section StandardAxiomWitnesses

/-- Borel measurability of the constant-path embedding `(S → Bool) → SkorokhodIcc T (S → Bool)`. -/
@[fun_prop]
theorem measurable_skorokhodIcc_const {S : Type*} [Countable S] {T : ℝ} :
    Measurable (SkorokhodIcc.const : (S → Bool) → SkorokhodIcc T (S → Bool)) := by
  have hu : UniformContinuous (SkorokhodIcc.const : (S → Bool) → SkorokhodIcc T (S → Bool)) :=
    SkorokhodIcc.uniformity_hasBasis.tendsto_right_iff.mpr fun _ hq ↦ Filter.mem_of_superset hq.2
      fun _ hη ↦ ⟨OrderIso.refl _, fun _ ↦ by simpa using hq.1, fun _ ↦ hη⟩
  exact hu.continuous.measurable

private lemma ae_map_const_eq_zero {S : Type*} [Countable S] {T : ℝ} (b : unitInterval)
    {φ : SkorokhodIcc T (S → Bool) → ℝ} (hφ : Measurable φ)
    (h0 : ∀ η : S → Bool, φ (SkorokhodIcc.const η) = 0) :
    φ =ᵐ[(bernoulliHomMeasure S b).map SkorokhodIcc.const] (fun _ ↦ (0 : ℝ)) := by
  have hs : MeasurableSet {X : SkorokhodIcc T (S → Bool) | ¬ φ X = 0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage hφ).compl
  rw [EventuallyEq, ae_iff, Measure.map_apply measurable_skorokhodIcc_const hs,
    show SkorokhodIcc.const ⁻¹' {X : SkorokhodIcc T (S → Bool) | ¬ φ X = 0} = ∅ by
      ext η; simp [h0 η], measure_empty]

/-- **Unconditional base case (zero jump rate)**: `(bernoulliHomMeasure S b).map SkorokhodIcc.const`
satisfies `IsStationaryExclusionLaw T hT b 0` under standard Lean axioms. -/
theorem isStationaryExclusionLaw_zero_rate {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) :
    IsStationaryExclusionLaw T hT b (0 : S → S → ℝ)
      ⟨(bernoulliHomMeasure S b).map SkorokhodIcc.const,
        (Measure.isProbabilityMeasure_map_iff measurable_skorokhodIcc_const.aemeasurable).mpr
          inferInstance⟩ := by
  let ν := bernoulliHomMeasure S b
  let μ := ν.map (SkorokhodIcc.const : (S → Bool) → SkorokhodIcc T (S → Bool))
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_skorokhodIcc_const.aemeasurable).mpr
      inferInstance
  have hM0 : ∀ (w : S → ℝ), Summable w → ∀ t : Icc (0 : ℝ) T,
      exclusionDynkinMartingale hT.le (0 : S → S → ℝ) (b : ℝ) w t =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
    fun w hw t ↦ ae_map_const_eq_zero b
      ((stronglyAdapted_exclusionDynkinMartingale hT.le .zero (b : ℝ) hw t).measurable.mono
        ((configFiltration T S).le t) le_rfl) (exclusionDynkinMartingale_const_zero hT.le _ w t)
  have hQ0 : ∀ (w : S → ℝ), Summable w → ∀ t : Icc (0 : ℝ) T,
      exclusionQuadVar hT.le (0 : S → S → ℝ) w t =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
    fun w hw t ↦ ae_map_const_eq_zero b
      ((stronglyAdapted_exclusionQuadVar hT.le .zero (summable_sq_of_summable hw) t).measurable.mono
        ((configFiltration T S).le t) le_rfl) fun η ↦ exclusionQuadVar_zero_rate hT.le w t _
  refine ⟨fun t ↦ by
      change μ.map (fun X ↦ X t) = ν
      rw [Measure.map_map (measurable_eval_config t) measurable_skorokhodIcc_const]
      exact Measure.map_id,
    fun hw ↦ (martingale_zero ℝ (configFiltration T S) μ).congr
      (stronglyAdapted_exclusionDynkinMartingale hT.le .zero (b : ℝ) hw) fun t ↦ (hM0 _ hw t).symm,
    fun hw ↦ (martingale_zero ℝ (configFiltration T S) μ).congr
      (fun t ↦ ((stronglyAdapted_exclusionDynkinMartingale hT.le .zero (b : ℝ) hw t).pow 2).sub
        (stronglyAdapted_exclusionQuadVar hT.le .zero (summable_sq_of_summable hw) t)) fun t ↦ by
      filter_upwards [hM0 _ hw t, hQ0 _ hw t] with X h1 h2; dsimp; rw [h1, h2]; ring,
    fun hw _ _ _ t ↦ (MemLp.zero (p := 4) (μ := μ)).ae_eq (hM0 _ hw t).symm,
    fun {w} hw {B} _ _ t ↦ by
      change ∫ X, (exclusionDynkinMartingale hT.le (0 : S → S → ℝ) (b : ℝ) w t X) ^ 4 ∂μ ≤
        256 * ∫ X, (exclusionQuadVar hT.le (0 : S → S → ℝ) w t X) ^ 2 ∂μ +
          32 * B ^ 2 * ∫ X, exclusionQuadVar hT.le (0 : S → S → ℝ) w t X ∂μ
      rw [(integral_congr_ae ((hM0 w hw t).mono fun X h ↦
            show _ = (0 : ℝ) by simp [h])).trans (integral_zero _ _),
        (integral_congr_ae ((hQ0 w hw t).mono fun X h ↦
            show _ = (0 : ℝ) by simp [h])).trans (integral_zero _ _),
        (integral_congr_ae (hQ0 w hw t)).trans (integral_zero _ _)]; ring_nf; exact le_rfl,
      ?_, ?_⟩
  · intro f hf ⟨M, hM⟩ _ B hB hvar
    have hf_lp : MemLp f 2 ν := MemLp.of_bound hf.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hM η)
    have hf_sq0 : ∫ η, f η ^ 2 ∂ν = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      by_contra hpos; push Not at hpos; let α : ℝ := (B + 1) / ∫ η, f η ^ 2 ∂ν
      have hst := hvar (fun η ↦ α * f η) (hf_lp.const_mul α) (by simp [summable_zero])
      rw [show exclusionDirichletForm (0 : S → S → ℝ) b (fun η ↦ α * f η) = 0 by
          simp [exclusionDirichletForm_def], sub_zero,
        show (fun η ↦ f η * (α * f η)) = fun η ↦ α * f η ^ 2 by ext η; ring,
        integral_const_mul, div_mul_cancel₀ (B + 1) hpos.ne'] at hst
      linarith
    have hf_ae : ∀ᵐ η ∂ν, f η = 0 := ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hf_lp.integrable_sq).mp hf_sq0).mono fun _ h ↦ sq_eq_zero_iff.mp h
    let zT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
    let U : Set (SkorokhodIcc T (S → Bool)) :=
      ⋂ (n : ℕ) (j : Fin (n + 1)), {X | f (X (erGridPt zT n j)) = 0}
    have hU_m : MeasurableSet U := MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun j ↦
      (measurableSet_singleton (0 : ℝ)).preimage
        (hf.measurable.comp (measurable_eval_config (erGridPt zT n j)))
    have hU_ae : ∀ᵐ X ∂μ, X ∈ U := by
      rw [ae_iff, show {X | X ∉ U} = Uᶜ from rfl, Measure.map_apply measurable_skorokhodIcc_const
        hU_m.compl, show SkorokhodIcc.const ⁻¹' Uᶜ = {η : S → Bool | ¬ f η = 0} by
          ext η; simp only [mem_preimage, mem_compl_iff, U, mem_iInter, mem_ofPred_eq,
            SkorokhodIcc.const_apply]
          exact not_congr ⟨fun h ↦ h 0 ⟨0, zero_lt_one⟩, fun h _ _ ↦ h⟩]
      exact ae_iff.mp hf_ae
    have hG0 : (fun X ↦ ⨆ t : Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..(t : ℝ),
        f (X (clampTimeIcc hT.le s))) ^ 2) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := hU_ae.mono fun X hX ↦ by
      have hXg : ∀ (n : ℕ) (j : Fin (n + 1)), f (X (erGridPt zT n j)) = 0 := by simpa [U] using hX
      have hs0 : ∀ s ∈ Ico (0 : ℝ) T, f (X (clampTimeIcc hT.le s)) = 0 := fun s hs ↦ by
        have hlim := tendsto_erStepFn hT.le (X.isCadlag.continuous_comp hf) (t := zT) hT hs
        rw [show (fun n ↦ erStepFn (f ∘ X) zT n s) = fun _ ↦ (0 : ℝ) from funext fun n ↦ by
          simp [erStepFn, hXg n]] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      have hint0 : ∀ t : Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..(t : ℝ),
          f (X (clampTimeIcc hT.le s)) = 0 := fun t ↦ by
        rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hs0 s ⟨hs.1.le, hs.2.trans_le t.2.2⟩
      simp [hint0]
    change ∫ X, (⨆ t : Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..(t : ℝ),
      f (X (clampTimeIcc hT.le s))) ^ 2) ∂μ ≤ 80 * T * B
    rw [(integral_congr_ae hG0).trans (integral_zero _ _)]; positivity
  · let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
    let zT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
    let W : Set (SkorokhodIcc T (S → Bool)) :=
      (⋂ s : S, {X | X zT s = X z0 s}) ∩
        ⋂ (n : ℕ) (j : Fin (n + 1)) (s : S), {X | X (erGridPt zT n j) s = X z0 s}
    have hW_m : MeasurableSet W :=
      (MeasurableSet.iInter fun s ↦
        measurableSet_eq_fun (measurable_eval_site zT s) (measurable_eval_site z0 s)).inter
        (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun s ↦
          measurableSet_eq_fun (measurable_eval_site (erGridPt zT n j) s)
            (measurable_eval_site z0 s))
    have hW_ae : ∀ᵐ X ∂μ, X ∈ W := by
      rw [ae_iff, show {X | X ∉ W} = Wᶜ from rfl,
        Measure.map_apply measurable_skorokhodIcc_const hW_m.compl,
        show SkorokhodIcc.const ⁻¹' Wᶜ = ∅ by ext η; simp [W]]
      exact measure_empty
    filter_upwards [hW_ae] with X hX t η_minus ht hη
    have hconst : ∀ r : Icc (0 : ℝ) T, X r = X z0 := fun r ↦ funext fun s ↦ by
      rcases eq_or_lt_of_le r.2.2 with hrT | hrT
      · have hr_eq : r = zT := Subtype.ext hrT
        rw [hr_eq]; exact mem_iInter.mp hX.1 s
      · have hXg : ∀ (n : ℕ) (j : Fin (n + 1)),
            occInd (X (erGridPt zT n j) s) = occInd (X z0 s) := fun n j ↦
          congrArg occInd (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hX.2 n) j) s)
        let f_s : (S → Bool) → ℝ := fun η ↦ occInd (η s)
        have hf_s : Continuous f_s :=
          (continuous_of_discreteTopology (f := occInd)).comp (continuous_apply s)
        have hlim := tendsto_erStepFn hT.le (X.isCadlag.continuous_comp hf_s) (t := zT) hT
          ⟨r.2.1, hrT⟩
        have hstep : (fun n ↦ erStepFn (f_s ∘ X) zT n (r : ℝ)) =
            fun _ ↦ occInd (X z0 s) := funext fun n ↦ by
          rcases erStepFn_eval (g := f_s ∘ X) (t := zT) hT n ⟨r.2.1, hrT⟩ with ⟨j, -, hj⟩
          exact hj.trans (hXg n j)
        rw [hstep, show clampTimeIcc hT.le (r : ℝ) = r from clampTimeIcc_of_mem hT.le r.2] at hlim
        have hocc_eq : occInd (X r s) = occInd (X z0 s) :=
          tendsto_nhds_unique hlim tendsto_const_nhds
        cases h1 : X r s <;> cases h2 : X z0 s <;> simp [h1, h2] at hocc_eq ⊢
    let sSeq : ℕ → Icc (0 : ℝ) T := fun k ↦
      ⟨max (0 : ℝ) ((t : ℝ) - ((k : ℝ) + 1)⁻¹), le_max_left _ _,
        max_le hT.le ((sub_le_self _ (by positivity)).trans t.2.2)⟩
    have hs_lim : Tendsto sSeq atTop (𝓝[<] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
        Eventually.of_forall fun k ↦ show max (0 : ℝ) ((t : ℝ) - ((k : ℝ) + 1)⁻¹) < (t : ℝ) from
          max_lt ht (sub_lt_self _ (by positivity))⟩
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sSeq, sub_zero, max_eq_right ht.le] using
        (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (t : ℝ))).sub hinv)
    have hη_seq := hη.comp hs_lim
    rw [show ((fun s ↦ X s) ∘ sSeq) = fun _ ↦ X z0 from funext fun k ↦ hconst (sSeq k)] at hη_seq
    exact Or.inl ((hconst t).trans (tendsto_nhds_unique tendsto_const_nhds hη_seq))

/-- **Sharpness of rate nonnegativity**: on `S = Bool` with `b = 1 / 2` and symmetric negative
jump rate `c x y = if x = y then 0 else -1`, no probability measure satisfies
`IsStationaryExclusionLaw T hT b c` under standard Lean axioms. -/
theorem not_exists_isStationaryExclusionLaw_of_neg_rate {T : ℝ} (hT : 0 < T) :
    ¬ ∃ P : ProbabilityMeasure (SkorokhodIcc T (Bool → Bool)),
      IsStationaryExclusionLaw T hT ⟨1 / 2, by norm_num, by norm_num⟩
        (fun x y : Bool ↦ if x = y then (0 : ℝ) else -1) P := by
  let b : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let c : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else -1
  let w : Bool → ℝ := fun x ↦ if x then 1 else 0
  rintro ⟨P, hP⟩; have hw : Summable w := (hasSum_fintype w).summable
  have hcarre : ∀ η : Bool → Bool,
      exclusionCarreDuChamp c w η = -(occInd (η true) - occInd (η false)) ^ 2 := fun η ↦ by
    rw [exclusionCarreDuChamp_def, tsum_fintype]; simp_rw [tsum_fintype]
    simp only [Fintype.sum_bool, c, w, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]; ring
  let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩; let zT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have heq := (hP.martingale_exclusionDynkinMartingale_sq_sub_quadVar hw).setIntegral_eq
    (i := z0) (j := zT) hT.le MeasurableSet.univ
  have hM_sq : Integrable (fun X ↦ (exclusionDynkinMartingale hT.le c (b : ℝ) w zT X) ^ 2)
      P.toMeasure := ((hP.memLp_four_exclusionDynkinMartingale hw zero_le_one
    (fun x ↦ by cases x <;> simp [w]) zT).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hf_cont : Continuous (fun η : Bool → Bool ↦ -(occInd (η true) - occInd (η false)) ^ 2) :=
    continuous_of_discreteTopology
  have hQ_eq : exclusionQuadVar hT.le c w zT = fun X ↦ ∫ s in (0 : ℝ)..(zT : ℝ),
      -(occInd (X (clampTimeIcc hT.le s) true) - occInd (X (clampTimeIcc hT.le s) false)) ^ 2 :=
    funext fun X ↦ by simp [exclusionQuadVar_def, hcarre]
  have hQ_int : Integrable (exclusionQuadVar hT.le c w zT) P.toMeasure := hQ_eq ▸
    Integrable.of_bound ((stronglyMeasurable_integral_config hT.le hf_cont zT).mono
      ((configFiltration T Bool).le zT)).aestronglyMeasurable T (Eventually.of_forall fun X ↦
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
          cases X (clampTimeIcc hT.le s) true <;> cases X (clampTimeIcc hT.le s) false <;> norm_num
        ).trans_eq (by simp [zT, abs_of_pos hT]))
  have hQ_val : ∫ X, exclusionQuadVar hT.le c w zT X ∂P.toMeasure = -T / 2 := by
    rw [hQ_eq, hP.integral_timeIntegral_eq hf_cont zT, integral_neg,
      integral_occInd_sub_occInd_sq_of_ne b Bool.false_ne_true]; dsimp only [zT, b]; ring
  rw [Measure.restrict_univ, show ∫ X, ((exclusionDynkinMartingale hT.le c (b : ℝ) w z0 X) ^ 2 -
      exclusionQuadVar hT.le c w z0 X) ∂P.toMeasure = 0 by simp [z0],
    integral_sub hM_sq hQ_int, hQ_val] at heq
  linarith [integral_nonneg (μ := P.toMeasure)
    (f := fun X ↦ (exclusionDynkinMartingale hT.le c (b : ℝ) w zT X) ^ 2) fun _ ↦ sq_nonneg _]

end StandardAxiomWitnesses

end ProbabilityTheory
