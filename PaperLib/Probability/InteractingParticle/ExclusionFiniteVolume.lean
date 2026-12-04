module

public import PaperLib.Probability.InteractingParticle.ExclusionGraphicalPath
public import PaperLib.Probability.InteractingParticle.ExclusionSemigroup
public import PaperLib.Probability.FunctionalLimit.ConfigTimeReversal
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.PureJumpQuartic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.Compact

/-!
# Finite-Volume Exclusion Process: Markov Property, Dynkin Martingales, Time-Reversal, and $L^4$ BDG

Finite-volume Markov property, Dynkin martingales, time-reversal invariance, and pure-jump $L^4$
Burkholder–Davis–Gundy bound for the symmetric exclusion process, under standard Lean axioms.

## Main definitions
* `PaperLib.ProbabilityTheory.truncDynkinMartingale`, `PaperLib.ProbabilityTheory.truncQuadVar`

## Main results
* `PaperLib.ProbabilityTheory.setIntegral_eval_exclusionGraphicalLaw_truncRate`: Markov property.
* `PaperLib.ProbabilityTheory.martingale_truncDynkinMartingale`,
  `PaperLib.ProbabilityTheory.martingale_truncDynkinMartingale_sq_sub_truncQuadVar`
* `PaperLib.ProbabilityTheory.map_timeRevConfig_exclusionGraphicalLaw_truncRate`: time-reversal.
* `PaperLib.ProbabilityTheory.integral_exclusionDynkinMartingale_pow_four_le_truncRate`: $L^4$ BDG.

## References
* T. M. Liggett, *Interacting Particle Systems*, Springer, 1985. ISBN: `978-0-387-96069-2`.
* C. Kipnis, C. Landim, *Scaling Limits of Interacting Particle Systems*, Springer, 1999.
* P. Dittrich, J. Gärtner, *A central limit theorem for the weakly asymmetric simple exclusion
  process*, Math. Nachr. 151 (1991), 75–93, Lemma 3. DOI: `10.1002/mana.19911510107`.
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory
variable {S : Type*}

/-! ### Private Utilities: Finite-Volume Semigroup Representation and Path Measurability -/

private def finMapExtend [DecidableEq S] (F : Finset S) (σ : F → F) (x : S) : S :=
  if h : x ∈ F then (σ ⟨x, h⟩).1 else x

private def stirBwdRestrict (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (ω : ExclusionClockSample S) : F → F :=
  fun x ↦ ⟨stirBwd (truncRate c F) 0 t ω x.1, stirBwd_truncRate_mem 0 t ω x.2⟩

private lemma stirBwd_truncRate_eq_finMapExtend [DecidableEq S] (c : S → S → ℝ) (F : Finset S)
    (t : ℝ) (ω : ExclusionClockSample S) (x : S) :
    stirBwd (truncRate c F) 0 t ω x = finMapExtend F (stirBwdRestrict c F t ω) x := by
  by_cases hx : x ∈ F <;> simp [finMapExtend, stirBwdRestrict, hx, stirBwd_truncRate_of_notMem]

private def stirBwdEvent (c : S → S → ℝ) (F : Finset S) (t : ℝ) (σ : F → F) :
    Set (ExclusionClockSample S) := {ω | stirBwdRestrict c F t ω = σ}

private lemma measurableSet_stirBwdEvent [Countable S] (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (σ : F → F) : MeasurableSet (stirBwdEvent c F t σ) := by
  rw [show stirBwdEvent c F t σ =
      ⋂ x : F, {ω : ExclusionClockSample S | stirBwd (truncRate c F) 0 t ω x.1 = (σ x).1} by
    ext ω; simp [stirBwdEvent, stirBwdRestrict, funext_iff, Subtype.ext_iff]]
  exact MeasurableSet.iInter fun x ↦ measurableSet_stirBwd_eq (truncRate c F) 0 t x.1 (σ x).1

private lemma stirBwd_finSum_eq [DecidableEq S] (c : S → S → ℝ) (F : Finset S) (t : ℝ)
    (g : (S → Bool) → ℝ) (η : S → Bool) :
    (fun ω ↦ g (fun x ↦ η (stirBwd (truncRate c F) 0 t ω x))) =
      fun ω ↦ ∑ σ : F → F, (stirBwdEvent c F t σ).indicator
        (fun _ ↦ g (fun x ↦ η (finMapExtend F σ x))) ω := by
  ext ω
  rw [Finset.sum_eq_single (stirBwdRestrict c F t ω)
    (fun σ _ hne ↦ Set.indicator_of_notMem (fun h : stirBwdRestrict c F t ω = σ ↦ hne h.symm) _)
    (fun h ↦ absurd (Finset.mem_univ _) h),
    Set.indicator_of_mem (show ω ∈ stirBwdEvent c F t _ from rfl)]
  congr 1; ext x; rw [stirBwd_truncRate_eq_finMapExtend]

private lemma truncExclusionSemigroup_eq_finSum [Countable S] [DecidableEq S]
    (c : S → S → ℝ) (F : Finset S) (t : ℝ) (g : (S → Bool) → ℝ) (η : S → Bool) :
    truncExclusionSemigroup c F t g η =
      ∑ σ : F → F, (exclusionClockMeasure S).real (stirBwdEvent c F t σ) *
        g (fun x ↦ η (finMapExtend F σ x)) := by
  rw [truncExclusionSemigroup_def, stirBwd_finSum_eq, integral_finsetSum Finset.univ fun σ _ ↦
    (integrable_const _).indicator (measurableSet_stirBwdEvent c F t σ)]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [integral_indicator_const _ (measurableSet_stirBwdEvent c F t σ), smul_eq_mul]

private lemma exists_abs_le_of_continuous {g : (S → Bool) → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η : S → Bool, |g η| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun η ↦ by
    simpa [Real.norm_eq_abs] using (hM η (Set.mem_univ η)).trans (le_max_left M 0)⟩

private lemma abs_integral_Ioc_le {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hM : ∀ r, |f r| ≤ M) :
    |∫ r in Set.Ioc a b, f r| ≤ M * (b - a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := a) (b := b)
    (f := f) fun r _ ↦ by simpa [Real.norm_eq_abs] using hM r
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hb

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma integrable_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {Cf Cg : ℝ} (hCf0 : 0 ≤ Cf) (hCf : ∀ ω, |f ω| ≤ Cf)
    (hCg : ∀ ω, |g ω| ≤ Cg) : Integrable (fun ω ↦ f ω * g ω) μ :=
  integrable_of_abs_le (hf.mul hg) fun ω ↦ by
    rw [abs_mul]; exact mul_le_mul (hCf ω) (hCg ω) (abs_nonneg _) hCf0

private lemma measurable_eval_config_Icc [Countable S] {T : ℝ} (hT : 0 < T)
    (t : Set.Icc (0 : ℝ) T) : Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t) := by
  rw [measurable_iff_comap_le,
    show (SkorokhodIcc.instMeasurableSpace : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
      SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) from
      SkorokhodIcc.instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT,
    SkorokhodIcc.cylindricalMeasurableSpace_def]
  exact le_iSup (fun s : Set.Icc (0 : ℝ) T ↦
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) t

private lemma measurableSet_siteCylinder [Countable S] {T : ℝ} (hT : 0 < T) {k : ℕ}
    (r : Fin k → Set.Icc (0 : ℝ) T) (x : Fin k → S) (val : Fin k → Bool) :
    MeasurableSet {X : SkorokhodIcc T (S → Bool) | ∀ j : Fin k, X (r j) (x j) = val j} := by
  rw [show {X : SkorokhodIcc T (S → Bool) | ∀ j : Fin k, X (r j) (x j) = val j} =
      ⋂ j : Fin k, (fun X : SkorokhodIcc T (S → Bool) ↦ X (r j) (x j)) ⁻¹' {val j} by ext X; simp]
  exact MeasurableSet.iInter fun j ↦
    ((measurable_pi_apply (x j)).comp (measurable_eval_config_Icc hT (r j)))
      (measurableSet_singleton (val j))

private def canonicalConfigFiltration [Countable S] {T : ℝ} (hT : 0 < T) :
    Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool))) where
  seq s := ⨆ (r : Set.Icc (0 : ℝ) T) (_ : r ≤ s),
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X r) inferInstance
  mono' _ _ hs := biSup_mono fun _ hr ↦ hr.trans hs
  le' _ := iSup₂_le fun r _ ↦ (measurable_eval_config_Icc hT r).comap_le

private lemma measurable_eval_of_filtration {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) :
    Measurable[ℱ t] (fun X : SkorokhodIcc T (S → Bool) ↦ X s) := by
  rw [measurable_iff_comap_le, hℱ t]
  exact le_iSup₂ (f := fun (r : Set.Icc (0 : ℝ) T) (_ : r ≤ t) ↦
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X r) inferInstance) s hst

private lemma measurable_of_tendsto_metrizable' {α β : Type*} (m : MeasurableSpace α)
    [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : ℕ → α → β} {g : α → β} (hf : ∀ n, Measurable[m] (f n))
    (hlim : Tendsto f atTop (𝓝 g)) : Measurable[m] g :=
  measurable_of_tendsto_metrizable hf hlim

private lemma stronglyMeasurable_integral_prod_right' {α β : Type*} (m : MeasurableSpace α)
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] {f : α → β → ℝ}
    (hf : StronglyMeasurable[m.prod inferInstance] (Function.uncurry f)) :
    StronglyMeasurable[m] fun x ↦ ∫ y, f x y ∂ν :=
  hf.integral_prod_right

private lemma measurable_comp_clampTimeIcc_min_of_filtration [Countable S] {T : ℝ} (hT : 0 < T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {g : (S → Bool) → ℝ} (hg : Continuous g) (t : Set.Icc (0 : ℝ) T) :
    Measurable[(ℱ t).prod inferInstance]
      (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦ g (p.1 (clampTimeIcc hT.le (min (t : ℝ) p.2)))) := by
  have hfst : @Measurable (SkorokhodIcc T (S → Bool) × ℝ) (SkorokhodIcc T (S → Bool))
      ((ℱ t).prod inferInstance) (ℱ t) Prod.fst := @measurable_fst _ _ (ℱ t) inferInstance
  have hsnd : @Measurable (SkorokhodIcc T (S → Bool) × ℝ) ℝ
      ((ℱ t).prod inferInstance) inferInstance Prod.snd := @measurable_snd _ _ (ℱ t) inferInstance
  let rpt (n k : ℕ) : Set.Icc (0 : ℝ) T :=
    clampTimeIcc hT.le (min (t : ℝ) (((k : ℝ) + 1) / ((n : ℝ) + 1)))
  have hrpt_le : ∀ n k, rpt n k ≤ t := fun n k ↦ by
    change (rpt n k : ℝ) ≤ (t : ℝ)
    rw [coe_clampTimeIcc]
    exact max_le t.2.1 ((min_le_right _ _).trans (min_le_left _ _))
  let ψ (n : ℕ) (q : SkorokhodIcc T (S → Bool) × ℕ) : ℝ := g (q.1 (rpt n q.2))
  have hψ_meas : ∀ n : ℕ, Measurable[(ℱ t).prod inferInstance] (ψ n) := fun n U hU ↦ by
    rw [show ψ n ⁻¹' U = ⋃ k : ℕ, ((fun X ↦ g (X (rpt n k))) ⁻¹' U) ×ˢ {k} by ext ⟨X, k⟩; simp [ψ]]
    exact @MeasurableSet.iUnion _ _ ((ℱ t).prod inferInstance) _ _ fun k ↦
      @MeasurableSet.prod _ _ (ℱ t) inferInstance _ _
        ((hg.measurable.comp (measurable_eval_of_filtration hℱ (hrpt_le n k))) hU)
        (measurableSet_singleton k)
  refine measurable_of_tendsto_metrizable' ((ℱ t).prod inferInstance)
    (f := fun n p ↦ ψ n (p.1, ⌊max 0 (min (t : ℝ) p.2) * ((n : ℝ) + 1)⌋₊))
    (fun n ↦ (hψ_meas n).comp (hfst.prodMk (Nat.measurable_floor.comp
      ((measurable_const.max (measurable_const.min hsnd)).mul measurable_const))))
    (tendsto_pi_nhds.mpr fun ⟨X, r⟩ ↦ ?_)
  let u : Set.Icc (0 : ℝ) T := clampTimeIcc hT.le (min (t : ℝ) r)
  have hu_val : (u : ℝ) = max 0 (min (t : ℝ) r) := by
    rw [coe_clampTimeIcc, min_eq_right ((min_le_left _ _).trans t.2.2)]
  let k (n : ℕ) : ℕ := ⌊(u : ℝ) * ((n : ℝ) + 1)⌋₊
  have ha_gt : ∀ n : ℕ, (u : ℝ) < ((k n : ℝ) + 1) / ((n : ℝ) + 1) := fun n ↦ by
    rw [lt_div_iff₀ (by positivity)]; exact Nat.lt_floor_add_one _
  have hrpt_val : ∀ n : ℕ, (rpt n (k n) : ℝ) = min (t : ℝ) (((k n : ℝ) + 1) / ((n : ℝ) + 1)) :=
    fun n ↦ by
      rw [coe_clampTimeIcc, min_eq_right ((min_le_left _ _).trans t.2.2),
        max_eq_right (le_min t.2.1 (u.2.1.trans (ha_gt n).le))]
  have hut : (u : ℝ) ≤ (t : ℝ) := by rw [hu_val]; exact max_le t.2.1 (min_le_left _ _)
  rcases hut.eq_or_lt with hut_eq | hut_lt
  · have hconst : ∀ n : ℕ, rpt n (k n) = u := fun n ↦ Subtype.ext (by
      rw [hrpt_val, min_eq_left (hut_eq ▸ (ha_gt n).le), hut_eq])
    exact (tendsto_const_nhds (x := g (X u))).congr fun n ↦ by simp [ψ, ← hu_val, k, hconst]
  · have hu_gt : ∀ n : ℕ, u < rpt n (k n) := fun n ↦ by
      change (u : ℝ) < (rpt n (k n) : ℝ); rw [hrpt_val]; exact lt_min hut_lt (ha_gt n)
    have hhi : Tendsto (fun n : ℕ ↦ (u : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
    have hu_tend : Tendsto (fun n ↦ rpt n (k n)) atTop (𝓝[>] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_subtype_rng.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ ↦ (u : ℝ)) (f := fun n : ℕ ↦ (rpt n (k n) : ℝ))
        (h := fun n : ℕ ↦ (u : ℝ) + 1 / ((n : ℝ) + 1)) tendsto_const_nhds hhi
        (fun n ↦ (hu_gt n).le) (fun n ↦ ?_)), Eventually.of_forall hu_gt⟩
      dsimp only; rw [hrpt_val]; refine (min_le_right _ _).trans ?_
      have hfl : (k n : ℝ) ≤ (u : ℝ) * ((n : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg u.2.1 (by positivity))
      rw [show (u : ℝ) + 1 / ((n : ℝ) + 1) = ((u : ℝ) * ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1) by
        field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact ((hg.continuousAt.tendsto.comp (X.isCadlag.1 u)).comp hu_tend).congr fun n ↦ by
      simp [ψ, ← hu_val, k]

private lemma measurable_comp_clampTimeIcc [Countable S] {T : ℝ} (hT : 0 < T)
    {g : (S → Bool) → ℝ} (hg : Continuous g) :
    Measurable (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦ g (p.1 (clampTimeIcc hT.le p.2))) := by
  let ℱ := canonicalConfigFiltration (S := S) hT
  have hm := measurable_comp_clampTimeIcc_min_of_filtration (ℱ := ℱ) hT (fun _ ↦ rfl) hg
    ⟨T, hT.le, le_rfl⟩
  rw [show (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦ g (p.1 (clampTimeIcc hT.le p.2))) =
      fun p ↦ g (p.1 (clampTimeIcc hT.le (min T p.2))) by
    ext ⟨X, r⟩; congr 2; exact Subtype.ext (by simp [coe_clampTimeIcc])]
  exact hm.mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl

private lemma intervalIntegrable_comp_clampTimeIcc [Countable S] {T : ℝ} (hT : 0 < T)
    {g : (S → Bool) → ℝ} (hg : Continuous g) (X : SkorokhodIcc T (S → Bool)) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ g (X (clampTimeIcc hT.le s))) volume a b := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous hg
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
    ((measurable_comp_clampTimeIcc hT hg).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma integrable_eval_of_continuous [Countable S] {T : ℝ} (hT : 0 < T)
    {μ : Measure (SkorokhodIcc T (S → Bool))} [IsFiniteMeasure μ]
    {h : (S → Bool) → ℝ} (hh : Continuous h) (t : Set.Icc (0 : ℝ) T) :
    Integrable (fun X ↦ h (X t)) μ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous hh
  exact integrable_of_abs_le (C := M)
    (hh.measurable.comp (measurable_eval_config_Icc hT t)).aestronglyMeasurable fun X ↦ hM (X t)

private lemma integrable_Ioc_clamp [Countable S] {T : ℝ} (hT : 0 < T)
    {μ : Measure (SkorokhodIcc T (S → Bool))} [IsFiniteMeasure μ]
    {h : (S → Bool) → ℝ} (hh : Continuous h) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun X ↦ ∫ r in Set.Ioc a b, h (X (clampTimeIcc hT.le r))) μ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous hh
  exact integrable_of_abs_le (C := M * (b - a))
    (measurable_comp_clampTimeIcc hT hh).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    fun X ↦ abs_integral_Ioc_le hab fun _ ↦ hM _

private lemma measurable_truncExclusionSemigroup_prod [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) {h : (S → Bool) → ℝ} (hh : Continuous h) :
    Measurable (fun p : (S → Bool) × ℝ ↦ truncExclusionSemigroup c F (max 0 p.2) h p.1) := by
  let ψ (n : ℕ) (q : (S → Bool) × ℕ) : ℝ :=
    truncExclusionSemigroup c F ((q.2 : ℝ) / ((n : ℝ) + 1)) h q.1
  have hψ_meas : ∀ n : ℕ, Measurable (ψ n) := fun n U hU ↦ by
    rw [show ψ n ⁻¹' U = ⋃ k : ℕ,
        ((fun η ↦ truncExclusionSemigroup c F ((k : ℝ) / ((n : ℝ) + 1)) h η) ⁻¹' U) ×ˢ {k} by
      ext ⟨η, k⟩; simp [ψ]]
    exact MeasurableSet.iUnion fun k ↦
      ((continuous_truncExclusionSemigroup c F _ hh).measurable hU).prod (measurableSet_singleton k)
  refine measurable_of_tendsto_metrizable (f := fun n p ↦ ψ n (p.1, ⌊max 0 p.2 * ((n : ℝ) + 1)⌋₊))
    (fun n ↦ (hψ_meas n).comp (measurable_fst.prodMk
      (Nat.measurable_floor.comp ((measurable_const.max measurable_snd).mul measurable_const))))
    (tendsto_pi_nhds.mpr fun ⟨η, r⟩ ↦ ?_)
  have hcont : ContinuousOn (fun u ↦ truncExclusionSemigroup c F u h η) (Set.Ici 0) :=
    fun _ hu ↦ (hasDerivWithinAt_truncExclusionSemigroup hc F hu h η).continuousWithinAt
  have hlo : Tendsto (fun n : ℕ ↦ max 0 r - 1 / ((n : ℝ) + 1)) atTop (𝓝 (max 0 r)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
  refine ((hcont (max 0 r) (le_max_left 0 r)).tendsto).comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ max 0 r - 1 / ((n : ℝ) + 1))
      (h := fun _ ↦ max 0 r) hlo tendsto_const_nhds (fun n ↦ by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hn1]
        have hmul : (max 0 r - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
            max 0 r * ((n : ℝ) + 1) - 1 := by field_simp
        linarith [Nat.lt_floor_add_one (max 0 r * ((n : ℝ) + 1))])
      (fun n ↦ (div_le_iff₀ (by positivity)).mpr
        (Nat.floor_le (mul_nonneg (le_max_left 0 r) (by positivity)))),
      Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)⟩)

private lemma martingale_of_setIntegral_eq' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [Preorder ι] {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}
    (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hset : ∀ i j, i ≤ j → ∀ A, MeasurableSet[ℱ i] A → ∫ ω in A, f i ω ∂μ = ∫ ω in A, f j ω ∂μ) :
    Martingale f ℱ μ :=
  ⟨hadp, fun i j hij ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hint j)
    (fun _ _ _ ↦ (hint i).integrableOn) (fun A hA _ ↦ hset i j hij A hA)
    (hadp i).aestronglyMeasurable).symm⟩

/-! ### Part 1: Cylinder $\pi$-$\lambda$ Set-Integral Lemma and Adaptedness -/

private def pastSiteCylinders {T : ℝ} (s : Set.Icc (0 : ℝ) T) :
    Set (Set (SkorokhodIcc T (S → Bool))) :=
  {E | ∃ (k : ℕ) (r : Fin k → Set.Icc (0 : ℝ) T) (_ : ∀ j, r j ≤ s)
    (x : Fin k → S) (b : Fin k → Bool), E = {X | ∀ j, X (r j) (x j) = b j}}

private lemma isPiSystem_pastSiteCylinders {T : ℝ} (s : Set.Icc (0 : ℝ) T) :
    IsPiSystem (pastSiteCylinders (S := S) s) := by
  rintro _ ⟨k₁, r₁, hr₁, x₁, b₁, rfl⟩ _ ⟨k₂, r₂, hr₂, x₂, b₂, rfl⟩ _
  refine ⟨k₁ + k₂, Fin.append r₁ r₂,
    fun j ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hr₁ i)
      (fun i ↦ by simpa [Fin.append_right] using hr₂ i) j,
    Fin.append x₁ x₂, Fin.append b₁ b₂, ?_⟩
  ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_add]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h1 i,
      fun j ↦ by simpa [Fin.append_right] using h2 j⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h1 i,
      fun j ↦ by simpa [Fin.append_right] using h2 j⟩⟩

private lemma generateFrom_pastSiteCylinders_eq {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    (s : Set.Icc (0 : ℝ) T) :
    ℱ s = MeasurableSpace.generateFrom (pastSiteCylinders (S := S) s) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [hℱ s]; refine iSup₂_le fun r hr ↦ ?_
    change MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X r)
        (⨆ x : S, MeasurableSpace.comap (fun η : S → Bool ↦ η x) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]; refine iSup_le fun x ↦ ?_
    rw [MeasurableSpace.comap_comp]; rintro _ ⟨B, _, rfl⟩
    by_cases hT : true ∈ B <;> by_cases hF : false ∈ B
    · rw [show B = Set.univ by ext b; cases b <;> simp [hT, hF], Set.preimage_univ]
      exact @MeasurableSet.univ _ (MeasurableSpace.generateFrom _)
    · rw [show B = {true} by ext b; cases b <;> simp [hT, hF]]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ ↦ r, fun _ ↦ hr, fun _ ↦ x, fun _ ↦ true, by ext X; simp⟩
    · rw [show B = {false} by ext b; cases b <;> simp [hT, hF]]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ ↦ r, fun _ ↦ hr, fun _ ↦ x, fun _ ↦ false, by ext X; simp⟩
    · rw [show B = ∅ by ext b; cases b <;> simp [hT, hF], Set.preimage_empty]
      exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
  · rintro _ ⟨k, r, hr, x, b, rfl⟩
    rw [show {X : SkorokhodIcc T (S → Bool) | ∀ j, X (r j) (x j) = b j} =
        ⋂ j : Fin k, (fun X : SkorokhodIcc T (S → Bool) ↦ X (r j) (x j)) ⁻¹' {b j} by ext X; simp]
    exact @MeasurableSet.iInter _ _ (ℱ s) _ _ fun j ↦
      ((measurable_pi_apply (x j)).comp (measurable_eval_of_filtration hℱ (hr j)))
        (measurableSet_singleton (b j))

/-- Cylinder $\pi$-$\lambda$ set-integral uniqueness on `ℱ s`: if two integrable functions on
`SkorokhodIcc T (S → Bool)` have equal set integrals over every finite single-site cylinder set
up to time `s`, then their set integrals agree on every `ℱ s`-measurable set. -/
theorem setIntegral_eq_of_cylinder_eq {T : ℝ}
    {μ : Measure (SkorokhodIcc T (S → Bool))}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {s : Set.Icc (0 : ℝ) T} {f g : SkorokhodIcc T (S → Bool) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hcyl : ∀ (k : ℕ) (r : Fin k → Set.Icc (0 : ℝ) T), (∀ j, r j ≤ s) →
      ∀ (x : Fin k → S) (b : Fin k → Bool),
        ∫ X in {X | ∀ j, X (r j) (x j) = b j}, f X ∂μ =
          ∫ X in {X | ∀ j, X (r j) (x j) = b j}, g X ∂μ)
    {A : Set (SkorokhodIcc T (S → Bool))} (hA : MeasurableSet[ℱ s] A) :
    ∫ X in A, f X ∂μ = ∫ X in A, g X ∂μ := by
  have huniv : ∫ X, f X ∂μ = ∫ X, g X ∂μ := by
    simpa using hcyl 0 Fin.elim0 (fun j ↦ Fin.elim0 j) Fin.elim0 Fin.elim0
  exact MeasurableSpace.induction_on_inter (C := fun E _ ↦ ∫ X in E, f X ∂μ = ∫ X in E, g X ∂μ)
    (generateFrom_pastSiteCylinders_eq hℱ s) (isPiSystem_pastSiteCylinders s) (by simp)
    (by rintro _ ⟨k, r, hr, x, b, rfl⟩; exact hcyl k r hr x b)
    (fun E hE hEq ↦ by
      rw [setIntegral_compl (ℱ.le s E hE) hf, setIntegral_compl (ℱ.le s E hE) hg, huniv, hEq])
    (fun E hdisj hEm hEq ↦ by
      rw [integral_iUnion (fun n ↦ ℱ.le s _ (hEm n)) hdisj hf.integrableOn,
        integral_iUnion (fun n ↦ ℱ.le s _ (hEm n)) hdisj hg.integrableOn]
      exact tsum_congr hEq) A hA

/-- Adaptedness of time integrals of continuous observables along càdlàg configuration paths. -/
theorem stronglyMeasurable_integral_config_of_filtration [Countable S] {T : ℝ} (hT : 0 < T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {g : (S → Bool) → ℝ} (hg : Continuous g) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[ℱ t] (fun X : SkorokhodIcc T (S → Bool) ↦
      ∫ s in (0 : ℝ)..(t : ℝ), g (X (clampTimeIcc hT.le s))) := by
  have hsm : StronglyMeasurable[(ℱ t).prod inferInstance]
      (Function.uncurry fun (X : SkorokhodIcc T (S → Bool)) (s : ℝ) ↦
        g (X (clampTimeIcc hT.le (min (t : ℝ) s)))) :=
    (measurable_comp_clampTimeIcc_min_of_filtration hT hℱ hg t).stronglyMeasurable
  rw [show (fun X : SkorokhodIcc T (S → Bool) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), g (X (clampTimeIcc hT.le s))) =
      fun X ↦ ∫ s, g (X (clampTimeIcc hT.le (min (t : ℝ) s)))
        ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) by
    ext X; rw [intervalIntegral.integral_of_le t.2.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_right hs.2]]
  exact stronglyMeasurable_integral_prod_right' (ℱ t) hsm

/-! ### Part 2: Finite-Volume Markov Property and General Dynkin Martingales -/

/-- **Finite-volume Markov property**: conditional expectation of `g (X t)` given `ℱ s` under the
finite-volume exclusion law `exclusionGraphicalLaw hT b (truncRate c F)` equals
`truncExclusionSemigroup c F (t - s) g (X s)`. -/
theorem setIntegral_eval_exclusionGraphicalLaw_truncRate [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {g : (S → Bool) → ℝ} (hg : Continuous g)
    {A : Set (SkorokhodIcc T (S → Bool))} (hA : MeasurableSet[ℱ s] A) :
    ∫ X in A, g (X t) ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure =
      ∫ X in A, truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) g (X s)
        ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hg
  let cF := truncRate c F; let hcF := isSymmetricExclusionRate_truncRate hc F
  let ν := bernoulliHomMeasure S b; let μ := exclusionClockMeasure S
  let P := (exclusionGraphicalLaw hT b cF).toMeasure
  have hsg := continuous_truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) hg
  refine setIntegral_eq_of_cylinder_eq hℱ
    (integrable_eval_of_continuous hT hg t) (integrable_eval_of_continuous hT hsg s)
    (fun k r hr x val ↦ ?_) hA
  let C : Set (SkorokhodIcc T (S → Bool)) := {X | ∀ j : Fin k, X (r j) (x j) = val j}
  have hC_meas : MeasurableSet C := measurableSet_siteCylinder hT r x val
  have hpath := measurable_exclusionGraphicalPath (S := S) hT cF
  change ∫ X in C, g (X t) ∂P =
    ∫ X in C, truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) g (X s) ∂P
  rw [show P = (ν.prod μ).map (exclusionGraphicalPath cF) from
      exclusionGraphicalLaw_toMeasure hT b cF,
    setIntegral_map (f := fun X : SkorokhodIcc T (S → Bool) ↦ g (X t)) hC_meas
      (hg.measurable.comp (measurable_eval_config_Icc hT t)).aestronglyMeasurable
      hpath.aemeasurable,
    setIntegral_map (f := fun X : SkorokhodIcc T (S → Bool) ↦
        truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) g (X s)) hC_meas
      (hsg.measurable.comp (measurable_eval_config_Icc hT s)).aestronglyMeasurable
      hpath.aemeasurable,
    ← integral_indicator (hpath hC_meas), ← integral_indicator (hpath hC_meas)]
  have hL_int : Integrable ((exclusionGraphicalPath cF ⁻¹' C).indicator
      (fun p ↦ g (exclusionGraphicalPath cF p t))) (ν.prod μ) :=
    (integrable_of_abs_le ((hg.measurable.comp (measurable_eval_config_Icc hT t)).comp
      hpath).aestronglyMeasurable fun _ ↦ hM _).indicator (hpath hC_meas)
  have hR_int : Integrable ((exclusionGraphicalPath cF ⁻¹' C).indicator
      (fun p ↦ truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) g
        (exclusionGraphicalPath cF p s))) (ν.prod μ) :=
    (integrable_of_abs_le ((hsg.measurable.comp (measurable_eval_config_Icc hT s)).comp
      hpath).aestronglyMeasurable fun _ ↦ abs_truncExclusionSemigroup_le c F _ hM0 hM _).indicator
      (hpath hC_meas)
  rw [integral_prod _ hL_int, integral_prod _ hR_int]
  refine integral_congr_ae (ae_of_all _ fun η₀ ↦ ?_); dsimp only
  let s' : ℝ≥0 := ⟨(s : ℝ), s.2.1⟩; let h' : ℝ≥0 := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩
  have hsh_eq : (s' : ℝ) + (h' : ℝ) = (t : ℝ) := by
    change (s : ℝ) + ((t : ℝ) - (s : ℝ)) = (t : ℝ); ring
  let tr := exclusionTruncClock cF s'; let sh := exclusionShiftClock cF s'
  let D : Set (ExclusionClockSample S) :=
    {ω | ∀ j : Fin k, η₀ (stirBwd cF 0 (r j : ℝ) ω (x j)) = val j}
  have hD_meas : MeasurableSet D := by
    rw [show D = ⋂ j : Fin k, ⋃ (y : S) (_ : η₀ y = val j),
        {ω | stirBwd cF 0 (r j : ℝ) ω (x j) = y} by
      ext ω; simp only [D, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
      exact ⟨fun h j ↦ ⟨_, h j, rfl⟩, fun h j ↦ by rcases h j with ⟨y, hy, heq⟩; rwa [heq]⟩]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun y ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_stirBwd_eq cF 0 (r j : ℝ) (x j) y
  have hC_iff : ∀ {ω}, ω ∈ exclusionGoodClocks cF →
      ((η₀, ω) ∈ exclusionGraphicalPath cF ⁻¹' C ↔ tr ω ∈ D) := fun hω ↦ by
    simp only [Set.mem_preimage, C, D, Set.mem_ofPred_eq]
    exact forall_congr' fun j ↦ by
      rw [exclusionGraphicalPath_apply cF η₀ hω, stirBwd_truncClock hω s' (r j).2.1 (hr j)]
  let ψ (σ : F → F) : ExclusionClockSample S → ℝ :=
    D.indicator (fun ω₁ ↦ g (fun x ↦ η₀ (stirBwd cF 0 (s : ℝ) ω₁ (finMapExtend F σ x))))
  let indσ (σ : F → F) : ExclusionClockSample S → ℝ :=
    (stirBwdEvent c F ((t : ℝ) - (s : ℝ)) σ).indicator (fun _ ↦ (1 : ℝ))
  have hL_ae : ∀ᵐ ω ∂μ, (exclusionGraphicalPath cF ⁻¹' C).indicator
      (fun p ↦ g (exclusionGraphicalPath cF p t)) (η₀, ω) =
      ∑ σ : F → F, ψ σ (tr ω) * indσ σ (sh ω) := by
    filter_upwards [ae_mem_exclusionGoodClocks hcF, ae_stirBwd_add hcF s' h'] with ω hω hadd
    have hXt : exclusionGraphicalPath cF (η₀, ω) t =
        fun x ↦ η₀ (stirBwd cF 0 (s : ℝ) (tr ω) (stirBwd cF 0 ((t : ℝ) - (s : ℝ)) (sh ω) x)) := by
      ext x; rw [exclusionGraphicalPath_apply cF η₀ hω]
      have hx := hadd x; rw [hsh_eq] at hx; exact congrArg η₀ hx
    by_cases hmem : tr ω ∈ D
    · rw [Set.indicator_of_mem ((hC_iff hω).mpr hmem), hXt,
        congrFun (stirBwd_finSum_eq c F ((t : ℝ) - (s : ℝ)) g
          (fun y ↦ η₀ (stirBwd cF 0 (s : ℝ) (tr ω) y))) (sh ω)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show ψ σ (tr ω) = g (fun x ↦ η₀ (stirBwd cF 0 (s : ℝ) (tr ω) (finMapExtend F σ x))) by
        simp [ψ, hmem]]
      by_cases hσ : sh ω ∈ stirBwdEvent c F ((t : ℝ) - (s : ℝ)) σ <;> simp [indσ, hσ]
    · rw [Set.indicator_of_notMem (fun h ↦ hmem ((hC_iff hω).mp h))]
      exact (Finset.sum_eq_zero fun σ _ ↦ by simp [ψ, hmem]).symm
  have hR_ae : ∀ᵐ ω ∂μ, (exclusionGraphicalPath cF ⁻¹' C).indicator
      (fun p ↦ truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) g
        (exclusionGraphicalPath cF p s)) (η₀, ω) =
      ∑ σ : F → F, ψ σ (tr ω) * (μ.real (stirBwdEvent c F ((t : ℝ) - (s : ℝ)) σ)) := by
    filter_upwards [ae_mem_exclusionGoodClocks hcF] with ω hω
    have hXs : exclusionGraphicalPath cF (η₀, ω) s =
        fun x ↦ η₀ (stirBwd cF 0 (s : ℝ) (tr ω) x) := by
      ext x; rw [exclusionGraphicalPath_apply cF η₀ hω, stirBwd_truncClock hω s' s.2.1 le_rfl]
    by_cases hmem : tr ω ∈ D
    · rw [Set.indicator_of_mem ((hC_iff hω).mpr hmem), hXs,
        truncExclusionSemigroup_eq_finSum c F ((t : ℝ) - (s : ℝ)) g]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [ψ, hmem, mul_comm, μ]
    · rw [Set.indicator_of_notMem (fun h ↦ hmem ((hC_iff hω).mp h))]
      exact (Finset.sum_eq_zero fun σ _ ↦ by simp [ψ, hmem]).symm
  have hψ_meas : ∀ σ : F → F, Measurable (ψ σ) := fun σ ↦ by
    change Measurable (D.indicator _)
    rw [stirBwd_finSum_eq c F (s : ℝ) (fun η' ↦ g (fun x ↦ η' (finMapExtend F σ x))) η₀]
    exact (Finset.measurable_sum Finset.univ fun τ _ ↦
      measurable_const.indicator (measurableSet_stirBwdEvent c F (s : ℝ) τ)).indicator hD_meas
  have hψ_bdd : ∀ σ ω₁, |ψ σ ω₁| ≤ M := fun σ ω₁ ↦ by
    by_cases hmem : ω₁ ∈ D <;> simp [ψ, hmem, hM, hM0]
  have hind_meas : ∀ σ : F → F, Measurable (indσ σ) := fun σ ↦
    measurable_const.indicator (measurableSet_stirBwdEvent c F _ σ)
  have hψ_tr : ∀ σ, Measurable (fun ω ↦ ψ σ (tr ω)) :=
    fun σ ↦ (hψ_meas σ).comp (measurable_exclusionTruncClock cF s')
  have hind_sh : ∀ σ, Measurable (fun ω ↦ indσ σ (sh ω)) :=
    fun σ ↦ (hind_meas σ).comp (measurable_exclusionShiftClock cF s')
  rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae,
    integral_finsetSum Finset.univ (fun σ _ ↦ integrable_mul_of_abs_le (Cg := 1)
      (hψ_tr σ).aestronglyMeasurable (hind_sh σ).aestronglyMeasurable hM0
      (fun ω ↦ hψ_bdd σ (tr ω)) (fun ω ↦ by
        by_cases hσ : sh ω ∈ stirBwdEvent c F ((t : ℝ) - (s : ℝ)) σ <;> simp [indσ, hσ])),
    integral_finsetSum Finset.univ (fun σ _ ↦ (integrable_of_abs_le
      (hψ_tr σ).aestronglyMeasurable fun ω ↦ hψ_bdd σ (tr ω)).mul_const _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hind := ((indepFun_exclusionTruncClock_exclusionShiftClock cF s').comp
    (hψ_meas σ) (hind_meas σ)).integral_fun_mul_eq_mul_integral
    (hψ_tr σ).aestronglyMeasurable (hind_sh σ).aestronglyMeasurable
  change ∫ ω, (ψ σ ∘ tr) ω * (indσ σ ∘ sh) ω ∂μ = _
  rw [hind, integral_mul_const]
  congr 1; change ∫ ω, indσ σ (sh ω) ∂μ = _
  rw [show ∫ ω, indσ σ (sh ω) ∂μ = ∫ ω, indσ σ ω ∂(μ.map sh) from
      (integral_map (measurable_exclusionShiftClock cF s').aemeasurable
        (hind_meas σ).aestronglyMeasurable).symm,
    (measurePreserving_exclusionShiftClock cF s').map_eq,
    integral_indicator_const _ (measurableSet_stirBwdEvent c F _ σ), smul_eq_mul, mul_one]

/-- Finite-volume Dynkin martingale functional for a general observable `g : (S → Bool) → ℝ`. -/
def truncDynkinMartingale {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (F : Finset S)
    (g : (S → Bool) → ℝ) (t : Set.Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) : ℝ :=
  g (X t) - g (X ⟨0, le_rfl, hT⟩) -
    ∫ s in (0 : ℝ)..(t : ℝ), truncExclusionGen c F g (X (clampTimeIcc hT s))

/-- Definitional unfolding of `truncDynkinMartingale`. -/
theorem truncDynkinMartingale_def {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (F : Finset S)
    (g : (S → Bool) → ℝ) (t : Set.Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    truncDynkinMartingale hT c F g t X =
      g (X t) - g (X ⟨0, le_rfl, hT⟩) -
        ∫ s in (0 : ℝ)..(t : ℝ), truncExclusionGen c F g (X (clampTimeIcc hT s)) := by
  rw [truncDynkinMartingale]

/-- Finite-volume predictable quadratic variation functional for `g : (S → Bool) → ℝ`. -/
def truncQuadVar {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (F : Finset S)
    (g : (S → Bool) → ℝ) (t : Set.Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), truncExclusionCarreDuChamp c F g (X (clampTimeIcc hT s))

/-- Definitional unfolding of `truncQuadVar`. -/
theorem truncQuadVar_def {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (F : Finset S)
    (g : (S → Bool) → ℝ) (t : Set.Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    truncQuadVar hT c F g t X =
      ∫ s in (0 : ℝ)..(t : ℝ), truncExclusionCarreDuChamp c F g (X (clampTimeIcc hT s)) := by
  rw [truncQuadVar]

private lemma truncDynkinMartingale_sub [Countable S] {T : ℝ} (hT : 0 < T) (c : S → S → ℝ)
    (F : Finset S) {g : (S → Bool) → ℝ} (hg : Continuous g) {s t : Set.Icc (0 : ℝ) T}
    (hst : s ≤ t) (X : SkorokhodIcc T (S → Bool)) :
    truncDynkinMartingale hT.le c F g t X - truncDynkinMartingale hT.le c F g s X =
      g (X t) - g (X s) -
        ∫ r in Set.Ioc (s : ℝ) (t : ℝ), truncExclusionGen c F g (X (clampTimeIcc hT.le r)) := by
  have hLg := continuous_truncExclusionGen c F hg
  rw [truncDynkinMartingale_def, truncDynkinMartingale_def, ← intervalIntegral.integral_of_le hst]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_clampTimeIcc hT hLg X 0 (s : ℝ))
    (intervalIntegrable_comp_clampTimeIcc hT hLg X (s : ℝ) (t : ℝ))
  linarith

private lemma abs_truncDynkinMartingale_le {T : ℝ} (hT : 0 < T)
    (c : S → S → ℝ) (F : Finset S) {g : (S → Bool) → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t X, |truncDynkinMartingale hT.le c F g t X| ≤ B := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hg
  obtain ⟨K, hK0, hK⟩ := exists_abs_le_of_continuous (continuous_truncExclusionGen c F hg)
  refine ⟨2 * M + K * T, by positivity, fun t X ↦ ?_⟩
  rw [truncDynkinMartingale_def, intervalIntegral.integral_of_le t.2.1]
  have h1 : |g (X t) - g (X ⟨0, le_rfl, hT.le⟩)| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hM (X t), hM (X ⟨0, le_rfl, hT.le⟩)])
  have hb : |∫ s in Set.Ioc (0 : ℝ) (t : ℝ), truncExclusionGen c F g (X (clampTimeIcc hT.le s))| ≤
      K * T := (abs_integral_Ioc_le t.2.1 fun _ ↦ hK _).trans
    (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hK0)
  exact (abs_sub _ _).trans (add_le_add h1 hb)

private lemma abs_truncQuadVar_le {T : ℝ} (hT : 0 < T)
    (c : S → S → ℝ) (F : Finset S) {g : (S → Bool) → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t X, |truncQuadVar hT.le c F g t X| ≤ B := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous (continuous_truncExclusionCarreDuChamp c F hg)
  refine ⟨M * T, mul_nonneg hM0 hT.le, fun t X ↦ ?_⟩
  rw [truncQuadVar_def, intervalIntegral.integral_of_le t.2.1]
  exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hM _).trans
    (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hM0)

/-- **Finite-volume general Dynkin martingale**: for every continuous observable `g`,
`truncDynkinMartingale hT.le c F g` is an `ℱ`-martingale under
`exclusionGraphicalLaw hT b (truncRate c F)`. -/
theorem martingale_truncDynkinMartingale [Countable S] {T : ℝ} (hT : 0 < T) (b : unitInterval)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {g : (S → Bool) → ℝ} (hg : Continuous g) :
    Martingale (truncDynkinMartingale hT.le c F g) ℱ
      (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  let P := (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure
  have hLg := continuous_truncExclusionGen c F hg
  have hadapt : StronglyAdapted ℱ (truncDynkinMartingale hT.le c F g) := fun t ↦ by
    rw [funext (truncDynkinMartingale_def hT.le c F g t)]
    exact ((hg.measurable.comp (measurable_eval_of_filtration hℱ le_rfl)).stronglyMeasurable.sub
      (hg.measurable.comp (measurable_eval_of_filtration hℱ
        (show (⟨0, le_rfl, hT.le⟩ : Set.Icc (0 : ℝ) T) ≤ t from t.2.1))).stronglyMeasurable).sub
      (stronglyMeasurable_integral_config_of_filtration hT hℱ hLg t)
  obtain ⟨BM, _, hBM⟩ := abs_truncDynkinMartingale_le hT c F hg
  have hint : ∀ t, Integrable (truncDynkinMartingale hT.le c F g t) P := fun t ↦
    integrable_of_abs_le ((hadapt t).mono (ℱ.le t)).aestronglyMeasurable (hBM t)
  refine martingale_of_setIntegral_eq' hadapt hint fun s t hst A hA ↦ ?_
  obtain ⟨ML, hML0, hML⟩ := exists_abs_le_of_continuous hLg
  suffices hzero : ∫ X in A,
      (truncDynkinMartingale hT.le c F g t X - truncDynkinMartingale hT.le c F g s X) ∂P = 0 by
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at hzero; linarith
  simp_rw [truncDynkinMartingale_sub hT c F hg hst]
  have hgt_int := integrable_eval_of_continuous (μ := P.restrict A) hT hg t
  have hgs_int := integrable_eval_of_continuous (μ := P.restrict A) hT hg s
  have hgt_sub : Integrable (fun X ↦ g (X t) - g (X s)) (P.restrict A) := hgt_int.sub hgs_int
  have hfub2_int : Integrable (Function.uncurry fun (X : SkorokhodIcc T (S → Bool)) (r : ℝ) ↦
        truncExclusionSemigroup c F (r - (s : ℝ)) (truncExclusionGen c F g) (X s))
      ((P.restrict A).prod (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)))) := by
    have hmeas_max : Measurable (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦
        truncExclusionSemigroup c F (max 0 (p.2 - (s : ℝ))) (truncExclusionGen c F g) (p.1 s)) :=
      (measurable_truncExclusionSemigroup_prod hc F hLg).comp
        (((measurable_eval_config_Icc hT s).comp measurable_fst).prodMk
          (measurable_snd.sub measurable_const))
    exact integrable_of_abs_le (hmeas_max.aestronglyMeasurable.congr <| by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with p hp; rw [max_eq_right (sub_nonneg.mpr hp.1.le)]; rfl)
      fun _ ↦ abs_truncExclusionSemigroup_le c F _ hML0 hML _
  have hcongr : ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ X in A,
      truncExclusionGen c F g (X (clampTimeIcc hT.le r)) ∂P =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ X in A,
        truncExclusionSemigroup c F (r - (s : ℝ)) (truncExclusionGen c F g) (X s) ∂P :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      have hr_mem : r ∈ Set.Icc (0 : ℝ) T := ⟨s.2.1.trans hr.1.le, hr.2.trans t.2.2⟩
      rw [clampTimeIcc_of_mem hT.le hr_mem]
      exact setIntegral_eval_exclusionGraphicalLaw_truncRate hT b hc F hℱ hr.1.le hLg hA
  rw [integral_sub hgt_sub (integrable_Ioc_clamp (μ := P.restrict A) hT hLg hst),
    integral_sub hgt_int hgs_int,
    integral_integral_swap (integrable_of_abs_le
      (measurable_comp_clampTimeIcc hT hLg).aestronglyMeasurable fun _ ↦ hML _),
    hcongr, ← integral_integral_swap hfub2_int]
  simp_rw [show ∀ X : SkorokhodIcc T (S → Bool),
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        truncExclusionSemigroup c F (r - (s : ℝ)) (truncExclusionGen c F g) (X s) =
      truncExclusionSemigroup c F ((t : ℝ) - (s : ℝ)) g (X s) - g (X s) from fun X ↦ by
    rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_comp_sub_right
        (fun u ↦ truncExclusionSemigroup c F u (truncExclusionGen c F g) (X s)) (s : ℝ),
      sub_self, ← truncExclusionSemigroup_sub_eq_integral hc F le_rfl (sub_nonneg.mpr hst) g (X s),
      truncExclusionSemigroup_zero]]
  rw [integral_sub (integrable_eval_of_continuous (μ := P.restrict A) hT
        (continuous_truncExclusionSemigroup c F _ hg) s) hgs_int,
    setIntegral_eval_exclusionGraphicalLaw_truncRate hT b hc F hℱ hst hg hA]; ring

private lemma integral_mul_sub_eq_zero_of_martingale {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [Preorder ι] {ℱ : Filtration ι mΩ} {M : ι → Ω → ℝ}
    (hM : Martingale M ℱ μ) {s t : ι} (hst : s ≤ t) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[ℱ s] φ) {Bφ BM : ℝ} (hBφ0 : 0 ≤ Bφ)
    (hBφ : ∀ ω, |φ ω| ≤ Bφ) (hBM : ∀ r ω, |M r ω| ≤ BM) :
    ∫ ω, φ ω * (M t ω - M s ω) ∂μ = 0 := by
  have hφt := integrable_mul_of_abs_le (μ := μ) (hφ.mono (ℱ.le s)).aestronglyMeasurable
    ((hM.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable hBφ0 hBφ (hBM t)
  have hφs := integrable_mul_of_abs_le (μ := μ) (hφ.mono (ℱ.le s)).aestronglyMeasurable
    ((hM.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable hBφ0 hBφ (hBM s)
  have heq : ∫ ω, φ ω * M t ω ∂μ = ∫ ω, φ ω * M s ω ∂μ := by
    change ∫ ω, (φ * M t) ω ∂μ = ∫ ω, φ ω * M s ω ∂μ
    rw [← integral_condExp (ℱ.le s) (f := φ * M t)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ hφt (hM.integrable t),
      hM.condExp_ae_eq hst] with ω h1 h2
    simpa [Pi.mul_apply, h2] using h1
  simp_rw [mul_sub]; rw [integral_sub hφt hφs, heq, sub_self]

private lemma two_mul_iterated_integral_Ioc_eq_sq {a b : ℝ}
    {h : ℝ → ℝ} (hh : Measurable h) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ r, |h r| ≤ M) :
    2 * ∫ r in Set.Ioc a b, ∫ u in Set.Ioc r b, h r * h u =
      (∫ r in Set.Ioc a b, h r) ^ 2 := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc a b)
  let U : Set (ℝ × ℝ) := {p | p.1 < p.2}; let L : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hL : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hpi : Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.2) (μI.prod μI) :=
    integrable_mul_of_abs_le (hh.comp measurable_fst).aestronglyMeasurable
      (hh.comp measurable_snd).aestronglyMeasurable hM0 (fun p ↦ hM p.1) (fun p ↦ hM p.2)
  have hdiag : (μI.prod μI) (Set.diagonal ℝ) = 0 := by
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      isClosed_diagonal.measurableSet)).mpr <| ae_of_all _ fun x ↦ by
      change μI (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0
      rw [show Prod.mk x ⁻¹' Set.diagonal ℝ = {x} by ext y; simp [Set.diagonal, eq_comm],
        Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hsplit : ∫ p, h p.1 * h p.2 ∂(μI.prod μI) =
      (∫ p in U, h p.1 * h p.2 ∂(μI.prod μI)) + ∫ p in L, h p.1 * h p.2 ∂(μI.prod μI) := by
    have hae : (fun p : ℝ × ℝ ↦ h p.1 * h p.2) =ᵐ[μI.prod μI]
        (U ∪ L).indicator (fun p : ℝ × ℝ ↦ h p.1 * h p.2) := by
      have hcompl : (U ∪ L)ᶜ = Set.diagonal ℝ := by
        ext ⟨x, y⟩; simp only [Set.mem_compl_iff, Set.mem_union, U, L, Set.mem_ofPred_eq,
          Set.mem_diagonal_iff, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun p hp ↦ by
        rw [← hcompl]; exact fun hm ↦
          hp (Set.indicator_of_mem hm (fun q : ℝ × ℝ ↦ h q.1 * h q.2)).symm) hdiag
    rw [integral_congr_ae hae, integral_indicator (hU.union hL),
      setIntegral_union (Set.disjoint_left.mpr fun p (h1 : p.1 < p.2) (h2 : p.2 < p.1) ↦
        lt_asymm h1 h2) hL hpi.integrableOn hpi.integrableOn]
  have hsymm : ∫ p in L, h p.1 * h p.2 ∂(μI.prod μI) = ∫ p in U, h p.1 * h p.2 ∂(μI.prod μI) := by
    rw [← integral_indicator hU, ← integral_indicator hL,
      ← (Measure.measurePreserving_swap (μ := μI) (ν := μI)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ by
      by_cases hxy : x < y <;> simp [U, L, hxy, mul_comm])
  have hU_eq : ∫ p in U, h p.1 * h p.2 ∂(μI.prod μI) =
      ∫ r in Set.Ioc a b, ∫ u in Set.Ioc r b, h r * h u := by
    rw [← integral_indicator hU, integral_prod _ (hpi.indicator hU)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    simp_rw [show ∀ u, U.indicator (fun p : ℝ × ℝ ↦ h p.1 * h p.2) (r, u) =
      (Set.Ioi r).indicator (fun u ↦ h r * h u) u from fun u ↦ by
        by_cases hru : r < u <;> simp [U, hru]]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Set.Ioi r ∩ Set.Ioc a b = Set.Ioc r b by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.le.trans_lt h1, h2⟩⟩]
  rw [sq, ← integral_prod_mul, hsplit, hsymm, hU_eq]; ring

/-- **Finite-volume predictable quadratic variation martingale**: for every continuous observable
`g`, `(truncDynkinMartingale hT.le c F g)^2 - truncQuadVar hT.le c F g` is an `ℱ`-martingale under
`exclusionGraphicalLaw hT b (truncRate c F)`. -/
theorem martingale_truncDynkinMartingale_sq_sub_truncQuadVar [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {g : (S → Bool) → ℝ} (hg : Continuous g) :
    Martingale (fun t X ↦ (truncDynkinMartingale hT.le c F g t X) ^ 2 -
      truncQuadVar hT.le c F g t X) ℱ
      (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  let P := (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure
  let M := truncDynkinMartingale hT.le c F g; let Q := truncQuadVar hT.le c F g
  let Z (r : ℝ) (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    truncExclusionGen c F g (X (clampTimeIcc hT.le r))
  have hg2 : Continuous (fun η ↦ (g η) ^ 2) := hg.pow 2
  have hM := martingale_truncDynkinMartingale hT b hc F hℱ hg
  have hM_sq := martingale_truncDynkinMartingale hT b hc F hℱ hg2
  have hLg := continuous_truncExclusionGen c F hg
  have hL2 := continuous_truncExclusionGen c F hg2
  have hΓg := continuous_truncExclusionCarreDuChamp c F hg
  obtain ⟨Mg, hMg0, hMg⟩ := exists_abs_le_of_continuous hg
  obtain ⟨ML, hML0, hML⟩ := exists_abs_le_of_continuous hLg
  obtain ⟨BM, hBM0, hBM⟩ := abs_truncDynkinMartingale_le hT c F hg
  obtain ⟨BQ, _, hBQ⟩ := abs_truncQuadVar_le hT c F hg
  have hadapt : StronglyAdapted ℱ (fun t X ↦ (M t X) ^ 2 - Q t X) := fun t ↦ by
    refine ((hM.stronglyAdapted t).pow 2).sub ?_
    change StronglyMeasurable[ℱ t] (truncQuadVar hT.le c F g t)
    rw [funext (truncQuadVar_def hT.le c F g t)]
    exact stronglyMeasurable_integral_config_of_filtration hT hℱ hΓg t
  have hint : ∀ t, Integrable (fun X ↦ (M t X) ^ 2 - Q t X) P := fun t ↦
    integrable_of_abs_le ((hadapt t).mono (ℱ.le t)).aestronglyMeasurable fun X ↦
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBM t X) 2) (hBQ t X))
  refine martingale_of_setIntegral_eq' hadapt hint fun s t hst A hA ↦ ?_
  have hM2_int : ∀ r, Integrable (fun X ↦ (M r X) ^ 2) (P.restrict A) := fun r ↦
    integrable_of_abs_le (((hM.stronglyAdapted r).pow 2).mono (ℱ.le r)).aestronglyMeasurable
      fun X ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBM r X) 2
  have hQ_int : ∀ r, Integrable (Q r) (P.restrict A) := fun r ↦
    integrable_of_abs_le ((stronglyMeasurable_integral_config_of_filtration hT hℱ hΓg r).mono
      (ℱ.le r)).aestronglyMeasurable fun X ↦ by simpa [Q, truncQuadVar_def] using hBQ r X
  suffices hdiff : ∫ X in A, ((M t X) ^ 2 - (M s X) ^ 2) ∂P = ∫ X in A, (Q t X - Q s X) ∂P by
    rw [integral_sub (hM2_int s) (hQ_int s), integral_sub (hM2_int t) (hQ_int t)]
    rw [integral_sub (hM2_int t) (hM2_int s), integral_sub (hQ_int t) (hQ_int s)] at hdiff; linarith
  have horth_ind : ∀ {r : Set.Icc (0 : ℝ) T} (_ : s ≤ r) (_ : r ≤ t)
      {φ : SkorokhodIcc T (S → Bool) → ℝ} (_ : StronglyMeasurable[ℱ r] φ)
      {Bφ : ℝ} (_ : 0 ≤ Bφ) (_ : ∀ X, |φ X| ≤ Bφ),
      ∫ X in A, φ X * (M t X - M r X) ∂P = 0 := fun {r} hsr hrt {φ} hφ {Bφ} hBφ0 hBφ ↦ by
    have hAr := ℱ.mono hsr A hA
    rw [← integral_indicator (ℱ.le r A hAr), show A.indicator (fun X ↦ φ X * (M t X - M r X)) =
        fun X ↦ A.indicator φ X * (M t X - M r X) by ext X; by_cases hX : X ∈ A <;> simp [hX]]
    exact integral_mul_sub_eq_zero_of_martingale hM hrt (hφ.indicator hAr) hBφ0
      (fun X ↦ by by_cases hX : X ∈ A <;> simp [hX, hBφ, hBφ0]) hBM
  let I (X : SkorokhodIcc T (S → Bool)) : ℝ := ∫ r in Set.Ioc (s : ℝ) (t : ℝ), Z r X
  have hI_meas : Measurable I :=
    (measurable_comp_clampTimeIcc hT hLg).stronglyMeasurable.integral_prod_right.measurable
  have hI_bdd : ∀ X, |I X| ≤ ML * ((t : ℝ) - (s : ℝ)) :=
    fun X ↦ abs_integral_Ioc_le hst fun _ ↦ hML _
  have hMsub_sm := ((hM.stronglyAdapted t).mono (ℱ.le t)).sub ((hM.stronglyAdapted s).mono (ℱ.le s))
  have hMsub_bd : ∀ X, |M t X - M s X| ≤ 2 * BM :=
    fun X ↦ (abs_sub _ _).trans (by linarith [hBM t X, hBM s X])
  have hstep1 : ∫ X in A, ((M t X) ^ 2 - (M s X) ^ 2) ∂P = ∫ X in A, (M t X - M s X) ^ 2 ∂P := by
    simp_rw [show ∀ X, (M t X) ^ 2 - (M s X) ^ 2 =
        (M t X - M s X) ^ 2 + 2 * (M s X * (M t X - M s X)) from fun _ ↦ by ring]
    have ha : Integrable (fun X ↦ (M t X - M s X) ^ 2) (P.restrict A) := integrable_of_abs_le
      (hMsub_sm.pow 2).aestronglyMeasurable fun X ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMsub_bd X) 2
    have hb : Integrable (fun X ↦ 2 * (M s X * (M t X - M s X))) (P.restrict A) :=
      (integrable_mul_of_abs_le ((hM.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
        hMsub_sm.aestronglyMeasurable hBM0 (hBM s) hMsub_bd).const_mul 2
    rw [integral_add ha hb, integral_const_mul,
      horth_ind le_rfl hst (hM.stronglyAdapted s) hBM0 (hBM s), mul_zero, add_zero]
  have hint_t1 : Integrable (fun X ↦ (g (X t)) ^ 2 - (g (X s)) ^ 2) (P.restrict A) :=
    (integrable_eval_of_continuous hT hg2 t).sub (integrable_eval_of_continuous hT hg2 s)
  have hint_a := integrable_Ioc_clamp (μ := P.restrict A) hT hL2 hst
  have hterm1 : ∫ X in A, ((g (X t)) ^ 2 - (g (X s)) ^ 2) ∂P =
      ∫ X in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        truncExclusionGen c F (fun η ↦ (g η) ^ 2) (X (clampTimeIcc hT.le r))) ∂P := by
    have hzero : ∫ X in A, (truncDynkinMartingale hT.le c F (fun η ↦ (g η) ^ 2) t X -
        truncDynkinMartingale hT.le c F (fun η ↦ (g η) ^ 2) s X) ∂P = 0 := by
      rw [integral_sub (hM_sq.integrable t).integrableOn (hM_sq.integrable s).integrableOn,
        hM_sq.setIntegral_eq hst hA, sub_self]
    simp_rw [truncDynkinMartingale_sub hT c F hg2 hst] at hzero
    rw [integral_sub hint_t1 hint_a] at hzero; linarith
  have hterm3 : ∫ X in A, g (X t) * I X ∂P =
      (∫ X in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), g (X (clampTimeIcc hT.le r)) * Z r X) ∂P) +
      (1 / 2 : ℝ) * ∫ X in A, (I X) ^ 2 ∂P := by
    have hfub_gtI : ∫ X in A, g (X t) * I X ∂P =
        ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ X in A, g (X t) * Z r X ∂P := by
      rw [show (fun X ↦ g (X t) * I X) = fun X ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), g (X t) * Z r X
        from funext fun X ↦ (integral_const_mul (g (X t)) _).symm]
      exact integral_integral_swap (integrable_mul_of_abs_le
        ((hg.measurable.comp (measurable_eval_config_Icc hT t)).comp
          measurable_fst).aestronglyMeasurable
        (measurable_comp_clampTimeIcc hT hLg).aestronglyMeasurable hMg0 (fun _ ↦ hMg _)
        (fun _ ↦ hML _))
    have hmart_r : ∀ r ∈ Set.Ioc (s : ℝ) (t : ℝ),
        ∫ X in A, g (X t) * Z r X ∂P =
          (∫ X in A, g (X (clampTimeIcc hT.le r)) * Z r X ∂P) +
          ∫ X in A, Z r X * (∫ u in Set.Ioc r (t : ℝ), Z u X) ∂P := fun r hr ↦ by
      have hr_mem : r ∈ Set.Icc (0 : ℝ) T := ⟨s.2.1.trans hr.1.le, hr.2.trans t.2.2⟩
      have hcl : clampTimeIcc hT.le r = ⟨r, hr_mem⟩ := clampTimeIcc_of_mem hT.le hr_mem
      let r' : Set.Icc (0 : ℝ) T := ⟨r, hr_mem⟩
      have horth_r : ∫ X in A, Z r X * (M t X - M r' X) ∂P = 0 := horth_ind hr.1.le hr.2 (by
        rw [show Z r = fun X ↦ truncExclusionGen c F g (X r') by ext X; simp [Z, hcl, r']]
        exact (hLg.measurable.comp (measurable_eval_of_filtration hℱ le_rfl)).stronglyMeasurable)
        hML0 fun _ ↦ hML _
      have hsub_r : ∀ X, Z r X * (M t X - M r' X) =
          g (X t) * Z r X - g (X (clampTimeIcc hT.le r)) * Z r X -
            Z r X * (∫ u in Set.Ioc r (t : ℝ), Z u X) := fun X ↦ by
        have hMr := truncDynkinMartingale_sub hT c F hg (s := r') (t := t) hr.2 X
        change M t X - M r' X = _ at hMr; rw [hMr, hcl]; ring
      simp_rw [hsub_r] at horth_r
      have h1 : Integrable (fun X ↦ g (X t) * Z r X) (P.restrict A) := integrable_mul_of_abs_le
        (hg.measurable.comp (measurable_eval_config_Icc hT t)).aestronglyMeasurable
        (hLg.measurable.comp (measurable_eval_config_Icc hT _)).aestronglyMeasurable
        hMg0 (fun _ ↦ hMg _) (fun _ ↦ hML _)
      have h2 : Integrable (fun X ↦ g (X (clampTimeIcc hT.le r)) * Z r X) (P.restrict A) :=
        integrable_eval_of_continuous (μ := P.restrict A) hT (hg.mul hLg) (clampTimeIcc hT.le r)
      have h3 : Integrable (fun X ↦ Z r X * (∫ u in Set.Ioc r (t : ℝ), Z u X)) (P.restrict A) :=
        integrable_mul_of_abs_le
          (hLg.measurable.comp (measurable_eval_config_Icc hT _)).aestronglyMeasurable
          (integrable_Ioc_clamp (μ := P.restrict A) hT hLg hr.2).aestronglyMeasurable
          hML0 (fun _ ↦ hML _) (fun _ ↦ abs_integral_Ioc_le hr.2 fun _ ↦ hML _)
      have h12 : Integrable (fun X ↦ g (X t) * Z r X - g (X (clampTimeIcc hT.le r)) * Z r X)
          (P.restrict A) := h1.sub h2
      rw [integral_sub h12 h3, integral_sub h1 h2] at horth_r; linarith
    have hprod_gZ : Integrable (Function.uncurry fun (X : SkorokhodIcc T (S → Bool)) (r : ℝ) ↦
        g (X (clampTimeIcc hT.le r)) * Z r X)
        ((P.restrict A).prod (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)))) :=
      integrable_mul_of_abs_le (measurable_comp_clampTimeIcc hT hg).aestronglyMeasurable
        (measurable_comp_clampTimeIcc hT hLg).aestronglyMeasurable hMg0 (fun _ ↦ hMg _)
        (fun _ ↦ hML _)
    have hprod_ZZ : Integrable (Function.uncurry fun (X : SkorokhodIcc T (S → Bool)) (r : ℝ) ↦
        Z r X * ∫ u in Set.Ioc r (t : ℝ), Z u X)
        ((P.restrict A).prod (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)))) := by
      let μP := (P.restrict A).prod (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)))
      have hsm_ind : StronglyMeasurable
          (Function.uncurry fun (p : SkorokhodIcc T (S → Bool) × ℝ) (u : ℝ) ↦
            {q : (SkorokhodIcc T (S → Bool) × ℝ) × ℝ | q.1.2 < q.2}.indicator
              (fun q ↦ Z q.2 q.1.1) (p, u)) :=
        (((measurable_comp_clampTimeIcc hT hLg).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
          (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)).stronglyMeasurable
      have hmeas_ind : Measurable (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦
          ∫ u in Set.Ioc (s : ℝ) (t : ℝ),
            {q : (SkorokhodIcc T (S → Bool) × ℝ) × ℝ | q.1.2 < q.2}.indicator
              (fun q ↦ Z q.2 q.1.1) (p, u)) :=
        (hsm_ind.integral_prod_right (ν := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)))).measurable
      have hae_mem : ∀ᵐ p ∂μP, p.2 ∈ Set.Ioc (s : ℝ) (t : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      have hae_eq : (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦
            Z p.2 p.1 * ∫ u in Set.Ioc (s : ℝ) (t : ℝ),
              {q : (SkorokhodIcc T (S → Bool) × ℝ) × ℝ | q.1.2 < q.2}.indicator
                (fun q ↦ Z q.2 q.1.1) (p, u)) =ᵐ[μP]
          Function.uncurry fun (X : SkorokhodIcc T (S → Bool)) (r : ℝ) ↦
            Z r X * ∫ u in Set.Ioc r (t : ℝ), Z u X := by
        filter_upwards [hae_mem] with ⟨X, r⟩ hr; dsimp [Function.uncurry]; congr 1
        simp_rw [show ∀ u, {q : (SkorokhodIcc T (S → Bool) × ℝ) × ℝ | q.1.2 < q.2}.indicator
          (fun q ↦ Z q.2 q.1.1) ((X, r), u) = (Set.Ioi r).indicator (fun u ↦ Z u X) u from
          fun u ↦ by by_cases hru : r < u <;> simp [hru]]
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          show Set.Ioi r ∩ Set.Ioc (s : ℝ) (t : ℝ) = Set.Ioc r (t : ℝ) by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
            exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.le.trans_lt h1, h2⟩⟩]
      refine Integrable.of_bound
        (((measurable_comp_clampTimeIcc hT hLg).mul hmeas_ind).aestronglyMeasurable.congr hae_eq)
        (ML * (ML * ((t : ℝ) - (s : ℝ)))) ?_
      filter_upwards [hae_mem] with ⟨X, r⟩ hr; dsimp [Function.uncurry]; rw [abs_mul]
      exact mul_le_mul (hML _) ((abs_integral_Ioc_le hr.2 fun _ ↦ hML _).trans
        (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hML0)) (abs_nonneg _) hML0
    have h1_int : Integrable (fun r : ℝ ↦ ∫ X in A, g (X (clampTimeIcc hT.le r)) * Z r X ∂P)
        (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) := hprod_gZ.integral_prod_right
    have h2_int : Integrable (fun r : ℝ ↦ ∫ X in A, Z r X * (∫ u in Set.Ioc r (t : ℝ), Z u X) ∂P)
        (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) := hprod_ZZ.integral_prod_right
    rw [hfub_gtI, setIntegral_congr_fun measurableSet_Ioc hmart_r, integral_add h1_int h2_int,
      ← integral_integral_swap hprod_gZ, ← integral_integral_swap hprod_ZZ]
    congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    have hsym := two_mul_iterated_integral_Ioc_eq_sq (a := (s : ℝ)) (b := (t : ℝ))
      (h := fun r ↦ Z r X)
      ((measurable_comp_clampTimeIcc hT hLg).comp (measurable_const.prodMk measurable_id)) hML0
      (fun _ ↦ hML _)
    simp_rw [show ∀ r, Z r X * ∫ u in Set.Ioc r (t : ℝ), Z u X =
      ∫ u in Set.Ioc r (t : ℝ), Z r X * Z u X from fun r ↦ (integral_const_mul _ _).symm]
    linarith [hsym]
  rw [hstep1]
  simp_rw [show ∀ X, (M t X - M s X) ^ 2 = ((g (X t)) ^ 2 - (g (X s)) ^ 2) -
      2 * (g (X s) * (M t X - M s X)) - 2 * (g (X t) * I X) + (I X) ^ 2 from fun X ↦ by
    have hMs := truncDynkinMartingale_sub hT c F hg hst X
    change M t X - M s X = g (X t) - g (X s) - I X at hMs; rw [hMs]; ring]
  have hint_t2 : Integrable (fun X ↦ 2 * (g (X s) * (M t X - M s X))) (P.restrict A) :=
    (integrable_mul_of_abs_le
      (hg.measurable.comp (measurable_eval_config_Icc hT s)).aestronglyMeasurable
      hMsub_sm.aestronglyMeasurable hMg0 (fun _ ↦ hMg _) hMsub_bd).const_mul 2
  have hint_t3 : Integrable (fun X ↦ 2 * (g (X t) * I X)) (P.restrict A) :=
    (integrable_mul_of_abs_le
      (hg.measurable.comp (measurable_eval_config_Icc hT t)).aestronglyMeasurable
      hI_meas.aestronglyMeasurable hMg0 (fun _ ↦ hMg _) hI_bdd).const_mul 2
  have hint_t4 : Integrable (fun X ↦ (I X) ^ 2) (P.restrict A) :=
    integrable_of_abs_le (hI_meas.pow_const 2).aestronglyMeasurable fun X ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hI_bdd X) 2
  have horth_gs : ∫ X in A, g (X s) * (M t X - M s X) ∂P = 0 := horth_ind le_rfl hst
    (hg.measurable.comp (measurable_eval_of_filtration hℱ le_rfl)).stronglyMeasurable hMg0
    fun X ↦ hMg (X s)
  have hint_12 : Integrable (fun X ↦ ((g (X t)) ^ 2 - (g (X s)) ^ 2) -
      2 * (g (X s) * (M t X - M s X))) (P.restrict A) := hint_t1.sub hint_t2
  have hint_123 : Integrable (fun X ↦ ((g (X t)) ^ 2 - (g (X s)) ^ 2) -
      2 * (g (X s) * (M t X - M s X)) - 2 * (g (X t) * I X)) (P.restrict A) := hint_12.sub hint_t3
  rw [integral_add hint_123 hint_t4, integral_sub hint_12 hint_t3, integral_sub hint_t1 hint_t2,
    integral_const_mul, horth_gs, mul_zero, sub_zero, integral_const_mul, hterm1, hterm3]
  have hint_b : Integrable (fun X ↦
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), g (X (clampTimeIcc hT.le r)) * Z r X) (P.restrict A) :=
    integrable_Ioc_clamp (μ := P.restrict A) hT (hg.mul hLg) hst
  have hQdiff : ∀ X, Q t X - Q s X =
      (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        truncExclusionGen c F (fun η ↦ (g η) ^ 2) (X (clampTimeIcc hT.le r))) -
      2 * (∫ r in Set.Ioc (s : ℝ) (t : ℝ), g (X (clampTimeIcc hT.le r)) * Z r X) := fun X ↦ by
    simp only [Q, truncQuadVar_def]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_clampTimeIcc hT hΓg X 0 (s : ℝ))
      (intervalIntegrable_comp_clampTimeIcc hT hΓg X (s : ℝ) (t : ℝ))
    have h2gZ : Integrable (fun r ↦ 2 * (g (X (clampTimeIcc hT.le r)) * Z r X))
        (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) :=
      ((intervalIntegrable_comp_clampTimeIcc hT (hg.mul hLg) X (s : ℝ) (t : ℝ)).1).const_mul 2
    rw [show (∫ r in (0 : ℝ)..(t : ℝ),
          truncExclusionCarreDuChamp c F g (X (clampTimeIcc hT.le r))) -
        ∫ r in (0 : ℝ)..(s : ℝ),
          truncExclusionCarreDuChamp c F g (X (clampTimeIcc hT.le r)) =
        ∫ r in Set.Ioc (s : ℝ) (t : ℝ),
          truncExclusionCarreDuChamp c F g (X (clampTimeIcc hT.le r)) by
      rw [← intervalIntegral.integral_of_le hst]; linarith,
      setIntegral_congr_fun measurableSet_Ioc
        (g := fun r ↦ truncExclusionGen c F (fun η ↦ (g η) ^ 2) (X (clampTimeIcc hT.le r)) -
          2 * (g (X (clampTimeIcc hT.le r)) * Z r X))
        fun r _ ↦ by rw [truncExclusionCarreDuChamp_eq_gen_sq_sub]; dsimp [Z]; ring,
      integral_sub (intervalIntegrable_comp_clampTimeIcc hT hL2 X (s : ℝ) (t : ℝ)).1 h2gZ,
      integral_const_mul]
  simp_rw [hQdiff]
  rw [integral_sub hint_a (hint_b.const_mul 2), integral_const_mul]; ring

private lemma exclusionDynkinMartingale_truncRate_eq {T : ℝ} (hT : 0 ≤ T) {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    exclusionDynkinMartingale hT (truncRate c F) b w =
      truncDynkinMartingale hT c F (exclusionField b w) := by
  ext t X; rw [exclusionDynkinMartingale_def, truncDynkinMartingale_def]
  simp_rw [truncExclusionGen_exclusionField hc F b hw]

private lemma exclusionQuadVar_truncRate_eq {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ) (F : Finset S)
    (b : ℝ) {w : S → ℝ} (hw : Summable w) :
    exclusionQuadVar hT (truncRate c F) w = truncQuadVar hT c F (exclusionField b w) := by
  ext t X; rw [exclusionQuadVar_def, truncQuadVar_def]
  simp_rw [truncExclusionCarreDuChamp_exclusionField c F b hw]

/-- **Finite-volume linear-field Dynkin martingale**: specialization of
`martingale_truncDynkinMartingale` to `exclusionField (b : ℝ) w`. -/
theorem martingale_exclusionDynkinMartingale_truncRate [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {w : S → ℝ} (hw : Summable w) :
    Martingale (exclusionDynkinMartingale hT.le (truncRate c F) (b : ℝ) w) ℱ
      (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  rw [exclusionDynkinMartingale_truncRate_eq hT.le hc F (b : ℝ) hw]
  exact martingale_truncDynkinMartingale hT b hc F hℱ (continuous_exclusionField hw)

/-- **Finite-volume linear-field quadratic-variation martingale**: specialization of
`martingale_truncDynkinMartingale_sq_sub_truncQuadVar` to `exclusionField (b : ℝ) w`. -/
theorem martingale_exclusionDynkinMartingale_sq_sub_quadVar_truncRate [Countable S] {T : ℝ}
    (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {w : S → ℝ} (hw : Summable w) :
    Martingale (fun t X ↦ (exclusionDynkinMartingale hT.le (truncRate c F) (b : ℝ) w t X) ^ 2 -
      exclusionQuadVar hT.le (truncRate c F) w t X) ℱ
      (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  rw [exclusionDynkinMartingale_truncRate_eq hT.le hc F (b : ℝ) hw,
    exclusionQuadVar_truncRate_eq hT.le c F (b : ℝ) hw]
  exact martingale_truncDynkinMartingale_sq_sub_truncQuadVar hT b hc F hℱ
    (continuous_exclusionField hw)

/-! ### Part 3: Finite-Volume Time-Reversal Invariance -/

private def semigroupChain (c : S → S → ℝ) (F : Finset S) :
    ∀ k : ℕ, (Fin k → ℝ) → (Fin (k + 1) → (S → Bool) → ℝ) → (S → Bool) → ℝ
  | 0, _, g => g 0
  | k + 1, Δ, g => fun η ↦ g 0 η * truncExclusionSemigroup c F (Δ 0)
      (semigroupChain c F k (fun j ↦ Δ j.succ) (fun j ↦ g j.succ)) η

private lemma continuous_semigroupChain [Countable S] (c : S → S → ℝ) (F : Finset S) :
    ∀ (k : ℕ) (Δ : Fin k → ℝ) (g : Fin (k + 1) → (S → Bool) → ℝ),
      (∀ j, Continuous (g j)) → Continuous (semigroupChain c F k Δ g)
  | 0, _, _, hg => hg 0
  | k + 1, Δ, _, hg => (hg 0).mul (continuous_truncExclusionSemigroup c F (Δ 0)
      (continuous_semigroupChain c F k _ _ fun j ↦ hg j.succ))

private lemma fin_snoc_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (a : α) :
    (fun j : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ α) f a j.succ) =
      Fin.snoc (fun j : Fin n ↦ f j.succ) a := by
  ext j; refine Fin.lastCases (by simp [Fin.snoc]) (fun i ↦ by
    simp only [Fin.snoc, Fin.val_castSucc, Fin.val_succ, add_lt_add_iff_right, i.isLt,
      ↓reduceDIte, cast_eq]; rfl) j

private lemma semigroupChain_snoc (c : S → S → ℝ) (F : Finset S) :
    ∀ (k : ℕ) (Δ : Fin k → ℝ) (d : ℝ) (g : Fin (k + 1) → (S → Bool) → ℝ) (u : (S → Bool) → ℝ),
      semigroupChain c F (k + 1) (Fin.snoc Δ d) (Fin.snoc g u) =
        semigroupChain c F k Δ (Function.update g (Fin.last k)
          (fun η ↦ g (Fin.last k) η * truncExclusionSemigroup c F d u η))
  | 0, _, _, _, _ => by ext η; simp [semigroupChain, Fin.snoc, Function.update]
  | k + 1, Δ, d, g, u => by
    ext η; conv_lhs => rw [semigroupChain]
    conv_rhs => rw [semigroupChain]
    have hupd0 : Function.update g (Fin.last (k + 1))
        (fun η ↦ g (Fin.last (k + 1)) η * truncExclusionSemigroup c F d u η) 0 = g 0 :=
      Function.update_of_ne (by simp [Fin.ext_iff]) _ _
    have hupdsucc : (fun j : Fin (k + 1) ↦ Function.update g (Fin.last (k + 1))
        (fun η ↦ g (Fin.last (k + 1)) η * truncExclusionSemigroup c F d u η) j.succ) =
        Function.update (fun j : Fin (k + 1) ↦ g j.succ) (Fin.last k)
          (fun η ↦ g (Fin.last (k + 1)) η * truncExclusionSemigroup c F d u η) := by
      ext j; refine Fin.lastCases (by simp [Fin.succ_last]) (fun i ↦ by
        rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega),
          Function.update_of_ne (by simp [Fin.ext_iff]; omega)]) j
    rw [show Fin.snoc (α := fun _ ↦ (S → Bool) → ℝ) g u 0 = g 0 by simp [Fin.snoc],
      show Fin.snoc (α := fun _ ↦ ℝ) Δ d 0 = Δ 0 by simp [Fin.snoc], hupd0,
      fin_snoc_succ, fin_snoc_succ, hupdsucc,
      semigroupChain_snoc c F k (fun j ↦ Δ j.succ) d (fun j ↦ g j.succ) u]
    simp [Fin.succ_last]

private lemma integral_semigroupChain_rev [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (F : Finset S) (b : unitInterval) :
    ∀ (k : ℕ) (Δ : Fin k → ℝ), (∀ i, 0 ≤ Δ i) →
      ∀ (g : Fin (k + 1) → (S → Bool) → ℝ), (∀ j, Continuous (g j)) →
        ∫ η, semigroupChain c F k Δ g η ∂bernoulliHomMeasure S b =
          ∫ η, semigroupChain c F k (Δ ∘ Fin.rev) (g ∘ Fin.rev) η ∂bernoulliHomMeasure S b
  | 0, _, _, _, _ => rfl
  | k + 1, Δ, hΔ, g, hg => by
    let Δ' : Fin k → ℝ := fun j ↦ Δ j.succ
    let g' : Fin (k + 1) → (S → Bool) → ℝ := fun j ↦ g j.succ
    let g'₁ : Fin (k + 1) → (S → Bool) → ℝ :=
      Function.update g' 0 (fun η ↦ truncExclusionSemigroup c F (Δ 0) (g 0) η * g' 0 η)
    have hmul_eq : (fun η ↦ truncExclusionSemigroup c F (Δ 0) (g 0) η *
        semigroupChain c F k Δ' g' η) = semigroupChain c F k Δ' g'₁ := by
      cases k with
      | zero => ext η; simp [semigroupChain, g'₁]
      | succ m =>
        ext η; simp only [semigroupChain]
        rw [show (fun j : Fin (m + 1) ↦ g'₁ j.succ) = fun j ↦ g' j.succ by ext j; simp [g'₁]]
        simp only [g'₁, Function.update_self]; ring
    have hg'₁ : ∀ j, Continuous (g'₁ j) := fun j ↦ by
      by_cases hj : j = 0
      · subst hj; simp only [g'₁, Function.update_self]
        exact (continuous_truncExclusionSemigroup c F (Δ 0) (hg 0)).mul (hg 1)
      · simp only [g'₁, Function.update_of_ne hj]; exact hg j.succ
    have hsnoc_Δ : Δ ∘ Fin.rev = Fin.snoc (Δ' ∘ Fin.rev) (Δ 0) := by
      ext j; refine Fin.lastCases (by simp [Fin.snoc]) (fun i ↦ by
        simp [Fin.snoc, Δ', Fin.rev_castSucc]) j
    have hsnoc_g : g ∘ Fin.rev = Fin.snoc (g' ∘ Fin.rev) (g 0) := by
      ext j η; refine Fin.lastCases (by simp [Fin.snoc]) (fun i ↦ by
        simp [Fin.snoc, g', Fin.rev_castSucc, Fin.is_le]) j
    have hupd_rev : g'₁ ∘ Fin.rev = Function.update (g' ∘ Fin.rev) (Fin.last k)
        (fun η ↦ (g' ∘ Fin.rev) (Fin.last k) η * truncExclusionSemigroup c F (Δ 0) (g 0) η) := by
      ext j η; refine Fin.lastCases (by simp [g'₁, mul_comm]) (fun i ↦ by
        simp only [Function.comp_apply, g'₁]
        rw [Function.update_of_ne (by rw [Fin.rev_castSucc]; exact Fin.succ_ne_zero _),
          Function.update_of_ne (Fin.castSucc_ne_last i)]; rfl) j
    calc ∫ η, semigroupChain c F (k + 1) Δ g η ∂bernoulliHomMeasure S b
        = ∫ η, truncExclusionSemigroup c F (Δ 0) (g 0) η *
            semigroupChain c F k Δ' g' η ∂bernoulliHomMeasure S b :=
          integral_mul_truncExclusionSemigroup hc F b (hΔ 0) (hg 0)
            (continuous_semigroupChain c F k Δ' g' fun j ↦ hg j.succ)
      _ = ∫ η, semigroupChain c F k Δ' g'₁ η ∂bernoulliHomMeasure S b := by rw [hmul_eq]
      _ = ∫ η, semigroupChain c F k (Δ' ∘ Fin.rev) (g'₁ ∘ Fin.rev) η ∂bernoulliHomMeasure S b :=
          integral_semigroupChain_rev hc F b k Δ' (fun i ↦ hΔ i.succ) g'₁ hg'₁
      _ = ∫ η, semigroupChain c F (k + 1) (Δ ∘ Fin.rev) (g ∘ Fin.rev) η
            ∂bernoulliHomMeasure S b := by rw [hsnoc_Δ, hsnoc_g, semigroupChain_snoc, hupd_rev]

private lemma integral_prod_eq_integral_semigroupChain [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S) :
    ∀ (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T), StrictMono t →
      ∀ (g : Fin (k + 1) → (S → Bool) → ℝ), (∀ j, Continuous (g j)) →
        ∫ X, (∏ j : Fin (k + 1), g j (X (t j)))
            ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure =
          ∫ η, semigroupChain c F k
            (fun i : Fin k ↦ (t i.succ : ℝ) - (t i.castSucc : ℝ)) g η
            ∂bernoulliHomMeasure S b
  | 0, t, _, g, hg => by
    simp only [semigroupChain]
    rw [← map_eval_exclusionGraphicalLaw hT b (truncRate c F) (t 0),
      integral_map (measurable_eval_config_Icc hT (t 0)).aemeasurable
        (hg 0).measurable.aestronglyMeasurable]
    simp
  | k + 1, t, ht, g, hg => by
    let P := (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure
    let ℱ := canonicalConfigFiltration (S := S) hT
    let s := t (Fin.last k).castSucc; let u := t (Fin.last (k + 1))
    have hsu : s ≤ u := (ht (Fin.castSucc_lt_last (Fin.last k))).le
    let φ (X : SkorokhodIcc T (S → Bool)) : ℝ := ∏ j : Fin (k + 1), g j.castSucc (X (t j.castSucc))
    let glast (X : SkorokhodIcc T (S → Bool)) : ℝ := g (Fin.last (k + 1)) (X u)
    have hφ_sm : StronglyMeasurable[ℱ s] φ :=
      (Finset.measurable_prod Finset.univ fun j _ ↦ (hg j.castSucc).measurable.comp
        (measurable_eval_of_filtration (ℱ := ℱ) (fun _ ↦ rfl)
          (ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))))).stronglyMeasurable
    have hsg_last := continuous_truncExclusionSemigroup c F ((u : ℝ) - (s : ℝ)) (hg (Fin.last _))
    have hglast_int : Integrable glast P := integrable_eval_of_continuous hT (hg _) u
    have hce_g : P[glast | ℱ s] =ᵐ[P]
        fun X ↦ truncExclusionSemigroup c F ((u : ℝ) - (s : ℝ)) (g (Fin.last (k + 1))) (X s) :=
      (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hglast_int
        (fun _ _ _ ↦ (integrable_eval_of_continuous hT hsg_last s).integrableOn)
        (fun _ hA _ ↦ (setIntegral_eval_exclusionGraphicalLaw_truncRate hT b hc F
          (ℱ := ℱ) (fun _ ↦ rfl) hsu (hg _) hA).symm)
        (hsg_last.measurable.comp
          (measurable_eval_of_filtration (ℱ := ℱ) (fun _ ↦ rfl) le_rfl)
          ).stronglyMeasurable.aestronglyMeasurable).symm
    obtain ⟨Mlast, _, hMlast⟩ := exists_abs_le_of_continuous (hg (Fin.last (k + 1)))
    choose M hM0 hM using fun j : Fin (k + 1) ↦ exists_abs_le_of_continuous (hg j.castSucc)
    have hφg_int : Integrable (φ * glast) P := integrable_mul_of_abs_le
      (hφ_sm.mono (ℱ.le s)).aestronglyMeasurable
      ((hg _).measurable.comp (measurable_eval_config_Icc hT u)).aestronglyMeasurable
      (Finset.prod_nonneg fun j _ ↦ hM0 j)
      (fun X ↦ by rw [show |φ X| = _ from Finset.abs_prod _ _]; gcongr with j _; exact hM j _)
      (fun X ↦ hMlast (X u))
    have hpeel : ∫ X, (∏ j : Fin (k + 2), g j (X (t j))) ∂P =
        ∫ X, φ X * truncExclusionSemigroup c F ((u : ℝ) - (s : ℝ))
          (g (Fin.last (k + 1))) (X s) ∂P := by
      simp_rw [show ∀ X : SkorokhodIcc T (S → Bool),
        (∏ j : Fin (k + 2), g j (X (t j))) = (φ * glast) X from fun X ↦ Fin.prod_univ_castSucc _]
      rw [← integral_condExp (ℱ.le s) (f := φ * glast)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ_sm hφg_int hglast_int, hce_g]
        with X h1 h2
      simpa [glast, Pi.mul_apply, h2] using h1
    let t' : Fin (k + 1) → Set.Icc (0 : ℝ) T := fun j ↦ t j.castSucc
    let g' : Fin (k + 1) → (S → Bool) → ℝ := Function.update (fun j ↦ g j.castSucc) (Fin.last k)
      (fun η ↦ g (Fin.last k).castSucc η *
        truncExclusionSemigroup c F ((u : ℝ) - (s : ℝ)) (g (Fin.last (k + 1))) η)
    have hrew : (fun X ↦ φ X * truncExclusionSemigroup c F ((u : ℝ) - (s : ℝ))
          (g (Fin.last (k + 1))) (X s)) = fun X ↦ ∏ j : Fin (k + 1), g' j (X (t' j)) := by
      ext X; change (∏ j : Fin (k + 1), g j.castSucc (X (t j.castSucc))) * _ = _
      rw [← Finset.prod_erase_mul Finset.univ
            (fun j : Fin (k + 1) ↦ g j.castSucc (X (t j.castSucc))) (Finset.mem_univ (Fin.last k)),
        ← Finset.prod_erase_mul Finset.univ (fun j : Fin (k + 1) ↦ g' j (X (t' j)))
          (Finset.mem_univ (Fin.last k)), mul_assoc]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by
          simp [g', t', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · simp [g', t', s]
    have hg' : ∀ j, Continuous (g' j) := fun j ↦ by
      by_cases hj : j = Fin.last k
      · subst hj; simp only [g', Function.update_self]; exact (hg _).mul hsg_last
      · simp only [g', Function.update_of_ne hj]; exact hg j.castSucc
    have hIH := integral_prod_eq_integral_semigroupChain hT b hc F k t'
      (fun _ _ hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)) g' hg'
    have hsnoc_Δ : (fun i : Fin (k + 1) ↦ (t i.succ : ℝ) - (t i.castSucc : ℝ)) =
        Fin.snoc (fun i : Fin k ↦ (t' i.succ : ℝ) - (t' i.castSucc : ℝ)) ((u : ℝ) - (s : ℝ)) := by
      ext i; refine Fin.lastCases (by simp [Fin.snoc, u, s, Fin.succ_last])
        (fun j ↦ by simp [Fin.snoc, t', Fin.castSucc_succ]) i
    have hsnoc_g : g = Fin.snoc (fun j : Fin (k + 1) ↦ g j.castSucc) (g (Fin.last (k + 1))) := by
      ext j η; refine Fin.lastCases (by simp [Fin.snoc]) (fun i ↦ by simp [Fin.snoc, Fin.is_le]) j
    rw [hpeel, hrew, hIH, hsnoc_Δ, hsnoc_g, semigroupChain_snoc]

private lemma measure_ext_config_of_finDim_continuous [Countable S] {T : ℝ} (hT : 0 < T)
    {μ₁ μ₂ : Measure (SkorokhodIcc T (S → Bool))} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h : ∀ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) T), StrictMono t →
      ∀ (g : Fin k → (S → Bool) → ℝ), (∀ j, Continuous (g j)) →
        ∫ X, (∏ j : Fin k, g j (X (t j))) ∂μ₁ = ∫ X, (∏ j : Fin k, g j (X (t j))) ∂μ₂) :
    μ₁ = μ₂ := by
  classical
  let topT : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have hgen : (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
      MeasurableSpace.generateFrom (pastSiteCylinders (S := S) topT) := by
    have h1 : (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
        ⨆ r : Set.Icc (0 : ℝ) T,
          MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X r) inferInstance := by
      rw [SkorokhodIcc.instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT,
        SkorokhodIcc.cylindricalMeasurableSpace_def]
    exact (h1.trans <| le_antisymm
      (iSup_le fun r ↦ le_iSup₂ (f := fun (r : Set.Icc (0 : ℝ) T) (_ : r ≤ topT) ↦
        MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X r) inferInstance) r r.2.2)
      (iSup₂_le fun r _ ↦ le_iSup (fun r : Set.Icc (0 : ℝ) T ↦
        MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X r) inferInstance) r)).trans
      (generateFrom_pastSiteCylinders_eq (ℱ := canonicalConfigFiltration hT) (fun _ ↦ rfl) topT)
  refine ext_of_generate_finite (pastSiteCylinders (S := S) topT) hgen
    (isPiSystem_pastSiteCylinders topT) ?_ (by simp)
  rintro _ ⟨k, r, _, x, val, rfl⟩
  let St : Finset (Set.Icc (0 : ℝ) T) := Finset.univ.image r
  let e : Fin St.card ↪o Set.Icc (0 : ℝ) T := St.orderEmbOfFin rfl
  let g (i : Fin St.card) (η : S → Bool) : ℝ :=
    ∏ j : Fin k, if r j = e i then (if η (x j) = val j then (1 : ℝ) else 0) else 1
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ by
    change Continuous (fun η ↦ ∏ j ∈ (Finset.univ : Finset (Fin k)), _)
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]; refine Continuous.mul ?_ ih
      by_cases hai : r a = e i
      · simp only [hai, ↓reduceIte]
        exact (continuous_of_discreteTopology (f := fun c : Bool ↦
          if c = val a then (1 : ℝ) else 0)).comp (continuous_apply (x a))
      · simp only [hai, ↓reduceIte]; exact continuous_const
  let E : Set (SkorokhodIcc T (S → Bool)) := {X | ∀ j : Fin k, X (r j) (x j) = val j}
  have hE_meas : MeasurableSet E := measurableSet_siteCylinder hT r x val
  have hprod : (fun X : SkorokhodIcc T (S → Bool) ↦ ∏ i : Fin St.card, g i (X (e i))) =
      E.indicator (1 : SkorokhodIcc T (S → Bool) → ℝ) := by
    funext X; by_cases hX : X ∈ E
    · rw [Set.indicator_of_mem hX]
      exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ by
        by_cases hij : r j = e i
        · rw [← hij]; simp [hX j]
        · simp [hij]
    · rw [Set.indicator_of_notMem hX]; simp only [E, Set.mem_ofPred_eq, not_forall] at hX
      rcases hX with ⟨j₀, hj₀⟩
      have hrange : r j₀ ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin St rfl]; exact Finset.mem_image_of_mem r (Finset.mem_univ j₀)
      rcases hrange with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) <|
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hi₀, hj₀])
  have hint := h St.card e e.strictMono g hg_cont
  rw [show ∫ X, (∏ i : Fin St.card, g i (X (e i))) ∂μ₁ = μ₁.real E by
        simpa [hprod] using integral_indicator_one (μ := μ₁) hE_meas,
      show ∫ X, (∏ i : Fin St.card, g i (X (e i))) ∂μ₂ = μ₂.real E by
        simpa [hprod] using integral_indicator_one (μ := μ₂) hE_meas] at hint
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ E) (measure_ne_top μ₂ E)).mp hint

private lemma ae_timeRevConfig_apply_exclusionGraphicalLaw [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    (u : Set.Icc (0 : ℝ) T) :
    ∀ᵐ X ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure,
      SkorokhodIcc.timeRevConfig hT X u =
        X ⟨T - (u : ℝ), sub_nonneg.mpr u.2.2, sub_le_self T u.2.1⟩ := by
  let cF := truncRate c F; let hcF := isSymmetricExclusionRate_truncRate hc F
  let revU : Set.Icc (0 : ℝ) T := ⟨T - (u : ℝ), sub_nonneg.mpr u.2.2, sub_le_self T u.2.1⟩
  rcases u.2.2.eq_or_lt with huT | hu_lt
  · exact ae_of_all _ fun X ↦ by
      change SkorokhodIcc.timeRevConfig hT X u = X revU
      rw [show revU = ⟨0, le_rfl, hT.le⟩ from Subtype.ext (by simp [revU, huT]),
        show u = ⟨T, hT.le, le_rfl⟩ from Subtype.ext huT, SkorokhodIcc.timeRevConfig_end hT X]
  have hmeas_set : MeasurableSet {X : SkorokhodIcc T (S → Bool) |
      SkorokhodIcc.timeRevConfig hT X u = X revU} := by
    rw [show {X : SkorokhodIcc T (S → Bool) | SkorokhodIcc.timeRevConfig hT X u = X revU} =
        ⋂ x : S, {X | SkorokhodIcc.timeRevConfig hT X u x = X revU x} by ext X; simp [funext_iff]]
    exact MeasurableSet.iInter fun x ↦ measurableSet_eq_fun
      ((measurable_pi_apply x).comp ((measurable_eval_config_Icc hT u).comp
        (SkorokhodIcc.measurable_timeRevConfig hT)))
      ((measurable_pi_apply x).comp (measurable_eval_config_Icc hT revU))
  rw [exclusionGraphicalLaw_toMeasure,
    ae_map_iff (measurable_exclusionGraphicalPath hT cF).aemeasurable hmeas_set]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      ((ae_mem_exclusionGoodClocks hcF).and (ae_noRingAt cF (revU : ℝ)))] with ⟨η₀, ω⟩ ⟨hω, hno⟩
  refine SkorokhodIcc.timeRevConfig_apply_of_eq_leftLimit hT _ hu_lt
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hgood := goodClocksOn_of_mem_exclusionGoodClocks hω T
  have hfin : {τ : ℝ | 0 < τ ∧ τ < (revU : ℝ) ∧
      ∃ q : S × S, IsIncidentTo q x ∧ HasExclusionRing cF q τ ω}.Finite :=
    (((goodClocksOn_def _ _ _).mp hgood).2.1 x |>.image Prod.snd).subset
      fun τ ⟨h1, h2, q, hi, hr⟩ ↦ ⟨(q, τ), ⟨hi, h1, h2.le.trans revU.2.2, hr⟩, rfl⟩
  have hrev_pos : 0 < (revU : ℝ) := sub_pos.mpr hu_lt
  obtain ⟨δ, hδ0, hδ_no⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ, (revU : ℝ) - δ < τ → τ ≤ (revU : ℝ) →
      ∀ q : S × S, IsIncidentTo q x → ¬ HasExclusionRing cF q τ ω := by
    by_cases hemp : {τ : ℝ | 0 < τ ∧ τ < (revU : ℝ) ∧
        ∃ q : S × S, IsIncidentTo q x ∧ HasExclusionRing cF q τ ω}.Nonempty
    · let S_fin := hfin.toFinset
      have hne : S_fin.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hemp
      refine ⟨(revU : ℝ) - S_fin.max' hne,
        sub_pos.mpr (hfin.mem_toFinset.mp (Finset.max'_mem S_fin hne)).2.1,
        fun τ hτ1 hτ2 q hinc hring ↦ ?_⟩
      rcases hτ2.eq_or_lt with rfl | hτlt
      · exact hno q hring
      · linarith [Finset.le_max' S_fin τ (hfin.mem_toFinset.mpr
          ⟨lt_trans (hfin.mem_toFinset.mp (Finset.max'_mem S_fin hne)).1 (by linarith),
            hτlt, q, hinc, hring⟩)]
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine ⟨(revU : ℝ), hrev_pos, fun τ hτ1 hτ2 q hinc hring ↦ ?_⟩
      rcases hτ2.eq_or_lt with rfl | hτlt
      · exact hno q hring
      · exact Set.eq_empty_iff_forall_notMem.mp hemp τ ⟨by linarith, hτlt, q, hinc, hring⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (a := (⟨max 0 ((revU : ℝ) - δ), le_max_left _ _,
      max_le hT.le (by linarith [revU.2.2])⟩ : Set.Icc (0 : ℝ) T))
    (show max 0 ((revU : ℝ) - δ) < (revU : ℝ) from max_lt hrev_pos (sub_lt_self _ hδ0))] with s hs
  rw [exclusionGraphicalPath_apply cF η₀ hω, exclusionGraphicalPath_apply cF η₀ hω,
    stirBwd_cocycle hω le_rfl s.2.1 hs.2.le, stirBwd_eq_of_no_ring fun q τ hτ1 hτ2 hinc ↦
      hδ_no τ (lt_trans (lt_of_le_of_lt (le_max_right 0 _) hs.1) hτ1) hτ2 q hinc]

/-- **Finite-volume time-reversal invariance**: the stationary finite-volume exclusion law
`exclusionGraphicalLaw hT b (truncRate c F)` is invariant under `SkorokhodIcc.timeRevConfig hT`. -/
theorem map_timeRevConfig_exclusionGraphicalLaw_truncRate [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S) :
    (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure.map (SkorokhodIcc.timeRevConfig hT) =
      (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  let P := (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure
  have : IsProbabilityMeasure (P.map (SkorokhodIcc.timeRevConfig hT)) :=
    (Measure.isProbabilityMeasure_map_iff
      (SkorokhodIcc.measurable_timeRevConfig hT).aemeasurable).mpr inferInstance
  refine measure_ext_config_of_finDim_continuous hT fun k t ht g hg ↦ ?_
  rw [integral_map (f := fun X : SkorokhodIcc T (S → Bool) ↦ ∏ j : Fin k, g j (X (t j)))
    (SkorokhodIcc.measurable_timeRevConfig hT).aemeasurable
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (hg j).measurable.comp (measurable_eval_config_Icc hT (t j))).aestronglyMeasurable]
  cases k with
  | zero => simp
  | succ m =>
    let rev_t : Fin (m + 1) → Set.Icc (0 : ℝ) T := fun j ↦
      ⟨T - (t j.rev : ℝ), sub_nonneg.mpr (t j.rev).2.2, sub_le_self T (t j.rev).2.1⟩
    have hL : ∫ X, (∏ j : Fin (m + 1), g j (SkorokhodIcc.timeRevConfig hT X (t j))) ∂P =
        ∫ X, (∏ j : Fin (m + 1), (g ∘ Fin.rev) j (X (rev_t j))) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun j ↦
        ae_timeRevConfig_apply_exclusionGraphicalLaw hT b hc F (t j)] with X hX
      rw [← Equiv.prod_comp Fin.revPerm]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [rev_t, hX j.rev]
    have hrev_mono : StrictMono rev_t := fun i j hij ↦ by
      change T - (t i.rev : ℝ) < T - (t j.rev : ℝ)
      linarith [show (t j.rev : ℝ) < (t i.rev : ℝ) from ht (Fin.rev_lt_rev.mpr hij)]
    have hΔ_rev : (fun i : Fin m ↦ (rev_t i.succ : ℝ) - (rev_t i.castSucc : ℝ)) =
        (fun i : Fin m ↦ (t i.succ : ℝ) - (t i.castSucc : ℝ)) ∘ Fin.rev := by
      ext i; simp only [rev_t, Function.comp_apply, Fin.rev_succ, Fin.rev_castSucc]; ring
    rw [hL, integral_prod_eq_integral_semigroupChain hT b hc F m rev_t hrev_mono (g ∘ Fin.rev)
        (fun j ↦ hg j.rev),
      integral_prod_eq_integral_semigroupChain hT b hc F m t ht g hg, hΔ_rev]
    exact (integral_semigroupChain_rev hc F b m (fun i : Fin m ↦ (t i.succ : ℝ) -
      (t i.castSucc : ℝ))
      (fun i ↦ sub_nonneg.mpr (ht (Fin.castSucc_lt_succ (i := i))).le) g hg).symm

/-! ### Part 4: Finite-Volume Pure-Jump $L^4$ Burkholder–Davis–Gundy Inequality -/

/-- **Finite-volume pure-jump $L^4$ Burkholder–Davis–Gundy inequality** for the exclusion Dynkin
martingale: applies `Martingale.integral_pow_four_le_of_quadVar_pureJump` using the single-bond
jump bound `|w y - w x| ≤ 2 * B` and the multi-ring probability bound
`(truncTotalRate c F * h)^2`. -/
theorem integral_exclusionDynkinMartingale_pow_four_le_truncRate [Countable S] {T : ℝ}
    (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {w : S → ℝ} (hw : Summable w) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |w x| ≤ B) (t : Set.Icc (0 : ℝ) T) :
    ∫ X, (exclusionDynkinMartingale hT.le (truncRate c F) (b : ℝ) w t X) ^ 4
        ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure ≤
      256 * ∫ X, (exclusionQuadVar hT.le (truncRate c F) w t X) ^ 2
          ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure +
        32 * B ^ 2 * ∫ X, exclusionQuadVar hT.le (truncRate c F) w t X
          ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure := by
  classical
  let cF := truncRate c F; let hcF := isSymmetricExclusionRate_truncRate hc F
  let P := (exclusionGraphicalLaw hT b cF).toMeasure
  let ℱ := canonicalConfigFiltration (S := S) hT
  let M := exclusionDynkinMartingale hT.le cF (b : ℝ) w; let Q := exclusionQuadVar hT.le cF w
  have hM := martingale_exclusionDynkinMartingale_truncRate hT b hc F (ℱ := ℱ) (fun _ ↦ rfl) hw
  have hN := martingale_exclusionDynkinMartingale_sq_sub_quadVar_truncRate hT b hc F (ℱ := ℱ)
    (fun _ ↦ rfl) hw
  have hw_drift := summable_exclusionDriftWeight hcF hw
  have hQ_mono : ∀ X, Monotone (fun s ↦ Q s X) := fun X s₁ s₂ hs ↦ by
    simp only [Q, exclusionQuadVar_def]
    have hΓ := continuous_exclusionCarreDuChamp hcF (summable_sq_of_summable hw)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_clampTimeIcc hT hΓ X 0 (s₁ : ℝ))
      (intervalIntegrable_comp_clampTimeIcc hT hΓ X (s₁ : ℝ) (s₂ : ℝ))
    have hnn : 0 ≤ ∫ r in (s₁ : ℝ)..(s₂ : ℝ),
        exclusionCarreDuChamp cF w (X (clampTimeIcc hT.le r)) :=
      intervalIntegral.integral_nonneg hs fun _ _ ↦ exclusionCarreDuChamp_nonneg hcF.nonneg w _
    linarith
  obtain ⟨BM, _, hBM⟩ := abs_truncDynkinMartingale_le hT c F (continuous_exclusionField hw)
  obtain ⟨BQ, _, hBQ⟩ := abs_truncQuadVar_le hT c F (continuous_exclusionField (b := (b : ℝ)) hw)
  let C_drift : ℝ := (1 + |(b : ℝ)|) * ∑' x, |exclusionDriftWeight cF w x|
  let C_jump : ℝ := (truncTotalRate c F) ^ 2
  refine Martingale.integral_pow_four_le_of_quadVar_pureJump hT.le t hM
    (exclusionDynkinMartingale_zero_time hT.le cF (b : ℝ) w) hN
    (exclusionQuadVar_zero_time hT.le cF w) hQ_mono
    (fun s X ↦ by
      rw [exclusionDynkinMartingale_truncRate_eq hT.le hc F (b : ℝ) hw]; exact hBM s X)
    (fun s X ↦ by
      rw [exclusionQuadVar_truncRate_eq hT.le c F (b : ℝ) hw]; exact hBQ s X)
    (B := B) (C_drift := C_drift) (C_jump := C_jump) ?_
  intro N _ k _ tk tk1 htk htk1
  let h : ℝ := (t : ℝ) / (N : ℝ)
  have hh0 : 0 ≤ h := div_nonneg t.2.1 (Nat.cast_nonneg N)
  have htk1_eq : (tk1 : ℝ) = (tk : ℝ) + h := by rw [htk, htk1]; dsimp [h]; push_cast; ring
  have htk_le : (tk : ℝ) ≤ (tk1 : ℝ) := by linarith
  let E : Set (SkorokhodIcc T (S → Bool)) := {X | 2 * B + C_drift * h < |M tk1 X - M tk X|}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((((hM.stronglyAdapted tk1).mono (ℱ.le tk1)).sub
      ((hM.stronglyAdapted tk).mono (ℱ.le tk))).measurable))
  have hsub : exclusionGraphicalPath cF ⁻¹' E ⊆
      Set.univ ×ˢ ((exclusionGoodClocks c)ᶜ ∪ multiRingEvent c F (tk : ℝ) h) := by
    rintro ⟨η₀, ω⟩ hmem; refine ⟨Set.mem_univ _, ?_⟩; by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    rcases hnot with ⟨hωc, hnot_multi⟩
    have hωF : ω ∈ exclusionGoodClocks cF := exclusionGoodClocks_subset_truncRate c F hωc
    let X : SkorokhodIcc T (S → Bool) := exclusionGraphicalPath cF (η₀, ω)
    have hMsub : |M tk1 X - M tk X| ≤
        |exclusionField (b : ℝ) w (X tk1) - exclusionField (b : ℝ) w (X tk)| + C_drift * h := by
      have heq : M tk1 X - M tk X =
          (exclusionField (b : ℝ) w (X tk1) - exclusionField (b : ℝ) w (X tk)) -
          ∫ r in Set.Ioc (tk : ℝ) (tk1 : ℝ),
            exclusionField (b : ℝ) (exclusionDriftWeight cF w) (X (clampTimeIcc hT.le r)) := by
        simp only [M, exclusionDynkinMartingale_def]; rw [← intervalIntegral.integral_of_le htk_le]
        have hcd := continuous_exclusionField (b := (b : ℝ)) hw_drift
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_comp_clampTimeIcc hT hcd X 0 (tk : ℝ))
          (intervalIntegrable_comp_clampTimeIcc hT hcd X (tk : ℝ) (tk1 : ℝ))]
      rw [heq]; refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      have hb := abs_integral_Ioc_le (f := fun r ↦
        exclusionField (b : ℝ) (exclusionDriftWeight cF w) (X (clampTimeIcc hT.le r))) htk_le
        fun _ ↦ abs_exclusionField_le (b := (b : ℝ)) hw_drift _
      rwa [show (tk1 : ℝ) - (tk : ℝ) = h by linarith] at hb
    have hfield_le : |exclusionField (b : ℝ) w (X tk1) - exclusionField (b : ℝ) w (X tk)| ≤
        2 * B := by
      rw [multiRingEvent_def, Set.mem_compl_iff, not_not] at hnot_multi
      rcases hnot_multi with hsil | hsing
      · have hXeq : X tk1 = X tk := by
          ext x; rw [exclusionGraphicalPath_apply cF η₀ hωF,
            exclusionGraphicalPath_apply cF η₀ hωF,
            stirBwd_cocycle hωF le_rfl tk.2.1 htk_le, htk1_eq,
            stirBwd_eq_of_silentRingsEvent hsil x]
        rw [hXeq, sub_self, abs_zero]; linarith
      · simp only [Set.mem_iUnion, exists_prop] at hsing; rcases hsing with ⟨p, _, hp_sing⟩
        have hXsw : X tk1 = swapCoord p.1 p.2 (X tk) := by
          ext x; rw [exclusionGraphicalPath_apply cF η₀ hωF,
            stirBwd_cocycle hωF le_rfl tk.2.1 htk_le, htk1_eq,
            stirBwd_eq_of_single_ring hωc tk.2.1 hp_sing x, swapCoord_def]
          exact (exclusionGraphicalPath_apply cF η₀ hωF tk _).symm
        rw [hXsw, exclusionField_swapCoord (b : ℝ) hw p.1 p.2 _, abs_mul, abs_neg]
        have hocc : |occInd (X tk p.2) - occInd (X tk p.1)| ≤ 1 := by
          cases X tk p.2 <;> cases X tk p.1 <;> simp [occInd_def]
        exact (mul_le_mul ((abs_sub _ _).trans (by linarith [hB p.2, hB p.1]))
          hocc (abs_nonneg _) (by linarith)).trans_eq (mul_one _)
    have hlt : 2 * B + C_drift * h < |M tk1 X - M tk X| := hmem; linarith
  have hmeas_le : P E ≤ exclusionClockMeasure S (multiRingEvent c F (tk : ℝ) h) := by
    rw [show P = ((bernoulliHomMeasure S b).prod (exclusionClockMeasure S)).map
        (exclusionGraphicalPath cF) from exclusionGraphicalLaw_toMeasure hT b cF,
      Measure.map_apply (measurable_exclusionGraphicalPath hT cF) hE_meas]
    refine (measure_mono hsub).trans ?_; rw [Measure.prod_prod, measure_univ, one_mul]
    exact (measure_union_le _ _).trans_eq <| by
      rw [show exclusionClockMeasure S (exclusionGoodClocks c)ᶜ = 0 from
        ae_iff.mp (ae_mem_exclusionGoodClocks hc), zero_add]
  exact ((ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le).trans
    (measureReal_multiRingEvent_le hc F tk.2.1 hh0)).trans_eq (by dsimp [C_jump]; ring)

end PaperLib.ProbabilityTheory
