module

public import PaperLib.Probability.InteractingParticle.ExclusionFiniteVolume

import PaperLib.Probability.Martingale.PureJumpQuartic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.Compact

/-!
# Symmetric Exclusion Process: Kipnis–Varadhan Inequality and Infinite-Volume Path Laws

Establishes the finite-volume Kipnis–Varadhan maximal inequality for time-averaged continuous
observables via the Lyons–Zheng forward–backward martingale decomposition, and passes to the
infinite-volume limit along monotone finite-volume exhaustions for countable site spaces `S`.

## Main results

In namespace `PaperLib.ProbabilityTheory`:

* `integral_iSup_sq_le_truncRate`: finite-volume Kipnis–Varadhan maximal inequality with constant
  `20 T`.
* `martingale_exclusionDynkinMartingale_exclusionGraphicalLaw`: infinite-volume linear-field
  Dynkin martingale property.
* `martingale_exclusionDynkinMartingale_sq_sub_quadVar_exclusionGraphicalLaw`: infinite-volume
  predictable quadratic-variation martingale property.
* `memLp_four_exclusionDynkinMartingale_exclusionGraphicalLaw`: $L^4$ integrability of the
  infinite-volume Dynkin martingale.
* `integral_exclusionDynkinMartingale_pow_four_le_exclusionGraphicalLaw`: infinite-volume
  pure-jump $L^4$ Burkholder–Davis–Gundy inequality.
* `integral_iSup_sq_le_exclusionGraphicalLaw`: infinite-volume Kipnis–Varadhan maximal inequality
  with variational $H^{-1}$ bound `80 T B`.

## References

* C. Kipnis and S. R. S. Varadhan, *Central limit theorem for additive functionals of reversible
  Markov processes and applications to simple exclusions*, Comm. Math. Phys. **104** (1986),
  no. 1, 1–19. DOI: `10.1007/BF01210789`.
* C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*, Grundlehren der
  mathematischen Wissenschaften 320, Springer-Verlag, Berlin, 1999, Appendix 1.5–1.6.
  ISBN: `978-3-540-64913-7`.
* P. Dittrich and J. Gärtner, *A central limit theorem for the weakly asymmetric simple exclusion
  process*, Math. Nachr. **151** (1991), 75–93, Lemma 3. DOI: `10.1002/mana.19911510107`.
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory
variable {S : Type*}

/-! ### Private Utilities: Measurability, Bounds, Stationarity, and Exhaustions -/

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

private lemma integrable_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  integrable_of_abs_le (C := C ^ 2) (hf.pow 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2

private lemma memLp_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    MemLp f p μ :=
  MemLp.of_bound hf C (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma measurable_eval_config_Icc [Countable S] {T : ℝ} (hT : 0 < T)
    (t : Set.Icc (0 : ℝ) T) : Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t) := by
  rw [measurable_iff_comap_le,
    show (SkorokhodIcc.instMeasurableSpace : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
      SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) from
      SkorokhodIcc.instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT,
    SkorokhodIcc.cylindricalMeasurableSpace_def]
  exact le_iSup (fun s : Set.Icc (0 : ℝ) T ↦
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) t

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

private lemma measurableSet_siteCylinder_of_filtration {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {s : Set.Icc (0 : ℝ) T} {k : ℕ} (r : Fin k → Set.Icc (0 : ℝ) T) (hr : ∀ j, r j ≤ s)
    (x : Fin k → S) (val : Fin k → Bool) :
    MeasurableSet[ℱ s] {X : SkorokhodIcc T (S → Bool) | ∀ j : Fin k, X (r j) (x j) = val j} := by
  rw [show {X : SkorokhodIcc T (S → Bool) | ∀ j : Fin k, X (r j) (x j) = val j} =
      ⋂ j : Fin k, (fun X : SkorokhodIcc T (S → Bool) ↦ X (r j) (x j)) ⁻¹' {val j} by ext X; simp]
  exact @MeasurableSet.iInter _ _ (ℱ s) _ _ fun j ↦
    ((measurable_pi_apply (x j)).comp (measurable_eval_of_filtration hℱ (hr j)))
      (measurableSet_singleton (val j))

private lemma measurable_comp_clampTimeIcc [Countable S] {T : ℝ} (hT : 0 < T)
    {g : (S → Bool) → ℝ} (hg : Continuous g) :
    Measurable (fun p : SkorokhodIcc T (S → Bool) × ℝ ↦ g (p.1 (clampTimeIcc hT.le p.2))) := by
  let rpt (n k : ℕ) : Set.Icc (0 : ℝ) T :=
    clampTimeIcc hT.le (((k : ℝ) + 1) / ((n : ℝ) + 1))
  let ψ (n : ℕ) (q : SkorokhodIcc T (S → Bool) × ℕ) : ℝ := g (q.1 (rpt n q.2))
  have hψ_meas : ∀ n : ℕ, Measurable (ψ n) := fun n U hU ↦ by
    rw [show ψ n ⁻¹' U = ⋃ k : ℕ, ((fun X ↦ g (X (rpt n k))) ⁻¹' U) ×ˢ {k} by ext ⟨X, k⟩; simp [ψ]]
    exact MeasurableSet.iUnion fun k ↦
      ((hg.measurable.comp (measurable_eval_config_Icc hT (rpt n k))) hU).prod
        (measurableSet_singleton k)
  refine measurable_of_tendsto_metrizable
    (f := fun n p ↦ ψ n (p.1, ⌊(clampTimeIcc hT.le p.2 : ℝ) * ((n : ℝ) + 1)⌋₊))
    (fun n ↦ (hψ_meas n).comp (measurable_fst.prodMk (Nat.measurable_floor.comp
      ((continuous_subtype_val.comp (continuous_clampTimeIcc hT.le)).measurable.comp measurable_snd
        |>.mul measurable_const))))
    (tendsto_pi_nhds.mpr fun ⟨X, r⟩ ↦ ?_)
  let u : Set.Icc (0 : ℝ) T := clampTimeIcc hT.le r
  let k (n : ℕ) : ℕ := ⌊(u : ℝ) * ((n : ℝ) + 1)⌋₊
  have ha_gt : ∀ n : ℕ, (u : ℝ) < ((k n : ℝ) + 1) / ((n : ℝ) + 1) := fun n ↦ by
    rw [lt_div_iff₀ (by positivity)]; exact Nat.lt_floor_add_one _
  have hrpt_val : ∀ n : ℕ, (rpt n (k n) : ℝ) = min T (((k n : ℝ) + 1) / ((n : ℝ) + 1)) :=
    fun n ↦ by
      rw [coe_clampTimeIcc, max_eq_right (le_min hT.le (u.2.1.trans (ha_gt n).le))]
  rcases u.2.2.eq_or_lt with huT | hu_lt
  · have hconst : ∀ n : ℕ, rpt n (k n) = u := fun n ↦ Subtype.ext (by
      rw [hrpt_val, min_eq_left (huT ▸ (ha_gt n).le), huT])
    exact (tendsto_const_nhds (x := g (X u))).congr fun n ↦ by
      dsimp only [ψ]
      rw [show ⌊(clampTimeIcc hT.le r : ℝ) * ((n : ℝ) + 1)⌋₊ = k n from rfl, hconst n]
  · have hu_gt : ∀ n : ℕ, u < rpt n (k n) := fun n ↦ by
      change (u : ℝ) < (rpt n (k n) : ℝ); rw [hrpt_val]; exact lt_min hu_lt (ha_gt n)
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
      dsimp only [ψ]; rfl

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have heq : (fun x ↦ (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) fun j ↦ f j x) =
        fun x ↦ max (f i x) (t.sup' ht fun j ↦ f j x) := by
      ext x; exact Finset.sup'_cons ht (fun j ↦ f j x)
    rw [heq]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj)))

private lemma intervalIntegrable_comp_clampTimeIcc [Countable S] {T : ℝ} (hT : 0 < T)
    {g : (S → Bool) → ℝ} (hg : Continuous g) (X : SkorokhodIcc T (S → Bool)) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ g (X (clampTimeIcc hT.le s))) volume a b := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous hg
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
    ((measurable_comp_clampTimeIcc hT hg).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma integral_timeIntegral_exclusionGraphicalLaw [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) (c : S → S → ℝ) {g : (S → Bool) → ℝ} (hg : Continuous g) :
    ∫ X, (∫ s in (0 : ℝ)..T, g (X (clampTimeIcc hT.le s)))
        ∂(exclusionGraphicalLaw hT b c).toMeasure =
      T * ∫ η, g η ∂bernoulliHomMeasure S b := by
  let P := (exclusionGraphicalLaw hT b c).toMeasure
  let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous hg
  have hint_prod : Integrable (Function.uncurry fun (X : SkorokhodIcc T (S → Bool)) (s : ℝ) ↦
      g (X (clampTimeIcc hT.le s))) (P.prod μT) :=
    integrable_of_abs_le (measurable_comp_clampTimeIcc hT hg).aestronglyMeasurable
      fun ⟨X, s⟩ ↦ hM _
  simp_rw [intervalIntegral.integral_of_le hT.le]
  rw [show (∫ X, ∫ s in Set.Ioc (0 : ℝ) T, g (X (clampTimeIcc hT.le s)) ∂volume ∂P) =
      ∫ s, (∫ X, g (X (clampTimeIcc hT.le s)) ∂P) ∂μT from integral_integral_swap hint_prod]
  have hinner : ∀ s : ℝ, ∫ X, g (X (clampTimeIcc hT.le s)) ∂P =
      ∫ η, g η ∂bernoulliHomMeasure S b := fun s ↦ by
    have hmap := map_eval_exclusionGraphicalLaw hT b c (clampTimeIcc hT.le s)
    rw [← hmap, integral_map (measurable_eval_config_Icc hT _).aemeasurable
      hg.measurable.aestronglyMeasurable]
  simp_rw [hinner, integral_const, smul_eq_mul]
  rw [show μT.real Set.univ = T by
    simp [μT, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT.le]]

private lemma sq_integral_Ioc_le_mul_integral_sq {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Set.Ioc (0 : ℝ) T) volume)
    (hh2_int : IntegrableOn (fun s ↦ (h s) ^ 2) (Set.Ioc (0 : ℝ) T) volume) :
    (∫ s in Set.Ioc (0 : ℝ) T, h s) ^ 2 ≤ T * ∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2 := by
  let I := ∫ s in Set.Ioc (0 : ℝ) T, h s
  let c : ℝ := I / T
  have hnn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) T, (h s - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hconst : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Set.Ioc (0 : ℝ) T) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsub_int : IntegrableOn (fun s ↦ (h s) ^ 2 - (2 * c) * h s) (Set.Ioc (0 : ℝ) T) volume :=
    hh2_int.sub (hh_int.const_mul (2 * c))
  have hexp : (fun s ↦ (h s - c) ^ 2) = fun s ↦ ((h s) ^ 2 - (2 * c) * h s) + c ^ 2 := by
    ext s; ring
  rw [hexp, integral_add hsub_int hconst,
    integral_sub hh2_int (hh_int.const_mul (2 * c)), integral_const_mul,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hT.le] at hnn
  have hcT : c * T = I := div_mul_cancel₀ I hT.ne'
  have hcalc : T * (∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2) - I ^ 2 =
      T * ((∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2) - 2 * c * I + T * c ^ 2) := by
    calc T * (∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2) - I ^ 2
        = T * (∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2) - 2 * (c * T) * I + (c * T) ^ 2 := by
            rw [hcT]; ring
      _ = T * ((∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2) - 2 * c * I + T * c ^ 2) := by ring
  have hpos : 0 ≤ T * ((∫ s in Set.Ioc (0 : ℝ) T, (h s) ^ 2) - 2 * c * I + T * c ^ 2) :=
    mul_nonneg hT.le hnn
  linarith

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

private def dyadicGrid {T : ℝ} (hT : 0 < T) (N k : ℕ) : Set.Icc (0 : ℝ) T :=
  ⟨min T ((k : ℝ) * T / ((2 ^ N : ℕ) : ℝ)),
    le_min hT.le (by positivity), min_le_left _ _⟩

private lemma monotone_dyadicGrid {T : ℝ} (hT : 0 < T) (N : ℕ) :
    Monotone (dyadicGrid hT N) := fun j k hjk ↦ by
  change min T ((j : ℝ) * T / ((2 ^ N : ℕ) : ℝ)) ≤ min T ((k : ℝ) * T / ((2 ^ N : ℕ) : ℝ))
  exact min_le_min_left T (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hT.le) (by positivity))

private lemma coe_dyadicGrid_of_le {T : ℝ} (hT : 0 < T) (N : ℕ) {k : ℕ} (hk : k ≤ 2 ^ N) :
    (dyadicGrid hT N k : ℝ) = (k : ℝ) * T / ((2 ^ N : ℕ) : ℝ) := by
  dsimp [dyadicGrid]
  refine min_eq_right ?_
  rw [div_le_iff₀ (by positivity), mul_comm T]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hT.le

private lemma dyadicGrid_end {T : ℝ} (hT : 0 < T) (N : ℕ) :
    dyadicGrid hT N (2 ^ N) = ⟨T, hT.le, le_rfl⟩ := Subtype.ext <| by
  rw [coe_dyadicGrid_of_le hT N le_rfl, mul_div_cancel_left₀ T (by positivity)]

private lemma sub_coe_dyadicGrid {T : ℝ} (hT : 0 < T) (N : ℕ) {k : ℕ} (hk : k ≤ 2 ^ N) :
    T - (dyadicGrid hT N k : ℝ) = (dyadicGrid hT N (2 ^ N - k) : ℝ) := by
  rw [coe_dyadicGrid_of_le hT N hk, coe_dyadicGrid_of_le hT N (Nat.sub_le _ _),
    Nat.cast_sub hk]
  have hpos : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma continuous_timeIntegral_sq [Countable S] {T : ℝ} (hT : 0 < T)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (X : SkorokhodIcc T (S → Bool)) :
    Continuous (fun t : Set.Icc (0 : ℝ) T ↦
      (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hf
  refine (Metric.continuous_iff.mpr fun t ε hε ↦ ?_).pow 2
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun u hu ↦ ?_⟩
  rw [Real.dist_eq]
  have hsub : (∫ s in (0 : ℝ)..(u : ℝ), f (X (clampTimeIcc hT.le s))) -
      (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) =
      ∫ s in (t : ℝ)..(u : ℝ), f (X (clampTimeIcc hT.le s)) := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_clampTimeIcc hT hf X 0 (t : ℝ))
      (intervalIntegrable_comp_clampTimeIcc hT hf X (t : ℝ) (u : ℝ))
    linarith
  rw [hsub]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := (t : ℝ))
    (b := (u : ℝ)) (f := fun s ↦ f (X (clampTimeIcc hT.le s)))
    fun s _ ↦ by simpa [Real.norm_eq_abs] using hM _
  rw [Real.norm_eq_abs] at hbd
  have hdist : |(u : ℝ) - (t : ℝ)| < ε / (M + 1) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hu
  calc |∫ s in (t : ℝ)..(u : ℝ), f (X (clampTimeIcc hT.le s))|
      ≤ M * |(u : ℝ) - (t : ℝ)| := hbd
    _ ≤ (M + 1) * |(u : ℝ) - (t : ℝ)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma tendsto_sup_dyadicGrid_iSup [Countable S] {T : ℝ} (hT : 0 < T)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (X : SkorokhodIcc T (S → Bool)) :
    Tendsto (fun N : ℕ ↦ Finset.sup' (Finset.range (2 ^ N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2))
      atTop
      (𝓝 (⨆ t : Set.Icc (0 : ℝ) T,
        (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)) := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  let φ (t : Set.Icc (0 : ℝ) T) : ℝ :=
    (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2
  have hφ : Continuous φ := continuous_timeIntegral_sq hT hf X
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) T)).Nonempty := ⟨⟨0, le_rfl, hT.le⟩, Set.mem_univ _⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn hne hφ.continuousOn
  have hbdd : BddAbove (Set.range φ) := ⟨φ t₀, by rintro _ ⟨t, rfl⟩; exact ht₀ (Set.mem_univ t)⟩
  have hsup_eq : (⨆ t : Set.Icc (0 : ℝ) T, φ t) = φ t₀ :=
    le_antisymm (ciSup_le fun t ↦ ht₀ (Set.mem_univ t)) (le_ciSup hbdd t₀)
  let kN (N : ℕ) : ℕ := ⌊(t₀ : ℝ) * ((2 ^ N : ℕ) : ℝ) / T⌋₊
  have hkN_le : ∀ N : ℕ, kN N ≤ 2 ^ N := fun N ↦ Nat.floor_le_of_le <| by
    rw [div_le_iff₀ hT, mul_comm (t₀ : ℝ)]
    exact mul_le_mul_of_nonneg_left t₀.2.2 (by positivity)
  have hgrid_tend : Tendsto (fun N ↦ dyadicGrid hT N (kN N)) atTop (𝓝 t₀) := by
    refine tendsto_subtype_rng.mpr ?_
    have hhi : Tendsto (fun _ : ℕ ↦ (t₀ : ℝ)) atTop (𝓝 (t₀ : ℝ)) := tendsto_const_nhds
    have hlo : Tendsto (fun N : ℕ ↦ (t₀ : ℝ) - T / ((2 ^ N : ℕ) : ℝ)) atTop (𝓝 (t₀ : ℝ)) := by
      have hpow : Tendsto (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun N ↦ ?_) (fun N ↦ ?_)
    · rw [coe_dyadicGrid_of_le hT N (hkN_le N)]
      have hlt := Nat.lt_floor_add_one ((t₀ : ℝ) * ((2 ^ N : ℕ) : ℝ) / T)
      have h2pos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
      rw [sub_le_iff_le_add, ← add_div]
      calc (t₀ : ℝ) = ((t₀ : ℝ) * ((2 ^ N : ℕ) : ℝ) / T) * T / ((2 ^ N : ℕ) : ℝ) := by
              field_simp
        _ ≤ (((kN N : ℝ) + 1) * T) / ((2 ^ N : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le hT.le) h2pos.le
        _ = ((kN N : ℝ) * T + T) / ((2 ^ N : ℕ) : ℝ) := by ring
    · rw [coe_dyadicGrid_of_le hT N (hkN_le N), div_le_iff₀ (by positivity)]
      have hfl : (kN N : ℝ) ≤ (t₀ : ℝ) * ((2 ^ N : ℕ) : ℝ) / T :=
        Nat.floor_le (div_nonneg (mul_nonneg t₀.2.1 (by positivity)) hT.le)
      calc (kN N : ℝ) * T ≤ ((t₀ : ℝ) * ((2 ^ N : ℕ) : ℝ) / T) * T :=
            mul_le_mul_of_nonneg_right hfl hT.le
        _ = (t₀ : ℝ) * ((2 ^ N : ℕ) : ℝ) := div_mul_cancel₀ _ hT.ne'
  rw [hsup_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hφ.continuousAt.tendsto.comp hgrid_tend)
    tendsto_const_nhds (fun N ↦ Finset.le_sup' (f := fun k ↦ φ (dyadicGrid hT N k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkN_le N))))
    (fun N ↦ Finset.sup'_le _ _ fun k _ ↦ ht₀ (Set.mem_univ _))

private lemma measurable_sup_dyadicGrid_sq [Countable S] {T : ℝ} (hT : 0 < T)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (N : ℕ) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦
      Finset.sup' (Finset.range (2 ^ N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)) := by
  let ℱ := canonicalConfigFiltration (S := S) hT
  exact measurable_finset_sup' (α := SkorokhodIcc T (S → Bool))
    (Finset.range (2 ^ N + 1)) Finset.nonempty_range_add_one
    (fun k (X : SkorokhodIcc T (S → Bool)) ↦
      (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)
    fun k _ ↦ (((stronglyMeasurable_integral_config_of_filtration hT (ℱ := ℱ) (fun _ ↦ rfl) hf
      (dyadicGrid hT N k)).mono (ℱ.le _)).measurable).pow_const 2

private lemma measurable_iSup_timeIntegral_sq [Countable S] {T : ℝ} (hT : 0 < T)
    {f : (S → Bool) → ℝ} (hf : Continuous f) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦
      ⨆ t : Set.Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) :=
  measurable_of_tendsto_metrizable (measurable_sup_dyadicGrid_sq hT hf)
    (tendsto_pi_nhds.mpr fun X ↦ tendsto_sup_dyadicGrid_iSup hT hf X)

private lemma sq_add_add_le_ten_weights (a b₁ b₂ : ℝ) :
    (a + b₁ + b₂) ^ 2 ≤ 10 * a ^ 2 + (10 / 3 : ℝ) * b₁ ^ 2 + (5 / 3 : ℝ) * b₂ ^ 2 := by
  have h : 10 * a ^ 2 + (10 / 3 : ℝ) * b₁ ^ 2 + (5 / 3 : ℝ) * b₂ ^ 2 - (a + b₁ + b₂) ^ 2 =
      (3 * a - (b₁ + b₂) / 3) ^ 2 + (5 / 9 : ℝ) * (2 * b₁ - b₂) ^ 2 := by ring
  nlinarith [sq_nonneg (3 * a - (b₁ + b₂) / 3), sq_nonneg (2 * b₁ - b₂)]

private lemma exists_monotone_exhaustion [Countable S] :
    ∃ F : ℕ → Finset S, Monotone F ∧ ∀ x : S, ∃ n, x ∈ F n := by
  classical
  by_cases hne : Nonempty S
  · obtain ⟨e, he⟩ := exists_surjective_nat S
    refine ⟨fun n ↦ (Finset.range (n + 1)).image e,
      fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)),
      fun x ↦ ?_⟩
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self n))⟩
  · exact ⟨fun _ ↦ ∅, monotone_const, fun x ↦ False.elim (hne ⟨x⟩)⟩

private lemma abs_exclusionDriftWeight_le_of_le {c c' : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) (hc' : IsSymmetricExclusionRate c')
    (hle : ∀ x y, c' x y ≤ c x y) {w : S → ℝ} (hw : Summable w) (x : S) :
    |exclusionDriftWeight c' w x| ≤ ∑' y : S, c x y * |w y - w x| := by
  have hprod := summable_prod_rate_mul_abs_sub hc hw
  rw [exclusionDriftWeight_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_rate_mul_sub hc' hw x).norm).trans
    (Summable.tsum_le_tsum (fun y ↦ ?_) (summable_rate_mul_sub hc' hw x).norm (hprod.prod_factor x))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc'.nonneg x y)]
  exact mul_le_mul_of_nonneg_right (hle x y) (abs_nonneg _)

private lemma abs_exclusionDynkinMartingale_le_uniform {T : ℝ} (hT : 0 < T)
    {c c' : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (hc' : IsSymmetricExclusionRate c')
    (hle : ∀ x y, c' x y ≤ c x y) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (t : Set.Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    |exclusionDynkinMartingale hT.le c' b w t X| ≤
      2 * ((1 + |b|) * ∑' x, |w x|) +
        T * ((1 + |b|) * ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1|) := by
  have hprod := summable_prod_rate_mul_abs_sub hc hw
  have hdrift := summable_exclusionDriftWeight hc' hw
  rw [exclusionDynkinMartingale_def, intervalIntegral.integral_of_le t.2.1]
  have h1 : |exclusionField b w (X t) - exclusionField b w (X ⟨0, le_rfl, hT.le⟩)| ≤
      2 * ((1 + |b|) * ∑' x, |w x|) := by
    have ha := abs_exclusionField_le (b := b) hw (X t)
    have hb := abs_exclusionField_le (b := b) hw (X ⟨0, le_rfl, hT.le⟩)
    exact (abs_sub _ _).trans (by linarith)
  have hrow : ∑' x : S, |exclusionDriftWeight c' w x| ≤
      ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1| :=
    (Summable.tsum_le_tsum (abs_exclusionDriftWeight_le_of_le hc hc' hle hw) hdrift.abs
      hprod.prod).trans_eq (hprod.tsum_prod' fun x ↦ hprod.prod_factor x).symm
  have h2 : |∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
        exclusionField b (exclusionDriftWeight c' w) (X (clampTimeIcc hT.le s))| ≤
      T * ((1 + |b|) * ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1|) := by
    have hb := abs_integral_Ioc_le t.2.1 fun s ↦
      (abs_exclusionField_le (b := b) hdrift (X (clampTimeIcc hT.le s))).trans
        (mul_le_mul_of_nonneg_left hrow (by positivity))
    rw [sub_zero] at hb
    refine hb.trans ?_
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (by positivity)
      (tsum_nonneg fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _)))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma abs_exclusionQuadVar_le_uniform {T : ℝ} (hT : 0 < T)
    {c c' : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (hc' : IsSymmetricExclusionRate c')
    (hle : ∀ x y, c' x y ≤ c x y) {w : S → ℝ} (hw : Summable w)
    (t : Set.Icc (0 : ℝ) T) (X : SkorokhodIcc T (S → Bool)) :
    |exclusionQuadVar hT.le c' w t X| ≤
      T * ((1 / 2 : ℝ) * ∑' p : S × S, c p.1 p.2 * (w p.2 - w p.1) ^ 2) := by
  have hw2 := summable_sq_of_summable hw
  have hprod := summable_prod_rate_mul_sub_sq hc hw2
  have hprod' := summable_prod_rate_mul_sub_sq hc' hw2
  rw [abs_of_nonneg (exclusionQuadVar_nonneg hT.le hc'.nonneg w t X), exclusionQuadVar_def,
    intervalIntegral.integral_of_le t.2.1]
  have hpt : ∀ s : ℝ, |exclusionCarreDuChamp c' w (X (clampTimeIcc hT.le s))| ≤
      (1 / 2 : ℝ) * ∑' p : S × S, c p.1 p.2 * (w p.2 - w p.1) ^ 2 := fun s ↦ by
    rw [abs_of_nonneg (exclusionCarreDuChamp_nonneg hc'.nonneg w _)]
    refine (exclusionCarreDuChamp_le hc' hw2 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← hprod'.tsum_prod' fun x ↦ hprod'.prod_factor x]
    exact Summable.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_right (hle p.1 p.2) (sq_nonneg _))
      hprod' hprod
  have hb := abs_integral_Ioc_le t.2.1 hpt
  rw [sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ exclusionCarreDuChamp_nonneg hc'.nonneg w _)]
    at hb
  refine hb.trans ?_
  rw [mul_comm T]
  exact mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (by norm_num)
    (tsum_nonneg fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _)))

private lemma truncRate_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    (x y : S) : truncRate c F x y ≤ c x y := by
  classical
  by_cases h : x ∈ F ∧ y ∈ F <;> simp [truncRate_def, h, hc.nonneg x y]

private lemma martingale_of_setIntegral_eq' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [Preorder ι] {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}
    (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hset : ∀ i j, i ≤ j → ∀ A, MeasurableSet[ℱ i] A → ∫ ω in A, f i ω ∂μ = ∫ ω in A, f j ω ∂μ) :
    Martingale f ℱ μ :=
  ⟨hadp, fun i j hij ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hint j)
    (fun _ _ _ ↦ (hint i).integrableOn) (fun A hA _ ↦ hset i j hij A hA)
    (hadp i).aestronglyMeasurable).symm⟩

/-! ### Part 1: Finite-Volume Kipnis–Varadhan Inequality via Lyons–Zheng Decomposition -/

private lemma abs_truncDynkinMartingale_le' {T : ℝ} (hT : 0 < T) (c : S → S → ℝ) (F : Finset S)
    {u : (S → Bool) → ℝ} (hu : Continuous u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t X, |truncDynkinMartingale hT.le c F u t X| ≤ B := by
  obtain ⟨Mu, hMu0, hMu⟩ := exists_abs_le_of_continuous hu
  obtain ⟨MLu, hMLu0, hMLu⟩ := exists_abs_le_of_continuous (continuous_truncExclusionGen c F hu)
  refine ⟨2 * Mu + MLu * T, by positivity, fun t X ↦ ?_⟩
  rw [truncDynkinMartingale_def, intervalIntegral.integral_of_le t.2.1]
  have h1 : |u (X t) - u (X ⟨0, le_rfl, hT.le⟩)| ≤ 2 * Mu :=
    (abs_sub _ _).trans (by linarith [hMu (X t), hMu (X ⟨0, le_rfl, hT.le⟩)])
  have h2 : |∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
      truncExclusionGen c F u (X (clampTimeIcc hT.le s))| ≤ MLu * T :=
    (abs_integral_Ioc_le t.2.1 fun _ ↦ hMLu _).trans
      (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMLu0)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma integral_truncDynkinMartingale_sq_eq [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {u : (S → Bool) → ℝ} (hu : Continuous u) :
    ∫ X, (truncDynkinMartingale hT.le c F u ⟨T, hT.le, le_rfl⟩ X) ^ 2
        ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure =
      2 * T * exclusionDirichletForm (truncRate c F) b u := by
  let P := (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure
  let ℱ := canonicalConfigFiltration (S := S) hT
  let M := truncDynkinMartingale hT.le c F u
  let Q := truncQuadVar hT.le c F u
  let z0 : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let zT : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have hΓu := continuous_truncExclusionCarreDuChamp c F hu
  have hM := martingale_truncDynkinMartingale hT b hc F (ℱ := ℱ) (fun _ ↦ rfl) hu
  have hMQ :=
    martingale_truncDynkinMartingale_sq_sub_truncQuadVar hT b hc F (ℱ := ℱ) (fun _ ↦ rfl) hu
  obtain ⟨Mu, _, hMu⟩ := exists_abs_le_of_continuous hu
  obtain ⟨BM, _, hBM⟩ := abs_truncDynkinMartingale_le' hT c F hu
  obtain ⟨MΓ, hMΓ0, hMΓ⟩ := exists_abs_le_of_continuous hΓu
  have hmart_eq : ∫ X in Set.univ, ((M z0 X) ^ 2 - Q z0 X) ∂P =
      ∫ X in Set.univ, ((M zT X) ^ 2 - Q zT X) ∂P :=
    hMQ.setIntegral_eq (show z0 ≤ zT from hT.le) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hmart_eq
  have hzero : ∀ X, (M z0 X) ^ 2 - Q z0 X = 0 := fun X ↦ by
    simp [M, Q, z0, truncDynkinMartingale_def, truncQuadVar_def]
  simp_rw [hzero, integral_zero] at hmart_eq
  have hM2_int : Integrable (fun X ↦ (M zT X) ^ 2) P :=
    integrable_sq_of_abs_le ((hM.stronglyAdapted zT).mono (ℱ.le zT)).aestronglyMeasurable (hBM zT)
  have hQ_eq : Q zT = fun X ↦ ∫ s in (0 : ℝ)..(zT : ℝ),
      truncExclusionCarreDuChamp c F u (X (clampTimeIcc hT.le s)) :=
    funext (truncQuadVar_def hT.le c F u zT)
  have hQ_int : Integrable (Q zT) P := by
    rw [hQ_eq]
    exact integrable_of_abs_le (C := MΓ * T)
      ((stronglyMeasurable_integral_config_of_filtration hT (ℱ := ℱ) (fun _ ↦ rfl) hΓu zT).mono
        (ℱ.le zT)).aestronglyMeasurable fun X ↦ by
          rw [intervalIntegral.integral_of_le hT.le]
          simpa [sub_zero] using abs_integral_Ioc_le hT.le fun _ ↦ hMΓ _
  rw [integral_sub hM2_int hQ_int] at hmart_eq
  have hEQ : ∫ X, Q zT X ∂P = 2 * T * exclusionDirichletForm (truncRate c F) b u := by
    rw [hQ_eq, integral_timeIntegral_exclusionGraphicalLaw hT b (truncRate c F) hΓu,
      integral_truncExclusionCarreDuChamp_eq_two_mul_dirichletForm c F b
        (memLp_of_abs_le hu.measurable.aestronglyMeasurable hMu)]
    ring
  linarith

private lemma ae_lyonsZheng_dyadicGrid_bound [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (N : ℕ) :
    ∀ᵐ X ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure,
      Finset.sup' (Finset.range (2 ^ N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) ≤
      10 * ((1 / T) * ∫ s in (0 : ℝ)..T,
          |truncExclusionResolvent c F (1 / T) f (X (clampTimeIcc hT.le s))|) ^ 2 +
        (10 / 3 : ℝ) * ((1 / 2 : ℝ) * Finset.sup' (Finset.range (2 ^ N + 1))
          Finset.nonempty_range_add_one (fun j ↦
            |truncDynkinMartingale hT.le c F (truncExclusionResolvent c F (1 / T) f)
              (dyadicGrid hT N j) X|)) ^ 2 +
        (5 / 3 : ℝ) * (Finset.sup' (Finset.range (2 ^ N + 1))
          Finset.nonempty_range_add_one (fun j ↦
            |truncDynkinMartingale hT.le c F (truncExclusionResolvent c F (1 / T) f)
              (dyadicGrid hT N j) (SkorokhodIcc.timeRevConfig hT X)|)) ^ 2 := by
  let lam : ℝ := 1 / T
  have hlam : 0 < lam := one_div_pos.mpr hT
  let u : (S → Bool) → ℝ := truncExclusionResolvent c F lam f
  have hu : Continuous u := continuous_truncExclusionResolvent hc F hlam hf
  have hLu : Continuous (truncExclusionGen c F u) := continuous_truncExclusionGen c F hu
  let M := truncDynkinMartingale hT.le c F u
  let z0 : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let zT : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  let K := 2 ^ N
  let g := dyadicGrid hT N
  let A (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    lam * ∫ s in (0 : ℝ)..T, |u (X (clampTimeIcc hT.le s))|
  let B₁ (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    (1 / 2 : ℝ) * Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j ↦ |M (g j) X|)
  let B₂ (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j ↦ |M (g j) (SkorokhodIcc.timeRevConfig hT X)|)
  have hae_rev : ∀ᵐ X ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure,
      ∀ k ∈ Finset.range (K + 1), SkorokhodIcc.timeRevConfig hT X (g (K - k)) = X (g k) := by
    have hall := ae_all_iff.mpr fun k : Fin (K + 1) ↦
      ae_timeRevConfig_apply_exclusionGraphicalLaw hT b hc F (g (K - k.1))
    filter_upwards [hall] with X hX k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrev := hX ⟨k, Finset.mem_range.mp hk⟩
    have hsub : (⟨T - (g (K - k) : ℝ), sub_nonneg.mpr (g (K - k)).2.2,
        sub_le_self T (g (K - k)).2.1⟩ : Set.Icc (0 : ℝ) T) = g k := Subtype.ext <| by
      change T - (g (K - k) : ℝ) = (g k : ℝ)
      rw [sub_coe_dyadicGrid hT N (Nat.sub_le K k), Nat.sub_sub_self hk_le]
    rwa [hsub] at hrev
  filter_upwards [hae_rev] with X hX
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrev_k : SkorokhodIcc.timeRevConfig hT X (g (K - k)) = X (g k) := hX k hk
  have hrev_end : SkorokhodIcc.timeRevConfig hT X zT = X z0 :=
    SkorokhodIcc.timeRevConfig_end hT X
  have hLZ : ∫ s in (0 : ℝ)..(g k : ℝ), f (X (clampTimeIcc hT.le s)) =
      lam * (∫ s in (0 : ℝ)..(g k : ℝ), u (X (clampTimeIcc hT.le s))) +
        (1 / 2 : ℝ) * M (g k) X +
        (1 / 2 : ℝ) * (M zT (SkorokhodIcc.timeRevConfig hT X) -
          M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X)) := by
    have hf_eq : (fun s ↦ f (X (clampTimeIcc hT.le s))) = fun s ↦
        lam * u (X (clampTimeIcc hT.le s)) -
          truncExclusionGen c F u (X (clampTimeIcc hT.le s)) := by
      ext s; exact (truncExclusionResolvent_eq hc F hlam f _).symm
    rw [hf_eq, intervalIntegral.integral_sub
      ((intervalIntegrable_comp_clampTimeIcc hT hu X 0 (g k : ℝ)).const_mul lam)
      (intervalIntegrable_comp_clampTimeIcc hT hLu X 0 (g k : ℝ)),
      intervalIntegral.integral_const_mul]
    have hM_rev_sub : M zT (SkorokhodIcc.timeRevConfig hT X) -
        M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X) =
        u (X z0) - u (X (g k)) -
          ∫ s in (0 : ℝ)..(g k : ℝ), truncExclusionGen c F u (X (clampTimeIcc hT.le s)) := by
      simp only [M, truncDynkinMartingale_def]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_comp_clampTimeIcc hT hLu (SkorokhodIcc.timeRevConfig hT X)
          0 (g (K - k) : ℝ))
        (intervalIntegrable_comp_clampTimeIcc hT hLu (SkorokhodIcc.timeRevConfig hT X)
          (g (K - k) : ℝ) T)
      have hcov := SkorokhodIcc.integral_timeRevConfig_eq hT hLu X (g k)
      rw [sub_coe_dyadicGrid hT N hk_le] at hcov
      rw [hrev_end, hrev_k]; dsimp [zT]; linarith
    have hM_fwd : M (g k) X = u (X (g k)) - u (X z0) -
        ∫ s in (0 : ℝ)..(g k : ℝ), truncExclusionGen c F u (X (clampTimeIcc hT.le s)) :=
      truncDynkinMartingale_def hT.le c F u (g k) X
    linarith
  have hterm1 : |lam * ∫ s in (0 : ℝ)..(g k : ℝ), u (X (clampTimeIcc hT.le s))| ≤ A X := by
    dsimp [A]; rw [abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    rw [intervalIntegral.integral_of_le (g k).2.1, intervalIntegral.integral_of_le hT.le]
    have hnorm : |∫ s in Set.Ioc (0 : ℝ) (g k : ℝ), u (X (clampTimeIcc hT.le s))| ≤
        ∫ s in Set.Ioc (0 : ℝ) (g k : ℝ), |u (X (clampTimeIcc hT.le s))| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun s ↦ u (X (clampTimeIcc hT.le s)))
    exact hnorm.trans (setIntegral_mono_set
      (intervalIntegrable_comp_clampTimeIcc hT hu.abs X 0 T |>.1)
      (ae_of_all _ fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right (g k).2.2)))
  have hterm2 : |(1 / 2 : ℝ) * M (g k) X| ≤ B₁ X := by
    dsimp [B₁]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun j ↦ |M (g j) X|) hk) (by norm_num)
  have hterm3 : |(1 / 2 : ℝ) * (M zT (SkorokhodIcc.timeRevConfig hT X) -
      M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X))| ≤ B₂ X := by
    dsimp [B₂]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    have h1 : |M zT (SkorokhodIcc.timeRevConfig hT X)| ≤
        Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun j ↦ |M (g j) (SkorokhodIcc.timeRevConfig hT X)|) := by
      rw [show zT = g K from (dyadicGrid_end hT N).symm]
      exact Finset.le_sup' (f := fun j ↦ |M (g j) (SkorokhodIcc.timeRevConfig hT X)|)
        (Finset.mem_range.mpr (Nat.lt_succ_self K))
    have h2 : |M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X)| ≤
        Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun j ↦ |M (g j) (SkorokhodIcc.timeRevConfig hT X)|) :=
      Finset.le_sup' (f := fun j ↦ |M (g j) (SkorokhodIcc.timeRevConfig hT X)|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le K k)))
    linarith [abs_sub (M zT (SkorokhodIcc.timeRevConfig hT X))
      (M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X))]
  rw [hLZ]
  have habs : |lam * (∫ s in (0 : ℝ)..(g k : ℝ), u (X (clampTimeIcc hT.le s))) +
        (1 / 2 : ℝ) * M (g k) X +
        (1 / 2 : ℝ) * (M zT (SkorokhodIcc.timeRevConfig hT X) -
          M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X))| ≤ A X + B₁ X + B₂ X := by
    linarith [abs_add_le (lam * (∫ s in (0 : ℝ)..(g k : ℝ), u (X (clampTimeIcc hT.le s))) +
        (1 / 2 : ℝ) * M (g k) X)
        ((1 / 2 : ℝ) * (M zT (SkorokhodIcc.timeRevConfig hT X) -
          M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X))),
      abs_add_le (lam * (∫ s in (0 : ℝ)..(g k : ℝ), u (X (clampTimeIcc hT.le s))))
        ((1 / 2 : ℝ) * M (g k) X)]
  have hsq_le : (lam * (∫ s in (0 : ℝ)..(g k : ℝ), u (X (clampTimeIcc hT.le s))) +
        (1 / 2 : ℝ) * M (g k) X +
        (1 / 2 : ℝ) * (M zT (SkorokhodIcc.timeRevConfig hT X) -
          M (g (K - k)) (SkorokhodIcc.timeRevConfig hT X))) ^ 2 ≤ (A X + B₁ X + B₂ X) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hsq_le.trans (sq_add_add_le_ten_weights (A X) (B₁ X) (B₂ X))

private lemma integral_sup_dyadicGrid_sq_le_truncRate [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (N : ℕ) :
    ∫ X, Finset.sup' (Finset.range (2 ^ N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ),
          f (X (clampTimeIcc hT.le s))) ^ 2)
        ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure ≤
      20 * T * ∫ η, f η * truncExclusionResolvent c F (1 / T) f η ∂bernoulliHomMeasure S b := by
  let lam : ℝ := 1 / T
  have hlam : 0 < lam := one_div_pos.mpr hT
  let u : (S → Bool) → ℝ := truncExclusionResolvent c F lam f
  have hu : Continuous u := continuous_truncExclusionResolvent hc F hlam hf
  let cF := truncRate c F
  let P := (exclusionGraphicalLaw hT b cF).toMeasure
  let ν := bernoulliHomMeasure S b
  let ℱ := canonicalConfigFiltration (S := S) hT
  let M := truncDynkinMartingale hT.le c F u
  let zT : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  let K := 2 ^ N
  let g := dyadicGrid hT N
  have hM : Martingale M ℱ P := martingale_truncDynkinMartingale hT b hc F (fun _ ↦ rfl) hu
  obtain ⟨Mf, hMf0, hMf⟩ := exists_abs_le_of_continuous hf
  obtain ⟨Mu, _, hMu⟩ := exists_abs_le_of_continuous hu
  obtain ⟨BM, _, hBM⟩ := abs_truncDynkinMartingale_le' hT c F hu
  have hM2_eq : ∫ X, (M zT X) ^ 2 ∂P = 2 * T * exclusionDirichletForm cF b u :=
    integral_truncDynkinMartingale_sq_eq hT b hc F hu
  have hM_memLp2 : MemLp (M zT) 2 P :=
    memLp_of_abs_le ((hM.stronglyAdapted zT).mono (ℱ.le zT)).aestronglyMeasurable (hBM zT)
  let A (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    lam * ∫ s in (0 : ℝ)..T, |u (X (clampTimeIcc hT.le s))|
  have hA_meas : Measurable A :=
    measurable_const.mul ((stronglyMeasurable_integral_config_of_filtration hT (ℱ := ℱ)
      (fun _ ↦ rfl) hu.abs zT).mono (ℱ.le zT)).measurable
  have hA_bd : ∀ X, |A X| ≤ lam * (Mu * T) := fun X ↦ by
    dsimp [A]; rw [intervalIntegral.integral_of_le hT.le, abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    simpa [sub_zero] using abs_integral_Ioc_le hT.le fun s ↦ by
      simpa [abs_abs] using hMu (X (clampTimeIcc hT.le s))
  have hA2_int : Integrable (fun X ↦ (A X) ^ 2) P :=
    integrable_sq_of_abs_le hA_meas.aestronglyMeasurable hA_bd
  have hA2_le : ∫ X, (A X) ^ 2 ∂P ≤ T * (lam * ∫ η, (u η) ^ 2 ∂ν) := by
    have hpt : ∀ X, (A X) ^ 2 ≤
        lam ^ 2 * T * ∫ s in (0 : ℝ)..T, (u (X (clampTimeIcc hT.le s))) ^ 2 := fun X ↦ by
      dsimp [A]
      rw [mul_pow, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      have hcs := sq_integral_Ioc_le_mul_integral_sq hT
        (intervalIntegrable_comp_clampTimeIcc hT hu.abs X 0 T |>.1)
        (intervalIntegrable_comp_clampTimeIcc hT (hu.abs.pow 2) X 0 T |>.1)
      have hsq : (fun s ↦ |u (X (clampTimeIcc hT.le s))| ^ 2) =
          fun s ↦ (u (X (clampTimeIcc hT.le s))) ^ 2 := by ext s; exact sq_abs _
      rw [hsq] at hcs
      calc lam ^ 2 * (∫ s in Set.Ioc (0 : ℝ) T, |u (X (clampTimeIcc hT.le s))|) ^ 2
          ≤ lam ^ 2 * (T * ∫ s in Set.Ioc (0 : ℝ) T, (u (X (clampTimeIcc hT.le s))) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = lam ^ 2 * T * ∫ s in Set.Ioc (0 : ℝ) T, (u (X (clampTimeIcc hT.le s))) ^ 2 := by ring
    have hu2_cont : Continuous (fun η ↦ (u η) ^ 2) := hu.pow 2
    have hrhs_int : Integrable (fun X ↦ lam ^ 2 * T *
        ∫ s in (0 : ℝ)..T, (u (X (clampTimeIcc hT.le s))) ^ 2) P :=
      (integrable_of_abs_le (C := Mu ^ 2 * T)
        ((stronglyMeasurable_integral_config_of_filtration hT (ℱ := ℱ) (fun _ ↦ rfl) hu2_cont
          zT).mono (ℱ.le zT)).aestronglyMeasurable fun X ↦ by
            rw [intervalIntegral.integral_of_le hT.le]
            simpa [sub_zero] using abs_integral_Ioc_le (M := Mu ^ 2) hT.le fun s ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMu _) 2).const_mul _
    refine (integral_mono hA2_int hrhs_int hpt).trans_eq ?_
    rw [integral_const_mul,
      integral_timeIntegral_exclusionGraphicalLaw (g := fun η ↦ (u η) ^ 2) hT b cF hu2_cont]
    dsimp [lam, ν]; field_simp
  let B₁ (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    (1 / 2 : ℝ) * Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j ↦ |M (g j) X|)
  let B₂ (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j ↦ |M (g j) (SkorokhodIcc.timeRevConfig hT X)|)
  have hsupM_meas : Measurable (fun X : SkorokhodIcc T (S → Bool) ↦
      Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
        (fun j ↦ |M (g j) X|)) :=
    measurable_finset_sup' (α := SkorokhodIcc T (S → Bool))
      (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j (X : SkorokhodIcc T (S → Bool)) ↦ |M (g j) X|) fun j _ ↦
        continuous_abs.measurable.comp ((hM.stronglyAdapted (g j)).mono (ℱ.le _)).measurable
  have hsupM_bd : ∀ X, |Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j ↦ |M (g j) X|)| ≤ BM := fun X ↦ by
    rw [abs_of_nonneg ((abs_nonneg (M (g 0) X)).trans
      (Finset.le_sup' (f := fun j ↦ |M (g j) X|) (Finset.mem_range.mpr (Nat.zero_lt_succ K))))]
    exact Finset.sup'_le _ _ fun j _ ↦ hBM (g j) X
  have hB1_int : Integrable (fun X ↦ (B₁ X) ^ 2) P :=
    integrable_sq_of_abs_le (C := (1 / 2 : ℝ) * BM)
      (measurable_const.mul hsupM_meas).aestronglyMeasurable fun X ↦ by
        dsimp [B₁]; rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (hsupM_bd X) (by norm_num)
  have hB2_meas : Measurable B₂ := hsupM_meas.comp (SkorokhodIcc.measurable_timeRevConfig hT)
  have hB2_int : Integrable (fun X ↦ (B₂ X) ^ 2) P :=
    integrable_sq_of_abs_le (C := BM) hB2_meas.aestronglyMeasurable fun X ↦
      hsupM_bd (SkorokhodIcc.timeRevConfig hT X)
  have hLHS_int : Integrable (fun X ↦
      Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(g k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)) P :=
    integrable_of_abs_le (C := (Mf * T) ^ 2)
      (measurable_sup_dyadicGrid_sq hT hf N).aestronglyMeasurable fun X ↦ by
      rw [abs_of_nonneg ((sq_nonneg _).trans
        (Finset.le_sup' (f := fun k ↦ (∫ s in (0 : ℝ)..(g k : ℝ),
          f (X (clampTimeIcc hT.le s))) ^ 2) (Finset.mem_range.mpr (Nat.zero_lt_succ K))))]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      have hI : |∫ s in (0 : ℝ)..(g k : ℝ), f (X (clampTimeIcc hT.le s))| ≤ Mf * T := by
        rw [intervalIntegral.integral_of_le (g k).2.1]
        exact (abs_integral_Ioc_le (g k).2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (g k).2.2 hMf0)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
  have hdoob : ∫ X, (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun j ↦ |M (g j) X|)) ^ 2 ∂P ≤ 8 * T * exclusionDirichletForm cF b u := by
    have hd := Martingale.integral_sup_grid_sq_le hM (monotone_dyadicGrid hT N) K
      (by rwa [show dyadicGrid hT N K = zT from dyadicGrid_end hT N])
    rw [show dyadicGrid hT N K = zT from dyadicGrid_end hT N, hM2_eq] at hd
    exact hd.trans_eq (by ring)
  have hB1_le : ∫ X, (B₁ X) ^ 2 ∂P ≤ 2 * T * exclusionDirichletForm cF b u := by
    have hrew : (fun X ↦ (B₁ X) ^ 2) = fun X ↦ (1 / 4 : ℝ) *
        (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun j ↦ |M (g j) X|)) ^ 2 := by ext X; dsimp [B₁]; ring
    rw [hrew, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hdoob (by norm_num)).trans_eq (by ring)
  have hB2_le : ∫ X, (B₂ X) ^ 2 ∂P ≤ 8 * T * exclusionDirichletForm cF b u := by
    have hmap : P.map (SkorokhodIcc.timeRevConfig hT) = P :=
      map_timeRevConfig_exclusionGraphicalLaw_truncRate hT b hc F
    have hrew : ∫ X, (B₂ X) ^ 2 ∂P = ∫ X,
        (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun j ↦ |M (g j) X|)) ^ 2 ∂P := by
      have hm := integral_map (μ := P)
        (f := fun X ↦ (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun j ↦ |M (g j) X|)) ^ 2)
        (SkorokhodIcc.measurable_timeRevConfig hT).aemeasurable
        (hsupM_meas.pow_const 2).aestronglyMeasurable
      rw [hmap] at hm
      exact hm.symm
    rw [hrew]; exact hdoob
  have hAB1_int : Integrable (fun X ↦ 10 * (A X) ^ 2 + (10 / 3 : ℝ) * (B₁ X) ^ 2) P :=
    (hA2_int.const_mul 10).add (hB1_int.const_mul (10 / 3 : ℝ))
  have hrhs_int : Integrable (fun X ↦
      10 * (A X) ^ 2 + (10 / 3 : ℝ) * (B₁ X) ^ 2 + (5 / 3 : ℝ) * (B₂ X) ^ 2) P :=
    hAB1_int.add (hB2_int.const_mul (5 / 3 : ℝ))
  have hae_lz : ∀ᵐ X ∂P,
      Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(g k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) ≤
      10 * (A X) ^ 2 + (10 / 3 : ℝ) * (B₁ X) ^ 2 + (5 / 3 : ℝ) * (B₂ X) ^ 2 :=
    ae_lyonsZheng_dyadicGrid_bound hT b hc F hf N
  have hint_le := integral_mono_ae hLHS_int hrhs_int hae_lz
  rw [integral_add hAB1_int (hB2_int.const_mul (5 / 3 : ℝ)),
    integral_add (hA2_int.const_mul 10) (hB1_int.const_mul (10 / 3 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have hE := truncExclusionResolvent_energy_eq hc F b hlam hf
  have hu2_nn : 0 ≤ lam * ∫ η, (u η) ^ 2 ∂ν :=
    mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
  calc ∫ X, Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun k ↦ (∫ s in (0 : ℝ)..(g k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) ∂P
      ≤ 10 * ∫ X, (A X) ^ 2 ∂P + (10 / 3 : ℝ) * ∫ X, (B₁ X) ^ 2 ∂P +
          (5 / 3 : ℝ) * ∫ X, (B₂ X) ^ 2 ∂P := hint_le
    _ ≤ 10 * (T * (lam * ∫ η, (u η) ^ 2 ∂ν)) +
          (10 / 3 : ℝ) * (2 * T * exclusionDirichletForm cF b u) +
          (5 / 3 : ℝ) * (8 * T * exclusionDirichletForm cF b u) := by
        linarith [hA2_le, hB1_le, hB2_le]
    _ ≤ 20 * T * (lam * ∫ η, (u η) ^ 2 ∂ν + exclusionDirichletForm cF b u) := by
        nlinarith [hT, hu2_nn]
    _ = 20 * T * ∫ η, f η * u η ∂ν := by rw [hE]

/-- **Finite-volume Kipnis–Varadhan maximal inequality**: for any continuous observable `f` on
`S → Bool`, finite bond box `F`, and horizon `T > 0`, the second moment of the running maximum of
the time-averaged observable under the stationary finite-volume exclusion law is bounded by
`20 T ⟨f, R^F_{1/T} f⟩_{ν_b}`. Proved via the Lyons–Zheng forward–backward martingale
decomposition and Doob's $L^2$ maximal inequality. -/
theorem integral_iSup_sq_le_truncRate [Countable S] {T : ℝ} (hT : 0 < T) (b : unitInterval)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (F : Finset S)
    {f : (S → Bool) → ℝ} (hf : Continuous f) :
    ∫ X, (⨆ t : Set.Icc (0 : ℝ) T,
        (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)
        ∂(exclusionGraphicalLaw hT b (truncRate c F)).toMeasure ≤
      20 * T * ∫ η, f η * truncExclusionResolvent c F (1 / T) f η ∂bernoulliHomMeasure S b := by
  let P := (exclusionGraphicalLaw hT b (truncRate c F)).toMeasure
  obtain ⟨Mf, hMf0, hMf⟩ := exists_abs_le_of_continuous hf
  have hlim : Tendsto (fun N : ℕ ↦
      ∫ X, Finset.sup' (Finset.range (2 ^ N + 1)) Finset.nonempty_range_add_one
        (fun k ↦ (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) ∂P)
      atTop (𝓝 (∫ X, (⨆ t : Set.Icc (0 : ℝ) T,
        (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Mf * T) ^ 2)
      (fun N ↦ (measurable_sup_dyadicGrid_sq hT hf N).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ ae_of_all _ fun X ↦ ?_)
      (ae_of_all _ fun X ↦ tendsto_sup_dyadicGrid_iSup hT hf X)
    rw [Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans
      (Finset.le_sup' (f := fun k ↦ (∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ),
        f (X (clampTimeIcc hT.le s))) ^ 2) (Finset.mem_range.mpr (Nat.zero_lt_succ _))))]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hI : |∫ s in (0 : ℝ)..(dyadicGrid hT N k : ℝ), f (X (clampTimeIcc hT.le s))| ≤ Mf * T := by
      rw [intervalIntegral.integral_of_le (dyadicGrid hT N k).2.1]
      exact (abs_integral_Ioc_le (dyadicGrid hT N k).2.1 fun _ ↦ hMf _).trans
        (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (dyadicGrid hT N k).2.2 hMf0)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
  exact le_of_tendsto hlim (Eventually.of_forall fun N ↦
    integral_sup_dyadicGrid_sq_le_truncRate hT b hc F hf N)

/-! ### Part 2: Infinite-Volume Martingales, $L^4$ BDG, and Kipnis–Varadhan Inequality -/

private lemma stronglyAdapted_exclusionDynkinMartingale [Countable S] {T : ℝ} (hT : 0 < T)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) :
    StronglyAdapted ℱ (exclusionDynkinMartingale hT.le c b w) := fun t ↦ by
  rw [funext (exclusionDynkinMartingale_def hT.le c b w t)]
  exact (((continuous_exclusionField hw).measurable.comp
      (measurable_eval_of_filtration hℱ le_rfl)).stronglyMeasurable.sub
    ((continuous_exclusionField hw).measurable.comp (measurable_eval_of_filtration hℱ
      (show (⟨0, le_rfl, hT.le⟩ : Set.Icc (0 : ℝ) T) ≤ t from t.2.1))).stronglyMeasurable).sub
    (stronglyMeasurable_integral_config_of_filtration hT hℱ
      (continuous_exclusionField (summable_exclusionDriftWeight hc hw)) t)

private lemma stronglyAdapted_exclusionQuadVar [Countable S] {T : ℝ} (hT : 0 < T)
    {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) {w : S → ℝ} (hw : Summable w)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) :
    StronglyAdapted ℱ (exclusionQuadVar hT.le c w) := fun t ↦ by
  rw [funext (exclusionQuadVar_def hT.le c w t)]
  exact stronglyMeasurable_integral_config_of_filtration hT hℱ
    (continuous_exclusionCarreDuChamp hc (summable_sq_of_summable hw)) t

private lemma tendsto_setIntegral_cylinder_truncRate [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {F : ℕ → Finset S} (hmono : Monotone F) (hexh : ∀ x : S, ∃ n, x ∈ F n)
    {k : ℕ} (r : Fin k → Set.Icc (0 : ℝ) T) (x : Fin k → S) (val : Fin k → Bool)
    {Φn : ℕ → SkorokhodIcc T (S → Bool) → ℝ} {Φ : SkorokhodIcc T (S → Bool) → ℝ}
    (hΦn_meas : ∀ n, Measurable (Φn n)) (hΦ_meas : Measurable Φ)
    {C : ℝ} (hΦn_bd : ∀ n X, |Φn n X| ≤ C)
    (hlim : ∀ (η₀ : S → Bool) {ω : ExclusionClockSample S}, ω ∈ exclusionGoodClocks c →
      Tendsto (fun n ↦ Φn n (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω))) atTop
        (𝓝 (Φ (exclusionGraphicalPath c (η₀, ω))))) :
    Tendsto (fun n ↦ ∫ X in {X | ∀ j, X (r j) (x j) = val j}, Φn n X
        ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
      (𝓝 (∫ X in {X | ∀ j, X (r j) (x j) = val j}, Φ X
        ∂(exclusionGraphicalLaw hT b c).toMeasure)) := by
  let E : Set (SkorokhodIcc T (S → Bool)) := {X | ∀ j, X (r j) (x j) = val j}
  let ℱ := canonicalConfigFiltration (S := S) hT
  have hE : MeasurableSet E := ℱ.le ⟨T, hT.le, le_rfl⟩ E
    (measurableSet_siteCylinder_of_filtration (ℱ := ℱ) (fun _ ↦ rfl) r (fun j ↦ (r j).2.2) x val)
  let μp := (bernoulliHomMeasure S b).prod (exclusionClockMeasure S)
  have hrew_n : ∀ n, ∫ X in E, Φn n X ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure =
      ∫ p, E.indicator (Φn n) (exclusionGraphicalPath (truncRate c (F n)) p) ∂μp := fun n ↦ by
    rw [← integral_indicator hE, exclusionGraphicalLaw_toMeasure,
      integral_map (measurable_exclusionGraphicalPath hT (truncRate c (F n))).aemeasurable
        ((hΦn_meas n).indicator hE).aestronglyMeasurable]
  have hrew : ∫ X in E, Φ X ∂(exclusionGraphicalLaw hT b c).toMeasure =
      ∫ p, E.indicator Φ (exclusionGraphicalPath c p) ∂μp := by
    rw [← integral_indicator hE, exclusionGraphicalLaw_toMeasure,
      integral_map (measurable_exclusionGraphicalPath hT c).aemeasurable
        (hΦ_meas.indicator hE).aestronglyMeasurable]
  change Tendsto (fun n ↦ ∫ X in E, Φn n X
      ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
    (𝓝 (∫ X in E, Φ X ∂(exclusionGraphicalLaw hT b c).toMeasure))
  simp_rw [hrew_n]; rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C 0)
    (fun n ↦ (((hΦn_meas n).indicator hE).comp
      (measurable_exclusionGraphicalPath hT (truncRate c (F n)))).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      by_cases hp : exclusionGraphicalPath (truncRate c (F n)) p ∈ E
      · rw [Set.indicator_of_mem hp]; exact (hΦn_bd n _).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hp, abs_zero]; exact le_max_right _ _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_exclusionGoodClocks hc)]
    with ⟨η₀, ω⟩ hω
  choose Nx hNx using fun j : Fin k ↦
    exists_stabilize_stirBwd_truncRate hmono hexh hω (x j) (T := T)
  let N₀ : ℕ := Finset.univ.sup Nx
  have hev_mem : ∀ n ≥ N₀, (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω) ∈ E ↔
      exclusionGraphicalPath c (η₀, ω) ∈ E) := fun n hn ↦ by
    refine forall_congr' fun j ↦ ?_
    rw [exclusionGraphicalPath_apply (truncRate c (F n)) η₀
        (exclusionGoodClocks_subset_truncRate c (F n) hω),
      exclusionGraphicalPath_apply c η₀ hω,
      hNx j n ((Finset.le_sup (Finset.mem_univ j)).trans hn) (r j : ℝ) (r j).2]
  by_cases hp : exclusionGraphicalPath c (η₀, ω) ∈ E
  · rw [Set.indicator_of_mem hp]
    refine (hlim η₀ hω).congr' (Eventually.mono (eventually_ge_atTop N₀) fun n hn ↦ ?_)
    dsimp only; rw [Set.indicator_of_mem ((hev_mem n hn).mpr hp)]
  · rw [Set.indicator_of_notMem hp]
    refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop N₀) fun n hn ↦ ?_)
    dsimp only; rw [Set.indicator_of_notMem (mt (hev_mem n hn).mp hp)]

/-- **Infinite-volume linear-field Dynkin martingale**: for any summable weight `w`,
`exclusionDynkinMartingale hT.le c (b : ℝ) w` is an `ℱ`-martingale under the infinite-volume
stationary exclusion law `exclusionGraphicalLaw hT b c`. -/
theorem martingale_exclusionDynkinMartingale_exclusionGraphicalLaw [Countable S] {T : ℝ}
    (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {w : S → ℝ} (hw : Summable w) :
    Martingale (exclusionDynkinMartingale hT.le c (b : ℝ) w) ℱ
      (exclusionGraphicalLaw hT b c).toMeasure := by
  let P := (exclusionGraphicalLaw hT b c).toMeasure
  let M := exclusionDynkinMartingale hT.le c (b : ℝ) w
  have hadp := stronglyAdapted_exclusionDynkinMartingale hT hc (b : ℝ) hw hℱ
  let CM : ℝ := 2 * ((1 + |(b : ℝ)|) * ∑' x, |w x|) +
    T * ((1 + |(b : ℝ)|) * ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1|)
  have hint : ∀ t, Integrable (M t) P := fun t ↦
    integrable_of_abs_le ((hadp t).mono (ℱ.le t)).aestronglyMeasurable
      (abs_exclusionDynkinMartingale_le_uniform hT hc hc (fun _ _ ↦ le_rfl) (b : ℝ) hw t)
  refine martingale_of_setIntegral_eq' hadp hint fun s t hst A hA ↦ ?_
  refine setIntegral_eq_of_cylinder_eq hℱ (hint s) (hint t) (fun k r hr x val ↦ ?_) hA
  obtain ⟨F, hmono, hexh⟩ := exists_monotone_exhaustion (S := S)
  have hlim_u : ∀ u : Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ ∫ X in {X | ∀ j, X (r j) (x j) = val j},
          exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w u X
          ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
        (𝓝 (∫ X in {X | ∀ j, X (r j) (x j) = val j}, M u X ∂P)) := fun u ↦
    tendsto_setIntegral_cylinder_truncRate hT b hc hmono hexh r x val
      (fun n ↦ ((stronglyAdapted_exclusionDynkinMartingale hT
        (isSymmetricExclusionRate_truncRate hc (F n)) (b : ℝ) hw hℱ u).mono (ℱ.le u)).measurable)
      ((hadp u).mono (ℱ.le u)).measurable
      (C := CM)
      (fun n X ↦ abs_exclusionDynkinMartingale_le_uniform hT hc
        (isSymmetricExclusionRate_truncRate hc (F n)) (truncRate_le hc (F n)) (b : ℝ) hw u X)
      (fun η₀ {_} hω ↦ tendsto_exclusionDynkinMartingale_truncRate hc hmono hexh hT.le (b : ℝ) hw
        η₀ hω u)
  have heq_n : ∀ n,
      ∫ X in {X | ∀ j, X (r j) (x j) = val j},
          exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w s X
          ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure =
      ∫ X in {X | ∀ j, X (r j) (x j) = val j},
          exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w t X
          ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure := fun n ↦
    (martingale_exclusionDynkinMartingale_truncRate hT b hc (F n) hℱ hw).setIntegral_eq hst
      (measurableSet_siteCylinder_of_filtration hℱ r hr x val)
  exact tendsto_nhds_unique (hlim_u s) ((hlim_u t).congr fun n ↦ (heq_n n).symm)

/-- **Infinite-volume predictable quadratic-variation martingale**: for any summable weight `w`,
`(exclusionDynkinMartingale hT.le c (b : ℝ) w)^2 - exclusionQuadVar hT.le c w` is an
`ℱ`-martingale under `exclusionGraphicalLaw hT b c`. -/
theorem martingale_exclusionDynkinMartingale_sq_sub_quadVar_exclusionGraphicalLaw [Countable S]
    {T : ℝ} (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool)))}
    (hℱ : ∀ t, ℱ t = ⨆ (s : Set.Icc (0 : ℝ) T) (_ : s ≤ t),
      MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance)
    {w : S → ℝ} (hw : Summable w) :
    Martingale (fun t X ↦ (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 2 -
        exclusionQuadVar hT.le c w t X) ℱ
      (exclusionGraphicalLaw hT b c).toMeasure := by
  let P := (exclusionGraphicalLaw hT b c).toMeasure
  let M := exclusionDynkinMartingale hT.le c (b : ℝ) w
  let Q := exclusionQuadVar hT.le c w
  have hadpM := stronglyAdapted_exclusionDynkinMartingale hT hc (b : ℝ) hw hℱ
  have hadpQ := stronglyAdapted_exclusionQuadVar hT hc hw hℱ
  have hadp : StronglyAdapted ℱ (fun t X ↦ (M t X) ^ 2 - Q t X) := fun t ↦
    ((hadpM t).pow 2).sub (hadpQ t)
  let CM : ℝ := 2 * ((1 + |(b : ℝ)|) * ∑' x, |w x|) +
    T * ((1 + |(b : ℝ)|) * ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1|)
  let CQ : ℝ := T * ((1 / 2 : ℝ) * ∑' p : S × S, c p.1 p.2 * (w p.2 - w p.1) ^ 2)
  have hbd_gen : ∀ (c' : S → S → ℝ) (hc' : IsSymmetricExclusionRate c'),
      (∀ x y, c' x y ≤ c x y) → ∀ t X,
      |(exclusionDynkinMartingale hT.le c' (b : ℝ) w t X) ^ 2 -
        exclusionQuadVar hT.le c' w t X| ≤ CM ^ 2 + CQ := fun c' hc' hle t X ↦ by
    have h1 := abs_exclusionDynkinMartingale_le_uniform hT hc hc' hle (b : ℝ) hw t X
    have h2 := abs_exclusionQuadVar_le_uniform hT hc hc' hle hw t X
    have h1sq : |(exclusionDynkinMartingale hT.le c' (b : ℝ) w t X) ^ 2| ≤ CM ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h1, abs_nonneg (exclusionDynkinMartingale hT.le c' (b : ℝ) w t X),
        sq_abs (exclusionDynkinMartingale hT.le c' (b : ℝ) w t X)]
    exact (abs_sub _ _).trans (add_le_add h1sq h2)
  have hint : ∀ t, Integrable (fun X ↦ (M t X) ^ 2 - Q t X) P := fun t ↦
    integrable_of_abs_le ((hadp t).mono (ℱ.le t)).aestronglyMeasurable
      (hbd_gen c hc (fun _ _ ↦ le_rfl) t)
  refine martingale_of_setIntegral_eq' hadp hint fun s t hst A hA ↦ ?_
  refine setIntegral_eq_of_cylinder_eq hℱ (hint s) (hint t) (fun k r hr x val ↦ ?_) hA
  obtain ⟨F, hmono, hexh⟩ := exists_monotone_exhaustion (S := S)
  have hlim_u : ∀ u : Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ ∫ X in {X | ∀ j, X (r j) (x j) = val j},
          ((exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w u X) ^ 2 -
            exclusionQuadVar hT.le (truncRate c (F n)) w u X)
          ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
        (𝓝 (∫ X in {X | ∀ j, X (r j) (x j) = val j}, ((M u X) ^ 2 - Q u X) ∂P)) := fun u ↦
    tendsto_setIntegral_cylinder_truncRate hT b hc hmono hexh r x val
      (fun n ↦ ((((stronglyAdapted_exclusionDynkinMartingale hT
        (isSymmetricExclusionRate_truncRate hc (F n)) (b : ℝ) hw hℱ u).pow 2).sub
        (stronglyAdapted_exclusionQuadVar hT (isSymmetricExclusionRate_truncRate hc (F n)) hw hℱ
          u)).mono (ℱ.le u)).measurable)
      ((hadp u).mono (ℱ.le u)).measurable
      (C := CM ^ 2 + CQ)
      (fun n X ↦ hbd_gen (truncRate c (F n)) (isSymmetricExclusionRate_truncRate hc (F n))
        (truncRate_le hc (F n)) u X)
      (fun η₀ {_} hω ↦
        ((tendsto_exclusionDynkinMartingale_truncRate hc hmono hexh hT.le (b : ℝ) hw
          η₀ hω u).pow 2).sub
          (tendsto_exclusionQuadVar_truncRate hc hmono hexh hT.le hw η₀ hω u))
  have heq_n : ∀ n,
      ∫ X in {X | ∀ j, X (r j) (x j) = val j},
          ((exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w s X) ^ 2 -
            exclusionQuadVar hT.le (truncRate c (F n)) w s X)
          ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure =
      ∫ X in {X | ∀ j, X (r j) (x j) = val j},
          ((exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w t X) ^ 2 -
            exclusionQuadVar hT.le (truncRate c (F n)) w t X)
          ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure := fun n ↦
    (martingale_exclusionDynkinMartingale_sq_sub_quadVar_truncRate hT b hc (F n) hℱ
      hw).setIntegral_eq hst (measurableSet_siteCylinder_of_filtration hℱ r hr x val)
  exact tendsto_nhds_unique (hlim_u s) ((hlim_u t).congr fun n ↦ (heq_n n).symm)

/-- **$L^4$ integrability of the infinite-volume exclusion Dynkin martingale**: for any summable
weight `w`, `exclusionDynkinMartingale hT.le c (b : ℝ) w t` is bounded and hence in $L^4$ under
`exclusionGraphicalLaw hT b c`. -/
theorem memLp_four_exclusionDynkinMartingale_exclusionGraphicalLaw [Countable S] {T : ℝ}
    (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) (t : Set.Icc (0 : ℝ) T) :
    MemLp (exclusionDynkinMartingale hT.le c (b : ℝ) w t) 4
      (exclusionGraphicalLaw hT b c).toMeasure := by
  let ℱ := canonicalConfigFiltration (S := S) hT
  exact memLp_of_abs_le
    (((stronglyAdapted_exclusionDynkinMartingale hT hc (b : ℝ) hw (ℱ := ℱ)
      (fun _ ↦ rfl) t).mono (ℱ.le t)).aestronglyMeasurable)
    (abs_exclusionDynkinMartingale_le_uniform hT hc hc (fun _ _ ↦ le_rfl) (b : ℝ) hw t)

/-- **Infinite-volume pure-jump $L^4$ Burkholder–Davis–Gundy inequality**: obtained by passing to
the limit along a monotone finite-volume exhaustion in
`integral_exclusionDynkinMartingale_pow_four_le_truncRate`. -/
theorem integral_exclusionDynkinMartingale_pow_four_le_exclusionGraphicalLaw [Countable S]
    {T : ℝ} (hT : 0 < T) (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {w : S → ℝ} (hw : Summable w) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |w x| ≤ B)
    (t : Set.Icc (0 : ℝ) T) :
    ∫ X, (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 4
        ∂(exclusionGraphicalLaw hT b c).toMeasure ≤
      256 * ∫ X, (exclusionQuadVar hT.le c w t X) ^ 2
          ∂(exclusionGraphicalLaw hT b c).toMeasure +
        32 * B ^ 2 * ∫ X, exclusionQuadVar hT.le c w t X
          ∂(exclusionGraphicalLaw hT b c).toMeasure := by
  obtain ⟨F, hmono, hexh⟩ := exists_monotone_exhaustion (S := S)
  let ℱ := canonicalConfigFiltration (S := S) hT
  let μp := (bernoulliHomMeasure S b).prod (exclusionClockMeasure S)
  let CM : ℝ := 2 * ((1 + |(b : ℝ)|) * ∑' x, |w x|) +
    T * ((1 + |(b : ℝ)|) * ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1|)
  let CQ : ℝ := T * ((1 / 2 : ℝ) * ∑' p : S × S, c p.1 p.2 * (w p.2 - w p.1) ^ 2)
  have hM_meas : ∀ (c' : S → S → ℝ), IsSymmetricExclusionRate c' →
      Measurable (exclusionDynkinMartingale hT.le c' (b : ℝ) w t) := fun c' hc' ↦
    ((stronglyAdapted_exclusionDynkinMartingale hT hc' (b : ℝ) hw (ℱ := ℱ)
      (fun _ ↦ rfl) t).mono (ℱ.le t)).measurable
  have hQ_meas : ∀ (c' : S → S → ℝ), IsSymmetricExclusionRate c' →
      Measurable (exclusionQuadVar hT.le c' w t) := fun c' hc' ↦
    ((stronglyAdapted_exclusionQuadVar hT hc' hw (ℱ := ℱ)
      (fun _ ↦ rfl) t).mono (ℱ.le t)).measurable
  have hlim_M4 : Tendsto (fun n ↦
      ∫ X, (exclusionDynkinMartingale hT.le (truncRate c (F n)) (b : ℝ) w t X) ^ 4
        ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
      (𝓝 (∫ X, (exclusionDynkinMartingale hT.le c (b : ℝ) w t X) ^ 4
        ∂(exclusionGraphicalLaw hT b c).toMeasure)) := by
    have hrew : ∀ (c' : S → S → ℝ) (hc' : IsSymmetricExclusionRate c'),
        ∫ X, (exclusionDynkinMartingale hT.le c' (b : ℝ) w t X) ^ 4
          ∂(exclusionGraphicalLaw hT b c').toMeasure =
        ∫ p, (exclusionDynkinMartingale hT.le c' (b : ℝ) w t
          (exclusionGraphicalPath c' p)) ^ 4 ∂μp := fun c' hc' ↦ by
      rw [exclusionGraphicalLaw_toMeasure,
        integral_map (measurable_exclusionGraphicalPath hT c').aemeasurable
          ((hM_meas c' hc').pow_const 4).aestronglyMeasurable]
    simp_rw [hrew _ (isSymmetricExclusionRate_truncRate hc _)]; rw [hrew c hc]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ CM ^ 4)
      (fun n ↦ (((hM_meas _ (isSymmetricExclusionRate_truncRate hc (F n))).pow_const 4).comp
        (measurable_exclusionGraphicalPath hT (truncRate c (F n)))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun p ↦ by
        have h1 := abs_exclusionDynkinMartingale_le_uniform hT hc
          (isSymmetricExclusionRate_truncRate hc (F n)) (truncRate_le hc (F n)) (b : ℝ) hw t
          (exclusionGraphicalPath (truncRate c (F n)) p)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 4) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_exclusionGoodClocks hc)]
      with ⟨η₀, ω⟩ hω
    exact (tendsto_exclusionDynkinMartingale_truncRate hc hmono hexh hT.le (b : ℝ) hw η₀ hω t).pow 4
  have hlim_Q2 : Tendsto (fun n ↦
      ∫ X, (exclusionQuadVar hT.le (truncRate c (F n)) w t X) ^ 2
        ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
      (𝓝 (∫ X, (exclusionQuadVar hT.le c w t X) ^ 2
        ∂(exclusionGraphicalLaw hT b c).toMeasure)) := by
    have hrew : ∀ (c' : S → S → ℝ) (hc' : IsSymmetricExclusionRate c'),
        ∫ X, (exclusionQuadVar hT.le c' w t X) ^ 2 ∂(exclusionGraphicalLaw hT b c').toMeasure =
        ∫ p, (exclusionQuadVar hT.le c' w t (exclusionGraphicalPath c' p)) ^ 2 ∂μp :=
      fun c' hc' ↦ by
        rw [exclusionGraphicalLaw_toMeasure,
          integral_map (measurable_exclusionGraphicalPath hT c').aemeasurable
            ((hQ_meas c' hc').pow_const 2).aestronglyMeasurable]
    simp_rw [hrew _ (isSymmetricExclusionRate_truncRate hc _)]; rw [hrew c hc]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ CQ ^ 2)
      (fun n ↦ (((hQ_meas _ (isSymmetricExclusionRate_truncRate hc (F n))).pow_const 2).comp
        (measurable_exclusionGraphicalPath hT (truncRate c (F n)))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun p ↦ by
        have h1 := abs_exclusionQuadVar_le_uniform hT hc
          (isSymmetricExclusionRate_truncRate hc (F n)) (truncRate_le hc (F n)) hw t
          (exclusionGraphicalPath (truncRate c (F n)) p)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_exclusionGoodClocks hc)]
      with ⟨η₀, ω⟩ hω
    exact (tendsto_exclusionQuadVar_truncRate hc hmono hexh hT.le hw η₀ hω t).pow 2
  have hlim_Q1 : Tendsto (fun n ↦
      ∫ X, exclusionQuadVar hT.le (truncRate c (F n)) w t X
        ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
      (𝓝 (∫ X, exclusionQuadVar hT.le c w t X
        ∂(exclusionGraphicalLaw hT b c).toMeasure)) := by
    have hrew : ∀ (c' : S → S → ℝ) (hc' : IsSymmetricExclusionRate c'),
        ∫ X, exclusionQuadVar hT.le c' w t X ∂(exclusionGraphicalLaw hT b c').toMeasure =
        ∫ p, exclusionQuadVar hT.le c' w t (exclusionGraphicalPath c' p) ∂μp :=
      fun c' hc' ↦ by
        rw [exclusionGraphicalLaw_toMeasure,
          integral_map (measurable_exclusionGraphicalPath hT c').aemeasurable
            (hQ_meas c' hc').aestronglyMeasurable]
    simp_rw [hrew _ (isSymmetricExclusionRate_truncRate hc _)]; rw [hrew c hc]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ CQ)
      (fun n ↦ ((hQ_meas _ (isSymmetricExclusionRate_truncRate hc (F n))).comp
        (measurable_exclusionGraphicalPath hT (truncRate c (F n)))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_exclusionQuadVar_le_uniform hT hc
          (isSymmetricExclusionRate_truncRate hc (F n)) (truncRate_le hc (F n)) hw t
          (exclusionGraphicalPath (truncRate c (F n)) p)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_exclusionGoodClocks hc)]
      with ⟨η₀, ω⟩ hω
    exact tendsto_exclusionQuadVar_truncRate hc hmono hexh hT.le hw η₀ hω t
  exact le_of_tendsto_of_tendsto hlim_M4
    ((hlim_Q2.const_mul 256).add (hlim_Q1.const_mul (32 * B ^ 2)))
    (Eventually.of_forall fun n ↦
      integral_exclusionDynkinMartingale_pow_four_le_truncRate hT b hc (F n) hw hB0 hB t)

/-- **Infinite-volume Kipnis–Varadhan maximal inequality**: for any continuous observable `f` on
`S → Bool` satisfying the variational $H^{-1}$ bound `∫ f g dν_b - E_c(g) ≤ B` for every
`g ∈ L²(ν_b)` with finite Dirichlet energy, the second moment of the running maximum of the time
integral of `f` under `exclusionGraphicalLaw hT b c` is bounded by `80 T B`. -/
theorem integral_iSup_sq_le_exclusionGraphicalLaw [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {f : (S → Bool) → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ g : (S → Bool) → ℝ, MemLp g 2 (bernoulliHomMeasure S b) →
      Summable (fun p : S × S ↦ c p.1 p.2 * exclusionBondIntegral b p.1 p.2 g) →
      ∫ η, f η * g η ∂bernoulliHomMeasure S b - exclusionDirichletForm c b g ≤ B) :
    ∫ X, (⨆ t : Set.Icc (0 : ℝ) T,
        (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2)
        ∂(exclusionGraphicalLaw hT b c).toMeasure ≤ 80 * T * B := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  obtain ⟨F, hmono, hexh⟩ := exists_monotone_exhaustion (S := S)
  obtain ⟨Mf, hMf0, hMf⟩ := exists_abs_le_of_continuous hf
  let μp := (bernoulliHomMeasure S b).prod (exclusionClockMeasure S)
  let Ψ (X : SkorokhodIcc T (S → Bool)) : ℝ :=
    ⨆ t : Set.Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2
  have hΨ_meas : Measurable Ψ := measurable_iSup_timeIntegral_sq hT hf
  have hΨ_bd : ∀ X, |Ψ X| ≤ (Mf * T) ^ 2 := fun X ↦ by
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦
        (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) := by
      refine ⟨(Mf * T) ^ 2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hI : |∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))| ≤ Mf * T := by
        rw [intervalIntegral.integral_of_le t.2.1]
        exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMf0)
      nlinarith [hI, abs_nonneg (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))),
        sq_abs (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s)))]
    have hnn : 0 ≤ Ψ X := (sq_nonneg _).trans
      (le_ciSup hbdd (⟨0, le_rfl, hT.le⟩ : Set.Icc (0 : ℝ) T))
    rw [abs_of_nonneg hnn]
    exact ciSup_le fun t ↦ by
      have hI : |∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))| ≤ Mf * T := by
        rw [intervalIntegral.integral_of_le t.2.1]
        exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMf0)
      nlinarith [hI, abs_nonneg (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))),
        sq_abs (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s)))]
  have hlim_LHS : Tendsto (fun n ↦
      ∫ X, Ψ X ∂(exclusionGraphicalLaw hT b (truncRate c (F n))).toMeasure) atTop
      (𝓝 (∫ X, Ψ X ∂(exclusionGraphicalLaw hT b c).toMeasure)) := by
    have hrew : ∀ c' : S → S → ℝ,
        ∫ X, Ψ X ∂(exclusionGraphicalLaw hT b c').toMeasure =
        ∫ p, Ψ (exclusionGraphicalPath c' p) ∂μp := fun c' ↦ by
      rw [exclusionGraphicalLaw_toMeasure,
        integral_map (measurable_exclusionGraphicalPath hT c').aemeasurable
          hΨ_meas.aestronglyMeasurable]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Mf * T) ^ 2)
      (fun n ↦ (hΨ_meas.comp
        (measurable_exclusionGraphicalPath hT (truncRate c (F n)))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_exclusionGoodClocks hc)]
      with ⟨η₀, ω⟩ hω
    have hunif := Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_continuous_exclusionGraphicalPath_truncRate hmono hexh (T := T) η₀ hω hf)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (Mf + 1) * T ^ 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif δ hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    let Xn : SkorokhodIcc T (S → Bool) := exclusionGraphicalPath (truncRate c (F n)) (η₀, ω)
    let X : SkorokhodIcc T (S → Bool) := exclusionGraphicalPath c (η₀, ω)
    have hpt_sq : ∀ t : Set.Icc (0 : ℝ) T,
        |(∫ s in (0 : ℝ)..(t : ℝ), f (Xn (clampTimeIcc hT.le s))) ^ 2 -
          (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2| ≤
        2 * Mf * T ^ 2 * δ := fun t ↦ by
      let In := ∫ s in (0 : ℝ)..(t : ℝ), f (Xn (clampTimeIcc hT.le s))
      let I := ∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))
      have hdiff : |In - I| ≤ δ * T := by
        dsimp [In, I]
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_comp_clampTimeIcc hT hf Xn 0 (t : ℝ))
          (intervalIntegrable_comp_clampTimeIcc hT hf X 0 (t : ℝ)),
          intervalIntegral.integral_of_le t.2.1]
        refine (abs_integral_Ioc_le t.2.1 fun s ↦ ?_).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hδ.le)
        have hclose := hN n hn (clampTimeIcc hT.le s)
        rw [Real.dist_eq, abs_sub_comm] at hclose
        exact hclose.le
      have hIn_bd : |In| ≤ Mf * T := by
        dsimp [In]; rw [intervalIntegral.integral_of_le t.2.1]
        exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMf0)
      have hI_bd : |I| ≤ Mf * T := by
        dsimp [I]; rw [intervalIntegral.integral_of_le t.2.1]
        exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMf0)
      calc |In ^ 2 - I ^ 2| = |(In + I) * (In - I)| := by ring_nf
        _ = |In + I| * |In - I| := abs_mul _ _
        _ ≤ (2 * Mf * T) * (δ * T) := mul_le_mul ((abs_add_le _ _).trans (by linarith)) hdiff
            (abs_nonneg _) (by positivity)
        _ = 2 * Mf * T ^ 2 * δ := by ring
    have hbdd_n : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦
        (∫ s in (0 : ℝ)..(t : ℝ), f (Xn (clampTimeIcc hT.le s))) ^ 2) := by
      refine ⟨(Mf * T) ^ 2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hI : |∫ s in (0 : ℝ)..(t : ℝ), f (Xn (clampTimeIcc hT.le s))| ≤ Mf * T := by
        rw [intervalIntegral.integral_of_le t.2.1]
        exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMf0)
      nlinarith [hI, abs_nonneg (∫ s in (0 : ℝ)..(t : ℝ), f (Xn (clampTimeIcc hT.le s))),
        sq_abs (∫ s in (0 : ℝ)..(t : ℝ), f (Xn (clampTimeIcc hT.le s)))]
    have hbdd_lim : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦
        (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))) ^ 2) := by
      refine ⟨(Mf * T) ^ 2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hI : |∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))| ≤ Mf * T := by
        rw [intervalIntegral.integral_of_le t.2.1]
        exact (abs_integral_Ioc_le t.2.1 fun _ ↦ hMf _).trans
          (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t.2.2 hMf0)
      nlinarith [hI, abs_nonneg (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s))),
        sq_abs (∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s)))]
    have hle1 : Ψ Xn - Ψ X ≤ 2 * Mf * T ^ 2 * δ := by
      rw [sub_le_iff_le_add]
      exact ciSup_le fun t ↦ by
        have h1 := (abs_sub_le_iff.mp (hpt_sq t)).1
        linarith [le_ciSup hbdd_lim t]
    have hle2 : Ψ X - Ψ Xn ≤ 2 * Mf * T ^ 2 * δ := by
      rw [sub_le_iff_le_add]
      exact ciSup_le fun t ↦ by
        have h2 := (abs_sub_le_iff.mp (hpt_sq t)).2
        linarith [le_ciSup hbdd_n t]
    rw [Real.dist_eq]
    have habs : |Ψ Xn - Ψ X| ≤ 2 * Mf * T ^ 2 * δ := abs_sub_le_iff.mpr ⟨hle1, hle2⟩
    have hlt : 2 * Mf * T ^ 2 * δ < ε := by
      dsimp [δ]
      have hdenom : (0 : ℝ) < 2 * (Mf + 1) * T ^ 2 := by positivity
      calc 2 * Mf * T ^ 2 * (ε / (2 * (Mf + 1) * T ^ 2))
          < 2 * (Mf + 1) * T ^ 2 * (ε / (2 * (Mf + 1) * T ^ 2)) := by
            refine mul_lt_mul_of_pos_right ?_ (div_pos hε hdenom)
            nlinarith [sq_pos_of_pos hT]
        _ = ε := mul_div_cancel₀ ε hdenom.ne'
    exact habs.trans_lt hlt
  have hlim_RHS : Tendsto (fun n ↦
      20 * T * ∫ η, f η * truncExclusionResolvent c (F n) (1 / T) f η ∂bernoulliHomMeasure S b)
      atTop
      (𝓝 (20 * T * ∫ η, f η * exclusionResolvent c (1 / T) f η ∂bernoulliHomMeasure S b)) :=
    (tendsto_integral_mul_truncExclusionResolvent hc hmono hexh b (one_div_pos.mpr hT) hf).const_mul
      (20 * T)
  have hkv_res : ∫ X, Ψ X ∂(exclusionGraphicalLaw hT b c).toMeasure ≤
      20 * T * ∫ η, f η * exclusionResolvent c (1 / T) f η ∂bernoulliHomMeasure S b :=
    le_of_tendsto_of_tendsto hlim_LHS hlim_RHS
      (Eventually.of_forall fun n ↦ integral_iSup_sq_le_truncRate hT b hc (F n) hf)
  have hres_le : ∫ η, f η * exclusionResolvent c (1 / T) f η ∂bernoulliHomMeasure S b ≤ 4 * B :=
    integral_mul_exclusionResolvent_le hc b (one_div_pos.mpr hT) hf hB hvar
  exact hkv_res.trans ((mul_le_mul_of_nonneg_left hres_le (by positivity)).trans_eq (by ring))

end PaperLib.ProbabilityTheory
