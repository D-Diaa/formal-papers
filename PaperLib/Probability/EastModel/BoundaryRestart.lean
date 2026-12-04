module

public import PaperLib.Probability.EastModel.BoundaryGenerator
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Restart.Basic

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence

/-!
# Markov Restart of Finite-Region East Graphical Samples

Constructs the deterministic-time truncation `eastRegionTrunc a` and restarted future sample
`eastRegionFuture a` on `EastSample V` for any site type `V`, and proves that for finite `V`
the truncated past and restarted future are independent under `eastGraphicalMeasure V p` with
`eastRegionFuture a` preserving `eastGraphicalMeasure V p`.

## Main declarations

* `ProbabilityTheory.eastStreamGap`: clamped nonnegative exponential clock gap
  `Real.toNNReal (w k)`.
* `ProbabilityTheory.eastRegionTrunc`, `ProbabilityTheory.eastRegionFuture`: truncated history and
  restarted future of `EastSample V` at deterministic time `a : ℝ≥0`.
* `ProbabilityTheory.measurable_eastRegionTrunc`, `ProbabilityTheory.measurable_eastRegionFuture`:
  measurability of truncation and restart.
* `ProbabilityTheory.indepFun_and_measurePreserving_eastRegionRestart`: independence of truncated
  history and restarted future, and measure preservation of `eastRegionFuture` on finite `V`.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Per-site gap stream, truncation, and future restart -/

section SampleRestart

/-- Clamped nonnegative `k`-th inter-arrival gap of a clock stream `w : ℕ → ℝ`. -/
def eastStreamGap (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := Real.toNNReal (w k)

theorem eastStreamGap_def (k : ℕ) (w : ℕ → ℝ) :
    eastStreamGap k w = Real.toNNReal (w k) := rfl

@[simp, grind =]
theorem eastStreamGap_apply (k : ℕ) (w : ℕ → ℝ) :
    eastStreamGap k w = Real.toNNReal (w k) := rfl

/-- Measurability of `eastStreamGap k`. -/
theorem measurable_eastStreamGap (k : ℕ) : Measurable (eastStreamGap k) :=
  measurable_real_toNNReal.comp (measurable_pi_apply k)

/-- Each coordinate `w k` has law `expMeasure 1` under `eastClockStreamMeasure`. -/
theorem hasLaw_eval_eastClockStream (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) eastClockStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

/-- The clamped gaps `eastStreamGap k` are mutually independent under `eastClockStreamMeasure`. -/
theorem iIndepFun_eastStreamGap : iIndepFun eastStreamGap eastClockStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)

/-- Each clamped gap `(eastStreamGap k w : ℝ)` has law `expMeasure 1` under
`eastClockStreamMeasure`. -/
theorem hasLaw_eastStreamGap (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ (eastStreamGap k w : ℝ)) (expMeasure (1 : ℝ≥0))
      eastClockStreamMeasure :=
  (hasLaw_eval_eastClockStream k).congr <|
    (ae_pos_of_hasLaw_expMeasure (hasLaw_eval_eastClockStream k)).mono fun w hw ↦
      Real.coe_toNNReal (w k) hw.le

private def siteTrunc (a : ℝ≥0) (q : (ℕ → ℝ) × (ℕ → Bool)) : (ℕ → ℝ) × (ℕ → Bool) :=
  (fun k ↦ if k < renewalCountNat eastStreamGap a q.1 then
      (eastStreamGap k q.1 : ℝ) else (a : ℝ) + 1,
   fun k ↦ if k < renewalCountNat eastStreamGap a q.1 then q.2 k else false)

private def siteFuture (a : ℝ≥0) (q : (ℕ → ℝ) × (ℕ → Bool)) : (ℕ → ℝ) × (ℕ → Bool) :=
  (fun k ↦ (renewalRestart eastStreamGap a k q.1 : ℝ),
   fun k ↦ q.2 (renewalCountNat eastStreamGap a q.1 + k))

private theorem measurable_siteTrunc (a : ℝ≥0) : Measurable (siteTrunc a) := by
  have hN : Measurable (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ renewalCountNat eastStreamGap a q.1) :=
    (measurable_renewalCountNat measurable_eastStreamGap a).comp measurable_fst
  refine (Measurable.of_eval fun k ↦ ?_).prodMk (Measurable.of_eval fun k ↦ ?_)
  · exact Measurable.ite (measurableSet_lt measurable_const hN)
      ((measurable_eastStreamGap k).coe_nnreal_real.comp measurable_fst) measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const hN)
      ((measurable_pi_apply k).comp measurable_snd) measurable_const

private theorem measurable_siteFuture (a : ℝ≥0) : Measurable (siteFuture a) := by
  have hN : Measurable (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ renewalCountNat eastStreamGap a q.1) :=
    (measurable_renewalCountNat measurable_eastStreamGap a).comp measurable_fst
  refine (Measurable.of_eval fun k ↦ ?_).prodMk (Measurable.of_eval fun k ↦ ?_)
  · cases k with
    | zero =>
      simp only [renewalRestart_zero]
      exact (measurable_renewalExcess measurable_eastStreamGap a).coe_nnreal_real.comp
        measurable_fst
    | succ n =>
      have heq : (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦
          (renewalRestart eastStreamGap a (n + 1) q.1 : ℝ)) =
          fun q ↦ (renewalUnusedTail eastStreamGap a q.1 n : ℝ) := by
        funext q; simp [renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
      change Measurable (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦
        (renewalRestart eastStreamGap a (n + 1) q.1 : ℝ))
      rw [heq]
      exact ((measurable_pi_apply n).comp
        (measurable_renewalUnusedTail measurable_eastStreamGap a)).coe_nnreal_real.comp
          measurable_fst
  · refine measurable_to_countable' fun b ↦ ?_
    have hpre :
        (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ q.2 (renewalCountNat eastStreamGap a q.1 + k)) ⁻¹' {b} =
        ⋃ n : ℕ, {q | renewalCountNat eastStreamGap a q.1 = n} ∩
          ((fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ q.2 (n + k)) ⁻¹' {b}) := by
      ext q; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (hN (measurableSet_singleton n)).inter
        (((measurable_pi_apply (n + k)).comp measurable_snd) (measurableSet_singleton b))

private theorem map_siteFutureClock_restrict_prefix (a : ℝ≥0) (n : ℕ)
    {B : Set (Fin n → ℝ≥0)} (hB : MeasurableSet B) :
    (eastClockStreamMeasure.restrict
        {c | (fun i : Fin n ↦ eastStreamGap i c) ∈ B ∧ renewalCountNat eastStreamGap a c = n}).map
        (fun c (k : ℕ) ↦ (renewalRestart eastStreamGap a k c : ℝ)) =
      eastClockStreamMeasure
        {c | (fun i : Fin n ↦ eastStreamGap i c) ∈ B ∧ renewalCountNat eastStreamGap a c = n} •
          eastClockStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let join (p : ℝ × (ℕ → ℝ≥0)) : ℕ → ℝ
    | 0 => p.1
    | m + 1 => (p.2 m : ℝ)
  have hjoin : Measurable join := Measurable.of_eval fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ m => exact ((measurable_pi_apply m).comp measurable_snd).coe_nnreal_real
  have hbase := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
    measurable_eastStreamGap iIndepFun_eastStreamGap hasLaw_eastStreamGap n hB a
  have hpair : Measurable (fun c : ℕ → ℝ ↦
      ((renewalExcess eastStreamGap a c : ℝ), renewalUnusedTail eastStreamGap a c)) :=
    (measurable_renewalExcess measurable_eastStreamGap a).coe_nnreal_real.prodMk
      (measurable_renewalUnusedTail measurable_eastStreamGap a)
  have hpush :
      ((eastClockStreamMeasure.restrict
        {c | (fun i : Fin n ↦ eastStreamGap i c) ∈ B ∧ renewalCountNat eastStreamGap a c = n}).map
        (fun c ↦ ((renewalExcess eastStreamGap a c : ℝ),
          renewalUnusedTail eastStreamGap a c))).map join =
      eastClockStreamMeasure
        {c | (fun i : Fin n ↦ eastStreamGap i c) ∈ B ∧ renewalCountNat eastStreamGap a c = n} •
        ((expMeasure (1 : ℝ≥0)).prod
          (Measure.infinitePi (fun _ : ℕ ↦ eastClockStreamMeasure.map
            (eastStreamGap 0)))).map join := by
    rw [hbase, Measure.map_smul]; exact hjoin.aemeasurable
  rw [Measure.map_map hjoin hpair] at hpush
  have hlaw_join :
      ((expMeasure (1 : ℝ≥0)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ eastClockStreamMeasure.map (eastStreamGap 0)))).map join =
      eastClockStreamMeasure := by
    have hmp0 : (eastClockStreamMeasure.map (eastStreamGap 0)).map NNReal.toReal =
        expMeasure 1 := by
      rw [Measure.map_map measurable_coe_nnreal_real (measurable_eastStreamGap 0)]
      exact (hasLaw_eastStreamGap 0).map_eq
    rw [eastClockStreamMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure 1) fun s t ht ↦ ?_
    classical
    let t' : ℕ → Set ℝ := fun k ↦ if k ∈ s then t k else Set.univ
    let s' : Finset ℕ := (s.erase 0).image Nat.pred
    have hpre : join ⁻¹' (Set.pi (s : Set ℕ) t) =
        (t' 0) ×ˢ (Set.pi (s' : Set ℕ) fun m ↦ NNReal.toReal ⁻¹' t (m + 1)) := by
      ext ⟨x, w⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, t', s',
        Finset.mem_image, Finset.mem_erase]
      refine ⟨fun h ↦ ⟨?_, fun m ⟨k, ⟨hk0, hks⟩, hm⟩ ↦ ?_⟩, fun ⟨h0, hrest⟩ k hks ↦ ?_⟩
      · by_cases h0s : 0 ∈ s
        · simpa [h0s] using h 0 h0s
        · simp [h0s]
      · rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m', rfl⟩
        simp only [Nat.pred_succ] at hm
        subst hm
        simpa [join] using h (m' + 1) hks
      · cases k with
        | zero => simpa [join, hks] using h0
        | succ m => exact hrest m ⟨m + 1, ⟨Nat.succ_ne_zero m, hks⟩, rfl⟩
    rw [Measure.map_apply hjoin (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k), hpre,
      Measure.prod_prod, Measure.infinitePi_pi _ fun m _ ↦ measurable_coe_nnreal_real (ht (m + 1))]
    have hprod_s' :
        ∏ m ∈ s', eastClockStreamMeasure.map (eastStreamGap 0) (NNReal.toReal ⁻¹' t (m + 1)) =
        ∏ k ∈ s.erase 0, expMeasure 1 (t k) := by
      rw [Finset.prod_image fun a ha b hb hab ↦ by
        rcases Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp ha).1 with ⟨a', rfl⟩
        rcases Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hb).1 with ⟨b', rfl⟩
        simp only [Nat.pred_succ] at hab
        rw [hab]]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rcases Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hk).1 with ⟨k', rfl⟩
      rw [← Measure.map_apply measurable_coe_nnreal_real (ht _), hmp0, Nat.pred_succ]
    rw [← eastClockStreamMeasure_def, hprod_s']
    by_cases h0s : 0 ∈ s
    · rw [show t' 0 = t 0 from ite_eq_left h0s, NNReal.coe_one]
      exact Finset.mul_prod_erase s (fun k ↦ expMeasure 1 (t k)) h0s
    · rw [show t' 0 = Set.univ from ite_eq_right h0s, Finset.erase_eq_of_notMem h0s]; simp
  have hfn : (join ∘ fun c ↦
      ((renewalExcess eastStreamGap a c : ℝ), renewalUnusedTail eastStreamGap a c)) =
      fun c (k : ℕ) ↦ (renewalRestart eastStreamGap a k c : ℝ) := by
    funext c k; cases k with
    | zero => simp [join, renewalRestart_zero]
    | succ m => simp [join, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
  rwa [hfn, hlaw_join] at hpush

private theorem indepFun_bernoulli_prefix_shift (p : unitInterval) (n : ℕ) :
    IndepFun (fun m : ℕ → Bool ↦ fun i : Fin n ↦ m i)
      (fun m : ℕ → Bool ↦ fun k : ℕ ↦ m (n + k)) (bernoulliHomMeasure ℕ p) ∧
    (bernoulliHomMeasure ℕ p).map (fun m : ℕ → Bool ↦ fun k : ℕ ↦ m (n + k)) =
      bernoulliHomMeasure ℕ p := by
  have hdisj : Disjoint (Set.Iio n) (Set.Ici n) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1)
  have hind0 := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℕ ↦ p) hdisj
  have hind : IndepFun (fun m : ℕ → Bool ↦ fun i : Fin n ↦ m i)
      (fun m : ℕ → Bool ↦ fun k : ℕ ↦ m (n + k)) (bernoulliHomMeasure ℕ p) := by
    rw [bernoulliHomMeasure_def]
    exact hind0.comp
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (⟨i.1, i.2⟩ : ↥(Set.Iio n)))
      (Measurable.of_eval fun k : ℕ ↦
        measurable_pi_apply (⟨n + k, Nat.le_add_right n k⟩ : ↥(Set.Ici n)))
  refine ⟨hind, ?_⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p) fun s t ht ↦ ?_
  have hm : Measurable (fun m : ℕ → Bool ↦ fun k : ℕ ↦ m (n + k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  let s' : Finset ℕ := s.image (fun k ↦ n + k)
  let t' : ℕ → Set Bool := fun j ↦ t (j - n)
  have hpre : (fun m : ℕ → Bool ↦ fun k : ℕ ↦ m (n + k)) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (s' : Set ℕ) t' := by
    ext m; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, t']
    exact ⟨fun h j ⟨k, hks, hj⟩ ↦ by subst hj; simpa [Nat.add_sub_cancel_left] using h k hks,
      fun h k hks ↦ by simpa [Nat.add_sub_cancel_left] using h (n + k) ⟨k, hks, rfl⟩⟩
  rw [hpre, Measure.infinitePi_pi _ fun j _ ↦ ht (j - n),
    Finset.prod_image fun a _ b _ hab ↦ Nat.add_left_cancel hab]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

private theorem map_siteTrunc_prod_siteFuture (a : ℝ≥0) (p : unitInterval) :
    (eastClockStreamMeasure.prod (bernoulliHomMeasure ℕ p)).map
        (fun q ↦ (siteTrunc a q, siteFuture a q)) =
      ((eastClockStreamMeasure.prod (bernoulliHomMeasure ℕ p)).map (siteTrunc a)).prod
        (eastClockStreamMeasure.prod (bernoulliHomMeasure ℕ p)) := by
  set μc := eastClockStreamMeasure
  set μm := bernoulliHomMeasure ℕ p
  set μ := μc.prod μm
  have hN : Measurable (fun c : ℕ → ℝ ↦ renewalCountNat eastStreamGap a c) :=
    measurable_renewalCountNat measurable_eastStreamGap a
  have hslice (n : ℕ) {A C : Set ((ℕ → ℝ) × (ℕ → Bool))} (hA : MeasurableSet A)
      (hC : MeasurableSet C) :
      μ ({q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A ∩ siteFuture a ⁻¹' C) =
        μ ({q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A) * μ C := by
    let prefC (c : ℕ → ℝ) : Fin n → ℝ≥0 := fun i ↦ eastStreamGap i c
    let prefM (m : ℕ → Bool) : Fin n → Bool := fun i ↦ m i
    let futC (c : ℕ → ℝ) : ℕ → ℝ := fun k ↦ (renewalRestart eastStreamGap a k c : ℝ)
    let futM (m : ℕ → Bool) : ℕ → Bool := fun k ↦ m (n + k)
    let truncN (z : (Fin n → ℝ≥0) × (Fin n → Bool)) : (ℕ → ℝ) × (ℕ → Bool) :=
      (fun k ↦ if h : k < n then (z.1 ⟨k, h⟩ : ℝ) else (a : ℝ) + 1,
       fun k ↦ if h : k < n then z.2 ⟨k, h⟩ else false)
    have hprefC : Measurable prefC := Measurable.of_eval fun i ↦ measurable_eastStreamGap i
    have hprefM : Measurable prefM := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hfutC : Measurable futC := Measurable.of_eval fun k ↦ by
      cases k with
      | zero =>
        simp only [futC, renewalRestart_zero]
        exact (measurable_renewalExcess measurable_eastStreamGap a).coe_nnreal_real
      | succ r =>
        have heq : (fun c : ℕ → ℝ ↦ futC c (r + 1)) =
            fun c ↦ (renewalUnusedTail eastStreamGap a c r : ℝ) := by
          funext c; simp [futC, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
        rw [heq]
        exact ((measurable_pi_apply r).comp
          (measurable_renewalUnusedTail measurable_eastStreamGap a)).coe_nnreal_real
    have hfutM : Measurable futM := Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
    have htruncN : Measurable truncN :=
      (Measurable.of_eval fun k ↦ by
        by_cases hk : k < n
        · simp only [hk, ↓reduceDIte]
          exact ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst).coe_nnreal_real
        · simp [hk]).prodMk
      (Measurable.of_eval fun k ↦ by
        by_cases hk : k < n
        · simp only [hk, ↓reduceDIte]
          exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_snd
        · simp [hk])
    let ν := μ.restrict {q | renewalCountNat eastStreamGap a q.1 = n}
    have hpair_m : Measurable (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ (prefC q.1, prefM q.2)) :=
      (hprefC.comp measurable_fst).prodMk (hprefM.comp measurable_snd)
    have hfut_m : Measurable (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ (futC q.1, futM q.2)) :=
      (hfutC.comp measurable_fst).prodMk (hfutM.comp measurable_snd)
    have hprod_eq :
        ν.map (fun q ↦ ((prefC q.1, prefM q.2), (futC q.1, futM q.2))) =
        (ν.map (fun q ↦ (prefC q.1, prefM q.2))).prod μ := by
      let μL := ν.map (fun q ↦ ((prefC q.1, prefM q.2), (futC q.1, futM q.2)))
      let μR := (ν.map (fun q ↦ (prefC q.1, prefM q.2))).prod μ
      have hL_fin : IsFiniteMeasure μL := Measure.isFiniteMeasure_map ν _
      have hrect : ∀ (Bc : Set (Fin n → ℝ≥0)) (Bm : Set (Fin n → Bool))
          (Cc : Set (ℕ → ℝ)) (Cm : Set (ℕ → Bool)),
          MeasurableSet Bc → MeasurableSet Bm → MeasurableSet Cc → MeasurableSet Cm →
          μL ((Bc ×ˢ Bm) ×ˢ (Cc ×ˢ Cm)) = μR ((Bc ×ˢ Bm) ×ˢ (Cc ×ˢ Cm)) := by
        intro Bc Bm Cc Cm hBc hBm hCc hCm
        rw [Measure.prod_prod, Measure.map_apply (hpair_m.prodMk hfut_m) ((hBc.prod hBm).prod
            (hCc.prod hCm)), Measure.map_apply hpair_m (hBc.prod hBm),
          Measure.restrict_apply ((hpair_m.prodMk hfut_m) ((hBc.prod hBm).prod (hCc.prod hCm))),
          Measure.restrict_apply (hpair_m (hBc.prod hBm))]
        have hS1 : (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦
            ((prefC q.1, prefM q.2), (futC q.1, futM q.2))) ⁻¹' ((Bc ×ˢ Bm) ×ˢ (Cc ×ˢ Cm)) ∩
            {q | renewalCountNat eastStreamGap a q.1 = n} =
            ({c | prefC c ∈ Bc ∧ renewalCountNat eastStreamGap a c = n} ∩ futC ⁻¹' Cc) ×ˢ
              (prefM ⁻¹' Bm ∩ futM ⁻¹' Cm) := by
          ext ⟨c, m⟩; simp [and_assoc, and_left_comm, and_comm]
        have hS2 : (fun q : (ℕ → ℝ) × (ℕ → Bool) ↦ (prefC q.1, prefM q.2)) ⁻¹' (Bc ×ˢ Bm) ∩
            {q | renewalCountNat eastStreamGap a q.1 = n} =
            {c | prefC c ∈ Bc ∧ renewalCountNat eastStreamGap a c = n} ×ˢ (prefM ⁻¹' Bm) := by
          ext ⟨c, m⟩; simp [and_left_comm, and_comm]
        rw [hS1, hS2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
        have hc_eq : μc ({c | prefC c ∈ Bc ∧ renewalCountNat eastStreamGap a c = n} ∩ futC ⁻¹' Cc) =
            μc {c | prefC c ∈ Bc ∧ renewalCountNat eastStreamGap a c = n} * μc Cc := by
          have hmap := congrArg (fun m ↦ m Cc) (map_siteFutureClock_restrict_prefix a n hBc)
          rw [Measure.map_apply hfutC hCc, Measure.restrict_apply (hfutC hCc),
            Set.inter_comm] at hmap
          simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hmap
        obtain ⟨hm_ind, hm_law⟩ := indepFun_bernoulli_prefix_shift p n
        have hm_eq : μm (prefM ⁻¹' Bm ∩ futM ⁻¹' Cm) = μm (prefM ⁻¹' Bm) * μm Cm := by
          rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hm_ind Bm Cm hBm hCm,
            ← Measure.map_apply hfutM hCm, hm_law]
        rw [hc_eq, hm_eq]; ring
      refine Measure.ext_prod fun {U V} hU hV ↦ ?_
      have hforU : ∀ (Cc : Set (ℕ → ℝ)) (Cm : Set (ℕ → Bool)),
          MeasurableSet Cc → MeasurableSet Cm →
          μL (U ×ˢ (Cc ×ˢ Cm)) = μR (U ×ˢ (Cc ×ˢ Cm)) := fun Cc Cm hCc hCm ↦ by
        let νL : Measure ((Fin n → ℝ≥0) × (Fin n → Bool)) :=
          (μL.restrict (Set.univ ×ˢ (Cc ×ˢ Cm))).map Prod.fst
        let νR : Measure ((Fin n → ℝ≥0) × (Fin n → Bool)) :=
          (μR.restrict (Set.univ ×ˢ (Cc ×ˢ Cm))).map Prod.fst
        have heqν : νL = νR := Measure.ext_prod fun {Bc Bm} hBc hBm ↦ by
          simp only [νL, νR, Measure.map_apply measurable_fst (hBc.prod hBm),
            Measure.restrict_apply (measurable_fst (hBc.prod hBm))]
          have hset : Prod.fst ⁻¹' (Bc ×ˢ Bm) ∩ (Set.univ ×ˢ (Cc ×ˢ Cm)) =
              (Bc ×ˢ Bm) ×ˢ (Cc ×ˢ Cm) := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp
          rw [hset, hrect Bc Bm Cc Cm hBc hBm hCc hCm]
        have hUeq := congrArg (fun m ↦ m U) heqν
        simp only [νL, νR, Measure.map_apply measurable_fst hU,
          Measure.restrict_apply (measurable_fst hU)] at hUeq
        have hset : Prod.fst ⁻¹' U ∩ (Set.univ ×ˢ (Cc ×ˢ Cm)) = U ×ˢ (Cc ×ˢ Cm) := by
          ext ⟨_, _⟩; simp
        rwa [hset] at hUeq
      let νL' : Measure ((ℕ → ℝ) × (ℕ → Bool)) := (μL.restrict (U ×ˢ Set.univ)).map Prod.snd
      let νR' : Measure ((ℕ → ℝ) × (ℕ → Bool)) := (μR.restrict (U ×ˢ Set.univ)).map Prod.snd
      have heqν' : νL' = νR' := Measure.ext_prod fun {Cc Cm} hCc hCm ↦ by
        simp only [νL', νR', Measure.map_apply measurable_snd (hCc.prod hCm),
          Measure.restrict_apply (measurable_snd (hCc.prod hCm))]
        have hset : Prod.snd ⁻¹' (Cc ×ˢ Cm) ∩ (U ×ˢ Set.univ) = U ×ˢ (Cc ×ˢ Cm) := by
          ext ⟨_, _⟩; simp [and_comm]
        rw [hset, hforU Cc Cm hCc hCm]
      have hVeq := congrArg (fun m ↦ m V) heqν'
      simp only [νL', νR', Measure.map_apply measurable_snd hV,
        Measure.restrict_apply (measurable_snd hV)] at hVeq
      have hset : Prod.snd ⁻¹' V ∩ (U ×ˢ Set.univ) = U ×ˢ V := by ext ⟨_, _⟩; simp [and_comm]
      rwa [hset] at hVeq
    have heval := congrArg (fun m ↦ m ((truncN ⁻¹' A) ×ˢ C)) hprod_eq
    rw [Measure.map_apply (hpair_m.prodMk hfut_m) ((htruncN hA).prod hC),
      Measure.prod_prod, Measure.map_apply hpair_m (htruncN hA),
      Measure.restrict_apply ((hpair_m.prodMk hfut_m) ((htruncN hA).prod hC)),
      Measure.restrict_apply (hpair_m (htruncN hA))] at heval
    have hcongr1 :
        (fun q ↦ ((prefC q.1, prefM q.2), (futC q.1, futM q.2))) ⁻¹' ((truncN ⁻¹' A) ×ˢ C) ∩
          {q | renewalCountNat eastStreamGap a q.1 = n} =
        {q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A ∩ siteFuture a ⁻¹' C := by
      ext ⟨c, m⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨hn, ?_⟩, ?_⟩, fun ⟨⟨hn, h1⟩, h2⟩ ↦ ⟨⟨?_, ?_⟩, hn⟩⟩
      · convert h1 using 1; ext k <;> by_cases hk : k < n <;> simp [siteTrunc, truncN, prefC,
          prefM, hn, hk]
      · convert h2 using 1; ext k <;> simp [siteFuture, futC, futM, hn]
      · convert h1 using 1; ext k <;> by_cases hk : k < n <;> simp [siteTrunc, truncN, prefC,
          prefM, hn, hk]
      · convert h2 using 1; ext k <;> simp [siteFuture, futC, futM, hn]
    have hcongr2 :
        (fun q ↦ (prefC q.1, prefM q.2)) ⁻¹' (truncN ⁻¹' A) ∩
          {q | renewalCountNat eastStreamGap a q.1 = n} =
        {q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A := by
      ext ⟨c, m⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, hn⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, h1⟩ ↦ ⟨?_, hn⟩⟩
      · convert h1 using 1; ext k <;> by_cases hk : k < n <;> simp [siteTrunc, truncN, prefC,
          prefM, hn, hk]
      · convert h1 using 1; ext k <;> by_cases hk : k < n <;> simp [siteTrunc, truncN, prefC,
          prefM, hn, hk]
    rwa [hcongr1, hcongr2] at heval
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  rw [Measure.map_apply ((measurable_siteTrunc a).prodMk (measurable_siteFuture a)) (hA.prod hC),
    Measure.prod_prod, Measure.map_apply (measurable_siteTrunc a) hA]
  have hpart1 : (fun q ↦ (siteTrunc a q, siteFuture a q)) ⁻¹' (A ×ˢ C) =
      ⋃ n : ℕ, {q | renewalCountNat eastStreamGap a q.1 = n} ∩
        siteTrunc a ⁻¹' A ∩ siteFuture a ⁻¹' C := by
    ext q; simp [and_assoc]
  have hpart2 : siteTrunc a ⁻¹' A =
      ⋃ n : ℕ, {q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A := by
    ext q; simp
  have hdisj1 : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A ∩ siteFuture a ⁻¹' C) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun q h1 h2 ↦ hij (h1.1.1.symm.trans h2.1.1)
  have hdisj2 : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun q h1 h2 ↦ hij (h1.1.symm.trans h2.1)
  have hL : μ ((fun q ↦ (siteTrunc a q, siteFuture a q)) ⁻¹' (A ×ˢ C)) =
      ∑' n : ℕ, μ ({q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A ∩
        siteFuture a ⁻¹' C) := by
    rw [hpart1, measure_iUnion hdisj1 fun n ↦
      (((hN.comp measurable_fst) (measurableSet_singleton n)).inter
        (measurable_siteTrunc a hA)).inter (measurable_siteFuture a hC)]
  have hR : μ (siteTrunc a ⁻¹' A) =
      ∑' n : ℕ, μ ({q | renewalCountNat eastStreamGap a q.1 = n} ∩ siteTrunc a ⁻¹' A) := by
    conv_lhs => rw [hpart2]
    exact measure_iUnion hdisj2 fun n ↦
      ((hN.comp measurable_fst) (measurableSet_singleton n)).inter (measurable_siteTrunc a hA)
  rw [hL, hR, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n ↦ hslice n hA hC

/-- Truncated graphical sample on `V` retaining only clock rings in `(0, a]` and padding subsequent
inter-arrival gaps with `a + 1`. -/
def eastRegionTrunc {V : Type*} (a : ℝ≥0) (ω : EastSample V) : EastSample V :=
  (fun x k ↦ if k < renewalCountNat eastStreamGap a (ω.1 x) then (eastStreamGap k (ω.1 x) : ℝ)
      else (a : ℝ) + 1,
   fun x k ↦ if k < renewalCountNat eastStreamGap a (ω.1 x) then ω.2 x k else false)

theorem eastRegionTrunc_def {V : Type*} (a : ℝ≥0) (ω : EastSample V) :
    eastRegionTrunc a ω =
      (fun x k ↦ if k < renewalCountNat eastStreamGap a (ω.1 x) then (eastStreamGap k (ω.1 x) : ℝ)
          else (a : ℝ) + 1,
       fun x k ↦ if k < renewalCountNat eastStreamGap a (ω.1 x) then ω.2 x k else false) := rfl

/-- Restarted future graphical sample on `V` starting from deterministic time `a`. -/
def eastRegionFuture {V : Type*} (a : ℝ≥0) (ω : EastSample V) : EastSample V :=
  (fun x k ↦ (renewalRestart eastStreamGap a k (ω.1 x) : ℝ),
   fun x k ↦ ω.2 x (renewalCountNat eastStreamGap a (ω.1 x) + k))

theorem eastRegionFuture_def {V : Type*} (a : ℝ≥0) (ω : EastSample V) :
    eastRegionFuture a ω =
      (fun x k ↦ (renewalRestart eastStreamGap a k (ω.1 x) : ℝ),
       fun x k ↦ ω.2 x (renewalCountNat eastStreamGap a (ω.1 x) + k)) := rfl

/-- Measurability of `eastRegionTrunc a`. -/
theorem measurable_eastRegionTrunc {V : Type*} (a : ℝ≥0) :
    Measurable (eastRegionTrunc (V := V) a) := by
  have hcoord (x : V) : Measurable (fun ω : EastSample V ↦ (ω.1 x, ω.2 x)) :=
    ((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd)
  refine (Measurable.of_eval fun x ↦ ?_).prodMk (Measurable.of_eval fun x ↦ ?_)
  · exact measurable_fst.comp ((measurable_siteTrunc a).comp (hcoord x))
  · exact measurable_snd.comp ((measurable_siteTrunc a).comp (hcoord x))

/-- Measurability of `eastRegionFuture a`. -/
theorem measurable_eastRegionFuture {V : Type*} (a : ℝ≥0) :
    Measurable (eastRegionFuture (V := V) a) := by
  have hcoord (x : V) : Measurable (fun ω : EastSample V ↦ (ω.1 x, ω.2 x)) :=
    ((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd)
  refine (Measurable.of_eval fun x ↦ ?_).prodMk (Measurable.of_eval fun x ↦ ?_)
  · exact measurable_fst.comp ((measurable_siteFuture a).comp (hcoord x))
  · exact measurable_snd.comp ((measurable_siteFuture a).comp (hcoord x))

/-- On any finite site type `V`, the truncated past `eastRegionTrunc a` and restarted future
`eastRegionFuture a` are independent, and `eastRegionFuture a` preserves `eastGraphicalMeasure V p`.
-/
theorem indepFun_and_measurePreserving_eastRegionRestart {V : Type*} [Finite V] (a : ℝ≥0)
    (p : unitInterval) :
    IndepFun (eastRegionTrunc (V := V) a) (eastRegionFuture (V := V) a)
      (eastGraphicalMeasure V p) ∧
    MeasurePreserving (eastRegionFuture (V := V) a)
      (eastGraphicalMeasure V p) (eastGraphicalMeasure V p) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set μs := eastClockStreamMeasure.prod (bernoulliHomMeasure ℕ p)
  have hpi_eq {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
      Measure.infinitePi (fun _ : V ↦ ν) = Measure.pi (fun _ : V ↦ ν) := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    simpa only [Finset.coe_univ] using
      Measure.infinitePi_pi (fun _ : V ↦ ν) (s := Finset.univ) (t := t) (fun i _ ↦ ht i)
  let eSite : (V → (ℕ → ℝ) × (ℕ → Bool)) ≃ᵐ EastSample V :=
    MeasurableEquiv.arrowProdEquivProdArrow (ℕ → ℝ) (ℕ → Bool) V
  have heSite_mp : MeasurePreserving eSite (Measure.pi fun _ : V ↦ μs)
      (eastGraphicalMeasure V p) := by
    rw [eastGraphicalMeasure_def, eastClockMeasure_def, eastMarkMeasure_def,
      hpi_eq eastClockStreamMeasure, hpi_eq (bernoulliHomMeasure ℕ p)]
    exact measurePreserving_arrowProdEquivProdArrow (ℕ → ℝ) (ℕ → Bool) V _ _
  let eSwap : (V → ((ℕ → ℝ) × (ℕ → Bool)) × ((ℕ → ℝ) × (ℕ → Bool))) ≃ᵐ
      (V → (ℕ → ℝ) × (ℕ → Bool)) × (V → (ℕ → ℝ) × (ℕ → Bool)) :=
    MeasurableEquiv.arrowProdEquivProdArrow ((ℕ → ℝ) × (ℕ → Bool)) ((ℕ → ℝ) × (ℕ → Bool)) V
  let tf (f : V → (ℕ → ℝ) × (ℕ → Bool)) :
      V → ((ℕ → ℝ) × (ℕ → Bool)) × ((ℕ → ℝ) × (ℕ → Bool)) :=
    fun x ↦ (siteTrunc a (f x), siteFuture a (f x))
  have htf_meas : Measurable tf := Measurable.of_eval fun x ↦
    ((measurable_siteTrunc a).prodMk (measurable_siteFuture a)).comp (measurable_pi_apply x)
  have htf_map : (Measure.pi fun _ : V ↦ μs).map tf =
      Measure.pi fun _ : V ↦ (μs.map (siteTrunc a)).prod μs := by
    have h := Measure.pi_map_pi (μ := fun _ : V ↦ μs)
      (f := fun (_ : V) q ↦ (siteTrunc a q, siteFuture a q))
      (fun _ ↦ ((measurable_siteTrunc a).prodMk (measurable_siteFuture a)).aemeasurable)
    rw [show tf = fun x i ↦ (siteTrunc a (x i), siteFuture a (x i)) from rfl, h]
    exact congrArg Measure.pi (funext fun _ ↦ map_siteTrunc_prod_siteFuture a p)
  have hjoint_pi :
      (eastGraphicalMeasure V p).map
          (fun ω ↦ (eSite.symm (eastRegionTrunc a ω), eSite.symm (eastRegionFuture a ω))) =
        (Measure.pi fun _ : V ↦ μs.map (siteTrunc a)).prod (Measure.pi fun _ : V ↦ μs) := by
    have hcomp :
        (fun ω : EastSample V ↦ (eSite.symm (eastRegionTrunc a ω),
          eSite.symm (eastRegionFuture a ω))) = eSwap ∘ tf ∘ eSite.symm := by
      funext ω; exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    rw [hcomp, ← Measure.map_map eSwap.measurable (htf_meas.comp eSite.symm.measurable),
      ← Measure.map_map htf_meas eSite.symm.measurable, heSite_mp.symm.map_eq, htf_map]
    exact (measurePreserving_arrowProdEquivProdArrow _ _ V _ _).map_eq
  have hjoint :
      (eastGraphicalMeasure V p).map (fun ω ↦ (eastRegionTrunc a ω, eastRegionFuture a ω)) =
        ((eastGraphicalMeasure V p).map (eastRegionTrunc a)).prod (eastGraphicalMeasure V p) := by
    have hcomp : (fun ω : EastSample V ↦ (eastRegionTrunc a ω, eastRegionFuture a ω)) =
        Prod.map eSite eSite ∘ fun ω ↦
          (eSite.symm (eastRegionTrunc a ω), eSite.symm (eastRegionFuture a ω)) := by
      funext ω; exact Prod.ext (eSite.apply_symm_apply _).symm (eSite.apply_symm_apply _).symm
    have hinner_meas : Measurable (fun ω : EastSample V ↦
        (eSite.symm (eastRegionTrunc a ω), eSite.symm (eastRegionFuture a ω))) :=
      (eSite.symm.measurable.comp (measurable_eastRegionTrunc a)).prodMk
        (eSite.symm.measurable.comp (measurable_eastRegionFuture a))
    have htrunc_law : (Measure.pi fun _ : V ↦ μs.map (siteTrunc a)).map eSite =
        (eastGraphicalMeasure V p).map (eastRegionTrunc a) := by
      have hfst := congrArg (fun m ↦ m.map Prod.fst) hjoint_pi
      rw [Measure.map_map measurable_fst hinner_meas, Measure.map_fst_prod] at hfst
      simp only [measure_univ, one_smul] at hfst
      rw [← hfst, Measure.map_map eSite.measurable (measurable_fst.comp hinner_meas)]
      exact congrArg (fun f ↦ (eastGraphicalMeasure V p).map f)
        (funext fun ω ↦ eSite.apply_symm_apply _)
    rw [hcomp, ← Measure.map_map (eSite.measurable.prodMap eSite.measurable) hinner_meas,
      hjoint_pi, ← Measure.map_prod_map _ _ eSite.measurable eSite.measurable,
      heSite_mp.map_eq, htrunc_law]
  have hfut_mp : MeasurePreserving (eastRegionFuture (V := V) a)
      (eastGraphicalMeasure V p) (eastGraphicalMeasure V p) := by
    refine ⟨measurable_eastRegionFuture a, ?_⟩
    have hsnd := congrArg (fun m ↦ m.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd
        ((measurable_eastRegionTrunc a).prodMk (measurable_eastRegionFuture a)),
      Measure.map_snd_prod] at hsnd
    simpa only [measure_univ, one_smul, Function.comp_def] using hsnd
  refine ⟨?_, hfut_mp⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_eastRegionTrunc a).aemeasurable
    (measurable_eastRegionFuture a).aemeasurable, hjoint, hfut_mp.map_eq]

end SampleRestart

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness: on `Fin 2` at `a = 1`, `p = 1 / 2`, the truncated history and
restarted future are independent and the restart preserves `eastGraphicalMeasure (Fin 2) p`. -/
theorem exists_nontrivial_eastRegionRestart :
    ∃ (a : ℝ≥0) (p : unitInterval),
      0 < (a : ℝ) ∧
      IndepFun (eastRegionTrunc (V := Fin 2) a) (eastRegionFuture (V := Fin 2) a)
        (eastGraphicalMeasure (Fin 2) p) ∧
      MeasurePreserving (eastRegionFuture (V := Fin 2) a)
        (eastGraphicalMeasure (Fin 2) p) (eastGraphicalMeasure (Fin 2) p) := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  obtain ⟨hi, hm⟩ := indepFun_and_measurePreserving_eastRegionRestart (V := Fin 2) 1 p
  exact ⟨1, p, by norm_num, hi, hm⟩

end NonVacuity

end ProbabilityTheory
