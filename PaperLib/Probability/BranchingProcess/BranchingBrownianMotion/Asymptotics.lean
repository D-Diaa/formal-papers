module

public import PaperLib.Probability.BranchingProcess.BranchingBrownianMotion.Process

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.Renewal.CramerLundberg
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Process.Tail.Basic

/-!
# Root Renewal Integral Identity and Extinction Asymptotics for Branching Brownian Motion

Establishes the first-step root renewal integral equation for
`PaperLib.ProbabilityTheory.bbmNeverReachProb`, infinite-horizon convergence of finite-horizon
non-hitting and extinction-non-hitting probabilities, almost-sure unboundedness of leftmost-ray
Brownian displacements on survival, identification of
`PaperLib.ProbabilityTheory.bbmNeverReachProb` with
`PaperLib.ProbabilityTheory.bbmExtinctNeverReachEverProb`, the extinction-probability upper bound
and far-field limit `gwExtinctionProb μ`, the lower bound by the origin-absorbed multiplicative
expectation `PaperLib.ProbabilityTheory.bbmAbsorbedExpectation`, and Dirac offspring benchmarks.

## Main declarations

- `PaperLib.ProbabilityTheory.bbmNeverReachProb_eq_root_integral`.
- `PaperLib.ProbabilityTheory.tendsto_bbmNeverReachByProb_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_bbmExtinctNeverReachProb_atTop`,
  `PaperLib.ProbabilityTheory.bbmExtinctNeverReachEverProb_eq_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.tendsto_bbmExtinctNeverReachProb_atTop_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_le_gwExtinctionProb`,
  `PaperLib.ProbabilityTheory.tendsto_bbmNeverReachProb_atTop`.
- `PaperLib.ProbabilityTheory.bbmExtinctNeverReachProb_le_bbmAbsorbedExpectation`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_dirac_zero_pos`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_dirac_one_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. First-step root renewal decomposition -/

section RootRenewal

private def bbmRootSubtreeCons
    (p : (ℕ × ℝ × (ℕ → C(unitInterval, ℝ))) × (ℕ → BBMSample)) : BBMSample
  | [] => p.1
  | i :: u => p.2 i u

private lemma measurable_bbmRootSubtreeCons : Measurable bbmRootSubtreeCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_bbmRootSubtreeCons (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    ((bbmNodeMeasure μ lam).prod (Measure.infinitePi fun _ : ℕ ↦ bbmMeasure μ lam)).map
        bbmRootSubtreeCons = bbmMeasure μ lam := by
  let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  rw [bbmMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set (ℕ × ℝ × (ℕ → C(unitInterval, ℝ))) := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨w, ⟨hw, hh⟩, heq⟩ ↦ ?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    cases w with
    | nil => simp at hh
    | cons j v =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; simpa [List.tail_cons] using heq ▸ hw
  have hpre : bbmRootSubtreeCons ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, bbmRootSubtreeCons] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_bbmRootSubtreeCons
      (MeasurableSet.pi s.countable_toSet fun u _ ↦ ht u),
    hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ ↦
      MeasurableSet.pi (J i).countable_toSet fun u _ ↦ ht (i :: u)]
  have h_each : ∀ i ∈ I,
      (Measure.infinitePi fun _ : List ℕ ↦ bbmNodeMeasure μ lam)
          (pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) =
        ∏ u ∈ J i, bbmNodeMeasure μ lam (t (i :: u)) := fun i _ ↦
    Measure.infinitePi_pi (fun _ : List ℕ ↦ bbmNodeMeasure μ lam) fun u _ ↦ ht (i :: u)
  rw [Finset.prod_congr rfl h_each]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  have hsC : (∏ i ∈ I, ∏ u ∈ J i, bbmNodeMeasure μ lam (t (i :: u))) =
      ∏ w ∈ sC, bbmNodeMeasure μ lam (t w) := by
    rw [hU, Finset.prod_biUnion hD]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
  rw [hsC]
  by_cases h0 : [] ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ bbmNodeMeasure μ lam (t w)) h0
  · simp [S₀, h0, sC]

private lemma bbmReachesEver_cons_iff {x : ℝ} (hx : 0 < x)
    (ν : ℕ) (τ : ℝ) (hτ : 0 < τ) (w : ℕ → C(unitInterval, ℝ)) (g : ℕ → BBMSample) :
    ¬ bbmReachesEver 0 x (bbmRootSubtreeCons ((ν, τ, w), g)) ↔
      processRunningMax gluedWienerProcess (Real.toNNReal τ) w < x ∧
        ∀ i < ν, ¬ bbmReachesEver 0 (x - gluedWienerProcess (Real.toNNReal τ) w) (g i) := by
  let ω := bbmRootSubtreeCons ((ν, τ, w), g)
  have hω_nil : ω [] = (ν, τ, w) := rfl
  have hω_shift (i : ℕ) : bbmShift [i] ω = g i := by
    funext u; rw [bbmShift_apply]; rfl
  have hdur : bbmLifeDur ω [] = τ := by
    rw [bbmLifeDur_def, bbmLifetime_apply, hω_nil, max_eq_right hτ.le]
  have hroot : (¬ ∃ s ∈ Icc 0 (bbmLifeDur ω []), bbmBirthPos 0 ω [] + bbmDisp ω [] s = x) ↔
      processRunningMax gluedWienerProcess (Real.toNNReal τ) w < x := by
    rw [hdur, bbmBirthPos_nil]
    have hdisp : ∀ s : ℝ, bbmDisp ω [] s = gluedWienerProcess (Real.toNNReal s) w := fun s ↦ by
      rw [bbmDisp_def, bbmWiener_apply, hω_nil]
    simp_rw [hdisp, zero_add]
    have hcont := continuous_gluedWienerProcess w
    constructor
    · intro hno; by_contra! hle
      obtain ⟨s, hs, hmax⟩ := exists_mem_Icc_eq_processRunningMax hcont (Real.toNNReal τ)
      obtain ⟨r, hr, hrval⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) hcont.continuousOn
        ⟨by rw [gluedWienerProcess_zero]; exact hx.le, hle.trans_eq hmax.symm⟩
      exact hno ⟨(r : ℝ), ⟨r.2, (NNReal.coe_le_coe.mpr (hr.2.trans hs.2)).trans_eq
        (Real.coe_toNNReal τ hτ.le)⟩, by simpa [Real.toNNReal_coe] using hrval⟩
    · rintro hlt ⟨s, ⟨_, hsτ⟩, hval⟩
      have hle := le_processRunningMax_of_mem_Icc hcont
        (⟨zero_le, Real.toNNReal_mono hsτ⟩ : Real.toNNReal s ∈ Icc 0 (Real.toNNReal τ))
      linarith
  have hsub (i : ℕ) : (¬ bbmReachesEver 0 (x - gluedWienerProcess (Real.toNNReal τ) w) (g i)) ↔
      ¬ ∃ u : List ℕ, ulamHarrisAlive (bbmOffspring (g i)) u = true ∧
        ∃ s ∈ Icc 0 (bbmLifeDur (g i) u),
          bbmBirthPos (gluedWienerProcess (Real.toNNReal τ) w) (g i) u +
            bbmDisp (g i) u s = x := by
    refine not_congr ?_; simp only [bbmReachesEver_def]
    exact ⟨fun ⟨u, hu, s, hs, hval⟩ ↦ ⟨u, hu, s, hs, by
        rw [← zero_add (gluedWienerProcess (Real.toNNReal τ) w), bbmBirthPos_add_left]; linarith⟩,
      fun ⟨u, hu, s, hs, hval⟩ ↦ ⟨u, hu, s, hs, by
        rw [← zero_add (gluedWienerProcess (Real.toNNReal τ) w), bbmBirthPos_add_left] at hval
        linarith⟩⟩
  rw [bbmReachesEver_def]; push Not
  have hdisp_nil : bbmDisp ω [] (bbmLifeDur ω []) = gluedWienerProcess (Real.toNNReal τ) w := by
    rw [hdur, bbmDisp_def, bbmWiener_apply, hω_nil]
  have hpos (i : ℕ) (u : List ℕ) : bbmBirthPos 0 ω (i :: u) =
      bbmBirthPos (gluedWienerProcess (Real.toNNReal τ) w) (g i) u := by
    rw [bbmBirthPos_cons, zero_add, hω_shift i, hdisp_nil]
  have hlife (i : ℕ) (u : List ℕ) : bbmLifeDur ω (i :: u) = bbmLifeDur (g i) u := by
    rw [← List.singleton_append, ← bbmLifeDur_bbmShift, hω_shift i]
  have hdisp (i : ℕ) (u : List ℕ) (s : ℝ) : bbmDisp ω (i :: u) s = bbmDisp (g i) u s := by
    rw [← List.singleton_append, ← bbmDisp_bbmShift, hω_shift i]
  have halive_iff (i : ℕ) (u : List ℕ) :
      ulamHarrisAlive (bbmOffspring ω) (i :: u) = true ↔
        i < ν ∧ ulamHarrisAlive (bbmOffspring (g i)) u = true := by
    rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq, bbmOffspring_apply,
      ← bbmOffspring_bbmShift, hω_shift i]
    have hnil1 : (ω []).1 = ν := by rw [hω_nil]
    rw [hnil1]
  constructor
  · intro h
    refine ⟨hroot.mp fun ⟨s, hs, hval⟩ ↦ h [] (ulamHarrisAlive_nil _) s hs hval, fun i hi ↦ ?_⟩
    rw [hsub i]; rintro ⟨u, hu, s, hs, hval⟩
    exact h (i :: u) ((halive_iff i u).mpr ⟨hi, hu⟩) s (hlife i u ▸ hs)
      (by rw [hpos i u, hdisp i u s]; exact hval)
  · rintro ⟨hmax, hchildren⟩ u halive s hs hval
    cases u with
    | nil => exact (hroot.mpr hmax) ⟨s, hs, hval⟩
    | cons i v =>
      rw [halive_iff i v] at halive
      exact (hsub i).mp (hchildren i halive.1) ⟨v, halive.2, s, hlife i v ▸ hs,
        by rw [← hpos i v, ← hdisp i v s]; exact hval⟩

/-- **First-step root renewal integral identity** for `bbmNeverReachProb`. -/
theorem bbmNeverReachProb_eq_root_integral (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    bbmNeverReachProb μ lam x =
      ∫ p : ℝ × (ℕ → C(unitInterval, ℝ)),
        (if p.1 ≤ 0 ∨ x ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
         else TauCeti.Probability.pgf id μ
           (bbmNeverReachProb μ lam (x - gluedWienerProcess (Real.toNNReal p.1) p.2)))
        ∂((expMeasure lam).prod stdWienerInfinitePi) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  let P_sub : Measure (ℕ → BBMSample) := Measure.infinitePi fun _ : ℕ ↦ bbmMeasure μ lam
  let E : Set BBMSample := {ω | ¬ bbmReachesEver 0 x ω}
  have hE_meas : MeasurableSet E := (measurableSet_bbmReachesEver 0 x).compl
  have h_prod : bbmNeverReachProb μ lam x =
      ((bbmNodeMeasure μ lam).prod P_sub).real (bbmRootSubtreeCons ⁻¹' E) := by
    rw [bbmNeverReachProb_def, ← map_bbmRootSubtreeCons μ hlam,
      map_measureReal_apply measurable_bbmRootSubtreeCons hE_meas]
  rw [h_prod, ← integral_indicator_one (measurable_bbmRootSubtreeCons hE_meas)]
  have hint_E : Integrable (fun z : (ℕ × ℝ × (ℕ → C(unitInterval, ℝ))) × (ℕ → BBMSample) ↦
      (bbmRootSubtreeCons ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) z)
      ((bbmNodeMeasure μ lam).prod P_sub) :=
    Integrable.indicator (integrable_const (1 : ℝ)) (measurable_bbmRootSubtreeCons hE_meas)
  change ∫ z : (ℕ × ℝ × (ℕ → C(unitInterval, ℝ))) × (ℕ → BBMSample),
      (bbmRootSubtreeCons ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) z
        ∂((bbmNodeMeasure μ lam).prod P_sub) = _
  rw [integral_prod _ hint_E]
  have h_inner_eq (k : ℕ) (τ : ℝ) (w : ℕ → C(unitInterval, ℝ)) (hτ : 0 < τ) :
      (∫ g : ℕ → BBMSample,
        (bbmRootSubtreeCons ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ((k, τ, w), g) ∂P_sub) =
        if processRunningMax gluedWienerProcess (Real.toNNReal τ) w < x then
          (bbmNeverReachProb μ lam (x - gluedWienerProcess (Real.toNNReal τ) w)) ^ k
        else 0 := by
    let G_k : (ℕ → BBMSample) → ℝ := fun g ↦
      (bbmRootSubtreeCons ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ((k, τ, w), g)
    change (∫ g : ℕ → BBMSample, G_k g ∂P_sub) = _
    split_ifs with hmax
    · let y : ℝ := x - gluedWienerProcess (Real.toNNReal τ) w
      let S_ev : Set BBMSample := {ω | ¬ bbmReachesEver 0 y ω}
      have hS_meas : MeasurableSet S_ev := (measurableSet_bbmReachesEver 0 y).compl
      have h_ind_eq : G_k =
          (⋂ i ∈ Finset.range k, {g : ℕ → BBMSample | g i ∈ S_ev}).indicator
            (fun _ ↦ (1 : ℝ)) := by
        classical
        ext g
        simp only [G_k, indicator, mem_preimage, E, mem_ofPred, mem_iInter, Finset.mem_range,
          S_ev, y]
        rw [if_congr (bbmReachesEver_cons_iff hx k τ hτ w g) rfl rfl]; simp [hmax]
      have h_inter_meas :
          MeasurableSet (⋂ i ∈ Finset.range k, {g : ℕ → BBMSample | g i ∈ S_ev}) :=
        MeasurableSet.biInter (Finset.range k).countable_toSet fun i _ ↦
          (measurable_pi_apply i) hS_meas
      rw [h_ind_eq]
      change ∫ g : ℕ → BBMSample,
          (⋂ i ∈ Finset.range k, {g : ℕ → BBMSample | g i ∈ S_ev}).indicator 1 g ∂P_sub = _
      rw [integral_indicator_one h_inter_meas]
      have hindep : iIndepFun (fun i (g : ℕ → BBMSample) ↦ g i) P_sub :=
        iIndepFun_infinitePi (P := fun _ : ℕ ↦ bbmMeasure μ lam) (X := fun _ x ↦ x)
          (fun _ ↦ measurable_id)
      have hmeas_inter := hindep.meas_biInter (S := Finset.range k)
        (s := fun i ↦ (fun g : ℕ → BBMSample ↦ g i) ⁻¹' S_ev)
        fun i _ ↦ ⟨S_ev, hS_meas, rfl⟩
      change P_sub.real (⋂ i ∈ Finset.range k, (fun g : ℕ → BBMSample ↦ g i) ⁻¹' S_ev) = _
      rw [measureReal_def, hmeas_inter, ENNReal.toReal_prod]
      have h_each : ∀ i : ℕ, (P_sub ((fun g : ℕ → BBMSample ↦ g i) ⁻¹' S_ev)).toReal =
          bbmNeverReachProb μ lam y := fun i ↦ by
        rw [← Measure.map_apply (measurable_pi_apply i) hS_meas, Measure.infinitePi_map_eval,
          bbmNeverReachProb_def, measureReal_def]
      simp_rw [h_each, Finset.prod_const, Finset.card_range]
      rfl
    · have h0 : G_k = 0 := by
        classical
        ext g
        simp only [G_k, indicator, mem_preimage, E, mem_ofPred,
          bbmReachesEver_cons_iff hx k τ hτ w g, hmax, false_and, ↓reduceIte, Pi.zero_apply]
      rw [h0]; simp
  have h_ae : (fun q : ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ∫ g : ℕ → BBMSample, (bbmRootSubtreeCons ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) (q, g) ∂P_sub)
      =ᵐ[bbmNodeMeasure μ lam]
      fun q ↦ if q.2.1 ≤ 0 ∨ x ≤ processRunningMax gluedWienerProcess (Real.toNNReal q.2.1) q.2.2
        then 0
        else (bbmNeverReachProb μ lam
          (x - gluedWienerProcess (Real.toNNReal q.2.1) q.2.2)) ^ q.1 := by
    have hpos_ae : ∀ᵐ q ∂bbmNodeMeasure μ lam, 0 < q.2.1 := by
      have hlaw : HasLaw (fun q : ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) ↦ q.2.1)
          (expMeasure lam) (bbmNodeMeasure μ lam) := by
        refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
        rw [bbmNodeMeasure_def]
        change (μ.prod ((expMeasure lam).prod stdWienerInfinitePi)).map (Prod.fst ∘ Prod.snd) =
          expMeasure lam
        rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod]
        simp [Measure.map_fst_prod]
      exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw
    filter_upwards [hpos_ae] with ⟨k, τ, w⟩ hτ
    rw [h_inner_eq k τ w hτ]
    split_ifs with h1 h2 h3
    · exfalso; rcases h2 with hτ0 | hxle <;> linarith
    · rfl
    · rfl
    · exfalso; push Not at h3; linarith
  rw [integral_congr_ae h_ae, bbmNodeMeasure_def]
  have hint_prod : Integrable (fun q : ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      if q.2.1 ≤ 0 ∨ x ≤ processRunningMax gluedWienerProcess (Real.toNNReal q.2.1) q.2.2 then 0
      else (bbmNeverReachProb μ lam (x - gluedWienerProcess (Real.toNNReal q.2.1) q.2.2)) ^ q.1)
      (μ.prod ((expMeasure lam).prod stdWienerInfinitePi)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ⟨k, τ, w⟩ ↦ ?_)
    · have hm_max : Measurable fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
          processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 :=
        continuous_uncurry_processRunningMax_gluedWienerProcess.measurable.comp
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
      have hm_cond : MeasurableSet {q : ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) |
          q.2.1 ≤ 0 ∨ x ≤ processRunningMax gluedWienerProcess (Real.toNNReal q.2.1) q.2.2} :=
        (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).union
          (measurableSet_le measurable_const (hm_max.comp measurable_snd))
      have hm_disp : Measurable fun q : ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) ↦
          gluedWienerProcess (Real.toNNReal q.2.1) q.2.2 :=
        continuous_uncurry_gluedWienerProcess.measurable.comp
          ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))
      exact (Measurable.ite hm_cond measurable_const
        (((measurable_bbmNeverReachProb μ hlam).comp (measurable_const.sub hm_disp)).pow
          measurable_fst)).aestronglyMeasurable
    · split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (bbmNeverReachProb_mem_Icc μ hlam _).1]
        simpa using pow_le_one₀ (bbmNeverReachProb_mem_Icc μ hlam _).1
          (bbmNeverReachProb_mem_Icc μ hlam _).2
  rw [integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun ⟨τ, w⟩ ↦ ?_)
  dsimp only; split_ifs <;> simp [TauCeti.Probability.pgf_def]

end RootRenewal

/-! ### 2. Infinite-horizon limits, leftmost-ray recurrence, and far-field asymptotics -/

section AsymptoticsAndWitnesses

/-- Finite-horizon non-hitting limit: `s_{μ, λ}(x, t) → p_{μ, λ}(x)` as `t → ∞`. -/
theorem tendsto_bbmNeverReachByProb_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam x : ℝ} (hlam : 0 < lam) :
    Tendsto (bbmNeverReachByProb μ lam x) atTop (𝓝 (bbmNeverReachProb μ lam x)) := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  let P := bbmMeasure μ lam
  have hanti : Antitone fun t : ℝ ↦ {ω : BBMSample | ¬ bbmReachesBy 0 x t ω} := by
    intro _ _ h₁₂ ω h hreach
    rw [bbmReachesBy_def] at hreach
    rcases hreach with ⟨u, hu, hb, s, ⟨hs0, hsL⟩, hval⟩
    apply h
    rw [bbmReachesBy_def]
    exact ⟨u, hu, hb.trans h₁₂, s,
      ⟨hs0, hsL.trans (min_le_min_left _ (max_le_max_left 0 (sub_le_sub_right h₁₂ _)))⟩, hval⟩
  have hinter : (⋂ n : ℕ, {ω : BBMSample | ¬ bbmReachesBy 0 x n ω}) =
      {ω : BBMSample | ¬ bbmReachesEver 0 x ω} := by
    ext ω; simp only [mem_iInter, mem_ofPred]
    refine ⟨fun h hreach ↦ ?_, fun h n hreach ↦ h (bbmReachesBy_imp_bbmReachesEver hreach)⟩
    rw [bbmReachesEver_def] at hreach
    rcases hreach with ⟨u, hu, s, ⟨hs0, hsL⟩, hval⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (bbmBirthTime ω u + bbmLifeDur ω u)
    apply h n
    rw [bbmReachesBy_def]
    exact ⟨u, hu, by linarith [bbmLifeDur_nonneg ω u], s,
      ⟨hs0, le_min hsL (le_max_of_le_right (by linarith))⟩, hval⟩
  have ht_nat : Tendsto (fun n : ℕ ↦ bbmNeverReachByProb μ lam x n) atTop
      (𝓝 (bbmNeverReachProb μ lam x)) := by
    have ht_enn := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n : ℕ ↦ {ω : BBMSample | ¬ bbmReachesBy 0 x n ω})
      (fun n ↦ (measurableSet_bbmReachesBy 0 x n).compl.nullMeasurableSet)
      (fun m n hmn ↦ hanti (Nat.cast_le.mpr hmn)) ⟨0, measure_ne_top P _⟩
    rw [hinter] at ht_enn
    have ht_real := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht_enn
    rw [bbmNeverReachProb_def, measureReal_def]
    exact ht_real.congr fun n ↦ by
      dsimp only [Function.comp_apply, P]
      rw [bbmNeverReachByProb_def, measureReal_def]
  rw [Metric.tendsto_atTop] at ht_nat ⊢; intro ε hε
  obtain ⟨N, hN⟩ := ht_nat ε hε
  refine ⟨N, fun t ht ↦ ?_⟩
  have h1 := bbmNeverReachProb_le_bbmNeverReachByProb μ hlam x t
  have h2 : bbmNeverReachByProb μ lam x t ≤ bbmNeverReachByProb μ lam x N := by
    rw [bbmNeverReachByProb_def, bbmNeverReachByProb_def]
    exact measureReal_mono (hanti ht)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (bbmNeverReachProb_le_bbmNeverReachByProb μ hlam x N))] at hN'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private noncomputable def leftmostInfiniteRay (ν : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => by
      classical
      exact if h : ∃ i < ν (leftmostInfiniteRay ν k),
          ∀ n : ℕ, 0 < ulamHarrisGenSize (ulamHarrisShift (leftmostInfiniteRay ν k ++ [i]) ν) n
        then leftmostInfiniteRay ν k ++ [Nat.find h]
        else leftmostInfiniteRay ν k ++ [0]

private lemma leftmostInfiniteRay_eq_snoc (ν : List ℕ → ℕ) (k : ℕ) :
    ∃ i : ℕ, leftmostInfiniteRay ν (k + 1) = leftmostInfiniteRay ν k ++ [i] := by
  classical
  dsimp only [leftmostInfiniteRay]
  by_cases h : ∃ i < ν (leftmostInfiniteRay ν k),
      ∀ n : ℕ, 0 < ulamHarrisGenSize (ulamHarrisShift (leftmostInfiniteRay ν k ++ [i]) ν) n <;>
    simp only [h, ↓reduceDIte]
  exacts [⟨Nat.find h, rfl⟩, ⟨0, rfl⟩]

private lemma leftmostInfiniteRay_length (ν : List ℕ → ℕ) :
    ∀ k : ℕ, (leftmostInfiniteRay ν k).length = k
  | 0 => rfl
  | k + 1 => by
    obtain ⟨i, hi⟩ := leftmostInfiniteRay_eq_snoc ν k
    simp [hi, leftmostInfiniteRay_length ν k]

private lemma leftmostInfiniteRay_injective (ν : List ℕ → ℕ) :
    Function.Injective (leftmostInfiniteRay ν) := fun a b hab ↦ by
  simpa [leftmostInfiniteRay_length] using congrArg List.length hab

private lemma leftmostInfiniteRay_step_alive (ν : List ℕ → ℕ)
    (hsurv : HasInfiniteUlamHarrisRay ν) :
    ∀ k : ℕ, ulamHarrisAlive ν (leftmostInfiniteRay ν k) = true ∧
      ∀ n : ℕ, 0 < ulamHarrisGenSize (ulamHarrisShift (leftmostInfiniteRay ν k) ν) n
  | 0 => ⟨ulamHarrisAlive_nil ν, by simpa [leftmostInfiniteRay, ulamHarrisShift_nil] using
      (hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos ν).mp hsurv⟩
  | k + 1 => by
    classical
    obtain ⟨halive_k, hpos_k⟩ := leftmostInfiniteRay_step_alive ν hsurv k
    have hex : ∃ i < ν (leftmostInfiniteRay ν k),
        ∀ n : ℕ, 0 < ulamHarrisGenSize (ulamHarrisShift (leftmostInfiniteRay ν k ++ [i]) ν) n := by
      by_contra! hnot
      have hfin : ∀ i : ℕ, ∃ m : ℕ, i < (ulamHarrisShift (leftmostInfiniteRay ν k) ν) [] →
          ulamHarrisGenSize
            (ulamHarrisShift [i] (ulamHarrisShift (leftmostInfiniteRay ν k) ν)) m = 0 := fun i ↦ by
        by_cases hi : i < (ulamHarrisShift (leftmostInfiniteRay ν k) ν) []
        · rw [← ulamHarrisShift_append]
          obtain ⟨m, hm⟩ := hnot i (by simpa [ulamHarrisShift_apply] using hi)
          exact ⟨m, fun _ ↦ Nat.eq_zero_of_le_zero hm⟩
        · exact ⟨0, fun hc ↦ (hi hc).elim⟩
      choose f hf using hfin
      let M : ℕ := (Finset.range ((ulamHarrisShift (leftmostInfiniteRay ν k) ν) [])).sup f
      have hz : ulamHarrisGenSize (ulamHarrisShift (leftmostInfiniteRay ν k) ν) (M + 1) = 0 := by
        rw [ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h0 := hf i (Finset.mem_range.mp hi)
        have hgen (m : ℕ) (hm : f i ≤ m) : ulamHarrisGenSize
            (ulamHarrisShift [i] (ulamHarrisShift (leftmostInfiniteRay ν k) ν)) m = 0 := by
          induction hm with
          | refl => exact h0
          | @step m _ ihm =>
            rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at ihm ⊢
            rw [ulamHarrisGenFinset_succ, ihm, Finset.biUnion_empty]
        exact hgen M (Finset.le_sup hi)
      exact (hpos_k (M + 1)).ne' hz
    dsimp only [leftmostInfiniteRay]; simp only [hex, ↓reduceDIte]
    have hspec := Nat.find_spec hex
    refine ⟨?_, hspec.2⟩
    rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨halive_k, hspec.1⟩

private def bbmZipTriple
    (t : (List ℕ → ℕ) × (List ℕ → ℝ) × (List ℕ → (ℕ → C(unitInterval, ℝ)))) : BBMSample :=
  fun u ↦ (t.1 u, t.2.1 u, t.2.2 u)

private lemma measurable_bbmZipTriple : Measurable bbmZipTriple :=
  measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u).comp measurable_fst |>.prodMk <|
    ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd))

@[simp]
private lemma bbmOffspring_bbmZipTriple (ν : List ℕ → ℕ) (τ : List ℕ → ℝ)
    (w : List ℕ → (ℕ → C(unitInterval, ℝ))) :
    bbmOffspring (bbmZipTriple (ν, τ, w)) = ν := by ext u; simp [bbmZipTriple]

private lemma bbmMeasure_prod_split (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    bbmMeasure μ lam =
      ((gwTreeMeasure μ).prod
        ((Measure.infinitePi fun _ : List ℕ ↦ expMeasure lam).prod
          (Measure.infinitePi fun _ : List ℕ ↦ stdWienerInfinitePi))).map bbmZipTriple := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℝ × (ℕ → C(unitInterval, ℝ))) (List ℕ)
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℕ → C(unitInterval, ℝ)) (List ℕ)
  have h1 : (bbmMeasure μ lam).map e1 = (gwTreeMeasure μ).prod (Measure.infinitePi fun _ : List ℕ ↦
      (expMeasure lam).prod stdWienerInfinitePi) := by
    rw [bbmMeasure_def, gwTreeMeasure_def]; simp_rw [bbmNodeMeasure_def]
    exact infinitePi_prod_map_arrowProdEquivProdArrow _ _
  have h2 : (Measure.infinitePi fun _ : List ℕ ↦ (expMeasure lam).prod stdWienerInfinitePi).map e2 =
      (Measure.infinitePi fun _ : List ℕ ↦ expMeasure lam).prod
        (Measure.infinitePi fun _ : List ℕ ↦ stdWienerInfinitePi) :=
    infinitePi_prod_map_arrowProdEquivProdArrow _ _
  have h3 : (bbmMeasure μ lam).map (Prod.map id e2 ∘ e1) =
      (gwTreeMeasure μ).prod
        ((Measure.infinitePi fun _ : List ℕ ↦ expMeasure lam).prod
          (Measure.infinitePi fun _ : List ℕ ↦ stdWienerInfinitePi)) := by
    rw [← Measure.map_map (measurable_id.prodMap e2.measurable) e1.measurable, h1,
      ← Measure.map_prod_map _ _ measurable_id e2.measurable, Measure.map_id, h2]
  have hcomp : bbmZipTriple ∘ (Prod.map id e2 ∘ e1) = id := by ext ω u <;> rfl
  rw [← h3, Measure.map_map measurable_bbmZipTriple
    ((measurable_id.prodMap e2.measurable).comp e1.measurable), hcomp, Measure.map_id]

private lemma ae_tendsto_sum_expMeasure_atTop {lam : ℝ} (hlam : 0 < lam)
    (ray : ℕ → List ℕ) (hray : Function.Injective ray) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : List ℕ ↦ expMeasure lam),
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, max 0 (τ (ray k))) atTop atTop := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ expMeasure lam
  have hind : iIndepFun (fun k (τ : List ℕ → ℝ) ↦ τ (ray k)) P₂ :=
    (iIndepFun_infinitePi (P := fun _ : List ℕ ↦ expMeasure lam) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)).precomp hray
  let S (k : ℕ) : Set (List ℕ → ℝ) := {τ | 1 ≤ τ (ray k)}
  have hSm (k : ℕ) : MeasurableSet (S k) := (measurable_pi_apply (ray k)) measurableSet_Ici
  have hSind : iIndepSet S P₂ :=
    (iIndepSet_iff_meas_biInter hSm).mpr fun s ↦
      hind.meas_biInter (s := fun i ↦ (fun τ : List ℕ → ℝ ↦ τ (ray i)) ⁻¹' Ici 1)
        fun _ _ ↦ ⟨Ici 1, measurableSet_Ici, rfl⟩
  have hprob_each (k : ℕ) : P₂ (S k) = ENNReal.ofReal (Real.exp (-lam)) := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ expMeasure lam) (ray k)
    rw [show S k = (fun τ : List ℕ → ℝ ↦ τ (ray k)) ⁻¹' Ici 1 from rfl,
      ← Measure.map_apply (measurable_pi_apply (ray k)) measurableSet_Ici, hmp.map_eq]
    have hnull : expMeasure lam (Ici (1 : ℝ) \ Ioi 1) = 0 := by
      have := TauCeti.Probability.nullSingletonClass_expMeasure lam
      rw [Ici_sdiff_Ioi_same]; exact measure_singleton 1
    rw [← measure_eq_measure_of_null_sdiff Ioi_subset_Ici_self hnull,
      TauCeti.Probability.measure_Ioi_expMeasure hlam 1, ite_eq_left zero_le_one, mul_one]
  have hsum_top : (∑' k : ℕ, P₂ (S k)) = ∞ := by
    simp_rw [hprob_each]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hlim := ProbabilityTheory.measure_limsup_eq_one hSm hSind hsum_top
  have h_inter_meas : MeasurableSet (⋂ n : ℕ, ⋃ i : ℕ, ⋃ (_ : n ≤ i), S i) :=
    MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hSm i
  have hlim_inter : P₂ (⋂ n : ℕ, ⋃ i : ℕ, ⋃ (_ : n ≤ i), S i) = 1 := by
    simpa only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, ge_iff_le] using hlim
  have hae : ∀ᵐ τ ∂P₂, ∀ n : ℕ, ∃ k ≥ n, 1 ≤ τ (ray k) := by
    have hae' : ∀ᵐ τ ∂P₂, τ ∈ (⋂ n : ℕ, ⋃ i : ℕ, ⋃ (_ : n ≤ i), S i) :=
      (mem_ae_iff_prob_eq_one h_inter_meas).mpr hlim_inter
    filter_upwards [hae'] with τ hτ n
    rw [mem_iInter] at hτ
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hτ n)
    obtain ⟨hkn, hmem⟩ := mem_iUnion.mp hk
    exact ⟨k, hkn, hmem⟩
  filter_upwards [hae] with τ hfreq
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨m, hm⟩ := exists_nat_ge M
  have hex_k : ∀ q : ℕ, ∃ N : ℕ, (q : ℝ) ≤ ∑ k ∈ Finset.range N, max 0 (τ (ray k)) := by
    intro q; induction q with
    | zero => exact ⟨0, by simp⟩
    | succ q ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨k, hkN, hk1⟩ := hfreq N; refine ⟨k + 1, ?_⟩
      have hsplit : ∑ j ∈ Finset.range (k + 1), max 0 (τ (ray j)) =
          (∑ j ∈ Finset.range N, max 0 (τ (ray j))) +
            ∑ j ∈ Finset.range (k + 1) \ Finset.range N, max 0 (τ (ray j)) := by
        rw [← Finset.sum_sdiff (Finset.range_mono (by omega : N ≤ k + 1)), add_comm]
      have htail : 1 ≤ ∑ j ∈ Finset.range (k + 1) \ Finset.range N, max 0 (τ (ray j)) :=
        (le_max_of_le_right hk1).trans
          (Finset.single_le_sum (f := fun j ↦ max 0 (τ (ray j))) (fun _ _ ↦ le_max_left 0 _)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k),
              fun h ↦ (Finset.mem_range.mp h).not_ge hkN⟩))
      rw [hsplit, Nat.cast_succ]; linarith
  obtain ⟨N₀, hN₀⟩ := hex_k m
  exact ⟨N₀, fun N hN ↦ hm.trans (hN₀.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hN) fun _ _ _ ↦ le_max_left 0 _))⟩

private lemma ae_unbounded_ray_sum_wiener
    (ray : ℕ → List ℕ) (hray : Function.Injective ray)
    (t : ℕ → ℝ≥0) (ht_top : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (t k : ℝ)) atTop atTop) :
    ∀ᵐ w ∂(Measure.infinitePi fun _ : List ℕ ↦ stdWienerInfinitePi),
      ∀ M : ℕ, ∃ N : ℕ, (M : ℝ) ≤ ∑ k ∈ Finset.range N, gluedWienerProcess (t k) (w (ray k)) := by
  let P₃ : Measure (List ℕ → (ℕ → C(unitInterval, ℝ))) :=
    Measure.infinitePi fun _ : List ℕ ↦ stdWienerInfinitePi
  let Z (k : ℕ) (w : List ℕ → (ℕ → C(unitInterval, ℝ))) : ℝ :=
    gluedWienerProcess (t k) (w (ray k))
  have hZ_meas (k : ℕ) : Measurable (Z k) :=
    (measurable_gluedWienerProcess (t k)).comp (measurable_pi_apply (ray k))
  have hZ_indep : iIndepFun Z P₃ :=
    ((iIndepFun_infinitePi (P := fun _ : List ℕ ↦ stdWienerInfinitePi)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp hray).comp
      (fun k u ↦ gluedWienerProcess (t k) u) fun k ↦ measurable_gluedWienerProcess (t k)
  have hZ_law (k : ℕ) : HasLaw (Z k) (gaussianReal 0 (t k)) P₃ := by
    have h0' : HasLaw (fun u : ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess (t k) u)
        (gaussianReal 0 (t k)) stdWienerInfinitePi := by
      simpa [tsub_zero] using (hasLaw_sub_gluedWienerProcess (zero_le : (0 : ℝ≥0) ≤ t k)).congr
        (Eventually.of_forall fun u ↦ by simp [gluedWienerProcess_zero])
    exact h0'.comp (measurePreserving_eval_infinitePi
      (fun _ : List ℕ ↦ stdWienerInfinitePi) (ray k)).hasLaw
  let E : Set (List ℕ → (ℕ → C(unitInterval, ℝ))) :=
    {w | ∀ M : ℕ, ∃ N : ℕ, (M : ℝ) ≤ ∑ k ∈ Finset.range N, Z k w}
  have hE_tail : MeasurableSet[TauCeti.Probability.tailProcess Z] E := by
    rw [TauCeti.Probability.tailProcess_eq_iInf_tailFamily, MeasurableSpace.measurableSet_iInf]
    intro m
    have hE_eq : E = ⋂ M : ℕ, ⋃ N : {N : ℕ // m ≤ N},
        {w | (M : ℝ) ≤ ∑ k ∈ Finset.Ico m N.1, Z k w} := by
      ext w; simp only [E, mem_ofPred, mem_iInter, mem_iUnion]; constructor
      · intro hw M
        obtain ⟨K, hK⟩ := hw (M + ⌈|∑ k ∈ Finset.range m, Z k w|⌉₊ +
          ⌈∑ k ∈ Finset.range m, |Z k w|⌉₊ + 1)
        have hmK : m ≤ K := by
          by_contra! hKm
          have hle := (Finset.sum_le_sum fun k _ ↦ le_abs_self (Z k w)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKm.le)
              fun _ _ _ ↦ abs_nonneg _)
          have h2 := Nat.le_ceil (∑ k ∈ Finset.range m, |Z k w|)
          push_cast at hK
          linarith [Nat.cast_nonneg (α := ℝ) ⌈|∑ k ∈ Finset.range m, Z k w|⌉₊]
        refine ⟨⟨K, hmK⟩, ?_⟩
        have hsplit := (Finset.sum_range_add_sum_Ico (fun k ↦ Z k w) hmK).symm
        have h1 := Nat.le_ceil |∑ k ∈ Finset.range m, Z k w|
        push_cast at hK
        linarith [le_abs_self (∑ k ∈ Finset.range m, Z k w),
          Nat.cast_nonneg (α := ℝ) ⌈∑ k ∈ Finset.range m, |Z k w|⌉₊]
      · intro hw M
        obtain ⟨⟨N, hmN⟩, hN⟩ := hw (M + ⌈|∑ k ∈ Finset.range m, Z k w|⌉₊)
        refine ⟨N, ?_⟩
        have hsplit := (Finset.sum_range_add_sum_Ico (fun k ↦ Z k w) hmN).symm
        have h1 := Nat.le_ceil |∑ k ∈ Finset.range m, Z k w|
        push_cast at hN; linarith [neg_le_abs (∑ k ∈ Finset.range m, Z k w)]
    rw [hE_eq]
    refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
      measurableSet_le measurable_const
        (Finset.measurable_sum (Finset.Ico m N.1) fun k hk ↦
          TauCeti.Probability.measurable_tailFamily_of_le (Finset.mem_Ico.mp hk).1)
  have hE_tail' :
      MeasurableSet[limsup (fun k ↦ MeasurableSpace.comap (Z k) inferInstance) atTop] E := by
    rwa [← TauCeti.Probability.tailProcess_eq_limsup]
  have hEm : MeasurableSet E :=
    (TauCeti.Probability.tailProcess_le_ambient 0 fun k _ ↦ hZ_meas k) E hE_tail
  have hzo : P₃ E = 0 ∨ P₃ E = 1 :=
    measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun k ↦ (hZ_meas k).comap_le) hZ_indep.iIndep hE_tail'
  have hE_ne_zero : P₃ E ≠ 0 := by
    intro hzero
    have hcompl : P₃ Eᶜ = 1 := by rw [measure_compl hEm (measure_ne_top P₃ _), hzero]; simp
    have hEc : Eᶜ = ⋃ M : ℕ, {w | ∀ N : ℕ, ∑ k ∈ Finset.range N, Z k w < M} := by ext w; simp [E]
    have hlt_one : P₃ (⋃ M : ℕ, {w | ∀ N : ℕ, ∑ k ∈ Finset.range N, Z k w < M}) ≤
        ENNReal.ofReal (1 / 2) := by
      have hlim_M := tendsto_measure_iUnion_atTop (μ := P₃) (s := fun M : ℕ ↦
        {w | ∀ N : ℕ, ∑ k ∈ Finset.range N, Z k w < M})
        fun _ _ hab _ hw N ↦ (mem_ofPred.mp hw N).trans_le (Nat.cast_le.mpr hab)
      refine le_of_tendsto_of_tendsto' hlim_M tendsto_const_nhds fun M ↦ ?_
      have hsum_law_pi (N : ℕ) :
          HasLaw (∑ k ∈ Finset.range N, Z k)
            (gaussianReal 0 (∑ k ∈ Finset.range N, t k)) P₃ := by
        induction N with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, gaussianReal_zero_var]
          refine ⟨measurable_const.aemeasurable, ?_⟩
          have hz : (0 : (List ℕ → (ℕ → C(unitInterval, ℝ))) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
          rw [hz, Measure.map_const, measure_univ, one_smul]
        | succ N ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hindN : IndepFun (∑ k ∈ Finset.range N, Z k) (Z N) P₃ :=
            hZ_indep.indepFun_finsetSum_of_notMem hZ_meas (Finset.notMem_range_self (n := N))
          simpa [zero_add] using HasLaw.mk (ih.aemeasurable.add (hZ_meas N).aemeasurable)
            (gaussianReal_add_gaussianReal_of_indepFun hindN ih (hZ_law N))
      have hsum_law (N : ℕ) :
          HasLaw (fun w ↦ ∑ k ∈ Finset.range N, Z k w)
            (gaussianReal 0 (∑ k ∈ Finset.range N, t k)) P₃ := by
        have hfn : (fun w ↦ ∑ k ∈ Finset.range N, Z k w) = ∑ k ∈ Finset.range N, Z k := by
          ext w; simp [Finset.sum_apply]
        rw [hfn]
        exact hsum_law_pi N
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp ht_top 1
      have hpos : ∀ N ≥ N₀, 0 < ∑ k ∈ Finset.range N, t k := fun N hN ↦ by
        rw [← NNReal.coe_pos]; push_cast; linarith [hN₀ N hN]
      have hlim_N : Tendsto (fun N : ℕ ↦ P₃ {w | ∑ k ∈ Finset.range N, Z k w < M}) atTop
          (𝓝 (ENNReal.ofReal (1 / 2))) := by
        have hreal : Tendsto (fun N : ℕ ↦
            cdf (gaussianReal 0 (∑ k ∈ Finset.range N, t k)) M) atTop (𝓝 (1 / 2)) := by
          have hden : Tendsto (fun N : ℕ ↦
              √(2 * ((∑ k ∈ Finset.range N, t k : ℝ≥0) : ℝ))) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.pos_mul_atTop zero_lt_two
              (by simpa only [NNReal.coe_sum] using ht_top))
          have herf : Tendsto (fun N : ℕ ↦
              TauCeti.Real.erf ((M : ℝ) / √(2 * ((∑ k ∈ Finset.range N, t k : ℝ≥0) : ℝ))))
              atTop (𝓝 (TauCeti.Real.erf 0)) :=
            (TauCeti.Real.continuous_erf.tendsto 0).comp
              ((tendsto_const_nhds (x := (M : ℝ))).div_atTop hden)
          have hlim_half : Tendsto (fun N : ℕ ↦
              (1 + TauCeti.Real.erf ((M : ℝ) / √(2 * ((∑ k ∈ Finset.range N, t k : ℝ≥0) : ℝ)))) /
                2) atTop (𝓝 ((1 + TauCeti.Real.erf 0) / 2)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).add herf).div_const 2
          rw [TauCeti.Real.erf_zero, add_zero] at hlim_half
          refine hlim_half.congr' (eventually_ge_atTop N₀ |>.mono fun N hN ↦ ?_)
          simpa [sub_zero] using (TauCeti.Probability.cdf_gaussianReal_eq 0 (hpos N hN).ne' M).symm
        have heq_P : (fun N : ℕ ↦ P₃ {w | ∑ k ∈ Finset.range N, Z k w < M}) =ᶠ[atTop]
            fun N : ℕ ↦ ENNReal.ofReal (cdf (gaussianReal 0 (∑ k ∈ Finset.range N, t k)) M) := by
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have := nullSingletonClass_gaussianReal (μ := 0) (hpos N hN).ne'
          have hnull : gaussianReal 0 (∑ k ∈ Finset.range N, t k)
              (Iic (M : ℝ) \ Iio (M : ℝ)) = 0 := by
            rw [Iic_sdiff_Iio_same]; exact measure_singleton (M : ℝ)
          have hIio_eq : gaussianReal 0 (∑ k ∈ Finset.range N, t k) (Iio (M : ℝ)) =
              gaussianReal 0 (∑ k ∈ Finset.range N, t k) (Iic (M : ℝ)) :=
            measure_eq_measure_of_null_sdiff Iio_subset_Iic_self hnull
          have hset : {w | ∑ k ∈ Finset.range N, Z k w < (M : ℝ)} =
              (fun w ↦ ∑ k ∈ Finset.range N, Z k w) ⁻¹' Iio (M : ℝ) := rfl
          rw [hset, ← Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ hZ_meas k)
              measurableSet_Iio, (hsum_law N).map_eq, hIio_eq,
            cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ((ENNReal.continuous_ofReal.tendsto (1 / 2)).comp hreal).congr' heq_P.symm
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_N fun N ↦
        measure_mono fun w (hw : w ∈ {w | ∀ n, ∑ k ∈ Finset.range n, Z k w < M}) ↦
          (mem_ofPred.mp hw) N
    rw [← hEc, hcompl] at hlt_one
    have h1 : (1 : ℝ) ≤ 1 / 2 := by
      simpa using (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt_one)
    norm_num at h1
  exact (mem_ae_iff_prob_eq_one hEm).mpr (hzo.resolve_left hE_ne_zero)

private lemma bbmBirthPos_ray_eq_sum (ν : List ℕ → ℕ)
    (τ : List ℕ → ℝ) (w : List ℕ → (ℕ → C(unitInterval, ℝ))) (N : ℕ) :
    bbmBirthPos 0 (fun u ↦ (ν u, τ u, w u)) (leftmostInfiniteRay ν N) =
      ∑ k ∈ Finset.range N,
        gluedWienerProcess (Real.toNNReal (max 0 (τ (leftmostInfiniteRay ν k))))
          (w (leftmostInfiniteRay ν k)) := by
  induction N with
  | zero => simp [leftmostInfiniteRay]
  | succ N ih =>
    obtain ⟨i, hi⟩ := leftmostInfiniteRay_eq_snoc ν N
    rw [hi, bbmBirthPos_snoc, ih, Finset.sum_range_succ]
    simp [bbmDisp_def, bbmLifeDur_def]

private lemma bbmBirthTime_ray_eq_sum (ν : List ℕ → ℕ)
    (τ : List ℕ → ℝ) (w : List ℕ → (ℕ → C(unitInterval, ℝ))) (N : ℕ) :
    bbmBirthTime (fun u ↦ (ν u, τ u, w u)) (leftmostInfiniteRay ν N) =
      ∑ k ∈ Finset.range N, max 0 (τ (leftmostInfiniteRay ν k)) := by
  induction N with
  | zero => simp [leftmostInfiniteRay]
  | succ N ih =>
    obtain ⟨i, hi⟩ := leftmostInfiniteRay_eq_snoc ν N
    rw [hi, bbmBirthTime_snoc, bbmDeathTime_def, ih, Finset.sum_range_succ]
    simp [bbmLifeDur_def]

private lemma ae_bbmExtinctBy_iff_not_hasInfiniteUlamHarrisRay (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) :
    {ω : BBMSample | ∃ n : ℕ, bbmExtinctBy ω n} =ᵐ[bbmMeasure μ lam]
      {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  let _ := isProbabilityMeasure_expMeasure hlam
  have hsub1 : {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} ⊆
      {ω : BBMSample | ∃ n : ℕ, bbmExtinctBy ω n} := fun ω hnot ↦ by
    have hfin : (ulamHarrisAliveSet (bbmOffspring ω)).Finite := by
      by_contra hinf
      exact hnot ((hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet _).mpr hinf)
    obtain ⟨B, hB⟩ := (hfin.image (bbmDeathTime ω)).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_ge B
    refine ⟨n, ?_⟩
    rw [bbmExtinctBy_def]
    exact fun u hu ↦ (hB ⟨u, hu, rfl⟩).trans hn
  have hm_ev : MeasurableSet {ω : BBMSample | (∃ n : ℕ, bbmExtinctBy ω n) →
      ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} := by
    let B : Set BBMSample := ⋃ n : ℕ, {ω : BBMSample | bbmExtinctBy ω n}
    have hB : MeasurableSet B := MeasurableSet.iUnion fun n ↦ measurableSet_bbmExtinctBy n
    rw [show {ω : BBMSample | (∃ n : ℕ, bbmExtinctBy ω n) →
        ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} =
        Bᶜ ∪ (bbmOffspring ⁻¹' {ν : List ℕ → ℕ | HasInfiniteUlamHarrisRay ν})ᶜ by
      ext ω; simp [B, imp_iff_not_or]]
    exact hB.compl.union
      (measurableSet_hasInfiniteUlamHarrisRay.preimage measurable_bbmOffspring).compl
  have h_ae_diff : ∀ᵐ ω ∂bbmMeasure μ lam,
      (∃ n : ℕ, bbmExtinctBy ω n) → ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) := by
    rw [bbmMeasure_prod_split μ hlam, ae_map_iff measurable_bbmZipTriple.aemeasurable hm_ev]
    refine (Measure.ae_prod_iff_ae_ae (hm_ev.preimage measurable_bbmZipTriple)).mpr ?_
    filter_upwards with ν
    by_cases hsurv : HasInfiniteUlamHarrisRay ν
    · refine (Measure.ae_prod_iff_ae_ae (hm_ev.preimage
        (measurable_bbmZipTriple.comp (measurable_const.prodMk measurable_id)))).mpr ?_
      filter_upwards [ae_tendsto_sum_expMeasure_atTop hlam (leftmostInfiniteRay ν)
        (leftmostInfiniteRay_injective ν)] with τ hτ_top
      filter_upwards with w ⟨n, hn⟩ _
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hτ_top (n + 1)
      have halive_ray : ulamHarrisAlive (bbmOffspring (bbmZipTriple (ν, τ, w)))
          (leftmostInfiniteRay ν (N + 1)) = true := by
        simpa using (leftmostInfiniteRay_step_alive ν hsurv (N + 1)).1
      rw [bbmExtinctBy_def] at hn
      have hd : bbmDeathTime (bbmZipTriple (ν, τ, w)) (leftmostInfiniteRay ν (N + 1)) ≤ n :=
        hn (leftmostInfiniteRay ν (N + 1)) halive_ray
      have hle_b : (n : ℝ) + 1 ≤
          bbmBirthTime (bbmZipTriple (ν, τ, w)) (leftmostInfiniteRay ν (N + 1)) := by
        rw [show bbmZipTriple (ν, τ, w) = fun u ↦ (ν u, τ u, w u) from rfl, bbmBirthTime_ray_eq_sum]
        exact hN (N + 1) (Nat.le_succ N)
      linarith [bbmBirthTime_le_bbmDeathTime (bbmZipTriple (ν, τ, w))
        (leftmostInfiniteRay ν (N + 1))]
    · refine Eventually.of_forall fun ⟨τ, w⟩ _ h ↦ ?_
      change HasInfiniteUlamHarrisRay (bbmOffspring (bbmZipTriple (ν, τ, w))) at h
      simpa using hsurv (by simpa using h)
  filter_upwards [h_ae_diff] with ω hdir
  exact ⟨fun h ↦ hdir h, fun h ↦ hsub1 h⟩

/-- Infinite-horizon limit of `r_{μ, λ}(x, t)` as `t → ∞`: `r_{μ, λ}(x, t) → r^∞_{μ, λ}(x)`. -/
theorem tendsto_bbmExtinctNeverReachProb_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam x : ℝ} (hlam : 0 < lam) :
    Tendsto (bbmExtinctNeverReachProb μ lam x) atTop
      (𝓝 (bbmExtinctNeverReachEverProb μ lam x)) := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam; let P := bbmMeasure μ lam
  have hset_eq (t : ℝ) : {ω : BBMSample | bbmExtinctBy ω t ∧ ¬ bbmReachesBy 0 x t ω} =
      {ω : BBMSample | bbmExtinctBy ω t ∧ ¬ bbmReachesEver 0 x ω} := by
    ext ω; exact and_congr_right fun hext ↦ not_congr
      ⟨bbmReachesBy_imp_bbmReachesEver, bbmReachesEver_imp_bbmReachesBy_of_bbmExtinctBy hext⟩
  have hmono : Monotone fun t : ℝ ↦
      {ω : BBMSample | bbmExtinctBy ω t ∧ ¬ bbmReachesEver 0 x ω} := by
    intro _ _ h₁₂ _ ⟨hext, hno⟩
    rw [bbmExtinctBy_def] at hext
    refine ⟨?_, hno⟩
    rw [bbmExtinctBy_def]
    exact fun u hu ↦ (hext u hu).trans h₁₂
  have hunion : (⋃ n : ℕ, {ω : BBMSample | bbmExtinctBy ω n ∧ ¬ bbmReachesEver 0 x ω}) =ᵐ[P]
      {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) ∧ ¬ bbmReachesEver 0 x ω} := by
    have heq_lhs : (⋃ n : ℕ, {ω : BBMSample | bbmExtinctBy ω n ∧ ¬ bbmReachesEver 0 x ω}) =
        {ω : BBMSample | ∃ n : ℕ, bbmExtinctBy ω n} ∩ {ω : BBMSample | ¬ bbmReachesEver 0 x ω} := by
      ext ω; simp
    rw [heq_lhs]
    exact (ae_bbmExtinctBy_iff_not_hasInfiniteUlamHarrisRay μ hlam).inter EventuallyEqSet.rfl
  have ht_nat : Tendsto (fun n : ℕ ↦ P.real {ω | bbmExtinctBy ω n ∧ ¬ bbmReachesEver 0 x ω}) atTop
      (𝓝 (bbmExtinctNeverReachEverProb μ lam x)) := by
    have ht_enn := tendsto_measure_iUnion_atTop (μ := P) fun m n hmn ↦ hmono (Nat.cast_le.mpr hmn)
    rw [measure_congr hunion] at ht_enn
    have ht_real := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht_enn
    rw [bbmExtinctNeverReachEverProb_def, measureReal_def]
    exact ht_real.congr fun n ↦ by
      dsimp only [Function.comp_apply, P]
      rw [measureReal_def]
  have hle_lim (t : ℝ) :
      bbmExtinctNeverReachProb μ lam x t ≤ bbmExtinctNeverReachEverProb μ lam x := by
    rw [bbmExtinctNeverReachProb_def, hset_eq t, bbmExtinctNeverReachEverProb_def,
      measureReal_def, measureReal_def, ← measure_congr hunion]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge t; exact mem_iUnion.mpr ⟨n, hmono hn hω⟩
  rw [Metric.tendsto_atTop] at ht_nat ⊢; intro ε hε
  obtain ⟨N, hN⟩ := ht_nat ε hε; refine ⟨N, fun t ht ↦ ?_⟩
  have h1 : bbmExtinctNeverReachProb μ lam x N ≤ bbmExtinctNeverReachProb μ lam x t := by
    rw [bbmExtinctNeverReachProb_def, hset_eq N, bbmExtinctNeverReachProb_def, hset_eq t]
    exact measureReal_mono (hmono ht)
  have hN_eq : bbmExtinctNeverReachProb μ lam x N =
      P.real {ω | bbmExtinctBy ω N ∧ ¬ bbmReachesEver 0 x ω} := by
    rw [bbmExtinctNeverReachProb_def, hset_eq N]
  have hN' := hN N le_rfl
  rw [← hN_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_lim N))] at hN'
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_lim t))]; linarith

/-- **Leftmost-ray Brownian recurrence on survival**: `r^∞_{μ, λ}(x) = p_{μ, λ}(x)` for `x ≥ 0`. -/
theorem bbmExtinctNeverReachEverProb_eq_bbmNeverReachProb (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    bbmExtinctNeverReachEverProb μ lam x = bbmNeverReachProb μ lam x := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  let _ := isProbabilityMeasure_expMeasure hlam
  have hm_ev : MeasurableSet {ω : BBMSample |
      HasInfiniteUlamHarrisRay (bbmOffspring ω) → bbmReachesEver 0 x ω} := by
    rw [show {ω : BBMSample | HasInfiniteUlamHarrisRay (bbmOffspring ω) → bbmReachesEver 0 x ω} =
        (bbmOffspring ⁻¹' {ν : List ℕ → ℕ | HasInfiniteUlamHarrisRay ν})ᶜ ∪
          {ω : BBMSample | bbmReachesEver 0 x ω} by ext ω; simp [imp_iff_not_or]]
    exact (measurableSet_hasInfiniteUlamHarrisRay.preimage measurable_bbmOffspring).compl.union
      (measurableSet_bbmReachesEver 0 x)
  have h_ae_surv_reaches : ∀ᵐ ω ∂bbmMeasure μ lam,
      HasInfiniteUlamHarrisRay (bbmOffspring ω) → bbmReachesEver 0 x ω := by
    rw [bbmMeasure_prod_split μ hlam, ae_map_iff measurable_bbmZipTriple.aemeasurable hm_ev]
    refine (Measure.ae_prod_iff_ae_ae (hm_ev.preimage measurable_bbmZipTriple)).mpr ?_
    filter_upwards with ν
    by_cases hsurv : HasInfiniteUlamHarrisRay ν
    · refine (Measure.ae_prod_iff_ae_ae (hm_ev.preimage
        (measurable_bbmZipTriple.comp (measurable_const.prodMk measurable_id)))).mpr ?_
      filter_upwards [ae_tendsto_sum_expMeasure_atTop hlam (leftmostInfiniteRay ν)
        (leftmostInfiniteRay_injective ν)] with τ hτ_top
      have ht_nn : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          ((Real.toNNReal (max 0 (τ (leftmostInfiniteRay ν k))) : ℝ≥0) : ℝ)) atTop atTop :=
        hτ_top.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦
          (Real.coe_toNNReal (max 0 (τ (leftmostInfiniteRay ν k))) (le_max_left 0 _)).symm
      filter_upwards [ae_unbounded_ray_sum_wiener (leftmostInfiniteRay ν)
        (leftmostInfiniteRay_injective ν)
        (fun k ↦ Real.toNNReal (max 0 (τ (leftmostInfiniteRay ν k)))) ht_nn] with w hw _
      obtain ⟨N, hN⟩ := hw ⌈x⌉₊
      have hpos_ge : x ≤ bbmBirthPos 0 (bbmZipTriple (ν, τ, w)) (leftmostInfiniteRay ν N) := by
        rw [show bbmZipTriple (ν, τ, w) = fun u ↦ (ν u, τ u, w u) from rfl, bbmBirthPos_ray_eq_sum]
        exact (Nat.le_ceil x).trans hN
      have halive_ray : ulamHarrisAlive (bbmOffspring (bbmZipTriple (ν, τ, w)))
          (leftmostInfiniteRay ν N) = true := by
        simpa using (leftmostInfiniteRay_step_alive ν hsurv N).1
      have hreach_top : bbmReachesEver 0
          (bbmBirthPos 0 (bbmZipTriple (ν, τ, w)) (leftmostInfiniteRay ν N))
          (bbmZipTriple (ν, τ, w)) := by
        rw [bbmReachesEver_def]
        exact ⟨leftmostInfiniteRay ν N, halive_ray, 0, ⟨le_rfl, bbmLifeDur_nonneg _ _⟩, by simp⟩
      exact bbmReachesEver_mono_between hx hpos_ge hreach_top
    · refine Eventually.of_forall fun ⟨τ, w⟩ h ↦ ?_
      change HasInfiniteUlamHarrisRay (bbmOffspring (bbmZipTriple (ν, τ, w))) at h
      exact (hsurv (by simpa using h)).elim
  have hcongr : {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) ∧
      ¬ bbmReachesEver 0 x ω} =ᵐ[bbmMeasure μ lam] {ω : BBMSample | ¬ bbmReachesEver 0 x ω} := by
    filter_upwards [h_ae_surv_reaches] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hsurv ↦ h (hω hsurv), h⟩⟩
  rw [bbmExtinctNeverReachEverProb_def, bbmNeverReachProb_def, measureReal_def, measureReal_def,
    measure_congr hcongr]

/-- Limit of `r_{μ, λ}(x, t)` as `t → ∞` equals `p_{μ, λ}(x)`. -/
theorem tendsto_bbmExtinctNeverReachProb_atTop_bbmNeverReachProb (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    Tendsto (bbmExtinctNeverReachProb μ lam x) atTop (𝓝 (bbmNeverReachProb μ lam x)) := by
  rw [← bbmExtinctNeverReachEverProb_eq_bbmNeverReachProb μ hlam hx]
  exact tendsto_bbmExtinctNeverReachProb_atTop μ hlam

private lemma bbmMeasure_real_not_hasInfiniteUlamHarrisRay (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) :
    (bbmMeasure μ lam).real {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} =
      gwExtinctionProb μ := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  have hpre : {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} =
      bbmOffspring ⁻¹' {ν : List ℕ → ℕ | HasInfiniteUlamHarrisRay ν}ᶜ := rfl
  rw [hpre, (measurePreserving_bbmOffspring μ hlam).measureReal_preimage
    measurableSet_hasInfiniteUlamHarrisRay.compl.nullMeasurableSet,
    measureReal_def, prob_compl_eq_one_sub measurableSet_hasInfiniteUlamHarrisRay,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, gwTreeMeasure_real_hasInfiniteUlamHarrisRay μ, gwSurvivalProb_def]
  ring

/-- Extinction probability upper bound: `p_{μ, λ}(x) ≤ q_{\mathrm{ext}}(μ)` for all `x ≥ 0`. -/
theorem bbmNeverReachProb_le_gwExtinctionProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    bbmNeverReachProb μ lam x ≤ gwExtinctionProb μ := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  rw [← bbmExtinctNeverReachEverProb_eq_bbmNeverReachProb μ hlam hx,
    bbmExtinctNeverReachEverProb_def, ← bbmMeasure_real_not_hasInfiniteUlamHarrisRay μ hlam]
  exact measureReal_mono fun _ h ↦ (mem_ofPred.mp h).1

/-- Far-field limit: `p_{μ, λ}(x) → q_{\mathrm{ext}}(μ)` as `x → ∞`. -/
theorem tendsto_bbmNeverReachProb_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (bbmNeverReachProb μ lam) atTop (𝓝 (gwExtinctionProb μ)) := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam; let P := bbmMeasure μ lam
  have hmono_n : Monotone fun n : ℕ ↦
      {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) ∧ ¬ bbmReachesEver 0 n ω} :=
    fun m _ hmn _ hω ↦
      ⟨(mem_ofPred.mp hω).1, fun hreach ↦
        (mem_ofPred.mp hω).2
          (bbmReachesEver_mono_between (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hreach)⟩
  have hunion : (⋃ n : ℕ, {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) ∧
      ¬ bbmReachesEver 0 n ω}) = {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} := by
    ext ω; simp only [mem_iUnion, mem_ofPred]
    refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hnot ↦ ?_⟩
    have hfin : (ulamHarrisAliveSet (bbmOffspring ω)).Finite :=
      Set.not_infinite.mp (mt (hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet _).mpr hnot)
    let M (u : List ℕ) : ℝ :=
      processRunningMax gluedWienerProcess (Real.toNNReal (bbmLifeDur ω u)) (bbmWiener ω u) +
        |bbmBirthPos 0 ω u| + 1
    obtain ⟨B, hB⟩ := (hfin.image M).bddAbove
    obtain ⟨N, hBN⟩ := exists_nat_ge B
    refine ⟨N, hnot, fun hreach ↦ ?_⟩
    rw [bbmReachesEver_def] at hreach
    rcases hreach with ⟨u, hu, s, ⟨_, hsL⟩, hval⟩
    have hle := le_processRunningMax_of_mem_Icc (continuous_gluedWienerProcess (bbmWiener ω u))
      (⟨zero_le, Real.toNNReal_mono hsL⟩ : Real.toNNReal s ∈ Icc 0 (Real.toNNReal (bbmLifeDur ω u)))
    have hdisp : bbmDisp ω u s = gluedWienerProcess (Real.toNNReal s) (bbmWiener ω u) :=
      bbmDisp_def ω u s
    have hM : M u ≤ N := (hB ⟨u, hu, rfl⟩).trans hBN
    dsimp only [M] at hM
    linarith [le_abs_self (bbmBirthPos 0 ω u)]
  have hgw_ext : P.real {ω : BBMSample | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω)} =
      gwExtinctionProb μ := bbmMeasure_real_not_hasInfiniteUlamHarrisRay μ hlam
  have ht_nat : Tendsto (fun n : ℕ ↦ bbmNeverReachProb μ lam n) atTop (𝓝 (gwExtinctionProb μ)) := by
    have ht_enn := tendsto_measure_iUnion_atTop (μ := P) fun m n hmn ↦ hmono_n hmn
    rw [hunion] at ht_enn
    have ht_real := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht_enn
    rw [← measureReal_def, hgw_ext] at ht_real
    refine ht_real.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, P]
    rw [← measureReal_def, ← bbmExtinctNeverReachEverProb_def,
      bbmExtinctNeverReachEverProb_eq_bbmNeverReachProb μ hlam (Nat.cast_nonneg n)]
  rw [Metric.tendsto_atTop] at ht_nat ⊢; intro ε hε
  obtain ⟨N, hN⟩ := ht_nat ε hε; refine ⟨N, fun x hx ↦ ?_⟩
  have hNx := monotoneOn_bbmNeverReachProb μ hlam (Nat.cast_nonneg N)
    ((Nat.cast_nonneg N).trans hx) hx
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos
    (sub_nonpos.mpr (bbmNeverReachProb_le_gwExtinctionProb μ hlam (Nat.cast_nonneg N)))] at hN'
  rw [Real.dist_eq, abs_of_nonpos
    (sub_nonpos.mpr (bbmNeverReachProb_le_gwExtinctionProb μ hlam ((Nat.cast_nonneg N).trans hx)))]
  linarith

private lemma bbmReachesBy_of_birthPos_nonpos {x t : ℝ} (hx : 0 ≤ x) {ω : BBMSample}
    (u : List ℕ) (hu : ulamHarrisAlive (bbmOffspring ω) u = true)
    (hb : bbmBirthTime ω u ≤ t) (hle : bbmBirthPos x ω u ≤ 0) :
    bbmReachesBy x 0 t ω := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [bbmReachesBy_def]
    refine ⟨[], hu, hb, 0, ⟨le_rfl, le_min (bbmLifeDur_nonneg ω []) (le_max_left 0 _)⟩, ?_⟩
    simp [le_antisymm (by simpa using hle) hx]
  | append_singleton v i ih =>
    rw [ulamHarrisAlive_snoc, Bool.and_eq_true] at hu
    have hbv : bbmBirthTime ω v ≤ t :=
      (by rw [bbmBirthTime_snoc]; exact bbmBirthTime_le_bbmDeathTime ω v : _ ≤ _).trans hb
    rcases le_or_gt (bbmBirthPos x ω v) 0 with hv_le | hv_pos
    · exact ih hu.1 hbv hv_le
    · have hcont : ContinuousOn (fun r ↦ bbmBirthPos x ω v + bbmDisp ω v r)
          (Icc 0 (bbmLifeDur ω v)) :=
        (continuous_const.add (continuous_bbmDisp ω v) :
          Continuous fun r ↦ bbmBirthPos x ω v + bbmDisp ω v r).continuousOn
      have h0 : (0 : ℝ) ∈ Icc (bbmBirthPos x ω v + bbmDisp ω v (bbmLifeDur ω v))
          (bbmBirthPos x ω v + bbmDisp ω v 0) :=
        ⟨by rw [← bbmBirthPos_snoc x ω v i]; exact hle,
          by rw [bbmDisp_zero, add_zero]; exact hv_pos.le⟩
      obtain ⟨r, hr, hrval⟩ := intermediate_value_Icc' (bbmLifeDur_nonneg ω v) hcont h0
      have hdt : bbmLifeDur ω v ≤ t - bbmBirthTime ω v := by
        rw [bbmBirthTime_snoc, bbmDeathTime_def] at hb; linarith
      rw [bbmReachesBy_def]
      exact ⟨v, hu.1, hbv, r, ⟨hr.1, hr.2.trans (le_min le_rfl (le_max_of_le_right hdt))⟩, hrval⟩

private lemma bbmPos_nonneg_of_not_bbmReachesBy {x t : ℝ} (hx : 0 ≤ x) {ω : BBMSample}
    (hno : ¬ bbmReachesBy x 0 t ω) {u : List ℕ} (hu : ulamHarrisAlive (bbmOffspring ω) u = true)
    (hb : bbmBirthTime ω u ≤ t) (htd : t < bbmDeathTime ω u) : 0 ≤ bbmPos x ω u t := by
  by_contra! hlt
  have hdiff : t - bbmBirthTime ω u ≤ min (bbmLifeDur ω u) (max 0 (t - bbmBirthTime ω u)) :=
    le_min (by rw [bbmDeathTime_def] at htd; linarith) (le_max_right 0 _)
  rcases le_or_gt (bbmBirthPos x ω u) 0 with hb0 | hbpos
  · exact hno (bbmReachesBy_of_birthPos_nonpos hx u hu hb hb0)
  · have hcont : ContinuousOn (fun r ↦ bbmBirthPos x ω u + bbmDisp ω u r)
        (Icc 0 (t - bbmBirthTime ω u)) :=
      (continuous_const.add (continuous_bbmDisp ω u) :
        Continuous fun r ↦ bbmBirthPos x ω u + bbmDisp ω u r).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (bbmBirthPos x ω u + bbmDisp ω u (t - bbmBirthTime ω u))
        (bbmBirthPos x ω u + bbmDisp ω u 0) :=
      ⟨by rw [← bbmPos_def]; exact hlt.le,
        by rw [bbmDisp_zero, add_zero]; exact hbpos.le⟩
    obtain ⟨r, hr, hrval⟩ := intermediate_value_Icc' (sub_nonneg.mpr hb) hcont h0
    rw [bbmReachesBy_def] at hno
    exact hno ⟨u, hu, hb, r, ⟨hr.1, hr.2.trans hdiff⟩, hrval⟩

/-- Lower bound `r_{μ, λ}(x, t) ≤ E[M_f(x, t)]` for the origin-absorbed multiplicative
functional. -/
theorem bbmExtinctNeverReachProb_le_bbmAbsorbedExpectation (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {lam x t : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    {f : ℝ → ℝ} (hf : ∀ y ≥ 0, 0 ≤ f y)
    (hint : Integrable (bbmAbsorbedProd f x t) (bbmMeasure μ lam)) :
    bbmExtinctNeverReachProb μ lam x t ≤ bbmAbsorbedExpectation μ lam f x t := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  let S : Set BBMSample := {ω | bbmExtinctBy ω t ∧ ¬ bbmReachesBy 0 x t ω}
  have hS_meas : MeasurableSet S :=
    (measurableSet_bbmExtinctBy t).inter (measurableSet_bbmReachesBy 0 x t).compl
  have h_nonneg : ∀ ω : BBMSample, 0 ≤ bbmAbsorbedProd f x t ω := fun ω ↦ by
    rw [bbmAbsorbedProd_def]; split_ifs with h
    · refine Finset.prod_nonneg fun u hu ↦ ?_
      have hu' : ulamHarrisAlive (bbmOffspring ω) u = true ∧
          bbmBirthTime ω u ≤ t ∧ t < bbmDeathTime ω u :=
        mem_bbmActiveAt_iff.mp (h.2.mem_toFinset.mp hu)
      exact hf _ (bbmPos_nonneg_of_not_bbmReachesBy hx h.1 hu'.1 hu'.2.1 hu'.2.2)
    · exact le_rfl
  have h_one : ∀ ω ∈ S, bbmAbsorbedProd f x t (bbmReflect ω) = 1 := fun ω ⟨hext, hno⟩ ↦ by
    rw [bbmAbsorbedProd_def]
    have hno0 : ¬ bbmReachesBy x 0 t (bbmReflect ω) := fun hreach ↦ by
      have hrefl : bbmReachesBy (-x) 0 t ω :=
        (bbmReachesBy_reflect (-x) 0 t ω).mp (by simpa using hreach)
      have hshift : bbmReachesBy (-x + x) (0 + x) t ω :=
        (bbmReachesBy_add_left (-x) x 0 t ω).mpr hrefl
      exact hno (by simpa using hshift)
    have hact_empty : bbmActiveAt (bbmReflect ω) t = ∅ := by
      ext u
      simp only [mem_bbmActiveAt_iff, mem_empty_iff_false, iff_false, not_and, not_lt,
        bbmOffspring_bbmReflect, bbmDeathTime_bbmReflect]
      rw [bbmExtinctBy_def] at hext
      exact fun hu _ ↦ hext u hu
    have hfin : (bbmActiveAt (bbmReflect ω) t).Finite := hact_empty ▸ Set.finite_empty
    have hd : ¬ bbmReachesBy x 0 t (bbmReflect ω) ∧ (bbmActiveAt (bbmReflect ω) t).Finite :=
      ⟨hno0, hfin⟩
    rw [dite_eq_left hd]
    simp [show hd.2.toFinset = ∅ by ext u; simp [hact_empty]]
  have hle_refl : S.indicator (fun _ ↦ (1 : ℝ)) ≤ fun ω ↦ bbmAbsorbedProd f x t (bbmReflect ω) :=
    fun ω ↦ by
      by_cases hω : ω ∈ S
      · simp [indicator_of_mem hω, h_one ω hω]
      · simp [indicator_of_notMem hω, h_nonneg (bbmReflect ω)]
  have hmp := measurePreserving_bbmReflect μ hlam
  calc bbmExtinctNeverReachProb μ lam x t = (bbmMeasure μ lam).real S :=
        bbmExtinctNeverReachProb_def μ lam x t
    _ = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂bbmMeasure μ lam :=
        (integral_indicator_one hS_meas).symm
    _ ≤ ∫ ω, bbmAbsorbedProd f x t (bbmReflect ω) ∂bbmMeasure μ lam :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hS_meas)
          (hmp.integrable_comp_of_integrable hint) hle_refl
    _ = bbmAbsorbedExpectation μ lam f x t := by
        rw [bbmAbsorbedExpectation_def]
        have hmap := integral_map hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)
        rw [hmp.map_eq] at hmap
        exact hmap.symm

/-- Pure-death benchmark (`μ = δ_0`): `gwExtinctionProb (Measure.dirac 0) = 1`, `p(0) = 0`, and
`0 < p(1)`. -/
theorem bbmNeverReachProb_dirac_zero_pos {lam : ℝ} (hlam : 0 < lam) :
    gwExtinctionProb (Measure.dirac 0) = 1 ∧
      bbmNeverReachProb (Measure.dirac 0) lam 0 = 0 ∧
      0 < bbmNeverReachProb (Measure.dirac 0) lam 1 := by
  have : IsSubcriticalOffspring (Measure.dirac 0) := ⟨inferInstance, by simp⟩
  refine ⟨gwExtinctionProb_eq_one_of_isSubcriticalOffspring (Measure.dirac 0),
    bbmNeverReachProb_zero _ _, ?_⟩
  let _ := isProbabilityMeasure_bbmMeasure (Measure.dirac 0) hlam
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [bbmNeverReachProb_eq_root_integral (Measure.dirac 0) hlam one_pos]
  let P_rw := (expMeasure lam).prod stdWienerInfinitePi
  let _ : IsProbabilityMeasure P_rw := inferInstance
  let G : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    if p.1 ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
    else TauCeti.Probability.pgf id (Measure.dirac 0)
      (bbmNeverReachProb (Measure.dirac 0) lam (1 - gluedWienerProcess (Real.toNNReal p.1) p.2))
  change 0 < ∫ p, G p ∂P_rw
  rw [show G = fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      if p.1 ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
      else 1 by ext p; simp [G, TauCeti.Probability.pgf_def]]
  let A : Set ℝ := Ioo 0 1
  let B : Set (ℕ → C(unitInterval, ℝ)) := {w | processRunningMax gluedWienerProcess 1 w < 1}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (measurable_processRunningMax measurable_gluedWienerProcess
      continuous_gluedWienerProcess 1) measurable_const
  have h_ind_le : (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) ≤
      fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
        if p.1 ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
        else 1 := by
    rintro ⟨τ, w⟩; by_cases hp : (τ, w) ∈ A ×ˢ B
    · have ⟨⟨hτ0, hτ1⟩, hw⟩ := hp
      have hmax_le : processRunningMax gluedWienerProcess (Real.toNNReal τ) w ≤
          processRunningMax gluedWienerProcess 1 w := by
        obtain ⟨s, hs, hmax⟩ := exists_mem_Icc_eq_processRunningMax
          (continuous_gluedWienerProcess w) (Real.toNNReal τ)
        rw [← hmax]; exact le_processRunningMax_of_mem_Icc (continuous_gluedWienerProcess w)
          ⟨hs.1, hs.2.trans (Real.toNNReal_le_one.mpr hτ1.le)⟩
      have hbad : ¬ (τ ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal τ) w) := by
        push Not; exact ⟨hτ0, hmax_le.trans_lt (mem_ofPred.mp hw)⟩
      rw [indicator_of_mem hp]
      dsimp only
      simp [hbad]
    · rw [indicator_of_notMem hp]; dsimp only; split_ifs <;> norm_num
  have hA_pos : 0 < (expMeasure lam).real A := by
    have h1 : Ioi (0 : ℝ) \ Ici 1 = A := by ext x; simp [A]
    have hnull : expMeasure lam (Ici (1 : ℝ) \ Ioi 1) = 0 := by
      have := TauCeti.Probability.nullSingletonClass_expMeasure lam
      rw [Ici_sdiff_Ioi_same]; exact measure_singleton 1
    have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := fun x (hx : 1 ≤ x) ↦ zero_lt_one.trans_le hx
    have hIci1 : expMeasure lam (Ici 1) = expMeasure lam (Ioi 1) :=
      (measure_eq_measure_of_null_sdiff Ioi_subset_Ici_self hnull).symm
    have hA_eq : expMeasure lam A = ENNReal.ofReal (1 - Real.exp (-lam)) := by
      rw [← h1, measure_sdiff hsub measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _), hIci1,
        TauCeti.Probability.measure_Ioi_expMeasure hlam 0,
        TauCeti.Probability.measure_Ioi_expMeasure hlam 1,
        ite_eq_left le_rfl, ite_eq_left zero_le_one, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact (ENNReal.ofReal_sub 1 (Real.exp_nonneg _)).symm
    rw [measureReal_def, hA_eq, ENNReal.toReal_pos_iff]
    refine ⟨ENNReal.ofReal_pos.mpr ?_, ENNReal.ofReal_lt_top⟩
    have hexp : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hB_pos : 0 < stdWienerInfinitePi.real B := by
    have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    have hrefl := hfilt.measure_le_processRunningMax_eq_two_mul
      continuous_gluedWienerProcess gluedWienerProcess_zero (T := 1) one_pos (a := 1) zero_le_one
    have hlaw1 : HasLaw (fun w : ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess 1 w)
        (gaussianReal 0 1) stdWienerInfinitePi := by
      simpa using (hasLaw_sub_gluedWienerProcess (zero_le : (0 : ℝ≥0) ≤ 1)).congr
        (Eventually.of_forall fun w ↦ by simp)
    have hlt_one : stdWienerInfinitePi {w | 1 ≤ processRunningMax gluedWienerProcess 1 w} < 1 := by
      rw [hrefl, hlaw1.measure_eq measurableSet_Ici]
      have hnull : gaussianReal 0 (1 : ℝ≥0) (Ici (1 : ℝ) \ Ioi 1) = 0 := by
        have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
        rw [Ici_sdiff_Ioi_same]; exact measure_singleton 1
      have hIci_eq : gaussianReal 0 (1 : ℝ≥0) (Ici 1) = gaussianReal 0 (1 : ℝ≥0) (Ioi 1) :=
        (measure_eq_measure_of_null_sdiff Ioi_subset_Ici_self hnull).symm
      change 2 * gaussianReal 0 (1 : ℝ≥0) (Ici 1) < 1
      rw [hIci_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        Measure.measureReal_Ioi_eq_one_sub_cdf, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_one,
        TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero 1]
      have herf : 0 < TauCeti.Real.erf (1 / √2) := by
        rw [← TauCeti.Real.erf_zero]; exact TauCeti.Real.strictMono_erf (by positivity)
      norm_num at herf ⊢
      linarith
    have hcompl : Bᶜ = {w | 1 ≤ processRunningMax gluedWienerProcess 1 w} := by
      ext w; simp [B]
    have hB_eq : stdWienerInfinitePi B = 1 - stdWienerInfinitePi Bᶜ := by
      rw [measure_compl hB_meas (measure_ne_top _ _), measure_univ,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [measureReal_def, hB_eq, ENNReal.toReal_pos_iff]
    exact ⟨tsub_pos_of_lt (hcompl ▸ hlt_one), lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  have hm_cond : MeasurableSet {p : ℝ × (ℕ → C(unitInterval, ℝ)) |
      p.1 ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_const
        (continuous_uncurry_processRunningMax_gluedWienerProcess.measurable.comp
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)))
  have hint_rhs : Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      if p.1 ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
      else (1 : ℝ)) P_rw :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.ite hm_cond (measurable_const : Measurable fun _ ↦ (0 : ℝ))
        (measurable_const : Measurable fun _ ↦ (1 : ℝ))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by split_ifs <;> norm_num)
  calc 0 < P_rw.real (A ×ˢ B) := by
        rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def]
        exact mul_pos hA_pos hB_pos
    _ = ∫ p, (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) p ∂P_rw :=
        (integral_indicator_one (measurableSet_Ioo.prod hB_meas)).symm
    _ ≤ ∫ p, (if p.1 ≤ 0 ∨ 1 ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2
          then 0 else (1 : ℝ)) ∂P_rw :=
        integral_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_Ioo.prod hB_meas))
          hint_rhs h_ind_le

/-- Immortal single-lineage benchmark (`μ = δ_1`): `gwExtinctionProb (Measure.dirac 1) = 0` and
`p_{δ_1, λ}(x) = 0` for all `x ≥ 0`. -/
theorem bbmNeverReachProb_dirac_one_eq_zero {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    gwExtinctionProb (Measure.dirac 1) = 0 ∧ bbmNeverReachProb (Measure.dirac 1) lam x = 0 := by
  refine ⟨gwExtinctionProb_dirac_one, le_antisymm ?_
    (bbmNeverReachProb_mem_Icc (Measure.dirac 1) hlam x).1⟩
  calc bbmNeverReachProb (Measure.dirac 1) lam x
      ≤ gwExtinctionProb (Measure.dirac 1) :=
        bbmNeverReachProb_le_gwExtinctionProb (Measure.dirac 1) hlam hx
    _ = 0 := gwExtinctionProb_dirac_one

end AsymptoticsAndWitnesses

end PaperLib.ProbabilityTheory
