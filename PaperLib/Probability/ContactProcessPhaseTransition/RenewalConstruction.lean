module

public import PaperLib.Probability.ContactProcessPhaseTransition.KuczekRenewal
public import PaperLib.Probability.ContactProcessPhaseTransition.RenewalTails

import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Kuczek Space-Time Renewal Construction on the Supercritical Integer Line

This module under standard Lean axioms completes the construction of Kuczek's (1989) space-time
renewal
decomposition `ProbabilityTheory.IsKuczekRenewal` for every supercritical infection rate
`λ > λ_c(ℤ)` on `SimpleGraph.intLineGraph`:

1. **Exact renewal factorization on global survival**: using the truncation-invariant base event
   `renewBaseEvent` and independence of `truncateSample` and `spaceTimeShift`, proves that under
   `P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]`, the
   first-renewal shift `firstRenewShift rate` is measure-preserving and independent of the
   first-renewal step vector `firstRenewVec rate`.
2. **Stationary-shift i.i.d. renewal sequence**: defines the iterated renewal epochs
   `kuczekTime`, spatial positions `kuczekPos`, and excursion radii `kuczekExcursion`, and proves
   `IsIIDSample (kuczekStepVec ...) ν P_cond`.
3. **Pathwise renewal properties**: transports open paths along iterated space-time shifts to
   verify all eight almost-sure pathwise properties of `IsKuczekRenewal`.
4. **Continuous-time edge-speed SLLN**: combines exponential-tail integrability,
   `ProbabilityTheory.strong_law_ae_real`, planar path crossing, and `EdgeSpeed` to prove
   `contactRightEdge rate t ω / t → edgeSpeed rate > 0` almost surely under `P_cond`, yielding
   `ProbabilityTheory.exists_isKuczekRenewal_proof`.

## Main declarations

* `ProbabilityTheory.kuczekTimeNat`, `ProbabilityTheory.kuczekTime`,
  `ProbabilityTheory.kuczekPos`, `ProbabilityTheory.kuczekExcursion`,
* `ProbabilityTheory.exists_isKuczekRenewal_proof`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Exact factorization, measure preservation, and independence on `P_cond` -/

section FirstRenewalLaw

private theorem not_trialFailsAt_iff {rate : ℝ} {k : ℕ} {x : ℤ}
    {ω : ContactGraphicalSample ℤ} :
    ¬ trialFailsAt rate k x ω ↔
      ∀ m : ℕ, k < m → ∃ v : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (k : ℝ) x (m : ℝ) v := by
  constructor
  · intro hnf m hm
    by_contra hno
    push Not at hno
    exact hnf ⟨m, hm, hno⟩
  · rintro hall ⟨m, hm, hno⟩
    obtain ⟨v, hp⟩ := hall m hm
    exact hno v hp

private theorem ae_factorize_firstRenew {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate)
    (k : ℕ) (x : ℤ) (m : ℕ) (F : Set (ContactGraphicalSample ℤ)) :
    let P := contactGraphicalMeasure ℤ
    let S_glob := globalSurvivalEvent intLineGraph rate {0}
    (S_glob ∩ (firstRenewTime rate ⁻¹' {k}) ∩ (firstRenewPos rate ⁻¹' {x}) ∩
        (firstRenewExcursion rate ⁻¹' {m}) ∩ (firstRenewShift rate ⁻¹' F) :
        Set (ContactGraphicalSample ℤ)) =ᵐ[P]
      (truncateSample rate (k : ℝ≥0) ⁻¹' renewBaseEvent rate k x m) ∩
        (spaceTimeShift rate k x ⁻¹' (S_glob ∩ F)) := by
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
    ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg k),
    ae_forall_bddAbove_halfLineInfected hrate_pos,
    ae_trialDone_of_supercritical hrate] with ω hgood hno hbdd hd
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨⟨hsurv, hk⟩, hx⟩, hm⟩, hF⟩
    have hda := trialDoneAt_firstRenewIndex hd
    have hstrict : ω ∈ trialStrictAt rate (firstRenewIndex rate ω) k x := ⟨hda.1, hk, hx⟩
    have hnf : ¬ trialFailsAt rate k x ω := by
      have := hda.2
      rwa [← firstRenewTime_def, ← firstRenewPos_def, hk, hx] at this
    have hsh_surv : spaceTimeShift rate k x ω ∈ globalSurvivalEvent intLineGraph rate {0} :=
      (mem_globalSurvivalEvent_spaceTimeShift_iff hrate_pos hgood hno).mpr
        (not_trialFailsAt_iff.mp hnf)
    have hsh_F : spaceTimeShift rate k x ω ∈ F := by
      rw [firstRenewShift_def, hk, hx] at hF
      exact hF
    have hpath : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0 (k : ℝ) x := by
      have hx_eq : x = halfLineRightEdge rate 0 (k : ℝ) 0 ω := by
        rw [← hx, firstRenewPos_def, trialPos_def, ← firstRenewTime_def, hk]
      rw [hx_eq]
      exact hasOpenPath_halfLineRightEdge_of_globalSurvival (Nat.cast_nonneg k) hsurv
        (hbdd (k : ℝ) (Nat.cast_nonneg k))
    have hexc : excursionUpTo rate k ω = m := by
      rw [← hk, ← firstRenewExcursion_def]
      exact hm
    have hbase : ω ∈ renewBaseEvent rate k x m :=
      mem_renewBaseEvent_iff.mpr ⟨⟨firstRenewIndex rate ω, hstrict⟩, hpath, hexc⟩
    exact ⟨(mem_renewBaseEvent_truncateSample_iff hrate_pos hgood).mpr hbase, hsh_surv, hsh_F⟩
  · rintro ⟨hbase_tr, hsh_surv, hsh_F⟩
    have hbase : ω ∈ renewBaseEvent rate k x m :=
      (mem_renewBaseEvent_truncateSample_iff hrate_pos hgood).mp hbase_tr
    obtain ⟨⟨j, hstrict⟩, hpath, hexc⟩ := mem_renewBaseEvent_iff.mp hbase
    have hall := (mem_globalSurvivalEvent_spaceTimeShift_iff hrate_pos hgood hno).mp hsh_surv
    have hnf : ¬ trialFailsAt rate k x ω := not_trialFailsAt_iff.mpr hall
    have hda : trialDoneAt rate j ω := ⟨hstrict.1, by rwa [hstrict.2.1, hstrict.2.2]⟩
    have hj : firstRenewIndex rate ω = j := firstRenewIndex_eq_of_trialDoneAt hda
    have hk : firstRenewTime rate ω = k := by
      rw [firstRenewTime_def, hj]; exact hstrict.2.1
    have hx : firstRenewPos rate ω = x := by
      rw [firstRenewPos_def, hj]; exact hstrict.2.2
    have hm : firstRenewExcursion rate ω = m := by
      rw [firstRenewExcursion_def, hk]; exact hexc
    have hF : firstRenewShift rate ω ∈ F := by
      rw [firstRenewShift_def, hk, hx]; exact hsh_F
    have hsurv : ω ∈ globalSurvivalEvent intLineGraph rate {0} := by
      intro t ht
      rcases le_total t (k : ℝ) with htk | hkt
      · obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht htk).mp hpath
        exact ⟨w, 0, Set.mem_singleton 0, hpw⟩
      · obtain ⟨d, hd_ge⟩ := exists_nat_ge t
        let m' : ℕ := max k d + 1
        have hkm' : k < m' := by omega
        obtain ⟨v, hpv⟩ := hall m' hkm'
        have htm' : t ≤ (m' : ℝ) := hd_ge.trans (by exact_mod_cast (by omega : d ≤ m'))
        obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hkt htm').mp hpv
        exact ⟨w, 0, Set.mem_singleton 0, hpath.trans hpw⟩
    exact ⟨⟨⟨⟨hsurv, hk⟩, hx⟩, hm⟩, hF⟩

private theorem cond_measure_firstRenewAtom_inter_shift {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate)
    (k : ℕ) (x : ℤ) (m : ℕ) {F : Set (ContactGraphicalSample ℤ)} (hF : MeasurableSet F) :
    let S_glob := globalSurvivalEvent intLineGraph rate {0}
    let P_cond := (contactGraphicalMeasure ℤ)[|S_glob]
    let A := (firstRenewTime rate ⁻¹' {k}) ∩ (firstRenewPos rate ⁻¹' {x}) ∩
      (firstRenewExcursion rate ⁻¹' {m})
    P_cond (A ∩ (firstRenewShift rate ⁻¹' F)) = P_cond A * P_cond F := by
  let P := contactGraphicalMeasure ℤ
  let S_glob := globalSurvivalEvent intLineGraph rate {0}
  let P_cond := P[|S_glob]
  let A := (firstRenewTime rate ⁻¹' {k}) ∩ (firstRenewPos rate ⁻¹' {x}) ∩
    (firstRenewExcursion rate ⁻¹' {m})
  have hS_meas : MeasurableSet S_glob :=
    measurableSet_globalSurvivalEvent intLineGraph rate {0}
  have hθ_pos : 0 < P.real S_glob := pos_globalSurvival_of_contactCritRate_intLineGraph_lt hrate
  have hS_ne_zero : P S_glob ≠ 0 := fun h0 ↦ by
    have : P.real S_glob = 0 := by simp [Measure.real_def, h0]
    linarith
  have hfact : ∀ (E : Set (ContactGraphicalSample ℤ)), MeasurableSet E →
      P (S_glob ∩ (A ∩ (firstRenewShift rate ⁻¹' E))) =
        P (truncateSample rate (k : ℝ≥0) ⁻¹' renewBaseEvent rate k x m) *
          P (S_glob ∩ E) := by
    intro E hE
    have hset : S_glob ∩ (A ∩ (firstRenewShift rate ⁻¹' E)) =
        S_glob ∩ (firstRenewTime rate ⁻¹' {k}) ∩ (firstRenewPos rate ⁻¹' {x}) ∩
          (firstRenewExcursion rate ⁻¹' {m}) ∩ (firstRenewShift rate ⁻¹' E) := by
      ext ω; simp [A, and_assoc]
    rw [hset, measure_congr (ae_factorize_firstRenew hrate k x m E),
      (indepFun_iff_measure_inter_preimage_eq_mul.mp
        (indepFun_truncateSample_spaceTimeShift rate k x))
        (renewBaseEvent rate k x m) (S_glob ∩ E)
        (measurableSet_renewBaseEvent rate k x m) (hS_meas.inter hE),
      (measurePreserving_spaceTimeShift rate k x).measure_preimage
        (hS_meas.inter hE).nullMeasurableSet]
  have hA_eq : P (S_glob ∩ A) =
      P (truncateSample rate (k : ℝ≥0) ⁻¹' renewBaseEvent rate k x m) * P S_glob := by
    simpa using hfact Set.univ MeasurableSet.univ
  have hPA : P_cond A = P (truncateSample rate (k : ℝ≥0) ⁻¹' renewBaseEvent rate k x m) := by
    change P[|S_glob] A = _
    rw [cond_apply hS_meas, hA_eq, ← mul_assoc, mul_comm (P S_glob)⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel hS_ne_zero (measure_ne_top P S_glob), mul_one]
  change P[|S_glob] (A ∩ firstRenewShift rate ⁻¹' F) = P[|S_glob] A * P[|S_glob] F
  rw [cond_apply hS_meas, hfact F hF, hPA, cond_apply hS_meas]
  ring

private theorem measurePreserving_and_indepFun_firstRenew {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let S_glob := globalSurvivalEvent intLineGraph rate {0}
    let P_cond := (contactGraphicalMeasure ℤ)[|S_glob]
    MeasurePreserving (firstRenewShift rate) P_cond P_cond ∧
      IndepFun (firstRenewVec rate) (firstRenewShift rate) P_cond := by
  let P := contactGraphicalMeasure ℤ
  let S_glob := globalSurvivalEvent intLineGraph rate {0}
  let P_cond := P[|S_glob]
  have hθ_pos : 0 < P.real S_glob := pos_globalSurvival_of_contactCritRate_intLineGraph_lt hrate
  have hS_ne_zero : P S_glob ≠ 0 := fun h0 ↦ by
    have : P.real S_glob = 0 := by simp [Measure.real_def, h0]
    linarith
  have hprob : IsProbabilityMeasure P_cond := cond_isProbabilityMeasure hS_ne_zero
  let A : ℕ × ℤ × ℕ → Set (ContactGraphicalSample ℤ) := fun p ↦
    (firstRenewTime rate ⁻¹' {p.1}) ∩ (firstRenewPos rate ⁻¹' {p.2.1}) ∩
      (firstRenewExcursion rate ⁻¹' {p.2.2})
  have hA_meas : ∀ p, MeasurableSet (A p) := fun p ↦
    ((measurable_firstRenewTime rate (measurableSet_singleton p.1)).inter
      (measurable_firstRenewPos rate (measurableSet_singleton p.2.1))).inter
      (measurable_firstRenewExcursion rate (measurableSet_singleton p.2.2))
  have hA_disj : Pairwise fun p₁ p₂ ↦ Disjoint (A p₁) (A p₂) := by
    intro p₁ p₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact Prod.ext (h1.1.1.symm.trans h2.1.1)
      (Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.symm.trans h2.2))
  have hA_univ : (⋃ p : ℕ × ℤ × ℕ, A p) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(firstRenewTime rate ω, firstRenewPos rate ω, firstRenewExcursion rate ω),
      ⟨rfl, rfl⟩, rfl⟩
  have hsum_A : (∑' p : ℕ × ℤ × ℕ, P_cond (A p)) = 1 := by
    rw [← measure_iUnion hA_disj hA_meas, hA_univ, measure_univ]
  have hmp_pre : ∀ {F : Set (ContactGraphicalSample ℤ)}, MeasurableSet F →
      P_cond (firstRenewShift rate ⁻¹' F) = P_cond F := by
    intro F hF
    have hunion : firstRenewShift rate ⁻¹' F =
        ⋃ p : ℕ × ℤ × ℕ, A p ∩ (firstRenewShift rate ⁻¹' F) := by
      rw [← Set.iUnion_inter, hA_univ, Set.univ_inter]
    have hdisj : Pairwise fun p₁ p₂ ↦
        Disjoint (A p₁ ∩ (firstRenewShift rate ⁻¹' F))
          (A p₂ ∩ (firstRenewShift rate ⁻¹' F)) :=
      fun _ _ hne ↦ (hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas : ∀ p, MeasurableSet (A p ∩ (firstRenewShift rate ⁻¹' F)) := fun p ↦
      (hA_meas p).inter (measurable_firstRenewShift rate hF)
    rw [hunion, measure_iUnion hdisj hmeas]
    have hterm : ∀ p : ℕ × ℤ × ℕ,
        P_cond (A p ∩ (firstRenewShift rate ⁻¹' F)) = P_cond (A p) * P_cond F := fun p ↦
      cond_measure_firstRenewAtom_inter_shift hrate p.1 p.2.1 p.2.2 hF
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hsum_A, one_mul]
  have hmp : MeasurePreserving (firstRenewShift rate) P_cond P_cond :=
    ⟨measurable_firstRenewShift rate, Measure.ext fun F hF ↦ by
      rw [Measure.map_apply (measurable_firstRenewShift rate) hF, hmp_pre hF]⟩
  have hind : IndepFun (firstRenewVec rate) (firstRenewShift rate) P_cond := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun E F hE hF ↦ ?_
    let I : Set (ℕ × ℤ × ℕ) := {p | ((p.1 : ℝ), p.2.1, p.2.2) ∈ E}
    have hpreE : firstRenewVec rate ⁻¹' E = ⋃ p : I, A p.1 := by
      ext ω
      simp only [Set.mem_preimage, firstRenewVec_def, Set.mem_iUnion, A, Set.mem_inter_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hω
        refine ⟨⟨(firstRenewTime rate ω, firstRenewPos rate ω,
          firstRenewExcursion rate ω), hω⟩, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨k, x, m⟩, hmem⟩, ⟨hk, hx⟩, hm⟩
        rw [hk, hx, hm]
        exact hmem
    have hdisjI : Pairwise fun p₁ p₂ : I ↦ Disjoint (A p₁.1) (A p₂.1) := fun _ _ hne ↦
      hA_disj (fun heq ↦ hne (Subtype.ext heq))
    have hdisjIF : Pairwise fun p₁ p₂ : I ↦
        Disjoint (A p₁.1 ∩ (firstRenewShift rate ⁻¹' F))
          (A p₂.1 ∩ (firstRenewShift rate ⁻¹' F)) := fun _ _ hne ↦
      (hdisjI hne).mono Set.inter_subset_left Set.inter_subset_left
    have hPE : P_cond (firstRenewVec rate ⁻¹' E) = ∑' p : I, P_cond (A p.1) := by
      rw [hpreE, measure_iUnion hdisjI fun p ↦ hA_meas p.1]
    have hPEF : (firstRenewVec rate ⁻¹' E) ∩ (firstRenewShift rate ⁻¹' F) =
        ⋃ p : I, A p.1 ∩ (firstRenewShift rate ⁻¹' F) := by
      rw [hpreE, Set.iUnion_inter]
    rw [hPEF, measure_iUnion hdisjIF fun p ↦
      (hA_meas p.1).inter (measurable_firstRenewShift rate hF)]
    have hterm : ∀ p : I,
        P_cond (A p.1 ∩ (firstRenewShift rate ⁻¹' F)) = P_cond (A p.1) * P_cond F := fun p ↦
      cond_measure_firstRenewAtom_inter_shift hrate p.1.1 p.1.2.1 p.1.2.2 hF
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← hPE, ← hmp_pre hF]
  exact ⟨hmp, hind⟩

end FirstRenewalLaw

/-! ### General stationary-shift i.i.d. lemma and iterated renewal sequence -/

section IteratedRenewal

private theorem isIIDSample_iterate {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → E} {Φ : Ω → Ω}
    (hV : Measurable V) (hΦ : Measurable Φ)
    (hmp : MeasurePreserving Φ μ μ) (hind : IndepFun V Φ μ) :
    IsIIDSample (fun n ω ↦ V (Φ^[n] ω)) (Measure.map V μ) μ := by
  let X : ℕ → Ω → E := fun n ω ↦ V (Φ^[n] ω)
  have hX_meas : ∀ n : ℕ, Measurable (X n) := fun n ↦ hV.comp (hΦ.iterate n)
  have hX_map : ∀ n : ℕ, Measure.map (X n) μ = Measure.map V μ := fun n ↦ by
    change Measure.map (V ∘ Φ^[n]) μ = Measure.map V μ
    rw [← Measure.map_map hV (hΦ.iterate n), (hmp.iterate n).map_eq]
  have hX_pre : ∀ (n : ℕ) (A : Set E), MeasurableSet A →
      μ (X (n + 1) ⁻¹' A) = μ (X n ⁻¹' A) := fun n A hA ↦ by
    have h1 : X (n + 1) ⁻¹' A = Φ ⁻¹' (X n ⁻¹' A) := by
      ext ω; simp [X, Function.iterate_succ_apply]
    rw [h1, hmp.measure_preimage (hX_meas n hA).nullMeasurableSet]
  have hrange : ∀ (N : ℕ) (A : ℕ → Set E), (∀ i, MeasurableSet (A i)) →
      μ (⋂ i ∈ Finset.range N, X i ⁻¹' A i) =
        ∏ i ∈ Finset.range N, μ (X i ⁻¹' A i) := by
    intro N
    induction N with
    | zero =>
      intro A _
      simp
    | succ N ih =>
      intro A hA
      let B : Set Ω := ⋂ j ∈ Finset.range N, X j ⁻¹' A (j + 1)
      have hB_meas : MeasurableSet B :=
        Finset.measurableSet_biInter (Finset.range N) fun j _ ↦ hX_meas j (hA (j + 1))
      have hinter : (⋂ i ∈ Finset.range (N + 1), X i ⁻¹' A i) =
          (V ⁻¹' A 0) ∩ (Φ ⁻¹' B) := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage, B]
        constructor
        · intro h
          refine ⟨by simpa [X] using h 0 (Nat.zero_lt_succ N), fun j hj ↦ ?_⟩
          have := h (j + 1) (Nat.succ_lt_succ hj)
          simpa [X, Function.iterate_succ_apply] using this
        · rintro ⟨h0, htail⟩ i hi
          cases i with
          | zero => simpa [X] using h0
          | succ j =>
            simpa [X, Function.iterate_succ_apply] using htail j (Nat.lt_of_succ_lt_succ hi)
      rw [hinter, (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) (A 0) B (hA 0) hB_meas,
        hmp.measure_preimage hB_meas.nullMeasurableSet,
        ih (fun j ↦ A (j + 1)) (fun j ↦ hA (j + 1)), Finset.prod_range_succ']
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ (hX_pre j (A (j + 1)) (hA (j + 1))).symm
  refine isIIDSample_iff.mpr
    ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_, hX_meas, hX_map⟩
  intro S sets hsets
  let N : ℕ := S.sup id + 1
  have hSN : S ⊆ Finset.range N := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  let A : ℕ → Set E := fun i ↦ if i ∈ S then sets i else Set.univ
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    by_cases hi : i ∈ S
    · rw [show A i = sets i from ite_eq_left hi]; exact hsets i hi
    · rw [show A i = Set.univ from ite_eq_right hi]; exact MeasurableSet.univ
  have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = ⋂ i ∈ Finset.range N, X i ⁻¹' A i := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i _
      by_cases hi : i ∈ S
      · rw [show A i = sets i from ite_eq_left hi]; exact h i hi
      · rw [show A i = Set.univ from ite_eq_right hi]; trivial
    · intro h i hi
      have := h i (hSN hi)
      rwa [show A i = sets i from ite_eq_left hi] at this
  have hprod : (∏ i ∈ Finset.range N, μ (X i ⁻¹' A i)) =
      ∏ i ∈ S, μ (X i ⁻¹' sets i) := by
    rw [← Finset.prod_subset hSN]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [show A i = sets i from ite_eq_left hi]
    · intro i _ hi
      rw [show A i = Set.univ from ite_eq_right hi, Set.preimage_univ, measure_univ]
  rw [hinter, hrange N A hA_meas, hprod]

/-- Integer-valued `n`-th Kuczek renewal epoch `τ_n(ω) : ℕ`. -/
def kuczekTimeNat (rate : ℝ) : ℕ → ContactGraphicalSample ℤ → ℕ
  | 0, _ => 0
  | n + 1, ω => kuczekTimeNat rate n ω + firstRenewTime rate ((firstRenewShift rate)^[n] ω)

/-- Real-valued `n`-th Kuczek renewal epoch `σ_n(ω) : ℝ`. -/
def kuczekTime (rate : ℝ) (n : ℕ) (ω : ContactGraphicalSample ℤ) : ℝ :=
  (kuczekTimeNat rate n ω : ℝ)

/-- `n`-th Kuczek renewal spatial position `r_n(ω) : ℤ`. -/
def kuczekPos (rate : ℝ) : ℕ → ContactGraphicalSample ℤ → ℤ
  | 0, _ => 0
  | n + 1, ω => kuczekPos rate n ω + firstRenewPos rate ((firstRenewShift rate)^[n] ω)

/-- `n`-th Kuczek renewal excursion radius `M_n(ω) : ℕ`. -/
def kuczekExcursion (rate : ℝ) (n : ℕ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  firstRenewExcursion rate ((firstRenewShift rate)^[n] ω)

@[simp]
theorem kuczekTimeNat_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    kuczekTimeNat rate 0 ω = 0 := rfl

@[simp]
theorem kuczekTimeNat_succ (rate : ℝ) (n : ℕ) (ω : ContactGraphicalSample ℤ) :
    kuczekTimeNat rate (n + 1) ω =
      kuczekTimeNat rate n ω + firstRenewTime rate ((firstRenewShift rate)^[n] ω) := rfl

@[simp]
theorem kuczekTime_def (rate : ℝ) (n : ℕ) (ω : ContactGraphicalSample ℤ) :
    kuczekTime rate n ω = (kuczekTimeNat rate n ω : ℝ) := rfl

theorem kuczekTime_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    kuczekTime rate 0 ω = 0 := by
  simp [kuczekTime]

theorem kuczekTime_one (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    kuczekTime rate 1 ω = (firstRenewTime rate ω : ℝ) := by
  simp [kuczekTime]

@[simp]
theorem kuczekPos_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    kuczekPos rate 0 ω = 0 := rfl

@[simp]
theorem kuczekPos_succ (rate : ℝ) (n : ℕ) (ω : ContactGraphicalSample ℤ) :
    kuczekPos rate (n + 1) ω =
      kuczekPos rate n ω + firstRenewPos rate ((firstRenewShift rate)^[n] ω) := rfl

theorem kuczekPos_one (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    kuczekPos rate 1 ω = firstRenewPos rate ω := by
  simp

@[simp]
theorem kuczekExcursion_def (rate : ℝ) (n : ℕ) (ω : ContactGraphicalSample ℤ) :
    kuczekExcursion rate n ω = firstRenewExcursion rate ((firstRenewShift rate)^[n] ω) := rfl

@[simp]
theorem kuczekExcursion_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    kuczekExcursion rate 0 ω = firstRenewExcursion rate ω := rfl

theorem kuczekStepVec_eq_firstRenewVec_iterate (rate : ℝ) (n : ℕ)
    (ω : ContactGraphicalSample ℤ) :
    kuczekStepVec (kuczekTime rate) (kuczekPos rate) (kuczekExcursion rate) n ω =
      firstRenewVec rate ((firstRenewShift rate)^[n] ω) := by
  simp only [kuczekStepVec_apply, firstRenewVec_def, kuczekTime_def, kuczekTimeNat_succ,
    Nat.cast_add, add_sub_cancel_left, kuczekPos_succ, kuczekExcursion_def]

theorem measurable_kuczekTimeNat (rate : ℝ) (n : ℕ) : Measurable (kuczekTimeNat rate n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.add ((measurable_firstRenewTime rate).comp
      ((measurable_firstRenewShift rate).iterate n))

theorem measurable_kuczekTime (rate : ℝ) (n : ℕ) : Measurable (kuczekTime rate n) :=
  (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_kuczekTimeNat rate n)

theorem measurable_kuczekPos (rate : ℝ) (n : ℕ) : Measurable (kuczekPos rate n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.add ((measurable_firstRenewPos rate).comp
      ((measurable_firstRenewShift rate).iterate n))

theorem measurable_kuczekExcursion (rate : ℝ) (n : ℕ) : Measurable (kuczekExcursion rate n) :=
  (measurable_firstRenewExcursion rate).comp ((measurable_firstRenewShift rate).iterate n)

end IteratedRenewal

/-! ### Pathwise renewal properties under iterated space-time shifts -/

section PathwiseProperties

private def goodRenewalSample (rate : ℝ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ω ∈ globalSurvivalEvent intLineGraph rate {0} ∧
  ω ∈ goodGraphicalSet ℤ ∧
  (∀ k : ℕ, (∀ u : ℤ, (k : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
    (∀ u v : ℤ, ((k : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v)) ∧
  (∀ t : ℝ, 0 ≤ t → BddAbove (halfLineInfected rate 0 t 0 ω)) ∧
  (∀ k : ℕ, (0 ∈ reachRatSet rate k ω) ∧
    ∀ n ∈ reachRatSet rate k ω,
      n ≤ max (iterBarrierLeft rate k ω) (iterBarrierRight rate k ω)) ∧
  trialDone rate ω ∧
  contactRightEdge rate 0 ω = 0

private theorem ae_forall_goodRenewalSample {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∀ᵐ ω ∂P_cond, ∀ n : ℕ, goodRenewalSample rate ((firstRenewShift rate)^[n] ω) := by
  let P := contactGraphicalMeasure ℤ
  let S_glob := globalSurvivalEvent intLineGraph rate {0}
  let P_cond := P[|S_glob]
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  have hS_meas : MeasurableSet S_glob :=
    measurableSet_globalSurvivalEvent intLineGraph rate {0}
  have hmp := (measurePreserving_and_indepFun_firstRenew hrate).1
  have hsurv_ae : ∀ᵐ ω ∂P_cond, ω ∈ S_glob := by
    rw [ae_iff]
    change P[|S_glob] S_globᶜ = 0
    rw [cond_apply hS_meas, Set.inter_compl_self, measure_empty, mul_zero]
  have hae_P : ∀ᵐ ω ∂P,
      ω ∈ goodGraphicalSet ℤ ∧
      (∀ k : ℕ, (∀ u : ℤ, (k : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
        (∀ u v : ℤ, ((k : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v)) ∧
      (∀ t : ℝ, 0 ≤ t → BddAbove (halfLineInfected rate 0 t 0 ω)) ∧
      (∀ k : ℕ, (0 ∈ reachRatSet rate k ω) ∧
        ∀ n ∈ reachRatSet rate k ω,
          n ≤ max (iterBarrierLeft rate k ω) (iterBarrierRight rate k ω)) ∧
      trialDone rate ω ∧
      contactRightEdge rate 0 ω = 0 := by
    have hno_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
        (∀ u : ℤ, (k : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
        (∀ u v : ℤ, ((k : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v) :=
      ae_all_iff.mpr fun k ↦ ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg k)
    filter_upwards [ae_mem_goodGraphicalSet (V := ℤ), hno_all,
      ae_forall_bddAbove_halfLineInfected hrate_pos,
      ae_forall_reachRatSet_bounds hrate_pos,
      ae_trialDone_of_supercritical hrate,
      ae_contactRightEdge_zero_eq rate] with ω h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hgood0 : ∀ᵐ ω ∂P_cond, goodRenewalSample rate ω := by
    have hae_cond := cond_absolutelyContinuous (μ := P) (s := S_glob) |>.ae_le hae_P
    filter_upwards [hsurv_ae, hae_cond] with ω hs ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨hs, h1, h2, h3, h4, h5, h6⟩
  exact ae_all_iff.mpr fun n ↦ (hmp.iterate n).quasiMeasurePreserving.ae hgood0

private theorem hasOpenPath_iterate_iff {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ}
    (hgood : ∀ n : ℕ, goodRenewalSample rate ((firstRenewShift rate)^[n] ω))
    (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) {u v : ℤ} :
    (canonicalHarrisEnv rate ((firstRenewShift rate)^[n] ω)).HasOpenPath
        intLineGraph rate s u t v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
        ((kuczekTimeNat rate n ω : ℝ) + s) (u + kuczekPos rate n ω)
        ((kuczekTimeNat rate n ω : ℝ) + t) (v + kuczekPos rate n ω) := by
  induction n generalizing s t u v with
  | zero => simp
  | succ n ih =>
    let ωn := (firstRenewShift rate)^[n] ω
    let k := firstRenewTime rate ωn
    let x := firstRenewPos rate ωn
    have hgn := hgood n
    have hstep : (firstRenewShift rate)^[n + 1] ω = spaceTimeShift rate k x ωn := by
      rw [Function.iterate_succ_apply', firstRenewShift_def]
    rw [hstep, hasOpenPath_spaceTimeShift_iff hrate hgn.2.1 (hgn.2.2.1 k) hs,
      ih (by positivity)]
    have hadd_s : (kuczekTimeNat rate n ω : ℝ) + ((k : ℝ) + s) =
        (kuczekTimeNat rate (n + 1) ω : ℝ) + s := by
      simp only [kuczekTimeNat_succ, Nat.cast_add]; ring
    have hadd_t : (kuczekTimeNat rate n ω : ℝ) + ((k : ℝ) + t) =
        (kuczekTimeNat rate (n + 1) ω : ℝ) + t := by
      simp only [kuczekTimeNat_succ, Nat.cast_add]; ring
    have hadd_u : u + x + kuczekPos rate n ω = u + kuczekPos rate (n + 1) ω := by
      simp only [kuczekPos_succ]; ring
    have hadd_v : v + x + kuczekPos rate n ω = v + kuczekPos rate (n + 1) ω := by
      simp only [kuczekPos_succ]; ring
    rw [hadd_s, hadd_t, hadd_u, hadd_v]

private theorem hasOpenPath_kuczekStep {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ}
    (hgood : ∀ n : ℕ, goodRenewalSample rate ((firstRenewShift rate)^[n] ω)) (n : ℕ) :
    (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      (kuczekTime rate n ω) (kuczekPos rate n ω)
      (kuczekTime rate (n + 1) ω) (kuczekPos rate (n + 1) ω) := by
  let ωn := (firstRenewShift rate)^[n] ω
  let k := firstRenewTime rate ωn
  let x := firstRenewPos rate ωn
  have hgn := hgood n
  have hx_eq : x = halfLineRightEdge rate 0 (k : ℝ) 0 ωn := by
    simp only [x, k, firstRenewPos_def, firstRenewTime_def, trialPos_def]
  have hp_local : (canonicalHarrisEnv rate ωn).HasOpenPath intLineGraph rate 0 0 (k : ℝ) x := by
    rw [hx_eq]
    exact hasOpenPath_halfLineRightEdge_of_globalSurvival (Nat.cast_nonneg k) hgn.1
      (hgn.2.2.2.1 (k : ℝ) (Nat.cast_nonneg k))
  have hp := (hasOpenPath_iterate_iff hrate hgood n le_rfl).mp hp_local
  simp only [add_zero, zero_add] at hp
  have ht1 : (kuczekTimeNat rate n ω : ℝ) + (k : ℝ) = kuczekTime rate (n + 1) ω := by
    simp only [k, ωn, kuczekTime_def, kuczekTimeNat_succ, Nat.cast_add]
  have hr1 : x + kuczekPos rate n ω = kuczekPos rate (n + 1) ω := by
    simp only [x, ωn, kuczekPos_succ, add_comm]
  rw [ht1, hr1] at hp
  exact hp

private theorem hasOpenPath_zero_kuczek {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ}
    (hgood : ∀ n : ℕ, goodRenewalSample rate ((firstRenewShift rate)^[n] ω)) (n : ℕ) :
    (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 0
      (kuczekTime rate n ω) (kuczekPos rate n ω) := by
  induction n with
  | zero =>
    have hg0 := hgood 0
    rw [kuczekTime_zero, kuczekPos_zero]
    refine .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hrec ↦ ?_)
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    exact (hg0.2.2.1 0).1 0 (by simpa using hrec)
  | succ n ih =>
    exact ih.trans (hasOpenPath_kuczekStep hrate hgood n)

private theorem kuczekPos_eq_contactRightEdge {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ}
    (hgood : ∀ n : ℕ, goodRenewalSample rate ((firstRenewShift rate)^[n] ω)) (n : ℕ) :
    kuczekPos rate n ω = contactRightEdge rate (kuczekTime rate n ω) ω := by
  have hg0 := hgood 0
  induction n with
  | zero =>
    simpa [kuczekPos_zero, kuczekTime_zero] using hg0.2.2.2.2.2.2.symm
  | succ n ih =>
    let ωn := (firstRenewShift rate)^[n] ω
    let k := firstRenewTime rate ωn
    let x := firstRenewPos rate ωn
    have hgn := hgood n
    have ht_nonneg : 0 ≤ kuczekTime rate (n + 1) ω := Nat.cast_nonneg _
    have hne : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
        (kuczekTime rate (n + 1) ω)).Nonempty := hg0.1 _ ht_nonneg
    have hbdd_half : BddAbove (halfLineInfected rate 0 (kuczekTime rate (n + 1) ω) 0 ω) :=
      hg0.2.2.2.1 _ ht_nonneg
    have hsub : (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
        (kuczekTime rate (n + 1) ω) ⊆
        halfLineInfected rate 0 (kuczekTime rate (n + 1) ω) 0 ω := by
      rintro v ⟨u, hu, hp⟩
      rw [Set.mem_singleton_iff] at hu; subst hu
      exact mem_halfLineInfected_iff.mpr ⟨0, le_rfl, hp⟩
    have hbdd : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
        (kuczekTime rate (n + 1) ω)) := hbdd_half.mono hsub
    have hmem_e := mem_infectedSet_contactRightEdge hne hbdd
    have hle1 : kuczekPos rate (n + 1) ω ≤
        contactRightEdge rate (kuczekTime rate (n + 1) ω) ω :=
      hmem_e.2 _ ⟨0, Set.mem_singleton 0, hasOpenPath_zero_kuczek hrate hgood (n + 1)⟩
    have hle2 : contactRightEdge rate (kuczekTime rate (n + 1) ω) ω ≤
        kuczekPos rate (n + 1) ω := by
      obtain ⟨u₀, hu₀, hpe⟩ := hmem_e.1
      rw [Set.mem_singleton_iff] at hu₀; subst hu₀
      have h0n : (0 : ℝ) ≤ kuczekTime rate n ω := Nat.cast_nonneg _
      have hnn1 : kuczekTime rate n ω ≤ kuczekTime rate (n + 1) ω := by
        simp only [kuczekTime_def, kuczekTimeNat_succ, Nat.cast_add]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      obtain ⟨w, hpw0, hpw1⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid h0n hnn1).mp hpe
      have hne_n : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
          (kuczekTime rate n ω)).Nonempty := hg0.1 _ h0n
      have hbdd_n : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
          (kuczekTime rate n ω)) := (hg0.2.2.2.1 _ h0n).mono (by
        rintro v ⟨u, hu, hp⟩; rw [Set.mem_singleton_iff] at hu; subst hu
        exact mem_halfLineInfected_iff.mpr ⟨0, le_rfl, hp⟩)
      have hw_le : w ≤ kuczekPos rate n ω := by
        rw [ih]
        exact (mem_infectedSet_contactRightEdge hne_n hbdd_n).2 w ⟨0, Set.mem_singleton 0, hpw0⟩
      have hpw_shift : (canonicalHarrisEnv rate ωn).HasOpenPath intLineGraph rate
          0 (w - kuczekPos rate n ω) (k : ℝ)
          (contactRightEdge rate (kuczekTime rate (n + 1) ω) ω - kuczekPos rate n ω) := by
        rw [hasOpenPath_iterate_iff hrate hgood n le_rfl]
        have htk : (kuczekTimeNat rate n ω : ℝ) + (k : ℝ) = kuczekTime rate (n + 1) ω := by
          simp only [k, ωn, kuczekTime_def, kuczekTimeNat_succ, Nat.cast_add]
        rw [add_zero, sub_add_cancel, sub_add_cancel, htk]
        exact hpw1
      have hmem_h : contactRightEdge rate (kuczekTime rate (n + 1) ω) ω - kuczekPos rate n ω ∈
          halfLineInfected rate 0 (k : ℝ) 0 ωn :=
        mem_halfLineInfected_iff.mpr ⟨w - kuczekPos rate n ω, sub_nonpos.mpr hw_le, hpw_shift⟩
      have hle_x : contactRightEdge rate (kuczekTime rate (n + 1) ω) ω -
          kuczekPos rate n ω ≤ x := by
        have hx_eq : x = halfLineRightEdge rate 0 (k : ℝ) 0 ωn := by
          simp only [x, k, firstRenewPos_def, firstRenewTime_def, trialPos_def]
        rw [hx_eq]
        exact (mem_halfLineInfected_halfLineRightEdge ⟨_, hmem_h⟩
          (hgn.2.2.2.1 (k : ℝ) (Nat.cast_nonneg k))).2 _ hmem_h
      have : kuczekPos rate (n + 1) ω = kuczekPos rate n ω + x := rfl
      omega
    exact le_antisymm hle1 hle2

private theorem ae_pathwise_kuczekRenewal {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let P_cond := (contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]
    ∀ᵐ ω ∂P_cond,
      kuczekTime rate 0 ω = 0 ∧
      kuczekPos rate 0 ω = 0 ∧
      (∀ n : ℕ, kuczekTime rate n ω + 1 ≤ kuczekTime rate (n + 1) ω) ∧
      (∀ n : ℕ, kuczekPos rate n ω = contactRightEdge rate (kuczekTime rate n ω) ω) ∧
      (∀ n : ℕ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
          (kuczekTime rate n ω) (kuczekPos rate n ω)
          (kuczekTime rate (n + 1) ω) (kuczekPos rate (n + 1) ω)) ∧
      (∀ n : ℕ, ∀ w : ℤ,
        ¬ (canonicalHarrisEnv rate ω).HasActiveArrow intLineGraph rate
          (kuczekPos rate n ω) w (kuczekTime rate n ω)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (kuczekTime rate n ω) (kuczekTime rate (n + 1) ω),
        ∀ x : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
          (kuczekTime rate n ω) (kuczekPos rate n ω) t x →
        (x - kuczekPos rate n ω).natAbs ≤ kuczekExcursion rate n ω) ∧
      (∀ n : ℕ, ∃ t ∈ Set.Icc (kuczekTime rate n ω) (kuczekTime rate (n + 1) ω),
        ∃ x : ℤ,
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
          (kuczekTime rate n ω) (kuczekPos rate n ω) t x ∧
        (x - kuczekPos rate n ω).natAbs = kuczekExcursion rate n ω) := by
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  filter_upwards [ae_forall_goodRenewalSample hrate] with ω hgood
  refine ⟨kuczekTime_zero rate ω, kuczekPos_zero rate ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [kuczekTime_def, kuczekTimeNat_succ, Nat.cast_add]
    have h1 : (1 : ℝ) ≤ (firstRenewTime rate ((firstRenewShift rate)^[n] ω) : ℝ) := by
      exact_mod_cast one_le_firstRenewTime rate ((firstRenewShift rate)^[n] ω)
    linarith
  · exact kuczekPos_eq_contactRightEdge hrate_pos hgood
  · exact hasOpenPath_kuczekStep hrate_pos hgood
  · intro n w harr
    obtain ⟨_, r, _, hr_mem⟩ := (HarrisEnv.hasActiveArrow_iff _ _ _ _ _ _).mp harr
    obtain ⟨idx, hidx⟩ := (mem_arrows_canonicalHarrisEnv_iff rate ω _ _ _).mp hr_mem
    have hr0 : r = 0 := by
      have h2 := congrArg Prod.snd hidx
      simp only [arrowArrival_def] at h2
      exact h2.symm
    subst hr0
    exact ((hgood 0).2.2.1 (kuczekTimeNat rate n ω)).2 (kuczekPos rate n ω) w hr_mem
  · intro n t ht x hp
    let ωn := (firstRenewShift rate)^[n] ω
    let k := firstRenewTime rate ωn
    have hgn := hgood n
    have ht' : t - (kuczekTimeNat rate n ω : ℝ) ∈ Set.Icc (0 : ℝ) (k : ℝ) := by
      simp only [Set.mem_Icc, kuczekTime_def, kuczekTimeNat_succ, Nat.cast_add] at ht ⊢
      constructor <;> linarith
    have hp_loc : (canonicalHarrisEnv rate ωn).HasOpenPath intLineGraph rate
        0 0 (t - (kuczekTimeNat rate n ω : ℝ)) (x - kuczekPos rate n ω) := by
      rw [hasOpenPath_iterate_iff hrate_pos hgood n le_rfl]
      simpa [kuczekTime_def, add_zero, zero_add, add_sub_cancel, sub_add_cancel] using hp
    have hmem := natAbs_mem_reachRatSet_of_hasOpenPath hgn.2.1 ht' hp_loc
    have hbdd : BddAbove (reachRatSet rate k ωn) :=
      ⟨max (iterBarrierLeft rate k ωn) (iterBarrierRight rate k ωn), (hgn.2.2.2.2.1 k).2⟩
    rw [kuczekExcursion_def, firstRenewExcursion_def, excursionUpTo_of_bddAbove hbdd]
    exact le_csSup hbdd hmem
  · intro n
    let ωn := (firstRenewShift rate)^[n] ω
    let k := firstRenewTime rate ωn
    have hgn := hgood n
    have hne : (reachRatSet rate k ωn).Nonempty := ⟨0, (hgn.2.2.2.2.1 k).1⟩
    have hbdd : BddAbove (reachRatSet rate k ωn) :=
      ⟨max (iterBarrierLeft rate k ωn) (iterBarrierRight rate k ωn), (hgn.2.2.2.2.1 k).2⟩
    have hsup_mem : kuczekExcursion rate n ω ∈ reachRatSet rate k ωn := by
      rw [kuczekExcursion_def, firstRenewExcursion_def, excursionUpTo_of_bddAbove hbdd]
      exact Nat.sSup_mem hne hbdd
    obtain ⟨x', hx', q, hq0, hqk, hp_loc⟩ := mem_reachRatSet_iff.mp hsup_mem
    refine ⟨(kuczekTimeNat rate n ω : ℝ) + (q : ℝ), ?_, x' + kuczekPos rate n ω, ?_, ?_⟩
    · simp only [Set.mem_Icc, kuczekTime_def, kuczekTimeNat_succ, Nat.cast_add]
      constructor <;> linarith
    · have hp := (hasOpenPath_iterate_iff hrate_pos hgood n le_rfl).mp hp_loc
      simpa [kuczekTime_def, add_zero, zero_add] using hp
    · simpa [add_sub_cancel_right] using hx'

end PathwiseProperties

/-! ### Continuous-time SLLN and identification with `edgeSpeed rate` -/

section ContinuousTimeSLLN

private theorem integrable_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ m : ℝ, 0 < m → μ.real {ω | m ≤ |f ω|} ≤ C * Real.exp (-c * m)) :
    Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpt : ∀ ω : Ω, ‖f ω‖ₑ ≤
      ∑' n : ℕ, ({ω | (n : ℝ) ≤ |f ω|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
    intro ω
    have hfloor : |f ω| ≤ ((Nat.floor |f ω| + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one |f ω|).le
    calc ‖f ω‖ₑ = ENNReal.ofReal |f ω| := by rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal ((Nat.floor |f ω| + 1 : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hfloor
      _ = ∑ n ∈ Finset.range (Nat.floor |f ω| + 1),
            ({ω | (n : ℝ) ≤ |f ω|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
          rw [ENNReal.ofReal_natCast]
          have hsum : ∀ n ∈ Finset.range (Nat.floor |f ω| + 1),
              ({ω | (n : ℝ) ≤ |f ω|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) = 1 := by
            intro n hn
            have hn_le : (n : ℝ) ≤ |f ω| :=
              (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) :
                (n : ℝ) ≤ (Nat.floor |f ω| : ℝ)).trans (Nat.floor_le (abs_nonneg _))
            exact Set.indicator_of_mem hn_le _
          rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one]
      _ ≤ ∑' n : ℕ, ({ω | (n : ℝ) ≤ |f ω|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) :=
          sum_le_tsum (Finset.range (Nat.floor |f ω| + 1))
  have hmeas_set : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) ≤ |f ω|} := fun n ↦
    measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
  have hmeas_ind : ∀ n : ℕ,
      Measurable ({ω | (n : ℝ) ≤ |f ω|}.indicator (fun _ ↦ (1 : ℝ≥0∞))) := fun n ↦
    measurable_const.indicator (hmeas_set n)
  have hle_sum : ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∑' n : ℕ, μ {ω | (n : ℝ) ≤ |f ω|} := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_tsum fun n ↦ (hmeas_ind n).aemeasurable]
    refine tsum_le_tsum fun n ↦ ?_
    rw [lintegral_indicator_const (hmeas_set n), one_mul]
  let r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c))
  have hr_lt1 : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hterm_le : ∀ n : ℕ,
      μ {ω | (n : ℝ) ≤ |f ω|} ≤ ENNReal.ofReal (max 1 C) * r ^ n := by
    intro n
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      calc μ {ω | ((0 : ℕ) : ℝ) ≤ |f ω|} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (max 1 C) := ENNReal.ofReal_le_ofReal (le_max_left 1 C)
    | succ k =>
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have h1 := htail ((k + 1 : ℕ) : ℝ) hk_pos
      have h2 : μ {ω | ((k + 1 : ℕ) : ℝ) ≤ |f ω|} =
          ENNReal.ofReal (μ.real {ω | ((k + 1 : ℕ) : ℝ) ≤ |f ω|}) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [h2]
      calc ENNReal.ofReal (μ.real {ω | ((k + 1 : ℕ) : ℝ) ≤ |f ω|})
          ≤ ENNReal.ofReal (C * Real.exp (-c * ((k + 1 : ℕ) : ℝ))) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal C * r ^ (k + 1) := by
            rw [ENNReal.ofReal_mul hC.le, mul_comm (-c), Real.exp_nat_mul,
              ENNReal.ofReal_pow (Real.exp_pos _).le]
        _ ≤ ENNReal.ofReal (max 1 C) * r ^ (k + 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) le_rfl
  have hgeom_lt_top : (∑' n : ℕ, ENNReal.ofReal (max 1 C) * r ^ n) < ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [ENNReal.inv_lt_top]
    exact tsub_pos_iff_lt.mpr hr_lt1
  exact lt_of_le_of_lt (hle_sum.trans (tsum_le_tsum hterm_le)) hgeom_lt_top

private theorem abs_contactRightEdge_sub_kuczekPos_le {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ}
    (hgood : ∀ n : ℕ, goodRenewalSample rate ((firstRenewShift rate)^[n] ω))
    (hstep : ∀ n : ℕ, (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      (kuczekTime rate n ω) (kuczekPos rate n ω)
      (kuczekTime rate (n + 1) ω) (kuczekPos rate (n + 1) ω))
    (hexc : ∀ n : ℕ, ∀ t ∈ Set.Icc (kuczekTime rate n ω) (kuczekTime rate (n + 1) ω), ∀ x : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
        (kuczekTime rate n ω) (kuczekPos rate n ω) t x →
      (x - kuczekPos rate n ω).natAbs ≤ kuczekExcursion rate n ω)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (kuczekTime rate n ω) (kuczekTime rate (n + 1) ω)) :
    |(contactRightEdge rate t ω : ℝ) - (kuczekPos rate n ω : ℝ)| ≤
      (kuczekExcursion rate n ω : ℝ) := by
  have hg0 := hgood 0
  have h0n : (0 : ℝ) ≤ kuczekTime rate n ω := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := h0n.trans ht.1
  obtain ⟨x, hpx1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht.1 ht.2).mp (hstep n)
  have hx_bound : (x - kuczekPos rate n ω).natAbs ≤ kuczekExcursion rate n ω :=
    hexc n t ht x hpx1
  have hne_t : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty :=
    hg0.1 t ht0
  have hbdd_t : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t) :=
    (hg0.2.2.2.1 t ht0).mono (by
      rintro v ⟨u, hu, hp⟩; rw [Set.mem_singleton_iff] at hu; subst hu
      exact mem_halfLineInfected_iff.mpr ⟨0, le_rfl, hp⟩)
  have hmem_t := mem_infectedSet_contactRightEdge hne_t hbdd_t
  have hx_le_e : x ≤ contactRightEdge rate t ω :=
    hmem_t.2 x ⟨0, Set.mem_singleton 0, (hasOpenPath_zero_kuczek hrate hgood n).trans hpx1⟩
  obtain ⟨u₀, hu₀, hpe⟩ := hmem_t.1
  rw [Set.mem_singleton_iff] at hu₀; subst hu₀
  obtain ⟨w, hpw0, hpw1⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid h0n ht.1).mp hpe
  have hne_n : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
      (kuczekTime rate n ω)).Nonempty := hg0.1 _ h0n
  have hbdd_n : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
      (kuczekTime rate n ω)) := (hg0.2.2.2.1 _ h0n).mono (by
    rintro v ⟨u, hu, hp⟩; rw [Set.mem_singleton_iff] at hu; subst hu
    exact mem_halfLineInfected_iff.mpr ⟨0, le_rfl, hp⟩)
  have hw_le : w ≤ kuczekPos rate n ω := by
    rw [kuczekPos_eq_contactRightEdge hrate hgood n]
    exact (mem_infectedSet_contactRightEdge hne_n hbdd_n).2 w ⟨0, Set.mem_singleton 0, hpw0⟩
  have hpe_from_n : (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate
      (kuczekTime rate n ω) (kuczekPos rate n ω) t (contactRightEdge rate t ω) :=
    (hasOpenPath_cross_left_right hpw1 hpx1 hw_le hx_le_e).2
  have he_bound : (contactRightEdge rate t ω - kuczekPos rate n ω).natAbs ≤
      kuczekExcursion rate n ω := hexc n t ht _ hpe_from_n
  have hint_le : -(kuczekExcursion rate n ω : ℤ) ≤
      contactRightEdge rate t ω - kuczekPos rate n ω ∧
      contactRightEdge rate t ω - kuczekPos rate n ω ≤ (kuczekExcursion rate n ω : ℤ) := by
    omega
  rw [abs_le]
  constructor
  · have h1 : -((kuczekExcursion rate n ω : ℤ) : ℝ) ≤
        ((contactRightEdge rate t ω - kuczekPos rate n ω : ℤ) : ℝ) := by
      exact_mod_cast hint_le.1
    push_cast at h1; linarith
  · have h2 : ((contactRightEdge rate t ω - kuczekPos rate n ω : ℤ) : ℝ) ≤
        ((kuczekExcursion rate n ω : ℤ) : ℝ) := by
      exact_mod_cast hint_le.2
    push_cast at h2; linarith

private theorem tendsto_continuous_rightEdge_div_of_slln {σ : ℕ → ℝ} {r : ℕ → ℤ} {M : ℕ → ℕ}
    {e : ℝ → ℤ} {a b : ℝ} (ha : 0 < a)
    (hσ0 : σ 0 = 0) (hσ_step : ∀ n : ℕ, σ n + 1 ≤ σ (n + 1))
    (hσ_lim : Tendsto (fun n : ℕ ↦ σ n / (n : ℝ)) atTop (𝓝 a))
    (hr_lim : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (𝓝 b))
    (hM_lim : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hsand : ∀ n : ℕ, ∀ t ∈ Set.Icc (σ n) (σ (n + 1)), |(e t : ℝ) - (r n : ℝ)| ≤ (M n : ℝ)) :
    Tendsto (fun t : ℝ ↦ (e t : ℝ) / t) atTop (𝓝 (b / a)) := by
  have hσ_ge : ∀ n : ℕ, (n : ℝ) ≤ σ n := by
    intro n
    induction n with
    | zero => simp [hσ0]
    | succ n ih =>
      have := hσ_step n
      push_cast; linarith
  have hσ_mono : Monotone σ := monotone_nat_of_le_succ fun n ↦ by linarith [hσ_step n]
  have hex_gt : ∀ t : ℝ, ∃ k : ℕ, t < σ (k + 1) := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt t
    exact ⟨k, hk.trans_le ((by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)).trans
      (hσ_ge (k + 1)))⟩
  let N : ℝ → ℕ := fun t ↦ @Nat.find _ (Classical.decPred _) (hex_gt t)
  have hN_lt : ∀ t : ℝ, t < σ (N t + 1) := fun t ↦
    @Nat.find_spec _ (Classical.decPred _) (hex_gt t)
  have hN_ge : ∀ t : ℝ, 0 ≤ t → σ (N t) ≤ t := fun t ht ↦ by
    cases hNt : N t with
    | zero => rw [hσ0]; exact ht
    | succ m =>
      have hmlt : m < @Nat.find _ (Classical.decPred _) (hex_gt t) := by
        change m < N t; omega
      have hmin := @Nat.find_min _ (Classical.decPred _) (hex_gt t) m hmlt
      exact not_lt.mp hmin
  have hN_atTop : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr ⟨σ K, fun t ht ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : N t + 1 ≤ K := hlt
    have := (hN_lt t).trans_le (hσ_mono hle)
    linarith
  have hsucc_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)
    rw [add_zero] at h1
    refine h1.congr' ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp
  have hσ_succ_lim : Tendsto (fun n : ℕ ↦ σ (n + 1) / (n : ℝ)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        (σ (n + 1) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (1 * a)) :=
      hsucc_ratio.mul (hσ_lim.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at h1
    refine h1.congr' ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  have ht_div_N : Tendsto (fun t : ℝ ↦ t / (N t : ℝ)) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hσ_lim.comp hN_atTop)
      (hσ_succ_lim.comp hN_atTop) ?_ ?_
    · refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      exact div_le_div_of_nonneg_right (hN_ge t ht) (Nat.cast_nonneg _)
    · refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ ?_
      exact div_le_div_of_nonneg_right (hN_lt t).le (Nat.cast_nonneg _)
  have he_div_N : Tendsto (fun t : ℝ ↦ (e t : ℝ) / (N t : ℝ)) atTop (𝓝 b) := by
    have hlow : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ) - (M n : ℝ) / (n : ℝ))
        atTop (𝓝 b) := by simpa using hr_lim.sub hM_lim
    have hhigh : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ) + (M n : ℝ) / (n : ℝ))
        atTop (𝓝 b) := by simpa using hr_lim.add hM_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hN_atTop)
      (hhigh.comp hN_atTop) ?_ ?_
    · refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      have hs := abs_le.mp (hsand (N t) t ⟨hN_ge t ht, (hN_lt t).le⟩)
      dsimp only [Function.comp_apply]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      have hs := abs_le.mp (hsand (N t) t ⟨hN_ge t ht, (hN_lt t).le⟩)
      dsimp only [Function.comp_apply]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hdiv : Tendsto (fun t : ℝ ↦ ((e t : ℝ) / (N t : ℝ)) / (t / (N t : ℝ)))
      atTop (𝓝 (b / a)) := he_div_N.div ht_div_N ha.ne'
  refine hdiv.congr' ?_
  have hN_pos : ∀ᶠ t : ℝ in atTop, 0 < N t :=
    (tendsto_atTop.mp hN_atTop 1).mono fun t ht ↦ ht
  filter_upwards [hN_pos, Filter.eventually_gt_atTop (0 : ℝ)] with t hNt ht
  have hNR : (N t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  field_simp

/-- Existence of a complete Kuczek space-time renewal decomposition `IsKuczekRenewal` for every
supercritical infection rate `λ > λ_c(ℤ)` on `SimpleGraph.intLineGraph`. -/
theorem exists_isKuczekRenewal_proof {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ (σ : ℕ → ContactGraphicalSample ℤ → ℝ) (r : ℕ → ContactGraphicalSample ℤ → ℤ)
      (M : ℕ → ContactGraphicalSample ℤ → ℕ) (ν : Measure (ℝ × ℤ × ℕ))
      (tailPrefactor tailRate edgeSpeed : ℝ),
      IsKuczekRenewal rate σ r M ν tailPrefactor tailRate edgeSpeed := by
  let P := contactGraphicalMeasure ℤ
  let S_glob := globalSurvivalEvent intLineGraph rate {0}
  let P_cond := P[|S_glob]
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  have hθ_pos : 0 < P.real S_glob := pos_globalSurvival_of_contactCritRate_intLineGraph_lt hrate
  have hS_ne_zero : P S_glob ≠ 0 := fun h0 ↦ by
    have : P.real S_glob = 0 := by simp [Measure.real_def, h0]
    linarith
  have hprob : IsProbabilityMeasure P_cond := cond_isProbabilityMeasure hS_ne_zero
  let σ := kuczekTime rate
  let r := kuczekPos rate
  let M := kuczekExcursion rate
  let ν : Measure (ℝ × ℤ × ℕ) := Measure.map (firstRenewVec rate) P_cond
  obtain ⟨hmp, hind⟩ := measurePreserving_and_indepFun_firstRenew hrate
  obtain ⟨tailPrefactor, tailRate, hC_ge1, hc_pos, htail⟩ :=
    exists_exp_tail_max_firstRenew_of_supercritical hrate
  have hiid : IsIIDSample (kuczekStepVec σ r M) ν P_cond := by
    have hraw := isIIDSample_iterate (measurable_firstRenewVec rate)
      (measurable_firstRenewShift rate) hmp hind
    have hfun : (fun n ω ↦ firstRenewVec rate ((firstRenewShift rate)^[n] ω)) =
        kuczekStepVec σ r M := by
      funext n ω
      exact (kuczekStepVec_eq_firstRenewVec_iterate rate n ω).symm
    rwa [hfun] at hraw
  have hpath := ae_pathwise_kuczekRenewal hrate
  have htail' : ∀ m : ℝ, 0 < m →
      P_cond.real {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} ≤
        tailPrefactor * Real.exp (-tailRate * m) := by
    intro m hm
    simpa [σ, M, kuczekTime_one, kuczekExcursion_zero] using htail m hm
  have hspeed_pos : 0 < edgeSpeed rate := edgeSpeed_pos_of_contactCritRate_lt hrate
  -- Continuous-time SLLN under `P_cond` and identification with `edgeSpeed rate`.
  let g₁ : ℝ × ℤ × ℕ → ℝ := fun p ↦ p.1
  let g₂ : ℝ × ℤ × ℕ → ℝ := fun p ↦ (p.2.1 : ℝ)
  let g₃ : ℝ × ℤ × ℕ → ℝ := fun p ↦ (p.2.2 : ℝ)
  have hg₁ : Measurable g₁ := measurable_fst
  have hg₂ : Measurable g₂ :=
    (measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp (measurable_fst.comp measurable_snd)
  have hg₃ : Measurable g₃ :=
    (measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp (measurable_snd.comp measurable_snd)
  have hiid₁ := hiid.comp_measurable hg₁
  have hiid₂ := hiid.comp_measurable hg₂
  have hiid₃ := hiid.comp_measurable hg₃
  let X₁ : ℕ → ContactGraphicalSample ℤ → ℝ := fun n ↦ g₁ ∘ kuczekStepVec σ r M n
  let X₂ : ℕ → ContactGraphicalSample ℤ → ℝ := fun n ↦ g₂ ∘ kuczekStepVec σ r M n
  let X₃ : ℕ → ContactGraphicalSample ℤ → ℝ := fun n ↦ g₃ ∘ kuczekStepVec σ r M n
  have hC_pos : 0 < tailPrefactor := lt_of_lt_of_le zero_lt_one hC_ge1
  have hint₁ : Integrable (X₁ 0) P_cond := by
    refine integrable_of_exp_tail (hiid₁.measurable 0) hC_pos hc_pos fun m hm ↦ ?_
    have hsub : {ω | m ≤ |X₁ 0 ω|} ⊆ {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} := fun ω hω ↦ by
      have heq : |X₁ 0 ω| = σ 1 ω := by
        simp [X₁, g₁, kuczekStepVec_apply, σ]
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [← heq]
      exact hω.trans (le_max_left _ _)
    exact (measureReal_mono hsub (measure_ne_top P_cond _)).trans (htail' m hm)
  have hint₃ : Integrable (X₃ 0) P_cond := by
    refine integrable_of_exp_tail (hiid₃.measurable 0) hC_pos hc_pos fun m hm ↦ ?_
    have hsub : {ω | m ≤ |X₃ 0 ω|} ⊆ {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} := fun ω hω ↦ by
      have heq : |X₃ 0 ω| = (M 0 ω : ℝ) := by
        simp [X₃, g₃, kuczekStepVec_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M 0 ω))]
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [← heq]
      exact hω.trans (le_max_right _ _)
    exact (measureReal_mono hsub (measure_ne_top P_cond _)).trans (htail' m hm)
  have hint₂ : Integrable (X₂ 0) P_cond := by
    refine integrable_of_exp_tail (hiid₂.measurable 0) hC_pos hc_pos fun m hm ↦ ?_
    have hae_sub : ({ω | m ≤ |X₂ 0 ω|} : Set (ContactGraphicalSample ℤ)) ≤ᵐ[P_cond]
        {ω | m ≤ max (σ 1 ω) (M 0 ω : ℝ)} := by
      filter_upwards [hpath] with ω ⟨hs0, hr0, hstep, _, hopen, _, hexc, _⟩ hω
      have h1 : σ 0 ω ≤ σ 1 ω := by linarith [hstep 0]
      have hnat : (r 1 ω - r 0 ω).natAbs ≤ M 0 ω :=
        hexc 0 (σ 1 ω) ⟨h1, le_rfl⟩ (r 1 ω) (hopen 0)
      have habs : |X₂ 0 ω| ≤ (M 0 ω : ℝ) := by
        have hX2 : X₂ 0 ω = ((r 1 ω - r 0 ω : ℤ) : ℝ) := by
          simp [X₂, g₂, kuczekStepVec_apply]
        rw [hX2, ← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hnat
      exact (hω.trans habs).trans (le_max_right _ _)
    exact (ENNReal.toReal_mono (measure_ne_top P_cond _) (measure_mono_ae hae_sub)).trans
      (htail' m hm)
  let a : ℝ := ∫ ω, X₁ 0 ω ∂P_cond
  let b : ℝ := ∫ ω, X₂ 0 ω ∂P_cond
  let cM : ℝ := ∫ ω, X₃ 0 ω ∂P_cond
  have ha_ge1 : 1 ≤ a := by
    have h1 : ∫ _ : ContactGraphicalSample ℤ, (1 : ℝ) ∂P_cond ≤ ∫ ω, X₁ 0 ω ∂P_cond := by
      refine integral_mono_ae (integrable_const 1) hint₁ ?_
      filter_upwards [hpath] with ω ⟨hs0, _, hstep, _⟩
      have := hstep 0
      simp only [X₁, g₁, kuczekStepVec_apply, Function.comp_apply]
      dsimp only [σ] at this ⊢
      linarith
    simpa [a] using h1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  have hslln₁ := strong_law_ae_real X₁ hint₁
    (fun _ _ hij ↦ hiid₁.iIndepFun.indepFun hij) (fun i ↦ hiid₁.identDistrib i 0)
  have hslln₂ := strong_law_ae_real X₂ hint₂
    (fun _ _ hij ↦ hiid₂.iIndepFun.indepFun hij) (fun i ↦ hiid₂.identDistrib i 0)
  have hslln₃ := strong_law_ae_real X₃ hint₃
    (fun _ _ hij ↦ hiid₃.iIndepFun.indepFun hij) (fun i ↦ hiid₃.identDistrib i 0)
  have hratio_tendsto : ∀ᵐ ω ∂P_cond,
      Tendsto (fun t : ℝ ↦ (contactRightEdge rate t ω : ℝ) / t) atTop (𝓝 (b / a)) := by
    filter_upwards [ae_forall_goodRenewalSample hrate, hpath, hslln₁, hslln₂, hslln₃] with
      ω hgood ⟨hs0, hr0, hstep, _, hopen, _, hexc, _⟩ h1 h2 h3
    have htel₁ : ∀ n : ℕ, ∑ i ∈ Finset.range n, X₁ i ω = σ n ω := fun n ↦ by
      induction n with
      | zero => simp [σ]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        simp [X₁, g₁, kuczekStepVec_apply, Function.comp_apply]
    have htel₂ : ∀ n : ℕ, ∑ i ∈ Finset.range n, X₂ i ω = (r n ω : ℝ) := fun n ↦ by
      induction n with
      | zero => simp [r]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        simp [X₂, g₂, kuczekStepVec_apply, Function.comp_apply]
    have hσ_lim : Tendsto (fun n : ℕ ↦ σ n ω / (n : ℝ)) atTop (𝓝 a) := by
      simpa [htel₁] using h1
    have hr_lim : Tendsto (fun n : ℕ ↦ (r n ω : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
      simpa [htel₂] using h2
    have hM_lim : Tendsto (fun n : ℕ ↦ (M n ω : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hsucc_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h' : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h'
        refine h'.congr' ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        push_cast; field_simp
      have hdiff : Tendsto (fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
            ((∑ i ∈ Finset.range (n + 1), X₃ i ω) / ((n + 1 : ℕ) : ℝ)) -
          (∑ i ∈ Finset.range n, X₃ i ω) / (n : ℝ)) atTop (𝓝 (1 * cM - cM)) :=
        (hsucc_ratio.mul (h3.comp (tendsto_add_atTop_nat 1))).sub h3
      rw [one_mul, sub_self] at hdiff
      refine hdiff.congr' ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hn1R : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [Finset.sum_range_succ]
      simp only [X₃, g₃, kuczekStepVec_apply, Function.comp_apply]
      field_simp
      ring
    exact tendsto_continuous_rightEdge_div_of_slln
      (σ := fun n ↦ σ n ω) (r := fun n ↦ r n ω) (M := fun n ↦ M n ω)
      (e := fun t ↦ contactRightEdge rate t ω)
      ha_pos hs0 hstep hσ_lim hr_lim hM_lim
      fun n t ht ↦ abs_contactRightEdge_sub_kuczekPos_le hrate_pos hgood hopen hexc ht
  have hba_eq : b / a = edgeSpeed rate := by
    by_contra hne
    let ε : ℝ := |b / a - edgeSpeed rate| / 2
    have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    let E : ℕ → Set (ContactGraphicalSample ℤ) := fun n ↦
      {ω | ε < |(halfLineRightEdge rate 0 (n : ℝ) 0 ω : ℝ) / (n : ℝ) - edgeSpeed rate|}
    let B : ℕ → Set (ContactGraphicalSample ℤ) := fun N ↦ ⋂ n : ℕ, ⋂ (_ : N ≤ n), E n
    have hB_mono : Monotone B := fun N₁ N₂ hN ω hω ↦ by
      simp only [B, Set.mem_iInter] at hω ⊢
      exact fun n hn ↦ hω n (hN.trans hn)
    have hae_union : ∀ᵐ ω ∂P_cond, ω ∈ ⋃ N : ℕ, B N := by
      filter_upwards [ae_forall_goodRenewalSample hrate, hratio_tendsto] with ω hgood hlim
      have hlim_nat : Tendsto (fun n : ℕ ↦ (contactRightEdge rate (n : ℝ) ω : ℝ) / (n : ℝ))
          atTop (𝓝 (b / a)) := hlim.comp tendsto_natCast_atTop_atTop
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_nat ε hε
      refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      simp only [B, E, Set.mem_iInter, Set.mem_ofPred_eq]
      intro n hn
      have hdist : |(contactRightEdge rate (n : ℝ) ω : ℝ) / (n : ℝ) - b / a| < ε := by
        simpa [Real.dist_eq] using hN n hn
      have heq_edge :
          contactRightEdge rate (n : ℝ) ω = halfLineRightEdge rate 0 (n : ℝ) 0 ω :=
        contactRightEdge_eq_halfLineRightEdge_of_globalSurvival (Nat.cast_nonneg n)
          (hgood 0).1 ((hgood 0).2.2.2.1 (n : ℝ) (Nat.cast_nonneg n))
      rw [← heq_edge]
      have htri : |b / a - edgeSpeed rate| ≤
          |(contactRightEdge rate (n : ℝ) ω : ℝ) / (n : ℝ) - b / a| +
          |(contactRightEdge rate (n : ℝ) ω : ℝ) / (n : ℝ) - edgeSpeed rate| := by
        rw [abs_sub_comm ((contactRightEdge rate (n : ℝ) ω : ℝ) / (n : ℝ)) (b / a)]
        exact abs_sub_le _ _ _
      dsimp [ε] at hdist ⊢
      linarith
    have hunion_one : P_cond (⋃ N : ℕ, B N) = 1 := by
      have hcompl0 : P_cond (⋃ N : ℕ, B N)ᶜ = 0 := ae_iff.mp hae_union
      have h1 : P_cond (⋃ N : ℕ, B N) + P_cond (⋃ N : ℕ, B N)ᶜ = 1 := by
        have hB_meas : MeasurableSet (⋃ N : ℕ, B N) :=
          MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
            MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const
              (continuous_abs.measurable.comp
                ((((measurable_of_countable _).comp
                  (measurable_halfLineRightEdge rate 0 (n : ℝ) 0)).div_const _).sub
                  measurable_const))
        rw [measure_add_measure_compl hB_meas, measure_univ]
      rw [hcompl0, add_zero] at h1
      exact h1
    have htend_B : Tendsto (fun N : ℕ ↦ P_cond (B N)) atTop (𝓝 1) := by
      rw [← hunion_one]
      exact tendsto_measure_iUnion_atTop hB_mono
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp htend_B).1 (ENNReal.ofReal (1 / 2))
        (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)))
    have hBN₀ : (1 / 2 : ℝ) ≤ P_cond.real (B N₀) := by
      have h1 := ENNReal.toReal_mono (measure_ne_top P_cond _) (hN₀ N₀ le_rfl).le
      rwa [ENNReal.toReal_ofReal (by norm_num), ← Measure.real_def] at h1
    have hlow_P : ∀ n ≥ N₀, (1 / 2 : ℝ) * P.real S_glob ≤ P.real (E n) := fun n hn ↦ by
      have hsub : B N₀ ⊆ E n := fun ω hω ↦ by
        simp only [B, Set.mem_iInter] at hω
        exact hω n hn
      have h1 : (1 / 2 : ℝ) ≤ P_cond.real (E n) :=
        hBN₀.trans (measureReal_mono hsub (measure_ne_top P_cond _))
      have hcond_le : P_cond.real (E n) ≤ P.real (E n) / P.real S_glob := by
        have h2 : P_cond (E n) = (P S_glob)⁻¹ * P (S_glob ∩ E n) := by
          change P[|S_glob] (E n) = _
          rw [cond_apply (measurableSet_globalSurvivalEvent intLineGraph rate {0})]
        rw [Measure.real_def, h2, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div,
          ← Measure.real_def, ← Measure.real_def]
        exact div_le_div_of_nonneg_right
          (measureReal_mono Set.inter_subset_right (measure_ne_top P _)) hθ_pos.le
      exact (le_div_iff₀ hθ_pos).mp (h1.trans hcond_le)
    have hP_zero := tendsto_measureReal_abs_halfLineRightEdge_div_sub_gt hrate_pos hθ_pos hε
    have hge_zero : (1 / 2 : ℝ) * P.real S_glob ≤ 0 :=
      ge_of_tendsto hP_zero (Filter.eventually_atTop.mpr ⟨N₀, hlow_P⟩)
    linarith
  have hspeed_ae : ∀ᵐ ω ∂P_cond,
      Tendsto (fun t : ℝ ↦ (contactRightEdge rate t ω : ℝ) / t) atTop (𝓝 (edgeSpeed rate)) := by
    rwa [hba_eq] at hratio_tendsto
  refine ⟨σ, r, M, ν, tailPrefactor, tailRate, edgeSpeed rate, ?_⟩
  rw [isKuczekRenewal_iff]
  exact ⟨hθ_pos, hC_ge1, hc_pos, hspeed_pos,
    measurable_kuczekTime rate, measurable_kuczekPos rate, measurable_kuczekExcursion rate,
    hpath, hiid, htail', hspeed_ae⟩

end ContinuousTimeSLLN

end ProbabilityTheory

end
